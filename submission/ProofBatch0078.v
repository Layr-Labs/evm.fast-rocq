From Candidate Require Import ProofBatch0039 ProofBatch0035 ProofBatch0048 ProofBatch0036 ProofBatch0002 ProofBatch0027 ProofBatch0006 ProofBatch0023 ProofBatch0004 ProofBatch0000 ProofBatch0031 ProofBatch0011 ProofBatch0024 ProofBatch0007 ProofBatch0021 ProofBatch0003 ProofBatch0010 ProofBatch0073 ProofBatch0055 ProofBatch0044 ProofBatch0076 ProofBatch0030 ProofBatch0001 ProofBatch0034 ProofBatch0038 ProofBatch0075 ProofBatch0014 ProofBatch0057 ProofBatch0053 ProofBatch0065 ProofBatch0071 ProofBatch0022 ProofBatch0042 ProofBatch0077 ProofBatch0029 ProofBatch0054 ProofBatch0056 ProofBatch0051 ProofBatch0040 ProofBatch0066 ProofBatch0063 ProofBatch0074 ProofBatch0013 ProofBatch0060 ProofBatch0070 ProofBatch0005 ProofBatch0037 ProofBatch0012 ProofBatch0069 ProofBatch0009 ProofBatch0058 ProofBatch0025 ProofBatch0043 ProofBatch0052 ProofBatch0046 ProofBatch0045 ProofBatch0049 ProofBatch0028 ProofBatch0050 ProofBatch0064 ProofBatch0041 ProofBatch0059 ProofBatch0062 ProofBatch0072 ProofBatch0067 ProofBatch0061 ProofBatch0008 ProofBatch0016 ProofBatch0026 ProofBatch0032 ProofBatch0068 ProofBatch0033 ProofBatch0015 ProofBatch0019 ProofBatch0020 ProofBatch0017.
From Galette Require Base Classical.
From Galette.HOL.src.n_bit Require words alignment.
From Galette.HOL.src.finite_maps Require finite_map alist.
From Galette.HOL.src.string Require string.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.cakeml.pancake Require panLang.
From Galette.cakeml.pancake.semantics Require panSem panProps pan_commonProps.
From InitE.Guest Require Ast GasLimit HostMemory.
From InitE.InitE Require SourceSemantics Parameters SourceAllocation Challenge NatE SubmissionModel Observations.
From Galette.HOL.src.n_bit.words Require lemmas.
From Galette.cakeml.compiler.encoders.asm Require asm.
From Galette.cakeml.semantics.ffi Require ffi.
From Galette.HOL.src.list.src.list Require extra.
From Galette.HOL.src.coretypes Require option.
From Galette.HOL.src.list.src Require list.
From InitE.Baseline Require Submission.
From Galette.cakeml.compiler.backend.proofs Require stack_removeProof.

Module Qz1980.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz61a Qz473 Qzaad Qzaaf Qz616 Qz4f5 Qz55 Qz56 Qz36d Qz618 Qz60c Qz479 Qzab4 Qz477 Qz4e8 Qzde Qz2ec Qz50 Qz51 Qz8c Qzd4 Qz1 Qz3e4 Qz17c Qz81 Qz31e Qze1 Qz2ac Qz18 Qz17b Qz1e Qz5 Qz3 Qz17a Qz74 Qz149 Qz173.

Open Scope N_scope.
Local Opaque evaluate.

Local Opaque guest_table guestAst.

Import Qz1731 Qz8b1 Qze7c Qz4b7 Qz614 Qz3d2 Qz23 Qze3 Qz31b Qz5d5 Qz186f.

Import Qz1da Qz621 Qz18ae Qz18a5 Qz171a Qz18ad Qz18af Qz18b1 Qz18b2 Qz8af Qz18b3 Qzf1b Qzd0e Qzaaf Qzaae Qzab0 Qzaaa Qzd08 Qz4e8 Qze34 Qz81 Qz31e Qz618 Qz4a Qz450 Qze7b Qz477 Qz55.
Import Qz1732 Qz172f Qz1376 Qz136c Qz18a0 Qz1646 Qz319 Qz2db Qz5be Qz7c1 Qz318 Qz36d Qz172e Qz63 Qz60f Qz197f Qz3ab Qz10 Qzc.

Local Example prepare_heap_checks:check_marks [] depth_prepare=true /\writes_other_heap depth_prepare=true /\
excludes_site mem_init_mark after_memory_init depth_prepare=true.
Proof. vm_compute;repeat split;reflexivity. Qed.

(* depth_prepare keeps the full packet of the opened frame whose owned cells are the handles or log-field cells above the cut. *)



Lemma packet_mg_transfer {F}(x y:state 64 F) ev rec:
memory_globals y=memory_globals x ->mapped x ->mapped y ->full_packet x ev rec ->
full_packet y ev rec /\(forall a,owned_packet_cell y ev a ->owned_packet_cell x ev a).
Proof.
intros E Mx My Pk.
pose proof(f_equal fst E:memory y=memory x)as Mem;pose proof(f_equal snd E:globals y=globals x)as Gl.
assert(Keep:forall a,owned_packet_cell x ev a ->memory y a=memory x a)by(intros a _;rewrite Mem;reflexivity).
split;[|intros a A;exact(owned_cell_transfer x y ev rec a Pk Keep A)].
apply(full_packet_frame x y ev rec Pk(mapped_addrs x y Mx My));[intros low L;unfold allocated_through in *;rewrite Gl;exact L|exact Keep].
Qed.

(* The whole preparation block keeps the opened frame's full packet (it writes only through depth_prepare). *)
End Qz1980.

Module Qz1981.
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
Import Qzed2 Qz6a5 Qze96.
Import Qz1395 Qz1321 Qz670 Qze97.
Open Scope N_scope.

(* A segment owned under runtime_tables_owning and placed above the root message record is apart from every lookup-layout cell. *)
Theorem reserved_lookup_apart {F}(s:state 64 F) bs tx msg fence first owns p len:
runtime_tables_owning s bs tx msg fence first owns ->owns p len ->w2n msg+176<=w2n p ->
exists hp old fresh warm,heap_ptr_at s hp /\
List.Forall2(represents_block_row s bs)(block_rows++[account_index_table])old /\List.Forall2(represents_block_row s tx)tx_rows fresh /\
List.Forall2(represents_block_row s msg)message_access_rows warm /\
(forall r,List.In r((old++fresh)++warm) ->reusable_instance_ready s hp r) /\
forall a,lookup_layout_cell bs tx msg((old++fresh)++warm)a ->w2n a+8<=w2n p \/w2n p+len<=w2n a.
Proof.
intros(h & old & fresh & warm & H & Ah & Hi & BsFit & TxFit & Floor & Top & First & Bs & Ts & Block & Tx & Warm & Gr & Unique & Bounds) Own Above.
exists h,old,fresh,warm;split;[exact H|split;[exact Block|split;[exact Tx|split;[exact Warm|split;[intros r I;exact(proj1(proj1 Gr r I))|]]]]].
intros a [B|[T|[Msg|(r & b & n & I & Seg & Cell)]]];unfold contained_word in *;try(left;lia).
pose proof(proj2(proj1 Gr r I)p len b n Own Seg)as Ext;unfold segment_apart in Ext;destruct Ext;[right|left];lia.
Qed.

Import Qz1377 Qz1896 Qz1323 Qz1273 Qz135f.
Import Parameters.
(* Companion C: under one fixed root message, every live frame's relocated segment is owned and above msg+176. *)
Definition reserved_chain {F}(s:state 64 F) bs tx msg fence first(frames:list(word 64*word 64)):=
exists owns,runtime_tables_owning s bs tx msg fence first owns /\
forall p r,List.In(p,r)frames ->forall b len,relocated_segment s p b len ->owns b len /\w2n msg+176<=w2n b.

(* The pop's P2 obligation from C: the parent's heap-relocated table is clear of every lookup-layout cell. *)
Theorem pop_reserved_clear {F}(u:state 64 F) bs pl rows n bo arr tx log builder msg fence first frames parent previous hp old fresh warm:
reserved_chain u bs tx msg fence first frames ->List.In(parent,previous)frames ->
indexed_lookup_layout u bs pl rows n bo arr tx log builder msg fence first hp old fresh warm ->
forall tab,gas_cell u parent 136=panSem.Word tab ->
forall keys nodes ord cap size stride,deletion_ready u tab keys nodes ord cap size stride ->
forall ns,gas_cell u tab 40=panSem.Word ns ->w2n ns<scratchStart ->
forall a,lookup_layout_cell bs tx msg((old++fresh)++warm)a ->deletion_arrays_clear u tab stride a.
Proof.
intros(owns & Rt & Res) In Lay tab P136 keys nodes ord cap size stride R ns N40 Heap a A.
refine(heap_ready_clear u tab keys nodes ord cap size stride a R _ ns N40 Heap).
intros k o c K O C Small KO.
assert(Seg:relocated_segment u parent k(w2n o+(c+1)*8-w2n k)).
{ exists tab,k,ns,o,c;split;[exact P136|split;[exact K|split;[exact N40|split;[exact O|split;[exact C|split;[exact Small|split;[exact Heap|split;[reflexivity|lia]]]]]]]]. }
destruct(Res parent previous In _ _ Seg)as(Own & Above).
destruct(reserved_lookup_apart u bs tx msg fence first owns k _ Rt Own Above)as(h & old' & fresh' & warm' & H & B1 & B2 & B3 & Ready & Apart).
destruct Lay as((Hp & Al & Hi & F1 & F2 & F3 & F4 & F5 & Bs & Ts & L1 & L2 & L3 & Gr & Nd & Bd) & _).
assert(Rl:forall r,List.In r((old++fresh)++warm) ->reusable_instance_ready u hp r)by(intros r I;exact(proj1(proj1 Gr r I))).
assert(E1:old=old').
{ apply(reusable_bound_rows_agree u hp h bs _ _ _ L1 B1);intros r I;[apply Rl|apply Ready];apply in_or_app;left;apply in_or_app;left;exact I. }
assert(E2:fresh=fresh').
{ apply(reusable_bound_rows_agree u hp h tx _ _ _ L2 B2);intros r I;[apply Rl|apply Ready];apply in_or_app;left;apply in_or_app;right;exact I. }
assert(E3:warm=warm').
{ apply(reusable_bound_rows_agree u hp h msg _ _ _ L3 B3);intros r I;[apply Rl|apply Ready];apply in_or_app;right;exact I. }
subst old' fresh' warm'.
destruct(Apart a A);[left|right];lia.
Qed.

Import Qz1784 Qz148 Qz1b3 Qz1376 Qz6f5 Qz3ab Qz159 Qz4f.
(* continuing_joint_full's P2 callback, discharged from C at the iteration start and the finish_dispatch view. *)



Import Qz136c Qz1279 Qz1369.
(* A frame whose owned packet cells all lie in scratch has no heap-relocated segment. *)
Lemma scratch_owned_no_relocation {F}(s:state 64 F) p b len:
(forall a,owned_packet_cell s p a ->scratchStart<=w2n a) ->relocated_segment s p b len ->False.
Proof.
intros Scr(tab & keys & nodes & ord & cap & P136 & K & N & O & C & Small & Heap & _).
assert(Own:owned_packet_cell s p nodes).
{ left;exists tab;split;[exact P136|right;right;right;exists nodes,cap;repeat split;auto;lia]. }
pose proof(Scr nodes Own);lia.
Qed.

(* C for a single scratch-resident frame is vacuous given the runtime tables. *)
Lemma reserved_scratch_frame {F}(s:state 64 F) bs tx msg fence first owns ev rec:
runtime_tables_owning s bs tx msg fence first owns ->(forall a,owned_packet_cell s ev a ->scratchStart<=w2n a) ->
reserved_chain s bs tx msg fence first[(ev,rec)].
Proof.
intros Rt Scr;exists owns;split;[exact Rt|].
intros p r[E|[]] b len Seg;injection E as E1 E2;subst p r;exfalso;exact(scratch_owned_no_relocation s ev b len Scr Seg).
Qed.

Import Qzd65 Qz133e.
(* C at a joint-live state whose single active frame is scratch-only. *)



Import Qz1828 Qz1376 Qz6ba Qz170f Qz4a.
(* C survives any step keeping the heap, the registered globals, and every listed frame's owned packet cells. *)
Theorem reserved_chain_frame {F}(s t:state 64 F) bs tx msg fence first frames:
reserved_chain s bs tx msg fence first frames ->(forall p r,List.In(p,r)frames ->full_packet s p r) ->
memaddrs t=memaddrs s ->be t=be s ->(forall k,List.In k registered_handler_keys ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->
(forall a,w2n a+8<=scratchStart ->memory t a=memory s a) ->
(forall p r,List.In(p,r)frames ->forall a,owned_packet_cell s p a ->memory t a=memory s a) ->
reserved_chain t bs tx msg fence first frames.
Proof.
intros(owns & Rt & Res) Full Dom Be Keys Low Keep.
exists owns;split;[exact(runtime_tables_heap_frame s t bs tx msg fence first owns Rt Dom Be Keys Low)|].
intros p r I b len(tab & keys & nodes & ord & cap & T136 & K & N & O & C & Small & Heap & Eb & L).
apply(Res p r I).
destruct(Full p r I)as(tab0 & keys0 & nodes0 & ord0 & cap0 & size0 & stride0 & P136 & _ & Order & _).
pose proof Order as(_ & _ & _ & _ & Top).
assert(Room:w2n tab0+88<=dimword 64)by(pose proof(w2n_lt p);lia).
pose proof(Keep p r I)as Kp.
assert(A136:owned_packet_cell s p(p+n2w 136)%w)by(left;exists tab0;split;[exact P136|right;left;reflexivity]).
assert(E136:gas_cell t p 136=gas_cell s p 136)by(unfold gas_cell;exact(Kp _ A136)).
rewrite E136,P136 in T136;injection T136 as <-.
assert(Hd:forall i,i<88 ->gas_cell t tab0 i=gas_cell s tab0 i).
{ intros i Li;unfold gas_cell;apply Kp;left;exists tab0;split;[exact P136|right;right;left].
rewrite frame_slot_offset by lia;lia. }
exists tab0,keys,nodes,ord,cap;rewrite <-!Hd by lia.
split;[exact P136|split;[exact K|split;[exact N|split;[exact O|split;[exact C|split;[exact Small|split;[exact Heap|split;[exact Eb|exact L]]]]]]]].
Qed.

Import Qz136f Qz159 Qz4f Qzde.
(* Old frames' packet cells survive a step that keeps all heap words and every word at or above sp<=r+104. *)
Lemma packets_kept_by_split {F}(s t:state 64 F)(hp sp:word 64)(frames:list(word 64*word 64)):
heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->
(forall p r,List.In(p,r)frames ->full_packet s p r /\frame_record p /\w2n sp<=w2n r+104) ->
(forall a,w2n a<scratchStart ->memory t a=memory s a) ->(forall a,w2n sp<=w2n a ->memory t a=memory s a) ->
forall p r,List.In(p,r)frames ->forall a,owned_packet_cell s p a ->memory t a=memory s a.
Proof.
intros Hp Lim Frames Low High p r I a A.
destruct(Frames p r I)as(Pk & Fr & Sp).
change(w2n heap_limit)with scratchStart in Lim.
destruct(pair_cells_above s p r hp(full_pair s p r Pk)Hp Fr a A)as[B|B];[apply Low;lia|apply High;lia].
Qed.

(* Generic C step across a step that keeps the heap words and every word at or above the scratch pointer. *)
Theorem reserved_step {F}(s t:state 64 F) bs tx msg fence first(hp sp:word 64)frames:
reserved_chain s bs tx msg fence first frames ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->
(forall p r,List.In(p,r)frames ->full_packet s p r /\frame_record p /\w2n sp<=w2n r+104) ->
memaddrs t=memaddrs s ->be t=be s ->(forall k,List.In k registered_handler_keys ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->
(forall a,w2n a<scratchStart ->memory t a=memory s a) ->(forall a,w2n sp<=w2n a ->memory t a=memory s a) ->
reserved_chain t bs tx msg fence first frames.
Proof.
intros C Hp Lim Frames Dom Be Keys Low High.
apply(reserved_chain_frame s t bs tx msg fence first frames C(fun p r I=>proj1(Frames p r I))Dom Be Keys);[intros a A;apply Low;lia|].
exact(packets_kept_by_split s t hp sp frames Hp Lim Frames Low High).
Qed.

Import Qzdbc Qz2c4 Qz63 Qz2b5 Qz6f5 Qz2c2 Qz1 Qz5 Qz3 Qzf2.
Local Example open_registered_keys:forallb(fun k=>call_global_check k(preserves_key k 5)(function_body guestFn_frame_open))registered_handler_keys=true.
Proof. vm_compute;reflexivity. Qed.

(* frame_open keeps C for the existing frames. *)



Import Qze86 Qz2c5 Qz10ff Qz18a0 Qz55 Qz81.
(* The snapshot and resume-record stores after frame_open keep C up to the frame_start entry. *)



Import Qz18a1 Qze63 Qz2ee Qz3c8 Qz3db Qz3c9 Qz3dc Qz473 Qz18 Qz1980 Qz18ac Qz17c Qz8b3 Qz3e4 Qz3de.
Local Example handler_registered_keys:forallb(fun k=>call_global_check k(preserves_key k 5)exception_fn)registered_handler_keys=true.
Proof. vm_compute;reflexivity. Qed.

Definition reserved_packets {F}(x:state 64 F) bs tx msg fence first frames:=
reserved_chain x bs tx msg fence first frames /\forall p r,List.In(p,r)frames ->full_packet x p r.

(* frame_start keeps C for older frames, given its prologue does. *)



(* A freshly pushed scratch-only child joins C. *)
Lemma reserved_cons {F}(s:state 64 F) bs tx msg fence first frames child rec:
reserved_chain s bs tx msg fence first frames ->(forall a,owned_packet_cell s child a ->scratchStart<=w2n a) ->
reserved_chain s bs tx msg fence first((child,rec)::frames).
Proof.
intros(owns & Rt & Res) Scr;exists owns;split;[exact Rt|].
intros p r[E|I] b len Seg;[injection E as E1 E2;subst p r;exfalso;exact(scratch_owned_no_relocation s child b len Scr Seg)|exact(Res p r I b len Seg)].
Qed.

Import Qz15b0 Qzddd.
(* Relocated-segment witnesses transport through kept owned handle and header cells. *)
Lemma relocated_back {F}(s t:state 64 F) p r b len:
full_packet s p r ->(forall a,owned_packet_cell s p a ->memory t a=memory s a) ->
relocated_segment t p b len ->relocated_segment s p b len.
Proof.
intros Pk Kp(tab & keys & nodes & ord & cap & T136 & K & N & O & C & Small & Heap & Eb & L).
destruct Pk as(tab0 & keys0 & nodes0 & ord0 & cap0 & size0 & stride0 & P136 & _ & Order & _).
pose proof Order as(_ & _ & _ & _ & Top).
assert(Room:w2n tab0+88<=dimword 64)by(pose proof(w2n_lt p);lia).
assert(A136:owned_packet_cell s p(p+n2w 136)%w)by(left;exists tab0;split;[exact P136|right;left;reflexivity]).
assert(E136:gas_cell t p 136=gas_cell s p 136)by(unfold gas_cell;exact(Kp _ A136)).
rewrite E136,P136 in T136;injection T136 as <-.
assert(Hd:forall i,i<88 ->gas_cell t tab0 i=gas_cell s tab0 i).
{ intros i Li;unfold gas_cell;apply Kp;left;exists tab0;split;[exact P136|right;right;left].
rewrite frame_slot_offset by lia;lia. }
exists tab0,keys,nodes,ord,cap;rewrite <-!Hd by lia.
split;[exact P136|split;[exact K|split;[exact N|split;[exact O|split;[exact C|split;[exact Small|split;[exact Heap|split;[exact Eb|exact L]]]]]]]].
Qed.

(* C across a heap-growing step (table_heap_frame) that keeps the listed frames' owned cells. *)
Theorem reserved_heap_step {F}(s t:state 64 F) bs tx msg fence first hp top frames:
reserved_chain s bs tx msg fence first frames ->(forall p r,List.In(p,r)frames ->full_packet s p r) ->
table_heap_frame s t hp top ->
(forall p r,List.In(p,r)frames ->forall a,owned_packet_cell s p a ->memory t a=memory s a) ->
reserved_chain t bs tx msg fence first frames.
Proof.
intros(owns & Rt & Res) Full[H Top Al Size BG TG Dom Byte Older] Keep.
exists owns;split;[exact(reserved_tables_across_older_frame s t bs tx msg fence first hp top owns Rt H Top Al Size BG TG Dom Byte Older)|].
intros p r I b len Seg;exact(Res p r I b len(relocated_back s t p r b len(Full p r I)(Keep p r I)Seg)).
Qed.

Import Qz18ba Qz18b9 Qz3de.
(* The transfer-log emitter keeps C and the listed frames' packets (heap may grow). *)
Theorem emitter_reserved {F}(en t:state 64 F) hp ret bs tx msg fence first frames:
mapped en ->global_word en(strlit "vm_system_address") ->heap_ptr_at en hp ->aligned 3 hp ->w2n hp<=w2n heap_limit ->
first_append_layout en ->evaluate(function_body guestFn_emit_transfer_log,en)=(Some(panSem.Return ret),t) ->
reserved_packets en bs tx msg fence first frames ->(forall p r,List.In(p,r)frames ->frame_record p) ->
(forall p r,List.In(p,r)frames ->forall a,owned_packet_cell en p a ->w2n r+104<=w2n a ->memory t a=memory en a) ->
reserved_packets t bs tx msg fence first frames.
Proof.
intros M Sys H Al Max Layout Run(C & Full) Frs High.
pose proof(transfer_log_older_words en t hp ret M Sys H Max Layout Run)as Older.
destruct(transfer_log_heap_frame en t _ hp ret ltac:(left;reflexivity) M H Al Max Run Older)as(top & Th & _ & _).
assert(Keep:forall p r,List.In(p,r)frames ->forall a,owned_packet_cell en p a ->memory t a=memory en a).
{ intros p r I a A;destruct(pair_cells_above en p r hp(full_pair en p r(Full p r I))H(Frs p r I)a A)as[B|B];
[exact(Older a B)|exact(High p r I a A B)]. }
split;[exact(reserved_heap_step en t bs tx msg fence first hp top frames C Full Th Keep)|].
destruct Th as[H0 Top Al2 Size BG TG Dom Byte Ow].
pose proof(mapped_preserved _ _ _ _ Run M)as Mt.
intros p r I;apply(full_packet_frame en t p r(Full p r I)(mapped_addrs en t M Mt));[|exact(Keep p r I)].
intros low(h & Hh & L);exists top;unfold heap_ptr_at in H,H0;rewrite H in Hh;injection Hh as <-;split;[exact Top|lia].
Qed.

(* reserved_step also carrying the listed frames' full packets. *)
Theorem reserved_packets_step {F}(s t:state 64 F) bs tx msg fence first(hp sp:word 64)frames:
reserved_packets s bs tx msg fence first frames ->mapped s ->mapped t ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->
(forall p r,List.In(p,r)frames ->frame_record p /\w2n sp<=w2n r+104) ->
be t=be s ->(forall k,List.In k registered_handler_keys ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->
(forall a,w2n a<scratchStart ->memory t a=memory s a) ->(forall a,w2n sp<=w2n a ->memory t a=memory s a) ->
reserved_packets t bs tx msg fence first frames.
Proof.
intros(C & Full) Ms Mt Hp Lim Frs Be Keys Low High.
assert(Frames:forall p r,List.In(p,r)frames ->full_packet s p r /\frame_record p /\w2n sp<=w2n r+104)
by(intros p r I;exact(conj(Full p r I)(Frs p r I))).
pose proof(packets_kept_by_split s t hp sp frames Hp Lim Frames Low High)as Keep.
split;[exact(reserved_step s t bs tx msg fence first hp sp frames C Hp Lim Frames(mapped_addrs s t Ms Mt)Be Keys Low High)|].
intros p r I;apply(full_packet_frame s t p r(Full p r I)(mapped_addrs s t Ms Mt));[|exact(Keep p r I)].
intros low(h & H & L);exists h;rewrite(Keys(strlit "heap_ptr")ltac:(left;reflexivity));exact(conj H L).
Qed.

(* Push steps returning reserved_packets (C plus the listed frames' full packets). *)
Theorem frame_open_packets {F}(s t:state 64 F) parent kind msg hp fp sp len gas bank ret bs tx msgR fence first frames:
mapped s ->empty_word s ->arena_pointers s hp fp sp ->ordered_arenas hp fp sp ->
(w2n msg+176<=w2n fp \/w2n sp<=w2n msg) ->w2n msg+176<=dimword 64 ->
gas_cell s msg 120=panSem.Word len ->w2n len+63<dimword 64 ->gas_cell s msg 40=panSem.Word gas ->gas_cell s msg 48=panSem.Word bank ->
FLOOKUP(globals s)(strlit "ev")=Some(ValWord parent) ->continuation_word s ->
has_word s(strlit "kind")kind ->has_word s(strlit "msg")msg ->
evaluate(function_body guestFn_frame_open,s)=(Some(panSem.Return ret),t) ->
reserved_packets s bs tx msgR fence first frames ->
(forall p r,List.In(p,r)frames ->frame_record p /\w2n sp<=w2n r+104) ->
reserved_packets t bs tx msgR fence first frames.
Proof.
intros M Em Ar Ord Place Room L120 Lr L40 L48 Ev Cont K Ms Run C Frames.
assert(Lt:w2n(load_table(memory s)msg 120)+63<dimword 64)by(unfold load_table;unfold gas_cell in L120;rewrite L120;exact Lr).
destruct(opening_heap_frame s t parent kind msg hp fp sp ret M Em Ar Ord Place Room Lt Ev Cont K Ms Run)as(_ & Low & _).
pose proof Ar as(Hp & Fp & Sp).
pose proof Ord as(_ & HpLim & _ & FS & _).
destruct(frame_open_disjoint_memory s t parent kind msg fp sp len gas bank ret M Ev Cont K Ms Fp Sp FS Place Room L120 Lr L40 L48 Run)
as(child & Far & _).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Be & _).
assert(Keys:forall k,List.In k registered_handler_keys ->FLOOKUP(globals t)k=FLOOKUP(globals s)k).
{ intros k H;pose proof open_registered_keys as Checked;rewrite forallb_forall in Checked.
exact(full_globals_sound k _ (preserves_key_sound k 5) _ (Checked k H) s t _ (proj1 M) Run). }
exact(reserved_packets_step s t bs tx msgR fence first hp sp frames C M(mapped_preserved _ _ _ _ Run M)Hp ltac:(change(w2n heap_limit)with scratchStart;lia) Frames Be Keys Low(Far Em)).
Qed.

Theorem after_open_packets {F} root(start s t:state 64 F) rec ret bs tx msg fence first(hp:word 64)frames:
reached root start after_open s ->mapped s ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->
scalar_locals s(strlit "csnap"::resume_args) ->evaluate(after_open,s)=(Some(panSem.Return ret),t) ->
scratchStart<=w2n rec ->w2n rec+104<dimword 64 ->
reserved_packets s bs tx msg fence first frames ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->
(forall p r,List.In(p,r)frames ->frame_record p /\w2n rec+104<=w2n r+104) ->
exists(entry final:state 64 F)out,reached root start(function_body guestFn_frame_start)entry /\mapped entry /\
globals entry=globals s /\(forall a,~resume_record_cells rec a ->memory entry a=memory s a) /\
evaluate(function_body guestFn_frame_start,entry)=(Some(panSem.Return out),final) /\memory_globals t=memory_globals final /\
reserved_packets entry bs tx msg fence first frames.
Proof.
intros Path Map Rec Keys Run Lo Room C Hp Lim Frames.
destruct(resume_record_frame root start s t rec ret Path Map Rec Keys Run)as(entry & final & out & Re & Me & G & _ & _ & Keep & Body & End).
exists entry,final,out;split;[exact Re|split;[exact Me|split;[exact G|split;[exact Keep|split;[exact Body|split;[exact End|]]]]]].
assert(Out:forall a,(w2n a<scratchStart \/w2n rec+104<=w2n a) ->~resume_record_cells rec a).
{ intros a Ra(off & Off & ->);rewrite frame_slot_offset in Ra by lia;lia. }
apply(reserved_packets_step s entry bs tx msg fence first hp(rec+n2w 104)%w frames C Map Me Hp Lim).
- intros p r I;destruct(Frames p r I)as(Fr & B);rewrite frame_slot_offset by lia;auto.
- rewrite(reached_byte_order _ _ _ _ Re),(reached_byte_order _ _ _ _ Path);reflexivity.
- intros k _;rewrite G;reflexivity.
- intros a A;apply Keep,Out;left;exact A.
- intros a A;apply Keep,Out;right;rewrite frame_slot_offset in A by lia;exact A.
Qed.

Theorem frame_start_packets {F}(s t:state 64 F) ev rec ret bs tx msg fence first frames:
mapped s ->empty_word s ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->
frame_record ev ->w2n rec+104<=w2n ev ->scratchStart<=w2n rec ->
(forall en z rr,reached(function_body guestFn_frame_start)s prologue en ->state_frame en=state_frame s ->
evaluate(prologue,en)=(rr,z) ->finish_or_error rr ->reserved_packets en bs tx msg fence first frames ->reserved_packets z bs tx msg fence first frames) ->
reserved_packets s bs tx msg fence first frames ->(forall p r,List.In(p,r)frames ->frame_record p /\w2n ev+280<=w2n r+104) ->
evaluate(function_body guestFn_frame_start,s)=(Some(panSem.Return ret),t) ->reserved_packets t bs tx msg fence first frames.
Proof.
intros M Empty Ev Cur Fr Gap Rlow Pro Cs Frames Run.
destruct(frame_start_bound_result _ _ _ (proj1 M) Run)as(en & z & before & last & Entry & C & Site & Path & Tail & End).
assert(Men:mapped en)by(change(mapped(state_frame en));rewrite Entry;exact M).
assert(Mem:memory en=memory s)by exact(f_equal memory Entry).
assert(Glo:globals en=globals s)by exact(f_equal globals Entry).
assert(Cen:reserved_packets en bs tx msg fence first frames).
{ destruct Cs as(Cc & Pk);split.
- apply(reserved_chain_frame s en bs tx msg fence first frames Cc Pk);
[exact(f_equal memaddrs Entry)|exact(f_equal be Entry)|intros k _;rewrite Glo;reflexivity|intros a _;rewrite Mem;reflexivity|intros p r _ a _;rewrite Mem;reflexivity].
- intros p r I;exact(proj1(packet_mg_transfer s en p r ltac:(unfold memory_globals;rewrite Mem,Glo;reflexivity)M Men(Pk p r I))). }
assert(Bind:forall r,evaluate(prologue,en)=(r,z) ->FLOOKUP(globals z)(strlit "ev")=Some(ValWord ev) /\
FLOOKUP(globals z)(strlit "cur_cont")=Some(ValWord rec)).
{ intros r B;split.
- transitivity(FLOOKUP(globals en)(strlit "ev"));[exact(run_keeps_key _ _ (proj1 active_writer_table)(prologue,en) C (proj1 prologue_keeps_active_pair) r z B)|rewrite Glo;exact Ev].
- transitivity(FLOOKUP(globals en)(strlit "cur_cont"));[exact(run_keeps_key _ _ (proj2 active_writer_table)(prologue,en) C (proj2 prologue_keeps_active_pair) r z B)|rewrite Glo;exact Cur]. }
assert(Mid:exists rr,evaluate(prologue,en)=(rr,z) /\finish_or_error rr /\
FLOOKUP(globals before)(strlit "cur_cont")=Some(ValWord rec) /\
(forall k,List.In k registered_handler_keys ->FLOOKUP(globals before)k=FLOOKUP(globals z)k) /\
memaddrs before=memaddrs z /\be before=be z /\
forall a,handler_outside ev rec a ->memory before a=memory z a).
{ destruct Path as[(v & B & _ & S)|(v & handler & B & Err & S & Ch & Catch)].
- exists(Some(panSem.Return v));rewrite(f_equal globals S:globals before=globals z),(f_equal memory S:memory before=memory z).
split;[exact B|split;[exact Logic.I|split;[exact(proj2(Bind _ B))|split;[reflexivity|split;[exact(f_equal memaddrs S)|split;[exact(f_equal be S)|intros a _;reflexivity]]]]]].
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
destruct(exception_frame_keys st u ev rec err rv registered_handler_keys handler_registered_keys Mst Em V R Fr Gap Loc Hand)as(Keys & Safe).
destruct(handler_stops_pc st u ev rec rv (proj1 Mst) V R Hand)as(_ & Cu & _).
destruct(evaluate_invariants _ _ _ _ Hand)as(Du & _ & Bu & _).
exists(Some(panSem.Exception(strlit "EvmErr")v));
rewrite(f_equal globals Res:globals before=globals u),(f_equal memory Res:memory before=memory u),
(f_equal memaddrs Res:memaddrs before=memaddrs u),(f_equal be Res:be before=be u).
split;[exact B|split;[reflexivity|split;[exact Cu|split;[|split;[|split]]]]].
+ intros k H;rewrite(Keys k H);exact(f_equal(fun g=>FLOOKUP g k)Gs).
+ rewrite Du;exact(f_equal memaddrs Hst).
+ rewrite Bu;exact(f_equal be Hst).
+ intros a Away;rewrite(Safe a Away);exact(f_equal(fun m=>m a)(f_equal memory Hst:memory st=memory z)). }
destruct Mid as(rr & B & Flow & Rb & Kb & Db & Bb & Mb).
destruct(startup_tail_writes _ _ _ _ Rb Tail)as(G & W).
destruct(evaluate_invariants _ _ _ _ Tail)as(Dt & _ & Bt & _).
pose proof(Pro en z rr Site Entry B Flow Cen)as(Cz & Pz).
pose proof Cz as(owns & Rt & _).
pose proof Rt as(hz & _ & _ & _ & Hz & _ & HzLim & _).
pose proof Fr as(Pf & Roof & _);change scratchEnd with 2965299200 in Roof;change(scratchStart<=w2n ev)in Pf.
assert(Off:forall i,i<=280 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
assert(R32:w2n(rec+n2w 32)%w=w2n rec+32)by(apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
assert(Away:forall a,(w2n a<scratchStart \/w2n ev+280<=w2n a) ->handler_outside ev rec a).
{ intros a A;split;[intros i I E;subst a;destruct I as[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]];rewrite Off in A by lia;lia
|intro E;subst a;rewrite R32 in A;lia]. }
assert(Kt:forall a,(w2n a<scratchStart \/w2n ev+280<=w2n a) ->memory t a=memory z a).
{ intros a A;rewrite(f_equal memory End:memory t=memory last),<-(Mb a(Away a A)).
destruct W as[->|(_ & Safe)];[reflexivity|exact(Safe a(proj2(Away a A)))]. }
pose proof(mapped_preserved _ _ _ _ B Men)as Mz.
apply(reserved_packets_step z t bs tx msg fence first hz(ev+n2w 280)%w frames(conj Cz Pz)Mz(mapped_preserved _ _ _ _ Run M)Hz HzLim).
- intros p r I;destruct(Frames p r I)as(Fp & Lp);rewrite Off by lia;exact(conj Fp Lp).
- rewrite(f_equal be End:be t=be last),Bt;exact Bb.
- intros k H;rewrite(f_equal globals End:globals t=globals last),G;exact(Kb k H).
- intros a A;apply Kt;left;exact A.
- intros a A;apply Kt;right;rewrite Off in A by lia;exact A.
Qed.

Import Qz1866.
(* C across the active frame's own-table htab_set (possible growth), given the older frames' packet cells are kept. *)



(* C restricts to any sub-list of frames (drop the popped child). *)
Lemma reserved_chain_sub {F}(s:state 64 F) bs tx msg fence first frames frames':
reserved_chain s bs tx msg fence first frames ->(forall x,List.In x frames' ->List.In x frames) ->
reserved_chain s bs tx msg fence first frames'.
Proof. intros(owns & Rt & Res) Sub;exists owns;split;[exact Rt|intros p r I;exact(Res p r(Sub _ I))]. Qed.

(* A relocated-segment witness transports when only the handle +136 and the header words 32/40/48/80 are kept. *)
Lemma relocated_back_five {F}(s t:state 64 F) p tab b len:
gas_cell s p 136=panSem.Word tab ->memory t(p+n2w 136)%w=memory s(p+n2w 136)%w ->
(forall i,List.In i[32;40;48;80] ->memory t(tab+n2w i)%w=memory s(tab+n2w i)%w) ->
relocated_segment t p b len ->relocated_segment s p b len.
Proof.
intros P136 K136 Kh(tab' & keys & nodes & ord & cap & T136 & K & N & O & C & Small & Heap & Eb & L).
unfold gas_cell in *;rewrite K136,P136 in T136;injection T136 as <-.
rewrite(Kh 32 ltac:(cbn;auto))in K;rewrite(Kh 40 ltac:(cbn;auto))in N;rewrite(Kh 48 ltac:(cbn;auto))in O;rewrite(Kh 80 ltac:(cbn;auto))in C.
exists tab,keys,nodes,ord,cap;unfold gas_cell;auto 10.
Qed.

(* C transports from an iteration start to its finish_dispatch view (heap floor + layout witness at u). *)
End Qz1981.

Module Qz1982.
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
Import Qz1377 Qz1376 Qz1375 Qz1374 Qz670 Qz64c Qz6c0.
Import Qz1867 Qz3d1 Qz3b9 Qz136c Qz1279.
Import Qz1369 Qz1372 Qz136f.
Import Qz157c Qz4b7 Qz188a Qze93 Qze6f Qz1597.
Import Qz3 Qz5 Qz1 Qz2c8 Qz2b5 Qz17b Qz2c Qz899 Qz8b0 Qz378 Qzde Qz4a Qzd4 Qz8b1 Qz8b5 Qz1bd Qz1da Qz1a9 Qz1b3 Qz81 Qz54.
Import Parameters.
Import Qz8b6 Qzd65 Qzd66 Qzddd Qz18 Qz17c ProtectedGlobal Qz17a Qze3.
Import Qz3c8.
Import Qz8c Qzd4.
Import Qze67 Qze6a Qze68 Qz173 Qz479 Qz31e Qze50 Qzdf7 Qz2ac Qz120 Qzdb Qze1.
Import Qz2ee Qz2c2 Qz1a9 Qze65 Qz10 Qzc Qz477.
Import Qze73 Qze71.
Import Qzf02 Qz4f6.
Import Qzf21 Qzf22 Qzf25.
Import Qzf26.
Import Qz1598 Qz1599.
Import Qz1888 Qz1885.
Import Qz3ca Qz3be Qz4b6 Qz3b9 Qz2ec.
Import Qz188b Qz1889.
Import Qz1577 Qz1576 Qzdde Qze6c.
Import Qze6b Qz4eb Qz4e9 Qzf2 Qz63 Qz2c0 Qz4a.
Import Qz55 Qz4be Qz4b9 Qz4bf Qz4bd Qz4bc Qz50 Qz51 Qz3d2 Qz149.
Import Qz1596 Qze91.
Import Qze72 Qzf64.
Import Qzfb1 Qz1886 Qz1881 Qz1882.
Import Qz1887 Qz188e Qz1867 Qz1376 Qz136f Qz1375 Qz1374 Qz136c Qz670 Qze66 Qze6e Qzf23 Qze6d Qz3ab Qz159 Qz4f Qz2b5 Qz1369 Qz1372 Qz4b7 Qz188a Qze93 Qze6f Qz1597 Qz4c4 Qz4c0 Qzf24 Qz473.
Import Qz190 Qz4c6 Qz8b1.
Import Qze63 Qz3c9 Qz1893.
Import Qz188c Qz1895 Qz1894 Qz1981 Qz1377.

Open Scope N_scope.

Definition segQ {F}(Q:word 64->N->Prop)(x:state 64 F)(ev:word 64):=forall b len,relocated_segment x ev b len ->Q b len.

(* packet_state_precise also carries the active segments back to a fixed predicate. *)
Theorem packet_state_preciseQ {F}(Q:word 64->N->Prop)(s t:state 64 F) root stack ev rec tail hp:
nested_frames root stack ((ev,rec)::tail) ->packet_state s ev rec tail ->heap_ptr_at s hp ->
memaddrs t=memaddrs s ->(forall low,allocated_through low(globals s) ->allocated_through low(globals t)) ->
(forall a,owned_packet_cell s ev a ->memory t a=memory s a) ->
(forall a,w2n ev+280<=w2n a ->memory t a=memory s a) ->
(forall p r b len,List.In(p,r)tail ->relocated_segment s p b len ->forall a,contained_word b len a ->memory t a=memory s a) ->
segQ Q s ev ->packet_state t ev rec tail /\segQ Q t ev.
Proof.
intros N Ps Hp Dom Mono Own High Seg Sq;split;[exact(packet_state_precise s t root stack ev rec tail hp N Ps Hp Dom Mono Own High Seg)|].
intros b len R;apply Sq;exact(relocated_back s t ev rec b len(proj1 Ps)Own R).
Qed.

Theorem swap_keeps_packetQ {F}(Q:word 64->N->Prop)(s t:state 64 F) root stack ev rec tail i j sp hp rv:
nested_frames root stack ((ev,rec)::tail) ->packet_state s ev rec tail ->heap_ptr_at s hp ->mapped s ->
has_word s(strlit "i")i ->has_word s(strlit "j")j ->gas_cell s ev 16=panSem.Word sp ->w2n i<w2n sp ->w2n j<w2n sp ->
executing_stack_state s ev rec ->
(forall base cap,gas_cell s ev 8=panSem.Word base ->gas_cell s ev 232=panSem.Word cap ->
(forall l,gas_cell s ev 88=panSem.Word l ->w2n l+24<=w2n base) \/w2n base+32*w2n cap<=w2n rec+104) ->
evaluate(function_body guestFn_stack_swap_positions,s)=(Some(panSem.Return rv),t) ->segQ Q s ev ->packet_state t ev rec tail /\segQ Q t ev.
Proof.
intros N Ps Hp M I J Height Li Lj ((Ev & R & Empty & Placed) & Bank & Record) Place Run.
destruct(nested_frame_geometry _ _ _ N)as((Fe & Gap & _) & _).
destruct Placed as(b & h & c & fp & top & B & H & C & Size & Limit & Floor & Fit & Top & Fpt & Lo & Order & End).
rewrite Height in H;injection H as <-.
destruct(swap_positions_memory s t ev i j sp b c rv M Fe Ev I J Height B Fit Size Li Lj Run)as(G & Keep).
pose proof Ps as(Act & Tl & _).
apply(packet_state_preciseQ Q s t root stack ev rec tail hp N Ps Hp).
- exact(proj1(evaluate_invariants _ _ _ _ Run)).
- intros low A;unfold allocated_through in *;rewrite G;exact A.
- intros a A;apply Keep;unfold outside_interval.
destruct(bank_misses_packet s ev rec b(w2n c)hp(full_pair s ev rec Act)Fe Hp Floor Fit (Place b c B C) a A)as[X|X];lia.
- intros a A;apply Keep;unfold outside_interval;lia.
- intros p r b0 len In Rs a Cw;apply Keep;unfold outside_interval.
destruct(reserved_allocated s p r b0 len a(full_pair s p r(Tl p r In))Rs Cw)as(h2 & H2 & Lo2 & Hi2).
change(w2n heap_limit)with scratchStart in Hi2;left;lia.
Qed.

Theorem stack_phrase_packetQ {F}(Q:word 64->N->Prop)stmt(s t:state 64 F) root stack ev rec tail l hp fuel r:
checked_effects(effect_function stack_effect fuel)stmt=true ->mapped s ->
nested_frames root stack ((ev,rec)::tail) ->packet_state s ev rec tail ->heap_ptr_at s hp ->
executing_stack_words s ev rec ->gas_cell s ev 88=panSem.Word l ->bank_placement s ev rec l ->
evaluate(stmt,s)=(r,t) ->launch_flow r ->segQ Q s ev ->packet_state t ev rec tail /\segQ Q t ev.
Proof.
intros Check M N Ps Hp Live L88 Place Run Flow.
destruct(nested_frame_geometry _ _ _ N)as((Fe & Gap & _) & _).
pose proof Ps as(Act & Tl & _).
pose proof Live as((Ev & Cur & Empty & St) & Bank & Rx).
pose proof St as(base & sp & cap & fp & top & B & S & C & Size & Limit & Low & Fit & Hpt & Lo & Floor & Ordered & Top).
pose proof Fe as(Pf & Roof & _);change scratchEnd with 2965299200 in Roof;change(scratchStart<=w2n ev)in Pf.
destruct(stack_phrase_catalog_footprint stmt s t ev rec fuel r Check M Fe(proj1 Live) Run Flow)as(_ & Keys & _).
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
assert(Ba:forall a,(w2n a+8<=w2n base \/w2n base+32*w2n cap<=w2n a) ->bank_apart s ev a).
{ intros a X b c Bb Cc;rewrite B in Bb;injection Bb as <-;rewrite C in Cc;injection Cc as <-;exact X. }
assert(KeepC:forall a,kept_class ev rec a ->bank_apart s ev a ->memory t a=memory s a)
by(intros a K A;exact(stack_phrase_kept stmt s t ev rec fuel r a Check M Fe Gap Live A K Run Flow)).
assert(Kc:forall a,(w2n a+8<=scratchStart \/(w2n rec+104<=w2n a /\(w2n a<w2n ev \/w2n ev+280<=w2n a))) ->kept_class ev rec a).
{ intros a [X|(X & Y)];split;[left;exact X| |right;exact X|];intros i I E;subst a;
destruct I as[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]];rewrite Off in * by lia;lia. }
apply(packet_state_preciseQ Q s t root stack ev rec tail hp N Ps Hp).
- exact(proj1(evaluate_invariants _ _ _ _ Run)).
- intros low(h & H & Bd);exists h;rewrite(Keys(strlit "heap_ptr") ltac:(cbv[catalog_leaf_keys handler_global_keys catalog_opcode_keys table_global_keys];cbn;auto 8));exact(conj H Bd).
- intros a A.
pose proof(bank_misses_packet s ev rec base(w2n cap)hp(full_pair s ev rec Act)Fe Hp Low Fit
ltac:(destruct(Place base cap B C)as[P|P];[left;intros l' L';rewrite L88 in L';injection L' as <-;exact P|right;exact P]) a A)as Bm.
apply KeepC;[|exact(Ba a Bm)].
destruct(active_cell_shape s ev rec hp a(full_pair s ev rec Act)Fe Hp A)as[X|[X|[->| ->]]].
+ apply Kc;left;exact X.
+ apply Kc;right;split;[exact(proj1 X)|left;exact(proj2 X)].
+ split;[right;rewrite Off by lia;lia|intros i I E;apply(f_equal(@w2n 64))in E;destruct I as[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]];rewrite !Off in E by lia;lia].
+ split;[right;rewrite Off by lia;lia|intros i I E;apply(f_equal(@w2n 64))in E;destruct I as[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]];rewrite !Off in E by lia;lia].
- intros a A;apply KeepC;[apply Kc;right;split;[lia|right;exact A]|apply Ba;right;lia].
- intros p q b len In Rs a Cw.
destruct(reserved_allocated s p q b len a(full_pair s p q(Tl p q In))Rs Cw)as(h & _ & Lo2 & Hb).
change(w2n heap_limit)with scratchStart in Hb.
apply KeepC;[apply Kc;left;lia|apply Ba;left;lia].
Qed.

Theorem exception_keeps_packetQ {F}(Q:word 64->N->Prop)(s t:state 64 F) root stack ev rec tail hp err rv:
nested_frames root stack ((ev,rec)::tail) ->packet_state s ev rec tail ->heap_ptr_at s hp ->mapped s ->
empty_word s ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->
scratchStart<=w2n rec ->has_word s(strlit "err")err ->
evaluate(exception_fn,s)=(Some(panSem.Return rv),t) ->segQ Q s ev ->packet_state t ev rec tail /\segQ Q t ev.
Proof.
intros N Ps Hp M Em Ev Cur Rlow Err Run.
destruct(nested_frame_geometry _ _ _ N)as((Fe & Gap & _) & _).
pose proof Ps as(Act & Tl & _).
destruct(exception_frame_keys s t ev rec err rv [strlit "heap_ptr"] ltac:(vm_compute;reflexivity) M Em Ev Cur Fe Gap Err Run)as(Keys & Keep).
pose proof Fe as(Pf & Roof & _);change scratchEnd with 2965299200 in Roof;change(scratchStart<=w2n ev)in Pf.
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
assert(R32:w2n(rec+n2w 32)%w=w2n rec+32)by(apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
assert(Gen:forall x,(w2n x<w2n rec \/w2n ev+280<=w2n x) ->handler_outside ev rec x).
{ intros x X;split;[intros i I E;subst x;destruct I as[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]];rewrite Off in X by lia;lia|intro E;subst x;rewrite R32 in X;lia]. }
apply(packet_state_preciseQ Q s t root stack ev rec tail hp N Ps Hp).
- exact(proj1(evaluate_invariants _ _ _ _ Run)).
- intros low(h & H & Bd);exists h;rewrite(Keys _ (or_introl eq_refl));exact(conj H Bd).
- intros a A;exact(Keep a(cell_handler_outside s ev rec hp a(full_pair s ev rec Act)Fe Hp Rlow A)).
- intros a A;apply Keep,Gen;right;exact A.
- intros p q b len In Rs a Cw;apply Keep,Gen;left.
destruct(reserved_allocated s p q b len a(full_pair s p q(Tl p q In))Rs Cw)as(h & _ & Lo2 & Hb).
change(w2n heap_limit)with scratchStart in Hb;lia.
Qed.
End Qz1982.

Module Qz1983.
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
Import Qz1377 Qz1376 Qz1375 Qz1374 Qz670 Qz64c Qz6c0.
Import Qz1867 Qz3d1 Qz3b9 Qz136c Qz1279.
Import Qz1369 Qz1372 Qz136f.
Import Qz157c Qz4b7 Qz188a Qze93 Qze6f Qz1597.
Import Qz3 Qz5 Qz1 Qz2c8 Qz2b5 Qz17b Qz2c Qz899 Qz8b0 Qz378 Qzde Qz4a Qzd4 Qz8b1 Qz8b5 Qz1bd Qz1da Qz1a9 Qz1b3 Qz81 Qz54.
Import Parameters.
Import Qz8b6 Qzd65 Qzd66 Qzddd Qz18 Qz17c ProtectedGlobal Qz17a Qze3.
Import Qz3c8.
Import Qz8c Qzd4.
Import Qze67 Qze6a Qze68 Qz173 Qz479 Qz31e Qze50 Qzdf7 Qz2ac Qz120 Qzdb Qze1.
Import Qz2ee Qz2c2 Qz1a9 Qze65 Qz10 Qzc Qz477.
Import Qze73 Qze71.
Import Qzf02 Qz4f6.
Import Qzf21 Qzf22 Qzf25.
Import Qzf26.
Import Qz1598 Qz1599.
Import Qz1888 Qz1885.
Import Qz3ca Qz3be Qz4b6 Qz3b9 Qz2ec.
Import Qz188b Qz1889.
Import Qz1577 Qz1576 Qzdde Qze6c.
Import Qze6b Qz4eb Qz4e9 Qzf2 Qz63 Qz2c0 Qz4a.
Import Qz55 Qz4be Qz4b9 Qz4bf Qz4bd Qz4bc Qz50 Qz51 Qz3d2 Qz149.
Import Qz1596 Qze91.
Import Qze72 Qzf64.
Import Qzfb1 Qz1886 Qz1881 Qz1882.
Import Qz1887 Qz188e Qz1867 Qz1376 Qz136f Qz1375 Qz1374 Qz136c Qz670 Qze66 Qze6e Qzf23 Qze6d Qz3ab Qz159 Qz4f Qz2b5 Qz1369 Qz1372 Qz4b7 Qz188a Qze93 Qze6f Qz1597 Qz4c4 Qz4c0 Qzf24 Qz473.
Import Qz190 Qz4c6 Qz8b1.
Import Qze63 Qz3c9 Qz1893.
Import Qz188c Qz1895 Qz1894 Qz1981 Qz1377.

Open Scope N_scope.

Import Qz15b0 Qz1784 Qz1981 Qz1376 Qzf0d.
Import Qz6aa Qz8c5 Qzd65 Qzc0c Qze97 Qz1321 Qze99.
Local Opaque guest_table guestAst evaluate.
Local Opaque guest_table guestAst evaluate.

(* Lookup layout cells of the runtime rows bound at the LOG entry state. *)
Definition frozen_lookup {F}(en:state 64 F)(hp0:word 64) bs tx msg owns a:=exists old fresh warm,
List.Forall2(represents_block_row en bs)(block_rows++[account_index_table])old /\
List.Forall2(represents_block_row en tx)tx_rows fresh /\List.Forall2(represents_block_row en msg)message_access_rows warm /\
reusable_instance_group en hp0 owns((old++fresh)++warm) /\lookup_layout_cell bs tx msg((old++fresh)++warm)a.

Lemma frozen_lookup_below {F}(en:state 64 F) hp0 bs tx msg fence first owns:
runtime_tables_owning en bs tx msg fence first owns ->heap_ptr_at en hp0 ->
forall a,frozen_lookup en hp0 bs tx msg owns a ->w2n a+8<=w2n hp0.
Proof.
intros(h & old0 & fresh0 & warm0 & H & Ah & Hi & BsFit & TxFit & Floor & Top & First & Bs & Ts & Block & Tx & Warm & Gr0 & Unique & Bounds) Ptr.
unfold heap_ptr_at in Ptr,H;rewrite Ptr in H;injection H as <-.
intros a(old & fresh & warm & B0 & T0 & W0 & Gr & [B|[T|[Msg|(r & b & n & I & Seg & Cell)]]]);unfold contained_word in *;try lia.
destruct(proj1(proj1 Gr r I))as(Base & Width & Wide & Live).
destruct(reusable_table_contents_segments en hp0 _ _ _ _ Live Base Wide b n Seg)as(_ & _ & End);lia.
Qed.

(* The reserved chain at any later state, rebuilt from the entry chain with frozen lookup and frame cells. *)
Lemma chain_from_entry {F}(en x:state 64 F) hp0 stop bs tx msg fence first frames owns:
runtime_tables_owning en bs tx msg fence first owns ->
(forall p r,List.In(p,r)frames ->forall b len,relocated_segment en p b len ->owns b len /\w2n msg+176<=w2n b) ->
(forall p r,List.In(p,r)frames ->full_packet en p r) ->
heap_ptr_at en hp0 ->heap_ptr_at x stop ->aligned 3 stop ->w2n hp0<=w2n stop<=w2n heap_limit ->
FLOOKUP(globals x)(strlit "bs")=FLOOKUP(globals en)(strlit "bs") ->FLOOKUP(globals x)(strlit "ts")=FLOOKUP(globals en)(strlit "ts") ->
memaddrs x=memaddrs en ->be x=be en ->
(forall a,frozen_lookup en hp0 bs tx msg owns a ->memory x a=memory en a) ->
(forall p r,List.In(p,r)frames ->forall tab,gas_cell en p 136=panSem.Word tab ->
memory x(p+n2w 136)%w=memory en(p+n2w 136)%w /\forall i,List.In i[32;40;48;80] ->memory x(tab+n2w i)%w=memory en(tab+n2w i)%w) ->
reserved_chain x bs tx msg fence first frames.
Proof.
intros Rt Res Full H0 Hx Al Span BG TG Dom Be Kl Five.
exists owns;split.
- apply(reserved_tables_across_layout_frame en x bs tx msg fence first hp0 stop owns Rt H0 Hx Al Span BG TG Dom Be).
intros o f w B T W G a A;apply Kl;exists o,f,w;auto.
- intros p r I b len Seg.
destruct(Full p r I)as(tab & keys & nodes & ord & cap & size & stride & P136 & _).
destruct(Five p r I tab P136)as(K136 & Kh).
exact(Res p r I b len(relocated_back_five en x p tab b len P136 K136 Kh Seg)).
Qed.
End Qz1983.

Module Qz1984.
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
Import Qz1377 Qz1376 Qz1375 Qz1374 Qz670 Qz64c Qz6c0.
Import Qz1867 Qz3d1 Qz3b9 Qz136c Qz1279.
Import Qz1369 Qz1372 Qz136f.
Import Qz157c Qz4b7 Qz188a Qze93 Qze6f Qz1597.
Import Qz3 Qz5 Qz1 Qz2c8 Qz2b5 Qz17b Qz2c Qz899 Qz8b0 Qz378 Qzde Qz4a Qzd4 Qz8b1 Qz8b5 Qz1bd Qz1da Qz1a9 Qz1b3 Qz81 Qz54.
Import Parameters.
Import Qz8b6 Qzd65 Qzd66 Qzddd Qz18 Qz17c ProtectedGlobal Qz17a Qze3.
Import Qz3c8.
Import Qz8c Qzd4.
Import Qze67 Qze6a Qze68 Qz173 Qz479 Qz31e Qze50 Qzdf7 Qz2ac Qz120 Qzdb Qze1.
Import Qz2ee Qz2c2 Qz1a9 Qze65 Qz10 Qzc Qz477.
Import Qze73 Qze71.
Import Qzf02 Qz4f6.
Import Qzf21 Qzf22 Qzf25.
Import Qzf26.
Import Qz1598 Qz1599.
Import Qz1888 Qz1885.
Import Qz3ca Qz3be Qz4b6 Qz3b9 Qz2ec.
Import Qz188b Qz1889.
Import Qz1577 Qz1576 Qzdde Qze6c.
Import Qze6b Qz4eb Qz4e9 Qzf2 Qz63 Qz2c0 Qz4a.
Import Qz55 Qz4be Qz4b9 Qz4bf Qz4bd Qz4bc Qz50 Qz51 Qz3d2 Qz149.
Import Qz1596 Qze91.
Import Qze72 Qzf64.
Import Qzfb1 Qz1886 Qz1881 Qz1882.
Import Qz1887 Qz188e Qz1867 Qz1376 Qz136f Qz1375 Qz1374 Qz136c Qz670 Qze66 Qze6e Qzf23 Qze6d Qz3ab Qz159 Qz4f Qz2b5 Qz1369 Qz1372 Qz4b7 Qz188a Qze93 Qze6f Qz1597 Qz4c4 Qz4c0 Qzf24 Qz473.
Import Qz190 Qz4c6 Qz8b1.
Import Qze63 Qz3c9 Qz1893.
Import Qz188c Qz1895 Qz1894 Qz1981 Qz1377.

Open Scope N_scope.

Import Qz1982 Qz1577 Qz1895 Qz188c Qz189c Qz189f Qz479.
Local Opaque guest_table guestAst evaluate.

(* A stack-effect call keeps the packet invariant xinv of the executing frame (callee-level form). *)
Lemma xinv_stack_invocation {F} root (start:state 64 F) rootf stack ev rec tail l:
mapped start ->nested_frames rootf stack((ev,rec)::tail) ->
forall site f args,stack_effect f=true ->calls_here site f args ->
preserves_invocation root start(fun x=>xinv ev rec tail l x)site f args.
Proof.
intros M N site f args Se Here x p ls rt r t At Lx Enter Body Fl.
destruct(nested_frame_geometry _ _ _ N)as((Fe & Gap & _) & _).
pose proof Lx as(Sx & Px & Plx & L88).
destruct(placement_stack_writer root start ev rec l M Fe Gap site f args Se Here x p ls rt r t At(conj Sx(conj Plx L88))Enter Body Fl)as(St & Plt & L88t).
split;[exact St|split;[|exact(conj Plt L88t)]].
destruct(packet_hp x ev rec tail Px)as(hp & Hp).
pose proof Px as(Act & Tl & _).
pose proof Sx as((Ev & Cur & Empty & Stk) & Bank & Rx).
pose proof Stk as(base & sp & cap & fp & top & B & S & C & Size & Limit & Low & Fit & Hpt & Lo & Floor & Ordered & Top).
pose proof Fe as(Pf & Roof & _);change scratchEnd with 2965299200 in Roof;change(scratchStart<=w2n ev)in Pf.
destruct(stack_call_catalog_observation root start x ev rec M Fe site f args Se Here x p ls rt r t At(conj(proj1 Sx)(conj(fun _ _=>eq_refl)(fun _ _=>eq_refl)))Enter Body Fl)as(_ & Keys & _).
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
assert(Ba:forall a,(w2n a+8<=w2n base \/w2n base+32*w2n cap<=w2n a) ->bank_apart x ev a).
{ intros a X b c Bb Cc;rewrite B in Bb;injection Bb as <-;rewrite C in Cc;injection Cc as <-;exact X. }
assert(KeepC:forall a,kept_class ev rec a ->bank_apart x ev a ->memory t a=memory x a).
{ intros a K A;exact(proj2(proj2(packet_stack_writer root start ev rec a(memory x a)M Fe Gap K site f args Se Here x p ls rt r t At(conj Sx(conj A eq_refl))Enter Body Fl))). }
assert(Kc:forall a,(w2n a+8<=scratchStart \/(w2n rec+104<=w2n a /\(w2n a<w2n ev \/w2n ev+280<=w2n a))) ->kept_class ev rec a).
{ intros a [X|(X & Y)];split;[left;exact X| |right;exact X|];intros i I E;subst a;
destruct I as[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]];rewrite Off in * by lia;lia. }
apply(packet_state_precise x t rootf stack ev rec tail hp N Px Hp).
- exact(proj1(evaluate_invariants _ _ _ _ Body)).
- intros low(h & H & Bd);exists h;rewrite(Keys(strlit "heap_ptr") ltac:(cbv[catalog_leaf_keys handler_global_keys catalog_opcode_keys table_global_keys];cbn;auto 8));exact(conj H Bd).
- intros a A.
pose proof(bank_misses_packet x ev rec base(w2n cap)hp(full_pair x ev rec Act)Fe Hp Low Fit
ltac:(destruct(Plx base cap B C)as[P|P];[left;intros l' L';rewrite L88 in L';injection L' as <-;exact P|right;exact P]) a A)as Bm.
apply KeepC;[|exact(Ba a Bm)].
destruct(active_cell_shape x ev rec hp a(full_pair x ev rec Act)Fe Hp A)as[X|[X|[->| ->]]].
+ apply Kc;left;exact X.
+ apply Kc;right;split;[exact(proj1 X)|left;exact(proj2 X)].
+ split;[right;rewrite Off by lia;lia|intros i I E;apply(f_equal(@w2n 64))in E;destruct I as[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]];rewrite !Off in E by lia;lia].
+ split;[right;rewrite Off by lia;lia|intros i I E;apply(f_equal(@w2n 64))in E;destruct I as[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]];rewrite !Off in E by lia;lia].
- intros a A;apply KeepC;[apply Kc;right;split;[lia|right;exact A]|apply Ba;right;lia].
- intros pp q b len In Rs a Cw.
destruct(reserved_allocated x pp q b len a(full_pair x pp q(Tl pp q In))Rs Cw)as(h & _ & Lo2 & Hb).
change(w2n heap_limit)with scratchStart in Hb.
apply KeepC;[apply Kc;left;lia|apply Ba;left;lia].
Qed.


Import Qz15b0 Qz1981 Qz1375 Qz1279 Qzf0d.
(* A stack-effect call keeps xinv together with the reserved chain C (callee-level form). *)
Lemma reserved_stack_invocation {F} root (start:state 64 F) rootf stack ev rec tail l bs tx msg fence first:
mapped start ->nested_frames rootf stack((ev,rec)::tail) ->
forall site f args,stack_effect f=true ->calls_here site f args ->
preserves_invocation root start(fun x=>xinv ev rec tail l x /\reserved_chain x bs tx msg fence first((ev,rec)::tail))site f args.
Proof.
intros M N site f args Se Here x p ls rt r t At(Lx & (owns & Rt & Res))Enter Body Fl.
split;[exact(xinv_stack_invocation root start rootf stack ev rec tail l M N site f args Se Here x p ls rt r t At Lx Enter Body Fl)|].
destruct(nested_frame_geometry _ _ _ N)as((Fe & Gap & _) & _).
pose proof Lx as(Sx & Px & Plx & L88).
destruct(packet_hp x ev rec tail Px)as(hp & Hp).
pose proof Px as(Act & Tl & _).
pose proof Sx as((Ev & Cur & Empty & Stk) & Bank & Rx).
pose proof Stk as(base & sp & cap & fp & top & B & S & C & Size & Limit & Low & Fit & Hpt & Lo & Floor & Ordered & Top).
pose proof Fe as(Pf & Roof & _);change scratchEnd with 2965299200 in Roof;change(scratchStart<=w2n ev)in Pf.
destruct(stack_call_catalog_observation root start x ev rec M Fe site f args Se Here x p ls rt r t At(conj(proj1 Sx)(conj(fun _ _=>eq_refl)(fun _ _=>eq_refl)))Enter Body Fl)as(_ & Keys & Words).
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
assert(Ba:forall a,(w2n a+8<=w2n base \/w2n base+32*w2n cap<=w2n a) ->bank_apart x ev a).
{ intros a X b c Bb Cc;rewrite B in Bb;injection Bb as <-;rewrite C in Cc;injection Cc as <-;exact X. }
assert(KeepC:forall a,kept_class ev rec a ->bank_apart x ev a ->memory t a=memory x a).
{ intros a K A;exact(proj2(proj2(packet_stack_writer root start ev rec a(memory x a)M Fe Gap K site f args Se Here x p ls rt r t At(conj Sx(conj A eq_refl))Enter Body Fl))). }
assert(Kc:forall a,(w2n a+8<=scratchStart \/(w2n rec+104<=w2n a /\(w2n a<w2n ev \/w2n ev+280<=w2n a))) ->kept_class ev rec a).
{ intros a [X|(X & Y)];split;[left;exact X| |right;exact X|];intros i I E;subst a;
destruct I as[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]];rewrite Off in * by lia;lia. }
assert(Owned:forall a,owned_packet_cell x ev a ->memory t a=memory x a).
{ intros a A.
pose proof(bank_misses_packet x ev rec base(w2n cap)hp(full_pair x ev rec Act)Fe Hp Low Fit
ltac:(destruct(Plx base cap B C)as[P|P];[left;intros l' L';rewrite L88 in L';injection L' as <-;exact P|right;exact P]) a A)as Bm.
apply KeepC;[|exact(Ba a Bm)].
destruct(active_cell_shape x ev rec hp a(full_pair x ev rec Act)Fe Hp A)as[X|[X|[->| ->]]].
+ apply Kc;left;exact X.
+ apply Kc;right;split;[exact(proj1 X)|left;exact(proj2 X)].
+ split;[right;rewrite Off by lia;lia|intros i I E;apply(f_equal(@w2n 64))in E;destruct I as[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]];rewrite !Off in E by lia;lia].
+ split;[right;rewrite Off by lia;lia|intros i I E;apply(f_equal(@w2n 64))in E;destruct I as[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]];rewrite !Off in E by lia;lia]. }
assert(KH:forall a,w2n ev+280<=w2n a ->memory t a=memory x a)by(intros a A;apply KeepC;[apply Kc;right;split;[lia|right;exact A]|apply Ba;right;lia]).
destruct(evaluate_invariants _ _ _ _ Body)as(Dom & _ & Be & _).
pose proof Rt as(h & old & fresh & warm & H & Ah & Hi & _).
assert(Kin:forall k,List.In k[strlit "heap_ptr";strlit "bs";strlit "ts"] ->List.In k catalog_leaf_keys)
by(intros kk I;destruct I as[<-|[<-|[<-|[]]]];cbv[catalog_leaf_keys handler_global_keys catalog_opcode_keys table_global_keys];cbn;auto 12).
exists owns;split.
- apply(reserved_tables_across_older_frame x t bs tx msg fence first h h owns Rt H);
[unfold heap_ptr_at in *;rewrite(Keys _(Kin _(or_introl eq_refl)));exact H|exact Ah|lia
|exact(Keys _(Kin _(or_intror(or_introl eq_refl))))|exact(Keys _(Kin _(or_intror(or_intror(or_introl eq_refl)))))|exact Dom|exact Be|].
intros a A;apply Words;change(w2n heap_limit)with scratchStart in Hi;lia.
- intros pp q[E|I]b len Seg.
+ injection E as E1 E2;subst pp q.
pose proof Act as(tab & keys & nodes & ord & cp & size & stride & P136 & _ & Order & _).
pose proof Order as(O1 & O2 & O3 & O4 & O5).
apply(Res ev rec(or_introl eq_refl)b len);apply(relocated_back_five x t ev tab b len P136);[|intros i Ii|exact Seg].
* apply Owned;left;exists tab;split;[exact P136|right;left;reflexivity].
* apply Owned;left;exists tab;split;[exact P136|right;right;left].
rewrite frame_slot_offset by(cbn in Ii;change(dimword 64)with 18446744073709551616;intuition lia);cbn in Ii;intuition lia.
+ destruct(nested_records_above _ _ _ _ _ N pp q I)as(Above & Frq).
pose proof(full_pair x pp q(Tl pp q I))as(tab' & ok & on & oo & oc & size' & stride' & Q136 & _ & Order' & _ & Rb' & _).
pose proof Order' as(Q1 & Q2 & Q3 & Q4 & Q5).
pose proof Frq as(_ & Roof' & _);change scratchEnd with 2965299200 in Roof'.
apply(Res pp q(or_intror I)b len);apply(relocated_back_five x t pp tab' b len Q136);[|intros i Ii|exact Seg].
* apply KH;rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia.
* apply KH;rewrite frame_slot_offset by(cbn in Ii;change(dimword 64)with 18446744073709551616;intuition lia);lia.
Qed.
End Qz1984.

Module Qz1985.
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
Import Qzab4 Qzab3 Qz378.
Import Qzcfa.
Import Qzd05 Qz8b1 Qz8b5 Qzd0e Qze07 Qz3d2.
Import Qze08.

Import asm.
Import Qzdc9 Qz64 Qz1c6.
Import panLang.
Import Qze0b Qz9a6 Qze09 Qz8cc.
Import Qze1e Qze26 Qz159 Qzd66 Qz4f Qz2b5 Qz2ac Qzde9 Qze16 Qzde.
Import Qze28 Qzd06 Qz4cb Qz491 Qz5d5 Qz18 Qz67 Qz2bc Qzd0e Qz8b8.

Import Qze29 Qz621 Qz620 Qz870 Qz50 Qze08.
Import Qze51 Qze27 Qze2b.
Import Qze54.
Definition untouched_dispatch_slot j:=j<=272 /\ ~List.In j [48;56;80].
Lemma dispatch_slot_separated child msg j:handler_frame_cells child ->frame_record child ->w2n msg+176<=scratchStart ->untouched_dispatch_slot j ->
(forall i,List.In i [104;112;120;168] ->(child+n2w j)%w<>(msg+n2w i)%w) /\
(forall i,List.In i [48;56;80] ->(child+n2w j)%w<>(child+n2w i)%w).
Proof.
intros Cells Fr Size (Fit & Free);split;intros i In Eq;apply(f_equal w2n)in Eq.
- assert(I:i<=168)by(destruct In as[<-|[<-|[<-|[<-|[]]]]];lia).
rewrite !frame_slot_offset in Eq by(pose proof(proj1 Cells);change scratchStart with 2952790016 in Size;change(dimword 64)with 18446744073709551616 in *;lia);pose proof(proj1 Fr);lia.
- assert(I:i<=80)by(destruct In as[<-|[<-|[<-|[]]]];lia).
rewrite !frame_slot_offset in Eq by(pose proof(proj1 Cells);lia);apply Free;replace j with i by lia;exact In.
Qed.
Lemma dispatch_store_slot_leaf {F}(en:state 64 F)child msg j:
mapped en ->active_child en child ->handler_frame_cells child ->frame_record child ->gas_cell en child 112=Word msg ->w2n msg+176<=scratchStart ->untouched_dispatch_slot j ->
forall initial p,dispatch_final_leaf p=true ->forall s r t,reached dispatch_body en p s ->tracked_word (child+n2w j)%w initial s ->
evaluate(p,s)=(r,t) ->tracked_word (child+n2w j)%w initial t.
Proof.
intros M Ev Cells Fr Link Size Slot initial p Mark s r t At Before Run.
apply Bool.orb_true_iff in Mark as[Pure|Direct].
- exact(tracked_word_frame _ _ _ _ (arithmetic_read_only_sound _ (@no_reads_sound _) p Pure s t r (path_code _ _ (proj1 M) _ _ At) Run) Before).
- destruct p;try discriminate Direct;destruct(dispatch_slot_separated child msg j Cells Fr Size Slot)as(Msg & Frame).
unfold tracked_word in *;rewrite(dispatch_exact_frame_store en s t child msg (child+n2w j)%w _ _ r M Ev Cells Link (fun i I _=>Msg i I) Frame At Direct Run);exact Before.
Qed.
Lemma final_dispatch_slot {F}(en s t:state 64 F)child msg rv j:
mapped en ->active_child en child ->handler_frame_cells child ->frame_record child ->gas_cell en child 112=Word msg ->w2n msg+176<=scratchStart ->untouched_dispatch_slot j ->
dispatch_order en(child+n2w j)%w ->reached dispatch_body en after_delegation_test s ->
evaluate(after_delegation_test,s)=(Some(panSem.Return rv),t) ->gas_cell t child j=gas_cell s child j.
Proof.
intros M Ev Cells Fr Link Size Slot Order At Run.
assert(Kept:preserves_phrase dispatch_body en (tracked_word(child+n2w j)%w(gas_cell s child j)) after_delegation_test).
{ refine(invariant_check_sound _ _ _ (tracked_word_frame _ _) dispatch_final_leaf _ _ _ _ dispatch_final_check).
- intros p H u r z R Own E Good;exact(dispatch_store_slot_leaf en child msg j M Ev Cells Fr Link Size Slot _ p H u r z R Own E).
- intros p f args Name Here;apply bool_decide_spec in Name;subst f;exact(bitmap_order_frames_cell en _ _ M Order p args Here). }
exact(Kept s _ t At eq_refl Run Logic.I).
Qed.
Lemma delegated_result_slot {F}(en s t:state 64 F)child msg j:
mapped en ->active_child en child ->handler_frame_cells child ->frame_record child ->gas_cell en child 112=Word msg ->w2n msg+176<=scratchStart ->untouched_dispatch_slot j ->
reached dispatch_body en delegated_result_tail s ->evaluate(delegated_result_tail,s)=(None,t) ->gas_cell t child j=gas_cell s child j.
Proof.
intros M Ev Cells Fr Link Size Slot At Run.
assert(Kept:preserves_phrase dispatch_body en (tracked_word(child+n2w j)%w(gas_cell s child j)) delegated_result_tail).
{ refine(invariant_check_sound _ _ _ (tracked_word_frame _ _) dispatch_final_leaf _ _ _ _ delegated_stores_checked).
- intros p H u r z R Own E Good;exact(dispatch_store_slot_leaf en child msg j M Ev Cells Fr Link Size Slot _ p H u r z R Own E).
- intros p f args Bad;discriminate Bad. }
exact(Kept s None t At eq_refl Run Logic.I).
Qed.
End Qz1985.

Module Qz1986.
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
Import Qze1a Qzddc Qzdf7 Qze1c Qzcda Qzcbf Qzcca Qzde6 Qzdef.
Import Qz679.
Import Qzd66 Qzd62 Qze1d Qze0b Qze1e Qz9a6 Qzdf2 Qze10.
Import Qz621 Qzdc6 Qz4a Qz3d2 Qze11 Qze23 Qze25 Qze27 Qze29 Qze22 Qze2a Qz4e8 Qzde Qze01 Qze09 Qzdc9.
Import Qze52 Qze51.
Import Qzd0e Qzdf5 Qz8b1 Qze54 Qze56 Qze57 Qze1b Qze31 Qz9d.
Import Qz1985.
Theorem delegation_guard_stack_field input ctxt s0 k sys en gate ended rv lower child bs pl rows n bo arr tx log builder msg fence first j:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start(function_body guestFn_process_unchecked_system_transaction)sys ->
reached(function_body guestFn_process_unchecked_system_transaction)sys dispatch_body en ->
reached dispatch_body en delegation_guard_tail gate ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
lower<=clock(snd(evaluate(function_body guestFn_process_unchecked_system_transaction,sys))) ->
FLOOKUP(globals en)(strlit "ev")=Some(ValWord child) ->handler_frame_cells child ->frame_record child ->gas_cell en child 112=Word msg ->
active_message_tables gate bs pl rows n bo arr tx log builder msg fence first ->storage_key_order bs tx ->w2n sponge_frontier<=w2n bs ->
List.In j [8;16;232] ->dispatch_order en(child+n2w j)%w ->message_warm_handle gate child msg ->evaluate(delegation_guard_tail,gate)=(Some(panSem.Return rv),ended) ->
(gas_cell ended msg 136=gas_cell gate msg 136 /\gas_cell ended child j=gas_cell gate child j).
Proof.
intros D start Sys Entry At U P Time Ev Cells Fr Link G Order Floor J Ord Handle Run.
assert(Safe:untouched_dispatch_slot j /\ j<>64 /\ j<>184)by(destruct J as[<-|[<-|[<-|[]]]];unfold untouched_dispatch_slot;cbn;intuition lia).
destruct Safe as(Safe & D64 & D184);pose proof(proj1 Safe)as Max.
set(base:=message_table_regions bs pl rows n bo arr tx log builder fence first).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(reached_trans _ _ _ _ _ _ Sys Entry)as Root;pose proof(path_mapped _ _ _ _ M Root)as Me;pose proof(path_mapped _ _ _ _ Me At)as Mg.
assert(Tm:lower<=clock ended)by(pose proof(reached_return_time _ _ _ _ (reached_trans _ _ _ _ _ _ Entry At))as C;rewrite Run in C;cbn[snd]in C;lia).
assert(Reg:base fence(w2n first-w2n fence))by(right;auto).
assert(Finish:forall u,reached dispatch_body en after_delegation_test u ->evaluate(after_delegation_test,u)=(Some(panSem.Return rv),ended) ->
forall a,w2n a<scratchStart ->a<>(msg+n2w 112)%w ->a<>(msg+n2w 120)%w ->memory ended a=memory u a).
{ intros u Visit End a Low X Y;exact(final_dispatch_heap_word start en u ended lower child msg rv a M (declaration_base _ _ _ D) U P Root Ev Cells Fr Link Visit Low X Y End Tm). }
pose proof G as(hp & old & fresh & warm & Hptr & Alb & Hi & _ & _ & F0 & F1 & F2 & _).
assert(Size:w2n msg+176<=scratchStart)by(change(w2n heap_limit)with scratchStart in Hi;lia).
set(x:=(msg+n2w 136)%w);set(y:=(child+n2w j)%w).
assert(X:w2n x=w2n msg+136)by(unfold x;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);reflexivity).
assert(Y:w2n y=w2n child+j)by(unfold y;rewrite frame_slot_offset by(pose proof(proj1 Cells);lia);reflexivity).
assert(Old:dispatch_recipient_word en msg x /\dispatch_recipient_word en msg y).
{ split;[left;unfold contained_word;lia|right;split;[pose proof(proj1 Fr);lia|exact Ord]]. }
assert(Away:forall a,a=x \/a=y ->a<>(child+n2w 64)%w /\a<>(child+n2w 184)%w).
{ intros a [->| ->];split;intro Bad;apply(f_equal w2n)in Bad;rewrite frame_slot_offset in Bad by(pose proof(proj1 Cells);lia);pose proof(proj1 Fr);lia. }
assert(Fin:forall u,reached dispatch_body en after_delegation_test u ->evaluate(after_delegation_test,u)=(Some(panSem.Return rv),ended) ->
memory ended x=memory u x /\memory ended y=memory u y).
{ intros u AtF End;split.
- apply(Finish u AtF End x);[lia|unfold x;intro Bad;apply WORD_EQ_ADD_LCANCEL in Bad;discriminate Bad|unfold x;intro Bad;apply WORD_EQ_ADD_LCANCEL in Bad;discriminate Bad].
- exact(final_dispatch_slot en u ended child msg rv j Me Ev Cells Fr Link Size Safe Ord AtF End). }
destruct(finished_delegated_buffer gate ended false rv bs tx msg fence first base Mg G Run)
as[(_ & Visit & End)|(end_arm & key & stop & copied & last & Where & Rest & Frame & K & (Al & Gap & Obs) & Gc & Exit)].
- exact(Fin gate(reached_trans _ _ _ _ _ _ At Visit)End).
- change(reached delegation_guard_tail gate after_delegation_test end_arm /\evaluate(after_delegation_test,end_arm)=(Some(panSem.Return rv),ended))in Exit;destruct Exit as(Next & End).
destruct(Fin end_arm(reached_trans _ _ _ _ _ _ At Next)End)as(Fx & Fy).
set(owns:=add_interval base key stop);pose proof(path_mapped _ _ _ _ Mg Where)as Mc.
destruct(copied_warm_handle gate copied child bs tx msg fence first base key stop Fr G Handle Obs)as(tab & Ec & Wc & Field).
assert(Slot:leaf_table_slot copied child 168 tab)by(split;[exact(scalar_frame_access copied child 168 Mc Fr ltac:(lia) eq_refl)|exact Wc]).
destruct(finished_warming_words copied last child tab key bs tx msg fence first owns Mc Fr K Ec Slot Field Gc ltac:(left;left;left;left;auto) ltac:(left;left;right;auto) (or_introl Reg) ltac:(pose proof(w2n_lt stop);lia) (allocated_message_query key stop base Al Gap) Rest)
as(warmed & fin & Warm & Tail & Eq & Kw & Gw & Wwarm).
pose proof(reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ Where Warm))as Site.
destruct(delegated_message_code_words input ctxt s0 k sys en warmed fin key stop lower bs pl rows n bo arr tx log builder msg fence first D Sys Entry Site U P Time Gw Order Floor Kw Al Gap Tail)
as(post & z & Stores & Done & Back & Gz & Wcode).
pose proof(reached_trans _ _ _ _ _ _ Site Stores)as AtStores.
assert(Miss:forall i,List.In i [104;112;120;168] ->x<>(msg+n2w i)%w).
{ intros i I EqX;unfold x in EqX;apply WORD_EQ_ADD_LCANCEL in EqX;destruct I as[<-|[<-|[<-|[<-|[]]]]];discriminate EqX. }
assert(Upper:forall i,i<=192 ->x<>(child+n2w i)%w).
{ intros i I EqX;apply(f_equal w2n)in EqX;rewrite frame_slot_offset in EqX by(pose proof(proj1 Cells);lia);pose proof(proj1 Fr);lia. }
pose proof(delegated_result_away en child msg x (memory post x) Me Ev Cells Link Miss Upper post None z AtStores eq_refl Done Logic.I)as Dx.
pose proof(delegated_result_slot en post z child msg j Me Ev Cells Fr Link Size Safe AtStores Done)as Dy.
destruct Obs as(Ptr & _ & Wcopy);unfold heap_ptr_at in Hptr,Ptr;rewrite Ptr in Hptr;injection Hptr as ->.
assert(Copy:forall a,a=x \/a=y ->memory copied a=memory gate a).
{ intros a [->| ->];apply Wcopy;[left;lia|right;change(w2n heap_limit)with scratchStart in Hi;pose proof(proj1 Fr);pose proof Gc as(hh & _o & _f & _w & _ & _ & Limit & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bounds);destruct(proj2 Bounds hp (w2n stop-w2n hp)(or_intror(conj eq_refl eq_refl)))as(_ & _ & EndKey);change(w2n heap_limit)with scratchStart in Limit;lia]. }
assert(Kept:forall a,a=x \/a=y ->memory end_arm a=memory gate a).
{ intros a Sel;assert(O:dispatch_recipient_word en msg a)by(destruct Sel as[->| ->];apply Old).
assert(Observed:framed_table_word owns a)by(exact(proj1(message_external_region copied bs tx msg fence first owns a Gc (or_introl Reg)(forget_recipient_order en msg a O)))).
change(memory(state_frame end_arm)a=memory gate a);rewrite Frame,Eq,Back;change(memory z a=memory gate a).
assert(Dz:memory z a=memory post a)by(destruct Sel as[->| ->];assumption).
rewrite Dz,(Wcode a O),(Wwarm a Observed (proj1(Away a Sel))(proj2(Away a Sel)));exact(Copy a Sel). }
change(memory ended x=memory gate x /\memory ended y=memory gate y);rewrite Fx,Fy;split;apply Kept;auto.
Qed.
End Qz1986.

Module Qz1987.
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
Import Qze1a Qze1b Qzddc Qzdf7 Qze1c Qzcda Qzcbf Qzcca Qzde6 Qzdef.
Import Qz679.
Import Qzd66 Qzd62 Qze1d Qze0b Qze1e Qz9a6 Qzdf2 Qze10.
Import Qz621 Qzdc6 Qz4a Qz3d2 Qze11 Qze23 Qze25 Qze27 Qze29 Qze22 Qze2a Qz4e8 Qzde Qze01 Qze09.
Import Qze2b Qze41 Qze31 Qze18 Qzdc8 Qzdfe Qzdc9 Qze06 Qz3e4 Qz870 Qze08 Qze05 Qzd0e.
Import Qze53 Qze58.
Import Qz1986.
Theorem system_dispatch_stack_word input ctxt s0 k sys en ended rv lower child bs pl rows n bo arr tx log builder msg fence first j:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start(function_body guestFn_process_unchecked_system_transaction)sys ->
reached(function_body guestFn_process_unchecked_system_transaction)sys dispatch_body en ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
lower<=clock(snd(evaluate(function_body guestFn_process_unchecked_system_transaction,sys))) ->
handler_frame_cells child ->frame_record child ->leaf_table_slot en child 112 msg ->message_warm_handle en child msg ->
system_recipient_inputs en msg bs ->active_message_tables en bs pl rows n bo arr tx log builder msg fence first ->
storage_key_order bs tx ->w2n sponge_frontier<=w2n bs ->dispatch_order en(child+n2w 168)%w ->
List.In j [8;16;232] ->dispatch_order en(child+n2w j)%w ->evaluate(dispatch_body,en)=(preparation_outcome false rv,ended) ->
gas_cell ended child j=gas_cell en child j.
Proof.
intros D start Sys Entry U P Time Cells Fr Link (tab & Ev & ChildSlot & MsgSlot) Inputs G Order Floor Ord J OrdLink Run.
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
pose proof G as(hp & old & fresh & warm & _ & _ & _ & Bf & Tf & Mf & Top & Hfirst & _).
set(base:=message_table_regions bs pl rows n bo arr tx log builder fence first).
assert(Fit:w2n bs+80<=dimword 64)by(pose proof(w2n_lt tx);lia).
assert(Q:forall a,query_words ptr 20 a ->exists b len,base b len /\contained_word b len a).
{ intros a Owned;destruct(preblock_query_covered bs pl rows n log bo arr builder tx ptr 20 ltac:(unfold sourceBase in Low;lia) ltac:(lia) Fit a Owned)as(b & len & Cover & Cell);exists b,len;exact(conj(or_introl Cover)Cell). }
destruct(dispatch_ext_code_words input ctxt s0 k sys en ex ef ptr val lower bs pl rows n bo arr tx log builder msg fence first base (fun _ _ O=>O) D Sys Entry AtEx U P Time Gx Order Floor Arg ltac:(lia) Q Call)as(Ge & Word).
assert(Mp:has_word post(strlit "msg")msg)by(unfold has_word;rewrite Names;[exact Name|discriminate]).
assert(Guard:exists gate z,reached dispatch_body en delegation_guard_tail gate /\state_frame gate=state_frame post /\evaluate(delegation_guard_tail,gate)=(preparation_outcome false rv,z) /\state_frame end_post=state_frame z).
{ assert(Both:exists gate z,reached dispatch_body en delegation_guard_tail gate /\has_word gate(strlit "msg")msg /\state_frame gate=state_frame post /\evaluate(delegation_guard_tail,gate)=(preparation_outcome false rv,z) /\state_frame end_post=state_frame z).
{ exact(returning_delegation_guard _ _ _ _ msg rv (path_code _ _ (proj1 Me) _ _ Post) Post Mp Tail). }
destruct Both as(gate & z & A & _ & B & R & Z);exists gate,z;exact(conj A(conj B(conj R Z))). }
destruct Guard as(gate & z & Site & Gp & R & Z).
assert(Gg:active_message_tables gate bs pl rows n bo arr tx log builder msg fence first)by(change(active_message_tables(state_frame gate)bs pl rows n bo arr tx log builder msg fence first);rewrite Gp,FramePost;exact Ge).
assert(Obs:forall a,dispatch_recipient_word en msg a ->memory gate a=memory en a).
{ intros a Where;change(memory(state_frame gate)a=memory en a);rewrite Gp,FramePost;change(memory ef a=memory en a);rewrite(Word a Where);change(memory(state_frame ex)a=memory en a);now rewrite Frame,Eq. }
assert(Handle:message_warm_handle gate child msg).
{ exists tab;split;[rewrite(proj2(reached_keeps_key _ _ (proj1 active_writer_table) _ en _ _ (proj1 Me) dispatch_keeps_ev Site));exact Ev|split];unfold gas_cell;rewrite Obs;try assumption.
- right;split;[rewrite frame_slot_offset by(pose proof(proj1 Cells);lia);pose proof(proj1 Fr);lia|exact Ord].
- left;unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia. }
destruct(delegation_guard_stack_field input ctxt s0 k sys en gate z rv lower child bs pl rows n bo arr tx log builder msg fence first j D Sys Entry Site U P Time Ev Cells Fr (proj2 Link) Gg Order Floor J OrdLink Handle R)as(_ & Held).
change(gas_cell(state_frame ended)child j=gas_cell en child j);rewrite Final,Exit,Z;change(gas_cell z child j=gas_cell en child j).
rewrite Held;unfold gas_cell;apply Obs;right;split;[assert(j<=232)by(destruct J as[<-|[<-|[<-|[]]]];lia);rewrite frame_slot_offset by(pose proof(proj1 Cells);lia);pose proof(proj1 Fr);lia|exact OrdLink].
Qed.
End Qz1987.

Module Qz1988.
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
Import Qze47 Qze48 Qz36e Qze50 Qz2b5 Qz2ac Qz8b1.
Import Qze59.
Definition dispatch_startup_fields {F}(s t:state 64 F) child msg:=gas_cell t child 112=Word msg /\gas_cell t msg 136=Word(n2w 0) /\(gas_cell t msg 168=Word(n2w 1) \/gas_cell t msg 104=gas_cell s msg 24).
Import Qz13c1.
Import Qz1987 Qz18a3 Qze6f Qzd0b Qz60f Qz17c ProtectedGlobal.
End Qz1988.

Module Qz1989.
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
Import Qze1a Qzddc Qzdf7 Qze1c Qzcda Qzcbf Qzcca Qzde6 Qzdef.
Import Qz679.
Import Qzd66 Qzd62 Qze1d Qze0b Qze1e Qz9a6 Qzdf2 Qze10.
Import Qz621 Qzdc6 Qz4a Qz3d2 Qze11 Qze23 Qze25 Qze27 Qze29 Qze22 Qze2a Qz4e8 Qzde Qze01 Qze09 Qzdc9.
Import Qze52 Qze51.
Import Qzd0e Qzdf5 Qz8b1 Qze54 Qze56 Qze57 Qze1b Qze31 Qz9d.
Import Qz1985.
Theorem delegation_guard_separated_field input ctxt s0 k sys en gate ended rv lower child bs pl rows n bo arr tx log builder msg fence first j:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start(function_body guestFn_process_unchecked_system_transaction)sys ->
reached(function_body guestFn_process_unchecked_system_transaction)sys dispatch_body en ->
reached dispatch_body en delegation_guard_tail gate ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
lower<=clock(snd(evaluate(function_body guestFn_process_unchecked_system_transaction,sys))) ->
FLOOKUP(globals en)(strlit "ev")=Some(ValWord child) ->handler_frame_cells child ->frame_record child ->gas_cell en child 112=Word msg ->
active_message_tables gate bs pl rows n bo arr tx log builder msg fence first ->storage_key_order bs tx ->w2n sponge_frontier<=w2n bs ->
(untouched_dispatch_slot j /\ j<>64 /\ j<>184) ->dispatch_order en(child+n2w j)%w ->message_warm_handle gate child msg ->evaluate(delegation_guard_tail,gate)=(Some(panSem.Return rv),ended) ->
(gas_cell ended msg 136=gas_cell gate msg 136 /\gas_cell ended child j=gas_cell gate child j).
Proof.
intros D start Sys Entry At U P Time Ev Cells Fr Link G Order Floor J Ord Handle Run.
destruct J as(Safe & D64 & D184);pose proof(proj1 Safe)as Max.
set(base:=message_table_regions bs pl rows n bo arr tx log builder fence first).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(reached_trans _ _ _ _ _ _ Sys Entry)as Root;pose proof(path_mapped _ _ _ _ M Root)as Me;pose proof(path_mapped _ _ _ _ Me At)as Mg.
assert(Tm:lower<=clock ended)by(pose proof(reached_return_time _ _ _ _ (reached_trans _ _ _ _ _ _ Entry At))as C;rewrite Run in C;cbn[snd]in C;lia).
assert(Reg:base fence(w2n first-w2n fence))by(right;auto).
assert(Finish:forall u,reached dispatch_body en after_delegation_test u ->evaluate(after_delegation_test,u)=(Some(panSem.Return rv),ended) ->
forall a,w2n a<scratchStart ->a<>(msg+n2w 112)%w ->a<>(msg+n2w 120)%w ->memory ended a=memory u a).
{ intros u Visit End a Low X Y;exact(final_dispatch_heap_word start en u ended lower child msg rv a M (declaration_base _ _ _ D) U P Root Ev Cells Fr Link Visit Low X Y End Tm). }
pose proof G as(hp & old & fresh & warm & Hptr & Alb & Hi & _ & _ & F0 & F1 & F2 & _).
assert(Size:w2n msg+176<=scratchStart)by(change(w2n heap_limit)with scratchStart in Hi;lia).
set(x:=(msg+n2w 136)%w);set(y:=(child+n2w j)%w).
assert(X:w2n x=w2n msg+136)by(unfold x;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);reflexivity).
assert(Y:w2n y=w2n child+j)by(unfold y;rewrite frame_slot_offset by(pose proof(proj1 Cells);lia);reflexivity).
assert(Old:dispatch_recipient_word en msg x /\dispatch_recipient_word en msg y).
{ split;[left;unfold contained_word;lia|right;split;[pose proof(proj1 Fr);lia|exact Ord]]. }
assert(Away:forall a,a=x \/a=y ->a<>(child+n2w 64)%w /\a<>(child+n2w 184)%w).
{ intros a [->| ->];split;intro Bad;apply(f_equal w2n)in Bad;rewrite frame_slot_offset in Bad by(pose proof(proj1 Cells);lia);pose proof(proj1 Fr);lia. }
assert(Fin:forall u,reached dispatch_body en after_delegation_test u ->evaluate(after_delegation_test,u)=(Some(panSem.Return rv),ended) ->
memory ended x=memory u x /\memory ended y=memory u y).
{ intros u AtF End;split.
- apply(Finish u AtF End x);[lia|unfold x;intro Bad;apply WORD_EQ_ADD_LCANCEL in Bad;discriminate Bad|unfold x;intro Bad;apply WORD_EQ_ADD_LCANCEL in Bad;discriminate Bad].
- exact(final_dispatch_slot en u ended child msg rv j Me Ev Cells Fr Link Size Safe Ord AtF End). }
destruct(finished_delegated_buffer gate ended false rv bs tx msg fence first base Mg G Run)
as[(_ & Visit & End)|(end_arm & key & stop & copied & last & Where & Rest & Frame & K & (Al & Gap & Obs) & Gc & Exit)].
- exact(Fin gate(reached_trans _ _ _ _ _ _ At Visit)End).
- change(reached delegation_guard_tail gate after_delegation_test end_arm /\evaluate(after_delegation_test,end_arm)=(Some(panSem.Return rv),ended))in Exit;destruct Exit as(Next & End).
destruct(Fin end_arm(reached_trans _ _ _ _ _ _ At Next)End)as(Fx & Fy).
set(owns:=add_interval base key stop);pose proof(path_mapped _ _ _ _ Mg Where)as Mc.
destruct(copied_warm_handle gate copied child bs tx msg fence first base key stop Fr G Handle Obs)as(tab & Ec & Wc & Field).
assert(Slot:leaf_table_slot copied child 168 tab)by(split;[exact(scalar_frame_access copied child 168 Mc Fr ltac:(lia) eq_refl)|exact Wc]).
destruct(finished_warming_words copied last child tab key bs tx msg fence first owns Mc Fr K Ec Slot Field Gc ltac:(left;left;left;left;auto) ltac:(left;left;right;auto) (or_introl Reg) ltac:(pose proof(w2n_lt stop);lia) (allocated_message_query key stop base Al Gap) Rest)
as(warmed & fin & Warm & Tail & Eq & Kw & Gw & Wwarm).
pose proof(reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ Where Warm))as Site.
destruct(delegated_message_code_words input ctxt s0 k sys en warmed fin key stop lower bs pl rows n bo arr tx log builder msg fence first D Sys Entry Site U P Time Gw Order Floor Kw Al Gap Tail)
as(post & z & Stores & Done & Back & Gz & Wcode).
pose proof(reached_trans _ _ _ _ _ _ Site Stores)as AtStores.
assert(Miss:forall i,List.In i [104;112;120;168] ->x<>(msg+n2w i)%w).
{ intros i I EqX;unfold x in EqX;apply WORD_EQ_ADD_LCANCEL in EqX;destruct I as[<-|[<-|[<-|[<-|[]]]]];discriminate EqX. }
assert(Upper:forall i,i<=192 ->x<>(child+n2w i)%w).
{ intros i I EqX;apply(f_equal w2n)in EqX;rewrite frame_slot_offset in EqX by(pose proof(proj1 Cells);lia);pose proof(proj1 Fr);lia. }
pose proof(delegated_result_away en child msg x (memory post x) Me Ev Cells Link Miss Upper post None z AtStores eq_refl Done Logic.I)as Dx.
pose proof(delegated_result_slot en post z child msg j Me Ev Cells Fr Link Size Safe AtStores Done)as Dy.
destruct Obs as(Ptr & _ & Wcopy);unfold heap_ptr_at in Hptr,Ptr;rewrite Ptr in Hptr;injection Hptr as ->.
assert(Copy:forall a,a=x \/a=y ->memory copied a=memory gate a).
{ intros a [->| ->];apply Wcopy;[left;lia|right;change(w2n heap_limit)with scratchStart in Hi;pose proof(proj1 Fr);pose proof Gc as(hh & _o & _f & _w & _ & _ & Limit & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bounds);destruct(proj2 Bounds hp (w2n stop-w2n hp)(or_intror(conj eq_refl eq_refl)))as(_ & _ & EndKey);change(w2n heap_limit)with scratchStart in Limit;lia]. }
assert(Kept:forall a,a=x \/a=y ->memory end_arm a=memory gate a).
{ intros a Sel;assert(O:dispatch_recipient_word en msg a)by(destruct Sel as[->| ->];apply Old).
assert(Observed:framed_table_word owns a)by(exact(proj1(message_external_region copied bs tx msg fence first owns a Gc (or_introl Reg)(forget_recipient_order en msg a O)))).
change(memory(state_frame end_arm)a=memory gate a);rewrite Frame,Eq,Back;change(memory z a=memory gate a).
assert(Dz:memory z a=memory post a)by(destruct Sel as[->| ->];assumption).
rewrite Dz,(Wcode a O),(Wwarm a Observed (proj1(Away a Sel))(proj2(Away a Sel)));exact(Copy a Sel). }
change(memory ended x=memory gate x /\memory ended y=memory gate y);rewrite Fx,Fy;split;apply Kept;auto.
Qed.
End Qz1989.

Module Qz198a.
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
Import Qze1a Qze1b Qzddc Qzdf7 Qze1c Qzcda Qzcbf Qzcca Qzde6 Qzdef.
Import Qz679.
Import Qzd66 Qzd62 Qze1d Qze0b Qze1e Qz9a6 Qzdf2 Qze10.
Import Qz621 Qzdc6 Qz4a Qz3d2 Qze11 Qze23 Qze25 Qze27 Qze29 Qze22 Qze2a Qz4e8 Qzde Qze01 Qze09.
Import Qze2b Qze41 Qze31 Qze18 Qzdc8 Qzdfe Qzdc9 Qze06 Qz3e4 Qz870 Qze08 Qze05 Qzd0e.
Import Qze53 Qze58.
Import Qz1986.
Import Qz1989 Qz12c1 Qz1985.
Theorem system_dispatch_buffer_word input ctxt s0 k sys en ended rv lower child bs pl rows n bo arr tx log builder msg fence first j:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start(function_body guestFn_process_unchecked_system_transaction)sys ->
reached(function_body guestFn_process_unchecked_system_transaction)sys dispatch_body en ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
lower<=clock(snd(evaluate(function_body guestFn_process_unchecked_system_transaction,sys))) ->
handler_frame_cells child ->frame_record child ->leaf_table_slot en child 112 msg ->message_warm_handle en child msg ->
system_recipient_inputs en msg bs ->active_message_tables en bs pl rows n bo arr tx log builder msg fence first ->
storage_key_order bs tx ->w2n sponge_frontier<=w2n bs ->dispatch_order en(child+n2w 168)%w ->
buffer_offset j ->dispatch_order en(child+n2w j)%w ->evaluate(dispatch_body,en)=(preparation_outcome false rv,ended) ->
gas_cell ended child j=gas_cell en child j.
Proof.
intros D start Sys Entry U P Time Cells Fr Link (tab & Ev & ChildSlot & MsgSlot) Inputs G Order Floor Ord J OrdLink Run.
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
pose proof G as(hp & old & fresh & warm & _ & _ & _ & Bf & Tf & Mf & Top & Hfirst & _).
set(base:=message_table_regions bs pl rows n bo arr tx log builder fence first).
assert(Fit:w2n bs+80<=dimword 64)by(pose proof(w2n_lt tx);lia).
assert(Q:forall a,query_words ptr 20 a ->exists b len,base b len /\contained_word b len a).
{ intros a Owned;destruct(preblock_query_covered bs pl rows n log bo arr builder tx ptr 20 ltac:(unfold sourceBase in Low;lia) ltac:(lia) Fit a Owned)as(b & len & Cover & Cell);exists b,len;exact(conj(or_introl Cover)Cell). }
destruct(dispatch_ext_code_words input ctxt s0 k sys en ex ef ptr val lower bs pl rows n bo arr tx log builder msg fence first base (fun _ _ O=>O) D Sys Entry AtEx U P Time Gx Order Floor Arg ltac:(lia) Q Call)as(Ge & Word).
assert(Mp:has_word post(strlit "msg")msg)by(unfold has_word;rewrite Names;[exact Name|discriminate]).
assert(Guard:exists gate z,reached dispatch_body en delegation_guard_tail gate /\state_frame gate=state_frame post /\evaluate(delegation_guard_tail,gate)=(preparation_outcome false rv,z) /\state_frame end_post=state_frame z).
{ assert(Both:exists gate z,reached dispatch_body en delegation_guard_tail gate /\has_word gate(strlit "msg")msg /\state_frame gate=state_frame post /\evaluate(delegation_guard_tail,gate)=(preparation_outcome false rv,z) /\state_frame end_post=state_frame z).
{ exact(returning_delegation_guard _ _ _ _ msg rv (path_code _ _ (proj1 Me) _ _ Post) Post Mp Tail). }
destruct Both as(gate & z & A & _ & B & R & Z);exists gate,z;exact(conj A(conj B(conj R Z))). }
destruct Guard as(gate & z & Site & Gp & R & Z).
assert(Gg:active_message_tables gate bs pl rows n bo arr tx log builder msg fence first)by(change(active_message_tables(state_frame gate)bs pl rows n bo arr tx log builder msg fence first);rewrite Gp,FramePost;exact Ge).
assert(Obs:forall a,dispatch_recipient_word en msg a ->memory gate a=memory en a).
{ intros a Where;change(memory(state_frame gate)a=memory en a);rewrite Gp,FramePost;change(memory ef a=memory en a);rewrite(Word a Where);change(memory(state_frame ex)a=memory en a);now rewrite Frame,Eq. }
assert(Handle:message_warm_handle gate child msg).
{ exists tab;split;[rewrite(proj2(reached_keeps_key _ _ (proj1 active_writer_table) _ en _ _ (proj1 Me) dispatch_keeps_ev Site));exact Ev|split];unfold gas_cell;rewrite Obs;try assumption.
- right;split;[rewrite frame_slot_offset by(pose proof(proj1 Cells);lia);pose proof(proj1 Fr);lia|exact Ord].
- left;unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia. }
assert(Safe:untouched_dispatch_slot j /\ j<>64 /\ j<>184)by(unfold buffer_offset in J;unfold untouched_dispatch_slot;cbn;intuition lia).
destruct(delegation_guard_separated_field input ctxt s0 k sys en gate z rv lower child bs pl rows n bo arr tx log builder msg fence first j D Sys Entry Site U P Time Ev Cells Fr (proj2 Link) Gg Order Floor Safe OrdLink Handle R)as(_ & Held).
change(gas_cell(state_frame ended)child j=gas_cell en child j);rewrite Final,Exit,Z;change(gas_cell z child j=gas_cell en child j).
rewrite Held;unfold gas_cell;apply Obs;right;split;[assert(j<=232)by(unfold buffer_offset in J;intuition lia);rewrite frame_slot_offset by(pose proof(proj1 Cells);lia);pose proof(proj1 Fr);lia|exact OrdLink].
Qed.
End Qz198a.

Module Qz198b.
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
Import Qze1a Qze1b Qzddc Qzdf7 Qze1c Qzcda Qzcbf Qzcca Qzde6 Qzdef.
Import Qz679.
Import Qzd66 Qzd62 Qze1d Qze0b Qze1e Qz9a6 Qzdf2 Qze10.
Import Qz621 Qzdc6 Qz4a Qz3d2 Qze11 Qze23 Qze25 Qze27 Qze29 Qze22 Qze2a Qz4e8 Qzde Qze01 Qze09.
Import Qze2b Qze41 Qze31 Qze18 Qzdc8 Qzdfe Qzdc9 Qze06 Qz3e4 Qz870 Qze08 Qze05 Qzd0e.
Import Qze53 Qze58.
Import Qz1986.
Import Qz1989 Qz12c1 Qz1985.
Import Qz3e3 Qz198a Qz127b Qz60f.
Theorem system_dispatch_buffer input ctxt s0 k sys en ended rv lower child bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start(function_body guestFn_process_unchecked_system_transaction)sys ->
reached(function_body guestFn_process_unchecked_system_transaction)sys dispatch_body en ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
lower<=clock(snd(evaluate(function_body guestFn_process_unchecked_system_transaction,sys))) ->
handler_frame_cells child ->frame_record child ->leaf_table_slot en child 112 msg ->message_warm_handle en child msg ->
system_recipient_inputs en msg bs ->active_message_tables en bs pl rows n bo arr tx log builder msg fence first ->
storage_key_order bs tx ->w2n sponge_frontier<=w2n bs ->dispatch_order en(child+n2w 168)%w ->
dispatch_order en(child+n2w 8)%w ->evaluate(dispatch_body,en)=(preparation_outcome false rv,ended) ->
placed_frame_buffer en child ->placed_frame_buffer ended child.
Proof.
intros D start Sys Entry U P Time Cells Fr Link Handle Inputs G Order Floor Ord Early Run Buf.
assert(Cs:code start=guest_table)by exact(evaluate_decls_functions _ guestAst s0 D).
apply(buffer_fields_transfer en ended child);[| |exact Buf].
- apply(unchanged_frame_pointer dispatch_body en ended (preparation_outcome false rv));[exact(path_code _ _ (path_code _ _ Cs _ _ Sys) _ _ Entry)|vm_compute;reflexivity|exact Run].
- intros j J;apply(system_dispatch_buffer_word input ctxt s0 k sys en ended rv lower child bs pl rows n bo arr tx log builder msg fence first j D Sys Entry U P Time Cells Fr Link Handle Inputs G Order Floor Ord J);[|exact Run].
intros p z Site Seen;destruct(Early p z Site Seen)as((fp & sp & Fp & Sp & Bound) & Arenas);split;[|exact Arenas].
exists fp,sp;split;[exact Fp|split;[exact Sp|]];unfold buffer_offset in J;rewrite frame_slot_offset in Bound |- * by(pose proof(proj1 Cells);intuition lia);intuition lia.
Qed.
End Qz198b.

Module Qz198c.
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
Import Qze47 Qze48 Qz36e Qze50 Qz2b5 Qz2ac Qz8b1.
Import Qze59.
Definition dispatch_startup_fields {F}(s t:state 64 F) child msg:=gas_cell t child 112=Word msg /\gas_cell t msg 136=Word(n2w 0) /\(gas_cell t msg 168=Word(n2w 1) \/gas_cell t msg 104=gas_cell s msg 24).
Import Qz13c1.
End Qz198c.

Module Qz198d.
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
Import Qz18a2 Qz12d2 Qz132e Qz127b.
Theorem initialized_preparation_buffer input ctxt s0 k lower s:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1e.entry_call start(lower+1) ->saved_pair_words Qz1e.entry_call start(lower+1) ->
reached Qz1e.entry_call start preparation s ->lower<=clock s ->
exists child rec,frame_record child /\scratchStart<=w2n rec /\w2n rec+104<=w2n child /\buffered_stack s child rec.
Proof.
intros D start U P Site Time.
destruct(initialized_preparation_stack input ctxt s0 k lower s D U P Site Time)as(child & rec & Fr & Low & Gap & S).
exists child,rec;split;[exact Fr|split;[exact Low|split;[exact Gap|split;[exact S|]]]].
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(declaration_base _ _ _ D)as B.
destruct(preparation_open_field_path start s (proj1 M) Site)as(op & z & msg & ret & Open & Arg & K & Msg & Run & End & Clock).
pose proof(opening_uses_clock op z ret Run)as Tick;pose proof(opening_entry_arenas start op (lower+1) M B U P Open ltac:(lia))as Arena.
pose proof(installed_frame_words input ctxt s0 k Qz1e.entry_call frame_open_body op (strlit "cur_cont") D Open ltac:(cbn;auto))as Cur.
destruct(installed_frame_words input ctxt s0 k Qz1e.entry_call frame_open_body op (strlit "ev") D Open ltac:(cbn;auto))as(parent & Ev).
destruct(frame_open_buffer op z parent (n2w 0) msg ret (path_mapped _ _ _ _ M Open) Arena Ev Cur K Arg Run)as(ch & Ret & Active & _ & Buf).
destruct S as(Es & _);change(active_child(state_frame s)child)in Es;rewrite End in Es;change(active_child z child)in Es.
unfold active_child in Es;rewrite Active in Es;injection Es as <-.
change(placed_frame_buffer(state_frame s)ch);now rewrite End.
Qed.
End Qz198d.

Module Qz198e.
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
Import Qz18a2 Qz12d2 Qz132e Qz127b.
Import Qzfb0.
Theorem initialized_preparation_empty_buffer input ctxt s0 k lower s:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1e.entry_call start(lower+1) ->saved_pair_words Qz1e.entry_call start(lower+1) ->
reached Qz1e.entry_call start preparation s ->lower<=clock s ->
exists child rec,frame_record child /\scratchStart<=w2n rec /\w2n rec+104<=w2n child /\buffered_stack s child rec /\ gas_cell s child 32=panSem.Word(n2w 0).
Proof.
intros D start U P Site Time.
destruct(initialized_preparation_stack input ctxt s0 k lower s D U P Site Time)as(child & rec & Fr & Low & Gap & S).

assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(declaration_base _ _ _ D)as B.
destruct(preparation_open_field_path start s (proj1 M) Site)as(op & z & msg & ret & Open & Arg & K & Msg & Run & End & Clock).
pose proof(opening_uses_clock op z ret Run)as Tick;pose proof(opening_entry_arenas start op (lower+1) M B U P Open ltac:(lia))as Arena.
pose proof(installed_frame_words input ctxt s0 k Qz1e.entry_call frame_open_body op (strlit "cur_cont") D Open ltac:(cbn;auto))as Cur.
destruct(installed_frame_words input ctxt s0 k Qz1e.entry_call frame_open_body op (strlit "ev") D Open ltac:(cbn;auto))as(parent & Ev).
destruct(frame_open_empty_buffer op z parent (n2w 0) msg ret (path_mapped _ _ _ _ M Open) Arena Ev Cur K Arg Run)as(ch & Ret & Active & _ & Zero & Buf).
pose proof S as(Es & _);change(active_child(state_frame s)child)in Es;rewrite End in Es;change(active_child z child)in Es.
unfold active_child in Es;rewrite Active in Es;injection Es as <-.
exists ch,rec;split;[exact Fr|split;[exact Low|split;[exact Gap|split;[split;[exact S|]|]]]].
- change(placed_frame_buffer(state_frame s)ch);now rewrite End.
- change(gas_cell(state_frame s)ch 32=panSem.Word(n2w 0));now rewrite End.
Qed.
End Qz198e.

Module Qz198f.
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
Lemma snapshot_stack {F}(s u:state 64 F)ev rec:
code s=guest_table ->frame_record ev ->w2n rec+104<=w2n ev ->startup_stack s ev rec ->
caller_path(before_call "frame_start") process_launch_tail u prepared s ->startup_stack u ev rec.
Proof.
intros C Fr Gap Live Path;pose proof Live as(V & R & B & base & sp & cap & fp & top & Ptr & Sp & Cap & Rest).
destruct(before_mark_state _ _ _ _ _ Path)as(last & Snap & Same).
destruct(snapshot_effect s last rec C R Snap)as(G & Keep).
apply(startup_stack_data last u ev rec (eq_sym Same)).
assert(W:forall i,i<=232 ->gas_cell last ev i=gas_cell s ev i).
{ intros i Small;unfold gas_cell;apply Keep;intro Eq;apply(f_equal w2n)in Eq;destruct Fr as(_ & Fit & _);change(w2n ev+280<=2965299200)in Fit.
rewrite !frame_slot_offset in Eq by(change(dimword 64)with 18446744073709551616;lia);lia. }
split;[unfold active_child in *;now rewrite G|split;[now rewrite G|split;[unfold empty_word in *;now rewrite G|]]].
exists base,sp,cap,fp,top;rewrite !W by lia;rewrite G;auto 8.
Qed.
End Qz198f.

Module Qz1990.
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
Import Qz198f Qz12c1 Qz12d2 Qz127b Qz12d3.
Lemma snapshot_buffered_stack {F}(s u:state 64 F)ev rec:
code s=guest_table ->frame_record ev ->w2n rec+104<=w2n ev ->buffered_stack s ev rec ->
caller_path(before_call "frame_start") process_launch_tail u prepared s ->buffered_stack u ev rec.
Proof.
intros C Fr Gap (Stack & Buf) Path;split;[exact(snapshot_stack s u ev rec C Fr Gap Stack Path)|].
destruct Stack as(Ev & R & _);destruct(before_mark_state _ _ _ _ _ Path)as(last & Snap & Same).
destruct(snapshot_effect s last rec C R Snap)as(G & Keep).
apply(buffer_data_transfer last u ev (eq_sym Same));apply(buffer_fields_transfer s last ev);[now rewrite G| |exact Buf].
intros i I;unfold gas_cell;apply Keep;intro Eq;apply(f_equal w2n)in Eq;destruct Fr as(_ & Fit & _);change(w2n ev+280<=2965299200)in Fit.
unfold buffer_offset in I;rewrite !frame_slot_offset in Eq by(change(dimword 64)with 18446744073709551616;intuition lia);intuition lia.
Qed.
Lemma quiet_start_buffered_stack {F}(s t:state 64 F)ev rec rv:
mapped s ->frame_record ev ->w2n rec+104<=w2n ev ->buffered_stack s ev rec ->quiet_system_message s ev ->
evaluate(function_body guestFn_frame_start,s)=(Some(panSem.Return rv),t) ->buffered_stack t ev rec.
Proof.
intros M Fr Gap (Stack & Buf) Quiet Run;split;[exact(quiet_start_stack s t ev rec rv M Fr Gap Stack Quiet Run)|].
destruct Stack as(Ev & Cur & Em & _);exact(quiet_start_buffer s t ev rec rv M Em Ev Cur Fr Gap Quiet Run Buf).
Qed.
End Qz1990.

Module Qz1991.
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
Import Qz198f Qz12c1 Qz12d2 Qz127b Qz12d3.
Import Qzfb0.
Lemma snapshot_length {F}(s u:state 64 F)ev rec:
code s=guest_table ->frame_record ev ->w2n rec+104<=w2n ev ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->
caller_path(before_call "frame_start") process_launch_tail u prepared s ->gas_cell u ev 32=gas_cell s ev 32.
Proof.
intros C Fr Gap Cur Path;destruct(before_mark_state _ _ _ _ _ Path)as(last & Snap & Same).
destruct(snapshot_effect s last rec C Cur Snap)as(G & Keep).
unfold gas_cell;rewrite <-(f_equal fst Same:memory last=memory u);apply Keep.
intro Eq;apply(f_equal w2n)in Eq;destruct Fr as(_ & Fit & _);change(w2n ev+280<=2965299200)in Fit.
rewrite !frame_slot_offset in Eq by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
Lemma quiet_start_length {F}(s t:state 64 F)child rec ret:
mapped s ->empty_word s ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord child) ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->
frame_record child ->w2n rec+104<=w2n child ->quiet_system_message s child ->
evaluate(function_body guestFn_frame_start,s)=(Some(panSem.Return ret),t) ->gas_cell t child 32=gas_cell s child 32.
Proof.
intros M Em Ev Cur Fr Gap Quiet Run;destruct(quiet_start_table_words s t child rec ret M Em Ev Cur Fr Gap Quiet Run)as(_ & Keep).
assert(Fields:forall i,i=24 \/i=32 \/i=40 ->memory t(child+n2w i)%w=memory s(child+n2w i)%w).
{ intros i I;apply Keep;pose proof(proj1(proj2 Fr))as Roof;change(w2n child+280<=2965299200)in Roof.
split;[intros off O E;apply WORD_EQ_ADD_LCANCEL in E;apply(f_equal w2n)in E;rewrite !w2n_n2w,!N.mod_small in E by(change(dimword 64)with 18446744073709551616;cbn in O;intuition lia);cbn in O;intuition lia|
intro E;apply(f_equal w2n)in E;rewrite !frame_slot_offset in E by(change(dimword 64)with 18446744073709551616;lia);lia]. }
apply Fields;auto.
Qed.
End Qz1991.

Module Qz1992.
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
Import Qz382 Qzd77 Qzd76 Qz381 Qz4a2 Qz3b3 Qz4a1 Qzdc3 Qz1003 Qz1397 Qz895 Qz3ba Qz3b8 Qze0 Qz1c6 Qzc3 Qz173 Qz1c7 Qz159 Qzddd Qz107e Qzd7f Qz8b8 Qz1da Qzf0 Qz891 Qzd4 Qz7ca Qz1 Qz2ac Qz4a Qz63 Qz4f Qz18 Qz1e Qz5 Qz3 Qz81 Qze1 Qze3 Qz54.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qz1398 Qze48 Qz17c.
Local Example wrapper_result_rollback_globals:
forallb(fun k=>forallb(Qz17c.entry_ok k in_alloc)(functions guestAst))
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
- exact(Qz7ca.reached_byte_order _ _ _ _ Full).
- intros a End;change(memory(state_frame en)a=memory s a);rewrite EnFrame;exact(Keep a End). }
exists en,mid,frame,post,last,stop.
refine(conj Full(conj Body(conj(reached_trans _ _ _ _ _ _ Visit At)
(conj Frame(conj Bind(conj Results(conj Final(conj Message(conj Room(conj Layout(conj Span Keys))))))))))).
Qed.
End Qz1992.

Module Qz1993.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panSem.
Import Parameters.
Import Qz1398 Qz139e Qz3ba Qz3b8 Qz1da Qz382 Qz4a2 Qz8b7 Qzddd Qzd66 Qzd62 Qze40 Qzd65 Qz1194 Qz118e Qz13a0 Qz107e Qzd4 Qz1 Qz54 Qz2ac Qz4a Qz18 Qz1e Qze1 Qz81.
Import Qz16b3 Qz1992 Qze48.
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
End Qz1993.

Module Qz1994.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qz1218 Qz150a Qze48 Qz17c Qz1e Qz18 Qz5 Qz3 Qz81.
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
End Qz1994.

Module Qz1995.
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
Import Qzd4 Qz8c Qz1 Qz5 Qz3 Qz81 Qzdcb Qzdca Qz1535 Qz1466 Qzc08.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import alignment.
Import Qz18 Qz1467 Qz11aa Qzebc Qz68b Qz683 Qz66e Qz158 Qz4f Qz4a Qz378 Qz1464 Qz2ac Qzc06 Qz159 Qz11ab Qz54 Qzed5 Qzc09 Qzc0c.
Import Qze99 Qz153c Qz1532 Qz1522 Qz17c Qz1524 Qze98 Qzf79 Qzeef Qze9f Qzd54 Qz6ad Qz11a9 Qzeed.
Import Qz153d Qz153e Qz154a Qzd52 Qz1ba Qz1557.
Import Qz1558 Qz1559 Qz1538 Qz1537 Qz1c ProtectedGlobal Qz86.
Import Qz155a Qz5f3 Qze1 Qz1c6.
Import Qz1550 Qz1540 Qz153f Qz670 Qze3.

Import Qz155c Qz1551.
Import Qz155d Qz1542 Qzf0d.

Import Qz1556 Qz8c5 Qz6a5 Qz184.

Import Qz1560 Qz1c7.

Import Qz1561.

Import Qz1562 Qz1563.

Import Qz155b Qz155f Qz1564 Qz1565 Qz155e.


Import Parameters.
Import Qz1566 Qz1525 Qz8c7 Qz16bc Qzf0 Qz1e Qz67 Qz1c6 Qz1c Qz679.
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
End Qz1995.

Module Qz1996.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz1190 Qz118b Qz117f Qz1182 Qz1180 Qz114a Qz111f Qz8b7 Qzd64 Qz1157 Qz114e Qz8f2 Qzdd7 Qz8c3 Qzdd9 Qzcdb Qz8d7 Qz8b8 Qz54 Qz679 Qz906 Qz7 Qz1099 Qz1c3 Qz23 Qz44f Qz8e9 Qz1181 Qzde2 Qz5d5 Qz1c6 Qz5 Qz3 Qze1 Qz81 Qz1 Qz18 Qz1e Qz2ac Qze3.
Import Qz1191.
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
reached Qz1e.entry_call start output_init out ->reached output_init out opt s ->
active_catalog s ->w2n bs<=floor ->w2n sponge_frontier<=w2n bs ->
sourceBase<=w2n addr ->w2n addr+20<=w2n bs ->has_word s(strlit "addr")addr ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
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
End Qz1996.

Module Qz1997.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz1191 Qz1194 Qzab5 Qzbfc Qz109b Qz450 Qz64 Qz1190 Qz118b Qz117f Qz1182 Qzddd Qz1180 Qz114a Qz111f Qz8b7 Qzd64 Qz1157 Qz114e Qz8f2 Qzdd7 Qz8c3 Qzdd9 Qz8d7 Qz8b8 Qz54 Qz679 Qz906 Qz1099 Qz1c3 Qz23 Qz44f Qz8e9 Qz1181 Qzde2 Qz5d5 Qz1c6 Qz5 Qz3 Qze1 Qz81 Qz1 Qz18 Qz1e Qz2ac Qze3.
Import Qz1996 Qz159.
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
reached Qz1e.entry_call start output_init out ->reached output_init out (function_body guestFn_get_account)s ->
active_catalog s ->w2n bs<=floor ->w2n sponge_frontier<=w2n bs ->
sourceBase<=w2n addr ->w2n addr+20<=w2n bs ->has_word s(strlit "addr")addr ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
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
End Qz1997.

Module Qz1998.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz1195 Qz1196 Qz115c Qz116d Qz1136 Qzcca Qz6ad Qz876 Qz6ac Qz17c Qzccc Qz10aa Qzd51 Qz1197 Qz32a Qz1191 Qz1194 Qzab5 Qzbfc Qz109b Qz450 Qz1190 Qz118b Qz117f Qz1182 Qz1180 Qz114a Qz111f Qz8b7 Qzd64 Qz1157 Qz114e Qz8f2 Qzdd7 Qz8c3 Qzdd9 Qz8d7 Qz8b8 Qz54 Qz679 Qz906 Qz1099 Qz1c3 Qz23 Qz44f Qz8e9 Qz1181 Qzde2 Qz5d5 Qz1c6 Qz5 Qz3 Qze1 Qz81 Qz1 Qz18 Qz1e Qz2ac Qze3.
Import Qz1997 Qz11e5 Qz159.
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
reached Qz1e.entry_call start output_init out ->reached output_init out (function_body guestFn_ext_code_of)s ->
active_catalog s ->w2n bs<=floor ->w2n sponge_frontier<=w2n bs ->
sourceBase<=w2n addr ->w2n addr+20<=w2n bs ->has_word s(strlit "addr")addr ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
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
End Qz1998.

Module Qz1999.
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
Import Qzdef Qz8f2.
Import alignment.
Import Qz1693.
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
End Qz1999.

Module Qz199a.
Import Base.
Import words.
Import panSem pan_commonProps.
Import Qzd64 Qz1844 Qz8c5 Qz6aa Qzd5d Qz6a4 Qz184 Qzd4 Qz159.
Import Qz6a5 Qzc08.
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
End Qz199a.

Module Qz199b.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import Qz1148 Qzdef Qz1999 Qzd64 Qz2ac Qz18 Qz5 Qz3 Qz81 Qze1 Qz159 Qzd4 Qz4a Qz6a4 Qz8c5 Qzefe Qz670 Qz9d Qz8f2.
Import Qz6a5 Qzc08 Qz199a Qz16b1 Qz1844 Qzd60.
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
End Qz199b.

Module Qz199c.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qz118b Qz118f Qzdd7 Qz8c3 Qzd64 Qzd71 Qz8c5 Qz6aa Qz6a5 Qzd5d Qz8b7 Qz8f2 Qzc0c Qz54 Qz8f Qz18 Qz1e Qz5 Qz3 Qz81 Qze1 Qzd4 Qzc08 Qzd60 Qzd5e Qz184 Qz1 Qz662 Qz670.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import Qz1190 Qz1693 Qz199a.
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
End Qz199c.

Module Qz199d.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz1195 Qz1196 Qz115c Qz116d Qz1136 Qzcca Qz6ad Qz876 Qz6ac Qz17c Qzccc Qz10aa Qzd51 Qz1197 Qz32a Qz1191 Qz1194 Qzab5 Qzbfc Qz109b Qz450 Qz1190 Qz118b Qz117f Qz1182 Qz1180 Qz114a Qz111f Qz8b7 Qzd64 Qz1157 Qz114e Qz8f2 Qzdd7 Qz8c3 Qzdd9 Qz8d7 Qz8b8 Qz54 Qz679 Qz906 Qz1099 Qz1c3 Qz23 Qz44f Qz8e9 Qz1181 Qzde2 Qz5d5 Qz1c6 Qz5 Qz3 Qze1 Qz81 Qz1 Qz18 Qz1e Qz2ac Qze3.
Import Qz1997 Qz11e5 Qz159.
Import Qz1998 Qz16b2 Qz199b Qz199c Qz6a5 Qzc08 Qz8c5 Qzd4 Qz670 Qzc06 Qzd14 Qzcee Qz4f Qz4a.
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
reached Qz1e.entry_call start output_init out ->reached output_init out (function_body guestFn_ext_code_of)s ->
active_catalog s ->w2n bs<=floor ->w2n sponge_frontier<=w2n bs ->
sourceBase<=w2n addr ->w2n addr+20<=w2n bs ->has_word s(strlit "addr")addr ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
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
End Qz199d.

Module Qz199e.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz1195 Qz1196 Qz115c Qz116d Qz1136 Qzcca Qz6ad Qz876 Qz6ac Qz17c Qzccc Qz10aa Qzd51 Qz1197 Qz32a Qz1191 Qz1194 Qzab5 Qzbfc Qz109b Qz450 Qz1190 Qz118b Qz117f Qz1182 Qz1180 Qz114a Qz111f Qz8b7 Qzd64 Qz1157 Qz114e Qz8f2 Qzdd7 Qz8c3 Qzdd9 Qz8d7 Qz8b8 Qz54 Qz679 Qz906 Qz1099 Qz1c3 Qz23 Qz44f Qz8e9 Qz1181 Qzde2 Qz5d5 Qz1c6 Qz5 Qz3 Qze1 Qz81 Qz1 Qz18 Qz1e Qz2ac Qze3.
Import Qz1997 Qz11e5 Qz159.
Import Qz1998 Qz16b2 Qz199b Qz199c Qz6a5 Qzc08 Qz8c5 Qzd4 Qz670 Qzc06 Qzd14 Qzcee Qz4f Qz4a.
Import Qz199d Qz8cb Qz6a6 Qz676 Qz158 Qz184 Qz189 Qzc09 Qzc0c Qz6a4 Qzd5e.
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
reached Qz1e.entry_call start output_init out ->reached output_init out (function_body guestFn_ext_code_of)s ->
active_catalog s ->w2n bs<=floor ->w2n sponge_frontier<=w2n bs ->
sourceBase<=w2n addr ->w2n addr+20<=w2n bs ->has_word s(strlit "addr")addr ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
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
End Qz199e.

Module Qz199f.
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
Import Qz13a3 Qz11e5 Qz1191 Qz1393 Qz118b Qzd64 Qz8b7 Qz13a9 Qzce6 Qz8cc Qz8c7 Qzde0 Qzbfc Qz13aa Qz13ab Qz7 Qz44f Qz1c3 Qz1e Qz5 Qz3 Qz81 Qze1 Qz18 Qz2ac Qze3 Qz1c6 Qz5d5 Qz1 Qz8f2 Qz54 Qz23 Qz450 Qz10aa Qzdf7 Qz6ad Qz8d7.
Import Qz13ac.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation body := (function_body guestFn_process_unchecked_system_transaction).
Local Abbreviation ext_body := (function_body guestFn_ext_code_of).
Local Abbreviation ext_site := (DecCall(strlit "code")(Comb[One;One])(strlit "ext_code_of")
[Var Local(strlit "target")]system_ext_tail).

Import Qze48 Qz1994 Qz1995.
Import Qz17c Qz6ad Qzd4 Qz199e Qz1525 Qz1524 Qz8cb Qz6a8 Qz6a6 Qz8c5 Qzd52 Qzd54 Qz876 Qz158 Qz184 Qz6a5 Qz88f.
Theorem returning_system_catalog_after_ext_code_with_rollback input ctxt s0 k out sys fin lower bs pl rows n bo arr cell rv:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start output_init out ->reached output_init out body sys ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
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
{ assert(FreshSite:reached Qz1e.entry_call start Qz8c7.fresh_tx_call sys).
{ pose proof At as FreshRoot;change(reached Qz1e.entry_call start(transaction_with_catalog true)sys)in FreshRoot.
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
assert(FreshSite:reached Qz1e.entry_call start Qz8c7.fresh_tx_call sys).
{ pose proof At as Root;change(reached Qz1e.entry_call start(transaction_with_catalog true)sys)in Root.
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
(eq_refl:keeps_key(strlit "journal") after_init_name Qz8c7.fresh_tx_call=true) _ _ Fresh);exact JournalName. }
rewrite Jmid in J0.
injection J0 as <-.
exists ready,last,tx,log,buf,directory,floor;split;[exact LogOrder|].
split.
{ change(FLOOKUP(globals post)(strlit "journal")=Some(ValWord log)).
rewrite(ext_code_keeps_rollback_globals ent post _ (strlit "journal") (proj1 Mm) Call ltac:(cbn;tauto)).
change(FLOOKUP(globals mid)(strlit "journal")=Some(ValWord log)).
rewrite(run_keeps_key _ _ Fixed (_,sys)(path_code _ _ (proj1 M) _ _ At)
(eq_refl:keeps_key(strlit "journal") after_init_name Qz8c7.fresh_tx_call=true) _ _ Fresh);exact JournalName. }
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
End Qz199f.

Module Qz19a0.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz13ad Qz11e5 Qz1393 Qz118b Qz1194 Qzd64 Qz8b7 Qzd65 Qzd61 Qz107e Qzdf7 Qz10aa Qz1c3 Qz6ad Qzde8 Qzde9 Qzdeb Qzdec Qz4ff Qz8cc Qz3b7 Qz3b8 Qz1c7 Qz7ca Qz1e Qz5 Qz3 Qz81 Qze1 Qz18 Qz2ac Qze3 Qz23 Qz1c6 Qz5d5 Qz1 Qz8f2 Qz54 Qz159 Qz450 Qz44f Qz118e Qz184 Qzd4 Qz13ae Qzcc1 Qz4f9 Qz13af.
Import Qz13ac.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation body := (function_body guestFn_process_unchecked_system_transaction).

Import Qz13b0 Qz199f Qz16b2 Qzd52 Qze48 Qz158 Qz8c5 Qz6a5 Qz16b1 Qz4a Qz670.
Local Example system_constructor_rollback_globals:
forallb(fun k=>tail_key_check k 6 path_after_ext system_ext_tail)
[journal_key;strlit "journal";strlit "journal_cap"]=true.
Proof. vm_compute;reflexivity. Qed.

Theorem returning_system_catalog_at_wrapper_with_empty_rollback_fields input ctxt s0 k out sys fin lower bs pl rows n bo arr cell rv:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start output_init out ->reached output_init out body sys ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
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
pose proof(Qz7ca.reached_byte_order _ _ _ _ From)as Byte.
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
End Qz19a0.

Module Qz19a1.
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
Import Qz13a1 Qzd66 Qzd62 Qz13b0 Qz1397 Qz1393 Qz118b Qzd65 Qzd64 Qz8b7 Qzd75 Qzdbf Qzdbd Qzdfe Qzdf7 Qzdfc Qz5ff Qz3b7 Qz382 Qz1da Qz4a2 Qz5c0 Qz3b5 Qzbfc Qz150 Qz44f Qz1c3 Qz5d5 Qz1c6 Qz54 Qz1 Qz5 Qz3 Qz81 Qze1 Qz18 Qz1e Qz2ac Qze3 Qz23 Qz450 Qzd4 Qzddd Qz4a Qzef Qz8b8 Qz118e Qz184.
Import Qz13ac.
Import Qz16b3 Qz1993 Qz19a0.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation body := (function_body guestFn_process_unchecked_system_transaction).

Theorem returning_system_catalog_at_reserved_process_with_rollback input ctxt s0 k out sys fin lower bs pl rows n bo arr cell rv:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start output_init out ->reached output_init out body sys ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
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
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qz23.declaration_domain guestAst _ s0 D)]).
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
End Qz19a1.

Module Qz19a2.
Import Qzddd.
Import Qz159.
Import Qzdbe.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz1 Qz8c Qz50 Qz51 Qz40 Qz64 Qz4d Qz73 Qz1c5 Qz9e Qz68 Qzd4.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qz67 Qz8f Qzf7 Qze7.
Import Qz381 Qz2e0.
Import Qzdf Qz3af Qz380 Qz42.
Import Qz3b0 Qz173 Qz55 Qz56.
Import Qz382 Qz3b1 Qz320 Qze3 Qze0 Qz18 Qz1da Qz81 Qzc3.
Local Opaque message_wrapper route_site frame_results evaluate guest_table guestAst.
Import Qz3b2 Qz2c2 Qzf0.
Import Qzef Qzde.
Import Qz3b5 Qz896 Qz5fa Qz895 Qze1 Qz8af Qz899 Qze3 Qz23 Qz5d5 Qz330 Qz1da Qz2ea Qz2e0 Qz3b4 Qz54.
Import Parameters SourceSemantics.
Local Opaque guest_table guestAst evaluate.
Import Qzdbd Qz8b2 Qzd76 Qz3b6 Qz3b8 Qz4a6 Qzd4.
Import Qzd64 Qzddb Qzde9 Qz2b5 Qz2ac.
Import Qz13b3 Qz16b3 Qze48.
Local Definition rollback_open_names:=opening_catalog_names++[journal_key;strlit "journal";strlit "journal_cap"].
Local Example rollback_open_names_kept:forallb opening_group_key rollback_open_names=true.
Proof. vm_compute;reflexivity. Qed.
Import Qz6f5 Qze14 Qze11 Qze15 Qzd65 Qzd7b.
Import Qz450 Qz6b4 Qze43 Qz63 Qz897 Qzd7f Qzbfc Qz1082 Qz13b2.
Lemma active_process_open_rollback_fields input ctxt s0 k lower s t frame msg te bs pl rows n bo arr tx log builder address:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1e.entry_call start(lower+1) ->saved_pair_words Qz1e.entry_call start(lower+1) ->
reached Qz1e.entry_call start process_body s ->has_word s(strlit "msg")msg ->empty_message s msg te ->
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
assert(Enter:Qz81.entry_call b(strlit "frame_open")[Var Local(strlit "msg");Const(n2w 0)] frame_open_body ls sh)by(exists vs;auto).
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
End Qz19a2.

Module Qz19a3.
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
Import Qz4f5 Qz55 Qz56 Qz60c Qz479 Qz478 Qz477 Qz473 Qze50 Qzdf7 Qz31e Qz2ac Qze1.
Import Qze68 Qz1c7.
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
End Qz19a3.

Module Qz19a4.
Import Qzd5d Qzdf6 Qzd65 Qz670.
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
Import Qzd66.
Import Qze99 Qze97.
Import Qz1055 Qzebc Qzef0 Qz1056.
Import Qz1078 Qz1077 Qz1076 Qz1067 Qzcdb Qz1079 Qzf83.
Import Qz107b Qz107c Qz107d Qz1052 Qz107e.
Import Qz1080 Qz1051.
Import Qz1081.
Import Qz6fe Qz64f Qz628 Qz629 Qz8b8 Qz630 Qz14b.
Import Qz1082 Qz1083 Qz874 Qz873 Qzeed Qzefe Qz600 Qz632 Qz5bf Qz8eb.
Import Qzc0c Qz137c.
Import Qzdfb Qzdc3 Qz2ac Qz63 Qzde9 Qz382 Qzd76 Qz3ba Qz4a1 Qz10ff Qz1c7.
Import Qzd7f.
Import Qz1399 Qz381.
Import Qz13b2 Qzd77 Qzf0 Qzc3 Qz4a2 Qz1da.
Import Qzddd Qzed2.
Import Qz13cc Qz13cd Qzf3e Qzde Qzf40 Qz15c0 Qz2b5 Qz8b1.
Import Qz50 Qz51.
Import Qz19a3 Qz3e4 Qz1708 Qz870 Qz621 Qz620 Qz61a Qze77 Qz3d2 Qz477 Qz479 ProtectedGlobal Qzd65 Qz17c.
Definition direct_dispatch_store (q:prog 64):=match q with Store a e=>dispatch_direct a e|_=>false end.




Local Opaque dispatch_body evaluate guest_table.
End Qz19a4.

Module Qz19a5.
Import Qzd5d Qzdf6 Qzd65 Qz670.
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
Import Qzd66.
Import Qze99 Qze97.
Import Qz1055 Qzebc Qzef0 Qz1056.
Import Qz1078 Qz1077 Qz1076 Qz1067 Qzcdb Qz1079 Qzf83.
Import Qz107b Qz107c Qz107d Qz1052 Qz107e.
Import Qz1080 Qz1051.
Import Qz1081.
Import Qz6fe Qz64f Qz628 Qz629 Qz8b8 Qz630 Qz14b.
Import Qz1082 Qz1083 Qz874 Qz873 Qzeed Qzefe Qz600 Qz632 Qz5bf Qz8eb.
Import Qzc0c Qz137c.
Import Qzdfb Qzdc3 Qz2ac Qz63 Qzde9 Qz382 Qzd76 Qz3ba Qz4a1 Qz10ff Qz1c7.
Import Qzd7f.
Import Qz1399 Qz381.
Import Qz13b2 Qzd77 Qzf0 Qzc3 Qz4a2 Qz1da.
Import Qzed2.
Import Qz13cc Qz13cd Qzf3e Qzde Qzf40 Qz15c0 Qz8b1.
Import Qz50 Qz51.
Import Qz19a3 Qz3e4 Qz870 Qz620 Qz61a Qze77 Qz3d2 Qz477 Qz479 Qzd65.
Import Qz17b Qz496 Qz498 Qz2c8 Qz2b5 ProtectedGlobal Qz17c Qzddd.
Import Qz621 Qz2ef Qze05 Qz48f Qz49b Qz81 Qz4f5 Qz56 Qz1708 Qz19a4.
Import Qzd0e Qz4cb Qz2bc Qz8af Qz36d Qze04 Qz1a9 Qz3b4.
Lemma preparation_is_reached {F}(s:state 64 F):reached process_child_tail s preparation s.
Proof.
assert(Site:reached process_child_tail s (Seq preparation prepared)s).
{ eapply reached_child;[apply reached_root|apply seq_right_run;rewrite evaluate_eqn;reflexivity]. }
eapply reached_child;[exact Site|apply seq_left_run].
Qed.
End Qz19a5.

Module Qz19a6.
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
Import Qz13a1 Qzd66 Qzd62 Qz13b0 Qz1397 Qz1393 Qz118b Qzd65 Qzd64 Qz8b7 Qzd75 Qzdbf Qzdbd Qzdfe Qzdf7 Qzdfc Qz5ff Qz3b7 Qz382 Qz1da Qz4a2 Qz5c0 Qz3b5 Qzbfc Qz150 Qz44f Qz1c3 Qz5d5 Qz1c6 Qz54 Qz1 Qz5 Qz3 Qz81 Qze1 Qz18 Qz1e Qz2ac Qze3 Qz23 Qz450 Qzd4 Qzddd Qz4a Qzef Qz8b8 Qz118e Qz184.
Import Qz13ac.
Import Qz16b3 Qz1993 Qz19a0.
Open Scope N_scope.
Import Qz159 Qz19a1 Qzd61 Qz676 Qz6a4 Qz158 Qz184 Qz4a Qzddd.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation body := (function_body guestFn_process_unchecked_system_transaction).
(* The reserved process entry of the initialized system call, with both warm tables of the message still empty. *)
Theorem system_process_warm input ctxt s0 k out sys fin lower bs pl rows n bo arr cell rv:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start output_init out ->reached output_init out body sys ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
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
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qz23.declaration_domain guestAst _ s0 D)]).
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
Import Qz19a2 Qz3b4 Qzd65.
(* At the opened child (process_child_tail), both warm tables of the system message are still empty. *)


Import Qz4f Qz36d Qz1010 Qz51 Qz1da Qz328 Qz321 Qz8b0 Qz36e Qz378 Qz8c Qz17a Qz1c6 Qz150f Qz55 Qz8f Qz81 Qze3 Qz3b5 Qzef Qz50.
Example child_tail_shapes:process_child_tail=Seq panLang.Skip(Seq preparation prepared) /\
prepared=Seq panLang.Skip(DecCall(strlit "snapshot")One(strlit "state_snapshot")[](Seq snapshot_store process_launch_tail)) /\
FLOOKUP guest_table(strlit "state_snapshot")=Some([],(panLang.Return(Var Global(strlit "journal_n")),One)).
Proof. repeat split;vm_compute;reflexivity. Qed.
(* From the opened child, a normal preparation leads to the launch; between them only cur_cont+24 changes. *)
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

(* At the launch: the two warm slots and the empty storage-key table survive a normal preparation whose depth_prepare
   stores miss those cells; the access-address table stays empty when its root cell is also missed (no delegated warm write). *)
End Qz19a6.

Module Qz19a7.
Import Qz8b7.
Import Qzd5d Qzdf6 Qzd65 Qz670.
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
Import Parameters.
Import Qz6ad Qz876 Qz877 Qz1e Qz32b Qz330 Qz88f Qz8f Qz173 Qz7 Qz55 Qz8c Qz18.
Import Qze3 Qz4ff Qz32a Qz890 Qz8b9 Qz8d0 Qz4a6 Qz4a5 Qz4f9 Qz3b8 Qzf7 Qz159 Qz4f Qz31e Qz2db.
Import SourceSemantics.
Import Qz2ac Qz23 Qz453 Qz8d4 Qz6aa Qz6a4 Qz6a6 Qz6a5 Qz184 Qz64a Qz44a Qz874.
Import Qz8cb Qz8dd Qz676.
Import Qz8de.
Import lemmas.
Import Qz450 Qzd4 Qz67 Qz8ec Qz44f Qz8eb.
Import Qz8f3 Qz8ea Qz8e6 Qz7c5 Qz8f4 Qz362 Qz883 Qze6.
Import Qz8f5 Qz8fd Qz8fe Qz8ff Qz908 Qz8f6.
Import Qzae4 Qzae5.
Import Qzb01 Qzae6.
Import Qzb02 Qzb03 Qzb1d Qzb5f Qzb9c Qzb1e Qzb5c Qzb5b Qz82c.
Import Qzb9d Qzba0.
Import Qz31b Qzc4a Qzc53 Qzc54.
Import Qz63 Qzc55 Qzc7f Qzc80 Qzc75 Qz1c6 Qzc49.
Import Qzc81 Qzc87 Qzc85 Qzc88 Qz624.
Import Qzcab Qzcac Qzc77 Qzc63 Qzc60 Qzfc Qz2e9 Qz4fa.
Import Qzcad Qz1c2.
Import Qzcb0 Qzcaf Qz1c3 Qzcb3 Qzcb8.
Import Qzcb9 Qzd1f Qzd20 Qzd21 Qzd22 Qzd23.
Import Qzd45 Qzd43 Qzd41 Qzd46.
Import Qzd57 Qzd58 Qzcc1 Qzcc3 Qzcc2 Qz54.
Import Qz8f2 Qzc0b.
Import Qzd59 Qzc0c Qzc08 Qzcca Qzcb7 Qzd5a Qzd4f Qzd52.
Import Qzc09 Qz8c5 Qzd5b Qz5ad Qzc06.
Import Qz663 Qzc07 Qz662.
Import alignment.
Import Qzd5e Qzd5f.
Import Qzd64 Qzd6f Qz6a8.
Import Qzd71.
Import Qzdda Qz455 Qz319 Qz2f2 Qz197 Qzcee Qzd14 Qz8e9 Qz8d7 Qzd13.
Import Qzddb.

Import Qz515 Qz672.
Import Qz5ae Qz50e Qz66f Qz5b7 Qz189 Qz640 Qz63e.
Import Qz16b Qz158 Qz873 Qz50 Qz5b2 Qz5b6 Qz5b0 Qz54b.
Import Qz679 Qz384 Qz15a.
Import Qz8d6.
Import Qz3ba Qz8cc Qz8d8 Qz3b7.
Import Qz150 Qzcde Qzaa1 Qz4f5 Qz16a Qza9f Qz3b5 Qzef Qz906.
Import Qzcdf Qzc01.
Import Qzceb Qzce5.
Import Qzded Qzad2.
Import Qzdee.
Import Qzdf0.
Import Qzdf7.
Import Qzdf5.
Import Qze19.
Import Qzde3 Qzde4 Qzcdb.
Import Qze1b Qze2c Qzd0e Qz621.
Import Qze30.
Import Qze1a Qzddc Qze1c Qzcda Qzcbf Qzde6.
Import Qze31 Qze32 Qze3f.
Import Qzdf1 Qze40.

Import Qzdf4.
Import Qzed2 Qzc08 Qzd66 Qzdf2 Qz8c3 Qz8d5 Qzc09 Qzd60 Qzdef Qz9d.
Import Qz1857.

(* Segment frames of the delegated aa row across the lead's prepare_dispatch steps. *)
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
reached Qz1e.entry_call start(function_body guestFn_process_unchecked_system_transaction)sys ->
reached (function_body guestFn_process_unchecked_system_transaction)sys after_block_read en ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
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
reached Qz1e.entry_call start(function_body guestFn_process_unchecked_system_transaction)sys ->
reached (function_body guestFn_process_unchecked_system_transaction)sys after_block_read en ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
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
reached Qz1e.entry_call start(function_body guestFn_process_unchecked_system_transaction)sys ->
reached (function_body guestFn_process_unchecked_system_transaction)sys dispatch_body dispatch ->reached dispatch_body dispatch block_lookup_tail st ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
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
reached Qz1e.entry_call start (function_body guestFn_process_unchecked_system_transaction)sys ->
reached (function_body guestFn_process_unchecked_system_transaction)sys dispatch_body dispatch ->reached dispatch_body dispatch (function_body guestFn_ext_code_of)ex ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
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
assert(B:FLOOKUP(globals lookup)(strlit "bs")=FLOOKUP(globals ex)(strlit "bs"))by(exact(proj2(reached_keeps_key _ _ (proj1 Qz8eb.block_pointer_after_init) (function_body guestFn_ext_code_of) ex _ lookup (proj1 Me) eq_refl Visit))).
rewrite B,B0 in BsL;injection BsL as <-.
assert(Gl:message_tables_owning lookup bs tx msg fence first owns).
{ apply(owned_message_tables_frame result lookup bs tx msg fence first owns hp next);try assumption;now rewrite B,B0,BG. }
pose proof(code_return_seg lookup codefin bs pl rows n bo arr tx log builder msg fence first owns Cover cv r (path_mapped _ _ _ _ M Root) Gl Buf (proj1 Order)(proj2 Order) Tl Code)as K7.
intros b len x Sg C;change(memory(state_frame ef)x=memory ex x);rewrite Exit;change(memory codefin x=memory ex x).
rewrite(K7 b len x Sg C),(K6 b len x Sg C),(K5 b len x Sg C),(K1 b len x Sg C);change(memory(state_frame mark)x=memory ex x);now rewrite Entry.
Qed.
End Qz19a7.

Module Qz19a8.
Import Base.
Import words alignment.
Import panSem.
Import Qz662 Qz128b Qz63e Qz128c Qz66e Qz675 Qz152e Qz670 Qzc08 Qzc06 Qz663.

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
End Qz19a8.

Module Qz19a9.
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
Import Qz5 Qz3 Qz159 Qz4f Qz18 Qz55 Qz54 Qz81 Qz16b8 Qz19a8 Qzefe Qzebc Qzc08 Qz670 Qz123d Qz1c6 Qzfbb Qzd4 Qz1 Qz4a Qz16fc.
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
(* warm_address(addr) inserts addr into the frame's access-address table (the table at ev+168): its linked-or-empty
   shape survives (possibly relocated), given a fresh aligned 24-byte key below the heap and apart from the table. *)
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
(* The call site in prepare_dispatch: warm_address(daddr) evaluated from the caller state x. *)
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
Import Qz11ab Qzef0 Qzeed.
(* The delegated address buffer is allocated at the old heap pointer, so it is apart from any table ready there. *)
Lemma fresh_key_apart {F}(s:state 64 F) h0 r a:truncate_row s h0 r ->w2n h0<=w2n a ->apart_from(fun b len=>b=a /\len=24)r.
Proof. intros Tr Le b len c k[-> ->]Sg;pose proof(row_segments_below s h0 r c k Tr Sg);unfold segment_apart;lia. Qed.
(* Composition at the call site: the table is ready at the pre-allocation heap h0, daddr=h0 is aligned, and the heap is now h1>=h0+24. *)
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
(* Composition over prepare_dispatch's delegated branch with the two remaining obligations stated as explicit segment frames:
   (F1) from the dispatch entry en to the warm_address call state x, memory on the access table's segments is unchanged;
   (F2) from the state y after the call to the dispatch end, memory on the (possibly relocated) table's segments is unchanged.
   The slot ev+168 at x and the delegated buffer facts (daddr = h0, heap h1 >= h0+24) are the call-site facts. *)
End Qz19a9.

Module Qz19aa.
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
Import Parameters.
Import Qz6ad Qz876 Qz877 Qz1e Qz32b Qz330 Qz88f Qz8f Qz173 Qz7 Qz55 Qz8c Qz18.
Import Qze3 Qz4ff Qz32a Qz890 Qz8b9 Qz8d0 Qz4a6 Qz4a5 Qz4f9 Qz3b8 Qzf7 Qz159 Qz4f Qz31e Qz2db.
Import SourceSemantics.
Import Qz2ac Qz23 Qz453 Qz8d4 Qz6aa Qz6a4 Qz6a6 Qz6a5 Qz184 Qz64a Qz44a Qz874.
Import Qz8cb Qz8dd Qz676.
Import Qz8de.
Import lemmas.
Import Qz450 Qzd4 Qz67 Qz8ec Qz44f Qz8eb.
Import Qz8f3 Qz8ea Qz8e6 Qz7c5 Qz8f4 Qz362 Qz883 Qze6.
Import Qz8f5 Qz8fd Qz8fe Qz8ff Qz908 Qz8f6.
Import Qzae4 Qzae5.
Import Qzb01 Qzae6.
Import Qzb02 Qzb03 Qzb1d Qzb5f Qzb9c Qzb1e Qzb5c Qzb5b Qz82c.
Import Qzb9d Qzba0.
Import Qz31b Qzc4a Qzc53 Qzc54.
Import Qz63 Qzc55 Qzc7f Qzc80 Qzc75 Qz1c6 Qzc49.
Import Qzc81 Qzc87 Qzc85 Qzc88 Qz624.
Import Qzcab Qzcac Qzc77 Qzc63 Qzc60 Qzfc Qz2e9 Qz4fa.
Import Qzcad Qz1c2.
Import Qzcb0 Qzcaf Qz1c3 Qzcb3 Qzcb8.
Import Qzcb9 Qzd1f Qzd20 Qzd21 Qzd22 Qzd23.
Import Qzd45 Qzd43 Qzd41 Qzd46.
Import Qzd57 Qzd58 Qzcc1 Qzcc3 Qzcc2 Qz54.
Import Qz8f2 Qzc0b.
Import Qzd59 Qzc0c Qzc08 Qzcca Qzcb7 Qzd5a Qzd4f Qzd52.
Import Qzc09 Qz8c5 Qzd5b Qz5ad Qzc06.
Import Qz663 Qzc07 Qz662 Qz670.
Import alignment.
Import Qzd5e Qzd5d Qzd5f Qz8c3.
Import Qzd60 Qzd64 Qzd6f Qz6a8.
Import Qzd71.
Import Qzdda Qz455 Qz319 Qz2f2 Qz197 Qzcee Qzd14 Qz8e9 Qz8d7 Qzd13.
Import Qzddb.
Import Qzde3 Qzde4 Qzcdb.
Import Qze1a Qze1b Qzddc Qzdf7 Qze1c Qzcda Qzcbf Qzde6 Qzdef.
Import Qz679.
Import Qzd66 Qzd62 Qze1d Qze0b Qze1e Qz9a6 Qzdf2 Qze22 Qze10.
Import Qz621 Qzdc6 Qz3d2 Qze11 Qze23 Qze25 Qze27 Qze29 Qze2a Qz4e8 Qzde Qze01 Qze09 Qzdc9.
Import Qz316 Qz323 Qz6ce Qz378 Qz62d Qz2e0 Qz6f8 Qz6f9 Qz631 Qz629 Qz6fd.
Import Qz6fe Qz873 Qz648 Qz875.
Import Qz895 Qz897 Qz898 Qz381 Qz1da Qz3b5 Qz3b1 Qz64e.
Import Qzd74 Qzd75 Qzd77 Qz8b2 Qz4a2 Qz899 Qz3b4.
Import Qzcf0.
Import Qzd78 Qzdbd Qzdbe Qzdbf Qzdc0 Qz618 Qz17a Qz8b1 Qzdc1 Qz321 Qzdc2 Qz8b5 Qz8b4 Qz1b3 Qz3dc Qz8af Qz36d Qz3de Qzaa2.
Import Qzac9 Qz8e5.
Import Qzace Qz8c9 Qzdc3.
Import Qzdc4.
Import Qzdc5 Qzc0 Qzc3.
Import asm.
Import Qzdc7 Qzef Qz149.
Import Qz4d Qzdc8 Qz8c4 Qz8cc.
Import Qz906.
Import Qzb6.
Import Qzaa3 Qz1c Qzfd Qz9d Qz16a.
Import Qze0a Qz158 Qz18e Qz4f5.
Import Qz515 Qz5b2 Qz5b0 Qzd3.
Import Qze0c.
Import Qze1f.
Import Qze21.
Import ffi.
Import Qz2eb Qz2e3 Qz2c8 Qz2ea Qz2c7.
Import Qz2ec Qzec Qzeb Qz1b0 Qz1a9 Qz1bd Qz2c Qzc Qz40.
Import Qz3bd Qz2e2.
Import Qzf2 Qz2c9.
Import Qz68 Qz3b9 Qz3be Qz3bf.
Import Qz3c0.
Import Qz1b4 Qz2ed Qz3c1 Qz3c2 Qz2ca.
Import Qz2b5 Qz1af Qz3c4 Qz3c7 Qz3c3.
Import Qz3c8 Qz3c9 Qz3ca.
Import Qz3d1 Qz3cd Qz2b6 Qz2c2.
Import Qz3d3 Qz3dd Qz3db Qz2ee.
Import Qz3df Qz3e1.
Import Qz327 Qz3e2 Qz326 Qz1c7.
Import Qz3e4 Qz17b Qz479 Qz473.
Import Qz60b Qz60d Qz60a Qz469.
Import Qz60e Qz329 Qz49f.
Import Qz610 Qz611.
Import Qz47a Qz74 Qz614 Qz616 Qz617 Qz60c Qz615 Qz56 Qz612 Qz477 Qz50 Qz51.
Import Qz61a Qz61b Qz61c Qz42.
Import Qz61d.
Import Qz86f Qz620.
Import Qz170.
Import Qz870.
Import Qzaa4 Qzaa5.
Import Qzaa6 Qzaa7 Qzaa9 Qz625.
Import Qzaaa.
Import Qzaac.
Import Qzaae Qzaaf.
Import Qzcf7 Qzcf8 Qzcf9 Qzab0.
Import Qzab4 Qzab3.
Import Qzcfa.
Import Qzd05 Qzd0e Qze07.
Import Qze08.

Import Qz64.
Import Qze26 Qzde9 Qze16.
Import Qze28 Qzd06 Qz4cb Qz491 Qz2bc.
Import Qze41 Qze31.
Import Qze30.
Import Qze2b Qze18 Qzdfe Qze06 Qze05.
Import Qzebc Qzeed Qzef0 Qz11ab Qzed2 Qzc09 Qz189.
Import Qz5be Qz7c1 Qzc54 Qz3ab Qzd62 Qz19a9.
Import Qz1857 Qz19a7.

(* The delegated aa row through the delegation guard of prepare_dispatch. *)
Import Qz13c3.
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
End Qz19aa.

Module Qz19ab.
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
Import Parameters.
Import Qz6ad Qz876 Qz877 Qz1e Qz32b Qz330 Qz88f Qz8f Qz173 Qz7 Qz55 Qz8c Qz18.
Import Qze3 Qz4ff Qz32a Qz890 Qz8b9 Qz8d0 Qz4a6 Qz4a5 Qz4f9 Qz3b8 Qzf7 Qz159 Qz4f Qz31e Qz2db.
Import SourceSemantics.
Import Qz2ac Qz23 Qz453 Qz8d4 Qz6aa Qz6a4 Qz6a6 Qz6a5 Qz184 Qz64a Qz44a Qz874.
Import Qz8cb Qz8dd Qz676.
Import Qz8de.
Import lemmas.
Import Qz450 Qzd4 Qz67 Qz8ec Qz44f Qz8eb.
Import Qz8f3 Qz8ea Qz8e6 Qz7c5 Qz8f4 Qz362 Qz883 Qze6.
Import Qz8f5 Qz8fd Qz8fe Qz8ff Qz908 Qz8f6.
Import Qzae4 Qzae5.
Import Qzb01 Qzae6.
Import Qzb02 Qzb03 Qzb1d Qzb5f Qzb9c Qzb1e Qzb5c Qzb5b Qz82c.
Import Qzb9d Qzba0.
Import Qz31b Qzc4a Qzc53 Qzc54.
Import Qz63 Qzc55 Qzc7f Qzc80 Qzc75 Qz1c6 Qzc49.
Import Qzc81 Qzc87 Qzc85 Qzc88 Qz624.
Import Qzcab Qzcac Qzc77 Qzc63 Qzc60 Qzfc Qz2e9 Qz4fa.
Import Qzcad Qz1c2.
Import Qzcb0 Qzcaf Qz1c3 Qzcb3 Qzcb8.
Import Qzcb9 Qzd1f Qzd20 Qzd21 Qzd22 Qzd23.
Import Qzd45 Qzd43 Qzd41 Qzd46.
Import Qzd57 Qzd58 Qzcc1 Qzcc3 Qzcc2 Qz54.
Import Qz8f2 Qzc0b.
Import Qzd59 Qzc0c Qzc08 Qzcca Qzcb7 Qzd5a Qzd4f Qzd52.
Import Qzc09 Qz8c5 Qzd5b Qz5ad Qzc06.
Import Qz663 Qzc07 Qz662 Qz670.
Import alignment.
Import Qzd5e Qzd5d Qzd5f Qz8c3.
Import Qzd60 Qzd64 Qzd6f Qz6a8.
Import Qzd71.
Import Qzdda Qz455 Qz319 Qz2f2 Qz197 Qzcee Qzd14 Qz8e9 Qz8d7 Qzd13.
Import Qzddb.
Import Qzde3 Qzde4 Qzcdb.
Import Qze1a Qze1b Qzddc Qzdf7 Qze1c Qzcda Qzcbf Qzde6 Qzdef.
Import Qz679.
Import Qzd66 Qzd62 Qze1d Qze0b Qze1e Qz9a6 Qzdf2 Qze22 Qze10.
Import Qz621 Qzdc6 Qz3d2 Qze11 Qze23 Qze25 Qze27 Qze29 Qze2a Qz4e8 Qzde Qze01 Qze09 Qzdc9.
Import Qz316 Qz323 Qz6ce Qz378 Qz62d Qz2e0 Qz6f8 Qz6f9 Qz631 Qz629 Qz6fd.
Import Qz6fe Qz873 Qz648 Qz875.
Import Qz895 Qz897 Qz898 Qz381 Qz1da Qz3b5 Qz3b1 Qz64e.
Import Qzd74 Qzd75 Qzd77 Qz8b2 Qz4a2 Qz899 Qz3b4.
Import Qzcf0.
Import Qzd78 Qzdbd Qzdbe Qzdbf Qzdc0 Qz618 Qz17a Qz8b1 Qzdc1 Qz321 Qzdc2 Qz8b5 Qz8b4 Qz1b3 Qz3dc Qz8af Qz36d Qz3de Qzaa2.
Import Qzac9 Qz8e5.
Import Qzace Qz8c9 Qzdc3.
Import Qzdc4.
Import Qzdc5 Qzc0 Qzc3.
Import asm.
Import Qzdc7 Qzef Qz149.
Import Qz4d Qzdc8 Qz8c4 Qz8cc.
Import Qz906.
Import Qzb6.
Import Qzaa3 Qz1c Qzfd Qz9d Qz16a.
Import Qze0a Qz158 Qz18e Qz4f5.
Import Qz515 Qz5b2 Qz5b0 Qzd3.
Import Qze0c.
Import Qze1f.
Import Qze21.
Import ffi.
Import Qz2eb Qz2e3 Qz2c8 Qz2ea Qz2c7.
Import Qz2ec Qzec Qzeb Qz1b0 Qz1a9 Qz1bd Qz2c Qzc Qz40.
Import Qz3bd Qz2e2.
Import Qzf2 Qz2c9.
Import Qz68 Qz3b9 Qz3be Qz3bf.
Import Qz3c0.
Import Qz1b4 Qz2ed Qz3c1 Qz3c2 Qz2ca.
Import Qz2b5 Qz1af Qz3c4 Qz3c7 Qz3c3.
Import Qz3c8 Qz3c9 Qz3ca.
Import Qz3d1 Qz3cd Qz2b6 Qz2c2.
Import Qz3d3 Qz3dd Qz3db Qz2ee.
Import Qz3df Qz3e1.
Import Qz327 Qz3e2 Qz326 Qz1c7.
Import Qz3e4 Qz17b Qz479 Qz473.
Import Qz60b Qz60d Qz60a Qz469.
Import Qz60e Qz329 Qz49f.
Import Qz610 Qz611.
Import Qz47a Qz74 Qz614 Qz616 Qz617 Qz60c Qz615 Qz56 Qz612 Qz477 Qz50 Qz51.
Import Qz61a Qz61b Qz61c Qz42.
Import Qz61d.
Import Qz86f Qz620.
Import Qz170.
Import Qz870.
Import Qzaa4 Qzaa5.
Import Qzaa6 Qzaa7 Qzaa9 Qz625.
Import Qzaaa.
Import Qzaac.
Import Qzaae Qzaaf.
Import Qzcf7 Qzcf8 Qzcf9 Qzab0.
Import Qzab4 Qzab3.
Import Qzcfa.
Import Qzd05 Qzd0e Qze07.
Import Qze08.

Import Qz64.
Import Qze26 Qzde9 Qze16.
Import Qze28 Qzd06 Qz4cb Qz491 Qz2bc.
Import Qze41 Qze31.
Import Qze30.
Import Qze2b Qze18 Qzdfe Qze06 Qze05.
Import Qzebc Qzeed Qzef0 Qz11ab Qzed2 Qzc09 Qz189.
Import Qz5be Qz7c1 Qzc54 Qz3ab Qzd62 Qz19a9.
Import Qz1857 Qz19a7.

(* The delegated aa row through the delegation guard of prepare_dispatch. *)
Import Qz19aa.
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
mapped start ->base_addr start=n2w sourceBase ->unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
reached Qz1e.entry_call start dispatch_body en ->FLOOKUP(globals en)(strlit "ev")=Some(ValWord child) ->handler_frame_cells child ->frame_record child ->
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
reached Qz1e.entry_call start (function_body guestFn_process_unchecked_system_transaction)sys ->
reached (function_body guestFn_process_unchecked_system_transaction)sys dispatch_body dispatch ->reached dispatch_body dispatch after_warming warmed ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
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
reached Qz1e.entry_call start(function_body guestFn_process_unchecked_system_transaction)sys ->
reached(function_body guestFn_process_unchecked_system_transaction)sys dispatch_body en ->
reached dispatch_body en delegation_guard_tail gate ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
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
(* D1-D3: the delegated aa row (msg+152) stays linked-or-empty across prepare_dispatch, including the delegated warm_address call. *)
Theorem dispatch_access_linked input ctxt s0 k sys en ended rv lower child bs pl rows n bo arr tx log builder msg fence first (h:word 64) r:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start(function_body guestFn_process_unchecked_system_transaction)sys ->
reached(function_body guestFn_process_unchecked_system_transaction)sys dispatch_body en ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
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
End Qz19ab.

Module Qz19ac.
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
Import Parameters.
Import Qz6ad Qz876 Qz877 Qz1e Qz32b Qz330 Qz88f Qz8f Qz173 Qz7 Qz55 Qz8c Qz18.
Import Qze3 Qz4ff Qz32a Qz890 Qz8b9 Qz8d0 Qz4a6 Qz4a5 Qz4f9 Qz3b8 Qzf7 Qz159 Qz4f Qz31e Qz2db.
Import SourceSemantics.
Import Qz2ac Qz23 Qz453 Qz8d4 Qz6aa Qz6a4 Qz6a6 Qz6a5 Qz184 Qz64a Qz44a Qz874.
Import Qz8cb Qz8dd Qz676.
Import Qz8de.
Import lemmas.
Import Qz450 Qzd4 Qz67 Qz8ec Qz44f Qz8eb.
Import Qz8f3 Qz8ea Qz8e6 Qz7c5 Qz8f4 Qz362 Qz883 Qze6.
Import Qz8f5 Qz8fd Qz8fe Qz8ff Qz908 Qz8f6.
Import Qzae4 Qzae5.
Import Qzb01 Qzae6.
Import Qzb02 Qzb03 Qzb1d Qzb5f Qzb9c Qzb1e Qzb5c Qzb5b Qz82c.
Import Qzb9d Qzba0.
Import Qz31b Qzc4a Qzc53 Qzc54.
Import Qz63 Qzc55 Qzc7f Qzc80 Qzc75 Qz1c6 Qzc49.
Import Qzc81 Qzc87 Qzc85 Qzc88 Qz624.
Import Qzcab Qzcac Qzc77 Qzc63 Qzc60 Qzfc Qz2e9 Qz4fa.
Import Qzcad Qz1c2.
Import Qzcb0 Qzcaf Qz1c3 Qzcb3 Qzcb8.
Import Qzcb9 Qzd1f Qzd20 Qzd21 Qzd22 Qzd23.
Import Qzd45 Qzd43 Qzd41 Qzd46.
Import Qzd57 Qzd58 Qzcc1 Qzcc3 Qzcc2 Qz54.
Import Qzc0b.
Import Qzd59 Qzc0c Qzc08 Qzcca Qzcb7 Qzd5a Qzd4f Qzd52.
Import Qzc09 Qz8c5 Qzd5b Qz5ad Qzc06.
Import Qz663 Qzc07 Qz662 Qz670.
Import alignment.
Import Qzd5e Qzd5d Qzd5f Qz8c3.
Import Qzd60 Qzd64 Qzd6f Qz6a8.
Import Qzd71.
Import Qz906 Qzef Qzddf Qz8c4 Qz8cc Qz8db Qz8be Qzce6 Qz679.
Import Qzde0 Qza9f Qzcda Qz8d7.
Import Qzde1 Qzde5 Qzddb Qzde6.
Import Qzde7 Qzde8 Qzde9 Qzdeb Qzdec Qzdf1 Qz3b7.
Import Qzdbd Qzdbf Qzdf8 Qzdfb Qzdfc Qzd75 Qz3b1.
Import Qze12 Qze16 Qz3b4 Qz8af Qz8b2 Qzdbe.
Import Qze17 Qze18 Qzdc6 Qze01 Qz36d Qzdc8 Qz621 Qz3d2.
Import Qze04.
Import Qze42 Qze11 Qze44 Qz4e8 Qzd0e Qzdf7.
Import Qze47 Qze48 Qz36e Qze50 Qz2b5 Qz8b1.
Import extra.
Import option.
Import Qzc Qz10 Qz11 Qz1d2 Qze7.
Import Qzde Qz378 Qz17a Qz17b.
Import Qz13a1 Qzd66 Qzd62 Qz13b0 Qz1397 Qz1393 Qz118b Qz8b7 Qz4a2 Qzbfc Qz118e.
Import Qz13ac.
Import Qz16b3 Qz1993 Qz19a0.
Import Qz19a1 Qzd61 Qz158.
Import Qz19a2.
Import Qz1010 Qz51 Qz328 Qz321 Qz8b0 Qz150f Qz50.
Import asm.
Import list.
Import alist.
Import Qzc0d Qz1218 Qz150a Qz3dd Qze63 Qz2ee Qz8b4 Qz3c9 Qz3db Qz3c8 Qz2c2 Qzd78 Qzf69 Qz1d3.
Import Qz19a5 Qze17 Qze44 Qze96 Qz4e8.
Import Qzebc Qzeed Qzef0 Qz11ab Qz16fc Qz172d Qz19a6.
Import Qz1857 Qz19a7 Qz19ab.

(* The aa row (msg+152) from the opened child through preparation to the launch and the driver head. *)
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
Import Qzddc.
Theorem prep_prefix_access_tables selected (Off:selected=152 \/selected=160) input ctxt s0 k sys s t1 lower child msg te bs pl rows n bo arr tx log builder fence first (h:word 64) r:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start(function_body guestFn_process_unchecked_system_transaction)sys ->
reached(function_body guestFn_process_unchecked_system_transaction)sys process_child_tail s ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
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
assert(U':unpaired_releases_from Qz1e.entry_call start(lower+1))by(intros p a f args b ls sh Pair R Here Enter Cut Aren;exact(U p a f args b ls sh Pair R Here Enter ltac:(lia) Aren)).
assert(P':saved_pair_words Qz1e.entry_call start(lower+1))by(intros tag a sp fp R Cut;exact(P tag a sp fp R ltac:(lia))).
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












(* From the opened system child (aa empty at msg+152) to the launch: the aa slot is linked at the launch. *)
End Qz19ac.

Module Qz19ad.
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
Import Qz776 Qz8ae.
Theorem returning_system_process_gas input ctxt s0 k sys fin lower bs pl rows n bo arr ret:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start(function_body guestFn_process_unchecked_system_transaction)sys ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->lower<=clock fin ->
evaluate(function_body guestFn_process_unchecked_system_transaction,sys)=(Some(panSem.Return ret),fin) ->
sourceBase<=w2n bs ->FLOOKUP(globals sys)(strlit "bs")=Some(ValWord bs) ->prepared_block_tables sys bs pl rows n bo arr ->
w2n sponge_frontier<=w2n bs ->
w2n bs+80<=w2n(block_key_address bs) ->
exists en mid frame msg te before returned out tx log builder target,gas_cell en msg 40=Word(n2w 30000000) /\has_word sys(strlit "target")target /\memory en target=memory sys target /\gas_cell en msg 104=Word target /\sourceBase<=w2n target /\w2n target+24<=w2n bs /\
reached (function_body guestFn_process_unchecked_system_transaction)sys process_body en /\
evaluate(process_body,en)=(Some(panSem.Return(ValWord frame)),mid) /\has_word en(strlit "msg")msg /\empty_message en msg te /\
(storage_key_order bs tx /\w2n sponge_frontier<=w2n bs) /\active_block_transaction_tables en bs pl rows n bo arr tx log builder /\(exists fence first,active_message_tables en bs pl rows n bo arr tx log builder msg fence first) /\system_recipient_inputs en msg bs /\
reached (function_body guestFn_process_unchecked_system_transaction)sys system_incorporate_then_mark before /\
has_word before(strlit "out")out /\state_frame before=state_frame returned /\
exists entry,reached (function_body guestFn_process_unchecked_system_transaction)sys message_wrapper entry /\
reached message_wrapper entry process_body en /\evaluate(message_wrapper,entry)=(Some(panSem.Return(ValWord out)),returned).
Proof.
intros D start At U P Cut Run Base Bs Init Floor Lo.
destruct(returning_system_wrapper_operand input ctxt s0 k sys fin lower bs pl rows n bo arr ret D At U P Cut Run Base Bs Init Floor Lo)
as(wrapper & last & msg & tx & log & builder & target & Target & OperandEq & To & Site & Wrap & Exit & Time & Msg & Order & G & fence & first & Warm).
pose proof(path_clock_bound _ _ _ _ Site)as Upper;pose proof(evaluate_clock _ _ _ _ Wrap)as End.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(reached_trans _ _ _ _ _ _ At Site)as Root;pose proof(path_mapped _ _ _ _ M Root)as Mw.
assert(Paid:gas_cell wrapper msg 40=Word(n2w 30000000)).
{ refine(proj2(local_system_message_funded start wrapper msg (proj1 M) Root Msg _)).
intros x Rx Earlier;split;[exact(path_mapped _ _ _ _ M Rx)|].
exact(paired_earlier_constructors start lower M (declaration_base _ _ _ D) U P _ x (or_introl eq_refl) Rx ltac:(lia)). }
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
assert(WarmE:active_message_tables en bs pl rows n bo arr tx log builder msg fence first)by(exact(frame_message_tables entry en bs pl rows n bo arr tx log builder msg fence first h stop Warm Prefix)).
assert(ArgsEn:system_recipient_inputs en msg bs)by(exact(system_recipient_inputs_frame entry en msg bs h stop Inputs Prefix (message_before_frame entry en bs pl rows n bo arr tx log builder msg fence first h stop Warm Prefix))).
rewrite system_tail_shape in Post,Tail.
destruct(returning_sequence panLang.Skip _ _ _ _ eq_refl Tail)as(before & Skip & Rest).
pose proof(reached_child _ _ _ _ _ _ Post(seq_right_run _ _ _ _ Skip))as I.
rewrite evaluate_eqn in Skip;injection Skip as <-.
assert(Room:w2n msg+176<=w2n h)by(exact(message_before_frame entry en bs pl rows n bo arr tx log builder msg fence first h stop Warm Prefix)).
destruct Prefix as[H0 H1 Al1 Span1 B1 T1 Dom1 Byte1 Keep].
pose proof G0 as(heap & o & f & Heap & _ & _ & BFit & TFit & _);unfold heap_ptr_at in H0,Heap;rewrite H0 in Heap;injection Heap as <-.
assert(We:memory en target=memory sys target)by(rewrite(Keep target ltac:(lia));exact OperandEq).
assert(Ce:gas_cell en msg 104=Word target).
{ unfold gas_cell;rewrite Keep;[exact Cell104|rewrite frame_slot_offset;pose proof(w2n_lt h);lia]. }
exists en,mid,frame,msg,te,(set_var(strlit "out")(ValWord out)(set_locals(locals wrapper)returned)),returned,out,tx,log,builder,target;split;[unfold gas_cell;rewrite Keep;[exact Paid|rewrite frame_slot_offset;pose proof(w2n_lt h);lia]|];split;[exact Target|split;[exact We|split;[exact Ce|split;[exact Lower|split;[exact UpperT|]]]]];split;[exact(reached_trans _ _ _ _ _ _ In E)|split;[exact Body|split;[exact Name|split;[exact InitMsg|split;[exact Order|split;[exact Good|split;[exists fence,first;exact WarmE|split;[exact ArgsEn|split;[exact I|split;[apply bind_same|split;[reflexivity|exists entry;auto]]]]]]]]]]].
Qed.
End Qz19ad.

Module Qz19ae.
Import Qz899.
Import Qz1da.
Import Qz5d5.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz81 Qze1 Qz1.
Import Parameters.
Import Qz1e Qz32b Qz55.
Import SourceSemantics.
Import lemmas.
Import Qzd4.
Import alignment.
Import Qzef.
Import Qz3b7.
Import Qzdbd.
Import Qz3b4 Qz8af.
Import Qze11.
Import Qz321.
Import extra.
Import option.
Import Qz328.
Import asm.
Import list.
Import alist.
Import Qz19a6.
Import Qz2ea.
Import Qz3b6.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz1 Qzd4.
Import Qz55.
Import Qz1da Qz81.
Import Qz3b4 Qzef.
Import alist.
Import Qze1 Qz321 Qz1e.
Import Qz328.
Import Qz2ea.
Import Qz32b.
Import Qz3b6.
Import alignment.
Import extra.
Import Parameters SourceSemantics.
Import Qz5d5 Qz899.
Import Qz6f5.
Import Qze11.
Import Qz896 Qz32b Qz3b6 Qz3b7 Qz8af Qzdbd Qzf54 Qz2ea.


(* Exact invocation recovery above a launch: root_open state, frame_open run, process_message entry and call site. *)
Lemma frame_open_entry {F}(o:state 64 F) body ls rt:code o=guest_table ->
Qz81.entry_call o(strlit "frame_open")[Var Local(strlit "msg");Const(n2w 0)]body ls rt ->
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


(* The opened-child premises of launch_seed_aa at the exact p of any launch, from the root_open state's msg facts. *)
End Qz19ae.

Module Qz19af.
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
Theorem matched_address_lookup_prefix input ctxt s0 k wrapper lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start system_route wrapper ->unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->lower<=clock wrapper ->
exists sys st fin rv lookup codefin cv ready (target owner tab ct ce cur:word 64),
reached Qz1e.entry_call start(function_body guestFn_process_unchecked_system_transaction)sys /\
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
destruct(ProofBatch0048.Qza9f.confined_first_rows start sys mid mark after target M B Root New E Key Mark)as(owner & hp & src & frontier & Map & Low & Before & Sh & Lim & G & Hp & Slot & Live & Rows).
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
assert(Fresh:reached Qz1e.entry_call start Qz8c7.fresh_tx_call sys)by(eapply reached_child;[exact Root|apply seq_left_run]).
destruct(reached_fresh_tx_records start sys mid M B Fresh New)as(o & h & Tx & Hmid & Align & Size & Ordered).
pose proof(first_account_mark_globals start sys mid mark after target M B Root New E Key Mark)as Globals.
unfold heap_ptr_at in Hmid,Hp;rewrite Globals,Hmid in Hp;injection Hp as <-.
destruct(fresh_tx_site_heap start sys Qz8c7.fresh_tx_call M B eq_refl Fresh)as(base & Ptr & Floor & _).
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
reached Qz1e.entry_call start system_route wrapper ->unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->lower<=clock wrapper ->
exists sys st fin rv lookup codefin cv ready (target owner tab ct ce cur:word 64),
reached Qz1e.entry_call start(function_body guestFn_process_unchecked_system_transaction)sys /\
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
End Qz19af.

Module Qz19b0.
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
Import Qze3 Qz158 Qz676 Qza9d Qz8cc Qz3b7.
Import Qza9e.
Import Qza9f Qzaa0 Qz8d7.
Import Qz3ba Qz3b8 Qz8d8 Qz17c Qz8d6.
Import Qz776 Qz330 Qz5d5 Qz31b Qzcd8 Qz8de Qzcd9 Qzcda Qzcdb Qzcdc Qz3ab Qzcdd Qz8dd Qz895 Qz8e9 Qz44f.
Import Qzccc Qzcdf Qzaa1 Qz6ac.
Import Qzacb Qz8ce.
Import Qzccb.
Import Qzbfd.
Import Qz450 Qz23 Qze1 Qz8b8 Qzcbc.
Import SourceSemantics.
Local Opaque guestAst guest_table.
Import Qz4a Qzd4c Qzd14 Qzd13 Qzcc9 Qzbfe Qz8f3.
Import Qz8d5 Qzce5 Qzcee Qzad2.
Theorem separated_address_lookup_return input ctxt s0 k sys st t addr rv lower limit owner tab hp ct ce:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start (function_body guestFn_process_unchecked_system_transaction)sys ->
reached (function_body guestFn_process_unchecked_system_transaction)sys block_lookup_tail st ->
has_word st(strlit "addr")addr ->evaluate(block_lookup_tail,st)=(Some(panSem.Return rv),t) ->lower<=clock t ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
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
End Qz19b0.

Module Qz19b1.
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
Import Qze3 Qz158 Qz676 Qza9d Qz8cc Qz3b7.
Import Qza9e.
Import Qza9f Qzaa0 Qz8d7.
Import Qz3ba Qz3b8 Qz8d8 Qz17c Qz8d6.
Import Qz776 Qz330 Qz5d5 Qz31b Qzcd8 Qz8de Qzcd9 Qzcda Qzcdb Qzcdc Qz3ab Qzcdd Qz8dd Qz895 Qz8e9 Qz44f.
Import Qzccc Qzcdf Qzaa1 Qz6ac.
Import Qzacb Qz8ce.
Import Qzccb.
Import Qzbfd.
Import Qz450 Qz23 Qze1 Qz8b8 Qzcbc.
Import SourceSemantics.
Local Opaque guestAst guest_table.
Import Qz4a Qzd4c Qzd14 Qzd13 Qzcc9 Qzbfe Qz8f3.
Theorem first_lookup_return_tables input ctxt s0 k sys st t addr rv lower limit owner ct ce hp:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start (function_body guestFn_process_unchecked_system_transaction)sys ->
reached (function_body guestFn_process_unchecked_system_transaction)sys block_lookup_tail st ->
has_word st(strlit "addr")addr ->evaluate(block_lookup_tail,st)=(Some(panSem.Return rv),t) ->lower<=clock t ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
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
End Qz19b1.

Module Qz19b2.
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
Import Qz675 Qz693 Qz385 Qz8c7 Qz8cb Qze1 Qz63.
Import Qzbfd Qz8f3.
Import Qz9d Qz16a Qz44f.
Import Qzc01 Qzceb Qzc02.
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
End Qz19b2.

Module Qz19b3.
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
Import Qz31b Qzc4a Qzc53.
Import Qzc55 Qzc7f Qzc80 Qzc75 Qz1c6.
Import Qzc81 Qzc87 Qzc85 Qzc88 Qz624 Qz8f.
Import Qzcab Qzcac Qzc77 Qzc63 Qzc60 Qzfc Qz2e9 Qz4fa Qz4ff Qzc49 Qz63 Qz17c.
Import Qzcad Qz1c2 Qz8f5.
Import Qzcc4 Qzcc1 Qzcb8 Qzcaf.
Import Qz3b7 Qz8d7 Qzbfd Qzcbc.
Import Qz8f2 Qzcca Qzaa1 Qz8dd Qzccb.
Import Qz8cc Qz895.
Import Qzc54 Qzccf Qzccc.
Import Qz54 Qz19af Qzce5 Qzcec Qz19b0 Qz19b1 Qz19b2 Qzcdf.
Theorem initialized_system_three_rows input ctxt s0 k wrapper lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start system_route wrapper ->lower<=clock wrapper ->unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
exists sys ready,reached Qz1e.entry_call start(function_body guestFn_process_unchecked_system_transaction)sys /\
reached (function_body guestFn_process_unchecked_system_transaction)sys system_ext_tail ready /\follows_route path_after_ext system_ext_tail ready system_route wrapper /\
((exists bs bt buf owner addr ct ce limit next,heap_ptr_at ready next /\w2n next<=w2n heap_limit /\w2n limit<=w2n next /\(w2n buf+64<=w2n owner /\FLOOKUP(globals wrapper)(strlit "sk_buf")=Some(ValWord buf)) /\
block_read_layout ready buf bs bt /\separated_address_row ready owner addr limit ct ce /\(code_row_at ready owner ct ce \/observed_code_row ready owner ct ce)) \/exists first,reached Qz1e.entry_call start(function_body guestFn_process_unchecked_system_transaction)first /\after_beacon_return first sys).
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
End Qz19b3.

Module Qz19b4.
Import Qzdfe.
Import Qz899.
Import Qz1da.
Import Qz5d5.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz81 Qze1 Qz382 Qz1.
Import Parameters.
Import Qz1e Qz18 Qz55.
Import Qz3b8 Qzf7 Qz159 Qz4f.
Import SourceSemantics.
Import Qz2ac Qz23 Qz184.
Import lemmas.
Import Qz450 Qzd4.
Import Qz63.
Import alignment.
Import Qz3b7.
Import Qzdbd Qzdbf Qzd75.
Import Qz3b4 Qz8af.
Import Qze11.
Import Qz321.
Import extra.
Import option.
Import Qz4a2.
Import Qzd61 Qz158.
Import asm.
Import list.
Import alist.
Import Qz1857.
Import Qz2ea.
Import Qz3ba.
Import Qz4a1.
Import Qz6f5.
Import Qzf54.
Import Qz19ae.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz81 Qze1 Qz321 Qz1da Qz1e Qz55.
Import asm.
Import Qz1.
Import Qz2ea.
Import Qzf7.
Import Qz3b7 Qz3b8.
Import Qzd4 Qz3ba Qz63 Qz4f Qz18 Qz382.
Import Parameters.
Import lemmas.
Import Qz4a1 Qz4a2.
Import Qzd76.
Import extra.
Import option.
Import Qz5d5 Qz2ac.
Import Qz159 Qz450 Qz23.
Import SourceSemantics.
Import Qz184.
Import alignment.
Import Qzdbd.
Import Qzd76 Qzdc3 Qz4a1 Qz382 Qzd75 Qzdbf Qzdfe Qzd61 Qz4a2 Qz158 Qz184.
Import Qzf0c Qz6f5 Qze11 Qz89a.
Import Qz1857 Qz19ae.
Local Opaque guest_table guestAst.

(* System-child facts and their transport along memory frames below a heap bound. *)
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
(* For every launch, classify its exact caller; for a system_route caller, derive the system child facts at the same p. *)
End Qz19b4.

Module Qz19b5.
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
Import Qz906 Qzef Qzddf Qz8c4 Qz8cc Qz8db Qz8be Qzce6 Qz679.
Import Qza9f Qzcda Qz8d7 Qz8cb.
Import Qzde1 Qzde5 Qzddb Qzde6.
Import Qzde7 Qzde0 Qzde8 Qzde9 Qzdeb Qzdec Qzdf1 Qzcca Qz3b7 Qz4a6.
Import Qzdf7.
Import Qz4a Qzd4f Qzd57.
Import Qze97 Qzf19 Qz6fe Qz5ff Qz628 Qzcfc Qz3de.
Definition prepared_system_entry {F}(s:state 64 F)bo:=exists bs pl rows n arr,
sourceBase<=w2n bs /\FLOOKUP(globals s)(strlit "bs")=Some(ValWord bs) /\prepared_block_tables s bs pl rows n bo arr /\
w2n sponge_frontier<=w2n bs /\w2n bs+80<=w2n(block_key_address bs) /\w2n(block_key_address bs)+64<=w2n bo.
End Qz19b5.

Module Qz19b6.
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
Import Qzd5d.
Import Qz19b5 Qzdff.
Theorem initialized_first_system_tables input ctxt s0 k sys lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start(function_body guestFn_process_unchecked_system_transaction)sys ->
lower<=clock sys ->unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
exists b first bo,reached Qz1e.entry_call start beacon_call_site b /\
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
End Qz19b6.

Module Qz19b7.
Import Qz8f2.
Import Qz8b8.
Import Qz5d5.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz81 Qz17c Qz1.
Import Parameters.
Import Qz1e Qz18.
Import Qze3 Qz4f9 Qz3b8 Qz159.
Import SourceSemantics.
Import Qz2ac Qz23 Qz6a5.
Import lemmas.
Import Qz450 Qz44f Qz8eb.
Import Qz54.
Import Qzcca.
Import Qz8c5.
Import alignment.
Import Qzd5d.
Import Qzd64.
Import Qzef Qzddf Qz8c4 Qz8cc Qz8db Qz8be Qzce6 Qz679.
Import Qza9f Qzcda Qz8d7.
Import Qzddb Qzde6.
Import Qzdf1 Qz3b7.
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
Import Qz5 Qz3 Qz81.
Import words.
Import panProps.
Import Qz1e.
Import asm.
Import Qzef Qz1.
Import Qz3b7 Qz3b8.
Import Qz18.
Import Qz4f9.
Import Qzce0 Qz8f2.
Import Qz8b8.
Import Qz5d5.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz81 Qz17c Qz1.
Import Parameters.
Import Qz1e Qz18.
Import Qze3 Qz4f9 Qz3b8 Qz159.
Import SourceSemantics.
Import Qz2ac Qz23 Qz6a5.
Import lemmas.
Import Qz450 Qz44f Qz8eb.
Import Qz54.
Import Qzcca.
Import Qz8c5.
Import alignment.
Import Qzd5d.
Import Qzd64.
Import Qzef Qzddf Qz8c4 Qz8cc Qz8db Qz8be Qzce6 Qz679.
Import Qzcbf.
Import Qza9f Qzcda Qz8d7.
Import Qzddb Qzde6.
Import extra.
Import asm.
Import Qz3b7.
Import Qz8cc Qz8c7.
Import Qz8f2.
Import Qz8b8.
Import Qz5d5.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz81 Qz17c Qz1.
Import Parameters.
Import Qz1e Qz18.
Import Qze3 Qz4f9 Qz3b8 Qz159.
Import SourceSemantics.
Import Qz2ac Qz23 Qz6a5.
Import lemmas.
Import Qz450 Qz44f Qz8eb.
Import Qz54.
Import Qzcca.
Import Qz8c5.
Import alignment.
Import Qzd5d.
Import Qzd64.
Import Qzef Qzddf Qz8c4 Qz8cc Qz8db Qz8be Qzce6 Qz679.
Import Qza9f Qzcda Qz8d7.
Import Qzddb Qzde6.
Import Qzdf1 Qz3b7.
Import Qzce0.
Import extra.
Import asm.
Import Qzd64 Qzddb Qzcca Qzcbf Qza9f.
Import Qz8b8.
Import Qz5d5.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz81 Qz17c Qz1.
Import Parameters.
Import Qz1e Qz18.
Import Qze3 Qz4f9 Qz3b8 Qz159.
Import SourceSemantics.
Import Qz2ac Qz23 Qz6a5.
Import lemmas.
Import Qz450 Qz44f Qz8eb.
Import Qz54.
Import Qz8f2.
Import Qzcca.
Import Qz8c5.
Import alignment.
Import Qzd5d.
Import Qzd64.
Import Qz8d7.
Import Qzddb.
Import Qzde3 Qzde4 Qzcdb.
Import extra.
Import asm.
Import Qz679.
Import Qz8c4.
Import alist.
Import Qzde3 Qzcdb.
Import Qz176d.
Local Opaque guest_table guestAst.
Strategy opaque [body_differs sys_allowed].

(* Edge inversions along a distinct route. *)
Lemma seq_second_run {F} a c(s u:state 64 F):Nat.eqb(psize a)(psize c)=false ->child_run(Seq a c)s c u ->evaluate(a,s)=(None,u).
Proof. intros D R;inversion R;subst;[rewrite Nat.eqb_refl in D;discriminate D|assumption]. Qed.
Lemma bind_tail_run {F} k sh f args q(s u:state 64 F):code s=guest_table ->body_differs f q=true ->
child_run(DecCall k sh f args q)s q u ->exists body ls rt val z,Qz81.entry_call s f args body ls rt /\
evaluate(body,set_locals ls(dec_clock s))=(Some(Return val),z) /\shape_of val=sh /\u=set_var k val(set_locals(locals s)z).
Proof.
intros C D R;inversion R;subst.
- exfalso;match goal with E:Qz81.entry_call _ _ _ _ _ _ |- _=>rewrite(entry_body_differs _ _ _ _ _ _ C E)in D;discriminate D end.
- do 5 eexists;split;[eassumption|split;[eassumption|split;[first[reflexivity|eassumption]|reflexivity]]].
Qed.
Example sys_route_split:sys_route_edges=seq_second::binding_tail::path_after_ext.
Proof. vm_compute;reflexivity. Qed.
(* Lemma A: the exact system prefix below a reached system_route state of the same invocation. *)
Theorem system_prefix_of_route {F}(sys sc:state 64 F):code sys=guest_table ->
reached(function_body guestFn_process_unchecked_system_transaction)sys system_route sc ->
exists mid ls rt ev ef,evaluate(Qz8c7.fresh_tx_call,sys)=(None,mid) /\
Qz81.entry_call mid(strlit "ext_code_of")[Var Local(strlit "target")](function_body guestFn_ext_code_of)ls rt /\
evaluate(function_body guestFn_ext_code_of,set_locals ls(dec_clock mid))=(Some(Return ev),ef) /\
reached(function_body guestFn_process_unchecked_system_transaction)sys system_after_new mid /\
reached(function_body guestFn_process_unchecked_system_transaction)sys system_ext_tail(set_var(strlit "code")ev(set_locals(locals mid)ef)) /\
follows_route path_after_ext system_ext_tail(set_var(strlit "code")ev(set_locals(locals mid)ef))system_route sc.
Proof.
intros C R;destruct sys_route_checked as(Chk & Dst & Mk).
pose proof(rel_sound _ _ _ _ _ Chk C R Mk)as Route;rewrite sys_route_split in Route,Dst.
change(function_body guestFn_process_unchecked_system_transaction)with(Seq Qz8c7.fresh_tx_call system_after_new)in Route,Dst,R|-*.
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
Qz81.entry_call x(strlit "ext_code_of")[Var Local(strlit "target")](function_body guestFn_ext_code_of)ls rt ->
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
(* block_lookup_tail return with a local clock bound at its own result. *)


(* Lemma B: block/transaction tables at the exact system_ext_tail state, from the prefix evaluations only. *)
End Qz19b7.

Module Qz19b8.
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
Import Parameters.
Import Qz6ad Qz876 Qz877 Qz1e Qz32b Qz330 Qz88f Qz8f Qz173 Qz7 Qz55 Qz8c Qz18.
Import Qze3 Qz4ff Qz32a Qz890 Qz8b9 Qz8d0 Qz4a6 Qz4a5 Qz4f9 Qz3b8 Qzf7 Qz159 Qz4f Qz31e Qz2db.
Import SourceSemantics.
Import Qz2ac Qz23 Qz453 Qz8d4 Qz6aa Qz6a4 Qz6a6 Qz6a5 Qz184 Qz64a Qz44a Qz874.
Import Qz8cb Qz8dd Qz676.
Import Qz8de.
Import lemmas.
Import Qz450 Qzd4 Qz67 Qz8ec Qz44f Qz8eb.
Import Qz8f3 Qz8ea Qz8e6 Qz7c5 Qz8f4 Qz362 Qz883 Qze6.
Import Qz8f5 Qz8fd Qz8fe Qz8ff Qz908 Qz8f6.
Import Qzae4 Qzae5.
Import Qzb01 Qzae6.
Import Qzb02 Qzb03 Qzb1d Qzb5f Qzb9c Qzb1e Qzb5c Qzb5b Qz82c.
Import Qzb9d Qzba0.
Import Qz31b Qzc4a Qzc53 Qzc54.
Import Qz63 Qzc55 Qzc7f Qzc80 Qzc75 Qz1c6 Qzc49.
Import Qzc81 Qzc87 Qzc85 Qzc88 Qz624.
Import Qzcab Qzcac Qzc77 Qzc63 Qzc60 Qzfc Qz2e9 Qz4fa.
Import Qzcad Qz1c2.
Import Qzcb0 Qzcaf Qz1c3 Qzcb3 Qzcb8.
Import Qzcb9 Qzd1f Qzd20 Qzd21 Qzd22 Qzd23.
Import Qzd45 Qzd43 Qzd41 Qzd46.
Import Qzd57 Qzd58 Qzcc1 Qzcc3 Qzcc2 Qz54.
Import Qzc0b.
Import Qzd59 Qzc0c Qzc08 Qzcca Qzcb7 Qzd5a Qzd4f Qzd52.
Import Qzc09 Qz8c5 Qzd5b Qz5ad Qzc06.
Import Qz663 Qzc07 Qz662 Qz670.
Import alignment.
Import Qzd5e Qzd5d Qzd5f Qz8c3.
Import Qzd60 Qzd64 Qzd6f Qz6a8.
Import Qzd71.
Import Qz906 Qzef Qzddf Qz8c4 Qz8cc Qz8db Qz8be Qzce6 Qz679.
Import Qzde0 Qza9f Qzcda Qz8d7.
Import Qzde1 Qzde5 Qzddb Qzde6.
Import Qzde7 Qzde8 Qzde9 Qzdeb Qzdec Qzdf1 Qz3b7.
Import Qzdbd Qzdbf Qzdf8 Qzdfb Qzdfc Qzd75 Qz3b1.
Import Qze12 Qze16 Qz3b4 Qz8af Qz8b2 Qzdbe.
Import Qze17 Qze18 Qzdc6 Qze01 Qz36d Qzdc8 Qz621 Qz3d2.
Import Qze04.
Import Qze42 Qze11 Qze44 Qz4e8 Qzd0e Qzdf7.
Import Qze47 Qze48 Qz36e Qze50 Qz2b5 Qz8b1.
Import Qze59.
Import Qz1988 Qz198b Qz12c1 Qz127b.
Import Qz13c1 Qz1987 Qz18a3 Qze6f Qzd0b Qz60f.
Import Qz198a.
Import Qz13cd.
Import Qze5a.
Import Qz198c.
Import Qz18a2 Qze93.
Import Qz198d Qz12d2.
Import Qz198e.
Import Qzde Qz301.
Import Qzdff.

Import Qzdc9 Qze06.

Import Qze5c Qze5d Qze5b Qz321 Qzd7f Qzabc Qzd78 Qze64.
Import Qzf0b.
Import Qzf43 Qz198f Qzf02 Qz2c2 Qz3de.
Import Qz1990 Qz12d5.
Import Qz1991 Qzfb0.
Import Qz172d.
Import extra.
Import option.
Import Qzc Qz10 Qz11 Qz1d2 Qze7.
Import Qz378 Qz17a Qz17b.
Import Qz13a1 Qzd66 Qzd62 Qz13b0 Qz1397 Qz1393 Qz118b Qz8b7 Qz4a2 Qzbfc Qz118e.
Import Qz13ac.
Import Qz16b3 Qz1993 Qz19a0.
Import Qz19a1 Qzd61 Qz158.
Import Qz19a2.
Import Qz1010 Qz51 Qz328 Qz8b0 Qz150f Qz50.
Import asm.
Import list.
Import alist.
Import Qzc0d Qz1218 Qz150a Qz3dd Qze63 Qz2ee Qz8b4 Qz3c9 Qz3db Qz3c8 Qzf69 Qz1d3.
Import Qz19a5 Qze96.
Import Qzebc Qzeed Qzef0 Qz11ab Qz16fc Qz19a6.
Import Qz1857 Qz19a7 Qz19ab.

Import Qz19ac.
Import Qz1764.
Import Qz776 Qz8ae.
Import Qz19ad.
Import Qz1426.
Import Qz31f Qz326.
Import Qz327.
Import Qz329 Qz2ea.
Import Qz3b6.
Import Qz42 Qz3b9 Qz68 Qz3ba Qz9f Qz3bc Qz4a0 Qz9d Qz2e8.
Import Qz4a1 Qza1 Qzf5 Qzd0.
Import Qz74 Qz376 Qz385 Qz384.
Import Qz4a8.
Import Qz4b7.
Import Qzacc.
Import Qzacd Qz677 Qz631.
Import Qzace.

Import Qz1732 Qz8ad Qz6f8.
Import Qz1733.

Import Qz40 Qz64 Qz4d Qz73 Qz1c5 Qz9e.
Import Qz380.
Import Qz381 Qz2e0.
Import Qzdf Qz3af.
Import Qz3b0 Qz56.
Import Qz320 Qzc3.
Import Qz3b2 Qzf0.
Import Qz894.
Import Qz771 Qz89b Qz897 Qz3da Qz49e Qz896 Qz3dc.
Import Qz2c4.
Import Qz6f5 Qzdbc Qzd7b.
Import Qze13.
Import Qz14a.
Import Qz1c7 Qz2c9.
Import Qzf54 Qze14.

Import Qzf6.
Import Qz19ae.
Import Qzd76.
Import Qz5c Qz2b.
Import Qz194 Qz80 Qzc7.
Import Qz4a7.
Import Qz8da Qz8bc.
Import Qz8cf Qz8e0 Qz770.
Import Qzdfd Qz8dc Qzdc4 Qzdc5.
Import Qzac9 Qz8e5.
Import Qzdc3.
Import Qzf0c Qz89a.

Import Qzcc4.
Import Qzbfd Qzcbc.
Import Qzaa1 Qzccb.
Import Qz895.
Import Qzccf Qzccc.
Import Qz19af Qzce5 Qzcec Qz19b0 Qz19b1 Qz19b2 Qzcdf.
Import Qzc84 Qz625.
Import Qzcc7 Qzcc6 Qz5bd Qzc74.
Import Qzcc9 Qz8e9 Qz8e8 Qzab6.
Import Qzce7.
Import Qz19b3.
Import Qz19b4.
Import Qze15.
Import Qz4fd Qz1c Qz9a.
Import Qz891 Qz893 Qz892.
Import Qz62d Qz602 Qz630.
Import Qz5f9.
Import ffi.
Import Qz323.
Import Qzd77 Qzdf9.
Import Qzdfa.
Import Qz8c6 Qz8c7 Qz8c9 Qz8ca.
Import Qz66f.
Import Qza9d.
Import Qza9e.
Import Qzaa0.
Import Qz8d8 Qz8d6.
Import Qzab8 Qz8ce.
Import Qzaca Qzacb Qz785.
Import Qz4f8 Qz7ce Qz170 Qzab7.
Import Qz61c Qz5ba.
Import Qzad1.
Import Qzccd Qzcbb.
Import Qzdea.
Import Qz97b.
Import Qz87 Qz4e Qz2ef Qz334 Qz76.

Import Qz335 Qz88 Qz11c Qz7b.
Import Qz336 Qz337 Qz369 Qz7e Qz2d7 Qz2b0 Qz7c Qz2b1 Qz207 Qz7f.
Import Qz365 Qz175.
Import Qz393.
Import Qz35d Qz364 Qz65 Qz2.
Import Qz394.
Import Qz395 Qz396.
Import Qz82 Qz26 Qz398 Qz38b Qz30a.
Import Qz399 Qz79.
Import Qz39a Qz39c Qz39b Qz39d Qz39e.
Import Qz39f.
Import Qz3a0 Qz3a1 Qz3a2.
Import Qz3a3.
Import Qz3a4 Qz3a5 Qz35c.
Import Qz3a6 Qz3a9 Qz93.
Import Qz3e9 Qz3e8 Qz3ea Qz3eb Qz30f Qz309.
Import Qz3ec Qz443 Qz446 Qz447.
Import Qz448 Qz449 Qz411 Qz440.
Import Qz44e Qz41a Qz44d Qz44b.
Import Qz2f0 Qz2f1.
Import Qz332 Qz2f2 Qz319.
Import Qz455 Qz454.
Import Qz31a Qz31c Qz31d.
Import Qz601 Qz607 Qz5be Qz606 Qz5bc.
Import Qz608.
Import Qz609 Qz623.

Import Qz4f6 Qz197 Qz389.
Import Qz4f7 Qz19b Qz75 Qz90.
Import Qz199 Qz19d Qz37f.
Import Qz4fb Qz4fc Qz415.
Import Qz4fe.

Import Qzce0.
Import Qzcbf.
Import Qzce1.
Import Qz154 Qz629.
Import Qz62f.

Import Qz632 Qz645 Qz646 Qz640 Qz5ae Qz189 Qz16b.
Import Qz647 Qz649 Qz648.
Import Qz50e.
Import Qz5af Qz54b.
Import Qz64b Qz64c.
Import Qz5b9.
Import Qz64d Qz515 Qz5b7.
Import Qz653 Qz652.
Import Qz654 Qz659.
Import Qz65a Qz672.
Import Qz673 Qz153.
Import Qz674 Qz14e Qz521 Qz151 Qz527 Qz560 Qz585 Qz549 Qz535 Qz581 Qz51e.
Import Qz675 Qz8bf Qz690.
Import Qz66e Qz671.
Import Qz8c0.

Import Qz693.


Import Qz8c2.
Import Qzd5c.
Import Qzd63.
Import Qzdda Qzcee Qzd14 Qzd13.
Import Qzcba Qzcbd.
Import Qzcbe.

Import Qz31b Qz19b7 Qz176d.
Local Opaque guest_table guestAst.
Strategy opaque [body_differs sys_allowed].

(* active_message_tables at the exact system launch child p from the prefix of the enclosing system transaction (no whole-run Return). *)
End Qz19b8.

Module Qz19b9.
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
Import Parameters.
Import Qz6ad Qz876 Qz877 Qz1e Qz32b Qz330 Qz88f Qz8f Qz173 Qz7 Qz55 Qz8c Qz18.
Import Qze3 Qz4ff Qz32a Qz890 Qz8b9 Qz8d0 Qz4a6 Qz4a5 Qz4f9 Qz3b8 Qzf7 Qz159 Qz4f Qz31e Qz2db.
Import SourceSemantics.
Import Qz2ac Qz23 Qz453 Qz8d4 Qz6aa Qz6a4 Qz6a6 Qz6a5 Qz184 Qz64a Qz44a Qz874.
Import Qz8cb Qz8dd Qz676.
Import Qz8de.
Import lemmas.
Import Qz450 Qzd4 Qz67 Qz8ec Qz44f Qz8eb.
Import Qz8f3 Qz8ea Qz8e6 Qz7c5 Qz8f4 Qz362 Qz883 Qze6.
Import Qz8f5 Qz8fd Qz8fe Qz8ff Qz908 Qz8f6.
Import Qzae4 Qzae5.
Import Qzb01 Qzae6.
Import Qzb02 Qzb03 Qzb1d Qzb5f Qzb9c Qzb1e Qzb5c Qzb5b Qz82c.
Import Qzb9d Qzba0.
Import Qz31b Qzc4a Qzc53 Qzc54.
Import Qz63 Qzc55 Qzc7f Qzc80 Qzc75 Qz1c6 Qzc49.
Import Qzc81 Qzc87 Qzc85 Qzc88 Qz624.
Import Qzcab Qzcac Qzc77 Qzc63 Qzc60 Qzfc Qz2e9 Qz4fa.
Import Qzcad Qz1c2.
Import Qzcb0 Qzcaf Qz1c3 Qzcb3 Qzcb8.
Import Qzcb9 Qzd1f Qzd20 Qzd21 Qzd22 Qzd23.
Import Qzd45 Qzd43 Qzd41 Qzd46.
Import Qzd57 Qzd58 Qzcc1 Qzcc3 Qzcc2 Qz54.
Import Qzc0b.
Import Qzd59 Qzc0c Qzc08 Qzcca Qzcb7 Qzd5a Qzd4f Qzd52.
Import Qzc09 Qz8c5 Qzd5b Qz5ad Qzc06.
Import Qz663 Qzc07 Qz662 Qz670.
Import alignment.
Import Qzd5e Qzd5d Qzd5f Qz8c3.
Import Qzd60 Qzd64 Qzd6f Qz6a8.
Import Qzd71.
Import Qz906 Qzef Qzddf Qz8c4 Qz8cc Qz8db Qz8be Qzce6 Qz679.
Import Qzde0 Qza9f Qzcda Qz8d7.
Import Qzde1 Qzde5 Qzddb Qzde6.
Import Qzde7 Qzde8 Qzde9 Qzdeb Qzdec Qzdf1 Qz3b7.
Import Qzdbd Qzdbf Qzdf8 Qzdfb Qzdfc Qzd75 Qz3b1.
Import Qze12 Qze16 Qz3b4 Qz8af Qz8b2 Qzdbe.
Import Qze17 Qze18 Qzdc6 Qze01 Qz36d Qzdc8 Qz621 Qz3d2.
Import Qze04.
Import Qze42 Qze11 Qze44 Qz4e8 Qzd0e Qzdf7.
Import Qze47 Qze48 Qz36e Qze50 Qz2b5 Qz8b1.
Import Qze59.
Import Qz1988 Qz198b Qz12c1 Qz127b.
Import Qz13c1 Qz1987 Qz18a3 Qze6f Qzd0b Qz60f.
Import Qz198a.
Import Qz13cd.
Import Qze5a.
Import Qz198c.
Import Qz18a2 Qze93.
Import Qz198d Qz12d2.
Import Qz198e.
Import Qzde Qz301.
Import Qzdff.

Import Qzdc9 Qze06.

Import Qze5c Qze5d Qze5b Qz321 Qzd7f Qzabc Qzd78 Qze64.
Import Qzf0b.
Import Qzf43 Qz198f Qzf02 Qz2c2 Qz3de.
Import Qz1990 Qz12d5.
Import Qz1991 Qzfb0.
Import Qz172d.
Import extra.
Import option.
Import Qzc Qz10 Qz11 Qz1d2 Qze7.
Import Qz378 Qz17a Qz17b.
Import Qz13a1 Qzd66 Qzd62 Qz13b0 Qz1397 Qz1393 Qz118b Qz8b7 Qz4a2 Qzbfc Qz118e.
Import Qz13ac.
Import Qz16b3 Qz1993 Qz19a0.
Import Qz19a1 Qzd61 Qz158.
Import Qz19a2.
Import Qz1010 Qz51 Qz328 Qz8b0 Qz150f Qz50.
Import asm.
Import list.
Import alist.
Import Qzc0d Qz1218 Qz150a Qz3dd Qze63 Qz2ee Qz8b4 Qz3c9 Qz3db Qz3c8 Qzf69 Qz1d3.
Import Qz19a5 Qze96.
Import Qzebc Qzeed Qzef0 Qz11ab Qz16fc Qz19a6.
Import Qz1857 Qz19a7 Qz19ab.

Import Qz19ac.
Import Qz1764.
Import Qz776 Qz8ae.
Import Qz19ad.
Import Qz1426.
Import Qz31f Qz326.
Import Qz327.
Import Qz329 Qz2ea.
Import Qz3b6.
Import Qz42 Qz3b9 Qz68 Qz3ba Qz9f Qz3bc Qz4a0 Qz9d Qz2e8.
Import Qz4a1 Qza1 Qzf5 Qzd0.
Import Qz74 Qz376 Qz385 Qz384.
Import Qz4a8.
Import Qz4b7.
Import Qzacc.
Import Qzacd Qz677 Qz631.
Import Qzace.

Import Qz1732 Qz8ad Qz6f8.
Import Qz1733.

Import Qz40 Qz64 Qz4d Qz73 Qz1c5 Qz9e.
Import Qz380.
Import Qz381 Qz2e0.
Import Qzdf Qz3af.
Import Qz3b0 Qz56.
Import Qz320 Qzc3.
Import Qz3b2 Qzf0.
Import Qz894.
Import Qz771 Qz89b Qz897 Qz3da Qz49e Qz896 Qz3dc.
Import Qz2c4.
Import Qz6f5 Qzdbc Qzd7b.
Import Qze13.
Import Qz14a.
Import Qz1c7 Qz2c9.
Import Qzf54 Qze14.

Import Qzf6.
Import Qz19ae.
Import Qzd76.
Import Qz5c Qz2b.
Import Qz194 Qz80 Qzc7.
Import Qz4a7.
Import Qz8da Qz8bc.
Import Qz8cf Qz8e0 Qz770.
Import Qzdfd Qz8dc Qzdc4 Qzdc5.
Import Qzac9 Qz8e5.
Import Qzdc3.
Import Qzf0c Qz89a.

Import Qzcc4.
Import Qzbfd Qzcbc.
Import Qzaa1 Qzccb.
Import Qz895.
Import Qzccf Qzccc.
Import Qz19af Qzce5 Qzcec Qz19b0 Qz19b1 Qz19b2 Qzcdf.
Import Qzc84 Qz625.
Import Qzcc7 Qzcc6 Qz5bd Qzc74.
Import Qzcc9 Qz8e9 Qz8e8 Qzab6.
Import Qzce7.
Import Qz19b3.
Import Qz19b4.
Import Qze15.
Import Qz4fd Qz1c Qz9a.
Import Qz891 Qz893 Qz892.
Import Qz62d Qz602 Qz630.
Import Qz5f9.
Import ffi.
Import Qz323.
Import Qzd77 Qzdf9.
Import Qzdfa.
Import Qz8c6 Qz8c7 Qz8c9 Qz8ca.
Import Qz66f.
Import Qza9d.
Import Qza9e.
Import Qzaa0.
Import Qz8d8 Qz8d6.
Import Qzab8 Qz8ce.
Import Qzaca Qzacb Qz785.
Import Qz4f8 Qz7ce Qz170 Qzab7.
Import Qz61c Qz5ba.
Import Qzad1.
Import Qzccd Qzcbb.
Import Qzdea.
Import Qz97b.
Import Qz87 Qz4e Qz2ef Qz334 Qz76.

Import Qz335 Qz88 Qz11c Qz7b.
Import Qz336 Qz337 Qz369 Qz7e Qz2d7 Qz2b0 Qz7c Qz2b1 Qz207 Qz7f.
Import Qz365 Qz175.
Import Qz393.
Import Qz35d Qz364 Qz65 Qz2.
Import Qz394.
Import Qz395 Qz396.
Import Qz82 Qz26 Qz398 Qz38b Qz30a.
Import Qz399 Qz79.
Import Qz39a Qz39c Qz39b Qz39d Qz39e.
Import Qz39f.
Import Qz3a0 Qz3a1 Qz3a2.
Import Qz3a3.
Import Qz3a4 Qz3a5 Qz35c.
Import Qz3a6 Qz3a9 Qz93.
Import Qz3e9 Qz3e8 Qz3ea Qz3eb Qz30f Qz309.
Import Qz3ec Qz443 Qz446 Qz447.
Import Qz448 Qz449 Qz411 Qz440.
Import Qz44e Qz41a Qz44d Qz44b.
Import Qz2f0 Qz2f1.
Import Qz332 Qz2f2 Qz319.
Import Qz455 Qz454.
Import Qz31a Qz31c Qz31d.
Import Qz601 Qz607 Qz5be Qz606 Qz5bc.
Import Qz608.
Import Qz609 Qz623.

Import Qz4f6 Qz197 Qz389.
Import Qz4f7 Qz19b Qz75 Qz90.
Import Qz199 Qz19d Qz37f.
Import Qz4fb Qz4fc Qz415.
Import Qz4fe.

Import Qzce0.
Import Qzcbf.
Import Qzce1.
Import Qz154 Qz629.
Import Qz62f.

Import Qz632 Qz645 Qz646 Qz640 Qz5ae Qz189 Qz16b.
Import Qz647 Qz649 Qz648.
Import Qz50e.
Import Qz5af Qz54b.
Import Qz64b Qz64c.
Import Qz5b9.
Import Qz64d Qz515 Qz5b7.
Import Qz653 Qz652.
Import Qz654 Qz659.
Import Qz65a Qz672.
Import Qz673 Qz153.
Import Qz674 Qz14e Qz521 Qz151 Qz527 Qz560 Qz585 Qz549 Qz535 Qz581 Qz51e.
Import Qz675 Qz8bf Qz690.
Import Qz66e Qz671.
Import Qz8c0.

Import Qz693.


Import Qz8c2.
Import Qzd5c.
Import Qzd63.
Import Qzdda Qzcee Qzd14 Qzd13.
Import Qzcba Qzcbd.
Import Qzcbe.
Import Qz176d.
Import Qz19b7.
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
Import Parameters.
Import Qz6ad Qz876 Qz877 Qz1e Qz32b Qz330 Qz88f Qz8f Qz173 Qz7 Qz55 Qz8c Qz18.
Import Qze3 Qz4ff Qz32a Qz890 Qz8b9 Qz8d0 Qz4a6 Qz4a5 Qz4f9 Qz3b8 Qzf7 Qz159 Qz4f Qz31e Qz2db.
Import SourceSemantics.
Import Qz2ac Qz23 Qz453 Qz8d4 Qz6aa Qz6a4 Qz6a6 Qz6a5 Qz184 Qz64a Qz44a Qz874.
Import Qz8cb Qz8dd Qz676.
Import Qz8de.
Import lemmas.
Import Qz450 Qzd4 Qz67 Qz8ec Qz44f Qz8eb.
Import Qz8f3 Qz8ea Qz8e6 Qz7c5 Qz8f4 Qz362 Qz883 Qze6.
Import Qz8f5 Qz8fd Qz8fe Qz8ff Qz908 Qz8f6.
Import Qzae4 Qzae5.
Import Qzb01 Qzae6.
Import Qzb02 Qzb03 Qzb1d Qzb5f Qzb9c Qzb1e Qzb5c Qzb5b Qz82c.
Import Qzb9d Qzba0.
Import Qz31b Qzc4a Qzc53 Qzc54.
Import Qz63 Qzc55 Qzc7f Qzc80 Qzc75 Qz1c6 Qzc49.
Import Qzc81 Qzc87 Qzc85 Qzc88 Qz624.
Import Qzcab Qzcac Qzc77 Qzc63 Qzc60 Qzfc Qz2e9 Qz4fa.
Import Qzcad Qz1c2.
Import Qzcb0 Qzcaf Qz1c3 Qzcb3 Qzcb8.
Import Qzcb9 Qzd1f Qzd20 Qzd21 Qzd22 Qzd23.
Import Qzd45 Qzd43 Qzd41 Qzd46.
Import Qzd57 Qzd58 Qzcc1 Qzcc3 Qzcc2 Qz54.
Import Qz8f2 Qzc0b.
Import Qzd59 Qzc0c Qzc08 Qzcca Qzcb7 Qzd5a Qzd4f Qzd52.
Import Qzd5d.
Import Qz19b5 Qzdff.
Import Qzd65 Qzd61 Qzddd.
Import Qzc09 Qz8c5 Qzd5b Qz5ad Qzc06.
Import Qz663 Qzc07 Qz662 Qz670.
Import alignment.
Import Qzd5e Qzd5f Qz8c3.
Import Qzd60 Qzd64 Qzd6f Qz6a8.
Import Qzd71.
Import Qz906 Qzef Qzddf Qz8c4 Qz8cc Qz8db Qz8be Qzce6 Qz679.
Import Qzde0 Qza9f Qzcda Qz8d7.
Import Qzde1 Qzde5 Qzddb Qzde6.
Import Qzde7 Qzde8 Qzde9 Qzdeb Qzdec Qzdf1 Qz3b7.
Import Qzdf7.

Import Qze97 Qzf19 Qz6fe Qzcfc Qz3de.
Import Qzc72.
Import Qz19b6 Qz19b5 Qzcc3 Qz31b.
Import Qz176d Qz19b7 Qz19b8.
Local Opaque guest_table guestAst.
Strategy opaque [body_differs sys_allowed].

(* Entry facts at the exact enclosing system transaction of a system launch: discharged for the first system call;
   later system calls are returned as the explicit after_system_return alternative. *)
End Qz19b9.

Module Qz19ba.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz81 Qz1da Qz1e Qz55.
Import asm.
Import Qz1.
Import Qz2ea Qze7.
Import Qz32b.
Import Qze1.
Import Parameters.
Import Qz32a Qz3b8 Qzf7 Qz31e.
Import SourceSemantics.
Import lemmas.
Import alignment.
Import Qzef.
Import Qz3b7.
Import Qz3b4.
Import Qz321.
Import extra.
Import option.
Import list.
Import Qz31f.
Import Qz3ba.

Import Qz899.
Import Qz5d5.
Import Qzd4.
Import Qzdbd.
Import Qz8af.
Import Qze11.
Import Qz328.


Import Qz896.
Import Qz6f5.
Import Qzf54.

Import Qz3b6 Qz3b7 Qz19ae Qz19a6 Qze3.
Open Scope N_scope.
Local Opaque guestAst guest_table.
Theorem reached_root_message_path {F}(start x:state 64 F) msg:code start=guest_table ->
reached Qz1e.entry_call start root_open x ->has_word x(strlit "msg")msg ->
exists en,reached Qz1e.entry_call start process_body en /\has_word en(strlit "msg")msg /\memory_globals x=memory_globals en /\reached process_body en root_open x.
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
caller_catalogue mark fn body arg sites ->code start=guest_table ->reached Qz1e.entry_call start body en ->
exists p s m,List.In p sites /\reached Qz1e.entry_call start p s /\has_word s arg m /\has_word en(strlit "msg")m /\memory_globals en=memory_globals s /\reached p s body en.
Proof.
intros ((D & P) & Header & Off & Initial & Fn & Only & Args) C R.
destruct(reached_incoming _ _ _ D P Qz1e.entry_call start en body C Initial Off R Header) as(p & s & At & Edge & [Bad|(f & xs & ls & sh & Name & Here & Enter & ->)]);[discriminate Bad|].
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
End Qz19ba.

Module Qz19bb.
Import Qz4a.
Import Qzdfe.
Import Qzddd Qzd65.
Import Qz899.

Import Qz1da.
Import Qz8f2.
Import Qz8b8.

Import Qz5d5.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz81 Qze1 Qz17c Qz382 Qz1.
Import Parameters.
Import Qz1e Qz55 Qz18.
Import Qze3 Qz4ff Qz3b8 Qzf7 Qz159 Qz4f.
Import SourceSemantics.
Import Qz2ac Qz23 Qz6aa Qz6a5.
Import Qz8cb.

Import lemmas.
Import Qz450 Qzd4 Qz44f Qz8eb.

Import Qz31b.
Import Qz63.

Import Qzcb8.

Import Qzcc1 Qzcc3 Qz54.

Import Qzc0c Qzc08 Qzcca.
Import Qz8c5.

Import alignment.
Import Qzd5e Qzd5d.
Import Qzd64.

Import Qzddf Qz8c4 Qz8cc Qz8db Qz8be Qzce6 Qz679.
Import Qza9f Qzcda.
Import Qzddb Qzde6.
Import Qzde9 Qzdeb Qzdec Qzdf1 Qz3b7.
Import Qzdbd Qzdbf Qzdfb Qzd75.
Import Qze16 Qz3b4 Qz8af.

Import Qze11.
Import Qz2b5.

Import Qz321.

Import extra.
Import option.

Import Qz8b7 Qz4a2.

Import Qzd61.

Import Qz328.
Import asm.
Import list.
Import alist.

Import Qz19ab.

Import Qz2ea.

Import Qz3ba.
Import Qz4a1.

Import Qz896.

Import Qz6f5.

Import Qzf54.

Import Qz19ae.
Import Qzd76.

Import Qzdc3.
Import Qzf0c Qz89a.


Import Qzccc.

Import Qz19b3.
Import Qz19b4.

Import ffi.

Import Qz8c7.

Import Qzce0.
Import Qzcbf.

Import Qzd5c.
Import Qzcc3 Qz31b.
Import Qzd63.

Import Qz176d.
Import Qz19b7.

Import Qz19b6.

Import Qz8b7.
Import Qz8b8.

Import Qz5d5.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz81 Qze1 Qz17c Qz382 Qz1.
Import Parameters.
Import Qz1e Qz55 Qz18.
Import Qze3 Qz4ff Qz3b8 Qzf7 Qz159 Qz4f.
Import SourceSemantics.
Import Qz2ac Qz23 Qz6aa Qz6a5.
Import Qz8cb.

Import lemmas.
Import Qz450 Qzd4 Qz44f Qz8eb.

Import Qz31b.
Import Qz63.

Import Qzcb8.

Import Qzcc1 Qzcc3 Qz54.
Import Qz8f2.
Import Qzc0c Qzc08 Qzcca.
Import Qz8c5.
Import Qzd5d Qzd5e Qzce0.
Import alignment.
Import Qzd5c.





Import Qz8c7.
Import Qzd63 Qz10e3 Qz8b7 Qzd5d Qzd64.
Import Qz176d Qz19b7.
Local Opaque guest_table guestAst.
Strategy opaque [body_differs sys_allowed].

(* A block-table entry layout shared by the prepared (first system call) and indexed (later calls) layouts. *)
Definition block_rows_entry {F}(s:state 64 F)(bs pl rows n bo arr log:word 64)(region:builder_region):=
exists hp items,heap_ptr_at s hp /\List.Forall2(represents_block_row s bs)(block_rows++[account_index_table])items /\
instance_group s hp(withdrawal_block_regions bs pl rows n log bo arr region hp)items /\List.NoDup(map table_address items) /\
forall b len,withdrawal_block_regions bs pl rows n log bo arr region hp b len ->88<=w2n b /\24<=len /\w2n b+len<=w2n hp.




Theorem fresh_entry_instances {F}(start s t:state 64 F)lower bs pl rows n bo arr log(region:builder_region):
mapped start ->base_addr start=n2w sourceBase ->reached Qz1e.entry_call start Qz8c7.fresh_tx_call s ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->lower<=clock s ->
evaluate(Qz8c7.fresh_tx_call,s)=(None,t) ->sourceBase<=w2n bs ->block_rows_entry s bs pl rows n bo arr log region ->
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
mapped start ->base_addr start=n2w sourceBase ->reached Qz1e.entry_call start Qz8c7.fresh_tx_call s ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->lower<=clock s ->
evaluate(Qz8c7.fresh_tx_call,s)=(None,t) ->sourceBase<=w2n bs ->FLOOKUP(globals s)(strlit "bs")=Some(ValWord bs) ->
block_rows_entry s bs pl rows n bo arr log region ->exists tx,active_block_transaction_tables t bs pl rows n bo arr tx log region.
Proof.
intros M Base At U P Cut Run Low Bs Init.
destruct(fresh_entry_instances start s t lower bs pl rows n bo arr log region M Base At U P Cut Run Low Init)
as(tx & hp & old & fresh & _ & Ts & Hp & Al & Hi & Block & Tx & Unique & Group & Bfit & Tfit & G & Bounds).
assert(Bt:FLOOKUP(globals t)(strlit "bs")=Some(ValWord bs))by(rewrite G;exact Bs).
exists tx,hp,old,fresh;repeat first[exact Group|exact Bounds|split;[assumption|]|rewrite G;exact Bs].
Qed.


Import Qz328.
Import Qz19ba.





(* The tables/child facts at the launch child p, as produced by system_launch_tables_rows. *)
End Qz19bb.

Module Qz19bc.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz1e Qz81 Qz5 Qz3 Qz1 Qz18 Qz2ac Qze3 Qz450 Qz23 Qz44a Qze1 Qz5d5 Qzc14 Qz31b Qz173 Qzcc3 Qz1c2 Qzd1d Qzd1b Qz8c7 Qz1393 Qz1611 Qz1613 Qzd50 Qzd4 Qz159 Qz4f Qz8f5 Qz318.
Import Qz383 Qz54 Qz1392 Qz1614 Qz109c.
Import Qz13a3 Qz1615 Qzd68 Qzd64 Qz8b7 Qz118b Qze0 Qz175 Qzf7 Qzd7f Qz679 Qz67 Qz174 Qze7 Qz382 Qz1c6 Qz8b8 Qz5ff.
Import Qz1626 Qz2e9 Qzfc Qz5fa.
Import extra.
Import Qz55 Qz473 Qz477 Qz478.
Import Qzdf Qz42.

Import Qz164a Qz161e Qz13a3 Qz479.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.

(* ordinary_request_prefix reduced to the spine obligations of transaction_after_fresh false up to invoke_message. *)
Section Prefix.
Context {F:Type}.
Variables (start:state 64 F)(lower:N)(bo arr pl rows n bs:word 64)(cells:word 64->Prop).
Local Abbreviation inv:=(fun s:state 64 F=>transaction_request_invariant bo arr pl rows n bs cells s).






End Prefix.
End Qz19bc.

Module Qz19bd.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz1e Qz81 Qz5 Qz3 Qz1 Qz18 Qz2ac Qze3 Qz450 Qz23 Qz44a Qze1 Qz5d5 Qzc14 Qz31b Qz173 Qzcc3 Qz1c2 Qzd1d Qzd1b Qz8c7 Qz1393 Qz1611 Qz1613 Qzd50 Qzd4 Qz159 Qz4f Qz8f5 Qz318.
Import Qz383 Qz54 Qz1392 Qz1614 Qz109c.
Import Qz13a3 Qz1615 Qzd68 Qzd64 Qz8b7 Qz118b Qze0 Qz175 Qzf7 Qzd7f Qz679 Qz67 Qz174 Qze7 Qz382 Qz1c6 Qz8b8 Qz5ff.
Import Qz1626 Qz2e9 Qzfc Qz5fa.
Import extra.
Import Qz55 Qz473 Qz477 Qz478.
Import Qzdf Qz42.
Import Qz479.
Import Qz164a Qz161e.
Import Qzdfe.
Import Qzddd Qzd65.
Import Qz899.
Import Qz150.
Import Qz1da Qz3b5.
Import Qz8f2.
Import Qz957.
Import Qzaff Qz4a Qzb00 Qzaea.
Import Qz5bf Qz17c Qz3ad Qz5c0 Qz317 Qz600 Qz3b3 Qz3ab Qz333 Qz3ac ProtectedGlobal Qz6ac Qz628.
Import Qz6ad Qz876 Qz877 Qz32b Qz330 Qz88f Qz8f Qz7 Qz8c.
Import Qz4ff Qz32a Qz890 Qz8b9 Qz8d0 Qz4a6 Qz4a5 Qz4f9 Qz3b8 Qz31e Qz2db.
Import Qz453 Qz8d4 Qz6aa Qz6a4 Qz6a6 Qz6a5 Qz184 Qz64a Qz874.
Import Qz8cb Qz8dd Qz676.
Import Qz8de.
Import lemmas.
Import Qz8ec Qz44f Qz8eb.
Import Qz8f3 Qz8ea Qz8e6 Qz7c5 Qz8f4 Qz362 Qz883 Qze6.
Import Qz8fd Qz8fe Qz8ff Qz908 Qz8f6.
Import Qzae4 Qzae5.
Import Qzb01 Qzae6.
Import Qzb02 Qzb03 Qzb1d Qzb5f Qzb9c Qzb1e Qzb5c Qzb5b Qz82c.
Import Qzb9d Qzba0.
Import Qzc4a Qzc53 Qzc54.
Import Qz63 Qzc55 Qzc7f Qzc80 Qzc75 Qzc49.
Import Qzc81 Qzc87 Qzc85 Qzc88 Qz624.
Import Qzcab Qzcac Qzc77 Qzc63 Qzc60 Qz4fa.
Import Qzcad.
Import Qzcb0 Qzcaf Qz1c3 Qzcb3 Qzcb8.
Import Qzcb9 Qzd1f Qzd20 Qzd21 Qzd22 Qzd23.
Import Qzd45 Qzd43 Qzd41 Qzd46.
Import Qzd57 Qzd58 Qzcc1 Qzcc2.
Import Qzc0b.
Import Qzd59 Qzc0c Qzc08 Qzcca Qzcb7 Qzd5a Qzd4f Qzd52.
Import Qzc09 Qz8c5 Qzd5b Qz5ad Qzc06.
Import Qz663 Qzc07 Qz662 Qz670.
Import Qzd5e Qzd5d Qzd5f Qz8c3.
Import Qzd60 Qzd6f Qz6a8.
Import Qzd71.
Import Qz906 Qzef Qzddf Qz8c4 Qz8cc Qz8db Qz8be Qzce6.
Import Qzde0 Qza9f Qzcda Qz8d7.
Import Qzde1 Qzde5 Qzddb Qzde6.
Import Qzde7 Qzde8 Qzde9 Qzdeb Qzdec Qzdf1 Qz3b7.
Import Qzdbd Qzdbf Qzdf8 Qzdfb Qzdfc Qzd75 Qz3b1.
Import Qze12 Qze16 Qz3b4 Qz8af Qz8b2 Qzdbe.
Import Qze17 Qze18 Qzdc6 Qze01 Qz36d Qzdc8 Qz621 Qz3d2.
Import Qze04.
Import Qze42 Qze11 Qze44 Qz4e8 Qzd0e Qzdf7.
Import Qze47 Qze48 Qz36e Qze50 Qz2b5 Qz8b1.
Import Qze59.
Import Qz1988 Qz198b Qz12c1 Qz127b.
Import Qz13c1 Qz1987 Qz18a3 Qze6f Qzd0b Qz60f.
Import Qz198a.
Import Qz13cd.
Import Qze5a.
Import Qz198c.
Import Qz18a2 Qze93.
Import Qz198d Qz12d2.
Import Qz198e.
Import Qzde Qz301.
Import Qzdff.

Import Qzdc9 Qze06.

Import Qze5c Qze5d Qze5b Qz321 Qzabc Qzd78 Qze64.
Import Qzf0b.
Import Qzf43 Qz198f Qzf02 Qz2c2 Qz3de.
Import Qz1990 Qz12d5.
Import Qz1991 Qzfb0.
Import Qz172d.
Import option.
Import Qzc Qz10 Qz11 Qz1d2.
Import Qz378 Qz17a Qz17b.
Import Qz13a1 Qzd66 Qzd62 Qz13b0 Qz1397 Qz4a2 Qzbfc Qz118e.
Import Qz13ac.
Import Qz16b3 Qz1993 Qz19a0.
Import Qz19a1 Qzd61 Qz158.
Import Qz19a2.
Import Qz1010 Qz51 Qz328 Qz8b0 Qz150f Qz50.
Import asm.
Import list.
Import alist.
Import Qzc0d Qz1218 Qz150a Qz3dd Qze63 Qz2ee Qz8b4 Qz3c9 Qz3db Qz3c8 Qzf69 Qz1d3.
Import Qz19a5 Qze96.
Import Qzebc Qzeed Qzef0 Qz11ab Qz16fc Qz19a6.
Import Qz1857 Qz19a7 Qz19ab.

Import Qz19ac.
Import Qz1764.
Import Qz776 Qz8ae.
Import Qz19ad.
Import Qz1426.
Import Qz31f Qz326.
Import Qz327.
Import Qz329 Qz2ea.
Import Qz3b6.
Import Qz3b9 Qz68 Qz3ba Qz9f Qz3bc Qz4a0 Qz9d Qz2e8.
Import Qz4a1 Qza1 Qzf5 Qzd0.
Import Qz74 Qz376 Qz385 Qz384.
Import Qz4a8.
Import Qz4b7.
Import Qzacc.
Import Qzacd Qz677 Qz631.
Import Qzace.

Import Qz1732 Qz8ad Qz6f8.
Import Qz1733.

Import Qz40 Qz64 Qz4d Qz73 Qz1c5 Qz9e.
Import Qz380.
Import Qz381 Qz2e0.
Import Qz3af.
Import Qz3b0 Qz56.
Import Qz320 Qzc3.
Import Qz3b2 Qzf0.
Import Qz894.
Import Qz771 Qz89b Qz897 Qz3da Qz49e Qz896 Qz3dc.
Import Qz2c4.
Import Qz6f5 Qzdbc Qzd7b.
Import Qze13.
Import Qz14a.
Import Qz1c7 Qz2c9.
Import Qzf54 Qze14.

Import Qzf6.
Import Qz19ae.
Import Qzd76.
Import Qz5c Qz2b.
Import Qz194 Qz80 Qzc7.
Import Qz4a7.
Import Qz8da Qz8bc.
Import Qz8cf Qz8e0 Qz770.
Import Qzdfd Qz8dc Qzdc4 Qzdc5.
Import Qzac9 Qz8e5.
Import Qzdc3.
Import Qzf0c Qz89a.

Import Qzcc4.
Import Qzbfd Qzcbc.
Import Qzaa1 Qzccb.
Import Qz895.
Import Qzccf Qzccc.
Import Qz19af Qzce5 Qzcec Qz19b0 Qz19b1 Qz19b2 Qzcdf.
Import Qzc84 Qz625.
Import Qzcc7 Qzcc6 Qz5bd Qzc74.
Import Qzcc9 Qz8e9 Qz8e8 Qzab6.
Import Qzce7.
Import Qz19b3.
Import Qz19b4.
Import Qze15.
Import Qz4fd Qz1c Qz9a.
Import Qz891 Qz893 Qz892.
Import Qz62d Qz602 Qz630.
Import Qz5f9.
Import ffi.
Import Qz323.
Import Qzd77 Qzdf9.
Import Qzdfa.
Import Qz8c6 Qz8c9 Qz8ca.
Import Qz66f.
Import Qza9d.
Import Qza9e.
Import Qzaa0.
Import Qz8d8 Qz8d6.
Import Qzab8 Qz8ce.
Import Qzaca Qzacb Qz785.
Import Qz4f8 Qz7ce Qz170 Qzab7.
Import Qz61c Qz5ba.
Import Qzad1.
Import Qzccd Qzcbb.
Import Qzdea.
Import Qz97b.
Import Qz87 Qz4e Qz2ef Qz334 Qz76.

Import Qz335 Qz88 Qz11c Qz7b.
Import Qz336 Qz337 Qz369 Qz7e Qz2d7 Qz2b0 Qz7c Qz2b1 Qz207 Qz7f.
Import Qz365.
Import Qz393.
Import Qz35d Qz364 Qz65 Qz2.
Import Qz394.
Import Qz395 Qz396.
Import Qz82 Qz26 Qz398 Qz38b Qz30a.
Import Qz399 Qz79.
Import Qz39a Qz39c Qz39b Qz39d Qz39e.
Import Qz39f.
Import Qz3a0 Qz3a1 Qz3a2.
Import Qz3a3.
Import Qz3a4 Qz3a5 Qz35c.
Import Qz3a6 Qz3a9 Qz93.
Import Qz3e9 Qz3e8 Qz3ea Qz3eb Qz30f Qz309.
Import Qz3ec Qz443 Qz446 Qz447.
Import Qz448 Qz449 Qz411 Qz440.
Import Qz44e Qz41a Qz44d Qz44b.
Import Qz2f0 Qz2f1.
Import Qz332 Qz2f2 Qz319.
Import Qz455 Qz454.
Import Qz31a Qz31c Qz31d.
Import Qz601 Qz607 Qz5be Qz606 Qz5bc.
Import Qz608.
Import Qz609 Qz623.

Import Qz4f6 Qz197 Qz389.
Import Qz4f7 Qz19b Qz75 Qz90.
Import Qz199 Qz19d Qz37f.
Import Qz4fb Qz4fc Qz415.
Import Qz4fe.

Import Qzce0.
Import Qzcbf.
Import Qzce1.
Import Qz154 Qz629.
Import Qz62f.

Import Qz632 Qz645 Qz646 Qz640 Qz5ae Qz189 Qz16b.
Import Qz647 Qz649 Qz648.
Import Qz50e.
Import Qz5af Qz54b.
Import Qz64b Qz64c.
Import Qz5b9.
Import Qz64d Qz515 Qz5b7.
Import Qz653 Qz652.
Import Qz654 Qz659.
Import Qz65a Qz672.
Import Qz673 Qz153.
Import Qz674 Qz14e Qz521 Qz151 Qz527 Qz560 Qz585 Qz549 Qz535 Qz581 Qz51e.
Import Qz675 Qz8bf Qz690.
Import Qz66e Qz671.
Import Qz8c0.

Import Qz693.


Import Qz8c2.
Import Qzd5c.
Import Qz19b6 Qz19b5.
Import Qzd63.
Import Qzdda Qzcee Qzd14 Qzd13.
Import Qzcba Qzcbd.
Import Qzcbe.

Import Qz176d.
Import Qz19b7.

Import Qze97 Qzf19 Qz6fe Qzcfc.
Import Qzc72.
Import Qz19b8.
Import Qz10e0 Qz10e2 Qz10e1 Qz107e.

Import Qz111f Qz114b Qz114a Qz1180 Qz1390 Qz1391 Qz10e3 Qzc65 Qzc70 Qz5f7 Qze78 Qzce2 Qzc01 Qzcd7.
Import Qz116d Qzd54 Qz1147.
Import Qz10e9.
Import Qz19b9.

Import Qz87a.
Import Qz10e4 Qzed2.
Import Qz19bb.


Import Qz2da.
Import Qz2dc Qz2dd.
Import Qz2de.
Import Qz2f3.
Import Qz313 Qz314 Qz315.
Import Qz316.
Import Qz35.
Import Qz3e5.
Import Qz3e6 Qz2c5.
Import Qz3e7 Qz461.
Import Qz325.
Import Qz462 Qz148 Qzf2 Qz16f.
Import Qz463 Qz465.
Import Qz466 Qz468 Qz467.
Import Qz1b4 Qz1b3 Qz3e1.
Import Qz469 Qz46d.
Import Qz1b0 Qz471 Qz472 Qz46f Qz46c Qz1a9.

Import Qz2c Qz3e4.
Import Qz474.
Import Qz475 Qz476.

Import Qz38e Qz392 Qz959 Qz388 Qz2b6.
Import Qz95a Qz95b Qz95e.
Import Qzd47 Qzaf0 Qzcd1 Qzc02.
Import Qzd48 Qzd4b Qzd19 Qzd1e Qz8bd Qzcea Qzcd0 Qzd4e.
Import Qzc05.

Import Qz19bc Qz161e Qz1393 Qz4f5 Qz60c Qz615 Qz5f3 Qz478 Qz109c.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.

(* Reflective split of the ordinary prefix spine: read-only pieces and reader calls are discharged generically;
   residual stores, global assigns and writer calls remain as explicit site obligations. *)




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

Import Qz10ff Qzd50 Qz1623.



Section Ordinary.
Context {F:Type}.
Variables (start:state 64 F)(lower:N)(bo arr pl rows n bs:word 64)(cells:word 64->Prop).
Local Abbreviation inv:=(fun s:state 64 F=>transaction_request_invariant bo arr pl rows n bs cells s).
Definition prefix_core(s:state 64 F):=inv s /\mapped s /\be s=be start.
(* the core invariant closed under equal memory and globals, as the reflective framework requires *)
Definition prefix_inv(s:state 64 F):=exists t,memory_globals t=memory_globals s /\prefix_core t.







Local Abbreviation sites:=(spine_sites prefix_leaf process_message_binding(transaction_after_fresh false)).
(* ordinary_request_prefix from the residual site obligations: stores/global assigns and writer calls on the spine. *)


End Ordinary.
End Qz19bd.

Module Qz19be.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz1e Qz81 Qz5 Qz3 Qz1 Qz18 Qz2ac Qze3 Qz450 Qz23 Qz44a Qze1 Qz5d5 Qzc14 Qz31b Qz173 Qzcc3 Qz1c2 Qzd1d Qzd1b Qz8c7 Qz1393 Qz1611 Qz1613 Qzd50 Qzd4 Qz159 Qz4f Qz8f5 Qz318.
Import Qz383 Qz54 Qz1392 Qz1614 Qz109c.
Import Qz13a3 Qz1615 Qzd68 Qzd64 Qz8b7 Qz118b Qze0 Qz175 Qzf7 Qzd7f Qz679 Qz67 Qz174 Qze7 Qz382 Qz1c6 Qz8b8 Qz5ff.
Import Qz1626 Qz2e9 Qzfc Qz5fa.
Import extra.
Import Qz55 Qz473 Qz477 Qz478.
Import Qzdf Qz42.
Import Qz479.
Import Qz164a Qz161e.
Import Qzdfe.
Import Qzddd Qzd65.
Import Qz899.
Import Qz150.
Import Qz1da Qz3b5.
Import Qz8f2.
Import Qz957.
Import Qzaff Qz4a Qzb00 Qzaea.
Import Qz5bf Qz17c Qz3ad Qz5c0 Qz317 Qz600 Qz3b3 Qz3ab Qz333 Qz3ac ProtectedGlobal Qz6ac Qz628.
Import Qz6ad Qz876 Qz877 Qz32b Qz330 Qz88f Qz8f Qz7 Qz8c.
Import Qz4ff Qz32a Qz890 Qz8b9 Qz8d0 Qz4a6 Qz4a5 Qz4f9 Qz3b8 Qz31e Qz2db.
Import Qz453 Qz8d4 Qz6aa Qz6a4 Qz6a6 Qz6a5 Qz184 Qz64a Qz874.
Import Qz8cb Qz8dd Qz676.
Import Qz8de.
Import lemmas.
Import Qz8ec Qz44f Qz8eb.
Import Qz8f3 Qz8ea Qz8e6 Qz7c5 Qz8f4 Qz362 Qz883 Qze6.
Import Qz8fd Qz8fe Qz8ff Qz908 Qz8f6.
Import Qzae4 Qzae5.
Import Qzb01 Qzae6.
Import Qzb02 Qzb03 Qzb1d Qzb5f Qzb9c Qzb1e Qzb5c Qzb5b Qz82c.
Import Qzb9d Qzba0.
Import Qzc4a Qzc53 Qzc54.
Import Qz63 Qzc55 Qzc7f Qzc80 Qzc75 Qzc49.
Import Qzc81 Qzc87 Qzc85 Qzc88 Qz624.
Import Qzcab Qzcac Qzc77 Qzc63 Qzc60 Qz4fa.
Import Qzcad.
Import Qzcb0 Qzcaf Qz1c3 Qzcb3 Qzcb8.
Import Qzcb9 Qzd1f Qzd20 Qzd21 Qzd22 Qzd23.
Import Qzd45 Qzd43 Qzd41 Qzd46.
Import Qzd57 Qzd58 Qzcc1 Qzcc2.
Import Qzc0b.
Import Qzd59 Qzc0c Qzc08 Qzcca Qzcb7 Qzd5a Qzd4f Qzd52.
Import Qzc09 Qz8c5 Qzd5b Qz5ad Qzc06.
Import Qz663 Qzc07 Qz662 Qz670.
Import Qzd5e Qzd5d Qzd5f Qz8c3.
Import Qzd60 Qzd6f Qz6a8.
Import Qzd71.
Import Qz906 Qzef Qzddf Qz8c4 Qz8cc Qz8db Qz8be Qzce6.
Import Qzde0 Qza9f Qzcda Qz8d7.
Import Qzde1 Qzde5 Qzddb Qzde6.
Import Qzde7 Qzde8 Qzde9 Qzdeb Qzdec Qzdf1 Qz3b7.
Import Qzdbd Qzdbf Qzdf8 Qzdfb Qzdfc Qzd75 Qz3b1.
Import Qze12 Qze16 Qz3b4 Qz8af Qz8b2 Qzdbe.
Import Qze17 Qze18 Qzdc6 Qze01 Qz36d Qzdc8 Qz621 Qz3d2.
Import Qze04.
Import Qze42 Qze11 Qze44 Qz4e8 Qzd0e Qzdf7.
Import Qze47 Qze48 Qz36e Qze50 Qz2b5 Qz8b1.
Import Qze59.
Import Qz1988 Qz198b Qz12c1 Qz127b.
Import Qz13c1 Qz1987 Qz18a3 Qze6f Qzd0b Qz60f.
Import Qz198a.
Import Qz13cd.
Import Qze5a.
Import Qz198c.
Import Qz18a2 Qze93.
Import Qz198d Qz12d2.
Import Qz198e.
Import Qzde Qz301.
Import Qzdff.

Import Qzdc9 Qze06.

Import Qze5c Qze5d Qze5b Qz321 Qzabc Qzd78 Qze64.
Import Qzf0b.
Import Qzf43 Qz198f Qzf02 Qz2c2 Qz3de.
Import Qz1990 Qz12d5.
Import Qz1991 Qzfb0.
Import Qz172d.
Import option.
Import Qzc Qz10 Qz11 Qz1d2.
Import Qz378 Qz17a Qz17b.
Import Qz13a1 Qzd66 Qzd62 Qz13b0 Qz1397 Qz4a2 Qzbfc Qz118e.
Import Qz13ac.
Import Qz16b3 Qz1993 Qz19a0.
Import Qz19a1 Qzd61 Qz158.
Import Qz19a2.
Import Qz1010 Qz51 Qz328 Qz8b0 Qz150f Qz50.
Import asm.
Import list.
Import alist.
Import Qzc0d Qz1218 Qz150a Qz3dd Qze63 Qz2ee Qz8b4 Qz3c9 Qz3db Qz3c8 Qzf69 Qz1d3.
Import Qz19a5 Qze96.
Import Qzebc Qzeed Qzef0 Qz11ab Qz16fc Qz19a6.
Import Qz1857 Qz19a7 Qz19ab.

Import Qz19ac.
Import Qz1764.
Import Qz776 Qz8ae.
Import Qz19ad.
Import Qz1426.
Import Qz31f Qz326.
Import Qz327.
Import Qz329 Qz2ea.
Import Qz3b6.
Import Qz3b9 Qz68 Qz3ba Qz9f Qz3bc Qz4a0 Qz9d Qz2e8.
Import Qz4a1 Qza1 Qzf5 Qzd0.
Import Qz74 Qz376 Qz385 Qz384.
Import Qz4a8.
Import Qz4b7.
Import Qzacc.
Import Qzacd Qz677 Qz631.
Import Qzace.

Import Qz1732 Qz8ad Qz6f8.
Import Qz1733.

Import Qz40 Qz64 Qz4d Qz73 Qz1c5 Qz9e.
Import Qz380.
Import Qz381 Qz2e0.
Import Qz3af.
Import Qz3b0 Qz56.
Import Qz320 Qzc3.
Import Qz3b2 Qzf0.
Import Qz894.
Import Qz771 Qz89b Qz897 Qz3da Qz49e Qz896 Qz3dc.
Import Qz2c4.
Import Qz6f5 Qzdbc Qzd7b.
Import Qze13.
Import Qz14a.
Import Qz1c7 Qz2c9.
Import Qzf54 Qze14.

Import Qzf6.
Import Qz19ae.
Import Qzd76.
Import Qz5c Qz2b.
Import Qz194 Qz80 Qzc7.
Import Qz4a7.
Import Qz8da Qz8bc.
Import Qz8cf Qz8e0 Qz770.
Import Qzdfd Qz8dc Qzdc4 Qzdc5.
Import Qzac9 Qz8e5.
Import Qzdc3.
Import Qzf0c Qz89a.

Import Qzcc4.
Import Qzbfd Qzcbc.
Import Qzaa1 Qzccb.
Import Qz895.
Import Qzccf Qzccc.
Import Qz19af Qzce5 Qzcec Qz19b0 Qz19b1 Qz19b2 Qzcdf.
Import Qzc84 Qz625.
Import Qzcc7 Qzcc6 Qz5bd Qzc74.
Import Qzcc9 Qz8e9 Qz8e8 Qzab6.
Import Qzce7.
Import Qz19b3.
Import Qz19b4.
Import Qze15.
Import Qz4fd Qz1c Qz9a.
Import Qz891 Qz893 Qz892.
Import Qz62d Qz602 Qz630.
Import Qz5f9.
Import ffi.
Import Qz323.
Import Qzd77 Qzdf9.
Import Qzdfa.
Import Qz8c6 Qz8c9 Qz8ca.
Import Qz66f.
Import Qza9d.
Import Qza9e.
Import Qzaa0.
Import Qz8d8 Qz8d6.
Import Qzab8 Qz8ce.
Import Qzaca Qzacb Qz785.
Import Qz4f8 Qz7ce Qz170 Qzab7.
Import Qz61c Qz5ba.
Import Qzad1.
Import Qzccd Qzcbb.
Import Qzdea.
Import Qz97b.
Import Qz87 Qz4e Qz2ef.

Import Qz335 Qz88 Qz11c Qz7b.
Import Qz336 Qz337 Qz369 Qz7e Qz2d7 Qz2b0 Qz7c Qz2b1 Qz207 Qz7f.
Import Qz365.
Import Qz393.
Import Qz35d Qz364 Qz65 Qz2.
Import Qz394.
Import Qz395 Qz396.
Import Qz82 Qz26 Qz398 Qz38b Qz30a.
Import Qz399 Qz79.
Import Qz39a Qz39c Qz39b Qz39d Qz39e.
Import Qz39f.
Import Qz3a0 Qz3a1 Qz3a2.
Import Qz3a3.
Import Qz3a4 Qz3a5 Qz35c.
Import Qz3a6 Qz3a9 Qz93.
Import Qz3e9 Qz3e8 Qz3ea Qz3eb Qz30f Qz309.
Import Qz3ec Qz443 Qz446 Qz447.
Import Qz448 Qz449 Qz411 Qz440.
Import Qz44e Qz41a Qz44d Qz44b.
Import Qz2f0 Qz2f1.
Import Qz332 Qz2f2 Qz319.
Import Qz455 Qz454.
Import Qz31a Qz31c Qz31d.
Import Qz601 Qz607 Qz5be Qz606 Qz5bc.
Import Qz608.
Import Qz609 Qz623.

Import Qz4f6 Qz197 Qz389.
Import Qz4f7 Qz19b Qz75 Qz90.
Import Qz199 Qz19d Qz37f.
Import Qz4fb Qz4fc Qz415.
Import Qz4fe.

Import Qzce0.
Import Qzcbf.
Import Qzce1.
Import Qz154 Qz629.
Import Qz62f.

Import Qz632 Qz645 Qz646 Qz640 Qz5ae Qz189 Qz16b.
Import Qz647 Qz649 Qz648.
Import Qz50e.
Import Qz5af Qz54b.
Import Qz64b Qz64c.
Import Qz5b9.
Import Qz64d Qz515 Qz5b7.
Import Qz653 Qz652.
Import Qz654 Qz659.
Import Qz65a Qz672.
Import Qz673 Qz153.
Import Qz674 Qz14e Qz521 Qz151 Qz527 Qz560 Qz585 Qz549 Qz535 Qz581 Qz51e.
Import Qz675 Qz8bf Qz690.
Import Qz66e Qz671.
Import Qz8c0.

Import Qz693.


Import Qz8c2.
Import Qzd5c.
Import Qz19b6 Qz19b5.
Import Qzd63.
Import Qzdda Qzcee Qzd14 Qzd13.
Import Qzcba Qzcbd.
Import Qzcbe.

Import Qz176d.
Import Qz19b7.

Import Qze97 Qzf19 Qz6fe Qzcfc.
Import Qzc72.
Import Qz19b8.
Import Qz10e0 Qz10e2 Qz10e1 Qz107e.

Import Qz111f Qz114b Qz114a Qz1180 Qz1390 Qz1391 Qz10e3 Qzc65 Qzc70 Qz5f7 Qze78 Qzce2 Qzc01 Qzcd7.
Import Qz116d Qzd54 Qz1147.
Import Qz10e9.
Import Qz19b9.

Import Qz87a.
Import Qz10e4 Qzed2.
Import Qz19bb.
Import Qz5f3.
Import Qz60c.
Import Qz2da.
Import Qz2dc Qz2dd.
Import Qz2de.
Import Qz2f3.
Import Qz313 Qz314 Qz315.
Import Qz316.
Import Qz35.
Import Qz3e5.
Import Qz3e6 Qz2c5.
Import Qz3e7 Qz461.
Import Qz325.
Import Qz462 Qz148 Qzf2 Qz16f.
Import Qz463 Qz465.
Import Qz466 Qz468 Qz467.
Import Qz1b4 Qz1b3 Qz3e1.
Import Qz469 Qz46d.
Import Qz1b0 Qz471 Qz472 Qz46f Qz46c Qz1a9.

Import Qz2c Qz3e4.
Import Qz474.
Import Qz475 Qz476.

Import Qz38e Qz392 Qz959 Qz388 Qz2b6.
Import Qz95a Qz95b Qz95e.
Import Qzd47 Qzaf0 Qzcd1 Qzc02.
Import Qzd48 Qzd4b Qzd19 Qzd1e Qz8bd Qzcea Qzcd0 Qzd4e.
Import Qzc05.

Import Qz10cb Qz770 Qzded Qz334 Qz76 Qz3ab.
Import Qz19bd Qz161e Qzcae Qz1068 Qz318 Qzd57 Qzd50 Qz8de Qz1393 Qz17c ProtectedGlobal Qz479 Qz10ff.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.


Lemma prefix_catalog_output {F}(s:state 64 F)bo arr pl rows n bs cell idx:
prior_withdrawal_catalog s bo arr pl rows n bs cell ->gas_cell s bo 64=panSem.Word idx ->
request_output_state s bo arr idx.
Proof.
intros(_ & (j & J) & _) Value.
pose proof J as(h & key & log & hdr & tab & _ & _ & _ & _ & _ & _ & _ & _ & (_ & _ & _ & Fields) & _).
destruct(Fields 64 j (or_intror(or_introl eq_refl)))as(_ & _ & W).
rewrite Value in W;injection W as <-;exact(journal_output_forget _ _ _ _ J).
Qed.
Lemma prefix_output_count {F}(s:state 64 F)bo arr idx:
request_output_state s bo arr idx ->gas_cell s bo 64=panSem.Word idx.
Proof.
intros(h & buf & hdr & tab & _ & _ & _ & _ & (_ & _ & _ & Fields) & _).
exact(proj2(proj2(Fields 64 idx (or_intror(or_introl eq_refl))))).
Qed.

(* Allocator sites of the ordinary prefix (alloc, htab_new): the block factory keeps every word below the entry
   heap pointer, the catalog globals are kept, and the request output is recovered from the catalog. *)
Definition factory_allow f:=bool_decide(f=strlit "alloc") || bool_decide(f=strlit "trap_with") || bool_decide(f=strlit "memzero") || bool_decide(f=strlit "htab_new").
Definition factory_names:=map strlit ["alloc";"htab_new";"te_new";"msg_new";"memzero"].
Definition factory_member f:=existsb(fun k=>bool_decide(f=k))(factory_names++[strlit "trap_with"]).
Example checked_factory_family:
forallb(excluded_entry(exception_leaf(strlit "EvmErr"))factory_member)(functions guestAst)=true /\
forallb factory_member factory_names=true.
Proof. vm_compute;split;reflexivity. Qed.
Definition factory_keys_ok(b:prog 64):=forallb(fun k=>forallb(Qz17c.entry_ok k factory_allow)(functions guestAst) &&keeps_key k factory_allow b)decoder_catalog_globals.
Example keys_alloc:factory_keys_ok(function_body guestFn_alloc)=true. Proof. vm_compute;reflexivity. Qed.


Example keys_htab:factory_keys_ok(function_body guestFn_htab_new)=true. Proof. vm_compute;reflexivity. Qed.

Example keys_te:factory_keys_ok(function_body guestFn_te_new)=true. Proof. vm_compute;reflexivity. Qed.
Example keys_msg:factory_keys_ok(function_body guestFn_msg_new)=true. Proof. vm_compute;reflexivity. Qed.
(* the block factory floor extended with the zeroing constructors te_new/msg_new *)
Definition ctor_floor:=fold_left add_arena_routine(map strlit ["memzero";"te_new";"msg_new"])block_factory_floor.
Lemma ctor_floor_sound {F} low:@credit_env(allocated_through low) F ctor_floor.
Proof. exact(fold_property add_arena_routine(@credit_env(allocated_through low) F)(@extend_credit_env _ (unrelated_heap_floor low) F)_ block_factory_floor(block_factory_floor_sound low)). Qed.


Definition ctor_name(env:bool):=if env then strlit "te_new" else strlit "msg_new".
Definition ctor_body(env:bool):=if env then function_body guestFn_te_new else function_body guestFn_msg_new.
Lemma ctor_heap_prefix {F}(env:bool)(s t:state 64 F)ret:code s=guest_table ->
evaluate(ctor_body env,s)=(Some(panSem.Return ret),t) ->
exists m,heap_ptr_at s m /\(w2n m<=w2n heap_limit ->forall cell,w2n cell+8<=w2n m ->memory t cell=memory s cell).
Proof.
intros C Run;destruct env;cbn[ctor_body]in Run.
- destruct(new_environment_heap_prefix s t ret C Run)as(m & P & _ & Keep);exists m;split;[exact P|intros Lim;apply Keep].
change(w2n heap_limit)with 2952790016 in Lim;change(dimword 64)with 18446744073709551616;lia.
- destruct(new_message_heap_prefix s t ret C Run)as(m & P & _ & Keep);exists m;split;[exact P|intros Lim;apply Keep].
change(w2n heap_limit)with 2952790016 in Lim;change(dimword 64)with 18446744073709551616;lia.
Qed.

Lemma factory_returns {F}(s t:state 64 F) f args b ls rt r:
code s=guest_table ->List.In f factory_names ->Qz81.entry_call s f args b ls rt ->
evaluate(b,set_locals ls(dec_clock s))=(r,t) ->finish_or_error r ->exists v,r=Some(panSem.Return v).
Proof.
intros C In Enter Run Flow.
destruct r as[[| | | |v|tag err|ev]|];try contradiction;[eauto|].
change(tag=strlit "EvmErr")in Flow;subst tag.
destruct checked_factory_family as(Closed & Roots).
pose proof(proj1(forallb_forall _ _) Roots f In)as Member.
pose proof(excluded_body _ _ Closed s f args b ls rt C Enter Member)as Good.
exfalso;exact(closed_exception_free _ _ Closed (b,set_locals ls(dec_clock s)) C Good err t Run).
Qed.

Section Factories.
Context {F:Type}.
Variables (start:state 64 F)(lower:N)(bo arr pl rows n bs:word 64)(cells:word 64->Prop).
Hypothesis Cells:exists c,cells c.
Hypothesis Ms:mapped start.
Local Abbreviation inv:=(fun s:state 64 F=>transaction_request_invariant bo arr pl rows n bs cells s).
Local Abbreviation pinv:=(prefix_inv start bo arr pl rows n bs cells).







Definition allocator_site f:=bool_decide(f=strlit "alloc") || bool_decide(f=strlit "htab_new") || bool_decide(f=strlit "te_new") || bool_decide(f=strlit "msg_new").



(* Global assignments to names outside the heap pointer and the catalog globals. *)





Local Abbreviation sites:=(spine_sites prefix_leaf process_message_binding(transaction_after_fresh false)).






(* ordinary_request_prefix with the allocator sites (alloc, htab_new, te_new, msg_new) and the global
   assignment (bal_index) discharged: what remains are the stores and the non-allocator writers. *)


End Factories.
End Qz19be.

Module Qz19bf.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz1e Qz81 Qz5 Qz3 Qz1 Qz18 Qz2ac Qze3 Qz450 Qz23 Qz44a Qze1 Qz5d5 Qzc14 Qz31b Qz173 Qzcc3 Qz1c2 Qzd1d Qzd1b Qz8c7 Qz1393 Qz1611 Qz1613 Qzd50 Qzd4 Qz159 Qz4f Qz8f5 Qz318.
Import Qz383 Qz54 Qz1392 Qz1614 Qz109c.
Import Qz13a3 Qz1615 Qzd68 Qzd64 Qz8b7 Qz118b Qze0 Qz175 Qzf7 Qzd7f Qz679 Qz67 Qz174 Qze7 Qz382 Qz1c6 Qz8b8 Qz5ff.
Import Qz1626 Qz2e9 Qzfc Qz5fa.
Import extra.
Import Qz55 Qz473 Qz477 Qz478.
Import Qzdf Qz42.
Import Qz479.
Import Qz164a Qz161e.
Import Qzdfe.
Import Qzddd Qzd65.
Import Qz899.
Import Qz150.
Import Qz1da Qz3b5.
Import Qz8f2.
Import Qz957.
Import Qzaff Qz4a Qzb00 Qzaea.
Import Qz5bf Qz17c Qz3ad Qz5c0 Qz317 Qz600 Qz3b3 Qz3ab Qz333 Qz3ac ProtectedGlobal Qz6ac Qz628.
Import Qz6ad Qz876 Qz877 Qz32b Qz330 Qz88f Qz8f Qz7 Qz8c.
Import Qz4ff Qz32a Qz890 Qz8b9 Qz8d0 Qz4a6 Qz4a5 Qz4f9 Qz3b8 Qz31e Qz2db.
Import Qz453 Qz8d4 Qz6aa Qz6a4 Qz6a6 Qz6a5 Qz184 Qz64a Qz874.
Import Qz8cb Qz8dd Qz676.
Import Qz8de.
Import lemmas.
Import Qz8ec Qz44f Qz8eb.
Import Qz8f3 Qz8ea Qz8e6 Qz7c5 Qz8f4 Qz362 Qz883 Qze6.
Import Qz8fd Qz8fe Qz8ff Qz908 Qz8f6.
Import Qzae4 Qzae5.
Import Qzb01 Qzae6.
Import Qzb02 Qzb03 Qzb1d Qzb5f Qzb9c Qzb1e Qzb5c Qzb5b Qz82c.
Import Qzb9d Qzba0.
Import Qzc4a Qzc53 Qzc54.
Import Qz63 Qzc55 Qzc7f Qzc80 Qzc75 Qzc49.
Import Qzc81 Qzc87 Qzc85 Qzc88 Qz624.
Import Qzcab Qzcac Qzc77 Qzc63 Qzc60 Qz4fa.
Import Qzcad.
Import Qzcb0 Qzcaf Qz1c3 Qzcb3 Qzcb8.
Import Qzcb9 Qzd1f Qzd20 Qzd21 Qzd22 Qzd23.
Import Qzd45 Qzd43 Qzd41 Qzd46.
Import Qzd57 Qzd58 Qzcc1 Qzcc2.
Import Qzc0b.
Import Qzd59 Qzc0c Qzc08 Qzcca Qzcb7 Qzd5a Qzd4f Qzd52.
Import Qzc09 Qz8c5 Qzd5b Qz5ad Qzc06.
Import Qz663 Qzc07 Qz662 Qz670.
Import Qzd5e Qzd5d Qzd5f Qz8c3.
Import Qzd60 Qzd6f Qz6a8.
Import Qzd71.
Import Qz906 Qzef Qzddf Qz8c4 Qz8cc Qz8db Qz8be Qzce6.
Import Qzde0 Qza9f Qzcda Qz8d7.
Import Qzde1 Qzde5 Qzddb Qzde6.
Import Qzde7 Qzde8 Qzde9 Qzdeb Qzdec Qzdf1 Qz3b7.
Import Qzdbd Qzdbf Qzdf8 Qzdfb Qzdfc Qzd75 Qz3b1.
Import Qze12 Qze16 Qz3b4 Qz8af Qz8b2 Qzdbe.
Import Qze17 Qze18 Qzdc6 Qze01 Qz36d Qzdc8 Qz621 Qz3d2.
Import Qze04.
Import Qze42 Qze11 Qze44 Qz4e8 Qzd0e Qzdf7.
Import Qze47 Qze48 Qz36e Qze50 Qz2b5 Qz8b1.
Import Qze59.
Import Qz1988 Qz198b Qz12c1 Qz127b.
Import Qz13c1 Qz1987 Qz18a3 Qze6f Qzd0b Qz60f.
Import Qz198a.
Import Qz13cd.
Import Qze5a.
Import Qz198c.
Import Qz18a2 Qze93.
Import Qz198d Qz12d2.
Import Qz198e.
Import Qzde Qz301.
Import Qzdff.

Import Qzdc9 Qze06.

Import Qze5c Qze5d Qze5b Qz321 Qzabc Qzd78 Qze64.
Import Qzf0b.
Import Qzf43 Qz198f Qzf02 Qz2c2 Qz3de.
Import Qz1990 Qz12d5.
Import Qz1991 Qzfb0.
Import Qz172d.
Import option.
Import Qzc Qz10 Qz11 Qz1d2.
Import Qz378 Qz17a Qz17b.
Import Qz13a1 Qzd66 Qzd62 Qz13b0 Qz1397 Qz4a2 Qzbfc Qz118e.
Import Qz13ac.
Import Qz16b3 Qz1993 Qz19a0.
Import Qz19a1 Qzd61 Qz158.
Import Qz19a2.
Import Qz1010 Qz51 Qz328 Qz8b0 Qz150f Qz50.
Import asm.
Import list.
Import alist.
Import Qzc0d Qz1218 Qz150a Qz3dd Qze63 Qz2ee Qz8b4 Qz3c9 Qz3db Qz3c8 Qzf69 Qz1d3.
Import Qz19a5 Qze96.
Import Qzebc Qzeed Qzef0 Qz11ab Qz16fc Qz19a6.
Import Qz1857 Qz19a7 Qz19ab.

Import Qz19ac.
Import Qz1764.
Import Qz776 Qz8ae.
Import Qz19ad.
Import Qz1426.
Import Qz31f Qz326.
Import Qz327.
Import Qz329 Qz2ea.
Import Qz3b6.
Import Qz3b9 Qz68 Qz3ba Qz9f Qz3bc Qz4a0 Qz9d Qz2e8.
Import Qz4a1 Qza1 Qzf5 Qzd0.
Import Qz74 Qz376 Qz385 Qz384.
Import Qz4a8.
Import Qz4b7.
Import Qzacc.
Import Qzacd Qz677 Qz631.
Import Qzace.

Import Qz1732 Qz8ad Qz6f8.
Import Qz1733.

Import Qz40 Qz64 Qz4d Qz73 Qz1c5 Qz9e.
Import Qz380.
Import Qz381 Qz2e0.
Import Qz3af.
Import Qz3b0 Qz56.
Import Qz320 Qzc3.
Import Qz3b2 Qzf0.
Import Qz894.
Import Qz771 Qz89b Qz897 Qz3da Qz49e Qz896 Qz3dc.
Import Qz2c4.
Import Qz6f5 Qzdbc Qzd7b.
Import Qze13.
Import Qz14a.
Import Qz1c7 Qz2c9.
Import Qzf54 Qze14.

Import Qzf6.
Import Qz19ae.
Import Qzd76.
Import Qz5c Qz2b.
Import Qz194 Qz80 Qzc7.
Import Qz4a7.
Import Qz8da Qz8bc.
Import Qz8cf Qz8e0 Qz770.
Import Qzdfd Qz8dc Qzdc4 Qzdc5.
Import Qzac9 Qz8e5.
Import Qzdc3.
Import Qzf0c Qz89a.

Import Qzcc4.
Import Qzbfd Qzcbc.
Import Qzaa1 Qzccb.
Import Qz895.
Import Qzccf Qzccc.
Import Qz19af Qzce5 Qzcec Qz19b0 Qz19b1 Qz19b2 Qzcdf.
Import Qzc84 Qz625.
Import Qzcc7 Qzcc6 Qz5bd Qzc74.
Import Qzcc9 Qz8e9 Qz8e8 Qzab6.
Import Qzce7.
Import Qz19b3.
Import Qz19b4.
Import Qze15.
Import Qz4fd Qz1c Qz9a.
Import Qz891 Qz893 Qz892.
Import Qz62d Qz602 Qz630.
Import Qz5f9.
Import ffi.
Import Qz323.
Import Qzd77 Qzdf9.
Import Qzdfa.
Import Qz8c6 Qz8c9 Qz8ca.
Import Qz66f.
Import Qza9d.
Import Qza9e.
Import Qzaa0.
Import Qz8d8 Qz8d6.
Import Qzab8 Qz8ce.
Import Qzaca Qzacb Qz785.
Import Qz4f8 Qz7ce Qz170 Qzab7.
Import Qz61c Qz5ba.
Import Qzad1.
Import Qzccd Qzcbb.
Import Qzdea.
Import Qz97b.
Import Qz87 Qz4e Qz2ef Qz334 Qz76.

Import Qz335 Qz88 Qz11c Qz7b.
Import Qz336 Qz337 Qz369 Qz7e Qz2d7 Qz2b0 Qz7c Qz2b1 Qz207 Qz7f.
Import Qz365.
Import Qz393.
Import Qz35d Qz364 Qz65 Qz2.
Import Qz394.
Import Qz395 Qz396.
Import Qz82 Qz26 Qz398 Qz38b Qz30a.
Import Qz399 Qz79.
Import Qz39a Qz39c Qz39b Qz39d Qz39e.
Import Qz39f.
Import Qz3a0 Qz3a1 Qz3a2.
Import Qz3a3.
Import Qz3a4 Qz3a5 Qz35c.
Import Qz3a6 Qz3a9 Qz93.
Import Qz3e9 Qz3e8 Qz3ea Qz3eb Qz30f Qz309.
Import Qz3ec Qz443 Qz446 Qz447.
Import Qz448 Qz449 Qz411 Qz440.
Import Qz44e Qz41a Qz44d Qz44b.
Import Qz2f0 Qz2f1.
Import Qz332 Qz2f2 Qz319.
Import Qz455 Qz454.
Import Qz31a Qz31c Qz31d.
Import Qz601 Qz607 Qz5be Qz606 Qz5bc.
Import Qz608.
Import Qz609 Qz623.

Import Qz4f6 Qz197 Qz389.
Import Qz4f7 Qz19b Qz75 Qz90.
Import Qz199 Qz19d Qz37f.
Import Qz4fb Qz4fc Qz415.
Import Qz4fe.

Import Qzce0.
Import Qzcbf.
Import Qzce1.
Import Qz154 Qz629.
Import Qz62f.

Import Qz632 Qz645 Qz646 Qz640 Qz5ae Qz189 Qz16b.
Import Qz647 Qz649 Qz648.
Import Qz50e.
Import Qz5af Qz54b.
Import Qz64b Qz64c.
Import Qz5b9.
Import Qz64d Qz515 Qz5b7.
Import Qz653 Qz652.
Import Qz654 Qz659.
Import Qz65a Qz672.
Import Qz673 Qz153.
Import Qz674 Qz14e Qz521 Qz151 Qz527 Qz560 Qz585 Qz549 Qz535 Qz581 Qz51e.
Import Qz675 Qz8bf Qz690.
Import Qz66e Qz671.
Import Qz8c0.

Import Qz693.


Import Qz8c2.
Import Qzd5c.
Import Qz19b6 Qz19b5.
Import Qzd63.
Import Qzdda Qzcee Qzd14 Qzd13.
Import Qzcba Qzcbd.
Import Qzcbe.

Import Qz176d.
Import Qz19b7.

Import Qze97 Qzf19 Qz6fe Qzcfc.
Import Qzc72.
Import Qz19b8.
Import Qz10e0 Qz10e2 Qz10e1 Qz107e.

Import Qz111f Qz114b Qz114a Qz1180 Qz1390 Qz1391 Qz10e3 Qzc65 Qzc70 Qz5f7 Qze78 Qzce2 Qzc01 Qzcd7.
Import Qz116d Qzd54 Qz1147.
Import Qz10e9.
Import Qz19b9.

Import Qz87a.
Import Qz10e4 Qzed2.
Import Qz19bb.


Import Qz2da.
Import Qz2dc Qz2dd.
Import Qz2de.
Import Qz2f3.
Import Qz313 Qz314 Qz315.
Import Qz316.
Import Qz35.
Import Qz3e5.
Import Qz3e6 Qz2c5.
Import Qz3e7 Qz461.
Import Qz325.
Import Qz462 Qz148 Qzf2 Qz16f.
Import Qz463 Qz465.
Import Qz466 Qz468 Qz467.
Import Qz1b4 Qz1b3 Qz3e1.
Import Qz469 Qz46d.
Import Qz1b0 Qz471 Qz472 Qz46f Qz46c Qz1a9.

Import Qz2c Qz3e4.
Import Qz474.
Import Qz475 Qz476.

Import Qz38e Qz392 Qz959 Qz388 Qz2b6.
Import Qz95a Qz95b Qz95e.
Import Qzd47 Qzaf0 Qzcd1 Qzc02.
Import Qzd48 Qzd4b Qzd19 Qzd1e Qz8bd Qzcea Qzcd0 Qzd4e.
Import Qzc05.
Import Qz19bd Qz19be Qz161e Qz1643 Qzcae Qz10cb Qz17c Qz1393 Qz479 Qzfc Qze0 Qz19bc Qz4f5 Qz60c Qz615 Qz5f3 Qz478 Qz109c Qz1623.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.

(* The ordinary prefix re-rooted at the state m after state_fresh_tx, with an invariant that freezes the protected
   catalog words of m. Words of allocations made after m lie at or above the heap pointer h0 of m, so they never
   meet those words, whatever allocations intervene. *)
Section Frozen.
Context {F:Type}.
Variables (bo arr pl rows n bs:word 64)(cells:word 64->Prop)(m:state 64 F)(h0:word 64).
Local Abbreviation inv:=(fun s:state 64 F=>transaction_request_invariant bo arr pl rows n bs cells s).
Definition frozen_core(t:state 64 F):=
mapped t /\be t=be m /\(exists top,heap_ptr_at t top /\w2n h0<=w2n top<=w2n heap_limit) /\
(forall c a,cells c ->catalog_read_word m h0 bs pl rows n bo arr c a ->memory t a=memory m a) /\
(forall k,List.In k decoder_catalog_globals ->FLOOKUP(globals t)k=FLOOKUP(globals m)k).
Definition frozen(t:state 64 F):=exists x,memory_globals x=memory_globals t /\frozen_core x.
Lemma frozen_same s t:memory_globals t=memory_globals s ->frozen s ->frozen t.
Proof. intros E(x & Ex & Cx);exists x;split;[exact(eq_trans Ex(eq_sym E))|exact Cx]. Qed.
Lemma frozen_frame s t:state_frame t=state_frame s ->frozen s ->frozen t.
Proof.
intros E;apply frozen_same.
unfold memory_globals;rewrite(f_equal(@memory _ _)E:memory t=memory s),(f_equal(@globals _ _)E:globals t=globals s);reflexivity.
Qed.
Lemma frozen_core_at t:mapped t ->be t=be m ->frozen t ->frozen_core t.
Proof.
intros Mt Bt(x & E & (Mx & Bx & (top & Top & Span) & Reads & Keys)).
assert(Me:memory t=memory x)by exact(f_equal fst(eq_sym E)).
assert(Ge:globals t=globals x)by exact(f_equal snd(eq_sym E)).
split;[exact Mt|split;[exact Bt|split;[exists top;split;[unfold heap_ptr_at;rewrite Ge;exact Top|exact Span]|split]]].
- intros c a Hc R;rewrite Me;exact(Reads c a Hc R).
- intros k In;rewrite Ge;exact(Keys k In).
Qed.
Lemma frozen_of_core t:frozen_core t ->frozen t.
Proof. intros C;exists t;split;[reflexivity|exact C]. Qed.

Hypothesis Cells:exists c,cells c.
Hypothesis Mm:mapped m.
Hypothesis Im:inv m.
Hypothesis H0:heap_ptr_at m h0.

Lemma frozen_inv t:mapped t ->be t=be m ->frozen t ->inv t.
Proof.
intros Mt Bt Ft;destruct(frozen_core_at t Mt Bt Ft)as(_ & _ & (top & Top & Lo & Hi) & Reads & Keys).
destruct Im as(Out & All);destruct Cells as(c0 & C0).
assert(Dt:memaddrs t=memaddrs m)by(rewrite(proj2 Mt),(proj2 Mm);reflexivity).
assert(Cat:forall c,cells c ->prior_withdrawal_catalog t bo arr pl rows n bs c).
{ intros c Hc;apply(catalog_read_word_frame m t h0 top bs pl rows n bo arr c Mm H0 Top(conj Lo Hi)Dt Bt);
[exact(fun a R=>Reads c a Hc R)|exact Keys|exact(All c Hc)]. }
split;[|exact Cat].
apply(prefix_catalog_output t bo arr pl rows n bs c0 _(Cat c0 C0)).
unfold gas_cell;rewrite(Reads c0(bo+n2w 64)%w C0 ltac:(apply read_output;right;reflexivity)).
exact(prefix_output_count m bo arr _ Out).
Qed.

Lemma frozen_below c a:cells c ->catalog_read_word m h0 bs pl rows n bo arr c a ->w2n a+8<=w2n h0.
Proof. intros Hc;exact(catalog_read_word_below m h0 bs pl rows n bo arr c H0(proj2 Im c Hc)a). Qed.

(* A step that keeps every word below the entry heap pointer, the catalog globals and the heap range. *)
Lemma frozen_step u t hu:frozen_core u ->heap_ptr_at u hu ->mapped t ->be t=be m ->
(exists top,heap_ptr_at t top /\w2n hu<=w2n top<=w2n heap_limit) ->
(forall a,w2n a+8<=w2n hu ->memory t a=memory u a) ->
(forall k,List.In k decoder_catalog_globals ->FLOOKUP(globals t)k=FLOOKUP(globals u)k) ->frozen_core t.
Proof.
intros(_ & _ & (top & Top & Lo & _) & Reads & Keys)Hu Mt Bt(top' & Top' & Lo' & Hi')Low K.
unfold heap_ptr_at in Top,Hu;rewrite Hu in Top;injection Top as <-.
split;[exact Mt|split;[exact Bt|split;[exists top';split;[exact Top'|lia]|split]]].
- intros c a Hc R;rewrite(Low a ltac:(pose proof(frozen_below c a Hc R);lia));exact(Reads c a Hc R).
- intros k In;rewrite(K k In);exact(Keys k In).
Qed.
(* A step that keeps the globals and every word below h0 (for instance a store at or above h0). *)
Lemma frozen_step_low u t:frozen_core u ->mapped t ->be t=be m ->globals t=globals u ->
(forall a,w2n a<w2n h0 ->memory t a=memory u a) ->frozen_core t.
Proof.
intros(_ & _ & (top & Top & Span) & Reads & Keys)Mt Bt G Low.
split;[exact Mt|split;[exact Bt|split;[exists top;split;[unfold heap_ptr_at;rewrite G;exact Top|exact Span]|split]]].
- intros c a Hc R;rewrite(Low a ltac:(pose proof(frozen_below c a Hc R);lia));exact(Reads c a Hc R).
- intros k In;rewrite G;exact(Keys k In).
Qed.
End Frozen.

(* Effect of an allocator call: words below the entry heap pointer and the catalog globals are kept,
   and the heap pointer grows within the limit. *)
Lemma allocator_effect {F}(u t:state 64 F)f args b ls rt ret hu:
allocator_site f=true ->mapped u ->Qz81.entry_call u f args b ls rt ->
evaluate(b,set_locals ls(dec_clock u))=(Some(panSem.Return ret),t) ->heap_ptr_at u hu ->w2n hu<=w2n heap_limit ->
(exists top,heap_ptr_at t top /\w2n hu<=w2n top<=w2n heap_limit) /\
(forall a,w2n a+8<=w2n hu ->memory t a=memory u a) /\
(forall k,List.In k decoder_catalog_globals ->FLOOKUP(globals t)k=FLOOKUP(globals u)k).
Proof.
intros Af Mu Enter Run H Limit.
assert(Ff:f=strlit "alloc" \/f=strlit "htab_new" \/f=strlit "te_new" \/f=strlit "msg_new").
{ unfold allocator_site in Af;repeat rewrite Bool.orb_true_iff in Af;rewrite !bool_decide_spec in Af;tauto. }
pose proof Enter as(vs & _ & L & _).
assert(Body:exists g,(exists ps sh,FLOOKUP guest_table f=Some(ps,(function_body g,sh))) /\factory_keys_ok(function_body g)=true /\
(f=strlit "alloc" \/f=strlit "htab_new" ->exists k,f=block_factory_name k) /\
(f=strlit "te_new" \/f=strlit "msg_new" ->exists env,f=ctor_name env /\function_body g=ctor_body env)).
{ destruct Ff as[->|[->|[->| ->]]].
- exists guestFn_alloc;split;[do 2 eexists;vm_compute;reflexivity|split;[exact keys_alloc|split;[intros _;exists BlockAllocate;reflexivity|intros[E|E];discriminate E]]].
- exists guestFn_htab_new;split;[do 2 eexists;vm_compute;reflexivity|split;[exact keys_htab|split;[intros _;exists BlockHashTable;reflexivity|intros[E|E];discriminate E]]].
- exists guestFn_te_new;split;[do 2 eexists;vm_compute;reflexivity|split;[exact keys_te|split;[intros[E|E];discriminate E|intros _;exists true;split;reflexivity]]].
- exists guestFn_msg_new;split;[do 2 eexists;vm_compute;reflexivity|split;[exact keys_msg|split;[intros[E|E];discriminate E|intros _;exists false;split;reflexivity]]]. }
destruct Body as(g & (ps & sh & Fn) & Kg & Blk & Ctor).
assert(Eb:b=function_body g)by exact(mapped_body _ _ _ _ _ _ _ _ _(proj1 Mu)Fn L).
assert(Keys:forall k0,List.In k0 decoder_catalog_globals ->FLOOKUP(globals t)k0=FLOOKUP(globals u)k0).
{ intros k0 In;rewrite Eb in Run;unfold factory_keys_ok in Kg;rewrite List.forallb_forall in Kg;specialize(Kg k0 In);
apply Bool.andb_true_iff in Kg as(Cl & Sf).
exact(run_keeps_key _ _ Cl(function_body g,set_locals ls(dec_clock u))(proj1 Mu)Sf _ _ Run). }
split;[|split;[|exact Keys]].
- destruct Ff as[Fa|[Fa|Fc]].
+ destruct(Blk(or_introl Fa))as(k & ->).
destruct(block_factory_frame k u t args b ls rt ret(w2n hu)(sender_snapshot(fun a=>w2n a+8<=w2n hu)(memory u))Mu Enter
(ex_intro _ hu(conj H(conj(N.le_refl _)Limit)))(fun a A=>A)(fun a _=>eq_refl)Run)as(Fl & _);exact Fl.
+ destruct(Blk(or_intror Fa))as(k & ->).
destruct(block_factory_frame k u t args b ls rt ret(w2n hu)(sender_snapshot(fun a=>w2n a+8<=w2n hu)(memory u))Mu Enter
(ex_intro _ hu(conj H(conj(N.le_refl _)Limit)))(fun a A=>A)(fun a _=>eq_refl)Run)as(Fl & _);exact Fl.
+ destruct(Ctor Fc)as(env & -> & _).
assert(Floor:ctor_floor(ctor_name env)=true)by(destruct env;vm_compute;reflexivity).
pose proof L as L';rewrite(proj1 Mu)in L'.
exact(ctor_floor_sound(w2n hu)(ctor_name env)Floor vs b ls rt L'(dec_clock u)t ret Mu
(ex_intro _ hu(conj H(conj(N.le_refl _)Limit)))Run).
- destruct Ff as[Fa|[Fa|Fc]].
+ destruct(Blk(or_introl Fa))as(k & ->).
destruct(block_factory_frame k u t args b ls rt ret(w2n hu)(sender_snapshot(fun a=>w2n a+8<=w2n hu)(memory u))Mu Enter
(ex_intro _ hu(conj H(conj(N.le_refl _)Limit)))(fun a A=>A)(fun a _=>eq_refl)Run)as(_ & Kept).
intros a Lo;exact(Kept a Lo).
+ destruct(Blk(or_intror Fa))as(k & ->).
destruct(block_factory_frame k u t args b ls rt ret(w2n hu)(sender_snapshot(fun a=>w2n a+8<=w2n hu)(memory u))Mu Enter
(ex_intro _ hu(conj H(conj(N.le_refl _)Limit)))(fun a A=>A)(fun a _=>eq_refl)Run)as(_ & Kept).
intros a Lo;exact(Kept a Lo).
+ destruct(Ctor Fc)as(env & _ & Eg);rewrite Eb,Eg in Run.
destruct(ctor_heap_prefix env(set_locals ls(dec_clock u))t ret(proj1 Mu)Run)as(p & P & Keep).
assert(Hs:heap_ptr_at(set_locals ls(dec_clock u))hu)by exact H.
unfold heap_ptr_at in P,Hs;rewrite Hs in P;injection P as <-.
intros a Lo;exact(Keep Limit a Lo).
Qed.

Local Abbreviation full:=(transaction_after_fresh false).
(* the transaction body cut at invoke_message: reached states from it never enter process_message_call *)
Local Abbreviation body:=(before_mark process_message_binding(transaction_after_fresh false)).
Local Abbreviation sites:=(spine_sites prefix_leaf process_message_binding body).





(* path_preserves for the cut body: the caller path runs over the full body, the spine over the cut one. *)
Section CutSpine.
Context {F:Type}(root:prog 64)(start:state 64 F)(P:state 64 F->Prop).
Hypothesis frame:forall s t,state_frame t=state_frame s ->P s ->P t.
Variable target:prog 64.


End CutSpine.

Section Sites.
Context {F:Type}.
Variables (bo arr pl rows n bs:word 64)(cells:word 64->Prop)(m:state 64 F)(h0:word 64).
Hypothesis Mm:mapped m.
Hypothesis Im:transaction_request_invariant bo arr pl rows n bs cells m.
Hypothesis H0:heap_ptr_at m h0.
Local Abbreviation P:=(frozen bo arr pl rows n bs cells m h0).






End Sites.

(* ordinary_request_prefix from frozen site obligations, rooted at the cut body and the state after state_fresh_tx. *)
End Qz19bf.

Module Qz19c0.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz1e Qz81 Qz5 Qz3 Qz1 Qz18 Qz2ac Qze3 Qz450 Qz23 Qz44a Qze1 Qz5d5 Qzc14 Qz31b Qz173 Qzcc3 Qz1c2 Qzd1d Qzd1b Qz8c7 Qz1393 Qz1611 Qz1613 Qzd50 Qzd4 Qz159 Qz4f Qz8f5 Qz318.
Import Qz383 Qz54 Qz1392 Qz1614 Qz109c.
Import Qz13a3 Qz1615 Qzd68 Qzd64 Qz8b7 Qz118b Qze0 Qz175 Qzf7 Qzd7f Qz679 Qz67 Qz174 Qze7 Qz382 Qz1c6 Qz8b8 Qz5ff.
Import Qz1626 Qz2e9 Qzfc Qz5fa.
Import extra.
Import Qz55 Qz473 Qz477 Qz478.
Import Qzdf Qz42.
Import Qz479.
Import Qz164a Qz161e.
Import Qzdfe.
Import Qzddd Qzd65.
Import Qz899.
Import Qz150.
Import Qz1da Qz3b5.
Import Qz8f2.
Import Qz957.
Import Qzaff Qz4a Qzb00 Qzaea.
Import Qz5bf Qz17c Qz3ad Qz5c0 Qz317 Qz600 Qz3b3 Qz3ab Qz333 Qz3ac ProtectedGlobal Qz6ac Qz628.
Import Qz6ad Qz876 Qz877 Qz32b Qz330 Qz88f Qz8f Qz7 Qz8c.
Import Qz4ff Qz32a Qz890 Qz8b9 Qz8d0 Qz4a6 Qz4a5 Qz4f9 Qz3b8 Qz31e Qz2db.
Import Qz453 Qz8d4 Qz6aa Qz6a4 Qz6a6 Qz6a5 Qz184 Qz64a Qz874.
Import Qz8cb Qz8dd Qz676.
Import Qz8de.
Import lemmas.
Import Qz8ec Qz44f Qz8eb.
Import Qz8f3 Qz8ea Qz8e6 Qz7c5 Qz8f4 Qz362 Qz883 Qze6.
Import Qz8fd Qz8fe Qz8ff Qz908 Qz8f6.
Import Qzae4 Qzae5.
Import Qzb01 Qzae6.
Import Qzb02 Qzb03 Qzb1d Qzb5f Qzb9c Qzb1e Qzb5c Qzb5b Qz82c.
Import Qzb9d Qzba0.
Import Qzc4a Qzc53 Qzc54.
Import Qz63 Qzc55 Qzc7f Qzc80 Qzc75 Qzc49.
Import Qzc81 Qzc87 Qzc85 Qzc88 Qz624.
Import Qzcab Qzcac Qzc77 Qzc63 Qzc60 Qz4fa.
Import Qzcad.
Import Qzcb0 Qzcaf Qz1c3 Qzcb3 Qzcb8.
Import Qzcb9 Qzd1f Qzd20 Qzd21 Qzd22 Qzd23.
Import Qzd45 Qzd43 Qzd41 Qzd46.
Import Qzd57 Qzd58 Qzcc1 Qzcc2.
Import Qzc0b.
Import Qzd59 Qzc0c Qzc08 Qzcca Qzcb7 Qzd5a Qzd4f Qzd52.
Import Qzc09 Qz8c5 Qzd5b Qz5ad Qzc06.
Import Qz663 Qzc07 Qz662 Qz670.
Import Qzd5e Qzd5d Qzd5f Qz8c3.
Import Qzd60 Qzd6f Qz6a8.
Import Qzd71.
Import Qz906 Qzef Qzddf Qz8c4 Qz8cc Qz8db Qz8be Qzce6.
Import Qzde0 Qza9f Qzcda Qz8d7.
Import Qzde1 Qzde5 Qzddb Qzde6.
Import Qzde7 Qzde8 Qzde9 Qzdeb Qzdec Qzdf1 Qz3b7.
Import Qzdbd Qzdbf Qzdf8 Qzdfb Qzdfc Qzd75 Qz3b1.
Import Qze12 Qze16 Qz3b4 Qz8af Qz8b2 Qzdbe.
Import Qze17 Qze18 Qzdc6 Qze01 Qz36d Qzdc8 Qz621 Qz3d2.
Import Qze04.
Import Qze42 Qze11 Qze44 Qz4e8 Qzd0e Qzdf7.
Import Qze47 Qze48 Qz36e Qze50 Qz2b5 Qz8b1.
Import Qze59.
Import Qz1988 Qz198b Qz12c1 Qz127b.
Import Qz13c1 Qz1987 Qz18a3 Qze6f Qzd0b Qz60f.
Import Qz198a.
Import Qz13cd.
Import Qze5a.
Import Qz198c.
Import Qz18a2 Qze93.
Import Qz198d Qz12d2.
Import Qz198e.
Import Qzde Qz301.
Import Qzdff.

Import Qzdc9 Qze06.

Import Qze5c Qze5d Qze5b Qz321 Qzabc Qzd78 Qze64.
Import Qzf0b.
Import Qzf43 Qz198f Qzf02 Qz2c2 Qz3de.
Import Qz1990 Qz12d5.
Import Qz1991 Qzfb0.
Import Qz172d.
Import option.
Import Qzc Qz10 Qz11 Qz1d2.
Import Qz378 Qz17a Qz17b.
Import Qz13a1 Qzd66 Qzd62 Qz13b0 Qz1397 Qz4a2 Qzbfc Qz118e.
Import Qz13ac.
Import Qz16b3 Qz1993 Qz19a0.
Import Qz19a1 Qzd61 Qz158.
Import Qz19a2.
Import Qz1010 Qz51 Qz328 Qz8b0 Qz150f Qz50.
Import asm.
Import list.
Import alist.
Import Qzc0d Qz1218 Qz150a Qz3dd Qze63 Qz2ee Qz8b4 Qz3c9 Qz3db Qz3c8 Qzf69 Qz1d3.
Import Qz19a5 Qze96.
Import Qzebc Qzeed Qzef0 Qz11ab Qz16fc Qz19a6.
Import Qz1857 Qz19a7 Qz19ab.

Import Qz19ac.
Import Qz1764.
Import Qz776 Qz8ae.
Import Qz19ad.
Import Qz1426.
Import Qz31f Qz326.
Import Qz327.
Import Qz329 Qz2ea.
Import Qz3b6.
Import Qz3b9 Qz68 Qz3ba Qz9f Qz3bc Qz4a0 Qz9d Qz2e8.
Import Qz4a1 Qza1 Qzf5 Qzd0.
Import Qz74 Qz376 Qz385 Qz384.
Import Qz4a8.
Import Qz4b7.
Import Qzacc.
Import Qzacd Qz677 Qz631.
Import Qzace.

Import Qz1732 Qz8ad Qz6f8.
Import Qz1733.

Import Qz40 Qz64 Qz4d Qz73 Qz1c5 Qz9e.
Import Qz380.
Import Qz381 Qz2e0.
Import Qz3af.
Import Qz3b0 Qz56.
Import Qz320 Qzc3.
Import Qz3b2 Qzf0.
Import Qz894.
Import Qz771 Qz89b Qz897 Qz3da Qz49e Qz896 Qz3dc.
Import Qz2c4.
Import Qz6f5 Qzdbc Qzd7b.
Import Qze13.
Import Qz14a.
Import Qz1c7 Qz2c9.
Import Qzf54 Qze14.

Import Qzf6.
Import Qz19ae.
Import Qzd76.
Import Qz5c Qz2b.
Import Qz194 Qz80 Qzc7.
Import Qz4a7.
Import Qz8da Qz8bc.
Import Qz8cf Qz8e0 Qz770.
Import Qzdfd Qz8dc Qzdc4 Qzdc5.
Import Qzac9 Qz8e5.
Import Qzdc3.
Import Qzf0c Qz89a.

Import Qzcc4.
Import Qzbfd Qzcbc.
Import Qzaa1 Qzccb.
Import Qz895.
Import Qzccf Qzccc.
Import Qz19af Qzce5 Qzcec Qz19b0 Qz19b1 Qz19b2 Qzcdf.
Import Qzc84 Qz625.
Import Qzcc7 Qzcc6 Qz5bd Qzc74.
Import Qzcc9 Qz8e9 Qz8e8 Qzab6.
Import Qzce7.
Import Qz19b3.
Import Qz19b4.
Import Qze15.
Import Qz4fd Qz1c Qz9a.
Import Qz891 Qz893 Qz892.
Import Qz62d Qz602 Qz630.
Import Qz5f9.
Import ffi.
Import Qz323.
Import Qzd77 Qzdf9.
Import Qzdfa.
Import Qz8c6 Qz8c9 Qz8ca.
Import Qz66f.
Import Qza9d.
Import Qza9e.
Import Qzaa0.
Import Qz8d8 Qz8d6.
Import Qzab8 Qz8ce.
Import Qzaca Qzacb Qz785.
Import Qz4f8 Qz7ce Qzab7.
Import Qz61c Qz5ba.
Import Qzad1.
Import Qzccd Qzcbb.
Import Qzdea.
Import Qz97b.
Import Qz87 Qz4e Qz334 Qz76.

Import Qz335 Qz88 Qz11c Qz7b.
Import Qz336 Qz337 Qz369 Qz7e Qz2d7 Qz2b0 Qz7c Qz2b1 Qz207 Qz7f.
Import Qz365.
Import Qz393.
Import Qz35d Qz364 Qz65 Qz2.
Import Qz394.
Import Qz395 Qz396.
Import Qz82 Qz26 Qz398 Qz38b Qz30a.
Import Qz399 Qz79.
Import Qz39a Qz39c Qz39b Qz39d Qz39e.
Import Qz39f.
Import Qz3a0 Qz3a1 Qz3a2.
Import Qz3a3.
Import Qz3a4 Qz3a5 Qz35c.
Import Qz3a6 Qz3a9 Qz93.
Import Qz3e9 Qz3e8 Qz3ea Qz3eb Qz30f Qz309.
Import Qz3ec Qz443 Qz446 Qz447.
Import Qz448 Qz449 Qz411 Qz440.
Import Qz44e Qz41a Qz44d Qz44b.
Import Qz2f0 Qz2f1.
Import Qz332 Qz2f2 Qz319.
Import Qz455 Qz454.
Import Qz31a Qz31c Qz31d.
Import Qz601 Qz607 Qz5be Qz606 Qz5bc.
Import Qz608.
Import Qz609 Qz623.

Import Qz4f6 Qz197 Qz389.
Import Qz4f7 Qz19b Qz75 Qz90.
Import Qz199 Qz19d Qz37f.
Import Qz4fb Qz4fc Qz415.
Import Qz4fe.

Import Qzce0.
Import Qzcbf.
Import Qzce1.
Import Qz154 Qz629.
Import Qz62f.

Import Qz632 Qz645 Qz646 Qz640 Qz5ae Qz189 Qz16b.
Import Qz647 Qz649 Qz648.
Import Qz50e.
Import Qz5af Qz54b.
Import Qz64b Qz64c.
Import Qz5b9.
Import Qz64d Qz515 Qz5b7.
Import Qz653 Qz652.
Import Qz654 Qz659.
Import Qz65a Qz672.
Import Qz673 Qz153.
Import Qz674 Qz14e Qz521 Qz151 Qz527 Qz560 Qz585 Qz549 Qz535 Qz581 Qz51e.
Import Qz675 Qz8bf Qz690.
Import Qz66e Qz671.
Import Qz8c0.

Import Qz693.


Import Qz8c2.
Import Qzd5c.
Import Qz19b6 Qz19b5.
Import Qzd63.
Import Qzdda Qzcee Qzd14 Qzd13.
Import Qzcba Qzcbd.
Import Qzcbe.

Import Qz176d.
Import Qz19b7.

Import Qze97 Qzf19 Qz6fe Qzcfc.
Import Qzc72.
Import Qz19b8.
Import Qz10e0 Qz10e2 Qz10e1 Qz107e.

Import Qz111f Qz114b Qz114a Qz1180 Qz1390 Qz1391 Qz10e3 Qzc65 Qzc70 Qz5f7 Qze78 Qzce2 Qzc01 Qzcd7.
Import Qz116d Qzd54 Qz1147.
Import Qz10e9.
Import Qz19b9.

Import Qz87a.
Import Qz10e4 Qzed2.
Import Qz19bb.
Import Qz5f3.

Import Qz2da.
Import Qz2dc Qz2dd.
Import Qz2de.
Import Qz2f3.
Import Qz313 Qz314 Qz315.
Import Qz316.
Import Qz35.
Import Qz3e5.
Import Qz3e6 Qz2c5.
Import Qz3e7 Qz461.
Import Qz325.
Import Qz462 Qz148 Qzf2 Qz16f.
Import Qz463 Qz465.
Import Qz466 Qz468 Qz467.
Import Qz1b4 Qz1b3 Qz3e1.
Import Qz469 Qz46d.
Import Qz1b0 Qz471 Qz472 Qz46f Qz46c Qz1a9.

Import Qz2c Qz3e4.
Import Qz474.
Import Qz475 Qz476.

Import Qz38e Qz392 Qz959 Qz388 Qz2b6.
Import Qz95a Qz95b Qz95e.
Import Qzd47 Qzaf0 Qzcd1 Qzc02.
Import Qzd48 Qzd4b Qzd19 Qzd1e Qz8bd Qzcea Qzcd0 Qzd4e.
Import Qzc05.
Import Qz19bf Qz19bd Qz19be Qz161e Qz1643 Qz1010 Qzc14 Qz600 Qz3ad Qz3ac Qz333 Qz5bf Qz318 Qzfc Qz74 Qz170 Qz4f Qz67 Qz2ef Qzded Qz770 Qz479 Qz615 Qz60c.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.

(* Stores into fresh records of the ordinary prefix (te+off, m+off, al_addrs). A dataflow over the root activation
   tracks locals bound by te_new/msg_new/alloc, whose results are heap pointers at or above the entry heap pointer;
   callee activations never reach such a store, since the cut body calls no function that can. *)
Definition tracked_alloc f:=bool_decide(f=strlit "alloc") || bool_decide(f=strlit "te_new") || bool_decide(f=strlit "msg_new").
Definition fresh_names:=map strlit ["te";"m";"al_addrs"].
Definition fresh_target(a:exp 64):=match a with
|Op asm.Add[Var Local x;panLang.Const _]|Var Local x=>existsb(fun k=>bool_decide(x=k))fresh_names|_=>false end.
Definition fresh_mark(p:prog 64):=match p with panLang.Store a _=>fresh_target a|_=>false end.
Definition drop(y:varname)(env:list varname):=filter(neqv y)env.
Definition keep_in(p:prog 64)(env:list varname):=filter(fun k=>keeps_local k p)env.
Definition fresh_addr(env:list varname)(a:exp 64):=match a with
|Op asm.Add[Var Local x;panLang.Const c]=>existsb(fun k=>bool_decide(x=k))env && (w2n c<=?4096)
|Var Local x=>existsb(fun k=>bool_decide(x=k))env |_=>false end.
Lemma fresh_addr_inv env(a:exp 64):fresh_addr env a=true ->
(exists x,a=Var Local x /\List.In x env) \/(exists x w,a=Op asm.Add[Var Local x;panLang.Const w] /\List.In x env /\w2n w<=4096).
Proof.
unfold fresh_addr;intros H.
repeat match type of H with context[match ?x with _=>_ end]=>destruct x;try discriminate H end.
all:first[apply andb_true_iff in H as(H & Hc);apply N.leb_le in Hc;right|left].
all:apply existsb_exists in H as(k & In & E);apply bool_decide_spec in E;subst k.
all:first[do 2 eexists;split;[reflexivity|split;[exact In|exact Hc]]|eexists;split;[reflexivity|exact In]].
Qed.
Fixpoint fr(env:list varname)(p:prog 64):bool:=match p with
|Seq a b=>fr env a && fr(keep_in a env)b
|If _ a b=>fr env a && fr env b
|While _ b=>fr(keep_in b env)b
|Dec y _ _ b=>fr(drop y env)b
|DecCall y _ f _ b=>fr(if tracked_alloc f then y::drop y env else drop y env)b
|panLang.Call o _ _=>match o with Some(_,Some(_,(key,h)))=>fr(drop key env)h|_=>true end
|panLang.Store a _=>negb(fresh_target a) || fresh_addr env a
|_=>true end.
Definition fresh_ok {F} low(env:list varname)(s:state 64 F):=
forall x,List.In x env ->exists p,FLOOKUP(locals s)x=Some(ValWord p) /\low<=w2n p<=w2n heap_limit.
Lemma fresh_ok_keep {F}(s u:state 64 F)low env pr:fresh_ok low env s ->
(forall k,pr k=true ->FLOOKUP(locals u)k=FLOOKUP(locals s)k) ->fresh_ok low(filter pr env)u.
Proof. intros O K x I;apply filter_In in I as(I & Px);rewrite(K x Px);exact(O x I). Qed.
Lemma filter_idem {A}(pr:A->bool)l:filter pr(filter pr l)=filter pr l.
Proof. induction l as[|x l IH];cbn;[reflexivity|];destruct(pr x)eqn:P;cbn;[rewrite P,IH|];reflexivity||exact IH. Qed.

(* The value returned by a tracked allocator is the caller's heap pointer. *)
Lemma tracked_return {F}(s u:state 64 F)f args body ls rt val hp:code s=guest_table ->tracked_alloc f=true ->
entry_call s f args body ls rt ->evaluate(body,set_locals ls(dec_clock s))=(Some(panSem.Return val),u) ->
heap_ptr_at s hp ->val=ValWord hp.
Proof.
intros C Tf Enter Run H;pose proof Enter as(vs & _ & L & _).
assert(Hs:heap_ptr_at(set_locals ls(dec_clock s))hp)by exact H.
unfold tracked_alloc in Tf;repeat rewrite Bool.orb_true_iff in Tf;rewrite !bool_decide_spec in Tf.
destruct Tf as[[->| ->]| ->].
- pose proof L as L';rewrite C in L'.
destruct(unary_entry_value _ _ _ _ _ _ _ _ alloc_lookup_fields L')as(nv & _ & Ln & ->).
destruct(heap_alloc_return(set_locals ls(dec_clock s))u nv val C ltac:(unfold has_word;exact Ln)Run)
as(p & P & _ & _ & -> & _).
unfold heap_ptr_at in Hs;rewrite Hs in P;injection P as ->;reflexivity.
- assert(Fn:FLOOKUP guest_table(strlit "te_new")=Some([],(function_body guestFn_te_new,One)))by(vm_compute;reflexivity).
rewrite(mapped_body _ _ _ _ _ _ _ _ _ C Fn L)in Run.
destruct(new_environment_heap_prefix(set_locals ls(dec_clock s))u val C Run)as(p & P & -> & _).
unfold heap_ptr_at in P,Hs;rewrite Hs in P;injection P as ->;reflexivity.
- assert(Fn:FLOOKUP guest_table(strlit "msg_new")=Some([],(function_body guestFn_msg_new,One)))by(vm_compute;reflexivity).
rewrite(mapped_body _ _ _ _ _ _ _ _ _ C Fn L)in Run.
destruct(new_message_heap_prefix(set_locals ls(dec_clock s))u val C Run)as(p & P & -> & _).
unfold heap_ptr_at in P,Hs;rewrite Hs in P;injection P as ->;reflexivity.
Qed.

Section Tracker.
Context {F:Type}(b:prog 64)(e:state 64 F)(low:N).
Hypothesis C:code e=guest_table.
Hypothesis HA:forall y sh f args tl(s:state 64 F),lreach b e(DecCall y sh f args tl)s ->tracked_alloc f=true ->
exists hp,heap_ptr_at s hp /\low<=w2n hp<=w2n heap_limit.
Lemma fresh_step env p(s:state 64 F)q u:lreach b e p s ->fr env p=true ->fresh_ok low env s ->lchild p s q u ->
exists env',fr env' q=true /\fresh_ok low env' u.
Proof.
intros At A O L;pose proof(lreach_code b e p s C At)as Cs.
destruct L;cbn[fr]in A;repeat rewrite andb_true_iff in A.
- exists(drop x env);split;[exact A|apply(fresh_ok_keep s _ low env _ O);intros k K;apply set_var_key;exact(neqv_true x k K)].
- exists env;split;[tauto|exact O].
- exists(keep_in p env);split;[tauto|apply(fresh_ok_keep s u low env _ O)].
intros k K;exact(keeps_local_sound k(p,s)K None u H(or_introl eq_refl)).
- exists env;split;[destruct(negb _);tauto|exact O].
- exists(keep_in p env);split;[exact A|apply(fresh_ok_keep s _ low env _ O);intros k K;reflexivity].
- exists(keep_in p env);split;[cbn[fr];unfold keep_in;rewrite filter_idem;exact A|].
apply(fresh_ok_keep s u low env _ O);intros k K.
rewrite(keeps_local_sound k(p,dec_clock s)K r u H2 ltac:(destruct H3 as[-> | ->];[left|right;right];reflexivity));reflexivity.
- exists(drop key env);split;[exact A|apply(fresh_ok_keep s _ low env _ O)].
intros k K;rewrite set_var_key by exact(neqv_true key k K);reflexivity.
- exists(if tracked_alloc f then key::drop key env else drop key env);split;[exact A|].
assert(Keep:fresh_ok low(drop key env)(set_var key val(set_locals(locals s)u))).
{ apply(fresh_ok_keep s _ low env _ O);intros k K;rewrite set_var_key by exact(neqv_true key k K);reflexivity. }
destruct(tracked_alloc f)eqn:Tf;[|exact Keep].
destruct(HA key sh f args q s At Tf)as(hp & Hp & Span).
rewrite(tracked_return s u f args body ls rt val hp Cs Tf H H0 Hp)in *.
intros x[<-|I];[|exact(Keep x I)].
exists hp;split;[cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|N0];[reflexivity|contradiction N0;reflexivity]|exact Span].
Qed.
Theorem fresh_sound env q(u:state 64 F):fr env b=true ->fresh_ok low env e ->lreach b e q u ->
exists env',fr env' q=true /\fresh_ok low env' u.
Proof.
intros A O R;induction R as[|p s q u R IH L];[exists env;split;assumption|].
destruct IH as(env' & A' & O');exact(fresh_step env' p s q u R A' O' L).
Qed.
End Tracker.

Local Abbreviation body:=(before_mark process_message_binding(transaction_after_fresh false)).
Local Abbreviation sites:=(spine_sites prefix_leaf process_message_binding body).

(* Functions that may (transitively) reach a fresh-target store: none of them is called from the cut body. *)
Fixpoint has_mark(p:prog 64):bool:=fresh_mark p || match p with
|Seq a b|If _ a b=>has_mark a || has_mark b
|While _ b|Dec _ _ _ b|DecCall _ _ _ _ b=>has_mark b
|panLang.Call(Some(_,Some(_,(_,b)))) _ _=>has_mark b |_=>false end.
Fixpoint callees(p:prog 64):list funname:=match p with
|Seq a b|If _ a b=>callees a++callees b
|While _ b|Dec _ _ _ b=>callees b
|DecCall _ _ f _ b=>f::callees b
|panLang.Call o f _=>f::match o with Some(_,Some(_,(_,h)))=>callees h|_=>[] end
|_=>[] end.
Definition memb(f:funname)(l:list funname):=existsb(fun k=>bool_decide(f=k))l.
Definition grow(bad:list funname):=map fst(filter(fun d=>memb(fst d)bad || existsb(fun g=>memb g bad)(callees(fst(snd(snd d)))))(functions guestAst)).
Fixpoint iter(k:nat)(l:list funname):=match k with O=>l|S k=>iter k(grow l) end.
Definition marked_callers:=Eval vm_compute in iter 40(map fst(filter(fun d=>has_mark(fst(snd(snd d))))(functions guestAst))).
Definition clean f:=negb(memb f marked_callers).
Definition no_mark(p:prog 64):=false.
Example clean_fresh:forallb(excluded_entry fresh_mark clean)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Example clean_calls:forallb(excluded_entry no_mark clean)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Example clean_root:excludes_site no_mark clean body=true.
Proof. vm_compute;reflexivity. Qed.
Definition tracked_observer(p:prog 64):=match p with DecCall _ _ f _ _=>tracked_alloc f|_=>false end.
Example tracked_observer_checked:forallb(excluded_entry tracked_observer Qz3ad.writer_family)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Example body_floor_checked:output_tail_floor_check body=true.
Proof. vm_compute;reflexivity. Qed.
Example body_fresh_checked:fr [] body=true.
Proof. vm_compute;reflexivity. Qed.

Section Stores.
Context {F:Type}(m:state 64 F)(h0:word 64).
Hypothesis Cm:code m=guest_table.
Hypothesis H0:heap_ptr_at m h0.
Hypothesis L0:w2n h0<=w2n heap_limit.

Lemma fresh_store_in_root a v u:reached body m(panLang.Store a v)u ->fresh_target a=true ->lreach body m(panLang.Store a v)u.
Proof.
intros R Ft;destruct(activation_split _ _ _ _ R)as[Lr|(p & s & f & args & b & ls & rt & Rp & Here & Enter & Lb)];[exact Lr|exfalso].
assert(Cp:excludes_site no_mark clean p=true).
{ clear -Rp Cm;induction Rp;[exact clean_root|].
exact(exclusion_step no_mark clean clean_calls _ _ _ _(path_code _ _ Cm _ _ Rp)H IHRp). }
assert(Cl:clean f=true).
{ destruct p;cbn[calls_here]in Here;try contradiction;destruct Here as[-> _];cbn[excludes_site no_mark negb andb]in Cp;
try(apply andb_true_iff in Cp;tauto).
destruct o as[[dst [[tag [k h]]|]]|];try exact Cp;apply andb_true_iff in Cp;tauto. }
pose proof(path_code _ _ Cm _ _ Rp)as Cs.
pose proof(excluded_body fresh_mark clean clean_fresh s f args b ls rt Cs Enter Cl)as Eb.
pose proof(excluded_reach fresh_mark clean clean_fresh b(set_locals ls(dec_clock s))_ _ Cs Eb(lreach_reached _ _ _ _ Lb))as Mk.
cbn[fresh_mark]in Mk;congruence.
Qed.

Lemma fresh_store_base a v u:reached body m(panLang.Store a v)u ->fresh_target a=true ->
exists dst,eval u a=Some(ValWord dst) /\w2n h0<=w2n dst.
Proof.
intros R Ft;pose proof(fresh_store_in_root a v u R Ft)as Lr.
assert(HA:forall y sh f args tl(s:state 64 F),lreach body m(DecCall y sh f args tl)s ->tracked_alloc f=true ->
exists hp,heap_ptr_at s hp /\w2n h0<=w2n hp<=w2n heap_limit).
{ intros y sh f args tl s Ls Tf.
destruct(observed_output_floor tracked_observer body m s(DecCall y sh f args tl)(w2n h0)tracked_observer_checked Cm
body_floor_checked ltac:(exists h0;split;[exact H0|split;[lia|exact L0]])(lreach_reached _ _ _ _ Ls)Tf)as(hp & Hp & Span).
exists hp;split;[exact Hp|exact Span]. }
destruct(fresh_sound body m(w2n h0)Cm HA [] _ u body_fresh_checked(fun x I=>match I with end)Lr)as(env & Fq & Ok).
cbn[fr]in Fq;rewrite Ft in Fq;cbn[negb orb]in Fq.
destruct(fresh_addr_inv env a Fq)as[(x & -> & In)|(x & w & -> & In & Fc)].
- destruct(Ok _ In)as(p & Lp & Span);exists p;split;[cbn[eval];exact Lp|lia].
- destruct(Ok _ In)as(p & Lp & Lo & Hi).
assert(Off:fixed_offset x(Op asm.Add[Var Local x;panLang.Const w])=Some(w2n w))
by(cbn[fixed_offset];destruct(decide(x=x))as[_|N];[reflexivity|contradiction N;reflexivity]).
exists(p+n2w(w2n w))%w;split;[exact(fixed_address x _ _ u p Off Lp)|].
rewrite frame_slot_offset;[lia|change(w2n heap_limit)with 2952790016 in Hi;change(dimword 64)with 18446744073709551616;lia].
Qed.

Local Abbreviation P:=(fun bo arr pl rows n bs cells=>frozen bo arr pl rows n bs cells m h0).
Lemma frozen_fresh_store bo arr pl rows n bs cells a v:
mapped m ->transaction_request_invariant bo arr pl rows n bs cells m ->
fresh_target a=true ->preserves_phrase body m(frozen bo arr pl rows n bs cells m h0)(panLang.Store a v).
Proof.
intros Mm Im Ft u r t At Pu Run _.
pose proof(path_mapped _ _ _ _ Mm At)as Mu.
pose proof(reached_byte_order _ _ _ _ At)as Bu.
pose proof(frozen_core_at bo arr pl rows n bs cells m h0 u Mu Bu Pu)as Cu.
destruct(fresh_store_base a v u At Ft)as(dst & A & Lo).
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite A in Run.
destruct(eval u v)as[val|];[|injection Run as _ <-;exact Pu].
cbn[ValWord]in Run;rewrite(proj2 Mu)in Run.
destruct(mem_stores _ _ _ _)as[mem|]eqn:W;injection Run as _ <-;[|exact Pu].
apply frozen_of_core;apply(frozen_step_low bo arr pl rows n bs cells m h0 Im H0 u _ Cu);[exact Mu|exact Bu|reflexivity|].
intros a0 Low;exact(stores_above _ _ _ _ _ Lo W a0 Low).
Qed.
End Stores.

(* ordinary_request_prefix with the fresh-record stores also discharged. *)
End Qz19c0.

Module Qz19c1.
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
Import Qz5bc Qz5f3 Qz73.
Import Qz601.
Import Qz5af Qz5b6.
Import Qz606 Qzda4 Qz5ba.
Import Qzda6 Qzda8 Qzda5 Qzda9 Qz66e Qz662 Qz663 Qz5b9.
Import Qzdaa Qz378 Qzdb3 Qzdb0 Qz521.
Import Qz2ac Qzf6 Qz7.
Definition destination_key:=panLang.Load One(message_slot 32).











Local Opaque destination_key.
End Qz19c1.

Module Qz19c2.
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
Import Qz5bc Qz5f3 Qz73.
Import Qz601.
Import Qz5af Qz5b6.
Import Qz606 Qzda4 Qz5ba.
Import Qzda6 Qzda8 Qzda5 Qzda9 Qz66e Qz662 Qz663 Qz5b9.
Import Qzdaa Qz378 Qzdb3 Qzdb0 Qz521.
Import Qz2ac Qzf6 Qz7.
Import Qz1c Qz170 Qz1c5 Qzdb9.
Definition destination_operand(e:exp 64):=match e with Const _|panLang.Load One _=>true|Var Local k=>bool_decide(k=strlit "empty")|_=>false end.


Fixpoint destination_fields(lo hi:N)(p:prog 64):bool:=match p with
|Seq a b=>destination_fields lo hi a &&destination_fields lo hi b|panLang.Skip=>true
|Store a e=>match fixed_offset(strlit "m")a with Some off=>(lo<=?off)&&(off<?hi)&&destination_operand e|_=>false end
|_=>false end.
End Qz19c2.

Module Qz19c3.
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
Import Qz5bc Qz5f3 Qz73.
Import Qz601.
Import Qz5af Qz5b6.
Import Qz606 Qzda4 Qz5ba.
Import Qzda6 Qzda8 Qzda5 Qzda9 Qz66e Qz662 Qz663 Qz5b9.
Import Qzdaa Qz378 Qzdb3 Qzdb0 Qz521.
Import Qz2ac Qzf6 Qz7.
Import Qz19c1 Qz19c2 Qzdbb Qz1c.
Import Qzdb9.
Definition recipient_choice:=match after_storage_warming with Seq _ (DecCall _ _ _ _ (Seq branch _))=>branch|_=>panLang.Skip end.


Definition create_branch:=match recipient_choice with If _ b _=>b|_=>panLang.Skip end.
End Qz19c3.

Module Qz19c4.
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
Import Qz5bc Qz5f3 Qz73.
Import Qz601.
Import Qz5af Qz5b6.
Import Qz606 Qzda4 Qz5ba.
Import Qzda6 Qzda8 Qzda5 Qzda9 Qz66e Qz662 Qz663 Qz5b9.
Import Qzdaa Qz378 Qzdb3 Qzdb0 Qz521.
Import Qz2ac Qzf6.
Import Qz1c Qz170 Qz1c5 Qzdb9.
Import Qz19c1 Qz19c3 Qz19c2 Qzdbb.
Import Qz7 Qz698 Qz414 Qz416 Qz77b Qz2cb.
Definition contract_digest_binding:=match find_binding(strlit "h")(function_body guestFn_compute_contract_address) with Some p=>p|_=>panLang.Skip end.
Definition contract_digest_tail:=match contract_digest_binding with DecCall _ _ _ _ b=>b|_=>panLang.Skip end.
Definition contract_hash_input:=Op Sub[increment(strlit "buf")(n2w 9);loc "hl"]:exp 64.
Definition contract_hash_length:=Op Add[loc "payload";loc "hl"]:exp 64.
Definition contract_hash_call:=discard "keccak256"[contract_hash_input;contract_hash_length;loc "h"].
Definition contract_copy_call:=discard "memcpy"[loc "out";increment(strlit "h")(n2w 12);Const(n2w 20)].
Lemma contract_digest_shape:contract_digest_binding=DecCall(strlit "h")One(strlit "alloc")[Const(n2w 32)]contract_digest_tail /\
contract_digest_tail=Seq contract_hash_call(Seq contract_copy_call(heap_scope_exit(Const(n2w 0)))).
Proof. split;reflexivity. Qed.
Theorem contract_digest_frame {F}(s t:state 64 F) ret st pad h out mark frame:
code s=guest_table ->FLOOKUP(globals s)(strlit "keccak_st")=Some(ValWord st) ->FLOOKUP(globals s)(strlit "keccak_pad")=Some(ValWord pad) ->
has_word s(strlit "h")h ->has_word s(strlit "out")out ->has_word s(strlit "mark")mark ->
aligned 3 st ->aligned 3 pad ->w2n st+200<=dimword 64 ->w2n pad+136<=dimword 64 ->
w2n h+32<=dimword 64 ->w2n out+20<=dimword 64 ->hash_permissions frame st pad h ->
disjoint_cells(cells frame)(overlaps_bytes(w2n out)20) ->holds frame(memory s) ->
evaluate(contract_digest_tail,s)=(Some(panSem.Return ret),t) ->holds frame(memory t) /\heap_ptr_at t mark.
Proof.
intros C St Pad H Out Mark As Ap Rs Rp Rh Ro Perm Sep Own Run;rewrite(proj2 contract_digest_shape) in Run.
destruct(returning_sequence contract_hash_call _ _ _ _ eq_refl Run) as(u & Hash & After).
destruct(returning_sequence contract_copy_call _ _ _ _ eq_refl After) as(v & Copy & Done).
unfold heap_scope_exit in Done;destruct(returning_sequence (discard "heap_release"[loc "mark"]) _ _ _ _ eq_refl Done) as(z & Release & Exit).
pose proof(eq_trans(evaluate_code_invariant _ _ _ _ Hash)C) as Cu;pose proof(eq_trans(evaluate_code_invariant _ _ _ _ Copy)Cu) as Cv.
destruct(hash_call_length_operand s u _ _ _ C Hash) as(len & Len).
pose proof(word_keccak_call_frame s u contract_hash_input contract_hash_length (loc "h") st pad h len C St Pad H Len As Ap Rs Rp Rh Hash frame Perm Own) as Hashed.
pose proof(discard_call_locals _ _ _ _ Hash) as Lu;pose proof(discard_call_locals _ _ _ _ Copy) as Lv.
assert(Ou:has_word u(strlit "out")out) by(unfold has_word;rewrite Lu;exact Out).
assert(Mv:has_word v(strlit "mark")mark) by(unfold has_word;rewrite Lv,Lu;exact Mark).
pose proof(copy_call_range u v (loc "out") (increment(strlit "h")(n2w 12)) (Const(n2w 20)) out 20 Cu Ou eq_refl ltac:(vm_compute;reflexivity) Ro Copy) as Writes.
destruct(release_mark_effect v z mark Cv Mv Release) as(_ & Mem & G).
apply returned_empty_locals in Exit;subst t;split.
- change(holds frame(memory z));rewrite Mem;exact(frame_byte_range u v _ _ Writes frame Sep Hashed).
- change(FLOOKUP(globals z)(strlit "heap_ptr")=Some(ValWord mark));rewrite G,FLOOKUP_UPDATE;reflexivity.
Qed.
End Qz19c4.

Module Qz19c5.
Import alist.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import extra.
Import option.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1 Qz3 Qz5 Qz389 Qz386.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Theorem list_header_output_range {F} (s t:state 64 F) dst len ret:
code s=guest_table ->has_word s(strlit "dst")dst ->has_word s(strlit "payload_len")len ->
w2n dst+9<=dimword 64 ->
evaluate(function_body guestFn_rlp_encode_list_header,s)=(Some(panSem.Return ret),t) ->
encoded_range s t dst ret.
Proof.
intros C D L Fit Tail.
change(evaluate(Call None(strlit "rlp_write_header")[Var Local(strlit "dst");Const(n2w 192);Var Local(strlit "payload_len")],s)=(Some(panSem.Return ret),t)) in Tail.
rewrite evaluate_eqn in Tail;cbn [evaluate_body OPT_MMAP eval] in Tail;rewrite D,L in Tail;cbn [OPTION_BIND] in Tail.
assert(Fn:FLOOKUP guest_table(strlit "rlp_write_header")=Some([(strlit "dst",One);(strlit "base",One);(strlit "n",One)],(function_body guestFn_rlp_write_header,One))) by (vm_compute;reflexivity).
unfold lookup_code in Tail;rewrite C,Fn in Tail;destruct(_ && _)%bool in Tail;[|discriminate Tail].
destruct(clock s=?0) in Tail;[discriminate Tail|];rewrite fix_clock_evaluate in Tail.
lazymatch type of Tail with context[evaluate(function_body _,?st)]=>set(entry:=st) in * end.
destruct(evaluate(function_body guestFn_rlp_write_header,entry)) as [[r|] z] eqn:Run in Tail;try destruct r;try discriminate Tail.
destruct(negb _) in Tail;[discriminate Tail|injection Tail as -> <-].
apply(rlp_header_output_range entry z dst len ret C);try assumption;
unfold entry,has_word;cbn [set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity.
Qed.
End Qz19c5.

Module Qz19c6.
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
Import Qz5bc Qz5f3 Qz73.
Import Qz601.
Import Qz5af Qz5b6.
Import Qz606 Qzda4 Qz5ba.
Import Qzda6 Qzda8 Qzda5 Qzda9 Qz66e Qz662 Qz663 Qz5b9.
Import Qzdaa Qz378 Qzdb3 Qzdb0 Qz521.
Import Qz2ac Qzf6.
Import Qz1c Qz170 Qz1c5 Qzdb9.
Import Qz19c1 Qz19c3 Qz19c2 Qzdbb.
Import Qz7 Qz698 Qz414 Qz416 Qz77b Qz2cb.
Import Qz19c4 Qz5c5 Qz19c5 Qz393 Qz386 Qz55.
Definition contract_header_binding:=match find_binding(strlit "hl")(function_body guestFn_compute_contract_address) with Some p=>p|_=>panLang.Skip end.
Definition contract_header_call:=discard "rlp_encode_list_header"[contract_hash_input;loc "payload"].
Example contract_header_shape:contract_header_binding=DecCall(strlit "hl")One(strlit "rlp_list_header_len")[loc "payload"](Seq contract_header_call contract_digest_binding).
Proof. reflexivity. Qed.
Lemma contract_header_store {F}(s t:state 64 F) buf width:
code s=guest_table ->has_word s(strlit "buf")buf ->has_word s(strlit "hl")(n2w width) ->
1<=width<=9 ->w2n buf+18<=dimword 64 ->evaluate(contract_header_call,s)=(None,t) ->
globals t=globals s /\forall a,w2n a+8<=w2n buf ->memory t a=memory s a.
Proof.
intros C Buf Hl Small Fit Run.
destruct(ordinary_call_exit _ _ _ _ _ Run Logic.I) as(vs & pc & ls & rt & rv & z & Args & Look & Body & _ & ->).
set(dst:=(buf+n2w 9-n2w width)%w).
assert(Dst:eval s contract_hash_input=Some(ValWord dst)).
{ change(eval s(loc "hl")=Some(ValWord(n2w width))) in Hl;unfold contract_hash_input;cbn [eval extra.OPT_MMAP];rewrite(increment_eval _ _ _ _ Buf),Hl;reflexivity. }
change(extra.OPT_MMAP(eval s)[contract_hash_input;loc "payload"]=Some vs) in Args.
cbn [extra.OPT_MMAP] in Args;rewrite Dst in Args;destruct(eval s(loc "payload")) as[v|] in Args;[injection Args as <-|discriminate Args].
assert(Fn:FLOOKUP guest_table(strlit "rlp_encode_list_header")=Some([(strlit "dst",One);(strlit "payload_len",One)],(function_body guestFn_rlp_encode_list_header,One))) by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite C,Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
assert(B9:w2n(buf+n2w 9)%w=w2n buf+9) by(apply frame_slot_offset;lia).
assert(W:w2n(n2w width:word 64)=width) by(rewrite w2n_n2w,N.mod_small;[reflexivity|lia]).
assert(Pos:w2n dst=w2n buf+9-width) by(unfold dst;rewrite word_sub_w2n;[rewrite B9,W;reflexivity|apply WORD_LS;rewrite B9,W;lia]).
lazymatch type of Body with evaluate(_,?st)=_=>destruct(returning_list_header st z dst rv C ltac:(unfold has_word;cbn [set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity) ltac:(lia) Body) as(k & _ & _ & G & Mem) end.
split;[exact G|intros a L;apply Mem;left;lia].
Qed.
End Qz19c6.

Module Qz19c7.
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
Import Qz5bc Qz5f3 Qz73.
Import Qz601.
Import Qz5af Qz5b6.
Import Qz606 Qzda4 Qz5ba.
Import Qzda6 Qzda8 Qzda5 Qzda9 Qz66e Qz662 Qz663 Qz5b9.
Import Qzdaa Qz378 Qzdb3 Qzdb0 Qz521.
Import Qz2ac Qzf6.
Import Qz1c Qz170 Qz1c5 Qzdb9.
Import Qz19c1 Qz19c3 Qz19c2 Qzdbb.
Import Qz7 Qz698 Qz414 Qz416 Qz77b Qz2cb.
Import Qz19c4 Qz41a.
Theorem contract_digest_allocation {F}(s t:state 64 F) h mark out st pad frontier ret frame:
code s=guest_table ->heap_ptr_at s h ->w2n h<=w2n heap_limit ->keccak_scratch_layout s st pad frontier ->
has_word s(strlit "out")out ->has_word s(strlit "mark")mark ->w2n out+20<=dimword 64 ->
(forall a,cells frame a ->w2n frontier<=w2n a) ->owned_below frame h ->
disjoint_cells(cells frame)(overlaps_bytes(w2n out)20) ->holds frame(memory s) ->
evaluate(contract_digest_binding,s)=(Some(panSem.Return ret),t) ->holds frame(memory t) /\heap_ptr_at t mark.
Proof.
intros C Hp Fit (St & Pad & As & Ap & Left & Right) Out Mark Room High Low Sep Own Run.
rewrite(proj1 contract_digest_shape) in Run;destruct(returned_bind_state _ _ _ _ _ _ _ _ Run) as(vs & pc & ls & rt & result & z & last & [= <-] & Lookup & Allocate & Tail & ->).
unfold lookup_code in Lookup;rewrite C,alloc_lookup_fields in Lookup;destruct(_ && _)%bool in Lookup;[injection Lookup as <- <- <-|discriminate Lookup].
lazymatch type of Allocate with evaluate(_,?st)=_=>destruct(heap_alloc_return st z(n2w 32) result C eq_refl Allocate) as(p & H & Bound & Lim & -> & Mem & G) end.
change(heap_ptr_at s p) in H;unfold heap_ptr_at in H,Hp;rewrite Hp in H;injection H as <-.
specialize(Bound Fit);change(w2n h+32<=w2n(heap_next h(n2w 32))) in Bound.
lazymatch type of Tail with evaluate(_,?st)=_=>set(b:=st) in Tail end.
apply(contract_digest_frame b last ret st pad h out mark frame);[exact(eq_trans(evaluate_code_invariant _ _ _ _ Allocate) C)| | |apply bind_same|
apply bind_other;[discriminate|exact Out]|apply bind_other;[discriminate|exact Mark]|exact As|exact Ap| | | |exact Room| |exact Sep| |exact Tail].
- change(globals b) with(globals z);rewrite G,FLOOKUP_UPDATE;exact St.
- change(globals b) with(globals z);rewrite G,FLOOKUP_UPDATE;exact Pad.
- pose proof(w2n_lt frontier);lia.
- pose proof(w2n_lt frontier);lia.
- pose proof(w2n_lt(heap_next h(n2w 32)));lia.
- unfold hash_permissions,disjoint_cells,overlaps_bytes;repeat split;intros a Cell [L R];specialize(High a Cell);specialize(Low a Cell);lia.
- change(memory b) with(memory z);rewrite Mem;exact Own.
Qed.
End Qz19c7.

Module Qz19c8.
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
Import Qz5bc Qz5f3 Qz73.
Import Qz601.
Import Qz5af Qz5b6.
Import Qz606 Qzda4 Qz5ba.
Import Qzda6 Qzda8 Qzda5 Qzda9 Qz66e Qz662 Qz663 Qz5b9.
Import Qzdaa Qz378 Qzdb3 Qzdb0 Qz521.
Import Qz2ac Qzf6.
Import Qz1c Qz170 Qz1c5 Qzdb9.
Import Qz19c1 Qz19c3 Qz19c2 Qzdbb.
Import Qz7 Qz698 Qz414 Qz416 Qz77b Qz2cb.
Import Qz19c4 Qz5c5 Qz19c5 Qz393 Qz386 Qz55.
Import Qz38b Qz19c6 Qz19c7 Qz41a.
Theorem contract_header_digest {F}(s t:state 64 F) buf payload h mark out st pad frontier ret frame:
code s=guest_table ->heap_ptr_at s h ->w2n h<=w2n heap_limit ->keccak_scratch_layout s st pad frontier ->
has_word s(strlit "buf")buf ->has_word s(strlit "payload")payload ->has_word s(strlit "out")out ->
has_word s(strlit "mark")mark ->w2n out+20<=dimword 64 ->w2n buf+18<=dimword 64 ->
w2n buf<=w2n h ->(forall a,cells frame a ->w2n frontier<=w2n a) ->owned_below frame buf ->
disjoint_cells(cells frame)(overlaps_bytes(w2n out)20) ->holds frame(memory s) ->
evaluate(contract_header_binding,s)=(Some(panSem.Return ret),t) ->holds frame(memory t) /\heap_ptr_at t mark.
Proof.
intros C Hp Fit Layout Buf P Out Mark Room BufRoom Order High Low Sep Own Run.
rewrite contract_header_shape in Run.
destruct(returned_bind_state _ _ _ _ _ _ _ _ Run) as(vs & pc & ls & rt & result & z & last & Args & Look & Measure & Next & ->).
change(extra.OPT_MMAP(eval s)[loc "payload"]=Some vs) in Args;cbn [extra.OPT_MMAP] in Args.
change(eval s(loc "payload")=Some(ValWord payload)) in P;rewrite P in Args;injection Args as <-.
rewrite C in Look;pose proof(checked_readers_sound sizing_readers sizing_readers_checked (strlit "rlp_list_header_len") eq_refl _ _ _ _ Look (set_locals ls(dec_clock s)) z _ C Measure) as Data.
assert(Fn:FLOOKUP guest_table(strlit "rlp_list_header_len")=Some([(strlit "payload_len",One)],(function_body guestFn_rlp_list_header_len,One))) by (vm_compute;reflexivity).
unfold lookup_code in Look;rewrite Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Measure with evaluate(_,?st)=_=>set(entry:=st) in * end.
assert(L:has_word entry(strlit "payload_len")payload) by(unfold entry,has_word;cbn [set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
destruct(list_length_range entry z payload result C L Measure) as(width & Small & ->).
lazymatch type of Next with evaluate(_,?st)=_=>set(b:=st) in * end.
assert(Cb:code b=guest_table) by exact(eq_trans(evaluate_code_invariant _ _ _ _ Measure) C).
destruct(returning_sequence contract_header_call _ _ _ _ eq_refl Next) as(u & Store & Tail).
destruct(contract_header_store b u buf width Cb ltac:(apply bind_other;[discriminate|exact Buf]) ltac:(apply bind_same) Small BufRoom Store) as(G & Keep).
assert(Gu:globals u=globals s) by exact(eq_trans G (f_equal snd Data)).
pose proof(discard_call_locals _ _ _ _ Store) as Loc.
apply(contract_digest_allocation u last h mark out st pad frontier ret frame).
- exact(eq_trans(evaluate_code_invariant _ _ _ _ Store) Cb).
- unfold heap_ptr_at;rewrite Gu;exact Hp.
- exact Fit.
- unfold keccak_scratch_layout;rewrite Gu;exact Layout.
- unfold has_word;rewrite Loc;apply bind_other;[discriminate|exact Out].
- unfold has_word;rewrite Loc;apply bind_other;[discriminate|exact Mark].
- exact Room.
- exact High.
- intros a A;specialize(Low a A);lia.
- exact Sep.
- apply(frame_below frame buf (memory b) (memory u) Keep Low).
change(holds frame(memory z));rewrite (f_equal fst Data:memory z=memory s);exact Own.
- exact Tail.
Qed.
End Qz19c8.

Module Qz19c9.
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
Import Qz5bc Qz5f3 Qz73.
Import Qz601.
Import Qz5af Qz5b6.
Import Qz606 Qzda4 Qz5ba.
Import Qzda6 Qzda8 Qzda5 Qzda9 Qz66e Qz662 Qz663 Qz5b9.
Import Qzdaa Qz378 Qzdb3 Qzdb0 Qz521.
Import Qz2ac Qzf6.
Import Qz1c Qz170 Qz1c5 Qzdb9.
Import Qz19c1 Qz19c3 Qz19c2 Qzdbb.
Import Qz7 Qz698 Qz414 Qz416 Qz77b Qz2cb.
Import Qz19c4 Qz5c5 Qz19c5 Qz393 Qz386 Qz55.
Import Qz38b Qz19c6 Qz19c7 Qz41a.
Import Qz9e Qz19c8 Qz392 Qz38e.
Definition contract_word_call:=width_call(strlit "rlp_encode_word")[loc "p";loc "nonce"].
Definition contract_payload:=Dec(strlit "payload")One(Op Sub[loc "p";increment(strlit "buf")(n2w 9)]) contract_header_binding.
Definition contract_nonce_suffix:=Seq contract_word_call(Seq cursor_advance contract_payload).
Definition contract_address_bytes:=match find_binding(strlit "w")(function_body guestFn_compute_contract_address) with Some p=>p|_=>panLang.Skip end.
Example contract_bytes_shape:contract_address_bytes=DecCall(strlit "w")One(strlit "rlp_encode_bytes")
[loc "p";loc "addr";Const(n2w 20)](Seq cursor_advance contract_nonce_suffix).
Proof. reflexivity. Qed.
Theorem contract_nonce_digest {F}(s t:state 64 F) p buf h mark out st pad frontier ret frame:
code s=guest_table ->heap_ptr_at s h ->w2n h<=w2n heap_limit ->keccak_scratch_layout s st pad frontier ->
has_word s(strlit "buf")buf ->has_word s(strlit "p")p ->has_word s(strlit "out")out ->
has_word s(strlit "mark")mark ->w2n out+20<=dimword 64 ->w2n buf+18<=dimword 64 ->
w2n buf<=w2n p ->w2n p+9<=dimword 64 ->w2n buf<=w2n h ->
(forall a,cells frame a ->w2n frontier<=w2n a) ->owned_below frame buf ->
disjoint_cells(cells frame)(overlaps_bytes(w2n out)20) ->holds frame(memory s) ->
evaluate(contract_nonce_suffix,s)=(Some(panSem.Return ret),t) ->holds frame(memory t) /\heap_ptr_at t mark.
Proof.
intros C Hp Fit Layout Buf P Out Mark Room BufRoom Order Pr Horder High Low Sep Own Run.
destruct(returning_sequence contract_word_call _ _ _ _ eq_refl Run) as(v & Call & Rest).
destruct(returning_sequence cursor_advance _ _ _ _ eq_refl Rest) as(u & Advance & Pay).
assert(Emit:evaluate(emit_word(loc "nonce"),s)=(None,u)).
{ change(evaluate(Seq contract_word_call cursor_advance,s)=(None,u));rewrite(evaluate_eqn(Seq _ _));cbn [evaluate_body];rewrite fix_clock_evaluate,Call;exact Advance. }
destruct(word_emission_range s u p (loc "nonce") C P Pr Emit) as(n & Bound & NextP & G & Writes).
destruct(returned_decl _ _ _ _ _ _ _ Pay) as(val & last & Sub & Tail & ->).
destruct(op_returns_word _ _ _ _ Sub) as(payload & ->).
assert(Cu:code u=guest_table) by exact(eq_trans(evaluate_code_invariant _ _ _ _ Emit) C).
lazymatch type of Tail with evaluate(_,?st)=_=>set(b:=st) in * end.
apply(contract_header_digest b last buf payload h mark out st pad frontier ret frame);[exact Cu| |exact Fit| | | | | |exact Room|exact BufRoom|exact Horder|exact High|exact Low|exact Sep| |exact Tail].
- change(heap_ptr_at u h);unfold heap_ptr_at;rewrite G;exact Hp.
- change(keccak_scratch_layout u st pad frontier);unfold keccak_scratch_layout;rewrite G;exact Layout.
- apply bind_other;[discriminate|];unfold has_word;rewrite(framed_sound (strlit "buf") (emit_word(loc "nonce")) eq_refl _ _ _ Emit Logic.I);exact Buf.
- apply bind_same.
- apply bind_other;[discriminate|];unfold has_word;rewrite(framed_sound (strlit "out") (emit_word(loc "nonce")) eq_refl _ _ _ Emit Logic.I);exact Out.
- apply bind_other;[discriminate|];unfold has_word;rewrite(framed_sound (strlit "mark") (emit_word(loc "nonce")) eq_refl _ _ _ Emit Logic.I);exact Mark.
- change(holds frame(memory u));apply(frame_below frame buf (memory s) (memory u));[intros a L;apply Writes;left;lia|exact Low|exact Own].
Qed.
End Qz19c9.

Module Qz19ca.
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
Import Qz5bc Qz5f3 Qz73.
Import Qz601.
Import Qz5af Qz5b6.
Import Qz606 Qzda4 Qz5ba.
Import Qzda6 Qzda8 Qzda5 Qzda9 Qz66e Qz662 Qz663 Qz5b9.
Import Qzdaa Qz378 Qzdb3 Qzdb0 Qz521.
Import Qz2ac Qzf6.
Import Qz1c Qz170 Qz1c5 Qzdb9.
Import Qz19c1 Qz19c3 Qz19c2 Qzdbb.
Import Qz7 Qz698 Qz414 Qz416 Qz77b Qz2cb.
Import Qz19c4 Qz5c5 Qz19c5 Qz393 Qz386 Qz55.
Import Qz38b Qz19c6 Qz19c7 Qz41a.
Import Qz19c8 Qz392 Qz38e.
Import Qz19c9 Qz38d.
Theorem contract_bytes_digest {F}(s t:state 64 F) buf h mark out st pad frontier ret frame:
code s=guest_table ->heap_ptr_at s h ->w2n h<=w2n heap_limit ->keccak_scratch_layout s st pad frontier ->
has_word s(strlit "buf")buf ->has_word s(strlit "p")(buf+n2w 9)%w ->has_word s(strlit "out")out ->
has_word s(strlit "mark")mark ->w2n out+20<=dimword 64 ->w2n buf+65<=dimword 64 ->
w2n buf<=w2n h ->(forall a,cells frame a ->w2n frontier<=w2n a) ->owned_below frame buf ->
disjoint_cells(cells frame)(overlaps_bytes(w2n out)20) ->holds frame(memory s) ->
evaluate(contract_address_bytes,s)=(Some(panSem.Return ret),t) ->holds frame(memory t) /\heap_ptr_at t mark.
Proof.
intros C Hp Fit Layout Buf P Out Mark Room BufRoom Order High Low Sep Own Run.
rewrite contract_bytes_shape in Run;destruct(returned_bind_state _ _ _ _ _ _ _ _ Run) as(vs & pc & ls & rt & result & z & last & Args & Look & Encode & Next & ->).
set(p:=(buf+n2w 9)%w) in *.
change(extra.OPT_MMAP(eval s)[loc "p";loc "addr";Const(n2w 20)]=Some vs) in Args.
cbn [extra.OPT_MMAP] in Args;change(eval s(loc "p")=Some(ValWord p)) in P;rewrite P in Args.
destruct(eval s(loc "addr")) as[arg|] in Args;[injection Args as <-|discriminate Args].
assert(Fn:FLOOKUP guest_table(strlit "rlp_encode_bytes")=Some([(strlit "dst",One);(strlit "src",One);(strlit "n",One)],(encode_bytes,One))) by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite C,Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
assert(Pos:w2n p=w2n buf+9) by(unfold p;apply frame_slot_offset;lia).
lazymatch type of Encode with evaluate(_,?st)=_=>set(entry:=st) in * end.
assert(D:has_word entry(strlit "dst")p) by(unfold entry,has_word;cbn [set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(Nn:has_word entry(strlit "n")(n2w 20)) by(unfold entry,has_word;cbn [set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
destruct(short_bytes_output entry z p (n2w 20) result C D Nn ltac:(vm_compute;discriminate) ltac:(lia) Encode) as(k & Bound & -> & G & Writes).
change(1<=k<=21) in Bound.
destruct(returning_sequence cursor_advance _ _ _ _ eq_refl Next) as(u & Advance & Tail).
destruct(advance_by_width s z u p k P Advance) as(NextP & Gu & Mu).
assert(Glob:globals u=globals s) by exact(eq_trans Gu G).
lazymatch type of Advance with evaluate(_,?st)=_=>set(b:=st) in * end.
assert(Cu:code u=guest_table) by exact(eq_trans(evaluate_code_invariant _ _ _ _ Advance)(eq_trans(evaluate_code_invariant _ _ _ _ Encode) C)).
assert(Q:w2n(p+n2w k)%w=w2n p+k) by(apply frame_slot_offset;lia).
apply(contract_nonce_digest u last (p+n2w k)%w buf h mark out st pad frontier ret frame);[exact Cu| |exact Fit| | |exact NextP| | |exact Room|lia|lia|lia|exact Order|exact High|exact Low|exact Sep| |exact Tail].
- unfold heap_ptr_at;rewrite Glob;exact Hp.
- unfold keccak_scratch_layout;rewrite Glob;exact Layout.
- unfold has_word;rewrite(framed_sound (strlit "buf") cursor_advance eq_refl _ _ _ Advance Logic.I);apply bind_other;[discriminate|exact Buf].
- unfold has_word;rewrite(framed_sound (strlit "out") cursor_advance eq_refl _ _ _ Advance Logic.I);apply bind_other;[discriminate|exact Out].
- unfold has_word;rewrite(framed_sound (strlit "mark") cursor_advance eq_refl _ _ _ Advance Logic.I);apply bind_other;[discriminate|exact Mark].
- rewrite Mu;apply(frame_below frame buf (memory s) (memory z));[intros a L;apply Writes;left;lia|exact Low|exact Own].
Qed.
End Qz19ca.

Module Qz19cb.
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
Import Qz5bc Qz5f3 Qz73.
Import Qz601.
Import Qz5af Qz5b6.
Import Qz606 Qzda4 Qz5ba.
Import Qzda6 Qzda8 Qzda5 Qzda9 Qz66e Qz662 Qz663 Qz5b9.
Import Qzdaa Qz378 Qzdb3 Qzdb0 Qz521.
Import Qz2ac Qzf6.
Import Qz1c Qz170 Qz1c5 Qzdb9.
Import Qz19c1 Qz19c3 Qz19c2 Qzdbb.
Import Qz7 Qz698 Qz414 Qz416 Qz77b Qz2cb.
Import Qz19c4 Qz5c5 Qz19c5 Qz393 Qz386 Qz55.
Import Qz38b Qz19c6 Qz19c7 Qz41a.
Import Qz19c8 Qz392 Qz38e.
Import Qz19c9 Qz38d.
Import Qz19ca Qz41b.
Theorem contract_address_preserves_journals {F}(s t:state 64 F) hp out st pad frontier ret frame:
code s=guest_table ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->keccak_scratch_layout s st pad frontier ->
has_word s(strlit "out")out ->w2n out+20<=dimword 64 ->
(forall a,cells frame a ->w2n frontier<=w2n a) ->owned_below frame hp ->
disjoint_cells(cells frame)(overlaps_bytes(w2n out)20) ->holds frame(memory s) ->
evaluate(function_body guestFn_compute_contract_address,s)=(Some(panSem.Return ret),t) ->
holds frame(memory t) /\heap_ptr_at t hp.
Proof.
intros C Hp Fit Layout Out Room High Low Sep Own Run.
destruct(returned_bind_state _ _ _ _ _ _ _ _ Run) as(v0 & p0 & ls0 & sh0 & mark & z0 & t0 & _ & L0 & Mark & E0 & ->).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ C heap_mark_entry L0) as ->.
destruct(encoding_return (set_locals ls0(dec_clock s)) z0 (Var Global(strlit "heap_ptr")) hp mark Hp Mark) as(-> & ->).
lazymatch type of E0 with evaluate(_,?a)=_=>set(m:=a) in * end.
destruct(returned_bind_state _ _ _ _ _ _ _ _ E0) as(vs & pc & ls & rt & tmp & z & last & [= <-] & Look & Allocate & Next & ->).
unfold lookup_code in Look;rewrite (C:code m=guest_table),alloc_lookup_fields in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Allocate with evaluate(_,?a)=_=>destruct(heap_alloc_return a z(n2w 64) tmp C eq_refl Allocate) as(base & At & Space & Lim & -> & Mem & Glob) end.
change(heap_ptr_at s base) in At;unfold heap_ptr_at in At,Hp;rewrite Hp in At;injection At as <-.
specialize(Space Fit);set(h:=heap_next hp(n2w 64)) in *;change(w2n hp+64<=w2n h) in Space.
lazymatch type of Next with evaluate(_,?a)=_=>set(b:=a) in * end.
destruct(returned_decl _ _ _ _ _ _ _ Next) as(v & end_ & V & Tail & ->).
assert(Buf:has_word b(strlit "buf")hp) by apply bind_same.
change(eval b(increment(strlit "buf")(n2w 9))=Some v) in V;rewrite(increment_eval _ _ _ _ Buf) in V;injection V as <-.
lazymatch type of Tail with evaluate(_,?a)=_=>set(u:=a) in * end.
apply(contract_bytes_digest u end_ hp h hp out st pad frontier ret frame).
- exact(eq_trans(evaluate_code_invariant _ _ _ _ Allocate) C).
- unfold heap_ptr_at;change(globals u) with(globals z);rewrite Glob,FLOOKUP_UPDATE;reflexivity.
- exact Lim.
- destruct Layout as(St & Pad & Rest);unfold keccak_scratch_layout;change(globals u) with(globals z);rewrite Glob,!FLOOKUP_UPDATE;exact(conj St(conj Pad Rest)).
- apply bind_other;[discriminate|exact Buf].
- apply bind_same.
- repeat (apply bind_other;[discriminate|]);exact Out.
- unfold u,b,m,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity.
- exact Room.
- change(w2n hp<=2952790016) in Fit;change(w2n hp+65<=18446744073709551616);lia.
- lia.
- exact High.
- exact Low.
- exact Sep.
- change(memory u) with(memory z);rewrite Mem;exact Own.
- exact Tail.
Qed.
End Qz19cb.

Module Qz19cc.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz1e Qz81 Qz5 Qz3 Qz1 Qz18 Qz2ac Qze3 Qz450 Qz23 Qz44a Qze1 Qz5d5 Qzc14 Qz31b Qz173 Qzcc3 Qz1c2 Qzd1d Qzd1b Qz8c7 Qz1393 Qz1611 Qz1613 Qzd50 Qzd4 Qz159 Qz4f Qz8f5 Qz318.
Import Qz383 Qz54 Qz1392 Qz1614 Qz109c.
Import Qz13a3 Qz1615 Qzd68 Qzd64 Qz8b7 Qz118b Qze0 Qz175 Qzf7 Qzd7f Qz679 Qz67 Qz174 Qze7 Qz382 Qz1c6 Qz8b8 Qz5ff.
Import Qz1626 Qz2e9 Qzfc Qz5fa.
Import extra.
Import Qz55 Qz473 Qz477 Qz478.
Import Qzdf Qz42.
Import Qz479.
Import Qz164a Qz161e.
Import Qzdfe.
Import Qzddd Qzd65.
Import Qz899.
Import Qz150.
Import Qz1da Qz3b5.
Import Qz8f2.
Import Qz957.
Import Qzaff Qz4a Qzb00 Qzaea.
Import Qz5bf Qz17c Qz3ad Qz5c0 Qz317 Qz600 Qz3b3 Qz3ab Qz333 Qz3ac ProtectedGlobal Qz6ac Qz628.
Import Qz6ad Qz876 Qz877 Qz32b Qz330 Qz88f Qz8f Qz7 Qz8c.
Import Qz4ff Qz32a Qz890 Qz8b9 Qz8d0 Qz4a6 Qz4a5 Qz4f9 Qz3b8 Qz31e Qz2db.
Import Qz453 Qz8d4 Qz6aa Qz6a4 Qz6a6 Qz6a5 Qz184 Qz64a Qz874.
Import Qz8cb Qz8dd Qz676.
Import Qz8de.
Import lemmas.
Import Qz8ec Qz44f Qz8eb.
Import Qz8f3 Qz8ea Qz8e6 Qz7c5 Qz8f4 Qz362 Qz883 Qze6.
Import Qz8fd Qz8fe Qz8ff Qz908 Qz8f6.
Import Qzae4 Qzae5.
Import Qzb01 Qzae6.
Import Qzb02 Qzb03 Qzb1d Qzb5f Qzb9c Qzb1e Qzb5c Qzb5b Qz82c.
Import Qzb9d Qzba0.
Import Qzc4a Qzc53 Qzc54.
Import Qz63 Qzc55 Qzc7f Qzc80 Qzc75 Qzc49.
Import Qzc81 Qzc87 Qzc85 Qzc88 Qz624.
Import Qzcab Qzcac Qzc77 Qzc63 Qzc60 Qz4fa.
Import Qzcad.
Import Qzcb0 Qzcaf Qz1c3 Qzcb3 Qzcb8.
Import Qzcb9 Qzd1f Qzd20 Qzd21 Qzd22 Qzd23.
Import Qzd45 Qzd43 Qzd41 Qzd46.
Import Qzd57 Qzd58 Qzcc1 Qzcc2.
Import Qzc0b.
Import Qzd59 Qzc0c Qzc08 Qzcca Qzcb7 Qzd5a Qzd4f Qzd52.
Import Qzc09 Qz8c5 Qzd5b Qz5ad Qzc06.
Import Qz663 Qzc07 Qz662 Qz670.
Import Qzd5e Qzd5d Qzd5f Qz8c3.
Import Qzd60 Qzd6f Qz6a8.
Import Qzd71.
Import Qz906 Qzef Qzddf Qz8c4 Qz8cc Qz8db Qz8be Qzce6.
Import Qzde0 Qza9f Qzcda Qz8d7.
Import Qzde1 Qzde5 Qzddb Qzde6.
Import Qzde7 Qzde8 Qzde9 Qzdeb Qzdec Qzdf1 Qz3b7.
Import Qzdbd Qzdbf Qzdf8 Qzdfb Qzdfc Qzd75 Qz3b1.
Import Qze12 Qze16 Qz3b4 Qz8af Qz8b2 Qzdbe.
Import Qze17 Qze18 Qzdc6 Qze01 Qz36d Qzdc8 Qz621 Qz3d2.
Import Qze04.
Import Qze42 Qze11 Qze44 Qz4e8 Qzd0e Qzdf7.
Import Qze47 Qze48 Qz36e Qze50 Qz2b5 Qz8b1.
Import Qze59.
Import Qz1988 Qz198b Qz12c1 Qz127b.
Import Qz13c1 Qz1987 Qz18a3 Qze6f Qzd0b Qz60f.
Import Qz198a.
Import Qz13cd.
Import Qze5a.
Import Qz198c.
Import Qz18a2 Qze93.
Import Qz198d Qz12d2.
Import Qz198e.
Import Qzde Qz301.
Import Qzdff.

Import Qzdc9 Qze06.

Import Qze5c Qze5d Qze5b Qz321 Qzabc Qzd78 Qze64.
Import Qzf0b.
Import Qzf43 Qz198f Qzf02 Qz2c2 Qz3de.
Import Qz1990 Qz12d5.
Import Qz1991 Qzfb0.
Import Qz172d.
Import option.
Import Qzc Qz10 Qz11 Qz1d2.
Import Qz378 Qz17a Qz17b.
Import Qz13a1 Qzd66 Qzd62 Qz13b0 Qz1397 Qz4a2 Qzbfc Qz118e.
Import Qz13ac.
Import Qz16b3 Qz1993 Qz19a0.
Import Qz19a1 Qzd61 Qz158.
Import Qz19a2.
Import Qz1010 Qz51 Qz328 Qz8b0 Qz150f Qz50.
Import asm.
Import list.
Import alist.
Import Qzc0d Qz1218 Qz150a Qz3dd Qze63 Qz2ee Qz8b4 Qz3c9 Qz3db Qz3c8 Qzf69 Qz1d3.
Import Qz19a5 Qze96.
Import Qzebc Qzeed Qzef0 Qz11ab Qz16fc Qz19a6.
Import Qz1857 Qz19a7 Qz19ab.

Import Qz19ac.
Import Qz1764.
Import Qz776 Qz8ae.
Import Qz19ad.
Import Qz1426.
Import Qz31f Qz326.
Import Qz327.
Import Qz329 Qz2ea.
Import Qz3b6.
Import Qz3b9 Qz68 Qz3ba Qz9f Qz3bc Qz4a0 Qz9d Qz2e8.
Import Qz4a1 Qza1 Qzf5 Qzd0.
Import Qz74 Qz376 Qz385 Qz384.
Import Qz4a8.
Import Qz4b7.
Import Qzacc.
Import Qzacd Qz677 Qz631.
Import Qzace.

Import Qz1732 Qz8ad Qz6f8.
Import Qz1733.

Import Qz40 Qz64 Qz4d Qz73 Qz1c5 Qz9e.
Import Qz380.
Import Qz381 Qz2e0.
Import Qz3af.
Import Qz3b0 Qz56.
Import Qz320 Qzc3.
Import Qz3b2 Qzf0.
Import Qz894.
Import Qz771 Qz89b Qz897 Qz3da Qz49e Qz896 Qz3dc.
Import Qz2c4.
Import Qz6f5 Qzdbc Qzd7b.
Import Qze13.
Import Qz14a.
Import Qz1c7 Qz2c9.
Import Qzf54 Qze14.

Import Qzf6.
Import Qz19ae.
Import Qzd76.
Import Qz5c Qz2b.
Import Qz194 Qz80 Qzc7.
Import Qz4a7.
Import Qz8da Qz8bc.
Import Qz8cf Qz8e0 Qz770.
Import Qzdfd Qz8dc Qzdc4 Qzdc5.
Import Qzac9 Qz8e5.
Import Qzdc3.
Import Qzf0c Qz89a.

Import Qzcc4.
Import Qzbfd Qzcbc.
Import Qzaa1 Qzccb.
Import Qz895.
Import Qzccf Qzccc.
Import Qz19af Qzce5 Qzcec Qz19b0 Qz19b1 Qz19b2 Qzcdf.
Import Qzc84 Qz625.
Import Qzcc7 Qzcc6 Qz5bd Qzc74.
Import Qzcc9 Qz8e9 Qz8e8 Qzab6.
Import Qzce7.
Import Qz19b3.
Import Qz19b4.
Import Qze15.
Import Qz4fd Qz1c Qz9a.
Import Qz891 Qz893 Qz892.
Import Qz62d Qz602 Qz630.
Import Qz5f9.
Import ffi.
Import Qz323.
Import Qzd77 Qzdf9.
Import Qzdfa.
Import Qz8c6 Qz8c9 Qz8ca.
Import Qz66f.
Import Qza9d.
Import Qza9e.
Import Qzaa0.
Import Qz8d8 Qz8d6.
Import Qzab8 Qz8ce.
Import Qzaca Qzacb Qz785.
Import Qz4f8 Qz7ce Qzab7.
Import Qz61c Qz5ba.
Import Qzad1.
Import Qzccd Qzcbb.
Import Qzdea.
Import Qz97b.
Import Qz87 Qz4e Qz334 Qz76.

Import Qz335 Qz88 Qz11c Qz7b.
Import Qz336 Qz337 Qz369 Qz7e Qz2d7 Qz2b0 Qz7c Qz2b1 Qz207 Qz7f.
Import Qz365.
Import Qz393.
Import Qz35d Qz364 Qz65 Qz2.
Import Qz394.
Import Qz395 Qz396.
Import Qz82 Qz26 Qz398 Qz38b Qz30a.
Import Qz399 Qz79.
Import Qz39a Qz39c Qz39b Qz39d Qz39e.
Import Qz39f.
Import Qz3a0 Qz3a1 Qz3a2.
Import Qz3a3.
Import Qz3a4 Qz3a5 Qz35c.
Import Qz3a6 Qz3a9 Qz93.
Import Qz3e9 Qz3e8 Qz3ea Qz3eb Qz30f Qz309.
Import Qz3ec Qz443 Qz446 Qz447.
Import Qz448 Qz449 Qz411 Qz440.
Import Qz44e Qz44d Qz44b.
Import Qz2f0 Qz2f1.
Import Qz332 Qz2f2 Qz319.
Import Qz455 Qz454.
Import Qz31a Qz31c Qz31d.
Import Qz601 Qz607 Qz5be Qz606 Qz5bc.
Import Qz608.
Import Qz609 Qz623.

Import Qz4f6 Qz197 Qz389.
Import Qz4f7 Qz19b Qz75 Qz90.
Import Qz199 Qz19d Qz37f.
Import Qz4fb Qz4fc Qz415.
Import Qz4fe.

Import Qzce0.
Import Qzcbf.
Import Qzce1.
Import Qz154 Qz629.
Import Qz62f.

Import Qz632 Qz645 Qz646 Qz640 Qz5ae Qz189 Qz16b.
Import Qz647 Qz649 Qz648.
Import Qz50e.
Import Qz5af Qz54b.
Import Qz64b Qz64c.
Import Qz5b9.
Import Qz64d Qz515 Qz5b7.
Import Qz653 Qz652.
Import Qz654 Qz659.
Import Qz65a Qz672.
Import Qz673 Qz153.
Import Qz674 Qz14e Qz521 Qz151 Qz527 Qz560 Qz585 Qz549 Qz535 Qz581 Qz51e.
Import Qz675 Qz8bf Qz690.
Import Qz66e Qz671.
Import Qz8c0.

Import Qz693.


Import Qz8c2.
Import Qzd5c.
Import Qz19b6 Qz19b5.
Import Qzd63.
Import Qzdda Qzcee Qzd14 Qzd13.
Import Qzcba Qzcbd.
Import Qzcbe.

Import Qz176d.
Import Qz19b7.

Import Qze97 Qzf19 Qz6fe Qzcfc.
Import Qzc72.
Import Qz19b8.
Import Qz10e0 Qz10e2 Qz10e1 Qz107e.

Import Qz111f Qz114b Qz114a Qz1180 Qz1390 Qz1391 Qz10e3 Qzc65 Qzc70 Qz5f7 Qze78 Qzce2 Qzc01 Qzcd7.
Import Qz116d Qzd54 Qz1147.
Import Qz10e9.
Import Qz19b9.

Import Qz87a.
Import Qz10e4 Qzed2.
Import Qz19bb.
Import Qz5f3.

Import Qz2da.
Import Qz2dc Qz2dd.
Import Qz2de.
Import Qz2f3.
Import Qz313 Qz314 Qz315.
Import Qz316.
Import Qz35.
Import Qz3e5.
Import Qz3e6 Qz2c5.
Import Qz3e7 Qz461.
Import Qz325.
Import Qz462 Qz148 Qzf2 Qz16f.
Import Qz463 Qz465.
Import Qz466 Qz468 Qz467.
Import Qz1b4 Qz1b3 Qz3e1.
Import Qz469 Qz46d.
Import Qz1b0 Qz471 Qz472 Qz46f Qz46c Qz1a9.

Import Qz2c Qz3e4.
Import Qz474.
Import Qz475 Qz476.

Import Qz38e Qz392 Qz959 Qz388 Qz2b6.
Import Qz95a Qz95b Qz95e.
Import Qzd47 Qzaf0 Qzcd1 Qzc02.
Import Qzd48 Qzd4b Qzd19 Qzd1e Qz8bd Qzcea Qzcd0 Qzd4e.
Import Qzc05.
Import Qz19bf Qz19c0 Qz19bd Qz19be Qz161e Qz1643 Qz1010 Qzc14 Qz600 Qz3ad Qz3ac Qz333 Qz5bf Qz318 Qzfc Qz74 Qz170 Qz4f Qz67 Qz2ef Qzded Qz770 Qz479 Qz615 Qz60c Qz17c Qz1068 Qz10cb Qz378 Qz414 Qz416 Qz697 Qz41a Qz19cb Qzfd Qz9d Qz44f Qz7.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.

(* Writer calls into fresh buffers of the ordinary prefix: memcpy into al_keys, keccak256 into txh and
   compute_contract_address into ct. *)
Definition exp_base(e:exp 64):option varname:=match e with
|Var Local x=>Some x |Op asm.Add(Var Local x::_)=>Some x |_=>None end.
Definition dest_base(f:funname)(args:list(exp 64)):option varname:=
if bool_decide(f=strlit "memcpy") then match args with d::_=>exp_base d|_=>None end
else if bool_decide(f=strlit "keccak256") || bool_decide(f=strlit "compute_contract_address") then
match args with [_;_;d]=>exp_base d|_=>None end else None.
Definition call_names:=map strlit ["al_keys";"txh";"ct"].
Definition dest_ok(env:list varname)f args:=match dest_base f args with
|Some x=>negb(memb x call_names) || memb x env |None=>true end.
Fixpoint fw(env:list varname)(p:prog 64):bool:=match p with
|Seq a b=>fw env a && fw(keep_in a env)b
|If _ a b=>fw env a && fw env b
|While _ b=>fw(keep_in b env)b
|Dec y _ _ b=>fw(drop y env)b
|DecCall y _ f args b=>dest_ok env f args && fw(if tracked_alloc f then y::drop y env else drop y env)b
|panLang.Call o f args=>dest_ok env f args && match o with Some(_,Some(_,(key,h)))=>fw(drop key env)h|_=>true end
|_=>true end.
Local Abbreviation body:=(before_mark process_message_binding(transaction_after_fresh false)).
Example body_writers_tracked:fw [] body=true.
Proof. vm_compute;reflexivity. Qed.
Definition call_mark(p:prog 64):=match p with
|panLang.Call _ f args|DecCall _ _ f args _=>match dest_base f args with Some x=>memb x call_names|None=>false end|_=>false end.
Fixpoint has_call_mark(p:prog 64):bool:=call_mark p || match p with
|Seq a b|If _ a b=>has_call_mark a || has_call_mark b
|While _ b|Dec _ _ _ b|DecCall _ _ _ _ b=>has_call_mark b
|panLang.Call(Some(_,Some(_,(_,b)))) _ _=>has_call_mark b |_=>false end.
Definition call_callers:=Eval vm_compute in iter 40(map fst(filter(fun d=>has_call_mark(fst(snd(snd d))))(functions guestAst))).
Definition call_clean f:=negb(memb f call_callers).
Example call_clean_marks:forallb(excluded_entry call_mark call_clean)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Example call_clean_calls:forallb(excluded_entry no_mark call_clean)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Example call_clean_root:excludes_site no_mark call_clean body=true.
Proof. vm_compute;reflexivity. Qed.
Definition fresh_writers:=map strlit ["memcpy";"keccak256";"compute_contract_address"].
Definition fwd(l:list funname):=l++flat_map(fun d=>if memb(fst d)l then callees(fst(snd(snd d)))else[])(functions guestAst).
Definition dedup(l:list funname):=fold_right(fun x acc=>if memb x acc then acc else x::acc)[]l.
Fixpoint fwd_iter(k:nat)(l:list funname):=match k with O=>l|S k=>fwd_iter k(dedup(fwd l)) end.
Definition writer_family:=Eval vm_compute in fwd_iter 30(strlit "trap_with"::fresh_writers).
Definition writer_member f:=memb f writer_family.
Example writer_family_closed:
forallb(excluded_entry(exception_leaf(strlit "EvmErr"))writer_member)(functions guestAst)=true /\
forallb writer_member fresh_writers=true.
Proof. vm_compute;split;reflexivity. Qed.
Definition writer_keys_ok(allow:funname->bool)(keys:list mlstring)(b:prog 64):=forallb(fun k=>forallb(Qz17c.entry_ok k allow)(functions guestAst) &&
keeps_key k allow b)keys.
Definition hash_family:=Eval vm_compute in fwd_iter 30(map strlit ["trap_with";"memcpy";"keccak256"]).
Definition hash_member f:=memb f hash_family.
Example memcpy_keys:writer_keys_ok hash_member(strlit "heap_ptr"::decoder_catalog_globals)(function_body guestFn_memcpy)=true.
Proof. vm_compute;reflexivity. Qed.
Example keccak_keys:writer_keys_ok hash_member(strlit "heap_ptr"::decoder_catalog_globals)(function_body guestFn_keccak256)=true.
Proof. vm_compute;reflexivity. Qed.
Example contract_keys:writer_keys_ok writer_member decoder_catalog_globals(function_body guestFn_compute_contract_address)=true.
Proof. vm_compute;reflexivity. Qed.
Definition sponge_allow f:=negb(bool_decide(f=strlit "main") || bool_decide(f=strlit "keccak_init")).
Example sponge_keys_kept:forallb(fun k=>forallb(Qz17c.entry_ok k sponge_allow)(functions guestAst) &&
keeps_key k sponge_allow body)(map strlit ["keccak_st";"keccak_pad"])=true.
Proof. vm_compute;reflexivity. Qed.

(* Call-level frames. *)
Lemma writer_returns {F}(s t:state 64 F) f args b ls rt r:
code s=guest_table ->List.In f fresh_writers ->Qz81.entry_call s f args b ls rt ->
evaluate(b,set_locals ls(dec_clock s))=(r,t) ->finish_or_error r ->exists v,r=Some(panSem.Return v).
Proof.
intros C In Enter Run Flow.
destruct r as[[| | | |v|tag err|ev]|];try contradiction;[eauto|].
change(tag=strlit "EvmErr")in Flow;subst tag.
destruct writer_family_closed as(Closed & Roots).
pose proof(proj1(forallb_forall _ _) Roots f In)as Member.
pose proof(excluded_body _ _ Closed s f args b ls rt C Enter Member)as Good.
exfalso;exact(closed_exception_free _ _ Closed (b,set_locals ls(dec_clock s)) C Good err t Run).
Qed.

Lemma memcpy_keep {F}(u z:state 64 F)args b ls rt r low:code u=guest_table ->
Qz81.entry_call u(strlit "memcpy")args b ls rt ->
(forall vs dv nv,extra.OPT_MMAP(eval u)args=Some vs ->nth_error vs 0=Some(ValWord dv) ->nth_error vs 2=Some(ValWord nv) ->
low<=w2n dv /\w2n dv+w2n nv<=dimword 64 /\w2n nv+32<dimword 64) ->
evaluate(b,set_locals ls(dec_clock u))=(Some(panSem.Return r),z) ->forall a,w2n a+8<=low ->memory z a=memory u a.
Proof.
intros Cu En Ok Run a Low.
assert(Dk:FLOOKUP guest_table(strlit "memcpy")=Some([(strlit "dst",One);(strlit "src",One);(strlit "n",One)],(function_body guestFn_memcpy,One)))
by(vm_compute;reflexivity).
pose proof En as(vs & Av & L & _);unfold lookup_code in L;rewrite Cu,Dk in L.
destruct(_ && _)%bool eqn:Acc in L;[injection L as <- <- <-|discriminate L].
apply andb_true_iff in Acc as(_ & Shapes);apply bool_decide_spec in Shapes.
inversion Shapes as[|p1 v1 ps1 vs1 Sh1 Tail];subst.
inversion Tail as[|p2 v2 ps2 vs2 Sh2 Tail2];subst.
inversion Tail2 as[|p3 v3 ps3 vs3 Sh3 Tail3];subst;inversion Tail3;subst.
destruct v1 as[[dv]|fs|nm fs];cbn in Sh1;try discriminate Sh1.
destruct v3 as[[nv]|fs|nm fs];cbn in Sh3;try discriminate Sh3.
destruct(Ok _ dv nv Av eq_refl eq_refl)as(Lo & Room & Fit).
lazymatch type of Run with evaluate(_,?en)=_=>
pose proof(copied_range en z dv(w2n nv)r ltac:(unfold has_word;cbn[set_locals locals ZIP MAP fst];rewrite FLOOKUP_FUPDATE_LIST;reflexivity)
ltac:(unfold has_word;cbn[set_locals locals ZIP MAP fst];rewrite FLOOKUP_FUPDATE_LIST,n2w_w2n;reflexivity)Fit Room Run)as Keep end.
apply Keep;left;lia.
Qed.

Lemma keccak_keep {F}(u z:state 64 F)args b ls rt r st pad(R:word 64->Prop):code u=guest_table ->
Qz81.entry_call u(strlit "keccak256")args b ls rt ->
FLOOKUP(globals u)(strlit "keccak_st")=Some(ValWord st) ->FLOOKUP(globals u)(strlit "keccak_pad")=Some(ValWord pad) ->
aligned 3 st ->aligned 3 pad ->w2n st+200<=dimword 64 ->w2n pad+136<=dimword 64 ->
(forall a,R a ->w2n st+200<=w2n a /\w2n pad+136<=w2n a) ->
(forall vs o,extra.OPT_MMAP(eval u)args=Some vs ->nth_error vs 2=Some(ValWord o) ->
w2n o+32<=dimword 64 /\forall a,R a ->w2n a+8<=w2n o) ->
evaluate(b,set_locals ls(dec_clock u))=(Some(panSem.Return r),z) ->forall a,R a ->memory z a=memory u a.
Proof.
intros Cu En Kst Kpd As Ap Rs Rp Sp Ok Run.
assert(Dk:FLOOKUP guest_table(strlit "keccak256")=Some([(strlit "p",One);(strlit "n",One);(strlit "out",One)],(hash_body,One)))by(vm_compute;reflexivity).
pose proof En as(vs & Av & L & _);unfold lookup_code in L;rewrite Cu,Dk in L.
destruct(_ && _)%bool eqn:Acc in L;[injection L as <- <- <-|discriminate L].
apply andb_true_iff in Acc as(_ & Shapes);apply bool_decide_spec in Shapes.
inversion Shapes as[|p1 v1 ps1 vs1 Sh1 Tail];subst.
inversion Tail as[|p2 v2 ps2 vs2 Sh2 Tail2];subst.
inversion Tail2 as[|p3 v3 ps3 vs3 Sh3 Tail3];subst;inversion Tail3;subst.
destruct v2 as[[nv]|fs|nm fs];cbn in Sh2;try discriminate Sh2.
destruct v3 as[[ov]|fs|nm fs];cbn in Sh3;try discriminate Sh3.
destruct(Ok _ ov Av eq_refl)as(Ro & Out).
set(frame:=sender_snapshot R(memory u)).
assert(Perm:hash_permissions frame st pad ov).
{ unfold hash_permissions,overlaps_bytes;cbn[cells frame sender_snapshot].
split;[|split];intros a Ra(Hi & Lo);[pose proof(Sp a Ra)|pose proof(Sp a Ra)|pose proof(Out a Ra)];lia. }
lazymatch type of Run with evaluate(_,?en)=_=>
pose proof(word_keccak256_preserves_frame en z st pad ov(w2n nv)r Cu Kst Kpd
ltac:(unfold has_word;cbn[set_locals locals ZIP MAP fst];rewrite FLOOKUP_FUPDATE_LIST;reflexivity)
ltac:(unfold has_word;cbn[set_locals locals ZIP MAP fst];rewrite FLOOKUP_FUPDATE_LIST,n2w_w2n;reflexivity)
(w2n_lt nv)As Ap Rs Rp Ro Run frame Perm(fun a _=>eq_refl))as Kept end.
exact Kept.
Qed.

Lemma contract_keep {F}(u z:state 64 F)args b ls rt r st pad hp(R:word 64->Prop):code u=guest_table ->
Qz81.entry_call u(strlit "compute_contract_address")args b ls rt ->
keccak_scratch_layout u st pad sponge_frontier ->heap_ptr_at u hp ->w2n hp<=w2n heap_limit ->
(forall a,R a ->w2n sponge_frontier<=w2n a) ->(forall a,R a ->w2n a+8<=w2n hp) ->
(forall vs o,extra.OPT_MMAP(eval u)args=Some vs ->nth_error vs 2=Some(ValWord o) ->
w2n o+20<=dimword 64 /\forall a,R a ->w2n a+8<=w2n o) ->
evaluate(b,set_locals ls(dec_clock u))=(Some(panSem.Return r),z) ->(forall a,R a ->memory z a=memory u a) /\heap_ptr_at z hp.
Proof.
intros Cu En Layout Hp Fit High Low Ok Run.
assert(Dk:FLOOKUP guest_table(strlit "compute_contract_address")=Some([(strlit "addr",One);(strlit "nonce",One);(strlit "out",One)],
(function_body guestFn_compute_contract_address,One)))by(vm_compute;reflexivity).
pose proof En as(vs & Av & L & _);unfold lookup_code in L;rewrite Cu,Dk in L.
destruct(_ && _)%bool eqn:Acc in L;[injection L as <- <- <-|discriminate L].
apply andb_true_iff in Acc as(_ & Shapes);apply bool_decide_spec in Shapes.
inversion Shapes as[|p1 v1 ps1 vs1 Sh1 Tail];subst.
inversion Tail as[|p2 v2 ps2 vs2 Sh2 Tail2];subst.
inversion Tail2 as[|p3 v3 ps3 vs3 Sh3 Tail3];subst;inversion Tail3;subst.
destruct v3 as[[ov]|fs|nm fs];cbn in Sh3;try discriminate Sh3.
destruct(Ok _ ov Av eq_refl)as(Ro & Out).
set(frame:=sender_snapshot R(memory u)).
lazymatch type of Run with evaluate(_,?en)=_=>
destruct(contract_address_preserves_journals en z hp ov st pad sponge_frontier r frame Cu Hp Fit Layout
ltac:(unfold has_word;cbn[set_locals locals ZIP MAP fst];rewrite FLOOKUP_FUPDATE_LIST;reflexivity)Ro High Low
ltac:(intros a Ra(Hi & Lo);pose proof(Out a Ra);unfold overlaps_bytes in *;lia)(fun a _=>eq_refl)Run)as(Kept & Hz) end.
exact(conj Kept Hz).
Qed.

(* The dataflow fw: fr's tracking, plus at each call into a fresh writer the destination base is a tracked local. *)
Section WriterTracker.
Context {F:Type}(b:prog 64)(e:state 64 F)(low:N).
Hypothesis C:code e=guest_table.
Hypothesis HA:forall y sh f args tl(s:state 64 F),lreach b e(DecCall y sh f args tl)s ->tracked_alloc f=true ->
exists hp,heap_ptr_at s hp /\low<=w2n hp<=w2n heap_limit.
Lemma writer_step env p(s:state 64 F)q u:lreach b e p s ->fw env p=true ->fresh_ok low env s ->lchild p s q u ->
exists env',fw env' q=true /\fresh_ok low env' u.
Proof.
intros At A O L;pose proof(lreach_code b e p s C At)as Cs.
destruct L;cbn[fw]in A;repeat rewrite andb_true_iff in A.
- exists(drop x env);split;[exact A|apply(fresh_ok_keep s _ low env _ O);intros k K;apply set_var_key;exact(neqv_true x k K)].
- exists env;split;[tauto|exact O].
- exists(keep_in p env);split;[tauto|apply(fresh_ok_keep s u low env _ O)].
intros k K;exact(keeps_local_sound k(p,s)K None u H(or_introl eq_refl)).
- exists env;split;[destruct(negb _);tauto|exact O].
- exists(keep_in p env);split;[exact A|apply(fresh_ok_keep s _ low env _ O);intros k K;reflexivity].
- exists(keep_in p env);split;[cbn[fw];unfold keep_in;rewrite filter_idem;exact A|].
apply(fresh_ok_keep s u low env _ O);intros k K.
rewrite(keeps_local_sound k(p,dec_clock s)K r u H2 ltac:(destruct H3 as[-> | ->];[left|right;right];reflexivity));reflexivity.
- destruct A as(_ & A);exists(drop key env);split;[exact A|apply(fresh_ok_keep s _ low env _ O)].
intros k K;rewrite set_var_key by exact(neqv_true key k K);reflexivity.
- destruct A as(_ & A);exists(if tracked_alloc f then key::drop key env else drop key env);split;[exact A|].
assert(Keep:fresh_ok low(drop key env)(set_var key val(set_locals(locals s)u))).
{ apply(fresh_ok_keep s _ low env _ O);intros k K;rewrite set_var_key by exact(neqv_true key k K);reflexivity. }
destruct(tracked_alloc f)eqn:Tf;[|exact Keep].
destruct(HA key sh f args q s At Tf)as(hp & Hp & Span).
rewrite(tracked_return s u f args body ls rt val hp Cs Tf H H0 Hp)in *.
intros x[<-|I];[|exact(Keep x I)].
exists hp;split;[cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|N0];[reflexivity|contradiction N0;reflexivity]|exact Span].
Qed.
Theorem writer_sound env q(u:state 64 F):fw env b=true ->fresh_ok low env e ->lreach b e q u ->
exists env',fw env' q=true /\fresh_ok low env' u.
Proof.
intros A O R;induction R as[|p s q u R IH L];[exists env;split;assumption|].
destruct IH as(env' & A' & O');exact(writer_step env' p s q u R A' O' L).
Qed.
End WriterTracker.

Local Abbreviation sites:=(spine_sites prefix_leaf process_message_binding body).
Definition memcpy_shape(args:list(exp 64)):=match args with d::_=>match exp_base d with Some x=>memb x call_names|None=>false end|_=>false end.
Definition out_shape(args:list(exp 64)):=match args with [_;_;Var Local x]=>memb x call_names|_=>false end.
Definition site_shape(q:prog 64):=match q with
|panLang.Call _ f args|DecCall _ _ f args _=>
(negb(bool_decide(f=strlit "memcpy")) || memcpy_shape args) &&
(negb(bool_decide(f=strlit "keccak256") || bool_decide(f=strlit "compute_contract_address")) || out_shape args)
|_=>true end.







Section Sites.
Context {F:Type}(m:state 64 F)(h0:word 64).
Hypothesis Cm:code m=guest_table.
Hypothesis H0:heap_ptr_at m h0.
Hypothesis L0:w2n h0<=w2n heap_limit.

Lemma writer_call_in_root q u:reached body m q u ->call_mark q=true ->lreach body m q u.
Proof.
intros R Mk;destruct(activation_split _ _ _ _ R)as[Lr|(p & s & f & args & b & ls & rt & Rp & Here & Enter & Lb)];[exact Lr|exfalso].
assert(Cp:excludes_site no_mark call_clean p=true).
{ clear -Rp Cm;induction Rp;[exact call_clean_root|].
exact(exclusion_step no_mark call_clean call_clean_calls _ _ _ _(path_code _ _ Cm _ _ Rp)H IHRp). }
assert(Cl:call_clean f=true).
{ destruct p;cbn[calls_here]in Here;try contradiction;destruct Here as[-> _];cbn[excludes_site no_mark negb andb]in Cp;
try(apply andb_true_iff in Cp;tauto).
destruct o as[[dst [[tag [k h]]|]]|];try exact Cp;apply andb_true_iff in Cp;tauto. }
pose proof(path_code _ _ Cm _ _ Rp)as Cs.
pose proof(excluded_body call_mark call_clean call_clean_marks s f args b ls rt Cs Enter Cl)as Eb.
pose proof(excluded_reach call_mark call_clean call_clean_marks b(set_locals ls(dec_clock s))_ _ Cs Eb(lreach_reached _ _ _ _ Lb))as Mk'.
congruence.
Qed.

Lemma writer_dest_fresh q f args u x:reached body m q u ->calls_here q f args ->dest_base f args=Some x ->memb x call_names=true ->
exists p,FLOOKUP(locals u)x=Some(ValWord p) /\w2n h0<=w2n p<=w2n heap_limit.
Proof.
intros R Here Db Mx.
assert(Mk:call_mark q=true)by(destruct q;cbn[calls_here]in Here;try contradiction;destruct Here as[-> ->];cbn[call_mark];rewrite Db;exact Mx).
pose proof(writer_call_in_root q u R Mk)as Lr.
assert(HA:forall y sh f args tl(s:state 64 F),lreach body m(DecCall y sh f args tl)s ->tracked_alloc f=true ->
exists hp,heap_ptr_at s hp /\w2n h0<=w2n hp<=w2n heap_limit).
{ intros y sh f0 args0 tl s Ls Tf.
destruct(observed_output_floor tracked_observer body m s(DecCall y sh f0 args0 tl)(w2n h0)tracked_observer_checked Cm
body_floor_checked ltac:(exists h0;split;[exact H0|split;[lia|exact L0]])(lreach_reached _ _ _ _ Ls)Tf)as(hp & Hp & Span).
exists hp;split;[exact Hp|exact Span]. }
destruct(writer_sound body m(w2n h0)Cm HA [] q u body_writers_tracked(fun x I=>match I with end)Lr)as(env & Fq & Ok).
assert(D:dest_ok env f args=true).
{ destruct q;cbn[calls_here]in Here;try contradiction;destruct Here as[-> ->];cbn[fw]in Fq;apply andb_true_iff in Fq;tauto. }
unfold dest_ok in D;rewrite Db,Mx in D;cbn[negb orb]in D.
unfold memb in D;apply existsb_exists in D as(k & In & E);apply bool_decide_spec in E;subst k.
exact(Ok x In).
Qed.

Variables (bo arr pl rows n bs:word 64)(cells:word 64->Prop).
Hypothesis Mm:mapped m.
Hypothesis Im:transaction_request_invariant bo arr pl rows n bs cells m.
Local Abbreviation P:=(frozen bo arr pl rows n bs cells m h0).
Local Abbreviation R:=(fun a=>exists c,cells c /\catalog_read_word m h0 bs pl rows n bo arr c a).

Lemma frozen_step_reads u t:frozen_core bo arr pl rows n bs cells m h0 u ->mapped t ->be t=be m ->
(exists top,heap_ptr_at t top /\w2n h0<=w2n top<=w2n heap_limit) ->(forall a,R a ->memory t a=memory u a) ->
(forall k,List.In k decoder_catalog_globals ->FLOOKUP(globals t)k=FLOOKUP(globals u)k) ->frozen_core bo arr pl rows n bs cells m h0 t.
Proof.
intros(_ & _ & _ & Reads & Keys)Mt Bt Heap Low K.
split;[exact Mt|split;[exact Bt|split;[exact Heap|split]]].
- intros c a Hc Rd;rewrite(Low a(ex_intro _ c(conj Hc Rd)));exact(Reads c a Hc Rd).
- intros k In;rewrite(K k In);exact(Keys k In).
Qed.

Lemma writer_keys(allow:funname->bool)keys g(u t:state 64 F)ls r:code u=guest_table ->writer_keys_ok allow keys(function_body g)=true ->
evaluate(function_body g,set_locals ls(dec_clock u))=(r,t) ->
forall k,List.In k keys ->FLOOKUP(globals t)k=FLOOKUP(globals u)k.
Proof.
intros C Ok Run k In;unfold writer_keys_ok in Ok;rewrite List.forallb_forall in Ok;specialize(Ok k In);
apply Bool.andb_true_iff in Ok as(Cl & Sf).
exact(run_keeps_key _ _ Cl(function_body g,set_locals ls(dec_clock u))C Sf _ _ Run).
Qed.
End Sites.

Section FrozenWriters.
Context {F:Type}(m:state 64 F)(h0:word 64)(bo arr pl rows n bs:word 64)(cells:word 64->Prop).
Hypothesis Mm:mapped m.
Hypothesis H0:heap_ptr_at m h0.
Hypothesis L0:w2n h0<=w2n heap_limit.
Hypothesis Im:transaction_request_invariant bo arr pl rows n bs cells m.
Hypothesis Sponge:forall c a,cells c ->catalog_read_word m h0 bs pl rows n bo arr c a ->w2n sponge_frontier<=w2n a.
Variables (st pad:word 64).
Hypothesis Layout:keccak_scratch_layout m st pad sponge_frontier.
Local Abbreviation P:=(frozen bo arr pl rows n bs cells m h0).
Local Abbreviation R:=(fun a=>exists c,cells c /\catalog_read_word m h0 bs pl rows n bo arr c a).
Lemma read_below a:R a ->w2n a+8<=w2n h0.
Proof. intros(c & Hc & Rd);exact(frozen_below bo arr pl rows n bs cells m h0 Im H0 c a Hc Rd). Qed.
Lemma read_above a:R a ->w2n sponge_frontier<=w2n a.
Proof. intros(c & Hc & Rd);exact(Sponge c a Hc Rd). Qed.

(* The sponge globals at every state reached from the cut body are those of m. *)
Lemma reached_sponge q u:reached body m q u ->keccak_scratch_layout u st pad sponge_frontier.
Proof.
intros At;pose proof sponge_keys_kept as K;cbn[map forallb]in K;repeat rewrite Bool.andb_true_iff in K.
destruct K as((Cs & Bs) & (Cp & Bp) & _).
destruct(reached_keeps_key _ _ Cs body m q u(proj1 Mm)Bs At)as(_ & Gs).
destruct(reached_keeps_key _ _ Cp body m q u(proj1 Mm)Bp At)as(_ & Gp).
destruct Layout as(Ks & Kp & Rest);split;[rewrite Gs;exact Ks|split;[rewrite Gp;exact Kp|exact Rest]].
Qed.

(* The memcpy destinations into al_keys: the access-list index premise, kept explicit. *)
Definition memcpy_index_ok q args:=forall u,reached body m q u ->forall vs dv nv,extra.OPT_MMAP(eval u)args=Some vs ->
nth_error vs 0=Some(ValWord dv) ->nth_error vs 2=Some(ValWord nv) ->
(forall d rest x ak,args=d::rest ->exp_base d=Some x ->FLOOKUP(locals u)x=Some(ValWord ak) ->w2n ak<=w2n dv) /\
w2n dv+w2n nv<=dimword 64 /\w2n nv+32<dimword 64.

Lemma writer_site_shape q f args:site_shape q=true ->calls_here q f args ->
(f=strlit "memcpy" ->memcpy_shape args=true) /\
(f=strlit "keccak256" \/f=strlit "compute_contract_address" ->out_shape args=true).
Proof.
intros A Here.
destruct q;cbn[calls_here]in Here;try contradiction;destruct Here as[-> ->];cbn[site_shape]in A;apply Bool.andb_true_iff in A as(A1 & A2).
all:split;[intros ->;rewrite(proj2(bool_decide_spec _)eq_refl)in A1;exact A1|].
all:intros Ff;destruct(bool_decide(f=strlit "keccak256") || bool_decide(f=strlit "compute_contract_address"))eqn:B;[exact A2|].
all:destruct Ff as[->| ->];vm_compute in B;discriminate B.
Qed.



Lemma frozen_memcpy_site q args:site_shape q=true ->calls_here q(strlit "memcpy")args ->memcpy_index_ok q args ->
preserves_invocation body m P q(strlit "memcpy")args.
Proof.
intros In Here Idx u b ls rt r t At Pu Enter Run Flow.
pose proof(path_mapped _ _ _ _ Mm At)as Mu;pose proof(reached_byte_order _ _ _ _ At)as Bu.
pose proof(frozen_core_at bo arr pl rows n bs cells m h0 u Mu Bu Pu)as Cu.
destruct(writer_returns u t(strlit "memcpy")args b ls rt r(proj1 Mu)ltac:(cbn[fresh_writers map List.In];tauto)Enter Run Flow)as(ret & ->).
pose proof(proj1(writer_site_shape q _ args In Here)eq_refl)as Sh.
destruct args as[|d rest];[discriminate Sh|];unfold memcpy_shape in Sh;destruct(exp_base d)as[x|]eqn:Ex;[|discriminate Sh].
assert(Db:dest_base(strlit "memcpy")(d::rest)=Some x)by(unfold dest_base;rewrite(proj2(bool_decide_spec _)eq_refl);exact Ex).
destruct(writer_dest_fresh m h0(proj1 Mm)H0 L0 q _ _ u x At Here Db Sh)as(p & Lx & Lo & Hi).
pose proof(memcpy_keep u t(d::rest)b ls rt ret(w2n h0)(proj1 Mu)Enter
ltac:(intros vs dv nv Av D0 N2;destruct(Idx u At vs dv nv Av D0 N2)as(Base & Room & Fit);
split;[pose proof(Base d rest x p eq_refl Ex Lx);lia|exact(conj Room Fit)])Run)as Keep.
assert(Fn:FLOOKUP guest_table(strlit "memcpy")=Some([(strlit "dst",One);(strlit "src",One);(strlit "n",One)],(function_body guestFn_memcpy,One)))
by(vm_compute;reflexivity).
pose proof Enter as(vs & _ & L & _);rewrite(mapped_body _ _ _ _ _ _ _ _ _(proj1 Mu)Fn L)in Run.
pose proof(writer_keys hash_member _ guestFn_memcpy u t ls _(proj1 Mu)memcpy_keys Run)as K.
destruct(evaluate_invariants _ _ _ _ Run)as(_ & _ & Byte & _).
apply frozen_of_core;apply(frozen_step_reads m h0 bo arr pl rows n bs cells u t Cu).
- exact(mapped_preserved _ _ _ _ Run(Mu:mapped(set_locals ls(dec_clock u)))).
- rewrite Byte;exact Bu.
- destruct Cu as(_ & _ & (top & Top & Span) & _);exists top;split;[unfold heap_ptr_at;rewrite(K _(or_introl eq_refl));exact Top|exact Span].
- intros a Ra;exact(Keep a(read_below a Ra)).
- intros k Kin;exact(K k(or_intror Kin)).
Qed.

Lemma out_dest(u:state 64 F)x(a1 a2:exp 64)p vs o:FLOOKUP(locals u)x=Some(ValWord p) ->
extra.OPT_MMAP(eval u)[a1;a2;Var Local x]=Some vs ->nth_error vs 2=Some(ValWord o) ->o=p.
Proof.
intros Lx Av N2;cbn[extra.OPT_MMAP]in Av.
destruct(eval u a1);[|discriminate Av];destruct(eval u a2);[|discriminate Av].
cbn[eval]in Av;rewrite Lx in Av;injection Av as <-;cbn in N2;injection N2 as ->;reflexivity.
Qed.

Lemma frozen_keccak_site q args:site_shape q=true ->calls_here q(strlit "keccak256")args ->
preserves_invocation body m P q(strlit "keccak256")args.
Proof.
intros In Here u b ls rt r t At Pu Enter Run Flow.
pose proof(path_mapped _ _ _ _ Mm At)as Mu;pose proof(reached_byte_order _ _ _ _ At)as Bu.
pose proof(frozen_core_at bo arr pl rows n bs cells m h0 u Mu Bu Pu)as Cu.
destruct(writer_returns u t(strlit "keccak256")args b ls rt r(proj1 Mu)ltac:(cbn[fresh_writers map List.In];tauto)Enter Run Flow)as(ret & ->).
pose proof(proj2(writer_site_shape q _ args In Here)(or_introl eq_refl))as Sh.
destruct args as[|a1[|a2[|a3[|a4 rest]]]];try discriminate Sh;destruct a3 as[|[] x| | | | | | | | | | | | | |];try discriminate Sh.
assert(Db:dest_base(strlit "keccak256")[a1;a2;Var Local x]=Some x)by(vm_compute;reflexivity).
destruct(writer_dest_fresh m h0(proj1 Mm)H0 L0 q _ _ u x At Here Db Sh)as(p & Lx & Lo & Hi).
pose proof(reached_sponge q u At)as(Ks & Kp & As & Ap & Sp1 & Sp2).
change(w2n sponge_frontier)with 2701132496 in Sp2.
pose proof(keccak_keep u t _ b ls rt ret st pad R(proj1 Mu)Enter Ks Kp As Ap
ltac:(change(dimword 64)with 18446744073709551616;lia)ltac:(change(dimword 64)with 18446744073709551616;lia)
ltac:(intros a Ra;pose proof(read_above a Ra)as Ab;change(w2n sponge_frontier)with 2701132496 in Ab;lia)
ltac:(intros vs o Av N2;rewrite(out_dest u x a1 a2 p vs o Lx Av N2);
split;[change(w2n heap_limit)with 2952790016 in Hi;change(dimword 64)with 18446744073709551616;lia|intros a Ra;pose proof(read_below a Ra);lia])
Run)as Keep.
assert(Fn:FLOOKUP guest_table(strlit "keccak256")=Some([(strlit "p",One);(strlit "n",One);(strlit "out",One)],(function_body guestFn_keccak256,One)))
by(vm_compute;reflexivity).
pose proof Enter as(vs & _ & L & _);rewrite(mapped_body _ _ _ _ _ _ _ _ _(proj1 Mu)Fn L)in Run.
pose proof(writer_keys hash_member _ guestFn_keccak256 u t ls _(proj1 Mu)keccak_keys Run)as K.
destruct(evaluate_invariants _ _ _ _ Run)as(_ & _ & Byte & _).
apply frozen_of_core;apply(frozen_step_reads m h0 bo arr pl rows n bs cells u t Cu).
- exact(mapped_preserved _ _ _ _ Run(Mu:mapped(set_locals ls(dec_clock u)))).
- rewrite Byte;exact Bu.
- destruct Cu as(_ & _ & (top & Top & Span) & _);exists top;split;[unfold heap_ptr_at;rewrite(K _(or_introl eq_refl));exact Top|exact Span].
- exact Keep.
- intros k Kin;exact(K k(or_intror Kin)).
Qed.



End FrozenWriters.

(* ordinary_request_prefix with the fresh-buffer writers (memcpy into al_keys, keccak256 into txh,
   compute_contract_address into ct) also discharged. *)
End Qz19cc.

Module Qz19cd.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz1e Qz81 Qz5 Qz3 Qz1 Qz18 Qz2ac Qze3 Qz450 Qz23 Qz44a Qze1 Qz5d5 Qzc14 Qz31b Qz173 Qzcc3 Qz1c2 Qzd1d Qzd1b Qz8c7 Qz1393 Qz1611 Qz1613 Qzd50 Qzd4 Qz159 Qz4f Qz8f5 Qz318.
Import Qz383 Qz54 Qz1392 Qz1614 Qz109c.
Import Qz13a3 Qz1615 Qzd68 Qzd64 Qz8b7 Qz118b Qze0 Qz175 Qzf7 Qzd7f Qz679 Qz67 Qz174 Qze7 Qz382 Qz1c6 Qz8b8 Qz5ff.
Import Qz1626 Qz2e9 Qzfc Qz5fa.
Import extra.
Import Qz55 Qz473 Qz477 Qz478.
Import Qzdf Qz42.
Import Qz479.
Import Qz164a Qz161e.
Import Qzdfe.
Import Qzddd Qzd65.
Import Qz899.
Import Qz150.
Import Qz1da Qz3b5.
Import Qz8f2.
Import Qz957.
Import Qzaff Qz4a Qzb00 Qzaea.
Import Qz5bf Qz17c Qz3ad Qz5c0 Qz317 Qz600 Qz3b3 Qz3ab Qz333 Qz3ac ProtectedGlobal Qz6ac Qz628.
Import Qz6ad Qz876 Qz877 Qz32b Qz330 Qz88f Qz8f Qz7 Qz8c.
Import Qz4ff Qz32a Qz890 Qz8b9 Qz8d0 Qz4a6 Qz4a5 Qz4f9 Qz3b8 Qz31e Qz2db.
Import Qz453 Qz8d4 Qz6aa Qz6a4 Qz6a6 Qz6a5 Qz184 Qz64a Qz874.
Import Qz8cb Qz8dd Qz676.
Import Qz8de.
Import lemmas.
Import Qz8ec Qz44f Qz8eb.
Import Qz8f3 Qz8ea Qz8e6 Qz7c5 Qz8f4 Qz362 Qz883 Qze6.
Import Qz8fd Qz8fe Qz8ff Qz908 Qz8f6.
Import Qzae4 Qzae5.
Import Qzb01 Qzae6.
Import Qzb02 Qzb03 Qzb1d Qzb5f Qzb9c Qzb1e Qzb5c Qzb5b Qz82c.
Import Qzb9d Qzba0.
Import Qzc4a Qzc53 Qzc54.
Import Qz63 Qzc55 Qzc7f Qzc80 Qzc75 Qzc49.
Import Qzc81 Qzc87 Qzc85 Qzc88 Qz624.
Import Qzcab Qzcac Qzc77 Qzc63 Qzc60 Qz4fa.
Import Qzcad.
Import Qzcb0 Qzcaf Qz1c3 Qzcb3 Qzcb8.
Import Qzcb9 Qzd1f Qzd20 Qzd21 Qzd22 Qzd23.
Import Qzd45 Qzd43 Qzd41 Qzd46.
Import Qzd57 Qzd58 Qzcc1 Qzcc2.
Import Qzc0b.
Import Qzd59 Qzc0c Qzc08 Qzcca Qzcb7 Qzd5a Qzd4f Qzd52.
Import Qzc09 Qz8c5 Qzd5b Qz5ad Qzc06.
Import Qz663 Qzc07 Qz662 Qz670.
Import Qzd5e Qzd5d Qzd5f Qz8c3.
Import Qzd60 Qzd6f Qz6a8.
Import Qzd71.
Import Qz906 Qzef Qzddf Qz8c4 Qz8cc Qz8db Qz8be Qzce6.
Import Qzde0 Qza9f Qzcda Qz8d7.
Import Qzde1 Qzde5 Qzddb Qzde6.
Import Qzde7 Qzde8 Qzde9 Qzdeb Qzdec Qzdf1 Qz3b7.
Import Qzdbd Qzdbf Qzdf8 Qzdfb Qzdfc Qzd75 Qz3b1.
Import Qze12 Qze16 Qz3b4 Qz8af Qz8b2 Qzdbe.
Import Qze17 Qze18 Qzdc6 Qze01 Qz36d Qzdc8 Qz621 Qz3d2.
Import Qze04.
Import Qze42 Qze11 Qze44 Qz4e8 Qzd0e Qzdf7.
Import Qze47 Qze48 Qz36e Qze50 Qz2b5 Qz8b1.
Import Qze59.
Import Qz1988 Qz198b Qz12c1 Qz127b.
Import Qz13c1 Qz1987 Qz18a3 Qze6f Qzd0b Qz60f.
Import Qz198a.
Import Qz13cd.
Import Qze5a.
Import Qz198c.
Import Qz18a2 Qze93.
Import Qz198d Qz12d2.
Import Qz198e.
Import Qzde Qz301.
Import Qzdff.

Import Qzdc9 Qze06.

Import Qze5c Qze5d Qze5b Qz321 Qzabc Qzd78 Qze64.
Import Qzf0b.
Import Qzf43 Qz198f Qzf02 Qz2c2 Qz3de.
Import Qz1990 Qz12d5.
Import Qz1991 Qzfb0.
Import Qz172d.
Import option.
Import Qzc Qz10 Qz11 Qz1d2.
Import Qz378 Qz17a Qz17b.
Import Qz13a1 Qzd66 Qzd62 Qz13b0 Qz1397 Qz4a2 Qzbfc Qz118e.
Import Qz13ac.
Import Qz16b3 Qz1993 Qz19a0.
Import Qz19a1 Qzd61 Qz158.
Import Qz19a2.
Import Qz1010 Qz51 Qz328 Qz8b0 Qz150f Qz50.
Import asm.
Import list.
Import alist.
Import Qzc0d Qz1218 Qz150a Qz3dd Qze63 Qz2ee Qz8b4 Qz3c9 Qz3db Qz3c8 Qzf69 Qz1d3.
Import Qz19a5 Qze96.
Import Qzebc Qzeed Qzef0 Qz11ab Qz16fc Qz19a6.
Import Qz1857 Qz19a7 Qz19ab.

Import Qz19ac.
Import Qz1764.
Import Qz776 Qz8ae.
Import Qz19ad.
Import Qz1426.
Import Qz31f Qz326.
Import Qz327.
Import Qz329 Qz2ea.
Import Qz3b6.
Import Qz3b9 Qz68 Qz3ba Qz9f Qz3bc Qz4a0 Qz9d Qz2e8.
Import Qz4a1 Qza1 Qzf5 Qzd0.
Import Qz74 Qz376 Qz385 Qz384.
Import Qz4a8.
Import Qz4b7.
Import Qzacc.
Import Qzacd Qz677 Qz631.
Import Qzace.

Import Qz1732 Qz8ad Qz6f8.
Import Qz1733.

Import Qz40 Qz64 Qz4d Qz73 Qz1c5 Qz9e.
Import Qz380.
Import Qz381 Qz2e0.
Import Qz3af.
Import Qz3b0 Qz56.
Import Qz320 Qzc3.
Import Qz3b2 Qzf0.
Import Qz894.
Import Qz771 Qz89b Qz897 Qz3da Qz49e Qz896 Qz3dc.
Import Qz2c4.
Import Qz6f5 Qzdbc Qzd7b.
Import Qze13.
Import Qz14a.
Import Qz1c7 Qz2c9.
Import Qzf54 Qze14.

Import Qzf6.
Import Qz19ae.
Import Qzd76.
Import Qz5c Qz2b.
Import Qz194 Qz80 Qzc7.
Import Qz4a7.
Import Qz8da Qz8bc.
Import Qz8cf Qz8e0 Qz770.
Import Qzdfd Qz8dc Qzdc4 Qzdc5.
Import Qzac9 Qz8e5.
Import Qzdc3.
Import Qzf0c Qz89a.

Import Qzcc4.
Import Qzbfd Qzcbc.
Import Qzaa1 Qzccb.
Import Qz895.
Import Qzccf Qzccc.
Import Qz19af Qzce5 Qzcec Qz19b0 Qz19b1 Qz19b2 Qzcdf.
Import Qzc84 Qz625.
Import Qzcc7 Qzcc6 Qz5bd Qzc74.
Import Qzcc9 Qz8e9 Qz8e8 Qzab6.
Import Qzce7.
Import Qz19b3.
Import Qz19b4.
Import Qze15.
Import Qz4fd Qz1c Qz9a.
Import Qz891 Qz893 Qz892.
Import Qz62d Qz602 Qz630.
Import Qz5f9.
Import ffi.
Import Qz323.
Import Qzd77 Qzdf9.
Import Qzdfa.
Import Qz8c6 Qz8c9 Qz8ca.
Import Qz66f.
Import Qza9d.
Import Qza9e.
Import Qzaa0.
Import Qz8d8 Qz8d6.
Import Qzab8 Qz8ce.
Import Qzaca Qzacb Qz785.
Import Qz4f8 Qz7ce Qz170 Qzab7.
Import Qz61c Qz5ba.
Import Qzad1.
Import Qzccd Qzcbb.
Import Qzdea.
Import Qz97b.
Import Qz87 Qz4e Qz2ef Qz334 Qz76.

Import Qz335 Qz88 Qz11c Qz7b.
Import Qz336 Qz337 Qz369 Qz7e Qz2d7 Qz2b0 Qz7c Qz2b1 Qz207 Qz7f.
Import Qz365.
Import Qz393.
Import Qz35d Qz364 Qz65 Qz2.
Import Qz394.
Import Qz395 Qz396.
Import Qz82 Qz26 Qz398 Qz38b Qz30a.
Import Qz399 Qz79.
Import Qz39a Qz39c Qz39b Qz39d Qz39e.
Import Qz39f.
Import Qz3a0 Qz3a1 Qz3a2.
Import Qz3a3.
Import Qz3a4 Qz3a5 Qz35c.
Import Qz3a6 Qz3a9 Qz93.
Import Qz3e9 Qz3e8 Qz3ea Qz3eb Qz30f Qz309.
Import Qz3ec Qz443 Qz446 Qz447.
Import Qz448 Qz449 Qz411 Qz440.
Import Qz44e Qz44d Qz44b.
Import Qz2f0 Qz2f1.
Import Qz332 Qz2f2 Qz319.
Import Qz455 Qz454.
Import Qz31a Qz31c Qz31d.
Import Qz601 Qz607 Qz5be Qz606 Qz5bc.
Import Qz608.
Import Qz609 Qz623.

Import Qz4f6 Qz197 Qz389.
Import Qz4f7 Qz19b Qz75 Qz90.
Import Qz199 Qz19d Qz37f.
Import Qz4fb Qz4fc Qz415.
Import Qz4fe.

Import Qzce0.
Import Qzcbf.
Import Qzce1.
Import Qz154 Qz629.
Import Qz62f.

Import Qz632 Qz645 Qz646 Qz640 Qz5ae Qz189 Qz16b.
Import Qz647 Qz649 Qz648.
Import Qz50e.
Import Qz5af Qz54b.
Import Qz64b Qz64c.
Import Qz5b9.
Import Qz64d Qz515 Qz5b7.
Import Qz653 Qz652.
Import Qz654 Qz659.
Import Qz65a Qz672.
Import Qz673 Qz153.
Import Qz674 Qz14e Qz521 Qz151 Qz527 Qz560 Qz585 Qz549 Qz535 Qz581 Qz51e.
Import Qz675 Qz8bf Qz690.
Import Qz66e Qz671.
Import Qz8c0.

Import Qz693.


Import Qz8c2.
Import Qzd5c.
Import Qz19b6 Qz19b5.
Import Qzd63.
Import Qzdda Qzcee Qzd14 Qzd13.
Import Qzcba Qzcbd.
Import Qzcbe.

Import Qz176d.
Import Qz19b7.

Import Qze97 Qzf19 Qz6fe Qzcfc.
Import Qzc72.
Import Qz19b8.
Import Qz10e0 Qz10e2 Qz10e1 Qz107e.

Import Qz111f Qz114b Qz114a Qz1180 Qz1390 Qz1391 Qz10e3 Qzc65 Qzc70 Qz5f7 Qze78 Qzce2 Qzc01 Qzcd7.
Import Qz116d Qzd54 Qz1147.
Import Qz10e9.
Import Qz19b9.

Import Qz87a.
Import Qz10e4 Qzed2.
Import Qz19bb.


Import Qz2da.
Import Qz2dc Qz2dd.
Import Qz2de.
Import Qz2f3.
Import Qz313 Qz314 Qz315.
Import Qz316.
Import Qz35.
Import Qz3e5.
Import Qz3e6 Qz2c5.
Import Qz3e7 Qz461.
Import Qz325.
Import Qz462 Qz148 Qzf2 Qz16f.
Import Qz463 Qz465.
Import Qz466 Qz468 Qz467.
Import Qz1b4 Qz1b3 Qz3e1.
Import Qz469 Qz46d.
Import Qz1b0 Qz471 Qz472 Qz46f Qz46c Qz1a9.

Import Qz2c Qz3e4.
Import Qz474.
Import Qz475 Qz476.

Import Qz38e Qz392 Qz959 Qz388 Qz2b6.
Import Qz95a Qz95b Qz95e.
Import Qzd47 Qzaf0 Qzcd1 Qzc02.
Import Qzd48 Qzd4b Qzd19 Qzd1e Qz8bd Qzcea Qzcd0 Qzd4e.
Import Qzc05.
Import Qz19bf Qz19c0 Qz19cc Qz19bd Qz19be Qz161e Qz1643 Qz1197 Qzfc Qze0 Qz1623 Qz4f5 Qz60c Qz615 Qz5f3 Qz478 Qz479 Qz41a Qz44f Qz31b Qz164a.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.

(* The ordinary prefix split at `var aa = htab_new(20,64)`: the frozen spine runs over the body cut at that binding,
   and the warming tail from the binding to invoke_message is a separate obligation. *)
Definition aa_binding(p:prog 64):=match p with DecCall k _ f _ _=>bool_decide(k=strlit "aa") && bool_decide(f=strlit "htab_new")|_=>false end.
Definition mark_aa p:=process_message_binding p || aa_binding p.
Local Abbreviation full:=(transaction_after_fresh false).
Local Abbreviation body:=(before_mark process_message_binding(transaction_after_fresh false)).
Local Abbreviation body_aa:=(before_mark mark_aa(transaction_after_fresh false)).
Local Abbreviation sites_aa:=(spine_sites prefix_leaf mark_aa body_aa).
Example body_aa_cut:body_aa=before_mark mark_aa body.
Proof. vm_compute;reflexivity. Qed.











(* path_preserves for a cut body under any mark that only looks at the head of a node. *)
Section CutSpine.
Context {F:Type}(root:prog 64)(start:state 64 F)(P:state 64 F->Prop)(mark:prog 64->bool).
Hypothesis frame:forall s t,state_frame t=state_frame s ->P s ->P t.
Hypothesis head_dec:forall k sh e b b',mark(Dec k sh e b)=mark(Dec k sh e b').
Hypothesis head_seq:forall a b b',mark(Seq a b)=mark(Seq a b').
Hypothesis head_call:forall k sh f args b b',mark(DecCall k sh f args b)=mark(DecCall k sh f args b').
Variable target:prog 64.
Theorem cut_path_preserves_head u p s:caller_path mark target u p s ->
reached root start(before_mark mark p)s ->spine_ok root start P mark(before_mark mark p) ->P s ->P u.
Proof.
induction 1 as[Mk|k sh e b s v Mk Ev Sh Path IH|a b s mid Mk Ev Path IH|k sh f args q s pc ls rt v mid Mk Enter Ev S1 S2 Path IH];
intros At Ok Ps.
- exact Ps.
- cbn[before_mark]in At,Ok;rewrite Mk in At,Ok;cbn[spine_ok]in Ok;rewrite(head_dec k sh e _ b),Mk in Ok.
apply IH;[eapply reached_child;[exact At|eapply dec_run;eassumption]|exact Ok|].
apply(frame s);[reflexivity|exact Ps].
- cbn[before_mark]in At,Ok;rewrite Mk in At,Ok;cbn[spine_ok]in Ok;rewrite(head_seq a _ b),Mk in Ok;destruct Ok as(A & B).
apply IH;[eapply reached_child;[exact At|eapply seq_right_run;exact Ev]|exact B|].
exact(A s None mid(reached_child _ _ _ _ _ _ At(seq_left_run _ _ _))Ps Ev I).
- cbn[before_mark]in At,Ok;rewrite Mk in At,Ok;cbn[spine_ok]in Ok;rewrite(head_call k sh f args _ q),Mk in Ok;destruct Ok as(A & B).
apply IH;[eapply reached_child;[exact At|eapply continuation_run;eassumption]|exact B|].
apply(frame mid);[reflexivity|].
exact(A s pc ls rt _ mid At Ps Enter Ev I).
Qed.
End CutSpine.

(* A caller path to invoke_message either avoids the aa binding or passes through it. *)



(* Reaching a node of the aa-cut body reaches a node of the invoke-cut body. *)
Lemma reached_aa_image {F}(m:state 64 F)q u:reached body_aa m q u ->exists src,reached body m src u /\cut_image mark_aa src q.
Proof.
rewrite body_aa_cut;intros R.
remember(before_mark mark_aa body)as r eqn:Er;revert Er.
induction R as[|a v b t At IH Step];intros Er.
- exists body;split;[apply reached_root|right;exact Er].
- destruct(IH Er)as(site & Path & Rel);destruct(cut_child _ _ _ _ _ _ Rel Step)as(next & Edge & More).
exists next;split;[eapply reached_child;eassumption|exact More].
Qed.
Lemma reached_aa_store {F}(m:state 64 F)a v u:reached body_aa m(panLang.Store a v)u ->reached body m(panLang.Store a v)u.
Proof.
intros R;destruct(reached_aa_image m _ u R)as(src & Path & [->|E]);[exact Path|].
destruct src;cbn[before_mark]in E;destruct(mark_aa _);try discriminate E;injection E as -> ->;exact Path.
Qed.









Lemma split_reached_clock {F}root(s:state 64 F)q u:reached root s q u ->clock u<=clock s.
Proof. induction 1 as[|p v q u R IH Step];[lia|pose proof(child_clock_bound _ _ _ _ Step);lia]. Qed.

(* ordinary_request_prefix from the frozen obligations of the aa-cut spine and the warming tail. *)



(* The prefix obligations discharged with the frozen site lemmas; the warming tail stays explicit. *)
End Qz19cd.

Module Qz19ce.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz1e Qz81 Qz5 Qz3 Qz1 Qz18 Qz2ac Qze3 Qz450 Qz23 Qz44a Qze1 Qz5d5 Qzc14 Qz31b Qz173 Qzcc3 Qz1c2 Qzd1d Qzd1b Qz8c7 Qz1393 Qz1611 Qz1613 Qzd50 Qzd4 Qz159 Qz4f Qz8f5 Qz318.
Import Qz383 Qz54 Qz1392 Qz1614 Qz109c.
Import Qz13a3 Qz1615 Qzd68 Qzd64 Qz8b7 Qz118b Qze0 Qz175 Qzf7 Qzd7f Qz679 Qz67 Qz174 Qze7 Qz382 Qz1c6 Qz8b8 Qz5ff.
Import Qz1626 Qz2e9 Qzfc Qz5fa.
Import extra.
Import Qz55 Qz473 Qz477 Qz478.
Import Qzdf Qz42.
Import Qz479.
Import Qz164a Qz161e.
Import Qzdfe.
Import Qzddd Qzd65.
Import Qz899.
Import Qz150.
Import Qz1da Qz3b5.
Import Qz8f2.
Import Qz957.
Import Qzaff Qz4a Qzb00 Qzaea.
Import Qz5bf Qz17c Qz3ad Qz5c0 Qz317 Qz600 Qz3b3 Qz3ab Qz333 Qz3ac ProtectedGlobal Qz6ac Qz628.
Import Qz6ad Qz876 Qz877 Qz32b Qz330 Qz88f Qz8f Qz7 Qz8c.
Import Qz4ff Qz32a Qz890 Qz8b9 Qz8d0 Qz4a6 Qz4a5 Qz4f9 Qz3b8 Qz31e Qz2db.
Import Qz453 Qz8d4 Qz6aa Qz6a4 Qz6a6 Qz6a5 Qz184 Qz64a Qz874.
Import Qz8cb Qz8dd Qz676.
Import Qz8de.
Import lemmas.
Import Qz8ec Qz44f Qz8eb.
Import Qz8f3 Qz8ea Qz8e6 Qz7c5 Qz8f4 Qz362 Qz883 Qze6.
Import Qz8fd Qz8fe Qz8ff Qz908 Qz8f6.
Import Qzae4 Qzae5.
Import Qzb01 Qzae6.
Import Qzb02 Qzb03 Qzb1d Qzb5f Qzb9c Qzb1e Qzb5c Qzb5b Qz82c.
Import Qzb9d Qzba0.
Import Qzc4a Qzc53 Qzc54.
Import Qz63 Qzc55 Qzc7f Qzc80 Qzc75 Qzc49.
Import Qzc81 Qzc87 Qzc85 Qzc88 Qz624.
Import Qzcab Qzcac Qzc77 Qzc63 Qzc60 Qz4fa.
Import Qzcad.
Import Qzcb0 Qzcaf Qz1c3 Qzcb3 Qzcb8.
Import Qzcb9 Qzd1f Qzd20 Qzd21 Qzd22 Qzd23.
Import Qzd45 Qzd43 Qzd41 Qzd46.
Import Qzd57 Qzd58 Qzcc1 Qzcc2.
Import Qzc0b.
Import Qzd59 Qzc0c Qzc08 Qzcca Qzcb7 Qzd5a Qzd4f Qzd52.
Import Qzc09 Qz8c5 Qzd5b Qz5ad Qzc06.
Import Qz663 Qzc07 Qz662 Qz670.
Import Qzd5e Qzd5d Qzd5f Qz8c3.
Import Qzd60 Qzd6f Qz6a8.
Import Qzd71.
Import Qz906 Qzef Qzddf Qz8c4 Qz8cc Qz8db Qz8be Qzce6.
Import Qzde0 Qza9f Qzcda Qz8d7.
Import Qzde1 Qzde5 Qzddb Qzde6.
Import Qzde7 Qzde8 Qzde9 Qzdeb Qzdec Qzdf1 Qz3b7.
Import Qzdbd Qzdbf Qzdf8 Qzdfb Qzdfc Qzd75 Qz3b1.
Import Qze12 Qze16 Qz3b4 Qz8af Qz8b2 Qzdbe.
Import Qze17 Qze18 Qzdc6 Qze01 Qz36d Qzdc8 Qz621 Qz3d2.
Import Qze04.
Import Qze42 Qze11 Qze44 Qz4e8 Qzd0e Qzdf7.
Import Qze47 Qze48 Qz36e Qze50 Qz2b5 Qz8b1.
Import Qze59.
Import Qz1988 Qz198b Qz12c1 Qz127b.
Import Qz13c1 Qz1987 Qz18a3 Qze6f Qzd0b Qz60f.
Import Qz198a.
Import Qz13cd.
Import Qze5a.
Import Qz198c.
Import Qz18a2 Qze93.
Import Qz198d Qz12d2.
Import Qz198e.
Import Qzde Qz301.
Import Qzdff.

Import Qzdc9 Qze06.

Import Qze5c Qze5d Qze5b Qz321 Qzabc Qzd78 Qze64.
Import Qzf0b.
Import Qzf43 Qz198f Qzf02 Qz2c2 Qz3de.
Import Qz1990 Qz12d5.
Import Qz1991 Qzfb0.
Import Qz172d.
Import option.
Import Qzc Qz10 Qz11 Qz1d2.
Import Qz378 Qz17a Qz17b.
Import Qz13a1 Qzd66 Qzd62 Qz13b0 Qz1397 Qz4a2 Qzbfc Qz118e.
Import Qz13ac.
Import Qz16b3 Qz1993 Qz19a0.
Import Qz19a1 Qzd61 Qz158.
Import Qz19a2.
Import Qz1010 Qz51 Qz328 Qz8b0 Qz150f Qz50.
Import asm.
Import list.
Import alist.
Import Qzc0d Qz1218 Qz150a Qz3dd Qze63 Qz2ee Qz8b4 Qz3c9 Qz3db Qz3c8 Qzf69 Qz1d3.
Import Qz19a5 Qze96.
Import Qzebc Qzeed Qzef0 Qz11ab Qz16fc Qz19a6.
Import Qz1857 Qz19a7 Qz19ab.

Import Qz19ac.
Import Qz1764.
Import Qz776 Qz8ae.
Import Qz19ad.
Import Qz1426.
Import Qz31f Qz326.
Import Qz327.
Import Qz329 Qz2ea.
Import Qz3b6.
Import Qz3b9 Qz68 Qz3ba Qz9f Qz3bc Qz4a0 Qz9d Qz2e8.
Import Qz4a1 Qza1 Qzf5 Qzd0.
Import Qz74 Qz376 Qz385 Qz384.
Import Qz4a8.
Import Qz4b7.
Import Qzacc.
Import Qzacd Qz677 Qz631.
Import Qzace.

Import Qz1732 Qz8ad Qz6f8.
Import Qz1733.

Import Qz40 Qz64 Qz4d Qz73 Qz1c5 Qz9e.
Import Qz380.
Import Qz381 Qz2e0.
Import Qz3af.
Import Qz3b0 Qz56.
Import Qz320 Qzc3.
Import Qz3b2 Qzf0.
Import Qz894.
Import Qz771 Qz89b Qz897 Qz3da Qz49e Qz896 Qz3dc.
Import Qz2c4.
Import Qz6f5 Qzdbc Qzd7b.
Import Qze13.
Import Qz14a.
Import Qz1c7 Qz2c9.
Import Qzf54 Qze14.

Import Qzf6.
Import Qz19ae.
Import Qzd76.
Import Qz5c Qz2b.
Import Qz194 Qz80 Qzc7.
Import Qz4a7.
Import Qz8da Qz8bc.
Import Qz8cf Qz8e0 Qz770.
Import Qzdfd Qz8dc Qzdc4 Qzdc5.
Import Qzac9 Qz8e5.
Import Qzdc3.
Import Qzf0c Qz89a.

Import Qzcc4.
Import Qzbfd Qzcbc.
Import Qzaa1 Qzccb.
Import Qz895.
Import Qzccf Qzccc.
Import Qz19af Qzce5 Qzcec Qz19b0 Qz19b1 Qz19b2 Qzcdf.
Import Qzc84 Qz625.
Import Qzcc7 Qzcc6 Qz5bd Qzc74.
Import Qzcc9 Qz8e9 Qz8e8 Qzab6.
Import Qzce7.
Import Qz19b3.
Import Qz19b4.
Import Qze15.
Import Qz4fd Qz1c Qz9a.
Import Qz891 Qz893 Qz892.
Import Qz62d Qz602 Qz630.
Import Qz5f9.
Import ffi.
Import Qz323.
Import Qzd77 Qzdf9.
Import Qzdfa.
Import Qz8c6 Qz8c9 Qz8ca.
Import Qz66f.
Import Qza9d.
Import Qza9e.
Import Qzaa0.
Import Qz8d8 Qz8d6.
Import Qzab8 Qz8ce.
Import Qzaca Qzacb Qz785.
Import Qz4f8 Qz7ce Qz170 Qzab7.
Import Qz61c Qz5ba.
Import Qzad1.
Import Qzccd Qzcbb.
Import Qzdea.
Import Qz97b.
Import Qz87 Qz4e Qz2ef Qz334 Qz76.

Import Qz335 Qz88 Qz11c Qz7b.
Import Qz336 Qz337 Qz369 Qz7e Qz2d7 Qz2b0 Qz7c Qz2b1 Qz207 Qz7f.
Import Qz365.
Import Qz393.
Import Qz35d Qz364 Qz65 Qz2.
Import Qz394.
Import Qz395 Qz396.
Import Qz82 Qz26 Qz398 Qz38b Qz30a.
Import Qz399 Qz79.
Import Qz39a Qz39c Qz39b Qz39d Qz39e.
Import Qz39f.
Import Qz3a0 Qz3a1 Qz3a2.
Import Qz3a3.
Import Qz3a4 Qz3a5 Qz35c.
Import Qz3a6 Qz3a9 Qz93.
Import Qz3e9 Qz3e8 Qz3ea Qz3eb Qz30f Qz309.
Import Qz3ec Qz443 Qz446 Qz447.
Import Qz448 Qz449 Qz411 Qz440.
Import Qz44e Qz44b.
Import Qz2f0 Qz2f1.
Import Qz332 Qz2f2 Qz319.
Import Qz455.
Import Qz31a Qz31c Qz31d.
Import Qz601 Qz607 Qz5be Qz606 Qz5bc.
Import Qz608.
Import Qz609 Qz623.

Import Qz4f6 Qz197 Qz389.
Import Qz4f7 Qz19b Qz75 Qz90.
Import Qz199 Qz19d Qz37f.
Import Qz4fb Qz4fc Qz415.
Import Qz4fe.

Import Qzce0.
Import Qzcbf.
Import Qzce1.
Import Qz154 Qz629.
Import Qz62f.

Import Qz632 Qz645 Qz646 Qz640 Qz5ae Qz189 Qz16b.
Import Qz647 Qz649 Qz648.
Import Qz50e.
Import Qz5af Qz54b.
Import Qz64b Qz64c.
Import Qz5b9.
Import Qz64d Qz515 Qz5b7.
Import Qz653 Qz652.
Import Qz654 Qz659.
Import Qz65a Qz672.
Import Qz673 Qz153.
Import Qz674 Qz14e Qz521 Qz151 Qz527 Qz560 Qz585 Qz549 Qz535 Qz581 Qz51e.
Import Qz675 Qz8bf Qz690.
Import Qz66e Qz671.
Import Qz8c0.

Import Qz693.


Import Qz8c2.
Import Qzd5c.
Import Qz19b6 Qz19b5.
Import Qzd63.
Import Qzdda Qzcee Qzd14 Qzd13.
Import Qzcba Qzcbd.
Import Qzcbe.

Import Qz176d.
Import Qz19b7.

Import Qze97 Qzf19 Qz6fe Qzcfc.
Import Qzc72.
Import Qz19b8.
Import Qz10e0 Qz10e2 Qz10e1 Qz107e.

Import Qz111f Qz114b Qz114a Qz1180 Qz1390 Qz1391 Qz10e3 Qzc65 Qzc70 Qze78 Qzce2 Qzc01 Qzcd7.
Import Qz116d Qzd54 Qz1147.
Import Qz10e9.
Import Qz19b9.

Import Qz87a.
Import Qz10e4 Qzed2.
Import Qz19bb.
Import Qz5f3.
Import Qz60c.
Import Qz2da.
Import Qz2dc Qz2dd.
Import Qz2de.
Import Qz2f3.
Import Qz313 Qz314 Qz315.
Import Qz316.
Import Qz35.
Import Qz3e5.
Import Qz3e6 Qz2c5.
Import Qz3e7 Qz461.
Import Qz325.
Import Qz462 Qz148 Qzf2 Qz16f.
Import Qz463 Qz465.
Import Qz466 Qz468 Qz467.
Import Qz1b4 Qz1b3 Qz3e1.
Import Qz469 Qz46d.
Import Qz1b0 Qz471 Qz472 Qz46f Qz46c Qz1a9.

Import Qz2c Qz3e4.
Import Qz474.
Import Qz475 Qz476.

Import Qz38e Qz392 Qz959 Qz388 Qz2b6.
Import Qz95a Qz95b Qz95e.
Import Qzd47 Qzaf0 Qzcd1 Qzc02.
Import Qzd48 Qzd4b Qzd19 Qzd1e Qz8bd Qzcea Qzcd0 Qzd4e.
Import Qzc05.
Import Qz19cd Qz19bf Qz19c0 Qz19cc Qz19bd Qz19be Qz161e Qz1643 Qz1197 Qzfc Qze0 Qz1623 Qz479 Qz41a Qz44f Qz6a4 Qz676 Qzc06 Qz11b5 Qz5f7 Qz63 Qz31b Qz44a Qz1e Qz459 Qz453 Qz5d5 Qz454 Qz330 Qz44d.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.

(* The warming tail of the ordinary prefix: the aa constructor at the concrete binding. *)
Fixpoint first_mark(mk:prog 64->bool)(p:prog 64):option(prog 64):=
if mk p then Some p else match p with Dec _ _ _ b=>first_mark mk b|Seq _ b=>first_mark mk b|DecCall _ _ _ _ b=>first_mark mk b|_=>None end.
Lemma caller_path_first {F}mk target(u:state 64 F)p s:caller_path mk target u p s ->first_mark mk p=Some target.
Proof.
induction 1 as[Mk|k sh e b s v Mk _ _ _ IH|a b s mid Mk _ _ IH|k sh f args q s pc ls rt v mid Mk _ _ _ _ _ IH];
destruct target;cbn[first_mark]in*;try rewrite Mk;try rewrite Mk in IH;try reflexivity;exact IH.
Qed.
Local Abbreviation full:=(transaction_after_fresh false).
Definition aa_node:=Eval vm_compute in match first_mark mark_aa(transaction_after_fresh false)with Some p=>p|None=>panLang.Skip end.
Definition aa_cont:=match aa_node with DecCall _ _ _ _ c=>c|_=>panLang.Skip end.


Example aa_node_shape:aa_node=DecCall(strlit "aa")One(strlit "htab_new")(constructor_operands 20 32)aa_cont.
Proof. vm_compute;reflexivity. Qed.

Section Constructor.
Context {F:Type}(m:state 64 F)(h0:word 64)(bo arr pl rows n bs:word 64)(cells:word 64->Prop).
Hypothesis Mm:mapped m.
Hypothesis H0:heap_ptr_at m h0.
Hypothesis Im:transaction_request_invariant bo arr pl rows n bs cells m.
Local Abbreviation P:=(frozen bo arr pl rows n bs cells m h0).



End Constructor.

(* TAIL of ordinary_prefix_split_writers from the level-2 obligation after the aa constructor. *)
Lemma reached_clock {F}root(s:state 64 F)q u:reached root s q u ->clock u<=clock s.
Proof. induction 1 as[|p v q u R IH Step];[lia|pose proof(child_clock_bound _ _ _ _ Step);lia]. Qed.



Local Abbreviation body_aa:=(before_mark mark_aa(transaction_after_fresh false)).
Local Abbreviation sites_aa:=(spine_sites prefix_leaf mark_aa body_aa).
(* ordinary_request_prefix with the aa constructor discharged: the tail obligation starts after the binding,
   with the table address fixed and the table freshly created. *)
End Qz19ce.

Module Qz19cf.
Import Base Classical.
Import words.
Import panSem.
Import Qzd65 Qzc08 Qzc09 Qz670 Qzc0c Qz184 Qz6a5.
Open Scope N_scope.

Lemma warm_pair_from_coverage {F}(s:state 64 F)hp msg first ak (stop:word 64) aa_row ak_row:
table_address aa_row=first ->table_address ak_row=ak ->w2n first+88<=w2n ak ->
table_bytes aa_row=20 ->table_stride aa_row=24 ->table_bytes ak_row=52 ->table_stride ak_row=56 ->
leaf_table_slot s msg 152 first ->leaf_table_slot s msg 160 ak ->
instance_ready s hp aa_row ->instance_ready s hp ak_row ->
apart_from(fun b len=>b=ak /\len=w2n stop-w2n ak)aa_row ->
(forall b len,instance_segments ak_row b len ->w2n b+len<=w2n stop) ->
List.Forall2(represents_block_row s msg)message_access_rows [aa_row;ak_row] /\
instance_group s hp(fun _ _=>False)[aa_row;ak_row] /\
List.NoDup(map table_address[aa_row;ak_row]) /\
forall r,List.In r[aa_row;ak_row] ->w2n first<=w2n(table_address r).
Proof.
intros Addr KeyAddr Order Width Sz KeyWidth KeySz AaSlot AkSlot A K Apart End.
assert(Ne:table_address aa_row<>table_address ak_row)by(rewrite Addr,KeyAddr;intros ->;lia).
assert(Cross:apart_from(instance_segments ak_row)aa_row).
{ intros b len d size Seg D;pose proof(proj1(instance_span s hp ak_row b len K Seg))as Begin.
rewrite KeyAddr in Begin;pose proof(End b len Seg).
destruct(Apart ak (w2n stop-w2n ak)d size (conj eq_refl eq_refl) D);unfold segment_apart;lia. }
split.
- unfold message_access_rows;constructor;[unfold represents_block_row;rewrite Addr;auto|].
constructor;[unfold represents_block_row;rewrite KeyAddr;auto|constructor].
- split.
+ split.
* intros r [<-|[<-|[]]];split;try assumption;intros b len d size [].
* intros r q [<-|[<-|[]]] [<-|[<-|[]]] N;try congruence;[exact Cross|exact(apart_instances _ _ Cross)].
+ split.
* cbn[map];constructor;[cbn[List.In];intuition congruence|constructor;[cbn[List.In];tauto|constructor]].
* intros r [<-|[<-|[]]];rewrite ?Addr,?KeyAddr;lia.
Qed.
End Qz19cf.

Module Qz19d0.
Import Base Classical.
Import words alignment.
Import panSem.
Import Qzc08 Qzc09 Qz670 Qzd5b Qzd62 Qzc0c Qzd5c.
Open Scope N_scope.

(* The last address insertion may allocate arrays beyond the key table.
   The two warm tables need pairwise separation, without an ordering of their arrays. *)
Lemma join_warmed_groups {F}(s:state 64 F) fence first top owns old warm:
instance_group s fence owns old ->List.NoDup(map table_address old) ->
(forall b len,owns b len ->w2n b+len<=w2n fence) ->w2n fence<=w2n first ->w2n first<=w2n top ->
instance_group s top (fun _ _=>False) warm ->List.NoDup(map table_address warm) ->
(forall r,List.In r warm ->w2n first<=w2n(table_address r)) ->
instance_group s top (add_interval owns fence first)(old++warm) /\List.NoDup(map table_address(old++warm)).
Proof.
intros (Old & OldPairs) NoOld Range Before After (Warm & WarmPairs) NoWarm WarmFloor.
assert(End:forall r b len,List.In r old ->instance_segments r b len ->w2n b+len<=w2n fence)
by(intros r b len I Seg;exact(proj2(instance_span s fence r b len(proj1(Old r I))Seg))).
assert(Begin:forall r b len,List.In r warm ->instance_segments r b len ->w2n first<=w2n b)
by(intros r b len I Seg;pose proof(WarmFloor r I);pose proof(proj1(instance_span s top r b len(proj1(Warm r I))Seg));lia).
assert(Cross:forall r q,List.In r old ->List.In q warm ->apart_from(instance_segments r)q).
{ intros r q I J b len d size R Q;left;pose proof(End r b len I R);pose proof(Begin q d size J Q);lia. }
split.
- split.
+ intros r Member;apply in_app_or in Member as[O|W].
* split;[exact(instance_grow_floor s fence top r(proj1(Old r O)) ltac:(lia))|].
intros b len d size [Reg|[-> ->]] Seg;[exact(proj2(Old r O)b len d size Reg Seg)|right;exact(End r d size O Seg)].
* split;[exact(proj1(Warm r W))|].
intros b len d size R Seg;left;pose proof(Begin r d size W Seg);destruct R as[R|(-> & ->)];[specialize(Range b len R)|];lia.
+ intros r q R Q Ne;apply in_app_or in R as[R|R];apply in_app_or in Q as[Q|Q].
* exact(OldPairs r q R Q Ne).
* exact(apart_instances _ _ (Cross r q R Q)).
* exact(Cross q r Q R).
* exact(WarmPairs r q R Q Ne).
- rewrite map_app;apply NoDup_app;repeat split;try assumption.
intros addr L R;apply in_map_iff in L as(r & <- & I);apply in_map_iff in R as(q & Eq & J).
specialize(End r (table_address r) 88 I ltac:(left;split;reflexivity)).
pose proof(WarmFloor q J);rewrite Eq in *;lia.
Qed.
End Qz19d0.

Module Qz19d1.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Parameters.
Import Qz19d0 Qzd64 Qz1620 Qz1621 Qzd66 Qzd65 Qz670 Qzc08 Qzd5d Qz8c5 Qzc0c Qz8b7 Qzd62 Qzd5e Qz159 Qzc09 Qz114c Qzddb Qzd5b Qz4a Qz6aa Qz4f Qz6a5.
Open Scope N_scope.

Definition cold_message_rows {F}(s:state 64 F)bs tx fence:=
exists old fresh,List.Forall2(represents_block_row s bs)(block_rows++[account_index_table])old /\
List.Forall2(represents_block_row s tx)tx_rows fresh /\
forall r,List.In r(old++fresh) ->instance_ready s fence r.

Theorem own_warmed_interval_with_rows {F}(e site:state 64 F)bs pl rows n bo arr tx log buf msg fence first top warm base:
let builder:=BuilderKeyBuffer buf in
active_block_transaction_tables e bs pl rows n bo arr tx log builder ->
(forall hp old fresh,
List.Forall2(represents_block_row e bs)(block_rows++[account_index_table])old ->
List.Forall2(represents_block_row e tx)tx_rows fresh ->
instance_group e hp(plus_tx_record(withdrawal_block_regions bs pl rows n log bo arr builder tx)tx)(old++fresh) ->
receipt_separated_items base arr(old++fresh)) ->heap_ptr_at e fence ->
heap_ptr_at site top ->aligned 3 top ->w2n top<=w2n heap_limit ->
88<=w2n base ->w2n base<=w2n arr ->w2n arr+128<=w2n fence ->
w2n fence<=w2n msg ->w2n msg+176<=w2n first ->w2n first+88<=w2n top ->
memaddrs site=memaddrs e ->be site=be e ->
FLOOKUP(globals site)(strlit "bs")=FLOOKUP(globals e)(strlit "bs") ->
FLOOKUP(globals site)(strlit "ts")=FLOOKUP(globals e)(strlit "ts") ->
(forall x,w2n bs<=w2n x ->w2n x+8<=w2n fence ->memory site x=memory e x) ->
List.Forall2(represents_block_row site msg)message_access_rows warm ->
instance_group site top(fun _ _=>False)warm ->List.NoDup(map table_address warm) ->
(forall r,List.In r warm ->w2n first<=w2n(table_address r)) ->
message_tables_owning site bs tx msg fence first
(with_receipt_region(message_table_regions bs pl rows n bo arr tx log builder fence first)base arr) /\ cold_message_rows site bs tx fence.
Proof.
intros builder (h & old & fresh & H & A & L & Before & End & B & T & Bl & Tr & ND & G & Bounds)
Gap Fence Top Al Hi Bo Arr Fits Msg Base Last Dom Byte BG TG Keep Bind Warm Unique Low.
pose proof(eq_trans(eq_sym H)Fence)as Eq;injection Eq as <-.
set(reg:=plus_tx_record(withdrawal_block_regions bs pl rows n log bo arr builder tx)tx)in *.
pose proof(Gap h old fresh Bl Tr G)as ReceiptGap.
assert(Cells:forall item b len a,List.In item(old++fresh) ->instance_segments item b len ->
contained_word b len a ->memory site a=memory e a).
{ intros item b len a In Seg [Lo Up];destruct(proj1 G item In)as(Ready & Apart).
destruct(instance_span e h item b len Ready Seg)as(Begin & Stop).
assert(Prefix:segment_apart(n2w 88)(w2n bs+80-88)b len)
by(apply Apart;[left;unfold withdrawal_block_regions;right;right;right;right;right;auto|exact Seg]).
unfold segment_apart in Prefix;change(w2n(n2w 88:word 64))with 88 in Prefix.
pose proof(proj1 Ready);unfold sourceBase in *;destruct Prefix;apply Keep;lia. }
destruct(table_groups_data_frame e site h h bs pl rows n bo arr tx log builder old fresh Bl Tr G (N.le_refl _)
ltac:(pose proof(w2n_lt h);lia) ltac:(pose proof(w2n_lt h);lia) Dom Byte
ltac:(split;[exact Dom|intros x [Lo Up];apply Keep;lia]) ltac:(split;[exact Dom|intros x [Lo Up];apply Keep;lia])
Cells)as(BlS & TrS & Old).
assert(Range:forall b len,with_receipt_region reg base arr b len ->88<=w2n b /\24<=len /\w2n b+len<=w2n h).
{ intros b len [I|(-> & ->)];[exact(Bounds b len I)|unfold receipt_region_size;lia]. }
destruct(join_warmed_groups site h first top (with_receipt_region reg base arr)(old++fresh) warm
(extend_receipt_group site h reg _ base arr Old ReceiptGap) ND (fun b len O=>proj2(proj2(Range b len O)))
ltac:(lia) ltac:(lia) Warm Unique Low)as(Full & Names).
split.
2:{ exists old,fresh;split;[exact BlS|split;[exact TrS|]].
intros r I;exact(proj1(proj1 Old r I)). }
exists top,old,fresh,warm;split;[exact Top|split;[exact Al|split;[exact Hi|split;[exact Before|split;[exact End|split;[exact Msg|split;[exact Base|split;[exact Last|]]]]]]]].
split;[rewrite BG;exact B|split;[rewrite TG;exact T|split;[exact BlS|split;[exact TrS|split;[exact Bind|split;[|split;[exact Names|]]]]]]].
- split;[|exact(proj2 Full)];intros item I;destruct(proj1 Full item I)as(R & Apart);split;[exact R|].
intros b len d size [[O|New]|Rec] Sg;apply(Apart b len d size);try exact Sg;unfold add_interval,with_receipt_region;tauto.
- intros b len [[O|(-> & ->)]|Rec];[pose proof(Bounds b len O)| |pose proof(Range b len (or_intror Rec))];try lia.
Qed.








Definition warmed_message_tables {F}(site:state 64 F)(msg fence first:word 64):=
exists top warm,heap_ptr_at site top /\aligned 3 top /\w2n top<=w2n heap_limit /\
w2n fence<=w2n msg /\w2n msg+176<=w2n first /\w2n first+88<=w2n top /\
List.Forall2(represents_block_row site msg)message_access_rows warm /\
instance_group site top(fun _ _=>False)warm /\List.NoDup(map table_address warm) /\
forall r,List.In r warm ->w2n first<=w2n(table_address r).
End Qz19d1.

Module Qz19d2.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import extra.
Import lemmas.
Import option.
Import asm.
Import list.
Import alist.
Import ffi.
Import Qzd65 Qzc09 Qz662 Qz2ef Qz1c5 Qza1 Qz1623 Qz1643 Qzd4 Qz3 Qz17c Qz1 Qz1393 Qz150 Qz676 Qz318 Qz19be Qz19c0 Qz19bf Qz19ce Qz19cc Qz44f Qz4a Qzc14 Qzd0 Qz3ac Qz333 Qz3ad Qz31b Qzc07 Qz5f3 Qz41a Qz184 Qze0 Qz18 Qz67 Qz14d3 Qzc0c Qz5bf Qz2ac Qz40 Qz673 Qz601 Qz13a3 Qz1c Qz64 Qz81 Qz6a4 Qz66f Qzf7 Qze3 Qz5 Qz74 Qz672 Qz670 Qzc08 Qz600 Qz159 Qzc06 Qz5ad Qz173 Qz1615 Qz8f Qz5bc Qz19cf Qz19d1 Qzf5 Qz14fd Qz4f.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.

(* Insertions into a table whose storage lies apart from one owned segment [lo,tab) below it. *)
Definition table_state {F}(s:state 64 F)(lo tab:word 64)size stride:=
exists hp a,heap_ptr_at s hp /\aligned 3 hp=true /\w2n hp<=w2n heap_limit /\table_contents s hp tab size stride a /\
table_outside_segment lo(w2n tab-w2n lo)tab(array_keys a)(array_nodes a)(array_order a)(array_capacity a)stride.
Definition below_owns(lo tab:word 64)(b:word 64)(len:N):=b=lo /\len=w2n tab-w2n lo.
Definition setter_family:=Eval vm_compute in fwd_iter 30(map strlit ["trap_with";"htab_set"]).
Definition setter_member f:=memb f setter_family.
Example setter_keys:writer_keys_ok setter_member decoder_catalog_globals(function_body guestFn_htab_set)=true.
Proof. vm_compute;reflexivity. Qed.

Lemma owned_to_state {F}(s:state 64 F)heap lo tab size stride:
owned_heap_table s heap tab size stride(separated_segments(below_owns lo tab)tab stride) ->heap_ptr_at s heap ->aligned 3 heap=true ->
w2n heap<=w2n heap_limit ->table_state s lo tab size stride.
Proof.
intros(ks & ns & ord & half & pos & next & Sep & Ready & Next & Two & Half & Ak & An & Ao & End)H Al Lim.
exists heap,{|array_keys:=ks;array_nodes:=ns;array_order:=ord;array_half:=half|}.
split;[exact H|split;[exact Al|split;[exact Lim|split]]].
- unfold table_contents;cbn[array_keys array_nodes array_order array_half array_capacity];unfold array_capacity;cbn[array_half].
split;[exact Half|split;[exact Ak|split;[exact An|split;[exact Ao|split;[exact End|right;exists pos,next;split;[exact Ready|split;[exact Next|exact Two]]]]]]].
- exact(Sep lo _ (conj eq_refl eq_refl)).
Qed.

Section Insert.
Context {F:Type}(u t:state 64 F)(x:varname)(key:exp 64)(lo tab kv:word 64)(size stride lanes:N).
Hypothesis Mu:mapped u.
Hypothesis Run:evaluate(panLang.Call(Some(None,None))(strlit "htab_set")[Var Local x;key;panLang.Const(n2w 1)],u)=(None,t).
Hypothesis Lx:FLOOKUP(locals u)x=Some(ValWord tab).
Hypothesis Ek:eval u key=Some(ValWord kv).
Hypothesis Base:sourceBase<=w2n tab.
Hypothesis Width:table_key_width size.
Hypothesis Str:stride=8*lanes.
Hypothesis Str8:8<=stride.
Hypothesis Lo88:88<=w2n lo.
Hypothesis Gap:w2n lo+24<=w2n tab.
Hypothesis Fit:w2n kv+size<=dimword 64.
Hypothesis Cover:forall a,query_words kv size a ->contained_word lo(w2n tab-w2n lo)a.
Hypothesis State:table_state u lo tab size stride.

Theorem table_insert_step:
table_state t lo tab size stride /\
(forall a,contained_word lo(w2n tab-w2n lo)a ->memory t a=memory u a) /\
(exists hu ht,heap_ptr_at u hu /\heap_ptr_at t ht /\w2n hu<=w2n ht) /\
locals t=locals u /\memaddrs t=memaddrs u /\be t=be u /\code t=code u /\
(forall k,List.In k decoder_catalog_globals ->FLOOKUP(globals t)k=FLOOKUP(globals u)k).
Proof.
destruct(ordinary_call_exit _ _ _ _ _ Run Logic.I)as(vs & p & ls & rt & v & z & Args & L & Body & _ & ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite Lx,Ek in Args;injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "htab_set")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(function_body guestFn_htab_set,One)))
by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Mu),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Body with evaluate(_,?en)=_=>set(e:=en)in Body end.
assert(Me:mapped e)by exact Mu.
assert(Ht:has_word e(strlit "t")tab)by(unfold has_word,e;cbn[set_locals locals list.ZIP list.MAP List.map fst];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(Hk:has_word e(strlit "key")kv)by(unfold has_word,e;cbn[set_locals locals list.ZIP list.MAP List.map fst];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(Hv:has_word e(strlit "value")(n2w 1))by(unfold has_word,e;cbn[set_locals locals list.ZIP list.MAP List.map fst];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
destruct(evaluate_invariants _ _ _ _ Body)as(Dom & Shd & Byte & _).
assert(Keys:forall k,List.In k decoder_catalog_globals ->FLOOKUP(globals z)k=FLOOKUP(globals u)k).
{ intros k In;pose proof setter_keys as Ok;unfold writer_keys_ok in Ok;rewrite List.forallb_forall in Ok;specialize(Ok k In);
apply Bool.andb_true_iff in Ok as(Cl & Sf).
exact(run_keeps_key _ _ Cl(function_body guestFn_htab_set,e)(proj1 Mu)Sf _ _ Body). }
destruct State as(hp & a & H & Al & Lim & Contents & Out).
pose proof(table_contents_segments u hp tab size stride a Contents Base Str8)as Segs.
assert(Hend:w2n tab<=w2n hp)by(pose proof(Segs tab 88 ltac:(left;split;reflexivity));lia).
assert(Owns:forall b len,below_owns lo tab b len ->88<=w2n b /\24<=len /\w2n b+len<=w2n hp)
by(intros b len(-> & ->);lia).
assert(Sep:forall ks ns ord cap,table_outside_segment lo(w2n tab-w2n lo)tab ks ns ord cap stride ->
separated_segments(below_owns lo tab)tab stride ks ns ord cap)by(intros ks ns ord cap O b len(-> & ->);exact O).
assert(He:heap_ptr_at e hp)by exact H.
destruct Contents as(Half & Ak & An & Ao & End & [(Lay & Head & Empty)|(pos & next & Ready & Next & Two)]).
- destruct(first_owned_table_insert e z tab hp size stride(below_owns lo tab)kv(n2w 1)v
ltac:(exists(array_keys a),(array_nodes a),(array_order a),(array_half a);
split;[exact Lay|split;[exact Head|split;[exact Empty|split;[exact Half|split;[exact Ak|split;[exact An|split;[exact Ao|split;[exact End|exact(Sep _ _ _ _ Out)]]]]]]]])
Owns He Lim Me Ht Hk Hv Body)as(Hz & Own & Kept).
split;[exact(owned_to_state z hp lo tab size stride Own Hz Al Lim)|split;[intros c Cc;exact(Kept lo _ c(conj eq_refl eq_refl)Cc)|]].
split;[exists hp,hp;split;[exact H|split;[exact Hz|lia]]|split;[reflexivity|split;[exact Dom|split;[exact Byte|split;[exact(evaluate_code_invariant _ _ _ _ Body)|exact Keys]]]]].
- destruct(insert_around_segments e z tab hp kv(n2w 1)v size stride lanes(below_owns lo tab)
ltac:(exists(array_keys a),(array_nodes a),(array_order a),(array_half a),pos,next;
split;[exact(Sep _ _ _ _ Out)|split;[exact Ready|split;[exact Next|split;[exact Two|split;[exact Half|split;[exact Ak|split;[exact An|split;[exact Ao|exact End]]]]]]]])
Owns ltac:(intros c Q;exists lo,(w2n tab-w2n lo);split;[split;reflexivity|exact(Cover c Q)])
Fit He Al Lim Base Width Str Me Ht Hk Hv Body)as((stop & Hz & Alz & Span & Own) & Kept).
split;[exact(owned_to_state z stop lo tab size stride Own Hz Alz(proj2 Span))|split;[intros c Cc;exact(Kept lo _ c(conj eq_refl eq_refl)Cc)|]].
split;[exists hp,stop;split;[exact H|split;[exact Hz|exact(proj1 Span)]]|split;[reflexivity|split;[exact Dom|split;[exact Byte|split;[exact(evaluate_code_invariant _ _ _ _ Body)|exact Keys]]]]].
Qed.
End Insert.

(* A freshly created table: its arrays lie at or above tab, hence apart from [lo,tab). *)
Lemma created_state {F}(s:state 64 F)lo tab stop size stride:created_table s tab stop size stride ->w2n lo+24<=w2n tab ->
table_state s lo tab size stride.
Proof.
intros(H & Al & (Lo & Hi) & ks & ns & ord & half & Lay & Head & Empty & Half & Ak & An & Ao & End & _)Gap.
pose proof Lay as((R1 & R2 & R3) & K1 & K2 & _).
exists stop,{|array_keys:=ks;array_nodes:=ns;array_order:=ord;array_half:=half|}.
split;[exact H|split;[exact Al|split;[exact Hi|split]]].
- unfold table_contents;cbn[array_keys array_nodes array_order array_half];unfold array_capacity;cbn[array_half].
split;[exact Half|split;[exact Ak|split;[exact An|split;[exact Ao|split;[exact End|left;split;[exact Lay|split;[exact Head|exact Empty]]]]]]].
- unfold table_outside_segment,segment_apart;cbn[array_keys array_nodes array_order];lia.
Qed.

(* The precompile warming loop over table_state: 18 insertions of precompile_addrs + i*20. *)
Definition warm_effect {F}(lo tab:word 64)(s t:state 64 F):=
(forall a,contained_word lo(w2n tab-w2n lo)a ->memory t a=memory s a) /\
(exists hs ht,heap_ptr_at s hs /\heap_ptr_at t ht /\w2n hs<=w2n ht) /\
memaddrs t=memaddrs s /\be t=be s /\code t=code s /\
(forall k,List.In k decoder_catalog_globals ->FLOOKUP(globals t)k=FLOOKUP(globals s)k).
Lemma warm_effect_trans {F}lo tab(s u t:state 64 F):warm_effect lo tab s u ->warm_effect lo tab u t ->warm_effect lo tab s t.
Proof.
intros(M1 & (h1 & h2 & A1 & B1 & C1) & D1 & E1 & G1 & K1)(M2 & (h3 & h4 & A2 & B2 & C2) & D2 & E2 & G2 & K2).
split;[intros a I;rewrite(M2 a I);exact(M1 a I)|split;[|split;[congruence|split;[congruence|split;[congruence|intros k In;rewrite(K2 k In);exact(K1 k In)]]]]].
unfold heap_ptr_at in *;rewrite B1 in A2;injection A2 as <-;exists h1,h4;split;[exact A1|split;[exact B2|lia]].
Qed.

Section Precompiles.
Context {F:Type}(lo tab base:word 64).
Hypothesis Base:sourceBase<=w2n tab.
Hypothesis Lo88:88<=w2n lo.
Hypothesis Gap:w2n lo+24<=w2n tab.
Hypothesis Cover:forall j a,j<18 ->query_words(base+n2w(j*20))%w 20 a ->contained_word lo(w2n tab-w2n lo)a.
Hypothesis Room:w2n base+360<=w2n tab.





End Precompiles.

(* A generic warming loop: while g { htab_set(x, K, 1); i = i + 1 } over table_state. *)
Definition warm_body(x i:varname)(key:exp 64):prog 64:=
Seq(panLang.Call(Some(None,None))(strlit "htab_set")[Var Local x;key;panLang.Const(n2w 1)])(Assign Local i(increment i(n2w 1))).
Section WarmLoop.
Context {F:Type}(x i:varname)(key g:exp 64)(lo tab:word 64)(size stride lanes bound:N)(s0:state 64 F).
Hypothesis Xi:x<>i.
Hypothesis Base:sourceBase<=w2n tab.
Hypothesis Width:table_key_width size.
Hypothesis Str:stride=8*lanes.
Hypothesis Str8:8<=stride.
Hypothesis Lo88:88<=w2n lo.
Hypothesis Gap:w2n lo+24<=w2n tab.
Hypothesis Bytes:ordinary_with_bytes(warm_body x i key)=true.
Hypothesis Bound:bound<dimword 64.
(* the counter is the only local the loop changes, and the owned segment stays as at s0 *)
Definition warm_frame(s:state 64 F):=
(forall y,y<>i ->FLOOKUP(locals s)y=FLOOKUP(locals s0)y) /\
(forall a,contained_word lo(w2n tab-w2n lo)a ->memory s a=memory s0 a) /\memaddrs s=memaddrs s0 /\
FLOOKUP(globals s)precompile_global=FLOOKUP(globals s0)precompile_global.
Hypothesis Guard:forall(s:state 64 F)j w,warm_frame s ->has_word s i(n2w j) ->j<=bound ->eval s g=Some(ValWord w) ->w<>n2w 0 ->j<bound.
Hypothesis Key:forall(s:state 64 F)j,warm_frame s ->has_word s i(n2w j) ->j<bound ->
exists kv,eval s key=Some(ValWord kv) /\w2n kv+size<=dimword 64 /\
forall a,query_words kv size a ->contained_word lo(w2n tab-w2n lo)a.






End WarmLoop.

Import alignment.
(* Query words of a key inside an aligned segment [lo,tab). *)
Lemma query_in_segment(lo tab kv:word 64)size:aligned 3 lo=true ->aligned 3 tab=true ->w2n lo<=w2n kv ->w2n kv+size<=w2n tab ->
forall a,query_words kv size a ->contained_word lo(w2n tab-w2n lo)a.
Proof.
intros Al At L R a(j & J & ->);unfold contained_word.
rewrite(query_cell_address kv size j)by(pose proof(w2n_lt tab);lia).
apply aligned_w2n in Al,At;change(N.pow 2 3)with 8 in Al,At.
pose proof(N.div_mod(w2n lo)8 ltac:(lia))as Dl;pose proof(N.div_mod(w2n tab)8 ltac:(lia))as Dt.
pose proof(N.div_mod(w2n kv+j)8 ltac:(lia))as Dk;pose proof(N.mod_lt(w2n kv+j)8 ltac:(lia))as Mk.
rewrite Al in Dl;rewrite At in Dt;lia.
Qed.

Local Abbreviation full:=(transaction_after_fresh false).
Definition sender_insert:prog 64:=panLang.Call(Some(None,None))(strlit "htab_set")[Var Local(strlit "aa");Var Local(strlit "sender");panLang.Const(n2w 1)].
Definition address_key:exp 64:=panLang.Load One(Op asm.Add[Var Local(strlit "al_addrs");Panop Mul[Var Local(strlit "i");panLang.Const(n2w 8)]]).
Definition address_guard:exp 64:=Cmp Less(Var Local(strlit "i"))(Op asm.Add[Var Local(strlit "nal");panLang.Const(n2w 1)]).
Definition address_loop:=While address_guard(warm_body(strlit "aa")(strlit "i")address_key).
Definition reset_index:prog 64:=Assign Local(strlit "i")(panLang.Const(n2w 0)).
Definition ak_node:=Eval vm_compute in match aa_cont with
Seq _(Seq _(Seq _(Seq _(Seq _(Seq _(Seq _(Seq _ r)))))))=>r|_=>panLang.Skip end.
Example aa_cont_shape:aa_cont=Seq panLang.Skip(Seq sender_insert(Seq panLang.Skip(Seq reset_index(Seq warm_loop(Seq reset_index
(Seq address_loop(Seq panLang.Skip ak_node))))))).
Proof. vm_compute;reflexivity. Qed.

Lemma path_seq {F}mk target(u:state 64 F)a b s:caller_path mk target u(Seq a b)s ->mk(Seq a b)=false ->
exists mid,evaluate(a,s)=(None,mid) /\caller_path mk target u b mid.
Proof. intros P Mk;inversion P;subst;[congruence|eauto]. Qed.
Lemma path_seq_r {F}root(st0:state 64 F)mk target(u:state 64 F)a b s:reached root st0(Seq a b)s ->caller_path mk target u(Seq a b)s ->mk(Seq a b)=false ->
exists mid,evaluate(a,s)=(None,mid) /\caller_path mk target u b mid /\reached root st0 b mid.
Proof.
intros Q P Mk;destruct(path_seq mk target u a b s P Mk)as(mid & E & R).
exists mid;split;[exact E|split;[exact R|exact(reached_child _ _ _ _ _ _ Q(seq_right_run _ _ _ _ E))]].
Qed.

(* The level-2 walk: from the state after the aa constructor to the ak binding. *)
Section Level2.
Context {F:Type}(m:state 64 F)(h0:word 64)(bo arr pl rows n bs:word 64)(cells:word 64->Prop).
Hypothesis Mm:mapped m.
Hypothesis H0:heap_ptr_at m h0.
Hypothesis Im:transaction_request_invariant bo arr pl rows n bs cells m.
Hypothesis Sponge:forall c a,cells c ->catalog_read_word m h0 bs pl rows n bo arr c a ->w2n sponge_frontier<=w2n a.
Local Abbreviation P:=(frozen bo arr pl rows n bs cells m h0).
Local Abbreviation lo:=sponge_frontier.
Variables (tab:word 64).
Hypothesis Tlo:w2n h0<=w2n tab.



End Level2.

Lemma small_lt_warm i j:i<9223372036854775808 ->j<9223372036854775808 ->word_lt(n2w i:word 64)(n2w j)=(i<?j).
Proof.
intros A B;rewrite word_lt_Zs;unfold Zs;change(INT_MIN 64)with 9223372036854775808;rewrite !w2n_n2w,!N.mod_small by(change(dimword 64)with 18446744073709551616;lia).
destruct(N.leb_spec 9223372036854775808 i);[lia|];destruct(N.leb_spec 9223372036854775808 j);[lia|].
destruct(N.ltb_spec i j);[apply Z.ltb_lt|apply Z.ltb_ge];lia.
Qed.
Example warm_loop_body:warm_loop=While warm_guard(warm_body(strlit "aa")(strlit "i")precompile_key).
Proof. vm_compute;reflexivity. Qed.
Example warm_bodies_bytes:ordinary_with_bytes(warm_body(strlit "aa")(strlit "i")precompile_key)=true /\
ordinary_with_bytes(warm_body(strlit "aa")(strlit "i")address_key)=true.
Proof. vm_compute;split;reflexivity. Qed.
Lemma skip_run {F}(s t:state 64 F):evaluate(panLang.Skip,s)=(None,t) ->t=s.
Proof. rewrite evaluate_eqn;cbn[evaluate_body];intros E;injection E as <-;reflexivity. Qed.



(* the catalog block bs..bs+80 lies above sponge_frontier and below h0 *)
Lemma frontier_gap {F}(m:state 64 F)h0 bo arr pl rows n bs cells:
heap_ptr_at m h0 ->w2n h0<=w2n heap_limit ->transaction_request_invariant bo arr pl rows n bs cells m ->(exists c,cells c) ->
(forall c a,cells c ->catalog_read_word m h0 bs pl rows n bo arr c a ->w2n sponge_frontier<=w2n a) ->
w2n sponge_frontier+80<=w2n h0.
Proof.
intros H0 Lh Im(c0 & C0)Sp.
assert(R0:catalog_read_word m h0 bs pl rows n bo arr c0 bs)by(apply read_block;unfold contained_word;lia).
pose proof(Sp c0 _ C0 R0)as L0;pose proof(frozen_below bo arr pl rows n bs cells m h0 Im H0 c0 _ C0 R0)as B0.
pose proof(w2n_lt h0)as Th.
change(w2n heap_limit)with 2952790016 in Lh.
assert(W:w2n(n2w(w2n bs+72):word 64)=w2n bs+72)by(rewrite w2n_n2w,N.mod_small by(change(dimword 64)with 18446744073709551616;lia);reflexivity).
assert(R1:catalog_read_word m h0 bs pl rows n bo arr c0(n2w(w2n bs+72)))by(apply read_block;unfold contained_word;rewrite W;lia).
pose proof(frozen_below bo arr pl rows n bs cells m h0 Im H0 c0 _ C0 R1)as B1;rewrite W in B1;lia.
Qed.

Lemma eval_cmp_less {F}(s:state 64 F)e1 e2 a b:eval s e1=Some(ValWord a) ->eval s e2=Some(ValWord b) ->
eval s(Cmp Less e1 e2)=Some(ValWord(if word_lt a b then n2w 1 else n2w 0)).
Proof. intros A B;cbn[eval];rewrite A,B;reflexivity. Qed.
(* frozen kept by a warming step over any segment [lo',tab') that contains the protected catalog words *)
Lemma frozen_warm_gen {F}(m:state 64 F)h0 bo arr pl rows n bs cells lo' tab'(u t:state 64 F):
heap_ptr_at m h0 ->transaction_request_invariant bo arr pl rows n bs cells m ->
(forall c a,cells c ->catalog_read_word m h0 bs pl rows n bo arr c a ->w2n lo'<=w2n a) ->w2n h0<=w2n tab' ->
frozen bo arr pl rows n bs cells m h0 u ->mapped u ->be u=be m ->warm_effect lo' tab' u t ->mapped t ->
(exists ht,heap_ptr_at t ht /\w2n ht<=w2n heap_limit) ->frozen bo arr pl rows n bs cells m h0 t.
Proof.
intros H0 Im Sp Tlo Pu Mu Bu(Keep & (hu & ht & Hu & Ht & Le) & Dom & Byte & Code & Keys)Mt(ht' & Ht' & Lim).
pose proof(frozen_core_at bo arr pl rows n bs cells m h0 u Mu Bu Pu)as Cu.
pose proof Cu as(_ & _ & (hu' & Hu' & Lo' & _) & _).
unfold heap_ptr_at in Hu,Hu',Ht,Ht';rewrite Hu in Hu';injection Hu' as <-;rewrite Ht in Ht';injection Ht' as <-.
apply frozen_of_core;apply(frozen_step_reads m h0 bo arr pl rows n bs cells u t Cu Mt ltac:(rewrite Byte;exact Bu)).
- exists ht;split;[exact Ht|lia].
- intros c(cc & Hc & Rd);apply Keep;unfold contained_word.
pose proof(Sp cc c Hc Rd);pose proof(frozen_below bo arr pl rows n bs cells m h0 Im H0 cc c Hc Rd);lia.
- exact Keys.
Qed.
Lemma aligned_88:aligned 3(n2w 88:word 64)=true.
Proof. vm_compute;reflexivity. Qed.

Local Abbreviation lo:=(n2w 88:word 64).
(* LEVEL2 walk: sender insert, precompile loop, address loop, up to the ak binding. *)



(* The ak binding and its continuation up to the empty allocation. *)
Definition ak_cont:=match ak_node with DecCall _ _ _ _ c=>c|_=>panLang.Skip end.
Definition key_entry:exp 64:=Op asm.Add[Var Local(strlit "al_keys");Panop Mul[Var Local(strlit "i");panLang.Const(n2w 52)]].
Definition key_guard:exp 64:=Cmp Less(Var Local(strlit "i"))(Var Local(strlit "nkeys")).
Definition key_loop:=While key_guard(warm_body(strlit "ak")(strlit "i")key_entry).
Definition empty_node:=Eval vm_compute in match ak_cont with Seq _(Seq _(Seq _ r))=>r|_=>panLang.Skip end.
Example ak_node_shape:ak_node=DecCall(strlit "ak")One(strlit "htab_new")(constructor_operands 52 8)ak_cont.
Proof. vm_compute;reflexivity. Qed.
Example ak_cont_shape:ak_cont=Seq reset_index(Seq key_loop(Seq panLang.Skip empty_node)).
Proof. vm_compute;reflexivity. Qed.
Example key_body_bytes:ordinary_with_bytes(warm_body(strlit "ak")(strlit "i")key_entry)=true.
Proof. vm_compute;reflexivity. Qed.

(* A table state whose storage ends below a fixed address B. *)
Definition table_state_in {F}(s:state 64 F)(lo tab:word 64)size stride(B:word 64):=
exists hp a,heap_ptr_at s hp /\aligned 3 hp=true /\w2n hp<=w2n heap_limit /\table_contents s hp tab size stride a /\
table_outside_segment lo(w2n tab-w2n lo)tab(array_keys a)(array_nodes a)(array_order a)(array_capacity a)stride /\
forall b len,array_segments tab stride a b len ->w2n b+len<=w2n B.
Lemma state_in_of {F}(s:state 64 F)lo tab size stride B:table_state s lo tab size stride ->sourceBase<=w2n tab ->8<=stride ->
heap_ptr_at s B ->table_state_in s lo tab size stride B.
Proof.
intros(hp & a & H & Al & Lim & Ct & Out)Base Str Hb.
unfold heap_ptr_at in H,Hb;rewrite H in Hb;injection Hb as <-.
exists hp,a;split;[exact H|split;[exact Al|split;[exact Lim|split;[exact Ct|split;[exact Out|]]]]].
intros b len S;exact(proj2(proj2(table_contents_segments s hp tab size stride a Ct Base Str b len S))).
Qed.


Lemma state_in_frame {F}(s t:state 64 F)lo tab size stride lanes B:table_state_in s lo tab size stride B ->
sourceBase<=w2n tab ->8<=stride ->table_key_width size ->stride=8*lanes ->memaddrs t=memaddrs s ->be t=be s ->
(forall hs,heap_ptr_at s hs ->exists ht,heap_ptr_at t ht /\aligned 3 ht=true /\w2n hs<=w2n ht<=w2n heap_limit) ->
(forall c,88<=w2n c ->w2n c+8<=w2n B ->memory t c=memory s c) ->table_state_in t lo tab size stride B.
Proof.
intros(hp & a & H & Al & Lim & Ct & Out & End)Base Str W Ln Dom Byte Heap Keep.
destruct(Heap hp H)as(ht & Ht & Alt & Lo & Hi).
exists ht,a;split;[exact Ht|split;[exact Alt|split;[exact Hi|split;[|split;[exact Out|exact End]]]]].
apply(table_contents_frame s t hp ht tab size stride lanes a Ct Lo W Ln Dom Byte).
intros b n c S(C1 & C2);pose proof(table_contents_segments s hp tab size stride a Ct Base Str b n S)as(B88 & _ & _).
pose proof(End b n S);apply Keep;lia.
Qed.

(* LEVEL3, first part: the ak constructor and the key loop, up to the empty allocation. *)






(* An insertion with an arbitrary family of owned segments apart from the table storage. *)
Section InsertOwns.
Context {F:Type}(u t:state 64 F)(x:varname)(key:exp 64)(tab kv:word 64)(size stride lanes:N)(owns:word 64->N->Prop).
Hypothesis Mu:mapped u.
Hypothesis Run:evaluate(panLang.Call(Some(None,None))(strlit "htab_set")[Var Local x;key;panLang.Const(n2w 1)],u)=(None,t).
Hypothesis Lx:FLOOKUP(locals u)x=Some(ValWord tab).
Hypothesis Ek:eval u key=Some(ValWord kv).
Hypothesis Base:sourceBase<=w2n tab.
Hypothesis Width:table_key_width size.
Hypothesis Str:stride=8*lanes.
Hypothesis Str8:8<=stride.
Hypothesis Fit:w2n kv+size<=dimword 64.
Hypothesis State:exists hp a,heap_ptr_at u hp /\aligned 3 hp=true /\w2n hp<=w2n heap_limit /\table_contents u hp tab size stride a /\
forall b len,owns b len ->table_outside_segment b len tab(array_keys a)(array_nodes a)(array_order a)(array_capacity a)stride /\
88<=w2n b /\24<=len /\w2n b+len<=w2n hp.
Hypothesis Cover:forall a,query_words kv size a ->exists b len,owns b len /\contained_word b len a.

Theorem table_insert_owns_contents:
(exists stop new,heap_ptr_at t stop /\table_contents t stop tab size stride new /\segments_avoid owns tab stride new) /\
(forall b len a,owns b len ->contained_word b len a ->memory t a=memory u a) /\
(exists hu ht,heap_ptr_at u hu /\heap_ptr_at t ht /\aligned 3 ht=true /\w2n hu<=w2n ht<=w2n heap_limit) /\
locals t=locals u /\memaddrs t=memaddrs u /\be t=be u /\code t=code u /\
(forall k,List.In k decoder_catalog_globals ->FLOOKUP(globals t)k=FLOOKUP(globals u)k).
Proof.
destruct(ordinary_call_exit _ _ _ _ _ Run Logic.I)as(vs & p & ls & rt & v & z & Args & L & Body & _ & ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite Lx,Ek in Args;injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "htab_set")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(function_body guestFn_htab_set,One)))
by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Mu),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Body with evaluate(_,?en)=_=>set(e:=en)in Body end.
assert(Me:mapped e)by exact Mu.
assert(Ht:has_word e(strlit "t")tab)by(unfold has_word,e;cbn[set_locals locals list.ZIP list.MAP List.map fst];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(Hk:has_word e(strlit "key")kv)by(unfold has_word,e;cbn[set_locals locals list.ZIP list.MAP List.map fst];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(Hv:has_word e(strlit "value")(n2w 1))by(unfold has_word,e;cbn[set_locals locals list.ZIP list.MAP List.map fst];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
destruct(evaluate_invariants _ _ _ _ Body)as(Dom & Shd & Byte & _).
assert(Keys:forall k,List.In k decoder_catalog_globals ->FLOOKUP(globals z)k=FLOOKUP(globals u)k).
{ intros k In;pose proof setter_keys as Ok;unfold writer_keys_ok in Ok;rewrite List.forallb_forall in Ok;specialize(Ok k In);
apply Bool.andb_true_iff in Ok as(Cl & Sf).
exact(run_keeps_key _ _ Cl(function_body guestFn_htab_set,e)(proj1 Mu)Sf _ _ Body). }
destruct State as(hp & a & H & Al & Lim & Contents & Ow).
assert(Owns:forall b len,owns b len ->88<=w2n b /\24<=len /\w2n b+len<=w2n hp)by(intros b len O;exact(proj2(Ow b len O))).
assert(Sep:separated_segments owns tab stride(array_keys a)(array_nodes a)(array_order a)(array_capacity a))
by(intros b len O;exact(proj1(Ow b len O))).
assert(He:heap_ptr_at e hp)by exact H.
destruct(insert_table_contents e z hp tab size stride lanes a owns kv(n2w 1)v Contents Sep Owns Cover Fit He Al Lim Base Width Str Me Ht Hk Hv Body)
as(stop & new & Hz & Alz & Span & New & Apart & Kept).
split;[exists stop,new;exact(conj Hz(conj New Apart))|].
split;[exact Kept|split;[exists hp,stop;exact(conj H(conj Hz(conj Alz Span)))|]].
split;[reflexivity|split;[exact Dom|split;[exact Byte|split;[exact(evaluate_code_invariant _ _ _ _ Body)|exact Keys]]]].
Qed.

Theorem table_insert_owns:
(forall b len a,owns b len ->contained_word b len a ->memory t a=memory u a) /\
(exists hu ht,heap_ptr_at u hu /\heap_ptr_at t ht /\aligned 3 ht=true /\w2n hu<=w2n ht<=w2n heap_limit) /\
locals t=locals u /\memaddrs t=memaddrs u /\be t=be u /\code t=code u /\
(forall k,List.In k decoder_catalog_globals ->FLOOKUP(globals t)k=FLOOKUP(globals u)k).
Proof using All. exact(proj2 table_insert_owns_contents). Qed.
End InsertOwns.

(* LEVEL4 helpers: alloc calls keep memory and give an aligned frontier; word stores change one word. *)
Lemma aligned_heap_next p n:aligned 3(heap_next p n)=true.
Proof. unfold heap_next;apply aligned_align. Qed.
Lemma alloc_call_frame {F}(u t:state 64 F)args b ls rt v:code u=guest_table ->
Qz81.entry_call u(strlit "alloc")args b ls rt ->evaluate(b,set_locals ls(dec_clock u))=(Some(panSem.Return v),t) ->
exists p nb,heap_ptr_at u p /\extra.OPT_MMAP(eval u)args=Some[ValWord nb] /\v=ValWord p /\memory t=memory u /\
memaddrs t=memaddrs u /\be t=be u /\code t=code u /\
(forall k,k<>strlit "heap_ptr" ->FLOOKUP(globals t)k=FLOOKUP(globals u)k) /\heap_ptr_at t(heap_next p nb) /\
(w2n p<=w2n heap_limit ->w2n p+w2n nb<=w2n(heap_next p nb)) /\w2n(heap_next p nb)<=w2n heap_limit.
Proof.
intros C(vs & Av & L & _)Run.
pose proof L as L';rewrite C in L'.
destruct(unary_entry_value _ _ _ _ _ _ _ _ alloc_lookup_fields L')as(nb & -> & Ln & ->).
destruct(heap_alloc_return(set_locals ls(dec_clock u))t nb v C ltac:(unfold has_word;exact Ln)Run)as(p & Hp & Room & Lim & -> & Mem & Glob).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
exists p,nb;split;[exact Hp|split;[exact Av|split;[reflexivity|split;[exact Mem|split;[exact Dom|split;[exact Byte|split;[exact(evaluate_code_invariant _ _ _ _ Run)|]]]]]]].
split;[intros k K;rewrite Glob,FLOOKUP_UPDATE;destruct(decide _);[congruence|reflexivity]|].
split;[unfold heap_ptr_at;rewrite Glob,FLOOKUP_UPDATE;destruct(decide _)as[_|N0];[reflexivity|contradiction N0;reflexivity]|].
split;[exact Room|exact Lim].
Qed.
Lemma word_store {F}(u t:state 64 F)a e dst w:evaluate(panLang.Store a e,u)=(None,t) ->
eval u a=Some(ValWord dst) ->eval u e=Some(ValWord w) ->
(forall c,c<>dst ->memory t c=memory u c) /\memory t dst=panSem.Word w /\pred_set.IN dst(memaddrs u) /\
locals t=locals u /\globals t=globals u /\memaddrs t=memaddrs u /\be t=be u /\code t=code u.
Proof.
intros Run A E;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite A,E in Run.
cbn[ValWord flatten mem_stores]in Run;unfold mem_store in Run.
destruct(classical_dec(pred_set.IN dst(memaddrs u)))as[In|];[injection Run as <-|discriminate Run].
cbn[set_memory memory locals globals memaddrs be code].
split;[intros c Nc;rewrite combin.APPLY_UPDATE_THM;destruct(decide _);congruence|].
split;[rewrite combin.APPLY_UPDATE_THM;destruct(decide _)as[_|N0];[reflexivity|contradiction N0;reflexivity]|].
split;[exact In|repeat split].
Qed.

Definition empty_cont:=match empty_node with DecCall _ _ _ _ c=>c|_=>panLang.Skip end.
Definition if_piece:=Eval vm_compute in match empty_cont with Seq a _=>a|_=>panLang.Skip end.
Definition creation_branch:=Eval vm_compute in match if_piece with If _ a _=>a|_=>panLang.Skip end.
Definition call_branch:=Eval vm_compute in match if_piece with If _ _ b=>b|_=>panLang.Skip end.
Definition recipient_guard:exp 64:=Cmp asm.Equal(panLang.Load One(Op asm.Add[Var Local(strlit "tx");panLang.Const(n2w 152)]))(panLang.Const(n2w 0)).
Definition m_store(off:N)(e:exp 64):prog 64:=panLang.Store(Op asm.Add[Var Local(strlit "m");panLang.Const(n2w off)])e.
Definition final_set:prog 64:=panLang.Call(Some(None,None))(strlit "htab_set")
[Var Local(strlit "aa");panLang.Load One(Op asm.Add[Var Local(strlit "m");panLang.Const(n2w 32)]);panLang.Const(n2w 1)].
Definition invoke_tail:=Eval vm_compute in match empty_cont with
Seq _(Seq _(Seq _(Seq _(Seq _(Seq _(Seq _ r))))))=>r|_=>panLang.Skip end.
Example empty_node_shape:empty_node=DecCall(strlit "empty")One(strlit "alloc")[panLang.Const(n2w 8)]empty_cont.
Proof. vm_compute;reflexivity. Qed.
Example empty_cont_shape:empty_cont=Seq if_piece(Seq panLang.Skip(Seq(m_store 136(panLang.Const(n2w 1)))(Seq final_set(Seq panLang.Skip
(Seq(m_store 152(Var Local(strlit "aa")))(Seq(m_store 160(Var Local(strlit "ak")))invoke_tail)))))).
Proof. vm_compute;reflexivity. Qed.
Example if_piece_shape:if_piece=If recipient_guard creation_branch call_branch.
Proof. vm_compute;reflexivity. Qed.
Example invoke_tail_marked:process_message_binding invoke_tail=true.
Proof. vm_compute;reflexivity. Qed.

Lemma load_value {F}(s:state 64 F)e a w:eval s e=Some(ValWord a) ->pred_set.IN a(memaddrs s) ->memory s a=panSem.Word w ->
eval s(panLang.Load One e)=Some(ValWord w).
Proof.
intros E D M;cbn[eval];rewrite E;cbn[mem_load mem_load_f is_wf_shape ValWord].
destruct(classical_dec(pred_set.IN a(memaddrs s)))as[_|N0];[rewrite M;reflexivity|contradiction].
Qed.
Example heap_not_catalog:existsb(fun k=>bool_decide(k=strlit "heap_ptr"))decoder_catalog_globals=false.
Proof. vm_compute;reflexivity. Qed.
Lemma catalog_not_heap k:List.In k decoder_catalog_globals ->k<>strlit "heap_ptr".
Proof.
intros In E;subst k;pose proof heap_not_catalog as H.
assert(B:existsb(fun k=>bool_decide(k=strlit "heap_ptr"))decoder_catalog_globals=true)
by(apply existsb_exists;exists(strlit "heap_ptr");split;[exact In|apply bool_decide_spec;reflexivity]).
congruence.
Qed.
(* a store into the m record at offset off changes exactly one word *)
Lemma m_store_frame {F}(u t:state 64 F)off e mv:evaluate(m_store off e,u)=(None,t) ->FLOOKUP(locals u)(strlit "m")=Some(ValWord mv) ->
(forall v,eval u e=Some v ->exists w,v=ValWord w) ->
exists w,eval u e=Some(ValWord w) /\(forall c,c<>(mv+n2w off)%w ->memory t c=memory u c) /\memory t(mv+n2w off)%w=panSem.Word w /\
pred_set.IN(mv+n2w off)%w(memaddrs u) /\locals t=locals u /\globals t=globals u /\memaddrs t=memaddrs u /\be t=be u /\code t=code u.
Proof.
intros Run Lm Wd.
assert(A:eval u(Op asm.Add[Var Local(strlit "m");panLang.Const(n2w off)])=Some(ValWord(mv+n2w off)%w))
by exact(increment_eval u(strlit "m")mv(n2w off)Lm).
pose proof Run as Run';unfold m_store in Run';rewrite evaluate_eqn in Run';cbn[evaluate_body]in Run';rewrite A in Run'.
destruct(eval u e)as[v|]eqn:E;[|discriminate Run'].
destruct(Wd v eq_refl)as(w & ->).
exists w;split;[reflexivity|exact(word_store u t _ e _ w Run A E)].
Qed.

(* chains of stores into the m record *)
Fixpoint m_chain(l:list(N*exp 64)):prog 64:=match l with
|[]=>panLang.Skip |[(o,e)]=>m_store o e |(o,e)::r=>Seq(m_store o e)(m_chain r) end.
Definition word_exp(e:exp 64):=match e with panLang.Const _|panLang.Load One _|Var Local _=>true|_=>false end.
Definition tx_load(k:N):exp 64:=panLang.Load One(Op asm.Add[Var Local(strlit "tx");panLang.Const(n2w k)]).
Definition call_stores:=[(32,tx_load 152);(88,tx_load 192);(96,tx_load 200);(112,Var Local(strlit "empty"));(120,panLang.Const(n2w 0));(104,tx_load 152)].
Definition creation_stores:=[(32,Var Local(strlit "ct"));(88,Var Local(strlit "empty"));(96,panLang.Const(n2w 0));(112,tx_load 192);(120,tx_load 200);(104,panLang.Const(n2w 0))].
Example call_branch_shape:call_branch=m_chain call_stores.
Proof. vm_compute;reflexivity. Qed.
Definition creation_call:prog 64:=panLang.Call(Some(None,None))(strlit "compute_contract_address")
[Var Local(strlit "sender");Op asm.Sub[panLang.Load One(Op asm.Add[Var Local(strlit "sa");panLang.Const(n2w 0)]);panLang.Const(n2w 1)];Var Local(strlit "ct")].
Example creation_branch_shape:creation_branch=DecCall(strlit "sa")One(strlit "get_account")[Var Local(strlit "sender")]
(DecCall(strlit "ct")One(strlit "alloc")[panLang.Const(n2w 24)](Seq creation_call(m_chain creation_stores))).
Proof. vm_compute;reflexivity. Qed.

Lemma m_chain_frame {F}l(u t:state 64 F)mv:evaluate(m_chain l,u)=(None,t) ->FLOOKUP(locals u)(strlit "m")=Some(ValWord mv) ->
(forall o e,List.In(o,e)l ->forall(s:state 64 F)v,locals s=locals u ->eval s e=Some v ->exists w,v=ValWord w) ->
(forall c,(forall o e,List.In(o,e)l ->c<>(mv+n2w o)%w) ->memory t c=memory u c) /\
locals t=locals u /\globals t=globals u /\memaddrs t=memaddrs u /\be t=be u /\code t=code u.
Proof.
revert u;induction l as[|[o e]r IH];intros u Run Lm Wd.
- cbn[m_chain]in Run;apply skip_run in Run;subst t;repeat split;intros;reflexivity.
- destruct r as[|p r'].
+ cbn[m_chain]in Run;destruct(m_store_frame u t o e mv Run Lm(fun v E=>Wd o e(or_introl eq_refl)u v eq_refl E))as(w & _ & K & _ & _ & L & G & D & B & C).
split;[intros c N;apply K;exact(N o e(or_introl eq_refl))|exact(conj L(conj G(conj D(conj B C))))].
+ change(m_chain((o,e)::p::r'))with(Seq(m_store o e)(m_chain(p::r')))in Run.
destruct(seq_done _ _ _ _ Run)as(x & E1 & E2).
destruct(m_store_frame u x o e mv E1 Lm(fun v E=>Wd o e(or_introl eq_refl)u v eq_refl E))as(w & _ & K & _ & _ & L & G & D & B & C).
destruct(IH x E2 ltac:(rewrite L;exact Lm)ltac:(intros o' e' In s v Ls;rewrite L in Ls;exact(Wd o' e'(or_intror In)s v Ls)))as(K' & L' & G' & D' & B' & C').
split;[intros c N;rewrite(K' c ltac:(intros o' e' In;exact(N o' e'(or_intror In))));apply K;exact(N o e(or_introl eq_refl))|].
split;[congruence|split;[congruence|split;[congruence|split;congruence]]].
Qed.
Lemma m_chain_last_literal {F}prefix off literal (u t:state 64 F)mv:
let stores:=prefix++[(off,panLang.Const literal)] in
evaluate(m_chain stores,u)=(None,t) ->FLOOKUP(locals u)(strlit "m")=Some(ValWord mv) ->
(forall o e,List.In(o,e)stores ->forall(s:state 64 F)v,locals s=locals u ->eval s e=Some v ->exists w,v=ValWord w) ->
memory t(mv+n2w off)%w=panSem.Word literal.
Proof.
revert u;induction prefix as[|[o e] rest IH];intros u stores Run Name Wd.
- destruct(m_store_frame u t off (panLang.Const literal) mv Run Name (fun v E=>Wd _ _ (or_introl eq_refl) u v eq_refl E))
as(w & E & _ & Put & _);cbn[eval]in E;injection E as <-;exact Put.
- assert(Shape:m_chain stores=Seq(m_store o e)(m_chain(rest++[(off,panLang.Const literal)])))by(destruct rest;reflexivity).
rewrite Shape in Run.
destruct(seq_done _ _ _ _ Run)as(x & Put & Tail).
destruct(m_store_frame u x o e mv Put Name(fun v E=>Wd o e(or_introl eq_refl)u v eq_refl E))as(w & _ & _ & _ & _ & L & _).
apply(IH x Tail);[rewrite L;exact Name|].
intros o' e' In y v Ly E;apply(Wd o' e'(or_intror In)y v);[now rewrite <-L|exact E].
Qed.
(* the first store of a chain at offset 32 fixes the word m+32 *)
Lemma m_chain_head {F}e r(u t:state 64 F)mv:evaluate(m_chain((32,e)::r),u)=(None,t) ->FLOOKUP(locals u)(strlit "m")=Some(ValWord mv) ->
(forall o e',List.In(o,e')((32,e)::r) ->forall(s:state 64 F)v,locals s=locals u ->eval s e'=Some v ->exists w,v=ValWord w) ->
(forall o e',List.In(o,e')r ->(mv+n2w 32)%w<>(mv+n2w o)%w) ->
exists w,eval u e=Some(ValWord w) /\memory t(mv+n2w 32)%w=panSem.Word w /\pred_set.IN(mv+n2w 32)%w(memaddrs u).
Proof.
intros Run Lm Wd Ne;destruct r as[|p r'].
- cbn[m_chain]in Run;destruct(m_store_frame u t 32 e mv Run Lm(fun v E=>Wd 32 e(or_introl eq_refl)u v eq_refl E))as(w & Ew & _ & M & D & _).
exists w;exact(conj Ew(conj M D)).
- change(m_chain((32,e)::p::r'))with(Seq(m_store 32 e)(m_chain(p::r')))in Run.
destruct(seq_done _ _ _ _ Run)as(x & E1 & E2).
destruct(m_store_frame u x 32 e mv E1 Lm(fun v E=>Wd 32 e(or_introl eq_refl)u v eq_refl E))as(w & Ew & _ & M & D & L & _).
destruct(m_chain_frame(p::r')x t mv E2 ltac:(rewrite L;exact Lm)
ltac:(intros o e' In s v Ls;rewrite L in Ls;exact(Wd o e'(or_intror In)s v Ls)))as(K & _).
exists w;split;[exact Ew|split;[rewrite(K _ Ne);exact M|exact D]].
Qed.

(* with the owned segment starting at 88, the table storage lies at or above tab *)
Lemma state_in_frame_above {F}(s t:state 64 F)tab size stride lanes B:table_state_in s(n2w 88)tab size stride B ->
sourceBase<=w2n tab ->8<=stride ->table_key_width size ->stride=8*lanes ->memaddrs t=memaddrs s ->be t=be s ->
(forall hs,heap_ptr_at s hs ->exists ht,heap_ptr_at t ht /\aligned 3 ht=true /\w2n hs<=w2n ht<=w2n heap_limit) ->
(forall c,w2n tab<=w2n c ->w2n c+8<=w2n B ->memory t c=memory s c) ->table_state_in t(n2w 88)tab size stride B.
Proof.
intros(hp & a & H & Al & Lim & Ct & Out & End)Base Str W Ln Dom Byte Heap Keep.
destruct(Heap hp H)as(ht & Ht & Alt & Lo & Hi).
assert(W88:w2n(n2w 88:word 64)=88)by reflexivity.
exists ht,a;split;[exact Ht|split;[exact Alt|split;[exact Hi|split;[|split;[exact Out|exact End]]]]].
apply(table_contents_frame s t hp ht tab size stride lanes a Ct Lo W Ln Dom Byte).
intros b n c S(C1 & C2);pose proof(table_contents_segments s hp tab size stride a Ct Base Str b n S)as(B88 & N24 & _).
pose proof(End b n S)as Eb.
assert(Tb:w2n tab<=w2n b).
{ unfold table_outside_segment,segment_apart in Out;rewrite W88 in Out.
destruct S as[(-> & ->)|[(-> & ->)|[(-> & ->)|(-> & ->)]]];
destruct Out as(O1 & O2 & O3 & O4);[lia|destruct O2;lia|destruct O3;lia|destruct O4;lia]. }
apply Keep;lia.
Qed.
Lemma off_word(mv:word 64)o:w2n mv+o<dimword 64 ->w2n(mv+n2w o)%w=w2n mv+o.
Proof. intros B;exact(frame_slot_offset mv o B). Qed.

(* the call branch: six stores into m, the first writes the tx+152 pointer to m+32 *)
Lemma call_branch_run {F}(m s6 s7:state 64 F)h0 bo arr pl rows n bs cells mv(tab:word 64)r ev:
heap_ptr_at m h0 ->transaction_request_invariant bo arr pl rows n bs cells m ->
mapped s6 ->be s6=be m ->frozen bo arr pl rows n bs cells m h0 s6 ->
FLOOKUP(locals s6)(strlit "m")=Some(ValWord mv) ->FLOOKUP(locals s6)(strlit "empty")=Some(ValWord ev) ->
w2n h0<=w2n mv ->w2n mv+176<=w2n tab ->eval s6(tx_load 152)=Some(ValWord r) ->
evaluate(call_branch,s6)=(None,s7) ->
(forall field,(field<=24 \/ field=40 \/ field=48) ->gas_cell s7 mv field=gas_cell s6 mv field) /\(forall x,w2n x<w2n mv ->memory s7 x=memory s6 x) /\
frozen bo arr pl rows n bs cells m h0 s7 /\mapped s7 /\be s7=be m /\locals s7=locals s6 /\globals s7=globals s6 /\memaddrs s7=memaddrs s6 /\
(forall c:word 64,w2n tab<=w2n c ->memory s7 c=memory s6 c) /\memory s7(mv+n2w 32)%w=panSem.Word r /\pred_set.IN(mv+n2w 32)%w(memaddrs s6).
Proof.
intros H0 Im M6 B6 P6 Lm Le Hm Mt Er Run;rewrite call_branch_shape in Run.
pose proof(w2n_lt tab)as Tt.
assert(Wd:forall o e,List.In(o,e)call_stores ->forall(s:state 64 F)v,locals s=locals s6 ->eval s e=Some v ->exists w,v=ValWord w).
{ intros o e In s v Ls Ev;cbn[call_stores List.In]in In.
destruct In as[E|[E|[E|[E|[E|[E|[]]]]]]];injection E as <- <-;
first[exact(scalar_load_word s _ v Ev)|cbn[eval]in Ev;rewrite Ls,Le in Ev;injection Ev as <-;eauto|cbn[eval]in Ev;injection Ev as <-;eauto]. }
destruct(m_chain_frame call_stores s6 s7 mv Run Lm Wd)as(K & L & G & D & B & C).
assert(Ne:forall o e,List.In(o,e)(List.tl call_stores) ->(mv+n2w 32)%w<>(mv+n2w o)%w).
{ intros o e In E;cbn[call_stores List.tl List.In]in In;
destruct In as[Eq|[Eq|[Eq|[Eq|[Eq|[]]]]]];injection Eq as <- <-;apply(f_equal(@w2n 64))in E;rewrite !off_word in E by lia;lia. }
destruct(m_chain_head(tx_load 152)(List.tl call_stores)s6 s7 mv Run Lm Wd Ne)as(w & Ew & Mw & Dw).
rewrite Er in Ew;injection Ew as <-.
assert(Far:forall c,(w2n c<w2n mv \/w2n mv+176<=w2n c) ->forall o e,List.In(o,e)call_stores ->c<>(mv+n2w o)%w).
{ intros c Out o e In E;subst c;cbn[call_stores List.In]in In;
destruct In as[Eq|[Eq|[Eq|[Eq|[Eq|[Eq|[]]]]]]];injection Eq as <- <-;rewrite off_word in Out by lia;lia. }
pose proof(frozen_core_at bo arr pl rows n bs cells m h0 s6 M6 B6 P6)as C6.
assert(M7:mapped s7)by(split;[rewrite C;exact(proj1 M6)|rewrite D;exact(proj2 M6)]).
assert(B7:be s7=be m)by(rewrite B;exact B6).
split.
{ intros field Small;unfold gas_cell;apply K;intros o e In E;cbn[call_stores List.In]in In;
destruct In as[Eq|[Eq|[Eq|[Eq|[Eq|[Eq|[]]]]]]];injection Eq as <- <-;apply(f_equal(@w2n 64))in E;rewrite !off_word in E by lia;lia. }
split;[intros x X;apply K,Far;left;exact X|].
split;[apply frozen_of_core;apply(frozen_step_low bo arr pl rows n bs cells m h0 Im H0 s6 s7 C6 M7 B7 G);
intros a A;apply K,Far;left;lia|].
split;[exact M7|split;[exact B7|split;[exact L|split;[exact G|split;[exact D|split;[|split;[exact Mw|exact Dw]]]]]]].
intros c Tc;apply K,Far;right;lia.
Qed.

Lemma bind_run {F} k sh f args tail(s t:state 64 F):evaluate(DecCall k sh f args tail,s)=(None,t) ->
exists body ls rt v z last,Qz81.entry_call s f args body ls rt /\evaluate(body,set_locals ls(dec_clock s))=(Some(panSem.Return v),z) /\
evaluate(tail,set_var k v(set_locals(locals s)z))=(None,last) /\t=leave_local s last k.
Proof.
intros Run;destruct(normal_lexical_binding _ _ _ _ _ _ _ Run)as(u & last & Edge & Body & ->).
inversion Edge;subst;do 6 eexists;split;[eassumption|split;[eassumption|split;[eassumption|reflexivity]]].
Qed.
Lemma leave_local_other {F}(s t:state 64 F)k y:k<>y ->FLOOKUP(locals(leave_local s t k))y=FLOOKUP(locals t)y.
Proof. intros N;unfold leave_local;cbn[set_locals locals];rewrite res_var_lookup;destruct(decide(k=y));[contradiction|reflexivity]. Qed.
Definition creation_call_at {F}(m:state 64 F)h0 bo arr pl rows n bs cells (u:state 64 F)(minimum:N):=
forall(t:state 64 F)b ls rt v,Qz81.entry_call u(strlit "get_account")[Var Local(strlit "sender")]b ls rt ->
evaluate(b,set_locals ls(dec_clock u))=(Some(panSem.Return v),t) ->minimum<=clock t ->mapped u ->be u=be m ->frozen bo arr pl rows n bs cells m h0 u ->
forall hu,heap_ptr_at u hu ->aligned 3 hu=true ->w2n hu<=w2n heap_limit ->
frozen bo arr pl rows n bs cells m h0 t /\(forall c,w2n h0<=w2n c ->w2n c+8<=w2n hu ->memory t c=memory u c) /\
(exists ht,heap_ptr_at t ht /\aligned 3 ht=true /\w2n hu<=w2n ht<=w2n heap_limit) /\memaddrs t=memaddrs u /\be t=be u /\
FLOOKUP(globals t)(strlit "keccak_st")=FLOOKUP(globals u)(strlit "keccak_st") /\
FLOOKUP(globals t)(strlit "keccak_pad")=FLOOKUP(globals u)(strlit "keccak_pad").

Definition creation_frame {F}(m:state 64 F)h0 bo arr pl rows n bs cells:=
forall(u t:state 64 F)b ls rt v,Qz81.entry_call u(strlit "get_account")[Var Local(strlit "sender")]b ls rt ->
evaluate(b,set_locals ls(dec_clock u))=(Some(panSem.Return v),t) ->mapped u ->be u=be m ->frozen bo arr pl rows n bs cells m h0 u ->
forall hu,heap_ptr_at u hu ->aligned 3 hu=true ->w2n hu<=w2n heap_limit ->
frozen bo arr pl rows n bs cells m h0 t /\(forall c,w2n h0<=w2n c ->w2n c+8<=w2n hu ->memory t c=memory u c) /\
(exists ht,heap_ptr_at t ht /\aligned 3 ht=true /\w2n hu<=w2n ht<=w2n heap_limit) /\memaddrs t=memaddrs u /\be t=be u /\
FLOOKUP(globals t)(strlit "keccak_st")=FLOOKUP(globals u)(strlit "keccak_st") /\
FLOOKUP(globals t)(strlit "keccak_pad")=FLOOKUP(globals u)(strlit "keccak_pad").




(* the creation branch: get_account (explicit frame), ct = alloc(24), compute_contract_address, six stores with m+32 := ct *)
Definition creation_lookup_word {F}(s:state 64 F) minimum (x:word 64):=
forall(t:state 64 F)b ls rt v,Qz81.entry_call s(strlit "get_account")[Var Local(strlit "sender")]b ls rt ->
evaluate(b,set_locals ls(dec_clock s))=(Some(panSem.Return v),t) ->minimum<=clock t ->
forall hp,heap_ptr_at s hp ->aligned 3 hp=true ->w2n hp<=w2n heap_limit ->w2n x+8<=w2n hp ->memory t x=memory s x.

Lemma creation_branch_words {F}(m s6 s7:state 64 F)h0 bo arr pl rows n bs cells mv(tab:word 64)ev H6 st pad minimum:
heap_ptr_at m h0 ->transaction_request_invariant bo arr pl rows n bs cells m ->
(forall c a,cells c ->catalog_read_word m h0 bs pl rows n bo arr c a ->w2n sponge_frontier<=w2n a) ->
creation_call_at m h0 bo arr pl rows n bs cells s6 minimum ->minimum<=clock s7 ->
mapped s6 ->be s6=be m ->frozen bo arr pl rows n bs cells m h0 s6 ->
FLOOKUP(locals s6)(strlit "m")=Some(ValWord mv) ->FLOOKUP(locals s6)(strlit "empty")=Some(ValWord ev) ->
w2n h0<=w2n mv ->w2n mv+176<=w2n tab ->w2n sponge_frontier<=w2n h0 ->
heap_ptr_at s6 H6 ->aligned 3 H6=true ->w2n H6<=w2n heap_limit ->keccak_scratch_layout s6 st pad sponge_frontier ->
evaluate(creation_branch,s6)=(None,s7) ->
gas_cell s7 mv 104=panSem.Word(n2w 0) /\
(forall field,(field<=24 \/ field=40 \/ field=48) ->w2n mv+56<=w2n H6 ->gas_cell s7 mv field=gas_cell s6 mv field) /\
(forall x,w2n sponge_frontier<=w2n x ->w2n x+8<=w2n h0 ->creation_lookup_word s6 minimum x ->memory s7 x=memory s6 x) /\
frozen bo arr pl rows n bs cells m h0 s7 /\mapped s7 /\be s7=be m /\
(forall y,y<>strlit "sa" ->y<>strlit "ct" ->FLOOKUP(locals s7)y=FLOOKUP(locals s6)y) /\memaddrs s7=memaddrs s6 /\
(forall c:word 64,w2n tab<=w2n c ->w2n c+8<=w2n H6 ->memory s7 c=memory s6 c) /\
(exists H7 ctv,heap_ptr_at s7 H7 /\aligned 3 H7=true /\aligned 3 ctv=true /\w2n H6<=w2n ctv /\w2n ctv+24<=w2n H7 /\w2n H7<=w2n heap_limit /\
memory s7(mv+n2w 32)%w=panSem.Word ctv) /\pred_set.IN(mv+n2w 32)%w(memaddrs s6).
Proof.
intros H0 Im Sp GA Cut M6 B6 P6 Lm Le Hm Mt Fh Hs6 Al6 Li6 Lay Run.
pose proof(w2n_lt tab)as Tt.
assert(H6lo:w2n h0<=w2n H6).
{ pose proof(frozen_core_at bo arr pl rows n bs cells m h0 s6 M6 B6 P6)as(_ & _ & (q & Q & Ql & _) & _).
unfold heap_ptr_at in Q,Hs6;rewrite Hs6 in Q;injection Q as <-;exact Ql. }
rewrite creation_branch_shape in Run.
destruct(bind_run _ _ _ _ _ s6 s7 Run)as(b1 & ls1 & rt1 & v1 & u1 & last & En1 & Ev1 & Inner & ->).
destruct(GA u1 b1 ls1 rt1 v1 En1 Ev1 ltac:(pose proof(evaluate_clock _ _ _ _ Inner) as Time;change(clock last<=clock u1)in Time;exact(N.le_trans _ _ _ Cut Time)) M6 B6 P6 H6 Hs6 Al6 Li6)as(Pu1 & Ku1 & (h1 & Hh1 & Ah1 & Lo1 & Hi1) & Du1 & Bu1 & Ks1 & Kp1).
set(en:=set_var(strlit "sa")v1(set_locals(locals s6)u1))in *.
assert(Men:mapped en)by exact(mapped_preserved _ _ _ _ Ev1(M6:mapped(set_locals ls1(dec_clock s6)))).
assert(Ben:be en=be m)by(unfold en;cbn[set_var set_locals be];rewrite Bu1;exact B6).
assert(Pen:frozen bo arr pl rows n bs cells m h0 en)by(apply(frozen_same bo arr pl rows n bs cells m h0 u1 en);[reflexivity|exact Pu1]).
assert(Hen:heap_ptr_at en h1)by exact Hh1.
destruct(bind_run _ _ _ _ _ en last Inner)as(b2 & ls2 & rt2 & v2 & u2 & last2 & En2 & Ev2 & Tail & ->).
destruct(alloc_call_frame en u2 _ b2 ls2 rt2 v2(proj1 Men)En2 Ev2)as(p & nb & Hp & Av & -> & Mu2 & Du2 & Bu2 & Cu2 & Gu2 & Hn2 & Room & Lim2).
cbn[extra.OPT_MMAP eval]in Av;injection Av as Enb;subst nb.
unfold heap_ptr_at in Hp,Hen;rewrite Hen in Hp;injection Hp as <-.
set(en2:=set_var(strlit "ct")(ValWord h1)(set_locals(locals en)u2))in *.
assert(Men2:mapped en2)by(split;[exact(eq_trans Cu2(proj1 Men))|exact(eq_trans Du2(proj2 Men))]).
assert(Ben2:be en2=be m)by(unfold en2;cbn[set_var set_locals be];rewrite Bu2;exact Ben).
assert(Ghk:forall k,k<>strlit "heap_ptr" ->FLOOKUP(globals en2)k=FLOOKUP(globals en)k)by exact Gu2.
assert(He2:heap_ptr_at en2(heap_next h1(n2w 24)))by exact Hn2.
assert(Pen2:frozen bo arr pl rows n bs cells m h0 en2).
{ pose proof(frozen_core_at bo arr pl rows n bs cells m h0 en Men Ben Pen)as Cen.
apply frozen_of_core;apply(frozen_step bo arr pl rows n bs cells m h0 Im H0 en en2 h1 Cen Hen Men2 Ben2).
- exists(heap_next h1(n2w 24));split;[exact He2|split;[change(w2n heap_limit)with 2952790016 in Hi1;pose proof(Room Hi1);change(w2n(n2w 24:word 64))with 24 in *;lia|exact Lim2]].
- intros a _;unfold en2;cbn[set_var set_locals memory];rewrite Mu2;reflexivity.
- intros k In;exact(Ghk k(catalog_not_heap k In)). }
destruct(seq_done _ _ _ _ Tail)as(y1 & Ec & Es).
assert(Lct:FLOOKUP(locals en2)(strlit "ct")=Some(ValWord h1))
by(unfold en2;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|N0];[reflexivity|contradiction N0;reflexivity]).
assert(Lay2:keccak_scratch_layout en2 st pad sponge_frontier).
{ destruct Lay as(Ks & Kp & Rest);split;[|split;[|exact Rest]].
- rewrite(Ghk(strlit "keccak_st")ltac:(discriminate));change(FLOOKUP(globals u1)(strlit "keccak_st")=Some(ValWord st));rewrite Ks1;exact Ks.
- rewrite(Ghk(strlit "keccak_pad")ltac:(discriminate));change(FLOOKUP(globals u1)(strlit "keccak_pad")=Some(ValWord pad));rewrite Kp1;exact Kp. }
pose proof(call_clock_nonzero _ _ _ _ _ Ec)as Ck.
destruct(ordinary_call_exit _ _ _ _ _ Ec Logic.I)as(vs3 & b3 & ls3 & rt3 & v3 & z3 & Args3 & L3 & Body3 & _ & Ey1).
assert(Ent3:Qz81.entry_call en2(strlit "compute_contract_address")
[Var Local(strlit "sender");Op asm.Sub[panLang.Load One(Op asm.Add[Var Local(strlit "sa");panLang.Const(n2w 0)]);panLang.Const(n2w 1)];Var Local(strlit "ct")]b3 ls3 rt3)
by(exists vs3;exact(conj Args3(conj L3 Ck))).
assert(H2lim:w2n h1+24<=w2n(heap_next h1(n2w 24)))
by(change(w2n heap_limit)with 2952790016 in Hi1;pose proof(Room Hi1);change(w2n(n2w 24:word 64))with 24 in *;lia).
destruct(contract_keep en2 z3 _ b3 ls3 rt3 v3 st pad(heap_next h1(n2w 24))(fun a=>w2n sponge_frontier<=w2n a /\w2n a+8<=w2n h1)
(proj1 Men2)Ent3 Lay2 He2 Lim2 ltac:(intros a(A & _);exact A)ltac:(intros a(_ & A);lia)
ltac:(intros vs o Av No;rewrite(out_dest en2(strlit "ct")_ _ h1 vs o Lct Av No);
split;[change(w2n heap_limit)with 2952790016 in Hi1;change(dimword 64)with 18446744073709551616;lia|intros a(_ & A);exact A])
Body3)as(Kept3 & Hz3).
assert(Fn3:FLOOKUP guest_table(strlit "compute_contract_address")=Some([(strlit "addr",One);(strlit "nonce",One);(strlit "out",One)],
(function_body guestFn_compute_contract_address,One)))by(vm_compute;reflexivity).
rewrite(mapped_body _ _ _ _ _ _ _ _ _(proj1 Men2)Fn3 L3)in Body3.
pose proof(writer_keys writer_member _ guestFn_compute_contract_address en2 z3 ls3 _(proj1 Men2)contract_keys Body3)as K3.
destruct(evaluate_invariants _ _ _ _ Body3)as(D3 & _ & B3 & _).
subst y1.
set(y1:=set_locals(locals en2)z3)in *.
assert(My1:mapped y1)by exact(mapped_preserved _ _ _ _ Body3(Men2:mapped(set_locals ls3(dec_clock en2)))).
assert(By1:be y1=be m)by(unfold y1;cbn[set_locals be];rewrite B3;exact Ben2).
assert(Py1:frozen bo arr pl rows n bs cells m h0 y1).
{ pose proof(frozen_core_at bo arr pl rows n bs cells m h0 en2 Men2 Ben2 Pen2)as Ce2.
apply frozen_of_core;apply(frozen_step_reads m h0 bo arr pl rows n bs cells en2 y1 Ce2 My1 By1).
- exists(heap_next h1(n2w 24));split;[exact Hz3|].
pose proof Ce2 as(_ & _ & (q & Q & Ql & _) & _);unfold heap_ptr_at in Q,He2;rewrite He2 in Q;injection Q as <-;split;[exact Ql|exact Lim2].
- intros a(c & Hc & Rd);unfold y1;cbn[set_locals memory];apply Kept3;split;[exact(Sp c a Hc Rd)|].
pose proof(frozen_below bo arr pl rows n bs cells m h0 Im H0 c a Hc Rd);lia.
- exact K3. }
assert(Ly1:locals y1=locals en2)by reflexivity.
assert(Lmy:FLOOKUP(locals y1)(strlit "m")=Some(ValWord mv))
by(rewrite Ly1;unfold en2;rewrite set_var_key by discriminate;unfold en;cbn[set_locals locals];rewrite set_var_key by discriminate;exact Lm).
assert(Ley:FLOOKUP(locals y1)(strlit "empty")=Some(ValWord ev))
by(rewrite Ly1;unfold en2;rewrite set_var_key by discriminate;unfold en;cbn[set_locals locals];rewrite set_var_key by discriminate;exact Le).
assert(Wd:forall o e,List.In(o,e)creation_stores ->forall(s:state 64 F)v,locals s=locals y1 ->eval s e=Some v ->exists w,v=ValWord w).
{ intros o e In s v Ls Ev;cbn[creation_stores List.In]in In.
destruct In as[E|[E|[E|[E|[E|[E|[]]]]]]];injection E as <- <-;
first[exact(scalar_load_word s _ v Ev)
|cbn[eval]in Ev;rewrite Ls,Ly1,Lct in Ev;injection Ev as <-;eauto
|cbn[eval]in Ev;rewrite Ls,Ley in Ev;injection Ev as <-;eauto
|cbn[eval]in Ev;injection Ev as <-;eauto]. }
destruct(m_chain_frame creation_stores y1 last2 mv Es Lmy Wd)as(K & L & G & D & B & C).
assert(Ne:forall o e,List.In(o,e)(List.tl creation_stores) ->(mv+n2w 32)%w<>(mv+n2w o)%w).
{ intros o e In E;cbn[creation_stores List.tl List.In]in In;
destruct In as[Eq|[Eq|[Eq|[Eq|[Eq|[]]]]]];injection Eq as <- <-;apply(f_equal(@w2n 64))in E;rewrite !off_word in E by lia;lia. }
destruct(m_chain_head(Var Local(strlit "ct"))(List.tl creation_stores)y1 last2 mv Es Lmy Wd Ne)as(w & Ew & Mw & Dw).
cbn[eval]in Ew;rewrite Ly1,Lct in Ew;injection Ew as <-.
assert(Far:forall c:word 64,(w2n c<w2n mv \/w2n mv+176<=w2n c) ->forall o e,List.In(o,e)creation_stores ->c<>(mv+n2w o)%w).
{ intros c Out o e In E;subst c;cbn[creation_stores List.In]in In;
destruct In as[Eq|[Eq|[Eq|[Eq|[Eq|[Eq|[]]]]]]];injection Eq as <- <-;rewrite off_word in Out by lia;lia. }
assert(Mlast:mapped last2)by(split;[rewrite C;exact(proj1 My1)|rewrite D;exact(proj2 My1)]).
assert(Blast:be last2=be m)by(rewrite B;exact By1).
assert(Plast:frozen bo arr pl rows n bs cells m h0 last2).
{ pose proof(frozen_core_at bo arr pl rows n bs cells m h0 y1 My1 By1 Py1)as Cy.
apply frozen_of_core;apply(frozen_step_low bo arr pl rows n bs cells m h0 Im H0 y1 last2 Cy Mlast Blast G).
intros a A;apply K,Far;left;lia. }
assert(Dy:memaddrs y1=memaddrs s6)by(transitivity(memaddrs en2);[exact D3|transitivity(memaddrs en);[exact Du2|exact Du1]]).
split.
{ exact(m_chain_last_literal (List.firstn 5 creation_stores) 104 (n2w 0) y1 last2 mv Es Lmy Wd). }
split.
{ intros field Small Fit;unfold gas_cell;cbn[leave_local set_locals memory].
assert(Off:w2n(mv+n2w field)%w=w2n mv+field)by(apply off_word;lia).
rewrite K by(intros o e In E;cbn[creation_stores List.In]in In;
destruct In as[Eq|[Eq|[Eq|[Eq|[Eq|[Eq|[]]]]]]];injection Eq as <- <-;apply(f_equal(@w2n 64))in E;rewrite !off_word in E by lia;lia).
unfold y1;cbn[set_locals memory];rewrite(Kept3 (mv+n2w field)%w ltac:(split;lia)).
unfold en2;cbn[set_var set_locals memory];rewrite Mu2;apply Ku1;lia. }
split.
{ intros x Floor Below Lookup;cbn[leave_local set_locals memory].
rewrite(K x(Far x ltac:(left;lia)));unfold y1;cbn[set_locals memory].
rewrite(Kept3 x ltac:(split;lia));unfold en2;cbn[set_var set_locals memory];rewrite Mu2.
refine(Lookup u1 b1 ls1 rt1 v1 En1 Ev1 _ H6 Hs6 Al6 Li6 ltac:(lia));pose proof(evaluate_clock _ _ _ _ Inner) as Time;
change(clock last2<=clock u1)in Time;change(minimum<=clock last2)in Cut;lia. }
split;[apply(frozen_same bo arr pl rows n bs cells m h0 last2);[reflexivity|exact Plast]|].
split;[split;[exact(proj1 Mlast)|exact(proj2 Mlast)]|].
split;[exact Blast|].
split;[intros y Na Nc;rewrite(leave_local_other s6 _ _ y ltac:(intros E;exact(Na(eq_sym E))));
rewrite(leave_local_other en _ _ y ltac:(intros E;exact(Nc(eq_sym E))));rewrite L,Ly1;unfold en2;
rewrite set_var_key by(intros E;exact(Nc(eq_sym E)));unfold en;cbn[set_locals locals];rewrite set_var_key by(intros E;exact(Na(eq_sym E)));reflexivity|].
split;[cbn[leave_local set_locals memaddrs];rewrite D;exact Dy|].
split;[intros c C1 C2;cbn[leave_local set_locals memory];rewrite(K c(Far c ltac:(right;lia)));unfold y1;cbn[set_locals memory];
rewrite(Kept3 c ltac:(split;lia));unfold en2;cbn[set_var set_locals memory];rewrite Mu2;unfold en;cbn[set_var set_locals memory];exact(Ku1 c ltac:(lia)C2)|].
split;[exists(heap_next h1(n2w 24)),h1;split;[unfold heap_ptr_at;cbn[leave_local set_locals globals];rewrite G;exact Hz3|]|rewrite<-Dy;exact Dw].
split;[exact(aligned_heap_next h1(n2w 24))|split;[exact Ah1|]];split;[lia|split;[lia|split;[exact Lim2|cbn[leave_local set_locals memory];exact Mw]]].
Qed.





Lemma eval_cmp_eq {F}(s:state 64 F)e1 e2 a b:eval s e1=Some(ValWord a) ->eval s e2=Some(ValWord b) ->
eval s(Cmp asm.Equal e1 e2)=Some(ValWord(if bool_decide(a=b)then n2w 1 else n2w 0)).
Proof. intros A B;cbn[eval];rewrite A,B;reflexivity. Qed.
Lemma caller_path_marked {F}mk target(u:state 64 F)p s:caller_path mk target u p s ->mk p=true ->u=s.
Proof. intros P M;destruct P;[reflexivity|congruence|congruence|congruence]. Qed.

(* LEVEL4: from the empty allocation to invoke_message. *)
Definition created_warm_key_range {F}(s:state 64 F) (msg fence:word 64):=
gas_cell s msg 104=panSem.Word(n2w 0) /\
exists (key lo hi hp:word 64) warm,gas_cell s msg 32=panSem.Word key /\heap_ptr_at s hp /\
aligned 3 key=true /\w2n msg+176<=w2n key /\w2n fence<=w2n lo /\24<=w2n hi-w2n lo /\w2n hi<=w2n hp /\
owned_query 20 (fun b len=>b=lo /\len=w2n hi-w2n lo) key /\
List.Forall2(represents_block_row s msg)message_access_rows warm /\
(forall r,List.In r warm ->instance_ready s hp r /\
forall b len,instance_segments r b len ->segment_apart lo(w2n hi-w2n lo)b len).










Example memzero_heap_keys:writer_keys_ok hash_member[strlit "heap_ptr"](function_body guestFn_memzero)=true.
Proof. vm_compute;reflexivity. Qed.
(* msg_new returns the heap pointer p and leaves heap_next p 176 *)
Lemma msg_new_heap {F}(s t:state 64 F)ret p:code s=guest_table ->heap_ptr_at s p ->
evaluate(function_body guestFn_msg_new,s)=(Some(panSem.Return ret),t) ->heap_ptr_at t(heap_next p(n2w 176)) /\ret=ValWord p.
Proof.
intros C Hp E;destruct(returned_bind_state _ _ _ _ _ _ _ _ E)as(vs & pc & ls & rt & val & u & last & A & L & B & Body & ->).
injection A as <-;unfold lookup_code in L;rewrite C,alloc_lookup_fields in L;destruct(_ && _)%bool in L;[injection L as BP LS RT;subst pc ls rt|discriminate].
lazymatch type of B with evaluate(_,?st)=_=>destruct(heap_alloc_return st u(n2w 176)val C eq_refl B)as(m & Hm & Space & Lim & -> & Mem & G) end.
unfold heap_ptr_at in Hp;change(FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord m))in Hm;rewrite Hp in Hm;injection Hm as <-.
lazymatch type of Body with evaluate(_,?st)=_=>set(entry:=st)in Body end.
assert(M:has_word entry(strlit "m")p)by(unfold entry,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(call_then_return _ _ _ _ _ _ Body)as(args & p2 & ls2 & rt2 & val2 & z & A2 & L2 & Clear & End).
cbn[extra.OPT_MMAP eval]in A2;rewrite M in A2;injection A2 as <-.
pose proof(returned_expression _ _ _ _ End)as V;change(FLOOKUP(locals entry)(strlit "m")=Some ret)in V;rewrite M in V;injection V as <-.
apply return_local_state in End;subst last.
assert(Ce:code entry=guest_table)by exact(eq_trans(evaluate_code_invariant _ _ _ _ B)C).
unfold lookup_code in L2;rewrite Ce,memzero_lookup_region in L2;destruct(_ && _)%bool in L2;[injection L2 as BP LS RT;subst p2 ls2 rt2|discriminate L2].
pose proof memzero_heap_keys as K;unfold writer_keys_ok in K;cbn[forallb]in K;rewrite Bool.andb_true_r in K;apply Bool.andb_true_iff in K as(Cl & Sf).
lazymatch type of Clear with evaluate(_,?cs)=_=>pose proof(run_keeps_key _ _ Cl(function_body guestFn_memzero,cs)Ce Sf _ _ Clear)as Hz end.
split;[|reflexivity].
unfold heap_ptr_at;cbn[leave_local empty_locals set_locals globals].
change(FLOOKUP(globals z)(strlit "heap_ptr")=Some(ValWord(heap_next p(n2w 176)))).
rewrite Hz;change(FLOOKUP(globals u)(strlit "heap_ptr")=Some(ValWord(heap_next p(n2w 176))));rewrite G,FLOOKUP_UPDATE.
destruct(decide _)as[_|N0];[reflexivity|contradiction N0;reflexivity].
Qed.
(* any store into the m record keeps the words below m *)
Lemma m_store_low {F}(u t:state 64 F)off e mv:mapped u ->evaluate(m_store off e,u)=(None,t) ->FLOOKUP(locals u)(strlit "m")=Some(ValWord mv) ->
w2n mv+off<dimword 64 ->
(forall c,w2n c<w2n mv ->memory t c=memory u c) /\locals t=locals u /\globals t=globals u /\memaddrs t=memaddrs u /\be t=be u /\code t=code u.
Proof.
intros Mu Run Lm Fit.
assert(A:eval u(Op asm.Add[Var Local(strlit "m");panLang.Const(n2w off)])=Some(ValWord(mv+n2w off)%w))
by exact(increment_eval u(strlit "m")mv(n2w off)Lm).
unfold m_store in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite A in Run.
destruct(eval u e)as[v|];[|discriminate Run].
cbn[ValWord]in Run;rewrite(proj2 Mu)in Run.
destruct(mem_stores _ _ _ _)as[mem|]eqn:W;[injection Run as <-|discriminate Run].
cbn[set_memory memory locals globals memaddrs be code].
assert(Fl:w2n mv<=w2n(mv+n2w off)%w)by(rewrite off_word by lia;lia).
split;[intros c Lc;exact(stores_above _ _ _ _(w2n mv)Fl W c Lc)|repeat split].
Qed.

Lemma heap_next_ge(p n:word 64):w2n p+w2n n+7<dimword 64 ->w2n p+w2n n<=w2n(heap_next p n).
Proof.
intros B;unfold heap_next;rewrite w2n_align;change(N.pow 2 3)with 8.
assert(W:w2n(p+(n+n2w 7))%w=w2n p+w2n n+7).
{ unfold word_add;rewrite !w2n_n2w;change(w2n(n2w 7:word 64))with 7.
rewrite(N.mod_small(w2n n+7))by lia;rewrite N.mod_small by lia;lia. }
rewrite W;pose proof(N.div_mod(w2n p+w2n n+7)8 ltac:(lia))as D;pose proof(N.mod_lt(w2n p+w2n n+7)8 ltac:(lia));lia.
Qed.

(* the msg_new binding and the m field stores up to the aa binding *)
Definition mark_msg(p:prog 64):=match p with DecCall k _ f [] _=>bool_decide(k=strlit "m") && bool_decide(f=strlit "msg_new")|_=>false end.
Definition msg_node:=Eval vm_compute in match first_mark mark_msg(transaction_after_fresh false)with Some p=>p|None=>panLang.Skip end.
Definition msg_cont:=match msg_node with DecCall _ _ _ _ c=>c|_=>panLang.Skip end.
Fixpoint stores_of(p:prog 64):list(N*exp 64):=match p with
|Seq(panLang.Store(Op asm.Add[Var Local x;panLang.Const c])e)r=>if bool_decide(x=strlit "m") then(w2n c,e)::stores_of r else[]
|_=>[] end.
Fixpoint seq_stores(l:list(N*exp 64))(k:prog 64):prog 64:=match l with[]=>k|(o,e)::r=>Seq(m_store o e)(seq_stores r k)end.
Definition msg_store_list:=Eval vm_compute in stores_of msg_cont.
Example msg_node_shape:msg_node=DecCall(strlit "m")One(strlit "msg_new")[]msg_cont.
Proof. vm_compute;reflexivity. Qed.
Example msg_cont_shape:msg_cont=seq_stores msg_store_list aa_node.
Proof. vm_compute;reflexivity. Qed.
Example msg_store_offsets:forallb(fun x=>fst x<?176)msg_store_list=true.
Proof. vm_compute;reflexivity. Qed.
Example msg_sponge_keys:forallb(fun k=>keeps_key k sponge_allow msg_node)(map strlit ["keccak_st";"keccak_pad"])=true.
Proof. vm_compute;reflexivity. Qed.

Lemma seq_stores_walk {F}l k root(st0 s:state 64 F)site mv:
caller_path process_message_binding invoke_message site(seq_stores l k)s ->reached root st0(seq_stores l k)s ->mapped s ->
FLOOKUP(locals s)(strlit "m")=Some(ValWord mv) ->(forall o e,List.In(o,e)l ->w2n mv+o<dimword 64) ->
exists t,caller_path process_message_binding invoke_message site k t /\reached root st0 k t /\
(forall c,w2n c<w2n mv ->memory t c=memory s c) /\locals t=locals s /\globals t=globals s /\memaddrs t=memaddrs s /\be t=be s /\code t=code s.
Proof.
revert s;induction l as[|[o e]r IH];intros s P Q Ms Lm Fit.
- exists s;split;[exact P|split;[exact Q|repeat split]].
- cbn[seq_stores]in P,Q.
destruct(path_seq_r _ _ _ _ _ _ _ _ Q P eq_refl)as(x & E & P' & Q').
destruct(m_store_low s x o e mv Ms E Lm(Fit o e(or_introl eq_refl)))as(K & L & G & D & B & C).
destruct(IH x P' Q' ltac:(split;[rewrite C;exact(proj1 Ms)|rewrite D;exact(proj2 Ms)])ltac:(rewrite L;exact Lm)
ltac:(intros o' e' In;exact(Fit o' e'(or_intror In))))as(t & Pt & Qt & Kt & Lt & Gt & Dt & Bt & Ct).
exists t;split;[exact Pt|split;[exact Qt|split;[intros c Lc;rewrite(Kt c Lc);exact(K c Lc)|repeat split;congruence]]].
Qed.

(* the aa constructor from any frozen state at the aa binding *)
Lemma aa_constructor_at {F}(m sn:state 64 F)h0 bo arr pl rows n bs cells site:
heap_ptr_at m h0 ->transaction_request_invariant bo arr pl rows n bs cells m ->
mapped sn ->be sn=be m ->frozen bo arr pl rows n bs cells m h0 sn ->(forall hp,heap_ptr_at sn hp ->aligned 3 hp=true) ->
(forall hp,heap_ptr_at sn hp ->sourceBase<=w2n hp) ->
caller_path process_message_binding invoke_message site aa_node sn ->
exists s1 tab stop,caller_path process_message_binding invoke_message site aa_cont s1 /\child_run aa_node sn aa_cont s1 /\
FLOOKUP(locals s1)(strlit "aa")=Some(ValWord tab) /\created_table s1 tab stop 20 24 /\heap_ptr_at sn tab /\
frozen bo arr pl rows n bs cells m h0 s1 /\mapped s1 /\be s1=be m /\
(forall y,y<>strlit "aa" ->FLOOKUP(locals s1)y=FLOOKUP(locals sn)y) /\
(forall x,w2n x+8<=w2n tab ->memory s1 x=memory sn x).
Proof.
intros H0 Im Ms Bs Ps Al Base R.
pose proof(frozen_core_at bo arr pl rows n bs cells m h0 sn Ms Bs Ps)as Cs.
pose proof Cs as(_ & _ & (tab & Tab & Lo & Hi) & _).
rewrite aa_node_shape in R.
inversion R as[Mk|? ? ? ? ? ? Mk|? ? ? ? Mk|k sh f args q s pc ls rt v mid Mk Enter Ev S1 S2 Path];subst;
try(vm_compute in Mk;discriminate Mk).
assert(Fn:FLOOKUP guest_table(strlit "htab_new")=Some([(strlit "key_len",One);(strlit "cap",One)],(function_body guestFn_htab_new,One)))
by(vm_compute;reflexivity).
pose proof Enter as(vs & Args & Look & _);cbn[constructor_operands extra.OPT_MMAP eval]in Args;injection Args as <-.
pose proof Look as Look';unfold lookup_code in Look';rewrite(proj1 Ms),Fn in Look';destruct(_ && _)%bool in Look';[injection Look' as Body Loc Shape;subst|discriminate Look'].
lazymatch type of Ev with evaluate(_,?ent)=_=>
destruct(returned_record_constructor ent mid tab 20 24 32 _ Ms Tab(Base tab Tab)Hi(Al tab Tab)ltac:(vm_compute;reflexivity)
ltac:(unfold has_word;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity)
ltac:(unfold has_word;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity)Ev)as(-> & stop & Created) end.
assert(Af:allocator_site(strlit "htab_new")=true)by(vm_compute;reflexivity).
destruct(allocator_effect sn mid _ _ _ _ _ _ tab Af Ms Enter Ev Tab Hi)as(Grow & Low & Keys).
destruct(evaluate_invariants _ _ _ _ Ev)as(_ & _ & Byte & _).
assert(Pm:frozen bo arr pl rows n bs cells m h0 mid).
{ apply frozen_of_core;apply(frozen_step bo arr pl rows n bs cells m h0 Im H0 sn mid tab Cs Tab);[| |exact Grow|exact Low|exact Keys].
- exact(mapped_preserved _ _ _ _ Ev(Ms:mapped(set_locals _(dec_clock sn)))).
- rewrite Byte;exact Bs. }
exists(set_var(strlit "aa")(ValWord tab)(set_locals(locals sn)mid)),tab,stop.
split;[exact Path|split;[rewrite aa_node_shape;eapply continuation_run;eassumption|split;[|split;[|split;[exact Tab|]]]]].
- cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|N0];[reflexivity|contradiction N0;reflexivity].
- exact Created.
- split;[apply(frozen_frame bo arr pl rows n bs cells m h0 mid);[reflexivity|exact Pm]|split].
+ exact(mapped_preserved _ _ _ _ Ev(Ms:mapped(set_locals _(dec_clock sn)))).
+ split;[cbn[set_var set_locals be];rewrite Byte;exact Bs|].
split;[|exact Low];intros y Ny;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);[congruence|reflexivity].
Qed.

(* The warming tail composed from the msg_new binding: the frozen anchor is the state a at that binding (h0 = mv),
   sn is the later aa binding, and level2_walk, level3_keys and level4_suffix run from there. *)



(* warming_from_msg with KS and KK stated at the anchor a, transported to s1 *)


Definition seeded_recipient {F}(s:state 64 F)mv (valid:word 64->Prop):=
exists key,gas_cell s mv 24=panSem.Word key /\eval s(tx_load 152)=Some(ValWord key) /\valid key.
Definition warmed_recipient {F}(s:state 64 F)mv (valid:word 64->Prop):=
exists key,gas_cell s mv 24=panSem.Word key /\((key<>n2w 0 ->gas_cell s mv 32=panSem.Word key) /\(key=n2w 0 ->created_warm_key_range s mv mv)) /\valid key.



Definition warming_header_transfer {F}(a site:state 64 F)mv:=
forall field value,(field<=24 \/ field=40 \/ field=48) ->
(forall sn s1 tab,reached msg_node a aa_node sn ->child_run aa_node sn aa_cont s1 ->heap_ptr_at sn tab ->
gas_cell s1 mv field=value) ->gas_cell site mv field=value.
Definition warming_word_transfer {F}(a site:state 64 F)(mv:word 64):=
forall x,w2n sponge_frontier<=w2n x ->w2n x+8<=w2n mv ->
(forall u,reached msg_node a creation_branch u ->
FLOOKUP(locals u)(strlit "sender")=FLOOKUP(locals a)(strlit "sender") ->
(forall y,88<=w2n y ->w2n y+8<=w2n mv ->memory u y=memory a y) ->
creation_lookup_word u (clock site)x) ->memory site x=memory a x.














(* KS and KK on the actual allocation path: the sender and al_keys blocks end below the heap pointer at the msg_new binding. *)
Definition mark_bind(x f:string)(p:prog 64):=match p with DecCall k _ g _ _=>bool_decide(k=strlit x) && bool_decide(g=strlit f)|_=>false end.
Definition sender_node:=Eval vm_compute in match first_mark(mark_bind "sender" "alloc")(transaction_after_fresh false)with Some p=>p|None=>panLang.Skip end.
Definition keys_node:=Eval vm_compute in match first_mark(mark_bind "al_keys" "alloc")(transaction_after_fresh false)with Some p=>p|None=>panLang.Skip end.
Definition bind_cont(p:prog 64):=match p with DecCall _ _ _ _ c=>c|_=>panLang.Skip end.
Definition keys_size:exp 64:=Op asm.Add[Panop Mul[Var Local(strlit "nkeys");panLang.Const(n2w 52)];panLang.Const(n2w 8)].
Fixpoint spine_keeps(x:mlstring)(mk:prog 64->bool)(p:prog 64):bool:=if mk p then true else match p with
|Seq a b=>keeps_local x a && spine_keeps x mk b |Dec k _ _ b=>negb(bool_decide(k=x)) && spine_keeps x mk b
|DecCall k _ _ _ b=>negb(bool_decide(k=x)) && spine_keeps x mk b |_=>true end.
Example sender_node_shape:sender_node=DecCall(strlit "sender")One(strlit "alloc")[panLang.Const(n2w 24)](bind_cont sender_node).
Proof. vm_compute;reflexivity. Qed.
Example keys_node_shape:keys_node=DecCall(strlit "al_keys")One(strlit "alloc")[keys_size](bind_cont keys_node).
Proof. vm_compute;reflexivity. Qed.
Example alloc_observers:
forallb(excluded_entry mark_msg Qz3ad.writer_family)(functions guestAst)=true /\
forallb(excluded_entry(mark_bind "sender" "alloc")Qz3ad.writer_family)(functions guestAst)=true /\
forallb(excluded_entry(mark_bind "al_keys" "alloc")Qz3ad.writer_family)(functions guestAst)=true.
Proof. vm_compute;split;[reflexivity|split;reflexivity]. Qed.
Example alloc_floor_checks:output_tail_floor_check(transaction_after_fresh false)=true /\
output_tail_floor_check(bind_cont sender_node)=true /\output_tail_floor_check(bind_cont keys_node)=true.
Proof. vm_compute;split;[reflexivity|split;reflexivity]. Qed.
Example alloc_locals_kept:spine_keeps(strlit "sender")mark_msg(bind_cont sender_node)=true /\
spine_keeps(strlit "al_keys")mark_msg(bind_cont keys_node)=true /\spine_keeps(strlit "nkeys")mark_msg(bind_cont keys_node)=true.
Proof. vm_compute;split;[reflexivity|split;reflexivity]. Qed.
Example alloc_first_marks:
first_mark(fun p=>mark_msg p || mark_bind "sender" "alloc" p)(transaction_after_fresh false)=Some sender_node /\
first_mark(fun p=>mark_msg p || mark_bind "al_keys" "alloc" p)(bind_cont sender_node)=Some keys_node.
Proof. vm_compute;split;reflexivity. Qed.
Example alloc_nodes_differ:mark_msg sender_node=false /\mark_msg keys_node=false /\mark_bind "sender" "alloc" msg_node=false /\
mark_bind "al_keys" "alloc" msg_node=false /\mark_msg msg_node=true /\mark_bind "sender" "alloc" sender_node=true /\mark_bind "al_keys" "alloc" keys_node=true.
Proof. vm_compute;repeat split. Qed.

Lemma caller_path_keeps {F}x mk target(u:state 64 F)p s:caller_path mk target u p s ->spine_keeps x mk p=true ->
FLOOKUP(locals u)x=FLOOKUP(locals s)x.
Proof.
induction 1 as[Mk|k sh e b s v Mk Ev Sh Path IH|a b s mid Mk Ev Path IH|k sh f args q s pc ls rt v mid Mk Enter Ev S1 S2 Path IH];
intros K;[reflexivity| | |];cbn[spine_keeps]in K;rewrite Mk in K;apply andb_true_iff in K as(K1 & K2).
- rewrite(IH K2);apply set_var_key;intros E;subst k;rewrite(proj2(bool_decide_spec _)eq_refl)in K1;discriminate K1.
- rewrite(IH K2);exact(keeps_local_sound x(a,s)K1 None mid Ev(or_introl eq_refl)).
- rewrite(IH K2);rewrite set_var_key;[reflexivity|intros E;subst k;rewrite(proj2(bool_decide_spec _)eq_refl)in K1;discriminate K1].
Qed.
Lemma caller_path_split_gen {F}mk m2 target(u:state 64 F)p s:caller_path mk target u p s ->
caller_path(fun q=>mk q || m2 q)target u p s \/
exists nd sn,m2 nd=true /\caller_path(fun q=>mk q || m2 q)nd sn p s /\caller_path mk target u nd sn.
Proof.
induction 1 as[Mk|k sh e b s v Mk Ev Sh Path IH|a b s mid Mk Ev Path IH|k sh f args q s pc ls rt v mid Mk Enter Ev S1 S2 Path IH].
- left;apply at_mark;rewrite Mk;reflexivity.
- destruct(m2(Dec k sh e b))eqn:M2.
+ right;exists(Dec k sh e b),s;split;[exact M2|split;[apply at_mark;rewrite M2,orb_true_r;reflexivity|eapply after_dec;eassumption]].
+ destruct IH as[L|(nd & sn & An & L & R)];[left|right;exists nd,sn;split;[exact An|split;[|exact R]]];
eapply after_dec;try eassumption;rewrite Mk,M2;reflexivity.
- destruct(m2(Seq a b))eqn:M2.
+ right;exists(Seq a b),s;split;[exact M2|split;[apply at_mark;rewrite M2,orb_true_r;reflexivity|eapply after_seq;eassumption]].
+ destruct IH as[L|(nd & sn & An & L & R)];[left|right;exists nd,sn;split;[exact An|split;[|exact R]]];
eapply after_seq;try eassumption;rewrite Mk,M2;reflexivity.
- destruct(m2(DecCall k sh f args q))eqn:M2.
+ right;exists(DecCall k sh f args q),s;split;[exact M2|split;[apply at_mark;rewrite M2,orb_true_r;reflexivity|eapply after_bind;eassumption]].
+ destruct IH as[L|(nd & sn & An & L & R)];[left|right;exists nd,sn;split;[exact An|split;[|exact R]]];
eapply after_bind;try eassumption;rewrite Mk,M2;reflexivity.
Qed.

Theorem alloc_bounds_at_anchor {F}(mid a:state 64 F)h0 mv nk:
mapped mid ->heap_ptr_at mid h0 ->88<=w2n h0 ->w2n h0<=w2n heap_limit ->
caller_path mark_msg msg_node a(transaction_after_fresh false)mid ->heap_ptr_at a mv ->
FLOOKUP(locals a)(strlit "nkeys")=Some(ValWord nk) ->52*w2n nk+8<dimword 64 ->w2n nk<9223372036854775808 ->
(exists kv,FLOOKUP(locals a)(strlit "sender")=Some(ValWord kv) /\88<=w2n kv /\w2n kv+20<=w2n mv) /\
(exists akv nk',FLOOKUP(locals a)(strlit "al_keys")=Some(ValWord akv) /\FLOOKUP(locals a)(strlit "nkeys")=Some(ValWord nk') /\
w2n nk'<9223372036854775808 /\88<=w2n akv /\w2n akv+52*w2n nk'<=w2n mv).
Proof.
intros Mmid H0 G88 Lh P Ha Lnk Nfit Nb.
destruct alloc_observers as(Om & Os & Ok);destruct alloc_floor_checks as(Ff & Fs & Fk);destruct alloc_locals_kept as(Ks & Kk & Kn).
destruct alloc_first_marks as(F1 & F2);destruct alloc_nodes_differ as(D1 & D2 & D3 & D4 & D5 & D6 & D7).
assert(Init:pointer_property(above_floor(w2n h0))mid)by(exists h0;split;[exact H0|lia]).
change(w2n heap_limit)with 2952790016 in Lh.
(* the sender allocation *)
destruct(caller_path_split_gen mark_msg(mark_bind "sender" "alloc")msg_node a _ mid P)as[L|(nd & ss & An & Pss & Rest)].
{ exfalso;pose proof(caller_path_first _ _ _ _ _ L)as Fm;rewrite F1 in Fm.
pose proof(f_equal(option_map mark_msg)Fm)as G;vm_compute in G;discriminate G. }
pose proof(caller_path_first _ _ _ _ _ Pss)as Fm;rewrite F1 in Fm;injection Fm as <-.
pose proof(cut_path_reaches _ _ _ _ _ Pss)as Rss.
pose proof(path_mapped _ _ _ _ Mmid Rss)as Mss.
destruct(observed_output_floor(mark_bind "sender" "alloc")_ mid ss sender_node(w2n h0)Os(proj1 Mmid)Ff Init Rss D6)as(hs & Hs & Ls & Us).
rewrite sender_node_shape in Rest,Rss.
inversion Rest as[Mk|? ? ? ? ? ? Mk|? ? ? ? Mk|k sh f args q s pc ls rt v ms Mk Enter Ev S1 S2 Path];subst;
try(vm_compute in Mk;discriminate Mk).
destruct(alloc_call_frame ss ms _ _ _ _ _(proj1 Mss)Enter Ev)as(p & nb & Hp & Av & -> & _ & _ & _ & Csd & _ & Hn & Room & Lim).
cbn[extra.OPT_MMAP eval]in Av;injection Av as Enb;subst nb.
unfold heap_ptr_at in Hp;rewrite Hs in Hp;injection Hp as <-.
pose proof(Room Us)as Room';change(w2n(n2w 24:word 64))with 24 in Room';change(w2n heap_limit)with 2952790016 in Us.
change(w2n heap_limit)with 2952790016 in Lim.
set(ss':=set_var(strlit "sender")(ValWord hs)(set_locals(locals ss)ms))in *.
assert(Rss':reached(transaction_after_fresh false)mid(bind_cont sender_node)ss')
by(rewrite sender_node_shape;eapply reached_child;[exact Rss|eapply continuation_run;[eassumption|exact Ev|first[eassumption|reflexivity]..]]).
assert(Cs':code ss'=guest_table)by(unfold ss';cbn[set_var set_locals code];rewrite Csd;exact(proj1 Mss)).
assert(Init1:pointer_property(above_floor(w2n(heap_next hs(n2w 24))))ss')by(exists(heap_next hs(n2w 24));split;[exact Hn|change(w2n heap_limit)with 2952790016;lia]).
destruct(observed_output_floor mark_msg(bind_cont sender_node)ss' a msg_node _ Om Cs' Fs Init1(cut_path_reaches _ _ _ _ _ Path)D5)
as(ha & Ha1 & La1 & _).
unfold heap_ptr_at in Ha;rewrite Ha in Ha1;injection Ha1 as <-.
pose proof(caller_path_keeps _ _ _ _ _ _ Path Ks)as Lsa.
assert(Lss:FLOOKUP(locals ss')(strlit "sender")=Some(ValWord hs))
by(unfold ss';cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|N0];[reflexivity|contradiction N0;reflexivity]).
split;[exists hs;split;[rewrite Lsa;exact Lss|split;lia]|].
(* the al_keys allocation *)
destruct(caller_path_split_gen mark_msg(mark_bind "al_keys" "alloc")msg_node a _ ss' Path)as[L2|(nd2 & sk & An2 & Pk & Rest2)].
{ exfalso;pose proof(caller_path_first _ _ _ _ _ L2)as Fm2;
change(first_mark(fun q=>mark_msg q || mark_bind "al_keys" "alloc" q)(bind_cont sender_node)=Some msg_node)in Fm2;rewrite F2 in Fm2.
pose proof(f_equal(option_map mark_msg)Fm2)as G;vm_compute in G;discriminate G. }
pose proof(caller_path_first _ _ _ _ _ Pk)as Fm2;
change(first_mark(fun q=>mark_msg q || mark_bind "al_keys" "alloc" q)(bind_cont sender_node)=Some nd2)in Fm2;rewrite F2 in Fm2;injection Fm2 as <-.
assert(Rk:reached(transaction_after_fresh false)mid keys_node sk)by exact(reached_trans _ _ _ _ _ _ Rss'(cut_path_reaches _ _ _ _ _ Pk)).
pose proof(path_mapped _ _ _ _ Mmid Rk)as Msk.
destruct(observed_output_floor(mark_bind "al_keys" "alloc")_ mid sk keys_node(w2n h0)Ok(proj1 Mmid)Ff Init Rk D7)as(hk & Hk & Lk & Uk).
rewrite keys_node_shape in Rest2.
inversion Rest2 as[Mk2|? ? ? ? ? ? Mk2|? ? ? ? Mk2|k2 sh2 f2 args2 q2 s2 pc2 ls2 rt2 v2 mk Mk2 Enter2 Ev2 S12 S22 Path2];subst;
try(vm_compute in Mk2;discriminate Mk2).
destruct(alloc_call_frame sk mk _ _ _ _ _(proj1 Msk)Enter2 Ev2)as(p2 & nb & Hp2 & Av2 & -> & _ & _ & _ & Cd2 & _ & Hn2 & Room2 & Lim2).
unfold heap_ptr_at in Hp2;rewrite Hk in Hp2;injection Hp2 as <-.
set(sk':=set_var(strlit "al_keys")(ValWord hk)(set_locals(locals sk)mk))in *.
pose proof(caller_path_keeps _ _ _ _ _ _ Path2 Kn)as Lnk2.
assert(Lnks:FLOOKUP(locals sk)(strlit "nkeys")=Some(ValWord nk)).
{ rewrite<-Lnk;rewrite Lnk2;unfold sk';rewrite set_var_key by discriminate;reflexivity. }
assert(Ek:eval sk keys_size=Some(ValWord(nk*n2w 52+(n2w 8+n2w 0))%w))by(cbn[keys_size eval extra.OPT_MMAP];rewrite Lnks;reflexivity).
cbn[extra.OPT_MMAP]in Av2;rewrite Ek in Av2;injection Av2 as Enb.
assert(Wn:w2n nb=w2n nk*52+8).
{ rewrite<-Enb,(proj1 WORD_ADD_0);rewrite<-(n2w_w2n nk)at 1;rewrite word_mul_n2w,word_add_n2w,w2n_n2w,N.mod_small by lia;reflexivity. }
pose proof(Room2 Uk)as Room2';change(w2n heap_limit)with 2952790016 in Uk.
change(w2n heap_limit)with 2952790016 in Lim2.
assert(Cs2:code sk'=guest_table)by(unfold sk';cbn[set_var set_locals code];rewrite Cd2;exact(proj1 Msk)).
assert(Init2:pointer_property(above_floor(w2n(heap_next hk nb)))sk')by(exists(heap_next hk nb);split;[exact Hn2|change(w2n heap_limit)with 2952790016;lia]).
destruct(observed_output_floor mark_msg(bind_cont keys_node)sk' a msg_node _ Om Cs2 Fk Init2(cut_path_reaches _ _ _ _ _ Path2)D5)
as(ha2 & Ha2 & La2 & _).
rewrite Ha in Ha2;injection Ha2 as <-.
pose proof(caller_path_keeps _ _ _ _ _ _ Path2 Kk)as Lak.
assert(Lks:FLOOKUP(locals sk')(strlit "al_keys")=Some(ValWord hk))
by(unfold sk';cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|N0];[reflexivity|contradiction N0;reflexivity]).
exists hk,nk;split;[rewrite Lak;exact Lks|split;[exact Lnk|split;[exact Nb|split;lia]]].
Qed.


(* the warming tail with KS and KK derived on the transaction allocation path from the post-state_fresh_tx state mid *)
End Qz19d2.

Module Qz19d3.
Import Qzae8.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzc49 Qzc47 Qz96d Qzc4a Qz876 Qz6ad Qz877 Qze3 Qz81 Qze1 Qz31e Qz318 Qz32a Qz1e Qz8ea Qz42 Qz56 Qz55 Qz3 Qz5 Qz1 Qz1c5 Qz44a Qz2d2 Qzd4 Qze6 Qz8eb.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Qz3b8 Qzd3b.
Import SourceSemantics.
Import Qzc46 Qz8ec Qz8f3 Qz44f Qz159 Qz4f Qzb5b Qzb1e Qzb5c Qzc48 Qz23 Qzb9c.
Import Qzd2c Qzd29 Qz4a Qzd2e.
Import Qzd2a Qz927.
Import Qzc49 Qz17c Qzd3a Qz1628 Qz18f9 Qz362 Qz8f Qz450 Qz173 Qz191e Qz1011 Qz1915 Qz2ac Qz18.
Import extra.
Lemma decoded_payload_before_block_record input ctxt s0 k h si pl:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start header_binding h ->has_word h(strlit "si")si ->memory h si=Word pl ->
exists bs,FLOOKUP(globals h)(strlit "bs")=Some(ValWord bs) /\w2n pl+136<=w2n bs.
Proof.
intros D start Site Si Obj;assert(C:code start=guest_table)by exact(evaluate_decls_functions _ guestAst s0 D).
destruct(recover_route _ _ _ _ _ _ (proj1 header_scan_checked) C Site)as(st & Reach & Route).
destruct(initialized_setup_descriptors input ctxt s0 k st D Reach)
as(si0 & p & fin & key & Si0 & Pl & Obj0 & Gap & Key & Front & Room & _ & _ & arr & n & Arr & Num & Bound & _).
destruct(header_binding_scan_data st h p arr n (path_code _ _ C _ _ Reach) Pl Arr Num ltac:(lia) Route)
as(_ & Mem & G & _ & _ & Loc).
unfold has_word in Si,Si0;rewrite Loc,Si0 in Si;injection Si as <-.
rewrite Mem,Obj0 in Obj;injection Obj as <-.
destruct(initialized_setup_withdrawal_workspace input ctxt s0 k st D Reach)
as(si' & p' & fin' & bs & Digit & S & P & O & Bot & W & Top & (hp & Hp & Floor & Limit) & (rows & cnt & R & N & _ & Small) & Bs & Before).
unfold has_word in S,P;rewrite Si0 in S;injection S as <-;rewrite Obj0 in O;injection O as <-.
exists bs;split;[rewrite G;exact Bs|lia].
Qed.
Import Qz8f2.
Theorem returned_withdrawals_after_block_key input ctxt s0 k en fin ret rows si0 pl0 arr0:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start payload_header_body en ->has_word en(strlit "si")si0 ->memory en si0=Word pl0 ->
evaluate(payload_header_body,en)=(Some(panSem.Return ret),fin) ->reached payload_header_body en withdrawal_builder_tail rows ->
FLOOKUP(globals rows)(strlit "wd_rlp_slices")=Some(ValWord arr0) ->
exists bs,FLOOKUP(globals fin)(strlit "bs")=Some(ValWord bs) /\w2n(pl0+n2w 56)%w+8<=w2n bs /\w2n bs+80<=w2n arr0 /\w2n(block_key_address bs)+64<=w2n arr0.
Proof.
intros D start At Input Payload Run Hit Array.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M At)as Me.
destruct(payload_header_binding_entry start en (proj1 M) At)as(h & bindings & rt & To & Act & Eq).
destruct(initialized_header_binding_descriptors input ctxt s0 k h D To)
as(hdr & si & pl & tx & n & Ptr & Cap & Table & Si & Obj & Low & Room & _).

assert(Fn:FLOOKUP guest_table(strlit "payload_header")=Some([(strlit "si",One)],(payload_header_body,One)))by(vm_compute;reflexivity).
assert(A:OPT_MMAP(eval h)[Var Local(strlit "si")]=Some[ValWord si])by(cbn[OPT_MMAP eval];rewrite Si;reflexivity).
destruct(entry_locals h _ _ _ _ _ _ _ _ _ (path_code _ _ (proj1 M) _ _ To) Fn Act A)as(_ & B);subst en;subst bindings.
change(Some(ValWord si)=Some(ValWord si0))in Input;injection Input as <-.
change(memory h si=Word pl0)in Payload;rewrite Obj in Payload;injection Payload as <-.
destruct(decoded_payload_before_block_record input ctxt s0 k h si pl D To Si Obj)as(bs & Block & RecordLow).
destruct(late_digest_before_withdrawals true _ fin rows hdr ret Me Ptr Cap Run Hit)as(dst & arr & R & W & Hd & Up & _).
rewrite Array in W;injection W as <-.
destruct Table as(bs1 & tab & B & _ & _ & Gap & Fit & _);rewrite Block in B;injection B as <-.
destruct(reached_header_block_tables input ctxt s0 k h D To)as(bs2 & hp & Name & Heap & KeyEnd & _).
rewrite Block in Name;injection Name as <-.
unfold heap_ptr_at in Ptr,Heap;rewrite Ptr in Heap;injection Heap as <-.
exists bs;split;[|rewrite frame_slot_offset by(pose proof(w2n_lt bs);lia);lia].
rewrite(run_keeps_key _ _ (proj1 Qzc49.block_pointer_after_init)(payload_header_body,_) (proj1 Me) eq_refl _ _ Run);exact Block.
Qed.
End Qz19d3.

Module Qz19d4.
Import Qz1010.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Ast.
Import Qz4f Qz8c Qzd4 Qz159 Qz5 Qz3 Qz1 Qz18 Qz2ac Qz1e Qz81 Qz38a Qz173 Qz8f Qz4d Qz63 Qz385 Qzbb5 Qz69.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.
Import extra.
Import Qz31e Qz31f Qz318 Qz1c2 Qzc58 Qz327 Qze7.
Import Qz1c6 Qzc5f Qz3b8 Qzc5b.
Import Qzc61 Qz190e Qz1917 Qz1912 Qz1910 Qz1e Qz8ad Qzb1e Qzb5b Qz8f3 Qz3ab Qz44f Qz159 Qze1 Qz8ea Qz8f4 Qze3 Qz23 Qz450 Qz362 Qzae8 Qz190d Qz383 Qz18fa.
Import SourceSemantics.
Import Qz1916 Qz191d Qz191e Qz191f Qz1920.
Import Qz1921 Qz1926 Qz19d3 Qz17c Qzc49 Qze0.
Import Qz8f2.
Theorem builder_withdrawal_key_order input ctxt s0 k block site caller args pl0 arr0:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
checked_live_saved_pairs start ->reached Qz1e.entry_call start block_body block ->
lreach block_body block site caller ->calls_here site(strlit "build_mpt_indexed")args ->
has_word caller(strlit "pl")pl0 ->FLOOKUP(globals caller)published_withdrawals_key=Some(ValWord arr0) ->
exists bs,FLOOKUP(globals block)(strlit "bs")=Some(ValWord bs) /\ w2n(pl0+n2w 56)%w+8<=w2n bs /\ w2n bs+80<=w2n arr0 /\w2n(block_key_address bs)+64<=w2n arr0.
Proof.
intros D start Sites At Path Here Local Published;pose proof(lreach_reached _ _ _ _ Path)as Inside.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
destruct(reached_execute_edge start block M At)as(before & A & Edge).
destruct(reached_returned_header_input start before (proj1 M) A)as(h & en & ret & fin & H & En & Whole & Resume & To & SiCall).
set(resumed:=set_var(strlit "hdr")ret(set_locals(locals h)fin))in *.
pose proof(reached_trans _ _ _ _ _ _ (reached_child _ _ _ _ _ _ To Edge) Inside)as Rest.
destruct(returned_header_count_and_descriptors input ctxt s0 k en fin ret D Sites En Whole)
as(rows & arr & n & hdr & mark & Hit & Addr & Num & Bound & Front & Room & Cap & Order & Table & Bs & Heap & Values & Payload).
assert(Ptr:FLOOKUP(globals caller)published_withdrawals_key=FLOOKUP(globals rows)published_withdrawals_key)
by(exact(execution_uses_published_pointer en rows caller h fin ret site (path_code _ _ (proj1 M) _ _ En) Hit Whole Rest)).
destruct Payload as(si & pl & initial & Si & Obj & Count & FrontCell & Fits & Digit & InitialFloor & FinalCount).
assert(CountBefore:memory before(pl+n2w 56)%w=Word(n2w n)).
{ rewrite(execution_payload_word_to_caller input ctxt s0 k resumed before initial (pl+n2w 56)%w D Sites Resume To Digit FrontCell Fits InitialFloor);exact FinalCount. }
destruct(returning_header_input_object input ctxt s0 k en fin ret si pl D Sites En Si Obj Whole)as(orig & SiDigit & SiFront & SiFit & SiFloor & SiValue).
assert(PtrBefore:memory before si=Word pl).
{ rewrite(execution_payload_word_to_caller input ctxt s0 k resumed before orig si D Sites Resume To SiDigit SiFront ltac:(lia) SiFloor);exact SiValue. }
assert(SiBefore:has_word before(strlit "si")si).
{ unfold has_word in *;rewrite(execution_caller_input_slot _ resumed before (path_code _ _ (proj1 M) _ _ Resume) To).
unfold resumed;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;rewrite <-SiCall;exact Si. }
pose proof(execute_input_local before block si (path_code _ _ (proj1 M) _ _ A) Edge SiBefore)as SiBlock.
assert(PtrBlock:memory block si=Word pl)by(inversion Edge;subst;exact PtrBefore).
pose proof(builder_payload_local block caller site args si pl SiBlock PtrBlock Path Here)as L.
unfold has_word in L,Local;rewrite L in Local;injection Local as <-.
rewrite Ptr,Addr in Published;injection Published as <-.
destruct(returned_withdrawals_after_block_key input ctxt s0 k en fin ret rows si pl arr D En Si Obj Whole Hit Addr)as(bs & Record & Before & After).
exists bs;split;[|exact(conj Before After)].
destruct(reached_keeps_key _ _ (proj1 Qzc49.block_pointer_after_init) constructor_tail resumed _ before (path_code _ _ (proj1 M) _ _ Resume) eq_refl To)as(_ & Const).
assert(Rec:FLOOKUP(globals before)(strlit "bs")=Some(ValWord bs))by(rewrite Const;exact Record).
inversion Edge;subst;exact Rec.
Qed.
End Qz19d4.

Module Qz19d5.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz1922 Qz1924 Qz1925 Qzcb8 Qz18d5 Qz378 Qzb1e Qz159 Qz4a Qz82c Qzb5b Qzcb0 Qz190d Qzae8 Qz44f Qz927 Qze3 Qz81 Qz31e Qz1010 Qz1c2 Qz8ad Qz18 Qz1e Qz3ab Qz23 Qz450 Qz173 Qz1 Qz4f Qz5.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import extra.
Import Qz600 Qz3ad Qz3ac Qz5bf Qz318 Qz1c4 Qz144b Qzb5c Qzaff Qze1 Qze3 Qz1011 Qzf7 Qz3 Qz450 Qz173.
Import Qz1926 Qz1927 Qz1773 Qzd4 Qz8c Qz1c5 Qz362 Qz378.
Import Qz1928 Qz1929 Qz192a Qz144e Qze0 Qzc5b Qz144d Qz1450 Qz192b Qz1900 Qz18ff.
Definition withdrawal_prefix_frame {F}(start:state 64 F):=forall block t s site caller args bo pl arr n mark,
reached Qz1e.entry_call start block_body block ->lreach block_body block site caller ->reached block_body block beacon_call_site t ->
caller_path(bind_key(strlit "txroot"))tx_root_allocation s beacon_call_site t ->lreach tx_root_allocation s site caller ->
calls_here site(strlit "build_mpt_indexed")args ->Some args=List.nth_error execute_builder_args 2 ->
has_word caller(strlit "pl")pl ->FLOOKUP(globals caller)published_withdrawals_key=Some(ValWord arr) ->
FLOOKUP(globals t)(strlit "bo")=Some(ValWord bo) ->allocated_through(w2n bo+88)(globals t) ->
w2n arr+16*n<=w2n mark ->w2n mark<=w2n bo ->owned_below(execution_withdrawal_frame pl arr mark n)mark ->
holds(execution_withdrawal_frame pl arr mark n)(memory t) ->holds(execution_withdrawal_frame pl arr mark n)(memory s).
Theorem execution_entries_from_prefix input ctxt s0 k:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
checked_live_saved_pairs start ->execution_array_values start ->withdrawal_prefix_frame start ->execution_index_entries start.
Proof.
intros D start Sites Values Prefix.
apply(execution_entries_from_descriptors input ctxt s0 k D Sites Values).
intros block site caller args ls At Path Here Enter Which.
apply(execution_withdrawal_entry_from_counted_frame input ctxt s0 k block site caller args ls D Sites At Path Here Which Enter).
intros t bo pl arr n mark Reach Tail Pl Ptr Bo Floor Fits Room Gap Below Held.
destruct(first_mark_run (bind_key(strlit "txroot"))(strlit "build_mpt_indexed")beacon_call_site tx_root_allocation t caller site args eq_refl Tail Here)as(s & Cut & Rest).
pose proof(lreach_reached _ _ _ _ (caller_path_lexical _ _ _ _ _ Cut))as Step.
assert(Cs:code start=guest_table)by exact(evaluate_decls_functions _ guestAst s0 D).
pose proof(reached_trans _ _ _ _ _ _ At Reach)as AtT;pose proof(reached_trans _ _ _ _ _ _ AtT Step)as AtS.
destruct(reached_tx_output_owner start s caller site args Cs AtS Rest Here Which)as(owner & Owner & Local).
destruct(txroot_preserves_beacon_floor t s (w2n bo+88) (path_code _ _ Cs _ _ AtT) Floor Step)as(hp & H & Low & Cap).
pose proof(Prefix block t s site caller args bo pl arr n mark At Path Reach Cut Rest Here Which Pl Ptr Bo Floor Room Gap Below Held)as F0.
destruct(builder_count_after_scratch input ctxt s0 k block site caller args pl D Sites At Path Here Pl)as(Front & Key).
apply(execution_final_builder_suffix input ctxt s0 k owner s site caller args hp (execution_withdrawal_frame pl arr mark n)
D Sites Values Owner Local Rest Here Which H Cap);[|exact F0].
intros a Cell;destruct(withdrawal_frame_cells_after_scratch start pl arr mark n Front Key Fits Room a Cell)as(F & K & Old).
split;[exact F|split;[exact K|lia]].
Qed.
End Qz19d5.

Module Qz19d6.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz1922 Qz1924 Qz1925 Qzcb8 Qz18d5 Qz378 Qzb1e Qz159 Qz4a Qz82c Qzb5b Qzcb0 Qz190d Qzae8 Qz44f Qz927 Qze3 Qz81 Qz31e Qz1010 Qz1c2 Qz8ad Qz18 Qz1e Qz3ab Qz23 Qz450 Qz173 Qz1 Qz4f Qz5.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import extra.
Import Qz600 Qz3ad Qz3ac Qz5bf Qz318 Qz1c4 Qz144b Qzb5c Qzaff Qze1 Qze3 Qz1011 Qzf7 Qz3 Qz450 Qz173.
Import Qz1926 Qz1927 Qz1773 Qzd4 Qz8c Qz1c5 Qz362 Qz378.
Import Qz1928 Qz1929 Qz192a Qz144e Qze0 Qzc5b Qz144d Qz1450 Qz192b Qz1900 Qz18ff.
Import Qz1453 Qz19d4 Qz19d5 Qz17c Qzc49 Qz64f.
Import Qz192f.
Definition six_beacon_writers f:=seven_beacon_writers f && negb(bool_decide(f=strlit "decode_transaction")).
End Qz19d6.

Module Qz19d7.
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
Import Qz394 Qz38b Qz55.
Import Qz396 Qz397.
Import Qz398 Qz3a7 Qz1c5.
Import Qz6d9 Qze1 Qz6dd Qz6db Qze0.
Import Qz6de Qz395 Qz39c Qz39a.

Import Parameters.
Import Qz82 Qz2e9 Qzfc Qz37f Qz2ac.
Import Qz6da.
Import Qz4a Qze3.

Import Qz2f2.
Import Qz5e5 Qz440 Qz395 Qz1 Qz1011 Qz42b Qz42a Qz63 Qz81.
Import Qz31f Qz32a Qz318 Qz40c Qz1e Qz31e.
(* Branch case of remaining_finish_entries, call-site bridge: a _node_rlp_finish(top,nd) call made from a state where the
   ready_node branch facts hold (branch_input at nd with the heap pointer hp, and the frame's payload word [top+40]=0)
   enters _node_rlp_finish in a state satisfying branch_frame_fields. The tag load at entry needs nd in memaddrs. *)




(* Every reached _node_rlp_finish entry is entered from its single call site fill_finish_call ([top;nd]). The finish body is
   recognised by a syntactic fingerprint (computable, unlike prog equality). *)


Definition fin_call(f:funname):bool:=bool_decide(f=strlit "_node_rlp_finish").
Definition calls_fin(p:prog 64):bool:=match p with panLang.Call _ f _|DecCall _ _ f _ _=>fin_call f|_=>false end.




(* Branch finish entries from the call-site readiness of branch frames. The premise is the branch part of
   ReadyWalkCertificate.ready_finish_sites read at the finish call (the pop arm of walk_choice runs in the same state),
   together with nd in memaddrs. *)




(* Case-split form: at each reached finish call the frame is either branch-ready or its node is not a branch. *)
End Qz19d7.

Module Qz19d8.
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
Import Qz394 Qz38b Qz55.
Import Qz396 Qz397.
Import Qz398 Qz3a7 Qz1c5.
Import Qz6d9 Qze1 Qz6dd Qz6db Qze0.
Import Qz6de Qz395 Qz39c Qz39a.

Import Parameters.
Import Qz82 Qz2e9 Qzfc Qz37f Qz2ac.
Import Qz6da.
Import Qz4a Qze3.

Import Qz2f2.
Import Qz19d7 Qz31f Qz32a Qz318 Qz40c Qz1e Qz31e.
Import Qz410 Qz336 Qz7b Qzc14 Qzfbb Qz101e.
Import Qz5e5 Qz3a5 Qz35c Qz411 Qz43e Qz65 Qz440 Qz63.
(* From the single finish call back to the walk_choice state of the same fill iteration, and to that iteration's tag load
   k:=[nd+0], which puts nd in memaddrs. Each step is reached_incoming with computable fingerprints, then the parent is
   pinned exactly by reached_selected. *)


Definition k_dec:=match rlp_walk with Dec _ _ _ q=>q|_=>panLang.Skip end.
Definition child_dec:=match k_dec with Dec _ _ _ q=>q|_=>panLang.Skip end.
Definition found_dec:=match child_dec with Dec _ _ _ q=>q|_=>panLang.Skip end.
Definition scan_seq:=match found_dec with Dec _ _ _ q=>q|_=>panLang.Skip end.
Definition scan_part:=match scan_seq with Seq a _=>a|_=>panLang.Skip end.
Definition pop_tail:=match fill_pop_arm with Seq _ b=>b|_=>panLang.Skip end.


Lemma scan_eq:scan_seq=Seq scan_part walk_choice. Proof. reflexivity. Qed.
Lemma found_eq:found_dec=Dec(strlit "found")One(panLang.Const(n2w 0))scan_seq. Proof. reflexivity. Qed.
Lemma child_eq:child_dec=Dec(strlit "child")One(panLang.Const(n2w 0))found_dec. Proof. reflexivity. Qed.


Definition mP(p:prog 64):bool:=match p with Seq a _=>calls_fin a|_=>false end.
Definition mW(p:prog 64):bool:=match p with If _ _ b=>mP b|_=>false end.
Definition mS(p:prog 64):bool:=match p with Seq _ b=>mW b|_=>false end.
Definition isDec(n:string)(m:prog 64->bool)(p:prog 64):bool:=match p with Dec k _ _ b=>bool_decide(k=strlit n) && m b|_=>false end.
Definition mF:=isDec "found" mS.
Definition mCh:=isDec "child" mF.
Definition mK:=isDec "k" mCh.
Definition back_props(m pm:prog 64->bool):Prop:=forallb(declaration_origin m(fun _=>false))(functions guestAst)=true /\
forallb(excluded_entry(disallowed_parent m pm)(fun _=>true))(functions guestAst)=true /\
excludes_site(disallowed_parent m pm)(fun _=>true)Qz1e.entry_call=true /\m Qz1e.entry_call=false.




Lemma back_step {F} m pm(start s:state 64 F) q:back_props m pm ->code start=guest_table ->
reached Qz1e.entry_call start q s ->m q=true ->
exists p x,reached Qz1e.entry_call start p x /\child_run p x q s /\pm p=true.
Proof.
intros(Dc & Pa & Ex & Rm)C At M.
destruct(reached_incoming m pm(fun _=>false)Dc Pa Qz1e.entry_call start s q C Ex Rm At M)
as(p & x & Rp & Ed & [Ok|(f & args & ls & rt & Bad & _)]);[exists p,x;auto|discriminate Bad].
Qed.
Lemma pin {F} m(start x:state 64 F) p t:code start=guest_table ->guest_sites m Qz1e.entry_call=[t] ->
reached Qz1e.entry_call start p x ->m p=true ->p=t.
Proof. intros C G R M;pose proof(reached_selected m Qz1e.entry_call start x p C R M)as I;rewrite G in I;destruct I as[<-|[]];reflexivity. Qed.




(* Composition with the ready walk. ready_choice_sites is ReadyWalkCertificate.ready_finish_sites without the premise that
   the finish call returns normally; readiness is a property of the choice state, and a reached finish entry need not
   return. choice_walks is the packed frame stack at reached choice states. *)
End Qz19d8.

Module Qz19d9.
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
Import Qz3 Qz1 Qz51 Qz4d Qz5 Qz64 Qz9d Qzf4 Qz1a Qz2 Qz1c Qz4a Qz8f.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz156 Qz67 Qz9f Qz63 Qzf0 Qz359 Qz86 Qz16a Qz18 Qz35c.
Import Qz35a Qz65 Qz50.
Import Qz9a Qzf5.
Import Qz99 Qz4f Qz8e.
Import Parameters.
Import alist.
Import Qz35d Qz35e Qz35f Qz4a Qz9a Qz67 Qz40.
Import Qz360.
Import Qz81 Qz1 Qz2 Qz42 Qz51 Qz64 Qz1c Qz363.
Import Qz364 Qz55 Qz56 Qzd4 Qz365.
Import Qz366 Qz367 Qzc3.
Import Qz368 Qze1.
Import Qz7e Qz7c Qz207 Qz7f Qz28 Qz2d7 Qz2b1 Qz2ae Qz18 Qzc Qzb Qz2b0.
Import Qz369 Qzb3 Qzc7 Qz80 Qz2d8 Qz1d6 Qz76 Qzb7 Qz1ee Qz7b.
Import Qz1e Qz723 Qz6d8 Qz2d6 Qz75a.
Import Qz76c.
Import Qz76d Qz397.
Import Qz3a5.
Definition scratch_fill_quote:=outer_quote trie_ops_table (loop_extra rlp_walk fill_step_ticks scratch_walk_limit) guestFn__node_rlp_fill.
Definition scratch_fill_cost:=Eval vm_compute in match scratch_fill_quote with Some n=>n|None=>0 end.
Lemma scratch_fill_checked:scratch_fill_quote=Some scratch_fill_cost.
Proof. vm_compute;reflexivity. Qed.


Lemma scratch_fill_routine {F} root (start:state 64 F):scratch_walk_sites root start ->
reached_budget root start (function_body guestFn__node_rlp_fill) scratch_fill_cost.
Proof.
intro Size;refine(reached_quote_with_loops root start _ _ (trie_base_env root start) _ _ _ scratch_fill_checked).
cbn [function_body guestFn__node_rlp_fill body reached_loops];repeat split;try exact I.
intros e P;injection P as <-;exact(scratch_walk_work root start Size).
Qed.
Definition scratch_wrapper_table:=fold_left add_counted_call trie_wrappers (trie_ops_table
|+ (strlit "_mpt_insert_node",fallback_entry_price) |+ (strlit "_mpt_delete_node_body",packed_delete_cost)
|+ (strlit "_node_rlp_fill",scratch_fill_cost)).
Definition scratch_trie_root:=Eval vm_compute in match normal_lookup scratch_wrapper_table(strlit "mpt_root") with Some n=>n|None=>0 end.
End Qz19d9.

Module Qz19da.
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
Import Qz731 Qz1 Qz732 Qz733 Qz29b Qz71e.
Import Qz739 Qz73b Qz195 Qz3c2 Qz3cf.
Import Qz3e1 Qz73c Qz73d.
Import Qz73e Qz759.
Import Qz161.
Import Qz76d.
Import Qz19d9.
Definition scratch_traversal_root_quote:=full_root_calc fallback_set_price scratch_trie_root from_witness_work.
Definition scratch_traversal_root_price:=Eval vm_compute in match scratch_traversal_root_quote with Some n=>n|None=>0 end.
End Qz19da.

Module Qz19db.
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
Import Qz731 Qz1 Qz732 Qz733 Qz29b Qz71e.
Import Qz739 Qz73b Qz195 Qz3c2 Qz3cf.
Import Qz3e1 Qz73c Qz73d.
Import Qz73e Qz759.
Import Qz161.
Import Qz2d6 Qz75a Qz76d Qz397.
Import Qz3a5 Qz19d9 Qz19da.
Import Qz859.
Section MappedInverseCertificate.
Variable rollback:prog 64->state 64 HostMemory->Prop.
Hypothesis priced:forall root start,rollback root start ->reached_budget root start (function_body guestFn_htab_truncate)(8+truncate_cost(2^64)).




Local Opaque sorted_bal_price capped_word_price scratch_traversal_root_price counted_access_price full_root_calc transaction_cost incorporation_work capped_message_price.




End MappedInverseCertificate.
End Qz19db.

Module Qz19dc.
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
Import Qz40f Qz40c Qz3a8 Qz63.
Import Qz410.









Lemma walk_backedge {F} (s t:state 64 F):
child_run (While stack_guard rlp_walk) s (While stack_guard rlp_walk) t ->
trie_loop_on stack_guard s /\clock s<>0 /\evaluate(rlp_walk,dec_clock s)=(None,t).
Proof.
intro Edge;inversion Edge;subst;try discriminate.
destruct H6 as [->| ->].
- split;[eexists;split;eassumption|auto].
- exfalso;eapply(row_free_sound rlp_walk eq_refl F);eassumption.
Qed.
End Qz19dc.

Module Qz19dd.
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
Import Qz6d0 Qz6d8 Qz393 Qz1e Qz397.
Import alist.
Import Qz6d9 Qze1.
Local Opaque guest_table.
Import Qz6da.
Import Qze0.
Import Qz3ec Qz3eb.
Fixpoint has_walk_tail (p:prog 64):bool:=marks_walk_tail p ||
match p with
|Dec _ _ _ b|DecCall _ _ _ _ b|While _ b|Call(Some(_,Some(_,(_,b)))) _ _=>has_walk_tail b
|Seq a b|If _ a b=>has_walk_tail a || has_walk_tail b
|_=>false end.
Fixpoint walk_spine (p:prog 64):bool:=match p with
|Dec _ _ _ b=>walk_spine b
|DecCall _ _ _ _ b=>(negb(marks_walk_tail p) || negb(has_walk_tail b)) && walk_spine b
|Seq a b=>negb(has_walk_tail a) && ((negb(marks_walk_tail p) || negb(has_walk_tail b)) && walk_spine b)
|If _ a b=>negb(has_walk_tail a || has_walk_tail b)
|While _ b|Call(Some(_,Some(_,(_,b)))) _ _=>negb(has_walk_tail b)
|_=>true end.
Definition checked_spine_entry(d:funname*(list(varname*shape)*(prog 64*shape))):=
let p:=fst(snd(snd d)) in (negb(has_walk_tail p) || bool_decide(fst d=strlit "_node_rlp_fill")) && walk_spine p.
Example guest_walk_spines:forallb checked_spine_entry(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Local Transparent guest_table.
Lemma all_spines f ps b rt:FLOOKUP guest_table f=Some(ps,(b,rt)) ->
(negb(has_walk_tail b)||bool_decide(f=strlit "_node_rlp_fill")) && walk_spine b=true.
Proof.
change(FLOOKUP(FUPDATE_LIST FEMPTY(functions guestAst)) f=Some(ps,(b,rt)) ->(negb(has_walk_tail b)||bool_decide(f=strlit "_node_rlp_fill")) && walk_spine b=true).
rewrite FLOOKUP_FUPDATE_LIST;destruct(ALOOKUP _ _) as [v|] eqn:L;[|discriminate].
intros [= ->];apply ALOOKUP_In in L;apply List.in_rev in L;pose proof guest_walk_spines as T.
rewrite forallb_forall in T;exact(T _ L).
Qed.
Lemma walk_path_contains {F} (u:state 64 F) p s:caller_path marks_walk_tail fill_loop_tail u p s ->has_walk_tail p=true.
Proof.
induction 1;[reflexivity| | |];cbn [has_walk_tail];rewrite H;cbn;try assumption.
all:apply Bool.orb_true_iff;right;assumption.
Qed.
Definition walk_path_post {F} (post:state 64 F->Prop) p s:=forall u,caller_path marks_walk_tail fill_loop_tail u p s ->post u.
Lemma clean_buffer_post {F} (post:state 64 F->Prop) p s:has_walk_tail p=false ->walk_path_post post p s.
Proof. intros Missing u P;pose proof(walk_path_contains u p s P);congruence. Qed.
Lemma clean_walk_spine p:has_walk_tail p=false ->walk_spine p=true.
Proof.
induction p;cbn [has_walk_tail walk_spine];try reflexivity;
repeat match goal with |-context[match ?o with _=>_ end]=>destruct o as [o|] || destruct o end;
intros H;repeat rewrite Bool.orb_false_iff in H;intuition;repeat match goal with H:?x=false |-context[?x]=>rewrite H end;
cbn;auto.
Qed.
End Qz19dd.

Module Qz19de.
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
Import Qz6d0 Qz6d8 Qz393 Qz1e Qz397.
Import alist.
Import Qz6d9 Qze1.
Local Opaque guest_table.
Import Qz6da.
Import Qze0.
Import Qz3ec Qz3eb Qz19dd Qz2d8 Qz3a5 Qz63.
Local Opaque guest_table.
Section Transfers.
Context {F:Type} (post:state 64 F->Prop) (start:state 64 F).
Hypothesis finish:forall st,reached Qz1e.entry_call start (function_body guestFn__node_rlp_fill) st ->
walk_path_post post (function_body guestFn__node_rlp_fill) st.
Definition spine_fact p s:=walk_spine p=true /\walk_path_post post p s.
Lemma off_spine p s:has_walk_tail p=false ->spine_fact p s.
Proof. intro H;exact(conj(clean_walk_spine p H)(clean_buffer_post post p s H)). Qed.
Lemma enter_spine s f args b ls rt:code s=guest_table ->Qz81.entry_call s f args b ls rt ->
reached Qz1e.entry_call start b(set_locals ls(dec_clock s)) ->spine_fact b(set_locals ls(dec_clock s)).
Proof.
intros C (vs & _ & L & _) R;unfold lookup_code in L;rewrite C in L.
destruct(FLOOKUP guest_table f) as [[ps [p sh]]|] eqn:D;[|discriminate L].
destruct(_ && _)%bool in L;[injection L as <- _ _|discriminate L];destruct(proj1(andb_true_iff _ _)(all_spines _ _ _ _ D)) as [Name Sp].
split;[exact Sp|destruct(has_walk_tail p) eqn:Has;[|exact(clean_buffer_post post _ _ Has)]].
cbn in Name;apply bool_decide_spec in Name;subst f;rewrite decl_node_rlp_fill in D;injection D as _ <- _;apply finish,R.
Qed.
Theorem every_spine_post p s:code start=guest_table ->reached Qz1e.entry_call start p s ->spine_fact p s.
Proof.
intros C R;induction R.
- apply off_spine;reflexivity.
- destruct IHR as [Sp Post];pose proof(path_code _ _ C _ _ R) as Code;destruct H;cbn [walk_spine] in Sp.
+ split;[exact Sp|intros dest Path;apply(Post dest);eapply after_dec;[reflexivity|exact H|exact H0|exact Path]].
+ apply andb_true_iff in Sp as [No _];apply off_spine,Bool.negb_true_iff,No.
+ apply andb_true_iff in Sp as [_ Rest];apply andb_true_iff in Rest as [Safe S].
destruct(marks_walk_tail(Seq p q)) eqn:Mark.
* cbn in Safe;apply off_spine,Bool.negb_true_iff,Safe.
* split;[exact S|intros dest Path;apply(Post dest);eapply after_seq;eassumption].
+ apply Bool.negb_true_iff in Sp;apply Bool.orb_false_iff in Sp as [A B];destruct(negb _);apply off_spine;assumption.
+ eapply enter_spine;[exact Code|exact H|eapply reached_child;[exact R|eapply called_run;eassumption]].
+ eapply enter_spine;[exact Code|exact H|eapply reached_child;[exact R|eapply bound_run;eassumption]].
+ apply off_spine,Bool.negb_true_iff,Sp.
+ apply off_spine;cbn [has_walk_tail marks_walk_tail];apply Bool.negb_true_iff,Sp.
+ apply off_spine,Bool.negb_true_iff,Sp.
+ apply andb_true_iff in Sp as [Safe S];destruct(marks_walk_tail(DecCall key sh f args q)) eqn:Marked.
* cbn in Safe;apply off_spine,Bool.negb_true_iff,Safe.
* split;[exact S|intros dest Path;apply(Post dest);eapply after_bind;eassumption].
Qed.
Theorem at_guest_walk_tail s:code start=guest_table ->reached Qz1e.entry_call start fill_loop_tail s ->post s.
Proof. intros C Site;exact(proj2(every_spine_post _ _ C Site) s (at_mark marks_walk_tail fill_loop_tail s eq_refl)). Qed.
End Transfers.

Import Qz2ac.
Theorem installed_walk_tail {F} (start s:state 64 F): mapped start ->
(forall st,reached Qz1e.entry_call start (function_body guestFn__node_rlp_fill) st ->
guest_arenas st) ->
reached Qz1e.entry_call start fill_loop_tail s ->guest_arenas s /\exists q,packed_walk s q [q].
Proof.
intros M Sites Visit;eapply(at_guest_walk_tail (fun st=>guest_arenas st /\exists q,packed_walk st q [q]) start);[|exact(proj1 M)|exact Visit].
intros st R dest Path;destruct(first_fill_path st dest (path_mapped _ _ _ _ M R) (Sites _ R) Path) as (A & q & node & Stack & _);split;[exact A|exists q;exact Stack].
Qed.
End Qz19de.

Module Qz19df.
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
Import Qz6d0 Qz6d8 Qz393 Qz1e Qz397.
Import alist.
Import Qz6d9 Qze1.
Local Opaque guest_table.
Import Qz6da.
Import Qze0.
Import Qz3ec Qz3eb.
Import Qz19dc Qz19de.
Definition looks_like_walk (p:prog 64):=match p with
|While _ (Dec k _ _ _)=>bool_decide(k=strlit "nd")|_=>false end.
Definition check_edge p child (below:list(prog 64)):=
if looks_like_walk child then p::below else below.
Fixpoint walk_parents (p:prog 64):list(prog 64):=match p with
|Dec _ _ _ b|DecCall _ _ _ _ b|While _ b|Call(Some(_,Some(_,(_,b)))) _ _=>check_edge p b(walk_parents b)
|Seq a b|If _ a b=>check_edge p a(walk_parents a)++check_edge p b(walk_parents b)
|_=>[] end.
Definition parents_in_decl(d:funname*(list(varname*shape)*(prog 64*shape))):=walk_parents(fst(snd(snd d))).
Definition unmarked_decl(d:funname*(list(varname*shape)*(prog 64*shape))):=negb(looks_like_walk(fst(snd(snd d)))).
Example guest_walk_parents:flat_map parents_in_decl(functions guestAst)=[fill_loop_tail].
Proof. vm_compute;reflexivity. Qed.
Example walk_is_never_function_body:forallb unmarked_decl(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Definition valid_parents p:=forall q,In q(walk_parents p) ->q=fill_loop_tail.
Local Transparent guest_table.
Lemma called_parent_facts f ps b rt:FLOOKUP guest_table f=Some(ps,(b,rt)) ->
valid_parents b /\looks_like_walk b=false.
Proof.
change guest_table with (FUPDATE_LIST FEMPTY(functions guestAst)).
rewrite FLOOKUP_FUPDATE_LIST;destruct(ALOOKUP _ _) as [v|] eqn:L;[|discriminate].
intros [= ->];apply ALOOKUP_In in L;apply List.in_rev in L;split.
- intros q InQ;assert(Found:In q(flat_map parents_in_decl(functions guestAst))) by
(apply in_flat_map;exists(f,(ps,(b,rt)));split;assumption).
rewrite guest_walk_parents in Found;destruct Found as [Eq|[]];symmetry;exact Eq.
- pose proof walk_is_never_function_body as OK;rewrite forallb_forall in OK;apply Bool.negb_true_iff;exact(OK _ L).
Qed.
Local Opaque guest_table.
Definition edge_facts (p:prog 64) (children:list(prog 64)):=forall q,In q children ->q=fill_loop_tail.
Lemma one_edge_facts p b:edge_facts p(check_edge p b(walk_parents b)) ->
valid_parents b /\(looks_like_walk b=true ->p=fill_loop_tail).
Proof.
unfold edge_facts,check_edge;destruct(looks_like_walk b);intros H;split;try discriminate;
[intros q K;apply H;right;exact K|intros;apply H;left;reflexivity|exact H].
Qed.
Lemma two_edge_facts p a b:edge_facts p(check_edge p a(walk_parents a)++check_edge p b(walk_parents b)) ->
(valid_parents a /\(looks_like_walk a=true ->p=fill_loop_tail)) /\
(valid_parents b /\(looks_like_walk b=true ->p=fill_loop_tail)).
Proof. intro H;split;apply one_edge_facts;intros q K;apply H;apply in_or_app;auto. Qed.
End Qz19df.

Module Qz19e0.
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
Import Qz6d0 Qz6d8 Qz393 Qz1e Qz397.
Import alist.
Import Qz6d9 Qze1.
Local Opaque guest_table.
Import Qz6da.
Import Qze0.
Import Qz3ec.

Import Qz19df Qz19de Qz19dc Qz3a5 Qz410 Qz3eb Qz63.
Lemma parent_at_call {F} (s:state 64 F) name args b ls rt:code s=guest_table ->
Qz81.entry_call s name args b ls rt ->valid_parents b /\looks_like_walk b=false.
Proof.
intros C (vs & Args & L & _);unfold lookup_code in L;rewrite C in L.
destruct(FLOOKUP guest_table name) as [[ps [p sh]]|] eqn:D;[|discriminate].
destruct(_ && _)%bool in L;[injection L as <- _ _|discriminate];eapply called_parent_facts;exact D.
Qed.
Lemma live_walk_edge {F} (s t:state 64 F) p q:code s=guest_table ->valid_parents p ->
child_run p s q t -> valid_parents q /\(looks_like_walk q=true -> p=fill_loop_tail \/p=q).
Proof.
intros C P Edge;destruct Edge.
- destruct(one_edge_facts _ _ P);auto.
- destruct(two_edge_facts _ _ _ P) as [[V Parent] _];auto.
- destruct(two_edge_facts _ _ _ P) as [_ [V Parent]];auto.
- destruct(two_edge_facts _ _ _ P) as [[V1 Parent1] [V2 Parent2]];destruct(negb _);auto.
- destruct(parent_at_call _ _ _ _ _ _ C H) as [V N];split;[exact V|congruence].
- destruct(parent_at_call _ _ _ _ _ _ C H) as [V N];split;[exact V|congruence].
- destruct(one_edge_facts _ _ P);auto.
- auto.
- destruct(one_edge_facts _ _ P);auto.
- destruct(one_edge_facts _ _ P);auto.
Qed.
Lemma reached_walk_parents {F} (start s:state 64 F) p:code start=guest_table ->
reached Qz1e.entry_call start p s ->valid_parents p.
Proof.
intros C Site;induction Site;[intros q []|].
exact(proj1(live_walk_edge _ _ _ _ (path_code _ _ C _ _ Site) IHSite H)).
Qed.
Import Qz2ac Qz3e9.
Definition healthy_walk {F} (s:state 64 F):=guest_arenas s /\exists sp frames,packed_walk s sp frames.
Definition fill_entry_arenas {F} (start:state 64 F):=
forall st,reached Qz1e.entry_call start (function_body guestFn__node_rlp_fill) st ->guest_arenas st.

Lemma installed_first_entry {F} (start s u:state 64 F) p:mapped start ->fill_entry_arenas start ->
p<>While stack_guard rlp_walk ->reached Qz1e.entry_call start p s ->
child_run p s (While stack_guard rlp_walk) u ->healthy_walk u.
Proof.
intros Map Install Different Site Edge;pose proof(proj1 Map) as C.
destruct(live_walk_edge _ _ _ _ (path_code _ _ C _ _ Site) (reached_walk_parents _ _ _ C Site) Edge)
as [_ Parent];destruct(Parent eq_refl) as [->|Eq];[|contradiction].
assert(Eq:u=s) by(inversion Edge;reflexivity).
subst u;destruct(installed_walk_tail start s Map Install Site) as (A & q & Stack);split;[exact A|exists q,[q];exact Stack].
Qed.
Lemma packed_guard_move {F} root (start s t:state 64 F) sp frames:
reached root start (While stack_guard rlp_walk) s ->mapped s ->guest_arenas s ->
packed_walk s sp frames ->trie_loop_on stack_guard s ->clock s<>0 ->
preserved_finish_links root start ->evaluate(rlp_walk,dec_clock s)=(None,t) ->
exists next after,packed_walk t next after /\push_or_pop sp next frames after.
Proof.
intros Here Map Arena Stack (w & G & On) Clock Protect Run;destruct frames as [|q rest].
- destruct Stack as (_ & _ & Top & _).
change(FLOOKUP(locals s)(strlit "top")=Some(ValWord(n2w 0))) in Top.
cbn [stack_guard run_guard eval] in G;rewrite Top in G.
change(Some(ValWord(n2w 0))=Some(ValWord w)) in G;injection G as <-;contradiction.
- assert(Body:reached root start rlp_walk (dec_clock s)) by(eapply reached_child;[exact Here|eapply while_body_run;eassumption]).
exact(packed_walk_iteration root start (dec_clock s) t sp q rest Body (proj1 Map) Arena Stack Protect Run).
Qed.
Theorem every_walk_layout {F} (start s:state 64 F):mapped start ->fill_entry_arenas start ->
preserved_finish_links Qz1e.entry_call start ->reached Qz1e.entry_call start (While stack_guard rlp_walk) s ->healthy_walk s.
Proof.
intros M Init Protect Site;remember (While stack_guard rlp_walk) as walk eqn:Target in Site.
induction Site as [|p s prog u Prev IH Edge];[discriminate|].
destruct(classical_dec(p=While stack_guard rlp_walk)) as [Same|Other];subst prog.
2:{ exact(installed_first_entry start s u p M Init Other Prev Edge). }
subst p;destruct(walk_backedge s u Edge) as (On & Clock & Run).
destruct(IH eq_refl) as (A & sp & frames & Stack).
pose proof(path_mapped _ _ _ _ M Prev) as Map.
destruct(packed_guard_move _ _ _ _ _ _ Prev Map A Stack On Clock Protect Run) as (next & after & New & _).
split;[exact(walk_keeps_arenas (dec_clock s) u None Map A Run Logic.I)|exists next,after;exact New].
Qed.
Theorem installed_packed_walk {F} (start:state 64 F):mapped start ->fill_entry_arenas start ->
preserved_finish_links Qz1e.entry_call start ->scratch_walk_sites Qz1e.entry_call start.
Proof.
intros M Init Protect;split.
- intros s Visit _;exact(proj2(every_walk_layout start s M Init Protect Visit)).
- intros s t sp frames Visit Map Stack On Clock Run _.
exact(packed_guard_move _ _ _ _ _ _ Visit Map (proj1(every_walk_layout start s M Init Protect Visit)) Stack On Clock Protect Run).
Qed.
End Qz19e0.

Module Qz19e1.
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
Import Qz731 Qz1 Qz732 Qz733 Qz29b Qz71e.
Import Qz739 Qz73b Qz195 Qz3c2 Qz3cf.
Import Qz3e1 Qz73c Qz73d.
Import Qz73e Qz759.
Import Qz161.
Import Qz2d6 Qz75a Qz76d Qz397.
Import Qz3a5 Qz19d9 Qz19da.
Import Qz859.
Import Qz19db Qz19e0 Qz410 Qz23.
Import Qz40d Qz43c Qz43f Qz2ac Qz40c Qz40.
Definition measured_finish_sites {F} root (start:state 64 F):=
forall u sp fr rest,reached root start walk_choice u ->packed_walk u sp(fr::rest) ->
forall t,evaluate(fill_finish_call,u)=(None,t) ->exists node,has_word u(strlit "nd")node /\
(finish_leaf_data u fr node \/finish_extension_data u fr node \/finish_branch_data u fr node).
Theorem measured_finish_preserves {F} root (start:state 64 F):
mapped start ->measured_finish_sites root start ->preserved_finish_links root start.
Proof.
intros M Sites u sp fr rest At P t Call.
destruct(Sites _ _ _ _ At P _ Call) as (node & Nd & [Leaf|[Ext|Branch]]);
[apply(leaf_finish_links u t sp fr rest node)|apply(extension_finish_links u t sp fr rest node)|apply(branch_finish_links u t sp fr rest node)];
try assumption;exact(path_mapped _ _ _ _ M At).
Qed.
End Qz19e1.

Module Qz19e2.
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
Import Qz394 Qz38b Qz55.
Import Qz396 Qz397.
Import Qz398 Qz3a7 Qz1c5.
Import Qz6d9 Qze1 Qz6dd Qz6db Qze0.
Import Qz6de Qz395 Qz39c Qz39a.

Import Parameters.
Import Qz82 Qz2e9 Qzfc Qz37f Qz2ac.
Import Qz6da.
Import Qz4a Qze3.

Import Qz2f2.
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
Import Qz8c Qze3.
Import Qz5 Qz3 Qz1 Qz1c6 Qz18 Qz9d Qz38e Qz392 Qz959 Qz389 Qz388 Qz67 Qz2b6 Qz4a Qze7 Qz64.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qzaf5 Qzaf4 Qzafd Qzaf9 Qzafc Qz44f Qzd4 Qz41 Qz7 Qz1c Qz4f.
Import Qzafe Qz82b Qz5f3 Qz42.

Import Qzb4b Qz159 Qzb0e Qz40 Qz3a9 Qz40f.
Import Qz19d8 Qzb4e Qzb4d Qzb39 Qzb2d Qzb38 Qzb4c Qzb47 Qzb3c Qz9b9 Qzb24 Qz41a Qz7e Qz3a8 Qz19e1 Qz443 Qz3a5 Qz63 Qz65 Qz35c Qz40b Qz1c5 Qz973 Qzc14 Qz18.
Import Qz2b5 ProtectedGlobal Qz55 Qzb Qz3e9 Qz19dc Qz2b0.
Import Qz31f Qz32a Qz318 Qz40c Qz1e Qz31e Qz410 Qz7b Qz81.
(* Reached-choice producer for indexed tries. A walk loop head w satisfies loop_inv (the indexed walk invariant that
   IndexedEncodingRow preserves). Every reached walk_choice state u is reached from such a head through the iteration's
   declarations and scan (choice_chain); along that prefix the scan lemmas keep the invariant and resume_indexed_frame gives
   finish_data for the top frame (chain_finish_data), whether or not the iteration then returns. *)
Definition loop_inv {F}(s:state 64 F) h live kinds:=mapped s /\guest_arenas s /\
keccak_scratch_layout s sponge_state_address sponge_pad_address sponge_frontier /\
exists sp frames hp,packed_walk s sp frames /\split_path_pool s h hp live kinds /\indexed_node_data s h live kinds /\
indexed_walk_frames s frames hp live kinds.
Definition walk_loop:prog 64:=While stack_guard rlp_walk.
Definition nd_read:exp 64:=panLang.Load One(Op asm.Add[Var Local(strlit "top");panLang.Const(n2w 8)]).
Definition k_read:exp 64:=panLang.Load One(Op asm.Add[Var Local(strlit "nd");panLang.Const(n2w 0)]).
Lemma walk_eq:rlp_walk=Dec(strlit "nd")One nd_read k_dec. Proof. reflexivity. Qed.
Lemma k_eq2:k_dec=Dec(strlit "k")One k_read child_dec. Proof. reflexivity. Qed.
Lemma scan_part_eq:scan_part=scan_choices. Proof. reflexivity. Qed.
Definition mR:=isDec "nd" mK.
Definition mL(p:prog 64):bool:=match p with While _ b=>mR b|_=>false end.
Local Example back_checks2:back_props mW mS /\back_props mS mF /\back_props mF mCh /\back_props mCh mK /\back_props mK mR /\back_props mR mL.
Proof. vm_compute;repeat split;reflexivity. Qed.
Local Example site_checks2:guest_sites mS Qz1e.entry_call=[scan_seq] /\guest_sites mF Qz1e.entry_call=[found_dec] /\
guest_sites mCh Qz1e.entry_call=[child_dec] /\guest_sites mK Qz1e.entry_call=[k_dec] /\
guest_sites mR Qz1e.entry_call=[rlp_walk] /\guest_sites mL Qz1e.entry_call=[walk_loop].
Proof. vm_compute;repeat split;reflexivity. Qed.
Definition pre_scan{F}(s:state 64 F) vnd vk:=
set_var(strlit "found")(ValWord(n2w 0))(set_var(strlit "child")(ValWord(n2w 0))(set_var(strlit "k")vk(set_var(strlit "nd")vnd s))).


Theorem chain_finish_data {F}(w u:state 64 F) h live kinds vnd vk:loop_inv w h live kinds ->
eval(dec_clock w)nd_read=Some vnd ->eval(set_var(strlit "nd")vnd(dec_clock w))k_read=Some vk ->
evaluate(scan_choices,pre_scan(dec_clock w)vnd vk)=(None,u) ->
forall sp fr rest,packed_walk u sp(fr::rest) ->exists node,has_word u(strlit "nd")node /\finish_data u fr node.
Proof.
intros(M & Ar & Lay & sp0 & frames0 & hp & Pk & Pool & Typed & Frames)En Ek Scan sp fr rest Pu.
destruct frames0 as[|fr0 rest0].
{ exfalso;pose proof Pk as(_ & _ & Top & _);cbn[parent_of]in Top.
pose proof Pu as(_ & _ & Tu & Lu);cbn[parent_of]in Tu;destruct Lu as(_ & Nz & _).
assert(Keep:FLOOKUP(locals u)top_key=FLOOKUP(locals(pre_scan(dec_clock w)vnd vk))top_key)
by exact(keeps_local_sound top_key(scan_choices,_)ltac:(vm_compute;reflexivity)None u Scan(or_introl eq_refl)).
unfold has_word in Top,Tu;rewrite Tu in Keep;unfold pre_scan,top_key in Keep;cbn[set_var set_locals locals]in Keep.
rewrite !FLOOKUP_UPDATE in Keep;cbn in Keep;change(FLOOKUP(locals w)(strlit "top")=Some(ValWord(n2w 0)))in Top;rewrite Top in Keep.
injection Keep as Eq;exact(Nz Eq). }
destruct Frames as((LowFr & Room & n & i & Inn & Bi & Ncell & Cur & Data) & Wait).
pose proof Pool as(_ & _ & _ & Hp & _ & _ & _ & _ & _ & _ & _ & _ & Graph & _).
pose proof Pk as(G & Low & Top & Links);cbn[parent_of]in Top.
assert(Top0:has_word(dec_clock w)top_key fr0)by exact Top.
pose proof(actual_frame_value _ _ fr0 8 n vnd Top0 Ncell En)as ->.
pose proof(proj1(Graph n Inn))as Tg;destruct(memory w n)as[tag]eqn:N;change(tag=trie_block_tag(kinds n))in Tg;subst tag.
assert(Ndw:has_word(set_var(strlit "nd")(ValWord n)(dec_clock w))(strlit "nd")n)
by(unfold has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Kv:vk=ValWord(trie_block_tag(kinds n)))by(apply(actual_frame_value _ _ n 0 _ _ Ndw);[rewrite(proj1 WORD_ADD_0);exact N|exact Ek]).
subst vk;set(en:=pre_scan(dec_clock w)(ValWord n)(ValWord(trie_block_tag(kinds n))))in Scan.
assert(K:has_word en top_key fr0 /\has_word en(strlit "nd")n /\has_word en(strlit "k")(trie_block_tag(kinds n)) /\has_word en(strlit "found")(n2w 0)).
{ unfold en,pre_scan,top_key,has_word;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto. }
destruct K as(T & Nd & Kind & Zero).
assert(Me:mapped en)by exact M.
assert(Pack:packed_walk en sp0(fr0::rest0))by(exact(conj G(conj Low(conj T Links)))).
destruct Ar as(hp' & fp & sp' & (H' & Fp & Sp') & Ord).
rewrite Hp in H';injection H' as <-;rewrite G in Sp';injection Sp' as <-.
pose proof Ord as(_ & Cap & _ & _ & _ & Al & _).
destruct(scan_indexed_frame en u h hp sp0 live kinds fr0 rest0 n i Me Pack Pool Typed Al Cap Inn Nd Kind Zero Ncell Cur Bi Data Scan)as(Du & _).
destruct(scan_indexed_pool en u h hp sp0 live kinds fr0 rest0 Me Pack Pool Typed Al Cap Scan)as(Su & Pu' & Tu & _).
destruct(scan_waiting_ancestors en u hp fp sp0 fr0 rest0 live kinds Me(conj Hp(conj Fp G))Ord Pack Lay Wait Scan)as(Au & Lu & _ & _).
pose proof Pu as(_ & _ & Tf & _);pose proof Su as(_ & _ & Tf0 & _);cbn[parent_of]in Tf,Tf0.
assert(fr=fr0)as ->by(unfold has_word in Tf,Tf0;rewrite Tf in Tf0;injection Tf0 as ->;reflexivity).
assert(Mu:mapped u)by exact(mapped_preserved _ _ _ _ Scan Me).
exists n;split.
- unfold has_word;rewrite(keeps_local_sound(strlit "nd")(scan_choices,en)ltac:(vm_compute;reflexivity)None u Scan(or_introl eq_refl));exact Nd.
- exact(resume_indexed_frame u h hp fp sp0 fr0 n live kinds Mu Au Ord Pu' Tu Inn Lu Du).
Qed.
(* measured_finish_sites from the loop-head invariant. *)


Local Example walk_sponge:call_global_check(strlit "keccak_st")(preserves_key(strlit "keccak_st")8)rlp_walk=true /\
call_global_check(strlit "keccak_pad")(preserves_key(strlit "keccak_pad")8)rlp_walk=true.
Proof. vm_compute;split;reflexivity. Qed.
(* One loop iteration keeps loop_inv (IndexedEncodingRow, arenas, mapping and sponge globals). *)
Theorem loop_inv_step {F}(w u:state 64 F) h live kinds:loop_inv w h live kinds ->
child_run walk_loop w walk_loop u ->loop_inv u h live kinds.
Proof.
intros(M & Ar & Lay & sp & frames & hp & Pk & Pool & Typed & Frames)Edge.
destruct(walk_backedge w u Edge)as(_ & _ & Run).
assert(Md:mapped(dec_clock w))by exact M.
destruct frames as[|fr rest].
{ exfalso;destruct(walk_backedge w u Edge)as((g & Eg & Ng) & _ & _);pose proof Pk as(_ & _ & Top & _);cbn[parent_of]in Top.
unfold stack_guard,run_guard in Eg;cbn[eval]in Eg;unfold has_word,top_key in Top;rewrite Top in Eg.
vm_compute in Eg;injection Eg as <-;apply Ng;reflexivity. }
destruct(indexed_encoding_row(dec_clock w)u h hp h sp fr rest live kinds Md Ar Pk Pool Typed Frames(N.le_refl _)Lay Run)
as(frames' & ptr & next & Pk' & Pool' & Typed' & Frames' & _).
destruct walk_sponge as(Cs & Cp).
split;[exact(mapped_preserved _ _ _ _ Run Md)|split;[exact(walk_keeps_arenas(dec_clock w)u None Md Ar Run Logic.I)|]].
split;[unfold keccak_scratch_layout in *;
rewrite(full_globals_sound _ _(preserves_key_sound(strlit "keccak_st")8)rlp_walk Cs(dec_clock w)u _(proj1 Md)Run),
(full_globals_sound _ _(preserves_key_sound(strlit "keccak_pad")8)rlp_walk Cp(dec_clock w)u _(proj1 Md)Run);exact Lay|].
exists ptr,frames',next;exact(conj Pk'(conj Pool'(conj Typed' Frames'))).
Qed.
(* Induction over reached loop heads: back edges keep loop_inv; first entries (from the fill prefix) supply it. *)
End Qz19e2.

Module Qz19e3.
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
Import Qz3e8.
Local Lemma normal_sequence {F} a b (s u t:state 64 F):evaluate(a,s)=(None,u) ->evaluate(b,u)=(None,t) ->evaluate(Seq a b,s)=(None,t).
Proof. intros H B;rewrite evaluate_eqn;cbn [evaluate_body];rewrite fix_clock_evaluate,H;exact B. Qed.
Import Qz81 Qzb0b Qz6e3 Qz3eb Qz314 Qz5f3 Qz1c6 Qz389.
Import Qz3e9 Qz2b8 Qz3ab Qz18 Qze3 Qzb0c Qz63 Qz7ab Qz1e.
Import Qz443 Qz446 Qzb1f.
Import Qzb31 Qzb2d Qz159 Qz973 Qz44f.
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
Import Qz8c Qze3.
Import Qz5 Qz3 Qz1 Qz1c6 Qz18 Qz9d Qz38e Qz392 Qz959 Qz389 Qz388 Qz67 Qz2b6 Qz4a Qze7 Qz64.
Import Qzaf5 Qzaf4 Qzafd Qzaf9 Qzafc Qzd4 Qz1c5 Qz41 Qz7 Qz1c Qz4f.
Import Qzafe Qz82b Qz5f3 Qz42.
Import Qzb20 Qzb26 Qzb27 Qzb24 Qz9b9 Qz159 Qz41a Qz63 Qz3a5 Qz410 Qz3e8 Qz443 Qz81 Qz1c7 Qz7ca Qz935 Qz40c Qzb1f Qz44f.
Import Parameters.
Import Qzb32 Qzb39 Qzb2d Qz973.
Import Qz19e2 Qz19d8 Qz31f Qz32a Qz3eb Qz3e8 Qzb31 Qzb28 Qzb0b Qz3e9 Qzb4f Qzb27 Qzb26 Qzb24 Qz625 Qz81 Qz1e Qz31e Qz1011 Qzb51 Qzb30 Qz1c7 Qz19e1.
(* First entry of the walk loop from a reached typed fill entry: loop_inv at the first loop head, from reach rather than a
   returning fill. The parent edge into the loop is classified (only fill_loop_tail enters it normally), the fill prefix is
   recovered by pinned back-steps (mark, alloc, three stores, begin, Dec top), and lead's root_setup lemmas and the indexed
   pool transfer give the invariant. *)
Definition FB:=function_body guestFn__node_rlp_fill.
Definition fr_dec:=match FB with DecCall _ _ _ _ p=>p|_=>panLang.Skip end.
Definition st0:=match root_body with Seq a _=>a|_=>panLang.Skip end.
Definition rb1:=match root_body with Seq _ b=>b|_=>panLang.Skip end.
Definition st8:=match rb1 with Seq a _=>a|_=>panLang.Skip end.
Definition rb2:=match rb1 with Seq _ b=>b|_=>panLang.Skip end.
Definition st16:=match rb2 with Seq a _=>a|_=>panLang.Skip end.
Definition rb3:=match rb2 with Seq _ b=>b|_=>panLang.Skip end.
Definition beg:=match rb3 with Seq a _=>a|_=>panLang.Skip end.
Definition top_dec:=match rb3 with Seq _ b=>b|_=>panLang.Skip end.
Definition tail2:=match fill_loop_tail with Seq _ b=>b|_=>panLang.Skip end.
Lemma fb_eq:FB=DecCall(strlit "mark")One(strlit "scratch_mark")[]fr_dec. Proof. reflexivity. Qed.
Lemma frdec_eq:fr_dec=DecCall(strlit "fr")One(strlit "scratch_alloc")[panLang.Const(n2w 48)]root_body. Proof. reflexivity. Qed.
Lemma rb_eq:root_body=Seq st0 rb1. Proof. reflexivity. Qed.
Lemma rb1_eq:rb1=Seq st8 rb2. Proof. reflexivity. Qed.
Lemma rb2_eq:rb2=Seq st16 rb3. Proof. reflexivity. Qed.
Lemma rb3_eq:rb3=Seq beg top_dec. Proof. reflexivity. Qed.
Lemma top_eq:top_dec=Dec(strlit "top")One(Var Local(strlit "fr"))fill_loop_tail. Proof. reflexivity. Qed.


Lemma setup_eq:root_setup=Seq st0(Seq st8(Seq st16 beg)). Proof. reflexivity. Qed.
Lemma loop_eq:fill_encoding_loop=walk_loop. Proof. reflexivity. Qed.
Definition gLT(p:prog 64):bool:=match p with Seq a _=>mL a|_=>false end.
Definition gTop:=isDec "top" gLT.
Definition gSR(m:prog 64->bool)(p:prog 64):bool:=match p with Seq _ b=>m b|_=>false end.
Definition gR3:=gSR gTop.
Definition gR2:=gSR gR3.
Definition gR1:=gSR gR2.
Definition gR0:=gSR gR1.
Definition gDC(n:string)(m:prog 64->bool)(p:prog 64):bool:=match p with DecCall k _ _ _ b=>bool_decide(k=strlit n) && m b|_=>false end.
Definition gFr:=gDC "fr" gR0.
Definition gMk:=gDC "mark" gFr.
Definition sBad(p:prog 64):bool:=match p with
|Dec _ _ _ b|DecCall _ _ _ _ b|While _ b=>mL b|Seq _ b=>mL b|If _ a b=>mL a || mL b
|panLang.Call(Some(_,Some(_,(_,b))))_ _=>mL b|_=>false end.
Local Example first_checks:back_props gLT gTop /\back_props gTop gR3 /\back_props gR3 gR2 /\back_props gR2 gR1 /\back_props gR1 gR0 /\
back_props gR0 gFr /\back_props gFr gMk /\forallb(declaration_origin mL(fun _=>false))(functions guestAst)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Local Example first_sites:guest_sites gLT Qz1e.entry_call=[fill_loop_tail] /\guest_sites gTop Qz1e.entry_call=[top_dec] /\
guest_sites gR3 Qz1e.entry_call=[rb3] /\guest_sites gR2 Qz1e.entry_call=[rb2] /\guest_sites gR1 Qz1e.entry_call=[rb1] /\
guest_sites gR0 Qz1e.entry_call=[root_body] /\guest_sites gFr Qz1e.entry_call=[fr_dec] /\guest_sites gMk Qz1e.entry_call=[FB] /\
guest_sites sBad Qz1e.entry_call=[].
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma no_loop_body {F}(s:state 64 F) f args ls rt:code s=guest_table ->Qz81.entry_call s f args walk_loop ls rt ->False.
Proof.
intros C En;destruct first_checks as(_ & _ & _ & _ & _ & _ & _ & DcL).
pose proof(marked_call_origin mL(fun _=>false)DcL s f args walk_loop ls rt C En eq_refl)as Bad;discriminate Bad.
Qed.
(* Only fill_loop_tail enters the loop through a normal edge. *)
Lemma first_edge {F}(start s u:state 64 F) p:code start=guest_table ->p<>walk_loop ->
reached Qz1e.entry_call start p s ->child_run p s walk_loop u ->p=fill_loop_tail /\u=s.
Proof.
intros C Other Rp Edge;destruct first_checks as(_ & _ & _ & _ & _ & _ & _ & DcL);destruct first_sites as(S1 & _ & _ & _ & _ & _ & _ & _ & SB).
inversion Edge;subst.
all:try solve[exfalso;pose proof(reached_selected sBad _ _ _ _ C Rp ltac:(vm_compute;reflexivity))as I;rewrite SB in I;exact I].
all:try solve[exfalso;match goal with En:Qz81.entry_call _ _ _ _ _ _ |- _=>
pose proof(marked_call_origin mL(fun _=>false)DcL _ _ _ _ _ _(path_code _ _ C _ _ Rp)En ltac:(vm_compute;reflexivity))as Bad;discriminate Bad end].
all:try solve[exfalso;apply Other;assumption].
all:try solve[split;[exact(pin _ _ _ _ _ C S1 Rp ltac:(vm_compute;reflexivity))|reflexivity]].
all:try solve[exfalso;match goal with H:(if ?c then _ else _)=walk_loop |- _=>destruct c;subst end;
pose proof(reached_selected sBad _ _ _ _ C Rp ltac:(cbn[sBad];apply Bool.orb_true_iff;first[left;vm_compute;reflexivity|right;vm_compute;reflexivity]))as I;
rewrite SB in I;exact I].
all:try solve[exfalso;apply Other;reflexivity].
all:exfalso;match goal with Rx:reached _ _ _ ?x,En:Qz81.entry_call ?x _ _ _ _ _ |- _=>exact(no_loop_body _ _ _ _ _(Qze1.path_code _ _ C _ _ Rx)En) end.
Qed.




(* The reached-choice producer: typed fill entries give measured finish data at every reached walk choice. *)
End Qz19e3.

Module Qz19e4.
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
Import Qz3e8.
Local Lemma normal_sequence {F} a b (s u t:state 64 F):evaluate(a,s)=(None,u) ->evaluate(b,u)=(None,t) ->evaluate(Seq a b,s)=(None,t).
Proof. intros H B;rewrite evaluate_eqn;cbn [evaluate_body];rewrite fix_clock_evaluate,H;exact B. Qed.
Import Qz81 Qzb0b Qz6e3 Qz3eb Qz314 Qz5f3 Qz1c6 Qz389.
Import Qz3e9 Qz2b8 Qz3ab Qz18 Qze3 Qzb0c Qz63 Qz7ab Qz1e.
Import Qz443 Qz446 Qzb1f.
Import Qzb31 Qzb2d Qz159 Qz973 Qz44f.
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
Import Qz8c Qze3.
Import Qz5 Qz3 Qz1 Qz1c6 Qz18 Qz9d Qz38e Qz392 Qz959 Qz389 Qz388 Qz67 Qz2b6 Qz4a Qze7 Qz64.
Import Qzaf5 Qzaf4 Qzafd Qzaf9 Qzafc Qzd4 Qz1c5 Qz41 Qz7 Qz1c Qz4f.
Import Qzafe Qz82b Qz5f3 Qz42.
Import Qzb20 Qzb26 Qzb27 Qzb24 Qz9b9 Qz159 Qz41a Qz63 Qz3a5 Qz410 Qz3e8 Qz443 Qz81 Qz1c7 Qz7ca Qz935 Qz40c Qzb1f Qz44f.
Import Parameters.
Import Qzb32 Qzb39 Qzb2d Qz973.
Import Qz31f Qz32a Qz3eb Qz3e8 Qzb31 Qzb28 Qzb0b Qz3e9 Qzb4f Qzb27 Qzb26 Qzb24 Qz625 Qz81 Qz1e Qz31e Qz1011 Qzb51 Qzb30 Qz1c7 Qz19e1.
Import Qz3a8 Qz19d8 Qz19e2 Qz19e3.
Local Example first_checks:back_props gLT gTop /\back_props gTop gR3 /\back_props gR3 gR2 /\back_props gR2 gR1 /\back_props gR1 gR0 /\
back_props gR0 gFr /\back_props gFr gMk /\forallb(declaration_origin mL(fun _=>false))(functions guestAst)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Local Example first_sites:guest_sites gLT Qz1e.entry_call=[fill_loop_tail] /\guest_sites gTop Qz1e.entry_call=[top_dec] /\
guest_sites gR3 Qz1e.entry_call=[rb3] /\guest_sites gR2 Qz1e.entry_call=[rb2] /\guest_sites gR1 Qz1e.entry_call=[rb1] /\
guest_sites gR0 Qz1e.entry_call=[root_body] /\guest_sites gFr Qz1e.entry_call=[fr_dec] /\guest_sites gMk Qz1e.entry_call=[FB] /\
guest_sites sBad Qz1e.entry_call=[].
Proof. vm_compute;repeat split;reflexivity. Qed.
Local Example back_checks2:back_props mW mS /\back_props mS mF /\back_props mF mCh /\back_props mCh mK /\back_props mK mR /\back_props mR mL.
Proof. vm_compute;repeat split;reflexivity. Qed.
Local Example site_checks2:guest_sites mS Qz1e.entry_call=[scan_seq] /\guest_sites mF Qz1e.entry_call=[found_dec] /\
guest_sites mCh Qz1e.entry_call=[child_dec] /\guest_sites mK Qz1e.entry_call=[k_dec] /\
guest_sites mR Qz1e.entry_call=[rlp_walk] /\guest_sites mL Qz1e.entry_call=[walk_loop].
Proof. vm_compute;repeat split;reflexivity. Qed.
Definition pre_scan{F}(s:state 64 F) vnd vk:=
set_var(strlit "found")(ValWord(n2w 0))(set_var(strlit "child")(ValWord(n2w 0))(set_var(strlit "k")vk(set_var(strlit "nd")vnd s))).
(* Per-entry classification: an indexed (typed) fill entry, or a witness fill with local choice evidence. Heads and choices are
   attributed to the fill entry whose activation reaches them. *)
Definition typed_fill_entry {F}(e:state 64 F):=exists h node,mapped e /\guest_arenas e /\has_word e(strlit "node")node /\
typed_encoding_root e h node /\keccak_scratch_layout e sponge_state_address sponge_pad_address sponge_frontier.
Definition witness_fill_entry {F}(e:state 64 F):=forall u sp fr rest,reached FB e walk_choice u ->packed_walk u sp(fr::rest) ->
forall t,evaluate(fill_finish_call,u)=(None,t) ->exists node,has_word u(strlit "nd")node /\finish_data u fr node.



(* choice_chain together with the forward path: any local reach of the loop head reaches the choice. *)
Theorem choice_path {F}(start u:state 64 F):code start=guest_table ->reached Qz1e.entry_call start walk_choice u ->
exists w vnd vk,reached Qz1e.entry_call start walk_loop w /\eval(dec_clock w)nd_read=Some vnd /\
eval(set_var(strlit "nd")vnd(dec_clock w))k_read=Some vk /\evaluate(scan_choices,pre_scan(dec_clock w)vnd vk)=(None,u) /\
(forall r(st:state 64 F),reached r st walk_loop w ->reached r st walk_choice u).
Proof.
intros C R;destruct back_checks2 as(B3 & B4 & B5 & B6 & B7 & B8);destruct site_checks2 as(S3 & S4 & S5 & S6 & S7 & S8).
destruct(back_step _ _ start _ _ B3 C R ltac:(vm_compute;reflexivity))as(p3 & x3 & R3 & E3 & M3).
pose proof(pin _ _ _ _ _ C S3 R3 M3)as ->;pose proof E3 as E3c;rewrite scan_eq in E3;inversion E3 as[| |? ? ? ? Scan| | | | | | |];subst.
destruct(back_step _ _ start _ _ B4 C R3 ltac:(vm_compute;reflexivity))as(p4 & x4 & R4 & E4 & M4).
pose proof(pin _ _ _ _ _ C S4 R4 M4)as ->;pose proof E4 as E4c;rewrite found_eq in E4;inversion E4 as[? ? ? ? ? v4 Ev4 _| | | | | | | | |];subst.
destruct(back_step _ _ start _ _ B5 C R4 ltac:(vm_compute;reflexivity))as(p5 & x5 & R5 & E5 & M5).
pose proof(pin _ _ _ _ _ C S5 R5 M5)as ->;pose proof E5 as E5c;rewrite child_eq in E5;inversion E5 as[? ? ? ? ? v5 Ev5 _| | | | | | | | |];subst.
destruct(back_step _ _ start _ _ B6 C R5 ltac:(vm_compute;reflexivity))as(p6 & x6 & R6 & E6 & M6).
pose proof(pin _ _ _ _ _ C S6 R6 M6)as ->;pose proof E6 as E6c;rewrite k_eq2 in E6;inversion E6 as[? ? ? ? ? vk Ek _| | | | | | | | |];subst.
destruct(back_step _ _ start _ _ B7 C R6 ltac:(vm_compute;reflexivity))as(p7 & x7 & R7 & E7 & M7).
pose proof(pin _ _ _ _ _ C S7 R7 M7)as ->;pose proof E7 as E7c;rewrite walk_eq in E7;inversion E7 as[? ? ? ? ? vnd Enw _| | | | | | | | |];subst.
destruct(back_step _ _ start _ _ B8 C R7 ltac:(vm_compute;reflexivity))as(p8 & x8 & R8 & E8 & M8).
pose proof(pin _ _ _ _ _ C S8 R8 M8)as ->;pose proof E8 as E8c;unfold walk_loop in E8;inversion E8;subst.
cbn[eval]in Ev4,Ev5;injection Ev4 as <-;injection Ev5 as <-.
exists x8,vnd,vk;split;[exact R8|split;[exact Enw|split;[exact Ek|split;[rewrite<-scan_part_eq;exact Scan|]]]].
intros r st Rw.
eapply reached_child;[|exact E3c].
eapply reached_child;[|exact E4c].
eapply reached_child;[|exact E5c].
eapply reached_child;[|exact E6c].
eapply reached_child;[|exact E7c].
eapply reached_child;[exact Rw|exact E8c].

Qed.
(* Every reached loop head is attributed to a reached fill entry that reaches it locally; typed entries carry loop_inv. *)




(* Indexed-or-witness composition: each reached fill entry is typed, or supplies local measured finish sites. *)


(* Layout split: the shared setup (mapped, arenas, keccak layout) holds at every reached fill (lead's reached_fill_setup);
   the classification then only needs the local root facts. *)
Definition fill_setup_all {F}(start:state 64 F):=forall e,reached Qz1e.entry_call start FB e ->
mapped e /\guest_arenas e /\keccak_scratch_layout e sponge_state_address sponge_pad_address sponge_frontier.
Definition typed_root_entry {F}(e:state 64 F):=exists h node,has_word e(strlit "node")node /\typed_encoding_root e h node.
End Qz19e4.

Module Qz19e5.
Import Base Classical.
Import words.
Import panSem.
Import Ast.
Import Parameters.
Import Qz1446 Qz9d4 Qz3ab Qz5f7 Qz5d5 Qz44f Qz41a Qz18 Qz1e Qz3 Qz5 Qz81 Qze1 Qze3 Qz2ac Qz54 Qz63.
Open Scope N_scope.
Theorem reached_fill_setup {F}(start e:state 64 F):
mapped start ->base_addr start=n2w sourceBase ->
unpaired_releases_from Qz1e.entry_call start 0 ->saved_pair_words Qz1e.entry_call start 0 ->
reached Qz1e.entry_call start(function_body guestFn__node_rlp_fill)e ->
mapped e /\guest_arenas e /\allocated_through(w2n sponge_frontier)(globals e) /\
keccak_scratch_layout e sponge_state_address sponge_pad_address sponge_frontier.
Proof.
intros M B Prior Saved At;destruct(reached_fill_rlp_frame start e (proj1 M) At)as(rlp & Visit & Eq).
destruct(encoding_runtime_layout start rlp (function_body guestFn_node_rlp) M B eq_refl Visit)as(Alloc & Layout).
split;[exact(path_mapped _ _ _ _ M At)|split].
- exact(consumer_arenas start e (function_body guestFn__node_rlp_fill) 0 M B Prior Saved eq_refl At (N.le_0_l _)).
- change(allocated_through(w2n sponge_frontier)(globals(state_frame e)) /\
keccak_scratch_layout(state_frame e)sponge_state_address sponge_pad_address sponge_frontier).
rewrite Eq;exact(conj Alloc Layout).
Qed.
End Qz19e5.

Module Qz19e6.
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
Import Qz3e8.
Local Lemma normal_sequence {F} a b (s u t:state 64 F):evaluate(a,s)=(None,u) ->evaluate(b,u)=(None,t) ->evaluate(Seq a b,s)=(None,t).
Proof. intros H B;rewrite evaluate_eqn;cbn [evaluate_body];rewrite fix_clock_evaluate,H;exact B. Qed.
Import Qz81 Qzb0b Qz6e3 Qz3eb Qz314 Qz5f3 Qz1c6 Qz389.
Import Qz3e9 Qz2b8 Qz3ab Qz18 Qze3 Qzb0c Qz63 Qz7ab Qz1e.
Import Qz443 Qz446 Qzb1f.
Import Qzb31 Qzb2d Qz159 Qz973 Qz44f.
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
Import Qz8c Qze3.
Import Qz5 Qz3 Qz1 Qz1c6 Qz18 Qz9d Qz38e Qz392 Qz959 Qz389 Qz388 Qz67 Qz2b6 Qz4a Qze7 Qz64.
Import Qzaf5 Qzaf4 Qzafd Qzaf9 Qzafc Qzd4 Qz1c5 Qz41 Qz7 Qz1c Qz4f.
Import Qzafe Qz82b Qz5f3 Qz42.
Import Qzb20 Qzb26 Qzb27 Qzb24 Qz9b9 Qz159 Qz41a Qz63 Qz3a5 Qz410 Qz3e8 Qz443 Qz81 Qz1c7 Qz7ca Qz935 Qz40c Qzb1f Qz44f.
Import Parameters.
Import Qzb32 Qzb39 Qzb2d Qz973.
Import Qz31f Qz32a Qz3eb Qz3e8 Qzb31 Qzb28 Qzb0b Qz3e9 Qzb4f Qzb27 Qzb26 Qzb24 Qz625 Qz81 Qz1e Qz31e Qz1011 Qzb51 Qzb30 Qz1c7 Qz19e1.
Import Qz3a8 Qz19d8 Qz19e2 Qz19e3 Qz19e4.
Local Example first_checks:back_props gLT gTop /\back_props gTop gR3 /\back_props gR3 gR2 /\back_props gR2 gR1 /\back_props gR1 gR0 /\
back_props gR0 gFr /\back_props gFr gMk /\forallb(declaration_origin mL(fun _=>false))(functions guestAst)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Local Example first_sites:guest_sites gLT Qz1e.entry_call=[fill_loop_tail] /\guest_sites gTop Qz1e.entry_call=[top_dec] /\
guest_sites gR3 Qz1e.entry_call=[rb3] /\guest_sites gR2 Qz1e.entry_call=[rb2] /\guest_sites gR1 Qz1e.entry_call=[rb1] /\
guest_sites gR0 Qz1e.entry_call=[root_body] /\guest_sites gFr Qz1e.entry_call=[fr_dec] /\guest_sites gMk Qz1e.entry_call=[FB] /\
guest_sites sBad Qz1e.entry_call=[].
Proof. vm_compute;repeat split;reflexivity. Qed.
Local Example back_checks2:back_props mW mS /\back_props mS mF /\back_props mF mCh /\back_props mCh mK /\back_props mK mR /\back_props mR mL.
Proof. vm_compute;repeat split;reflexivity. Qed.
Local Example site_checks2:guest_sites mS Qz1e.entry_call=[scan_seq] /\guest_sites mF Qz1e.entry_call=[found_dec] /\
guest_sites mCh Qz1e.entry_call=[child_dec] /\guest_sites mK Qz1e.entry_call=[k_dec] /\
guest_sites mR Qz1e.entry_call=[rlp_walk] /\guest_sites mL Qz1e.entry_call=[walk_loop].
Proof. vm_compute;repeat split;reflexivity. Qed.
Definition pre_scan{F}(s:state 64 F) vnd vk:=
set_var(strlit "found")(ValWord(n2w 0))(set_var(strlit "child")(ValWord(n2w 0))(set_var(strlit "k")vk(set_var(strlit "nd")vnd s))).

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
Import Qz8c Qze3.
Import Qz5 Qz3 Qz1 Qz1c6 Qz18 Qz9d Qz38e Qz392 Qz959 Qz389 Qz388 Qz67 Qz2b6 Qz4a Qze7 Qz64.
Import Qzaf5 Qzaf4 Qzafd Qzaf9 Qzafc Qz44f Qzd4 Qz1c5 Qz41 Qz7 Qz1c Qz4f.
Import Qzafe Qz82b Qz5f3 Qz42.
Import Qzb4d Qzb39 Qzb2d Qzb38 Qzb24 Qzb4b Qz7b Qz3a5 Qz9b9 Qz973 Qz41a Qz63 Qz159 Qzb0e Qz443 Qz40 Qz3a9 Qz40b Qz35c Qz65 Qz410 Qz40f.
Import Parameters.
Import Qzb3c Qzb41 Qzb43 Qzb46 Qzb39 Qzb4c Qzb47 Qzb4b Qzb38 Qzb2d Qz9b9 Qzb24 Qz3a5 Qz35c Qz63 Qz336 Qz3a8 Qz973 Qz41a Qzb0e Qzb49 Qz3a3 Qz3a9 Qze0 Qz65.
Import alignment.
Import Qzb47 Qzb4b Qz5e6 Qz5e5.
Import Qz40f.
Import Qzb26 Qz3a6.
Import Qzb3f Qzb40 Qzb3b Qzb39 Qz63 Qzb3e Qz4e.
Import Qzb13 Qzb0f Qz3ab Qz332.
Import Qzb42 Qzb38 Qzb0e Qz65.
Import Qzb34 Qzb35 Qzb36 Qzb2a Qz935 Qz5e9 Qz3e9 Qz2b5 ProtectedGlobal.
Import Qzb33 Qz5df.
Import Qzb25 Qzaff Qzb21 Qz974 Qz916 Qz92b Qz9ab Qz9ac Qz9b1 Qz913 Qz911 Qz535.
Import Qz19 Qz336 Qzb4a Qzb45 Qz3a9 Qz3a5 Qz35c.
Import Qzb48 Qz2 Qz365.
Import Qz679.
Import Qzb49 Qz40 Qz2cb.
Import Qzb44 Qz7b Qz3a8 Qze0 Qz440 Qz425 Qz930 Qz378 Qz40b Qz3a2.
Import Qzb2b Qzb2d Qzb29 Qzb37 Qzb24 Qz443 Qz9b9 Qz973 Qz159 Qz41a Qz40c.
Import Qz8ad.
Import finite_map alist.
Import Qze1 Qz1e Qz5 Qz3 Qz1 Qz81 Qz4f9 Qz32b Qz919 Qz918 Qz916 Qz4f.
Import Qz1c Qz380 Qz150 Qz337 Qz91d Qz91f Qz5f2.
Import Qz920 Qz35b Qz2d2 Qz89 Qz5f3 Qz7e.
Import Qz926 Qz31b Qz31e.
Import Qz922 Qz88a Qz924 Qz93.
Import Qz928 Qz92a Qz929 Qz41a Qz378 Qz416 Qz414 Qz425 Qz4a Qz934.
Import Qz925 Qz923 Qz938 Qz93b Qz930 Qz93e Qz5f4 Qz63 Qz65 Qz40 Qz42 Qz92c Qz76 Qz44c.
Import Qz940 Qz5f1 Qz35c Qz939 Qz5dd Qz360 Qz5ec Qz5ed Qz3a2 Qz50 Qz368 Qzc3.
Import Qz942 Qz941 Qz943 Qz91c Qz91e Qz91b Qz3b8 Qz913 Qzb3.
Import Qz944 Qz51.
Import Qz31f Qz318 Qz32a Qzc Qz327 Qz93f.
Import Qz945 Qz946 Qz947 Qz94b Qz94d Qz94e Qz94a Qz94f Qze3 Qz937 Qz921.
Import Qz950 Qz933 Qz67 Qz932 Qz935 Qz3ab Qz927.
Import Qz951.
Import Qz956 Qz955 Qz282 Qz388.
Import Qz968 Qz969 Qz954 Qz967 Qz966.
Import Qz8f3 Qz96d Qz96b Qz44f Qz676 Qz184 Qz8c Qz18 Qzef Qz7 Qz450 Qz389 Qzd4 Qz6a5 Qz23 Qz2ac Qz6a4.
Import SourceSemantics.
Import Qz414 Qz8fb Qz934 Qz907 Qz16a Qz389 Qz904 Qz1c4 Qz334 Qz76 Qz1c6 Qz4d Qz86.

Import Qz426 Qz421 Qz440 Qzb0e.
Import Qz4f6 Qz3a5 Qz410.
Import Qzb13 Qzb12 Qz5e4 Qz8f.
Import Qzb29 Qzb2a Qz5e6 Qz5e5 Qz9b9 Qz9ac.
Import Qzb33 Qzb21 Qzaff Qzb25 Qz973 Qz378 Qz443 Qz5df Qz41a Qz40c Qz159.
Import panSem.
Import asm.
Import Qzbf1 Qzb44 Qz313 Qz679 Qz2ef.
Import Qzb24 Qz443 Qz5e5 Qz40d Qz9b9 Qz159 Qz63 Qz41a Qz440 Qz411 Qz43e Qz935.
Import Qzb4e Qzb4d Qzb4c Qzb47 Qzb40 Qzb41 Qzb42 Qzb43 Qzb37 Qzb35 Qzb26 Qzb4b Qzb49 Qzb48 Qzb4a Qzb45 Qzb38 Qzb13 Qzb29 Qzb12 Qzb2b Qzb36 Qz1025 Qzb2d Qz1026 Qzc1c Qzc1b.
Import Qzaff Qz973 Qz378 Qz425.
Import Qz3 Qz8c Qz14a Qz14e Qz150 Qz151 Qz152 Qz50 Qz51.
Import Qz154 Qz4f Qz67 Qz5 Qz68 Qz153.
Import Qzd0 Qz288 Qzdf Qz4d Qz1 Qze0 Qz173 Qzf7 Qze7 Qz81 Qz289.
Import Qz40 Qz64 Qz1c Qz1c6.
Import Qz36b Qz36c Qz16 Qz36a Qz4a Qz18 Qz320 Qz55 Qz56 Qz5c Qz89 Qz76 Qz1c7.
Import Qz1c5 Qz41 Qzd4 Qzf0.
Import Parameters SourceSemantics.

Import Qz365 Qz1ac Qz1ab Qz26 Qz4f Qz67 Qze6 Qz36e Qz2b5 ProtectedGlobal Qz76.
Import Qz371.
Import Qz372 Qz36f Qz68 Qz51 Qz50 Qz373.
Import Qz9e Qz9f Qz69 Qz6a Qz73 Qz63 Qz70 Qz5e Qz8f Qz8e.
Import Qz374 Qz375 Qz90 Qzef.
Import Qz376.
Import Qz377 Qz379 Qz37b.
Import Qz37c Qz37d.
Import Qz37e Qz19a Qz37f Qzfc Qz382.
Import Qz383 Qz1c2.
Import Qz385.
Import Qz388 Qz386 Qz9d Qz362.
Import Qz38b Qz38a.
Import Qz144 Qz10c.
Import Qzfd Qz16a.
Import Qz38d Qz3ed.
Import Qz42 Qz3f2 Qz3ef Qz3f0 Qz3f1.
Import Qz3f5.
Import Qz3f6 Qz3f4 Qz3aa.
Import Qz3f7.
Import Qz3f8 Qz397.
Import Qz3f9.
Import Qz3fa Qz3fc Qz3fb.
Import Qz3fd.
Import Qz394 Qz398 Qz3f3.
Import Qz39b.
Import Qz39f Qz3ff Qz400.
Import Qz401 Qz39c Qz39e Qz3a1.
Import Qz402.
Import Qz403 Qz404 Qz405.
Import Qz408 Qz40d.
Import Qz65 Qz40b Qz93 Qz40e Qz410 Qz3a8 Qz3a5 Qz7e Qz35c Qz3a9.
Import Qz3fe Qz395 Qz3e8 Qz406.
Import Qz411 Qz43e Qz442 Qz43f Qz43c.
Import Qz42b Qz433 Qz43b Qz39a.
Import Qz425 Qz5e0 Qz5e3 Qz41c Qz421 Qz422 Qz426.
Import Qz5e4 Qz5e6 Qz5e5 Qz3ab Qz335 Qz334.
Import Qz4e Qz75 Qz3e9 Qz3a6 Qz40f Qz336 Qz87 Qz7b Qz2ef.
Import Qz969 Qz970.
Import Qz440.
Import Qz3a2 Qz4d Qz389 Qz1c6.
Import Qzb25 Qz5df.
Import Qzb21 Qzaff Qz973 Qz378 Qz443 Qz5ea Qzb12 Qz5e8 Qz414 Qz41a Qz40c Qz159 Qz9ac.
Import Base.
Import Qzaff Qz973 Qz378 Qz313 Qz1c5 Qz32a Qzbd0.
Import Qzb25 Qz159 Qz5e9 Qz974 Qzb33 Qzb2a Qzbd1 Qz1027.
Import Qz4f Qz67 Qz5 Qz1.
Import Qz87 Qz4d Qz4e Qz2ef Qz334 Qz76 Qz18.
Import Qz3.
Import Qz335 Qz40 Qz88 Qz11c Qz7b.
Import Qz336 Qz337 Qz81 Qz369 Qz7e Qz2d7 Qz2b0 Qz7c Qz2b1 Qz207 Qzc Qz7f.
Import Qz365 Qz8f Qz175.
Import Qzd0 Qzdf Qz393.
Import Qz42.
Import panProps.
Import Qz64 Qz35d Qz364 Qz51 Qz2.

Import Qz397.
Import Qz3a7.
Import Qz6d9 Qze1 Qz6dd Qz6db Qze0.
Import Qz6de.

Import Qz2e9 Qzfc Qz37f Qz2ac.
Import Qz6da.


Import Qz2f2.
Import Qzb4e Qzb4d Qzb38 Qzb4c Qzb47 Qzb3c Qz7e Qz65 Qz40b Qzc14.
Import Qzb Qz19dc Qz2b0.
Import Qz318.
Import Qz394 Qz8c Qz50 Qzde Qz9d.
Import Qz395 Qz396.
Import Qz82 Qz1c Qz7 Qz7b Qz26 Qz1c5 Qz38b Qz55 Qz30a.
Import Qz68 Qz4a.
Import Qzc3 Qz399 Qz79 Qz398.
Import Qz39a Qz39c Qz39b Qz39d Qz39e.
Import Qz39f.
Import Qz3a0 Qz3a1 Qz3a2.
Import Qz3a3.
Import Qz3a4 ProtectedGlobal Qz35c Qz2b5.
Import Qz3a6 Qz3a9 Qz93.

Import Qz6e3 Qz314 Qz5f3 Qz1c6 Qz389.
Import Qz2b8 Qz3ab Qz18 Qzb0c Qz7ab.
Import Qz446.

Import Qzb20 Qz9b9 Qz159 Qz41a Qz63 Qz3a5 Qz410 Qz443 Qz7ca Qz935 Qz40c Qzb1f Qz44f.
Import Qzb32 Qzb39 Qzb2d Qz973.
Import Qz31f Qz32a Qz3eb Qz3e8 Qzb31 Qzb28 Qzb0b Qz3e9 Qzb4f Qzb27 Qzb26 Qzb24 Qz625 Qz1e Qz31e Qz1011 Qzb51 Qzb30 Qz1c7 Qz19e1.
Import Qz3a8 Qz19d8.
Import Qz81.
Import Qze3 Qz19e2 Qz19e3 Qz19e4 Qz1027 Qz1028.
Local Opaque evaluate guest_table.
Import Qz54.


(* First loop head of a fill: the recovered entry x gives loop_inv when typed and wloop_inv when it is a witness root. *)


(* Attribution over reached loop heads, carrying both owner classes. *)




(* Owner classes per reached fill: typed root, local measured finish sites, or witness root. *)


(* Eligible witness roots. With the shared fill setup (reached_fill_setup) and the root's nonzero tag
   (reached_fill_eligible_origin), a fill is a witness root once the installed forest holds at its entry. *)




(* The pool depends only on memory and globals, so it transports from the mpt_root caller frame (state_frame) to the fill. *)
End Qz19e6.

Module Qz19e7.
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
Import Qz8c Qze3.
Import Qz5 Qz3 Qz1 Qz1c6 Qz18 Qz9d Qz38e Qz392 Qz959 Qz389 Qz388 Qz67 Qz2b6 Qz4a Qze7 Qz64.
Import Qzaf5 Qzaf4 Qzafd Qzaf9 Qzafc Qz44f Qzd4 Qz1c5 Qz41 Qz7 Qz1c Qz4f.
Import Qzafe Qz82b Qz5f3 Qz42.
Import Qzb4d Qzb39 Qzb2d Qzb38 Qzb24 Qzb4b Qz7b Qz3a5 Qz9b9 Qz973 Qz41a Qz63 Qz159 Qzb0e Qz443 Qz40 Qz3a9 Qz40b Qz35c Qz65 Qz410 Qz40f.
Import Parameters.
Import Qzb3c Qzb41 Qzb43 Qzb46 Qzb39 Qzb4c Qzb47 Qzb4b Qzb38 Qzb2d Qz9b9 Qzb24 Qz3a5 Qz35c Qz63 Qz336 Qz3a8 Qz973 Qz41a Qzb0e Qzb49 Qz3a3 Qz3a9 Qze0 Qz65.
Import alignment.
Import Qzb47 Qzb4b Qz5e6 Qz5e5.
Import Qz40f.
Import Qzb26 Qz3a6.
Import Qzb3f Qzb40 Qzb3b Qzb39 Qz63 Qzb3e Qz4e.
Import Qzb13 Qzb0f Qz3ab Qz332.
Import Qzb42 Qzb38 Qzb0e Qz65.
Import Qzb34 Qzb35 Qzb36 Qzb2a Qz935 Qz5e9 Qz3e9 Qz2b5 ProtectedGlobal.
Import Qzb33 Qz5df.
Import Qzb25 Qzaff Qzb21 Qz974 Qz916 Qz92b Qz9ab Qz9ac Qz9b1 Qz913 Qz911 Qz535.
Import Qz19 Qz336 Qzb4a Qzb45 Qz3a9 Qz3a5 Qz35c.
Import Qzb48 Qz2 Qz365.
Import Qz679.
Import Qzb49 Qz40 Qz2cb.
Import Qzb44 Qz7b Qz3a8 Qze0 Qz440 Qz425 Qz930 Qz378 Qz40b Qz3a2.
Import Qzb2b Qzb2d Qzb29 Qzb37 Qzb24 Qz443 Qz9b9 Qz973 Qz159 Qz41a Qz40c.
Import Qz8ad.
Import finite_map alist.
Import Qze1 Qz1e Qz5 Qz3 Qz1 Qz81 Qz4f9 Qz32b Qz919 Qz918 Qz916 Qz4f.
Import Qz1c Qz380 Qz150 Qz337 Qz91d Qz91f Qz5f2.
Import Qz920 Qz35b Qz2d2 Qz89 Qz5f3 Qz7e.
Import Qz926 Qz31b Qz31e.
Import Qz922 Qz88a Qz924 Qz93.
Import Qz928 Qz92a Qz929 Qz41a Qz378 Qz416 Qz414 Qz425 Qz4a Qz934.
Import Qz925 Qz923 Qz938 Qz93b Qz930 Qz93e Qz5f4 Qz63 Qz65 Qz40 Qz42 Qz92c Qz76 Qz44c.
Import Qz940 Qz5f1 Qz35c Qz939 Qz5dd Qz360 Qz5ec Qz5ed Qz3a2 Qz50 Qz368 Qzc3.
Import Qz942 Qz941 Qz943 Qz91c Qz91e Qz91b Qz3b8 Qz913 Qzb3.
Import Qz944 Qz51.
Import Qz31f Qz318 Qz32a Qzc Qz327 Qz93f.
Import Qz945 Qz946 Qz947 Qz94b Qz94d Qz94e Qz94a Qz94f Qze3 Qz937 Qz921.
Import Qz950 Qz933 Qz67 Qz932 Qz935 Qz3ab Qz927.
Import Qz951.
Import Qz956 Qz955 Qz282 Qz388.
Import Qz968 Qz969 Qz954 Qz967 Qz966.
Import Qz8f3 Qz96d Qz96b Qz44f Qz676 Qz184 Qz8c Qz18 Qzef Qz7 Qz450 Qz389 Qzd4 Qz6a5 Qz23 Qz2ac Qz6a4.
Import SourceSemantics.
Import Qz414 Qz8fb Qz934 Qz907 Qz16a Qz389 Qz904 Qz1c4 Qz334 Qz76 Qz1c6 Qz4d Qz86.

Import Qz426 Qz421 Qz440 Qzb0e.
Import Qz4f6 Qz3a5 Qz410.
Import Qzb13 Qzb12 Qz5e4 Qz8f.
Import Qzb29 Qzb2a Qz5e6 Qz5e5 Qz9b9 Qz9ac.
Import Qzb33 Qzb21 Qzaff Qzb25 Qz973 Qz378 Qz443 Qz5df Qz41a Qz40c Qz159.
Import panSem.
Import asm.
Import Qzbf1 Qzb44 Qz313 Qz679 Qz2ef.
Import Qzb24 Qz443 Qz5e5 Qz40d Qz9b9 Qz159 Qz63 Qz41a Qz440 Qz411 Qz43e Qz935.
Import Qzb4e Qzb4d Qzb4c Qzb47 Qzb40 Qzb41 Qzb42 Qzb43 Qzb37 Qzb35 Qzb26 Qzb4b Qzb49 Qzb48 Qzb4a Qzb45 Qzb38 Qzb13 Qzb29 Qzb12 Qzb2b Qzb36 Qz1025 Qzb2d Qz1026 Qzc1c Qzc1b.
Import Qz9d Qz38e Qz392 Qz959 Qz389 Qz388 Qz2b6.
Import Qzaf5 Qzaf4 Qzafd Qzaf9 Qzafc Qz44f Qz7.
Import Qzaff Qz973 Qz378 Qz425.
Import Qz3 Qz8c Qz14a Qz14e Qz150 Qz151 Qz152 Qz50 Qz51.
Import Qz154 Qz4f Qz67 Qz5 Qz68 Qz153.
Import Qzd0 Qz288 Qzdf Qz4d Qz1 Qze0 Qz173 Qzf7 Qze7 Qz81 Qz289.
Import Qz40 Qz64 Qz1c Qz1c6.
Import Qz36b Qz36c Qz16 Qz36a Qz4a Qz18 Qz320 Qz55 Qz56 Qz5c Qz89 Qz76 Qz1c7.
Import Qz1c5 Qz41 Qzd4 Qzf0.
Import Parameters SourceSemantics.

Import Qz365 Qz1ac Qz1ab Qz26 Qze6 Qz36e Qz2b5 ProtectedGlobal.
Import Qz371.
Import Qz372 Qz36f Qz68 Qz51 Qz373.
Import Qz9e Qz9f Qz69 Qz6a Qz73 Qz70 Qz5e Qz8f Qz8e.
Import Qz374 Qz375 Qz90.
Import Qz376.
Import Qz377 Qz379 Qz37b.
Import Qz37c Qz37d.
Import Qz37e Qz19a Qz37f Qzfc Qz382.
Import Qz383 Qz1c2.
Import Qz385.
Import Qz388 Qz386 Qz9d Qz362.
Import Qz38b Qz38a.
Import Qz144 Qz10c.
Import Qzfd Qz16a.
Import Qz38d Qz3ed.
Import Qz3f2 Qz3ef Qz3f0 Qz3f1.
Import Qz3f5.
Import Qz3f6 Qz3f4 Qz3aa.
Import Qz3f7.
Import Qz3f8 Qz397.
Import Qz3f9.
Import Qz3fa Qz3fc Qz3fb.
Import Qz3fd.
Import Qz394 Qz398 Qz3f3.
Import Qz39b.
Import Qz39f Qz3ff Qz400.
Import Qz401 Qz39c Qz39e Qz3a1.
Import Qz402.
Import Qz403 Qz404 Qz405.
Import Qz408 Qz40d.
Import Qz40b Qz93 Qz40e Qz410 Qz3a8 Qz3a5 Qz3a9.
Import Qz3fe Qz395 Qz3e8 Qz406.
Import Qz411 Qz43e Qz442 Qz43f Qz43c.
Import Qz42b Qz433 Qz43b Qz39a.
Import Qz5e0 Qz5e3 Qz41c Qz421 Qz422 Qz426.
Import Qz5e4 Qz5e6 Qz5e5 Qz335 Qz334.
Import Qz4e Qz75 Qz3e9 Qz3a6 Qz40f Qz336 Qz87 Qz7b Qz2ef.
Import Qze1 Qz1e Qz5 Qz3 Qz1 Qzef Qz81 Qz4f9 Qz32b Qz919 Qz918 Qz916 Qz4f.
Import Qz1c Qz380 Qz150 Qz337 Qz18 Qz91d Qz91f Qz5f2 Qz8c.
Import Qz920 Qz35b Qz2d2 Qz89 Qz5f3 Qz7e.
Import Qz926 Qz31f Qz32a Qz327 Qz31b Qz922 Qz31e.
Import Qz928 Qz92a Qz929 Qz44f Qz416 Qz425 Qz4a Qz934.
Import Qz925 Qz923 Qz938 Qz93b Qz930 Qz93e Qz5f4 Qz63 Qz65 Qz40 Qz42 Qz92c Qz76 Qz44c.
Import Qz940 Qz5f1 Qz35c Qz939 Qz5dd Qz360 Qz5ec Qz5ed Qz50 Qz368 Qzc3.
Import Qz942 Qz941 Qz943 Qz91c Qz91e Qz93f Qz91b Qz3b8 Qz913 Qzb3.
Import Qz945 Qz946 Qz947 Qz94b Qz94d Qz94e Qz94a Qz94f Qze3 Qz937 Qz921.
Import Qz950 Qz933 Qz67 Qz932 Qz935 Qz3ab Qz927.
Import Qz969 Qz970.
Import Qz440.
Import Qz3a2 Qz4d Qz389 Qz1c6.
Import Qzb25 Qz5df.
Import Qzb21 Qzaff Qz973 Qz378 Qz443 Qz5ea Qzb12 Qz5e8 Qz414 Qz41a Qz40c Qz159 Qz9ac.
Import Base.
Import Qzaff Qz973 Qz378 Qz313 Qz1c5 Qz32a Qzbd0 Qz3 Qz5 Qz1.
Import Qzb25 Qz159 Qz5e9 Qz974 Qzb33 Qzb2a Qzbd1 Qz1027.
Import alignment.
Import Parameters SourceSemantics.
Import Qz1027 Qz1028 Qz90a Qz5eb Qzb21 Qzb22 Qzb23 Qzaff Qz3f7 Qz2f5 Qz440 Qzbd1.
Open Scope N_scope.
Import Qz1029.
Local Opaque evaluate guest_table.
(* The encoder iteration over the disjoint-value pool (the witness-split chain with dv_pool). *)
Theorem dv_scan_pool {F}(s t:state 64 F) hp sp live kinds fr rest:
mapped s ->packed_walk s sp(fr::rest) ->dv_pool s hp live kinds ->
w2n hp<=w2n heap_limit ->evaluate(scan_choices,s)=(None,t) ->
packed_walk t sp(fr::rest) /\dv_pool t hp live kinds /\forall a,a<>(fr+n2w 16)%w ->memory t a=memory s a.
Proof.
intros M Stack Pool Cap Run;pose proof Pool as(Hp & _).
pose proof Stack as(Sp & Low & Top & Base & NZ & Parent & Tail).
pose proof(packed_rlp_space _ _ _ Tail)as Room.
assert(W:forall a,a<>(fr+n2w 16)%w ->memory t a=memory s a)by(intros;apply(scan_frame_cell s t fr _ (proj1 M) Top);assumption).
assert(Ht:heap_ptr_at t hp)by(unfold heap_ptr_at;rewrite(full_globals_sound (strlit "heap_ptr") _ (preserves_key_sound _ 4) scan_choices (scan_preserves_pointer (strlit "heap_ptr") ltac:(cbn;auto)) s t None (proj1 M) Run);exact Hp).
assert(Old:forall a,w2n a+8<=w2n hp ->memory t a=memory s a).
{ intros a B;apply W;intros ->;rewrite frame_slot_offset in B by(unfold scratchEnd in Room;change(dimword 64)with 18446744073709551616;lia).
change(w2n hp<=2952790016)in Cap;change(2952790016<=w2n sp)in Low;lia. }
exact(conj(packed_scan s t sp fr rest (proj1 M) Stack Run)(conj(dv_pool_frame s t hp hp live kinds Pool(N.le_refl _)Ht Old)W)).
Qed.
Theorem dv_scan_frame {F}(s t:state 64 F) hp sp live kinds fr rest node i:
mapped s ->packed_walk s sp(fr::rest) ->dv_pool s hp live kinds ->
w2n hp<=w2n heap_limit ->live node ->has_word s(strlit "nd")node ->
has_word s(strlit "k")(trie_block_tag(kinds node)) ->has_word s(strlit "found")(n2w 0) ->
memory s(fr+n2w 8)%w=Word node ->memory s(fr+n2w 16)%w=Word(n2w i) ->i<=16 ->
indexed_frame_data s fr node hp live kinds ->evaluate(scan_choices,s)=(None,t) ->
indexed_frame_data t fr node hp live kinds /\(exists j,j<=16 /\memory t(fr+n2w 16)%w=Word(n2w j)) /\
tag_selection t live(memory t) /\memory t(fr+n2w 8)%w=Word node.
Proof.
intros M Stack Pool Cap In Nd Tag Zero Ncell Cur B Saved Run.
pose proof Pool as(Hp & Blocks & Graph & _).
destruct(witness_scan_selection s t hp live kinds node fr sp rest i M Hp Blocks Graph Stack Cap In Nd Tag Zero Cur B Run)as(J & Sel).
destruct(dv_scan_pool s t hp sp live kinds fr rest M Stack Pool Cap Run)as(_ & _ & W).
pose proof Stack as(_ & Low & _ & Base & _ & _ & Tail);pose proof(packed_rlp_space _ _ _ Tail)as End.
assert(Room:w2n fr+48<=dimword 64)by(unfold scratchEnd in End;change(w2n fr+48<=18446744073709551616);lia).
assert(Field:forall off,off<=40 ->off<>16 ->memory t(fr+n2w off)%w=memory s(fr+n2w off)%w).
{ intros off R Ne;apply W;intro E;apply(f_equal w2n)in E;rewrite !frame_slot_offset in E by lia;lia. }
split;[|split;[exact J|split;[exact Sel|rewrite Field by lia;exact Ncell]]].
unfold indexed_frame_data in *;destruct(kinds node)eqn:K;[contradiction| | |rewrite Field by lia;exact Saved].
- cbn[trie_block_tag]in Tag;change(evaluate(If (Cmp asm.Equal (Var Local(strlit "k"))(panLang.Const(n2w 2))) extension_scan branch_select,s)=(None,t))in Run.
rewrite evaluate_eqn in Run;cbn[evaluate_body eval]in Run;rewrite Tag in Run;change(evaluate(branch_select,s)=(None,t))in Run.
cbv[branch_select scan_choices rlp_walk first_loop function_body guestFn__node_rlp_fill body]in Run.
rewrite evaluate_eqn in Run;cbn[evaluate_body eval]in Run;rewrite Tag in Run;change(evaluate(panLang.Skip,s)=(None,t))in Run.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;injection Run as <-;exact Saved.
- destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Be & _).
apply(suspended_compact_frame s t fr hp hp live kinds Saved (N.le_refl _) Dom Be).
intros a [Fields|[Pos ->]];[destruct Fields as[<-|[<-|[<-|[]]]];apply Field;lia|].
destruct Saved as((buf & len & f & Buf & Len & _ & _ & Size & _) & _).
unfold compact_bytes;unfold compact_length in Pos;rewrite Buf;rewrite Len in Pos;specialize(Size Pos).
apply W;intro E;apply(f_equal w2n)in E;rewrite frame_slot_offset in E by lia;change(w2n hp<=2952790016)in Cap;change(2952790016<=w2n sp)in Low;cbn[theWord]in E,Size;lia.
Qed.
(* Push: the selected child has a nonzero tag, so it begins from the witness forest; older frames stay waiting. *)
Theorem dv_push_framed {F}(s t:state 64 F) hp fp sp live kinds frames node:
mapped s ->arena_pointers s hp fp sp ->ordered_arenas hp fp sp ->packed_walk s sp frames ->
dv_pool s hp live kinds ->live node ->memory s node<>panSem.Word(n2w 0) ->
keccak_scratch_layout s sponge_state_address sponge_pad_address sponge_frontier ->
has_word s(strlit "child")node ->(forall fr,List.In fr frames ->waiting_indexed_frame s fr hp live kinds) ->
evaluate(fill_push_arm,s)=(None,t) ->
(forall a,w2n sponge_frontier<=w2n a ->w2n a+8<=w2n hp ->~live_node_cell live kinds a ->memory t a=memory s a) /\
exists q next,packed_walk t q(q::frames) /\w2n hp<=w2n next<=w2n heap_limit /\
dv_pool t next live kinds /\indexed_walk_frames t(q::frames)next live kinds.
Proof.
intros M Ap Ord Stack Pool In NonHash Lay Ch Wait Run.
pose proof Pool as(Hp0 & Blocks & Graph & Floor & _).
pose proof Ord as(_ & Cap & Lo & Order & Upper & Alh & _);pose proof Ap as(Hp & Fp & Sp).
pose proof(dv_pool_begin s hp live kinds node M Pool Cap In NonHash Lay)as Input.
pose proof(proj1(Graph node In))as Tag;destruct(memory s node)as[k]eqn:Mem;change(k=trie_block_tag(kinds node))in Tag;subst k.
destruct(pushed_child_header_data s t hp fp sp frames node live kinds M Ap Ord Stack Ch Input Blocks In Mem ltac:(pose proof(Floor node In);pose proof(proj1 Blocks node In);lia) Run)as(heap & H & Data & Cur).
destruct(push_installs_node s t hp fp sp frames node M Ap Ord Stack Ch Input Run)as(Packed & Nd & _).
pose proof Stack as(_ & _ & Top & Links).
destruct(packed_child_push s t sp fp hp node frames (proj1 M) Sp Fp ltac:(unfold scratchStart in Lo;lia) Top Links Ch Hp Cap Lo Run)
as(q & _ & _ & _ & _ & _ & Old).
destruct(walk_heap_monotone fill_push_arm s t hp None ltac:(vm_compute;reflexivity) M Hp Cap Run Logic.I)as(next & Next & Grow).
pose proof H as H';unfold heap_ptr_at in H';rewrite H' in Next;injection Next as E;subst next.
pose proof(dv_pool_frame s t hp heap live kinds Pool(proj1 Grow)H(fun a B=>Old a(or_introl B)))as Pt.
split;[intros a _ B _;exact(Old a(or_introl B))|].
exists (scratch_base(n2w 48)sp),heap;split;[exact Packed|split;[exact Grow|split;[exact Pt|]]].
pose proof Packed as(_ & Lower & _ & _ & _ & _ & Tail);pose proof(packed_rlp_space _ _ _ Tail)as End.
split.
- split;[exact Lower|split;[unfold scratchEnd in End;change(dimword 64)with 18446744073709551616;lia|exists node,0;repeat first[assumption|split|lia]]].
- intros p Member;destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Be & _).
apply(older_waiting_frame s t p hp heap live kinds (Wait p Member)(proj1 Grow) Dom Be).
intros a [Older|Above];apply Old;[left;exact Older|right;pose proof(packed_links_above _ _ _ (proj2(proj2(proj2 Stack))) p Member);lia].
Qed.


(* Pop: publication keeps the pool and every waiting ancestor. *)
Theorem dv_pop_framed {F}(s t:state 64 F) hp live kinds node sp fr rest:
mapped s ->packed_walk s sp(fr::rest) ->has_word s(strlit "nd")node ->dv_pool s hp live kinds ->
w2n hp<=w2n heap_limit ->live node ->keccak_scratch_layout s sponge_state_address sponge_pad_address sponge_frontier ->
finish_data s fr node ->(forall p,List.In p rest ->waiting_indexed_frame s p hp live kinds) ->evaluate(fill_pop_arm,s)=(None,t) ->
(forall a,w2n sponge_frontier<=w2n a ->w2n a+8<=w2n hp ->~live_node_cell live kinds a ->memory t a=memory s a) /\
exists next,w2n hp<=w2n next<=w2n heap_limit /\dv_pool t next live kinds /\packed_walk t sp rest /\
forall p,List.In p rest ->waiting_indexed_frame t p next live kinds.
Proof.
intros M Packed Nd Pool Cap In Lay Data Rest Run.
pose proof Pool as(Hp & Blocks & Graph & _).
pose proof Packed as(_ & Low & Top & Links);change(has_word s(strlit "top")fr)in Top.
assert(W:forall mid,evaluate(fill_finish_call,s)=(None,mid) ->forall a,List.In a(fr::rest) ->memory mid a=memory s a).
{ intros mid E a I;apply(witness_finish_scratch s mid hp live kinds node fr M Top Nd Hp Blocks Graph In Cap Lay Data E).
pose proof(packed_links_above _ _ _ Links a I);change(2952790016<=w2n sp)in Low;change(2952790016<=w2n a);lia. }
destruct(packed_pop_result s t sp fr rest (proj1 M) Packed W Run)as(Stack & _).
destruct(seq_done _ _ _ _ Run)as(mid & Fin & Pop);change(evaluate(fill_finish_call,s)=(None,mid))in Fin.
destruct(dv_pool_finish s mid hp live kinds fr node M Pool Cap In Lay Top Nd Data Fin)as(next & Grow & P).
destruct(assignment_state _ _ _ _ Pop)as(v & _ & ->).
split;[intros a A B C;exact(finish_borrowed_word s mid hp live kinds fr node a M Hp Blocks Graph In A B C Lay Top Nd Data Fin)|].
exists next;split;[exact Grow|split;[exact P|split;[exact Stack|]]].
exact(witness_finish_waiting s mid rest hp next live kinds node fr M Top Nd Hp Blocks Graph In Cap (proj1 Grow) Lay Data Fin Rest).
Qed.


Theorem dv_scan_and_decision_framed {F}(s u t:state 64 F) hp fp sp fr rest live kinds node i:
mapped s ->arena_pointers s hp fp sp ->ordered_arenas hp fp sp ->packed_walk s sp(fr::rest) ->
dv_pool s hp live kinds ->live node ->
keccak_scratch_layout s sponge_state_address sponge_pad_address sponge_frontier ->
has_word s(strlit "nd")node ->has_word s(strlit "k")(trie_block_tag(kinds node)) ->has_word s(strlit "found")(n2w 0) ->
memory s(fr+n2w 8)%w=Word node ->memory s(fr+n2w 16)%w=Word(n2w i) ->i<=16 ->
indexed_frame_data s fr node hp live kinds ->(forall p,List.In p rest ->waiting_indexed_frame s p hp live kinds) ->
evaluate(scan_choices,s)=(None,u) ->evaluate(If fill_decision fill_push_arm fill_pop_arm,u)=(None,t) ->
exists frames ptr next,packed_walk t ptr frames /\dv_pool t next live kinds /\indexed_walk_frames t frames next live kinds /\ w2n hp<=w2n next /\ (forall a,w2n sponge_frontier<=w2n a ->w2n a+8<=w2n hp ->~live_node_cell live kinds a ->memory t a=memory s a).
Proof.
intros M Ap Ord Stack Pool In Lay Nd Tag Zero Ncell Cur Bound Data Wait Scan Choice.
pose proof Ord as(_ & Cap & _ & _ & _ & Al & _).
destruct(scan_waiting_ancestors s u hp fp sp fr rest live kinds M Ap Ord Stack Lay Wait Scan)as(Au & Lu & Wu & _).
destruct(dv_scan_pool s u hp sp live kinds fr rest M Stack Pool Cap Scan)as(Su & Pu & ScanWords).
assert(Old:forall a,w2n a+8<=w2n hp ->memory u a=memory s a).
{ pose proof Stack as(_ & Low & _ & Base & _ & _ & Tail);pose proof(packed_rlp_space _ _ _ Tail)as Room.
intros a B;apply ScanWords;intros ->;rewrite frame_slot_offset in B by(unfold scratchEnd in Room;change(dimword 64)with 18446744073709551616;lia).
change(w2n hp<=2952790016)in Cap;change(2952790016<=w2n sp)in Low;lia. }
destruct(dv_scan_frame s u hp sp live kinds fr rest node i M Stack Pool Cap In Nd Tag Zero Ncell Cur Bound Data Scan)as(Du & (j & Bj & J) & Sel & Nu).
pose proof(mapped_preserved _ _ _ _ Scan M)as Mu.
assert(Ndu:has_word u(strlit "nd")node)by(unfold has_word;rewrite(framed_sound (strlit "nd") scan_choices eq_refl _ _ _ Scan Logic.I);exact Nd).
destruct(surviving_scalar s u scan_choices _ _ eq_refl Zero Scan)as(found & Fd).
change(evaluate(If(Cmp asm.NotEqual (Var Local(strlit "found"))(panLang.Const(n2w 0))) fill_push_arm fill_pop_arm,u)=(None,t))in Choice.
rewrite evaluate_eqn in Choice;cbn[evaluate_body eval]in Choice;rewrite Fd in Choice.
destruct(decide(found=n2w 0))as[->|NZ].
- change(evaluate(fill_pop_arm,u)=(None,t))in Choice.
pose proof(dv_resume_frame u hp fp sp fr node live kinds Mu Au Ord Pu In Lu Du)as Fin.
destruct(dv_pop_framed u t hp live kinds node sp fr rest Mu Su Ndu Pu Cap In Lu Fin Wu Choice)as(Saved & next & Grow & P & S & W).
exists rest,sp,next;split;[exact S|split;[exact P|split;[exact(resume_waiting_frames t rest next live kinds W)|split;[exact(proj1 Grow)|intros a A B C;rewrite(Saved a A B C);exact(Old a B)]]]].
- assert(Test:bool_decide(found=n2w 0)=false)by(destruct(bool_decide(found=n2w 0))eqn:E;[apply bool_decide_spec in E;contradiction|reflexivity]).
assert(Compare:asm.word_cmp asm.NotEqual found (n2w 0)=true)by(change(negb(bool_decide(found=n2w 0))=true);rewrite Test;reflexivity).
cbn[ValWord]in Choice;rewrite Compare in Choice;change(evaluate(fill_push_arm,u)=(None,t))in Choice.
destruct(Sel found Fd NZ)as(c & Ch & Live & TagC).
pose proof(pushed_parent_kind s u (kinds node) found Tag Zero Scan Fd NZ)as Kind.
assert(Parent:waiting_indexed_frame u fr hp live kinds).
{ pose proof Stack as(_ & Low & _ & Base & _ & _ & Tail);pose proof(packed_rlp_space _ _ _ Tail)as End.
split;[change(2952790016<=w2n fr);change(2952790016<=w2n sp)in Low;lia|
split;[unfold scratchEnd in End;change(dimword 64)with 18446744073709551616;lia|exists node,j;repeat first[assumption|split]]]. }
destruct(dv_push_framed u t hp fp sp live kinds (fr::rest)c Mu Au Ord Su Pu Live TagC Lu Ch
ltac:(intros p [<-|I];[exact Parent|exact(Wu p I)]) Choice)as(Saved & q & next & S & Grow & P & Frames).
exists(q::fr::rest),q,next;split;[exact S|split;[exact P|split;[exact Frames|split;[exact(proj1 Grow)|intros a A B C;rewrite(Saved a A B C);exact(Old a B)]]]].
Qed.


(* One full iteration of rlp_walk keeps the witness pool and the frame invariant. *)
Theorem dv_encoding_row_framed {F}(s t:state 64 F) hp sp fr rest live kinds:
mapped s ->guest_arenas s ->packed_walk s sp(fr::rest) ->dv_pool s hp live kinds ->
indexed_walk_frames s(fr::rest)hp live kinds ->
keccak_scratch_layout s sponge_state_address sponge_pad_address sponge_frontier ->evaluate(rlp_walk,s)=(None,t) ->
exists frames ptr next,packed_walk t ptr frames /\dv_pool t next live kinds /\indexed_walk_frames t frames next live kinds /\ w2n hp<=w2n next /\ (forall a,w2n sponge_frontier<=w2n a ->w2n a+8<=w2n hp ->~live_node_cell live kinds a ->memory t a=memory s a).
Proof.
intros M (heap & fp & ptr & (H & Fp & Sp) & Ord) Stack Pool ((LowFr & Room & node & i & In & Bound & Ncell & Cur & Data) & Wait) Lay Run.
pose proof Pool as(Hp & _ & Graph & _);unfold heap_ptr_at in Hp;rewrite Hp in H;injection H as <-.
pose proof Stack as(G & Low & Top & Links);rewrite G in Sp;injection Sp as <-.
destruct(normal_decl _ _ _ _ _ _ Run)as(nd & a & Read & A & ->).
pose proof(actual_frame_value s _ fr 8 node nd Top Ncell Read)as ->.
destruct(normal_decl _ _ _ _ _ _ A)as(k & b & ReadK & B & ->).
pose proof(proj1(Graph node In))as Tg;destruct(memory s node)as[tag]eqn:N;change(tag=trie_block_tag(kinds node))in Tg;subst tag.
lazymatch type of ReadK with eval ?u _=_=>assert(Ndu:has_word u(strlit "nd")node)by(unfold has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity);
assert(Kv:k=ValWord(trie_block_tag(kinds node)))by(apply(actual_frame_value u _ node 0 _ _ Ndu);[rewrite(proj1 WORD_ADD_0);exact N|exact ReadK])end.
subst k;destruct(normal_decl _ _ _ _ _ _ B)as(c & d & [= <-] & D & ->);destruct(normal_decl _ _ _ _ _ _ D)as(f & last & [= <-] & E & ->).
destruct(seq_done _ _ _ _ E)as(mid & Scan & Choice);lazymatch type of Scan with evaluate(_,?st)=_=>set(en:=st)in * end.
assert(K:has_word en top_key fr /\has_word en(strlit "nd")node /\has_word en(strlit "k")(trie_block_tag(kinds node)) /\has_word en(strlit "found")(n2w 0)).
{ unfold en,top_key,has_word;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto. }
destruct K as(T & Nd & Kind & Zero).
assert(Pack:packed_walk en sp(fr::rest))by(exact(conj G(conj Low(conj T Links)))).
destruct(dv_scan_and_decision_framed en mid last hp fp sp fr rest live kinds node i M (conj Hp(conj Fp G)) Ord Pack Pool In Lay Nd Kind Zero Ncell Cur Bound Data Wait Scan Choice)
as(frames & nextptr & next & Final & P & Walk).
exists frames,nextptr,next;split;[repeat(apply packed_leave;[discriminate|]);exact Final|].
exact(conj P Walk).
Qed.
Theorem dv_encoding_row {F}(s t:state 64 F) hp sp fr rest live kinds:
mapped s ->guest_arenas s ->packed_walk s sp(fr::rest) ->dv_pool s hp live kinds ->
indexed_walk_frames s(fr::rest)hp live kinds ->
keccak_scratch_layout s sponge_state_address sponge_pad_address sponge_frontier ->evaluate(rlp_walk,s)=(None,t) ->
exists frames ptr next,packed_walk t ptr frames /\dv_pool t next live kinds /\indexed_walk_frames t frames next live kinds.
Proof.
intros. pose proof (dv_encoding_row_framed s t hp sp fr rest live kinds) as Hfr.
repeat match type of Hfr with ?A -> _ => let HA := fresh in assert (HA:A) by assumption; specialize (Hfr HA);clear HA end.
destruct Hfr as (frames & ptr & next & Stack & Pool & Walk & _);exists frames,ptr,next;auto.
Qed.
End Qz19e7.

Module Qz19e8.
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
Import Qz3e8.
Local Lemma normal_sequence {F} a b (s u t:state 64 F):evaluate(a,s)=(None,u) ->evaluate(b,u)=(None,t) ->evaluate(Seq a b,s)=(None,t).
Proof. intros H B;rewrite evaluate_eqn;cbn [evaluate_body];rewrite fix_clock_evaluate,H;exact B. Qed.
Import Qz81 Qzb0b Qz6e3 Qz3eb Qz314 Qz5f3 Qz1c6 Qz389.
Import Qz3e9 Qz2b8 Qz3ab Qz18 Qze3 Qzb0c Qz63 Qz7ab Qz1e.
Import Qz443 Qz446 Qzb1f.
Import Qzb31 Qzb2d Qz159 Qz973 Qz44f.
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
Import Qz8c Qze3.
Import Qz5 Qz3 Qz1 Qz1c6 Qz18 Qz9d Qz38e Qz392 Qz959 Qz389 Qz388 Qz67 Qz2b6 Qz4a Qze7 Qz64.
Import Qzaf5 Qzaf4 Qzafd Qzaf9 Qzafc Qzd4 Qz1c5 Qz41 Qz7 Qz1c Qz4f.
Import Qzafe Qz82b Qz5f3 Qz42.
Import Qzb20 Qzb26 Qzb27 Qzb24 Qz9b9 Qz159 Qz41a Qz63 Qz3a5 Qz410 Qz3e8 Qz443 Qz81 Qz1c7 Qz7ca Qz935 Qz40c Qzb1f Qz44f.
Import Parameters.
Import Qzb32 Qzb39 Qzb2d Qz973.
Import Qz31f Qz32a Qz3eb Qz3e8 Qzb31 Qzb28 Qzb0b Qz3e9 Qzb4f Qzb27 Qzb26 Qzb24 Qz625 Qz81 Qz1e Qz31e Qz1011 Qzb51 Qzb30 Qz1c7 Qz19e1.
Import Qz3a8 Qz19d8 Qz19e2 Qz19e3 Qz19e4.
Local Example first_checks:back_props gLT gTop /\back_props gTop gR3 /\back_props gR3 gR2 /\back_props gR2 gR1 /\back_props gR1 gR0 /\
back_props gR0 gFr /\back_props gFr gMk /\forallb(declaration_origin mL(fun _=>false))(functions guestAst)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Local Example first_sites:guest_sites gLT Qz1e.entry_call=[fill_loop_tail] /\guest_sites gTop Qz1e.entry_call=[top_dec] /\
guest_sites gR3 Qz1e.entry_call=[rb3] /\guest_sites gR2 Qz1e.entry_call=[rb2] /\guest_sites gR1 Qz1e.entry_call=[rb1] /\
guest_sites gR0 Qz1e.entry_call=[root_body] /\guest_sites gFr Qz1e.entry_call=[fr_dec] /\guest_sites gMk Qz1e.entry_call=[FB] /\
guest_sites sBad Qz1e.entry_call=[].
Proof. vm_compute;repeat split;reflexivity. Qed.
Local Example back_checks2:back_props mW mS /\back_props mS mF /\back_props mF mCh /\back_props mCh mK /\back_props mK mR /\back_props mR mL.
Proof. vm_compute;repeat split;reflexivity. Qed.
Local Example site_checks2:guest_sites mS Qz1e.entry_call=[scan_seq] /\guest_sites mF Qz1e.entry_call=[found_dec] /\
guest_sites mCh Qz1e.entry_call=[child_dec] /\guest_sites mK Qz1e.entry_call=[k_dec] /\
guest_sites mR Qz1e.entry_call=[rlp_walk] /\guest_sites mL Qz1e.entry_call=[walk_loop].
Proof. vm_compute;repeat split;reflexivity. Qed.
Definition pre_scan{F}(s:state 64 F) vnd vk:=
set_var(strlit "found")(ValWord(n2w 0))(set_var(strlit "child")(ValWord(n2w 0))(set_var(strlit "k")vk(set_var(strlit "nd")vnd s))).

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
Import Qz8c Qze3.
Import Qz5 Qz3 Qz1 Qz1c6 Qz18 Qz9d Qz38e Qz392 Qz959 Qz389 Qz388 Qz67 Qz2b6 Qz4a Qze7 Qz64.
Import Qzaf5 Qzaf4 Qzafd Qzaf9 Qzafc Qz44f Qzd4 Qz1c5 Qz41 Qz7 Qz1c Qz4f.
Import Qzafe Qz82b Qz5f3 Qz42.
Import Qzb4d Qzb39 Qzb2d Qzb38 Qzb24 Qzb4b Qz7b Qz3a5 Qz9b9 Qz973 Qz41a Qz63 Qz159 Qzb0e Qz443 Qz40 Qz3a9 Qz40b Qz35c Qz65 Qz410 Qz40f.
Import Parameters.
Import Qzb3c Qzb41 Qzb43 Qzb46 Qzb39 Qzb4c Qzb47 Qzb4b Qzb38 Qzb2d Qz9b9 Qzb24 Qz3a5 Qz35c Qz63 Qz336 Qz3a8 Qz973 Qz41a Qzb0e Qzb49 Qz3a3 Qz3a9 Qze0 Qz65.
Import alignment.
Import Qzb47 Qzb4b Qz5e6 Qz5e5.
Import Qz40f.
Import Qzb26 Qz3a6.
Import Qzb3f Qzb40 Qzb3b Qzb39 Qz63 Qzb3e Qz4e.
Import Qzb13 Qzb0f Qz3ab Qz332.
Import Qzb42 Qzb38 Qzb0e Qz65.
Import Qzb34 Qzb35 Qzb36 Qzb2a Qz935 Qz5e9 Qz3e9 Qz2b5 ProtectedGlobal.
Import Qzb33 Qz5df.
Import Qzb25 Qzaff Qzb21 Qz974 Qz916 Qz92b Qz9ab Qz9ac Qz9b1 Qz913 Qz911 Qz535.
Import Qz19 Qz336 Qzb4a Qzb45 Qz3a9 Qz3a5 Qz35c.
Import Qzb48 Qz2 Qz365.
Import Qz679.
Import Qzb49 Qz40 Qz2cb.
Import Qzb44 Qz7b Qz3a8 Qze0 Qz440 Qz425 Qz930 Qz378 Qz40b Qz3a2.
Import Qzb2b Qzb2d Qzb29 Qzb37 Qzb24 Qz443 Qz9b9 Qz973 Qz159 Qz41a Qz40c.
Import Qz8ad.
Import finite_map alist.
Import Qze1 Qz1e Qz5 Qz3 Qz1 Qz81 Qz4f9 Qz32b Qz919 Qz918 Qz916 Qz4f.
Import Qz1c Qz380 Qz150 Qz337 Qz91d Qz91f Qz5f2.
Import Qz920 Qz35b Qz2d2 Qz89 Qz5f3 Qz7e.
Import Qz926 Qz31b Qz31e.
Import Qz922 Qz88a Qz924 Qz93.
Import Qz928 Qz92a Qz929 Qz41a Qz378 Qz416 Qz414 Qz425 Qz4a Qz934.
Import Qz925 Qz923 Qz938 Qz93b Qz930 Qz93e Qz5f4 Qz63 Qz65 Qz40 Qz42 Qz92c Qz76 Qz44c.
Import Qz940 Qz5f1 Qz35c Qz939 Qz5dd Qz360 Qz5ec Qz5ed Qz3a2 Qz50 Qz368 Qzc3.
Import Qz942 Qz941 Qz943 Qz91c Qz91e Qz91b Qz3b8 Qz913 Qzb3.
Import Qz944 Qz51.
Import Qz31f Qz318 Qz32a Qzc Qz327 Qz93f.
Import Qz945 Qz946 Qz947 Qz94b Qz94d Qz94e Qz94a Qz94f Qze3 Qz937 Qz921.
Import Qz950 Qz933 Qz67 Qz932 Qz935 Qz3ab Qz927.
Import Qz951.
Import Qz956 Qz955 Qz282 Qz388.
Import Qz968 Qz969 Qz954 Qz967 Qz966.
Import Qz8f3 Qz96d Qz96b Qz44f Qz676 Qz184 Qz8c Qz18 Qzef Qz7 Qz450 Qz389 Qzd4 Qz6a5 Qz23 Qz2ac Qz6a4.
Import SourceSemantics.
Import Qz414 Qz8fb Qz934 Qz907 Qz16a Qz389 Qz904 Qz1c4 Qz334 Qz76 Qz1c6 Qz4d Qz86.

Import Qz426 Qz421 Qz440 Qzb0e.
Import Qz4f6 Qz3a5 Qz410.
Import Qzb13 Qzb12 Qz5e4 Qz8f.
Import Qzb29 Qzb2a Qz5e6 Qz5e5 Qz9b9 Qz9ac.
Import Qzb33 Qzb21 Qzaff Qzb25 Qz973 Qz378 Qz443 Qz5df Qz41a Qz40c Qz159.
Import panSem.
Import asm.
Import Qzbf1 Qzb44 Qz313 Qz679 Qz2ef.
Import Qzb24 Qz443 Qz5e5 Qz40d Qz9b9 Qz159 Qz63 Qz41a Qz440 Qz411 Qz43e Qz935.
Import Qzb4e Qzb4d Qzb4c Qzb47 Qzb40 Qzb41 Qzb42 Qzb43 Qzb37 Qzb35 Qzb26 Qzb4b Qzb49 Qzb48 Qzb4a Qzb45 Qzb38 Qzb13 Qzb29 Qzb12 Qzb2b Qzb36 Qz1025 Qzb2d Qz1026 Qzc1c Qzc1b.
Import Qzaff Qz973 Qz378 Qz425.
Import Qz3 Qz8c Qz14a Qz14e Qz150 Qz151 Qz152 Qz50 Qz51.
Import Qz154 Qz4f Qz67 Qz5 Qz68 Qz153.
Import Qzd0 Qz288 Qzdf Qz4d Qz1 Qze0 Qz173 Qzf7 Qze7 Qz81 Qz289.
Import Qz40 Qz64 Qz1c Qz1c6.
Import Qz36b Qz36c Qz16 Qz36a Qz4a Qz18 Qz320 Qz55 Qz56 Qz5c Qz89 Qz76 Qz1c7.
Import Qz1c5 Qz41 Qzd4 Qzf0.
Import Parameters SourceSemantics.

Import Qz365 Qz1ac Qz1ab Qz26 Qz4f Qz67 Qze6 Qz36e Qz2b5 ProtectedGlobal Qz76.
Import Qz371.
Import Qz372 Qz36f Qz68 Qz51 Qz50 Qz373.
Import Qz9e Qz9f Qz69 Qz6a Qz73 Qz63 Qz70 Qz5e Qz8f Qz8e.
Import Qz374 Qz375 Qz90 Qzef.
Import Qz376.
Import Qz377 Qz379 Qz37b.
Import Qz37c Qz37d.
Import Qz37e Qz19a Qz37f Qzfc Qz382.
Import Qz383 Qz1c2.
Import Qz385.
Import Qz388 Qz386 Qz9d Qz362.
Import Qz38b Qz38a.
Import Qz144 Qz10c.
Import Qzfd Qz16a.
Import Qz38d Qz3ed.
Import Qz42 Qz3f2 Qz3ef Qz3f0 Qz3f1.
Import Qz3f5.
Import Qz3f6 Qz3f4 Qz3aa.
Import Qz3f7.
Import Qz3f8 Qz397.
Import Qz3f9.
Import Qz3fa Qz3fc Qz3fb.
Import Qz3fd.
Import Qz394 Qz398 Qz3f3.
Import Qz39b.
Import Qz39f Qz3ff Qz400.
Import Qz401 Qz39c Qz39e Qz3a1.
Import Qz402.
Import Qz403 Qz404 Qz405.
Import Qz408 Qz40d.
Import Qz65 Qz40b Qz93 Qz40e Qz410 Qz3a8 Qz3a5 Qz7e Qz35c Qz3a9.
Import Qz3fe Qz395 Qz3e8 Qz406.
Import Qz411 Qz43e Qz442 Qz43f Qz43c.
Import Qz42b Qz433 Qz43b Qz39a.
Import Qz425 Qz5e0 Qz5e3 Qz41c Qz421 Qz422 Qz426.
Import Qz5e4 Qz5e6 Qz5e5 Qz3ab Qz335 Qz334.
Import Qz4e Qz75 Qz3e9 Qz3a6 Qz40f Qz336 Qz87 Qz7b Qz2ef.
Import Qz969 Qz970.
Import Qz440.
Import Qz3a2 Qz4d Qz389 Qz1c6.
Import Qzb25 Qz5df.
Import Qzb21 Qzaff Qz973 Qz378 Qz443 Qz5ea Qzb12 Qz5e8 Qz414 Qz41a Qz40c Qz159 Qz9ac.
Import Base.
Import Qzaff Qz973 Qz378 Qz313 Qz1c5 Qz32a Qzbd0.
Import Qzb25 Qz159 Qz5e9 Qz974 Qzb33 Qzb2a Qzbd1 Qz1027.
Import Qz4f Qz67 Qz5 Qz1.
Import Qz87 Qz4d Qz4e Qz2ef Qz334 Qz76 Qz18.
Import Qz3.
Import Qz335 Qz40 Qz88 Qz11c Qz7b.
Import Qz336 Qz337 Qz81 Qz369 Qz7e Qz2d7 Qz2b0 Qz7c Qz2b1 Qz207 Qzc Qz7f.
Import Qz365 Qz8f Qz175.
Import Qzd0 Qzdf Qz393.
Import Qz42.
Import panProps.
Import Qz64 Qz35d Qz364 Qz51 Qz2.

Import Qz397.
Import Qz3a7.
Import Qz6d9 Qze1 Qz6dd Qz6db Qze0.
Import Qz6de.

Import Qz2e9 Qzfc Qz37f Qz2ac.
Import Qz6da.


Import Qz2f2.
Import Qzb4e Qzb4d Qzb38 Qzb4c Qzb47 Qzb3c Qz7e Qz65 Qz40b Qzc14.
Import Qzb Qz19dc Qz2b0.
Import Qz318.
Import Qz394 Qz8c Qz50 Qzde Qz9d.
Import Qz395 Qz396.
Import Qz82 Qz1c Qz7 Qz7b Qz26 Qz1c5 Qz38b Qz55 Qz30a.
Import Qz68 Qz4a.
Import Qzc3 Qz399 Qz79 Qz398.
Import Qz39a Qz39c Qz39b Qz39d Qz39e.
Import Qz39f.
Import Qz3a0 Qz3a1 Qz3a2.
Import Qz3a3.
Import Qz3a4 ProtectedGlobal Qz35c Qz2b5.
Import Qz3a6 Qz3a9 Qz93.

Import Qz6e3 Qz314 Qz5f3 Qz1c6 Qz389.
Import Qz2b8 Qz3ab Qz18 Qzb0c Qz7ab.
Import Qz446.

Import Qzb20 Qz9b9 Qz159 Qz41a Qz63 Qz3a5 Qz410 Qz443 Qz7ca Qz935 Qz40c Qzb1f Qz44f.
Import Qzb32 Qzb39 Qzb2d Qz973.
Import Qz31f Qz32a Qz3eb Qz3e8 Qzb31 Qzb28 Qzb0b Qz3e9 Qzb4f Qzb27 Qzb26 Qzb24 Qz625 Qz1e Qz31e Qz1011 Qzb51 Qzb30 Qz1c7 Qz19e1.
Import Qz3a8 Qz19d8.
Import Qz81.
Import Qze3 Qz19e2 Qz19e3 Qz19e4 Qz1027 Qz1028.
Local Opaque evaluate guest_table.
Import Qz54.
Import Qz19e6 Qz1029 Qz19e7.
(* Loop-head invariant over the disjoint-value pool, its back-edge step, finish data at choices, the first head from
   the fill prefix and the owner-class composition. *)
Definition dloop_inv {F}(s:state 64 F) live kinds:=mapped s /\guest_arenas s /\
keccak_scratch_layout s sponge_state_address sponge_pad_address sponge_frontier /\
exists sp frames hp,packed_walk s sp frames /\dv_pool s hp live kinds /\indexed_walk_frames s frames hp live kinds.
Definition dv_root {F}(x:state 64 F) hp live kinds node:=mapped x /\guest_arenas x /\
has_word x(strlit "node")node /\dv_pool x hp live kinds /\live node /\memory x node<>panSem.Word(n2w 0) /\
keccak_scratch_layout x sponge_state_address sponge_pad_address sponge_frontier.
Theorem dchain_finish_data {F}(w u:state 64 F) live kinds vnd vk:dloop_inv w live kinds ->
eval(dec_clock w)nd_read=Some vnd ->eval(set_var(strlit "nd")vnd(dec_clock w))k_read=Some vk ->
evaluate(scan_choices,pre_scan(dec_clock w)vnd vk)=(None,u) ->
forall sp fr rest,packed_walk u sp(fr::rest) ->exists node,has_word u(strlit "nd")node /\finish_data u fr node.
Proof.
intros(M & Ar & Lay & sp0 & frames0 & hp & Pk & Pool & Frames)En Ek Scan sp fr rest Pu.
destruct frames0 as[|fr0 rest0].
{ exfalso;pose proof Pk as(_ & _ & Top & _);cbn[parent_of]in Top.
pose proof Pu as(_ & _ & Tu & Lu);cbn[parent_of]in Tu;destruct Lu as(_ & Nz & _).
assert(Keep:FLOOKUP(locals u)top_key=FLOOKUP(locals(pre_scan(dec_clock w)vnd vk))top_key)
by exact(keeps_local_sound top_key(scan_choices,_)ltac:(vm_compute;reflexivity)None u Scan(or_introl eq_refl)).
unfold has_word in Top,Tu;rewrite Tu in Keep;unfold pre_scan,top_key in Keep;cbn[set_var set_locals locals]in Keep.
rewrite !FLOOKUP_UPDATE in Keep;cbn in Keep;change(FLOOKUP(locals w)(strlit "top")=Some(ValWord(n2w 0)))in Top;rewrite Top in Keep.
injection Keep as Eq;exact(Nz Eq). }
destruct Frames as((LowFr & Room & n & i & Inn & Bi & Ncell & Cur & Data) & Wait).
pose proof Pool as(Hp & _ & Graph & _);unfold heap_ptr_at in Hp.
pose proof Pk as(G & Low & Top & Links);cbn[parent_of]in Top.
assert(Top0:has_word(dec_clock w)top_key fr0)by exact Top.
pose proof(actual_frame_value _ _ fr0 8 n vnd Top0 Ncell En)as ->.
pose proof(proj1(Graph n Inn))as Tg;destruct(memory w n)as[tag]eqn:N;change(tag=trie_block_tag(kinds n))in Tg;subst tag.
assert(Ndw:has_word(set_var(strlit "nd")(ValWord n)(dec_clock w))(strlit "nd")n)
by(unfold has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Kv:vk=ValWord(trie_block_tag(kinds n)))by(apply(actual_frame_value _ _ n 0 _ _ Ndw);[rewrite(proj1 WORD_ADD_0);exact N|exact Ek]).
subst vk;set(en:=pre_scan(dec_clock w)(ValWord n)(ValWord(trie_block_tag(kinds n))))in Scan.
assert(K:has_word en top_key fr0 /\has_word en(strlit "nd")n /\has_word en(strlit "k")(trie_block_tag(kinds n)) /\has_word en(strlit "found")(n2w 0)).
{ unfold en,pre_scan,top_key,has_word;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto. }
destruct K as(T & Nd & Kind & Zero).
assert(Me:mapped en)by exact M.
assert(Pack:packed_walk en sp0(fr0::rest0))by(exact(conj G(conj Low(conj T Links)))).
destruct Ar as(hp' & fp & sp' & (H' & Fp & Sp') & Ord).
rewrite Hp in H';injection H' as <-;rewrite G in Sp';injection Sp' as <-.
pose proof Ord as(_ & Cap & _ & _ & _ & Al & _).
destruct(dv_scan_frame en u hp sp0 live kinds fr0 rest0 n i Me Pack Pool Cap Inn Nd Kind Zero Ncell Cur Bi Data Scan)as(Du & _).
destruct(dv_scan_pool en u hp sp0 live kinds fr0 rest0 Me Pack Pool Cap Scan)as(Su & Pu' & _).
destruct(scan_waiting_ancestors en u hp fp sp0 fr0 rest0 live kinds Me(conj Hp(conj Fp G))Ord Pack Lay Wait Scan)as(Au & Lu & _ & _).
pose proof Pu as(_ & _ & Tf & _);pose proof Su as(_ & _ & Tf0 & _);cbn[parent_of]in Tf,Tf0.
assert(fr=fr0)as ->by(unfold has_word in Tf,Tf0;rewrite Tf in Tf0;injection Tf0 as ->;reflexivity).
assert(Mu:mapped u)by exact(mapped_preserved _ _ _ _ Scan Me).
exists n;split.
- unfold has_word;rewrite(keeps_local_sound(strlit "nd")(scan_choices,en)ltac:(vm_compute;reflexivity)None u Scan(or_introl eq_refl));exact Nd.
- exact(dv_resume_frame u hp fp sp0 fr0 n live kinds Mu Au Ord Pu' Inn Lu Du).
Qed.
Local Example dwalk_sponge:call_global_check(strlit "keccak_st")(preserves_key(strlit "keccak_st")8)rlp_walk=true /\
call_global_check(strlit "keccak_pad")(preserves_key(strlit "keccak_pad")8)rlp_walk=true.
Proof. vm_compute;split;reflexivity. Qed.
Theorem dloop_inv_step {F}(w u:state 64 F) live kinds:dloop_inv w live kinds ->
child_run walk_loop w walk_loop u ->dloop_inv u live kinds.
Proof.
intros(M & Ar & Lay & sp & frames & hp & Pk & Pool & Frames)Edge.
destruct(walk_backedge w u Edge)as(_ & _ & Run).
assert(Md:mapped(dec_clock w))by exact M.
destruct frames as[|fr rest].
{ exfalso;destruct(walk_backedge w u Edge)as((g & Eg & Ng) & _ & _);pose proof Pk as(_ & _ & Top & _);cbn[parent_of]in Top.
unfold stack_guard,run_guard in Eg;cbn[eval]in Eg;unfold has_word,top_key in Top;rewrite Top in Eg.
vm_compute in Eg;injection Eg as <-;apply Ng;reflexivity. }
destruct(dv_encoding_row(dec_clock w)u hp sp fr rest live kinds Md Ar Pk Pool Frames Lay Run)
as(frames' & ptr & next & Pk' & Pool' & Frames').
destruct dwalk_sponge as(Cs & Cp).
split;[exact(mapped_preserved _ _ _ _ Run Md)|split;[exact(walk_keeps_arenas(dec_clock w)u None Md Ar Run Logic.I)|]].
split;[unfold keccak_scratch_layout in *;
rewrite(full_globals_sound _ _(preserves_key_sound(strlit "keccak_st")8)rlp_walk Cs(dec_clock w)u _(proj1 Md)Run),
(full_globals_sound _ _(preserves_key_sound(strlit "keccak_pad")8)rlp_walk Cp(dec_clock w)u _(proj1 Md)Run);exact Lay|].
exists ptr,frames',next;exact(conj Pk'(conj Pool' Frames')).
Qed.
Theorem first_head_dv {F}(start s:state 64 F):code start=guest_table ->
reached Qz1e.entry_call start fill_loop_tail s ->
exists x,reached Qz1e.entry_call start FB x /\reached FB x walk_loop s /\
(typed_fill_entry x ->exists h live kinds,loop_inv s h live kinds) /\
(forall hp live kinds node,dv_root x hp live kinds node ->dloop_inv s live kinds).
Proof.
intros C R.
destruct first_checks as(B1 & B2 & B3 & B4 & B5 & B6 & B7 & _);destruct first_sites as(_ & S2 & S3 & S4 & S5 & S6 & S7 & S8 & _).
pose proof B6 as(Dc0 & _);pose proof B7 as(DcF & _).
(* top := fr *)
destruct(back_step _ _ start _ _ B1 C R ltac:(vm_compute;reflexivity))as(p2 & x2 & R2 & E2 & M2).
pose proof(pin _ _ _ _ _ C S2 R2 M2)as ->;pose proof E2 as E2c;rewrite top_eq in E2;inversion E2 as[? ? ? ? ? vt Et _| | | | | | | | |];subst.
(* begin call *)
destruct(back_step _ _ start _ _ B2 C R2 ltac:(vm_compute;reflexivity))as(p3 & x3 & R3 & E3 & M3).
pose proof(pin _ _ _ _ _ C S3 R3 M3)as ->;pose proof E3 as E3c;rewrite rb3_eq in E3;inversion E3 as[| |? ? ? ? Ebeg| | | | | | |];subst.
(* stores *)
destruct(back_step _ _ start _ _ B3 C R3 ltac:(vm_compute;reflexivity))as(p4 & x4 & R4 & E4 & M4).
pose proof(pin _ _ _ _ _ C S4 R4 M4)as ->;pose proof E4 as E4c;rewrite rb2_eq in E4;inversion E4 as[| |? ? ? ? E16| | | | | | |];subst.
destruct(back_step _ _ start _ _ B4 C R4 ltac:(vm_compute;reflexivity))as(p5 & x5 & R5 & E5 & M5).
pose proof(pin _ _ _ _ _ C S5 R5 M5)as ->;pose proof E5 as E5c;rewrite rb1_eq in E5;inversion E5 as[| |? ? ? ? E8| | | | | | |];subst.
destruct(back_step _ _ start _ _ B5 C R5 ltac:(vm_compute;reflexivity))as(p6 & x6 & R6 & E6 & M6).
pose proof(pin _ _ _ _ _ C S6 R6 M6)as ->;pose proof E6 as E6c;rewrite rb_eq in E6;inversion E6 as[| |? ? ? ? E0| | | | | | |];subst.
(* fr := scratch_alloc(48) *)
destruct(back_step _ _ start _ _ B6 C R6 ltac:(vm_compute;reflexivity))as(p7 & x7 & R7 & E7 & M7).
pose proof(pin _ _ _ _ _ C S7 R7 M7)as ->;pose proof E7 as E7c;rewrite frdec_eq in E7.
inversion E7 as[| | | | |? ? ? ? ? ? ? ? ? EnB| | | |? ? ? ? ? ? ? ? ? va za EnA EvA ShA RtA];subst.
{ exfalso;pose proof(marked_call_origin gR0(fun _=>false)Dc0 _ _ _ _ _ _(Qze1.path_code _ _ C _ _ R7)EnB ltac:(vm_compute;reflexivity))as Bad;discriminate Bad. }
(* mark := scratch_mark() *)
destruct(back_step _ _ start _ _ B7 C R7 ltac:(vm_compute;reflexivity))as(p8 & x8 & R8 & E8' & M8).
pose proof(pin _ _ _ _ _ C S8 R8 M8)as ->;pose proof E8' as E8c;rewrite fb_eq in E8'.
inversion E8' as[| | | | |? ? ? ? ? ? ? ? ? EnB| | | |? ? ? ? ? ? ? ? ? vm zm EnM EvM ShM RtM];subst.
{ exfalso;pose proof(marked_call_origin gFr(fun _=>false)DcF _ _ _ _ _ _(Qze1.path_code _ _ C _ _ R8)EnB ltac:(vm_compute;reflexivity))as Bad;discriminate Bad. }
assert(At0:reached FB x8 walk_loop(set_var(strlit "top")vt x2)).
{ eapply reached_child;[|apply seq_left_run].
eapply reached_child;[|exact E2c].
eapply reached_child;[|exact E3c].
eapply reached_child;[|exact E4c].
eapply reached_child;[|exact E5c].
eapply reached_child;[|exact E6c].
eapply reached_child;[|exact E7c].
eapply reached_child;[apply reached_root|exact E8c]. }
exists x8;split;[exact R8|split;[exact At0|split]].
{ intro Entry.
destruct Entry as(h & node & M & Arena & Node & (hp & live & kinds & Pool & Typed & In) & Lay).
pose proof(proj1 M)as Cx;pose proof Arena as(orig & fp & sp & (Hp & Fp & Sp) & _ & Fit & Low & Order & High & Alh & _).
pose proof Pool as(out & dst & sec & HpP & _ & _ & _ & Work & _ & _ & _ & Blocks & Graph & _).
rewrite HpP in Hp;injection Hp as <-.
assert(Floor:w2n sponge_frontier<=w2n h)by(unfold key_workspace_end in Work;pose proof(N.le_max_l(w2n sponge_frontier)(w2n out+40));lia).
assert(Floor':w2n sponge_frontier<=w2n hp)by(pose proof Pool as(_ & _ & _ & _ & _ & _ & Rm & _);lia).
pose proof(indexed_node_begin _ h hp live kinds node M Pool Typed In Floor Fit Lay)as Input.
pose proof(proj1(Graph node In))as Tag;destruct(memory x8 node)as[tg]eqn:Mem0;change(tg=trie_block_tag(kinds node))in Tag;subst tg.
(* mark *)
pose proof EnM as(vsm & Avm & Lm & _);cbn[extra.OPT_MMAP]in Avm;injection Avm;intros;subst.
rewrite Cx in Lm;destruct(mark_result _ _ _ x8 zm sp vm Lm Sp EvM)as[-> ->].
(* alloc *)
pose proof EnA as(vsa & Ava & La & _);cbn[extra.OPT_MMAP eval]in Ava;injection Ava;intros;subst.
lazymatch type of La with lookup_code(code ?st)_ _=_=>assert(Cst:code st=guest_table)by exact Cx end.
unfold lookup_code in La;rewrite Cst,scratch_lookup_sized in La;destruct(_ && _)%bool in La;[injection La as <- <- RtE|discriminate La].
pose proof(evaluate_code_invariant _ _ _ _ EvA)as Cz;pose proof(proj1(evaluate_invariants _ _ _ _ EvA))as Dom.
lazymatch type of EvA with evaluate(_,?st)=_=>assert(Az:guest_arenas za)by(exact(scratch_preserves_arenas st za(n2w 48)va Arena Cx eq_refl EvA))end.
pose proof(evaluate_invariants _ _ _ _ EvA)as(_ & _ & Be & _).
apply(scratch_sized_return(n2w 48)_ _ _)in EvA;[|exact Cx|reflexivity].
destruct EvA as(p0 & low & Gp & Gf & Above & Room & -> & MemA & Gl).
change(FLOOKUP(globals x8)(strlit "scratch_ptr")=Some(ValWord p0))in Gp;rewrite Sp in Gp;injection Gp as <-.
change(FLOOKUP(globals x8)(strlit "frame_mem_ptr")=Some(ValWord low))in Gf;rewrite Fp in Gf;injection Gf as <-.
set(q:=scratch_base(n2w 48)sp)in *;specialize(Room Order);change(w2n q+48<=w2n sp)in Room.
lazymatch type of E0 with evaluate(_,?st)=_=>set(entry:=st)in * end.
assert(Q:has_word entry(strlit "fr")q /\has_word entry(strlit "node")node).
{ unfold entry,has_word;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto. }
assert(Sq:FLOOKUP(globals entry)(strlit "scratch_ptr")=Some(ValWord q)).
{ change(FLOOKUP(globals za)(strlit "scratch_ptr")=Some(ValWord q));rewrite Gl,FLOOKUP_UPDATE;reflexivity. }
assert(H0:FLOOKUP(globals entry)(strlit "heap_ptr")=Some(ValWord hp)).
{ change(FLOOKUP(globals za)(strlit "heap_ptr")=Some(ValWord hp));rewrite Gl,FLOOKUP_UPDATE;exact HpP. }
assert(Me:mapped entry)by(split;[exact(eq_trans Cz Cx)|exact(eq_trans Dom(proj2 M))]).
assert(Ie:begin_input entry node hp).
{ apply(begin_input_frame x8 entry node hp Input Dom Be).
- intros key [<-|[<-|[]]];change(globals entry)with(globals za);rewrite Gl,FLOOKUP_UPDATE;reflexivity.
- intros a _;exact(f_equal(fun m=>m a)MemA). }
assert(Ae:guest_arenas entry)by exact Az;pose proof Ae as(hp' & fp' & sp' & (Ap & Af & As) & Ordered).
rewrite H0 in Ap;injection Ap as <-;rewrite Sq in As;injection As as <-.
assert(TagE:memory entry node=Word(trie_block_tag(kinds node)))by(change(memory za node=Word(trie_block_tag(kinds node)));rewrite MemA;exact Mem0).
(* root setup *)
assert(Setup:evaluate(root_setup,entry)=(None,x2)).
{ rewrite setup_eq;exact(Qz625.normal_sequence _ _ _ _ _ E0(Qz625.normal_sequence _ _ _ _ _ E8
(Qz625.normal_sequence _ _ _ _ _ E16 Ebeg))). }
pose proof Ordered as(_ & Fit' & Low' & _).
destruct(packed_root_entry entry x2 q node hp(proj1 Me)(proj1 Q)(proj2 Q)Sq H0 ltac:(change(w2n heap_limit)with scratchStart;exact Fit')
ltac:(lia)ltac:(change scratchEnd with 2965299200 in High;change scratchEnd with 2965299200;lia)Setup)as(Stack & Child & LocalFr).
cbn[eval]in Et;rewrite LocalFr in Et;injection Et as <-.
destruct(root_header_resumable entry x2 q node hp fp' live kinds Me(conj H0(conj Af Sq))Ordered(proj1 Q)(proj2 Q)
ltac:(change scratchEnd with 2965299200 in High;change scratchEnd with 2965299200;lia)Ie Blocks In TagE Floor' Setup)as(next & Next & Grow & Data).
set(head:=set_var(strlit "top")(ValWord q)x2).
assert(Cur:memory head(q+n2w 16)%w=Word(n2w 0)).
{ exact(root_setup_cursor entry x2 q node hp(proj1 Me)(proj1 Q)(proj2 Q)H0 ltac:(change(w2n heap_limit)with scratchStart;exact Fit')
ltac:(change(w2n heap_limit)with scratchStart;lia)ltac:(change scratchEnd with 2965299200 in High;change(dimword 64)with 18446744073709551616;lia)Setup). }
assert(Old:forall a,w2n a+8<=w2n hp ->memory head a=memory x8 a).
{ intros a A;change(memory x2 a=memory x8 a).
rewrite(root_setup_preserves_older entry x2 q node hp(proj1 Me)(proj1 Q)(proj2 Q)H0 ltac:(change(w2n heap_limit)with scratchStart;exact Fit')
ltac:(change scratchStart with 2952790016 in *;lia)ltac:(change scratchEnd with 2965299200 in High;change(dimword 64)with 18446744073709551616;lia)Setup a A).
change(memory za a=memory x8 a);rewrite MemA;reflexivity. }
assert(Ah:guest_arenas head)by exact(root_setup_keeps_arenas entry x2 None Me Ae Setup Logic.I).
(* the local reach from the fill entry to the loop head *)
assert(At:reached FB x8 fill_encoding_loop head).
{ rewrite loop_eq.
eapply reached_child;[|apply seq_left_run].
change fill_loop_tail with fill_loop_tail.
eapply reached_child;[|exact E2c].
eapply reached_child;[|exact E3c].
eapply reached_child;[|exact E4c].
eapply reached_child;[|exact E5c].
eapply reached_child;[|exact E6c].
eapply reached_child;[|exact E7c].
eapply reached_child;[apply reached_root|exact E8c]. }
destruct(frame_indexed_pool x8 head h hp next live kinds Pool Typed Alh(proj1 Grow)Next
(fun k K=>reached_fill_workspace x8 head _ k Cx At K)
(reached_domain _ _ _ _ At)(Qz7ca.reached_byte_order _ _ _ _ At)Old)as(PH & DH).
assert(Frames:indexed_walk_frames head[q]next live kinds).
{ pose proof Stack as(_ & Lo & _ & _ & _ & _ & End);change(w2n q+48<=scratchEnd)in End.
split;[|intros pp I;contradiction];split;[exact Lo|split;[unfold scratchEnd in End;change(dimword 64)with 18446744073709551616;lia|]].
exists node,0;split;[exact In|split;[lia|split;[exact Child|split;[exact Cur|unfold indexed_frame_data in *;destruct(kinds node);exact Data]]]]. }
exists h,live,kinds;split;[exact(mapped_preserved _ _ _ _ Setup Me)|split;[exact Ah|split;[exact(reached_fill_sponge x8 head _ Cx At Lay)|]]].
exists q,[q],next;exact(conj Stack(conj PH(conj DH Frames))).
}
intros hp live kinds node WR.
destruct WR as(M & Arena & Node & Pool & In & NonHash & Lay).
pose proof(proj1 M)as Cx;pose proof Arena as(orig & fp & sp & (Hp & Fp & Sp) & _ & Fit & Low & Order & High & Alh & _).
pose proof Pool as(HpP & Blocks & Graph & Floor & _);unfold heap_ptr_at in HpP.
rewrite HpP in Hp;injection Hp as <-.
assert(Floor':w2n sponge_frontier<=w2n hp)by(pose proof(Floor node In);pose proof(proj1 Blocks node In);lia).
pose proof(dv_pool_begin _ hp live kinds node M Pool Fit In NonHash Lay)as Input.
pose proof(proj1(Graph node In))as Tag;destruct(memory x8 node)as[tg]eqn:Mem0;change(tg=trie_block_tag(kinds node))in Tag;subst tg;clear NonHash.
(* mark *)
pose proof EnM as(vsm & Avm & Lm & _);cbn[extra.OPT_MMAP]in Avm;injection Avm;intros;subst.
rewrite Cx in Lm;destruct(mark_result _ _ _ x8 zm sp vm Lm Sp EvM)as[-> ->].
(* alloc *)
pose proof EnA as(vsa & Ava & La & _);cbn[extra.OPT_MMAP eval]in Ava;injection Ava;intros;subst.
lazymatch type of La with lookup_code(code ?st)_ _=_=>assert(Cst:code st=guest_table)by exact Cx end.
unfold lookup_code in La;rewrite Cst,scratch_lookup_sized in La;destruct(_ && _)%bool in La;[injection La as <- <- RtE|discriminate La].
pose proof(evaluate_code_invariant _ _ _ _ EvA)as Cz;pose proof(proj1(evaluate_invariants _ _ _ _ EvA))as Dom.
lazymatch type of EvA with evaluate(_,?st)=_=>assert(Az:guest_arenas za)by(exact(scratch_preserves_arenas st za(n2w 48)va Arena Cx eq_refl EvA))end.
pose proof(evaluate_invariants _ _ _ _ EvA)as(_ & _ & Be & _).
apply(scratch_sized_return(n2w 48)_ _ _)in EvA;[|exact Cx|reflexivity].
destruct EvA as(p0 & low & Gp & Gf & Above & Room & -> & MemA & Gl).
change(FLOOKUP(globals x8)(strlit "scratch_ptr")=Some(ValWord p0))in Gp;rewrite Sp in Gp;injection Gp as <-.
change(FLOOKUP(globals x8)(strlit "frame_mem_ptr")=Some(ValWord low))in Gf;rewrite Fp in Gf;injection Gf as <-.
set(q:=scratch_base(n2w 48)sp)in *;specialize(Room Order);change(w2n q+48<=w2n sp)in Room.
lazymatch type of E0 with evaluate(_,?st)=_=>set(entry:=st)in * end.
assert(Q:has_word entry(strlit "fr")q /\has_word entry(strlit "node")node).
{ unfold entry,has_word;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto. }
assert(Sq:FLOOKUP(globals entry)(strlit "scratch_ptr")=Some(ValWord q)).
{ change(FLOOKUP(globals za)(strlit "scratch_ptr")=Some(ValWord q));rewrite Gl,FLOOKUP_UPDATE;reflexivity. }
assert(H0:FLOOKUP(globals entry)(strlit "heap_ptr")=Some(ValWord hp)).
{ change(FLOOKUP(globals za)(strlit "heap_ptr")=Some(ValWord hp));rewrite Gl,FLOOKUP_UPDATE;exact HpP. }
assert(Me:mapped entry)by(split;[exact(eq_trans Cz Cx)|exact(eq_trans Dom(proj2 M))]).
assert(Ie:begin_input entry node hp).
{ apply(begin_input_frame x8 entry node hp Input Dom Be).
- intros key [<-|[<-|[]]];change(globals entry)with(globals za);rewrite Gl,FLOOKUP_UPDATE;reflexivity.
- intros a _;exact(f_equal(fun m=>m a)MemA). }
assert(Ae:guest_arenas entry)by exact Az;pose proof Ae as(hp' & fp' & sp' & (Ap & Af & As) & Ordered).
rewrite H0 in Ap;injection Ap as <-;rewrite Sq in As;injection As as <-.
assert(TagE:memory entry node=Word(trie_block_tag(kinds node)))by(change(memory za node=Word(trie_block_tag(kinds node)));rewrite MemA;exact Mem0).
(* root setup *)
assert(Setup:evaluate(root_setup,entry)=(None,x2)).
{ rewrite setup_eq;exact(Qz625.normal_sequence _ _ _ _ _ E0(Qz625.normal_sequence _ _ _ _ _ E8
(Qz625.normal_sequence _ _ _ _ _ E16 Ebeg))). }
pose proof Ordered as(_ & Fit' & Low' & _).
destruct(packed_root_entry entry x2 q node hp(proj1 Me)(proj1 Q)(proj2 Q)Sq H0 ltac:(change(w2n heap_limit)with scratchStart;exact Fit')
ltac:(lia)ltac:(change scratchEnd with 2965299200 in High;change scratchEnd with 2965299200;lia)Setup)as(Stack & Child & LocalFr).
cbn[eval]in Et;rewrite LocalFr in Et;injection Et as <-.
destruct(root_header_resumable entry x2 q node hp fp' live kinds Me(conj H0(conj Af Sq))Ordered(proj1 Q)(proj2 Q)
ltac:(change scratchEnd with 2965299200 in High;change scratchEnd with 2965299200;lia)Ie Blocks In TagE Floor' Setup)as(next & Next & Grow & Data).
set(head:=set_var(strlit "top")(ValWord q)x2).
assert(Cur:memory head(q+n2w 16)%w=Word(n2w 0)).
{ exact(root_setup_cursor entry x2 q node hp(proj1 Me)(proj1 Q)(proj2 Q)H0 ltac:(change(w2n heap_limit)with scratchStart;exact Fit')
ltac:(change(w2n heap_limit)with scratchStart;lia)ltac:(change scratchEnd with 2965299200 in High;change(dimword 64)with 18446744073709551616;lia)Setup). }
assert(Old:forall a,w2n a+8<=w2n hp ->memory head a=memory x8 a).
{ intros a A;change(memory x2 a=memory x8 a).
rewrite(root_setup_preserves_older entry x2 q node hp(proj1 Me)(proj1 Q)(proj2 Q)H0 ltac:(change(w2n heap_limit)with scratchStart;exact Fit')
ltac:(change scratchStart with 2952790016 in *;lia)ltac:(change scratchEnd with 2965299200 in High;change(dimword 64)with 18446744073709551616;lia)Setup a A).
change(memory za a=memory x8 a);rewrite MemA;reflexivity. }
assert(Ah:guest_arenas head)by exact(root_setup_keeps_arenas entry x2 None Me Ae Setup Logic.I).
(* the local reach from the fill entry to the loop head *)
assert(At:reached FB x8 fill_encoding_loop head).
{ rewrite loop_eq.
eapply reached_child;[|apply seq_left_run].
change fill_loop_tail with fill_loop_tail.
eapply reached_child;[|exact E2c].
eapply reached_child;[|exact E3c].
eapply reached_child;[|exact E4c].
eapply reached_child;[|exact E5c].
eapply reached_child;[|exact E6c].
eapply reached_child;[|exact E7c].
eapply reached_child;[apply reached_root|exact E8c]. }
pose proof(dv_pool_frame x8 head hp next live kinds Pool(proj1 Grow)Next Old)as PH.
assert(Frames:indexed_walk_frames head[q]next live kinds).
{ pose proof Stack as(_ & Lo & _ & _ & _ & _ & End);change(w2n q+48<=scratchEnd)in End.
split;[|intros pp I;contradiction];split;[exact Lo|split;[unfold scratchEnd in End;change(dimword 64)with 18446744073709551616;lia|]].
exists node,0;split;[exact In|split;[lia|split;[exact Child|split;[exact Cur|unfold indexed_frame_data in *;destruct(kinds node);exact Data]]]]. }
split;[exact(mapped_preserved _ _ _ _ Setup Me)|split;[exact Ah|split;[exact(reached_fill_sponge x8 head _ Cx At Lay)|]]].
exists q,[q],next;exact(conj Stack(conj PH Frames)).
Qed.
Theorem head_classes_dv {F}(start:state 64 F):code start=guest_table ->
forall w,reached Qz1e.entry_call start walk_loop w ->
exists x,reached Qz1e.entry_call start FB x /\reached FB x walk_loop w /\
(typed_fill_entry x ->exists h live kinds,loop_inv w h live kinds) /\
(forall hp live kinds node,dv_root x hp live kinds node ->dloop_inv w live kinds).
Proof.
intros C w R;remember walk_loop as l eqn:L in R.
induction R as[|p s q u Prev IH Edge];[unfold walk_loop in L;discriminate L|subst q].
destruct(classical_dec(p=walk_loop))as[->|Other].
- destruct(IH eq_refl)as(x & Rx & Lx & Ty & Wi);exists x;split;[exact Rx|split;[exact(reached_child _ _ _ _ _ _ Lx Edge)|split]].
+ intro T;destruct(Ty T)as(h & live & kinds & I);exists h,live,kinds;exact(loop_inv_step s u h live kinds I Edge).
+ intros hp live kinds node WR;exact(dloop_inv_step s u live kinds(Wi hp live kinds node WR)Edge).
- destruct(first_edge start s u p C Other Prev Edge)as(-> & ->);exact(first_head_dv start s C Prev).
Qed.
(* An installed disjoint-value root: the root node bound with a nonzero tag, inside the pool. *)
Definition installed_dv_root {F}(x:state 64 F):=exists node hp live kinds,has_word x(strlit "node")node /\
memory x node<>panSem.Word(n2w 0) /\dv_pool x hp live kinds /\live node.
Theorem measured_from_dv_roots {F}(start:state 64 F):code start=guest_table ->fill_setup_all start ->
(forall x,reached Qz1e.entry_call start FB x ->typed_root_entry x \/witness_fill_entry x \/installed_dv_root x) ->
measured_finish_sites Qz1e.entry_call start.
Proof.
intros C Setup Cl u sp fr rest R Pk t Run.
destruct(choice_path start u C R)as(w & vnd & vk & Rw & En & Ek & Sc & Path).
destruct(head_classes_dv start C w Rw)as(x & Rx & Lx & Ty & Wi).
destruct(Setup x Rx)as(M & Ar & Lay).
destruct(Cl x Rx)as[(h & node & Nd & T)|[Wt|(node & hp & live & kinds & Nd & Tag & P & In)]].
- destruct(Ty(ex_intro _ h(ex_intro _ node(conj M(conj Ar(conj Nd(conj T Lay)))))))as(h' & live & kinds & I).
destruct(chain_finish_data w u h' live kinds vnd vk I En Ek Sc sp fr rest Pk)as(node' & Nd' & D).
exists node';split;[exact Nd'|exact D].
- destruct(Wt u sp fr rest(Path FB x Lx)Pk t Run)as(node & Nd & D);exists node;split;[exact Nd|exact D].
- pose proof(Wi hp live kinds node(conj M(conj Ar(conj Nd(conj P(conj In(conj Tag Lay)))))))as I.
destruct(dchain_finish_data w u live kinds vnd vk I En Ek Sc sp fr rest Pk)as(node' & Nd' & D).
exists node';split;[exact Nd'|exact D].
Qed.
(* The old witness split is a sufficient case. *)


Lemma dv_pool_state_frame {F}(a b:state 64 F) hp live kinds:state_frame a=state_frame b ->dv_pool a hp live kinds ->dv_pool b hp live kinds.
Proof.
intros E P;assert(Mem:memory a=memory b)by exact(f_equal memory E);assert(Gl:globals a=globals b)by exact(f_equal globals E).
unfold dv_pool,heap_ptr_at,witness_edges,slot_at in *;rewrite <-Mem,<-Gl;exact P.
Qed.
End Qz19e8.

Module Qz19e9.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Parameters.
Import Qz1e Qz81 Qz18 Qz3 Qz5 Qz23 Qz6f8 Qz8ad Qz5f7 Qz318 Qz459 Qz1d6 Qz454 Qz76 Qz44d Qz450 Qz453 Qz63 Qz19d9 Qz19e0 Qz19e1 Qz854 Qz2b1 Qz723 Qzc7 Qz80 Qz2d8 Qz1ee Qz7b.
Open Scope N_scope.
Theorem paired_fill_entry_arenas {F}(start:state 64 F):
mapped start ->base_addr start=n2w sourceBase ->checked_live_saved_pairs start ->fill_entry_arenas start.
Proof.
intros M B P u At.
destruct(checked_pair_order _ M B (live_saved_pairs_sound _ (proj1 M) P)) as [Prior Saved].
exact(consumer_arenas start u (function_body guestFn__node_rlp_fill) 0 M B Prior Saved eq_refl At (N.le_0_l _)).
Qed.

Import Qz2d7.
Local Opaque trie_ops_table guest_table panSem.evaluate normal_lookup.
Local Lemma scratch_fill_fits_unit: scratch_fill_cost<=unit_fill_price.
Proof. vm_compute;discriminate. Qed.

Theorem measured_walk_unit_root {F}(start:state 64 F):
mapped start ->base_addr start=n2w sourceBase ->checked_live_saved_pairs start ->
measured_finish_sites Qz1e.entry_call start ->
reached_budget Qz1e.entry_call start(function_body guestFn_mpt_root)unit_root_price.
Proof.
intros M B P Measured;set(root:=Qz1e.entry_call).
pose proof(installed_packed_walk start M (paired_fill_entry_arenas start M B P)
(measured_finish_preserves root start M Measured)) as Walk.
pose proof(scratch_fill_routine root start Walk) as Fill.
assert(Unit:reached_budget root start(function_body guestFn__node_rlp_fill)unit_fill_price).
{ intros s r t k At Map Run Fin Work.
exact(N.le_trans _ _ _ (Fill s r t k At Map Run Fin Work) scratch_fill_fits_unit). }
pose proof(reached_put root start trie_ops_table _ _ _ _ unit_fill_price (trie_base_env root start) decl_node_rlp_fill Unit) as Seed.
pose proof(fold_property add_counted_call (fun m=>reached_env root start(normal_lookup m))
(add_counted_reached root start) trie_wrappers _ Seed) as Env.
exact(Env _ _ _ _ _ declmpt_root unit_root_checked).
Qed.
End Qz19e9.

Module Qz19ea.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz19e4 Qz144a Qz19e5 Qz19e1 Qz1e Qz81 Qz31e Qz1010 Qz3 Qz5 Qz1 Qz54 Qz18 Qz450 Qz23 Qz6f8 Qz8ad Qz5d5.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import Qz1446 Qz1028 Qz19e6 Qz1029 Qz19e8.
Definition state_root_disjoint_pools {F}(start:state 64 F):=forall node h en site caller args,
reached Qz1e.entry_call start(function_body guestFn_compute_state_root)en ->
lreach(function_body guestFn_compute_state_root)en site caller ->calls_here site(strlit "mpt_root")args ->
((args=[Var Local(strlit "mpt");Var Local(strlit "root")] /\has_word caller(strlit "mpt")h) \/
(args=[Var Local(strlit "state_mpt");Var Local(strlit "out")] /\has_word caller(strlit "state_mpt")h)) ->
memory caller h=panSem.Word node ->node<>n2w 0 ->memory caller node<>panSem.Word(n2w 0) ->
memory caller(node+n2w 8)%w=panSem.Word(n2w 0) ->memory caller(node+n2w 24)%w=panSem.Word(n2w 0) ->
exists hp live kinds,dv_pool caller hp live kinds /\live node.




Import Base.
Import panSem panProps.
Import ffi.
Import Ast GasLimit.
Import Challenge NatE Observations SourceSemantics SubmissionModel.
Import Submission.
Import Qz84c Qz3 Qz1f0 Qz450 Qz23 Qz3e1 Qz8ad Qz18 Qz1f1 Qz81 Qz1f7 Qz8a8 Qz8a7 Qz5 Qzef5 Qz14ef Qz1e Qz208 Qz85b Qz854.

Open Scope N_scope.

Import Qz19e9.
Import Qz144a.
End Qz19ea.

Module Qz19eb.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qz1268 Qz1269 Qz3b7 Qz1010 Qzc14 Qz3 Qz5 Qz81 Qze1 Qz3ab.

Open Scope N_scope.
Local Opaque evaluate guest_table.
Local Abbreviation replay_body:=(function_body guestFn_compute_state_root).

Definition replay_value_encoding(p:prog 64):=
invokes_name(strlit "u256_to_be_min")p || invokes_name(strlit "rlp_encode_bytes")p.

Definition replay_copy_encoding:=invokes_name(strlit "memcpy").

Definition replay_account_encoding key(p:prog 64):=
match p with
| DecCall _ _ name [_;_;_;_;Var Local output] _=>
bool_decide(name=strlit "encode_account") && bool_decide(output=key)
| _=>false
end.

Local Lemma replay_output_allocations {F}(en:state 64 F) floor key span p s:
code en=guest_table ->allocated_through floor(globals en) ->
lreach replay_body en p s ->
match p with
| DecCall k _ f args _=>k=key ->is_fixed_alloc span f args=true ->
allocated_through floor(globals s)
| _=>True
end.
Proof.
intros Code Alloc Site;destruct p;try exact Logic.I.
intros _ Fixed;apply andb_true_iff in Fixed as(Name & _).
apply bool_decide_spec in Name;subst m0.
refine(replay_heap_floor_at_destination en s floor _ Code Alloc(lreach_reached _ _ _ _ Site) _).
vm_compute;reflexivity.
Qed.

Theorem replay_output_slot {F}(en s:state 64 F) key span floor p target:
code en=guest_table ->allocated_through floor(globals en) ->
keeps_local key replay_body=true ->
retains_allocated_buffer key span target false replay_body=true ->
lreach replay_body en p s ->target p=true ->
placed_lexical_buffer s key span floor.
Proof.
intros Code Alloc Keep Check Site Mark.
exact(lexical_allocated_buffer replay_body en key span floor target p s Code Keep Check
(fun p0 s0 At=>replay_output_allocations en floor key span p0 s0 Code Alloc At)Site Mark).
Qed.

Theorem replay_value_buffer {F}(en s:state 64 F) floor p:
code en=guest_table ->allocated_through floor(globals en) ->
lreach replay_body en p s ->replay_value_encoding p=true ->
placed_lexical_buffer s(strlit "vbuf")96 floor.
Proof.
intros Code Alloc At Site.
exact(replay_output_slot en s (strlit "vbuf")96 floor p replay_value_encoding Code Alloc
ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) At Site).
Qed.

Theorem replay_copy_buffer {F}(en s:state 64 F) floor p:
code en=guest_table ->allocated_through floor(globals en) ->
lreach replay_body en p s ->replay_copy_encoding p=true ->
placed_lexical_buffer s(strlit "enc")40 floor.
Proof.
intros Code Alloc At Site.
exact(replay_output_slot en s (strlit "enc")40 floor p replay_copy_encoding Code Alloc
ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) At Site).
Qed.

Theorem replay_account_buffer {F}(en s:state 64 F) floor p key:
code en=guest_table ->allocated_through floor(globals en) ->
lreach replay_body en p s ->(key=strlit "enc" \/key=strlit "enc2") ->
replay_account_encoding key p=true ->
placed_lexical_buffer s key 128 floor.
Proof.
intros Code Alloc At [First|Second] Site;subst key.
- exact(replay_output_slot en s (strlit "enc") 128 floor p (replay_account_encoding(strlit "enc")) Code Alloc
ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) At Site).
- exact(replay_output_slot en s (strlit "enc2") 128 floor p (replay_account_encoding(strlit "enc2")) Code Alloc
ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) At Site).
Qed.
End Qz19eb.

Module Qz19ec.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qz101e Qz3ae Qz123d Qz3 Qz1 Qz318 Qzc14 Qz319 Qz2db Qz3ad Qz1268 Qz3b7 Qz5be Qz7c1 Qz31e Qz81 Qz3ab Qz19eb Qz5 Qz1010 Qz4f.

Open Scope N_scope.
Local Opaque evaluate guest_table.
Local Abbreviation block_body:=(function_body guestFn_execute_block).
Local Abbreviation replay_body:=(function_body guestFn_compute_state_root).



Local Definition block_root_allocation (p:prog 64):=
match p with DecCall k _ f args _=>bool_decide(k=strlit "root") && is_fixed_alloc 32 f args|_=>false end.







Local Example replay_output_decl:
FLOOKUP guest_table(strlit "compute_state_root")=
Some([(strlit "out",One)],(replay_body,One)).
Proof. vm_compute;reflexivity. Qed.




Local Definition storage_root_output(p:prog 64):=
match p with
| panLang.Call _ f [Var Local k;Var Local dst]
| DecCall _ _ f [Var Local k;Var Local dst] _=>
bool_decide(f=strlit "mpt_root") && bool_decide(k=strlit "mpt") && bool_decide(dst=strlit "root")
| _=>false
end.

Local Example root_output_routes:
keeps_local(strlit "root")replay_body=true /\
retains_allocated_buffer(strlit "root")32 storage_root_output false replay_body=true /\
keeps_local(strlit "out")replay_body && nobind(strlit "out")replay_body=true.
Proof. vm_compute;repeat split;reflexivity. Qed.

Theorem replay_root_buffer {F}(en caller:state 64 F) floor p args:
code en=guest_table ->allocated_through floor(globals en) ->
placed_lexical_buffer en(strlit "out")32 floor ->
lreach replay_body en p caller ->calls_here p(strlit "mpt_root")args ->
exists out expr,List.nth_error args 1=Some expr /\eval caller expr=Some(ValWord out) /\
floor<=w2n out /\w2n out+32<=w2n heap_limit.
Proof.
intros Code Alloc External At Here.
destruct root_output_routes as(Keep & Track & Output).
pose proof(allcalls_reach _ _ _ _ _ _ At Here)as Shape.
change(In args [[Var Local(strlit "mpt");Var Local(strlit "root")];
[Var Local(strlit "state_mpt");Var Local(strlit "out")]])in Shape.
destruct Shape as[<-|[<-|[]]].
- assert(Mark:storage_root_output p=true).
{ unfold storage_root_output;destruct p;cbn[calls_here]in Here;try contradiction;
destruct Here as[Name Arguments];subst;reflexivity. }
destruct(replay_output_slot en caller (strlit "root")32 floor p storage_root_output
Code Alloc Keep Track At Mark)as(out & Val & Low & High).
exists out,(Var Local(strlit "root"));auto.
- destruct External as(out & Val & Low & High).
assert(OutWord:has_word caller(strlit "out")out).
{ unfold has_word;rewrite(lreach_lkeep _ _ _ _ _ Output At);exact Val. }
exists out,(Var Local(strlit "out"));auto.
Qed.
End Qz19ec.

Module Qz19ed.
Import Base.
Import words.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Qz54 Qz82 Qz55 Qz56 Qz81 Qz3 Qz5.
Open Scope N_scope.
Import Qze1.
Import Qz64e.
Import Qz64f Qz31e Qz1010.
Import string.
Import Ast.
Import Qz1454 Qz1453 Qze0 Qz144e Qzc5b Qz144d Qzcb8 Qz144c Qz8c.
Theorem lexical_prefix_state_frame {F} root(start:state 64 F)(P:state 64 F->Prop) special mark allow q u p s:
code start=guest_table ->(forall p,special p=true ->lexical_frame root start P p) ->lexical_frame_calls root start P allow ->
caller_path mark q u p s ->contextual_prefix_check special mark allow p=true ->
lreach root start p s ->P(state_frame s) ->P(state_frame u).
Proof.
intros C Special Calls Trail;induction Trail;intros Check At Held;[exact Held| | |];cbn[contextual_prefix_check]in Check;rewrite H in Check.
- apply(IHTrail Check);[eapply lrs;[exact At|apply l_dec;assumption]|exact Held].
- apply Bool.andb_true_iff in Check as(Head & Rest);apply(IHTrail Rest);[eapply lrs;[exact At|apply l_seqr;assumption]|].
exact(checked_lexical_frame_control root start _ C special allow Calls Special
a Head s mid None (lrs _ _ _ _ _ _ At (l_seql _ _ _)) H0 Logic.I Held).
- apply Bool.andb_true_iff in Check as[Allowed Rest];apply(IHTrail Rest).
+ eapply lrs;[exact At|eapply l_cont;eassumption].
+ exact(Calls _ _ _ _ _ _ _ At (conj eq_refl eq_refl) Allowed H0 mid v H1 Held).
Qed.

Definition replay_block_calls f:= List.existsb(fun n=>bool_decide(f=n))
(List.map strlit ["process_unchecked_system_transaction";"state_fresh_tx";"track_ancestor_access";"decode_transaction";
"process_transaction";"process_withdrawals";"process_general_purpose_requests";"build_block_access_list_rlp";"validate_block_access_list_gas_limit"]).
Definition block_index_assignment(p:prog 64):=match p with Assign Global key _=>bool_decide(key=strlit "bal_index")|_=>false end.
Definition root_alloc_mark:=bind_key(strlit "root").


Definition replay_output_phrase:=Eval vm_compute in match first_mark_before_call root_alloc_mark (strlit "compute_state_root")beacon_call_site with Some p=>p|None=>Skip end.
End Qz19ed.

Module Qz19ee.
Import Base.
Import words.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Qz54 Qz82 Qz55 Qz56 Qz81 Qz3 Qz5.
Open Scope N_scope.
Import Qze1.
Import Qz64e.
Import Qz64f Qz31e Qz1010.
Import string.
Import Ast.
Import Qz1454 Qz1453 Qze0 Qz144e Qzc5b Qz144d Qzcb8 Qz144c Qz8c.
Import Qz19ed Qzcc1 Qz13d2 Qz890 Qz8f Qz173 Qz2ac Qz18.
Local Abbreviation block:=(function_body guestFn_execute_block).
Local Abbreviation system:=(function_body guestFn_process_unchecked_system_transaction).
Theorem block_replay_beacon_prefix {F}(en caller:state 64 F)site args:
mapped en ->lreach block en site caller ->calls_here site(strlit "compute_state_root")args ->
exists b sys before,
reached block en beacon_call_site b /\reached beacon_call_site b system sys /\
caller_path root_alloc_mark replay_output_phrase before beacon_call_site b /\lreach replay_output_phrase before site caller.
Proof.
intros M At Here.
destruct(first_mark_run beacon_site_mark(strlit "compute_state_root")block beacon_call_site en caller site args eq_refl At Here)as(b & Prefix & Rest).
pose proof(lreach_reached _ _ _ _ (caller_path_lexical _ _ _ _ _ Prefix))as Beacon.
destruct(first_mark_run root_alloc_mark(strlit "compute_state_root")beacon_call_site replay_output_phrase b caller site args eq_refl Rest Here)as(before & Trail & End).
pose proof Trail as Copy;rewrite(proj1 beacon_call_shape)in Copy.
inversion Copy;subst;try discriminate.
match goal with Run:evaluate(beacon_call,b)=(None,?mid) |- _=>rewrite(proj2 beacon_call_shape)in Run;
destruct(ordinary_call_exit _ _ _ _ _ Run Logic.I)as(vs & pc & ls & rt & rv & z & Args & Look & Body & _) end.
assert(Fn:FLOOKUP guest_table(strlit "process_unchecked_system_transaction")=Some([(strlit "target",One);(strlit "data",One);(strlit "data_n",One)],(system,One)))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ (path_code _ _ (proj1 M)_ _ Beacon) Fn Look)as ->.
exists b,(set_locals ls(dec_clock b)),before;split;[exact Beacon|split;[|exact(conj Trail End)]].
rewrite(proj1 beacon_call_shape);eapply reached_child;[eapply reached_child;[apply reached_root|apply seq_left_run]|].
rewrite(proj2 beacon_call_shape);apply called_run with(rt:=rt);exists vs;split;[exact Args|split;[exact Look|eapply returned_discard_has_clock;eassumption]].
Qed.
End Qz19ee.

Module Qz19ef.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1477 Qz184 Qz152 Qz1 Qz18 Qz4f Qz5 Qz3 Qz4d Qz159 Qze1 Qz1c6 Qz54 Qz67.
Import Parameters.
Import Qz148b Qz1482 Qz1504 Qz1505 Qz148a Qz1489 Qz1485 Qz1503 Qz1515 Qz1516 Qz14d3 Qzebc Qz10bf Qz670 Qzc08 Qze97 Qz123d Qz2ac Qze3 Qz1e Qz31e Qz81 Qz1010 Qz1218 Qz318.
Open Scope N_scope.
Import Qz1517 Qz1519 Qz1518 Qz151a Qz609 Qz3ab Qze99 Qzeed.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qz19ec Qz14b1 Qz1268 Qz1011 Qz101e Qz101d Qzc14 Qz14e0 Qz2db Qz18 Qzeb3 Qz2ef.
Import Qz3b7.
Local Abbreviation block:=(function_body guestFn_execute_block).
Local Abbreviation replay:=(function_body guestFn_compute_state_root).
Local Abbreviation mark:=Qz19ec.block_root_allocation.
Local Abbreviation target:=(invokes_name(strlit "compute_state_root")).
Definition output_alloc_site:=Eval vm_compute in List.hd Skip(List.filter mark(subs block)).
Local Definition following:=match output_alloc_site with DecCall _ _ _ _ (Seq _ q)=>q|_=>Skip end.
Local Definition replay_call:prog 64:=Call(Some(None,None))(strlit "compute_state_root")[Var Local(strlit "root")].
Local Example allocation_scan:inside_mark mark target block=true /\List.filter mark(subs block)=[output_alloc_site] /\
allcalls(strlit "compute_state_root")following=[].
Proof. vm_compute;repeat split;reflexivity. Qed.

Theorem replay_allocation_transfer {F}(before caller:state 64 F)p args body ls rt:
mapped before ->lreach output_alloc_site before p caller ->calls_here p(strlit "compute_state_root")args ->
Qz81.entry_call caller(strlit "compute_state_root")args body ls rt ->
exists upper,heap_ptr_at before upper /\
let entry:=set_locals ls(dec_clock caller)in
body=replay /\has_word entry(strlit "out")upper /\heap_ptr_at entry(heap_next upper(n2w 32)) /\
memory entry=memory before /\memaddrs entry=memaddrs before /\be entry=be before /\
(forall k,k<>strlit "heap_ptr" ->FLOOKUP(globals entry)k=FLOOKUP(globals before)k) /\
(w2n upper<=w2n heap_limit ->w2n upper+32<=w2n(heap_next upper(n2w 32))) /\w2n(heap_next upper(n2w 32))<=w2n heap_limit.
Proof.
intros M Path Here Enter.
change(lreach(DecCall(strlit "root")One(strlit "alloc")[Const(n2w 32)](Seq replay_call following))before p caller)in Path.
destruct(lreach_deccall _ _ _ _ _ _ _ _ Path)as[(-> & _)|(pc & al & ar & value & last & Allocation & Run & _ & Tail)];[discriminate(proj1 Here)|].
destruct(lreach_seq _ _ _ _ _ Tail)as[(-> & _)|[Direct|(mid & _ & After)]];[contradiction Here| |].
2:{ pose proof(allcalls_reach _ _ _ _ _ _ After Here)as Bad;rewrite(proj2(proj2 allocation_scan))in Bad;contradiction. }
destruct(lreach_first _ _ _ _ Direct)as[(-> & ->)|(q & u & E & _)];[|inversion E].
destruct Here as[_ <-].
pose proof(proj1 M)as Code.
destruct(checked_scalar_call_argument before _ _ pc al ar _ _ _ 0%nat _ _ Code Allocation ProofBatch0068.Qz14e0.alloc_decl eq_refl eq_refl)
as(bytes & -> & Eq & Narg).
change(Some(ValWord(n2w 32))=Some(ValWord bytes))in Eq;injection Eq as <-.
destruct(heap_alloc_return (set_locals al(dec_clock before))last _ value Code Narg Run)
as(upper & Hp & Grow & Lim & -> & Mem & G).
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & Byte & _).
match type of Enter with Qz81.entry_call ?st _ _ _ _ _=>set(callstate:=st)in * end.
assert(C:code callstate=guest_table)by(exact(proj1(mapped_preserved _ _ _ _ Run M))).
destruct(checked_scalar_call_argument callstate _ _ body ls rt _ _ _ 0%nat _ _ C Enter Qz19ec.replay_output_decl eq_refl eq_refl)
as(ptr & -> & Local & Out).
change(FLOOKUP(locals callstate)(strlit "root")=Some(ValWord ptr))in Local;unfold callstate in Local;cbn[set_var set_locals locals]in Local;try rewrite FLOOKUP_UPDATE in Local;injection Local as <-.
exists upper;split;[exact Hp|split;[reflexivity|split;[exact Out|split;[|split;[exact Mem|split;[exact D|split;[exact Byte|split;[|exact(conj Grow Lim)]]]]]]]].
- unfold heap_ptr_at;change(FLOOKUP(globals last)(strlit "heap_ptr")=Some(ValWord(heap_next upper(n2w 32))));rewrite G,FLOOKUP_UPDATE;reflexivity.
- intros k Diff;change(FLOOKUP(globals last)k=FLOOKUP(globals before)k);rewrite G,FLOOKUP_UPDATE;destruct(decide _);[congruence|reflexivity].
Qed.
End Qz19ef.

Module Qz19f0.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1477 Qz184 Qz152 Qz1 Qz18 Qz4f Qz5 Qz3 Qz4d Qz159 Qze1 Qz1c6 Qz54 Qz67.
Import Parameters.
Import Qz148b Qz1482 Qz1504 Qz1505 Qz148a Qz1489 Qz1485 Qz1503 Qz1515 Qz1516 Qz14d3 Qzebc Qz10bf Qz670 Qzc08 Qze97 Qz123d Qz2ac Qze3 Qz1e Qz31e Qz81 Qz1010 Qz1218 Qz318.
Open Scope N_scope.
Import Qz1517 Qz1519 Qz1518 Qz151a Qz609 Qz3ab Qze99 Qzeed.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qz19ef Qz19ec Qz1444 Qz1446 Qz31f Qz144b Qz101e Qz150a.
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
code start=guest_table ->reached Qz1e.entry_call start replay entry ->
exists en site caller args ls rt,reached Qz1e.entry_call start block en /\lreach block en site caller /\
calls_here site(strlit "compute_state_root")args /\Qz81.entry_call caller(strlit "compute_state_root")args replay ls rt /\entry=set_locals ls(dec_clock caller).
Proof.
intros C At;destruct origin_checked as(D & Parents & Names).
destruct(reached_incoming shape(fun _=>false)named D Parents Qz1e.entry_call start entry replay C eq_refl eq_refl At eq_refl)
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
rewrite(proj2 ProofBatch0067.Qz144b.declarations)in Decl;injection Decl as _ <- _.
exists(set_locals bindings(dec_clock s)),q,u,args,ls,sh;auto.
Qed.
End Qz19f0.

Module Qz19f1.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1477 Qz184 Qz152 Qz1 Qz18 Qz4f Qz5 Qz3 Qz4d Qz159 Qze1 Qz1c6 Qz54 Qz67.
Import Parameters.
Import Qz148b Qz1482 Qz1504 Qz1505 Qz148a Qz1489 Qz1485 Qz1503 Qz1515 Qz1516 Qz14d3 Qzebc Qz10bf Qz670 Qzc08 Qze97 Qz123d Qz2ac Qze3 Qz1e Qz31e Qz81 Qz1010 Qz1218 Qz318.
Open Scope N_scope.
Import Qz1517 Qz1519 Qz1518 Qz151a Qz609 Qz3ab Qze99 Qzeed.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qz19ec Qz14b1 Qz1268 Qz1011 Qz101e Qz101d Qzc14 Qz14e0 Qz2db Qz18 Qzeb3 Qz2ef.
Import Qz3b7.
Import Qz144e Qz19ed Qz19ee Qzcb8 Qz144c Qz19f0 Qz1453 Qze0 Qz1454 Qzc5b Qz19ef.
Local Abbreviation replay:=(function_body guestFn_compute_state_root).
Local Abbreviation system:=(function_body guestFn_process_unchecked_system_transaction).
Theorem reached_replay_layout_origin {F}(start entry:state 64 F)(P:state 64 F->Prop):
mapped start ->reached Qz1e.entry_call start replay entry ->
(forall b sys,reached Qz1e.entry_call start beacon_call_site b ->reached beacon_call_site b system sys ->P(state_frame b)) ->
(forall b,reached Qz1e.entry_call start beacon_call_site b ->forall p,block_index_assignment p=true ->
lexical_frame beacon_call_site b P p) ->
(forall b,reached Qz1e.entry_call start beacon_call_site b ->lexical_frame_calls beacon_call_site b P replay_block_calls) ->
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
End Qz19f1.

Module Qz19f2.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz184 Qz54 Qz4f Qz44f Qze97 Qz1281 Qze2f Qzc08 Qz19f0 Qz19ef Qz3 Qz81 Qze1 Qz1 Qz1e Qz18 Qzebc Qz1478 Qz1482 Qzd4 Qz159 Qz1268.
Import Qz1403.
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
End Qz19f2.

Module Qz19f3.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz184 Qz54 Qz4f Qz44f Qze97 Qz1281 Qze2f Qzc08.
Open Scope N_scope.
Import Qz1403 Qze98 Qzebc Qz159 Qzd4 Qz1.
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
End Qz19f3.

Module Qz19f4.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz184 Qz54 Qz4f Qz44f Qze97 Qz1281 Qze2f Qzc08.
Open Scope N_scope.
Import Qz1403 Qze98 Qzebc Qz159 Qzd4 Qz1.
Import Qze99 Qzef0 Qz19f3 Qzeed Qzc06 Qz670 Qz4a.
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
End Qz19f4.

Module Qz19f5.
Import Qze3.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz144f Qz1450 Qzcb8 Qz1e Qz5 Qz3 Qz81 Qze1 Qz31e Qz1010 Qz2ac Qz18 Qz8ad Qz6f8 Qz5d5 Qz5f7 Qz385 Qz3ab Qz378 Qz159 Qz3ad Qz3ac Qz5bf Qz318 Qz64f Qz54 Qz44f Qz8c7 Qz173 Qz450 Qz23 Qz330 Qz459 Qz454 Qz63 Qz4f Qz600.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Qz19f4 Qz19f3 Qz17c Qz889 Qzcd8 Qz6ad Qz385 Qz1451.
Local Abbreviation fresh:=(function_body guestFn_state_fresh_tx).
Import Qz3ae Qz332 Qz333 Qz7c1 Qz5be Qz8fe Qz2f1 Qz2f2 Qz2db Qz192f Qz192e Qz383 Qz319.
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
End Qz19f5.

Module Qz19f6.
Import Qze3.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz144f Qz1450 Qzcb8 Qz1e Qz5 Qz3 Qz81 Qze1 Qz31e Qz1010 Qz2ac Qz18 Qz8ad Qz6f8 Qz5d5 Qz5f7 Qz385 Qz3ab Qz378 Qz159 Qz3ad Qz3ac Qz5bf Qz318 Qz64f Qz54 Qz44f Qz8c7 Qz173 Qz450 Qz23 Qz330 Qz459 Qz454 Qz63 Qz4f Qz600.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Qz19f4 Qz19f3 Qz17c Qz889 Qzcd8 Qz6ad Qz385 Qz1451.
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
End Qz19f6.

Module Qz19f7.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz64f Qz64e Qz54 Qzc7c Qz49 Qz5 Qz81 Qz19ed Qz1454.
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
End Qz19f7.

Module Qz19f8.
Import Qze3.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz144f Qz1450 Qzcb8 Qz1e Qz5 Qz3 Qz81 Qze1 Qz31e Qz1010 Qz2ac Qz18 Qz8ad Qz6f8 Qz5d5 Qz5f7 Qz385 Qz3ab Qz378 Qz159 Qz3ad Qz3ac Qz5bf Qz318 Qz64f Qz54 Qz44f Qz8c7 Qz173 Qz450 Qz23 Qz330 Qz459 Qz454 Qz63 Qz4f Qz600.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Qz19f4 Qz19f3 Qz17c Qz889 Qzcd8 Qz6ad Qz385 Qz1451.
Local Abbreviation fresh:=(function_body guestFn_state_fresh_tx).
Import Qz150a Qz19f6 Qz19f7 Qz1454 Qz19ed Qz7ab.


Definition replay_mutating_block_call f:=replay_block_writer f && negb(bool_decide(f=strlit "state_fresh_tx")).
End Qz19f8.

Module Qz19f9.
Import Qze3.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz144f Qz1450 Qzcb8 Qz1e Qz5 Qz3 Qz81 Qze1 Qz31e Qz1010 Qz2ac Qz18 Qz8ad Qz6f8 Qz5d5 Qz5f7 Qz385 Qz3ab Qz378 Qz159 Qz3ad Qz3ac Qz5bf Qz318 Qz64f Qz54 Qz44f Qz8c7 Qz173 Qz450 Qz23 Qz330 Qz459 Qz454 Qz63 Qz4f Qz600.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Qz19f4 Qz19f3 Qz17c Qz889 Qzcd8 Qz6ad Qz385 Qz1451.
Local Abbreviation decode:=(function_body guestFn_decode_transaction).
Import Qz19f5 Qz19f8 Qz192f Qz150a Qz19f6 Qz19f7 Qz1454 Qz19ed Qz7ab.


Definition remaining_replay_block_call f:=replay_mutating_block_call f && negb(bool_decide(f=strlit "decode_transaction")).
End Qz19f9.

Module Qz19fa.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz184 Qz54 Qz4f Qz44f Qze97 Qz1281 Qze2f Qzc08.
Open Scope N_scope.
Import Qz1403 Qze98 Qzebc Qz159 Qzd4 Qz1.
Import Qze99 Qzef0 Qz19f3 Qzeed Qzc06 Qz670 Qz4a.
Import Qz151e Qz1612 Qz3.
Import Qz140a.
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
End Qz19fa.

Module Qz19fb.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz184 Qz54 Qz4f Qz44f Qze97 Qz1281 Qze2f Qzc08.
Open Scope N_scope.
Import Qz1403 Qze98 Qzebc Qz159 Qzd4 Qz1.
Import Qze99 Qzef0 Qz19f3 Qzeed Qzc06 Qz670 Qz4a.
Import Qz140a Qz19fa Qz3.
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
End Qz19fb.

Module Qz19fc.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz184 Qz54 Qz4f Qz44f Qze97 Qz1281 Qze2f Qzc08.
Open Scope N_scope.
Import Qz1403 Qze98 Qzebc Qz159 Qzd4 Qz1.
Import Qze99 Qzef0 Qz19f3 Qzeed Qzc06 Qz670 Qz4a.
Import Qz140a Qz19fa Qz3.
Import Qz19fb Qz19f4.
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
End Qz19fc.

Module Qz19fd.
Import Qze3.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz144f Qz1450 Qzcb8 Qz1e Qz5 Qz3 Qz81 Qze1 Qz31e Qz1010 Qz2ac Qz18 Qz8ad Qz6f8 Qz5d5 Qz5f7 Qz385 Qz3ab Qz378 Qz159 Qz3ad Qz3ac Qz5bf Qz318 Qz64f Qz54 Qz44f Qz8c7 Qz173 Qz450 Qz23 Qz330 Qz459 Qz454 Qz63 Qz4f Qz600.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Qz19f4 Qz19f3 Qz17c Qz889 Qzcd8 Qz6ad Qz385 Qz1451.
Local Abbreviation fresh:=(function_body guestFn_state_fresh_tx).
Import Qz3ae Qz332 Qz333 Qz7c1 Qz5be Qz8fe Qz2f1 Qz2f2 Qz2db Qz192f Qz192e Qz383 Qz319.
Local Abbreviation decode:=(function_body guestFn_decode_transaction).
Import Qz19fb Qz19fc Qz19f5 Qz19f6.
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
End Qz19fd.

Module Qz19fe.
Import Qze3.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz144f Qz1450 Qzcb8 Qz1e Qz5 Qz3 Qz81 Qze1 Qz31e Qz1010 Qz2ac Qz18 Qz8ad Qz6f8 Qz5d5 Qz5f7 Qz385 Qz3ab Qz378 Qz159 Qz3ad Qz3ac Qz5bf Qz318 Qz64f Qz54 Qz44f Qz8c7 Qz173 Qz450 Qz23 Qz330 Qz459 Qz454 Qz63 Qz4f Qz600.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Qz19f4 Qz19f3 Qz17c Qz889 Qzcd8 Qz6ad Qz385 Qz1451.
Local Abbreviation decode:=(function_body guestFn_decode_transaction).
Import Qz19f5 Qz19f8 Qz192f Qz150a Qz19f6 Qz19f7 Qz1454 Qz19ed Qz7ab.
Import Qz19f9 Qz19fd Qz19fb Qz19fc Qz2ef.
Local Abbreviation fresh:=(function_body guestFn_state_fresh_tx).
Local Abbreviation ancestor:=(function_body guestFn_track_ancestor_access).
Definition other_ordered_block_call f:=Qz19f9.remaining_replay_block_call f && negb(bool_decide(f=strlit "track_ancestor_access")).
Lemma ordered_block_frames {F}(start b:state 64 F):
mapped start ->base_addr start=n2w sourceBase ->unpaired_releases_from Qz1e.entry_call start 0 ->
saved_pair_words Qz1e.entry_call start 0 ->reached Qz1e.entry_call start beacon_call_site b ->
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
destruct ProofBatch0067.Qz1451.fresh_tx_exclusions as(A & I & W).
refine(paired_source_arena ProofBatch0067.Qz1451.fresh_tx_body_mark start _ fresh 0 A I eq_refl eq_refl _ _ _ M Base Prior Saved eq_refl Act (N.le_0_l _)).
- vm_compute;reflexivity.
- intros tag;destruct tag;reflexivity.
- intros tag tail;destruct tag;reflexivity. }
destruct(bool_decide(f=strlit "decode_transaction"))eqn:decodeTest.
{ apply bool_decide_spec in decodeTest;subst f;destruct Enter as(vs & _ & Found & _).
assert(Decl:FLOOKUP guest_table(strlit "decode_transaction")=Some([(strlit "p",One);(strlit "len",One)],(decode,One)))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ Code Decl Found)as ->.
apply(ordered_replay_frame start t(state_frame t) eq_refl).
apply(decoder_ordered_layout start _ t ret(path_mapped _ _ _ _ M Act));[|exact Run|exact Pre].
destruct ProofBatch0077.Qz192f.tx_decode_exclusions as(A & I & W).
refine(paired_source_arena ProofBatch0077.Qz192f.tx_decode_body_mark start _ decode 0 A I eq_refl eq_refl _ _ _ M Base Prior Saved eq_refl Act (N.le_0_l _)).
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
End Qz19fe.

Module Qz19ff.
Import Base.
Import words.
Import panLang.
Import panSem.
Import Ast.
Import Qz1011 Qz3 Qz81 Qz1010 Qz1482 Qz1518.
Local Opaque evaluate.
Local Abbreviation replay:=(function_body guestFn_compute_state_root).

Lemma fixed_binding_tail {F} k sh f args tail (en u caller:state 64 F) target:
lchild(DecCall k sh f args tail)en tail u ->
target<>DecCall k sh f args tail ->lreach(DecCall k sh f args tail)en target caller ->
lreach tail u target caller.
Proof.
intros Edge Ne At;destruct(lreach_first _ _ _ _ At)as[(Eq & _)|(q & v & Step & Rest)];[contradiction|].
inversion Edge;subst;inversion Step;subst.
repeat match goal with H:Qz81.entry_call _ _ _ _ _ _ |- _=>destruct H as(? & ? & ? & ?) end.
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
Import Qz1218.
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
End Qz19ff.
