From Candidate Require Import ProofBatch0006 ProofBatch0001 ProofBatch0000 ProofBatch0003 ProofBatch0005 ProofBatch0007 ProofBatch0002 ProofBatch0010 ProofBatch0009 ProofBatch0011 ProofBatch0037 ProofBatch0004 ProofBatch0008 ProofBatch0012 ProofBatch0025 ProofBatch0026 ProofBatch0032 ProofBatch0023 ProofBatch0024 ProofBatch0021 ProofBatch0013 ProofBatch0035 ProofBatch0022 ProofBatch0036 ProofBatch0029 ProofBatch0028 ProofBatch0014 ProofBatch0018 ProofBatch0031 ProofBatch0027 ProofBatch0020 ProofBatch0030 ProofBatch0033 ProofBatch0034.
From Galette Require Base Classical.
From Galette.HOL.src.n_bit Require words alignment byte.
From Galette.HOL.src.n_bit.words Require lemmas.
From Galette.HOL.src.finite_maps Require finite_map alist.
From Galette.HOL.src.string Require string.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.cakeml.pancake Require panLang.
From Galette.cakeml.pancake.semantics Require panSem panProps.
From InitE.Guest Require Ast HostMemory.
From Galette.cakeml.compiler.encoders.asm Require asm.
From InitE.InitE Require Parameters SourceSemantics.
From Galette.cakeml.pancake.proofs Require pan_globalsProof.
From Galette.HOL.src.list.src Require list.
From Galette.HOL.src.list.src.list Require extra.
From Galette.cakeml.semantics.ffi Require ffi.
From Galette.cakeml.compiler.backend.proofs Require stack_removeProof.
From Galette.HOL.src.coretypes Require option.

Module Qz580.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzd7 Qz3c Qz3 Qz5 Qz1 Qz7f Qza8 Qze5 Qz50 Qz49 Qz63 Qz1f Qz153 Qz3e.
Import Qz154 Qz18 Qzdb Qz4c Qz131.
Import asm.
Import Qz155 Qz14e Qz4d Qzd8.
Import Qz156 Qz3d.
Import Qz157.
Import Qz159.
Import Qz169.
Import Qz158 Qz17 Qz7b Qzf Qzc Qz10 Qz6f.
Import Qz16a Qz7e Qz16b.
Import alignment.
Import Qz578.
Import Qz150.
Import Qz1 Qz63 Qzc Qz10 Qz160 Qz17b Qz170 Qz17 Qz7d Qz107 Qz153 Qzdb.
Import Qz162 Qz15d Qz46 Qz4b Qz4c Qz4d Qz49 Qz8c Qz7f Qz3c Qz5 Qz3 Qz15f Qz15b Qz64 Qz159 Qz1b Qze5 Qz17e Qz93 Qza4.
Import Qz17f.
Import Qz185.
Import Qz555 Qz535 Qz579 Qz337.
Import Qz157 Qz57a Qz57b.
Import Qzd8 Qz57c.
Import Qz536.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Import Qz579 Qz57b Qz578 Qz150 Qz15f.
Import Qz15c Qz57f.
Lemma order_slot_offset order (i:word 64):order_slot order i=(order+n2w(8*w2n i))%w.
Proof. unfold order_slot;rewrite <-(n2w_w2n i) at 1;rewrite word_mul_n2w,N.mul_comm;reflexivity. Qed.
Theorem copied_order_slots {F} (s t:state 64 F) src dst blocks v:
8*blocks+32<dimword 64 ->has_word s(strlit "src")src ->has_word s(strlit "dst")dst ->has_word s(strlit "n")(n2w(8*blocks)) ->
aligned 3 src ->aligned 3 dst ->w2n src+8*blocks<=w2n dst ->w2n dst+8*blocks<dimword 64 ->
evaluate(function_body guestFn_memcpy,s)=(Some(panSem.Return v),t) ->
forall i,w2n i<blocks ->memory t(order_slot dst i)=memory s(order_slot src i).
Proof.
intros Size S D N As Ad Apart Room Run i I.
assert(Separated:disjoint_slot_words blocks src dst) by(intros j k J K Eq;apply(f_equal w2n) in Eq;rewrite !frame_slot_offset in Eq by lia;lia).
destruct(aligned_slot_copy blocks Size s t src dst v S D N As Ad Separated Room Run) as (_ & Target).
rewrite !order_slot_offset,Target by lia;reflexivity.
Qed.

Lemma order_slots_copy_call {F} (s t:state 64 F) de se ne src dst blocks:
code s=guest_table ->eval s de=Some(ValWord dst) ->eval s se=Some(ValWord src) ->
eval s ne=Some(ValWord(n2w(8*blocks))) ->8*blocks+32<dimword 64 ->
aligned 3 src ->aligned 3 dst ->w2n src+8*blocks<=w2n dst ->w2n dst+8*blocks<dimword 64 ->
evaluate(copy_call de se ne,s)=(None,t) ->
forall i,w2n i<blocks ->memory t(order_slot dst i)=memory s(order_slot src i).
Proof.
intros C D S N Size As Ad Apart Room Run;destruct(ordinary_call_exit _ _ _ _ _ Run I) as (vs & pc & ls & sh & rv & u & Args & L & Call & _ & ->).
cbn [extra.OPT_MMAP] in Args;rewrite D,S,N in Args;injection Args as <-.
unfold lookup_code in L;rewrite C,(proj2 scan_code_lookup) in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st) in Call;exact(copied_order_slots entry u src dst blocks rv Size eq_refl eq_refl eq_refl As Ad Apart Room Call) end.
Qed.

Lemma order_relocation_cells {F} (s t:state 64 F) tab heap old cap stride q ret:
growth_stage_entry s tab heap cap stride ->gas_cell s tab 48=Word old ->
aligned 3 old ->aligned 3 heap ->w2n old+8*(cap+1)<=w2n heap ->
(2*cap+1)*8<dimword 64 ->(cap+1)*8+32<dimword 64 ->
evaluate(grow_stage(strlit "order")48(panLang.Const(n2w 8))q,s)=(Some(panSem.Return ret),t) ->
exists (w fin:state 64 F) next,growth_stage_entry w tab next cap stride /\w2n heap+(2*cap+1)*8<=w2n next /\gas_cell w tab 48=Word heap /\evaluate(q,w)=(Some(panSem.Return ret),fin) /\memory fin=memory t /\
forall i,w2n i<=cap ->memory w(order_slot heap i)=memory s(order_slot old i).
Proof.
intros (Code & T & Loc & N & Hp & Below & Limit) Old As Ad Apart Large Small E.
destruct(heap_bind_frames (strlit "order") _ _ s t heap _ ret Code Hp Limit (growth_amount_named _ _ _ _ _ N (eq_refl:eval s(panLang.Const(n2w 8))=Some(ValWord(n2w 8)))) E)
as (u & fin & next & Lu & Mu & Cu & Hu & Space & Lim & Run & Result & _).
assert(Tu:has_word u(strlit "t")tab) by(unfold has_word;rewrite Lu,FLOOKUP_UPDATE;exact T).
assert(Locu:growth_locals u cap stride) by(destruct Loc as (I & K);unfold growth_locals,has_word in *;rewrite Lu,!FLOOKUP_UPDATE;auto).
assert(Dest:has_word u(strlit "order")heap) by(unfold has_word;rewrite Lu,FLOOKUP_UPDATE;reflexivity).
destruct(seq_return_after _ _ _ _ _ (frame_statement_exit (copy_call _ _ _) eq_refl) Run) as (v & Copy & Tail).
rewrite w2n_n2w,(N.mod_small _ _ Large) in Space.
assert(Room:w2n heap+8*(cap+1)<dimword 64) by(pose proof(w2n_lt next);lia).
assert(Source:eval u(table_arg 48)=Some(ValWord old)) by(eapply copied_table_source;[exact Tu|unfold gas_cell;rewrite Mu;exact Old|exact Copy]).
pose proof(grow_amount_eval u _ cap 8 (proj1 Locu) (eq_refl:eval u(panLang.Const(n2w 8))=Some(ValWord(n2w 8)))) as Bytes.
rewrite N.mul_comm in Bytes.
pose proof(order_slots_copy_call u v (Var Local(strlit "order")) _ _ old heap (cap+1) Cu Dest Source Bytes ltac:(lia) As Ad Apart Room Copy) as Moved.
pose proof(proj1(discard_done _ _ _ _ Copy)) as Lv.
assert(Tv:has_word v(strlit "t")tab) by(unfold has_word;rewrite Lv;exact Tu).
assert(Dv:has_word v(strlit "order")heap) by(unfold has_word;rewrite Lv;exact Dest).
destruct(return_after_store _ _ _ _ _ _ Tail) as (w & Put & End).
destruct(stored_word _ _ _ (Var Local(strlit "order")) _ _ (increment_eval v _ _ (n2w 48) Tv) Dv Put) as (_ & Slot & Other).
assert(Global:globals v=globals u) by exact(globals_check_sound _ copy_globals_env (copy_call _ _ _) eq_refl u v _ Cu Copy).
destruct(store_keeps_bindings _ _ _ _ Put) as (Lw & Gw).
assert(Ew:growth_stage_entry w tab next cap stride).
{ unfold growth_stage_entry;split;[rewrite(evaluate_code_invariant _ _ _ _ Put),(evaluate_code_invariant _ _ _ _ Copy);exact Cu|].
split;[unfold has_word;rewrite Lw;exact Tv|split;[unfold growth_locals,has_word in *;rewrite Lw,Lv;exact Locu|]].
split;[unfold has_word;rewrite Lw,Lv,Lu,FLOOKUP_UPDATE;exact N|split;[unfold heap_ptr_at;rewrite Gw,Global;exact Hu|split;lia]]. }
exists w,fin,next;split;[exact Ew|split;[exact Space|]];split;[exact Slot|split;[exact End|split;[exact Result|]]].
intros i Ix;rewrite Other.
- specialize(Moved i ltac:(lia));rewrite Mu in Moved;exact Moved.
- intro Eq;apply(f_equal w2n) in Eq;rewrite order_slot_offset,!frame_slot_offset in Eq by lia;lia.
Qed.
End Qz580.

Module Qz581.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzd7 Qz3c Qz3 Qz5 Qz1 Qz7f Qza8 Qze5 Qz50 Qz49 Qz63 Qz1f Qz153 Qz3e.
Import Qz154 Qz18 Qzdb Qz4c Qz131.
Import asm.
Import Qz155 Qz14e Qz4d Qzd8.
Import Qz156 Qz3d.
Import Qz157.
Import Qz159.
Import Qz169.
Import Qz158 Qz17 Qz7b Qzf Qzc Qz10 Qz6f.
Import Qz16a Qz7e Qz16b.
Import alignment.
Import Qz578.
Import Qz150.
Import Qz1 Qz63 Qzc Qz10 Qz160 Qz17b Qz170 Qz17 Qz7d Qz107 Qz153 Qzdb.
Import Qz162 Qz15d Qz46 Qz4b Qz4c Qz4d Qz49 Qz8c Qz7f Qz3c Qz5 Qz3 Qz15f Qz15b Qz64 Qz159 Qz1b Qze5 Qz17e Qz93 Qza4.
Import Qz17f.
Import Qz185.
Import Qz555 Qz535 Qz579 Qz337.
Import Qz157 Qz57a Qz57b.
Import Qzd8 Qz57c.
Import Qz536.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Import Qz579 Qz57b Qz578 Qz150 Qz15f.
Import Qz580 Qz15c.
Theorem grown_array_retains_slots {F} (s t:state 64 F) tab heap old cap stride ret:
growth_stage_entry s tab heap cap stride ->gas_cell s tab 48=Word old ->aligned 3 old ->
w2n tab+88<=w2n old ->w2n old+8*(cap+1)<=w2n heap ->
growth_fits cap stride ->allocated_growth_fits cap stride ->
evaluate(grow_arrays,s)=(Some(panSem.Return ret),t) ->
exists nodes,gas_cell t tab 48=Word nodes /\aligned 3 nodes /\w2n heap<=w2n nodes /\
forall idx,w2n idx<=cap ->memory t(order_slot nodes idx)=memory s(order_slot old idx).
Proof.
intros Entry Old Align Low End Fit Large Run;unfold grow_arrays in Run.
pose proof Entry as (_ & _ & _ & _ & _ & Before & Limit).
destruct(relocation_memory_below (strlit "keys") 32 (Var Local(strlit "stride")) _ cap stride stride s t tab heap ret
ltac:(discriminate) ltac:(discriminate) ltac:(discriminate) ltac:(discriminate) ltac:(lia) (fun u Loc=>proj2 Loc)
(Large stride ltac:(auto)) (Fit stride ltac:(auto)) Entry Run) as (nodes & w & fin & Ew & KeyRoom & _ & AlignNew & KeepK & R1 & F1).
destruct(relocation_memory_below (strlit "nodes") 40 (panLang.Const(n2w 32)) _ cap stride 32 w fin tab nodes ret
ltac:(discriminate) ltac:(discriminate) ltac:(discriminate) ltac:(discriminate) ltac:(lia) (fun u Loc=>eq_refl)
(Large 32 ltac:(auto)) (Fit 32 ltac:(auto)) Ew R1) as (order & x & z & Ex & NodeRoom & _ & AO & KeepN & R2 & F2).
assert(Header:forall (f:N),f<=80 ->w2n(tab+n2w f)%w=w2n tab+f) by(intros;apply frame_slot_offset;pose proof(w2n_lt old);lia).
assert(Hdr:gas_cell x tab 48=Word old).
{ unfold gas_cell;rewrite KeepN,KeepK;try frame_offsets;try(rewrite Header by lia;lia);exact Old. }
destruct(order_relocation_cells x z tab order old cap stride _ ret Ex Hdr Align AO ltac:(lia)
(Large 8 ltac:(auto)) (Fit 8 ltac:(auto)) R2) as (y & last & stop & Ey & OrderRoom & Ptr & R3 & F3 & Copied).
destruct Ey as (_ & Ty & _ & Ny & _ & _ & _).
pose proof(grow_finish_outside y last tab cap ret Ty Ny R3) as Finish.
exists order;split.
- unfold gas_cell;rewrite <-F1,<-F2,<-F3,Finish;try frame_offsets;exact Ptr.
- split;[exact AO|split;[lia|]];intros i I.
assert(Src:w2n(order_slot old i)=w2n old+8*w2n i) by(rewrite order_slot_offset;apply frame_slot_offset;pose proof(w2n_lt heap);lia).
assert(Dst:w2n(order_slot order i)=w2n order+8*w2n i) by(rewrite order_slot_offset;apply frame_slot_offset;pose proof(w2n_lt stop);lia).
rewrite <-F1,<-F2,<-F3,Finish,(Copied i I),KeepN,KeepK;
try solve[reflexivity|lia|intro E;apply(f_equal w2n) in E;rewrite Header in E by lia;lia].
Qed.

Theorem grown_table_preserves_order_slots {F} (s t:state 64 F) tab heap old cap stride ret:
code s=guest_table -> has_word s (strlit "t") tab -> heap_ptr_at s heap ->
w2n tab+88<=w2n heap -> w2n heap<=w2n heap_limit ->
memaddrs s (tab+n2w 80)%w -> gas_cell s tab 80=panSem.Word(n2w cap) ->
memaddrs s (tab+n2w 8)%w -> gas_cell s tab 8=panSem.Word(n2w stride) ->
gas_cell s tab 48=Word old ->aligned 3 old ->w2n tab+88<=w2n old ->w2n old+8*(cap+1)<=w2n heap ->
growth_fits cap stride -> allocated_growth_fits cap stride ->
evaluate(function_body guestFn_htab_grow,s)=(Some(panSem.Return ret),t) -> exists nodes,gas_cell t tab 48=Word nodes /\aligned 3 nodes /\w2n heap<=w2n nodes /\
forall idx,w2n idx<=cap ->memory t(order_slot nodes idx)=memory s(order_slot old idx).
Proof.
intros Code T Hp Low Lim D C Ds S Old Align OldLow OldEnd Fits Large E.
rewrite grow_shape in E;destruct (returned_decl _ _ _ _ _ _ _ E) as (oldcap & z & R & Body & ->).
rewrite (header_read_at _ _ _ _ T D C) in R;injection R as <-.
destruct (returned_decl _ _ _ _ _ _ _ Body) as (v & u & V & Tail & ->).
cbn [grow_double eval extra.OPT_MMAP set_var set_locals locals] in V;rewrite FLOOKUP_UPDATE in V.
change (Some(ValWord((n2w cap:word 64)*n2w 2)%w)=Some v) in V;rewrite word_mul_n2w,N.mul_comm in V;injection V as <-.
lazymatch type of Tail with evaluate(_,?st)=_=>set (pre:=st) in * end.
assert (Tp:has_word pre (strlit "t") tab) by (unfold pre,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact T).
destruct (returned_decl _ _ _ _ _ _ _ Tail) as (v & last & R & End & ->).
rewrite (header_read_at pre tab 8 _ Tp Ds S) in R;injection R as <-.
lazymatch type of End with evaluate(_,?st)=_=>apply (grown_array_retains_slots st last tab heap old cap stride ret);[|exact Old|exact Align|exact OldLow|exact OldEnd|exact Fits|exact Large|exact End] end.
unfold growth_stage_entry;repeat first [assumption|exact Code|exact Hp|split];unfold has_word,pre;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto.
Qed.
End Qz581.

Module Qz582.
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
Import Qz3 Qz1 Qz5 Qz63 Qzc Qz10 Qz160 Qz17b Qz170 Qz17 Qz7d Qz107 Qz153 Qzdb Qz7f.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz162 Qz15d Qz46 Qz4b Qz4c Qz4d Qz49 Qz8c Qz7f Qz3c Qz5 Qz3 Qz15f Qz15b Qz64 Qz159 Qz1b Qze5 Qz17e Qz93 Qza4.
Import Qz17f.
Theorem growth_root_header {F} (s t:state 64 F) tab heap cap stride field ret:
field=56 ->
code s=guest_table -> has_word s (strlit "t") tab -> heap_ptr_at s heap ->
w2n tab+88<=w2n heap -> w2n heap<=w2n heap_limit ->
memaddrs s (tab+n2w 80)%w -> gas_cell s tab 80=panSem.Word(n2w cap) ->
memaddrs s (tab+n2w 8)%w -> gas_cell s tab 8=panSem.Word(n2w stride) ->
growth_fits cap stride -> allocated_growth_fits cap stride ->
evaluate(function_body guestFn_htab_grow,s)=(Some(panSem.Return ret),t) -> growth_header_post s t tab cap field.
Proof.
intros Field Code T Hp Low Lim D C Ds S Fits Large E.
assert (Post:@growth_header_spec F field cap stride grow_arrays).
{ unfold grow_arrays;apply (growth_stage_header _ _ _ _ _ _ stride);[discriminate|discriminate|discriminate|discriminate|lia|lia|lia|intros st H;exact(proj2 H)|apply Large;auto|apply Fits;auto|].
apply (growth_stage_header _ _ _ _ _ _ 32);[discriminate|discriminate|discriminate|discriminate|lia|lia|lia|intros;reflexivity|apply Large;auto|apply Fits;auto|].
apply (growth_stage_header _ _ _ _ _ _ 8);[discriminate|discriminate|discriminate|discriminate|lia|lia|lia|intros;reflexivity|apply Large;auto|apply Fits;auto|].
apply growth_finish_header;lia. }
rewrite grow_shape in E;destruct (returned_decl _ _ _ _ _ _ _ E) as (old & z & R & Body & ->).
rewrite (header_read_at _ _ _ _ T D C) in R;injection R as <-.
destruct (returned_decl _ _ _ _ _ _ _ Body) as (v & u & V & Tail & ->).
cbn [grow_double eval extra.OPT_MMAP set_var set_locals locals] in V;rewrite FLOOKUP_UPDATE in V.
change (Some(ValWord((n2w cap:word 64)*n2w 2)%w)=Some v) in V;rewrite word_mul_n2w,N.mul_comm in V;injection V as <-.
lazymatch type of Tail with evaluate(_,?st)=_=>set (pre:=st) in * end.
assert (Tp:has_word pre (strlit "t") tab) by (unfold pre,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact T).
destruct (returned_decl _ _ _ _ _ _ _ Tail) as (v & last & R & End & ->).
rewrite (header_read_at pre tab 8 _ Tp Ds S) in R;injection R as <-.
lazymatch type of End with evaluate(_,?st)=_=>apply (Post st last tab heap ret);try exact Code;try exact Hp;try assumption end;
unfold growth_locals,has_word,pre;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto.
Qed.
End Qz582.

Module Qz583.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzd7 Qz3c Qz3 Qz5 Qz1 Qz7f Qza8 Qze5 Qz50 Qz49 Qz63 Qz1f Qz153 Qz3e.
Import Qz154 Qz18 Qzdb Qz4c Qz131.
Import asm.
Import Qz155 Qz14e Qz4d Qzd8.
Import Qz156 Qz3d.
Import Qz157.
Import Qz159.
Import Qz169.
Import Qz158 Qz17 Qz7b Qzf Qzc Qz10 Qz6f.
Import Qz16a Qz7e Qz16b.
Import alignment.
Import Qz578.
Import Qz150.
Import Qz1 Qz63 Qzc Qz10 Qz160 Qz17b Qz170 Qz17 Qz7d Qz107 Qz153 Qzdb.
Import Qz162 Qz15d Qz46 Qz4b Qz4c Qz4d Qz49 Qz8c Qz7f Qz3c Qz5 Qz3 Qz15f Qz15b Qz64 Qz159 Qz1b Qze5 Qz17e Qz93 Qza4.
Import Qz17f.
Import Qz185.
Import Qz555 Qz535 Qz579 Qz337.
Import Qz157 Qz57a Qz57b.
Import Qzd8 Qz57c.
Import Qz536.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Import Qz579 Qz57b Qz578 Qz150 Qz15f.
Import Parameters SourceSemantics.
Import Qz328 Qz57d Qz57e Qz185 Qz162 Qz53e Qz17 Qz46.
Import Qz581 Qz582 Qz17f Qz15c Qz183.
Import Qz180.
Import Qz17c Qz15e Qz556 Qz181.
Import Qz186.
Import Qz184 Qz51e Qz577 Qz547 Qz15a Qz526.
Definition staged_leaf_index {F} (s:state 64 F) tab nodes order root bytes pos nl cap live tag:=
leaf_table_slot s tab 56 root /\ rollback_tree s nodes root (bytes*n2w 8)%w cap live tag /\
valid_field s nodes nl 24 (bytes*n2w 8)%w /\node_link s nodes nl 16 pos /\
forall j,w2n j<w2n(pos+n2w 1)%w ->exists i,memory s(order_slot order j)=Word i /\(live i \/i=nl).
End Qz583.

Module Qz584.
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
Import Qz7 Qz2a Qz7b Qzce Qz17 Qz1f Qzc Qz10 Qz3 Qz1 Qzbc Qzfe Qz3c Qz5 Qz27 Qz4d Qzd2.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz18 Qz176 Qz6 Qzf Qz49 Qz2.
Import Qz549 Qz178.
Import Qz54a.
Import Qz560 Qz54c.
Definition branch_index:exp 64:=Var Local(strlit "b").
Definition key_probe:exp 64:=LoadByte(Op Add[Var Local(strlit "key");panLang.Shift ast.Lsr branch_index(panLang.Const(n2w 3))]).
Definition within_byte:exp 64:=Op And[branch_index;panLang.Const(n2w 7)].
Definition key_go_left:exp 64:=Cmp Equal(Op And[panLang.Shift ast.Lsr key_probe(Op Sub[panLang.Const(n2w 7);within_byte]);panLang.Const(n2w 1)])(panLang.Const(n2w 0)).
Lemma probe_eval {F} (s:state 64 F) a b:has_word s(strlit "key")a ->has_word s(strlit "b")b ->
eval s key_probe=option_map(fun x=>ValWord(w2w x:word 64))(loaded_byte s(a+n2w(w2n b/8))%w).
Proof.
intros A B;cbn [key_probe branch_index eval extra.OPT_MMAP];rewrite A,B.
change(match loaded_byte s(a+(word_lsr b 3+n2w 0))%w with Some x=>Some(ValWord(w2w x:word 64))|None=>None end=option_map(fun x=>ValWord(w2w x:word 64))(loaded_byte s(a+n2w(w2n b/8))%w)).
rewrite(proj1 WORD_ADD_0),word_lsr_n2w_div;reflexivity.
Qed.
Lemma within_byte_eval {F} (s:state 64 F) b:has_word s(strlit "b")b ->
eval s within_byte=Some(ValWord(n2w(w2n b mod 8))).
Proof.
intro B;cbn [within_byte branch_index eval extra.OPT_MMAP];rewrite B.
change(Some(ValWord(word_and b(word_and(n2w 7)word_T)))=Some(ValWord(n2w(w2n b mod 8)))).
change(word_and(n2w 7:word 64)word_T) with (n2w 7:word 64).
unfold word_and;change(w2n(n2w 7:word 64)) with (N.ones 3);rewrite N.land_ones;reflexivity.
Qed.
Lemma key_go_left_eval {F} (s:state 64 F) a b:
has_word s(strlit "key")a ->has_word s(strlit "b")b ->
eval s key_go_left=option_map(fun bit:bool=>ValWord(if bit then (n2w 0:word 64) else n2w 1))(key_bit s a b).
Proof.
intros A B;pose proof(probe_eval s a b A B) as P;pose proof(within_byte_eval s b B) as W.
unfold key_go_left;cbn [eval extra.OPT_MMAP] in P,W |- *;rewrite P,W.
unfold key_bit;destruct(loaded_byte s(a+n2w(w2n b/8))%w) as [byte|];[|reflexivity].
set(j:=w2n b mod 8);assert(J:j<8) by(apply N.mod_lt;discriminate).
assert(Ids: j=0 \/j=1 \/j=2 \/j=3 \/j=4 \/j=5 \/j=6 \/j=7) by lia.
unfold byte_hit,byte_test_word,w2w;cbn [option_map];destruct Ids as [->|[->|[->|[->|[->|[->|[->| ->]]]]]]].
all:match goal with |-context[bool_decide(?w=n2w 0)]=>destruct(bool_decide(w=n2w 0)) eqn:Z end.
all:lazymatch type of Z with ?q=_=>lazymatch goal with |- @eq _ _ ?rhs =>change(Some(ValWord(if q then (n2w 1:word 64) else n2w 0))=rhs);rewrite Z;reflexivity end end.
Qed.
End Qz584.

Module Qz585.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzd7 Qz3c Qz3 Qz5 Qz1 Qz7f Qza8 Qze5 Qz50 Qz49 Qz63 Qz1f Qz153 Qz3e.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Import Qz154 Qz18 Qzdb Qz4c Qz131.
Import asm.
Import Qz155 Qz14e Qz4d Qzd8.
Import Qz156 Qz3d.
Import Qz157.
Import Qz24 Qz158 Qz159 Qz7b Qzce Qzc Qzf.
Import Qz15a Qz584 Qz560.
Lemma routed_child_step {F} (s t:state 64 F) nodes i bits b l h key r :
has_word s(strlit "key")key ->
has_word s (strlit "nodes") nodes -> has_word s (strlit "n") i -> has_word s (strlit "keybits") bits ->
valid_field s nodes i 24 b -> (b<>bits -> valid_field s nodes i 8 l /\ valid_field s nodes i 16 h) ->
evaluate(leaf_body,s)=(r,t) -> repeats_loop r=true ->
b<>bits /\ exists bit:bool,key_bit s key b=Some bit /\ t=set_var (strlit "n") (ValWord(if bit then h else l)) s.
Proof.
intros Key B I Bits (Val & Dom) Links E Repeats.
pose proof (node_read s nodes i 24 _ b B I Val Dom) as Rb.
unfold leaf_body,function_body,guestFn_htab_find_leaf in E;cbn [panLang.body] in E.
rewrite evaluate_eqn in E;cbn [evaluate_body] in E;unfold node_field_address in Rb;rewrite Rb in E;cbn [shape_of ValWord] in E.
destruct (bool_decide _) in E;[|injection E as <- <-;discriminate Repeats].
set (u:=set_var (strlit "b") (ValWord b) s) in *.
lazymatch type of E with context [evaluate(Seq ?p ?q,?st)]=>destruct (evaluate(Seq p q,st)) as [res z] eqn:Body in E end.
injection E as -> <-;rewrite evaluate_eqn in Body;cbn [evaluate_body] in Body;rewrite fix_clock_evaluate,(evaluate_eqn (If _ _ _)) in Body;cbn [evaluate_body eval] in Body.
assert (Bu:has_word u (strlit "b") b) by apply bind_same.
assert (Ku:has_word u (strlit "keybits") bits) by (apply bind_other;[discriminate|exact Bits]).
change (set_locals (locals s |+ (strlit "b",ValWord b)) s) with u in Body;rewrite Bu,Ku in Body;cbn [ValWord word_cmp] in Body;destruct (bool_decide(b=bits)) eqn:Same.
- change (negb(bool_decide((n2w 1:word 64)=n2w 0))) with true in Body;rewrite (evaluate_eqn panLang.Break) in Body;cbn [evaluate_body] in Body.
injection Body as <- <-;discriminate Repeats.
- assert (Diff:b<>bits) by (intro Eq;apply (proj2(bool_decide_spec _)) in Eq;congruence).
split;[exact Diff|];destruct (Links Diff) as [(Vl & Dl) (Vh & Dh)].
change (negb(bool_decide((n2w 0:word 64)=n2w 0))) with false in Body.
rewrite (evaluate_eqn panLang.Skip) in Body;cbn [evaluate_body] in Body.
rewrite evaluate_eqn in Body;cbn [evaluate_body] in Body.
assert (N:has_word u (strlit "nodes") nodes) by (apply bind_other;[discriminate|exact B]).
assert (J:has_word u (strlit "n") i) by (apply bind_other;[discriminate|exact I]).
lazymatch type of Body with context[eval u ?g]=>change g with key_go_left in Body end;rewrite(key_go_left_eval u key b ltac:(apply bind_other;[discriminate|exact Key]) Bu) in Body.
change(key_bit u key b) with (key_bit s key b) in Body.
destruct(key_bit s key b) as [[|]|] eqn:Bit.
+ exists true;split;[reflexivity|];change(evaluate(Assign Local(strlit "n")(panLang.Load One(node_field_address(strlit "n")(n2w 16))),u)=(r,z)) in Body;
pose proof(take_child _ _ u z _ r (node_read u nodes i 16 _ h N J Vh Dh) Body Repeats) as ->;apply restore_after_assignment;discriminate.
+ exists false;split;[reflexivity|];change(evaluate(Assign Local(strlit "n")(panLang.Load One(node_field_address(strlit "n")(n2w 8))),u)=(r,z)) in Body;
pose proof(take_child _ _ u z _ r (node_read u nodes i 8 _ l N J Vl Dl) Body Repeats) as ->;apply restore_after_assignment;discriminate.
+ injection Body as <- <-;discriminate Repeats.
Qed.
End Qz585.

Module Qz586.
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
Import Qz7 Qz2a Qz7b Qzce Qz17 Qz1f Qzc Qz10 Qz3 Qz1 Qzbc Qzfe Qz3c Qz5 Qz27 Qz4d Qzd2.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz18 Qz15a Qz15b Qz2b Qz157 Qz159 Qz24 Qz158 Qzf Qz107 Qz7d Qz0.
Import Qz177 Qz131.

Import Qz531.
Import Qz560 Qz585 Qz53b Qz535.
Definition lookup_next {F} (s:state 64 F) nodes key (tag:word 64->word 64) i:=
option_map(fun bit:bool=>node_word s nodes i(if bit then 16 else 8))(key_bit s key(tag i)).
Inductive lookup_path (next:word 64->option(word 64))(stop:word 64->Prop):word 64->word 64->Prop:=
| path_end i:stop i ->lookup_path next stop i i
| path_edge i c leaf:~stop i ->next i=Some c ->lookup_path next stop c leaf ->lookup_path next stop i leaf.
Lemma routed_walk {F} (s t:state 64 F) nodes bits live tag key i next:
ordered_nodes s nodes bits live tag ->has_word s(strlit "nodes")nodes ->has_word s(strlit "keybits")bits ->
has_word s(strlit "n")i ->live i ->has_word s(strlit "key")key ->lookup_next s nodes key tag=next ->
evaluate(leaf_loop,s)=(None,t) ->exists leaf,has_word t(strlit "n")leaf /\live leaf /\
lookup_path next (fun j=>j=n2w 0 \/tag j=bits) i leaf.
Proof.
remember(clock s) as fuel;revert s i Heqfuel;induction fuel as [fuel IH] using (well_founded_induction N.lt_wf_0).
intros s i -> O B K I Live Key Next Run.
change leaf_loop with (While (cursor_guard(strlit "n")) leaf_body) in Run.
rewrite evaluate_eqn in Run;cbn [evaluate_body] in Run;rewrite fix_clock_evaluate in Run.
cbn [cursor_guard eval] in Run;rewrite I in Run;cbn [ValWord word_cmp] in Run.
destruct(bool_decide(i=n2w 0)) eqn:Zero.
{ apply bool_decide_spec in Zero;injection Run as <-;exists i;split;[exact I|split;[exact Live|constructor;auto]]. }
assert(NZ:i<>n2w 0) by(intro Eq;apply (proj2(bool_decide_spec _)) in Eq;congruence).
change (negb(bool_decide((n2w 1:word 64)=n2w 0))) with true in Run.
destruct(clock s=?0) eqn:Z in Run;try discriminate Run;apply N.eqb_neq in Z.
destruct(evaluate(leaf_body,dec_clock s)) as [res u] eqn:E in Run.
assert(Step:clock u<clock s) by(pose proof(evaluate_clock _ _ _ _ E) as Cl;cbn [dec_clock set_clock clock] in Cl;lia).
assert(Move:repeats_loop res=true ->evaluate(leaf_loop,u)=(None,t) ->
exists leaf,has_word t(strlit "n")leaf /\live leaf /\lookup_path next (fun j=>j=n2w 0 \/tag j=bits) i leaf).
{ intros Rep Tail;destruct(O _ Live) as (Tag & _ & Edges);destruct(decide(tag i=bits)) as [Eq|Ne].
- destruct(leaf_child_step (dec_clock s) u nodes i bits (tag i) i i res B I K Tag ltac:(contradiction) E Rep) as (Diff & _);contradiction.
- destruct(Edges Ne) as (l & h & L & H & VL & VH & _).
destruct(routed_child_step (dec_clock s) u nodes i bits (tag i) l h key res Key B I K Tag ltac:(auto) E Rep) as (_ & bit & Bit & State).
set(c:=if bit then h else l);assert(VC:live c) by(unfold c;destruct bit;assumption).
assert(Edge:next i=Some c).
{ rewrite <-Next;unfold lookup_next;change(key_bit (dec_clock s) key (tag i)) with (key_bit s key (tag i)) in Bit;rewrite Bit.
unfold c,node_word;destruct bit;cbn [option_map];[rewrite(proj1 H)|rewrite(proj1 L)];reflexivity. }
subst u;destruct(IH _ Step _ c eq_refl O ltac:(apply bind_other;[discriminate|exact B])
ltac:(apply bind_other;[discriminate|exact K])(bind_same _ _ _) VC ltac:(apply bind_other;[discriminate|exact Key]) Next Tail)
as (leaf & Fn & Good & Path);exists leaf;split;[exact Fn|split;[exact Good|eapply path_edge;[tauto|exact Edge|exact Path]]]. }
destruct res as [r|];[destruct r|];try discriminate Run;try solve[exact(Move eq_refl Run)].
injection Run as <-;exists i;split;[unfold has_word;rewrite(leaf_break_binding _ _ (strlit "n") ltac:(discriminate) E);exact I|split;[exact Live|apply path_end;right;exact(break_at_leaf_tag (dec_clock s) u nodes i bits (tag i) B I K (proj1(O _ Live)) E)]].
Qed.
End Qz586.

Module Qz587.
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
Import Qz7 Qz2a Qz7b Qzce Qz17 Qz1f Qzc Qz10 Qz3 Qz1 Qzbc Qzfe Qz3c Qz5 Qz27 Qz4d Qzd2.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz18 Qz15a Qz15b Qz2b Qz157 Qz159 Qz24 Qz158 Qzf Qz107 Qz7d Qz0.

Import Qz177 Qz584 Qz560.
Lemma routed_insert_step {F} (s t:state 64 F) nodes i d b l h key r :
has_word s(strlit "key")key ->
has_word s (strlit "nodes") nodes -> has_word s (strlit "n") i -> has_word s (strlit "d") d ->
valid_field s nodes i 24 b -> (w2n b<w2n d -> valid_field s nodes i 8 l /\ valid_field s nodes i 16 h) ->
evaluate(insert_body,s)=(r,t) -> repeats_loop r=true ->
w2n b<w2n d /\
exists bit:bool,key_bit s key b=Some bit /\ t=set_var(strlit "n")(ValWord(if bit then h else l))(set_var(strlit "p")(ValWord i)s).
Proof.
intros Key B I D (V & Dom) Links E Repeats.
pose proof(node_read s nodes i 24 _ b B I V Dom) as Read.
let literal:=eval cbv [insert_body insert_loop insert_path site function_body guestFn_htab_set panLang.body] in insert_body in change insert_body with literal in E.
rewrite evaluate_eqn in E;cbn [evaluate_body] in E;unfold node_field_address in Read;rewrite Read in E.
destruct (bool_decide _) in E;[|injection E as <- <-;discriminate Repeats].
lazymatch type of E with context[evaluate(Seq ?p ?q,?st)]=>set (inner:=st) in *;destruct (evaluate(Seq p q,inner)) as [out z] eqn:Body in E end.
injection E as -> <-;rewrite evaluate_eqn in Body;cbn [evaluate_body] in Body;rewrite fix_clock_evaluate,(evaluate_eqn (If _ _ _)) in Body;cbn [evaluate_body] in Body.
assert (Bi:has_word inner (strlit "b") b) by apply bind_same.
assert (Di:has_word inner (strlit "d") d) by (apply bind_other;[discriminate|exact D]).
fold before_diff_test in Body;rewrite (before_diff_eval _ _ _ Bi Di) in Body.
destruct (N.ltb_spec (w2n b) (w2n d)) as [Lower|Stop].
all:cbn [ValWord] in Body.
2:{ change (negb(bool_decide((n2w 1:word 64)=n2w 0))) with true in Body;rewrite (evaluate_eqn panLang.Break) in Body;injection Body as <- <-;discriminate Repeats. }
split;[exact Lower|];destruct (Links Lower) as [(Vl & Dl)(Vh & Dh)].
change (negb(bool_decide((n2w 0:word 64)=n2w 0))) with false in Body.
rewrite (evaluate_eqn panLang.Skip) in Body;cbn [evaluate_body] in Body.
rewrite evaluate_eqn in Body;cbn [evaluate_body] in Body;rewrite ?fix_clock_evaluate,(evaluate_eqn (Assign _ _ _)) in Body;cbn [evaluate_body eval] in Body.
assert (Ii:has_word inner (strlit "n") i) by (apply bind_other;[discriminate|exact I]).
rewrite Ii in Body;destruct (is_valid_value _ _ _ _) in Body;[|injection Body as <- <-;discriminate Repeats].
set (child:=set_var (strlit "p") (ValWord i) inner).
change (set_kvar Local (strlit "p") (ValWord i) inner) with child in Body.
assert (N:has_word child (strlit "nodes") nodes) by (apply bind_other;[discriminate|apply bind_other;[discriminate|exact B]]).
assert (J:has_word child (strlit "n") i) by (apply bind_other;[discriminate|exact Ii]).
rewrite (evaluate_eqn (If _ _ _)) in Body;cbn [evaluate_body] in Body.
lazymatch type of Body with context[eval ?st ?g]=>change g with key_go_left in Body end.
assert(CKey:has_word child (strlit "key")key) by(apply bind_other;[discriminate|apply bind_other;[discriminate|exact Key]]).
assert(Cb:has_word child(strlit "b")b) by(apply bind_other;[discriminate|exact Bi]).
rewrite(key_go_left_eval child key b CKey Cb) in Body;change(key_bit child key b) with (key_bit s key b) in Body.
destruct(key_bit s key b) as [[|]|] eqn:Bit.
- exists true;split;[reflexivity|];pose proof(take_child _ _ child z _ r (node_read child nodes i 16 _ h N J Vh Dh) Body Repeats) as ->;apply restore_after_two;discriminate.
- exists false;split;[reflexivity|];pose proof(take_child _ _ child z _ r (node_read child nodes i 8 _ l N J Vl Dl) Body Repeats) as ->;apply restore_after_two;discriminate.
- injection Body as <- <-;discriminate Repeats.
Qed.
End Qz587.

Module Qz588.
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
Import Qz7 Qz2a Qz7b Qzce Qz17 Qz1f Qzc Qz10 Qz3 Qz1 Qzbc Qzfe Qz3c Qz5 Qz27 Qz4d Qzd2.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz18 Qz15a Qz15b Qz2b Qz157 Qz159 Qz24 Qz158 Qzf Qz107 Qz7d Qz0.
Import Qz177 Qz131.

Import Qz554.
Import Qz56e.
Import Qz586 Qz587 Qz535 Qz560.
Theorem insertion_keeps_lookup_suffix {F} (s t:state 64 F) nodes key i leaf bits live tag d:
ordered_nodes s nodes bits live tag ->(forall v,live v ->v<>n2w 0) ->live i ->
has_word s(strlit "nodes")nodes ->has_word s(strlit "key")key ->has_word s(strlit "n")i ->has_word s(strlit "d")d ->
w2n d<=w2n bits ->
lookup_path(lookup_next s nodes key tag)(fun j=>j=n2w 0 \/tag j=bits)i leaf ->
evaluate(insert_loop,s)=(None,t) ->
exists atnode,has_word t(strlit "n")atnode /\live atnode /\w2n d<=w2n(tag atnode) /\
lookup_path(lookup_next s nodes key tag)(fun j=>j=n2w 0 \/tag j=bits)atnode leaf.
Proof.
remember(clock s) as fuel;revert s i Heqfuel;induction fuel as [fuel IH] using(well_founded_induction N.lt_wf_0).
intros s i -> Tree NZ Live B Key I D Cut Path Run.
rewrite insert_shape,evaluate_eqn in Run;cbn [evaluate_body] in Run;rewrite fix_clock_evaluate in Run.
cbn [cursor_guard eval] in Run;rewrite I in Run;cbn [ValWord word_cmp] in Run;destruct(bool_decide(i=n2w 0)) eqn:Zero;
[apply bool_decide_spec in Zero;contradiction(NZ i Live)|].
change(negb(bool_decide((n2w 1:word 64)=n2w 0))) with true in Run;destruct(clock s=?0) eqn:Z in Run;[discriminate Run|apply N.eqb_neq in Z].
destruct(evaluate(insert_body,dec_clock s)) as [rr u] eqn:E in Run.
destruct(Tree i Live) as (Tag & Width & Children).
assert(Move:repeats_loop rr=true ->evaluate(insert_loop,u)=(None,t) ->
exists atnode,has_word t(strlit "n")atnode /\live atnode /\w2n d<=w2n(tag atnode) /\
lookup_path(lookup_next s nodes key tag)(fun j=>j=n2w 0 \/tag j=bits)atnode leaf).
{ intros Rep Tail;destruct(decide(tag i=bits)) as [End|More].
- exfalso;destruct(insertion_child_step (dec_clock s) u nodes i d (tag i) i i rr B I D Tag ltac:(rewrite End;lia) E Rep) as (Lt & _);rewrite End in Lt;lia.
- destruct(Children More) as (l & h & L & H & VL & VH & _).
destruct(routed_insert_step (dec_clock s) u nodes i d (tag i) l h key rr Key B I D Tag ltac:(auto) E Rep) as (_ & bit & Bit & State).
set(c:=if bit then h else l);assert(VC:live c) by(unfold c;destruct bit;assumption).
assert(Edge:lookup_next s nodes key tag i=Some c).
{ unfold lookup_next;change(key_bit (dec_clock s) key (tag i)) with (key_bit s key (tag i)) in Bit;rewrite Bit.
unfold c,node_word;destruct bit;cbn [option_map];[rewrite(proj1 H)|rewrite(proj1 L)];reflexivity. }
assert(Suffix:lookup_path(lookup_next s nodes key tag)(fun j=>j=n2w 0 \/tag j=bits)c leaf).
{ inversion Path as [idx Stop|idx child last Internal Selected Rest];subst.
- destruct Stop as [Stop|Stop];[exact(False_ind _ (NZ _ Live Stop))|contradiction].
- rewrite Edge in Selected;injection Selected as <-;exact Rest. }
pose proof(evaluate_clock _ _ _ _ E) as Cl;cbn [clock dec_clock set_clock] in Cl.
assert(Step:clock u<clock s) by lia;subst u.
exact(IH _ Step _ c eq_refl Tree NZ VC ltac:(repeat(apply bind_other;[discriminate|]);exact B)
ltac:(repeat(apply bind_other;[discriminate|]);exact Key)(bind_same _ _ _)
ltac:(repeat(apply bind_other;[discriminate|]);exact D) Cut Suffix Tail). }
destruct rr as [[]|];try discriminate Run;try solve[apply Move;[reflexivity|exact Run]].
injection Run as <-;exists i;split;[unfold has_word;rewrite(insert_break_binding _ _ (strlit "n") ltac:(discriminate) E);exact I|split;[exact Live|split;[exact(break_at_split (dec_clock s) u nodes i d (tag i) B I D Tag E)|exact Path]]].
Qed.
End Qz588.

Module Qz589.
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
Import Qz7 Qz2a Qz7b Qzce Qz17 Qz1f Qzc Qz10 Qz3 Qz1 Qzbc Qzfe Qz3c Qz5 Qz27 Qz4d Qzd2.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz18 Qz15a Qz15b Qz2b Qz157 Qz159 Qz24 Qz158 Qzf Qz107 Qz7d Qz0.
Import Qz177 Qz131.

Import Qz554.
Import Qz56e.
Import Qz586 Qz587 Qz535 Qz560.
Import Qz588.
Inductive child_path (field:word 64->N->word 64) (tag:word 64->word 64)(bits:word 64):word 64->word 64->Prop:=
| below_self i:child_path field tag bits i i
| below_child i (side:bool) c leaf:tag i<>bits ->field i(if side then 16 else 8)=c ->
child_path field tag bits c leaf ->child_path field tag bits i leaf.
Definition below {F} (s:state 64 F) nodes:=child_path(node_word s nodes).
Lemma routed_below {F} (s:state 64 F) nodes key tag bits i leaf:
lookup_path(lookup_next s nodes key tag)(fun j=>j=n2w 0 \/tag j=bits)i leaf ->below s nodes tag bits i leaf.
Proof.
intro Path;induction Path as [i Stop|i c leaf Internal Selected Path IH];[apply below_self|].
unfold lookup_next in Selected;destruct(key_bit s key(tag i)) as [side|];[|discriminate Selected].
injection Selected as <-;eapply below_child;[intro E;apply Internal;right;exact E|reflexivity|exact IH].
Qed.
Definition partitioned_keys {F} (s:state 64 F) nodes (live:word 64->Prop)(tag stored:word 64->word 64) bits:=
forall i (side:bool) leaf,live i ->tag i<>bits ->tag leaf=bits ->
below s nodes tag bits (node_word s nodes i(if side then 16 else 8)) leaf ->
key_bit s (stored leaf)(tag i)=Some side.
Theorem strict_insert_cut {F} (s t:state 64 F) nodes key i leaf bits live tag stored d:
ordered_nodes s nodes bits live tag ->(forall v,live v ->v<>n2w 0) ->live i ->
has_word s(strlit "nodes")nodes ->has_word s(strlit "key")key ->has_word s(strlit "n")i ->has_word s(strlit "d")d ->
w2n d<w2n bits ->tag leaf=bits ->partitioned_keys s nodes live tag stored bits ->
key_bit s key d<>key_bit s(stored leaf)d ->
lookup_path(lookup_next s nodes key tag)(fun j=>j=n2w 0 \/tag j=bits)i leaf ->
evaluate(insert_loop,s)=(None,t) ->
exists cut,has_word t(strlit "n")cut /\live cut /\ w2n d<w2n(tag cut) /\below s nodes tag bits cut leaf.
Proof.
intros O NZ Live B Key I D Width Leaf Partition Diff Path Run.
destruct(insertion_keeps_lookup_suffix s t nodes key i leaf bits live tag d O NZ Live B Key I D ltac:(lia) Path Run)
as (cut & C & V & Bound & Suffix).
exists cut;split;[exact C|split;[exact V|split;[|eapply routed_below;exact Suffix]]].
destruct(N.eq_dec (w2n d)(w2n(tag cut))) as [Eq|];[|lia].
assert(EqW:d=tag cut) by(rewrite <-(n2w_w2n d),<-(n2w_w2n(tag cut)),Eq;reflexivity).
assert(Internal:tag cut<>bits) by(intro E;rewrite E in Eq;lia).
exfalso;apply Diff;rewrite EqW.
inversion Suffix as [idx Stop|idx c last NStop Selected Rest];subst.
- destruct Stop as [Z|End];[contradiction(NZ _ V Z)|contradiction].
- unfold lookup_next in Selected;destruct(key_bit s key(tag cut)) as [side|] eqn:Q;[|discriminate Selected].
injection Selected as <-;symmetry;eapply Partition;[exact V|exact Internal|reflexivity|eapply routed_below;exact Rest].
Qed.
End Qz589.

Module Qz58a.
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
Import Qz7 Qz2a Qz7b Qzce Qz17 Qz1f Qzc Qz10 Qz3 Qz1 Qzbc Qzfe Qz3c Qz5 Qz27 Qz4d Qzd2.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz18 Qz15a Qz15b Qz2b Qz157 Qz159 Qz24 Qz158 Qzf Qz107 Qz7d Qz0.
Import Qz177 Qz131.

Import Qz56f Qz554 Qz187 Qz179 Qz49 Qz8c Qz50.
Import Qz570 Qz589 Qz560 Qz586.
Theorem insertion_setup_strict {F} (s t:state 64 F) tail nodes root bits live tag d key stored leaf ret :
(forall i,live i ->i<>n2w 0) -> ordered_nodes s nodes bits live tag -> live root -> has_word s (strlit "d") d -> w2n d<w2n bits ->
has_word s(strlit "key")key ->tag leaf=bits ->partitioned_keys s nodes live tag stored bits ->
key_bit s key d<>key_bit s(stored leaf)d ->lookup_path(lookup_next s nodes key tag)(fun j=>j=n2w 0 \/tag j=bits)root leaf ->
eval s (table_slot 40)=Some(ValWord nodes) -> eval s (table_slot 56)=Some(ValWord root) ->
evaluate(insertion_setup tail,s)=(Some(panSem.Return ret),t) ->
exists u fin,(exists i p,has_word u(strlit "n")i /\live i /\has_word u(strlit "p")p /\
insertion_parent live tag (recorded_edge s nodes) root d p i /\w2n d<w2n(tag i) /\below s nodes tag bits i leaf) /\ state_frame u=state_frame s /\
(forall key,walk_preserves key insert_loop=true -> key<>strlit "nodes" -> key<>strlit "n" -> key<>strlit "p" ->
FLOOKUP(locals u) key=FLOOKUP(locals s) key) /\
evaluate(tail,u)=(Some(panSem.Return ret),fin) /\ state_frame fin=state_frame t.
Proof.
intros NZ O Live D Cut Key Leaf Partition Dist Path Nodes Root Run.
destruct(returned_decl _ _ _ _ _ _ _ Run) as (v & last & Read & Body & ->).
change (eval s (table_slot 40)=Some v) in Read;rewrite Nodes in Read;injection Read as <-.
destruct(returned_decl _ _ _ _ _ _ _ Body) as (zero & next & [= <-] & More & ->).
destruct(returned_decl _ _ _ _ _ _ _ More) as (i & fin & Read & E & ->).
assert (Eq:eval (set_var (strlit "p") (ValWord(n2w 0)) (set_var (strlit "nodes") (ValWord nodes) s)) (table_slot 56)=eval s (table_slot 56)) by
(unfold table_slot;cbn [eval extra.OPT_MMAP set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
rewrite Eq,Root in Read;injection Read as <-.
set (entry:=walk_entry s nodes root) in *.
destruct(seq_return_after _ _ _ _ _ (@insert_walk_no_return F) E) as (u & Loop & Tail).
exists u,fin;split.
- assert(Ns:has_word entry(strlit "nodes")nodes) by(apply bind_other;[discriminate|apply bind_other;[discriminate|apply bind_same]]).
assert(De:has_word entry(strlit "d")d) by(repeat(apply bind_other;[discriminate|]);exact D).
assert(Ke:has_word entry(strlit "key")key) by(repeat(apply bind_other;[discriminate|]);exact Key).
destruct(bracketed_insert_walk entry u nodes root d bits live tag (recorded_edge s nodes) NZ O
ltac:(intros par i _ _ Edge;exact Edge) Ns De ltac:(lia)
ltac:(exists root,(n2w 0);split;[apply bind_same|split;[exact Live|split;[apply bind_other;[discriminate|apply bind_same]|left;auto]]]) Loop)
as (i & p & I & Li & P & Parent & Bound).
destruct(strict_insert_cut entry u nodes key root leaf bits live tag stored d O NZ Live Ns Ke (bind_same _ _ _) De Cut Leaf Partition Dist Path Loop)
as (j & J & Lj & Strict & Below).
unfold has_word in I,J;rewrite I in J;injection J as <-;exists i,p;auto 8.
- pose proof(proj1(walk_preserves_sound (strlit "t") insert_loop eq_refl entry u _ Loop) I) as Obs.
split;[exact(f_equal fst Obs)|split;[|split;[exact Tail|reflexivity]]].
intros name Safe Ns N P;pose proof(proj1(walk_preserves_sound name insert_loop Safe entry u _ Loop) I) as Keep.
pose proof (f_equal snd Keep) as K;change (FLOOKUP(locals u) name=FLOOKUP(locals entry) name) in K.
rewrite K;unfold entry,walk_entry;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;repeat destruct(decide _);congruence.
Qed.
End Qz58a.

Module Qz58b.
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
Import Qz7 Qz2a Qz7b Qzce Qz17 Qz1f Qzc Qz10 Qz3 Qz1 Qzbc Qzfe Qz3c Qz5 Qz27 Qz4d Qzd2.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz18 Qz15a Qz15b Qz2b Qz157 Qz159 Qz24 Qz158 Qzf Qz107 Qz7d Qz0.
Import Qz177 Qz131.

Import Qz554 Qz187 Qz179 Qz49 Qz50 Qz8c.
Lemma insertion_terminal_stop {F} (s t:state 64 F) nodes idx d tag p:
has_word s(strlit "nodes")nodes ->has_word s(strlit "n")idx ->has_word s(strlit "p")p ->has_word s(strlit "d")d ->
valid_field s nodes idx 24 tag ->w2n d<=w2n tag ->evaluate(insert_loop,s)=(None,t) ->
has_word t(strlit "n")idx /\has_word t(strlit "p")p.
Proof.
intros B I P D Tag Cut Run;rewrite insert_shape,evaluate_eqn in Run;cbn [evaluate_body] in Run;rewrite fix_clock_evaluate in Run.
destruct(eval s(cursor_guard(strlit "n"))) as [[[w]| | ]|] in Run;try discriminate Run;
destruct(negb _) in Run;[|injection Run as <-;auto].
destruct(clock s=?0) in Run;[discriminate Run|];destruct(evaluate(insert_body,dec_clock s)) as [res u] eqn:E in Run.
assert(No:repeats_loop res=true ->False).
{ intro Rep;destruct(insertion_child_step (dec_clock s) u nodes idx d tag idx idx res B I D Tag ltac:(lia) E Rep) as (Below & _);lia. }
destruct res as [[]|];try discriminate Run;try solve[exfalso;apply No;reflexivity].
injection Run as <-;unfold has_word;split;
[rewrite(insert_break_binding _ _ (strlit "n") ltac:(discriminate) E);exact I|rewrite(insert_break_binding _ _ (strlit "p") ltac:(discriminate) E);exact P].
Qed.
Theorem terminal_setup_call {F} (s t:state 64 F) tail nodes root tag d ret:
valid_field s nodes root 24 tag ->has_word s(strlit "d")d ->w2n d<=w2n tag ->
eval s(table_slot 40)=Some(ValWord nodes) ->eval s(table_slot 56)=Some(ValWord root) ->
evaluate(insertion_setup tail,s)=(Some(panSem.Return ret),t) ->
exists u fin,has_word u(strlit "n")root /\has_word u(strlit "p")(n2w 0) /\state_frame u=state_frame s /\
(forall key,walk_preserves key insert_loop=true ->key<>strlit "nodes" ->key<>strlit "n" ->key<>strlit "p" ->
FLOOKUP(locals u)key=FLOOKUP(locals s)key) /\evaluate(tail,u)=(Some(panSem.Return ret),fin) /\state_frame fin=state_frame t.
Proof.
intros Tag D Cut Nodes Root Run.
destruct(returned_decl _ _ _ _ _ _ _ Run) as (v & last & Read & Body & ->).
change (eval s (table_slot 40)=Some v) in Read;rewrite Nodes in Read;injection Read as <-.
destruct(returned_decl _ _ _ _ _ _ _ Body) as (zero & next & [= <-] & More & ->).
destruct(returned_decl _ _ _ _ _ _ _ More) as (i & fin & Read & E & ->).
assert (Eq:eval (set_var (strlit "p") (ValWord(n2w 0)) (set_var (strlit "nodes") (ValWord nodes) s)) (table_slot 56)=eval s (table_slot 56)) by
(unfold table_slot;cbn [eval extra.OPT_MMAP set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
rewrite Eq,Root in Read;injection Read as <-.
set (entry:=walk_entry s nodes root) in *.
destruct(seq_return_after _ _ _ _ _ (@insert_walk_no_return F) E) as (u & Loop & Tail).
destruct(insertion_terminal_stop entry u nodes root d tag (n2w 0) ltac:(apply bind_other;[discriminate|apply bind_other;[discriminate|apply bind_same]]) (bind_same _ _ _)
ltac:(apply bind_other;[discriminate|apply bind_same]) ltac:(repeat(apply bind_other;[discriminate|]);exact D) Tag Cut Loop) as (N & P).
exists u,fin;split;[exact N|split;[exact P|]].
pose proof(proj1(walk_preserves_sound (strlit "t") insert_loop eq_refl entry u _ Loop) I) as Obs.
split;[exact(f_equal fst Obs)|split;[|split;[exact Tail|reflexivity]]].
intros key Safe Ns ND PD;pose proof(proj1(walk_preserves_sound key insert_loop Safe entry u _ Loop) I) as Keep.
pose proof (f_equal snd Keep) as K;change (FLOOKUP(locals u) key=FLOOKUP(locals entry) key) in K.
rewrite K;unfold entry,walk_entry;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;repeat destruct(decide _);congruence.
Qed.
End Qz58b.

Module Qz58c.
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
Import Qz7 Qz2a Qz7b Qzce Qz17 Qz1f Qzc Qz10 Qz3 Qz1 Qzbc Qzfe Qz3c Qz5 Qz27 Qz4d Qzd2.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz18 Qz176 Qz6 Qzf Qz49 Qz2.
Import Qz549 Qz178.
Import Qz54a Qz54c.
Import Qz54e Qz54f Qz159 Qz3e.
Import Qz550 Qz50 Qz54b Qz551.
Lemma skipped_byte_equal {F} (s t:state 64 F) a b i:
has_word s(strlit "a")a ->has_word s(strlit "b")b ->has_word s(strlit "i")(n2w i) ->
evaluate(diff_body,s)=(None,t) ->loaded_byte s(a+n2w i)%w=loaded_byte s(b+n2w i)%w.
Proof.
intros A B I Body;pose proof Body as Run;rewrite diff_structure in Run.
destruct(normal_decl _ _ _ _ _ _ Run) as (v & fin & Read & _).
destruct(diff_loaded_pair s a b i v A B I Read) as (x & y & X & Y & ->).
rewrite X,Y;destruct(decide(x=y)) as [->|D];[reflexivity|exfalso].
exact(different_byte_exits s t _ (byte_xor_range x y D) Read Body).
Qed.
Lemma frame_loaded_byte {F} (s t:state 64 F) addr:state_frame s=state_frame t ->loaded_byte s addr=loaded_byte t addr.
Proof. intro Fr;unfold loaded_byte;f_equal;[exact(f_equal (@memory 64 F) Fr)|exact(f_equal (@memaddrs 64 F) Fr)|exact(f_equal (@be 64 F) Fr)]. Qed.
Definition first_key_split {F} (s:state 64 F) a b size (v:panSem.v 64):=
exists i j x y,i<size /\ j<8 /\ loaded_byte s(a+n2w i)%w=Some x /\loaded_byte s(b+n2w i)%w=Some y /\
v=ValWord(n2w(i*8+j)) /\ byte_hit(w2n x)j<>byte_hit(w2n y)j /\
(forall k,k<j ->byte_hit(w2n x)k=byte_hit(w2n y)k) /\
(forall k,k<i ->loaded_byte s(a+n2w k)%w=loaded_byte s(b+n2w k)%w).
Lemma scan_first_split {F} (base s t:state 64 F) a b i size ret:
code s=guest_table ->state_frame s=state_frame base ->has_word s(strlit "a")a ->has_word s(strlit "b")b ->
i<=size ->size<dimword 64 ->cursor s(strlit "i")(strlit "key_len") i size ->
(forall k,k<i ->loaded_byte base(a+n2w k)%w=loaded_byte base(b+n2w k)%w) ->
evaluate(While diff_guard diff_body,s)=(Some(panSem.Return ret),t) ->first_key_split base a b size ret.
Proof.
remember(clock s) as fuel;revert s Heqfuel i;induction fuel as [fuel IH] using(well_founded_induction N.lt_wf_0).
intros s -> i Code Frame A B Bound Fit (I & L) Prefix Run.
assert(G:eval s diff_guard=Some(ValWord(if i<?size then n2w 1 else n2w 0))).
{ cbn [diff_guard local_arg eval];rewrite I,L;cbn [ValWord word_cmp];rewrite word_lo_w2n,!w2n_n2w,!N.mod_small by lia;reflexivity. }
rewrite evaluate_eqn in Run;cbn [evaluate_body] in Run;rewrite G in Run;destruct(N.ltb_spec i size) as [Go|Stop];[|discriminate Run].
cbn [ValWord] in Run;change(negb(bool_decide((n2w 1:word 64)=n2w 0))) with true in Run.
destruct(clock s=?0) eqn:Z;[discriminate Run|apply N.eqb_neq in Z];rewrite fix_clock_evaluate in Run.
pose proof(diff_effect (F:=F) (strlit "i") (fun w=>(w+n2w 1)%w) ltac:(discriminate) ltac:(discriminate) eq_refl
(acts_checked (strlit "i") advance_byte 1 eq_refl) (dec_clock s) _ I) as Inc.
destruct(evaluate(diff_body,dec_clock s)) as [[rr|] u] eqn:Body;[destruct rr|];try discriminate Run;try contradiction.
- injection Run as -> _;destruct(returning_byte_split (dec_clock s) u a b i ret A B I Body) as (x & y & j & X & Y & J & V & D & Earlier).
exists i,j,x,y;assert(Eq:forall addr,loaded_byte s addr=loaded_byte base addr) by
(intro addr;unfold loaded_byte;f_equal;[exact(f_equal (@memory 64 F) Frame)|exact(f_equal (@memaddrs 64 F) Frame)|exact(f_equal (@be 64 F) Frame)]).
change(loaded_byte s(a+n2w i)%w=Some x) in X;change(loaded_byte s(b+n2w i)%w=Some y) in Y;rewrite Eq in X,Y;repeat split;assumption.
- pose proof(@read_only_observation F _ (fun y=>y) (fun _=>false) ltac:(intros f Bad;discriminate Bad) diff_body eq_refl (dec_clock s) u _ Code Body) as Fu.
pose proof(evaluate_clock _ _ _ _ Body) as Cl;cbn [clock dec_clock set_clock] in Cl;rewrite word_add_n2w in Inc.
assert(Extended:forall k,k<i+1 ->loaded_byte base(a+n2w k)%w=loaded_byte base(b+n2w k)%w).
{ intros k K;destruct(N.eq_dec k i) as [->|];[|apply Prefix;lia].
rewrite <-!(frame_loaded_byte (dec_clock s) base _ Frame);exact(skipped_byte_equal (dec_clock s) u a b i A B I Body). }
apply(IH (clock u) ltac:(lia) u eq_refl (i+1) (eq_trans(evaluate_code_invariant _ _ _ _ Body) Code) (eq_trans Fu Frame));
try lia;try exact Extended;try exact Run;unfold cursor,has_word in *;try split;try exact Inc;
first[rewrite(framed_sound (strlit "a") diff_body eq_refl _ _ _ Body Logic.I);exact A
|rewrite(framed_sound (strlit "b") diff_body eq_refl _ _ _ Body Logic.I);exact B
|rewrite(framed_sound (strlit "key_len") diff_body eq_refl _ _ _ Body Logic.I);exact L].
Qed.
Theorem different_first_key_split {F} (s t:state 64 F) a b hit size ret:
code s=guest_table ->has_word s(strlit "a")a ->has_word s(strlit "b")b ->hit<size ->byte_witness s a b hit ->
has_word s (strlit "key_len") (n2w size) -> size*8<dimword 64 ->
evaluate(function_body guestFn_htab_first_diff,s)=(Some(panSem.Return ret),t) ->
first_key_split s a b size ret.
Proof.
intros Code A B Hit Witness L Fit E;destruct (returned_decl _ _ _ _ _ _ _ E) as (zero & u & [= <-] & Body & _).
set (entry:=set_var (strlit "i") (ValWord(n2w 0)) s) in *.
assert (Cur:cursor entry (strlit "i") (strlit "key_len") 0 size) by
(unfold cursor,entry,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto).
change (evaluate(Seq(While diff_guard diff_body) (panLang.Return(Panop Mul[Var Local(strlit "key_len");Const(n2w 8)])),entry)=(Some(panSem.Return ret),u)) in Body.
rewrite evaluate_eqn in Body;cbn [evaluate_body] in Body;rewrite fix_clock_evaluate in Body.
destruct (evaluate(While diff_guard diff_body,entry)) as [[o|] v] eqn:Loop.
- injection Body as -> _;eapply(scan_first_split s entry v a b 0 size _ Code eq_refl);[apply bind_other;[discriminate|exact A]|apply bind_other;[discriminate|exact B]|lia|lia|exact Cur|intros;lia|exact Loop].
- exfalso;eapply(different_byte_loop s entry v a b 0 hit size Code eq_refl Witness);[apply bind_other;[discriminate|exact A]|apply bind_other;[discriminate|exact B]|apply N.le_0_l|exact Hit|lia|exact Cur|exact Loop].
Qed.
End Qz58c.

Module Qz58d.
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
Import Qz3 Qz1 Qz5 Qz63 Qzc Qz10 Qz160 Qz17b Qz170 Qz17 Qz7d Qz107 Qz153 Qzdb Qz7f.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz162 Qz15d Qz46 Qz4b Qz4c Qz4d Qz49 Qz8c Qz7f Qz3c Qz5 Qz3 Qz15f Qz15b Qz64 Qz159 Qz1b Qze5 Qz17e Qz93 Qza4.
Import Qz15e Qza5 Qz17b Qz17c Qz17f.
Import Qz180.
Import Qz181 Qz17d.
Import Qz157 Qz15c.
Import Qz183 Qz182.
Import Qz184 Qz185.
Import Qz186 Qz518 Qz519.
Import Qz7 Qz18.
Import Qz51a.
Import Qz526.
Import Qz554 Qz187 Qz15a.

Import Qz557.
Import Qz188 Qz178 Qz176 Qz179 Qz2d Qz154 Qz2a Qz50 Qz3e.
Import Qz55f Qz558 Qz551 Qz55d.
Import Qz549 Qz54b Qz54c.
Import Qz58c Qz560.
Lemma prefix_split_continuation {F} (s t:state 64 F) tail a b size ret:
mapped s ->has_word s(strlit "key")b ->eval s existing_key_address=Some(ValWord a) ->
has_word s(strlit "klen")(n2w size) ->size*8<dimword 64 ->different_keys s a b size ->
evaluate(first_difference_call tail,s)=(Some(panSem.Return ret),t) ->
exists d fuel fin,w2n d<size*8 /\ key_bit s a d<>key_bit s b d /\
(exists side:bool,key_bit s b d=Some side /\key_bit s a d=Some(negb side)) /\
(forall q,w2n q<w2n d ->key_bit s a q=key_bit s b q) /\
evaluate(tail,set_clock fuel(set_var(strlit "d")(ValWord d)s))=(Some(panSem.Return ret),fin) /\
state_frame t=state_frame fin.
Proof.
intros M B A Len Fit D Run;destruct(returned_bind_state _ _ _ _ _ _ _ _ Run) as (vs & pc & ls & sh & val & z & fin & Args & Look & Call & Tail & ->).
cbn [extra.OPT_MMAP] in Args;change(eval s(Var Local(strlit "key"))=Some(ValWord b)) in B;
change(eval s(Var Local(strlit "klen"))=Some(ValWord(n2w size))) in Len;rewrite B,A,Len in Args;injection Args as <-.
unfold lookup_code in Look;rewrite(proj1 M),(proj1 database_declarations) in Look;
destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st) in * end.
destruct D as (j & x & y & Small & X & Y & Diff).
destruct(different_first_key_split entry z b a j size val (proj1 M) eq_refl eq_refl Small
(mismatching_loaded_bytes entry b a j y x Y X ltac:(congruence)) eq_refl Fit Call)
as (i & k & u & w & Inside & K & U & W & -> & Dist & Earlier & Bytes).
set(d:=n2w(i*8+k):word 64) in *.
assert(Whole:w2n d=i*8+k) by(unfold d;rewrite w2n_n2w,N.mod_small;[reflexivity|lia]).
assert(Bit:key_bit s a d<>key_bit s b d).
{ unfold key_bit;rewrite Whole;replace ((i*8+k)/8) with i by (apply N.div_unique with k;lia).
replace ((i*8+k) mod 8) with k by(apply N.mod_unique with i;lia).
change(loaded_byte s(b+n2w i)%w=Some u) in U;change(loaded_byte s(a+n2w i)%w=Some w) in W;
rewrite U,W;cbn;congruence. }
assert(Sides:exists side:bool,key_bit s b d=Some side /\key_bit s a d=Some(negb side)).
{ exists(byte_hit(w2n u)k);unfold key_bit;rewrite Whole;replace ((i*8+k)/8) with i by(apply N.div_unique with k;lia);
replace ((i*8+k) mod 8) with k by(apply N.mod_unique with i;lia).
change(loaded_byte s(b+n2w i)%w=Some u) in U;change(loaded_byte s(a+n2w i)%w=Some w) in W;rewrite U,W;cbn [option_map].
destruct(byte_hit(w2n u)k),(byte_hit(w2n w)k);intuition congruence. }
assert(Prefix:forall q,w2n q<w2n d ->key_bit s a q=key_bit s b q).
{ intros q Low;rewrite Whole in Low;pose proof(N.div_mod (w2n q) 8 ltac:(discriminate)) as Decomp;
pose proof(N.mod_lt(w2n q)8 ltac:(discriminate)) as SmallBit.
unfold key_bit;destruct(N.eq_dec (w2n q/8) i) as [EqI|Ne].
- rewrite EqI;change(loaded_byte s(b+n2w i)%w=Some u) in U;change(loaded_byte s(a+n2w i)%w=Some w) in W;
rewrite W,U;cbn [option_map];f_equal;symmetry;apply Earlier;lia.
- specialize(Bytes (w2n q/8) ltac:(lia));change(loaded_byte s(b+n2w(w2n q/8))%w=loaded_byte s(a+n2w(w2n q/8))%w) in Bytes;rewrite Bytes;reflexivity. }
pose proof(@read_only_observation F _ (fun w=>w) (fun _=>false) ltac:(intros f Bad;discriminate Bad)
(function_body guestFn_htab_first_diff) eq_refl entry z _ (proj1 M) Call) as Frame.
lazymatch type of Tail with evaluate(_,?st)=_=>set(cont:=st) in Tail end.
assert(Eq:cont=set_clock(clock cont)(set_var(strlit "d")(ValWord d)s)) by(apply recover_clock;[reflexivity|exact Frame]).
exists d,(clock cont),fin;rewrite <-Eq;split;[lia|auto 8].
Qed.
End Qz58d.

Module Qz58e.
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
Import Qz3 Qz1 Qz5 Qz63 Qzc Qz10 Qz160 Qz17b Qz170 Qz17 Qz7d Qz107 Qz153 Qzdb Qz7f.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz162 Qz15d Qz46 Qz4b Qz4c Qz4d Qz49 Qz8c Qz7f Qz3c Qz5 Qz3 Qz15f Qz15b Qz64 Qz159 Qz1b Qze5 Qz17e Qz93 Qza4.
Import Qz15e Qza5 Qz17b Qz17c Qz17f.
Import Qz180.
Import Qz181 Qz17d.
Import Qz157 Qz15c.
Import Qz183 Qz182.
Import Qz184 Qz185.
Import Qz186 Qz518 Qz519.
Import Qz7 Qz18.
Import Qz51a.
Import Qz526.
Import Qz15a.

Import Qz557.
Import Qz188 Qz178 Qz176 Qz2d Qz154 Qz2a Qz50 Qz3e.
Import Qz55f Qz558 Qz551 Qz55d.
Import Qz549 Qz54b Qz54c.
Import Qz58a Qz589 Qz586 Qz560 Qz570 Qz56f Qz179 Qz187 Qz554.
Import Qz58d.
Definition shared_key_prefix {F} (s:state 64 F) nodes live tag stored bits:=
forall i x y,live i ->tag x=bits ->tag y=bits ->
below s nodes tag bits i x ->below s nodes tag bits i y ->
forall q,w2n q<w2n(tag i) ->key_bit s(stored x)q=key_bit s(stored y)q.
End Qz58e.

Module Qz58f.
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
Import Qz3 Qz1 Qz4d Qz49 Qz5 Qz60 Qza4 Qz14e Qz19 Qz2 Qz1b Qz46 Qz8c.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz553 Qz552 Qz14f Qz3e.
Definition source_address k:exp 64:=Op Add ([Var Local(strlit "src");Var Local(strlit "i")]++
if k=?0 then [] else [Const(n2w k)]).
Lemma source_address_eval {F} (s:state 64 F) dst x k :
has_word s (strlit "src") dst -> has_word s (strlit "i") (n2w x) ->
eval s (source_address k)=Some(ValWord(dst+n2w(x+k))%w).
Proof.
intros D X;unfold source_address;destruct (N.eqb_spec k 0) as [->|Nz];cbn [eval extra.OPT_MMAP app];rewrite D,X.
- change (Some(ValWord(dst+(n2w x+n2w 0))%w)=Some(ValWord(dst+n2w(x+0))%w));rewrite (proj1 WORD_ADD_0),N.add_0_r;reflexivity.
- change (Some(ValWord(dst+(n2w x+(n2w k+n2w 0)))%w)=Some(ValWord(dst+n2w(x+k))%w));rewrite (proj1 WORD_ADD_0),word_add_n2w;reflexivity.
Qed.
Fixpoint byte_copy_block (remaining:nat)(offset step:N):prog 64:=
match remaining with
|O=>Assign Local(strlit "i")(increment(strlit "i")(n2w step))
|S n=>Seq(StoreByte(copy_address offset)(LoadByte(source_address offset)))(byte_copy_block n (offset+1) step)
end.
Lemma run_byte_block {F} count k step (initial s t:state 64 F) dst src i size:
w2n dst+size<=dimword 64 ->w2n src+size<=dimword 64 ->(w2n dst+size<=w2n src \/w2n src+size<=w2n dst) ->
i+k+N.of_nat count<=size ->Qz553.copy_prefix initial s dst src (i+k) ->
has_word s(strlit "dst")dst ->has_word s(strlit "src")src ->has_word s(strlit "i")(n2w i) ->
evaluate(byte_copy_block count k step,s)=(None,t) ->
Qz553.copy_prefix initial t dst src (i+k+N.of_nat count).
Proof.
revert s k;induction count as [|count IH];intros s k D S Sep Bound Prefix DB SB I Run.
- cbn [byte_copy_block] in Run;destruct(assignment_state _ _ _ _ Run) as (val & Eq & ->);rewrite N.add_0_r;exact Prefix.
- cbn [byte_copy_block] in Run;destruct(seq_done _ _ _ _ Run) as (u & Store & Tail).
assert(Next:Qz553.copy_prefix initial u dst src ((i+k)+1)).
{ eapply(advance_copy_prefix initial s u dst src size (i+k));[exact D|exact S|exact Sep|lia|exact Prefix|
exact(copy_address_eval _ _ _ _ DB I)|exact(source_address_eval _ _ _ _ SB I)|exact Store]. }
assert(Loc:forall key val,has_word s key val ->has_word u key val).
{ intros key val Value;pose proof Store as St;rewrite evaluate_eqn in St;cbn [evaluate_body] in St;
destruct(eval s (copy_address k)) as [[[addr]| | ]|];try discriminate St;
destruct(eval s (LoadByte(source_address k))) as [[[w]| | ]|];try discriminate St;
destruct(mem_store_byte _ _ _ _ _);[|discriminate St];injection St as <-;exact Value. }
replace(i+k+N.of_nat (Datatypes.S count)) with (i+(k+1)+N.of_nat count) by lia.
apply(IH u (k+1) D S Sep ltac:(lia));[replace(i+(k+1)) with (i+k+1) by lia;exact Next|apply Loc;exact DB|apply Loc;exact SB|apply Loc;exact I|exact Tail].
Qed.
End Qz58f.

Module Qz590.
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
Import Qz3 Qz1 Qz4d Qz49 Qz5 Qz60 Qza4 Qz14e Qz19 Qz2 Qz1b Qz46 Qz8c.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz553 Qz552 Qz14f Qz3e.
Import Qz58f.
Lemma byte_loop_contents {F} (initial s t:state 64 F) dst src size i full count d:
d=N.of_nat count ->0<d ->(full=false ->d=1) ->size+d<dimword 64 ->
w2n dst+size<=dimword 64 ->w2n src+size<=dimword 64 ->(w2n dst+size<=w2n src \/w2n src+size<=w2n dst) ->
let p:=byte_copy_block count 0 d in
store_body p=true ->counter_effect(strlit "i")p=Some d ->counter_effect(strlit "n")p=Some 0 ->
counter_effect(strlit "dst")p=Some 0 ->counter_effect(strlit "src")p=Some 0 ->
i<=size ->cursor s(strlit "i")(strlit "n")i size ->has_word s(strlit "dst")dst ->has_word s(strlit "src")src ->
Qz553.copy_prefix initial s dst src i ->
evaluate(While(chunk_guard(strlit "i")(strlit "n")d full)p,s)=(None,t) ->
exists j,j<=size /\size<j+d /\cursor t(strlit "i")(strlit "n")j size /\has_word t(strlit "dst")dst /\
has_word t(strlit "src")src /\Qz553.copy_prefix initial t dst src j.
Proof.
intros Size Pos Unit Fit D S Sep p Ordinary Step Len Out Inp.
remember(size-i) as remaining;revert i Heqremaining s;induction remaining as [rem IH] using(well_founded_induction N.lt_wf_0).
intros i -> s Bound Cur DB SB Prefix Run;rewrite evaluate_eqn in Run;cbn [evaluate_body] in Run.
rewrite(chunk_guard_eval _ _ _ _ full i size Cur Bound Fit Unit) in Run.
destruct(N.leb_spec(i+d)size) as [Go|Stop].
2:{ injection Run as <-;exists i;auto 8 with arith. }
destruct(clock s=?0);[discriminate Run|];rewrite fix_clock_evaluate in Run.
destruct(evaluate(p,dec_clock s)) as [[r|] u] eqn:Body.
{ pose proof(stores_finish p (dec_clock s) Ordinary) as R;rewrite Body in R;destruct r;contradiction || discriminate Run. }
destruct Cur as (I & N);pose proof(run_byte_block count 0 d initial (dec_clock s) u dst src i size D S Sep ltac:(lia)
ltac:(rewrite N.add_0_r;exact Prefix) DB SB I Body) as New;rewrite N.add_0_r,<-Size in New.
pose proof(counter_effect_sound _ _ _ Step (dec_clock s) _ I) as I';rewrite Body in I';cbn [effect_post] in I';rewrite word_add_n2w in I'.
assert(Keep:forall key w,counter_effect key p=Some 0 ->has_word s key w ->has_word u key w).
{ intros k w C V;pose proof(counter_effect_sound _ _ _ C (dec_clock s) _ V) as Q;rewrite Body in Q;cbn [effect_post] in Q;rewrite(proj1 WORD_ADD_0) in Q;exact Q. }
exact(IH (size-(i+d)) ltac:(lia) (i+d) eq_refl u Go (conj I' (Keep _ _ Len N))(Keep _ _ Out DB)(Keep _ _ Inp SB) New Run).
Qed.
End Qz590.

Module Qz591.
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
Import Qz3 Qz1 Qz4d Qz49 Qz5 Qz60 Qza4 Qz14e Qz19 Qz2 Qz1b Qz46 Qz8c.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz553 Qz552 Qz14f Qz3e.
Import Qz58f.
Import Qz590.
Definition memcpy_bytes:=match function_body guestFn_memcpy with Dec _ _ _ (Seq _ rest)=>rest|_=>panLang.Skip end.
Theorem returning_byte_copy {F} (initial s t:state 64 F) dst src size i ret:
size+8<dimword 64 ->w2n dst+size<=dimword 64 ->w2n src+size<=dimword 64 ->
(w2n dst+size<=w2n src \/w2n src+size<=w2n dst) ->
i<=size ->cursor s(strlit "i")(strlit "n")i size ->has_word s(strlit "dst")dst ->has_word s(strlit "src")src ->
Qz553.copy_prefix initial s dst src i ->evaluate(memcpy_bytes,s)=(Some(panSem.Return ret),t) ->
Qz553.copy_prefix initial t dst src size.
Proof.
intros Fit D S Sep Bound Cur DB SB Prefix Run.
set(loop:=fun n d full=>While(chunk_guard(strlit "i")(strlit "n")d full)(byte_copy_block n 0 d)).
change(evaluate(Seq(loop 8%nat 8 true)(Seq(loop 1%nat 1 false)(panLang.Return(panLang.Const(n2w 0)))),s)=(Some(panSem.Return ret),t)) in Run.
destruct(seq_return_after _ _ _ _ _ (copy_loop_no_return _ (byte_copy_block 8 0 8) eq_refl) Run) as (u & Eight & More).
destruct(seq_return_after _ _ _ _ _ (copy_loop_no_return _ (byte_copy_block 1 0 1) eq_refl) More) as (v & One & End).
destruct(byte_loop_contents initial s u dst src size i true 8 8 eq_refl ltac:(lia) ltac:(discriminate) Fit D S Sep
eq_refl eq_refl eq_refl eq_refl eq_refl Bound Cur DB SB Prefix Eight) as (j & J & Rest & C & DU & SU & P).
destruct(byte_loop_contents initial u v dst src size j false 1 1 eq_refl ltac:(lia) ltac:(auto) ltac:(lia) D S Sep
eq_refl eq_refl eq_refl eq_refl eq_refl J C DU SU P One) as (k & K & Last & _ & _ & _ & Copy).
assert(k=size) by lia;subst k;rewrite(return_zero_state _ _ _ End);exact Copy.
Qed.
End Qz591.

Module Qz592.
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
Import Qz3 Qz1 Qz4d Qz49 Qz5 Qz60 Qza4 Qz14e Qz19 Qz2 Qz1b Qz46 Qz8c.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz553 Qz552 Qz14f Qz3e.
Import Qz58f.
Import Qz590.
Import Qz591 Qz159 Qz54c Qz560.
Definition both_aligned (dst src:word 64):=word_and(word_or dst src)(n2w 7)=n2w 0.
Definition memcpy_alignment:=match function_body guestFn_memcpy with Dec _ _ _ (Seq(If g _ _)_)=>g|_=>panLang.Const(n2w 0) end.
Lemma memcpy_alignment_eval {F} (s:state 64 F) dst src:has_word s(strlit "dst")dst ->has_word s(strlit "src")src ->
eval s memcpy_alignment=Some(ValWord(if bool_decide(both_aligned dst src) then (n2w 1:word 64) else n2w 0)).
Proof.
intros D S;let literal:=eval cbv [memcpy_alignment function_body guestFn_memcpy panLang.body] in memcpy_alignment in change memcpy_alignment with literal.
cbn [eval extra.OPT_MMAP];rewrite D,S;unfold both_aligned.
change(Some(ValWord(if bool_decide(word_and(word_or dst(word_or src(n2w 0)))(word_and(n2w 7)word_T)=n2w 0) then (n2w 1:word 64) else n2w 0))=Some(ValWord(if bool_decide(word_and(word_or dst src)(n2w 7)=n2w 0) then (n2w 1:word 64) else n2w 0))).
change(word_and(n2w 7:word 64)word_T) with (n2w 7:word 64).
assert(Eq:word_or src(n2w 0)=src) by(unfold word_or;change(w2n(n2w 0:word 64)) with 0;rewrite N.lor_0_r,n2w_w2n;reflexivity).
rewrite Eq;reflexivity.
Qed.
Theorem unaligned_memcpy_contents {F} (s t:state 64 F) dst src size ret:
~both_aligned dst src ->size+8<dimword 64 ->w2n dst+size<=dimword 64 ->w2n src+size<=dimword 64 ->
(w2n dst+size<=w2n src \/w2n src+size<=w2n dst) ->
has_word s(strlit "dst")dst ->has_word s(strlit "src")src ->has_word s(strlit "n")(n2w size) ->
evaluate(function_body guestFn_memcpy,s)=(Some(panSem.Return ret),t) ->
Qz553.copy_prefix s t dst src size.
Proof.
intros Mis Fit D S Sep DB SB Len Run;destruct(returned_decl _ _ _ _ _ _ _ Run) as (zero & last & [= <-] & R & ->).
set(entry:=set_var(strlit "i")(ValWord(n2w 0))s) in *.
change(evaluate(Seq(If memcpy_alignment (match function_body guestFn_memcpy with Dec _ _ _ (Seq(If _ p _)_)=>p|_=>panLang.Skip end)panLang.Skip)memcpy_bytes,entry)=(Some(panSem.Return ret),last)) in R.
assert(DE:has_word entry(strlit "dst")dst) by(apply bind_other;[discriminate|exact DB]).
assert(SE:has_word entry(strlit "src")src) by(apply bind_other;[discriminate|exact SB]).
rewrite evaluate_eqn in R;cbn [evaluate_body] in R;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _)) in R;cbn [evaluate_body] in R;
rewrite(memcpy_alignment_eval _ _ _ DE SE) in R.
assert(Z:bool_decide(both_aligned dst src)=false) by(unfold bool_decide;destruct(decide _);congruence).
rewrite Z in R;change(evaluate(memcpy_bytes,entry)=(Some(panSem.Return ret),last)) in R.
assert(C:cursor entry(strlit "i")(strlit "n")0 size) by(split;[apply bind_same|apply bind_other;[discriminate|exact Len]]).
exact(returning_byte_copy s entry last dst src size 0 ret Fit D S Sep (N.le_0_l _)
C DE SE (copy_prefix_empty s dst src) R).
Qed.
End Qz592.

Module Qz593.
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
Import Qz7 Qz2a Qz7b Qzce Qz17 Qz1f Qzc Qz10 Qz3 Qz1 Qzbc Qzfe Qz3c Qz5 Qz27 Qz4d Qzd2.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz18 Qz176 Qz6 Qzf Qz49 Qz2.
Import Qz549 Qz178.
Import Qz54a Qz54c.
Import Qz54e Qz54f Qz159 Qz3e.
Import Qz550 Qz50 Qz54b Qz551.
Import byte alignment.
Import Qz558 Qz4c Qz553.
Lemma word_copy_lanes {F} (s t:state 64 F) de se dst src:
aligned 3 dst ->aligned 3 src ->eval s de=Some(ValWord dst) ->eval s se=Some(ValWord src) ->
evaluate(Store de(panLang.Load One se),s)=(None,t) ->
(forall j,j<8 ->loaded_byte t(byte_offset dst j)=loaded_byte s(byte_offset src j)) /\
(forall a,byte_align a<>dst ->loaded_byte t a=loaded_byte s a).
Proof.
intros AD AS D S Run;destruct(memory s src) as [w] eqn:Cell.
assert(R:eval s(panLang.Load One se)=if classical_dec(pred_set.IN src(memaddrs s)) then Some(ValWord w) else None).
{ cbn [eval];rewrite S;cbn [ValWord mem_load mem_load_f is_wf_shape];destruct(classical_dec _);[rewrite Cell|];reflexivity. }
destruct(classical_dec(pred_set.IN src(memaddrs s))) as [Dom|Bad].
2:{ rewrite evaluate_eqn in Run;cbn [evaluate_body] in Run;rewrite D,R in Run;discriminate Run. }
destruct(stored_word _ _ _ _ _ _ D R Run) as (Dest & Hit & Miss).
destruct(evaluate_invariants _ _ _ _ Run) as (DM & _ & End & _).
split.
- intros j J;unfold byte_offset;rewrite(aligned_byte_read t dst w j AD ltac:(rewrite DM;exact Dest) Hit J),(aligned_byte_read s src w j AS Dom Cell J),End;reflexivity.
- intros a Away;unfold loaded_byte,mem_load_byte;rewrite Miss by exact Away;rewrite DM,End;reflexivity.
Qed.
End Qz593.

Module Qz594.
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
Import Qz7 Qz2a Qz7b Qzce Qz17 Qz1f Qzc Qz10 Qz3 Qz1 Qzbc Qzfe Qz3c Qz5 Qz27 Qz4d Qzd2.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz18 Qz176 Qz6 Qzf Qz49 Qz2.
Import Qz549 Qz178.
Import Qz54a Qz54c.
Import Qz54e Qz54f Qz159 Qz3e.
Import Qz550 Qz50 Qz54b Qz551.
Import byte alignment.
Import Qz558 Qz4c Qz553.
Import Qz593.
Lemma offset_add base i j:byte_offset (byte_offset base i)j=byte_offset base(i+j).
Proof. unfold byte_offset;rewrite <-WORD_ADD_ASSOC,word_add_n2w;reflexivity. Qed.
Lemma aligned_cell_index a base i: w2n base+i+8<=dimword 64 ->
byte_align a=byte_offset base i ->exists j,j<8 /\a=byte_offset base(i+j).
Proof.
intros Fit E;apply(f_equal w2n) in E;unfold byte_align in E;rewrite w2n_align,byte_offset_value in E by lia.
change(w2n a/8*8=w2n base+i) in E.
exists(w2n a mod 8);pose proof(N.mod_lt(w2n a)8 ltac:(discriminate)) as J;split;[exact J|].
apply word_eq_w2n;rewrite byte_offset_value by lia;pose proof(N.div_mod(w2n a)8 ltac:(discriminate));lia.
Qed.
Theorem advance_word_prefix {F} (initial s t:state 64 F) dst src size i de se:
w2n dst+size<=dimword 64 ->w2n src+size<=dimword 64 ->
(w2n dst+size<=w2n src \/w2n src+size<=w2n dst) ->i+8<=size ->copy_prefix initial s dst src i ->
aligned 3(byte_offset dst i) ->aligned 3(byte_offset src i) ->
eval s de=Some(ValWord(byte_offset dst i)) ->eval s se=Some(ValWord(byte_offset src i)) ->
evaluate(Store de(panLang.Load One se),s)=(None,t) ->copy_prefix initial t dst src(i+8).
Proof.
intros D S Sep Room (Old & Else) AD AS DE SE Run.
destruct(word_copy_lanes _ _ _ _ _ _ AD AS DE SE Run) as (Lanes & Outside).
assert(Cell:forall a,byte_align a=byte_offset dst i ->exists j,j<8 /\a=byte_offset dst(i+j))
by(intros;apply aligned_cell_index;lia || assumption).
split.
- intros j J;destruct(N.lt_ge_cases j i) as [Before|After].
+ rewrite Outside;[apply Old;exact Before|intro E;destruct(Cell _ E) as (k & K & Eq);apply(f_equal w2n) in Eq;rewrite !byte_offset_value in Eq by lia;lia].
+ assert(J':j=i+(j-i)) by lia;pose proof(Lanes(j-i)ltac:(lia)) as Lane;rewrite !offset_add,<-J' in Lane.
rewrite Lane;apply Else;intros k K Eq;apply(f_equal w2n) in Eq;rewrite !byte_offset_value in Eq by lia;lia.
- intros a Away;rewrite Outside;[apply Else;intros k K;apply Away;lia|intro E;destruct(Cell _ E) as (k & K & Eq);apply(Away(i+k)ltac:(lia));exact Eq].
Qed.
End Qz594.

Module Qz595.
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
Import Qz3 Qz1 Qz4d Qz49 Qz5 Qz60 Qza4 Qz14e Qz19 Qz2 Qz1b Qz46 Qz8c.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz553 Qz552 Qz14f Qz3e.
Import alignment.
Import Qz594 Qz58f Qz528.
Lemma aligned_offset base j:aligned 3 base ->j mod 8=0 ->w2n base+j<dimword 64 ->aligned 3(byte_offset base j).
Proof. intros A J Fit;apply aligned_iff in A;apply aligned_iff;change(w2n base mod 8=0) in A;
change(w2n(byte_offset base j) mod 8=0);rewrite byte_offset_value by exact Fit;rewrite N.Div0.add_mod,A,J;reflexivity. Qed.
Fixpoint word_copy_block (remaining:nat)(offset step:N):prog 64:=
match remaining with
|O=>Assign Local(strlit "i")(increment(strlit "i")(n2w step))
|S n=>Seq(Store(copy_address offset)(panLang.Load One(source_address offset)))(word_copy_block n (offset+8) step)
end.
Lemma run_word_block {F} count k step (initial s t:state 64 F) dst src i size:
w2n dst+size<=dimword 64 ->w2n src+size<=dimword 64 ->(w2n dst+size<=w2n src \/w2n src+size<=w2n dst) ->
aligned 3 dst ->aligned 3 src ->(i+k) mod 8=0 ->i+k+8*N.of_nat count<=size ->Qz553.copy_prefix initial s dst src (i+k) ->
has_word s(strlit "dst")dst ->has_word s(strlit "src")src ->has_word s(strlit "i")(n2w i) ->
evaluate(word_copy_block count k step,s)=(None,t) ->
Qz553.copy_prefix initial t dst src (i+k+8*N.of_nat count).
Proof.
revert s k;induction count as [|count IH];intros s k D S Sep AD AS Off Bound Prefix DB SB I Run.
- cbn [word_copy_block] in Run;destruct(assignment_state _ _ _ _ Run) as (val & Eq & ->);change(Qz553.copy_prefix initial s dst src(i+k+0));rewrite N.add_0_r;exact Prefix.
- cbn [word_copy_block] in Run;destruct(seq_done _ _ _ _ Run) as (u & Store & Tail).
assert(Next:Qz553.copy_prefix initial u dst src ((i+k)+8)).
{ eapply(advance_word_prefix initial s u dst src size (i+k));[exact D|exact S|exact Sep|lia|exact Prefix|apply aligned_offset;assumption || lia|apply aligned_offset;assumption || lia|
exact(copy_address_eval _ _ _ _ DB I)|exact(source_address_eval _ _ _ _ SB I)|exact Store]. }
assert(Loc:forall key val,has_word s key val ->has_word u key val).
{ intros key val Value;unfold has_word;rewrite(proj1(store_keeps_bindings _ _ _ _ Store));exact Value. }
replace(i+k+8*N.of_nat (Datatypes.S count)) with (i+(k+8)+8*N.of_nat count) by lia.
apply(IH u (k+8) D S Sep AD AS ltac:(lia) ltac:(lia));[replace(i+(k+8)) with (i+k+8) by lia;exact Next|apply Loc;exact DB|apply Loc;exact SB|apply Loc;exact I|exact Tail].
Qed.
End Qz595.

Module Qz596.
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
Import Qz3 Qz1 Qz4d Qz49 Qz5 Qz60 Qza4 Qz14e Qz19 Qz2 Qz1b Qz46 Qz8c.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz553 Qz552 Qz14f Qz3e.
Import Qz595.
Import alignment.
Lemma word_loop_contents {F} (initial s t:state 64 F) dst src size i count d:
d=8*N.of_nat count ->0<d ->aligned 3 dst ->aligned 3 src ->size+d<dimword 64 ->
w2n dst+size<=dimword 64 ->w2n src+size<=dimword 64 ->(w2n dst+size<=w2n src \/w2n src+size<=w2n dst) ->
let p:=word_copy_block count 0 d in
store_body p=true ->counter_effect(strlit "i")p=Some d ->counter_effect(strlit "n")p=Some 0 ->
counter_effect(strlit "dst")p=Some 0 ->counter_effect(strlit "src")p=Some 0 ->
i mod 8=0 ->i<=size ->cursor s(strlit "i")(strlit "n")i size ->has_word s(strlit "dst")dst ->has_word s(strlit "src")src ->
Qz553.copy_prefix initial s dst src i ->
evaluate(While(chunk_guard(strlit "i")(strlit "n")d true)p,s)=(None,t) ->
exists j,j mod 8=0 /\j<=size /\size<j+d /\cursor t(strlit "i")(strlit "n")j size /\has_word t(strlit "dst")dst /\
has_word t(strlit "src")src /\Qz553.copy_prefix initial t dst src j.
Proof.
intros Size Pos AD AS Fit D S Sep p Ordinary Step Len Out Inp.
remember(size-i) as remaining;revert i Heqremaining s;induction remaining as [rem IH] using(well_founded_induction N.lt_wf_0).
intros i -> s Off Bound Cur DB SB Prefix Run;rewrite evaluate_eqn in Run;cbn [evaluate_body] in Run.
rewrite(chunk_guard_eval _ _ _ _ true i size Cur Bound Fit ltac:(discriminate)) in Run.
destruct(N.leb_spec(i+d)size) as [Go|Stop].
2:{ injection Run as <-;exists i;split;[exact Off|auto 8 with arith]. }
destruct(clock s=?0);[discriminate Run|];rewrite fix_clock_evaluate in Run.
destruct(evaluate(p,dec_clock s)) as [[r|] u] eqn:Body.
{ pose proof(stores_finish p (dec_clock s) Ordinary) as R;rewrite Body in R;destruct r;contradiction || discriminate Run. }
destruct Cur as (I & N);pose proof(run_word_block count 0 d initial (dec_clock s) u dst src i size D S Sep AD AS ltac:(rewrite N.add_0_r;exact Off) ltac:(lia)
ltac:(rewrite N.add_0_r;exact Prefix) DB SB I Body) as New;rewrite N.add_0_r,<-Size in New.
pose proof(counter_effect_sound _ _ _ Step (dec_clock s) _ I) as I';rewrite Body in I';cbn [effect_post] in I';rewrite word_add_n2w in I'.
assert(Keep:forall key w,counter_effect key p=Some 0 ->has_word s key w ->has_word u key w).
{ intros k w C V;pose proof(counter_effect_sound _ _ _ C (dec_clock s) _ V) as Q;rewrite Body in Q;cbn [effect_post] in Q;rewrite(proj1 WORD_ADD_0) in Q;exact Q. }
exact(IH (size-(i+d)) ltac:(lia) (i+d) eq_refl u ltac:(lia) Go (conj I' (Keep _ _ Len N))(Keep _ _ Out DB)(Keep _ _ Inp SB) New Run).
Qed.
End Qz596.

Module Qz597.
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
Import Qz3 Qz1 Qz4d Qz49 Qz5 Qz60 Qza4 Qz14e Qz19 Qz2 Qz1b Qz46 Qz8c.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz553 Qz552 Qz14f Qz3e.
Import Qz58f.
Import Qz590.
Import Qz591 Qz159 Qz54c Qz560.
Import alignment.
Import Qz592 Qz596 Qz595 Qz11f.
Lemma aligned_copy_operands dst src:both_aligned dst src ->aligned 3 dst /\aligned 3 src.
Proof.
unfold both_aligned;rewrite WORD_RIGHT_AND_OVER_OR;intro H;destruct(word_or_zero _ _ H) as (L & R).
assert(A:forall x:word 64,word_and x(n2w 7)=n2w 0 ->aligned 3 x).
{ intros x E;apply aligned_iff;change(w2n x mod 8=0);unfold word_and in E;
change(w2n(n2w 7:word 64)) with (N.ones 3) in E;rewrite N.land_ones in E;apply(f_equal w2n) in E;rewrite w2n_n2w in E;
change((w2n x mod 8) mod dimword 64=0) in E;rewrite N.mod_small in E;[exact E|pose proof(N.mod_lt(w2n x)8 ltac:(discriminate));change(dimword 64) with 18446744073709551616;lia]. }
split;auto.
Qed.
Theorem memcpy_contents {F} (s t:state 64 F) dst src size ret:
size+32<dimword 64 ->w2n dst+size<=dimword 64 ->w2n src+size<=dimword 64 ->
(w2n dst+size<=w2n src \/w2n src+size<=w2n dst) ->
has_word s(strlit "dst")dst ->has_word s(strlit "src")src ->has_word s(strlit "n")(n2w size) ->
evaluate(function_body guestFn_memcpy,s)=(Some(panSem.Return ret),t) ->
Qz553.copy_prefix s t dst src size.
Proof.
intros Fit D S Sep DB SB Len Run;destruct(decide(both_aligned dst src)) as [Align|Mis].
2:{ exact(unaligned_memcpy_contents s t dst src size ret Mis ltac:(lia) D S Sep DB SB Len Run). }
destruct(aligned_copy_operands _ _ Align) as (AD & AS).
destruct(returned_decl _ _ _ _ _ _ _ Run) as (zero & last & [= <-] & R & ->).
set(entry:=set_var(strlit "i")(ValWord(n2w 0))s) in *.
set(loop:=fun n d=>While(chunk_guard(strlit "i")(strlit "n")d true)(word_copy_block n 0 d)).
change(evaluate(Seq(If memcpy_alignment (Seq(loop 4%nat 32)(loop 1%nat 8))panLang.Skip)memcpy_bytes,entry)=(Some(panSem.Return ret),last)) in R.
assert(DE:has_word entry(strlit "dst")dst) by(apply bind_other;[discriminate|exact DB]).
assert(SE:has_word entry(strlit "src")src) by(apply bind_other;[discriminate|exact SB]).
assert(C:cursor entry(strlit "i")(strlit "n")0 size) by(split;[apply bind_same|apply bind_other;[discriminate|exact Len]]).
rewrite evaluate_eqn in R;cbn [evaluate_body] in R;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _)) in R;cbn [evaluate_body] in R;
rewrite(memcpy_alignment_eval _ _ _ DE SE) in R.
assert(Z:bool_decide(both_aligned dst src)=true) by(apply bool_decide_spec;exact Align);rewrite Z in R.
cbn [ValWord] in R;change(negb(bool_decide((n2w 1:word 64)=n2w 0))) with true in R;cbn iota in R.
destruct(evaluate(Seq(loop 4%nat 32)(loop 1%nat 8),entry)) as [[res|] u] eqn:W.
- injection R as -> _;destruct(seq_return_after _ _ _ _ _ (copy_loop_no_return _ (word_copy_block 4 0 32) eq_refl) W) as (m & _ & Bad);exfalso;exact(copy_loop_no_return _ (word_copy_block 1 0 8) eq_refl _ _ _ Bad).
- destruct(seq_done _ _ _ _ W) as (v & Big & Small).
destruct(word_loop_contents s entry v dst src size 0 4 32 eq_refl ltac:(lia) AD AS Fit D S Sep
eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl (N.le_0_l _) C DE SE (copy_prefix_empty _ _ _) Big)
as (i & I & Bound & _ & Ci & Di & Si & Pi).
destruct(word_loop_contents s v u dst src size i 1 8 eq_refl ltac:(lia) AD AS ltac:(lia) D S Sep
eq_refl eq_refl eq_refl eq_refl eq_refl I Bound Ci Di Si Pi Small)
as (j & _ & J & _ & Cj & Dj & Sj & Pj).
exact(returning_byte_copy s u last dst src size j ret ltac:(lia) D S Sep J Cj Dj Sj Pj R).
Qed.
End Qz597.

Module Qz598.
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
Import Qz3 Qz1 Qz4d Qz49 Qz5 Qz60 Qza4 Qz14e Qz19 Qz2 Qz1b Qz46 Qz8c.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz14f Qza4 Qzc Qz10 Qz91 Qzd2 Qz14b Qz15b Qz153 Qz15c Qz7f Qzdb.
Import Qz15f Qz597 Qz553 Qz54c Qz560.
Lemma copy_call_contents {F} (s t:state 64 F) de se len dst src size:
code s=guest_table ->eval s de=Some(ValWord dst) ->eval s se=Some(ValWord src) ->eval s len=Some(ValWord(n2w size)) ->
size+32<dimword 64 ->w2n dst+size<=dimword 64 ->w2n src+size<=dimword 64 ->
(w2n dst+size<=w2n src \/ w2n src+size<=w2n dst) ->
evaluate(copy_call de se len,s)=(None,t) ->Qz553.copy_prefix s t dst src size.
Proof.
intros C D S Len Fit DR SR Sep E;unfold copy_call in E;rewrite evaluate_eqn in E;cbn [evaluate_body extra.OPT_MMAP] in E.
rewrite D,S,Len in E;cbn [option.OPTION_BIND Basics.compose] in E;unfold lookup_code in E;rewrite C,(proj2 scan_code_lookup) in E;destruct (_ && _)%bool in E;try discriminate E.
destruct (clock s=?0) in E;try discriminate E;rewrite fix_clock_evaluate in E.
lazymatch type of E with context[evaluate(_,?st)]=>set (entry:=st) in E end.
destruct (evaluate(function_body guestFn_memcpy,entry)) as [[r|] u] eqn:R;try discriminate E;destruct r;try discriminate E.
destruct (negb _) in E;try discriminate E;injection E as <-.
exact(memcpy_contents entry u dst src size _ Fit DR SR Sep eq_refl eq_refl eq_refl R).
Qed.
Definition slot_address keys (idx:word 64) stride:=byte_offset keys(w2n idx*stride).
Theorem leaf_copy_contents {F} (s t:state 64 F) tab keys idx stride size key:
code s=guest_table ->has_word s(strlit "t")tab ->has_word s(strlit "key")key ->
memaddrs s(tab+n2w 32)%w ->gas_cell s tab 32=Word keys ->
has_word s(strlit "n")idx ->has_word s(strlit "stride")(n2w stride) ->has_word s(strlit "klen")(n2w size) ->
size+32<dimword 64 ->w2n(slot_address keys idx stride)+size<=dimword 64 ->w2n key+size<=dimword 64 ->
(w2n(slot_address keys idx stride)+size<=w2n key \/w2n key+size<=w2n(slot_address keys idx stride)) ->
evaluate(leaf_copy,s)=(None,t) ->Qz553.copy_prefix s t (slot_address keys idx stride)key size.
Proof.
intros C T K Dom H I Str L Fit DR SR Sep Run;eapply(copy_call_contents s t leaf_copy_dest (Var Local(strlit "key"))(Var Local(strlit "klen")) (slot_address keys idx stride) key size C);[|exact K|exact L|exact Fit|exact DR|exact SR|exact Sep|exact Run].
unfold leaf_copy_dest;cbn [eval extra.OPT_MMAP];rewrite(header_read_at _ _ _ _ T Dom H),I,Str.
change(Some(ValWord(keys+(idx*n2w stride+n2w 0))%w)=Some(ValWord(slot_address keys idx stride))).
unfold slot_address,byte_offset;rewrite(proj1 WORD_ADD_0),<-(n2w_w2n idx) at 1;rewrite word_mul_n2w;reflexivity.
Qed.
End Qz598.

Module Qz599.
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
Import Qz3 Qz1 Qz5 Qz63 Qzc Qz10 Qz160 Qz17b Qz170 Qz17 Qz7d Qz107 Qz153 Qzdb Qz7f.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz162 Qz15d Qz46 Qz4b Qz4c Qz4d Qz49 Qz8c Qz7f Qz3c Qz5 Qz3 Qz15f Qz15b Qz64 Qz159 Qz1b Qze5 Qz17e Qz93 Qza4.
Import Qz15e Qza5 Qz17b Qz17c Qz17f.
Import Qz180.
Import Qz181 Qz17d.
Import Qz157 Qz15c.
Import Qz183 Qz182.
Import Qz184 Qz185.
Import Qz18.

Import Qz529 Qz51c Qz53f.
Import Qz543 Qz548.
Import Qz53e Qz15a Qz535.
Import Qz563 Qz564 Qz565.
Import Qz566.
Import Qz544 Qz567.
Import Qz568 Qz547 Qz52a Qz526 Qz52b Qz186.
Import Qz58b Qz187 Qz179 Qz50.




Import Qz561 Qz589 Qz58e Qz598 Qz560.
Definition routed_index {F} (s:state 64 F) tab nodes order root size current cap live tag stored:=
indexed_rollback_table s tab nodes order root(n2w size)current cap live tag /\
partitioned_keys s nodes live tag stored(n2w(size*8)) /\shared_key_prefix s nodes live tag stored(n2w(size*8)).
End Qz599.

Module Qz59a.
Import Base Classical.
Import words.
Import lemmas.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem.
Import Qz188 Qz189 Qz183 Qz162 Qz3 Qzdb Qz7f Qz1 Qz153 Qz157 Qz159 Qz63 Qz4c Qz3c Qz49 Qz15b.
Open Scope N_scope.
Local Opaque evaluate.

Definition existing_value_address : exp 64 :=
Op Add [table_arg 40;Panop Mul [Var Local(strlit "leaf");panLang.Const(n2w 32)];panLang.Const(n2w 8)].

Lemma update_existing_header {F} (s t:state 64 F) tab nodes order cap idx value ret :
array_ranges tab nodes order cap -> w2n idx<=cap ->
eval s (table_arg 40)=Some(ValWord nodes) -> has_word s (strlit "leaf") idx ->
eval s (Var Local(strlit "value"))=Some(Val value) ->
evaluate(update_existing,s)=(Some(panSem.Return ret),t) ->
memaddrs t=memaddrs s /\ forall off,off<88 -> gas_cell t tab off=gas_cell s tab off.
Proof.
intros (Low & Room & End) Id Nodes Leaf V Run.
change (evaluate(Seq (Store existing_value_address (Var Local(strlit "value")))
(panLang.Return (panLang.Const(n2w 0))),s)=(Some(panSem.Return ret),t)) in Run.
destruct (return_after_store _ _ _ _ _ _ Run) as (u & Write & Done).
rewrite evaluate_eqn in Done;cbn [evaluate_body eval] in Done;
destruct (_<=?_) in Done;[injection Done as _ <-|discriminate Done].
assert (A:eval s existing_value_address=Some(ValWord(node_field_word nodes idx (n2w 8)))).
{ unfold existing_value_address.
cbn [eval extra.OPT_MMAP];rewrite Nodes,Leaf;reflexivity. }
assert (B:w2n tab+88<=w2n(node_field_word nodes idx (n2w 8))).
{ rewrite (bounded_node_field _ _ _ cap);[lia|pose proof(w2n_lt order);lia|exact Id|reflexivity]. } exact (proj2(header_frame_store _ _ _ _ _ _ _ A V B Write)).
Qed.
End Qz59a.

Module Qz59b.
Import Base Classical.
Import words.
Import lemmas.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Qz188 Qz189 Qz183 Qz162 Qz3 Qzdb Qz7f Qz1 Qz153 Qz157 Qz159 Qz63 Qz4c Qz3c Qz49 Qz15b.
Open Scope N_scope.
Local Opaque evaluate.

Import Qz59a Qz180 Qz15a.
Lemma update_existing_footprint {F} (s t:state 64 F) nodes idx value ret :
eval s (table_arg 40)=Some(ValWord nodes) -> has_word s (strlit "leaf") idx ->
eval s (Var Local(strlit "value"))=Some(Val value) ->
evaluate(update_existing,s)=(Some(panSem.Return ret),t) ->
memaddrs t=memaddrs s /\forall p,p<>node_field_word nodes idx(n2w 8) ->memory t p=memory s p.
Proof.
intros Nodes Leaf V Run.
change (evaluate(Seq (Store existing_value_address (Var Local(strlit "value")))
(panLang.Return (panLang.Const(n2w 0))),s)=(Some(panSem.Return ret),t)) in Run.
destruct (return_after_store _ _ _ _ _ _ Run) as (u & Write & Done).
rewrite evaluate_eqn in Done;cbn [evaluate_body eval] in Done;
destruct (_<=?_) in Done;[injection Done as _ <-|discriminate Done].
assert (A:eval s existing_value_address=Some(ValWord(node_field_word nodes idx (n2w 8)))).
{ unfold existing_value_address.
cbn [eval extra.OPT_MMAP];rewrite Nodes,Leaf;reflexivity. }
split;[exact(proj1(evaluate_invariants _ _ _ _ Write))|exact(store_scalar_other _ _ _ _ _ _ A V Write)].
Qed.

Theorem update_existing_ordered {F} (s t:state 64 F) tab nodes order cap idx value ret bits (live:word 64->Prop) tag :
array_ranges tab nodes order cap -> w2n idx<=cap -> (forall i,live i ->w2n i<=cap) ->
tag idx=bits ->ordered_nodes s nodes bits live tag ->
eval s (table_arg 40)=Some(ValWord nodes) -> has_word s (strlit "leaf") idx ->
eval s (Var Local(strlit "value"))=Some(Val value) ->
evaluate(update_existing,s)=(Some(panSem.Return ret),t) ->ordered_nodes t nodes bits live tag.
Proof.
intros (Low & Room & End) Ix Bound Leaf Order Nodes Binding Value Run.
destruct(update_existing_footprint _ _ _ _ _ _ Nodes Binding Value Run) as (Dom & Mem).
assert(Fit:w2n nodes+(cap+1)*32<=dimword 64) by (pose proof(w2n_lt order);lia).
assert(Keep:forall i off w,live i ->off<32 ->(i<>idx \/ off<>8) ->
valid_field s nodes i off w -> valid_field t nodes i off w).
{ intros i off w Alive Small Dist [V D];unfold valid_field,node_link in *;rewrite Dom;split;[|exact D].
rewrite Mem;[exact V|]. intro Eq;apply(f_equal w2n) in Eq.
assert(O:w2n(n2w off:word 64)=off) by (rewrite w2n_n2w;apply N.mod_small;change (dimword 64) with 18446744073709551616;lia).
rewrite (bounded_node_field nodes i (n2w off) cap Fit (Bound i Alive) ltac:(rewrite O;exact Small)),
(bounded_node_field nodes idx (n2w 8) cap Fit Ix ltac:(reflexivity)),O in Eq.
change(w2n(n2w 8:word 64)) with 8 in Eq.
assert(Ei:w2n i=w2n idx) by lia. apply (f_equal (@n2w 64)) in Ei;rewrite !n2w_w2n in Ei;subst idx;destruct Dist as [Ne|Ne];[contradiction|apply Ne;lia]. }
intros i Alive;destruct(Order i Alive) as (V & Width & Edges).
split.
- apply (Keep i 24 (tag i) Alive);[reflexivity|right;discriminate|exact V].
- split;[exact Width|].
intros Internal;destruct(Edges Internal) as (l & h & VL & VH & Links).
exists l,h;split;[apply (Keep i 8 l Alive ltac:(reflexivity));[left;intro E;subst i;exact(Internal Leaf)|exact VL]|].
split;[apply (Keep i 16 h Alive ltac:(reflexivity));[right;discriminate|exact VH]|exact Links].
Qed.
End Qz59b.

Module Qz59c.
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
Import Qz3 Qz1 Qz5 Qz63 Qzc Qz10 Qz160 Qz17b Qz170 Qz17 Qz7d Qz107 Qz153 Qzdb Qz7f.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz162 Qz15d Qz46 Qz4b Qz4c Qz4d Qz49 Qz8c Qz7f Qz3c Qz5 Qz3 Qz15f Qz15b Qz64 Qz159 Qz1b Qze5 Qz17e Qz93 Qza4.
Import Qz15e Qza5 Qz17b Qz17c Qz17f.
Import Qz180.
Import Qz181 Qz17d.
Import Qz157 Qz15c.
Import Qz183 Qz182.
Import Qz184 Qz185.
Import Qz18.

Import Qz529 Qz51c Qz53f.
Import Qz543 Qz548.
Import Qz53e Qz15a.
Import Qz563 Qz565.
Import Qz566.
Import Qz544 Qz567.
Import Qz568 Qz547 Qz52a Qz526 Qz52b Qz186.
Import Qz58b Qz187 Qz179 Qz50.




Import Qz561 Qz589 Qz58e Qz598 Qz560.
Import Qz564 Qz535.
Section Transport.
Context {F G:Type} (s:state 64 F)(t:state 64 G)(nodes relocated bits:word 64)(live:word 64->Prop)(tag:word 64->word 64).
Hypothesis tree:ordered_nodes s nodes bits live tag.
Definition link_frame:=forall i (side:bool),live i ->tag i<>bits ->
node_word t relocated i(if side then 16 else 8)=node_word s nodes i(if side then 16 else 8).
Lemma internal_child_live i (side:bool):live i ->tag i<>bits ->live(node_word s nodes i(if side then 16 else 8)).
Proof.
intros L N;destruct(tree i L) as (_ & _ & Edges);destruct(Edges N) as (l & h & Lf & Hf & LL & LH & _).
destruct side;[rewrite(link_value _ _ _ _ _ (proj1 Hf))|rewrite(link_value _ _ _ _ _ (proj1 Lf))];assumption.
Qed.
Lemma transport_descendant i j:link_frame ->below t relocated tag bits i j ->live i ->
live j /\below s nodes tag bits i j.
Proof.
intros Same Path;induction Path as [v|v side c leaf Internal Edge Rest IH];intro Live.
- split;[exact Live|apply below_self].
- rewrite(Same v side Live Internal) in Edge;subst c.
destruct(IH(internal_child_live v side Live Internal)) as (End & Old).
split;[exact End|eapply below_child;[exact Internal|reflexivity|exact Old]].
Qed.
Theorem transport_key_invariants stored new_stored:link_frame ->
(forall leaf q,live leaf ->tag leaf=bits ->w2n q<w2n bits ->key_bit t(new_stored leaf)q=key_bit s(stored leaf)q) ->
partitioned_keys s nodes live tag stored bits ->shared_key_prefix s nodes live tag stored bits ->
partitioned_keys t relocated live tag new_stored bits /\shared_key_prefix t relocated live tag new_stored bits.
Proof.
intros Same Keys Part Prefix;split.
- intros i side leaf Live Internal Leaf Path.
rewrite(Same i side Live Internal) in Path.
destruct(transport_descendant _ _ Same Path (internal_child_live i side Live Internal)) as (Valid & Old).
destruct(tree i Live) as (_ & Bound & _).
assert(Strict:w2n(tag i)<w2n bits) by(destruct(N.eq_dec(w2n(tag i))(w2n bits));[exfalso;apply Internal;apply word_eq_w2n;assumption|lia]).
rewrite(Keys leaf (tag i) Valid Leaf Strict);exact(Part i side leaf Live Internal Leaf Old).
- intros i x y Live X Y PX PY q Q.
destruct(transport_descendant _ _ Same PX Live) as (LX & AX);destruct(transport_descendant _ _ Same PY Live) as (LY & AY).
pose proof(proj1(proj2(tree i Live))) as Bound;rewrite(Keys x q LX X ltac:(lia)),(Keys y q LY Y ltac:(lia)).
exact(Prefix i x y Live X Y AX AY q Q).
Qed.
End Transport.
End Qz59c.

Module Qz59d.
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
Import Qz3 Qz1 Qz5 Qz63 Qzc Qz10 Qz160 Qz17b Qz170 Qz17 Qz7d Qz107 Qz153 Qzdb Qz7f.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz162 Qz15d Qz46 Qz4b Qz4c Qz4d Qz49 Qz8c Qz7f Qz3c Qz5 Qz3 Qz15f Qz15b Qz64 Qz159 Qz1b Qze5 Qz17e Qz93 Qza4.
Import Qz15e Qza5 Qz17b Qz17c Qz17f.
Import Qz180.
Import Qz181 Qz17d.
Import Qz157 Qz15c.
Import Qz183 Qz182.
Import Qz184 Qz185.
Import Qz186 Qz518 Qz519.
Import Qz7 Qz18.
Import Qz51a Qz15a Qz51d.
Import Qz545 Qz544.
Import alignment.
Import Qz538 Qz598 Qz553 Qz54c.
Theorem leaf_record_keeps_key_array {F} (s t:state 64 F) tab nodes idx bytes value pos order cap ret:
array_ranges tab nodes order cap ->w2n idx<=cap ->w2n pos<=cap ->
has_word s(strlit "t")tab ->has_word s(strlit "n")idx ->has_word s(strlit "klen")bytes ->
FLOOKUP(locals s)(strlit "value")=Some(Val value) ->
leaf_table_slot s tab 40 nodes ->leaf_table_slot s tab 24 pos ->leaf_table_slot s tab 48 order ->
evaluate(leaf_after_copy,s)=(Some(panSem.Return ret),t) ->
forall a,w2n tab+88<=w2n a ->w2n a<w2n nodes ->loaded_byte t a=loaded_byte s a.
Proof.
intros Layout BI BP T I K V Ns Count Ord Run a Low High.
pose proof(leaf_after_copy_other _ _ _ _ _ _ _ _ _ _ _ Layout BI BP T I K V Ns Count Ord Run) as Keep.
destruct Layout as (_ & Room & Limit);pose proof(w2n_lt order) as OF.
assert(Lane:w2n(byte_align a)=w2n a/8*8) by(unfold byte_align;rewrite w2n_align;reflexivity).
assert(Stay:memory t(byte_align a)=memory s(byte_align a)).
{ apply Keep.
- intros (off & In & Eq);cbn [List.In] in In;assert(B:w2n(n2w off:word 64)<32)
by(repeat destruct In as [<-|In];try contradiction;reflexivity).
apply(f_equal w2n) in Eq;rewrite(bounded_node_field nodes idx _ cap ltac:(lia) BI B) in Eq;lia.
- intro Eq;apply(f_equal w2n) in Eq;rewrite(order_slot_unsigned _ _ _ Limit BP) in Eq;lia.
- intro Eq;apply(f_equal w2n) in Eq;rewrite(frame_slot_offset tab 24 ltac:(pose proof(w2n_lt a);lia)) in Eq;lia. }
destruct(evaluate_invariants _ _ _ _ Run) as (Domain & _ & Endian & _).
unfold loaded_byte,mem_load_byte;rewrite Stay,Domain,Endian;reflexivity.
Qed.
End Qz59d.

Module Qz59e.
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
Import Qz3 Qz1 Qz5 Qz63 Qzc Qz10 Qz160 Qz17b Qz170 Qz17 Qz7d Qz107 Qz153 Qzdb Qz7f.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz162 Qz15d Qz46 Qz4b Qz4c Qz4d Qz49 Qz8c Qz7f Qz3c Qz5 Qz3 Qz15f Qz15b Qz64 Qz159 Qz1b Qze5 Qz17e Qz93 Qza4.
Import Qz15e Qza5 Qz17b Qz17c Qz17f.
Import Qz180.
Import Qz181 Qz17d.
Import Qz157 Qz15c.
Import Qz183 Qz182.
Import Qz184 Qz185.
Import Qz186 Qz518 Qz519.
Import Qz7 Qz18.
Import Qz51a Qz15a Qz51d.
Import Qz545 Qz544.
Import Qz553 Qz598 Qz59d Qz54c.
Theorem constructed_leaf_keys {F} (s t:state 64 F) tab idx size stride keys nodes order pos cap value key ret:
code s=guest_table -> has_word s (strlit "t") tab -> has_word s (strlit "n") idx ->
has_word s(strlit "key")key ->w2n key+size<=dimword 64 ->
(w2n(slot_address keys idx stride)+size<=w2n key \/w2n key+size<=w2n(slot_address keys idx stride)) ->
FLOOKUP (locals s) (strlit "value")=Some(Val value) ->
leaf_array_layout s tab idx size stride keys nodes order pos cap ->
evaluate(leaf_after_node,s)=(Some(panSem.Return ret),t) ->
(forall j,j<size ->loaded_byte t(byte_offset(slot_address keys idx stride)j)=loaded_byte s(byte_offset key j)) /\
(forall a,w2n keys<=w2n a ->w2n a<w2n nodes ->(forall j,j<size ->a<>byte_offset(slot_address keys idx stride)j) ->loaded_byte t a=loaded_byte s a).
Proof.
intros Code T I K SR Sep V (Ranges & Ix & Bound & Low & Room & Small & Len & Str & Key & Nodes & Count & Ord) Run.
destruct (returned_decl _ _ _ _ _ _ _ Run) as (len & last & Read & Tail & ->).
rewrite (header_read_at _ _ _ _ T (proj1 Len) (proj2 Len)) in Read;injection Read as <-.
set (one:=set_var (strlit "klen") (ValWord(n2w size)) s) in *.
assert (T1:has_word one (strlit "t") tab) by (apply bind_other;[discriminate|exact T]).
destruct (returned_decl _ _ _ _ _ _ _ Tail) as (w & fin & Read & Body & ->).
rewrite (header_read_at _ _ _ _ T1 (proj1 Str) (proj2 Str)) in Read;injection Read as <-.
set (two:=set_var (strlit "stride") (ValWord(n2w stride)) one) in *.
assert (T2:has_word two (strlit "t") tab) by (apply bind_other;[discriminate|exact T1]).
assert (I2:has_word two (strlit "n") idx) by (repeat (apply bind_other;[discriminate|]);exact I).
assert (K2:has_word two (strlit "klen") (n2w size)) by (apply bind_other;[discriminate|apply bind_same]).
destruct (seq_return_after _ _ _ _ _ (frame_statement_exit leaf_copy eq_refl) Body) as (u & Copy & Stores).
assert (Id:has_word two (strlit "n") (n2w(w2n idx))) by (now rewrite n2w_w2n).
destruct (leaf_key_copy two u tab keys nodes (w2n idx) stride size Code T2 (proj1 Key) (proj2 Key) Id (bind_same _ _ _) K2 Low Room ltac:(pose proof(w2n_lt nodes);lia) Small Copy) as (Lu & Hu & Upper & _).
pose proof (proj1(evaluate_invariants _ _ _ _ Copy)) as Du.
assert (Slots:forall f x,f+8<=88 -> leaf_table_slot s tab f x -> leaf_table_slot u tab f x).
{ intros f x B (D & C);split;[rewrite Du|rewrite Hu by exact B];assumption. }
assert (Vu:FLOOKUP (locals u) (strlit "value")=Some(Val value)) by (rewrite Lu;unfold two,one;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact V).
assert(Addr:w2n(slot_address keys idx stride)=w2n keys+w2n idx*stride)
by(unfold slot_address;apply byte_offset_value;pose proof(w2n_lt nodes);lia).
assert(Key2:has_word two(strlit "key")key) by(repeat(apply bind_other;[discriminate|]);exact K).
destruct(leaf_copy_contents two u tab keys idx stride size key Code T2 Key2 (proj1 Key)(proj2 Key) I2
(bind_same _ _ _) K2 Small ltac:(rewrite Addr;pose proof(w2n_lt nodes);lia) SR Sep Copy) as (Copied & Rest).
pose proof(leaf_record_keeps_key_array u fin tab nodes idx(n2w size)value pos order cap ret Ranges Ix Bound
ltac:(unfold has_word;rewrite Lu;exact T2) ltac:(unfold has_word;rewrite Lu;exact I2) ltac:(unfold has_word;rewrite Lu;exact K2) Vu
(Slots 40 _ ltac:(lia) Nodes)(Slots 24 _ ltac:(lia) Count)(Slots 48 _ ltac:(lia) Ord) Stores) as Preserve.
split.
- intros j J;set(a:=byte_offset(slot_address keys idx stride)j).
assert(Where:w2n a=w2n keys+w2n idx*stride+j) by(unfold a;rewrite byte_offset_value,Addr;pose proof(w2n_lt nodes);lia).
change(loaded_byte fin a=loaded_byte two(byte_offset key j));rewrite Preserve by lia;exact(Copied j J).
- intros a Lo Hi Outside;change(loaded_byte fin a=loaded_byte two a);rewrite Preserve by lia;exact(Rest a Outside).
Qed.
End Qz59e.

Module Qz59f.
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
Import Qz3 Qz1 Qz5 Qz63 Qzc Qz10 Qz160 Qz17b Qz170 Qz17 Qz7d Qz107 Qz153 Qzdb Qz7f.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz162 Qz15d Qz46 Qz4b Qz4c Qz4d Qz49 Qz8c Qz7f Qz3c Qz5 Qz3 Qz15f Qz15b Qz64 Qz159 Qz1b Qze5 Qz17e Qz93 Qza4.
Import Qz15e Qza5 Qz17b Qz17c Qz17f.
Import Qz180.
Import Qz181 Qz17d.
Import Qz157 Qz15c.
Import Qz183 Qz182.
Import Qz184 Qz185.
Import Qz186 Qz518 Qz519.
Import Qz7 Qz18.
Import Qz51a Qz15a Qz51d.
Import Qz545 Qz544.
Import Qz553 Qz598 Qz59d Qz54c.
Import Qz59e Qz560.
Lemma slot_lane_value keys idx stride j:
w2n keys+w2n idx*stride+j<dimword 64 ->
w2n(byte_offset(slot_address keys idx stride)j)=w2n keys+w2n idx*stride+j.
Proof.
intros Fit;unfold slot_address;assert(B:w2n(byte_offset keys(w2n idx*stride))=w2n keys+w2n idx*stride) by(apply byte_offset_value;lia).
rewrite byte_offset_value,B;lia.
Qed.
Theorem constructed_leaf_bits {F} (s t:state 64 F) tab idx size stride keys nodes order pos cap value key ret:
code s=guest_table ->has_word s(strlit "t")tab ->has_word s(strlit "n")idx ->has_word s(strlit "key")key ->
w2n key+size<=dimword 64 ->(w2n(slot_address keys idx stride)+size<=w2n key \/w2n key+size<=w2n(slot_address keys idx stride)) ->
FLOOKUP(locals s)(strlit "value")=Some(Val value) ->leaf_array_layout s tab idx size stride keys nodes order pos cap ->
size<=stride ->evaluate(leaf_after_node,s)=(Some(panSem.Return ret),t) ->
forall bit,w2n bit<size*8 ->
key_bit t(slot_address keys idx stride)bit=key_bit s key bit /\
forall old,old<>idx ->w2n keys+w2n old*stride+size<=w2n nodes ->
key_bit t(slot_address keys old stride)bit=key_bit s(slot_address keys old stride)bit.
Proof.
intros Code T I K SR Sep V Layout Width Run bit Small.
destruct(constructed_leaf_keys _ _ _ _ _ _ _ _ _ _ _ _ _ _ Code T I K SR Sep V Layout Run) as (Copy & Other).
destruct Layout as (_ & _ & _ & Header & Room & _);pose proof(w2n_lt nodes) as End.
set(j:=w2n bit/8);assert(J:j<size) by(unfold j;apply N.div_lt_upper_bound;lia).
unfold key_bit;fold j;change (slot_address keys idx stride+n2w j)%w with (byte_offset(slot_address keys idx stride)j);rewrite(Copy j J);split;[reflexivity|].
intros old Diff OldRoom;set(a:=byte_offset(slot_address keys old stride)j).
change(loaded_byte t(slot_address keys old stride+n2w j)%w) with (loaded_byte t a);change(loaded_byte s(slot_address keys old stride+n2w j)%w) with (loaded_byte s a).
assert(A:w2n a=w2n keys+w2n old*stride+j) by(unfold a;apply slot_lane_value;lia).
rewrite Other;try lia;[reflexivity|].
intros k Bound Eq;apply(f_equal w2n) in Eq;rewrite A,slot_lane_value in Eq by lia.
assert(Ne:w2n old<>w2n idx) by(intro E;apply Diff;apply word_eq_w2n;exact E).
destruct(N.lt_ge_cases(w2n old)(w2n idx));nia.
Qed.
End Qz59f.

Module Qz5a0.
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
Import Qz3 Qz1 Qz5 Qz63 Qzc Qz10 Qz160 Qz17b Qz170 Qz17 Qz7d Qz107 Qz153 Qzdb Qz7f.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz162 Qz15d Qz46 Qz4b Qz4c Qz4d Qz49 Qz8c Qz7f Qz3c Qz5 Qz3 Qz15f Qz15b Qz64 Qz159 Qz1b Qze5 Qz93 Qza4.
Import Qz15e Qza5 Qz17b Qz17c Qz17f.
Import Qz180.
Import Qz181 Qz17d.
Import Qz157 Qz15c.
Import Qz183 Qz182.
Import Qz184 Qz185.
Import Qz186.
Import Qz517.
Import Qz518 Qz16f Qz17e Qz161 Qz154 Qz50.
Import Qz520 Qz51e Qz16e Qz163 Qz524 Qz523 Qz16d.
Import Parameters.
Import Qz525 Qz52c Qz52b Qz16c.
Import Qz15a Qz533 Qz51c.
Import Qz53d Qz538 Qz535 Qz51f.
Import Qz189 Qz53e Qz59b Qz59a Qz188 Qz15b.
Lemma update_existing_indexed {F} (s t:state 64 F) tab nodes order root bytes count cap live tag idx value ret :
indexed_rollback_table s tab nodes order root bytes count cap live tag ->
live idx ->tag idx=(bytes*n2w 8)%w ->
has_word s(strlit "t")tab ->has_word s(strlit "leaf")idx ->eval s(Var Local(strlit "value"))=Some(Val value) ->
evaluate(update_existing,s)=(Some(panSem.Return ret),t) ->
indexed_rollback_table t tab nodes order root bytes count cap live tag.
Proof.
intros (R & Cap & Len & Count & Ns & Ord & Root & (Tree & Live & B & Parents) & Order) Li Tag T I V Run.
pose proof(header_read_at _ _ _ _ T (proj1 Ns)(proj2 Ns)) as Read.
pose proof(update_existing_ordered s t tab nodes order cap idx value ret _ live tag R (B _ Li) B Tag Tree Read I V Run) as NewTree.
destruct(update_existing_footprint _ _ _ _ _ _ Read I V Run) as (Dom & Mem).
destruct(update_existing_header s t tab nodes order cap idx value ret R (B _ Li) Read I V Run) as (_ & Header).
assert(Slot:forall off w,off<88 ->leaf_table_slot s tab off w ->leaf_table_slot t tab off w)
by(intros off w Small [D Old];split;[rewrite Dom;exact D|rewrite Header by exact Small;exact Old]).
pose proof R as (Lo & NR & OR).
assert(Fit:w2n nodes+(cap+1)*32<=dimword 64) by(pose proof(w2n_lt order);lia).
assert(A:w2n(node_field_word nodes idx(n2w 8))=w2n nodes+w2n idx*32+8)
by(exact(bounded_node_field nodes idx(n2w 8) cap Fit (B _ Li) ltac:(reflexivity))).
assert(Field:forall i off,live i ->off<32 ->off<>8 ->node_word t nodes i off=node_word s nodes i off).
{ intros i off Valid Small Different;unfold node_word;rewrite Mem;[reflexivity|].
intro Eq;apply(f_equal w2n) in Eq.
assert(O:w2n(n2w off:word 64)=off) by(rewrite w2n_n2w;apply N.mod_small;change(dimword 64) with 18446744073709551616;lia).
rewrite A,(bounded_node_field nodes i (n2w off) cap Fit (B _ Valid) ltac:(rewrite O;exact Small)),O in Eq;lia. }
split;[exact R|split;[exact Cap|]];do 5 (split;[apply Slot;[reflexivity|assumption]|]).
split.
- split;[exact NewTree|split;[exact Live|split;[exact B|]]].
intros i Valid Leaf;destruct(Parents i Valid Leaf) as (Position & Parent).
rewrite (Field i 16 Valid ltac:(reflexivity) ltac:(discriminate)),(Field i 0 Valid ltac:(reflexivity) ltac:(discriminate)).
split;[exact Position|];intro Diff;destruct(Parent Diff) as (VParent & Internal & G).
cbv zeta;rewrite (Field _ 0 VParent ltac:(reflexivity) ltac:(discriminate));auto.
- intros j Below;destruct(Order j Below) as (i & Entry & Valid);exists i;split;[|exact Valid].
rewrite Mem;[exact Entry|];intro Eq;apply(f_equal w2n) in Eq.
rewrite(order_slot_unsigned order j cap OR ltac:(lia)),A in Eq;pose proof(B _ Li);lia.
Qed.
End Qz5a0.

Module Qz5a1.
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
Import Qz3 Qz1 Qz5 Qz63 Qzc Qz10 Qz160 Qz17b Qz170 Qz17 Qz7d Qz107 Qz153 Qzdb Qz7f.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz162 Qz15d Qz46 Qz4b Qz4c Qz4d Qz49 Qz8c Qz7f Qz3c Qz5 Qz3 Qz15f Qz15b Qz64 Qz159 Qz1b Qze5 Qz93 Qza4.
Import Qz15e Qza5 Qz17b Qz17c Qz17f.
Import Qz180.
Import Qz181 Qz17d.
Import Qz157 Qz15c.
Import Qz183 Qz182.
Import Qz184 Qz185.
Import Qz186.
Import Qz517.
Import Qz518 Qz16f Qz17e Qz161 Qz154 Qz50.
Import Qz520 Qz51e Qz16e Qz163 Qz524 Qz523 Qz16d.
Import Parameters.
Import Qz525 Qz52c Qz52b Qz16c.
Import Qz15a Qz533 Qz51c.
Import Qz53d Qz538 Qz535 Qz51f.
Import Qz189 Qz53e Qz59b Qz59a Qz188 Qz15b.
Import alignment.
Import Qz59c Qz599 Qz58e Qz589 Qz560 Qz54d Qz598 Qz553 Qz59f Qz5a0 Qz543.
Theorem update_existing_routed {F} (s t:state 64 F) tab keys nodes order root size stride count cap live tag idx value ret:
let stored:=fun i=>slot_address keys i stride in
routed_index s tab nodes order root size count cap live tag stored ->
w2n tab+88<=w2n keys ->w2n keys+(cap+1)*stride<=w2n nodes ->size<=stride ->
live idx ->tag idx=n2w(size*8) ->
has_word s(strlit "t")tab ->has_word s(strlit "leaf")idx ->eval s(Var Local(strlit "value"))=Some(Val value) ->
evaluate(update_existing,s)=(Some(panSem.Return ret),t) ->
routed_index t tab nodes order root size count cap live tag stored.
Proof.
intros stored (Index & Part & Prefix) Low Room Size Live Leaf T I V Run.
assert(Cast:(n2w size*n2w 8)%w=(n2w(size*8):word 64)) by apply word_mul_n2w.
split;[apply(update_existing_indexed s t tab nodes order root(n2w size)count cap live tag idx value ret Index Live);[rewrite Cast;exact Leaf|exact T|exact I|exact V|exact Run]|].
destruct Index as (Ranges & Cap & Len & Count & Ns & Ord & Root & (Tree & Valid & Bounds & Parents) & Order).
rewrite Cast in Tree;pose proof(header_read_at _ _ _ _ T(proj1 Ns)(proj2 Ns)) as Read.
destruct(update_existing_footprint _ _ _ _ _ _ Read I V Run) as (_ & Mem).
apply(transport_key_invariants s t nodes nodes(n2w(size*8))live tag Tree stored stored);[| |exact Part|exact Prefix].
- intros i side Li Ne;unfold node_word;rewrite Mem;[reflexivity|intro Eq].
destruct(node_address_unique nodes order cap i idx (if side then 16 else 8) 8 (proj1(proj2 Ranges))
(Bounds _ Li)(Bounds _ Live) ltac:(destruct side;reflexivity) eq_refl Eq) as (ID & _);subst i;contradiction.
- intros leaf q Lf End Q;set(j:=w2n q/8);assert(J:j<size).
{ unfold j;apply N.Div0.div_lt_upper_bound;assert(B:w2n(n2w(size*8):word 64)<=size*8) by(rewrite w2n_n2w;apply N.Div0.mod_le);lia. }
unfold key_bit;fold j;f_equal;apply(frame_byte_from_cell _ _ _ _ _ Run);apply Mem.
refine(proj2(key_byte_away tab nodes order cap (byte_offset(stored leaf)j) Ranges _ _) idx 8 (Bounds _ Live) ltac:(lia)).
all:assert(Prod:w2n leaf*stride<=cap*stride) by(apply N.mul_le_mono_r;exact(Bounds _ Lf));
unfold stored;rewrite slot_lane_value by(pose proof(w2n_lt nodes);nia);nia.
Qed.
End Qz5a1.

Module Qz5a2.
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
Import Qz3 Qz1 Qz5 Qz63 Qzc Qz10 Qz160 Qz17b Qz170 Qz17 Qz7d Qz107 Qz153 Qzdb Qz7f.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz162 Qz15d Qz46 Qz4b Qz4c Qz4d Qz49 Qz8c Qz7f Qz3c Qz5 Qz3 Qz15f Qz15b Qz64 Qz159 Qz1b Qze5 Qz17e Qz93 Qza4.
Import Qz15e Qza5 Qz17b Qz17c Qz17f.
Import Qz180.
Import Qz181 Qz17d.
Import Qz157 Qz15c.
Import Qz183 Qz182.
Import Qz184 Qz185.
Import Qz186 Qz518 Qz519.
Import Qz7 Qz18.
Import Qz51a.
Import Qz526.
Import Qz554 Qz187 Qz15a.

Import Qz557.
Import Qz188 Qz178 Qz176 Qz179 Qz2d Qz154 Qz2a Qz50 Qz3e.
Import Qz55f Qz558 Qz551 Qz55d.
Lemma strict_difference_continuation {F} (s t:state 64 F) tail a b size ret:
mapped s ->has_word s(strlit "key")b ->eval s existing_key_address=Some(ValWord a) ->
has_word s(strlit "klen")(n2w size) ->size*8<dimword 64 ->different_keys s a b size ->
evaluate(first_difference_call tail,s)=(Some(panSem.Return ret),t) ->
exists d fuel fin,w2n d<size*8 /\
evaluate(tail,set_clock fuel(set_var(strlit "d")(ValWord d)s))=(Some(panSem.Return ret),fin) /\
state_frame t=state_frame fin.
Proof.
intros M B A Len Fit D Run;destruct(returned_bind_state _ _ _ _ _ _ _ _ Run) as (vs & pc & ls & sh & val & z & fin & Args & Look & Call & Tail & ->).
cbn [extra.OPT_MMAP] in Args;change(eval s(Var Local(strlit "key"))=Some(ValWord b)) in B;
change(eval s(Var Local(strlit "klen"))=Some(ValWord(n2w size))) in Len;rewrite B,A,Len in Args;injection Args as <-.
unfold lookup_code in Look;rewrite(proj1 M),(proj1 database_declarations) in Look;
destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st) in * end.
destruct D as (j & x & y & Small & X & Y & Diff).
destruct(first_diff_strict entry z b a j size y x val (proj1 M) eq_refl eq_refl eq_refl Small Fit Y X ltac:(congruence) Call) as (d & -> & Width).
pose proof(@read_only_observation F _ (fun w=>w) (fun _=>false) ltac:(intros f Bad;discriminate Bad)
(function_body guestFn_htab_first_diff) eq_refl entry z _ (proj1 M) Call) as Frame.
lazymatch type of Tail with evaluate(_,?st)=_=>set(cont:=st) in Tail end.
assert(Eq:cont=set_clock(clock cont)(set_var(strlit "d")(ValWord d)s)) by(apply recover_clock;[reflexivity|exact Frame]).
exists d,(clock cont),fin;rewrite <-Eq;auto.
Qed.
End Qz5a2.

Module Qz5a3.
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
Import Qz3 Qz1 Qz5 Qz63 Qzc Qz10 Qz160 Qz17b Qz170 Qz17 Qz7d Qz107 Qz153 Qzdb Qz7f.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz162 Qz15d Qz46 Qz4b Qz4c Qz4d Qz49 Qz8c Qz7f Qz3c Qz5 Qz3 Qz15f Qz15b Qz64 Qz159 Qz1b Qze5 Qz17e Qz93 Qza4.
Import Qz15e Qza5 Qz17b Qz17c Qz17f.
Import Qz180.
Import Qz181 Qz17d.
Import Qz157 Qz15c.
Import Qz183 Qz182.
Import Qz184 Qz185.
Import Qz186 Qz518 Qz519.
Import Qz7 Qz18.
Import Qz51a.
Import Qz526.
Import Qz554 Qz187 Qz15a.

Import Qz557.
Import Qz188 Qz178 Qz176 Qz179 Qz2d Qz154 Qz2a Qz50 Qz3e.
Import Qz59b Qz59a Qz189.
Import Qz53e Qz5a0.
Import Qz5a2 Qz55f Qz55d Qz558.
Theorem compared_access_path {F} (s t:state 64 F) a b size ret:
mapped s ->has_word s(strlit "key")b ->eval s existing_key_address=Some(ValWord a) ->
has_word s(strlit "klen")(n2w size) ->(size=20 \/size=52) ->
evaluate(set_comparison,s)=(Some(panSem.Return ret),t) ->
(exists fuel w fin, w<>n2w 0 /\ evaluate(update_existing,set_clock fuel(set_var(strlit "eq")(ValWord w)s))=(Some(panSem.Return ret),fin) /\state_frame t=state_frame fin) \/
(exists f g d fin,w2n d<size*8 /\evaluate(insertion_setup insertion_allocations,
set_clock g(set_var(strlit "d")(ValWord d)(set_clock f(set_var(strlit "eq")(ValWord(n2w 0))s))))=(Some(panSem.Return ret),fin) /\state_frame t=state_frame fin).
Proof.
intros M B A Len Width E;rewrite set_comparison_shape in E.
destruct(returned_bind_state _ _ _ _ _ _ _ _ E) as (vs & pc & ls & sh & val & z & u & Args & Look & Call & Tail & ->).
cbn [extra.OPT_MMAP] in Args;change(eval s(Var Local(strlit "key"))=Some(ValWord b)) in B;
change(eval s(Var Local(strlit "klen"))=Some(ValWord(n2w size))) in Len;rewrite A,B,Len in Args;injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "memeq")=Some([(strlit "a",One);(strlit "b",One);(strlit "n",One)],(function_body guestFn_memeq,One))) by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st) in * end.
pose proof(comparison_preserves_frame entry z _ (proj1 M) Call) as Frame.
lazymatch type of Tail with evaluate(_,?st)=_=>set(cont:=st) in * end.
assert(Recover:cont=set_clock(clock cont)(set_var(strlit "eq")val s)) by(apply recover_clock;[reflexivity|exact Frame]).
rewrite Recover in Tail;set(pre:=set_clock(clock cont)(set_var(strlit "eq")val s)) in *.
unfold after_set_comparison in Tail;rewrite evaluate_eqn in Tail;cbn [evaluate_body] in Tail;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _)) in Tail;cbn [evaluate_body same_key_guard eval] in Tail.
assert(V:FLOOKUP(locals pre)(strlit "eq")=Some val) by(unfold pre;cbn [set_clock set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
rewrite V in Tail;destruct val as [[w]| | ];try discriminate Tail.
cbn [ValWord word_cmp] in Tail;destruct(bool_decide(w=n2w 0)) eqn:Same.
- apply bool_decide_spec in Same;subst w;change(evaluate(new_key_insertion,pre)=(Some(panSem.Return ret),u)) in Tail.
assert(Key:eval pre existing_key_address=Some(ValWord a)) by(unfold pre,existing_key_address in *;cbn [eval extra.OPT_MMAP set_clock set_var set_locals locals] in *;rewrite !FLOOKUP_UPDATE;exact A).
assert(Bp:has_word pre(strlit "key")b) by(change(has_word (set_var(strlit "eq")(ValWord(n2w 0))s)(strlit "key")b);apply bind_other;[discriminate|exact B]).
assert(Lp:has_word pre(strlit "klen")(n2w size)) by(change(has_word (set_var(strlit "eq")(ValWord(n2w 0))s)(strlit "klen")(n2w size));apply bind_other;[discriminate|exact Len]).
pose proof(rejected_access_key entry z a b size M eq_refl eq_refl eq_refl Width Call) as D.
destruct(strict_difference_continuation pre u (insertion_setup insertion_allocations) a b size ret M Bp Key Lp
ltac:(destruct Width as [->| ->];reflexivity) (different_keys_frame pre entry _ _ _ eq_refl D) Tail) as (d & g & fin & Small & Run & Fr).
right;exists(clock cont),g,d,fin;auto.
- cbn [negb] in Tail;change (negb(bool_decide((n2w 1:word 64)=n2w 0))) with true in Tail.
destruct(evaluate(update_existing,pre)) as [[rr|] fin] eqn:Up;[injection Tail as -> <-|contradiction(update_existing_exits _ _ Up)].
left;exists(clock cont),w,fin;split;[intro Eq;apply(proj2(bool_decide_spec _)) in Eq;congruence|auto].
Qed.
End Qz5a3.

Module Qz5a4.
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
Import Qz3 Qz1 Qz5 Qz63 Qzc Qz10 Qz160 Qz17b Qz170 Qz17 Qz7d Qz107 Qz153 Qzdb Qz7f.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz162 Qz15d Qz46 Qz4b Qz4c Qz4d Qz49 Qz8c Qz7f Qz3c Qz5 Qz3 Qz15f Qz15b Qz64 Qz159 Qz1b Qze5 Qz93 Qza4.
Import Qz15e Qza5 Qz17b Qz17c Qz17f.
Import Qz180.
Import Qz181 Qz17d.
Import Qz157 Qz15c.
Import Qz183 Qz182.
Import Qz184 Qz185.
Import Qz186.
Import Qz517.
Import Qz518 Qz16f Qz17e Qz161 Qz154 Qz50.

Import Qz53b Qz189 Qz15a.
Import Qz53e Qz535.
Import Qz52b.
Theorem singleton_indexed {F} (s:state 64 F) tab keys nodes order size stride cap:
1<=cap ->ready_singleton s tab keys nodes order (n2w 0) (n2w 1) size stride cap ->
indexed_rollback_table s tab nodes order (n2w 1) (n2w size) (n2w 1) cap (fun i=>i=n2w 1) (fun _=>n2w(size*8)).
Proof.
intros Ix ((R & _ & _ & _ & _ & Len & _ & _ & Ns & Count & Ord) & _ & Root & Tree & Entry & Back).
split;[exact R|split;[exact Ix|split;[exact Len|split;[exact Count|split;[exact Ns|split;[exact Ord|split;[exact Root|]]]]]]].
split.
- split;[rewrite word_mul_n2w;exact Tree|split;[reflexivity|split;[intros i ->;exact Ix|]]].
intros i -> _;split;[unfold node_word,node_link in *;rewrite Back;apply N.le_0_l|contradiction].
- intros j Small;change(w2n j<1) in Small;assert(E:w2n j=0) by lia.
replace j with (n2w 0:word 64) by(rewrite <-(n2w_w2n j),E;reflexivity).
exists(n2w 1);auto.
Qed.
End Qz5a4.

Module Qz5a5.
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
Import Qz7 Qz2a Qz7b Qzce Qz17 Qz1f Qzc Qz10 Qz3 Qz1 Qzbc Qzfe Qz3c Qz5 Qz27 Qz4d Qzd2.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz18 Qz15a Qz15b Qz2b Qz157 Qz159 Qz24 Qz158 Qzf Qz107 Qz7d Qz0.
Import Qz177 Qz131.

Import Qz554.
Import Qz56e.
Import Qz586 Qz587 Qz535 Qz560.
Import Qz588.
Import Qz589 Qz564.
Lemma leaf_has_no_descendants {F} (s:state 64 F) nodes tag bits i j:
tag i=bits ->below s nodes tag bits i j ->i=j.
Proof. intros End Path;inversion Path;subst;congruence. Qed.
Theorem singleton_key_partition {F} (s:state 64 F) nodes bits root stored:
partitioned_keys s nodes (fun i=>i=root)(fun _=>bits) stored bits.
Proof. intros i side leaf _ Internal;contradiction. Qed.
End Qz5a5.

Module Qz5a6.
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
Import Qz7 Qz2a Qz7b Qzce Qz17 Qz1f Qzc Qz10 Qz3 Qz1 Qzbc Qzfe Qz3c Qz5 Qz27 Qz4d Qzd2.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz18 Qz15a Qz15b Qz2b Qz157 Qz159 Qz24 Qz158 Qzf Qz107 Qz7d Qz0.
Import Qz177 Qz131.

Import Qz554.
Import Qz56e.
Import Qz586 Qz587 Qz535 Qz560.
Import Qz588.
Import Qz589 Qz564.
Import Qz5a5 Qz58e.
Theorem singleton_shared_prefix {F} (s:state 64 F) nodes bits root stored:
shared_key_prefix s nodes (fun i=>i=root)(fun _=>bits) stored bits.
Proof.
intros i x y _ _ _ X Y q _;pose proof(leaf_has_no_descendants _ _ _ _ _ _ eq_refl X);
pose proof(leaf_has_no_descendants _ _ _ _ _ _ eq_refl Y);congruence.
Qed.
End Qz5a6.

Module Qz5a7.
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
Import Qz3 Qz1 Qz5 Qz63 Qzc Qz10 Qz160 Qz17b Qz170 Qz17 Qz7d Qz107 Qz153 Qzdb Qz7f.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz162 Qz15d Qz46 Qz4b Qz4c Qz4d Qz49 Qz8c Qz7f Qz3c Qz5 Qz3 Qz15f Qz15b Qz64 Qz159 Qz1b Qze5 Qz17e Qz93 Qza4.
Import Qz15e Qza5 Qz17b Qz17c Qz17f.
Import Qz180.
Import Qz181 Qz17d.
Import Qz157 Qz15c.
Import Qz183 Qz182.
Import Qz184 Qz185.
Import Qz18.

Import Qz529 Qz51c Qz53f.
Import Qz543 Qz548.
Import Qz53e Qz15a Qz535.
Import Qz563 Qz564 Qz565.
Import Qz566.
Import Qz544 Qz567.
Import Qz568 Qz547 Qz52a Qz526 Qz52b Qz186.
Import Qz58b Qz187 Qz179 Qz50.
Import Qz5a3 Qz5a0 Qz5a4 Qz189 Qz176.
Import Qz599 Qz561 Qz5a5 Qz5a6 Qz589 Qz58e Qz598 Qz560.


Lemma routed_index_frame {F} (s t:state 64 F) tab nodes order root size count cap live tag stored:
state_frame t=state_frame s ->routed_index s tab nodes order root size count cap live tag stored ->
routed_index t tab nodes order root size count cap live tag stored.
Proof.
intros Frame H;change(routed_index(state_frame t)tab nodes order root size count cap live tag stored);rewrite Frame;exact H.
Qed.
End Qz5a7.

Module Qz5a8.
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
Import Qz7 Qz2a Qz7b Qzce Qz17 Qz1f Qzc Qz10 Qz3 Qz1 Qzbc Qzfe Qz3c Qz5 Qz27 Qz4d Qzd2.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz18 Qz15a Qz15b Qz2b Qz157 Qz159 Qz24 Qz158 Qzf Qz107 Qz7d Qz0.
Import Qz177 Qz131.

Import Qz531.
Import Qz560 Qz585 Qz53b Qz535.
Import Qz586.
Import Qz153 Qz187 Qz161 Qz8c Qz49 Qz183.
Theorem lookup_routed_result {F} (s t:state 64 F) tab bytes nodes root live tag key ret :
has_word s(strlit "key")key ->
has_word s (strlit "t") tab -> leaf_table_slot s tab 0 bytes -> leaf_table_slot s tab 40 nodes ->
leaf_table_slot s tab 56 root -> ordered_nodes s nodes (bytes*n2w 8)%w live tag -> live root ->
evaluate(function_body guestFn_htab_find_leaf,s)=(Some(panSem.Return ret),t) ->
exists i,ret=ValWord i /\ live i /\ lookup_path (lookup_next s nodes key tag)(fun j=>j=n2w 0 \/tag j=(bytes*n2w 8)%w) root i.
Proof.
intros Key T [D0 H0] [D40 H40] [D56 H56] O Live E.
destruct(returned_decl _ _ _ _ _ _ _ E) as (bits & last & Read & Body & ->).
change(eval s read_key_bits=Some bits) in Read;unfold read_key_bits in Read;cbn [eval extra.OPT_MMAP] in Read;
rewrite (header_read_at s tab 0 bytes T D0 H0) in Read;change(Some(ValWord(bytes*n2w 8)%w)=Some bits) in Read;injection Read as <-.
set(one:=set_var(strlit "keybits")(ValWord(bytes*n2w 8)%w) s) in *.
destruct(returned_decl _ _ _ _ _ _ _ Body) as (ptr & mid & Read & Tail & ->).
change(eval one (table_arg 40)=Some ptr) in Read;rewrite (header_read_at one tab 40 nodes ltac:(apply bind_other;[discriminate|exact T]) D40 H40) in Read;injection Read as <-.
set(two:=set_var(strlit "nodes")(ValWord nodes) one) in *.
destruct(returned_decl _ _ _ _ _ _ _ Tail) as (i & fin & Read & Run & ->).
change(eval two (table_arg 56)=Some i) in Read;rewrite (header_read_at two tab 56 root ltac:(repeat(apply bind_other;[discriminate|]);exact T) D56 H56) in Read;injection Read as <-.
set(entry:=set_var(strlit "n")(ValWord root) two) in *.
destruct(seq_return_after leaf_loop (panLang.Return(Var Local(strlit "n"))) entry fin ret
ltac:(intros a b w R;exact(proj2(walk_preserves_sound (strlit "t") leaf_loop eq_refl a b _ R))) Run) as (u & Loop & End).
destruct(routed_walk entry u nodes (bytes*n2w 8)%w live tag key root (lookup_next s nodes key tag) O
ltac:(apply bind_other;[discriminate|apply bind_same]) ltac:(apply bind_other;[discriminate|apply bind_other;[discriminate|apply bind_same]])
(bind_same _ _ _) Live ltac:(repeat(apply bind_other;[discriminate|]);exact Key) eq_refl Loop) as (leaf & L & Valid & Terminal).
rewrite evaluate_eqn in End;cbn [evaluate_body eval] in End;rewrite L in End;destruct(_<=?_) in End;[injection End as <- _;exists leaf;auto|discriminate End].
Qed.
End Qz5a8.

Module Qz5a9.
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
Import Qz3 Qz1 Qz5 Qz63 Qzc Qz10 Qz160 Qz17b Qz170 Qz17 Qz7d Qz107 Qz153 Qzdb Qz7f.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz162 Qz15d Qz46 Qz4b Qz4c Qz4d Qz49 Qz8c Qz7f Qz3c Qz5 Qz3 Qz15f Qz15b Qz64 Qz159 Qz1b Qze5 Qz17e Qz93 Qza4.
Import Qz15e Qza5 Qz17b Qz17c Qz17f.
Import Qz180.
Import Qz181 Qz17d.
Import Qz157 Qz15c.
Import Qz183 Qz182.
Import Qz184 Qz185.
Import Qz18.

Import Qz529 Qz51c Qz53f.
Import Qz543 Qz548.
Import Qz53e Qz15a.
Import Qz563 Qz565.
Import Qz566.
Import Qz544 Qz567.
Import Qz568 Qz547 Qz52a Qz526 Qz52b Qz186.
Import Qz58b Qz187 Qz179 Qz50.




Import Qz561 Qz589 Qz58e Qz598 Qz560.
Import Qz564 Qz535.
Import Qz59c.
Definition split_key_facts {F} (s:state 64 F) nodes bits live tag stored n witness d (side:bool):=
below s nodes tag bits n witness /\tag witness=bits /\
partitioned_keys s nodes live tag stored bits /\shared_key_prefix s nodes live tag stored bits /\
forall x,tag x=bits ->below s nodes tag bits n x ->key_bit s(stored x)d=Some(negb side).
Definition staged_key_facts {F} (s:state 64 F) nodes bits live tag stored n witness d nl key side:=
split_key_facts s nodes bits live tag stored n witness d side /\key_bit s key d=Some side /\
key_bit s(stored nl)d=Some side /\forall q,w2n q<w2n d ->key_bit s(stored nl)q=key_bit s(stored witness)q.
Theorem move_split_key_facts {F G} (s:state 64 F)(t:state 64 G) nodes relocated bits live tag stored copied n witness d side:
ordered_nodes s nodes bits live tag ->ordered_nodes t relocated bits live tag ->live n ->w2n d<w2n bits ->
link_frame s t nodes relocated bits live tag ->
(forall i q,live i ->tag i=bits ->w2n q<w2n bits ->key_bit t(copied i)q=key_bit s(stored i)q) ->
split_key_facts s nodes bits live tag stored n witness d side ->
split_key_facts t relocated bits live tag copied n witness d side.
Proof.
intros Old New Sub Small Links Keys (Path & Leaf & Part & Prefix & Opp).
assert(Back:link_frame t s relocated nodes bits live tag) by(intros i b V I;symmetry;exact(Links i b V I)).
destruct(transport_descendant t s relocated nodes bits live tag New n witness Back Path Sub) as (_ & Located).
destruct(transport_key_invariants s t nodes relocated bits live tag Old stored copied Links Keys Part Prefix) as (P & C).
split;[exact Located|split;[exact Leaf|split;[exact P|split;[exact C|]]]].
intros x X Desc;destruct(transport_descendant s t nodes relocated bits live tag Old n x Links Desc Sub) as (Valid & Before).
rewrite(Keys x d Valid X Small);exact(Opp x X Before).
Qed.
End Qz5a9.

Module Qz5aa.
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
Import Qz3 Qz1 Qz5 Qz63 Qzc Qz10 Qz160 Qz17b Qz170 Qz17 Qz7d Qz107 Qz153 Qzdb Qz7f.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz162 Qz15d Qz46 Qz4b Qz4c Qz4d Qz49 Qz8c Qz7f Qz3c Qz5 Qz3 Qz15f Qz15b Qz64 Qz159 Qz1b Qze5 Qz17e Qz93 Qza4.
Import Qz15e Qza5 Qz17b Qz17c Qz17f.

Import Qz181 Qz17d.
Import Qz157 Qz15c.
Import Qz180.
Import Qz15a Qz183 Qz517.
Lemma free_arm_head {F} (s t:state 64 F) tab nodes free successor ret :
code s=guest_table -> has_word s (strlit "t") tab -> has_word s (strlit "f") free ->
leaf_table_slot s tab 40 nodes -> valid_field s nodes free 0 successor ->
evaluate(free_arm,s)=(Some(panSem.Return ret),t) -> globals t=globals s /\ gas_cell t tab 72=panSem.Word successor.
Proof.
intros C T Fv [D N] [Link Valid] E;split;[exact(globals_check_sound _ copy_globals_env free_arm eq_refl s t _ C E)|].
destruct(returned_decl _ _ _ _ _ _ _ E) as (ns & u & ReadNodes & Run & ->).
change(eval s (table_arg 40)=Some ns) in ReadNodes;rewrite (header_read_at _ _ _ _ T D N) in ReadNodes;injection ReadNodes as <-.
set (one:=set_var (strlit "nodes") (ValWord nodes) s) in *.
destruct(returned_decl _ _ _ _ _ _ _ Run) as (v & fin & Read & Writes & ->).
change(eval one (panLang.Load One (node_field_address (strlit "f") (n2w 0)))=Some v) in Read.
rewrite (node_read one nodes free 0 (strlit "f") successor (bind_same _ _ _) ltac:(apply bind_other;[discriminate|exact Fv]) Link Valid) in Read;injection Read as <-.
set(two:=set_var (strlit "nf") (ValWord successor) one) in *.
assert(T2:has_word two (strlit "t") tab) by (repeat(apply bind_other;[discriminate|]);exact T).
destruct(return_after_store _ _ _ _ _ _ Writes) as (z & Put & End).
destruct(stored_word two z _ (Var Local(strlit "nf")) _ successor (increment_eval two _ tab (n2w 72) T2) (bind_same _ _ _) Put) as (_ & Slot & _).
rewrite evaluate_eqn in End;cbn [evaluate_body] in End;destruct(eval _ _) in End;try discriminate End;destruct(_<=?_) in End;[injection End as _ <-;exact Slot|discriminate End].
Qed.
Lemma allocate_free_node_head {F} (s t:state 64 F) tab nodes free successor ret :
code s=guest_table -> leaf_table_slot s tab 40 nodes -> valid_field s nodes free 0 successor ->
has_word s (strlit "t") tab -> memaddrs s (tab+n2w 72)%w -> gas_cell s tab 72=panSem.Word free ->
free<>n2w 0 -> evaluate(function_body guestFn_htab_new_node,s)=(Some(panSem.Return ret),t) ->
globals t=globals s /\ gas_cell t tab 72=panSem.Word successor.
Proof.
intros C Ns Link T Dom Cell Nonzero Run;rewrite new_node_shape in Run.
destruct(returned_decl _ _ _ _ _ _ _ Run) as (w & last & Read & Body & ->).
rewrite (header_read_at _ _ _ _ T Dom Cell) in Read;injection Read as <-.
set (one:=set_var (strlit "f") (ValWord free) s) in *.
assert (Fv:has_word one (strlit "f") free) by apply bind_same.
assert (G:eval one free_node_test=Some(ValWord(n2w 1))).
{ cbn [free_node_test eval];rewrite Fv;cbn [ValWord word_cmp].
destruct(bool_decide (free=n2w 0)) eqn:Zero;[apply bool_decide_spec in Zero;contradiction|reflexivity]. }
rewrite evaluate_eqn in Body;cbn [evaluate_body] in Body;rewrite fix_clock_evaluate,(evaluate_eqn (If _ _ _)) in Body;cbn [evaluate_body] in Body;rewrite G in Body.
destruct(evaluate(free_arm,one)) as [[r|] endst] eqn:E;[injection Body as -> <-|exact(False_ind _ (free_arm_exits _ _ E))].
exact(free_arm_head one endst tab nodes free successor ret C ltac:(apply bind_other;[discriminate|exact T]) Fv Ns Link E).
Qed.
End Qz5aa.

Module Qz5ab.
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
Import Qz3 Qz1 Qz5 Qz63 Qzc Qz10 Qz160 Qz17b Qz170 Qz17 Qz7d Qz107 Qz153 Qzdb Qz7f.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz162 Qz15d Qz46 Qz4b Qz4c Qz4d Qz49 Qz8c Qz7f Qz3c Qz5 Qz3 Qz15f Qz15b Qz64 Qz159 Qz1b Qze5 Qz17e Qz93 Qza4.
Import Qz15e Qza5 Qz17b Qz17c Qz17f.
Import Qz180.
Import Qz181 Qz17d.
Import Qz157 Qz15c.
Import Qz183 Qz182.
Import Qz184 Qz185.
Import Qz186 Qz518 Qz519.
Import Qz51b Qz526.
Import Qz15a Qz5aa Qz517 Qz567.
Theorem initialize_internal_effect {F} (s t:state 64 F) tab nodes idx bit ret:
has_word s(strlit "t")tab ->has_word s(strlit "n")idx ->has_word s(strlit "bit")bit ->leaf_table_slot s tab 40 nodes ->
evaluate(internal_after_alloc,s)=(Some(panSem.Return ret),t) ->
ret=ValWord idx /\ (forall k,List.In k [0;8;16;24] ->memaddrs s(node_field_word nodes idx(n2w k))) /\
forall a,memory t a=initialized_word internal_fields nodes idx bit a(memory s a).
Proof.
intros T I Bit [D Ns] Tail;destruct(returned_decl _ _ _ _ _ _ _ Tail) as (v & last & Get & Init & ->).
change(eval s(table_arg 40)=Some v) in Get;rewrite(header_read_at _ _ _ _ T D Ns) in Get;injection Get as <-.
lazymatch type of Init with evaluate(_,?st)=_=>set(stores:=st) in Init end.
assert(Dom:forall k,List.In k [0;8;16;24] ->memaddrs s(node_field_word nodes idx(n2w k))).
{ intros k In;exact(initialize_node_domains internal_fields stores last nodes idx bit ret ltac:(apply bind_same)
ltac:(apply bind_other;[discriminate|exact I]) ltac:(apply bind_other;[discriminate|exact Bit]) Init k In). }
destruct(initialize_node_contents internal_fields stores last nodes idx bit ret ltac:(apply bind_same)
ltac:(apply bind_other;[discriminate|exact I]) ltac:(apply bind_other;[discriminate|exact Bit]) Init) as (-> & Mem);auto.
Qed.
End Qz5ab.

Module Qz5ac.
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
Import Qz3 Qz1 Qz5 Qz63 Qzc Qz10 Qz160 Qz17b Qz170 Qz17 Qz7d Qz107 Qz153 Qzdb Qz7f.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz162 Qz15d Qz46 Qz4b Qz4c Qz4d Qz49 Qz8c Qz7f Qz3c Qz5 Qz3 Qz15f Qz15b Qz64 Qz159 Qz1b Qze5 Qz17e Qz93 Qza4.
Import Qz15e Qza5 Qz17b Qz17c Qz17f.
Import Qz180.
Import Qz181 Qz17d.
Import Qz157 Qz15c.
Import Qz183 Qz182.
Import Qz184 Qz185.
Import Qz186 Qz518 Qz519.
Import Qz51b Qz526.
Import Qz527 Qz543 Qz538 Qz51c.
Import Qz5ab Qz544.
Theorem initialize_internal_frame {F} (s t:state 64 F) tab nodes order next cap bit ret:
array_ranges tab nodes order cap ->w2n next<=cap ->
has_word s(strlit "n")next ->has_word s(strlit "t")tab ->has_word s(strlit "bit")bit ->
leaf_table_slot s tab 40 nodes ->
evaluate(internal_after_alloc,s)=(Some(panSem.Return ret),t) ->
ret=ValWord next /\node_link t nodes next 24 bit /\
(forall off,off<64 ->gas_cell t tab off=gas_cell s tab off) /\
(forall i off,w2n i<=cap ->i<>next ->off<32 ->
memory t(node_field_word nodes i(n2w off))=memory s(node_field_word nodes i(n2w off))) /\
(forall j,w2n j<=cap ->memory t(order_slot order j)=memory s(order_slot order j)).
Proof.
intros Layout Next I T Bit Ns Run;pose proof Layout as (Lo & NR & OR).
destruct(initialize_internal_effect s t tab nodes next bit ret T I Bit Ns Run) as (Id & Dom & Mem).
assert(Sep:nodes_separate tab nodes cap) by(unfold nodes_separate;pose proof(w2n_lt order);split;[lia|split;[lia|auto]]).
assert(Keep:forall cell,cell<>(tab+n2w 64)%w ->~internal_cells nodes next cell ->memory t cell=memory s cell).
{ intros cell D Out;rewrite Mem,initialized_word_elsewhere by exact Out;reflexivity. }
split;[exact Id|split;[unfold node_link;rewrite Mem,checked_internal_field by auto;reflexivity|]].
split.
- intros off Less;apply Keep.
+ intro Eq;apply(proj1(offset_equal tab off 64 ltac:(change(off<18446744073709551616);lia) ltac:(reflexivity))) in Eq;lia.
+ intros(k & In & Eq);assert(K:k<32) by(cbn [List.In] in In;lia).
exact(header_outside_nodes tab nodes cap next (n2w k) off Sep Next ltac:(rewrite w2n_n2w,N.mod_small;[exact K|change(k<18446744073709551616);lia]) ltac:(lia) Eq).
- split.
+ intros i off Ix Diff O;apply Keep.
* intro Eq;apply (header_outside_nodes tab nodes cap i (n2w off) 64 Sep Ix ltac:(rewrite w2n_n2w,N.mod_small;[exact O|change(off<18446744073709551616);lia]) ltac:(reflexivity));symmetry;exact Eq.
* intros(k & In & Eq);apply Diff;apply(proj1(node_address_unique nodes order cap i next off k NR Ix Next O ltac:(cbn [List.In] in In;lia) Eq)).
+ intros j J;apply Keep.
* intro Eq;apply(f_equal w2n) in Eq;rewrite(order_slot_unsigned _ _ _ OR J) in Eq;unfold word_add in Eq;rewrite w2n_n2w in Eq;
change(w2n(n2w 64:word 64)) with 64 in Eq;change(dimword 64) with 18446744073709551616 in Eq;pose proof(w2n_lt nodes);rewrite N.mod_small in Eq by lia;lia.
* intros(k & In & Eq);apply(proj1(compacted_node_separate tab nodes order cap next next j k Layout Next Next J ltac:(cbn [List.In] in In;lia)));symmetry;exact Eq.
Qed.
End Qz5ac.

Module Qz5ad.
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
Import Qz3 Qz1 Qz5 Qz63 Qzc Qz10 Qz160 Qz17b Qz170 Qz17 Qz7d Qz107 Qz153 Qzdb Qz7f.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz162 Qz15d Qz46 Qz4b Qz4c Qz4d Qz49 Qz8c Qz7f Qz3c Qz5 Qz3 Qz15f Qz15b Qz64 Qz159 Qz1b Qze5 Qz17e Qz93 Qza4.
Import Qz15e Qza5 Qz17b Qz17c Qz17f.
Import Qz180.
Import Qz181 Qz17d.
Import Qz157 Qz15c.
Import Qz183 Qz182.
Import Qz184 Qz185.
Import Qz18.

Import Qz529 Qz51c Qz53f.
Import Qz543 Qz548.
Import Qz53e Qz15a Qz535.
Import Qz563 Qz564 Qz565.
Import Qz566.
Import Qz544 Qz567.
Import Qz576 Qz56b Qz56d Qz577 Qz56f Qz570.
Import Qz519 Qz583 Qz5ab Qz5ac.
Definition initialized_split {F} (s:state 64 F) tab keys nodes ord root size stride pos ni nl n p d cap live tag :=
leaf_array_layout s tab ni size stride keys nodes ord(pos+n2w 1)%w cap /\
staged_leaf_index s tab nodes ord root(n2w size)pos nl cap live tag /\
insertion_parent live tag(recorded_edge s nodes)root d p n /\ valid_field s nodes ni 24 d /\
memaddrs s(node_field_word nodes ni(n2w 8)) /\memaddrs s(node_field_word nodes ni(n2w 16)).
Theorem initialized_split_after_alloc {F} (s t:state 64 F) tab keys nodes order root size stride pos ni nl n p d cap live tag ret:
leaf_array_layout s tab ni size stride keys nodes order(pos+n2w 1)%w cap ->
staged_leaf_index s tab nodes order root(n2w size)pos nl cap live tag ->
insertion_parent live tag(recorded_edge s nodes)root d p n ->~live ni ->ni<>nl ->w2n nl<=cap ->
has_word s(strlit "n")ni ->has_word s(strlit "t")tab ->has_word s(strlit "bit")d ->
evaluate(internal_after_alloc,s)=(Some(panSem.Return ret),t) ->
ret=ValWord ni /\initialized_split t tab keys nodes order root size stride pos ni nl n p d cap live tag.
Proof.
intros Layout (Root & Tree & TL & Back & Entries) Par Fresh Dist BL Id T Bit Run.
pose proof Layout as (Ranges & BI & Count & _ & _ & _ & _ & _ & _ & Ns & _).
destruct(initialize_internal_effect s t tab nodes ni d ret T Id Bit Ns Run) as (_ & D & _).
destruct(initialize_internal_frame s t tab nodes order ni cap d ret Ranges BI Id T Bit Ns Run) as (V & Internal & Header & Other & Order).
pose proof(proj1(evaluate_invariants _ _ _ _ Run)) as Dom.
split;[exact V|split;[exact(leaf_layout_transfer s t _ _ _ _ _ _ _ _ _ Dom Header Layout)|]].
pose proof Tree as (_ & _ & B & _).
assert(Field:forall i off,live i ->off<32 ->memory t(node_field_word nodes i(n2w off))=memory s(node_field_word nodes i(n2w off))).
{ intros i off L Small;apply Other;[exact(B i L)|intro Eq;apply Fresh;rewrite <-Eq;exact L|exact Small]. }
split.
- split;[destruct Root as (RD & Cell);split;[rewrite Dom;exact RD|rewrite Header by lia;exact Cell]|split].
+ apply(rollback_tree_transfer s t nodes nodes root _ cap live tag Tree);intros i off L Small;split;[exact(Field i off L Small)|rewrite Dom;auto].
+ split;[destruct TL as (Val & M);split;[unfold node_link;rewrite(Other nl 24 BL ltac:(congruence) ltac:(lia));exact Val|rewrite Dom;exact M]|].
split;[unfold node_link;rewrite(Other nl 16 BL ltac:(congruence) ltac:(lia));exact Back|].
intros j J;destruct(Entries j J) as (i & E & Valid);exists i;split;[rewrite(Order j ltac:(lia));exact E|exact Valid].
- split.
+ destruct Par as [R|(VP & Cut & Edge)];[left;exact R|right;split;[exact VP|split;[exact Cut|]]].
unfold recorded_edge,node_link in *;rewrite(Field p 8 VP ltac:(reflexivity)),(Field p 16 VP ltac:(reflexivity));exact Edge.
+ split;[split;[exact Internal|rewrite Dom;apply D;cbn;auto]|split;rewrite Dom;apply D;cbn;auto].
Qed.
End Qz5ad.

Module Qz5ae.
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
Import Qz3 Qz1 Qz5 Qz63 Qzc Qz10 Qz160 Qz17b Qz170 Qz17 Qz7d Qz107 Qz153 Qzdb Qz7f.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz162 Qz15d Qz46 Qz4b Qz4c Qz4d Qz49 Qz8c Qz7f Qz3c Qz5 Qz3 Qz15f Qz15b Qz64 Qz159 Qz1b Qze5 Qz17e Qz93 Qza4.
Import Qz15e Qza5 Qz17b Qz17c Qz17f.
Import Qz180.
Import Qz181 Qz17d.
Import Qz157 Qz15c.
Import Qz183 Qz182.
Import Qz184 Qz185.
Import Qz186 Qz518 Qz519.
Import Qz7 Qz18.
Import Qz51a.
Import Qz546 Qz544.
Import alignment.
Import Qz59f Qz547 Qz553 Qz598 Qz54c Qz560.
Theorem unused_leaf_bits {F} (s t:state 64 F) tab next size stride keys nodes order pos cap value key ret :
has_word s(strlit "key")key ->w2n key+size<=dimword 64 ->
(w2n(slot_address keys next stride)+size<=w2n key \/w2n key+size<=w2n(slot_address keys next stride)) ->
(forall j,j<size ->byte_align(byte_offset key j)<>(tab+n2w 64)%w) ->
mapped s -> has_word s (strlit "t") tab -> FLOOKUP(locals s)(strlit "value")=Some(Val value) ->
node_header s tab (n2w 0) next cap stride -> w2n next<=cap -> w2n pos<cap ->
insertion_table_layout s tab keys nodes order pos size stride cap ->
evaluate(function_body guestFn_htab_new_leaf,s)=(Some(panSem.Return ret),t) ->
forall bit,w2n bit<size*8 ->key_bit t(slot_address keys next stride)bit=key_bit s key bit /\
forall old,old<>next ->w2n old<=cap ->key_bit t(slot_address keys old stride)bit=key_bit s(slot_address keys old stride)bit.
Proof.
intros Key SR Sep NoAlias M T V Head Ix P Layout0 Run.
pose proof Layout0 as (Ranges & Low & Room & _ & Width & Len & Str & K & N & Count & O).
pose proof Ranges as (_ & RoomN & RoomO);change (w2n heap_limit) with 2952790016 in RoomO.
assert (Small:cap+2<dimword 64 /\ size+32<dimword 64) by (change (dimword 64) with 18446744073709551616;nia).
rewrite leaf_allocation_code in Run.
destruct (returned_bind_state _ _ _ _ _ _ _ _ Run) as (vs & pc & ls & sh & id & z & fin & A & L & Node & Tail & ->).
cbn [extra.OPT_MMAP eval] in A;rewrite T in A;injection A as <-.
assert (Fn:FLOOKUP guest_table (strlit "htab_new_node")=Some([(strlit "t",One)],(function_body guestFn_htab_new_node,One))) by (vm_compute;reflexivity).
unfold lookup_code in L;rewrite (proj1 M),Fn in L;destruct (_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Node with evaluate(_,?st)=_=>set (entry:=st) in * end.
lazymatch type of Tail with evaluate(_,?st)=_=>set (pre:=st) in * end.

assert (H:unused_node_header entry tab next (n2w cap)) by (intros off w Case;apply Head;destruct Case as [Eq|[Eq|Eq]];auto).
assert (Ixw:w2n next<=w2n(n2w cap:word 64)) by (rewrite w2n_n2w,N.mod_small by lia;exact Ix).
destruct(allocate_unused_node entry z tab next (n2w cap) id eq_refl H Ixw Node) as (-> & Changed & Outside).
assert (Cp:code pre=guest_table) by (change (code z=guest_table);rewrite (evaluate_code_invariant _ _ _ _ Node);exact(proj1 M)).
assert (Tp:has_word pre (strlit "t") tab) by (apply bind_other;[discriminate|exact T]).
assert (Vp:FLOOKUP(locals pre)(strlit "value")=Some(Val value)) by (unfold pre;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact V).
assert (Dz:memaddrs pre=memaddrs s) by exact(proj1(evaluate_invariants _ _ _ _ Node)).
assert (Post:forall off w,off+8<=88 -> off<>64 -> leaf_table_slot s tab off w -> leaf_table_slot pre tab off w).
{ intros off w B Diff [Dom Old];split;[rewrite Dz;exact Dom|].
change(memory z (tab+n2w off)%w=panSem.Word w);rewrite Outside;[exact Old|].
intro Eq;apply offset_equal in Eq;[lia|change(off<18446744073709551616);lia|reflexivity]. }
assert(LayoutP:insertion_table_layout pre tab keys nodes order pos size stride cap).
{ unfold insertion_table_layout;repeat first [assumption|solve[eapply Post;[lia|discriminate|assumption]]|split|lia]. }
assert(Kp:has_word pre(strlit "key")key) by(apply bind_other;[discriminate|exact Key]).
assert(Same:forall a,byte_align a<>(tab+n2w 64)%w ->loaded_byte pre a=loaded_byte s a).
{ intros a Safe;change(loaded_byte z a=loaded_byte entry a);unfold loaded_byte,mem_load_byte.
destruct(evaluate_invariants _ _ _ _ Node) as (Dom & _ & End & _);rewrite Outside by exact Safe;rewrite Dom,End;reflexivity. }
intros bit B;destruct(constructed_leaf_bits pre fin tab next size stride keys nodes order pos cap value key ret Cp Tp
(bind_same _ _ _) Kp SR Sep Vp (next_leaf_layout _ _ _ _ _ _ _ _ _ _ LayoutP Ix) Width Tail bit B) as (New & Prior).
set(j:=w2n bit/8);assert(J:j<size) by(unfold j;apply N.Div0.div_lt_upper_bound;lia).
split.
- change(key_bit fin(slot_address keys next stride)bit=key_bit s key bit);rewrite New;unfold key_bit;rewrite Same by(apply NoAlias;exact J);reflexivity.
- intros old Dist Bound;assert(Product:w2n old*stride<=cap*stride) by(apply N.mul_le_mono_r;exact Bound).
assert(OldRoom:w2n keys+w2n old*stride+size<=w2n nodes) by nia.
change(key_bit fin(slot_address keys old stride)bit=key_bit s(slot_address keys old stride)bit).
rewrite(Prior old Dist OldRoom);unfold key_bit;fold j.
rewrite Same;[reflexivity|intro Eq;apply(f_equal w2n) in Eq;unfold byte_align in Eq;rewrite w2n_align in Eq].
set(a:=byte_offset(slot_address keys old stride)j).
assert(A:w2n a=w2n keys+w2n old*stride+j) by(unfold a;apply slot_lane_value;pose proof(w2n_lt nodes);lia).
change(w2n a/8*8=w2n(tab+n2w 64)%w) in Eq;rewrite(frame_slot_offset tab 64 ltac:(pose proof(w2n_lt keys);lia)) in Eq;lia.
Qed.
End Qz5ae.

Module Qz5af.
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
Import Qz7 Qz2a Qz7b Qzce Qz17 Qz1f Qzc Qz10 Qz3 Qz1 Qzbc Qzfe Qz3c Qz5 Qz27 Qz4d Qzd2.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz18 Qz176 Qz6 Qzf Qz49 Qz2.
Import Qz549 Qz178.
Import Qz54a.
Import Qz560 Qz54c.
Import Qz17d Qz159 Qz584 Qz571 Qz51c Qz529.
Definition orient_children:=site [right_seq;right_seq;right_seq;left_seq] relink_fields.
Definition orientation_test:=match orient_children with If g _ _=>g|_=>panLang.Const(n2w 0) end.
Lemma orientation_eval {F} (s:state 64 F) key d:has_word s(strlit "key")key ->has_word s(strlit "d")d ->
eval s orientation_test=option_map(fun bit:bool=>ValWord(if bit then (n2w 0:word 64) else n2w 1))(key_bit s key d).
Proof.
intros K D;set(u:=set_var(strlit "b")(ValWord d)s).
pose proof(key_go_left_eval u key d ltac:(apply bind_other;[discriminate|exact K]) (bind_same _ _ _)) as Old.
change(key_bit u key d) with (key_bit s key d) in Old;rewrite <-Old.
let guard:=eval cbv [orientation_test orient_children site relink_fields insertion_relink insertion_internal insertion_allocations function_body guestFn_htab_set panLang.body] in orientation_test in change orientation_test with guard.
cbn [key_go_left key_probe branch_index within_byte eval extra.OPT_MMAP].
assert(K':has_word u(strlit "key")key) by(apply bind_other;[discriminate|exact K]).
assert(B':has_word u(strlit "b")d) by apply bind_same.
rewrite K,D,K',B';reflexivity.
Qed.
Import Qz157 Qz4c Qz528 Qz5 Qz15a.
Definition child_store off key:=Store (node_field_address(strlit "ni")(n2w off))(Var Local key).
Lemma store_two_children {F} (s t:state 64 F) nodes ni l h kl kh:
node_field_word nodes ni(n2w 8)<>node_field_word nodes ni(n2w 16) ->
has_word s(strlit "nodes")nodes ->has_word s(strlit "ni")ni ->has_word s kl l ->has_word s kh h ->
evaluate(Seq(child_store 8 kl)(child_store 16 kh),s)=(None,t) ->
node_link t nodes ni 8 l /\node_link t nodes ni 16 h.
Proof.
intros Apart B I L H Run;rewrite evaluate_eqn in Run;cbn [evaluate_body] in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(child_store 8 kl,s)) as [[r|] u] eqn:First;[discriminate Run|].
destruct(stored_word s u _ (Var Local kl) _ _ (node_field_eval s _ _ _ _ B I) L First) as (_ & Hit & _).
pose proof(proj1(store_keeps_bindings _ _ _ _ First)) as Loc.
assert(Keep:forall k v,has_word s k v ->has_word u k v) by(unfold has_word;intros;rewrite Loc;assumption).
destruct(stored_word u t _ (Var Local kh) _ _ (node_field_eval u _ _ _ _ (Keep _ _ B)(Keep _ _ I)) (Keep _ _ H) Run)
as (_ & High & Other);split;[unfold node_link;rewrite Other by exact Apart;exact Hit|exact High].
Qed.
Theorem oriented_child_links {F} (s t:state 64 F) nodes ni nl n key d:
node_field_word nodes ni(n2w 8)<>node_field_word nodes ni(n2w 16) ->
has_word s(strlit "nodes")nodes ->has_word s(strlit "ni")ni ->has_word s(strlit "nl")nl ->has_word s(strlit "n")n ->
has_word s(strlit "key")key ->has_word s(strlit "d")d ->evaluate(orient_children,s)=(None,t) ->
exists side:bool,key_bit s key d=Some side /\
node_link t nodes ni 8 (if side then n else nl) /\node_link t nodes ni 16 (if side then nl else n).
Proof.
intros Apart B I L N K D Run.
change(evaluate(If orientation_test (Seq(child_store 8(strlit "nl"))(child_store 16(strlit "n")))
(Seq(child_store 8(strlit "n"))(child_store 16(strlit "nl"))),s)=(None,t)) in Run.
rewrite evaluate_eqn in Run;cbn [evaluate_body] in Run;rewrite(orientation_eval s key d K D) in Run.
destruct(key_bit s key d) as [[|]|];[exists true|exists false|discriminate Run];split;try reflexivity.
- exact(store_two_children _ _ _ _ _ _ _ _ Apart B I N L Run).
- exact(store_two_children _ _ _ _ _ _ _ _ Apart B I L N Run).
Qed.
End Qz5af.

Module Qz5b0.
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
Import Qz3 Qz1 Qz5 Qz63 Qzc Qz10 Qz160 Qz17b Qz170 Qz17 Qz7d Qz107 Qz153 Qzdb Qz7f.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz162 Qz15d Qz46 Qz4b Qz4c Qz4d Qz49 Qz8c Qz7f Qz3c Qz5 Qz3 Qz15f Qz15b Qz64 Qz159 Qz1b Qze5 Qz17e Qz93 Qza4.
Import Qz15e Qza5 Qz17b Qz17c Qz17f.
Import Qz180.
Import Qz181 Qz17d.
Import Qz157 Qz15c.
Import Qz183 Qz182.
Import Qz184 Qz185.
Import Qz18.

Import Qz528 Qz51c.
Import Qz571 Qz529 Qz543.
Import Qz5af Qz565 Qze6.
Definition parent_stores:=sequence_prefix 3 relink_fields.
Lemma expose_orientation {F} (s t:state 64 F) ret:
evaluate(relink_fields,s)=(Some(panSem.Return ret),t) ->
exists u v,evaluate(parent_stores,s)=(None,u) /\evaluate(orient_children,u)=(None,v) /\
evaluate(publish_choice,v)=(Some(panSem.Return ret),t).
Proof.
intro Run;rewrite <-(cut_sequence 3 relink_fields s) in Run.
destruct(seq_return_after parent_stores (Seq orient_children publish_choice) s t ret
(all_returns_sound(fun _=>false)(fun _=>False) ltac:(intros;discriminate)parent_stores eq_refl) Run) as (u & Prep & Next).
destruct(seq_return_after orient_children publish_choice u t ret
(all_returns_sound(fun _=>false)(fun _=>False) ltac:(intros;discriminate)orient_children eq_refl) Next) as (v & Orient & End).
exists u,v;auto.
Qed.
Theorem parent_stores_frame {F} (s t:state 64 F) tab nodes ni nl n p:
has_word s(strlit "t")tab ->has_word s(strlit "nodes")nodes ->
has_word s(strlit "ni")ni ->has_word s(strlit "nl")nl ->
has_word s(strlit "n")n ->has_word s(strlit "p")p ->
evaluate(parent_stores,s)=(None,t) ->locals t=locals s /\ (forall cell,
memory t cell=memory s cell \/exists w,memory t cell=Word w /\ List.In(cell,w)(firstn 3(relink_word_pairs tab nodes ni nl n p))).
Proof.
intros T Nodes I Leaf Sub Parent Run.
assert(Facts:forall(u:state 64 F) a k,locals u=locals s ->List.In(a,k)(firstn 3 relink_write_terms) ->exists dest w,eval u a=Some(ValWord dest) /\has_word u k w /\List.In(dest,w)(firstn 3(relink_word_pairs tab nodes ni nl n p))).
{
intros u a k Loc In;unfold relink_write_terms in In;cbn [firstn List.In] in In.
assert(B:forall key v,has_word s key v->has_word u key v) by(unfold has_word;intros;rewrite Loc;assumption).
repeat destruct In as [Eq|In];try contradiction;injection Eq as <- <-.
all:eexists;eexists;split;[first[eapply node_field_eval;apply B;eassumption|apply increment_eval;apply B;exact T]|split;[apply B;eassumption|unfold relink_word_pairs;cbn [firstn List.In];tauto]].
}
destruct(scalar_writes_sound parent_stores (firstn 3 relink_write_terms) eq_refl s t _ _ Facts Run) as (Mem & Loc);auto.
Qed.
Theorem publication_frame {F} (s t:state 64 F) tab nodes ni nl n p ret:
has_word s(strlit "t")tab ->has_word s(strlit "nodes")nodes ->
has_word s(strlit "ni")ni ->has_word s(strlit "nl")nl ->
has_word s(strlit "n")n ->has_word s(strlit "p")p ->
evaluate(publish_choice,s)=(Some(panSem.Return ret),t) ->(forall cell,
memory t cell=memory s cell \/exists w,memory t cell=Word w /\ List.In(cell,w)(skipn 7(relink_word_pairs tab nodes ni nl n p))).
Proof.
intros T Nodes I Leaf Sub Parent Run.
assert(Facts:forall(u:state 64 F) a k,locals u=locals s ->List.In(a,k)(skipn 7 relink_write_terms) ->exists dest w,eval u a=Some(ValWord dest) /\has_word u k w /\List.In(dest,w)(skipn 7(relink_word_pairs tab nodes ni nl n p))).
{
intros u a k Loc In;unfold relink_write_terms in In;cbn [skipn List.In] in In.
assert(B:forall key v,has_word s key v->has_word u key v) by(unfold has_word;intros;rewrite Loc;assumption).
repeat destruct In as [Eq|In];try contradiction;injection Eq as <- <-.
all:eexists;eexists;split;[first[eapply node_field_eval;apply B;eassumption|apply increment_eval;apply B;exact T]|split;[apply B;eassumption|unfold relink_word_pairs;cbn [skipn List.In];tauto]].
}
destruct(scalar_writes_sound publish_choice (skipn 7 relink_write_terms) eq_refl s t _ _ Facts Run) as (Mem & Loc);exact Mem.
Qed.
End Qz5b0.

Module Qz5b1.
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
Import Qz3 Qz1 Qz5 Qz63 Qzc Qz10 Qz160 Qz17b Qz170 Qz17 Qz7d Qz107 Qz153 Qzdb Qz7f.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz162 Qz15d Qz46 Qz4b Qz4c Qz4d Qz49 Qz8c Qz7f Qz3c Qz5 Qz3 Qz15f Qz15b Qz64 Qz159 Qz1b Qze5 Qz17e Qz93 Qza4.
Import Qz15e Qza5 Qz17b Qz17c Qz17f.
Import Qz180.
Import Qz181 Qz17d.
Import Qz157 Qz15c.
Import Qz183 Qz182.
Import Qz184 Qz185.
Import Qz18.

Import Qz528 Qz51c.
Import Qz571 Qz529 Qz543.
Import Qz5af Qz565 Qze6.
Import alignment.
Import Qz5b0 Qz5af Qz54c Qz560 Qz3e.
Definition split_byte_cell (key d:word 64):=byte_align(key+n2w(w2n d/8))%w.
Theorem oriented_relink_fields {F} (s t:state 64 F) tab nodes order cap ni nl n p key d ret:
array_ranges tab nodes order cap ->w2n ni<=cap ->w2n p<=cap ->ni<>p ->
(forall j,j=ni \/j=nl \/j=n ->split_byte_cell key d<>node_field_word nodes j (n2w 0)) ->
has_word s(strlit "t")tab ->has_word s(strlit "nodes")nodes ->has_word s(strlit "ni")ni ->has_word s(strlit "nl")nl ->
has_word s(strlit "n")n ->has_word s(strlit "p")p ->has_word s(strlit "key")key ->has_word s(strlit "d")d ->
evaluate(relink_fields,s)=(Some(panSem.Return ret),t) ->
exists side:bool,key_bit s key d=Some side /\node_link t nodes ni 8(if side then n else nl) /\node_link t nodes ni 16(if side then nl else n).
Proof.
intros (Hdr & Room & Lim) BI BP Diff Away T Ns I L N P K D Run.
destruct(expose_orientation _ _ _ Run) as (u & v & Prep & Written & Pub).
destruct(parent_stores_frame _ _ _ _ _ _ _ _ T Ns I L N P Prep) as (Loc & Frame).
assert(B:forall k w,has_word s k w ->has_word u k w) by(unfold has_word;intros;rewrite Loc;assumption).
assert(Same:memory u(split_byte_cell key d)=memory s(split_byte_cell key d)).
{ destruct(Frame(split_byte_cell key d)) as [Eq|(w & Val & In)];[exact Eq|exfalso].
unfold relink_word_pairs in In;cbn [firstn List.In] in In;repeat destruct In as [Eq|In];try contradiction;
apply(f_equal fst) in Eq;cbn [fst] in Eq;match type of Eq with node_field_word _ ?j _=_=>apply(Away j);[auto|symmetry;exact Eq] end. }
assert(Bit:key_bit u key d=key_bit s key d).
{ unfold key_bit,loaded_byte,mem_load_byte;fold(split_byte_cell key d);rewrite Same.
destruct(evaluate_invariants _ _ _ _ Prep) as (Dom & _ & End & _);rewrite Dom,End;reflexivity. }
assert(Apart:node_field_word nodes ni(n2w 8)<>node_field_word nodes ni(n2w 16))
by(intro Eq;destruct(node_address_unique nodes order cap ni ni 8 16 Room BI BI eq_refl eq_refl Eq);discriminate).
destruct(oriented_child_links _ _ _ _ _ _ _ _ Apart (B _ _ Ns)(B _ _ I)(B _ _ L)(B _ _ N)(B _ _ K)(B _ _ D) Written)
as (side & Selected & Left & Right).
assert(Keep:forall k w,framed k orient_children=true ->has_word s k w ->has_word v k w).
{ intros k w Safe Val;unfold has_word;rewrite(framed_sound _ _ Safe _ _ _ Written Logic.I);apply B;exact Val. }
pose proof(publication_frame _ _ _ _ _ _ _ _ _ (Keep _ _ eq_refl T)(Keep _ _ eq_refl Ns)(Keep _ _ eq_refl I)
(Keep _ _ eq_refl L)(Keep _ _ eq_refl N)(Keep _ _ eq_refl P) Pub) as Last.
assert(Sep:nodes_separate tab nodes cap) by(unfold nodes_separate;pose proof(w2n_lt order);split;[lia|split;[lia|auto]]).
assert(Stable:forall off,off=8 \/off=16 ->memory t(node_field_word nodes ni(n2w off))=memory v(node_field_word nodes ni(n2w off))).
{ intros off Bound;destruct(Last(node_field_word nodes ni(n2w off))) as [Eq|(w & Val & In)];[exact Eq|exfalso].
unfold relink_word_pairs in In;cbn [skipn List.In] in In;repeat destruct In as [Eq|In];try contradiction;apply(f_equal fst) in Eq;cbn [fst] in Eq.
- apply(header_outside_nodes tab nodes cap ni(n2w off)56 Sep BI);[destruct Bound as [->| ->];reflexivity|reflexivity|exact Eq].
- destruct(node_address_unique nodes order cap p ni 8 off Room BP BI eq_refl ltac:(lia) Eq);congruence.
- destruct(node_address_unique nodes order cap p ni 16 off Room BP BI eq_refl ltac:(lia) Eq);congruence. }
exists side;rewrite <-Bit;split;[exact Selected|unfold node_link;rewrite !Stable by auto;auto].
Qed.
End Qz5b1.

Module Qz5b2.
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
Import Qz3 Qz1 Qz5 Qz63 Qzc Qz10 Qz160 Qz17b Qz170 Qz17 Qz7d Qz107 Qz153 Qzdb Qz7f.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz162 Qz15d Qz46 Qz4b Qz4c Qz4d Qz49 Qz8c Qz7f Qz3c Qz5 Qz3 Qz15f Qz15b Qz64 Qz159 Qz1b Qze5 Qz17e Qz93 Qza4.
Import Qz15e Qza5 Qz17b Qz17c Qz17f.
Import Qz180.
Import Qz181 Qz17d.
Import Qz157 Qz15c.
Import Qz183 Qz182.
Import Qz184 Qz185.
Import Qz18.

Import Qz529 Qz51c Qz53f.
Import Qz543 Qz548.
Import Qz53e Qz15a.
Import Qz563 Qz565.
Import Qz566.
Import Qz544 Qz567.
Import Qz568 Qz547 Qz52a Qz526 Qz52b Qz186.
Import Qz58b Qz187 Qz179 Qz50.




Import Qz561 Qz58e Qz598 Qz560.
Import Qz564 Qz535.
Import Qz56b Qz589.
Definition splice_projection ni nl n witness (i:word 64):=
if decide(i=ni) then n else if decide(i=nl) then witness else i.
Lemma child_path_compose field tag bits i j k:
child_path field tag bits i j ->child_path field tag bits j k ->child_path field tag bits i k.
Proof. intros A;induction A;intro B;[exact B|eapply below_child;[eassumption|eassumption|apply IHA;exact B]]. Qed.
Section Projection.
Context {F G:Type} (s:state 64 F)(t:state 64 G)(old nodes bits ni nl n witness d:word 64)(live:word 64->Prop)(tag:word 64->word 64).
Let post:=inserted_tag tag ni nl d bits.
Let proj:=splice_projection ni nl n witness.
Hypothesis tree:ordered_nodes s old bits live tag.
Hypothesis newtree:ordered_nodes t nodes bits(inserted_live live ni nl)post.
Hypothesis fresh:~live ni.
Hypothesis free:~live nl.
Hypothesis distinct:ni<>nl.
Hypothesis sub:live n.
Hypothesis rep:live witness.
Hypothesis located:below s old tag bits n witness.
Hypothesis edges:forall i (b:bool),live i ->tag i<>bits ->
let off:=if b then 16 else 8 in let c:=node_word s old i off in let next:=node_word t nodes i off in
next=c \/(next=ni /\c=n).
Hypothesis split_edge:forall b:bool,let c:=node_word t nodes ni(if b then 16 else 8) in c=n \/c=nl.
Lemma project_old i:live i ->proj i=i.
Proof. intros V;unfold proj,splice_projection;repeat destruct(decide _);subst;intuition. Qed.
Lemma project_internal:proj ni=n.
Proof. unfold proj,splice_projection;destruct(decide _);congruence. Qed.
Lemma project_leaf:proj nl=witness.
Proof. unfold proj,splice_projection;repeat destruct(decide _);congruence. Qed.
Lemma tag_before i:live i ->post i=tag i.
Proof. intros V;unfold post,inserted_tag;repeat destruct(decide _);subst;intuition. Qed.
Lemma child_tag_increases {H} (u:state 64 H) arr limit valid disc i (b:bool):
ordered_nodes u arr limit valid disc ->valid i ->disc i<>limit ->
let c:=node_word u arr i(if b then 16 else 8) in valid c /\w2n(disc i)<w2n(disc c).
Proof.
intros O V N;destruct(O i V) as (_ & _ & E);destruct(E N) as (l & h & EL & EH & VL & VH & LL & LH).
destruct b;cbn zeta;[rewrite(link_value _ _ _ _ _ (proj1 EH))|rewrite(link_value _ _ _ _ _ (proj1 EL))];auto.
Qed.
Theorem project_spliced_path i j:below t nodes post bits i j ->inserted_live live ni nl i ->
inserted_live live ni nl j /\below s old tag bits(proj i)(proj j) /\(live i ->j=nl ->w2n(tag i)<w2n d).
Proof.
intro Path;induction Path as [v|v b c leaf Internal Edge Rest IH].
- intro V;split;[exact V|split;[apply below_self|intros L ->;contradiction]].
- intro V;pose proof(child_tag_increases t nodes bits _ post v b newtree V Internal) as (CV & Rise);rewrite Edge in CV,Rise.
destruct(IH CV) as (End & Project & Rank);split;[exact End|].
destruct V as [Old|[Eq|Eq]].
+ assert(N:tag v<>bits) by(rewrite <-(tag_before v Old);exact Internal).
pose proof(child_tag_increases s old bits live tag v b tree Old N) as (LC & OC).
destruct(edges v b Old N) as [Same|(New & From)].
* rewrite <-Edge,Same in Project,Rank;rewrite(project_old _ LC) in Project.
split;[rewrite(project_old _ Old);eapply below_child;[exact N|reflexivity|exact Project]|intros _ Last;specialize(Rank LC Last);lia].
* rewrite <-Edge,New,project_internal in Project;split.
-- rewrite(project_old _ Old);eapply below_child;[exact N|exact From|exact Project].
-- intros _ _;rewrite <-Edge,New,(tag_before _ Old) in Rise;unfold post,inserted_tag in Rise;destruct(decide(ni=ni));[exact Rise|congruence].
+ subst v;split;[rewrite project_internal|intros L;contradiction].
destruct(split_edge b) as [E|E];rewrite <-Edge,E in Project.
* rewrite(project_old _ sub) in Project;exact Project.
* rewrite project_leaf in Project;eapply child_path_compose;[exact located|exact Project].
+ subst v;exfalso;apply Internal;unfold post,inserted_tag;repeat destruct(decide _);congruence.
Qed.
End Projection.
End Qz5b2.

Module Qz5b3.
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
Import Qz3 Qz1 Qz5 Qz63 Qzc Qz10 Qz160 Qz17b Qz170 Qz17 Qz7d Qz107 Qz153 Qzdb Qz7f.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz162 Qz15d Qz46 Qz4b Qz4c Qz4d Qz49 Qz8c Qz7f Qz3c Qz5 Qz3 Qz15f Qz15b Qz64 Qz159 Qz1b Qze5 Qz17e Qz93 Qza4.
Import Qz15e Qza5 Qz17b Qz17c Qz17f.
Import Qz180.
Import Qz181 Qz17d.
Import Qz157 Qz15c.
Import Qz183 Qz182.
Import Qz184 Qz185.
Import Qz18.

Import Qz529 Qz51c Qz53f.
Import Qz543 Qz548.
Import Qz53e Qz15a.
Import Qz563 Qz565.
Import Qz566.
Import Qz544 Qz567.
Import Qz568 Qz547 Qz52a Qz526 Qz52b Qz186.
Import Qz58b Qz187 Qz179 Qz50.




Import Qz561 Qz58e Qz598 Qz560.
Import Qz564 Qz535.
Import Qz56b Qz589.
Import Qz5b2.
Section Partitions.
Context {F G:Type} (s:state 64 F)(t:state 64 G)(old nodes bits ni nl n witness d:word 64)(live:word 64->Prop)(tag:word 64->word 64).
Let post:=inserted_tag tag ni nl d bits.
Let proj:=splice_projection ni nl n witness.
Hypothesis tree:ordered_nodes s old bits live tag.
Hypothesis newtree:ordered_nodes t nodes bits(inserted_live live ni nl)post.
Hypothesis fresh:~live ni.
Hypothesis free:~live nl.
Hypothesis distinct:ni<>nl.
Hypothesis sub:live n.
Hypothesis rep:live witness.
Hypothesis located:below s old tag bits n witness.
Hypothesis edges:forall i (b:bool),live i ->tag i<>bits ->
let off:=if b then 16 else 8 in let c:=node_word s old i off in let next:=node_word t nodes i off in
next=c \/(next=ni /\c=n).
Hypothesis split_edge:forall b:bool,let c:=node_word t nodes ni(if b then 16 else 8) in c=n \/c=nl.
Variables stored new_stored:word 64->word 64.
Hypothesis old_prefix:shared_key_prefix s old live tag stored bits.
Hypothesis cut:w2n d<w2n(tag n).
Hypothesis witness_leaf:tag witness=bits.
Hypothesis old_key:forall x q,live x ->tag x=bits ->w2n q<w2n bits ->key_bit t(new_stored x)q=key_bit s(stored x)q.
Hypothesis new_key:forall q,w2n q<w2n d ->key_bit t(new_stored nl)q=key_bit s(stored witness)q.
Let image_path:=project_spliced_path s t old nodes bits ni nl n witness d live tag tree newtree fresh free distinct sub located edges split_edge.
Variable side:bool.
Hypothesis partition:partitioned_keys s old live tag stored bits.
Hypothesis new_bit:key_bit t(new_stored nl)d=Some side.
Hypothesis opposing:forall x,tag x=bits ->below s old tag bits n x ->key_bit s(stored x)d=Some(negb side).
Hypothesis orient:forall b:bool,node_word t nodes ni(if b then 16 else 8)=(if Bool.eqb b side then nl else n).
Lemma terminal_path_eq field disc (limit i j:word 64):disc i=limit ->child_path field disc limit i j ->j=i.
Proof. intros Leaf Path;inversion Path;congruence. Qed.
Theorem spliced_key_partition:partitioned_keys t nodes(inserted_live live ni nl)post new_stored bits.
Proof.
intros i b x V Internal Leaf Path.
pose proof(child_tag_increases t nodes bits _ post i b newtree V Internal) as (LC & Rise).
set(c:=node_word t nodes i(if b then 16 else 8)) in *.
destruct(image_path c x Path LC) as (LX & AX & RX).
assert(Tni:post ni=d) by(unfold post,inserted_tag;destruct(decide _);congruence).
assert(Tnl:post nl=bits) by(unfold post,inserted_tag;repeat destruct(decide _);congruence).
assert(Pni:proj ni=n) by exact(project_internal ni nl n witness).
assert(Pnl:proj nl=witness) by(unfold proj,splice_projection;repeat destruct(decide _);congruence).
assert(TO:forall j,live j ->post j=tag j) by exact(tag_before old bits ni nl n witness d live tag fresh free).
assert(PO:forall j,live j ->proj j=j) by exact(project_old old ni nl n witness live fresh free).
change(below s old tag bits(proj c)(proj x)) in AX.
destruct V as [Old|[->| ->]].
- rewrite(TO i Old) in Internal,Rise|-*.
pose proof(child_tag_increases s old bits live tag i b tree Old Internal) as (CO & Inc).
assert(Port:proj c=node_word s old i(if b then 16 else 8)).
{ destruct(edges i b Old Internal) as [Same|(New & From)];[fold c in Same|fold c in New].
- rewrite Same;apply PO;exact CO.
- rewrite New,Pni;congruence. }
rewrite Port in AX.
pose proof(proj1(proj2(newtree c LC))) as Limit.
assert(Rank:x=nl ->w2n(tag i)<w2n d).
{ intro Last;assert(Full:below t nodes post bits i nl) by(rewrite <-Last;eapply below_child;[rewrite(TO i Old);exact Internal|reflexivity|exact Path]).
exact(proj2(proj2(image_path i nl Full (or_introl Old))) Old eq_refl). }
destruct LX as [L|[->| ->]].
+ rewrite(TO x L) in Leaf;rewrite(PO x L) in AX;rewrite(old_key x (tag i) L Leaf ltac:(lia));exact(partition i b x Old Internal Leaf AX).
+ rewrite Tni in Leaf;pose proof(proj1(proj2(tree n sub)));rewrite Leaf in cut;lia.
+ rewrite Pnl in AX;rewrite(new_key _ (Rank eq_refl));exact(partition i b witness Old Internal witness_leaf AX).
- rewrite Tni;assert(C:c=(if Bool.eqb b side then nl else n)) by apply orient.
destruct(Bool.eqb b side) eqn:Test.
+ apply Bool.eqb_prop in Test;subst b;rewrite C in Path.
assert(X:x=nl) by(exact(terminal_path_eq _ _ _ _ _ Tnl Path));subst x;exact new_bit.
+ assert(B:b=negb side) by(destruct b,side;cbn in *;try reflexivity;discriminate).
assert(X:x<>nl) by(intro E;rewrite C in RX;specialize(RX sub E);lia).
destruct LX as [L|[E|E]];[|subst x;rewrite Tni in Leaf;pose proof(proj1(proj2(tree n sub)));rewrite Leaf in cut;lia|contradiction].
rewrite(TO x L) in Leaf;rewrite C,(PO n sub),(PO x L) in AX;pose proof(proj1(proj2(tree n sub))) as Limit.
rewrite(old_key x d L Leaf ltac:(lia)),B;exact(opposing x Leaf AX).
- contradiction.
Qed.
End Partitions.
End Qz5b3.

Module Qz5b4.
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
Import Qz3 Qz1 Qz5 Qz63 Qzc Qz10 Qz160 Qz17b Qz170 Qz17 Qz7d Qz107 Qz153 Qzdb Qz7f.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz162 Qz15d Qz46 Qz4b Qz4c Qz4d Qz49 Qz8c Qz7f Qz3c Qz5 Qz3 Qz15f Qz15b Qz64 Qz159 Qz1b Qze5 Qz17e Qz93 Qza4.
Import Qz15e Qza5 Qz17b Qz17c Qz17f.
Import Qz180.
Import Qz181 Qz17d.
Import Qz157 Qz15c.
Import Qz183 Qz182.
Import Qz184 Qz185.
Import Qz18.

Import Qz529 Qz51c Qz53f.
Import Qz543 Qz548.
Import Qz53e Qz15a.
Import Qz563 Qz565.
Import Qz566.
Import Qz544 Qz567.
Import Qz568 Qz547 Qz52a Qz526 Qz52b Qz186.
Import Qz58b Qz187 Qz179 Qz50.




Import Qz561 Qz58e Qz598 Qz560.
Import Qz564 Qz535.
Import Qz56b Qz589.
Import Qz5b2.
Section Prefix.
Context {F G:Type} (s:state 64 F)(t:state 64 G)(old nodes bits ni nl n witness d:word 64)(live:word 64->Prop)(tag:word 64->word 64).
Let post:=inserted_tag tag ni nl d bits.
Let proj:=splice_projection ni nl n witness.
Hypothesis tree:ordered_nodes s old bits live tag.
Hypothesis newtree:ordered_nodes t nodes bits(inserted_live live ni nl)post.
Hypothesis fresh:~live ni.
Hypothesis free:~live nl.
Hypothesis distinct:ni<>nl.
Hypothesis sub:live n.
Hypothesis rep:live witness.
Hypothesis located:below s old tag bits n witness.
Hypothesis edges:forall i (b:bool),live i ->tag i<>bits ->
let off:=if b then 16 else 8 in let c:=node_word s old i off in let next:=node_word t nodes i off in
next=c \/(next=ni /\c=n).
Hypothesis split_edge:forall b:bool,let c:=node_word t nodes ni(if b then 16 else 8) in c=n \/c=nl.
Variables stored new_stored:word 64->word 64.
Hypothesis old_prefix:shared_key_prefix s old live tag stored bits.
Hypothesis cut:w2n d<w2n(tag n).
Hypothesis witness_leaf:tag witness=bits.
Hypothesis old_key:forall x q,live x ->tag x=bits ->w2n q<w2n bits ->key_bit t(new_stored x)q=key_bit s(stored x)q.
Hypothesis new_key:forall q,w2n q<w2n d ->key_bit t(new_stored nl)q=key_bit s(stored witness)q.
Let image_path:=project_spliced_path s t old nodes bits ni nl n witness d live tag tree newtree fresh free distinct sub located edges split_edge.
Lemma projected_key x q:inserted_live live ni nl x ->post x=bits ->w2n q<w2n bits ->(x=nl ->w2n q<w2n d) ->
tag(proj x)=bits /\key_bit t(new_stored x)q=key_bit s(stored(proj x))q.
Proof.
intros [V|[->| ->]] Leaf Small Limit.
- assert(P:proj x=x) by(apply(project_old old ni nl n witness live fresh free);assumption).
assert(T:post x=tag x) by(apply(tag_before old bits ni nl n witness d live tag fresh free);assumption).
rewrite P;rewrite T in Leaf;split;[exact Leaf|apply old_key;assumption].
- pose proof(proj1(proj2(tree n sub))) as N;unfold post,inserted_tag in Leaf;destruct(decide(ni=ni));[rewrite Leaf in cut;lia|contradiction].
- assert(P:proj nl=witness) by(unfold proj,splice_projection;repeat destruct(decide _);congruence).
rewrite P;split;[exact witness_leaf|apply new_key;apply Limit;reflexivity].
Qed.
Theorem spliced_shared_prefix:shared_key_prefix t nodes(inserted_live live ni nl)post new_stored bits.
Proof.
intros i x y V X Y PX PY q Q.
destruct(image_path i x PX V) as (LX & AX & RX);destruct(image_path i y PY V) as (LY & AY & RY).
pose proof(proj1(proj2(newtree i V))) as Bound.
destruct V as [Old|[->| ->]].
- assert(T:post i=tag i) by(apply(tag_before old bits ni nl n witness d live tag fresh free);assumption).
rewrite T in Q;assert(P:proj i=i) by(apply(project_old old ni nl n witness live fresh free);assumption).
change(below s old tag bits(proj i)(proj x)) in AX;change(below s old tag bits(proj i)(proj y)) in AY;rewrite P in AX,AY.
destruct(projected_key x q LX X ltac:(rewrite T in Bound;lia) ltac:(intros E;specialize(RX Old E);lia)) as (TX & KX).
destruct(projected_key y q LY Y ltac:(rewrite T in Bound;lia) ltac:(intros E;specialize(RY Old E);lia)) as (TY & KY).
rewrite KX,KY;exact(old_prefix i (proj x)(proj y) Old TX TY AX AY q Q).
- assert(T:post ni=d) by(unfold post,inserted_tag;destruct(decide _);congruence).
rewrite T in Q,Bound;change(below s old tag bits(proj ni)(proj x)) in AX;change(below s old tag bits(proj ni)(proj y)) in AY;
assert(P:proj ni=n) by(unfold proj,splice_projection;destruct(decide _);congruence);rewrite P in AX,AY.
destruct(projected_key x q LX X ltac:(lia) ltac:(auto)) as (TX & KX);destruct(projected_key y q LY Y ltac:(lia) ltac:(auto)) as (TY & KY).
rewrite KX,KY;apply(old_prefix n (proj x)(proj y) sub TX TY AX AY q);lia.
- assert(T:post nl=bits) by(unfold post,inserted_tag;repeat destruct(decide _);congruence).
assert(Same:forall z,below t nodes post bits nl z ->z=nl) by(intros z Path;inversion Path;subst;congruence).
rewrite(Same x PX),(Same y PY);reflexivity.
Qed.
End Prefix.
End Qz5b4.

Module Qz5b5.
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
Import Qz3 Qz1 Qz5 Qz63 Qzc Qz10 Qz160 Qz17b Qz170 Qz17 Qz7d Qz107 Qz153 Qzdb Qz7f.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz162 Qz15d Qz46 Qz4b Qz4c Qz4d Qz49 Qz8c Qz7f Qz3c Qz5 Qz3 Qz15f Qz15b Qz64 Qz159 Qz1b Qze5 Qz17e Qz93 Qza4.
Import Qz15e Qza5 Qz17b Qz17c Qz17f.
Import Qz180.
Import Qz181 Qz17d.
Import Qz157 Qz15c.
Import Qz183 Qz182.
Import Qz184 Qz185.
Import Qz18.

Import Qz529 Qz51c Qz53f.
Import Qz543 Qz548.
Import Qz53e Qz535.
Import Qz563 Qz565.
Import Qz56a Qz575 Qz573 Qz564 Qz570 Qz15a.
Theorem exact_splice_edges {F} (s t:state 64 F) tab nodes order cap ni nl n p bits live tag ret:
array_ranges tab nodes order cap ->w2n ni<=cap ->w2n nl<=cap ->w2n n<=cap ->w2n p<=cap ->
ordered_nodes s nodes bits live tag ->(forall i,live i ->w2n i<=cap) ->(forall i,live i ->i<>n2w 0) ->~live ni ->
(live p ->recorded_edge s nodes p n) ->has_word s(strlit "t")tab ->eval s(table_arg 40)=Some(ValWord nodes) ->
has_word s(strlit "ni")ni ->has_word s(strlit "nl")nl ->has_word s(strlit "n")n ->has_word s(strlit "p")p ->
evaluate(insertion_relink,s)=(Some(panSem.Return ret),t) ->
forall i (b:bool),live i ->tag i<>bits ->
let off:=if b then 16 else 8 in let c:=node_word s nodes i off in let next:=node_word t nodes i off in next=c \/(next=ni /\c=n).
Proof.
intros Range BI BL BN BP Tree Bound NZ Fresh Parent T Read I L N P Run i b Live Internal.
destruct(Tree i Live) as (_ & _ & Children);destruct(Children Internal) as (l & h & Left & Right & _).
assert(O:forall off c,(off=8 \/off=16) ->valid_field s nodes i off c ->
node_word t nodes i off=c \/(node_word t nodes i off=ni /\ c=n)).
{ intros off c Port V;destruct(N.eq_dec(w2n i)(w2n p)) as [E|Other].
- assert(Eq:i=p) by(apply word_eq_w2n;exact E);subst i.
destruct(insertion_parent_edges s t tab nodes order cap ni nl n p l ret Range BI BL BN BP ltac:(intros Eq;apply Fresh;rewrite <-Eq;exact Live)
(NZ p Live) T Read I L N P Left Run) as (_ & Written).
specialize(Written off Port);destruct(decide(off=publish_offset l n)) as [Hit|Miss].
+ right;split;[apply(link_value _ _ _ _ _ Written)|].
destruct(Parent Live) as [EL|EH];unfold publish_offset in Hit;
destruct(decide(l=n)) as [Same|Diff];subst off;unfold valid_field,node_link in *;intuition congruence.
+ left;apply(link_value _ _ _ _ _);unfold node_link;rewrite Written;exact(proj1 V).
- destruct(old_splice_edge s t tab nodes order cap ni nl n p ret i off c Range BI BL BN BP (Bound i Live) ltac:(intro Eq;apply Fresh;rewrite <-Eq;exact Live) Port V T Read I L N P Run) as [Same|(Eq & _)].
+ left;exact(link_value _ _ _ _ _ (proj1 Same)).
+ contradiction Other;rewrite Eq;reflexivity. }
destruct b;cbn zeta;[rewrite(link_value _ _ _ _ _ (proj1 Right));apply O;[auto|exact Right]|rewrite(link_value _ _ _ _ _ (proj1 Left));apply O;[auto|exact Left]].
Qed.
End Qz5b5.

Module Qz5b6.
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
Import Qz3 Qz1 Qz5 Qz63 Qzc Qz10 Qz160 Qz17b Qz170 Qz17 Qz7d Qz107 Qz153 Qzdb Qz7f.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz162 Qz15d Qz46 Qz4b Qz4c Qz4d Qz49 Qz8c Qz7f Qz3c Qz5 Qz3 Qz15f Qz15b Qz64 Qz159 Qz1b Qze5 Qz17e Qz93 Qza4.
Import Qz15e Qza5 Qz17b Qz17c Qz17f.
Import Qz180.
Import Qz181 Qz17d.
Import Qz157 Qz15c.
Import Qz183 Qz182.
Import Qz184 Qz185.
Import Qz18.

Import Qz528 Qz51c.
Import Qz571 Qz529 Qz543.
Import Qz5af Qz565 Qze6.
Import alignment.
Import Qz5b0 Qz5af Qz54c Qz560 Qz3e.
Import Qz5b1.
Theorem oriented_insertion_relink {F} (s t:state 64 F) tab nodes order cap ni nl n p key d ret:
array_ranges tab nodes order cap ->w2n ni<=cap ->w2n p<=cap ->ni<>p ->
(forall j,j=ni \/j=nl \/j=n ->split_byte_cell key d<>node_field_word nodes j (n2w 0)) ->
has_word s(strlit "t")tab ->eval s(table_arg 40)=Some(ValWord nodes) ->has_word s(strlit "ni")ni ->has_word s(strlit "nl")nl ->
has_word s(strlit "n")n ->has_word s(strlit "p")p ->has_word s(strlit "key")key ->has_word s(strlit "d")d ->
evaluate(insertion_relink,s)=(Some(panSem.Return ret),t) ->
exists side:bool,key_bit s key d=Some side /\node_link t nodes ni 8(if side then n else nl) /\node_link t nodes ni 16(if side then nl else n).
Proof.
intros Range BI BP Fresh Away T Read I L N P K D Run.
change(evaluate(Seq(Assign Local(strlit "nodes")(table_arg 40))relink_fields,s)=(Some(panSem.Return ret),t)) in Run.
rewrite evaluate_eqn in Run;cbn [evaluate_body] in Run;rewrite fix_clock_evaluate,(evaluate_eqn(Assign _ _ _)) in Run;
cbn [evaluate_body] in Run;rewrite Read in Run;destruct(is_valid_value _ _ _ _) in Run;[|discriminate Run].
lazymatch type of Run with evaluate(_,?u)=_=>set(mid:=u) in Run end.
exact(oriented_relink_fields mid t tab nodes order cap ni nl n p key d ret Range BI BP Fresh Away
ltac:(apply bind_other;[discriminate|exact T]) ltac:(apply bind_same)
ltac:(apply bind_other;[discriminate|exact I]) ltac:(apply bind_other;[discriminate|exact L])
ltac:(apply bind_other;[discriminate|exact N]) ltac:(apply bind_other;[discriminate|exact P])
ltac:(apply bind_other;[discriminate|exact K]) ltac:(apply bind_other;[discriminate|exact D]) Run).
Qed.
End Qz5b6.

Module Qz5b7.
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
Import Qz3 Qz1 Qz5 Qz63 Qzc Qz10 Qz160 Qz17b Qz170 Qz17 Qz7d Qz107 Qz153 Qzdb Qz7f.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz162 Qz15d Qz46 Qz4b Qz4c Qz4d Qz49 Qz8c Qz7f Qz3c Qz5 Qz3 Qz15f Qz15b Qz64 Qz159 Qz1b Qze5 Qz17e Qz93 Qza4.
Import Qz15e Qza5 Qz17b Qz17c Qz17f.
Import Qz180.
Import Qz181 Qz17d.
Import Qz157 Qz15c.
Import Qz183 Qz182.
Import Qz184 Qz185.
Import Qz18.

Import Qz529 Qz51c Qz53f.
Import Qz543 Qz548.
Import Qz53e Qz15a.
Import Qz563 Qz565.
Import Qz566.
Import Qz544 Qz567.
Import Qz568 Qz547 Qz52a Qz526 Qz52b Qz186.
Import Qz58b Qz187 Qz179 Qz50.




Import Qz561 Qz58e Qz598 Qz560.
Import Qz564 Qz535.
Import Qz56b Qz589.
Import Qz5b2.
Import Qz5b3 Qz5b4 Qz570 Qz5b5 Qz5b1 Qz5b6 Qz54d Qz553.
Theorem relink_preserves_key_routing {F} (s t:state 64 F) tab nodes ord cap bits ni nl n p witness d key live tag stored side ret:
let post:=inserted_tag tag ni nl d bits in
ordered_nodes s nodes bits live tag ->ordered_nodes t nodes bits(inserted_live live ni nl)post ->
~live ni ->~live nl ->ni<>nl ->ni<>p ->live n ->below s nodes tag bits n witness ->tag witness=bits ->w2n d<w2n(tag n) ->
(forall i,live i ->w2n i<=cap) ->(forall i,live i ->i<>n2w 0) ->(live p ->recorded_edge s nodes p n) ->
partitioned_keys s nodes live tag stored bits ->shared_key_prefix s nodes live tag stored bits ->
key_bit s key d=Some side ->key_bit s(stored nl)d=Some side ->
(forall q,w2n q<w2n d ->key_bit s(stored nl)q=key_bit s(stored witness)q) ->
(forall x,tag x=bits ->below s nodes tag bits n x ->key_bit s(stored x)d=Some(negb side)) ->
array_ranges tab nodes ord cap ->w2n ni<=cap ->w2n nl<=cap ->w2n p<=cap ->
away_from_links tab nodes cap(split_byte_cell key d) ->
(forall i q,w2n i<=cap ->w2n q<w2n bits ->away_from_links tab nodes cap(split_byte_cell(stored i)q)) ->
has_word s(strlit "t")tab ->eval s(table_arg 40)=Some(ValWord nodes) ->has_word s(strlit "ni")ni ->
has_word s(strlit "nl")nl ->has_word s(strlit "n")n ->has_word s(strlit "p")p ->has_word s(strlit "key")key ->has_word s(strlit "d")d ->
evaluate(insertion_relink,s)=(Some(panSem.Return ret),t) ->
partitioned_keys t nodes(inserted_live live ni nl)post stored bits /\shared_key_prefix t nodes(inserted_live live ni nl)post stored bits.
Proof.
intros post Tree New Fresh Free Dist NP Sub Located Leaf Cut Bounds NZ Parent Part Prefix Query NewBit Earlier Opp Range BI BL BP Away Safe T Read I L N P K D Run.
pose proof(Bounds n Sub) as BN;pose proof(proj1(proj2(Tree n Sub))) as Limit.
pose proof(exact_splice_edges s t tab nodes ord cap ni nl n p bits live tag ret Range BI BL BN BP Tree Bounds NZ Fresh Parent T Read I L N P Run) as Edges.
destruct(oriented_insertion_relink s t tab nodes ord cap ni nl n p key d ret Range BI BP NP
ltac:(intros j Cases;apply(proj2 Away j 0);[destruct Cases as [->|[->| ->]];assumption|reflexivity])
T Read I L N P K D Run) as (b & Val & Left & Right);rewrite Query in Val;injection Val as <-.
assert(Orient:forall b:bool,node_word t nodes ni(if b then 16 else 8)=(if Bool.eqb b side then nl else n)).
{ intros b;destruct b,side;cbn;apply link_value;assumption. }
assert(Split:forall b:bool,let c:=node_word t nodes ni(if b then 16 else 8) in c=n \/c=nl).
{ intro b;cbn zeta;rewrite Orient;destruct(Bool.eqb b side);auto. }
assert(Keep:forall i q,w2n i<=cap ->w2n q<w2n bits ->key_bit t(stored i)q=key_bit s(stored i)q).
{ intros i q B Q;unfold key_bit;rewrite(relink_bytes s t tab nodes cap ni nl n p ret BI BL BN BP T Read I L N P Run _ (Safe i q B Q));reflexivity. }
assert(Old:forall i q,live i ->tag i=bits ->w2n q<w2n bits ->key_bit t(stored i)q=key_bit s(stored i)q) by(intros;apply Keep;auto).
assert(NewPrefix:forall q,w2n q<w2n d ->key_bit t(stored nl)q=key_bit s(stored witness)q) by(intros q Q;rewrite Keep by lia;auto).
split.
- exact(spliced_key_partition s t nodes nodes bits ni nl n witness d live tag Tree New Fresh Free Dist Sub Located Edges Split stored stored Cut Leaf Old NewPrefix side Part ltac:(rewrite Keep by lia;exact NewBit) Opp Orient).
- exact(spliced_shared_prefix s t nodes nodes bits ni nl n witness d live tag Tree New Fresh Free Dist Sub Located Edges Split stored stored Prefix Cut Leaf Old NewPrefix).
Qed.
End Qz5b7.

Module Qz5b8.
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
Import Qz3 Qz1 Qz5 Qz63 Qzc Qz10 Qz160 Qz17b Qz170 Qz17 Qz7d Qz107 Qz153 Qzdb Qz7f.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz162 Qz15d Qz46 Qz4b Qz4c Qz4d Qz49 Qz8c Qz7f Qz3c Qz5 Qz3 Qz15f Qz15b Qz64 Qz159 Qz1b Qze5 Qz17e Qz93 Qza4.
Import Qz15e Qza5 Qz17b Qz17c Qz17f.
Import Qz180.
Import Qz181 Qz17d.
Import Qz157 Qz15c.
Import Qz183 Qz182.
Import Qz184 Qz185.
Import Qz18.

Import Qz529 Qz51c Qz53f.
Import Qz543 Qz548.
Import Qz53e Qz15a Qz535.
Import Qz563 Qz564 Qz565.
Import Qz566.
Import Qz544 Qz567.
Import Qz576 Qz56b Qz56d Qz577 Qz56f Qz570.
Import alignment.
Import Qz560 Qz5a9 Qz59c Qz598 Qz59f Qz553 Qz54d Qz561 Qz5ad Qz583 Qz599 Qz58e Qz589.
Import Qz186 Qz5ae Qz185 Qz526 Qz568 Qz5b1 Qz562 Qz5b7 Qz5b6.
Theorem publish_separated_split {F} (s t:state 64 F) tab keys nodes order root size stride pos ni nl n p d cap live tag key witness side ret:
let bits:=(n2w size*n2w 8)%w in let stored:=fun i=>slot_address keys i stride in
initialized_split s tab keys nodes order root size stride pos ni nl n p d cap live tag ->
(forall i,live i ->i<>n2w 0) ->w2n nl<=cap ->w2n pos<=cap ->ni<>nl ->ni<>n2w 0 ->nl<>n2w 0 ->~live ni ->~live nl ->live n ->
w2n d<w2n(tag n) ->below s nodes tag bits n witness ->tag witness=bits ->
partitioned_keys s nodes live tag stored bits ->shared_key_prefix s nodes live tag stored bits ->
key_bit s key d=Some side ->key_bit s(stored nl)d=Some side ->
(forall q,w2n q<w2n d ->key_bit s(stored nl)q=key_bit s(stored witness)q) ->
(forall x,tag x=bits ->below s nodes tag bits n x ->key_bit s(stored x)d=Some(negb side)) ->
w2n keys+(cap+1)*stride<=w2n nodes ->size<=stride ->separated_query tab order cap key size ->w2n key+size<=dimword 64 ->
has_word s(strlit "t")tab ->has_word s(strlit "ni")ni ->has_word s(strlit "nl")nl ->has_word s(strlit "n")n ->has_word s(strlit "p")p ->has_word s(strlit "key")key ->has_word s(strlit "d")d ->
evaluate(insertion_relink,s)=(Some(panSem.Return ret),t) ->
routed_index t tab nodes order(splice_root p ni root)size(pos+n2w 1)%w cap(inserted_live live ni nl)(inserted_tag tag ni nl d bits)stored.
Proof.
intros bits stored (Layout & (Root & Tree & TL & Back & Entries) & Parent & TI & D8 & D16) NZ BL Pos Dist IZ LZ Fresh Free Sub Cut Located Leaf Part Prefix Query NewBit Earlier Opp Room Width Above SR T I L N P K D Run.
assert(Ordinal:w2n(node_word s nodes nl 16)<=cap) by(rewrite(link_value _ _ _ _ _ Back);exact Pos).
pose proof(general_splice_indexed s t tab nodes order keys size stride cap root(pos+n2w 1)%w ni nl n p d live tag ret Layout Root Tree NZ BL Dist IZ LZ Fresh Free Sub Parent Cut TI TL Ordinal D8 D16 Entries T I L N P Run) as Done.
pose proof Layout as (Ranges & BI & _ & Low & _ & _ & _ & _ & _ & Ns & _).
pose proof Tree as (Ordered & _ & Bounds & _);pose proof Done as (_ & _ & _ & _ & _ & _ & _ & (NewTree & _) & _).
pose proof Ranges as (Hdr & NR & OR);change(w2n heap_limit) with 2952790016 in OR.
assert(Small:size*8<dimword 64) by(change(dimword 64) with 18446744073709551616;nia).
assert(WidthBits:w2n bits=size*8) by(unfold bits;rewrite word_mul_n2w,w2n_n2w,N.mod_small by exact Small;reflexivity).
assert(BP:w2n p<=cap) by(destruct Parent as [(-> & _)|(V & _)];[apply N.le_0_l|apply Bounds;exact V]).
assert(NP:ni<>p) by(destruct Parent as [(-> & _)|(V & _)];[exact IZ|intro Eq;apply Fresh;rewrite Eq;exact V]).
assert(Edge:live p ->recorded_edge s nodes p n) by(intro V;destruct Parent as [(Z & _)|(_ & _ & H)];[contradiction(NZ _ V Z)|exact H]).
assert(Safe:forall i q,w2n i<=cap ->w2n q<w2n bits ->away_from_links tab nodes cap(split_byte_cell(stored i)q)).
{ intros i q Ix Q;set(j:=w2n q/8);assert(J:j<size) by(unfold j;apply N.Div0.div_lt_upper_bound;lia).
assert(Prod:w2n i*stride<=cap*stride) by(apply N.mul_le_mono_r;exact Ix).
assert(Slot:w2n(stored i)=w2n keys+w2n i*stride) by(unfold stored,slot_address;apply byte_offset_value;pose proof(w2n_lt nodes);nia).
assert(Addr:w2n(byte_offset(stored i)j)=w2n(stored i)+j) by(apply byte_offset_value;pose proof(w2n_lt nodes);nia).
change(away_from_links tab nodes cap(byte_align(byte_offset(stored i)j)));apply(key_byte_away _ _ _ _ _ Ranges);lia. }
assert(Away:away_from_links tab nodes cap(split_byte_cell key d)).
{ pose proof(proj1(proj2(Ordered n Sub))) as Bound;change(w2n(tag n)<=w2n bits) in Bound.
assert(B:w2n d/8<size) by(apply N.Div0.div_lt_upper_bound;lia).
exact(proj1(proj2(separated_byte_addresses tab nodes order cap key size Ranges Above SR (w2n d/8) B))). }
split;[exact Done|rewrite <-word_mul_n2w;exact(relink_preserves_key_routing s t tab nodes order cap bits ni nl n p witness d key live tag stored side ret Ordered NewTree Fresh Free Dist NP Sub Located Leaf Cut Bounds NZ Edge Part Prefix Query NewBit Earlier Opp Ranges BI BL BP Away Safe T (header_read_at _ _ _ _ T(proj1 Ns)(proj2 Ns)) I L N P K D Run)].
Qed.
Theorem separated_leaf_key_facts {F} (s t:state 64 F) tab keys nodes order pos size stride cap root nl n witness d key side live tag value ret:
let bits:=(n2w size*n2w 8)%w in let stored:=fun i=>slot_address keys i stride in
insertion_table_layout s tab keys nodes order pos size stride cap ->node_header s tab(n2w 0)nl cap stride ->
rollback_tree s nodes root bits cap live tag ->live n ->~live nl ->w2n nl<=cap ->w2n pos<cap ->w2n d<w2n bits ->
split_key_facts s nodes bits live tag stored n witness d side ->key_bit s key d=Some side ->
(forall q,w2n q<w2n d ->key_bit s key q=key_bit s(stored witness)q) ->
separated_query tab order cap key size ->w2n key+size<=dimword 64 ->
mapped s ->has_word s(strlit "t")tab ->has_word s(strlit "key")key ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->
evaluate(function_body guestFn_htab_new_leaf,s)=(Some(panSem.Return ret),t) ->
staged_key_facts t nodes bits live tag stored n witness d nl key side.
Proof.
intros bits stored Lay Head Tree Sub Fresh B Pos Cut Facts Query Earlier Above SR M T K V Run.
pose proof Lay as (Ranges & Low & Room & _ & Width & _);pose proof Ranges as (_ & NR & OR);change(w2n heap_limit) with 2952790016 in OR.
assert(WidthBits:w2n bits=size*8) by(unfold bits;rewrite word_mul_n2w,w2n_n2w,N.mod_small;[reflexivity|change(dimword 64) with 18446744073709551616;nia]).
assert(Prod:w2n nl*stride<=cap*stride) by(apply N.mul_le_mono_r;exact B).
assert(Sep:w2n(slot_address keys nl stride)+size<=w2n key \/w2n key+size<=w2n(slot_address keys nl stride)).
{ unfold slot_address;rewrite byte_offset_value by(pose proof(w2n_lt nodes);nia);unfold separated_query,key_above_table in Above;nia. }
pose proof(unused_leaf_bits s t tab nl size stride keys nodes order pos cap value key ret K SR Sep
ltac:(intros j J;apply(proj1(proj1(proj2(separated_byte_addresses tab nodes order cap key size Ranges Above SR j J)))64);lia)
M T V Head B Pos Lay Run) as Copy.
destruct(unused_leaf_old_records s t tab nl size stride keys nodes order pos cap value ret M T V Head B Pos Lay Run) as (Keep & _).
pose proof Tree as (O & _ & Bound & _).
assert(Field:forall i off,live i ->off<32 ->memory t(node_field_word nodes i(n2w off))=memory s(node_field_word nodes i(n2w off))) by(intros i off L J;apply Keep;[exact(Bound i L)|intro E;apply Fresh;rewrite <-E;exact L|exact J]).
assert(Tr:rollback_tree t nodes root bits cap live tag).
{ apply(rollback_tree_transfer s t nodes nodes root bits cap live tag Tree);intros i off L J;split;[exact(Field i off L J)|rewrite(proj1(evaluate_invariants _ _ _ _ Run));auto]. }
assert(Links:link_frame s t nodes nodes bits live tag) by(intros i b L I;unfold node_word;rewrite Field;[reflexivity|exact L|destruct b;reflexivity]).
assert(Old:forall i q,live i ->tag i=bits ->w2n q<w2n bits ->key_bit t(stored i)q=key_bit s(stored i)q).
{ intros i q L _ Q;apply(proj2(Copy q ltac:(lia)));[intro Eq;apply Fresh;rewrite <-Eq;exact L|exact(Bound i L)]. }
split;[exact(move_split_key_facts s t nodes nodes bits live tag stored stored n witness d side O(proj1 Tr) Sub Cut Links Old Facts)|].
split;[rewrite(unused_leaf_keeps_separated_query s t tab nl size stride keys nodes order pos cap value key ret M T V Head B Pos Lay Above SR Run d ltac:(lia));exact Query|].
split;[unfold stored;rewrite(proj1(Copy d ltac:(lia)));exact Query|].
destruct Facts as (Path & Leaf & _);destruct(transport_descendant s s nodes nodes bits live tag O n witness ltac:(unfold link_frame;intros;reflexivity) Path Sub) as (Valid & _).
intros q Q;rewrite(Old witness q Valid Leaf ltac:(lia));unfold stored;rewrite(proj1(Copy q ltac:(lia)));exact(Earlier q Q).
Qed.
End Qz5b8.

Module Qz5b9.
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
Import Qz3 Qz1 Qz5 Qz63 Qzc Qz10 Qz160 Qz17b Qz170 Qz17 Qz7d Qz107 Qz153 Qzdb Qz7f.
Import Qz562 Qz5b8.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz162 Qz15d Qz46 Qz4b Qz4c Qz4d Qz49 Qz8c Qz7f Qz3c Qz5 Qz3 Qz15f Qz15b Qz64 Qz159 Qz1b Qze5 Qz17e Qz93 Qza4.
Import Qz15e Qza5 Qz17b Qz17c Qz17f.
Import Qz180.
Import Qz181 Qz17d.
Import Qz157 Qz15c.
Import Qz183 Qz182.
Import Qz184 Qz185.
Import Qz18.

Import Qz529 Qz51c Qz53f.
Import Qz543 Qz548.
Import Qz53e Qz15a Qz535.
Import Qz563 Qz564 Qz565.
Import Qz566.
Import Qz544 Qz567.
Import Qz576 Qz56b Qz56d Qz577 Qz56f Qz570.
Import alignment.
Import Qz560 Qz5a9 Qz59c Qz598 Qz59f Qz553 Qz54d Qz561 Qz5ad Qz583 Qz599 Qz58e Qz589.
Theorem fresh_internal_routed {F} (s t:state 64 F) tab nodes order keys size stride cap root pos ni nl n p d live tag key witness side ret:
let bits:=(n2w size*n2w 8)%w in let stored:=fun i=>slot_address keys i stride in let count:=(pos+n2w 1)%w in
leaf_array_layout s tab ni size stride keys nodes order count cap ->staged_leaf_index s tab nodes order root(n2w size)pos nl cap live tag ->
(forall i,live i ->i<>n2w 0) ->w2n nl<=cap ->w2n pos<=cap ->ni<>nl ->ni<>n2w 0 ->nl<>n2w 0 ->~live ni ->~live nl ->live n ->
insertion_parent live tag(recorded_edge s nodes)root d p n ->w2n d<w2n(tag n) ->
staged_key_facts s nodes bits live tag stored n witness d nl key side ->w2n keys+(cap+1)*stride<=w2n nodes ->size<=stride ->separated_query tab order cap key size ->w2n key+size<=dimword 64 ->
unused_node_header s tab ni(n2w cap) ->code s=guest_table ->has_word s(strlit "d")d ->
has_word s(strlit "t")tab ->has_word s(strlit "nl")nl ->has_word s(strlit "n")n ->has_word s(strlit "p")p ->has_word s(strlit "key")key ->
evaluate(insertion_internal,s)=(Some(panSem.Return ret),t) ->
routed_index t tab nodes order(splice_root p ni root)size count cap(inserted_live live ni nl)(inserted_tag tag ni nl d bits)stored.
Proof.
intros bits stored count Layout (Root & Tree & TL & Back & Entries) NZ BL Pos Dist IZ LZ Fresh Free Sub Par Strict (Facts & Query & NewBit & Earlier) Room Width Above SR Head Code Bit T L N P K Run.
change insertion_internal with (DecCall(strlit "ni")One(strlit "htab_new_internal")[Var Local(strlit "t");Var Local(strlit "d")]insertion_relink) in Run.
destruct(returned_bind_state _ _ _ _ _ _ _ _ Run) as (vs & pc & ls & sh & id & z & fin & Args & Look & Call & Tail & ->).
cbn [extra.OPT_MMAP eval] in Args;rewrite T,Bit in Args;injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "htab_new_internal")=Some([(strlit "t",One);(strlit "bit",One)],(function_body guestFn_htab_new_internal,One))) by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite Code,Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st) in * end.
pose proof Layout as (Ranges & BI & Count & Low & _ & _ & _ & _ & _ & Ns & _).
assert(Ix:w2n ni<=w2n(n2w cap:word 64)).
{ pose proof Ranges as (Lo & NR & OR);change(w2n heap_limit) with 2952790016 in OR;rewrite w2n_n2w,N.mod_small;[exact BI|change(cap<18446744073709551616);lia]. }
assert(Domain:forall off,off=8 \/off=16 \/off=24 ->memaddrs s(node_field_word nodes ni(n2w off))).
{ intros off Test;apply(unused_internal_domains entry z tab nodes ni (n2w cap) d id Code eq_refl eq_refl Head Ix Ns Call);cbn [List.In];intuition congruence. }
destruct(unused_internal_frame entry z tab nodes order ni cap d id Ranges BI Code eq_refl eq_refl Head Ns Call) as (-> & Internal & Header & Other & Order).
lazymatch type of Tail with evaluate(_,?st)=_=>set(pre:=st) in * end.
assert(Dom:memaddrs pre=memaddrs s) by exact(proj1(evaluate_invariants _ _ _ _ Call)).
assert(Lay:leaf_array_layout pre tab ni size stride keys nodes order count cap) by exact(leaf_layout_transfer s pre _ _ _ _ _ _ _ _ _ Dom Header Layout).
pose proof Tree as (_ & Top & Bounds & _).
assert(BN:w2n n<=cap) by exact(Bounds n Sub).
assert(Field:forall i off,live i ->off<32 ->memory pre(node_field_word nodes i(n2w off))=memory s(node_field_word nodes i(n2w off))).
{ intros i off V Small;apply Other;[apply Bounds;exact V|intro Eq;apply Fresh;rewrite <-Eq;exact V|exact Small]. }
assert(Tr:rollback_tree pre nodes root bits cap live tag).
{ apply(rollback_tree_transfer s pre nodes nodes root bits cap live tag Tree);intros i off V Small;split;[exact(Field i off V Small)|rewrite Dom;auto]. }
assert(Pr:insertion_parent live tag(recorded_edge pre nodes)root d p n).
{ destruct Par as [R|(VP & Cut & Edge)];[left;exact R|right;split;[exact VP|split;[exact Cut|]]].
unfold recorded_edge,node_link in *;rewrite(Field p 8 VP ltac:(reflexivity)),(Field p 16 VP ltac:(reflexivity));exact Edge. }
assert(Ready:initialized_split pre tab keys nodes order root size stride pos ni nl n p d cap live tag).
{ split;[exact Lay|split;[|split;[exact Pr|split;[split;[exact Internal|rewrite Dom;apply Domain;auto]|split;rewrite Dom;apply Domain;auto]]]].
split;[destruct Root as (RD & Cell);split;[rewrite Dom;exact RD|change(gas_cell z tab 56=Word root);rewrite Header by lia;exact Cell]|split;[exact Tr|]].
split;[destruct TL as (Val & DomL);split;[unfold node_link;change(memory pre) with (memory z);rewrite(Other nl 24 BL ltac:(congruence) ltac:(lia));exact Val|rewrite Dom;exact DomL]|].
split;[unfold node_link;change(memory pre) with (memory z);rewrite(Other nl 16 BL ltac:(congruence) ltac:(lia));exact Back|].
intros j J;change(w2n j<w2n count) in J;destruct(Entries j J) as (v & E & Valid);exists v;split;[change(memory pre) with (memory z);rewrite(Order j ltac:(lia));exact E|exact Valid]. }
pose proof(unused_internal_bytes entry z tab nodes order ni cap d _ Ranges BI Code eq_refl eq_refl Head Ns Call) as Bytes.
pose proof Ranges as (_ & NR & OR);change(w2n heap_limit) with 2952790016 in OR.
assert(W:w2n bits=size*8) by(unfold bits;rewrite word_mul_n2w,w2n_n2w,N.mod_small;[reflexivity|change(dimword 64) with 18446744073709551616;nia]).
assert(BoundD:w2n d<w2n bits) by(apply(N.lt_le_trans _ _ _ Strict);exact(proj1(proj2(proj1 Tree n Sub)))).
assert(Stable:forall i q,w2n i<=cap ->w2n q<w2n bits ->key_bit pre(stored i)q=key_bit s(stored i)q).
{ intros i q B Q;change(key_bit pre) with (key_bit z);unfold key_bit;rewrite Bytes;[reflexivity|].
set(j:=w2n q/8);assert(J:j<size) by(unfold j;apply N.Div0.div_lt_upper_bound;lia).
assert(Prod:w2n i*stride<=cap*stride) by(apply N.mul_le_mono_r;exact B).
assert(Slot:w2n(stored i)=w2n keys+w2n i*stride) by(unfold stored,slot_address;apply byte_offset_value;pose proof(w2n_lt nodes);nia).
apply(key_byte_away _ _ _ _ _ Ranges);change(w2n(stored i+n2w j)%w) with (w2n(byte_offset(stored i)j));rewrite byte_offset_value by(pose proof(w2n_lt nodes);nia);lia. }
assert(Links:link_frame s pre nodes nodes bits live tag) by(intros i b V H;unfold node_word;rewrite Field;[reflexivity|exact V|destruct b;reflexivity]).
destruct(move_split_key_facts s pre nodes nodes bits live tag stored stored n witness d side (proj1 Tree)(proj1 Tr) Sub BoundD Links ltac:(intros;apply Stable;auto) Facts) as (Located & Leaf & Part & Prefix & Opp).
assert(Witness:live witness) by(exact(proj1(transport_descendant pre pre nodes nodes bits live tag (proj1 Tr) n witness ltac:(unfold link_frame;intros;reflexivity) Located Sub))).
change(routed_index fin tab nodes order(splice_root p ni root)size count cap(inserted_live live ni nl)(inserted_tag tag ni nl d bits)stored).
apply(publish_separated_split pre fin tab keys nodes order root size stride pos ni nl n p d cap live tag key witness side ret Ready NZ BL Pos Dist IZ LZ Fresh Free Sub Strict Located Leaf Part Prefix).
- change(key_bit z key d=Some side);unfold key_bit;rewrite Bytes;[exact Query|apply(proj1(proj2(separated_byte_addresses tab nodes order cap key size Ranges Above SR (w2n d/8) ltac:(apply N.Div0.div_lt_upper_bound;lia))))].
- exact(eq_trans(Stable nl d BL BoundD)NewBit).
- intros q Q;change(key_bit pre(stored nl)q=key_bit pre(stored witness)q);rewrite(Stable nl q BL ltac:(lia)),(Stable witness q (Bounds witness Witness) ltac:(lia));exact(Earlier q Q).
- exact Opp.
- exact Room.
- exact Width.
- exact Above.
- exact SR.
- apply bind_other;[discriminate|exact T].
- apply bind_same.
- apply bind_other;[discriminate|exact L].
- apply bind_other;[discriminate|exact N].
- apply bind_other;[discriminate|exact P].
- apply bind_other;[discriminate|exact K].
- apply bind_other;[discriminate|exact Bit].
- exact Tail.
Qed.
End Qz5b9.

Module Qz5ba.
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
Import Qz3 Qz1 Qz5 Qz63 Qzc Qz10 Qz160 Qz17b Qz170 Qz17 Qz7d Qz107 Qz153 Qzdb Qz7f.
Import Qz562 Qz5b8.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz162 Qz15d Qz46 Qz4b Qz4c Qz4d Qz49 Qz8c Qz7f Qz3c Qz5 Qz3 Qz15f Qz15b Qz64 Qz159 Qz1b Qze5 Qz17e Qz93 Qza4.
Import Qz15e Qza5 Qz17b Qz17c Qz17f.
Import Qz180.
Import Qz181 Qz17d.
Import Qz157 Qz15c.
Import Qz183 Qz182.
Import Qz184 Qz185.
Import Qz18.

Import Qz529 Qz51c Qz53f.
Import Qz543 Qz548.
Import Qz53e Qz15a Qz535.
Import Qz563 Qz564 Qz565.
Import Qz566.
Import Qz544 Qz567.
Import Qz568 Qz547 Qz52a Qz526 Qz52b Qz186.
Import Qz569 Qz576 Qz56b Qz56d Qz577 Qz56f Qz570.
Import alignment.
Import Parameters.
Import Qz583.
Import Qz5b9 Qz5a9 Qz598 Qz560 Qz561 Qz599.
Theorem fresh_pair_routed {F} (s t:state 64 F) tab keys nodes order pos size stride cap root next n p d live tag key witness side value ret:
let ni:=(next+n2w 1)%w in let count:=(pos+n2w 1)%w in let bits:=(n2w size*n2w 8)%w in let stored:=fun i=>slot_address keys i stride in
insertion_table_layout s tab keys nodes order pos size stride cap ->
indexed_rollback_table s tab nodes order root(n2w size)pos cap live tag ->
node_header s tab(n2w 0)next cap stride ->w2n next+1<=cap ->w2n pos<cap ->next<>n2w 0 ->
(forall i,live i ->i<>n2w 0) ->~live ni ->~live next ->live n ->
insertion_parent live tag(recorded_edge s nodes)root d p n ->w2n d<w2n(tag n) ->
split_key_facts s nodes bits live tag stored n witness d side ->key_bit s key d=Some side ->
(forall q,w2n q<w2n d ->key_bit s key q=key_bit s(stored witness)q) ->
separated_query tab order cap key size ->w2n key+size<=dimword 64 ->has_word s(strlit "key")key ->
mapped s ->has_word s(strlit "t")tab ->has_word s(strlit "d")d ->
FLOOKUP(locals s)(strlit "value")=Some(Val value) ->has_word s(strlit "n")n ->has_word s(strlit "p")p ->
evaluate(insertion_allocations,s)=(Some(panSem.Return ret),t) ->
routed_index t tab nodes order(splice_root p ni root)size count cap(inserted_live live ni next)(inserted_tag tag ni next d bits)stored.
Proof.
intros ni count bits stored Lay (Ranges & _ & _ & _ & _ & _ & Root & Tree & Index) Head Room Pos LZ NZ Fresh Free Sub Par Strict Facts Query Earlier Above SR K M T Bit V N P Run.
change insertion_allocations with (DecCall(strlit "nl")One(strlit "htab_new_leaf")[Var Local(strlit "t");Var Local(strlit "key");Var Local(strlit "value")]insertion_internal) in Run.
destruct(returned_bind_state _ _ _ _ _ _ _ _ Run) as (vs & pc & ls & sh & id & z & fin & Args & Look & Call & Tail & ->).
cbn [extra.OPT_MMAP eval] in Args;rewrite T,K,V in Args;injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "htab_new_leaf")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(function_body guestFn_htab_new_leaf,One))) by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st) in * end.
pose proof Ranges as (_ & _ & OR);change(w2n heap_limit) with 2952790016 in OR.
assert(Small:cap+2<dimword 64) by(change(dimword 64) with 18446744073709551616;lia).
assert(B:w2n next<=cap) by lia.
assert(IS:w2n ni=w2n next+1) by(apply frame_slot_offset;lia).
assert(CS:w2n count=w2n pos+1) by(apply frame_slot_offset;lia).
destruct(in_capacity_leaf_layout entry z tab next size stride keys nodes order pos cap value id M eq_refl eq_refl Head B Pos Lay Call) as (-> & Gl & Next & Layout).
destruct(in_capacity_leaf_fields entry z tab next size stride keys nodes order pos cap value _ M eq_refl eq_refl Head B Pos Lay Call) as (Tag & E1 & Back).
destruct(unused_leaf_old_records entry z tab next size stride keys nodes order pos cap value _ M eq_refl eq_refl Head B Pos Lay Call) as (Old & Entries).
lazymatch type of Tail with evaluate(_,?st)=_=>set(pre:=st) in * end.
assert(Dom:memaddrs pre=memaddrs s) by exact(proj1(evaluate_invariants _ _ _ _ Call)).
assert(Alloc:unused_node_header pre tab ni(n2w cap)) by(intros off w Cases;apply Next;destruct Cases as [Eq|[Eq|Eq]];auto).
pose proof Tree as (_ & _ & Bounds & _).
assert(Field:forall i off,live i ->off<32 ->memory pre(node_field_word nodes i(n2w off))=memory s(node_field_word nodes i(n2w off))).
{ intros i off Valid Low;apply Old;[apply Bounds;exact Valid|intro Eq;apply Free;rewrite <-Eq;exact Valid|exact Low]. }
assert(Tr:rollback_tree pre nodes root bits cap live tag).
{ apply(rollback_tree_transfer s pre nodes nodes root bits cap live tag Tree);intros i off Val Low;split;[exact(Field i off Val Low)|rewrite Dom;auto]. }
assert(Pr:insertion_parent live tag(recorded_edge pre nodes)root d p n).
{ destruct Par as [R|(VP & Cut & Edge)];[left;exact R|right;split;[exact VP|split;[exact Cut|]]].
unfold recorded_edge,node_link in *;rewrite(Field p 8 VP ltac:(reflexivity)),(Field p 16 VP ltac:(reflexivity));exact Edge. }
assert(Stage:staged_leaf_index pre tab nodes order root(n2w size)pos next cap live tag).
{ split;[exact(unused_leaf_header_slot entry z tab next size stride keys nodes order pos cap value _ M eq_refl eq_refl Head B Pos Lay Call 56 root ltac:(lia) ltac:(discriminate) ltac:(discriminate) Root)|split;[exact Tr|]].
split;[rewrite word_mul_n2w;exact Tag|split;[exact Back|]].
intros j J;change(w2n j<w2n count) in J;destruct(N.lt_ge_cases(w2n j)(w2n pos)) as [Prior|Last].
- destruct(Index j Prior) as (oldleaf & E & Valid);exists oldleaf;split;[change(memory pre) with (memory z);rewrite(Entries j Prior);exact E|left;exact Valid].
- assert(Eq:j=pos) by(apply word_eq_w2n;lia);subst j;exists next;split;[exact E1|right;reflexivity]. }
pose proof(separated_leaf_key_facts entry z tab keys nodes order pos size stride cap root next n witness d key side live tag value (ValWord next) Lay Head Tree Sub Free B Pos ltac:(apply(N.lt_le_trans _ _ _ Strict);exact(proj1(proj2(proj1 Tree n Sub))))) as KF.
specialize(KF Facts Query Earlier Above SR M eq_refl eq_refl eq_refl Call).
pose proof Lay as (_ & _ & KeyRoom & _ & Width & _).
change(routed_index fin tab nodes order(splice_root p ni root)size count cap(inserted_live live ni next)(inserted_tag tag ni next d bits)stored).
exact(fresh_internal_routed pre fin tab nodes order keys size stride cap root pos ni next n p d live tag key witness side ret
(next_leaf_layout pre tab keys nodes order count size stride cap ni Layout ltac:(lia)) Stage NZ B ltac:(lia)
ltac:(intro Eq;rewrite Eq in IS;lia) ltac:(intro Eq;rewrite Eq in IS;change(0=w2n next+1) in IS;lia) LZ Fresh Free Sub Pr Strict KF KeyRoom Width Above SR Alloc
(eq_trans(evaluate_code_invariant _ _ _ _ Call)(proj1 M)) ltac:(apply bind_other;[discriminate|exact Bit]) ltac:(apply bind_other;[discriminate|exact T])
(bind_same _ _ _) ltac:(apply bind_other;[discriminate|exact N]) ltac:(apply bind_other;[discriminate|exact P]) ltac:(apply bind_other;[discriminate|exact K]) Tail).
Qed.
End Qz5ba.

Module Qz5bb.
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
Import Qz3 Qz1 Qz5 Qz63 Qzc Qz10 Qz160 Qz17b Qz170 Qz17 Qz7d Qz107 Qz153 Qzdb Qz7f.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz162 Qz15d Qz46 Qz4b Qz4c Qz4d Qz49 Qz8c Qz7f Qz3c Qz5 Qz3 Qz15f Qz15b Qz64 Qz159 Qz1b Qze5 Qz17e Qz93 Qza4.
Import Qz15e Qza5 Qz17b Qz17c Qz17f.
Import Qz180.
Import Qz181 Qz17d.
Import Qz157 Qz15c.
Import Qz183 Qz182.
Import Qz184 Qz185.
Import Qz18.

Import Qz529 Qz51c Qz53f.
Import Qz543 Qz548.
Import Qz53e Qz15a Qz535.
Import Qz563 Qz564 Qz565.
Import Qz566.
Import Qz544 Qz567.
Import Qz576 Qz56b Qz56d Qz577 Qz56f Qz570.
Import Qz186 Qz527 Qz51b Qz538 Qz59a.
Definition fresh_layout {F} (s:state 64 F) tab keys nodes order pos size stride cap next:=
insertion_table_layout s tab keys nodes order pos size stride cap /\node_header s tab(n2w 0) next cap stride.
Lemma transport_fresh_layout {F} (s t:state 64 F) tab keys nodes order pos size stride cap next:
(forall off w,off<88 ->off<>56 ->leaf_table_slot s tab off w ->leaf_table_slot t tab off w) ->
fresh_layout s tab keys nodes order pos size stride cap next ->fresh_layout t tab keys nodes order pos size stride cap next.
Proof.
intros Keep ((R & Low & Hi & P & W & Len & Str & K & Ns & Count & Ord) & Head).
split;[unfold insertion_table_layout;repeat first[assumption|solve[apply Keep;[lia|discriminate|assumption]]|split]|].
intros off w Cases;change(leaf_table_slot t tab off w);apply Keep;[| |apply Head;exact Cases];destruct Cases as [[= -> ->]|[[= -> ->]|[[= -> ->]|[= -> ->]]]];lia.
Qed.
Lemma allocated_internal_layout {F} (s t:state 64 F) tab keys nodes order pos size stride cap ni d ret:
fresh_layout s tab keys nodes order pos size stride cap ni ->w2n ni<=cap ->
code s=guest_table ->has_word s(strlit "t")tab ->has_word s(strlit "bit")d ->
evaluate(function_body guestFn_htab_new_internal,s)=(Some(panSem.Return ret),t) ->
ret=ValWord ni /\fresh_layout t tab keys nodes order pos size stride cap(ni+n2w 1)%w.
Proof.
intros (Layout & Head) BI Code T Bit Run;pose proof Layout as (R & Low & Hi & Pos & W & Len & Str & K & Ns & Count & Ord).
pose proof R as (Lo & NR & OR);change(w2n heap_limit) with 2952790016 in OR.
assert(Ix:w2n ni<=w2n(n2w cap:word 64)) by(rewrite w2n_n2w,N.mod_small;[exact BI|change(cap<18446744073709551616);lia]).
assert(H:unused_node_header s tab ni(n2w cap)) by(intros off w Cases;apply Head;destruct Cases as [Eq|[Eq|Eq]];auto).
destruct(unused_internal_words s t tab nodes ni(n2w cap)d ret Code T Bit H Ix Ns Run) as (-> & Cells).
assert(Sep:nodes_separate tab nodes cap) by(unfold nodes_separate;pose proof(w2n_lt order);split;[lia|split;[lia|auto]]).
assert(Raw:forall off,off<88 ->gas_cell t tab off=if decide(off=64) then Word(ni+n2w 1)%w else gas_cell s tab off).
{ intros off Small;unfold gas_cell;rewrite Cells,initialized_word_elsewhere.
- destruct(decide(off=64)) as [->|Ne];destruct(decide _);try congruence;exfalso;apply Ne;apply offset_equal in e;[exact e|change(off<18446744073709551616);lia|reflexivity].
- intros (k & In & Eq);apply(header_outside_nodes tab nodes cap ni(n2w k)off Sep BI ltac:(cbn [List.In] in In;rewrite w2n_n2w,N.mod_small;[lia|change(k<18446744073709551616);lia]) ltac:(lia));exact Eq. }
pose proof(proj1(evaluate_invariants _ _ _ _ Run)) as Dom.
assert(Keep:forall off w,off<88 ->off<>64 ->leaf_table_slot s tab off w ->leaf_table_slot t tab off w).
{ intros off w Small Diff (D & Old);split;[rewrite Dom;exact D|rewrite Raw by lia;destruct(decide _);congruence]. }
split;[reflexivity|split;[unfold insertion_table_layout;repeat first[assumption|solve[apply Keep;[lia|discriminate|assumption]]|split]|]].
intros off w Cases;change(leaf_table_slot t tab off w);destruct Cases as [[= -> ->]|[[= -> ->]|[[= -> ->]|[= -> ->]]]].
1,3,4:apply Keep;[lia|discriminate|apply Head;auto 8].
split;[rewrite Dom;exact(proj1(Head 64 ni (or_intror(or_introl eq_refl))))|rewrite Raw by lia;reflexivity].
Qed.
End Qz5bb.

Module Qz5bc.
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
Import Qz3 Qz1 Qz5 Qz63 Qzc Qz10 Qz160 Qz17b Qz170 Qz17 Qz7d Qz107 Qz153 Qzdb Qz7f.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz162 Qz15d Qz46 Qz4b Qz4c Qz4d Qz49 Qz8c Qz7f Qz3c Qz5 Qz3 Qz15f Qz15b Qz64 Qz159 Qz1b Qze5 Qz17e Qz93 Qza4.
Import Qz15e Qza5 Qz17b Qz17c Qz17f.
Import Qz180.
Import Qz181 Qz17d.
Import Qz157 Qz15c.
Import Qz183 Qz182.
Import Qz184 Qz185.
Import Qz18.

Import Qz529 Qz51c Qz53f.
Import Qz543 Qz548.
Import Qz53e Qz15a Qz535.
Import Qz563 Qz564 Qz565.
Import Qz566.
Import Qz544 Qz567.
Import Qz576 Qz56b Qz56d Qz577 Qz56f Qz570.
Import Qz5bb Qz186.
Theorem internal_relink_layout {F} (s t:state 64 F) tab keys nodes order pos size stride cap ni nl n p d ret:
fresh_layout s tab keys nodes order pos size stride cap ni ->w2n ni<=cap ->w2n nl<=cap ->w2n n<=cap ->w2n p<=cap ->
code s=guest_table ->has_word s(strlit "t")tab ->has_word s(strlit "d")d ->has_word s(strlit "nl")nl ->has_word s(strlit "n")n ->has_word s(strlit "p")p ->
evaluate(insertion_internal,s)=(Some(panSem.Return ret),t) ->fresh_layout t tab keys nodes order pos size stride cap(ni+n2w 1)%w.
Proof.
intros Layout BI BL BN BP Code T Bit L N P Run.
change insertion_internal with (DecCall(strlit "ni")One(strlit "htab_new_internal")[Var Local(strlit "t");Var Local(strlit "d")]insertion_relink) in Run.
destruct(returned_bind_state _ _ _ _ _ _ _ _ Run) as (vs & pc & ls & sh & id & z & fin & Args & Look & Call & Tail & ->).
cbn [extra.OPT_MMAP eval] in Args;rewrite T,Bit in Args;injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "htab_new_internal")=Some([(strlit "t",One);(strlit "bit",One)],(function_body guestFn_htab_new_internal,One))) by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite Code,Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st) in * end.
destruct(allocated_internal_layout entry z tab keys nodes order pos size stride cap ni d id Layout BI Code eq_refl eq_refl Call) as (-> & New).
lazymatch type of Tail with evaluate(_,?st)=_=>set(pre:=st) in * end.
pose proof New as ((Range & _ & _ & _ & _ & _ & _ & _ & Ns & _) & _).
assert(Tp:has_word pre(strlit "t")tab) by(apply bind_other;[discriminate|exact T]).
assert(Read:eval pre(table_arg 40)=Some(ValWord nodes)) by(exact(header_read_at pre tab 40 nodes Tp (proj1 Ns)(proj2 Ns))).
assert(Binds:forall k,List.In k link_indices ->exists i,has_word pre k i /\w2n i<=cap).
{ intros k [<-|[<-|[<-|[<-|Bad]]]];try contradiction.
- exists ni;split;[apply bind_same|exact BI].
- exists nl;split;[apply bind_other;[discriminate|exact L]|exact BL].
- exists n;split;[apply bind_other;[discriminate|exact N]|exact BN].
- exists p;split;[apply bind_other;[discriminate|exact P]|exact BP]. }
change(fresh_layout fin tab keys nodes order pos size stride cap(ni+n2w 1)%w).
apply(transport_fresh_layout pre fin);[|exact New].
intros off w Small Keep Slot;exact(relink_table_field pre fin tab nodes order cap w off ret Small Keep Range Tp Read Slot Binds Tail).
Qed.
End Qz5bc.

Module Qz5bd.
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
Import Qz3 Qz1 Qz5 Qz63 Qzc Qz10 Qz160 Qz17b Qz170 Qz17 Qz7d Qz107 Qz153 Qzdb Qz7f.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz162 Qz15d Qz46 Qz4b Qz4c Qz4d Qz49 Qz8c Qz7f Qz3c Qz5 Qz3 Qz15f Qz15b Qz64 Qz159 Qz1b Qze5 Qz17e Qz93 Qza4.
Import Qz15e Qza5 Qz17b Qz17c Qz17f.
Import Qz180.
Import Qz181 Qz17d.
Import Qz157 Qz15c.
Import Qz183 Qz182.
Import Qz184 Qz185.
Import Qz18.

Import Qz529 Qz51c Qz53f.
Import Qz543 Qz548.
Import Qz53e Qz15a Qz535.
Import Qz563 Qz564 Qz565.
Import Qz566.
Import Qz544 Qz567.
Import Qz568 Qz547 Qz52a Qz526 Qz52b Qz186.
Import Qz569 Qz576 Qz56b Qz56d Qz577 Qz56f Qz570.
Import alignment.
Import Parameters.
Import Qz583.
Import Qz5b9 Qz5a9 Qz598 Qz560 Qz561 Qz599.
Import Qz59a Qz189 Qz5bb Qz5bc.
Theorem fresh_pair_layout {F} (s t:state 64 F) tab keys nodes order pos size stride cap next n p d value ret:
fresh_layout s tab keys nodes order pos size stride cap next ->w2n next+1<=cap ->w2n pos<cap ->w2n n<=cap ->w2n p<=cap ->
mapped s ->has_word s(strlit "t")tab ->has_word s(strlit "d")d ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->has_word s(strlit "n")n ->has_word s(strlit "p")p ->
evaluate(insertion_allocations,s)=(Some(panSem.Return ret),t) ->
fresh_layout t tab keys nodes order(pos+n2w 1)%w size stride cap((next+n2w 1)+n2w 1)%w.
Proof.
intros (Lay & Head) Room Pos BN BP M T Bit V N P Run.
change insertion_allocations with (DecCall(strlit "nl")One(strlit "htab_new_leaf")[Var Local(strlit "t");Var Local(strlit "key");Var Local(strlit "value")]insertion_internal) in Run.
destruct(returned_bind_state _ _ _ _ _ _ _ _ Run) as (vs & pc & ls & sh & id & z & fin & Args & Look & Call & Tail & ->).
cbn [extra.OPT_MMAP eval] in Args;rewrite T,V in Args;destruct(FLOOKUP(locals s)(strlit "key"));[injection Args as <-|discriminate Args].
assert(Fn:FLOOKUP guest_table(strlit "htab_new_leaf")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(function_body guestFn_htab_new_leaf,One))) by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st) in * end.
destruct(in_capacity_leaf_layout entry z tab next size stride keys nodes order pos cap value id M eq_refl eq_refl Head ltac:(lia) Pos Lay Call) as (-> & _ & Next & Layout).
lazymatch type of Tail with evaluate(_,?st)=_=>set(pre:=st) in * end.
pose proof Lay as ((_ & _ & OR) & _);change(w2n heap_limit) with 2952790016 in OR.
assert(BI:w2n(next+n2w 1)%w<=cap) by(rewrite frame_slot_offset by(change(dimword 64) with 18446744073709551616;lia);lia).
exact(internal_relink_layout pre fin tab keys nodes order(pos+n2w 1)%w size stride cap(next+n2w 1)%w next n p d ret
(conj Layout Next) BI ltac:(lia) BN BP (eq_trans(evaluate_code_invariant _ _ _ _ Call)(proj1 M))
ltac:(apply bind_other;[discriminate|exact T]) ltac:(apply bind_other;[discriminate|exact Bit]) (bind_same _ _ _)
ltac:(apply bind_other;[discriminate|exact N]) ltac:(apply bind_other;[discriminate|exact P]) Tail).
Qed.
Lemma existing_fresh_layout {F} (s t:state 64 F) tab keys nodes order pos size stride cap next leaf value ret:
fresh_layout s tab keys nodes order pos size stride cap next ->w2n leaf<=cap ->has_word s(strlit "t")tab ->has_word s(strlit "leaf")leaf ->
eval s(Var Local(strlit "value"))=Some(Val value) ->evaluate(update_existing,s)=(Some(panSem.Return ret),t) ->
fresh_layout t tab keys nodes order pos size stride cap next.
Proof.
intros Layout B T L V Run;pose proof Layout as ((R & _ & _ & _ & _ & _ & _ & _ & Ns & _) & _).
destruct(update_existing_header s t tab nodes order cap leaf value ret R B (header_read_at s tab 40 nodes T(proj1 Ns)(proj2 Ns)) L V Run) as (Dom & H).
apply(transport_fresh_layout s t);[|exact Layout];intros off w Small _ (D & Slot);split;[rewrite Dom;exact D|rewrite H by lia;exact Slot].
Qed.
End Qz5bd.

Module Qz5be.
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
Import Qz3 Qz1 Qz5 Qz63 Qzc Qz10 Qz160 Qz17b Qz170 Qz17 Qz7d Qz107 Qz153 Qzdb Qz7f.
Import Qz562.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz162 Qz15d Qz46 Qz4b Qz4c Qz4d Qz49 Qz8c Qz7f Qz3c Qz5 Qz3 Qz15f Qz15b Qz64 Qz159 Qz1b Qze5 Qz17e Qz93 Qza4.
Import Qz15e Qza5 Qz17b Qz17c Qz17f.
Import Qz180.
Import Qz181 Qz17d.
Import Qz157 Qz15c.
Import Qz183 Qz182.
Import Qz184 Qz185.
Import Qz18.

Import Qz529 Qz51c Qz53f.
Import Qz543 Qz548.
Import Qz53e Qz15a Qz535.
Import Qz563 Qz564 Qz565.
Import Qz566.
Import Qz544 Qz567.
Import Qz568 Qz547 Qz52a Qz526 Qz52b Qz186.
Import Qz569 Qz576 Qz56b Qz56d Qz577 Qz56f Qz570.
Import alignment.
Import Parameters.
Import Qz583.

Import Qz58a Qz589 Qz560 Qz586 Qz179 Qz50 Qz2b Qz554 Qz187 Qz24.
Import Qz5ba Qz5a9 Qz599 Qz58e Qz598 Qz561.
Import Qz5bb Qz5bd.
Theorem searched_pair_state {F} (s t:state 64 F) tab keys nodes order pos size stride cap root next d live tag value key side leaf ret:
let ni:=(next+n2w 1)%w in let count:=(pos+n2w 1)%w in let bits:=(n2w size*n2w 8)%w in let stored:=fun i=>slot_address keys i stride in
insertion_table_layout s tab keys nodes order pos size stride cap ->
indexed_rollback_table s tab nodes order root(n2w size)pos cap live tag ->
node_header s tab(n2w 0)next cap stride ->0<w2n next ->w2n next+1<=cap ->w2n pos<cap ->
separated_query tab order cap key size ->w2n key+size<=dimword 64 ->
(forall i,live i ->0<w2n i<w2n next) ->mapped s ->has_word s(strlit "t")tab ->has_word s(strlit "d")d ->
FLOOKUP(locals s)(strlit "value")=Some(Val value) ->has_word s(strlit "key")key ->
w2n d<w2n bits ->tag leaf=bits ->partitioned_keys s nodes live tag stored bits ->shared_key_prefix s nodes live tag stored bits ->key_bit s key d=Some side ->key_bit s(stored leaf)d=Some(negb side) ->
(forall q,w2n q<w2n d ->key_bit s key q=key_bit s(stored leaf)q) ->
lookup_path(lookup_next s nodes key tag)(fun j=>j=n2w 0 \/tag j=bits)root leaf ->
evaluate(insertion_setup insertion_allocations,s)=(Some(panSem.Return ret),t) ->
exists p,fresh_layout t tab keys nodes order count size stride cap(ni+n2w 1)%w /\ routed_index t tab nodes order(splice_root p ni root)size count cap(inserted_live live ni next)(inserted_tag tag ni next d bits)stored.
Proof.
intros ni count bits stored Lay Index Head Nonzero Room Pos Above SR Before M T D V Key Cut Leaf Parts Prefix Query Opp Earlier Path Run.
pose proof Index as ((Lo & NR & OR) & _ & _ & _ & [ND NV] & _ & [RD RV] & (Tree & Top & _) & _).
pose proof Lay as (_ & KL & KR & _ & W & _);change(w2n heap_limit) with 2952790016 in OR.
assert(NZ:forall i,live i ->i<>n2w 0) by(intros i L Eq;specialize(Before i L);rewrite Eq in Before;change(0<0<w2n next) in Before;lia).
destruct(insertion_setup_strict s t insertion_allocations nodes root bits live tag d key stored leaf ret NZ Tree Top D Cut Key Leaf Parts ltac:(rewrite Query,Opp;destruct side;discriminate) Path
(header_read_at s tab 40 nodes T ND NV)(header_read_at s tab 56 root T RD RV) Run) as (u & fin & (i & p & I & L & P & Par & Strict & Located) & Fr & Loc & Tail & Final).
assert(Tu:has_word u(strlit "t")tab) by(unfold has_word;rewrite(Loc(strlit "t")eq_refl ltac:(discriminate) ltac:(discriminate) ltac:(discriminate));exact T).
assert(Du:has_word u(strlit "d")d) by(unfold has_word;rewrite(Loc(strlit "d")eq_refl ltac:(discriminate) ltac:(discriminate) ltac:(discriminate));exact D).
assert(Vu:FLOOKUP(locals u)(strlit "value")=Some(Val value)) by(rewrite(Loc(strlit "value")eq_refl ltac:(discriminate) ltac:(discriminate) ltac:(discriminate));exact V).
assert(Ku:has_word u(strlit "key")key) by(unfold has_word;rewrite(Loc(strlit "key")eq_refl ltac:(discriminate) ltac:(discriminate) ltac:(discriminate));exact Key).
assert(Facts:split_key_facts s nodes bits live tag stored i leaf d side).
{ split;[exact Located|split;[exact Leaf|split;[exact Parts|split;[exact Prefix|]]]].
intros x X Desc;rewrite(Prefix i x leaf L X Leaf Desc Located d Strict);exact Opp. }
assert(IS:w2n ni=w2n next+1) by(apply frame_slot_offset;change(dimword 64) with 18446744073709551616;lia).
assert(LZ:next<>n2w 0) by(intros E;rewrite E in Nonzero;change(0<0) in Nonzero;lia).
assert(Fresh:~live ni) by(intro Valid;specialize(Before ni Valid);lia).
assert(Free:~live next) by(intro Valid;specialize(Before next Valid);lia).
assert(Post:routed_index fin tab nodes order(splice_root p ni root)size count cap(inserted_live live ni next)(inserted_tag tag ni next d bits)stored).
{ apply(fresh_pair_routed u fin tab keys nodes order pos size stride cap root next i p d live tag key leaf side value ret);try assumption.
all:first [change(insertion_table_layout(state_frame u)tab keys nodes order pos size stride cap)|change(indexed_rollback_table(state_frame u)tab nodes order root(n2w size)pos cap live tag)|change(node_header(state_frame u)tab(n2w 0)next cap stride)|change(insertion_parent live tag(recorded_edge(state_frame u)nodes)root d p i)|change(mapped(state_frame u))|change(split_key_facts(state_frame u)nodes bits live tag stored i leaf d side)|change(key_bit(state_frame u)key d=Some side)|change(forall q,w2n q<w2n d ->key_bit(state_frame u)key q=key_bit(state_frame u)(stored leaf)q)];rewrite Fr;assumption. }
assert(LayU:fresh_layout u tab keys nodes order pos size stride cap next).
{ change(fresh_layout(state_frame u)tab keys nodes order pos size stride cap next);rewrite Fr;exact(conj Lay Head). }
assert(BN:w2n i<=cap) by(pose proof(Before i L);lia).
assert(BP:w2n p<=cap) by(destruct Par as [(-> & _)|(VP & _)];[apply N.le_0_l|pose proof(Before p VP);lia]).
pose proof(fresh_pair_layout u fin tab keys nodes order pos size stride cap next i p d value ret LayU Room Pos BN BP ltac:(change(mapped(state_frame u));rewrite Fr;exact M) Tu Du Vu I P Tail) as Allocator.
exists p;split.
- change(fresh_layout(state_frame t)tab keys nodes order count size stride cap(ni+n2w 1)%w);rewrite <-Final;exact Allocator.
- change(routed_index(state_frame t)tab nodes order(splice_root p ni root)size count cap(inserted_live live ni next)(inserted_tag tag ni next d bits)stored);rewrite <-Final;exact Post.
Qed.
End Qz5be.

Module Qz5bf.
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
Import Qz7 Qz2a Qz7b Qzce Qz17 Qz1f Qzc Qz10 Qz3 Qz1 Qzbc Qzfe Qz3c Qz5 Qz27 Qz4d Qzd2.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz18 Qz176 Qz6 Qzf Qz49 Qz2.
Import Qz549 Qz178.
Import Qz54a Qz50 Qz159 Qz3e.
Import Qz54b.
Import Qz54c.
Import alignment byte.
Import Qz558.

Import SourceSemantics Parameters.
Import Qz559.
Import Qz55a Qz164.
Import Qz55b.
Import Qz55c Qz50 Qz3e.
Import Qz55d.
Import Qz55e Qz551.
Definition hash_checks:list(bool*N):=[(false,0);(false,8);(false,16);(false,24)].
Lemma aligned_hash_arm {F} (s:state 64 F):has_word s(strlit "n")(n2w 32) ->
evaluate(aligned_comparisons,s)=evaluate(fixed_comparisons hash_checks,s).
Proof.
intro N;unfold aligned_comparisons;rewrite account_comparison_shape;rewrite seq_from_skip by(rewrite if_zero;[rewrite(evaluate_eqn panLang.Skip);reflexivity|rewrite(size_check _ _ _ N);reflexivity]).
change cmp32 with (If(size_guard 32)(fixed_comparisons hash_checks)panLang.Skip).
apply seq_from_left;[apply if_one;rewrite(size_check _ _ _ N);reflexivity|apply fixed_comparisons_exit].
Qed.
Theorem rejected_hash_key {F} (s t:state 64 F) a b:
mapped s ->has_word s(strlit "a")a ->has_word s(strlit "b")b ->has_word s cn(n2w 32) ->
evaluate(function_body guestFn_memeq,s)=(Some(panSem.Return(ValWord(n2w 0))),t) ->
different_keys s a b 32.
Proof.
intros M A B Len Run;rewrite <-cmp_program_shape in Run.
destruct(returned_decl _ _ _ _ _ _ _ Run) as (zero & fin & [= <-] & Body & _).
set(st:=set_var ci(ValWord(n2w 0))s) in *.
assert(AS:has_word st(strlit "a")a) by(apply bind_other;[discriminate|exact A]).
assert(BS:has_word st(strlit "b")b) by(apply bind_other;[discriminate|exact B]).
assert(LS:has_word st cn(n2w 32)) by(apply bind_other;[discriminate|exact Len]).
change(evaluate(Seq(If(alignment_test cmp_parts)aligned_comparisons panLang.Skip)(scan_suffix ci cn cmp_parts),st)=(Some(panSem.Return(ValWord(n2w 0))),fin)) in Body.
apply(different_keys_frame s st _ _ _ eq_refl).
rewrite evaluate_eqn in Body;cbn [evaluate_body] in Body;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _)) in Body;cbn [evaluate_body] in Body.
destruct(eval st(alignment_test cmp_parts)) as [[[flag]| | ]|];try discriminate Body;destruct(negb _).
- rewrite(aligned_hash_arm st LS) in Body;destruct(evaluate(fixed_comparisons hash_checks,st)) as [[rr|] u] eqn:E;
[injection Body as -> _|contradiction(fixed_comparisons_exit _ _ _ E)].
apply(fixed_comparisons_reject hash_checks st u a b 32);[intros single off In;cbn [hash_checks List.In] in In;repeat destruct In as [Eq|In];try contradiction;injection Eq as <- <-;vm_compute;discriminate || reflexivity|exact(proj2 M)|exact AS|exact BS|exact E].
- rewrite(evaluate_eqn panLang.Skip) in Body;cbn [evaluate_body] in Body;
apply(memeq_suffix_reject st fin a b 0 32 M AS BS (N.le_0_l _) eq_refl (conj(bind_same _ _ _) LS) Body).
Qed.
End Qz5bf.

Module Qz5c0.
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
Import Qz7 Qz2a Qz7b Qzce Qz17 Qz1f Qzc Qz10 Qz3 Qz1 Qzbc Qzfe Qz3c Qz5 Qz27 Qz4d Qzd2.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz18 Qz176 Qz6 Qzf Qz49 Qz2.
Import Qz549 Qz178.
Import Qz54a Qz50 Qz159 Qz3e.
Import Qz54b.
Import Qz54c.
Import alignment byte.
Import Qz558.

Import SourceSemantics Parameters.
Import Qz559.
Import Qz55a Qz164.
Import Qz55b.
Import Qz55c Qz50 Qz3e.
Import Qz55d.
Import Qz55e Qz551.
Fixpoint streaming_word_checks (offs:list N) (d:N):prog 64:=
match offs with []=>Assign Local ci (Qz1.increment ci(n2w d))
|off::tl=>Seq(reject_if_unequal(panLang.Load One(indexed_key_address(strlit "a")off))
(panLang.Load One(indexed_key_address(strlit "b")off)))(streaming_word_checks tl d) end.
Example word_loop_shape:word_block cmp_parts=streaming_word_checks [0] 8.
Proof. reflexivity. Qed.
Example wide_loop_shape:wide_block cmp_parts=streaming_word_checks [0;8;16;24] 32.
Proof. reflexivity. Qed.
Lemma streaming_word_rejection {F} offs (s t:state 64 F) a b d i size:
(forall off,List.In off offs ->off+8<=d) ->i+d<=size ->memaddrs s=ordinaryDomain ->
has_word s(strlit "a")a ->has_word s(strlit "b")b ->has_word s ci(n2w i) ->
evaluate(streaming_word_checks offs d,s)=(Some(panSem.Return(ValWord(n2w 0))),t) ->different_keys s a b size.
Proof.
induction offs as [|off tl IH];intros Fit Room Dom A B I Run.
- cbn [streaming_word_checks] in Run;rewrite evaluate_eqn in Run;cbn [evaluate_body] in Run;destruct(eval _ _) in Run;[destruct(is_valid_value _ _ _ _) in Run|];discriminate Run.
- destruct(mismatch_or_tail _ _ _ _ _ Run) as [(x & y & X & Y & Ne)|Next].
+ assert(O:off+8<=d) by(apply Fit;left;reflexivity).
exact(compared_load_mismatch s a b size (i+off) false _ _ x y Dom ltac:(change(i+off+8<=size);lia)
(indexed_key_eval _ _ _ _ _ A I)(indexed_key_eval _ _ _ _ _ B I) X Y Ne).
+ apply IH;try assumption;intros j V;apply Fit;right;exact V.
Qed.
Lemma word_comparison_loop_rejection {F} (body:prog 64) offs d full(s t:state 64 F) a b i size:
body=streaming_word_checks offs d ->(forall off,List.In off offs ->off+8<=d) ->
counter_effect ci body=Some d ->counter_effect cn body=Some 0 ->
framed(strlit "a")body=true ->framed(strlit "b")body=true ->read_only(fun _=>false)body=true ->
(full=false ->d=1) ->size+d<dimword 64 ->mapped s ->has_word s(strlit "a")a ->has_word s(strlit "b")b ->
i<=size ->cursor s ci cn i size ->
evaluate(While(chunk_guard ci cn d full)body,s)=(Some(panSem.Return(ValWord(n2w 0))),t) ->different_keys s a b size.
Proof.
intros Shape Fits Inc Keep FA FB RO Unit Fit;remember(clock s) as fuel;revert s Heqfuel i.
induction fuel as [fuel IH] using(well_founded_induction N.lt_wf_0).
intros s -> i Map A B Le Cur Run;rewrite evaluate_eqn in Run;cbn [evaluate_body] in Run;
rewrite(chunk_guard_eval _ _ _ _ _ _ _ Cur Le Fit Unit) in Run.
destruct(N.leb_spec (i+d) size) as [Room|];[|discriminate Run].
cbn [ValWord] in Run;change(negb(bool_decide((n2w 1:word 64)=n2w 0))) with true in Run;
destruct(clock s=?0) eqn:Zero;[discriminate Run|apply N.eqb_neq in Zero];rewrite fix_clock_evaluate in Run.
destruct Cur as (I & Len);pose proof(counter_effect_sound _ _ _ Inc (dec_clock s) _ I) as Next.
pose proof(counter_effect_sound _ _ _ Keep (dec_clock s) _ Len) as Same.
destruct(evaluate(body,dec_clock s)) as [[rr|] u] eqn:Step;[destruct rr|];try discriminate Run;try contradiction.
- injection Run as Rv End;subst;exact(streaming_word_rejection _ (dec_clock s) _ _ _ _ _ _ Fits Room (proj2 Map) A B I Step).
- pose proof(@read_only_observation F _ (fun y=>y) (fun _=>false) ltac:(intros f Bad;discriminate Bad) body RO (dec_clock s) u _ (proj1 Map) Step) as Frame.
apply(different_keys_frame s u _ _ _ Frame).
pose proof(evaluate_clock _ _ _ _ Step) as Cl;cbn [clock dec_clock set_clock] in Cl;rewrite word_add_n2w in Next;rewrite(proj1 WORD_ADD_0) in Same.
eapply(IH (clock u) ltac:(lia) u eq_refl (i+d) (mapped_preserved _ _ _ _ Step Map));try exact Room;try exact Run;try exact(conj Next Same).
+ unfold has_word;rewrite(framed_sound _ _ FA _ _ _ Step Logic.I);exact A.
+ unfold has_word;rewrite(framed_sound _ _ FB _ _ _ Step Logic.I);exact B.
Qed.
End Qz5c0.

Module Qz5c1.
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
Import Qz7 Qz2a Qz7b Qzce Qz17 Qz1f Qzc Qz10 Qz3 Qz1 Qzbc Qzfe Qz3c Qz5 Qz27 Qz4d Qzd2.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz18 Qz176 Qz6 Qzf Qz49 Qz2.
Import Qz549 Qz178.
Import Qz54a Qz50 Qz159 Qz3e.
Import Qz54b.
Import Qz54c.
Import alignment byte.
Import Qz558.

Import SourceSemantics Parameters.
Import Qz559.
Import Qz55a Qz164.
Import Qz55b.
Import Qz55c Qz50 Qz3e.
Import Qz55d.
Import Qz55e Qz551.
Import Qz5c0.
Definition fallback_compare:=Seq(chunk ci cn 32(wide_block cmp_parts))(chunk ci cn 8(word_block cmp_parts)).
Lemma aligned_fallback_arm {F}(s:state 64 F) size:
has_word s cn(n2w size) ->n2w size<>(n2w 20:word 64) ->n2w size<>(n2w 32:word 64) ->n2w size<>(n2w 52:word 64) ->
evaluate(aligned_comparisons,s)=evaluate(fallback_compare,s).
Proof.
intros N A B C;unfold aligned_comparisons;rewrite account_comparison_shape,storage_comparison_shape.
change cmp32 with (If(size_guard 32)(match cmp32 with If _ p _=>p|_=>panLang.Skip end)panLang.Skip).
repeat(rewrite seq_from_skip by(rewrite if_zero;[rewrite (evaluate_eqn panLang.Skip);reflexivity|
rewrite(size_check _ _ _ N);destruct(bool_decide _) eqn:Q;[apply bool_decide_spec in Q;contradiction|reflexivity]])).
reflexivity.
Qed.
Lemma word_stage {F}(s u:state 64 F) block offs d i size a b r:
block=streaming_word_checks offs d ->(forall off,List.In off offs ->off+8<=d) ->
comparison_chunk d block ->framed(strlit "a")block=true ->framed(strlit "b")block=true ->read_only(fun _=>false)block=true ->
0<d ->size+d<dimword 64 ->mapped s ->has_word s(strlit "a")a ->has_word s(strlit "b")b ->i<=size ->cursor s ci cn i size ->
evaluate(chunk ci cn d block,s)=(r,u) ->
(r=Some(panSem.Return(ValWord(n2w 0))) ->different_keys s a b size) /\
(r=None ->mapped u /\state_frame u=state_frame s /\has_word u(strlit "a")a /\has_word u(strlit "b")b /\cursor u ci cn (chunk_end i size d)size).
Proof.
intros Shape Off Chunk Fa Fb Ro D Fit M A B Le Cur Run;split.
- intros ->;exact(word_comparison_loop_rejection block offs d true s u a b i size Shape Off (proj1 Chunk)(proj1(proj2 Chunk))
Fa Fb Ro ltac:(discriminate) Fit M A B Le Cur Run).
- intros ->;pose proof(comparison_segment i size d true block Le D Fit ltac:(discriminate) Chunk s Cur) as Post.
unfold chunk in Run;rewrite Run in Post. split;[exact(mapped_preserved _ _ _ _ Run M)|split].
+ exact(@read_only_observation F _ (fun y=>y)(fun _=>false)ltac:(intros f Bad;discriminate Bad) (While(chunk_guard ci cn d true)block) Ro s u _ (proj1 M) Run).
+ split;[unfold has_word;rewrite(framed_sound(strlit "a")(While(chunk_guard ci cn d true)block) Fa _ _ _ Run Logic.I);exact A|].
split;[unfold has_word;rewrite(framed_sound(strlit "b")(While(chunk_guard ci cn d true)block) Fb _ _ _ Run Logic.I);exact B|exact(proj2 Post eq_refl)].
Qed.
End Qz5c1.

Module Qz5c2.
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
Import Qz7 Qz2a Qz7b Qzce Qz17 Qz1f Qzc Qz10 Qz3 Qz1 Qzbc Qzfe Qz3c Qz5 Qz27 Qz4d Qzd2.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz18 Qz176 Qz6 Qzf Qz49 Qz2.
Import Qz549 Qz178.
Import Qz54a Qz50 Qz159 Qz3e.
Import Qz54b.
Import Qz54c.
Import alignment byte.
Import Qz558.

Import SourceSemantics Parameters.
Import Qz559.
Import Qz55a Qz164.
Import Qz55b.
Import Qz55c Qz50 Qz3e.
Import Qz55d.
Import Qz55e Qz551.
Import Qz5c0 Qz5c1 Qz55f Qz5bf.
Theorem fallback_word_reject {F}(s t:state 64 F)a b size:
mapped s ->has_word s(strlit "a")a ->has_word s(strlit "b")b ->cursor s ci cn 0 size ->size+32<dimword 64 ->
evaluate(Seq fallback_compare(scan_suffix ci cn cmp_parts),s)=(Some(panSem.Return(ValWord(n2w 0))),t) ->different_keys s a b size.
Proof.
intros M A B Cur Fit Run;destruct comparison_checks as(Wide & Word & _).
set(wide:=chunk ci cn 32(wide_block cmp_parts));set(wordloop:=chunk ci cn 8(word_block cmp_parts)).
change(evaluate(Seq (Seq wide wordloop)(scan_suffix ci cn cmp_parts),s)=(Some(panSem.Return(ValWord(n2w 0))),t)) in Run.
rewrite evaluate_eqn in Run;cbn [evaluate_body] in Run;rewrite fix_clock_evaluate,(evaluate_eqn(Seq wide wordloop)) in Run;
cbn [evaluate_body] in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(wide,s)) as[[r|]u] eqn:WideRun.
- injection Run as -> <-.
apply(proj1(word_stage s u _ [0;8;16;24] 32 0 size a b _ wide_loop_shape
ltac:(intros off Cases;cbn [List.In] in Cases;intuition subst;lia) Wide eq_refl eq_refl eq_refl ltac:(lia) Fit M A B (N.le_0_l _) Cur WideRun));reflexivity.
- destruct(proj2(word_stage s u _ [0;8;16;24] 32 0 size a b _ wide_loop_shape
ltac:(intros off Cases;cbn [List.In] in Cases;intuition subst;lia) Wide eq_refl eq_refl eq_refl ltac:(lia) Fit M A B (N.le_0_l _) Cur WideRun) eq_refl)
as(Mu & Frame & Au & Bu & Cu);apply(different_keys_frame s u _ _ _ Frame).
set(i:=chunk_end 0 size 32) in *;assert(Le:i<=size) by(apply chunk_end_le;lia).
destruct(evaluate(wordloop,u)) as[[r|]z] eqn:WordRun.
+ injection Run as -> <-;apply(proj1(word_stage u z _ [0] 8 i size a b _ word_loop_shape
ltac:(intros off [<-|Bad];[lia|contradiction]) Word eq_refl eq_refl eq_refl ltac:(lia) ltac:(lia) Mu Au Bu Le Cu WordRun));reflexivity.
+ destruct(proj2(word_stage u z _ [0] 8 i size a b _ word_loop_shape
ltac:(intros off [<-|Bad];[lia|contradiction]) Word eq_refl eq_refl eq_refl ltac:(lia) ltac:(lia) Mu Au Bu Le Cu WordRun) eq_refl) as(Mz & Fz & Az & Bz & Cz).
apply(different_keys_frame u z _ _ _ Fz);exact(memeq_suffix_reject z t a b (chunk_end i size 8) size Mz Az Bz (chunk_end_le _ _ _ Le) ltac:(lia) Cz Run).
Qed.
Theorem rejected_variable_key {F}(s t:state 64 F)a b size:
mapped s ->has_word s(strlit "a")a ->has_word s(strlit "b")b ->has_word s cn(n2w size) ->size+32<dimword 64 ->
evaluate(function_body guestFn_memeq,s)=(Some(panSem.Return(ValWord(n2w 0))),t) ->different_keys s a b size.
Proof.
intros M A B Len Fit Run.
destruct(N.eq_dec size 20) as[->|A20];[exact(rejected_access_key s t a b 20 M A B Len (or_introl eq_refl) Run)|].
destruct(N.eq_dec size 52) as[->|A52];[exact(rejected_access_key s t a b 52 M A B Len (or_intror eq_refl) Run)|].
destruct(N.eq_dec size 32) as[->|A32];[exact(rejected_hash_key s t a b M A B Len Run)|].
assert(No:forall k,k=20 \/k=32 \/k=52 ->n2w size<>(n2w k:word 64)).
{ intros k Keys E;apply(f_equal w2n) in E;rewrite !w2n_n2w,!N.mod_small in E by(change(dimword 64) with 18446744073709551616 in *;intuition subst;lia);intuition subst;lia. }
rewrite <-cmp_program_shape in Run;destruct(returned_decl _ _ _ _ _ _ _ Run) as(z & fin & [= <-] & Body & _).
set(st:=set_var ci(ValWord(n2w 0))s) in *.
assert(AS:has_word st(strlit "a")a) by(apply bind_other;[discriminate|exact A]).
assert(BS:has_word st(strlit "b")b) by(apply bind_other;[discriminate|exact B]).
assert(LS:has_word st cn(n2w size)) by(apply bind_other;[discriminate|exact Len]).
change(evaluate(Seq(If(alignment_test cmp_parts)aligned_comparisons panLang.Skip)(scan_suffix ci cn cmp_parts),st)=(Some(panSem.Return(ValWord(n2w 0))),fin)) in Body.
apply(different_keys_frame s st _ _ _ eq_refl);rewrite evaluate_eqn in Body;cbn [evaluate_body] in Body;
rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _)) in Body;cbn [evaluate_body] in Body.
destruct(eval st(alignment_test cmp_parts)) as [[[flag]| | ]|];try discriminate Body;destruct(negb _).
- apply(fallback_word_reject st fin a b size M AS BS (conj(bind_same _ _ _) LS) Fit).
rewrite evaluate_eqn;cbn [evaluate_body];rewrite fix_clock_evaluate.
rewrite(aligned_fallback_arm st size LS (No 20 ltac:(auto)) (No 32 ltac:(auto)) (No 52 ltac:(auto))) in Body;exact Body.
- rewrite(evaluate_eqn panLang.Skip) in Body;cbn [evaluate_body] in Body.
exact(memeq_suffix_reject st fin a b 0 size M AS BS (N.le_0_l _) ltac:(lia) (conj(bind_same _ _ _) LS) Body).
Qed.
End Qz5c2.

Module Qz5c3.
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
Import Qz3 Qz1 Qz5 Qz63 Qzc Qz10 Qz160 Qz17b Qz170 Qz17 Qz7d Qz107 Qz153 Qzdb Qz7f.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz162 Qz15d Qz46 Qz4b Qz4c Qz4d Qz49 Qz8c Qz7f Qz3c Qz5 Qz3 Qz15f Qz15b Qz64 Qz159 Qz1b Qze5 Qz17e Qz93 Qza4.
Import Qz15e Qza5 Qz17b Qz17c Qz17f.
Import Qz180.
Import Qz181 Qz17d.
Import Qz157 Qz15c.
Import Qz183 Qz182.
Import Qz184 Qz185.
Import Qz186 Qz518 Qz519.
Import Qz7 Qz18.
Import Qz51a.
Import Qz526.
Import Qz554 Qz187 Qz15a.

Import Qz557.
Import Qz188 Qz178 Qz176 Qz179 Qz2d Qz154 Qz2a Qz50 Qz3e.
Import Qz59b Qz59a Qz189.
Import Qz53e Qz5a0.
Import Qz5a2 Qz55f Qz55d Qz558.
Import Qz58d Qz560.
Import Qz5bf.
Import Qz5c2.
Definition prefix_width_fits size:=size+32<dimword 64 /\size*8<dimword 64.
Theorem numeric_key_prefix_path {F} (s t:state 64 F) a b size ret:
mapped s ->has_word s(strlit "key")b ->eval s existing_key_address=Some(ValWord a) ->
has_word s(strlit "klen")(n2w size) ->prefix_width_fits size ->
evaluate(set_comparison,s)=(Some(panSem.Return ret),t) ->
(exists fuel w fin, w<>n2w 0 /\ evaluate(update_existing,set_clock fuel(set_var(strlit "eq")(ValWord w)s))=(Some(panSem.Return ret),fin) /\state_frame t=state_frame fin) \/
(exists f g d fin side,w2n d<size*8 /\key_bit s b d=Some side /\key_bit s a d=Some(negb side) /\
(forall q,w2n q<w2n d ->key_bit s b q=key_bit s a q) /\evaluate(insertion_setup insertion_allocations,
set_clock g(set_var(strlit "d")(ValWord d)(set_clock f(set_var(strlit "eq")(ValWord(n2w 0))s))))=(Some(panSem.Return ret),fin) /\state_frame t=state_frame fin).
Proof.
intros M B A Len [ByteFit BitFit] E;rewrite set_comparison_shape in E.
destruct(returned_bind_state _ _ _ _ _ _ _ _ E) as (vs & pc & ls & sh & val & z & u & Args & Look & Call & Tail & ->).
cbn [extra.OPT_MMAP] in Args;change(eval s(Var Local(strlit "key"))=Some(ValWord b)) in B;
change(eval s(Var Local(strlit "klen"))=Some(ValWord(n2w size))) in Len;rewrite A,B,Len in Args;injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "memeq")=Some([(strlit "a",One);(strlit "b",One);(strlit "n",One)],(function_body guestFn_memeq,One))) by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st) in * end.
pose proof(comparison_preserves_frame entry z _ (proj1 M) Call) as Frame.
lazymatch type of Tail with evaluate(_,?st)=_=>set(cont:=st) in * end.
assert(Recover:cont=set_clock(clock cont)(set_var(strlit "eq")val s)) by(apply recover_clock;[reflexivity|exact Frame]).
rewrite Recover in Tail;set(pre:=set_clock(clock cont)(set_var(strlit "eq")val s)) in *.
unfold after_set_comparison in Tail;rewrite evaluate_eqn in Tail;cbn [evaluate_body] in Tail;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _)) in Tail;cbn [evaluate_body same_key_guard eval] in Tail.
assert(V:FLOOKUP(locals pre)(strlit "eq")=Some val) by(unfold pre;cbn [set_clock set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
rewrite V in Tail;destruct val as [[w]| | ];try discriminate Tail.
cbn [ValWord word_cmp] in Tail;destruct(bool_decide(w=n2w 0)) eqn:Same.
- apply bool_decide_spec in Same;subst w;change(evaluate(new_key_insertion,pre)=(Some(panSem.Return ret),u)) in Tail.
assert(Key:eval pre existing_key_address=Some(ValWord a)) by(unfold pre,existing_key_address in *;cbn [eval extra.OPT_MMAP set_clock set_var set_locals locals] in *;rewrite !FLOOKUP_UPDATE;exact A).
assert(Bp:has_word pre(strlit "key")b) by(change(has_word (set_var(strlit "eq")(ValWord(n2w 0))s)(strlit "key")b);apply bind_other;[discriminate|exact B]).
assert(Lp:has_word pre(strlit "klen")(n2w size)) by(change(has_word (set_var(strlit "eq")(ValWord(n2w 0))s)(strlit "klen")(n2w size));apply bind_other;[discriminate|exact Len]).
assert(D:different_keys entry a b size) by(exact(rejected_variable_key entry z a b size M eq_refl eq_refl eq_refl ByteFit Call)).
destruct(prefix_split_continuation pre u (insertion_setup insertion_allocations) a b size ret M Bp Key Lp
BitFit (different_keys_frame pre entry _ _ _ eq_refl D) Tail) as (d & g & fin & Small & _ & (side & Side & Opp) & Prefix & Run & Fr).
right;exists(clock cont),g,d,fin,side;split;[exact Small|split;[exact Side|split;[exact Opp|split;[intros q Q;symmetry;exact(Prefix q Q)|auto]]]].
- cbn [negb] in Tail;change (negb(bool_decide((n2w 1:word 64)=n2w 0))) with true in Tail.
destruct(evaluate(update_existing,pre)) as [[rr|] fin] eqn:Up;[injection Tail as -> <-|contradiction(update_existing_exits _ _ Up)].
left;exists(clock cont),w,fin;split;[intro Eq;apply(proj2(bool_decide_spec _)) in Eq;congruence|auto].
Qed.
End Qz5c3.

Module Qz5c4.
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
Import Qz3 Qz1 Qz5 Qz63 Qzc Qz10 Qz160 Qz17b Qz170 Qz17 Qz7d Qz107 Qz153 Qzdb Qz7f.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz162 Qz15d Qz46 Qz4b Qz4c Qz4d Qz49 Qz8c Qz7f Qz3c Qz5 Qz3 Qz15f Qz15b Qz64 Qz159 Qz1b Qze5 Qz17e Qz93 Qza4.
Import Qz15e Qza5 Qz17b Qz17c Qz17f.
Import Qz180.
Import Qz181 Qz17d.
Import Qz157 Qz15c.
Import Qz183 Qz182.
Import Qz184 Qz185.
Import Qz186 Qz518 Qz519.
Import Qz7 Qz18.
Import Qz51a.
Import Qz526.
Import Qz554 Qz187 Qz15a.

Import Qz557.
Import Qz188 Qz178 Qz176 Qz179 Qz2d Qz154 Qz2a Qz50 Qz3e.
Import Qz59b Qz59a Qz189.
Import Qz53e Qz5a0.
Import Qz5a2 Qz55f Qz55d Qz558.
Import Qz58d Qz560.
Import Qz5bf.
Import Qz5c3.
Definition table_key_width size := (size=20 \/(size=52 \/ size=28 \/ size=60)) \/size=32.
Lemma table_key_width_fits size:table_key_width size ->prefix_width_fits size.
Proof. intros [[->|[->|[->| ->]]]| ->];split;reflexivity. Qed.
Lemma access_key_width size:size=20 \/size=52 ->table_key_width size.
Proof. unfold table_key_width;tauto. Qed.
Theorem table_key_prefix_path {F} (s t:state 64 F) a b size ret:
mapped s ->has_word s(strlit "key")b ->eval s existing_key_address=Some(ValWord a) ->
has_word s(strlit "klen")(n2w size) ->table_key_width size ->
evaluate(set_comparison,s)=(Some(panSem.Return ret),t) ->
(exists fuel w fin, w<>n2w 0 /\ evaluate(update_existing,set_clock fuel(set_var(strlit "eq")(ValWord w)s))=(Some(panSem.Return ret),fin) /\state_frame t=state_frame fin) \/
(exists f g d fin side,w2n d<size*8 /\key_bit s b d=Some side /\key_bit s a d=Some(negb side) /\
(forall q,w2n q<w2n d ->key_bit s b q=key_bit s a q) /\evaluate(insertion_setup insertion_allocations,
set_clock g(set_var(strlit "d")(ValWord d)(set_clock f(set_var(strlit "eq")(ValWord(n2w 0))s))))=(Some(panSem.Return ret),fin) /\state_frame t=state_frame fin).
Proof.
intros M Key Address Len Width;apply(numeric_key_prefix_path s t a b size ret M Key Address Len (table_key_width_fits _ Width)).
Qed.
End Qz5c4.

Module Qz5c5.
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
Import Qz3 Qz1 Qz5 Qz63 Qzc Qz10 Qz160 Qz17b Qz170 Qz17 Qz7d Qz107 Qz153 Qzdb Qz7f.
Import Qz562.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz162 Qz15d Qz46 Qz4b Qz4c Qz4d Qz49 Qz8c Qz7f Qz3c Qz5 Qz3 Qz15f Qz15b Qz64 Qz159 Qz1b Qze5 Qz17e Qz93 Qza4.
Import Qz15e Qza5 Qz17b Qz17c Qz17f.
Import Qz180.
Import Qz181 Qz17d.
Import Qz157 Qz15c.
Import Qz183 Qz182.
Import Qz184 Qz185.
Import Qz18.

Import Qz529 Qz51c Qz53f.
Import Qz543 Qz548.
Import Qz53e Qz15a Qz535.
Import Qz563 Qz564 Qz565.
Import Qz566.
Import Qz544 Qz567.
Import Qz568 Qz547 Qz52a Qz526 Qz52b Qz186.
Import Qz569 Qz576 Qz56b Qz56d Qz577 Qz56f Qz570.
Import alignment.
Import Parameters.
Import Qz583.

Import Qz58a Qz589 Qz560 Qz586 Qz179 Qz2b Qz554 Qz187 Qz24.
Import Qz599 Qz598 Qz5a1 Qz176 Qz189 Qz50 Qz5a7.
Import Qz561.
Import Qz5be Qz5bd Qz5bb.
Definition ready_routed_table {F} (s:state 64 F) tab keys nodes order size stride cap pos next:=
fresh_layout s tab keys nodes order pos size stride cap next /\
exists root live tag,routed_index s tab nodes order root size pos cap live tag(fun i=>slot_address keys i stride) /\
forall i,live i ->0<w2n i<w2n next.
Definition ready_set_result {F} (t:state 64 F) tab keys nodes order size stride cap pos next:=
ready_routed_table t tab keys nodes order size stride cap pos next \/
ready_routed_table t tab keys nodes order size stride cap(pos+n2w 1)%w((next+n2w 1)+n2w 1)%w.
Import Qz5c4.
Theorem table_comparison_ready_state {F} (s t:state 64 F) tab keys nodes order pos size stride cap root next live tag value key leaf ret:
let stored:=fun i=>slot_address keys i stride in let bits:=(n2w size*n2w 8)%w in
insertion_table_layout s tab keys nodes order pos size stride cap ->routed_index s tab nodes order root size pos cap live tag stored ->
node_header s tab(n2w 0)next cap stride ->0<w2n next ->w2n next+1<=cap ->w2n pos<cap ->
separated_query tab order cap key size ->w2n key+size<=dimword 64 ->
(forall i,live i ->0<w2n i<w2n next) ->mapped s ->has_word s(strlit "t")tab ->
FLOOKUP(locals s)(strlit "value")=Some(Val value) ->has_word s(strlit "key")key ->
has_word s(strlit "klen")(n2w size) ->table_key_width size ->has_word s(strlit "leaf")leaf ->live leaf ->tag leaf=bits ->
eval s existing_key_address=Some(ValWord(stored leaf)) ->lookup_path(lookup_next s nodes key tag)(fun j=>j=n2w 0 \/tag j=bits)root leaf ->
evaluate(set_comparison,s)=(Some(panSem.Return ret),t) ->ready_set_result t tab keys nodes order size stride cap pos next.
Proof.
intros stored bits Lay Routed Head Nonzero Room Pos Above SR Before M T V Key Len Width Leaf Live Tag A Path Run.
destruct(table_key_prefix_path s t (stored leaf)key size ret M Key A Len Width Run) as [(f & w & fin & Ne & Up & Frame)|(f & g & d & fin & side & Small & Side & Opp & Earlier & New & Frame)].
- left;split.
+ lazymatch type of Up with evaluate(_,?st)=_=>set(pre:=st) in Up end.
pose proof(Before leaf Live) as LL.
change(fresh_layout(state_frame t)tab keys nodes order pos size stride cap next);rewrite Frame.
exact(existing_fresh_layout pre fin tab keys nodes order pos size stride cap next leaf value ret (conj Lay Head) ltac:(lia)
ltac:(unfold pre,has_word;cbn [set_clock set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact T)
ltac:(unfold pre,has_word;cbn [set_clock set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Leaf)
ltac:(unfold pre;cbn [eval set_clock set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact V) Up).
+ exists root,live,tag;split;[|exact Before];apply(routed_index_frame fin t _ _ _ _ _ _ _ _ _ _ Frame).
lazymatch type of Up with evaluate(_,?st)=_=>set(pre:=st) in Up end.
pose proof Lay as (_ & LK & KN & _ & Size & _).
apply(update_existing_routed pre fin tab keys nodes order root size stride pos cap live tag leaf value ret Routed LK KN Size Live).
* rewrite <-word_mul_n2w;exact Tag.
* unfold pre,has_word;cbn [set_clock set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact T.
* unfold pre,has_word;cbn [set_clock set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Leaf.
* unfold pre;cbn [eval set_clock set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact V.
* exact Up.
- right;lazymatch type of New with evaluate(_,?st)=_=>set(pre:=st) in New end.
destruct Routed as (Index & Part & Prefix).
assert(Cut:w2n d<w2n bits) by(unfold bits;rewrite word_mul_n2w,w2n_n2w,N.mod_small;[exact Small|exact(proj2(table_key_width_fits _ Width))]).
assert(Tu:has_word pre(strlit "t")tab) by(unfold pre,has_word;cbn [set_clock set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact T).
assert(Ku:has_word pre(strlit "key")key) by(unfold pre,has_word;cbn [set_clock set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Key).
assert(Vu:FLOOKUP(locals pre)(strlit "value")=Some(Val value)) by(unfold pre;cbn [set_clock set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact V).
assert(Du:has_word pre(strlit "d")d) by apply bind_same.
destruct(searched_pair_state pre fin tab keys nodes order pos size stride cap root next d live tag value key side leaf ret Lay Index Head Nonzero Room Pos Above SR Before M Tu Du Vu Ku Cut Tag
ltac:(rewrite word_mul_n2w;exact Part) ltac:(rewrite word_mul_n2w;exact Prefix) Side Opp Earlier Path New) as (p & Layout & Post).
set(ni:=(next+n2w 1)%w) in *;set(count:=(pos+n2w 1)%w) in *.
split;[change(fresh_layout(state_frame t)tab keys nodes order count size stride cap(ni+n2w 1)%w);rewrite Frame;exact Layout|].
exists (splice_root p ni root),(inserted_live live ni next),(inserted_tag tag ni next d bits);split.
+ change(routed_index(state_frame t)tab nodes order(splice_root p ni root)size count cap(inserted_live live ni next)(inserted_tag tag ni next d bits)stored);rewrite Frame;exact Post.
+ pose proof Lay as ((_ & _ & OR) & _);change(w2n heap_limit) with 2952790016 in OR.
assert(IS:w2n ni=w2n next+1) by(apply frame_slot_offset;change(dimword 64) with 18446744073709551616;lia).
intros i [Valid|[->| ->]];rewrite frame_slot_offset by(change(dimword 64) with 18446744073709551616;lia);[specialize(Before i Valid);lia|lia|lia].
Qed.
End Qz5c5.

Module Qz5c6.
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
Import Qz3 Qz1 Qz5 Qz63 Qzc Qz10 Qz160 Qz17b Qz170 Qz17 Qz7d Qz107 Qz153 Qzdb Qz7f.
Import Qz562.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz162 Qz15d Qz46 Qz4b Qz4c Qz4d Qz49 Qz8c Qz7f Qz3c Qz5 Qz3 Qz15f Qz15b Qz64 Qz159 Qz1b Qze5 Qz17e Qz93 Qza4.
Import Qz15e Qza5 Qz17b Qz17c Qz17f.
Import Qz180.
Import Qz181 Qz17d.
Import Qz157 Qz15c.
Import Qz183 Qz182.
Import Qz184 Qz185.
Import Qz18.

Import Qz529 Qz51c Qz53f.
Import Qz543 Qz548.
Import Qz53e Qz15a Qz535.
Import Qz563 Qz564 Qz565.
Import Qz566.
Import Qz544 Qz567.
Import Qz568 Qz547 Qz52a Qz526 Qz52b Qz186.
Import Qz569 Qz576 Qz56b Qz56d Qz577 Qz56f Qz570.
Import alignment.
Import Parameters.
Import Qz583.

Import Qz58a Qz589 Qz560 Qz586 Qz179 Qz2b Qz554 Qz187 Qz24.
Import Qz599 Qz598 Qz5a1 Qz176 Qz189 Qz50 Qz5a7.
Import Qz5a8 Qz53b Qz154 Qz16f Qz15c Qz553.
Import Qz561.
Import Qz5c5 Qz5bb.
Import Qz5c4.
Theorem table_ready_set {F} (s t:state 64 F) tab keys nodes order pos size stride cap next value key ret:
ready_routed_table s tab keys nodes order size stride cap pos next ->0<w2n next ->w2n next+1<=cap ->w2n pos<cap ->
separated_query tab order cap key size ->w2n key+size<=dimword 64 ->
mapped s ->has_word s(strlit "t")tab ->
FLOOKUP(locals s)(strlit "value")=Some(Val value) ->has_word s(strlit "key")key ->
table_key_width size ->evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
ready_set_result t tab keys nodes order size stride cap pos next.
Proof.
intros ((Lay & Head) & root & live & tag & Routed & Before) Nonzero Room Pos Above SR M T V K Width Run.
set(stored:=fun i=>slot_address keys i stride) in *.
pose proof Routed as ((R & _ & Len & _ & Ns & _ & Root & (Tree & Top & _) & _) & _).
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
assert(NZ:leaf<>n2w 0) by(intro Eq;pose proof(Before leaf Valid) as B;rewrite Eq in B;change(0<0<w2n next) in B;lia).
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
change(ready_set_result last tab keys nodes order size stride cap pos next).
apply(table_comparison_ready_state st0 last tab keys nodes order pos size stride cap root next live tag value key leaf ret).
- change(insertion_table_layout(state_frame st0)tab keys nodes order pos size stride cap);rewrite F0;exact Lay.
- exact(routed_index_frame s st0 _ _ _ _ _ _ _ _ _ _ F0 Routed).
- change(node_header(state_frame st0)tab(n2w 0)next cap stride);rewrite F0;exact Head.
- exact Nonzero.
- exact Room.
- exact Pos.
- exact Above.
- exact SR.
- exact Before.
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
End Qz5c6.

Module Qz5c7.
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
Import Qz3 Qz1 Qz5 Qz63 Qzc Qz10 Qz160 Qz17b Qz170 Qz17 Qz7d Qz107 Qz153 Qzdb Qz7f.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz162 Qz15d Qz46 Qz4b Qz4c Qz4d Qz49 Qz8c Qz7f Qz3c Qz5 Qz3 Qz15f Qz15b Qz64 Qz159 Qz1b Qze5 Qz17e Qz93 Qza4.
Import Qz15e Qza5 Qz17b Qz17c Qz17f.
Import Qz180.
Import Qz181 Qz17d.
Import Qz157 Qz15c.
Import Qz183 Qz182.
Import Qz184 Qz185.
Import Qz186 Qz518 Qz519.
Import Qz7 Qz18.
Import Qz51a Qz15a Qz51d.
Import Qz545 Qz544.
Definition outside_table (tab order:word 64) cap (cell:word 64):=
w2n cell+8<=w2n tab \/ w2n order+(cap+1)*8<=w2n cell.
Lemma table_store_extent tab nodes order cap idx pos cell:
array_ranges tab nodes order cap ->w2n idx<=cap ->w2n pos<=cap ->outside_table tab order cap cell ->
~internal_cells nodes idx cell /\cell<>order_slot order pos /\cell<>(tab+n2w 24)%w.
Proof.
intros(H & N & O) Ix Pos Sep;change(w2n heap_limit) with 2952790016 in O.
assert(Ord:w2n(order_slot order pos)=w2n order+w2n pos*8).
{ unfold order_slot,word_add,word_mul;rewrite !w2n_n2w;change(w2n(n2w 8:word 64)) with 8;change(dimword 64) with 18446744073709551616;repeat rewrite N.mod_small by lia;reflexivity. }
assert(Cnt:w2n(tab+n2w 24)%w=w2n tab+24) by(apply frame_slot_offset;change(dimword 64) with 18446744073709551616;lia).
split;[|split;intro E;apply(f_equal w2n) in E;destruct Sep;lia].
intros(off & Off & E);apply(f_equal w2n) in E.
destruct Off as[<-|[<-|[<-|[<-|[]]]]];
rewrite (bounded_node_field nodes idx _ cap) in E by (first[exact Ix|reflexivity|change(w2n nodes+(cap+1)*32<=18446744073709551616);lia]);rewrite w2n_n2w in E;change(dimword 64) with 18446744073709551616 in E;rewrite N.mod_small in E by lia;destruct Sep;lia.
Qed.
Lemma leaf_copy_older {F} (s t:state 64 F) tab keys (nodes:word 64) idx stride size :
code s=guest_table -> has_word s (strlit "t") tab ->
memaddrs s (tab+n2w 32)%w -> gas_cell s tab 32=panSem.Word keys ->
has_word s (strlit "n") (n2w idx) -> has_word s (strlit "stride") (n2w stride) -> has_word s (strlit "klen") (n2w size) ->
w2n tab+88<=w2n keys -> w2n keys+idx*stride+size<=w2n nodes ->
w2n keys+idx*stride<dimword 64 -> size+32<dimword 64 ->
evaluate(leaf_copy,s)=(None,t) ->
forall a,w2n a+8<=w2n tab ->memory t a=memory s a.
Proof.
intros C T Dom Key I Str Len Below Above Addr Fit Run.
assert (D:eval s leaf_copy_dest=Some(ValWord(keys+n2w(idx*stride))%w)).
{ unfold leaf_copy_dest;cbn [eval extra.OPT_MMAP];rewrite (header_read_at _ _ _ _ T Dom Key),I,Str.
change (Some(ValWord(keys+((n2w idx*n2w stride)+n2w 0))%w)=Some(ValWord(keys+n2w(idx*stride))%w)).
rewrite (proj1 WORD_ADD_0),word_mul_n2w;reflexivity. }
pose proof (frame_slot_offset keys (idx*stride) Addr) as Address.
destruct (copy_call_range s t leaf_copy_dest (Var Local(strlit "key")) (Var Local(strlit "klen")) _ size C D Len Fit ltac:(rewrite Address;pose proof (w2n_lt nodes);lia) Run) as (Loc & O).
intros a Low;apply O;left;rewrite Address;lia.
Qed.
Theorem constructed_leaf_frame {F} (s t:state 64 F) tab idx size stride keys nodes order pos cap value ret:
code s=guest_table -> has_word s (strlit "t") tab -> has_word s (strlit "n") idx ->
FLOOKUP (locals s) (strlit "value")=Some(Val value) ->
leaf_array_layout s tab idx size stride keys nodes order pos cap ->
evaluate(leaf_after_node,s)=(Some(panSem.Return ret),t) ->
forall a,outside_table tab order cap a ->memory t a=memory s a.
Proof.
intros Code T I V (Ranges & Ix & Bound & Low & Room & Small & Len & Str & Key & Nodes & Count & Ord) Run.
destruct (returned_decl _ _ _ _ _ _ _ Run) as (len & last & Read & Tail & ->).
rewrite (header_read_at _ _ _ _ T (proj1 Len) (proj2 Len)) in Read;injection Read as <-.
set (one:=set_var (strlit "klen") (ValWord(n2w size)) s) in *.
assert (T1:has_word one (strlit "t") tab) by (apply bind_other;[discriminate|exact T]).
destruct (returned_decl _ _ _ _ _ _ _ Tail) as (w & fin & Read & Body & ->).
rewrite (header_read_at _ _ _ _ T1 (proj1 Str) (proj2 Str)) in Read;injection Read as <-.
set (two:=set_var (strlit "stride") (ValWord(n2w stride)) one) in *.
assert (T2:has_word two (strlit "t") tab) by (apply bind_other;[discriminate|exact T1]).
assert (I2:has_word two (strlit "n") idx) by (repeat (apply bind_other;[discriminate|]);exact I).
assert (K2:has_word two (strlit "klen") (n2w size)) by (apply bind_other;[discriminate|apply bind_same]).
destruct (seq_return_after _ _ _ _ _ (frame_statement_exit leaf_copy eq_refl) Body) as (u & Copy & Stores).
assert (Id:has_word two (strlit "n") (n2w(w2n idx))) by (now rewrite n2w_w2n).
destruct (leaf_key_copy two u tab keys nodes (w2n idx) stride size Code T2 (proj1 Key) (proj2 Key) Id (bind_same _ _ _) K2 Low Room ltac:(pose proof(w2n_lt nodes);lia) Small Copy) as (Lu & Hu & Upper & _).
pose proof (proj1(evaluate_invariants _ _ _ _ Copy)) as Du.
assert (Slots:forall f x,f+8<=88 -> leaf_table_slot s tab f x -> leaf_table_slot u tab f x).
{ intros f x B (D & C);split;[rewrite Du|rewrite Hu by exact B];assumption. }
assert (Vu:FLOOKUP (locals u) (strlit "value")=Some(Val value)) by (rewrite Lu;unfold two,one;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact V).
intros a Outside;destruct(table_store_extent tab nodes order cap idx pos a Ranges Ix Bound Outside) as(Out & Dist & CountDist).
transitivity(memory u a).
2:{ destruct Outside as[LowCell|HighCell].
- exact(leaf_copy_older two u tab keys nodes (w2n idx) stride size Code T2 (proj1 Key) (proj2 Key) Id (bind_same _ _ _) K2 Low Room ltac:(pose proof(w2n_lt nodes);lia) Small Copy a LowCell).
- apply Upper;destruct Ranges as(_ & Width & _);lia. }
exact (leaf_after_copy_other u fin tab nodes idx (n2w size) value pos order cap ret Ranges Ix Bound
ltac:(unfold has_word;rewrite Lu;exact T2) ltac:(unfold has_word;rewrite Lu;exact I2) ltac:(unfold has_word;rewrite Lu;exact K2) Vu
(Slots 40 _ ltac:(lia) Nodes) (Slots 24 _ ltac:(lia) Count) (Slots 48 _ ltac:(lia) Ord) Stores a Out Dist CountDist).
Qed.
End Qz5c7.

Module Qz5c8.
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
Import Qz3 Qz1 Qz5 Qz63 Qzc Qz10 Qz160 Qz17b Qz170 Qz17 Qz7d Qz107 Qz153 Qzdb Qz7f.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz162 Qz15d Qz46 Qz4b Qz4c Qz4d Qz49 Qz8c Qz7f Qz3c Qz5 Qz3 Qz15f Qz15b Qz64 Qz159 Qz1b Qze5 Qz17e Qz93 Qza4.
Import Qz15e Qza5 Qz17b Qz17c Qz17f.
Import Qz180.
Import Qz181 Qz17d.
Import Qz157 Qz15c.
Import Qz183 Qz182.
Import Qz184 Qz185.
Import Qz186 Qz518 Qz519.
Import Qz7 Qz18.
Import Qz51a.
Import Qz526 Qz547.
Import Qz5c7.
Theorem unused_leaf_outside_table {F} (s t:state 64 F) tab next size stride keys nodes order pos cap value ret :
mapped s -> has_word s (strlit "t") tab -> FLOOKUP(locals s)(strlit "value")=Some(Val value) ->
node_header s tab (n2w 0) next cap stride -> w2n next<=cap -> w2n pos<cap ->
insertion_table_layout s tab keys nodes order pos size stride cap ->
evaluate(function_body guestFn_htab_new_leaf,s)=(Some(panSem.Return ret),t) ->
forall a,outside_table tab order cap a ->memory t a=memory s a.
Proof.
intros M T V Head Ix P Layout0 Run.
pose proof Layout0 as (Ranges & Low & Room & _ & Width & Len & Str & K & N & Count & O).
pose proof Ranges as (_ & RoomN & RoomO);change (w2n heap_limit) with 2952790016 in RoomO.
assert (Small:cap+2<dimword 64 /\ size+32<dimword 64) by (change (dimword 64) with 18446744073709551616;nia).
rewrite leaf_allocation_code in Run.
destruct (returned_bind_state _ _ _ _ _ _ _ _ Run) as (vs & pc & ls & sh & id & z & fin & A & L & Node & Tail & ->).
cbn [extra.OPT_MMAP eval] in A;rewrite T in A;injection A as <-.
assert (Fn:FLOOKUP guest_table (strlit "htab_new_node")=Some([(strlit "t",One)],(function_body guestFn_htab_new_node,One))) by (vm_compute;reflexivity).
unfold lookup_code in L;rewrite (proj1 M),Fn in L;destruct (_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Node with evaluate(_,?st)=_=>set (entry:=st) in * end.
lazymatch type of Tail with evaluate(_,?st)=_=>set (pre:=st) in * end.

assert (H:unused_node_header entry tab next (n2w cap)) by (intros off w Case;apply Head;destruct Case as [Eq|[Eq|Eq]];auto).
assert (Ixw:w2n next<=w2n(n2w cap:word 64)) by (rewrite w2n_n2w,N.mod_small by lia;exact Ix).
destruct(allocate_unused_node entry z tab next (n2w cap) id eq_refl H Ixw Node) as (-> & Changed & Outside).
assert (Cp:code pre=guest_table) by (change (code z=guest_table);rewrite (evaluate_code_invariant _ _ _ _ Node);exact(proj1 M)).
assert (Tp:has_word pre (strlit "t") tab) by (apply bind_other;[discriminate|exact T]).
assert (Vp:FLOOKUP(locals pre)(strlit "value")=Some(Val value)) by (unfold pre;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact V).
assert (Dz:memaddrs pre=memaddrs s) by exact(proj1(evaluate_invariants _ _ _ _ Node)).
assert (Post:forall off w,off+8<=88 -> off<>64 -> leaf_table_slot s tab off w -> leaf_table_slot pre tab off w).
{ intros off w B Diff [Dom Old];split;[rewrite Dz;exact Dom|].
change(memory z (tab+n2w off)%w=panSem.Word w);rewrite Outside;[exact Old|].
intro Eq;apply offset_equal in Eq;[lia|change(off<18446744073709551616);lia|reflexivity]. }
assert(LayoutP:insertion_table_layout pre tab keys nodes order pos size stride cap).
{ unfold insertion_table_layout;repeat first [assumption|solve[eapply Post;[lia|discriminate|assumption]]|split|lia]. }
intros cell Apart.
pose proof(next_leaf_layout pre tab keys nodes order pos size stride cap next LayoutP Ix) as Lp.
transitivity(memory pre cell);[exact(constructed_leaf_frame pre fin tab next size stride keys nodes order pos cap value ret Cp Tp (bind_same _ _ _) Vp Lp Tail cell Apart)|].
change(memory z cell=memory entry cell);apply Outside.
intro Eq;apply(f_equal w2n) in Eq;rewrite frame_slot_offset in Eq by(change(dimword 64) with 18446744073709551616;destruct Ranges as(HeaderRoom & NodeRoom & OrderRoom);change(w2n heap_limit) with 2952790016 in OrderRoom;lia).
destruct Ranges as(HeaderRoom & NodeRoom & OrderRoom);destruct Apart;lia.
Qed.
End Qz5c8.

Module Qz5c9.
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
Import Qz3 Qz1 Qz5 Qz63 Qzc Qz10 Qz160 Qz17b Qz170 Qz17 Qz7d Qz107 Qz153 Qzdb Qz7f.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz162 Qz15d Qz46 Qz4b Qz4c Qz4d Qz49 Qz8c Qz7f Qz3c Qz5 Qz3 Qz15f Qz15b Qz64 Qz159 Qz1b Qze5 Qz93 Qza4.
Import Qz15e Qza5 Qz17b Qz17c Qz17f.
Import Qz180.
Import Qz181 Qz17d.
Import Qz157 Qz15c.
Import Qz183 Qz182.
Import Qz184 Qz185.
Import Qz186.
Import Qz517.
Import Qz518 Qz16f Qz17e Qz161 Qz154 Qz50.
Import Qz52b.
Import Qz526 Qz5c8 Qz5c7.
Lemma first_insert_outside {F} (s t:state 64 F) tab idx size stride keys nodes order pos cap value ret:
mapped s -> has_word s (strlit "t") tab -> FLOOKUP(locals s)(strlit "value")=Some(Val value) ->
node_header s tab (n2w 0) idx cap stride -> w2n idx<=cap -> w2n pos<cap ->
insertion_table_layout s tab keys nodes order pos size stride cap ->
evaluate(first_insert_arm,s)=(Some(panSem.Return ret),t) -> forall cell,outside_table tab order cap cell ->memory t cell=memory s cell.
Proof.
intros M T V Head Ix Bound Layout Run.
destruct(returned_bind_state _ _ _ _ _ _ _ _ Run) as (vs & b & ls & rt & val & z & u & A & L & Call & Tail & ->).

cbn [extra.OPT_MMAP eval] in A;rewrite T,V in A;destruct(FLOOKUP(locals s)(strlit "key"));[injection A as <-|discriminate].
assert (Fn:FLOOKUP guest_table(strlit "htab_new_leaf")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(function_body guestFn_htab_new_leaf,One))) by (vm_compute;reflexivity).
unfold lookup_code in L.
rewrite (proj1 M),Fn in L.
destruct(_ && _)%bool in L;[|discriminate L].
injection L as B LS RT;subst b ls rt.
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st) in * end.
destruct(in_capacity_leaf_layout entry z tab idx size stride keys nodes order pos cap value val M eq_refl eq_refl Head Ix Bound Layout Call) as (Id & G & H & Lay).
subst val;lazymatch type of Tail with evaluate(_,?st)=_=>set(pre:=st) in * end.
assert(Tp:has_word pre(strlit "t")tab) by(apply bind_other;[discriminate|exact T]).
destruct(return_after_store _ _ _ _ _ _ Tail) as(post & Put & End).
destruct(stored_word pre post _ (Var Local(strlit "nl")) _ _ (increment_eval pre _ _ (n2w 56) Tp) (bind_same _ _ _) Put) as(_ & _ & Else).
rewrite evaluate_eqn in End;cbn [evaluate_body eval] in End;destruct (_<=?_) in End;[injection End as <- <-|discriminate].
intros cell Apart;change(memory post cell=memory s cell);rewrite Else.
- exact(unused_leaf_outside_table entry z tab idx size stride keys nodes order pos cap value _ M eq_refl eq_refl Head Ix Bound Layout Call cell Apart).
- intro Eq;apply(f_equal w2n) in Eq;destruct Layout as((HR & NR & OR) & _);change(w2n heap_limit) with 2952790016 in OR;rewrite frame_slot_offset in Eq by(change(dimword 64) with 18446744073709551616;lia);destruct Apart;lia.
Qed.
Theorem empty_setter_outside {F} (s t:state 64 F) tab idx size stride keys nodes order pos cap value ret:
mapped s -> has_word s (strlit "t") tab -> FLOOKUP(locals s)(strlit "value")=Some(Val value) ->
root_known_empty s tab -> node_header s tab (n2w 0) idx cap stride -> w2n idx<=cap -> w2n pos<cap ->
insertion_table_layout s tab keys nodes order pos size stride cap ->
evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) -> forall cell,outside_table tab order cap cell ->memory t cell=memory s cell.
Proof.
intros M T V Empty Head Ix Bound Layout Run.
destruct(returned_decl _ _ _ _ _ _ _ Run) as (len & last1 & _ & R1 & ->).
destruct(returned_decl _ _ _ _ _ _ _ R1) as (str & last2 & _ & R2 & ->).
lazymatch type of R2 with evaluate(_,?st)=_=>set(before:=st) in * end.
assert (Tb:has_word before (strlit "t") tab) by (unfold before,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact T).
destruct(returned_bind_state _ _ _ _ _ _ _ _ R2) as (vs & b & ls & rt & val & z & u & A & L & Call & Tail & ->);clear Run R1 R2.
cbn [extra.OPT_MMAP eval] in A;rewrite Tb in A;destruct(FLOOKUP(locals before)(strlit "key"));[injection A as <-|discriminate A].
assert (Fn:FLOOKUP guest_table(strlit "htab_find_leaf")=Some([(strlit "t",One);(strlit "key",One)],(function_body guestFn_htab_find_leaf,One))) by (vm_compute;reflexivity).
unfold lookup_code in L;change(code before) with (code s) in L;rewrite (proj1 M),Fn in L;destruct(_ && _)%bool in L;[|discriminate L].
injection L as B LS RT;subst b ls rt.
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st) in * end.
pose proof(empty_lookup_returns entry z tab val eq_refl Empty Call) as ->.
pose proof(leaf_preserves_frame entry z _ (proj1 M) Call) as Frame.
assert(Mem:memory z=memory s) by exact(f_equal (@memory 64 F) Frame).
assert(Gl:globals z=globals s) by exact(f_equal (@globals 64 F) Frame).
pose proof(proj1(evaluate_invariants _ _ _ _ Call)) as Dom;change (memaddrs z=memaddrs s) in Dom.
destruct(returned_decl _ _ _ _ _ _ _ Tail) as (kptr & fin & _ & Branch & ->).
lazymatch type of Branch with evaluate(_,?st)=_=>set(st0:=st) in * end.
assert (T0:has_word st0 (strlit "t") tab) by (unfold st0,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Tb).
assert (V0:FLOOKUP(locals st0)(strlit "value")=Some(Val value)) by (unfold st0,before;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact V).
assert (Zero:has_word st0 (strlit "leaf") (n2w 0)) by (unfold st0,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
assert (G:eval st0 zero_leaf_guard=Some(ValWord(n2w 1))) by (cbn [zero_leaf_guard eval];rewrite Zero;reflexivity).
lazymatch type of Branch with evaluate(Seq _ ?other,_) = _ => change (evaluate(Seq (If zero_leaf_guard first_insert_arm panLang.Skip) other,st0)=(Some(panSem.Return ret),fin)) in Branch end.
rewrite evaluate_eqn in Branch;cbn [evaluate_body] in Branch;rewrite fix_clock_evaluate,(evaluate_eqn (If _ _ _)) in Branch;cbn [evaluate_body] in Branch;rewrite G in Branch.
change (negb(bool_decide ((n2w 1:word 64)=n2w 0))) with true in Branch.
destruct (evaluate(first_insert_arm,st0)) as [[r|] finish] eqn:R;[injection Branch as -> ->|exact(False_ind _ (first_insert_exits st0 finish R))].
assert (Head0:node_header st0 tab (n2w 0) idx cap stride) by (unfold node_header,gas_cell;change(memaddrs st0) with (memaddrs z);change(memory st0) with (memory z);rewrite Dom,Mem;exact Head).
assert(Layout0:insertion_table_layout st0 tab keys nodes order pos size stride cap) by
(change(insertion_table_layout z tab keys nodes order pos size stride cap);unfold insertion_table_layout,leaf_table_slot,gas_cell;rewrite Dom,Mem;exact Layout).
intros cell Apart;change(memory fin cell=memory s cell);rewrite <-Mem.
exact(first_insert_outside st0 fin tab idx size stride keys nodes order pos cap value ret (mapped_preserved _ entry _ _ Call M) T0 V0 Head0 Ix Bound Layout0 R cell Apart).
Qed.
End Qz5c9.

Module Qz5ca.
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
Import Qz3 Qz1 Qz5 Qz63 Qzc Qz10 Qz160 Qz17b Qz170 Qz17 Qz7d Qz107 Qz153 Qzdb Qz7f.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz162 Qz15d Qz46 Qz4b Qz4c Qz4d Qz49 Qz8c Qz7f Qz3c Qz5 Qz3 Qz15f Qz15b Qz64 Qz159 Qz1b Qze5 Qz17e Qz93 Qza4.
Import Qz15e Qza5 Qz17b Qz17c Qz17f.
Import Qz180.
Import Qz181 Qz17d.
Import Qz157 Qz15c.
Import Qz183 Qz182.
Import Qz184 Qz185.
Import Qz18.

Import Qz51c Qz53f.
Import Qz543.
Import Qz53e Qz15a Qz535.
Import Qz563 Qz564 Qz565.
Import Qz566.
Import Qz567.
Import Qz576 Qz56b Qz56d Qz577 Qz56f Qz570.
Import Qz5bb Qz186.
Import Qz189 Qz527 Qz5c7 Qz5c8 Qz59b Qz529 Qz548 Qz544.
Lemma outside_header tab nodes order cap cell off:
array_ranges tab nodes order cap ->outside_table tab order cap cell ->off<88 ->cell<>(tab+n2w off)%w.
Proof.
intros(A & B & C) Sep Small E;apply(f_equal w2n) in E;change(w2n heap_limit) with 2952790016 in C.
rewrite frame_slot_offset in E by(change(dimword 64) with 18446744073709551616;lia);destruct Sep;lia.
Qed.
Lemma outside_node tab nodes order cap cell i off:
array_ranges tab nodes order cap ->outside_table tab order cap cell ->w2n i<=cap ->
List.In off [0;8;16;24] ->cell<>node_field_word nodes i(n2w off).
Proof.
intros R Sep I Off E;apply(proj1(table_store_extent tab nodes order cap i i cell R I I Sep));exists off;auto.
Qed.
Lemma hit_outside {F}(s t:state 64 F) tab nodes order cap idx value ret cell:
array_ranges tab nodes order cap ->outside_table tab order cap cell ->w2n idx<=cap ->
eval s(table_arg 40)=Some(ValWord nodes) ->has_word s(strlit "leaf")idx ->eval s(Var Local(strlit "value"))=Some(Val value) ->
evaluate(update_existing,s)=(Some(panSem.Return ret),t) ->memory t cell=memory s cell.
Proof. intros R A I B L V E;apply(proj2(update_existing_footprint _ _ _ _ _ _ B L V E));exact(outside_node _ _ _ _ _ _ 8 R A I (or_intror(or_introl eq_refl))). Qed.
Lemma relink_outside {F}(s t:state 64 F) tab nodes order cap ni nl n p ret cell:
array_ranges tab nodes order cap ->outside_table tab order cap cell ->w2n ni<=cap ->w2n nl<=cap ->w2n n<=cap ->w2n p<=cap ->
has_word s(strlit "t")tab ->eval s(table_arg 40)=Some(ValWord nodes) ->has_word s(strlit "ni")ni ->has_word s(strlit "nl")nl ->
has_word s(strlit "n")n ->has_word s(strlit "p")p ->evaluate(insertion_relink,s)=(Some(panSem.Return ret),t) ->memory t cell=memory s cell.
Proof.
intros R A BI BL BN BP T Read I L N P Run.
destruct(insertion_relink_values _ _ _ _ _ _ _ _ _ T Read I L N P Run cell) as[Same|(w & _ & In)];[exact Same|exfalso].
assert(Node:forall i off,w2n i<=cap ->List.In off [0;8;16;24] ->cell<>node_field_word nodes i(n2w off)) by(intros;eapply outside_node;eassumption).
pose proof(outside_header _ _ _ _ _ 56 R A ltac:(lia)) as Header.
cbn [relink_word_pairs List.In] in In;repeat destruct In as[In|In];try contradiction;injection In as D Val;symmetry in D;first[contradiction|refine(Node _ _ _ _ D);[assumption|cbn;tauto]].
Qed.
Theorem internal_outside {F} (s t:state 64 F) tab keys nodes order pos size stride cap ni nl n p d ret:
fresh_layout s tab keys nodes order pos size stride cap ni ->w2n ni<=cap ->w2n nl<=cap ->w2n n<=cap ->w2n p<=cap ->
code s=guest_table ->has_word s(strlit "t")tab ->has_word s(strlit "d")d ->has_word s(strlit "nl")nl ->has_word s(strlit "n")n ->has_word s(strlit "p")p ->
evaluate(insertion_internal,s)=(Some(panSem.Return ret),t) ->forall cell,outside_table tab order cap cell ->memory t cell=memory s cell.
Proof.
intros Layout BI BL BN BP Code T Bit L N P Run.
change insertion_internal with (DecCall(strlit "ni")One(strlit "htab_new_internal")[Var Local(strlit "t");Var Local(strlit "d")]insertion_relink) in Run.
destruct(returned_bind_state _ _ _ _ _ _ _ _ Run) as (vs & pc & ls & sh & id & z & fin & Args & Look & Call & Tail & ->).
cbn [extra.OPT_MMAP eval] in Args;rewrite T,Bit in Args;injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "htab_new_internal")=Some([(strlit "t",One);(strlit "bit",One)],(function_body guestFn_htab_new_internal,One))) by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite Code,Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st) in * end.
destruct(allocated_internal_layout entry z tab keys nodes order pos size stride cap ni d id Layout BI Code eq_refl eq_refl Call) as (-> & New).
lazymatch type of Tail with evaluate(_,?st)=_=>set(pre:=st) in * end.
pose proof New as ((Range & _ & _ & _ & _ & _ & _ & _ & Ns & _) & _).
assert(Tp:has_word pre(strlit "t")tab) by(apply bind_other;[discriminate|exact T]).
assert(Read:eval pre(table_arg 40)=Some(ValWord nodes)) by(exact(header_read_at pre tab 40 nodes Tp (proj1 Ns)(proj2 Ns))).
intros cell Apart;transitivity(memory pre cell).
- eapply(relink_outside pre fin tab nodes order cap ni nl n p ret cell Range Apart BI BL BN BP Tp Read (bind_same _ _ _));[apply bind_other;[discriminate|exact L]|apply bind_other;[discriminate|exact N]|apply bind_other;[discriminate|exact P]|exact Tail].
- destruct Layout as((R & _ & _ & _ & _ & _ & _ & _ & Ns0 & _) & Head).
assert(Bound:w2n ni<=w2n(n2w cap:word 64)) by(rewrite w2n_n2w,N.mod_small;[exact BI|destruct R as(_ & NR & OR);change(w2n heap_limit) with 2952790016 in OR;change(dimword 64) with 18446744073709551616;lia]).
assert(H:unused_node_header entry tab ni(n2w cap)) by(intros off w Case;apply Head;destruct Case as[Eq|[Eq|Eq]];auto).
destruct(unused_internal_words entry z tab nodes ni (n2w cap) d _ Code eq_refl eq_refl H Bound Ns0 Call) as(_ & Writes).
change(memory z cell=memory entry cell);rewrite Writes,initialized_word_elsewhere by exact(proj1(table_store_extent _ _ _ _ _ _ _ R BI BI Apart));destruct(decide _);[exfalso;exact(outside_header _ _ _ _ _ 64 R Apart ltac:(lia) ltac:(congruence))|reflexivity].
Qed.
End Qz5ca.

Module Qz5cb.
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
Import Qz3 Qz1 Qz5 Qz63 Qzc Qz10 Qz160 Qz17b Qz170 Qz17 Qz7d Qz107 Qz153 Qzdb Qz7f.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz162 Qz15d Qz46 Qz4b Qz4c Qz4d Qz49 Qz8c Qz7f Qz3c Qz5 Qz3 Qz15f Qz15b Qz64 Qz159 Qz1b Qze5 Qz17e Qz93 Qza4.
Import Qz15e Qza5 Qz17b Qz17c Qz17f.
Import Qz180.
Import Qz181 Qz17d.
Import Qz157 Qz15c.
Import Qz183 Qz182.
Import Qz184 Qz185.
Import Qz18.

Import Qz529 Qz51c Qz53f.
Import Qz543 Qz548.
Import Qz53e Qz15a Qz535.
Import Qz563 Qz564 Qz565.
Import Qz566.
Import Qz544 Qz567.
Import Qz568 Qz547 Qz52a Qz526 Qz52b Qz186.
Import Qz569 Qz576 Qz56b Qz56d Qz577 Qz56f Qz570.
Import alignment.
Import Parameters.
Import Qz583.
Import Qz5b9 Qz5a9 Qz598 Qz560 Qz561 Qz599.
Import Qz59a Qz189 Qz5bb Qz5bc.
Import Qz5ca Qz5c8 Qz5c7.
Theorem allocated_pair_outside {F} (s t:state 64 F) tab keys nodes order pos size stride cap next n p d value ret:
fresh_layout s tab keys nodes order pos size stride cap next ->w2n next+1<=cap ->w2n pos<cap ->w2n n<=cap ->w2n p<=cap ->
mapped s ->has_word s(strlit "t")tab ->has_word s(strlit "d")d ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->has_word s(strlit "n")n ->has_word s(strlit "p")p ->
evaluate(insertion_allocations,s)=(Some(panSem.Return ret),t) ->
forall cell,outside_table tab order cap cell ->memory t cell=memory s cell.
Proof.
intros (Lay & Head) Room Pos BN BP M T Bit V N P Run.
change insertion_allocations with (DecCall(strlit "nl")One(strlit "htab_new_leaf")[Var Local(strlit "t");Var Local(strlit "key");Var Local(strlit "value")]insertion_internal) in Run.
destruct(returned_bind_state _ _ _ _ _ _ _ _ Run) as (vs & pc & ls & sh & id & z & fin & Args & Look & Call & Tail & ->).
cbn [extra.OPT_MMAP eval] in Args;rewrite T,V in Args;destruct(FLOOKUP(locals s)(strlit "key"));[injection Args as <-|discriminate Args].
assert(Fn:FLOOKUP guest_table(strlit "htab_new_leaf")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(function_body guestFn_htab_new_leaf,One))) by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st) in * end.
destruct(in_capacity_leaf_layout entry z tab next size stride keys nodes order pos cap value id M eq_refl eq_refl Head ltac:(lia) Pos Lay Call) as (-> & _ & Next & Layout).
lazymatch type of Tail with evaluate(_,?st)=_=>set(pre:=st) in * end.
pose proof Lay as ((_ & _ & OR) & _);change(w2n heap_limit) with 2952790016 in OR.
assert(BI:w2n(next+n2w 1)%w<=cap) by(rewrite frame_slot_offset by(change(dimword 64) with 18446744073709551616;lia);lia).
intros cell Apart;transitivity(memory pre cell).
- exact(internal_outside pre fin tab keys nodes order(pos+n2w 1)%w size stride cap(next+n2w 1)%w next n p d ret
(conj Layout Next) BI ltac:(lia) BN BP (eq_trans(evaluate_code_invariant _ _ _ _ Call)(proj1 M))
ltac:(apply bind_other;[discriminate|exact T]) ltac:(apply bind_other;[discriminate|exact Bit]) (bind_same _ _ _)
ltac:(apply bind_other;[discriminate|exact N]) ltac:(apply bind_other;[discriminate|exact P]) Tail cell Apart).
- exact(unused_leaf_outside_table entry z tab next size stride keys nodes order pos cap value _ M eq_refl eq_refl Head ltac:(lia) Pos Lay Call cell Apart).
Qed.
End Qz5cb.

Module Qz5cc.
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
Import Qz3 Qz1 Qz5 Qz63 Qzc Qz10 Qz160 Qz17b Qz170 Qz17 Qz7d Qz107 Qz153 Qzdb Qz7f.
Import Qz562.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz162 Qz15d Qz46 Qz4b Qz4c Qz4d Qz49 Qz8c Qz7f Qz3c Qz5 Qz3 Qz15f Qz15b Qz64 Qz159 Qz1b Qze5 Qz17e Qz93 Qza4.
Import Qz15e Qza5 Qz17b Qz17c Qz17f.
Import Qz180.
Import Qz181 Qz17d.
Import Qz157 Qz15c.
Import Qz183 Qz182.
Import Qz184 Qz185.
Import Qz18.

Import Qz529 Qz51c Qz53f.
Import Qz543 Qz548.
Import Qz53e Qz15a Qz535.
Import Qz563 Qz564 Qz565.
Import Qz566.
Import Qz544 Qz567.
Import Qz568 Qz547 Qz52a Qz526 Qz52b Qz186.
Import Qz569 Qz576 Qz56b Qz56d Qz577 Qz56f Qz570.
Import alignment.
Import Parameters.
Import Qz583.

Import Qz58a Qz589 Qz560 Qz586 Qz179 Qz50 Qz2b Qz554 Qz187 Qz24.
Import Qz5ba Qz5a9 Qz599 Qz58e Qz598 Qz561.
Import Qz5bb Qz5bd.
Import Qz5cb Qz5c7.
Theorem searched_pair_frame {F} (s t:state 64 F) tab keys nodes order pos size stride cap root next d live tag value key side leaf ret:
let ni:=(next+n2w 1)%w in let count:=(pos+n2w 1)%w in let bits:=(n2w size*n2w 8)%w in let stored:=fun i=>slot_address keys i stride in
insertion_table_layout s tab keys nodes order pos size stride cap ->
indexed_rollback_table s tab nodes order root(n2w size)pos cap live tag ->
node_header s tab(n2w 0)next cap stride ->0<w2n next ->w2n next+1<=cap ->w2n pos<cap ->
separated_query tab order cap key size ->w2n key+size<=dimword 64 ->
(forall i,live i ->0<w2n i<w2n next) ->mapped s ->has_word s(strlit "t")tab ->has_word s(strlit "d")d ->
FLOOKUP(locals s)(strlit "value")=Some(Val value) ->has_word s(strlit "key")key ->
w2n d<w2n bits ->tag leaf=bits ->partitioned_keys s nodes live tag stored bits ->shared_key_prefix s nodes live tag stored bits ->key_bit s key d=Some side ->key_bit s(stored leaf)d=Some(negb side) ->
(forall q,w2n q<w2n d ->key_bit s key q=key_bit s(stored leaf)q) ->
lookup_path(lookup_next s nodes key tag)(fun j=>j=n2w 0 \/tag j=bits)root leaf ->
evaluate(insertion_setup insertion_allocations,s)=(Some(panSem.Return ret),t) ->
forall cell,outside_table tab order cap cell ->memory t cell=memory s cell.
Proof.
intros ni count bits stored Lay Index Head Nonzero Room Pos Above SR Before M T D V Key Cut Leaf Parts Prefix Query Opp Earlier Path Run.
pose proof Index as ((Lo & NR & OR) & _ & _ & _ & [ND NV] & _ & [RD RV] & (Tree & Top & _) & _).
pose proof Lay as (_ & KL & KR & _ & W & _);change(w2n heap_limit) with 2952790016 in OR.
assert(NZ:forall i,live i ->i<>n2w 0) by(intros i L Eq;specialize(Before i L);rewrite Eq in Before;change(0<0<w2n next) in Before;lia).
destruct(insertion_setup_strict s t insertion_allocations nodes root bits live tag d key stored leaf ret NZ Tree Top D Cut Key Leaf Parts ltac:(rewrite Query,Opp;destruct side;discriminate) Path
(header_read_at s tab 40 nodes T ND NV)(header_read_at s tab 56 root T RD RV) Run) as (u & fin & (i & p & I & L & P & Par & Strict & Located) & Fr & Loc & Tail & Final).
assert(Tu:has_word u(strlit "t")tab) by(unfold has_word;rewrite(Loc(strlit "t")eq_refl ltac:(discriminate) ltac:(discriminate) ltac:(discriminate));exact T).
assert(Du:has_word u(strlit "d")d) by(unfold has_word;rewrite(Loc(strlit "d")eq_refl ltac:(discriminate) ltac:(discriminate) ltac:(discriminate));exact D).
assert(Vu:FLOOKUP(locals u)(strlit "value")=Some(Val value)) by(rewrite(Loc(strlit "value")eq_refl ltac:(discriminate) ltac:(discriminate) ltac:(discriminate));exact V).
assert(LayU:fresh_layout u tab keys nodes order pos size stride cap next).
{ change(fresh_layout(state_frame u)tab keys nodes order pos size stride cap next);rewrite Fr;exact(conj Lay Head). }
assert(BN:w2n i<=cap) by(pose proof(Before i L);lia).
assert(BP:w2n p<=cap) by(destruct Par as [(-> & _)|(VP & _)];[apply N.le_0_l|pose proof(Before p VP);lia]).
intros cell Apart;change(memory(state_frame t)cell=memory(state_frame s)cell);rewrite <-Final,<-Fr.
exact(allocated_pair_outside u fin tab keys nodes order pos size stride cap next i p d value ret LayU Room Pos BN BP ltac:(change(mapped(state_frame u));rewrite Fr;exact M) Tu Du Vu I P Tail cell Apart).
Qed.
End Qz5cc.

Module Qz5cd.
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
Import Qz3 Qz1 Qz5 Qz63 Qzc Qz10 Qz160 Qz17b Qz170 Qz17 Qz7d Qz107 Qz153 Qzdb Qz7f.
Import Qz562.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz162 Qz15d Qz46 Qz4b Qz4c Qz4d Qz49 Qz8c Qz7f Qz3c Qz5 Qz3 Qz15f Qz15b Qz64 Qz159 Qz1b Qze5 Qz17e Qz93 Qza4.
Import Qz15e Qza5 Qz17b Qz17c Qz17f.
Import Qz180.
Import Qz181 Qz17d.
Import Qz157 Qz15c.
Import Qz183 Qz182.
Import Qz184 Qz185.
Import Qz18.

Import Qz529 Qz51c Qz53f.
Import Qz543 Qz548.
Import Qz53e Qz15a Qz535.
Import Qz563 Qz564 Qz565.
Import Qz566.
Import Qz544 Qz567.
Import Qz568 Qz547 Qz52a Qz526 Qz52b Qz186.
Import Qz569 Qz576 Qz56b Qz56d Qz577 Qz56f Qz570.
Import alignment.
Import Parameters.
Import Qz583.

Import Qz58a Qz589 Qz560 Qz586 Qz179 Qz2b Qz554 Qz187 Qz24.
Import Qz599 Qz598 Qz5a1 Qz176 Qz189 Qz50 Qz5a7.
Import Qz5a8 Qz53b Qz154 Qz16f Qz15c Qz553.
Import Qz561.
Import Qz5c5 Qz5bb.
Import Qz5cc Qz5c7 Qz5ca.
Import Qz5c4.
Theorem table_comparison_outside {F} (s t:state 64 F) tab keys nodes order pos size stride cap root next live tag value key leaf ret:
let stored:=fun i=>slot_address keys i stride in let bits:=(n2w size*n2w 8)%w in
insertion_table_layout s tab keys nodes order pos size stride cap ->routed_index s tab nodes order root size pos cap live tag stored ->
node_header s tab(n2w 0)next cap stride ->0<w2n next ->w2n next+1<=cap ->w2n pos<cap ->
separated_query tab order cap key size ->w2n key+size<=dimword 64 ->
(forall i,live i ->0<w2n i<w2n next) ->mapped s ->has_word s(strlit "t")tab ->
FLOOKUP(locals s)(strlit "value")=Some(Val value) ->has_word s(strlit "key")key ->
has_word s(strlit "klen")(n2w size) ->table_key_width size ->has_word s(strlit "leaf")leaf ->live leaf ->tag leaf=bits ->
eval s existing_key_address=Some(ValWord(stored leaf)) ->lookup_path(lookup_next s nodes key tag)(fun j=>j=n2w 0 \/tag j=bits)root leaf ->
evaluate(set_comparison,s)=(Some(panSem.Return ret),t) ->forall cell,outside_table tab order cap cell ->memory t cell=memory s cell.
Proof.
intros stored bits Lay Routed Head Nonzero Room Pos Above SR Before M T V Key Len Width Leaf Live Tag A Path Run.
destruct(table_key_prefix_path s t (stored leaf)key size ret M Key A Len Width Run) as [(f & w & fin & Ne & Up & Frame)|(f & g & d & fin & side & Small & Side & Opp & Earlier & New & Frame)].
- lazymatch type of Up with evaluate(_,?st)=_=>set(pre:=st) in Up end.
intros cell Apart;change(memory(state_frame t)cell=memory s cell);rewrite Frame.
pose proof Lay as(Range & _ & _ & _ & _ & _ & _ & _ & Ns & _).
apply(hit_outside pre fin tab nodes order cap leaf value ret cell Range Apart ltac:(pose proof(Before leaf Live);lia)).
+ apply(header_read_at pre tab 40 nodes);[unfold pre,has_word;cbn [set_clock set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact T|exact(proj1 Ns)|exact(proj2 Ns)].
+ unfold pre,has_word;cbn [set_clock set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Leaf.
+ unfold pre;cbn [eval set_clock set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact V.
+ exact Up.
- lazymatch type of New with evaluate(_,?st)=_=>set(pre:=st) in New end.
destruct Routed as (Index & Part & Prefix).
assert(Cut:w2n d<w2n bits) by(unfold bits;rewrite word_mul_n2w,w2n_n2w,N.mod_small;[exact Small|exact(proj2(table_key_width_fits _ Width))]).
assert(Tu:has_word pre(strlit "t")tab) by(unfold pre,has_word;cbn [set_clock set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact T).
assert(Ku:has_word pre(strlit "key")key) by(unfold pre,has_word;cbn [set_clock set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Key).
assert(Vu:FLOOKUP(locals pre)(strlit "value")=Some(Val value)) by(unfold pre;cbn [set_clock set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact V).
assert(Du:has_word pre(strlit "d")d) by apply bind_same.
intros cell Apart;change(memory(state_frame t)cell=memory s cell);rewrite Frame.
exact(searched_pair_frame pre fin tab keys nodes order pos size stride cap root next d live tag value key side leaf ret Lay Index Head Nonzero Room Pos Above SR Before M Tu Du Vu Ku Cut Tag ltac:(rewrite word_mul_n2w;exact Part) ltac:(rewrite word_mul_n2w;exact Prefix) Side Opp Earlier Path New cell Apart).
Qed.
Theorem table_set_outside {F} (s t:state 64 F) tab keys nodes order pos size stride cap next value key ret:
ready_routed_table s tab keys nodes order size stride cap pos next ->0<w2n next ->w2n next+1<=cap ->w2n pos<cap ->
separated_query tab order cap key size ->w2n key+size<=dimword 64 ->
mapped s ->has_word s(strlit "t")tab ->
FLOOKUP(locals s)(strlit "value")=Some(Val value) ->has_word s(strlit "key")key ->
table_key_width size ->evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
forall cell,outside_table tab order cap cell ->memory t cell=memory s cell.
Proof.
intros ((Lay & Head) & root & live & tag & Routed & Before) Nonzero Room Pos Above SR M T V K Width Run.
set(stored:=fun i=>slot_address keys i stride) in *.
pose proof Routed as ((R & _ & Len & _ & Ns & _ & Root & (Tree & Top & _) & _) & _).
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
assert(NZ:leaf<>n2w 0) by(intro Eq;pose proof(Before leaf Valid) as B;rewrite Eq in B;change(0<0<w2n next) in B;lia).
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
intros cell Apart;change(memory last cell=memory(state_frame s)cell);rewrite <-F0.
apply(table_comparison_outside st0 last tab keys nodes order pos size stride cap root next live tag value key leaf ret).
- change(insertion_table_layout(state_frame st0)tab keys nodes order pos size stride cap);rewrite F0;exact Lay.
- exact(routed_index_frame s st0 _ _ _ _ _ _ _ _ _ _ F0 Routed).
- change(node_header(state_frame st0)tab(n2w 0)next cap stride);rewrite F0;exact Head.
- exact Nonzero.
- exact Room.
- exact Pos.
- exact Above.
- exact SR.
- exact Before.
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
- exact Apart.
Qed.
End Qz5cd.

Module Qz5ce.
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
Import Qz3 Qz1 Qz5 Qz63 Qzc Qz10 Qz160 Qz17b Qz170 Qz17 Qz7d Qz107 Qz153 Qzdb Qz7f.
Import Qz562.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz162 Qz15d Qz46 Qz4b Qz4c Qz4d Qz49 Qz8c Qz7f Qz3c Qz5 Qz3 Qz15f Qz15b Qz64 Qz159 Qz1b Qze5 Qz17e Qz93 Qza4.
Import Qz15e Qza5 Qz17b Qz17c Qz17f.
Import Qz180.
Import Qz181 Qz17d.
Import Qz157 Qz15c.
Import Qz183 Qz182.
Import Qz184 Qz185.
Import Qz18.

Import Qz529 Qz51c Qz53f.
Import Qz543 Qz548.
Import Qz53e Qz15a Qz535.
Import Qz563 Qz564 Qz565.
Import Qz566.
Import Qz544 Qz567.
Import Qz568 Qz547 Qz52a Qz526 Qz52b Qz186.
Import Qz569 Qz576 Qz56b Qz56d Qz577 Qz56f Qz570.
Import alignment.
Import Parameters.
Import Qz583.

Import Qz58a Qz589 Qz560 Qz586 Qz179 Qz2b Qz554 Qz187 Qz24.
Import Qz599 Qz598 Qz5a1 Qz176 Qz50 Qz5a7.
Import Qz5a8 Qz53b Qz154 Qz16f Qz15c Qz553.
Import Qz561.
Import Qz5c5 Qz5bb.
Import Qz189 Qz188 Qz180 Qz17b Qz186 Qz5c6.
Import Qz5a4 Qz52b Qz5a5 Qz5a6.
Lemma singleton_ready_routed {F} (s:state 64 F) tab keys nodes order size stride cap:
1<=cap ->ready_singleton s tab keys nodes order(n2w 0)(n2w 1)size stride cap ->
ready_routed_table s tab keys nodes order size stride cap(n2w 1)(n2w 2).
Proof.
intros Cap Ready;pose proof Ready as (Lay & Head & _);split;[exact(conj Lay Head)|].
exists(n2w 1),(fun i=>i=n2w 1),(fun _=>n2w(size*8));split;[|intros i ->;change(0<1<2);lia].
split;[exact(singleton_indexed s tab keys nodes order size stride cap Cap Ready)|split;[apply singleton_key_partition|apply singleton_shared_prefix]].
Qed.
Section Calls.
Context {F:Type} (tab order:word 64)(size cap:N).
Inductive setter_calls:state 64 F ->state 64 F ->N ->N ->Prop:=
| setters_done s:setter_calls s s 0 0
| setters_step s entry t final value key heap ret work calls rest:
state_frame entry=state_frame s ->separated_query tab order cap key size ->w2n key+size<=dimword 64 ->
heap_ptr_at entry heap ->w2n tab+88<=w2n heap ->w2n heap<=w2n heap_limit ->
has_word entry(strlit "t")tab ->FLOOKUP(locals entry)(strlit "value")=Some(Val value) ->has_word entry(strlit "key")key ->
evaluate(function_body guestFn_htab_set,entry)=(Some(panSem.Return ret),t) ->
source_work statement_steps(function_body guestFn_htab_set)entry=Some work ->
setter_calls t final calls rest ->setter_calls s final (1+calls)(work+rest).


End Calls.
End Qz5ce.

Module Qz5cf.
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
Import Qz3 Qz1 Qz7f Qz153 Qz157 Qz159 Qz15a Qz15b Qz4c Qz4d Qzdb.
Open Scope N_scope.
Import Qz15d Qz4b Qz63 Qz3c Qz5 Qz64 Qz15c.
Local Opaque evaluate guest_table.
Import Qz162.
Import alignment.
Import Qz93 Qz17e Qz521 Qz526 Qz356.
Lemma heap_bind_frontier {F} k e q (s t:state 64 F) p bytes ret:
code s=guest_table -> heap_ptr_at s p -> w2n p<=w2n heap_limit -> eval s e=Some(ValWord bytes) ->
evaluate(DecCall k One (strlit "alloc") [e] q,s)=(Some(panSem.Return ret),t) ->
exists (entry final:state 64 F) next,next=heap_next p bytes /\locals entry=locals s |+ (k,ValWord p) /\ memory entry=memory s /\
code entry=guest_table /\ heap_ptr_at entry next /\ w2n p+w2n bytes<=w2n next /\ w2n next<=w2n heap_limit /\
evaluate(q,entry)=(Some(panSem.Return ret),final) /\ memory final=memory t /\globals final=globals t.
Proof.
intros C Hp Fit V E;destruct (returned_bind_state _ _ _ _ _ _ _ _ E) as (vs & pc & ls & sh & val & z & final & A & L & Alloc & Tail & ->).
cbn [extra.OPT_MMAP] in A;rewrite V in A;injection A as <-.
unfold lookup_code in L;rewrite C,alloc_lookup_fields in L;destruct (_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Alloc with evaluate(_,?st)=_=>destruct (heap_alloc_return st z bytes val C ltac:(reflexivity) Alloc)
as (base & Start & Room & Lim & -> & Mem & G) end.
change (heap_ptr_at s base) in Start;unfold heap_ptr_at in Start,Hp;rewrite Hp in Start;injection Start as <-.
lazymatch type of Tail with evaluate(_,?st)=_=>exists st,final,(heap_next p bytes) end.
repeat split;try reflexivity;try assumption.
- exact(eq_trans (evaluate_code_invariant _ _ _ _ Alloc) C).
- unfold heap_ptr_at;cbn [set_var set_locals globals];rewrite G,FLOOKUP_UPDATE;reflexivity.
- exact(Room Fit).
Qed.
Theorem allocate_arrays_frontier {F} (s t:state 64 F) tab nodes cap ret:
code s=guest_table -> has_word s (strlit "t") tab -> has_word s (strlit "ncap") (n2w cap) ->
heap_ptr_at s nodes -> w2n tab+88<=w2n nodes -> w2n nodes<=w2n heap_limit -> (cap+1)*32<dimword 64 ->
evaluate(allocate_arrays,s)=(Some(panSem.Return ret),t) ->
exists order stop,gas_cell t tab 40=panSem.Word nodes /\gas_cell t tab 48=panSem.Word order /\
heap_ptr_at t stop /\aligned 3 order /\aligned 3 stop /\w2n order+(cap+1)*8<=w2n stop /\w2n stop<=w2n heap_limit.
Proof.
intros C T Cap Hp Beyond Fit Counts E.
destruct (heap_bind_frontier _ _ _ _ _ _ _ _ C Hp Fit (array_size_eval _ _ 32 Cap) E)
as (u & final & order & OrderExact & Lu & Mu & Cu & Ou & Room & Limit & Run & Out & Gout).
assert (Tu:has_word u (strlit "t") tab /\ has_word u (strlit "nodes") nodes /\ has_word u (strlit "ncap") (n2w cap)).
{ unfold has_word;rewrite Lu,!FLOOKUP_UPDATE;auto. }
destruct Tu as (Tu & Nu & Capu).
destruct (return_after_store _ _ _ _ _ _ Run) as (v & Put & Tail).
destruct (stored_word _ _ _ (Var Local(strlit "nodes")) _ _ (increment_eval u _ _ (n2w 40) Tu) Nu Put) as (_ & Node & Other).
destruct (store_keeps_bindings _ _ _ _ Put) as [Lv Gv].
assert (Ov:heap_ptr_at v order) by (unfold heap_ptr_at;rewrite Gv;exact Ou).
assert (Cv:code v=guest_table) by exact(eq_trans (evaluate_code_invariant _ _ _ _ Put) Cu).
assert (Kv:has_word v (strlit "ncap") (n2w cap)) by (unfold has_word;rewrite Lv;exact Capu).
destruct (heap_bind_frontier _ _ _ _ _ _ _ _ Cv Ov Limit (array_size_eval v cap 8 Kv) Tail) as (w & z & stop & StopExact & Lw & Mw & Cw & Hstop & OrdRoom & End & Init & Mfinal & Gfinal).
assert (W:has_word w (strlit "t") tab /\ has_word w (strlit "order") order /\ has_word w (strlit "ncap") (n2w cap)).
{ unfold has_word;rewrite Lw,!FLOOKUP_UPDATE,Lv;auto. }
destruct W as (Tw & Ow & Kw).
destruct (store_trace_sound w w z _ _ _ order_init ret eq_refl (order_init_trace _ _ _ _ Tw Ow Kw) Init) as (-> & _ & Writes).
rewrite !w2n_n2w,N.mod_small in Room by exact Counts;rewrite w2n_n2w,N.mod_small in OrdRoom by lia.
exists order,stop.
assert (Read:forall off,off<dimword 64 -> gas_cell t tab off=offset_value (order_writes order (n2w cap)) off (gas_cell v tab off)).
{ intros off Bound;unfold gas_cell;rewrite <-Out,<-Mfinal,Writes,read_written_offset;[rewrite Mw;reflexivity|exact Bound|repeat constructor]. }
split;[rewrite Read by reflexivity;exact Node|split;[rewrite Read by reflexivity;reflexivity|]].
assert(G:globals z=globals w) by(exact(globals_check_sound _ copy_globals_env order_init eq_refl w z _ Cw Init)).
split;[unfold heap_ptr_at;rewrite <-Gout,<-Gfinal,G;exact Hstop|].
split;[rewrite OrderExact;apply aligned_align|split;[rewrite StopExact;apply aligned_align|lia]].
Qed.
End Qz5cf.

Module Qz5d0.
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
Import Qz3 Qz1 Qz7f Qz153 Qz157 Qz159 Qz15a Qz15b Qz4c Qz4d Qzdb.
Open Scope N_scope.
Import Qz15d Qz4b Qz63 Qz3c Qz5 Qz64 Qz15c.
Local Opaque evaluate guest_table.
Import Qz162.
Import Qz163 Qza5 Qz49.
Import Qz522 Qz521.
Definition table_stride (len:word 64):=word_and (len+(n2w 7+n2w 0))%w (n2w 0-n2w 8)%w.
Definition initial_node_array tab len (raw:word 64):=heap_next(heap_next tab (n2w 88))(n2w(N.max 2 (w2n raw)+1)*table_stride len)%w.
Import alignment.
Import Qz5cf Qz163.
Definition table_array_storage {F}(s:state 64 F) tab cap:=exists keys nodes order stop,
gas_cell s tab 32=Word keys /\gas_cell s tab 40=Word nodes /\gas_cell s tab 48=Word order /\
aligned 3 keys /\aligned 3 nodes /\aligned 3 order /\heap_ptr_at s stop /\aligned 3 stop /\w2n order+(cap+1)*8<=w2n stop.
Lemma table_storage_transfer {F}(s t:state 64 F) tab cap:memory s=memory t ->globals s=globals t ->table_array_storage s tab cap ->table_array_storage t tab cap.
Proof. unfold table_array_storage,gas_cell,heap_ptr_at;intros <- <-;trivial. Qed.
Theorem init_storage_frontier {F} (s t:state 64 F) tab keys len stride raw cap ret:
aligned 3 keys ->code s=guest_table -> heap_ptr_at s keys -> w2n tab+88<=w2n keys -> w2n keys<=w2n heap_limit ->
has_word s (strlit "t") tab -> has_word s (strlit "key_len") len -> has_word s (strlit "stride") stride ->
has_word s (strlit "cap") raw -> has_word s (strlit "ncap") (n2w cap) -> (cap+1)*32<dimword 64 ->
evaluate(init_table_fields,s)=(Some(panSem.Return ret),t) -> table_array_storage t tab cap.
Proof.
intros AK C Hp HFit Fit T L S R K Small Run.
assert (Values:header_values s basic_fields (basic_words len stride raw)).
{ unfold basic_fields,basic_words;cbn [header_values];repeat split;intros u Lu;cbn [eval];rewrite ?Lu;assumption || reflexivity. }
destruct (header_stores_run s tab _ _ _ Values s t ret eq_refl T Run) as (u & Lu & Gu & Cu & Init & KeyRun).
assert (bytes:eval u key_array_size=Some(ValWord((n2w(cap+1))*stride)%w)).
{ cbn [key_array_size eval extra.OPT_MMAP];rewrite Lu,K,S;change (Some(ValWord(((n2w cap:word 64)+(n2w 1+n2w 0))*stride)%w)=Some(ValWord(n2w(cap+1)*stride)%w));rewrite (proj1 WORD_ADD_0),word_add_n2w;reflexivity. }
assert (Hu:heap_ptr_at u keys) by (unfold heap_ptr_at;rewrite Gu;exact Hp).
destruct (heap_bind_frontier _ _ _ _ _ _ _ _ (eq_trans Cu C) Hu Fit bytes KeyRun)
as (v & last & nodes & Exact & Lv & Mv & Cv & Nv & KeyRoom & NodeFit & Stores & End & GE).
assert (Tv:has_word v (strlit "t") tab /\ has_word v (strlit "keys") keys /\ has_word v (strlit "ncap") (n2w cap)).
{ unfold has_word;rewrite Lv,!FLOOKUP_UPDATE,Lu;auto. }
destruct Tv as (Tv & Key & Kv);destruct (return_after_store _ _ _ _ _ _ Stores) as (z & Put & Tail).
destruct (stored_word _ _ _ (Var Local(strlit "keys")) _ _ (increment_eval v _ _ (n2w 32) Tv) Key Put) as (_ & KeySlot & Old).
destruct (store_keeps_bindings _ _ _ _ Put) as (Lz & Gz).
assert (Tz:has_word z (strlit "t") tab) by (unfold has_word;rewrite Lz;exact Tv).
assert (Kz:has_word z (strlit "ncap") (n2w cap)) by (unfold has_word;rewrite Lz;exact Kv).
assert (Nz:heap_ptr_at z nodes) by (unfold heap_ptr_at;rewrite Gz;exact Nv).
pose proof(eq_trans(evaluate_code_invariant _ _ _ _ Put)Cv) as Cz.
destruct(allocate_arrays_result z last tab nodes cap ret Cz Tz Kz Nz ltac:(lia) NodeFit Small Tail) as(ord & _ & _ & _ & _ & _ & _ & _ & _ & Lower).
destruct(allocate_arrays_frontier z last tab nodes cap ret Cz Tz Kz Nz ltac:(lia) NodeFit Small Tail) as(order & stop & No & Or & H & AO & AS & Space & Lim).
apply(table_storage_transfer last t tab cap End GE);exists keys,nodes,order,stop;split;[rewrite Lower by lia;exact KeySlot|].
split;[exact No|split;[exact Or|split;[exact AK|split;[rewrite Exact;apply aligned_align|auto 8]]]].
Qed.
Theorem constructor_storage_frontier {F} (s t:state 64 F) tab len raw ret :
code s=guest_table -> heap_ptr_at s tab -> w2n tab<=w2n heap_limit ->
has_word s (strlit "key_len") len -> has_word s (strlit "cap") raw ->
(N.max 2 (w2n raw)+1)*32<dimword 64 ->
evaluate(function_body guestFn_htab_new,s)=(Some(panSem.Return ret),t) ->
table_array_storage t tab (N.max 2(w2n raw)).
Proof.
intros C Hp Fit Key Cap Small E.
destruct (heap_bind_frontier _ (Const(n2w 88)) _ _ _ _ (n2w 88) _ C Hp Fit eq_refl E)
as (entry & final & keys & Exact & L & M & Cu & Hu & Room & Limit & Tail & End & GE).
change (w2n tab+88<=w2n keys) in Room.
destruct (returned_decl _ _ _ _ _ _ _ Tail) as (v & u & V & T & ->).
assert(Le:has_word entry(strlit "key_len")len) by(unfold has_word;rewrite L,FLOOKUP_UPDATE;exact Key).
cbn [eval extra.OPT_MMAP] in V;rewrite Le in V;change(Some(ValWord(table_stride len))=Some v) in V;injection V as <-.
destruct (returned_decl _ _ _ _ _ _ _ T) as (v & z & Vc & Guard & ->).
cbn [eval set_var set_locals locals] in Vc;rewrite FLOOKUP_UPDATE,L,FLOOKUP_UPDATE,Cap in Vc;injection Vc as <-.
lazymatch type of Guard with evaluate(_,?st)=_=>set (before:=st) in Guard end.
assert (Ncap:has_word before (strlit "ncap") raw) by (unfold before,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
rewrite evaluate_eqn in Guard;cbn [evaluate_body] in Guard;rewrite fix_clock_evaluate,(evaluate_eqn (If _ _ _)) in Guard.
cbn [evaluate_body eval] in Guard;rewrite Ncap in Guard;cbn [ValWord word_cmp] in Guard;rewrite word_lo_w2n in Guard.
change (w2n(n2w 2:word 64)) with 2 in Guard.
assert (Result:table_array_storage z tab (N.max 2(w2n raw))).
{ destruct (N.ltb_spec (w2n raw) 2) as [Low|High] in Guard.
- cbn [negb] in Guard.
rewrite (evaluate_eqn (Assign _ _ _)) in Guard;cbn [evaluate_body eval] in Guard.
lazymatch type of Guard with context [is_valid_value ?x ?y ?z ?w]=>destruct (is_valid_value x y z w) in Guard end;try discriminate Guard.
eapply (init_storage_frontier _ _ tab keys len (table_stride len) raw);try exact Guard;try solve[rewrite Exact;apply aligned_align];try exact Small;try exact Hu;try exact Cu;try assumption;
unfold before,has_word;cbn [set_kvar set_var set_locals locals];rewrite !FLOOKUP_UPDATE,?L,?FLOOKUP_UPDATE;
try reflexivity;try assumption;rewrite N.max_l by lia;reflexivity.
- rewrite (evaluate_eqn panLang.Skip) in Guard.
eapply (init_storage_frontier before _ tab keys len (table_stride len) raw);try exact Guard;try solve[rewrite Exact;apply aligned_align];try exact Small;try exact Hu;try exact Cu;try assumption;
unfold before,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE,?L,?FLOOKUP_UPDATE;
try reflexivity;try assumption;rewrite N.max_r by lia;rewrite n2w_w2n;reflexivity. }
exact(table_storage_transfer _ _ _ _ End GE Result).
Qed.
End Qz5d0.

Module Qz5d1.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import alignment.
Import Parameters.
Import Qz40a Qz356 Qz72 Qz357 Qz5d0 Qz186 Qz162 Qz4c Qz7f Qz5 Qz3 Qz17 Qz5f Qz189.
Open Scope N_scope.
Definition table_floor_env:=fold_left add_arena_routine(map strlit ["trap_with";"htab_new";"htab_find_leaf";"memcpy";"htab_grow";"htab_new_node";"htab_new_leaf";"memeq";"htab_first_diff";"htab_new_internal";"htab_set"]) allocator_only.
Lemma table_floor_env_sound {F} low:@credit_env(allocated_through low) F table_floor_env.
Proof. exact(fold_property add_arena_routine (@credit_env(allocated_through low) F)
(@extend_credit_env(allocated_through low)(unrelated_heap_floor low)F) _ _ (allocator_heap_floor low)). Qed.
Definition backed_arrays {F}(s:state 64 F)(keys nodes order:word 64) cap:=
aligned 3 keys /\aligned 3 nodes /\aligned 3 order /\allocated_through(w2n order+(cap+1)*8)(globals s).


Lemma table_run_floor {F}(s t:state 64 F) p r low:
arena_check table_floor_env p=true ->mapped s ->allocated_through low(globals s) ->
evaluate(p,s)=(r,t) ->(r=None \/exists v,r=Some(panSem.Return v)) ->allocated_through low(globals t).
Proof.
intros Check M Floor Run [->|(v & ->)];eapply(credit_check_sound _ (unrelated_heap_floor low) _ (table_floor_env_sound low) p Check s t _ M Floor Run);exact Logic.I.
Qed.
End Qz5d1.

Module Qz5d2.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz7e Qz19d Qz2f4 Qz31f Qz320 Qz322 Qz2a3 Qz34e Qz1d Qz1a2 Qz51.
Open Scope N_scope.
Import asm.
Import panLang.
Import Qz34f Qz469 Qz19d Qz1.
Import Qz46a Qz46b Qz2c9 Qz195 Qz191.
Import Qz4d0 Qz4ba Qz194 Qz19b.
Import Qz4d1 Qz4be.
Import Qz3e Qzdb Qz2cd Qz63 Qz64 Qz4d2 Qz5f Qz4b Qza6 Qz51 Qz4d4 Qz4bb Qz7f Qz46 Qza4 Qz17 Qz2c7 Qz3a5 Qz196.
Import Parameters.
Import lemmas.
Import Qz4d5 Qza8 Qzd7.
Import Qz4d Qz4d6 Qz4da Qz4c Qz70 Qz4d9 Qz399 Qz3a8 Qz3a7.
Import Qz4db.
Import Qz4dc.
Import Qz50e Qz1ad Qz3ac Qz199 Qz321 Qz2a0 Qz356 Qz40a Qz2a5 Qz357 Qz72.
Import Qz49 Qz50f Qz390 Qz1b1 Qz71 Qz97 Qza1.
Import Qz248 Qz2c8 Qz1af Qz1c8 Qz510 Qz1b3 Qz3a2 Qz511 Qz4bf.
Import Qz512 Qz513 Qz4d2 Qz2b7 Qz2b8 Qz514 Qz4cf Qz3fb Qz4d0.
Import Qz515 Qz1a3.
Import Qz516.
Import Qz159 Qz8c Qz161 Qz525 Qz5c6 Qz5c9 Qz5cd Qz5bb Qz52c Qz5c5 Qz5ce Qz5c7 Qz186 Qz162 Qz523 Qz526 Qz52b Qz183.
Import alignment.
Import Qz5d1 Qz5d0.
Definition warm_sender:=Call(Some(None,None))(strlit "htab_set")[loc "aa";loc "sender";Const(n2w 1)].
Definition start_warming:=match root_after_stores with Seq _ (DecCall _ _ _ _ (Seq _ (Seq _ cont)))=>cont|_=>panLang.Skip end.
Definition bind_addresses:=match root_after_stores with Seq _ c=>c|_=>panLang.Skip end.












Local Opaque guest_table guestAst evaluate.


Definition initial_warming_mark(p:prog 64):=match p with
|Seq panLang.Skip(Seq (Assign Local _ _) (Seq (While (Cmp Less _ (Const w)) (Seq(Call _ f _) _)) _))=>bool_decide(w=n2w 18)&&bool_decide(f=strlit "htab_set")
|_=>false end.
Definition sender_path:=[seq_second;binding_tail;seq_second;seq_second].
End Qz5d2.

Module Qz5d3.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz7e Qz19d Qz2f4 Qz31f Qz320 Qz322 Qz2a3 Qz34e Qz1d Qz1a2 Qz51.
Open Scope N_scope.
Import asm.
Import panLang.
Import Qz34f Qz469 Qz19d Qz1.
Import Qz46a Qz46b Qz2c9 Qz195 Qz191.
Import Qz4d0 Qz4ba Qz194 Qz19b.
Import Qz4d1 Qz4be.
Import Qz3e Qzdb Qz2cd Qz63 Qz64 Qz4d2 Qz5f Qz4b Qza6 Qz51 Qz4d4 Qz4bb Qz7f Qz46 Qza4 Qz17 Qz2c7 Qz3a5 Qz196.
Import Parameters.
Import lemmas.
Import Qz4d5 Qza8 Qzd7.
Import Qz4d Qz4d6 Qz4da Qz4c Qz70 Qz4d9 Qz399 Qz3a8 Qz3a7.
Import Qz4db.
Import Qz4dc.
Import Qz50e Qz1ad Qz3ac Qz199 Qz321 Qz2a0 Qz356 Qz40a Qz2a5 Qz357 Qz72.
Import Qz49 Qz50f Qz390 Qz1b1 Qz71 Qz97 Qza1.
Import Qz248 Qz2c8 Qz1af Qz1c8 Qz510 Qz1b3 Qz3a2 Qz511 Qz4bf.
Import Qz512 Qz513 Qz4d2 Qz2b7 Qz2b8 Qz514 Qz4cf Qz3fb Qz4d0.
Import Qz515 Qz1a3.
Import Qz516.
Import Qz159 Qz8c Qz161 Qz525 Qz5c6 Qz5c9 Qz5cd Qz5bb Qz52c Qz5c5 Qz5ce Qz5c7 Qz186 Qz162 Qz523 Qz526 Qz52b Qz183.
Import alignment.
Import Qz5d2 Qz2f5 Qz2bf Qz562 Qz179 Qz2.
Local Opaque guest_table guestAst evaluate.
Definition precompile_global:=strlit "precompile_addrs".
Definition setter_family:=member_name (List.map strlit ["htab_set";"htab_find_leaf";"htab_first_diff";"htab_grow";"htab_new_internal";"htab_new_leaf";"htab_new_node";"memcpy";"memeq";"alloc";"trap_with"]).
Example protected_precompiles:forallb(entry_ok precompile_global setter_family)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Definition warm_key(e:exp 64):=Call(Some(None,None))(strlit "htab_set")[loc "aa";e;Const(n2w 1)].
Import Qz5d1.
End Qz5d3.

Module Qz5d4.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz7e Qz19d Qz2f4 Qz31f Qz320 Qz322 Qz2a3 Qz34e Qz1d Qz1a2 Qz51.
Open Scope N_scope.
Import asm.
Import panLang.
Import Qz34f Qz469 Qz19d Qz1.
Import Qz46a Qz46b Qz2c9 Qz195 Qz191.
Import Qz4d0 Qz4ba Qz194 Qz19b.
Import Qz4d1 Qz4be.
Import Qz3e Qzdb Qz2cd Qz63 Qz64 Qz4d2 Qz5f Qz4b Qza6 Qz51 Qz4d4 Qz4bb Qz7f Qz46 Qza4 Qz17 Qz2c7 Qz3a5 Qz196.
Import Parameters.
Import lemmas.
Import Qz4d5 Qza8 Qzd7.
Import Qz4d Qz4d6 Qz4da Qz4c Qz70 Qz4d9 Qz399 Qz3a8 Qz3a7.
Import Qz4db.
Import Qz4dc.
Import Qz50e Qz1ad Qz3ac Qz199 Qz321 Qz2a0 Qz356 Qz40a Qz2a5 Qz357 Qz72.
Import Qz49 Qz50f Qz390 Qz1b1 Qz71 Qz97 Qza1.
Import Qz248 Qz2c8 Qz1af Qz1c8 Qz510 Qz1b3 Qz3a2 Qz511 Qz4bf.
Import Qz512 Qz513 Qz4d2 Qz2b7 Qz2b8 Qz514 Qz4cf Qz3fb Qz4d0.
Import Qz515 Qz1a3.
Import Qz516.
Import Qz159 Qz8c Qz161 Qz525 Qz5c6 Qz5c9 Qz5cd Qz5bb Qz52c Qz5c5 Qz5ce Qz5c7 Qz186 Qz162 Qz523 Qz526 Qz52b Qz183.
Import alignment.
Import Qz5d2 Qz2f5 Qz2bf Qz562 Qz179 Qz2.
Local Opaque guest_table guestAst evaluate.
Import Qz5d3 Qz465 Qz6f.
Definition warm_index:=strlit "i".
Definition precompile_key:=Op asm.Add[Var Global precompile_global;Panop Mul[Var Local warm_index;Const(n2w 20)]]:exp 64.
Definition bump_index:=Assign Local warm_index (increment warm_index (n2w 1)):prog 64.
Definition warm_iteration:=Seq(warm_key precompile_key)bump_index.
Definition warm_guard:=Cmp Less(Var Local warm_index)(Const(n2w 18)):exp 64.
Definition warm_loop:=While warm_guard warm_iteration.
Definition after_precompiles:=match start_warming with Seq _ (Seq _ (Seq _ tail))=>tail|_=>panLang.Skip end.
End Qz5d4.

Module Qz5d5.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qz4b Qz63 Qz5 Qz1.
Open Scope N_scope.
Import panLang.
Import Qz94 Qz49 Qz4a Qz2f9 Qz356 Qz72 Qz17.
Import Qz3.
Import Qz357 Qz3c Qz95 Qz105 Qz77.
Import Qz358 Qz359 Qz7e Qz38b Qz7a Qz30f Qz303 Qz78 Qz304 Qz1d9 Qzc Qz7b.
Local Opaque evaluate.
Import Qz387 Qz8c Qz249.
Import Ast.
Import Qzd7 Qze6 Qz3b6.
Import lemmas.
Import Qz3e.
Import alist.
Import panProps.
Import Qz60 Qz37f Qz386 Qz4d Qz61 Qz2.
Import asm.
Import Qz3b7 Qz7f Qz4c Qze5 Qza4.
Import Qz3b8 Qz3b9.
Import Qz123 Qz1b Qz7 Qz77 Qz31 Qz29f Qz3ae Qz51 Qz33d.
Import Qz64 Qz46.
Import Qzca Qz3bc Qz75 Qz3bb.
Import Parameters.
Import Qz3bd Qz3bf Qz3be Qz3c0 Qz3c1.
Import Qz3c2.
Local Opaque guest_table.
Import Qz3c3 Qz3c4 Qz3c5.
Import Qz3c6.
Local Opaque guest_table.
Import Qz3c7 Qz3c8 Qz37e Qz2a5.
Import Qz3c9 Qz3cc Qz9a.
Import Qz3ce Qz3cd Qz3cf Qz3d0 Qz191 Qz342 Qz33c Qz5f.
Import Qz3d1 Qz42a Qz42d Qz42e.
Import Qz42f Qz430 Qz3f7 Qz427.
Import Qz2f4 Qz431 Qz436 Qz435 Qz400 Qz434 Qz432 Qz1d Qz43a Qz22 Qz437.
Import Qz316 Qz317 Qz318.
Import Qz43b Qz31f Qz31c Qz319 Qz31a.
Import Qz43d Qz43c Qz4cb Qz3a5.
Import Qz5 Qz7e Qz2b7 Qz19d Qz2b8 ProtectedGlobal.
Import string.
Open Scope N_scope.


Import Qz2f5 Qz319.
Import Parameters.
Import Qz31a Qz31b Qz31c Qz31d Qz31e.
Import Qz31f Qz316 Qz317 Qz318 Qz2f4.
Section Observer.
Context {F:Type} (root:prog 64) (start:state 64 F) (lower:N).
Hypothesis Code:code start=guest_table.
Hypothesis Base:base_addr start=n2w sourceBase.
Hypothesis Releases:releases_in_range_from root start lower.
Variable observe:prog 64->bool.
Hypothesis Table:forallb(excluded_entry observe writer_family)(functions guestAst)=true.
Theorem generic_heap_observer:heap_in_range start ->writes_other_heap root=true ->
forall p s,reached root start p s ->observe p=true ->lower<=clock s ->heap_in_range s.
Proof.
intros Init Pure p s Path Mark Low.
assert(Track:(writes_other_heap p=true /\(lower<=clock s ->heap_in_range s)) \/(excludes_site observe writer_family p=true)).
{ clear Mark Low;induction Path.
- left;split;auto.
- pose proof(path_code _ _ Code _ _ Path) as C.
destruct IHPath as [[Safe Range]|Disjoint].
+ destruct(heap_child_class _ _ _ _ H C Safe) as [Child|Writer].
* left;split;[exact Child|exact(ordinary_child root start lower Code Base Releases _ _ _ _ Path (conj Safe Range) H)].
* right;destruct Writer as (f & args & ls & sh & W & _ & Enter & _).
exact(excluded_body observe writer_family Table _ _ _ _ _ _ C Enter (writer_allowed f W)).
+ right;exact(exclusion_step observe writer_family Table _ _ _ _ C H Disjoint). }
destruct Track as [[_ V]|X];[exact(V Low)|].
pose proof(excluded_reach observe writer_family Table p s p s (path_code _ _ Code _ _ Path) X (reached_root _ _));congruence.
Qed.
End Observer.
Definition output_allocation_site (p:prog 64):=match p with
|DecCall k _ f _ _=>bool_decide(k=strlit "out") &&bool_decide(f=strlit "alloc")
|_=>false end.
Example output_allocation_exclusion:forallb(excluded_entry output_allocation_site writer_family)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Example output_init_exclusion:forallb(excluded_entry output_allocation_site init_only)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Theorem source_output_heap {F} (s u:state 64 F) p:mapped s ->base_addr s=n2w sourceBase ->
output_allocation_site p=true ->reached Qz1d.entry_call s p u ->heap_in_range u.
Proof.
intros M Base Mark Path;destruct(reach_first _ _ _ _ Path) as [(<- & <-)|(q & t & Edge & Tail)];[discriminate|].
inversion Edge;subst.
match goal with E:Qz7e.entry_call _ _ _ _ _ _ |- _=>destruct E as (vs & Args & L & _);
unfold lookup_code in L;rewrite(proj1 M),entry_declaration in L;destruct(_ && _)%bool in L;[injection L as <- _ _|discriminate] end.
lazymatch type of Tail with reached _ ?x _ _=>change(reached(Seq first_initializer after_mem_init)x p u) in Tail end.
destruct(reach_first _ _ _ _ Tail) as [(<- & <-)|(q & t & Edge2 & More)];[discriminate|].
inversion Edge2;subst.
- pose proof(excluded_reach output_allocation_site init_only output_init_exclusion first_initializer (set_locals ls(dec_clock s)) p u (proj1 M) eq_refl More);congruence.
- lazymatch goal with Init:evaluate(first_initializer,?st)=(None,?a) |- _=>
pose proof(first_initializer_arenas st a M Base Init) as (hp & fp & sp & (Ptr & _) & Lo & Hi & _ & _ & _ & Align & _);
pose proof(evaluate_invariants _ _ _ _ Init) as (_ & _ & _ & _ & BaseA & _);
assert(InitRange:heap_in_range a) by(exact(ex_intro _ hp(conj Ptr(conj Lo(conj Hi Align)))));
assert(C:code a=guest_table) by(exact(eq_trans(evaluate_code_invariant _ _ _ _ Init)(proj1 M)));
assert(B:base_addr a=n2w sourceBase) by(exact(eq_trans BaseA Base));
assert(Rel:releases_in_range_from after_mem_init a 0) by
(apply(all_release_values_valid after_mem_init a C post_init_marks);intros lower Sites k sh tail inner Visit Low;
exact(reached_heap_observer after_mem_init a lower C B Sites InitRange post_init_heap_frame _ inner Visit eq_refl Low));
exact(generic_heap_observer after_mem_init a 0 C B Rel output_allocation_site output_allocation_exclusion InitRange post_init_heap_frame p u More Mark (N.le_0_l _)) end.
Qed.

Import SourceSemantics.
Import Qz19b Qzdb Qz1a3.
Import HostMemory.
Local Transparent guest_table.
Local Opaque guestAst evaluate.
End Qz5d5.

Module Qz5d6.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz7e Qz19d Qz2f4 Qz31f Qz320 Qz322 Qz2a3 Qz34e Qz1d Qz1a2 Qz51.
Open Scope N_scope.
Import asm.
Import panLang.
Import Qz34f Qz469 Qz19d Qz1.
Import Qz46a Qz46b Qz2c9 Qz195 Qz191.
Import Qz4d0 Qz4ba Qz194 Qz19b.
Import Qz4d1 Qz4be.
Import Qz3e Qzdb Qz2cd Qz63 Qz64 Qz4d2 Qz5f Qz4b Qza6 Qz51 Qz4d4 Qz4bb Qz7f Qz46 Qza4 Qz17 Qz2c7 Qz3a5 Qz196.
Import Parameters.
Import lemmas.
Import Qz4d5 Qza8 Qzd7.
Import Qz4d Qz4d6 Qz4da Qz4c Qz70 Qz4d9 Qz399 Qz3a8 Qz3a7.
Import Qz4db.
Import Qz4dc.
Import Qz50e Qz1ad Qz3ac Qz199 Qz321 Qz2a0 Qz356 Qz40a Qz2a5 Qz357 Qz72.
Import Qz49 Qz50f Qz390 Qz1b1 Qz71 Qz97 Qza1.
Import Qz248 Qz2c8 Qz1af Qz1c8 Qz510 Qz1b3 Qz3a2 Qz511 Qz4bf.
Import Qz512 Qz513 Qz4d2 Qz2b7 Qz2b8 Qz514 Qz4cf Qz3fb Qz4d0.
Import Qz515 Qz1a3.
Import Qz516.
Import Qz159 Qz8c Qz161 Qz525 Qz5c6 Qz5c9 Qz5cd Qz5bb Qz52c Qz5c5 Qz5ce Qz5c7 Qz186 Qz162 Qz523 Qz526 Qz52b Qz183.
Import alignment.
Import Qz5d2 Qz2f5 Qz2bf Qz562 Qz179 Qz2.
Local Opaque guest_table guestAst evaluate.
Local Opaque guest_table guestAst evaluate.
Import Qz4 Qz431 Qz1ce Qz5d3 Qz5d2.
Fixpoint init_spine(mark:prog 64->bool)(allow:funname->bool)(n:nat)(p:prog 64):bool:=
match n with O=>true|S k=>match p with Seq a b=>negb(mark p) &&excludes_site mark allow a &&init_spine mark allow k b|_=>false end end.
Lemma skipped_init_spine {F} mark allow n p (s:state 64 F) q t:
forallb(excluded_entry mark allow)(functions guestAst)=true ->code s=guest_table ->
init_spine mark allow n p=true ->mark q=true ->reached p s q t ->
exists u,evaluate(fst(split_sequence n p),s)=(None,u) /\reached(snd(split_sequence n p))u q t.
Proof.
intros Closed;revert p s;induction n as[|n IH];intros p s C Checked Mark Visit.
- exists s;split;[rewrite evaluate_eqn;reflexivity|exact Visit].
- destruct p;cbn [init_spine] in Checked;try discriminate Checked.
apply andb_true_iff in Checked as(Pair & Next);apply andb_true_iff in Pair as(Off & Left).
destruct(reach_first _ _ _ _ Visit) as[(<- & <-)|(r & v & Edge & More)];[rewrite Mark in Off;discriminate|].
inversion Edge;subst.
+ pose proof(excluded_reach _ _ Closed _ _ _ _ C Left More);congruence.
+ lazymatch goal with E:evaluate(p1,s)=(None,?mid) |- _=>pose proof E as First;destruct(IH _ mid (eq_trans(evaluate_code_invariant _ _ _ _ E) C) Next Mark More) as(u & Bind & Path) end.
cbn [split_sequence];lazymatch type of Bind with evaluate(fst(split_sequence _ ?tail),_)=_=>destruct(split_sequence n tail) as[a b] eqn:Parts in * end;cbn [fst snd] in *;exists u;split;[|exact Path].
rewrite evaluate_eqn;cbn [evaluate_body];rewrite fix_clock_evaluate,First;exact Bind.
Qed.
Definition fork_startup:=member_name startup_helpers.
Definition post_fork:=snd(split_sequence 14 main_body).
Definition after_fork_routine(f:funname):=negb(bool_decide(f=strlit "main")||bool_decide(f=strlit "fork_init")).
Example fork_site_checked:
forallb(excluded_entry initial_warming_mark fork_startup)(functions guestAst)=true /\init_spine initial_warming_mark fork_startup 14 main_body=true /\
forallb(entry_ok precompile_global after_fork_routine)(functions guestAst)=true /\keeps_key precompile_global after_fork_routine post_fork=true.
Proof. vm_compute;repeat split;reflexivity. Qed.


Import Qz437.
End Qz5d6.

Module Qz5d7.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz7e Qz19d Qz2f4 Qz31f Qz320 Qz322 Qz2a3 Qz34e Qz1d Qz1a2 Qz51.
Open Scope N_scope.
Import asm.
Import panLang.
Import Qz34f Qz469 Qz19d Qz1.
Import Qz46a Qz46b Qz2c9 Qz195 Qz191.
Import Qz4d0 Qz4ba Qz194 Qz19b.
Import Qz4d1 Qz4be.
Import Qz3e Qzdb Qz2cd Qz63 Qz64 Qz4d2 Qz5f Qz4b Qza6 Qz51 Qz4d4 Qz4bb Qz7f Qz46 Qza4 Qz17 Qz2c7 Qz3a5 Qz196.
Import Parameters.
Import lemmas.
Import Qz4d5 Qza8 Qzd7.
Import Qz4d Qz4d6 Qz4da Qz4c Qz70 Qz4d9 Qz399 Qz3a8 Qz3a7.
Import Qz4db.
Import Qz4dc.
Import Qz50e Qz1ad Qz3ac Qz199 Qz321 Qz2a0 Qz356 Qz40a Qz2a5 Qz357 Qz72.
Import Qz49 Qz50f Qz390 Qz1b1 Qz71 Qz97 Qza1.
Import Qz248 Qz2c8 Qz1af Qz1c8 Qz510 Qz1b3 Qz3a2 Qz511 Qz4bf.
Import Qz512 Qz513 Qz4d2 Qz2b7 Qz2b8 Qz514 Qz4cf Qz3fb Qz4d0.
Import Qz515 Qz1a3.
Import Qz516.
Import Qz159 Qz8c Qz161 Qz525 Qz5c6 Qz5c9 Qz5cd Qz5bb Qz52c Qz5c5 Qz5ce Qz5c7 Qz186 Qz162 Qz523 Qz526 Qz52b Qz183.
Import alignment.
Import Qz5d2 Qz2f5 Qz2bf Qz562 Qz179 Qz2.
Local Opaque guest_table guestAst evaluate.
Import Qz4 Qz131 Qz5d3 Qz5d6 Qz400 Qz40a Qz357 ProtectedGlobal Qz356 Qz523.
Definition fork_code:=function_body guestFn_fork_init.
Definition fork_prefix:=fst(split_sequence 2 fork_code).
Definition array_install:=Call(Some(Some(Global,precompile_global),None))(strlit "alloc")[Panop Mul[Const(n2w 18);Const(n2w 20)]]:prog 64.
Definition fork_suffix:=snd(split_sequence 3 fork_code).
Definition fork_floor_env:=fold_left add_arena_routine (map strlit ["bswap64";"st_be32";"st_be64";"addr_from_words"]) fill_credit_table.
Lemma fork_floor_sound {F} low:@credit_env(allocated_through low) F fork_floor_env.
Proof. exact(fold_property add_arena_routine (@credit_env(allocated_through low) F)
(@extend_credit_env(allocated_through low)(unrelated_heap_floor low)F) _ _ (helper_heap_floor low)). Qed.
Example fork_effects:arena_check fork_floor_env fork_prefix=true /\arena_check fork_floor_env fork_suffix=true /\keeps_key precompile_global after_fork_routine fork_suffix=true /\falls_through fork_prefix=true /\snd(split_sequence 2 fork_code)=Seq array_install fork_suffix.
Proof. vm_compute;repeat split;reflexivity. Qed.
Definition precompiles_allocated {F}(s:state 64 F):=exists base,FLOOKUP(globals s)precompile_global=Some(ValWord base) /\allocated_through(w2n base+360)(globals s).
Theorem fork_allocates_precompiles {F}(s t:state 64 F) ret:mapped s ->allocated_through 0(globals s) ->
evaluate(fork_code,s)=(Some(panSem.Return ret),t) ->precompiles_allocated t.
Proof.
intros M Floor Run;rewrite(split_sequence_evaluate 2 fork_code s) in Run;change(evaluate(Seq fork_prefix(snd(split_sequence 2 fork_code)),s)=(Some(panSem.Return ret),t)) in Run.
destruct fork_effects as(P & Suf & Safe & Flow & Shape);rewrite Shape in Run.
destruct(returning_sequence _ _ _ _ _ Flow Run) as(u & Before & Rest).
destruct(returning_sequence array_install fork_suffix u t ret eq_refl Rest) as(v & Alloc & Tail).
destruct(credit_check_sound _ (unrelated_heap_floor 0) _ (fork_floor_sound 0) _ P s u None M Floor Before Logic.I) as(base & Hp & _ & Limit).
assert(Mu:mapped u) by exact(mapped_preserved _ _ _ _ Before M).
assert(A:evaluate(allocate_global_bytes precompile_global 360,u)=(None,v)).
{ rewrite evaluate_eqn in Alloc|-*;exact Alloc. }
destruct(allocate_global_layout u v precompile_global 360 base (proj1 Mu) Hp Limit ltac:(reflexivity) A) as(Room & End & _ & G).
assert(Ptr:FLOOKUP(globals v)precompile_global=Some(ValWord base)) by(rewrite G,FLOOKUP_UPDATE;reflexivity).
assert(FloorV:allocated_through(w2n base+360)(globals v)).
{ exists(heap_next base(n2w 360));split;[rewrite G,!FLOOKUP_UPDATE;reflexivity|auto]. }
assert(Mv:mapped v) by exact(mapped_preserved _ _ _ _ Alloc Mu).
exists base;split;[rewrite(run_keeps_key _ _ (proj1(proj2(proj2 fork_site_checked)))(fork_suffix,v) (proj1 Mv) Safe _ _ Tail);exact Ptr|].
exact(credit_check_sound _ (unrelated_heap_floor _) _ (fork_floor_sound _) _ Suf v t _ Mv FloorV Tail Logic.I).
Qed.
End Qz5d7.

Module Qz5d8.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz7e Qz19d Qz2f4 Qz31f Qz320 Qz322 Qz2a3 Qz34e Qz1d Qz1a2 Qz51.
Open Scope N_scope.
Import asm.
Import panLang.
Import Qz34f Qz469 Qz19d Qz1.
Import Qz46a Qz46b Qz2c9 Qz195 Qz191.
Import Qz4d0 Qz4ba Qz194 Qz19b.
Import Qz4d1 Qz4be.
Import Qz3e Qzdb Qz2cd Qz63 Qz64 Qz4d2 Qz5f Qz4b Qza6 Qz51 Qz4d4 Qz4bb Qz7f Qz46 Qza4 Qz17 Qz2c7 Qz3a5 Qz196.
Import Parameters.
Import lemmas.
Import Qz4d5 Qza8 Qzd7.
Import Qz4d Qz4d6 Qz4da Qz4c Qz70 Qz4d9 Qz399 Qz3a8 Qz3a7.
Import Qz4db.
Import Qz4dc.
Import Qz50e Qz1ad Qz3ac Qz199 Qz321 Qz2a0 Qz356 Qz40a Qz2a5 Qz357 Qz72.
Import Qz49 Qz50f Qz390 Qz1b1 Qz71 Qz97 Qza1.
Import Qz248 Qz2c8 Qz1af Qz1c8 Qz510 Qz1b3 Qz3a2 Qz511 Qz4bf.
Import Qz512 Qz513 Qz4d2 Qz2b7 Qz2b8 Qz514 Qz4cf Qz3fb Qz4d0.
Import Qz515 Qz1a3.
Import Qz516.
Import Qz159 Qz8c Qz161 Qz525 Qz5c6 Qz5c9 Qz5cd Qz5bb Qz52c Qz5c5 Qz5ce Qz5c7 Qz186 Qz162 Qz523 Qz526 Qz52b Qz183.
Import alignment.
Import Qz5d2 Qz2f5 Qz2bf Qz562 Qz179 Qz2.
Local Opaque guest_table guestAst evaluate.
Import Qz4 Qz131 Qz5d3 Qz5d6 Qz400 Qz40a Qz357 ProtectedGlobal Qz356 Qz523.
Import Qz5d7 Qz434 Qz433 Qz8.
Definition before_fork_calls:=fst(split_sequence 12 following_initializers).
Definition fork_call:prog 64:=Call(Some(None,None))(strlit "fork_init")[].
Example fork_call_position:snd(split_sequence 12 following_initializers)=Seq fork_call panLang.Skip /\arena_check checkpoint_env before_fork_calls=true.
Proof. split;vm_compute;reflexivity. Qed.
Theorem startup_allocates_precompiles {F}(s t:state 64 F):mapped s ->base_addr s=n2w sourceBase ->evaluate(startup_prefix,s)=(None,t) ->precompiles_allocated t.
Proof.
intros M Base Run;change(evaluate(Seq first_initializer following_initializers,s)=(None,t)) in Run.
rewrite evaluate_eqn in Run;cbn [evaluate_body] in Run;rewrite fix_clock_evaluate in Run;destruct(evaluate(first_initializer,s)) as[[stop|]u] eqn:First in Run;[discriminate|].
pose proof(first_initializer_arenas s u M Base First) as Init;pose proof(mapped_preserved _ _ _ _ First M) as Mu.
rewrite(split_sequence_evaluate 12 following_initializers u) in Run;change(evaluate(Seq before_fork_calls(Seq fork_call panLang.Skip),u)=(None,t)) in Run.
rewrite evaluate_eqn in Run;cbn [evaluate_body] in Run;rewrite fix_clock_evaluate in Run;destruct(evaluate(before_fork_calls,u)) as[[stop|]v] eqn:Initializers in Run;[discriminate|].
destruct(arena_check_sound checkpoint_env checkpoint_env_sound _ (proj2 fork_call_position) u v None Mu Init Initializers Logic.I) as(hp & fp & sp & Ptr & Ord).
pose proof(mapped_preserved _ _ _ _ Initializers Mu) as Mv.
rewrite evaluate_eqn in Run;cbn [evaluate_body] in Run;rewrite fix_clock_evaluate in Run;destruct(evaluate(fork_call,v)) as[[stop|]z] eqn:Fork in Run;[discriminate|].
rewrite evaluate_eqn in Run;injection Run as <-.
destruct(ordinary_call_exit _ _ _ _ _ Fork Logic.I) as(vs & p & ls & rt & ret & mid & A & L & Body & _ & ->).
assert(Fn:FLOOKUP guest_table(strlit "fork_init")=Some([], (fork_code,One))) by(vm_compute;reflexivity).
pose proof(mapped_body v _ _ _ _ _ _ _ _ (proj1 Mv) Fn L) as ->.
change(precompiles_allocated mid);apply(fork_allocates_precompiles (set_locals ls(dec_clock v)) mid ret Mv);[|exact Body].
exists hp;split;[exact(proj1 Ptr)|change(0<=w2n hp<=scratchStart);unfold ordered_arenas in Ord;lia].
Qed.
End Qz5d8.

Module Qz5d9.
Import Base Classical.
Import words.
Import list.
Import extra.
Import finite_map alist.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz7e Qz2b7 Qz19d Qz2b8 ProtectedGlobal.
Import string.
Open Scope N_scope.


Import Qz2f5 Qz319.
Import Qz31a Qz31b Qz31f Qz43b Qz31c.
Section Property.
Variable property:option(panSem.v 64)->Prop.
Definition pointer_property {F}(s:state 64 F):=property(FLOOKUP(globals s)(strlit "heap_ptr")).
Definition pointer_post {F} lower (p:prog 64)(s:state 64 F):=forall r t,evaluate(p,s)=(r,t) ->
heap_resumes r ->lower<=clock t ->pointer_property s ->pointer_property t.
Definition pointer_children {F} lower p (s:state 64 F):=forall q u,child_run p s q u ->pointer_post lower q u.
Lemma same_pointer_property {F} (s t:state 64 F):FLOOKUP(globals t)(strlit "heap_ptr")=FLOOKUP(globals s)(strlit "heap_ptr") ->
pointer_property s ->pointer_property t.
Proof. unfold pointer_property;intros ->;trivial. Qed.
Lemma pointer_destination {F} kind k v (s:state 64 F):destination_ok(strlit "heap_ptr")(Some(kind,k))=true ->
pointer_property s ->pointer_property(set_kvar kind k v s).
Proof.
destruct kind;[exact(fun _ H=>H)|];cbn [destination_ok];intro Ne;apply bool_decide_spec in Ne.
apply same_pointer_property;cbn [set_kvar set_global set_globals globals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence.
Qed.
Local Opaque evaluate guest_table pointer_property.
Theorem pointer_call_post {F} lower kind f args (s:state 64 F):
writes_other_heap(Call kind f args)=true ->pointer_children lower (Call kind f args)s ->
pointer_post lower (Call kind f args)s.
Proof.
intros Q Children r t E Ok Lower Range;rewrite evaluate_eqn in E;cbn [evaluate_body] in E.
destruct(OPT_MMAP _ _) as [vs|] eqn:A;[|injection E as <- <-;contradiction].
destruct(lookup_code _ _ _) as [[b [ls sh]]|] eqn:L;[|injection E as <- <-;contradiction].
destruct(clock s=?0) eqn:C;[injection E as <- <-;contradiction|apply N.eqb_neq in C];rewrite fix_clock_evaluate in E.
assert(Entry:entry_call s f args b ls sh) by(exists vs;auto).
destruct(evaluate(b,_)) as [o u] eqn:Body.
pose proof(Children _ _ (called_run kind _ _ _ _ _ _ Entry) o u Body) as Child.
destruct o as [[| | | |v|tag ex|event]|];try solve[injection E as <- <-;contradiction].
- destruct(negb _) in E;[injection E as <- <-;contradiction|].
destruct kind as [[[[k key]|] h]|];try solve[injection E as <- <-;exact(Child I Lower Range)].
destruct(is_valid_value _ _ _ _) in E;injection E as <- <-;[|contradiction].
apply pointer_destination;[unfold writes_other_heap in Q;change((true && (destination_ok (strlit "heap_ptr")(Some(k,key)) && match h with Some(_,(_,b0))=>writes_other_heap b0|None=>true end))%bool=true) in Q;apply andb_true_iff in Q as [_ Rest];apply andb_true_iff in Rest;tauto|].
destruct k;exact(Child I Lower Range).
- destruct kind as [[dst [[label [binding handler]]|]]|];try solve[injection E as <- <-;exact(Child I Lower Range)].
destruct(bool_decide(tag=label)) eqn:Tag;[apply bool_decide_spec in Tag;subst label|injection E as <- <-;exact(Child I Lower Range)].
destruct(FLOOKUP(eshapes s)tag) as [shape|] eqn:Sh;[|injection E as <- <-;contradiction].
destruct(_ && _)%bool eqn:H in E;[|injection E as <- <-;contradiction].
apply andb_true_iff in H as [T V];apply bool_decide_spec in T.
refine(Children _ _ (handler_run _ _ _ _ _ _ _ _ _ _ _ _ _ Entry Body Sh T V) _ _ E Ok Lower _).
apply(Child I);[|exact Range];pose proof(evaluate_clock _ _ _ _ E) as Bound;change(clock t<=clock u) in Bound;lia.
Qed.
Theorem pointer_binding_post {F} lower key shape f args q (s:state 64 F):
pointer_children lower (DecCall key shape f args q)s ->pointer_post lower (DecCall key shape f args q)s.
Proof.
intros Children r t E Ok Lower Range;rewrite evaluate_eqn in E;cbn [evaluate_body] in E.
destruct(OPT_MMAP _ _) as [vs|] eqn:A;[|injection E as <- <-;contradiction].
destruct(lookup_code _ _ _) as [[b [ls sh]]|] eqn:L;[|injection E as <- <-;contradiction].
destruct(clock s=?0) eqn:C;[injection E as <- <-;contradiction|apply N.eqb_neq in C];rewrite fix_clock_evaluate in E.
assert(Entry:entry_call s f args b ls sh) by(exists vs;auto).
destruct(evaluate(b,_)) as [o u] eqn:Body.
pose proof(Children _ _ (bound_run key shape _ _ q _ _ _ _ Entry) o u Body) as Child.
destruct o as [[| | | |v|tag ex|event]|];try solve[injection E as <- <-;contradiction|injection E as <- <-;exact(Child I Lower Range)].
destruct(_ && _)%bool eqn:H;[|injection E as <- <-;contradiction].
apply andb_true_iff in H as [S T];apply bool_decide_spec in S,T.
destruct(evaluate(q,_)) as [res z] eqn:Tail;injection E as <- <-.
refine(Children _ _ (continuation_run _ _ _ _ _ _ _ _ _ _ _ Entry Body S T) _ _ Tail Ok Lower _).
apply(Child I);[|exact Range];pose proof(evaluate_clock _ _ _ _ Tail) as Bound;change(clock z<=clock u) in Bound.
change(lower<=clock z) in Lower;lia.
Qed.
Local Opaque guest_table evaluate.
Lemma elementary_pointer_post {F} lower p (s:state 64 F):
code s=guest_table ->keeps_key(strlit "heap_ptr")(fun _=>false)p=true ->pointer_post lower p s.
Proof. intros C Q r t E _ _;apply same_pointer_property;exact(run_keeps_key _ _ (no_callees_checked _) (p,s) C Q _ _ E). Qed.
Theorem pointer_step_post {F} lower p (s:state 64 F):
code s=guest_table ->writes_other_heap p=true ->pointer_children lower p s ->pointer_post lower p s.
Proof.
intros C Q Children;destruct p;try solve[apply elementary_pointer_post;[exact C|exact Q]|apply pointer_call_post;assumption|apply pointer_binding_post;exact Children].
all:intros r t E Ok Low Range;rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite ?fix_clock_evaluate in E.
- destruct(eval s e) as [val|] eqn:V;[|injection E as <- <-;contradiction].
destruct(bool_decide _) eqn:Sh;[apply bool_decide_spec in Sh|injection E as <- <-;contradiction].
destruct(evaluate(p,_)) as [res u] eqn:B;injection E as <- <-.
exact(Children _ _ (dec_run _ _ _ _ _ _ V Sh) _ _ B Ok Low Range).
- destruct(evaluate(p1,s)) as [[x|] u] eqn:B.
+ injection E as <- <-;exact(Children _ _ (seq_left_run p1 p2 s) _ _ B Ok Low Range).
+ refine(Children _ _ (seq_right_run _ _ _ _ B) _ _ E Ok Low _).
pose proof(evaluate_clock _ _ _ _ E);exact(Children _ _ (seq_left_run p1 p2 s) _ _ B I ltac:(lia) Range).
- destruct(eval s e) as [[[w]| | ]|] eqn:G;try solve[injection E as <- <-;contradiction].
pose proof(branch_run _ p1 p2 _ _ G) as Edge;destruct(negb _);exact(Children _ _ Edge _ _ E Ok Low Range).
- destruct(eval s e) as [[[w]| | ]|] eqn:G;try solve[injection E as <- <-;contradiction].
destruct(negb _) eqn:Z;[|injection E as <- <-;exact Range];apply Bool.negb_true_iff in Z.
assert(Nz:w<>n2w 0) by (intro Eq;apply (proj2(bool_decide_spec _)) in Eq;congruence).
destruct(clock s=?0) eqn:K;[injection E as <- <-;contradiction|apply N.eqb_neq in K].
destruct(evaluate(p,dec_clock s)) as [exit u] eqn:B;pose proof(Children _ _ (while_body_run _ _ _ _ G Nz K) exit u B) as Body.
destruct exit as [[| | | |v|tag ex|event]|];try solve[injection E as <- <-;contradiction|injection E as <- <-;exact(Body I Low Range)].
all: refine(Children _ _ (while_next_run _ _ _ _ _ _ G Nz K B ltac:(auto)) _ _ E Ok Low _);
pose proof(evaluate_clock _ _ _ _ E);apply Body;[exact I|lia|exact Range].
Qed.

End Property.
End Qz5d9.

Module Qz5da.
Import Base Classical.
Import words.
Import list.
Import extra.
Import finite_map alist.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz7e Qz2b7 Qz19d Qz2b8 ProtectedGlobal.
Import string.
Open Scope N_scope.


Import Qz2f5 Qz319.
Import Parameters.
Import Qz31a Qz31b Qz31c Qz31d Qz31e.
Import Qz31f Qz316 Qz317 Qz318 Qz2f4.
Definition heap_observer (p:prog 64):=match p with
|DecCall k _ f _ _=>bool_decide(f=strlit "heap_mark") || bool_decide(f=strlit "heap_release") ||
(bool_decide(k=strlit "mark") &&bool_decide(f=strlit "scratch_mark")) ||
(bool_decide(k=strlit "is_empty") &&bool_decide(f=strlit "memeq"))
|Call _ f _=>bool_decide(f=strlit "heap_release")
|_=>false end.
Definition writer_family f:=existsb(fun x=>bool_decide(f=x))(strlit "trap_with"::heap_writers).
Example observer_table:forallb(excluded_entry heap_observer writer_family)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma writer_allowed f:List.In f heap_writers ->writer_family f=true.
Proof. intro In;unfold writer_family;apply existsb_exists;exists f;split;[right;exact In|apply bool_decide_spec;reflexivity]. Qed.
Local Opaque evaluate guest_table.
Import Qz5d9.
Section ReachProperty.
Context {F:Type}(root:prog 64)(start:state 64 F)(lower:N)(property:option(panSem.v 64)->Prop).
Hypothesis Code:code start=guest_table.
Hypothesis ApplyWriter:forall p s q u,reached root start p s ->enters_heap_writer p s q u ->pointer_post property lower q u.
Theorem pointer_run_post x:reached root start (fst x)(snd x) ->writes_other_heap(fst x)=true ->pointer_post property lower(fst x)(snd x).
Proof.
induction x as [[p s] IH] using(well_founded_induction eval_lt_wf);cbn [fst snd].
intros Site Normal;pose proof(path_code _ _ Code _ _ Site) as CurrentCode;apply(pointer_step_post property lower p s CurrentCode Normal).
intros q u Edge;destruct(heap_child_class p s q u Edge CurrentCode Normal) as [Safe|W].
- exact(IH(q,u)(child_decreases _ _ _ _ Edge)(reached_child _ _ _ _ _ _ Site Edge) Safe).
- exact(ApplyWriter _ _ _ _ Site W).
Qed.
Let Valid p (s:state 64 F):=writes_other_heap p=true /\(lower<=clock s ->pointer_property property s).
Variable observer:prog 64->bool.
Hypothesis Table:forallb(excluded_entry observer writer_family)(functions guestAst)=true.
Let Closed p:=excludes_site observer writer_family p=true.
Lemma pointer_earlier_post p s q u:reached root start p s ->writes_other_heap p=true ->child_run p s q u ->
pointer_post property lower q u.
Proof.
intros Site Pure Edge;destruct(heap_child_class p s q u Edge (path_code _ _ Code _ _ Site) Pure) as [Safe|Writer].
- exact(pointer_run_post (q,u) (reached_child _ _ _ _ _ _ Site Edge) Safe).
- exact(ApplyWriter p s q u Site Writer).
Qed.
Lemma pointer_child p s q u:reached root start p s ->Valid p s ->child_run p s q u ->
(lower<=clock u ->pointer_property property u).
Proof.
intros Site (Safe & Range) Edge Low;specialize(Range (N.le_trans _ _ _ Low (child_clock_bound _ _ _ _ Edge))).
destruct Edge;try exact Range.
- exact(pointer_earlier_post _ _ _ _ Site Safe (seq_left_run _ _ _) _ _ H I Low Range).
- exact(pointer_earlier_post _ _ _ _ Site Safe (while_body_run _ _ _ _ H H0 H1) _ _ H2 ltac:(destruct H3 as [->| ->];exact I) Low Range).
- exact(pointer_earlier_post _ _ _ _ Site Safe (called_run _ _ _ _ _ _ _ H) _ _ H0 I Low Range).
- exact(pointer_earlier_post _ _ _ _ Site Safe (bound_run _ _ _ _ _ _ _ _ _ H) _ _ H0 I Low Range).
Qed.
Theorem reached_pointer_property:pointer_property property start ->writes_other_heap root=true ->
forall p s,reached root start p s ->observer p=true ->lower<=clock s ->pointer_property property s.
Proof.
intros Init Pure p s Path Mark Low.
assert(Track:Valid p s \/Closed p).
{ clear Mark Low;induction Path.
- left;split;auto.
- pose proof(path_code _ _ Code _ _ Path) as C.
destruct IHPath as [[Safe Range]|Disjoint].
+ destruct(heap_child_class _ _ _ _ H C Safe) as [Child|Writer].
* left;split;[exact Child|exact(pointer_child _ _ _ _ Path (conj Safe Range) H)].
* right;destruct Writer as (f & args & ls & sh & W & _ & Enter & _).
exact(excluded_body observer writer_family Table _ _ _ _ _ _ C Enter (writer_allowed f W)).
+ right;exact(exclusion_step observer writer_family Table _ _ _ _ C H Disjoint). }
destruct Track as [[_ V]|X];[exact(V Low)|].
pose proof(excluded_reach observer writer_family Table p s p s (path_code _ _ Code _ _ Path) X (reached_root _ _));congruence.
Qed.
End ReachProperty.
End Qz5da.

Module Qz5db.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Ast.
Import Qz5 Qz3 Qz1 Qz5f.
Open Scope N_scope.

Import Qz1ad Qz4b Qz2f6 Qz2f9 Qz318 Qz317 Qz316 Qz7e.
Local Opaque evaluate guest_table.
Import Qz319 Qz5d9 Qz31d Qz31a Qz40a.
Definition above_floor low (value:option(panSem.v 64)):=exists hp,value=Some(ValWord hp) /\low<=w2n hp<=w2n heap_limit.
Lemma release_above_floor {F} low (s t:state 64 F) w v:has_word s(strlit "m")w ->
low<=w2n w<=w2n heap_limit ->evaluate(function_body guestFn_heap_release,s)=(Some(panSem.Return v),t) ->pointer_property(above_floor low) t.
Proof.
intros W B R;unfold function_body in R;cbn [guestFn_heap_release body] in R.
rewrite evaluate_eqn in R;cbn [evaluate_body] in R;rewrite fix_clock_evaluate in R.
rewrite (evaluate_eqn (Assign _ _ _)) in R;cbn [evaluate_body eval lookup_kvar] in R;unfold has_word in W;rewrite W in R.
destruct(is_valid_value _ _ _ _) in R;[|discriminate R];rewrite evaluate_eqn in R;cbn [evaluate_body eval] in R.
destruct(_<=?_) in R;[injection R as _ <-|discriminate R].
exists w;split;[cbn [globals empty_locals set_locals set_kvar set_global set_globals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence|exact B].
Qed.
Lemma exception_above_floor {F} low (s t:state 64 F) f ps p rt tag v:
List.In f heap_writers ->FLOOKUP guest_table f=Some(ps,(p,rt)) ->code s=guest_table ->pointer_property(above_floor low) s ->
evaluate(p,s)=(Some(Exception tag v),t) ->pointer_property(above_floor low) t.
Proof.
intros In Decl C (hp & Ptr & Range) E;pose proof writer_exceptions_checked as T.
assert(Member:List.In f arena_functions) by(cbv [heap_writers arena_functions List.map List.In] in *;tauto).
apply forallb_forall with(x:=f) in T;[|exact Member];unfold exception_fields in T;rewrite Decl in T.
apply forallb_forall with(x:=strlit "heap_ptr") in T;[|left;reflexivity].
exists hp;split;[rewrite(before_exception_sound _ _ _ T s t tag v C E);exact Ptr|exact Range].
Qed.
Lemma writer_above_floor {F} low lower f args b ls sh (s:state 64 F):
List.In f heap_writers ->f<>strlit "mem_init" ->lookup_code guest_table f args=Some(b,(ls,sh)) ->code s=guest_table ->
(lower<=clock s ->f=strlit "heap_release" ->forall w,FLOOKUP ls(strlit "m")=Some(ValWord w) ->low<=w2n w<=w2n heap_limit) ->
pointer_post(above_floor low) lower b(set_locals ls s).
Proof.
intros In Init Lookup C Marks r t E Ok Threshold Range;pose proof Lookup as L;unfold lookup_code in L.
destruct(FLOOKUP guest_table f) as [[ps [body rt]]|] eqn:D;[|discriminate].
destruct(_ && _)%bool in L;[injection L as <- _ _|discriminate].
pose proof(writer_exit_sound body false (writer_exits f ps body rt In D) _ _ _ E) as Exits.
destruct r as [[| | | |v|tag val|ev]|];try contradiction;try discriminate Exits.
- cbn [heap_writers List.map List.In] in In;destruct In as [<-|[<-|[<-|[]]]];[contradiction| |].
+ assert(A:FLOOKUP guest_table(strlit "alloc")=Some([(strlit "n",One)],(function_body guestFn_alloc,One))) by(vm_compute;reflexivity).
destruct(unary_entry_value _ _ _ _ _ _ _ _ A Lookup) as (n & _ & Arg & ->).
destruct(heap_alloc_return (set_locals ls s) t n v C Arg E) as (hp & P & Room & Fit & _ & _ & G).
destruct Range as (w & Ptr & Below & Upper);rewrite P in Ptr;injection Ptr as ->.
exists(heap_next w n);split;[rewrite G,FLOOKUP_UPDATE;reflexivity|specialize(Room Upper);lia].
+ destruct(unary_entry_value _ _ _ _ _ _ _ _ heap_release_entry Lookup) as (w & _ & W & ->).
refine(release_above_floor low (set_locals ls s) t w v W (Marks _ eq_refl w W) E).
pose proof(evaluate_clock _ _ _ _ E) as Bound;change(clock t<=clock s) in Bound;lia.
- exact(exception_above_floor low (set_locals ls s)t f ps body rt tag val In D C Range E).
Qed.
End Qz5db.

Module Qz5dc.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz7e Qz19d Qz1.
Open Scope N_scope.
Import Qz315.
Import Qz3e.
Import Qz1ad Qz316 Qz317 Qz1d.
Import Qz318 Qz319 Qz2b8.
Import Qz31c Qz5db Qz5d9 Qz5da Qz31d Qz31f Qz43b Qz2f4 Qz5f.
Import Parameters.
Import Qz31a Qz2f9 Qz4b.
Section Floor.
Context {F:Type} (root:prog 64) (start:state 64 F) (low:N).
Definition saved_floor_from lower:=forall p s args b ls sh w,
reached root start p s ->heap_release_call p args ->lower<=clock s ->
Qz7e.entry_call s(strlit "heap_release")args b ls sh ->
has_word(set_locals ls(dec_clock s))(strlit "m")w ->low<=w2n w<=w2n heap_limit.
Definition captured_floor_from lower:=forall k sh tail s,
reached root start(DecCall k sh(strlit "heap_mark")[] tail)s ->lower<=clock s ->pointer_property(above_floor low)s.
Lemma saved_floor_follows_capture lower:code start=guest_table ->check_marks [] root=true ->
captured_floor_from(lower+1) ->saved_floor_from lower.
Proof.
intros C Check Capt p s args b ls sh w Path Release Le Entry Word.
assert(Old:captured_before root start(clock s)(ValWord w)).
{ destruct p;cbn [heap_release_call] in Release;try contradiction;destruct Release as [-> ->].
- eapply reached_release_argument;eassumption.
- eapply reached_bound_release_argument;eassumption. }
destruct Old as(st & k & mark_shape & tail & Earlier & Before & Ptr).
destruct(Capt _ _ _ _ Earlier ltac:(lia)) as(hp & P & Bounds).
rewrite P in Ptr;injection Ptr as ->;exact Bounds.
Qed.
Theorem all_saved_floors:
code start=guest_table ->check_marks [] root=true ->
(forall lower,saved_floor_from lower ->captured_floor_from lower) ->
saved_floor_from 0.
Proof.
intros C Check Propagate.
assert(R:forall fuel lower,clock start<lower+fuel ->saved_floor_from lower).
{ induction fuel as [fuel IH] using (well_founded_induction N.lt_wf_0).
intros lower Bound;destruct(N.eq_dec fuel 0) as [->|Pos].
- intros p s args b ls sh w Site Rel Le;pose proof(path_clock_bound _ _ _ _ Site);lia.
- apply(saved_floor_follows_capture lower C Check);apply Propagate.
apply(IH (fuel-1) ltac:(lia) (lower+1));lia. }
apply(R (clock start+1) 0);lia.
Qed.
Hypothesis Code:code start=guest_table.
Hypothesis NoInit:forall p s args,reached root start p s ->calls_here p(strlit "mem_init")args ->False.
Lemma reachable_floor_writer lower (Saved:saved_floor_from lower) p s q u:
reached root start p s ->enters_heap_writer p s q u ->pointer_post(above_floor low) lower q u.
Proof.
intros Site (f & args & ls & sh & In & Here & (vs & Args & L & Clock) & ->).
pose proof(path_code _ _ Code _ _ Site) as C;pose proof L as Lookup;rewrite C in Lookup.
refine(writer_above_floor low lower f vs q ls sh (dec_clock s) In _ Lookup C _).
- intros ->;exact(NoInit p s args Site Here).
- intros Low -> w M;refine(Saved p s args q ls sh w Site _ _ _ M).
+ destruct p;exact Here.
+ change(lower<=clock s-1) in Low;lia.
+ exists vs;auto.
Qed.
Theorem runtime_heap_floor observer:
forallb(excluded_entry observer writer_family)(functions guestAst)=true ->
check_marks [] root=true ->writes_other_heap root=true ->pointer_property(above_floor low)start ->
forall p s,reached root start p s ->observer p=true ->pointer_property(above_floor low)s.
Proof.
intros Table Marks Pure Init.
assert(Saved:saved_floor_from 0).
{ apply(all_saved_floors Code Marks);intros lower Old k sh tail s Site Bound.
exact(reached_pointer_property root start lower (above_floor low) Code (reachable_floor_writer lower Old)
heap_observer observer_table Init Pure _ _ Site ltac:(reflexivity) Bound). }
intros p s Site Mark;exact(reached_pointer_property root start 0 (above_floor low) Code
(reachable_floor_writer 0 Saved) observer Table Init Pure p s Site Mark (N.le_0_l _)).
Qed.
End Floor.
End Qz5dc.

Module Qz5dd.
Import Base Classical.
Import words.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz7e Qz19d Qz31f Qz2f4 Qz31c Qz316 Qz317 Qz318 Qz31a Qz31b Qz5da Qz5dc Qz5d9 Qz5db Qz319 Qz4d1 Qz5d6 Qza Qz5d2 Qz2f5.
Import string.
Open Scope N_scope.
Definition output_body:=match post_fork with DecCall _ _ _ _ b=>b|_=>panLang.Skip end.
Definition address_mark(p:prog 64):=match p with DecCall k _ f _ _=>bool_decide(k=strlit "aa") &&bool_decide(f=strlit "htab_new")|_=>false end.
Definition mem_init_mark:=invokes_name(strlit "mem_init").
Example output_floor_checks:
post_fork=DecCall(strlit "out")One(strlit "alloc")[Const(n2w 256)]output_body /\
forallb(excluded_entry mem_init_mark after_fork_routine)(functions guestAst)=true /\
excludes_site mem_init_mark after_fork_routine output_body=true /\
check_marks [] output_body=true /\writes_other_heap output_body=true /\
forallb(excluded_entry address_mark writer_family)(functions guestAst)=true /\
forallb(excluded_entry address_mark fork_startup)(functions guestAst)=true /\
init_spine address_mark fork_startup 14 Qz4.main_body=true /\
address_mark bind_addresses=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem address_constructor_floor {F} low (u s:state 64 F):
code u=guest_table ->pointer_property(above_floor low)u ->
reached output_body u bind_addresses s ->pointer_property(above_floor low)s.
Proof.
destruct output_floor_checks as(_ & Closed & Ex & Marks & Pure & Table & _ & _ & Site).
intros C Init Path;refine(runtime_heap_floor output_body u low C _ address_mark Table Marks Pure Init _ _ Path Site).
intros p st args At Here;pose proof(excluded_reach _ _ Closed _ _ _ _ C Ex At) as Absent.
destruct p;cbn [calls_here] in Here;try contradiction;destruct Here as[-> _];discriminate Absent.
Qed.
End Qz5dd.

Module Qz5de.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz7e Qz19d Qz2f4 Qz31f Qz320 Qz322 Qz2a3 Qz34e Qz1d Qz1a2 Qz51.
Open Scope N_scope.
Import asm.
Import panLang.
Import Qz34f Qz469 Qz19d Qz1.
Import Qz46a Qz46b Qz2c9 Qz195 Qz191.
Import Qz4d0 Qz4ba Qz194 Qz19b.
Import Qz4d1 Qz4be.
Import Qz3e Qzdb Qz2cd Qz63 Qz64 Qz4d2 Qz5f Qz4b Qza6 Qz51 Qz4d4 Qz4bb Qz7f Qz46 Qza4 Qz17 Qz2c7 Qz3a5 Qz196.
Import Parameters.
Import lemmas.
Import Qz4d5 Qza8 Qzd7.
Import Qz4d Qz4d6 Qz4da Qz4c Qz70 Qz4d9 Qz399 Qz3a8 Qz3a7.
Import Qz4db.
Import Qz4dc.
Import Qz50e Qz1ad Qz3ac Qz199 Qz321 Qz2a0 Qz356 Qz40a Qz2a5 Qz357 Qz72.
Import Qz49 Qz50f Qz390 Qz1b1 Qz71 Qz97 Qza1.
Import Qz248 Qz2c8 Qz1af Qz1c8 Qz510 Qz1b3 Qz3a2 Qz511 Qz4bf.
Import Qz512 Qz513 Qz4d2 Qz2b7 Qz2b8 Qz514 Qz4cf Qz3fb Qz4d0.
Import Qz515 Qz1a3.
Import Qz516.
Import Qz159 Qz8c Qz161 Qz525 Qz5c6 Qz5c9 Qz5cd Qz5bb Qz52c Qz5c5 Qz5ce Qz5c7 Qz186 Qz162 Qz523 Qz526 Qz52b Qz183.
Import alignment.
Import Qz5d2 Qz2f5 Qz2bf Qz562 Qz179 Qz2.
Local Opaque guest_table guestAst evaluate.
Import Qz4 Qz131 Qz5d3 Qz5d6 Qz400 Qz40a Qz357 ProtectedGlobal Qz356.
Import Qz5d7 Qz434 Qz433 Qz8.
Import Qz5d8 Qz5dd Qz5dc Qz5db Qz5d9 Qz5da Qz43b Qz319 Qz2f4 Qz437.
Import Qz2f9 Qz523 Qz2ff Qz431.
Local Opaque post_fork output_body bind_addresses.
Lemma output_growth {F}(s t:state 64 F) body ls rt ret low:
code s=guest_table ->allocated_through low(globals s) ->
Qz7e.entry_call s(strlit "alloc")[Const(n2w 256)] body ls rt ->
evaluate(body,set_locals ls(dec_clock s))=(Some(panSem.Return ret),t) ->
allocated_through(low+256)(globals t).
Proof.
intros C (hp & P & L & H) (vs & Args & Lookup & _) E;cbn [extra.OPT_MMAP eval] in Args;injection Args as <-.
rewrite C in Lookup;destruct(unary_entry_value _ _ _ _ _ _ _ _ alloc_lookup_fields Lookup) as(n & Ns & Word & ->).
injection Ns as Eq;subst n.
destruct(heap_alloc_return (set_locals ls(dec_clock s)) t _ ret C Word E) as(p & B & Room & Fit & _ & _ & G).
change(FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord p)) in B;rewrite P in B;injection B as <-.
specialize(Room H);change(w2n hp+256<=w2n(heap_next hp(n2w 256))) in Room.
eexists;split;[rewrite G,FLOOKUP_UPDATE;reflexivity|lia].
Qed.
Lemma post_fork_address_floor {F}(s t:state 64 F) low:
code s=guest_table ->allocated_through low(globals s) ->reached post_fork s bind_addresses t ->
allocated_through(low+256)(globals t).
Proof.
intros C Floor Path;destruct output_floor_checks as(Shape & _ & _ & _ & _ & Table & _ & _ & Mark).
rewrite Shape in Path;destruct(reach_first _ _ _ _ Path) as[(Bad & _)|(q & u & Edge & More)].
- assert(Off:address_mark(DecCall(strlit "out")One(strlit "alloc")[Const(n2w 256)]output_body)=false) by reflexivity;congruence.
- inversion Edge;subst.
+ lazymatch goal with E:Qz7e.entry_call _ _ _ _ _ _ |- _=>
pose proof(excluded_body address_mark writer_family Table _ _ _ _ _ _ C E ltac:(reflexivity)) as Ex end.
pose proof(excluded_reach _ _ Table q (set_locals ls(dec_clock s)) _ _ C Ex More);congruence.
+ lazymatch goal with B:evaluate(_,_)=(Some(panSem.Return _),?z), E:Qz7e.entry_call _ _ _ _ _ _ |- _=>
pose proof(output_growth s z _ _ _ _ low C Floor E B) as Grow;
lazymatch type of More with reached _ ?st _ _=>refine(address_constructor_floor (low+256) st t (eq_trans(evaluate_code_invariant _ _ _ _ B) C) Grow More) end end.
Qed.
Theorem main_address_allocation {F}(s t:state 64 F):
mapped s ->base_addr s=n2w sourceBase ->reached main_body s bind_addresses t ->
exists base,FLOOKUP(globals t)precompile_global=Some(ValWord base) /\allocated_through(w2n base+360+256)(globals t).
Proof.
intros M Base Visit;destruct output_floor_checks as(_ & _ & _ & _ & _ & _ & Table & Spine & Mark).
destruct(skipped_init_spine _ _ 14 main_body s bind_addresses t Table (proj1 M) Spine Mark Visit) as(u & E & Path).
destruct(startup_allocates_precompiles s u M Base E) as(base & Ptr & Floor).
pose proof(eq_trans(evaluate_code_invariant _ _ _ _ E)(proj1 M)) as C.
destruct fork_site_checked as(_ & _ & Safe & Post);exists base;split.
- rewrite(proj2(reached_keeps_key _ _ Safe _ _ _ _ C Post Path));exact Ptr.
- exact(post_fork_address_floor u t _ C Floor Path).
Qed.
Theorem source_address_allocation {F}(start t:state 64 F):mapped start ->base_addr start=n2w sourceBase ->
reached Qz1d.entry_call start bind_addresses t ->
exists base,FLOOKUP(globals t)precompile_global=Some(ValWord base) /\allocated_through(w2n base+360+256)(globals t).
Proof.
intros M Base Path;pose proof(proj1 M) as C;destruct(reach_first _ _ _ _ Path) as[(Bad & _)|(b & main & Edge & More)];[discriminate Bad|].
inversion Edge;subst.
lazymatch goal with E:Qz7e.entry_call _ _ _ _ _ _ |- _=>destruct E as(vs & Args & L & _);unfold lookup_code in L;rewrite C,entry_declaration in L;destruct(_ && _)%bool in L;[injection L as <- _ _|discriminate L] end.
exact(main_address_allocation (set_locals ls(dec_clock start)) t M Base More).
Qed.
End Qz5de.

Module Qz5df.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz7e Qz19d Qz2f4 Qz31f Qz320 Qz322 Qz2a3 Qz34e Qz1d Qz1a2 Qz51.
Open Scope N_scope.
Import asm.
Import panLang.
Import Qz34f Qz469 Qz19d Qz1.
Import Qz46a Qz46b Qz2c9 Qz195 Qz191.
Import Qz4d0 Qz4ba Qz194 Qz19b.
Import Qz4d1 Qz4be.
Import Qz3e Qzdb Qz2cd Qz63 Qz64 Qz4d2 Qz5f Qz4b Qza6 Qz51 Qz4d4 Qz4bb Qz7f Qz46 Qza4 Qz17 Qz2c7 Qz3a5 Qz196.
Import Parameters.
Import lemmas.
Import Qz4d5 Qza8 Qzd7.
Import Qz4d Qz4d6 Qz4da Qz4c Qz70 Qz4d9 Qz399 Qz3a8 Qz3a7.
Import Qz4db.
Import Qz4dc.
Import Qz50e Qz1ad Qz3ac Qz199 Qz321 Qz2a0 Qz356 Qz40a Qz2a5 Qz357 Qz72.
Import Qz49 Qz50f Qz390 Qz1b1 Qz71 Qz97 Qza1.
Import Qz248 Qz2c8 Qz1af Qz1c8 Qz510 Qz1b3 Qz3a2 Qz511 Qz4bf.
Import Qz512 Qz513 Qz4d2 Qz2b7 Qz2b8 Qz514 Qz4cf Qz3fb Qz4d0.
Import Qz515 Qz1a3.
Import Qz516.
Import Qz159 Qz8c Qz161 Qz525 Qz5c6 Qz5c9 Qz5cd Qz5bb Qz52c Qz5c5 Qz5ce Qz5c7 Qz186 Qz162 Qz523 Qz526 Qz52b Qz183.
Import alignment.
Import Qz5d2 Qz2f5 Qz2bf Qz562 Qz179 Qz2.
Local Opaque guest_table guestAst evaluate.
Import Qz5d3 Qz465 Qz6f.
Import Qz5d4.
Import Qz5c6 Qz5cd.
Definition access_guard:=match after_precompiles with Seq _ (Seq (While g _) _)=>g|_=>Const(n2w 0) end.
Definition access_iteration:=match after_precompiles with Seq _ (Seq (While _ body) _)=>body|_=>panLang.Skip end.
Definition access_key:=match access_iteration with Seq (Call _ _ [_;e;_]) _=>e|_=>Const(n2w 0) end.
Definition access_loop:=While access_guard access_iteration.
Definition after_addresses:=match after_precompiles with Seq _ (Seq _ tail)=>tail|_=>panLang.Skip end.


Import Qz5d1.
Definition access_table {F}(s:state 64 F) tab cap keys nodes order pos next:=
ready_routed_table s tab keys nodes order 20 24 cap pos next /\backed_arrays s keys nodes order cap /\2<=cap /\0<w2n next<=cap+1 /\w2n pos<=cap /\w2n next=2*w2n pos /\exists half,cap=2*half.
Definition access_layout {F}(s:state 64 F) tab:=exists cap keys nodes order pos next,
access_table s tab cap keys nodes order pos next.


Local Opaque guest_table guestAst evaluate.
End Qz5df.

Module Qz5e0.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz7e Qz19d Qz2f4 Qz31f Qz320 Qz322 Qz2a3 Qz34e Qz1d Qz1a2 Qz51.
Open Scope N_scope.
Import asm.
Import panLang.
Import Qz34f Qz469 Qz19d Qz1.
Import Qz46a Qz46b Qz2c9 Qz195 Qz191.
Import Qz4d0 Qz4ba Qz194 Qz19b.
Import Qz4d1 Qz4be.
Import Qz3e Qzdb Qz2cd Qz63 Qz64 Qz4d2 Qz5f Qz4b Qza6 Qz51 Qz4d4 Qz4bb Qz7f Qz46 Qza4 Qz17 Qz2c7 Qz3a5 Qz196.
Import Parameters.
Import lemmas.
Import Qz4d5 Qza8 Qzd7.
Import Qz4d Qz4d6 Qz4da Qz4c Qz70 Qz4d9 Qz399 Qz3a8 Qz3a7.
Import Qz4db.
Import Qz4dc.
Import Qz50e Qz1ad Qz3ac Qz199 Qz321 Qz2a0 Qz356 Qz40a Qz2a5 Qz357 Qz72.
Import Qz49 Qz50f Qz390 Qz1b1 Qz71 Qz97 Qza1.
Import Qz248 Qz2c8 Qz1af Qz1c8 Qz510 Qz1b3 Qz3a2 Qz511 Qz4bf.
Import Qz512 Qz513 Qz4d2 Qz2b7 Qz2b8 Qz514 Qz4cf Qz3fb Qz4d0.
Import Qz515 Qz1a3.
Import Qz516.
Import Qz159 Qz8c Qz161 Qz525 Qz5c6 Qz5c9 Qz5cd Qz5bb Qz52c Qz5c5 Qz5ce Qz5c7 Qz186 Qz162 Qz523 Qz526 Qz52b Qz183.
Import alignment.
Import Qz5d2 Qz2f5 Qz2bf Qz562 Qz179 Qz2.
Local Opaque guest_table guestAst evaluate.
Import Qz4 Qz131 Qz5d3 Qz5d6 Qz400 Qz40a Qz357 ProtectedGlobal Qz356.
Import Qz5d7 Qz434 Qz433 Qz8.
Import Qz5d8 Qz5dd Qz5dc Qz5db Qz5d9 Qz5da Qz43b Qz319 Qz2f4 Qz437.
Import Qz2f9 Qz523 Qz2ff.
Import Qz5de Qz16d.
Local Opaque guest_table guestAst evaluate.
Import Qz5d4 Qz5df Qz5d7 Qz5dc Qz5d9 Qz5da Qz316 Qz318 Qz31a Qz31b Qz31c Qz317 Qz1ce Qz40a.
Definition address_binding_tail:=Seq panLang.Skip(Seq warm_sender start_warming).
Definition address_insert_mark(p:prog 64):=match p with
|Call _ f [Var Local k;panLang.Load _ _;Const _]=>bool_decide(f=strlit "htab_set")&&bool_decide(k=strlit "aa")
|_=>false end.
Import Qz5d1.
Definition table_after_header:=match function_body guestFn_htab_new with DecCall _ _ _ _ q=>q|_=>panLang.Skip end.
Example table_floor_checks:arena_check table_floor_env table_after_header=true /\
function_body guestFn_htab_new=DecCall(strlit "t") One(strlit "alloc")[Const(n2w 88)]table_after_header /\
check_marks [] address_binding_tail=true /\writes_other_heap address_binding_tail=true /\
excludes_site mem_init_mark after_fork_routine address_binding_tail=true /\
forallb(excluded_entry address_insert_mark writer_family)(functions guestAst)=true /\address_insert_mark(warm_key access_key)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.






Lemma address_header_floor {F}(s t:state 64 F) tab ret:mapped s ->heap_ptr_at s tab ->w2n tab<=w2n heap_limit ->
evaluate(function_body guestFn_htab_new,s)=(Some(panSem.Return ret),t) ->allocated_through(w2n tab+88)(globals t).
Proof.
intros M Hp Lim Run;destruct table_floor_checks as(Checked & Shape & _);rewrite Shape in Run.
destruct(returned_bind_state _ _ _ _ _ _ _ _ Run) as(vs & pc & ls & sh & val & z & fin & Args & Lookup & Body & Tail & ->).
cbn [extra.OPT_MMAP eval] in Args;injection Args as <-.
rewrite(proj1 M) in Lookup;destruct(unary_entry_value _ _ _ _ _ _ _ _ alloc_lookup_fields Lookup) as(n & Ns & Word & ->);injection Ns as Eq;subst n.
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st) in Body end.
destruct(heap_alloc_return en z (n2w 88) val (proj1 M) Word Body) as(p & Ptr & Room & Fit & _ & _ & Gl).
change(heap_ptr_at s p) in Ptr;unfold heap_ptr_at in Hp,Ptr;rewrite Hp in Ptr;injection Ptr as <-.
specialize(Room Lim);change(w2n tab+88<=w2n(heap_next tab(n2w 88))) in Room.
assert(Floor:allocated_through(w2n tab+88)(globals z)).
{ exists(heap_next tab(n2w 88));split;[rewrite Gl,FLOOKUP_UPDATE;reflexivity|lia]. }
lazymatch type of Tail with evaluate(_,?st)=_=>exact(credit_check_sound _ (unrelated_heap_floor _) _ (table_floor_env_sound _) _ Checked st fin _ (mapped_preserved _ _ _ _ Body M) Floor Tail Logic.I) end.
Qed.
End Qz5e0.

Module Qz5e1.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qz4b Qz63 Qz5 Qz1.
Open Scope N_scope.
Import panLang.
Import Qz94 Qz49 Qz4a Qz2f9 Qz356 Qz72 Qz17.
Import Qz3.
Import Qz357 Qz3c Qz95 Qz105 Qz77.
Import Qz358 Qz359 Qz7e Qz38b Qz7a Qz30f Qz303 Qz78 Qz304 Qz1d9 Qzc Qz7b.
Local Opaque evaluate.
Import Qz387 Qz8c Qz249.
Import Ast.
Import Qzd7 Qze6 Qz3b6.
Import lemmas.
Import Qz3e.
Import alist.
Import panProps.
Import Qz60 Qz37f Qz386 Qz4d Qz61 Qz2.
Import asm.
Import Qz3b7 Qz7f Qz4c Qze5 Qza4.
Import Qz3b8 Qz3b9.
Import Qz123 Qz1b Qz7 Qz77 Qz31 Qz29f Qz3ae Qz51 Qz33d.
Import Qz64 Qz46.
Import Qzca Qz3bc Qz75 Qz3bb.
Import Parameters.
Import Qz3bd Qz3bf Qz3be Qz3c0 Qz3c1.
Import Qz3c2.
Local Opaque guest_table.
Import Qz3c3 Qz3c4 Qz3c5.
Import Qz3c6.
Local Opaque guest_table.
Import Qz3c7 ProtectedGlobal Qz3c8 Qz37e Qz2a5.
Import Qz3c9 Qz3cc Qz9a.
Import Qz3ce Qz3cd Qz3cf Qz3d0 Qz191 Qz342 Qz33c Qz5f.
Import Qz3d1 Qz42a Qz42d Qz42e.
Import Qz42f Qz430 Qz3f7 Qz427.
Import alignment.
Import Qz423 Qz425 Qz39b Qz3fa Qz408.
Import HostMemory.
Import SourceSemantics.
Import Qz40c Qz412 Qz411 Qz407 Qz328.
Definition disjoint_intervals (p:word64)(size:N)(q:word64)(len:N):Prop:=
w2n p+size<=w2n q \/w2n q+len<=w2n p.
Definition after_workspace (st pad p:word64):Prop:=
w2n st+200<=w2n p /\w2n pad+136<=w2n p.
Theorem populated_branch_input {F} (s:state 64 F) node hp st pad:
let child:=slot_at(memory s)node in let len:=length_at(memory s)node in
let value:=theWord(memory s(node+n2w 160)%w) in let vlen:=theWord(memory s(node+n2w 168)%w) in
let ptr:=byte_align value in
mapped s ->sourceBase<=w2n node ->aligned 3 node ->w2n node+176<=w2n hp ->w2n hp<=w2n heap_limit ->
aligned 3 st ->aligned 3 pad ->after_workspace st pad node ->memory s node=panSem.Word(n2w 3) ->
w2n vlen<=heapEnd ->
((n2w 0<+vlen)%w=true ->memaddrs s ptr /\w2n ptr+8<=w2n hp /\after_workspace st pad ptr /\disjoint_intervals ptr 8 node 176) ->
(forall i,i<16 ->child i<>n2w 0 ->w2n(child i)+32<=w2n hp /\after_workspace st pad(child i) /\disjoint_intervals(child i)32 node 176) ->
(forall i,i<16 ->needs_digest(child i)(tag_at(memory s)node i)(len i) ->
ordinaryDomain(child i+n2w 16)%w /\w2n(len i)<=heapEnd /\
(forall j,j<16 ->child j<>n2w 0 ->child i=child j \/disjoint_intervals(child i)32(child j)32) /\
((n2w 0<+vlen)%w=true ->disjoint_intervals ptr 8 (child i)32)) ->
branch_input s node hp st pad.
Proof.
intros child len value vlen ptr (_ & D) Base Al Room Lim As Ap Ws Kind VL Value Children Digest.
pose proof(w2n_lt hp) as Bound;destruct Ws as (St & Pad).
assert(A:forall i,i<=168 ->w2n(node+n2w i)%w=w2n node+i) by(intros;apply frame_slot_offset;lia).
assert(Addr:forall i,i<=168 ->i mod 8=0 ->ordinaryDomain(node+n2w i)%w).
{ intros i I Mod;apply heap_word_access;try(rewrite A by lia);try(change(w2n heap_limit) with scratchStart in Lim;lia).
apply aligned_iff;rewrite A by lia;apply aligned_iff in Al;change(w2n node mod 8=0) in Al;change((w2n node+i)mod 8=0);lia. }
set(tag:=tag_at(memory s)node).
set(frame:=saved_branch_cells(memory s)node child tag value vlen).
set(low:=fun a=>branch_metadata node child tag a \/branch_value_sources node value vlen a).
assert(Cases:forall a,low a ->(w2n node+32<=w2n a<=w2n node+168) \/
(exists i,i<16 /\child i<>n2w 0 /\w2n(child i)<=w2n a<=w2n(child i)+16) \/
((n2w 0<+vlen)%w=true /\a=ptr)).
{ intros a [(i & I & [->|[Non [->|[_ ->]]]])|[[<-|[<-|[]]]|[Pos ->]]].
- left;unfold slot_address;rewrite A by lia;lia.
- right;left;exists i;repeat split;auto;lia.
- right;left;exists i;destruct(Children i I Non) as (CS & _);rewrite frame_slot_offset by lia;repeat split;auto;lia.
- left;rewrite A by lia;lia.
- left;rewrite A by lia;lia.
- auto. }
assert(Protected:forall a,low a -> w2n a+8<=w2n hp /\after_workspace st pad a /\
(w2n a<w2n node \/w2n node+32<=w2n a)).
{ intros a Live;destruct(Cases a Live) as [Within|[(i & I & Non & CR)|(Pos & ->)]].
- unfold after_workspace;repeat split;lia.
- destruct(Children i I Non) as (CS & (S & P) & Apart);unfold disjoint_intervals in Apart;unfold after_workspace;repeat split;lia.
- destruct(Value Pos) as (_ & VS & (S & P) & Apart);unfold disjoint_intervals in Apart;unfold after_workspace;repeat split;lia. }
assert(Safe:forall a,cells frame a ->(w2n a<w2n node \/w2n node+32<=w2n a) /\after_workspace st pad a).
{ intros a [M|[V|High]];[specialize(Protected a(or_introl M))|specialize(Protected a(or_intror V))|];unfold after_workspace in *;intuition lia. }
unfold branch_input;fold child tag len value vlen frame.
split;[exact Kind|split;[rewrite D;apply Addr;lia|split;[rewrite D;apply Addr;lia|]]].
split;[intros Pos;exact(proj1(Value Pos))|split;[exact VL|split;[intros a R;exact(proj1(Protected a R))|]]].
split;[intro H;specialize(Safe _ H);rewrite A in Safe by lia;lia|].
split;[intro H;specialize(Safe _ H);rewrite A in Safe by lia;lia|].
split;[intros i I;unfold slot_address;apply Addr;lia|split;[exact As|split;[exact Ap|split;[lia|split;[lia|]]]]].
split;[intros a H [X Y];destruct(Safe _ H) as (_ & S & P);lia|split;[intros a H [X Y];destruct(Safe _ H) as (_ & S & P);lia|]].
intros i I Need;destruct(Digest i I Need) as (Dom & Size & Distinct & ValueApart).
destruct(Children i I (proj1 Need)) as (CS & _ & Apart);unfold disjoint_intervals in Apart.
split;[exact Dom|split;[change heapEnd with 33806089704 in Size;change(dimword 64) with 18446744073709551616;lia|]].
set(a:=(child i+n2w 24)%w);assert(Loc:w2n a=w2n(child i)+24) by(unfold a;apply frame_slot_offset;lia).
intros [M|[V|High]];[pose proof(Cases a(or_introl M)) as R|pose proof(Cases a(or_intror V)) as R|lia];
destruct R as [Own|[(j & J & Non & Site)|(Pos & Eq)]];try lia;
first [destruct(Distinct j J Non) as [E|Disj];[rewrite E in Loc;lia|unfold disjoint_intervals in Disj;lia]|
specialize(ValueApart Pos);unfold disjoint_intervals in ValueApart;subst a;rewrite <-Eq in ValueApart;lia].
Qed.
End Qz5e1.

Module Qz5e2.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qz4b Qz63 Qz5 Qz1.
Open Scope N_scope.
Import panLang.
Import Qz94 Qz49 Qz4a Qz2f9 Qz356 Qz72 Qz17.
Import Qz3.
Import Qz357 Qz3c Qz95 Qz105 Qz77.
Import Qz358 Qz359 Qz7e Qz38b Qz7a Qz30f Qz303 Qz78 Qz304 Qz1d9 Qzc Qz7b.
Local Opaque evaluate.
Import Qz387 Qz8c Qz249.
Import Ast.
Import Qzd7 Qze6 Qz3b6.
Import lemmas.
Import Qz3e.
Import alist.
Import panProps.
Import Qz60 Qz37f Qz386 Qz4d Qz61 Qz2.
Import asm.
Import Qz3b7 Qz7f Qz4c Qze5 Qza4.
Import Qz3b8 Qz3b9.
Import Qz123 Qz1b Qz7 Qz77 Qz31 Qz29f Qz3ae Qz51 Qz33d.
Import Qz64 Qz46.
Import Qzca Qz3bc Qz75 Qz3bb.
Import Parameters.
Import Qz3bd Qz3bf Qz3be Qz3c0 Qz3c1.
Import Qz3c2.
Local Opaque guest_table.
Import Qz3c3 Qz3c4 Qz3c5.
Import Qz3c6.
Local Opaque guest_table.
Import Qz3c7 ProtectedGlobal Qz3c8 Qz37e Qz2a5.
Import Qz3c9 Qz3cc Qz9a.
Import Qz3ce Qz3cd Qz3cf Qz3d0 Qz191 Qz342 Qz33c Qz5f.
Import Qz3d1 Qz42a Qz42d Qz42e.
Import Qz42f Qz430 Qz3f7 Qz427.
Import Qz2f4 Qz431 Qz436 Qz435 Qz400 Qz434 Qz432 Qz1d Qz43a Qz22 Qz437.
Definition early_calls f:=List.existsb(fun k=>bool_decide(f=k))(map strlit ["mem_init";"sha256_init";"keccak_init";"alloc";"trap_with"]).
Definition trie_scratch_mark (p:prog 64):=match p with
|DecCall k _ f _ _=>bool_decide(k=strlit "mark") && bool_decide(f=strlit "scratch_mark") || bool_decide(k=strlit "nd") && bool_decide(f=strlit "alloc")
|Dec k _ _ _=>bool_decide(k=strlit "k")
|If (Cmp _ (Var Local k) _) _ _=>bool_decide(k=strlit "found")
|_=>false end.
Example early_trie_exclusion:forallb(excluded_entry trie_scratch_mark early_calls)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma skip_early_call {F} a b (s dest:state 64 F) p:
code s=guest_table ->excludes_site trie_scratch_mark early_calls a=true ->trie_scratch_mark p=true ->
reached(Seq a b)s p dest ->exists u,evaluate(a,s)=(None,u) /\reached b u p dest.
Proof.
intros C Early Mark Visit;destruct(reach_first _ _ _ _ Visit) as [(<- & <-)|(q & t & Edge & Tail)];[discriminate|].
inversion Edge;subst.
- pose proof(excluded_reach _ _ early_trie_exclusion _ _ _ _ C Early Tail);congruence.
- eauto.
Qed.
Theorem source_trie_workspace {F} (s u:state 64 F) p:mapped s ->base_addr s=n2w sourceBase ->
trie_scratch_mark p=true ->reached Qz1d.entry_call s p u ->
keccak_scratch_layout u sponge_state_address sponge_pad_address sponge_frontier.
Proof.
intros M Base Mark Path;destruct(reach_first _ _ _ _ Path) as [(<- & <-)|(q & t & Edge & Tail)];[discriminate|].
inversion Edge;subst.
match goal with E:Qz7e.entry_call _ _ _ _ _ _ |- _=>destruct E as (vs & Args & L & _);
unfold lookup_code in L;rewrite(proj1 M),entry_declaration in L;destruct(_ && _)%bool in L;[injection L as <- _ _|discriminate] end.
lazymatch type of Tail with reached _ ?x _ _=>change(reached(function_body guestFn_main)x p u) in Tail end.
rewrite main_scratch_prefix in Tail.
lazymatch type of Tail with reached _ ?x _ _=>set(entry:=x) in Tail end.
assert(C:code entry=guest_table) by exact(proj1 M).
destruct(skip_early_call first_initializer _ entry u p C eq_refl Mark Tail) as (a & Mem & T1).
pose proof(evaluate_code_invariant _ _ _ _ Mem) as Ca;rewrite C in Ca.
destruct(skip_early_call sha_start _ a u p Ca eq_refl Mark T1) as (b & Sha & T2).
pose proof(evaluate_code_invariant _ _ _ _ Sha) as Cb;rewrite Ca in Cb.
destruct(skip_early_call sponge_start _ b u p Cb eq_refl Mark T2) as (c & Sponge & T3).
exact(fixed_runtime_scratch_layout entry a b c M Base Mem Sha Sponge p u T3).
Qed.
Import Qz3f6 Qz2ff Qz3f2.


Import SourceSemantics.
Import Qz5e1.
Local Transparent guest_table.
Local Opaque guestAst.
End Qz5e2.

Module Qz5e3.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qz4b Qz63 Qz5 Qz1.
Open Scope N_scope.
Import panLang.
Import Qz94 Qz49 Qz4a Qz2f9 Qz356 Qz72 Qz17.
Import Qz3.
Import Qz357 Qz3c Qz95 Qz105 Qz77.
Import Qz358 Qz359 Qz7e Qz38b Qz7a Qz30f Qz303 Qz78 Qz304 Qz1d9 Qzc Qz7b.
Local Opaque evaluate.
Import Qz387 Qz8c Qz249.
Import Ast.
Import Qzd7 Qze6 Qz3b6.
Import lemmas.
Import Qz3e.
Import alist.
Import panProps.
Import Qz60 Qz37f Qz386 Qz4d Qz61 Qz2.
Import asm.
Import Qz3b7 Qz7f Qz4c Qze5 Qza4.
Import Qz3b8 Qz3b9.
Import Qz123 Qz1b Qz7 Qz77 Qz31 Qz29f Qz3ae Qz51 Qz33d.
Import Qz64 Qz46.
Import Qzca Qz3bc Qz75 Qz3bb.
Import Parameters.
Import Qz3bd Qz3bf Qz3be Qz3c0 Qz3c1.
Import Qz3c2.
Local Opaque guest_table.
Import Qz3c3 Qz3c4 Qz3c5.
Import Qz3c6.
Local Opaque guest_table.
Import Qz3c7 Qz3c8 Qz37e Qz2a5.
Import Qz3c9 Qz3cc Qz9a.
Import Qz3ce Qz3cd Qz3cf Qz3d0 Qz191 Qz342 Qz33c Qz5f.
Import Qz3d1 Qz42a Qz42d Qz42e.
Import Qz42f Qz430 Qz3f7 Qz427.
Import Qz2f4 Qz431 Qz436 Qz435 Qz400 Qz434 Qz432 Qz1d Qz43a Qz22 Qz437.
Import Qz316 Qz317 Qz318.
Import Qz43b Qz31f Qz31c Qz319 Qz31a.
Import Qz43d Qz43c Qz4cb Qz3a5.
Import Qz5 Qz7e Qz2b7 Qz19d Qz2b8 ProtectedGlobal.
Import string.
Open Scope N_scope.


Import Qz2f5 Qz319.
Import Parameters.
Import Qz31a Qz31b Qz31c Qz31d Qz31e.
Import Qz31f Qz316 Qz317 Qz318 Qz2f4.
Import Qz1a3 Qz162 Qz4b Qz5d4 Qz5d5 Qz5e0 Qz5dd Qz5df Qz5d3.
Import alignment.
Import Qz5e2 Qz436 Qz435 Qz43a Qz400.
Section InitializedHeap.
Variable observe:prog 64->bool.
Hypothesis writers:forallb(excluded_entry observe writer_family)(functions guestAst)=true.
Hypothesis initializers:forallb(excluded_entry observe init_only)(functions guestAst)=true.
Hypothesis first:excludes_site observe init_only first_initializer=true.
Hypothesis root_off:observe Qz1d.entry_call=false.
Hypothesis body_off:observe(Seq first_initializer after_mem_init)=false.
Theorem source_selected_heap {F} (s u:state 64 F) p:mapped s ->base_addr s=n2w sourceBase ->
observe p=true ->reached Qz1d.entry_call s p u ->heap_in_range u.
Proof.
intros M Base Mark Path;destruct(reach_first _ _ _ _ Path) as [(<- & <-)|(q & t & Edge & Tail)];[congruence|].
inversion Edge;subst.
match goal with E:Qz7e.entry_call _ _ _ _ _ _ |- _=>destruct E as (vs & Args & L & _);
unfold lookup_code in L;rewrite(proj1 M),entry_declaration in L;destruct(_ && _)%bool in L;[injection L as <- _ _|discriminate] end.
lazymatch type of Tail with reached _ ?x _ _=>change(reached(Seq first_initializer after_mem_init)x p u) in Tail end.
destruct(reach_first _ _ _ _ Tail) as [(<- & <-)|(q & t & Edge2 & More)];[congruence|].
inversion Edge2;subst.
- pose proof(excluded_reach observe init_only initializers first_initializer (set_locals ls(dec_clock s)) p u (proj1 M) first More);congruence.
- lazymatch goal with Init:evaluate(first_initializer,?st)=(None,?a) |- _=>
pose proof(first_initializer_arenas st a M Base Init) as (hp & fp & sp & (Ptr & _) & Lo & Hi & _ & _ & _ & Align & _);
pose proof(evaluate_invariants _ _ _ _ Init) as (_ & _ & _ & _ & BaseA & _);
assert(InitRange:heap_in_range a) by(exact(ex_intro _ hp(conj Ptr(conj Lo(conj Hi Align)))));
assert(C:code a=guest_table) by(exact(eq_trans(evaluate_code_invariant _ _ _ _ Init)(proj1 M)));
assert(B:base_addr a=n2w sourceBase) by(exact(eq_trans BaseA Base));
assert(Rel:releases_in_range_from after_mem_init a 0) by
(apply(all_release_values_valid after_mem_init a C post_init_marks);intros lower Sites k sh tail inner Visit Low;
exact(reached_heap_observer after_mem_init a lower C B Sites InitRange post_init_heap_frame _ inner Visit eq_refl Low));
exact(generic_heap_observer after_mem_init a 0 C B Rel observe writers InitRange post_init_heap_frame p u More Mark (N.le_0_l _)) end.
Qed.

End InitializedHeap.
End Qz5e3.

Module Qz5e4.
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
Import Qz3 Qz1 Qz4d Qz49 Qz5 Qz60 Qza4 Qz14e Qz19 Qz2 Qz1b Qz46 Qz8c.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import alignment.
Import Qz2b7 Qz2b8 Qz14f Qz7e Qz431.
Definition single_write_safe {F}(addr:word 64)(q:prog 64)(s:state 64 F):Prop:=match q with
|Store a e=>forall dst v,eval s a=Some(ValWord dst) ->eval s e=Some v ->misses_words addr dst(flatten v)
|StoreByte a _=>forall dst,eval s a=Some(ValWord dst) ->addr<>byte_align dst
|_=>True end.
Definition all_writes_safe {F} addr p(s:state 64 F):=forall q t,reached p s q t ->single_write_safe addr q t.
Lemma writes_safe_separate {F} addr p(s:state 64 F):all_writes_safe addr p s ->table_writes_separate p s addr.
Proof. intro Safe;split;[intros a e st dst v At;exact(Safe _ _ At dst v)|intros a e st dst At;exact(Safe _ _ At dst)]. Qed.
Lemma safe_write_seq {F} addr p q(s:state 64 F):all_writes_safe addr p s ->
(forall u,evaluate(p,s)=(None,u) ->all_writes_safe addr q u) ->all_writes_safe addr(Seq p q)s.
Proof.
intros L R z t At;destruct(reach_first _ _ _ _ At) as[(<- & <-)|(a & u & Step & More)];[exact Logic.I|].
inversion Step;subst;[exact(L _ _ More)|eapply R;eassumption].
Qed.
Lemma safe_write_if {F} addr g p q(s:state 64 F):all_writes_safe addr p s ->
all_writes_safe addr q s ->all_writes_safe addr(If g p q)s.
Proof.
intros L R z t At;destruct(reach_first _ _ _ _ At) as[(<- & <-)|(a & u & Step & More)];[exact Logic.I|].
inversion Step;subst;match type of More with reached(if ?g then _ else _)_ _ _=>destruct g end;[exact(L _ _ More)|exact(R _ _ More)].
Qed.
Lemma safe_simple_write {F} addr p(s:state 64 F):single_write_safe addr p s ->
(forall q t,~child_run p s q t) ->all_writes_safe addr p s.
Proof. intros Safe Stop q t At;destruct(reach_first _ _ _ _ At) as[(<- & <-)|(a & u & Step & More)];[exact Safe|exfalso;exact(Stop _ _ Step)]. Qed.
Theorem reached_copy_block {F} d p:copy_block d p ->forall(s:state 64 F) dst x size addr,
has_word s(strlit "dst")dst ->has_word s(strlit "i")(n2w x) ->x+d<=size ->
w2n dst+size<=dimword 64 -> w2n dst+size<=w2n addr ->all_writes_safe addr p s.
Proof.
induction 1;intros s dst x size addr D X Bound Fit Beyond.
- apply safe_simple_write;[exact Logic.I|intros q t Step;inversion Step].
- pose proof(copy_address_eval s dst x k D X) as A.
assert(Inside:w2n dst<=w2n(dst+n2w(x+k))%w<w2n dst+size) by(rewrite frame_slot_offset by lia;lia).
apply safe_write_seq.
+ apply safe_simple_write;[|destruct byte;intros q t Step;inversion Step].
destruct byte;cbn [copy_store single_write_safe].
* intros v V;rewrite A in V;injection V as <-;intro Eq;apply(f_equal w2n) in Eq;unfold byte_align in Eq;rewrite w2n_align in Eq;change(w2n addr=w2n(dst+n2w(x+k))%w/8*8) in Eq;lia.
* intros v val V Read;rewrite A in V;injection V as <-.
cbn [eval] in Read;destruct(eval s src) as[[[from]|fs|ty fs]|];try discriminate Read.
unfold mem_load in Read;cbn [mem_load_f] in Read;destruct(classical_dec _) in Read;try discriminate Read.
destruct(is_wf_shape (structs s) One) in Read;try discriminate Read;injection Read as <-.
split;[intro Eq;apply(f_equal w2n) in Eq;lia|exact Logic.I].
+ intros u Put;assert(L:locals u=locals s).
{ destruct byte;[exact(proj1(byte_write_range _ _ _ _ _ _ _ A Inside Put))|exact(proj1(store_keeps_bindings _ _ _ _ Put))]. }
apply(IHcopy_block u dst x size addr);try assumption;unfold has_word;rewrite L;assumption.
Qed.
End Qz5e4.

Module Qz5e5.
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
Import Qz3 Qz1 Qz4d Qz49 Qz5 Qz60 Qza4 Qz14e Qz19 Qz2 Qz1b Qz46 Qz8c.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import alignment.
Import Qz2b7 Qz2b8 Qz14f Qz7e Qz431.
Import Qz5e4.
Definition copy_write_prefix {F} dst size addr p := @copy_prefix F dst size p /\
forall s:state 64 F,copy_cursor s dst size ->all_writes_safe addr p s.
Lemma copy_loop_footprint {F} dst size addr full d p:
copy_block d p ->store_body p=true ->counter_effect(strlit "i")p=Some d ->
counter_effect(strlit "dst")p=Some 0 ->counter_effect(strlit "n")p=Some 0 ->
0<d ->(full=false ->d=1) ->size+d<dimword 64 ->w2n dst+size<=dimword 64 ->w2n dst+size<=w2n addr ->
@copy_write_prefix F dst size addr (While(chunk_guard(strlit "i")(strlit "n")d full)p).
Proof.
intros Shape Ordinary Step Out Len Pos Unit Fits Room Beyond;split.
{ split;[apply copy_loop_no_return,Ordinary|exact(copy_loop_segment dst size full d p Shape Ordinary Step Out Len Pos Unit Fits Room)]. }
intros s (x & Bound & Cur & D);remember(size-x) as rem;revert x Heqrem s Bound Cur D.
induction rem as[rem IH] using(well_founded_induction N.lt_wf_0);intros x -> s Bound Cur D q t At.
destruct(reach_first _ _ _ _ At) as[(<- & <-)|(a & u & Edge & More)];[exact Logic.I|].
pose proof(chunk_guard_eval s _ _ d full x size Cur Bound Fits Unit) as Guard.
assert(Go:forall w,eval s(chunk_guard(strlit "i")(strlit "n")d full)=Some(ValWord w) ->w<>n2w 0 ->x+d<=size).
{ intros w E NZ;rewrite Guard in E;destruct(N.leb_spec(x+d)size);[assumption|injection E as <-;contradiction]. }
inversion Edge;subst.
- eapply(reached_copy_block d _ Shape (dec_clock s) dst x size addr D (proj1 Cur));try eassumption;eapply Go;eassumption.
- match goal with B:evaluate(p,dec_clock s)=(?r,?mid),A:?r=None \/ ?r=Some Continue |- _=>
assert(Done:evaluate(p,dec_clock s)=(None,mid)) by(destruct A as[->| ->];[exact B|pose proof(stores_finish p (dec_clock s) Ordinary) as Bad;rewrite B in Bad;contradiction]) end.
assert(Next:x+d<=size) by(eapply Go;eassumption).
destruct Cur as(I & Narg).
pose proof(counter_effect_sound _ _ _ Step (dec_clock s) _ I) as NI;rewrite Done in NI;cbn [effect_post] in NI;rewrite word_add_n2w in NI.
pose proof(counter_effect_sound _ _ _ Out (dec_clock s) _ D) as ND;rewrite Done in ND;cbn [effect_post] in ND;rewrite(proj1 WORD_ADD_0) in ND.
pose proof(counter_effect_sound _ _ _ Len (dec_clock s) _ Narg) as NN;rewrite Done in NN;cbn [effect_post] in NN;rewrite(proj1 WORD_ADD_0) in NN.
exact(IH(size-(x+d)) ltac:(lia) (x+d) eq_refl u Next (conj NI NN) ND _ _ More).
Qed.
Lemma copy_write_seq {F} dst size addr p q:@copy_write_prefix F dst size addr p -> @copy_write_prefix F dst size addr q ->
@copy_write_prefix F dst size addr(Seq p q).
Proof.
intros(P & L)(Q & R);split;[exact(copy_prefix_seq _ _ _ _ P Q)|].
intros s Cur;apply safe_write_seq;[exact(L s Cur)|intros u E;exact(R u(proj1(proj2 P s u Cur E)))].
Qed.
Lemma copy_write_if {F} dst size addr g p:@copy_write_prefix F dst size addr p -> @copy_write_prefix F dst size addr(If g p Skip).
Proof.
intros(P & S);split;[exact(copy_prefix_if _ _ _ _ P)|].
intros s Cur;apply safe_write_if;[exact(S s Cur)|apply safe_simple_write;[exact Logic.I|intros q t E;inversion E]].
Qed.
Lemma copy_write_tail {F} dst size addr p q:@copy_write_prefix F dst size addr p ->
(forall s:state 64 F,copy_cursor s dst size ->all_writes_safe addr q s) ->
forall s:state 64 F,copy_cursor s dst size ->all_writes_safe addr(Seq p q)s.
Proof. intros(P & L) R s Cur;apply safe_write_seq;[exact(L s Cur)|intros u E;exact(R u(proj1(proj2 P s u Cur E)))]. Qed.
Theorem memcpy_reached_writes {F}(s:state 64 F) dst size addr:
has_word s(strlit "dst")dst ->has_word s(strlit "n")(n2w size) ->size+32<dimword 64 ->
w2n dst+size<=w2n addr ->table_writes_separate(function_body guestFn_memcpy)s addr.
Proof.
intros D Nw Fits Beyond;assert(Room:w2n dst+size<=dimword 64) by(pose proof(w2n_lt addr);lia).
apply writes_safe_separate;intros q t At;destruct(reach_first _ _ _ _ At) as [(<- & <-)|(p & u & Edge & More)];[exact Logic.I|].
lazymatch type of Edge with child_run ?body _ _ _=>change body with (scan_program (strlit "i")(strlit "n") memcpy_parts) in Edge end.
unfold scan_program in Edge;inversion Edge;subst.
match goal with H:eval s (Const _)=Some _ |- _=>injection H as <- end.
set(en:=set_var(strlit "i")(ValWord(n2w 0))s) in *.
assert(C:copy_cursor en dst size) by(exists 0;split;[lia|];unfold cursor,en,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto).
lazymatch type of More with reached ?cmd en _ _=>enough(Safe:forall st:state 64 F,copy_cursor st dst size ->all_writes_safe addr cmd st) by exact(Safe en C q t More) end.
apply(copy_write_tail dst size addr).
2:{ apply copy_write_tail;[|apply copy_write_tail;[|intros st _;apply safe_simple_write;[exact Logic.I|intros q0 t0 E;inversion E]]].
all:first [apply(copy_loop_footprint dst size addr true 8)|apply(copy_loop_footprint dst size addr false 1)];
[cbv beta iota zeta delta [byte_block word_block wide_block last_byte memcpy_parts recover_scan guestFn_memcpy body];check_copy_block|reflexivity|reflexivity|reflexivity|reflexivity|lia|discriminate || reflexivity|lia|exact Room|exact Beyond]. }
apply copy_write_if,copy_write_seq.
all:first [apply(copy_loop_footprint dst size addr true 32)|apply(copy_loop_footprint dst size addr true 8)];
[cbv beta iota zeta delta [byte_block word_block wide_block last_byte memcpy_parts recover_scan guestFn_memcpy body];check_copy_block|reflexivity|reflexivity|reflexivity|reflexivity|lia|discriminate|lia|exact Room|exact Beyond].
Qed.
End Qz5e5.

Module Qz5e6.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qz4b Qz63 Qz5 Qz1.
Open Scope N_scope.
Import panLang.
Import Qz94 Qz49 Qz4a Qz2f9 Qz356 Qz72 Qz17.
Import Qz3.
Import Qz357 Qz3c Qz95 Qz105 Qz77.
Import Qz358 Qz359 Qz7e Qz38b Qz7a Qz30f Qz303 Qz78 Qz304 Qz1d9 Qzc Qz7b.
Local Opaque evaluate.
Import Qz387 Qz8c Qz249.
Import Ast.
Import Qzd7 Qze6 Qz3b6.
Import lemmas.
Import Qz3e.
Import alist.
Import panProps.
Import Qz60 Qz37f Qz386 Qz4d Qz61 Qz2.
Import asm.
Import Qz3b7 Qz7f Qz4c Qze5 Qza4.
Import Qz3b8 Qz3b9.
Import Qz123 Qz1b Qz7 Qz77 Qz31 Qz29f Qz3ae Qz51 Qz33d.
Import Qz64 Qz46.
Import Qzca Qz3bc Qz75 Qz3bb.
Import Parameters.
Import Qz3bd Qz3bf Qz3be Qz3c0 Qz3c1.
Import Qz3c2.
Local Opaque guest_table.
Import Qz3c3 Qz3c4 Qz3c5.
Import Qz3c6.
Local Opaque guest_table.
Import Qz3c7 Qz3c8 Qz37e Qz2a5.
Import Qz3c9 Qz3cc Qz9a.
Import Qz3ce Qz3cd Qz3cf Qz3d0 Qz191 Qz342 Qz33c Qz5f.
Import Qz3d1 Qz42a Qz42d Qz42e.
Import Qz42f Qz430 Qz3f7 Qz427.
Import Qz2f4 Qz431 Qz436 Qz435 Qz400 Qz434 Qz432 Qz1d Qz43a Qz22 Qz437.
Import Qz316 Qz317 Qz318.
Import Qz43b Qz31f Qz31c Qz319 Qz31a.
Import Qz43d Qz43c Qz4cb Qz3a5.
Import Qz5 Qz7e Qz2b7 Qz19d Qz2b8 ProtectedGlobal.
Import string.
Open Scope N_scope.


Import Qz2f5 Qz319.
Import Parameters.
Import Qz31a Qz31b Qz31c Qz31d Qz31e.
Import Qz31f Qz316 Qz317 Qz318 Qz2f4.
Import Qz1a3 Qz162 Qz4b Qz5d4 Qz5d5 Qz5e0 Qz5dd Qz5df Qz5d3.
Import alignment.
Import Qz5e2 Qz436 Qz435 Qz43a Qz400.
Import Qz5e3 Qz4c6 Qz5e5 Qz46c Qz46b Qz63.
Import panLang.
Definition dispatch_alloc_mark(p:prog 64):=match p with DecCall k One f [Const n] _=>
bool_decide(k=strlit "daddr")&&bool_decide(f=strlit "alloc")&&bool_decide(n=n2w 24)|_=>false end.
Definition dispatch_copy_args:list(exp 64):=[Var Local(strlit "daddr");Var Local(strlit "da");Const(n2w 20)].
Definition dispatch_copy:=Call(Some(None,None))(strlit "memcpy")dispatch_copy_args.
Definition dispatch_copy_mark(p:prog 64):=match p with Call(Some(None,None)) f [Var Local k;Var Local src;Const n]=>
bool_decide(f=strlit "memcpy")&&bool_decide(k=strlit "daddr")&&bool_decide(src=strlit "da")&&bool_decide(n=n2w 20)|_=>false end.
Definition dispatch_copy_rest:=match List.hd Skip(collect_sites dispatch_alloc_mark dispatch_body) with DecCall _ _ _ _ (Seq _ tail)=>tail|_=>Skip end.
Definition dispatch_alloc_tail:=Seq dispatch_copy dispatch_copy_rest.
Definition dispatch_alloc:=DecCall(strlit "daddr") One(strlit "alloc")[Const(n2w 24)]dispatch_alloc_tail.
Definition dispatch_tail_mark(p:prog 64):=match p with Seq c _=>dispatch_copy_mark c|_=>false end.
Example dispatch_copy_parents:sole_parent dispatch_copy_mark dispatch_alloc_tail /\sole_parent dispatch_tail_mark dispatch_alloc.
Proof. vm_compute;repeat split;reflexivity. Qed.
Example dispatch_alloc_writer_excludes:forallb(excluded_entry dispatch_alloc_mark writer_family)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Example dispatch_alloc_init_excludes:forallb(excluded_entry dispatch_alloc_mark init_only)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Local Opaque dispatch_copy_rest.
Lemma dispatch_copy_dst_range {F}(start s:state 64 F):mapped start ->base_addr start=n2w sourceBase ->
reached Qz1d.entry_call start dispatch_copy s ->exists dst,has_word s(strlit "daddr")dst /\w2n dst+24<=scratchStart.
Proof.
intros M Base At;pose proof(proj1 M) as C.
destruct(recover_sole_parent _ _ _ _ _ (proj1 dispatch_copy_parents) C At eq_refl)as(mid & Visit & Edge).
change(child_run (Seq dispatch_copy dispatch_copy_rest) mid dispatch_copy s) in Edge;inversion Edge;subst.
destruct(recover_sole_parent _ _ _ _ _ (proj2 dispatch_copy_parents) C Visit eq_refl)as(en & Alloc & Step).
pose proof(source_selected_heap dispatch_alloc_mark dispatch_alloc_writer_excludes dispatch_alloc_init_excludes
eq_refl eq_refl eq_refl start en dispatch_alloc M Base eq_refl Alloc) as(hp & Pointer & Lo & Hi & Align).
unfold dispatch_alloc in Step;inversion Step;subst;
match goal with E:Qz7e.entry_call _ _ _ _ _ _ |- _=>destruct E as(vs & A & L & _);injection A as <- end.
all:unfold lookup_code in L;rewrite(path_code _ _ C _ _ Alloc),alloc_lookup_fields in L;destruct(_ && _)%bool in L;try discriminate L.
injection L as BodyEq LocEq ShEq;subst.
match goal with H:evaluate(_,?st)=(Some(panSem.Return ?v),?z) |- _=>
destruct(heap_alloc_return st z (n2w 24) v (path_code _ _ C _ _ Alloc) eq_refl H) as(dst & Old & Space & End & -> & _) end.
change(FLOOKUP(globals en)(strlit "heap_ptr")=Some(ValWord dst)) in Old;rewrite Pointer in Old;injection Old as <-.
exists hp;split;[unfold has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity|].
specialize(Space Hi);change(w2n(n2w 24:word 64)) with 24 in Space;change(w2n heap_limit) with scratchStart in End;lia.
Qed.
Theorem dispatch_copy_separates_scratch {F}(start s:state 64 F) b ls rt addr:
mapped start ->base_addr start=n2w sourceBase ->reached Qz1d.entry_call start dispatch_copy s ->
Qz7e.entry_call s(strlit "memcpy")dispatch_copy_args b ls rt ->scratchStart<=w2n addr ->
table_writes_separate b(set_locals ls(dec_clock s))addr.
Proof.
intros M Base At (vs & A & L & Tick) Floor;destruct(dispatch_copy_dst_range start s M Base At)as(dst & D & Bound).
cbn [dispatch_copy_args extra.OPT_MMAP eval] in A;rewrite D in A;destruct(FLOOKUP(locals s)(strlit "da")) as[v|] in A;[injection A as <-|discriminate A].
assert(Fn:FLOOKUP guest_table(strlit "memcpy")=Some([(strlit "dst",One);(strlit "src",One);(strlit "n",One)],(function_body guestFn_memcpy,One))) by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(path_code _ _ (proj1 M) _ _ At),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
apply(memcpy_reached_writes _ dst 20 addr);try reflexivity;lia.
Qed.
End Qz5e6.

Module Qz5e7.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qz5 Qz7e Qz19d Qz3e Qz2f4 Qz431 Qz4bf.
Import Qz31f Qz2b7 Qz3.
Import alignment.
Import Qz4c7 Qz1a3 Qz1a2.
Import finite_map.
Section CallTree.
Variable boundary:funname->bool.
Fixpoint bounded_writers(n:nat)(f:funname):bool:=
if boundary f then true else match n with
|O=>false
|S k=>match FLOOKUP guest_table f with
|Some(_,(body,_))=>direct_writer_check (fun _ _=>false)(fun _ _=>false)(bounded_writers k) body
|None=>false end end.
Context {F:Type}(root:prog 64)(start:state 64 F)(addr:word 64).
Hypothesis Code:code start=guest_table.
Hypothesis Store:forall site s f args b ls rt,reached root start site s ->calls_here site f args ->
boundary f=true ->Qz7e.entry_call s f args b ls rt ->table_writes_separate b(set_locals ls(dec_clock s))addr.
Local Opaque guest_table guestAst.
Theorem bounded_writers_sound n:forall site s f args b ls rt,reached root start site s ->calls_here site f args ->
bounded_writers n f=true ->Qz7e.entry_call s f args b ls rt ->table_writes_separate b(set_locals ls(dec_clock s))addr.
Proof.
induction n as[|n IH];intros site s f args b ls rt At Here Check Enter;cbn [bounded_writers] in Check;
destruct(boundary f) eqn:Bound.
- exact(Store _ _ _ _ _ _ _ At Here Bound Enter).
- discriminate Check.
- exact(Store _ _ _ _ _ _ _ At Here Bound Enter).
-
destruct(FLOOKUP guest_table f) as[[ps [body sh]]|] eqn:D in Check;[|discriminate].
pose proof(path_code _ _ Code _ _ At) as Cs.
pose proof Enter as(vs & A & Lookup & Tick).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ Cs D Lookup) as ->.
assert(Inside:reached root start body(set_locals ls(dec_clock s))).
{ eapply reached_child;[exact At|];destruct site;cbn [calls_here] in Here;try contradiction;destruct Here as[-> ->];
first[eapply(called_run _ _ _ _ _ ls rt)|eapply(bound_run _ _ _ _ _ _ _ ls rt)];exact Enter. }
apply(direct_writer_footprint (fun _ _=>false)(fun _ _=>false)(bounded_writers n) body _ addr Check).
+ intros p u g xs q loc shape Visit Call Good Entry;exact(IH p u g xs q loc shape (reached_trans _ _ _ _ _ _ Inside Visit) Call Good Entry).
+ intros a e st dst v Visit Bad;discriminate Bad.
+ intros a e st dst Visit Bad;discriminate Bad.
Qed.
End CallTree.
End Qz5e7.

Module Qz5e8.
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
Import Qz2ca Qz2c2 Qz2bf Qz2c9 Qz2bb.
Open Scope N_scope.
Import Qz2cb Qz125 Qz124 Qz7f Qzdb Qz5 Qz3 Qz1 Qz1c2 Qz90 Qzc Qz3c.
Import Qz2cc Qz2ca Qz1c5 Qz251 Qz2c9.
Import Qz150 Qz2b5 Qz152.
Import Qz64 Qz2cd Qz2cf.
Import Qz2d0.
Import Qz1c6 Qz2d1 Qz2d2 Qz2d3 Qz2c0 Qz7e Qz2c1.
Import Qz2a5 ProtectedGlobal Qz1c1 Qz2d5 Qz2d8 Qz2d4.
Import Qz2d9 Qz2da Qz2db Qz2ce.
Import Qz2e3 Qz2e4 Qz17 Qz2de Qz2a6 Qz2b2 Qz46.
Import Qz2e5 Qz2ef Qz2ed Qz2ee Qz2df Qz1bf Qz51 Qz50 Qz2f0.
Import Qz2f1 Qz2f3.
Local Opaque evaluate.
Import Qz34f Qz350 Qz2a3 Qz322 Qz8c Qz34e Qz1c8 Qz19d Qz1d.
Import SourceSemantics.
Import Qz22 Qz1a2.
Import Qz2f5 Qz352 Qz2b8 Qz2b7 Qz461 Qz31f Qz45b.
Import Qz463 Qz467 Qz350 Qz2f0 Qz34f Qz462 Qz451.
Import Qz468 Qz46c Qz46a Qz490 Qz150 Qz2ff.
Import Qz4ae.
Import Qz46d Qz70 Qz4b1 Qz4b3 Qz4b4 Qz466 Qz4b2 Qz464 Qz52 Qz4af Qz45f Qze5 Qz4c Qz4d Qz4b5 Qz38f Qz4ab.
Import Qzda Qz4bd Qz4c0 Qz4c1 Qz2f4 Qz431 Qz3e Qz4bf.
Import Qz46 Qz4ad Qz4c2.
Import asm.
Import panLang.
Import Qz4c6 Qz4c7 Qz4c5.
Import Parameters.
Import Qz19f.
Import Qz4c8 Qz4c9 Qz5e6 Qz1a3.
Definition dispatch_call_site site f:=if decide(f=strlit "memcpy") then dispatch_copy_mark site else true.


Lemma dispatch_copy_exact site:dispatch_copy_mark site=true ->site=dispatch_copy.
Proof.
intros Q;unfold dispatch_copy_mark in Q;solve_mark_match Q;repeat rewrite Bool.andb_true_iff in Q.
destruct Q as(((Fn & K) & S) & N);apply bool_decide_spec in Fn,K,S,N;subst;reflexivity.
Qed.
Definition dispatch_remaining_writer f:=existsb(fun g=>bool_decide(f=g))(List.map strlit
["compute_jumpdests";"ext_code_of";"get_pre_state_account";"is_account_alive";"warm_address"]).
Lemma dispatch_remaining_class f:dispatch_data_writer f=true ->f<>strlit "memcpy" ->dispatch_remaining_writer f=true.
Proof.
unfold dispatch_data_writer,dispatch_remaining_writer;cbn [List.map existsb];repeat rewrite Bool.orb_true_iff.
intros H Diff;assert(bool_decide(f=strlit "memcpy")<>true) by(intro V;apply bool_decide_spec in V;exact(Diff V));tauto.
Qed.
End Qz5e8.

Module Qz5e9.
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
Import Qz2ca Qz2c2 Qz2bf Qz2c9 Qz2bb.
Open Scope N_scope.
Import Qz2cb Qz125 Qz124 Qz7f Qzdb Qz5 Qz3 Qz1 Qz1c2 Qz90 Qzc Qz3c.
Import Qz2cc Qz2ca Qz1c5 Qz251 Qz2c9.
Import Qz150 Qz2b5 Qz152.
Import Qz64 Qz2cd Qz2cf.
Import Qz2d0.
Import Qz1c6 Qz2d1 Qz2d2 Qz2d3 Qz2c0 Qz7e Qz2c1.
Import Qz2a5 ProtectedGlobal Qz1c1 Qz2d5 Qz2d8 Qz2d4.
Import Qz2d9 Qz2da Qz2db Qz2ce.
Import Qz2e3 Qz2e4 Qz17 Qz2de Qz2a6 Qz2b2 Qz46.
Import Qz2e5 Qz2ef Qz2ed Qz2ee Qz2df Qz1bf Qz51 Qz50 Qz2f0.
Import Qz2f1 Qz2f3.
Local Opaque evaluate.
Import Qz34f Qz350 Qz2a3 Qz322 Qz8c Qz34e Qz1c8 Qz19d Qz1d.
Import SourceSemantics.
Import Qz22 Qz1a2.
Import Qz2f5 Qz352 Qz2b8 Qz2b7 Qz461 Qz31f Qz45b.
Import Qz463 Qz467 Qz350 Qz2f0 Qz34f Qz462 Qz451.
Import Qz468 Qz46c Qz46a Qz490 Qz150 Qz2ff.
Import Qz4ae.
Import Qz46d Qz70 Qz4b1 Qz4b3 Qz4b4 Qz466 Qz4b2 Qz464 Qz52 Qz4af Qz45f Qze5 Qz4c Qz4d Qz4b5 Qz38f Qz4ab.
Import Qzda Qz4bd Qz4c0 Qz4c1 Qz2f4 Qz431 Qz3e Qz4bf.
Import Qz46 Qz4ad Qz4c2.
Import asm.
Import panLang.
Import Qz4c6 Qz4c7 Qz4c5.
Import Parameters.
Import Qz19f.
Import Qz4c8 Qz4c9 Qz5e6 Qz1a3.
Import Qz5e7 Qz5e8.
Definition account_writer f:=existsb(fun g=>bool_decide(f=g))(List.map strlit
["htab_set";"acct_new";"decode_account_from_leaf";"keccak256";"key_to_nibbles";"sk_make"]).
Definition account_queries:=List.map strlit ["ext_code_of";"get_pre_state_account";"is_account_alive";"warm_address"].
End Qz5e9.

Module Qz5ea.
Import Base Classical.
Import words.
Import list.
Import extra.
Import finite_map alist.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz7e Qz2b7 Qz19d Qz2b8 ProtectedGlobal.
Import string.
Open Scope N_scope.


Import Parameters.
Import Qz2f5 Qz400 Qz434 Qz432 Qz72 Qz5f Qz4b Qz17 Qz3 Qz191 Qz2a0 Qz1a2 Qz7 Qz8c.
Import Qz1 Qz435 Qz63 Qz3af Qz3ac Qz401 Qz39b Qza4 Qz3fa.
Local Opaque evaluate guest_table.
Import Qz3ac.
Definition workspace_key:=strlit "u256_ws".
Definition workspace_start:=discard "u256_ws_init" [].
Definition after_workspace:=match after_sponge_startup with Seq _ (Seq _ (Seq _ q))=>q|_=>Skip end.
Example workspace_path:
after_sponge_startup=Seq(discard "ssz_init" [])(Seq(discard "mpt_init" [])(Seq workspace_start after_workspace)).
Proof. reflexivity. Qed.
Definition post_workspace_function f:=negb(bool_decide(f=strlit "main") || bool_decide(f=strlit "u256_ws_init")).
Example workspace_table_checked:List.forallb(entry_ok workspace_key post_workspace_function)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Example workspace_suffix_checked:keeps_key workspace_key post_workspace_function after_workspace=true.
Proof. vm_compute;reflexivity. Qed.
Lemma stable_workspace {F} (s u:state 64 F) p:
code s=guest_table -> reached after_workspace s p u ->
FLOOKUP(globals u)workspace_key=FLOOKUP(globals s)workspace_key.
Proof. intros C R;apply(proj2(reached_keeps_key _ _ workspace_table_checked _ _ _ _ C workspace_suffix_checked R)). Qed.
Theorem install_workspace {F} (s t:state 64 F) hp:
code s=guest_table ->FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->
w2n hp<=w2n heap_limit ->FLOOKUP(globals s)workspace_key=Some(ValWord(n2w 0)) ->
evaluate(workspace_start,s)=(None,t) ->
let frontier:=heap_next hp(n2w 640) in
w2n hp+640<=w2n frontier /\w2n frontier<=w2n heap_limit /\
FLOOKUP(globals t)(strlit "heap_ptr")=Some(ValWord frontier) /\
forall p u,reached after_workspace t p u ->FLOOKUP(globals u)workspace_key=Some(ValWord hp).
Proof.
intros C Hp Hi Zero E frontier;pose proof(evaluate_code_invariant _ _ _ _ E) as Ct.
destruct(ordinary_call_exit _ _ _ _ _ E Logic.I) as (vs & pc & ls & sh & rv & last & _ & L & Run & _ & ->).
assert(D:FLOOKUP guest_table(strlit "u256_ws_init")=Some([],(function_body guestFn_u256_ws_init,One))) by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ C D L) as ->.
lazymatch type of Run with evaluate(_,?st)=_=>set(child:=st) in * end.
change(evaluate(Seq(If (Cmp asm.Equal (Var Global workspace_key)(Const(n2w 0))) (allocate_global_bytes workspace_key 640) Skip)(panLang.Return(Const(n2w 0))),child)=(Some(panSem.Return rv),last)) in Run.
destruct(returning_sequence (If (Cmp asm.Equal (Var Global workspace_key)(Const(n2w 0))) (allocate_global_bytes workspace_key 640) Skip) _ child last rv eq_refl Run) as (mid & Guard & Ret).
rewrite evaluate_eqn in Guard;cbn [evaluate_body eval extra.OPT_MMAP] in Guard.
change(FLOOKUP(globals child)workspace_key=Some(ValWord(n2w 0))) in Zero.
rewrite Zero in Guard.
change(evaluate(allocate_global_bytes workspace_key 640,child)=(None,mid)) in Guard.
destruct(allocate_global_layout child mid _ 640 hp C Hp Hi eq_refl Guard) as (Room & Limit & _ & G).
destruct(encoding_return mid last (Const(n2w 0))(n2w 0) rv eq_refl Ret) as (-> & ->).
split;[exact Room|split;[exact Limit|split]].
- change(FLOOKUP(globals mid)(strlit "heap_ptr")=Some(ValWord frontier));rewrite G,!FLOOKUP_UPDATE;reflexivity.
- intros p u R;rewrite(stable_workspace _ _ _ (eq_trans Ct C) R).
change(FLOOKUP(globals mid)workspace_key=Some(ValWord hp));rewrite G,FLOOKUP_UPDATE;reflexivity.
Qed.
End Qz5ea.

Module Qz5eb.
Import Base Classical.
Import words.
Import list.
Import extra.
Import finite_map alist.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz7e Qz2b7 Qz19d Qz2b8 ProtectedGlobal.
Import string.
Open Scope N_scope.


Import Parameters.
Import Qz2f5 Qz400 Qz434 Qz432 Qz72 Qz5f Qz4b Qz17 Qz3 Qz191 Qz2a0 Qz1a2 Qz7 Qz8c.
Import Qz1 Qz435 Qz63 Qz3af Qz3ac Qz401 Qz39b Qza4 Qz3fa.
Local Opaque evaluate guest_table.
Import Qz3ac.
Import SourceSemantics.
Import Qz5ea Qz436.
Fixpoint declared_literal key (expected:word 64) (prior:bool) (ds:list(decl 64)):=match ds with
|[]=>prior
|panLang.Decl _ name expr::tail=>declared_literal key expected (if decide(key=name) then
match expr with Const w=>bool_decide(w=expected)|_=>false end else prior) tail
|_::tail=>declared_literal key expected prior tail end.
Lemma declared_literal_sound {F} key expected ds (s t:state 64 F) prior:
(prior=true ->FLOOKUP(globals s)key=Some(ValWord expected)) ->
evaluate_decls s ds=Some t ->declared_literal key expected prior ds=true ->
FLOOKUP(globals t)key=Some(ValWord expected).
Proof.
revert s prior;induction ds as [|d ds IH];intros s prior Before E Quote.
- injection E as <-;exact(Before Quote).
- rewrite evaluate_decls_cons_cases in E;destruct d;cbn [declared_literal] in Quote;
try solve [destruct(andb _ _) in E;[refine(IH _ _ _ E Quote);exact Before|discriminate E]|exact(IH s prior Before E Quote)].
destruct(eval _ _) as [v|] eqn:V in E;[|discriminate E].
destruct(bool_decide _) in E;[|discriminate E];refine(IH _ _ _ E Quote).
cbn [set_globals globals];rewrite FLOOKUP_UPDATE;destruct(decide _) as [Eq|Ne].
+ subst;destruct e;try discriminate;intro Same;apply bool_decide_spec in Same;subst;injection V as <-;destruct(decide _);congruence.
+ intro P;destruct(decide _);[congruence|apply Before,P].
Qed.
Lemma declared_workspace_zero {F} (s t:state 64 F):
evaluate_decls s guestAst=Some t ->FLOOKUP(globals t)workspace_key=Some(ValWord(n2w 0)).
Proof. intro E;apply(declared_literal_sound workspace_key (n2w 0) guestAst s t false);[discriminate|exact E|vm_compute;reflexivity]. Qed.

Definition before_workspace:=Seq sha_start(Seq sponge_start(Seq(discard "ssz_init" [])(discard "mpt_init" []))).
Lemma before_workspace_arenas {F}:@arena_effect F before_workspace.
Proof. apply(arena_check_sound entry_arenas entry_arena_checked);vm_compute;reflexivity. Qed.
Lemma startup_preserves_workspace {F} p (s t:state 64 F):
code s=guest_table ->keeps_key workspace_key post_workspace_function p=true ->
evaluate(p,s)=(None,t) -> FLOOKUP(globals t)workspace_key=FLOOKUP(globals s)workspace_key.
Proof. intros C Q E;exact(run_keeps_key _ _ workspace_table_checked (p,s) C Q _ _ E). Qed.
Lemma normal_sequence {F} a b (s u t:state 64 F):evaluate(a,s)=(None,u) ->evaluate(b,u)=(None,t) ->evaluate(Seq a b,s)=(None,t).
Proof. intros H B;rewrite evaluate_eqn;cbn [evaluate_body];rewrite fix_clock_evaluate,H;exact B. Qed.
End Qz5eb.

Module Qz5ec.
Import Base Classical.
Import words.
Import list.
Import extra.
Import finite_map alist.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz7e Qz2b7 Qz19d Qz2b8 ProtectedGlobal.
Import string.
Open Scope N_scope.


Import Qz2f5 Qz319.
Import Qz31a Qz31b.
Import Qz43e Qz1a3.
Definition compound_cmd(p:prog 64):bool:=match p with
|Dec _ _ _ _|Seq _ _|If _ _ _|While _ _|DecCall _ _ _ _ _=>true|_=>false end.
Section GlobalChecks.
Context {F:Type} (keys:list mlstring)(valid:fmap mlstring(panSem.v 64)->Prop).
Hypothesis agrees:forall g h,(forall k,List.In k keys ->FLOOKUP h k=FLOOKUP g k) ->valid g ->valid h.
Context (root:prog 64)(start:state 64 F).
Hypothesis Code:code start=guest_table.
Hypothesis sites:forall p s,reached root start p s ->compound_cmd p=false ->
local_global_check keys p \/global_post valid 0 p s.
Local Opaque evaluate guest_table.
Lemma global_site_post(x:prog 64*state 64 F):reached root start(fst x)(snd x) ->global_post valid 0(fst x)(snd x).
Proof.
induction x as[[p s] IH] using(well_founded_induction eval_lt_wf);cbn [fst snd];intro At.
pose proof(path_code _ _ Code _ _ At) as C.
assert(Children:global_child_posts valid 0 p s).
{ intros q u Edge;exact(IH(q,u)(child_decreases _ _ _ _ Edge)(reached_child _ _ _ _ _ _ At Edge)). }
destruct(compound_cmd p) eqn:Compound.
2:{ destruct(sites p s At Compound)as[Safe|Done];[exact(global_step_post keys valid agrees 0 p s C Safe Children)|exact Done]. }
destruct p;try discriminate Compound;try solve[apply global_binding_post;exact Children].
all:intros r t E Ok Low Range;rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite ?fix_clock_evaluate in E.
- destruct(eval s e) as [val|] eqn:V;[|injection E as <- <-;contradiction].
destruct(bool_decide _) eqn:Sh;[apply bool_decide_spec in Sh|injection E as <- <-;contradiction].
destruct(evaluate(p,_)) as [res u] eqn:B;injection E as <- <-.
exact(Children _ _ (dec_run _ _ _ _ _ _ V Sh) _ _ B Ok Low Range).
- destruct(evaluate(p1,s)) as [[x|] u] eqn:B.
+ injection E as <- <-;exact(Children _ _ (seq_left_run p1 p2 s) _ _ B Ok Low Range).
+ refine(Children _ _ (seq_right_run _ _ _ _ B) _ _ E Ok Low _).
pose proof(evaluate_clock _ _ _ _ E);exact(Children _ _ (seq_left_run p1 p2 s) _ _ B I ltac:(lia) Range).
- destruct(eval s e) as [[[w]| | ]|] eqn:G;try solve[injection E as <- <-;contradiction].
pose proof(branch_run _ p1 p2 _ _ G) as Edge;destruct(negb _);exact(Children _ _ Edge _ _ E Ok Low Range).
- destruct(eval s e) as [[[w]| | ]|] eqn:G;try solve[injection E as <- <-;contradiction].
destruct(negb _) eqn:Z;[|injection E as <- <-;exact Range];apply Bool.negb_true_iff in Z.
assert(Nz:w<>n2w 0) by (intro Eq;apply (proj2(bool_decide_spec _)) in Eq;congruence).
destruct(clock s=?0) eqn:K;[injection E as <- <-;contradiction|apply N.eqb_neq in K].
destruct(evaluate(p,dec_clock s)) as [exit u] eqn:B;pose proof(Children _ _ (while_body_run _ _ _ _ G Nz K) exit u B) as Body.
destruct exit as [[| | | |v|tag ex|event]|];try solve[injection E as <- <-;contradiction|injection E as <- <-;exact(Body I Low Range)].
all: refine(Children _ _ (while_next_run _ _ _ _ _ _ G Nz K B ltac:(auto)) _ _ E Ok Low _);
pose proof(evaluate_clock _ _ _ _ E);apply Body;[exact I|lia|exact Range].
Qed.

Theorem global_at_sites:valid(globals start) ->forall p s,reached root start p s ->valid(globals s).
Proof.
intros Initial p s R;induction R;[exact Initial|].
assert(Post:forall q u,child_run p s q u ->global_post valid 0 q u).
{ intros a st Edge;exact(global_site_post(a,st)(reached_child _ _ _ _ _ _ R Edge)). }
destruct H;try exact IHR.
- exact(Post _ _ (seq_left_run _ _ _) _ _ H Logic.I (N.le_0_l _) IHR).
- exact(Post _ _ (while_body_run _ _ _ _ H H0 H1) _ _ H2 ltac:(destruct H3 as[->| ->];exact Logic.I) (N.le_0_l _) IHR).
- exact(Post _ _ (called_run _ _ _ _ _ _ _ H) _ _ H0 Logic.I (N.le_0_l _) IHR).
- exact(Post _ _ (bound_run _ _ _ _ _ _ _ _ _ H) _ _ H0 Logic.I (N.le_0_l _) IHR).
Qed.
End GlobalChecks.
End Qz5ec.

Module Qz5ed.
Import Base Classical.
Import string.
Import mlstring.
Import panLang.
Import Ast.
Import Qz3 Qz2f4 Qz4c1.

Definition merge_members:=
Eval vm_compute in grow_preparation 25 [strlit "merge_tx_into_block"].
Definition merge_name f:=existsb(fun member=>bool_decide(f=member))merge_members.
Import finite_map alist.
Import panSem.
Import Qz5 Qz19d Qz7e Qz46b.

Definition merge_store (p:prog 64):bool:=match p with Store _ _|StoreByte _ _=>true|_=>false end.
Definition merge_writers:=map strlit ["memcpy";"htab_new";"htab_new_node";"htab_new_leaf";"htab_new_internal";"htab_grow";"htab_set"].
Definition listed_merge_writer f:=existsb(fun name=>bool_decide(f=name))merge_writers.






Definition merge_decl_checked (d:funname*(list(varname*shape)*(prog 64*shape))):bool:=
negb(merge_name(fst d)) || listed_merge_writer(fst d) ||
match collect_decl merge_store d with []=>true|_=>false end.






Local Opaque guest_table evaluate.


Example merge_root_decl:FLOOKUP guest_table(strlit "merge_tx_into_block")=Some([],(function_body guestFn_merge_tx_into_block,One)).
Proof. vm_compute;reflexivity. Qed.
Local Abbreviation merge_body := (function_body guestFn_merge_tx_into_block).




Local Opaque merge_name listed_merge_writer merge_decl_checked FLOOKUP FUPDATE_LIST.


Local Transparent guest_table.
End Qz5ed.

Module Qz5ee.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Qz5 Qz1 Qz5f Qz347 Qz349 Qz34b Qz2f7.
Open Scope N_scope.
Local Opaque evaluate.

Definition restore_pair tag :=
Seq (release_call (strlit "scratch_release") (scratch_operand tag))
(release_call (strlit "frame_mem_release") (frame_operand tag)).

Theorem completed_pair_arenas {F} tag (s t:state 64 F) :
code s=guest_table -> guest_arenas s ->
(forall scratch frame, eval s (scratch_operand tag)=Some(ValWord scratch) ->
eval s (frame_operand tag)=Some(ValWord frame) ->
w2n scratch<=scratchEnd /\ aligned 3 scratch /\ safe_frame_mark scratch frame) ->
evaluate (restore_pair tag,s)=(None,t) -> guest_arenas t.
Proof.
intros Code (hp & fp & sp & (Heap & Fp & Sp) & Order) Marks Run.
unfold restore_pair in Run.
rewrite evaluate_eqn in Run;cbn [evaluate_body] in Run;rewrite fix_clock_evaluate in Run.
destruct (evaluate (release_call (strlit "scratch_release") (scratch_operand tag),s)) as [[r|] u] eqn:First;[discriminate|].
destruct (release_call_effect _ _ _ _ _ scratch_release_decl Code First) as (scratch & ReadS & Scratch & Memory & Locals).
destruct (release_call_effect _ _ _ _ _ frame_release_decl (eq_trans (evaluate_code_invariant _ _ _ _ First) Code) Run)
as (frame & ReadF & Frame & _ & _).
destruct (evaluate_invariants _ _ _ _ First) as (Domain & _ & _ & _ & _ & Structs & _).
rewrite (read_pair_before tag s u Locals Memory Domain Structs) in ReadF.
destruct (Marks _ _ ReadS ReadF) as (End & Align & Safe).
exists hp,frame,scratch;split.
- unfold arena_pointers;rewrite Frame,Scratch,!FLOOKUP_UPDATE;auto.
- unfold ordered_arenas,safe_frame_mark in *;tauto.
Qed.
End Qz5ee.

Module Qz5ef.
Import Base Classical.
Import string.
Import extra.
Import mlstring.
Import panLang.
Import Ast.
Import Qz349 Qz347 Qz5ee.

Definition following_pair tag (p:prog 64):bool :=
match p with
|Call (Some (None,None)) f [x] =>
bool_decide(f=strlit "frame_mem_release") && operand_eq x (frame_operand tag)
|_=>false
end.

Lemma following_pair_sound tag p :
following_pair tag p=true ->p=release_call (strlit "frame_mem_release") (frame_operand tag).
Proof.
destruct p;cbn [following_pair];try discriminate.
destruct o as [[dest handler]|];try discriminate;destruct dest,handler;try discriminate.
destruct l as [|x [|y xs]];try discriminate.
intros H;apply Bool.andb_true_iff in H as [Name Operand].
apply bool_decide_spec in Name;apply operand_identical in Operand;subst;reflexivity.
Qed.

Definition pair_tag a b :=
match preceding_pair a with
|Some tag=>if following_pair tag b then Some tag else None
|None=>None
end.

Lemma pair_tag_sound a b tag:pair_tag a b=Some tag ->Seq a b=restore_pair tag.
Proof.
unfold pair_tag;destruct (preceding_pair a) as [kind|] eqn:First;[|discriminate].
destruct (following_pair kind b) eqn:Second;[|discriminate].
intro E;injection E as <-;rewrite (preceding_checked _ _ First), (following_pair_sound _ _ Second);reflexivity.
Qed.

Definition only_lexical_release f (args:list(exp 64)) :=
if bool_decide(f=strlit "frame_mem_release") then false
else if bool_decide(f=strlit "scratch_release") then
match args with [Var Local key]=>bool_decide(key=strlit "mark")|_=>false end
else true.

Fixpoint complete_pairs (p:prog 64):bool :=
match p with
|Seq a (Seq b tail as rest)=>
match pair_tag a b with Some _=>complete_pairs tail|None=>complete_pairs a && complete_pairs rest end
|Seq a b=>
match pair_tag a b with Some _=>true|None=>complete_pairs a && complete_pairs b end
|While _ b|Dec _ _ _ b=>complete_pairs b
|If _ a b=>complete_pairs a && complete_pairs b
|DecCall _ _ f args b=>only_lexical_release f args && complete_pairs b
|Call (Some (_,Some (_,(_,h)))) f args=>only_lexical_release f args && complete_pairs h
|Call _ f args=>only_lexical_release f args
|_=>true
end.

Example guest_release_pairs_complete :
forallb (fun d=>complete_pairs (fst(snd(snd d)))) (functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
End Qz5ef.

Module Qz5f0.
Import Base.
Import finite_map alist.
Import panLang.
Import panSem.
Import Ast.
Import Qz5 Qz7e Qz5ef.
Local Opaque guestAst.

Lemma complete_pairs_callee {F} (s:state 64 F) f args body ls sh:
code s=guest_table ->Qz7e.entry_call s f args body ls sh ->complete_pairs body=true.
Proof.
intros Code (values & Args & Entry & Clock).
unfold lookup_code in Entry;rewrite Code in Entry.
destruct(FLOOKUP guest_table f) as [[ps [q rt]]|] eqn:Decl;[|discriminate].
destruct(_ && _)%bool in Entry;[injection Entry as <- _ _|discriminate].
change(FLOOKUP(FUPDATE_LIST FEMPTY(functions guestAst)) f=Some(ps,(q,rt))) in Decl.
rewrite FLOOKUP_FUPDATE_LIST in Decl.
destruct(ALOOKUP _ _) as [value|] eqn:Found;[|discriminate].
injection Decl as ->;apply ALOOKUP_In in Found;apply List.in_rev in Found.
pose proof guest_release_pairs_complete as Checked.
apply forallb_forall with (x:=(f,(ps,(q,rt)))) in Checked;[exact Checked|exact Found].
Qed.
End Qz5f0.

Module Qz5f1.
Import Base.
Import panLang.
Import panSem.
Import Qz5 Qz7e Qz5ef Qz5f0.

Inductive pair_prefix : prog 64 -> Prop :=
|pair_at_end a b tag:pair_tag a b=Some tag ->pair_prefix(Seq a b)
|pair_before_tail a b tail tag:pair_tag a b=Some tag ->pair_prefix(Seq a(Seq b tail)).

Lemma complete_children {F} p (s:state 64 F) q u:
code s=guest_table ->complete_pairs p=true ->~pair_prefix p ->
child_run p s q u ->complete_pairs q=true.
Proof.
intros C P Prefix Child;destruct Child;try solve[eapply complete_pairs_callee;eassumption].
all: cbn [complete_pairs] in P;try exact P.
all: try solve[apply Bool.andb_true_iff in P;tauto].
all: try match goal with |- complete_pairs ?q=true =>
lazymatch type of P with context[match ?b with Seq _ _=>_ | _=>_ end] => destruct b end;
cbn [complete_pairs] in P;
repeat match type of P with context[match pair_tag ?a ?b with _=>_ end] =>
destruct(pair_tag a b) eqn:Tag;[exfalso;apply Prefix;first[eapply pair_at_end;exact Tag|eapply pair_before_tail;exact Tag]|] end;
apply Bool.andb_true_iff in P;tauto end.
all: try solve[destruct(negb _);apply Bool.andb_true_iff in P;tauto].
Qed.
End Qz5f1.

Module Qz5f2.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz7e Qz19d Qz5ef Qz5f1 Qz5ee Qz349 Qz347.
Local Opaque evaluate.

Definition scratch_restore tag:=release_call (strlit "scratch_release") (scratch_operand tag).
Definition frame_restore tag:=release_call (strlit "frame_mem_release") (frame_operand tag).

Lemma paired_prefix_forms p : pair_prefix p ->
exists tag, p=Seq (scratch_restore tag) (frame_restore tag) \/
exists tail,p=Seq (scratch_restore tag) (Seq (frame_restore tag) tail).
Proof.
intros [a b tag Match|a b tail tag Match];exists tag;pose proof(pair_tag_sound _ _ _ Match) as E.
- left;exact E.
- right;exists tail;unfold restore_pair in E;injection E as -> ->;reflexivity.
Qed.

Lemma release_child_is_body {F} f arg (s u:state 64 F) q :
child_run (release_call f arg) s q u ->
exists ls sh,Qz7e.entry_call s f [arg] q ls sh.
Proof. intro Edge;inversion Edge;subst;eexists; eexists;eassumption. Qed.

Lemma seq_child_cases {F} a b (s u:state 64 F) q :
child_run (Seq a b) s q u -> (q=a /\ u=s) \/ (q=b /\ evaluate(a,s)=(None,u)).
Proof. intro Edge;inversion Edge;subst;auto. Qed.

Lemma pair_tag_canonical tag:
pair_tag (scratch_restore tag) (frame_restore tag)=Some tag.
Proof. destruct tag;reflexivity. Qed.
End Qz5f2.

Module Qz5f3.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import Qz46c Qz320 Qz46b Qz5 Qz1d Qz5f2 Qz349.

Definition system_scratch_site p:=match preceding_pair p with Some system_pair=>true|_=>false end.
Definition system_frame_pair_site:=immediate_mark system_scratch_site.
Definition system_copy_parent_site:=immediate_mark system_frame_pair_site.
Definition system_frame_pair:=List.hd panLang.Skip (guest_sites system_frame_pair_site Qz1d.entry_call).
Definition system_copy_then_pair:=List.hd panLang.Skip (guest_sites system_copy_parent_site Qz1d.entry_call).
Definition system_return_copy:=match system_copy_then_pair with Seq p _=>p|_=>panLang.Skip end.
Example system_pair_ancestry:
sole_parent system_scratch_site system_frame_pair /\
sole_parent system_frame_pair_site system_copy_then_pair.
Proof. vm_compute;repeat split;reflexivity. Qed.
Example system_copy_pair_shape:
system_copy_then_pair=Seq system_return_copy system_frame_pair.
Proof. reflexivity. Qed.
End Qz5f3.

Module Qz5f4.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import Qz46c Qz320 Qz46b Qz5 Qz1d Qz5f2 Qz349.

Import Qz5f3.
Definition system_copy_len_site:=immediate_mark system_copy_parent_site.
Definition system_guard_site:=immediate_mark system_copy_len_site.
Definition system_guard_seq_site:=immediate_mark system_guard_site.
Definition system_mark_site:=immediate_mark system_guard_seq_site.
Definition system_len_dec:=List.hd panLang.Skip (guest_sites system_copy_len_site Qz1d.entry_call).
Definition system_mark_guard:=List.hd panLang.Skip (guest_sites system_guard_site Qz1d.entry_call).
Definition system_guard_seq:=List.hd panLang.Skip (guest_sites system_guard_seq_site Qz1d.entry_call).
Definition system_mark_dec:=List.hd panLang.Skip (guest_sites system_mark_site Qz1d.entry_call).

Example system_mark_ancestry:
sole_parent system_copy_parent_site system_len_dec /\
sole_parent system_copy_len_site system_mark_guard /\
sole_parent system_guard_site system_guard_seq /\
sole_parent system_guard_seq_site system_mark_dec.
Proof. vm_compute;repeat split;reflexivity. Qed.
End Qz5f4.

Module Qz5f5.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import Qz46c Qz320 Qz46b Qz5 Qz1d Qz5f2 Qz349.

Import Qz5f3.
Import Qz5f4.

Definition system_incorporate_site:=immediate_mark system_mark_site.
Definition system_out_tail_site:=immediate_mark system_incorporate_site.
Definition system_out_bind_site:=immediate_mark system_out_tail_site.
Definition system_incorporate_then_mark:=List.hd panLang.Skip (guest_sites system_incorporate_site Qz1d.entry_call).
Definition system_out_tail:=List.hd panLang.Skip (guest_sites system_out_tail_site Qz1d.entry_call).
Definition system_out_bind:=List.hd panLang.Skip (guest_sites system_out_bind_site Qz1d.entry_call).

Example system_output_ancestry:
sole_parent system_mark_site system_incorporate_then_mark /\
sole_parent system_incorporate_site system_out_tail /\
sole_parent system_out_tail_site system_out_bind.
Proof. vm_compute;repeat split;reflexivity. Qed.
Definition system_incorporate_call:prog 64:=panLang.Call(Some(None,None))(strlit "incorporate_tx_into_block")[].
Example system_incorporate_shape:system_incorporate_then_mark=Seq system_incorporate_call system_mark_dec.
Proof. vm_compute;reflexivity. Qed.
Example system_tail_shape:system_out_tail=Seq panLang.Skip system_incorporate_then_mark.
Proof. vm_compute;reflexivity. Qed.
Example system_binding_shape:
exists args,system_out_bind=DecCall(strlit "out")One(strlit "process_message_call")args system_out_tail.
Proof. eexists;vm_compute;reflexivity. Qed.
End Qz5f5.

Module Qz5f6.
Import Base.
Import finite_map.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz7e Qz19d Qz1a2 Qz8c Qze6 Qze5 Qz5f5.
Local Opaque evaluate guest_table.

Definition builder_incorporation_call:prog 64:=panLang.Call(Some(None,None))(strlit "update_builder_from_tx")[].
Definition merge_incorporation_call:prog 64:=panLang.Call(Some(None,None))(strlit "merge_tx_into_block")[].
Example incorporation_body_exact:
function_body guestFn_incorporate_tx_into_block=
Seq builder_incorporation_call (Seq merge_incorporation_call (panLang.Return(panLang.Const(words.n2w 0)))).
Proof. reflexivity. Qed.
Example incorporated_lookup:FLOOKUP guest_table (strlit "incorporate_tx_into_block")=
Some([],(function_body guestFn_incorporate_tx_into_block,One)).
Proof. vm_compute;reflexivity. Qed.
End Qz5f6.

Module Qz5f7.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qz5 Qz3 Qz7e Qz19d Qz2b8 Qz2b7 Qz39b Qz2f4 Qz4c1 Qz5ed Qz5f6 Qz5f5 Qz1a3.

Local Abbreviation merge_body := (function_body guestFn_merge_tx_into_block).
Local Abbreviation union_body := (function_body guestFn_htab_union_into).
Definition table_readers := Eval vm_compute in
grow_preparation 10 [strlit "htab_item";strlit "htab_get";strlit "alloc"].
Definition table_reader f := existsb (fun reader => bool_decide (f = reader)) table_readers.
Example table_readers_closed :
forallb (excluded_entry merge_store table_reader) (functions guestAst) = true.
Proof. vm_compute; reflexivity. Qed.
Example table_reader_effects :
(checked_writes (function_body guestFn_htab_item), checked_writes (function_body guestFn_htab_get)) =
(true,true).
Proof. vm_compute; reflexivity. Qed.

Lemma read_table_keeps_cell {F} p (s t : state 64 F) r a :
code s = guest_table -> excludes_site merge_store table_reader p = true ->
checked_writes p = true -> evaluate (p,s) = (r,t) -> memory t a = memory s a.
Proof.
intros Code Excludes Checked Run.
assert (Layout : table_writes_separate p s a).
{ split; intros address value state dst; [intros v Reach|intro Reach];
pose proof (excluded_reach merge_store table_reader table_readers_closed
p s _ state Code Excludes Reach) as Impossible; discriminate. }
exact (run_memory_cell p s a Code Layout (p,s) (reached_root _ _) Checked r t Run).
Qed.









Local Opaque guest_table evaluate.

Lemma merge_table_lookup name vs ps body sh p ls rt :
FLOOKUP guest_table (strlit name) = Some (ps,(body,sh)) ->
lookup_code guest_table (strlit name) (vs : list (panSem.v 64)) = Some (p,(ls,rt)) ->
p = body.
Proof.
intros Decl Lookup. unfold lookup_code in Lookup. rewrite Decl in Lookup.
destruct (_ && _)%bool in Lookup; congruence.
Qed.

Ltac lookup_merge_table_body lookup concrete :=
lazymatch type of lookup with
| lookup_code guest_table (strlit ?name) ?vs = Some (?p,(?ls,?rt)) =>
let declared := fresh "Declared" in
let equality := fresh "Body" in
assert (declared : exists ps sh, FLOOKUP guest_table (strlit name) = Some (ps,(concrete,sh)))
by (vm_compute; do 2 eexists; reflexivity);
destruct declared as (ps & sh & declared);
pose proof (merge_table_lookup name vs ps concrete sh p ls rt declared lookup) as equality;
subst p
end.

(** The merge and its union loop combine only two writing table summaries.
    Each summary can carry an assertion through growth and table insertion. *)
End Qz5f7.

Module Qz5f8.
Import Base Classical.
Import string.
Import mlstring.
Import panLang.
Import Ast.
Import Qz5 Qz3e Qz349.

Definition output_call key f:bool:=
bool_decide(key=strlit "out") && bool_decide(f=strlit "process_message_call").
Definition output_release (p:prog 64):bool:=
match preceding_pair p with Some system_pair|Some transaction_pair=>true|_=>false end.
Definition keep_output key flag:=negb(bool_decide(key=strlit "out")) && flag.
Definition output_after_call key f flag:=output_call key f || keep_output key flag.
Definition output_after_stmt p flag:=framed(strlit "out")p && flag.

Fixpoint output_flow (flag:bool) (p:prog 64):bool:=
(negb(output_release p) || flag) &&
match p with
|Seq a b=>output_flow flag a && output_flow (output_after_stmt a flag)b
|If _ a b=>output_flow flag a && output_flow flag b
|While _ b=>output_flow (output_after_stmt b flag)b
|Dec key _ _ b=>output_flow (keep_output key flag)b
|DecCall key _ f _ b=>output_flow (output_after_call key f flag)b
|Call(Some(_,Some(_,(_,h)))) _ _=>output_flow false h
|_=>true end.

Example output_flows_checked:forallb(fun d=>output_flow false (fst(snd(snd d))))(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
End Qz5f8.

Module Qz5f9.
Import Base Classical.
Import string.
Import mlstring.
Import panLang.
Import Ast.
Import Qz5 Qz1d Qz5f8 Qz5f3 Qz5dc Qz31a Qz316 Qz31c Qz5da Qz2f4 Qz5d6 Qz5dd.

Definition output_tail_floor_check p:=
check_marks [] p && writes_other_heap p && excludes_site mem_init_mark after_fork_routine p.
Fixpoint checked_output_tails (p:prog 64):bool:=
match p with
|Seq a b|If _ a b=>checked_output_tails a && checked_output_tails b
|DecCall key _ f _ b=>(negb(output_call key f) || output_tail_floor_check b) && checked_output_tails b
|Dec _ _ _ b|While _ b|Call (Some(_,Some(_,(_,b)))) _ _=>checked_output_tails b
|_=>true end.
Example caller_output_tails_checked:
forallb(fun d=>checked_output_tails (fst(snd(snd d)))) (functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.

Definition output_retention_observer(p:prog 64):bool:=
output_release p || match p with
|If (Cmp _ _ (Var Local key)) _ _=>bool_decide(key=strlit "system_ret_n")
|_=>false end.
Example output_retention_observer_checked:
output_retention_observer system_return_copy=true /\
forallb(excluded_entry output_retention_observer writer_family)(functions guestAst)=true.
Proof. vm_compute;split;reflexivity. Qed.

Import finite_map alist.
Import panSem.
Import Qz7e Qz19d.
Local Opaque guestAst guest_table.

Lemma checked_output_tail_table (ds:list(funname*(list(varname*shape)*(prog 64*shape)))) f ps body rt:
forallb(fun d=>checked_output_tails(fst(snd(snd d)))) ds=true ->
FLOOKUP(FUPDATE_LIST FEMPTY ds) f=Some(ps,(body,rt)) ->checked_output_tails body=true.
Proof.
intros All L;rewrite FLOOKUP_FUPDATE_LIST in L;destruct(ALOOKUP _ _) as [value|] eqn:D;[|discriminate].
injection L as ->;apply ALOOKUP_In,List.in_rev in D.
rewrite forallb_forall in All;exact(All _ D).
Qed.
Lemma caller_tail_body {F} (s:state 64 F) tab f args p ls sh:
(forall name ps body rt,FLOOKUP tab name=Some(ps,(body,rt)) ->checked_output_tails body=true) ->
code s=tab ->Qz7e.entry_call s f args p ls sh ->checked_output_tails p=true.
Proof.
intros All C (vs & Args & L & Time);unfold lookup_code in L;rewrite C in L.
destruct(FLOOKUP tab f) as [[ps [p0 rt]]|] eqn:D;[|discriminate].
destruct(_&&_)%bool in L;[injection L as <- _ _|discriminate].
exact(All f ps p0 rt D).
Qed.
Lemma reached_output_tails_checked {F} root (start s:state 64 F) p:
code start=guest_table ->checked_output_tails root=true ->
reached root start p s ->checked_output_tails p=true.
Proof.
intros C Initial At;induction At;[exact Initial|].
pose proof(path_code _ _ C _ _ At) as Code;destruct H;cbn [checked_output_tails] in IHAt;try exact IHAt.
all:try solve[apply Bool.andb_true_iff in IHAt;tauto].
all:try solve[destruct(negb _);apply Bool.andb_true_iff in IHAt;tauto].
all: eapply(caller_tail_body s guest_table);[|exact Code|eassumption].
all: exact(fun name ps body rt=>checked_output_tail_table (functions guestAst) name ps body rt caller_output_tails_checked).
Qed.
End Qz5f9.

Module Qz5fa.
Import Base Classical.
Import string.
Import words.
Import finite_map alist.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz1 Qz3e Qz349 Qz5f2 Qz5f8 Qz3a5 Qz7e Qz19d Qz1d Qz31c Qz1a2 Qz3c Qz196.
Import Qz5f9.
Open Scope N_scope.
Local Opaque guestAst guest_table evaluate message_wrapper.

Lemma output_table_flow (ds:list(funname*(list(varname*shape)*(prog 64*shape)))) f ps body rt:
forallb(fun d=>output_flow false (fst(snd(snd d)))) ds=true ->
FLOOKUP(FUPDATE_LIST FEMPTY ds)f=Some(ps,(body,rt)) ->output_flow false body=true.
Proof.
intros All L;rewrite FLOOKUP_FUPDATE_LIST in L;destruct(ALOOKUP _ _) as [value|] eqn:D;[|discriminate].
injection L as ->;apply ALOOKUP_In,List.in_rev in D.
rewrite forallb_forall in All;exact(All _ D).
Qed.
Lemma output_body_in_table {F} tab (s:state 64 F) f args body ls sh:
(forall name ps p rt,FLOOKUP tab name=Some(ps,(p,rt)) ->output_flow false p=true) ->
code s=tab ->Qz7e.entry_call s f args body ls sh ->output_flow false body=true.
Proof.
intros Bodies C (vs & Args & Look & Time);unfold lookup_code in Look;rewrite C in Look.
destruct(FLOOKUP tab f) as [[ps [p rt]]|] eqn:L;[|discriminate].
destruct(_&&_)%bool in Look;[injection Look as <- _ _|discriminate].
exact(Bodies f ps p rt L).
Qed.

Lemma output_flow_body {F} (s:state 64 F) f args body ls sh:
code s=guest_table ->Qz7e.entry_call s f args body ls sh ->output_flow false body=true.
Proof.
apply(output_body_in_table guest_table s f args body ls sh).
exact(fun name ps p rt=>output_table_flow (functions guestAst) name ps p rt output_flows_checked).
Qed.
Local Transparent message_wrapper.
Example output_wrapper_decl:
FLOOKUP guest_table(strlit "process_message_call")=Some([(strlit "msg",One)],(message_wrapper,One)).
Proof. vm_compute;reflexivity. Qed.
Local Opaque message_wrapper.

Section Output.
Context {F:Type} (root:prog 64) (start:state 64 F).


Definition output_trace flag p (s:state 64 F):=
flag=true ->exists ptr entry returned tail caller,
has_word s(strlit "out")ptr /\reached root start message_wrapper entry /\
evaluate(message_wrapper,entry)=(Some(panSem.Return(ValWord ptr)),returned) /\clock s<=clock returned /\
code caller=guest_table /\globals caller=globals returned /\output_tail_floor_check tail=true /\
reached tail caller p s.




Definition output_binding ptr (returned:state 64 F) tail caller:Prop:=
exists callsite args sh,reached root start (DecCall(strlit "out") sh (strlit "process_message_call") args tail)callsite /\
caller=set_var(strlit "out")(ValWord ptr)(set_locals(locals callsite)returned).
Definition bound_output_trace flag p (s:state 64 F):=
flag=true ->exists ptr entry returned tail caller,
has_word s(strlit "out")ptr /\reached root start message_wrapper entry /\
evaluate(message_wrapper,entry)=(Some(panSem.Return(ValWord ptr)),returned) /\clock s<=clock returned /\
code caller=guest_table /\globals caller=globals returned /\output_tail_floor_check tail=true /\
reached tail caller p s /\output_binding ptr returned tail caller.

Lemma bound_output_trace_transport flag p q (s t:state 64 F):
FLOOKUP(locals t)(strlit "out")=FLOOKUP(locals s)(strlit "out") ->
child_run p s q t ->bound_output_trace flag p s ->bound_output_trace flag q t.
Proof.
intros Keep Edge H Q;destruct(H Q) as(ptr & en & ret & tail & caller & Out & At & Run & Earlier & C & G & Tail & Trace & Binding).
pose proof(child_clock_bound _ _ _ _ Edge) as Time.
exists ptr,en,ret,tail,caller;repeat split;try assumption.
- unfold has_word;congruence.
- lia.
- exact(reached_child _ _ _ _ _ _ Trace Edge).
Qed.

Lemma bound_output_trace_reached:
code start=guest_table ->output_flow false root=true ->checked_output_tails root=true ->
forall p s,reached root start p s ->
exists flag,output_flow flag p=true /\bound_output_trace flag p s.
Proof.
intros C Root RootTail p s Path;induction Path.
- exists false;split;[exact Root|intros H;discriminate H].
- destruct IHPath as (flag & Checked & Origin).
pose proof(path_code _ _ C _ _ Path) as Code.
pose proof H as Edge.
pose proof(reached_output_tails_checked _ _ _ _ C RootTail Path) as TailCheck.
destruct H;cbn [output_flow] in Checked;apply Bool.andb_true_iff in Checked as [_ Rest].
+ exists(keep_output x flag);split;[exact Rest|].
intro Good;unfold keep_output in Good;apply Bool.andb_true_iff in Good as [Key Known].
eapply(bound_output_trace_transport flag _ _ s (set_var x val s));[|exact Edge|exact Origin|exact Known].
cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide(x=strlit "out")) as[->|];[discriminate Key|reflexivity].
+ exists flag;apply Bool.andb_true_iff in Rest as [Left _];split;[exact Left|].
exact(bound_output_trace_transport flag _ _ s s eq_refl Edge Origin).
+ exists(output_after_stmt p flag);apply Bool.andb_true_iff in Rest as [_ Rest];split;[exact Rest|].
intro Good;apply Bool.andb_true_iff in Good as [Frame Known].
exact(bound_output_trace_transport flag _ _ s u (framed_sound _ _ Frame _ _ _ H I) Edge Origin Known).
+ exists flag;split.
* apply Bool.andb_true_iff in Rest;destruct(negb _);tauto.
* exact(bound_output_trace_transport flag _ _ s s eq_refl Edge Origin).
+ exists false;split;[exact(output_flow_body s _ _ _ _ _ Code H)|intros X;discriminate X].
+ exists false;split;[exact(output_flow_body s _ _ _ _ _ Code H)|intros X;discriminate X].
+ exists(output_after_stmt p flag);split;[exact Rest|].
intros Good;apply Bool.andb_true_iff in Good as [_ Known].
exact(bound_output_trace_transport flag _ _ s (dec_clock s) eq_refl Edge Origin Known).
+ exists(output_after_stmt p flag);split.
* change((true && output_flow (output_after_stmt p(output_after_stmt p flag)) p)%bool=true).
unfold output_after_stmt in *;destruct(framed _ _);exact Rest.
* intros Good;apply Bool.andb_true_iff in Good as [Frame Known].
exact(bound_output_trace_transport flag _ _ s u (framed_sound _ _ Frame _ _ _ H2 ltac:(destruct H3 as [->| ->];exact I)) Edge Origin Known).
+ exists false;split;[exact Rest|intros X;discriminate X].
+ exists(output_after_call key f flag);split;[exact Rest|].
intro Good;apply Bool.orb_true_iff in Good as [New|Old].
* apply Bool.andb_true_iff in New as [Key Name];apply bool_decide_spec in Key,Name;subst key f.
pose proof H as(vs & Args & Look & Fresh).
unfold lookup_code in Look;rewrite Code,output_wrapper_decl in Look.
destruct(_&&_)%bool in Look;[injection Look as <- _ <-|discriminate].
destruct(shaped_one val ltac:(eassumption)) as (ptr & ->).
exists ptr,(set_locals ls(dec_clock s)),u,q,(set_var(strlit "out")(ValWord ptr)(set_locals(locals s)u));split.
-- unfold has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
-- split;[eapply reached_child;[exact Path|eapply bound_run;exact H]|].
split;[eassumption|split;[apply N.le_refl|]].
split.
++ match goal with Exec:evaluate(message_wrapper,_)=(Some(panSem.Return _),u) |- _=>
exact(eq_trans(evaluate_code_invariant _ _ _ _ Exec) Code)
end.
++ split;[reflexivity|split;[|split;[apply reached_root|eexists;exists args,sh;split;[exact Path|reflexivity]]]].
cbn [checked_output_tails] in TailCheck;apply Bool.andb_true_iff in TailCheck as [FreshTail _].
exact FreshTail.
* apply Bool.andb_true_iff in Old as [Key Known].
eapply(bound_output_trace_transport flag _ _ s _);[|exact Edge|exact Origin|exact Known].
cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide(key=strlit "out")) as[->|];[discriminate Key|reflexivity].
Qed.
Lemma output_trace_reached:
code start=guest_table ->output_flow false root=true ->checked_output_tails root=true ->
forall p s,reached root start p s ->
exists flag,output_flow flag p=true /\output_trace flag p s.
Proof.
intros C Check T p s At;destruct(bound_output_trace_reached C Check T p s At)as(flag & Flow & Origin).
exists flag;split;[exact Flow|intros Live].
destruct(Origin Live)as(ptr & en & ret & tail & caller & Name & Entry & Run & Time & Code & Globals & Checked & Trace & _).
exists ptr,en,ret,tail,caller;auto 9.
Qed.
End Output.
End Qz5fa.

Module Qz5fb.
Import Base Classical.
Import words.
Import lemmas.
Import string.
Import extra.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.

Import Parameters.
Import Qz60 Qz195 Qz1 Qz1b Qz384 Qzd7 Qz3 Qz5.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Definition encoded_transaction_result (base:word 64) ret:=
exists (buf:word 64) n,w2n base<=w2n buf<w2n base+10 /\1<=n<=heapEnd /\
ret=panSem.RStruct[ValWord buf;ValWord(n2w n)].
Definition transaction_prefix:prog 64:=If(Cmp asm.NotEqual(loc "t")(Const(n2w 0)))
(Seq(Assign Local(strlit "start")(Op asm.Sub[loc "start";Const(n2w 1)]))(StoreByte(loc "start")(loc "t"))) Skip.
Lemma transaction_prefix_locals {F}(s t:state 64 F) dst p:
has_word s(strlit "start")dst ->has_word s(strlit "p")p ->
evaluate(transaction_prefix,s)=(None,t) ->
has_word t(strlit "p")p /\(has_word t(strlit "start")dst \/has_word t(strlit "start")(dst-n2w 1)%w).
Proof.
intros D P E;unfold transaction_prefix in E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s _)as[[[test]| |]|]in E;try discriminate E;destruct(negb _)in E.
2:{ rewrite(evaluate_eqn Skip)in E;injection E as <-;auto. }
destruct(seq_done _ _ _ _ E)as(u & A & Store);destruct(assignment_state _ _ _ _ A)as(v & Read & ->).
cbn[eval OPT_MMAP loc]in Read;rewrite D in Read;injection Read as <-.
unfold has_word;rewrite(store_byte_locals _ _ _ _ Store);cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto.
Qed.
Lemma finished_transaction_pair {F}(s t:state 64 F) base dst p ret:
has_word s(strlit "start")dst ->has_word s(strlit "p")p ->
256<=w2n base ->w2n base<=w2n dst<w2n base+10 ->
w2n base+10<=w2n p<=heapEnd+225 ->
evaluate(panLang.Return(panLang.RStruct[loc "start";Op asm.Sub[loc "p";loc "start"]]),s)=(Some(panSem.Return ret),t) ->
encoded_transaction_result base ret.
Proof.
intros D P Low Dest End Run;pose proof(returned_expression _ _ _ _ Run)as R.
cbn[eval loc OPT_MMAP]in R;rewrite !D,P in R.
change(Some(panSem.RStruct[ValWord dst;ValWord(p-dst)%w])=Some ret)in R;injection R as <-.
exists dst,(w2n(p-dst)%w);rewrite n2w_w2n;split;[exact Dest|split;[|reflexivity]].
rewrite word_sub_w2n;[lia|apply WORD_LS;lia].
Qed.
End Qz5fb.

Module Qz5fc.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.

Import Qz287 Qz399 Qz391 Qz17 Qz3d Qz1 Qz3c Qz29f Qzdb Qz191 Qz392 Qz1a2 Qz7e Qz195.
Open Scope N_scope.
Local Opaque evaluate.
Definition with_row_width:=match access_encoding_body with Dec _ _ _ (Dec _ _ _ q)=>q|_=>Skip end.
Definition key_binding:=match prefix_target (decl_name "j") [strlit "ns"] with_row_width with Some p=>p|_=>Skip end.
End Qz5fc.

Module Qz5fd.
Import Base Classical.
Import words.
Import lemmas.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters SourceSemantics.
Import Qza4 Qz3 Qz1 Qz61 Qz17 Qz3b0 Qz3da Qz3a9.
Open Scope N_scope.
Local Opaque evaluate.

(** Covers both address and storage-key writes in the access-list encoder. *)
Theorem access_string_output {F} (s t:state 64 F) dst len ret:
mapped s ->has_word s(strlit "dst")dst ->has_word s(strlit "n")len ->
9<=w2n len<=55 ->w2n dst+128<dimword 64 ->
evaluate(encode_bytes,s)=(Some(panSem.Return ret),t) ->
ret=ValWord(n2w(1+w2n len)) /\w2n dst+(1+w2n len)<=heapEnd+31 /\
globals t=globals s /\unchanged_around_bytes s t (w2n dst)(1+w2n len).
Proof.
intros M D Nn Width Fit Run.
assert(Ne:len<>n2w 1) by (intros ->;change(9<=1<=55) in Width;lia).
pose proof(branch_guard s _ _ (n2w 1) Nn) as Guard;destruct(bool_decide _) eqn:Test in Guard;[apply bool_decide_spec in Test;contradiction|].
rewrite evaluate_eqn in Run;cbn [encode_bytes function_body Ast.guestFn_rlp_encode_bytes body evaluate_body] in Run;
rewrite fix_clock_evaluate,(take_false _ _ _ _ Guard),(evaluate_eqn Skip) in Run.
change(evaluate(string_long,s)=(Some(panSem.Return ret),t)) in Run.
destruct(short_string_long _ _ _ _ _ (proj1 M) D Nn (proj2 Width) ltac:(lia) Run) as (R & G & Mem).
destruct(completed_string_long _ _ _ _ _ M D Nn Fit Run) as (k & _ & End & Val & _).
unfold string_frontier in End.
assert(B:heapEnd+31<dimword 64) by (vm_compute;reflexivity).
assert(K:k<dimword 64) by lia.
rewrite R in Val;injection Val as Eq;change((1+w2n len) mod dimword 64=k mod dimword 64) in Eq.
rewrite !N.mod_small in Eq by lia.
repeat split;try assumption;lia.
Qed.
End Qz5fd.

Module Qz5fe.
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
Import Qz7f Qz5 Qz3 Qz1a3.
Open Scope N_scope.
Import Qzd7 Qz241 Qze6 Qz49 Qz1 Qz191 Qz1a2 Qz19b Qz195 Qz7e Qz243.
Local Opaque evaluate guest_table.
Import Qz3c Qz60 Qz1b Qz2a0.
Import Qz38d Qz38e Qz12 Qz38c Qz46 Qz17 Qz321 Qz51 Qz52 Qz58 Qz96 Qz72 Qz1c8.
Import Qz29f Qz3d Qzdb Qz131.
Import Parameters SourceSemantics.

Import Qz387 Qz18d Qz18c Qz31 Qz4b Qz63 Qz194 Qz390 Qz2a5 ProtectedGlobal Qz72.
Import Qz393.
Import Qz395 Qz391 Qz64 Qz4d Qz4c Qz396.
Import Qza5 Qza6 Qz65 Qz66 Qz6f Qz5f Qz6c Qz5a Qz8c Qz8b.
Import Qz397 Qz398 Qz97 Qz196.
Import Qz399.
Import Qz39a Qz39c Qz39e.
Import Qz39f Qz3a0.
Import Qz3a1 Qz1b0 Qz3a2 Qz248 Qz3a5.
Import Qz3a6 Qz1c7.
Import Qz3a8.
Import Qz3ab Qz3a9 Qza4 Qz384.
Import Qz3ae Qz3ac Qz3ad.
Import Qz148 Qz10c.
Import Qz14f Qz17e.
Import Qz3b0 Qz3d2.
Import Qz3da Qz3b5 Qz3b4.
Import Qz3b1 Qz5fd.
Definition put_fixed_bytes src width:=width_call(strlit "rlp_encode_bytes")[loc "p";src;Const(n2w width)].
Lemma fixed_bytes_advance {F} (s u t:state 64 F) p src width:
mapped s ->has_word s(strlit "p")p ->9<=width<=55 ->w2n p+128<dimword 64 ->
evaluate(put_fixed_bytes src width,s)=(None,u) ->evaluate(cursor_advance,u)=(None,t) ->
has_word t(strlit "p")(p+n2w(1+width))%w /\w2n p+(1+width)<=heapEnd+31 /\
globals t=globals s /\unchanged_around_bytes s t (w2n p)(1+width) /\
forall key,key<>strlit "p" ->key<>strlit "w" ->FLOOKUP(locals t)key=FLOOKUP(locals s)key.
Proof.
intros M P Width Fit Call Advance;destruct(width_call_result _ _ _ _ Call) as
(vs & pc & ls & sh & val & z & Args & Look & Run & ->).
cbn [OPT_MMAP] in Args;change(eval s(loc "p")=Some(ValWord p)) in P;rewrite P in Args.
destruct(eval s src) as [source|] in Args;[|discriminate Args];injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "rlp_encode_bytes")=Some([(strlit "dst",One);(strlit "src",One);(strlit "n",One)],(encode_bytes,One))) by (vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Run with evaluate(_,?st)=_=>set(entry:=st) in * end.
assert(D:has_word entry(strlit "dst")p) by (unfold entry,has_word;cbn [set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(Nn:has_word entry(strlit "n")(n2w width)) by (unfold entry,has_word;cbn [set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(Id:w2n(n2w width:word 64)=width) by (rewrite w2n_n2w,N.mod_small;[reflexivity|lia]).
destruct(access_string_output entry z p _ val M D Nn ltac:(rewrite Id;exact Width) Fit Run) as (R & Bound & G & Mem).
rewrite Id in R,Bound,Mem;subst val;destruct(advance_by_width _ _ _ _ _ P Advance) as (Pt & Gt & Mt).
split;[exact Pt|split;[exact Bound|split;[exact(eq_trans Gt G)|split]]].
- intros a Outside;rewrite Mt;apply Mem;exact Outside.
- intros key Kp Kw;destruct(assignment_state _ _ _ _ Advance) as (v & _ & ->).
cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;repeat match goal with |- context[if ?test then _ else _] => destruct test;try congruence end;reflexivity.
Qed.

Definition key_source:exp 64:=Op asm.Add[loc "keys";Panop Mul[loc "j";Const(n2w 32)]].
Definition next_key:prog 64:=Assign Local(strlit "j")(increment(strlit "j")(n2w 1)).
Definition key_row:=Seq(put_fixed_bytes key_source 32)(Seq cursor_advance next_key).
Definition key_rows:=While(Cmp asm.Lower(loc "j")(loc "ns")) key_row.

Theorem encoded_keys {F} (s t:state 64 F) j ns p:
mapped s ->has_word s(strlit "j")j ->has_word s(strlit "ns")ns ->
has_word s(strlit "p")p ->w2n j<=w2n ns ->w2n p<=heapEnd+100 ->
evaluate(key_rows,s)=(None,t) ->
let bytes:=33*(w2n ns-w2n j) in
has_word t(strlit "p")(p+n2w bytes)%w /\w2n p+bytes<=N.max(w2n p)(heapEnd+31) /\
globals t=globals s /\unchanged_around_bytes s t (w2n p) bytes.
Proof.
remember(clock s) as fuel;revert s Heqfuel t j ns p.
induction fuel as [fuel IH] using(well_founded_induction N.lt_wf_0);intros s -> t j ns p M J Ns P Le Fit E.
rewrite evaluate_eqn in E;cbn [key_rows evaluate_body eval loc] in E;rewrite J,Ns in E;cbn [ValWord asm.word_cmp] in E;rewrite word_lo_w2n in E.
destruct(w2n j <? w2n ns) eqn:Test.
2:{ apply N.ltb_ge in Test;assert(Eq:w2n ns-w2n j=0) by lia;rewrite Eq;cbn;injection E as <-;rewrite(proj1 WORD_ADD_0);repeat split;try assumption;try lia;intros;reflexivity. }
apply N.ltb_lt in Test;cbn in E;destruct(clock s=?0) eqn:Clock;[discriminate E|apply N.eqb_neq in Clock];rewrite fix_clock_evaluate in E.
destruct(evaluate(key_row,dec_clock s)) as [[r|] u] eqn:Body.
{ pose proof(falls_through_sound key_row eq_refl _ _ _ Body) as Ordinary;destruct r;contradiction || discriminate E. }
destruct(seq_done _ _ _ _ Body) as (a & Call & Tail);destruct(seq_done _ _ _ _ Tail) as (b & Advance & Next).
assert(Room:heapEnd+256<dimword 64) by (vm_compute;reflexivity).
destruct(fixed_bytes_advance (dec_clock s) a b p key_source 32 M P ltac:(lia) ltac:(lia) Call Advance)
as (Pb & Bound & Gb & Outside & Keep).
assert(Jb:has_word b(strlit "j")j) by (unfold has_word;rewrite Keep by discriminate;exact J).
assert(Nb:has_word b(strlit "ns")ns) by (unfold has_word;rewrite Keep by discriminate;exact Ns).
destruct(assignment_state _ _ _ _ Next) as (v & Inc & U).
rewrite(increment_eval _ _ _ _ Jb) in Inc;injection Inc as <-.
assert(Ju:has_word u(strlit "j")(j+n2w 1)%w) by (rewrite U;unfold has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Nu:has_word u(strlit "ns")ns) by (rewrite U;unfold has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Nb).
assert(Pu:has_word u(strlit "p")(p+n2w 33)%w) by (rewrite U;unfold has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Pb).
assert(Jstep:w2n(j+n2w 1)%w=w2n j+1) by (apply frame_slot_offset;pose proof(w2n_lt ns);lia).
assert(Pstep:w2n(p+n2w 33)%w=w2n p+33) by (apply frame_slot_offset;lia).
pose proof(evaluate_clock _ _ _ _ Body) as Fuel;change(clock u<=clock s-1) in Fuel.
destruct(IH (clock u) ltac:(lia) u eq_refl t _ ns _ (mapped_preserved _ _ _ _ Body M) Ju Nu Pu
ltac:(rewrite Jstep;lia) ltac:(rewrite Pstep;lia) E) as (Ptr & End & G & Mem).
rewrite Jstep in Ptr,End,Mem;rewrite Pstep in End,Mem.
assert(Sum:33*(w2n ns-w2n j)=33+33*(w2n ns-(w2n j+1))) by lia.
cbn zeta;split;[rewrite Sum,<-word_add_n2w,WORD_ADD_ASSOC;exact Ptr|split;[lia|split]].
- rewrite G,U;exact Gb.
- intros addr Disjoint;rewrite Mem by (destruct Disjoint;[left|right];lia);rewrite U;apply Outside;destruct Disjoint;[left|right];lia.
Qed.

Import Qz18 Qz140 Qz287.
End Qz5fe.

Module Qz5ff.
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
Import Qz5 Qz3 Qz1 Qz195 Qz17 Qz3ac Qz3b5 Qz3b1 Qza4.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Lemma written_header_length {F} (s t:state 64 F) result:
evaluate(function_body guestFn_rlp_write_header,s)=(Some(panSem.Return result),t) ->
exists n,has_word s(strlit "n")n.
Proof.
intro E;rewrite evaluate_eqn in E;cbn [function_body guestFn_rlp_write_header body evaluate_body] in E;
rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _)) in E;cbn [evaluate_body eval] in E.
unfold has_word;destruct(FLOOKUP(locals s)(strlit "n")) as [[[n]| |]|];try discriminate E;exists n;reflexivity.
Qed.
Lemma returning_list_header {F} (s t:state 64 F) dst ret:
code s=guest_table ->has_word s(strlit "dst")dst ->w2n dst+9<=dimword 64 ->
evaluate(function_body guestFn_rlp_encode_list_header,s)=(Some(panSem.Return ret),t) ->
encoded_range s t dst ret.
Proof.
intros C D Fit Tail.
change(evaluate(Call None(strlit "rlp_write_header")[Var Local(strlit "dst");Const(n2w 192);Var Local(strlit "payload_len")],s)=(Some(panSem.Return ret),t)) in Tail.
rewrite evaluate_eqn in Tail;cbn [evaluate_body OPT_MMAP eval] in Tail;rewrite D in Tail.
destruct(FLOOKUP(locals s)(strlit "payload_len")) as [v|] in Tail;[|discriminate Tail];cbn [OPTION_BIND] in Tail.
assert(Fn:FLOOKUP guest_table(strlit "rlp_write_header")=Some([(strlit "dst",One);(strlit "base",One);(strlit "n",One)],(function_body guestFn_rlp_write_header,One))) by (vm_compute;reflexivity).
unfold lookup_code in Tail;rewrite C,Fn in Tail;destruct(_ && _)%bool in Tail;[|discriminate Tail].
destruct(clock s=?0) in Tail;[discriminate Tail|];rewrite fix_clock_evaluate in Tail.
lazymatch type of Tail with context[evaluate(function_body _,?st)]=>set(entry:=st) in * end.
destruct(evaluate(function_body guestFn_rlp_write_header,entry)) as [[r|] z] eqn:Run in Tail;try destruct r;try discriminate Tail.
destruct(negb _) in Tail;[discriminate Tail|injection Tail as -> <-].
destruct(written_header_length entry z ret Run) as (n & Nn).
apply(rlp_header_output_range entry z dst n ret C);try assumption;
unfold entry,has_word;cbn [set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity.
Qed.
Definition put_list_header e:=width_call(strlit "rlp_encode_list_header")[loc "p";e].
Lemma list_header_advance {F} (s u t:state 64 F) p e:
mapped s ->has_word s(strlit "p")p ->w2n p+9<=dimword 64 ->
evaluate(put_list_header e,s)=(None,u) ->evaluate(cursor_advance,u)=(None,t) ->
exists k,1<=k<=9 /\has_word t(strlit "p")(p+n2w k)%w /\globals t=globals s /\unchanged_around_bytes s t (w2n p) k.
Proof.
intros M P Fit Call Advance;destruct(width_call_result _ _ _ _ Call) as
(vs & pc & ls & sh & val & z & Args & Look & Run & ->).
cbn [OPT_MMAP] in Args;change(eval s(loc "p")=Some(ValWord p)) in P;rewrite P in Args.
destruct(eval s e) as [n|] in Args;[injection Args as <-|discriminate Args].
assert(Fn:FLOOKUP guest_table(strlit "rlp_encode_list_header")=Some([(strlit "dst",One);(strlit "payload_len",One)],(function_body guestFn_rlp_encode_list_header,One))) by (vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Run with evaluate(_,?st)=_=>set(entry:=st) in * end.
assert(D:has_word entry(strlit "dst")p) by (unfold entry,has_word;cbn [set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
destruct(returning_list_header entry z p val (proj1 M) D Fit Run) as (k & Bound & -> & G & Mem).
destruct(advance_by_width _ _ _ _ _ P Advance) as (Ptr & Gt & Mt).
exists k;split;[exact Bound|split;[exact Ptr|split;[exact(eq_trans Gt G)|intros a H;rewrite Mt;apply Mem;exact H]]].
Qed.
End Qz5ff.
