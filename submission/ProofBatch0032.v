From Candidate Require Import ProofBatch0021 ProofBatch0000 ProofBatch0002 ProofBatch0003 ProofBatch0012 ProofBatch0004 ProofBatch0029 ProofBatch0028 ProofBatch0001 ProofBatch0005 ProofBatch0009 ProofBatch0031 ProofBatch0010 ProofBatch0020 ProofBatch0018 ProofBatch0013 ProofBatch0011 ProofBatch0006 ProofBatch0007 ProofBatch0025 ProofBatch0014 ProofBatch0008 ProofBatch0030 ProofBatch0023 ProofBatch0024 ProofBatch0026 ProofBatch0027.
From Galette Require Base Classical.
From Galette.HOL.src.n_bit Require words alignment.
From Galette.HOL.src.n_bit.words Require lemmas.
From Galette.HOL.src.finite_maps Require finite_map alist.
From Galette.HOL.src.string Require string.
From Galette.HOL.src.list.src.list Require extra.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.cakeml.pancake Require panLang.
From Galette.cakeml.pancake.semantics Require panSem panProps.
From InitE.Guest Require Ast.
From Galette.cakeml.compiler.encoders.asm Require asm.
From Galette.HOL.src.coretypes Require option.
From InitE.InitE Require Parameters SourceSemantics.
From Galette.cakeml.compiler.backend.proofs Require stack_removeProof.

Module Qz400.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map alist.
Import string.
Import extra.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz2a0 Qz3 Qz1 Qz5 Qz4b Qz63 Qz191 Qz93.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Definition allocate_global_bytes key size:prog 64:=
Call(Some(Some(Global,key),None))(strlit "alloc")[Const(n2w size)].
Lemma allocate_global_layout {F} (s t:state 64 F) key size hp:
code s=guest_table ->FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->
w2n hp<=w2n heap_limit ->size<dimword 64 ->evaluate(allocate_global_bytes key size,s)=(None,t) ->
let next:=heap_next hp(n2w size) in
w2n hp+size<=w2n next /\w2n next<=w2n heap_limit /\aligned 3 next /\
globals t=(globals s |+ (strlit "heap_ptr",ValWord next)) |+ (key,ValWord hp).
Proof.
intros C Hp Hi Fit E;unfold allocate_global_bytes in E;rewrite evaluate_eqn in E;cbn [evaluate_body OPT_MMAP eval option.OPTION_BIND] in E.
destruct(lookup_code _ _ _) as [[pc [ls sh]]|] eqn:L;[|discriminate E];destruct(clock s=?0);[discriminate E|];rewrite fix_clock_evaluate in E.
destruct(evaluate(pc,set_locals ls(dec_clock s))) as [[r|] z] eqn:B;[destruct r|];try discriminate E.
destruct(negb _) in E;[discriminate E|];destruct(is_valid_value _ _ _ _) in E;[injection E as <-|discriminate E].
unfold lookup_code in L;rewrite C,alloc_lookup_fields in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of B with evaluate(_,?a)=_=>set(entry:=a) in * end.
assert(Bytes:has_word entry(strlit "n")(n2w size)) by (unfold entry,has_word;cbn [set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
destruct(heap_alloc_return entry z _ _ C Bytes B) as (base & At & Room & Lim & -> & Mem & G).
change(FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord base)) in At;rewrite Hp in At;injection At as <-.
specialize(Room Hi);rewrite w2n_n2w,N.mod_small in Room by exact Fit.
split;[exact Room|split;[exact Lim|split;[apply aligned_align|]]].
change ((globals z |+ (key,ValWord hp))=((globals s |+ (strlit "heap_ptr",ValWord(heap_next hp(n2w size)))) |+ (key,ValWord hp)));rewrite G;reflexivity.
Qed.
Definition init_constants:=match function_body guestFn_keccak_init with Seq _ (Seq _ (Seq _ p))=>p|_=>Skip end.
Definition keccak_scratch_layout {F} (s:state 64 F) (st pad frontier:word 64):=
FLOOKUP(globals s)(strlit "keccak_st")=Some(ValWord st) /\
FLOOKUP(globals s)(strlit "keccak_pad")=Some(ValWord pad) /\
aligned 3 st /\aligned 3 pad /\w2n st+200<=w2n pad /\w2n pad+136<=w2n frontier.
Theorem keccak_init_layout {F} (s t:state 64 F) hp ret:
code s=guest_table ->FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->
w2n hp<=w2n heap_limit ->evaluate(function_body guestFn_keccak_init,s)=(Some(panSem.Return ret),t) ->
let st:=heap_next hp(n2w 192) in let pad:=heap_next st(n2w 200) in let frontier:=heap_next pad(n2w 136) in
keccak_scratch_layout t st pad frontier /\
FLOOKUP(globals t)(strlit "heap_ptr")=Some(ValWord frontier) /\w2n hp+192<=w2n st.
Proof.
intros C Hp Hi E st pad frontier.
change(evaluate(Seq(allocate_global_bytes(strlit "keccak_rc")192)(Seq(allocate_global_bytes(strlit "keccak_st")200)
(Seq(allocate_global_bytes(strlit "keccak_pad")136)init_constants)),s)=(Some(panSem.Return ret),t)) in E.
destruct(returning_sequence (allocate_global_bytes(strlit "keccak_rc")192) _ s t ret eq_refl E) as (a & Rc & E1).
destruct(returning_sequence (allocate_global_bytes(strlit "keccak_st")200) _ a t ret eq_refl E1) as (b & State & E2).
destruct(returning_sequence (allocate_global_bytes(strlit "keccak_pad")136) _ b t ret eq_refl E2) as (c & Pad & End).
destruct(allocate_global_layout s a _ 192 hp C Hp Hi eq_refl Rc) as (R1 & Hi1 & Al1 & G1).
assert(Ca:code a=guest_table) by exact(eq_trans(evaluate_code_invariant _ _ _ _ Rc) C).
assert(Ha:FLOOKUP(globals a)(strlit "heap_ptr")=Some(ValWord st)) by (rewrite G1,!FLOOKUP_UPDATE;reflexivity).
destruct(allocate_global_layout a b _ 200 st Ca Ha Hi1 eq_refl State) as (R2 & Hi2 & Al2 & G2).
assert(Cb:code b=guest_table) by exact(eq_trans(evaluate_code_invariant _ _ _ _ State) Ca).
assert(Hb:FLOOKUP(globals b)(strlit "heap_ptr")=Some(ValWord pad)) by (rewrite G2,!FLOOKUP_UPDATE;reflexivity).
destruct(allocate_global_layout b c _ 136 pad Cb Hb Hi2 eq_refl Pad) as (R3 & Hi3 & Al3 & G3).
assert(Cc:code c=guest_table) by exact(eq_trans(evaluate_code_invariant _ _ _ _ Pad) Cb).
assert(G:globals t=globals c).
{ eapply(globals_check_sound (fun _=>false) _ init_constants eq_refl c t _ Cc End).
Unshelve. intros f H;discriminate H. }
unfold keccak_scratch_layout;rewrite G,G3,G2,!FLOOKUP_UPDATE;repeat split;assumption || reflexivity.
Qed.
End Qz400.

Module Qz401.
Import Base Classical.
Import words.
Import lemmas.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qz3a3 Qz39b Qz46 Qz3 Qz5 Qz1.
Open Scope N_scope.
Import Qz25 Qz1b Qz7 Qz3e Qz7f Qz4c Qz4d Qza5 Qz6f Qz3c Qz60 Qz49 Qza8 Qz131 Qz2a0 Qz191 Qz17.
Import asm.
Import alist finite_map.
Import panProps.
Local Opaque evaluate.
Import Qz3f8 Qz26 Qz8c Qz387 Qz6.
Import Qz3f9 Qz14f Qza4 Qz19f Qz29f.
Import Qz3fa Qz29a Qz29c Qz29b ProtectedGlobal Qz2a5 Qza3 Qz7f Qz4d Qz46.
Import alignment.
Import Qz3fc Qz63.
Import Qz3fd Qz5.
Import Qz3fe Qz3ff Qz3b2 Qz1ad Qz3ac Qz1a2 Qz3af Qz3b0 Qz39b Qz4b Qza6 Qz17e.
Lemma keccak_call_preserves_frame {F} (s t:state 64 F) src len dst st pad out n:
code s=guest_table ->FLOOKUP(globals s)(strlit "keccak_st")=Some(ValWord st) ->
FLOOKUP(globals s)(strlit "keccak_pad")=Some(ValWord pad) ->
eval s dst=Some(ValWord out) ->eval s len=Some(ValWord(n2w n)) ->
n+136<dimword 64 ->aligned 3 st ->aligned 3 pad ->w2n st+200<=dimword 64 ->
w2n pad+136<=dimword 64 ->w2n out+32<=dimword 64 ->
evaluate(discard "keccak256"[src;len;dst],s)=(None,t) ->
forall frame,hash_permissions frame st pad out ->holds frame(memory s) ->holds frame(memory t).
Proof.
intros C St Pad Out Nw Fit As Ap Rs Rp Ro E frame P Own.
destruct(ordinary_call_exit _ _ _ _ _ E Logic.I) as (vs & pc & ls & sh & rv & mid & Args & L & R & _ & ->).
cbn [extra.OPT_MMAP] in Args;rewrite Out,Nw in Args;destruct(eval s src) as [v|];[injection Args as <-|discriminate Args].
assert(Fn:FLOOKUP guest_table(strlit "keccak256")=Some([(strlit "p",One);(strlit "n",One);(strlit "out",One)],(hash_body,One))) by (vm_compute;reflexivity).
unfold lookup_code in L;rewrite C,Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of R with evaluate(_,?entry)=_=>refine(keccak256_preserves_frame entry mid st pad out n rv C St Pad _ _ Fit As Ap Rs Rp Ro R frame P Own) end.
all:unfold has_word;cbn [set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity.
Qed.
Definition address_hash:=discard "keccak256"[Op Add[local_arg "pubkey65";panLang.Const(n2w 1)];panLang.Const(n2w 64);local_arg "h"].
Definition address_copy:=discard "memcpy"[local_arg "out20";Op Add[local_arg "h";panLang.Const(n2w 12)];panLang.Const(n2w 20)].
Definition address_release:=discard "heap_release"[local_arg "mark"].
Definition address_finish:=Seq address_hash(Seq address_copy(Seq address_release(panLang.Return(panLang.Const(n2w 0))))).


Theorem sender_address_preserves_frame {F} (s t:state 64 F) hp out st pad ret:
code s=guest_table ->FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->
FLOOKUP(globals s)(strlit "keccak_st")=Some(ValWord st) ->
FLOOKUP(globals s)(strlit "keccak_pad")=Some(ValWord pad) ->
has_word s(strlit "out20")out ->w2n hp<=w2n heap_limit ->
aligned 3 st ->aligned 3 pad ->w2n st+200<=dimword 64 ->
w2n pad+136<=dimword 64 ->w2n out+20<=dimword 64 ->
evaluate(function_body guestFn_sender_address_from_public_key,s)=(Some(panSem.Return ret),t) ->
forall frame,hash_permissions frame st pad hp ->
disjoint_cells(cells frame)(overlaps_bytes(w2n out)20) ->holds frame(memory s) ->holds frame(memory t).
Proof.
intros C Hp St Pad Out Hi As Ap Rs Rp Ro E frame P D Own.
destruct(returned_bind_state _ _ _ _ _ _ _ _ E) as (v0 & p0 & ls0 & sh0 & mark & z0 & t0 & _ & L0 & Mark & E0 & ->).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ C heap_mark_entry L0) as ->.
destruct(encoding_return (set_locals ls0(dec_clock s)) z0 (Var Global(strlit "heap_ptr")) hp mark Hp Mark) as (-> & ->).
lazymatch type of E0 with evaluate(_,?a)=_=>set(m:=a) in * end.
destruct(returned_bind_state _ _ _ _ _ _ _ _ E0) as (vs & p1 & ls1 & sh1 & tmp & z1 & t1 & [= <-] & L1 & Allocate & E1 & ->).
unfold lookup_code in L1;rewrite (C:code m=guest_table),alloc_lookup_fields in L1;destruct(_ && _)%bool in L1;[injection L1 as <- <- <-|discriminate L1].
lazymatch type of Allocate with evaluate(_,?a)=_=>set(alloc:=a) in * end.
assert(Bytes:has_word alloc(strlit "n")(n2w 32)) by (unfold alloc,has_word;cbn [set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
destruct(heap_alloc_return alloc z1 _ tmp C Bytes Allocate) as (base & At & Room & Lim & -> & Mem1 & Gl1).
change(FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord base)) in At;rewrite Hp in At;injection At as <-.
lazymatch type of E1 with evaluate(_,?a)=_=>set(entry:=a) in * end.
assert(Ch:code entry=guest_table) by exact(eq_trans(evaluate_code_invariant _ _ _ _ Allocate) C).
assert(H:has_word entry(strlit "h")hp) by (unfold entry,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Room32:w2n hp+32<=dimword 64) by (specialize(Room Hi);change(w2n hp+32<=w2n(heap_next hp(n2w 32))) in Room;pose proof(w2n_lt(heap_next hp(n2w 32)));lia).
change(evaluate(address_finish,entry)=(Some(panSem.Return ret),t1)) in E1.
destruct(returning_sequence address_hash _ entry t1 ret eq_refl E1) as (u & Hash & E2).
assert(Sg:FLOOKUP(globals entry)(strlit "keccak_st")=Some(ValWord st)) by (change(globals entry) with (globals z1);rewrite Gl1,FLOOKUP_UPDATE;exact St).
assert(Pg:FLOOKUP(globals entry)(strlit "keccak_pad")=Some(ValWord pad)) by (change(globals entry) with (globals z1);rewrite Gl1,FLOOKUP_UPDATE;exact Pad).
assert(Own1:holds frame(memory entry)) by (change(memory entry) with (memory z1);rewrite Mem1;exact Own).
pose proof(keccak_call_preserves_frame entry u (Op Add[local_arg "pubkey65";panLang.Const(n2w 1)]) (panLang.Const(n2w 64)) (local_arg "h") st pad hp 64 Ch Sg Pg H eq_refl eq_refl As Ap Rs Rp Room32 Hash frame P Own1) as Hu.
destruct(returning_sequence address_copy _ u t1 ret eq_refl E2) as (v & Copy & E3).
assert(Cu:code u=guest_table) by exact(eq_trans(evaluate_code_invariant _ _ _ _ Hash) Ch).
assert(Ou:has_word u(strlit "out20")out) by (unfold has_word;rewrite(discard_call_locals _ _ _ _ Hash);unfold entry,m;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Out).
pose proof(Qz3fa.copy_call_range u v (local_arg "out20") (Op Add[local_arg "h";panLang.Const(n2w 12)]) (panLang.Const(n2w 20)) out 20 Cu Ou eq_refl eq_refl Ro Copy) as W.
pose proof(frame_byte_range u v _ _ W frame D Hu) as Hv.
destruct(returning_sequence address_release _ v t1 ret eq_refl E3) as (z & Release & End).
destruct(ordinary_call_exit _ _ _ _ _ Release Logic.I) as (vs & pc & ls & sh & rv & last & Args & L & Run & _ & ->).
assert(Cv:code v=guest_table) by exact(eq_trans(evaluate_code_invariant _ _ _ _ Copy) Cu).
assert(Saved:has_word v(strlit "mark")hp) by (unfold has_word;rewrite(discard_call_locals _ _ _ _ Copy),(discard_call_locals _ _ _ _ Hash);unfold entry,m;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
cbn [extra.OPT_MMAP eval local_arg] in Args;rewrite Saved in Args;injection Args as <-.
unfold lookup_code in L;rewrite Cv,heap_release_entry in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Run with evaluate(_,?a)=_=>set(rel:=a) in * end.
assert(Arg:has_word rel(strlit "m")hp) by (unfold rel,has_word;cbn [set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
destruct(release_heap_state rel last hp rv Arg Run) as (_ & Mem).
destruct(encoding_return (set_locals(locals v)last) t1 (panLang.Const(n2w 0)) (n2w 0) ret eq_refl End) as (-> & ->).
change(holds frame(memory last));rewrite Mem;exact Hv.
Qed.

Import Qz400.
Corollary sender_address_preserves_allocated_frame {F} (s t:state 64 F) hp out st pad frontier ret:
code s=guest_table ->FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->
keccak_scratch_layout s st pad frontier ->has_word s(strlit "out20")out ->
w2n hp<=w2n heap_limit ->w2n out+20<=dimword 64 ->
evaluate(function_body guestFn_sender_address_from_public_key,s)=(Some(panSem.Return ret),t) ->
forall frame,(forall a,cells frame a ->w2n frontier<=w2n a) ->owned_below frame hp ->
disjoint_cells(cells frame)(overlaps_bytes(w2n out)20) ->holds frame(memory s) ->holds frame(memory t).
Proof.
intros C Hp (St & Pad & As & Ap & Left & Right) Out Hi Fit E frame Above Below D Own.
pose proof(w2n_lt frontier) as Bound.
refine(sender_address_preserves_frame s t hp out st pad ret C Hp St Pad Out Hi As Ap ltac:(lia) ltac:(lia) Fit E frame _ D Own).
unfold hash_permissions,disjoint_cells,overlaps_bytes;repeat split;intros a Cell [L R];
specialize(Above a Cell);specialize(Below a Cell);lia.
Qed.
End Qz401.

Module Qz402.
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
Import Qz3e Qz3d8 Qz3d7 Qz3d4 Qz3d5 Qz3d6.
Local Opaque header_width.
Import Qz3da.
Import Qz3db Qz3d9 Qz3dc.
Import Qz3dd.
Import Qz3de Qz3ba.
Import alignment.
Import Qz3df.
Import Qz3e0 Qz3e2 Qz3e1 Qz3ac.
Import Qz3e3.
Import Qz3fb Qz3fa Qz7.
Import Qz401 Qz3fc Qz39b.
Definition cached_hash_tail:=match function_body guestFn_node_hash_cached with
|Dec _ _ _ (Seq _ (Seq _ (DecCall _ _ _ _ p)))=>p|_=>panLang.Skip end.
Theorem hash_cache_published {F} (s t:state 64 F) node dst st pad n ret:
code s=guest_table ->FLOOKUP(globals s)(strlit "keccak_st")=Some(ValWord st) ->
FLOOKUP(globals s)(strlit "keccak_pad")=Some(ValWord pad) ->
has_word s(strlit "node")node ->has_word s(strlit "h")dst ->
eval s(leaf_field 16)=Some(ValWord(n2w n)) ->n+136<dimword 64 ->aligned 3 st ->aligned 3 pad ->
w2n st+200<=dimword 64 ->w2n pad+136<=dimword 64 ->w2n dst+32<=dimword 64 ->
evaluate(cached_hash_tail,s)=(Some(panSem.Return ret),t) ->
ret=ValWord dst /\memory t(node+n2w 24)%w=panSem.Word dst /\
forall frame,hash_permissions frame st pad dst ->~cells frame(node+n2w 24)%w ->holds frame(memory s) ->holds frame(memory t).
Proof.
intros C St Pad Node Dst Len Fit As Ap Rs Rp Ro E.
lazymatch type of E with evaluate(?body,_)=_=>unfold cached_hash_tail in E end.
lazymatch type of E with evaluate(_,?src)=_=>change(evaluate(Seq(discard "keccak256"[leaf_field 8;leaf_field 16;Var Local(strlit "h")])
(Seq(panLang.Store(increment(strlit "node")(n2w 24))(Var Local(strlit "h")))(panLang.Return(Var Local(strlit "h")))),src)=(Some(panSem.Return ret),t)) in E end.
lazymatch type of E with evaluate(Seq ?p ?q,_)=_=>destruct(returning_sequence p q _ _ _ eq_refl E) as (u & Hash & Tail);
pose proof(framed_sound (strlit "node") p eq_refl s u _ Hash Logic.I) as LN;
pose proof(framed_sound (strlit "h") p eq_refl s u _ Hash Logic.I) as LD end.
destruct(return_after_store _ _ _ _ _ _ Tail) as (v & Store & Done).
assert(Nu:has_word u(strlit "node")node) by(unfold has_word;rewrite LN;exact Node).
assert(Du:has_word u(strlit "h")dst) by(unfold has_word;rewrite LD;exact Dst).
destruct(stored_word u v _ (Var Local(strlit "h")) _ dst (increment_eval u _ _ _ Nu) Du Store) as (_ & W & Away).
pose proof(proj1(store_keeps_bindings _ _ _ _ Store)) as Lv.
assert(Dv:eval v(Var Local(strlit "h"))=Some(ValWord dst)) by(cbn [eval];rewrite Lv;exact Du).
destruct(encoding_return v t _ _ _ Dv Done) as [-> ->].
split;[reflexivity|split;[exact W|]].
intros frame Perm Sep Own;apply(holds_local frame(memory u));[intros a Ha;apply Away;intro Eq;subst a;contradiction|].
exact(keccak_call_preserves_frame s u (leaf_field 8)(leaf_field 16)(Var Local(strlit "h")) st pad dst n C St Pad Dst Len Fit As Ap Rs Rp Ro Hash frame Perm Own).
Qed.
End Qz402.

Module Qz403.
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
Import Qz3e Qz3d8 Qz3d7 Qz3d4 Qz3d5 Qz3d6.
Local Opaque header_width.
Import Qz3da.
Import Qz3db Qz3d9 Qz3dc.
Import Qz3dd.
Import Qz3de Qz3ba.
Import alignment.
Import Qz3df.
Import Qz3e0 Qz3e2 Qz3e1 Qz3ac.
Import Qz3e3.
Import Qz3fa Qz7.
Import Qz401 Qz3fc Qz39b.
Import Qz2f9 Qz402 Qz3fb Qz9b Qz3bd.
Theorem cached_hash_frame {F} (s t:state 64 F) node hp st pad n ret:
mapped s ->FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->w2n hp<=w2n heap_limit ->
FLOOKUP(globals s)(strlit "keccak_st")=Some(ValWord st) ->FLOOKUP(globals s)(strlit "keccak_pad")=Some(ValWord pad) ->
aligned 3 st ->aligned 3 pad ->w2n st+200<=dimword 64 ->w2n pad+136<=dimword 64 ->
has_word s(strlit "node")node ->eval s(leaf_field 16)=Some(ValWord(n2w n)) ->n+136<dimword 64 ->
evaluate(function_body guestFn_node_hash_cached,s)=(Some(panSem.Return ret),t) ->
exists hash,ret=ValWord hash /\forall frame,(w2n hp+32<=w2n heap_limit ->hash_permissions frame st pad hp) ->
~cells frame(node+n2w 24)%w ->holds frame(memory s) ->holds frame(memory t).
Proof.
intros Map Hp Fit St Pad As Ap Rs Rp Node Len Size Run.
destruct(returned_decl _ _ _ _ _ _ _ Run) as (v & last & Read & Body & ->).
destruct(scalar_load_word _ _ _ Read) as (cached & ->).
lazymatch type of Body with evaluate(Seq(If ?g ?early _) ?later,?st)=_=>set(entry:=st) in *;
destruct(guarded_returns entry last g early later ret eq_refl Body) as (w & G & More) end.
assert(K:has_word entry(strlit "cached")cached) by(unfold entry,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
cbn [eval] in G;rewrite K in G;cbn [ValWord asm.word_cmp] in G;destruct(bool_decide(cached=n2w 0)) eqn:Z;injection G as <-.
- lazymatch type of More with context[evaluate(Seq ?guard (DecCall ?key ?sh ?fn ?args ?tail),_)] =>
change(evaluate(Seq guard (DecCall key sh fn args tail),entry)=(Some(panSem.Return ret),last)) in More;
destruct(seq_return_after guard _ _ _ _ (fun a b v R=>ordinary_or_raise_sound guard eq_refl a b (Some(panSem.Return v)) R) More) as (mid & Test & AllocBody) end.
apply mpt_fail_guard in Test;[subst mid|exact(proj1 Map)].
destruct(returned_bind_state _ _ _ _ _ _ _ _ AllocBody) as (vs & pc & ls & rt & rv & z & fin & [= <-] & L & Alloc & Tail & ->).
change(lookup_code(code s)(strlit "alloc")[ValWord(n2w 32)]=Some(pc,(ls,rt))) in L;rewrite(proj1 Map) in L.
destruct(unary_entry_value _ _ _ _ _ _ _ _ alloc_lookup_fields L) as (arg & [= <-] & A & ->).
pose proof(evaluate_code_invariant _ _ _ _ Alloc) as Cz;pose proof(proj1(evaluate_invariants _ _ _ _ Alloc)) as Dz.
apply(heap_alloc_return _ _ (n2w 32) _) in Alloc;[|exact(proj1 Map)|exact A].
destruct Alloc as (p & Gp & Room & Lim & -> & Mem & Glob).
change(FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord p)) in Gp;rewrite Hp in Gp;injection Gp as <-.
specialize(Room Fit);change(w2n hp+32<=w2n(heap_next hp(n2w 32))) in Room.
lazymatch type of Tail with evaluate(_,?st)=_=>set(out:=st) in Tail end.
assert(Keys:has_word out(strlit "node")node /\has_word out(strlit "h")hp).
{ unfold out,entry,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto. }
assert(Ost:FLOOKUP(globals out)(strlit "keccak_st")=Some(ValWord st)) by(change(globals out) with(globals z);rewrite Glob,FLOOKUP_UPDATE;exact St).
assert(Opad:FLOOKUP(globals out)(strlit "keccak_pad")=Some(ValWord pad)) by(change(globals out) with(globals z);rewrite Glob,FLOOKUP_UPDATE;exact Pad).
assert(LenOut:eval out(leaf_field 16)=Some(ValWord(n2w n))).
{ rewrite(leaf_field_frame s out node 16 Node (proj1 Keys) Dz);[exact Len|exact(f_equal(fun m=>m(node+n2w 16)%w)Mem)]. }
destruct(hash_cache_published out fin node hp st pad n ret (eq_trans Cz(proj1 Map)) Ost Opad (proj1 Keys)(proj2 Keys)
LenOut Size As Ap Rs Rp ltac:(pose proof(w2n_lt heap_limit);lia) Tail) as (-> & W & Keep).
exists hp;split;[reflexivity|];intros frame Perm Sep Own;apply(Keep frame (Perm ltac:(lia)) Sep).
change(holds frame(memory z));rewrite Mem;exact Own.
- change(evaluate(panLang.Return(Var Local(strlit "cached")),entry)=(Some(panSem.Return ret),last)) in More.
destruct(encoding_return entry last (Var Local(strlit "cached")) cached ret K More) as [-> ->].
exists cached;split;[reflexivity|intros;assumption].
Qed.
End Qz403.

Module Qz404.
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
Import Qz3e Qz3d8 Qz3d7 Qz3d4 Qz3d5 Qz3d6.
Local Opaque header_width.
Import Qz3da.
Import Qz3db Qz3d9 Qz3dc.
Import Qz3dd.
Import Qz3de Qz3ba.
Import alignment.
Import Qz3df.
Import Qz3e0 Qz3e2 Qz3e1 Qz3ac.
Import Qz3e3.
Import Qz3fb Qz3fa Qz7.
Definition hash_reference_output (src:exp 64):prog 64:=
Seq(StoreByte(Var Local(strlit "dst"))(panLang.Const(n2w 160)))
(Seq(discard "memcpy"[increment(strlit "dst")(n2w 1);src;panLang.Const(n2w 32)])(panLang.Return(panLang.Const(n2w 33)))).
Theorem digest_reference_footprint {F} (s t:state 64 F) dst src ret:
code s=guest_table ->has_word s(strlit "dst")dst ->w2n dst+33<=dimword 64 ->
evaluate(hash_reference_output src,s)=(Some(panSem.Return ret),t) ->
ret=ValWord(n2w 33) /\unchanged_around_bytes s t (w2n dst) 33.
Proof.
intros C Dst Room Run;unfold hash_reference_output in Run;
destruct(after_byte_store _ _ _ _ _ _ Run) as (u & Lead & Tail).
lazymatch type of Tail with evaluate(Seq ?p ?q,_)=_=>destruct(returning_sequence p q _ _ _ eq_refl Tail) as (v & Copy & Ret) end.
destruct(byte_write_range (Var Local(strlit "dst")) _ s u dst (w2n dst) 1 Dst ltac:(lia) Lead) as (Loc & _ & Frame).
assert(Du:has_word u(strlit "dst")dst) by(unfold has_word;rewrite Loc;exact Dst).
assert(Offset:w2n(dst+n2w 1)%w=w2n dst+1) by(apply frame_slot_offset;lia).
pose proof(Qz3fa.copy_call_range u v (increment(strlit "dst")(n2w 1)) src (panLang.Const(n2w 32)) (dst+n2w 1)%w 32 (eq_trans(evaluate_code_invariant _ _ _ _ Lead) C)
(increment_eval _ _ _ _ Du) eq_refl ltac:(vm_compute;reflexivity) ltac:(rewrite Offset;lia) Copy) as Bytes.
destruct(encoding_return v t (panLang.Const(n2w 33)) (n2w 33) ret eq_refl Ret) as [-> ->];split;[reflexivity|].
intros a Away;change(memory v a=memory s a);rewrite Bytes by(rewrite Offset;lia);apply Frame;lia.
Qed.
Theorem empty_reference_footprint {F} (s t:state 64 F) dst ret:
has_word s(strlit "child")(n2w 0) ->has_word s(strlit "dst")dst ->
evaluate(function_body guestFn_node_write_ref,s)=(Some(panSem.Return ret),t) ->
ret=ValWord(n2w 1) /\unchanged_around_bytes s t (w2n dst) 1.
Proof.
intros Child Dst Run;cbv [function_body guestFn_node_write_ref body] in Run.
lazymatch type of Run with evaluate(Seq(If ?g ?p _) ?q,_)=_=>destruct(guarded_returns s t g p q ret eq_refl Run) as (w & G & Out) end.
rewrite(zero_guard_local _ _ _ _ Child G) in Out;cbn [bool_decide negb] in Out.
change(evaluate(Seq(StoreByte(Var Local(strlit "dst"))(panLang.Const(n2w 128)))(panLang.Return(panLang.Const(n2w 1))),s)=(Some(panSem.Return ret),t)) in Out.
destruct(after_byte_store _ _ _ _ _ _ Out) as (u & Store & Done).
destruct(byte_write_range (Var Local(strlit "dst")) _ s u dst (w2n dst) 1 Dst ltac:(lia) Store) as (_ & _ & Frame).
destruct(encoding_return u t (panLang.Const(n2w 1)) (n2w 1) ret eq_refl Done) as [-> ->];split;[reflexivity|exact Frame].
Qed.
End Qz404.

Module Qz405.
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
Import Qz3e Qz3d8 Qz3d7 Qz3d4 Qz3d5 Qz3d6.
Local Opaque header_width.
Import Qz3da.
Import Qz3db Qz3d9 Qz3dc.
Import Qz3dd.
Import Qz3de Qz3ba.
Import alignment.
Import Qz3df.
Import Qz3e0 Qz3e2 Qz3e1 Qz3ac.
Import Qz3e3.
Import Qz3fb Qz3fa Qz7.
Import Qz9b Qz404 Qz3bd Qz3b7 Qz30c.
Theorem simple_reference_frame {F} (s t:state 64 F) child tag len dst ret:code s=guest_table ->
has_word s(strlit "child")child ->has_word s(strlit "dst")dst ->
memory s child=panSem.Word tag ->memory s(child+n2w 16)%w=panSem.Word len ->
child=n2w 0 \/tag=n2w 0 \/(len<+n2w 32)%w=true ->w2n dst+33<=dimword 64 ->
evaluate(function_body guestFn_node_write_ref,s)=(Some(panSem.Return ret),t) ->
ret=ValWord(ref_model child tag len) /\unchanged_around_bytes s t (w2n dst)(w2n(ref_model child tag len)).
Proof.
intros C Child Dst Tag Len Small Room Run;split;[exact(written_reference_model s t child tag len ret C Child Tag Len Run)|].
unfold ref_model;destruct(bool_decide(child=n2w 0)) eqn:Z.
- apply bool_decide_spec in Z;subst child;exact(proj2(empty_reference_footprint s t dst ret Child Dst Run)).
- cbv [function_body guestFn_node_write_ref body] in Run.
lazymatch type of Run with evaluate(Seq(If ?g ?p _) ?q,_)=_=>destruct(guarded_returns s t g p q _ eq_refl Run) as (w1 & G1 & R1) end.
rewrite(zero_guard_local _ _ _ _ Child G1),Z in R1;cbn [negb] in R1.
lazymatch type of R1 with evaluate(Seq(If ?g ?p _) ?q,_)=_=>destruct(guarded_returns s t g p q _ eq_refl R1) as (w2 & G2 & R2) end.
assert(Tag0:memory s(child+n2w 0)%w=panSem.Word tag) by(rewrite(proj1 WORD_ADD_0);exact Tag).
rewrite(zero_guard_field s _ child 0 tag w2 Child Tag0 G2) in R2.
unfold reference_word;destruct(bool_decide(tag=n2w 0)) eqn:Hash;cbn [negb] in R2.
+ exact(proj2(digest_reference_footprint s t dst (panLang.Load One(increment(strlit "child")(n2w 24))) ret C Dst Room R2)).
+ destruct Small as [Eq|[Eq|Inline]];[subst child;discriminate Z|subst tag;discriminate Hash|rewrite Inline].
lazymatch type of R2 with evaluate(Seq ?p ?q,_)=_=>destruct(seq_return_after p q _ _ _ (fun a b v R=>ordinary_or_raise_sound p eq_refl a b (Some(panSem.Return v)) R) R2) as (mid & Guard & Rest) end.
apply mpt_fail_guard in Guard;[subst mid|exact C].
destruct(returned_decl _ _ _ _ _ _ _ Rest) as (rp & u & _ & Next & ->).
destruct(returned_decl _ _ _ _ _ _ _ Next) as (v & last & Read & Choice & ->).
lazymatch type of Read with eval ?st _=_=>set(saved:=st) in * end.
assert(Ch:has_word saved(strlit "child")child) by(unfold saved,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Child).
destruct(scalar_load_word _ _ _ Read) as (got & ->);pose proof(finish_field_word saved _ child 16 len got Ch Len Read) as ->.
lazymatch type of Choice with evaluate(Seq(If ?g ?p _) ?q,?st)=_=>set(entry:=st) in *;
destruct(guarded_returns entry _ g p q _ eq_refl Choice) as (w & G & Out) end.
assert(Keys:has_word entry(strlit "rl")len /\has_word entry(strlit "dst")dst).
{ unfold entry,saved,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto. }
cbn [eval] in G;rewrite(proj1 Keys) in G;cbn [ValWord asm.word_cmp] in G;rewrite Inline in G;injection G as <-.
lazymatch type of Out with context[evaluate(Seq ?p (panLang.Return(Var Local _)),_)] =>
change(evaluate(Seq p (panLang.Return(Var Local(strlit "rl"))),entry)=(Some(panSem.Return ret),last)) in Out;
destruct(returning_sequence p _ _ _ _ eq_refl Out) as (z & Copy & Ret) end.
assert(L:eval entry(Var Local(strlit "rl"))=Some(ValWord(n2w(w2n len)))) by (rewrite n2w_w2n;exact(proj1 Keys)).
apply WORD_LO in Inline;change(w2n len<32) in Inline.
pose proof(Qz3fa.copy_call_range entry z (Var Local(strlit "dst")) (Var Local(strlit "rp")) (Var Local(strlit "rl")) dst (w2n len)
C (proj2 Keys) L ltac:(change(dimword 64) with 18446744073709551616;lia) ltac:(lia) Copy) as Range.
rewrite evaluate_eqn in Ret;cbn [evaluate_body] in Ret;destruct(eval z _) as [rv|];[|discriminate];destruct(_<=?_) in Ret;[injection Ret as _ <-|discriminate].
exact Range.
Qed.
End Qz405.

Module Qz406.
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
Import Qz3e Qz3d8 Qz3d7 Qz3d4 Qz3d5 Qz3d6.
Local Opaque header_width.
Import Qz3da.
Import Qz3db Qz3d9 Qz3dc.
Import Qz3dd.
Import Qz3de Qz3ba.
Import alignment.
Import Qz3df.
Import Qz3e0 Qz3e2 Qz3e1 Qz3ac.
Import Qz3e3.
Import Qz3fa Qz7.
Import Qz401 Qz3fc Qz39b.
Import Qz2f9 Qz402 Qz3fb Qz9b Qz3bd.
Import Qz403 Qz404.
Definition large_ref_output:=DecCall(strlit "h")One(strlit "node_hash_cached")[Var Local(strlit "child")]
(hash_reference_output(Var Local(strlit "h"))).
Theorem large_reference_frame {F} (s t:state 64 F) child dst hp st pad n ret:
mapped s ->FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->w2n hp<=w2n heap_limit ->
FLOOKUP(globals s)(strlit "keccak_st")=Some(ValWord st) ->FLOOKUP(globals s)(strlit "keccak_pad")=Some(ValWord pad) ->
aligned 3 st ->aligned 3 pad ->w2n st+200<=dimword 64 ->w2n pad+136<=dimword 64 ->
has_word s(strlit "child")child ->has_word s(strlit "dst")dst ->w2n dst+33<=dimword 64 ->
memory s(child+n2w 16)%w=panSem.Word(n2w n) ->memaddrs s(child+n2w 16)%w ->n+136<dimword 64 ->
evaluate(large_ref_output,s)=(Some(panSem.Return ret),t) ->
ret=ValWord(n2w 33) /\forall frame,(w2n hp+32<=w2n heap_limit ->hash_permissions frame st pad hp) ->~cells frame(child+n2w 24)%w ->
disjoint_cells(cells frame)(overlaps_bytes(w2n dst)33) ->holds frame(memory s) ->holds frame(memory t).
Proof.
intros Map Hp Fit St Pad As Ap Rs Rp Ch Dst Room Cell Dom Size Run.
destruct(returned_bind_state _ _ _ _ _ _ _ _ Run) as (vs & pc & ls & rt & v & z & fin & A & L & Hash & Write & ->).
cbn [extra.OPT_MMAP eval] in A;rewrite Ch in A;injection A as <-.
assert(Fn:FLOOKUP guest_table(strlit "node_hash_cached")=Some([(strlit "node",One)],(function_body guestFn_node_hash_cached,One))) by(vm_compute;reflexivity).
rewrite(proj1 Map) in L;destruct(unary_entry_value _ _ _ _ _ _ _ _ Fn L) as (a & [= <-] & Arg & ->).
lazymatch type of Hash with evaluate(_,?st)=_=>set(entry:=st) in Hash end.
assert(Len:eval entry(leaf_field 16)=Some(ValWord(n2w n))).
{ unfold leaf_field;cbn [eval];rewrite(increment_eval entry _ _ (n2w 16) Arg).
cbn [ValWord mem_load mem_load_f];change(memaddrs entry) with(memaddrs s);change(memory entry) with(memory s);
destruct(classical_dec _);[rewrite Cell;reflexivity|contradiction]. }
pose proof(evaluate_code_invariant _ _ _ _ Hash) as Cz.
destruct(cached_hash_frame entry z child hp st pad n v Map Hp Fit St Pad As Ap Rs Rp Arg Len Size Hash) as (h & -> & Keep).
lazymatch type of Write with evaluate(_,?st)=_=>set(out:=st) in Write end.
assert(D:has_word out(strlit "dst")dst) by(unfold out,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Dst).
destruct(digest_reference_footprint out fin dst (Var Local(strlit "h")) ret (eq_trans Cz(proj1 Map)) D Room Write) as (-> & Area).
split;[reflexivity|];intros frame Perm Sep Apart Own;exact(frame_byte_range out fin _ _ Area frame Apart (Keep frame Perm Sep Own)).
Qed.
End Qz406.

Module Qz407.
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
Import Qz3e Qz3d8 Qz3d7 Qz3d4 Qz3d5 Qz3d6.
Local Opaque header_width.
Import Qz3da.
Import Qz3db Qz3d9 Qz3dc.
Import Qz3dd.
Import Qz3de Qz3ba.
Import alignment.
Import Qz3df.
Import Qz3e0 Qz3e2 Qz3e1 Qz3ac.
Import Qz3e3.
Import Qz3fa Qz7.
Import Qz401 Qz3fc Qz39b.
Import Qz2f9 Qz402 Qz3fb Qz3bd.
Import Qz403 Qz404.
Import Qz405 Qz406 Qz9b.
Definition needs_digest (child tag len:word 64):=child<>n2w 0 /\tag<>n2w 0 /\(len<+n2w 32)%w=false.
Definition digest_area {F} (s:state 64 F) (child len:word 64) frame:=
exists hp st pad,FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) /\w2n hp<=w2n heap_limit /\
FLOOKUP(globals s)(strlit "keccak_st")=Some(ValWord st) /\FLOOKUP(globals s)(strlit "keccak_pad")=Some(ValWord pad) /\
aligned 3 st /\aligned 3 pad /\w2n st+200<=dimword 64 /\w2n pad+136<=dimword 64 /\
memaddrs s(child+n2w 16)%w /\w2n len+136<dimword 64 /\(w2n hp+32<=w2n heap_limit ->hash_permissions frame st pad hp) /\~cells frame(child+n2w 24)%w.
Theorem reference_frame {F} (s t:state 64 F) child tag len dst ret:
mapped s ->has_word s(strlit "child")child ->has_word s(strlit "dst")dst ->
memory s child=panSem.Word tag ->memory s(child+n2w 16)%w=panSem.Word len ->
w2n dst+33<=dimword 64 ->evaluate(function_body guestFn_node_write_ref,s)=(Some(panSem.Return ret),t) ->
ret=ValWord(ref_model child tag len) /\forall frame,
disjoint_cells(cells frame)(overlaps_bytes(w2n dst)(w2n(ref_model child tag len))) ->
(needs_digest child tag len ->digest_area s child len frame) ->holds frame(memory s) ->holds frame(memory t).
Proof.
intros Map Child Dst Tag Len Room Run;pose proof(proj1 Map) as C.
split;[exact(written_reference_model s t child tag len ret C Child Tag Len Run)|].
intros frame Apart Writable Own;destruct(classical_dec(child=n2w 0 \/tag=n2w 0 \/(len<+n2w 32)%w=true)) as [Simple|Hard].
{ apply(frame_byte_range s t _ _ (proj2(simple_reference_frame s t child tag len dst ret C Child Dst Tag Len Simple Room Run)) frame Apart Own). }
assert(Z:bool_decide(child=n2w 0)=false) by(destruct(bool_decide(child=n2w 0)) eqn:B;[apply bool_decide_spec in B;tauto|reflexivity]).
assert(T:bool_decide(tag=n2w 0)=false) by(destruct(bool_decide(tag=n2w 0)) eqn:B;[apply bool_decide_spec in B;tauto|reflexivity]).
assert(Long:(len<+n2w 32)%w=false) by(destruct((len<+n2w 32)%w) eqn:B;[tauto|reflexivity]).
destruct(Writable ltac:(unfold needs_digest;tauto)) as (hp & st & pad & Hp & Fit & St & Pad & As & Ap & Rs & Rp & Dom & Size & Perm & Sep).
unfold ref_model,reference_word in Apart;rewrite Z,T,Long in Apart.
cbv [function_body guestFn_node_write_ref body] in Run.
lazymatch type of Run with evaluate(Seq(If ?g ?p _) ?q,_)=_=>destruct(guarded_returns s t g p q _ eq_refl Run) as (w1 & G1 & R1) end.
rewrite(zero_guard_local _ _ _ _ Child G1),Z in R1;cbn [negb] in R1.
lazymatch type of R1 with evaluate(Seq(If ?g ?p _) ?q,_)=_=>destruct(guarded_returns s t g p q _ eq_refl R1) as (w2 & G2 & R2) end.
assert(Tag0:memory s(child+n2w 0)%w=panSem.Word tag) by(rewrite(proj1 WORD_ADD_0);exact Tag).
rewrite(zero_guard_field s _ child 0 tag w2 Child Tag0 G2),T in R2;cbn [negb] in R2.
lazymatch type of R2 with evaluate(Seq ?p ?q,_)=_=>destruct(seq_return_after p q _ _ _ (fun a b v R=>ordinary_or_raise_sound p eq_refl a b (Some(panSem.Return v)) R) R2) as (mid & Guard & Rest) end.
apply mpt_fail_guard in Guard;[subst mid|exact C].
destruct(returned_decl _ _ _ _ _ _ _ Rest) as (rp & u & _ & Next & ->).
destruct(returned_decl _ _ _ _ _ _ _ Next) as (v & last & Read & Choice & ->).
lazymatch type of Read with eval ?st _=_=>set(saved:=st) in * end.
assert(Ch:has_word saved(strlit "child")child) by(unfold saved,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Child).
destruct(scalar_load_word _ _ _ Read) as (got & ->);pose proof(finish_field_word saved _ child 16 len got Ch Len Read) as ->.
lazymatch type of Choice with evaluate(Seq(If ?g ?p _) ?q,?st)=_=>set(entry:=st) in *;
destruct(guarded_returns entry _ g p q _ eq_refl Choice) as (w & G & Out) end.
assert(Keys:has_word entry(strlit "rl")len /\has_word entry(strlit "dst")dst /\has_word entry(strlit "child")child).
{ unfold entry,saved,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto. }
destruct Keys as (W & DstE & ChildE).
cbn [eval] in G;rewrite W in G;cbn [ValWord asm.word_cmp] in G;rewrite Long in G;injection G as <-.
change(evaluate(large_ref_output,entry)=(Some(panSem.Return ret),last)) in Out.
assert(Cell:memory entry(child+n2w 16)%w=panSem.Word(n2w(w2n len))) by(rewrite n2w_w2n;exact Len).
exact(proj2(large_reference_frame entry last child dst hp st pad (w2n len) ret Map Hp Fit St Pad As Ap Rs Rp
ChildE DstE Room Cell Dom Size Out) frame Perm Sep Apart Own).
Qed.
End Qz407.

Module Qz408.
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
Import Qz3e Qz3d8 Qz3d7 Qz3d4 Qz3d5 Qz3d6.
Local Opaque header_width.
Import Qz3da.
Import Qz3db Qz3d9 Qz3dc.
Import Qz3dd.
Import Qz3de Qz3ba.
Import alignment.
Import Qz3df.
Import Qz3e0 Qz3e2 Qz3e1 Qz3ac.
Import Qz3e3.
Import Qz3fa Qz7.
Import Qz401 Qz3fc Qz39b.
Import Qz2f9 Qz402 Qz3fb Qz3bd.
Import Qz403 Qz404.
Import Qz405 Qz406 Qz9b.
Import Qz407 Qz3e4 Qz3ce Qz5f.
Definition child_tag {F} (s:state 64 F) child:=theWord(memory s child).
Definition child_length {F} (s:state 64 F) child:=theWord(memory s(child+n2w 16)%w).
Definition reference_width {F} (s:state 64 F) child:=ref_model child(child_tag s child)(child_length s child).
Lemma identify_word (v:word_lab 64):v=panSem.Word(theWord v).
Proof. destruct v;reflexivity. Qed.

Theorem reference_binding {F} (s t:state 64 F) key child_expr dst_expr tail child dst:
mapped s ->eval s child_expr=Some(ValWord child) ->eval s dst_expr=Some(ValWord dst) ->w2n dst+33<=dimword 64 ->
evaluate(DecCall key One(strlit "node_write_ref")[child_expr;dst_expr]tail,s)=(None,t) ->
exists mid last,evaluate(tail,mid)=(None,last) /\t=leave_local s last key /\
locals mid=locals s |+ (key,ValWord(reference_width s child)) /\mapped mid /\
(guest_arenas s ->guest_arenas mid) /\
forall frame,disjoint_cells(cells frame)(overlaps_bytes(w2n dst)(w2n(reference_width s child))) ->
(needs_digest child(child_tag s child)(child_length s child) ->digest_area s child(child_length s child)frame) ->
holds frame(memory s) ->holds frame(memory mid).
Proof.
intros M Ch Out Room E;destruct(normal_bind _ _ _ _ _ _ _ E) as (vs & pc & ls & rt & v & z & fin & A & L & Call & Tail & ->).
cbn [extra.OPT_MMAP] in A;rewrite Ch,Out in A;injection A as <-;rewrite(proj1 M) in L.
assert(Fn:FLOOKUP guest_table(strlit "node_write_ref")=Some([(strlit "child",One);(strlit "dst",One)],(function_body guestFn_node_write_ref,One))) by(vm_compute;reflexivity).
assert(Safe:guest_arenas s ->guest_arenas z).
{ intro H;exact(walk_helpers_sound (strlit "node_write_ref") ltac:(vm_compute;reflexivity) _ _ _ _ L (dec_clock s) z v M H Call). }
destruct(two_word_lookup _ _ _ _ _ _ _ _ _ _ Fn L) as [-> [-> ->]].
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st) in Call end.
assert(Keys:has_word entry(strlit "child")child /\has_word entry(strlit "dst")dst).
{ unfold entry,has_word;cbn [set_locals locals];rewrite !FLOOKUP_FUPDATE_LIST;auto. }
destruct(reference_frame entry z child (child_tag s child)(child_length s child) dst v M (proj1 Keys)(proj2 Keys)
(identify_word _) (identify_word _) Room Call) as (-> & Keep).
lazymatch type of Tail with evaluate(_,?st)=_=>exists st,fin end.
split;[exact Tail|split;[reflexivity|split;[reflexivity|split;[exact(mapped_preserved _ entry z _ Call M)|split;[exact Safe|exact Keep]]]]].
Qed.
End Qz408.

Module Qz409.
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
Import Qz3e Qz3d8 Qz3d7 Qz3d4 Qz3d5 Qz3d6.
Local Opaque header_width.
Import Qz3da.
Import Qz3db Qz3d9 Qz3dc.
Import Qz3dd.
Import Qz3de Qz3ba.
Import alignment.

Import Qz3e0 Qz3e2 Qz3e1 Qz3ac.
Import Qz3e3.
Import Qz3fa Qz7.
Import Qz401 Qz3fc Qz39b.
Import Qz2f9 Qz402 Qz3fb Qz3bd.
Import Qz403 Qz404.
Import Qz405 Qz406 Qz9b.
Import Qz407 Qz3e4 Qz3ce Qz5f.
Import Qz408 Qz3de Qz3df.
Import Qz3dc Qz1.
Definition branch_child_expr:=match reference_write_step with DecCall _ _ _ (child::_) _=>child|_=>panLang.Const(n2w 0) end.
Definition after_branch_ref:=match reference_write_step with DecCall _ _ _ _ tail=>tail|_=>panLang.Skip end.
Theorem branch_reference_advance {F} (s t:state 64 F) child buf off i:
mapped s ->has_word s(strlit "buf")buf ->has_word s offset_key(n2w off) ->has_word s(strlit "j")(n2w i) ->
eval s branch_child_expr=Some(ValWord child) ->w2n buf+off+33<=dimword 64 ->
evaluate(reference_write_step,s)=(None,t) ->
let width:=w2n(reference_width s child) in
has_word t offset_key(n2w(off+width)) /\has_word t(strlit "j")(n2w(i+1)) /\(guest_arenas s ->guest_arenas t) /\
forall frame,disjoint_cells(cells frame)(overlaps_bytes(w2n buf+off)width) ->
(needs_digest child(child_tag s child)(child_length s child) ->digest_area s child(child_length s child)frame) ->
holds frame(memory s) ->holds frame(memory t).
Proof.
intros M B O J Ch Room E width.
assert(Pos:w2n(buf+n2w off)%w=w2n buf+off) by(apply frame_slot_offset;lia).
destruct(reference_binding s t (strlit "w4") branch_child_expr fill_cursor after_branch_ref
child (buf+n2w off)%w M Ch (cursor_value s buf off B O) ltac:(rewrite Pos;lia) E)
as (mid & last & Body & -> & L & _ & Safe & Keep).
destruct(seq_done _ _ _ _ Body) as (adv & Update & Inc).
assert(Keys:has_word mid offset_key(n2w off) /\has_word mid(strlit "w4")(n2w width) /\has_word mid(strlit "j")(n2w i)).
{ unfold has_word,width,offset_key;rewrite !L,!FLOOKUP_UPDATE,n2w_w2n;auto. }
destruct Keys as (Om & W & Jm);pose proof(offset_add mid adv _ off width Om W Update) as New.
destruct(assignment_state _ _ _ _ Update) as (v & _ & ->).
lazymatch type of Inc with evaluate(?p,?st)=_=>set(cur:=st) in *;assert(Ju:has_word cur(strlit "j")(n2w i))
by(unfold cur,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Jm);
pose proof(counter_effect_sound(strlit "j") p 1 eq_refl cur _ Ju) as Adv;
rewrite Inc in Adv;cbn [effect_post] in Adv;rewrite word_add_n2w in Adv end.
destruct(assignment_state _ _ _ _ Inc) as (v2 & _ & ->).
split;[apply leave_word;[discriminate|unfold has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact New]|].
split;[apply leave_word;[discriminate|exact Adv]|split;[exact Safe|rewrite Pos in Keep;exact Keep]].
Qed.
End Qz409.

Module Qz40a.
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
Import Qz3dc.
Definition allocated_through (low:N)(gs:fmap varname(v 64)):=exists hp,FLOOKUP gs(strlit "heap_ptr")=Some(ValWord hp) /\low<=w2n hp<=w2n heap_limit.
Lemma unrelated_heap_floor low gs k v:safe_destination Global k=true ->allocated_through low gs ->allocated_through low(gs |+ (k,v)).
Proof.
intros Safe (hp & H & B);exists hp;split;[|exact B];rewrite FLOOKUP_UPDATE.
apply bool_decide_spec in Safe;destruct(decide _);intuition congruence.
Qed.
Lemma allocator_heap_floor {F} low:@credit_env(allocated_through low) F allocator_only.
Proof.
intros f OK vs pc ls sh L s t value M (hp & Hp & Below & Upper) E;apply bool_decide_spec in OK;subst f.
destruct(unary_entry_value _ _ _ _ _ _ _ _ alloc_lookup_fields L) as (n & _ & Arg & ->).
destruct(heap_alloc_return (set_locals ls s) t n value (proj1 M) Arg E) as (p & G & Room & Fit & _ & _ & Gl).
change(FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord p)) in G;rewrite Hp in G;injection G as <-.
exists(heap_next hp n);split;[rewrite Gl,FLOOKUP_UPDATE;reflexivity|specialize(Room Upper);lia].
Qed.
Lemma helper_heap_floor {F} low:@credit_env(allocated_through low) F fill_credit_table.
Proof. exact(fold_property add_arena_routine (@credit_env(allocated_through low) F)
(@extend_credit_env (allocated_through low)(unrelated_heap_floor low) F) fill_helpers allocator_only (allocator_heap_floor low)). Qed.
Definition workspace_layout {F} (s:state 64 F) floor st pad:=allocated_through floor(globals s) /\
FLOOKUP(globals s)(strlit "keccak_st")=Some(ValWord st) /\FLOOKUP(globals s)(strlit "keccak_pad")=Some(ValWord pad).
Example reference_preserves_workspaces key:In key[strlit "keccak_st";strlit "keccak_pad"] ->
call_global_check key(preserves_key key 16)reference_write_step=true.
Proof. intros [<-|[<-|[]]];vm_compute;reflexivity. Qed.
Example reference_step_checked:arena_check fill_credit_table reference_write_step=true.
Proof. vm_compute;reflexivity. Qed.
Lemma reference_workspace_step {F} (s t:state 64 F) floor st pad:mapped s ->workspace_layout s floor st pad ->
evaluate(reference_write_step,s)=(None,t) ->workspace_layout t floor st pad.
Proof.
intros M (H & S & P) E;split.
- exact(credit_check_sound _ (unrelated_heap_floor floor) _ (helper_heap_floor floor) reference_write_step reference_step_checked s t None M H E Logic.I).
- assert(G:forall key,In key[strlit "keccak_st";strlit "keccak_pad"] ->FLOOKUP(globals t)key=FLOOKUP(globals s)key) by
(intros key InK;exact(full_globals_sound _ _ (preserves_key_sound _ 16) _ (reference_preserves_workspaces key InK) s t None (proj1 M) E)).
split;rewrite G by(cbn;auto);assumption.
Qed.
End Qz40a.

Module Qz40b.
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
Import Qz3e Qz3d8 Qz3d7 Qz3d4 Qz3d5 Qz3d6.
Local Opaque header_width.
Import Qz3da.
Import Qz3db Qz3d9 Qz3dc.
Import Qz3dd.
Import Qz3de Qz3ba.
Import alignment.

Import Qz3e0 Qz3e2 Qz3e1 Qz3ac.
Import Qz3e3.
Import Qz3fa Qz7.
Import Qz401 Qz3fc Qz39b.
Import Qz2f9 Qz402 Qz3fb Qz3bd.
Import Qz403 Qz404.
Import Qz405 Qz406 Qz9b.
Import Qz407 Qz3e4 Qz3ce Qz5f.
Import Qz408 Qz3de Qz3df.
Import Qz3dc Qz1.
Import Qz409 Qz1b Qz37f Qz40a.
Definition branch_slot_layout {F} frame floor st pad node buf (offset:N->N) :=
forall (s:state 64 F) i,i<16 ->mapped s ->guest_arenas s ->workspace_layout s floor st pad ->holds frame(memory s) ->
has_word s(strlit "node")node ->has_word s(strlit "buf")buf ->has_word s(strlit "j")(n2w i) ->
exists child,eval s branch_child_expr=Some(ValWord child) /\
offset(i+1)=offset i+w2n(reference_width s child) /\w2n buf+offset i+33<=dimword 64 /\
disjoint_cells(cells frame)(overlaps_bytes(w2n buf+offset i)(w2n(reference_width s child))) /\
(needs_digest child(child_tag s child)(child_length s child) ->digest_area s child(child_length s child)frame).

Theorem all_branch_references {F} (s t:state 64 F) frame floor st pad node buf offset i:
@branch_slot_layout F frame floor st pad node buf offset ->mapped s ->guest_arenas s ->workspace_layout s floor st pad ->holds frame(memory s) ->i<=16 ->
has_word s(strlit "node")node ->has_word s(strlit "buf")buf ->has_word s(strlit "j")(n2w i) ->
has_word s offset_key(n2w(offset i)) ->evaluate(reference_write_loop,s)=(None,t) ->
has_word t offset_key(n2w(offset 16)) /\guest_arenas t /\workspace_layout t floor st pad /\holds frame(memory t).
Proof.
remember(16-i) as fuel;revert s t i Heqfuel;induction fuel as [fuel IH] using(well_founded_induction N.lt_wf_0).
intros s t i Fuel Layout M Arena Work Own Bound N B J O Run;change(evaluate(While write_guard reference_write_step,s)=(None,t)) in Run.
rewrite evaluate_eqn in Run;cbn [evaluate_body] in Run;rewrite fix_clock_evaluate in Run.
assert(G:eval s write_guard=Some(ValWord(if i<?16 then n2w 1 else n2w 0))).
{ unfold write_guard,named;cbn [eval];rewrite J;cbn [ValWord asm.word_cmp].
destruct(i<?16) eqn:Below.
- apply N.ltb_lt in Below;assert(Cmp:word_lt(n2w i:word 64)(n2w 16)=true).
{ apply WORD_LT;left;rewrite !word_msb_w2n,!w2n_n2w.
change ((9223372036854775808<=?i mod 18446744073709551616)=false /\i mod 18446744073709551616<16).
rewrite N.mod_small by lia;split;[apply N.leb_gt|];lia. }
rewrite Cmp;reflexivity.
- apply N.ltb_ge in Below;assert(i=16) by lia;subst;reflexivity. }
rewrite G in Run;destruct(i<?16) eqn:Active.
- apply N.ltb_lt in Active;rename Active into Small.
destruct(clock s=?0);[discriminate|];destruct(evaluate(reference_write_step,dec_clock s)) as [[r|] u] eqn:Step.
{ pose proof(ordinary_or_raise_sound reference_write_step eq_refl _ _ _ Step) as Exit;destruct r;contradiction || discriminate Run. }
destruct(Layout (dec_clock s) i Small M Arena Work Own N B J) as (child & Ch & Eq & Room & Apart & Perm).
destruct(branch_reference_advance (dec_clock s) u child buf (offset i) i M B O J Ch Room Step) as (Ou & Ju & Au & Keep).
assert(Nu:has_word u(strlit "node")node) by(unfold has_word;rewrite(framed_sound (strlit "node") reference_write_step eq_refl _ _ _ Step Logic.I);exact N).
assert(Bu:has_word u(strlit "buf")buf) by(unfold has_word;rewrite(framed_sound (strlit "buf") reference_write_step eq_refl _ _ _ Step Logic.I);exact B).
rewrite <-Eq in Ou;exact(IH (16-(i+1)) ltac:(lia) u t (i+1) eq_refl Layout (mapped_preserved _ _ _ _ Step M)
(Au Arena) (reference_workspace_step (dec_clock s) u floor st pad M Work Step) (Keep frame Apart Perm Own) ltac:(lia) Nu Bu Ju Ou Run).
- apply N.ltb_ge in Active;assert(i=16) by lia;subst i;injection Run as <-;auto 5.
Qed.
End Qz40b.

Module Qz40c.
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
Import Qz3e Qz3d8 Qz3d7 Qz3d4 Qz3d5 Qz3d6.
Local Opaque header_width.
Import Qz3da.
Import Qz3db Qz3d9 Qz3dc.
Import Qz3dd.
Import Qz3de Qz3ba.
Import alignment.

Import Qz3e0 Qz3e2 Qz3e1 Qz3ac.
Import Qz3e3.
Import Qz3fa Qz7.
Import Qz401 Qz3fc Qz39b.
Import Qz2f9 Qz402 Qz3fb Qz3bd.
Import Qz403 Qz404.
Import Qz405 Qz406 Qz9b.
Import Qz407 Qz3e4 Qz3ce Qz5f.
Import Qz408 Qz3de Qz3df.
Import Qz3dc Qz1.
Import Qz409 Qz1b Qz37f Qz40a.
Import Qz40b.
Import SourceSemantics.
Definition slot_address (node:word 64) i:=(node+n2w(32+i*8))%w.
Lemma branch_slot_read {F} (s:state 64 F) node i child:
has_word s(strlit "node")node ->has_word s(strlit "j")(n2w i) ->
memaddrs s(slot_address node i) ->memory s(slot_address node i)=panSem.Word child ->
eval s branch_child_expr=Some(ValWord child).
Proof.
intros N J D Cell.
set(addr:=Op asm.Add[Var Local(strlit "node");panLang.Const(n2w 32);Panop Mul[Var Local(strlit "j");panLang.Const(n2w 8)]]:exp 64).
assert(A:eval s addr=Some(ValWord(slot_address node i))).
{ unfold addr;cbn [eval extra.OPT_MMAP];rewrite N,J.
change(Some(ValWord(node+(n2w 32+((n2w i*n2w 8)+n2w 0)))%w)=Some(ValWord(slot_address node i))).
rewrite(proj1 WORD_ADD_0),word_mul_n2w,word_add_n2w;reflexivity. }
change(eval s(panLang.Load One addr)=Some(ValWord child));cbn [eval];rewrite A.
cbn [ValWord mem_load mem_load_f];destruct(classical_dec _);[rewrite Cell;reflexivity|contradiction].
Qed.
Definition slot_width (child tag len:N->word 64) i:=w2n(ref_model(child i)(tag i)(len i)).
Fixpoint slot_prefix (width:N->N)(base:N)(k:nat):N:=match k with
|O=>base|S j=>slot_prefix width base j+width(N.of_nat j) end.
Definition branch_offset width base i:=slot_prefix width base(N.to_nat i).
Lemma branch_offset_step width base i:branch_offset width base(i+1)=branch_offset width base i+width i.
Proof. unfold branch_offset;rewrite N.add_1_r,N2Nat.inj_succ;cbn [slot_prefix];rewrite N2Nat.id;reflexivity. Qed.

Definition branch_reads frame node (child tag len:N->word 64):=forall m,holds frame m ->forall i,i<16 ->
m(slot_address node i)=panSem.Word(child i) /\
(child i<>n2w 0 ->m(child i)=panSem.Word(tag i) /\(tag i<>n2w 0 ->m(child i+n2w 16)%w=panSem.Word(len i))).
Lemma modeled_slot {F} (s:state 64 F) frame node child tag len i:
branch_reads frame node child tag len ->holds frame(memory s) ->i<16 ->
reference_width s(child i)=ref_model(child i)(tag i)(len i).
Proof.
intros R Own Small;destruct(R _ Own i Small) as (_ & Read).
unfold reference_width,ref_model;destruct(bool_decide(child i=n2w 0)) eqn:Empty;[reflexivity|].
assert(NZ:child i<>n2w 0) by(intro E;rewrite E in Empty;discriminate).
destruct(Read NZ) as (Tag & Len);unfold child_tag;rewrite Tag;cbn [theWord].
unfold reference_word;destruct(bool_decide(tag i=n2w 0)) eqn:Hash;[reflexivity|].
assert(T:tag i<>n2w 0) by(intro E;rewrite E in Hash;discriminate).
unfold child_length;rewrite(Len T);reflexivity.
Qed.
End Qz40c.

Module Qz40d.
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
Import Qz3e Qz3d8 Qz3d7 Qz3d4 Qz3d5 Qz3d6.
Local Opaque header_width.
Import Qz3da.
Import Qz3db Qz3d9 Qz3dc.
Import Qz3dd.
Import Qz3de Qz3ba.
Import alignment.

Import Qz3e0 Qz3e2 Qz3e1 Qz3ac.
Import Qz3e3.
Import Qz3fa Qz7.
Import Qz401 Qz3fc Qz39b.
Import Qz2f9 Qz402 Qz3fb Qz3bd.
Import Qz403 Qz404.
Import Qz405 Qz406 Qz9b.
Import Qz407 Qz3e4 Qz3ce Qz5f.
Import Qz408 Qz3de Qz3df.
Import Qz3dc Qz1.
Import Qz409 Qz1b Qz37f Qz40a.
Import Qz40b.
Import SourceSemantics.
Import Qz40c.
Definition outside_packet frame (buf:word64):=forall a,cells frame a ->w2n a+8<=w2n buf \/w2n heap_limit<=w2n a.
Theorem branch_layout_from_cells {F} frame floor st pad node buf base child tag len:
let width:=slot_width child tag len in let offset:=branch_offset width base in
w2n buf<=floor ->floor<=w2n heap_limit ->outside_packet frame buf ->
(forall i,i<16 ->w2n buf+offset i+width i<=floor) ->
(forall i,i<16 ->ordinaryDomain(slot_address node i)) ->
branch_reads frame node child tag len ->
aligned 3 st ->aligned 3 pad ->w2n st+200<=dimword 64 ->w2n pad+136<=dimword 64 ->
disjoint_cells(cells frame)(overlaps_bytes(w2n st)200) ->disjoint_cells(cells frame)(overlaps_bytes(w2n pad)136) ->
(forall i,i<16 ->needs_digest(child i)(tag i)(len i) ->
ordinaryDomain(child i+n2w 16)%w /\w2n(len i)+136<dimword 64 /\~cells frame(child i+n2w 24)%w) ->
@branch_slot_layout F frame floor st pad node buf offset.
Proof.
intros width offset Buf Floor Away Room Table Reads As Ap Rs Rp St Pad Hash s i Small Map Arena
((hp & Hp & Above & High) & StG & PadG) Own Node B J.
pose proof(modeled_slot s frame node child tag len i Reads Own Small) as Eq.
destruct(Reads _ Own i Small) as (Pointer & Fields).
exists(child i);split;[apply(branch_slot_read s node i _ Node J);[rewrite(proj2 Map);apply Table;exact Small|exact Pointer]|].
assert(W:w2n(reference_width s(child i))=width i) by(rewrite Eq;reflexivity).
assert(R:=Room i Small).
split;[rewrite W;apply branch_offset_step|split;[change(w2n heap_limit) with 2952790016 in Floor;change(dimword 64) with 18446744073709551616;lia|split]].
- rewrite W;intros a Live Over;specialize(Away a Live);unfold overlaps_bytes in Over;lia.
- intros(N & T & Long);destruct(Fields N) as (Tag & Len).
assert(Tg:child_tag s(child i)=tag i) by(unfold child_tag;rewrite Tag;reflexivity).
rewrite Tg in T;assert(Ln:child_length s(child i)=len i) by(unfold child_length;rewrite(Len T);reflexivity).
rewrite Ln in Long;destruct(Hash i Small (conj N(conj T Long))) as (D & Size & Sep).
exists hp,st,pad;rewrite Ln;repeat split;try assumption;try solve[rewrite(proj2 Map);exact D].
all:try solve[intros a Live Over;specialize(Away a Live);unfold overlaps_bytes in Over;lia].
Qed.
End Qz40d.

Module Qz40e.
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
Import Qz3e Qz3d8 Qz3d7 Qz3d4 Qz3d5 Qz3d6.
Local Opaque header_width.
Import Qz3da.
Import Qz3db Qz3d9 Qz3dc.
Import Qz3dd.
Import Qz3de Qz3ba.
Import alignment.

Import Qz3e0 Qz3e2 Qz3e1 Qz3ac.
Import Qz3e3.
Import Qz3fa Qz7.
Import Qz401 Qz3fc Qz39b.
Import Qz2f9 Qz402 Qz3fb Qz3bd.
Import Qz403 Qz404.
Import Qz405 Qz406 Qz9b.
Import Qz407 Qz3e4 Qz3ce Qz5f.
Import Qz408 Qz3de Qz3df.
Import Qz3dc Qz1.
Import Qz409 Qz1b Qz37f Qz40a.
Import Qz40b.
Import SourceSemantics.
Import Qz40c.
Import Qz105 Qz3b6 Qz3b7 Qz3b9 Qz60 Qz37f Qz386 Qz4d Qz61 Qz2.
Definition measure_child_expr:exp 64:=panLang.Load One(Op asm.Add[Var Local(strlit "node");panLang.Const(n2w 32);Panop Mul[Var Local(strlit "i");panLang.Const(n2w 8)]]).
Lemma measure_slot_read {F} (s:state 64 F) node i child:
has_word s(strlit "node")node ->has_word s(strlit "i")(n2w i) ->
memaddrs s(slot_address node i) ->memory s(slot_address node i)=panSem.Word child ->
eval s measure_child_expr=Some(ValWord child).
Proof.
intros N J D Cell.
set(addr:=Op asm.Add[Var Local(strlit "node");panLang.Const(n2w 32);Panop Mul[Var Local(strlit "i");panLang.Const(n2w 8)]]:exp 64).
assert(A:eval s addr=Some(ValWord(slot_address node i))).
{ unfold addr;cbn [eval extra.OPT_MMAP];rewrite N,J.
change(Some(ValWord(node+(n2w 32+((n2w i*n2w 8)+n2w 0)))%w)=Some(ValWord(slot_address node i))).
rewrite(proj1 WORD_ADD_0),word_mul_n2w,word_add_n2w;reflexivity. }
change(eval s(panLang.Load One addr)=Some(ValWord child));cbn [eval];rewrite A.
cbn [ValWord mem_load mem_load_f];destruct(classical_dec _);[rewrite Cell;reflexivity|contradiction].
Qed.
Lemma measure_slot_step {F} (s t:state 64 F) i n child:code s=guest_table ->
has_word s(strlit "i")(n2w i) ->has_word s payload_key(n2w n) ->
eval s measure_child_expr=Some(ValWord child) ->evaluate(child_size_step,s)=(None,t) ->
has_word t(strlit "i")(n2w(i+1)) /\has_word t payload_key(n2w(n+w2n(reference_width s child))).
Proof.
intros C Id Len Child E;destruct(normal_bind _ _ _ _ _ _ _ E)
as (vs & b & ls & rt & val & z & u & A & L & Call & Run & ->).
change(extra.OPT_MMAP(eval s)[measure_child_expr]=Some vs) in A;cbn [extra.OPT_MMAP] in A;rewrite Child in A;injection A as <-.
assert(D:FLOOKUP guest_table(strlit "node_ref_len")=Some([(strlit "child",One)],(function_body guestFn_node_ref_len,One))) by(vm_compute;reflexivity).
rewrite C in L;destruct(unary_entry_value _ _ _ _ _ _ _ _ D L) as (m & [= <-] & Key & ->).
lazymatch type of Call with evaluate(_,?st)=_=>set(start:=st) in Call end.
pose proof(measured_reference_model start z child (child_tag s child)(child_length s child) val C Key (identify_word _)(identify_word _) Call) as Ret.
change(val=ValWord(reference_width s child)) in Ret;rewrite Ret in Run.
set(k:=w2n(reference_width s child));assert(W:n2w k=reference_width s child) by(apply n2w_w2n).
lazymatch type of Run with evaluate(_,?st)=_=>set(entry:=st) in * end.
destruct(sequence_normal _ _ _ _ Run) as (mid & Update & Inc).
assert(P:has_word entry payload_key(n2w n) /\has_word entry(strlit "rl2")(n2w k) /\has_word entry(strlit "i")(n2w i)).
{ unfold entry,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;rewrite W;auto. }
destruct P as (Nn & Mm & Ii);pose proof(payload_add entry mid _ n k Nn Mm Update) as Sum.
assert(Im:has_word mid(strlit "i")(n2w i)).
{ unfold has_word;lazymatch type of Update with evaluate(?p,_)=_=>rewrite(framed_sound(strlit "i") p eq_refl _ _ _ Update I) end;exact Ii. }
split.
- apply leave_word;[discriminate|].
lazymatch type of Inc with evaluate(?p,_)=_=>pose proof(counter_effect_sound(strlit "i") p 1 eq_refl mid _ Im) as Adv end;rewrite Inc in Adv;cbn [effect_post] in Adv;rewrite word_add_n2w in Adv;exact Adv.
- apply leave_word;[discriminate|].
unfold has_word;lazymatch type of Inc with evaluate(?p,_)=_=>rewrite(framed_sound payload_key p eq_refl _ _ _ Inc I) end;exact Sum.
Qed.
End Qz40e.

Module Qz40f.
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
Import Qz3e Qz3d8 Qz3d7 Qz3d4 Qz3d5 Qz3d6.
Local Opaque header_width.
Import Qz3da.
Import Qz3db Qz3d9 Qz3dc.
Import Qz3dd.
Import Qz3de Qz3ba.
Import alignment.

Import Qz3e0 Qz3e2 Qz3e1 Qz3ac.
Import Qz3e3.
Import Qz3fa Qz7.
Import Qz401 Qz3fc Qz39b.
Import Qz2f9 Qz402 Qz3fb Qz3bd.
Import Qz403 Qz404.
Import Qz405 Qz406 Qz9b.
Import Qz407 Qz3e4 Qz3ce Qz5f.
Import Qz408 Qz3de Qz3df.
Import Qz3dc Qz1.
Import Qz409 Qz1b Qz37f Qz40a.
Import Qz40b.
Import SourceSemantics.
Import Qz40c.
Import Qz60 Qz37f Qz386 Qz4d Qz61 Qz2.
Import Qz40e Qz3b7 Qz3b9.
Theorem exact_branch_measure {F} (s t:state 64 F) frame node child tag len base i:
let width:=slot_width child tag len in let offset:=branch_offset width base in
branch_reads frame node child tag len ->(forall k,k<16 ->ordinaryDomain(slot_address node k)) ->
mapped s ->holds frame(memory s) ->i<=16 ->has_word s(strlit "node")node ->
has_word s(strlit "i")(n2w i) ->has_word s payload_key(n2w(offset i)) ->
evaluate(child_size_loop,s)=(None,t) ->has_word t payload_key(n2w(offset 16)).
Proof.
intros width offset Reads Domain;remember(16-i) as fuel;revert s t i Heqfuel;induction fuel as [fuel IH] using(well_founded_induction N.lt_wf_0).
intros s t i Fuel M Own Bound Node Id P Run;change(evaluate(While scan_guard child_size_step,s)=(None,t)) in Run.
rewrite evaluate_eqn in Run;cbn [evaluate_body] in Run;rewrite fix_clock_evaluate in Run.
assert(G:eval s scan_guard=Some(ValWord(if i<?16 then n2w 1 else n2w 0))).
{ unfold scan_guard,named;cbn [eval];rewrite Id;cbn [ValWord asm.word_cmp].
destruct(i<?16) eqn:Below.
- apply N.ltb_lt in Below;assert(Cmp:word_lt(n2w i:word 64)(n2w 16)=true).
{ apply WORD_LT;left;rewrite !word_msb_w2n,!w2n_n2w.
change ((9223372036854775808<=?i mod 18446744073709551616)=false /\i mod 18446744073709551616<16).
rewrite N.mod_small by lia;split;[apply N.leb_gt|];lia. }
rewrite Cmp;reflexivity.
- apply N.ltb_ge in Below;assert(i=16) by lia;subst;reflexivity. }
rewrite G in Run;destruct(i<?16) eqn:Active.
- apply N.ltb_lt in Active;rename Active into Small.
destruct(clock s=?0);[discriminate|];destruct(evaluate(child_size_step,dec_clock s)) as [[r|] u] eqn:Step.
{ pose proof(ordinary_or_raise_sound child_size_step eq_refl _ _ _ Step) as Exit;destruct r;contradiction || discriminate Run. }
pose proof(modeled_slot (dec_clock s) frame node child tag len i Reads Own Small) as Eq.
destruct(Reads _ Own i Small) as (Ptr & _).
assert(Ch:eval (dec_clock s) measure_child_expr=Some(ValWord(child i))).
{ apply(measure_slot_read (dec_clock s) node i _ Node Id);[change(memaddrs s(slot_address node i));rewrite(proj2 M);apply Domain;exact Small|exact Ptr]. }
destruct(measure_slot_step (dec_clock s) u i (offset i) (child i)(proj1 M) Id P Ch Step) as [Iu Pu].
rewrite Eq in Pu;change(has_word u payload_key(n2w(offset i+width i))) in Pu.
assert(O:offset(i+1)=offset i+width i) by apply branch_offset_step;rewrite <-O in Pu.
assert(Nu:has_word u(strlit "node")node) by(unfold has_word;rewrite(framed_sound(strlit "node") child_size_step eq_refl _ _ _ Step Logic.I);exact Node).
assert(Read:@preserves_data F child_size_step).
{ apply(length_reader_sound (reader_env scan_readers)(checked_readers_sound scan_readers ltac:(vm_compute;reflexivity)));vm_compute;reflexivity. }
pose proof(f_equal fst(Read (dec_clock s) u None (proj1 M) Step)) as Mem.
change(memory u=memory s) in Mem.
exact(IH (16-(i+1)) ltac:(lia) u t (i+1) eq_refl (mapped_preserved _ _ _ _ Step M) ltac:(rewrite Mem;exact Own) ltac:(lia) Nu Iu Pu Run).
- apply N.ltb_ge in Active;assert(i=16) by lia;subst i;injection Run as <-;exact P.
Qed.
End Qz40f.

Module Qz410.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Qz10 Qz11 Qzc Qzb Qz3 Qz5 Qz17 Qz7b Qz7c.
Open Scope N_scope.

Import Qz5f Qzd2 Qz7d.
Import Qzd3.
Import Ast.
Import Qzd4 Qz72 Qzcf Qzce.
Import Qz1ab Qz5d Qzbc.
Local Opaque guest_table.
Import Qz1ac Qz1b1.
Import Qz1b2.
Import Qz1b3.
Import Qz1b4 Qz1af.






Import Qz28a Qz3a2.


Lemma globals_give_arenas {F} (a b:state 64 F): globals a=globals b -> guest_arenas a -> guest_arenas b.
Proof.
intros G (hp & fp & sp & P & O);exists hp,fp,sp;split;[unfold arena_pointers in *;rewrite <-G;exact P|exact O].
Qed.
End Qz410.

Module Qz411.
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
Import Qz3e Qz3d8 Qz3d7 Qz3d4 Qz3d5 Qz3d6.
Local Opaque header_width.
Import Qz3da.
Import Qz3db Qz3d9 Qz3dc.
Import Qz3dd.
Import Qz3de Qz3ba.
Import alignment.

Import Qz3e0 Qz3e2 Qz3e1 Qz3ac.
Import Qz3e3.
Import Qz3fa Qz7.
Import Qz401 Qz3fc Qz39b.
Import Qz2f9 Qz402 Qz3fb Qz3bd.
Import Qz403 Qz404.
Import Qz405 Qz406 Qz9b.
Import Qz407 Qz3e4 Qz3ce Qz5f.
Import Qz408 Qz3de Qz3df.
Import Qz3dc Qz1.
Import Qz409 Qz1b Qz37f Qz40a.
Import Qz40b.
Import SourceSemantics.
Import Qz40c.
Import Qz40d Qz40f.
Import Qz105 Qz410.
Definition branch_output:=Dec(strlit "j") One(panLang.Const(n2w 0))
(Seq reference_write_loop (emit_value(strlit "w5")(leaf_field 160)(leaf_field 168))).


Definition branch_value_sources (node value vlen a:word64):=
In a[(node+n2w 160)%w;(node+n2w 168)%w] \/((n2w 0<+vlen)%w=true /\a=byte_align value).
Theorem branch_output_effect {F} (s t:state 64 F) frame floor st pad node buf offset value vlen vf:
@branch_slot_layout F frame floor st pad node buf offset ->
mapped s ->guest_arenas s ->workspace_layout s floor st pad ->holds frame(memory s) ->
has_word s(strlit "node")node ->has_word s(strlit "buf")buf ->has_word s offset_key(n2w(offset 0)) ->
eval s(leaf_field 160)=Some(ValWord value) ->eval s(leaf_field 168)=Some(ValWord vlen) ->first_at s value vlen vf ->
(forall m,holds frame m ->forall a,branch_value_sources node value vlen a ->m a=memory s a) ->
outside_packet frame buf ->w2n buf+offset 16+string_width vlen vf<=w2n heap_limit ->
w2n vlen+9<dimword 64 ->evaluate(branch_output,s)=(None,t) ->
has_word t offset_key(n2w(offset 16+string_width vlen vf)) /\guest_arenas t /\workspace_layout t floor st pad /\holds frame(memory t).
Proof.
intros Layout M A W Own Node B O V L First Sources Outside Room Size Run.
destruct(normal_decl _ _ _ _ _ _ Run) as (x & fin & [= <-] & Body & ->).
set(start:=set_var(strlit "j")(ValWord(n2w 0))s) in *.
destruct(sequence_normal _ _ _ _ Body) as (u & Loop & Last).
assert(K:has_word start(strlit "node")node /\has_word start(strlit "buf")buf /\has_word start(strlit "j")(n2w 0) /\has_word start offset_key(n2w(offset 0))).
{ unfold start,has_word,offset_key;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto. }
destruct K as (Nd & Bu & J & Off).
destruct(all_branch_references start u frame floor st pad node buf offset 0 Layout M A W Own ltac:(lia) Nd Bu J Off Loop) as (End & Au & Wu & Ou).
assert(Nu:has_word u(strlit "node")node) by(unfold has_word;rewrite(framed_sound(strlit "node") reference_write_loop eq_refl start u None Loop Logic.I);exact Nd).
assert(Bu':has_word u(strlit "buf")buf) by(unfold has_word;rewrite(framed_sound(strlit "buf") reference_write_loop eq_refl start u None Loop Logic.I);exact Bu).
pose proof(evaluate_invariants _ _ _ _ Loop) as (D & _ & Endian & _).
assert(Fld:forall i,In i[160;168] ->eval u(leaf_field i)=eval s(leaf_field i)).
{ intros i Inp;apply(leaf_field_frame s u node _ Node Nu D);apply(Sources _ Ou);left;destruct Inp as [<-|[<-|[]]];cbn;auto. }
assert(Fir:first_at u value vlen vf).
{ destruct((n2w 0<+vlen)%w) eqn:Pos;[|unfold first_at in *;rewrite Pos in *;exact First].
apply(first_at_frame s u _ _ _ D Endian);[apply(Sources _ Ou);right;auto|exact First]. }
assert(R:w2n buf+offset 16+128<dimword 64) by(change(w2n heap_limit) with 2952790016 in Room;change(dimword 64) with 18446744073709551616;lia).
destruct(emit_value_interval u fin (strlit "w5")(leaf_field 160)(leaf_field 168) buf _ _ _ _ ltac:(discriminate) (mapped_preserved _ _ _ _ Loop M) Bu' End (eq_trans(Fld 160 ltac:(cbn;auto)) V) (eq_trans(Fld 168 ltac:(cbn;auto)) L) Fir R Size Last) as (Final & G & Range).
split;[apply leave_word;[discriminate|exact Final]|].
split;[apply(globals_give_arenas u fin (eq_sym G) Au)|split].
- change(workspace_layout fin floor st pad);unfold workspace_layout;rewrite G;exact Wu.
- apply(holds_local frame (memory u) (memory fin));[intros a Live;apply Range;specialize(Outside a Live);lia|exact Ou].
Qed.
End Qz411.

Module Qz412.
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
Import Qz3e Qz3d8 Qz3d7 Qz3d4 Qz3d5 Qz3d6.
Local Opaque header_width.
Import Qz3da.
Import Qz3db Qz3d9 Qz3dc.
Import Qz3dd.
Import Qz3de Qz3ba.
Import alignment.

Import Qz3e0 Qz3e2 Qz3e1 Qz3ac.
Import Qz3e3.
Import Qz3fa Qz7.
Import Qz401 Qz3fc Qz39b.
Import Qz2f9 Qz402 Qz3fb Qz3bd.
Import Qz403 Qz404.
Import Qz405 Qz406 Qz9b.
Import Qz407 Qz3e4 Qz3ce Qz5f.
Import Qz408 Qz3de Qz3df.
Import Qz3dc Qz1.
Import Qz409 Qz1b Qz37f Qz40a.
Import Qz40b.
Import SourceSemantics.
Import Qz40c.
Import Qz40d Qz40f.
Import Qz105 Qz410.
Import Qz411.
Definition branch_metadata (node:word64) (child tag:N->word64) a:=
exists i,i<16 /\ (a=slot_address node i \/
(child i<>n2w 0 /\ (a=child i \/(tag i<>n2w 0 /\a=(child i+n2w 16)%w)))).
Definition branch_live node child tag value vlen a:=
branch_metadata node child tag a \/branch_value_sources node value vlen a \/w2n heap_limit<=w2n a.
Definition saved_branch_cells (m:word_heap) (node:word64)(child tag:N->word64)(value vlen:word64):heap_assertion.
Proof.
refine {|cells:=branch_live node child tag value vlen;
holds:=fun other=>forall a,branch_live node child tag value vlen a ->other a=m a|}.
intros before after Equal Saved a Live;rewrite(Equal a Live);apply Saved;exact Live.
Defined.
Lemma saved_branch_reads m node child tag len value vlen:
(forall i,i<16 ->m(slot_address node i)=panSem.Word(child i) /\
(child i<>n2w 0 ->m(child i)=panSem.Word(tag i) /\(tag i<>n2w 0 ->m(child i+n2w 16)%w=panSem.Word(len i)))) ->
branch_reads(saved_branch_cells m node child tag value vlen) node child tag len.
Proof.
intros Table other Holds i Small;destruct(Table i Small) as (Slot & Child).
assert(Keep:forall a,(a=slot_address node i \/child i<>n2w 0 /\(a=child i \/tag i<>n2w 0 /\a=(child i+n2w 16)%w)) ->other a=m a).
{ intros a Here;apply Holds;left;exists i;auto. }
split;[rewrite Keep by auto;exact Slot|intros Present;destruct(Child Present) as (T & L);split].
- rewrite Keep by auto;exact T.
- intros Tagged;rewrite Keep by auto 6;apply L;exact Tagged.
Qed.
Lemma saved_branch_outside m node child tag value vlen hp:
(forall a,branch_metadata node child tag a \/branch_value_sources node value vlen a ->w2n a+8<=w2n hp) ->
outside_packet(saved_branch_cells m node child tag value vlen)hp.
Proof. intros Before a [Meta|[Source|High]];[left;apply Before;auto|left;apply Before;auto|right;exact High]. Qed.
End Qz412.

Module Qz413.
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
Import Qz3e Qz3d8 Qz3d7 Qz3d4 Qz3d5 Qz3d6.
Local Opaque header_width.
Import Qz3da.
Import Qz3db Qz3d9 Qz3dc.
Import Qz3dd.
Import Qz3de Qz3ba.
Import alignment.

Import Qz3e0 Qz3e2 Qz3e1 Qz3ac.
Import Qz3e3.
Import Qz3fa Qz7.
Import Qz401 Qz3fc Qz39b.
Import Qz2f9 Qz402 Qz3fb Qz3bd.
Import Qz403 Qz404.
Import Qz405 Qz406 Qz9b.
Import Qz407 Qz3e4 Qz3ce Qz5f.
Import Qz408 Qz3de Qz3df.
Import Qz3dc Qz1.
Import Qz409 Qz1b Qz37f Qz40a.
Import Qz40b.
Import SourceSemantics.
Import Qz40c.
Import Qz40d Qz40f.
Import Qz105 Qz410.
Import Qz411.
Theorem branch_buffer_effect {F} (s t:state 64 F) frame floor st pad node buf payload offset value vlen vf ret:
@branch_slot_layout F frame floor st pad node buf offset ->offset 0=header_width payload ->
mapped s ->guest_arenas s ->workspace_layout s floor st pad ->holds frame(memory s) ->
has_word s(strlit "node")node ->has_word s(strlit "k")(n2w 3) ->has_word s(strlit "buf")buf ->
has_word s(strlit "hl")(n2w(header_width payload)) ->has_word s(strlit "payload")payload ->
eval s(leaf_field 160)=Some(ValWord value) ->eval s(leaf_field 168)=Some(ValWord vlen) ->first_at s value vlen vf ->
(forall m,holds frame m ->forall a,branch_value_sources node value vlen a ->m a=memory s a) ->
outside_packet frame buf ->w2n buf+header_width payload<=w2n heap_limit ->
w2n buf+offset 16+string_width vlen vf<=w2n heap_limit ->w2n vlen+9<dimword 64 ->
~cells frame(node+n2w 8)%w ->~cells frame(node+n2w 16)%w ->
evaluate(buffer_tail,s)=(Some(panSem.Return ret),t) ->
ret=ValWord(n2w 0) /\memory t(node+n2w 8)%w=panSem.Word buf /\
memory t(node+n2w 16)%w=panSem.Word(n2w(offset 16+string_width vlen vf)) /\holds frame(memory t).
Proof.
intros Layout Zero Map Arena Work Own Node Kind Buf Hl Pay Ptr Len First Sources Outside HeaderRoom Room Size C8 C16 E.
assert(R:w2n buf+128<dimword 64) by(change(w2n heap_limit) with 2952790016 in HeaderRoom;change(dimword 64) with 18446744073709551616;lia).
destruct(seq_return_after fill_header_call _ s t ret (fun a b v R=>ordinary_or_raise_sound fill_header_call eq_refl a b (Some(panSem.Return v)) R) E) as (u & Header & Rest).
destruct(fill_header_frame s u buf payload (proj1 Map) Buf Pay ltac:(lia) Header) as (L & G & HF).
destruct(returned_decl _ _ _ _ _ _ _ Rest) as (off & fin & Read & Body & ->).
change(FLOOKUP(locals u)(strlit "hl")=Some off) in Read;rewrite L,Hl in Read;injection Read as <-.
lazymatch type of Body with evaluate(Seq ?p _,?st)=_=>set(entry:=st) in *;
destruct(seq_return_after p _ entry fin ret (fun a b v R=>ordinary_or_raise_sound p eq_refl a b (Some(panSem.Return v)) R) Body) as (mid & Choose & Publish) end.
assert(Keys:has_word entry(strlit "node")node /\has_word entry(strlit "k")(n2w 3) /\has_word entry(strlit "buf")buf /\has_word entry offset_key(n2w(offset 0))).
{ unfold entry,has_word,offset_key;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE,L,Zero;auto. }
destruct Keys as (N & K & B & Off).
assert(Owned:holds frame(memory entry)).
{ apply(holds_local frame (memory s)(memory entry));[intros a Live;apply HF;specialize(Outside a Live);lia|exact Own]. }
pose proof(evaluate_invariants _ _ _ _ Header) as (D & _ & Byte & _).
assert(Same:forall a,branch_value_sources node value vlen a ->memory entry a=memory s a) by(exact(Sources _ Owned)).
assert(Fld:forall i,In i [160;168] ->eval entry(leaf_field i)=eval s(leaf_field i)).
{ intros i I;apply(leaf_field_frame s entry node i Node N D);apply Same;left;destruct I as [<-|[<-|[]]];cbn;auto. }
assert(Fir:first_at entry value vlen vf).
{ destruct((n2w 0<+vlen)%w) eqn:Pos;[|unfold first_at in *;rewrite Pos in *;exact First].
apply(first_at_frame s entry _ _ _ D Byte);[apply Same;right;auto|exact First]. }
rewrite evaluate_eqn in Choose;cbn [evaluate_body eval] in Choose;rewrite K in Choose.
change(evaluate(branch_output,entry)=(None,mid)) in Choose.
assert(WorkE:workspace_layout entry floor st pad) by(unfold workspace_layout;change(globals entry) with(globals u);rewrite G;exact Work).
destruct(branch_output_effect entry mid frame floor st pad node buf offset value vlen vf Layout
(mapped_preserved _ _ _ _ Header Map)(globals_give_arenas s entry (eq_sym G) Arena) WorkE Owned N B Off
(eq_trans(Fld 160 ltac:(cbn;auto)) Ptr)(eq_trans(Fld 168 ltac:(cbn;auto)) Len) Fir
ltac:(intros m OK a Src;rewrite(Same a Src);apply(Sources _ OK _ Src)) Outside Room Size Choose) as (Written & _ & _ & Kept).
assert(NM:has_word mid(strlit "node")node) by(unfold has_word;rewrite(framed_sound(strlit "node") branch_output eq_refl _ _ _ Choose Logic.I);exact N).
assert(BM:has_word mid(strlit "buf")buf) by(unfold has_word;rewrite(framed_sound(strlit "buf") branch_output eq_refl _ _ _ Choose Logic.I);exact B).
destruct(publish_rlp_effect mid fin node buf _ ret NM BM Written Publish) as (-> & Buffer & Count & Cache).
split;[reflexivity|split;[exact Buffer|split;[exact Count|]]].
apply(holds_local frame (memory mid)(memory fin));[intros a H;apply Cache;congruence|exact Kept].
Qed.
End Qz413.

Module Qz414.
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
Import Qz3e Qz3d8 Qz3d7 Qz3d4 Qz3d5 Qz3d6.
Local Opaque header_width.
Import Qz3da.
Import Qz3db Qz3d9 Qz3dc.
Import Qz3dd.
Import Qz3de Qz3ba.
Import alignment.

Import Qz3e0 Qz3e2 Qz3e1 Qz3ac.
Import Qz3e3.
Import Qz3fa Qz7.
Import Qz401 Qz3fc Qz39b.
Import Qz2f9 Qz402 Qz3fb Qz3bd.
Import Qz403 Qz404.
Import Qz405 Qz406 Qz9b.
Import Qz407 Qz3e4 Qz3ce Qz5f.
Import Qz408 Qz3de Qz3df.
Import Qz3dc Qz1.
Import Qz409 Qz1b Qz37f Qz40a.
Import Qz40b.
Import SourceSemantics.
Import Qz40c.
Import Qz40d Qz40f.
Import Qz105 Qz410.
Import Qz411.

Theorem fill_packet_reservation {F} (s t:state 64 F) hp fp sp payload st pad ret:
mapped s ->arena_pointers s hp fp sp ->ordered_arenas hp fp sp ->
FLOOKUP(globals s)(strlit "keccak_st")=Some(ValWord st) ->
FLOOKUP(globals s)(strlit "keccak_pad")=Some(ValWord pad) ->
has_word s(strlit "hl")(n2w(header_width payload)) ->has_word s(strlit "payload")payload ->
w2n payload+9<dimword 64 ->evaluate(fill_buffer,s)=(Some(panSem.Return ret),t) ->
let bytes:=header_width payload+w2n payload in let floor:=w2n hp+bytes in
exists entry fin:state 64 F,evaluate(buffer_tail,entry)=(Some(panSem.Return ret),fin) /\
memory t=memory fin /\locals entry=locals s |+ (strlit "buf",ValWord hp) /\
mapped entry /\guest_arenas entry /\workspace_layout entry floor st pad /\floor<=w2n heap_limit /\
memory entry=memory s /\be entry=be s.
Proof.
intros Map P Ord St Pad Hl Pay PS E bytes floor.
destruct(returned_bind_state _ _ _ _ _ _ _ _ E) as (args & pc & ls & rt & rv & z & fin & A & L & Alloc & Run & ->).
assert(Add:eval s fill_bytes=Some(ValWord(n2w bytes))).
{ unfold fill_bytes;cbn [eval extra.OPT_MMAP];rewrite Hl,Pay.
change(Some(@ValWord 64(n2w(header_width payload)+(payload+n2w 0))%w)=Some(ValWord(n2w bytes)));
rewrite(proj1 WORD_ADD_0);rewrite <-(n2w_w2n payload) at 2;rewrite word_add_n2w;reflexivity. }
cbn [extra.OPT_MMAP] in A;rewrite Add in A;injection A as <-.
rewrite(proj1 Map) in L.
destruct(alloc_array_call _ _ _ _ (dec_clock s) z hp fp sp _ (proj1 Map) P Ord L Alloc) as (-> & Space & Pz & Oz & Mem).
pose proof(evaluate_invariants _ _ _ _ Alloc) as (_ & _ & BE & _).
pose proof(mapped_preserved _ _ _ _ Alloc Map) as Mz.
destruct(unary_entry_value _ _ _ _ _ _ _ _ alloc_lookup_fields L) as (m & [= <-] & Key & ->).
destruct(heap_alloc_return (set_locals ls(dec_clock s)) z (n2w bytes) _ (proj1 Map) Key Alloc) as (p & Gp & _ & Limit & V & _ & G).
injection V as <-.
assert(Small:bytes<dimword 64) by(unfold bytes;pose proof(header_width_bounds payload);lia).
rewrite w2n_n2w,N.mod_small in Space by exact Small.
lazymatch type of Run with evaluate(_,?en)=_=>set(entry:=en) in Run end.
exists entry,fin;split;[exact Run|split;[reflexivity|split;[reflexivity|split;[exact Mz|split]]]].
- exists (Qz4b.heap_next hp(n2w bytes)),fp,sp;split;assumption.
- assert(W:workspace_layout entry floor st pad).
{ unfold workspace_layout;change(globals entry) with(globals z);rewrite G;cbn [set_locals dec_clock globals].
split;[exists(Qz4b.heap_next hp(n2w bytes));rewrite FLOOKUP_UPDATE;split;[reflexivity|unfold floor;lia]|rewrite !FLOOKUP_UPDATE;auto]. }
split;[exact W|split;[unfold floor;lia|split;assumption]].
Qed.
End Qz414.

Module Qz415.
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
Import Qz3e Qz3d8 Qz3d7 Qz3d4 Qz3d5 Qz3d6.
Local Opaque header_width.
Import Qz3da.
Import Qz3db Qz3d9 Qz3dc.
Import Qz3dd.
Import Qz3de Qz3ba.
Import alignment.

Import Qz3e0 Qz3e2 Qz3e1 Qz3ac.
Import Qz3e3.
Import Qz3fa Qz7.
Import Qz401 Qz3fc Qz39b.
Import Qz2f9 Qz402 Qz3fb Qz3bd.
Import Qz403 Qz404.
Import Qz405 Qz406 Qz9b.
Import Qz407 Qz3e4 Qz3ce Qz5f.
Import Qz408 Qz3de Qz3df.
Import Qz3dc Qz1.
Import Qz409 Qz1b Qz37f Qz40a.
Import Qz40b.
Import SourceSemantics.
Import Qz40c.
Import Qz40d Qz40f.
Lemma slot_prefix_base width base k:slot_prefix width base k=base+slot_prefix width 0 k.
Proof. induction k;cbn [slot_prefix];lia. Qed.
Lemma slot_prefix_monotone width base j k:(j<=k)%nat ->
slot_prefix width base j<=slot_prefix width base k.
Proof. intros H;induction H;[lia|cbn [slot_prefix];lia]. Qed.
Theorem measured_packet_room width base buf floor:
w2n (buf:word64)+base+branch_offset width 0 16<=floor ->
forall i,i<16 ->w2n buf+branch_offset width base i+width i<=floor.
Proof.
intros Room i Small;
replace(w2n buf+branch_offset width base i+width i) with(w2n buf+branch_offset width base(i+1)) by(rewrite branch_offset_step;lia).
unfold branch_offset in *;rewrite slot_prefix_base.
assert(N.to_nat(i+1)<=N.to_nat 16)%nat by lia.
pose proof(slot_prefix_monotone width 0 _ _ H);lia.
Qed.
End Qz415.

Module Qz416.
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
Import Qz3e Qz3d8 Qz3d7 Qz3d4 Qz3d5 Qz3d6.
Local Opaque header_width.
Import Qz3da.
Import Qz3db Qz3d9 Qz3dc.
Import Qz3dd.
Import Qz3de Qz3ba.
Import alignment.
Import Qz3df.
Import Qz3e0 Qz3e2 Qz3e1 Qz3ac.
Import Qz3e3.
Import Qz3ef Qz3ca Qz3b7 Qz2f9 Qz3d4 Qz123.
Theorem header_measure_entry {F} (s t:state 64 F) payload ret:
mapped s ->has_word s(strlit "payload")payload ->evaluate(prepend_header,s)=(Some(panSem.Return ret),t) ->
exists entry fin:state 64 F,evaluate(fill_buffer,entry)=(Some(panSem.Return ret),fin) /\memory t=memory fin /\
locals entry=locals s |+ (strlit "hl",ValWord(n2w(header_width payload))) /\mapped entry /\
globals entry=globals s /\memory entry=memory s /\be entry=be s.
Proof.
intros Map Pay E.
destruct(returned_bind_state _ _ _ _ _ _ _ _ E) as (args & pc & ls & rt & rv & z & fin & A & L & Measure & Run & ->).
cbn [extra.OPT_MMAP eval] in A;rewrite Pay in A;injection A as <-;rewrite(proj1 Map) in L.
assert(Fn:FLOOKUP guest_table(strlit "rlp_list_header_len")=Some([(strlit "payload_len",One)],(function_body guestFn_rlp_list_header_len,One))) by(vm_compute;reflexivity).
destruct(unary_entry_value _ _ _ _ _ _ _ _ Fn L) as (w & [= <-] & Arg & ->).
assert(Pure:@preserves_data F(function_body guestFn_rlp_list_header_len)).
{ apply(arithmetic_body_sound (arithmetic_function 4) (arithmetic_functions_sound 4));vm_compute;reflexivity. }
pose proof(Pure (set_locals ls(dec_clock s)) z _ (proj1 Map) Measure) as Data.
pose proof(f_equal fst Data) as Mem;pose proof(f_equal snd Data) as Gl.
change(memory z=memory s) in Mem;change(globals z=globals s) in Gl.
pose proof(exact_list_length (set_locals ls(dec_clock s)) z payload rv (proj1 Map) Arg Measure) as ->.
pose proof(mapped_preserved _ _ _ _ Measure Map) as Mz;pose proof(evaluate_invariants _ _ _ _ Measure) as (D & _ & BE & _).
lazymatch type of Run with evaluate(_,?st)=_=>set(entry:=st) in Run end.
exists entry,fin;split;[exact Run|split;[reflexivity|split;[reflexivity|split;[exact Mz|]]]];auto.
Qed.
End Qz416.

Module Qz417.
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
Import Qz3e Qz3d8 Qz3d7 Qz3d4 Qz3d5 Qz3d6.
Local Opaque header_width.
Import Qz3da.
Import Qz3db Qz3d9 Qz3dc.
Import Qz3dd.
Import Qz3de Qz3ba.
Import alignment.

Import Qz3e0 Qz3e2 Qz3e1 Qz3ac.
Import Qz3e3.
Import Qz3fa Qz7.
Import Qz401 Qz3fc Qz39b.
Import Qz2f9 Qz402 Qz3fb Qz3bd.
Import Qz403 Qz404.
Import Qz405 Qz406 Qz9b.
Import Qz407 Qz3e4 Qz3ce Qz5f.
Import Qz408 Qz3de Qz3df.
Import Qz3dc Qz1.
Import Qz409 Qz1b Qz37f Qz40a.
Import Qz40b.
Import SourceSemantics.
Import Qz40c.
Import Qz40d Qz40f.
Import Qz105 Qz410.
Import Qz411.

Import Qz413 Qz414 Qz415.
Theorem allocated_branch_packet {F} (s t:state 64 F) frame node hp fp sp payload st pad child tag len value vlen vf ret:
let width:=slot_width child tag len in let sz:=branch_offset width 0 16 in
mapped s ->arena_pointers s hp fp sp ->ordered_arenas hp fp sp ->
FLOOKUP(globals s)(strlit "keccak_st")=Some(ValWord st) ->FLOOKUP(globals s)(strlit "keccak_pad")=Some(ValWord pad) ->
has_word s(strlit "node")node ->has_word s(strlit "k")(n2w 3) ->
has_word s(strlit "hl")(n2w(header_width payload)) ->has_word s(strlit "payload")payload ->
w2n payload+9<dimword 64 ->w2n payload=sz+string_width vlen vf ->
eval s(leaf_field 160)=Some(ValWord value) ->eval s(leaf_field 168)=Some(ValWord vlen) ->first_at s value vlen vf ->
(forall m,holds frame m ->forall a,branch_value_sources node value vlen a ->m a=memory s a) ->
outside_packet frame hp ->holds frame(memory s) ->w2n vlen+9<dimword 64 ->
~cells frame(node+n2w 8)%w ->~cells frame(node+n2w 16)%w ->
(forall i,i<16 ->ordinaryDomain(slot_address node i)) ->
branch_reads frame node child tag len ->
aligned 3 st ->aligned 3 pad ->w2n st+200<=dimword 64 ->w2n pad+136<=dimword 64 ->
disjoint_cells(cells frame)(overlaps_bytes(w2n st)200) ->disjoint_cells(cells frame)(overlaps_bytes(w2n pad)136) ->
(forall i,i<16 ->needs_digest(child i)(tag i)(len i) ->
ordinaryDomain(child i+n2w 16)%w /\w2n(len i)+136<dimword 64 /\~cells frame(child i+n2w 24)%w) ->
evaluate(fill_buffer,s)=(Some(panSem.Return ret),t) ->
let bytes:=header_width payload+w2n payload in ret=ValWord(n2w 0) /\memory t(node+n2w 8)%w=panSem.Word hp /\
memory t(node+n2w 16)%w=panSem.Word(n2w bytes) /\w2n hp+bytes<=w2n heap_limit /\holds frame(memory t).
Proof.
intros width sz M P Ord StG Pg Node Kind Hl Pay Size Sum V L First Sources Outside Own Len C8 C16 Table Reads As Ap Rs Rp St Pad Hash Run bytes.
destruct(fill_packet_reservation s t hp fp sp payload st pad ret M P Ord StG Pg Hl Pay Size Run) as
(entry & fin & Body & Out & Loc & Me & Ae & Work & Limit & Mem & Byte).
set(hw:=header_width payload);set(offset:=branch_offset width hw).
assert(E0:offset 0=hw) by reflexivity.
assert(E16:offset 16=hw+sz) by(unfold offset,sz,branch_offset;apply slot_prefix_base).
assert(K:has_word entry(strlit "node")node /\has_word entry(strlit "k")(n2w 3) /\has_word entry(strlit "buf")hp /\has_word entry(strlit "hl")(n2w hw) /\has_word entry(strlit "payload")payload).
{ unfold has_word;rewrite Loc,!FLOOKUP_UPDATE;auto 6. }
destruct K as (N & K & B & H & PayE).
assert(D:memaddrs entry=memaddrs s) by(rewrite(proj2 M),(proj2 Me);reflexivity).
assert(Field:forall i,eval entry(leaf_field i)=eval s(leaf_field i)).
{ intro;apply(leaf_field_frame s entry node i Node N D);exact(f_equal(fun m=>m(node+n2w i)%w)Mem). }
assert(Fir:first_at entry value vlen vf) by(apply(first_at_frame s entry _ _ _ D Byte);[rewrite Mem;reflexivity|exact First]).
set(floor:=w2n hp+bytes).
assert(Layout:@branch_slot_layout F frame floor st pad node hp offset).
{ apply(branch_layout_from_cells frame floor st pad node hp hw child tag len);try assumption.
- unfold floor;lia.
- apply measured_packet_room;change(w2n hp+hw+sz<=floor);unfold floor,bytes,hw;lia. }
assert(OutSize:offset 16+string_width vlen vf=bytes) by(unfold bytes;rewrite E16;unfold hw;lia).
destruct(branch_buffer_effect entry fin frame floor st pad node hp payload offset value vlen vf ret Layout E0 Me Ae Work
ltac:(rewrite Mem;exact Own) N K B H PayE (eq_trans(Field 160)V)(eq_trans(Field 168)L) Fir
ltac:(rewrite Mem;exact Sources) Outside ltac:(unfold bytes in *;lia) ltac:(rewrite <-N.add_assoc,OutSize;exact Limit) Len C8 C16 Body) as (-> & C & Sz & Fr).
rewrite OutSize in Sz;rewrite Out;auto 7.
Qed.
End Qz417.

Module Qz418.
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
Import Qz3e Qz3d8 Qz3d7 Qz3d4 Qz3d5 Qz3d6.
Local Opaque header_width.
Import Qz3da.
Import Qz3db Qz3d9 Qz3dc.
Import Qz3dd.
Import Qz3de Qz3ba.
Import alignment.

Import Qz3e0 Qz3e2 Qz3e1 Qz3ac.
Import Qz3e3.
Import Qz3fa Qz7.
Import Qz401 Qz3fc Qz39b.
Import Qz2f9 Qz402 Qz3fb Qz3bd.
Import Qz403 Qz404.
Import Qz405 Qz406 Qz9b.
Import Qz407 Qz3e4 Qz3ce Qz5f.
Import Qz408 Qz3de Qz3df.
Import Qz3dc Qz1.
Import Qz409 Qz1b Qz37f Qz40a.
Import Qz40b.
Import SourceSemantics.
Import Qz40c.
Import Qz40d Qz40f.
Import Qz105 Qz410.
Import Qz411.

Import Qz413 Qz414 Qz415.
Import Qz416 Qz417 Qz3ca.
Theorem measured_branch_packet {F} (s t:state 64 F) frame node hp fp sp payload st pad child tag len value vlen vf ret:
let width:=slot_width child tag len in let sz:=branch_offset width 0 16 in
mapped s ->arena_pointers s hp fp sp ->ordered_arenas hp fp sp ->
FLOOKUP(globals s)(strlit "keccak_st")=Some(ValWord st) ->FLOOKUP(globals s)(strlit "keccak_pad")=Some(ValWord pad) ->
has_word s(strlit "node")node ->has_word s(strlit "k")(n2w 3) ->
has_word s(strlit "payload")payload ->
w2n payload+9<dimword 64 ->w2n payload=sz+string_width vlen vf ->
eval s(leaf_field 160)=Some(ValWord value) ->eval s(leaf_field 168)=Some(ValWord vlen) ->first_at s value vlen vf ->
(forall m,holds frame m ->forall a,branch_value_sources node value vlen a ->m a=memory s a) ->
outside_packet frame hp ->holds frame(memory s) ->w2n vlen+9<dimword 64 ->
~cells frame(node+n2w 8)%w ->~cells frame(node+n2w 16)%w ->
(forall i,i<16 ->ordinaryDomain(slot_address node i)) ->
branch_reads frame node child tag len ->
aligned 3 st ->aligned 3 pad ->w2n st+200<=dimword 64 ->w2n pad+136<=dimword 64 ->
disjoint_cells(cells frame)(overlaps_bytes(w2n st)200) ->disjoint_cells(cells frame)(overlaps_bytes(w2n pad)136) ->
(forall i,i<16 ->needs_digest(child i)(tag i)(len i) ->
ordinaryDomain(child i+n2w 16)%w /\w2n(len i)+136<dimword 64 /\~cells frame(child i+n2w 24)%w) ->
evaluate(prepend_header,s)=(Some(panSem.Return ret),t) ->
let bytes:=header_width payload+w2n payload in ret=ValWord(n2w 0) /\memory t(node+n2w 8)%w=panSem.Word hp /\
memory t(node+n2w 16)%w=panSem.Word(n2w bytes) /\w2n hp+bytes<=w2n heap_limit /\holds frame(memory t).
Proof.
intros width sz M P Ord StG Pg Node Kind Pay Size Sum V L First Sources Outside Own Len C8 C16 Table Reads As Ap Rs Rp St Pad Hash Run bytes.
destruct(header_measure_entry s t payload ret M Pay Run) as (entry & fin & Body & Out & Loc & Me & G & Mem & BE).
assert(K:has_word entry(strlit "node")node /\has_word entry(strlit "k")(n2w 3) /\has_word entry(strlit "hl")(n2w(header_width payload)) /\has_word entry(strlit "payload")payload).
{ unfold has_word;rewrite Loc,!FLOOKUP_UPDATE;auto. }
destruct K as (N & KindE & H & PayE).
assert(D:memaddrs entry=memaddrs s) by(rewrite(proj2 M),(proj2 Me);reflexivity).
assert(Field:forall i,eval entry(leaf_field i)=eval s(leaf_field i)).
{ intro;apply(leaf_field_frame s entry node i Node N D);exact(f_equal(fun m=>m(node+n2w i)%w)Mem). }
assert(Fir:first_at entry value vlen vf) by(apply(first_at_frame s entry _ _ _ D BE);[rewrite Mem;reflexivity|exact First]).
rewrite Out;apply(allocated_branch_packet entry fin frame node hp fp sp payload st pad child tag len value vlen vf ret);
try assumption;try solve[unfold arena_pointers;rewrite G;exact P|rewrite G;assumption|rewrite Mem;assumption].
- exact(eq_trans(Field 160)V).
- exact(eq_trans(Field 168)L).
Qed.
End Qz418.

Module Qz419.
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
Import Qz3e Qz3d8 Qz3d7 Qz3d4 Qz3d5 Qz3d6.
Local Opaque header_width.
Import Qz3da.
Import Qz3db Qz3d9 Qz3dc.
Import Qz3dd.
Import Qz3de Qz3ba.
Import alignment.

Import Qz3e0 Qz3e2 Qz3e1 Qz3ac.
Import Qz3e3.
Import Qz3fa Qz7.
Import Qz401 Qz3fc Qz39b.
Import Qz2f9 Qz402 Qz3fb Qz3bd.
Import Qz403 Qz404.
Import Qz405 Qz406 Qz9b.
Import Qz407 Qz3e4 Qz3ce Qz5f.
Import Qz408 Qz3de Qz3df.
Import Qz3dc Qz1.
Import Qz409 Qz1b Qz37f Qz40a.
Import Qz40b.
Import SourceSemantics.
Import Qz40c.
Import Qz105 Qz3b6 Qz60 Qz37f Qz386 Qz4d Qz61 Qz2.
Import Qz40f Qz3e4 Qz3b9 Qz3b7.
Theorem branch_value_sum {F} (s t:state 64 F) n value len first:
code s=guest_table ->has_word s payload_key(n2w n) ->eval s value_ptr_expr=Some(ValWord value) ->
eval s value_size_expr=Some(ValWord len) ->first_at s value len first ->evaluate(value_add,s)=(None,t) ->
has_word t payload_key(n2w(n+string_width len first)).
Proof.
intros Code Base Ptr Len Read Run;destruct(normal_bind _ _ _ _ _ _ _ Run)
as (vs & pc & ls & rt & val & z & fin & A & L & Call & Update & ->).
cbn [extra.OPT_MMAP] in A;rewrite Ptr,Len in A;injection A as <-.
assert(D:FLOOKUP guest_table(strlit "rlp_value_encoded_len")=Some([(strlit "p",One);(strlit "n",One)],(function_body guestFn_rlp_value_encoded_len,One))) by(vm_compute;reflexivity).
change(lookup_code(code s)(strlit "rlp_value_encoded_len")[ValWord value;ValWord len]=Some(pc,(ls,rt))) in L.
rewrite Code in L;destruct(two_word_lookup _ _ _ _ _ _ _ _ _ _ D L) as [-> [-> ->]].
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st) in Call end.
assert(Keys:has_word entry(strlit "p")value /\has_word entry(strlit "n")len).
{ unfold entry,has_word;cbn [set_locals locals list.ZIP list.MAP List.map];rewrite !FLOOKUP_FUPDATE_LIST;split;reflexivity. }
assert(First:first_octet entry(strlit "p")len first).
{ unfold first_octet,first_at in *;destruct((n2w 0<+len)%w);[cbn [eval];rewrite(proj1 Keys)|];exact Read. }
pose proof(exact_value_measure entry z len first val Code (proj2 Keys) First Call) as ->.
lazymatch type of Update with evaluate(_,?st)=_=>set(resumed:=st) in Update end.
assert(K:has_word resumed payload_key(n2w n) /\has_word resumed(strlit "vl2")(n2w(string_width len first))).
{ unfold resumed,has_word,payload_key;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto. }
apply leave_word;[discriminate|exact(payload_add _ _ _ _ _ (proj1 K)(proj2 K) Update)].
Qed.

Theorem branch_payload_measure {F} (s t:state 64 F) frame node child tag len value vlen vf base:
let width:=slot_width child tag len in
branch_reads frame node child tag len ->(forall k,k<16 ->ordinaryDomain(slot_address node k)) ->
mapped s ->holds frame(memory s) ->has_word s(strlit "node")node ->has_word s payload_key(n2w base) ->
eval s value_ptr_expr=Some(ValWord value) ->eval s value_size_expr=Some(ValWord vlen) ->first_at s value vlen vf ->
evaluate(branch_sizes,s)=(None,t) ->
has_word t payload_key(n2w(branch_offset width base 16+string_width vlen vf)).
Proof.
intros width Reads Dom M Own Node P Ptr Len First E;destruct(normal_decl _ _ _ _ _ _ E) as (x & z & [= <-] & Body & ->).
set(start:=set_var(strlit "i")(ValWord(n2w 0))s) in *.
destruct(sequence_normal _ _ _ _ Body) as (u & Loop & Last).
assert(K:has_word start(strlit "node")node /\has_word start(strlit "i")(n2w 0) /\has_word start payload_key(n2w base)).
{ unfold start,has_word,payload_key;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto. }
destruct K as (Nd & Id & Pay).
pose proof(exact_branch_measure start u frame node child tag len base 0 Reads Dom M Own ltac:(lia) Nd Id Pay Loop) as Sum.
assert(Nu:has_word u(strlit "node")node) by(unfold has_word;rewrite(framed_sound(strlit "node") child_size_loop eq_refl start u None Loop Logic.I);exact Nd).
pose proof(f_equal fst(scan_keeps_data start u None (proj1 M) Loop)) as Mem;change(memory u=memory s) in Mem.
pose proof(evaluate_invariants _ _ _ _ Loop) as (D & _ & Endian & _).
assert(Fld:forall i,eval u(leaf_field i)=eval s(leaf_field i)).
{ intro;apply(leaf_field_frame s u node _ Node Nu D);exact(f_equal(fun m=>m(node+n2w i)%w)Mem). }
assert(Fir:first_at u value vlen vf) by(apply(first_at_frame s u _ _ _ D Endian);[exact(f_equal(fun m=>m(byte_align value))Mem)|exact First]).
apply leave_word;[discriminate|exact(branch_value_sum u z _ _ _ _ (eq_trans(evaluate_code_invariant _ _ _ _ Loop)(proj1 M))
Sum (eq_trans(Fld 160) Ptr)(eq_trans(Fld 168) Len) Fir Last)].
Qed.
End Qz419.

Module Qz41a.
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
Import Qz3e Qz3d8 Qz3d7 Qz3d4 Qz3d5 Qz3d6.
Local Opaque header_width.
Import Qz3da.
Import Qz3db Qz3d9 Qz3dc.
Import Qz3dd.
Import Qz3de Qz3ba.
Import alignment.

Import Qz3e0 Qz3e2 Qz3e1 Qz3ac.
Import Qz3e3.
Import Qz3fa Qz7.
Import Qz401 Qz3fc Qz39b.
Import Qz2f9 Qz402 Qz3fb Qz3bd.
Import Qz403 Qz404.
Import Qz405 Qz406 Qz9b.
Import Qz407 Qz3e4 Qz3ce Qz5f.
Import Qz408 Qz3de Qz3df.
Import Qz3dc Qz1.
Import Qz409 Qz1b Qz37f Qz40a.
Import Qz40b.
Import SourceSemantics.
Import Qz40c.
Import Qz40d Qz40f.
Import Qz105 Qz410.
Import Qz411.

Import Qz413 Qz414 Qz415.
Import Qz416 Qz417 Qz3ca.
Import Qz418 Qz3f1 Qz419 Qz3bb Qz3b9 Qz123 Qz3b7.
Lemma branch_sizing_pure {F} (s t:state 64 F):code s=guest_table ->evaluate(branch_sizes,s)=(None,t) ->memory_globals t=memory_globals s.
Proof.
intros C Run;destruct(normal_decl _ _ _ _ _ _ Run) as (x & z & [= <-] & Body & ->).
set(entry:=set_var(strlit "i")(ValWord(n2w 0))s) in *.
destruct(seq_done _ _ _ _ Body) as (u & Loop & V).
assert(Read:@preserves_data F value_add) by(apply(arithmetic_body_sound (arithmetic_function 6)(arithmetic_functions_sound 6));vm_compute;reflexivity).
exact(eq_trans(Read u z None(eq_trans(evaluate_code_invariant _ _ _ _ Loop)C) V)(scan_keeps_data entry u None C Loop)).
Qed.
Theorem finish_branch_frame {F} (s t:state 64 F) frame fr node hp fp sp st pad child tag len value vlen vf ret:
let width:=slot_width child tag len in let sz:=branch_offset width 0 16 in
mapped s ->arena_pointers s hp fp sp ->ordered_arenas hp fp sp ->
FLOOKUP(globals s)(strlit "keccak_st")=Some(ValWord st) ->FLOOKUP(globals s)(strlit "keccak_pad")=Some(ValWord pad) ->
has_word s(strlit "node")node ->has_word s(strlit "fr")fr ->memory s node=panSem.Word(n2w 3) ->
memory s(fr+n2w 40)%w=panSem.Word(n2w 0) ->
sz+string_width vlen vf+9<dimword 64 ->
eval s(leaf_field 160)=Some(ValWord value) ->eval s(leaf_field 168)=Some(ValWord vlen) ->first_at s value vlen vf ->
(forall m,holds frame m ->forall a,branch_value_sources node value vlen a ->m a=memory s a) ->
outside_packet frame hp ->holds frame(memory s) ->w2n vlen+9<dimword 64 ->
~cells frame(node+n2w 8)%w ->~cells frame(node+n2w 16)%w ->
(forall i,i<16 ->ordinaryDomain(slot_address node i)) ->
branch_reads frame node child tag len ->
aligned 3 st ->aligned 3 pad ->w2n st+200<=dimword 64 ->w2n pad+136<=dimword 64 ->
disjoint_cells(cells frame)(overlaps_bytes(w2n st)200) ->disjoint_cells(cells frame)(overlaps_bytes(w2n pad)136) ->
(forall i,i<16 ->needs_digest(child i)(tag i)(len i) ->
ordinaryDomain(child i+n2w 16)%w /\w2n(len i)+136<dimword 64 /\~cells frame(child i+n2w 24)%w) ->
evaluate(function_body guestFn__node_rlp_finish,s)=(Some(panSem.Return ret),t) ->
let count:=sz+string_width vlen vf in let bytes:=header_width(n2w count:word64)+count in ret=ValWord(n2w 0) /\memory t(node+n2w 8)%w=panSem.Word hp /\
memory t(node+n2w 16)%w=panSem.Word(n2w bytes) /\w2n hp+bytes<=w2n heap_limit /\holds frame(memory t).
Proof.
intros width sz M Ptrs Ord StG Pg Node Fr Tag Initial Small V L First Sources Outside Own Len C8 C16 Table Reads As Ap Rs Rp St Pad Hash Run count bytes.
destruct(returned_decl _ _ _ _ _ _ _ Run) as (k & u & Read & A & ->).
assert(Ek:k=ValWord(n2w 3)) by(apply(actual_frame_value s _ node 0 _ _ Node);[rewrite(proj1 WORD_ADD_0);exact Tag|exact Read]);subst k.
destruct(returned_decl _ _ _ _ _ _ _ A) as (pay & v & Rp0 & B & ->).
assert(Vp:pay=ValWord(n2w 0)).
{ lazymatch type of Rp0 with eval ?st _=_=>eapply(actual_frame_value st (strlit "fr") fr 40 (n2w 0) pay);[|exact Initial|exact Rp0] end.
unfold has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Fr. }
subst pay;destruct(returned_decl _ _ _ _ _ _ _ B) as (cbuf & w & Rc & D0 & ->).
destruct(returned_decl _ _ _ _ _ _ _ D0) as (clen & last & Rl & E & ->).
lazymatch type of E with evaluate(_,?st)=_=>set(entry:=st) in E end.
change(evaluate(Seq(when_tag 2 extension_sizes)(Seq(when_tag 3 branch_sizes)prepend_header),entry)=(Some(panSem.Return ret),last)) in E.
destruct(seq_return_after _ _ _ _ _ (fun a b v R=>ordinary_or_raise_sound (when_tag 2 extension_sizes) eq_refl a b (Some(panSem.Return v)) R) E) as (mid & Ext & Later).
assert(Keys:has_word entry(strlit "node")node /\has_word entry(strlit "k")(n2w 3) /\has_word entry payload_key(n2w 0)).
{ unfold entry,has_word,payload_key;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto. }
destruct Keys as (Ne & Ke & Pe).
rewrite evaluate_eqn in Ext;cbn [when_tag evaluate_body eval] in Ext;rewrite Ke in Ext;change(evaluate(panLang.Skip,entry)=(None,mid)) in Ext;rewrite evaluate_eqn in Ext;injection Ext as <-.
destruct(seq_return_after _ _ _ _ _ (fun a b v R=>ordinary_or_raise_sound (when_tag 3 branch_sizes) eq_refl a b (Some(panSem.Return v)) R) Later) as (mid & Scan & Header).
rewrite evaluate_eqn in Scan;cbn [when_tag evaluate_body eval] in Scan;rewrite Ke in Scan;change(evaluate(branch_sizes,entry)=(None,mid)) in Scan.
assert(Fe:forall i,eval entry(leaf_field i)=eval s(leaf_field i)) by(intro;apply(leaf_field_frame s entry node i Node Ne);reflexivity).
pose proof(branch_payload_measure entry mid frame node child tag len value vlen vf 0 Reads Table M Own Ne Pe (eq_trans(Fe 160)V)(eq_trans(Fe 168)L) First Scan) as Measured.
pose proof(branch_sizing_pure entry mid (proj1 M) Scan) as Data.
pose proof(f_equal fst Data) as Mem;pose proof(f_equal snd Data) as G;change(memory mid=memory s) in Mem;change(globals mid=globals s) in G.
pose proof(evaluate_invariants _ _ _ _ Scan) as (D & _ & BE & _).
assert(Nm:has_word mid(strlit "node")node) by(unfold has_word;rewrite(framed_sound(strlit "node") branch_sizes eq_refl entry mid None Scan Logic.I);exact Ne).
assert(Km:has_word mid(strlit "k")(n2w 3)) by(unfold has_word;rewrite(framed_sound(strlit "k") branch_sizes eq_refl entry mid None Scan Logic.I);exact Ke).
assert(Fm:forall i,eval mid(leaf_field i)=eval s(leaf_field i)) by(intro;apply(leaf_field_frame s mid node _ Node Nm D);rewrite Mem;reflexivity).
assert(Fir:first_at mid value vlen vf) by(apply(first_at_frame s mid _ _ _ D BE);[rewrite Mem;reflexivity|exact First]).
assert(C:w2n(n2w count:word64)=count) by(rewrite w2n_n2w,N.mod_small;[reflexivity|unfold count;lia]).
pose proof(measured_branch_packet mid last frame node hp fp sp (n2w count) st pad child tag len value vlen vf ret
(mapped_preserved _ _ _ _ Scan M) ltac:(unfold arena_pointers;rewrite G;exact Ptrs) Ord ltac:(rewrite G;exact StG) ltac:(rewrite G;exact Pg)
Nm Km Measured ltac:(rewrite C;exact Small) C (eq_trans(Fm 160)V)(eq_trans(Fm 168)L) Fir
ltac:(rewrite Mem;exact Sources) Outside ltac:(rewrite Mem;exact Own) Len C8 C16 Table Reads As Ap Rs Rp St Pad Hash Header) as Result.
cbn zeta in Result;rewrite C in Result;exact Result.
Qed.
End Qz41a.

Module Qz41b.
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
Import Qz3e Qz3d8 Qz3d7 Qz3d4 Qz3d5 Qz3d6.
Local Opaque header_width.
Import Qz3da.
Import Qz3db Qz3d9 Qz3dc.
Import Qz3dd.
Import Qz3de Qz3ba.
Import alignment.

Import Qz3e0 Qz3e2 Qz3e1 Qz3ac.
Import Qz3e3.
Import Qz3fa Qz7.
Import Qz401 Qz3fc Qz39b.
Import Qz2f9 Qz402 Qz3fb Qz3bd.
Import Qz403 Qz404.
Import Qz405 Qz406 Qz9b.
Import Qz407 Qz3e4 Qz3ce Qz5f.
Import Qz408 Qz3de Qz3df.
Definition extension_ref_output:=match after_compact with Seq _ (If _ _ p)=>p|_=>panLang.Skip end.
Example actual_extension_ref:extension_ref_output=DecCall(strlit "w3") One(strlit "node_write_ref")
[leaf_field 48;fill_cursor](advance_output(strlit "w3")).
Proof. reflexivity. Qed.
Theorem extension_ref_advance {F} (s t:state 64 F) child buf off:
mapped s ->has_word s(strlit "buf")buf ->has_word s offset_key(n2w off) ->eval s(leaf_field 48)=Some(ValWord child) ->
w2n buf+off+33<=dimword 64 ->evaluate(extension_ref_output,s)=(None,t) ->
let width:=w2n(reference_width s child) in
has_word t offset_key(n2w(off+width)) /\(guest_arenas s ->guest_arenas t) /\
forall frame,disjoint_cells(cells frame)(overlaps_bytes(w2n buf+off)width) ->
(needs_digest child(child_tag s child)(child_length s child) ->digest_area s child(child_length s child)frame) ->
holds frame(memory s) ->holds frame(memory t).
Proof.
intros M B O Child Room E width;rewrite actual_extension_ref in E.
assert(Pos:w2n(buf+n2w off)%w=w2n buf+off) by(apply frame_slot_offset;lia).
destruct(reference_binding s t (strlit "w3") (leaf_field 48) fill_cursor (advance_output(strlit "w3"))
child (buf+n2w off)%w M Child (cursor_value s buf off B O) ltac:(rewrite Pos;lia) E)
as (mid & last & Update & -> & L & _ & Safe & Keep).
assert(Keys:has_word mid offset_key(n2w off) /\has_word mid(strlit "w3")(n2w width)).
{ unfold has_word,width,offset_key;rewrite !L,!FLOOKUP_UPDATE,n2w_w2n;auto. }
pose proof(offset_add mid last _ off width (proj1 Keys)(proj2 Keys) Update) as New.
destruct(assignment_state _ _ _ _ Update) as (v & _ & ->).
split;[apply leave_word;[discriminate|exact New]|split;[exact Safe|rewrite Pos in Keep;exact Keep]].
Qed.
End Qz41b.

Module Qz41c.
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
Import Qz3e Qz3d8 Qz3d7 Qz3d4 Qz3d5 Qz3d6.
Local Opaque header_width.
Import Qz3da.
Import Qz3db Qz3d9 Qz3dc.
Import Qz3dd.
Import Qz3de Qz3ba.
Import alignment.

Import Qz3e0 Qz3e2 Qz3e1 Qz3ac.
Import Qz3e3.
Import Qz3fa Qz7.
Import Qz401 Qz3fc Qz39b.
Import Qz2f9 Qz402 Qz3fb Qz3bd.
Import Qz403 Qz404.
Import Qz405 Qz406 Qz9b.
Import Qz407 Qz3e4 Qz3ce Qz5f.
Import Qz408 Qz3de Qz3df.
Import Qz3dc Qz1.
Import Qz409 Qz1b Qz37f Qz40a.
Import Qz40b.
Import SourceSemantics.
Import Qz40c.
Import Qz40d Qz40f.
Import Qz105.
Import Qz41b Qz410.
Lemma digest_area_transport {F} (s t:state 64 F) child len frame:
globals t=globals s ->memaddrs t=memaddrs s ->digest_area s child len frame ->digest_area t child len frame.
Proof. intros G D;unfold digest_area;rewrite G,D;auto. Qed.
Theorem extension_output_effect {F} (s t:state 64 F) frame node buf off compact clen cf child tag len:
mapped s ->guest_arenas s ->has_word s(strlit "node")node ->has_word s(strlit "k")(n2w 2) ->
has_word s(strlit "buf")buf ->has_word s offset_key(n2w off) ->
has_word s(strlit "cbuf")compact ->has_word s(strlit "clen")clen ->first_at s compact clen cf ->
eval s(leaf_field 48)=Some(ValWord child) ->
(forall m,holds frame m ->m(node+n2w 48)%w=memory s(node+n2w 48)%w /\m child=panSem.Word tag /\m(child+n2w 16)%w=panSem.Word len) ->
let start:=w2n buf+off in let ks:=string_width clen cf in let rs:=w2n(ref_model child tag len) in
start+ks+128<dimword 64 ->w2n clen+9<dimword 64 ->outside_packet frame buf ->
start+ks+rs<=w2n heap_limit ->(needs_digest child tag len ->digest_area s child len frame) ->
holds frame(memory s) ->evaluate(nonbranch_output,s)=(None,t) ->
has_word t offset_key(n2w(off+ks+rs)) /\guest_arenas t /\holds frame(memory t).
Proof.
intros Map Arena Node Kind Buf Off Compact Length CFirst Ptr Saved start ks rs Room CS Away Fit Perm Own Run.
assert(KAt:w2n(buf+n2w off)%w=start) by(unfold start;apply frame_slot_offset;lia).
destruct(encoding_binding s t (strlit "w") fill_cursor (Var Local(strlit "cbuf")) (Var Local(strlit "clen"))
after_compact (buf+n2w off)%w compact clen cf Map (cursor_value _ _ _ Buf Off) Compact Length
CFirst ltac:(rewrite KAt;lia) CS Run) as (st & last & Tail & -> & G & L & Ms & Endian & Frame).
change(unchanged_around_bytes s st (w2n(buf+n2w off)%w) ks) in Frame;rewrite KAt in Frame.
destruct(seq_done _ _ _ _ Tail) as (mid & Adv & Choice).
assert(Old:has_word st offset_key(n2w off)) by(unfold has_word;rewrite L,FLOOKUP_UPDATE;exact Off).
assert(Emit:has_word st(strlit "w")(n2w ks)) by(unfold has_word;rewrite L,FLOOKUP_UPDATE;reflexivity).
pose proof(offset_add st mid (strlit "w") off ks Old Emit Adv) as New.
destruct(assignment_state _ _ _ _ Adv) as (v & _ & ->).
lazymatch type of Choice with evaluate(_,?mid)=_=>set(current:=mid) in * end.
assert(Keys:has_word current(strlit "k")(n2w 2) /\has_word current(strlit "buf")buf /\has_word current(strlit "node")node).
{ unfold current,has_word;cbn [set_var set_locals locals];rewrite L,!FLOOKUP_UPDATE;auto. }
destruct Keys as (K & B & N).
rewrite evaluate_eqn in Choice;cbn [evaluate_body eval] in Choice;rewrite K in Choice.
change(evaluate(extension_ref_output,current)=(None,last)) in Choice.
assert(D:memaddrs current=memaddrs s) by(exact(eq_trans(proj2 Ms)(eq_sym(proj2 Map)))).
assert(Kept:holds frame(memory current)).
{ apply(holds_local frame (memory s)(memory current));[intros a Live;apply Frame;specialize(Away a Live);unfold start in *;lia|exact Own]. }
destruct(Saved _ Kept) as (ChildEq & Tag & Len).
assert(Field:eval current(leaf_field 48)=eval s(leaf_field 48)) by(exact(leaf_field_frame s current node 48 Node N D ChildEq)).
assert(Tg:child_tag current child=tag) by(unfold child_tag;rewrite Tag;reflexivity).
assert(Ln:child_length current child=len) by(unfold child_length;rewrite Len;reflexivity).
assert(W:w2n(reference_width current child)=rs) by(unfold reference_width;rewrite Tg,Ln;reflexivity).
destruct(extension_ref_advance current last child buf (off+ks) Ms B New (eq_trans Field Ptr) ltac:(unfold start in Room;lia) Choice) as (Cursor & Safe & FrameEnd).
rewrite W in Cursor,FrameEnd;rewrite Tg,Ln in FrameEnd.
split;[apply leave_word;[discriminate|exact Cursor]|split].
- apply Safe;apply(globals_give_arenas s current (eq_sym G) Arena).
- apply FrameEnd;[intros a Live Over;specialize(Away a Live);unfold overlaps_bytes in Over;unfold start in Fit;lia|intros Need;apply(digest_area_transport s current _ _ _ G D (Perm Need))|exact Kept].
Qed.
End Qz41c.

Module Qz41d.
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
Import Qz3e Qz3d8 Qz3d7 Qz3d4 Qz3d5 Qz3d6.
Local Opaque header_width.
Import Qz3da.
Import Qz3db Qz3d9 Qz3dc.
Import Qz3dd.
Import Qz3de Qz3ba.
Import alignment.

Import Qz3e0 Qz3e2 Qz3e1 Qz3ac.
Import Qz3e3.
Import Qz3fa Qz7.
Import Qz401 Qz3fc Qz39b.
Import Qz2f9 Qz402 Qz3fb Qz3bd.
Import Qz403 Qz404.
Import Qz405 Qz406 Qz9b.
Import Qz407 Qz3e4 Qz3ce Qz5f.
Import Qz408 Qz3de Qz3df.
Import Qz3dc Qz1.
Import Qz409 Qz1b Qz37f Qz40a.
Import Qz40b.
Import SourceSemantics.
Import Qz40c.
Import Qz40d Qz40f.
Import Qz105 Qz410.
Import Qz411.

Import Qz416 Qz414 Qz3ca.
Theorem measured_packet_reservation {F} (s t:state 64 F) hp fp sp payload st pad ret:
mapped s ->arena_pointers s hp fp sp ->ordered_arenas hp fp sp ->
FLOOKUP(globals s)(strlit "keccak_st")=Some(ValWord st) ->
FLOOKUP(globals s)(strlit "keccak_pad")=Some(ValWord pad) ->
has_word s(strlit "payload")payload ->
w2n payload+9<dimword 64 ->evaluate(prepend_header,s)=(Some(panSem.Return ret),t) ->
let bytes:=header_width payload+w2n payload in let floor:=w2n hp+bytes in
exists entry fin:state 64 F,evaluate(buffer_tail,entry)=(Some(panSem.Return ret),fin) /\
memory t=memory fin /\locals entry=(locals s |+ (strlit "hl",ValWord(n2w(header_width payload)))) |+ (strlit "buf",ValWord hp) /\
mapped entry /\guest_arenas entry /\workspace_layout entry floor st pad /\floor<=w2n heap_limit /\
memory entry=memory s /\be entry=be s.
Proof.
intros M P Ord St Pad Pay Small Run.
destruct(header_measure_entry s t payload ret M Pay Run) as (u & last & Fill & Out & Loc & Mu & G & Mem & BE).
assert(K:has_word u(strlit "hl")(n2w(header_width payload)) /\has_word u(strlit "payload")payload).
{ unfold has_word;rewrite Loc,!FLOOKUP_UPDATE;auto. }
destruct(fill_packet_reservation u last hp fp sp payload st pad ret Mu ltac:(unfold arena_pointers;rewrite G;exact P) Ord
ltac:(rewrite G;exact St) ltac:(rewrite G;exact Pad) (proj1 K)(proj2 K) Small Fill) as
(entry & fin & Body & Out2 & L & M2 & A & W & Hi & Mem2 & BE2).
exists entry,fin;rewrite Out,Out2,L,Loc;split;[exact Body|split;[reflexivity|split;[reflexivity|split;[exact M2|split;[exact A|split;[exact W|split;[exact Hi|split;congruence]]]]]]].
Qed.
End Qz41d.

Module Qz41e.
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
Import Qz3e Qz3d8 Qz3d7 Qz3d4 Qz3d5 Qz3d6.
Local Opaque header_width.
Import Qz3da.
Import Qz3db Qz3d9 Qz3dc.
Import Qz3dd.
Import Qz3de Qz3ba.
Import alignment.

Import Qz3e0 Qz3e2 Qz3e1 Qz3ac.
Import Qz3e3.
Import Qz3fa Qz7.
Import Qz401 Qz3fc Qz39b.
Import Qz2f9 Qz402 Qz3fb Qz3bd.
Import Qz403 Qz404.
Import Qz405 Qz406 Qz9b.
Import Qz407 Qz3e4 Qz3ce Qz5f.
Import Qz408 Qz3de Qz3df.
Import Qz3dc Qz1.
Import Qz409 Qz1b Qz37f Qz40a.
Import Qz40b.
Import SourceSemantics.
Import Qz40c.
Import Qz40d Qz40f.
Import Qz105.
Import Qz41b Qz410.
Theorem packet_digest_area {F} (s:state 64 F) frame buf floor st pad child len:
mapped s ->workspace_layout s floor st pad ->w2n buf<=floor ->outside_packet frame buf ->
aligned 3 st ->aligned 3 pad ->w2n st+200<=dimword 64 ->w2n pad+136<=dimword 64 ->
disjoint_cells(cells frame)(overlaps_bytes(w2n st)200) ->disjoint_cells(cells frame)(overlaps_bytes(w2n pad)136) ->
ordinaryDomain(child+n2w 16)%w ->w2n len+136<dimword 64 ->~cells frame(child+n2w 24)%w ->digest_area s child len frame.
Proof.
intros Map ((hp & Hp & Above & High) & St & Pad) Buf Away Al Ap Rs Rp DS DP D Size Sep.
exists hp,st,pad;repeat split;try assumption;try solve[rewrite(proj2 Map);exact D].
all:intros a Live Over;specialize(Away a Live);unfold overlaps_bytes in Over;lia.
Qed.
End Qz41e.

Module Qz41f.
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
Import Qz3e Qz3d8 Qz3d7 Qz3d4 Qz3d5 Qz3d6.
Local Opaque header_width.
Import Qz3da.
Import Qz3db Qz3d9 Qz3dc.
Import Qz3dd.
Import Qz3de Qz3ba.
Import alignment.

Import Qz3e0 Qz3e2 Qz3e1 Qz3ac.
Import Qz3e3.
Import Qz3fa Qz7.
Import Qz401 Qz3fc Qz39b.
Import Qz2f9 Qz402 Qz3fb Qz3bd.
Import Qz403 Qz404.
Import Qz405 Qz406 Qz9b.
Import Qz407 Qz3e4 Qz3ce Qz5f.
Import Qz408 Qz3de Qz3df.
Import Qz3dc Qz1.
Import Qz409 Qz1b Qz37f Qz40a.
Import Qz40b.
Import SourceSemantics.
Import Qz40c.
Import Qz40d Qz40f.
Import Qz105 Qz410.
Import Qz411.
Import Qz41c.
Theorem extension_buffer_effect {F} (s t:state 64 F) frame node buf payload compact clen cf child tag len ret:
mapped s ->guest_arenas s ->holds frame(memory s) ->has_word s(strlit "node")node ->has_word s(strlit "k")(n2w 2) ->
has_word s(strlit "buf")buf ->has_word s(strlit "hl")(n2w(header_width payload)) ->has_word s(strlit "payload")payload ->
has_word s(strlit "cbuf")compact ->has_word s(strlit "clen")clen ->
first_at s compact clen cf ->((n2w 0<+clen)%w=true ->w2n(byte_align compact)+8<=w2n buf) ->
eval s(leaf_field 48)=Some(ValWord child) ->
(forall m,holds frame m ->m(node+n2w 48)%w=memory s(node+n2w 48)%w /\m child=panSem.Word tag /\m(child+n2w 16)%w=panSem.Word len) ->
outside_packet frame buf ->(needs_digest child tag len ->digest_area s child len frame) ->
let hw:=header_width payload in let ks:=string_width clen cf in let rs:=w2n(ref_model child tag len) in
w2n buf+hw+ks+rs<=w2n heap_limit ->w2n clen+9<dimword 64 ->~cells frame(node+n2w 8)%w ->~cells frame(node+n2w 16)%w ->
evaluate(buffer_tail,s)=(Some(panSem.Return ret),t) ->
ret=ValWord(n2w 0) /\memory t(node+n2w 8)%w=panSem.Word buf /\memory t(node+n2w 16)%w=panSem.Word(n2w(hw+ks+rs)) /\holds frame(memory t).
Proof.
intros Map Arena Own Node Kind Buf Hl Pay Comp Cl First Low Ptr Sources Outside Perm hw ks rs Fit Size C8 C16 E.
assert(R:w2n buf+hw+ks+128<dimword 64) by(change(w2n heap_limit) with 2952790016 in Fit;change(dimword 64) with 18446744073709551616;lia).
destruct(seq_return_after fill_header_call _ s t ret (fun a b v R=>ordinary_or_raise_sound fill_header_call eq_refl a b (Some(panSem.Return v)) R) E) as (u & Header & Rest).
destruct(fill_header_frame s u buf payload (proj1 Map) Buf Pay ltac:(unfold hw in R;lia) Header) as (L & G & HF).
destruct(returned_decl _ _ _ _ _ _ _ Rest) as (off & fin & Read & Body & ->).
change(FLOOKUP(locals u)(strlit "hl")=Some off) in Read;rewrite L,Hl in Read;injection Read as <-.
lazymatch type of Body with evaluate(Seq ?p _,?st)=_=>set(entry:=st) in *;
destruct(seq_return_after p _ entry fin ret (fun a b v R=>ordinary_or_raise_sound p eq_refl a b (Some(panSem.Return v)) R) Body) as (mid & Choose & Publish) end.
assert(Keys:has_word entry(strlit "node")node /\has_word entry(strlit "k")(n2w 2) /\has_word entry(strlit "buf")buf /\has_word entry offset_key(n2w hw) /\has_word entry(strlit "cbuf")compact /\has_word entry(strlit "clen")clen).
{ unfold entry,has_word,offset_key;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE,L;auto 8. }
destruct Keys as (N & K & B & Off & C & Clen).
assert(Owned:holds frame(memory entry)).
{ apply(holds_local frame (memory s)(memory entry));[intros a Live;apply HF;specialize(Outside a Live);unfold hw in Fit;lia|exact Own]. }
pose proof(evaluate_invariants _ _ _ _ Header) as (D & _ & Byte & _).
destruct(Sources _ Owned) as (Field & _).
assert(Fir:first_at entry compact clen cf).
{ destruct((n2w 0<+clen)%w) eqn:Pos;[|unfold first_at in *;rewrite Pos in *;exact First].
apply(first_at_frame s entry _ _ _ D Byte);[apply HF;left;apply Low;reflexivity|exact First]. }
rewrite evaluate_eqn in Choose;cbn [evaluate_body eval] in Choose;rewrite K in Choose.
change(evaluate(nonbranch_output,entry)=(None,mid)) in Choose.
destruct(extension_output_effect entry mid frame node buf hw compact clen cf child tag len (mapped_preserved _ _ _ _ Header Map)
(globals_give_arenas s entry (eq_sym G) Arena) N K B Off C Clen Fir
(eq_trans(leaf_field_frame s entry node 48 Node N D Field) Ptr)
ltac:(intros m H;rewrite Field;exact(Sources m H)) R Size Outside Fit
ltac:(intros Need;exact(digest_area_transport s entry _ _ _ G D (Perm Need))) Owned Choose) as (Written & _ & Kept).
assert(NM:has_word mid(strlit "node")node) by(unfold has_word;rewrite(framed_sound(strlit "node") nonbranch_output eq_refl _ _ _ Choose Logic.I);exact N).
assert(BM:has_word mid(strlit "buf")buf) by(unfold has_word;rewrite(framed_sound(strlit "buf") nonbranch_output eq_refl _ _ _ Choose Logic.I);exact B).
destruct(publish_rlp_effect mid fin node buf _ ret NM BM Written Publish) as (-> & Buffer & Count & Cache).
split;[reflexivity|split;[exact Buffer|split;[exact Count|]]].
apply(holds_local frame (memory mid)(memory fin));[intros a H;apply Cache;congruence|exact Kept].
Qed.
End Qz41f.
