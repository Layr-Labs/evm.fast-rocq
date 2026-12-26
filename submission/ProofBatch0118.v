From Candidate Require Import ProofBatch0054 ProofBatch0034 ProofBatch0079 ProofBatch0091 ProofBatch0117 ProofBatch0006 ProofBatch0000 ProofBatch0076 ProofBatch0057 ProofBatch0023 ProofBatch0033 ProofBatch0039 ProofBatch0046 ProofBatch0036 ProofBatch0011 ProofBatch0003 ProofBatch0035 ProofBatch0002 ProofBatch0013 ProofBatch0012 ProofBatch0024 ProofBatch0064 ProofBatch0007 ProofBatch0075 ProofBatch0088 ProofBatch0053 ProofBatch0068 ProofBatch0069 ProofBatch0067 ProofBatch0056 ProofBatch0051 ProofBatch0044 ProofBatch0052 ProofBatch0040 ProofBatch0028 ProofBatch0066 ProofBatch0073 ProofBatch0087 ProofBatch0074 ProofBatch0047 ProofBatch0049 ProofBatch0038 ProofBatch0029 ProofBatch0032 ProofBatch0018 ProofBatch0004 ProofBatch0037 ProofBatch0001 ProofBatch0045 ProofBatch0042 ProofBatch0050 ProofBatch0021 ProofBatch0022 ProofBatch0014 ProofBatch0020 ProofBatch0010 ProofBatch0070 ProofBatch0055 ProofBatch0062 ProofBatch0025 ProofBatch0005 ProofBatch0071 ProofBatch0116 ProofBatch0072 ProofBatch0026 ProofBatch0077 ProofBatch0078 ProofBatch0086 ProofBatch0081 ProofBatch0063 ProofBatch0009 ProofBatch0092 ProofBatch0084 ProofBatch0080 ProofBatch0061 ProofBatch0059 ProofBatch0043 ProofBatch0082 ProofBatch0083 ProofBatch0090 ProofBatch0103 ProofBatch0058 ProofBatch0110 ProofBatch0060 ProofBatch0105 ProofBatch0041 ProofBatch0048 ProofBatch0094 ProofBatch0095 ProofBatch0065 ProofBatch0089 ProofBatch0008 ProofBatch0031 ProofBatch0017 ProofBatch0019 ProofBatch0027 ProofBatch0030 ProofBatch0085 ProofBatch0115 ProofBatch0101 ProofBatch0111 ProofBatch0112 ProofBatch0098 ProofBatch0093 ProofBatch0096.
From Galette Require Base Classical.
From Galette.HOL.src.n_bit Require words alignment.
From Galette.HOL.src.finite_maps Require finite_map alist.
From Galette.HOL.src.string Require string.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.cakeml.pancake Require panLang.
From Galette.cakeml.pancake.semantics Require panSem panProps pan_commonProps.
From InitE.Guest Require Ast GasLimit HostMemory.
From InitE.InitE Require SourceSemantics Parameters SubmissionModel NatE Challenge Observations SourceAllocation.
From Galette.HOL.src.list.src Require list rich_list.
From Galette.HOL.src.n_bit.words Require lemmas.
From Galette.HOL.src.list.src.list Require extra.
From Galette.cakeml.compiler.encoders.asm Require asm.
From Stdlib Require List Relations ZArith Ascii.
From Galette.HOL.src.coretypes Require option.
From Galette.cakeml.semantics.ffi Require ffi.
From InitE.Baseline Require Submission.
From Galette.cakeml.pancake.proofs Require pan_globalsProof.
From Stdlib.Logic Require Classical_Prop FunctionalExtensionality PropExtensionality.
From InitE Require Parameters.

Module Qz2d80.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qzd8a Qz45f Qz1a6d Qz2021 Qz2028 Qz2029 Qz2d7a Qz2026 Qzdb Qz1 Qz18ad Qz2d77 Qz18a4 Qz18a9 Qzf0b Qz2f0 Qz437 Qz60f Qz9d6 Qz17 Qz1d Qz4d0 Qz162 Qz7e Qz461 Qz51 Qz50 Qz2ff Qz1a3 Qz9ff Qz19d Qz31f Qz12c7 Qz2d78 Qzde9 Qz45b Qz3 Qz5 Qze5 Qz4b.
Open Scope N_scope.

Import Qz1853 Qz2d7b Qz2d7f Qz1e8d Qz1e86 Qz1e8e Qz436 Qz18bb Qzd68.
Import alignment.
Section Hash.
Context {F:Type}(entry:state 64 F)(lower:N)
(bs pl rows count bo arr tx log buf ws dir:word 64)(floor:N)(msg fence first packet:word 64)(bytes:N)
(owns:word 64->N->Prop)(watch:word 64->Prop).
Local Abbreviation reg s extra:=(registered_heap s bs pl rows count bo arr tx log buf ws dir floor msg fence first extra packet bytes).
Definition creation_hashed_sites:=creation_plain_sites entry lower bs pl rows count bo arr tx log buf ws dir floor msg fence first packet bytes owns watch /\
forall call site fin hp ptr len value,
reached creation_body entry (function_body guestFn_set_code)call ->
creation_deposit_origin entry msg watch call ptr ->reached (function_body guestFn_set_code)call set_code_updates site ->
heap_ptr_at call hp ->has_word site(strlit "h")hp ->aligned 3 hp ->
has_word site(strlit "code")ptr ->has_word site(strlit "code_len")len ->
FLOOKUP(locals site)(strlit "addr")=FLOOKUP(locals call)(strlit "addr") ->
w2n len<=65536 ->w2n ptr+w2n len<=w2n heap_limit ->
let top:=heap_next hp(n2w 32)in
w2n hp+32<=w2n top ->heap_ptr_at site top ->
evaluate(set_code_updates,site)=(Some(panSem.Return value),fin) ->lower<=clock fin ->
reg site(add_interval owns hp top) ->reg fin(add_interval owns hp top) /\forall a,watch a ->memory fin a=memory site a.

Theorem registered_hash_publication start:mapped start ->base_addr start=n2w sourceBase ->
reached Qz1d.entry_call start creation_body entry ->owns(n2w 88)(w2n bs+80-88) ->owns packet bytes ->
w2n sponge_frontier<=w2n bs ->w2n sponge_frontier<=floor ->w2n sponge_frontier<=w2n arr+128 ->
(forall a,watch a ->w2n sponge_frontier<=w2n a /\w2n a+8<=w2n packet) ->
creation_hashed_sites ->creation_call_sites entry lower bs pl rows count bo arr tx log buf ws dir floor msg fence first packet bytes owns watch.
Proof.
intros M Base Root Prefix Owned Bfloor Floor Ifloor Watches (Other & Updates);split;[exact Other|].
intros call fin ptr len value Path Origin Code Len Small Range Run Cut Init.
pose proof(reached_trans _ _ _ _ _ _ Root Path)as To.
pose proof(path_mapped _ _ _ _ M To)as Mc.
pose proof(proj1 Init)as(hp & os & fs & ws0 & Ptr & Al & Max & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Fits).
pose proof(Fits packet bytes Owned)as Fit.
destruct(placed_code_hash call fin hp len _ _ _ value Mc Ptr Max Len (reached_set_code_workspace start call M Base To)Run)
as(site & last & Visit & Hash & Size & Names & H & Room & Keys & Dom & Byte & Mem & Exec & Last).
set(top:=heap_next hp(n2w 32))in *.
assert(Group:reg site(add_interval owns hp top)).
{ refine(reserve_hashed_buffer call site bs pl rows count bo arr tx log buf ws dir floor msg fence first packet bytes owns hp top
(w2n sponge_frontier) Mc Init Prefix Ptr H (aligned_heap_next _ _) ltac:(lia) Room Bfloor Floor Ifloor Keys Dom Byte Mem). }
assert(Cut':lower<=clock last)by(pose proof(reached_return_time _ _ _ _ Visit)as T;rewrite Run,Exec in T;cbn[snd]in T;lia).
destruct(Updates call site last hp ptr len value Path Origin Visit Ptr Hash Al
ltac:(unfold has_word;rewrite Names by discriminate;exact Code) Size (Names (strlit "addr") ltac:(discriminate) ltac:(discriminate))
Small Range (proj1 Room) H Exec Cut' Group)as((Gr & Cat) & Keep).
split.
- refine(registered_message_frame last fin _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Last (conj _ Cat)).
exact(runtime_table_restriction last bs tx msg fence first _ owns (fun b n R=>or_introl R) Gr).
- intros a W;rewrite(f_equal(fun x=>memory x a)Last:memory fin a=memory last a),(Keep a W);apply Mem;pose proof(Watches a W);lia.
Qed.
End Hash.
End Qz2d80.

Module Qz2d81.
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
Import Qz9ec Qz14f7 Qzd5c Qzd46 Qzdb Qz436.
Open Scope N_scope.

Import alignment.
Import Qz154e Qzd6a Qzd62 Qz14f2 Qz151c Qz1444 Qzefa Qz9fd Qzc2d Qzc30 Qz14f4 Qz1443 Qzd63 Qz889 Qz14f3 Qz14e3 Qzd5f Qzd64 Qz1433 Qz1441 Qz67b Qzcda Qz162.
Import Qzd6c Qz1552 Qzd6b.
Import Qz6b0 Qzdeb Qzdec Qzdee Qz1494 Qz9f7 Qz1 Qz1a3 Qz17 Qz5 Qz3 Qz19d Qz7e Qz183 Qzdb Qz39b Qz6af.
Import Qz13e7 Qz14e8 Qz14e7 Qzdea Qzf0b Qzd57 Qzdd9 Qz14be Qz6b5 Qzd66 Qz6b3 Qzd60 Qz1550 Qz14e9.
Import Qz1757 Qz18a1 Qz18a4 Qz18a5.
Import Qz18b1 Qz18af Qz2ff Qz50 Qz18ae Qz18ef Qz18ea Qz18a9 Qz18f0 Qz18f1 Qz18f2 Qzddf Qz18ad Qz67e Qzd68 Qz46 Qz4b.
Local Abbreviation commit:=(function_body guestFn_modify_state_commit).
Local Abbreviation jset:=(function_body guestFn_jset).
Definition commit_rows {F}(s:state 64 F)tx fence:=
storage_before s tx fence /\exists hp,heap_ptr_at s hp /\creation_account_row s tx hp.

Import Qz1e75 Qz18f8.
End Qz2d81.

Module Qz2d82.
Import Base Classical.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Qz17ae Qz65a Qz464 Qz51 Qz183 Qz1a3 Qz3 Qz19d Qz2ff Qz17 Qz5 Qz7e Qz50.
Local Abbreviation destroy := (function_body guestFn_destroy_storage).
Local Abbreviation mark := (function_body guestFn_htab_set).
Local Abbreviation make_key := (function_body guestFn_sk_make).
Local Abbreviation del := (function_body guestFn_jdel).

Local Opaque evaluate guest_table guestAst arithmetic_reader function_body.
Theorem observed_destroy_return {F}(en t:state 64 F)(P:state 64 F->Prop) ret:
mapped en ->evaluate(destroy,en)=(Some(panSem.Return ret),t) ->
(forall s z,state_frame z=state_frame s ->P s ->P z) ->
(forall s z,mapped s ->memory_globals z=memory_globals s ->memaddrs z=memaddrs s ->be z=be s ->P s ->P z) ->
(forall b u v value,(b=mark \/ b=make_key \/ b=del) ->reached destroy en b u ->
evaluate(b,u)=(Some(panSem.Return value),v) ->P u ->P v) ->
P en ->P t.
Proof.
intros M Run Lift Same Step Start.
destruct destroy_directory_checks as(Control & Mark & Make & Delete).
assert(Calls:returning_frame_calls destroy en P destroy_callee).
{ intros f vs body ls sh Allowed Lookup u v value Visit Eval Inv.
apply(Lift v (state_frame v)eq_refl).
pose proof(Lift (state_frame u)u eq_refl Inv)as Iu.
unfold destroy_callee in Allowed;repeat rewrite orb_true_iff in Allowed.
destruct Allowed as[[[Pure|W]|W]|W].
- destruct(evaluate_invariants _ _ _ _ Eval)as(D & _ & B & _).
exact(Same u v (path_mapped _ _ _ _ M Visit)
(@arithmetic_reader_sound F 10 f Pure vs body ls sh Lookup u v _ (path_code _ _ (proj1 M)_ _ Visit) Eval) D B Iu).
- apply bool_decide_spec in W;subst f;unfold lookup_code in Lookup;rewrite Mark in Lookup.
destruct(_ && _)%bool in Lookup;[injection Lookup as <- _ _|discriminate Lookup].
exact(Step mark u v value (or_introl eq_refl) Visit Eval Iu).
- apply bool_decide_spec in W;subst f;unfold lookup_code in Lookup;rewrite Make in Lookup.
destruct(_ && _)%bool in Lookup;[injection Lookup as <- _ _|discriminate Lookup].
exact(Step make_key u v value (or_intror(or_introl eq_refl)) Visit Eval Iu).
- apply bool_decide_spec in W;subst f;unfold lookup_code in Lookup;rewrite Delete in Lookup.
destruct(_ && _)%bool in Lookup;[injection Lookup as <- _ _|discriminate Lookup].
exact(Step del u v value (or_intror(or_intror eq_refl)) Visit Eval Iu). }
apply(Lift (state_frame t)t eq_refl).
exact(checked_normal_frame_control destroy en P (proj1 M)(fun _=>false)destroy_callee Calls
ltac:(intros p No;discriminate No) destroy Control en t _ (reached_root _ _)Run Logic.I (Lift en (state_frame en)eq_refl Start)).
Qed.
End Qz2d82.

Module Qz2d83.
Import Qz9ff.
Import Qza15.
Import Qz60f Qzb33 Qz46 Qzb34 Qzb1e.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz7e Qz19d Qz191 Qz5f9 Qz2f5 Qz5da Qz5fa Qz5f8 Qz634 Qz630 Qz5f5 Qz3a5 Qz4b8 Qz1 Qz40a Qz5d9 Qz5db ProtectedGlobal Qz6b7 Qz5f6 Qz2f4.
Open Scope N_scope.

Import Parameters.
Import Qz99a Qz99b Qz99c Qz46c Qz5f2 Qz9b3 Qz8c Qz1a2 Qz7 Qz51 Qz7f Qz17.
Import Qz1a3 Qz516 Qz46b Qz9b4 Qz9bf Qz9c8 Qz4da Qz4d9 Qz4bf Qz4be Qz1d Qz19b Qz162 Qz4b Qz31f Qz316.
Import SourceSemantics.
Import Qz2ff Qz22 Qz43a Qz9cc Qz6b5 Qz6af Qz6b1 Qz6b0 Qz183 Qz655 Qz46 Qz431 Qz1d Qz973.
Import Qz9b5 Qz9c3 Qz681.
Local Opaque guestAst guest_table.
Import Qz9c4.
Import lemmas.
Import Qz437 Qzdb Qz1 Qz63 Qz7f Qz46 Qz9e6 Qz9e5.
Import Qz9ed Qz9e4 Qz46b Qz99b Qz9e2 Qz46c Qz792 Qza00 Qz384 Qz9a8 Qz431 Qz2ff Qz1a2 Qz194 Qz51.
Import Qza09 Qza0a Qza0b Qza02.
Import Qzb18 Qzb19.
Import Qzb35 Qzb1a.
Import Qzb36 Qzb37 Qzb51 Qzb93 Qzbd0 Qzb52 Qzb90 Qzb8f Qz7fa Qza14 Qz436.
Import Qzbd1 Qzbd4.
Import Qz31c Qzc6d Qzc76 Qzc77.
Import Qzc78 Qzca2 Qzca3 Qzc98 Qz2a0.
Import Qzca4 Qzcaa Qzca8 Qzcab Qz5ea Qz8c.
Import Qzcce Qzccf Qzc9a Qzc86 Qzc83 Qz248 Qz2c8 Qz511 Qz516 Qzc6c Qz5f Qz2f5.
Import Qzcd0 Qz1c7 Qza01.
Import Qzcd3 Qzcd2 Qz29d Qzcd6 Qzcdb.
Import Qzcdc Qzd24 Qzd25 Qzd26 Qzd27 Qzd28.
Import Qzd4a Qzd48 Qzd46 Qzd4b.
Import Qzd5c Qzd5d Qzce4 Qzce6 Qzce5 Qz50.
Import Qz9ec Qzc2f.
Import Qzd5e Qzc30 Qz9fd Qzced Qzcda Qzd5f Qzd54 Qzd57.
Import Qzc2d Qz889 Qzd60 Qz5c4.
Import Qz9f7 Qz66e Qz9fc Qz66d Qz67b.
Import alignment.
Import Qzd64 Qzd63 Qzd65 Qz993.
Import Qzd66 Qzd6a Qzd75 Qz6b3.
Import Qzd76.
Import Qzd6b Qzd68.
Import Qzd77.
Import Qz154 Qzd78 Qzd6c Qzdea Qz9fa Qz2bf Qzded Qz5d3 ProtectedGlobal Qz2f5.
Import Qzd62 Qz15ba Qz1552 Qzf0b Qz1a4c Qz1a4d Qz1a4e Qzdec Qzdeb Qzdee Qze15 Qz14f1 Qz154e Qz1551 Qz1441 Qz13e7.
Local Opaque guest_table evaluate.
Import Qz1757 Qz1550.
Theorem registered_mutable_delete {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns spec tab ret:
let regular:=plus_tx_record(withdrawal_block_regions bs pl rows n log bo arr(BuilderKeyBuffer buf)tx)tx in
(forall b len,message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->
runtime_tables_owning s bs tx msg fence first owns ->runtime_registered_packet s bs pl rows n bo arr tx log buf cell dir floor packet bytes ->
List.In spec tx_rows ->~List.In(record_offset spec)[8;24;40;56] ->gas_cell s tx(record_offset spec)=Word tab ->
mapped s ->has_word s(strlit "t")tab ->evaluate(function_body guestFn_htab_del,s)=(Some(panSem.Return ret),t) ->
(ret=ValWord(n2w 1) ->forall hp r,heap_ptr_at s hp ->represents_block_row s tx spec r ->reusable_instance_ready s hp r ->linked_or_empty s r) ->
runtime_tables_owning t bs tx msg fence first owns /\runtime_registered_packet t bs pl rows n bo arr tx log buf cell dir floor packet bytes /\
forall b len a,owns b len ->contained_word b len a ->memory t a=memory s a.
Proof.
intros reg Cover Tables Cat Spec Mut Slot M Arg Run Links.
destruct(reserved_linked_delete s t bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first transaction_fields spec tab ret owns Cover Tables Spec Slot M Arg Run Links)as(After & Words & _).
split;[exact After|split;[|exact Words]].
destruct Tables as(hp & os & fs & ws & Hp & Align & Lim & BsEnd & TxEnd & Fence & Msg & Top & Bs & Ts & Bl & Tr & Warm & Gr & Unique & Bounds).
destruct Cat as(h & parts & records & zones & old & fresh & index & H & Dir & B & T & Group & Strong & Sep & Name & Width & Start & Ready & Apart & Scratch & Safe & Floor & Bound & Regions & Packet & Gap).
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
destruct(deleted_member_keeps_directory s t hp dir parts records zones r index bs tx(old++fresh)(w2n hp) ret M Dir (catalog_reads_before_frontier _ _ _ _ _ _ _ Dir (N.le_refl _)) (Sep r I) I Name Ready Apart Live ArgR Run)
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
exists hp,parts,records,zones,old,fresh,index.
split;[exact(proj1 DirT)|split;[exact DirT|split]].
- apply(transfer_table_bindings s t bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros a C;apply(Words bs 80 a);[apply Cover;left;left;left;auto|exact C]]|exact B].
intros row Irow;apply in_app_or in Irow as[Old|[<-|[]]];[exact(planned_offsets _ _ block_rows_checked _ Old)|reflexivity].
- split.
+ apply(transfer_table_bindings s t tx _ _ 72 Fit);[|split;[exact Dom|intros a C;apply(Words tx 72 a);[apply Cover;left;right;auto|exact C]]|exact T].
intros row Irow;unfold tx_rows in Irow;cbn[List.In]in Irow;repeat destruct Irow as[<-|Irow];try contradiction;reflexivity || (vm_compute;discriminate).
+ split;[exact GroupT|split].
* exact(mutable_delete_keeps_fresh s t hp tx old fresh reg r spec ret Group Unique T R Spec Bind Mut Strong (or_intror(conj eq_refl eq_refl)) Fit (proj1 M)ArgR Run).
* exact(conj Sep(conj NameT(conj Width(conj Start(conj IxT(conj Apart(conj Scratch(conj Safe(conj Floor(conj Bound(conj Regions(conj Packet Gap)))))))))))).
Qed.
End Qz2d83.

Module Qz2d84.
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
Import Qz9ec Qz14f7 Qzd5c Qzd46 Qzdb Qz436.
Open Scope N_scope.

Import alignment.
Import Qz154e Qzd6a Qzd62 Qz14f2 Qz151c Qz1444 Qzefa Qz9fd Qzc2d Qzc30 Qz14f4 Qz1443 Qzd63 Qz889 Qz14f3 Qz14e3 Qzd5f Qzd64 Qz1433 Qz1441 Qz67b Qzcda Qz162.
Import Qzd6c Qz1552 Qzd6b.
Import Qz6b0 Qzdeb Qzdec Qzdee Qz1494 Qz9f7 Qz1 Qz1a3 Qz17 Qz5 Qz3 Qz19d Qz7e Qz183 Qzdb Qz39b Qz6af.
Import Qz13e7 Qz14e8 Qz14e7 Qzf0b Qzd57 Qzdd9 Qz14be Qz6b5 Qzd66 Qz6b3 Qzd60 Qz1550 Qz14e9.
Import Qz1757 Qz18a1 Qz18a5.
Import Qz18b1 Qz18af Qz2ff Qz50 Qz18ae Qz18ef Qz18ea Qz18a9 Qz18f0 Qz18f1 Qz18f2 Qzddf Qz18ad Qz67e Qzd68 Qz46 Qz4b.

Import Qz1e75 Qz18f8.
Import Qz1e76 Qz1a64 Qz1a65.
Import Qz2d83 Qze15 Qz17a3 Qz1553 Qzdea Qz18a4 Qzde9 Qz18bb.
Local Abbreviation del:=(function_body guestFn_jdel).
Theorem registered_mutable_jdel {F}(s t:state 64 F)bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns spec dst key rv:
let base:=add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
let reg:=fun st=>registered_heap st bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet) in
mapped s ->(forall b len,base b len ->owns b len) ->creation_journal_names s log ->creation_journal_bounds bs tx log bo arr floor ->
w2n msg+176<=w2n packet ->List.In spec tx_rows ->~List.In(record_offset spec)[8;24;40;56] ->
gas_cell s tx(record_offset spec)=Word dst ->linked_transaction_target s dst ->
has_word s(strlit "t")dst ->has_word s(strlit "key")key ->reg s ->
evaluate(del,s)=(Some(panSem.Return rv),t) ->
reg t /\forall b len a,owns b len ->contained_word b len a ->
~(w2n log<=w2n a<w2n log+journal_bytes) ->memory t a=memory s a.
Proof.
intros base reg M Base (J & Cap) (Before & Bo & Arr & Tx & Floor) Room Spec Mut Slot Linked Tab Key R Run.
pose proof(proj1 R)as(h & os & fs & ws0 & Ptr & Ali & Max & BL & TL & MF & Ff & Fh & _ & Ts & _ & _ & _ & _ & _ & Bounds).
assert(Cover:forall b len,message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len)
by(intros b len B;apply Base;now left).
assert(Tables:runtime_message_tables s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first)
by(exact(runtime_table_restriction s bs tx msg fence first owns _ Cover (proj1 R))).
destruct(runtime_jdel_prepares_table_delete_frame_named del s s t bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first dst key rv M Tables Before ltac:(lia) J Cap Tab Key(reached_root _ _)Run)
as[Early|(en & last & v & At & Del & Frame & _ & Arg & _ & Fields & _ & hp & top & H & Next & Al & Span & Bs & Txs & Acc & Ix & Dom & Byte & Journal)].
- pose proof(f_equal fst Early:memory t=memory s)as Mem;pose proof(f_equal snd Early:globals t=globals s)as Gl.
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _).
assert(Fr:table_heap_frame s t h h).
{ constructor;[exact Ptr|unfold heap_ptr_at;now rewrite Gl|exact Ali|exact(conj(N.le_refl _)Max)|now rewrite Gl|now rewrite Gl|exact D|exact B|intros;now rewrite Mem]. }
split;[refine(registered_table_heap_frame s t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h h M R (Base _ _ (or_intror(conj eq_refl eq_refl))) Room Fr _ _);now rewrite Gl|intros;now rewrite Mem].
- pose proof(eq_trans(eq_sym Ptr)H)as Equal;injection Equal as <-.
assert(Older:journal_older_frame s en h log)by(intros a Fit Out;exact(Journal a(or_introl Fit)Out)).
assert(Own:owns log journal_bytes)by(apply Cover;left;left;unfold withdrawal_block_regions;right;right;right;left;right;auto).
assert(Names:forall nm,List.In nm [strlit "bs";strlit "ts";strlit "bal_accounts";builder_index_name false] ->
FLOOKUP(globals en)nm=FLOOKUP(globals s)nm)by(intros nm [<-|[<-|[<-|[<-|[]]]]];assumption).
pose proof(journal_keeps_registered_heap s en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h top M R H Next Al Span Before ltac:(lia) ltac:(lia) ltac:(lia) Own Names Dom Byte Older)as Ren.
assert(Fit:record_offset spec+8<=72)by(unfold tx_rows in Spec;cbn[List.In]in Spec;repeat destruct Spec as[<-|Spec];try contradiction;vm_compute;discriminate).
pose proof(eq_trans(Fields _ Fit)Slot)as Field.
pose proof(linked_journal_target s en bs tx msg fence first owns h top spec dst log (proj1 R) H Next (proj1 Span) Own Spec Slot Linked Dom Byte Older)as Link.
destruct(registered_mutable_delete en last bs pl rows n bo arr tx log buf ws dir floor packet (w2n stop-w2n packet) msg fence first owns spec dst v Cover (proj1 Ren)(proj2 Ren)
Spec Mut Field (path_mapped _ _ _ _ M At) Arg Del)as(G & C & Words).
+ intros _ h0 row H0 ((_ & Sel) & _) Ready;exact(Link _ row H0 ltac:(congruence) Ready).
+ split;[exact(registered_message_frame last t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Frame(conj G C))|].
intros b len a O Cell Away;rewrite(f_equal(fun z=>memory z a)Frame:memory t a=memory last a),(Words b len a O Cell).
apply Older;[destruct(Bounds b len O)as(_ & _ & Hi);destruct Cell;lia|exact Away].
Qed.
End Qz2d84.

Module Qz2d85.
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
Import Qz9ec Qz14f7 Qzd5c Qzd46 Qzdb Qz436.
Open Scope N_scope.

Import alignment.
Import Qz154e Qzd6a Qz14f2 Qz151c Qz1444 Qzefa Qz9fd Qzc2d Qzc30 Qz14f4 Qz1443 Qzd63 Qz889 Qz14f3 Qz14e3 Qzd5f Qzd64 Qz1433 Qz1441 Qz67b Qzcda Qz162.
Import Qzd6c Qz1552 Qzd6b.
Import Qz6b0 Qzdeb Qzdec Qzdee Qz1494 Qz9f7 Qz1 Qz1a3 Qz17 Qz5 Qz3 Qz19d Qz7e Qz183 Qzdb Qz39b Qz6af.
Import Qz13e7 Qz14e8 Qz14e7 Qzdea Qzf0b Qzd57 Qzdd9 Qz14be Qz6b5 Qzd66 Qz6b3 Qzd60 Qz1550 Qz14e9.
Import Qzd62.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Qzd6b Qzdb Qz3 Qz1 Qzd5c Qz46 Qzd57 Qzdd9 Qz11fa Qz17 Qz2ff Qzd63 Qzf17 Qz50 Qz7e Qzddf Qzd6c Qz5 Qz67b Qz162 Qz4b.

Open Scope N_scope.

Import Qzdea Qzc30 Qz6b5 Qzd66 Qz6b3 Qzd60 Qz889 Qz9f7 Qzf0b.
Import Qz1553 Qz14f1 Qz154f.
Import Qz1554 Qz1756 Qz14d5 Qz1431.
Import Qz175c Qz1759 Qz1758 Qz11fa Qzd78.
Import Qz18a4.
Theorem registered_key_scratch_frame {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns p len:
mapped s ->registered_heap s bs pl rows n bo arr tx log buf cell dir floor msg fence first owns packet bytes ->
(p=buf /\len=64 \/p=block_key_address bs /\len=52 /\w2n p+52<=w2n arr+128) ->
w2n bs+80<=w2n p ->w2n p+len<=w2n tx ->owns p 64 ->
globals t=globals s ->memaddrs t=memaddrs s ->be t=be s ->
(forall a,w2n a+8<=w2n p \/w2n p+len<=w2n a ->memory t a=memory s a) ->
registered_heap t bs pl rows n bo arr tx log buf cell dir floor msg fence first owns packet bytes.
Proof.
intros M (Tables & hp & parts & records & zones & old & fresh & index & H & Dir & B & T & Group & Strong & Sep & Name & Width & Start & Ready & Apart & Scratch & Safe & Floor & Bound & Regions & Packet & IX) Choice Before After Own G Dom Byte Write.
pose proof Tables as(h & os & fs & ws & Ptr & Al & Max & Bl & Tr & Fence & Msg & Top & _).
unfold heap_ptr_at in Ptr;rewrite H in Ptr;injection Ptr as <-.
assert(Stop:heap_ptr_at t hp)by(unfold heap_ptr_at;rewrite G;exact H).
assert(Size:len<=64)by(destruct Choice as[[_ ->]|[_ [-> _]]];lia).
assert(WordFrame:forall b n a,segment_apart b n p len ->contained_word b n a ->memory t a=memory s a).
{ intros b k a Far [L U];apply Write;destruct Far;[left|right];lia. }
destruct(runtime_group_snapshot s bs tx msg fence first hp owns Tables H)as(os0 & fs0 & ws0 & Block & Tx & Warm & Gr & Recover).
assert(RowWords:forall r,List.In r((os0++fs0)++ws0) ->forall b n a,instance_segments r b n ->contained_word b n a ->memory t a=memory s a).
{ intros r I b k a Seg C;apply(WordFrame b k a);[|exact C].
destruct(proj2(proj1 Gr r I)p 64 b k Own Seg);unfold segment_apart;[right|left];lia. }
assert(BoEq:old=os0).
{ apply(reusable_bound_rows_agree s hp hp bs _ _ _ B Block);intros r I;[exact(proj1(proj1 Group r(in_or_app _ _ _ (or_introl I))))|exact(proj1(proj1 Gr r(in_or_app _ _ _ (or_introl(in_or_app _ _ _ (or_introl I))))))]. }
assert(TxEq:fresh=fs0).
{ apply(reusable_bound_rows_agree s hp hp tx _ _ _ T Tx);intros r I;[exact(proj1(proj1 Group r(in_or_app _ _ _ (or_intror I))))|exact(proj1(proj1 Gr r(in_or_app _ _ _ (or_introl(in_or_app _ _ _ (or_intror I))))))]. }
subst os0 fs0.
assert(FKeep:forall b n a,(b=bs /\n=80 \/ b=tx /\n=72 \/ b=msg /\ n=176) ->contained_word b n a ->memory t a=memory s a).
{ intros b k a [[-> ->]|[[-> ->]|[-> ->]]] [L U];apply Write;[left|right|right];lia. }
assert(Full:runtime_tables_owning t bs tx msg fence first owns).
{ apply(Recover t hp Stop Al (conj(N.le_refl _)Max) ltac:(now rewrite G) ltac:(now rewrite G) Dom Byte).
intros a [C|[C|[C|(r & base & k & I & S & C)]]];[apply(FKeep _ _ _ (or_introl(conj eq_refl eq_refl)) C)|apply(FKeep _ _ _ (or_intror(or_introl(conj eq_refl eq_refl))) C)|apply(FKeep _ _ _ (or_intror(or_intror(conj eq_refl eq_refl))) C)|exact(RowWords r I base k a S C)]. }
pose proof Regions as(Bs & TxR & Pivot & Buf & Key).
assert(Protected:catalog_protected_region parts records zones p len)by(destruct Choice as[(-> & ->)|(-> & -> & _)];assumption).
assert(Dt:catalog_directory t hp dir parts records zones).
{ destruct Protected as(Cover & Rows & Zones);pose proof Dir as(_ & _ & _ & _ & _ & C).
eapply(catalog_directory_piece_frame s t hp hp dir parts parts records zones Dir M Dom Byte Stop (N.le_refl _) (or_introl eq_refl) ltac:(now rewrite G)).
intros b k Piece a W;exact(WordFrame b k a(catalog_pieces_apart s hp dir parts records zones p len C Cover Rows Zones b k Piece) W). }
assert(Move:forall r,instance_ready s hp r ->(forall b k a,instance_segments r b k ->contained_word b k a ->memory t a=memory s a) ->instance_ready t hp r).
{ intros r (Base & W & Wide & Live) Kept;split;[exact Base|split;[exact W|split;[exact Wide|]]].
exact(table_contents_frame s t hp hp _ _ _ (table_lanes r)_ Live(N.le_refl _) W eq_refl Dom Byte Kept). }
assert(Ix:instance_ready t hp index).
{ apply(Move index Ready);intros b k a S W;apply(WordFrame b k a);[|exact W].
destruct Choice as[(-> & ->)|(-> & -> & E)].
- destruct(Scratch buf 64 b k (conj eq_refl eq_refl) S);[right|left];lia.
- right;pose proof(instance_span s hp index b k Ready S);lia. }
split;[exact Full|exists hp,parts,records,zones,old,fresh,index];do 18(split;[shelve|]);exact IX. Unshelve. all:try assumption.
- apply(transfer_table_bindings s t bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|exact(conj Dom(fun a=>FKeep _ _ a(or_introl(conj eq_refl eq_refl))))|exact B].
intros spec I;apply in_app_or in I as[I|[<-|[]]];[exact(planned_offsets _ _ block_rows_checked _ I)|reflexivity].
- apply(transfer_table_bindings s t tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|exact(conj Dom(fun a=>FKeep _ _ a(or_intror(or_introl(conj eq_refl eq_refl)))))|exact T].
intros spec I;unfold tx_rows in I;cbn[List.In]in I;repeat destruct I as[<-|I];try contradiction;reflexivity || (vm_compute;discriminate).
- eapply runtime_group_data_frame;[exact Group|reflexivity|exact Dom|exact Byte|intros r b k a I;exact(RowWords r(in_or_app _ _ _ (or_introl I))b k a)].
- intros r I Case;apply Move;[apply(Strong r I)|exact(RowWords r(in_or_app _ _ _ (or_introl I)))].
destruct Case as[Old|(i & Off & Slot)];[now left|right;exists i;split;[exact Off|]].
unfold gas_cell in *;rewrite <-Slot;symmetry;apply(FKeep tx 72 _ (or_intror(or_introl(conj eq_refl eq_refl)))).
unfold contained_word;assert(i+8<=72)by(cbn in Off;lia);rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
- now rewrite G.
Qed.
End Qz2d85.

Module Qz2d86.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Qz17ad Qz1eab Qz320 Qz3 Qz1 Qz17 Qz5 Qz7e Qz1a3 Qz19d Qzd68 Qz67b Qz2ff Qz18ea Qzdf9 Qz9ec Qzd6b Qzf0b Qz18a4 Qz1757 Qzd62 Qz6b0 Qz889 Qzdb Qz183 Qz46 Qz66d Qz9f7 Qz39b Qz1502 Qz4b.
Open Scope N_scope.
Local Abbreviation destroy := (function_body guestFn_destroy_storage).
Local Abbreviation mark := (function_body guestFn_htab_set).

Lemma reached_mark_key {F}(en s:state 64 F) key:
code en=guest_table ->FLOOKUP(globals en)(strlit "sk_buf")=Some(ValWord key) ->
w2n key+52<=dimword 64 ->reached destroy en mark s ->has_word s(strlit "key")key.
Proof.
intros M Buf Fit At.
destruct ProofBatch0074.Qz17ad.storage_clear_set_checked as(Decl & Parents & Root & Off & Mark & _).
destruct(reached_incoming ProofBatch0074.Qz17ad.set_entry (fun _=>false) ProofBatch0074.Qz17ad.is_set
Decl Parents destroy en s mark M Root Off At Mark)
as(p & u & Path & _ & [No|(f & args & ls & rt & Tag & Called & Entry & ->)]);[discriminate No|].
apply bool_decide_spec in Tag;subst f.
exact(clear_storage_mark_entry_key en u p args key ls rt M Buf Fit Path Called Entry).
Qed.

Theorem registered_storage_mark {F}(en s t:state 64 F)bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns ret:
let key:=block_key_address bs in
let base:=add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
let reg:=fun st=>registered_heap st bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet) in
mapped en ->(forall b len,base b len ->owns b len) ->
FLOOKUP(globals en)(strlit "sk_buf")=Some(ValWord key) ->
reached destroy en mark s ->reg s ->evaluate(mark,s)=(Some(panSem.Return ret),t) ->
reg t /\forall b len a,owns b len ->contained_word b len a ->memory t a=memory s a.
Proof.
intros key base reg M Cover Name At Init Run.
assert(Own:owns key 64)by(apply Cover;left;left;apply Qzdf9.active_key_region).
pose proof(proj1 Init)as(h & os & fs & ws0 & Ptr & _ & _ & _ & _ & _ & _ & _ & _ & Ts & _ & _ & _ & _ & _ & Bounds).
destruct(Bounds key 64 Own)as(_ & _ & Hi).
assert(Fit:w2n key+52<=dimword 64)by(pose proof(w2n_lt h);lia).
destruct(clear_storage_set_operands en s tx (proj1 M) At Ts)as(dst & k & _ & Cell & T & K & V).
pose proof(reached_mark_key en s key (proj1 M) Name Fit At)as Key.
set(spec:=Build_record_table 24 52 56 32).
apply(registered_transaction_owned_set_mode false s t bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop spec dst key (n2w 1) ret owns Cover (path_mapped _ _ _ _ M At) Init).
- unfold tx_rows;cbn[List.In];tauto.
- change(List.In 24 [8;24;40;56]);cbn;auto.
- exact Cell.
- exact Fit.
- assert(Al:aligned 3 key)by(apply aligned_align).
apply aligned_iff in Al;change(w2n key mod 8=0)in Al.
intros a(j & J & ->);change(j<52)in J;exists key,64;split;[exact Own|].
unfold contained_word;rewrite(query_cell_address key 52 j Fit J).
pose proof(N.div_mod (w2n key)8 ltac:(discriminate)).
pose proof(N.div_mod (w2n key+j)8 ltac:(discriminate)).
pose proof(N.mod_lt (w2n key+j)8 ltac:(discriminate));lia.
- exact T.
- exact Key.
- exact V.
- exact Run.
Qed.
End Qz2d86.

Module Qz2d87.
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
Import Qz9ec Qz14f7 Qzd5c Qzd46 Qzdb Qz436.
Open Scope N_scope.

Import alignment.
Import Qz154e Qzd6a Qzd62 Qz14f2 Qz151c Qz1444 Qzefa Qz9fd Qzc2d Qzc30 Qz14f4 Qz1443 Qzd63 Qz889 Qz14f3 Qz14e3 Qzd5f Qzd64 Qz1433 Qz1441 Qz67b Qzcda Qz162.
Import Qzd6c Qz1552 Qzd6b.
Import Qz6b0 Qzdeb Qzdec Qzdee Qz1494 Qz9f7 Qz1 Qz1a3 Qz17 Qz5 Qz3 Qz19d Qz7e Qz183 Qzdb Qz39b Qz6af.
Import Qz13e7 Qz14e8 Qz14e7 Qzdea Qzf0b Qzd57 Qzdd9 Qz14be Qz6b5 Qzd66 Qz6b3 Qzd60 Qz1550 Qz14e9.
Import Qz1757 Qz18a1 Qz18a4 Qz18a5.
Import Qz18b1 Qz18af Qz2ff Qz50 Qz18ae Qz18ef Qz18ea Qz18a9 Qz18f0 Qz18f1 Qz18f2 Qzddf Qz18ad Qz67e Qzd68 Qz46 Qz4b.
Import panLang.
Import Qz18f3 Qz464 Qz65a Qz18f4 Qzd70 Qz51 Qzde9 Qz46.
Local Abbreviation commit:=(function_body guestFn_modify_state_commit).
Local Abbreviation jset:=(function_body guestFn_jset).
Local Abbreviation clear_storage:=(function_body guestFn_destroy_storage).
Import Qz1e77 Qz1a64 Qz1e72 Qz18f8 Qz9ff.
Open Scope N_scope.

Import Qz2d82 Qz2d84 Qz2d85 Qz2d86 Qzdf9 Qz1502 Qz17a7 Qz17e Qza4.
Local Abbreviation mark:=(function_body guestFn_htab_set).
Local Abbreviation make_key:=(function_body guestFn_sk_make).
Local Abbreviation del:=(function_body guestFn_jdel).
Theorem registered_destroy_storage {F}(en t:state 64 F)lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns (watch:word64->Prop) ret:
let base:=add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
let reg:=fun st=>registered_heap st bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet) in
let key:=block_key_address bs in
mapped en ->(forall b len,base b len ->owns b len) ->w2n msg+176<=w2n packet ->
(forall a,watch a ->exists b len,owns b len /\contained_word b len a) ->
(forall a,watch a ->~(w2n log<=w2n a<w2n log+journal_bytes)) ->
(forall a,watch a ->w2n a+8<=w2n key \/w2n key+52<=w2n a) ->
creation_journal_names en log ->creation_journal_bounds bs tx log bo arr floor ->
FLOOKUP(globals en)(strlit "sk_buf")=Some(ValWord key) ->w2n key+52<=w2n arr+128 ->
(forall u v value tab,reached clear_storage en del u ->gas_cell u tx 32=Word tab ->
reg u ->evaluate(del,u)=(Some(panSem.Return value),v) ->lower<=clock v ->linked_transaction_target u tab) ->
reg en ->evaluate(clear_storage,en)=(Some(panSem.Return ret),t) ->lower<=clock t ->
reg t /\forall a,watch a ->memory t a=memory en a.
Proof.
intros base reg key Map Base Room Cover Away Scratch (J & Cap) Geo Buf End Links Init Run Cut.
pose proof(proj1 Map)as Code.
assert(Owned:owns packet(w2n stop-w2n packet))by(apply Base;right;auto).
assert(OwnTx:owns tx 72)by(apply Base;left;left;right;auto).
assert(OwnKey:owns key 64)by(apply Base;left;left;apply Qzdf9.active_key_region).
pose proof Geo as(Lo & Hi & Arr & Tx & Floor).
pose proof(proj1 Init)as(h & os & fs & ws0 & Ptr & _ & Max & BL & TL & MF & Ff & Fh & _ & Ts & _).
assert(Fit:w2n(tx+n2w 32)%w=w2n tx+32)by(rewrite frame_slot_offset by(pose proof(w2n_lt h);lia);reflexivity).
assert(Low:w2n bs+80<=w2n key)by(apply block_key_above_record;lia).
set(seen:=fun a=>watch a \/a=(tx+n2w 32)%w).
assert(Saved:forall a,seen a ->exists b len,owns b len /\contained_word b len a).
{ intros a [W| ->];[exact(Cover a W)|exists tx,72;split;[exact OwnTx|unfold contained_word;lia]]. }
assert(Outside:forall a,seen a ->~(w2n log<=w2n a<w2n log+journal_bytes))by(intros a [W| ->];[exact(Away a W)|lia]).
set(P:=fun s:state 64 F=>reg s /\forall a,seen a ->memory s a=memory en a).
enough(Result:P t)by(exact(conj(proj1 Result)(fun a W=>proj2 Result a(or_introl W)))).
refine(observed_destroy_return en t P ret Map Run _ _ _ (conj Init(fun _ _=>eq_refl))).
- intros s z E (R & W);split;[exact(registered_message_frame s z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ E R)|].
intros a A;exact(eq_trans(f_equal(fun st=>memory st a)E)(W a A)).
- intros s z Ms Data Dom Byte (R & W).
clear h os fs ws0 Ptr Max BL TL MF Ff Fh.
pose proof(f_equal fst Data:memory z=memory s)as Mem;pose proof(f_equal snd Data:globals z=globals s)as Gl.
pose proof(proj1 R)as(h & os & fs & ws0 & Ptr & Al & Max & _).
assert(Fr:table_heap_frame s z h h).
{ constructor;[exact Ptr|unfold heap_ptr_at;now rewrite Gl|exact Al|exact(conj(N.le_refl _)Max)|now rewrite Gl|now rewrite Gl|exact Dom|exact Byte|intros;now rewrite Mem]. }
split;[refine(registered_table_heap_frame s z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h h Ms R Owned Room Fr _ _);now rewrite Gl|].
intros a Wa;rewrite Mem;exact(W a Wa).
- intros b u v value Kind At Eval (R & W).
pose proof(path_mapped _ _ _ _ Map At)as Mu.
pose proof(transfer_table_bindings_at_reached en u clear_storage b (or_intror(or_introl eq_refl)) Code At)as Bind.
destruct Kind as[->|[->| ->]].
+ destruct(registered_storage_mark en u v bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns value Map Base Buf At R Eval)as(Rt & Cells).
split;[exact Rt|intros a Wa;destruct(Saved a Wa)as(bb & len & O & C);exact(eq_trans(Cells bb len a O C)(W a Wa))].
+ assert(KeyName:FLOOKUP(globals u)(strlit "sk_buf")=Some(ValWord key))by(rewrite Bind;[exact Buf|cbn[transfer_table_bindings List.map List.In];tauto]).
destruct(storage_key_range u v key value (proj1 Mu) KeyName ltac:(pose proof(w2n_lt tx);lia) Eval)as(G & Cells).
destruct(evaluate_invariants _ _ _ _ Eval)as(D & _ & B & _);split.
* exact(registered_key_scratch_frame u v bs pl rows n bo arr tx log buf ws dir floor packet _ msg fence first owns key 52 Mu R
(or_intror(conj eq_refl(conj eq_refl End))) Low ltac:(lia) OwnKey G D B Cells).
* intros a Wa;rewrite(Cells a);[exact(W a Wa)|destruct Wa as[Wa| ->];[exact(Scratch a Wa)|right;lia]].
+ destruct(clear_storage_delete_operands en u tx Code At Ts)as(tab & arg & _ & Slot & Tab & Arg).
assert(Field:gas_cell u tx 32=Word tab)by(unfold gas_cell;rewrite(W _ (or_intror eq_refl));exact Slot).
assert(Names:creation_journal_names u log)by(split;rewrite Bind;first [exact J|exact Cap|cbn[transfer_table_bindings List.map List.In];tauto]).
pose proof(reached_return_time _ _ _ _ At)as Time;rewrite Run,Eval in Time;cbn[snd]in Time.
set(spec:=Build_record_table 32 20 24 8).
destruct(registered_mutable_jdel u v bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns spec tab arg value Mu Base Names Geo Room
ltac:(unfold tx_rows,spec;cbn[List.In];tauto) ltac:(vm_compute;intuition discriminate) Field
(Links u v value tab At Field R Eval ltac:(lia)) Tab Arg R Eval)as(Rt & Cells).
split;[exact Rt|intros a Wa;destruct(Saved a Wa)as(bb & len & O & C);exact(eq_trans(Cells bb len a O C (Outside a Wa))(W a Wa))].
Qed.
End Qz2d87.

Module Qz2d88.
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
Import Qz9ec Qz14f7 Qzd5c Qzd46 Qzdb Qz436.
Open Scope N_scope.

Import alignment.
Import Qz154e Qzd6a Qzd62 Qz14f2 Qz151c Qz1444 Qzefa Qz9fd Qzc2d Qzc30 Qz14f4 Qz1443 Qzd63 Qz889 Qz14f3 Qz14e3 Qzd5f Qzd64 Qz1433 Qz1441 Qz67b Qzcda Qz162.
Import Qzd6c Qz1552 Qzd6b.
Import Qz6b0 Qzdeb Qzdec Qzdee Qz1494 Qz9f7 Qz1 Qz1a3 Qz17 Qz5 Qz3 Qz19d Qz7e Qz183 Qzdb Qz39b Qz6af.
Import Qz13e7 Qz14e8 Qz14e7 Qzdea Qzf0b Qzd57 Qzdd9 Qz14be Qz6b5 Qzd66 Qz6b3 Qzd60 Qz1550 Qz14e9.
Import Qz1757 Qz18a1 Qz18a4 Qz18a5.
Import Qz18b1 Qz18af Qz2ff Qz50 Qz18ae Qz18ef Qz18ea Qz18a9 Qz18f0 Qz18f1 Qz18f2 Qzddf Qz18ad Qz67e Qzd68 Qz46 Qz4b.
Import panLang.
Import Qz18f3 Qz464 Qz65a Qz18f4 Qzd70 Qz51 Qzde9 Qz46.
Local Abbreviation commit:=(function_body guestFn_modify_state_commit).
Local Abbreviation jset:=(function_body guestFn_jset).
Local Abbreviation clear_storage:=(function_body guestFn_destroy_storage).
Import Qz1e77 Qz1a64 Qz1e72 Qz18f8 Qz9ff.
Open Scope N_scope.

Import Qz2d83 Qz1a65 Qz18bb Qz1645 Qze03 Qz5f7 Qz659 Qz1853.
Local Abbreviation undo:=(function_body guestFn_state_restore).
Local Abbreviation insert:=(function_body guestFn_htab_set).
Local Abbreviation del:=(function_body guestFn_htab_del).
Local Example undo_control:checked_frame_control journal_leaf restore_table_writer undo=true.
Proof. reflexivity. Qed.
Local Opaque evaluate guest_table guestAst function_body.
Section Replay.
Context {F:Type}(en:state 64 F)(lower:N)
(bs pl rows n bo arr tx log buf ws dir:word64)(floor:N)(msg fence first packet stop:word64)
(owns:word64->N->Prop)(watch:word64->Prop).
Let bytes:=w2n stop-w2n packet.
Let base:=add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop.
Local Abbreviation reg s:=(registered_heap s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes).
Definition restore_transaction_operand (body:prog 64)(u:state 64 F):=
exists spec tab,List.In spec tx_rows /\~List.In(record_offset spec)[8;24;40;56] /\
gas_cell u tx(record_offset spec)=Word tab /\has_word u(strlit "t")tab /\linked_transaction_target u tab /\
(body=insert ->exists key value (wide:word64->N->Prop),has_word u(strlit "key")key /\has_word u(strlit "value")value /\
(forall b len,owns b len ->wide b len) /\runtime_tables_owning u bs tx msg fence first wide /\owned_query(record_key_size spec)wide key).
Definition restore_writer_sites:=forall body u v val,(body=insert \/body=del) ->reached undo en body u ->
reg u ->evaluate(body,u)=(Some(panSem.Return val),v) ->lower<=clock v ->
restore_transaction_operand body u \/ (reg v /\forall a,watch a ->memory v a=memory u a).
Theorem registered_state_restore t ret:
mapped en ->(forall b len,base b len ->owns b len) ->w2n msg+176<=w2n packet ->
(forall a,watch a ->exists b len,owns b len /\contained_word b len a) ->
restore_writer_sites ->reg en ->evaluate(undo,en)=(Some(panSem.Return ret),t) ->lower<=clock t ->
reg t /\forall a,watch a ->memory t a=memory en a.
Proof.
intros M Base Room Cover Sites Init Run Cut.
set(P:=fun u:state 64 F=>reg u /\forall a,watch a ->memory u a=memory en a).
assert(Lift:forall s z,state_frame z=state_frame s ->P s ->P z).
{ intros s z E (R & W);split;[exact(registered_message_frame s z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ E R)|].
intros a A;exact(eq_trans(f_equal(fun st=>memory st a)E)(W a A)). }
assert(Calls:returning_frame_calls undo en P restore_table_writer).
{ intros f vs body ls rt Name L u v val At Ev Iu.
assert(Which:body=insert \/body=del).
{ unfold restore_table_writer in Name;apply Bool.orb_true_iff in Name as[N|N];apply bool_decide_spec in N;subst f.
- lookup_merge_table_body L (function_body guestFn_htab_set);auto.
- lookup_merge_table_body L (function_body guestFn_htab_del);auto. }
destruct(Lift (state_frame u)u eq_refl Iu)as(R & W).
apply(Lift v (state_frame v)eq_refl).
pose proof(reached_return_time _ _ _ _ At)as Time;rewrite Run,Ev in Time;cbn[snd]in Time.
destruct(Sites body u v val Which At R Ev ltac:(lia))as[Operand|(Rv & Cells)].
2:{ exact(conj Rv(fun a A=>eq_trans(Cells a A)(W a A))). }
destruct Operand as(spec & tab & S & Mut & Slot & Tab & Links & Values).
pose proof(path_mapped _ _ _ _ M At)as Mu.
destruct Which as[->| ->].
- destruct(Values eq_refl)as(key & value & wide & K & V & Inc & Group & Fit & Words).
destruct(registered_transaction_linked_set false u v bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop spec tab key value val wide
(fun b len B=>Inc _ _ (Base _ _ B)) Mu (conj Group(proj2 R)) S Mut Links Slot Fit Words Tab K V Ev)
as(_ & (Gw & C) & Cells).
split;[exact(conj(runtime_table_restriction v bs tx msg fence first wide owns Inc Gw)C)|].
intros a A;destruct(Cover a A)as(b & len & O & FitW);exact(eq_trans(Cells b len a(Inc _ _ O)FitW)(W a A)).
- destruct(registered_mutable_delete u v bs pl rows n bo arr tx log buf ws dir floor packet bytes msg fence first owns spec tab val
(fun b len B=>Base _ _ (or_introl B)) (proj1 R)(proj2 R) S Mut Slot Mu Tab Ev)as(G & C & Cells).
+ intros _ h row H ((_ & Field) & _) Ready;exact(Links _ row H ltac:(congruence) Ready).
+ split;[exact(conj G C)|]. intros a A;destruct(Cover a A)as(b & len & O & FitW);exact(eq_trans(Cells b len a O FitW)(W a A)). }
assert(Assign:forall p,journal_leaf p=true ->normal_frame undo en P p).
{ intros p Is;destruct p;try discriminate Is;destruct v;try discriminate Is;apply bool_decide_spec in Is;subst.
intros u v r At Ev Good Iu;destruct(Lift (state_frame u)u eq_refl Iu)as(R & W).
pose proof(path_mapped _ _ _ _ M At)as Mu.
pose proof(proj1 R)as(h & os & fs & ws0 & Ptr & Al & Max & _).
rewrite evaluate_eqn in Ev;cbn[evaluate_body]in Ev.
destruct(eval u e);try destruct(is_valid_value _ _ _ _);injection Ev as <- <-;try exact Iu.
apply(Lift _ (state_frame _)eq_refl);split;[|exact W].
eapply registered_table_heap_frame with(hp:=h)(top:=h);[exact Mu|exact R|apply Base;right;auto|exact Room| | |].
- constructor;try reflexivity;[exact Ptr|exact Ptr|exact Al|exact(conj(N.le_refl _)Max)].
- reflexivity.
- reflexivity. }
apply(Lift (state_frame t)t eq_refl).
exact(checked_normal_frame_control undo en P (proj1 M)journal_leaf restore_table_writer Calls Assign undo undo_control en t _ (reached_root _ _)Run Logic.I (Lift en (state_frame en)eq_refl(conj Init(fun _ _=>eq_refl)))).
Qed.
End Replay.
End Qz2d88.

Module Qz2d89.
Import Qz46.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qzd8a Qz45f Qz1a6d Qz2021 Qz2028 Qz2029 Qz2d7a Qz2026 Qzdb Qz1 Qz18ad Qz2d77 Qz18a4 Qz18a9 Qzf0b Qz2f0 Qz437 Qz60f Qz9d6 Qz17 Qz1d Qz4d0 Qz162 Qz7e Qz461 Qz51 Qz50 Qz2ff Qz1a3 Qz9ff Qz19d Qz31f Qz12c7 Qz2d78 Qzde9 Qz45b Qz3 Qz5 Qze5 Qz4b.
Open Scope N_scope.

Import Qz1853 Qz2d7b Qz2d7f Qz1e8d Qz1e86 Qz1e8e Qz436 Qz18bb Qzd68.
Import alignment.
Import Qz2c97 Qz6b0 Qz2d80 Qz2d81 Qz1e8b Qz889 Qz1a64 Qz1e77 Qz18ea Qzd62 Qz18f8 Qzd57 Qz67e Qz66d Qzd6b Qz67b Qz2ff.
Import Qz2d87 Qz9ec Qzced Qz2d88 Qzf3e Qz945 Qz17bb Qz1a2.
Section Writers.
Context {F:Type}(entry:state 64 F)(lower:N)
(bs pl rows count bo arr tx log buf ws dir:word 64)(floor:N)(msg fence first packet stop:word 64)
(owns:word 64->N->Prop)(watch:word 64->Prop).
Let bytes:=w2n stop-w2n packet.
Local Abbreviation reg s extra:=(registered_heap s bs pl rows count bo arr tx log buf ws dir floor msg fence first extra packet bytes).
Definition code_row_spec:=Build_record_table 48 32 32 8.
Local Abbreviation undo:=(function_body guestFn_state_restore).
Definition creation_replay_sites:=forall q args s ls rt rv z,
reached creation_body entry q s ->calls_here q(strlit "state_restore")args ->
Qz7e.entry_call s(strlit "state_restore")args undo ls rt ->
let call:=set_locals ls(dec_clock s)in evaluate(undo,call)=(Some(panSem.Return rv),z) ->lower<=clock z ->
reg call owns ->FLOOKUP(locals call)(strlit "snap")<>FLOOKUP(globals call)(strlit "journal_n") ->
restore_writer_sites call lower bs pl rows count bo arr tx log buf ws dir floor msg fence first packet stop owns watch.
Theorem creation_restore_step:mapped entry ->
(forall b n,add_interval(message_table_regions bs pl rows count bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b n ->owns b n) ->
w2n msg+176<=w2n packet ->(forall a,watch a ->exists b n,owns b n /\contained_word b n a) ->
creation_replay_sites ->
forall q args s body ls rt r z,reached creation_body entry q s ->calls_here q(strlit "state_restore")args ->
Qz7e.entry_call s(strlit "state_restore")args body ls rt ->
let call:=set_locals ls(dec_clock s)in evaluate(body,call)=(r,z) ->finish_or_error r ->lower<=clock z ->
reg call owns ->reg z owns /\forall a,watch a ->memory z a=memory call a.
Proof.
intros M Base Room Covered Replay.
intros q args s body ls rt r z At Here Enter call Ev Flow Time R.
pose proof(path_mapped _ _ _ _ M At)as Ms.
assert(Fn:FLOOKUP guest_table(strlit "state_restore")=Some([(strlit "snap",One)],(undo,One)))by(vm_compute;reflexivity).
destruct(quiet_call_finishes_as_return s z _ _ _ _ _ _ (proj1 Ms) restore_quiet Enter Ev Flow)as(rv & ->).
pose proof Enter as(vs & Args & Lookup & Tick).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ (proj1 Ms) Fn Lookup)as ->.
destruct(classical_dec(FLOOKUP(locals call)(strlit "snap")=FLOOKUP(globals call)(strlit "journal_n")))as[Eq|Ne].
- pose proof(unchanged_restore call z rv Eq Ev)as ->.
exact(conj(registered_message_frame call (empty_locals call) _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ eq_refl R)(fun _ _=>eq_refl)).
- exact(registered_state_restore call lower bs pl rows count bo arr tx log buf ws dir floor msg fence first packet stop owns watch z rv
Ms Base Room Covered (Replay q args s ls rt rv z At Here Enter Ev Time R Ne) R Ev Time).
Qed.

Definition creation_publication_with (process:Prop):=
(process /\creation_replay_sites) /\
forall call site hash ptr len,
reached creation_body entry (function_body guestFn_set_code)call ->
creation_deposit_origin entry msg watch call ptr ->reached (function_body guestFn_set_code)call set_code_updates site ->
heap_ptr_at call hash ->has_word site(strlit "h")hash ->aligned 3 hash ->
has_word site(strlit "code")ptr ->has_word site(strlit "code_len")len ->
FLOOKUP(locals site)(strlit "addr")=FLOOKUP(locals call)(strlit "addr") ->
w2n len<=65536 ->w2n ptr+w2n len<=w2n heap_limit ->
let top:=heap_next hash(n2w 32)in let wide:=add_interval owns hash top in
w2n hash+32<=w2n top ->heap_ptr_at site top ->
(forall x fin v tab desc,reached set_code_updates site(function_body guestFn_jset)x ->
has_word x(strlit "t")tab ->has_word x(strlit "key")hash ->has_word x(strlit "value")desc ->
gas_cell x tx 48=Word tab ->reg x wide ->evaluate(function_body guestFn_jset,x)=(Some(panSem.Return v),fin) ->
lower<=clock fin ->linked_transaction_target x tab) /\
(forall x fin v key,reached set_code_updates site(function_body guestFn_modify_state_commit)x ->
has_word x(strlit "addr")key ->owned_query 20 wide key ->
reg x wide ->evaluate(function_body guestFn_modify_state_commit,x)=(Some(panSem.Return v),fin) ->lower<=clock fin ->
(forall u z value tab,reached(function_body guestFn_modify_state_commit)x(function_body guestFn_jset)u ->
gas_cell u tx 16=Word tab ->reg u wide ->evaluate(function_body guestFn_jset,u)=(Some(panSem.Return value),z) ->
lower<=clock z ->linked_transaction_target u tab) /\
(forall u z value,reached(function_body guestFn_modify_state_commit)x(function_body guestFn_destroy_storage)u ->
reg u wide ->evaluate(function_body guestFn_destroy_storage,u)=(Some(panSem.Return value),z) ->
lower<=clock z ->
forall d last rv tab,reached(function_body guestFn_destroy_storage)u(function_body guestFn_jdel)d ->
gas_cell d tx 32=Word tab ->reg d wide ->evaluate(function_body guestFn_jdel,d)=(Some(panSem.Return rv),last) ->
lower<=clock last ->linked_transaction_target d tab)).

Definition creation_publication_sites:=creation_publication_with
(creation_process_site entry lower bs pl rows count bo arr tx log buf ws dir floor msg fence first packet bytes owns watch).

Theorem registered_code_writers:mapped entry ->
(forall b n,add_interval(message_table_regions bs pl rows count bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b n ->owns b n) ->
creation_journal_names entry log ->creation_journal_bounds bs tx log bo arr floor ->
w2n msg+176<=w2n packet ->(forall a,watch a ->w2n a+8<=w2n packet) ->
(forall a,watch a ->exists b n,owns b n /\contained_word b n a) ->
(forall a,watch a ->~(w2n log<=w2n a<w2n log+journal_bytes)) ->
(forall (extra:word 64->N->Prop) x fin key v,(forall b n,owns b n ->extra b n) ->
reached creation_body entry(function_body guestFn_get_account)x ->has_word x(strlit "addr")key ->
owned_query 20 extra key ->reg x extra ->evaluate(function_body guestFn_get_account,x)=(Some(panSem.Return v),fin) ->
lower<=clock fin ->reg fin extra /\forall a,watch a ->memory fin a=memory x a) ->
(forall u,reached creation_body entry(function_body guestFn_destroy_storage)u ->installed_key_address u) ->
w2n(block_key_address bs)+52<=w2n arr+128 ->
(forall a,watch a ->w2n a+8<=w2n(block_key_address bs) \/w2n(block_key_address bs)+52<=w2n a) ->
watch(msg+n2w 32)%w ->(exists key,gas_cell entry msg 32=Word key /\owned_query 20 owns key) ->
creation_publication_sites ->creation_hashed_sites entry lower bs pl rows count bo arr tx log buf ws dir floor msg fence first packet bytes owns watch.
Proof.
intros M Base J Geo Room Before Covered Away Getter KeyAt KeyEnd Scratch WatchMsg (key & AtEntry & OwnedKey) ((Process & Replay) & Writers);split.
{ split;[exact Process|].
exact(creation_restore_step M Base Room Covered Replay). }
intros call site fin hash ptr len value At Origin Path H Hash Al Code Len Addr Small Bound top Fit Hp Exec End Init.
set(wide:=add_interval owns hash top).
set(P:=fun x:state 64 F=>reg x wide /\forall a,watch a ->memory x a=memory site a).
assert(Ms:mapped site)by exact(path_mapped _ _ _ _ M (reached_trans _ _ _ _ _ _ At Path)).
assert(Owned:wide packet bytes)by(left;apply Base;right;auto).
destruct(Writers call site hash ptr len At Origin Path H Hash Al Code Len Addr Small Bound Fit Hp)as(Strong & Account).
assert(Address:has_word call(strlit "addr")key).
{ destruct Origin as(finish & install & last & rv & _ & _ & _ & _ & _ & (m & k & AtInstall & Address & Field) & Message & FloorMsg & Keep).
unfold has_word in AtInstall,Message;rewrite Message in AtInstall;injection AtInstall as <-.
specialize(Field ltac:(rewrite frame_slot_offset by(pose proof(w2n_lt ptr);lia);lia)).
unfold gas_cell in AtEntry,Field;rewrite(Keep _ WatchMsg),AtEntry in Field;injection Field as <-;exact Address. }
assert(Query:owned_query 20 wide key).
{ destruct OwnedKey as(BoundKey & Words);split;[exact BoundKey|].
intros a Read;destruct(Words a Read)as(b & n & O & FitW);exists b,n;exact(conj(or_introl O)FitW). }
refine(placed_code_updates site P tx ptr len hash Ms _ _ _ _ _ fin value _ Hash Code Len Exec (conj Init(fun _ _=>eq_refl))).
- intros x y E (R & W);split;[exact(registered_message_frame x y _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ E R)|].
intros a A;exact(eq_trans(f_equal(fun z=>memory z a)E)(W a A)).
- intros x (((hp & os & fs & ws0 & Ptr & Ali & Max & _) & _) & _);exists hp;auto.
- intros x y hp next Mx Frame Keys (R & W);split.
+ refine(registered_table_heap_frame x y _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp next Mx R Owned Room Frame _ _);apply Keys;cbn;tauto.
+ pose proof(proj1 R)as(h & os & fs & ws0 & Ptr & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Fits).
pose proof(eq_trans(eq_sym Ptr)(table_heap_before _ _ _ _ Frame))as Same;injection Same as <-.
intros a K;rewrite(table_older_words _ _ _ _ Frame);[exact(W a K)|pose proof(Fits packet bytes Owned);pose proof(Before a K);lia].
- intros x out v tab desc Visit Tab Key Val Slot (R & Prev) Run.
pose proof(reached_trans _ _ _ _ _ _ At (reached_trans _ _ _ _ _ _ Path Visit))as To.
pose proof(reached_return_time _ _ _ _ Visit)as T;rewrite Exec,Run in T;cbn[snd]in T.
assert(S:linked_transaction_target x tab)by exact(Strong x out v tab desc Visit Tab Key Val Slot R Run ltac:(lia)).
assert(Q:owned_query 32 wide hash).
{ split;[pose proof(w2n_lt top);lia|intros a W;exists hash,(w2n top-w2n hash);split;[right;auto|]].
apply(query_in_segment hash top hash 32 Al (aligned_heap_next _ _) (N.le_refl _) Fit a W). }
pose proof(creation_journal_reached creation_body entry _ x log (proj1 M) ltac:(split;reflexivity) To J)as Names.
destruct(registered_mutable_jset x out bs pl rows count bo arr tx log buf ws dir floor msg fence first packet stop wide code_row_spec tab hash desc v
(path_mapped _ _ _ _ M To) (fun b n B=>or_introl(Base b n B)) Names Geo ltac:(unfold tx_rows,code_row_spec;cbn[List.In];tauto)
ltac:(unfold code_row_spec;cbn;lia) Slot ltac:(vm_compute;intuition discriminate) S Q Tab Key Val R Run)as(Rt & Cells).
split;[exact Rt|intros a K;destruct(Covered a K)as(b & n & O & Cell);exact(eq_trans(Cells b n a(or_introl O)Cell(Away a K))(Prev a K))].
- intros b x out v Kind Visit K (R & Prev) Run;pose proof(reached_return_time _ _ _ _ Visit)as T;rewrite Exec,Run in T;cbn[snd]in T.
assert(Name:has_word x(strlit "addr")key)by(apply K;unfold has_word;rewrite Addr;exact Address).
assert(Keep:reg out wide /\forall a,watch a ->memory out a=memory x a).
{ destruct Kind as[->| ->].
- exact(Getter wide x out key v (fun b n O=>or_introl O)
(reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ Path Visit)) Name Query R Run ltac:(lia)).
- destruct(Account x out v key Visit Name Query R Run ltac:(lia))as(Ln & Clear).
pose proof(reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ Path Visit))as To.
pose proof(creation_journal_reached creation_body entry _ x log (proj1 M) ltac:(split;reflexivity) To J)as Names.
refine(registered_mutable_commit x out lower bs pl rows count bo arr tx log buf ws dir floor msg fence first packet stop wide watch key v
(path_mapped _ _ _ _ M To) Name Query (fun b n B=>or_introl(Base b n B)) Room _ Away Names Geo Ln _ R Run ltac:(lia)).
+ intros a W;destruct(Covered a W)as(b & n & O & FitW);exists b,n;exact(conj(or_introl O)FitW).
+ intros u z rv ClearAt Ru ClearRun ClearTime.
pose proof(reached_trans _ _ _ _ _ _ To ClearAt)as AtU.
destruct(KeyAt u AtU)as(bs0 & Bs0 & Buf0).
pose proof(proj1 Ru)as(h0 & os & fs & ws0 & Ptr & _ & _ & _ & _ & _ & _ & _ & Bs & _).
rewrite Bs in Bs0;injection Bs0 as <-.
pose proof(creation_journal_reached creation_body entry _ u log (proj1 M) ltac:(split;reflexivity) AtU J)as Ju.
refine(registered_destroy_storage u z lower bs pl rows count bo arr tx log buf ws dir floor msg fence first packet stop wide watch rv
(path_mapped _ _ _ _ M AtU) (fun b n B=>or_introl(Base b n B)) Room _ Away Scratch Ju Geo Buf0 KeyEnd
(Clear u z rv ClearAt Ru ClearRun ClearTime) Ru ClearRun ClearTime).
intros a W;destruct(Covered a W)as(b & n & O & FitW);exists b,n;exact(conj(or_introl O)FitW). }
exact(conj(proj1 Keep)(fun a W=>eq_trans(proj2 Keep a W)(Prev a W))).
- destruct(proj1 Init)as(h & os & fs & ws0 & _ & _ & _ & _ & _ & _ & _ & _ & _ & Ts & _);exact Ts.
Qed.
End Writers.
End Qz2d89.

Module Qz2d8a.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz2d7a Qz18a4 Qzf0b Qzdb Qz18ad Qz17 Qz1d Qz4d0 Qz4d1 Qz191 Qz7e Qz51 Qz50 Qz2ff Qz1a3 Qz19d Qzde9 Qz1 Qz162 Qz2026 Qz5 Qz3 Qz4b Qz2d75 Qz1853 Qz18c1.
Open Scope N_scope.
Section Prefix.
Context {F:Type}(entry:state 64 F)(lower:N)(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(msg fence first packet:word 64)(bytes:N)(owns:word 64->N->Prop)(watch:word 64->Prop).
Local Abbreviation reg s:=(registered_heap s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes).
Theorem creation_route_nonce_post (s:state 64 F)(Q:state 64 F->Prop):
mapped entry ->has_word entry(strlit "msg")msg ->storage_before entry tx fence ->
caller_path(child_binding(strlit "process_message"))create_route s creation_body entry ->
lower<=clock s ->owns packet bytes ->w2n msg+176<=w2n packet ->(forall a,watch a ->w2n a+8<=w2n packet) ->
(forall x y,state_frame y=state_frame x ->Q x ->Q y) ->
(forall (u z:state 64 F),mapped u ->memory_globals u=memory_globals entry ->memaddrs u=memaddrs entry ->be u=be entry ->
(forall key,gas_cell entry msg 32=Word key ->has_word u(strlit "target")key) ->
evaluate(discard_call(strlit "mark_account_created")[Var Local(strlit "target")],u)=(None,z) ->
reg u ->marked_creation_target z bs tx msg fence first owns /\reg z) ->
creation_nonce_children_post entry lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns watch Q ->
reg entry ->Q s.
Proof.
intros M Msg Storage Path Time Owned Room Before Frame Mark Nonce Init.
destruct(cleared_creation_prefix entry s msg tx fence M Msg Storage Path)as(z & AtZ & Rest & Data & Dom & Byte & Named).
destruct(Qz1853.path_seq_r creation_body entry _ create_route s _ _ z AtZ Rest eq_refl)as(marked & Execute & After & AtMark).
pose proof(proj1 Init)as(h & os & fs & ws0 & Ptr & Al & Max & _).
pose proof(f_equal fst Data:memory z=memory entry)as Mem.
pose proof(f_equal snd Data:globals z=globals entry)as Gl.
assert(Fr:table_heap_frame entry z h h).
{ constructor;[exact Ptr|unfold heap_ptr_at;now rewrite Gl|exact Al|exact(conj(N.le_refl _)Max)|
now rewrite Gl|now rewrite Gl|exact Dom|exact Byte|intros a _;now rewrite Mem]. }
pose proof(registered_table_heap_frame entry z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h h M Init Owned Room Fr
ltac:(now rewrite Gl) ltac:(now rewrite Gl))as Rz.
destruct(Mark z marked (path_mapped _ _ _ _ M AtZ) Data Dom Byte Named Execute Rz)as(Key & Reg).
destruct(Qz1853.path_seq_r creation_body entry _ create_route s _ create_route marked AtMark After eq_refl)as(charged & Inc & EndPath & _).
pose proof(Qz18c1.path_at _ _ _ _ EndPath eq_refl)as Same;subst charged.
pose proof(reached_child _ _ _ _ _ _ AtMark(seq_left_run _ _ _))as AtNonce.
exact(proj1(marked_nonce_call_post entry lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns watch
marked s Q Frame (path_mapped _ _ _ _ M AtMark) AtNonce Time Key Reg Owned Room Before Nonce Inc)).
Qed.
Lemma forget_nonce_post (Q:state 64 F->Prop):
creation_nonce_children_post entry lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns watch Q ->
creation_nonce_children entry lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns watch.
Proof.
intros Calls en fin v key extra wide NAt Ev Cut Addr Query R Cold.
destruct(Calls en fin v key extra NAt Ev Cut Addr Query R Cold)as(Read & Commit).
split;[exact Read|intros u z rv Reach Arg Reg Rows Ret;exact(proj2(Commit u z rv Reach Arg Reg Rows Ret))].
Qed.
End Prefix.
End Qz2d8a.

Module Qz2d8b.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qz18ad Qz18b1 Qz18b0 Qz18af Qz18ea Qz18a4 Qzf0b Qz18bb Qz18a9 Qzd6b Qz67b Qz889 Qz6b0 Qz9fd Qz6b3 Qzd66 Qz8c Qz993 Qz2a0 Qz183 Qz63 Qz18ed Qz3 Qz5 Qz1d Qz17 Qz2ff Qz50 Qz19d Qz1 Qzd62 Qzd68 Qzdb Qz46 Qz162.
Import Qz2d75 Qz2d72 Qz1686 Qz2026 Qz2d76 Qz2f9 Qz1793 Qz7e Qz51.
Import extra.
Open Scope N_scope.
Theorem mark_creation_target_keeps_query {F}(en s t:state 64 F)bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns:
let regular:=add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
let reg:=fun u=>registered_heap u bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet)in
(forall b len,regular b len ->owns b len) ->mapped s ->reg s ->
creation_key_at_route en bs tx msg fence first owns ->memory_globals s=memory_globals en ->memaddrs s=memaddrs en ->be s=be en ->
(forall key,gas_cell en msg 32=Word key ->has_word s(strlit "target")key) ->
evaluate(discard_call(strlit "mark_account_created")[Var Local(strlit "target")],s)=(None,t) ->
(creation_cold_rows en tx fence ->creation_cold_rows t tx fence) /\
(exists key,has_word t(strlit "target")key /\gas_cell t msg 32=Word key) /\creation_key_at_route t bs tx msg fence first owns /\reg t /\forall b len a,owns b len ->contained_word b len a ->memory t a=memory s a.
Proof.
intros regular reg Base M R Key Data Dom Byte Named Ev.
pose proof(creation_key_data en s bs tx msg fence first owns Data Dom Byte Key)as K.
destruct K as(key & extra & Field & Gr & Operand).
assert(LocalKey:has_word s(strlit "target")key).
{ apply Named;unfold gas_cell in *;now rewrite(f_equal fst Data:memory s=memory en)in Field. }
destruct(plain_call_none s t _ _ Ev)as(pc & ls & sh & v & fin & (args & Actual & Lookup & Tick) & Execute & Shape & ->).
assert(Fn:FLOOKUP guest_table(strlit "mark_account_created")=Some([(strlit "addr",One)],(function_body guestFn_mark_account_created,One)))by(vm_compute;reflexivity).
rewrite(proj1 M)in Lookup;destruct(unary_entry_value _ _ _ _ _ _ _ _ Fn Lookup)as(w & -> & Addr & ->).
cbn[extra.OPT_MMAP eval]in Actual;unfold has_word in LocalKey;rewrite LocalKey in Actual;injection Actual as <-.
set(call:=set_locals ls(dec_clock s))in *.
assert(Reg:reg call)by(exact(registered_message_frame s call _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ eq_refl R)).
set(wide:=fun b len=>owns b len \/extra b len).
assert(Group:runtime_tables_owning call bs tx msg fence first wide).
{ pose proof Gr as(h & os & fs & ws0 & Ptr & A & Max & _).
exact(reserved_tables_across_older_frame s call bs tx msg fence first h h _ Gr Ptr Ptr A
(conj(N.le_refl _)Max) eq_refl eq_refl eq_refl eq_refl(fun a _=>eq_refl)). }
assert(KR:deployable_key_region call bs tx msg fence first wide).
{ exists key,(fun _ _=>False);split;[exact Addr|split].
- exact(runtime_table_restriction call bs tx msg fence first wide (fun b len=>wide b len \/False) ltac:(intros b len [B|[]];exact B) Group).
- destruct Operand as(Fit & Words);split;[exact Fit|intros a W;destruct(Words a W)as(b & len & O & C);exists b,len;exact(conj(or_introl O)C)]. }
destruct(created_mark_registered call fin bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop wide v
(fun b len O=>or_introl(Base b len O)) M (conj Group(proj2 Reg)) KR Execute)as(Account & Final & Keep).
set(out:=set_locals(locals s)fin).
pose proof(registered_message_frame fin out _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Final)as(G & C).
pose proof Group as(h & os & fs & ws0 & Ptr & _ & _ & _ & _ & Fm & Mf & _).
assert(FinalCell:gas_cell out msg 32=Word key).
{ unfold gas_cell;change(memory fin (msg+n2w 32)%w=Word key);rewrite(Keep fence(w2n first-w2n fence));[exact Field|left;apply Base;left;right;auto|].
unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt first);lia);lia. }
split.
{ intro Old;change(creation_cold_rows fin tx fence);apply Account.
pose proof(f_equal fst Data:memory s=memory en)as Mem.
pose proof(f_equal snd Data:globals s=globals en)as Globals.
change(creation_cold_rows s tx fence);destruct Old as(Storage & Row);split.
- apply(carried_storage_before en s tx fence Storage Dom);[now rewrite Globals|intros;now rewrite Mem].
- apply(creation_account_row_frame en s tx fence Row Dom Byte);[unfold gas_cell;now rewrite Mem|intros;now rewrite Mem]. }
split;[exists key;exact(conj LocalKey FinalCell)|split;[exists key,extra;exact(conj FinalCell(conj G Operand))|]].
split;[exact(conj(runtime_table_restriction out bs tx msg fence first wide owns(fun b len R=>or_introl R)G)C)|].
intros b len a O H;exact(Keep b len a(or_introl O)H).
Qed.
End Qz2d8b.

Module Qz2d8c.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1d Qz3 Qz5 Qz17 Qze5 Qz46 Qz2b2 Qzdb Qz9e0 Qz9df Qz9e1 Qzd8a Qz322 Qz2a3 Qz7e Qz19d Qz1a3 Qz9d3 Qz1c6 Qz1c5 Qz2c4 Qzc Qz10 Qzf Qz4ab Qz2e4 Qzd8c Qz94f Qz50 Qz2a0 Qz8c Qz1a2 Qz1.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qzd6b.
Import Qzf00 Qz1bf Qzedd Qzed6 Qze5 Qz46 Qz2ff Qz45a Qz1c2 Qz1c5 Qz457 Qz3c Qzf01 Qz51 Qz90 Qzed7.
Import Parameters.
Import Qz456 Qz455 Qzf3f Qzf3a Qz1a3 Qz454 Qz25f Qz1b Qz44c Qz251 Qz453 Qz2c3 Qzf40 Qz7f.
Import Qz1775 Qzf41 Qz2f5.
Import Qz321 Qz49 Qz34d Qz45b Qz458 Qzfc.
Import Qz18a4 Qz18a9 Qzf0b Qzde9 Qz162 Qz4b Qz9ff.
Import Qz1912 Qz197d Qz1998 Qz2c0 Qz1997 Qz250 Qz1c1 Qz3c Qz1999.
Import Qz199e Qz199b Qz191b Qz13e8 Qz2d9.
Theorem registered_empty_root {F}(s t:state 64 F)rv k
bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes
(owns:word 64->N->Prop)(watch:word 64->Prop):
mapped s ->matched_empty_root s ->owns packet bytes ->w2n msg+176<=w2n packet ->
(forall a,watch a ->w2n a+8<=w2n packet) ->evaluate(driver,s)=(Some(panSem.Return rv),t) ->
source_work statement_steps driver s=Some k ->
registered_heap s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes ->
k<=99+empty_byte_max /\registered_heap t bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes /\forall a,watch a ->memory t a=memory s a.
Proof.
intros M Ready Owned Room Before Run Work R.
set(P:=fun x:state 64 F=>registered_heap x bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes /\forall a,watch a ->memory x a=memory s a).
change(k<=99+empty_byte_max /\P t).
apply(matched_empty_root_driver s t rv k P M Ready Run Work).
- intros x y E (Rx & W);split;[exact(registered_message_frame x y _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ E Rx)|].
intros a A;exact(eq_trans(f_equal(fun z=>memory z a)E)(W a A)).
- intros x y Mx Root (Rx & W).
destruct(root_finish_registered bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns watch x y Mx Owned Room Root Rx)as(Ry & Words).
exact(conj Ry(fun a A=>eq_trans(Words a A)(W a A))).
- intros en last err v Eq Arg Body (Re & W).
destruct Ready as(ev & rec & w & Ev & Fr & Low & Emp & Cur & Gap & Rest).
assert(Me:mapped en)by(change(mapped(state_frame en));rewrite Eq;exact M).
assert(A:active_child en ev)by(change(active_child(state_frame en)ev);rewrite Eq;exact Ev).
assert(Em:empty_word en)by(change(empty_word(state_frame en));rewrite Eq;exact Emp).
assert(Cr:FLOOKUP(globals en)(strlit "cur_cont")=Some(ValWord rec))by(rewrite(f_equal (@globals _ _) Eq:globals en=globals s);exact Cur).
destruct(exception_catalog_footprint en last ev rec err v Me Em A Fr Cr Low Gap Arg Body)as(Keys & Words).
destruct(evaluate_invariants _ _ _ _ Body)as(Dom & _ & Byte & _).
pose proof(proj1 Re)as(hp & os & fs & warm & Ptr & Al & Max & _);change(w2n hp<=scratchStart)in Max.
destruct(registered_catalog_data_words en last hp bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns watch
Me Ptr Owned Room Before Dom Byte Keys (fun p B=>Words p ltac:(lia)) Re)as(Rz & Keep).
exact(conj Rz(fun a A0=>eq_trans(Keep a A0)(W a A0))).
- exact(conj R(fun _ _=>eq_refl)).
Qed.
End Qz2d8c.

Module Qz2d8d.
Import Qz5 Qz1a2 Qz46 Qzdb.
Import Base Classical.
Import words.
Import panSem.
Import Ast.
Import Qz9ff Qz9d6 Qz2f0 Qz437 Qz18ed Qz18e7 Qz18be Qz18a4 Qz3 Qz1d Qz17 Qz7e Qz19d Qz2ff Qz162 Qz1822 Qz67b Qzd62 Qzd6b Qzd68.
Open Scope N_scope.

Import SourceSemantics.
Import Qz18d3 Qz18d1 Qz9b7 Qz60f Qz1830 Qz436 Qzf0b Qza15 Qz9e3 Qzd0d Qzd19 Qz1a3 Qz31f Qz45f Qz1 Qz4b Qzd6a.
Import panProps.

Import Qz18d0 Qz22 Qz18bb.
Import finite_map.
Import string.
Import mlstring.
Import Qz18b1 Qz2d7c Qz67e Qz18ad Qz4d0 Qzde9.
Import panLang.
Import Qz4b3 Qz18e6 Qz466 Qz18d4 Qz18c0 Qz51 Qz183 Qz461.
Local Abbreviation getter:=(function_body guestFn_get_account).
Import Qz2d7d Qz18e7.
Local Abbreviation pre_getter:=(function_body guestFn_get_pre_state_account).
Import Qz466 Qz18c0.
Import Qz38f Qz2d7e Qz18ed Qz18e7 Qz2f4 Qz4c1 Qz45b Qz67b Qz183 Qze59 Qze51 Qz6b0 Qz9fd Qzd66 Qzc30 Qzd6c Qz889 Qz6b5 Qzd63 Qz972 Qz973 Qz482 Qz12c7 Qz13bb Qz1da2 Qz6d8 Qz4ac Qz1e3b Qz6d1 Qz2b2.
Import Parameters.
Local Definition pre_read_family:=Eval vm_compute in grow_preparation 16 [strlit "get_pre_state_account"].
Local Definition pre_member f:=existsb(fun k=>bool_decide(f=k))pre_read_family.
Local Definition root_read_marker (p:prog 64):=match p with
|DecCall _ _ f _ (Seq (If _ (panLang.Return (Var Global k)) _) _)=>bool_decide(f=strlit "ws_get_account_optional") &&bool_decide(k=strlit "empty_trie_root")
|_=>false end.
Local Example pre_read_excludes_storage:forallb(excluded_entry root_read_marker pre_member)(functions guestAst)=true /\
excludes_site root_read_marker pre_member pre_getter=true /\root_read_marker(function_body guestFn_ws_storage_root_of)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.

Lemma account_read_setter_high {F}(en x z:state 64 F)root site args body ls rt r bs tx msg fence first owns a:
creation_read_root root ->mapped en ->reached root en site x ->calls_here site(strlit "htab_set")args ->
Qz7e.entry_call x(strlit "htab_set")args body ls rt ->let call:=set_locals ls(dec_clock x)in
runtime_tables_owning call bs tx msg fence first owns ->scratchStart<=w2n a ->
evaluate(body,call)=(r,z) ->finish_or_error r ->memory z a=memory x a.
Proof.
intros Source M At Here Enter call (hp & old & fresh & warm & Ptr & Al & Max & _ & _ & _ & _ & _ & Bs & Ts & Bl & Tx & W & Group & _) High Run Flow.
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof(entry_reached root en site x _ args body ls rt At Here Enter)as Inside.
assert(Fn:FLOOKUP guest_table(strlit "htab_set")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(function_body guestFn_htab_set,One)))by(vm_compute;reflexivity).
destruct Enter as(vs & Args & Look & Tick);pose proof(mapped_body _ _ _ _ _ _ _ _ _ (proj1 Mx) Fn Look)as ->.
destruct(read_set_destination root en call Source (proj1 M) Inside)as(field & holder & dst & key & Choice & Fields).
refine(reusable_field_setter_high call z field holder dst key a r Mx Fields _ High Run Flow).
destruct Choice as[->| ->];cbn[field_table_entry table_source]in Fields;destruct Fields as(G & _ & Slot & _).
- rewrite Ts in G;injection G as <-.
destruct(row_binding_member call tx tx_rows fresh (Build_record_table 8 20 24 32) Tx (or_introl eq_refl))as(pre & it & post & Eq & (_ & Field) & _).
change(gas_cell call tx 8=Word(table_address it))in Field;rewrite Slot in Field;injection Field as EqDst.
exists hp,it;split;[exact Ptr|split;[exact Max|split;[exact(eq_sym EqDst)|]]].
enough(I:List.In it((old++fresh)++warm))by(exact(proj1(proj1 Group it I)));apply in_or_app;left;apply in_or_app;right;rewrite Eq;apply in_elt.
- rewrite Bs in G;injection G as <-.
destruct(row_binding_member call bs _ old account_index_table Bl ltac:(apply in_or_app;right;left;reflexivity))as(pre & it & post & Eq & (_ & Field) & _).
change(gas_cell call bs 72=Word(table_address it))in Field;rewrite Slot in Field;injection Field as EqDst.
exists hp,it;split;[exact Ptr|split;[exact Max|split;[exact(eq_sym EqDst)|]]].
enough(I:List.In it((old++fresh)++warm))by(exact(proj1(proj1 Group it I)));apply in_or_app;left;apply in_or_app;left;rewrite Eq;apply in_elt.
Qed.

Local Example pre_read_plan:invariant_check pure_statement(phrase_tree_check account_witness_site deployable_leaf 7)pre_getter=true.
Proof. vm_compute;reflexivity. Qed.

Theorem creation_pre_read_high input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns depth en mid val key a cap:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
input_nibble_order start pl ->w2n sponge_frontier<=w2n pl ->w2n pl<=w2n bs ->w2n pl<=w2n arr+128 ->w2n pl<=floor ->
wrapper_packet_origin start lower pre_getter en msg packet ->reached Qz1d.entry_call start depth_prepare depth ->
reached depth_prepare depth pre_getter en ->scratch_order cap(globals depth) ->cap<=w2n a ->scratchStart<=w2n a ->
evaluate(pre_getter,en)=(Some(panSem.Return val),mid) ->lower<=clock mid ->
w2n msg+176<=w2n packet ->
(forall b len,add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first) packet stop b len ->owns b len) ->
has_word en(strlit "addr")key ->owned_query 20 owns key ->
registered_heap en bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet) ->
memory mid a=memory en a.
Proof.
intros D start U P Nib Sponge Bl Arr Floor Origin Depth Read Order Cap High Run Time Room Sub Addr Operand Init.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
pose proof(reached_trans _ _ _ _ _ _ Depth Read)as Root;pose proof(path_mapped _ _ _ _ M Root)as Me.
set(watch:=fun _:word 64=>False).
pose proof(registered_account_read_updates pre_getter (or_intror eq_refl) input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns watch en mid val key D U P Nib Sponge Bl Arr Floor Origin Root Run Time Room ltac:(intros x []) Sub ltac:(intros x []) Addr Operand)as Updates.
set(Q:=fun x:state 64 HostMemory.HostMemory=>memory x a=memory en a).
refine(proj1(read_observed_at_allocations en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet
(w2n stop-w2n packet) owns watch Room (Sub _ _ (or_intror(conj eq_refl eq_refl))) (fun x (bad:watch x)=>False_rect _ bad)
pre_getter pre_read_plan Q mid val _ _ _ Me Run Time Updates Init eq_refl)).
- intros x z h top Reg Heap [Mem|(Site & v & Empty)] Prior;unfold Q in *;[now rewrite Mem|].
rewrite(initialized_empty_account_keeps_high input ctxt s0 k x z v a D (reached_trans _ _ _ _ _ _ Root Site) High Empty);exact Prior.
- intros site f args x body ls rt r z -> Visit Here Enter call Ev Flow Cut Reg Prior;unfold Q in *.
rewrite(account_read_setter_high en x z pre_getter site args body ls rt r bs tx msg fence first owns a (or_intror(or_intror eq_refl)) Me Visit Here Enter (proj1 Reg) High Ev Flow);exact Prior.
- intros body x z v [->| ->] Site Ev Cut Reg Prior;unfold Q in *.
+ pose proof(reached_trans _ _ _ _ _ _ Read Site)as Rw;destruct(depth_witness_order depth x cap (path_code _ _ (proj1 M) _ _ Depth) Order Rw)as(fp & sp & Fp & Sp & Lim).
destruct(proj1 Reg)as(h & os & fs & warm & Ptr & _ & Max & _).
destruct(wrapper_path_nibble input ctxt s0 k lower pre_getter en msg packet after_block_read x pl D Origin Site Nib)as(nib & Bound & Gap).
enough(Above:w2n nib+64<=w2n a)by(rewrite(reached_witness_high_cell input ctxt s0 k x z v nib a h sp lower D (reached_trans _ _ _ _ _ _ Root Site) High Ptr Max Sp ltac:(lia) U P Cut Bound Above Ev);exact Prior).
change(w2n heap_limit<=w2n a)in High;pose proof(proj1 Init)as(top & _ & _ & _ & _ & _ & HMax & Bst & Txf & Fenc & Msf & E & _);lia.
+ destruct pre_read_excludes_storage as(Closed & Base & Mark);pose proof(excluded_reach _ _ Closed _ _ _ _ (proj1 Me) Base Site)as Off;congruence.
Qed.
End Qz2d8d.

Module Qz2d8e.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qz1da2 Qzee9 Qz441 Qz4ac Qz440 Qz43b Qz444 Qz18e6 Qz7e Qz5 Qz3 Qz2f4 Qz9b7 Qz942 Qz31a Qz2f5 Qz4c1.
Open Scope N_scope.
Local Abbreviation getter:=(function_body guestFn_get_account).
Local Example getter_scratch_checker:excludes_site sp_unsafe neutral getter=true /\check_live false getter=true /\directly_safe getter.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem getter_witness_order {F}(en st:state 64 F) cap:
code en=guest_table ->scratch_order cap(globals en) ->reached getter en after_block_read st ->scratch_order cap(globals st).
Proof.
intros C Order At;destruct getter_scratch_checker as(Stable & Live & Safe).
exact(cap_reached_observer_order getter en st cap after_block_read account_witness_site witness_outside_arena_writers
C Stable Live Safe Order At eq_refl).
Qed.

Theorem getter_returns_order {F}(en st:state 64 F) cap rv:
code en=guest_table ->scratch_order cap(globals en) ->evaluate(getter,en)=(Some(panSem.Return rv),st) ->scratch_order cap(globals st).
Proof.
intros C Order Run;destruct getter_scratch_checker as(Stable & Live & Safe).
exact(cap_run getter en st cap _ C Stable Live Safe Order Run Logic.I).
Qed.
Local Definition getter_names:=Eval vm_compute in grow_preparation 16 [strlit "get_account"].
Local Definition getter_member name:=existsb(fun k=>bool_decide(k=name))getter_names.
Definition getter_frame_keys:=map strlit ["ev";"cur_cont";"evm_empty";"frame_mem_ptr"].
Local Example getter_keys_checked:forallb(fun key=>forallb(entry_ok key getter_member)(functions guestAst) &&
keeps_key key getter_member getter)getter_frame_keys=true.
Proof. vm_compute;reflexivity. Qed.
Theorem getter_keeps_frame_key {F}(en st:state 64 F)r key:
code en=guest_table ->List.In key getter_frame_keys ->evaluate(getter,en)=(r,st) ->
FLOOKUP(globals st)key=FLOOKUP(globals en)key.
Proof.
intros C I Run;pose proof(proj1(forallb_forall _ _) getter_keys_checked key I)as Check.
apply andb_true_iff in Check as(Closed & Base).
exact(run_keeps_key key getter_member Closed (getter,en) C Base _ _ Run).
Qed.
End Qz2d8e.

Module Qz2d8f.
Import Qz5 Qz1a2 Qz46 Qzdb.
Import Base Classical.
Import words.
Import panSem.
Import Ast.
Import Qz9ff Qz9d6 Qz2f0 Qz437 Qz18ed Qz18e7 Qz18be Qz18a4 Qz3 Qz1d Qz17 Qz7e Qz19d Qz2ff Qz162 Qz1822 Qz67b Qzd62 Qzd6b Qzd68.
Open Scope N_scope.

Import SourceSemantics.
Import Qz18d3 Qz18d1 Qz9b7 Qz60f Qz1830 Qz436 Qzf0b Qza15 Qz9e3 Qzd0d Qzd19 Qz1a3 Qz31f Qz45f Qz1 Qz4b Qzd6a.
Import panProps.

Import Qz18d0 Qz22 Qz18bb.
Import finite_map.
Import string.
Import mlstring.
Import Qz18b1 Qz2d7c Qz67e Qz18ad Qz4d0 Qzde9.
Import panLang.
Import Qz4b3 Qz18e6 Qz466 Qz18d4 Qz18c0 Qz51 Qz183 Qz461.
Local Abbreviation getter:=(function_body guestFn_get_account).
Import Qz2d7d Qz18e7.
Local Abbreviation pre_getter:=(function_body guestFn_get_pre_state_account).
Import Qz466 Qz18c0.
Import Qz38f Qz2d7e Qz18ed Qz18e7 Qz2f4 Qz4c1 Qz45b Qz67b Qz183 Qze59 Qze51 Qz6b0 Qz9fd Qzd66 Qzc30 Qzd6c Qz889 Qz6b5 Qzd63 Qz972 Qz973 Qz482 Qz12c7 Qz13bb Qz1da2 Qz6d8 Qz4ac Qz1e3b Qz6d1 Qz2b2.
Import Parameters.
Import Qz2d8d Qz1ec9 Qz2ee.
Local Definition pre_read_family:=Eval vm_compute in grow_preparation 16 [strlit "get_account"].
Local Definition pre_member f:=existsb(fun k=>bool_decide(f=k))pre_read_family.
Local Definition root_read_marker (p:prog 64):=match p with
|DecCall _ _ f _ (Seq (If _ (panLang.Return (Var Global k)) _) _)=>bool_decide(f=strlit "ws_get_account_optional") &&bool_decide(k=strlit "empty_trie_root")
|_=>false end.
Local Example pre_read_excludes_storage:forallb(excluded_entry root_read_marker pre_member)(functions guestAst)=true /\
excludes_site root_read_marker pre_member getter=true /\root_read_marker(function_body guestFn_ws_storage_root_of)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Import Qz13bc.
Theorem returning_getter_high input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns en mid val key a:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
input_nibble_order start pl ->w2n sponge_frontier<=w2n pl ->w2n pl<=w2n bs ->w2n pl<=w2n arr+128 ->w2n pl<=floor ->
wrapper_packet_origin start lower getter en msg packet ->reached Qz1d.entry_call start getter en ->
(forall x,reached getter en after_block_read x ->scratch_order(w2n a)(globals x)) ->scratchStart<=w2n a ->
evaluate(getter,en)=(Some(panSem.Return val),mid) ->lower<=clock mid ->
w2n msg+176<=w2n packet ->
(forall b len,add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first) packet stop b len ->owns b len) ->
has_word en(strlit "addr")key ->owned_query 20 owns key ->
registered_heap en bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet) ->
memory mid a=memory en a.
Proof.
intros D start U P Nib Sponge Bl Arr Floor Origin Root Order High Run Time Room Sub Addr Operand Init.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M Root)as Me.
set(watch:=fun _:word 64=>False).
pose proof(registered_account_read_updates getter (or_introl eq_refl) input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns watch en mid val key D U P Nib Sponge Bl Arr Floor Origin Root Run Time Room ltac:(intros x []) Sub ltac:(intros x []) Addr Operand)as Updates.
set(Q:=fun x:state 64 HostMemory.HostMemory=>memory x a=memory en a).
refine(proj1(read_observed_at_allocations en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet
(w2n stop-w2n packet) owns watch Room (Sub _ _ (or_intror(conj eq_refl eq_refl))) (fun x (bad:watch x)=>False_rect _ bad)
getter nonce_getter_checked Q mid val _ _ _ Me Run Time Updates Init eq_refl)).
- intros x z h top Reg Heap [Mem|(Site & v & Empty)] Prior;unfold Q in *;[now rewrite Mem|].
rewrite(initialized_empty_account_keeps_high input ctxt s0 k x z v a D (reached_trans _ _ _ _ _ _ Root Site) High Empty);exact Prior.
- intros site f args x body ls rt r z -> Visit Here Enter call Ev Flow Cut Reg Prior;unfold Q in *.
rewrite(account_read_setter_high en x z getter site args body ls rt r bs tx msg fence first owns a (or_intror(or_introl eq_refl)) Me Visit Here Enter (proj1 Reg) High Ev Flow);exact Prior.
- intros body x z v [->| ->] Site Ev Cut Reg Prior;unfold Q in *.
+ destruct(Order x Site)as(fp & sp & Fp & Sp & Range).
destruct(proj1 Reg)as(h & os & fs & warm & Ptr & _ & Max & BL & TL & MF & Fst & Limit & _).
destruct(wrapper_path_nibble input ctxt s0 k lower getter en msg packet after_block_read x pl D Origin Site Nib)as(nib & Bound & Gap).
enough(Above:w2n nib+64<=w2n a)by(rewrite(reached_witness_high_cell input ctxt s0 k x z v nib a h sp lower D (reached_trans _ _ _ _ _ _ Root Site)
High Ptr Max Sp (proj2 Range) U P Cut Bound Above Ev);exact Prior).
change(w2n heap_limit<=w2n a)in High;lia.
+ destruct pre_read_excludes_storage as(Closed & Base & Mark);pose proof(excluded_reach _ _ Closed _ _ _ _ (proj1 Me) Base Site)as Off;congruence.
Qed.

Theorem creation_transfer_read_high input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns parent en mid val key a:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
input_nibble_order start pl ->w2n sponge_frontier<=w2n pl ->w2n pl<=w2n bs ->w2n pl<=w2n arr+128 ->w2n pl<=floor ->
wrapper_packet_origin start lower getter en msg packet ->reached Qz1d.entry_call start prologue parent ->
reached prologue parent getter en ->scratch_order(w2n a)(globals parent) ->scratchStart<=w2n a ->
evaluate(getter,en)=(Some(panSem.Return val),mid) ->lower<=clock mid ->
w2n msg+176<=w2n packet ->
(forall b len,add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first) packet stop b len ->owns b len) ->
has_word en(strlit "addr")key ->owned_query 20 owns key ->
registered_heap en bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet) ->
memory mid a=memory en a.
Proof.
intros D start U P Nib Sponge Bl Arr Floor Origin Depth Read Order High Run Time Room Sub Addr Operand Init.
exact(returning_getter_high input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns en mid val key a
D U P Nib Sponge Bl Arr Floor Origin (reached_trans _ _ _ _ _ _ Depth Read)
(fun x At=>prologue_witness_scratch_cap parent x (w2n a)(path_code _ start (evaluate_decls_functions _ guestAst s0 D) _ _ Depth)
Order (reached_trans _ _ _ _ _ _ Read At)) High Run Time Room Sub Addr Operand Init).
Qed.
End Qz2d8f.

Module Qz2d90.
Import Qz5 Qz1a2 Qz46 Qzdb.
Import Base Classical.
Import words.
Import panSem.
Import Ast.
Import Qz9ff Qz9d6 Qz2f0 Qz437 Qz18ed Qz18e7 Qz18be Qz18a4 Qz3 Qz1d Qz17 Qz7e Qz19d Qz2ff Qz162 Qz1822 Qz67b Qzd62 Qzd6b Qzd68.
Open Scope N_scope.

Import SourceSemantics.
Import Qz18d3 Qz18d1 Qz9b7 Qz60f Qz1830 Qz436 Qzf0b Qza15 Qz9e3 Qzd0d Qzd19 Qz1a3 Qz31f Qz45f Qz1 Qz4b Qzd6a.
Import panProps.

Import Qz18d0 Qz22 Qz18bb.
Import finite_map.
Import string.
Import mlstring.
Import Qz18b1 Qz2d7c Qz67e Qz18ad Qz4d0 Qzde9.
Import panLang.
Import Qz4b3 Qz18e6 Qz466 Qz18d4 Qz18c0 Qz51 Qz183 Qz461.
Local Abbreviation getter:=(function_body guestFn_get_account).
Import Qz2d7d Qz18e7.
Local Abbreviation pre_getter:=(function_body guestFn_get_pre_state_account).
Import Qz466 Qz18c0.
Import Qz38f Qz2d7e Qz18ed Qz18e7 Qz2f4 Qz4c1 Qz45b Qz67b Qz183 Qze59 Qze51 Qz6b0 Qz9fd Qzd66 Qzc30 Qzd6c Qz889 Qz6b5 Qzd63 Qz972 Qz973 Qz482 Qz12c7 Qz13bb Qz1da2 Qz6d8 Qz4ac Qz1e3b Qz6d1 Qz2b2.
Import Parameters.
Import Qz2d8d Qz1ec9 Qz2ee.
Import Qz2d8e Qz2d8f Qz1b1c Qz1965 Qzef9 Qzedb Qzd8a Qz50 Qze5.
Theorem registered_getter_stack input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns en mid val key ev rec:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
input_nibble_order start pl ->w2n sponge_frontier<=w2n pl ->w2n pl<=w2n bs ->w2n pl<=w2n arr+128 ->w2n pl<=floor ->
wrapper_packet_origin start lower getter en msg packet ->reached Qz1d.entry_call start getter en ->
frame_record ev ->w2n rec+104<=w2n ev ->startup_stack en ev rec ->
evaluate(getter,en)=(Some(panSem.Return val),mid) ->lower<=clock mid ->
w2n msg+176<=w2n packet ->
(forall b len,add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first) packet stop b len ->owns b len) ->
has_word en(strlit "addr")key ->owned_query 20 owns key ->
registered_heap en bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet) ->
startup_stack mid ev rec.
Proof.
intros D start U P Nib Sponge Bl Arr Floor Origin Root Fr Gap St Run Time Room Sub Addr Operand Init.
assert(C:code start=guest_table)by exact(evaluate_decls_functions _ guestAst s0 D).
pose proof(path_code _ _ C _ _ Root)as Ce.
pose proof St as(Ev & Cur & Empty & Stack).
pose proof Stack as(b & h & c & fp & top & _ & _ & _ & _ & _ & _ & _ & Top & Fp & Lo & Ord & Hi).
assert(Ord0:scratch_order(w2n ev)(globals en))by(exists fp,top;auto).
assert(Keys:=fun key I=>getter_keeps_frame_key en mid _ key Ce I Run).
split;[unfold active_child in *;rewrite Keys by(now left);exact Ev|split;[rewrite Keys by(right;now left);exact Cur|split]].
- destruct Empty as(w & E);exists w;rewrite Keys by(right;right;now left);exact E.
- apply(placed_stack_from_fields en mid ev Stack).
+ intros a Field;pose proof(proj2(operand_stack_field_offset ev rec a Fr Gap Field))as Above.
assert(Order:scratch_order(w2n a)(globals en))by(exists fp,top;split;[exact Fp|split;[exact Top|lia]]).
refine(returning_getter_high input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns en mid val key a
D U P Nib Sponge Bl Arr Floor Origin Root (fun x At=>getter_witness_order en x _ Ce Order At) _ Run Time Room Sub Addr Operand Init).
exact(N.le_trans _ _ _ (proj1 Fr) Above).
+ destruct(getter_returns_order en mid _ val Ce Ord0 Run)as(fp1 & sp1 & Fp1 & Sp1 & Range).
rewrite Keys in Fp1 by(right;right;right;now left);rewrite Fp in Fp1;injection Fp1 as <-.
exists fp,sp1;split;[rewrite Keys by(right;right;right;now left);exact Fp|auto].
Qed.
End Qz2d90.

Module Qz2d91.
Import Qz5 Qz1a2 Qz46 Qzdb.
Import Base Classical.
Import words.
Import panSem.
Import Ast.
Import Qz9ff Qz9d6 Qz2f0 Qz437 Qz18ed Qz18e7 Qz18be Qz18a4 Qz3 Qz1d Qz17 Qz7e Qz19d Qz2ff Qz162 Qz1822 Qz67b Qzd62 Qzd6b Qzd68.
Open Scope N_scope.

Import SourceSemantics.
Import Qz18d3 Qz18d1 Qz9b7 Qz60f Qz1830 Qz436 Qzf0b Qza15 Qz9e3 Qzd0d Qzd19 Qz1a3 Qz31f Qz45f Qz1 Qz4b Qzd6a.
Import panProps.

Import Qz18d0 Qz22 Qz18bb.
Import finite_map.
Import string.
Import mlstring.
Import Qz18b1 Qz2d7c Qz67e Qz18ad Qz4d0 Qzde9.
Import panLang.
Import Qz4b3 Qz18e6 Qz466 Qz18d4 Qz18c0 Qz51 Qz183 Qz461.
Local Abbreviation getter:=(function_body guestFn_get_account).
Import Qz2d7d Qz18e7.
Local Abbreviation pre_getter:=(function_body guestFn_get_pre_state_account).
Import Qz466 Qz18c0.
Import Qz38f Qz2d7e Qz18ed Qz18e7 Qz2f4 Qz4c1 Qz45b Qz67b Qz183 Qze59 Qze51 Qz6b0 Qz9fd Qzd66 Qzc30 Qzd6c Qz889 Qz6b5 Qzd63 Qz972 Qz973 Qz482 Qz12c7 Qz13bb Qz1da2 Qz6d8 Qz4ac Qz1e3b Qz6d1 Qz2b2.
Import Parameters.
Import Qz2d8d Qz1ec9 Qz2ee.
Import Qz2d8e Qz2d8f Qz1b1c Qz1965 Qzef9 Qzedb Qzd8a Qz50 Qze5.
Import Qz2d90 RegisteredStackPhrase.
Theorem initialized_getter_observation input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns (watch:word 64->Prop) root site:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
input_nibble_order start pl ->w2n sponge_frontier<=w2n pl ->w2n pl<=w2n bs ->w2n pl<=w2n arr+128 ->w2n pl<=floor ->
wrapper_packet_origin start lower root site msg packet ->reached Qz1d.entry_call start root site ->
w2n msg+176<=w2n packet ->(forall a,watch a ->w2n pl<=w2n a /\w2n a+8<=w2n packet) ->
(forall b len,add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first) packet stop b len ->owns b len) ->
(forall a,watch a ->exists b len,owns b len /\contained_word b len a) ->
forall en mid val key ev rec origin,reached root site getter en ->frame_record ev ->w2n rec+104<=w2n ev ->
evaluate(getter,en)=(Some(panSem.Return val),mid) ->lower<=clock mid ->
has_word en(strlit "addr")key ->owned_query 20 owns key ->
let observed:=registered_stack_observation origin ev rec bs pl rows n bo arr tx log buf ws dir floor msg fence first packet(w2n stop-w2n packet)owns watch in
observed en ->observed mid.
Proof.
intros D start U P Nib Sponge Bl Arr Floor O Root Room Bounds Includes Cover en mid val key ev rec origin Site Fr Gap Body Time Addr Query observed (R & St & W).
assert(Origin:wrapper_packet_origin start lower getter en msg packet).
{ destruct O as(x & ls & ret & V & E & Ex & C & N & Hp & Earlier);exists x,ls,ret.
exact(conj V(conj E(conj Ex(conj C(conj N(conj Hp(reached_trans _ _ _ _ _ _ Earlier Site))))))). }
pose proof(reached_trans _ _ _ _ _ _ Root Site)as At.
destruct(returning_code_account_read input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns watch en mid val key
D U P Nib Sponge Bl Arr Floor Origin At Body Time Room Bounds Includes Cover Addr Query R)as(R1 & W1).
pose proof(registered_getter_stack input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns en mid val key ev rec
D U P Nib Sponge Bl Arr Floor Origin At Fr Gap St Body Time Room Includes Addr Query R)as St1.
exact(conj R1(conj St1(fun a A=>eq_trans(W1 a A)(W a A)))).
Qed.
End Qz2d91.

Module Qz2d92.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import Qz1d Qz121a Qzeab Qz504 Qz2f0 Qz1 Qz7e Qz17 Qzc Qz1c5 Qz2a3 Qz46 Qze5 Qzef9 Qz1a3 Qz461 Qz31c Qz62f Qzdb Qz2c9 Qze7d Qz1bf.
Import Qzd8a Qz50 Qz5 Qz3 Qz2ff Qz22 Qz34f Qz1a2.
Open Scope N_scope.
Local Opaque evaluate.
Theorem initialized_preparation_height input ctxt s0 k s child:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1d.entry_call start preparation s ->active_child s child ->
gas_cell s child 16=panSem.Word(n2w 0).
Proof.
intros D start Site Active.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
destruct(preparation_open_field_path start s (proj1 M) Site)as(op & z & msg & ret & Open & Arg & K & Msg & Run & End & Clock).
pose proof(installed_frame_words input ctxt s0 k _ _ op(strlit "cur_cont") D Open ltac:(cbn;auto))as Cur.
destruct(installed_frame_words input ctxt s0 k _ _ op(strlit "ev") D Open ltac:(cbn;auto))as(parent & Ev).
pose proof(installed_frame_words input ctxt s0 k _ _ op(strlit "evm_empty") D Open ltac:(cbn;auto))as Em.
destruct(frame_open_stack_and_output op z parent (n2w 0) msg ret (path_mapped _ _ _ _ M Open) Em Ev Cur K Arg Run)
as(fp & sp & fr & rec & base & _ & _ & _ & Named & _ & _ & _ & _ & _ & _ & Height & _).
unfold active_child in Active;rewrite(f_equal (@globals _ _) End:globals s=globals z),Named in Active.
injection Active as <-;change(gas_cell(state_frame s)fr 16=panSem.Word(n2w 0));now rewrite End.
Qed.
End Qz2d92.

Module RegisteredDispatchFrame.
Import Qz45b.
Import Qz90 Qz125 Qz46.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Parameters.
Import Qz1911 Qz18a4 Qz1912 Qz1bf Qz1c5 Qze5 Qz17 Qzef9 Qz13e8 Qz18f9 Qz18fa Qz13fd Qz13ff Qz18fd Qz4b Qz162 Qzde9 Qz1a3 Qz31f Qzd6b Qzdb Qz50.
Import Qz1916 Qz191a Qz1d Qz7e Qz2ff Qzf0b Qz18a9 Qzd6c Qz13e7.
Open Scope N_scope.
Import Qz191b Qz13e9 Qzed6 Qzdff Qzed7 Qz46 Qz45f Qz51.
Import RegisteredStackPhrase Qzc Qz10 Qzef8 Qz2df Qzf25 Qz4eb Qz1bf Qz1c1 Qz482.
Section RegisteredDispatchFrame.
Context {F:Type}(origin:state 64 F)(ev rec bs pl rows n bo arr tx log buf ws dir:word 64)
(floor:N)(msg fence first packet:word 64)(bytes:N)(owns:word 64->N->Prop)(watch:word 64->Prop).
Local Abbreviation reg s:=(registered_heap s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes).
Local Abbreviation observe:= (registered_stack_observation origin ev rec bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns watch).
Theorem registered_dispatch_frame s t op:
eval s frame_opcode_fetch=Some(ValWord op) ->mapped s ->frame_record ev ->
scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->owns packet bytes ->
w2n msg+176<=w2n packet ->(forall a,watch a ->w2n a+8<=w2n packet) ->
(forall z r,evaluate(dispatcher,dispatch_entry s op)=(r,z) ->finish_or_error r ->observe z) ->
evaluate(frame_dispatch_call,s)=(None,t) ->observe t.
Proof.
intros Fetch M Fr Low Gap Owned Room Before Transfer Call;set(en:=dispatch_entry s op)in *.
destruct(source_work_total statement_steps frame_dispatch_call s)as(k & W).
destruct(frame_call_execution s t op k (proj1 M) Fetch Call W)as(z & j & J & [(rv & Run & -> & _)|(exn & h & Run & Handler & H & _)]).
- eapply registered_stack_frame with (s:=z);[reflexivity|exact(Transfer z _ Run Logic.I)].
- destruct(Transfer z _ Run eq_refl)as(R & (Ez & Cz & Bz & Sz) & Words).
pose proof(mapped_preserved _ en _ _ Run M)as Mz.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in * end.
destruct(caught_handler_body caught t exn (proj1 Mz) eq_refl Handler)as(err & ls & u & v & _ & Arg & Body & End).
set(entry:=set_locals ls(dec_clock caught))in *.
pose proof(exception_stack_placement entry u ev rec err v Mz Bz Ez Fr Cz Gap Sz Arg Body)as Su.
destruct(exception_catalog_footprint entry u ev rec err v Mz Bz Ez Fr Cz Low Gap Arg Body)as(Keys & Wu).
pose proof(proj1 R)as(hp & os & fs & warm & Ptr & Al & Max & _).
change(w2n hp<=scratchStart)in Max.
destruct(evaluate_invariants _ _ _ _ Body)as(Dom & _ & Byte & _).
destruct(registered_catalog_data_words z u hp bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns watch
Mz Ptr Owned Room Before Dom Byte Keys (fun p B=>Wu p ltac:(lia)) R)as(R1 & W1).
eapply registered_stack_frame with (s:=u);[exact End|].
exact(conj R1(conj Su(fun a A=>eq_trans(W1 a A)(Words a A)))).
Qed.
End RegisteredDispatchFrame.
End RegisteredDispatchFrame.

Module Qz2d94.
Import panLang.
Import Qz1 Qz5.
Import Qz3 Qz1919 Qz1a2 Qz45b.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Parameters.
Import Qz1911 Qz18a4 Qz1912 Qz1bf Qz1c5 Qze5 Qz17 Qzef9 Qz13e8 Qz18f9 Qz18fa Qz13fd Qz13ff Qz18fd Qz4b Qz162 Qzde9 Qz1a3 Qz31f Qzd6b Qzdb Qz50.
Import Qz1916 Qz191a Qz1d Qz7e Qz2ff Qzf0b Qz18a9 Qzd6c Qz13e7.
Open Scope N_scope.
Import Qz191b Qz13e9 Qzed6 Qzdff Qzed7 Qz46 Qz45f Qz51.
Import RegisteredStackPhrase Qzc Qz10 Qzef8 Qz2df Qzf25 Qz4eb Qz1bf Qz1c1 Qz482.
Import RegisteredDispatchFrame Qz20cb Qz1401 Qz1cd1 Qzed5 Qz90 Qz7e Qz19d.
Import Ast.
Section RegisteredBalance.
Context {F:Type}(origin:state 64 F)(ev rec bs pl rows n bo arr tx log buf ws dir:word 64)
(floor:N)(msg fence first packet:word 64)(bytes:N)(owns:word 64->N->Prop)(watch:word 64->Prop).
Local Abbreviation reg s:=(registered_heap s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes).
Local Abbreviation observe:= (registered_stack_observation origin ev rec bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns watch).
Theorem registered_balance_dispatch s t current target:
mapped s ->frame_record ev ->scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->owns packet bytes ->
w2n msg+176<=w2n packet ->(forall a,watch a ->w2n a+8<=w2n packet) ->
eval s frame_opcode_fetch=Some(ValWord(n2w 71)) ->
w2n current+40<=scratchStart ->gas_cell s ev 112=Word current ->gas_cell s current 32=Word target ->
(forall x u v,reached frame_dispatch_call s (function_body guestFn_get_account)x ->
has_word x(strlit "addr")target ->observe x ->evaluate(function_body guestFn_get_account,x)=(Some(panSem.Return v),u) ->observe u) ->
observe s ->evaluate(frame_dispatch_call,s)=(None,t) ->observe t.
Proof.
intros M Fr Low Gap Owned Room Before Fetch Fit Ptr Target Getter Live Call.
pose proof(reached_dispatch_entry frame_dispatch_call s s t (n2w 71) (proj1 M) (reached_root _ _) Fetch Call)as At.
set(en:=dispatch_entry s(n2w 71))in *.
eapply registered_dispatch_frame;[exact Fetch|exact M|exact Fr|exact Low|exact Gap|exact Owned|exact Room|exact Before| |exact Call].
intros fin r Run Flow;change(evaluate(dispatcher,en)=(r,fin))in Run.
destruct balance_route as(cost & Route).
pose proof(selected_opcode_reached frame_dispatch_call s en (n2w 71) eq_refl dispatcher cost _ Route At)as Leaf.
eapply(nullary_dispatch_frame en fin (n2w 71) selfbalance_name (function_body guestFn_op_selfbalance) r observe
(registered_stack_frame origin ev rec bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns watch)
(ex_intro _ cost Route) balance_lookup eq_refl M);[|exact Run|exact Flow].
intros last o Tick Body Good.
assert(Look:lookup_code(code en)selfbalance_name (@nil(panSem.v 64))=Some(function_body guestFn_op_selfbalance,(FEMPTY,One)))by(change(code en)with(code s);rewrite(proj1 M);exact balance_lookup).
assert(Inner:reached frame_dispatch_call s(function_body guestFn_op_selfbalance)(set_locals FEMPTY(dec_clock en))).
{ eapply reached_child;[eapply reached_child;[exact Leaf|apply seq_left_run]|].
apply(called_run _ _ _ _ _ _ One);exists [];auto. }
eapply(selfbalance_body_preserves _ _ _ _ ev current target _ observe);[exact Inner|exact M|exact Fr|exact Fit|exact Ptr|exact Target| | | |exact Getter| |exact Body|exact Good].
- intros x (_ & St & _);exact(proj1 St).
- intros x y E;now apply registered_stack_frame.
- intros; eapply registered_stack_phrase;eassumption.
- eapply registered_stack_frame with (s:=s);[reflexivity|exact Live].
Qed.
End RegisteredBalance.
End Qz2d94.

Module Qz2d95.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Parameters.
Import Qz1911 Qz18a4 Qz1912 Qz1bf Qz1c5 Qze5 Qz17 Qzef9 Qz13e8 Qz18f9 Qz18fa Qz13fd Qz13ff Qz18fd Qz4b Qz162 Qzde9 Qz1a3 Qz31f Qzd6b Qzdb Qz50.
Import Qz1916 Qz191a Qz1d Qz7e Qz2ff Qzf0b Qz18a9 Qzd6c Qz13e7.
Open Scope N_scope.
Theorem registered_blob_dispatch {F}(initial a b:state 64 F)bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes
(owns:word 64->N->Prop)(watch:word 64->Prop):
mapped initial ->reached Qz1d.entry_call initial frame_dispatch_call a ->
blob_words_above initial (w2n pl) ->owns (n2w 88)(w2n bs+80-88) ->owns packet bytes ->
w2n pl<=w2n bs ->w2n pl<=floor ->w2n pl<=w2n arr+128 ->
(forall x,watch x ->w2n pl<=w2n x /\w2n x+8<=w2n packet) ->
eval a frame_opcode_fetch=Some(ValWord(n2w 74)) ->driver_stack_placed a ->
evaluate(frame_dispatch_call,a)=(None,b) ->
registered_heap a bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes ->
registered_heap b bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes /\
(forall x,watch x ->memory b x=memory a x) /\driver_stack_placed b.
Proof.
intros M Site Words Prefix Packet Low Floor Arr Watch Fetch (ev & rec & Fr & Small & Gap & Stack) Call Reg.
pose proof(proj1 Reg)as(hp & os & fs & warm & H & Al & Max & BL & TL & MF & Fst & Limit & BG & TG & Block & Tx & Warm & Gr & ND & Bounds).
change(w2n hp<=scratchStart)in Max.
destruct(blob_interval_dispatch initial a b ev rec (w2n pl) M Site Words ltac:(lia) Fetch Fr Small Gap Stack Call)
as(St & Keys & W).
destruct(evaluate_invariants _ _ _ _ Call)as(Dom & _ & Byte & _).
split.
- refine(registered_heap_above a b bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes (w2n pl)
(path_mapped _ _ _ _ M Site) Reg Prefix Low Floor Arr _ Dom Byte W).
intros k I;apply Keys;exact I.
- split;[|exists ev,rec;auto].
intros x X;destruct(Watch x X)as(L & Top);pose proof(Bounds _ _ Packet);apply W;lia.
Qed.
End Qz2d95.

Module Qz2d96.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qz454 Qz1956 Qz1209 Qz195a Qz1912 Qz17 Qzdb Qz50 Qze5 Qz1958.

Open Scope N_scope.

Theorem registered_finish_catch {F}(s t:state 64 F) exn
bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes
(owns:word 64->N->Prop)(watch:word 64->Prop):
mapped s ->owns packet bytes ->w2n msg+176<=w2n packet ->
(forall a,watch a ->w2n a+8<=w2n packet) ->exception_packet_frame s ->
FLOOKUP(locals s)(strlit "err2")=Some exn ->evaluate(child_catch,s)=(None,t) ->
registered_frame_step bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns watch s t.
Proof.
intros M Owned Room Before (ev & rec & Empty & Ev & Cur & Fr & Low & Gap) Err Call.
destruct(finish_catch_body s t exn (proj1 M) Err Call)as(err & ls & u & rv & _ & Arg & Body & End).
destruct(exception_scratch_frame (set_locals ls(dec_clock s))u ev rec err rv M Empty Ev Cur Fr Low Gap Arg Body)as(Keys & Words).
refine(scratch_registered_step child_catch s t None bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns watch M Owned Room Before _ Call).
split.
- intros k In;rewrite(f_equal (@globals 64 F) End:globals t=globals u);exact(Keys k In).
- intros a Bound;rewrite(f_equal (@memory 64 F) End:memory t=memory u);exact(Words a Bound).
Qed.
End Qz2d96.

Module Qz2d97.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1d Qz3 Qz5 Qz17 Qze5 Qz46 Qz2b2 Qzdb Qz9e0 Qz9df Qz9e1 Qzd8a Qz322 Qz2a3 Qz7e Qz19d Qz1a3 Qz9d3 Qz1c6 Qz1c5 Qz2c4 Qzc Qz10 Qzf Qz4ab Qz2e4 Qzd8c Qz94f Qz50 Qz2a0 Qz8c Qz1a2 Qz1.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qzd6b.
Import Qzf00 Qz1bf Qzedd Qzed6 Qze5 Qz46 Qz2ff Qz45a Qz1c2 Qz1c5 Qz457 Qz3c Qzf01 Qz51 Qz90 Qzed7.
Import Parameters.
Import Qz456 Qz455 Qzf3f Qzf3a Qz1a3 Qz454 Qz25f Qz1b Qz44c Qz251 Qz453 Qz2c3 Qzf40 Qz7f.
Import Qz1775 Qzf41 Qz2f5.
Import Qz321 Qz49 Qz34d Qz45b Qz458 Qzfc.
Import Qz18a4 Qz18a9 Qzf0b Qzde9 Qz162 Qz4b Qz9ff.
Import Qz2f0 Qz1969 Qz2020 Qz195b Qz1959 Qz2bf Qz2b7 Qzed4 Qzee1 Qz123d Qz12c7 Qz17b9 Qz1912 Qz195a Qz1958 Qz1957 Qz2ff Qz31f Qz461 Qz45f Qz1965 Qzdf8.

Import Qz1964 Qz1b3a Qz202a Qz202b Qz1960 Qz1709 Qz945.
Import extra.
Import Qz1b3b Qz1b3f.
Local Definition other_names f:=bool_decide(f=strlit "set_retdata") ||bool_decide(f=strlit "state_restore") ||
bool_decide(f=strlit "create_finish") ||bool_decide(f=strlit "rollback_child_access") ||
bool_decide(f=strlit "incorporate_child_on_success").
Local Example other_names_checked:forallb(fun f=>match classify_finish f with finish_other=>other_names f|_=>true end)finish_names=true.
Proof. vm_compute;reflexivity. Qed.
Local Lemma all_other_names f:finish_allow f=true ->classify_finish f=finish_other ->other_names f=true.
Proof.
intros P C;unfold finish_allow in P;apply existsb_exists in P as(g & In & Eq);apply bool_decide_spec in Eq;subst g.
pose proof(proj1(forallb_forall _ _)other_names_checked f In)as Name;change (match classify_finish f with finish_other=>other_names f|_=>true end=true) in Name;now rewrite C in Name.
Qed.
Section ChildEffects.
Context {F:Type}(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(msg fence first packet:word 64)(bytes:N)(owns:word 64->N->Prop)(watch:word 64->Prop).
Local Abbreviation reg s:=(@registered_heap F s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes).

Local Abbreviation step:=(registered_frame_step bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns watch).

Definition restore_steps(root:prog 64)(start:state 64 F) lower :=
forall q args s body ls rt r z,reached root start q s ->calls_here q(strlit "state_restore")args ->
Qz7e.entry_call s(strlit "state_restore")args body ls rt ->
let call:=set_locals ls(dec_clock s)in evaluate(body,call)=(r,z) ->finish_or_error r ->lower<=clock z ->step call z.

Definition live_merge_layout(x call:state 64 F)parent:=
exists child hp,has_word call(strlit "child")child /\w2n child+280<=w2n parent /\heap_ptr_at call hp /\
live_merge_input x call bs tx msg dir hp parent owns watch.
Definition other_finish_site(x call z:state 64 F) f (args:list(exp 64)) lower (r:option(result 64)) :=
if bool_decide(f=strlit "set_retdata") then
reg call ->exists ev,active_child x ev /\frame_record ev /\
(args<>[Var Local(strlit "empty");panLang.Const(n2w 0)] ->
registered_return_buffer bs pl rows n bo arr tx log buf ws dir floor msg packet bytes owns call ev)
else if bool_decide(f=strlit "state_restore") then True
else if bool_decide(f=strlit "create_finish") then reg call ->
(exists child,active_child call child /\frame_record child) /\
(forall ret,r=Some(panSem.Return ret) ->child_deposit_publications call lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns watch)
else if bool_decide(f=strlit "rollback_child_access") then
(~exists child,has_word call(strlit "child")child /\snapshot_covers(memory call)child 168 264 /\snapshot_covers(memory call)child 176 272) ->
reg call ->access_rollback_layout call bs tx dir msg fence first owns watch
else if bool_decide(f=strlit "incorporate_child_on_success") then reg call ->
exists parent,active_child call parent /\frame_record parent /\
(~empty_merge_input call parent ->~live_merge_layout x call parent ->collection_layouts bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns watch call lower)
else True.

Definition child_finish_sites(en:state 64 F) lower :=
(forall site f args x body ls rt r z,finish_allow f=true ->reached Qz34d.finish_body en site x ->calls_here site f args ->
Qz7e.entry_call x f args body ls rt ->let call:=set_locals ls(dec_clock x)in
evaluate(body,call)=(r,z) ->finish_or_error r ->lower<=clock z ->classify_finish f<>finish_free ->
match classify_finish f with finish_other=>other_finish_site x call z f args lower r |_=>reg call ->finish_layout x f args end) /\
(forall de dv x r z,return_store(panLang.Store de dv)=true ->reached Qz34d.finish_body en(panLang.Store de dv)x ->
evaluate(panLang.Store de dv,x)=(r,z) ->launch_flow r ->lower<=clock z ->reg x ->
exists ev,active_child x ev /\frame_record ev).

Theorem registered_child_finish(initial en z:state 64 F) r lower:
mapped initial ->reached Qz1d.entry_call initial Qz34d.finish_body en ->mapped en ->empty_word en ->owns packet bytes ->w2n msg+176<=w2n packet ->
(forall a,watch a ->w2n a+8<=w2n packet) ->restore_steps Qz34d.finish_body en lower ->child_finish_sites en lower ->
evaluate(Qz34d.finish_body,en)=(r,z) ->finish_or_error r ->lower<=clock z ->step en z.
Proof.
intros M0 Root M EmptyAtEntry Owned Room Before Restore (Calls & Stores) Run Flow Cut Init.
set(G:=fun x:state 64 F=>reg x /\forall a,watch a ->memory x a=memory en a).
set(P:=fun x:state 64 F=>exists y,mapped y /\G y /\memory_globals x=memory_globals y /\memaddrs x=memaddrs y /\be x=be y).
assert(Intro:forall x,mapped x ->G x ->P x)by(intros x Mx Gx;exists x;auto).
assert(Move:forall x y,memory_globals y=memory_globals x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y).
{ intros x y A D B (u & Mu & Gu & Ax & Dx & Bx);exists u;exact(conj Mu(conj Gu(conj(eq_trans A Ax)(conj(eq_trans D Dx)(eq_trans B Bx))))). }
assert(Get:forall x,P x ->G x).
{ intros x(y & My & (Ry & W) & E & D & B);injection E as Mem Gl.
pose proof(proj1 Ry)as(h & os & fs & ws0 & Ptr & Al & Max & _).
assert(H:table_heap_frame y x h h).
{ constructor;[exact Ptr|unfold heap_ptr_at;now rewrite Gl|exact Al|exact(conj(N.le_refl _)Max)|now rewrite Gl|now rewrite Gl|exact D|exact B|intros;now rewrite Mem]. }
split;[refine(registered_table_heap_frame y x _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h h My Ry Owned Room H _ _);now rewrite Gl|intros;now rewrite Mem;apply W]. }
assert(Carry:forall x y,mapped y ->step x y ->P x ->P y).
{ intros x y My S Px;destruct(Get x Px)as(Rx & W);destruct(S Rx)as(Ry & Words);apply(Intro y My);split;[exact Ry|intros a A;exact(eq_trans(Words a A)(W a A))]. }
assert(Time:forall p x o y,reached Qz34d.finish_body en p x ->evaluate(p,x)=(o,y) ->lower<=clock y).
{ intros p x o y At E;pose proof(reached_return_time _ _ _ _ At)as T;rewrite Run,E in T;cbn[snd]in T;lia. }
assert(Plan:preserves_phrase Qz34d.finish_body en P Qz34d.finish_body).
{ refine(finish_child_effects Qz34d.finish_body en P M Move _ _ _ _).
- intros x y E;apply(Move x y);[exact(f_equal (@memory_globals F) E)|exact(f_equal (@memaddrs 64 F) E)|exact(f_equal (@be 64 F) E)].
- intros k e K x o y At Px E Out;pose proof(path_mapped _ _ _ _ M At)as Mx.
apply(Carry x y (mapped_preserved _ _ _ _ E Mx));[|exact Px].
refine(scratch_registered_step _ x y o _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Mx Owned Room Before _ E).
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval x e)as[v|];[|injection E as <- <-;contradiction].
destruct(is_valid_value _ _ _ _);injection E as <- <-;[|contradiction].
split;[|reflexivity]. intros key In;cbn[set_global globals set_globals];rewrite FLOOKUP_UPDATE.
destruct(decide(k=key));[subst key|reflexivity]. destruct K as[->| ->];cbn in In;
repeat destruct In as[In|In];try contradiction;injection In as In;discriminate In.
- intros de dv H x o y At Px E Out;pose proof(path_mapped _ _ _ _ M At)as Mx.
apply(Carry x y (mapped_preserved _ _ _ _ E Mx));[|exact Px].
refine(scratch_registered_step _ x y o _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Mx Owned Room Before _ E).
split.
2:{ destruct(Stores de dv x o y H At E Out (Time _ _ _ _ At E)(proj1(Get x Px)))as(ev & Ev & Fr).
destruct(reached_global_word _ _ _ _ _ At EmptyAtEntry)as(empty & Name).
intros a Low;cbn[return_store]in H;destruct(ev_offset de)as[k|]eqn:Off in H;[|discriminate H].
destruct(store_step _ _ _ _ _ E)as[(_ & ->)|(_ & dst & val & m & Dst & Val & Write & ->)];[reflexivity|].
assert(Word:w2n k<280 /\exists w,val=ValWord w).
{ destruct dv;cbn[return_value]in H;try discriminate H.
- apply andb_true_iff in H as[O _];apply N.eqb_eq in O;split;[lia|exact(vw_const _ _ _ Val)].
- destruct v;cbn in H;try discriminate H;apply andb_true_iff in H as[O K];apply N.eqb_eq in O;apply bool_decide_spec in K;subst.
split;[lia|exact(vw_global _ _ _ Name _ Val)]. }
destruct Word as(Offset & w & ->);refine(misses_words_sound _ _ _ _ _ _ _ Write).
rewrite(ev_offset_eval x de k ev dst Off Ev Dst);cbn;split;[apply(scratch_frame_slot_disjoint ev (w2n k) a Fr Offset);lia|exact Logic.I]. }
intros key _;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
repeat match type of E with context[match ?c with _=>_ end]=>destruct c end;injection E as _ <-;reflexivity.
- intros site f args Pick Here x body ls rt o y At Px Enter Body End.
pose proof(entry_reached _ _ _ _ _ _ _ _ _ At Here Enter)as Inside.
apply(Carry (set_locals ls(dec_clock x)) y (mapped_preserved _ _ _ _ Body(path_mapped _ _ _ _ M Inside))).
+ pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof(Calls site f args x body ls rt o y Pick At Here Enter Body End(Time _ _ _ _ Inside Body))as Site.
intros R;assert(Choice:finish_layout x f args \/step (set_locals ls(dec_clock x)) y).
{ destruct(classify_finish f)eqn:Kind.
- left;unfold finish_layout;rewrite Kind;exact Logic.I.
- left;exact(Site ltac:(discriminate) R).
- left;exact(Site ltac:(discriminate) R).
- left;exact(Site ltac:(discriminate) R).
- left;exact(Site ltac:(discriminate) R).
- right;specialize(Site ltac:(discriminate));unfold other_finish_site in Site.
destruct(bool_decide(f=strlit "set_retdata"))eqn:Rd.
2:{ destruct(bool_decide(f=strlit "state_restore"))eqn:Undo.
- apply bool_decide_spec in Undo;subst f.
exact(Restore site args x body ls rt o y At Here Enter Body End (Time _ _ _ _ Inside Body)).
- destruct(bool_decide(f=strlit "create_finish"))eqn:Create.
+ apply bool_decide_spec in Create;subst f.
destruct(Site R)as((child & Active & Placed) & Publish).
assert(B:body=function_body guestFn_create_finish)by(rewrite(ep_entry_body _ _ _ _ _ _ (proj1 Mx) Enter);vm_compute;reflexivity).
subst body;intros AtCall.
exact(registered_child_deposit (set_locals ls(dec_clock x)) lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns watch
y child o Mx Owned Room Before Active Placed Publish Body End (Time _ _ _ _ Inside Body) AtCall).
+ destruct(bool_decide(f=strlit "rollback_child_access"))eqn:UndoAccess.
2:{ destruct(bool_decide(f=strlit "incorporate_child_on_success"))eqn:Success.
2:{ pose proof(all_other_names f Pick Kind)as Name;unfold other_names in Name;rewrite Rd,Undo,Create,UndoAccess,Success in Name;discriminate. }
apply bool_decide_spec in Success;subst f;destruct(Site R)as(parent & Active & Placed & Writes).
destruct(classic(empty_merge_input (set_locals ls(dec_clock x)) parent))as[Empty|Nonempty].
- destruct(quiet_call_finishes_as_return x y (strlit "incorporate_child_on_success") args body ls rt o (proj1 Mx)
ltac:(vm_compute;reflexivity) Enter Body End)as(rv & ->).
assert(B:body=function_body guestFn_incorporate_child_on_success)by(rewrite(ep_entry_body _ _ _ _ _ _ (proj1 Mx) Enter);vm_compute;reflexivity).
subst body;exact(scratch_registered_step _ (set_locals ls(dec_clock x)) y _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Mx Owned Room Before
(proj1(empty_registered_merge (set_locals ls(dec_clock x)) y parent rv Mx Active Placed Empty Body)) Body).
- assert(B:body=function_body guestFn_incorporate_child_on_success)by(rewrite(ep_entry_body _ _ _ _ _ _ (proj1 Mx) Enter);vm_compute;reflexivity).
pose proof(reached_trans _ _ _ _ _ _ Root Inside)as Reach;rewrite B in Reach.
destruct(classic(live_merge_layout x (set_locals ls(dec_clock x)) parent))as[Live|Remaining].
+ destruct Live as(child & hp & Name & Gap & Ptr & Geometry).
destruct(quiet_call_finishes_as_return x y (strlit "incorporate_child_on_success") args body ls rt o (proj1 Mx)
ltac:(vm_compute;reflexivity) Enter Body End)as(rv & ->).
pose proof(reached_success_body initial x site args body ls rt M0 (reached_trans _ _ _ _ _ _ Root At) Here Enter)as Origin.
rewrite B in Origin,Body;intros Present.
destruct(registered_live_merge x (set_locals ls(dec_clock x)) bs tx msg dir hp parent owns watch y child rv
pl rows n bo arr log buf ws floor fence first packet bytes Mx Origin Placed Gap Active Active Name
Ptr Ptr Geometry Present Body)as(Post & Words & Capacity);exact(conj Post Words).
+ exact(registered_success_merge bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns watch
x y args body ls rt o parent lower Mx Owned Room Before Active Placed Enter
(collection_sites_from_layout bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns watch initial _ lower M0 Reach (Writes Nonempty Remaining)) Body End (Time _ _ _ _ Inside Body)). }
apply bool_decide_spec in UndoAccess;subst f.
destruct(quiet_call_finishes_as_return x y (strlit "rollback_child_access") args body ls rt o (proj1 Mx) ltac:(vm_compute;reflexivity) Enter Body End)as(rv & ->).
assert(B:body=function_body guestFn_rollback_child_access)by(rewrite(ep_entry_body _ _ _ _ _ _ (proj1 Mx) Enter);vm_compute;reflexivity).
subst body.
lazymatch type of Site with (~?P0 ->_)=>destruct(classic P0)as[Matched|Different] end.
* destruct Matched as(child & Ch & Ac & St).
exact(scratch_registered_step _ (set_locals ls(dec_clock x)) y _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Mx Owned Room Before
(matched_access_frame (set_locals ls(dec_clock x)) y child rv Mx Ch Ac St Body) Body).
* intros AtCall;exact(registered_access_rollback (set_locals ls(dec_clock x)) bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns watch
y rv Mx (Site Different AtCall) Body AtCall). }
apply bool_decide_spec in Rd;subst f.
destruct(Site R)as(ev & Active & Placed & Reuse).
refine(registered_finish_retdata bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns watch
x y args body ls rt o ev Mx Owned Room Before Active Placed (reached_global_word _ _ _ _ _ At EmptyAtEntry) Enter _ Body End).
intros len cap Arg Cap NZ Fits.
destruct(decide(args=[Var Local(strlit "empty");panLang.Const(n2w 0)]))as[->|Nonliteral].
+ destruct(Qz1417.retdata_arguments x _ body ls rt (proj1 Mx) Enter)as(src & size & Args & _ & N).
cbn[extra.OPT_MMAP]in Args;destruct(eval x (Var Local(strlit "empty")))in Args;[|discriminate].
injection Args as _ E;subst size;change(FLOOKUP ls(strlit "n")=Some(ValWord len))in Arg.
exfalso;apply NZ;unfold ValWord in N,Arg;congruence.
+ exact(registered_buffer_read bs pl rows n bo arr tx log buf ws dir floor msg packet bytes owns
(set_locals ls(dec_clock x)) ev len cap Mx Active Placed (Reuse Nonliteral) Cap NZ Fits). }
destruct Choice as[Layout|Keep];[|exact(Keep R)].
exact(scratch_registered_step body (set_locals ls(dec_clock x)) y o _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Mx Owned Room Before
(laid_out_finish_frame x y f args body ls rt o Mx (reached_global_word _ _ _ _ _ At EmptyAtEntry) Enter Layout Body End) Body R).
+ exact(Move x _ eq_refl eq_refl eq_refl Px). }
apply(Get z);refine(Plan _ _ _ (reached_root _ _)(Intro en M(conj Init(fun _ _=>eq_refl))) Run _).
destruct r as[[]|];cbn in Flow|-*;auto.
Qed.
End ChildEffects.
End Qz2d97.

Module Qz2d98.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qz1956 Qz195a Qz1912 Qz18a9 Qzf0b Qz18a4 Qz1a3 Qz1bf Qz1c5 Qz90 Qzc Qz10 Qzedd Qz2df Qz7e Qz50 Qz51 Qz45b Qze5 Qz17 Qz1d Qz1.
Open Scope N_scope.

Section Dispatch.
Context {F:Type}(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(msg fence first packet:word 64)(bytes:N)(owns:word 64->N->Prop)(watch:word 64->Prop).
Local Abbreviation reg s:=(@registered_heap F s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes).
Local Abbreviation step:=(registered_frame_step bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns watch).
Definition registered_opcode_leaf(s:state 64 F)(byte:word 8) lower:=
let entry:=dispatch_entry s(w2w byte) in
forall steps leaf,dispatch_route(w2w byte)dispatcher=Some(steps,Some leaf) ->
forall res z,evaluate(leaf,entry)=(res,z) ->finish_or_error res ->lower<=clock z ->reg entry ->
reg z /\(forall a,watch a ->memory z a=memory entry a) /\
(forall exn,res=Some(Exception(strlit "EvmErr")exn) ->exception_packet_frame z).

Theorem selected_registered_dispatch(s t:state 64 F)(byte:word 8) lower:
eval s frame_opcode_fetch=Some(ValWord(w2w byte)) ->mapped s ->owns packet bytes ->
w2n msg+176<=w2n packet ->(forall a,watch a ->w2n a+8<=w2n packet) ->
registered_opcode_leaf s byte lower ->evaluate(frame_dispatch_call,s)=(None,t) ->lower<=clock t ->step s t.
Proof.
intros Fetch M Own Room Before Leaf Call Time Reg;set(en:=dispatch_entry s(w2w byte))in *.
assert(In:List.In(N.to_nat(w2n byte))opcode_bytes)by(apply List.in_seq;pose proof(w2n_lt byte);change(dimword 8)with 256 in *;lia).
pose proof checked_dispatch_routes as Check;apply List.forallb_forall with(x:=N.to_nat(w2n byte))in Check;[|exact In].
unfold route_ceiling in Check;rewrite N2Nat.id in Check;change(n2w(w2n byte):word 64)with(w2w byte:word 64)in Check.
destruct(dispatch_route (w2w byte) dispatcher)as[[cost[p|]]|]eqn:R in Check;try discriminate Check.
pose proof(dispatch_route_sound _ _ _ R en (eq_refl:has_word en(strlit "op")(w2w byte)))as(_ & Route & _).
assert(Re:reg en)by exact(registered_message_frame s en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Reg).
destruct(source_work_total statement_steps frame_dispatch_call s)as(k & W).
destruct(frame_call_execution s t (w2w byte) k (proj1 M) Fetch Call W)as(z & j & J & [(rv & Run & -> & _)|(exn & h & Run & Handler & H & _)]).
- fold en in Run;rewrite Route in Run.
destruct(Leaf cost p R _ z Run Logic.I Time Re)as(End & Words & _).
split;[exact(registered_message_frame z (set_locals(locals s)z) _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ eq_refl End)|exact Words].
- fold en in Run;pose proof(mapped_preserved _ en _ _ Run M)as Mz.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in * end.
assert(Cut:lower<=clock z)by(pose proof(evaluate_clock _ _ _ _ Handler)as T;change(clock t<=clock z)in T;lia).
rewrite Route in Run;destruct(Leaf cost p R _ z Run eq_refl Cut Re)as(Rz & Words & Layout).
destruct(Layout exn eq_refl)as(ev & rec & Empty & Ev & Cur & Fr & Low & Gap).
destruct(caught_handler_body caught t exn (proj1 Mz) eq_refl Handler)as(err & ls & u & v & _ & Arg & Body & End).
set(e:=set_locals ls(dec_clock caught))in *.
pose proof(exception_scratch_frame e u ev rec err v Mz Empty Ev Cur Fr Low Gap Arg Body)as Foot.
pose proof(registered_message_frame z e _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Rz)as RegE.
destruct(scratch_registered_step _ e u _ bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns watch Mz Own Room Before Foot Body RegE)as(Ru & Older).
split;[exact(registered_message_frame u t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ End Ru)|].
intros a A;exact(eq_trans(f_equal(fun st=>memory st a)End)(eq_trans(Older a A)(Words a A))).
Qed.
End Dispatch.
End Qz2d98.

Module Qz2d99.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz454 Qz44c Qz455 Qzf3a Qz25f Qz1b Qz1c5 Qz1 Qz2a3 Qz1c2 Qz17 Qz2c3 Qz3 Qz5 Qz251 Qz453 Qzc.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Lemma done_finish_branches {F}(s t:state 64 F):
has_word s(strlit "done")(n2w 1) ->evaluate(frame_finish_select,s)=(None,t) ->
exists ep,evaluate(Qz455.epilogue_call,s)=(None,ep) /\
(evaluate(root_finish,ep)=(None,t) \/ (eval ep kind_test=Some(ValWord(n2w 0)) /\evaluate(child_arm,ep)=(None,t))).
Proof.
intros Done Run;change(evaluate(If finish_condition finish_when_done panLang.Skip,s)=(None,t))in Run.
assert(On:eval s finish_condition=Some(ValWord(n2w 1)))by(cbn[finish_condition frame_finish_select frame_iteration function_body guestFn_run_frames body eval];rewrite Done;reflexivity).
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite On in Run;change(negb(bool_decide(n2w 1=n2w 0:>word 64)))with true in Run;cbn iota in Run;rewrite choose_child_shape in Run.
destruct(seq_done _ _ _ _ Run)as(x & Skip & Tail);rewrite evaluate_eqn in Skip;injection Skip as <-.
destruct(seq_done _ _ _ _ Tail)as(ep & Epi & Choose);exists ep;split;[exact Epi|].
unfold choose_child in Choose;rewrite evaluate_eqn in Choose;cbn[evaluate_body]in Choose.
destruct(eval ep kind_test)as[[[w]| |]|]eqn:Kind;try discriminate Choose.
destruct(bool_decide(w=n2w 0))eqn:Zero;[right;apply bool_decide_spec in Zero;subst w;auto|left;exact Choose].
Qed.
End Qz2d99.

Module Qz2d9a.
Import RegisteredStackPhrase Qz2d94 Qz67e Qzef9.
Import Qz2d95 Qz191a.
Import Qz190c Qz2cd.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1d Qz3 Qz5 Qz17 Qze5 Qz46 Qz2b2 Qzdb Qz9e0 Qz9df Qz9e1 Qzd8a Qz322 Qz2a3 Qz7e Qz19d Qz1a3 Qz9d3 Qz1c6 Qz1c5 Qz2c4 Qzc Qz10 Qzf Qz4ab Qz2e4 Qzd8c Qz94f Qz50 Qz2a0 Qz8c Qz1a2 Qz1.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qzd6b.
Import Qzf00 Qz1bf Qzedd Qzed6 Qze5 Qz46 Qz2ff Qz45a Qz1c2 Qz1c5 Qz457 Qz3c Qzf01 Qz51 Qz90 Qzed7.
Import Parameters.
Import Qz456 Qz455 Qzf3f Qzf3a Qz1a3 Qz454 Qz25f Qz1b Qz44c Qz251 Qz453 Qz2c3 Qzf40 Qz7f.
Import Qz1775 Qzf41 Qz2f5.
Import Qz321 Qz49 Qz34d Qz45b Qz458 Qzfc.
Import Qz18a4 Qz18a9 Qzf0b Qzde9 Qz162 Qz4b Qz9ff.
Import Qz1912 Qz195a Qz2d96 Qz2d97 Qz1956 Qz2d98 Qz1911 Qz191b Qz1985 Qz197d.
Import Qz1a83 Qz195b Qz2f0.
Lemma done_epilogue_site {F}(s:state 64 F):
has_word s(strlit "done")(n2w 1) ->reached frame_finish_select s Qz455.epilogue_call s.
Proof.
intros Done.
assert(On:eval s finish_condition=Some(ValWord(n2w 1)))by(cbn[finish_condition frame_finish_select frame_iteration function_body guestFn_run_frames body eval];rewrite Done;reflexivity).
assert(At:reached frame_finish_select s finish_when_done s).
{ apply(reached_child _ _ _ _ _ _ (reached_root _ _));change(child_run(If finish_condition finish_when_done panLang.Skip)s finish_when_done s);
exact(branch_run _ _ _ _ _ On). }
rewrite choose_child_shape in At.
eapply reached_child;[eapply reached_child;[exact At|apply seq_right_run;rewrite evaluate_eqn;reflexivity]|apply seq_left_run].
Qed.
Import Qz2d99.
Lemma done_finish_branches {F}(s t:state 64 F):
has_word s(strlit "done")(n2w 1) ->evaluate(frame_finish_select,s)=(None,t) ->
exists ep,evaluate(Qz455.epilogue_call,s)=(None,ep) /\
(evaluate(root_finish,ep)=(None,t) \/ (eval ep kind_test=Some(ValWord(n2w 0)) /\evaluate(child_arm,ep)=(None,t))).
Proof. apply Qz2d99.done_finish_branches. Qed.
Section DriverBranches.
Context {F:Type}(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(msg fence first packet:word 64)(bytes:N)(owns:word 64->N->Prop)(watch:word 64->Prop).
Local Abbreviation reg s:=(@registered_heap F s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes).
Local Abbreviation step := (registered_frame_step bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns watch).
Definition driver_finish_writers(s:state 64 F) lower :=
(forall en res z,reached frame_finish_select s Qz34d.finish_body en ->finish_or_error res ->
evaluate(Qz34d.finish_body,en)=(res,z) ->lower<=clock z ->
child_finish_sites bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns watch en lower) /\
(forall h last exn,reached frame_finish_select s child_catch h ->FLOOKUP(locals h)(strlit "err2")=Some exn ->
evaluate(child_catch,h)=(None,last) ->lower<=clock last ->reg h ->finish_exception_layout h).

Definition balance_target_owned(a:state 64 F):=forall ev,active_child a ev ->
exists current target,w2n current+40<=scratchStart /\gas_cell a ev 112=Word current /\
gas_cell a current 32=Word target /\owned_query 20 owns target.
Definition driver_getter_observation(s:state 64 F) lower:=forall en mid val key ev rec origin,
reached driver s (function_body guestFn_get_account) en ->frame_record ev ->w2n rec+104<=w2n ev ->
evaluate(function_body guestFn_get_account,en)=(Some(panSem.Return val),mid) ->lower<=clock mid ->
has_word en(strlit "addr")key ->owned_query 20 owns key ->
let observed:=registered_stack_observation origin ev rec bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns watch in
observed en ->observed mid.

Definition registered_driver_sites(s:state 64 F) lower :=
(forall a b,reached driver s frame_finish_select a ->has_word a(strlit "done")(n2w 1) ->
evaluate(frame_finish_select,a)=(None,b) ->lower<=clock b ->
forall ep,evaluate(Qz455.epilogue_call,a)=(None,ep) ->eval ep kind_test=Some(ValWord(n2w 0)) ->evaluate(child_arm,ep)=(None,b) ->reg a ->driver_stack_placed a ->driver_finish_writers a lower /\
(has_word b(strlit "go")(n2w 0) \/driver_stack_placed b)) /\
(forall a b (op:word 8),reached driver s frame_dispatch_call a ->
eval a frame_opcode_fetch=Some(ValWord(w2w op)) ->
evaluate(frame_dispatch_call,a)=(None,b) ->lower<=clock b ->
~priced_stack_at a op ->w2n op<>74 ->(w2n op=71 ->~balance_target_owned a) ->memory_globals a<>memory_globals s ->(forall ev,active_child a ev ->opcode_pop_prefix(w2w op)<=cell_nat a ev 16 /\
(cell_nat a ev 16=0 ->w2n op=71)) ->reg a ->driver_stack_placed a ->
registered_opcode_leaf bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns watch a op lower /\driver_stack_placed b).

Theorem registered_driver_from_sites(initial s t:state 64 F) rv lower:
mapped initial ->reached Qz1d.entry_call initial driver s ->mapped s ->owns packet bytes ->w2n msg+176<=w2n packet ->
(forall a,watch a ->w2n a+8<=w2n packet) ->evaluate(driver,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->
blob_words_above initial (w2n pl) ->owns(n2w 88)(w2n bs+80-88) ->w2n pl<=w2n bs ->w2n pl<=floor ->w2n pl<=w2n arr+128 ->
(forall a,watch a ->w2n pl<=w2n a) ->driver_getter_observation s lower ->balance_target_owned s ->(forall ev,active_child s ev ->cell_nat s ev 16=0) ->driver_stack_placed s ->restore_steps bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns watch driver s lower ->registered_driver_sites s lower ->step s t.
Proof.
intros M0 Root M Owned Room Before Run Cut Blob Prefix PlLow Floor Arr WatchLow Getter TargetAtStart EmptyAtStart Stack Restore (Finish & Dispatch) Init.
set(G:=fun u:state 64 F=>reg u /\forall a,watch a ->memory u a=memory s a).
assert(Pass:forall x y,step x y ->G x ->G y).
{ intros x y Step (R & W);destruct(Step R)as(End & Move);split;[exact End|intros a A;exact(eq_trans(Move a A)(W a A))]. }
change(G t);apply(placed_catalog_driver_return s t rv lower G);[exact M|exact(conj(conj Init(fun _ _=>eq_refl))Stack)| | | | | |exact Run|exact Cut].
- intros x y E (R & W);split;[exact(registered_message_frame x y _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ E R)|].
intros a A;exact(eq_trans(f_equal(fun z=>memory z a)E)(W a A)).
- intros x (((hp & os & fs & warm & H & Al & Max & _) & _) & _);exists hp;auto.
- intros x y hp At Ex H Keys Words;apply(Pass x y).
exact(registered_catalog_dispatch_words x y hp bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns watch
(path_mapped _ _ _ _ M At) H Owned Room Before Ex Keys Words).
- intros a b At Done E Time (Ga & Sa);pose proof(path_mapped _ _ _ _ M At)as Ma.
assert(Rollback:forall ep,evaluate(Qz455.epilogue_call,a)=(None,ep) ->lower<=clock ep ->step a ep).
{ intros ep Epi TimeEp Ra.
set(Q:=fun y:state 64 F=>reg y /\forall w,watch w ->memory y w=memory a w).
change(Q ep);refine(epilogue_restore_frame a ep Q lower (proj1 Ma) _ _ Epi TimeEp (conj Ra(fun _ _=>eq_refl))).
+ intros x y Same (Rx & W);split;[exact(registered_message_frame x y _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Same Rx)|].
intros w Ww;exact(eq_trans(f_equal(fun st=>memory st w)Same)(W w Ww)).
+ intros q args x body ls rt v z Visit Here Enter call Eval Tz (Rc & W).
pose proof(reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ (done_epilogue_site a Done)Visit))as Hit.
destruct(Restore q args x body ls rt (Some(panSem.Return v)) z Hit Here Enter Eval Logic.I Tz Rc)as(Rz & Words).
split;[exact Rz|intros w Ww;exact(eq_trans(Words w Ww)(W w Ww))]. }
destruct(done_finish_branches a b Done E)as(ep & Epi & [Exit|(Kind & Arm)]).
{ split;[|left;exact(root_finish_clears_go ep b Exit)].
apply(Pass ep b(root_finish_registered bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns watch
ep b (mapped_preserved _ _ _ _ Epi Ma) Owned Room Exit)).
apply(Pass a ep);[apply(Rollback ep Epi);pose proof(evaluate_clock _ _ _ _ Exit);lia|exact Ga]. }
destruct(Finish a b At Done E Time ep Epi Kind Arm (proj1 Ga) Sa)as((Child & Handler) & Next).
assert(EmptyA:empty_word a)by(destruct Sa as(ev & rec & Fr & Low & Gap & Ev & Cur & Empty & _);exact Empty).
assert(Gb:G b).
{ apply(Pass a b);[|exact Ga].
refine(registered_finish_select _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ a b lower Ma Owned Room Done E Time (conj (fun ep0 E0 _ _=>Rollback ep0 E0)(conj _ _))).
- intros en r z Here Flow Body TimeZ.
exact(registered_child_finish bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns watch
initial en z r lower M0 (reached_trans _ _ _ _ _ _ Root(reached_trans _ _ _ _ _ _ At Here)) (path_mapped _ _ _ _ Ma Here) (reached_global_word _ _ _ _ _ Here EmptyA) Owned Room Before (fun q args x body ls rt out fin Hit=>Restore q args x body ls rt out fin (reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ Here Hit))) (Child en r z Here Flow Body TimeZ) Body Flow TimeZ).
-
intros h last exn Here Err Call TimeH Rh.
exact(registered_finish_catch h last exn bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns watch
(path_mapped _ _ _ _ Ma Here) Owned Room Before (finish_exception_packet h (reached_global_word _ _ _ _ _ Here EmptyA)(Handler h last exn Here Err Call TimeH Rh)) Err Call Rh). }
split;[exact Gb|destruct Next as[Stop|Next];[now left|right;exact(conj Gb Next)]].
- intros a b op At Fetch No E Time (Ga & Sa).
destruct(N.eq_dec(w2n op)74)as[Fee|Other].
{ change(eval a frame_opcode_fetch=Some(ValWord(n2w(w2n op))))in Fetch;rewrite Fee in Fetch.
destruct(registered_blob_dispatch initial a b bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns watch
M0 (reached_trans _ _ _ _ _ _ Root At) Blob Prefix Owned PlLow Floor Arr (fun x X=>conj(WatchLow x X)(Before x X))
Fetch Sa E (proj1 Ga))as(Rb & W & Sb).
exact(conj(conj Rb(fun x X=>eq_trans(W x X)(proj2 Ga x X)))Sb). }
destruct(classic(w2n op=71 /\balance_target_owned a))as[(Byte & Identified)|Missing].
{ destruct Sa as(ev & rec & Fr & Small & Gap & St).
destruct(Identified ev(proj1 St))as(current & target & Fit & Link & Field & Query).
change(eval a frame_opcode_fetch=Some(ValWord(n2w(w2n op))))in Fetch;rewrite Byte in Fetch.
destruct(registered_balance_dispatch a ev rec bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns watch
a b current target (path_mapped _ _ _ _ M At) Fr Small Gap Owned Room Before Fetch Fit Link Field
(fun x z v Here Addr Obs Body=>Getter x z v target ev rec a (reached_trans _ _ _ _ _ _ At Here) Fr Gap Body
ltac:(pose proof(reached_return_time _ _ _ _ Here)as T;rewrite E,Body in T;exact(N.le_trans _ _ _ Time T)) Addr Query Obs)
(conj(proj1 Ga)(conj St(fun _ _=>eq_refl))) E)as(Rb & Sb & W).
split;[exact(conj Rb(fun x X=>eq_trans(W x X)(proj2 Ga x X)))|exists ev,rec;auto]. }
assert(Operands:forall ev,active_child a ev ->opcode_pop_prefix(w2w op)<=cell_nat a ev 16 /\(cell_nat a ev 16=0 ->w2n op=71)).
{ intros ev Active;destruct(unpriced_operands a op ev No Active)as(Enough & Empty).
split;[exact Enough|intro Zero;destruct(Empty Zero)as[Same|[Bad|[]]];congruence]. }
assert(Changed:memory_globals a<>memory_globals s).
{ intro Same;pose proof(f_equal snd Same:globals a=globals s)as Gl;pose proof(f_equal fst Same:memory a=memory s)as Mem.
assert(Active:forall ev,active_child a ev ->active_child s ev)by(unfold active_child;now rewrite Gl).
destruct Sa as(ev & rec & Fr & Small & Gap & St).
pose proof(proj1 St)as Ev;apply Missing;split.
- apply(proj2(Operands ev Ev)).
unfold cell_nat,gas_cell;rewrite Mem;exact(EmptyAtStart ev(Active ev Ev)).
- intros frame Ef;destruct(TargetAtStart frame(Active frame Ef))as(current & target & Fit & Link & Field & Q).
exists current,target;unfold gas_cell in *;now rewrite Mem. }
destruct(Dispatch a b op At Fetch E Time No Other ltac:(tauto) Changed Operands (proj1 Ga) Sa)as(Leaf & Sb);split;[|exact Sb].
apply(Pass a b);[|exact Ga].
exact(selected_registered_dispatch bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns watch
a b op lower Fetch (path_mapped _ _ _ _ M At) Owned Room Before Leaf E Time).
Qed.
End DriverBranches.
End Qz2d9a.

Module Qz2d9b.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import Parameters.
Import Qzde9 Qz1793 Qz18a3 Qzf0b Qz1757 Qz1552 Qz13e7 Qz17 Qz5 Qz3 Qzed0 Qz155e Qz155c Qzd8e Qze5 Qz46 Qz2b2 Qz67b.
Open Scope N_scope.

Import Qz18a4 Qz51.
Import Qz1ec6 Qz50 Qz9ff Qz461 Qz31f Qz12c7 Qz7e Qz19d Qz1a3 Qz944 Qz945 Qz1a2 Qz2ff Qz162 Qz4b Qz1.
Import panProps.
Local Abbreviation move:=(function_body guestFn_move_ether).
Local Abbreviation getter:=(function_body guestFn_get_account).
Local Abbreviation commit:=(function_body guestFn_modify_state_commit).
Local Example get_returns:FLOOKUP guest_table(strlit "get_account")=Some([(strlit "addr",panLang.One)],(getter,panLang.One)) /\evm_quiet_fn(strlit "get_account")=true.
Proof. vm_compute;split;reflexivity. Qed.
Local Opaque evaluate guest_table.
Theorem registered_transfer_with_invariant {F}(en t:state 64 F)bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes (watch:word 64->Prop) (Q:state 64 F->Prop) lower ret:
let reg:=fun s=>registered_heap s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes in
(forall u v h top,mapped u ->reg u ->table_heap_frame u v h top ->(forall a,scratchStart<=w2n a ->memory v a=memory u a) ->Q u ->Q v) ->
mapped en ->Q en ->reg en ->owns packet bytes ->w2n msg+176<=w2n packet ->(forall a,watch a ->w2n a+8<=w2n packet) ->
(forall b u v value,(b=getter \/b=commit) ->reached move en b u ->evaluate(b,u)=(Some(panSem.Return value),v) ->
lower<=clock v ->reg u ->Q u ->reg v /\Q v /\forall a,watch a ->memory v a=memory u a) ->
evaluate(move,en)=(Some(panSem.Return ret),t) ->lower<=clock t ->
reg t /\Q t /\forall a,watch a ->memory t a=memory en a.
Proof.
intros reg Preserve M InitialQ Init Owned Room Before Sites Run Cut.
set(P:=fun x:state 64 F=>reg x /\Q x /\forall a,watch a ->memory x a=memory en a).
set(R:=fun x:state 64 F=>exists y,mapped y /\P y /\memory_globals x=memory_globals y /\memaddrs x=memaddrs y /\be x=be y).
assert(Intro:forall x,mapped x ->P x ->R x)by(intros x Mx Px;exists x;auto).
assert(Heap:forall x,R x ->exists hp,heap_ptr_at x hp /\alignment.aligned 3 hp /\w2n hp<=w2n heap_limit).
{ intros x(y & My & ((Group & _) & _) & Data & _);destruct Group as(h & os & fs & ws0 & Ptr & Al & Max & _).
exists h;split;[unfold heap_ptr_at;rewrite(f_equal snd Data:globals x=globals y);exact Ptr|auto]. }
assert(Carry:forall u v hp top,mapped u ->P u ->table_heap_frame u v hp top ->(forall a,scratchStart<=w2n a ->memory v a=memory u a) ->
FLOOKUP(globals v)(strlit "bal_accounts")=FLOOKUP(globals u)(strlit "bal_accounts") ->
FLOOKUP(globals v)(strlit "bal_idx_accts")=FLOOKUP(globals u)(strlit "bal_idx_accts") ->P v).
{ intros u v h top Mu (Ru & Qu & Words) Frame High Names Ix;split;[exact(registered_table_heap_frame u v _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h top Mu Ru Owned Room Frame Names Ix)|].
split;[exact(Preserve u v h top Mu Ru Frame High Qu)|].
pose proof(proj1 Ru)as(h0 & os & fs & warm & Ptr & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Fits).
pose proof(table_heap_before _ _ _ _ Frame)as H;pose proof(eq_trans(eq_sym Ptr)H)as Equal;injection Equal as <-.
intros a A;rewrite(table_older_words _ _ _ _ Frame);[exact(Words a A)|pose proof(Before a A);pose proof(Fits _ _ Owned);lia]. }
assert(Extract:forall x,R x ->P x).
{ intros x(y & My & Py & Data & Dom & Byte).
destruct(Heap y(Intro y My Py))as(h & Ptr & Al & Max).
pose proof(f_equal snd Data:globals x=globals y)as G;pose proof(f_equal fst Data:memory x=memory y)as Mem.
apply(Carry y x h h My Py);[constructor;[exact Ptr|unfold heap_ptr_at;now rewrite G|exact Al|lia|now rewrite G|now rewrite G|exact Dom|exact Byte|intros;now rewrite Mem]|intros a _;now rewrite Mem|now rewrite G|now rewrite G]. }
assert(Same:forall u v,memory_globals v=memory_globals u ->memaddrs v=memaddrs u ->be v=be u ->R u ->R v).
{ intros u v Data Dom Byte(y & My & Py & D & B & E);exists y;exact(conj My(conj Py(conj(eq_trans Data D)(conj(eq_trans Dom B)(eq_trans Byte E))))). }
assert(Act:forall b u v value,(b=getter \/b=commit) ->reached move en b u ->evaluate(b,u)=(Some(panSem.Return value),v) ->R u ->R v).
{ intros b u v value Kind At Ex Ru;destruct(Extract u Ru)as(Reg & Q0 & W).
pose proof(reached_return_time _ _ _ _ At)as T;rewrite Run,Ex in T;cbn[snd]in T.
destruct(Sites b u v value Kind At Ex ltac:(lia) Reg Q0)as(End & Qend & Move).
apply(Intro v (mapped_preserved _ _ _ _ Ex(path_mapped _ _ _ _ M At)));exact(conj End(conj Qend(fun a A=>eq_trans(Move a A)(W a A)))). }
apply(Extract t);refine(returning_transfer_observed en t R ret M (Intro en M(conj Init(conj InitialQ(fun _ _=>eq_refl)))) Same Heap _ _ _ Run).
- intros u v h top Mu Mv Ru Frame High A I;exact(Intro v Mv(Carry u v h top Mu(Extract u Ru)Frame High A I)).
- intros site args Here x body ls rt r y At Rx Enter Body Flow;pose proof(path_code _ _ (proj1 M) _ _ At)as C.
destruct(quiet_call_finishes_as_return x y _ args body ls rt r C(proj2 get_returns)Enter Body Flow)as(value & ->).
pose proof Enter as(vs & _ & L & _);pose proof(mapped_body x _ _ _ _ _ _ _ _ C(proj1 get_returns)L)as ->.
exact(Act getter _ y value (or_introl eq_refl)(entry_reached _ _ _ _ _ _ _ _ _ At Here Enter)Body(Same x (set_locals ls(dec_clock x))eq_refl eq_refl eq_refl Rx)).
- intros u v value At Ru Body;exact(Act commit u v value(or_intror eq_refl)At Body Ru).
Qed.
End Qz2d9b.

Module Qz2d9c.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qzdb Qz3 Qz1 Qz17 Qz2ff Qz2ee Qz1177 Qz51 Qz19d Qz31f Qz7e Qz5.

Import Qz1ec8 Qz1250.
Local Opaque evaluate guest_table.
Local Example prologue_move_decl:
exists amount,FLOOKUP guest_table(strlit "move_ether")=
Some([(strlit "sender",One);(strlit "recipient",One);(strlit "amount",amount)],
(function_body guestFn_move_ether,One)).
Proof. eexists;vm_compute;reflexivity. Qed.


Local Lemma successful_load_domain {F}(s:state 64 F)msg off value:
has_word s(strlit "msg")msg ->eval s(panLang.Load One(increment(strlit "msg")(n2w off)))=Some(ValWord value) ->
memaddrs s(msg+n2w off)%w.
Proof.
intros M E;cbn[eval]in E;rewrite(increment_eval _ _ _ _ M)in E;cbn[ValWord mem_load mem_load_f is_wf_shape]in E.
destruct(classical_dec _);[assumption|discriminate].
Qed.

Theorem returning_transfer_fields {F}(p x:state 64 F)q args body ls rt ev msg from dst:
mapped p ->reached prologue p q x ->calls_here q(strlit "move_ether")args ->
FLOOKUP(globals p)(strlit "ev")=Some(ValWord ev) ->memaddrs p(ev+n2w 112)%w ->gas_cell p ev 112=Word msg ->
gas_cell p msg 16=Word from ->gas_cell p msg 32=Word dst ->
entry_call x(strlit "move_ether")args body ls rt ->
body=function_body guestFn_move_ether /\has_word(set_locals ls(dec_clock x))(strlit "sender")from /\
has_word(set_locals ls(dec_clock x))(strlit "recipient")dst.
Proof.
intros M At Here Ev Dom Link Src Dst Enter.
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof(prologue_move_message p x q _ msg (proj1 M) At Here (prologue_loads_message _ _ _ Ev Dom Link))as Named.
pose proof(prologue_move_operands p x q args (proj1 M) At Here)as Eq;subst args.
destruct prologue_move_decl as(amount & Decl).
destruct(checked_scalar_call_argument x _ _ _ _ _ _ _ _ 0%nat _ _ (proj1 Mx) Enter Decl eq_refl eq_refl)as(w & _ & S & _).
destruct(checked_scalar_call_argument x _ _ _ _ _ _ _ _ 1%nat _ _ (proj1 Mx) Enter Decl eq_refl eq_refl)as(w' & _ & T & _).
assert(D:memaddrs p=memaddrs x)by(now rewrite(proj2 M),(proj2 Mx)).
destruct(prologue_transfer_addresses p x q _ body ls rt ev msg from dst M At Here Ev Dom Link
ltac:(rewrite D;exact(successful_load_domain x msg 16 w Named S)) Src
ltac:(rewrite D;exact(successful_load_domain x msg 32 w' Named T)) Dst Enter)as(B & _ & H).
exact(conj B H).
Qed.
End Qz2d9c.

Module Qz2d9d.
Import Qz5.
Import Base Classical.
Import words.
Import panSem.
Import Ast.
Import Qz2d7b Qz9ff Qz9d6 Qz2f0 Qz437 Qz18ed Qz18e7 Qz18f7 Qz18be Qz18a4 Qz3 Qz1d Qz17 Qz7e Qz19d Qz2ff Qz162 Qz1822 Qz67b Qzd62 Qzd6b Qzd68.
Open Scope N_scope.

Import SourceSemantics.
Import Qz18d3 Qz18d1 Qz9b7 Qz60f Qz1830 Qz436 Qzf0b Qza15 Qz9e3 Qzd0d Qzd19 Qz1a3 Qz31f Qz45f Qz1 Qz4b Qzd6a.
Import panProps.

Import Qz18d0 Qz22 Qz18bb.
Import finite_map.
Import string.
Import mlstring.
Import Qzd63 Qz18b1 Qz18ef Qz67e Qz18ad Qz4d0 Qzde9.
Import panLang.
Import Qz4b3 Qz18e6 Qz18d4 Qz18c0 Qz466 Qz461.
Import Qz18ee Qz18f3 Qz18af Qz9fd Qz9f7.
Local Opaque evaluate guest_table guestAst.
Lemma regular_rows_older {F}(s t:state 64 F)bs tx msg fence first owns h:
runtime_tables_owning s bs tx msg fence first owns ->owns(n2w 88)(w2n bs+80-88) ->heap_ptr_at s h ->
commit_rows s tx fence ->memaddrs t=memaddrs s ->be t=be s ->FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts") ->
(forall a,w2n bs<=w2n a ->w2n a+8<=w2n h ->memory t a=memory s a) ->
storage_before t tx fence /\creation_account_row t tx h.
Proof.
intros R Low Ptr (Storage & bound & Hb & Acct) Dom Byte Ts Keep.
pose proof R as(h0 & os & fs & ws & H & _ & _ & Bt & Tf & Fm & Mf & First & _).
unfold heap_ptr_at in Ptr,H,Hb;rewrite Ptr in H,Hb;injection H as <-;injection Hb as <-.
split.
- refine(carried_storage_before s t tx fence Storage Dom Ts _);intros;apply Keep;lia.
- exact(carried_account_at s t bs tx msg fence first owns h R Low ltac:(lia) Acct Dom Byte Keep).
Qed.

Lemma raise_account_row {F}(s:state 64 F)tx h top:
creation_account_row s tx h ->w2n h<=w2n top ->creation_account_row s tx top.
Proof.
intros(r & Slot & L & Wd & Wide & Live) Le;exists r;split;[exact Slot|split;[exact L|split;[exact Wd|split;[exact Wide|]]]].
exact(table_contents_frame s s h top _ _ _ (table_lanes r) _ Live Le Wd eq_refl eq_refl eq_refl(fun _ _ _ _ _=>eq_refl)).
Qed.

Lemma commit_rows_heap_frame {F}(s z:state 64 F)bs tx msg fence first owns h top:
runtime_tables_owning s bs tx msg fence first owns ->owns(n2w 88)(w2n bs+80-88) ->
table_heap_frame s z h top ->commit_rows s tx fence ->commit_rows z tx fence.
Proof.
intros R Protect Frame Q.
destruct(regular_rows_older s z bs tx msg fence first owns h R Protect (table_heap_before _ _ _ _ Frame) Q
(table_memory_domain _ _ _ _ Frame)(table_byte_order _ _ _ _ Frame)(table_transaction_pointer _ _ _ _ Frame)
(fun a _ H=>table_older_words _ _ _ _ Frame a H))as(Storage0 & Acct).
split;[exact Storage0|exists top;split;[exact(table_heap_after _ _ _ _ Frame)|exact(raise_account_row z tx h top Acct (proj1(table_heap_span _ _ _ _ Frame)))] ].
Qed.

Theorem regular_account_read (body:prog 64) input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns watch en mid val:
creation_read_root body ->invariant_check pure_statement(phrase_tree_check account_witness_site deployable_leaf 7)body=true ->
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let registered:=fun s=>registered_heap s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet) in
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
input_nibble_order start pl ->w2n sponge_frontier<=w2n pl ->w2n pl<=w2n bs ->
wrapper_packet_origin start lower body en msg packet ->reached Qz1d.entry_call start body en ->
evaluate(body,en)=(Some(panSem.Return val),mid) ->lower<=clock mid ->
w2n msg+176<=w2n packet ->(forall a,watch a ->w2n a+8<=w2n packet) ->
(forall b len,add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first) packet stop b len ->owns b len) ->
(exists key,has_word en(strlit "addr")key /\owned_query 20 owns key) ->
read_updates_at en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet(w2n stop-w2n packet) owns watch body ->
registered en ->commit_rows en tx fence ->
commit_rows mid tx fence /\registered mid /\forall a,watch a ->memory mid a=memory en a.
Proof.
intros Source Checked D start registered U P Nib Sponge Pl Root At Run Cut Room Before Sub Key Updates Init Storage.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M At)as Me.
assert(Protect:owns(n2w 88)(w2n bs+80-88)).
{ apply Sub;left;left;left;unfold withdrawal_block_regions;right;right;right;right;right;auto. }
refine(read_observed en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet
(w2n stop-w2n packet) owns watch Room (Sub _ _ (or_intror(conj eq_refl eq_refl))) Before
body Checked (fun s=>commit_rows s tx fence) mid val _ _ _ Me Run Cut Updates Init Storage).
- intros s z h top Reg Frame Q.
exact(commit_rows_heap_frame s z bs tx msg fence first owns h top (proj1 Reg) Protect Frame Q).
- intros site f args x child ls rt r z -> Visit Here Enter call Ev Flow Cut0 R (S & h & Ptr & A).
destruct(creation_read_setter_rows body en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns h Source Me Sub Key site args x child ls rt r z Visit Here Enter Ev Flow Cut0 R (conj S A))as(Sz & Az).
pose proof(proj1(proj1 Updates site _ args x child ls rt r z eq_refl Visit Here Enter Ev Flow Cut0 R))as Rz.
pose proof(proj1 Rz)as(top & _ & _ & _ & H & _).
split;[exact Sz|exists top;exact(conj H(account_row_at_heap z bs tx msg fence first owns h top (proj1 Rz) H Az))].
- intros child x z v Kind To Ev End Reg Q.
destruct(proj2 Updates child x z v Kind To Ev End Reg)as(Rz & _).
pose proof(proj1 Reg)as(h & os & fs & ws0 & Ptr & _ & Max & TxLo & _ & Fm & Ff & Fh & _ & Ts & _).
pose proof(proj1 Rz)as(h0 & os0 & fs0 & ws1 & Top & _ & _ & _ & _ & _ & _ & _ & _ & TsZ & _).
pose proof(reached_trans _ _ _ _ _ _ At To)as Visit.
destruct(wrapper_path_nibble input ctxt s0 k lower body en msg packet child x pl D Root To Nib)as(nib & Bound & Gap).
pose proof(path_code _ _ (proj1 M) _ _ Visit)as Code.
enough(Pair:storage_before z tx fence /\creation_account_row z tx h).
{ split;[exact(proj1 Pair)|exists h0;exact(conj Top(account_row_at_heap z bs tx msg fence first owns h h0 (proj1 Rz) Top(proj2 Pair)))]. }
refine(regular_rows_older x z bs tx msg fence first owns h (proj1 Reg) Protect Ptr Q (proj1(evaluate_invariants _ _ _ _ Ev))(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Ev))))(eq_trans TsZ(eq_sym Ts)) _).
intros a L H;destruct Kind as[->| ->].
+ apply(witness_word_kept x z a v Code);[|exact Ev].
apply(initialized_witness_word input ctxt s0 k x z h nib a lower v D Visit Ptr Max ltac:(lia) Bound);try assumption;lia.
+ apply(witness_word_kept_sr x z a v Code);[|exact Ev].
apply(initialized_witness_word_sr input ctxt s0 k x z h nib a lower v D Visit Ptr Max ltac:(lia) Bound);try assumption;lia.
Qed.
End Qz2d9d.

Module Qz2d9e.
Import Qzd63.
Import Base Classical.
Import words.
Import panSem.
Import Ast.
Import Qz9ff Qz9d6 Qz2f0 Qz437 Qz18ed Qz18e7 Qz18be Qz18a4 Qz3 Qz1d Qz17 Qz7e Qz19d Qz2ff Qz162 Qz1822 Qz67b Qzd62 Qzd6b Qzd68.
Open Scope N_scope.

Import SourceSemantics Parameters.
Import Qz18d3 Qz18d1 Qz9b7 Qz60f Qz1830 Qz436 Qzf0b Qza15 Qz9e3 Qzd0d Qzd19 Qz1a3 Qz31f Qz45f Qz1 Qz4b Qzd6a.
Import panProps.

Import Qz18d0 Qz22 Qz18bb.
Import finite_map.
Import string.
Import mlstring.
Import Qz18b1 Qz2d7c Qz67e Qz18ad Qz4d0 Qzde9.
Import panLang.
Import Qz4b3 Qz18e6 Qz466 Qz18d4 Qz18c0 Qz51 Qz183 Qz461.
Local Abbreviation getter:=(function_body guestFn_get_account).
Import Qz2d7d Qz18e7.
Import Qz2d9d Qz1e72 Qz18f3 Qz2d7e Qz2d9b Qz2c97 Qz2d87 Qz1ec3 Qz18f4 Qz1eb8 Qz18f8 Qzd57 Qz9ec Qzdb Qz1a64 Qzdf9 Qz5.
Local Abbreviation move:=(function_body guestFn_move_ether).
Local Abbreviation commit:=(function_body guestFn_modify_state_commit).
Local Abbreviation clear_storage:=(function_body guestFn_destroy_storage).
Local Opaque evaluate guest_table guestAst.
Theorem initialized_regular_transfer_cells input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns (watch:word64->Prop) (high:word64->Prop) en t ret sender recipient:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let base:=add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
let reg:=fun s=>registered_heap s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet) in
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
input_nibble_order start pl ->w2n sponge_frontier<=w2n pl ->w2n pl<=w2n bs ->w2n pl<=w2n arr+128 ->w2n pl<=floor ->
wrapper_packet_origin start lower move en msg packet ->reached Qz1d.entry_call start move en ->
w2n msg+176<=w2n packet ->(forall a,watch a ->w2n pl<=w2n a /\w2n a+8<=w2n packet) ->
(forall b len,base b len ->owns b len) ->(forall a,watch a ->exists b len,owns b len /\contained_word b len a) ->
has_word en(strlit "sender")sender ->has_word en(strlit "recipient")recipient ->owned_query 20 owns sender ->owned_query 20 owns recipient ->
(forall a,watch a ->~(w2n log<=w2n a<w2n log+journal_bytes)) ->
creation_journal_names en log ->creation_journal_bounds bs tx log bo arr floor ->
(forall a,high a ->scratchStart<=w2n a) ->
(forall u v value key,reached move en getter u ->wrapper_packet_origin start lower getter u msg packet ->
has_word u(strlit "addr")key ->owned_query 20 owns key ->reg u ->evaluate(getter,u)=(Some(panSem.Return value),v) ->lower<=clock v ->
forall a,high a ->memory v a=memory u a) ->
commit_rows en tx fence ->reg en ->evaluate(move,en)=(Some(panSem.Return ret),t) ->lower<=clock t ->
reg t /\(commit_rows t tx fence /\forall a,high a ->memory t a=memory en a) /\forall a,watch a ->memory t a=memory en a.
Proof.
intros D start base reg U P Nib Sponge Bl Arr Floor Origin Root Room Range Sub Covered Sender Recipient QS QR Away Names Geo High ReadHigh InitialRows Init Run Cut.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qz22.declaration_domain guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M Root)as Me.
assert(Globals:forall b u,reached move en b u ->forall key,List.In key transfer_table_bindings ->FLOOKUP(globals u)key=FLOOKUP(globals en)key).
{ intros b u At;exact(transfer_table_bindings_at_reached en u move b (or_intror(or_intror eq_refl))(proj1 Me)At). }
assert(J:forall b u,reached move en b u ->creation_journal_names u log).
{ intros b u At;destruct Names as(A & B);split;rewrite(Globals b u At);try assumption;cbn[transfer_table_bindings List.map List.In];tauto. }
assert(Protect:owns(n2w 88)(w2n bs+80-88))by(apply Sub;left;left;left;unfold withdrawal_block_regions;right;right;right;right;right;auto).
refine(registered_transfer_with_invariant en t bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet _ watch (fun s=>commit_rows s tx fence /\forall a,high a ->memory s a=memory en a) lower ret
ltac:(intros s z h top _ R Frame Upper (C & W);split;[exact(commit_rows_heap_frame s z bs tx msg fence first owns h top (proj1 R) Protect Frame C)|intros a A;exact(eq_trans(Upper a(High a A))(W a A))])
Me (conj InitialRows(fun _ _=>eq_refl)) Init (Sub _ _ (or_intror(conj eq_refl eq_refl))) Room (fun a W=>proj2(Range a W)) _ Run Cut).
intros b u v value [->| ->] At Body Time Reg (Rows & Held).
- assert(O:wrapper_packet_origin start lower getter u msg packet).
{ destruct Origin as(o & ls & ret0 & V & E & Ex & C & N & Hp & Earlier);exists o,ls,ret0.
exact(conj V(conj E(conj Ex(conj C(conj N(conj Hp(reached_trans _ _ _ _ _ _ Earlier At))))))). }
assert(Key:exists key,has_word u(strlit "addr")key /\owned_query 20 owns key).
{ destruct(transfer_getter_address en u sender recipient (proj1 Me)At Sender Recipient)as[A|A];[exists sender|exists recipient];auto. }
destruct Key as(key & Addr & Operand).
pose proof(registered_account_read_updates getter (or_introl eq_refl) input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns watch u v value key D U P Nib Sponge Bl Arr Floor O (reached_trans _ _ _ _ _ _ Root At) Body Time Room Range Sub Covered Addr Operand)as Updates.
destruct(regular_account_read getter input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns watch u v value
(or_intror(or_introl eq_refl)) nonce_getter_checked D U P Nib Sponge Bl O (reached_trans _ _ _ _ _ _ Root At) Body Time Room
(fun a W=>proj2(Range a W)) Sub (ex_intro _ key(conj Addr Operand)) Updates Reg Rows)as(Next & End & W).
exact(conj End(conj(conj Next(fun a A=>eq_trans(ReadHigh u v value key At O Addr Operand Reg Body Time a A)(Held a A)))W)).
- assert(Key:exists key,has_word u(strlit "addr")key /\owned_query 20 owns key).
{ destruct(transfer_commit_reads_its_address en u sender recipient(proj1 Me)Sender Recipient At)as[A|A];[exists sender|exists recipient];auto. }
destruct Key as(key & Addr & Operand);destruct Geo as(BL & LB & BA & AT & AF);destruct(J _ u At)as(Ju & Cap).
set(keep:=fun a=>watch a \/high a).
assert(Below:w2n tx<=scratchStart).
{ pose proof(proj1 Reg)as(h & os & fs & ws0 & Ptr & _ & Max & Bt & Tf & Fm & Mf & End & _).
change(w2n h<=scratchStart)in Max;lia. }
destruct(registered_regular_commit_cells u v bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns keep key value
(path_mapped _ _ _ _ Me At) Addr Operand Sub Room
(fun a K=>match K with or_introl A=>or_intror(Covered a A)|or_intror A=>or_introl(High a A)end)
ltac:(intros a [W|A];[exact(Away a W)|pose proof(High a A);lia]) BL ltac:(lia) ltac:(lia) ltac:(lia) Ju Cap Reg Rows Body)as(Next & End & W).
exact(conj End(conj(conj Next(fun a A=>eq_trans(W a(or_intror A))(Held a A)))(fun a A=>W a(or_introl A)))).
Qed.
End Qz2d9e.

Module Qz2d9f.
Import Base.
Import words.
Import string.
Import Parameters.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qz441 Qz2b9 Qz3 Qz2f4 Qz46b Qz320 Qz432 Qz431 Qz43a Qz17 Qz2a3 Qz43c Qz60f Qz62f Qz50 Qz51 Qz19d Qz31f Qz7e Qz34f Qz322 Qz5f2 Qz5 Qz1d Qz434 Qz5f.

Open Scope N_scope.

Local Abbreviation start_body := (function_body guestFn_frame_start).
Local Definition startup_name (f:funname) := bool_decide(f=strlit "frame_start").
Local Definition startup_body_mark (p:prog 64) :=
match p with Dec k _ _ (Dec d _ _ (Seq(Call _ f _) _)) =>
bool_decide(k=strlit "err")&&bool_decide(d=strlit "done")&&bool_decide(f=strlit "frame_prologue")
| _=>false end.
Local Definition startup_call_mark p := discard_named(strlit "frame_start")p.
Definition child_start_tail_mark (p:prog 64) :=
match p with
| Seq a (panLang.Return(Const w))=>discard_named(strlit "frame_start")a && bool_decide(w=n2w 0)
| _=>false end.
Local Definition startup_tail_mark p := at_start_tail p || child_start_tail_mark p.

Local Example startup_origins_checked:
origins_checked startup_body_mark no_origin startup_name /\
origins_checked startup_call_mark startup_tail_mark no_origin /\
excludes_site(disallowed_parent startup_body_mark no_origin)(fun _=>true)Qz1d.entry_call=true /\
excludes_site(disallowed_parent startup_call_mark startup_tail_mark)(fun _=>true)Qz1d.entry_call=true /\
startup_body_mark Qz1d.entry_call=false /\startup_call_mark Qz1d.entry_call=false.
Proof. vm_compute;repeat split;reflexivity. Qed.

Local Definition invokes_startup (p:prog 64) :=
match p with Call _ f _ | DecCall _ _ f _ _ =>startup_name f |_=>false end.

Local Example only_startup_call:
List.forallb startup_call_mark(guest_sites invokes_startup Qz1d.entry_call)=true.
Proof. vm_compute;reflexivity. Qed.

Local Example startup_body_checked:startup_body_mark start_body=true.
Proof. reflexivity. Qed.

Local Lemma child_start_tail_exact p:
child_start_tail_mark p=true ->p=Qz2b9.start_frame_call.
Proof.
unfold child_start_tail_mark;intro Mark.
repeat match type of Mark with context[match ?q with _=>_ end]=>destruct q;try discriminate Mark end.
apply andb_true_iff in Mark as(Call & Zero).
apply discard_named_exact in Call;apply bool_decide_spec in Zero.
subst;reflexivity.
Qed.

Local Opaque guest_table evaluate.

Theorem frame_start_caller_tail {F}(start entry:state 64 F):
code start=guest_table ->reached Qz1d.entry_call start start_body entry ->
exists caller, state_frame entry=state_frame caller /\
(reached Qz1d.entry_call start process_launch_tail caller \/
reached Qz1d.entry_call start Qz2b9.start_frame_call caller).
Proof.
intros Code Visit.
destruct startup_origins_checked as((D0 & P0) & (D1 & P1) & E0 & E1 & Off0 & Off1).
destruct(reached_incoming _ _ _ D0 P0 _ _ _ _ Code E0 Off0 Visit
startup_body_checked)as(p & s & At & Edge & [Impossible|(f & args & ls & rt & Name & Call & Enter & ->)]);
[discriminate Impossible|].
apply bool_decide_spec in Name;subst f.
assert(Mark:invokes_startup p=true).
{ destruct p;cbn[calls_here]in Call;try contradiction;destruct Call as[-> _];reflexivity. }
pose proof(reached_selected invokes_startup _ _ _ _ Code At Mark)as Member.
pose proof(proj1(List.forallb_forall _ _)only_startup_call _ Member)as Exact.
apply discard_named_exact in Exact.
change(p=start_call)in Exact;subst p.
destruct(reached_incoming _ _ _ D1 P1 _ _ _ _ Code E1 Off1 At
eq_refl)as(parent & pre & Path & InTail & [Tail|(g & a & l & r & Bad & _)]);[|discriminate Bad].
unfold startup_tail_mark in Tail;apply orb_true_iff in Tail as[Root|Child].
- apply start_tail_exact in Root;subst parent.
exists s;split;[reflexivity|left].
change(child_run(Seq start_call driver_tail)pre start_call s)in InTail.
inversion InTail;subst;exact Path.
- apply child_start_tail_exact in Child;subst parent.
exists s;split;[reflexivity|right].
unfold Qz2b9.start_frame_call in InTail.
inversion InTail;subst;exact Path.
Qed.

Local Example startup_arena_observed:
forallb(excluded_entry startup_body_mark arena_family)(functions guestAst)=true /\
forallb(excluded_entry startup_body_mark init_only)(functions guestAst)=true /\
excludes_site startup_body_mark init_only first_initializer=true.
Proof. vm_compute;repeat split;reflexivity. Qed.

Theorem reached_frame_start_arenas {F}(start entry:state 64 F) lower:
mapped start ->base_addr start=n2w sourceBase ->
unpaired_releases_from Qz1d.entry_call start lower ->
saved_pair_words Qz1d.entry_call start lower ->
reached Qz1d.entry_call start start_body entry ->lower<=clock entry ->guest_arenas entry.
Proof.
intros Map Base Standalone Saved Visit Low.
destruct startup_arena_observed as(A & I & M).
exact(paired_source_arena startup_body_mark start entry start_body lower
A I eq_refl eq_refl M ltac:(intros tag;destruct tag;reflexivity) ltac:(intros;reflexivity)
Map Base Standalone Saved startup_body_checked Visit Low).
Qed.
End Qz2d9f.

Module Qz2da0.
Import Base.
Import list.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qz3 Qz2f5 Qz1247 Qz1698 Qz942 Qz19d Qz31f Qz7e Qz1a3 Qz5 Qz100d Qz1d.

Open Scope N_scope.

Local Definition mentions mark p:=List.existsb mark(Qz1247.callees p).






Local Opaque guest_table.






Local Definition prologue_name:=strlit "frame_prologue".
Local Definition dispatch_name:=strlit "run_precompile".
Local Definition named (k f:funname):=bool_decide(f=k).
End Qz2da0.

Module Qz2da1.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters SourceSemantics.
Import Qz9af Qz2c8 Qz198 Qz2b9 Qz3 Qz2f5 Qz4ac Qz437 Qze5 Qz2d9f Qz248 Qz22 Qz31c Qz1698 Qz511 Qz4be Qz17 Qz6d1 Qz25b Qz60f Qz33c Qz2da0 Qz19d Qz63b Qz31f Qz7e Qz50 Qz51 Qz885 Qz1a3 Qz34f Qz322 Qz5 Qz1d Qz13b2 Qz1a2 Qz8c Qz2b7 Qz5f Qz342 Qzef4 Qzeea.

Open Scope N_scope.

Local Abbreviation child_body := (function_body guestFn_start_child).
Local Definition child_start_edges :=
[declaration_tail]++List.repeat seq_second 6++[binding_tail]++List.repeat seq_second 8.

Local Example child_start_route_checked:
unique_route child_start_edges child_start_tail_mark child_body Qz2b9.start_frame_call /\
spine_check child_start_edges child_start_tail_mark frame_start_mark child_body=true.
Proof. vm_compute;repeat split;reflexivity. Qed.

Local Definition child_preparation := before_mark frame_start_mark after_open.
Local Definition child_prep_callee(f:funname):=bool_decide(f=strlit "state_snapshot").

Local Definition order_keys:=List.map strlit["cur_cont";"frame_mem_ptr";"scratch_ptr"].

Local Example child_prep_keeps_order_keys:
List.forallb (fun k=>List.forallb(entry_ok k child_prep_callee)(functions guestAst) &&
keeps_key k child_prep_callee child_preparation) order_keys=true.
Proof. vm_compute;reflexivity. Qed.

Local Opaque evaluate guest_table.

Local Lemma child_setup_globals {F}(en caller:state 64 F):
code en=guest_table ->resume_path caller after_open en ->
forall key,List.In key order_keys ->FLOOKUP(globals caller)key=FLOOKUP(globals en)key.
Proof.
intros Code Path key Member.
destruct(before_mark_state _ _ _ _ _ Path)as(finish & Run & Same).
pose proof(proj1(List.forallb_forall _ _)child_prep_keeps_order_keys key Member)as C.
apply andb_true_iff in C as(Table & Kept).
rewrite <-(f_equal snd Same:globals finish=globals caller).
exact(run_keeps_key key child_prep_callee Table (child_preparation,en)Code Kept _ _ Run).
Qed.

Local Lemma reached_child_start_record_order {F}(start caller:state 64 F):
code start=guest_table ->
reached Qz1d.entry_call start Qz2b9.start_frame_call caller ->
ordered_record_globals(globals caller).
Proof.
intros Code At.
destruct child_start_route_checked as(Route & Stops).
destruct(recover_route _ _ _ _ _ _ Route Code At)as(en & Origin & Follow).
pose proof(path_code _ _ Code _ _ Origin)as Ce.
pose proof(lexical_prefix _ _ _ _ _ _ _ Route Stops Ce Follow)as Path.
change(resume_path caller (Dec(strlit "csnap")One(Const(n2w 0))
(Seq child_prelude child_after_prelude))en)in Path.
pose proof(word_path_decl frame_start_mark frame_start_leaf caller en (strlit "csnap")One(Const(n2w 0))
(Seq child_prelude child_after_prelude)(n2w 0)eq_refl eq_refl Path)as Enter.
destruct(follow_sequence frame_start_mark frame_start_leaf caller _ child_prelude child_after_prelude
eq_refl Enter)as(checked & Prefix & Rest).
destruct(follow_sequence frame_start_mark frame_start_leaf caller checked child_depth_check _
eq_refl Rest)as(guarded & Guard & Tail).
pose proof(skip_resume_path caller guarded _ Tail)as Before.
destruct(follow_sequence frame_start_mark frame_start_leaf caller guarded open_child_call after_open
eq_refl Before)as(setup & Open & After).
assert(Cguard:code guarded=guest_table).
{ rewrite(evaluate_code_invariant _ _ _ _ Guard),(evaluate_code_invariant _ _ _ _ Prefix);exact Ce. }
destruct(ordinary_call_exit _ _ guarded setup None Open Logic.I)
as(vs & body & ls & rt & value & out & Args & Lookup & Run & _ & ->).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ Cguard frame_open_lookup Lookup)as ->.
pose proof(frame_open_record_order (set_locals ls(dec_clock guarded))out value Cguard Run)as(_ & rec & Current & Order).
set(z:=set_locals(locals guarded)out)in *.
assert(Cz:code z=guest_table)by exact(eq_trans(evaluate_code_invariant _ _ _ _ Run)Cguard).
pose proof(child_setup_globals z caller Cz After)as K.
exists rec;split.
- rewrite K;[exact Current|left;reflexivity].
- destruct Order as(fp & sp & Fp & Sp & Le).
exists fp,sp;split;[rewrite K;[exact Fp|right;left;reflexivity]|split].
+ rewrite K;[exact Sp|right;right;left;reflexivity].
+ exact Le.
Qed.







Local Transparent guest_table.
End Qz2da1.

Module Qz2da2.
Import Qz1aea.
Import Qz31f Qz2ff.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz1b30 Qz1b36 Qz13ae Qz1b33 Qz2ee Qz1d Qz19d Qz7e Qz100d Qz1738 Qz46b Qzd8b Qz2f5 Qz1a3 Qz1250 Qz17 Qz3 Qz5 Qze5.
Open Scope N_scope.
Local Abbreviation emitter:=(function_body guestFn_emit_transfer_log).

Import Qz1b40 Qz82e Qz1b60 Qz1057 Qz464 Qz123 Qz51 Qz123d Qz63 Qz50 Qz8c Qz2a0 Qz18a Qzc Qz10 Qz1961 Qzd8a Qz13ae Qz1b61 Qz2f4 Qz5dc Qz5da Qz31a Qz316 Qz5dd Qz12c9 Qz78e Qz40a Qz1b2c Qz1b62.
Local Definition tail_test(p:prog 64):=match p with Seq(Call _ f _) _=>bool_decide(f=strlit "log_append")|_=>false end.
Local Definition log_args:list(exp 64):=[Var Global(strlit "ev");Var Local(strlit "log")].
Local Definition log_site:prog 64:=Call(Some(None,None))(strlit "log_append")log_args.
Local Definition payload:=match emitter with DecCall _ _ _ _ (Seq _ q)=>q|_=>panLang.Skip end.
Local Definition test:=match emitter with DecCall _ _ _ _ (Seq p _)=>p|_=>panLang.Skip end.
Local Example tail_checked:returned_tail tail_test payload=Some(Seq log_site(panLang.Return(Const(n2w 0)))).
Proof. reflexivity. Qed.
Local Opaque evaluate guest_table.
Lemma emitter_return_append {F}(en t:state 64 F)rv:
mapped en ->evaluate(emitter,en)=(Some(panSem.Return rv),t) ->
memory t=memory en \/exists x body ls rt v z,reached emitter en log_site x /\
Qz7e.entry_call x(strlit "log_append")log_args body ls rt /\
evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) /\memory t=memory z.
Proof.
intros M Run.
destruct(binding_return_frame _ _ _ _ _ _ _ _ _ _ (reached_root emitter en) Run)
as(vs & b & ls & sh & w & z & last & Args & Look & _ & Reader & At & Tail & ->).
change(evaluate(Seq test payload,set_var(strlit "z")w(set_locals(locals en)z))=(Some(panSem.Return rv),last))in Tail.
change(lookup_code(code en)(strlit "u256_is_zero")vs=Some(b,(ls,sh)))in Look;rewrite(proj1 M)in Look.
pose proof(@arithmetic_functions_sound F 2 (strlit "u256_is_zero")eq_refl vs b ls sh Look (set_locals ls(dec_clock en)) z _ (proj1 M) Reader)as Read.
destruct(seq_some _ _ _ _ _ Tail)as[Zero|(u & Gate & Rest)].
- left;unfold test in Zero;cbn[function_body guestFn_emit_transfer_log body]in Zero.
rewrite evaluate_eqn in Zero;cbn[evaluate_body]in Zero.
lazymatch type of Zero with context[match eval ?s ?e with _=>_ end]=>destruct(eval s e)as[[[k]| |]|]eqn:Cond in Zero end;try discriminate Zero.
destruct(negb _)in Zero;rewrite evaluate_eqn in Zero;cbn[evaluate_body eval]in Zero;injection Zero as <- <- || discriminate Zero.
exact(f_equal(fun o=>fst o) Read).
- right;pose proof(reached_child _ _ _ _ _ _ At(seq_right_run _ _ _ _ Gate))as Ru.
destruct(returned_tail_with_frame _ _ _ tail_checked _ en u last rv Ru Rest)as(x & fin & Rx & Split & Back).
destruct(returning_sequence log_site _ _ _ _ eq_refl Split)as(done_ & Call & End);apply return_zero_state in End;subst fin.
destruct(source_work_total statement_steps log_site x)as(cost & Work).
destruct(discard_returned_grade _ _ _ _ _ Call Work)as(lvs & lb & ll & lr & v & z' & _ & A & L & B & _ & -> & _).
assert(Tick:clock x<>0).
{ intro C;unfold log_site in Call;rewrite evaluate_eqn in Call;cbn[evaluate_body]in Call;rewrite A,L,C in Call;discriminate. }
exists x,lb,ll,lr,v,z';split;[exact(reached_child _ _ _ _ _ _ Rx(seq_left_run _ _ _))|].
split;[exists lvs;auto|split;[exact B|exact(f_equal memory Back)]].
Qed.

Import Qz46 Qzdb Qz1 Qz162 Qz4b Qz352.
Local Example heap_checks:forallb(excluded_entry append_arena_observer writer_family)(functions guestAst)=true /\
check_marks [] emitter=true /\writes_other_heap emitter=true /\excludes_site mem_init_mark after_memory_init emitter=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Local Example ev_check:keeps_key(strlit "ev")leaves_active emitter=true.
Proof. vm_compute;reflexivity. Qed.
Local Example append_decl:FLOOKUP guest_table(strlit "log_append")=
Some([(strlit "e",One);(strlit "log",One)],(function_body guestFn_log_append,One)).
Proof. vm_compute;reflexivity. Qed.
Theorem initialized_transfer_log_vector input ctxt s0 k en t parent cursor hp rv:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
mapped start ->reached Qz1d.entry_call start emitter en ->frame_record parent ->active_child en parent ->
heap_ptr_at en hp ->w2n hp<=w2n heap_limit ->fresh_logs_above en parent cursor ->scratchStart<=w2n cursor ->
evaluate(emitter,en)=(Some(panSem.Return rv),t) ->scratch_log_vector_from t parent (w2n cursor+1).
Proof.
intros D start M Enter Fr Ev H Hi Fresh Lower Run.
pose proof(path_mapped _ _ _ _ M Enter)as Me.
destruct(emitter_return_append en t rv Me Run)as[Same|(x & b & ls & rt & v & z & At & E & Ex & Same)].
- exact(scratch_vector_same en t parent _ Same (fresh_scratch_log_vector en parent cursor Lower Fresh)).
- pose proof(path_code _ _ (proj1 Me) _ _ At)as Cx.
destruct(emitter_append_live input ctxt s0 k en x log_site log_args parent cursor D (proj1 M) Enter Fr Fresh Lower At (conj eq_refl eq_refl))
as(l & data & Lo & Bounds & End & Field & Data & Count & Cap).
destruct(heap_checks)as(Table & Marks & Pure & NoInit).
assert(NoReset:forall q y args,reached emitter en q y ->calls_here q(strlit "mem_init")args ->False).
{ intros q y args Visit Here;pose proof(excluded_reach _ _ (proj1 permanent_sponge_checks) _ _ _ _ (proj1 Me) NoInit Visit)as Off.
destruct q;cbn[calls_here]in Here;try contradiction;destruct Here as[-> _];discriminate Off. }
destruct(runtime_heap_floor emitter en (w2n hp)(proj1 Me) NoReset append_arena_observer Table Marks Pure
(ex_intro _ hp(conj H(conj(N.le_refl _)Hi))) log_site x At eq_refl)as(h & Ptr & Bound).
pose proof(eq_trans(proj2(reached_keeps_key _ _ (proj1 active_writer_table) _ _ _ _ (proj1 Me) ev_check At)) Ev)as Owner.
destruct(checked_scalar_call_argument x _ _ _ _ _ _ _ _ 0%nat _ _ Cx E append_decl eq_refl eq_refl)as(w & -> & Read & Name).
change(FLOOKUP(globals x)(strlit "ev")=Some(ValWord w))in Read;rewrite Owner in Read;injection Read as <-.
destruct(checked_scalar_call_argument x _ _ _ _ _ _ _ _ 1%nat _ _ Cx E append_decl eq_refl eq_refl)as(entry & _ & _ & Log).
destruct(append_spare_scratch_vector (set_locals ls(dec_clock x)) z parent l data 0 4 h entry v
(path_mapped _ _ _ _ Me At) Fr Ptr (proj2 Bound) Field (conj Data(conj Count Cap)) ltac:(lia) ltac:(lia) Bounds End Name Log Ex)
as(_ & Scratch).
apply(scratch_vector_same z t parent _ Same);exact(scratch_vector_weaken z parent (w2n data) (w2n cursor+1) ltac:(lia) Scratch).
Qed.
End Qz2da2.

Module Qz2da3.
Import Qz2f5.
Import Qz12c7 Qz7f Qz50 Qz1a2 Qz322 Qz4b Qze5 Qz2a0.
Import Base Classical.
Import words.
Import panSem.
Import Ast.
Import Qz9ff Qz9d6 Qz2f0 Qz437 Qz18ed Qz18e7 Qz18be Qz18a4 Qz3 Qz1d Qz17 Qz7e Qz19d Qz2ff Qz162 Qz1822 Qz67b Qzd62 Qzd6b Qzd68.
Open Scope N_scope.

Import SourceSemantics.
Import Qz18d3 Qz18d1 Qz9b7 Qz60f Qz1830 Qz436 Qzf0b Qza15 Qz9e3 Qzd0d Qzd19 Qz1a3 Qz31f Qz45f Qz1 Qz4b Qzd6a.
Import panProps.

Import Qz18d0 Qz22 Qz18bb.
Import finite_map.
Import string.
Import mlstring.
Import Qz18b1 Qz2d7c Qz67e Qz18ad Qz4d0 Qzde9.
Import panLang.
Import Qz4b3 Qz18e6 Qz466 Qz18d4 Qz18c0 Qz51 Qz183 Qz461.
Local Abbreviation getter:=(function_body guestFn_get_account).
Import Qz2d7d Qz18e7.
Import Qz2d7e Qz2d9b Qz2c97 Qz2d87 Qz1ec3 Qz18f4 Qz1eb8 Qz18f8 Qzd57 Qz9ec Qzdb Qz1a64 Qzdf9 Qz5.
Local Abbreviation move:=(function_body guestFn_move_ether).
Local Abbreviation commit:=(function_body guestFn_modify_state_commit).
Local Abbreviation clear_storage:=(function_body guestFn_destroy_storage).
Import Qzd63 Qz1177 Qzdf8 Qz1793 Qz2d9c Qz2d9e Qz2d9d Qz18f3 Qz1b61 Qz13ae Qz1b33 Qz1ce5 Qz1ce2 Qz1ec8 Qz944 Qz4c Qz45b Qz18a9 Qz2d71 Qze5 Qz2ee Qz350 Qz2a3 Qz46 Qz2b2 Qz162 Qz2e4 Qz1912 Qz945 Qzd8a Qz1b36.
Import Qz1bf9 Qz1c44 Qz2d8f Qz2d9f Qz2da1 Qz4ac Qz13af Qz6d1 Qz13b2.
Import Parameters.
Import Qz1b40 Qz2da2.
Local Abbreviation emitter:=(function_body guestFn_emit_transfer_log).
Local Abbreviation startup:=(function_body guestFn_frame_start).
Local Opaque guest_table evaluate guestAst.
Local Example emitter_decl: FLOOKUP guest_table(strlit "emit_transfer_log")=
Some([(strlit "sender",One);(strlit "recipient",One);(strlit "amount",Comb[One;One;One;One])],(emitter,One)).
Proof. vm_compute;reflexivity. Qed.
Local Example transfer_quiet:evm_quiet_fn(strlit "move_ether")=true /\evm_quiet_fn(strlit "emit_transfer_log")=true.
Proof. vm_compute;split;reflexivity. Qed.

Import Qz1fe9 Qz179f Qz1c49.

Theorem creation_start_from_transfer_inputs input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns (watch:word64->Prop) s child:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
input_nibble_order start pl ->w2n sponge_frontier<=w2n pl ->w2n pl<=w2n bs ->w2n pl<=w2n arr+128 ->w2n pl<=floor ->
wrapper_packet_origin start lower startup s msg packet ->reached Qz1d.entry_call start startup s ->
w2n msg+176<=w2n packet ->(forall a,watch a ->w2n pl<=w2n a /\w2n a+8<=w2n packet) ->
(forall b len,add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first) packet stop b len ->owns b len) ->
(forall a,watch a ->exists b len,owns b len /\contained_word b len a) ->
(exists dst,gas_cell s msg 32=Word dst /\owned_query 20 owns dst) ->
active_child s child ->frame_record child ->gas_cell s child 112=Word msg ->
(forall a,watch a ->~(w2n log<=w2n a<w2n log+journal_bytes)) ->
creation_journal_bounds bs tx log bo arr floor ->
(forall en,reached startup s move en ->creation_journal_names en log) ->
(exists rec,FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) /\scratchStart<=w2n(rec+n2w 103)%w /\w2n rec+104<=w2n child /\fresh_logs_above s child(rec+n2w 103)%w) ->
commit_rows s tx fence ->message_sender_region s bs tx msg fence first ->
creation_start_sites bs pl rows n bo arr tx log buf ws dir floor msg fence first packet(w2n stop-w2n packet)owns (fun w=>watch w \/w2n child<=w2n w) s lower.
Proof.
intros D start U P Nib Sponge Bl Arr Floor Origin Root Room Range Sub Covered (dst & Target & QD) Active Fr Link Away Geo Journal (rec & Cur & Low & Gap & FreshS) RowsStart (from & extra & FromS & FromQuery & GroupS)
p To Frame CutP RegP site f args x body ls rt r z Pick Here Visit Enter Run Flow Cut Reg.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
pose proof(reached_trans _ _ _ _ _ _ Root To)as Rp;pose proof(path_mapped _ _ _ _ M Rp)as Mp.
assert(Ap:active_child p child)by(change(active_child(state_frame p)child);now rewrite Frame).
assert(LinkP:gas_cell p child 112=Word msg)by(exact(eq_trans(f_equal(fun z=>gas_cell z child 112)Frame)Link)).
assert(Dp:memaddrs p(child+n2w 112)%w)by(exact(scalar_frame_access p child 112 Mp Fr ltac:(lia) eq_refl)).
set(decl:=Dec(strlit "msg")One(gas_load(strlit "ev")112)(Seq prologue_prefix prologue_dispatch):prog 64).
assert(Decl:reached prologue p decl p).
{ change(reached(Seq panLang.Skip decl)p decl p);eapply reached_child;[exact(reached_root _ _)|apply seq_right_run;rewrite evaluate_eqn;reflexivity]. }
assert(Both:reached prologue p (Seq prologue_prefix prologue_dispatch)(prologue_entry p msg)).
{ eapply reached_child;[exact Decl|apply dec_run;[exact(prologue_loads_message p child msg Ap Dp LinkP)|reflexivity]]. }
assert(Pre:reached prologue p prologue_prefix(prologue_entry p msg))by(eapply reached_child;[exact Both|constructor]).
set(wide:=fun b len=>owns b len \/extra b len).
assert(Extra:runtime_tables_owning p bs tx msg fence first extra)by exact(runtime_tables_frame s p bs tx msg fence first extra Frame GroupS).
pose proof(combine_runtime_regions p bs tx msg fence first owns extra (proj1 RegP) Extra)as Group.
assert(QF:owned_query 20 wide from).
{ destruct FromQuery as(Fit & Words);split;[exact Fit|intros a W;destruct(Words a W)as(b & len & R & Cell);exists b,len;exact(conj(or_intror R)Cell)]. }
assert(From:gas_cell p msg 16=Word from)by(exact(eq_trans(f_equal(fun z=>gas_cell z msg 16)Frame)FromS)).
assert(Order:forall a:word64,w2n(rec+n2w 103)%w<w2n a ->scratch_order(w2n a)(globals p)).
{ intros a Later;rewrite(f_equal (@globals _ _) Frame:globals p=globals s).
destruct(frame_start_caller_tail start s(proj1 M)Root)as(caller & Same & Path).
assert(Ordered:ordered_record_globals(globals s)).
{ change(ordered_record_globals(globals(state_frame s)));rewrite Same;destruct Path as[R|Ch].
- exact(timed_prepared_scratch_cap start caller(proj1 M)R).
- exact(Qz2da1.reached_child_start_record_order start caller(proj1 M)Ch). }
destruct Ordered as(ptr & Name & fp & sp & Fp & Sp & RangeO);rewrite Cur in Name;injection Name as <-.
rewrite frame_slot_offset in Later by(pose proof(w2n_lt child);lia).
exists fp,sp;repeat split;try assumption;lia. }
assert(Move:forall site args x body ls rt r z,calls_here site(strlit "move_ether")args ->
reached prologue p site x ->Qz7e.entry_call x(strlit "move_ether")args body ls rt ->
evaluate(body,set_locals ls(dec_clock x))=(r,z) ->finish_or_error r ->lower<=clock z ->
registered_heap z bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet) /\
(forall w,w2n(rec+n2w 103)%w<w2n w ->memory z w=memory x w) /\forall w,watch w ->memory z w=memory x w).
{ clear site f args x body ls rt r z Pick Here Visit Enter Run Flow Cut Reg.
intros site args x body ls rt r z Here Caller Enter Run Flow Cut.
pose proof(entry_reached _ _ _ _ _ _ _ _ _ Caller Here Enter)as At.
pose proof(reached_trans _ _ _ _ _ _ To At)as Nested.
pose proof(path_code _ _ (proj1 Mp) _ _ Caller)as Cx.
set(en:=set_locals ls(dec_clock x)).
assert(Rows:commit_rows p tx fence)by(change(commit_rows(state_frame p)tx fence);now rewrite Frame).
assert(Dst:gas_cell p msg 32=Word dst)by(exact(eq_trans(f_equal(fun z=>gas_cell z msg 32)Frame)Target)).
destruct(returning_transfer_fields p x site args body ls rt child msg from dst Mp Caller Here Ap Dp LinkP From Dst Enter)as(-> & Sender & Recipient).
destruct(quiet_call_finishes_as_return x z _ _ _ _ _ r Cx (proj1 transfer_quiet) Enter Run Flow)as(value & ->).
assert(O:wrapper_packet_origin start lower move en msg packet).
{ destruct Origin as(o & ls0 & rt0 & V & E & Ex & Cl & N & Hp & Earlier);exists o,ls0,rt0.
exact(conj V(conj E(conj Ex(conj Cl(conj N(conj Hp(reached_trans _ _ _ _ _ _ Earlier Nested))))))). }
pose proof(Journal en Nested)as J.
pose proof Group as(h & old & fresh & warm & Ptr & Al & Max & _).
pose proof(prologue_move_memory p x site args (proj1 Mp) Caller Here)as Data.
pose proof(f_equal snd Data:globals en=globals p)as G.
assert(F:table_heap_frame p en h h).
{ constructor;[exact Ptr|unfold heap_ptr_at;now rewrite G|exact Al|exact(conj(N.le_refl _)Max)|now rewrite G|now rewrite G|
exact(eq_trans(proj2(path_mapped _ _ _ _ Mp At))(eq_sym(proj2 Mp)))|exact(reached_byte_order _ _ _ _ At)|].
intros a _;exact(f_equal(fun m=>m a)(f_equal fst Data:memory en=memory p)). }
assert(Full:registered_heap en bs pl rows n bo arr tx log buf ws dir floor msg fence first wide packet(w2n stop-w2n packet)).
{ refine(registered_table_heap_frame p en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h h Mp (conj Group(proj2 RegP))
(or_introl(Sub _ _ (or_intror(conj eq_refl eq_refl)))) Room F _ _);now rewrite G. }
assert(Protect:wide(n2w 88)(w2n bs+80-88))by(left;apply Sub;left;left;left;unfold withdrawal_block_regions;right;right;right;right;right;auto).
pose proof(commit_rows_heap_frame p en bs tx msg fence first wide h h Group Protect F Rows)as RowsEn.
assert(Down:forall st:state 64 HostMemory.HostMemory,
registered_heap st bs pl rows n bo arr tx log buf ws dir floor msg fence first wide packet(w2n stop-w2n packet) ->
registered_heap st bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet)).
{ intros st(Gr & Cat);split;[exact(runtime_table_restriction st bs tx msg fence first wide owns (fun b len O=>or_introl O) Gr)|exact Cat]. }
set(high:=fun w:word64=>w2n(rec+n2w 103)%w<w2n w).
enough(B:registered_heap z bs pl rows n bo arr tx log buf ws dir floor msg fence first wide packet(w2n stop-w2n packet) /\
(commit_rows z tx fence /\forall w,high w ->memory z w=memory en w) /\forall a,watch a ->memory z a=memory en a)
by(destruct B as(Rz & (_ & Hi) & Wa);exact(conj(Down z Rz)(conj Hi Wa))).
refine(initialized_regular_transfer_cells input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop wide watch high en z value from dst D U P Nib Sponge Bl Arr Floor O (reached_trans _ _ _ _ _ _ Root Nested) Room Range
(fun b len B=>or_introl(Sub b len B)) _ Sender Recipient QF _ Away J Geo ltac:(unfold high;intros;lia) _ RowsEn Full Run Cut).
+ intros a W;destruct(Covered a W)as(b & len & R & Fit);exists b,len;exact(conj(or_introl R)Fit).
+ destruct QD as(Fit & Words);split;[exact Fit|intros a W;destruct(Words a W)as(b & len & R & Cell);exists b,len;exact(conj(or_introl R)Cell)].
+ intros u v val key Read Ou Addr Operand Ru Body Time a Later.
exact(creation_transfer_read_high input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop wide p u v val key a D U P Nib Sponge Bl Arr Floor Ou Rp
(reached_trans _ _ _ _ _ _ At Read)(Order a Later) ltac:(unfold high in Later;lia) Body Time Room (fun b len B=>or_introl(Sub b len B)) Addr Operand Ru). }
pose proof(reached_trans _ _ _ _ _ _ Pre Visit)as Caller;pose proof(entry_reached _ _ _ _ _ _ _ _ _ Caller Here Enter)as At.
pose proof(reached_trans _ _ _ _ _ _ To At)as Nested.
pose proof(path_code _ _ (proj1 Mp) _ _ Caller)as Cx.
set(en:=set_locals ls(dec_clock x)).
assert(Re:registered_heap en bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet)).
{ exact(registered_message_frame x en bs pl rows n bo arr tx log buf ws dir floor packet _ msg fence first owns eq_refl Reg). }
unfold creation_transfer_call in Pick;apply orb_true_iff in Pick as[Transfer|Emit].
- apply bool_decide_spec in Transfer;subst f;destruct(Move site args x body ls rt r z Here Caller Enter Run Flow Cut)as(Rz & Above & W);split.
+ split;[exact Rz|intros w [Old|High];[exact(W w Old)|apply Above;rewrite frame_slot_offset by(pose proof(w2n_lt child);lia);lia]].
+ intros owner actual A Name;rewrite (f_equal (@globals _ _) Frame:globals p=globals s),Cur in Name;injection Name as <-.
replace (w2n rec+104) with (w2n(rec+n2w 103)%w+1) by(rewrite frame_slot_offset by(pose proof(w2n_lt child);lia);lia).
unfold active_child in Ap,A;rewrite Ap in A;injection A as <-.
apply(fresh_scratch_log_vector z child (rec+n2w 103)%w Low).
apply(fresh_log_fields_memory_frame p z child (rec+n2w 103)%w Fr).
* change(fresh_logs_above(state_frame p)child(rec+n2w 103)%w);now rewrite Frame.
* intros w Later;rewrite(Above w Later);exact(f_equal(fun m=>m w)(f_equal fst(prologue_move_memory p x site args (proj1 Mp) Caller Here))).
- apply bool_decide_spec in Emit;subst f.
destruct(quiet_call_finishes_as_return x z _ _ _ _ _ r Cx (proj2 transfer_quiet) Enter Run Flow)as(value & ->).
pose proof Enter as(vs & _ & L & _);pose proof(mapped_body x _ _ _ _ _ _ _ _ Cx emitter_decl L)as ->.
set(floorA:=(rec+n2w 103)%w).
assert(Fresh:fresh_logs_above p child floorA)by(change(fresh_logs_above(state_frame p)child floorA);now rewrite Frame).
assert(AtEmitter:forall q u actual,reached prologue p q u ->calls_here q(strlit "emit_transfer_log")actual ->
fresh_logs_above u child floorA).
{ intros q u actual Path H;apply(fresh_log_fields_memory_frame p u child floorA Fr Fresh);intros w Later.
refine(returning_prologue_prefix_cell input ctxt s0 k p u q w lower D Rp CutP _ Path(ex_intro _ actual H)).
intros site0 st moveArgs b ls0 sh o t Path0 H0 E Ex Good Time;exact(proj1(proj2(Move site0 moveArgs st b ls0 sh o t H0 Path0 E Ex Good Time))w Later). }
pose proof(initialized_emitter_log input ctxt s0 k p en z child floorA bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet _ watch value D Rp At Ap Fr (AtEmitter site x args Caller Here) Low Re (Sub _ _ (or_intror(conj eq_refl eq_refl))) Room (fun a W=>proj2(Range a W)) Run)as(Rz & W).
split.
+ split;[exact Rz|intros w [Old|High];[exact(W w Old)|]].
exact(creation_emitter_record input ctxt s0 k p site x args _ ls rt child floorA w D (proj1 M) Rp Ap Fr Low High AtEmitter Caller Here Enter _ z Run Logic.I).
+ intros owner actual A Name;rewrite (f_equal (@globals _ _) Frame:globals p=globals s),Cur in Name;injection Name as <-.
replace (w2n rec+104) with (w2n(rec+n2w 103)%w+1) by(rewrite frame_slot_offset by(pose proof(w2n_lt child);lia);lia).
unfold active_child in Ap,A;rewrite Ap in A;injection A as <-.
destruct(proj1 Re)as(h & os & fs & warm & Ptr & _ & Max & _).
refine(initialized_transfer_log_vector input ctxt s0 k en z child floorA h value D M
(reached_trans _ _ _ _ _ _ Rp At) Fr _ Ptr Max (AtEmitter site x args Caller Here) Low Run).
exact(eq_trans(proj2(reached_keeps_key _ _ (proj1 Qzd8b.closed_active_frame) _ _ _ _ (proj1 Mp)
(proj1 Qzd8b.prologue_keeps_active) At)) Ap).
Qed.
End Qz2da3.

Module Qz2da4.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import alignment.
Import Qzdea Qzf0b Qz175c Qz18b4 Qz18b6 Qz9fd Qz67b Qzde9 Qz162 Qzc2d Qzc30 Qz1759 Qz14be Qz14f3 Qz14e7 Qz14e8 Qz1758 Qzd78 Qz2ff Qz46 Qz17 Qz1d Qz1 Qzd6c Qzd66 Qz183 Qz4b Qz9f7 Qz1553 Qz14f1 Qz13e7 Qzdb Qzefa Qzd6b Qz6b3 Qzd63 Qz889 Qzd60 Qz6b5 Qz6b0 Qz6af Qz39b Qz1550 Qz14e9.
Open Scope N_scope.

Theorem runtime_message_field_frame {F}(s t:state 64 F)bs tx msg fence first owns hp top offset:
offset<=168 ->offset<>152 ->offset<>160 ->
runtime_tables_owning s bs tx msg fence first owns ->owns fence (w2n first-w2n fence) ->
heap_ptr_at s hp ->heap_ptr_at t top ->aligned 3 top ->w2n hp<=w2n top<=w2n heap_limit ->
(forall k,k=strlit "bs" \/k=strlit "ts" ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->
memaddrs t=memaddrs s ->be t=be s ->
(forall a,w2n a+8<=w2n hp ->a<>(msg+n2w offset)%w ->memory t a=memory s a) ->
runtime_tables_owning t bs tx msg fence first owns.
Proof.
intros OffBound NotAA NotAK Tables Region H Stop Al Span G Dom Byte Keep.
destruct Tables as(h & old & fresh & ws0 & Ptr & A & Max & Bl & Tr & Fence & Msg & Top & Bs & Ts & Block & Tx & Warm & Gr & ND & Fits).
unfold heap_ptr_at in Ptr;unfold heap_ptr_at in H;rewrite H in Ptr;injection Ptr as <-.
assert(Off:w2n(msg+n2w offset)%w=w2n msg+offset)by(rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);reflexivity).
assert(Away:forall b k a,segment_apart b k msg 176 ->contained_word b k a ->a<>(msg+n2w offset)%w).
{ intros b k a S [L U] E;apply(f_equal w2n)in E;rewrite Off in E;destruct S;lia. }
assert(RowWords:forall r,List.In r((old++fresh)++ws0) ->forall b n a,instance_segments r b n ->contained_word b n a ->memory t a=memory s a).
{ intros r I b k a Seg C;destruct(proj1 Gr r I)as((Base & W & Wide & Live) & Avoid).
destruct(reusable_table_contents_segments s hp _ _ _ _ Live Base Wide b k Seg)as(Low & Len & Hi).
specialize(Avoid _ _ _ _ Region Seg);apply Keep;[destruct C;lia|apply(Away b k a);[destruct Avoid;unfold segment_apart;lia|exact C]]. }
assert(Before:forall a,w2n a+8<=w2n msg ->memory t a=memory s a).
{ intros a End;apply Keep;[lia|intros E;apply(f_equal w2n)in E;lia]. }
assert(Bt:List.Forall2(represents_block_row t bs)(block_rows++[account_index_table])old).
{ apply(transfer_table_bindings s t bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x [L E];apply Before;lia]|exact Block].
intros row I;apply in_app_or in I as[I|[<-|[]]];[exact(planned_offsets _ _ block_rows_checked _ I)|reflexivity]. }
assert(Tt:List.Forall2(represents_block_row t tx)tx_rows fresh).
{ apply(transfer_table_bindings s t tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x [L E];apply Before;lia]|exact Tx].
intros row I;unfold tx_rows in I;cbn[List.In]in I;repeat destruct I as[<-|I];try contradiction;reflexivity || (vm_compute;discriminate). }
assert(Wt:List.Forall2(represents_block_row t msg)message_access_rows ws0).
{ assert(Move:forall row item,List.In row message_access_rows ->represents_block_row s msg row item ->represents_block_row t msg row item).
{ intros row item [<-|[<-|[]]] ((D & Word) & Len & Str);split;try exact(conj Len Str);split;try(now rewrite Dom);unfold gas_cell;rewrite Keep;try exact Word.
all:cbn[record_offset];try(rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia);intros E;apply(f_equal w2n)in E;rewrite Off,frame_slot_offset in E by(pose proof(w2n_lt hp);lia);lia. }
clear -Warm Move;induction Warm as[|row item more tail R Rs IH];[constructor|constructor;[apply Move;[now left|exact R]|apply IH;intros;apply Move;[now right|assumption]]]. }
assert(Gt:reusable_instance_group t top owns((old++fresh)++ws0)).
{ apply(runtime_group_data_frame s t hp top _ _ Gr (proj1 Span) Dom Byte);intros r b k a I;exact(RowWords r I b k a). }
exists top,old,fresh,ws0;do 15(split;[shelve|]);intros b k O;specialize(Fits b k O);lia.
Unshelve. all:try assumption;try lia;rewrite G by tauto;assumption.
Qed.
End Qz2da4.

Module Qz2da5.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz17 Qz1 Qze5 Qz46 Qzdb Qzd89 Qz9df Qzd8a Qzf3b Qz1a2 Qz7f Qz4d Qz4c Qz39b Qz2a0 Qz8c Qz9e1 Qz7e Qz19d Qz659.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Parameters.
Import Qzf3d Qze9d Qzd77 Qz4b Qz162 Qz2ff Qze69 Qz2a5 Qz2da.
Import Qz1589 Qz158b Qz1957 Qze01 Qz38f Qze7c Qzf3e Qzf3c ProtectedGlobal Qz2f5 Qz2da4 Qz18a4 Qz1757 Qz60f Qz1d Qz1a3 Qz50 Qzde9.
Lemma cleanup_reservoir_word {F}(s t:state 64 F)child msg bank err rv a:
mapped s ->frame_record child ->active_child s child ->has_word s(strlit "msg")msg ->has_word s(strlit "prep_reservoir")bank ->has_word s(strlit "perr")err ->
w2n a<scratchStart ->(a=(msg+n2w 48)%w ->memory s a=Word bank) ->evaluate(cleanup_stores,s)=(Some(panSem.Return rv),t) ->memory t a=memory s a.
Proof.
intros M Fr Ev Msg Bank Err Low Same Run.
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
destruct(stored_word _ _ _ _ _ _ (increment_eval s _ msg (n2w 48) Msg) (Bank:eval s(Var Local(strlit "prep_reservoir"))=Some(ValWord bank)) First)as(_ & Written & Wu).
destruct(stored_word _ _ _ _ _ _ (gas_address_eval u _ child 200 Eu) (eq_refl:eval u(Const(n2w 0))=Some(ValWord(n2w 0))) Second)as(_ & _ & Wy).
pose proof(mapped_preserved _ _ _ _ First M)as Mu;pose proof(mapped_preserved _ _ _ _ Second Mu)as My.
destruct(refill_call_heap_word y z child a My Fr Ey Low Refill)as(Lz & Ez & Wz).
assert(Er:has_word z(strlit "perr")err)by(unfold has_word;rewrite Lz,Ly,Lu;exact Err).
pose proof(halt_call_heap_word z last child err a (mapped_preserved _ _ _ _ Refill My) Fr Ez Er Low Halt)as H.
rewrite(checked_normal_effect_body restore_parent last a (proj1(mapped_preserved _ _ _ _ Halt(mapped_preserved _ _ _ _ Refill My)))
(fun _=>false)(fun _ _=>false)(fun _=>false) ltac:(intros f vs b ls rt Bad;discriminate Bad)
ltac:(intros p Bad;discriminate Bad) ltac:(intros x e Bad;discriminate Bad) restore_parent eq_refl _ _ _ (reached_root _ _) Restore Logic.I).
rewrite H,Wz,Wy by(apply(heap_away_child child a Fr Low);lia).
destruct(classic(a=(msg+n2w 48)%w))as[->|Diff];[rewrite Written;now rewrite Same|apply Wu;exact Diff].
Qed.

Theorem matched_reservoir_handler {F}(start h t:state 64 F) lower child msg bank rv:
mapped start ->base_addr start=n2w sourceBase ->unpaired_releases_from Qz1d.entry_call start(lower+1) ->
saved_pair_words Qz1d.entry_call start(lower+1) ->
reached Qz1d.entry_call start prep_handler h ->lower<=clock h ->
frame_record child ->active_child h child ->has_word h(strlit "msg")msg ->snapshot_matches h ->
has_word h(strlit "prep_reservoir")bank ->gas_cell h msg 48=Word bank ->
evaluate(prep_handler,h)=(Some(panSem.Return rv),t) ->
(forall k,List.In k registered_handler_keys ->FLOOKUP(globals t)k=FLOOKUP(globals h)k) /\
forall a,w2n a<scratchStart ->memory t a=memory h a.
Proof.
intros M B U P At Time Fr Ev Msg Snap Bank Cell Run.
split;[exact(proj1(matched_handler_footprint start h t lower child msg rv registered_handler_keys registered_handler_keys_checked M B U P At Time Fr Ev Msg Snap Run))|].
pose proof(path_mapped _ _ _ _ M At)as Mh.
destruct(returning_handler_error_word h t _ Run)as(err & Err).
destruct(returning_handler_cleanup h t _ Run)as(Site & End);rewrite(proj2 cleanup_order)in End.
destruct(returning_sequence journal_call cleanup_stores h t _ eq_refl End)as(u & Call & Rest).
destruct(unchanged_journal_call h u (proj1 Mh) Snap Call)as(Frame & Names).
pose proof(f_equal (@memory _ _) Frame:memory u=memory h)as Mem.
intros a Low;rewrite <-Mem;apply(cleanup_reservoir_word u t child msg bank err rv a (mapped_preserved _ _ _ _ Call Mh) Fr).
- change(active_child(state_frame u)child);now rewrite Frame.
- unfold has_word;now rewrite Names.
- unfold has_word;now rewrite Names.
- unfold has_word;now rewrite Names.
- exact Low.
- intros ->;now rewrite Mem.
- exact Rest.
Qed.

Import Qzf0b Qzd6b Qz13e7.
Theorem registered_reservoir_handler {F}(start h t:state 64 F) lower child msg bank rv bs pl rows n bo arr tx log buf ws dir floor fence first owns packet bytes:
mapped start ->base_addr start=n2w sourceBase ->unpaired_releases_from Qz1d.entry_call start(lower+1) ->
saved_pair_words Qz1d.entry_call start(lower+1) ->
reached Qz1d.entry_call start prep_handler h ->lower<=clock h ->
frame_record child ->active_child h child ->has_word h(strlit "msg")msg ->snapshot_matches h ->
has_word h(strlit "prep_reservoir")bank ->gas_cell h msg 48=Word bank ->
evaluate(prep_handler,h)=(Some(panSem.Return rv),t) ->
owns packet bytes ->w2n msg+176<=w2n packet ->
registered_heap h bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes ->
registered_heap t bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes /\
forall a,w2n a+8<=w2n packet ->memory t a=memory h a.
Proof.
intros M B U P At Time Fr Ev Msg Snap Bank Cell Run O Room Reg.
destruct(matched_reservoir_handler start h t lower child msg bank rv M B U P At Time Fr Ev Msg Snap Bank Cell Run)as(Keys & Words).
pose proof(proj1 Reg)as(hp & os & fs & ws0 & Ptr & Al & Max & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Fits).
pose proof(Fits _ _ O)as Bound.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
assert(Heap:table_heap_frame h t hp hp).
{ constructor;[exact Ptr|unfold heap_ptr_at;rewrite Keys by(now left);exact Ptr|exact Al|exact(conj(N.le_refl _)Max)|
apply Keys;cbn;tauto|apply Keys;cbn;tauto|exact Dom|exact Byte|].
intros a End;apply Words;change(w2n hp<=scratchStart)in Max;lia. }
split;[apply(registered_table_heap_frame h t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp hp (path_mapped _ _ _ _ M At) Reg O Room Heap);apply Keys;cbn;tauto|].
intros a End;apply Words;change(w2n hp<=scratchStart)in Max;lia.
Qed.
End Qz2da5.

Module Qz2da6.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import asm.
Import Qz1d Qz7e Qz19d Qz17 Qz31f Qz7f Qz2ff Qz3 Qz5 Qz8c Qz944 Qz45b Qz45f Qz9b4.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz972 Qz18c5 Qzcfd Qzcfe Qz993 Qz46c Qz5f2 Qz9d9 Qze6e Qz1a3 Qz1 Qz1a2 Qz2f5 ProtectedGlobal Qz2a5 Qz159.
Import Qz431 Qz34b Qz196 Qzd88 Qz3a5 Qz152 Qz18c6 Qz4c6 Qzdd4 Qzdd3 Qz9ba Qzce9 Qz4c0 Qz2f4 Qz4c5 Qz3e Qz4bf Qz46 Qz4d Qzdb Qz468 Qzdd2 Qzd8a.
Import Qz18c7.
Import Qz183 Qz50 Qz13a9 Qze7a.
Local Example create_arm_exits: never_normal create_arm=true.
Proof. vm_compute;reflexivity. Qed.

Theorem finished_creation_preparation {F} raised root(start en t:state 64 F) child msg ret:
reached root start dispatch_body en ->
FLOOKUP(globals en)(strlit "ev")=Some(ValWord child) ->leaf_table_slot en child 112 msg ->
gas_cell en msg 24=Word(n2w 0) ->
evaluate(dispatch_body,en)=(preparation_outcome raised ret,t) ->
exists s last,reached root start create_arm s /\has_word s(strlit "msg")msg /\
state_frame s=state_frame en /\state_frame t=state_frame last /\
evaluate(create_arm,s)=(preparation_outcome raised ret,last).
Proof.
intros At Ev (Dom & Link) Zero Run.
rewrite dispatch_reads_message in At,Run.
destruct(finished_decl raised _ _ _ _ _ _ _ Run)as(v & last & Read & Tail & Exit).
rewrite(frame_slot_read en child 112 msg Ev Dom Link)in Read;injection Read as <-.
set(s:=set_var(strlit "msg")(ValWord msg)en)in *.
assert(M:has_word s(strlit "msg")msg)by(unfold s;apply bind_same).
assert(R:reached root start dispatch_tail s).
{ eapply reached_child;[exact At|apply dec_run;[exact(frame_slot_read en child 112 msg Ev Dom Link)|reflexivity]]. }
rewrite recipient_prefix in Tail,R.
assert(One:forall w,eval s route_guard=Some(ValWord w) ->w=n2w 1).
{ intros w G;change(eval s(Cmp Equal message_target_load(panLang.Const(n2w 0)))=Some(ValWord w))in G;cbn[eval]in G.
destruct(eval s message_target_load)as[[[v]| |]|]eqn:V;try discriminate G.
destruct(frame_operand_cell s _ 24 v V)as(m & Ptr & T);unfold has_word in Ptr,M;rewrite M in Ptr;injection Ptr as <-.
change(gas_cell en msg 24=Word v)in T;rewrite Zero in T;injection T as <-.
change(Some(ValWord(n2w 1))=Some(ValWord w))in G;now injection G. }
rewrite evaluate_eqn in Tail;cbn[evaluate_body]in Tail;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in Tail;cbn[evaluate_body]in Tail.
destruct(eval s route_guard)as[[[w]| |]|]eqn:G;try (destruct raised;discriminate Tail).
specialize(One w eq_refl);subst w.
change(negb(bool_decide((n2w 1:word 64)=n2w 0)))with true in Tail.
exists s,last;split.
- eapply reached_child;[eapply reached_child;[exact R|apply seq_left_run]|].
exact(branch_run route_guard create_arm panLang.Skip s (n2w 1) G).
- split;[exact M|split;[reflexivity|split;[subst t;reflexivity|]]].
destruct(evaluate(create_arm,s))as[[res|]z]eqn:E.
+ now inversion Tail.
+ exact(False_rect _(never_normal_sound _ create_arm_exits _ _ E)).
Qed.

Import Qze7e Qz2f9.
Import extra.
Definition after_creation_read:=match create_arm with DecCall _ _ _ _ q=>q|_=>panLang.Skip end.
Local Example read_binding:create_arm=DecCall(strlit "pre") One(strlit "get_pre_state_account")[recipient_load]after_creation_read.
Proof. reflexivity. Qed.
Local Example pre_lookup:FLOOKUP guest_table(strlit "get_pre_state_account")=Some([(strlit "addr",One)],(function_body guestFn_get_pre_state_account,One)).
Proof. vm_compute;reflexivity. Qed.
Local Opaque create_arm after_creation_read function_body.
Theorem finished_creation_read {F} raised root(start s t:state 64 F) msg key ret:
reached root start create_arm s ->code s=guest_table ->has_word s(strlit "msg")msg ->
gas_cell s msg 32=Word key ->evaluate(create_arm,s)=(preparation_outcome raised ret,t) ->
exists en fin v post last,reached root start (function_body guestFn_get_pre_state_account) en /\
has_word en(strlit "addr")key /\state_frame en=state_frame s /\
evaluate(function_body guestFn_get_pre_state_account,en)=(Some(panSem.Return v),fin) /\
reached root start after_creation_read post /\state_frame post=state_frame fin /\
evaluate(after_creation_read,post)=(preparation_outcome raised ret,last) /\state_frame t=state_frame last.
Proof.
rewrite read_binding;intros At C M K Run.
destruct(finished_bind_to_frame raised _ _ _ _ _ _ _ _ _ _ C (no_dispatch_nonfee_error (strlit "get_pre_state_account") eq_refl) At Run)
as(vs & b & ls & rt & v & fin & last & Args & Lookup & In & Read & Post & Tail & Exit).
rewrite C in Lookup;destruct(unary_entry_value _ _ _ _ _ _ _ _ pre_lookup Lookup)as(w & -> & Addr & ->).
change(match eval s recipient_load with Some a=>Some [a]|None=>None end=Some[ValWord w])in Args.
destruct(eval s recipient_load)as[a|]eqn:E;[injection Args as ->|discriminate].
destruct(frame_operand_cell s _ 32 w E)as(m & L & Cell).
unfold has_word in M,L;rewrite M in L;injection L as <-;rewrite K in Cell;injection Cell as <-.
do 5 eexists;split;[exact In|split;[exact Addr|split;[reflexivity|split;[exact Read|split;[exact Post|split;[reflexivity|split;[exact Tail|exact Exit]]]]]]].
Qed.
End Qz2da6.

Module Qz2da7.
Import Qzdb.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qzd8a Qz46 Qze5 Qz4b Qzde9 Qz162 Qz7e Qz17 Qz1d Qz5 Qz3 Qz2b8 Qz6c6 Qz4c9 Qz18ca.
Import Qz2023 Qz2026 Qz1a6d Qz18c0 Qz461 Qz51 Qz464 Qz45b Qz2027 Qz2ff Qz1a3 Qz2bf Qz45f Qz489 ProtectedGlobal Qz390 Qz2a5 Qz12c7.
Open Scope N_scope.
Local Abbreviation body:=(function_body guestFn_create_finish).
Import Qz1a6e Qz1 Qz466 Qz31f.
Import extra.
Local Opaque evaluate guest_table.
Import Qz2da6 Qze7a Qze7e.
Import Qz2029.
Section Caught.
Context {F:Type}(P:state 64 F->Prop)(child:word 64).
Hypothesis Fr:frame_record child.
Hypothesis Move:forall x y,mapped x ->memory_globals y=memory_globals x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y.
Hypothesis Heap:forall x,P x ->exists hp,heap_ptr_at x hp /\aligned 3 hp /\w2n hp<=w2n heap_limit.
Hypothesis Transfer:forall x y hp,mapped x ->table_heap_frame x y hp hp ->
FLOOKUP(globals y)(strlit "bal_accounts")=FLOOKUP(globals x)(strlit "bal_accounts") ->
FLOOKUP(globals y)(strlit "bal_idx_accts")=FLOOKUP(globals x)(strlit "bal_idx_accts") ->(forall a,outside_fee_words child a ->memory y a=memory x a) ->P x ->P y.
Let live(x:state 64 F):=P x /\active_child x child.

Definition creation_fee_tail:=match after_creation_read with DecCall _ _ _ _ tail=>tail|_=>panLang.Skip end.
Local Example emptiness_binding:after_creation_read=DecCall(strlit "e") One(strlit "acct_is_empty")[Var Local(strlit "pre")]creation_fee_tail.
Proof. reflexivity. Qed.

Local Example fee_tail_checked:invariant_check(arithmetic_read_only(arithmetic_reader 5)) fee_entry creation_fee_tail=true.
Proof. vm_compute;reflexivity. Qed.
Theorem creation_after_read raised (s t:state 64 F) ret:
mapped s ->live s ->evaluate(after_creation_read,s)=(preparation_outcome raised ret,t) ->P t.
Proof.
rewrite emptiness_binding;intros M (Ps & Ev) E.
destruct(finished_bind_to_frame raised _ _ _ _ _ _ _ _ _ _ (proj1 M)
(no_dispatch_nonfee_error(strlit "acct_is_empty")eq_refl) (reached_root _ _) E)
as(vs & b & ls & rt & v & fin & last & Args & Lookup & In & Read & Post & Tail & Exit).
rewrite(proj1 M)in Lookup.
pose proof(arithmetic_reader_sound 5 (strlit "acct_is_empty") eq_refl _ _ _ _ Lookup (set_locals ls(dec_clock s)) _ _ (proj1 M) Read)as Same.
destruct(evaluate_invariants _ _ _ _ Read)as(D & _ & Bt & _).
assert(Flow:launch_flow(preparation_outcome raised ret))by(destruct raised;[reflexivity|exact I]).
lazymatch type of Tail with evaluate(_,?post)=_=>set(u:=post)in * end.
assert(U:mapped u)by exact(mapped_preserved _ _ _ _ Read M).
assert(L:live u).
{ split;[apply(Move s u M Same D Bt Ps)|unfold active_child;rewrite(f_equal snd Same:globals u=globals s);exact Ev]. }
destruct(placed_fee_phrase_cells P child Fr Move Heap Transfer _ fee_tail_checked u _ last U L Tail Flow)as(Pl & _).
assert(Ml:mapped last)by exact(mapped_preserved _ _ _ _ Tail U).
apply(Move last t Ml);[exact(f_equal (@memory_globals F)Exit)|exact(f_equal (@memaddrs 64 F)Exit)|exact(f_equal (@be 64 F)Exit)|exact Pl].
Qed.

Import Qz183 Qz50 Qz4c6 Qzdb Qz38f.
Local Example pre_read_active:call_global_check(strlit "ev")(enabled(checked_keys(strlit "ev")))(function_body guestFn_get_pre_state_account)=true.
Proof. vm_compute;reflexivity. Qed.

Theorem creation_dispatch_frame raised(s t:state 64 F) msg key ret:
mapped s ->active_child s child ->leaf_table_slot s child 112 msg ->
gas_cell s msg 24=Word(n2w 0) ->gas_cell s msg 32=Word key ->
evaluate(dispatch_body,s)=(preparation_outcome raised ret,t) ->P s ->
(forall en fin v,reached dispatch_body s (function_body guestFn_get_pre_state_account) en ->
has_word en(strlit "addr")key ->evaluate(function_body guestFn_get_pre_state_account,en)=(Some(panSem.Return v),fin) ->P en ->P fin) ->P t.
Proof.
intros M Ev Link Zero Key Run Ps Read.
assert(Frame:forall u v:state 64 F,mapped u ->state_frame v=state_frame u ->P u ->P v).
{ intros u v Mu E;exact(Move u v Mu (f_equal (@memory_globals F)E)(f_equal (@memaddrs 64 F)E)(f_equal (@be 64 F)E)). }
destruct(finished_creation_preparation raised _ _ s t child msg ret (reached_root _ _) Ev Link Zero Run)
as(arm & end1 & To & Name & Fa & Fend & Body).
pose proof(path_mapped _ _ _ _ M To)as Ma.
assert(Ka:gas_cell arm msg 32=Word key)by(exact(eq_trans(f_equal(fun x=>gas_cell x msg 32)Fa)Key)).
destruct(finished_creation_read raised _ _ arm end1 msg key ret To (proj1 Ma) Name Ka Body)
as(en & fin & v & post & last & At & Addr & EnFrame & Ex & Post & Pf & Tail & Last).
pose proof(path_mapped _ _ _ _ M At)as Me;pose proof(mapped_preserved _ _ _ _ Ex Me)as Mf.
pose proof(path_mapped _ _ _ _ M Post)as Mp;pose proof(mapped_preserved _ _ _ _ Tail Mp)as Ml.
assert(Active:active_child post child).
{ unfold active_child in *.
etransitivity;[exact(f_equal(fun x=>FLOOKUP(globals x)(strlit "ev"))Pf)|].
etransitivity;[exact(full_globals_sound _ _ (@checked_keys_sound F _) _ pre_read_active en fin _ (proj1 Me) Ex)|].
exact(eq_trans(f_equal(fun x=>FLOOKUP(globals x)(strlit "ev"))(eq_trans EnFrame Fa)) Ev). }
assert(Ppost:P post)by(exact(Frame fin post Mf Pf (Read en fin v At Addr Ex (Frame s en M (eq_trans EnFrame Fa)Ps)))).
exact(Frame last t Ml (eq_trans Fend Last)(creation_after_read raised post last ret Mp (conj Ppost Active)Tail)).
Qed.
End Caught.
End Qz2da7.

Module Qz2da8.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qzd8a Qz45f Qz1a6d Qz2021 Qz2028 Qz2029 Qz2d7a Qz2026 Qzdb Qz1 Qz18ad Qz2d77 Qz18a4 Qz18a9 Qzf0b Qz2f0 Qz437 Qz60f Qz9d6 Qz17 Qz1d Qz4d0 Qz162 Qz7e Qz461 Qz51 Qz50 Qz2ff Qz1a3 Qz9ff Qz19d Qz31f Qz12c7 Qz2d78 Qzde9 Qz45b Qz3 Qz5 Qze5 Qz4b.
Open Scope N_scope.

Import Qz9ff Qz9d6 Qz2f0 Qz437 Qz18ed Qz18e7 Qz18be Qz18a4 Qz3 Qz1d Qz17 Qz7e Qz19d Qz2ff Qz162 Qz1822 Qz67b Qzd62 Qzd6b Qzd68.
Open Scope N_scope.

Import SourceSemantics.
Import Qz18d3 Qz18d1 Qz9b7 Qz60f Qz1830 Qz436 Qzf0b Qza15 Qz9e3 Qzd0d Qzd19 Qz1a3 Qz31f Qz45f Qz1 Qz4b Qzd6a.
Import panProps.

Import Qz18d0 Qz22 Qz18bb.
Import finite_map.
Import string.
Import mlstring.
Import Qz18b1 Qz2d7c Qz67e Qz18ad Qz4d0 Qzde9.
Import panLang.
Import Qz4b3 Qz18e6 Qz466 Qz18d4 Qz18c0 Qz51 Qz183 Qz461.

Import Qz2d7d Qz18e7.
Local Abbreviation pre_getter:=(function_body guestFn_get_pre_state_account).

Import Qz2d8d Qz4ac Qz46 Qz2d7e Qz2da7 Qz183 Qze7a Qz4c6 Qze8e Qz38f.
Import Qz2d9d Qz18f3 Qzd63 Qz13af Qz13ae Qz2029.
Import Qz1965 Qz64.
Local Opaque evaluate guest_table guestAst function_body.
Theorem registered_empty_creation_depth input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns (watch:word 64->Prop) en mid val key raised fr te cursor:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let reg:=fun s=>registered_heap s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet) in
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
input_nibble_order start pl ->w2n sponge_frontier<=w2n pl ->w2n pl<=w2n bs ->w2n pl<=w2n arr+128 ->w2n pl<=floor ->
wrapper_packet_origin start lower depth_prepare en msg packet ->reached Qz1d.entry_call start depth_prepare en ->
evaluate(depth_prepare,en)=(preparation_outcome raised val,mid) ->lower<=clock mid ->
w2n msg+176<=w2n packet ->(forall a,watch a ->w2n pl<=w2n a /\w2n a+8<=w2n packet) ->
(forall b len,add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first) packet stop b len ->owns b len) ->
(forall a,watch a ->exists b len,owns b len /\contained_word b len a) ->
frame_record fr ->scratchStart<=w2n cursor<w2n fr ->fresh_logs_above en fr cursor ->scratch_order(w2n cursor)(globals en) ->active_child en fr ->leaf_table_slot en fr 112 msg ->gas_cell en msg 8=Word te ->gas_cell en te 152=Word(n2w 0) ->gas_cell en msg 24=Word(n2w 0) ->gas_cell en msg 32=Word key ->owned_query 20 owns key ->reg en ->commit_rows en tx fence ->
reg mid /\(forall a,watch a ->memory mid a=memory en a) /\gas_cell mid fr 112=Word msg /\commit_rows mid tx fence /\fresh_logs_above mid fr cursor /\forall a,operand_stack_field fr a ->memory mid a=memory en a.
Proof.
intros D start reg U Pa Nib Sponge Bl Arr Floor Origin Root Run Time Room Range Sub Covered Record Span Logs Order Ev Link Env NoAuth Zero Key Query Init Rows.
assert(M0:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M0 Root)as M.
pose proof(Sub _ _ (or_intror(conj eq_refl eq_refl)))as Owned.
set(high:=fun a:word 64=>a=(fr+n2w 112)%w \/(w2n cursor<w2n a /\fresh_log_field_region fr a) \/operand_stack_field fr a).
assert(Fit:w2n fr+280<=dimword 64).
{ destruct Record as(_ & Top & _);change(w2n fr+280<=2965299200)in Top;change(dimword 64)with 18446744073709551616;lia. }
assert(HighRange:forall a,high a ->w2n cursor<=w2n a).
{ intros a [->|[[A _]|(i & In & ->)]];[rewrite frame_slot_offset by lia;lia|lia|].
assert(i<=232)by(destruct In as[<-|[<-|[<-|[]]]];lia);rewrite frame_slot_offset by lia;lia. }
assert(Apart:forall a,high a ->outside_fee_words fr a).
{ intros a [->|[[_ Loc]|(j & J & ->)]];[exact(message_outside_fee_words fr Record)| |].
2:{ intros i I E;destruct J as[<-|[<-|[<-|[]]]],I as[<-|[<-|[<-|[<-|[]]]]];
apply(f_equal w2n)in E;rewrite !frame_slot_offset in E by lia;lia. }
intros i I E;subst a;destruct Loc as[L|E].
- destruct I as[<-|[<-|[<-|[<-|[]]]]];rewrite frame_slot_offset in L by lia;lia.
- apply(f_equal w2n)in E;destruct I as[<-|[<-|[<-|[<-|[]]]]];rewrite !frame_slot_offset in E by lia;lia. }
set(P:=fun s=>reg s /\(forall a,watch a ->memory s a=memory en a) /\(forall a,high a ->memory s a=memory en a) /\commit_rows s tx fence).
assert(Before:forall a,watch a ->w2n a+8<=w2n packet)by(exact(fun a W=>proj2(Range a W))).
assert(Same:forall s t,state_frame t=state_frame s ->P s ->P t).
{ intros s t E (R & W & L & Rows0);split;[exact(registered_message_frame s t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ E R)|].
split;[intros a A;exact(eq_trans(f_equal(fun z=>memory z a)E)(W a A))|split;[intros a A;exact(eq_trans(f_equal(fun z=>memory z a)E)(L a A))|change(commit_rows(state_frame t)tx fence);now rewrite E]]. }
assert(Heap:forall s,P s ->exists h,heap_ptr_at s h /\alignment.aligned 3 h /\w2n h<=w2n heap_limit).
{ intros s ((G & _) & _);destruct G as(h & old & fresh & warm & Ptr & Al & Max & _);exists h;auto. }
assert(Transfer:forall s t h,mapped s ->table_heap_frame s t h h ->
FLOOKUP(globals t)(strlit "bal_accounts")=FLOOKUP(globals s)(strlit "bal_accounts") ->
FLOOKUP(globals t)(strlit "bal_idx_accts")=FLOOKUP(globals s)(strlit "bal_idx_accts") ->(forall a,outside_fee_words fr a ->memory t a=memory s a) ->P s ->P t).
{ intros s t h Ms Fr A I Cell (R & W & L & Rows0);split;[exact(registered_table_heap_frame s t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h h Ms R Owned Room Fr A I)|].
split;[|split;[intros a Ha;exact(eq_trans(Cell a(Apart a Ha))(L a Ha))|]].
2:{ refine(commit_rows_heap_frame s t bs tx msg fence first owns h h (proj1 R) _ Fr Rows0).
apply Sub;left;left;left;unfold withdrawal_block_regions;right;right;right;right;right;auto. }
pose proof(proj1 R)as(h0 & os & fs & ws0 & Ptr & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Fits).
pose proof(table_heap_before _ _ _ _ Fr)as Eq;pose proof(eq_trans(eq_sym Ptr)Eq)as Ident;injection Ident as <-.
intros a K;rewrite(table_older_words _ _ _ _ Fr);[exact(W a K)|pose proof(Before a K);pose proof(Fits packet (w2n stop-w2n packet) Owned);lia]. }
assert(Move:forall s t,mapped s ->memory_globals t=memory_globals s ->memaddrs t=memaddrs s ->be t=be s ->P s ->P t).
{ intros s t Ms E Dom B Ps;destruct(Heap _ Ps)as(h & Ptr & Al & Max).
pose proof(f_equal fst E:memory t=memory s)as Mem;pose proof(f_equal snd E:globals t=globals s)as Gl.
apply(Transfer s t h Ms);[constructor;[exact Ptr|unfold heap_ptr_at;now rewrite Gl|exact Al|exact(conj(N.le_refl _)Max)|
now rewrite Gl|now rewrite Gl|exact Dom|exact B|intros a _;now rewrite Mem]|now rewrite Gl|now rewrite Gl|intros a _;now rewrite Mem|exact Ps]. }

destruct(empty_depth_finished_dispatch raised en mid fr msg te val (proj1 M) Ev (proj1 Link)(proj2 Link) Env NoAuth Run)
as(site & last & v & To & Frame & Body & Exit).
pose proof(path_mapped _ _ _ _ M To)as Ms;pose proof(mapped_preserved _ _ _ _ Body Ms)as Ml.
enough(Pmid:P mid).
{ destruct Pmid as(R & W & H & C);split;[exact R|split;[exact W|split;[|split;[exact C|split]]]].
- exact(eq_trans(H _ (or_introl eq_refl))(proj2 Link)).
- apply(fresh_log_fields_memory_frame_bounded en mid fr cursor Record Logs);intros a A Loc;exact(H a(or_intror(or_introl(conj A Loc)))).
- intros a A;exact(H a(or_intror(or_intror A))). }
apply(Same last mid Exit).
refine(creation_dispatch_frame P fr Record Move Heap Transfer raised site last msg key v Ms
(eq_trans(f_equal(fun z=>FLOOKUP(globals z)(strlit "ev"))Frame)Ev) _
(eq_trans(f_equal(fun z=>gas_cell z msg 24)Frame)Zero)(eq_trans(f_equal(fun z=>gas_cell z msg 32)Frame)Key)
Body (Same en site Frame(conj Init(conj (fun _ _=>eq_refl)(conj(fun _ _=>eq_refl)Rows)))) _).
- destruct Link as(Dom & L);split;[rewrite(proj2 Ms);now rewrite <-(proj2 M)|exact(eq_trans(f_equal(fun z=>gas_cell z fr 112)Frame)L)].
- intros x fin v0 Earlier Addr Read (Rx & W & Cellx & RowsX).
pose proof(reached_trans _ _ _ _ _ _ To Earlier)as Nested.
assert(O:wrapper_packet_origin start lower pre_getter x msg packet).
{ destruct Origin as(o & ls & ret & V & E & Ex & C & N & Hp & Earlier0);exists o,ls,ret.
exact(conj V(conj E(conj Ex(conj C(conj N(conj Hp(reached_trans _ _ _ _ _ _ Earlier0 Nested))))))). }
pose proof(reached_return_time _ _ _ _ Nested)as T;rewrite Run,Read in T;cbn[snd]in T.
pose proof(registered_account_read_updates pre_getter (or_intror eq_refl) input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns watch x fin v0 key D U Pa Nib Sponge Bl Arr Floor O (reached_trans _ _ _ _ _ _ Root Nested) Read ltac:(lia) Room Range Sub Covered Addr Query)as Updates.
destruct(regular_account_read pre_getter input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns watch x fin v0
(or_intror(or_intror eq_refl)) ProofBatch0117.Qz2d7e.pre_getter_checked D U Pa Nib Sponge Bl O
(reached_trans _ _ _ _ _ _ Root Nested) Read ltac:(lia) Room Before Sub (ex_intro _ key(conj Addr Query)) Updates Rx RowsX)as(RowsF & Rf & Keep).
split;[exact Rf|split;[exact(fun a A=>eq_trans(Keep a A)(W a A))|split;[|exact RowsF]]].
intros a A;transitivity(memory x a);[|exact(Cellx a A)].
pose proof(HighRange a A)as High.
exact(creation_pre_read_high input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns en x fin v0 key a (w2n cursor) D U Pa Nib Sponge Bl Arr Floor O Root Nested Order High ltac:(lia) Read ltac:(lia) Room Sub Addr Query Rx).
Qed.
End Qz2da8.

Module Qz2da9.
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
Import Qz34f Qz469 Qz7f Qz19d Qz1.
Import Qz46a Qz46b Qz2c9 Qz196 Qz195 Qz191 Qz51.
Import SourceSemantics Parameters.
Import Qz9e0 Qz968 Qz4b9 Qz13ae Qze5 Qz2f0 Qz1d Qz17 Qz2ff Qz19b Qz22 Qz46c Qz46 Qz6d7.
Import extra.
Theorem opened_creation_logs input ctxt s0 k after child rec:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1d.entry_call start process_child_tail after ->opened_child_layout after child ->
FLOOKUP(globals after)(strlit "cur_cont")=Some(ValWord rec) ->
fresh_logs_above after child(rec+n2w 103)%w.
Proof.
intros D start At (Record & Active & other & Current & Gap) Cur.
rewrite Cur in Current;injection Current as <-.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
destruct(recover_sole_parent _ _ _ _ _ (proj2(proj2 preparation_origins)) (proj1 M) At eq_refl)as(x & Open & Call).
pose proof(path_code _ _ (proj1 M) _ _ Open)as Cx.
change(child_run root_open x root_open_cont after)in Call.
unfold root_open in Call;inversion Call;subst.
- exfalso;match goal with E:Qz7e.entry_call _ _ _ _ _ _ |- _=>destruct E as(vs & _ & L & _);
pose proof(mapped_body _ _ _ _ _ _ _ _ _ Cx open_decl L)as Bad;discriminate Bad end.
- match goal with E:Qz7e.entry_call _ _ _ _ _ _,Run:evaluate(_,?en)=(Some(panSem.Return _),?z) |- _=>
set(entry:=en)in *;rename E into Enter;rename Run into Body end.
pose proof Enter as(vs & Args & Lookup & _).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ Cx open_decl Lookup)as ->.
assert(Visit:reached Qz1d.entry_call start frame_open_body entry)by(eapply reached_child;[exact Open|unfold root_open;eapply bound_run;exact Enter]).
destruct(installed_frame_words input ctxt s0 k _ _ entry(strlit "ev") D Visit ltac:(cbn;auto))as(parent & Parent).
pose proof(installed_frame_words input ctxt s0 k _ _ entry(strlit "cur_cont") D Visit ltac:(cbn;auto))as Cont.
cbn[extra.OPT_MMAP eval loc]in Args;destruct(FLOOKUP(locals x)(strlit "msg"))as[msg|]eqn:Arg in Args;[injection Args as <-|discriminate Args].
unfold lookup_code in Lookup;rewrite Cx,open_decl in Lookup.
destruct(_ && _)%bool eqn:Sh in Lookup;[injection Lookup as L _|discriminate Lookup].
apply andb_true_iff in Sh as(_ & S);apply bool_decide_spec in S;inversion S as[|a a' b b' Shape Rest];subst.
destruct(shaped_one msg(eq_sym Shape))as[m ->].
assert(Kind:has_word entry(strlit "kind")(n2w 0))by(reflexivity).
assert(Msg:has_word entry(strlit "msg")m)by(reflexivity).
destruct(frame_open_places_fresh_log_buffer entry _ parent(n2w 0)m _ (path_mapped _ _ _ _ M Visit) Parent Cont Kind Msg Body)
as(c & r & Ret & Ac & Cr & Bound & Cells & Fresh & Order).
cbn[set_var set_locals globals]in Active,Cur;rewrite Active in Ac;injection Ac as <-;rewrite Cur in Cr;injection Cr as <-.
apply fresh_logs_separate_cell;[exact Fresh|].
intros l data H B;pose proof(Order l data H B);rewrite frame_slot_offset by(pose proof(w2n_lt child);lia);lia.
Qed.
End Qz2da9.

Module Qz2daa.
Import Qz10 Qzc.
Import Qz199e Qz2d8c.
Import Qz2d91 Qz2cd.
Import Qzd2f Qz1bd5 Qz1915.
Import Qz2d92.
Import Qz1965.
Import Qz6d8 Qz4ac.
Import Qz18f8 Qzd57 Qz9ec Qz2d9a Qz1ce5 Qz2da3.
Import Qz2da5 Qz1e1c.
Import Qz9ff Qz437 Qz390 ProtectedGlobal Qz2f5 Qz2a5.
Import Qz2d71 Qzdc9 Qzebd Qz4ab Qzf3b.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz1d Qz19d Qz7e Qz50 Qz1a3 Qz17 Qz4b9 Qz9df Qz9e0 Qz19b Qz2a3 Qz1573 Qz18be Qz18a9 Qzf0b Qz1757 Qz1552 Qzd6b Qzd68 Qzd62 Qz1822 Qz162 Qz1793 Qz18a3 Qzdb Qz2ff Qz46 Qzde9 Qz1599 Qz4b Qz60f Qz1e18 Qz22 Qz3 Qz5 Qz1.
Import Qz6b0 Qz9fd Qzd66 Qzd6c Qzdea Qze89 Qz18a4.
Open Scope N_scope.


Import panLang.
Import Qz1e19 Qz1e1e Qz2d7b Qz18bb Qz191 Qz4d0 Qz4d1 Qz45b Qzd8a Qz322 Qz1853 Qz67e Qzd60 Qz12c7 Qz51 Qz67b Qz38f Qze01 Qze7a Qz630.
Import Qz2da8 Qz1830 Qz31f Qza15 Qz9e3 Qz436 Qzf0b Qzd62 Qz2e4.
Local Opaque evaluate guest_table guestAst.
Import Qz18f3 Qz2d9d Qzd63 Qz2da9 Qz13af Qz13ae.
Import Qz121a Qz263e Qz1b1c Qzef9 Qzedb.
Import Qz1aea Qz1b40 Qz199a.
Section Child.
Context {F:Type}(entry start:state 64 F)(lower:N)
(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)(msg fence first packet stop:word 64)
(owns:word 64->N->Prop)(watch:word 64->Prop).
Let bytes:=w2n stop-w2n packet.
Local Abbreviation reg s:=(registered_heap s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes).
Definition creation_opened_sites:=forall s ls rt fr mid,
caller_path(child_binding(strlit "process_message"))create_route s creation_body entry ->
reached creation_body entry create_route s ->
Qz7e.entry_call s(strlit "process_message")[Var Local(strlit "msg")]process_body ls rt ->
let call:=set_locals ls(dec_clock s)in has_word call(strlit "msg")msg ->
evaluate(process_body,call)=(Some(panSem.Return(ValWord fr)),mid) ->lower<=clock mid ->
reg call ->(forall a,watch a ->memory call a=memory entry a) ->
forall after last hp,table_heap_frame call after hp hp ->
wrapper_packet_origin start lower process_child_tail after msg packet ->reached Qz1d.entry_call start process_child_tail after ->
evaluate(process_child_tail,after)=(Some(panSem.Return(ValWord fr)),last) ->lower<=clock last ->
(exists rec,FLOOKUP(globals after)(strlit "cur_cont")=Some(ValWord rec) /\scratchStart<=w2n rec /\w2n rec+24<dimword 64) ->
has_word after(strlit "child")fr ->has_word after(strlit "msg")msg ->
opened_child_layout after fr ->captured_frame_packet after fr ->gas_cell after fr 112=panSem.Word msg ->
message_warm_handle after fr msg ->reg after ->commit_rows after tx fence ->
gas_cell after msg 24=Word(n2w 0) ->(exists key,gas_cell after msg 32=Word key /\owned_query 20 owns key) ->(forall a,watch a ->memory after a=memory entry a) ->
(forall p u r z,preparation_or_driver_writer after p u fr r ->reached process_child_tail after p u ->
evaluate(p,u)=(r,z) ->lower<=clock z ->p<>depth_prepare ->gas_cell u msg 104=Word(n2w 0) ->
p=driver ->~settled_root_entry u ->~matched_empty_root u ->continuation_log_vector u fr ->gas_cell u fr 16=Word(n2w 0) ->balance_target_owned owns u ->registered_driver_sites bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns watch u lower).
End Child.

Import Qz2d89 Qz2d97.
Theorem placed_creation_process input ctxt s0 k lower entry bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns watch:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
wrapper_packet_origin start lower creation_body entry msg packet ->reached Qz1d.entry_call start creation_body entry ->
owns packet(w2n stop-w2n packet) ->w2n msg+176<=w2n packet ->w2n packet+96<=w2n stop ->
(forall a,watch a ->w2n a+8<=w2n packet) ->(forall a,watch a ->exists b len,owns b len /\contained_word b len a) ->
digit_workspace_before start pl ->input_nibble_order start pl ->w2n sponge_frontier<=w2n pl ->w2n pl<=w2n bs ->w2n pl<=w2n arr+128 ->w2n pl<=floor ->
(forall a,watch a ->w2n pl<=w2n a) ->
(forall b len,add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first) packet stop b len ->owns b len) ->
watch(msg+n2w 24)%w ->watch(msg+n2w 32)%w ->gas_cell entry msg 24=Word(n2w 0) ->
(exists key,gas_cell entry msg 32=Word key /\owned_query 20 owns key) ->
watch(msg+n2w 16)%w ->(exists sender,gas_cell entry msg 16=Word sender /\owned_query 20 owns sender) ->
watch(msg+n2w 48)%w ->empty_creation entry msg fence ->(forall a,environment_word msg fence a ->watch a) ->
(forall a,watch a ->~(w2n log<=w2n a<w2n log+journal_bytes)) ->
creation_journal_bounds bs tx log bo arr floor ->
creation_journal_names entry log ->
(forall s,caller_path(child_binding(strlit "process_message"))create_route s creation_body entry ->
lower<=clock s ->commit_rows s tx fence) ->
creation_replay_sites entry lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns watch ->
creation_opened_sites entry start lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns watch ->
creation_process_site entry lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet(w2n stop-w2n packet)owns watch.
Proof.
intros D start U P Origin Root Owned Room Span Before Cover Digit Nib Sponge Bl Arr Floor Low Includes W24 W32 Zero (key & K & Query) W16 (sender & SCell & SQ) W48 Env0 WatchEnv Away Geo Journal Rows Replay Sites s ls rt fr mid Path At Enter call Name Ev Time R Cells.
pose proof(entry_reached creation_body entry create_route s _ _ process_body ls rt At ltac:(split;reflexivity) Enter)as Inside.
assert(OriginCall:wrapper_packet_origin start lower process_body call msg packet).
{ destruct Origin as(site & ls0 & ret & V & E & Ex & C & N & Hp & Earlier);exists site,ls0,ret;
exact(conj V(conj E(conj Ex(conj C(conj N(conj Hp(reached_trans _ _ _ _ _ _ Earlier Inside))))))). }
set(wide:=add_interval owns packet stop).
assert(Down:forall b len,wide b len ->owns b len)by(intros b len [B|[-> ->]];assumption).
assert(Lift:forall x:state 64 HostMemory.HostMemory,registered_heap x bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet) <->
registered_heap x bs pl rows n bo arr tx log buf ws dir floor msg fence first wide packet(w2n stop-w2n packet)).
{ intros x;split;intros(G & Cat);split;try exact Cat.
- exact(runtime_table_restriction x bs tx msg fence first owns wide Down G).
- exact(runtime_table_restriction x bs tx msg fence first wide owns (fun b len O=>or_introl O) G). }
assert(Below:forall h,heap_ptr_at call h ->forall a,watch a ->w2n a+8<=w2n h).
{ intros h H a W;pose proof(proj1 R)as(h0 & os & fs & ws0 & Ptr & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Fits).
unfold heap_ptr_at in Ptr,H;rewrite Ptr in H;injection H as <-;pose proof(Fits _ _ Owned);pose proof(Before a W);lia. }
enough(Broad:registered_heap mid bs pl rows n bo arr tx log buf ws dir floor msg fence first wide packet(w2n stop-w2n packet) /\forall a,watch a ->memory mid a=memory call a)by(exact(conj(proj2(Lift mid)(proj1 Broad))(proj2 Broad))).
refine(registered_process_return_reached input ctxt s0 k lower bo arr pl rows n bs ws D U P call mid fr msg tx log buf dir floor fence first packet stop owns watch OriginCall
(reached_trans _ _ _ _ _ _ Root Inside) Ev Time Name Room Span Below (proj1(Lift call)R) _).
intros after last h OpenPath Frame Names Oa Ra Run Cut Cur Child Msg Layout Cap Link Handle _ _ Init.
assert(Wa:forall a,watch a ->memory after a=memory entry a).
{ intros a A;rewrite(table_older_words _ _ _ _ Frame);[exact(Cells a A)|exact(Below h (table_heap_before _ _ _ _ Frame)a A)]. }
assert(AtCall:commit_rows call tx fence).
{ change(commit_rows s tx fence);apply(Rows s Path).
pose proof(evaluate_clock _ _ _ _ Ev);change(clock mid<=clock s-1)in H;lia. }
assert(AfterRows:commit_rows after tx fence).
{ refine(commit_rows_heap_frame call after bs tx msg fence first owns h h (proj1 R) _ Frame AtCall).
apply Includes;left;left;left;unfold withdrawal_block_regions;right;right;right;right;right;auto. }
pose proof(Sites s ls rt fr mid Path At Enter Name Ev Time R Cells after last h Frame Oa Ra Run Cut Cur Child Msg Layout Cap Link Handle (proj2(Lift after)Init) AfterRows ltac:(unfold gas_cell;rewrite(Wa _ W24);exact Zero) ltac:(exists key;split;[unfold gas_cell;rewrite(Wa _ W32);exact K|exact Query]) Wa)as Writers.
pose proof Cur as(rootRec & RootCur & RootLow & _).
pose proof Layout as(RootRecord & _ & sameRec & RootKey & RootGap).
rewrite RootCur in RootKey;injection RootKey as <-.
set(cursor:=(rootRec+n2w 103)%w).
assert(Address:w2n cursor=w2n rootRec+103)by(unfold cursor;rewrite frame_slot_offset by(pose proof(w2n_lt fr);lia);reflexivity).
set(Seed:=fun st:state 64 HostMemory.HostMemory=>commit_rows st tx fence /\FLOOKUP(globals st)(strlit "cur_cont")=Some(ValWord rootRec) /\fresh_logs_above st fr cursor /\placed_stack st fr /\gas_cell st fr 16=Word(n2w 0)).
assert(InitialStack:placed_stack after fr /\gas_cell after fr 16=Word(n2w 0)).
{ destruct(raised_transaction_cut _ _ _ U P)as(U1 & P1).
destruct(initialized_preparation_stack input ctxt s0 k lower after D U1 P1
(reached_trans _ _ _ _ _ _ Ra(child_tail_preparation_site after)) ltac:(pose proof(evaluate_clock _ _ _ _ Run);lia))
as(other & rec0 & _ & _ & _ & Named0 & _ & _ & Stack0).
unfold active_child in Named0;rewrite(proj1(proj2 Layout))in Named0;injection Named0 as <-;split;[exact Stack0|].
exact(initialized_preparation_height input ctxt s0 k after fr D (reached_trans _ _ _ _ _ _ Ra(child_tail_preparation_site after)) (proj1(proj2 Layout))). }
assert(InitialSeed:Seed after)by(exact(conj AfterRows(conj RootCur(conj(opened_creation_logs input ctxt s0 k after fr rootRec D Ra Layout RootCur) InitialStack)))).
refine(registered_child_return_with_link True Seed input ctxt s0 k lower bo arr pl rows n bs ws D U P after last fr msg tx log buf dir floor fence first packet stop owns watch Oa Ra Run Cut Cur Child Msg Layout Cap Link Handle Room Span Init InitialSeed _ _ _ _ _ _ _).
- intros x y E Rx;change(Seed(state_frame y));now rewrite E.
- intros x y hp Reg Frame0 (Gl & Cells0) (Qx & NameX & LogsX & StackX & HeightX);split.
+ refine(commit_rows_heap_frame x y bs tx msg fence first owns hp hp (proj1(proj2(Lift x)Reg)) _ Frame0 Qx).
apply Includes;left;left;left;unfold withdrawal_block_regions;right;right;right;right;right;auto.
+ split;[now rewrite Gl|split;[|split;[exact(snapshot_placed_fields x y fr rootRec RootRecord RootGap StackX Gl (Cells0 rootRec NameX))|]]].
2:{ rewrite <-HeightX;apply(Cells0 rootRec NameX).
pose proof(proj2(operand_stack_field_offset fr rootRec _ RootRecord RootGap (ex_intro _ 16 (conj (or_intror(or_introl eq_refl)) eq_refl))))as Above.
intro Same;rewrite Same,frame_slot_offset in Above by(pose proof(w2n_lt fr);lia);lia. }
apply(fresh_log_fields_memory_frame x y fr cursor RootRecord LogsX).
intros a Later;apply(Cells0 rootRec NameX);intro Equal;subst a;rewrite frame_slot_offset in Later by(pose proof(w2n_lt fr);lia);lia.
- intros st (_ & _ & _ & S) _;exact S.
- intros st ptr (_ & NamedRec & Fresh & _) _ H;rewrite NamedRec in H;injection H as <-.
replace(w2n rootRec+104)with(w2n cursor+1)by lia;exact(fresh_scratch_log_vector st fr cursor ltac:(lia) Fresh).
- intros a A;destruct(Cover a A)as(b & len & O & Fit);exists b,len;exact(conj(or_introl O)Fit).
- intros p u r z Kind To Ex Tmath AtWords StartLink StartRows Placed G.
destruct(classic(p=depth_prepare))as[->|Remaining].
+ destruct(empty_environment_frame entry after msg fence (proj1 Env0) (fun a W=>Wa a(WatchEnv a W)))as(_ & _ & Env & Empty).
destruct Kind as[(_ & Eq & raised & v & ->)|([Bad|(Bad & _)] & _)];try discriminate Bad.
pose proof(f_equal fst Eq:memory u=memory after)as Mem;pose proof(f_equal snd Eq:globals u=globals after)as Gl.
assert(Ru:reached Qz1d.entry_call start depth_prepare u)by(exact(reached_trans _ _ _ _ _ _ Ra To)).
assert(Ou:wrapper_packet_origin start lower depth_prepare u msg packet).
{ destruct Oa as(site & ls0 & ret0 & V & E & Ex0 & C & N & Hp & Earlier);exists site,ls0,ret0.
exact(conj V(conj E(conj Ex0(conj C(conj N(conj Hp(reached_trans _ _ _ _ _ _ Earlier To))))))). }
pose proof(path_mapped _ _ _ _ (conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D):mapped start) Ru)as Mu.
destruct Layout as(Record & Active & rec & NameRec & GapRec).
destruct(reached_depth_record_order start u (evaluate_decls_functions _ guestAst s0 D) Ru)as(_ & current & NameCur & fp & sp & Fp & Sp & Bound).
rewrite Gl,NameRec in NameCur;injection NameCur as <-.
rewrite RootCur in NameRec;injection NameRec as <-.
destruct(StartRows(or_introl eq_refl))as(RowsU & NameU & FreshU & StackU & HeightU).
assert(NameZ:FLOOKUP(globals z)(strlit "cur_cont")=Some(ValWord rootRec)).
{ rewrite(full_globals_sound _ _ (@checked_keys_sound _ _) _ (proj2 depth_frame_keys) u z _ (proj1 Mu) Ex);exact NameU. }
assert(Order:scratch_order(w2n cursor)(globals u))by(exists fp,sp;split;[exact Fp|split;[exact Sp|lia]]).
enough(B:registered_heap z bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet (w2n stop-w2n packet) /\(forall a,watch a ->memory z a=memory u a) /\gas_cell z fr 112=Word msg /\commit_rows z tx fence /\fresh_logs_above z fr cursor /\forall a,operand_stack_field fr a ->memory z a=memory u a).
{ destruct B as(Rz & W & L & Qz & LogsZ & Fields).
pose proof(depth_stack_from_fields u z fr raised v (proj1 Mu) StackU Ex Fields)as StackZ.
refine(conj(conj(proj1(Lift z)Rz)W)(conj(fun _ _=>L)(conj(fun _=>conj Qz(conj NameZ(conj LogsZ (conj StackZ (eq_trans (Fields _ (ex_intro _ 16 (conj (or_intror(or_introl eq_refl)) eq_refl))) HeightU))))) _)));intros _ Bad;discriminate Bad. }
refine(registered_empty_creation_depth input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns watch u z v key raised fr fence cursor D U P Nib Sponge Bl Arr Floor Ou Ru Ex Tmath Room (fun a W=>conj(Low a W)(Before a W)) Includes Cover Record ltac:(lia) FreshU Order _ _ _ _ _ _ Query (proj2(Lift u)G) RowsU).
* unfold active_child;now rewrite Gl.
* split;[exact(scalar_frame_access u fr 112 Mu Record ltac:(lia) eq_refl)|unfold gas_cell in *;now rewrite Mem].
* unfold gas_cell in *;now rewrite Mem.
* unfold gas_cell in *;now rewrite Mem.
* unfold gas_cell;rewrite Mem,(Wa _ W24);exact Zero.
* unfold gas_cell;rewrite Mem,(Wa _ W32);exact K.
+ assert(Code:gas_cell u msg 104=Word(n2w 0)).
{ unfold gas_cell;pose proof(WatchEnv _ (or_intror(or_intror eq_refl)))as Seen.
rewrite(AtWords _ Seen),(Wa _ Seen);exact(proj2 Env0). }
pose proof(Writers p u r z Kind To Ex Tmath Remaining Code)as SitesAt.
destruct(bool_decide(p=driver))eqn:IsDriver.
* apply bool_decide_spec in IsDriver;subst p.
destruct Kind as[(Wrong & _)|(_ & v & ->)];[contradiction|].
pose proof(path_mapped _ _ _ _ (conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D):mapped start)
(reached_trans _ _ _ _ _ _ Ra To))as Mu.
assert(Restore:restore_steps bs pl rows n bo arr tx log buf ws dir floor msg fence first packet (w2n stop-w2n packet) owns watch driver u lower).
{ intros q args x body ls0 rt0 out fin Hit.
exact(creation_restore_step entry lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns watch
(path_mapped _ _ _ _ (conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D):mapped start) Root)
Includes Room Cover Replay q args x body ls0 rt0 out fin
(reached_trans _ _ _ _ _ _ Inside(reached_trans _ _ _ _ _ _ OpenPath(reached_trans _ _ _ _ _ _ To Hit)))). }
destruct(Placed I eq_refl)as(StackHead & LogsHead & Height & ActiveHead & HeadLink).
assert(TargetOwned:balance_target_owned owns u).
{ intros ev0 A;unfold active_child in A,ActiveHead;rewrite ActiveHead in A;injection A as <-.
exists msg,key;split;[|split;[exact HeadLink|split;[|exact Query]]].
- pose proof(proj1(proj2(Lift u)G))as(hp0 & os & fs & warm & Ptr0 & Al0 & Max0 & BL & TL & MF & Fst & Limit & BG & TG & Block & Tx & Warm & Gr & ND & Bounds).
destruct(Bounds _ _ Owned)as(_ & _ & Top);change(w2n hp0<=scratchStart)in Max0;lia.
- unfold gas_cell;rewrite(AtWords _ W32),(Wa _ W32);exact K. }
assert(Effect:registered_heap z bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet (w2n stop-w2n packet) /\forall a,watch a ->memory z a=memory u a).
{ destruct(classic(settled_root_entry u))as[Stopped|ActiveRoot].
- exact(finished_root_registered bs pl rows n bo arr tx log buf ws dir floor msg fence first packet _ owns watch u z v Mu Owned Room Stopped Ex (proj2(Lift u)G)).
- destruct(classic(matched_empty_root u))as[Matched|Different].
+ destruct(source_work_total statement_steps driver u)as(cost & Work).
exact(proj2(registered_empty_root u z v cost bs pl rows n bo arr tx log buf ws dir floor msg fence first packet _ owns watch
Mu Matched Owned Room Before Ex Work (proj2(Lift u)G))).
+ exact(registered_driver_from_sites bs pl rows n bo arr tx log buf ws dir floor msg fence first packet (w2n stop-w2n packet) owns watch start u z v lower
(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D):mapped start) (reached_trans _ _ _ _ _ _ Ra To) Mu Owned Room Before Ex Tmath
(fun en fin rv=>initialized_blob_words input ctxt s0 k en fin pl rv D Digit)
(Includes _ _ (or_introl(message_prefix_region bs pl rows n bo arr tx log (BuilderKeyBuffer buf) fence first)))
Bl Floor Arr Low
(fun en fin val target ev0 rec0 origin Hit=>initialized_getter_observation input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns watch process_child_tail after
D U P Nib Sponge Bl Arr Floor Oa Ra Room (fun x X=>conj(Low x X)(Before x X)) Includes Cover
en fin val target ev0 rec0 origin (reached_trans _ _ _ _ _ _ To Hit))
TargetOwned ltac:(intros ev0 A;unfold active_child in A,ActiveHead;rewrite ActiveHead in A;injection A as <-;unfold cell_nat;rewrite Height;reflexivity)
StackHead Restore (SitesAt eq_refl ActiveRoot Different LogsHead Height TargetOwned) (proj2(Lift u)G)). }
destruct Effect as(Gr & W).
split;[exact(conj(proj1(Lift z)Gr)W)|split;[intros _ SiteEq;discriminate SiteEq|split;[intros SiteEq;discriminate SiteEq|intros _ SiteEq;discriminate SiteEq]]].
* destruct Kind as[(Wrong & _)|([Wrong|(-> & NQ & Active & Fr & Empty & rec & Cur0 & Low0 & Gap)] & v & ->)].
-- contradiction.
-- subst p;rewrite(proj2(bool_decide_spec _)eq_refl)in IsDriver;discriminate.
-- pose proof(path_mapped _ _ _ _ (conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D):mapped start)
(reached_trans _ _ _ _ _ _ Ra To))as Mu.
assert(Ou:wrapper_packet_origin start lower (function_body guestFn_frame_start) u msg packet).
{ destruct Oa as(site & ls0 & rt0 & V & E & Ex0 & C & N & Hp & Earlier);exists site,ls0,rt0.
exact(conj V(conj E(conj Ex0(conj C(conj N(conj Hp(reached_trans _ _ _ _ _ _ Earlier To))))))). }
assert(J:forall x,reached (function_body guestFn_frame_start) u (function_body guestFn_move_ether) x ->creation_journal_names x log).
{ intros x Visit;refine(creation_journal_reached creation_body entry _ x log (proj1(path_mapped _ _ _ _ (conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D):mapped start) Root)) ltac:(split;reflexivity) _ Journal).
exact(reached_trans _ _ _ _ _ _ Inside(reached_trans _ _ _ _ _ _ OpenPath(reached_trans _ _ _ _ _ _ To Visit))). }
assert(Target:gas_cell u msg 32=Word key)by(unfold gas_cell;rewrite(AtWords _ W32),(Wa _ W32);exact K).
assert(SenderU:Qz1fe9.message_sender_region u bs tx msg fence first).
{ exists sender,owns;split;[unfold gas_cell;rewrite(AtWords _ W16),(Wa _ W16);exact SCell|exact(conj SQ(proj1(proj2(Lift u)G)))]. }
destruct(StartRows(or_intror eq_refl))as(ReadyU & CurU & LogsU & _).
assert(StartLogs:exists ptr,FLOOKUP(globals u)(strlit "cur_cont")=Some(ValWord ptr) /\scratchStart<=w2n(ptr+n2w 103)%w /\w2n ptr+104<=w2n fr /\fresh_logs_above u fr(ptr+n2w 103)%w).
{ exists rootRec;split;[exact CurU|split;[change(scratchStart<=w2n cursor);lia|exact(conj RootGap LogsU)]]. }
pose proof(creation_start_from_transfer_inputs input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns watch u fr D U P Nib Sponge Bl Arr Floor Ou (reached_trans _ _ _ _ _ _ Ra To) Room (fun a W=>conj(Low a W)(Before a W)) Includes Cover (ex_intro _ key(conj Target Query)) Active Fr (StartLink I eq_refl) Away Geo J StartLogs ReadyU SenderU)as Actions.
set(seen:=fun a=>watch a \/startup_observed_field fr a).
assert(ActionsFields:creation_start_sites bs pl rows n bo arr tx log buf ws dir floor msg fence first packet(w2n stop-w2n packet)owns seen u lower).
{ intros en V Fm T0 R0 q f args x b ls0 sh o t Pick H Hq E Run0 Flow Time0 Rx.
destruct(Actions en V Fm T0 R0 q f args x b ls0 sh o t Pick H Hq E Run0 Flow Time0 Rx)as((Rt & Keep) & Logs).
split;[|exact Logs];split;[exact Rt|intros a [Aw|Field];apply Keep;[exact(or_introl Aw)|right;exact(proj2(startup_field_offset fr rec a Fr Gap Field))]]. }
assert(SeedStart:scratch_log_vector_from u fr (w2n rec+104)).
{ rewrite Cur0 in CurU;injection CurU as Erec;subst rec.
replace(w2n rootRec+104)with(w2n cursor+1)by lia;exact(fresh_scratch_log_vector u fr cursor ltac:(lia) LogsU). }
destruct(registered_start_with_vector bs pl rows n bo arr tx log buf ws dir floor msg fence first packet (w2n stop-w2n packet) owns seen True u z fr rec v lower
Mu Owned Room ltac:(intros a [Old|Field];[exact(or_introl(Before a Old))|exact(or_intror Field)]) Active Fr Empty Cur0 Low0 Gap
(or_intror(conj(or_introl(WatchEnv _ (or_intror(or_intror eq_refl))))(conj Code(conj(StartLink I eq_refl) ActionsFields)))) Ex Tmath (proj2(Lift u)G) (fun _=>SeedStart))as(Gr & W & Vec).
split;[exact(conj(proj1(Lift z)Gr)(fun a A=>W a(or_introl A)))|split;[intros _ SiteEq;discriminate SiteEq|split;[intros SiteEq;discriminate SiteEq|intros _ _;split;[intros a Field;exact(W a(or_intror Field))|intros ptr Found;rewrite Cur0 in Found;injection Found as <-;exact(Vec I)]]]].

- intros depth finish v handler done Dp E Rv Reach Same L Snap (bank & Bank & SavedCell) Kept Ex G.
assert(Md:mapped depth)by(exact(path_mapped _ _ _ _ (conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D):mapped start)(reached_trans _ _ _ _ _ _ Ra Dp))).
destruct(empty_environment_frame entry after msg fence (proj1 Env0) (fun a W=>Wa a(WatchEnv a W)))as(MsgCap & _ & Env & Empty).
pose proof(f_equal fst E:memory depth=memory after)as Mem.
pose proof(f_equal snd E:globals depth=globals after)as Gl.
pose proof(proj1 Layout)as Rec.
assert(Fields:handler_frame_cells fr)by(apply constructor_cells;rewrite <-(proj2 Md);apply(scalar_frame_access depth fr _ Md Rec);[lia|reflexivity|lia|reflexivity]).
assert(Match:snapshot_matches handler).
{ apply Snap;rewrite <-Gl;refine(empty_depth_keeps_journal depth finish fr msg fence _ Md _ Rec Fields _ MsgCap _ _ Rv _);
[rewrite Gl;exact(proj1(proj2 Layout))|unfold gas_cell;now rewrite Mem|unfold gas_cell;now rewrite Mem|unfold gas_cell;now rewrite Mem|reflexivity]. }
assert(Active:active_child handler fr).
{ unfold active_child;rewrite(f_equal (@globals _ _) Same:globals handler=globals finish).
rewrite(full_globals_sound _ _ (@checked_keys_sound _ _) _ (proj1 depth_frame_keys) depth finish _ (proj1 Md) Rv),Gl.
exact(proj1(proj2 Layout)). }
assert(Hmsg:has_word handler(strlit "msg")msg)by(unfold has_word;now rewrite L).
pose proof(proj2(Lift handler)G)as LocalReg.
assert(Cell:gas_cell handler msg 48=Word bank).
{ unfold gas_cell in *;rewrite(Kept _ W48);exact SavedCell. }
destruct(raised_transaction_cut _ _ _ U P)as(U1 & P1).
destruct(registered_reservoir_handler start handler done lower fr msg bank (ValWord fr)
bs pl rows n bo arr tx log buf ws dir floor fence first owns packet (w2n stop-w2n packet)
(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D))
(declaration_base _ _ _ D) U1 P1 (reached_trans _ _ _ _ _ _ Ra Reach)
ltac:(pose proof(reached_return_time _ _ _ _ Reach)as Tdone;rewrite Run,Ex in Tdone;cbn[snd]in Tdone;pose proof(evaluate_clock _ _ _ _ Ex);lia)
Rec Active Hmsg Match Bank Cell Ex Owned Room LocalReg)as(Final & Words).
split;[exact(proj1(Lift done)Final)|intros a W;exact(Words a(Before a W))].
Qed.
End Qz2daa.

Module Qz2dab.
Import Base.
Import words.
Import panSem.
Import Qzdb Qz67e Qzf0b.

Import Qz1fe9.
Import Qz1bf9 Qz18bb.
Lemma sender_and_operand {F}(s:state 64 F)bs tx msg fence first (owns extra:word 64->N->Prop)key:
let current:=fun b len=>owns b len \/extra b len in
runtime_tables_owning s bs tx msg fence first current ->owned_query 20 current key ->
message_sender_region s bs tx msg fence first ->
exists (both:word 64->N->Prop) sender,let wide:=fun b len=>owns b len \/both b len in
runtime_tables_owning s bs tx msg fence first wide /\owned_query 20 wide key /\
gas_cell s msg 16=Word sender /\owned_query 20 wide sender.
Proof.
intros current Tables (Fit & Cover) (sender & region & Cell & (SFit & SCover) & SGroup).
exists(fun b len=>extra b len \/region b len),sender;cbv zeta.
split.
- refine(runtime_table_restriction s bs tx msg fence first _ _ _
(combine_runtime_regions s bs tx msg fence first current region Tables SGroup)).
unfold current;tauto.
- split;[split;[exact Fit|]|split;[exact Cell|split;[exact SFit|]]].
+ intros a W;destruct(Cover a W)as(b & len & R & C);exists b,len;unfold current in R;tauto.
+ intros a W;destruct(SCover a W)as(b & len & R & C);exists b,len;tauto.
Qed.
End Qz2dab.

Module Qz2dac.
Import Qz2d73.
Import Qzd2f Qz1bd5 Qz1915.
Import Qz2d71 Qzdc9.
Import Qzf0b Qz67e.
Import Qz2d7e Qz2d89 Qz2d80 Qz50 Qz18f8 Qz1e72 Qzd57 Qz2d7a Qz2d7d Qz2d79.
Import Qz2d8a Qz18f3 Qz18ee Qz18af Qz2026 Qz51.
Import panLang.
Import Qz2d8b Qz2daa.
Import Qz2d72 Qz46 Qzdb.
Import string.
Import mlstring.
Import Qz1.
Import Qz18ad Qz2d7c.
Import Base Classical.
Import words.
Import panSem.
Import Ast.
Import Qz2d7b Qz9ff Qz9d6 Qz2f0 Qz437 Qz18ed Qz18e7 Qz18f7 Qz18be Qz18a4 Qz3 Qz1d Qz17 Qz7e Qz19d Qz2ff Qz162 Qz1822 Qz67b Qzd62 Qzd6b Qzd68.
Open Scope N_scope.

Section Updates.
Context {F:Type}(start:state 64 F)(lower:N) (bo arr pl rows n bs ws:word 64).
Definition creation_updates_for msg tx log buf dir floor fence first base (watch:word 64->Prop):=
forall en mid val packet stop,
let child:=function_body guestFn_process_create_message in
let owns:=add_interval base packet stop in
let registered:=fun s=>registered_heap s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet) in
wrapper_packet_origin start lower child en msg packet ->reached Qz1d.entry_call start child en ->
evaluate(child,en)=(Some(panSem.Return val),mid) ->lower<=clock mid ->
w2n msg+176<=w2n packet ->w2n packet+96<=w2n stop ->(forall a,watch a ->w2n a+8<=w2n packet) ->
has_word en(strlit "msg")msg ->gas_cell en msg 24=Word(n2w 0) ->empty_creation en msg fence ->creation_process_seed en bs tx msg fence first owns ->registered en ->
forall key (extra:word 64->N->Prop),let protected:=fun b len=>owns b len \/extra b len in
gas_cell en msg 32=Word key ->runtime_tables_owning en bs tx msg fence first protected ->
owned_query 20 protected key ->
let seen:=fun a=>watch a \/a=(msg+n2w 32)%w \/a=(msg+n2w 24)%w \/environment_word msg fence a \/a=(msg+n2w 48)%w \/a=(msg+n2w 16)%w in
creation_publication_with en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop protected seen
(creation_opened_sites en start lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop protected seen).




End Updates.
Import SourceSemantics.
Import Qz18d3 Qz18d1 Qz9b7 Qz60f Qz1830 Qz436 Qzf0b Qza15 Qz9e3 Qzd0d Qzd19 Qz1a3 Qz31f Qz45f Qz1 Qz4b Qzd6a.
Import panProps.

Import Qz18b1 Qz18d0 Qz22 Qz18bb.
Import Qz1fe9 Qz2d70 Qz2dab.
Definition creation_journal_seed {F}(s:state 64 F)bs tx log msg fence first owns:=
creation_process_seed s bs tx msg fence first owns /\creation_journal_names s log /\empty_creation s msg fence /\gas_cell s msg 24=Word(n2w 0) /\creation_placement s msg /\message_sender_region s bs tx msg fence first.
Lemma creation_journal_seed_frame {F}(s t:state 64 F)bs tx log msg fence first owns:
state_frame t=state_frame s ->creation_journal_seed s bs tx log msg fence first owns ->creation_journal_seed t bs tx log msg fence first owns.
Proof.
intros E (Rows & J & Env & Z & Loc & Sender);split;[exact(creation_process_seed_frame s t bs tx msg fence first owns E Rows)|].
split;[change(creation_journal_names(state_frame t)log);now rewrite E|].
split;[apply(empty_creation_frame s t msg fence Env);intros;now rewrite(f_equal (@memory 64 F)E : memory t=memory s)|].
split;[unfold gas_cell in *;now rewrite(f_equal (@memory 64 F)E : memory t=memory s)|split;[|exact(message_sender_same_frame s t bs tx msg fence first E Sender)]].
apply(creation_placement_keep s t msg);[unfold gas_cell;now rewrite(f_equal (@memory 64 F)E : memory t=memory s)|exact Loc].
Qed.
Import Qz1e2a Qz9ec.
Theorem creation_updates_sound input ctxt s0 k lower bo arr pl rows n bs ws msg tx log buf dir floor fence first base watch:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
digit_workspace_before start pl ->input_nibble_order start pl ->w2n sponge_frontier<=w2n pl ->w2n pl<=w2n bs ->
w2n pl<=w2n arr+128 ->w2n pl<=floor ->(forall a,watch a ->w2n pl<=w2n a) ->
(forall b len,message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->base b len) ->
(forall a,watch a ->exists b len,base b len /\contained_word b len a) ->
creation_journal_bounds bs tx log bo arr floor ->(forall a,watch a ->~(w2n log<=w2n a<w2n log+journal_bytes)) ->
w2n(block_key_address bs)+52<=w2n arr+128 ->
(forall a,watch a ->w2n a+8<=w2n(block_key_address bs) \/w2n(block_key_address bs)+52<=w2n a) ->
creation_updates_for start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first base watch ->
creation_child_layouts_between start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first base watch
(fun en packet stop=>creation_deploy_operand en bs tx msg fence first(add_interval base packet stop) /\creation_cold_rows en tx fence /\creation_journal_names en log /\empty_creation en msg fence /\gas_cell en msg 24=Word(n2w 0) /\creation_placement en msg /\message_sender_region en bs tx msg fence first)
(fun st packet stop=>creation_journal_seed st bs tx log msg fence first(add_interval base packet stop)).
Proof.
intros D start U P Digit Nib Sponge Bl Arr Floor Low Included Covered Bounds Away KeyEnd Scratch Sources en mid child val packet stop owns registered [[-> ((KeyRegion & Target) & InitialStorage & InitialNames & Env & Zero & Loc & SenderSeed)]|(-> & Named & Seed & Names & Env & Zero & Loc & SenderSeed)] Origin Root Run Time Room Fit Before Init.
- assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
destruct KeyRegion as(key & previous & Addr & Gr0 & Q0).
destruct(sender_and_operand en bs tx msg fence first owns previous key Gr0 Q0 SenderSeed)
as(extra & sender & Gr & Operand & SenderCell & SenderQuery).
set(wide:=fun b len=>owns b len \/extra b len).
set(seen:=fun a=>watch a \/a=(msg+n2w 32)%w \/a=(msg+n2w 24)%w \/environment_word msg fence a \/a=(msg+n2w 48)%w \/a=(msg+n2w 16)%w).
pose proof Gr as(h0 & os0 & fs0 & ws0 & Ptr0 & _ & _ & Bt & Tf & Fm & Mf & _).
assert(BoundTarget:w2n(msg+n2w 32)%w=w2n msg+32)by(rewrite frame_slot_offset by(pose proof(w2n_lt packet);lia);reflexivity).
assert(BoundRecipient:w2n(msg+n2w 24)%w=w2n msg+24)by(rewrite frame_slot_offset by(pose proof(w2n_lt packet);lia);reflexivity).
assert(FieldSpan:forall a,a=(msg+n2w 32)%w \/a=(msg+n2w 24)%w \/environment_word msg fence a \/a=(msg+n2w 48)%w \/a=(msg+n2w 16)%w ->
w2n fence<=w2n a /\w2n a+8<=w2n msg+176).
{ intros a [->|[->|[Field|[->| ->]]]];[lia|lia|exact(environment_word_bounds en msg fence a (proj1 Env) Field)|rewrite frame_slot_offset by(pose proof(w2n_lt packet);lia);lia|rewrite frame_slot_offset by(pose proof(w2n_lt packet);lia);lia]. }
assert(BeforeSeen:forall a,seen a ->w2n a+8<=w2n packet)by(intros a [W|Fields];[exact(Before a W)|pose proof(FieldSpan a Fields);lia]).
assert(LowSeen:forall a,seen a ->w2n pl<=w2n a)by(intros a [W|Fields];[exact(Low a W)|pose proof(FieldSpan a Fields);lia]).
assert(Broad:creation_cold_rows mid tx fence /\registered_heap mid bs pl rows n bo arr tx log buf ws dir floor msg fence first wide packet(w2n stop-w2n packet) /\
forall a,seen a ->memory mid a=memory en a).
{ refine(deployable_storage_return input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop wide seen en mid val D U P Nib Sponge Bl Origin Root Run Time Room BeforeSeen _ (ex_intro _ key(conj Addr Operand)) _ (conj Gr (proj2 Init)) InitialStorage).
{ intros b len [B|B];left;[left;now apply Included|now right]. }
split.
{ apply(deployable_read_setters en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop wide seen (path_mapped _ _ _ _ M Root)).
- intros b len [B|B];left;[left;now apply Included|now right].
- intros a [W|Fields].
+ destruct(Covered a W)as(b & len & R & C);exists b,len;split;[left;now left|exact C].
+ exists fence,(w2n first-w2n fence);split;[left;left;apply Included;right;auto|pose proof(FieldSpan a Fields);unfold contained_word;lia].
- exact(ex_intro _ key(conj Addr Operand)). }
intros body x z v Kind At Ev Cut Reg.
pose proof(reached_trans _ _ _ _ _ _ Root At)as To.
destruct(wrapper_path_nibble input ctxt s0 k lower _ en msg packet body x pl D Origin At Nib)as(nib & Bound & Gap).
pose proof(path_code _ _ (proj1 M) _ _ To)as C.
split.
+ exact(account_witness_mode false body input ctxt s0 k x z lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet _ nib v wide
Kind ltac:(left;left;apply Included;left;left;right;right;right;right;right;auto) D To Bound ltac:(lia) ltac:(lia) ltac:(lia) U P Reg Ev Cut).
+ destruct(proj1 Reg)as(h & old & fresh & warm & Ptr & Al & Max & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Fits).
intros a W;pose proof(LowSeen a W);pose proof(BeforeSeen a W);pose proof(Fits packet (w2n stop-w2n packet)(or_introl(or_intror(conj eq_refl eq_refl)))).
destruct Kind as[->| ->].
* apply(witness_word_kept x z a v C);[|exact Ev].
apply(initialized_witness_word input ctxt s0 k x z h nib a lower v D To Ptr Max ltac:(lia) Bound);try assumption;lia.
* apply(witness_word_kept_sr x z a v C);[|exact Ev].
apply(initialized_witness_word_sr input ctxt s0 k x z h nib a lower v D To Ptr Max ltac:(lia) Bound);try assumption;lia.
}
destruct Broad as(AfterStorage & (Final & Cat) & Keep);split.
{ intros _;split.
2:{ split;[|split;[apply(empty_creation_frame en mid msg fence Env);intros a W;exact(Keep a(or_intror(or_intror(or_intror(or_introl W)))))|split;[unfold gas_cell;rewrite(Keep _ (or_intror(or_intror(or_introl eq_refl))));exact Zero|split;[exact(creation_placement_keep en mid msg (Keep _ (or_intror(or_introl eq_refl))) Loc)|];exists sender,wide;split;[unfold gas_cell;rewrite(Keep _ (or_intror(or_intror(or_intror(or_intror(or_intror eq_refl))))));exact SenderCell|exact(conj SenderQuery Final)]]]]. exact(creation_journal_run (function_body guestFn_account_deployable) en mid _ log (proj1(path_mapped _ _ _ _ M Root)) ltac:(split;reflexivity) Run InitialNames). }
split;[exact AfterStorage|exists key,extra;split;[|exact(conj Final Operand)]].
unfold gas_cell;rewrite(Keep _ (or_intror(or_introl eq_refl)));exact(Target key Addr). }
split;[split;[|exact Cat]|intros a W;exact(Keep a (or_introl W))].
exact(runtime_table_restriction mid bs tx msg fence first wide owns (fun b len R=>or_introl R) Final).
- destruct(proj2 Seed)as(target & previous & TargetCell & Gr0 & Q0).
destruct(sender_and_operand en bs tx msg fence first owns previous target Gr0 Q0 SenderSeed)
as(key_region & sender & TargetTables & TargetQuery & SenderCell & SenderQuery).
set(protected:=fun b len=>owns b len \/key_region b len).
set(seen:=fun a=>watch a \/a=(msg+n2w 32)%w \/a=(msg+n2w 24)%w \/environment_word msg fence a \/a=(msg+n2w 48)%w \/a=(msg+n2w 16)%w).
pose proof(Sources en mid val packet stop Origin Root Run Time Room Fit Before Named Zero Env Seed Init
target key_region TargetCell TargetTables TargetQuery)as Published.
assert(Protect:forall b len,add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->protected b len).
{ intros b len [B|I];left;[left;now apply Included|now right]. }
pose proof TargetTables as(h0 & os0 & fs0 & ws0 & Ptr0 & _ & _ & Bt & Tf & Fm & Mf & _).
assert(BoundTarget:w2n(msg+n2w 32)%w=w2n msg+32)by(rewrite frame_slot_offset by(pose proof(w2n_lt packet);lia);reflexivity).
assert(BoundRecipient:w2n(msg+n2w 24)%w=w2n msg+24)by(rewrite frame_slot_offset by(pose proof(w2n_lt packet);lia);reflexivity).
assert(FieldSpan:forall a,a=(msg+n2w 32)%w \/a=(msg+n2w 24)%w \/environment_word msg fence a \/a=(msg+n2w 48)%w \/a=(msg+n2w 16)%w ->
w2n fence<=w2n a /\w2n a+8<=w2n msg+176).
{ intros a [->|[->|[Field|[->| ->]]]];[lia|lia|exact(environment_word_bounds en msg fence a (proj1 Env) Field)|rewrite frame_slot_offset by(pose proof(w2n_lt packet);lia);lia|rewrite frame_slot_offset by(pose proof(w2n_lt packet);lia);lia]. }
assert(BeforeSeen:forall a,seen a ->w2n a+8<=w2n packet)by(intros a [W|Fields];[exact(Before a W)|pose proof(FieldSpan a Fields);lia]).
assert(LowSeen:forall a,seen a ->w2n pl<=w2n a)by(intros a [W|Fields];[exact(Low a W)|pose proof(FieldSpan a Fields);lia]).
assert(AwaySeen:forall a,seen a ->~(w2n log<=w2n a<w2n log+journal_bytes)).
{ intros a [W|Fields];[exact(Away a W)|pose proof(FieldSpan a Fields)as FieldRange;destruct Bounds as(_ & H & BoArr & ArrTx & _);lia]. }
assert(Saved:forall a,seen a ->exists b len,protected b len /\contained_word b len a).
{ intros a [A|Fields].
- destruct(Covered a A)as(b & len & R & C);exists b,len;exact(conj(or_introl(or_introl R))C).
- exists fence,(w2n first-w2n fence);split;[apply Protect;left;right;auto|pose proof(FieldSpan a Fields);unfold contained_word;lia]. }
assert(BroadKey:creation_key_at_route en bs tx msg fence first protected).
{ exists target,(fun _ _=>False);split;[exact TargetCell|split].
- apply(runtime_table_restriction en bs tx msg fence first protected _);[intros b len [O|[]];exact O|exact TargetTables].
- destruct TargetQuery as(FitK & Words);split;[exact FitK|].
intros a W;destruct(Words a W)as(b & len & O & C);exists b,len;exact(conj(or_introl O)C). }
split;[intro Wrong;discriminate Wrong|].
enough(Broad:registered_heap mid bs pl rows n bo arr tx log buf ws dir floor msg fence first protected packet(w2n stop-w2n packet) /\forall a,seen a ->memory mid a=memory en a).
{ destruct Broad as((Gr & Cat) & W);split;[split;[|exact Cat]|intros a K;exact(W a(or_introl K))].
exact(runtime_table_restriction mid bs tx msg fence first protected owns (fun b len O=>or_introl O) Gr). }
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
assert(Nonce:creation_nonce_children_post en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet(w2n stop-w2n packet)protected seen (fun st=>commit_rows st tx fence)).
{ intros nonce fin v key extra wide NAt NEv NEnd Key Query Nr Cold;split.
2:{ intros u z value Visit Arg R C Ev.
pose proof(reached_trans _ _ _ _ _ _ NAt Visit)as Path.
destruct(creation_journal_reached (function_body guestFn_process_create_message) en _ u log (proj1(path_mapped _ _ _ _ M Root)) ltac:(split;reflexivity) Path Names)as(J & Cap).
destruct Bounds as(Lo & End & Hi & Tx & Lim).
pose proof(proj1 R)as(h & os & fs & warmRows & Ptr & _).
assert(Ready:commit_rows u tx fence).
{ split;[exact(proj1 C)|exists h;exact(conj Ptr(account_row_at_heap u bs tx msg fence first wide fence h (proj1 R) Ptr (proj2 C)))]. }
refine(registered_regular_commit u z bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop wide seen key value
(path_mapped _ _ _ _ M (reached_trans _ _ _ _ _ _ Root Path))(Arg key Key) Query _ Room _ AwaySeen
Lo ltac:(lia) ltac:(lia) ltac:(lia) J Cap R Ready Ev).
- intros b len B;left;exact(Protect b len B).
- intros a W;destruct(Saved a W)as(b & len & Rb & FitB);exists b,len;exact(conj(or_introl Rb)FitB). }
intros getter z value GAt Arg R ColdG Ev.
pose proof(reached_trans _ _ _ _ _ _ NAt GAt)as Path.
pose proof(reached_return_time _ _ _ _ GAt)as T;rewrite NEv,Ev in T;cbn[snd]in T.
refine(nonce_getter_registered input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop wide seen getter z value key
D U P Nib Sponge Bl Arr Floor _ (reached_trans _ _ _ _ _ _ Root Path) Ev ltac:(lia) Room
(fun a W=>conj(LowSeen a W)(BeforeSeen a W)) _ _ (Arg key Key) Query R ColdG).
- destruct Origin as(site & ls & ret & V & E & Ex & C & N & Hp & Earlier);exists site,ls,ret;exact(conj V(conj E(conj Ex(conj C(conj N(conj Hp(reached_trans _ _ _ _ _ _ Earlier Path))))))).
- intros b len B;left;exact(Protect b len B).
- intros a W;destruct(Saved a W)as(b & len & Rb & C);exists b,len;exact(conj(or_introl Rb)C). }
set(reg:=fun st:state 64 HostMemory.HostMemory=>registered_heap st bs pl rows n bo arr tx log buf ws dir floor msg fence first protected packet(w2n stop-w2n packet)).
assert(Mark:forall s t,mapped s ->memory_globals s=memory_globals en ->memaddrs s=memaddrs en ->be s=be en ->
(forall key,gas_cell en msg 32=Word key ->has_word s(strlit "target")key) ->
evaluate(discard_call(strlit "mark_account_created")[Var Local(strlit "target")],s)=(None,t) ->
reg s ->marked_creation_target t bs tx msg fence first protected /\reg t /\forall a,seen a ->memory t a=memory s a).
{ intros s t Ms Data Dom Byte Target Eval R.
destruct(mark_creation_target_keeps_query en s t bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop protected
Protect Ms R BroadKey Data Dom Byte Target Eval)as(Cold & NamedKey & KeptKey & Rt & Keep).
split;[exact(conj NamedKey(conj KeptKey(Cold(proj1 Seed))))|].
split;[exact Rt|intros a W;destruct(Saved a W)as(b & len & O & C);exact(Keep b len a O C)]. }
assert(Hashed:creation_hashed_sites en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet(w2n stop-w2n packet)protected seen).
{ refine(registered_code_writers en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop protected seen
(path_mapped _ _ _ _ M Root) _ Names Bounds Room BeforeSeen _ AwaySeen _ (fun u V=>wrapper_path_key input ctxt s0 k lower _ en msg packet _ u D Origin V) KeyEnd _ (or_intror(or_introl eq_refl)) (ex_intro _ target(conj TargetCell TargetQuery)) _).
- exact Protect.
- exact Saved.
- intros extra x out key v Cover Visit Arg Query R Ev Cut.
refine(returning_code_account_read input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop extra seen x out v key
D U P Nib Sponge Bl Arr Floor _ (reached_trans _ _ _ _ _ _ Root Visit) Ev Cut Room
(fun a W=>conj(LowSeen a W)(BeforeSeen a W)) _ _ Arg Query R).
+ destruct Origin as(site & ls & ret & V & E & Ex & C & N & Hp & Earlier);exists site,ls,ret;exact(conj V(conj E(conj Ex(conj C(conj N(conj Hp(reached_trans _ _ _ _ _ _ Earlier Visit))))))).
+ intros b len B;apply Cover,Protect;exact B.
+ intros a W;destruct(Saved a W)as(b & len & Rb & C);exists b,len;exact(conj(Cover _ _ Rb)C).
- intros a [W|Fields];[exact(Scratch a W)|right;pose proof(FieldSpan a Fields)as FieldRange;destruct Bounds as(_ & _ & _ & TxEnd & _);lia].
- destruct Published as((Opened & Replay) & Deposit);split;[split;[|exact Replay]|exact Deposit].
exact(placed_creation_process input ctxt s0 k lower en bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop protected seen
D U P Origin Root (Protect _ _ (or_intror(conj eq_refl eq_refl))) Room Fit BeforeSeen Saved Digit Nib Sponge Bl Arr Floor LowSeen Protect (or_intror(or_intror(or_introl eq_refl))) (or_intror(or_introl eq_refl)) Zero (ex_intro _ target(conj TargetCell TargetQuery)) (or_intror(or_intror(or_intror(or_intror(or_intror eq_refl))))) (ex_intro _ sender(conj SenderCell SenderQuery)) (or_intror(or_intror(or_intror(or_intror(or_introl eq_refl))))) Env (fun a W=>or_intror(or_intror(or_intror(or_introl W)))) AwaySeen Bounds Names (fun s Path Cut=>creation_route_nonce_post en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet
(w2n stop-w2n packet) protected seen s (fun st=>commit_rows st tx fence)
(path_mapped _ _ _ _ M Root) Named (proj1(proj1 Seed)) Path Cut (Protect _ _ (or_intror(conj eq_refl eq_refl))) Room BeforeSeen
ltac:(intros x y E Q;change(commit_rows(state_frame y)tx fence);now rewrite E)
ltac:(intros x y Ms Data Dom Byte Bound Eval Rx;destruct(Mark x y Ms Data Dom Byte Bound Eval Rx)as(K & Ry & _);exact(conj K Ry))
Nonce (conj TargetTables(proj2 Init))) Replay Opened). }
assert(Calls:creation_call_sites en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet(w2n stop-w2n packet)protected seen).
{ refine(registered_hash_publication en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet(w2n stop-w2n packet)protected seen start
M (declaration_base _ _ _ D) Root _ (Protect _ _ (or_intror(conj eq_refl eq_refl))) ltac:(lia) ltac:(lia) ltac:(lia) _ Hashed).
- left;left;apply Included;left;left;right;right;right;right;right;auto.
- intros a W;pose proof(LowSeen a W);pose proof(BeforeSeen a W);lia. }
refine(placed_registered_return en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet
(w2n stop-w2n packet) protected seen mid val (path_mapped _ _ _ _ M Root) Run Time
(Protect _ _ (or_intror(conj eq_refl eq_refl))) Room BeforeSeen _ _ Named (proj1(proj1 Seed)) Mark (forget_nonce_post en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet (w2n stop-w2n packet) protected seen (fun st=>commit_rows st tx fence) Nonce) Calls (conj TargetTables(proj2 Init))).
+ exact(Qz2f0.installed_frame_words input ctxt s0 k Qz1d.entry_call _ en _ D Root (or_introl eq_refl)).
+ intros s t fr Visit Exec;pose proof(reached_return_time _ _ _ _ Visit)as T;change(clock(snd(evaluate(function_body guestFn_process_create_message,en)))<=clock(snd(evaluate(Qz2a3.process_body,s))))in T;rewrite Run,Exec in T;cbn[snd]in T.
refine(Qz9d6.wrapper_frame_record start s t _ fr lower M (Qz437.declaration_base _ _ _ D)
_ _ (or_introl eq_refl) (reached_trans _ _ _ _ _ _ Root Visit) Exec ltac:(lia)).
* intros a x f args b ls sh Ok At Here Enter Cut Arena;exact(U a x f args b ls sh Ok At Here Enter ltac:(lia) Arena).
* intros tag x scratch frame At Cut S A;exact(P tag x scratch frame At ltac:(lia) S A).

Qed.
End Qz2dac.

Module Qz2dad.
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
Import Qz5 Qz3 Qz1 Qz3c Qz63 Qz17 Qz51 Qz52 Qz3e Qz39b Qz4b Qz2f9 Qz4c Qz46 Qz15d Qz3a7 Qz5f7 Qz70 Qz159 Qz4d Qz162.

Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qz7e Qz19d Qz1c8 Qz634 Qz63a Qz5f5 Qz638 Qz60f Qz5f2 Qz1d.
Import Qzfe1 Qz63c Qz63b Qz5f6 Qz5f8.
Import Qzdb Qz93b Qz865 Qzfe0 Qz3e Qz349 Qz34b Qz2f7.
Import alignment.
Import Qz2f4 Qzfe2 Qz19b Qzb19 Qz191 Qz2c8 Qz248 Qz464 Qz51 Qz461 Qz466 Qz31f Qz45f Qz2b8 Qz2b7.
Import Qz2ff Qzfe3 Qzfe4 Qz634 Qz5f9 Qz5d9 Qz5dd Qz5dc Qz5db Qz40a Qz63c.
Import Qz320 Qz34f Qzfe5.
Import Qzfe7 Qz9d3 Qz3a5 Qz1a2.
Import Qzfd7 Qz7f Qza5 Qz2f5 Qz4b8 Qz630.
Import Qz194.
Import Qz64 Qzfea Qz183e Qz4b2.
Import Qz29ed Qz14b3 Qz5f6 Qz63b Qzfe1.
Import Qz4be Qz4bf Qz3c Qz242 Qz631.
Example settled_output_route:unique_route[binding_tail](decl_name "used_before_refund")invoke_message message_continuation.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem reached_settlement_floor {F}(start s:state 64 F) lower bo:
mapped start ->base_addr start=n2w sourceBase ->unpaired_releases_from Qz1d.entry_call start(lower+1) ->
saved_pair_words Qz1d.entry_call start(lower+1) ->reached Qz1d.entry_call start message_continuation s ->
lower<=clock s ->FLOOKUP(globals s)(strlit "bo")=Some(ValWord bo) ->
exists out,has_word s(strlit "out")out /\w2n bo+88<=w2n out /\w2n out+96<=dimword 64 /\pointer_property(above_floor(w2n out+96))s.
Proof.
intros M B Prior Saved Site Time Name.
destruct(recover_route _ _ _ _ _ _ settled_output_route (proj1 M) Site)as(c & At & q & u & [= <-] & Edge & _ & <-).
pose proof(path_code _ _ (proj1 M) _ _ At)as C.
destruct(installed_binding_edge _ _ _ _ _ _ _ _ c u settled_output_route C Edge)as(pc & ls & rt & val & z & Entry & Returned & ->).
pose proof Entry as(vs & Args & Look & Tick).
assert(Fn:FLOOKUP guest_table(strlit "process_message_call")=Some([(strlit "msg",One)],(message_wrapper,One)))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ C Fn Look)as ->.
set(en:=set_locals ls(dec_clock c))in *.
assert(W:reached Qz1d.entry_call start message_wrapper en)by(eapply reached_child;[exact At|eapply bound_run;exact Entry]).
destruct(message_buffer_allocated en z val C Returned)as(out & -> & Heap & Room).
destruct(returned_message_after_block_record start en z lower out M B Prior Saved W Time Returned)as(b & Hb & Gap & Fit).
change(FLOOKUP(globals z)(strlit "bo")=Some(ValWord bo))in Name;rewrite Name in Hb;injection Hb as <-.
pose proof(message_wrapper_consumes_clock _ _ _ Returned)as Earlier.
destruct(block_record_before_message start en (lower+1) M B Prior Saved W ltac:(change(lower<=clock z)in Time;lia))as(b & h & _ & Hp & _ & Top).
rewrite Heap in Hp;injection Hp as <-.
exists out;split;[apply bind_same|split;[exact Gap|split;[exact Fit|exact(returned_message_heap_floor en z out C Heap Top Returned)]]].
Qed.
End Qz2dad.

Module Qz2dae.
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
Import Qz5 Qz3 Qz1 Qz3c Qz63 Qz17 Qz51 Qz52 Qz3e Qz39b Qz4b Qz2f9 Qz4c Qz46 Qz15d Qz3a7 Qz5f7 Qz70 Qz159 Qz4d Qz162.

Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qz7e Qz19d Qz1c8 Qz634 Qz63a Qz5f5 Qz638 Qz60f Qz5f2 Qz1d.
Import Qzfe1 Qz63c Qz63b Qz5f6 Qz5f8.
Import Qzdb Qz93b Qz865 Qzfe0 Qz3e Qz349 Qz34b Qz2f7.
Import alignment.
Import Qz2f4 Qzfe2 Qz19b Qzb19 Qz191 Qz2c8 Qz248 Qz464 Qz51 Qz461 Qz4b2 Qz466 Qz31f Qz45f Qz2b8 Qz2b7.
Import Qz2ff Qz1a2 Qzfe3 Qzfe4 Qz634 Qz5f9 Qz5d9 Qz5dd Qz5dc Qz5db Qz40a Qz63c.
Import Qz320 Qz34f.
Import Qzfe7 Qz172.
Import Qzfe8 Qzfe9 Qzfd7 Qz99b Qz46b Qz431 Qz60 Qz4bf Qz31c.
Import Qz1092 Qz2dad Qzfea Qzfe5 Qz1854.
Theorem reached_stable_destination {F}(s u:state 64 F) (out:word 64):
mapped s ->pointer_property(above_floor(w2n out+96))s ->
reached receipt_prefix s stable_element_store u ->
exists dst,eval u(log_index_address(strlit "stable_lp"))=Some(ValWord dst) /\w2n out+96<=w2n dst.
Proof.
intros M Floor At.
destruct stable_element_paths as(Closed & Root & Bad & Shapes & Ex).
destruct(reached_cut _ _ _ Closed _ _ _ _ (proj1 M) Root Bad At)as(p & x & Read & Seen & Path).
pose proof(reached_selected _ _ _ _ _ (proj1 M) Seen Read)as Member.
pose proof(in_map read_signature _ _ Member)as Shape;rewrite Shapes in Shape.
assert(Eq:read_signature p=stable_signature)by(destruct Shape as[<-|[<-|[]]];reflexivity).
destruct(stable_read_spine _ Eq)as(rest & -> & Off).
destruct(reach_first _ _ _ _ Path)as[(E & _)|(q & y & E & Next)];[discriminate E|];inversion E;subst.
match goal with V:eval x stable_ptr_read=Some ?val |- _=>
destruct(stable_buffer_read s x out _ val M Floor Seen V)as(data & -> & Older & Hi) end.
destruct(reach_first _ _ _ _ Next)as[(E0 & _)|(q & z & E0 & R0)];[discriminate E0|];inversion E0;subst.
{ pose proof(excluded_reach _ _ Ex zero_log_index (set_var(strlit "stable_lp")(ValWord data)x) _ _ ltac:(exact(path_code _ _ (proj1 M) _ _ Seen)) eq_refl R0)as X;discriminate X. }
match goal with Zero:evaluate(zero_log_index,_)=(None,?z) |- _ =>
destruct(assignment_state _ _ _ _ Zero)as(v & [= <-] & ->) end.
destruct(reach_first _ _ _ _ R0)as[(E1 & _)|(q & w & E1 & R1)];[discriminate E1|];inversion E1;subst.
- lazymatch type of R1 with reached stable_copy_loop ?st _ _=>assert(Init:stable_cursor st data)end.
{ exists 0;split;[apply bind_other;[discriminate|apply bind_same]|split;[apply bind_same|pose proof(w2n_lt data);lia]]. }
lazymatch type of Init with stable_cursor ?st _=>destruct(reachable_stable_cursor st _ data _ (path_mapped _ _ _ _ M Seen) Init R1)as(i & D & I & Fit) end.
exists(data+n2w(i*8))%w;split;[exact(log_index_value u _ data i D I)|rewrite frame_slot_offset by lia;lia].
- exfalso;lazymatch type of R1 with reached ?tail ?st _ _ =>
pose proof(excluded_reach _ _ Ex tail st stable_element_store u
ltac:(eapply child_code;[|exact E1];exact(path_code _ _ (proj1 M) _ _ Seen)) Off R1)as X;discriminate X end.
Qed.
End Qz2dae.

Module Qz2daf.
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
Import Qz5 Qz3 Qz1 Qz3c Qz63 Qz17 Qz51 Qz52 Qz3e Qz39b Qz4b Qz2f9 Qz4c Qz46 Qz15d Qz3a7 Qz5f7 Qz70 Qz159 Qz4d Qz162.

Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qz7e Qz19d Qz1c8 Qz634 Qz63a Qz5f5 Qz638 Qz60f Qz5f2 Qz1d.
Import Qzfe1 Qz63c Qz63b Qz5f6 Qz5f8.
Import Qzdb Qz93b Qz865 Qzfe0 Qz3e Qz349 Qz34b Qz2f7.
Import alignment.
Import Qz2f4 Qzfe2 Qz19b Qzb19 Qz191 Qz2c8 Qz248 Qz464 Qz51 Qz461 Qz466 Qz31f Qz45f Qz2b8 Qz2b7.
Import Qz2ff Qzfe3 Qzfe4 Qz634 Qz5f9 Qz5d9 Qz5dd Qz5dc Qz5db Qz40a Qz63c.
Import Qz320 Qz34f Qzfe5.
Import Qz9d3 Qz3a5 Qz1a2.
Import Qzfd7 Qz7f Qza5 Qz2f5 Qz4b8 Qz630.
Import Qz194.
Import Qz64 Qzfea Qz183e Qz4b2.
Import Qz2dae Qzfe9 Qzfe7 Qz1092 Qz1854 Qz2dad.
Lemma receipt_list_before_output {F}(s:state 64 F) (out:word 64) frame p args:
(forall a,cells frame a ->w2n a+8<=w2n out) ->
mapped s -> pointer_property(above_floor(w2n out+96))s ->
calls_here p (strlit "lst_new") args ->
preserves_invocation receipt_prefix s (fun st=>holds frame(memory st)) p (strlit "lst_new") args.
Proof.
intros Low M Floor Here.
intros u b ls rt r v At Live Enter E Done.
assert(Fn:FLOOKUP guest_table(strlit "lst_new")=Some([(strlit "esz",One);(strlit "cap",One)],(function_body guestFn_lst_new,One)))by(vm_compute;reflexivity).
pose proof(path_code _ _ (proj1 M) _ _ At)as Cu;pose proof Enter as(vs & A & L & _);pose proof(mapped_body _ _ _ _ _ _ _ _ _ Cu Fn L)as ->.
set(en:=set_locals ls(dec_clock u))in *.
assert(Re:reached receipt_prefix s (function_body guestFn_lst_new)en).
{ eapply reached_child;[exact At|];destruct p;cbn [calls_here]in Here;try contradiction;destruct Here as[-> ->];
first[eapply called_run;exact Enter|eapply bound_run;exact Enter]. }
destruct(observed_output_floor _ _ _ _ _ _ factory_excludes_heap_primitives (proj1 M) receipt_heap_track Floor Re eq_refl)as(hp & Heap & Old & Limit).
apply(holds_local frame (memory en)(memory v));[|exact Live].
intros a Owned;exact(fresh_list_keeps_cell en v hp r a (path_mapped _ _ _ _ M Re) Heap Limit
ltac:(pose proof(Low a Owned);lia) E).
Qed.

Theorem settlement_existing_writers {F}(s:state 64 F) (out:word 64) frame:
mapped s ->pointer_property(above_floor(w2n out+96))s ->
(forall a,cells frame a ->w2n a+8<=w2n out) ->noncounter_receipt_sites s frame ->
(forall p,List.In p(invariant_sites receipt_leaf receipt_prefix) ->receipt_store p=true ->receipt_block_store p=false ->
preserves_phrase receipt_prefix s (fun st=>holds frame(memory st))p) /\
(forall p f args,List.In p(invariant_sites receipt_leaf receipt_prefix) ->receipt_mutator f=true ->calls_here p f args ->
preserves_invocation receipt_prefix s (fun st=>holds frame(memory st))p f args).
Proof.
intros M Floor Older (Writes & Calls);split.
- intros p In Store Counter;destruct(classical_dec(p=stable_length_write))as[->|Other].
+ intros u r v At Live Run Flow;destruct(stable_binding_pointer s u out M Floor At)as(hp & Ptr & Bound & Cap).
apply(holds_local frame (memory u));[|exact Live]. intros a Own;pose proof(Older a Own)as Earlier.
refine(proj2(proj2(mapped_store_effect_before u v _ _ _ a r (path_mapped _ _ _ _ M At)
(increment_eval _ _ _ (n2w 8) Ptr) _ Run))).
rewrite frame_slot_offset by(change(w2n hp<=2952790016)in Cap;change(dimword 64)with 18446744073709551616;lia);lia.
+ destruct(classical_dec(p=stable_element_store))as[->|NotCopy];[|exact(Writes p In Store Other NotCopy Counter)].
intros u r v At Live Run Flow;destruct(reached_stable_destination s u out M Floor At)as(dst & Addr & Bound).
apply(holds_local frame (memory u));[|exact Live]. intros a Own;pose proof(Older a Own)as Earlier.
exact(proj2(proj2(mapped_store_effect_before u v _ _ dst a r (path_mapped _ _ _ _ M At) Addr ltac:(lia) Run))).
- intros p f args In Writer Here;destruct(classical_dec(f=strlit "lst_new"))as[->|Other];[exact(receipt_list_before_output s out frame p args Older M Floor Here)|exact(Calls p f args In Writer Other Here)].
Qed.
End Qz2daf.

Module Qz2db0.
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
Import Qz5 Qz3 Qz1 Qz3c Qz63 Qz17 Qz51 Qz52 Qz3e Qz39b Qz4b Qz2f9 Qz4c Qz46 Qz15d Qz3a7 Qz5f7 Qz70 Qz159 Qz4d Qz162.

Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qz7e Qz19d Qz1c8 Qz634 Qz63a Qz5f5 Qz638 Qz60f Qz5f2 Qz1d.
Import Qzfe1 Qz63c Qz63b Qz5f6 Qz5f8.
Import Qzdb Qz93b Qz865 Qzfe0 Qz3e Qz349 Qz34b Qz2f7.
Import alignment.
Import Qz2f4 Qzfe2 Qz19b Qzb19 Qz191 Qz2c8 Qz248 Qz464 Qz51 Qz461 Qz4b2 Qz466 Qz31f Qz45f Qz2b8 Qz2b7.
Import Qz2ff Qz1a2 Qzfe3 Qzfe4 Qz634 Qz5f9 Qz5d9 Qz5dd Qz5dc Qz5db Qz40a Qz63c.
Import Qz320 Qz34f Qzfe5.
Import Qzfe7 Qz172.
Import Qz1091 Qz1092 Qz196.
Import Qz1093 Qz1098 Qz1094 Qz99b Qz46b Qz4da Qz2fc Qz4bf Qz181b.
Import Qz7f Qzdb Qz29f Qz46.
Local Opaque gas_load.
Lemma receipt_field_value {F} high (s:state 64 F) j dst:
has_word s(strlit "index")(n2w j) ->eval s(receipt_field_address high)=Some(ValWord dst) ->
exists bo arr,FLOOKUP(globals s)(strlit "bo")=Some(ValWord bo) /\gas_cell s bo 32=panSem.Word arr /\
dst=(arr+n2w(16*j+(if high then 8 else 0)))%w.
Proof.
intros Id V;destruct high;cbn [receipt_field_address List.app eval extra.OPT_MMAP] in V;rewrite Id in V;
destruct(eval s(gas_load(strlit "bo")32))as[[[a]|xs|nm xs]|]eqn:A;try discriminate V.
all:destruct(output_read_pointer _ _ _ A)as(bo & Bo & Cell);exists bo,a;split;[exact Bo|split;[exact Cell|]].
- change(Some(ValWord(a+((n2w j*n2w 16)+(n2w 8+n2w 0)))%w)=Some(ValWord dst))in V.
rewrite (proj1 WORD_ADD_0),word_mul_n2w,word_add_n2w in V;injection V as <-;replace(16*j)with(j*16)by lia;reflexivity.
- change(Some(ValWord(a+((n2w j*n2w 16)+n2w 0))%w)=Some(ValWord dst))in V.
rewrite (proj1 WORD_ADD_0),word_mul_n2w in V;injection V as <-;replace(16*j+0)with(j*16)by lia;reflexivity.
Qed.
End Qz2db0.

Module Qz2db1.
Import Base Classical.
Import finite_map alist.
Import list.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qz5 Qz3 Qz19d Qz7e Qz1d Qz2f4 Qz99a Qz5f5 Qz46b.
Import words.
Import Qz634 Qz5f9 Qz5da.
Import Qz3a5 Qz29d Qz99b Qz46b.
Import Qzfd7 Qz62f Qz60f Qz34b Qz2f7 Qzc81 Qz5f Qz4b Qz17 Qz5d9 Qz5db Qz19b Qz2f4 Qz31f Qz9ff Qz2ff Qz4bf Qz31c Qz431 Qz441 Qz43c Qzfe6 Qz10a8 Qz63 Qz1 Qz162.
Import lemmas.
Import panProps.
Import Parameters.
Open Scope N_scope.
Import Qz10bf Qzc7e Qzc7d Qz194 Qz4c Qzdb Qz7f Qz3e Qz3c Qz2f5 Qz159.
Import Qz10c0 Qz2775 Qz2db0 Qz1098 Qz1094 Qzfe3 Qz630 Qz4b8 Qz1a3.
Local Opaque guestAst guest_table message_wrapper message_continuation.


Import Qz7f Qzfea Qzc7d.
Example receipt_keeps_block_name:keeps_key(strlit "bo")outside_block_callers receipt_prefix=true.
Proof. vm_compute;reflexivity. Qed.
End Qz2db1.

Module Qz2db2.
Import Base Classical.
Import finite_map alist.
Import list.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qz5 Qz3 Qz19d Qz7e Qz1d Qz2f4 Qz99a Qz5f5 Qz46b.
Import words.
Import Qz634 Qz5f9 Qz5da.
Import Qz3a5 Qz29d Qz99b Qz46b.
Import Qzfd7 Qz62f Qz60f Qz34b Qz2f7 Qzc81 Qz5f Qz4b Qz17 Qz5d9 Qz5db Qz19b Qz2f4 Qz31f Qz9ff Qz2ff Qz4bf Qz31c Qz431 Qz441 Qz43c Qzfe6 Qz10a8 Qz63 Qz1 Qz162.
Import lemmas.
Import panProps.
Import Parameters.
Open Scope N_scope.
Import Qz10bf Qzc7e Qzc7d Qz194 Qz4c Qzdb Qz7f Qz3e Qz3c Qz2f5 Qz159.
Import Qz10c0 Qz2775 Qz2db0 Qz1098 Qz1094 Qzfe3 Qz630 Qz4b8 Qz1a3.
Local Opaque guestAst guest_table message_wrapper message_continuation.
Import Qz2db1 Qz181c Qz2775 Qz10a2 Qz10dc Qz10db Qzfea Qz93f Qz10b7 Qzfdc Qzfd7 Qz46 Qz461 Qz5db.
Local Opaque guestAst guest_table message_wrapper message_continuation.
(* The two marked receipt field stores are the only field_store_mark sites reachable from the
   receipt prefix. *)
Example field_store_sites:guest_sites field_store_mark receipt_prefix=
[panLang.Store(receipt_field_address false)(receipt_field_source false);panLang.Store(receipt_field_address true)(receipt_field_source true);
panLang.Store(receipt_field_address false)(receipt_field_source false);panLang.Store(receipt_field_address true)(receipt_field_source true)].
Proof. vm_compute;reflexivity. Qed.
Lemma field_site_shape {F}(s w:state 64 F) a e:code s=guest_table ->reached receipt_prefix s (panLang.Store a e) w ->
field_store_mark(panLang.Store a e)=true ->exists high,a=receipt_field_address high /\e=receipt_field_source high.
Proof.
intros C At Mark;pose proof(reached_selected field_store_mark receipt_prefix s w _ C At Mark)as I.
rewrite field_store_sites in I;destruct I as[E|[E|[E|[E|[]]]]];injection E as <- <-;
[exists false|exists true|exists false|exists true];auto.
Qed.
(* Field destinations: both field stores read the caller's index j<n, and the published array
   lies above the block record and below the message output. *)
Lemma field_destinations_from_room {F}(caller:state 64 F)(bo arr out:word 64)(j n:N):
code caller=guest_table ->FLOOKUP(globals caller)(strlit "bo")=Some(ValWord bo) ->has_word caller(strlit "index")(n2w j) ->j<n ->
w2n bo+88<=w2n arr ->w2n arr+16*n+16<=w2n out ->field_destinations caller bo arr.
Proof.
intros C Bo Id Count Above Room a e w dst At Mark Fw D.
destruct(field_site_shape caller w a e C At Mark)as(high & -> & ->).
assert(Iw:has_word w(strlit "index")(n2w j))by(unfold has_word;rewrite(reached_receipt_index high caller w C At);exact Id).
destruct(receipt_field_value high w j dst Iw D)as(b & p & B & Cell & ->).
rewrite(proj2(reached_keeps_key _ _ (proj1 block_output_name_checked) _ _ _ _ C receipt_keeps_block_name At)),Bo in B.
injection B as <-;unfold gas_cell in Cell;unfold field_word in Fw;rewrite Fw in Cell;injection Cell as <-.
intro E;apply(f_equal w2n)in E;pose proof(w2n_lt out)as Top.
destruct high;rewrite !frame_slot_offset in E by lia;lia.
Qed.






(* The receipt array addresses of the matched transaction, with the published array word carried
   from after_receipt_array through the factories, first_system_site (window A), the message
   wrapper (window B) and the receipt prefix (window C, with field_destinations discharged). *)
End Qz2db2.

Module Qz2db3.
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
Import Qz5 Qz3 Qz1 Qz3c Qz63 Qz17 Qz51 Qz52 Qz3e Qz39b Qz4b Qz2f9 Qz4c Qz46 Qz15d Qz3a7 Qz5f7 Qz70 Qz159 Qz4d Qz162.

Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qz7e Qz19d Qz1c8 Qz634 Qz63a Qz5f5 Qz638 Qz60f Qz5f2 Qz1d.
Import Qzfe1 Qz63c Qz63b Qz5f6 Qz5f8.
Import Qzdb Qz93b Qz865 Qzfe0 Qz3e Qz349 Qz34b Qz2f7.
Import alignment.
Import Qz2f4 Qzfe2 Qz19b Qzb19 Qz191 Qz2c8 Qz248 Qz464 Qz51 Qz461 Qz466 Qz31f Qz45f Qz2b8 Qz2b7.
Import Qz2ff Qzfe3 Qzfe4 Qz634 Qz5f9 Qz5d9 Qz5dd Qz5dc Qz5db Qz40a Qz63c.
Import Qz320 Qz34f Qzfe5.
Import Qz9d3 Qz3a5 Qz1a2.
Import Qzfd7 Qz7f Qza5 Qz2f5 Qz4b8 Qz630.
Import Qz194.
Import Qz64 Qzfea Qz183e Qz4b2.
Import Qz2dae Qzfe9 Qzfe7 Qz1092 Qz1854 Qz2dad.
Import Qz2db1 Qzfe8 Qz2db0 Qz1094 Qz1098 Qz1096 Qz2db2 Qz10b7 Qz1093 Qz181c.
Definition receipt_fields_separate {F}(s:state 64 F) frame:=forall high u dst,
reached receipt_prefix s (Store(receipt_field_address high)(receipt_field_source high))u ->
eval u (receipt_field_address high)=Some(ValWord dst) ->forall a,cells frame a ->a<>dst.
Theorem receipt_log_and_array_stores {F}(s:state 64 F) frame:
code s=guest_table ->receipt_fields_separate s frame ->receipt_vector_slots s frame ->
forall p,List.In p(invariant_sites receipt_leaf receipt_prefix) ->receipt_store p=true ->p<>stable_length_write ->
p<>stable_element_store ->receipt_block_store p=false ->preserves_phrase receipt_prefix s(fun st=>holds frame(memory st))p.
Proof.
intros C Fields Slots p In Store Length Element Counter.
assert(L:stable_write_mark p=false)by(destruct(stable_write_mark p)eqn:Test;[apply stable_store_syntax in Test;contradiction|reflexivity]).
assert(El:stable_element_mark p=false).
{ destruct(stable_element_mark p)eqn:Test;[|reflexivity].
assert(J:List.In p(filter stable_element_mark(invariant_sites receipt_leaf receipt_prefix)))by(apply filter_In;auto).
rewrite(proj2 remaining_stores_checked)in J;destruct J as[<-|[]];contradiction. }
assert(J:List.In p(filter direct_receipt_store(invariant_sites receipt_leaf receipt_prefix))).
{ apply filter_In;split;[exact In|unfold direct_receipt_store;now rewrite Store,Counter,L,El]. }
rewrite(proj1 remaining_stores_checked)in J;apply in_map_iff in J as([a e] & <- & Member).
intros u r v At Live Run Flow;cbn [fst snd]in *.
apply(holds_local frame (memory u)(memory v));[|exact Live];intros addr Own.
rewrite evaluate_eqn in Run;cbn [evaluate_body]in Run.
destruct(eval u a)as[[[dst]| |]|]eqn:A;try solve[injection Run as _ <-;reflexivity].
destruct(eval u e)as[value|]eqn:V;[|injection Run as _ <-;reflexivity].
destruct(remaining_receipt_store_shape s u a e value C At Member V)as[w ->].
cbn [ValWord flatten mem_stores]in Run;unfold mem_store in Run.
destruct(classical_dec (pred_set.IN dst (memaddrs u)));injection Run as _ <-;[|reflexivity].
cbn [set_memory memory];rewrite combin.APPLY_UPDATE_THM.
destruct(decide _)as[Eq|Ne];[|reflexivity].
assert(Ne:addr<>dst).
{ destruct Member as[H|[H|[H|[H|[]]]]];injection H as <- <-.
- exact(Fields false _ _ At A addr Own).
- exact(Fields true _ _ At A addr Own).
- exact(pushed_destination_separate false s u frame dst C Slots At A addr Own).
- exact(pushed_destination_separate true s u frame dst C Slots At A addr Own). }
congruence.
Qed.
End Qz2db3.

Module Qz2db4.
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
Import Qz5 Qz3 Qz1 Qz3c Qz63 Qz17 Qz51 Qz52 Qz3e Qz39b Qz4b Qz2f9 Qz4c Qz46 Qz15d Qz3a7 Qz5f7 Qz70 Qz159 Qz4d Qz162.

Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qz7e Qz19d Qz1c8 Qz634 Qz63a Qz5f5 Qz638 Qz60f Qz5f2 Qz1d.
Import Qzfe1 Qz63c Qz63b Qz5f6 Qz5f8.
Import Qzdb Qz93b Qz865 Qzfe0 Qz3e Qz349 Qz34b Qz2f7.
Import alignment.
Import Qzfe2 Qz19b Qzb19 Qz191 Qz2c8 Qz248 Qz51 Qz31f Qz45f Qz2b8 Qz2b7.
Import Qzfe3 Qz3a5 Qz1a2 Qz5fa Qz9d3.
Import Qz631 Qz630 Qz4b8 Qz2ff.
Import Qzfea Qz10a9.
Import Qzfd7 Qz99b Qz99a Qz9e2 Qz46b Qz6b7 Qz17e Qza4 Qz19d.
Import Qz2f4 Qz634 Qz5da Qz31b Qz31a Qz5d6 Qz319 Qz316 Qz5f9 Qz5db ProtectedGlobal Qz31c Qz5d9 Qz5dc Qz5dd Qzfe5.
Import Qz10a2 Qz10b2 Qz109e Qz435 Qz2f5 Qz400 Qz436 Qz1098 Qz109f Qz39b.
Import Qz1093 Qz10b3 Qz194 Qz464 Qzfe4 Qz1097 Qz10b6 Qz461 Qz466 Qz4b2 Qz4c Qz7f Qza5 Qz1094.
(* The receipt array word bo+32 from the message return to either receipt field store. *)
Import Qz10b7 Qz10b8 Qz2db3 Qz1096.
Lemma receipt_encoder_window {F}(s:state 64 F) (out:word 64) frame p args:
mapped s ->pointer_property(above_floor(w2n out+96))s ->receipt_sponge s out ->
frame_window frame (w2n sponge_frontier)(w2n out) ->calls_here p (strlit "encode_receipt") args ->
preserves_invocation receipt_prefix s (fun st=>holds frame(memory st))p (strlit "encode_receipt") args.
Proof.
intros M Floor Sponge Window Here u b ls rt r v At Live Enter E Done.
assert(Fn:FLOOKUP guest_table(strlit "encode_receipt")=Some([(strlit "tx_type",One);(strlit "succeeded",One);(strlit "cumulative_gas",One);(strlit "logs",One)],(function_body guestFn_encode_receipt,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(path_code _ _ (proj1 M) _ _ At)as Cu;pose proof Enter as(vs & A & L & _);pose proof(mapped_body _ _ _ _ _ _ _ _ _ Cu Fn L)as ->.
assert(Re:reached receipt_prefix s (function_body guestFn_encode_receipt)(set_locals ls(dec_clock u))).
{ eapply reached_child;[exact At|];destruct p;cbn [calls_here]in Here;try contradiction;destruct Here as[-> ->];
first[eapply called_run;exact Enter|eapply bound_run;exact Enter]. }
destruct r as [[| | | |rv|tag err|ev]|];try contradiction.
- destruct(encoder_entry_heap s out M Floor _ Re)as(hp & H & Low & Hi).
pose proof(encoder_entry_layout s M _ Re (proj2 Sponge))as Actual.
apply(holds_local frame (memory(set_locals ls(dec_clock u))));[|exact Live].
intros a Owned;destruct(Window a Owned)as(Bottom & Top).
exact(encoded_receipt_frame _ v hp _ _ _ rv (path_mapped _ _ _ _ M Re) H Hi Actual E a Bottom ltac:(lia)).
- change(tag=strlit "EvmErr")in Done;subst tag.
exfalso;exact(encoder_no_error u args ls rt err v Cu Enter E).
Qed.
Theorem receipt_mutations_and_fields {F}(s:state 64 F) (out:word 64) frame:
mapped s ->pointer_property(above_floor(w2n out+96))s ->receipt_sponge s out ->
frame_window frame (w2n sponge_frontier)(w2n out) ->receipt_fields_separate s frame ->receipt_vector_slots s frame ->
(forall p f args,List.In p(invariant_sites receipt_leaf receipt_prefix) ->(f=strlit "create_ether" \/f=strlit "clear_account_preserving_balance") ->
calls_here p f args ->preserves_invocation receipt_prefix s(fun st=>holds frame(memory st))p f args) ->
noncounter_receipt_sites s frame.
Proof.
intros M Floor Sponge Window Fields Slots Mutators;split;[exact(receipt_log_and_array_stores s frame (proj1 M) Fields Slots)|].
intros p f args In Writer Other Here;unfold receipt_mutator,receipt_writers in Writer.
apply existsb_exists in Writer as(k & K & Eq);apply bool_decide_spec in Eq;subst f.
change(List.In k [strlit "create_ether";strlit "lst_new";strlit "encode_receipt";strlit "lst_push";strlit "clear_account_preserving_balance"])in K.
destruct K as[<-|[<-|[<-|[<-|[<-|[]]]]]].
- exact(Mutators _ _ _ In (or_introl eq_refl) Here).
- contradiction.
- exact(receipt_encoder_window s out frame p args M Floor Sponge Window Here).
- exact(receipt_push_invocation s frame p args (proj1 M) Slots In Here).
- exact(Mutators _ _ _ In (or_intror eq_refl) Here).
Qed.
End Qz2db4.

Module Qz2db5.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qz17 Qz39b Qz7e Qz19d Qz5 Qzfea Qz2daf Qz1854 Qz183e Qz63 Qz46 Qz2f5 Qzfd7 Qzfe3 Qz4b2 Qz461 Qz5d9 Qz5dd Qz31f Qz7f Qz2ff Qz5db Qz194 Qz634 Qz50 Qz2db4 Qz10a2 Qz10b8 Qz1096 Qz436 Qz2db3 Qz1098 Qz10b3.
Open Scope N_scope.
Local Opaque evaluate.




Definition older_receipt_field_accounts {F}(s:state 64 F) frame :=
receipt_fields_separate s frame /\
forall p f args,List.In p(invariant_sites receipt_leaf receipt_prefix) ->
(f=strlit "create_ether" \/f=strlit "clear_account_preserving_balance") ->
calls_here p f args ->preserves_invocation receipt_prefix s(fun st=>holds frame(memory st))p f args.
End Qz2db5.

Module Qz2db6.
Import Qz39b.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qz14be Qz13e7 Qz14e8 Qz14e7 Qz14e9 Qz14f4 Qz14f5 Qz1443 Qzd5c Qzc88 Qzc93 Qz3a6 Qz7e Qz162 Qz46 Qz437 Qz31c Qz60f Qz50 Qz9c4 Qz4d Qz436 Qz17 Qz1d Qz5 Qz3 Qz19d Qz2ff Qz62f Qz4b Qz5f Qz942 Qz2f5 Qz6b7 Qzd24 Qz40a Qzd01 Qz9f2 Qzcf6.
Open Scope N_scope.

Import Qz67b Qz7f Qzdb Qz14f7 Qz17df Qz17e0.

Import Qz17e1 Qz194 Qzfea Qz173e Qz17e3 Qzfe3 Qz4b2.

Import Qz17e5 Qzd01 Qz9f2 Qzd55.
Import Qz17e4 Qzc2d Qz9f7 Qz9fd Qz1441 Qz1433 Qzd63 Qzd69 Qz6b0 Qzc30 Qz6b5 Qz14f3 Qz13e7.
Import Qz17e6 Qzd66 Qz1444 Qzefa Qz14e9.

Import Qz17e7 Qz14c7 Qz10a8 Qz10a7 Qz95b ProtectedGlobal Qz2a5 Qz2f5 Qz4d Qz4c.
Local Abbreviation body:=(function_body guestFn_lst_push).
Import Qz1849.
Definition receipt_read_set {F}(s:state 64 F)(hp:word 64) bs pl rows n bo arr cell(read:word 64->Prop):Prop:=
(forall a,read a ->w2n a+8<=w2n hp) /\ read(bo+n2w 64)%w /\
forall(t:state 64 F)top,heap_ptr_at t top ->w2n hp<=w2n top<=w2n heap_limit ->
memaddrs t=memaddrs s ->be t=be s ->(forall a,read a ->memory t a=memory s a) ->
(forall k,List.In k decoder_catalog_globals ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->
prior_withdrawal_catalog t bo arr pl rows n bs cell.




Definition separated_receipt_vector {F}(s:state 64 F)l bs pl rows n bo arr cells:=
exists hp data count cap,heap_ptr_at s hp /\w2n hp<=w2n heap_limit /\16*cap<dimword 64 /\count<=cap /\
vector_words s l data count cap /\forall c,cells c ->exists read,
receipt_read_set s hp bs pl rows n bo arr c read /\
(forall off,List.In off [0;8;16] ->~read(l+n2w off)%w) /\
(count<cap ->~read(data+n2w count*n2w 8)%w).
End Qz2db6.

Module Qz2db7.
Import lemmas.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz19d Qz22 Qz10bc Qz103d Qz93e Qz1072 Qzc82 Qz103e Qz101c Qz100e Qzc7e Qzc7d Qz7e Qz31f Qz100d Qz1 Qz1d Qz17 Qz5 Qz3 Qz1a3 Qz437 Qz60f Qz865 Qz869 Qz4b Qz162 Qz63 Qz104c Qz46.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import Qz10c0 Qz46c Qz320 Qz2f4 Qz29d Qzfdc Qz4c Qz7f Qzdb Qz436 Qz5f2 Qz431 Qzfd7 Qz46.
Import Qz10e0 Qz1c7 Qz1a2 Qzc7d.
Import Qz10ec Qz10ed Qz34b Qz2ff Qz10bd Qz400 Qz3ad.
Import Qz65a Qz10c9 Qzfe4 Qz634 Qz10e8 Qz10d6 Qz1b45 Qz5da Qz5db Qz40a Qzfe9 Qzfe7 Qz659.
Import Qz10cd Qza5 Qz10e9 Qz10ea Qz191 Qz50.
Import Qz12dd Qz1b49 Qz1b4a Qz1b4b Qzbe7 Qzbe8 Qz10ee Qz106f Qz10e3 Qzb8f.
Import Qz10c6 Qz1738 Qz73d Qze6d Qz70 Qz159.

Import Qz1b4c Qz1b4d Qz1096 Qz10a9 Qz10a7 Qz10a8 Qz1092 Qz95b Qzfe8.

Import Qz1b4e Qz10bf Qzfe6.
Import Qz1b56 Qz1b55 Qz14c7 Qz183 Qz1c1.
Import Qz1b57 Qz3c Qz30c Qz6aa.
Import Qz1b Qz29f Qz60.
Import Qz1b58 Qz1b05.
Import Qz2db6 Qz14f7 Qz1b59 ProtectedGlobal Qz2a5 Qz2f5 Qz4d Qz39b.
Example raw_row_catalog_globals:forallb(fun k=>call_global_check k(preserves_key k 5)raw_log_row)decoder_catalog_globals=true.
Proof. vm_compute;reflexivity. Qed.

Lemma receipt_read_set_transport {F}(s t:state 64 F)hp top bs pl rows n bo arr cell read:
receipt_read_set s hp bs pl rows n bo arr cell read ->w2n hp<=w2n top ->
memaddrs t=memaddrs s ->be t=be s ->(forall a,read a ->memory t a=memory s a) ->
(forall k,List.In k decoder_catalog_globals ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->
receipt_read_set t top bs pl rows n bo arr cell read.
Proof.
intros(Below & Count & Frame) Grow D B W K;split;[intros a R;specialize(Below a R);lia|split;[exact Count|]].
intros u stop H Range Du Bu Wu Ku;apply(Frame u stop H ltac:(lia)(eq_trans Du D)(eq_trans Bu B)).
- intros a R;exact(eq_trans(Wu a R)(W a R)).
- intros k In;exact(eq_trans(Ku k In)(K k In)).
Qed.

Definition raw_catalog_storage {F}(s:state 64 F)bo arr pl rows n bs cell l (read:footprint):=
FLOOKUP(globals s)(strlit "bo")=Some(ValWord bo) /\leaf_table_slot s bo 40 l /\
read(bo+n2w 40)%w /\vector_storage_frame s l read /\
exists hp,heap_ptr_at s hp /\receipt_read_set s hp bs pl rows n bo arr cell read.

Lemma raw_row_heap_growth {F}(s t:state 64 F)bo l read hp:
mapped s ->FLOOKUP(globals s)(strlit "bo")=Some(ValWord bo) ->leaf_table_slot s bo 40 l ->
vector_storage_frame s l read ->heap_ptr_at s hp ->evaluate(raw_log_row,s)=(None,t) ->
exists top,heap_ptr_at t top /\w2n hp<=w2n top.
Proof.
intros M Bo (Dom & Ptr) (old & data & count & cap & H & Words & Pos & Size & Head & (End & Limit) & _) Hp Run.
unfold heap_ptr_at in H;rewrite Hp in H;injection H as <-.
destruct(normal_bind _ _ _ _ _ _ _ Run)as(vs & pc & ls & rt & rv & z & u & Args & Look & Call & Tail & ->).
assert(Enter:Qz7e.entry_call s(strlit "lst_push")(receipt_list_args false)pc ls rt).
{ exists vs;split;[exact Args|split;[exact Look|exact(normal_bind_clock _ _ _ _ _ _ _ Run)]]. }
destruct(seq_done _ _ _ _ Tail)as(mid & Store & Step).
destruct(receipt_push_entry false s pc ls rt (proj1 M) Enter)as(actual & Operand & -> & Eq).
pose proof(read_stored_scalar s _ _ _ (gas_address_eval s _ _ _ Bo) Dom Ptr)as Read.
change(eval s(gas_load(strlit "bo")(list_slot_offset false))=Some(ValWord l))in Read;rewrite Operand in Read;injection Read as ->.
rewrite Eq in Call;destruct Words as(Base & Len & K).
assert(Fit:16*cap<dimword 64)by(change(w2n heap_limit)with 2952790016 in Limit;change(dimword 64)with 18446744073709551616;lia).
destruct(pushed_list_frontier (log_push_entry s l) z l hp count cap 8 rv M Hp Limit ltac:(lia) Size ltac:(lia)
eq_refl eq_refl Len K Call)as(Frontier & Gain).
destruct(assignment_state _ _ _ _ Step)as(value & _ & ->).
set(stop:=if count<?cap then hp else heap_next hp(n2w(8*cap*2)))in *.
exists stop;split;[unfold heap_ptr_at;change(FLOOKUP(globals mid)(strlit "heap_ptr")=Some(ValWord stop));rewrite(proj2(store_keeps_bindings _ _ _ _ Store));exact Frontier|lia].
Qed.

Theorem raw_row_catalog_storage {F}(s t:state 64 F)bo arr pl rows n bs cell l read:
mapped s ->raw_catalog_storage s bo arr pl rows n bs cell l read ->
evaluate(raw_log_row,s)=(None,t) ->raw_catalog_storage t bo arr pl rows n bs cell l read.
Proof.
intros M (Bo & Slot & R & Live & hp & H & Reads) Run.
destruct(raw_row_heap_growth s t bo l read hp M Bo Slot Live H Run)as(top & T & Grow).
destruct(raw_log_row_separated s t bo l read M Bo Slot Live Run)as(New & Keep).
assert(Keys:forall k,List.In k decoder_catalog_globals ->FLOOKUP(globals t)k=FLOOKUP(globals s)k).
{ intros k In;pose proof raw_row_catalog_globals as All;rewrite forallb_forall in All.
exact(full_globals_sound k _ (preserves_key_sound k 5) raw_log_row (All k In)s t _ (proj1 M) Run). }
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _).
split;[rewrite Keys by(unfold decoder_catalog_globals;cbn;tauto);exact Bo|split].
- destruct Slot as(Dom & V);split;[now rewrite D|unfold gas_cell;rewrite Keep by exact R;exact V].
- split;[exact R|split;[exact New|exists top;split;[exact T|exact(receipt_read_set_transport s t hp top bs pl rows n bo arr cell read Reads Grow D B Keep Keys)]]].
Qed.
End Qz2db7.

Module Qz2db8.
Import lemmas.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz19d Qz22 Qz10bc Qz103d Qz93e Qz1072 Qzc82 Qz103e Qz101c Qz100e Qzc7e Qzc7d Qz7e Qz31f Qz100d Qz1 Qz1d Qz17 Qz5 Qz3 Qz1a3 Qz437 Qz60f Qz865 Qz869 Qz4b Qz162 Qz63 Qz104c Qz46.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import Qz10c0 Qz46c Qz320 Qz2f4 Qz29d Qzfdc Qz4c Qz7f Qzdb Qz436 Qz5f2 Qz431 Qzfd7 Qz46.
Import Qz10e0 Qz1c7 Qz1a2 Qzc7d.
Import Qz10ec Qz10ed Qz34b Qz2ff Qz10bd Qz400 Qz3ad.
Import Qz65a Qz10c9 Qzfe4 Qz634 Qz10e8 Qz10d6 Qz1b45 Qz5da Qz5db Qz40a Qzfe9 Qzfe7 Qz659.
Import Qz10cd Qza5 Qz10e9 Qz10ea Qz191 Qz50.
Import Qz12dd Qz1b49 Qz1b4a Qz1b4b Qzbe7 Qzbe8 Qz10ee Qz106f Qz10e3 Qzb8f.
Import Qz10c6 Qz1738 Qz73d Qze6d Qz70 Qz159.

Import Qz1b4c Qz1b4d Qz1096 Qz10a9 Qz10a7 Qz10a8 Qz1092 Qz95b Qzfe8.

Import Qz1b4e Qz10bf Qzfe6.
Import Qz1b56 Qz1b55 Qz14c7 Qz183 Qz1c1.
Import Qz1b57 Qz3c Qz30c Qz6aa.
Import Qz1b Qz29f Qz60.
Import Qz1b58 Qz1b05.
Import Qz2db6 Qz14f7 Qz1b59 ProtectedGlobal Qz2a5 Qz2f5 Qz4d Qz39b.
Import Qz2db7 Qz1b5a Qz1b5b Qz465.
Definition receipt_catalog_pair {F}(s:state 64 F)bo arr pl rows n bs c raw stable read:=
raw_catalog_storage s bo arr pl rows n bs c raw read /\leaf_table_slot s bo 72 stable /\
vector_storage_frame s raw(receipt_vector_cells bo stable) /\vector_storage_frame s stable read.

Lemma raw_row_catalog_pair {F}(s t:state 64 F)bo arr pl rows n bs c raw stable read:
mapped s ->receipt_catalog_pair s bo arr pl rows n bs c raw stable read ->
evaluate(raw_log_row,s)=(None,t) ->receipt_catalog_pair t bo arr pl rows n bs c raw stable read.
Proof.
intros M (Raw & Slot & Peer & Stable) Run.
pose proof(raw_row_catalog_storage s t bo arr pl rows n bs c raw read M Raw Run)as New.
destruct Raw as(Bo & RawSlot & _ & Vec & hp & H & _).
destruct(raw_row_heap_growth s t bo raw read hp M Bo RawSlot Vec H Run)as(top & Top & Grow).
destruct(raw_log_row_separated s t bo raw _ M Bo RawSlot Peer Run)as(Next & Keep).
assert(Credit:allocated_through(w2n hp)(globals t)).
{ destruct Next as(last & data & count & cap & L & _ & _ & _ & _ & (_ & Limit) & _).
unfold heap_ptr_at in L,Top;rewrite Top in L;injection L as <-;exists top;auto. }
split;[exact New|split;[split|split]].
- rewrite(proj1(evaluate_invariants _ _ _ _ Run));exact(proj1 Slot).
- unfold gas_cell;rewrite Keep by(right;left;reflexivity);exact(proj2 Slot).
- exact Next.
- apply(transport_vector_frame s t stable read hp Stable H Credit).
intros off In;apply Keep;right;right;exists off;auto.
Qed.

Theorem raw_loop_catalog_pair {F}(s t:state 64 F)bo arr pl rows n bs c raw stable read:
mapped s ->receipt_catalog_pair s bo arr pl rows n bs c raw stable read ->
evaluate(raw_log_loop,s)=(None,t) ->receipt_catalog_pair t bo arr pl rows n bs c raw stable read.
Proof.
intros M Live Run.
set(I:=fun u:state 64 F=>mapped u /\receipt_catalog_pair u bo arr pl rows n bs c raw stable read).
enough(Final:I t)by exact(proj2 Final).
refine(normal_while_invariant I _ raw_log_row eq_refl _ _ s t (conj M Live) Run).
- intros u Inv;exact Inv.
- intros u z (Mu & Pair) E;exact(conj(mapped_preserved _ _ _ _ E Mu)(raw_row_catalog_pair u z _ _ _ _ _ _ _ _ _ _ Mu Pair E)).
Qed.
End Qz2db8.

Module Qz2db9.
Import Qz7f Qz14f7.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz1d Qz7e Qz5 Qz3 Qz1 Qz17 Qz2ff Qz1a3 Qz437 Qz22 Qz431 Qz19d Qz60f Qz93e Qz31c Qz1a2 Qzce6 Qz1c7 Qzd22 Qzd20 Qz996 Qz14f7 Qz173b Qz173c Qzd55 Qzdb Qz162 Qz4b Qza01 Qz2f4.
Open Scope N_scope.
Local Opaque guest_table guestAst.
Local Abbreviation sysbody:=(function_body guestFn_process_unchecked_system_transaction).
Local Abbreviation request_body:=(function_body guestFn_process_general_purpose_requests).
Import Qz183e Qz28a Qz249 Qz2f5 ProtectedGlobal Qz2b8 Qz17e3 Qz173e Qz9c4 Qz63.
Import extra.
Import Qz1472 Qz183f Qz51 Qz17 Qz31f Qz464 Qz52 Qz1d Qzfea Qz4b2 Qz45f Qz1093.

Import Qz1840 Qzfe4 Qz31a Qz316 Qz5dd Qz78e Qz40a Qz45b Qz46.
Import Qz1841 Qz10b2 Qz400 Qz436 Qz10b7 Qz10b3 Qz109e.

Import Qz1844 Qz1845 Qz1094 Qz10a2 Qzfe3 Qz461 Qzfe7 Qzfe9.
Import Qz194 Qz466 Qz435.
Local Abbreviation encoder:=(function_body guestFn_encode_receipt).
Import Qz1846 Qz17f7 Qz1569 Qz248 Qz1093 Qz1844 Qz1092.
Import Qz1847 Qz1097 Qz1098 Qz1095 Qzfe4 Qz109e Qz1096.
Import Qz10a8 Qz1848.
Import Qz1849 Qz180 Qz7f Qz17e7 Qz1094.

Import Qz466.
Definition push_unit stable tail:=DecCall(list_slot_name stable) One(strlit "lst_push")(receipt_list_args stable)(Seq(pushed_store stable)tail).
Definition vector_tail stable:=match filter push_command(invariant_sites receipt_leaf(receipt_part stable))with
|[DecCall _ _ _ _ (Seq _ q)]=>q|_=>Skip end.






Definition residual_field_stores:=List.firstn 2 Qz1846.residual_stores.
End Qz2db9.

Module Qz2dba.
Import Qz2db6.
Import Qz7f Qz14f7.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz1d Qz7e Qz5 Qz3 Qz1 Qz17 Qz2ff Qz1a3 Qz437 Qz22 Qz431 Qz19d Qz60f Qz93e Qz31c Qz1a2 Qzce6 Qz1c7 Qzd22 Qzd20 Qz996 Qz14f7 Qz173b Qz173c Qzd55 Qzdb Qz162 Qz4b Qza01 Qz2f4.
Open Scope N_scope.
Local Opaque guest_table guestAst.
Local Abbreviation sysbody:=(function_body guestFn_process_unchecked_system_transaction).
Local Abbreviation request_body:=(function_body guestFn_process_general_purpose_requests).
Import Qz183e Qz28a Qz249 Qz2f5 ProtectedGlobal Qz2b8 Qz17e3 Qz173e Qz9c4 Qz63.
Import extra.
Import Qz1472 Qz183f Qz51 Qz17 Qz31f Qz464 Qz52 Qz1d Qzfea Qz4b2 Qz45f Qz1093.

Import Qz1840 Qzfe4 Qz31a Qz316 Qz5dd Qz78e Qz40a Qz45b Qz46.
Import Qz1841 Qz10b2 Qz400 Qz436 Qz10b7 Qz10b3 Qz109e.

Import Qz1844 Qz1845 Qz1094 Qz10a2 Qzfe3 Qz461 Qzfe7 Qzfe9.
Import Qz194 Qz466 Qz435.
Local Abbreviation encoder:=(function_body guestFn_encode_receipt).
Import Qz1846 Qz17f7 Qz1569 Qz248 Qz1093 Qz1844 Qz1092.
Import Qz1847 Qz1097 Qz1098 Qz1095 Qzfe4 Qz109e Qz1096.
Import Qz10a8 Qz1848.
Import Qz1849 Qz180 Qz7f Qz17e7 Qz1094.
Import Qz2db9 Qz1740 Qz1842 Qz183f Qz17 Qz466 Qz461.
Section Walk.
Context {F:Type}(stable:bool)(caller x:state 64 F)(bo arr pl rows n bs:word 64)(cells:word 64->Prop).
Local Abbreviation root:=(receipt_part stable).
Local Abbreviation inv:=(transaction_request_invariant bo arr pl rows n bs cells).
Hypothesis Mc:mapped caller.
Hypothesis Cells:exists c,cells c.
Hypothesis Piece:if stable then reached receipt_prefix caller stable_push x else x=caller.
Hypothesis Pl:w2n sponge_frontier<=w2n pl.
Hypothesis Order:w2n pl+64<=w2n bo.
Hypothesis Scratch:keccak_scratch_layout x sponge_state_address sponge_pad_address sponge_frontier.
Hypothesis Fields:forall q,List.In q residual_field_stores ->preserves_phrase root x inv q.
Hypothesis Accounts:forall p f args,
(f=strlit "create_ether" \/ f=strlit "clear_account_preserving_balance") ->
calls_here p f args ->forall s pc ls rt rv z,reached root x p s ->inv s ->
Qz7e.entry_call s f args pc ls rt ->evaluate(pc,set_locals ls(dec_clock s))=(Some(panSem.Return rv),z) ->inv z.
Hypothesis Geo:forall s l,reached root x (push_unit stable(vector_tail stable))s ->inv s ->
eval s(gas_load(strlit "bo")(list_slot_offset stable))=Some(ValWord l) ->separated_receipt_vector s l bs pl rows n bo arr cells.




End Walk.
End Qz2dba.

Module Qz2dbb.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz2db6.
Import Qz1d Qz7e Qz5 Qz3 Qz1 Qz17 Qz2ff Qz1a3 Qz437 Qz22 Qz431 Qz19d Qz60f Qz93e Qz31c Qz1a2 Qzce6 Qz1c7 Qzd22 Qzd20 Qz996 Qz14f7 Qz173b Qz173c Qzd55 Qzdb Qz162 Qz4b Qza01 Qz2f4.
Open Scope N_scope.
Local Opaque guest_table guestAst.
Local Abbreviation sysbody:=(function_body guestFn_process_unchecked_system_transaction).
Local Abbreviation request_body:=(function_body guestFn_process_general_purpose_requests).
Import Qz183e Qz28a Qz249 Qz2f5 ProtectedGlobal Qz2b8 Qz17e3 Qz173e Qz9c4 Qz63.
Import extra.
Import Qzfe3 Qz1472 Qz183f Qz51 Qz17 Qz31f Qz464 Qz52 Qz1d Qzfea Qz4b2 Qz461 Qz45f.

Import Qz1840 Qzfe4 Qz31a Qz316 Qz5dd Qz78e Qz40a Qz45b Qz46.
Import Qz1841 Qz10b2 Qz400 Qz436 Qz10b7 Qz10b3 Qz109e.
Import Qz1740 Qz1845 Qz173f Qz19b Qz10a2 Qz4b8 Qz3a5 Qz249 Qz5f5 Qz2a0.
Import Qz1846.
Import Qz1847.
Import Qz2dba Qz2db9 Qz1849 Qz2d58 Qz184b Qz1e18 Qz17f7 Qz1098 Qz1094 Qz1844 Qz7f Qz1093 Qz1096 Qzd6e.
Section Settlement.
Context {F:Type}(start:state 64 F)(lower:N)(bo arr pl rows n bs:word 64)(cells:word 64->Prop)(first:state 64 F).
Local Abbreviation inv:=(transaction_request_invariant bo arr pl rows n bs cells).










End Settlement.
End Qz2dbb.

Module Qz2dbc.
Import Base Classical.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz7e Qz191 Qz4bf Qz46c Qz2f4 Qz5 Qz3 Qz391 Qz431.

Local Opaque evaluate guest_table guestAst.
Section Enclosing.
Variables owner mark:prog 64->bool.
Variable allowed:funname->bool.
Fixpoint enclosing_on_spine(p:prog 64):option(prog 64):=
if owner p then Some p else if mark p then None else match p with
|Dec _ _ _ b=>enclosing_on_spine b
|Seq a b=>if excludes_site mark allowed a then enclosing_on_spine b else None
|DecCall _ _ f _ b=>if allowed f then enclosing_on_spine b else None
|_=>None end.
Hypothesis closed:forallb(excluded_entry mark allowed)(functions guestAst)=true.
Theorem enclosing_on_spine_sound {F} p outer:enclosing_on_spine p=Some outer ->
forall(s u:state 64 F)q,code s=guest_table ->reached p s q u ->mark q=true ->
exists v,caller_path owner outer v p s /\reached outer v q u.
Proof.
revert outer;induction p;intros outer Check st last goal Code Path Hit;cbn[enclosing_on_spine]in Check;
destruct(owner _)eqn:Own in Check;try solve[injection Check as <-;exists st;split;[now apply at_mark|exact Path]];
destruct(mark _)eqn:Miss in Check;try discriminate Check;
destruct(reach_first _ _ _ _ Path)as[(<- & <-)|(body & t & Edge & Within)];try solve[rewrite Miss in Hit;discriminate];
pose proof(child_code _ _ _ _ Code Edge)as Ct.
- inversion Edge;subst;destruct(IHp outer Check _ _ _ Ct Within Hit)as(v & Before & Inside).
exists v;split;[eapply after_dec;[exact Own|eassumption|reflexivity|exact Before]|exact Inside].
- destruct(excludes_site mark allowed p1)eqn:Safe in Check;[|discriminate Check].
inversion Edge;subst.
+ pose proof(excluded_reach mark allowed closed _ _ _ _ Ct Safe Within);congruence.
+ destruct(IHp2 outer Check _ _ _ Ct Within Hit)as(v & Before & Inside).
exists v;split;[eapply after_seq;[exact Own|eassumption|exact Before]|exact Inside].
- destruct(allowed _)eqn:Safe in Check;[|discriminate Check].
inversion Edge;subst.
+ match goal with E:Qz7e.entry_call _ _ _ _ _ _ |- _=>pose proof(excluded_body mark allowed closed _ _ _ _ _ _ Code E Safe)as Bad end.
pose proof(excluded_reach mark allowed closed _ _ _ _ Ct Bad Within);congruence.
+ destruct(IHp outer Check _ _ _ Ct Within Hit)as(v & Before & Inside).
exists v;split;[eapply after_bind;[exact Own|eassumption|eassumption|reflexivity|reflexivity|exact Before]|exact Inside].
Qed.
End Enclosing.
End Qz2dbc.

Module Qz2dbd.
Import lemmas.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz19d Qz22 Qz10bc Qz103d Qz93e Qz1072 Qzc82 Qz103e Qz101c Qz100e Qzc7e Qzc7d Qz7e Qz31f Qz100d Qz1 Qz1d Qz17 Qz5 Qz3 Qz1a3 Qz437 Qz60f Qz865 Qz869 Qz4b Qz162 Qz63 Qz104c Qz46.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import Qz10c0 Qz46c Qz320 Qz29d Qzfdc Qz4d Qz4c Qz7f Qzdb Qz436 Qz5f2 Qz431 Qzfd7 Qz2f5 Qz46.
Import Qz10e0 Qz1c7 Qz1a2 Qzc7d.
Import Qz10ec Qz10ed Qz34b Qz2ff Qz10bd Qz400 Qz3ad.
Import Qz65a Qz10c9 Qzfe4 Qz634 Qz10e8 Qz10d6 Qz1b45 Qz5da Qz5db Qz40a Qzfe9 Qzfe7 Qz659.
Import Qz10cd Qza5 Qz10e9 Qz10ea Qz191 Qz50.
Import Qz12dd Qz1b49 Qz1b4a Qz1b4b Qzbe7 Qzbe8 Qz10ee Qz106f Qz10e3 Qzb8f.
Import Qz10c6 Qz1738 Qz73d Qze6d Qz70 Qz159.

Import Qz1b4c Qz1b4d Qz1096 Qz10a9 Qz10a7 Qz10a8 Qz1092 Qz95b Qzfe8.

Import Qz1b4e Qz10bf Qzfe6.
Import Qz1b56 Qz1b55 Qz14c7 Qz183 Qz1c1.
Import Qz1b57 Qz3c Qz30c Qz6aa.
Import Qz1b Qz60.
Import Qz1b58 Qz465 Qz29f Qz2f4.
Import Qz4bf.
Import Qz1b5c Qz2db7 Qz2db6 Qz1b05 Qz39b.
Local Lemma at_raw_binding {F}(s u:state 64 F)q:
code s=guest_table ->reached raw_log_row s q u ->raw_push_mark q=true ->u=s.
Proof.
intros C At Mark;destruct(reach_first _ _ _ _ At)as[(_ & Eq)|(child & v & E & Next)];[congruence|].
exfalso;enough(Off:excludes_site raw_push_mark outside_transaction child=true).
{ pose proof(excluded_reach _ _ (proj1 raw_push_closed) child v q u (child_code _ _ _ _ C E) Off Next);congruence. }
unfold raw_log_row in E;inversion E;subst;[eapply excluded_body;[exact(proj1 raw_push_closed)|exact C|eassumption|reflexivity]|reflexivity].
Qed.
Theorem reached_raw_catalog_storage {F}(s u:state 64 F)q bo arr pl rows n bs c l read:
mapped s ->raw_catalog_storage s bo arr pl rows n bs c l read ->
reached raw_log_loop s q u ->raw_push_mark q=true ->raw_catalog_storage u bo arr pl rows n bs c l read.
Proof.
intros M Live At Mark;remember(clock s)as fuel;revert s M Live At Heqfuel.
induction fuel as[n0 IH]using(well_founded_induction N.lt_wf_0);intros s M Live At ->.
destruct(reach_first _ _ _ _ At)as[(Eq & _)|(child & v & E & Next)];[subst q;discriminate Mark|].
unfold raw_log_loop in E;inversion E;subst.
- rewrite(at_raw_binding(dec_clock s)u q(proj1 M)Next Mark);exact Live.
- match goal with H:?r=None \/?r=Some panSem.Continue |- _=>destruct H as[->| ->]end.
+ match goal with Run:evaluate(raw_log_row,dec_clock s)=(None,?z) |- _=>
pose proof(evaluate_clock _ _ _ _ Run)as Drop;change(clock z<=clock s-1)in Drop;
exact(IH(clock z) ltac:(lia) z (mapped_preserved _ _ _ _ Run M)
(raw_row_catalog_storage(dec_clock s) z bo arr pl rows n bs c l read M Live Run) Next eq_refl)end.
+ exfalso;match goal with H:evaluate(raw_log_row,_)=(Some panSem.Continue,_) |- _=>exact(byte_flow_sound raw_log_row eq_refl _ _ _ H)end.
Qed.
Local Opaque raw_log_tail.
End Qz2dbd.

Module Qz2dbe.
Import lemmas.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz19d Qz22 Qz10bc Qz103d Qz93e Qz1072 Qzc82 Qz103e Qz101c Qz100e Qzc7e Qzc7d Qz7e Qz31f Qz100d Qz1 Qz1d Qz17 Qz5 Qz3 Qz1a3 Qz437 Qz60f Qz865 Qz869 Qz4b Qz162 Qz63 Qz104c Qz46.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import Qz10c0 Qz46c Qz320 Qz29d Qzfdc Qz4d Qz4c Qz7f Qzdb Qz436 Qz5f2 Qz431 Qzfd7 Qz2f5 Qz46.
Import Qz10e0 Qz1c7 Qz1a2 Qzc7d.
Import Qz10ec Qz10ed Qz34b Qz2ff Qz10bd Qz400 Qz3ad.
Import Qz65a Qz10c9 Qzfe4 Qz634 Qz10e8 Qz10d6 Qz1b45 Qz5da Qz5db Qz40a Qzfe9 Qzfe7 Qz659.
Import Qz10cd Qza5 Qz10e9 Qz10ea Qz191 Qz50.
Import Qz12dd Qz1b49 Qz1b4a Qz1b4b Qzbe7 Qzbe8 Qz10ee Qz106f Qz10e3 Qzb8f.
Import Qz10c6 Qz1738 Qz73d Qze6d Qz70 Qz159.

Import Qz1b4c Qz1b4d Qz1096 Qz10a9 Qz10a7 Qz10a8 Qz1092 Qz95b Qzfe8.

Import Qz1b4e Qz10bf Qzfe6.
Import Qz1b56 Qz1b55 Qz14c7 Qz183 Qz1c1.
Import Qz1b57 Qz3c Qz30c Qz6aa.
Import Qz1b Qz60.
Import Qz1b58 Qz465 Qz29f Qz2f4.
Import Qz4bf.
Import Qz1b5c Qz2db7 Qz2db6 Qz1b05 Qz39b.
Import Qz2db9 Qz1846 Qz2dbc Qz2dbd Qz17dc.
Definition raw_loop_parent(p:prog 64):=match p with Seq(While _ row) _=>raw_push_mark row|_=>false end.
Definition enclosing_raw_site:=enclosing_on_spine raw_loop_parent raw_push_mark outside_transaction(receipt_part false).
Definition after_raw_loop:=match enclosing_raw_site with Some(Seq _ tail)=>tail|_=>Skip end.
End Qz2dbe.

Module Qz2dbf.
Import Base Classical.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz7e Qz191 Qz4bf Qz46c Qz2f4 Qz5 Qz3 Qz391 Qz431.

Local Opaque evaluate guest_table guestAst.
Section Replace.
Variable mark:prog 64->bool.
Variable replacement:prog 64.
Definition rebuild_unmarked(build:prog 64->prog 64)(rest:option(prog 64)):=
match rest with Some q=>if mark(build q)then None else Some(build q)|None=>None end.
Fixpoint replace_spine(p:prog 64):option(prog 64):=
if mark p then Some replacement else match p with
|Dec k sh e b=>rebuild_unmarked(Dec k sh e)(replace_spine b)
|Seq a b=>rebuild_unmarked(Seq a)(replace_spine b)
|DecCall k sh f args b=>rebuild_unmarked(DecCall k sh f args)(replace_spine b)
|_=>None end.

Theorem replaced_caller_path {F} target(u s:state 64 F)p:
caller_path mark target u p s ->mark replacement=true ->
forall new,replace_spine p=Some new ->caller_path mark replacement u new s.
Proof.
intros Path Hit;induction Path;intros new Check;cbn[replace_spine]in Check;try rewrite H in Check.
- destruct target;cbn[replace_spine]in Check;rewrite H in Check;injection Check as <-;apply at_mark;exact Hit.
- destruct(replace_spine b)as[next|]eqn:R;cbn[rebuild_unmarked]in Check;[|discriminate Check].
destruct(mark(Dec k sh e next))eqn:Off in Check;[discriminate Check|injection Check as <-].
eapply after_dec;[exact Off|eassumption|assumption|apply IHPath;reflexivity].
- destruct(replace_spine b)as[next|]eqn:R;cbn[rebuild_unmarked]in Check;[|discriminate Check].
destruct(mark(Seq a next))eqn:Off in Check;[discriminate Check|injection Check as <-].
eapply after_seq;[exact Off|eassumption|apply IHPath;reflexivity].
- destruct(replace_spine q)as[next|]eqn:R;cbn[rebuild_unmarked]in Check;[|discriminate Check].
destruct(mark(DecCall k sh f args next))eqn:Off in Check;[discriminate Check|injection Check as <-].
eapply after_bind;[exact Off|eassumption|eassumption|assumption|assumption|apply IHPath;reflexivity].
Qed.
End Replace.
End Qz2dbf.

Module Qz2dc0.
Import lemmas.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz19d Qz22 Qz10bc Qz103d Qz93e Qz1072 Qzc82 Qz103e Qz101c Qz100e Qzc7e Qzc7d Qz7e Qz31f Qz100d Qz1 Qz1d Qz17 Qz5 Qz3 Qz1a3 Qz437 Qz60f Qz865 Qz869 Qz4b Qz162 Qz63 Qz104c Qz46.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import Qz10c0 Qz46c Qz320 Qz29d Qzfdc Qz4d Qz4c Qz7f Qzdb Qz436 Qz5f2 Qz431 Qzfd7 Qz2f5 Qz46.
Import Qz10e0 Qz1c7 Qz1a2 Qzc7d.
Import Qz10ec Qz10ed Qz34b Qz2ff Qz10bd Qz400 Qz3ad.
Import Qz65a Qz10c9 Qzfe4 Qz634 Qz10e8 Qz10d6 Qz1b45 Qz5da Qz5db Qz40a Qzfe9 Qzfe7 Qz659.
Import Qz10cd Qza5 Qz10e9 Qz10ea Qz191 Qz50.
Import Qz12dd Qz1b49 Qz1b4a Qz1b4b Qzbe7 Qzbe8 Qz10ee Qz106f Qz10e3 Qzb8f.
Import Qz10c6 Qz1738 Qz73d Qze6d Qz70 Qz159.

Import Qz1b4c Qz1b4d Qz1096 Qz10a9 Qz10a7 Qz10a8 Qz1092 Qz95b Qzfe8.

Import Qz1b4e Qz10bf Qzfe6.
Import Qz1b56 Qz1b55 Qz14c7 Qz183 Qz1c1.
Import Qz1b57 Qz3c Qz30c Qz6aa.
Import Qz1b Qz60.
Import Qz1b58 Qz465 Qz29f Qz2f4.
Import Qz4bf.
Import Qz1b5c Qz2db7 Qz2db6 Qz1b05 Qz39b.
Import Qz2db9 Qz1846 Qz2dbc Qz2dbd Qz17dc.
Import Qz2dbe Qz1b5e Qz2dbf Qz2db8 Qz1844 Qzfe3 Qz248 ProtectedGlobal Qz2a5 Qz3a5 Qz1b5d Qz1b5b Qzdf8 Qz14f7.
Definition stable_loop_owner:=enclosing_on_spine raw_loop_parent stable_push_mark outside_transaction receipt_prefix.
Definition after_receipt_rows:=match stable_loop_owner with Some(Seq _ tail)=>tail|_=>Skip end.
Example stable_loop_routes:
stable_loop_owner=Some(Seq raw_log_loop after_receipt_rows) /\
replace_spine raw_loop_parent(Seq raw_log_loop after_raw_loop)receipt_prefix=Some(receipt_part false) /\
enclosing_on_spine stable_push_mark stable_push_mark outside_transaction after_receipt_rows=Some stable_push /\
replace_spine stable_push_mark stable_site after_receipt_rows=Some raw_log_tail /\
excludes_site stable_push_mark outside_transaction raw_log_loop=true /\
excludes_site stable_push_mark outside_transaction(Seq(pushed_store true)(vector_tail true))=true /\
stable_push=push_unit true(vector_tail true).
Proof. vm_compute;repeat split;reflexivity. Qed.

Example stable_copy_keys:
forallb(fun k=>globals_check k(preserves_key k 5)(before_mark stable_push_mark after_receipt_rows))decoder_catalog_globals=true.
Proof. vm_compute;reflexivity. Qed.

Lemma stable_root_only {F}(s t:state 64 F)q:code s=guest_table ->
reached stable_push s q t ->stable_push_mark q=true ->t=s.
Proof.
intros C At Mark;destruct(reach_first _ _ _ _ At)as[(_ & Eq)|(child & v & E & Next)];[congruence|].
destruct stable_loop_routes as(_ & _ & _ & _ & _ & Safe & Shape).
exfalso;enough(Off:excludes_site stable_push_mark outside_transaction child=true).
{ pose proof(excluded_reach _ _ (proj1 ProofBatch0081.Qz1b5e.exclude_stable_push) child v q t (child_code _ _ _ _ C E) Off Next);congruence. }
rewrite Shape in E;unfold push_unit in E;inversion E;subst;
[eapply excluded_body;[exact(proj1 ProofBatch0081.Qz1b5e.exclude_stable_push)|exact C|eassumption|reflexivity]|exact Safe].
Qed.
End Qz2dc0.

Module Qz2dc1.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz2db6.
Import Qz1d Qz7e Qz5 Qz3 Qz1 Qz17 Qz2ff Qz1a3 Qz437 Qz22 Qz431 Qz19d Qz60f Qz93e Qz31c Qz1a2 Qzce6 Qz1c7 Qzd22 Qzd20 Qz996 Qz14f7 Qz173b Qz173c Qzd55 Qzdb Qz162 Qz4b Qza01 Qz2f4.
Open Scope N_scope.
Local Opaque guest_table guestAst.
Local Abbreviation sysbody:=(function_body guestFn_process_unchecked_system_transaction).
Local Abbreviation request_body:=(function_body guestFn_process_general_purpose_requests).
Import Qz183e Qz28a Qz249 Qz2f5 ProtectedGlobal Qz2b8 Qz17e3 Qz173e Qz9c4 Qz63.
Import extra.
Import Qzfe3 Qz1472 Qz183f Qz51 Qz17 Qz31f Qz464 Qz52 Qz1d Qzfea Qz4b2 Qz461 Qz45f.

Import Qz1840 Qzfe4 Qz31a Qz316 Qz5dd Qz78e Qz40a Qz45b Qz46.
Import Qz1841 Qz10b2 Qz400 Qz436 Qz10b7 Qz10b3 Qz109e.
Import Qz1740 Qz1845 Qz173f Qz19b Qz10a2 Qz4b8 Qz3a5 Qz249 Qz5f5 Qz2a0.
Import Qz1846.
Import Qz1847.
Import Qz2dba Qz2db9 Qz1849 Qz2d58 Qz184b Qz1e18 Qz17f7 Qz1098 Qz1094 Qz1844 Qz7f Qz1093 Qz1096 Qzd6e.
Import Qz2dc0 Qz2db8 Qz1b5e Qz2dbb Qz2dbe Qz2db7 Qz1b5c Qz1b58 Qz191.
Section Sites.
Context {F:Type}(start:state 64 F)(lower:N)(bo arr pl rows n bs ws:word 64)(first:state 64 F).
Local Abbreviation cells:=(fun c:word 64=>c=ws).




End Sites.
End Qz2dc1.

Module Qz2dc2.
Import Qz9ff.
Import Qza15.
Import Qz60f Qzb33 Qz46 Qzb34 Qzb1e.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz7e Qz19d Qz191 Qz5f9 Qz2f5 Qz5da Qz5fa Qz5f8 Qz634 Qz630 Qz5f5 Qz3a5 Qz4b8 Qz1 Qz40a Qz5d9 Qz5db ProtectedGlobal Qz6b7 Qz5f6 Qz2f4.
Open Scope N_scope.

Import Parameters.
Import Qz99a Qz99b Qz99c Qz46c Qz5f2 Qz9b3 Qz8c Qz1a2 Qz7 Qz51 Qz7f Qz17.
Import Qz1a3 Qz516 Qz46b Qz9b4 Qz9bf Qz9c8 Qz4da Qz4d9 Qz4bf Qz4be Qz1d Qz19b Qz162 Qz4b Qz31f Qz316.
Import SourceSemantics.
Import Qz2ff Qz22 Qz43a Qz9cc Qz6b5 Qz6af Qz6b1 Qz6b0 Qz183 Qz655 Qz46 Qz431 Qz1d Qz973.
Import Qz9b5 Qz9c3 Qz681.
Local Opaque guestAst guest_table.
Import Qz9c4.
Import lemmas.
Import Qz437 Qzdb Qz1 Qz63 Qz7f Qz46 Qz9e6 Qz9e5.
Import Qz9ed Qz9e4 Qz46b Qz99b Qz9e2 Qz46c Qz792 Qza00 Qz384 Qz9a8 Qz431 Qz2ff Qz1a2 Qz194 Qz51.
Import Qza09 Qza0a Qza0b Qza02.
Import Qzb18 Qzb19.
Import Qzb35 Qzb1a.
Import Qzb36 Qzb37 Qzb51 Qzb93 Qzbd0 Qzb52 Qzb90 Qzb8f Qz7fa Qza14 Qz436.
Import Qzbd1 Qzbd4.
Import Qz31c Qzc6d Qzc76 Qzc77.
Import Qzc78 Qzca2 Qzca3 Qzc98 Qz2a0.
Import Qzca4 Qzcaa Qzca8 Qzcab Qz5ea Qz8c.
Import Qzcce Qzccf Qzc9a Qzc86 Qzc83 Qz248 Qz2c8 Qz511 Qz516 Qzc6c Qz5f Qz2f5.
Import Qzcd0 Qz1c7 Qza01.
Import Qzcd3 Qzcd2 Qz29d Qzcd6 Qzcdb.
Import Qzcdc Qzd24 Qzd25 Qzd26 Qzd27 Qzd28.
Import Qzd4a Qzd48 Qzd46 Qzd4b.
Import Qzc2f Qz9ec.
Import Qz112c Qzaf0.
Import Qz112e Qz112f Qzce6 Qzce4 Qz50.
Import Qz322.
Definition system_launch_operand {F}(sys:state 64 F):=forall target,has_word sys(strlit "target")target ->forall launch,
reached(function_body guestFn_process_unchecked_system_transaction)sys process_launch_tail launch ->
memory launch target=memory sys target ->installed_index_miss launch target.
Definition prior_system_operand {F}(start sys:state 64 F):=forall b first target,
reached Qz1d.entry_call start beacon_call_site b ->reached beacon_call_site b (function_body guestFn_process_unchecked_system_transaction)first ->
state_frame first=state_frame b ->after_system_return beacon_args b after_beacon first sys ->
has_word sys(strlit "target")target ->memory sys target=memory first target.
Theorem initialized_system_launch_operand input ctxt s0 k sys lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1d.entry_call start(function_body guestFn_process_unchecked_system_transaction)sys ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
lower<=clock sys ->prior_system_operand start sys ->system_launch_operand sys.
Proof.
intros D start Sys U P T Prior target Name launch R E.
destruct(system_beacon_operand input ctxt s0 k sys lower target D Sys Name T U P)as(b & B & From & Miss).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
destruct(direct_system_entry beacon_args after_beacon b sys (path_mapped _ _ _ _ M B) From)as(first & First & Frame & Cases).
apply(Miss process_launch_tail launch (reached_trans _ _ _ _ _ _ Sys R));rewrite E.
destruct Cases as[<-|Later];[|rewrite(Prior b first target B First Frame Later Name)].
all:exact(f_equal(fun st:state 64 _=>memory st target)Frame).
Qed.
End Qz2dc2.

Module Qz2dc3.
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
Import Qz5 Qz3 Qz1 Qz3c Qz63 Qz17 Qz51 Qz52 Qz3e Qz39b Qz4b Qz2f9 Qz4c Qz46 Qz15d Qz3a7 Qz5f7 Qz70 Qz159 Qz4d Qz162.

Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qz7e Qz19d Qz1c8 Qz634 Qz63a Qz5f5 Qz638 Qz60f Qz5f2 Qz1d.
Import Qzfe1 Qz63c Qz63b Qz5f6 Qz5f8.
Import Qzdb Qz93b Qz865 Qzfe0 Qz3e Qz349 Qz34b Qz2f7.
Import alignment.
Import Qz2f4 Qzfe2 Qz19b Qzb19 Qz191 Qz2c8 Qz248 Qz464 Qz51 Qz461 Qz466 Qz31f Qz45f Qz2b8 Qz2b7.
Import Qz2ff Qzfe3 Qzfe4 Qz634 Qz5f9 Qz5d9 Qz5dd Qz5dc Qz5db Qz40a Qz63c.
Import Qz320 Qz34f Qzfe5.
Import Qzfe7 Qz9d3 Qz3a5 Qz1a2.
Import Qzfd7 Qz7f Qza5 Qz2f5 Qz4b8 Qz630.
Import Qz194.
Import Qz64 Qzfea Qz183e Qz4b2.
Lemma receipt_counter_other_word {F}(s t:state 64 F) bo off n name r:
FLOOKUP(globals s)(strlit "bo")=Some(ValWord bo) ->off<dimword 64 ->n<dimword 64 ->off<>n ->
evaluate(accumulate n name,s)=(r,t) ->memory t(bo+n2w off)%w=memory s(bo+n2w off)%w.
Proof.
intros Bo Fit Bound Apart W;unfold accumulate in W.
set(e:=Op asm.Add [gas_load(strlit "bo")n;Var Local name]:exp 64)in *.
pose proof(gas_address_eval s (strlit "bo") bo n Bo) as A.
destruct(eval s e)as[v|]eqn:V.
2:{ rewrite evaluate_eqn in W;cbn [evaluate_body]in W;rewrite A,V in W;injection W as _ <-;reflexivity. }
destruct(op_returns_word s _ _ _ V)as[w ->].
destruct r as [res|].
- rewrite evaluate_eqn in W;cbn [evaluate_body]in W;rewrite A,V in W;cbn [ValWord]in W.
destruct(mem_stores _ _ _ _)in W;[discriminate W|injection W as _ <-;reflexivity].
- destruct(stored_word _ _ _ _ _ _ A V W)as(_ & _ & Keep);apply Keep.
intro Eq;apply Apart;exact(proj1(offset_equal bo off n Fit Bound) Eq).
Qed.
End Qz2dc3.

Module Qz2dc4.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz1d Qz7e Qz5 Qz3 Qz1 Qz17 Qz2ff Qz1a3 Qz437 Qz22 Qz431 Qz19d Qz60f Qz93e Qz31c Qz1a2 Qzce6 Qz1c7 Qzd22 Qzd20 Qz996 Qz14f7 Qz173b Qz173c Qzd55 Qzdb Qz162 Qz4b Qza01 Qz2f4.
Open Scope N_scope.
Local Opaque guest_table guestAst.
Local Abbreviation sysbody:=(function_body guestFn_process_unchecked_system_transaction).
Local Abbreviation request_body:=(function_body guestFn_process_general_purpose_requests).
Local Abbreviation catalog:=prior_withdrawal_catalog.
Local Abbreviation heap_bound s:=(forall hp,heap_ptr_at s hp ->w2n hp<=w2n heap_limit).

Import Qz3a6 Qz50 Qz14f6 Qz173d Qz1472.
Import Qz1565 Qz173e Qzd6e Qzd6a Qzd62 Qz154e Qz191 Qz249 Qz19b Qz684 Qz63 Qz242 Qz195 Qz3a5 Qz2a0 Qz9ff Qz5f5.
Import Qz173f Qzd95 Qz2c8 Qz248.
Import Qz1740 Qz184e.
Import Qz18b8.
Import Qz2d59 Qz1e18 Qz2dc3 Qz2daf Qz2dad Qz39b Qz5f6 Qz9dc Qzfd7 Qz2f5 Qz46 Qz630 Qz4b8.



Section Pointer.
Context {F:Type}(start:state 64 F)(lower:N)(bo arr pl rows n bs:word 64)(cells:word 64->Prop).
Local Abbreviation layout s:=(transaction_request_invariant bo arr pl rows n bs cells s /\block_receipt_rows s bs bo arr).






End Pointer.
End Qz2dc4.

Module Qz2dc5.
Import lemmas.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz19d Qz22 Qz10bc Qz103d Qz93e Qz1072 Qzc82 Qz103e Qz101c Qz100e Qzc7e Qzc7d Qz7e Qz31f Qz100d Qz1 Qz1d Qz17 Qz5 Qz3 Qz1a3 Qz437 Qz60f Qz865 Qz869 Qz4b Qz162 Qz63 Qz104c Qz46.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import Qz10c0 Qz46c Qz320 Qz29d Qzfdc Qz4d Qz4c Qz7f Qzdb Qz436 Qz5f2 Qz431 Qzfd7 Qz2f5 Qz46.
Import Qz10e0 Qz1c7 Qz1a2 Qzc7d.
Import Qz10ec Qz10ed Qz34b Qz2ff Qz10bd Qz400 Qz3ad.
Import Qz65a Qz10c9 Qzfe4 Qz634 Qz10e8 Qz10d6 Qz1b45 Qz5da Qz5db Qz40a Qzfe9 Qzfe7 Qz659.
Import Qz10cd Qza5 Qz10e9 Qz10ea Qz191 Qz50.
Import Qz12dd Qz1b49 Qz1b4a Qz1b4b Qzbe7 Qzbe8 Qz10ee Qz106f Qz10e3 Qzb8f.
Import Qz10c6 Qz1738 Qz73d Qze6d Qz70 Qz159.

Import Qz1b4c Qz1b4d Qz1096 Qz10a9 Qz10a8 Qz1092 Qz95b Qzfe8.

Import Qz1b4e Qz10bf Qzfe6.
Import Qz1b56 Qz1b55 Qz14c7 Qz183 Qz1c1.
Import Qz1b57 Qz3c Qz30c Qz6aa.
Import Qz1b Qz60.
Import Qz1b58 Qz465 Qz29f Qz2f4.
Import Qz4bf.
Import Qz1b5c Qz2db7 Qz2db6 Qz1b05 Qz39b.
Import Qz2db9 Qz1846 Qz2dbc Qz2dbd Qz17dc.
Import Qz2dbe Qz1b5e Qz2dbf Qz2db8 Qz1844 Qzfe3 Qz248 ProtectedGlobal Qz2a5 Qz3a5 Qz1b5d Qz1b5b Qzdf8 Qz14f7.
Import Qz2dc0 Qz10a7.
Lemma stable_storage_after_rows {F}(s u:state 64 F) bo arr pl rows n bs c raw stable read ptr:
mapped s ->receipt_catalog_pair s bo arr pl rows n bs c raw stable read ->
caller_path stable_push_mark stable_push u after_receipt_rows s ->
eval u(gas_load(strlit "bo")(list_slot_offset true))=Some(ValWord ptr) ->
vector_storage_frame u ptr read.
Proof.
intros M ((Bo & _ & _ & _ & hp & H & Foot) & Slot & Peer & Stable) Path Operand.
destruct stable_loop_routes as(_ & _ & _ & Replace & _).
pose proof(replaced_caller_path stable_push_mark stable_site _ _ _ _ Path eq_refl _ Replace)as Full.
pose proof(cut_path_reaches _ _ _ _ _ Full)as At.
pose proof Stable as(old & data & count & cap & Ho & Words & Pos & Size & Head & (End & Limit) & Sep).
unfold heap_ptr_at in Ho;rewrite H in Ho;injection Ho as <-.
destruct(stable_push_after_copy s u stable_site hp M H Limit At eq_refl)as(Credit & Keep).
assert(Keys:forall k,List.In k decoder_catalog_globals ->FLOOKUP(globals u)k=FLOOKUP(globals s)k).
{ intros k In;pose proof stable_copy_keys as K;rewrite forallb_forall in K.
exact(prefix_global_binding k _ (preserves_key_sound k 5) _ _ _ _ _ Path (proj1 M)(K k In)). }
assert(D:memaddrs u=memaddrs s)by(rewrite(proj2(path_mapped _ _ _ _ M At));exact(eq_sym(proj2 M))).
destruct Credit as(top & T & Gain & TopLimit).
pose proof Peer as(h & pdata & pn & pc & Hpeer & _ & _ & _ & _ & _ & Psep).
unfold heap_ptr_at in Hpeer;rewrite H in Hpeer;injection Hpeer as <-.
assert(CU:FLOOKUP(globals u)(strlit "bo")=Some(ValWord bo))by(rewrite Keys by(unfold decoder_catalog_globals;cbn;tauto);exact Bo).
assert(SU:gas_cell u bo 72=Word stable).
{ unfold gas_cell;rewrite Keep by(apply(proj1(Psep _ (or_intror(or_introl eq_refl)))));exact(proj2 Slot). }
pose proof(read_stored_scalar u _ _ _ (gas_address_eval u _ _ _ CU) ltac:(rewrite D;exact(proj1 Slot)) SU)as E.
change(eval u(gas_load(strlit "bo")(list_slot_offset true))=Some(ValWord stable))in E;rewrite E in Operand;injection Operand as <-.
exists top,data,count,cap;split;[exact T|split].
- destruct Words as(W & X & Y);unfold vector_words,gas_cell;split;[|split];rewrite Keep;
try assumption;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
- split;[exact Pos|split;[exact Size|split;[exact Head|split;[lia|]]]].
intros x R;destruct(Sep x R)as(Old & Hdr & Buf);split;[exact(N.le_trans _ _ _ Old Gain)|exact(conj Hdr Buf)].
Qed.

Lemma separated_storage_slot {F}(s:state 64 F)l P:
mapped s ->vector_storage_frame s l P ->returning_log_slot s l P.
Proof.
intros M (hp & data & n & cap & Heap & Words & Pos & Size & Header & (End & Limit) & Sep).
assert(Fit:16*cap<dimword 64)by(change(w2n heap_limit)with 2952790016 in Limit;change(dimword 64)with 18446744073709551616;lia).
destruct Words as(B & Len & K).
apply(log_slot_from_layout s l data hp n cap P M Heap Limit Fit Size B Len K).
- intros Spare a A[Eq|Eq];destruct(Sep a A)as(_ & Head & Buffer);apply(f_equal w2n)in Eq.
+ rewrite frame_slot_offset in Eq by(pose proof(w2n_lt hp);lia);lia.
+ rewrite word_mul_n2w,frame_slot_offset in Eq by(pose proof(w2n_lt hp);lia);lia.
- intros Full Span a A[(off & In & Eq)|(Over & _)];destruct(Sep a A)as(Old & Head & _);[|lia].
destruct In as[<-|[<-|[<-|[]]]];apply(f_equal w2n)in Eq;rewrite frame_slot_offset in Eq by(pose proof(w2n_lt hp);lia);lia.
Qed.

Example raw_loop_receipt_path:
enclosing_on_spine raw_loop_parent raw_push_mark outside_transaction receipt_prefix=Some(Seq raw_log_loop after_receipt_rows) /\
excludes_site raw_push_mark outside_transaction after_receipt_rows=true.
Proof. vm_compute;split;reflexivity. Qed.
End Qz2dc5.

Module Qz2dc6.
Import lemmas.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz19d Qz22 Qz10bc Qz103d Qz93e Qz1072 Qzc82 Qz103e Qz101c Qz100e Qzc7e Qzc7d Qz7e Qz31f Qz100d Qz1 Qz1d Qz17 Qz5 Qz3 Qz1a3 Qz437 Qz60f Qz865 Qz869 Qz4b Qz162 Qz63 Qz104c Qz46.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import Qz10c0 Qz46c Qz320 Qz29d Qzfdc Qz4d Qz4c Qz7f Qzdb Qz5f2 Qz431 Qzfd7 Qz2f5 Qz46.
Import Qz10e0 Qz1c7 Qz1a2 Qzc7d.
Import Qz10ec Qz10ed Qz34b Qz2ff Qz10bd Qz3ad.
Import Qz65a Qz10c9 Qzfe4 Qz10e8 Qz10d6 Qz1b45 Qz5da Qz5db Qz40a Qz659.
Import Qz10cd Qza5 Qz10e9 Qz10ea Qz191 Qz50.
Import Qz12dd Qz1b49 Qz1b4a Qz1b4b Qzbe7 Qzbe8 Qz10ee Qz106f Qz10e3 Qzb8f.
Import Qz10c6 Qz1738 Qz73d Qze6d Qz70 Qz159.

Import Qz1b4c Qz1b4d Qz1096 Qz10a9 Qz10a8 Qz1092 Qz95b Qzfe8.

Import Qz1b4e Qz10bf Qzfe6.
Import Qz1b56 Qz1b55 Qz14c7 Qz183 Qz1c1.
Import Qz1b57 Qz3c Qz30c Qz6aa.
Import Qz1b Qz60.
Import Qz1b58 Qz465 Qz29f Qz2f4.
Import Qz4bf.
Import Qz1b5c Qz2db7 Qz2db6 Qz1b05 Qz39b.
Import Qz2db9 Qz1846 Qz2dbc Qz2dbd Qz17dc.
Import Qz2dbe Qz1b5e Qz2dbf Qz2db8 Qz1844 Qzfe3 Qz248 ProtectedGlobal Qz2a5 Qz3a5 Qz1b5d Qz1b5b Qzdf8 Qz14f7.
Import Qz2dc0 Qz10a7.
Import Qz2dc5 Qz2dc3 Qz1094 Qz1093 Qz10b3 Qz10b7 Qz10b2 Qz109e Qz109f Qzfea Qzfe9 Qzfe7 Qz1098 Qz5f9 Qz400 Qz436 Qz5dd Qz5d9 Qz634 Qzfe5 Qz4b2 Qz461.



Section Receipt.
Context {F:Type}(s:state 64 F)(bo arr pl rows n bs c out:word 64).
Local Abbreviation word:=(bo+n2w 24)%w.
Local Abbreviation frame:=(word_points_to word(memory s word)).










End Receipt.
End Qz2dc6.

Module Qz2dc7.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz1d Qz7e Qz5 Qz3 Qz1 Qz17 Qz2ff Qz1a3 Qz437 Qz22 Qz431 Qz19d Qz60f Qz93e Qz31c Qz1a2 Qzce6 Qz1c7 Qzd22 Qzd20 Qz996 Qz14f7 Qz173b Qz173c Qzd55 Qzdb Qz162 Qz4b Qza01 Qz2f4.
Open Scope N_scope.
Local Opaque guest_table guestAst.
Local Abbreviation sysbody:=(function_body guestFn_process_unchecked_system_transaction).
Local Abbreviation request_body:=(function_body guestFn_process_general_purpose_requests).
Local Abbreviation catalog:=prior_withdrawal_catalog.
Local Abbreviation heap_bound s:=(forall hp,heap_ptr_at s hp ->w2n hp<=w2n heap_limit).

Import Qz3a6 Qz50 Qz14f6 Qz173d Qz1472.
Import Qz1565 Qz173e Qzd6e Qzd6a Qzd62 Qz154e Qz191 Qz249 Qz19b Qz684 Qz63 Qz242 Qz195 Qz3a5 Qz2a0 Qz9ff Qz5f5.
Import Qz173f Qzd95 Qz2c8 Qz248.
Import Qz1740 Qz184e.
Import Qz18b8.
Import Qz2d59 Qz1e18 Qz2dc3 Qz2daf Qz2dad Qz39b Qz5f6 Qz9dc Qzfd7 Qz2f5 Qz46 Qz630 Qz4b8.
Import Qz2dc4 Qz2dc6 Qz10a2 Qz436 Qz22 Qz28a Qzfe1.
Section Pointer.
Context {F:Type}(start:state 64 F)(lower:N)(bo arr pl rows n bs:word 64)(cells:word 64->Prop).
Local Abbreviation layout s:=(transaction_request_invariant bo arr pl rows n bs cells s /\block_receipt_rows s bs bo arr).










End Pointer.
End Qz2dc7.

Module Qz2dc8.
Import Base.
Import words.
Import panLang.
Import panSem.
Import Qz2dbb Qz2dc7 Qz2dc6 Qz2dc1 Qz2dbe Qz1846 Qz191 Qz2db8 Qz1b58 Qz2dc5 Qz1096 Qz39b Qz17.
Open Scope N_scope.

Section SharedLoop.
Context {F:Type}(start:state 64 F)(lower:N)(bo arr pl rows n bs ws:word 64)(first:state 64 F).
Local Abbreviation cells:=(fun c:word 64=>c=ws).













End SharedLoop.
End Qz2dc8.

Module Qz2dc9.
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
Import Qz18be Qzd6b Qzd77 Qz1551 Qz156d Qz3a5 Qz249 Qz630 Qz4d6 Qzfd7 Qz29d Qz147d Qz156a Qz46b Qz99b Qz1d Qz7e Qz17 Qz437 Qz1a3 Qz22 Qz31c Qz60f Qz1 Qz5f Qz4b Qz50 Qzdb Qz173e Qz184e Qzd54 Qzd62 Qz46 Qz2ff Qzdfe Qzd57 Qz19b Qz9ec Qz13e5 Qz5 Qz3 Qz19d Qz14f7 Qz1822 Qz1443 Qz162.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Definition ordinary_wrapper_fields {F}(site:state 64 F) bo arr pl rows n bs ws msg ptr tx log buf dir floor fence first:=
has_word site(strlit "m")msg /\gas_cell site msg 24=Word ptr /\(ptr=n2w 0 \/sourceBase<=w2n ptr) /\
FLOOKUP(globals site)(strlit "journal")=Some(ValWord log) /\FLOOKUP(globals site)builder_key=Some(ValWord buf) /\
w2n buf+64<=w2n tx /\w2n arr+128<=floor /\
message_tables_owning site bs tx msg fence first(fun b len=>
message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len \/ (b=bo /\len=receipt_region_size bo arr)) /\
withdrawal_catalog_before site bs pl rows n bo arr tx log buf ws dir floor(w2n fence).




Theorem initialized_wrapper_entry_fields input ctxt s0 k lower bo arr pl rows n bs ws site ls ret val msg ptr tx log buf dir floor fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
reached Qz1d.entry_call start invoke_message site ->
Qz7e.entry_call site(strlit "process_message_call")[Var Local(strlit "m")]message_wrapper ls One ->
let s:=set_locals ls(dec_clock site)in evaluate(message_wrapper,s)=(Some(panSem.Return val),ret) ->
lower<=clock ret ->transaction_request_invariant bo arr pl rows n bs (fun c=>c=ws)site ->
ordinary_wrapper_fields site bo arr pl rows n bs ws msg ptr tx log buf dir floor fence first ->
wrapper_entry_layout bo arr pl rows n bs ws s msg ptr tx log buf dir floor fence first.
Proof.
intros D start U P At Enter s Run Cut Inv (Named & Target & Low & Journal & Buffer & Top & Floor & Tables & Cat).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
assert(Here:reached Qz1d.entry_call start message_wrapper s)by(eapply reached_child;[exact At|eapply bound_run;exact Enter]).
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
destruct(message_entry_arenas start s lower M (declaration_base _ _ _ D) U P Here ltac:(pose proof(evaluate_clock _ _ _ _ Run);lia))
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
End Qz2dc9.

Module Qz2dca.
Import Qz2d73.
Import Qzd2f Qz1bd5 Qz1915.
Import Qzde9 Qz1fe9 Qz2d70.
Import Qz2d71 Qzdc9.
Import Qz1740 Qzd68 Qz18ad.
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
Import Qz18be Qzd6b Qzd77 Qz1551 Qz156d Qz3a5 Qz249 Qz630 Qz4d6 Qzfd7 Qz29d Qz147d Qz156a Qz46b Qz99b Qz1d Qz7e Qz17 Qz437 Qz1a3 Qz22 Qz31c Qz60f Qz1 Qz5f Qz4b Qz50 Qzdb Qz173e Qz184e Qzd54 Qzd62 Qz46 Qz2ff Qzdfe Qzd57 Qz19b Qz9ec Qz13e5 Qz5 Qz3 Qz19d Qz14f7 Qz1822 Qz1443 Qz162.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import Qz2dc9 Qz2d68 Qz2d66 Qz2d59 Qz1fea Qz2d05 Qz1852 Qzf0b Qz18bb Qz4b8 Qz9ff Qz19ae Qz1e1f Qz2d04 Qz19ac Qz2f5.

Import Qz99a Qz9fd Qz67b Qzd59.

Lemma message_interval_shrink {F}(s:state 64 F)bs tx msg fence first regular lo base arr:
w2n lo<=w2n base ->w2n base<=w2n arr ->
message_tables_owning s bs tx msg fence first(with_receipt_region regular lo arr) ->
message_tables_owning s bs tx msg fence first(with_receipt_region regular base arr).
Proof.
intros Low Hi (hp & old & fresh & warm & Ptr & A & Cap & Bs & Tx & Fence & Msg & End & B & T & Bl & Tr & W & Group & ND & Bounds).
exists hp,old,fresh,warm;split;[exact Ptr|split;[exact A|split;[exact Cap|split;[exact Bs|split;[exact Tx|split;[exact Fence|split;[exact Msg|split;[exact End|]]]]]]]].
split;[exact B|split;[exact T|split;[exact Bl|split;[exact Tr|split;[exact W|split;[|split;[exact ND|]]]]]]].
- split;[|exact(proj2 Group)];intros item I;destruct(proj1 Group item I)as(R & Apart);split;[exact R|].
intros b len d size [Reg|(-> & ->)] Seg;[exact(Apart b len d size (or_introl Reg) Seg)|].
pose proof(Apart lo (receipt_region_size lo arr)d size (or_intror(conj eq_refl eq_refl)) Seg).
unfold segment_apart,receipt_region_size in *;lia.
- intros b len [Reg|(-> & ->)];[exact(Bounds b len (or_introl Reg))|].
pose proof(Bounds lo (receipt_region_size lo arr)(or_intror(conj eq_refl eq_refl))).
unfold receipt_region_size in *;lia.
Qed.

Definition beneficiary_watch {F}(s:state 64 F)(a:word 64):=
exists env,FLOOKUP(globals s)(strlit "be")=Some(ValWord env) /\a=(env+n2w 32)%w.

Import Qz18f8 Qz18b1 Qz2d72 Qz1853 Qz436 Qz1830 Qzd63 Qz2dac Qz1e22 Qz1e21 Qz18f7 Qz18c6 Qz2f0.
End Qz2dca.

Module Qz2dcb.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import Qz1736 Qz1562 Qz1545 Qz1543 Qz14e9 Qz14be Qz154e Qz14f2 Qze63 Qzd19 Qzd0d Qz9e3 Qz436 Qz22 Qz60f Qz17 Qz1d Qz5 Qz7e Qz19d Qz1a3 Qz162 Qzc2d Qzc30 Qzd66 Qz1444 Qz6b3 Qzd63 Qz889 Qz6b0 Qzd64 Qz6b5 Qzd60 Qz9fd Qz67b Qz9ec Qzd62 Qzd6a Qz46 Qzdb Qz183 Qz50 Qz1 Qz4b Qz2ff Qz9b7 Qz39b.
Import panLang.
Import Qz17fc Qz1815 Qz1816 Qz1012 Qz1801 Qz14ea Qz5ea Qz437 Qz1817 Qz1818 Qzde7 Qzdf8 Qz66d Qz3.
Import Qz31c Qz1819 Qz51.
Import Qz1737 Qzbe7 Qz181f Qz181a Qz1820 Qz191 Qz3ad Qz1565 Qz5f Qz13e7 Qz1557 Qz63 ProtectedGlobal Qz2a5 Qz1a2 Qz1741 Qz516.
Import Qz1824 Qzbe9 Qz181e Qz16cc Qzbe8 Qz1094 Qz1823 Qz1822 Qz65 Qz4c Qzc7e Qz17f7 Qz17dc Qz34f.
Import Qz1825 Qz1826 Qz173f Qz173e Qz184d Qzd24 Qzd55.
Import Qz1874 Qz1875 Qz186c Qz1870 Qzb38 Qz2c8 Qz19c Qz248.
Import Qz1879 Qz2d3d Qz2d3c Qz19a3 Qz184e Qz996 Qz198c Qz1c7 Qz3a6 Qzc7a Qz14f7 Qzd6e.
Import Qz2cff Qz1873 Qzfd7 Qz2f5 Qzd59 Qz99a Qzcff Qz2d2f Qz2d2c.
Import Qz1e18.
Import Qz2d3e.
Import words.
Import Qz19a3 Qz3a6 Qz19a4 Qz184f Qz17fb Qz14f7 Qz1565 Qz2ff Qz1a3 Qz60f Qz1a2 Qzc7a Qz1c7 Qz173d Qz173e.
Import Qz19a5 Qzce4 Qzd5e Qzcdb Qz184e Qzc2f Qz1822 Qz19b Qz1596.
Import Qz19a6 Qz10dc Qz19a7 Qzd6e Qzcff Qz996 Qz173c Qzd20 Qz17e3 Qz511 Qz4be Qz112e Qz9b4 Qz1740 Qz248 Qz31c Qz8c Qz684 Qza01.
Import Qz1561 Qz154e Qz1551 Qzd6b Qzd77 Qz9fd Qz993 Qz994 Qzd66 Qzd64 Qzd63 Qzc30 Qz6b0 Qz6b5 Qz9ec Qzdb Qz1 Qz50 Qz183 Qz5 Qz3 Qz7e Qz19d Qz17 Qz1d Qz162 Qz66d Qz67b.
Import Qz1577 Qz9b7 Qzcfa Qz2a0 Qz6b3 Qz992 Qz6b1 Qzd76 Qz1444 Qzd65 Qzd75 Qzd82 Qz889 Qz39b Qz1562 Qz1560 Qzd6a Qzd60 Qz9f7 Qzc2d Qz4b Qz46.
Import Qzd62.
Import panSem.
Import Qzd6a Qzd63 Qzd64 Qzd66 Qz9fd Qzd6c Qz889 Qzc30 Qz6b5 Qz162 Qz9fa Qz9f7 Qz67b Qzd60 Qz972 Qz973 Qzd54 Qzd5c Qzefd Qz17 Qzdb Qz6b0 Qz22 Qz2ff Qz19b Qz7f Qz4b.
Import Qz9ff.
Import Qza15.
Import Qz60f Qzb33 Qz46 Qzb34 Qzb1e.
Import Qz5 Qz3 Qz7e Qz19d Qz191 Qz5f9 Qz2f5 Qz5da Qz5fa Qz5f8 Qz634 Qz630 Qz5f5 Qz3a5 Qz4b8 Qz1 Qz40a Qz5d9 Qz5db ProtectedGlobal Qz6b7 Qz5f6 Qz2f4.
Import Parameters.
Import Qz99a Qz99b Qz99c Qz46c Qz5f2 Qz9b3 Qz8c Qz1a2 Qz7 Qz51 Qz7f Qz17.
Import Qz1a3 Qz516 Qz46b Qz9b4 Qz9bf Qz9c8 Qz4da Qz4d9 Qz4bf Qz4be Qz1d Qz19b Qz162 Qz4b Qz31f Qz316.
Import SourceSemantics.
Import Qz22 Qz43a Qz9cc Qz6b5 Qz6af Qz6b1 Qz6b0 Qz183 Qz655 Qz1d Qz973.
Import Qz9b5 Qz9c3 Qz681.
Import Qz9c4.
Import Qz437 Qzdb Qz1 Qz63 Qz7f Qz46 Qz9e6 Qz9e5.
Import Qz9ed Qz9e4 Qz46b Qz99b Qz9e2 Qz46c Qz792 Qza00 Qz384 Qz9a8 Qz431 Qz2ff Qz1a2 Qz194 Qz51.
Import Qza09 Qza0a Qza0b Qza02.
Import Qzb18 Qzb19.
Import Qzb35 Qzb1a.
Import Qzb36 Qzb37 Qzb51 Qzb93 Qzbd0 Qzb52 Qzb90 Qzb8f Qz7fa Qza14 Qz436.
Import Qzbd1 Qzbd4.
Import Qz31c Qzc6d Qzc76 Qzc77.
Import Qzc78 Qzca2 Qzca3 Qzc98 Qz2a0.
Import Qzca4 Qzcaa Qzca8 Qzcab Qz5ea Qz8c.
Import Qzcce Qzccf Qzc9a Qzc86 Qzc83 Qz248 Qz2c8 Qz511 Qz516 Qzc6c Qz5f Qz2f5.
Import Qzcd0 Qz1c7 Qza01.
Import Qzcd3 Qzcd2 Qz29d Qzcd6 Qzcdb.
Import Qzcdc Qzd24 Qzd25 Qzd26 Qzd27 Qzd28.
Import Qzd4a Qzd48 Qzd46 Qzd4b.
Import Qzd5c Qzd5d Qzce4 Qzce6 Qzce5 Qz50.
Import Qzc2f.
Import Qzd5e Qzced Qzcda Qzd5f Qzd54 Qzd57.
Import Qzd61.
Import Qzd63 Qzc30 Qz9fd Qz9ec Qzd6c Qz67d Qz9fc Qz67b Qz66d Qz4b.
Import alignment.
Import Qz1736 Qz1dd8 Qz973 Qzd6c Qzd6a.
Import Qz2d3f Qz19a9 Qz2d63 Qz19a4 Qz184e Qz184f.
Import Qz1879 Qz186e Qzc2c Qz186d Qz186f Qz2f9 Qzd95 Qz9ff.
Import extra.
Import Qz187e Qz1888 Qz1871 Qz464 Qzc9f Qz12dd Qz100d Qz16a0 Qz65a Qz659 Qz109f Qz196 Qz29d.
Import Qz1889 Qz751.
Import Qz188a Qz146f.
Import Qz188d Qzfd7 Qz99b Qz46b Qz1569 Qz184b.
Import Qz2ce9 Qz2cfd Qz2cff Qz1873 Qz2f5 Qzd59 Qz99a Qz1820 Qz1878.
Import Qz2cf5 Qz21fc Qz1830 Qzd2f Qz156a Qzced Qz220b.
Import Qzb38.
Import Qz1 Qz437 Qz22 Qz431 Qz93e Qz31c Qzce6 Qz1c7 Qzd22 Qzd20 Qz173b Qz173c Qzd55 Qzdb Qz4b Qza01 Qz2f4.
Import Qz3a6 Qz50 Qz14f6 Qz173d Qz1472.
Import Qz173e Qzd6e Qz191 Qz249 Qz19b Qzd95 Qz684 Qz63 Qz242 Qz195 Qz3a5 Qz5f5.
Import Qz1564 Qz154e Qzd6a Qzd62 Qz1d Qz5 Qz3 Qz7e Qz19d Qz17 Qz2ff Qz1a3 Qz9ff Qz60 Qz162.

Import Qz2d00 Qz173f.
Import Qz1a2 Qz1565 Qz14f7 Qz996 Qz2a0 Qz8c Qz9b4 Qz60f.
Import Qz2d3f Qz1e18.
Import Qz2d64 Qz2d54 Qz2d0a Qz2d09.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation mark:=(binding_name "sender").
Local Abbreviation price := (binding_name "price").

(* guarded_price_gap_layout without the current transaction's return. *)
Theorem guarded_price_gap_layout_reach input ctxt s0 k first en m p lower bs pl rows n bo arr ws decoded:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let guard:=guarded_transaction_state first bo arr pl rows n bs ws in
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
(forall init,reached Qz1d.entry_call start (Seq tx_loop tx_loop_tail)init ->guard init) ->
(forall u v r,reached Qz1d.entry_call start tx_body u ->evaluate(tx_body,u)=(Some(panSem.Return r),v) ->
lower+1<=clock v ->guard u ->guard v) ->
(forall iter,lower<=clock iter ->reached Qz1d.entry_call start tx_iteration iter ->iteration_input_bounded iter) ->
reached Qz1d.entry_call start tx_body en ->has_word en(strlit "tx")decoded ->

evaluate(Qz996.fresh_tx_call,en)=(None,m) ->
caller_path price admission_binding p(transaction_after_fresh false)m ->lower<=clock p ->
mapped first ->encoded_descriptor_seed start first bo arr ->w2n ws+8<=w2n bs ->
w2n sponge_frontier<=w2n bs ->w2n bs+80<=w2n bo ->w2n bs<=w2n arr ->
block_environment_rows en bs bo ->88<=w2n(block_key_address bs) ->w2n(block_key_address bs)+24<=w2n bo ->w2n bo<=w2n arr ->
exists key ts log buf dir floor,
let regions:=sender_regions(fun b len=>receipt_decoded_regions bs pl rows n bo arr ts log buf decoded b len \/environment_gap bs bo b len)key in
has_word p(strlit "sender")key /\w2n bs+80<=w2n key /\query_owned regions key /\
w2n arr+128<=floor /\w2n arr+128<=w2n buf /\w2n buf+64<=w2n ts /\
ordinary_mark_layout bs pl rows n bo arr ts log buf regions p /\withdrawal_scan_catalog p bs pl rows n bo arr ts log buf ws dir floor /\
FLOOKUP(globals p)(strlit "bo")=Some(ValWord bo) /\FLOOKUP(globals p)(strlit "journal")=Some(ValWord log) /\
query_owned(sender_regions(high_account_regions bs pl rows n bo arr ts log buf)key)key /\
ordinary_mark_layout bs pl rows n bo arr ts log buf (sender_regions(high_account_regions bs pl rows n bo arr ts log buf)key)p /\
heap_ptr_at en ts /\(forall a,w2n bs<=w2n a ->(w2n a<w2n bo+88 \/w2n arr<=w2n a) ->w2n a+8<=w2n ts ->memory p a=memory en a) /\
exists storage,w2n ts+72<=w2n storage /\storage_root_cells ts storage p.
Proof.
intros D start guard U P Seed Body Input At Name Fresh Path Time Mf Output Low Sponge Bo Arr EnvRows KeyLo KeyBo BoArr.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(declaration_base _ _ _ D)as B.
assert(Tm:lower<=clock m)by(pose proof(path_clock_bound _ _ _ _ (cut_path_reaches _ _ _ _ _ Path));lia).
assert(Te:lower<=clock en)by(pose proof(evaluate_clock _ _ _ _ Fresh);lia).
destruct(raised_transaction_cut _ _ _ U P)as(Up & Spair).
assert(Earlier:lower+1<=clock en)by(pose proof(fresh_call_strict_clock _ _ Fresh);lia).
assert(Ip:forall iter,lower+1<=clock iter ->reached Qz1d.entry_call start tx_iteration iter ->iteration_input_bounded iter)
by(intros iter T R;exact(Input iter ltac:(lia) R)).
destruct(guarded_transaction_entry start first (lower+1) bo arr pl rows n bs ws en M B Up Spair Seed Body At Earlier)
as(_ & Inv & Word & Rows).
set(cells:=fun c:word 64=>c=ws).
destruct(ordinary_fresh_invariant_reach start lower bo arr pl rows n bs cells en m M B U P At Fresh Tm
ltac:(exists ws;reflexivity) ltac:(intros c ->;exact Low) Inv)as(Im & Tabs).
assert(Seen:reached tx_body en(transaction_after_fresh false)m)by(eapply reached_child;[apply reached_root|apply seq_right_run;exact Fresh]).
pose proof(reached_trans _ _ _ _ _ _ At Seen)as Mid.
assert(Site:reached Qz1d.entry_call start Qz996.fresh_tx_call en)
by(eapply reached_child;[exact At|apply seq_left_run]).
destruct(ordinary_fresh_receipt_guards start en m lower bs pl rows n bo arr ws M B U P Te Site Fresh (proj2 Inv ws eq_refl) Rows)as(Old & Gap).
destruct(fresh_transaction_catalog_with_journal start en m false lower bo arr pl rows n bs ws
M B U P At Fresh Tm (proj2 Inv ws eq_refl) Low)as(ts & log & buf & dir & floor & J & _ & _ & Fl & Buf & Al & Size & G & Cat & _).
pose proof(guarded_fresh_decoded start first (lower+1) bo arr pl rows n bs ws M B Up Spair Seed Body en m decoded ts log buf Ip At Earlier Name Fresh G)as Region.
destruct(ordinary_admission_route_layout input ctxt s0 k m p lower D U P Mid Time Path)as(alloc & key & Head & Heap & Sender & Lift).
destruct(ordinary_sender_allocation_layout start first m alloc lower bs pl rows n bo arr cells ts log buf ws dir floor
M B U P Mid Head ltac:(pose proof Tm;lia) Mf Output Im Fl Buf Size G Cat Bo(eq_trans Old Word) Gap)as(Ga & Ca & Words & La).
destruct(Lift bs pl rows n bo arr ts log buf ws dir floor _ Sponge ltac:(lia)
(La _ (layout_add_gap m bs pl rows n bo arr ts log buf _
(include_receipt_layout m bs pl rows n bo arr ts log buf _ (decoded_account_layout m bs pl rows n bo arr ts log buf decoded Region) ltac:(pose proof(proj1 Im)as(_ & _ & _ & _ & _ & _ & _ & Span & _);lia) (Gap ts log buf G))
(fresh_tables_avoid_gap start en m lower bs pl rows n bo arr ws M B U P Te Site Fresh (proj2 Inv ws eq_refl) EnvRows ltac:(lia) BoArr ts log buf G)
KeyLo KeyBo)) Ca)as(Fit & Q & L & C & RecoverWords).
destruct(ordinary_admission_storage input ctxt s0 k first en m p lower bs pl rows n bo arr cells ts log buf ws dir floor
D U P Mid Time Path Mf Output Im Fl Buf Size G Cat Sponge Bo (eq_trans Old Word) Gap Site Fresh)
as(other & storage & Sender2 & _ & Qsmall & Lsmall & _ & Sl & Rt & Order).
unfold has_word in Sender,Sender2;rewrite Sender in Sender2;injection Sender2 as <-.
pose proof(cut_path_reaches _ _ _ _ _ Path)as R;pose proof(reached_trans _ _ _ _ _ _ Seen R)as FromPre.
pose proof(path_code _ _ (proj1 M) _ _ At)as Code.
destruct(guarded_decoder_origin start first (lower+1) bo arr pl rows n bs ws M B Up Spair Seed Body en At Earlier Ip)
as(obj & recip & Dlo & (Obj & _) & _).
unfold has_word in Name,Obj;rewrite Name in Obj;injection Obj as <-.
destruct(fresh_call_block_frame start en m lower M B Site U P Te Fresh)as(top & Htop & Tsm & _ & _ & _ & FreshWords).
pose proof G as(h & _ & _ & H & _ & _ & _ & Th & _ & Gt & _);rewrite Tsm in Gt;injection Gt as ->.
pose proof Ga as(ah & _ & _ & Ha & _ & _ & _ & AF & _).
unfold heap_ptr_at in Heap,Ha;rewrite Heap in Ha;injection Ha as <-.
destruct Inv as((oh & sk & block & ref & _ & _ & _ & _ & (Ob & _) & _) & _).
exists key,ts,log,buf,dir,floor;do 8(split;[assumption|]).
split;[rewrite(proj2(reached_keeps_key _ _ (proj1 block_output_name_checked) _ _ _ _ Code
(eq_refl:keeps_key(strlit "bo")outside_block_callers tx_body=true) FromPre));exact Ob|].
split;[rewrite(proj2(reached_keeps_key _ _ (proj2(proj1 journal_globals_fixed)) _ _ _ _ Code
(eq_refl:keeps_key(strlit "journal")after_init_name tx_body=true) FromPre));exact J|].
split;[exact Qsmall|split;[exact Lsmall|split;[exact Htop|split]]].
- intros a Lo Side Hi;rewrite(RecoverWords a Lo ltac:(lia)),(Words h a H Side ltac:(lia)).
apply FreshWords;unfold sourceBase;change(2701132496<=w2n bs)in Sponge;lia.
- exists storage;exact(conj Order(conj Sl Rt)).
Qed.
End Qz2dcb.

Module Qz2dcc.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz19a3 Qz2d62 Qz2d64 Qz2d65 Qz2d53 Qz19ac Qz2210 Qz19a9 Qz184d Qz19b Qz220a Qz1819 Qz2d3f Qz2d2f Qz2d44 Qz1870 Qz19a4 Qz996 Qz2ce9 Qz7e Qz19d Qz1d Qz1 Qz5 Qz3 Qz1e18 Qz17 Qz2ff Qz1a3 Qz22 Qz437 Qz751 Qz1820 Qz191 Qz17dc Qzfd7 Qz9ec Qzdf9 Qz67b Qz156a Qz750 Qzfdc Qz220d Qz31f Qz4b Qz162 Qz1565 Qz1a2 Qz60f Qz436 Qzd8a Qz1c7 Qz2209 Qz2d61 Qzced Qzd57 Qzd6a.
Import Qz31c Qz198c Qz220f Qz34f Qz99b Qz29d Qz46b Qz1879.
Import Qz2d05 Qz1822 Qz9fd Qz1736 Qz1444 Qz184f.
Import List.
Import words alignment.
Import lemmas.
Import Qz1736 Qz1545 Qz1543 Qz14e9 Qz14be Qz14f2 Qze63 Qzd19 Qzd0d Qz9e3 Qz436 Qz22.
Import Qz17fc Qz1815 Qz1816 Qz1012 Qz1801 Qz14ea Qz5ea Qz437 Qz1817 Qz1818 Qzde7 Qzdf8.
Import Qz1819 Qz51.
Import Qz1737 Qzbe7 Qz181f Qz181a Qz1820 Qz191 Qz3ad Qz5f Qz13e7 Qz1557 Qz63 ProtectedGlobal Qz2a5 Qz1741 Qz516.
Import Qz1824 Qzbe9 Qz181e Qz16cc Qzbe8 Qz1094 Qz1823 Qz65 Qz4c Qzc7e Qz17f7 Qz17dc Qz34f.
Import Qz1825 Qz1826 Qz173f Qz184d Qzd24 Qzd55.
Import Qz1874 Qz1875 Qz186c Qz1870 Qzb38 Qz2c8 Qz19c.
Import Qz1879 Qz2d3d Qz2d3c Qz198c.
Import Qz2cff Qz1873 Qzfd7 Qz2f5 Qzd59 Qz99a Qz2d2f Qz2d2c.
Import Qz1e18.
Import Qz2d3e.
Import Qz19a3 Qz3a6 Qz19a4 Qz184f Qz17fb Qz14f7 Qz1565 Qz2ff Qz1a3 Qz60f Qz1a2 Qzc7a Qz1c7 Qz173d Qz173e.
Import Qz19a5 Qzce4 Qzd5e Qzcdb Qz184e Qzc2f Qz1822 Qz19b Qz1596.
Import Qz19a6 Qz10dc Qz19a7 Qzd6e Qzcff Qz996 Qz173c Qzd20 Qz17e3 Qz511 Qz4be Qz112e Qz9b4 Qz1740 Qz248 Qz31c Qz8c Qz684 Qza01.
Import Qz1561 Qz154e Qz1551 Qzd6b Qzd77 Qz9fd Qz993 Qz994 Qzd66 Qzd64 Qzd63 Qzc30 Qz6b0 Qz6b5 Qz9ec Qzdb Qz1 Qz50 Qz183 Qz5 Qz3 Qz7e Qz19d Qz17 Qz1d Qz162 Qz66d Qz67b.
Import Qz1577 Qz9b7 Qzcfa Qz2a0 Qz6b3 Qz992 Qz6b1 Qzd76 Qz1444 Qzd65 Qzd75 Qzd82 Qz889 Qz39b Qz1562 Qz1560 Qzd6a Qzd60 Qz9f7 Qzc2d Qz4b Qz46.
Import Qzd62.
Import panSem.
Import Qzd6a Qzd63 Qzd64 Qzd66 Qz9fd Qzd6c Qz889 Qzc30 Qz6b5 Qz162 Qz9fa Qz9f7 Qz67b Qzd60 Qz972 Qz973 Qzd54 Qzd5c Qzefd Qz17 Qzdb Qz6b0 Qz22 Qz2ff Qz19b Qz7f Qz4b.
Import Qz9ff.
Import Qza15.
Import Qz60f Qzb33 Qz46 Qzb34 Qzb1e.
Import Qz5 Qz3 Qz7e Qz19d Qz191 Qz5f9 Qz2f5 Qz5da Qz5fa Qz5f8 Qz634 Qz630 Qz5f5 Qz3a5 Qz4b8 Qz1 Qz40a Qz5d9 Qz5db ProtectedGlobal Qz6b7 Qz5f6 Qz2f4.
Import Parameters.
Import Qz99a Qz99b Qz99c Qz46c Qz5f2 Qz9b3 Qz8c Qz1a2 Qz7 Qz51 Qz7f Qz17.
Import Qz1a3 Qz516 Qz46b Qz9b4 Qz9bf Qz9c8 Qz4da Qz4d9 Qz4bf Qz4be Qz1d Qz19b Qz162 Qz4b Qz31f Qz316.
Import SourceSemantics.
Import Qz22 Qz43a Qz9cc Qz6b5 Qz6af Qz6b1 Qz6b0 Qz183 Qz655 Qz1d Qz973.
Import Qz9b5 Qz9c3 Qz681.
Import Qz9c4.
Import Qz437 Qzdb Qz1 Qz63 Qz7f Qz46 Qz9e6 Qz9e5.
Import Qz9ed Qz9e4 Qz46b Qz99b Qz9e2 Qz46c Qz792 Qza00 Qz384 Qz9a8 Qz431 Qz2ff Qz1a2 Qz194 Qz51.
Import Qza09 Qza0a Qza0b Qza02.
Import Qzb18 Qzb19.
Import Qzb35 Qzb1a.
Import Qzb36 Qzb37 Qzb51 Qzb93 Qzbd0 Qzb52 Qzb90 Qzb8f Qz7fa Qza14 Qz436.
Import Qzbd1 Qzbd4.
Import Qz31c Qzc6d Qzc76 Qzc77.
Import Qzc78 Qzca2 Qzca3 Qzc98 Qz2a0.
Import Qzca4 Qzcaa Qzca8 Qzcab Qz5ea Qz8c.
Import Qzcce Qzccf Qzc9a Qzc86 Qzc83 Qz248 Qz2c8 Qz511 Qz516 Qzc6c Qz5f Qz2f5.
Import Qzcd0 Qz1c7 Qza01.
Import Qzcd3 Qzcd2 Qz29d Qzcd6 Qzcdb.
Import Qzcdc Qzd24 Qzd25 Qzd26 Qzd27 Qzd28.
Import Qzd4a Qzd48 Qzd46 Qzd4b.
Import Qzd5c Qzd5d Qzce4 Qzce6 Qzce5 Qz50.
Import Qzc2f.
Import Qzd5e Qzced Qzcda Qzd5f Qzd54 Qzd57.
Import Qzd61.
Import Qzd63 Qzc30 Qz9fd Qz9ec Qzd6c Qz67d Qz9fc Qz67b Qz66d Qz4b.
Import alignment.
Import Qz1736 Qz1dd8 Qz973 Qzd6c Qzd6a.
Import Qz2d3f Qz19a9 Qz2d63 Qz19a4 Qz184e Qz184f.
Import Qz1879 Qz186e Qzc2c Qz186d Qz186f Qz2f9 Qzd95 Qz9ff.
Import extra.
Import Qz187e Qz1888 Qz1871 Qz464 Qzc9f Qz12dd Qz100d Qz16a0 Qz65a Qz659 Qz109f Qz196 Qz29d.
Import Qz1889 Qz751.
Import Qz188a Qz146f.
Import Qz188d Qzfd7 Qz99b Qz46b Qz1569 Qz184b.
Import Qz2ce9 Qz2cfd Qz2cff Qz1873 Qz2f5 Qzd59 Qz99a Qz1820 Qz1878.
Import Qz2cf5 Qz21fc Qz1830 Qzd2f Qz156a Qzced Qz220b.
Import Qzb38.
Import Qz1 Qz437 Qz22 Qz431 Qz93e Qz31c Qzce6 Qz1c7 Qzd22 Qzd20 Qz173b Qz173c Qzd55 Qzdb Qz4b Qza01 Qz2f4.
Import Qz3a6 Qz50 Qz14f6 Qz173d Qz1472.
Import Qz173e Qzd6e Qz191 Qz249 Qz19b Qzd95 Qz684 Qz63 Qz242 Qz195 Qz3a5 Qz5f5.
Import Qz1564 Qz154e Qzd6a Qzd62 Qz1d Qz5 Qz3 Qz7e Qz19d Qz17 Qz2ff Qz1a3 Qz9ff Qz60 Qz162.

Import Qz2d00 Qz173f.
Import Qz1a2 Qz1565 Qz14f7 Qz996 Qz2a0 Qz8c Qz9b4 Qz60f.
Import Qz2d3f Qz1e18.
Import Qz2d64 Qz2d0a Qz2d09.
Import Qz2d66 Qz2d54 Qz2dcb.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Example price_before_environment: first_before(binding_name "price")environment_mark(transaction_after_fresh false)=Some admission_binding.
Proof. vm_compute;reflexivity. Qed.

(* Guarded beneficiary environment and allocation without the current transaction's return. *)
Theorem guarded_beneficiary_environment_reach input ctxt s0 k first en m e lower bs pl rows n bo arr ws:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let guard:=guarded_transaction_state first bo arr pl rows n bs ws in
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
(forall init,reached Qz1d.entry_call start (Seq tx_loop tx_loop_tail)init ->guard init) ->
(forall x z r,reached Qz1d.entry_call start tx_body x ->evaluate(tx_body,x)=(Some(panSem.Return r),z) ->
lower+1<=clock z ->guard x ->guard z) ->
(forall iter,lower<=clock iter ->reached Qz1d.entry_call start tx_iteration iter ->iteration_input_bounded iter) ->
reached Qz1d.entry_call start tx_body en ->
evaluate(Qz996.fresh_tx_call,en)=(None,m) ->
caller_path environment_mark environment_allocation e(transaction_after_fresh false)m ->
lower<=clock e ->
mapped first ->encoded_descriptor_seed start first bo arr ->w2n ws+8<=w2n bs ->w2n sponge_frontier<=w2n bs ->
88<=w2n bs ->w2n bs+80<=w2n(block_key_address bs) ->w2n(block_key_address bs)+52<=w2n bo ->w2n bo<=w2n arr ->
block_environment_rows en bs bo ->block_environment_rows e bs bo /\environment_table_interval e bs arr /\
exists be he,let a:=(be+n2w 32)%w in
memory e a=memory en a /\
w2n sponge_frontier<=w2n a /\w2n a+8<=w2n he /\heap_ptr_at e he /\w2n he<=w2n heap_limit /\
forall q t,reached tx_body en q t ->FLOOKUP(globals t)(strlit "be")=Some(ValWord be) /\
FLOOKUP(globals t)(strlit "bo")=Some(ValWord bo) /\beneficiary_position t bs bo.
Proof.
intros D start guard U P Init Prior Input At Fresh Path Time Mf Seed Low Sponge BaseBs KeyLo KeyHi Arr Rows.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(declaration_base _ _ _ D)as B.
assert(Te:lower<=clock en)by(pose proof(path_clock_bound _ _ _ _ (cut_path_reaches _ _ _ _ _ Path));pose proof(evaluate_clock _ _ _ _ Fresh);lia).
destruct(raised_transaction_cut _ _ _ U P)as(Up & Spair).
assert(Earlier:lower+1<=clock en)by(pose proof(fresh_call_strict_clock _ _ Fresh);pose proof(path_clock_bound _ _ _ _ (cut_path_reaches _ _ _ _ _ Path));lia).
assert(Ip:forall iter,lower+1<=clock iter ->reached Qz1d.entry_call start tx_iteration iter ->iteration_input_bounded iter)
by(intros iter T R;exact(Input iter ltac:(lia) R)).
destruct(guarded_decoder_origin start first (lower+1) bo arr pl rows n bs ws M B Up Spair Init Prior en At Earlier Ip)
as(decoded & recipient & Dec & (Named & Rc & Rng & RF & hp & fp & sp & Ap & _ & Room) & Al & KR).
destruct(split_caller_path (binding_name "price") environment_mark _ _ _ _ _ Path price_before_environment)as(p & Head & Tail).
pose proof(path_clock_bound _ _ _ _ (cut_path_reaches _ _ _ _ _ Tail))as Tp.
destruct(guarded_price_gap_layout_reach input ctxt s0 k first en m p lower bs pl rows n bo arr ws decoded
D U P Init Prior Input At Named Fresh Head ltac:(lia) Mf Seed Low Sponge ltac:(lia) ltac:(lia) Rows ltac:(lia) ltac:(lia) Arr)
as(key & ts & log & buf & dir & floor & Sender & Fit & Q & Fl & Buf & Size & L & C & BoP & J & Qs & Ls & Hts & PriceWords & storage & Above & Empty).
assert(ToM:reached tx_body en(transaction_after_fresh false)m)by(eapply reached_child;[apply reached_root|apply seq_right_run;exact Fresh]).
pose proof(reached_trans _ _ _ _ _ _ ToM(cut_path_reaches _ _ _ _ _ Head))as ToP.
pose proof(reached_trans _ _ _ _ _ _ ToP(cut_path_reaches _ _ _ _ _ Tail))as ToE.
pose proof(reached_trans _ _ _ _ _ _ At ToP)as Rp.
destruct ProofBatch0116.Qz2ce9.admission_after_output as(Closed & Allowed & Bad).
destruct(reached_cut _ _ _ Closed _ _ _ _ (proj1 M) Allowed Bad Rp)as(cmd & out & Marked & Ro & Site).
pose proof(reached_selected alloc_output_mark _ _ _ _ (proj1 M) Ro Marked)as I;destruct block_output_dominates_messages as(_ & _ & _ & Only & _).
rewrite Only in I;destruct I as[<-|[]].
destruct(entry_beneficiary_geometry input ctxt s0 k lower en D U P At Te)
as(be & actual & ben & Word0 & BenLo & BenHi & BeEnd & Loc).
set(a:=(be+n2w 32)%w)in *.
destruct(Loc _ _ ToP)as(BeP & Bo0 & Lbs & Lsk & Lj).
rewrite BoP in Bo0;injection Bo0 as <-.
pose proof (proj1 L)as(h & old & fresh & Ptr & Align & Cap & BsTop & TxTop & BsName & TsName & _).
destruct(output_storage_key_binding input ctxt s0 k out admission_binding p D Ro Site)as(owner & Owner & Sk).
rewrite BsName in Owner;injection Owner as <-.
pose proof(Lbs bs BsName)as BsA;pose proof(Lsk _ Sk)as KeyA;pose proof(Lj _ J)as LogA.
set(reg:=sender_regions(fun b len=>receipt_decoded_regions bs pl rows n bo arr ts log buf decoded b len \/environment_gap bs bo b len)key).
assert(High:forall b len,reg b len ->w2n bs<=w2n b).
{ intros b len [[[[[_ H]|[-> _]]|[-> _]]|[-> _]]|[-> _]];lia. }
assert(Own:w2n bs<=w2n(block_key_address bs) ->reg(block_key_address bs)64).
{ intro H;left;left;left;left;split;[apply Qzdf9.active_key_region|exact H]. }
destruct(price_environment_gap_regions input ctxt s0 k out p e lower bs pl rows n bo arr ts log buf ws dir floor key storage reg
D U P Ro Site Tail ltac:(lia) BoP J Sponge ltac:(lia) Arr ltac:(lia) Fl ltac:(lia) Low Size Fit Sender High Own Q L Qs Ls C Above Empty)
as(Le & Frame).
assert(Covers:reg(block_key_address bs)(w2n bo-w2n(block_key_address bs)))by(left;right;split;reflexivity).
assert(Inside:contained_word(block_key_address bs)(w2n bo-w2n(block_key_address bs))a)by(unfold contained_word;lia).
pose proof(Frame _ _ a Covers Inside ltac:(lia) (or_intror LogA) ltac:(lia))as Ke.
assert(BeforeOutput:w2n a<w2n bo+88)by lia.
pose proof(PriceWords a ltac:(lia) (or_introl BeforeOutput) ltac:(lia))as Kp.
pose proof(proj1 Le)as(he & _ & _ & He & _ & HeCap & _ & TsEnd & _).
split.
- intros h0 xs Bind Ready r In b0 len c size Owned Seg.
exact(mark_block_rows e bs pl rows n bo arr ts log buf reg Le h0 xs Bind Ready r In b0 len c size (or_introl(or_intror Owned)) Seg).
- split.
{ refine(layout_environment_interval e bs pl rows n bo arr ts log buf reg Le Covers _ ltac:(lia) Arr).
left;left;right;split;reflexivity. }
exists be,he;fold a.
repeat first [split;[assumption|]|split;[lia|]|split;[exact(eq_trans Ke Kp)|]].
intros q t R;destruct(Loc q t R)as(X & Y & _ & _ & Journal).
split;[exact X|split;[exact Y|]];intros env Name;rewrite X in Name;injection Name as <-.
exact(conj BeEnd(conj KeyA Journal)).
Qed.
End Qz2dcc.

Module Qz2dcd.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz1596 Qz14f7 Qzd5c Qzd46 Qz1d Qzce4 Qzcdb Qz19b Qzce6 Qz1113 Qz9bc Qz9be Qzd05 Qzced Qzcef Qz99a Qz2f5 Qz17 Qz22 Qz19d Qz7e Qz5 Qz3 Qz2ff Qz1a3 Qz1 Qz437 Qz60f Qz436 Qz9ec Qzd57 Qzdb.
Import Qz112e Qz1306 Qz12ec Qzea6.
Import Qz50.
Import Qz248.
Import Qz191.
Import lemmas.
Import extra.
Import asm.
Import panLang.
Import Parameters SourceSemantics.
Import Qz516 Qz19a6 Qz220c Qz1876 Qz511 Qz2f5 Qzc7f Qz10dc Qz1c7 Qz4be Qz1d Qz17 Qz5 Qz3 Qz7e Qz31c Qz60f Qz2ff Qzfd7 Qz1a3 Qz51 Qz19b.
Import alignment.
Import Qzce4 Qzce6 Qzce5 Qz1877 Qz52.
Import Qz5 Qz3 Qz7e Qz19d Qz191 Qz5f9 Qz2f5 Qz5da Qz5fa Qz5f8 Qz634 Qz630 Qz5f5 Qz3a5 Qz4b8 Qz1 Qz40a Qz5d9 Qz5db ProtectedGlobal Qz6b7 Qz5f6 Qz2f4.
Import Parameters.
Import Qz99a Qz99b Qz99c Qz46c Qz5f2 Qz9b3 Qz8c Qz1a2 Qz7 Qz51 Qz7f Qz17.
Import Qz1a3 Qz516 Qz46b Qz9b4 Qz9bf Qz9c8 Qz4da Qz4d9 Qz4bf Qz4be Qz1d Qz19b Qz162 Qz4b Qz31f Qz316.
Import SourceSemantics.
Import Qz22 Qz43a Qz9cc Qz6b5 Qz6af Qz6b1 Qz6b0 Qz183 Qz655 Qz1d Qz973.
Import Qz9b5 Qz9c3 Qz681.
Import Qz9c4.
Import Qz437 Qzdb Qz1 Qz63 Qz7f Qz46 Qz9e6 Qz436 Qz9e5.
Import Qz9ed Qz9e4 Qz46b Qz99b Qz9e2 Qz46c Qz792 Qza00 Qz384 Qz9a8 Qz431 Qz2ff Qz1a2 Qz194 Qz51.
Import Qz2a0 Qzc98 Qz4be Qzc95.
Import Qzcd2 Qzcdb Qza01.
Import words alignment.
Import Qz1736 Qz1562 Qz1545 Qz1543 Qz14e9 Qz14be Qz14f2 Qze63 Qzd19 Qzd0d Qz9e3 Qz436 Qzc2d Qzc30 Qzd66 Qz1444 Qz6b3 Qzd63 Qz889 Qz6b0 Qzd64 Qz6b5 Qzd60 Qz9fd Qz67b Qz9ec Qz183 Qz9b7 Qz39b.
Import Qz17fc Qz1815 Qz1816 Qz1012 Qz1801 Qz14ea Qz5ea Qz1817 Qz1818 Qzde7 Qzdf8 Qz66d.

Import Qz1737 Qzbe7 Qz181f Qz181a Qz3ad Qz13e7 Qz1557 ProtectedGlobal Qz2a5 Qz1741 Qz516.
Import Qz1824 Qzbe9 Qz181e Qz16cc Qzbe8 Qz1094 Qz1823 Qz1822 Qz65 Qz4c Qzc7e Qz17f7 Qz17dc Qz34f.
Import Qz1825 Qz1826 Qz184d Qzd24.
Import Qz1874 Qz1875 Qz186c Qz1870 Qz19c.
Import Qz1879 Qz186e Qzc2c Qz186d Qz186f Qz2f9.
Import Qz187e Qz1888 Qz1871 Qz464 Qzc9f Qz12dd Qz100d Qz16a0 Qz65a Qz659 Qz109f Qz196.
Import Qz1889 Qz751.
Import Qz188a Qz146f.
Import Qz188d Qz1569.
Import Qz2ce9 Qz2cfd Qz2cff Qz1873 Qzd59 Qz99a Qz1820 Qz1878.
Import Qz2d00 Qz2d01 Qz156a Qzced.
Import Qz2d02 Qz1740 Qz1991 Qz1837 Qzd5e Qzcdb Qz184e.
Import Qz189b Qz1853 Qz1866 Qz1867 Qz185d.
Import Qz188e Qz1883 Qz1819 Qzb38 Qz2d03.
Import Qz189a.
Import Qz2d44 Qz19a3 Qz2d2f Qz2d3b Qz198c Qz2204 Qz2d41.
Import Qz19a8 Qz2d56 Qz2d58 Qz2d57 Qz184b.
Import Qz1e18 Qz18b8 Qz2d59.
Import Qz2d68 Qz19a6 Qz112e Qz10dc.
Import Qz1fea.
Import Qz2d5f Qz2d61.
Import Qzc93 Qz10 Qzc Qz51 Qzfd7 Qz5f Qz62f Qz5da Qz29d Qz46 Qz99b.
Import Qz19aa Qzc7f Qzc79 Qz6e2 Qzf Qz2f5.
Import Qzc7a Qzc7c Qz4be Qz46c.
Import Qz248 Qz46b Qz2775 Qz181c Qz181b Qz2c8 Qz31f.
Import Qz1d Qz7e Qz5 Qz3 Qz1 Qz17 Qz2ff Qz1a3 Qz437 Qz22 Qz431 Qz19d Qz60f Qz93e Qz31c Qzce6 Qz1c7 Qzd22 Qzd20 Qz14f7 Qz173b Qz173c Qzd55 Qzdb Qz162 Qz4b Qza01 Qz2f4.
Import Qz3a6 Qz50 Qz14f6 Qz173d Qz1472.
Import Qz173e Qzd6e Qzd6a Qzd62 Qz154e Qz249 Qzd95 Qz684 Qz63 Qz242 Qz195 Qz3a5 Qz2a0 Qz9ff Qz5f5.
Import Qz173f Qz1565 Qz996 Qz19b Qz191 Qz4da Qz1a2.

Import Qzc7f Qz19a6.
Import Qz2d6b Qz2d6c Qzce4 Qz2776.


Open Scope N_scope.

(* timed_beacon_system_at_invoke also exporting that the system entry state shares globals and memory with b. *)
Theorem timed_beacon_system_at_invoke2 input ctxt s0 k(sc:state 64 HostMemory.HostMemory)lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
reached Qz1d.entry_call start invoke_message sc ->lower<=clock sc ->
exists b sys bo arr pl rows n bs cell,reached Qz1d.entry_call start beacon_call_site b /\lower<=clock b /\
reached beacon_call_site b(function_body guestFn_process_unchecked_system_transaction)sys /\lower<=clock sys /\
globals sys=globals b /\memory sys=memory b /\
FLOOKUP(globals b)(strlit "ws")=Some(ValWord cell) /\has_word b(strlit "pl")pl /\
w2n sponge_frontier<=w2n cell /\w2n cell+8<=w2n bs /\prior_withdrawal_catalog b bo arr pl rows n bs cell.
Proof.
intros D start U P Site Time.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(declaration_base _ _ _ D)as B.
destruct(invoke_site_origin start sc M Site)as(en & mid & Ren & Fresh & Path).
pose proof(path_clock_bound _ _ _ _ (cut_path_reaches _ _ _ _ _ Path))as Tm.
pose proof(evaluate_clock _ _ _ _ Fresh)as Te.
destruct(reached_transaction_history_path start en M Ren)as(init & head & ordinal & ls0 & val & last & Seen & ToEn & _).
pose proof(path_clock_bound _ _ _ _ ToEn)as Ti.
destruct(before_loop_system_returns input ctxt s0 k init lower(n2w 0)0 D M B U P Seen ltac:(lia) ltac:(lia))
as(b & bret & h & hret & Rb & _ & Beacon & _ & _ & Ch & Hist & Ci & _).
pose proof(evaluate_clock _ _ _ _ Hist)as Th.
destruct beacon_call_shape as(S & A).
pose proof Beacon as Run;rewrite A in Run.
destruct(ordinary_call_exit _ _ _ _ _ Run Logic.I)as(vs & pc & ls & rt & rv & mid0 & Args & Look & Body & _ & ->).
assert(Fn:FLOOKUP guest_table(strlit "process_unchecked_system_transaction")=Some([(strlit "target",One);(strlit "data",One);(strlit "data_n",One)],(function_body guestFn_process_unchecked_system_transaction,One)))by(vm_compute;reflexivity).
pose proof(path_mapped _ _ _ _ M Rb)as Mb.
pose proof(mapped_body _ _ _ _ _ _ _ _ _ (proj1 Mb) Fn Look)as Eq;subst pc.
assert(Rsys:reached beacon_call_site b(function_body guestFn_process_unchecked_system_transaction)(set_locals ls(dec_clock b))).
{ assert(CallAt:reached beacon_call_site b beacon_call b)by(rewrite S;eapply reached_child;[apply reached_root|apply seq_left_run]).
eapply reached_child;[exact CallAt|];rewrite A;apply called_run with(rt:=rt);exists vs;split;[exact Args|split;[exact Look|exact(returned_discard_has_clock _ _ _ _ Run)]]. }
pose proof(evaluate_clock _ _ _ _ Body)as Tb.
assert(Cb:clock(set_locals(locals b)mid0)=clock mid0)by reflexivity.
pose proof(path_clock_bound _ _ _ _ Rsys)as Tsb.
destruct(timed_beacon_witness_catalog input ctxt s0 k b _ lower D Rb Rsys ltac:(lia) U P)as(bo & arr & pl & rows & n & bs & cell & Ws & Pl & Sp & Lo & Cat).
exists b,(set_locals ls(dec_clock b)),bo,arr,pl,rows,n,bs,cell;split;[exact Rb|split;[lia|split;[exact Rsys|split;[lia|split;[reflexivity|split;[reflexivity|]]]]]].
exact(conj Ws(conj Pl(conj Sp(conj Lo Cat)))).
Qed.
End Qz2dcd.

Module Qz2dce.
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
Import alignment.
Import Base.
Import finite_map alist.
Import words alignment.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Parameters SourceSemantics.
Import alist.
Import option.

Import panSem.
Import panProps.
Import list.
Import Qz2a0 Qz2210 Qz21ed Qzfd7 Qz2f5 Qz516 Qz437 Qz2212 Qz19ac Qz21f4 Qz436 Qz22 Qz31c Qz99a Qzd57 Qz220e Qz17 Qz2ff Qz60f Qz7e Qz10dc Qz1a3 Qz1d Qz6b7 Qz162 Qz1a2.
Import Qz5.
Import Qzc7f Qz19a8.
Import Qz2d62 Qz1c7.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

(* The beneficiary word across the system prefix, at the actual beacon and loop entry, replacing the global system_environment_word. *)
Definition kloop_word {F}(start:state 64 F)lower:=forall b initial be,
reached Qz1d.entry_call start first_system_site b ->reached Qz1d.entry_call start(Seq tx_loop tx_loop_tail)initial ->
lower<=clock initial ->FLOOKUP(globals b)(strlit "be")=Some(ValWord be) ->memory initial(be+n2w 32)%w=memory b(be+n2w 32)%w.

Theorem entry_beneficiary_geometry_k input ctxt s0 k lower en:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
reached Qz1d.entry_call start tx_body en ->lower<=clock en ->
exists be bo key,(returning_environment_word start lower ->kloop_word start lower ->memory en(be+n2w 32)%w=Word key) /\w2n sponge_frontier<=w2n key /\w2n key+27<=w2n bo /\
w2n(be+n2w 32)%w+8<=w2n bo /\forall q t,reached tx_body en q t ->
FLOOKUP(globals t)(strlit "be")=Some(ValWord be) /\FLOOKUP(globals t)(strlit "bo")=Some(ValWord bo) /\
(forall bs,FLOOKUP(globals t)(strlit "bs")=Some(ValWord bs) ->w2n bs+72<=w2n(be+n2w 32)%w) /\
(forall sk,FLOOKUP(globals t)sk_key=Some(ValWord sk) ->w2n sk+64<=w2n(be+n2w 32)%w) /\
(forall log,FLOOKUP(globals t)(strlit "journal")=Some(ValWord log) ->w2n log+journal_bytes<=w2n(be+n2w 32)%w).
Proof.
intros D start U Pv En Cut.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(declaration_base _ _ _ D)as Base.
destruct(reached_transaction_history_path start en M En)as(initial & head & ordinal & ls & rv & last & Init & ToEn & _).
pose proof(path_clock_bound _ _ _ _ ToEn)as Te.
destruct(systems_loop_word input ctxt s0 k initial lower D M Base U Pv Init ltac:(lia))as(b & Rb & Route & Loop).
pose proof(route_reaches _ _ _ _ _ Route)as ToInit;pose proof(path_clock_bound _ _ _ _ ToInit)as Ti.
destruct(block_entry_word start b lower M Base U Pv Rb ltac:(lia))as(before & Rbefore & ToB & BeB & Entry).
pose proof(path_clock_bound _ _ _ _ ToB)as Tb.
destruct(environment_locations_cut input ctxt s0 k lower D U Pv before Rbefore ltac:(lia))as(be & hp & Be & Hp & Room & Digit & Loc).
pose proof(proj1 Loc)as Sponge.
destruct location_keys_checked as(CSk & CJ & CBs & CNib & CWs).
assert(KeepAt:forall key allowed q t,forallb(Qz2f5.entry_ok key allowed)(functions guestAst)=true ->
keeps_key key allowed exec_call=true ->reached first_system_site b q t ->FLOOKUP(globals t)key=FLOOKUP(globals before)key).
{ intros key allowed q t Cl K R;exact(proj2(reached_keeps_key _ _ Cl _ _ _ _ (proj1(path_mapped _ _ _ _ M Rbefore)) K (reached_trans _ _ _ _ _ _ ToB R))). }
pose proof(path_mapped _ _ _ _ M Rbefore)as Mb;pose proof(path_mapped _ _ _ _ M Rb)as Mfs.
assert(KeepBe:forall q t,reached first_system_site b q t ->FLOOKUP(globals t)(strlit "be")=Some(ValWord be)).
{ intros q t R;rewrite(proj2(reached_keeps_key _ _ environment_name_checked _ _ _ _ (proj1 Mfs) (eq_refl:keeps_key(strlit "be")outside_block_callers first_system_site=true) R)),BeB;exact Be. }
destruct(Entry(be+n2w 32)%w hp Hp Room)as(Mfirst & BoB).
assert(KeepBo:forall q t,reached first_system_site b q t ->FLOOKUP(globals t)(strlit "bo")=Some(ValWord hp)).
{ intros q t R;rewrite(proj2(reached_keeps_key _ _ (proj1 block_output_name_checked) _ _ _ _ (proj1 Mfs) (eq_refl:keeps_key(strlit "bo")outside_block_callers first_system_site=true) R));exact BoB. }
assert(ToEnF:reached first_system_site b tx_body en)by exact(reached_trans _ _ _ _ _ _ ToInit ToEn).

destruct(execute_block_beneficiary_range_cut input ctxt s0 k before lower D U Pv ltac:(lia) Rbefore)
as(st & raw & env & hdr & _ & _ & _ & _ & EnvName & RawKey & Floor & KeyEnd & cap & Top & Limit & _).
rewrite Be in EnvName;injection EnvName as <-. unfold heap_ptr_at in Hp;rewrite Hp in Top;injection Top as <-.
exists be,hp,(raw+n2w 32)%w;split.
{ intros Ret KW.
destruct(reached_entry_word input ctxt s0 k en lower D M Base U Pv Ret En Cut)as(earlier & Init2 & _ & _ & Words).
assert(earlier=initial)by(exact(unique_transaction_loop_entry start earlier initial M Init2 Init));subst earlier.
(* the word, from the allocation back to the execute_block call *)
assert(Kloop:memory initial(be+n2w 32)%w=memory b(be+n2w 32)%w)
by exact(KW b initial be Rb Init ltac:(lia)(KeepBe _ _(reached_root _ _))).
assert(Kentry:memory en(be+n2w 32)%w=memory initial(be+n2w 32)%w).
{ apply(Words hp be(KeepBo _ _ ToInit)(KeepBe _ _ ToInit) Room). }

now rewrite Kentry,Kloop,Mfirst. }
split;[exact Floor|split;[lia|split;[exact Room|]]].
intros q t Rt;pose proof(reached_trans _ _ _ _ _ _ ToEnF Rt)as R.
split;[exact(KeepBe _ _ R)|split;[exact(KeepBo _ _ R)|]].
destruct Loc as(_ & _ & _ & Skey & Jr & Bslot).
split;[intros bs N|split;[intros sk N|intros log N]].
- rewrite(KeepAt _ _ _ _ CBs (eq_refl:keeps_key(strlit "bs")after_init_name exec_call=true) R)in N;exact(Bslot bs N).
- rewrite(KeepAt _ _ _ _ CSk (eq_refl:keeps_key sk_key after_init_name exec_call=true) R)in N;exact(Skey sk N).
- rewrite(KeepAt _ _ _ _ CJ (eq_refl:keeps_key(strlit "journal")after_init_name exec_call=true) R)in N;exact(Jr log N).
Qed.

Theorem entry_beneficiary_word_k input ctxt s0 k lower en:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
returning_environment_word start lower ->kloop_word start lower ->
reached Qz1d.entry_call start tx_body en ->lower<=clock en ->
exists be bo key,memory en(be+n2w 32)%w=Word key /\w2n sponge_frontier<=w2n key /\w2n key+27<=w2n bo /\
w2n(be+n2w 32)%w+8<=w2n bo /\forall q t,reached tx_body en q t ->
FLOOKUP(globals t)(strlit "be")=Some(ValWord be) /\FLOOKUP(globals t)(strlit "bo")=Some(ValWord bo) /\
(forall bs,FLOOKUP(globals t)(strlit "bs")=Some(ValWord bs) ->w2n bs+72<=w2n(be+n2w 32)%w) /\
(forall sk,FLOOKUP(globals t)sk_key=Some(ValWord sk) ->w2n sk+64<=w2n(be+n2w 32)%w) /\
(forall log,FLOOKUP(globals t)(strlit "journal")=Some(ValWord log) ->w2n log+journal_bytes<=w2n(be+n2w 32)%w).
Proof.
intros D start U P Ret KW At Cut.
destruct(entry_beneficiary_geometry_k input ctxt s0 k lower en D U P At Cut)as(be & bo & key & W & H).
exists be,bo,key;exact(conj(W Ret KW)H).
Qed.
End Qz2dce.

Module Qz2dcf.
Import Qzdb.
Import Base Classical.
Import panLang.
Import panSem panProps.
Import ffi.
Import Ast.
Import finite_map.
Import string.
Import mlstring.
Import words.
Import SourceSemantics Parameters.
Import Qzec9 Qz947 Qz2c4 Qz2f0 Qz437 Qz34e Qz2a3 Qz1c6 Qz1c5.
Import Qz13be Qz1100 Qzf Qzf43 Qz703.
Import Qz13d3 Qz121a Qz1965 Qz1b1c Qz1219 Qzef9 Qz62f Qz5f Qz13b3 Qz6d1 Qz13c1 Qz73e Qz390 Qz469 Qzedb Qz2e4 Qzeab Qz46c Qz4d.
Import Qz1b1d Qzc Qz10 Qzd8c Qzed0 Qz2f1 Qz51 Qzd8e Qz8c Qz490.
Import Qz467 Qz466 Qz45f Qz464 Qz52 Qz31c Qz461 Qz1919.
Import Qz1f5b.
Import Qz1.
Import Qz1c4a Qz2b9 Qzeed Qz4c Qz46 Qz45b Qz2b2 Qzd8a Qz100d Qz946 Qz1a3 Qz968 Qz940 Qz150.
Import Qz1c4b Qz1b80 Qz16ba Qz4b3 Qz2f5 Qz352 Qz2b7 Qz1247.
Import Qz1b24 Qz46a Qz1a2 Qz1c49 Qz1ec8.
Import Qz2da.
Import Qzf53.
Import Qzdb Qz3 Qz2cb Qze5 Qz7f Qz1b89 Qz60f Qz2ee Qz1c48 Qz1ecd Qz19d Qz7e Qz50 Qz322 Qz350 Qz5 Qz1d Qz13b2 Qz949 Qz468 Qz1ece.
Import Qz1b29 Qz1b28 Qz463 Qz4b5 Qz38f Qz4ab Qz13ae Qz13af Qz6de Qz1b2a Qze59 Qz4c6 Qz17 Qz22 Qz2ff Qz31f Qz13b7.
Import Qzd8b Qzecc Qz1c9e.
Import Qz1b33 Qz4ac.
Import Base.
Import SourceSemantics.
Import Qz1aa9 Qz3 Qz1eb6 Qz1 Qz436 Qz22 Qz1eb9 Qz1ebb Qz1ebf Qzd57 Qz17 Qz946 Qzdfe Qz944 Qz2ff Qz60f Qz945 Qz117b Qz19d Qz31f Qz7e Qz461 Qz1a3 Qz5 Qz1181 Qz1d Qz9ec Qz6b7 Qz1a2 Qz1ec3.
Import Qz1aa4 Qz1ec7 Qzdb Qze5 Qz2e4 Qzd8a Qz2ee Qz1ec8 Qz1b33 Qz1c1 Qz12c7 Qz4ac Qz1ec9 Qz9b7 Qz51.
Import Parameters.
Import extra.
Import Qz12b5 Qz1177 Qzdf8.
Import Qz1ecd Qz1b2a Qz13b7.
Import Qz1c8b Qz1ecf Qz6c9 Qz6c8 Qz6c7 Qz12c7 Qz2b7 Qz6c4 Qz6c3 Qz6c6 Qz6c2 Qz64 Qz437.

Import Qz1ed0.
Import Qz1fed Qz949 Qz948.
Import Qz945 Qz1c47 Qz1b36 Qz1b32 Qz16c4 Qz2cb Qz468 Qz16b3 Qz944 Qzfcc Qz942 Qz2f4 Qz13b2 Qz1b35 Qz60f Qz865 Qz322 Qz350 Qz4ac Qz463.
Import Qz50 Qz946.
Import Qz13ae Qz100d.
Import Qz1b6c Qz1c49 Qz1c44 Qz467 Qz13af Qz46 Qz1b33 Qzd8a Qz17.
Import Qz1b24 Qz2da Qz2b2 Qz93e Qz4c Qz9ff Qzc.
Import Qz466 Qz461 Qz51 Qz2ee Qz4e0 Qz1d Qz7e Qz19d Qz5 Qz3 Qz31f Qz1a3 Qz45b Qz45f Qz4b3 Qz1b80 Qz1b89 Qze5 Qz2f5 Qz352.
Import Qz7f Qzecc Qzdb Qz1c9d.
Import Qz1fef Qz1ff6.
Import Qz16ba.
Import list.
Import Qz1b6e Qz4b3 Qz13a5 Qz13ab Qz16ae Qz1b6f Qz1b70 Qz1b71 Qz1b72 Qz1b74 Qz1b79 Qz1b7f Qz16c4 Qz16b3 Qz1698 Qz1242 Qz1247 Qzfcc SiteEm.
Import Qz1b80 Qz1fef Qz1ff0 Qz1ff1 Qz1ff2 Qz1ff3 Qz1ff4.
Import Qz1b89.
Import Qz1c48 Qz1c4a Qz1ff7 Qz1ff5 Qz1b33 Qz1ed0 Qz13b2 Qz13af.
Import Qz1b1d.
Import Qz351 Qz1b6c Qz1197 Qzec9 Qz11a9.

Import Qz9e0 Qz9e1 Qz322 Qz9d3 Qz94f Qz2a0 Qz8c.

Import Qz45a Qz457 Qz3c Qzf01.
Import Qzf38 Qzf3a Qzf1e Qzf23 Qzf36 Qzf3f Qzf2b Qzd6c.
Import Qzf42.
Import Qz11aa Qz11a8 Qzedc.
Import Qz11ab Qz11ad.
Import Qz11af.
Import Qz11b0.

Import Qz1b26 Qz946 Qz1100.
Import Qz1c67 Qz1c68.
Import Qz1c6b.
Import Qz3 Qz5 Qz1 Qz2bf Qz2a5 Qz2b8 Qz90 Qz9df Qzd89 Qz39b Qze5 Qzd8a Qzd8d Qz2a3 Qz1c5 Qz7e Qz50.
Import Qzdef Qzd6b Qzd77 Qzde9 Qz17 Qz2f5 ProtectedGlobal Qz2b7 Qz162 Qz4b Qz1a3.
Import Qze5f Qz2d9.
Import Qz7f Qz1a8 Qz4fa Qzed3 Qz4f4 Qz4eb Qzdb Qz46.
Import Qzed4 Qzed6 Qzdff Qz1a2 Qz461 Qz31f Qzdf8 Qzdfe Qz45b Qz2ff Qz106 Qze2.
Import Qzed7 Qzed8 Qz2df Qz2b2 Qz1bf Qzed2 Qz10 Qzc Qz45f Qz51.
Import Qzede Qzedf Qzedb Qzedd.
Import Qzef8.
Import Qzf05 Qzf00.
Import Qzf08 Qzf41 Qzf40.
Import Qz1218 Qz4c Qz2da Qz352 Qzd8c Qzef9 Qz950 Qz4ab Qz2e4.
Import Qz1219 Qz13c4 Qz250 Qz1c2 Qz64.
Import Qz13c5 Qz13c7 Qz13be.
Import Qz13cd Qz13cc Qz13ce Qz13cb Qz2cd Qz13a3 Qzed0 Qz2cb Qz13cf Qz13d1.
Import Qz13d2 Qz13d3 Qz13d6 Qz13c1 Qzf43 Qz1d Qz19d Qz437 Qzf Qz22 Qz2c4 Qz5f.
Import Qz13ea Qz13eb.
Import Qz96c Qz96e Qz1b67 Qz44e Qz703 Qz1c6 Qz463 Qz1b68 Qz13b7 Qz1223 Qz62f Qz2e3 Qz251 Qz71c Qz70c Qz704 Qz850 Qz84d Qz2e2 Qz1c1 Qz2d4 Qz2c1 Qz869 Qz865 Qz70d.
Import Qz1c5a Qz2ce Qz4ea Qz1b66 Qz2db.
Import Qz1c5b Qz1c5c Qz1be7 Qz2f0 Qz1c5d Qz1c5f Qz1c60 Qz1bde Qz1c61 Qz1c64.
Import Qz1c58 Qz1bd8 Qz13ff Qz1403.
Import Qz1c66 Qz1bf5 Qz113c.
Import Qzf44 Qz31c.
Import Qz1fcc Qz190c Qz1ff8 Qz1fd5 Qz1c6a.
Import Qz1905.
Import Qz1ff9.
Import Qz1ffa Qz1fe0 Qz1fe1 Qz1f46 Qz1ffb.
Import Qz1b2a Qz60f Qz1b25 Qz1c69 Qz1c59.
Import SourceSemantics SubmissionModel NatE Challenge Observations Parameters.
Import Ast GasLimit.
Import Submission.
Import Qz1fcb Qz1fc4 Qz13bf Qz13be Qz865 Qz1100 Qz850 Qz1ed0 Qz1ecd Qz1ecf Qz1fd6 Qz1fd7 Qz463 Qz1fd8 Qz1fd4 Qz13d3 Qz1b68 Qz1fd3 Qze8 Qz81 Qz82 Qze9 Qz12f3 Qz12f6 Qz12dd Qzcdb Qz869.
Import Qz1ffc.
Import Qz1fed Qz1ffd Qz1fec.

Import Qz1c8b Qz9e0 Qz1b29 Qz1b26 Qz6c9 Qz12c7 Qz1b2a Qz1d Qz17 Qz3 Qz5 Qz7e Qz46 Qz437 Qz22 Qz1 Qzdb Qz1a3 Qz50 Qz2ee Qz4b5 Qz4c6 Qz6c2 Qz6c6 Qz6c5 Qz6c4 Qz6c0 Qz1c8a Qz1c86 Qz5e8 Qz4c8 Qz5e7 Qz31f Qz5e9 Qz4ad Qz1b25 Qz1c6a Qz13b7 Qz1c6b Qz60f Qz38f Qz2b7 Qz19d Qz6c3 Qz6c7 Qz6c8 Qz2f5 Qz352 Qz1c69 Qz1c59.
Import Qzd8a Qz51 Qz1fcd Qz190c Qz190e Qz7f Qz1c5 Qz1c2 Qz251 Qz1bf Qz250 Qz1403 Qz13d2 Qz13ce Qz2a3 Qzc Qz10 Qze5 Qz2cb Qz5f Qz90.
Import Qz1fcf Qz1fce Qz1f46.

Import Relations.
Import Qzfb1 Qz1c00 Qzf43 Qz1fce Qz60f Qz865 Qz31c Qz13c1 Qzf44 Qz1c6 Qz1c5 Qz1 Qzd8a Qz46 Qz843 Qz2c1 Qz251 Qz2cd Qz1a3 Qz2ff Qz1fd5 Qzdb Qzf Qz2c4 Qz2f0 Qz1fcf Qz2e1 Qz2ca Qz2a3.
Import Qz1ffa.
Import Qz1b66 Qz1b67 Qz463 Qz1100 Qz13bf Qz96b Qz96c Qz2e3.
Import panSem.
Import Qz83a Qz843 Qz96c Qz96b Qz13a3 Qz5f Qz6d1 Qz4ac Qzedb Qz1219 Qze5 Qz46 Qzdb Qz2cd Qz4c Qz50.
Import Qz13cf Qzef9.
Import lemmas.
Import Qz3 Qz5 Qz1 Qza Qz19 Qz17 Qz25 Qz26 Qz1b Qz7 Qz9 Qz4 Qz18.
Import asm.
Import Qz73 Qz32 Qz1f Qz20 Qz23 Qz34 Qz30 Qz72.
Import Qz8d Qz7b Qzd6 Qzcf Qzce Qzc Qz10 Qz7d.
Import Qz49 Qz63 Qz58 Qz7f Qz4c.
Import Qz4d Qz64.
Import Qzd8.
Import Qzd9.

Import Qzda.
Import Qzdb Qz46 Qz4a Qz5f Qza6 Qze4 Qz3e Qz6f.
Import alignment.


Import Qz151 Qz352.
Import Qz44a Qz44f Qz323 Qz2b7 Qz19e.
Import Qz34d.

Import Qz47a Qz1207 Qzedb Qz11f6 Qz11d3 Qzd8a Qze5f.
Import Qz1208 Qz1203 Qzef8 Qz1202 Qz1209 Qzf3a Qz454 Qz2c1 Qz1c5 Qz250.
Import Qz2be Qz455 Qzed6 Qz131 Qzdff Qzed7 Qz45f Qz3c Qz159 Qz11f8 Qz460.
Import Qz11f1.
Import Qz95e Qz485 Qz487 Qz47f Qz120b Qz324.
Import Qz489 Qz2b8 Qz2bc Qz120c.
Import Qz1acb Qz1216 Qz1ac7 Qz1ac8 Qz1211 Qz120d Qz1aca Qz1ac9 Qz1709 Qz47c Qz481.
Import Qz1197 Qz1acd.
Import Qz1ad0 Qz1ad4 Qz1ad5 Qzed4 Qz1706.

Import Qz47d.
Import Qz11a8 Qz60f.
Import Qzc Qz10 Qz3 Qz5 Qz4f3 Qz4f8 Qz7f Qz7.
Import Qz1 Qz17 Qzdb Qzda Qz152 Qze5 Qz2cd Qz94b Qz508.
Import Qz3fb Qz180 Qz4d Qz4c Qz64 Qz1b Qz3e.
Import Qz95d Qz253 Qz25a Qz49 Qz8c Qz58 Qz254.
Import Qz96d Qz259 Qz2c8 Qz52 Qz507 Qz2b0 Qz2e4 Qz19b Qz1c8 Qz63 Qz249 Qz4d0 Qz321 Qzdf2 Qz1a2.
Import Qzdf3.
Import Qzdf4 Qzd97 Qzd96 Qz19d Qz2ff Qz1a3 Qz5f Qz843 Qzd91 Qz153 Qz22 Qz46 Qz2b4 Qz4b7 Qz2b2 Qzdf1 Qz1d Qz2f0 Qz7e.
Import Qzdf5 Qzdf0.
Import Qz4aa Qzdf7 Qzdc7 Qzdbf Qz162 Qz4ab.
Import Qz2a5 Qz150 Qzef7 Qzeba Qzef9 Qzdea Qzdf8 Qzeff Qzf4f Qzf50 Qzf1e Qzefc Qzf0a Qzdc8 Qzf52 Qz2f5 ProtectedGlobal Qz9fd Qz9f7 Qz9fa Qze1d.
Import Qzf5f Qzf23 Qzf5e Qzf62 Qz2b9.
Import Qzf63 Qzd8e.
Import Qzf61 Qzf60 Qzf42.
Import Qzf66.
Import Qz50 Qz51.
Import Qzf6a Qz971 Qz473.
Import Qzf68 Qzf54 Qz255 Qz191 Qz248 Qzf65.
Import Qzf6b Qz2bf Qzf6c Qzf6e Qz31f Qz461.
Import Qzf70 Qzf88.
Import Qzf89 Qzf94.
Import Qzf97 Qzf95.
Import Qzf99.

Import Qzf9f.
Import Qz1b67 Qz113c.
Import Qz1f55 Qz1c6a Qzf43.
Import Qz1403.
Import Qz1b68 Qz1b66 Qz13cd.
Import finite_map alist.
Import Qz5 Qz3 Qz7e Qz19d Qz1.
Import Qz315.
Import Qz3e.
Import Qz316.
Import Qz324 Qz1ad.
Import Qz325 Qz319.
Import Qz326 Qz1d.
Import Qz346 Qz347 Qz348.
Import Qz349 Qz31f Qz323.
Import Qz34b Qz196 Qz2e Qz3c Qzdb.
Import Qzd7 Qze5 Qz353 Qz1a2.
Import Qz354 Qz2b9 Qz51 Qz2f0.
Import Qz17 Qz355 Qz449 Qz2b2.
Import Qz34d.
Import Qz151 Qz150 Qz2b8 Qz2b7 Qz19e.
Import Qz44b Qz44d.
Import Qz44e Qz450 Qz44f Qz44a.
Import Qz34e Qz431 Qz1a3 Qz1c6 Qz1c5 Qz2f3.
Import Qz451 Qz2ff.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Qze9 Qz1d Qz5f Qzf9 Qz230 Qz237 Qz23a Qz23e Qz23c.
Import Qz240 Qz23f Qz1c7 Qz241 Qz243 Qz233 Qz235.
Import Qz244 Qz245 Qz278 Qz279.
Import Qz27a Qz27f.
Import Qz293 Qz292 Qz294 Qz28f Qz28a.
Import Qz295 Qz296.
Import Qz28c Qz28b Qzfd Qz27c Qz1a2.
Import Qzce Qz2a4 Qz1bb Qz264 Qz277.
Import Qz1c6 Qz1c5 Qz2b5 Qz2bb Qzdb Qz7d Qzf Qz6f.
Import Qz2c0.
Import Qz2c1 Qz2cd.
Import Qz2c9 Qz2d3 Qz2e1 Qz2dc.
Import Qz2e3 Qzd2 Qzfe Qz14b Qzbc.
Import Qz462 Qz451 Qz2f2.
Import Qz463 Qz13d2.
Import Qz1c69.
Import Qz1f56.
Import Qz31f Qz19d Qz31a Qz440 Qz43e Qz6d9 Qz4c1 Qz38f Qz2f6 ProtectedGlobal Qz31d Qz4ac Qz444 Qz447 Qz351 Qz2f4.
Import Qz2b8 Qz1a3 Qz31c Qz6da Qz43b Qz441 Qz942 Qzee8.
Import Qz4b Qz63 Qz5 Qz1.
Import Qz94 Qz49 Qz4a Qz2f9 Qz356 Qz72 Qz17.
Import Qz3.
Import Qz357 Qz3c Qz95 Qz105 Qz77.
Import Qz358 Qz359 Qz7e Qz38b Qz7a Qz30f Qz303 Qz78 Qz304 Qz1d9 Qzc Qz7b.
Import Qz387 Qz8c Qz249.
Import Qzd7 Qze6 Qz3b6.
Import alist.
Import panProps.
Import Qz37f Qz386 Qz61 Qz2.
Import Qz3b7.
Import Qz3b8 Qz3b9.
Import Qz77 Qz31 Qz3ae Qz33d.

Import Qzca Qz3bc Qz75 Qz3bb.
Import Qz3bd Qz3bf Qz3be Qz3c0 Qz3c1.
Import Qz3c2.
Import Qz3c4 Qz3c5.
Import Qz3c6.
Import Qz3c7 Qz3c8 Qz37e.
Import Qz3c9 Qz3cc Qz9a.
Import Qz3ce Qz3cd Qz3cf Qz3d0 Qz342 Qz33c.
Import Qz3d1 Qz42a Qz42d Qz42e.
Import Qz42f Qz430 Qz3f7 Qz427.
Import Qz435 Qz434 Qz432.
Import Qz317 Qz318.

Import Qz346 Qz327 Qz323 Qz2f7.
Import Qz443 Qz447 Qz43c.
Import Qz1c6.
Import Qz611 Qz5ef.
Import Qz612 Qz62e Qz448.



Import Qzd8 Qz14e Qz58 Qz199.
Import Qz19a Qz122.
Import MessageFields Qz4a.
Import Qz258 Qz172.
Import Qz2a7.


Import Qz2f8.


Import Qz10dd.
Import Qz112d.
Import Qz10de.
Import Qz38f.
Import Qz1143 Qz34f.
Import Qza3 Qz3c Qz4c Qz4d.
Import Qz1a5 Qz1a9 Qz1bd Qz1a7.
Import Qz170 Qz18a Qz11.
Import Qz113a Qz1221.
Import Qz1c0.
Import Qz1c1.
Import Qz1c2 Qz1c4.
Import Qz451.



Import Qz1f56 Qz1ffe Qz457.
Import Qz11ab.
Import Qz1b68 Qz1bd7.
Import Qz1c56 Qz1bea Qz1be3 Qz1be6 Qz1be8.
Import Qz1bfd Qz1bf5 Qz113c.
Import Qz1c03.
Import Qz1c00 Qzfad.
Import Qz13ec Qz13fa Qz484 Qz481 Qz1401.
Import Qz1fff Qz1bd8 Qz1c58 Qz1c6a Qz1c69.

Import Qz2000 Qz45a Qz1be7.
Import Qz18f9 Qz18fa.
Import Qz13fd Qz18fd.
Import Qzedc Qz13fb Qz18fe Qz1901 Qz1902.

Import Qz1911 Qz1b90 Qz1793.
Import Qz1beb Qz1b91 Qz1b19 Qz13d2 Qz1b09 Qz1b08 Qz13a3 Qz1b10 Qz13d6 Qz13ce Qz1b0a.
Import Qzf00.
Import Qzf02 Qz50d Qz509 Qz718 Qz50b Qzf03 Qz50e.
Import Qz710 Qz711 Qz71a.
Import Qzf06 Qzf07.
Import Qz1bec Qzf08 Qzf2b Qz1403.
Import Qz1c68 Qz1c59 Qz62f Qz13c1.
Import Qz2002 Qz2003 Qz13ff.
Import BBJump Qz2005 Qz1402.
Import BBSwap Qz2007.
Import Qz2008 Qz2009 Qz1fce Qz190e.
Import Qz200a Qz200b.
Import Qz200c BBPc.
Import Qz200d Qz200e Qz1bbf.
Import Qz200f Qz2010 Qz2011 Qz2012 Qz1c96 Qz1414 Qz1c6b Qz1c08 Qz1c11.
Import BBCopy Qz2069.
Import Qz12dd Qz65a Qz13ac.

Import Qze00 Qz17b8 Qz466.
Import Qz195d.
Import Qz1733 Qz17b7 Qz17ba Qz17bb Qz191f Qz13e8 Qz260.
Import Qz195c Qz196c Qz196b Qz177c Qz153 Qzd7e Qzdbc Qz195f Qz196d Qz196e.
Import Qz1c27 Qz1247.
Import Qz1c2a Qz1c28 Qz1c29 Qz16dc.



Import Qz456 Qz455 Qzf3f Qzf3a Qz454 Qz25f Qz1b Qz44c Qz453 Qz2c3 Qzf40.
Import Qz1775 Qzf41.
Import Qz321 Qz34d Qz458 Qzfc.
Import Qz18a4 Qz18a9 Qzf0b.
Import Qz1969 Qz2020 Qz195b Qz12c7 Qz1912 Qz195a Qz1958 Qz1957 Qz1965.
Import Qz1964 Qz1b3a Qz202a Qz202b Qz1960 Qz1709 Qz945.
Import Qz1b3b Qz1b3f.
Import Qz195e Qz13cd Qz17b9 Qz1233.
Import Qz16b2 Qz13cc.

Import Qz202d Qz1ea0 Qz202c Qz1959 Qz347 Qz1c2b.


Import Qz1e9e Qz1ea1 Qz1c81 Qz1c80 Qz151 Qz44f Qz47f Qz487 Qz2bc Qz485 Qz120d Qzd9 Qzef9 Qz324 Qz29f Qz1197.
Import Qz96 Qz52 Qz72.
Import Qz1e9f Qz201d Qz1c51.
Import Qz1242 Qz1647 Qz5dc Qz43b Qz2f4 Qz78e Qzc77 Qz40a Qz1677 Qz3a5 Qz2b7.
Import Qz3 Qz5 Qz1 Qz2bf Qz2a5 Qz2b8 Qz90 Qz9df Qzd89 Qz39b Qz101b Qze5.
Import Qz46 Qzdb Qzd8a Qzd8d Qz251 Qz2a3 Qz1bf Qz1c5 Qz7e Qz50 Qzdef Qzd6b.
Import Qzd77 Qzde9 Qz17 Qz2f5 ProtectedGlobal Qz162 Qz4b Qz1a3 Qze5f Qzed2 Qz2df Qz2b2.
Import Qz2d9 Qzc Qz10 Qz7f Qz1a8 Qz4fa Qz45b Qzed3 Qz4f4 Qz4eb.
Import Qzed4 Qzed6 Qzdff Qz1a2 Qz461 Qz31f Qzdf8 Qzdfe Qz2ff Qz106 Qze2 Qz19d.
Import Qzed7 Qzed8 Qz45f Qz51 Qzede Qzedf Qzedb Qzedd Qz464 Qzef5 Qzef4 PlacedSites.
Import Qzfc4 Qzfc5 Qzfc6 Qz4f8 Qzf21 Qz4ac Qz64 Qz152 Qz2e4 Qzfd0 RunInvCont Qzfc7.
Import Qz944 Qzfc9 SiteEm Qzfbb Qzfba Qzfa6 Qzfac Qzf95 Qzfb8.
Import Qzfb9 Qzf9e Qzfcc Qzfd1 Qzfd2 Qzfce Qz441 Qz440 Qz444 Qzee9 Qz942 Qzfd3.
Import Qz943 HandlerFam3 Qzfd4 CoreSites2 Qzfa0 Qzfc0 Qzee1 Qzee5 Qzee4 Qz941 CoreSites3.
Import Qz100a Qz1a4 Qza4 Qz1be Qz100b Qz5f Qz63 Qz2f9 Qz100c Qz93e Qz4bf Qz100d.
Import Qzfb2 Qzfb1 Qz11f Qzfa8 Qz1a6 Qzf9c Qze4 Qzf9b Qz100e Qz1016 Qz1017 Qz1018.
Import Qz101a Qz3fe Qz3fc Qz3fa Qz7 Qzfbc Qz1015 Qz49 Qz2a0 Qz101c Qz8d9 Qz123d.
Import Qz123e Qz123f Qz1240 Qz1241 Qz1037 Qz5f5 Qz14b3 Qz5d9 Qz5da Qz316 Qz1d Qz5db.
Import Qz31a Qz5dd Qz1673 Qz166d Qz166e Qz1671 Qze75 Qz4d1 Qz1006 Qz1674 Qz6ba.
Import Qz975 Qz6ca Qz972 Qz973 Qz79b Qz123 Qzfd7 Qz29d Qz9dc Qzfd8.
Import Qzd0e Qzfda Qzfdb Qz977 Qz6c5 Qz159 Qz9de Qzd0f Qz5fa Qz436.
Import Qz46b Qz22 Qz31c Qz320 Qz99a Qz97e Qz431 Qz442 Qz6c0 Qz2f0 Qz400 Qz655.
Import Qz654 Qz5f7 Qz5ed Qz4b8 Qz4cb Qz5f8 Qz631 Qz3a4 Qz9e3 Qzd13 Qz5f9.
Import Qzfdd Qz60f Qz5d6 Qz4c1 Qz63b Qz630 Qz9b3 Qz632 Qz349 Qz5f2.
Import Qz633 Qz659 Qz3ac Qz46c Qz46a Qzd6c Qz638 Qz954 Qz6b8 Qz5f3 Qz634 Qz652.
Import Qzfed Qzfec Qzfee Qz19e Qz8c Qz5d2 Qz6a2 Qzd10 Qzaea Qzfd9.
Import Qzfeb Qzfde Qz196 Qzd7 Qza8 Qz126 Qz131 Qz197 Qz48 Qz3e Qz150 Qz3c3.
Import Qz198 Qz2b9 Qz4ab Qz4ad Qz2cb Qz352 Qz93f Qz9b0 Qzee0 Qz940 Qzee6.
Import Qzee7 Qz6d1 Qz43e Qz2f6 Qzeea Qzeeb Qzeee Qzeef Qz2b4 Qzfa3 Qzd91 Qz2a8.
Import Qz337 Qzfa4 Qzfcd Qzfef Qzff5 Qzff6 LowCells Qzff7 Qzff8 Qzffb Qzffc Qzdc8.
Import Qz843 Qzffd Qzffe Qzfff Qz4d6 Qz1000 Qz1004 Qz437 Qz4da.
Import Qz4d9 Qz1675 Qz1676 Qz1001 Qz1003 Qzd86 Qz4d5 Qz1002 Qz1672 Qz1670 Qz996.
Import Qzcda Qzd63 Qzd6a Qzd64 Qzd62 Qz9ec Qz1502 Qz684 Qzc2c Qz1569 Qz9ff Qza12.
Import Qz1568 Qz1134 Qz9b7 Qz1521 Qz14f3 Qz14d5 Qzced Qz99b Qz6b7 Qzcef Qz147d Qzd56.
Import Qz1567 Qz1557 Qzae9 Qz1471 Qz1566 Qz154e Qz1543 Qz1545 Qz14e9 Qz14e7 Qz14be Qz151c.
Import Qz14f2 Qzde3 Qz993 Qzde5 Qzcfa Qz146f Qz1544 Qze63 Qzd66 Qz67b Qzd82 Qz889.
Import Qz6b5 Qz6b0 Qzc30 Qzea7 Qzf31 Qz1560 Qz9fd Qz183 Qz66d Qz159b Qza15 Qzb33.
Import Qzb34 Qzb1e Qz191 Qz5f6 Qz99c Qz516 Qz9b4 Qz9bf Qz9c8 Qz4be Qz19b Qz43a.
Import Qz9cc Qz6af Qz6b1 Qz9b5 Qz9c3 Qz681 Qz9c4 Qz9e6 Qz9e5 Qz9ed Qz9e4.
Import Qz9e2 Qz792 Qza00 Qz384 Qz9a8 Qz194 Qza01 Qza09 Qza0a Qza0b Qza14 Qza02.
Import Qzb18 Qzb19 Qzb35 Qzb1a Qzb36 Qzb37 Qzb51 Qzb93 Qzbd0 Qzb52 Qzb90 Qzb8f.
Import Qz7fa Qzbd1 Qzbd4 Qzc6d Qzc76 Qzc78 Qzca2 Qzca3 Qzc98 Qzc6c Qzca4 Qzcaa.
Import Qzca8 Qzcab Qz5ea Qzcce Qzccf Qzc9a Qzc86 Qzc83 Qz248 Qz2c8 Qz511 Qzcd0.
Import Qz1c7 Qzcd3 Qzcd2 Qzcd6 Qzcdb Qzcdc Qzd24 Qzd25 Qzd26 Qzd27 Qzd28 Qzd4a.
Import Qzd48 Qzd46 Qzd4b Qzd5c Qzd5d Qzce4 Qzce6 Qzce5 Qzc2f Qzd5e Qzd5f Qzd54.
Import Qzd57 Qzc2d Qzd60 Qz5c4 Qz9f7 Qz66e Qz9fc Qzd65 Qzd75 Qz6b3 Qzde6 Qz43d.
Import Qz319 Qz1ad Qzd0d Qzd19 Qzd18 Qzde7 Qzea5 Qz891 Qzea6 Qz60 Qz159c Qz156a.
Import Qz159d Qze61.
Import Qz1688.
Import words alignment.
Import Qzff1 Qz167b Qz167e Qz167d Qz1689 Qz168a.
Import Qz168b Qz167f Qz1243 Qz168d Qz1690 Qz168e Qz1691.
Import Qzc97 Qz1694 Qz1680 Qz1681 Qz1682 Qz1683.
Import Qzeed Qz1679 Qz1678 Qz167a Qz4b7 Qz1684 Qz71 Qz72 Qzeba Qz62f Qz167c.
Import Qz94 Qz4a Qz356 Qz357 Qz3c Qz95 Qz105 Qz77 Qz358 Qz359.
Import Qz38b Qz7a Qz30f Qz303 Qz78 Qz304 Qz1d9 Qz7b Qz387 Qz249 Qze6.
Import Qz3b6 Qz37f Qz386 Qz4d Qz61 Qz2 Qz3b7 Qz4c Qz3b8 Qz3b9.
Import Qz1b Qz31 Qz29f Qz3bb Qz3ae Qz33d Qzca Qz3bc Qz75 Qz3bd Qz3bf.
Import Qz3be Qz3c0 Qz3c1 Qz3c2 Qz3c4 Qz3c5 Qz3c6 Qz3c7 Qz3c8 Qz37e Qz3c9 Qz3cc.
Import Qz9a Qz3ce Qz3cd Qz3cf Qz3d0 Qz342 Qz33c Qz3d1 Qz42a Qz42d Qz42e.
Import Qz42f Qz430 Qz3f7 Qz427 Qz435 Qz434 Qz432 Qz317 Qz318 Qz346 Qz327 Qz323.
Import Qz2f7 Qz443 Qz447 Qz43c Qz1c6 Qz611 Qz5ef Qz612 Qz62e Qz448.
Import Qzef1 Qz474 Qz354 Qzff0 Qzdf2 Qzff3 Qzff4 Qz1685 Qz1686 Qz9d3 Qz1005 Qz1687.
Import Qz44e Qz322 Qz34e Qz34f Qz469 Qz2c9 Qz195 Qz4d0 Qz4ba Qz2cd Qz4d2.
Import Qza6 Qz4d4 Qz4bb Qz2c7 Qz199 Qz70 Qz399 Qz3a8 Qz3a7 Qz4db Qz4dc Qz9ba.
Import Qz9be Qz9c0 Qz9bc Qz9b6 Qz9c1 Qz743 Qz315 Qz65a Qz321 Qzd87 Qzdcf.
Import Qz1695 Qz169b.
Import Qz168f Qzb30 Qzb2d Qz1692 Qz1693 Qz1698 Qz169a Qz1699 Qz4 Qz1697 Qz1244.
Import Qz5eb Qz1ce Qz8 Qz3af Qz401.
Import Qz169d Qz169c.
Import Parameters SourceSemantics.
Import option.
Import Qz13a6 Qz1245 Qz1246 Qz1247 Qzcb4 Qzcb2 Qz2fd Qzcb5 Qzcb0 Qzcb1 Qz1a0 Qz19f.
Import Qz1c8 Qz3b2 Qz40 Qz3f Qzcad Qz52 Qz13 Qzcb3 Qz0 Qz32 Qz91 Qz7c.
Import Qz2fe Qz4e8 Qzcae Qzcaf Qz35 Qz36.
Import Qz12f8 Qza20 Qza21 Qz9cc Qz5ea Qz1244 Qz99a Qz5eb Qz169c Qz169e.
Import Qz890 Qz15d Qz63a Qz63c Qz63d Qz650 Qz651 Qz64b Qz5c5 Qz161.
Import Qz186 Qz17c Qz653 Qz525 Qz5e0 Qz5c6 Qz562 Qz656 Qz657 Qz5d0 Qz658 Qz52c.
Import Qz5ce Qz65e Qz65d Qz65f Qz664 Qz665 Qz67d Qz67a Qz67e.
Import Qz15c Qz67f Qz157 Qz538 Qz15a Qz53e Qz577 Qz59c Qz560 Qz54c Qz598 Qz535.
Import Qz680 Qz69c Qz69a Qz68e Qz696 Qz69d Qz5d1 Qz685 Qz69e Qz682 Qz6ae.
Import Qz6ad Qz6b2 Qz6b4 Qz9c9 Qz9ca Qz9cb Qz9b2 Qz9cd Qza1f.
Import Qz169f Qz16a1 Qzca8.
Import Qzca7 Qzcea Qzce9 Qz16a0.
Import Qz16ac Qz16ab.
Import Qz16aa Qz31b Qz31d Qz31e Qz45 Qz16a8 LinRel Qz16a7 Qz16a2 Qz16a3 Qz16a4 LinDom.
Import Qz385 Qzd0 Qz16a9.
Import Qz16ad Qz16b1 Qz16c4 Qz16c3 Qz1698.
Import ZArith.
Import Qz124f Qz13a5 Qz16ae Qz16af Qz16b0 Qz16b5 Qz16b4 Qz16b9 Qz16bb Qz1250 Qz16b3 Qz16b7.
Import Qz945 Qz50b Qz5e5 Qz976 Qz16bf Qz16be RmdEffect ShaEffect.
Import Qz16c5.
Import Qz16d9 Qzccb Qz169c Qz169f Qz16a1 Qzca8 Qz1680.
Import Qz3ff Qz16c6 Qz16c9 Qzbe7 Qzca5 Qz16cb Qz5e2 Qz16cd Qz1012 Qz16ce Qzfdc.
Import Qz10b9 Qz16cf Qz16d0 Qz16d3 Qzcb7 Qzccc Qz16d4 Qz16d5 Qzcca Qz16d6 Qz16d7.
Import Qz16d8 Qzcb6 Qz13ac Qz13a9 Qz13aa Qz13ab Qz13a8 Qzcbe Qz16da.
Import Qz16db Qz16dc Qz16dd Qz16de Qz16df Qz16e0 Qz16e1 Qz16e3 Qz16e4 Qz16e5.
Import Qz1245 Qz1242 Qz1240 Qz1018 Qz93e Qz100d Qz101c Qzff5.
Import Qz186 Qz184 Qz9f8 Qz15e Qz181 Qz17c Qz162 Qz183 Qz17f Qz170 Qz157 Qz15c Qzdb.
Import Qz5f7 Qz5ed Qz2a5 Qz2f4 Qz2b8 Qz942.
Import Classical.

Import Qzdd6 Qz1686.

Import Qz400 Qz401.
Import Qz16f4.
Import Qz16ef Qz16ee Qz6b5.
Import Qz1704 Qz16ff Qz16f5 Qzf0a Qz3a5 Qz16f2 Qzdfe Qz6b7 Qzd57.
Import Qz1705 Qz170d Qzf1d Qz170e Qz170f Qz16f3 Qzf80 Qzf11 Qz16ea Qzf16.
Import Qz1710 Qz16f8 Qz16f7 Qz16f6 Qz16e4 Qzd62 Qzded.
Import Qz1711 Qz15f3 Qz15f2 Qz1626 Qz465 Qz161c Qz161a Qz1621 Qz15f0 Qz161f Qz1614.
Import Qz16f0.
Import Qzd6b Qzd68 Qzd64 Qzd63 Qzdea.
Import Qzf0b Qzefa.
Import Qz1714.
Import Qz15d4 Qz684 Qz6ae Qzd6c.
Import Qzddf Qz15fb Qz15fc Qz1605 Qzd59 Qz99a Qz15b9 Qz1604 Qz15c4 Qz15db.
Import Qz1717.
Import Qzf78 Qzf7a Qz1227 Qzf76.
Import Qz1719 Qz1618.
Import Qz171b.
Import Qzc30 Qze55 Qze58.
Import Qz171d.
Import Qz1718 Qz15fe Qz1617 Qze20.


Import Qz1721 Qz171f Qzd66.
Import Qz1722.
Import Qz1723 Qz171c Qz161d.
Import Qz1615 Qz1612 Qz1623.
Import Qz1727 Qz1728.
Import Qz171a Qz171e Qz679.
Import Qz172a Qzdd9 Qz164f.
Import Qz172b Qz172d Qz1418 Qzdd7.
Import Qz1720 Qzdee Qze15.
Import Qz172e Qz1729 Qz1725 Qz1724 Qz15e6.
Import Qz6b1 Qz6b0 Qz681 Qz889 Qz6b2.
Import Qz1730 Qz1715 Qz1716 Qz1713 Qz11fa.
Import Qz172f Qz1640 Qz1622 Qz1639 Qz1731 Qz1684 Qz1712 Qz260.
Import Qz1733 Qz17b7 Qz17b6 Qz1735 Qz17ba.
Import Qzdff Qze00.
Import Qzde9.
Import Qzed4 Qz4f4.
Import Qz1009.
Import Qzed3 Qz17bb.



Import Qz172.
Import Qz11 Qz11ef Qz95d Qz8f.
Import Qz11f2 Qz1a7 Qz120f Qz18a.
Import Qz613.

Import Qz1c7e.
Import Qz1210 Qz1c82 Qz2030 Qz1918.
Import SiteEm Qzfd1 Qzfce Qz441 Qzfd3 PlacedSites Qzef5 HandlerFam3 Qzef4 Qzfd4 Qzfc5 CoreSites2 Qzfa0 Qzfc0 Qzee1 Qzee5 Qzee4 Qz1be Qzfc6 Qzfc7 Qz944 Qz4bf Qzfb2 Qzfb1 Qz11f Qzfa8 Qz1a6 Qz1a8 Qz106 Qz464 Qzfba Qzfbb Qzfb8 Qzfb9 Qzf9c Qze4 Qze2 Qzf9b Qzfa6 Qz941 Qz1016 Qz1017 Qz1018 Qz101a Qz3fe Qz3fc Qz3fa Qz101b Qzfbc Qz1015 Qz1a4 Qz100b Qz100c Qzfd2 Qzfcc CoreSites3 Qz2a0 Qz100a Qz8d9 Qz123d Qz123e Qz123f Qz93e Qz943 Qz1240 Qz1242 Qz124f Qz1243 Qz1244 Qz13a5.
Import Qz16ae Qz16af Qz1245 Qz16a2 Qz16a3 Qz16a4 LinDom LinRel Qz16a7 Qz3ac Qzcb0 Qz16b0.
Import Qz202f Qz16b1.
Import Qz195c Qz2019.


Import Qz2033 Qz2034 Qz2035 Qz2036.
Import Qz201e Qz2037 Qz2038 Qz1c2b.
Import Qz2039 Qz203a Qz47e.
Import Qz2f9 Qz203b Qz203d Qz1ae6.
Import Qz203e Qz202e.
Import Qz320 Qz46b.
Import Qzf44.
Import Qzf45.
Import Qzf48 Qze5e.

Import Qz65a Qz659 Qz5f7.

Import Qz442.



Import Qz203f Qz13c6 Qzdf8 Qz1a6d.
Import Qz1e86 Qz1e87 Qz1e89 Qz1ecb Qz1e3b Qz2040.
Import Qz2043.
Import Qz2044 Qz2046 Qz201d.
Import Qz13a1 Qzf46 Qz13a2.
Import Qz2dc Qz84e.


Import Qzf39.
Import Qz60 Qz457 Qz250 Qz45a Qz47c.

Import Qz459 Qz25f Qz456.
Import Qz480 Qz45.
Import Qz481.
Import Qz482 Qz484 Qz48c.
Import Qz960.
Import Qz2047 Qz1a6f Qz961 Qz19.
Import Qz1247 Qz16f1 Qz2048 Qz94b Qz16db Qz7.
Import Qz204a.
Import Qz9ff.

Import Qz440 Qz444 Qzee9 Qz942 Qz436 Qz703.
Import Qz466 Qz1097 Qz45f Qz12c7.
Import Qz139f Qz940 Qz454.
Import Qz13a4 Qzf4a Qzf49 Qz13ac.
Import Qz453 Qz452.
Import Qzf4e.


Import Qz504 Qz502 Qz4eb.
Import Qz4f8 Qz4f2 Qz4ed Qzed9 Qzeda Qz4f3 Qz4f1 Qz4f0.
Import Qz35 Qz36.

Import Qz1e9e Qz1c51 Qz1e9f Qz1ea0 Qz100d Qz1c81 Qz100e Qz1c80 Qz101c Qz151 Qz44f Qz2be Qz47f Qz487 Qz2bc Qz485 Qz120d Qzd9 Qzed7 Qz324 Qz29f Qz1197.
Import Qzefc Qz1709 Qz1963 Qzf4b Qz1aca Qz479 Qze1d Qz9fd Qzdeb.
Import Qz1425 Qzf31.
Import Qz1217 Qz113c.
Import Qz117c Qz319 Qz43b Qz2f4 Qz434 Qz43c Qz43a Qz431.
Import Qz1ea2 Qz1ea1 Qz201a Qz206a.
Import Qz204e Qz206b.
Import Qz869.
Import Qz60f Qz94a Qz850 Qz1100 Qz865 Qz1a3 Qzf43 Qzf47 Qzf4c Qz455 Qzf4d Qzf3f Qzf3a Qz4d1 Qz516 Qz5f2 Qz349 Qz4be Qz31c Qz44b Qzd8a Qz355.
Import Qz863 Qz2f7 Qz13ad Qz13bd Qz63b Qz13b3 Qzec9 Qz947 Qz34b Qz93b Qz13b2 Qzd8c.
Import Qz1c53 Qz1b68.
Import Qzedb.
Import Qz2b3 Qz2b0 Qz29a Qz2a7.
Import Qz2b4.

Import Qz967 Qz6d1.

Import Qz1af1.
Import Qz2ad Qz963 Qz964.
Import Qz2ae Qz1af2 Qzd90 Qz72 Qz966 Qz962.


Import Qz2c2 Qz2bf Qz2bb.
Import Qz125 Qz124 Qz1c2 Qz90.
Import Qz2cc Qz2ca Qz1c5 Qz251 Qz2c9.
Import Qz2b5 Qz152.
Import Qz2cf.
Import Qz2d0.
Import Qz2d1 Qz2d2 Qz2d3 Qz2c0 Qz2c1.
Import Qz2a5 ProtectedGlobal Qz1c1 Qz2d5 Qz2d8 Qz2d4.
Import Qz2d9 Qz2da.
Import Qz2e3 Qz2de.
Import Qz2e5 Qz2ef Qz2ed Qz2ee Qz2df Qz1bf Qz51.
Import Qz2f1 Qz2f3.
Import Qz2a3 Qz322 Qz34e Qz1c8 Qz19d Qz1d.
Import Qz22.
Import Qz2f5 Qz352 Qz2b8 Qz2b7 Qz461 Qz31f Qz45b.
Import Qz463 Qz467 Qz350 Qz34f Qz462 Qz451.
Import Qz468 Qz93c Qz4ae.
Import Qzda Qz4ab Qz2b2 Qz2f0 Qz952.
Import Qz1abd Qz2af Qz2a6.
Import Qz1af4 Qz5f.
Import Qz1af3 Qz1af5 Qz1af6 Qz1ac6 Qz1aea Qz843.
Import Qz1af7 Qz1aff Qz1ade Qz968 Qz965 Qz1afd Qz1adc Qz1ada Qz39b Qz10a8.
Import Qz1b00 Qz1b02 Qz1b03.

Import Qzf1e Qzf1f Qzf22.
Import Qzf61 Qzf23.
Import Qz1218 Qz13c2 Qz13c3.
Import Qz13c9 Qz13ca Qz13c8 Qz13bf Qz13c7.
Import Qz13cb Qz2db Qz2ce Qz4ea Qz2cb.
Import Qz950 Qz1c6.
Import Qz1b08 Qz13d2 Qz13cc.
Import Qz2031 Qz4ac Qz96c Qz96b.
Import Qz34c Qz196 Qz1a2.
Import Qz34d.
Import Qz44c.
Import Qz204d Qz2032 Qz2049 Qz44d Qz13c1 Qz2c4 Qzd91.
Import Qz13be Qz2e4.
Import Qz1f55 Qz1b69 Qz1c54 Qz1b67 Qz13cd Qz2cd Qz44e Qz13a3 Qz1219 Qzef9 Qz13ce.
Import Qz206c Qz200d Qz437 Qz202c.
Import Qz206d.
Import Qzd7 Qza8 Qz63 Qz1f Qz153 Qz3e.
Import Qz18 Qz131.
Import Qz155 Qz14e Qzd8.
Import Qz156 Qz3d.


Import Qz169.
Import Qz158 Qz7b Qzf Qzc Qz10 Qz6f.
Import Qz16a Qz7e Qz16b.

Import Qz150.
Import Qz579 Qz578 Qz535.
Import Qz162 Qz5cf Qz4b Qz170 Qz17f Qz15f Qza4 Qz4c Qz4d Qz7f Qz1 Qz8c Qze5 Qz17e Qz93 Qz183 Qz67b Qzdb Qz64 Qz46 Qz15b Qz49 Qz3c Qz5 Qz3 Qz328 Qz16e9 Qz1ac1 Qz15a Qz157.
Import Qz17b Qz15e Qz644 Qz181 Qz1b Qz989.
Import Qz645 Qz519 Qz5ab Qz51b Qz16e7 Qz16e6 Qz1ab2 Qz16e8 Qz17d Qz182 Qz1ab9 Qz51c Qz159 Qz56b Qz17c Qz17 Qz15c Qz5a3 Qz59b Qz189 Qz176 Qz179 Qz554 Qz50 Qz1ac2 Qz53b Qz154 Qz16f Qz1ac0.
Import Qz1ac5 Qz1ac4 Qz5d1 Qz40a Qz1ab3 Qz161 Qz1ab6 Qz1ac3 Qz544 Qz65e Qz660 Qz2ff Qz1abc Qz1ab4 Qz1abb.
Import SourceAllocation.
Import Qz1aeb.
Import Qz1aef.
Import Qz1af0 Qz1ac5 Qz1b0e.
Import Qz657.



Import Qz4f1.
Import Qz13e8 Qzed8.

Import Qzf61.
Import Qzfae Qz13c8 Qz13bf.
Import Qz13c9 Qzed3 Qzeda Qzf20 Qzed9 Qz4f8 Qz4f4 Qzf21.
Import Qz1a8 Qz4fa.


Import Qz19b7.
Import Qz11fa.
Import Qz1b91.

Import Qz1c16.
Import Qz71.
Import Qz1c22 Qz1c19 Qz13e9 Qz2f9 Qz1853 Qz1c21 Qz1c18 Qz1b2b Qzfb8 Qz1250 Qz1c03 Qz45.
Import Qz4e9 Qz1c0a.
Import Qz1c26 Qz1793.
Import Qz1c31 Qz1c36.

Import Qzdff Qz1c35 Qz253 Qz1b92.


Import Qz1c15 Qzfc9 Qz1be Qz1569 Qz1bb9 Qzed6 Qz1a4 Qz1918 Qzf95.
Import Qz1c39.
Import Qz1c3c.


Import Qz1c3d Qze7a Qz1c3e.

Import Qz1be5.
Import Qz1d64.
Import Qz1bd6 Qz13ff Qzf30.

Import Qzf24.
Import Qz11a9 Qzedc.
Import Qz11aa.
Import Qz458 Qz9df.
Import Qz206e.
Import Qz206f Qz2070 Qz200f Qz206d.
Import Qz1bbd.
Import Qz944.
Import Qz100e Qz8cb Qz1ca4 Qz392.

Import Qz4f0 Qzd8 Qze4 Qz4ed Qz4d.
Import Qzf1e Qzf04.
Import Qz11f8 Qz11f6.
Import Qz1c32 Qz47e Qz2d7 Qz4ab Qz6de.
Import Qz1c42 Qz1140.
Import Qzf5e Qzf23.
Import Qz11d3 Qz1908 Qze5f.
Import Qz1c2d Qz1c45 Qzdc8.
Import Qzf56.
Import Qzf54 Qzf59.
Import Qzf5a.
Import Qz1afd Qz1af6 Qz1957.

Import Qz1b1c Qz1b69 Qz44b.

Import Qz1b1d Qz1b25 Qz4ac Qzee9 Qz440 Qz444 Qz117c Qz322.
Import Qz1b6b.
Import Qz1b6a Qz449 Qz2b9.

Import Qz1b24.
Import Qzef7 Qz4b7 Qz2b4 Qzeba Qz4ea Qz39b Qz64 Qz2b2 Qz950 Qzede Qzd91.

Import Qzd8e Qzf5b Qzee0 Qza8 Qz198 Qz49.

Import Qzf53.
Import Qz9b0.

Import Qz259 Qz25a Qz354 Qz355 Qz353 MessageFields.


Import Qz1c46 Qz1c4b Qz13af Qzeed Qz1b00 Qz1b8e Qz13ae.
Import Qz1c4c Qz1b33 Qz2ee Qz1b8f Qz1425.
Import Qzf68 Qz96d Qz2b0.
Import Qzd8a.

Import Qz1ab6 Qz1aec Qz1ab4 Qz1ac6 Qz1ac4 Qz16e7.
Import Qz1b14 Qz1b16 Qz13ec Qz13ea Qz1b13 Qz1b06 Qzedb Qz4eb.
Import Qz1b17 Qz1b18 Qz13ee Qz1402 Qz2df Qz2d9 Qzed0 Qz2da.
Import Qz13d4 Qz13c4 Qz1218 Qz1219.
Import Qz13cb Qz13be Qz843.

Import Qz1b0f.
Import Qz1b1a Qz13d6.
Import Qz1c3f Qz1b09 Qz1b10 Qz1b03 Qz1b0a Qz1b12.
Import Qz13a3.
Import Qz1c4d Qz1c9c.
Import Qz1c9e Qz16ba Qzecc Qz1965.




Import Qz1c3a Qz484 Qz481 Qz482 Qz483 Qz256 Qz123d Qzd95.
Import Qz1c38 Qz1f24 Qz1c37 Qz95d Qz1b.
Import Qz13cc Qzf43.
Import Qz1b90 Qz1c30.
Import Qz1c9b Qz1c99 Qz946 Qz1c41.

Import Qz1ca1 Qz1ca0 Qz1919.
Import Qz971 Qz461 Qz96b.
Import Qz2c4.
Import Qz1c52 Qz150 Qz250 Qz1ad0 Qzf0a Qz1217 Qz1af8.
Import Qz1b68 Qz1c54 Qz1208 Qz13ce Qz1b08.
Import Qz1bec Qz13cd Qz1b66 Qz1b19 Qz1403.
Import Qz1bed Qz1bd8 Qz1bd7.
Import Qz1b67 Qz1c40 Qz13d2 Qz1c4e.
Import Qz1bf6 Qz1bea Qz1be8 Qz1c6.
Import Qz1c55 Qz1b9f Qz1be6 Qzf0b Qz1a51 Qz1be3.
Import Qz1bfe Qz1bae.
Import Qz1c57 Qz1c56.
Import Qz1bff Qz1bfd Qz1c59 Qz62f.
Import Qz1c09 Qz1c08 Qz1c6b.
Import Qz1c0b Qz1bbf.
Import Qz1c12.
Import Qz1c11.
Import Qz1c72.
Import Qz1c98 Qz1c97 Qz1c96.
Import Qz1c24 Qz1c23 Qz1c17 Qz1c14 Qz100d.
Import Qz1ca3.

Import Qz455.
Import Qz1c2 Qz459 Qz45a Qz457 Qz454 Qz3c.

Import Qz45b.
Import Qz2b8 Qz19e Qz2b7 Qz44e.
Import Qz45c Qz451 Qz1c5 Qz90 Qz1bf.
Import Qz45d Qz45e.

Import Qz45f.
Import Qz460.
Import Qz46f.
Import Qz470.
Import Qz471 Qz472.
Import Qz473 Qz475.
Import Qz2cd Qz2c1.
Import Qz2d4 Qz2bf Qzd9 Qz152 Qz2ce Qz2cb Qz2e4 Qze5.
Import Qz479 Qzda.
Import Qz47b Qz47c Qz2be Qz2bc Qz44a.
Import Qz47d.
Import Qz47f.
Import Qz488 Qz352 Qz2f1.
Import Qz2a5 Qz489 Qz48a Qz2d0 Qz2d6 Qz192 Qz2cf Qz2e3 Qz2c2.


Import Qz1c9f Qz1c9a Qz1c3b Qz131 Qz2f0 Qzdf8.
Import Qz48b.
Import Qz1197 Qzef9.
Import Qz254 Qz24e Qz24b Qz24d Qz24a Qzc Qz10 Qz11 Qzce Qz7d Qzd6 Qzfd.
Import Qz255 Qz1c8.

Import Qz1ca5 Qz1c13.
Import Qz688.

Import Qz1f26 Qz1f25 Qz11a8 Qz1f27 Qz1ca6.
Import Qz1ca8 Qz1ca7 Qz1ca9.
Import Qz1caa Qz1cad Qz1cae Qz1cac Qz1cab.
Import Qz1caf.
Import Qz1f28 Qz1cb0.
Import Qz993 Qz52c.
Import Qz5c5 Qz525 Qz5ce Qz64b Qz649.
Import Qz17c Qz972 Qz4c Qz5c9 Qz5cd Qz186 Qz562.
Import Qz684 Qz3a7 Qz163 Qz5c7.
Import Qz994 Qz67d Qz66d Qz974.
Import Qz4d2 Qz9b6 Qz9b8 Qz4d1.
Import Qz67a.
Import Qz159 Qzcfd Qzae8 Qz464 Qz17e Qzae6 Qz4d0 Qz196 Qza12.
Import Qzcfe Qz9f2 Qza4.
Import Qzd0a Qzd04.
Import Qze6d Qzb06.
Import Qze6e.
Import Qzde7 Qzdf9 Qze6f.
Import Qze70.
Import Qz113c Qz351 Qz4ca.
Import Qzf17 Qzf73 Qzded Qz161.
Import Qze51.

Import Qzf80 Qze1d.
Import Qz1153 Qz1154.
Import Qz1155.
Import Qze58 Qzefa Qzefd Qzf76 Qzf81 Qzf78 Qze55.
Import Qz1158.
Import Qz1159.
Import Qz1184.
Import Qzd62.
Import Qzd6b Qzdea.
Import Qz319 Qz1ad Qz1182 Qz43d Qz1171 Qz1181 Qzd75 Qzde6 Qzd0d Qzd19.

Import Qzcec Qz9b7 Qzd18 Qz9e3 Qz942 Qz890 Qzc97 Qzaea.
Import Qz186e.
Import Qz6b3.
Import Qzd63.
Import Qza15.
Import Qz60f Qzb33 Qzb34 Qzb1e.
Import Qz5 Qz3 Qz7e Qz19d Qz191 Qz5f9 Qz5da Qz5fa Qz5f8 Qz634 Qz630 Qz5f5 Qz3a5 Qz4b8 Qz40a Qz5d9 Qz5db ProtectedGlobal Qz6b7 Qz5f6 Qz2f4.
Import Qz99a Qz99c Qz5f2 Qz9b3 Qz7 Qz17.
Import Qz1a3 Qz9b4 Qz9bf Qz9c8 Qz4da Qz4d9 Qz4bf Qz4be Qz19b Qz162 Qz4b Qz31f Qz316.
Import Qz22 Qz43a Qz9cc Qz6b5 Qz6af Qz6b1 Qz6b0 Qz183 Qz655 Qz1d Qz973.
Import Qz9b5 Qz9c3 Qz681.
Import Qz9c4.
Import Qz437 Qzdb Qz1 Qz63 Qz7f Qz46 Qz9e6 Qz9e5.
Import Qz9ed Qz9e4 Qz46b Qz99b Qz9e2 Qz46c Qz792 Qza00 Qz384 Qz9a8 Qz431 Qz2ff Qz1a2 Qz194 Qz51.
Import Qza09 Qza0a Qza0b Qza02.
Import Qzb18 Qzb19.
Import Qzb35 Qzb1a.
Import Qzb36 Qzb37 Qzb51 Qzb93 Qzbd0 Qzb52 Qzb90 Qzb8f Qz7fa Qza14 Qz436.
Import Qzbd1 Qzbd4.
Import Qz31c Qzc6d Qzc76 Qzc77.
Import Qzc78 Qzca2 Qzca3 Qzc98 Qz2a0.
Import Qzca4 Qzcaa Qzca8 Qzcab Qz5ea Qz8c.
Import Qzcce Qzccf Qzc9a Qzc86 Qzc83 Qz248 Qz2c8 Qz511 Qz516 Qzc6c Qz5f Qz2f5.
Import Qzcd0 Qz1c7 Qza01.
Import Qzcd3 Qzcd2 Qz29d Qzcd6 Qzcdb.
Import Qzcdc Qzd24 Qzd25 Qzd26 Qzd27 Qzd28.
Import Qzd4a Qzd48 Qzd46 Qzd4b.
Import Qzd5c Qzd5d Qzce4 Qzce6 Qzce5 Qz50.
Import Qz9ec Qzc2f.
Import Qzd5e Qz9fd Qzced Qzcda Qzd5f Qzd54 Qzd57.
Import Qzc2d Qz889 Qzd60 Qz5c4 Qz9f7.
Import Qzd61 Qzd64 Qzd66.
Import Qzd67 Qzd68 Qzc30 Qzd6a.
Import Qzd77.
Import Qz67b Qzd6c Qz9fa Qzd78.
Import Qzde9.
Import Ast HostMemory.
Import Qz185f Qz1176 Qzc2c Qz1181.
Import Qzf6b Qz2bf Qzf6c Qzf6e.
Import Qze1e Qze48 Qzf73 Qze55 Qzd68 Qz4ab.
Import Qzf77 Qzefa Qze49 Qz9fa.
Import Qze20 Qzf79.
Import Qze58 Qzf7a Qzf78 Qzf12 Qzf11 Qzf13.
Import Qzf80.




Import Qz1aa4.
Import Qz994.
Import Qz66e Qz9fc.
Import Qzd64 Qzd63 Qzd65 Qz993.
Import Qzd6a Qzd75.
Import Qzd82.
Import Qzded Qzd66.

Import Qzdfb.
Import Qzf0d.

Import Qzefd.
Import Qze90.
Import Qzde6 Qz1ad Qz9b7 Qzd18.
Import Qzde7.
Import Qze64 Qzdfa Qzcfa.
Import Qze91 Qzde8 Qzdfe Qzcf9 Qzce2 Qzced Qze66 Qzdf9.

Import Qzea8 Qzea9 Qzeb6.
Import Qzeb8 Qzefc Qzf0a Qz115c Qz115d Qzeff Qz114d Qzf19 Qz115e Qzf16.
Import Qz9ec Qz115b.
Import Qze93.

Import Qz116d.
Import Qz118a Qz1189 Qz118e.
Import Qz1190 Qz1191 Qz1161.
Import Qz1192 Qz115f Qz1194.
Import Qze14.
Import Qzd78 Qz1958 Qz1957 Qzc30 Qzd6b Qz889 Qz16e9 Qz9fd Qz9f7 Qz15f0.
Import Qz1162 Qz1164 Qz1163 Qz1168 Qze1d.
Import Qz1170 Qz116f Qz1153 Qz1195 Qz116a Qz1169 Qz1a51 Qz1aa5 Qz1aa6.
Import Qzf81.

Import Qz52 Qz3e Qz39b Qz15d Qz3a7 Qz5f7 Qz70.
Import Qz1c8 Qz634 Qz63a Qz5f5 Qz638 Qz60f Qz5f2.
Import Qz63c Qz63b Qz5f6.
Import Qz63d Qz650 Qz651 Qz64b Qz5c4 Qz161 Qz186 Qz17c.
Import Qz652 Qz654 Qz653.
Import Qz655 Qz525.
Import Qz5c6 Qz5c5 Qz562.
Import Qz656.
Import Qz5d0.
Import Qz658 Qz52c Qz5ce.
Import Qz65e Qz65d.
Import Qz65f Qz664.
Import Qz665 Qz67d Qz67a.
Import Qz67e Qz15c Qz66d.
Import Qz67f Qz157 Qz538 Qz15a Qz53e Qz577 Qz59c Qz560 Qz54c Qz598 Qz535.
Import Qz680 Qz681 Qz69c Qz69a Qz68e Qz696.
Import Qz69d Qz684 Qz5d1 Qz685 Qz69e.
Import Qz6af Qz183.
Import Qz6b0.
Import Qz6b1 Qz6ad Qz6ae.
Import Qz6b2 Qz6b3 Qz6b4 Qz657.
Import Qz6b5 Qz682.
Import Qz9c9 Qz9ca.
Import Qz9cb Qz248 Qz2c8 Qz9b2 Qz321.
Import Qz9cd Qz9e5 Qz99a Qz4da.
Import Qz9e6 Qzc17.
Import Qzce8 Qz9bc Qz5d6 Qz9c0.
Import Qzce9.
Import Qzcea Qz890 Qz9e3 Qzceb Qzaea.


Import Qzcec Qz1171.
Import Qz11a0 Qz1aac Qz1aad Qz1aab Qz1aaa Qz1aa7 Qz1aa8 Qz1aa9 Qzdea Qz116e Qz116c.

Import Qze92 Qzdfc Qzd0d Qzd19 Qzea3 Qz6de Qz4c6 Qz67b.
Import Qz1183 Qzd6c Qz1158 Qz1157 Qz1155 Qzf17.
Import Qz1159 Qz115a Qz1185 Qz1188.
Import Qz1aae Qz1aa3 Qz1aaf Qzf76.
Import Qz13bb.
Import Qz159 Qz79b Qz5d2 Qz3ac.
Import Qz954 Qz510 Qz195 Qz60 Qz2a0.
Import Qz9ee Qzcde Qzcdf Qzc6c.
Import Qzb06.
Import Qz1d Qzeb4.
Import Qz191 Qz50.
Import Qz1ab1 Qz1ab0 Qzeb5 Qza12 Qzae9 Qz186f Qz946.

Import Qz2a5 Qz38f Qz2a3 Qz51 Qzc Qz10.
Import Qz72 Qz977 Qz119c Qz356 Qz119b.
Import Qz43d Qz43c Qz4cb Qz3a5.
Import Qz2b7.
Import Qz319.
Import Qz31a Qz31b Qz31c Qz31d Qz31e.
Import Qz31f Qz316 Qz317 Qz318 Qz2f4.
Import Qz162 Qz5d4 Qz5d5 Qz5e0 Qz5dd Qz5df Qz5d3.
Import Qz5e2 Qz436 Qz435 Qz43a.
Import Qz74c Qz1a2 Qz40a Qz400 Qz5dc Qz5db.
Import Qz78e Qz9cc.
Import Qza02 Qz384 Qz19f.
Import Qz5da Qz5d9 Qz43b Qza0a.
Import Qz1b91 Qz1b17 Qz1b19 Qz1b92.
Import Qz1793 Qz1b90 Qz1b08 Qz1af6 Qzf0b Qzde9.
Import Qz4b Qz2f9 Qz1853 Qz1c13.
Import Qz100e Qz1c12.
Import Qz1c0a Qzf95 Qz1bb9 Qz1c0b Qz1a3 Qz45.

Import Qz2f5 Qz13d4 Qz13c4 Qz13d5 Qzf05 Qzf08 Qz250.
Import Qz1caf Qz1cb0 Qz1cad.
Import Qz1c15 Qz13d6 Qz1b10 Qz1c9a.
Import Qz390 Qz119d Qzc77 Qz1cb1.

Import Qzf31 Qzf33.
Import Qz12f8 Qz1bd5 Qz437 Qz22 Qz5ea Qz5eb Qz169f.
Import Qz1bdd Qz464 Qz4ef Qz1b Qz25a Qz1a5 Qz1be0 Qz1bdf.
Import Qz13d1 Qzed6 Qzdff Qz1be4.
Import Qz1be6 Qz1be9 Qz18fe Qz45e.
Import Qz461.
Import Qz1bea Qz1bd9.
Import Qzeda Qz4f8 Qz2b8 ProtectedGlobal.
Import Qz1bda Qz1bdb Qz4fa Qz484.
Import Qz7f Qz126 Qz707 Qz124 Qz1c5 Qz1c2 Qz251 Qza8.
Import Qz1bde Qz63 Qz4e9 Qzf07 Qz125.
Import Qz3c.
Import Qz82e.
Import Qz410 Qz1bdc Qz1a8.
Import Qz1bd4 Qzf32 Qz1bf5 Qz1bd6 Qz1be5 Qz466.
Import Qz1bf6 Qz1bf7 Qz1bf8 Qz1bf4 Qz1bf1 Qz1bf3 Qz1b14 Qz1bed Qz13cb Qz13e9 Qz13e8 Qz13fd Qz13ff Qzef8.
Import Qz1bff Qz1c03 Qz1c07 Qz1c08 Qz1bbd.
Import Qz5 Qz3 Qz1 Qzb Qzf96 Qz46 Qzdb Qze5 Qz17 Qz11e Qz11f Qz113c Qzedb Qz843 Qz2d4 Qz5f Qzef9 Qz2b2 Qz49 Qz64 Qz1a6 Qz4c Qzd8a.
Import Qz1403 Qz13d2 Qz13cd Qz13cc Qz13be Qz13ce Qz1219 Qz2cb.
Import Qz1197 Qza4 Qz2cd.
Import Qz1404 Qzfbe Qz1412 Qzfbd Qz7e Qz19d Qz2ff Qzd91 Qz4d Qz2e4 Qzda Qz152.
Import Qz1c00 Qz1c01.
Import Qz1c02 Qz1918 Qz12b5.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Qz81 Qz82 Qze8 Qz2f3 Qz8cd Qz10d5 Qz103b Qz861 Qz93a Qz81a Qze9 Qz860 Qz82a Qz823.
Import Qz139e Qz12f3 Qz12f6 Qz12dd.
Import Qz1b94.




Import Qz1bae.

Import Qz1bb6.
Import Qz1bb8 Qz1bbb Qzf95 Qzf9f Qz1bba.
Import Qz1bbc Qz1bbf.
Import Qz1bc0 Qz1bc1.
Import Qz1bb1 Qz1bc2.
Import Qz50e Qzed8 Qzedd Qzedf.
Import Qz1a4.
Import Qz1bc3 Qz1bc4 Qz1bbe Qz1bbd Qz11aa Qz11a8.
Import Qz1bc5 Qz1015 Qz106 Qze2 Qz1bc6 Qz1bc9 Qz18fe Qz472 Qz1401 Qzfbe Qz1412 Qzf97 Qzfad.
Import Qz100e.
Import Qz1c09 Qz1c0c Qz1bcd Qz1bcb.
Import Qz1bb9 Qz1c0a Qz1c03 Qz45 Qz1bd0.

Import Qz9f2.
Import Qz1915.
Import Qz1bac Qz1bff Qz1bfe.
Import Qz1c0b.
Import Qz1c0d Qz50b Qz1c0e Qz1c0f Qz1c10 Qz1c11.

Import Qz1bec Qz1911.


Import Qz1afc Qz1ade Qz1adc.
Import Qz357.
Import Qz1b04 Qz1af0 Qz1ab6 Qz16e9.
Import Qzd8.
Import Qz95b Qz1b05.
Import Qz14c7.
Import Qz1adb Qz172 Qz1b07 Qz1b02.

Import Qzdd9 Qzddf.



Import Qz1b15 Qz11fc Qz1ac6 Qz1aec.
Import Qz151.
Import Qz1af6 Qz1afd.

Import Qz1a51.


Import Qzeed Qz1425.
Import Qz1b1b Qz1b24 Qzd8b.
Import Qz1793.
Import Qz1b30 Qz1b2f.
Import Qz1b0e.
Import Qz15ba.
Import Qz170 Qz107.
Import Qz15d Qz15f Qz15b Qz93.
Import Qz15e Qz17b Qz17f.

Import Qz181 Qz17d.
Import Qz157.
Import Qz182.
Import Qz184 Qz185.

Import Qz517.
Import Qz518 Qz16f.

Import Qz526 Qz5c8.
Import Qz15c Qz1ab2 Qz16e7.
Import Qz1ab3 Qz16e6 Qz580.
Import Qz1cb4 Qz1ab4.
Import Qz520 Qz51e Qz16e Qz524 Qz523 Qz16d.
Import Qz52b Qz16c.
Import Qz15a Qz533 Qz51c.
Import Qz9fb Qz9f9.
Import Qz9fe Qzdee Qz599 Qze04.
Import Qzd7b Qz543 Qz564 Qz538 Qze05 Qze06 Qze07 Qz9f8 Qze09 Qz544 Qz328 Qze0f Qz53e.
Import Qze10 Qze17 Qze0a.
Import Qze18.
Import Qze19 Qze1a.

Import Qze3d Qze39 Qze3c.
Import Qze44 Qze1f.
Import Qz98d.
Import Qze4c.
Import Qze50 Qze4d.
Import Qz657 Qz356.
Import Qz1caf Qz1cb0.
Import Qzf2c Qzf2d Qzf2f Qz4c4.
Import Qzf30 Qz13fc.
Import Qz13cb Qz13d2 Qz13be.
Import Qz1bb5 Qz1b9c Qz1bd5 Qz169f Qz978.

Import Qz1c55 Qz1be2.
Import Qz1bed Qz1b14 Qz1bd9 Qz1209 Qz45e.
Import Qz1be6 Qz13a3 Qz1be3.
Import Qz16a0 Qz12f8 Qz891 Qzd2f.
Import Qz13fd Qz13e9 Qz13fb Qzed7 Qz13e8 Qz1917 Qzede Qz1918.
Import Qz191a.
Import Qz1bf6 Qz1b17 Qz1b08 Qz1b0f Qz1b06 Qz1b0a.
Import Qz19b7 Qz1bf9 Qz1a1e.
Import Qz1cd4.
Import Qz1c5e.




Import Qz9d5 Qzd8f Qz62f.

Import Qz968 Qz965 Qz13ae Qz13af Qz13b0.

Import Qz1cd6 Qz1b8f Qz1b09 Qz1b00 Qz1c46 Qz1b12 Qz1b03.
Import Qz1b33 Qz1b1a.
Import Qz1b10 Qz1b19 Qz13ce.
Import Qz1100 Qz13d3 Qz1b66.
Import Qz1c99 Qz1b90 Qz1c41.
Import Qzcf3.
Import Qza15 Qzb33 Qzb34 Qzb1e.





Import Qz9c3 Qz9c4.

Import Qzb18 Qzb19 Qzb35 Qzb1a.
Import Qzbd1 Qzbd4 Qzc6d Qzc76 Qzc78 Qzca2.
Import Qzca3 Qzc98 Qzc6c.
Import Qzcd3 Qzcd2 Qz29d Qzcd6.
Import Qzcdc Qzd24 Qzd25 Qzd26 Qzd27 Qzd28 Qzd4a Qzd48 Qzd46 Qzd4b Qzd5c Qzd5d.
Import Qzd5e Qzcda Qzd5f.
Import Qzd54.
Import Qzd75 Qzd82.
Import Qze64 Qzdfa Qzcfa.

Import Qz115d Qz114d.
Import Qz115e Qz115b Qz1161 Qz1157.
Import Qz116c Qz116e Qz118a Qz1189 Qz118e Qz1190 Qz1191.
Import Qz4f3 Qz508 Qz3fb.
Import Qz180 Qz95d Qz253 Qz58.
Import Qz254 Qz96d Qz259 Qz507 Qz2b0 Qzdf2.
Import Qzdf3 Qzdf4 Qzd97 Qzd96.
Import Qzdf5 Qzdf0 Qz4aa Qzdf7 Qzdc7 Qzdbf.
Import Qzf50 Qzf52 Qzf5f.
Import Qzf5e Qzf62 Qzf63 Qzf61 Qzf60.
Import Qzf68 Qzf6a.

Import Qzf91 Qzf92.
Import Qz11a7 Qz11b3 Qz11b0 Qz11b8 Qz11bd.


Import Qz11bf Qz11a3.


Import Qzf71 Qz970.
Import Qzf72.


Import Qzf8d.
Import Qzf8f.
Import Qzf90 Qzf8e.
Import Qzf93.
Import Qz11c1.
Import Qz109f Qz11d1 Qz11c0.

Import Qz1cdb Qz11d2.

Import Qz13bb.

Import Qzf41 Qz1cdc.
Import Qz1d44.
Import Qz1ca0 Qz1d45.
Import Qz1d46 Qz1d49.
Import Qz1d4a Qz1d4b Qz1d42 Qzf54.
Import Qz1d4c Qz1d50.
Import Qz1d53 Qz11be Qz1d39.
Import Qz1d58.
Import Qz1d59 Qz2ce.
Import Qz1b68 Qz1d5a.
Import Qz1d5b Qz11ab.

Import Qz1d5c.
Import Qz1d5d Qz45a Qz2c4 Qz457.
Import Qz1d69.

Import Qz1cd2 Qz1cd3 Qz1cd5.

Import Qz2f8.

Import Qz1159 Qz1158.
Import Qz1cb3 Qz1aa9 Qz1cb2.
Import Qz126 Qz4e9.

Import Qz1203 Qz1ccf.

Import Qz11f7.
Import Qz1cd1 Qz11f8 Qz1cd0 Qz1c9a Qz1cad.
Import Qzf38 Qzf36.
Import Qz1acf Qz1207 Qz1205 Qz11d3 Qz1206 Qzf3a Qzf3f.
Import Qz1ad0.
Import Qz13d6 Qz11da.
Import Qz1aa7.
Import Qzf73.

Import Qzf74 Qzf0f.
Import Qzf83 Qzf84 Qzf75.
Import Qzf85.
Import Qz116d Qz1170.
Import Qz1192 Qz11b4 Qz1156 Qz1155 Qz115a Qz11ba.
Import Qz11bc.
Import Qz18a.
Import Qzf81 Qz11bb.
Import Qz1cb1 Qz1403 Qz1197 Qz113c Qz13cd Qz13cc.


Import Qz154 Qzdec Qzdeb.
Import Qze49 Qze1e Qze48.
Import Qzefe.
Import Qz1643 Qz1639 Qz15e6 Qz1642.
Import Qz1622 Qz1640 Qz1626 Qz15f4.
Import Qz1623 Qz17af Qz163a Qz161e.




Import Qz93c Qz93d.
Import Qz945.
Import Qz63b.
Import Qz1f28 Qz1d6b Qz170e Qz1f29 Qz1cb5 Qz1a70 Qz1569.
Import Qz31d Qz43f Qz2f6.
Import Qz441.

Import Qz443 Qz5ef Qz5f1 Qz5ee Qz60b Qz60e Qz347 Qz60d Qz60a.
Import Qz72 Qz71 Qz8 Qz4.
Import Qza Qz433 Qz9 Qz1b0.
Import Qz440.

Import Qzeae.
Import Qz460.

Import Qzeaf.
Import Qzf6b.
Import ReachReturning Qzf87.


Import Qzf1b.
Import Qz2072 Qz1f2a Qz1d6a.
Import Qzf86.
Import Qzed4.
Import Qzf6d Qze00 Qzdff.

Import Qzd95.
Import Qz1be Qzdf1 Qzf1f Qz94e.

Import Qzf6f.
Import Qza5 Qz2be.
Import Qz2bb.
Import ReachKey Qzf94 Qzf89 Qzf88 Qzf6e Qz2bf.
Import Qz5e2 Qz6c5 Qz31e Qz5e3.
Import Qz43b Qz43c.
Import Qz975 Qz1b1 Qza1.
Import Qz976 Qz5e4.
Import Qz977 Qz97b Qz97f Qz65c.

Import Qz980.
Import Qz4f8 Qz487.
Import Qz94b Qz1a8.
Import Qz94c Qz249 Qz473.
Import Qz94d.
Import Qz971 Qz255.


Import Qz160 Qz7d.
Import Qz2076 Qzf69 Qz1a5 Qzf70.


Import Qze14 Qz51f.
Import Qzefb Qze57 Qze5e.


Import Qz2078 Qz2077 Qz2075 Qz2074 Qz1919 Qz1f24 Qzf6c.
Import Qzf43 Qzf Qzf4f Qzf25 Qzed6 Qzf4e.

Import Qz1b96 Qz1b99 Qz1b9a Qz1b98 Qz455 Qzf4d Qz34d.

Import Qz1b9f Qz1702.
Import Qz1ba6 Qz1ba9 Qz1703 Qz1baa.



Import Qz2081 Qz207f Qz207e Qz207d BBCall Qz207a Qz2079 Qz2082 Qz1b9b Qz1bb7 Qz1bb2 Qz1bb0 Qz1bab Qz1ba0 Qz1baf Qz1b97 Qz947.


























Import Qz2c6d.




Import Qz5f8 Qz630 Qz4b8 Qz5f6.
Import Qz99b Qz99c Qz9b3 Qz7.
Import Qz9bf Qz9c8 Qz4d9.
Import Qz43a Qz9cc Qz6b1 Qz655 Qz973.
Import Qz9e6.
Import Qz9ed Qz9e4 Qz9e2 Qz792 Qza00 Qz384 Qz9a8.
Import Qza01 Qza09 Qza0a Qza0b Qza14 Qza02.
Import Qzb36 Qzb37 Qzb51 Qzb93 Qzbd0 Qzb52 Qzb90 Qzb8f Qz7fa.
Import Qzca4 Qzcaa Qzca8 Qzcab Qz5ea.
Import Qzcce Qzccf Qzc9a Qzc86 Qzc83 Qz248 Qz511.
Import Qzcd0 Qz1c7.
Import Qzc2f.



Import Qze62 Qze65.


Import Qze8a.




Import Qz11 Qz25a.

Import Qz1563 Qz156f Qzc2c Qz1551.
Import Qz156d.
Import Qz1760 Qz1762 Qz1772.
Import Qz1773.
Import Qz1774.
Import Qzd89 Qz12cf.
Import Qzc31 Qz1247 Qzed0.





Import Qze67 Qze61 Qze68.
Import Qze71 Qze75 Qz5f5 Qz5fa.

Import Qzebb Qze8e.






Import Qz1113 Qzaea Qz5d6.
Import Qze83 Qze95 Qz903 Qze88.

Import Qzf17 Qzf18 Qzf19.



Import Qzea7.
Import Qze99.
Import Qz114e Qz114c Qzeff Qze9b.
Import Qz114f Qz1150 Qz1151 Qz1152.
Import Qzebf Qzebe.
Import Qzec1 Qzec3.
Import Qz1144.
Import Qz1134.
Import Qzdfd.


Import Qzde6 Qz43d Qz31a Qzd0d Qzd19 Qz9e3 Qzd18.

Import Qz5c5 Qz525 Qz5ce Qz64b Qz649.
Import Qz17c Qz5cd Qz562.
Import Qz3a7 Qz163.
Import Qz974.
Import Qz9b8.
Import Qzae8.
Import Qze6f.

Import Qzdfc.
Import Qze90.
Import Qzea3.

Import Qzea9 Qzeb6.
Import Qzeb7.

Import Qzded Qz994.

Import Qze92 Qzdfe Qze93 Qzdf9.
Import Qze9a Qze9c Qze9e Qzea0 Qze81.
Import Qz349 Qz9d7 Qz638 Qz2f7 Qz865 Qz93b Qz63c Qz5f7 Qz9db.
Import Qz9dc Qz653 Qz9dd.
Import Qz9d3 Qz9de Qz3a4 Qz4ce Qz659.
Import Qzd85 Qz9e1.
Import Qzd0f.
Import Qzdcd Qzdce Qzd8c Qz1c5.
Import Qz9d2.
Import Qzb02 Qz998.
Import Qzdd0.
Import Qzdd1 Qzc7 Qzca.

Import Qz49.
Import Qza12.
Import Qzbd.
Import Qz14f Qz17e.
Import Qze82 Qz1a6.
Import Qz52c Qz5c9 Qz5c7.
Import Qze84.
Import Qze96.
Import Qze98.
Import Qz125 Qz124 Qz1c2 Qz1bf Qz251 Qz90 Qzc.
Import Qz2cc Qz2c1.
Import Qz150 Qz2b5.
Import Qz1c6 Qz2d1 Qz2d2 Qz2d3 Qz2c0.
Import Qz2d5 Qz2d8 Qz2d4.
Import Qz2d9 Qz2da Qz2db.
Import Qz2de.
Import Qz2e5 Qz2ed.
Import Qz350.

Import Qz463 Qz467 Qz462 Qz451.
Import Qz490.
Import Qz4ae.




Import Qz19f.




Import Qz6c0.

Import Qz6c7 Qz6c8.






Import Qze9d.



Import Qz186.
Import Qz5dd Qz78e Qzc77 Qz40a.
Import Qz17c4.
Import Qz17c8.
Import Qze8f Qze77 Qzdd5 Qze7f.
Import Qzf16.



Import Qz1133 Qze91 Qze94 Qzea1 Qzea8 Qz115c Qzeb8 Qz11d8 Qzec4 Qzec5 Qz1145 Qzec0 Qzea2 Qz1148 Qz17c5 Qz17c9 Qzeb9 Qz1146 Qz1149 Qzec6.
Import Qz17ca.
Import Qz2c6f Qz2c6e.



Import Qz13b2 Qz869.






















Import Qz17cc Qz17c3.



Import Qz516.

Import Qz9b5.



Import Qzcdb.

Import Qzced.



Import Qze60 Qz995 Qz9c0 Qz9be Qzd05 Qz684.
Import Qzae6 Qzcf9.
Import Qzde7 Qze66.
Import Qze69 Qze6b Qze6c Qze70.
Import Qze74.
Import Qze8d.


Import Qzd67.




Import Qz9d4.

Import Qzcef.
Import Qz17d1.

Import Qz996.

Import Qzce2.
Import Qzd61.





Import Qzcff.


Import Qzd69 Qz1443.
Import Qz17d5 Qz17d6.


Import Qz99a.

Import Qz9e5.
Import Qzce4 Qzce6 Qzce5.
Import Qz9b6.

Import Qz17d4 Qz17d3.


Import Qz320 Qz34e.
Import Qz34f.
Import Qz46a Qz46b Qz195.
Import Qz4d0 Qz194.
Import Qz4ba.
Import Qz316 Qz317.
Import Qz318 Qz319.
Import Qz17d9 Qz17da Qz2c6b.

Import Qz2084 Qz2083.
Import Qzdc8 Qz2c9.
Import Qz17d2 Qzd86 Qzdcb.
Import Qz9c1 Qz1fea Qzd77.
Import Qz1e1f Qz18a8 Qz1558.


Import Qz1fe2.

Import Qz1fe5.
Import Qz1fe8 Qz1fed Qz2c72 Qz1dae Qz1ea3 Qz1b28.
Import Qz743 Qz1fe7 Qz1fe4.
Import Qze8b.
Import Qzf51 Qz18bb Qz153.

Import Qz1fec Qzf42.
Import Qz2c73.


Import Qz2c75.
Import Qz2c74.
Import Qz6c1 Qz2cb.
Import Qz13b1 Qzee3 Qz4eb.
Import Qz1b26 Qz1b27 Qz1b29 Qz11e4 Qz1b2a Qze59 Qz6c2 Qz6bb Qzee2.
Import Qz46d Qz4b1 Qz4b4 Qz4af Qz4c.
Import Qzda Qz4c1.
Import Qz4ad Qz4c2.
Import Qz4c7.

Import Qz5e9 Qz6b7 Qz6b8 Qz6ba Qz2f0 Qz5eb.
Import Qz6cb.
Import Qzd8d Qz984.
Import Qze80 Qzafd.
Import Qz6c9 Qz6ce Qz6cf Qz6d0 Qz6cd.
Import Qz6d8 Qz6d1 Qz6dd.
Import Qz4ff.
Import Qz2ac Qz1ad.
Import Qzeaa Qzdca.
Import Qz334 Qz9d6 Qzeab Qzd14 Qzeac Qz2c8.
Import Qzde8 Qz73e.
Import Qzec8 Qz6d7 Qz469.
Import Qzef7 Qzd91 Qz4b7 Qzeba.
Import Qz1219.
Import Qz1965 Qz1147 Qz6db Qz6da Qz4ac Qz43e Qz444.
Import Qz1b25 Qz1b1d Qz1fcf Qz1ffd Qz121a Qz1b1c Qz10.

Import Qzefc Qz19a1 Qz1ad1 Qzf1c Qzf1d Qzef9 Qz25b Qzedb Qz17cb Qz174b.
Import Qzf1e.
Import Qz2b4 Qz2a6.
Import Qz2b9 Qz2ec.
Import Qz2ee Qz1c1 Qz2f1 Qz2e3.
Import Qz4dd Qz4e0 Qz264 Qz2df.
Import Qz4df.
Import Qzece Qzaef Qzecd Qzecc.
Import Qzecf Qzf64 Qzf65 Qz2ef.
Import Qz2c6c Qzf66 Qzf23 Qz1ace.
Import Qz2b8 Qz4b2.



Import Qz18bf Qz1e22 Qz4b5 Qzdcc Qz6c3 Qz4bd Qz352 Qz2b7 Qz1e1e Qz1e21 Qzebd Qz4ab Qz2e4 Qz437 Qz1957 Qze01 Qz18a4 Qz18a9 Qz1e17 Qz1e19 Qz18be Qz1822 Qz9e0 Qz9df Qze89 Qzde9 Qze7d Qzebc Qz390 Qze7c Qzd8e Qz322 Qz38f Qz2a3 Qz4b9 Qz22 Qz60f Qz1e18.
Import Qz18c7 Qz1e27.
Import Qz1e20.
Import Qz1e26 Qz1e29 Qz18d3 Qz1830 Qz1502 Qz9b7 Qz1e2a Qz9ec Qz18e6 Qz1e2b Qze9f Qz1e2c Qz18ca Qz6de Qz4c9 Qz4c8 Qz5e7 Qz5e8.
Import Qz1e2d Qz1e35 Qz1e40 Qz1da2 Qz1e36 Qz1e38 Qz1e33 Qzeb0 Qz6cc Qz1e30 Qz1e2f Qz1e2e Qz1e32 Qz1e39 Qz5e6 Qz18c8.

Import Qzf2e Qz461 Qz466.
Import Qz18c0 Qz4b3 Qz52 Qz12c7.


Import Qz1435 Qzd64 Qzd63 Qz889 Qz6b3 Qz6b0 Qz6b5 Qzd76 Qzd6a Qz992.
Import Qz151c Qz14f2 Qz1441.

Import Qz15c5 Qz15c8 Qz15bd Qz15c9 Qz143e Qz1599.
Import Qz6ac Qz15bc Qz6ae.
Import Qz1d8c Qz15cc.
Import Qz1d8e Qz482 Qz484 Qze7a.
Import Qz6c4.
Import Qz1da6 Qz1d8d Qz481.
Import Qz1da7.
Import Qz1c8 Qz464.
Import Qz1dab.
Import Qz1dac Qz9ff.
Import Qz1dc8 Qz1f5c Qz946 Qz1779.

Import Qz4d1 Qz4be.
Import Qz2cd Qz64 Qz4d2 Qz5f Qza6 Qz4d4 Qz4bb Qz2c7.
Import Qz4d5 Qz4da Qze6 Qz321.
Import Qzdcf Qz942 Qzfec.
Import Qzffd Qzee5 Qz2b2.
Import Qz31f Qz7f Qz944 Qz45f Qz9b4.
Import Qz972 Qz18c5 Qzcfd Qzcfe Qz993 Qz46c Qz5f2 Qz9d9 Qze6e ProtectedGlobal Qz2a5.
Import Qz431 Qz196 Qz3a5 Qz152 Qz18c6 Qz4c6 Qzdd4 Qzdd3 Qz9ba Qzce9 Qz4c0 Qz4c5 Qz3e Qz4bf Qz4d Qz468 Qzdd2 Qzd8a.
Import Qz1000 Qz1feb Qz2c70 Qzfff Qzd87 Qzd88 Qz34b Qz4d6 Qzdc9.
Import Qz1e41.
Import Qz6c6.
Import Qz1e6c Qz1dd0 Qz1dd1 Qz1c93 Qz1e42 Qz1967.
Import Qz1dc9 Qz1dca Qzdf8.
Import Qz195d Qz100d.
Import Qz1e45 Qz2c76 Qz1dc7 Qza4 Qz1da9 Qz1d8f Qzd62.
Import Qz2c77 Qz2c79 Qz1e43 Qz1e44.
Import Qz1d91 Qzd60 Qz1d90 Qz45b Qze7e Qz866.
Import Qz51 Qz177a Qz1250 Qz2a0 Qzfb8 Qz17c2.
Import Qze58.
Import Qz1ded.
Import Qz1722 Qz1715.
Import Qz1733 Qz177d Qz177c Qz1614 Qz1612 Qz16f4 Qz260 Qzd57.
Import Qzd66.
Import Qz15f0 Qzf0a Qz843 Qze5.
Import Qzc2d Qz2f9 Qz29f Qza8 Qz17dc Qz17e7 Qz14f7 Qz159 Qz681 Qz2f4 Qz17de Qz17e9 Qz17e8 Qz17f9 Qz17f5 Qz436 Qz46 Qz93e Qzd7 Qz5db Qz5d9 Qz5da Qz31c Qz465 Qz400 Qz191 Qz63 Qz1290 Qzc30 Qz5f9 Qz3c Qz5d4 Qz1565 Qz1b Qz60 Qz6af Qz67a Qz19b Qz70 Qz634 Qz1a2 Qz173e Qz5d3 Qz1850 Qz1852 Qz199 Qz12b9.
Import Qz1853 Qz8c Qz680 Qz161 Qz143a Qz1ad2.
Import Qz1e46 Qz177e Qz1e47 Qz1e48 Qz11fa Qze55.
Import Qz17c7 Qze51 Qz13e7.
Import Qz15c6 Qz15c4 Qzf0b Qzd6b Qz1554 Qz15bb Qzd68 Qz15c7 Qz154e.

Import Qz18ae Qz175c Qz18e9 Qz1759.
Import Qz14f3 Qz18e8 Qz1756 Qz18b4 Qz18b5 Qz1e49 Qz1757.
Import Qz1e4a Qz1e4b Qz1e4c.
Import Qz15be Qzd65 Qz14e8 Qz14e7 Qz14f1 Qz14be Qz14ef Qz1514 Qz14d5 Qz1430 Qz1429 Qz15bf Qz2f5 Qz19d Qz2ff.
Import Qz15c0 Qz15c3.
Import Qz15c1 Qz1427.
Import Qz1921.
Import Qz9fd Qzd6c Qzd78 Qz9f7 Qz14ec Qz9fc Qz1444 Qzdea Qz66e Qz67b Qz162 Qz7e Qzdb Qz4b Qz183 Qz1a3 Qz50 Qz17 Qz1d Qz5 Qz3 Qz1 Qz39b.
Import Qz15fe Qze20 Qzefd Qz15ee Qz171a Qz67c Qz67d Qz5c4 Qz9fa Qzf76.
Import Qz189d.
Import Qz1922.

Import Qz15ce Qz15d3 Qz66d Qz67e.
Import Qz18ac Qz1553.
Import Qz1e4d Qz1923 Qze1d Qz679 Qze15.
Import Qz1e4e Qz1e4f.
Import Qz19b8 Qz19b6 Qz154f.
Import Qz1e50 Qz1e51 Qz17c6 Qzefa.
Import Qz18b7 Qz1e5b.
Import pan_commonProps.
Import Qz9ec Qz14f7 Qzd5c Qzd46.
Import Qzd6a Qzd62 Qz14f2 Qz151c Qz14f4 Qz1443 Qzd5f Qzd64 Qz1433 Qz1441 Qzcda.
Import Qz1552.
Import Qzdeb Qzdec Qzdee Qz1494.
Import Qz14e8 Qzd57 Qzdd9 Qz1550.
Import Qz154f.
Import Qz1554 Qz1756.
Import Qzd78.




Import Qz1553.
Import Qz1a00 Qz19ff Qz166c Qz19e2 Qz15c Qz19d0.
Import Qz1a01 Qz1759 Qz154e Qz14f1 Qz14f3 Qzd63 Qz1967.
Import Qz6b1.


Import Qz1dd1 Qz1dcf Qz1e43 Qz1d8f Qz1dd0 Qz1dce Qz1dc8 Qz974 Qz5c9 Qz5c7 Qz12 Qz1a62 Qz654 Qz98d.
Import Qz1a0e.
Import Qzefa Qz1a0c.


Import Qz9fa Qzd77.
Import Qz1e46 Qz19b6.

Import Qz1e50 Qz1e61 Qz1ed9 Qze89.
Import Qzefc.
Import Qz1e5c.
Import Qz1ee0.
Import Qz1ee1 Qz1edf Qz1f5c Qz1779.
Import Qz2c78 Qz2c7b Qz1ee6 Qz1738 Qz1de6 Qz2c79.

Import Qz2c7e Qz2c7d Qz2c7c.


Import Qzf0a Qz843.
Import Qz18bf Qz18c0 Qz18b7 Qz175c Qz18be Qz1599 Qz4c6 Qz4c8 Qz4c5 Qz18c2 Qz12c7 Qz945 Qz17bd Qz13e7 Qz390 Qz5e7 Qz5e8.
Import Qz5e6 Qz18c3.
Import Qz18c4 Qz18c7 Qz18c9.
Import Qz18bb Qzd68.
Import Qze6.
Import Qz191 Qz1c92.
Import Qz3a6 ProtectedGlobal Qz3a5 Qz248 Qz82e Qzd95.
Import Qz2a5 Qz1014.
Import Qz18ca.
Import Qz95b Qza18 Qza4 Qz14f Qz3c.
Import Qz10a5 Qz2a0.
Import Qz13dc.
Import Qz13dd Qz39b Qz10a8.
Import Qz13de Qzfe6.
Import Qz141a Qz10a9 Qz638.
Import Qz141b Qz4c Qz7f.
Import Qzfe4 Qz684.
Import Qz63c Qz15f.
Import Qz141d Qz630.
Import Qz141e Qz1422.

Import Qz1423 Qz68d.
Import Qz1424.
Import Qz1428 Qz1421 Qz141c.
Import Qz1429 Qz1426.
Import Qz69c Qz142a Qz142f.
Import Qz1430.
Import Qz1432 Qz14bd.

Import Qz14bf Qz149d.
Import Qz14c0 Qz14af Qz14c1.
Import Qz14c2 Qz14c4 Qz14c3 Qz14cb.
Import Qz14d0 Qz14d3 Qz14d7 Qz14de Qz1427 Qz13e5.
Import Qz14df Qz14b4 Qz14b9 Qz1425 Qz14b8.
Import Qz14e3 Qz14d1.
Import Qz14e4 Qz14e5 Qz17e.
Import Qz14e6 Qz14be Qz14d5 Qz1431.
Import Qz1968 Qz19b8 Qz18b4 Qz18cc.
Import Qz14e7 Qz1e42 Qz1444.
Import Qz1edb Qz1e5d Qz14e9.
Import Qzd6b Qz6b5 Qz6b3 Qzc30 Qzd6c Qzd66 Qz889.
Import Qz11fa Qzdea Qzf0b.
Import Qz1e47 Qz1758 Qz1915 Qz1ad2 Qz1eda.
Import Qz9c4 Qz994 Qz67a Qz679.
Import Qz9ed.
Import Qz9ef Qz9f0 Qz9ee Qz66d Qz66e.
Import Qz9f1.
Import Qz9f3 Qz9f5.
Import Qz9f6 Qz69e.
Import Qz17c Qz161 Qz67d Qz186 Qz183.

Import Qz9fc.
Import Qz9f2 Qz6b0 Qz681.

Import Qz1ede Qz1edd Qz1e44.
Import Qz1da5 Qz1d8e Qz1da6 Qz1da7 Qz1d8d Qz6c4 Qz6af Qz1da8 Qz1da9 Qz1d90 Qz464 Qz16e9 Qz17f5 Qz437.
Import Qz1daa Qz1dad Qz1d91 Qz1dac.
Import Qz1dae Qz1dc3 Qz1853 Qzc2d Qz9fd Qz67b Qz680 Qz9f7.
Import Qz1dc5 Qz1dc6 Qz1dc7 Qz1dc9 Qz1dca Qz52 Qz4b3 Qz50 Qzdf8.
Import Qz1dcb Qz6c3 Qz4c9 Qz6c6 Qz2f5 Qz352 Qz5c4 Qz2bf Qz4c7.
Import Qz1dcc Qz17c7 Qze1d Qz177a Qzd60.
Import Qz1dcd Qz1de7 Qz1de8 Qz1de9 Qz1def.
Import Qz1e0e Qz1e07 Qz1e08 Qz1e0a Qz5dd.
Import Qz1e0c.
Import Qz8c Qz1ad Qz3ac Qz2f9 Qz7 Qz4bf Qz1804.
Import Qz10f1 Qz4be Qz16d2.
Import Qz180a Qz1801 Qz16c9 Qz46c Qz320 Qz46b Qzcb0 Qz194.
Import Qz16d4 Qz8bb Qz16c8.
Import Qz180d Qz16c6.
Import Qz180f Qz1810 Qz1015.
Import Qz1811 Qz1812.
Import Qz180b Qz180c.
Import Qz1e0f Qz1e10 Qz1813 Qz16d7 Qz16d0 Qz180e Qz5ea Qz5eb Qz5f7 Qz16c7 Qz3ff Qzee6 Qz1250 Qz1918 Qz484 Qz482.
Import Qz117c Qz5 Qz3 Qz7e Qz19d Qz31f Qz1a3 Qz4b Qz2b7 Qz2ff Qz16e4 Qz1c84 Qz5e4 Qz100d Qz1680 Qz1a2 Qz1c8d Qz1c8a Qz1c8e Qz162 Qz46 Qz1247 Qz1 Qzdb.
Import Qz1c81 Qz1c80 Qzfb8 Qz100e Qz3b6 Qz16b1 Qz17 Qz1686 Qze5 Qz16e1 Qz168c Qz1c91 Qz1c7b Qz3e Qz4d Qz316 Qz13a5 Qz101c Qz63.
Import Qz634 Qz93e Qz5d9 Qz5f9 Qz5da Qz5db Qz40a Qz126e Qz2f4 Qz431 Qz1c93.
Import Qz434 Qz5e2 Qz1d Qz43a Qz436 Qz22 Qz435 Qz400 Qz5dc Qz78e.
Import Qz466 Qz1233 Qz195d Qz51 Qz45b Qz45f Qz1e03 Qz1e04 Qz1df0 Qz1df1 Qz93f Qz2b8.
Import Qz1e12 Qz1e11 Qz1e05 Qz1e06.

Import Qz1dfb Qzee6 Qz1dff Qz1e02 Qz1dfe Qz3b0 Qz1df7 Qz1df9 Qz1c8f Qz1c78 Qz1c77 Qz1c8c.
Import Qz177a Qzfb8 Qze1d Qz866.
Import Qzefd Qz657 Qz17c2 Qzd78 Qz9fa.
Import Qz19f7 Qzd66 Qz183 Qz1627 Qze7e.
Import Qz431 Qz1233.

Import Qz29d Qz99a Qz6b7 Qz634.
Import Qz1e0c Qz1da5 Qz1da6 Qz1e44 Qz1e61 Qz1e60 Qz1d91 Qz1de8 Qz6c4 Qz1e66 Qzdf9 Qzd57 Qzd59 Qz437 Qz9ec Qzced Qz5da Qzdfe Qzd62.
Import Qz1e67.
Import Qzca7 Qz5eb Qz9e6 Qz9e2 Qz46c.
Import Qz1bf.
Import Qz1017 Qz126e Qz93e Qz100e Qz100d Qz101c.
Import Qz1dc8 Qz10c6 Qz1de4 Qz195d.
Import Qz1de5 Qz3c Qz486 Qz30c Qz16db.
Import Qz5f2 Qz1dac Qz1deb Qz320 Qz46b Qz1738 Qz1dea.
Import Qz1250.
Import Qz1ee0 Qz1dec Qz17c7 Qz1a0e Qz1a0c.
Import Qzd6c Qzd6b Qz889 Qz6b0 Qzd64 Qzd63 Qzd68.
Import Qz1ee3 Qzca8 Qz9ed Qz9e5 Qz5ea Qz99b Qz1db0.
Import Qz1ee5 Qz1ee2 Qz1e03 Qz1dcd Qz1b65 Qz1247 Qz1eda Qzf0a Qz843 Qz19b6.
Import Qz1d90 Qz6af Qz9fd Qzd60 Qz9f7 Qz5c4.
Import Qzd65.
Import Qz1ede Qzdea.
Import Qz5e6 Qz1853 Qz13e7 Qz17f5 Qz17e Qz191.
Import Qz82e Qz465 Qz387 Qz6f.
Import Qze6.
Import Qz3e Qz16d1 Qzd95.
Import Qz2a0 Qz2f9 Qz199 Qz66d.
Import Qz2500 Qz1c92 Qz1c93.
Import Qz1e5c Qz1e4f.
Import Qz1ee1 Qz2c7f.
Import Qz2c80 Qz1dce Qz1758.
Import Qz6cd Qz973 Qz974 Qz97f Qz19b Qz1c8 Qz97b Qz97e Qz983 Qz6de Qz97c.
Import Qzd0c Qzeb2 Qzeb1 Qzeb0 Qzeb3.
Import Qz249 Qzae9 Qz684 Qza12.
Import Qz18ca Qz5f Qz2ac Qz4ff Qz6cf Qz484 Qz482 Qz481 Qz63 Qz17 Qz466 Qzf0b Qz18be Qz1599 Qz67b Qz18b7 Qz175c Qz18b4 Qzc2d Qzc30 Qz46 Qz2b7 Qz2ff Qz22 Qz6cc.
Import Qz4c9 Qz18d4 Qz464 Qz50 Qz18c0 Qzdf8 Qz18e4 Qz954 Qz17bd Qz1a2.
Import Qz9b7 Qz45f Qz972 Qz18c5.
Import Qz18e5.
Import Qz468 Qz350 Qz463 Qz467 Qz461 Qz45b Qz7e Qz19d Qz31f Qz2f5 Qz352 Qz39b Qz2ee Qz944.
Import Qz5 Qz1 Qz4a.
Import Qz51 Qz52 Qz3.
Import ProtectedGlobal.
Import Qz1b Qz150 Qze5 Qz49 Qz4d Qzdb.
Import Qz2c81 Qz18e6 Qz1ee4 Qz945 Qz2a5.
Import Qz31a Qz1840 Qz316 Qz5dc Qz78e Qz5dd Qz5db Qz40a Qz5d9.
Import Qz31c Qz1d Qz5e3 Qz43b Qz43c Qz1ad Qz319 Qz2f4 Qz12c7 Qz9ff Qz1a3 Qz4b Qz162.
Import Qz1ee6 Qz1de6.
Import HostMemory.
Import Qz1bd2 Qz1bd1 Qz1bcf Qz1c6 Qz2c4 Qzf44 Qzfc9 Qz944 Qz100a.
Import Qz1bd3 Qz45f Qzedb Qz10c9.
Import Qz3a3.
Import Qz25 Qz1b Qz3e Qz4c Qza5 Qz6f Qz3c Qz60 Qz49 Qza8 Qz131 Qz2a0.
Import Qz3f8 Qz26 Qz387 Qz6.
Import Qz3f9 Qz14f Qz19f Qz29f.
Import Qz29a Qz29c Qz29b Qz2a5 Qza3 Qz7f Qz4d.

Import Qz3fd.
Import Qz3fe Qz3ff Qz3b2 Qz3af Qz3b0 Qza6 Qz17e.


Import Qz1bd4 Qz4ef Qz3ac Qz1ad Qz2f9 Qz50e Qzfb9 Qz16ac Qz100e Qz1bce.


Import Qzfb8.

Import Qz72 Qz3ce Qz4f8.
Import Qzed7 Qz1197 Qz1c0a Qz1be5 Qz1bbd Qz1c12 Qz1403 Qz13ce Qzf95 Qz113c Qz1bb9 Qzed6 Qz1c0b Qz4e9 Qz1c03 Qz45.
Import Qzf17 Qz115f.
Import Qz1155.
Import Qz483.
Import Qz16a0.

Import Qz18cb Qz1757.
Import Qz1e51.
Import Qz1edf Qz19b8.

Import Qz18ea Qz1e24 Qz18be Qz1599 Qz18b4.
Import Qz2c83 Qz2c82 Qz1e25 Qzefd Qz1e61 Qz1553 Qz18ac Qz1441 Qz19b6 Qz1a0c.
Import Qz1d91 Qz1e44 Qz1853.
Import Qzf0b.
Import Qz599 Qz9fa Qz9f8.
Import Qzda0 Qzd9b Qze0f Qzd6c Qze15 Qze1d Qze14 Qzd78 Qzda9 Qz849.
Import Qze54 Qzdec Qzdeb Qzdea.
Import Qz2c84 Qze55 Qzf0a Qz843 Qz1ad2 Qz1bf9 Qz18bb Qze5.

Import Qz1736 Qz1545 Qz1543 Qz14be Qz154e Qz14f2 Qze63 Qzc2d Qzc30 Qzd66 Qz6b3 Qzd63 Qz6b0 Qzd64 Qzd60 Qz9fd Qz67b Qz9ec Qzd62 Qzd6a Qz183 Qz50.
Import Qz14e8 Qz14e7 Qz151b Qz14d5 Qz13e7 Qz151c Qz1557.
Import Qz1823 Qz1822 Qz14f4 Qz9f7.
Import Qz17fc Qz1513 Qz156a Qz1521 Qz157b Qzcfd Qzae8 Qzae6 Qz1562.
Import Qz994 Qz66d.
Import Qz1871 Qz1873 Qz1872 Qz161.
Import Qz1882 Qz1881 Qz1880 Qzd65 Qzf76 Qz1444 Qz6b1 Qz889.
Import Qz680 Qz98f Qz69b.
Import Qz679 Qz67c.
Import Qz990.

Import Qz69e Qz52c Qz681.


Import Qz992 Qz684.
Import Qz1e5d Qz1eda Qz14e9 Qz1edc Qzefa.
Import Qz1edd Qz1edb.
Import Qz1ee5.
Import Qz1ede.
Import Qz1d6b.
Import Qz1153 Qz1160.
Import Qz9f2.
Import Qz1e47 Qz2c85 Qz1d73 Qz1154 Qzdf9.
Import Qz2c86 Qz2c87 Qz993.
Import Qz1161.
Import Qz5ea Qz1dcd Qz1de7 Qz1de8 Qz1de9 Qz1def.
Import Qz1e5e Qz18e4 Qz954 Qz1918 Qzee6 Qz31a.
Import Qz1e5f.
Import Qz442 Qza4.
Import Qzfdb Qz109e Qzfe2 ProtectedGlobal Qz5fa.
Import Qz1e0d Qz1e0c Qze7e Qz866 Qz8c Qz659.
Import Qz1df1 Qz1e12 Qz1da7 Qz1da6 Qz1c93 Qz100d Qz6c4 Qz1dac.


Import Qzd0f Qzfd9 Qz400 Qz638.
Import Qzfda Qz10a1 Qzfe3 Qz435 Qz4b8.
Import Qzc7e Qz10c0 Qz10a2 Qz10a3 Qz10eb.


Import Qz1ee4 Qz18ca.
Import Qzcea Qzce9 Qz9be Qz9bc Qz5d6 Qz9bf Qzc97.
Import Qz890.
Import Qzd18 Qz1ee6 Qzcec.
Import Qz1ee7.
Import Qz5e3 Qz5e5.
Import Qz5e2.
Import Qz6a3 Qz6a2 Qz3fa Qz3fc Qz7 Qz481 Qz482.


Import Qz6de Qz4d6 Qzd14 Qz4c6 Qz46.
Import Qz6ba Qz322 Qz4c9 Qz6cf Qz484.

Import Qz46c Qz46b Qz320 Qz3a5 Qz4cb Qz63 Qz1 Qz99b Qz5f5.
Import Qz1d92 Qz10b5 Qzd13 Qzd10 Qz2f0 Qz65a Qz10b4 Qz10a4 Qz19b Qzfdf.
Import Qz977 Qzfd8 Qz2c8.


Import Qz1e13.
Import Qz440 Qz6da Qz4ac Qz2f6 Qz38f Qz43b Qz441 Qz444.
Import Qz6db Qz6d1 Qz6d8 Qz9e0.
Import Qz1da2 Qz18e6.
Import Qz1da3 Qz6ca.
Import Qzd0e Qz4ce Qz5db Qz5d9.

Import Qz634 Qz5f9 Qz62f.
Import Qz4b3 Qz52 Qz464 Qz2b7 Qz466 Qz461 Qz51 Qz2b8 Qz4c1.
Import Qz5eb Qz5ec Qz43e Qz6b5 Qz46a Qz196.
Import Qz6b6.
Import Qz6bf Qz4c8.
Import Qzdb Qz5da Qz6b7 Qz2a3 Qzd0c Qzafd Qz9e2 Qz99a Qzaea Qz6c0 Qz5e9 Qz6b8 Qz4d1.
Import Qz9c3 Qz9b8.
Import Qzea5 Qz12ff Qz12f9 Qzc31 Qz9ae Qzc77 Qz31c Qz40a Qz9e4 Qz3 Qz431 Qz2ff Qz436 Qz891 Qzc61 Qzea7.
Import Qz6cb.
Import Qz5f2 Qzb19 Qz191 Qzd15 Qz2f4.
Import Qz18d0.
Import Qz975 Qz9b7 Qz2f5 Qz97b Qz6c5 Qz437 Qz22 Qz39b Qz17 Qz6cc Qz9e3 Qz60f Qz13b9 Qz19d Qz63b Qz31f Qz7e Qz1a3 Qz5 Qz162 Qz45b Qz1d Qz1a2 Qzd0d Qzd17 Qz13ba Qz4b Qzd19.
Import Qz1e14 Qz13bb Qz97c Qz983 Qz97e Qz5f.
Import Qz1e15.

Import Qze5.
Import Qz2c88 Qz97e.
Import Qz1e16 Qz1ee8.
Import Qz18e7 Qz18ea Qz18ec Qz18ac Qz67e Qzd6b Qzd68 Qzd62 Qzd0f Qzc30 Qz6b0 Qz6b5 Qz889 Qz46 Qz67b Qz183.
Import Qz18c8 Qz18c5 Qz654 Qz320 Qz6b8.
Import Qz1c1 Qz2ee Qz96e Qz180.

Import Qz2c86 Qz18ed Qz973 Qz972.
Import Qz18d3 Qz9b7 Qz466 Qz461 Qz464 Qz52 Qz50 Qz45f Qz45b Qz4b3 Qz17 Qz1d Qz19d Qz2ff Qzde9 Qz162 Qz18a4 Qzf0b Qz13e7 Qz1 Qz5 Qz3 Qz63 Qz18e6 Qz18e4 Qz954 Qz18ca Qz945 Qz2a5 ProtectedGlobal Qz482 Qz12c7.
Import Qz2c8a Qz2c89.
Import Qz2c8b Qz18d4.
Import Qz18c0.
Import Qz1e68.
Import Qzee8 Qz4b Qz337 Qz7f Qz431 Qz48 Qz49 Qz2a8 Qz2f4 Qz976 Qz93f.
Import Qz7e Qz1a3 Qz31f Qz942 Qz2f5 Qzdb Qz3e Qz2b8 Qz1a2 Qz2f9 Qz2b7.
Import Qz2c8c Qz2c8d Qz1de6 Qz1c13 Qzfb8.
Import Qz51 Qz3c Qz1b Qz30c Qz1853 Qz9ff Qz1250.
Import Classical_Prop FunctionalExtensionality PropExtensionality.

Import Qz2c8e Qz2c91 Qz482 Qz1edf Qz1d9a Qz2c8c Qz1a2 Qz1250.


Import Qz973 Qz972 Qz5cd Qz5c5 Qz5c4 Qz562 Qz5c7 Qz186 Qz5c9 Qz5bb Qz2f4 Qz866 Qz4c1 Qz1c1 Qz51 Qz2b7 Qz45b.
Import Qz2c92 Qz2c86 Qzf76 Qz974 Qz1ad2 Qz2c84.
Import Qz6c4 Qz12b5 Qz1918 Qze85.
Import Qz100d.
Import Qz18b7 Qz175c Qz18b4.
Import Qz2c79 Qz1ede Qz1758.
Import Qz1dc9 Qz1de6.
Import Qz2c78 Qz1de5.
Import Qz46c.
Import Qz2c93 Qz1dca Qz1dc7 Qz18c0 Qz9ff.

Import Qz2500.
Import Qz1a6f Qz48c Qz44f Qz13c6 Qzdf8 Qz1c8.
Import Qz2bf Qz489 Qz2b8 ProtectedGlobal Qz2a5 Qz7f.
Import Qz1a6d Qz684 Qzefc Qz114d Qz14f Qza4 Qzf4b Qz183 Qz4d.
Import Qz7 Qz3fc Qz3fa Qz6a3 Qz400 Qz6a2 Qz3fe Qz39b Qz17ab Qz9fd Qz9f7 Qzdea Qze1d Qze55 Qz843.
Import Qz96.
Import Qz13e7.
Import Qz2501 Qz1e8d Qz1853.
Import Qz1d Qz3 Qz5 Qz7e Qz19d Qz1a3 Qz17 Qze5 Qzf4e Qz1e85 Qz1e86 Qz93e Qz60 Qz8c Qz82e Qz65a.
Import Qz1a71.
Import Qz1e87 Qz1e89 Qz1e8a Qzde9 Qz50 Qzdb Qz324 Qz1 Qz2ff Qz4b Qz162 Qz46 Qz1e88.
Import Parameters.

Import Qzde7 Qzde8.
Import Qz2c94 Qz1e8b.
Import Qz63b.
Import Qz2c8b Qz2c8a.
Import Qz1757 Qz18a1 Qz18a4 Qz18a5.
Import Qz18b1 Qz18af Qz18ae Qz18ef Qz18ea Qz18a9 Qz18f0 Qz18f1 Qz18f2 Qz18ad Qz67e.
Import Qz18f3 Qz65a Qz18f4 Qzd70 Qzde9.
Import Qz1e77.
Import Qz1922 Qz1642.
Import Qz1a65 Qz2c82.
Import Qz14a5 Qz1444 Qz13e7 Qz1441.
Import Qz151c Qz1544.
Import Qz18cb Qz175c Qzf0b Qzd6b Qzd6c Qzd62 Qzd68 Qz1545 Qz1543 Qz1759.
Import Qzdea Qzd66 Qz151a Qz13e6 Qz1753 Qz2ff.
Import Qz11fa Qz1553 Qz18b4 Qz1758.
Import Qz18b6 Qz18b5 Qzd78.
Import Qz18cc Qz1e23 Qz18ac Qzefd.
Import Qz2c84 Qz2c95 Qz1e24 Qzf76.
Import Qz2c86.
Import Qz2c85.
Import Qzd83.
Import Qz2c96 Qz2c92.
Import Qz17 Qz183 Qz161 Qz68b Qz19d Qz123 Qz3 Qz5 Qz689 Qz159 Qz1 Qzdb.
Import Qz7e Qz1d Qz1a3 Qz6aa Qz465 Qz461 Qz50 Qz3e Qz8c.
Import Qzd84 Qz684 Qz131 Qzdd5 Qz191 Qz4be.
Import Qz682 Qzd57 Qz46 Qz4d.
Import Qz45 Qzdd6.
Import Qzdd7 Qz3c.
Import Qzc2c Qz15f Qz14f Qzddc Qz162 Qz93 Qz17e Qzdd8.

Import Qzdd9 Qzddd Qz196.
Import Qzdde Qz9b4.
Import Qz18f8 Qz18bb.
Import Qz1a64 Qze55 Qze1d Qz15ee.
Import Qzddf Qz1e76.
Import Qz2c97 Qz1e72.
Import SiteEm Qzfd1 Qzfce Qz441 Qz440 Qz444 Qzee9 Qz2f4 Qz942 Qzfd3 PlacedSites Qzef5 Qz943 HandlerFam3 Qzef4 Qzfd4 Qz2f5 Qzfc5 CoreSites2 Qzfa0 Qzfc0 Qzee1 Qzee5 Qzee4 Qz1be Qzfc6 Qzfc7 Qz944 Qz45b Qz4b Qz5f Qz63 Qz2f9 Qz93e Qz4bf Qz100d Qzfb2 Qzfb1 Qz11f Qzfa8 Qz7f Qz1a6 Qz1a8 Qz106 Qz464 Qzfba Qzfbb Qzfb8 Qzfb9 Qz1a2 Qz51 Qzf9c Qze4 Qze2 Qzf9b Qzfa6 Qz152 Qz2e4 Qz941 Qz64 Qz100e Qz1016 Qz1017 Qz1018 Qz101a Qz3fe Qz3fc Qz3fa Qz7 Qz39b Qz101b Qzfbc Qz1015 Qz1a4 Qza4 Qz100b Qz100c Qzfd2 Qzfcc CoreSites3 Qz49 Qz2a0 Qz100a Qz2b8.
Import Qz18ed.
Import Qz466.
Import Qz4b3.
Import Qz2c89 Qz18d4 Qz18c0 Qz9ff.
Import list rich_list.
Import Qz124f Qz1242 Qz196 Qz976 Qz5e5 Qz50b.
Import Qz2c8a Qz2c8b Qz2c89.
Import Qz2c8d.

Import Qz1250.
Import Qz1e5e Qz1d92 Qz18e4 Qz954 Qze7e Qz484 Qz1918 Qz45b Qzee6 Qz31a Qz40a.
Import Qz1c87 Qz1e6f Qz1e73 Qz4c1 Qz866.
Import Qz1e8c Qz1e86 Qz1e8d.
Import Qz31f.
Import Qz4c7.
Import Qz6c4 Qz6c1 Qz6c0 Qz3d0.
Import Qz1c7b Qz16ac.
Import Qz2f4 Qz436 Qz1d.
Import Qz431 Qz435 Qz400 Qz437 Qz0 Qz5e2 Qz434.
Import Qz441 Qz62f Qz60f Qz5f Qz5f2 Qz5da Qz43c.
Import Qz1e8f Qz1c85 Qz1e8e.
Import Qz2a0 Qz3 Qz1 Qz46 Qz191 Qzc43 Qz17 Qz63 Qz2ff Qz58 Qz50 Qz19d Qz7e Qz684 Qz1a3 Qz162 Qz1a2 Qz8c Qz2b7 Qz4b.
Import Qz5.
Import Qz117e.
Import Qz2a5 Qz2f9 Qz3e.
Import Qz2c9a Qzde9.
Import Qz1e74 Qz2c99.

Import Qz2c9b Qz2c9c Qz2c98 Qz1dc9 Qz2c93 Qz101c.
Import Qz2c78 Qz1de5 Qz1247.
Import Qz2c9d Qz2c9e Qz2c8f Qz2c90 Qz2c91.
Import FunctionalExtensionality PropExtensionality.
Import Qz2c8f.

Import Qz1fe6 Qz6d2 Qz38f Qz17cc Qz18be.
Import Qz2f0 Qz2c9 Qz73e Qz9d5 Qz9c1 Qz2f7 Qz9d6 Qz9df Qz4b9 Qz2ec Qz4b7 Qz2b2 Qz4d0 Qz6d7 Qz2a3 Qz4ba Qz2ee.
Import Qze5 Qz2b4.
Import Qzfdd Qzd06.
Import Qzea5 Qz891.
Import Qz1fe7 Qz9e0 Qzd18.
Import Qzce7 Qzce4 Qzcd2.
Import Qzce5.
Import Qz9f6 Qzcef.

Import Qzd5b.
Import Qz7f.
Import Qza4 Qz3b1 Qz3b5 Qza17 Qz3ac Qz3ab Qz2a6.
Import Qza18 Qza19 Qza1c Qz3c Qz1b.
Import Qzd4c Qzb24 Qzd01 Qz9f3 Qzcf6.
Import Qzd4d Qzd50 Qzd1e Qzd23 Qz9bd Qzd09 Qzcf4 Qzd53.
Import Qz4d1 Qz9ee Qzcdf.
Import Qzae8 Qz9c3 Qzcee.
Import Qz9b6 Qz9d3.
Import Qzcf2 Qz9f2.
Import Qzd54 Qzcf3.
Import Qz2c9f Qz1e44.

Import Qz1e65 Qz1db0 Qz9e2 Qz9e5 Qz5db Qz5d9 Qz1ba7 Qz1ba8.

Import Qz9b3 Qz40a Qz5f2 Qzd58 Qzd56 Qz6b7 Qz634 Qz9b4 Qz8c.
Import Qz1e68 Qz18f8 Qz18a4 Qz1e8c Qz1e73 Qzd68 Qz18f3 Qz19b6 Qz19b8 Qz1757 Qz1a64 Qz67e Qzd6c.
Import Qz1e66 Qz1502 Qz1ee6.

Import Qz1fec.
Import Qz2c74.

Import Qz2c77.
Import Qzd70 Qz161 Qz6b1 Qzde9.
Import Qz2c7c Qz1000 Qzdc8 Qz2c70.
Import Qz2c7e Qz2c7d.
Import Qz2ca0.

Import Qz2ca5 Qz2ce5 Qz2cae Qz2ca3 Qz2ca4.
Import Qz2ce6 Qz2ce8 Qz2ce7.

Import Qz1736 Qz1562 Qz1545 Qz1543 Qz14e9 Qz14be Qz14f2 Qze63 Qzd19 Qzd0d Qz9e3 Qzc2d Qzc30 Qzd66 Qz1444 Qz6b3 Qzd63 Qz889 Qz6b0 Qzd64 Qz6b5 Qzd60 Qz9fd Qz67b Qz9ec Qz183 Qz9b7 Qz39b.
Import Qz17fc Qz1815 Qz1816 Qz1012 Qz1801 Qz14ea Qz5ea Qz1818 Qzdf8 Qz66d.

Import Qz1737 Qzbe7 Qz181f Qz181a Qz3ad Qz1557 ProtectedGlobal Qz2a5 Qz1741 Qz516.
Import Qz1824 Qzbe9 Qz181e Qz16cc Qzbe8 Qz1094 Qz65 Qz4c Qzc7e Qz17f7 Qz17dc Qz34f.
Import Qz1825 Qz1826 Qz184d Qzd24.
Import Qz1874 Qz1875 Qz186c Qz1870 Qz19c.
Import Qz1879 Qz186e Qzc2c Qz186d Qz186f Qz2f9.
Import Qz187e Qz1888 Qz1871 Qz464 Qzc9f Qz12dd Qz100d Qz16a0 Qz65a Qz659 Qz109f Qz196.
Import Qz1889.
Import Qz188a Qz146f.
Import Qz188d Qz1569 Qz184b.
Import Qz2ce9 Qz2cfd Qz2cff Qz1873 Qzd59 Qz99a Qz1820 Qz1878.
Import Qz2d01.
Import Qz2d02 Qz1740 Qz1991 Qz1837 Qzd5e Qzcdb Qz184e.
Import Qz1866 Qz1867 Qz185d.
Import Qz188e Qz1819 Qz2d03.

Import Qz1823 Qzd57.
Import Qz2d04 Qz184f Qz2d05.
Import Qz2d06.
Import Qz2d08 Qzf0b.

Import Qz2cf5 Qz21fc Qz1830 Qzd2f Qz156a Qzced Qz220b.
Import Qzb38.
Import Qz437 Qz431 Qz93e Qzce6 Qzd22 Qzd20 Qz173b Qz173c Qzd55 Qza01.
Import Qz50 Qz14f6 Qz173d Qz1472.
Import Qzd6e Qzd95 Qz684 Qz63 Qz242 Qz195 Qz5f5.
Import Qz1564 Qz60 Qz2a0.

Import Qz2d00.

Import Qz187d Qz2d10 Qz2d11 Qz1880.
Import Qz2d1b Qz1883 Qz2cf2.
Import Qz2d0a Qz2d09.
Import Qz189b Qz1817 Qz1551 Qzde7 Qzd6a Qzd62 Qz154e Qz436 Qz162 Qz630 Qz3a5 Qz13e7 Qz1 Qz22 Qz19d.
Import Qz13e5 Qz1e1f.
Import Qz751 Qz1853 Qz189a Qz4b.
Import Qz18ad Qz1822 Qzd77 Qzd6b.
Import Qzdc9 Qzdb.
Import Qz1fe9.
Import Qz1fea Qz1852.
Import Qz2d1c Qz2d1d Qz2d1e.
Import Qz2d1f Qz1ad2.
Import Qz173e Qz14f7 Qzd5c.
Import Qz3 Qz5 Qz7e Qzc93 Qz1c7 Qz10 Qzc Qz51 Qzfd7 Qz2f4 Qz2ff Qz17 Qz5f Qz62f Qz60f Qz5da Qz29d Qz46 Qz99b Qz1a3 Qz1d.
Import Qz19aa Qzc7f Qzc79 Qz9ff Qz6e2 Qzf Qz31c Qz2f5.
Import Qzc7a Qzc7c Qz4be Qz46c Qz3a6.
Import Qz248 Qz46b Qz2775 Qz181c Qz181b Qz2c8 Qz249 Qz31f.
Import Qz173f Qz1565 Qz996 Qz19b Qz191 Qz4da Qz1a2.

Import Qz7f Qz3ad Qz49 Qz5f Qz3a8 Qzbe9 Qz65.
Import Qz4bf.
Import Qzc79 Qzc7c Qz14f6 Qzf Qz46c.
Import Qz17fb Qz1740 Qz173e Qz173d.
Import Qz2d20 Qz2d21.
Import Qz188d Qz220b.
Import Qz2cf9 Qz2d22 Qz2cf2.
Import Qz2d40 Qz2f4 Qz1569.
Import Qz2d42 Qz2d43.
Import Qz2d2e.
Import Qz2d51 Qz2d52 Qz2d45 Qzee4 Qz943 Qz1853.
Import Qz1875 Qz1823.
Import Qz2d3d Qz2d3c.
Import Qz2cff Qz1873 Qzd59 Qzcff Qz2d2c.

Import Qz2d3e.
Import Qz8c Qz9b4.
Import Qz2d0a Qz2d09.


Import Qz189a.
Import Qz2d3b Qzc7a Qz3a6 Qz2204 Qz2d41.
Import Qz2d56 Qz2d58 Qz2d57.




Import Qz2d06.
Import Qz2d67 Qz2d55 Qz2d54.
Import Qz2d69 Qz2d6a.
Import Qz1596 Qzd46 Qz1113 Qz9bc Qz9be Qzd05 Qz99a.
Import Qz12ec Qzea6.
Import Qz248.

Import Qz516 Qz220c Qz1876 Qz511 Qz2f5 Qz51.
Import Qz1877 Qz52.
Import Qz2a0 Qzc98 Qzc95.
Import Qzcd2 Qzcdb Qza01.
Import Qz2d68 Qz4be Qz10dc.
Import Qzc7f Qz19a6.
Import Qz2d6b Qz2d6c Qz2776.
Import Qz2d6d Qz2d6e Qz19a8.

Import Qz112e Qz1306 Qz1827 Qz1837 Qz46 Qz1830.
Import Qz1821 Qz183b Qz17f7 Qz10c0 Qzc7e Qzd5e.
Import Qz183d Qz184a Qz1849 Qz10a8 Qzd4b.
Import Qz184c Qz181d.
Import Qz184e Qzc30 Qz6b0 Qzc2d Qz6b1 Qz6b5.
Import Qzce4 Qzce5 Qz50.
Import Qzce6 Qzcf4 Qzd01 Qzd02 Qz9ff.
Import Qzd20 Qz17e2 Qzd6e Qzd55 Qzd5a Qzd27 Qzd24 Qzcef.
Import Qz14f7 Qzd5c Qzdb.
Import Qz184b.
Import Qzde9 Qz1fe9 Qz2d70.
Import Qz2d71.
Import Qzd68 Qz18ad.
Import Qz18f8 Qz18b1 Qz2d72 Qz2dac Qzd6b.
Import Qzfe3 Qz2db5 Qz2dad Qz10a2 Qz39b.
Import Qz1e21 Qz1e22 Qz1e2c.
Import Qz2db8 Qz2dbb Qz2dc1 Qz2d6f Qz17e3 Qz2dc2.
Import Qz19ad Qz18be Qz18f7 Qz2f0 Qz5f6 Qz18b8.
Import Qz2d59 Qz2dc7 Qz2dc8 Qz5f5 Qz2dc9.
Import Qz1fe1 Qz1e41 Qz6de.
Import Qz2d5f Qz18c6.
Import Qz15b5 Qz2d50.
Import Qz4b8 Qz2dca Qz1fea Qz2d66 Qz19a5 Qzc2f.
Import Qz19a3 Qz2d62 Qz2d64 Qz2d65 Qz2d53 Qz19ac Qz2210 Qz19a9 Qz184d Qz19b Qz220a Qz1819 Qz2d3f Qz2d2f Qz2d44 Qz1870 Qz19a4 Qz996 Qz2ce9 Qz7e Qz19d Qz1d Qz1 Qz5 Qz3 Qz1e18 Qz17 Qz2ff Qz1a3 Qz22 Qz437 Qz751 Qz1820 Qz191 Qz17dc Qzfd7 Qz9ec Qzdf9 Qz67b Qz156a Qz750 Qzfdc Qz220d Qz31f Qz4b Qz162 Qz1565 Qz1a2 Qz60f Qz436 Qzd8a Qz1c7 Qz2209 Qz2d61 Qzced Qzd57 Qzd6a.
Import Qz31c Qz198c Qz220f Qz34f Qz99b Qz29d Qz46b Qz1879.
Import Qz2d05 Qz1822 Qz9fd Qz1736 Qz1444 Qz184f.
Import List.
Import Qz19a3 Qz3a6 Qz17fb Qz14f7 Qzc7a Qz173d Qz173e.
Import Qz19a5 Qzce4 Qzd5e Qzcdb Qzc2f Qz1822 Qz1596.
Import Qz19a6 Qz19a7 Qzd6e Qzcff Qz996 Qz173c Qzd20 Qz17e3 Qz112e Qz9b4 Qz1740 Qz248 Qz8c Qz684 Qza01.
Import Qz1561 Qz154e Qzd62 Qz1551 Qzd6b Qzd77 Qz993 Qz994 Qz50 Qz183.
Import Qz1577 Qz9b7 Qzcfa Qz6b3 Qz992 Qz6b1 Qzd76 Qz1444 Qzd65 Qzd75 Qzd82 Qz39b Qz1562 Qz1560 Qzc2d.
Import Qzd64 Qzd66 Qz889 Qz6b5 Qz9fa Qz9f7 Qzd60 Qz972 Qzd54 Qzd5c Qzefd Qz6b0 Qz7f.
Import Qzd63 Qzc30 Qz9fd Qz9ec Qz67d Qz9fc Qz67b Qz66d.
Import Qz1736 Qz1dd8 Qz973 Qzd6c Qzd6a.
Import Qz2d3f Qz19a9 Qz2d63 Qz19a4 Qz184e Qz184f.
Import Qz2d64 Qz2d0a Qz2d09.
Import Qz2d66 Qz2dcb.
Import Qz1565 Qz1 Qz1012 Qzb38 Qz1820 Qz17dc Qz191 Qz4be Qz511 Qz16cd Qzbe8 Qz21fc Qzd2f Qz5f Qzc8d Qz2204 Qz3d Qz5 Qz3 Qzdb Qz3a1 Qz46 Qzbe9 Qzbe7.
Import Qz2d41 Qz39f Qz398 Qz391.
Import Qz2d42 Qz220a Qz2d3a Qz2202 Qz2203 Qz745 Qz750 Qz751 Qz21fe Qz2209 Qz752 Qz74c Qz2200 Qz2208 Qz2d43 Qz62f Qz2f4 Qz19b Qz198c Qz2d38 Qz195.
Import Qz441 Qz43c Qz159 Qz19d Qz4b.
Import Qz2d52 Qz2d50 Qz2d45 Qz189b Qz1853 Qz15b5 Qz943 Qz2b8.
Import Qz2d55 Qz2d53 Qz2d54.

Import Qz2dcd Qzced.
Import Qz2a0 Qz2210 Qz21ed Qzfd7 Qz2f5 Qz516 Qz437 Qz2212 Qz19ac Qz21f4 Qz436 Qz22 Qz31c Qz99a Qzd57 Qz220e Qz17 Qz2ff Qz60f Qz7e Qz10dc Qz1a3 Qz1d Qz6b7 Qz162 Qz1a2.
Import Qzc7f Qz19a8.
Import Qz2d62 Qz1c7.
Import Qz2dcc Qz2dce.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Opaque guestAst guest_table.

(* The beneficiary allocation and Warm with kloop_word in place of the global system environment word. *)
Theorem guarded_beneficiary_allocation_reach_k input ctxt s0 k first en m e u lower bs pl rows n bo arr ws array:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let guard:=guarded_transaction_state first bo arr pl rows n bs ws in
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
returning_environment_word start (lower+1) ->kloop_word start (lower+1) ->
(forall init,reached Qz1d.entry_call start (Seq tx_loop tx_loop_tail)init ->guard init) ->
(forall x z r,reached Qz1d.entry_call start tx_body x ->evaluate(tx_body,x)=(Some(panSem.Return r),z) ->
lower+1<=clock z ->guard x ->guard z) ->
(forall iter,lower<=clock iter ->reached Qz1d.entry_call start tx_iteration iter ->iteration_input_bounded iter) ->
reached Qz1d.entry_call start tx_body en ->
evaluate(Qz996.fresh_tx_call,en)=(None,m) ->
caller_path environment_mark environment_allocation e(transaction_after_fresh false)m ->
caller_path array_mark address_array_allocation u environment_allocation e ->lower<=clock u ->heap_ptr_at u array ->
mapped first ->encoded_descriptor_seed start first bo arr ->w2n ws+8<=w2n bs ->w2n sponge_frontier<=w2n bs ->
88<=w2n bs ->w2n bs+80<=w2n(block_key_address bs) ->w2n(block_key_address bs)+52<=w2n bo ->w2n bo<=w2n arr ->
block_environment_rows en bs bo ->reservation_beneficiary u array.
Proof.
intros D start guard U P Ret KW Init Prior Input At Fresh Path Au Time Hp Mf Seed Low Sponge BaseBs KeyLo KeyHi Arr Rows.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
assert(ToM:reached tx_body en(transaction_after_fresh false)m)by(eapply reached_child;[apply reached_root|apply seq_right_run;exact Fresh]).
pose proof(reached_trans _ _ _ _ _ _ ToM(cut_path_reaches _ _ _ _ _ Path))as ToE.
pose proof(reached_trans _ _ _ _ _ _ ToE(cut_path_reaches _ _ _ _ _ Au))as ToU.
pose proof(path_clock_bound _ _ _ _ (cut_path_reaches _ _ _ _ _ Au))as Tu.
destruct(guarded_beneficiary_environment_reach input ctxt s0 k first en m e lower bs pl rows n bo arr ws
D U P Init Prior Input At Fresh Path ltac:(lia) Mf Seed Low Sponge BaseBs KeyLo KeyHi Arr Rows)
as(_ & _ & be & he & Ke & _ & Before & He & HeCap & Loc).
destruct(raised_transaction_cut _ _ _ U P)as(Up & Spair).
destruct(entry_beneficiary_word_k input ctxt s0 k (lower+1) en D Up Spair Ret KW At
ltac:(pose proof(fresh_call_strict_clock _ _ Fresh);pose proof(path_clock_bound _ _ _ _ (cut_path_reaches _ _ _ _ _ Path));lia))
as(env & output0 & ben & Word0 & BenLo & BenHi & _ & Names).
destruct(Names _ _ ToU)as(En & Out & _);destruct(Loc _ _ ToU)as(En0 & Out0 & _).
rewrite En0 in En;injection En as <-;rewrite Out0 in Out;injection Out as <-.
set(a:=(be+n2w 32)%w)in *.
pose proof(environment_to_array_cell start e u a he M (reached_trans _ _ _ _ _ _ At ToE) Au He Before HeCap)as Ku.
destruct(block_record_above_sponge _ _ start u lower address_allocation_after_record M (declaration_base _ _ _ D) U P (reached_trans _ _ _ _ _ _ At ToU) Time)
as(output & top & BoU & Htop & _ & Limit).
destruct(Loc _ _ ToU)as(BeU & Output & _);rewrite Output in BoU;injection BoU as <-.
unfold heap_ptr_at in Hp;rewrite Hp in Htop;injection Htop as <-.
exists be,ben;split;[exact BeU|split;[change(memory u a=Word ben);rewrite Ku,Ke;exact Word0|split;[exact BenLo|lia]]].
Qed.

Theorem guarded_warm_k input ctxt s0 k(first:state 64 HostMemory.HostMemory)lower bs pl rows n bo arr ws:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let guard:=guarded_transaction_state first bo arr pl rows n bs ws in
let inv:=transaction_request_invariant bo arr pl rows n bs(fun c=>c=ws)(F:=HostMemory.HostMemory) in
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
returning_environment_word start(lower+1) ->kloop_word start(lower+1) ->
(forall init,reached Qz1d.entry_call start(Seq tx_loop tx_loop_tail)init ->guard init) ->
(forall u v r,reached Qz1d.entry_call start tx_body u ->evaluate(tx_body,u)=(Some(panSem.Return r),v) ->lower+1<=clock v ->guard u ->guard v) ->
(forall iter,lower<=clock iter ->reached Qz1d.entry_call start tx_iteration iter ->iteration_input_bounded iter) ->
mapped first ->encoded_descriptor_seed start first bo arr ->w2n ws+8<=w2n bs ->w2n sponge_frontier<=w2n bs ->88<=w2n bs ->
w2n bs+80<=w2n(block_key_address bs) ->w2n(block_key_address bs)+52<=w2n bo ->w2n bs+80<=w2n bo ->w2n bo<=w2n arr ->
w2n(block_key_address bs)+64<=w2n arr+128 ->
(forall pre,reached Qz1d.entry_call start tx_body pre ->lower+1<=clock pre ->inv pre ->block_environment_rows pre bs bo) ->
forall pre mid e a mv,reached Qz1d.entry_call start tx_body pre ->inv pre ->evaluate(Qz996.fresh_tx_call,pre)=(None,mid) ->
caller_path environment_mark environment_allocation e(transaction_after_fresh false)mid ->lower<=clock e ->
caller_path mark_msg msg_node a environment_allocation e ->caller_path mark_msg msg_node a(transaction_after_fresh false)mid ->
lower<=clock a ->heap_ptr_at a mv ->w2n mv<=w2n heap_limit ->warming_anchor_inputs a /\environment_recipient_seed e.
Proof.
intros D start guard inv U P RetAt KW Init Body Input Mf Seed Low Sponge Bs88 BeforeKey KeyBound BsBo BoArr Code EnvRows
pre mid e a mv At Ipre Fresh Path TimeE Msg MsgMid TimeA Ha Limit.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_clock_bound _ _ _ _ (cut_path_reaches _ _ _ _ _ Path))as Tm.
pose proof(evaluate_clock _ _ _ _ Fresh)as Tf.
destruct(guarded_environment_layout_reach input ctxt s0 k first pre mid e lower bs pl rows n bo arr ws
D U P Init Body Input At Fresh Path TimeE Mf Seed Low Sponge BsBo BoArr Code)
as(Gap & RowsE & Kept & RecipientSeed & tx & ts & Name & Ne & H & Ts & Keep & Keys & Band).
split;[|exact RecipientSeed].
assert(Mid:reached Qz1d.entry_call start(transaction_after_fresh false)mid)
by(eapply reached_child;[exact At|apply seq_right_run;exact Fresh]).
pose proof(EnvRows pre At ltac:(pose proof(fresh_call_strict_clock _ _ Fresh);lia) Ipre)as GapPre.
refine(initialized_warming_anchor input ctxt s0 k pre e a lower tx ts mv D U P Input At ltac:(lia) Name H
(reached_trans _ _ _ _ _ _ Mid(cut_path_reaches _ _ _ _ _ Path))Ne Keys Band Keep Msg TimeA Ha Limit _).
intros u array Ou Hp.
destruct(split_caller_path _ _ _ _ _ _ _ Msg(proj1 lr_checks))as(other & Early & Tail).
pose proof(caller_path_deterministic _ _ other u _ _ Early Ou)as ->.
exact(guarded_beneficiary_allocation_reach_k input ctxt s0 k first pre mid e u lower bs pl rows n bo arr ws array
D U P RetAt KW Init Body Input At Fresh Path Ou
ltac:(pose proof(path_clock_bound _ _ _ _ (cut_path_reaches _ _ _ _ _ Tail));lia)
Hp Mf Seed Low Sponge Bs88 BeforeKey KeyBound BoArr GapPre).
Qed.
End Qz2dcf.

Module Qz2dd0.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Qzdb Qze58 Qz3 Qz46 Qz1305 Qz16fd Qzd64 Qz1158 Qz17 Qz60f Qz996 Qz7e Qzdea Qz5 Qz1d Qz6b0 Qz9b5 Qzcff Qz162 Qz889 Qze55 Qz189c Qz4b.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import lemmas.
Import panLang.
Import Parameters.
Import alignment.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Local Abbreviation getcode:=(function_body guestFn_get_code).
Theorem fresh_caller_links {F}(start s t:state 64 F)lower:
mapped start ->base_addr start=n2w sourceBase ->
reached Qz1d.entry_call start Qz996.fresh_tx_call s ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
lower<=clock s ->evaluate(Qz996.fresh_tx_call,s)=(None,t) ->
(forall bs h,FLOOKUP(globals s)(strlit "bs")=Some(ValWord bs) ->heap_ptr_at s h ->
sourceBase<=w2n bs /\w2n bs+80<=w2n h /\linked_block_index s bs) ->
caller_table_links t.
Proof.
intros M B At U P Time Run Prior bs tx BG TG.
destruct(fresh_call_block_frame start s t lower M B At U P Time Run)as(base & H & Ts & G & Dom & Byte & Mem).
rewrite TG in Ts;injection Ts as <-;rewrite G in BG.
destruct(Prior bs tx BG H)as(Low & Above & h & r & Hr & (D & Cell) & R & W).
unfold heap_ptr_at in Hr;rewrite H in Hr;injection Hr as <-.
destruct(fresh_record_geometry start s t M B At Run)as(owner & stop & _ & Floor & Tx & Ptr & A & Cap & Rows).
rewrite TG in Tx;injection Tx as <-.
destruct(returning_fresh_transaction_fields_after_record start s t M B At Run)as(owner & Tx & Fl).
rewrite TG in Tx;injection Tx as <-.
split;[exact Fl|split].
- intros spec I.
destruct(ordered_linked_row t tx (heap_next tx(n2w 72)) stop stop tx_rows spec ltac:(lia)
(N.le_refl _) (tx_row_compatible _ I) I Rows)as(q & Sq & Tq & _).
exists stop,q;exact(conj Ptr(conj(proj2 Sq)Tq)).
- exists stop,r;split;[exact Ptr|split;[split;[now rewrite Dom|]|split;[|exact W]]].
+ unfold sourceBase in Low;unfold gas_cell in *;rewrite Mem;[exact Cell| |];rewrite frame_slot_offset by(pose proof(w2n_lt tx);lia);lia.
+ apply(widen_truncate_row t tx stop r ltac:(lia));apply(truncate_row_segments s t tx r R Dom Byte).
intros b len x Seg [L End];pose proof(proj1 R)as(Base & Width & Str & Contents).
destruct(reusable_table_contents_segments s tx _ _ _ _ Contents Base Str b len Seg)as(Lb & _ & Roof).
apply Mem;lia.
Qed.
End Qz2dd0.

Module Qz2dd1.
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
Import Qzd6a Qz1823 Qzd62 Qz17dc Qzdb Qz14f7 Qz751 Qz184d Qz436 Qz2dd0 Qz31c Qz1158 Qz191 Qz17 Qz60f Qz1565 Qz996 Qz7e Qz184b Qz5 Qz1d Qz162 Qz1a2 Qz173e Qz189c.
Open Scope N_scope.
Local Opaque guestAst guest_table.

(* ordinary_prefix_layout_reach also exporting the warm links at 152/160 (shared Ca/links producer). *)

Import alignment.
Definition admission_index_path (start pre m e first:state 64 HostMemory.HostMemory)
lower bs pl rows n bo arr ws (cells:word 64->Prop):Prop:=
reached Qz1d.entry_call start tx_body pre /\
evaluate(Qz996.fresh_tx_call,pre)=(None,m) /\
caller_path environment_mark environment_allocation e (transaction_after_fresh false)m /\lower<=clock e /\
mapped first /\prior_withdrawal_catalog first bo arr pl rows n bs ws /\receipt_catalog_seed start first bs pl rows n bo arr /\
encoded_descriptor_seed start first bo arr /\w2n sponge_frontier<=w2n pl /\
(exists c,cells c) /\(forall c,cells c ->w2n c+8<=w2n bs) /\
transaction_request_invariant bo arr pl rows n bs cells pre /\
gas_cell m bo 24=gas_cell first bo 24 /\
(forall tx log buf,active_block_transaction_tables m bs pl rows n bo arr tx log(BuilderKeyBuffer buf) ->
active_receipt_gap m bs pl rows n bo arr tx log(BuilderKeyBuffer buf)).

Theorem admission_fresh_index start pre m e first lower bs pl rows n bo arr ws cells:
mapped start ->base_addr start=n2w sourceBase ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
admission_index_path start pre m e first lower bs pl rows n bo arr ws cells ->
linked_block_index pre bs ->caller_table_links m.
Proof.
intros M B U P (At & Fresh & Path & Time & _ & _ & _ & _ & Sponge & (c & C) & _ & (_ & Cats) & _) Link.
assert(Fsite:reached Qz1d.entry_call start Qz996.fresh_tx_call pre)
by(eapply reached_child;[exact At|apply seq_left_run]).
assert(Cut:lower<=clock pre)by( pose proof(path_clock_bound _ _ _ _ (cut_path_reaches _ _ _ _ _ Path));pose proof(evaluate_clock _ _ _ _ Fresh);lia).
apply(fresh_caller_links start pre m lower M B Fsite U P Cut Fresh).
intros block h Bg H.
destruct(Cats c C)as((Bg0 & _ & Pl & _) & _ & (hp & log & buf & items & r & Ptr & _ & _ & _ & _ & _ & _ & _ & _ & Bounds & _) & _).
rewrite Bg0 in Bg;injection Bg as <-.
unfold heap_ptr_at in Ptr,H;rewrite Ptr in H;injection H as <-.
assert(Base:sourceBase<=w2n sponge_frontier)by(vm_compute;discriminate).
pose proof(Bounds bs 80 (or_introl(conj eq_refl eq_refl)))as(_ & _ & End).
split;[lia|exact(conj End Link)].
Qed.
End Qz2dd1.

Module Qz2dd2.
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
Import Qz15b5 Qzb38 Qzdb Qz1 Qz751 Qz1853 Qz191 Qz1565 Qzd77 Qz19b Qzf0b Qz5 Qz1820 Qz256b Qz2d06.
Open Scope N_scope.
Local Opaque guestAst guest_table.

(* ordinary_prefix_layout_reach also exporting the warm links at 152/160 (shared Ca/links producer). *)

Import alignment.
Local Example sender_after_environment:
spine_slot mark_msg (strlit "sender") environment_allocation=true /\
spine_slot process_message_binding (strlit "sender") msg_node=true.
Proof. vm_compute;split;reflexivity. Qed.

Lemma sender_local_at_invoke {F}(m e site:state 64 F):
caller_path environment_mark environment_allocation e(transaction_after_fresh false)m ->
caller_path process_message_binding invoke_message site(transaction_after_fresh false)m ->
FLOOKUP(locals site)(strlit "sender")=FLOOKUP(locals e)(strlit "sender").
Proof.
intros ToE Path.
destruct(split_caller_path mark_msg process_message_binding _ _ _ _ _ Path(proj1 ordinary_message_cuts))as(a & ToA & After).
destruct(split_caller_path environment_mark mark_msg _ _ _ _ _ ToA(proj2 ordinary_message_cuts))as(e0 & Env & Tail).
pose proof(caller_path_deterministic _ _ _ _ _ _ Env ToE)as ->.
exact(eq_trans(spine_slot_sound _ _ _ _ _ _ After(proj2 sender_after_environment))
(spine_slot_sound _ _ _ _ _ _ Tail(proj1 sender_after_environment))).
Qed.

Definition sender_reservation {F}(site:state 64 F):=
exists bs tx msg fence first key,
FLOOKUP(globals site)(strlit "bs")=Some(ValWord bs) /\
FLOOKUP(globals site)(strlit "ts")=Some(ValWord tx) /\
has_word site(strlit "m")msg /\has_word site(strlit "sender")key /\
gas_cell site msg 16=Word key /\reserved_address_key site bs tx msg fence first key.

Lemma reserve_sender_at_invoke {F}(site:state 64 F)bs tx msg fence first key owns:
message_tables_owning site bs tx msg fence first owns ->owns key 24 ->aligned 3 key ->
has_word site(strlit "m")msg ->has_word site(strlit "sender")key ->
gas_cell site msg 16=Word key ->sender_reservation site.
Proof.
intros Tables Region Align M Name Cell.
pose proof Tables as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & B & T & _).
exists bs,tx,msg,fence,first,key.
refine(conj B(conj T(conj M(conj Name(conj Cell(conj Align _)))))).
exists owns;exact(conj(seed_owned_runtime_tables site bs tx msg fence first owns Tables) Region).
Qed.
End Qz2dd2.

Module Qz2dd3.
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
Import Qz1991 Qzcdb Qz17dc Qzb38 Qz2d03 Qzdb Qz1 Qz1866 Qz14f7 Qz184f Qz437 Qz751 Qz184d Qz1853 Qz436 Qz46 Qz22 Qz31c Qz1837 Qz191 Qz17 Qz2d0a Qz2d1c Qz189b Qz184e Qz173f Qz2d1f Qz60f Qz1565 Qz19d Qz996 Qz7e Qz184b Qz19b Qz1a3 Qz5 Qz188e Qz1883 Qz1d Qz162 Qz1a2 Qz173e Qz2d1d Qz1ad2 Qz189a Qz2d08 Qz2d06 Qz2d05 Qz1fea Qz2d04 Qz4b.
Open Scope N_scope.
Local Opaque guestAst guest_table.

(* ordinary_prefix_layout_reach also exporting the warm links at 152/160 (shared Ca/links producer). *)

Import alignment.
Import Qz189c Qz2dd1.
Definition sender_aligned_at {F}(sc:state 64 F):Prop:=
forall msg key,has_word sc(strlit "m")msg ->gas_cell sc msg 16=Word key ->aligned 3 key.

Import Qz2dd2.
Definition sender_at_invocation (start site:state 64 HostMemory.HostMemory)lower:=
sender_aligned_at site /\
exists e,reached Qz1d.entry_call start environment_allocation e /\
reached environment_allocation e invoke_message site /\lower<=clock e /\
(caller_table_links e ->caller_table_links site) /\
sender_reservation site /\
exists pre m first bs pl rows n bo arr ws cells,
admission_index_path start pre m e first lower bs pl rows n bo arr ws cells.

Theorem ordinary_prefix_sender_reach input ctxt s0 k b first lower bs pl rows n bo arr ws cells:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let inv:=transaction_request_invariant bo arr pl rows n bs cells (F:=HostMemory.HostMemory) in
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
reached Qz1d.entry_call start beacon_call_site b ->lower<=clock b ->has_word b(strlit "pl")pl ->
mapped first ->prior_withdrawal_catalog first bo arr pl rows n bs ws ->receipt_catalog_seed start first bs pl rows n bo arr ->
encoded_descriptor_seed start first bo arr ->(exists c,cells c) ->(forall c,cells c ->w2n c+8<=w2n bs) ->
(forall pre mid e a mv,reached Qz1d.entry_call start tx_body pre ->inv pre ->evaluate(Qz996.fresh_tx_call,pre)=(None,mid) ->
caller_path environment_mark environment_allocation e(transaction_after_fresh false)mid ->lower<=clock e ->
caller_path mark_msg msg_node a environment_allocation e ->caller_path mark_msg msg_node a(transaction_after_fresh false)mid ->
lower<=clock a ->heap_ptr_at a mv ->w2n mv<=w2n heap_limit ->warming_anchor_inputs a /\environment_recipient_seed e) ->
forall pre m site,reached Qz1d.entry_call start tx_body pre ->inv pre ->
gas_cell pre bo 24=gas_cell first bo 24 /\block_receipt_rows pre bs bo arr ->
evaluate(Qz996.fresh_tx_call,pre)=(None,m) ->
caller_path process_message_binding invoke_message site(transaction_after_fresh false)m ->
lower<=clock site ->
inv m ->ordinary_fresh_tables bo arr pl rows n bs cells m ->
(forall msg,has_word site(strlit "m")msg ->warm_link_at site msg 152 /\warm_link_at site msg 160) /\
inv site /\ ((forall e,caller_path environment_mark environment_allocation e(transaction_after_fresh false)m ->
lower<=clock e ->block_receipt_rows e bs bo arr) ->block_receipt_rows site bs bo arr) /\exists e,caller_path environment_mark environment_allocation e(transaction_after_fresh false)m /\
lower<=clock e /\warming_state_frame e site /\gas_cell site bo 24=gas_cell e bo 24 /\
(forall h x,heap_ptr_at e h ->w2n sponge_frontier<=w2n x ->w2n x+8<=w2n h ->memory site x=memory e x) /\
(forall prop,represented_rows e bs prop ->represented_rows site bs prop) /\
(forall protected,88<=w2n protected ->w2n protected<=w2n arr ->
(environment_protects_interval e bs pl rows n bo arr protected /\environment_recipient_seed e /\environment_input_recipient e bs) ->
creation_count_source e lower ->forall c,cells c ->sender_at_invocation start site lower).

Proof.
intros D start inv U P Beacon Cut Name Mf Catalog Receipt Seed Cells Low Warm.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(beacon_payload_digits input ctxt s0 k b lower pl D U P Beacon Cut Name)as Digits.
destruct(initialized_beacon_spans input ctxt s0 k b lower D U P Cut Beacon)as(other & hdr & block & count & _ & Nib & Sponge & Pl & _).
unfold has_word in Name,Pl;rewrite Name in Pl;injection Pl as <-.
intros pre m site At Initial ReceiptPre Fresh Path TimeS Im Tables.
assert(Mid:reached Qz1d.entry_call start(transaction_after_fresh false)m)
by(eapply reached_child;[exact At|apply seq_right_run;exact Fresh]).
pose proof Receipt as(pub & rcs & receipt_count & _ & _ & _ & Order & Before & RcEnd & _).
destruct ReceiptPre as(PtrPre & SepPre).
pose proof Cells as(c & C);pose proof Initial as(_ & Cats).
assert(Fsite:reached Qz1d.entry_call start Qz996.fresh_tx_call pre)
by(eapply reached_child;[exact At|apply seq_left_run]).
destruct(ordinary_fresh_receipt_guards start pre m lower bs pl rows n bo arr c M (declaration_base _ _ _ D) U P
ltac:(pose proof(path_clock_bound _ _ _ _ (cut_path_reaches _ _ _ _ _ Path));pose proof(evaluate_clock _ _ _ _ Fresh);lia) Fsite Fresh(Cats c C) SepPre)as(Keep & Gap).
pose proof(eq_trans Keep PtrPre)as Ptr.
set(slot:=(bo+n2w 24)%w).
assert(Slot:w2n slot=w2n bo+24).
{ unfold slot;apply frame_slot_offset;pose proof(proj1 Initial)as(hp & buf & bs0 & tab & _ & _ & _ & Bound & _);pose proof(w2n_lt arr);lia. }
set(watch:=fun (e:state 64 HostMemory.HostMemory)(x:word 64)=>w2n sponge_frontier<=w2n x /\forall h,heap_ptr_at e h ->w2n x+8<=w2n h).
assert(Hits:forall e a u mv,caller_path environment_mark environment_allocation e(transaction_after_fresh false)m ->
lower<=clock e ->caller_path mark_msg msg_node a environment_allocation e ->heap_ptr_at a mv ->
(forall h,heap_ptr_at e h ->w2n h<=w2n mv) ->reached msg_node a creation_branch u ->
FLOOKUP(locals u)(strlit "sender")=FLOOKUP(locals a)(strlit "sender") ->
(forall x,88<=w2n x ->w2n x+8<=w2n mv ->memory u x=memory a x) ->
exists key,has_word u(strlit "sender")key /\forall protect,sender_protected_pair u key protect).
{ intros e a u mv EnvPath CutE ToA Ha Bound R Send MemKeep.
destruct(transaction_sender_before_nonce_reach input ctxt s0 k first pre m e lower bs pl rows n bo arr ws cells
D U P At Fresh EnvPath CutE Mf Catalog Receipt Seed Sponge Cells Low Initial Ptr Gap c C)
as(out & p & q & tx & log & buf & dir & floor & key & _ & _ & _ & Tail & Align & _ & Sq & _ & _ & _ & Present & Layout & SB & Lower).
assert(Se:has_word e(strlit "sender")key)by(unfold has_word;rewrite(spine_slot_sound _ _ _ _ _ _ Tail (proj1 environment_sender_slots));exact Sq).
destruct(sender_at_creation start e a u bs pl rows n bo arr tx log buf key mv _ M (declaration_base _ _ _ D)
(reached_trans _ _ _ _ _ _ Mid(cut_path_reaches _ _ _ _ _ EnvPath)) ToA R Bound Send MemKeep Layout (or_intror(conj eq_refl eq_refl))
Align SB ltac:(lia) Se Present)as(Named & Hit).
exists key;split;[exact Named|intro protect;exact(present_sender_pair u tx key _ Hit)]. }
enough(R:(forall msg,has_word site(strlit "m")msg ->warm_link_at site msg 152 /\warm_link_at site msg 160) /\inv site /\((forall e,caller_path environment_mark environment_allocation e(transaction_after_fresh false)m ->
lower<=clock e ->block_receipt_rows e bs bo arr) ->block_receipt_rows site bs bo arr) /\
exists e,caller_path environment_mark environment_allocation e(transaction_after_fresh false)m /\lower<=clock e /\
inv e /\warming_state_frame e site /\warmed_message_at_environment e site /\forall x,watch e x ->memory site x=memory e x).
{ destruct R as(Lk & I & Rows & e & ToE & TimeE & Ie & Data & AtMessage & Preserved);split;[exact Lk|];split;[exact I|split;[exact Rows|exists e;split;[exact ToE|split;[exact TimeE|split;[exact Data|split]]]]].
- apply(Preserved slot);split;[pose proof Catalog as((_ & _ & PlEnd & _) & _);lia|].
intros h H;pose proof(proj2 Ie c C)as(_ & _ & (eh & log & buf & items & r & He & _ & _ & _ & BL & BH & _) & _).
unfold heap_ptr_at in H,He;rewrite H in He;injection He as <-.
pose proof(proj1 Ie)as(h0 & kb & bs0 & tab0 & _ & _ & _ & Bound & _);lia.
- assert(Older:forall h x,heap_ptr_at e h ->w2n sponge_frontier<=w2n x ->w2n x+8<=w2n h ->memory site x=memory e x).
{ intros h x H Floor Room;apply Preserved;split;[exact Floor|].
intros h' H';pose proof(eq_trans(eq_sym H)H')as E;injection E as <-;exact Room. }
split;[exact Older|split].
{ intros prop R0;refine(warming_block_rows e site bs pl rows n bo arr c prop (proj2 Ie c C) _ Data Older R0).
pose proof Catalog as((_ & _ & EndPl & _) & _);lia. }
intros protected LoProtected HiProtected (GapE & RecipientSeed & InBlock) Count d Dd.
destruct(ordinary_transaction_environment_named_reach input ctxt s0 k first pre m e lower bs pl rows n bo arr ws cells
D U P At Fresh ToE TimeE Mf Catalog Receipt Seed Sponge Cells Low Initial Ptr Gap d Dd)
as(tx & log & buf & dir & floor & key & storage & J & B & _ & BufLo & EndB & Floor & _ & SenderQuery & StorageLo & L & Scan & Empty & SenderE & _).
pose proof(cut_path_reaches _ _ _ _ _ Path)as ToSite.
pose proof(cut_path_reaches _ _ _ _ _ ToE)as Env.
assert(LocalSite:reached tx_body pre invoke_message site)
by(eapply reached_trans;[eapply reached_child;[apply reached_root|apply seq_right_run;exact Fresh]|exact ToSite]).
pose proof(path_code _ _ (proj1 M) _ _ At)as PreCode.
pose proof Data as((fence & h & Fence & Limit) & _);pose proof(proj1 L)as Group.
assert(SB:w2n sponge_frontier<=w2n bs)by(pose proof Catalog as((_ & _ & PlEnd & _) & _);lia).
destruct(AtMessage fence Fence RecipientSeed)as(msg & first_table & Named & WarmTables & Value & Origin).
pose proof Data as(_ & _ & Dom & Byte & Globals).
destruct(warmed_admission_sender e site bs pl rows n bo arr tx log buf msg fence first_table _ key L Fence
SenderE SenderQuery Dom Byte ltac:(apply Globals;cbn[List.In decoder_catalog_globals];tauto)
ltac:(apply Globals;left;reflexivity) ltac:(intros x Lo Hi;apply(Older fence x Fence);lia)
WarmTables Origin)as(SenderCell & Query & Owned).

destruct(transaction_sender_before_nonce_reach input ctxt s0 k first pre m e lower bs pl rows n bo arr ws cells
D U P At Fresh ToE TimeE Mf Catalog Receipt Seed Sponge Cells Low Initial Ptr Gap d Dd)
as(out & p & q & tx0 & log0 & buf0 & dir0 & floor0 & key0 & _ & _ & _ & Tail & Align & _ & Sq & _).
assert(Se:has_word e(strlit "sender")key0)by(unfold has_word;rewrite(spine_slot_sound _ _ _ _ _ _ Tail (proj1 environment_sender_slots));exact Sq).
assert(Aligned:aligned 3 key).
{ unfold has_word in SenderE,Se;rewrite SenderE in Se;now injection Se as <-. }
assert(Reserve:sender_reservation site).
{ refine(reserve_sender_at_invoke site bs tx msg fence first_table key _ Owned _ Aligned Named _ SenderCell).
- right;right;auto.
- unfold has_word;rewrite(sender_local_at_invoke m e site ToE Path);exact SenderE. }
split;[|exists e;split;[exact(reached_trans _ _ _ _ _ _ Mid Env)|split;[exact(proj1(proj2 Data))|split;[exact TimeE|]]]].
2:{ split.
2:{ split;[exact Reserve|];exists pre,m,first,bs,pl,rows,n,bo,arr,ws,cells.
exact(conj At(conj Fresh(conj ToE(conj TimeE(conj Mf(conj Catalog(conj Receipt(conj Seed
(conj Sponge(conj Cells(conj Low(conj Initial(conj Ptr Gap))))))))))))). }
apply(warmed_caller_links e site bs pl rows n bo arr tx log _ Group Data).
intros hh x H LowX;apply(Older hh x H);lia. }
intros m0 k0 Nm Cell.
unfold has_word in Nm,Named.
rewrite Named in Nm;injection Nm as <-.
rewrite SenderCell in Cell;now injection Cell as <-. }
assert(InvE:forall e,caller_path environment_mark environment_allocation e(transaction_after_fresh false)m ->lower<=clock e ->inv e).
{ intros e EnvPath CutE;exact(ordinary_initialized_environment_reach input ctxt s0 k first pre m e lower bs pl rows n bo arr ws cells D U P At Fresh EnvPath CutE Mf Catalog Receipt Seed Sponge Cells Low Initial Ptr Gap Digits Nib). }
enough(R:(forall msg,has_word site(strlit "m")msg ->warm_link_at site msg 152 /\warm_link_at site msg 160) /\inv site /\ ((forall e,caller_path environment_mark environment_allocation e(transaction_after_fresh false)m ->
lower<=clock e ->block_receipt_rows e bs bo arr) ->block_receipt_rows site bs bo arr) /\
exists e,caller_path environment_mark environment_allocation e(transaction_after_fresh false)m /\ lower<=clock e /\
warming_state_frame e site /\warmed_message_at_environment e site /\forall x,watch e x ->memory site x=memory e x).
{ destruct R as(Lk & I & Rows & e & E & T & KeepE);exact(conj Lk(conj I(conj Rows(ex_intro _ e(conj E(conj T(conj(InvE e E T)KeepE))))))). }
refine(ordinary_environment_warming_frame_links start m site lower bo arr pl rows n bs cells watch
(fun e h _ _ _ H x W=>conj(proj1 W)(proj2 W h H)) M (declaration_base _ _ _ D)
U P Mid ltac:(pose proof TimeS;lia) Path Cells Sponge ltac:(lia) _ _ _).
- intros e EnvPath CutE.
pose proof(InvE e EnvPath CutE)as Ie.
split;[exact Ie|].
pose proof(proj2 Ie c C)as Cat;pose proof Cat as((_ & _ & PlBs & _) & _).
intros row tab Member RowSlot;pose proof(catalog_table_header_floor e bs pl rows n bo arr c Cat row tab Member RowSlot);lia.
- intros e a mv EnvPath CutE EtoA ToA Ta Ha Limit OrderA.
destruct(Warm pre m e a mv At Initial Fresh EnvPath CutE EtoA ToA Ta Ha Limit)as((CountA & RowsA) & Recipient).
split;[exact CountA|];intros sn s1 tab R Edge Tab.
split;[exact(RowsA sn s1 tab R Edge Tab)|].
exact(warming_recipient_from_environment start e a sn s1 mv tab M (declaration_base _ _ _ D)
(reached_trans _ _ _ _ _ _ Mid(cut_path_reaches _ _ _ _ _ EnvPath)) EtoA Ha Limit OrderA
Recipient R Edge Tab).
- intros e a u mv EnvPath CutE ToA _ Ha Bound R Send MemKeep.
destruct(Hits e a u mv EnvPath CutE ToA Ha Bound R Send MemKeep)as(key & Named & Pair).
exists key;split;[exact Named|split;[apply Pair|intros;apply Pair]].
Qed.
End Qz2dd3.

Module Qz2dd4.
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
Import words.
Import asm.
Import alignment.

Import Qzcdb Qz1c7 Qz17dc Qz1 Qz14f7 Qz437 Qz751 Qz184d Qz1853 Qz436 Qz2d6a Qz2dd3 Qz22 Qz31c Qz2776 Qz198c Qz2d5f Qz191 Qz17 Qz2d0a Qz19a3 Qz60f Qz1565 Qz996 Qz7e Qz184b Qz19b Qz5 Qz1d Qz9ec Qz162 Qz1a2 Qz173e Qz189a Qz2d06 Qz2d05 Qz1fea Qz4b.
Open Scope N_scope.
Local Opaque guestAst guest_table.

(* guarded_sender_site with the environment seeds discharged. *)

Theorem guarded_sender_site input ctxt s0 k b(first:state 64 HostMemory.HostMemory)lower bs pl rows n bo arr ws:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let inv:=transaction_request_invariant bo arr pl rows n bs(fun c=>c=ws)(F:=HostMemory.HostMemory) in
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
reached Qz1d.entry_call start beacon_call_site b ->lower<=clock b ->has_word b(strlit "pl")pl ->
mapped first ->prior_withdrawal_catalog first bo arr pl rows n bs ws ->receipt_catalog_seed start first bs pl rows n bo arr ->
encoded_descriptor_seed start first bo arr ->w2n ws+8<=w2n bs ->88<=w2n bo ->w2n bo<=w2n arr ->
(forall init,reached Qz1d.entry_call start(Seq tx_loop tx_loop_tail)init ->guarded_transaction_state first bo arr pl rows n bs ws init) ->
(forall u v rv,reached Qz1d.entry_call start tx_body u ->evaluate(tx_body,u)=(Some(panSem.Return rv),v) ->
lower<=clock v ->guarded_transaction_state first bo arr pl rows n bs ws u ->guarded_transaction_state first bo arr pl rows n bs ws v) ->
(forall pre mid e a mv,reached Qz1d.entry_call start tx_body pre ->inv pre ->evaluate(Qz996.fresh_tx_call,pre)=(None,mid) ->
caller_path environment_mark environment_allocation e(transaction_after_fresh false)mid ->lower<=clock e ->
caller_path mark_msg msg_node a environment_allocation e ->caller_path mark_msg msg_node a(transaction_after_fresh false)mid ->
lower<=clock a ->heap_ptr_at a mv ->w2n mv<=w2n heap_limit ->warming_anchor_inputs a /\environment_recipient_seed e) ->
(forall pre mid e,reached Qz1d.entry_call start tx_body pre ->inv pre ->evaluate(Qz996.fresh_tx_call,pre)=(None,mid) ->
caller_path environment_mark environment_allocation e(transaction_after_fresh false)mid ->lower<=clock e ->
environment_protects_interval e bs pl rows n bo arr bo /\environment_recipient_seed e /\environment_input_recipient e bs /\creation_count_source e lower) ->
forall sc,reached Qz1d.entry_call start invoke_message sc ->lower<=clock sc ->
sender_at_invocation start sc lower.
Proof.
intros D start inv U P Beacon TimeB Name Mf Catalog Receipt Seed Low BoLo BoArr Init Body Warm EnvS sc Site TimeS.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(declaration_base _ _ _ D)as B.
destruct(invoke_site_origin start sc M Site)as(en & mid & Ren & Fresh & Path).
pose proof(path_clock_bound _ _ _ _ (cut_path_reaches _ _ _ _ _ Path))as Tsm.
pose proof(evaluate_clock _ _ _ _ Fresh)as Tme.
destruct(guarded_transaction_entry start first lower bo arr pl rows n bs ws en M B U P Init Body Ren ltac:(lia))as(Men & Ien & Word & Rows).
destruct(ordinary_fresh_invariant_reach start lower bo arr pl rows n bs(fun c=>c=ws)en mid M B U P Ren Fresh ltac:(lia)
(ex_intro _ ws eq_refl)ltac:(intros c0 ->;exact Low)Ien)as(Im & Tables).
destruct(ordinary_prefix_sender_reach input ctxt s0 k b first lower bs pl rows n bo arr ws(fun c=>c=ws)D U P Beacon TimeB Name
Mf Catalog Receipt Seed(ex_intro _ ws eq_refl)ltac:(intros c0 ->;exact Low)Warm en mid sc Ren Ien(conj Word Rows)Fresh Path TimeS Im Tables)
as(Lk & _ & _ & e & PathE & TimeE & _ & _ & _ & _ & Cat).
destruct(EnvS en mid e Ren Ien Fresh PathE TimeE)as(Prot & RS & IR & Cnt).
exact(Cat bo BoLo BoArr(conj Prot(conj RS IR))Cnt ws eq_refl).
Qed.
Theorem guarded_sender_site_closed input ctxt s0 k b(first:state 64 HostMemory.HostMemory)lower bs pl rows n bo arr ws:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let inv:=transaction_request_invariant bo arr pl rows n bs(fun c=>c=ws)(F:=HostMemory.HostMemory) in
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
reached Qz1d.entry_call start beacon_call_site b ->lower<=clock b ->has_word b(strlit "pl")pl ->
mapped first ->prior_withdrawal_catalog first bo arr pl rows n bs ws ->receipt_catalog_seed start first bs pl rows n bo arr ->
encoded_descriptor_seed start first bo arr ->w2n ws+8<=w2n bs ->88<=w2n bo ->w2n bo<=w2n arr ->
w2n sponge_frontier<=w2n bs ->w2n bs+80<=w2n bo ->w2n(block_key_address bs)+64<=w2n arr+128 ->
(forall init,reached Qz1d.entry_call start(Seq tx_loop tx_loop_tail)init ->guarded_transaction_state first bo arr pl rows n bs ws init) ->
(forall u v rv,reached Qz1d.entry_call start tx_body u ->evaluate(tx_body,u)=(Some(panSem.Return rv),v) ->
lower<=clock v ->guarded_transaction_state first bo arr pl rows n bs ws u ->guarded_transaction_state first bo arr pl rows n bs ws v) ->
(forall iter,lower<=clock iter ->reached Qz1d.entry_call start tx_iteration iter ->iteration_input_bounded iter /\iteration_descriptor_ceiling iter) ->
(forall pre mid e a mv,reached Qz1d.entry_call start tx_body pre ->inv pre ->evaluate(Qz996.fresh_tx_call,pre)=(None,mid) ->
caller_path environment_mark environment_allocation e(transaction_after_fresh false)mid ->lower<=clock e ->
caller_path mark_msg msg_node a environment_allocation e ->caller_path mark_msg msg_node a(transaction_after_fresh false)mid ->
lower<=clock a ->heap_ptr_at a mv ->w2n mv<=w2n heap_limit ->warming_anchor_inputs a /\environment_recipient_seed e) ->
forall sc,reached Qz1d.entry_call start invoke_message sc ->lower<=clock sc ->
sender_at_invocation start sc lower.
Proof.
intros D start inv U P Beacon TimeB Name Mf Catalog Receipt Seed Low BoLo BoArr Sponge BsBo Code Init Body Spans Warm.
apply(guarded_sender_site input ctxt s0 k b first lower bs pl rows n bo arr ws D U P Beacon TimeB Name Mf Catalog Receipt Seed Low BoLo BoArr Init Body Warm).
intros pre mid e Rpre _ Fresh Path Time.
exact(guarded_environment_seeds input ctxt s0 k first lower bs pl rows n bo arr ws D U P Init
(fun u v r Ru Ev Tv Gu=>Body u v r Ru Ev ltac:(lia) Gu)Spans Mf Seed Low Sponge BsBo BoArr Code pre mid e Rpre Fresh Path Time).
Qed.
End Qz2dd4.

Module Qz2dd5.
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
Import Qz5 Qz3 Qz7e Qz17 Qz1d Qz2ff Qz19b Qz1a3 Qz4da Qzc7f Qz10dc Qz1c8 Qz1c7 Qz4be Qz191 Qz51 Qz511 Qz52.
Import alignment.
Import SourceSemantics.
Import Qz19a6 Qz112e Qzce4 Qzcdb Qz19a7 Qz19a3 Qz184e Qz184f Qz173e Qzd55 Qzd20 Qz17e3 Qzd6e Qzcff Qz996 Qz173c Qz14f7 Qz17e2 Qz220c Qz31c Qz60f Qz248 Qz50 Qz1a3 Qz19d Qz162 Qz2a0 Qz684 Qz8c Qz9b4.
Import SourceSemantics Parameters.
Import Qz19a3 Qz3a6 Qz19a4 Qz184f Qz17fb Qz14f7 Qz1565 Qz67b Qz9fd Qzdb Qz162 Qz7e Qz19d Qz17 Qz2ff Qz1a3 Qz60f Qz1a2 Qzc7a Qz1c7 Qz4b Qz173d Qz173e.
Import Qz19a5 Qzce4 Qzd5e Qzcdb Qz184e Qz9ec Qzc2f Qz1822 Qz19b Qz1596 Qz5 Qz3.
Import Qz19a6 Qz10dc Qz19a7 Qzd6e Qzcff Qz996 Qz173c Qzd20 Qz17e3 Qz511 Qz4be Qz112e Qz9b4 Qz1740 Qz1d Qz31c Qz8c Qz684 Qza01.
Import Qz19a8 Qz9ff Qzdf8 Qz437 Qz22.
Import Qz50.
Import Qz248.
Import Qz191.
Import Parameters SourceSemantics.
Import Qz516 Qz19a6 Qz220c Qz1876 Qz511 Qzc7f Qz10dc Qz1c7 Qz4be Qz31c Qzfd7.
Import Qz3c Qz63 Qz52 Qz2f9 Qz4c Qz15d Qz3a7 Qz5f7 Qz70 Qz159 Qz4d.
Import Qz1c8 Qz63a Qz5f5.
Import Qz5f6 Qz5f8.
Import Qzdb Qz93b Qz865 Qzfe0 Qz3e Qz349 Qz34b Qz2f7.
Import Qzb19 Qz464 Qz51 Qz461 Qz4b2 Qz466 Qz45f Qz2b8 Qz2b7.
Import Qzfe4 Qz5dd Qz5dc Qz40a Qz63c.
Import Qz34f.
Import Qzfe7 Qz172.
Import Qz1091 Qz196.
Import Qzfe9 Qz1092 Qz1093 Qzfea Qz29f Qz7f Qzfe8.
Import Qz1094 Qz1096.
Import Qz1097 Qz1098 Qz45b.
Import Qz109d Qz109c Qz109f Qz10a0 Qz10aa Qz6b7.
Import Qz10b3.
Import Qz3 Qz5 Qz7e Qz19d Qz31f Qz46a Qz99a Qz442 Qz2f4 Qz320 Qz6c0 Qzd0f Qzaea Qz9e3 Qz162 Qz1d Qz46 Qz1a3 Qz17 Qz4b8 Qz1 Qza4 Qz39b Qz638.
Import Qzd10 Qz2f0 Qzd13 Qz975 Qz60f Qz5f2 Qz977 Qz63b Qz6c5.
Import Qzfd8 Qz10a4 Qz19b Qz5f Qzfe1 Qz191 Qz248 Qz62f Qz2ff Qz5f9 Qzfe5 Qz634.
Import Qz97b Qz10b5 Qz10a2 Qz10a3 Qz10b4 Qz10ab Qz10a1 Qzfdf Qz65a Qz4b Qz97e Qz2c8 Qz46c Qz631.
Import Qzfdb Qz109e Qzfe2 Qz3a5 Qzfe3 Qz890 Qz2f5 ProtectedGlobal Qz5db Qz5da Qz5d9 Qz5fa Qz1a2.
Import words alignment.
Import Qz3 Qz5 Qz7e Qz2f4 Qz320 Qz6ca Qzd0f Qz4b Qz6c5 Qzfd9 Qzd0e Qz7 Qz6a2 Qz3fa Qz3fc Qz400 Qz436 Qz162 Qz1d Qz46 Qz46a Qz1a3 Qz17 Qz1 Qz39b Qz638 Qz46c.
Import Qzfda Qz10a1 Qz435 Qz5d9 Qz5db Qz5da.
Import Qzfe2 Qz19b Qzb19 Qz191 Qz2c8 Qz248 Qz464 Qz51 Qz461 Qz4b2 Qz466 Qz31f Qz45f Qz2b8 Qz2b7.
Import Qzfe3 Qz3a5 Qz1a2 Qz5fa Qz9d3.
Import Qzfe5 Qz631 Qz630 Qz4b8 Qz2ff.
Import Qzfea Qz10a9.
Import Qzfd7 Qz99b Qz99a Qz9e2 Qz46b Qz6b7 Qz2f5 Qz17e Qza4 Qz19d.
Import alist.
Import option.

Import Qz2a0 Qz3 Qzddd Qz109b Qz39b Qz17 Qz2ff Qz7e Qz50 Qzc2c Qz5 Qz162 Qz1a2 Qz4b.
Import Qz10a3 Qz10a2 Qz10b5 Qz10aa Qz109c.
Import Qz10b7 Qz10b8 Qzfdd Qzaea Qz99a Qzfd7 Qz630 Qzfea Qz1a3 Qz2f5.
Import Qzd59 Qz10ba.
Import Qz3a8 Qz399 Qz684 Qz62f Qz5f Qz5da Qz29d Qz46.
Import Qzd02 Qz10bb Qz10b9 Qzd20.
Import Qz1876 Qz220c.
Import Qz19a9 Qz220e.
Import Qzce4 Qzce6 Qzce5 Qz1877 Qz19d Qz52.
Import Qz2d6c.
Open Scope N_scope.
Local Opaque guestAst guest_table.

Local Lemma open_declaration {F} mark target (u s:state 64 F)k sh e q:
mark(Dec k sh e q)=false ->caller_path mark target u (Dec k sh e q)s ->
exists v,eval s e=Some v /\sh=shape_of v /\caller_path mark target u q(set_var k v s).
Proof. intros No Path;inversion Path;subst;try congruence;eauto. Qed.

(* history_tail_effects with a state_frame-invariant predicate (as loop_prefix_frames). *)
Lemma history_tail_effects_sf {F} root(start fin:state 64 F) target p s (P:state 64 F->Prop):
(forall a b,state_frame b=state_frame a ->P a ->P b) ->
(forall a u v,history_tail_effect a=true ->reached root start a u ->evaluate(a,u)=(None,v) ->clock fin<=clock v ->P u ->P v) ->
caller_path block_tx_spine target fin p s ->history_tail_check p=true ->code s=guest_table ->
reached root start p s ->clock fin<=clock s /\(P s ->P fin).
Proof.
intros Same Effect Way;induction Way;intros Check Code Root.
- split;auto using N.le_refl.
- cbn [history_tail_check]in Check;rewrite H in Check.
destruct(IHWay Check Code (reached_child _ _ _ _ _ _ Root (dec_run _ _ _ _ _ _ H0 H1)))as(Time & Keep).
split;[exact Time|intro Init;apply Keep;exact(Same s (set_var k v s) eq_refl Init)].
- cbn [history_tail_check]in Check;rewrite H in Check;apply andb_true_iff in Check as(Left & Tail).
destruct(IHWay Tail (eq_trans(evaluate_code_invariant _ _ _ _ H0)Code) (reached_child _ _ _ _ _ _ Root (seq_right_run _ _ _ _ H0)))as(Time & Keep).
split;[eapply N.le_trans;[exact Time|exact(evaluate_clock _ _ _ _ H0)]|intro Init;apply Keep].
apply orb_true_iff in Left as[Read|Allowed].
+ eapply Same;[exact(read_only_observation (fun x:state 64 F=>x) no_reads ltac:(intros f Bad;discriminate Bad) _ Read _ _ _ Code H0)|exact Init].
+ eapply Effect;[exact Allowed|eapply reached_child;[exact Root|apply seq_left_run]|exact H0|exact Time|exact Init].
- cbn [history_tail_check]in Check;rewrite H in Check;discriminate Check.
Qed.

(* The joint invariant across the actual system prefix: only the completed beacon and history calls need premises. *)
Theorem joint_prefix_actual input ctxt s0 k b(first initial:state 64 HostMemory.HostMemory)lower bo arr pl rows n bs ws(x:word 64):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let J:=fun s=>guarded_transaction_state first bo arr pl rows n bs ws s /\block_environment_rows s bs bo /\memory s x=memory first x in
mapped start ->base_addr start=n2w sourceBase ->unpaired_releases_from Qz1d.entry_call start lower ->
saved_pair_words Qz1d.entry_call start lower ->88<=w2n bo ->w2n bs<=w2n bo ->w2n x+8<=w2n bo ->w2n bs+72<=w2n x ->
reached Qz1d.entry_call start beacon_call_site b ->state_frame first=state_frame b ->J first ->
(forall bret,evaluate(beacon_call,b)=(None,bret) ->lower<=clock bret ->J b ->J bret) ->
(forall h hret,reached first_system_site b history_call_site h ->evaluate(history_call,h)=(None,hret) ->lower<=clock hret ->J h ->J hret) ->
reached Qz1d.entry_call start(Seq tx_loop tx_loop_tail)initial ->lower<=clock initial ->J initial.
Proof.
intros D start J M B U P Low Before XBo XBs R Fm Initial BeaconJ HistJ Site Time.
assert(Same:forall u v,state_frame v=state_frame u ->J u ->J v).
{ intros u v E(G & Gap & W);split;[exact(guarded_transaction_frame first bo arr pl rows n bs ws u v E G)|split].
- change(block_environment_rows(state_frame v)bs bo);rewrite E;exact Gap.
- change(memory(state_frame v)x=memory first x);rewrite E;exact W. }
destruct(systems_before_loop start initial M Site)as(b0 & At & Path).
assert(E0:b0=b)by(exact(unique_beacon_call_state start b0 b(proj1 M)At R));subst b0.
pose proof(proj1(path_mapped _ _ _ _ M At))as CodeD.
pose proof(lexical_prefix _ _ _ _ _ b initial systems_loop_route(proj1 system_effects_checked)CodeD Path)as Way.
change(caller_path block_tx_spine(Seq tx_loop tx_loop_tail)initial(Seq beacon_call after_beacon)b)in Way.
destruct(after_seq_path block_tx_spine _ initial b beacon_call after_beacon eq_refl Way)as(bret & Beacon & NextB).
pose proof(proj1 history_prefix_shape)as Shape;rewrite Shape in NextB.
destruct(open_declaration block_tx_spine _ initial bret(strlit "lasth")One history_hash_init(Seq choose_history_hash history_call_site)eq_refl NextB)as(val & Arg & Valid & More).
destruct(after_seq_path block_tx_spine _ initial _ choose_history_hash history_call_site eq_refl More)as(h & Hash & History).
change(caller_path block_tx_spine(Seq tx_loop tx_loop_tail)initial(Seq history_call after_history)h)in History.
destruct(after_seq_path block_tx_spine _ initial h history_call after_history eq_refl History)as(hret & Run & Tail).
assert(Rb:reached first_system_site b after_beacon bret)by(eapply reached_child;[apply reached_root|exact(seq_right_run _ _ _ _ Beacon)]).
assert(Rh:reached first_system_site b history_call_site h).
{ rewrite Shape in Rb;eapply reached_child;[eapply reached_child;[exact Rb|apply dec_run;eassumption]|apply seq_right_run;exact Hash]. }
assert(Rt:reached first_system_site b after_history hret)by(eapply reached_child;[exact Rh|apply seq_right_run;exact Run]).
pose proof(path_clock_bound _ _ _ _(cut_path_reaches _ _ _ _ _ Tail))as Ti.
pose proof(evaluate_clock _ _ _ _ Run)as Th.
pose proof(evaluate_clock _ _ _ _ Hash)as Thash.
assert(Cset:clock(set_var(strlit "lasth")val bret)=clock bret)by reflexivity.
assert(SF:state_frame h=state_frame(set_var(strlit "lasth")val bret)).
{ exact(read_only_observation(fun x0:state 64 HostMemory.HostMemory=>x0)no_reads ltac:(intros f Bad;discriminate Bad)_(proj2(proj2 history_prefix_shape))
(set_var(strlit "lasth")val bret)h None(eq_trans(evaluate_code_invariant _ _ _ _ Beacon)CodeD)Hash). }
pose proof(Same first b(eq_sym Fm)Initial)as Jb.
pose proof(BeaconJ bret Beacon ltac:(lia) Jb)as Jbret.
pose proof(Same _ h SF(Same bret(set_var(strlit "lasth")val bret)eq_refl Jbret))as Jh.
pose proof(HistJ h hret Rh Run ltac:(lia) Jh)as Jhret.
refine(proj2(history_tail_effects_sf _ b initial _ _ _ J Same _ Tail history_tail_checked(path_code _ _ CodeD _ _ Rt)Rt)Jhret).
intros p u v Mark Reach Run0 Time0 Old.
apply andb_true_iff in Mark as[Class No];apply negb_true_iff in No.
pose proof(reached_trans _ _ _ _ _ _ At Reach)as Visit;pose proof(evaluate_clock _ _ _ _ Run0)as Step.
rename Run0 into Run1.
destruct(classify_loop_effect p Class)as[->|[->|Bad]];[| |congruence].
- destruct Old as((Mu & [Out Cat] & Word & Rows) & Gap & W).
destruct(fresh_call_block_frame start u v lower M B Visit U P ltac:(lia) Run1)as(hf & H & _ & _ & Dom & Byte & Older).
destruct(older_receipt_rows u v bs pl rows n bo arr ws hf(Cat ws eq_refl)H Dom Byte Older Rows)as(Eq & Next).
assert(BoU:FLOOKUP(globals u)(strlit "bo")=Some(ValWord bo)).
{ destruct Out as(h0 & key & owner & tab & _ & _ & _ & _ & (N & _) & _);exact N. }
split;[split;[exact(mapped_preserved _ _ _ _ Run1 Mu)|split;[split|exact(conj(eq_trans Eq Word)Next)]]|split].
+ exact(fresh_transaction_request_output start u v lower bo arr(n2w 0)M B Visit U P ltac:(lia)Run1 Low Out).
+ intros c C;exact(fresh_call_prior_withdrawal_catalog start u v lower bo arr pl rows n bs c M B U P ltac:(lia)Visit Run1(Cat c C)).
+ exact(proj2(older_block_rows u v bs pl rows n bo arr ws hf _(Cat ws eq_refl)H Dom Byte Older Gap)).
+ rewrite(block_fresh_preserves_older start u v lower bo x M B U P Visit ltac:(lia)BoU XBo Run1);exact W.
- destruct Old as((Mu & [Out Cat] & Word & Rows) & Gap & W).
pose proof(Cat ws eq_refl)as C;pose proof(proj1(proj1 C))as Bs.
assert(Bo:FLOOKUP(globals u)(strlit "bo")=Some(ValWord bo)).
{ destruct Out as(h0 & key & owner & tab & _ & _ & _ & _ & (N & _) & _);exact N. }
split;[split;[exact(mapped_preserved _ _ _ _ Run1 Mu)|split;[split|split]]|split].
+ apply(history_ancestor_output u v bo arr(n2w 0));[|exact Mu|exact Run1|exact Out].
intros q Bq;rewrite Bs in Bq;injection Bq as <-;exact Before.
+ intros c Wc;exact(history_ancestor_preserves_catalog u v bo arr pl rows n bs c Mu Run1(Cat c Wc)).
+ exact(eq_trans(history_ancestor_preserves_block input ctxt s0 k u v lower bo 24 D M B U P Visit ltac:(lia)Bo ltac:(lia)Run1)Word).
+ exact(ancestor_receipt_rows u v bo arr pl rows n bs ws Mu Run1 C Rows).
+ exact(ancestor_block_rows u v bo arr pl rows n bs ws _ Mu Run1 C Gap).
+ rewrite(history_ancestor_preserves_older input ctxt s0 k u v lower x D M B U P Visit ltac:(lia)
ltac:(intros bs' Hb;rewrite Bs in Hb;injection Hb as <-;exact XBs)Run1);exact W.
Qed.
End Qz2dd5.

Module Qz2dd6.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz7e Qz19d Qz191 Qz5f9 Qz2f5 Qz5da Qz5fa Qz5f8 Qz634 Qz630 Qz5f5 Qz3a5 Qz4b8 Qz1 Qz40a Qz5d9 Qz5db ProtectedGlobal Qz6b7 Qz5f6 Qz2f4.
Import Parameters.
Import Qz99a Qz99b Qz99c Qz46c Qz5f2 Qz9b3 Qz8c Qz1a2 Qz7 Qz51 Qz7f Qz17.
Import Qz1a3 Qz516 Qz46b Qz9b4 Qz9bf Qz9c8 Qz4da Qz4d9 Qz4bf Qz4be Qz1d Qz19b Qz162 Qz4b Qz31f Qz316.
Import SourceSemantics.
Import Qz2ff Qz22 Qz43a Qz9cc Qz6b5 Qz6af Qz6b1 Qz6b0 Qz183 Qz655 Qz46 Qz431 Qz1d Qz973.
Import Qz9b5 Qz9c3 Qz681.
Import Qz9c4.
Import lemmas.
Import Qz437 Qzdb Qz1 Qz63 Qz7f Qz46 Qz9e6 Qz436 Qz9e5.
Import Qz9ed Qz9e4 Qz46b Qz99b Qz9e2 Qz46c Qz792 Qza00 Qz384 Qz9a8 Qz431 Qz2ff Qz1a2 Qz194 Qz51.
Import Qz2a0 Qzc98 Qz4be Qzc95.
Import Qzcd2 Qzcdb Qza01.
Import Qzce5 Qz50.
Import Qzce4 Qzce6.
Open Scope N_scope.
Local Opaque guestAst guest_table.

Example history_call_is_system:exists args,history_call=panLang.Call(Some(None,None))(strlit "process_unchecked_system_transaction")args.
Proof. eexists;reflexivity. Qed.

(* A completed call of the system body: its entry state, body run and caller-side result. *)
End Qz2dd6.

Module Qz2dd7.
Import Qz9ec.
Import Qz9ff.
Import Qza15.
Import Qz60f Qzb33 Qz46 Qzb34 Qzb1e.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz7e Qz19d Qz191 Qz5f9 Qz2f5 Qz5da Qz5fa Qz5f8 Qz634 Qz630 Qz5f5 Qz3a5 Qz4b8 Qz1 Qz40a Qz5d9 Qz5db ProtectedGlobal Qz6b7 Qz5f6 Qz2f4.
Open Scope N_scope.

Import Parameters.
Import Qz99a Qz99b Qz99c Qz46c Qz5f2 Qz9b3 Qz8c Qz1a2 Qz7 Qz51 Qz7f Qz17.
Import Qz1a3 Qz516 Qz46b Qz9b4 Qz9bf Qz9c8 Qz4da Qz4d9 Qz4bf Qz4be Qz1d Qz19b Qz162 Qz4b Qz31f Qz316.
Import SourceSemantics.
Import Qz2ff Qz22 Qz43a Qz9cc Qz6b5 Qz6af Qz6b1 Qz6b0 Qz183 Qz655 Qz46 Qz431 Qz1d Qz973.
Import Qz9b5 Qz9c3 Qz681.
Local Opaque guestAst guest_table.
Import Qz9c4.
Import lemmas.
Import Qz437 Qzdb Qz1 Qz63 Qz7f Qz46 Qz9e6 Qz9e5.
Import Qz9ed Qz9e4 Qz46b Qz99b Qz9e2 Qz46c Qz792 Qza00 Qz384 Qz9a8 Qz431 Qz2ff Qz1a2 Qz194 Qz51.
Import Qza09 Qza0a Qza0b Qza02.
Import Qzb18 Qzb19.
Import Qzb35 Qzb1a.
Import Qzb36 Qzb37 Qzb51 Qzb93 Qzbd0 Qzb52 Qzb90 Qzb8f Qz7fa Qza14 Qz436.
Import Qzbd1 Qzbd4.
Import Qz31c Qzc6d Qzc76 Qzc77.
Import Qzc78 Qzca2 Qzca3 Qzc98 Qz2a0.
Import Qzca4 Qzcaa Qzca8 Qzcab Qz5ea Qz8c.
Import Qzcce Qzccf Qzc9a Qzc86 Qzc83 Qz248 Qz2c8 Qz511 Qz516 Qzc6c Qz5f Qz2f5.
Import Qzcd0 Qz1c7 Qza01.
Import Qzcd3 Qzcd2 Qz29d Qzcd6 Qzcdb.
Import Qzcdc Qzd24 Qzd25 Qzd26 Qzd27 Qzd28.
Import Qzd4a Qzd48 Qzd46 Qzd4b.
Import Qzd5c Qzd5d Qzce4 Qzce6 Qzce5 Qz50.
Import Qz9ec Qzc2f.
Import Qzd5e Qzc30 Qz9fd Qzced Qzcda Qzd5f Qzd54 Qzd57.
Import Qzc2d Qz889 Qzd60 Qz5c4.
Import Qz9f7 Qz66e Qz9fc Qz66d Qz67b.
Import alignment.
Import Qzd64 Qzd63 Qzd65 Qz993.
Import Qzd66 Qzd6a Qzd75 Qz6b3.
Import Qzd82.
Import Qza12 Qz196 Qze60 Qz995 Qz9b6 Qz9c0 Qz9be Qzd05.
Import Qze61 Qzae6 Qzcf9 Qz9b7 Qz9b5.
Import Qz29ea Qzd00 Qzcff Qz29db Qzfd7 Qzfdc Qz46.
Import Qz29ec Qz29eb Qzcfa Qzd0d Qzd19 Qz1dd8 Qz973 Qz972 Qz684 Qz8c Qz634.
Local Abbreviation body:=(function_body guestFn_process_unchecked_system_transaction).
Local Abbreviation record_read:=(function_body guestFn_record_pre_state_read).
Local Abbreviation setter:=(function_body guestFn_htab_set).

Import Qzcfb.


Import Qz9b8 Qz67a Qz67d.
Import Qzefd Qzd6c Qzd78 Qz974 Qz994.

Import Qz29f0.

(* A reusable block read whose table is also apart from an extra gap segment gb..gb+gn. *)
Definition reusable_read_record_gap {F}(en:state 64 F) bo owner tab (gb:word 64)(gn:N):=
exists bs hp r,FLOOKUP(globals en)(strlit "bs")=Some(ValWord bs) /\leaf_table_slot en bs 72 (table_address r) /\
heap_ptr_at en hp /\w2n hp<=w2n heap_limit /\reusable_instance_ready en hp r /\Qz9fd.table_stride r=24 /\24<=gn /\
forall base bytes,(base=bo /\bytes=72) \/ (base=owner /\bytes=72) \/ (base=tab /\bytes=88) \/ (base=gb /\bytes=gn) ->
88<=w2n base /\w2n base+bytes<=w2n hp /\let ar:=table_arrays_at r in
table_outside_segment base bytes (table_address r)(array_keys ar)(array_nodes ar)(array_order ar)(array_capacity ar)(Qz9fd.table_stride r).

Theorem reusable_read_record_gap_base {F}(en:state 64 F) bo owner tab gb gn:
reusable_read_record_gap en bo owner tab gb gn ->reusable_read_record en bo owner tab.
Proof.
intros(bs & hp & r & Bs & Slot & H & Cap & Ready & Stride & _ & Outside).
exists bs,hp,r;repeat (split;[eassumption|]);intros base bytes In;apply Outside;intuition.
Qed.

Theorem reusable_read_preserves_gap_word {F}(en fin:state 64 F)bo owner tab gb gn val (a:word 64):
mapped en ->reusable_read_record_gap en bo owner tab gb gn ->contained_word gb gn a ->
evaluate(record_read,en)=(Some(panSem.Return val),fin) ->memory fin a=memory en a.
Proof.
intros M (bs & hp & r & Bs & Slot & H & Cap & Ready & Stride & Wide24 & Outside) Cell Mark.
destruct(returning_block_mark en fin bs (table_address r) val (proj1 M) Bs Slot Mark)as(u & z & rv & key & Entry & Exit & Addr & T & K & V & Call).
destruct(Outside gb gn ltac:(intuition))as(Lo & Hi & Apart).
change(memory(state_frame fin)a=memory en a);rewrite Exit;change(memory z a=memory en a).
assert(Ru:reusable_instance_ready u hp r).
{ destruct Ready as(Low & Width & Wide & Content);split;[exact Low|split;[exact Width|split;[exact Wide|]]].
apply(reusable_contents_frame en u hp hp (table_address r) (table_bytes r) (Qz9fd.table_stride r) 3 (table_arrays_at r) Content (N.le_refl _) Width Stride).
- exact(f_equal (@memaddrs 64 _) Entry).
- exact(f_equal (@be 64 _) Entry).
- intros b0 n0 cell Seg At;change(memory(state_frame u)cell=memory en cell);now rewrite Entry. }
assert(Hu:heap_ptr_at u hp)by(change(heap_ptr_at(state_frame u)hp);now rewrite Entry).
assert(Mu:mapped u)by(change(mapped(state_frame u));now rewrite Entry).
rewrite(reusable_set_segment u z hp r key (n2w 1) rv Ru Hu Cap Mu T K V Call gb gn a Lo Wide24 Hi Apart Cell).
change(memory(state_frame u)a=memory en a);now rewrite Entry.
Qed.
End Qz2dd7.

Module Qz2dd8.
Import Qz9ec.
Import Qz9ff.
Import Qza15.
Import Qz60f Qzb33 Qz46 Qzb34 Qzb1e.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz7e Qz19d Qz191 Qz5f9 Qz2f5 Qz5da Qz5fa Qz5f8 Qz634 Qz630 Qz5f5 Qz3a5 Qz4b8 Qz1 Qz40a Qz5d9 Qz5db ProtectedGlobal Qz6b7 Qz5f6 Qz2f4.
Open Scope N_scope.

Import Parameters.
Import Qz99a Qz99b Qz99c Qz46c Qz5f2 Qz9b3 Qz8c Qz1a2 Qz7 Qz51 Qz7f Qz17.
Import Qz1a3 Qz516 Qz46b Qz9b4 Qz9bf Qz9c8 Qz4da Qz4d9 Qz4bf Qz4be Qz1d Qz19b Qz162 Qz4b Qz31f Qz316.
Import SourceSemantics.
Import Qz2ff Qz22 Qz43a Qz9cc Qz6b5 Qz6af Qz6b1 Qz6b0 Qz183 Qz655 Qz46 Qz431 Qz1d Qz973.
Import Qz9b5 Qz9c3 Qz681.
Local Opaque guestAst guest_table.
Import Qz9c4.
Import lemmas.
Import Qz437 Qzdb Qz1 Qz63 Qz7f Qz46 Qz9e6 Qz9e5.
Import Qz9ed Qz9e4 Qz46b Qz99b Qz9e2 Qz46c Qz792 Qza00 Qz384 Qz9a8 Qz431 Qz2ff Qz1a2 Qz194 Qz51.
Import Qza09 Qza0a Qza0b Qza02.
Import Qzb18 Qzb19.
Import Qzb35 Qzb1a.
Import Qzb36 Qzb37 Qzb51 Qzb93 Qzbd0 Qzb52 Qzb90 Qzb8f Qz7fa Qza14 Qz436.
Import Qzbd1 Qzbd4.
Import Qz31c Qzc6d Qzc76 Qzc77.
Import Qzc78 Qzca2 Qzca3 Qzc98 Qz2a0.
Import Qzca4 Qzcaa Qzca8 Qzcab Qz5ea Qz8c.
Import Qzcce Qzccf Qzc9a Qzc86 Qzc83 Qz248 Qz2c8 Qz511 Qz516 Qzc6c Qz5f Qz2f5.
Import Qzcd0 Qz1c7 Qza01.
Import Qzcd3 Qzcd2 Qz29d Qzcd6 Qzcdb.
Import Qzcdc Qzd24 Qzd25 Qzd26 Qzd27 Qzd28.
Import Qzd4a Qzd48 Qzd46 Qzd4b.
Import Qzd5c Qzd5d Qzce4 Qzce6 Qzce5 Qz50.
Import Qz9ec Qzc2f.
Import Qzd5e Qzc30 Qz9fd Qzced Qzcda Qzd5f Qzd54 Qzd57.
Import Qzc2d Qz889 Qzd60 Qz5c4.
Import Qz9f7 Qz66e Qz9fc Qz66d Qz67b.
Import alignment.
Import Qzd64 Qzd63 Qzd65 Qz993.
Import Qzd66 Qzd6a Qzd75 Qz6b3.
Import Qzd82.
Import Qza12 Qz196 Qze60 Qz995 Qz9b6 Qz9c0 Qz9be Qzd05.
Import Qze61 Qzae6 Qzcf9 Qz9b7 Qz9b5.
Import Qz29ea Qzd00 Qzcff Qz29db Qzfd7 Qzfdc Qz46.
Import Qz29ec Qz29eb Qzcfa Qzd0d Qzd19 Qz1dd8 Qz973 Qz972 Qz684 Qz8c Qz634.
Local Abbreviation body:=(function_body guestFn_process_unchecked_system_transaction).
Local Abbreviation record_read:=(function_body guestFn_record_pre_state_read).
Local Abbreviation setter:=(function_body guestFn_htab_set).

Import Qz29ef Qzae8.


Import Qz29f1.

Import Qz9b8 Qz67a Qz67d.
Import Qzefd Qzd6c Qzd78 Qz974 Qz994.
Import Qz29f0 Qzdea Qz680.
Import Qz2dd7 Qz29f2.

(* System block lookups whose reusable read table is also apart from the gap gb..gb+gn. *)
Definition system_block_lookup_ownership_gap {F}(sys:state 64 F) lower bo (gb:word 64)(gn:N):=forall st last rv target owner tab stop,
reached body sys block_lookup_tail st ->evaluate(block_lookup_tail,st)=(Some(panSem.Return rv),last) ->
lower<=clock last ->has_word st(strlit "addr")target ->code_row_at st owner tab stop ->
w2n bo+88<=w2n owner ->w2n owner+72<=w2n tab ->allocated_through(w2n stop)(globals st) ->
heap_ptr_at sys owner ->block_prefix_frame sys st owner ->
forall en,reached block_lookup_tail st record_read en ->state_frame en=state_frame st ->
has_word en(strlit "addr")target ->reusable_read_record_gap en bo owner tab gb gn.

Lemma ownership_gap_base {F}(sys:state 64 F) lower bo gb gn:
system_block_lookup_ownership_gap sys lower bo gb gn ->system_block_lookup_ownership sys lower bo.
Proof.
intros Own st last rv target owner tab stop At Run Cut Addr Row Old Gap Credit H Prefix en Visit Frame Key.
right;right;exact(reusable_read_record_gap_base _ _ _ _ _ _ (Own st last rv target owner tab stop At Run Cut Addr Row Old Gap Credit H Prefix en Visit Frame Key)).
Qed.

(* The entry read table with the extra gap apartness of its table. *)
Definition entry_system_read_table_gap {F}(s:state 64 F) cap bo (gb:word 64)(gn:N):=exists bs r,
FLOOKUP(globals s)(strlit "bs")=Some(ValWord bs) /\leaf_table_slot s bs 72 (table_address r) /\
88<=w2n bs /\w2n bs+80<=w2n cap /\88<=w2n bo /\
reusable_instance_ready s cap r /\Qz9fd.table_stride r=24 /\
(let ar:=table_arrays_at r in table_outside_segment bo 72 (table_address r)(array_keys ar)(array_nodes ar)(array_order ar)(array_capacity ar)(Qz9fd.table_stride r)) /\
88<=w2n gb /\24<=gn /\w2n gb+gn<=w2n bo /\
let ar:=table_arrays_at r in table_outside_segment gb gn (table_address r)(array_keys ar)(array_nodes ar)(array_order ar)(array_capacity ar)(Qz9fd.table_stride r).

Theorem entry_system_read_to_reusable_gap {F}(s en:state 64 F) bo owner tab (stop:word 64) gb gn:
entry_system_read_table_gap s owner bo gb gn ->block_prefix_frame s en owner ->
w2n bo+88<=w2n owner ->w2n owner+72<=w2n tab ->w2n tab+88<=w2n stop ->
allocated_through(w2n stop)(globals en) ->reusable_read_record_gap en bo owner tab gb gn.
Proof.
intros(bs & r & Bs & Slot & BL & BH & BoL & (Low & Width & Wide & Content) & Stride & Outside & GLo & GW & GHi & GOut)
(G & Dom & Byte & Cells) Old Gap Tab (hp & H & Bound & Cap).
pose proof(reusable_table_contents_segments s owner (table_address r) (table_bytes r) (Qz9fd.table_stride r) (table_arrays_at r) Content Low Wide)as Bounds.
assert(R:reusable_instance_ready en hp r).
{ split;[exact Low|split;[exact Width|split;[exact Wide|]]].
apply(reusable_contents_frame s en owner hp (table_address r) (table_bytes r) (Qz9fd.table_stride r) 3 (table_arrays_at r) Content ltac:(lia) Width Stride Dom Byte).
intros b n a Seg [L Hi];destruct(Bounds b n Seg)as(Lb & _ & End);apply Cells;lia. }
assert(Loaded:leaf_table_slot en bs 72 (table_address r)).
{ destruct Slot as(D & Val);split;[now rewrite Dom|unfold gas_cell;rewrite Cells;[exact Val|rewrite frame_slot_offset by(pose proof(w2n_lt owner);lia);lia|rewrite frame_slot_offset by(pose proof(w2n_lt owner);lia);lia]]. }
exists bs,hp,r;split;[now rewrite G|split;[exact Loaded|split;[exact H|split;[exact Cap|split;[exact R|split;[exact Stride|split;[exact GW|]]]]]]].
intros base bytes Region;destruct Region as[(-> & ->)|[(-> & ->)|[(-> & ->)|(-> & ->)]]];repeat first [exact Outside|exact GOut|split;[lia|]].
all:unfold table_outside_segment;repeat split;right;apply N.le_trans with(w2n owner);try lia.
all:apply Bounds;unfold array_segments,table_segment;auto 8.
Qed.

Lemma entry_table_system_ownership_gap {F}(sys:state 64 F) lower bo gb gn:
(forall owner,heap_ptr_at sys owner ->entry_system_read_table_gap sys owner bo gb gn) ->
system_block_lookup_ownership_gap sys lower bo gb gn.
Proof.
intros Entry st last rv target owner tab stop At Run Cut Addr Row Old Gap Credit H Prefix en Visit Frame Key.
apply(entry_system_read_to_reusable_gap sys en bo owner tab stop gb gn (Entry owner H));try assumption.
- change(block_prefix_frame sys(state_frame en)owner);now rewrite Frame.
- exact(proj1(proj2(proj2 Row))).
- change(allocated_through(w2n stop)(globals(state_frame en)));now rewrite Frame.
Qed.
End Qz2dd8.

Module Qz2dd9.

Import Base Classical.
Import panLang.
Import panSem panProps.
Import ffi.
Import Ast.
Import finite_map.
Import string.
Import mlstring.
Import words.
Import SourceSemantics Parameters.

Import Qz1d Qz60f Qz2f5 Qz7e Qz19d Qz3 Qz5 Qz22 Qz437 Qz17 Qz1a3 Qz50.

Import Qz463.

Import Qz1a2 Qz17 Qz2ff.

Import Qz8c.

Import Qz31c.

Import Qz1.

Import Qz17 Qz1d Qz19d Qz7e Qz50 Qz5 Qz3 Qz1a3.

Import Qz2f5.

Import Qz60f Qz1ecd Qz1a2 Qz50.



Import Qz3 Qz60f Qz1ecd Qz19d Qz7e Qz50 Qz5 Qz1d.

Import Qz463 Qz1b2a Qz17 Qz22 Qz2ff.


Import Base.
Import SourceSemantics.

Import Qz3 Qz1 Qz436 Qz22 Qz17 Qz2ff Qz60f Qz19d Qz7e Qz1a3 Qz5 Qz1d Qz9ec Qz1a2.

Import Parameters.
Import extra.

Import Qz50.

Import Qz1ecd Qz463 Qz1b2a.

Import Qz1a3 Qz2f5 Qz437.



Import Qz1fed.

Import Qz2f5 Qz7e Qz19d Qz1a3 Qz1d Qz50 Qz5 Qz3 Qz60f Qz463.

Import Qz50.


Import Qz1d Qz19d Qz7e Qz1a3 Qz5 Qz3 Qz17.


Import Qz1d Qz7e Qz19d Qz5 Qz3 Qz1a3 Qz2f5.



Import list.

Import Qz2f5 Qz1d Qz7e Qz19d Qz5 Qz3 Qz1a3.



Import Qz1f46.


Import Qz1b2a.


Import Qz1d Qz3 Qz5 Qz17 Qz7e Qz19d Qz1a3 Qz50 Qz2a0 Qz8c Qz1a2 Qz1.


Import Qz2ff.







Import Qz60f.

Import Qz1b2a Qz1b68 Qz463 Qz22 Qz437 Qz31c.


Import Qz1b68 Qz1b2a Qz1d Qz60f Qz22 Qz437 Qz17 Qz3 Qz5.

Import Qz3 Qz5 Qz1 Qz7e Qz50.

Import Qz17 Qz2f5 Qz1a3.



Import Qz1a2 Qz2ff Qz19d.










Import Qz60f Qz1d Qz19d Qz437 Qz22.


Import Qz463 Qz1b68 Qz869.





Import Qz31c.




Import Qz1ffa Qz1f46 Qz1ffb.

Import Qz1b2a Qz60f.
Import SourceSemantics SubmissionModel NatE Challenge Observations Parameters.
Import Ast GasLimit.
Import Submission.

Import Qz1fcb Qz1fc4 Qz1ecd Qz463 Qz1fd4 Qz1b68 Qze8 Qz81 Qz82 Qz1d Qze9 Qz12f3 Qz12dd Qzcdb Qz869 Qz437 Qz22 Qz17 Qz3 Qz5 Qz7e.


Import Qz1fed Qz1a3.


Import Qz1b2a Qz1d Qz17 Qz3 Qz5 Qz7e Qz437 Qz22 Qz1 Qz1a3 Qz50 Qz60f Qz19d Qz2f5.


Import Qz1f46.

Import Relations.

Import Qz60f Qz31c Qz1 Qz1a3 Qz2ff.
Import Qz1ffa.

Import Qz463.
Import panSem.

Import Qz50.

Import lemmas.

Import Qz3 Qz5 Qz1 Qz17.
Import asm.









Import alignment.




Import Qz7e Qz8c.

Import Qz50.


Import Qz1a3 Qz19d Qz2ff.


Import Qz2f5.

Import Qz2ff.

Import Qz2f5.






Import Qz60f.

Import Qz3 Qz5.

Import Qz1 Qz17.


Import Qz8c Qz7e.

Import Qz1a2.


Import Qz19d Qz2ff Qz1a3 Qz22 Qz1d Qz7e.



Import Qz2f5.





Import Qz50.










Import Qz1b68.



Import Qz1b68.
Import finite_map alist.
Import Qz5 Qz3 Qz7e Qz19d Qz1.






Import Qz1d.




Import Qz1a2.


Import Qz17.





Import Qz1a3.

Import Qz2ff.
Import Challenge SourceSemantics NatE SubmissionModel Observations.

Import Qze9 Qz1d Qz3 Qz17 Qz7e.

Import Qz1c7 Qz5.





Import Qz1a2.


Import Qz7e.






Import Qz463.



Import Qz5 Qz3 Qz7e Qz19d Qz1 Qz8c.

Import Qz1a3 Qz31c.

Import Qz5 Qz1.

Import Qz17.
Import Qz3.


Import Qz7e.

Import Qz8c.

Import alist.
Import panProps.
















Import Qz436 Qz1d Qz22 Qz437.


Import Qz31c.

Import Qz1a3 Qz2f5.

Import Qz31c.

Import Qz19d.

Import Qz60f.


Import Qz3 Qz5 Qz1 Qz8c.







Import Qz17.


Import Qz5 Qz3 Qz7e Qz19d.



Import Qz1d Qzce4 Qzcdb.




Import Qz3 Qz1 Qz8c Qz5 Qz17.





Import Qz50.



Import Qz7e Qz1a3.


Import Qz60f.



Import Qz1b68.






























Import Qz7e Qz19d Qz5 Qz3 Qz17 Qz2f5 Qz12dd Qz1a3.


Import Qz2ff Qz5 Qz3 Qz50 Qz1a3 Qz1d Qz17 Qz7e.

Import Qz2ff Qz1a3 Qz19d.

Import Qz1 Qz5 Qz3 Qz7e Qz19d Qz2ff Qz17 Qz2f5 Qz50.


Import Qz2f5 Qz7e.

Import Qz1a3.

Import Qz3 Qz5 Qz1 Qz7e Qz50.


Import Qz2f5 Qz1a2 Qz2a0.

Import Qz1a3.

Import Qz2f5.



Import Qz2ff.







Import Qz17 Qz5 Qz3 Qz7e Qz1.
Import Qz2ff Qz1a3.

Import Qz17 Qz5 Qz3 Qz7e Qz1 Qz2ff Qz1a3 Qz50 Qz2f5 Qz8c.




Import Qz3 Qz5 Qz1.

Import Qz7e Qz50.

Import Qz17 Qz2f5 Qz1a3.


Import Qz1a2 Qz2ff Qz19d.








Import Qz2a0.

Import Qz1d.



Import Qz436.

Import Qz22 Qz31c Qz99a.


Import Qz60f.


Import Qz8c.





Import Qz437.


Import Qz9ec.

Import Qzced.




Import Qz9b4.






Import Qz1c7 Qzcdb.

Import Qzce4 Qzce6 Qzce5.




Import words alignment.




















Import Parameters SourceSemantics.
Import option.




Import Qz99a.












Import ZArith.











Import Classical.


Import Qz5 Qz17 Qz7e Qz1.


Import Qz436.

Import Qz8c.


Import Qz5.

Import Qz8c Qz50.


Import Qz2ff.

Import Qz50.




Import Qz2f5.

Import Qz99a Qz2f5 Qz17 Qz2a0.
























Import Qz17.



Import Qz19d.



Import Qz2f5.


Import Qz3 Qz5 Qz1 Qz8c Qz1a2 Qz17 Qz2f5.







Import Qz1a2 Qz2a0 Qz2f5.



Import Qz1 Qz7e Qz17 Qz3 Qz5 Qz1a3 Qz2ff Qz2f5.













Import Qz2f5.


Import Qz869 Qz22 Qz437 Qz60f.








Import Qz1d Qz7e Qz19d Qz2ff Qz17 Qz5 Qz3 Qz1 Qz50 Qz22 Qz2f5 Qz1a3.

Import Qz60f.



Import Qz8c Qz50 Qz7e Qz5 Qz1d Qz3 Qz19d.



Import Qz3 Qz5 Qz1a3 Qz7e.



Import Qz19d.

Import Qz17.




Import Qz31c Qz60f.

Import Qz436 Qz7e.

Import Qz2f5 Qz50 Qz7e Qz19d Qz1d Qz17 Qz5 Qz3 Qz1a3 Qz1a2 Qz1 Qz2ff.











Import Qz17 Qz5 Qz3 Qz7e Qz1 Qz2ff Qz1a3.

Import Qz8c.

Import Qz50.

Import Qz22 Qz869 Qz1b68 Qz1d.

Import Qz437.


Import Qz869.

Import Qz1d Qz60f Qz7e Qz19d Qz1a3 Qz22 Qz437 Qz50 Qz17 Qz2ff Qz5 Qz3 Qz31c Qz1 Qz2f5.


Import Qz1b68.


Import Qz17.





Import Qz17.

Import Qz3 Qz5 Qz1 Qz17.

Import Qz50.




Import Qz5 Qz3 Qz1 Qz50.

Import Qz7e Qz17.




Import Qz7e Qz17.



Import Qz17.

Import Qz50.


Import Qz8c Qz19d Qz1d.
Import Qz22 Qz1a2.

Import Qz2f5.

Import Qz463.

















Import Qz1a2.






Import Qz437.


Import Qz3 Qz5 Qz1 Qz50.







Import Qz17.

Import Qz7e.


Import Qz8c.


Import Qz1 Qz8c Qz5 Qz3 Qz17.


Import Qz17 Qz50.

Import Qz2ff.
Import SourceAllocation.























Import Qz17 Qz8c.

Import Qz2ff Qz1a3.

Import Qz50.




Import Qz2a0.















Import Qz1a2 Qz1 Qz7e Qz3 Qz5 Qz17 Qz50 Qz1a3.


Import Qz206f.


Import Qz8c.






Import Qz2f5.


Import Qz50.



Import Qz50.





Import Qz1b68.




Import Qz31c.



Import Qz3 Qz17 Qz5 Qz7e Qz1.





Import Qz8c.




Import Qz31c.


Import Qz5 Qz3 Qz7e Qz2f5 Qz1a3 Qz17 Qz2ff.

Import Qz17.

Import Qz1b68.








Import Qz17.

Import Qz1b68.








Import Qz2a0.



Import Qz1b68 Qz60f Qz1d Qz1a3 Qz22 Qz17.


Import Qz31c.






Import Qz1b68.







Import Qz9ec.








Import Qz50.




Import Qz50.



Import Qz2f5.




















Import Qz2a0.



Import Qz3 Qz17.

Import Qz5 Qz7e.










Import Qz5 Qz3 Qz7e Qz1d Qz17 Qz50 Qz1.



Import Qz2a0.

Import Qz2f5.



Import Qz1a2 Qz19d Qz2ff.





Import Qz9ec.















Import Qz2f5 Qz437 Qz436 Qz22 Qz31c Qz17 Qz60f Qz19d Qz7e Qz5 Qz1d.


Import Qz3 Qz2f5 Qz99a Qz19d Qz7e Qz5 Qz1d.



Import Qz9ec.


Import Qz60f.

Import Qz5 Qz3 Qz7e Qz19d Qz2f5 Qz1.

Import Qz99a Qz1d Qz8c Qz1a2 Qz17.

Import Qz1a3 Qz9b4 Qz1d.

Import Qz2ff Qz22 Qz1d.



Import Qz437 Qz1 Qz436.

Import Qz2ff Qz1a2.

Import Qz436.



Import Qz436.


Import Qz31c.

Import Qz2a0.

Import Qz8c.

Import Qz2f5.

Import Qz1c7.

Import Qzcdb.



Import Qzce4 Qzce6 Qzce5 Qz50.

Import Qz9ec.

Import Qzced.






Import Ast HostMemory.

Import Qz2a0 Qz3 Qz1 Qz437 Qz436 Qz22 Qz17 Qz2ff Qz50 Qz7e Qz1a3 Qz5 Qz1d Qz1a2.









Import Qz3 Qz1 Qz17 Qz50 Qz5.


Import Qz2a0 Qz3 Qz1 Qz17 Qz2ff Qz7e Qz50 Qz5.
















Import Qzced.




Import Qz9ec.








Import Qz5 Qz3.





Import Qz5 Qz3 Qz1 Qz17.

Import Qz7e Qz19d Qz60f Qz1d.


Import Qz1a3.

Import Qz50.















Import Qz2a0 Qz2f5.




Import Qz2ff.

Import Qz99a Qz436 Qz2ff.















Import Qz5 Qz3 Qz17 Qz1 Qz1a2.

Import Qz2a0.

Import Qz2f5.


Import Qz19d Qz1d Qz437 Qz7e Qz17 Qz50.

Import Qz7e Qz50 Qz1.

Import Qz5 Qz3.


Import Qz3 Qz17 Qz5.


Import Qz5 Qz7e Qz19d.

Import Qz2f5.

Import Qz31c.


Import Qz1a3.

Import Qz436.

Import Qz1a2.








Import Qz2ff Qz1a3.


Import Qz2f5.






Import Qz437 Qz22.
















Import Qz5 Qz3 Qz1 Qz17.



Import Qz7e Qz19d Qz2ff.


Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.

Import Qz17 Qz1d Qz3 Qz5 Qz7e Qz22 Qz81 Qz82 Qze8 Qz869 Qze9.

Import Qz12f3 Qz12dd Qzcdb.






Import Qz22 Qz437 Qz17.








Import Qz3 Qz5 Qz7e Qz1 Qz17.







Import Qz9ec.












Import Qz5 Qz3 Qz1.

Import Qz8c Qz17.




Import Qz3 Qz1 Qz17 Qz2ff Qz50 Qz7e Qz5.










Import Qz1 Qz5 Qz3.

Import Qz17 Qz7e.

Import Qz17 Qz2f5.





Import Qz3 Qz1 Qz5 Qz17.

Import Qz8c Qz5 Qz3.









Import Qz50.


























Import Qz22 Qz437 Qz2f5.





Import Qz17 Qz1d Qz5 Qz3 Qz22 Qz437 Qz7e.

Import Qz2ff Qz1a3 Qz50 Qz1a2 Qz1 Qz2f5 Qz19d.







Import Qz2ff.



Import Qz1a3 Qz60f Qz437 Qz869.




Import Qz1b2a.


Import Qz1b68 Qz463.




Import Qz60f Qz5 Qz3.

Import Qz7e Qz19d Qz2f5.

Import Qz1 Qz99a.

Import Qz1d Qz8c Qz17 Qz1a2 Qz1a3.

Import Qz9b4.

Import Qz2ff Qz22.

Import Qz437 Qz436.



Import Qz31c.

Import Qz2a0.

Import Qz1c7 Qzcdb.


Import Qzce4 Qzce6 Qzce5 Qz50 Qz9ec Qzced.









































Import Qz19d Qz1a3.






Import Qz437.

Import Qz1b68.











Import Qz50.




Import Qz22 Qz1d.

Import Qz436 Qz60f.









Import Qz2a0.





Import Qz9ec.







Import Qz2f5.






Import Qz5.

Import Qz7e.

Import Qz7e Qz5.



Import Qz1a3.







Import Qz5 Qz3 Qz17.


Import Qz60f Qz437.

Import Qz5 Qz7e Qz19d.


Import Qz5 Qz3 Qz7e.

Import Qz50.


Import Qz1.


Import Qz2ff.







Import Qz7e.


Import Qz17.



Import Qz5 Qz3 Qz7e Qz19d.

Import Qz1.


Import Qz5 Qz17 Qz7e Qz1d Qz1a3 Qz19d.

Import Qz3 Qz1.

Import Qz8c Qz1a2.



Import Qz7e.







Import Qz50.


Import Qz5 Qz17.













Import Qz437 Qz22.


Import Qz50 Qz5 Qz3 Qz7e Qz19d Qz1d Qz1a2.


Import Qz31c Qz19d Qz7e Qz5 Qz1d.

Import Qz2083 Qz207f Qz207e Qz207d.


Import Qz5 Qz3 Qz7e Qz1.

Import Qz1d Qz17.

Import Qz2ff Qz22.

Import Qz436.












Import Qz869.



Import Qz2f5 Qz31c Qz19d.





Import Qz1d Qz22 Qz17 Qz2ff Qz3 Qz5 Qz8c Qz50 Qz869 Qz7e Qz437 Qz2a0.

Import Qz1fed Qz1b2a.



Import Qz9ec.

Import Qz5 Qz3 Qz7e Qz19d Qz2f5 Qz1.

Import Qz99a Qz1d Qz8c Qz1a2 Qz17.

Import Qz1a3 Qz9b4.

Import Qz2ff Qz22.

Import Qz437 Qz436.






Import Qz1c7.















Import Qz14f7.












Import Qzced.




Import Qz2ff.











































































Import Qz463.





































Import Qz1d Qz17.

Import Qz5 Qz3 Qz7e Qz1d.

Import Qz1.

Import Qz22 Qz17 Qz2ff Qz869.


Import Qz5 Qz7e Qz1d.


Import Qz19d.


















Import Qz1a3.


Import Qz5 Qz3 Qz7e Qz19d Qz2f5 Qz1.

Import Qz1d Qz17.

Import Qz1a3.

Import Qz2ff Qz22.


Import Qz437 Qz436.
Import Qz31c.

Import Qzcdb.
Import Qzce4 Qzce6 Qz50.

Import Qzced.


























Import Qzce6 Qz31c.










Import Qz5 Qz3 Qz7e Qz19d Qz2f5 Qz1.

Import Qz99a Qz1d Qz17.
Import Qz2ff.

Import Qz436.
Import Qzce4 Qzce6 Qzce5.


Import Qz14f7.




Import Qz5 Qz3 Qz7e Qz19d Qz1d Qz1a2.

Import Qz19d Qz1.



Import Qz31c.

Import Qz1d.


Import Qz31c.


Import Qz2083.

Import Qz2f5 Qz60f Qz7e Qz19d Qz1d Qz17 Qz5 Qz3 Qz2ff Qz22 Qz1.

Import Qz437.

Import Qz1a3 Qz31c.




Import Qz31c.



Import Qz1a3 Qz1fed.

Import Qz437.





Import Qz2c73.

Import Qz50 Qz1a3 Qz1 Qz2f5 Qz7e Qz19d Qz2ff Qz17 Qz1d Qz5 Qz3 Qz1a2.




Import Qz1 Qz2f5 Qz7e Qz19d Qz2ff Qz17 Qz1d Qz5 Qz3 Qz1a2.

Import Qz22 Qz437 Qz1a3 Qz31c Qz60f.

Import Qz1b2a Qz7e Qz437.





Import Qz1a3.

Import Qz22 Qz437.







Import Qz60f.


Import Qz31c Qz2a0 Qz1a3.





Import Qz2f5 Qz5 Qz17 Qz1d Qz1a3 Qz7e Qz1.



Import Qz17 Qz1 Qz50 Qz7e Qz5 Qz3 Qz8c.


Import Qz17.


Import Qz50.





Import Qz8c.

Import Qz5 Qz3 Qz2f5.




Import Qz437 Qz1a3 Qz50 Qz7e Qz19d Qz1d Qz17 Qz5 Qz3 Qz2ff Qz1 Qz22 Qz60f Qz2f5.



Import Qz436 Qz9ec Qz1a2.



Import Qz2ff Qz17 Qz1d Qz19d Qz7e Qz1a3.

Import Qz5 Qz3 Qz1a2.



Import Qz17 Qz1d Qz7e Qz19d Qz1a3 Qz50 Qz2ff Qz1 Qz3 Qz5 Qz2f5.




Import Qz2f5 Qz50.




Import Qz2a0.








Import Qz17.


Import Qz2f5.

Import Qz2ff.

Import Qz1d Qz7e Qz19d Qz17 Qz2ff Qz3 Qz5 Qz8c Qz9b4.

Import Qz1a3 Qz1 Qz1a2 Qz2f5.


Import Qz2f5.


Import Qz2f5.






Import Qz1 Qz2a0 Qz17 Qz7e Qz5 Qz3.

Import Qz5 Qz3 Qz17 Qz50 Qz7e Qz2a0 Qz1.







Import Qz17dc Qz3 Qz2f5 Qz1 Qz14f7 Qz436 Qz31c Qz17 Qz2ff Qz7e Qz1a3 Qz5 Qz1a2 Qz173e Qz8c.

Import Qz8c Qz50.








Import Qz2f5 Qz17 Qz1d Qz5 Qz3 Qz7e Qz19d Qz1 Qz2ff Qz1a3.




Import Qz7e Qz1a3 Qz50 Qz17 Qz1d Qz5 Qz3 Qz1.











Import pan_commonProps.

Import Qz9ec Qz14f7 Qz436.



Import Qz1 Qz1a3 Qz17 Qz5 Qz3 Qz19d Qz7e.










Import Qz1.





Import Qz1d Qz2f5 Qz1a2 Qz7e.












Import Qz1a3 Qz2ff Qz1a2 Qz2f5.



Import Qz2c7d.

Import Qz2f5.







Import Qz7e.

Import Qz2ff.

Import Qz2f5 Qz1d Qz1 Qz50 Qz17 Qz22 Qz19d.

Import Qz5 Qz3 Qz1a2 Qz2a0 Qz1a3 Qz7e.


Import Qz17 Qz8c.

Import Qz2a0.






Import Qz7e Qz50.






Import Qz1a3 Qz2f5.










Import Qz2f5.












Import Qz436.











Import Qz1d Qz1a3 Qz19d Qz7e Qz1 Qz17 Qz5 Qz3 Qz2ff Qz437 Qz22.

Import Qz8c.


Import Qz50.

Import Qz2f5.



Import Qz436.


Import Qz1d Qz7e Qz19d Qz5 Qz3 Qz8c Qz1 Qz2ff Qz1a2.

Import Qz17 Qz1d.

Import Qz1a3.







Import Qz5 Qz3 Qz7e Qz19d Qz1a3 Qz2ff Qz17 Qz1d Qz1a2 Qz1.

Import Qz17.


Import Qz1d Qz436 Qz22.





Import Qz1 Qz2a0 Qz17 Qz7e Qz5 Qz3.

Import Qz50 Qz5 Qz7e Qz19d.


Import Qz31c Qz2ff Qz1a3 Qz7e.

Import Qz5 Qz3 Qz7e Qz17.

Import Qz5 Qz3 Qz2f5 Qz99a Qz17 Qz19d Qz7e Qz1a3 Qz1d.

Import Qz437 Qz22 Qz9ec Qzced Qz17.

Import Qz1.

Import Qz2a0.


Import Qz1 Qz7e Qz19d.

Import Qz1a2.

Import Qz3 Qz17 Qz2ff Qz5 Qz50.


Import Qz1a3 Qz1d.






Import Qz3 Qz1 Qz7e Qz17 Qz1d Qz19d Qz2ff.


Import Qz5 Qz3 Qz7e Qz19d Qz17 Qz1a2 Qz2ff Qz1a3 Qz50 Qz2f5 Qz1 Qz22.




Import Qz1d Qz2a0.








Import Qz7e Qz17 Qz1 Qz2ff Qz22 Qz5 Qz3.

Import Qz50 Qz2f5 Qz31c Qz1a2.



Import Qz463 Qz7e Qz19d Qz5 Qz2f5.

Import Qz5 Qz1.

Import Qz3.





Import Qz31c Qz1d Qz1a3.

Import HostMemory.

Import Qz19d.


Import Qz3 Qz5 Qz1.

Import Qz2a0 Qz17.

Import Qz8c.




Import Qz5.

Import Qz1a2.


Import Qz436.


Import Qz8c.


Import Qz8c.
Import Qz1a2.


Import Qz2ff Qz1a3.



















Import Qz436 Qz22 Qz60f Qz17 Qz1d Qz5 Qz7e Qz19d Qz1a3 Qz9ec Qz50 Qz1 Qz2ff.




Import Qz3.
























Import Qz3 Qz5 Qz7e Qz19d Qz99a Qz1d Qz1a3 Qz17 Qz1.

Import Qz2f5 Qz1a2.

Import Qz8c.

Import Qz436.

Import Qz3 Qz5 Qz7e Qz19d Qz1d Qz17 Qz1a3 Qz1.


Import Qz436.

Import Qz2f5.












Import Qz1a2.

Import Qz60f.

Import Qz22 Qz437.

Import Qz2f5 Qz1a3 Qz2ff.


Import Qz3 Qz5 Qz7e Qz19d Qz1d Qz17 Qz1a3 Qz1.


Import Qz7e.



Import Qz5 Qz7e Qz19d Qz1a3 Qz31c.







Import Qz19d Qz2f5.




Import Qz1a2 Qz99a Qz2ff.

Import Qz2f5.

Import Qz31c Qz60f Qz2f5 Qz17 Qz1d Qz7e Qz19d Qz5 Qz3 Qz2ff Qz1a3 Qz22 Qz437 Qz436.




Import Qz2f5 Qz437 Qz22 Qz17 Qz60f Qz19d Qz7e Qz1a3 Qz5 Qz1d Qz1a2.







Import Qz2ff Qz17 Qz7e Qz19d Qz1a3 Qz1 Qz5 Qz3 Qz1a2.


Import Qz5 Qz1 Qz7e Qz3.



Import Qz50 Qz1a3 Qz7e Qz17 Qz1d Qz19d Qz2ff Qz1 Qz5 Qz3 Qz1a2 Qz2f5.






Import Qz7e Qz1a3 Qz2f5 Qz1a2.


Import Classical_Prop FunctionalExtensionality PropExtensionality.


Import Qz1a2.



Import Qz7e Qz1a3.














Import Qz8c Qz7e.



Import Qz50.


Import Qz1d Qz3 Qz5 Qz7e Qz19d Qz1a3 Qz17 Qz1 Qz8c.


Import Qz50 Qz1 Qz2ff.
Import Parameters.




Import Qz7e.



Import Qz2ff Qz50.








Import Qz1d Qz50 Qz2ff.

Import Qz2f5.






Import Qz1 Qz17 Qz7e Qz50 Qz5.


Import Qz17 Qz19d Qz3 Qz5 Qz1.

Import Qz7e Qz1d Qz1a3 Qz50 Qz8c.

Import Qz9b4 Qz1a2 Qz2a0.







Import Qz9b4.





Import Qz2f5 Qz1a2 Qz2a0.




Import list rich_list.

Import Qz7e Qz5 Qz3 Qz1.







Import Qz436.

Import Qz3.

Import Qz1a3 Qz1a2.


Import Qz1.

Import Qz3 Qz5 Qz7e Qz436 Qz1d Qz1a3 Qz17.

Import Qz437.

Import Qz60f.


Import Qz2a0 Qz3 Qz1 Qz17 Qz2ff Qz50 Qz19d Qz7e Qz1a3 Qz1a2 Qz8c.
Import Qz5.








Import FunctionalExtensionality PropExtensionality.


Import Qz437.


Import Qz1d Qz3 Qz5 Qz7e Qz19d Qz2ff Qz17 Qz22 Qz437 Qz60f Qz1.





Import Qzce4 Qzcdb.
Import Qzce5 Qzce6 Qz50.

Import Qzced Qz9ec.



Import Qz5 Qz3 Qz1a3.

Import Qz5 Qz3 Qz1 Qz2a0 Qz17.


Import Qz8c Qz2a0 Qz7e Qz1.

Import Qz1a2 Qz1d Qz7e Qz19d Qz8c Qz9b4 Qz2ff.


Import Qz9ec Qzced.






Import Qzced Qz99a Qz2f5 Qz1d Qz19d Qz7e Qz17 Qz3 Qz5 Qz1a3 Qz9ec Qz437 Qz22.

Import Qz9ec.

Import Qz3 Qz2f5 Qz99a Qz17 Qz19d Qz7e Qz1a3 Qz5 Qz1d Qz9b4 Qz1a2 Qz8c.





Import Qz2c7d.

Import Qz2c7d.


Import Qz1 Qz50.


Import Qz2c7d.




Import Qz2ce8 Qz2ce7.


Import Qz436 Qz22 Qz60f Qz17 Qz1d Qz5 Qz7e Qz19d Qz1a3 Qz9ec Qz50 Qz1 Qz2ff.

Import Qz437 Qz3.

Import Qz31c.

Import Qz1a2.

Import Qz17dc.

Import Qz173e Qz184d.



Import Qz12dd Qz2a0.



Import Qz184b Qz14f7.

Import Qz2f5 Qz99a Qz173e.

Import Qzced.

Import Qzce6 Qzcdb.









Import Qzced.


Import Qz1d Qz7e Qz5 Qz3 Qz1 Qz17 Qz2ff Qz1a3 Qz437 Qz22 Qz19d Qz60f Qz31c Qz1a2 Qzce6 Qz1c7 Qz14f7.

Import Qz50.

Import Qz173e Qz2a0.

Import Qz14f7 Qz1a2 Qz1d Qz5 Qz3 Qz7e Qz19d Qz17 Qz2ff Qz1a3 Qz60f Qz2a0.







Import Qz14f7 Qz436 Qz1d Qz7e Qz1a3 Qz31c Qz60f Qz1 Qz5 Qz3 Qz17 Qz22 Qz19d Qz2ff.









Import Qz173e Qz14f7.

Import Qz3 Qz5 Qz7e Qz1c7 Qz2ff Qz17 Qz60f Qz1a2 Qz1a3 Qz1d.

Import Qz31c Qz2f5.



Import Qz1a2.


Import Qz5 Qz3 Qz1 Qz17 Qz2ff Qz1d Qz7e Qz1a2 Qz8c.

Import Qz1c7.

Import Qz1a3 Qz50 Qz31c.

Import Qz60f Qz173e Qz14f7.

Import Qz2776 Qz19a3.



Import Qz19a3 Qz1c7 Qz198c Qz8c.





Import Qz19a3 Qz198c Qz1c7 Qz14f7.

Import Qz2f5 Qz99a.



Import Qz1a2 Qz14f7 Qz2a0 Qz8c Qz9b4 Qz60f.





Import Qz19a3 Qz198c Qz1c7.

Import Qz19a8 Qz184b.



Import Qz2d5f.

Import Qz19a9.




Import Qz14f7 Qz1d Qzce4 Qzcdb Qzce6 Qzced Qz99a Qz2f5 Qz17 Qz22 Qz19d Qz7e Qz5 Qz3 Qz2ff Qz50 Qz1a3 Qz1 Qz437 Qz60f Qz436 Qz9ec.

Import Qz112e.



Import Qz2f5 Qz10dc Qz1c7 Qz1d Qz17 Qz5 Qz3 Qz7e Qz31c Qz60f Qz2ff Qz1a3.

Import Qzce4 Qzce6 Qzce5 Qz19d.

Import Qz2a0.

Import Qzcdb.

Import Qz112e Qz10dc.

Import Qz2776.

Import Qzce4 Qz2776.
Import Qz2d6d Qz2d6e Qz19a8.


Import Qz112e Qz31c Qz17e3.


Import Qz14f7 Qz184b.


Import Qzce4 Qzce5 Qz50.

Import Qzce6 Qz31c Qz60f.


Import Qz14f7.
Import Qz184b Qz184d Qz19a5 Qz2d6f Qz17e3.





Import Qz19ac.


Import Qz19a5 Qz2d6f Qz17e3.


Import Qzced Qz9ec.


Import Qz2d5f.

Import Qz19ac.

Import Qz19a9 Qz19a5 Qz19a3.

Import Qz19a3 Qz19ac Qz19a9 Qz184d Qz7e Qz19d Qz1d Qz1 Qz5 Qz3 Qz17 Qz2ff Qz1a3 Qz22 Qz437 Qz17dc Qz9ec Qz1a2 Qz60f Qz436 Qz1c7 Qzced.

Import Qz31c Qz198c.

Import List.

Import Qz19a3 Qz14f7 Qz7e Qz19d Qz1d Qz17 Qz2ff Qz1a3 Qz60f Qz1a2 Qz1c7 Qz50 Qz173e.

Import Qz19a5 Qzce4 Qzcdb Qz9ec Qz17e3 Qz5 Qz3.

Import Qz10dc Qz17e3 Qz112e Qz9b4 Qz1d Qz31c Qz8c.

Import Qz9ec Qz1 Qz50 Qz5 Qz3 Qz7e Qz19d Qz17 Qz1d.

Import Qz2a0.

Import Qz3 Qz1 Qz7e Qz17 Qz22 Qz2ff.

Import Qz9ec.


Import Qz19a9.



Import Qz1d Qz7e Qz1a3 Qz1 Qz1a2 Qz17dc Qz436 Qz31c Qz60f Qz17 Qz5 Qz3 Qz437 Qz22 Qz2ff.


Import Qz31c Qz198c Qz1c7.

Import Qz19d.



Import Qz2dcd Qzced.

Import Qz19a8 Qz437 Qz22.


Import Qz2f5 Qz31c.



Import Qz99a Qz2f5 Qz1a3 Qzced.

Import Qz19a9 Qz19ac.

Import Qz2a0 Qz21ed Qz2f5 Qz437 Qz2212 Qz19ac Qz436 Qz22 Qz31c Qz99a Qz17 Qz2ff Qz60f Qz7e Qz10dc Qz1a3 Qz1d Qz1a2.

Import Qz19a8.

Import Qz1c7.

Import Qz2dce.

Import Qz5 Qz3 Qz7e Qz17 Qz1d Qz2ff Qz1a3 Qz10dc Qz1c7.

Import Qz112e Qzce4 Qzcdb Qz19a3 Qz173e Qz17e3 Qz14f7 Qz31c Qz60f Qz50 Qz1a3 Qz19d Qz2a0 Qz8c Qz9b4.




Import Qz2ff Qz1a2.









Import Qz2ff.


Import Qz3 Qz5 Qz7e Qz19d Qz436 Qz1d Qz1a3 Qz17 Qz1.

Import Qz2f5.


Import Qz1a2.

Import Qz2ff.


Import Qz99a Qz2f5 Qz19d.

Import Qz2a0 Qz3 Qz17 Qz2ff Qz19d Qz7e Qz50 Qz5 Qz1a2.


Import Qz99a Qz1a3 Qz2f5.





Import Qz19a9.

Import Qz869 Qz1a2.

Import Qz1c7 Qz2ff Qz1.


Import Qz8c.

Import Qz10dc Qz2f5.


Import Qz1c7.

Import Qz2a0.

Import Qz1c7 Qz31c.


Import Qz869.


Import Qz5 Qz3 Qz19d Qz7e Qz1d Qz99a.



Import Qz60f Qz17 Qz2ff Qz31c Qz1.

Import Qz2f5.

Import Qz1a3 Qz2a0.

Import Qz8c.

Import Qz10dc.

Import Qz5 Qz3 Qz7e Qz19d Qz1d Qz17 Qz1a2 Qz8c Qz869.

Import Qz2a0 Qz1c7 Qz1a3 Qz1 Qz22 Qz437 Qz436 Qz3 Qz5.

Import Qz2a0.


Import Qz3 Qz5 Qz2a0 Qz17.


Import Qz7e Qz2f5 Qz1a2 Qz8c.

Import Qz1d Qz1a2.

Import Qz19d.

Import Qz99a Qz1a3 Qz7e Qz19d Qz1d Qz3 Qz5 Qz1.


Import Qz436 Qz22.

Import Qzced Qz2f5 Qz99a.

Import Qz2dcf Qz2dce Qz21ed Qz2212.

Import Qz2dd5.

Import Qzce4 Qzce6 Qzce5 Qz869 Qz60f.












Import Qz8c.












Import Qz1a2 Qz17e3 Qz9b4 Qz50.

Import Qzce6 Qzce4 Qzcdb Qz1 Qz2a0 Qz50 Qz60f Qz22 Qz2ff Qz1a3 Qz1d Qz17 Qz5 Qz3 Qz19d Qz7e.

Import Qz14f7 Qz437.

Import Qz8c.






Import Qz19a9.

Import Qz7e.

Import Qz8c.

Import Qz19a3.


Import Qz2dd6.
Import Qzce6 Qz8c.
Import Qzce4 Qz31c Qzcdb.
Import Qz1f54.
Open Scope N_scope.
Local Opaque guestAst guest_table.

Local Abbreviation body:=(function_body guestFn_process_unchecked_system_transaction).

(* open_system_call also exporting the canonical call entry. *)
Lemma open_system_call2 {F}(u v:state 64 F)args:
panSem.code u=guest_table ->
evaluate(panLang.Call(Some(None,None))(strlit "process_unchecked_system_transaction")args,u)=(None,v) ->
exists ls rv z,evaluate(body,set_locals ls(dec_clock u))=(Some(panSem.Return rv),z) /\
v=set_locals(locals u)z /\
reached(panLang.Call(Some(None,None))(strlit "process_unchecked_system_transaction")args)u body(set_locals ls(dec_clock u)) /\
system_call_entry args u(set_locals ls(dec_clock u)).
Proof.
intros Code Run.
assert(Fn:FLOOKUP guest_table(strlit "process_unchecked_system_transaction")=Some([(strlit "target",One);(strlit "data",One);(strlit "data_n",One)],(body,One)))by(vm_compute;reflexivity).
destruct(ordinary_call_exit _ _ _ _ _ Run Logic.I)as(vs & pc & ls & rt & rv & mid & Args & Look & Body & _ & ->).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ Code Fn Look)as Eq;subst pc.
exists ls,rv,mid;split;[exact Body|split;[reflexivity|split]].
- eapply reached_child;[apply reached_root|].
apply called_run with(rt:=rt);exists vs;split;[exact Args|split;[exact Look|exact(returned_discard_has_clock _ _ _ _ Run)]].
- exists vs,body,ls,rt;split;[exact Args|split;[exact Look|reflexivity]].
Qed.

(* Writers requested only for the actual call entry, with its reach, guard, gap and word. *)



(* A completed system call preserves the joint invariant, given the writers of its body run. *)



(* bb59: writers scoped to the actual call entries. *)
End Qz2dd9.

Module Qz2dda.
Import Qz9ec.
Import Qz9ff.
Import Qza15.
Import Qz60f Qzb33 Qz46 Qzb34 Qzb1e.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz7e Qz19d Qz191 Qz5f9 Qz2f5 Qz5da Qz5fa Qz5f8 Qz634 Qz630 Qz5f5 Qz3a5 Qz4b8 Qz1 Qz40a Qz5d9 Qz5db ProtectedGlobal Qz6b7 Qz5f6 Qz2f4.
Open Scope N_scope.

Import Parameters.
Import Qz99a Qz99b Qz99c Qz46c Qz5f2 Qz9b3 Qz8c Qz1a2 Qz7 Qz51 Qz7f Qz17.
Import Qz1a3 Qz516 Qz46b Qz9b4 Qz9bf Qz9c8 Qz4da Qz4d9 Qz4bf Qz4be Qz1d Qz19b Qz162 Qz4b Qz31f Qz316.
Import SourceSemantics.
Import Qz2ff Qz22 Qz43a Qz9cc Qz6b5 Qz6af Qz6b1 Qz6b0 Qz183 Qz655 Qz46 Qz431 Qz1d Qz973.
Import Qz9b5 Qz9c3 Qz681.
Local Opaque guestAst guest_table.
Import Qz9c4.
Import lemmas.
Import Qz437 Qzdb Qz1 Qz63 Qz7f Qz46 Qz9e6 Qz9e5.
Import Qz9ed Qz9e4 Qz46b Qz99b Qz9e2 Qz46c Qz792 Qza00 Qz384 Qz9a8 Qz431 Qz2ff Qz1a2 Qz194 Qz51.
Import Qza09 Qza0a Qza0b Qza02.
Import Qzb18 Qzb19.
Import Qzb35 Qzb1a.
Import Qzb36 Qzb37 Qzb51 Qzb93 Qzbd0 Qzb52 Qzb90 Qzb8f Qz7fa Qza14 Qz436.
Import Qzbd1 Qzbd4.
Import Qz31c Qzc6d Qzc76 Qzc77.
Import Qzc78 Qzca2 Qzca3 Qzc98 Qz2a0.
Import Qzca4 Qzcaa Qzca8 Qzcab Qz5ea Qz8c.
Import Qzcce Qzccf Qzc9a Qzc86 Qzc83 Qz248 Qz2c8 Qz511 Qz516 Qzc6c Qz5f Qz2f5.
Import Qzcd0 Qz1c7 Qza01.
Import Qzcd3 Qzcd2 Qz29d Qzcd6 Qzcdb.
Import Qzcdc Qzd24 Qzd25 Qzd26 Qzd27 Qzd28.
Import Qzd4a Qzd48 Qzd46 Qzd4b.
Import Qzd5c Qzd5d Qzce4 Qzce6 Qzce5 Qz50.
Import Qz9ec Qzc2f.
Import Qzd5e Qzc30 Qz9fd Qzced Qzcda Qzd5f Qzd54 Qzd57.
Import Qzc2d Qz889 Qzd60 Qz5c4.
Import Qz9f7 Qz66e Qz9fc Qz66d Qz67b.
Import alignment.
Import Qzd64 Qzd63 Qzd65 Qz993.
Import Qzd66 Qzd6a Qzd75 Qz6b3.
Import Qzd82.
Import Qza12 Qz196 Qze60 Qz995 Qz9b6 Qz9c0 Qz9be Qzd05.
Import Qze61 Qzae6 Qzcf9 Qz9b7 Qz9b5.
Import Qz29ea Qzd00 Qzcff Qz29db Qzfd7 Qzfdc Qz46.
Import Qz29ec Qz29eb Qzcfa Qzd0d Qzd19 Qz1dd8 Qz973 Qz972 Qz684 Qz8c Qz634.
Local Abbreviation body:=(function_body guestFn_process_unchecked_system_transaction).
Local Abbreviation record_read:=(function_body guestFn_record_pre_state_read).
Local Abbreviation setter:=(function_body guestFn_htab_set).

Import Qzae8.





Import Qzefd Qzd6c Qzd78 Qz974.
Import Qzdea Qz680.
Import Qz2dd7 Qz29f2.

Import Qz2dd8 Qz29f1.
Import Qz29ec Qzd19 Qzd0d Qz29ef.
Import Qz9e3.
Import Qzcfb.
Import Qz9b8 Qz67a Qz67d Qz994 Qz29f0.

(* The beneficiary word x in the environment gap survives one system body run, on the same decomposition as bo+off. *)
Theorem matched_code_row_continuation_x input ctxt s0 k sys result fin lower bo off target ret owner tab stop (x:word 64):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1d.entry_call start body sys ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
lower<=clock fin ->evaluate(body,sys)=(Some(panSem.Return ret),fin) ->FLOOKUP(globals sys)(strlit "bo")=Some(ValWord bo) ->
off+8<=72 ->w2n bo+88<=w2n owner ->w2n owner+72<=w2n tab ->allocated_through(w2n stop)(globals result) ->
code_row_at result owner tab stop ->system_code_continuation sys result fin target ret ->
(forall q u buf,reached body sys q u ->FLOOKUP(globals u)(strlit "sk_buf")=Some(ValWord buf) ->w2n buf+52<=w2n x) ->w2n x+8<=w2n bo ->
exists ready last,reached body sys system_ext_tail ready /\evaluate(system_ext_tail,ready)=(Some(panSem.Return ret),last) /\
state_frame fin=state_frame last /\clock fin=clock last /\memory ready(bo+n2w off)%w=memory result(bo+n2w off)%w /\memory ready x=memory result x.
Proof.
intros D start Sys U P Time Run Name Small Old Gap (hp & H & Bound & Cap) Row
(lookup & codefin & cv & At & Code & Key & Done & Keep) XBuf XBo.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ _ _ D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_code _ _ (proj1 M) _ _ Sys)as C.
assert(G:FLOOKUP(globals lookup)(strlit "bo")=Some(ValWord bo))
by(rewrite(proj2(reached_keeps_key _ _ (proj1 block_output_name_checked) _ _ _ _ C (eq_refl:keeps_key(strlit "bo")outside_block_callers body=true) At));exact Name).
pose proof(reached_return_time _ _ _ _ At)as End;rewrite Run,Code in End;cbn[snd]in End.
destruct(system_lookup_workspaces _ start sys lookup lower bo (proj2(proj2 lookup_workspace_sites)) M (declaration_base _ _ _ D) U P Sys At ltac:(pose proof(evaluate_clock _ _ _ _ Code);lia) G)
as(_ & Front & buf & nib & Klo & Nlo & Live).
destruct(Keep hp H Cap)as(next & New & Sizes & Ts & Dom & _ & Cells).
pose proof(proj1(proj2(proj2 Row)))as Fit.
assert(Look:code_row_at lookup owner tab stop).
{ apply(code_row_frame_cells result lookup owner tab stop Row Ts Dom);unfold gas_cell.
- apply Cells;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
- intros n Sm;apply Cells;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia. }
set(a:=(bo+n2w off)%w);assert(Pos:w2n a=w2n bo+off)by(unfold a;apply frame_slot_offset;pose proof(w2n_lt hp);lia).
pose proof(code_lookup_prior_word lookup codefin next owner tab stop buf cv a (path_mapped _ _ _ _ (path_mapped _ _ _ _ M Sys) At)
New (proj2 Sizes) Look ltac:(lia) Gap ltac:(lia) (proj1(Live _ _ (reached_root _ _))) ltac:(lia) ltac:(lia) ltac:(lia) Code)as W.
pose proof(XBuf _ _ _ At (proj1(Live _ _ (reached_root _ _))))as XB.
pose proof(code_lookup_prior_word lookup codefin next owner tab stop buf cv x (path_mapped _ _ _ _ (path_mapped _ _ _ _ M Sys) At)
New (proj2 Sizes) Look ltac:(lia) Gap ltac:(lia) (proj1(Live _ _ (reached_root _ _))) ltac:(lia) ltac:(lia) ltac:(lia) Code)as WX.
destruct Done as(ready & finish & Visit & Eq & Tail & Frame & Clock);exists ready,finish;split;[exact Visit|split;[exact Tail|split;[exact Frame|split;[exact Clock|split]]]].
- change(memory(state_frame ready)a=memory result a);rewrite Eq;change(memory codefin a=memory result a);rewrite W;apply Cells;lia.
- change(memory(state_frame ready)x=memory result x);rewrite Eq;change(memory codefin x=memory result x);rewrite WX;apply Cells;lia.
Qed.

Theorem block_lookup_x_word input ctxt s0 k sys st last lower bo target owner tab stop rv gb gn (x:word 64):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1d.entry_call start body sys ->reached body sys block_lookup_tail st ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
lower<=clock(snd(evaluate(body,sys))) ->FLOOKUP(globals sys)(strlit "bo")=Some(ValWord bo) ->
w2n bo+88<=w2n owner ->w2n owner+72<=w2n tab ->allocated_through(w2n stop)(globals st) ->
code_row_at st owner tab stop ->has_word st(strlit "addr")target ->
evaluate(block_lookup_tail,st)=(Some(panSem.Return rv),last) ->
(forall en,reached block_lookup_tail st record_read en ->state_frame en=state_frame st ->
has_word en(strlit "addr")target ->reusable_read_record_gap en bo owner tab gb gn) ->
contained_word gb gn x ->w2n x+8<=w2n bo ->w2n sponge_frontier<=w2n x ->
(forall q u nib,reached body sys q u ->FLOOKUP(globals u)nibble_key=Some(ValWord nib) ->w2n nib+64<=w2n x) ->
memory last x=memory st x.
Proof.
intros D start Sys At U P Time Name Old Gap Credit Row Addr Run Own XGap XBo XSp XNib.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ _ _ D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ (path_mapped _ _ _ _ M Sys) At)as Ms.
destruct(block_lookup_frame_reached_read _ st st last target rv (reached_root _ _) (proj1 Ms) Addr Run)
as[Eq|(en & fin & before & done_ & val & MarkAt & Entry & Key & Mark & Next & _ & ReadAt & Read & Exit)].
- change(memory(state_frame last)x=memory st x);now rewrite Eq.
- pose proof(path_mapped _ _ _ _ Ms MarkAt)as Me.
pose proof(proj1(proj2(proj2 Row)))as Fit.
pose proof(reusable_read_preserves_gap_word en fin bo owner tab gb gn val x Me (Own en MarkAt Entry Key) XGap Mark)as W.
assert(Ce:allocated_through(w2n stop)(globals en))by(change(allocated_through(w2n stop)(globals(state_frame en)));now rewrite Entry).
pose proof(mark_heap_credit (w2n stop) _ (proj2 mark_heap_checks) en fin _ Me Ce Mark Logic.I)as Cf.
assert(Cb:allocated_through(w2n stop)(globals before))by(change(allocated_through(w2n stop)(globals(state_frame before)));now rewrite Next).
destruct Cb as(hp & H & Bound & Cap).
pose proof(Qz1a3.reached_trans _ _ _ _ _ _ At ReadAt)as Here.
pose proof(reached_return_time _ _ _ _ Here)as End;rewrite Read in End;cbn[snd]in End.
assert(G:FLOOKUP(globals before)(strlit "bo")=Some(ValWord bo))
by(rewrite(proj2(reached_keeps_key _ _ (proj1 block_output_name_checked) _ _ _ _ (proj1(path_mapped _ _ _ _ M Sys)) (eq_refl:keeps_key(strlit "bo")outside_block_callers body=true) Here));exact Name).
destruct(system_lookup_workspaces after_block_read start sys before lower bo (proj1(proj2 lookup_workspace_sites)) M (declaration_base _ _ _ D) U P Sys Here ltac:(pose proof(evaluate_clock _ _ _ _ Read);lia) G)
as(_ & Front & buf & nib & Klo & Nlo & Live).
pose proof(XNib _ _ _ Here (proj1(proj2(Live _ _ (reached_root _ _)))))as XN.
pose proof(initialized_witness_word input ctxt s0 k before done_ hp nib x lower rv D (Qz1a3.reached_trans _ _ _ _ _ _ Sys Here) H Cap ltac:(lia)
(proj1(proj2(Live _ _ (reached_root _ _)))) ltac:(lia) ltac:(lia) U P Read ltac:(lia))as Witness.
change(memory(state_frame last)x=memory st x);rewrite Exit;change(memory done_ x=memory st x).
rewrite(witness_word_kept before done_ x rv (path_code _ _ (proj1 Ms) _ _ ReadAt) Witness Read).
change(memory(state_frame before)x=memory st x);rewrite Next;change(memory fin x=memory st x);rewrite W.
change(memory(state_frame en)x=memory st x);now rewrite Entry.
Qed.

Theorem system_code_from_block_read_x input ctxt s0 k sys fin lower bo off ret gb gn (x:word 64):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1d.entry_call start body sys ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
lower<=clock fin ->evaluate(body,sys)=(Some(panSem.Return ret),fin) ->FLOOKUP(globals sys)(strlit "bo")=Some(ValWord bo) ->
off+8<=72 ->system_block_lookup_ownership_gap sys lower bo gb gn ->
contained_word gb gn x ->88<=w2n x ->w2n x+8<=w2n bo ->w2n sponge_frontier<=w2n x ->
(forall q u nib,reached body sys q u ->FLOOKUP(globals u)nibble_key=Some(ValWord nib) ->w2n nib+64<=w2n x) ->
(forall q u buf,reached body sys q u ->FLOOKUP(globals u)(strlit "sk_buf")=Some(ValWord buf) ->w2n buf+52<=w2n x) ->
exists ready last,reached body sys system_ext_tail ready /\evaluate(system_ext_tail,ready)=(Some(panSem.Return ret),last) /\
state_frame fin=state_frame last /\clock fin=clock last /\memory ready(bo+n2w off)%w=memory sys(bo+n2w off)%w /\memory ready x=memory sys x.
Proof.
intros D start Sys U P Time Run Name Small OwnG XGap X88 XBo XSp XNib XBuf.
pose proof(ownership_gap_base sys lower bo gb gn OwnG)as Own.
destruct(system_two_marks_with_code_row input ctxt s0 k sys fin lower bo off ret D Sys U P Time Run Name Small)
as(st & last & rv & target & At & Read & Cut & Addr & Fresh & (owner & tab & stop & Row & Old & Gap & Credit & Base & Prefix) & result & Exit & Carry).
destruct(matched_block_lookup_code_row input ctxt s0 k sys st last lower bo off target owner tab stop rv D Sys At U P ltac:(rewrite Run;exact Time) Name Small Old Gap Credit Row Addr Read
(Own st last rv target owner tab stop At Read Cut Addr Row Old Gap Credit Base Prefix))as(Rlast & Word).
pose proof(block_lookup_x_word input ctxt s0 k sys st last lower bo target owner tab stop rv gb gn x D Sys At U P ltac:(rewrite Run;exact Time) Name Old Gap Credit Row Addr Read
(OwnG st last rv target owner tab stop At Read Cut Addr Row Old Gap Credit Base Prefix) XGap XBo XSp XNib)as WordX.
assert(PreX:memory st x=memory sys x)by(apply(proj2(proj2(proj2 Prefix)));lia).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ _ _ D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(returning_marked_heap_floor block_lookup_tail st last (w2n stop) rv (path_code _ _ (path_code _ _ (proj1 M) _ _ Sys) _ _ At) eq_refl eq_refl eq_refl Credit Read)as Limit.
assert(R:code_row_at result owner tab stop)by(change(code_row_at(state_frame result)owner tab stop);now rewrite Exit).
assert(Cr:allocated_through(w2n stop)(globals result))by(change(allocated_through(w2n stop)(globals(state_frame result)));now rewrite Exit).
destruct(matched_code_row_continuation_x input ctxt s0 k sys result fin lower bo off target ret owner tab stop x D Sys U P Time Run Name Small Old Gap Cr R Carry XBuf XBo)
as(ready & finish & Visit & Tail & Frame & Clock & End & EndX).
exists ready,finish;split;[exact Visit|split;[exact Tail|split;[exact Frame|split;[exact Clock|split]]]].
- rewrite End;change(memory(state_frame result)(bo+n2w off)%w=memory sys(bo+n2w off)%w);rewrite Exit;exact(eq_trans Word Fresh).
- rewrite EndX;change(memory(state_frame result)x=memory sys x);rewrite Exit;exact(eq_trans WordX PreX).
Qed.
End Qz2dda.

Module Qz2ddb.

Import Base Classical.
Import panLang.
Import panSem panProps.
Import ffi.
Import Ast.
Import finite_map.
Import string.
Import mlstring.
Import words.
Import SourceSemantics Parameters.

Import Qz1d Qz60f Qz2f5 Qz7e Qz19d Qz3 Qz5 Qz22 Qz437 Qz17 Qz2a3 Qzd8a Qz1a3 Qz50.

Import Qz463.

Import Qz1a2 Qz17 Qz2ff.


Import Qz31c.

Import Qz1.

Import Qzd8a Qz17 Qz1d Qz19d Qz7e Qz50 Qz5 Qz3 Qz1a3.

Import Qz2f5.

Import Qz60f Qz1ecd Qz1a2 Qz50.



Import Qz3 Qz60f Qz1ecd Qz19d Qz7e Qz50 Qz5 Qz1d.

Import Qz463 Qz1b2a Qz17 Qz22 Qz2ff.


Import Base.
Import SourceSemantics.

Import Qz3 Qz1 Qz436 Qz22 Qz17 Qz2ff Qz60f Qz19d Qz7e Qz1a3 Qz5 Qz1d Qz9ec Qz6b7 Qz1a2.

Import Qzd8a.
Import Parameters.
Import extra.

Import Qz50.

Import Qz1ecd Qz463 Qz1b2a.

Import Qz1a3 Qz2f5 Qzd8a Qz437.



Import Qz1fed.

Import Qz2f5 Qz7e Qz19d Qz1a3 Qz1d Qz50 Qz5 Qz3 Qz60f Qz463.

Import Qz50.


Import Qz1d Qz19d Qz7e Qz1a3 Qzd8a Qz5 Qz3 Qz17.


Import Qz1d Qz7e Qz19d Qz5 Qz3 Qz1a3 Qz2f5.



Import list.

Import Qz2f5 Qz1d Qz7e Qz19d Qz5 Qz3 Qz1a3.



Import Qz1f46.


Import Qz1b2a.


Import Qz1d Qz3 Qz5 Qz17 Qzd8a Qz2a3 Qz7e Qz19d Qz1a3 Qz50 Qz2a0 Qz1a2 Qz1.


Import Qz2ff.

Import Qzd6c.






Import Qz60f.

Import Qz1b2a Qz1b68 Qz463 Qz22 Qz437 Qz31c.


Import Qz1b68 Qz1b2a Qz1d Qz60f Qz22 Qz437 Qz17 Qz3 Qz5.

Import Qz3 Qz5 Qz1 Qzd8a Qz2a3 Qz7e Qz50.

Import Qz17 Qz2f5 Qz162 Qz1a3.



Import Qz1a2 Qz2ff Qz19d.










Import Qz60f Qz1d Qz19d Qz437 Qz22.


Import Qz463 Qz1b68 Qz869.





Import Qz31c.




Import Qz1ffa Qz1f46 Qz1ffb.

Import Qz1b2a Qz60f.
Import SourceSemantics SubmissionModel NatE Challenge Observations Parameters.
Import Ast GasLimit.
Import Submission.

Import Qz1fcb Qz1fc4 Qz1ecd Qz463 Qz1fd4 Qz1b68 Qze8 Qz81 Qz82 Qz1d Qze9 Qz12f3 Qz12dd Qzcdb Qz869 Qz437 Qz22 Qz17 Qz3 Qz5 Qz7e.


Import Qz1fed Qz1a3.


Import Qz1b2a Qz1d Qz17 Qz3 Qz5 Qz7e Qz437 Qz22 Qz1 Qz1a3 Qz50 Qz60f Qz2a3 Qz19d Qz2f5.

Import Qzd8a Qz2a3.

Import Qz1f46.

Import Relations.

Import Qz60f Qz31c Qz1 Qzd8a Qz1a3 Qz2ff Qz2a3.
Import Qz1ffa.

Import Qz463.
Import panSem.

Import Qz50.

Import lemmas.

Import Qz3 Qz5 Qz1 Qz17.
Import asm.









Import alignment.




Import Qz7e.

Import Qz50.

Import Qzd8a.

Import Qz1a3 Qz19d Qz2ff.


Import Qz2f5.

Import Qz2ff.

Import Qz2f5.






Import Qz60f.

Import Qz3 Qz5.

Import Qz1 Qz17.


Import Qz7e.

Import Qz1a2.


Import Qz19d Qz2ff Qz1a3 Qz22 Qz1d Qz7e.


Import Qz162.

Import Qz2f5 Qz9fd.





Import Qz50.










Import Qz1b68.



Import Qz1b68.
Import finite_map alist.
Import Qz5 Qz3 Qz7e Qz19d Qz1.






Import Qz1d.




Import Qz1a2.


Import Qz17.





Import Qz1a3.

Import Qz2ff.
Import Challenge SourceSemantics NatE SubmissionModel Observations.

Import Qze9 Qz1d Qz3 Qz17 Qz7e.

Import Qz1c7 Qz5.





Import Qz1a2.


Import Qz7e.






Import Qz463.



Import Qz5 Qz3 Qz7e Qz19d Qz1.

Import Qz1a3 Qz31c.

Import Qz5 Qz1.

Import Qz17.
Import Qz3.


Import Qz7e.


Import alist.
Import panProps.
















Import Qz436 Qz1d Qz22 Qz437.


Import Qz31c.

Import Qz1a3 Qz2f5.

Import Qz31c.

Import Qz19d.

Import Qz60f.


Import Qz3 Qz5 Qz1.







Import Qz17.


Import Qz5 Qz3 Qz7e Qz19d.



Import Qz1d Qzce4 Qzcdb.


Import Qz2a3.


Import Qz3 Qz1 Qz5 Qz17.





Import Qz50.



Import Qz7e Qz1a3.


Import Qz60f.



Import Qz1b68.









Import Qz162.





















Import Qzd8a Qz7e Qz19d Qz5 Qz3 Qz17 Qz2f5 Qz12dd Qz1a3.


Import Qz2ff Qz5 Qz3 Qz50 Qz1a3 Qz1d Qz17 Qz7e.

Import Qz2ff Qz1a3 Qz19d.

Import Qzd8a Qz1 Qz5 Qz3 Qz7e Qz19d Qz2ff Qz17 Qz2f5 Qz162 Qz50.


Import Qz2f5 Qz7e.

Import Qz1a3.

Import Qz3 Qz5 Qz1 Qzd8a Qz2a3 Qz7e Qz50.


Import Qz2f5 Qz1a2 Qz2a0.

Import Qz1a3.

Import Qz2f5.


Import Qz162.

Import Qz2ff.







Import Qzd8a Qz17 Qz162 Qz5 Qz3 Qz7e Qz1.
Import Qz2ff Qz1a3.

Import Qzd8a Qz17 Qz162 Qz5 Qz3 Qz7e Qz1 Qz2ff Qz1a3 Qz50 Qz2f5.




Import Qz3 Qz5 Qz1.

Import Qzd8a Qz2a3 Qz7e Qz50.

Import Qz17 Qz2f5 Qz162 Qz1a3.


Import Qz1a2 Qz2ff Qz19d.








Import Qz2a0.

Import Qz1d.



Import Qz436.

Import Qz22 Qz31c Qz99a.

Import Qz9e3.

Import Qz60f.

Import Qzd6c.






Import Qz437.


Import Qzd63 Qz9ec.

Import Qzced Qz6b7.


Import Qzd66 Qz67b.

Import Qz6b5 Qz9fd.







Import Qz1c7 Qzcdb.

Import Qzd5c Qzce4 Qzce6 Qzce5 Qzd54.




Import words alignment.




















Import Parameters SourceSemantics.
Import option.




Import Qz99a.

Import Qz890.











Import ZArith.










Import Qz162.

Import Classical.


Import Qz5 Qz17 Qz7e Qz1 Qzd6c.

Import Qz6b5.

Import Qz6b7 Qz436.


Import Qz6b5 Qz6b7.

Import Qz5 Qz6b7.

Import Qz9fd Qz67b Qz50.


Import Qz2ff.

Import Qz50.

Import Qz9fd Qzd63 Qzd6c.



Import Qz2f5 Qzd6c.

Import Qz99a Qz2f5 Qz17 Qz2a0.

Import Qzd66.

Import Qz67b.








Import Qzd66.














Import Qz17.

Import Qz162.


Import Qz19d.



Import Qz2f5.


Import Qz3 Qz5 Qz1 Qzd8a Qz1a2 Qz17 Qz2f5.







Import Qz1a2 Qz2a0 Qz2f5.



Import Qz1 Qzd8a Qz7e Qz17 Qz3 Qz5 Qz1a3 Qz2ff Qz2f5.













Import Qz2f5.


Import Qz869 Qz22 Qz437 Qz60f.





Import Qz162.



Import Qz1d Qz7e Qz19d Qz2ff Qz17 Qz5 Qz3 Qz1 Qz50 Qzd8a Qz22 Qz2f5 Qz1a3 Qz2a3.

Import Qzd8a.
Import Qz60f.



Import Qz50 Qz7e Qz5 Qz1d Qz3 Qz19d.



Import Qz3 Qz5 Qz1a3 Qz7e.



Import Qz19d.

Import Qz17.




Import Qz31c Qz60f.

Import Qz436 Qz7e.

Import Qz2f5 Qz50 Qz7e Qz19d Qz1d Qz17 Qz5 Qz3 Qz1a3 Qz1a2 Qz1 Qz2ff.



Import Qzd8a.








Import Qzd8a Qz17 Qz162 Qz5 Qz3 Qz7e Qz1 Qz2ff Qz1a3.

Import Qz9fd.

Import Qz50.

Import Qz2a3 Qz22 Qz869 Qz1b68 Qz1d.

Import Qz162 Qz437.


Import Qz869.

Import Qz1d Qz60f Qz7e Qz19d Qz1a3 Qz22 Qz437 Qz50 Qz17 Qz2ff Qz5 Qz3 Qz2a3 Qz31c Qz1 Qzd8a Qz2f5.


Import Qz1b68.


Import Qz17.





Import Qz17.

Import Qz3 Qz5 Qz1 Qz17.

Import Qz50.




Import Qz5 Qz3 Qz1 Qz50.

Import Qz7e Qz17.




Import Qz7e Qz17.



Import Qz17.

Import Qz50.


Import Qz2a3 Qz19d Qz1d.
Import Qz22 Qz1a2.

Import Qz2f5.

Import Qz463.






Import Qz162.











Import Qz1a2.






Import Qz437.


Import Qz3 Qz5 Qz1 Qz50.







Import Qz17.

Import Qz7e.




Import Qz162 Qz1 Qz67b Qz5 Qz3 Qz17.


Import Qz17 Qz50.

Import Qz2ff.
Import SourceAllocation.




Import Qz67b.









Import Qz67b Qz162.

Import Qzd8a.




Import Qz6b5 Qzd6c.





Import Qz17.

Import Qz2ff Qz1a3.

Import Qz50.




Import Qz2a0.





Import Qzd8a.










Import Qz1a2 Qz1 Qz7e Qz3 Qz5 Qz17 Qz50 Qz1a3.


Import Qz206f.








Import Qz2f5.


Import Qz50.



Import Qz50.



Import Qz162.


Import Qz1b68.




Import Qz31c.



Import Qz3 Qz17 Qz5 Qzd8a Qz7e Qz1.









Import Qz31c.


Import Qz5 Qz3 Qz7e Qz2f5 Qzd8a Qz1a3 Qz17 Qz2ff.

Import Qz17.

Import Qz1b68 Qzd8a.



Import Qz162.





Import Qz17 Qz67b Qz162.

Import Qz1b68.

Import Qz67b.







Import Qz2a0.



Import Qz1b68 Qz60f Qz1d Qz1a3 Qz22 Qz17.


Import Qz31c.






Import Qz1b68.







Import Qz9ec.








Import Qz50.




Import Qz50.



Import Qz2f5.




















Import Qz2a0.



Import Qz3 Qz17.

Import Qz5 Qz7e.










Import Qz5 Qz3 Qz7e Qz1d Qz17 Qz162 Qz50 Qz1 Qz67b.



Import Qz2a0.

Import Qz2f5.


Import Qz67b.

Import Qz1a2 Qz19d Qz2ff.





Import Qz9ec.

Import Qzd63.


Import Qzd6c.

Import Qz9fd Qzd66.






Import Qz6b5.




Import Qz6b5 Qzd63 Qzd6c Qz67b Qz9fd Qz162 Qzd66.

Import Qz2f5 Qz437 Qz436 Qz22 Qz31c Qz17 Qz9e3 Qz60f Qz19d Qz7e Qzd6c Qz5 Qz1d Qz162.
Import Qz67b.

Import Qz3 Qz2f5 Qz99a Qz9e3 Qz19d Qz7e Qz890 Qz5 Qz1d.


Import Qz6b5.

Import Qzd63 Qz9ec.


Import Qz60f.

Import Qz5 Qz3 Qz7e Qz19d Qz2f5 Qz1 Qz6b7.

Import Qz99a Qz1d Qz1a2 Qz17.

Import Qz1a3 Qz1d Qz162.

Import Qz2ff Qz22 Qz6b5 Qz1d.



Import Qz437 Qz1 Qz436.

Import Qz2ff Qz1a2.

Import Qz436.



Import Qz436.


Import Qz31c.

Import Qz2a0.


Import Qz2f5.

Import Qz1c7.

Import Qzcdb.



Import Qzd5c Qzce4 Qzce6 Qzce5 Qz50.

Import Qz9ec.

Import Qz9fd Qzced Qzd54.


Import Qzd66.



Import Qz67b Qzd6c.

Import Ast HostMemory.

Import Qz2a0 Qz3 Qz1 Qz437 Qz436 Qz22 Qz17 Qz2ff Qz50 Qz7e Qz1a3 Qzd6c Qz5 Qz1d Qz162 Qz1a2.


Import Qz9fd Qz67b Qzd8a.

Import Qz6b5 Qzd66 Qzd6c.





Import Qz6b5.

Import Qz6b5 Qz3 Qz1 Qz17 Qz50 Qzd6c Qz5 Qz67b Qz9fd Qz162 Qzd66.


Import Qz2a0 Qz3 Qz1 Qz17 Qz2ff Qz7e Qz50 Qzd6c Qz5.


Import Qz67b.

Import Qzd63.

Import Qzd66.


Import Qzd66.



Import Qzd6c.




Import Qz9e3.



Import Qzced.




Import Qzd6c Qz9ec.








Import Qz5 Qz3 Qz6b5 Qzd6c Qz9fd Qz67b Qz162.





Import Qz5 Qz3 Qz1 Qz17 Qz162.

Import Qz7e Qz19d Qz60f Qz1d.


Import Qz1a3 Qz162.

Import Qz50.








Import Qz67b.







Import Qz2a0 Qz2f5.


Import Qz6b5.


Import Qz2ff.

Import Qz99a Qz436 Qz2ff.




Import Qz890 Qz9e3.






Import Qz67b.

Import Qzd6c.




Import Qz5 Qz3 Qz162 Qz17 Qz1 Qz1a2.

Import Qz2a0.

Import Qz2f5.


Import Qz19d Qz1d Qz437 Qz7e Qz17 Qz50.

Import Qz7e Qz50 Qz1.

Import Qz5 Qz3.

Import Qz2a3.

Import Qz3 Qz17 Qz5.


Import Qz5 Qz7e Qz19d.

Import Qz2f5.

Import Qz31c.


Import Qz1a3 Qz162.

Import Qz436.

Import Qz1a2.








Import Qz2ff Qz1a3.


Import Qz2f5.






Import Qz437 Qz22.
















Import Qz5 Qz3 Qz1 Qz17 Qzd8a.



Import Qz7e Qz19d Qz2ff.


Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.

Import Qz17 Qz1d Qz3 Qz5 Qz7e Qz22 Qz81 Qz82 Qze8 Qz869 Qze9.

Import Qz12f3 Qz12dd Qzcdb.






Import Qz22 Qz437 Qz17.








Import Qz3 Qz5 Qz7e Qz1 Qzd8a Qz17.






Import Qz67b.

Import Qz67b Qzd66 Qzd6c Qz9ec.


Import Qz67b.







Import Qz162.



Import Qz5 Qz3 Qz1.

Import Qz17.

Import Qz162 Qzd6c Qz9fd.


Import Qz67b.

Import Qz3 Qz1 Qzd5c Qz17 Qz2ff Qzd63 Qz50 Qz7e Qzd6c Qz5 Qz67b Qz162.

Import Qz6b5 Qzd66.


Import Qz67b Qzd6c.


Import Qz162.




Import Qz162.

Import Qz1 Qz5 Qz3.

Import Qz17 Qz7e.

Import Qz17 Qz2f5.




Import Qz162.

Import Qz3 Qz1 Qz5 Qz17.

Import Qz162 Qz5 Qz3.









Import Qz50.




Import Qz67b.






Import Qz9fd Qzd6c.







Import Qz67b.









Import Qz22 Qz437 Qz2f5.





Import Qz17 Qz1d Qz5 Qz3 Qz22 Qz437 Qz7e Qz162.

Import Qz2ff Qz1a3 Qz50 Qz1a2 Qz1 Qz2f5 Qzd8a Qz19d Qz9fd.


Import Qz67b.





Import Qz2ff.



Import Qz1a3 Qz60f Qz437 Qz869.




Import Qz1b2a.


Import Qz1b68 Qz463.



Import Qzd63 Qzd5c Qzd54.

Import Qz60f Qz5 Qz3.

Import Qz7e Qz19d Qz2f5.

Import Qz1 Qz6b7 Qz99a.

Import Qz1d Qz17 Qz1a2 Qz1a3.

Import Qz162.

Import Qz2ff Qz22 Qz6b5.

Import Qz437 Qz436.



Import Qz31c.

Import Qz2a0.

Import Qz1c7 Qzcdb.

Import Qzd5c.

Import Qzce4 Qzce6 Qzce5 Qz50 Qz9ec Qz9fd Qzced.

Import Qzd54 Qz67b.

Import Qzd63 Qzd66.

Import Qz9e3.



Import Qzd6c.
































Import Qz2a3.



Import Qz19d Qz1a3.






Import Qz437.

Import Qz1b68.



Import Qzd8a.








Import Qz6b5 Qz50 Qzd6c Qz67b Qz9fd Qz162 Qzd66.




Import Qz22 Qz1d.

Import Qz436 Qz60f.








Import Qz9fd Qz67b Qzd8a.

Import Qz2a0.





Import Qz9ec.







Import Qzd6c Qz2f5.






Import Qz5.

Import Qz7e.

Import Qz7e Qz5.



Import Qz1a3.







Import Qz5 Qz3 Qz17.


Import Qz60f Qz437.

Import Qz5 Qz7e Qz19d.


Import Qz5 Qz3 Qz7e.

Import Qz50.


Import Qz1.


Import Qz2ff.

Import Qzd6c.

Import Qz67b Qzd6c.



Import Qzd8a.


Import Qz7e.


Import Qz17.



Import Qz5 Qz3 Qz7e Qz19d.

Import Qz1.


Import Qz5 Qz17 Qz7e Qz1d Qz1a3 Qz162 Qz19d.

Import Qz3 Qz1.

Import Qz1a2.



Import Qz7e.







Import Qz50.


Import Qz5 Qz17.

Import Qzd63.


Import Qzd6c Qz162.

Import Qz67b.




Import Qzd8a.




Import Qz437 Qz22.


Import Qz50 Qz5 Qz3 Qz7e Qz19d Qz2a3 Qz1d Qz1a2.


Import Qz31c Qz2a3 Qz19d Qz7e Qz5 Qz1d.

Import Qz2083 Qz207f Qz207e Qz207d.

Import Qz2a3.
Import Qz5 Qz3 Qz7e Qz1.

Import Qz1d Qz17.

Import Qz2ff Qz22.

Import Qz436.












Import Qz869.



Import Qz2f5 Qz31c Qz19d.

Import Qz162.


Import Qzd8a.


Import Qz1d Qz22 Qz17 Qz2ff Qz2a3 Qz3 Qz5 Qz50 Qz869 Qz7e Qz437 Qz2a0.

Import Qz1fed Qz1b2a.



Import Qz2a3.
Import Qz9ec.

Import Qz5 Qz3 Qz7e Qz19d Qz2f5 Qz1 Qz6b7.

Import Qz99a Qz1d Qz1a2 Qz17.

Import Qz1a3 Qz162.

Import Qz2ff Qz22 Qz6b5.

Import Qz437 Qz436.






Import Qz1c7.


Import Qz67b.










Import Qzd8a.



Import Qz14f7.












Import Qzced.




Import Qz2ff Qzd8a.








Import Qzd63.


Import Qzd63.


Import Qz9fd Qz162.



Import Qzd6c.



Import Qzd8a.


Import Qzd63.

Import Qzd63 Qz67b.



Import Qz9e3.

















Import Qz9fd Qzd66.






Import Qz2a3.



Import Qzd8a.

























Import Qz463.





































Import Qz1d Qz17.

Import Qz5 Qz3 Qz7e Qz2a3 Qz1d.

Import Qz1.

Import Qz22 Qz17 Qz2ff Qz869.


Import Qz5 Qz7e Qz2a3 Qz1d.


Import Qz19d.


















Import Qz1a3.


Import Qz5 Qz3 Qz7e Qz19d Qz2f5 Qz1.

Import Qz1d Qz17.

Import Qz1a3 Qz162.

Import Qz2ff Qz22 Qz6b5.


Import Qz437 Qz436.
Import Qz31c.

Import Qzcdb.
Import Qzce4 Qzce6 Qz50.

Import Qz9fd Qzced.


Import Qzd63.
























Import Qzce6 Qz31c.





Import Qzd63.



Import Qzd63.


Import Qz5 Qz3 Qz7e Qz19d Qz2f5 Qz1.

Import Qz99a Qz1d Qz17.
Import Qz2ff.

Import Qz436.
Import Qzce4 Qzce6 Qzce5.


Import Qz14f7.




Import Qz5 Qz3 Qz7e Qz19d Qz2a3 Qz1d Qz1a2.

Import Qz19d Qz1.



Import Qz31c.

Import Qz1d.


Import Qz31c.


Import Qz2083.

Import Qz2a3 Qz2f5 Qz60f Qz7e Qz19d Qz1d Qz17 Qz5 Qz3 Qz2ff Qz162 Qz22 Qz1.

Import Qz437.

Import Qz1a3 Qz31c.



Import Qz9fd Qzd6c.

Import Qz31c Qzd8a.



Import Qz1a3 Qz1fed.

Import Qz437.


Import Qzd6c.



Import Qz2c73.

Import Qzd8a Qz50 Qz1a3 Qz1 Qz2f5 Qz7e Qz19d Qz2ff Qz17 Qz1d Qz5 Qz3 Qz1a2.

Import Qz162 Qz1599 Qz67b.

Import Qzd8a.


Import Qz1 Qz2f5 Qz7e Qz19d Qz2ff Qz17 Qz1d Qz5 Qz3 Qz1a2.

Import Qzd8a Qz22 Qz437 Qz1a3 Qz31c Qz60f.

Import Qz2a3 Qz1b2a Qz7e Qz437.





Import Qz1a3.

Import Qz6b7 Qz22 Qz437.


Import Qzd8a.





Import Qz60f.


Import Qz31c Qz2a0 Qz1a3.

Import Qz162 Qzd8a.




Import Qz2f5 Qz5 Qz17 Qz1d Qz1a3 Qz7e Qz1.



Import Qzd6c Qz17 Qz9fd Qz162 Qz1 Qz50 Qz7e Qz5 Qz3 Qzd8a.


Import Qz17.


Import Qz50.






Import Qz5 Qz3 Qz2f5.




Import Qz437 Qzd6c Qz1599 Qz67b Qz162 Qzd8a Qz1a3 Qz50 Qz7e Qz19d Qz1d Qz17 Qz5 Qz3 Qz2ff Qz2a3 Qz1 Qz22 Qz60f Qz2f5.



Import Qz436 Qz9ec Qzd8a Qz1a2.



Import Qz2ff Qz17 Qz1d Qz19d Qz7e Qz1a3.

Import Qz5 Qz3 Qz1a2.



Import Qz9fd Qz67b Qz162 Qzd63 Qzd66 Qz6b5 Qz17 Qz1d Qz7e Qz19d Qz1a3 Qz50 Qz2ff Qz1 Qz3 Qz5 Qz2f5.


Import Qzd6c.

Import Qz1599.

Import Qz2f5 Qz50.




Import Qz2a0.








Import Qz17.


Import Qz2f5.

Import Qz2ff.

Import Qz1d Qz7e Qz19d Qz17 Qz2ff Qz3 Qz5.

Import Qz1a3 Qz1 Qz1a2 Qz2f5.

Import Qzd8a.

Import Qz2f5.


Import Qz2f5.

Import Qz9fd Qz67b.

Import Qz162.




Import Qz9fd Qz67b Qz1 Qz2a0 Qz162 Qz17 Qz7e Qz5 Qz3.

Import Qz5 Qz3 Qz162 Qz17 Qz50 Qz7e Qz9fd Qz67b Qz2a0 Qz1.



Import Qzd6c.

Import Qz67b Qz9fd Qz162.

Import Qzd66.


Import Qz17dc Qz3 Qz2f5 Qz1 Qz14f7 Qz436 Qz31c Qz17 Qz2ff Qz7e Qz1a3 Qz5 Qz67b Qz9fd Qz162 Qz1a2 Qz173e.

Import Qzd6c Qz9fd Qz50 Qz67b.



Import Qzd6c.





Import Qz9fd Qz67b Qz2f5 Qz17 Qz1d Qz5 Qz3 Qz7e Qz19d Qz1 Qz162 Qz2ff Qz1a3.

Import Qzd6c.



Import Qz9fd Qzd6c Qz67b Qz162 Qz7e Qz1a3 Qz50 Qz17 Qz1d Qz5 Qz3 Qz1.











Import pan_commonProps.

Import Qz9ec Qz14f7 Qzd5c Qz436.

Import Qz9fd Qzd63 Qz1433 Qz67b Qz162.

Import Qzd6c.

Import Qzd66 Qz1 Qz1a3 Qz17 Qz5 Qz3 Qz19d Qz7e.

Import Qz6b5 Qzd66.









Import Qzd6c Qzd66 Qz162 Qz67b Qz9fd Qz1.

Import Qzd63.

Import Qz6b5.



Import Qz1d Qz2f5 Qz1a2 Qz7e Qz9fd.


Import Qz6b5.


Import Qz9fd.

Import Qzd6c.





Import Qzd6c.


Import Qz1a3 Qz2ff Qz1a2 Qz2f5.



Import Qz2c7d.

Import Qz2f5.



Import Qz1599 Qz67b Qz162.




Import Qz7e.

Import Qz2ff.

Import Qz2f5 Qz1d Qz1 Qz50 Qz17 Qz22 Qz19d.

Import Qz5 Qz3 Qz1a2 Qz2a0 Qz162 Qz1a3 Qz7e.


Import Qz17 Qz162.

Import Qz2a0.






Import Qz7e Qz50.






Import Qz1a3 Qz2f5.

Import Qz67b.









Import Qz2f5.








Import Qz6b5 Qz67b Qz9fd Qzd6c Qz162 Qzd66.




Import Qz436.








Import Qz9fd.

Import Qz9fd.


Import Qz162 Qz1d Qz1a3 Qz19d Qz7e Qz1 Qz17 Qz5 Qz3 Qz2ff Qz437 Qz22.


Import Qz9fd Qz67b.

Import Qz50.

Import Qz2f5.



Import Qz436.


Import Qz1d Qz7e Qz19d Qz5 Qz3 Qz1 Qz2ff Qz1a2.

Import Qz17 Qz1d.

Import Qz1a3.







Import Qz5 Qz3 Qz7e Qz19d Qz1a3 Qz2ff Qz17 Qz1d Qz1a2 Qz162 Qz1.

Import Qz17.


Import Qz1d Qz436 Qz22.





Import Qz9fd Qz67b Qz1 Qz2a0 Qz162 Qz17 Qz7e Qz5 Qz3.

Import Qzd6c Qz50 Qz5 Qz7e Qz19d.

Import Qzd66.

Import Qz31c Qz2ff Qz1a3 Qz7e.

Import Qz5 Qz3 Qz7e Qz17.

Import Qz5 Qz3 Qz2f5 Qz99a Qz17 Qz19d Qz7e Qz1a3 Qz1d Qz6b7 Qz162.

Import Qz437 Qz22 Qz9ec Qzced Qz17 Qz67b Qz9fd.

Import Qz1.

Import Qz2a0.


Import Qz1 Qz7e Qz19d.

Import Qz1a2.

Import Qz3 Qz17 Qz2ff Qz5 Qz50 Qz67b.


Import Qz1a3 Qz1d Qz162.


Import Qzd6c Qz67b Qz9fd Qzd63.



Import Qz9fd Qz67b Qz162.

Import Qz3 Qz1 Qz7e Qz17 Qz1d Qz19d Qz2ff.


Import Qz5 Qz3 Qz7e Qz19d Qz17 Qz1a2 Qz2ff Qz1a3 Qz50 Qz162 Qz2f5 Qz1 Qz22.




Import Qz1d Qz2a0 Qz67b.








Import Qz7e Qz17 Qz1599 Qz67b Qz162 Qz1 Qz2ff Qz22 Qz5 Qz3.

Import Qz50 Qz2f5 Qz31c Qz1a2.



Import Qz463 Qz7e Qz19d Qz5 Qz2f5.

Import Qz5 Qz1.

Import Qz3.





Import Qz31c Qz1d Qz1a3 Qz162.

Import HostMemory.

Import Qz162 Qz19d.


Import Qz3 Qz5 Qz1.

Import Qz2a0 Qz17.





Import Qz5.

Import Qz1a2.


Import Qz436.




Import Qz1a2.


Import Qz2ff Qz1a3.

Import Qzd6c.








Import Qz67b Qz9fd.

Import Qz1599.

Import Qzd66.




Import Qzd6c Qz9fd.




Import Qz9e3 Qz436 Qz22 Qz60f Qz17 Qz1d Qz5 Qz7e Qz19d Qz1a3 Qz162 Qzd66 Qzd63 Qz6b5 Qz9fd Qz67b Qz9ec Qz50 Qz1 Qz2ff.




Import Qz3.
























Import Qz3 Qz5 Qz7e Qz19d Qz99a Qz9e3 Qz162 Qz1d Qz1a3 Qz17 Qz1.

Import Qz890 Qz2f5 Qz1a2.


Import Qz436.

Import Qz3 Qz5 Qz7e Qz19d Qz1d Qz17 Qz1a3 Qz162 Qz1.


Import Qz436.

Import Qz2f5.






Import Qz9e3 Qz890.

Import Qz9e3.

Import Qz9e3.




Import Qz1a2.

Import Qz60f.

Import Qz2a3 Qz22 Qz162 Qz437.

Import Qz2f5 Qz1a3 Qz2ff.


Import Qz3 Qz5 Qz7e Qz19d Qz1d Qz17 Qz1a3 Qz162 Qz1.


Import Qz7e.



Import Qz5 Qz7e Qz19d Qz1a3 Qz31c.







Import Qz19d Qz2f5.

Import Qz6b5.



Import Qz1a2 Qz6b7 Qz2a3 Qz99a Qz9e3 Qz2ff.

Import Qz2f5.

Import Qz9e3 Qz31c Qz60f Qz2f5 Qz17 Qz1d Qz7e Qz19d Qz5 Qz3 Qz2ff Qz1a3 Qz22 Qz437 Qz162 Qz436.

Import Qz9e3.



Import Qz2f5 Qz437 Qz22 Qz17 Qz9e3 Qz60f Qz19d Qz7e Qz1a3 Qz5 Qz162 Qz1d Qz1a2.







Import Qz2ff Qz17 Qz6b5 Qz7e Qz19d Qz1a3 Qz1 Qz5 Qz3 Qz162 Qz67b Qz1a2.


Import Qz5 Qz1 Qz7e Qz3.



Import Qz50 Qz1a3 Qz7e Qz17 Qz1d Qz19d Qz2ff Qz162 Qz1 Qz5 Qz3 Qz1a2 Qz2f5.






Import Qz7e Qz1a3 Qz2f5 Qz1a2.


Import Classical_Prop FunctionalExtensionality PropExtensionality.


Import Qz1a2.



Import Qz162 Qz7e Qz1a3.














Import Qz162 Qz7e.

Import Qz9fd.


Import Qz50.


Import Qz1d Qz3 Qz5 Qz7e Qz19d Qz1a3 Qz17 Qz1.


Import Qz50 Qz1 Qz2ff Qz162.
Import Parameters.




Import Qz7e.



Import Qz2ff Qz50.







Import Qzd6c.

Import Qzd66 Qz1d Qz50 Qz2ff.

Import Qz2f5.






Import Qz1 Qz17 Qz7e Qz50 Qz5 Qz162.


Import Qz17 Qz19d Qz3 Qz5 Qz1.

Import Qz7e Qz1d Qz1a3 Qz50.

Import Qz1a2 Qz2a0.




Import Qz162.








Import Qz2f5 Qz1a2 Qz2a0.




Import list rich_list.

Import Qz7e Qz5 Qz3 Qz1.







Import Qz436.

Import Qz3.

Import Qz1a3 Qz1a2.


Import Qz1.

Import Qz3 Qz5 Qz7e Qz436 Qz1d Qz1a3 Qz17.

Import Qz437.

Import Qz60f.


Import Qz2a0 Qz3 Qz1 Qz17 Qz2ff Qz50 Qz19d Qz7e Qz1a3 Qz162 Qz1a2.
Import Qz5.








Import FunctionalExtensionality PropExtensionality.


Import Qz437.


Import Qz1d Qz3 Qz5 Qz7e Qz19d Qz2ff Qz17 Qz22 Qz437 Qz60f Qz1 Qz2a3.





Import Qzce4 Qzcdb.
Import Qzce5 Qzce6 Qz50.

Import Qzced Qz9ec.

Import Qzd54.


Import Qz5 Qz3 Qz1a3.

Import Qz5 Qz3 Qz1 Qz2a0 Qz17.

Import Qz162.

Import Qz2a0 Qz7e Qz1.

Import Qz1a2 Qz1d Qz7e Qz19d Qz2ff.


Import Qz9ec Qzced.



Import Qzd5c Qzd54 Qzd63.



Import Qzced Qz99a Qz2f5 Qz1d Qz19d Qz7e Qz17 Qz3 Qz5 Qz1a3 Qz9ec Qz6b7 Qz437 Qz22 Qzd6c.

Import Qz6b5 Qz9ec.

Import Qz3 Qz2f5 Qz99a Qz17 Qz19d Qz7e Qz1a3 Qz5 Qz1d Qz6b7 Qz162 Qz1a2.

Import Qzd6c.




Import Qz2c7d.

Import Qz2c7d.


Import Qzd66 Qz9fd Qz162 Qz1 Qz50.


Import Qz2c7d.




Import Qz2ce8 Qz2ce7.


Import Qz9e3 Qz436 Qz22 Qz60f Qz17 Qz1d Qz5 Qz7e Qz19d Qz1a3 Qz162 Qzd66 Qzd63 Qz6b5 Qz9fd Qz67b Qz9ec Qz50 Qz1 Qz2ff.

Import Qz437 Qz3.

Import Qz31c.

Import Qz1a2.

Import Qz17dc.

Import Qz173e Qz184d.



Import Qz12dd Qz2a0.



Import Qz184b Qz14f7.

Import Qz2f5 Qz99a Qz173e.

Import Qzced.

Import Qzce6 Qzcdb Qz184e.









Import Qzced.


Import Qz1d Qz7e Qz5 Qz3 Qz1 Qz17 Qz2ff Qz1a3 Qz437 Qz22 Qz19d Qz60f Qz31c Qz1a2 Qzce6 Qz1c7 Qz14f7 Qz162.

Import Qz50.

Import Qz173e Qz2a0.

Import Qz14f7 Qz1a2 Qz1d Qz5 Qz3 Qz7e Qz19d Qz17 Qz2ff Qz1a3 Qz60f Qz162 Qz2a0.







Import Qz14f7 Qz436 Qz162 Qz1d Qz7e Qz1a3 Qz31c Qz60f Qz1 Qz5 Qz3 Qz17 Qz22 Qz19d Qz2ff.








Import Qz173e Qz14f7 Qzd5c.

Import Qz3 Qz5 Qz7e Qz1c7 Qz2ff Qz17 Qz60f Qz1a2 Qz1a3 Qz1d.

Import Qz31c Qz2f5.



Import Qz1a2.


Import Qz162 Qz5 Qz3 Qz1 Qz17 Qz2ff Qz1d Qz7e Qz1a2.

Import Qz1c7.

Import Qz1a3 Qz50 Qz31c.

Import Qz60f Qz184e Qz173e Qz14f7.

Import Qz2776 Qz19a3.



Import Qz19a3 Qz1c7 Qz198c.




Import Qz184e.

Import Qz19a3 Qz184e Qz198c Qz1c7 Qz14f7.

Import Qz2f5 Qz99a.



Import Qz1a2 Qz14f7 Qz2a0 Qz60f.





Import Qz19a3 Qz198c Qz1c7.

Import Qz19a8 Qz184b.



Import Qz2d5f.

Import Qz19a9.




Import Qz14f7 Qzd5c Qz1d Qzce4 Qzcdb Qzce6 Qzced Qz99a Qz2f5 Qz17 Qz22 Qz19d Qz7e Qz5 Qz3 Qz2ff Qz50 Qz1a3 Qz1 Qz437 Qz60f Qz436 Qz9ec.

Import Qz112e.



Import Qz2f5 Qz10dc Qz1c7 Qz1d Qz17 Qz5 Qz3 Qz7e Qz31c Qz60f Qz2ff Qz1a3.

Import Qzce4 Qzce6 Qzce5 Qz19d.

Import Qz2a0.

Import Qzcdb.

Import Qz112e Qz10dc.

Import Qz2776.

Import Qzce4 Qz2776.
Import Qz2d6d Qz2d6e Qz19a8.


Import Qz112e Qz31c Qz17e3.


Import Qz14f7 Qz184b.


Import Qz184e Qz9fd Qz6b5.
Import Qzce4 Qzce5 Qz50.

Import Qzce6 Qz31c Qz60f.


Import Qz14f7 Qzd5c.
Import Qz184b Qz184d Qz19a5 Qz2d6f Qz17e3.





Import Qz19ac.


Import Qz19a5 Qz2d6f Qz17e3.


Import Qzced Qz9ec.


Import Qz2d5f.

Import Qz19ac.

Import Qz19a9 Qz19a5 Qz19a3.

Import Qz19a3 Qz19ac Qz19a9 Qz184d Qz7e Qz19d Qz1d Qz1 Qz5 Qz3 Qz17 Qz2ff Qz1a3 Qz22 Qz437 Qz17dc Qz9ec Qz67b Qz162 Qz1a2 Qz60f Qz436 Qzd8a Qz1c7 Qzced.

Import Qz31c Qz198c.

Import Qz9fd.
Import List.

Import Qz19a3 Qz14f7 Qz67b Qz9fd Qz162 Qz7e Qz19d Qz1d Qz17 Qz2ff Qz1a3 Qz60f Qz1a2 Qz1c7 Qz50 Qz173e.

Import Qz19a5 Qzce4 Qzcdb Qz184e Qz9ec Qz17e3 Qz5 Qz3.

Import Qz10dc Qz17e3 Qz112e Qz1d Qz31c.

Import Qz9fd Qzd66 Qzd63 Qz6b5 Qz9ec Qz1 Qz50 Qz5 Qz3 Qz7e Qz19d Qz17 Qz1d Qz162 Qz67b.

Import Qz2a0.

Import Qzd63 Qzd66 Qz9fd Qzd6c Qz6b5 Qz162 Qz67b Qzd54 Qzd5c Qz3 Qz1 Qz7e Qz17 Qz22 Qz2ff.

Import Qzd63 Qz9fd Qz9ec Qzd6c Qz67b.

Import Qzd6c.

Import Qz19a9 Qz184e.



Import Qz1d Qz7e Qz1a3 Qz1 Qz1a2 Qz17dc Qz436 Qz31c Qz60f Qz17 Qz5 Qz3 Qz437 Qz22 Qz2ff Qz162.


Import Qz31c Qz198c Qz1c7.

Import Qz19d.



Import Qz2dcd Qzced.

Import Qz19a8 Qz437 Qz22.


Import Qz2f5 Qz31c.



Import Qz99a Qz2f5 Qz1a3 Qzced.

Import Qz19a9 Qz19ac.

Import Qz2a0 Qz21ed Qz2f5 Qz437 Qz2212 Qz19ac Qz436 Qz22 Qz31c Qz99a Qz17 Qz2ff Qz60f Qz7e Qz10dc Qz1a3 Qz1d Qz6b7 Qz162 Qz1a2.

Import Qz19a8.

Import Qz1c7.

Import Qz2dce.

Import Qz5 Qz3 Qz7e Qz17 Qz1d Qz2ff Qz1a3 Qz10dc Qz1c7.

Import Qz112e Qzce4 Qzcdb Qz19a3 Qz184e Qz173e Qz17e3 Qz14f7 Qz31c Qz60f Qz50 Qz1a3 Qz19d Qz162 Qz2a0.




Import Qz2ff Qz1a2.







Import Qz6b7.


Import Qz2ff.


Import Qz3 Qz5 Qz7e Qz19d Qz436 Qz162 Qz1d Qz1a3 Qz17 Qz1.

Import Qz2f5.


Import Qz1a2.

Import Qz2ff.


Import Qz99a Qz6b7 Qz2f5 Qz19d.

Import Qz2a0 Qz3 Qz17 Qz2ff Qz19d Qz7e Qz50 Qz5 Qz162 Qz1a2.


Import Qz99a Qz1a3 Qz2f5.





Import Qz19a9.

Import Qz869 Qz1a2.

Import Qz162 Qz1c7 Qz2ff Qz1.



Import Qz10dc Qz2f5.


Import Qz1c7.

Import Qz2a0.

Import Qz1c7 Qz31c.


Import Qz869.


Import Qz5 Qz3 Qz19d Qz7e Qz1d Qz99a.



Import Qz60f Qz17 Qz2ff Qz31c Qz1 Qz162.

Import Qz2f5.

Import Qz1a3 Qz2a0.


Import Qz10dc.

Import Qz5 Qz3 Qz7e Qz19d Qz1d Qz17 Qz1a2 Qz869.

Import Qz2a0 Qz1c7 Qz1a3 Qz1 Qz22 Qz437 Qz436 Qz3 Qz5.

Import Qz2a0.


Import Qz3 Qz5 Qz162 Qz2a0 Qz17.


Import Qz7e Qz2f5 Qz1a2.

Import Qz890 Qz1d Qz1a2.

Import Qz9e3 Qz19d.

Import Qz99a Qz1a3 Qz7e Qz19d Qz1d Qz3 Qz5 Qz1.


Import Qz436 Qz162 Qz22.

Import Qzced Qz2f5 Qz6b7 Qz9e3 Qz890 Qz99a.

Import Qz2dcf Qz2dce Qz21ed Qz2212.

Import Qz2dd5.

Import Qzd63 Qzd5c Qzd6c Qzce4 Qzce6 Qzce5 Qz869 Qz60f Qz67b.















Import Qzd6c.


Import Qzd6c.

Import Qzd6c.






Import Qz1a2 Qz17e3 Qz50.

Import Qzce6 Qzce4 Qzcdb Qz2a3 Qz1 Qz2a0 Qz50 Qz60f Qz22 Qz2ff Qz1a3 Qz1d Qz17 Qz5 Qz3 Qz19d Qz7e.

Import Qz14f7 Qz437.

Import Qz1599.




Import Qzd8a.


Import Qz19a9 Qz184e Qz9fd.

Import Qz7e.


Import Qz19a3.

Import Qzce4 Qzce6.
Import Qz2dd6.

Import Qzce6.
Import Qzce4 Qz31c Qzcdb.
Import Qz1f54.


Import Qz2dd8.

Import Qz9e3.


Import Qz1433.

Import Qzd63.

Import Qz67b.
Import Qz2dd9 Qz2dda Qz2dd8.
Open Scope N_scope.
Local Opaque guestAst guest_table.

Local Abbreviation body:=(function_body guestFn_process_unchecked_system_transaction).

(* The gap entry read table at a guarded state: the account index table of the guard catalog, apart from the environment gap. *)
Lemma guard_entry_read_table_gap(first:state 64 HostMemory.HostMemory)bo arr pl rows n bs ws(s:state 64 HostMemory.HostMemory):
guarded_transaction_state first bo arr pl rows n bs ws s ->block_environment_rows s bs bo ->
88<=w2n(block_key_address bs) ->w2n(block_key_address bs)+24<=w2n bo ->
forall owner,heap_ptr_at s owner ->entry_system_read_table_gap s owner bo(block_key_address bs)(w2n bo-w2n(block_key_address bs)).
Proof.
intros(Ms & [O C] & Ptr & RowsR) Env K88 KBo owner H.
destruct(C ws eq_refl)as((BsG & _) & _ & Ix & _).
destruct Ix as(h & log & buf & items & r & Hh & _ & _ & _ & _ & _ & Bl & Gr & ND & Bounds & _).
unfold heap_ptr_at in H,Hh;rewrite H in Hh;injection Hh as <-.
pose proof(Env owner items Bl(fun q In=>proj1(proj1 Gr q In)))as Apart.
destruct(row_binding_member s bs _ _ account_index_table Bl ltac:(apply List.in_or_app;right;left;reflexivity))as(pre & r0 & post & -> & Slot & Width & Stride).
assert(In0:List.In r0(pre++r0::post))by(apply List.in_or_app;right;left;reflexivity).
destruct(proj1(seed_runtime_group _ _ _ _ Gr)r0 In0)as(Ready & Sep).
assert(OwnBs:buffer_block_regions bs pl rows n log bo arr buf bs 80)by(unfold buffer_block_regions,withdrawal_block_regions;tauto).
assert(OwnBo:buffer_block_regions bs pl rows n log bo arr buf bo 72)
by(unfold buffer_block_regions,withdrawal_block_regions,journal_output_regions,request_output_regions;tauto).
destruct(Bounds _ _ OwnBs)as(Lo & _ & Hi);destruct(Bounds _ _ OwnBo)as(BLo & _ & _).
exists bs,r0;split;[exact BsG|split;[exact Slot|split;[exact Lo|split;[exact Hi|split;[exact BLo|split;[exact Ready|split;[exact Stride|split]]]]]]].
- exact(proj1(apart_as_segments _ _)Sep bo 72 OwnBo).
- split;[exact K88|split;[lia|split;[lia|]]].
exact(proj1(apart_as_segments _ r0)(Apart r0 In0)_ _(conj eq_refl eq_refl)).
Qed.

(* The x floors on every state reached in a system body entered below exec_call. *)
Lemma located_floors(before sys:state 64 HostMemory.HostMemory)(x:word 64):
panSem.code before=guest_table ->reached exec_call before body sys ->environment_located before x ->
w2n sponge_frontier<=w2n x /\
(forall q u nib,reached body sys q u ->FLOOKUP(globals u)nibble_key=Some(ValWord nib) ->w2n nib+64<=w2n x) /\
(forall q u buf,reached body sys q u ->FLOOKUP(globals u)(strlit "sk_buf")=Some(ValWord buf) ->w2n buf+52<=w2n x).
Proof.
intros CodeB Rs(Sp & _ & Nib & Sk & _).
pose proof location_keys_checked as(CSk & CJ & CBs & CNib & CWs).
split;[exact Sp|split].
- intros q u nib Ru Hn;pose proof(reached_trans _ _ _ _ _ _ Rs Ru)as Rq.
rewrite(proj2(reached_keeps_key _ _ CNib _ _ _ _ CodeB(eq_refl:keeps_key nibble_key after_mpt_calls exec_call=true)Rq))in Hn.
exact(Nib nib Hn).
- intros q u buf Ru Hb;pose proof(reached_trans _ _ _ _ _ _ Rs Ru)as Rq.
change(FLOOKUP(globals u)sk_key=Some(ValWord buf))in Hb.
rewrite(proj2(reached_keeps_key _ _ CSk _ _ _ _ CodeB(eq_refl:keeps_key sk_key after_init_name exec_call=true)Rq))in Hb.
pose proof(Sk buf Hb);lia.
Qed.

(* The writer facts of one system body run, without the prefix decomposition (now proved). *)





(* A completed system call preserves the joint invariant, given the writers of its body run. *)



(* bb60: the x prefix decomposition proved inside the call step. *)
End Qz2ddb.

Module Qz2ddc.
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
Import extra.
Import asm.
Import SourceSemantics Parameters.
Import Qz60f Qz46 Qz5 Qz3 Qz7e Qz19d Qz2f5 Qz1 Qz1d Qz17 Qz22 Qzdb Qzcdb Qz50 Qz9ec Qzfd7 Qz9b6 Qz19a3 Qz17e3 Qz2a3 Qz1599 Qzd8a Qz19a9 Qz19ae Qz2a17 Qz29fa.
Open Scope N_scope.
Local Opaque guestAst guest_table.
Local Abbreviation body:=(function_body guestFn_process_unchecked_system_transaction).
Import Qz2aa8.
Theorem joined_body_adapter input ctxt s0 k b sys fin rv(first:state 64 HostMemory.HostMemory)lower bo arr pl rows n bs ws(x:word 64):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
reached Qz1d.entry_call start beacon_call_site b ->has_word b(strlit "pl")pl ->
reached Qz1d.entry_call start body sys ->evaluate(body,sys)=(Some(panSem.Return rv),fin) ->lower<=clock fin ->
88<=w2n bo ->w2n(block_key_address bs)<=w2n bo ->w2n bo<=w2n arr+128 ->w2n x+8<=w2n bo ->w2n ws+8<=w2n bs ->
guarded_transaction_state first bo arr pl rows n bs ws sys ->block_environment_rows sys bs bo ->memory sys x=memory first x ->
(* catalog writers *)
w2n(block_key_address bs)+52<=w2n x ->
(forall s t child,reached body sys prepared s ->active_child s child ->
evaluate(prepared,s)=(Some(panSem.Return(ValWord child)),t) ->lower<=clock t ->
forall a,system_early_catalog_cells pl bo a ->memory t a=memory s a) ->
joined_incorporation sys fin rv bs pl rows n bo arr ws ->
(* the external tail callbacks for bo+24 and x, and the x prefix keep *)
pm_callbacks start sys lower(bo+n2w 24)%w ->pm_callbacks start sys lower x ->
(exists ready last,reached body sys system_ext_tail ready /\evaluate(system_ext_tail,ready)=(Some(panSem.Return rv),last) /\
state_frame fin=state_frame last /\clock fin=clock last /\
memory ready(bo+n2w 24)%w=memory sys(bo+n2w 24)%w /\memory ready x=memory sys x) ->
guarded_transaction_state first bo arr pl rows n bs ws fin /\block_environment_rows fin bs bo /\memory fin x=memory first x.
Proof.
intros D start Pr Sv Rb Pl Sys Run Tfin BoLo KeyBo BoTop XBo WsBs G Gap W XKey Keep Inc CB24 CBx(ready & last & R & Tail & Frame & Clock & Prefix & PreX).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qz22.declaration_domain guestAst _ s0 D)).
pose proof G as(Ms & [O C] & Ptr & Rows).
destruct(joined_system_return input ctxt s0 k b sys fin rv lower bs pl rows n bo arr ws D Rb Pl Sys Run Tfin Pr Sv WsBs Keep Inc(C ws eq_refl))
as(Cz & Count & RowsF0 & IKeep).
pose proof(local_callbacks_of start sys lower _ (path_code _ _ (proj1 M) _ _ Sys) CB24(fun u v Ru Ev=>proj1(IKeep u v Ru Ev) 24 ltac:(lia)))as L24.
pose proof(local_callbacks_of start sys lower _ (path_code _ _ (proj1 M) _ _ Sys) CBx(fun u v Ru Ev=>proj2(IKeep u v Ru Ev)x XKey XBo))as Lx.
assert(Bo:FLOOKUP(globals sys)(strlit "bo")=Some(ValWord bo)).
{ destruct O as(h0 & key0 & owner0 & tab0 & _ & _ & _ & _ & (N & _) & _);exact N. }
assert(BoArr88:w2n bo+88<=w2n arr)by(destruct O as(h1 & buf1 & bs1 & tab1 & _ & _ & _ & BA & _);exact BA).
pose proof(path_code _ _(proj1 M)_ _ Sys)as Code.
assert(Name:FLOOKUP(globals ready)(strlit "bo")=Some(ValWord bo))
by(rewrite(proj2(reached_keeps_key _ _(proj1 block_output_name_checked)_ _ _ _ Code(eq_refl:keeps_key(strlit "bo")outside_block_callers body=true)R));exact Bo).
assert(Tl:lower<=clock last)by lia.
pose proof(ext_tail_word_local input ctxt s0 k sys ready last lower bo(bo+n2w 24)%w rv D Pr Sv Sys R Tail Tl Name
ltac:(rewrite frame_slot_offset by(pose proof(w2n_lt arr);change(dimword 64)with 18446744073709551616 in *;lia);lia)L24)as K24.
pose proof(ext_tail_word_local input ctxt s0 k sys ready last lower bo x rv D Pr Sv Sys R Tail Tl Name ltac:(lia)Lx)as Kx.
assert(F24:memory fin(bo+n2w 24)%w=memory sys(bo+n2w 24)%w).
{ change(memory(state_frame fin)(bo+n2w 24)%w=memory sys(bo+n2w 24)%w);rewrite Frame;change(memory last(bo+n2w 24)%w=memory sys(bo+n2w 24)%w).
rewrite K24;exact Prefix. }
assert(Fx:memory fin x=memory sys x).
{ change(memory(state_frame fin)x=memory sys x);rewrite Frame;change(memory last x=memory sys x).
rewrite Kx;exact PreX. }
destruct(system_rows_from_base_frame sys fin bs bo arr KeyBo BoTop (fun _=>RowsF0) Gap Rows)as(GapF & RowsF).
split;[|split;[exact GapF|rewrite Fx;exact W]].
split;[exact(mapped_preserved _ _ _ _ Run Ms)|split;[split|split]].
- exact(catalog_request_output_value fin bo arr pl rows n bs ws _ Cz(eq_trans Count(request_output_count_value sys bo arr _ O))).
- intros c ->;exact Cz.
- unfold gas_cell;rewrite F24;exact Ptr.
- exact RowsF.
Qed.
End Qz2ddc.

Module Qz2ddd.
Import Base Classical.
Import panLang.
Import panSem panProps.
Import ffi.
Import Ast.
Import finite_map.
Import string.
Import mlstring.
Import words.
Import SourceSemantics Parameters.
Import Base.
Import SourceSemantics.
Import Parameters.
Import extra.
Import list.
Import SourceSemantics SubmissionModel NatE Challenge Observations Parameters.
Import Ast GasLimit.
Import Submission.
Import Relations.
Import panSem.
Import lemmas.
Import asm.
Import alignment.
Import finite_map alist.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import alist.
Import panProps.
Import words alignment.
Import Parameters SourceSemantics.
Import option.
Import ZArith.
Import Classical.
Import SourceAllocation.
Import Ast HostMemory.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Qz3 Qz2f5 Qz1 Qz14f7 Qz436 Qz31c Qz17 Qz2ff Qz7e Qz1a3 Qz5 Qz67b Qz1a2 Qz173e.
Import pan_commonProps.

Import HostMemory.

Import Classical_Prop FunctionalExtensionality PropExtensionality.
Import Parameters.
Import list rich_list.
Import FunctionalExtensionality PropExtensionality.

Import List.

Import Qz1d Qz60f Qz2f5 Qz7e Qz19d Qz3 Qz5 Qz22 Qz437 Qz17 Qz2a3 Qzd8a Qz1a3 Qz50 Qz463 Qz1a2 Qz2ff Qz31c Qz1 Qz1ecd Qz1b2a Qz436 Qz9ec Qz6b7 Qz1fed Qz1f46 Qz2a0 Qz1b68 Qz869 Qz1ffa Qz1ffb Qz1fcb Qz1fc4 Qz1fd4 Qze8 Qz81 Qz82 Qze9 Qz12f3 Qz12dd Qzcdb Qz1c7 Qzce4 Qz99a Qzced Qz67b Qzce6 Qzce5 Qz206f Qz2083 Qz207f Qz207e Qz207d Qz14f7 Qz2c73 Qz1599 Qz2c7d Qz2ce8 Qz2ce7 Qz173e Qz184d Qz184b Qz2776 Qz19a3 Qz198c Qz19a8 Qz2d5f Qz19a9 Qz112e Qz10dc Qz1877 Qz2d6d Qz2d6e Qz17e3 Qz19a5 Qz2d6f Qz19ac Qz2dcd Qz2dce Qz2dcf Qz21ed Qz2212 Qz2dd5 Qz2dd6 Qz1f54 Qz2dd8 Qz2dd9 Qz2dda Qz2ddb Qz2a17.
Open Scope N_scope.
Local Opaque guestAst guest_table.
Local Abbreviation body:=(function_body guestFn_process_unchecked_system_transaction).
Import Qz2aa8 Qz2ddc.
Definition body_writers62(start:state 64 HostMemory.HostMemory)lower bo arr pl rows n bs ws(x:word 64)(sys fin:state 64 HostMemory.HostMemory)(rv:panSem.v 64):Prop:=
(forall s t child,reached body sys prepared s ->active_child s child ->
evaluate(prepared,s)=(Some(panSem.Return(ValWord child)),t) ->lower<=clock t ->
forall a,system_early_catalog_cells pl bo a ->memory t a=memory s a) /\
joined_incorporation sys fin rv bs pl rows n bo arr ws /\
pm_callbacks start sys lower(bo+n2w 24)%w /\
pm_callbacks start sys lower x.
Definition call_writers5(start:state 64 HostMemory.HostMemory)lower bo arr pl rows n bs ws(x:word 64)(first u:state 64 HostMemory.HostMemory)args:Prop:=
forall ls rv z,let sys:=set_locals ls(dec_clock u) in
system_call_entry args u sys ->reached Qz1d.entry_call start body sys ->
guarded_transaction_state first bo arr pl rows n bs ws sys ->block_environment_rows sys bs bo ->memory sys x=memory first x ->
evaluate(body,sys)=(Some(panSem.Return rv),z) ->lower<=clock z ->
body_writers62 start lower bo arr pl rows n bs ws x sys z rv.

(* A completed system call preserves the joint invariant, given the writers of its body run. *)
Theorem system_call_step5 input ctxt s0 k b(u v first:state 64 HostMemory.HostMemory)args lower bo arr pl rows n bs ws(x:word 64):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
reached Qz1d.entry_call start beacon_call_site b ->has_word b(strlit "pl")pl ->
88<=w2n bo ->w2n(block_key_address bs)<=w2n bo ->w2n bo<=w2n arr+128 ->w2n x+8<=w2n bo ->w2n ws+8<=w2n bs ->
reached Qz1d.entry_call start(panLang.Call(Some(None,None))(strlit "process_unchecked_system_transaction")args)u ->panSem.code u=guest_table ->
evaluate(panLang.Call(Some(None,None))(strlit "process_unchecked_system_transaction")args,u)=(None,v) ->lower<=clock v ->
call_writers5 start lower bo arr pl rows n bs ws x first u args ->
forall before:state 64 HostMemory.HostMemory,panSem.code before=guest_table ->
reached exec_call before(panLang.Call(Some(None,None))(strlit "process_unchecked_system_transaction")args)u ->environment_located before x ->
88<=w2n(block_key_address bs) ->w2n(block_key_address bs)+24<=w2n bo ->w2n(block_key_address bs)+52<=w2n x ->
guarded_transaction_state first bo arr pl rows n bs ws u /\block_environment_rows u bs bo /\memory u x=memory first x ->
guarded_transaction_state first bo arr pl rows n bs ws v /\block_environment_rows v bs bo /\memory v x=memory first x.
Proof.
intros D start U P Rb Pl BoLo KeyBo BoTop XBo WsBs Ru Code Run Tv CW before CodeB RuB Loc K88 KBo KX(G & Gap & Wx).
destruct(open_system_call2 u v args Code Run)as(ls & rv & z & Body & -> & Rs & Ent).
assert(Tz:lower<=clock z)by exact Tv.
assert(E1:state_frame(set_locals ls(dec_clock u))=state_frame u)by reflexivity.
pose proof(guarded_transaction_frame first bo arr pl rows n bs ws u _ E1 G)as Gs.
assert(Gaps:block_environment_rows(set_locals ls(dec_clock u))bs bo)by(change(block_environment_rows(state_frame(set_locals ls(dec_clock u)))bs bo);rewrite E1;exact Gap).
assert(Ws:memory(set_locals ls(dec_clock u))x=memory first x)by(change(memory(state_frame(set_locals ls(dec_clock u)))x=memory first x);rewrite E1;exact Wx).
destruct(CW ls rv z Ent(reached_trans _ _ _ _ _ _ Ru Rs)Gs Gaps Ws Body Tz)as(Keep & Inc & CB24 & CBx).
destruct(located_floors before _ x CodeB(reached_trans _ _ _ _ _ _ RuB Rs)Loc)as(XSp & XNib & XBuf).
assert(Bo:FLOOKUP(globals(set_locals ls(dec_clock u)))(strlit "bo")=Some(ValWord bo)).
{ pose proof Gs as(_ & [O _] & _);destruct O as(h0 & key0 & owner0 & tab0 & _ & _ & _ & _ & (N & _) & _);exact N. }
pose proof(entry_table_system_ownership_gap _ lower bo _ _(guard_entry_read_table_gap first bo arr pl rows n bs ws _ Gs Gaps K88 ltac:(lia)))as Own.
assert(XGap:contained_word(block_key_address bs)(w2n bo-w2n(block_key_address bs))x)by(unfold contained_word;lia).
pose proof(system_code_from_block_read_x input ctxt s0 k _ z lower bo 24 rv _ _ x D(reached_trans _ _ _ _ _ _ Ru Rs)U P Tz Body Bo ltac:(lia)
Own XGap ltac:(lia) XBo XSp XNib XBuf)as Dec.
destruct(joined_body_adapter input ctxt s0 k b(set_locals ls(dec_clock u))z rv first lower bo arr pl rows n bs ws x D U P Rb Pl
(reached_trans _ _ _ _ _ _ Ru Rs)Body Tz BoLo KeyBo BoTop XBo WsBs Gs Gaps Ws KX Keep Inc CB24 CBx Dec)as(Gz & Gapz & Wz).
assert(E2:state_frame(set_locals(locals u)z)=state_frame z)by reflexivity.
split;[exact(guarded_transaction_frame first bo arr pl rows n bs ws z _ E2 Gz)|split].
- change(block_environment_rows(state_frame(set_locals(locals u)z))bs bo);rewrite E2;exact Gapz.
- change(memory(state_frame(set_locals(locals u)z))x=memory first x);rewrite E2;exact Wz.
Qed.

(* bb62: one concrete incorporation recovers the catalog, both words and both row invariants. *)
Definition timed_package_for62(eligible:word 64->Prop)(start:state 64 HostMemory.HostMemory)(lower:N):=
forall b bo arr pl rows n bs ws,reached Qz1d.entry_call start beacon_call_site b ->lower<=clock b ->has_word b(strlit "pl")pl ->
prior_withdrawal_catalog b bo arr pl rows n bs ws ->w2n ws+8<=w2n bs ->eligible ws ->
let guard:=guarded_transaction_state b bo arr pl rows n bs ws in
let inv:=transaction_request_invariant bo arr pl rows n bs(fun c=>c=ws)(F:=HostMemory.HostMemory) in
(forall be,FLOOKUP(globals b)(strlit "be")=Some(ValWord be) ->
call_writers5 start lower bo arr pl rows n bs ws(be+n2w 32)%w b b beacon_args /\
forall h hargs,reached first_system_site b history_call_site h ->
history_call=panLang.Call(Some(None,None))(strlit "process_unchecked_system_transaction")hargs ->
call_writers5 start lower bo arr pl rows n bs ws(be+n2w 32)%w b h hargs) /\
(forall u v rv,reached Qz1d.entry_call start tx_body u ->evaluate(tx_body,u)=(Some(panSem.Return rv),v) ->lower<=clock v ->guard u ->
block_environment_rows u bs bo ->(guard v /\block_environment_rows v bs bo) /\
forall be,FLOOKUP(globals u)(strlit "be")=Some(ValWord be) ->memory v(be+n2w 32)%w=memory u(be+n2w 32)%w) /\
(forall iter,lower<=clock iter ->reached Qz1d.entry_call start tx_iteration iter ->iteration_input_bounded iter /\iteration_descriptor_ceiling iter).



Theorem package_for62 input ctxt s0 k lower (eligible:word 64->Prop):
(forall cell,w2n sponge_frontier<=w2n cell ->eligible cell) ->
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1d.entry_call start(lower+1) ->saved_pair_words Qz1d.entry_call start(lower+1) ->
timed_package_for62 eligible start(lower+1) ->invocation_warming_package start(lower+1).
Proof.
intros Eligible D start U P Res sc Site Time.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(declaration_base _ _ _ D)as B.
destruct(timed_beacon_system_at_invoke2 input ctxt s0 k sc(lower+1)D U P Site Time)
as(b & sys & bo & arr & pl & rows & n & bs & ws & Rb & Tb & Rsys & Tsys & Gsys & Msys & Ws & Pl & Sw & Low & Cat).
pose proof(reached_trans _ _ _ _ _ _ Rb Rsys)as Root.
pose proof(initialized_receipt_catalog_seed input ctxt s0 k sys(lower+1)b b bs pl rows n bo arr ws D Root Tsys U P Rb eq_refl Cat)as Receipt.
pose proof(first_encoded_descriptor_seed input ctxt s0 k sys(lower+1)b b bs pl rows n bo arr ws D Root Tsys U P Rb eq_refl Cat)as Seed.
destruct(beacon_initial_block_rows input ctxt s0 k sys(lower+1)b b bs pl rows n bo arr ws D Root Tsys U P Rb eq_refl Cat)as(BsBase & Tables & KeyBo).
pose proof(first_receipt_vector_geometry input ctxt s0 k sys(lower+1)b b bs pl rows n bo arr ws D Root Tsys U P Rb eq_refl Cat)as Vectors.
destruct Vectors as(rcs0 & count0 & logs & logdata & stable & data & (_ & _ & _ & Fields) & _).
destruct(Fields 64(n2w 0)ltac:(right;right;right;right;right;left;reflexivity))as(_ & _ & Zero).
pose proof(beacon_block_receipt_rows input ctxt s0 k sys(lower+1)b b bs pl rows n bo arr ws D Root Tsys U P Rb eq_refl Cat)as Rows.
pose proof Receipt as(pub & rcs & count & _ & _ & _ & BsBo & BoR & RA & _).
pose proof Cat as(_ & _ & _ & hp & dir & parts & records & zones & keybuf & floor & _ & _ & _ & _ & _ & KeyEnd & _).
assert(BoLo:88<=w2n bo)by(change sourceBase with 2701131776 in BsBase;lia).
assert(BoArr:w2n bo<=w2n arr)by lia.
assert(Sponge:w2n sponge_frontier<=w2n bs)by lia.
assert(Gb:guarded_transaction_state b bo arr pl rows n bs ws b).
{ split;[exact(path_mapped _ _ _ _ M Rb)|split;[split|split]].
- exact(catalog_request_output_value b bo arr pl rows n bs ws _ Cat Zero).
- intros c ->;exact Cat.
- reflexivity.
- exact Rows. }
destruct(Res b bo arr pl rows n bs ws Rb Tb Pl Cat Low (Eligible ws Sw))as(SysJ & BodyGap & Spans).
destruct(invoke_site_origin start sc M Site)as(en & mid & Ren & Fresh & Path).
pose proof(path_clock_bound _ _ _ _ (cut_path_reaches _ _ _ _ _ Path))as Tm.
pose proof(evaluate_clock _ _ _ _ Fresh)as Te.
destruct(block_entry_word start b(lower+1)M B U P Rb Tb)as(before & Rbefore & ToB & BeB & Entry).
pose proof(path_clock_bound _ _ _ _ ToB)as Tbb.
destruct(environment_locations_cut input ctxt s0 k(lower+1)D U P before Rbefore ltac:(lia))as(be & hpE & Be & Hp & Room & Digit & Loc).
assert(BeAtB:FLOOKUP(globals b)(strlit "be")=Some(ValWord be))by(rewrite BeB;exact Be).
destruct(Entry(be+n2w 32)%w hpE Hp Room)as(Mfirst & BoB).
assert(Ehp:hpE=bo).
{ pose proof(proj1(proj1(proj2 Gb)))as(h0 & key0 & owner0 & tab0 & _ & _ & _ & _ & (N & _) & _).
rewrite BoB in N;injection N as E;exact E. }
subst hpE.
pose proof location_keys_checked as(CSk & CJ & CBs & CNib & CWs).
pose proof(proj2(reached_keeps_key _ _ CBs _ _ _ _(proj1(path_mapped _ _ _ _ M Rbefore))(eq_refl:keeps_key(strlit "bs")after_init_name exec_call=true)ToB))as KBs.
pose proof Cat as((BsG0 & _) & _).
assert(XBs:w2n bs+72<=w2n(be+n2w 32)%w).
{ apply(proj2(proj2(proj2(proj2(proj2 Loc)))));rewrite<-KBs;exact BsG0. }
assert(Bs88:88<=w2n bs)by(change sourceBase with 2701131776 in BsBase;lia).
pose proof(proj1(proj2 Tables))as BeforeKey.
assert(KeyBound:w2n(block_key_address bs)+52<=w2n bo).
{ destruct(initialized_system_key_address input ctxt s0 k sys _ sys D Root(reached_root _ _))as(bs0 & Bs0 & Sk).
rewrite Gsys in Bs0,Sk.
pose proof Cat as((BsG & _) & (index & h & key & log & owner & tab & _ & Key & _ & _ & _ & KeyEnd2 & LogEnd & _) & _).
rewrite BsG in Bs0;injection Bs0 as <-;rewrite Sk in Key;injection Key as <-;lia. }
assert(KeyX:w2n(block_key_address bs)+52<=w2n(be+n2w 32)%w).
{ destruct(initialized_system_key_address input ctxt s0 k sys _ sys D Root(reached_root _ _))as(bs0 & Bs0 & Sk).
rewrite Gsys in Bs0,Sk.
pose proof Cat as((BsG & _) & _).
rewrite BsG in Bs0;injection Bs0 as <-.
rewrite(proj2(reached_keeps_key _ _ CSk _ _ _ _(proj1(path_mapped _ _ _ _ M Rbefore))(eq_refl:keeps_key sk_key after_init_name exec_call=true)ToB))in Sk.
pose proof(proj1(proj2(proj2(proj2 Loc)))_ Sk);lia. }
assert(K88:88<=w2n(block_key_address bs))by lia.
assert(KBo24:w2n(block_key_address bs)+24<=w2n bo)by lia.
destruct beacon_call_shape as(Sb & Ab).
destruct history_call_is_system as(hargs & Ah).
assert(BeaconJ:forall bret,evaluate(beacon_call,b)=(None,bret) ->lower+1<=clock bret ->
(guarded_transaction_state b bo arr pl rows n bs ws b /\block_environment_rows b bs bo /\memory b(be+n2w 32)%w=memory b(be+n2w 32)%w) ->
guarded_transaction_state b bo arr pl rows n bs ws bret /\block_environment_rows bret bs bo /\memory bret(be+n2w 32)%w=memory b(be+n2w 32)%w).
{ intros bret Run0 T0 J0.
assert(CallAt:reached beacon_call_site b beacon_call b)by(rewrite Sb;eapply reached_child;[apply reached_root|apply seq_left_run]).
rewrite Ab in Run0,CallAt.
exact(system_call_step5 input ctxt s0 k b b bret b _(lower+1)bo arr pl rows n bs ws(be+n2w 32)%w D U P Rb Pl BoLo KeyBo ltac:(lia)Room Low
(reached_trans _ _ _ _ _ _ Rb CallAt)(path_code _ _(proj1 M)_ _ Rb)Run0 T0(proj1(SysJ be BeAtB))before(path_code _ _(proj1 M)_ _ Rbefore)(reached_trans _ _ _ _ _ _ ToB CallAt)Loc K88 KBo24 KeyX J0). }
assert(HistJ:forall h hret,reached first_system_site b history_call_site h ->evaluate(history_call,h)=(None,hret) ->lower+1<=clock hret ->
(guarded_transaction_state b bo arr pl rows n bs ws h /\block_environment_rows h bs bo /\memory h(be+n2w 32)%w=memory b(be+n2w 32)%w) ->
guarded_transaction_state b bo arr pl rows n bs ws hret /\block_environment_rows hret bs bo /\memory hret(be+n2w 32)%w=memory b(be+n2w 32)%w).
{ intros h hret Rh Run0 T0 J0.
assert(CallAt:reached history_call_site h history_call h).
{ change(reached(Seq history_call after_history)h history_call h);eapply reached_child;[apply reached_root|apply seq_left_run]. }
pose proof(reached_trans _ _ _ _ _ _(reached_trans _ _ _ _ _ _ Rb Rh)CallAt)as Rs.
rewrite Ah in Run0,Rs.
exact(system_call_step5 input ctxt s0 k b h hret b _(lower+1)bo arr pl rows n bs ws(be+n2w 32)%w D U P Rb Pl BoLo KeyBo ltac:(lia)Room Low
Rs(path_code _ _(proj1 M)_ _(reached_trans _ _ _ _ _ _ Rb Rh))Run0 T0(proj2(SysJ be BeAtB)h hargs Rh Ah)before(path_code _ _(proj1 M)_ _ Rbefore)ltac:(rewrite<-Ah;exact(reached_trans _ _ _ _ _ _ ToB(reached_trans _ _ _ _ _ _ Rh CallAt)))Loc K88 KBo24 KeyX J0). }
assert(JointAt:forall init,reached Qz1d.entry_call start(Seq tx_loop tx_loop_tail)init ->lower+1<=clock init ->
guarded_transaction_state b bo arr pl rows n bs ws init /\block_environment_rows init bs bo /\memory init(be+n2w 32)%w=memory b(be+n2w 32)%w)
by(intros init R Ti;exact(joint_prefix_actual input ctxt s0 k b b init(lower+1)bo arr pl rows n bs ws(be+n2w 32)%w D M B U P BoLo ltac:(lia)Room XBs Rb eq_refl
(conj Gb(conj(initial_environment_rows b bs bo BsBase Tables)eq_refl))BeaconJ HistJ R Ti)).
assert(Init:forall init,reached Qz1d.entry_call start(Seq tx_loop tx_loop_tail)init ->guarded_transaction_state b bo arr pl rows n bs ws init)
by(intros init R;exact(proj1(JointAt init R(transaction_loop_entry_cut start en init(lower+1)M Ren ltac:(lia) R)))).
assert(InitC:forall init,reached Qz1d.entry_call start(Seq tx_loop tx_loop_tail)init ->
guarded_transaction_state b bo arr pl rows n bs ws init /\block_environment_rows init bs bo)
by(intros init R;pose proof(JointAt init R(transaction_loop_entry_cut start en init(lower+1)M Ren ltac:(lia) R))as(G0 & H0 & _);exact(conj G0 H0)).
assert(KW:kloop_word start(lower+1+1)).
{ intros b' init be' Rb' R Ti Beb.
pose proof(unique_beacon_call_state start b' b(proj1 M)Rb' Rb)as ->.
rewrite BeAtB in Beb;injection Beb as <-.
exact(proj2(proj2(JointAt init R ltac:(lia)))). }
assert(StateAt:forall x,reached Qz1d.entry_call start tx_body x ->lower+1<=clock x ->
guarded_transaction_state b bo arr pl rows n bs ws x /\block_environment_rows x bs bo).
{ intros x Rx Tx.
exact(guarded_transaction_environment_rows start b x(lower+1)bo arr pl rows n bs ws M B U P InitC
(fun u v rv Ru Ev Tv C=>proj1(BodyGap u v rv Ru Ev Tv(proj1 C)(proj2 C)))Rx Tx). }
assert(Body:forall u v rv,reached Qz1d.entry_call start tx_body u ->evaluate(tx_body,u)=(Some(panSem.Return rv),v) ->
lower+1<=clock v ->guarded_transaction_state b bo arr pl rows n bs ws u ->guarded_transaction_state b bo arr pl rows n bs ws v).
{ intros u v rv Ru Ev Tv _;pose proof(evaluate_clock _ _ _ _ Ev)as Tuv.
destruct(StateAt u Ru ltac:(lia))as(Gu & Hu);exact(proj1(proj1(BodyGap u v rv Ru Ev Tv Gu Hu))). }
assert(RetAt:returning_environment_word start(lower+1+1)).
{ intros u v rv be2 Ru Ev Tv Hbe;pose proof(evaluate_clock _ _ _ _ Ev)as Tuv.
destruct(StateAt u Ru ltac:(lia))as(Gu & Hu);exact(proj2(BodyGap u v rv Ru Ev ltac:(lia) Gu Hu)be2 Hbe). }
assert(EnvRows:forall pre,reached Qz1d.entry_call start tx_body pre ->lower+1+1<=clock pre ->
transaction_request_invariant bo arr pl rows n bs(fun c=>c=ws)pre ->block_environment_rows pre bs bo)
by(intros pre Rp Tp _;exact(proj2(StateAt pre Rp ltac:(lia)))).
pose proof(guarded_warm_k input ctxt s0 k b(lower+1)bs pl rows n bo arr ws D U P RetAt KW Init
(fun u v r Ru Ev Tv Gu=>Body u v r Ru Ev ltac:(lia) Gu)(fun iter T0 R0=>proj1(Spans iter T0 R0))(path_mapped _ _ _ _ M Rb)
Seed Low Sponge Bs88 BeforeKey KeyBound BsBo BoArr KeyEnd EnvRows)as Warm.
destruct(guarded_invocation_site_closed input ctxt s0 k b b(lower+1)bs pl rows n bo arr ws D U P Rb Tb Pl(path_mapped _ _ _ _ M Rb)Cat Receipt Seed Low
BoLo BoArr Sponge BsBo KeyEnd Init Body Spans Warm sc Site Time)as(Wc & JB & Lk).
split;[|exact Lk].
exists bo,arr,pl,rows,n,bs,ws,bo;split;[exact Wc|split;[lia|exact JB]].
Qed.
End Qz2ddd.

Module Qz2dde.
Import Qz2a18.
Import Base Classical.
Import panLang.
Import panSem panProps.
Import ffi.
Import Ast.
Import finite_map.
Import string.
Import mlstring.
Import words.
Import SourceSemantics Parameters.
Import Base.
Import SourceSemantics.
Import Parameters.
Import extra.
Import list.
Import SourceSemantics SubmissionModel NatE Challenge Observations Parameters.
Import Ast GasLimit.
Import Submission.
Import Relations.
Import panSem.
Import lemmas.
Import asm.
Import alignment.
Import finite_map alist.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import alist.
Import panProps.
Import words alignment.
Import Parameters SourceSemantics.
Import option.
Import ZArith.
Import Classical.
Import SourceAllocation.
Import Ast HostMemory.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Qz3 Qz2f5 Qz1 Qz14f7 Qz436 Qz31c Qz17 Qz2ff Qz7e Qz1a3 Qz5 Qz67b Qz1a2 Qz173e.
Import pan_commonProps.

Import HostMemory.

Import Classical_Prop FunctionalExtensionality PropExtensionality.
Import Parameters.
Import list rich_list.
Import FunctionalExtensionality PropExtensionality.

Import List.

Import Qz1d Qz60f Qz2f5 Qz7e Qz19d Qz3 Qz5 Qz22 Qz437 Qz17 Qz2a3 Qzd8a Qz1a3 Qz50 Qz463 Qz1a2 Qz2ff Qz31c Qz1 Qz1ecd Qz1b2a Qz436 Qz9ec Qz6b7 Qz1fed Qz1f46 Qz2a0 Qz1b68 Qz869 Qz1ffa Qz1ffb Qz1fcb Qz1fc4 Qz1fd4 Qze8 Qz81 Qz82 Qze9 Qz12f3 Qz12dd Qzcdb Qz1c7 Qzce4 Qz99a Qzced Qz67b Qzce6 Qzce5 Qz206f Qz2083 Qz207f Qz207e Qz207d Qz14f7 Qz2c73 Qz1599 Qz2c7d Qz2ce8 Qz2ce7 Qz173e Qz184d Qz184b Qz2776 Qz19a3 Qz198c Qz19a8 Qz2d5f Qz19a9 Qz112e Qz10dc Qz1877 Qz2d6d Qz2d6e Qz17e3 Qz19a5 Qz2d6f Qz19ac Qz2dcd Qz2dce Qz2dcf Qz21ed Qz2212 Qz2dd5 Qz2dd6 Qz1f54 Qz2dd8 Qz2dd9 Qz2dda Qz2ddb Qz2a17.
Open Scope N_scope.
Local Opaque guestAst guest_table.
Local Abbreviation body:=(function_body guestFn_process_unchecked_system_transaction).
Import Qz2aa8 Qz2ddc.
Import Qz2ddd Qz2c6a.
Definition timed_package_residuals64(start:state 64 HostMemory.HostMemory)(lower:N):=
forall b bo arr pl rows n bs ws,reached Qz1d.entry_call start beacon_call_site b ->lower<=clock b ->has_word b(strlit "pl")pl ->
prior_withdrawal_catalog b bo arr pl rows n bs ws ->w2n ws+8<=w2n bs ->w2n sponge_frontier<=w2n ws ->
let guard:=guarded_transaction_state b bo arr pl rows n bs ws in
let inv:=transaction_request_invariant bo arr pl rows n bs(fun c=>c=ws)(F:=HostMemory.HostMemory) in
(forall be,FLOOKUP(globals b)(strlit "be")=Some(ValWord be) ->
forall h hargs,reached first_system_site b history_call_site h ->
history_call=panLang.Call(Some(None,None))(strlit "process_unchecked_system_transaction")hargs ->
call_writers5 start lower bo arr pl rows n bs ws(be+n2w 32)%w b h hargs) /\
(forall u v rv,reached Qz1d.entry_call start tx_body u ->evaluate(tx_body,u)=(Some(panSem.Return rv),v) ->lower<=clock v ->guard u ->
block_environment_rows u bs bo ->(guard v /\block_environment_rows v bs bo) /\
forall be,FLOOKUP(globals u)(strlit "be")=Some(ValWord be) ->memory v(be+n2w 32)%w=memory u(be+n2w 32)%w) /\
(forall iter,lower<=clock iter ->reached Qz1d.entry_call start tx_iteration iter ->iteration_input_bounded iter /\iteration_descriptor_ceiling iter).

Import Qz2213 Qz2c5d.
Theorem package_of_residuals64 input ctxt s0 k lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1d.entry_call start(lower+1) ->saved_pair_words Qz1d.entry_call start(lower+1) ->
timed_package_residuals64 start(lower+1) ->invocation_warming_package start(lower+1).
Proof.
intros D start U P Res.
refine(package_for62 input ctxt s0 k lower (fun ws=>w2n sponge_frontier<=w2n ws)
(fun _ H=>H) D U P _).
intros b bo arr pl rows n bs ws Rb Tb Pl Cat Low Sw.
destruct(Res b bo arr pl rows n bs ws Rb Tb Pl Cat Low Sw)as(SysJ & Rest).
split;[|exact Rest].
intros be E;split;[|exact(SysJ be E)].
intros ls rv z sys Entry Root Guard Rows Word Run Cut.
pose proof(beacon_env_room input ctxt s0 k b (lower+1) bo arr pl rows n bs ws be D U P Rb Tb Cat E)as Room.
pose proof(beacon_env_band beacon_args sys input ctxt s0 k b (lower+1) bo arr pl rows n bs ws be D U P Rb Tb Cat E Entry Root)as Band.
exact(beacon_join_from_storage input ctxt s0 k b sys z (lower+1) bs pl rows n bo arr ws (be+n2w 32)%w rv
D Rb Pl Entry Root U P Cut Run Cat Sw Low Band Room
(fun j=>beacon_journal_band beacon_args sys j input ctxt s0 k b (lower+1) bo arr pl rows n bs ws be D U P Rb Tb Cat E Entry Root)).
Qed.
End Qz2dde.

Module Qz2ddf.
Import Base Classical.
Import panLang.
Import panSem panProps.
Import ffi.
Import Ast.
Import finite_map.
Import string.
Import mlstring.
Import words.
Import SourceSemantics Parameters.
Import Base.
Import SourceSemantics.
Import Parameters.
Import extra.
Import list.
Import SourceSemantics SubmissionModel NatE Challenge Observations Parameters.
Import Ast GasLimit.
Import Submission.
Import Relations.
Import panSem.
Import lemmas.
Import asm.
Import alignment.
Import finite_map alist.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import alist.
Import panProps.
Import words alignment.
Import Parameters SourceSemantics.
Import option.
Import ZArith.
Import Classical.
Import SourceAllocation.
Import Ast HostMemory.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import pan_commonProps.

Import HostMemory.

Import Classical_Prop FunctionalExtensionality PropExtensionality.
Import Parameters.
Import list rich_list.
Import FunctionalExtensionality PropExtensionality.

Import List.
Import Qz2a0 Qz2213 Qz2c6a Qz2c5d Qz2a18 Qzce4 Qz2dcf Qzcdb Qz21ed Qz1c7 Qz3 Qz2f5 Qzce6 Qz437 Qz2dce Qz2212 Qz19ac Qz19a5 Qz184d Qz2d6f Qz436 Qz19a8 Qz2dd3 Qz2dd4 Qz22 Qz31c Qz17e3 Qzce5 Qz99a Qzced Qz2776 Qz2dd5 Qz17 Qz2dd6 Qz19a3 Qz2ff Qz60f Qz19d Qz7e Qz10dc Qz184b Qz19b Qz1a3 Qz5 Qz1d Qz9ec Qz6b7 Qz2dcd Qz2ddd Qz2dde Qz19a9 Qz1a2 Qz1877 Qz173e Qz112e.
Open Scope N_scope.
Local Opaque guestAst guest_table.
Local Abbreviation body:=(function_body guestFn_process_unchecked_system_transaction).
Definition invocation_sender_alignment(start:state 64 HostMemory.HostMemory)lower:=
forall sc,reached Qz1d.entry_call start invoke_message sc ->lower<=clock sc ->sender_at_invocation start sc lower.
Theorem sender_for62 input ctxt s0 k lower (eligible:word 64->Prop):
(forall cell,w2n sponge_frontier<=w2n cell ->eligible cell) ->
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1d.entry_call start(lower+1) ->saved_pair_words Qz1d.entry_call start(lower+1) ->
timed_package_for62 eligible start(lower+1) ->invocation_sender_alignment start(lower+1).
Proof.
intros Eligible D start U P Res sc Site Time.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(declaration_base _ _ _ D)as B.
destruct(timed_beacon_system_at_invoke2 input ctxt s0 k sc(lower+1)D U P Site Time)
as(b & sys & bo & arr & pl & rows & n & bs & ws & Rb & Tb & Rsys & Tsys & Gsys & Msys & Ws & Pl & Sw & Low & Cat).
pose proof(reached_trans _ _ _ _ _ _ Rb Rsys)as Root.
pose proof(initialized_receipt_catalog_seed input ctxt s0 k sys(lower+1)b b bs pl rows n bo arr ws D Root Tsys U P Rb eq_refl Cat)as Receipt.
pose proof(first_encoded_descriptor_seed input ctxt s0 k sys(lower+1)b b bs pl rows n bo arr ws D Root Tsys U P Rb eq_refl Cat)as Seed.
destruct(beacon_initial_block_rows input ctxt s0 k sys(lower+1)b b bs pl rows n bo arr ws D Root Tsys U P Rb eq_refl Cat)as(BsBase & Tables & KeyBo).
pose proof(first_receipt_vector_geometry input ctxt s0 k sys(lower+1)b b bs pl rows n bo arr ws D Root Tsys U P Rb eq_refl Cat)as Vectors.
destruct Vectors as(rcs0 & count0 & logs & logdata & stable & data & (_ & _ & _ & Fields) & _).
destruct(Fields 64(n2w 0)ltac:(right;right;right;right;right;left;reflexivity))as(_ & _ & Zero).
pose proof(beacon_block_receipt_rows input ctxt s0 k sys(lower+1)b b bs pl rows n bo arr ws D Root Tsys U P Rb eq_refl Cat)as Rows.
pose proof Receipt as(pub & rcs & count & _ & _ & _ & BsBo & BoR & RA & _).
pose proof Cat as(_ & _ & _ & hp & dir & parts & records & zones & keybuf & floor & _ & _ & _ & _ & _ & KeyEnd & _).
assert(BoLo:88<=w2n bo)by(change sourceBase with 2701131776 in BsBase;lia).
assert(BoArr:w2n bo<=w2n arr)by lia.
assert(Sponge:w2n sponge_frontier<=w2n bs)by lia.
assert(Gb:guarded_transaction_state b bo arr pl rows n bs ws b).
{ split;[exact(path_mapped _ _ _ _ M Rb)|split;[split|split]].
- exact(catalog_request_output_value b bo arr pl rows n bs ws _ Cat Zero).
- intros c ->;exact Cat.
- reflexivity.
- exact Rows. }
destruct(Res b bo arr pl rows n bs ws Rb Tb Pl Cat Low (Eligible ws Sw))as(SysJ & BodyGap & Spans).
destruct(invoke_site_origin start sc M Site)as(en & mid & Ren & Fresh & Path).
pose proof(path_clock_bound _ _ _ _ (cut_path_reaches _ _ _ _ _ Path))as Tm.
pose proof(evaluate_clock _ _ _ _ Fresh)as Te.
destruct(block_entry_word start b(lower+1)M B U P Rb Tb)as(before & Rbefore & ToB & BeB & Entry).
pose proof(path_clock_bound _ _ _ _ ToB)as Tbb.
destruct(environment_locations_cut input ctxt s0 k(lower+1)D U P before Rbefore ltac:(lia))as(be & hpE & Be & Hp & Room & Digit & Loc).
assert(BeAtB:FLOOKUP(globals b)(strlit "be")=Some(ValWord be))by(rewrite BeB;exact Be).
destruct(Entry(be+n2w 32)%w hpE Hp Room)as(Mfirst & BoB).
assert(Ehp:hpE=bo).
{ pose proof(proj1(proj1(proj2 Gb)))as(h0 & key0 & owner0 & tab0 & _ & _ & _ & _ & (N & _) & _).
rewrite BoB in N;injection N as E;exact E. }
subst hpE.
pose proof location_keys_checked as(CSk & CJ & CBs & CNib & CWs).
pose proof(proj2(reached_keeps_key _ _ CBs _ _ _ _(proj1(path_mapped _ _ _ _ M Rbefore))(eq_refl:keeps_key(strlit "bs")after_init_name exec_call=true)ToB))as KBs.
pose proof Cat as((BsG0 & _) & _).
assert(XBs:w2n bs+72<=w2n(be+n2w 32)%w).
{ apply(proj2(proj2(proj2(proj2(proj2 Loc)))));rewrite<-KBs;exact BsG0. }
assert(Bs88:88<=w2n bs)by(change sourceBase with 2701131776 in BsBase;lia).
pose proof(proj1(proj2 Tables))as BeforeKey.
assert(KeyBound:w2n(block_key_address bs)+52<=w2n bo).
{ destruct(initialized_system_key_address input ctxt s0 k sys _ sys D Root(reached_root _ _))as(bs0 & Bs0 & Sk).
rewrite Gsys in Bs0,Sk.
pose proof Cat as((BsG & _) & (index & h & key & log & owner & tab & _ & Key & _ & _ & _ & KeyEnd2 & LogEnd & _) & _).
rewrite BsG in Bs0;injection Bs0 as <-;rewrite Sk in Key;injection Key as <-;lia. }
assert(KeyX:w2n(block_key_address bs)+52<=w2n(be+n2w 32)%w).
{ destruct(initialized_system_key_address input ctxt s0 k sys _ sys D Root(reached_root _ _))as(bs0 & Bs0 & Sk).
rewrite Gsys in Bs0,Sk.
pose proof Cat as((BsG & _) & _).
rewrite BsG in Bs0;injection Bs0 as <-.
rewrite(proj2(reached_keeps_key _ _ CSk _ _ _ _(proj1(path_mapped _ _ _ _ M Rbefore))(eq_refl:keeps_key sk_key after_init_name exec_call=true)ToB))in Sk.
pose proof(proj1(proj2(proj2(proj2 Loc)))_ Sk);lia. }
assert(K88:88<=w2n(block_key_address bs))by lia.
assert(KBo24:w2n(block_key_address bs)+24<=w2n bo)by lia.
destruct beacon_call_shape as(Sb & Ab).
destruct history_call_is_system as(hargs & Ah).
assert(BeaconJ:forall bret,evaluate(beacon_call,b)=(None,bret) ->lower+1<=clock bret ->
(guarded_transaction_state b bo arr pl rows n bs ws b /\block_environment_rows b bs bo /\memory b(be+n2w 32)%w=memory b(be+n2w 32)%w) ->
guarded_transaction_state b bo arr pl rows n bs ws bret /\block_environment_rows bret bs bo /\memory bret(be+n2w 32)%w=memory b(be+n2w 32)%w).
{ intros bret Run0 T0 J0.
assert(CallAt:reached beacon_call_site b beacon_call b)by(rewrite Sb;eapply reached_child;[apply reached_root|apply seq_left_run]).
rewrite Ab in Run0,CallAt.
exact(system_call_step5 input ctxt s0 k b b bret b _(lower+1)bo arr pl rows n bs ws(be+n2w 32)%w D U P Rb Pl BoLo KeyBo ltac:(lia)Room Low
(reached_trans _ _ _ _ _ _ Rb CallAt)(path_code _ _(proj1 M)_ _ Rb)Run0 T0(proj1(SysJ be BeAtB))before(path_code _ _(proj1 M)_ _ Rbefore)(reached_trans _ _ _ _ _ _ ToB CallAt)Loc K88 KBo24 KeyX J0). }
assert(HistJ:forall h hret,reached first_system_site b history_call_site h ->evaluate(history_call,h)=(None,hret) ->lower+1<=clock hret ->
(guarded_transaction_state b bo arr pl rows n bs ws h /\block_environment_rows h bs bo /\memory h(be+n2w 32)%w=memory b(be+n2w 32)%w) ->
guarded_transaction_state b bo arr pl rows n bs ws hret /\block_environment_rows hret bs bo /\memory hret(be+n2w 32)%w=memory b(be+n2w 32)%w).
{ intros h hret Rh Run0 T0 J0.
assert(CallAt:reached history_call_site h history_call h).
{ change(reached(Seq history_call after_history)h history_call h);eapply reached_child;[apply reached_root|apply seq_left_run]. }
pose proof(reached_trans _ _ _ _ _ _(reached_trans _ _ _ _ _ _ Rb Rh)CallAt)as Rs.
rewrite Ah in Run0,Rs.
exact(system_call_step5 input ctxt s0 k b h hret b _(lower+1)bo arr pl rows n bs ws(be+n2w 32)%w D U P Rb Pl BoLo KeyBo ltac:(lia)Room Low
Rs(path_code _ _(proj1 M)_ _(reached_trans _ _ _ _ _ _ Rb Rh))Run0 T0(proj2(SysJ be BeAtB)h hargs Rh Ah)before(path_code _ _(proj1 M)_ _ Rbefore)ltac:(rewrite<-Ah;exact(reached_trans _ _ _ _ _ _ ToB(reached_trans _ _ _ _ _ _ Rh CallAt)))Loc K88 KBo24 KeyX J0). }
assert(JointAt:forall init,reached Qz1d.entry_call start(Seq tx_loop tx_loop_tail)init ->lower+1<=clock init ->
guarded_transaction_state b bo arr pl rows n bs ws init /\block_environment_rows init bs bo /\memory init(be+n2w 32)%w=memory b(be+n2w 32)%w)
by(intros init R Ti;exact(joint_prefix_actual input ctxt s0 k b b init(lower+1)bo arr pl rows n bs ws(be+n2w 32)%w D M B U P BoLo ltac:(lia)Room XBs Rb eq_refl
(conj Gb(conj(initial_environment_rows b bs bo BsBase Tables)eq_refl))BeaconJ HistJ R Ti)).
assert(Init:forall init,reached Qz1d.entry_call start(Seq tx_loop tx_loop_tail)init ->guarded_transaction_state b bo arr pl rows n bs ws init)
by(intros init R;exact(proj1(JointAt init R(transaction_loop_entry_cut start en init(lower+1)M Ren ltac:(lia) R)))).
assert(InitC:forall init,reached Qz1d.entry_call start(Seq tx_loop tx_loop_tail)init ->
guarded_transaction_state b bo arr pl rows n bs ws init /\block_environment_rows init bs bo)
by(intros init R;pose proof(JointAt init R(transaction_loop_entry_cut start en init(lower+1)M Ren ltac:(lia) R))as(G0 & H0 & _);exact(conj G0 H0)).
assert(KW:kloop_word start(lower+1+1)).
{ intros b' init be' Rb' R Ti Beb.
pose proof(unique_beacon_call_state start b' b(proj1 M)Rb' Rb)as ->.
rewrite BeAtB in Beb;injection Beb as <-.
exact(proj2(proj2(JointAt init R ltac:(lia)))). }
assert(StateAt:forall x,reached Qz1d.entry_call start tx_body x ->lower+1<=clock x ->
guarded_transaction_state b bo arr pl rows n bs ws x /\block_environment_rows x bs bo).
{ intros x Rx Tx.
exact(guarded_transaction_environment_rows start b x(lower+1)bo arr pl rows n bs ws M B U P InitC
(fun u v rv Ru Ev Tv C=>proj1(BodyGap u v rv Ru Ev Tv(proj1 C)(proj2 C)))Rx Tx). }
assert(Body:forall u v rv,reached Qz1d.entry_call start tx_body u ->evaluate(tx_body,u)=(Some(panSem.Return rv),v) ->
lower+1<=clock v ->guarded_transaction_state b bo arr pl rows n bs ws u ->guarded_transaction_state b bo arr pl rows n bs ws v).
{ intros u v rv Ru Ev Tv _;pose proof(evaluate_clock _ _ _ _ Ev)as Tuv.
destruct(StateAt u Ru ltac:(lia))as(Gu & Hu);exact(proj1(proj1(BodyGap u v rv Ru Ev Tv Gu Hu))). }
assert(RetAt:returning_environment_word start(lower+1+1)).
{ intros u v rv be2 Ru Ev Tv Hbe;pose proof(evaluate_clock _ _ _ _ Ev)as Tuv.
destruct(StateAt u Ru ltac:(lia))as(Gu & Hu);exact(proj2(BodyGap u v rv Ru Ev ltac:(lia) Gu Hu)be2 Hbe). }
assert(EnvRows:forall pre,reached Qz1d.entry_call start tx_body pre ->lower+1+1<=clock pre ->
transaction_request_invariant bo arr pl rows n bs(fun c=>c=ws)pre ->block_environment_rows pre bs bo)
by(intros pre Rp Tp _;exact(proj2(StateAt pre Rp ltac:(lia)))).
pose proof(guarded_warm_k input ctxt s0 k b(lower+1)bs pl rows n bo arr ws D U P RetAt KW Init
(fun u v r Ru Ev Tv Gu=>Body u v r Ru Ev ltac:(lia) Gu)(fun iter T0 R0=>proj1(Spans iter T0 R0))(path_mapped _ _ _ _ M Rb)
Seed Low Sponge Bs88 BeforeKey KeyBound BsBo BoArr KeyEnd EnvRows)as Warm.
exact(guarded_sender_site_closed input ctxt s0 k b b(lower+1)bs pl rows n bo arr ws D U P Rb Tb Pl(path_mapped _ _ _ _ M Rb)Cat Receipt Seed Low
BoLo BoArr Sponge BsBo KeyEnd Init Body Spans Warm sc Site Time).
Qed.
Theorem sender_of_residuals64 input ctxt s0 k lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1d.entry_call start(lower+1) ->saved_pair_words Qz1d.entry_call start(lower+1) ->
timed_package_residuals64 start(lower+1) ->invocation_sender_alignment start(lower+1).
Proof.
intros D start U P Res.
refine(sender_for62 input ctxt s0 k lower (fun ws=>w2n sponge_frontier<=w2n ws)
(fun _ H=>H) D U P _).
intros b bo arr pl rows n bs ws Rb Tb Pl Cat Low Sw.
destruct(Res b bo arr pl rows n bs ws Rb Tb Pl Cat Low Sw)as(SysJ & Rest).
split;[|exact Rest].
intros be E;split;[|exact(SysJ be E)].
intros ls rv z sys Entry Root Guard Rows Word Run Cut.
pose proof(beacon_env_room input ctxt s0 k b (lower+1) bo arr pl rows n bs ws be D U P Rb Tb Cat E)as Room.
pose proof(beacon_env_band beacon_args sys input ctxt s0 k b (lower+1) bo arr pl rows n bs ws be D U P Rb Tb Cat E Entry Root)as Band.
exact(beacon_join_from_storage input ctxt s0 k b sys z (lower+1) bs pl rows n bo arr ws (be+n2w 32)%w rv
D Rb Pl Entry Root U P Cut Run Cat Sw Low Band Room
(fun j=>beacon_journal_band beacon_args sys j input ctxt s0 k b (lower+1) bo arr pl rows n bs ws be D U P Rb Tb Cat E Entry Root)).
Qed.
End Qz2ddf.

Module Qz2de0.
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
Import Qzdb Qz3 Qz2df Qzef8 Qz46 Qz2b2 Qze5 Qz93d Qzd8a Qzf1e Qzf24 Qzf23 Qz17 Qz2ee Qzef9 Qz7e Qz9ff Qz50 Qz51 Qz350 Qz5 Qz2ed.
Open Scope N_scope.
Local Opaque guestAst guest_table evaluate.
Import Parameters.

Theorem linked_start_exit {F}(s t:state 64 F) ev rec ret bs pl rows n bo arr tx log builder msg fence first a b:
let Live:=fun u=>linked_frame_state u ev rec bs pl rows n bo arr tx log builder msg fence first a b in
mapped s ->frame_record ev ->scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->Live s ->
(forall en z r,reached(function_body guestFn_frame_start)s prologue en ->
state_frame en=state_frame s ->evaluate(prologue,en)=(r,z) ->prologue_exit r ->clock t<=clock z ->Live z) ->
evaluate(function_body guestFn_frame_start,s)=(Some(panSem.Return ret),t) ->Live t.
Proof.
intros Live M Fr Low Gap Init Pro Run.
destruct(reached_frame_start_path _ _ _ (proj1 M) Run)as(en & z & before & last & Entry & C & Visit & Path & Tail & End).
assert(Men:mapped en)by(change(mapped(state_frame en));rewrite Entry;exact M).
pose proof(reached_return_time _ _ _ _ Visit)as Time;rewrite Run in Time.
destruct(evaluate_invariants _ _ _ _ Run)as(Dt & _ & Bt & _).
assert(Pre:exists u,Live u /\memory_globals before=memory_globals u /\memaddrs t=memaddrs u /\be t=be u).
{ destruct Path as[(v & Body & Eq)|(v & handler & Body & Err & Eq & Hcode & Catch)];
rewrite Body in Time;destruct(evaluate_invariants _ _ _ _ Body)as(Dz & _ & Bz & _).
- exists z;refine(conj(Pro en z _ Visit Entry Body Logic.I Time)(conj Eq _)).
rewrite Dt,Bt,Dz,Bz;split;[symmetry;exact(f_equal (@memaddrs _ _) Entry)|symmetry;exact(f_equal (@be _ _) Entry)].
- destruct(caught_handler_body handler before v Hcode Err Catch)as(err & ls & u & rv & _ & Loc & Hand & Res).
set(st:=set_locals ls(dec_clock handler))in Hand.
assert(Hst:state_frame st=state_frame z)by exact Eq.
assert(Mst:mapped st)by(change(mapped(state_frame st));rewrite Hst;exact(mapped_preserved _ _ _ _ Body Men)).
pose proof(linked_frame_transfer z st _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hst
(Pro en z _ Visit Entry Body eq_refl Time))as((V & R & B & P) & L).
exists u;split.
+ exact(conj(exception_stack_placement st u ev rec err rv Mst B V Fr R Gap P Loc Hand)
(exception_linked_memory st u ev rec err rv _ _ _ _ _ _ _ _ _ _ _ _ _ _ Mst L B V Fr R Low Gap Loc Hand)).
+ split;[exact(f_equal (@memory_globals F) Res)|].
destruct(evaluate_invariants _ _ _ _ Hand)as(Du & _ & Bu & _).
assert(Ds:memaddrs st=memaddrs z)by exact(f_equal (@memaddrs _ _) Hst).
assert(Bs:be st=be z)by exact(f_equal (@be _ _) Hst).
rewrite Dt,Bt,Du,Bu,Ds,Bs,Dz,Bz.
split;[symmetry;exact(f_equal (@memaddrs _ _) Entry)|symmetry;exact(f_equal (@be _ _) Entry)]. }
destruct Pre as(u & (Stack & L) & Data & Dom & Byte).
pose proof(startup_stack_data u before ev rec Data Stack)as(V & R & B & base & sp & cap & fp & top & Ptr & Sp & Cap & Rest).
destruct(startup_tail_writes _ _ _ _ R Tail)as(Gl & Keep).
assert(W:forall i,i<=232 ->gas_cell last ev i=gas_cell before ev i).
{ intros i Small;unfold gas_cell;destruct Keep as[Eq|(_ & Safe)];[now rewrite Eq|apply Safe].
intro Eq;apply(f_equal w2n)in Eq;destruct Fr as(_ & Fit & _);change(w2n ev+280<=2965299200)in Fit.
rewrite !frame_slot_offset in Eq by(change(dimword 64)with 18446744073709551616;lia);lia. }
split.
- apply(startup_stack_data last t ev rec End).
split;[unfold active_child in *;now rewrite Gl|split;[now rewrite Gl|split;[unfold empty_word in *;now rewrite Gl|]]].
exists base,sp,cap,fp,top;rewrite !W by lia;rewrite Gl;auto 8.
- injection End as Mt Gt;injection Data as Mu Gu.
apply(linked_driver_heap_words u t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ L);try assumption.
+ intros;now rewrite Gt,Gl,Gu.
+ intros addr H;rewrite Mt,<-Mu;destruct Keep as[Eq|(_ & Safe)];[now rewrite Eq|apply Safe].
intro Eq;subst addr;destruct Fr as(_ & Fit & _);change(w2n ev+280<=2965299200)in Fit.
rewrite frame_slot_offset in H by(change(dimword 64)with 18446744073709551616;lia);lia.
+ intros i I;unfold gas_cell;rewrite Mt,<-Mu;apply W;lia.
Qed.
End Qz2de0.

Module Qz2de1.
Import Qzdb.
Import Base Classical.
Import panLang.
Import panSem panProps.
Import ffi.
Import Ast.
Import finite_map.
Import string.
Import mlstring.
Import words.
Import SourceSemantics Parameters.
Import Qz1d Qzec9 Qz947 Qz60f Qz2f5 Qz352 Qz322 Qz2c4 Qz7e Qz19d Qz3 Qz5 Qz22 Qz2f0 Qz437 Qz17 Qze5 Qz34e Qz2a3 Qzd8a Qz1a3 Qz50 Qz1c6 Qz1c5.

Import Qz51 Qz1 Qz2ff Qz4b9 Qz469 Qz6d7 Qz4d2 Qz4d1 Qz19b Qz2c9 Qz4be Qzd62 Qzf66 Qz7f Qz25b Qz8c Qz1ace Qzf23 Qzf1e Qzef9 Qz2de0 Qz2ee Qz350 Qz9b4.
Import List.
Import ListNotations.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import Qz9fd Qz31f Qz45b Qz1b6d Qz1b8e Qz797.
Section Step.
Context {F:Type} (p:state 64 F) (lower:N) (ev rec bs pl rows n bo arr tx log:word 64)
(builder:builder_region)(msg fence first:word 64) (a b:table_instance).
Local Abbreviation Live:=(fun u:state 64 F=>linked_frame_state u ev rec bs pl rows n bo arr tx log builder msg fence first a b).

Definition linked_prologue_writer f:=forall site args x body ls rt r y,
calls_here site f args ->reached prologue p site x ->Qz7e.entry_call x f args body ls rt ->
evaluate(body,set_locals ls(dec_clock x))=(r,y) ->finish_or_error r ->lower<=clock y ->
Live x ->Live y.

Theorem linked_prologue_writers z outcome:
mapped p ->Live p ->evaluate(prologue,p)=(outcome,z) ->prologue_exit outcome ->lower<=clock z ->
linked_prologue_writer(strlit "move_ether") ->
linked_prologue_writer(strlit "emit_transfer_log") ->
linked_prologue_writer(strlit "run_precompile") ->Live z.
Proof.
intros M Init Run Exit Time Move Emit Pre.
set(Inv:=fun u:state 64 F=>exists w,Live w /\memory_globals u=memory_globals w /\memaddrs w=memaddrs p /\be w=be p).
assert(Get:forall u,memaddrs u=memaddrs p ->be u=be p ->Inv u ->Live u).
{ intros u Dom Byte (w & L & E & D & B).
exact(linked_frame_same_data w u _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ E (eq_trans Dom(eq_sym D))(eq_trans Byte(eq_sym B)) L). }
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _).
apply(Get z D B).
apply(prologue_writer_inv p z Inv lower outcome(proj1 M) Run Exit Time).
- intros u t E (w & L & A & Rest);exists w;exact(conj L(conj(eq_trans E A)Rest)).
- exists p;auto.
- intros site f args x body ls rt r y Wr Here At En Call Good Low Old.
assert(Dx:memaddrs x=memaddrs p)by exact(eq_trans(proj2(path_mapped _ _ _ _ M At))(eq_sym(proj2 M))).
pose proof(reached_byte_order _ _ _ _ At)as Bx.
destruct(evaluate_invariants _ _ _ _ Call)as(Dy & _ & By & _).
exists y;refine(conj _(conj eq_refl(conj(eq_trans Dy Dx)(eq_trans By Bx)))).
pose proof(Get x Dx Bx Old)as L.
destruct(mutates_names f Wr)as[->|[->| ->]].
+ exact(Move site args x body ls rt r y Here At En Call Good Low L).
+ exact(Pre site args x body ls rt r y Here At En Call Good Low L).
+ exact(Emit site args x body ls rt r y Here At En Call Good Low L).
Qed.
End Step.
End Qz2de1.

Module Qz2de2.
Import Qzdb.
Import Base Classical.
Import panLang.
Import panSem panProps.
Import ffi.
Import Ast.
Import finite_map.
Import string.
Import mlstring.
Import words.
Import SourceSemantics Parameters.
Import Qz1d Qzec9 Qz947 Qz60f Qz2f5 Qz352 Qz322 Qz2c4 Qz7e Qz19d Qz3 Qz5 Qz22 Qz2f0 Qz437 Qz17 Qze5 Qz34e Qz2a3 Qzd8a Qz1a3 Qz50 Qz1c6 Qz1c5.

Import Qz51 Qz1 Qz2ff Qz4b9 Qz469 Qz6d7 Qz4d2 Qz4d1 Qz19b Qz2c9 Qz4be Qzd62 Qzf66 Qz7f Qz25b Qz8c Qz1ace Qzf23 Qzf1e Qzef9 Qz2de0 Qz2ee Qz350 Qz9b4.
Import List.
Import ListNotations.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
End Qz2de2.

Module Qz2de3.
Import Qzdb.
Import Base Classical.
Import panLang.
Import panSem panProps.
Import ffi.
Import Ast.
Import finite_map.
Import string.
Import mlstring.
Import words.
Import SourceSemantics Parameters.
Import Qz1d Qzec9 Qz947 Qz60f Qz2f5 Qz352 Qz322 Qz2c4 Qz7e Qz19d Qz3 Qz5 Qz22 Qz2f0 Qz437 Qz17 Qze5 Qz34e Qz2a3 Qzd8a Qz1a3 Qz50 Qz1c6 Qz1c5.

Import Qz51 Qz1 Qz2ff Qz4b9 Qz469 Qz6d7 Qz4d2 Qz4d1 Qz19b Qz2c9 Qz4be Qzd62 Qz2de1 Qz2de2 Qzf66 Qz7f Qz25b Qz8c Qz1ace Qzf23 Qzf1e Qzef9 Qz2de0 Qz2ee Qz350 Qz9b4.
Import List.
Import ListNotations.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
End Qz2de3.

Module Qz2de4.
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
Import Qz239f Qz21be Qz21bc Qzd59 Qzdb Qz3 Qz2f5 Qz1176 Qz99a Qz1ebf Qz17 Qz7e Qz51 Qz1957 Qz1a51 Qz5 Qz1181 Qz96d Qz162 Qz889.
Import Qz2ff Qz22 Qzd62 Qz23e0 Qz23e1 Qz1a59 Qze5 Qz45b Qz60f Qz2ee Qz50 Qz31f Qz1a3 Qz1d Qzdf8 Qzd8a.
Import Qz23e2 Qz21e5 Qz21e7 Qz13ae Qz2a5 Qz1aab Qz1adc Qzde9 Qz46.
Import Qzf1e Qzf23 Qzef9 Qzdea Qzf1b Qz2227 Qz2b2 Qzedb.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Theorem linked_start_emitter input ctxt s0 k (x y:S) child floor rv rec bs pl rows n bo arr tx log builder msg fence first a b:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
mapped start ->reached Qz1d.entry_call start (function_body guestFn_emit_transfer_log)x ->
frame_record child ->scratchStart<=w2n floor ->fresh_logs_above x child floor ->
linked_frame_state x child rec bs pl rows n bo arr tx log builder msg fence first a b ->
evaluate(function_body guestFn_emit_transfer_log,x)=(Some(panSem.Return rv),y) ->
linked_frame_state y child rec bs pl rows n bo arr tx log builder msg fence first a b.
Proof.
intros D start M Reach Fr Lo Fresh ((Ev & Cur & (w & Empty) & base & sp & cap & fp & top0 & Base & Sp & Cap & Size & Bound & Low & High & Top & Fp & Rest) &
R & (oldhp & Access) & Link) Run.
pose proof R as(hp & old & fresh & warm & Ptr & Al & Lim & _).
pose proof(path_mapped _ _ _ _ M Reach)as Mx.
destruct(transfer_log_frontier x y _ hp rv (or_introl eq_refl) Mx Ptr Al Lim Run)as(top & Stop & Align & Span).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
pose proof(proj1 Fr)as Bottom.
pose proof(proj1(proj2 Fr))as Roof;change scratchEnd with 2965299200 in Roof.
assert(Off:forall i,i<=232 ->w2n(child+n2w i)%w=w2n child+i)by(intros;apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
assert(Keep:forall addr,w2n addr+8<=w2n hp \/w2n child<=w2n addr ->memory y addr=memory x addr).
{ intros addr Zone.
refine(emitter_band_word input ctxt s0 k x y child hp rv addr D M Reach Fr Ev Ptr Lim ltac:(lia) _ Run).
destruct Fresh as(l & data & L & Fit & Hi & Slot & Data & Count & Capacity).
exists l,data,0,4;refine(conj Slot(conj(conj Data(conj Count Capacity)) _)).
change(w2n hp<=scratchStart)in Lim.
specialize(Off 88 ltac:(lia)).
split;[lia|split;[lia|split;[lia|split;[lia|split;[lia|]]]]].
intros q Q V.
assert(Range:w2n data<=w2n q<w2n child).
{ destruct V as[(i & I & ->)|Band];[rewrite frame_slot_offset by(pose proof(w2n_lt child);cbn in I;lia);cbn in I;lia|lia]. }
destruct Q as[->| ->];lia. }
assert(Fields:forall i,i<=232 ->gas_cell y child i=gas_cell x child i).
{ intros i H;unfold gas_cell;apply Keep;rewrite Off by lia;lia. }
split.
- unfold active_child in Ev;unfold startup_stack,active_child,empty_word,placed_stack.
split;[|split;[|split;[exists w|exists base,sp,cap,fp,top0;rewrite !Fields by lia;refine(conj Base(conj Sp(conj Cap(conj Size(conj Bound(conj Low(conj High(conj _(conj _ Rest)))))))))]]].
all: lazymatch goal with |- FLOOKUP _ ?key=_ =>
rewrite(full_globals_sound _ _ (preserves_key_sound key 10) (function_body guestFn_emit_transfer_log) ltac:(vm_compute;reflexivity) x y _ (proj1 Mx) Run);assumption end.
- destruct(dispatch_output_child_rows x y _ _ _ _ _ _ _ _ _ _ _ _ child oldhp a b hp R Ptr Access Link Dom Byte
(fun addr Bound0 _=>Keep addr(or_introl Bound0)) (fun i I=>Fields i ltac:(lia)))as(A & L).
split;[|split;[exists hp;exact A|exact L]].
refine(runtime_message_frame x y _ _ _ _ _ _ _ _ _ _ _ _ hp top R Ptr Stop Align Span _ _ Dom Byte(fun addr H=>Keep addr(or_introl H))).
+ exact(full_globals_sound _ _ (preserves_key_sound (strlit "bs") 10) (function_body guestFn_emit_transfer_log) ltac:(vm_compute;reflexivity) x y _ (proj1 Mx) Run).
+ exact(full_globals_sound _ _ (preserves_key_sound (strlit "ts") 10) (function_body guestFn_emit_transfer_log) ltac:(vm_compute;reflexivity) x y _ (proj1 Mx) Run).
Qed.
End Qz2de4.

Module Qz2de5.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Qz72 Qz3 Qz1 Qz119d Qz356 Qz17 Qz63 Qz119b Qz5 Qz49 Qz8c Qz199.
Open Scope N_scope.
Local Opaque guest_table evaluate.

Import asm.
Import Ast.
Import Parameters.

Import Qz1d86 Qz2148 Qz214a Qz7e.
Import ListNotations.


Import Qz942 Qz2f5 Qz2bf.
Definition move_helpers:=List.map strlit ["ws_get_account_optional";"get_pre_state_account_optional";"get_account_optional";"get_account";"u256_lt";"acct_copy";"u256_sub";"jset";"set_account";"u256_is_zero";"acct_is_empty";"htab_item";"htab_del";"jdel";"destroy_storage";"destroy_account";"modify_state_commit";"u256_add"].
Definition move_calls:=Eval vm_compute in fold_left add_arena_routine move_helpers storage_seed.
Lemma move_checked:arena_check move_calls(function_body guestFn_move_ether)=true.
Proof. vm_compute;reflexivity. Qed.

Theorem move_start_scratch {F}(s t:state 64 F)sp v:
mapped s ->scratch_value sp(globals s) ->evaluate(function_body guestFn_move_ether,s)=(Some(panSem.Return v),t) ->scratch_value sp(globals t).
Proof.
intros M Sp Run.
pose proof(fold_property add_arena_routine (@credit_env(scratch_value sp) F) (@extend_credit_env(scratch_value sp)(scratch_unrelated sp) F) move_helpers storage_seed (storage_seed_env sp))as Env.
exact(credit_check_sound _ (scratch_unrelated sp) _ Env _ move_checked s t _ M Sp Run Logic.I).
Qed.
Definition move_keys:=List.map strlit ["ev";"cur_cont";"frame_mem_ptr";"evm_empty"].
Definition move_names:=Eval vm_compute in member_name(call_closure 5000 [](Qz942.callees(function_body guestFn_move_ether))).
Lemma move_closed:forallb(fun key=>forallb(entry_ok key move_names)(functions guestAst) &&
keeps_key key move_names(function_body guestFn_move_ether))move_keys=true.
Proof. vm_compute;reflexivity. Qed.
Lemma move_start_keys {F}(s t:state 64 F)r:
code s=guest_table ->evaluate(function_body guestFn_move_ether,s)=(r,t) ->
forall key,List.In key move_keys ->FLOOKUP(globals t)key=FLOOKUP(globals s)key.
Proof.
intros C Run key K.
pose proof(proj1(forallb_forall _ _)move_closed key K)as H;apply andb_true_iff in H as(A & B).
exact(run_keeps_key key move_names A (function_body guestFn_move_ether,s) C B r t Run).
Qed.
End Qz2de5.

Module Qz2de6.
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
Import Qz239f Qz21be Qz21bc Qzd59 Qzdb Qz3 Qz2f5 Qz1176 Qz99a Qz1ebf Qz17 Qz7e Qz51 Qz1957 Qz1a51 Qz5 Qz1181 Qz96d Qz162 Qz889.
Import Qz2ff Qz22 Qzd62 Qz23e0 Qz23e1 Qz1a59 Qze5 Qz45b Qz60f Qz2ee Qz50 Qz31f Qz1a3 Qz1d Qzdf8 Qzd8a.
Import Qz23e2 Qz21e5 Qz21e7 Qz13ae Qz2a5 Qz1aab Qz1adc Qzde9 Qz46.
Import Qz23e3 Qzdff Qz467 Qz1b8e Qz1b33 Qz1c44 Qzd8b Qz13af Qz19d Qz12c7 Qz945 Qz944 Qz1247 Qz461.
Import Qz2de4 Qzf23 Qz2de1 Qz9fd.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.


Import Qz2de5 Qzef9 Qzedb Qz2b2.
Theorem startup_move_stack {F}(en x t:state 64 F) ev rec site args body ls rt r:
mapped en ->frame_record ev ->w2n rec+104<=w2n ev ->
(forall cell,w2n rec<=w2n cell ->transfer_call_frame en cell) ->
reached prologue en site x ->calls_here site(strlit "move_ether")args ->
Qz7e.entry_call x(strlit "move_ether")args body ls rt ->
evaluate(body,set_locals ls(dec_clock x))=(r,t) ->finish_or_error r ->
startup_stack x ev rec ->startup_stack t ev rec.
Proof.
intros M Fr Gap Cells At Here Enter Run Flow (Ev & R & (w & E) & base & sp & cap & fp & top & Base & Sp & Cap & Size & Bound & Low & High & Top & Fp & Rest).
pose proof(path_mapped _ _ _ _ M At)as Mx.
destruct(quiet_call_finishes_as_return x t (strlit "move_ether") args body ls rt r (proj1 Mx) ltac:(vm_compute;reflexivity) Enter Run Flow)as(rv & ->).
assert(Fn:body=function_body guestFn_move_ether)by(rewrite(Qz1247.entry_body x _ _ _ _ _ (proj1 Mx) Enter);reflexivity).
subst body.
pose proof(move_start_keys (set_locals ls(dec_clock x)) t _ (proj1 Mx) Run)as Keep.
pose proof(proj1(proj2 Fr))as Roof;change scratchEnd with 2965299200 in Roof.
assert(Fields:forall i,i<=232 ->gas_cell t ev i=gas_cell x ev i).
{ intros i H;unfold gas_cell;refine(Cells _ _ site x args _ ls rt At Here Enter _ t Run Flow).
rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia. }
unfold active_child in Ev;unfold startup_stack,active_child,empty_word,placed_stack.
split;[|split;[|split;[exists w|exists base,sp,cap,fp,top;rewrite !Fields by lia;refine(conj Base(conj Sp(conj Cap(conj Size(conj Bound(conj Low(conj High(conj _(conj _ Rest)))))))))]]].
4:exact(move_start_scratch(set_locals ls(dec_clock x)) t top rv Mx Top Run).
all:rewrite Keep by(cbn;tauto);assumption.
Qed.
End Qz2de6.

Module Qz2de7.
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
Import Qz239f Qz21be Qz21bc Qzd59 Qzdb Qz3 Qz2f5 Qz1176 Qz99a Qz1ebf Qz17 Qz7e Qz51 Qz1957 Qz1a51 Qz5 Qz1181 Qz96d Qz162 Qz889.
Import Qz2ff Qz22 Qzd62 Qz23e0 Qz23e1 Qz1a59 Qze5 Qz45b Qz60f Qz2ee Qz50 Qz31f Qz1a3 Qz1d Qzdf8 Qzd8a.
Import Qz23e2 Qz21e5 Qz21e7 Qz13ae Qz2a5 Qz1aab Qz1adc Qzde9 Qz46.
Import Qz23e3 Qzdff Qz467 Qz1b8e Qz1b33 Qz1c44 Qzd8b Qz13af Qz19d Qz12c7 Qz945 Qz944 Qz1247 Qz461.
Import Qz2de4 Qzf23 Qz2de1 Qz9fd.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.


Import Qz2de5 Qzef9 Qzedb Qz2b2.

Import Qz2de6 Qzf1e Qzd6c Qzefc Qzf0a Qz843 Qz67b Qze55.
Section Move.
Context {F:Type} (en:state 64 F) (lower:N) (ev rec bs pl rows n bo arr tx log:word 64)
(builder:builder_region)(msg fence first:word 64) (a b:table_instance).
Definition startup_move_regions:=forall site args x ls rt rv y,
calls_here site(strlit "move_ether")args ->reached prologue en site x ->
Qz7e.entry_call x(strlit "move_ether")args(function_body guestFn_move_ether)ls rt ->
evaluate(function_body guestFn_move_ether,set_locals ls(dec_clock x))=(Some(panSem.Return rv),y) ->
lower<=clock y ->linked_frame_state x ev rec bs pl rows n bo arr tx log builder msg fence first a b ->
runtime_message_tables y bs pl rows n bo arr tx log builder msg fence first /\
(forall i,i=152 \/i=160 ->gas_cell y msg i=gas_cell x msg i) /\
forall base len addr,(instance_segments a base len \/instance_segments b base len) ->
contained_word base len addr ->memory y addr=memory x addr.

Theorem linked_move_regions:
mapped en ->frame_record ev ->w2n rec+104<=w2n ev ->
(forall cell,w2n rec<=w2n cell ->transfer_call_frame en cell) ->
startup_move_regions ->linked_prologue_writer en lower ev rec bs pl rows n bo arr tx log builder msg fence first a b(strlit "move_ether").
Proof.
intros M Fr Gap Cells Regions site args x body ls rt r y Here At Enter Run Flow Time Live.
pose proof(path_mapped _ _ _ _ M At)as Mx.
destruct(quiet_call_finishes_as_return x y (strlit "move_ether") args body ls rt r (proj1 Mx) ltac:(vm_compute;reflexivity) Enter Run Flow)as(rv & ->).
assert(Fn:body=function_body guestFn_move_ether)by(rewrite(Qz1247.entry_body x _ _ _ _ _ (proj1 Mx) Enter);reflexivity).
subst body.
destruct(Regions site args x ls rt rv y Here At Enter Run Time Live)as(Tables & Handles & Keep).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
destruct Live as(Stack & _ & (floor & Pa & Pb & Wa & Wb & Ra & Rb & Apart) & Links).
pose proof(proj1(proj2 Fr))as Roof;change scratchEnd with 2965299200 in Roof.
assert(C:forall i,i=168 \/i=176 ->load_table(memory y)ev i=load_table(memory x)ev i).
{ intros i H;unfold load_table;f_equal;refine(Cells _ _ site x args _ ls rt At Here Enter _ y Run Flow).
rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia. }
assert(H:forall i,i=152 \/i=160 ->load_table(memory y)msg i=load_table(memory x)msg i).
{ intros i I;unfold load_table;f_equal;exact(Handles i I). }
split;[exact(startup_move_stack en x y ev rec site args _ ls rt _ M Fr Gap Cells At Here Enter Run Flow Stack)|].
refine(conj Tables(conj _ _)).
- exists floor;unfold child_access_rows;rewrite !C by auto.
refine(conj Pa(conj Pb(conj Wa(conj Wb(conj _(conj _ Apart)))))).
+ exact(truncate_row_segments x y floor a Ra Dom Byte (fun p n c S=>Keep p n c(or_introl S))).
+ exact(truncate_row_segments x y floor b Rb Dom Byte (fun p n c S=>Keep p n c(or_intror S))).
- unfold child_message_links;rewrite !C,!H by auto;exact Links.
Qed.
End Move.
End Qz2de7.

Module Qz2de8.
Import Qzdb.
Import Base Classical.
Import panLang.
Import panSem panProps.
Import ffi.
Import Ast.
Import finite_map.
Import string.
Import mlstring.
Import words.
Import SourceSemantics Parameters.
Import Qz1d Qzec9 Qz947 Qz60f Qz2f5 Qz352 Qz322 Qz2c4 Qz7e Qz19d Qz3 Qz5 Qz22 Qz2f0 Qz437 Qz17 Qze5 Qz34e Qz2a3 Qzd8a Qz1a3 Qz50 Qz1c6 Qz1c5.

Import Qz51 Qz1 Qz2ff Qz4b9 Qz469 Qz6d7 Qz4d2 Qz4d1 Qz19b Qz2c9 Qz4be Qzd62 Qz2de1 Qz2de2 Qzf66 Qz7f Qz25b Qz8c Qz1ace Qzf23 Qzf1e Qzef9 Qz2de0 Qz2ee Qz350 Qz9b4.
Import List.
Import ListNotations.
Import Qz2de3 Qz1b2a Qz1fed Qz1f46 Qz1ecd.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
End Qz2de8.

Module Qz2de9.
Import Qzdb.
Import Base Classical.
Import panLang.
Import panSem panProps.
Import ffi.
Import Ast.
Import finite_map.
Import string.
Import mlstring.
Import words.
Import SourceSemantics Parameters.
Import Qz1d Qzec9 Qz947 Qz60f Qz2f5 Qz352 Qz322 Qz2c4 Qz7e Qz19d Qz3 Qz5 Qz22 Qz2f0 Qz437 Qz17 Qze5 Qz34e Qz2a3 Qzd8a Qz1a3 Qz50 Qz1c6 Qz1c5.

Import Qz51 Qz1 Qz2ff Qz4b9 Qz469 Qz6d7 Qz4d2 Qz4d1 Qz19b Qz2c9 Qz4be Qzd62 Qz2de1 Qz2de2 Qzf66 Qz7f Qz25b Qz8c Qz1ace Qzf23 Qzf1e Qzef9 Qz2de0 Qz2ee Qz350 Qz9b4.
Import List.
Import ListNotations.
Import Qz2de3 Qz1b2a Qz1fed Qz1f46 Qz1ecd.
Import Qz2de7 Qz2de8.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
End Qz2de9.

Module Qz2dea.
Import alignment.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzd6b Qz6b5 Qz6b3 Qzc30 Qzdea Qzd6c Qz5 Qz67b Qz9fd Qz162 Qzd66 Qz889 Qz4b.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque guestAst guest_table.
Import lemmas.

Import Qz6b0 Qz256d Qzefc Qzf0a Qzefa Qz843 Qze5 Qz46 Qzdb.
Import List.
Import ListNotations.
Lemma runtime_cells_warm {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first child floor a b:
let owns:=message_table_regions bs pl rows n bo arr tx log builder fence first in
runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->child_access_rows s floor child a b ->
load_table(memory s)child 168=load_table(memory s)msg 152 ->load_table(memory s)child 176=load_table(memory s)msg 160 ->
(forall hp,heap_ptr_at s hp ->runtime_cells s t bs tx msg hp owns) ->
forall base len addr,(instance_segments a base len \/instance_segments b base len) ->
contained_word base len addr ->memory t addr=memory s addr.
Proof.
intros owns (hp & old & fresh & warm & H & Al & Limit & Bsf & Txf & Floor & Top & First & Bs & Ts & Block & Tx & Warm & Group & Unique & Bounds) C Ac St.
intros Cells.
pose proof(proj2(Cells hp H)old fresh warm Block Tx Warm Group)as Keep.
inversion Warm as[|? ? ? ? Ba Tail];subst;inversion Tail as[|? ? ? ? Bb End];subst;inversion End;subst.
destruct Ba as((_ & Sa) & _),Bb as((_ & Sb) & _).
cbn[record_offset]in Sa,Sb.
destruct C as(Pa & Pb & Wa & Wb & Ra & Rb & Apart & Ca & Cb);rewrite Ac in Pa;rewrite St in Pb.
unfold load_table in Pa,Pb;unfold gas_cell in Sa,Sb;rewrite Sa in Pa;rewrite Sb in Pb;cbn[theWord]in Pa,Pb.
lazymatch type of Pa with table_address a=table_address ?x=>set(account:=x) in * end.
lazymatch type of Pb with table_address b=table_address ?x=>set(storage:=x) in * end.
assert(Ia:List.In account((old++fresh)++[account;storage]))by(apply in_or_app;right;cbn;auto).
assert(Ib:List.In storage((old++fresh)++[account;storage]))by(apply in_or_app;right;cbn;auto).
pose proof(proj1(proj1 Group account Ia))as Aready;pose proof(proj1(proj1 Group storage Ib))as Bready.
assert(Aeq:a=account)by(exact(reusable_address_unique s floor hp a account(proj1 Ra)Aready Pa)).
assert(Beq:b=storage)by(exact(reusable_address_unique s floor hp b storage(proj1 Rb)Bready Pb)).

rewrite Aeq,Beq;intros base len addr [Seg|Seg] Word.
- exact(Keep account base len addr Ia Seg Word).
- exact(Keep storage base len addr Ib Seg Word).
Qed.
End Qz2dea.

Module Qz2deb.
Import Base Classical.
Import panLang.
Import panSem panProps.
Import ffi.
Import Ast.
Import finite_map.
Import string.
Import mlstring.
Import words.
Import SourceSemantics Parameters.
Import alignment.
Import Qz441 Qz440 Qz3 Qz5ef Qz2f6 Qz1247 Qz437 Qz2f4 Qz43e Qz22 Qz31c Qz45b Qz2072 Qz17 Qz60f Qz62f Qz43c Qz1b65 Qz19d Qz31f Qz7e Qz5 Qz1d Qz434 Qz162 Qz5f Qz4b.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.
Definition pre_watch(p:prog 64):=match p with
|panLang.Call _ f _|DecCall _ _ f _ _=>bool_decide(f=strlit "run_precompile")
|_=>false end.
Example pre_watch_checks:
forallb(excluded_entry pre_watch arena_family)(functions guestAst)=true /\
forallb(excluded_entry pre_watch init_only)(functions guestAst)=true /\
excludes_site pre_watch init_only first_initializer=true.
Proof. vm_compute;split;[reflexivity|split;reflexivity]. Qed.
Lemma pre_safe:directly_safe(function_body guestFn_run_precompile).
Proof. unfold directly_safe,local_global_check;intros k I;cbn[arena_fields map List.In]in I;destruct I as[<-|[<-|[<-|[]]]];vm_compute;reflexivity. Qed.
Lemma pre_complete:complete_pairs(function_body guestFn_run_precompile)=true.
Proof. vm_compute;reflexivity. Qed.
Theorem pre_frontier input ctxt s0 k lower site x args body ls rt r y hp:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
reached Qz1d.entry_call start site x ->calls_here site(strlit "run_precompile")args ->
Qz7e.entry_call x(strlit "run_precompile")args body ls rt ->
evaluate(body,set_locals ls(dec_clock x))=(r,y) ->finish_or_error r ->lower<=clock y ->
heap_ptr_at x hp ->w2n hp<=w2n heap_limit ->
exists top,heap_ptr_at y top /\aligned 3 top /\w2n hp<=w2n top<=w2n heap_limit.
Proof.
intros D start U P At Here Entry Run Flow Time Ptr Lim.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain _ _ _ D)).
pose proof(path_code _ _ (proj1 M) _ _ At)as C.
destruct(prologue_writer_heap_floor x y _ args body ls rt r (w2n hp) C (or_intror(or_introl eq_refl)) Entry
(ex_intro _ hp(conj Ptr(conj(N.le_refl _)Lim))) Run Flow)as(top & Stop & Span).
assert(Fn:body=function_body guestFn_run_precompile)by(rewrite(Qz1247.entry_body x _ _ _ _ _ C Entry);reflexivity).
subst body.
assert(Edge:child_run site x (function_body guestFn_run_precompile)(set_locals ls(dec_clock x))).
{
destruct site;cbn[calls_here]in Here;try contradiction;destruct Here as[-> ->];[eapply called_run|eapply bound_run];exact Entry. }
destruct pre_watch_checks as(C1 & C2 & C3).
assert(Ar:guest_arenas x).
{ refine(paired_source_arena pre_watch start x site lower C1 C2 eq_refl eq_refl C3 _ _ M (declaration_base _ _ _ D) U P _ At _).
- destruct tag;reflexivity.
- intros tag tail;destruct tag;reflexivity.
- destruct site;cbn[calls_here]in Here;try contradiction;destruct Here as[-> _];reflexivity.
- exact(N.le_trans _ _ _ Time(N.le_trans _ _ _ (evaluate_clock _ _ _ _ Run)(child_clock_bound _ _ _ _ Edge))). }
destruct(arenas_after input ctxt s0 k lower _ y _ r D U P (reached_child _ _ _ _ _ _ At Edge) pre_safe pre_complete Run Flow Time
ltac:(destruct Ar as(h & f & sp & T);exists h,f,sp;exact T))as(h & fp & sp & (Hh & _) & _ & _ & _ & _ & _ & Ah & _).
rewrite Stop in Hh;injection Hh as <-;exists top;auto.
Qed.
End Qz2deb.

Module Qz2dec.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Qzdb Qz2f5 Qz1247 Qz46 Qz2b2 Qze5 Qzd8a Qz1b80 Qz45b Qz1b89 Qzedb Qz4b3 Qzef9 Qz31f Qz7e Qz5 Qz1d.
Open Scope N_scope.
Local Opaque guest_table evaluate.

Import asm.
Import Ast.
Import Parameters.

Import ListNotations.

Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Definition pre_keys:=List.map strlit ["ev";"cur_cont";"frame_mem_ptr";"evm_empty";"scratch_ptr";"bs";"ts"].
Definition pre_list:=List.map strlit ["add_sat";
"alloc";
"be_top_bit";
"bit_length64";
"blake2_g";
"blake2b_f";
"bls_fp_add";
"bls_fp_add_raw";
"bls_fp_decode64";
"bls_fp_encode64";
"bls_fp_eq";
"bls_fp_from_be48";
"bls_fp_from_mont";
"bls_fp_half_can";
"bls_fp_inv";
"bls_fp_inv_raw";
"bls_fp_is_high";
"bls_fp_is_zero";
"bls_fp_lt_raw";
"bls_fp_mul";
"bls_fp_neg";
"bls_fp_pow";
"bls_fp_sgn0";
"bls_fp_shr1";
"bls_fp_sqr";
"bls_fp_sub";
"bls_fp_sub_raw";
"bls_fp_to_be48";
"bls_fp_to_mont";
"bls_g1_add_exec";
"bls_g1_msm_discount";
"bls_g1_msm_exec";
"bls_g2_add_exec";
"bls_g2_msm_discount";
"bls_g2_msm_exec";
"bls_map_fp2_to_g2_exec";
"bls_map_fp_to_g1_exec";
"bls_pairing_exec";
"bn254_g1_add";
"bn254_g1_mul";
"bn254_g1_to_bytes";
"bn254_init";
"bn254_miller_raw";
"bn254_pairing_check";
"bn254_parse_g1";
"bn254_parse_g2";
"bn_divmnu";
"bn_from_be";
"bn_mod";
"bn_mul";
"bn_to_be";
"bswap64";
"buffer_read";
"ceil32";
"charge_gas";
"digits_divmod";
"digits_len";
"digits_to_u256";
"div64by32";
"divmnu";
"ec_add_affine";
"ec_double";
"ec_is_infinity";
"ec_mul2";
"ec_set_affine";
"ec_set_infinity";
"ec_to_affine";
"ecp_add";
"ecp_double";
"ecp_is_inf";
"ecp_linefunc";
"ecp_mul";
"ecp_set_inf";
"fe_add";
"fe_eq";
"fe_is_zero";
"fe_mul";
"fe_mul_small";
"fe_neg";
"fe_set_one";
"fe_set_zero";
"fe_sqr";
"fe_sub";
"fn_inv";
"fn_mul";
"fp12_conj";
"fp12_copy";
"fp12_exp_x";
"fp12_final_exp";
"fp12_frob";
"fp12_inv";
"fp12_is_one";
"fp12_mul";
"fp12_pow_absx";
"fp12_set_one";
"fp2_add";
"fp2_conj";
"fp2_copy";
"fp2_eq";
"fp2_inv";
"fp2_is_zero";
"fp2_mul";
"fp2_mul_xi";
"fp2_neg";
"fp2_pow";
"fp2_scale";
"fp2_set_one";
"fp2_set_zero";
"fp2_sgn0";
"fp2_sqr";
"fp2_sub";
"fp6_add";
"fp6_copy";
"fp6_inv";
"fp6_mul";
"fp6_mul_v";
"fp6_neg";
"fp6_set_one";
"fp6_set_zero";
"fp6_sub";
"fp_add";
"fp_inv";
"fp_mul";
"fp_neg";
"fp_pow";
"fp_reduce";
"fp_sqr";
"fp_sqrt";
"fp_sub";
"fq12_cast";
"fq12_frob";
"fq12_inv";
"fq12_mul";
"fq12_pow_words";
"fq12_reduce";
"fq12_sqr";
"fq12_twist";
"fq2_mul";
"fq_add";
"fq_from_mont";
"fq_inv";
"fq_mul";
"fq_mul_small";
"fq_neg";
"fq_poly_deg";
"fq_poly_submul";
"fq_sub";
"fq_to_mont";
"g1_add";
"g1_copy";
"g1_decode";
"g1_double";
"g1_encode";
"g1_is_inf";
"g1_mul";
"g1_normalize";
"g1_on_curve";
"g1_set_inf";
"g1_subgroup_check";
"g2_add";
"g2_copy";
"g2_decode";
"g2_double";
"g2_encode";
"g2_is_inf";
"g2_mul";
"g2_neg";
"g2_normalize";
"g2_on_curve";
"g2_set_inf";
"g2_subgroup_check";
"heap_mark";
"heap_release";
"is_zero_bytes";
"iso_horner_fp";
"iso_horner_fp2";
"iso_map_g1";
"iso_map_g2";
"keccak256";
"keccak_absorb_block";
"keccak_f1600";
"kzg_decompress_g1";
"kzg_load_g1";
"kzg_neg_scalar";
"kzg_point_evaluation_exec";
"kzg_verify";
"map_fp2_to_g2";
"map_fp_to_g1";
"max";
"memcpy";
"memeq";
"memzero";
"min";
"mod_half";
"mod_sub";
"modexp";
"modexp_gas";
"modinv_bin";
"mul64x64";
"nlz32";
"p256_ec_add_affine";
"p256_ec_double";
"p256_ec_mul2";
"p256_fp_add";
"p256_fp_mul";
"p256_fp_reduce";
"p256_fp_sqr";
"p256_fp_sub";
"p256_on_curve";
"p256_set_affine";
"p256_set_infinity";
"p256_verify";
"pair_accumulate";
"pair_addition_step";
"pair_doubling_step";
"pair_ell";
"pair_miller_loop";
"pre_alt_bn128_add";
"pre_alt_bn128_mul";
"pre_alt_bn128_pairing_check";
"pre_blake2f";
"pre_bls_g1_add";
"pre_bls_g1_msm";
"pre_bls_g2_add";
"pre_bls_g2_msm";
"pre_bls_map_fp2_to_g2";
"pre_bls_map_fp_to_g1";
"pre_bls_pairing";
"pre_ecrecover";
"pre_identity";
"pre_kzg_point_evaluation";
"pre_modexp";
"pre_p256verify";
"pre_ripemd160";
"pre_sha256";
"ripemd160";
"ripemd160_block";
"rmd_f";
"rmd_k";
"rmd_kp";
"run_precompile";
"sat_word";
"secp256k1_address_of_point";
"secp256k1_decompress_r";
"secp256k1_ecrecover";
"secp256k1_recover";
"sha256";
"sha256_block";
"sha256_finish";
"sha256_state_init";
"st_be32";
"st_be64";
"st_le32";
"st_le64";
"swu_g1";
"swu_g2";
"swu_sqrt_division_fp";
"swu_sqrt_division_fp2";
"trap_with";
"u256_add";
"u256_add_carry";
"u256_bit";
"u256_bit_length";
"u256_divmod";
"u256_eq";
"u256_fits_word";
"u256_from_be";
"u256_is_zero";
"u256_limb";
"u256_lt";
"u256_mod";
"u256_mul_full";
"u256_mulmod";
"u256_sub";
"u256_to_be32";
"u256_to_digits";
"udivmod";
"words_of"].

Import Ascii.
Fixpoint pre_eq (x y:list ascii):bool:=
match x,y with
|[],[]=>true
|h::xs,k::ys=>if Ascii.eqb h k then pre_eq xs ys else false
|_,_=>false end.
Definition pre_names(f:mlstring):=existsb(fun g=>pre_eq(explode f)(explode g))pre_list.
Lemma pre_closed:forallb(fun key=>forallb(entry_ok key pre_names)(functions guestAst) &&
keeps_key key pre_names(precompile_dispatch))pre_keys=true.
Proof. vm_compute;reflexivity. Qed.
Lemma pre_start_keys {F}(s t:state 64 F)r:
code s=guest_table ->evaluate(precompile_dispatch,s)=(r,t) ->
forall key,List.In key pre_keys ->FLOOKUP(globals t)key=FLOOKUP(globals s)key.
Proof.
intros C Run key K.
pose proof(proj1(forallb_forall _ _)pre_closed key K)as H;apply andb_true_iff in H as(A & B).
exact(run_keeps_key key pre_names A (precompile_dispatch,s) C B r t Run).
Qed.

Local Opaque guestAst guest_table evaluate.
Theorem startup_precompile_stack input ctxt s0 k site x child rec args b ls rt outcome y:
evaluate_decls (set_structs ctxt (sourceInitialState input)) guestAst = Some s0 ->
code x=guest_table ->reached Qz1d.entry_call (set_clock k s0) site x ->
calls_here site (strlit "run_precompile") args ->
Qz7e.entry_call x (strlit "run_precompile") args b ls rt ->
startup_stack x child rec -> frame_record child ->
evaluate (b,set_locals ls (dec_clock x))=(outcome,y) -> finish_or_error outcome ->
startup_stack y child rec.
Proof.
intros D Code At Call Entry (Active & Cur & (w & E) & base & sp & cap & fp & top & Base & Sp & Cap & Size & Bound & Low & High & Top & Fp & Rest) Fr Run Flow.
assert (Body : b=precompile_dispatch).
{ rewrite (Qz1247.entry_body x _ _ _ _ _ Code Entry); reflexivity. }
subst b.
pose proof(pre_start_keys (set_locals ls(dec_clock x)) y outcome Code Run)as Keep.
assert(Fields:forall off,off=8 \/off=16 \/off=232 ->gas_cell y child off=gas_cell x child off).
{ intros off Off.
assert (Above : scratchStart<=w2n (child+n2w off)%w).
{ destruct Fr as (Bottom & Roof & _); change scratchEnd with 2965299200 in Roof.
rewrite frame_slot_offset by (change (dimword 64) with 18446744073709551616; lia); lia. }
exact(initialized_dispatch_keeps_observed_cell input ctxt s0 k site x args ls rt child (child+n2w off)%w
outcome y D At Call Entry Active Fr Above (or_intror (ex_intro _ off (conj (or_intror Off) eq_refl)))
(modexp_division_frame _ Above) Run Flow). }
unfold active_child in Active;unfold startup_stack,active_child,empty_word,placed_stack.
split;[|split;[|split;[exists w|exists base,sp,cap,fp,top;rewrite !Fields by lia;refine(conj Base(conj Sp(conj Cap(conj Size(conj Bound(conj Low(conj High(conj _(conj _ Rest)))))))))]]].
all:rewrite Keep by(cbn;tauto);assumption.
Qed.
End Qz2dec.

Module Qz2ded.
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
Import Qzd6b Qzd62 Qzefc Qzf0a Qz1247 Qz46 Qze5 Qz22 Qz45b Qz2de1 Qzf23 Qz17 Qz60f Qz4b3 Qz2ee Qz19d Qz31f Qz7e Qz843 Qz1a3 Qz2dea Qz256d Qz5 Qz67b Qz9fd Qz1d Qz2deb Qz1f5b Qz2dec Qz162 Qze55.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Section Pre.
Context (en:state 64 HostMemory.HostMemory) (lower:N) (ev rec bs pl rows n bo arr tx log:word 64)
(builder:builder_region)(msg fence first:word 64) (a b:table_instance).
Definition startup_pre_cells:=forall site args x ls rt r y hp,
calls_here site(strlit "run_precompile")args ->reached prologue en site x ->
Qz7e.entry_call x(strlit "run_precompile")args precompile_dispatch ls rt ->
evaluate(precompile_dispatch,set_locals ls(dec_clock x))=(r,y) ->finish_or_error r ->
lower<=clock y ->linked_frame_state x ev rec bs pl rows n bo arr tx log builder msg fence first a b ->
heap_ptr_at x hp ->
runtime_cells x y bs tx msg hp (message_table_regions bs pl rows n bo arr tx log builder fence first).

Theorem linked_pre_regions input ctxt s0 k:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
reached Qz1d.entry_call start prologue en ->frame_record ev ->
startup_pre_cells ->linked_prologue_writer en lower ev rec bs pl rows n bo arr tx log builder msg fence first a b(strlit "run_precompile").
Proof.
intros D start U P Reach Fr Cells site args x body ls rt r y Here At Enter Run Flow Time Live.
pose proof(reached_trans _ _ _ _ _ _ Reach At)as Rx.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain _ _ _ D)).
pose proof(path_code _ _ (proj1 M) _ _ Rx)as Cx.
assert(Fn:body=precompile_dispatch)by(rewrite(Qz1247.entry_body x _ _ _ _ _ Cx Enter);reflexivity).
subst body.
pose proof Live as(Stack & Tables & (floor & Pa & Pb & Wa & Wb & Ra & Rb & Apart) & Links).
pose proof Tables as(hp & old & fresh & warm & Ptr & Al & Lim & _).
pose proof(Cells site args x ls rt r y hp Here At Enter Run Flow Time Live Ptr)as Frame.
pose proof(runtime_cells_warm x y bs pl rows n bo arr tx log builder msg fence first ev floor a b Tables
(conj Pa(conj Pb(conj Wa(conj Wb(conj Ra(conj Rb Apart)))))) (proj1 Links)(proj2 Links)
(fun h H=>Cells site args x ls rt r y h Here At Enter Run Flow Time Live H))as Keep.
destruct(pre_frontier input ctxt s0 k lower site x args _ ls rt r y hp D U P Rx Here Enter Run Flow Time Ptr Lim)as(top & Stop & Align & Span).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
pose proof(pre_start_keys (set_locals ls(dec_clock x)) y r Cx Run)as Keys.
assert(C:forall i,i=168 \/i=176 ->load_table(memory y)ev i=load_table(memory x)ev i).
{ intros i H;unfold load_table;f_equal;exact(reached_precompile_handle input ctxt s0 k site x ev args _ ls rt r y i D Rx Here Enter (proj1 Stack) Fr H Run Flow). }
assert(H:forall i,i=152 \/i=160 ->load_table(memory y)msg i=load_table(memory x)msg i).
{ intros i I;unfold load_table;f_equal;apply(proj1 Frame);right;right;unfold contained_word.
destruct Tables as(h & _ & _ & _ & _ & _ & _ & _ & _ & _ & Top & First & _).
pose proof(w2n_lt h);rewrite frame_slot_offset by lia;lia. }
split;[exact(startup_precompile_stack input ctxt s0 k site x ev rec args _ ls rt r y D Cx Rx Here Enter Stack Fr Run Flow)|].
refine(conj (runtime_cells_frame x y _ _ _ _ _ _ _ _ _ _ _ _ hp top Tables Ptr Stop Align Span
(Keys (strlit "bs") ltac:(cbn;tauto)) (Keys (strlit "ts") ltac:(cbn;tauto)) Dom Byte Frame)(conj _ _)).
- exists floor;unfold child_access_rows;rewrite !C by auto.
refine(conj Pa(conj Pb(conj Wa(conj Wb(conj _(conj _ Apart)))))).
+ exact(truncate_row_segments x y floor a Ra Dom Byte (fun p n c S=>Keep p n c(or_introl S))).
+ exact(truncate_row_segments x y floor b Rb Dom Byte (fun p n c S=>Keep p n c(or_intror S))).
- unfold child_message_links;rewrite !C,!H by auto;exact Links.
Qed.
End Pre.
End Qz2ded.

Module Qz2dee.
Import Base Classical.
Import panLang.
Import panSem panProps.
Import ffi.
Import Ast.
Import finite_map.
Import string.
Import mlstring.
Import words.
Import SourceSemantics Parameters.
Import List.
Import ListNotations.
Import Qzd62 Qzdb Qzf66 Qz1 Qze5 Qz2de9 Qz4be Qzf1e Qz4d2 Qz2a3 Qz4d1 Qz60f Qz2ee Qzef9 Qz7e Qz50 Qz51 Qz6d7 Qz322 Qz19b Qz2c9 Qz4b9 Qz469 Qz350 Qz5 Qz1d Qz2de7 Qz2ded.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
End Qz2dee.

Module Qz2def.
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
Import Qzd6b Qzd62 Qzefc Qzf0a Qz1247 Qz46 Qze5 Qz22 Qz45b Qz2de1 Qzf23 Qz17 Qz60f Qz4b3 Qz2ee Qz19d Qz31f Qz7e Qz843 Qz1a3 Qz2dea Qz256d Qz5 Qz67b Qz9fd Qz1d Qz2deb Qz1f5b Qz2dec Qz162 Qze55.
Import Qz2ded Qz1915 Qz23e7 Qz12c7 Qzdea Qzd6c Qz4b.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Section Pre.
Context (en:state 64 HostMemory.HostMemory) (lower:N) (ev rec bs pl rows n bo arr tx log:word 64)
(builder:builder_region)(msg fence first:word 64) (a b:table_instance).

Theorem root_precompile_cells input ctxt s0 k:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->
reached Qz1d.entry_call (set_clock k s0) prologue en ->frame_record ev ->
startup_pre_cells en lower ev rec bs pl rows n bo arr tx log builder msg fence first a b.
Proof.
intros D Root Fr site args x ls rt r y hp Here At Enter Run Flow Time (Stack & Tables & _) Ptr.
pose proof(entry_reached _ _ _ _ _ _ _ _ _ At Here Enter)as Visit.
destruct Tables as(h & old & fresh & warm & H & Al & Lim & BT & TF & FM & Top & FH & Bs & _).
unfold heap_ptr_at in H;rewrite Ptr in H;injection H as <-.
assert(Keep:forall addr,w2n bs<=w2n addr ->w2n addr+8<=w2n hp ->memory y addr=memory x addr).
{ intros addr Above Below.
exact(paid_dispatch_word input ctxt s0 k en (set_locals ls(dec_clock x)) ev bs hp addr r y D Root Visit (proj1 Stack) Fr Bs Ptr Lim Above Below Run Flow). }
split.
- intros addr [[L E]|[[L E]|[L E]]];apply Keep;lia.
- intros old' fresh' warm' _ _ _ Group row base len addr I Seg [Low End].
destruct(proj1 Group row I)as(Ready & Apart).
pose proof(message_prefix_region bs pl rows n bo arr tx log builder fence first)as Prefix.
pose proof(table_segment_above_prefix x hp row bs base len Ready Seg (Apart _ _ base len Prefix Seg)).
destruct Ready as(Base & Width & Wide & Rep).
destruct(reusable_table_contents_segments x hp _ _ _ _ Rep Base Wide base len Seg)as(_ & _ & Upper).
apply Keep;lia.
Qed.
End Pre.
End Qz2def.

Module Qz2df0.
Import Base Classical.
Import panLang.
Import panSem panProps.
Import ffi.
Import Ast.
Import finite_map.
Import string.
Import mlstring.
Import words.
Import SourceSemantics Parameters.
Import List.
Import ListNotations.
Import Qzd62 Qzdb Qzf66 Qz1 Qze5 Qz2de9 Qz4be Qzf1e Qz4d2 Qz2a3 Qz4d1 Qz60f Qz2ee Qzef9 Qz7e Qz50 Qz51 Qz6d7 Qz322 Qz19b Qz2c9 Qz4b9 Qz469 Qz350 Qz5 Qz1d Qz2de7 Qz2ded.
Import Qz2dee Qz2def.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
End Qz2df0.

Module Qz2df1.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Qz11fa Qz50 Qz162 Qz4b.
Open Scope N_scope.


Import Qzf0b Qz162.
Import Qz1a58 Qz1553 Qz1a51.

Import Qz2272 Qz221e Qz2222.

Lemma reservation_rebase {F}(x:state 64 F)bs tx msg fence first owns fence' first' hp:
runtime_tables_owning x bs tx msg fence first owns ->heap_ptr_at x hp ->
w2n tx+72<=w2n fence' ->w2n fence'<=w2n msg ->w2n msg+176<=w2n first' ->
w2n first'+88<=w2n hp ->runtime_tables_owning x bs tx msg fence' first' owns.
Proof.
intros(h & os & fs & ws & H & Al & Max & BsTx & _ & _ & _ & _ & Rest) Ptr A B C D.
unfold heap_ptr_at in H;rewrite Ptr in H;injection H as <-.
exists hp,os,fs,ws;exact(conj Ptr(conj Al(conj Max(conj BsTx(conj A(conj B(conj C(conj D Rest)))))))).
Qed.
End Qz2df1.

Module Qz2df2.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import Qz1aa9 Qz3 Qz1eb6 Qz1 Qz436 Qz22 Qz1eb9 Qz1ebb Qz1ebf Qzd57 Qz17 Qz946 Qzdfe Qz944 Qz2ff Qz60f Qz945 Qz117b Qz19d Qz31f Qz7e Qz461 Qz1a3 Qz5 Qz1181 Qz1d Qz9ec Qz6b7 Qz1a2 Qz1ec3.

Open Scope N_scope.

Local Abbreviation move := (function_body guestFn_move_ether).
Local Abbreviation get := (strlit "get_account").
Local Abbreviation account := (function_body guestFn_get_account).

Import Qz1aa4 Qz1ec7 Qzdb Qze5 Qz2e4 Qzd8a Qz2ee Qz1ec8 Qz1b33 Qz1c1 Qz12c7 Qz4ac Qz1ec9 Qz9b7 Qz51.
Import Parameters.
Local Opaque evaluate guest_table guestAst.
Import extra.
Import Qz50 Qz12b5 Qz1177 Qzdf8.
Local Lemma loaded_transfer_domains {F}(en caller:state 64 F)site args body ls rt ev msg:
mapped en ->active_child en ev ->frame_record ev ->gas_cell en ev 112=panSem.Word msg ->
reached prologue en site caller ->calls_here site(strlit "move_ether")args ->
Qz7e.entry_call caller(strlit "move_ether")args body ls rt ->
memaddrs en(msg+n2w 16)%w /\memaddrs en(msg+n2w 32)%w.
Proof.
intros M E Fr Cell At Here (vs & Args & _).
pose proof(prologue_move_message en caller site args msg (proj1 M) At Here
(prologue_loads_message en ev msg E (scalar_frame_access en ev 112 M Fr ltac:(lia) eq_refl) Cell))as Msg.
rewrite(prologue_move_operands en caller site args (proj1 M) At Here)in Args.
change(extra.OPT_MMAP(eval caller)[panLang.Load One(increment(strlit "msg")(n2w 16));
panLang.Load One(increment(strlit "msg")(n2w 32));Var Local(strlit "v")]=Some vs)in Args.
cbn[extra.OPT_MMAP]in Args.
destruct(eval caller(panLang.Load One(increment(strlit "msg")(n2w 16))))as[from|]eqn:A;[|discriminate].
destruct(eval caller(panLang.Load One(increment(strlit "msg")(n2w 32))))as[to|]eqn:B;[|discriminate].
rewrite(proj2 M),<-(proj2(path_mapped _ _ _ _ M At));split;
[exact(load_in_domain caller _ _ from (increment_eval _ _ _ _ Msg) A)
|exact(load_in_domain caller _ _ to (increment_eval _ _ _ _ Msg) B)].
Qed.
Import Qzdea Qz227b Qz2df1 Qz1f46 Qzd6b Qzd6c.
End Qz2df2.

Module Qz2df3.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.

Import panLang.
Import panSem panProps.
Import Ast.
Import Qzdb Qz3 Qz1 Qz2f4 Qz7f Qz1c1 Qz431 Qz942 Qz63 Qz1b33 Qz2ee Qz19d Qz31f Qz7e Qz5f2 Qz5.

Import extra.
Import Qz1ece Qzecb Qz11e Qzecc.
Open Scope N_scope.

Local Definition move_site(p:prog 64):bool:=
match p with panLang.Call _ f _|DecCall _ _ f _ _=>bool_decide(f=strlit "move_ether")|_=>false end.
Local Definition dispatch_callees:=Eval vm_compute in call_closure 5000 [](Qz942.callees prologue_dispatch).
Local Definition dispatch_name f:=existsb(fun k=>bool_decide(k=f))dispatch_callees.

Local Example no_move_away_from_transfer_branch:
forallb(excluded_entry move_site dispatch_name)(functions guestAst)=true /\
excludes_site move_site dispatch_name prologue_dispatch=true.
Proof. vm_compute;split;reflexivity. Qed.

Local Example prologue_shape:
prologue=Seq panLang.Skip(Dec(strlit "msg")One(gas_load(strlit "ev")112)(Seq prologue_prefix prologue_dispatch)).
Proof. reflexivity. Qed.

Local Definition transfer_guard:exp 64:=
Cmp asm.NotEqual(panLang.Load One(Qz1.increment(strlit "msg")(n2w 136)))(Const(n2w 0)).
Local Definition guarded_transfer:=match prologue_prefix with If _ p _=>p|_=>panLang.Skip end.
Local Example prologue_prefix_shape:
prologue_prefix=If transfer_guard guarded_transfer panLang.Skip.
Proof. reflexivity. Qed.

Local Opaque evaluate guest_table.


Local Lemma zero_test_entry {F}(s:state 64 F) body ls rt:
code s=guest_table ->
Qz7e.entry_call (set_var(strlit "v")zero_value s)(strlit "u256_is_zero")[Var Local(strlit "v")]body ls rt ->
body=function_body guestFn_u256_is_zero /\FLOOKUP ls(strlit "a")=Some zero_value.
Proof.
intros C (vs & Args & Lookup & _).
assert(A:extra.OPT_MMAP(eval(set_var(strlit "v")zero_value s))[Var Local(strlit "v")]=Some[zero_value]).
{ cbn [extra.OPT_MMAP eval set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide(strlit "v"=strlit "v"));[reflexivity|contradiction]. }
rewrite A in Args;injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "u256_is_zero")=Some([(strlit "a",Comb [One;One;One;One])],(function_body guestFn_u256_is_zero,One)))by(vm_compute;reflexivity).
unfold lookup_code in Lookup;cbn [code set_var set_locals]in Lookup;rewrite C,Fn in Lookup.
destruct(_ && _)%bool in Lookup;[injection Lookup as <- <- _;split;reflexivity|discriminate Lookup].
Qed.

Local Lemma zero_guard_no_move {F}(s caller:state 64 F)site:
code s=guest_table ->eval s transfer_value=Some zero_value ->
reached guarded_transfer s site caller ->move_site site=true ->False.
Proof.
intros C V Path Move.
destruct no_move_away_from_transfer_branch as(Closed & _).
destruct(reach_first _ _ _ _ Path)as[(<- & <-)|(body & mid & Step & Rest)];[discriminate Move|].
change(guarded_transfer)with(Dec(strlit "v")(Comb [One;One;One;One])transfer_value
(match guarded_transfer with Dec _ _ _ q=>q|_=>Skip end))in Step.
inversion Step;subst.
match goal with Eq:eval s transfer_value=Some _|-_=>rewrite V in Eq;injection Eq as <- end.
destruct(reach_first _ _ _ _ Rest)as[(<- & <-)|(p & u & Edge & Within)];[discriminate Move|].
cbv beta iota delta [guarded_transfer prologue_prefix prologue guestFn_frame_prologue function_body body] in Edge.
inversion Edge;subst.
- match goal with En:Qz7e.entry_call _ _ _ _ _ _|-_=>destruct(zero_test_entry s _ _ _ C En)as(-> & _)end.
pose proof(excluded_reach move_site dispatch_name Closed (function_body guestFn_u256_is_zero) (set_locals ls(dec_clock(set_var(strlit "v")zero_value s))) site caller C eq_refl Within)as Bad;congruence.
- match goal with En:Qz7e.entry_call _ _ _ _ _ _|-_=>destruct(zero_test_entry s _ _ _ C En)as(-> & Arg)end.
match goal with E:evaluate(function_body guestFn_u256_is_zero,?st)=_|-_=>
rewrite(zero_test_run st Arg)in E;injection E as <- <- end.
destruct(reach_first _ _ _ _ Within)as[(<- & <-)|(p' & u' & Branch & Last)];[discriminate Move|].
inversion Branch;subst.
match goal with E:eval _ _=Some(ValWord ?w)|-_=>
cbn [eval set_var set_locals locals] in E;rewrite FLOOKUP_UPDATE in E;
destruct(decide(strlit "z"=strlit "z"))in E;[injection E as <-|contradiction]end.
lazymatch type of Last with reached _ ?st _ _=>change(reached panLang.Skip st site caller)in Last;
pose proof(excluded_reach move_site dispatch_name Closed panLang.Skip st site caller C eq_refl Last)as Bad;congruence end.
Qed.

Theorem quiet_excludes_move_ether {F}(en caller:state 64 F)site args ev msg:
code en=guest_table ->FLOOKUP(globals en)(strlit "ev")=Some(ValWord ev) ->
memaddrs en(ev+n2w 112)%w ->gas_cell en ev 112=Word msg ->
memaddrs en(msg+n2w 136)%w ->quiet_transfer en msg ->
reached prologue en site caller ->calls_here site(strlit "move_ether")args ->False.
Proof.
intros Code Ev Domain Message DomainFlag Quiet Visit Call.
destruct Quiet as(flag & Field & [->|Value]).
{ exact(zero_transfer_excludes_move_ether en caller site args ev msg Code Ev Domain Message DomainFlag Field Visit Call). }
assert(Move:move_site site=true).
{ destruct site;cbn[calls_here]in Call;try contradiction;destruct Call as[-> ->];reflexivity. }
destruct no_move_away_from_transfer_branch as(Closed & Dispatch).
rewrite prologue_shape in Visit.
destruct(reach_first _ _ _ _ Visit)as[(<- & <-)|(body & mid & Step & Rest)];[discriminate Move|].
destruct(seq_child_cases _ _ _ _ _ Step)as[(-> & ->)|(-> & First)].
{ pose proof(excluded_reach move_site dispatch_name Closed panLang.Skip en site caller Code eq_refl Rest)as No.
congruence. }
rewrite evaluate_eqn in First;injection First as <-.
destruct(reach_first _ _ _ _ Rest)as[(<- & <-)|(body & entry & Step' & Rest')];[discriminate Move|].
pose proof(prologue_loads_message en ev msg Ev Domain Message)as LoadValue.
inversion Step';subst.
match goal with Eq:eval en(gas_load _ _)=Some _|-_=>rewrite LoadValue in Eq;injection Eq as <- end.
set(s:=prologue_entry en msg)in *.
destruct(reach_first _ _ _ _ Rest')as[(<- & <-)|(body & at_body & Edge & Within)];[discriminate Move|].
destruct(seq_child_cases _ _ _ _ _ Edge)as[(-> & ->)|(-> & Before)].
- rewrite prologue_prefix_shape in Within.
destruct(reach_first _ _ _ _ Within)as[(<- & <-)|(body & selected & Branch & After)];[discriminate Move|].
inversion Branch;subst.
assert(V:eval s transfer_value=Some zero_value).
{ unfold transfer_value;cbn [eval];rewrite(increment_eval s (strlit "msg")msg(n2w 56)eq_refl);exact Value. }
match type of After with reached (if ?test then _ else _) _ _ _=>destruct test in After end.
+ exact(zero_guard_no_move s caller site Code V After Move).
+ pose proof(excluded_reach move_site dispatch_name Closed panLang.Skip s site caller Code eq_refl After)as No;congruence.
- pose proof(eq_trans(evaluate_code_invariant _ _ _ _ Before)Code)as Dcode.
pose proof(excluded_reach move_site dispatch_name Closed prologue_dispatch at_body site caller Dcode Dispatch Within)as No.
congruence.
Qed.
End Qz2df3.

Module Qz2df4.
Import Base Classical.
Import panLang.
Import panSem panProps.
Import ffi.
Import Ast.
Import finite_map.
Import string.
Import mlstring.
Import words.
Import SourceSemantics Parameters.
Import List.
Import ListNotations.
Import Qzd62 Qzdb Qzf66 Qz1 Qze5 Qz2de9 Qz4be Qzf1e Qz4d2 Qz2a3 Qz4d1 Qz60f Qz2ee Qzef9 Qz7e Qz50 Qz51 Qz6d7 Qz322 Qz19b Qz2c9 Qz4b9 Qz469 Qz350 Qz5 Qz1d Qz2de7 Qz2ded.
Import Qz2dee Qz2def.
Import Qz19d Qz3 Qz2df0 Qz2df2 Qz1f46 Qzecc Qz2df3 Qz31f Qzf23 Qz67b Qz9fd Qz1a3 Qz17 Qzd8a.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
End Qz2df4.

Module Qz2df5.
Import Base Classical.
Import panLang.
Import panSem panProps.
Import ffi.
Import Ast.
Import finite_map.
Import string.
Import mlstring.
Import words.
Import SourceSemantics Parameters.
Import List.
Import ListNotations.
Import Qzd62 Qzdb Qzf66 Qz1 Qze5 Qz2de9 Qz4be Qzf1e Qz4d2 Qz2a3 Qz4d1 Qz60f Qz2ee Qzef9 Qz7e Qz50 Qz51 Qz6d7 Qz322 Qz19b Qz2c9 Qz4b9 Qz469 Qz350 Qz5 Qz1d Qz2de7 Qz2ded.
Import Qz2dee Qz2def.
Import Qz19d Qz3 Qz2df0 Qz2df2 Qz1f46 Qzecc Qz2df3 Qz31f Qzf23 Qz67b Qz9fd Qz1a3 Qz17 Qzd8a.
Import Qz2df4 Qz1b2a Qz1fed.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
End Qz2df5.

Module Qz2df6.
Import alignment.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzd6b Qz6b5 Qz6b3 Qzc30 Qzdea Qzd6c Qz5 Qz67b Qz9fd Qz162 Qzd66 Qz889 Qz4b.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque guestAst guest_table.
Import lemmas.

Import Qz6b0 Qz256d Qzefc Qzf0a Qzefa Qz843 Qze5 Qz46 Qzdb.
Import List.
Import ListNotations.

Import Qzd78 Qzde9 Qz183 Qz1a51.

Import Qz256e Qz170d Qzf1e.
Lemma stable_warm_linked {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first ev a b:
linked_driver_memory s bs pl rows n bo arr tx log builder msg fence first ev a b ->
stable_warm s t msg ->
forall base len addr,(instance_segments a base len \/instance_segments b base len) ->
contained_word base len addr ->memory t addr=memory s addr.
Proof.
intros((hp & old & fresh & warm & Ptr & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Rows & Group & _) &
(floor & Access) & Links)(_ & _ & _ & Keep).
destruct(rollback_warm_members s hp floor ev msg old fresh warm a b _ Rows Group Access Links)as(-> & _).
destruct(Keep hp Ptr)as(stop & _ & _ & W).
specialize(W [a;b] Rows (fun r I=>proj1(proj1 Group r (in_or_app _ _ _ (or_intror I))))).
intros base len addr [Seg|Seg] Word.
- exact(W a (or_introl eq_refl) base len addr Seg Word).
- exact(W b (or_intror(or_introl eq_refl)) base len addr Seg Word).
Qed.
End Qz2df6.

Module Qz2df7.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.

Import Qz2223 Qz226f Qz221e Qz2279 Qz221d Qz3 Qz1eb6 Qz1 Qz12c7 Qz436 Qz22 Qz1176 Qz1ebf Qzd57 Qz1ec4 Qz17 Qz946 Qzdfe Qz944 Qz1ec6 Qz2ff Qz60f Qz945 Qz19d Qz7e Qz1a3 Qz5 Qz1181 Qz1d Qz9ec Qz6b7 Qz1a2 Qz1ec3.
Import Qz2272 Qz2222 Qz2274 Qz2273 Qz2275.
Open Scope N_scope.

Local Abbreviation move := (function_body guestFn_move_ether).
Local Abbreviation get := (strlit "get_account").
Local Abbreviation account := (function_body guestFn_get_account).

Local Example get_declaration:
FLOOKUP guest_table get=Some([(strlit "addr",One)],(account,One)) /\evm_quiet_fn get=true.
Proof. vm_compute;split;reflexivity. Qed.

Local Opaque evaluate guest_table guestAst.

Import Parameters.
Import Qz256e Qzde9 Qz162.
End Qz2df7.

Module Qz2df8.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import Qz1aa9 Qz3 Qz1eb6 Qz1 Qz436 Qz22 Qz1eb9 Qz1ebb Qz1ebf Qzd57 Qz17 Qz946 Qzdfe Qz944 Qz2ff Qz60f Qz945 Qz117b Qz19d Qz31f Qz7e Qz461 Qz1a3 Qz5 Qz1181 Qz1d Qz9ec Qz6b7 Qz1a2 Qz1ec3.

Open Scope N_scope.

Local Abbreviation move := (function_body guestFn_move_ether).
Local Abbreviation get := (strlit "get_account").
Local Abbreviation account := (function_body guestFn_get_account).

Import Qz1aa4 Qz1ec7 Qzdb Qze5 Qz2e4 Qzd8a Qz2ee Qz1ec8 Qz1b33 Qz1c1 Qz12c7 Qz4ac Qz1ec9 Qz9b7 Qz51.
Import Parameters.
Local Opaque evaluate guest_table guestAst.
Import extra.
Import Qz50 Qz12b5 Qz1177 Qzdf8.
Local Lemma loaded_transfer_domains {F}(en caller:state 64 F)site args body ls rt ev msg:
mapped en ->active_child en ev ->frame_record ev ->gas_cell en ev 112=panSem.Word msg ->
reached prologue en site caller ->calls_here site(strlit "move_ether")args ->
Qz7e.entry_call caller(strlit "move_ether")args body ls rt ->
memaddrs en(msg+n2w 16)%w /\memaddrs en(msg+n2w 32)%w.
Proof.
intros M E Fr Cell At Here (vs & Args & _).
pose proof(prologue_move_message en caller site args msg (proj1 M) At Here
(prologue_loads_message en ev msg E (scalar_frame_access en ev 112 M Fr ltac:(lia) eq_refl) Cell))as Msg.
rewrite(prologue_move_operands en caller site args (proj1 M) At Here)in Args.
change(extra.OPT_MMAP(eval caller)[panLang.Load One(increment(strlit "msg")(n2w 16));
panLang.Load One(increment(strlit "msg")(n2w 32));Var Local(strlit "v")]=Some vs)in Args.
cbn[extra.OPT_MMAP]in Args.
destruct(eval caller(panLang.Load One(increment(strlit "msg")(n2w 16))))as[from|]eqn:A;[|discriminate].
destruct(eval caller(panLang.Load One(increment(strlit "msg")(n2w 32))))as[to|]eqn:B;[|discriminate].
rewrite(proj2 M),<-(proj2(path_mapped _ _ _ _ M At));split;
[exact(load_in_domain caller _ _ from (increment_eval _ _ _ _ Msg) A)
|exact(load_in_domain caller _ _ to (increment_eval _ _ _ _ Msg) B)].
Qed.
Import Qzdea Qz227b Qz2df1 Qz1f46 Qzd6b Qzd6c.

Import Qz256e Qz2df7 Qz1ed0.
End Qz2df8.

Module Qz2df9.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz1e66 Qz1db0 Qzced Qzd06 Qz99a Qz99b Qz9e2 Qz46b Qz9e5 Qz2f5 Qz1d Qz19d Qz7e Qz17 Qz3 Qz5 Qz9ec Qz6b7 Qzd57 Qzd59 Qz437 Qz22 Qzd6c Qz4b Qz2ee Qz1ed0 Qz1181 Qz1ebf Qzdb Qz1502 Qzdfe Qz9ed.
Open Scope N_scope.
Local Opaque evaluate.

Import Qz1f46 Qz436.


Import Qz256b.
Definition address_index_at {F}(en:state 64 F) msg:=exists bs pl rows n bo arr tx log builder fence first sender recipient,
indexed_transfer_tables en bs pl rows n bo arr tx log builder msg fence first /\
w2n sponge_frontier<=w2n bs /\gas_cell en msg 16=panSem.Word sender /\
gas_cell en msg 32=panSem.Word recipient /\
(separated_block_account_key bs sender \/reserved_address_key en bs tx msg fence first sender) /\(separated_block_account_key bs recipient \/reserved_address_key en bs tx msg fence first recipient) /\
storage_key_order bs tx /\FLOOKUP(globals en)sk_key=Some(ValWord(block_key_address bs)) /\
w2n bs+80<=w2n log /\w2n log+journal_bytes<=w2n tx /\
FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) /\
FLOOKUP(globals en)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)).

Definition address_index_rows {F}(en:state 64 F)msg:=exists bs pl rows n bo arr tx log builder fence first sender recipient,
indexed_transfer_tables en bs pl rows n bo arr tx log builder msg fence first /\
FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) /\
gas_cell en msg 16=panSem.Word sender /\gas_cell en msg 32=panSem.Word recipient /\
(separated_block_account_key bs sender \/reserved_address_key en bs tx msg fence first sender) /\(separated_block_account_key bs recipient \/reserved_address_key en bs tx msg fence first recipient).

Theorem initialized_address_index_rows input ctxt s0 k en msg:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1d.entry_call start prologue en ->address_index_rows en msg ->address_index_at en msg.
Proof.
intros D start At(bs & pl & rows & n & bo & arr & tx & log & builder & fence & first & sender & recipient &
Live & Journal & From & To & Sender & Recipient).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain _ _ _ D)).
destruct ProofBatch0086.Qz1db0.journal_entry_checks as(_ & _ & _ & Closed & Good).
destruct(reached_cut _ _ _ Closed _ _ _ _ (proj1 M) Good prologue_requires_initialization At)as(q & st & Q & Init & Path).
pose proof(reached_selected tail_marker _ _ _ _ (proj1 M) Init Q)as In;rewrite unique_initialized_tail in In;destruct In as[<-|[]].
pose proof(path_code _ _ (proj1 M) _ _ Init)as C.
pose proof(proj1 Live)as(h & old & fresh & warm & Ptr & _ & Limit & Positive & Tx & Fence & Msg & Bound & B & T & _).
destruct(tail_transaction_floor input ctxt s0 k st prologue en bs tx D Init Path B T Positive)as(j & AfterKey & BeforeTx & J).
destruct journal_globals_fixed as((JStable & JK) & (CapStable & CK)).
rewrite(proj2(reached_keeps_key _ _ JK _ _ _ _ C JStable Path)),J in Journal;injection Journal as <-.
destruct(initialized_block_key_address input ctxt s0 k st D Init)as(block & BG & Key).
rewrite(proj2(reached_keeps_key _ _ (proj1 block_pointer_after_init) _ _ _ _ C (proj2 block_pointer_after_init) Path)),BG in B;injection B as <-.
destruct initialized_tail_checked as(_ & _ & _ & _ & Stable & Keeps & _).
destruct(initialized_storage_key_table input ctxt s0 k st D Init)as(buf & G & block' & table & B' & _ & Sponge & _).
rewrite BG in B';injection B' as <-.
destruct(initialized_tail_journal start st M (declaration_base _ _ _ D)Init)as(buf' & log' & stop & (_ & JJ & Cap & _) & _).
assert(Above:w2n block+80<=w2n(block_key_address block))by(apply block_key_above_record;lia).
exists block,pl,rows,n,bo,arr,tx,j,builder,fence,first,sender,recipient.
split;[exact Live|split;[exact Sponge|split;[exact From|split;[exact To|split;[exact Sender|split;[exact Recipient|]]]]]].
split;[split;lia|split;[rewrite(proj2(reached_keeps_key _ _ Keeps _ _ _ _ C Stable Path));exact Key|]].
split;[lia|split;[exact BeforeTx|split]].
- rewrite(proj2(reached_keeps_key _ _ JK _ _ _ _ C JStable Path));exact J.
- rewrite(proj2(reached_keeps_key _ _ CK _ _ _ _ C CapStable Path));exact Cap.
Qed.
End Qz2df9.

Module Qz2dfa.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.

Import Qzd6b Qzdf9 Qz464 Qzdb Qz3 Qz1eaa Qz1ead Qz17ad Qz2f4 Qz17e Qz117a Qz17 Qzdfe Qz942 Qz944 Qz2ff Qz945 Qz1179 Qz19d Qz31f Qzeaf Qz7e Qz115a Qz51 Qzd6c Qz5 Qz67b Qz256e Qz2571 Qz2570 Qz256f Qz9ec Qz6b7 Qz6b0 Qz162 Qz1175 Qz1a2 Qz1173 Qz889 Qz18f4.
Open Scope N_scope.

Local Abbreviation clear_storage := (function_body guestFn_destroy_storage).
Local Abbreviation table_set := (function_body guestFn_htab_set).
Local Abbreviation storage_key := (function_body guestFn_sk_make).
Local Definition mark_call f:=bool_decide(f=strlit "htab_set").
Local Definition key_call f:=bool_decide(f=strlit "sk_make").
Definition storage_clear_summarized_call f:=mark_call f||key_call f||bool_decide(f=strlit "jdel").
Local Definition clear_site(p:prog 64):bool:=
match p with Call _ f _|DecCall _ _ f _ _=>storage_clear_summarized_call f|_=>false end.
Local Definition clear_names:=Eval vm_compute in call_closure 5000 [](Qz942.callees clear_storage).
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

Theorem stable_clear_prefix {F}(en caller:state 64 F)site f args
bs pl rows n bo arr tx log builder msg fence first:
let R:=fun st=>runtime_message_tables st bs pl rows n bo arr tx log builder msg fence first in
mapped en ->R en ->read_indexes en bs tx ->transaction_fields_after_record en tx ->
storage_key_order bs tx ->FLOOKUP(globals en)sk_key=Some(ValWord(block_key_address bs)) ->
(forall spec,List.In spec tx_rows ->linked_transaction_field en tx spec) ->
reached clear_storage en site caller ->calls_here site f args ->storage_clear_summarized_call f=true ->
stable_warm en caller msg.
Proof.
intros R Map Ready Reads Floor Order Key Linked At Call Marker.

set(P:=fun s=>stable_warm en s msg).
assert(Same:forall s t,memory_globals t=memory_globals s ->memaddrs t=memaddrs s ->be t=be s ->P s ->P t).
{ intros s t Data Dom Byte Cov;exact(stable_warm_trans en s t msg Cov (stable_warm_data s t msg (f_equal fst Data)(f_equal snd Data) Dom Byte)). }
assert(Seed:P en)by exact(stable_warm_frame en en msg eq_refl).
assert(MemberMark:List.In storage_mark_row tx_rows)by(right;right;left;reflexivity).
assert(Fit:w2n(block_key_address bs)+52<=dimword 64).
{ pose proof(proj2 Order);pose proof(w2n_lt tx);lia. }
set(Q:=fun s=>R s /\read_indexes s bs tx /\transaction_fields_after_record s tx /\
(forall spec,List.In spec tx_rows ->linked_transaction_field s tx spec) /\
(forall off,off+8<=72 ->gas_cell s tx off=gas_cell en tx off) /\
(forall a,scratchStart<=w2n a ->memory s a=memory en a) /\
(forall a,contained_word msg 176 a ->memory s a=memory en a)).
assert(Transfer:forall s t,memory_globals t=memory_globals s ->memaddrs t=memaddrs s ->be t=be s ->Q s ->Q t).
{ intros s t Data Dom Byte (Tables & Indexes & Ordered & Links & Cells & Scratch & Message);split.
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
intros a Cell;rewrite(f_equal fst Data:memory t=memory s);exact(Message a Cell). }
assert(Mark:clear_site site=true).
{ destruct site;cbn[calls_here]in Call;try contradiction;destruct Call as[-> ->];exact Marker. }
destruct storage_clear_prefix_checked as(Closed & Prefix).
refine(framed_reached_prefix clear_storage en P Same Map clear_site in_clear prefix_leaf prefix_callee
clear_storage en site caller _ _ Closed Prefix (reached_root _ _) Seed At Mark).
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
pose proof(indexed_storage_clear_reached_call_with_message en s p (strlit "htab_set") xs
bs pl rows n bo arr tx log builder msg fence first Map Ready Reads Floor Order Key Linked Visit Here
ltac:(vm_compute;reflexivity))as Init.
destruct(Transfer s z eq_refl eq_refl eq_refl Init)as(Tables & Indexes & Ordered & Links & _).

pose proof Tables as(hp & old & fresh & warm & Ptr & Align & Hi & _ & _ & _ & _ & _ & _ & Ts & _).
destruct(clear_storage_set_operands en z tx (proj1 Map)Entered Ts)as(tab & key & _ & Field & T & K & V).
refine(stable_warm_trans en z t msg (Same s z eq_refl eq_refl eq_refl Live) _).
refine(stable_warm_set z t bs tx msg fence first (message_table_regions bs pl rows n bo arr tx log builder fence first)
storage_mark_row tab key (n2w 1) ret Tables _ (or_introl(conj MemberMark Field))
(path_mapped _ _ _ _ Map Entered) T K V Run).
right;auto.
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
pose proof(indexed_storage_clear_reached_call_with_message en s p (strlit "sk_make") xs
bs pl rows n bo arr tx log builder msg fence first Map Ready Reads Floor Order Key Linked Visit Here
ltac:(vm_compute;reflexivity))as Init.
destruct(Transfer s z eq_refl eq_refl eq_refl Init)as(Tables & Indexes & Ordered & Links & _).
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

exact(stable_warm_trans en z t msg (Same s z eq_refl eq_refl eq_refl Live)
(stable_warm_owned z t bs pl rows n bo arr tx log builder msg fence first hp hp (block_key_address bs) 64
Tables Ptr Stop (N.le_refl _) Buffer (proj2 Order) Domain Byte Writes)).
Qed.
End Qz2dfa.

Module Qz2dfb.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qzd6b Qzdb Qz3 Qz1 Qz46 Qz17 Qz1553 Qzdeb Qzdee Qzd6c Qz5 Qz67b Qz9fd Qzd65 Qz256e Qz6b0 Qz162 Qzd66 Qz889.
Open Scope N_scope.
Local Abbreviation body := (function_body guestFn_get_code).
Import lemmas.
Local Opaque evaluate guest_table.
Theorem stable_warm_delete {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first spec dst ret:
runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->List.In spec tx_rows ->
gas_cell s tx(record_offset spec)=Word dst ->
mapped s ->has_word s(strlit "t")dst ->
evaluate(function_body guestFn_htab_del,s)=(Some(panSem.Return ret),t) ->stable_warm s t msg.
Proof.
intros(hp & old & fresh & warm & Ptr & A & Max & BL & TL & MF & Fst & Limit & Bs & Ts & Block & Tx & Warm & Gr & ND & Bounds) Member Slot M T Run.
destruct(row_binding_member s tx _ _ spec Tx Member)as(pre & target & post & Fresh & ((_ & Dptr) & _)).
rewrite Slot in Dptr;injection Dptr as Addr;subst dst.
set(front:=old++pre);set(tail:=post++warm).
assert(Eq:(old++fresh)++warm=front++target::tail)by(unfold front,tail;rewrite Fresh;repeat rewrite <-app_assoc;reflexivity).
rewrite Eq in Gr,ND.

assert(U:List.In target(front++target::tail))by apply in_elt.
pose proof(runtime_delete_writes s t target hp ret (proj1(proj1 Gr target U))(proj1 M)T Run)as Keep.
destruct(evaluate_invariants _ _ _ _ Run)as(Domain & _ & Byte & _).
refine(conj Domain(conj Byte(conj _ _))).
{ intros i Off;apply Keep;intros(c & k & Hit & [Lo Hi]).
assert(Owner:message_table_regions bs pl rows n bo arr tx log builder fence first fence (w2n first-w2n fence))by(right;auto).
pose proof(proj2(proj1 Gr target U) _ _ c k Owner Hit)as Sep.
unfold segment_apart in Sep;rewrite frame_slot_offset in Lo,Hi by(pose proof(w2n_lt hp);lia);lia. }
intros h H;unfold heap_ptr_at in H;rewrite Ptr in H;injection H as <-.
assert(Stop:heap_ptr_at t hp)
by(unfold heap_ptr_at;rewrite(delete_global_read s t (strlit "heap_ptr")ret ltac:(cbn;auto)(proj1 M) Run);exact Ptr).
exists hp;split;[exact Stop|split;[apply N.le_refl|]].
intros ws Binding Live r InR b len a Seg Cell.
assert(Inside:forall q,List.In q warm ->List.In q(front++tail)).
{ intros q I;unfold tail;repeat rewrite in_app_iff;tauto. }
assert(Placed:forall q,List.In q warm ->List.In q(front++target::tail)).
{ intros q I;exact(proj2(middle_members front tail target q)(or_intror(Inside q I))). }
assert(Same:ws=warm)by(exact(reusable_bound_rows_agree s hp hp msg _ _ _ Binding Warm Live (fun q I=>proj1(proj1 Gr q(Placed q I))))).
subst ws;pose proof(Placed r InR)as R.
assert(Ne:table_address target<>table_address r).
{ intro E;rewrite map_app in ND;cbn[map]in ND;apply(List.NoDup_remove_2 (map table_address front)(map table_address tail)(table_address target)ND);rewrite <-map_app,E;apply in_map;exact(Inside r InR). }

apply Keep;intros(c & k & Hit & [Lo Hi]).
pose proof(proj2 Gr target r U R Ne b len c k Seg Hit)as Sep.
unfold segment_apart in Sep;unfold contained_word in Cell;lia.
Qed.
End Qz2dfb.

Module Qz2dfc.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.

Import Qzd6b Qzdb Qz3 Qz17a7 Qzd57 Qzdd9 Qz17 Qz1174 Qz2ff Qzd63 Qz7e Qz115a Qz17a3 Qzd6c Qz256e Qz2dfb Qz2571 Qz2570 Qz6b0 Qz1175 Qz1173 Qz889.
Open Scope N_scope.

Local Abbreviation clear_storage := (function_body guestFn_destroy_storage).
Local Abbreviation journal_del := (function_body guestFn_jdel).
Local Definition storage_outer_row:=Build_record_table 32 20 24 8.

Theorem stable_jdel {F}(en s t:state 64 F)
bs pl rows n bo arr tx log builder msg fence first ret:
let R:=fun st=>runtime_message_tables st bs pl rows n bo arr tx log builder msg fence first in
mapped en ->R s ->read_indexes s bs tx ->transaction_fields_after_record s tx ->
(forall spec,List.In spec tx_rows ->linked_transaction_field s tx spec) ->
FLOOKUP(globals en)(strlit "ts")=Some(ValWord tx) ->
gas_cell s tx 32=gas_cell en tx 32 ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->
FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)) ->
reached clear_storage en journal_del s ->
evaluate(journal_del,s)=(Some(panSem.Return ret),t) ->
stable_warm s t msg.
Proof.
intros R Map Layout Indexes Floor Links Ts Outer Before After Log Cap Visit Run.
destruct(clear_storage_delete_operands en s tx (proj1 Map)Visit Ts)as(tab & key & _ & Field & Table & Operand).
destruct(runtime_jdel_prepares_table_delete_frame clear_storage en s t bs pl rows n bo arr tx log builder
msg fence first tab key ret Map Layout Before After Log Cap Table Operand Visit Run)
as[Early|(z & last & value & Seen & Eval & Exit & Tables & T & K & Fields & Keep &
hp & stop & Ptr & Stop & Align & Span & Bs & Tx & Domain & Byte & Writes)].
- destruct(evaluate_invariants _ _ _ _ Run)as(Domain & _ & Byte & _).
exact(stable_warm_data s t msg (f_equal fst Early)(f_equal snd Early) Domain Byte).
- assert(Frame:journal_older_frame s z hp log).
{ intros a Low Away;exact(Writes a(or_introl Low)Away). }
assert(Own:message_table_regions bs pl rows n bo arr tx log builder fence first log journal_bytes).
{ left;left;unfold withdrawal_block_regions;right;right;right;left;right;split;reflexivity. }
destruct(old_owned_region_keeps_transaction_fields s z bs pl rows n bo arr tx log builder msg fence first
hp stop log journal_bytes Layout Ptr Stop (proj1 Span)Own After Domain Byte (fun a Low Outside=>Frame a Low ltac:(lia)))as(Old & RowFrame).
assert(Slot:gas_cell z tx 32=Word tab)by(rewrite Fields by lia;now rewrite Outer,Field).
assert(Member:List.In storage_outer_row tx_rows)by(right;right;right;left;reflexivity).

refine(stable_warm_trans s z t msg _ (stable_warm_trans z last t msg _ (stable_warm_frame last t msg Exit))).
+ exact(stable_warm_owned s z bs pl rows n bo arr tx log builder msg fence first hp stop log journal_bytes Layout Ptr Stop (proj1 Span)
Own After Domain Byte (fun a Low Outside=>Frame a Low ltac:(lia))).
+ exact(stable_warm_delete z last bs pl rows n bo arr tx log builder msg fence first storage_outer_row tab value
Tables Member Slot (path_mapped _ _ _ _ Map Seen) T Eval).
Qed.
End Qz2dfc.

Module Qz2dfd.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.

Import Qz2223 Qz2271 Qz221e Qzdb Qz3 Qz1ead Qzd57 Qz17 Qzdfe Qz1179 Qz115a Qz50 Qz51 Qzd6c Qz9ec Qz1eb3 Qz6b7 Qz6b0 Qz1175 Qz1173 Qz889 Qz18f4.
Import Qz2272 Qz2222 Qz2274 Qz2273 Qz2275.
Open Scope N_scope.

Local Abbreviation clear_storage := (function_body guestFn_destroy_storage).
Local Abbreviation journal_del := (function_body guestFn_jdel).

Import Qz256e Qz2570 Qz2dfa Qz2dfc.
Theorem stable_destroy_storage {F}(en t:state 64 F)
bs pl rows n bo arr tx log builder msg fence first ret:
let R:=fun st=>runtime_message_tables st bs pl rows n bo arr tx log builder msg fence first in
mapped en ->R en ->read_indexes en bs tx ->transaction_fields_after_record en tx ->
(forall spec,List.In spec tx_rows ->linked_transaction_field en tx spec) ->
storage_key_order bs tx ->FLOOKUP(globals en)sk_key=Some(ValWord(block_key_address bs)) ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) ->
FLOOKUP(globals en)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)) ->
evaluate(clear_storage,en)=(Some(panSem.Return ret),t) ->
stable_warm en t msg.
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
exact(stable_warm_data en t msg (f_equal fst Early)(f_equal snd Early) Domain Byte).
- destruct(indexed_storage_clear_reached_call_with_message en caller (storage_clear_delete_call)(strlit "jdel")storage_clear_delete_args
bs pl rows n bo arr tx log builder msg fence first Map Ready Reads Floor Order Key Links At
ltac:(split;reflexivity)ltac:(vm_compute;reflexivity))
as(Tables & Indexes & Ordered & Linked & Whole & Scratch & Message).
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

refine(stable_warm_trans en caller t msg _ (stable_warm_trans caller z t msg (stable_warm_frame caller z msg Entry)
(stable_warm_trans z last t msg _ (stable_warm_frame last t msg Exit)))).
+ exact(stable_clear_prefix en caller storage_clear_delete_call (strlit "jdel") storage_clear_delete_args
bs pl rows n bo arr tx log builder msg fence first Map Ready Reads Floor Order Key Links At
ltac:(split;reflexivity) ltac:(vm_compute;reflexivity)).
+ exact(stable_jdel en z last bs pl rows n bo arr tx log builder msg fence first value
Map TablesZ IndexesZ OrderedZ LinkedZ Ts Outer Before After J C Seen Eval).
Qed.
End Qz2dfd.

Module Qz2dfe.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.

Import Qz464 Qz2276 Qz22b1 Qz23fd Qz1a59 Qz2272 Qz3 Qz1e71 Qz1 Qzd57 Qz17 Qzdfe Qz2ff Qz1179 Qz115a Qz50 Qz51 Qz65a Qz1eb5 Qz1eb4 Qzd6c Qz5 Qz67b Qz9ec Qz6b7 Qz6b0 Qz1175 Qz1173 Qz889 Qz18f4.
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


Import Qz256b Qz2572 Qz256e Qz2570 Qz2dfd.
Theorem reserved_address_commit {F}(en t:state 64 F)
bs pl rows n bo arr tx log builder msg fence first ret ca:
let R:=fun st=>runtime_message_tables st bs pl rows n bo arr tx log builder msg fence first in
mapped en ->R en ->read_indexes en bs tx ->transaction_fields_after_record en tx ->
(forall spec,List.In spec tx_rows ->linked_transaction_field en tx spec) ->
storage_key_order bs tx ->FLOOKUP(globals en)sk_key=Some(ValWord(block_key_address bs)) ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) ->
FLOOKUP(globals en)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)) ->
has_word en(strlit "addr")ca ->reserved_address_key en bs tx msg fence first ca ->
evaluate(commit,en)=(Some(panSem.Return ret),t) ->
R t /\read_indexes t bs tx /\transaction_fields_after_record t tx /\
(forall spec,List.In spec tx_rows ->linked_transaction_field t tx spec) /\
preserves_reservations en t bs tx msg fence first /\
stable_warm en t msg.
Proof.
intros R Map Ready Reads Floor Links Order Key Before After Log Cap Addr CK Run.
pose proof(proj1 Map)as Code.
set(P:=fun st=>R st /\read_indexes st bs tx /\transaction_fields_after_record st tx /\
(forall spec,List.In spec tx_rows ->linked_transaction_field st tx spec) /\
preserves_reservations en st bs tx msg fence first /\
stable_warm en st msg).
assert(Same:forall u v,memory_globals v=memory_globals u ->memaddrs v=memaddrs u ->be v=be u ->P u ->P v).
{ intros u v Data Dom Byte (Tables & Indexes & Ordered & Linked & Pass & Warm);split.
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
exact(stable_warm_trans en u v msg Warm (stable_warm_data u v msg (f_equal fst Data)(f_equal snd Data) Dom Byte)). }
assert(Writers:returning_frame_calls commit en P commit_writer).
{ intros f vs body ls rt Check Lookup u v value Visit Eval Inv.
destruct(Same (state_frame u)u eq_refl eq_refl eq_refl Inv)as(Tables & Indexes & Ordered & Linked & Pass & Warm).
pose proof(transfer_table_bindings_at_reached en u commit body (or_introl eq_refl)Code Visit)as Bind.
assert(J:FLOOKUP(globals u)(strlit "journal")=Some(ValWord log))
by(rewrite Bind;[exact Log|cbn[transfer_table_bindings List.map List.In];tauto]).
assert(C:FLOOKUP(globals u)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)))
by(rewrite Bind;[exact Cap|cbn[transfer_table_bindings List.map List.In];tauto]).
unfold commit_writer in Check;apply orb_true_iff in Check as[Write|Destroy].
- apply bool_decide_spec in Write;subst f;unfold lookup_code in Lookup;rewrite(proj1 commit_writer_decls)in Lookup.
destruct(_ && _)%bool in Lookup;[injection Lookup as <- _ _|discriminate Lookup].
destruct(reserved_address_jset en u v bs pl rows n bo arr tx log builder msg fence first value ca
Map Tables Indexes Ordered Linked Before After J C Visit Addr (reserved_address_key_keep en u _ _ _ _ _ _ Pass CK) Eval)
as(New & NewIndexes & NewOrder & NewLinks & Own & KeepMessage).
apply(Same v (state_frame v)eq_refl eq_refl eq_refl).
split;[exact New|split;[exact NewIndexes|split;[exact NewOrder|split;[exact NewLinks|]]]].
split.
{ intros X H;exact(Own X(Pass X H)). }
exact(stable_warm_trans en u v msg Warm KeepMessage).
- apply bool_decide_spec in Destroy;subst f;unfold lookup_code in Lookup;rewrite(proj2 commit_writer_decls)in Lookup.
destruct(_ && _)%bool in Lookup;[injection Lookup as <- _ _|discriminate Lookup].
assert(K:FLOOKUP(globals u)sk_key=Some(ValWord(block_key_address bs)))
by(rewrite Bind;[exact Key|cbn[sk_key transfer_table_bindings List.map List.In];tauto]).
destruct(returning_indexed_storage_clear_with_message u v bs pl rows n bo arr tx log builder msg fence first value
(path_mapped _ _ _ _ Map Visit)Tables Indexes Ordered Linked Order K Before After J C Eval)
as(New & NewIndexes & NewOrder & NewLinks & Keep & KeepMessage).
apply(Same v (state_frame v)eq_refl eq_refl eq_refl).
split;[exact New|split;[exact NewIndexes|split;[exact NewOrder|split;[exact NewLinks|]]]].
split.
{ intros X H;exact(proj1(proj2(covered_destroy_storage u v bs pl rows n bo arr tx log builder msg fence first value
(path_mapped _ _ _ _ Map Visit)Tables Indexes Ordered Linked Order K Before After J C Eval)X(Pass X H))). }
exact(stable_warm_trans en u v msg Warm (stable_destroy_storage u v bs pl rows n bo arr tx log builder msg fence first value
(path_mapped _ _ _ _ Map Visit)Tables Indexes Ordered Linked Order K Before After J C Eval)). }
exact(returning_indexed_commit_frame en t ret P Code Same Writers Run (conj Ready(conj Reads(conj Floor(conj Links(conj (fun _ H=>H)(stable_warm_frame en en msg eq_refl))))))).
Qed.
End Qz2dfe.

Module Qz2dff.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.

Import Qz464 Qz2276 Qz2277 Qz221e Qzdb Qz3 Qz1eaf Qz1 Qzd57 Qz17 Qzdfe Qz2ff Qz1179 Qz7e Qz115a Qz50 Qz51 Qz65a Qz1eb5 Qz1eb4 Qzd6c Qz1705 Qz5 Qz9fd Qz9ec Qz6b7 Qz6b0 Qz162 Qz1175 Qz1173 Qz889 Qz18f4.
Import Qz2272 Qz2222 Qz2274 Qz2273 Qz2275.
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


Import Qz256e Qz2571 Qz2dfd.
Theorem stable_modify_commit {F}(en t:state 64 F)
bs pl rows n bo arr tx log builder msg fence first ret:
let R:=fun st=>runtime_message_tables st bs pl rows n bo arr tx log builder msg fence first in
mapped en ->R en ->read_indexes en bs tx ->transaction_fields_after_record en tx ->
(forall spec,List.In spec tx_rows ->linked_transaction_field en tx spec) ->
storage_key_order bs tx ->FLOOKUP(globals en)sk_key=Some(ValWord(block_key_address bs)) ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) ->
FLOOKUP(globals en)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)) ->
(forall before z hp row key,reached commit en jset before ->has_word before(strlit "key")key ->
reached jset before (function_body guestFn_htab_set)z ->
heap_ptr_at z hp ->gas_cell z tx 16=Word(table_address row) ->reusable_instance_ready z hp row ->
has_word z(strlit "key")key ->table_bytes row=20 ->w2n tx+72<=w2n(table_address row) ->runtime_set_key z hp row key) ->
evaluate(commit,en)=(Some(panSem.Return ret),t) ->
stable_warm en t msg.
Proof.
intros R Map Ready Reads Floor Links Order Key Before After Log Cap Supported Run.
pose proof(proj1 Map)as Code.
set(P:=fun st=>R st /\read_indexes st bs tx /\transaction_fields_after_record st tx /\
(forall spec,List.In spec tx_rows ->linked_transaction_field st tx spec) /\
stable_warm en st msg).
assert(Same:forall u v,memory_globals v=memory_globals u ->memaddrs v=memaddrs u ->be v=be u ->P u ->P v).
{ intros u v Data Dom Byte (Tables & Indexes & Ordered & Linked & Cov).
refine(conj (runtime_message_tables_same_data u v bs pl rows n bo arr tx log builder msg fence first Data Dom Byte Tables)
(conj (read_indexes_data u v bs tx Indexes(f_equal snd Data)Dom Byte(f_equal fst Data))
(conj _ (conj _ (stable_warm_trans en u v msg Cov (stable_warm_data u v msg (f_equal fst Data)(f_equal snd Data) Dom Byte)))))).
- apply(transaction_field_floor_frame u v tx Ordered);intros spec _.
exact(f_equal(fun m=>m(tx+n2w(record_offset spec))%w)(f_equal fst Data)).
- intros spec Member;exact(linked_transaction_field_data u v tx spec Data Dom Byte(Linked spec Member)). }
assert(Writers:returning_frame_calls commit en P commit_writer).
{ intros f vs body ls rt Check Lookup u v value Visit Eval Inv.
destruct(Same (state_frame u)u eq_refl eq_refl eq_refl Inv)as(Tables & Indexes & Ordered & Linked & Cov).
pose proof(transfer_table_bindings_at_reached en u commit body (or_introl eq_refl)Code Visit)as Bind.
assert(J:FLOOKUP(globals u)(strlit "journal")=Some(ValWord log))
by(rewrite Bind;[exact Log|cbn[transfer_table_bindings List.map List.In];tauto]).
assert(C:FLOOKUP(globals u)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)))
by(rewrite Bind;[exact Cap|cbn[transfer_table_bindings List.map List.In];tauto]).
unfold commit_writer in Check;apply orb_true_iff in Check as[Write|Destroy].
- apply bool_decide_spec in Write;subst f;unfold lookup_code in Lookup;rewrite(proj1 commit_writer_decls)in Lookup.
destruct(_ && _)%bool in Lookup;[injection Lookup as <- _ _|discriminate Lookup].
destruct(returning_indexed_commit_jset_keeps_fields_and_message en u v bs pl rows n bo arr tx log builder msg fence first value
Map Tables Indexes Ordered Linked Before After J C Visit (fun z hp row key=>Supported u z hp row key Visit)Eval)
as(New & NewIndexes & NewOrder & NewLinks & KeepMessage).
apply(Same v (state_frame v)eq_refl eq_refl eq_refl).
refine(conj New(conj NewIndexes(conj NewOrder(conj NewLinks (stable_warm_trans en u v msg Cov _))))).

exact(stable_commit_jset en u v bs pl rows n bo arr tx log builder msg fence first value
Map Tables Indexes Ordered Linked Before After J C Visit (fun z hp row key=>Supported u z hp row key Visit)Eval).
- apply bool_decide_spec in Destroy;subst f;unfold lookup_code in Lookup;rewrite(proj2 commit_writer_decls)in Lookup.
destruct(_ && _)%bool in Lookup;[injection Lookup as <- _ _|discriminate Lookup].
assert(K:FLOOKUP(globals u)sk_key=Some(ValWord(block_key_address bs)))
by(rewrite Bind;[exact Key|cbn[sk_key transfer_table_bindings List.map List.In];tauto]).
destruct(returning_indexed_storage_clear_with_message u v bs pl rows n bo arr tx log builder msg fence first value
(path_mapped _ _ _ _ Map Visit)Tables Indexes Ordered Linked Order K Before After J C Eval)
as(New & NewIndexes & NewOrder & NewLinks & Keep & KeepMessage).
apply(Same v (state_frame v)eq_refl eq_refl eq_refl).
refine(conj New(conj NewIndexes(conj NewOrder(conj NewLinks (stable_warm_trans en u v msg Cov _))))).
exact(stable_destroy_storage u v bs pl rows n bo arr tx log builder msg fence first value
(path_mapped _ _ _ _ Map Visit)Tables Indexes Ordered Linked Order K Before After J C Eval). }
destruct(returning_indexed_commit_frame en t ret P Code Same Writers Run
(conj Ready(conj Reads(conj Floor(conj Links (stable_warm_data en en msg eq_refl eq_refl eq_refl eq_refl))))))
as(_ & _ & _ & _ & Cov);exact Cov.
Qed.
End Qz2dff.
