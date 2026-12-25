From Candidate Require Import ProofBatch0000 ProofBatch0021 ProofBatch0053 ProofBatch0010 ProofBatch0007 ProofBatch0004 ProofBatch0002 ProofBatch0006 ProofBatch0030 ProofBatch0027 ProofBatch0040 ProofBatch0001 ProofBatch0011 ProofBatch0003 ProofBatch0022 ProofBatch0005 ProofBatch0013 ProofBatch0039 ProofBatch0038 ProofBatch0037 ProofBatch0008 ProofBatch0014 ProofBatch0028 ProofBatch0044 ProofBatch0043 ProofBatch0012 ProofBatch0009 ProofBatch0024 ProofBatch0023 ProofBatch0025 ProofBatch0029 ProofBatch0036 ProofBatch0032 ProofBatch0041 ProofBatch0042 ProofBatch0034 ProofBatch0031 ProofBatch0035 ProofBatch0048 ProofBatch0052 ProofBatch0045 ProofBatch0050 ProofBatch0051 ProofBatch0049 ProofBatch0016 ProofBatch0026.
From Galette Require Base Classical.
From Galette.HOL.src.n_bit Require words alignment.
From Galette.HOL.src.finite_maps Require finite_map alist.
From Galette.HOL.src.string Require string.
From Galette.HOL.src.list.src.list Require extra.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.cakeml.pancake Require panLang.
From Galette.cakeml.pancake.semantics Require panSem panProps.
From InitE.Guest Require Ast.
From InitE.InitE Require SourceSemantics Parameters.
From Galette.HOL.src.n_bit.words Require lemmas.
From Galette.cakeml.compiler.encoders.asm Require asm.
From Galette.HOL.src.list.src Require list.
From Galette.HOL.src.coretypes Require option.
From Galette.cakeml.semantics.ffi Require ffi.

Module Qzd80.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import extra.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import Qz3 Qz5 Qz1 Qz2b7 Qzd7a Qzd7b Qz14a Qz18 Qze0 Qz81 Qz54 Qzd7f Qzde Qz8c Qz3de Qz1e Qz2ac Qz378 Qz6f5 Qz23 Qz170.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Definition access_publication_mark(p:prog 64):=match p with
|Seq(Store a _) _ =>match fixed_offset(strlit "e")a with Some n=> n=?168 |None=>false end|_=>false end.
Example frame_new_publication_path:
prefix_target access_publication_mark [strlit "msg"](function_body guestFn_frame_new)=Some after_table_store.
Proof. vm_compute;reflexivity. Qed.
Lemma publication_child_word {F}(s t:state 64 F)ret:
evaluate(after_table_store,s)=(Some(panSem.Return ret),t) ->
exists child,has_word s(strlit "e")child /\ret=ValWord child.
Proof.
intro Run;destruct(return_after_store _ _ _ _ _ _ Run)as(u & Put & _).
change(evaluate(Store(destination_slot 168)(panLang.Load One(source_slot 152)),s)=(None,u))in Put.
rewrite evaluate_eqn in Put;cbn [evaluate_body]in Put.
unfold destination_slot,Qz1.increment in Put;cbn [eval extra.OPT_MMAP]in Put.
destruct(FLOOKUP(locals s)(strlit "e"))as[[[child]| | ]|]eqn:E;try discriminate Put.
exists child;split;[exact E|exact(returns_binding_sound (strlit "e") after_table_store eq_refl s t child ret E Run)].
Qed.

Local Transparent guest_table.
Theorem installed_frame_new_snapshots input ctxt s0 k s t msg ret:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->
let start:=set_clock k s0 in
reached Qz1e.entry_call start(function_body guestFn_frame_new)s ->
has_word s(strlit "msg")msg ->evaluate(function_body guestFn_frame_new,s)=(Some(panSem.Return ret),t) ->
exists u child,reached Qz1e.entry_call start after_table_store u /\ret=ValWord child /\
has_word u(strlit "e")child /\has_word u(strlit "msg")msg /\
(forall a,outside_snapshot child a ->memory t a=memory u a) /\
((forall i,i=152 \/i=160 ->outside_snapshot child(msg+n2w i)%w /\
outside_snapshot child(load_table(memory u)msg i+n2w 24)%w) ->
(forall frame:heap_assertion,(forall a,cells frame a ->outside_snapshot child a) ->holds frame(memory u) ->holds frame(memory t)) /\
copied_access_handles u msg t child /\saved_table t child 168 264 /\ saved_table t child 176 272).
Proof.
intros D start Site Msg Whole.
destruct(checked_prefix_path _ _ _ _ frame_new_publication_path _ _ _ _ _ Site Whole)
as(u & last & Path & At & Slots & Run).
destruct(publication_child_word u last ret Run)as(e & E & Ret).
assert(Mu:has_word u(strlit "msg")msg)by(unfold has_word;rewrite(Slots _ (or_introl eq_refl));exact Msg).
exists u,e;split;[exact At|split;[exact Ret|split;[exact E|split;[exact Mu|]]]].
assert(Code:code s0=guest_table) by exact(evaluate_decls_functions _ guestAst s0 D).
assert(Map:mapped start)by(split;[exact Code|exact(declaration_domain guestAst _ s0 D)]).
pose proof(installed_frame_words input ctxt s0 k _ _ u (strlit "evm_empty") D At (or_introl eq_refl))as Empty.
destruct(caller_path_exit_frame _ _ _ _ _ Path _ _ Run)as(z & End & Same);rewrite Whole in End;injection End as <-.
assert(Mem:memory t=memory last)by exact(f_equal (@memory 64 _) Same).
assert(Dom:memaddrs t=memaddrs last)by exact(f_equal (@memaddrs 64 _) Same).
split;[rewrite Mem;exact(snapshot_suffix_footprint u last e msg ret (path_mapped _ _ _ _ Map At) Empty E Mu Run)|].
intro Sep.
destruct(constructor_snapshot_tables u last e msg ret (path_mapped _ _ _ _ Map At) Empty E Mu Sep Run)as(Frame & Handles & A & B).
split;[rewrite Mem;exact Frame|split;[unfold copied_access_handles in *;rewrite Mem;exact Handles|split;apply(transfer_saved_table last t);assumption]].
Qed.

Import Parameters.
Import Qz4a Qz63 Qze1 Qz2c3 Qzd4.
Lemma outside_child_record e a:w2n e+280<=dimword 64 ->
(w2n a<w2n e \/w2n e+280<=w2n a) ->outside_snapshot e a.
Proof.
intros Room Sep off I Eq;subst a.
assert(Small:off<280)by(cbn in I;intuition lia).
rewrite(frame_slot_offset e off ltac:(lia))in Sep;lia.
Qed.

Theorem older_message_snapshots input ctxt s0 k s t msg ret hp fp sp:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->
let start:=set_clock k s0 in reached Qz1e.entry_call start(function_body guestFn_frame_new)s ->
has_word s(strlit "msg")msg ->arena_pointers s hp fp sp ->ordered_arenas hp fp sp ->
w2n sp<=w2n msg ->w2n msg+176<=dimword 64 ->
evaluate(function_body guestFn_frame_new,s)=(Some(panSem.Return ret),t) ->
w2n(load_table(memory s)msg 120)+63<dimword 64 ->
(forall i,i=152 \/i=160 ->w2n(load_table(memory s)msg i)+32<=scratchStart) ->
exists child,ret=ValWord child /\copied_access_handles s msg t child /\saved_table t child 168 264 /\saved_table t child 176 272.
Proof.
intros D start At Msg (_ & Fp & Sp) (_ & _ & Floor & Order & Upper & _) Older Room Run FitCode Tables.
destruct(installed_frame_new_snapshots input ctxt s0 k s t msg ret D At Msg Run)
as(u & e & Site & R & _ & _ & Suffix & Publish).
assert(C:code start=guest_table)by exact(evaluate_decls_functions _ guestAst s0 D).
assert(Cs:code s=guest_table)by exact(path_code _ _ C _ _ At).
destruct(frame_new_record s t fp sp ret Cs Fp Sp Floor Order Upper Run)
as(child & R' & (Low & Fit & _) & Gap);rewrite R in R';injection R' as <-.
exists e;split;[exact R|].
assert(Map:mapped start)by(split;[exact C|exact(declaration_domain guestAst _ s0 D)]).
pose proof(installed_frame_words input ctxt s0 k _ _ s (strlit "evm_empty") D At (or_introl eq_refl))as Empty.
pose proof(frame_new_payload_memory s t msg fp sp _ _ _ ret (path_mapped _ _ _ _ Map At) Empty Msg Fp Sp Order Older Room
(load_cell_word s msg 120) FitCode (load_cell_word s msg 40)(load_cell_word s msg 48) Run)as Preserved.
assert(Size:scratchEnd<=dimword 64)by(vm_compute;discriminate || reflexivity).
assert(MsgAbove:forall i,i<=160 ->w2n e+280<=w2n(msg+n2w i)%w)by(intros i I;rewrite frame_slot_offset by lia;lia).
assert(Stable:forall i,i<=160 ->load_table(memory u)msg i=load_table(memory s)msg i).
{ intros i I;unfold load_table;rewrite <-(Suffix _ (outside_child_record e (msg+n2w i)%w ltac:(lia) (or_intror (MsgAbove i I)))).
rewrite Preserved by(rewrite frame_slot_offset by lia;lia);reflexivity. }
assert(Sep:forall i,i=152 \/i=160 ->outside_snapshot e(msg+n2w i)%w /\outside_snapshot e(load_table(memory u)msg i+n2w 24)%w).
{ intros i I;assert(i<=160)by lia;split;apply outside_child_record;try lia.
- right;apply MsgAbove;lia.
- rewrite Stable by lia;pose proof(Tables i I)as T;left;rewrite frame_slot_offset by
(unfold scratchStart in T;change(dimword 64)with 18446744073709551616;lia);lia. }
destruct(Publish Sep)as(_ & Handles & Pair);split;[unfold copied_access_handles in *;destruct Handles as(A & B);rewrite Stable in A,B by lia;auto|exact Pair].
Qed.
End Qzd80.

Module Qzd81.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import extra.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import Qz3 Qz5 Qz1 Qz2b7 Qzd7a Qzd7b Qz14a Qz18 Qze0 Qz81 Qz54 Qzd7f Qzde Qz8c Qz3de Qz1e Qz2ac Qz378 Qz6f5 Qz23 Qz170.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Import alignment.
Import lemmas.
Import Parameters.
Import Qzd80 Qz2c4 Qz2c0 Qzf2 Qzd4 Qza1 Qz67 Qz4d Qz4e Qz2b6 Qz1bf Qz4a Qzde Qzdd Qz63 Qz51 Qzd1 Qz50 Qzef Qz68 Qz2c3 Qz40.
Theorem continuation_record_writes {F} (s t:state 64 F) child parent kind msg ret :
code s=guest_table -> child_arena s child -> continuation_word s ->
has_word s (strlit "parent") parent -> has_word s (strlit "child") child ->
has_word s (strlit "kind") kind -> has_word s (strlit "msg") msg ->
evaluate(frame_open_tail,s)=(Some(panSem.Return ret),t) ->
exists rec,FLOOKUP (globals t) (strlit "cur_cont")=Some(ValWord rec) /\ w2n rec+104<=w2n child /\
(forall a,w2n a<w2n rec \/ w2n rec+104<=w2n a -> memory t a=memory s a).
Proof.
intros C (fp & sp & Fp & Sp & Order & Below) Prev P Ch K M E.
destruct (returned_bind_state _ _ _ _ _ _ _ _ E) as (vs & pc & ls & sh & rec & u & z & Args & L & Alloc & Tail & ->).
injection Args as <-.
unfold lookup_code in L;rewrite C,scratch_lookup_sized in L;destruct (_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
pose proof (evaluate_code_invariant _ _ _ _ Alloc) as Cu.
apply (scratch_sized_return (n2w 104) _ _ _) in Alloc;[|exact C|reflexivity].
destruct Alloc as (p & lo & Hi & Low & _ & Room & -> & Mem & Gl).
change (FLOOKUP (globals s) (strlit "scratch_ptr")=Some(ValWord p)) in Hi;rewrite Sp in Hi;injection Hi as <-.
change (FLOOKUP (globals s) (strlit "frame_mem_ptr")=Some(ValWord lo)) in Low;rewrite Fp in Low;injection Low as <-.
specialize (Room Order);set (rec:=scratch_base (n2w 104) sp) in *.
change (w2n rec+104<=w2n sp) in Room.
assert (Al:aligned 3 rec=true) by (unfold rec,scratch_base;change (n2w 0-n2w 8:word 64)%w with ((UINT_MAXw:word 64)<<3)%w;rewrite <-align_bitwise_and;apply aligned_align).
lazymatch type of Tail with evaluate(_,?st)=_=>set (v:=st) in Tail end.
assert (R:has_word v (strlit "rec") rec) by (unfold v,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct (call_then_return _ _ _ _ _ _ Tail) as (vs & pc & ls & sh & rv & w & Args & L & Zero & Finish).
cbn [extra.OPT_MMAP eval] in Args;rewrite R in Args;injection Args as <-.
destruct (clear_word_call v w 104 rec _ _ _ _ ltac:(vm_compute;reflexivity) eq_refl (eq_trans Cu C) L Al ltac:(pose proof (w2n_lt sp);lia) Zero) as (Gw & Clean).
lazymatch type of Finish with evaluate(_,?st)=_=>set (entry:=st) in Finish end.
destruct Prev as (prev & Prev).
assert (Now:FLOOKUP (globals entry) (strlit "cur_cont")=Some(ValWord prev)).
{ change (FLOOKUP (globals w) (strlit "cur_cont")=Some(ValWord prev));rewrite Gw;change (FLOOKUP (globals u) (strlit "cur_cont")=Some(ValWord prev));rewrite Gl,FLOOKUP_UPDATE;exact Prev. }
destruct (install_continuation_footprint entry z rec parent prev child kind msg ret) as (_ & _ & Cur & _ & Other);try exact Now;try exact Finish;
try solve [unfold entry,v,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;assumption || reflexivity].
exists rec;split;[exact Cur|split;[lia|intros a Above]].
change (memory z a=memory s a);rewrite Other.
- change (memory w a=memory s a);rewrite Clean by (destruct Above;[left|right];lia);exact (f_equal (fun m=>m a) Mem).
- intros off Off Eq;subst a;assert (off<=40) by (cbn in Off;intuition lia).
rewrite frame_slot_offset in Above by (pose proof (w2n_lt sp);lia);lia.
Qed.

Lemma record_frames_snapshot {F}(s t:state 64 F)(e rec tab:word 64) field saved:
w2n e+280<=dimword 64 ->w2n rec+104<=w2n e ->scratchStart<=w2n rec ->
field<280 ->saved<280 ->w2n tab+32<=scratchStart ->
load_table(memory s)e field=tab ->saved_table s e field saved ->memaddrs t=memaddrs s ->
(forall a,w2n a<w2n rec \/w2n rec+104<=w2n a ->memory t a=memory s a) ->
load_table(memory t)e field=tab /\ saved_table t e field saved.
Proof.
intros Room Gap Floor Fld Saved Low Handle (ptr & n & current & P & N & Count & Dom & Le) Domain Keep.
assert(Ptr:ptr=tab)by(unfold load_table in Handle;unfold gas_cell in P;rewrite P in Handle;exact Handle);subst ptr.
assert(H:forall i,i<280 ->gas_cell t e i=gas_cell s e i).
{ intros i I;unfold gas_cell;apply Keep;right;rewrite frame_slot_offset by lia;lia. }
assert(C:gas_cell t tab 24=gas_cell s tab 24).
{ unfold gas_cell;apply Keep;left;rewrite frame_slot_offset by
(unfold scratchStart in Low;change(dimword 64)with 18446744073709551616;lia);lia. }
split;[unfold load_table;change(theWord(gas_cell t e field)=tab);rewrite H,P by exact Fld;reflexivity|].
exists tab,n,current;rewrite !H,C,Domain by assumption;auto.
Qed.

Import Qz61d Qz2c2 Qze1 Qz60f Qzd0 Qz5fa Qzd4 Qz76 Qz3de Qzf2.
Local Transparent guest_table.
Theorem older_opened_snapshots input ctxt s0 k s t msg kind ret hp fp sp:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->
let start:=set_clock k s0 in reached Qz1e.entry_call start(function_body guestFn_frame_open)s ->
has_word s(strlit "kind")kind ->has_word s(strlit "msg")msg ->arena_pointers s hp fp sp ->ordered_arenas hp fp sp ->
w2n sp<=w2n msg ->w2n msg+176<=dimword 64 ->w2n(load_table(memory s)msg 120)+63<dimword 64 ->
(forall i,i=152 \/i=160 ->w2n(load_table(memory s)msg i)+32<=scratchStart) ->
evaluate(function_body guestFn_frame_open,s)=(Some(panSem.Return ret),t) ->
exists child,ret=ValWord child /\FLOOKUP(globals t)(strlit "ev")=Some(ValWord child) /\
copied_access_handles s msg t child /\saved_table t child 168 264 /\saved_table t child 176 272.
Proof.
intros D start Site Kind Msg Pointers Ordered Older Room Len Tabs Run.
assert(C:code start=guest_table)by exact(evaluate_decls_functions _ guestAst s0 D).
assert(Map:mapped start)by(split;[exact C|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ Map Site)as Ms.
destruct(installed_frame_words input ctxt s0 k _ _ _ (strlit "ev") D Site ltac:(cbn;auto))as(parent & Ev).
assert(Prev:continuation_word s)by exact(installed_frame_words input ctxt s0 k _ _ _ (strlit "cur_cont") D Site ltac:(cbn;auto)).
destruct(frame_open_link s t parent kind msg ret Ev Prev Kind Msg Run)as(active & record & prev & Ret & Global & _).
destruct(returned_decl _ _ _ _ _ _ _ Run)as(pv & last & Read & Body & ->).
change(FLOOKUP(globals s)(strlit "ev")=Some pv)in Read;rewrite Ev in Read;injection Read as <-.
assert(Tick:=returning_binding_consumes_clock _ _ _ _ _ _ _ _ Body).
destruct(returned_bind_state _ _ _ _ _ _ _ _ Body)as(vs & pc & ls & sh & val & u & z & Args & Look & New & Tail & ->).
assert(Arg:vs=[ValWord msg])by(cbn [extra.OPT_MMAP eval set_var set_locals locals]in Args;rewrite FLOOKUP_UPDATE in Args;cbn in Args;rewrite Msg in Args;injection Args as <-;reflexivity).
subst vs.
assert(NewSite:reached Qz1e.entry_call start pc(set_locals ls(dec_clock(set_var(strlit "parent")(ValWord parent)s)))).
{ eapply reached_child;[eapply reached_child;[exact Site|eapply dec_run;[exact Ev|reflexivity]]|].
eapply bound_run;exists [ValWord msg];split;[exact Args|split;[exact Look|cbn [set_var set_locals clock]in *;lia]]. }
assert(Fn:FLOOKUP guest_table(strlit "frame_new")=Some([(strlit "msg",One)],(function_body guestFn_frame_new,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;cbn [set_var set_locals code]in Look;rewrite(proj1 Ms),Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of New with evaluate(_,?a)=_=>set(entry:=a)in New end.
destruct(older_message_snapshots input ctxt s0 k entry u msg val hp fp sp D NewSite eq_refl Pointers Ordered Older Room New Len Tabs)
as(e & -> & Handles & A & B).
destruct(frame_new_cells_and_order entry u _ Ms New)as(e' & [= <-] & Arena & Cells).
lazymatch type of Tail with evaluate(_,?a)=_=>set(v:=a)in Tail end.
assert(Ch:has_word v(strlit "child")e)by(unfold v,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(RetE:=returns_binding_sound _ _ checked_open_return v z e ret Ch Tail).
rewrite RetE in Ret;injection Ret as <-.
assert(Cv:code v=guest_table)by exact(eq_trans(evaluate_code_invariant _ _ _ _ New)(proj1 Ms)).
assert(Av:guest_arenas v)by exact(frame_new_keeps_arenas entry u _ Ms (ex_intro _ hp(ex_intro _ fp(ex_intro _ sp(conj Pointers Ordered)))) New Logic.I).
assert(Pv:continuation_word v)by exact(continuation_word_preserved _ entry u _ Prev New).
assert(P:has_word v(strlit "parent")parent /\has_word v(strlit "kind")kind /\has_word v(strlit "msg")msg)
by(unfold v,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto).
destruct P as(P & K & M).
destruct(continuation_record_writes v z e parent kind msg ret Cv Arena Pv P Ch K M Tail)as(rec & Cur & Gap & Keep).
destruct(frame_open_tail_record_floor v z e parent kind msg ret Cv Av Arena Pv P Ch K M Tail)as(rec' & Cur' & Floor);rewrite Cur in Cur';injection Cur' as <-.
destruct Handles as(Addr & Stor).
change(load_table(memory v)e 168=load_table(memory s)msg 152)in Addr.
change(load_table(memory v)e 176=load_table(memory s)msg 160)in Stor.
assert(Dom:memaddrs z=memaddrs v)by exact(proj1(evaluate_invariants _ _ _ _ Tail)).
destruct(record_frames_snapshot v z e rec _ 168 264 (proj1 Cells) Gap Floor ltac:(lia) ltac:(lia) (Tabs _ (or_introl eq_refl)) Addr A Dom Keep)as(Addr' & A').
destruct(record_frames_snapshot v z e rec _ 176 272 (proj1 Cells) Gap Floor ltac:(lia) ltac:(lia) (Tabs _ (or_intror eq_refl)) Stor B Dom Keep)as(Stor' & B').
exists e;exact(conj RetE(conj Global(conj(conj Addr' Stor')(conj A' B')))).
Qed.

Import Qz55 Qzc Qz10.
End Qzd81.

Module Qzd82.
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
Import Qz8c8 Qz6f5 Qz861 Qz862 Qz863 Qz6f1.
Definition prepared_delete(m:repair_memory)tab leaf:=
let nodes:=load_table m tab 40 in let pos:=theWord(m(node_field_word nodes leaf(n2w 16))) in
let last:=(load_table m tab 24-n2w 1)%w in put_link(shuffled_from_input m tab nodes pos last)(tab+n2w 24)%w last.
Lemma prepared_count m tab leaf:
load_table(prepared_delete m tab leaf)tab 24=(load_table m tab 24-n2w 1)%w.
Proof. unfold prepared_delete,load_table;rewrite put_at;reflexivity. Qed.


Lemma free_preserves_count m tab nodes leaf:
(tab+n2w 24)%w<>node_field_word nodes leaf(n2w 0) ->load_table(free_leaf_memory m tab nodes leaf)tab 24=load_table m tab 24.
Proof. intro Away;unfold load_table,free_leaf_memory;rewrite put_away by frame_offsets;rewrite put_away by exact Away;reflexivity. Qed.


Lemma positive_word_predecessor(w:word 64):0<w2n w ->w2n(w-n2w 1)%w<w2n w.
Proof. intro H;rewrite word_sub_w2n by(apply WORD_LS;change(1<=w2n w);lia);change(w2n w-1<w2n w);lia. Qed.
End Qzd82.

Module Qzd83.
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
Import Qz6f4 Qz505.
Lemma bounded_relink_count m tab nodes parent grand sibling cap:
nodes_separate tab nodes cap ->w2n parent<=cap ->w2n grand<=cap ->w2n sibling<=cap ->
load_table(relink_memory m tab nodes parent grand sibling)tab 24=load_table m tab 24.
Proof.
intros Sep P G S.
assert(Apart:forall i off,w2n i<=cap ->w2n off<32 ->(tab+n2w 24)%w<>node_field_word nodes i off).
{ intros i off B O;exact(header_outside_nodes tab nodes cap i off 24 Sep B O ltac:(reflexivity)). }
unfold load_table,relink_memory;rewrite put_away by frame_offsets;rewrite put_away by(apply Apart;[exact P|reflexivity]).
rewrite put_away;[rewrite put_away by(apply Apart;[exact S|reflexivity]);reflexivity|].
unfold relink_address;destruct(bool_decide(grand=n2w 0));[frame_offsets|destruct(bool_decide _);apply Apart;[exact G|reflexivity|exact G|reflexivity]].
Qed.
Definition bounded_delete_links m nodes leaf cap:=
let p:=lookup_word m nodes leaf 0 in let g:=lookup_word m nodes p 0 in
let l:=lookup_word m nodes p 8 in
let sib:=if bool_decide(l=leaf) then lookup_word m nodes p 16 else l in
w2n p<=cap /\w2n g<=cap /\w2n sib<=cap.
Theorem bounded_public_delete_count m tab leaf cap:
let nodes:=load_table m tab 40 in let ready:=prepared_delete m tab leaf in
nodes_separate tab nodes cap ->w2n leaf<=cap ->
(leaf<>load_table ready tab 56 ->bounded_delete_links ready nodes leaf cap) ->
load_table(selected_delete m tab leaf)tab 24=(load_table m tab 24-n2w 1)%w.
Proof.
intros nodes ready Sep B Path.
assert(A:(tab+n2w 24)%w<>node_field_word nodes leaf(n2w 0)) by
(apply(header_outside_nodes tab nodes cap leaf(n2w 0)24 Sep B);reflexivity).
change(load_table(after_delete_links ready tab nodes leaf)tab 24=(load_table m tab 24-n2w 1)%w).
unfold after_delete_links;destruct(bool_decide(leaf=load_table ready tab 56)) eqn:R.
- rewrite free_preserves_count by exact A;unfold load_table at 1;rewrite put_away by frame_offsets;apply prepared_count.
- assert(D:leaf<>load_table ready tab 56) by(intro Eq;assert(bool_decide(leaf=load_table ready tab 56)=true) by(apply bool_decide_spec;exact Eq);congruence).
destruct(Path D) as(P & G & S);unfold after_nonroot_repair;rewrite free_preserves_count by exact A.
rewrite(bounded_relink_count _ _ _ _ _ _ cap Sep P G S);apply prepared_count.
Qed.
End Qzd83.

Module Qzd84.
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
Import Qz6f4 Qz505.
Import Qz521 Qz159 Qzd83.
Lemma range_nodes_separated tab nodes order cap:
array_ranges tab nodes order cap ->nodes_separate tab nodes cap.
Proof. intros(A & B & C);unfold nodes_separate;pose proof(w2n_lt order);split;[lia|split;[lia|auto]]. Qed.
Lemma prepared_field_view m tab leaf cap i off:
let nodes:=load_table m tab 40 in let order:=load_table m tab 48 in
let pos:=lookup_word m nodes leaf 16 in let last:=(load_table m tab 24-n2w 1)%w in
let moved:=theWord(m(order_slot order last)) in
array_ranges tab nodes order cap ->w2n pos<=cap ->w2n moved<=cap ->w2n i<=cap ->off<32 ->
lookup_word(prepared_delete m tab leaf)nodes i off=lookup_word m nodes i off \/
(off=16 /\lookup_word(prepared_delete m tab leaf)nodes i off=pos).
Proof.
intros nodes order pos last moved R P M I O.
assert(Of:w2n(n2w off:word 64)=off) by(rewrite w2n_n2w,N.mod_small;[reflexivity|change(dimword 64) with 18446744073709551616;lia]).
pose proof(header_outside_nodes tab nodes cap i(n2w off)24 (range_nodes_separated _ _ _ _ R) I ltac:(lia) ltac:(lia)) as Away.
destruct(compacted_node_separate _ _ _ _ _ _ _ _ R I M P O) as(Order & Lane).
unfold prepared_delete;fold nodes last;change(theWord(m(node_field_word nodes leaf(n2w 16)))) with pos.
unfold lookup_word;rewrite put_away by congruence.
unfold shuffled_from_input;fold order moved;unfold shuffled_memory;destruct(bool_decide(pos=last));[auto|].
destruct(classical_dec(node_field_word nodes i(n2w off)=node_field_word nodes moved(n2w 16))) as[Eq|Ne].
- right;assert(H:off=16) by(destruct(N.eq_dec off 16);[auto|exfalso;exact(Lane n Eq)]);split;[exact H|rewrite Eq,put_at;reflexivity].
- rewrite put_away by exact Ne;rewrite put_away by exact Order;auto.
Qed.
Theorem prepared_path_bounds m tab leaf cap:
let nodes:=load_table m tab 40 in let order:=load_table m tab 48 in
let pos:=lookup_word m nodes leaf 16 in let last:=(load_table m tab 24-n2w 1)%w in
array_ranges tab nodes order cap ->w2n pos<=cap ->w2n(theWord(m(order_slot order last)))<=cap ->
w2n leaf<=cap ->bounded_delete_links m nodes leaf cap ->
bounded_delete_links(prepared_delete m tab leaf)nodes leaf cap.
Proof.
intros nodes order pos last R P M L Bound.
assert(V:forall i off,w2n i<=cap ->off<32 ->off<>16 ->
lookup_word(prepared_delete m tab leaf)nodes i off=lookup_word m nodes i off).
{ intros i off I O Ne;destruct(prepared_field_view m tab leaf cap i off R P M I O) as[E|[E _]];[exact E|contradiction]. }
unfold bounded_delete_links in *;cbv zeta in *;rewrite(V leaf 0 L ltac:(lia) ltac:(lia)).
set(p:=lookup_word m nodes leaf 0) in *;destruct Bound as(Parent & Grand & Sibling).
rewrite(V p 0 Parent ltac:(lia) ltac:(lia)),(V p 8 Parent ltac:(lia) ltac:(lia)).
split;[exact Parent|split;[exact Grand|]].
destruct(bool_decide(lookup_word m nodes p 8=leaf));[|exact Sibling].
destruct(prepared_field_view m tab leaf cap p 16 R P M Parent ltac:(lia)) as[E|[_ E]];fold nodes in E;rewrite E;assumption.
Qed.
End Qzd84.

Module Qzd85.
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
Import Qz6f4 Qz505.
Import Qz521 Qz159 Qzd83.
Import Qzd84 Qz527 Qz151 Qz4a.
Lemma prepared_root_word m tab leaf cap:
let nodes:=load_table m tab 40 in let order:=load_table m tab 48 in
let pos:=lookup_word m nodes leaf 16 in let last:=(load_table m tab 24-n2w 1)%w in
array_ranges tab nodes order cap ->w2n pos<=cap ->w2n(theWord(m(order_slot order last)))<=cap ->
load_table(prepared_delete m tab leaf) tab 56=load_table m tab 56.
Proof.
intros nodes order pos last R P M.
set(moved:=theWord(m(order_slot order last))) in *.
pose proof(header_outside_nodes tab nodes cap moved(n2w 16)56 (range_nodes_separated _ _ _ _ R) M ltac:(reflexivity) ltac:(lia)) as A.
destruct R as(T & N & O).
assert(B:(tab+n2w 56)%w<>order_slot order pos).
{ intro E;apply(f_equal w2n) in E;rewrite(order_slot_unsigned _ _ _ O P),frame_slot_offset in E;pose proof(w2n_lt order);lia. }
unfold prepared_delete;fold nodes last;change(theWord(m(node_field_word nodes leaf(n2w 16)))) with pos.
unfold load_table at 1;rewrite put_away by frame_offsets;unfold shuffled_from_input;fold order moved;unfold shuffled_memory;
destruct(bool_decide(pos=last));[reflexivity|rewrite put_away by exact A;rewrite put_away by exact B;reflexivity].
Qed.
Theorem indexed_selected_count {F}(s:state 64 F)tab nodes order root bytes current cap live tag leaf:
indexed_rollback_table s tab nodes order root bytes current cap live tag ->
live leaf ->tag leaf=(bytes*n2w 8)%w ->0<w2n current ->
load_table(selected_delete(memory s)tab leaf)tab 24=(current-n2w 1)%w.
Proof.
intros(R & C & _ & [_ Count] & [_ Nodes] & [_ Ord] & [_ Root] & Tree & Slots) L Tag Pos.
assert(N:load_table(memory s)tab 40=nodes) by(unfold load_table,gas_cell in *;rewrite Nodes;reflexivity).
assert(O:load_table(memory s)tab 48=order) by(unfold load_table,gas_cell in *;rewrite Ord;reflexivity).
assert(K:load_table(memory s)tab 24=current) by(unfold load_table,gas_cell in *;rewrite Count;reflexivity).
assert(H:load_table(memory s)tab 56=root) by(unfold load_table,gas_cell in *;rewrite Root;reflexivity).
pose proof Tree as(_ & _ & Idx & Leaves);destruct(Leaves leaf L Tag) as(P & _).
pose proof(positive_word_predecessor current Pos) as Last.
destruct(Slots _ Last) as(moved & Cell & LiveMoved).
assert(M:w2n(theWord(memory s(order_slot order(current-n2w 1)%w)))<=cap) by(rewrite Cell;exact(Idx moved LiveMoved)).
assert(PP:w2n(lookup_word(memory s)nodes leaf 16)<=cap) by exact P.
rewrite <-K;eapply bounded_public_delete_count with(cap:=cap);rewrite ?N.
- exact(range_nodes_separated _ _ _ _ R).
- exact(Idx leaf L).
- intro Nonroot.
assert(A:load_table(prepared_delete(memory s)tab leaf)tab 56=root).
{ rewrite <-H;apply(prepared_root_word _ _ _ cap);rewrite ?N,?O,?K;assumption. }
rewrite A in Nonroot;rewrite <-N;apply(prepared_path_bounds _ _ _ cap);rewrite ?N,?O,?K;try assumption.
+ exact(Idx leaf L).
+ exact(rollback_tree_links s nodes root _ cap live tag leaf Tree L Tag Nonroot).
Qed.
End Qzd85.

Module Qzd86.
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
Import Qz6f4 Qz6f1 Qzd82 Qz6f5 Qz861 Qz862 Qz863 Qz864 Qz867 Qz153.
Definition repair_slots(m:repair_memory)tab nodes leaf:list(word 64):=
let p:=repair_parent m nodes leaf in let g:=repair_parent m nodes p in let sib:=repair_sibling m nodes leaf p in
let addr:=node_field_word nodes sib(n2w 0) in
let branch:=if bool_decide(leaf=load_table m tab 56) then [(tab+n2w 56)%w] else
[addr;relink_address(put_link m addr g)tab nodes p g;node_field_word nodes p(n2w 0);(tab+n2w 72)%w] in
node_field_word nodes leaf(n2w 0)::(tab+n2w 72)%w::branch.
Lemma repair_slots_frame m tab nodes leaf cell:~List.In cell(repair_slots m tab nodes leaf) ->
after_delete_links m tab nodes leaf cell=m cell.
Proof.
unfold repair_slots,after_delete_links;cbv zeta;destruct(bool_decide(leaf=load_table m tab 56));cbn [List.In];intro Apart.
- unfold free_leaf_memory;repeat (rewrite put_away by (intuition congruence));reflexivity.
- unfold after_nonroot_repair,free_leaf_memory,relink_memory,repair_parent,repair_sibling in *;
repeat (rewrite put_away by (intuition congruence));reflexivity.
Qed.
Definition deletion_slots(m:repair_memory)tab leaf:list(word 64):=
let nodes:=load_table m tab 40 in let order:=load_table m tab 48 in let last:=(load_table m tab 24-n2w 1)%w in
let pos:=theWord(m(node_field_word nodes leaf(n2w 16))) in let moved:=theWord(m(order_slot order last)) in
let shuffle:=if bool_decide(pos=last) then [] else [order_slot order pos;node_field_word nodes moved(n2w 16)] in
(tab+n2w 24)%w::(shuffle++repair_slots(prepared_delete m tab leaf)tab nodes leaf).
Lemma deletion_slots_frame m tab leaf cell:~List.In cell(deletion_slots m tab leaf) ->selected_delete m tab leaf cell=m cell.
Proof.
set(nodes:=load_table m tab 40);set(order:=load_table m tab 48);set(last:=(load_table m tab 24-n2w 1)%w);
set(pos:=theWord(m(node_field_word nodes leaf(n2w 16))));set(moved:=theWord(m(order_slot order last))).
set(ready:=prepared_delete m tab leaf).
unfold deletion_slots;fold nodes order last pos moved ready;cbn [List.In];rewrite List.in_app_iff;intro Apart.
change(after_delete_links ready tab nodes leaf cell=m cell);rewrite repair_slots_frame by tauto.
change(put_link(shuffled_memory m nodes order pos last moved)(tab+n2w 24)%w last cell=m cell).
rewrite put_away by (intuition congruence).
unfold shuffled_memory;destruct(bool_decide(pos=last));[reflexivity|].
cbn [List.In] in Apart;repeat (rewrite put_away by (intuition congruence));reflexivity.
Qed.
End Qzd86.

Module Qzd87.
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
Import Qz6f4 Qz505.
Import Qz521 Qz159 Qzd83.
Import Qzd84 Qz527 Qz151 Qz4a.
Import Qzd85 Qzd86 Qz378.
Definition journal_cell tab nodes order cap (a:word 64):Prop:=
(exists off, (off=24 \/off=56 \/off=72) /\a=(tab+n2w off)%w) \/
(exists (i:word 64) off,w2n i<=cap /\(off=0 \/off=8 \/off=16) /\a=node_field_word nodes i(n2w off)) \/
(exists i,w2n i<=cap /\a=order_slot order i).
Lemma journal_header tab nodes order cap off:off=24 \/off=56 \/off=72 ->journal_cell tab nodes order cap (tab+n2w off)%w.
Proof. intro H;left;exists off;auto. Qed.
Lemma journal_node tab nodes order cap i off:w2n i<=cap ->off=0 \/off=8 \/off=16 ->journal_cell tab nodes order cap(node_field_word nodes i(n2w off)).
Proof. intros I O;right;left;exists i,off;auto. Qed.
Lemma bounded_repair_cells m tab nodes order leaf cap:
w2n leaf<=cap ->(leaf<>load_table m tab 56 ->bounded_delete_links m nodes leaf cap) ->
List.Forall(journal_cell tab nodes order cap)(repair_slots m tab nodes leaf).
Proof.
intros L Path;unfold repair_slots;cbv zeta.
constructor;[apply journal_node;auto|constructor;[apply journal_header;auto|]].
destruct(bool_decide(leaf=load_table m tab 56)) eqn:E.
- constructor;[apply journal_header;auto|constructor].
- assert(D:leaf<>load_table m tab 56) by(intro Eq;assert(bool_decide(leaf=load_table m tab 56)=true) by(apply bool_decide_spec;exact Eq);congruence).
destruct(Path D) as(P & G & S).
constructor;[apply journal_node;[exact S|auto]|].
constructor.
+ unfold relink_address;lazymatch goal with |- journal_cell _ _ _ _ (if ?g then _ else _)=>destruct g end;[apply journal_header;auto|].
lazymatch goal with |- journal_cell _ _ _ _ (if ?b then _ else _)=>destruct b end;apply journal_node;first[exact G|auto].
+ constructor;[apply journal_node;[exact P|auto]|constructor;[apply journal_header;auto|constructor]].
Qed.
Theorem bounded_delete_region m tab leaf cap:
let nodes:=load_table m tab 40 in let order:=load_table m tab 48 in
let pos:=lookup_word m nodes leaf 16 in let last:=(load_table m tab 24-n2w 1)%w in
array_ranges tab nodes order cap ->w2n pos<=cap ->w2n(theWord(m(order_slot order last)))<=cap ->
w2n leaf<=cap ->(leaf<>load_table m tab 56 ->bounded_delete_links m nodes leaf cap) ->
writes_within(journal_cell tab nodes order cap)m(selected_delete m tab leaf).
Proof.
intros nodes order pos last R P M L Path.
assert(H:load_table(prepared_delete m tab leaf)tab 56=load_table m tab 56) by(exact(prepared_root_word _ _ _ cap R P M)).
assert(B:forall cell,List.In cell(deletion_slots m tab leaf) ->journal_cell tab nodes order cap cell).
{ apply List.Forall_forall;unfold deletion_slots;fold nodes order last;change(theWord(m(node_field_word nodes leaf(n2w 16)))) with pos.
constructor;[apply journal_header;auto|];apply List.Forall_app;split.
- destruct(bool_decide(pos=last));[constructor|constructor].
+ right;right;exists pos;auto.
+ constructor;[apply journal_node;[exact M|auto]|constructor].
- apply bounded_repair_cells;[exact L|rewrite H;intro D;exact(prepared_path_bounds _ _ _ cap R P M L (Path D))]. }
intros a Away;apply deletion_slots_frame;intro In;exact(Away(B a In)).
Qed.
Theorem indexed_delete_frame {F}(s:state 64 F)tab nodes order root bytes current cap live tag leaf (frame:heap_assertion):
indexed_rollback_table s tab nodes order root bytes current cap live tag ->
live leaf ->tag leaf=(bytes*n2w 8)%w ->0<w2n current ->
disjoint_cells(cells frame)(journal_cell tab nodes order cap) ->holds frame(memory s) ->
holds frame(selected_delete(memory s)tab leaf).
Proof.
intros T L Tag Pos Sep Held;eapply(heap_frame frame (journal_cell tab nodes order cap) (memory s));[|exact Sep|exact Held].
pose proof T as(R & _ & _ & [_ Count] & [_ Nodes] & [_ Ord] & [_ Root] & Tree & Slots).
assert(N:load_table(memory s)tab 40=nodes) by(unfold load_table,gas_cell in *;rewrite Nodes;reflexivity).
assert(O:load_table(memory s)tab 48=order) by(unfold load_table,gas_cell in *;rewrite Ord;reflexivity).
assert(K:load_table(memory s)tab 24=current) by(unfold load_table,gas_cell in *;rewrite Count;reflexivity).
assert(H:load_table(memory s)tab 56=root) by(unfold load_table,gas_cell in *;rewrite Root;reflexivity).
pose proof Tree as(_ & _ & Idx & Leaves);destruct(Leaves leaf L Tag) as(P & _).
destruct(Slots _ (positive_word_predecessor current Pos)) as(moved & Cell & LiveMoved).
rewrite <-N,<-O;apply bounded_delete_region;rewrite ?N,?O,?H,?K;try assumption.
- rewrite Cell;exact(Idx moved LiveMoved).
- exact(Idx leaf L).
- exact(rollback_tree_links s nodes root _ cap live tag leaf Tree L Tag).
Qed.
End Qzd87.

Module Qzd88.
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
Fixpoint covered_lookup_leaves (depth:nat)(m:repair_memory) nodes bits (accept:word 64->Prop) i:Prop:=
if bool_decide(i=n2w 0) then True else
if bool_decide(lookup_word m nodes i 24=bits) then accept i else
match depth with O=>False | S d=>
covered_lookup_leaves d m nodes bits accept (lookup_word m nodes i 8) /\
covered_lookup_leaves d m nodes bits accept (lookup_word m nodes i 16) end.
Lemma covered_lookup_max depth m nodes bits (accept:word 64->Prop)(visit:word 64->option nat) budget:
forall i,covered_lookup_leaves depth m nodes bits accept i ->
(forall leaf,accept leaf ->exists n,visit leaf=Some n /\(n<=budget)%nat) ->
exists n,lookup_max depth m nodes bits visit i=Some n /\(n<=budget)%nat.
Proof.
induction depth as[|d IH];intros i Cover Pay;cbn [covered_lookup_leaves] in Cover;cbn [lookup_max];
destruct(bool_decide(i=n2w 0));try(exists O;split;[reflexivity|lia]);
destruct(bool_decide(lookup_word m nodes i 24=bits));try exact(Pay i Cover);try contradiction.
destruct Cover as(L & R);destruct(IH _ L Pay) as(a & A & LA);destruct(IH _ R Pay) as(b & B & LB).
rewrite A,B;exists(Nat.max a b);split;[reflexivity|lia].
Qed.
Theorem symbolic_rollback_bound depth tab saved (Inv:repair_memory->Prop):
(forall m,Inv m ->w2n saved<w2n(load_table m tab 24) ->
covered_lookup_leaves depth m (load_table m tab 40)((load_table m tab 0)*n2w 8)%w
(fun leaf=>Inv(selected_delete m tab leaf) /\ w2n(load_table(selected_delete m tab leaf)tab 24)<w2n(load_table m tab 24))
(load_table m tab 56)) ->
forall fuel m,Inv m ->(N.to_nat(w2n(load_table m tab 24)-w2n saved)<=fuel)%nat ->
exists n,rollback_pass_bound fuel depth m tab saved=Some n /\N.of_nat n<=w2n(load_table m tab 24)-w2n saved.
Proof.
intros Preserve;induction fuel as[|fuel IH];intros m Good Fit;cbn [rollback_pass_bound].
all:destruct(w2n(load_table m tab 24)<=?w2n saved) eqn:Stop;[exists O;split;[reflexivity|lia]|apply N.leb_gt in Stop].
- lia.
- destruct(covered_lookup_max depth m (load_table m tab 40)((load_table m tab 0)*n2w 8)%w _ (fun leaf=>rollback_pass_bound fuel depth (selected_delete m tab leaf) tab saved)
(N.to_nat(w2n(load_table m tab 24)-w2n saved)-1)%nat _ (Preserve m Good Stop))
as(n & Run & Bound).
+ intros leaf(New & Drop);destruct(IH (selected_delete m tab leaf) New ltac:(lia)) as(k & R & K).
exists k;split;[exact R|lia].
+ rewrite Run;exists(S n);split;[reflexivity|lia].
Qed.
End Qzd88.

Module Qzd89.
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
Import Qzd88 Qz151.
Lemma read_valid_lookup_field {F} (s:state 64 F) nodes i off w:
valid_field s nodes i off w ->lookup_word(memory s)nodes i off=w.
Proof. intros [H _];unfold lookup_word,node_link in *;rewrite H;reflexivity. Qed.
Theorem ordered_lookup_covered {F} (s:state 64 F) nodes bits live tag (accept:word 64->Prop):
ordered_nodes s nodes bits live tag ->
(forall i,live i ->tag i=bits ->accept i) ->
forall depth i,live i ->w2n bits-w2n(tag i)<=N.of_nat depth ->
covered_lookup_leaves depth (memory s) nodes bits accept i.
Proof.
intros Ordered Pay;induction depth as[|d IH];intros i L Room;
destruct(Ordered i L) as(T & Le & Branch);cbn [covered_lookup_leaves];
destruct(bool_decide(i=n2w 0));try exact I;
rewrite(read_valid_lookup_field _ _ _ _ _ T);
destruct(bool_decide(tag i=bits)) eqn:E;try solve[exact (Pay i L (proj1 (bool_decide_spec _) E))].
all:assert(D:tag i<>bits) by(intro Eq;assert(bool_decide(tag i=bits)=true) by(apply bool_decide_spec;exact Eq);congruence).
all:destruct(Branch D) as(l & h & A & B & LL & HH & U & V).
- destruct(Ordered l LL) as(_ & Bound & _);lia.
- rewrite(read_valid_lookup_field _ _ _ _ _ A),(read_valid_lookup_field _ _ _ _ _ B);
split;apply IH;auto;lia.
Qed.
End Qzd89.

Module Qzd8a.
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
Import Qz6f4 Qz505.
Import Qz521 Qz159 Qzd83.
Import Qzd84 Qz527 Qz151 Qz4a.
Import Qzd85 Qzd86 Qz378.
Import Qzd87.
Import Qz864 Qz867 Qzd89 Qzd88.
Definition bypass_child (p sibling child:word 64):=if bool_decide(child=p) then sibling else child.
Definition bypass_live (live:word 64->Prop) p leaf i:=live i /\i<>p /\i<>leaf.
Definition branch_backlinks (m:repair_memory) nodes bits (live:word 64->Prop)(tag:word 64->word 64):=
forall i off,live i ->tag i<>bits ->(off=8 \/off=16) ->
lookup_word m nodes (lookup_word m nodes i off) 0=i.
Theorem ordered_after_bypass {F}(s:state 64 F) (after:repair_memory) nodes bits live tag parent sibling leaf:
ordered_nodes s nodes bits live tag ->
branch_backlinks(memory s)nodes bits live tag ->lookup_word(memory s)nodes leaf 0=parent ->
bypass_live live parent leaf sibling ->w2n(tag parent)<w2n(tag sibling) ->
(forall i,live i ->lookup_word after nodes i 24=tag i) ->
(forall i off,bypass_live live parent leaf i ->tag i<>bits ->(off=8 \/off=16) ->
lookup_word after nodes i off=bypass_child parent sibling (lookup_word(memory s)nodes i off)) ->
ordered_nodes (set_memory after s)nodes bits(bypass_live live parent leaf)tag.
Proof.
intros Ordered Parents Back Sib Strict Tags Kids i Keep.
destruct Keep as(L & NP & NL);pose proof(Ordered i L) as(T & Bound & Branch).
assert(Valid:forall j off value,valid_field s nodes i off j ->lookup_word after nodes i off=value ->
valid_field(set_memory after s)nodes i off value).
{ intros j off v [_ Dom] Eq;split;[|exact Dom];unfold node_link;change(after(node_field_word nodes i(n2w off))=Word v).
rewrite <-(Eq);apply loaded_word. }
split;[exact(Valid _ _ _ T (Tags i L))|split;[exact Bound|]].
intro Internal;destruct(Branch Internal) as(l & h & LL & HH & VL & VH & SL & SH).
assert(Next:forall j off,valid_field s nodes i off j ->(off=8 \/off=16) ->live j ->w2n(tag i)<w2n(tag j) ->
valid_field(set_memory after s)nodes i off(bypass_child parent sibling j) /\
bypass_live live parent leaf(bypass_child parent sibling j) /\w2n(tag i)<w2n(tag(bypass_child parent sibling j))).
{ intros j off Slot Lane LJ SJ;pose proof(read_valid_lookup_field _ _ _ _ _ Slot) as Read.
split;[apply(Valid _ _ _ Slot);rewrite(Kids i off (conj L(conj NP NL)) Internal Lane),Read;reflexivity|].
assert(NotLeaf:j<>leaf) by(intro Eq;pose proof(Parents i off L Internal Lane) as P;rewrite Read,Eq,Back in P;congruence).
unfold bypass_child;destruct(bool_decide(j=parent)) eqn:E.
- apply bool_decide_spec in E;rewrite E in SJ;split;[exact Sib|exact(N.lt_trans _ _ _ SJ Strict)].
- assert(D:j<>parent) by(intro X;assert(bool_decide(j=parent)=true) by(apply bool_decide_spec;assumption);congruence).
split;[repeat split;assumption|exact SJ]. }
destruct(Next l 8 LL (or_introl eq_refl) VL SL) as(A & B & C).
destruct(Next h 16 HH (or_intror eq_refl) VH SH) as(D & E & G).
exists(bypass_child parent sibling l),(bypass_child parent sibling h);auto 7.
Qed.
End Qzd8a.

Module Qzd8b.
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
Import Qz6f4 Qz505.
Import Qz521 Qz159 Qzd83.
Import Qzd84 Qz527 Qz151 Qz4a.
Import Qzd85 Qzd86 Qz378.
Import Qzd87.
Import Qz864 Qz867 Qzd89 Qzd88.
Lemma order_away_header tab nodes order cap (j:word 64) off:
array_ranges tab nodes order cap ->w2n j<=cap ->off<88 ->order_slot order j<>(tab+n2w off)%w.
Proof. intros(A & B & C) J O E;apply(f_equal w2n) in E;rewrite(order_slot_unsigned _ _ _ C J),frame_slot_offset in E;pose proof(w2n_lt order);lia. Qed.
Lemma order_away_node tab nodes order cap (i j:word 64) off:
array_ranges tab nodes order cap ->w2n i<=cap ->w2n j<=cap ->off<32 ->
order_slot order j<>node_field_word nodes i(n2w off).
Proof. intros R I J O Eq;exact(proj1(compacted_node_separate _ _ _ _ i i j off R I I J O)(eq_sym Eq)). Qed.
Lemma bounded_repair_keeps_order m tab nodes order leaf cap j:
array_ranges tab nodes order cap ->w2n j<=cap ->w2n leaf<=cap ->
(leaf<>load_table m tab 56 ->bounded_delete_links m nodes leaf cap) ->
after_delete_links m tab nodes leaf(order_slot order j)=m(order_slot order j).
Proof.
intros R J L Path.
assert(H:forall off,off<88 ->order_slot order j<>(tab+n2w off)%w) by(exact(fun off=>order_away_header _ _ _ _ _ _ R J)).
assert(N:forall i off,w2n i<=cap ->off<32 ->order_slot order j<>node_field_word nodes i(n2w off))
by(intros i off I O;exact(order_away_node _ _ _ _ _ _ _ R I J O)).
unfold after_delete_links;destruct(bool_decide(leaf=load_table m tab 56)) eqn:E.
- unfold free_leaf_memory;rewrite put_away by(apply H;lia);rewrite put_away by(apply N;lia);rewrite put_away by(apply H;lia);reflexivity.
- assert(D:leaf<>load_table m tab 56) by(intro Eq;assert(bool_decide(leaf=load_table m tab 56)=true) by(apply bool_decide_spec;exact Eq);congruence).
destruct(Path D) as(P & G & S);unfold after_nonroot_repair,free_leaf_memory,relink_memory.
rewrite put_away by(apply H;lia);rewrite put_away by(apply N;[exact L|lia]).
rewrite put_away by(apply H;lia);rewrite put_away by(apply N;[exact P|lia]).
rewrite put_away;[rewrite put_away by(apply N;[exact S|lia]);reflexivity|].
unfold relink_address;lazymatch goal with |- _<>(if ?g then _ else _)=>destruct g end;[apply H;lia|].
lazymatch goal with |- _<>(if ?g then _ else _)=>destruct g end;apply N;[exact G|lia|exact G|lia].
Qed.
Theorem compacted_order_contents m tab leaf cap j:
let nodes:=load_table m tab 40 in let order:=load_table m tab 48 in
let pos:=lookup_word m nodes leaf 16 in let last:=(load_table m tab 24-n2w 1)%w in
let moved:=theWord(m(order_slot order last)) in
array_ranges tab nodes order cap ->w2n pos<=cap ->w2n moved<=cap ->w2n j<=cap ->
w2n leaf<=cap ->(leaf<>load_table m tab 56 ->bounded_delete_links m nodes leaf cap) ->
selected_delete m tab leaf(order_slot order j)=
if bool_decide(pos=last) then m(order_slot order j) else
if bool_decide(j=pos) then Word moved else m(order_slot order j).
Proof.
intros nodes order pos last moved R P M J L Path;set(ready:=prepared_delete m tab leaf).
assert(Head:load_table ready tab 56=load_table m tab 56) by(exact(prepared_root_word _ _ _ cap R P M)).
lazymatch goal with |- _ = ?rhs =>change(after_delete_links ready tab nodes leaf(order_slot order j)=rhs) end.
rewrite(bounded_repair_keeps_order ready tab nodes order leaf cap j R J L ltac:(rewrite Head;intro Ne;exact(prepared_path_bounds _ _ _ cap R P M L (Path Ne)))).
unfold ready,prepared_delete;fold nodes last;change(theWord(m(node_field_word nodes leaf(n2w 16)))) with pos.
rewrite put_away by(exact(order_away_header tab nodes order cap j 24 R J ltac:(lia))).
unfold shuffled_from_input;fold order moved;unfold shuffled_memory;destruct(bool_decide(pos=last));[reflexivity|].
rewrite put_away by(exact(order_away_node tab nodes order cap moved j 16 R M J ltac:(lia))).
destruct(bool_decide(j=pos)) eqn:E.
- apply bool_decide_spec in E;subst j;apply put_at.
- apply put_away;intro Same;apply(f_equal w2n) in Same;destruct R as(_ & _ & OR).
rewrite(order_slot_unsigned _ _ _ OR J),(order_slot_unsigned _ _ _ OR P) in Same.
assert(Eq:j=pos) by(apply w2n_11;lia);assert(bool_decide(j=pos)=true) by(apply bool_decide_spec;exact Eq);congruence.
Qed.
End Qzd8b.

Module Qzd8c.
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
Import Qz6f4 Qz505.
Import Qz521 Qz159 Qzd83.
Import Qzd84 Qz527 Qz151 Qz4a.
Import Qzd85 Qzd86 Qz378.
Import Qzd87.
Import Qz864 Qz867 Qzd89 Qzd88.
Import Qzd8b.
Lemma node_lane_injective nodes cap (i j:word 64) x y:
w2n nodes+(cap+1)*32<=dimword 64 ->w2n i<=cap ->w2n j<=cap ->x<32 ->y<32 ->
node_field_word nodes i(n2w x)=node_field_word nodes j(n2w y) ->i=j /\x=y.
Proof.
intros Room I J X Y Eq;apply(f_equal w2n) in Eq.
assert(Small:forall n,n<32 ->w2n(n2w n:word 64)=n) by(intros n N;rewrite w2n_n2w,N.mod_small;[reflexivity|change(dimword 64) with 18446744073709551616;lia]).
rewrite(bounded_node_field nodes i(n2w x)cap Room I ltac:(rewrite Small by exact X;exact X)),
(bounded_node_field nodes j(n2w y)cap Room J ltac:(rewrite Small by exact Y;exact Y)),!Small in Eq by assumption.
destruct(N.lt_trichotomy(w2n i)(w2n j)) as[Less|[Same|More]];try lia;split;[apply w2n_11;exact Same|lia].
Qed.
Definition child_lane off:=off=8 \/off=16.
Theorem repaired_child_word m tab nodes p g sib leaf cap i off:
nodes_separate tab nodes cap ->w2n p<=cap ->w2n g<=cap ->w2n sib<=cap ->w2n leaf<=cap ->w2n i<=cap ->child_lane off ->
let changed:=if bool_decide(g=n2w 0) then false else
if bool_decide(theWord(m(node_field_word nodes g(n2w 8)))=p) then
bool_decide(i=g) && bool_decide(off=8) else bool_decide(i=g) && bool_decide(off=16) in
lookup_word(free_leaf_memory(relink_memory m tab nodes p g sib)tab nodes leaf)nodes i off=
if changed then sib else lookup_word m nodes i off.
Proof.
intros Sep P G S L I Lane changed;destruct Sep as(T & Safe & R).
assert(O:off<32) by(destruct Lane;lia).
assert(Off:w2n(n2w off:word 64)<32) by(destruct Lane as[->| ->];reflexivity).
assert(H:forall field,field<88 ->node_field_word nodes i(n2w off)<>(tab+n2w field)%w)
by(intros field B Eq;exact(header_outside_nodes tab nodes cap i(n2w off)field (conj T(conj Safe R)) I Off B (eq_sym Eq))).
assert(A:forall j,w2n j<=cap ->node_field_word nodes i(n2w off)<>node_field_word nodes j(n2w 0))
by(intros j J Eq;destruct(node_lane_injective nodes cap i j off 0 Safe I J O ltac:(lia) Eq);unfold child_lane in Lane;lia).
assert(Left:theWord(put_link m(node_field_word nodes sib(n2w 0))g(node_field_word nodes g(n2w 8)))=theWord(m(node_field_word nodes g(n2w 8)))).
{ rewrite put_away;[reflexivity|intro Eq;destruct(node_lane_injective nodes cap g sib 8 0 Safe G S ltac:(lia) ltac:(lia) Eq);lia]. }
unfold lookup_word,free_leaf_memory,relink_memory;rewrite put_away by(apply H;lia);rewrite put_away by(apply A;exact L);
rewrite put_away by(apply H;lia);rewrite put_away by(apply A;exact P).
unfold changed,relink_address;destruct(bool_decide(g=n2w 0)).
- rewrite put_away by(apply H;lia);rewrite put_away by(apply A;exact S);reflexivity.
- rewrite Left;destruct(bool_decide(theWord(m(node_field_word nodes g(n2w 8)))=p)).
all:lazymatch goal with |- context[bool_decide(?a = ?b) && bool_decide(?o = ?x)]=>destruct(bool_decide(a=b)) eqn:Ei;destruct(bool_decide(o=x)) eqn:Eo end.
all:cbn [andb];try solve[apply bool_decide_spec in Ei,Eo;subst;rewrite put_at;reflexivity].
all:rewrite put_away;[rewrite put_away by(apply A;exact S);reflexivity|].
all:intro Eq;lazymatch type of Eq with _ = node_field_word ?ns ?gr (n2w ?x) =>destruct(node_lane_injective nodes cap i g off x Safe I G O ltac:(lia) Eq) as[Di Do] end;
assert(bool_decide(i=g)=true) by(apply bool_decide_spec;assumption);
match type of Do with ?o = ?x =>assert(bool_decide(off=x)=true) by(apply bool_decide_spec;assumption) end;congruence.
Qed.
End Qzd8c.

Module Qzd8d.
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
Import Qz6f4 Qz505.
Import Qz521 Qz159 Qzd83.
Import Qzd84 Qz527 Qz151 Qz4a.
Import Qzd85 Qzd86 Qz378.
Import Qzd87.
Import Qz864 Qz867 Qzd89 Qzd88.
Import Qzd8b.
Definition indexed_order_entries (m:repair_memory) nodes order (current:word 64) (live:word 64->Prop) (tag:word 64->word 64) bits:=
forall j,w2n j<w2n current ->exists i,m(order_slot order j)=Word i /\live i /\tag i=bits /\lookup_word m nodes i 16=j.
Theorem compacted_order_survivors m tab leaf cap current live tag bits (parent:word 64):
let nodes:=load_table m tab 40 in let order:=load_table m tab 48 in let pos:=lookup_word m nodes leaf 16 in
load_table m tab 24=current ->0<w2n current ->w2n current<=cap ->
array_ranges tab nodes order cap ->w2n leaf<=cap ->w2n pos<=cap ->
(forall i,live i ->w2n i<=cap) ->tag parent<>bits ->
indexed_order_entries m nodes order current live tag bits ->
(leaf<>load_table m tab 56 ->bounded_delete_links m nodes leaf cap) ->
forall j,w2n j<w2n(current-n2w 1)%w ->exists k,
selected_delete m tab leaf(order_slot order j)=Word k /\live k /\tag k=bits /\k<>parent /\k<>leaf.
Proof.
intros nodes order pos Count Positive Cap R L P Bounds Internal Entries Path j J.
set(last:=(current-n2w 1)%w) in *.
assert(Small:w2n last<w2n current) by exact(positive_word_predecessor current Positive).
destruct(Entries last Small) as(moved & Last & ML & MT & MP).
destruct(Entries j ltac:(lia)) as(old & Old & OL & OT & OP).
assert(M:w2n(theWord(m(order_slot order(load_table m tab 24-n2w 1)%w)))<=cap) by(rewrite Count;fold last;rewrite Last;exact(Bounds moved ML)).
pose proof(compacted_order_contents m tab leaf cap j R P M ltac:(lia) L Path) as Result.
fold nodes order in Result;fold pos in Result;rewrite Count in Result;fold last in Result;rewrite Last in Result.
destruct(bool_decide(pos=last)) eqn:Same.
- apply bool_decide_spec in Same;exists old;rewrite Result,Old;split;[reflexivity|split;[exact OL|split;[exact OT|split]]].
+ intro Eq;subst old;contradiction.
+ intro Eq;subst old;change(pos=j) in OP;assert(j=last) by congruence;rewrite H in J;lia.
- destruct(bool_decide(j=pos)) eqn:At.
+ apply bool_decide_spec in At;exists moved;rewrite Result;repeat split;try assumption;try reflexivity;intro Eq;subst moved;try congruence.
change(pos=last) in MP;assert(j=last) by congruence;rewrite H in J;lia.
+ exists old;rewrite Result,Old;repeat split;try assumption;try reflexivity;intro Eq;subst old;try congruence.
assert(j=pos) by(symmetry;exact OP);assert(bool_decide(j=pos)=true) by(apply bool_decide_spec;assumption);congruence.
Qed.
End Qzd8d.

Module Qzd8e.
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
Import Qz6f4 Qz505.
Import Qz521 Qz159 Qzd83.
Import Qzd84 Qz527 Qz151 Qz4a.
Import Qzd85 Qzd86 Qz378.
Import Qzd87.
Import Qz864 Qz867 Qzd89 Qzd88.
Import Qzd8b.
Import Qzd8c Qzd8d.
Lemma prepared_other_field m tab leaf cap i off:
let nodes:=load_table m tab 40 in let order:=load_table m tab 48 in let pos:=lookup_word m nodes leaf 16 in
let last:=(load_table m tab 24-n2w 1)%w in let moved:=theWord(m(order_slot order last)) in
array_ranges tab nodes order cap ->w2n pos<=cap ->w2n moved<=cap ->w2n i<=cap ->off<32 ->
(i<>moved \/off<>16) ->lookup_word(prepared_delete m tab leaf)nodes i off=lookup_word m nodes i off.
Proof.
intros nodes order pos last moved R P M I O Dist.
pose proof(range_nodes_separated _ _ _ _ R) as Sep.
assert(Width:w2n(n2w off:word 64)<32) by(rewrite w2n_n2w,N.mod_small;[exact O|change(dimword 64) with 18446744073709551616;lia]).
pose proof(header_outside_nodes tab nodes cap i(n2w off)24 Sep I Width ltac:(lia)) as Head.
unfold prepared_delete;fold nodes last;change(theWord(m(node_field_word nodes leaf(n2w 16)))) with pos.
unfold lookup_word;rewrite put_away by congruence;unfold shuffled_from_input;fold order moved;unfold shuffled_memory.
destruct(bool_decide(pos=last));[reflexivity|].
rewrite put_away;[rewrite put_away by(exact(proj1(compacted_node_separate _ _ _ _ _ _ _ _ R I M P O)));reflexivity|].
intro Eq;destruct(node_lane_injective nodes cap i moved off 16 (proj1(proj2 Sep)) I M O ltac:(lia) Eq);tauto.
Qed.
Theorem prepared_internal_children m tab leaf cap current bits live tag i:
let nodes:=load_table m tab 40 in let order:=load_table m tab 48 in let pos:=lookup_word m nodes leaf 16 in
load_table m tab 24=current ->0<w2n current ->
array_ranges tab nodes order cap ->w2n pos<=cap ->w2n i<=cap ->tag i<>bits ->
(forall j,live j ->w2n j<=cap) ->indexed_order_entries m nodes order current live tag bits ->
forall off,child_lane off ->
lookup_word(prepared_delete m tab leaf)nodes i off=lookup_word m nodes i off.
Proof.
intros nodes order pos Count Positive R P I Internal Bound Slots off Lane.
destruct(Slots _ (positive_word_predecessor current Positive)) as(moved & Cell & L & Tag & _).
apply(prepared_other_field m tab leaf cap i off);fold nodes order pos;rewrite ?Count,?Cell;try assumption.
- exact(Bound moved L).
- destruct Lane;lia.
- left;change(i<>moved);intro E;subst i;contradiction.
Qed.
End Qzd8e.

Module Qzd8f.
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
Import Qz6f4 Qz505.
Import Qz521 Qz159 Qzd83.
Import Qzd84 Qz527 Qz151 Qz4a.
Import Qzd85 Qzd86 Qz378.
Import Qzd87.
Import Qz864 Qz867 Qzd89 Qzd88.
Import Qzd8b.
Import Qzd8c.
Definition splice_changed (m:repair_memory) nodes p g i off:=
if bool_decide(g=n2w 0) then false else
if bool_decide(lookup_word m nodes g 8=p) then bool_decide(i=g) && bool_decide(off=8)
else bool_decide(i=g) && bool_decide(off=16).
Lemma splice_changed_spec m nodes p g i off:
child_lane off ->i<>n2w 0 ->
(lookup_word m nodes i off=p ->i=g) ->
(g<>n2w 0 ->lookup_word m nodes g 8<>lookup_word m nodes g 16 /\
(lookup_word m nodes g 8=p \/lookup_word m nodes g 16=p)) ->
splice_changed m nodes p g i off=bool_decide(lookup_word m nodes i off=p).
Proof.
intros Lane NZ Back Edges;unfold splice_changed;destruct(bool_decide(g=n2w 0)) eqn:G.
- symmetry;destruct(bool_decide(lookup_word m nodes i off=p)) eqn:Found;[|reflexivity].
apply bool_decide_spec in Found,G;specialize(Back Found);congruence.
- assert(Live:g<>n2w 0) by(intro Eq;assert(bool_decide(g=n2w 0)=true) by(apply bool_decide_spec;assumption);congruence).
destruct(Edges Live) as(Dist & Edge).
destruct(bool_decide(i=g)) eqn:I.
+ apply bool_decide_spec in I;subst i;destruct Lane as[->| ->];
destruct(bool_decide(lookup_word m nodes g 8=p)) eqn:A;
destruct(bool_decide(lookup_word m nodes g 16=p)) eqn:B;try reflexivity;
try (apply bool_decide_spec in A);try(apply bool_decide_spec in B);try congruence.
all:destruct Edge as[H|H];match type of H with ?P=>assert(bool_decide P=true) by(apply bool_decide_spec;exact H) end;congruence.
+ destruct(bool_decide(lookup_word m nodes i off=p)) eqn:Found.
* apply bool_decide_spec in Found;assert(bool_decide(i=g)=true) by(apply bool_decide_spec;auto);congruence.
* destruct(bool_decide(lookup_word m nodes g 8=p));reflexivity.
Qed.
End Qzd8f.

Module Qzd90.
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
Import Qz6f4 Qz505.
Import Qz521 Qz159 Qzd83.
Import Qzd84 Qz527 Qz151 Qz4a.
Import Qzd85 Qzd86 Qz378.
Import Qzd87.
Lemma tag_outside_journal tab nodes order cap i:
array_ranges tab nodes order cap ->w2n i<=cap ->
~journal_cell tab nodes order cap(node_field_word nodes i(n2w 24)).
Proof.
intros R I [(off & F & E)|[(j & off & J & F & E)|(j & J & E)]].
- apply (header_outside_nodes tab nodes cap i(n2w 24)off(range_nodes_separated _ _ _ _ R) I ltac:(reflexivity) ltac:(destruct F as[->|[->| ->]];lia));symmetry;exact E.
- destruct R as(T & N & O);assert(Safe:w2n nodes+(cap+1)*32<=dimword 64) by(pose proof(w2n_lt order);lia).
apply(f_equal w2n) in E;rewrite(bounded_node_field nodes i(n2w 24)cap Safe I ltac:(reflexivity)) in E.
assert(S:w2n(n2w off:word 64)<24) by(destruct F as[->|[->| ->]];reflexivity).
rewrite(bounded_node_field nodes j(n2w off)cap Safe J ltac:(lia)) in E;change(w2n(n2w 24:word 64)) with 24 in E.
destruct(N.lt_trichotomy(w2n i)(w2n j)) as[Less|[Same|More]];lia.
- exact(proj1(compacted_node_separate _ _ _ _ i i j 24 R I I J ltac:(lia)) E).
Qed.
Theorem indexed_delete_tag {F}(s:state 64 F) tab nodes order root bytes current cap live tag leaf i:
indexed_rollback_table s tab nodes order root bytes current cap live tag ->
live leaf ->tag leaf=(bytes*n2w 8)%w ->0<w2n current ->w2n i<=cap ->
selected_delete(memory s)tab leaf(node_field_word nodes i(n2w 24))=memory s(node_field_word nodes i(n2w 24)).
Proof.
intros Table L T Positive I.
set(a:=node_field_word nodes i(n2w 24)).
apply(indexed_delete_frame s tab nodes order root bytes current cap live tag leaf
(word_points_to a(memory s a)) Table L T Positive).
- intros b Eq W;change(b=a) in Eq;subst b;exact(tag_outside_journal _ _ _ _ _ (proj1 Table) I W).
- reflexivity.
Qed.
End Qzd90.

Module Qzd91.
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
Import Qz6f4 Qz505.
Import Qz521 Qz159 Qzd83.
Import Qzd84 Qz527 Qz151 Qz4a.
Import Qzd85 Qzd86 Qz378.
Import Qzd87.
Import Qz864 Qz867 Qzd89 Qzd88.
Import Qzd8a Qzd8e Qzd8f Qzd90 Qzd8c.
Record journal_parent_links(m:repair_memory) nodes root bits (live:word 64->Prop)(tag:word 64->word 64):Prop:={
journal_live_nonzero:forall i,live i ->i<>n2w 0;
journal_root_parent:lookup_word m nodes root 0=n2w 0;
journal_children_back:branch_backlinks m nodes bits live tag;
journal_children_distinct:forall i,live i ->tag i<>bits ->lookup_word m nodes i 8<>lookup_word m nodes i 16;
journal_parent_edge:forall i,live i ->i<>root -> let p:=lookup_word m nodes i 0 in
live p /\tag p<>bits /\(lookup_word m nodes p 8=i \/lookup_word m nodes p 16=i)
}.
Lemma journal_sibling_role {F}(s:state 64 F) nodes root bits live tag leaf:
ordered_nodes s nodes bits live tag ->
journal_parent_links(memory s)nodes root bits live tag ->live leaf ->leaf<>root ->
let p:=lookup_word(memory s)nodes leaf 0 in let sibling:=repair_sibling(memory s)nodes leaf p in
live p /\tag p<>bits /\bypass_live live p leaf sibling /\w2n(tag p)<w2n(tag sibling).
Proof.
intros Ord Links L Nonroot p sib;destruct Links as[NZ RP Back Dist Parent].
destruct(Parent leaf L Nonroot) as(P & Internal & Edge);fold p in P,Internal,Edge.
split;[exact P|split;[exact Internal|]].
destruct(Ord p P) as(_ & _ & Kids);destruct(Kids Internal) as(l & h & A & B & LL & HH & SL & SH).
pose proof(read_valid_lookup_field _ _ _ _ _ A) as Left;pose proof(read_valid_lookup_field _ _ _ _ _ B) as Right.
specialize(Dist p P Internal);rewrite Left,Right in Dist,Edge.
unfold sib,repair_sibling;change(theWord(memory s(node_field_word nodes p(n2w 8)))) with(lookup_word(memory s)nodes p 8);
change(theWord(memory s(node_field_word nodes p(n2w 16)))) with(lookup_word(memory s)nodes p 16);rewrite Left,Right.
destruct(bool_decide(l=leaf)) eqn:Hit.
- apply bool_decide_spec in Hit;split;[split;[exact HH|split;[intro E;rewrite E in SH;lia|congruence]]|exact SH].
- assert(D:l<>leaf) by(intro X;assert(bool_decide(l=leaf)=true) by(apply bool_decide_spec;assumption);congruence).
split;[split;[exact LL|split;[intro E;rewrite E in SL;lia|exact D]]|exact SL].
Qed.
End Qzd91.

Module Qzd92.
Import Base Classical.
Import words.
Import panSem.
Import Qzd91 Qz151 Qzd89 Qz866 Qz6ed Qz14e Qzd8a.
Open Scope N_scope.

Theorem relocated_journal_parents {F} (s:state 64 F) (m:repair_memory) nodes moved root bits live tag :
journal_parent_links (memory s) nodes root bits live tag ->
ordered_nodes s nodes bits live tag ->live root ->
(forall i off,live i ->off<32 -> m(node_field_word moved i(n2w off))=memory s(node_field_word nodes i(n2w off))) ->
journal_parent_links m moved root bits live tag.
Proof.
intros [NZ Top Back Dist Parent] Ord Root Same.
assert(Field:forall i off,live i ->off<32 ->lookup_word m moved i off=lookup_word(memory s)nodes i off).
{ intros i off L Fit;unfold lookup_word;rewrite Same by assumption;reflexivity. }
constructor.
- exact NZ.
- rewrite(Field root 0 Root eq_refl);exact Top.
- intros i off L Int Lane;assert(Fit:off<32) by(destruct Lane;subst;lia).
rewrite(Field i off L Fit).
destruct(Ord i L) as(_ & _ & Edges);destruct(Edges Int) as(l & h & A & B & LL & HH & _).
assert(Child:live(lookup_word(memory s)nodes i off)).
{ destruct Lane as[->| ->];[rewrite(read_valid_lookup_field _ _ _ _ _ A);exact LL|
rewrite(read_valid_lookup_field _ _ _ _ _ B);exact HH]. }
rewrite(Field _ 0 Child eq_refl);exact(Back i off L Int Lane).
- intros i L Int;rewrite(Field i 8 L eq_refl),(Field i 16 L eq_refl);exact(Dist i L Int).
- intros i L D;cbv zeta;rewrite(Field i 0 L eq_refl).
destruct(Parent i L D) as(P & I & Edge).
rewrite(Field _ 8 P eq_refl),(Field _ 16 P eq_refl);auto.
Qed.
End Qzd92.

Module Qzd93.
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
Import Qz6f4 Qz505.
Import Qz521 Qz159 Qzd83.
Import Qzd84 Qz527 Qz151 Qz4a.
Import Qzd85 Qzd86 Qz378.
Import Qzd87.
Import Qz864 Qz867 Qzd89 Qzd88.
Import Qzd8b.
Import Qzd8c.
Lemma unchanged_repair_field m tab nodes p g sib leaf cap i off:
nodes_separate tab nodes cap ->w2n p<=cap ->w2n g<=cap ->w2n sib<=cap ->w2n leaf<=cap ->w2n i<=cap ->
off<32 ->(i<>p \/off<>0) ->(i<>leaf \/off<>0) ->
(g=n2w 0 \/i<>g \/(off<>8 /\off<>16)) ->
lookup_word(free_leaf_memory(relink_memory m tab nodes p g sib)tab nodes leaf)nodes i off=
lookup_word(put_link m(node_field_word nodes sib(n2w 0))g)nodes i off.
Proof.
intros Sep P G S L I O NP NL NG;pose proof(proj1(proj2 Sep)) as Safe.
assert(W:w2n(n2w off:word 64)<32) by(rewrite w2n_n2w,N.mod_small;[exact O|change(dimword 64) with 18446744073709551616;lia]).
assert(H:forall field,field<88 ->node_field_word nodes i(n2w off)<>(tab+n2w field)%w)
by(intros f F Eq;exact(header_outside_nodes tab nodes cap i(n2w off) f Sep I W F(eq_sym Eq))).
assert(N:forall j y,w2n j<=cap ->y<32 ->(i<>j \/off<>y) ->
node_field_word nodes i(n2w off)<>node_field_word nodes j(n2w y))
by(intros j y J Y Ne Eq;destruct(node_lane_injective nodes cap i j off y Safe I J O Y Eq);tauto).
unfold lookup_word,free_leaf_memory,relink_memory.
rewrite put_away by(apply H;lia);rewrite put_away by(apply N;[exact L|lia|exact NL]).
rewrite put_away by(apply H;lia);rewrite put_away by(apply N;[exact P|lia|exact NP]).
rewrite put_away;[reflexivity|];unfold relink_address;destruct(bool_decide(g=n2w 0)) eqn:E;[apply H;lia|].
assert(NZ:g<>n2w 0) by(intro X;assert(bool_decide(g=n2w 0)=true) by(apply bool_decide_spec;assumption);congruence).
lazymatch goal with |- _<>(if ?g then _ else _)=>destruct g end;apply N;first[exact G|lia|tauto].
Qed.
Theorem repaired_parent m tab nodes p g sib leaf cap i:
nodes_separate tab nodes cap ->w2n p<=cap ->w2n g<=cap ->w2n sib<=cap ->w2n leaf<=cap ->w2n i<=cap ->
i<>p ->i<>leaf ->
lookup_word(free_leaf_memory(relink_memory m tab nodes p g sib)tab nodes leaf)nodes i 0=
if bool_decide(i=sib) then g else lookup_word m nodes i 0.
Proof.
intros Sep P G S L I DP DL;rewrite(unchanged_repair_field _ _ _ _ _ _ _ cap i 0 Sep P G S L I ltac:(lia) (or_introl DP)(or_introl DL)ltac:(right;right;split;discriminate)).
unfold lookup_word;destruct(bool_decide(i=sib)) eqn:E;[apply bool_decide_spec in E;subst i;rewrite put_at;reflexivity|].
rewrite put_away;[reflexivity|intro Eq;destruct(node_lane_injective nodes cap i sib 0 0 (proj1(proj2 Sep)) I S ltac:(lia)ltac:(lia) Eq) as[D _];
assert(bool_decide(i=sib)=true) by(apply bool_decide_spec;assumption);congruence].
Qed.
Theorem repaired_leaf_position m tab nodes p g sib leaf cap i:
nodes_separate tab nodes cap ->w2n p<=cap ->w2n g<=cap ->w2n sib<=cap ->w2n leaf<=cap ->w2n i<=cap ->
(g=n2w 0 \/i<>g) ->
lookup_word(free_leaf_memory(relink_memory m tab nodes p g sib)tab nodes leaf)nodes i 16=lookup_word m nodes i 16.
Proof.
intros Sep P G S L I DG;rewrite(unchanged_repair_field _ _ _ _ _ _ _ cap i 16 Sep P G S L I ltac:(lia) ltac:(right;discriminate) ltac:(right;discriminate)ltac:(tauto)).
unfold lookup_word;rewrite put_away;[reflexivity|intro Eq;destruct(node_lane_injective nodes cap i sib 16 0 (proj1(proj2 Sep)) I S ltac:(lia)ltac:(lia) Eq);lia].
Qed.
End Qzd93.

Module Qzd94.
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
Import Qz6f4 Qz505.
Import Qz521 Qz159 Qzd83.
Import Qzd84 Qz527 Qz151 Qz4a.
Import Qzd85 Qzd86 Qz378.
Import Qzd87.
Import Qz864 Qz867 Qzd89 Qzd88.
Import Qzd8b.
Import Qzd8c.
Theorem repaired_root m tab nodes p g sib leaf cap:
nodes_separate tab nodes cap ->w2n p<=cap ->w2n g<=cap ->w2n sib<=cap ->w2n leaf<=cap ->
load_table(free_leaf_memory(relink_memory m tab nodes p g sib)tab nodes leaf)tab 56=
if bool_decide(g=n2w 0) then sib else load_table m tab 56.
Proof.
intros Sep P G S L;assert(A:forall i off,w2n i<=cap ->w2n off<32 ->
(tab+n2w 56)%w<>node_field_word nodes i off)
by(intros i off I O;exact(header_outside_nodes tab nodes cap i off 56 Sep I O ltac:(lia))).
unfold load_table,free_leaf_memory,relink_memory.
rewrite put_away by frame_offsets;rewrite put_away by(apply A;[exact L|reflexivity]);
rewrite put_away by frame_offsets;rewrite put_away by(apply A;[exact P|reflexivity]).
unfold relink_address;destruct(bool_decide(g=n2w 0));[rewrite put_at;reflexivity|].
lazymatch goal with |- context[put_link _ (if ?e then _ else _) _ _]=>destruct e end;
rewrite put_away by(apply A;[exact G|reflexivity]);rewrite put_away by(apply A;[exact S|reflexivity]);reflexivity.
Qed.
Theorem freed_root m tab nodes leaf cap:
nodes_separate tab nodes cap ->w2n leaf<=cap ->
load_table(free_leaf_memory(put_link m(tab+n2w 56)%w(n2w 0))tab nodes leaf)tab 56=n2w 0.
Proof. intros S B;unfold load_table,free_leaf_memory;rewrite put_away by frame_offsets;
rewrite put_away by(exact(header_outside_nodes tab nodes cap leaf(n2w 0)56 S B ltac:(reflexivity) ltac:(lia)));
rewrite put_at;reflexivity. Qed.
End Qzd94.

Module Qzd95.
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
Import Qz6f4 Qz505.
Import Qz521 Qz159 Qzd83.
Import Qzd84 Qz527 Qz151 Qz4a.
Import Qzd85 Qzd86 Qz378.
Import Qzd87.
Import Qz864 Qz867 Qzd89 Qzd88.
Import Qzd8a Qzd8e Qzd8f Qzd90 Qzd8c.
Import Qzd91.
Definition bypass_root (root p sibling:word 64):=if bool_decide(root=p) then sibling else root.
Definition reroute_parent (sibling grand i old:word 64):=if bool_decide(i=sibling) then grand else old.
Lemma bypass_same p sibling:bypass_child p sibling p=sibling.
Proof. unfold bypass_child;destruct(bool_decide(p=p)) eqn:E;[reflexivity|assert(bool_decide(p=p)=true) by(apply bool_decide_spec;reflexivity);congruence]. Qed.
Lemma bypass_other p sibling c:c<>p ->bypass_child p sibling c=c.
Proof. intro D;unfold bypass_child;destruct(bool_decide(c=p)) eqn:E;[apply bool_decide_spec in E;contradiction|reflexivity]. Qed.
Theorem bypass_parent_links m after nodes root bits live tag leaf p sib g:
journal_parent_links m nodes root bits live tag ->live root ->live leaf ->leaf<>root ->tag leaf=bits ->
lookup_word m nodes leaf 0=p ->lookup_word m nodes p 0=g ->
bypass_live live p leaf sib ->lookup_word m nodes sib 0=p ->
((lookup_word m nodes p 8=leaf /\lookup_word m nodes p 16=sib) \/
(lookup_word m nodes p 8=sib /\lookup_word m nodes p 16=leaf)) ->
(forall i off,live i ->tag i<>bits ->child_lane off ->live(lookup_word m nodes i off)) ->
(forall i,bypass_live live p leaf i ->lookup_word after nodes i 0=reroute_parent sib g i(lookup_word m nodes i 0)) ->
(forall i off,bypass_live live p leaf i ->tag i<>bits ->child_lane off ->
lookup_word after nodes i off=bypass_child p sib(lookup_word m nodes i off)) ->
journal_parent_links after nodes (bypass_root root p sib) bits (bypass_live live p leaf)tag.
Proof.
intros Links Root L NR Leaf Pl Pg Sib Ps Pair ChildLive Par Ch.
destruct Links as[NZ Rp Back Dist Parent].
destruct(Parent leaf L NR) as(P & PI & AtParent);rewrite Pl in P,PI,AtParent.
pose proof Sib as(SL & SP & SD).
assert(Grole:p<>root ->bypass_live live p leaf g /\tag g<>bits /\(lookup_word m nodes g 8=p \/lookup_word m nodes g 16=p)).
{ intro Ne;destruct(Parent p P Ne) as(GL & GI & E);rewrite Pg in GL,GI,E.
assert(GP:g<>p).
{ intro Eq;subst g;destruct E as[E|E];assert(B:=Dist p P PI);
destruct Pair as[(A & B')|(A & B')];congruence. }
split;[split;[exact GL|split;[exact GP|congruence]]|auto]. }
assert(NonLeaf:forall i off,bypass_live live p leaf i ->tag i<>bits ->child_lane off ->
lookup_word m nodes i off<>leaf /\lookup_word m nodes i off<>sib).
{ intros i off(V & Ne & _) Internal Lane;pose proof(Back i off V Internal Lane) as B;split;intro Eq;rewrite Eq in B;congruence. }
assert(Changed:forall i off,bypass_live live p leaf i ->tag i<>bits ->child_lane off ->
let c:=lookup_word m nodes i off in
bypass_live live p leaf(bypass_child p sib c) /\ lookup_word after nodes(bypass_child p sib c)0=i).
{ intros i off Keep Internal Lane c;destruct(NonLeaf i off Keep Internal Lane) as(NL & NS).
pose proof(Back i off(proj1 Keep)Internal Lane) as B;fold c in B,NL,NS.
destruct(classical_dec(c=p)) as[Eq|D].
- rewrite Eq,bypass_same in *;split;[exact Sib|rewrite(Par sib Sib);unfold reroute_parent;destruct(bool_decide(sib=sib)) eqn:S].
+ congruence.
+ assert(bool_decide(sib=sib)=true) by(apply bool_decide_spec;reflexivity);congruence.
- rewrite bypass_other by exact D;assert(K:bypass_live live p leaf c) by(split;[exact(ChildLive i off(proj1 Keep)Internal Lane)|auto]).
split;[exact K|rewrite(Par c K);unfold reroute_parent;destruct(bool_decide(c=sib)) eqn:E;[apply bool_decide_spec in E;contradiction|exact B]]. }
constructor.
- intros i K;exact(NZ i(proj1 K)).
- unfold bypass_root;destruct(bool_decide(root=p)) eqn:E.
+ apply bool_decide_spec in E;rewrite(Par sib Sib);unfold reroute_parent;destruct(bool_decide(sib=sib)) eqn:D;[congruence|assert(bool_decide(sib=sib)=true) by(apply bool_decide_spec;reflexivity);congruence].
+ assert(K:bypass_live live p leaf root) by(split;[exact Root|split;[intro X;assert(bool_decide(root=p)=true) by(apply bool_decide_spec;assumption);congruence|congruence]]).
rewrite(Par root K);unfold reroute_parent;destruct(bool_decide(root=sib)) eqn:D;[apply bool_decide_spec in D;exfalso;apply(NZ p P);congruence|exact Rp].
- intros i off K Internal Lane;rewrite(Ch i off K Internal Lane);exact(proj2(Changed i off K Internal Lane)).
- intros i K Internal;rewrite(Ch i 8 K Internal(or_introl eq_refl)),(Ch i 16 K Internal(or_intror eq_refl)).
destruct(NonLeaf i 8 K Internal(or_introl eq_refl)) as(_ & A);destruct(NonLeaf i 16 K Internal(or_intror eq_refl)) as(_ & B).
pose proof(Dist i(proj1 K)Internal);unfold bypass_child;destruct(bool_decide(lookup_word m nodes i 8=p)) eqn:X;destruct(bool_decide(lookup_word m nodes i 16=p)) eqn:Y;try(apply bool_decide_spec in X);try(apply bool_decide_spec in Y);congruence.
- intros i K NotRoot;pose proof K as(V & NP & NL);rewrite(Par i K);unfold reroute_parent.
destruct(bool_decide(i=sib)) eqn:E.
+ apply bool_decide_spec in E;assert(D:p<>root) by(intro X;unfold bypass_root in NotRoot;assert(bool_decide(root=p)=true) as Q by(apply bool_decide_spec;congruence);rewrite Q in NotRoot;contradiction).
destruct(Grole D) as(GK & GI & GE);split;[exact GK|split;[exact GI|]].
rewrite(Ch g 8 GK GI(or_introl eq_refl)),(Ch g 16 GK GI(or_intror eq_refl));destruct GE as[->| ->];rewrite bypass_same;auto.
+ assert(NS:i<>sib) by(intro X;assert(bool_decide(i=sib)=true) by(apply bool_decide_spec;assumption);congruence).
assert(IR:i<>root).
{ intro X;unfold bypass_root in NotRoot;destruct(bool_decide(root=p)) eqn:B;[apply bool_decide_spec in B|];congruence. }
destruct(Parent i V IR) as(Q & QI & Edge);set(q:=lookup_word m nodes i 0) in *.
assert(QP:q<>p) by(intro X;rewrite X in Edge;destruct Pair as[(A & B)|(A & B)];destruct Edge;congruence).
assert(QK:bypass_live live p leaf q) by(split;[exact Q|split;congruence]).
split;[exact QK|split;[exact QI|]];rewrite(Ch q 8 QK QI(or_introl eq_refl)),(Ch q 16 QK QI(or_intror eq_refl)).
destruct Edge as[Eleft|Eright];[left;rewrite Eleft|right;rewrite Eright];apply bypass_other;exact NP.
Qed.
End Qzd95.

Module Qzd96.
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
Import Qz6f4 Qz505.
Import Qz521 Qz159 Qzd83.
Import Qzd84 Qz527 Qz151 Qz4a.
Import Qzd85 Qzd86 Qz378.
Import Qzd87.
Import Qz864 Qz867 Qzd89 Qzd88.
Import Qzd8a Qzd8e Qzd8f Qzd90 Qzd8c.
Import Qzd91 Qzd8d.
Import Qzd93 Qzd94 Qzd95.
Theorem indexed_nonroot_effect {F}(s:state 64 F)tab nodes order root bytes current cap live tag leaf:
let m:=memory s in let bits:=(bytes*n2w 8)%w in let p:=lookup_word m nodes leaf 0 in let sib:=repair_sibling m nodes leaf p in
indexed_rollback_table s tab nodes order root bytes current cap live tag ->
journal_parent_links m nodes root bits live tag ->indexed_order_entries m nodes order current live tag bits ->
0<w2n current ->live leaf ->tag leaf=bits ->leaf<>root ->
let g:=lookup_word m nodes p 0 in let after:=selected_delete m tab leaf in
load_table after tab 56=bypass_root root p sib /\
(forall i,bypass_live live p leaf i ->lookup_word after nodes i 0=reroute_parent sib g i(lookup_word m nodes i 0)) /\
(forall i,live i ->tag i=bits ->lookup_word after nodes i 16=lookup_word(prepared_delete m tab leaf)nodes i 16) /\
(forall i off,bypass_live live p leaf i ->tag i<>bits ->child_lane off ->
lookup_word after nodes i off=bypass_child p sib(lookup_word m nodes i off)).
Proof.
intros m bits p sib Table Links Entries Pos L Leaf Nonroot.
pose proof Table as(R & Cap & _ & [_ Count] & [_ Nodes] & [_ Ord] & [_ Root] & Tree & Slots).
pose proof Tree as(Order & RootLive & Idx & Leaves).
assert(N:load_table m tab 40=nodes) by(unfold m,load_table,gas_cell in *;rewrite Nodes;reflexivity).
assert(O:load_table m tab 48=order) by(unfold m,load_table,gas_cell in *;rewrite Ord;reflexivity).
assert(K:load_table m tab 24=current) by(unfold m,load_table,gas_cell in *;rewrite Count;reflexivity).
assert(H:load_table m tab 56=root) by(unfold m,load_table,gas_cell in *;rewrite Root;reflexivity).
destruct(journal_sibling_role s nodes root bits live tag leaf Order Links L Nonroot) as(P & IP & Sib & Strict);fold m p sib in P,IP,Sib,Strict.
pose proof Links as LinksCopy;destruct LinksCopy as[NZ RootPar Back Dist Parent].
set(g:=lookup_word m nodes p 0).
set(ready:=prepared_delete m tab leaf).
destruct(Leaves leaf L Leaf) as(PB & _);change(w2n(lookup_word m nodes leaf 16)<=cap) in PB.
destruct(Entries _ (positive_word_predecessor current Pos)) as(moved & Cell & ML & MT & MP).
assert(M:w2n(theWord(m(order_slot order(current-n2w 1)%w)))<=cap) by(rewrite Cell;exact(Idx _ ML)).
assert(Head:load_table ready tab 56=root) by(rewrite <-H;apply(prepared_root_word _ _ _ cap);rewrite ?N,?O,?K;assumption).
assert(Pr:forall i,w2n i<=cap ->lookup_word ready nodes i 0=lookup_word m nodes i 0).
{ intros i I;rewrite <-N;apply(prepared_other_field _ _ _ cap);rewrite ?N,?O,?K;try assumption;[lia|right;discriminate]. }
assert(Kid:forall i off,live i ->tag i<>bits ->child_lane off ->lookup_word ready nodes i off=lookup_word m nodes i off).
{ intros i off V Internal Lane;rewrite <-N;apply(prepared_internal_children _ _ _ cap current bits live tag);rewrite ?N,?O,?K;first[assumption|reflexivity|apply Idx;assumption]. }
assert(SibReady:repair_sibling ready nodes leaf p=sib).
{ unfold sib,repair_sibling;change(theWord(ready(node_field_word nodes p(n2w 8)))) with(lookup_word ready nodes p 8);
change(theWord(ready(node_field_word nodes p(n2w 16)))) with(lookup_word ready nodes p 16);
rewrite(Kid _ 8 P IP (or_introl eq_refl)),(Kid _ 16 P IP (or_intror eq_refl));reflexivity. }
assert(Grole:g<>n2w 0 ->live g /\tag g<>bits /\(lookup_word m nodes g 8=p \/lookup_word m nodes g 16=p)).
{ intro G;apply(Parent p P);intro Eq;unfold g in G;rewrite Eq,RootPar in G;contradiction. }
assert(GB:w2n g<=cap) by(destruct(classical_dec(g=n2w 0)) as[->|D];[apply N.le_0_l|exact(Idx _ (proj1(Grole D)))]).
assert(Final:selected_delete m tab leaf=free_leaf_memory(relink_memory ready tab nodes p g sib)tab nodes leaf).
{ lazymatch goal with |- _ = ?rhs =>change(after_delete_links ready tab (load_table m tab 40) leaf=rhs) end;rewrite N;unfold after_delete_links;rewrite Head.
destruct(bool_decide(leaf=root)) eqn:E;[apply bool_decide_spec in E;contradiction|].
unfold after_nonroot_repair;fold (lookup_word ready nodes leaf 0);rewrite(Pr leaf (Idx _ L));
fold p;fold (lookup_word ready nodes p 0);rewrite(Pr p (Idx _ P));fold g.
lazymatch goal with |- _ = ?rhs =>change(free_leaf_memory(relink_memory ready tab nodes p g (repair_sibling ready nodes leaf p))tab nodes leaf=rhs) end;rewrite SibReady;reflexivity. }
cbv zeta;split.
- rewrite Final,(repaired_root _ _ _ _ _ _ _ cap (range_nodes_separated _ _ _ _ R) (Idx _ P) GB (Idx _ (proj1 Sib)) (Idx _ L)),Head.
unfold bypass_root;destruct(bool_decide(root=p)) eqn:B;destruct(bool_decide(g=n2w 0)) eqn:E;try reflexivity.
+ apply bool_decide_spec in B;assert(Q:g=n2w 0) by(unfold g;rewrite <-B;exact RootPar).
assert(bool_decide(g=n2w 0)=true) by(apply bool_decide_spec;exact Q);congruence.
+ apply bool_decide_spec in E;assert(D:p<>root) by(intro X;assert(bool_decide(root=p)=true) by(apply bool_decide_spec;congruence);congruence).
destruct(Parent p P D) as(GV & _);exfalso;apply(NZ g GV);exact E.
- split.
+ intros i(V & NP & NL);rewrite Final,(repaired_parent _ _ _ _ _ _ _ cap i (range_nodes_separated _ _ _ _ R) (Idx _ P) GB (Idx _ (proj1 Sib))(Idx _ L)(Idx _ V) NP NL),(Pr i (Idx _ V));reflexivity.
+ split.
* intros i V It;rewrite Final;apply(repaired_leaf_position _ _ _ _ _ _ _ cap i (range_nodes_separated _ _ _ _ R) (Idx _ P) GB (Idx _ (proj1 Sib)) (Idx _ L) (Idx _ V)).
destruct(classical_dec(g=n2w 0));[auto|right;intro Eq;destruct(Grole n) as(_ & GI & _);congruence].
* intros i off(V & _ & _) Internal Lane;rewrite Final.
rewrite(repaired_child_word ready tab nodes p g sib leaf cap i off (range_nodes_separated _ _ _ _ R) (Idx _ P) GB (Idx _ (proj1 Sib)) (Idx _ L) (Idx _ V) Lane).
change((if splice_changed ready nodes p g i off then sib else lookup_word ready nodes i off)=bypass_child p sib (lookup_word m nodes i off));rewrite(splice_changed_spec ready nodes p g i off Lane (NZ _ V)).
-- rewrite(Kid i off V Internal Lane);reflexivity.
-- rewrite(Kid i off V Internal Lane);intro Child;pose proof(Back i off V Internal Lane) as B;rewrite Child in B;symmetry;exact B.
-- intro G;destruct(Grole G) as(GV & GI & Edge);rewrite(Kid g 8 GV GI (or_introl eq_refl)),(Kid g 16 GV GI (or_intror eq_refl));auto.
Qed.
Theorem indexed_nonroot_splice {F}(s:state 64 F)tab nodes order root bytes current cap live tag leaf:
let m:=memory s in let bits:=(bytes*n2w 8)%w in let p:=lookup_word m nodes leaf 0 in let sib:=repair_sibling m nodes leaf p in
indexed_rollback_table s tab nodes order root bytes current cap live tag ->
journal_parent_links m nodes root bits live tag ->indexed_order_entries m nodes order current live tag bits ->
0<w2n current ->live leaf ->tag leaf=bits ->leaf<>root ->
ordered_nodes(set_memory(selected_delete m tab leaf)s) nodes bits (bypass_live live p leaf)tag.
Proof.
intros m bits p sib T Links Entries Pos L Tag D.
pose proof T as(_ & _ & _ & _ & _ & _ & _ & (Order & _ & Bounds & _) & _).
destruct(journal_sibling_role s nodes root bits live tag leaf Order Links L D) as(_ & _ & S & Strict).
destruct(indexed_nonroot_effect s tab nodes order root bytes current cap live tag leaf T Links Entries Pos L Tag D) as(_ & _ & _ & Kids).
apply(ordered_after_bypass s _ nodes bits live tag p sib leaf Order (journal_children_back _ _ _ _ _ _ Links) eq_refl S Strict).
- intros i V;unfold lookup_word,m;rewrite(indexed_delete_tag s tab nodes order root bytes current cap live tag leaf i T L Tag Pos (Bounds i V)).
exact(read_valid_lookup_field _ _ _ _ _ (proj1(Order i V))).
- exact Kids.
Qed.
End Qzd96.

Module Qzd97.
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
Import Qz6f4 Qz505.
Import Qz521 Qz159 Qzd83.
Import Qzd84 Qz527 Qz151 Qz4a.
Import Qzd85 Qzd86 Qz378.
Import Qzd87.
Import Qz864 Qz867 Qzd89 Qzd88.
Import Qzd8b Qz68.
Lemma stable_journal_header tab nodes order cap f:
array_ranges tab nodes order cap ->f<88 ->f<>24 ->f<>56 ->f<>72 ->
~journal_cell tab nodes order cap(tab+n2w f)%w.
Proof.
intros R F A B C [(off & D & E)|[(j & off & J & D & E)|(j & J & E)]].
- destruct D as[->|[->| ->]];apply offset_equal in E;try congruence;change(dimword 64) with 18446744073709551616;lia.
- exact(header_outside_nodes tab nodes cap j(n2w off) f (range_nodes_separated _ _ _ _ R) J ltac:(destruct D as[->|[->| ->]];reflexivity) F E).
- exact(order_away_header tab nodes order cap j f R J F (eq_sym E)).
Qed.
Theorem indexed_delete_stable_header {F}(s:state 64 F)tab nodes order root bytes current cap live tag leaf f:
indexed_rollback_table s tab nodes order root bytes current cap live tag ->
live leaf ->tag leaf=(bytes*n2w 8)%w ->0<w2n current ->
f<88 ->f<>24 ->f<>56 ->f<>72 ->
selected_delete(memory s)tab leaf(tab+n2w f)%w=memory s(tab+n2w f)%w.
Proof.
intros T L Tag Pos F0 A B C;set(a:=(tab+n2w f)%w).
apply(indexed_delete_frame s tab nodes order root bytes current cap live tag leaf (word_points_to a(memory s a)) T L Tag Pos).
- intros b Eq Inside;change(b=a) in Eq;subst b;exact(stable_journal_header tab nodes order cap f (proj1 T)F0 A B C Inside).
- reflexivity.
Qed.
End Qzd97.

Module Qzd98.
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
Import Qz6f4 Qz505.
Import Qz521 Qz159 Qzd83.
Import Qzd84 Qz527 Qz151 Qz4a.
Import Qzd85 Qzd86 Qz378.
Import Qzd87.
Import Qz864 Qz867 Qzd89 Qzd88.

Import Qzd8c Qzd8d.
Import Qzd8e Qzd8b.
Lemma prepared_moved_position m tab leaf cap:
let nodes:=load_table m tab 40 in let order:=load_table m tab 48 in let pos:=lookup_word m nodes leaf 16 in
let last:=(load_table m tab 24-n2w 1)%w in let moved:=theWord(m(order_slot order last)) in
array_ranges tab nodes order cap ->w2n moved<=cap ->pos<>last ->
lookup_word(prepared_delete m tab leaf)nodes moved 16=pos.
Proof.
intros nodes order pos last moved R M Ne.
pose proof(header_outside_nodes tab nodes cap moved(n2w 16)24 (range_nodes_separated _ _ _ _ R) M ltac:(reflexivity)ltac:(lia)) as H.
unfold prepared_delete;fold nodes last;change(theWord(m(node_field_word nodes leaf(n2w 16)))) with pos.
unfold lookup_word;rewrite put_away by congruence;unfold shuffled_from_input;fold order moved;unfold shuffled_memory.
destruct(bool_decide(pos=last)) eqn:E;[apply bool_decide_spec in E;contradiction|rewrite put_at;reflexivity].
Qed.
Theorem compacted_order_inverse m tab leaf current cap live tag bits j k:
let nodes:=load_table m tab 40 in let order:=load_table m tab 48 in let pos:=lookup_word m nodes leaf 16 in
load_table m tab 24=current ->0<w2n current ->w2n current<=cap ->array_ranges tab nodes order cap ->
w2n leaf<=cap ->w2n pos<=cap ->(forall i,live i ->w2n i<=cap) ->
indexed_order_entries m nodes order current live tag bits ->
(leaf<>load_table m tab 56 ->bounded_delete_links m nodes leaf cap) ->
w2n j<w2n(current-n2w 1)%w ->selected_delete m tab leaf(order_slot order j)=Word k ->
lookup_word(prepared_delete m tab leaf)nodes k 16=j.
Proof.
intros nodes order pos C Pos Size R L P Bound Entries Path J Read;set(last:=(current-n2w 1)%w) in *.
pose proof(positive_word_predecessor current Pos) as Last;fold last in Last.
destruct(Entries last Last) as(moved & End & ML & MT & MP).
destruct(Entries j ltac:(lia)) as(old & Pre & OL & OT & OP).
assert(M:w2n(theWord(m(order_slot order(load_table m tab 24-n2w 1)%w)))<=cap) by(rewrite C;fold last;rewrite End;exact(Bound _ ML)).
assert(Other:old<>moved) by(intro E;rewrite E,MP in OP;rewrite <-OP in J;lia).
pose proof(compacted_order_contents m tab leaf cap j R P M ltac:(lia) L Path) as View.
fold nodes order in View;fold pos in View;rewrite C in View;fold last in View;rewrite End in View.
assert(OldPos:lookup_word(prepared_delete m tab leaf) nodes old 16=j).
{ rewrite <-OP;unfold nodes;apply(prepared_other_field _ _ _ cap);fold nodes order pos;try assumption.
- exact(Bound _ OL).
- lia.
- left;rewrite C;fold last;rewrite End;exact Other. }
destruct(bool_decide(pos=last)) eqn:Same.
- rewrite Read,Pre in View;injection View as ->;exact OldPos.
- destruct(bool_decide(j=pos)) eqn:At.
+ apply bool_decide_spec in At;rewrite Read in View;injection View as ->;rewrite At;pose proof(prepared_moved_position m tab leaf cap R M) as Move;fold nodes order pos in Move;rewrite C in Move;fold last in Move;rewrite End in Move;apply Move;intro E;assert(bool_decide(pos=last)=true) by(apply bool_decide_spec;exact E);congruence.
+ rewrite Read,Pre in View;injection View as ->;exact OldPos.
Qed.
End Qzd98.

Module Qzd99.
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
Import Qz6f4 Qz505.
Import Qz521 Qz159 Qzd83.
Import Qzd84 Qz527 Qz151 Qz4a.
Import Qzd85 Qzd86 Qz378.
Import Qzd87.
Import Qz864 Qz867 Qzd89 Qzd88.
Import Qzd8a Qzd8e Qzd8f Qzd90 Qzd8c.
Import Qzd91 Qzd8d.
Import Qzd93 Qzd94 Qzd95.
Import Qzd96.
Theorem indexed_nonroot_parents {F}(s:state 64 F)tab nodes order root bytes current cap live tag leaf:
let m:=memory s in let bits:=(bytes*n2w 8)%w in let p:=lookup_word m nodes leaf 0 in
indexed_rollback_table s tab nodes order root bytes current cap live tag ->
journal_parent_links m nodes root bits live tag ->indexed_order_entries m nodes order current live tag bits ->
0<w2n current ->live leaf ->tag leaf=bits ->leaf<>root ->
journal_parent_links(selected_delete m tab leaf)nodes(load_table(selected_delete m tab leaf)tab 56)
bits(bypass_live live p leaf)tag.
Proof.
intros m bits p T Links Entries Pos L Tag D.
destruct(indexed_nonroot_effect s tab nodes order root bytes current cap live tag leaf T Links Entries Pos L Tag D) as(R & Par & _ & Ch);fold m p in R,Par,Ch;rewrite R.
set(sib:=repair_sibling m nodes leaf p);set(g:=lookup_word m nodes p 0).
pose proof T as(_ & _ & _ & _ & _ & _ & _ & (Ord & Root & _) & _).
destruct(journal_sibling_role s nodes root bits live tag leaf Ord Links L D) as(P & PI & S & _).
fold m p sib in P,PI,S,Par,Ch.
pose proof Links as K;destruct K as[NZ RP Back Dist Parent].
destruct(Parent leaf L D) as(_ & _ & E);fold p in E.
assert(Pair:(lookup_word m nodes p 8=leaf /\lookup_word m nodes p 16=sib) \/
(lookup_word m nodes p 8=sib /\lookup_word m nodes p 16=leaf)).
{ unfold sib,repair_sibling;change(theWord(m(node_field_word nodes p(n2w 8)))) with(lookup_word m nodes p 8).
destruct(bool_decide(lookup_word m nodes p 8=leaf)) eqn:Hit.
- apply bool_decide_spec in Hit;left;auto.
- assert(Ne:lookup_word m nodes p 8<>leaf) by(intro X;assert(bool_decide(lookup_word m nodes p 8=leaf)=true) by(apply bool_decide_spec;assumption);congruence).
right;split;[reflexivity|tauto]. }
apply(bypass_parent_links m (selected_delete m tab leaf)nodes root bits live tag leaf p sib g Links Root L D Tag eq_refl eq_refl S).
- destruct Pair as[[_ A]|[A _]];[rewrite <-A;apply Back;first[assumption|right;reflexivity]|rewrite <-A;apply Back;first[assumption|left;reflexivity]].
- exact Pair.
- intros i off V Int Lane;destruct(Ord i V) as(_ & _ & Next);destruct(Next Int) as(l & h & A & B & LL & HH & _).
unfold m;destruct Lane as[->| ->];[rewrite(read_valid_lookup_field _ _ _ _ _ A)|rewrite(read_valid_lookup_field _ _ _ _ _ B)];assumption.
- exact Par.
- exact Ch.
Qed.
End Qzd99.

Module Qzd9a.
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
Import Qz6f4 Qz505.
Import Qz521 Qz159 Qzd83.
Import Qzd84 Qz527 Qz151 Qz4a.
Import Qzd85 Qzd86 Qz378.
Import Qzd87.
Import Qz864 Qz867 Qzd89 Qzd88.
Import Qzd8a Qzd8e Qzd8f Qzd90 Qzd8c.
Import Qzd91 Qzd8d.
Import Qzd93 Qzd94 Qzd95.
Import Qzd96.
Import Qzd98.
Theorem nonroot_surviving_ordinals {F}(s:state 64 F)tab nodes order root bytes current cap live tag leaf:
let m:=memory s in let bits:=(bytes*n2w 8)%w in let p:=lookup_word m nodes leaf 0 in
indexed_rollback_table s tab nodes order root bytes current cap live tag ->
journal_parent_links m nodes root bits live tag ->indexed_order_entries m nodes order current live tag bits ->
0<w2n current ->live leaf ->tag leaf=bits ->leaf<>root ->
indexed_order_entries(selected_delete m tab leaf) nodes order (current-n2w 1)%w (bypass_live live p leaf) tag bits /\
forall i,bypass_live live p leaf i ->tag i=bits ->w2n(lookup_word(selected_delete m tab leaf)nodes i 16)<=cap.
Proof.
intros m bits p T Links Entries Pos L Tag D;pose proof T as(R & Cap & _ & [_ Count] & [_ Nodes] & [_ Ord] & [_ Root] & Tree & _).
pose proof Tree as(_ & _ & Idx & Leaves).
assert(N:load_table m tab 40=nodes) by(unfold m,load_table,gas_cell in *;rewrite Nodes;reflexivity).
assert(O:load_table m tab 48=order) by(unfold m,load_table,gas_cell in *;rewrite Ord;reflexivity).
assert(C:load_table m tab 24=current) by(unfold m,load_table,gas_cell in *;rewrite Count;reflexivity).
assert(H:load_table m tab 56=root) by(unfold m,load_table,gas_cell in *;rewrite Root;reflexivity).
pose proof(proj1(Leaves leaf L Tag)) as P;change(w2n(lookup_word m nodes leaf 16)<=cap) in P.
pose proof(rollback_tree_links s nodes root bits cap live tag leaf Tree L Tag D) as Path;change(bounded_delete_links m nodes leaf cap) in Path.
destruct(indexed_nonroot_effect s tab nodes order root bytes current cap live tag leaf T Links Entries Pos L Tag D) as(_ & _ & LeafPos & _);fold m bits in LeafPos.
destruct(Entries _ (positive_word_predecessor current Pos)) as(moved & End & ML & MT & MP).
assert(M:w2n(theWord(m(order_slot order(current-n2w 1)%w)))<=cap) by(rewrite End;exact(Idx _ ML)).
destruct(journal_parent_edge _ _ _ _ _ _ Links leaf L D) as(_ & PI & _);fold p in PI.
split.
- intros j J.
pose proof(compacted_order_survivors m tab leaf cap current live tag bits p) as Q;rewrite N,O,C in Q.
destruct(Q eq_refl Pos Cap R (Idx _ L) P Idx PI Entries (fun _=>Path) j J) as(k & Read & Alive & Terminal & NP & NL).
exists k;split;[exact Read|split;[split;[exact Alive|auto]|split;[exact Terminal|]]].
rewrite(LeafPos k Alive Terminal).
pose proof(compacted_order_inverse m tab leaf current cap live tag bits j k) as Inverse;rewrite N,O,C in Inverse.
exact(Inverse eq_refl Pos Cap R (Idx _ L) P Idx Entries (fun _=>Path) J Read).
- intros i(V & _ & _) It;rewrite(LeafPos i V It).
pose proof(prepared_field_view m tab leaf cap i 16) as Field;rewrite N,O,C in Field.
destruct(Field R P M (Idx _ V) ltac:(lia)) as[Old|[_ Changed]];rewrite ?Old,?Changed;[exact(proj1(Leaves i V It))|exact P].
Qed.
End Qzd9a.

Module Qzd9b.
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
Import Qz6f4 Qz505.
Import Qz521 Qz159 Qzd83.
Import Qzd84 Qz527 Qz151 Qz4a.
Import Qzd85 Qzd86 Qz378.
Import Qzd87.
Import Qz864 Qz867 Qzd89 Qzd88.
Import Qzd8a Qzd8e Qzd8f Qzd90 Qzd8c.
Import Qzd91 Qzd8d.
Import Qzd93 Qzd94 Qzd95.
Import Qzd96.
Import Qzd97 Qzd98 Qzd99 Qzd9a.
Definition linked_journal_table {F}(s:state 64 F)tab nodes order root bytes current cap live tag:=
indexed_rollback_table s tab nodes order root bytes current cap live tag /\
journal_parent_links(memory s) nodes root (bytes*n2w 8)%w live tag /\
indexed_order_entries(memory s)nodes order current live tag (bytes*n2w 8)%w.
Theorem delete_linked_nonroot {F}(s:state 64 F)tab nodes order root bytes current cap live tag leaf:
let m:=memory s in let p:=lookup_word m nodes leaf 0 in let after:=selected_delete m tab leaf in
linked_journal_table s tab nodes order root bytes current cap live tag ->0<w2n current ->
live leaf ->tag leaf=(bytes*n2w 8)%w ->leaf<>root ->
linked_journal_table(set_memory after s)tab nodes order(load_table after tab 56)bytes(current-n2w 1)%w cap(bypass_live live p leaf)tag.
Proof.
intros m p after(T & Links & Entries) Pos L Leaf D;set(bits:=(bytes*n2w 8)%w) in *.
pose proof T as(R & Size & Bytes & Count & Nodes & OrderSlot & Root & Tree & _).
pose proof Tree as(Ord & RootLive & Idx & _).
pose proof(indexed_nonroot_parents s tab nodes order root bytes current cap live tag leaf T Links Entries Pos L Leaf D) as Parents.
destruct(nonroot_surviving_ordinals s tab nodes order root bytes current cap live tag leaf T Links Entries Pos L Leaf D) as(Items & Positions).
fold m p after bits in Parents,Items,Positions.
split;[|exact(conj Parents Items)].
assert(Keep:forall off v,off<88 ->off<>24 ->off<>56 ->off<>72 ->
leaf_table_slot s tab off v ->leaf_table_slot(set_memory after s)tab off v).
{ intros off v Small A B C [Dom Old];split;[exact Dom|].
change(selected_delete(memory s)tab leaf(tab+n2w off)%w=Word v);rewrite(indexed_delete_stable_header s tab nodes order root bytes current cap live tag leaf off T L Leaf Pos Small A B C);exact Old. }
assert(Count':leaf_table_slot(set_memory after s)tab 24(current-n2w 1)%w).
{ split;[exact(proj1 Count)|];change(after(tab+n2w 24)%w=Word(current-n2w 1)%w).
rewrite(loaded_word after(tab+n2w 24)%w);f_equal;exact(indexed_selected_count s tab nodes order root bytes current cap live tag leaf T L Leaf Pos). }
assert(Root':leaf_table_slot(set_memory after s)tab 56(load_table after tab 56)).
{ split;[exact(proj1 Root)|exact(loaded_word after(tab+n2w 56)%w)]. }
split;[exact R|split;[pose proof(positive_word_predecessor current Pos);lia|]].
split;[apply Keep;try discriminate;try lia;exact Bytes|split;[exact Count'|split;[apply Keep;try discriminate;try lia;exact Nodes|split;[apply Keep;try discriminate;try lia;exact OrderSlot|split;[exact Root'|]]]]].
split.
- split;[exact(indexed_nonroot_splice s tab nodes order root bytes current cap live tag leaf T Links Entries Pos L Leaf D)|].
split.
+ destruct(indexed_nonroot_effect s tab nodes order root bytes current cap live tag leaf T Links Entries Pos L Leaf D) as(New & _).
fold m after p in New;rewrite New;unfold bypass_root;destruct(bool_decide(root=p)) eqn:Same.
* exact(proj1(proj2(proj2(journal_sibling_role s nodes root bits live tag leaf Ord Links L D)))).
* split;[exact RootLive|split;[intro X;assert(bool_decide(root=p)=true) by(apply bool_decide_spec;exact X);congruence|congruence]].
+ split;[intros i(V & _);exact(Idx i V)|].
intros i V It;split;[exact(Positions i V It)|].
intro Nonroot;destruct Parents as[NZ Top Back Dist Parent].
destruct(Parent i V Nonroot) as(Q & Internal & Edge).
set(q:=lookup_word after nodes i 0) in *.
split;[exact Q|split;[exact Internal|]].
change(w2n(lookup_word after nodes q 0)<=cap).
destruct(classical_dec(q=load_table after tab 56)) as[->|Ne];[rewrite Top;apply N.le_0_l|].
exact(Idx _ (proj1(proj1(Parent q Q Ne)))).
- intros j J;destruct(Items j J) as(i & Read & V & _);exists i;auto.
Qed.
End Qzd9b.

Module Qzd9c.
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
Import Qz561.
Import Qzf2.
Import Qz1 Qz67 Qzc Qz10 Qz157 Qz169 Qz167 Qz18 Qz80 Qz12f Qz14a Qzd4.
Import Qz159 Qz154 Qz4a Qz4f Qz50 Qz51 Qz4d Qz8f Qz8c Qz40 Qz5 Qz3 Qz156 Qz152 Qz68 Qz150 Qz1c Qzde Qz16a Qz86 Qz9d.
Import Qz16c.
Import Qz188.
Import Qz53e Qz51e Qz562 Qz304.
Import Qz14e Qz563 Qz564.
Import Qzd1 Qz565.
Import Qz51f.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Import Qz562 Qz564 Qz561 Qzf2 Qz156.
Import Parameters SourceSemantics.
Import Qz2f5 Qz566 Qz567 Qz188 Qz159 Qz527 Qz18 Qz4a.
Import Qz56a Qz56b Qz16c Qz153 Qz184.
Import Qz16d.
Import Qz16b Qz155 Qz53f Qz17e.
Import Qz189.
Import Qz187 Qz507 Qz560 Qz530 Qz151 Qz50f.
Import Qz56c Qzd9b Qzd91 Qzd92 Qz866 Qzd8d.
Definition staged_journal {F} (s:state 64 F) tab nodes order root bytes pos nl cap live tag :=
staged_leaf_index s tab nodes order root bytes pos nl cap live tag /\
journal_parent_links(memory s)nodes root (bytes*n2w 8)%w live tag /\
forall j,w2n j<w2n(pos+n2w 1)%w -> exists i,memory s(order_slot order j)=Word i /\
((live i /\ tag i=(bytes*n2w 8)%w) \/ i=nl) /\ lookup_word(memory s)nodes i 16=j.
End Qzd9c.

Module Qzd9d.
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
Import Qz561.
Import Qzf2.
Import Qz1 Qz67 Qzc Qz10 Qz157 Qz169 Qz167 Qz18 Qz80 Qz12f Qz14a Qzd4.
Import Qz159 Qz154 Qz4a Qz4f Qz50 Qz51 Qz4d Qz8f Qz8c Qz40 Qz5 Qz3 Qz156 Qz152 Qz68 Qz150 Qz1c Qzde Qz16a Qz86 Qz9d.
Import Qz16c.
Import Qz188.
Import Qz53e Qz51e Qz562 Qz304.
Import Qz14e Qz563 Qz564.
Import Qzd1 Qz565.
Import Qz51f.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Import Qz562 Qz564 Qz561 Qzf2 Qz156.
Import Parameters SourceSemantics.
Import Qz2f5 Qz566 Qz567 Qz188 Qz159 Qz527 Qz18 Qz4a.
Import Qz56a Qz56b Qz16c Qz153 Qz184.
Import Qz16d.
Import Qz16b Qz155 Qz53f Qz17e.
Import Qz189.
Import Qz65d Qz65e Qz56c Qz558 Qz559.
Import Base Classical.
Import words.
Import panSem.
Import Qzd91 Qz151 Qzd89 Qz866 Qz6ed Qz14e Qzd8a.
Open Scope N_scope.

Theorem copied_journal_parents {F} (s:state 64 F) (m:repair_memory) nodes moved root bits live tag :
journal_parent_links (memory s) nodes root bits live tag ->
ordered_nodes s nodes bits live tag ->live root ->
(forall i off,live i ->(off=0 \/ off=8 \/ off=16) -> m(node_field_word moved i(n2w off))=memory s(node_field_word nodes i(n2w off))) ->
journal_parent_links m moved root bits live tag.
Proof.
intros [NZ Top Back Dist Parent] Ord Root Same.
assert(Field:forall i off,live i ->(off=0 \/ off=8 \/ off=16) ->lookup_word m moved i off=lookup_word(memory s)nodes i off).
{ intros i off L Fit;unfold lookup_word;rewrite Same by assumption;reflexivity. }
constructor.
- exact NZ.
- rewrite(Field root 0 Root ltac:(auto));exact Top.
- intros i off L Int Lane;assert(Fit:off=0 \/ off=8 \/ off=16) by tauto.
rewrite(Field i off L Fit).
destruct(Ord i L) as(_ & _ & Edges);destruct(Edges Int) as(l & h & A & B & LL & HH & _).
assert(Child:live(lookup_word(memory s)nodes i off)).
{ destruct Lane as[->| ->];[rewrite(read_valid_lookup_field _ _ _ _ _ A);exact LL|
rewrite(read_valid_lookup_field _ _ _ _ _ B);exact HH]. }
rewrite(Field _ 0 Child ltac:(auto));exact(Back i off L Int Lane).
- intros i L Int;rewrite(Field i 8 L ltac:(auto)),(Field i 16 L ltac:(auto));exact(Dist i L Int).
- intros i L D;cbv zeta;rewrite(Field i 0 L ltac:(auto)).
destruct(Parent i L D) as(P & I & Edge).
rewrite(Field _ 8 P ltac:(auto)),(Field _ 16 P ltac:(auto));auto.
Qed.
Theorem growing_journal_allocator {F} (s t:state 64 F) tab heap keys old order root size pos nl idx cap stride live tag p n d ret:
let count:=(pos+n2w 1)%w in
mapped s ->sourceBase<=w2n heap ->insertion_table_layout s tab keys old order count size stride cap ->
staged_leaf_index s tab old order root(n2w size)pos nl cap live tag ->insertion_parent live tag(recorded_edge s old)root d p n ->
has_word s(strlit "t")tab ->node_header s tab(n2w 0)idx cap stride ->heap_ptr_at s heap ->w2n heap<=w2n heap_limit ->
aligned 3 old ->aligned 3 order ->w2n order+(cap+1)*8<=w2n heap ->cap<w2n idx<=2*cap ->w2n nl<=cap ->
growth_fits cap stride ->allocated_growth_fits cap stride ->
(journal_parent_links(memory s)old root (n2w size*n2w 8)%w live tag /\
(forall j,w2n j<w2n count ->exists i,memory s(order_slot order j)=Word i /\((live i /\ tag i=(n2w size*n2w 8)%w) \/ i=nl) /\ lookup_word(memory s)old i 16=j)) ->
evaluate(function_body guestFn_htab_new_node,s)=(Some(panSem.Return ret),t) ->
ret=ValWord idx /\exists nodes ord,insertion_table_layout t tab heap nodes ord count size stride (2*cap) /\
staged_leaf_index t tab nodes ord root(n2w size)pos nl (2*cap) live tag /\insertion_parent live tag(recorded_edge t nodes)root d p n /\ journal_parent_links(memory t)nodes root (n2w size*n2w 8)%w live tag /\
(forall j,w2n j<w2n count ->exists i,memory t(order_slot ord j)=Word i /\((live i /\ tag i=(n2w size*n2w 8)%w) \/ i=nl) /\ lookup_word(memory t)nodes i 16=j).
Proof.
intros count M Base Lay Stage Par T Head Hp Lim Al AO End [Greater Bound] BL Fit Large (Links & Inverse) Run.
destruct Lay as (R & KLo & KEnd & P & Width & Len & Str & K & N & Count & O).
pose proof R as (Lo & NR & OR).
destruct(growing_allocator_contents s t tab heap old order idx cap stride ret (proj1 M) R (proj2 N) (proj2 O) T Head Hp Lim Al AO End Greater Fit Large Run) as (nn & oo & PN & PO & AN & _ & Above & R2 & Root & Copy & OC).
pose proof(proj1(evaluate_invariants _ _ _ _ Run)) as Dom.
destruct(relocate_staged_leaf s t tab old order nn oo root(n2w size)pos nl cap live tag p n d (mapped_preserved _ _ _ _ Run M) ltac:(lia) AN R2 Dom Root Copy OC BL P Stage Par) as (Stage2 & Par2).
assert(Slots:growth_leaf_slots s tab size count).
{ split;[exact Len|split;[exact Count|intros f [->|[->| ->]];first [exact(proj1 K)|exact(proj1 N)|exact(proj1 O)]]]. }
change(w2n heap_limit) with 2952790016 in Lim.
destruct(grown_node_table_layout s t tab heap idx size stride count cap ret (proj1 M) T Head Hp ltac:(lia) Lim ltac:(pose proof(w2n_lt idx);lia) Fit Large Slots (conj Greater Bound) ltac:(lia) Width ltac:(change(dimword 64) with 18446744073709551616;nia) Run)
as (nodes & ord & stop & Layout & _).
pose proof Layout as (_ & _ & _ & _ & _ & _ & _ & _ & [_ Node] & _ & [_ Order]).
rewrite Node in PN;injection PN as <-;rewrite Order in PO;injection PO as <-.
split;[exact(proj1(unused_allocation_header s t tab heap idx cap stride ret (proj1 M) T Head Hp ltac:(lia) Lim ltac:(pose proof(w2n_lt idx);lia) Fit Large Run))|exists nodes,ord;split;[exact Layout|split;[exact Stage2|split;[exact Par2|split]]]].
- destruct Stage as(_ & Tree & _);destruct Tree as(Ordered & Top & Bounds & _).
apply(copied_journal_parents s (memory t) old nodes root (n2w size*n2w 8)%w live tag Links Ordered Top).
intros i off V [->|[->| ->]];first [exact(Copy i 0 (Bounds i V) eq_refl)|exact(Copy i 1 (Bounds i V) eq_refl)|exact(Copy i 2 (Bounds i V) eq_refl)].
- intros j J;destruct(Inverse j J) as(i & Entry & Leaf & Ordinal).
exists i;split;[rewrite(OC j ltac:(lia));exact Entry|split;[exact Leaf|]].
assert(Ix:w2n i<=cap) by(destruct Leaf as[(V & _)| ->];[destruct Stage as(_ & (_ & _ & B & _) & _);exact(B i V)|exact BL]).
pose proof(Copy i 2 Ix eq_refl) as Lane;change(memory t(node_field_word nodes i(n2w 16))=memory s(node_field_word old i(n2w 16))) in Lane;unfold lookup_word;rewrite Lane;exact Ordinal.
Qed.
End Qzd9d.

Module Qzd9e.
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
Import Qz561.
Import Qzf2.
Import Qz1 Qz67 Qzc Qz10 Qz157 Qz169 Qz167 Qz18 Qz80 Qz12f Qz14a Qzd4.
Import Qz159 Qz154 Qz4a Qz4f Qz50 Qz51 Qz4d Qz8f Qz8c Qz40 Qz5 Qz3 Qz156 Qz152 Qz68 Qz150 Qz1c Qzde Qz16a Qz86 Qz9d.
Import Qz16c.
Import Qz188.
Import Qz53e Qz51e Qz562 Qz304.
Import Qz14e Qz563 Qz564.
Import Qzd1 Qz565.
Import Qz51f.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Import Qz562 Qz564 Qz561 Qzf2 Qz156.
Import Parameters SourceSemantics.
Import Qz2f5 Qz566 Qz567 Qz188 Qz159 Qz527 Qz18 Qz4a.
Import Qz56a Qz56b Qz16c Qz153 Qz184.
Import Qz16d.
Import Qz16b Qz155 Qz53f Qz17e.
Import Qz189.
Import Qz65d Qz65e Qz56c Qz558 Qz559.
Import Qz502 Qz596 Qz65f Qz530.
Import Qz866 Qz595 Qzd9c Qzd9d Qzd92.
Theorem growing_linked_internal_ready {F} (s t:state 64 F) tab heap keys old order root size pos nl idx cap stride live tag p n d ret:
let count:=(pos+n2w 1)%w in
mapped s ->sourceBase<=w2n heap ->insertion_table_layout s tab keys old order count size stride cap ->
staged_journal s tab old order root(n2w size)pos nl cap live tag ->insertion_parent live tag(recorded_edge s old)root d p n ->
has_word s(strlit "t")tab ->has_word s(strlit "bit")d ->node_header s tab(n2w 0)idx cap stride ->heap_ptr_at s heap ->w2n heap<=w2n heap_limit ->
aligned 3 old ->aligned 3 order ->w2n order+(cap+1)*8<=w2n heap ->cap<w2n idx<=2*cap ->w2n nl<=cap ->
growth_fits cap stride ->allocated_growth_fits cap stride ->
evaluate(function_body guestFn_htab_new_internal,s)=(Some(panSem.Return ret),t) ->
ret=ValWord idx /\exists nodes ord,initialized_split t tab heap nodes ord root size stride pos idx nl n p d (2*cap) live tag /\ staged_journal t tab nodes ord root(n2w size)pos nl (2*cap) live tag.
Proof.
intros count M Base Layout (Stage & Links & Inverse) Par T Bit Head Hp Lim Al AO End Bound BL Fit Large Run.
pose proof Stage as (_ & (_ & _ & Bounds & _) & _);assert(Fresh:~live idx) by(intro L;specialize(Bounds idx L);lia).
assert(Dist:idx<>nl) by(intros ->;lia).
pose proof(proj1 M) as C.
change(evaluate(DecCall(strlit "n")One(strlit "htab_new_node")[Var Local(strlit "t")] internal_after_alloc,s)=(Some(panSem.Return ret),t)) in Run.
destruct(returned_bind_state _ _ _ _ _ _ _ _ Run) as (vs & pc & ls & sh & id & z & fin & Args & Look & Call & Tail & ->).
cbn [extra.OPT_MMAP eval] in Args;rewrite T in Args;injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "htab_new_node")=Some([(strlit "t",One)],(function_body guestFn_htab_new_node,One))) by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite C,Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st) in * end.
destruct(growing_journal_allocator entry z tab heap keys old order root size pos nl idx cap stride live tag p n d id M Base Layout Stage Par eq_refl Head Hp Lim Al AO End Bound BL Fit Large (conj Links Inverse) Call) as (-> & nodes & ord & Layout2 & Stage2 & Parent & Links2 & Inv2).
lazymatch type of Tail with evaluate(_,?st)=_=>set(pre:=st) in * end.
pose proof(next_leaf_layout pre tab heap nodes ord count size stride (2*cap) idx Layout2 ltac:(lia)) as Ready.
destruct(initialized_split_after_alloc pre fin tab heap nodes ord root size stride pos idx nl n p d (2*cap) live tag ret Ready Stage2 Parent Fresh Dist ltac:(lia) (bind_same _ _ _) ltac:(apply bind_other;[discriminate|exact T]) ltac:(apply bind_other;[discriminate|exact Bit]) Tail) as (Ret & Done).
split;[exact Ret|exists nodes,ord;split;[exact Done|]].
change(staged_journal fin tab nodes ord root(n2w size)pos nl (2*cap) live tag).
split;[exact(proj1(proj2 Done))|].
pose proof Ready as (Ranges & BI & Count & _ & _ & _ & _ & _ & _ & Ns & _).
destruct(initialize_internal_frame pre fin tab nodes ord idx (2*cap) d ret Ranges BI (bind_same _ _ _) ltac:(apply bind_other;[discriminate|exact T]) ltac:(apply bind_other;[discriminate|exact Bit]) Ns Tail) as(_ & _ & Header & Other & Order).
pose proof Stage2 as(_ & (Ordered & Top & B & _) & _).
assert(Field:forall i off,live i ->off<32 ->memory fin(node_field_word nodes i(n2w off))=memory pre(node_field_word nodes i(n2w off))).
{ intros i off V Small;apply Other;[exact(B i V)|congruence|exact Small]. }
split;[exact(relocated_journal_parents pre (memory fin) nodes nodes root (n2w size*n2w 8)%w live tag Links2 Ordered Top Field)|].
intros j J;change(w2n j<w2n count) in J;destruct(Inv2 j J) as(i & E & Leaf & Slot);exists i;split;[rewrite(Order j ltac:(lia));exact E|split;[exact Leaf|]].
unfold lookup_word;destruct Leaf as[(V & _)| ->].
- rewrite(Field i 16 V eq_refl);exact Slot.
- rewrite(Other nl 16 ltac:(lia) ltac:(congruence) ltac:(lia));exact Slot.
Qed.
End Qzd9e.

Module Qzd9f.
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
Import Qz6f4 Qz505.
Import Qz521 Qz159 Qzd83.
Import Qzd84 Qz527 Qz151 Qz4a.
Import Qzd85 Qzd86 Qz378.
Import Qzd87.
Import Qz864 Qz867 Qzd89 Qzd88.
Import Qzd8a Qzd8e Qzd8f Qzd90 Qzd8c.
Import Qzd91 Qzd95 Qz554 Qz556.
Theorem insert_parent_links m after nodes root bits live tag n p ni nl d:
journal_parent_links m nodes root bits live tag ->live root ->live n ->lookup_word m nodes n 0=p ->
~live ni ->~live nl ->ni<>nl ->ni<>n2w 0 ->nl<>n2w 0 ->d<>bits ->
(forall i off,live i ->tag i<>bits ->child_lane off ->live(lookup_word m nodes i off)) ->
(forall i,live i ->lookup_word after nodes i 0=reroute_parent n ni i(lookup_word m nodes i 0)) ->
lookup_word after nodes ni 0=p ->lookup_word after nodes nl 0=ni ->
(forall i off,live i ->tag i<>bits ->child_lane off ->
lookup_word after nodes i off=bypass_child n ni(lookup_word m nodes i off)) ->
((lookup_word after nodes ni 8=n /\lookup_word after nodes ni 16=nl) \/
(lookup_word after nodes ni 8=nl /\lookup_word after nodes ni 16=n)) ->
journal_parent_links after nodes (splice_root p ni root)bits(inserted_live live ni nl)(inserted_tag tag ni nl d bits).
Proof.
intros Old Root N Par FI FL Diff IZ LZ Internal Kids OldP NewP NewL Edge Branch;destruct Old as[NZ RootP Back Children Parent].
set(live':=inserted_live live ni nl);set(tag':=inserted_tag tag ni nl d bits).
assert(VI:live' ni) by(unfold live',inserted_live;auto).
assert(VL:live' nl) by(unfold live',inserted_live;auto).
assert(V:forall i,live i ->live' i) by(unfold live',inserted_live;auto).
assert(OT:forall i,live i ->tag' i=tag i) by(intros i L;unfold tag',inserted_tag;repeat destruct(decide _);subst;intuition).
assert(TI:tag' ni=d) by(unfold tag',inserted_tag;destruct(decide _);congruence).
assert(TL:tag' nl=bits) by(unfold tag',inserted_tag;repeat destruct(decide _);congruence).
assert(R0:p=n2w 0 <->n=root).
{ split;[intros Z;destruct(classical_dec(n=root)) as[Eq|D];[assumption|exfalso;apply(NZ p);[rewrite <-Par;exact(proj1(Parent n N D))|exact Z]]|congruence]. }
assert(Now:lookup_word after nodes n 0=ni) by(rewrite(OldP n N);unfold reroute_parent;destruct(bool_decide(n=n)) eqn:E;[reflexivity|assert(bool_decide(n=n)=true) by(apply bool_decide_spec;reflexivity);congruence]).
assert(Other:forall i,live i ->i<>n ->lookup_word after nodes i 0=lookup_word m nodes i 0)
by(intros i L D;rewrite(OldP i L);unfold reroute_parent;destruct(bool_decide(i=n)) eqn:E;[apply bool_decide_spec in E;contradiction|reflexivity]).
constructor.
- intros i [L|[->| ->]];auto.
- unfold splice_root;destruct(decide(p=n2w 0)) as[Z|Z];[congruence|rewrite Other;[exact RootP|exact Root|intro Eq;apply Z;apply R0;congruence]].
- intros i off [L|[->| ->]] Int Lane.
+ rewrite(OT i L) in Int;rewrite(Edge i off L Int Lane);set(c:=lookup_word m nodes i off).
assert(LC:live c) by exact(Kids i off L Int Lane);pose proof(Back i off L Int Lane) as B;fold c in B.
destruct(classical_dec(c=n)) as[Eq|D];[rewrite Eq,bypass_same,NewP;congruence|rewrite bypass_other by exact D;rewrite Other by assumption;exact B].
+ destruct Branch as[(A & B)|(A & B)];destruct Lane as[->| ->];rewrite ?A,?B;assumption.
+ contradiction.
- intros i [L|[->| ->]] Int.
+ rewrite(OT i L) in Int;rewrite(Edge i 8 L Int(or_introl eq_refl)),(Edge i 16 L Int(or_intror eq_refl)).
pose proof(Children i L Int);pose proof(Kids i 8 L Int(or_introl eq_refl));pose proof(Kids i 16 L Int(or_intror eq_refl)).
unfold bypass_child;destruct(bool_decide(lookup_word m nodes i 8=n)) eqn:A;destruct(bool_decide(lookup_word m nodes i 16=n)) eqn:B;
try(apply bool_decide_spec in A);try(apply bool_decide_spec in B);intro Eq;try congruence.
+ destruct Branch as[(A & B)|(A & B)];congruence.
+ contradiction.
- intros i [L|[->| ->]] Nonroot.
+ destruct(classical_dec(i=n)) as[->|D].
* rewrite Now;split;[exact VI|split;[congruence|destruct Branch as[(A & _)|(_ & B)];auto]].
* rewrite Other by assumption.
assert(IR:i<>root) by(intro X;unfold splice_root in Nonroot;destruct(decide(p=n2w 0)) as[Z|Z];[apply R0 in Z|];congruence).
destruct(Parent i L IR) as(Q & QI & E);set(q:=lookup_word m nodes i 0) in *.
split;[exact(V _ Q)|split;[rewrite OT by exact Q;exact QI|]].
rewrite(Edge q 8 Q QI(or_introl eq_refl)),(Edge q 16 Q QI(or_intror eq_refl));destruct E as[A|B];[left;rewrite A|right;rewrite B];apply bypass_other;exact D.
+ rewrite NewP;assert(D:p<>n2w 0) by(intro Eq;unfold splice_root in Nonroot;destruct(decide(p=n2w 0));congruence).
assert(NR:n<>root) by(intro Eq;apply D;apply R0;exact Eq).
destruct(Parent n N NR) as(Q & QI & E);rewrite Par in Q,QI,E.
split;[exact(V _ Q)|split;[rewrite OT by exact Q;exact QI|]].
rewrite(Edge p 8 Q QI(or_introl eq_refl)),(Edge p 16 Q QI(or_intror eq_refl));destruct E as[A|B];[left;rewrite A|right;rewrite B];apply bypass_same.
+ rewrite NewL;split;[exact VI|split;[congruence|destruct Branch as[(_ & B)|(A & _)];auto]].
Qed.
End Qzd9f.

Module Qzda0.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Qz150 Qz1 Qz14a Qz159 Qz14e Qz183 Qz151 Qzd89 Qz866 Qz52c Qz55e Qz55c Qz555 Qz54c Qz51e Qzd91 Qzd8c Qzd9f Qzd95 Qzd8a Qz554 Qz556 Qz505.
Open Scope N_scope.

Lemma published_child left right n ni off :
left<>right -> (left=n \/ right=n) ->child_lane off ->
(if decide(off=publish_offset left n) then ni else if decide(off=8) then left else right)
=bypass_child n ni (if decide(off=8) then left else right).
Proof.
intros Dist Side [->| ->];unfold publish_offset,bypass_child;
repeat destruct(decide _);repeat destruct(bool_decide _) eqn:H;try reflexivity;
repeat match goal with H:bool_decide _=true |- _=>apply bool_decide_spec in H
|H:bool_decide ?P=false |- _=>assert(~P) by(intro E;apply (proj2(bool_decide_spec P)) in E;congruence);clear H end;
intuition congruence.
Qed.

Theorem installed_journal_parent_links {F}(s t:state 64 F) tab nodes order cap root bits live tag n p ni nl d ret :
array_ranges tab nodes order cap ->w2n ni<=cap ->w2n nl<=cap ->
journal_parent_links(memory s) nodes root bits live tag ->ordered_nodes s nodes bits live tag ->
live root -> live n ->lookup_word(memory s)nodes n 0=p ->
(forall i,live i ->w2n i<=cap) -> ~live ni -> ~live nl -> ni<>nl ->ni<>n2w 0 ->nl<>n2w 0 ->d<>bits ->
has_word s(strlit "t")tab -> eval s(table_arg 40)=Some(ValWord nodes) ->
has_word s(strlit "ni")ni ->has_word s(strlit "nl")nl ->has_word s(strlit "n")n ->has_word s(strlit "p")p ->
evaluate(insertion_relink,s)=(Some(panSem.Return ret),t) ->
journal_parent_links(memory t) nodes (splice_root p ni root) bits (inserted_live live ni nl)(inserted_tag tag ni nl d bits).
Proof.
intros Range BI BL Links Tree Root N Parent Bound FI FL IL IZ LZ D T Read I L Sub P Run.
pose proof Links as [NZ RootP Back Dist Up].
assert(Pvalid:p=n2w 0 \/ live p).
{ destruct(classical_dec(n=root)) as[->|Other];[left;congruence|right;rewrite <-Parent;exact(proj1(Up n N Other))]. }
assert(BP:w2n p<=cap) by(destruct Pvalid as[->|V];[apply N.le_0_l|exact(Bound _ V)]).
assert(IP:ni<>p) by(destruct Pvalid;intuition congruence).
assert(BN:=Bound n N).
destruct(installed_split_links s t tab nodes order cap ni nl n p ret Range BI BL BN BP IL ltac:(congruence) ltac:(congruence) IP T Read I L Sub P Run)
as(A & B & C & Branch & _).
assert(Convert:forall i off v,node_link t nodes i off v -> lookup_word(memory t)nodes i off=v)
by(intros i off v E;unfold node_link,lookup_word in *;rewrite E;reflexivity).
apply(insert_parent_links (memory s) (memory t) nodes root bits live tag n p ni nl d);try assumption.
- intros i off V Int [->| ->];destruct(Tree i V) as(_ & _ & Children);
destruct(Children Int) as(l & h & Left & Right & LL & HH & _);
first[rewrite(read_valid_lookup_field _ _ _ _ _ Left);exact LL|rewrite(read_valid_lookup_field _ _ _ _ _ Right);exact HH].
- intros i V;unfold reroute_parent;destruct(bool_decide(i=n)) eqn:Eq.
+ apply bool_decide_spec in Eq;subst i;exact(Convert _ _ _ C).
+ assert(Ne:i<>n) by(intro E;apply(proj2(bool_decide_spec _)) in E;congruence).
unfold lookup_word;rewrite(split_parent_preserved s t tab nodes order cap ni nl n p ret i Range BI BL BN BP (Bound i V) ltac:(congruence) ltac:(congruence) Ne T Read I L Sub P Run);reflexivity.
- exact(Convert _ _ _ A).
- exact(Convert _ _ _ B).
- intros i off V Int Lane.
destruct(classical_dec(i=p)) as[->|Other].
+ assert(Nonzero:=NZ p V).
assert(NR:n<>root) by(intro E;subst n;congruence).
destruct(Up n N NR) as(_ & _ & Edge);rewrite Parent in Edge.
destruct(Tree p V) as(_ & _ & Kids);destruct(Kids Int) as(l & h & Left & Right & _).
pose proof(read_valid_lookup_field _ _ _ _ _ Left) as Lo;pose proof(read_valid_lookup_field _ _ _ _ _ Right) as Hi.
rewrite Lo,Hi in Edge;pose proof(Dist p V Int) as Ne;rewrite Lo,Hi in Ne.
pose proof(proj2(insertion_parent_edges s t tab nodes order cap ni nl n p l ret Range BI BL BN BP ltac:(congruence) Nonzero T Read I L Sub P Left Run) off Lane) as Write.
pose proof(published_child l h n ni off Ne Edge Lane) as Eq.
assert(At:lookup_word(memory s)nodes p off=if decide(off=8) then l else h).
{ destruct Lane as[->| ->];[exact Lo|exact Hi]. }
rewrite At. unfold lookup_word at 1;rewrite Write.
destruct(decide(off=publish_offset l n));[exact Eq|rewrite <-At in Eq|-*;exact Eq].
+ assert(Small:off<32) by(destruct Lane;subst;lia).
assert(Nonzero:off<>0) by(destruct Lane;subst;lia).
assert(Diff:lookup_word(memory s)nodes i off<>n) by(intro E;pose proof(Back i off V Int Lane);rewrite E,Parent in H;congruence).
rewrite bypass_other by exact Diff;unfold lookup_word;rewrite(split_field_preserved s t tab nodes order cap ni nl n p ret i off Range BI BL BN BP (Bound i V) Small Nonzero (or_intror(conj (fun E:i=ni=>FI (eq_rect i live V ni E)) Other)) T Read I L Sub P Run);reflexivity.
- destruct Branch as[(X & Y)|(X & Y)];[right|left];split;apply Convert;assumption.
Qed.
End Qzda0.

Module Qzda1.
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
Import Qz159 Qz154 Qz4a Qz4f Qz50 Qz51 Qz4d Qz8f Qz8c Qz40 Qz5 Qz3 Qz156 Qz152 Qz68 Qz150 Qz1c Qzde Qz16a Qz86 Qz9d.
Import Qz155 Qz9e Qz169 Qz16b Qz16c.
Import Qz16d.
Import Qz17e Qz183.
Import Qz14e Qz153.
Import Qz184 Qz186.
Import Qz187 Qz188.
Import Qz19.

Import Qz512 Qz505 Qz528.
Import Qz52c Qz531.
Import Qz527 Qz151 Qz51e.
Import Qz54c Qz54d Qz54e.
Import Qz54f.
Import Qz556 Qz554 Qz558 Qz559 Qz55e.
Import Qzda0 Qz55f Qzd9b Qzd91 Qzd8d Qz866 Qzd89.
Theorem general_splice_linked {F} (s t:state 64 F) tab nodes order keys size stride cap root count ni nl n p d live tag ret:
let bits:=(n2w size*n2w 8)%w in
leaf_array_layout s tab ni size stride keys nodes order count cap ->leaf_table_slot s tab 56 root ->
rollback_tree s nodes root bits cap live tag ->journal_parent_links(memory s)nodes root bits live tag ->
w2n nl<=cap ->ni<>nl ->ni<>n2w 0 ->nl<>n2w 0 ->~live ni ->~live nl ->live n ->
insertion_parent live tag(recorded_edge s nodes) root d p n ->w2n d<w2n(tag n) ->
valid_field s nodes ni 24 d ->valid_field s nodes nl 24 bits ->w2n(node_word s nodes nl 16)<=cap ->
memaddrs s(node_field_word nodes ni(n2w 8)) ->memaddrs s(node_field_word nodes ni(n2w 16)) ->
(forall j,w2n j<w2n count ->exists i,memory s(order_slot order j)=Word i /\((live i /\ tag i=bits) \/i=nl) /\ lookup_word(memory s)nodes i 16=j) ->
has_word s(strlit "t")tab ->has_word s(strlit "ni")ni ->has_word s(strlit "nl")nl ->has_word s(strlit "n")n ->has_word s(strlit "p")p ->
evaluate(insertion_relink,s)=(Some(panSem.Return ret),t) ->
linked_journal_table t tab nodes order(splice_root p ni root)(n2w size)count cap(inserted_live live ni nl)(inserted_tag tag ni nl d bits).
Proof.
intros bits Lay Root Tree Links BL IL IZ LZ FI FL N Par Strict TI TL Ord D8 D16 Entries T I L Sub P Run.
pose proof Tree as (Ordered & Top & Bound & _);pose proof Ordered as OrderInfo.
pose proof Lay as (Range & BI & Size & _ & _ & _ & _ & _ & _ & Ns & _).
pose proof(header_read_at _ _ _ _ T(proj1 Ns)(proj2 Ns)) as Read.
pose proof Links as [NZ RootP Back Different Parent].
assert(Upper:=proj1(proj2(Ordered n N))).
assert(D:d<>bits) by(intro Eq;rewrite Eq in Strict;lia).
assert(Old:lookup_word(memory s)nodes n 0=p).
{ destruct Par as[(-> & ->)|(V & Cut & [Left|Right])];[exact RootP| |].
- assert(B:=Back p 8 V ltac:(intro Eq;rewrite Eq in Cut;lia) (or_introl eq_refl)).
unfold lookup_word,node_link in *;rewrite Left in B;exact B.
- assert(B:=Back p 16 V ltac:(intro Eq;rewrite Eq in Cut;lia) (or_intror eq_refl)).
unfold lookup_word,node_link in *;rewrite Right in B;exact B. }
split.
- apply(general_splice_indexed s t tab nodes order keys size stride cap root count ni nl n p d live tag ret);
try assumption. intros j J;destruct(Entries j J) as(i & Cell & V & Pos);exists i;tauto.
- split.
+ exact(installed_journal_parent_links s t tab nodes order cap root bits live tag n p ni nl d ret Range BI BL Links Ordered Top N Old Bound FI FL IL IZ LZ D T Read I L Sub P Run).
+ assert(Cases:p=n2w 0 \/ (live p /\ tag p<>bits)).
{ destruct Par as[(Z & _)|(V & Cut & _)];[auto|right;split;[exact V|intro E;rewrite E in Cut;lia]]. }
assert(BP:w2n p<=cap) by(destruct Cases as[->|(V & _)];[apply N.le_0_l|exact(Bound _ V)]).
intros j J;destruct(Entries j J) as(i & Cell & Kind & Pos).
assert(Live:inserted_live live ni nl i) by(unfold inserted_live;tauto).
assert(Tag:inserted_tag tag ni nl d bits i=bits)
by(unfold inserted_tag;repeat destruct(decide _);intuition congruence).
assert(BoundI:w2n i<=cap) by(destruct Kind as[(V & _)| ->];auto).
assert(Other:i<>ni /\ i<>p).
{ destruct Kind as[(V & It)| ->];[pose proof(NZ i V)|];destruct Cases as[Z|(PV & PT)];split;intuition congruence. }
exists i;rewrite(relink_order_frame s t tab nodes order cap ni nl n p ret j Range BI BL (Bound n N) BP ltac:(lia) T Read I L Sub P Run).
split;[exact Cell|split;[exact Live|split;[exact Tag|]]].
unfold lookup_word in *;rewrite(split_field_preserved s t tab nodes order cap ni nl n p ret i 16 Range BI BL (Bound n N) BP BoundI eq_refl ltac:(discriminate) (or_intror Other) T Read I L Sub P Run);exact Pos.
Qed.
End Qzda1.

Module Qzda2.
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
Import Qz561.
Import Qzf2.
Import Qz1 Qz67 Qzc Qz10 Qz157 Qz169 Qz167 Qz18 Qz80 Qz12f Qz14a Qzd4.
Import Qz159 Qz154 Qz4a Qz4f Qz50 Qz51 Qz4d Qz8f Qz8c Qz40 Qz5 Qz3 Qz156 Qz152 Qz68 Qz150 Qz1c Qzde Qz16a Qz86 Qz9d.
Import Qz16c.
Import Qz188.
Import Qz53e Qz51e Qz562 Qz304.
Import Qz14e Qz563 Qz564.
Import Qzd1 Qz565.
Import Qz51f.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Import Qz562 Qz564 Qz561 Qzf2 Qz156.
Import Parameters SourceSemantics.
Import Qz2f5 Qz566 Qz567 Qz188 Qz159 Qz527 Qz18 Qz4a.
Import Qz56a Qz56b Qz16c Qz153 Qz184.
Import Qz16d.
Import Qz16b Qz155 Qz53f Qz17e.
Import Qz189.
Import Qz65d Qz65e Qz56c Qz558 Qz559.
Import Qz502 Qz596 Qz65f Qz530.
Import Qz183 Qz54d Qz66b Qz55f Qz554 Qz556.
Import Qzd9c Qzd9e Qzda1 Qzd9b.
Theorem growing_linked_splice {F} (s t:state 64 F) tab heap keys old order root size pos nl idx cap stride live tag p n d ret:
let count:=(pos+n2w 1)%w in
mapped s ->sourceBase<=w2n heap ->insertion_table_layout s tab keys old order count size stride cap ->
staged_journal s tab old order root(n2w size)pos nl cap live tag ->insertion_parent live tag(recorded_edge s old)root d p n ->
has_word s(strlit "t")tab ->has_word s(strlit "d")d ->has_word s(strlit "nl")nl ->has_word s(strlit "n")n ->has_word s(strlit "p")p ->node_header s tab(n2w 0)idx cap stride ->heap_ptr_at s heap ->w2n heap<=w2n heap_limit ->
aligned 3 old ->aligned 3 order ->w2n order+(cap+1)*8<=w2n heap ->cap<w2n idx<=2*cap ->w2n nl<=cap ->
w2n pos<=cap ->nl<>n2w 0 ->(forall i,live i ->i<>n2w 0) ->~live nl ->live n ->w2n d<w2n(tag n) ->
growth_fits cap stride ->allocated_growth_fits cap stride ->
evaluate(insertion_internal,s)=(Some(panSem.Return ret),t) ->
exists nodes ord,linked_journal_table t tab nodes ord(splice_root p idx root)(n2w size)count (2*cap)(inserted_live live idx nl)(inserted_tag tag idx nl d(n2w size*n2w 8)%w).
Proof.
intros count M Base Lay Stage Par T Bit L N P Head Hp Lim Al AO End Bound BL Pos LZ NZ Free Sub Strict Fit Large Run.
pose proof (proj1 Stage) as (_ & (_ & _ & Bounds & _) & _);assert(Fresh:~live idx) by(intro V;specialize(Bounds idx V);lia).
assert(IZ:idx<>n2w 0) by(intro E;rewrite E in Bound;change(cap<0<=2*cap) in Bound;lia).
pose proof(proj1 M) as Code.
change insertion_internal with (DecCall(strlit "ni")One(strlit "htab_new_internal")[Var Local(strlit "t");Var Local(strlit "d")]insertion_relink) in Run.
destruct(returned_bind_state _ _ _ _ _ _ _ _ Run) as (vs & pc & ls & sh & id & z & fin & Args & Look & Call & Tail & ->).
cbn [extra.OPT_MMAP eval] in Args;rewrite T,Bit in Args;injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "htab_new_internal")=Some([(strlit "t",One);(strlit "bit",One)],(function_body guestFn_htab_new_internal,One))) by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite Code,Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st) in * end.
destruct(growing_linked_internal_ready entry z tab heap keys old order root size pos nl idx cap stride live tag p n d id M Base Lay Stage Par eq_refl eq_refl Head Hp Lim Al AO End Bound BL Fit Large Call) as (-> & moved & ord & (Layout & (Root & Tree & Leaf & Back & Entries) & Parent & Internal & D8 & D16) & (_ & Links & Inverse)).
lazymatch type of Tail with evaluate(_,?st)=_=>set(pre:=st) in * end.
exists moved,ord;change(linked_journal_table fin tab moved ord(splice_root p idx root)(n2w size)count (2*cap)(inserted_live live idx nl)(inserted_tag tag idx nl d(n2w size*n2w 8)%w)).
apply(general_splice_linked pre fin tab moved ord heap size stride (2*cap) root count idx nl n p d live tag ret Layout Root Tree Links ltac:(lia) ltac:(intro E;rewrite E in Bound;lia) IZ LZ Fresh Free Sub Parent Strict Internal Leaf).
- change(w2n(node_word z moved nl 16)<=2*cap);rewrite(link_value _ _ _ _ _ Back);lia.
- exact D8.
- exact D16.
- exact Inverse.
- apply bind_other;[discriminate|exact T].
- apply bind_same.
- apply bind_other;[discriminate|exact L].
- apply bind_other;[discriminate|exact N].
- apply bind_other;[discriminate|exact P].
- exact Tail.
Qed.
End Qzda2.

Module Qzda3.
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
Import Qz159 Qz154 Qz4a Qz4f Qz50 Qz51 Qz4d Qz8f Qz8c Qz40 Qz5 Qz3 Qz156 Qz152 Qz68 Qz150 Qz1c Qzde Qz16a Qz86 Qz9d.
Import Qz155 Qz9e Qz169 Qz16b Qz16c.
Import Qz16d.
Import Qz17e Qz183.
Import Qz14e Qz153.
Import Qz184 Qz186.
Import Qz187 Qz188.
Import Qz19.

Import Qz512 Qz505 Qz528.
Import Qz52c Qz531.
Import Qz527 Qz151 Qz51e.
Import Qz54c Qz54d Qz54e.
Import Qz54f.
Import Qz52d Qz550.
Import Qz551 Qz530 Qz513 Qz50f Qz514 Qz189.
Import Qz552 Qz55f Qz554 Qz556 Qz560 Qz558 Qz559.
Import alignment.
Import Parameters.
Import Qz56c.
Import Qz866 Qzd92 Qzd9c Qzda2 Qzd9b Qz51e.
Theorem last_fresh_pair_journal {F} (s t:state 64 F) tab heap keys nodes order pos size stride cap root next n p d live tag value ret:
let ni:=(next+n2w 1)%w in let count:=(pos+n2w 1)%w in let bits:=(n2w size*n2w 8)%w in
insertion_table_layout s tab keys nodes order pos size stride cap ->
linked_journal_table s tab nodes order root(n2w size)pos cap live tag ->
node_header s tab(n2w 0)next cap stride ->w2n next=cap ->sourceBase<=w2n heap ->heap_ptr_at s heap ->w2n heap<=w2n heap_limit ->aligned 3 nodes ->aligned 3 order ->w2n order+(cap+1)*8<=w2n heap ->growth_fits cap stride ->allocated_growth_fits cap stride ->w2n pos<cap ->next<>n2w 0 ->
(forall i,live i ->i<>n2w 0) ->~live next ->live n ->
insertion_parent live tag(recorded_edge s nodes)root d p n ->w2n d<w2n(tag n) ->
mapped s ->has_word s(strlit "t")tab ->has_word s(strlit "d")d ->
FLOOKUP(locals s)(strlit "value")=Some(Val value) ->has_word s(strlit "n")n ->has_word s(strlit "p")p ->
evaluate(insertion_allocations,s)=(Some(panSem.Return ret),t) ->
exists moved ord,linked_journal_table t tab moved ord(splice_root p ni root)(n2w size)count (2*cap)(inserted_live live ni next)(inserted_tag tag ni next d bits).
Proof.
intros ni count bits Lay ((Ranges & _ & _ & _ & _ & _ & Root & Tree & Index) & Links & Items) Head AtCap Base Hp Lim AN AO End Fit Large Pos LZ NZ Free Sub Par Strict M T Bit V N P Run.
change insertion_allocations with (DecCall(strlit "nl")One(strlit "htab_new_leaf")[Var Local(strlit "t");Var Local(strlit "key");Var Local(strlit "value")]insertion_internal) in Run.
destruct(returned_bind_state _ _ _ _ _ _ _ _ Run) as (vs & pc & ls & sh & id & z & fin & Args & Look & Call & Tail & ->).
cbn [extra.OPT_MMAP eval] in Args;rewrite T,V in Args;destruct(FLOOKUP(locals s)(strlit "key"));[injection Args as <-|discriminate Args].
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
assert(Full:staged_journal pre tab nodes order root(n2w size)pos next cap live tag).
{ split;[exact Stage|split;[exact(relocated_journal_parents s (memory pre) nodes nodes root bits live tag Links (proj1 Tree) (proj1(proj2 Tree)) Field)|]].
intros j J;change(w2n j<w2n count) in J;destruct(N.lt_ge_cases(w2n j)(w2n pos)) as [Prior|Last].
+ destruct(Items j Prior) as(i & E & Valid & Tag' & Position);exists i;split;[change(memory pre) with (memory z);rewrite(Entries j Prior);exact E|].
split;[left;auto|unfold lookup_word;rewrite(Field i 16 Valid eq_refl);exact Position].
+ assert(Eq:j=pos) by(apply word_eq_w2n;lia);subst j;exists next;split;[exact E1|split;[right;reflexivity|]].
unfold lookup_word,node_link in *;change(memory pre) with (memory z);rewrite Back;reflexivity. }
assert(Map:mapped pre) by exact(mapped_preserved _ _ _ _ Call M).
assert(Hp2:heap_ptr_at pre heap) by(change(heap_ptr_at z heap);unfold heap_ptr_at;rewrite Gl;exact Hp).
change(exists moved ord,linked_journal_table fin tab moved ord(splice_root p ni root)(n2w size)count (2*cap)(inserted_live live ni next)(inserted_tag tag ni next d bits)).
exact(growing_linked_splice pre fin tab heap keys nodes order root size pos next ni cap stride live tag p n d ret Map Base Layout Full Pr
ltac:(apply bind_other;[discriminate|exact T]) ltac:(apply bind_other;[discriminate|exact Bit]) (bind_same _ _ _) ltac:(apply bind_other;[discriminate|exact N]) ltac:(apply bind_other;[discriminate|exact P]) Next Hp2 Lim AN AO End ltac:(lia) B ltac:(lia) LZ NZ Free Sub Strict Fit Large Tail).
Qed.
End Qzda3.

Module Qzda4.
Import Base Classical.
Import words.
Import panSem.
Import Qzd9b Qz527 Qz184 Qzd89 Qz151 Qz582 Qz554 Qz556 Qz581 Qz866.
Open Scope N_scope.




Definition routed_linked {F} (s:state 64 F) tab keys nodes order root size stride pos cap live tag :=
routed_index s tab nodes order root size pos cap live tag(fun i=>slot_address keys i stride) /\
linked_journal_table s tab nodes order root(n2w size)pos cap live tag.
End Qzda4.

Module Qzda5.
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
Import Qz54b Qz5a1.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz159 Qz154 Qz4a Qz4f Qz50 Qz51 Qz4d Qz8f Qz8c Qz40 Qz5 Qz3 Qz156 Qz152 Qz68 Qz150 Qz1c Qzde Qz16a Qz86 Qz9d.
Import Qz155 Qz9e Qz169 Qz16b Qz16c.
Import Qz16d.
Import Qz17e Qz183.
Import Qz14e Qz153.
Import Qz184 Qz186.
Import Qz187 Qz188.
Import Qz19.

Import Qz512 Qz505 Qz528.
Import Qz52c Qz531.
Import Qz527 Qz151 Qz51e.
Import Qz54c Qz54d Qz54e.
Import Qz54f.
Import Qz52d Qz550.
Import Qz551 Qz530 Qz513 Qz50f Qz514 Qz189.
Import Qz552 Qz55f Qz554 Qz556 Qz560 Qz558 Qz559.
Import alignment.
Import Parameters.
Import Qz56c.
Import Qz5a2 Qz592 Qz581 Qz549 Qz54a Qz582.
Import Qz16b Qz16c.
Import Qz666 Qz5ae Qz5a4.
Import Qz66a.
Import Qzda3 Qzda4 Qzd9b Qz51e.
Definition linked_ready {F} (s:state 64 F) tab keys nodes order size stride cap pos next :=
fresh_layout s tab keys nodes order pos size stride cap next /\ exists root live tag,
routed_linked s tab keys nodes order root size stride pos cap live tag /\ forall i,live i ->0<w2n i<w2n next.
End Qzda5.

Module Qzda6.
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
Import Qz606 Qzda5 Qzda4 Qz5ba.
Definition linked_access_table {F}(s:state 64 F) tab cap keys nodes order pos next:=
linked_ready s tab keys nodes order 20 24 cap pos next /\backed_arrays s keys nodes order cap /\2<=cap /\0<w2n next<=cap+1 /\w2n pos<=cap /\w2n next=2*w2n pos /\exists half,cap=2*half.
End Qzda6.

Module Qzda7.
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
Import Qz526 Qz521 Qz51e Qz508.
Import Qz18c Qz527 Qz584 Qz583 Qz18b Qz152.
Import Qz52c Qz589 Qzd9b Qzd91 Qzd8d Qz866 Qzd89.
Lemma update_existing_linked {F} (s t:state 64 F) tab nodes order root bytes count cap live tag idx value ret :
linked_journal_table s tab nodes order root bytes count cap live tag ->
live idx ->tag idx=(bytes*n2w 8)%w ->
has_word s(strlit "t")tab ->has_word s(strlit "leaf")idx ->eval s(Var Local(strlit "value"))=Some(Val value) ->
evaluate(update_existing,s)=(Some(panSem.Return ret),t) ->
linked_journal_table t tab nodes order root bytes count cap live tag.
Proof.
intros (Index & Links & Items) Li Tag T I V Run.
split;[exact(update_existing_indexed s t tab nodes order root bytes count cap live tag idx value ret Index Li Tag T I V Run)|].
pose proof Index as ((Lo & NR & OR) & Cap & Len & Count & Ns & Ord & Root & (Tree & Top & Bound & _) & _).
pose proof(header_read_at _ _ _ _ T (proj1 Ns)(proj2 Ns)) as Read.
destruct(update_existing_footprint _ _ _ _ _ _ Read I V Run) as(_ & Mem).
assert(Field:forall i off,live i ->off<32 ->(off<>8 \/tag i<>(bytes*n2w 8)%w) ->
lookup_word(memory t)nodes i off=lookup_word(memory s)nodes i off).
{ intros i off L Small Diff;unfold lookup_word;rewrite Mem;[reflexivity|].
intro Eq;destruct(node_address_unique nodes order cap i idx off 8 NR (Bound i L) (Bound idx Li) Small eq_refl Eq);intuition congruence. }
assert(Zero:0<>8) by discriminate.
assert(Sixteen:16<>8) by discriminate.
destruct Links as[NZ RP Back Dist Parent];split.
- constructor.
+ exact NZ.
+ rewrite(Field root 0 Top eq_refl (or_introl Zero));exact RP.
+ intros i off L Int Lane;assert(Small:off<32) by(destruct Lane;subst;lia).
rewrite(Field i off L Small (or_intror Int)).
destruct(Tree i L) as(_ & _ & Kids);destruct(Kids Int) as(l & h & A & B & LL & HH & _).
assert(Child:live(lookup_word(memory s)nodes i off)).
{ destruct Lane as[->| ->];[rewrite(read_valid_lookup_field _ _ _ _ _ A);exact LL|rewrite(read_valid_lookup_field _ _ _ _ _ B);exact HH]. }
rewrite(Field _ 0 Child eq_refl (or_introl Zero));exact(Back i off L Int Lane).
+ intros i L Int;rewrite(Field i 8 L eq_refl (or_intror Int)),(Field i 16 L eq_refl (or_intror Int));exact(Dist i L Int).
+ intros i L Ne;cbv zeta;rewrite(Field i 0 L eq_refl (or_introl Zero)).
destruct(Parent i L Ne) as(P & Internal & Edge);rewrite(Field _ 8 P eq_refl (or_intror Internal)),(Field _ 16 P eq_refl (or_intror Internal));auto.
- intros j Below;destruct(Items j Below) as(i & Entry & L & It & Pos).
exists i;rewrite(Field i 16 L eq_refl (or_introl Sixteen)).
split;[|auto];rewrite Mem;[exact Entry|];intro Eq;apply(f_equal w2n) in Eq.
assert(Fit:w2n nodes+(cap+1)*32<=dimword 64) by(pose proof(w2n_lt order);lia).
rewrite(order_slot_unsigned order j cap OR ltac:(lia)),(bounded_node_field nodes idx(n2w 8) cap Fit (Bound idx Li) ltac:(reflexivity)) in Eq.
change(w2n order+w2n j*8=w2n nodes+w2n idx*32+8) in Eq;pose proof(Bound idx Li);lia.
Qed.
End Qzda7.

Module Qzda8.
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
Import Qz54b.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz159 Qz154 Qz4a Qz4f Qz50 Qz51 Qz4d Qz8f Qz8c Qz40 Qz5 Qz3 Qz156 Qz152 Qz68 Qz150 Qz1c Qzde Qz16a Qz86 Qz9d.
Import Qz155 Qz9e Qz169 Qz16b Qz16c.
Import Qz16d.
Import Qz17e Qz183.
Import Qz14e Qz153.
Import Qz184 Qz186.
Import Qz187 Qz188.
Import Qz19.

Import Qz512 Qz505 Qz528.
Import Qz52c Qz531.
Import Qz527 Qz151 Qz51e.
Import Qz54c Qz54d Qz54e.
Import Qz54f.
Import Qz52d Qz550.
Import Qz551 Qz530 Qz513 Qz50f Qz514 Qz189.
Import Qz552 Qz55f Qz554 Qz556 Qz560 Qz558 Qz559.
Import alignment.
Import Parameters.
Import Qz56c.

Import Qz573 Qz572 Qz549 Qz56f Qz182 Qz32 Qz53d Qz18a Qz2d.
Import Qz582 Qz581 Qz17f Qz18c Qz54 Qz590.
Import Qz591 Qz524 Qz14b Qz166 Qz153 Qz53c.
Import Qz54a.

Import Qz5b9 Qz58a Qz5a6 Qz5a4 Qz5ae.
Import Qzda4 Qzda5 Qzda7 Qzd9b.
Definition growing_linked_result {F}(t:state 64 F) tab heap keys nodes order size stride cap pos next:=
linked_ready t tab keys nodes order size stride cap pos next \/exists ns ord,
linked_ready t tab heap ns ord size stride (2*cap)(pos+n2w 1)%w((next+n2w 1)+n2w 1)%w /\table_array_storage t tab (2*cap).
Import Qz5ad.
End Qzda8.

Module Qzda9.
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
Import Qz54b Qz5a1.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz159 Qz154 Qz4a Qz4f Qz50 Qz51 Qz4d Qz8f Qz8c Qz40 Qz5 Qz3 Qz156 Qz152 Qz68 Qz150 Qz1c Qzde Qz16a Qz86 Qz9d.
Import Qz155 Qz9e Qz169 Qz16b Qz16c.
Import Qz16d.
Import Qz17e Qz183.
Import Qz14e Qz153.
Import Qz184 Qz186.
Import Qz187 Qz188.
Import Qz19.

Import Qz512 Qz505 Qz528.
Import Qz52c Qz531.
Import Qz527 Qz151 Qz51e.
Import Qz54c Qz54d Qz54e.
Import Qz54f.
Import Qz52d Qz550.
Import Qz551 Qz530 Qz513 Qz50f Qz514 Qz189.
Import Qz552 Qz55f Qz554 Qz556 Qz560 Qz558 Qz559.
Import alignment.
Import Parameters.
Import Qz56c.
Import Qz5a2 Qz592 Qz581 Qz549 Qz54a Qz582.
Import Qz16b Qz16c.
Import Qz666 Qz5ae Qz5a4.
Import Qz66a.
Import Qzda3 Qzda4 Qzd9b Qz51e.
Import Qz66e Qzda5 Qzda8 Qzda7 Qz590 Qz5ad.
Theorem resident_linked_pair_ready {F} (s t:state 64 F) tab heap keys nodes order pos size stride lanes cap root next n p d live tag key witness side value ret:
let ni:=(next+n2w 1)%w in let count:=(pos+n2w 1)%w in let bits:=(n2w size*n2w 8)%w in let stored:=fun i=>slot_address keys i stride in
insertion_table_layout s tab keys nodes order pos size stride cap ->
linked_journal_table s tab nodes order root(n2w size)pos cap live tag ->
node_header s tab(n2w 0)next cap stride ->w2n next=cap ->w2n pos<cap ->next<>n2w 0 ->
(forall i,live i ->i<>n2w 0) ->~live ni ->~live next ->live n ->
insertion_parent live tag(recorded_edge s nodes)root d p n ->w2n d<w2n(tag n) ->
split_key_facts s nodes bits live tag stored n witness d side ->key_bit s key d=Some side ->
(forall q,w2n q<w2n d ->key_bit s key q=key_bit s(stored witness)q) ->
heap_ptr_at s heap ->w2n heap<=w2n heap_limit ->sourceBase<=w2n keys ->aligned 3 keys ->aligned 3 nodes ->aligned 3 order ->aligned 3 heap ->
w2n order+(cap+1)*8<=w2n heap ->stride=8*lanes ->2<=cap ->resident_table_query tab heap keys nodes order cap stride key size ->has_word s(strlit "key")key ->
mapped s ->has_word s(strlit "t")tab ->has_word s(strlit "d")d ->
FLOOKUP(locals s)(strlit "value")=Some(Val value) ->has_word s(strlit "n")n ->has_word s(strlit "p")p ->
evaluate(insertion_allocations,s)=(Some(panSem.Return ret),t) ->
exists ns ord,linked_ready t tab heap ns ord size stride (2*cap) count(ni+n2w 1)%w.
Proof.
intros ni count bits stored Lay Journal Head Room Pos LZ NZ Fresh Free Sub Par Strict Facts Query Earlier Hp Lim KB Ak An Ao Ah End Str Min Sep K M T Bit V N P Run.
pose proof(proj1 Journal) as Index.
destruct(resident_pair_routed s t tab heap keys nodes order pos size stride lanes cap root next n p d live tag key witness side value ret Lay Index Head Room Pos LZ NZ Fresh Free Sub Par Strict Facts Query Earlier Hp Lim KB Ak An Ao Ah End Str Min Sep K M T Bit V N P Run) as(ns & ord & Routed).
pose proof Index as(Ranges & _ & _ & _ & _ & _ & _ & (_ & _ & Bounds & _) & _).
assert(BN:w2n n<=cap) by exact(Bounds n Sub).
assert(BP:w2n p<=cap) by(destruct Par as[(-> & _)|(Valid & _)];[apply N.le_0_l|exact(Bounds p Valid)]).
destruct(internal_growth_pair_layout s t tab heap keys nodes order pos size stride cap next n p d value ret (conj Lay Head) Hp ltac:(destruct Ranges as(A & B & _);lia) Lim Min Room Pos BN BP M T Bit V N P Run) as(nodes2 & order2 & Layout).
pose proof Layout as((_ & _ & _ & _ & _ & _ & _ & _ & (_ & NPtr) & _ & (_ & OPtr)) & _).
pose proof Routed as((_ & _ & _ & _ & (_ & N2) & (_ & O2) & _) & _).
rewrite NPtr in N2;injection N2 as <-;rewrite OPtr in O2;injection O2 as <-.
pose proof Lay as(_ & KL & KR & _ & Width & _).
assert(Fits:growth_fits cap stride /\allocated_growth_fits cap stride).
{ unfold growth_fits,allocated_growth_fits;split;intros j [->|[->| ->]];change(dimword 64) with 18446744073709551616;pose proof Ranges as(HL & NR & OR2);change(w2n heap_limit) with 2952790016 in OR2;nia. }
destruct(last_fresh_pair_journal s t tab heap keys nodes order pos size stride cap root next n p d live tag value ret Lay Journal Head Room ltac:(destruct Ranges as(_ & NR & _);lia) Hp Lim An Ao End (proj1 Fits)(proj2 Fits) Pos LZ NZ Free Sub Par Strict M T Bit V N P Run) as(ns1 & od1 & J).
pose proof(proj1 J) as(_ & _ & _ & _ & [_ NP] & [_ OP] & _).
rewrite NPtr in NP;injection NP as <-;rewrite OPtr in OP;injection OP as <-.
exists nodes2,order2;split;[exact Layout|exists(splice_root p ni root),(inserted_live live ni next),(inserted_tag tag ni next d bits);split;[exact(conj Routed J)|]].
pose proof Ranges as(_ & _ & OR);change(w2n heap_limit) with 2952790016 in OR.
assert(NI:w2n ni=cap+1) by(unfold ni;rewrite frame_slot_offset by(change(dimword 64) with 18446744073709551616;lia);lia).
intros i [Valid|[->| ->]];rewrite frame_slot_offset by(change(dimword 64) with 18446744073709551616;lia).
- split;[destruct(N.eq_dec(w2n i)0) as[Z|Ne];[exfalso;apply(NZ i Valid);apply word_eq_w2n;exact Z|lia]|pose proof(Bounds i Valid);lia].
- lia.
- lia.
Qed.

Import Qz573 Qz572 Qz549 Qz56f Qz182 Qz54 Qz32 Qz53d Qz18a Qz2d.
Import Qz5a3 Qz592 Qz582 Qz577 Qz581 Qz54a.
Import Qz5a4 Qz5a6.
Import Qz669 Qz5b9 Qz66a Qz5ae.
Import Qzda5 Qzd9b.

Theorem searched_resident_journal {F} (s t:state 64 F) tab heap keys nodes order pos size stride lanes cap root next d live tag value key side leaf ret:
let ni:=(next+n2w 1)%w in let count:=(pos+n2w 1)%w in let bits:=(n2w size*n2w 8)%w in let stored:=fun i=>slot_address keys i stride in
insertion_table_layout s tab keys nodes order pos size stride cap ->
linked_journal_table s tab nodes order root(n2w size)pos cap live tag ->
node_header s tab(n2w 0)next cap stride ->0<w2n next ->w2n next=cap ->w2n pos<cap ->
heap_ptr_at s heap ->w2n heap<=w2n heap_limit ->sourceBase<=w2n keys ->aligned 3 keys ->aligned 3 nodes ->aligned 3 order ->aligned 3 heap ->w2n order+(cap+1)*8<=w2n heap ->stride=8*lanes ->2<=cap ->resident_table_query tab heap keys nodes order cap stride key size ->
(forall i,live i ->0<w2n i<w2n next) ->mapped s ->has_word s(strlit "t")tab ->has_word s(strlit "d")d ->
FLOOKUP(locals s)(strlit "value")=Some(Val value) ->has_word s(strlit "key")key ->
w2n d<w2n bits ->tag leaf=bits ->partitioned_keys s nodes live tag stored bits ->shared_key_prefix s nodes live tag stored bits ->key_bit s key d=Some side ->key_bit s(stored leaf)d=Some(negb side) ->
(forall q,w2n q<w2n d ->key_bit s key q=key_bit s(stored leaf)q) ->
lookup_path(lookup_next s nodes key tag)(fun j=>j=n2w 0 \/tag j=bits)root leaf ->
evaluate(insertion_setup insertion_allocations,s)=(Some(panSem.Return ret),t) ->
exists ns ord,linked_ready t tab heap ns ord size stride (2*cap) count(ni+n2w 1)%w /\table_array_storage t tab (2*cap).
Proof.
intros ni count bits stored Lay Index Head Nonzero Room Pos Hp Lim KB Ak An Ao Ah End Str Min Sep Before M T D V Key Cut Leaf Parts Prefix Query Opp Earlier Path Run.
pose proof(proj1 Index) as ((Lo & NR & OR) & _ & _ & _ & [ND NV] & _ & [RD RV] & (Tree & Top & _) & _).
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
assert(Post:exists ns ord,linked_ready fin tab heap ns ord size stride (2*cap) count(ni+n2w 1)%w).
{ apply(resident_linked_pair_ready u fin tab heap keys nodes order pos size stride lanes cap root next i p d live tag key leaf side value ret);try assumption.
all:first [change(heap_ptr_at(state_frame u)heap)|change(insertion_table_layout(state_frame u)tab keys nodes order pos size stride cap)|change(linked_journal_table(state_frame u)tab nodes order root(n2w size)pos cap live tag)|change(node_header(state_frame u)tab(n2w 0)next cap stride)|change(insertion_parent live tag(recorded_edge(state_frame u)nodes)root d p i)|change(mapped(state_frame u))|change(split_key_facts(state_frame u)nodes bits live tag stored i leaf d side)|change(key_bit(state_frame u)key d=Some side)|change(forall q,w2n q<w2n d ->key_bit(state_frame u)key q=key_bit(state_frame u)(stored leaf)q)];rewrite Fr;assumption. }
assert(Frame:table_array_storage fin tab (2*cap)).
{ apply(internal_growth_pair_storage u fin tab heap keys nodes order pos size stride cap next i p d value ret);try assumption.
- change(fresh_layout(state_frame u)tab keys nodes order pos size stride cap next);rewrite Fr;exact(conj Lay Head).
- change(heap_ptr_at(state_frame u)heap);rewrite Fr;exact Hp.
- lia.
- pose proof(Before i L);lia.
- destruct Par as[(-> & _)|(VP & _)];[apply N.le_0_l|pose proof(Before p VP);lia].
- change(mapped(state_frame u));rewrite Fr;exact M. }
destruct Post as(ns & ord & Post);exists ns,ord;split;[|change(table_array_storage(state_frame t)tab (2*cap));rewrite <-Final;exact Frame];change(linked_ready(state_frame t)tab heap ns ord size stride (2*cap) count(ni+n2w 1)%w);rewrite <-Final;exact Post.
Qed.

Import Qz573 Qz572 Qz549 Qz56f Qz182 Qz32 Qz53d Qz18a Qz2d.
Import Qz582 Qz581 Qz17f Qz18c Qz54 Qz590.
Import Qz591 Qz524 Qz14b Qz166 Qz153 Qz53c.
Import Qz54a.

Import Qz5b9 Qz58a Qz5a6 Qz5a4 Qz5ae.
Import Qzda4 Qzda5 Qzda7 Qzd9b.

Theorem resident_linked_comparison {F} (s t:state 64 F) tab heap keys nodes order pos size stride lanes cap root next live tag value key leaf ret:
let stored:=fun i=>slot_address keys i stride in let bits:=(n2w size*n2w 8)%w in
insertion_table_layout s tab keys nodes order pos size stride cap ->routed_index s tab nodes order root size pos cap live tag stored ->linked_journal_table s tab nodes order root(n2w size)pos cap live tag ->
node_header s tab(n2w 0)next cap stride ->0<w2n next ->w2n next=cap ->w2n pos<cap ->
heap_ptr_at s heap ->w2n heap<=w2n heap_limit ->sourceBase<=w2n keys ->aligned 3 keys ->aligned 3 nodes ->aligned 3 order ->aligned 3 heap ->w2n order+(cap+1)*8<=w2n heap ->stride=8*lanes ->2<=cap ->resident_table_query tab heap keys nodes order cap stride key size ->
(forall i,live i ->0<w2n i<w2n next) ->mapped s ->has_word s(strlit "t")tab ->
FLOOKUP(locals s)(strlit "value")=Some(Val value) ->has_word s(strlit "key")key ->
has_word s(strlit "klen")(n2w size) ->table_key_width size ->has_word s(strlit "leaf")leaf ->live leaf ->tag leaf=bits ->
eval s existing_key_address=Some(ValWord(stored leaf)) ->lookup_path(lookup_next s nodes key tag)(fun j=>j=n2w 0 \/tag j=bits)root leaf ->
evaluate(set_comparison,s)=(Some(panSem.Return ret),t) ->growing_linked_result t tab heap keys nodes order size stride cap pos next.
Proof.
intros stored bits Lay Routed Link Head Nonzero Room Pos Hp Lim KB Ak An Ao Ah End Str Min Sep Before M T V Key Len Width Leaf Live Tag A Path Run.
destruct(table_key_prefix_path s t (stored leaf)key size ret M Key A Len Width Run) as [(f & w & fin & Ne & Up & Frame)|(f & g & d & fin & side & Small & Side & Opp & Earlier & New & Frame)].
- left;split.
+ lazymatch type of Up with evaluate(_,?st)=_=>set(pre:=st) in Up end.
pose proof(Before leaf Live) as LL.
change(fresh_layout(state_frame t)tab keys nodes order pos size stride cap next);rewrite Frame.
exact(existing_fresh_layout pre fin tab keys nodes order pos size stride cap next leaf value ret (conj Lay Head) ltac:(lia)
ltac:(unfold pre,has_word;cbn [set_clock set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact T)
ltac:(unfold pre,has_word;cbn [set_clock set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Leaf)
ltac:(unfold pre;cbn [eval set_clock set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact V) Up).
+ exists root,live,tag;split;[|exact Before];split.
2:{ change(linked_journal_table(state_frame t)tab nodes order root(n2w size)pos cap live tag);rewrite Frame.
lazymatch type of Up with evaluate(_,?st)=_=>set(pre:=st) in Up end.
apply(update_existing_linked pre fin tab nodes order root(n2w size)pos cap live tag leaf value ret Link Live Tag);try exact Up;
unfold pre,has_word;cbn [eval set_clock set_var set_locals locals];rewrite FLOOKUP_UPDATE;assumption. }
apply(routed_index_frame fin t _ _ _ _ _ _ _ _ _ _ Frame).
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
destruct(searched_resident_journal pre fin tab heap keys nodes order pos size stride lanes cap root next d live tag value key side leaf ret Lay Link Head Nonzero Room Pos Hp Lim KB Ak An Ao Ah End Str Min Sep Before M Tu Du Vu Ku Cut Tag ltac:(rewrite word_mul_n2w;exact Part) ltac:(rewrite word_mul_n2w;exact Prefix) Side Opp Earlier Path New) as(ns & ord & Ready & Storage).
exists ns,ord;split;[|change(table_array_storage(state_frame t)tab (2*cap));rewrite Frame;exact Storage];change(linked_ready(state_frame t)tab heap ns ord size stride (2*cap)(pos+n2w 1)%w((next+n2w 1)+n2w 1)%w);rewrite Frame;exact Ready.
Qed.
Theorem resident_linked_set {F} (s t:state 64 F) tab heap keys nodes order pos size stride lanes cap next value key ret:
linked_ready s tab keys nodes order size stride cap pos next ->0<w2n next ->w2n next=cap ->w2n pos<cap ->
heap_ptr_at s heap ->w2n heap<=w2n heap_limit ->sourceBase<=w2n keys ->aligned 3 keys ->aligned 3 nodes ->aligned 3 order ->aligned 3 heap ->w2n order+(cap+1)*8<=w2n heap ->stride=8*lanes ->2<=cap ->resident_table_query tab heap keys nodes order cap stride key size ->
mapped s ->has_word s(strlit "t")tab ->
FLOOKUP(locals s)(strlit "value")=Some(Val value) ->has_word s(strlit "key")key ->
table_key_width size ->evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
growing_linked_result t tab heap keys nodes order size stride cap pos next.
Proof.
intros ((Lay & Head) & root & live & tag & [Routed Link] & Before) Nonzero Room Pos Hp Lim KB Ak An Ao Ah After Lanes Min Sep M T V K Width Run.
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
change(growing_linked_result last tab heap keys nodes order size stride cap pos next).
apply(resident_linked_comparison st0 last tab heap keys nodes order pos size stride lanes cap root next live tag value key leaf ret).
- change(insertion_table_layout(state_frame st0)tab keys nodes order pos size stride cap);rewrite F0;exact Lay.
- exact(routed_index_frame s st0 _ _ _ _ _ _ _ _ _ _ F0 Routed).
- change(linked_journal_table(state_frame st0)tab nodes order root(n2w size)pos cap live tag);rewrite F0;exact Link.
- change(node_header(state_frame st0)tab(n2w 0)next cap stride);rewrite F0;exact Head.
- exact Nonzero.
- exact Room.
- exact Pos.
- change(heap_ptr_at(state_frame st0)heap);rewrite F0;exact Hp.
- exact Lim.
- exact KB.
- exact Ak.
- exact An.
- exact Ao.
- exact Ah.
- exact After.
- exact Lanes.
- exact Min.
- exact Sep.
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
End Qzda9.

Module Qzdaa.
Import Base Classical.
Import words.
Import lemmas.
Import string.
Import mlstring.
Import panSem.
Import Qz378 Qz560 Qz527 Qzd9b Qzd91 Qzd8d Qz51e Qzd89 Qzd8e Qz151 Qz41 Qzd4 Qz184 Qz67 Qz8c Qz4a Qz6f5 Qzd8a Qzd8c Qz521 Qz14e Qz153 Qz866.
Open Scope N_scope.

Definition journal_reads tab nodes order cap (a:word 64) :=
(exists off,off<64 /\ a=(tab+n2w off)%w) \/
(exists (i:word 64) off,w2n i<=cap /\ off<32 /\ a=node_field_word nodes i (n2w off)) \/
(exists i,w2n i<=cap /\ a=order_slot order i).

Theorem linked_table_local {F} (s:state 64 F) m tab nodes order root bytes current cap live tag :
linked_journal_table s tab nodes order root bytes current cap live tag ->
(forall a,journal_reads tab nodes order cap a -> m a=memory s a) ->
linked_journal_table (set_memory m s) tab nodes order root bytes current cap live tag.
Proof.
intros (Table & Parents & Entries) Same.
destruct Table as(Ranges & Size & Bytes & Count & Nodes & Order & Root & Tree & Slots).
pose proof Tree as(Ord & RootLive & Bound & _).
assert(Header:forall off x,off<64 ->leaf_table_slot s tab off x ->
leaf_table_slot(set_memory m s)tab off x).
{ intros off x Fit (Dom & Cell);split;[exact Dom|].
change(m(tab+n2w off)%w=Word x);rewrite Same;[exact Cell|left;exists off;auto]. }
assert(Node:forall i off,live i ->off<32 ->
m(node_field_word nodes i(n2w off))=memory s(node_field_word nodes i(n2w off))).
{ intros i off L Fit;apply Same;right;left;exists i,off;auto. }
assert(Field:forall i off,live i ->off<32 ->lookup_word m nodes i off=lookup_word(memory s)nodes i off).
{ intros i off L Fit;unfold lookup_word;rewrite Node by assumption;reflexivity. }
assert(Item:forall j,w2n j<w2n current ->m(order_slot order j)=memory s(order_slot order j)).
{ intros j J;apply Same;right;right;exists j;split;[lia|reflexivity]. }
split.
- split;[exact Ranges|split;[exact Size|]].
split;[apply Header;[lia|exact Bytes]|split;[apply Header;[lia|exact Count]|]].
split;[apply Header;[lia|exact Nodes]|split;[apply Header;[lia|exact Order]|split;[apply Header;[lia|exact Root]|]]].
split.
+ apply(rollback_tree_transfer s (set_memory m s) nodes nodes root (bytes*n2w 8)%w cap live tag Tree).
intros i off L Fit;split;[apply Node;assumption|auto].
+ intros j J;destruct(Slots j J) as(i & Read & L);exists i;split;[exact(eq_trans(Item j J)Read)|exact L].
- split.
+ change(journal_parent_links m nodes root (bytes*n2w 8)%w live tag).
destruct Parents as[NZ Top Back Dist Parent]. constructor.
* exact NZ.
* rewrite(Field root 0 RootLive eq_refl);exact Top.
* intros i off L Int Lane.
assert(Fit:off<32) by(destruct Lane;subst;lia).
rewrite(Field i off L Fit).
assert(Child:live(lookup_word(memory s)nodes i off)).
{ destruct(Ord i L) as(_ & _ & Edges);destruct(Edges Int) as(l & h & A & B & LL & HH & _).
destruct Lane as[->| ->];[rewrite(read_valid_lookup_field _ _ _ _ _ A);exact LL|
rewrite(read_valid_lookup_field _ _ _ _ _ B);exact HH]. }
rewrite(Field _ 0 Child eq_refl);exact(Back i off L Int Lane).
* intros i L Int;rewrite(Field i 8 L eq_refl),(Field i 16 L eq_refl);exact(Dist i L Int).
* intros i L D;cbv zeta;rewrite(Field i 0 L eq_refl).
destruct(Parent i L D) as(P & I & Edge).
rewrite(Field _ 8 P eq_refl),(Field _ 16 P eq_refl);auto.
+ change(indexed_order_entries m nodes order current live tag (bytes*n2w 8)%w).
intros j J;destruct(Entries j J) as(i & Cell & L & Tag & Position).
exists i;rewrite(Item j J),(Field i 16 L eq_refl);auto.
Qed.
End Qzdaa.

Module Qzdab.
Import Base Classical.
Import words.
Import finite_map.
Import list.
Import extra.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem.
Import Ast.
Import Qz5 Qz3 Qz81 Qze1 Qz31e Qz318 Qz31f Qz32a Qz14a Qzd2 Qz1e Qz1 Qzef Qz54 Qz6f5.
Open Scope N_scope.

Local Abbreviation root := Qz1e.entry_call.
Local Abbreviation truncate := (function_body guestFn_htab_truncate).
Local Abbreviation rollback := (function_body guestFn_rollback_child_access).
Definition storage_tail := Seq (trunc_call 176 272) (panLang.Return (panLang.Const (n2w 0))).
Definition named_truncate (f:funname) := bool_decide (f=strlit "htab_truncate").
Definition truncate_site (p:prog 64) := match p with
| Call _ f _ | DecCall _ _ f _ _ => named_truncate f
| _ => false end.
Definition truncate_header (p:prog 64) := match p with
| Dec a One _ (Seq (While (Cmp Lower (Var Local b) _) _) (panLang.Return _)) =>
bool_decide (a=strlit "stride" /\ b=strlit "n")
| _ => false end.
Definition rollback_part (p:prog 64) := match p with
| Seq (Call _ f _) (panLang.Return _) => named_truncate f
| _ => truncate_site p end.

Example truncate_call_catalogue :
guest_sites truncate_site root = [trunc_call 168 264; trunc_call 176 272].
Proof. vm_compute;reflexivity. Qed.
Example truncate_entry_checks :
forallb (declaration_origin truncate_header named_truncate) (functions guestAst)=true /\
forallb (excluded_entry (disallowed_parent truncate_header (fun _=>false)) (fun _=>true))
(functions guestAst)=true.
Proof. vm_compute;split;reflexivity. Qed.
Example rollback_parent_catalogue :
guest_sites (immediate_mark rollback_part) root = [rollback;storage_tail].
Proof. vm_compute;reflexivity. Qed.
Example rollback_part_checks :
forallb (declaration_origin rollback_part (fun _=>false)) (functions guestAst)=true /\
forallb (excluded_entry (disallowed_parent rollback_part (immediate_mark rollback_part)) (fun _=>true))
(functions guestAst)=true.
Proof. vm_compute;split;reflexivity. Qed.

Local Opaque guest_table evaluate.
Lemma rollback_part_parent {F} (start s:state 64 F) p :
code start=guest_table -> reached root start p s -> rollback_part p=true ->
exists q u, reached root start q u /\ child_run q u p s /\ (q=rollback \/ q=storage_tail).
Proof.
intros Code At Part. destruct rollback_part_checks as [Decl Parents].
destruct (reached_incoming rollback_part (immediate_mark rollback_part) (fun _=>false)
Decl Parents root start s p Code eq_refl eq_refl At Part)
as (q & u & R & Edge & [Mark|(f & args & ls & rt & Bad & _)]).
2: discriminate Bad.
pose proof (reached_selected _ _ _ _ _ Code R Mark) as Found.
rewrite rollback_parent_catalogue in Found. exists q,u;split;[exact R|split;[exact Edge|]]. destruct Found as [<-|[<-|[]]];auto.
Qed.

Lemma reached_storage_tail {F} (start s:state 64 F) :
code start=guest_table -> reached root start storage_tail s ->
exists u, reached root start rollback u /\ evaluate (trunc_call 168 264,u)=(None,s).
Proof.
intros Code At. destruct (rollback_part_parent start s storage_tail Code At eq_refl)
as (q & u & Parent & Edge & [->| ->]); inversion Edge;subst; eauto.
Qed.

Definition rollback_prefix {F} (start caller:state 64 F) (table_slot saved_slot:N) :=
(table_slot=168 /\ saved_slot=264 /\ reached root start rollback caller) \/
(table_slot=176 /\ saved_slot=272 /\
exists before, reached root start rollback before /\ evaluate (trunc_call 168 264,before)=(None,caller)).

Lemma reached_truncate_call {F} (start caller:state 64 F) site :
code start=guest_table -> reached root start site caller -> truncate_site site=true ->
exists ti ni, site=trunc_call ti ni /\ rollback_prefix start caller ti ni.
Proof.
intros Code R Mark. pose proof (reached_selected _ _ _ _ _ Code R Mark) as Found.
rewrite truncate_call_catalogue in Found.
destruct Found as [<-|[<-|[]]].
- exists 168,264;split;[reflexivity|left;repeat split].
destruct (rollback_part_parent start caller _ Code R eq_refl)
as (q & u & At & Edge & [->| ->]); inversion Edge;subst;assumption.
- exists 176,272;split;[reflexivity|right;repeat split].
destruct (rollback_part_parent start caller _ Code R eq_refl)
as (q & u & At & Edge & [->| ->]); inversion Edge;subst.
eapply reached_storage_tail;eassumption.
Qed.

Example truncate_decl : FLOOKUP guest_table (strlit "htab_truncate") =
Some ([(strlit "t",One);(strlit "n",One)],(truncate,One)).
Proof. vm_compute;reflexivity. Qed.

Lemma child_load_binding {F} (s:state 64 F) off v :
eval s (child_gas_load off)=Some v -> exists child,has_word s (strlit "child") child.
Proof.
unfold child_gas_load;cbn [eval extra.OPT_MMAP].
destruct (FLOOKUP (locals s) (strlit "child")) as [[[child]| | ]|] eqn:C;try discriminate.
intro;exists child;exact C.
Qed.

Lemma child_load_contents {F} (s:state 64 F) child off value :
has_word s (strlit "child") child -> eval s (child_gas_load off)=Some value ->
memaddrs s (child+n2w off)%w /\ value=ValWord (load_table (memory s) child off).
Proof.
intros C E. change (eval s (panLang.Load One (increment (strlit "child") (n2w off)))=Some value) in E.
cbn [eval] in E;rewrite (increment_eval s _ _ _ C) in E.
cbn [mem_load mem_load_f ValWord is_wf_shape] in E.
destruct (classical_dec _) as [Dom|];[|discriminate E].
rewrite (loaded_word (memory s) (child+n2w off)%w) in E. injection E as <-;auto.
Qed.

Theorem reached_truncate_operands {F} (start entry:state 64 F) :
code start=guest_table -> reached root start truncate entry ->
exists caller child ti ni,
rollback_prefix start caller ti ni /\ reached root start (trunc_call ti ni) caller /\
has_word caller (strlit "child") child /\
memaddrs caller (child+n2w ti)%w /\ memaddrs caller (child+n2w ni)%w /\
memory entry=memory caller /\
has_word entry (strlit "t") (load_table (memory caller) child ti) /\
has_word entry (strlit "n") (load_table (memory caller) child ni).
Proof.
intros Code R. destruct truncate_entry_checks as [Decl Parents].
destruct (reached_incoming truncate_header (fun _=>false) named_truncate Decl Parents
root start entry truncate Code eq_refl eq_refl R eq_refl)
as (site & caller & At & Edge & [Bad|(f & args & ls & rt & Name & Here & Enter & ->)]).
{ discriminate Bad. }
unfold named_truncate in Name;apply bool_decide_spec in Name;subst f.
assert (Mark:truncate_site site=true).
{ destruct site;cbn [calls_here] in Here;try contradiction;destruct Here as[-> _];reflexivity. }
destruct (reached_truncate_call start caller site Code At Mark) as(ti & ni & -> & Prefix).
destruct Here as[_ ArgsEq];subst args. destruct Enter as(vals & Args & Lookup & _).
cbn [extra.OPT_MMAP] in Args.
destruct (eval caller (child_gas_load ti)) as [tab|] eqn:T;[|discriminate].
destruct (eval caller (child_gas_load ni)) as [saved|] eqn:N;[|discriminate].
injection Args as <-. destruct (child_load_binding caller ti tab T) as(child & C).
destruct (child_load_contents caller child ti tab C T) as(Dt & ->).
destruct (child_load_contents caller child ni saved C N) as(Dn & ->).
unfold lookup_code in Lookup;rewrite (path_code _ _ Code _ _ At),truncate_decl in Lookup.
destruct (_ && _)%bool in Lookup;[injection Lookup as <- <-|discriminate].
exists caller,child,ti,ni;repeat split;assumption.
Qed.
End Qzdab.

Module Qzdac.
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
Import Qz6e1.
Import Qz6e2 Qz337 Qz6e5 Qz6e6.


Import Qz6e7 Qz85d Qz6eb Qz85e Qz520.
Import Qz6ed Qz85f Qz864 Qz863 Qz6f5.
Import Qz867.
Import Qzd86 Qz868.
Fixpoint framed_rollback_run(passes depth:nat)(m:repair_memory) tab (saved:word 64) (owned:word 64->bool):bool:=
if w2n(load_table m tab 24)<=?w2n saved then true else
match passes with O=>false |S rest=>check_table_leaves depth m tab(fun leaf=>
List.forallb owned(deletion_slots m tab leaf) && framed_rollback_run rest depth(selected_delete m tab leaf)tab saved owned) end.
Lemma truncate_never_breaks {F} (s t:state 64 F):evaluate(truncate_body,s)<>(Some panSem.Break,t).
Proof. intro Run;exact(falls_through_sound truncate_body eq_refl _ _ _ Run). Qed.
Lemma selected_rollback_edge {F}(s u finish:state 64 F) tab r:
mapped s ->has_word s(strlit "t")tab ->enters_loop truncate_guard s=true ->
evaluate(truncate_body,dec_clock s)=(None,u) ->evaluate(truncate_loop,s)=(r,finish) ->r<>Some TimeOut ->
exists (findst z:state 64 F) leaf,locals u=locals s /\memory findst=memory s /\has_word findst(strlit "t")tab /\leaf<>n2w 0 /\
evaluate(function_body guestFn_htab_find_leaf,findst)=(Some(panSem.Return(ValWord leaf)),z) /\
memory u=selected_delete(memory s)tab leaf.
Proof. intros M T On Body Loop Done.
destruct(actual_reached_deletion truncate_body (dec_clock s) (dec_clock s) u (reached_root _ _) (proj1 M) Body) as(Loc & rv & Call & Fail).
assert(One:rv=ValWord(n2w 1)).
{ destruct(decide(rv=ValWord(n2w 1))) as[E|E];[exact E|exfalso];specialize(Fail E).
apply(terminating_while_changes_state truncate_guard truncate_body s u finish None r On Body eq_refl Loop Done).
rewrite Fail;destruct s;reflexivity. }
subst rv;destruct Call as(args & ls & sh & entry & last & RS & C & Fr & _ & Del & End & Arg).
pose proof(f_equal (@memory 64 F) Fr) as Me;change(memory entry=memory s) in Me.
pose proof(f_equal (@code 64 F) Fr) as Ce;change(code entry=code s) in Ce.
destruct(selected_lookup_memory entry last tab (eq_trans Ce(proj1 M))(Arg tab T) Del) as(findst & z & leaf & Tf & Ff & NZ & Lookup & Result).
pose proof(f_equal (@memory 64 F) Ff:memory findst=memory entry) as Mf.
pose proof(f_equal (@memory 64 F) End) as Out;change(memory u=memory last) in Out.
exists findst,z,leaf;split;[exact Loc|split;[congruence|split;[exact Tf|split;[exact NZ|split;[exact Lookup|rewrite Out,Result,Me;reflexivity]]]]].
Qed.
Theorem framed_truncate_loop {F} passes depth(s t:state 64 F)tab saved owned:
mapped s ->has_word s(strlit "t")tab ->has_word s(strlit "n")saved ->
framed_rollback_run passes depth(memory s)tab saved owned=true ->evaluate(truncate_loop,s)=(None,t) ->
forall cell,owned cell=false ->memory t cell=memory s cell.
Proof.
revert s;induction passes as[|p IH];intros s Map T N Check Run cell Outside;pose proof Run as Loop.
all:change(evaluate(While truncate_guard truncate_body,s)=(None,t)) in Run;rewrite evaluate_eqn in Run;cbn [evaluate_body] in Run;
destruct(eval s truncate_guard) as[[[v]| | ]|] eqn:G;try discriminate Run;destruct(negb(bool_decide(v=n2w 0))) eqn:Take in Run;try solve[injection Run as <-;reflexivity];
assert(NZ:v<>n2w 0) by(intro D;subst;discriminate Take);cbn [framed_rollback_run] in Check;rewrite(enabled_count _ _ _ _ T N G NZ) in Check;try discriminate Check.
destruct(clock s=?0) eqn:C in Run;[discriminate Run|];rewrite fix_clock_evaluate in Run.
destruct(evaluate(truncate_body,dec_clock s)) as[[exit|]u] eqn:Body in Run.
{ destruct exit;try discriminate Run;exfalso;first[exact(truncate_never_breaks _ _ Body)|exact(truncate_never_continues _ _ Body)]. }
assert(On:enters_loop truncate_guard s=true) by(unfold enters_loop;rewrite G;cbn [ValWord];rewrite Take,C;reflexivity).
destruct(selected_rollback_edge s u t tab None Map T On Body Loop ltac:(discriminate)) as(st & z & leaf & Loc & Mem & Tb & Nonzero & Lookup & Image).
rewrite <-Mem in Check;destruct(checked_table_lookup _ _ _ _ depth _ Tb Check Lookup) as(i & E & Paid);injection E as <-.
destruct Paid as[Z|Paid];[contradiction|];rewrite Mem in Paid;apply Bool.andb_true_iff in Paid as[Slots Next];rewrite <-Image in Next.
transitivity(memory u cell).
- apply(IH u (mapped_preserved _ _ _ _ Body Map));[unfold has_word;rewrite Loc;exact T|unfold has_word;rewrite Loc;exact N|exact Next|exact Run|exact Outside].
- rewrite Image;apply deletion_slots_frame;intro In;apply List.forallb_forall with(x:=cell) in Slots;congruence || exact In.
Qed.
End Qzdac.

Module Qzdad.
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
Import Qz6e1.
Import Qz6e2 Qz337 Qz6e5 Qz6e6.


Import Qz6e7 Qz85d Qz6eb Qz85e Qz520.
Import Qz6ed Qz85f Qz864 Qz863 Qz6f5.
Import Qz867.
Import Qzd86 Qz868.
Import Qz866 Qzdac Qz89c Qz869 Qz8f.
Lemma check_lookup_weaken depth mem nodes bits (P Q:word 64->bool):
(forall i,P i=true ->Q i=true) ->forall i,check_lookup_tree depth mem nodes bits P i=true ->
check_lookup_tree depth mem nodes bits Q i=true.
Proof.
intros Weaken;induction depth as[|d IH];intros i Good;cbn [check_lookup_tree] in *;destruct(bool_decide(i=n2w 0));try reflexivity;
destruct(bool_decide(lookup_word mem nodes i 24=bits));try exact(Weaken i Good);try discriminate Good.
apply Bool.andb_true_iff in Good as[L R];apply Bool.andb_true_iff;split;apply IH;assumption.
Qed.
Lemma framed_run_bound passes depth m tab saved owned:framed_rollback_run passes depth m tab saved owned=true ->
check_rollback_run passes depth m tab saved=true.
Proof.
revert m;induction passes as[|p IH];intros m Good;cbn [framed_rollback_run] in Good;cbn [check_rollback_run];
destruct(w2n(load_table m tab 24)<=?w2n saved);try reflexivity;try discriminate Good.
unfold check_table_leaves in *;eapply check_lookup_weaken;[|exact Good].
intros i Q;apply Bool.andb_true_iff in Q as[_ Tail];exact(IH _ Tail).
Qed.
Lemma while_no_local_return {F} g p (s t:state 64 F) value:
falls_through p=true ->evaluate(While g p,s)<>(Some(panSem.Return value),t).
Proof.
intro Shape;remember(clock s) as fuel;revert s Heqfuel;induction fuel as[fuel IH] using(well_founded_induction N.lt_wf_0).
intros s -> E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite fix_clock_evaluate in E.
destruct(eval s g) as[[[w]| | ]|];try discriminate E;destruct(negb _);[|discriminate E].
destruct(clock s=?0) eqn:Z;[discriminate E|apply N.eqb_neq in Z].
destruct(evaluate(p,dec_clock s)) as[[r|]u] eqn:B.
- destruct r;try discriminate E;pose proof(falls_through_sound p Shape _ _ _ B);contradiction.
- pose proof(evaluate_clock _ _ _ _ B) as K;cbn [clock dec_clock set_clock] in K;exact(IH(clock u) ltac:(lia) u eq_refl E).
Qed.
Theorem framed_rollback_function {F} (s t:state 64 F) tab saved passes depth owned ret k:
mapped s ->has_word s(strlit "t")tab ->has_word s(strlit "n")saved ->
framed_rollback_run passes depth(memory s)tab saved owned=true ->
evaluate(function_body guestFn_htab_truncate,s)=(Some(panSem.Return ret),t) ->
source_work statement_steps (function_body guestFn_htab_truncate)s=Some k ->
k<=rollback_function_quote passes /\ forall cell,owned cell=false ->memory t cell=memory s cell.
Proof.
intros M T N Check Run Work;split.
- exact(replayed_rollback_function s t tab saved depth _ k passes M T N (framed_run_bound _ _ _ _ _ _ Check) Run ltac:(discriminate) Work).
- destruct(returned_decl _ _ _ _ _ _ _ Run) as(v & fin & _ & Tail & ->).
set(entry:=set_var(strlit "stride")v s) in *.
destruct(seq_return_after truncate_loop (panLang.Return(panLang.Const(n2w 0))) entry fin ret
(fun a b w=>while_no_local_return truncate_guard truncate_body a b w eq_refl) Tail) as(u & Loop & End).
rewrite evaluate_eqn in End;cbn [evaluate_body eval] in End;destruct(_<=?_) in End;[injection End as _ <-|discriminate End].
exact(framed_truncate_loop passes depth entry u tab saved owned M (bind_other s (strlit "stride") v (strlit "t") tab ltac:(discriminate) T)
(bind_other s (strlit "stride") v (strlit "n") saved ltac:(discriminate) N) Check Loop).
Qed.
End Qzdad.

Module Qzdae.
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
Import Qz6f4 Qz505.
Import Qz521 Qz159 Qzd83.
Import Qzd84 Qz527 Qz151 Qz4a.
Import Qzd85 Qzd94.
Theorem removed_journal_root {F}(s:state 64 F)tab nodes order root bytes current cap live tag:
indexed_rollback_table s tab nodes order root bytes current cap live tag ->tag root=(bytes*n2w 8)%w ->0<w2n current ->
load_table(selected_delete(memory s)tab root)tab 56=n2w 0.
Proof.
intros T Tag Pos;pose proof T as(R & Cap & _ & [_ Count] & [_ Nodes] & [_ Ord] & [_ Root] & (_ & Live & Idx & Leaves) & Slots).
set(m:=memory s).
assert(N:load_table m tab 40=nodes) by(unfold m,load_table,gas_cell in *;rewrite Nodes;reflexivity).
assert(O:load_table m tab 48=order) by(unfold m,load_table,gas_cell in *;rewrite Ord;reflexivity).
assert(C:load_table m tab 24=current) by(unfold m,load_table,gas_cell in *;rewrite Count;reflexivity).
assert(H:load_table m tab 56=root) by(unfold m,load_table,gas_cell in *;rewrite Root;reflexivity).
destruct(Slots _ (positive_word_predecessor current Pos)) as(i & Entry & LI).
assert(New:load_table(prepared_delete m tab root)tab 56=root).
{ transitivity(load_table m tab 56);[|exact H];apply(prepared_root_word _ _ _ cap);rewrite ?N,?O,?C.
- exact R.
- exact(proj1(Leaves root Live Tag)).
- unfold m;rewrite Entry;exact(Idx _ LI). }
change(load_table(after_delete_links(prepared_delete m tab root)tab(load_table m tab 40)root)tab 56=n2w 0).
rewrite N;unfold after_delete_links;rewrite New;destruct(bool_decide(root=root)) eqn:E.
- exact(freed_root _ tab nodes root cap (range_nodes_separated _ _ _ _ R)(Idx _ Live)).
- assert(bool_decide(root=root)=true) by(apply bool_decide_spec;reflexivity);congruence.
Qed.
End Qzdae.

Module Qzdaf.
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
Import Qz6f4 Qz505.
Import Qz521 Qz159 Qzd83.
Import Qzd84 Qz527 Qz151 Qz4a.
Import Qzd85 Qzd86 Qz378.
Import Qzd87.
Import Qz864 Qz867 Qzd89 Qzd88.
Lemma covered_boolean_lookup depth m nodes bits test i:
covered_lookup_leaves depth m nodes bits (fun leaf=>test leaf=true) i ->
check_lookup_tree depth m nodes bits test i=true.
Proof.
revert i;induction depth as[|d IH];intro i;cbn [covered_lookup_leaves check_lookup_tree];
destruct(bool_decide(i=n2w 0));try reflexivity;destruct(bool_decide(lookup_word m nodes i 24=bits));try tauto.
intros[A B];apply Bool.andb_true_iff;auto.
Qed.
Theorem indexed_successful_delete {F}(s t:state 64 F)tab nodes order root bytes current cap live tag:
indexed_rollback_table s tab nodes order root bytes current cap live tag ->
code s=guest_table ->has_word s(strlit "t")tab ->
evaluate(function_body guestFn_htab_del,s)=(Some(panSem.Return(ValWord(n2w 1))),t) ->
exists leaf,live leaf /\tag leaf=(bytes*n2w 8)%w /\leaf<>n2w 0 /\memory t=selected_delete(memory s)tab leaf.
Proof.
intros T C Table Run;destruct(selected_lookup_memory s t tab C Table Run) as(u & v & leaf & Tab & Frame & NZ & Find & Effect).
assert(M:memory u=memory s) by exact(f_equal (@memory 64 F) Frame).
pose proof T as(_ & _ & [_ Bytes] & _ & [_ Nodes] & _ & [_ Root] & (Ord & Live & _) & _).
set(bits:=(bytes*n2w 8)%w).
set(test:=fun i:word 64=>if classical_dec(live i /\tag i=bits) then true else false).
assert(Chk:check_table_leaves (N.to_nat(w2n bits))(memory u)tab test=true).
{ rewrite M;unfold check_table_leaves,load_table;unfold gas_cell in Bytes,Nodes,Root;rewrite Bytes,Nodes,Root.
apply covered_boolean_lookup;eapply(ordered_lookup_covered s nodes bits live tag (fun leaf=>test leaf=true) Ord);[|exact Live|lia].
intros i L H;unfold test;destruct(classical_dec _);tauto. }
destruct(checked_table_lookup u v tab _ _ test Tab Chk Find) as(i & V & [Z|Test]);injection V as <-;[contradiction|].
unfold test in Test;destruct(classical_dec(live leaf /\tag leaf=bits)) as[[L T']|Bad];[exists leaf;auto|discriminate].
Qed.
Theorem indexed_guest_delete_frame {F}(s t:state 64 F) tab nodes order root bytes current cap live tag (p:heap_assertion):
indexed_rollback_table s tab nodes order root bytes current cap live tag ->0<w2n current ->
code s=guest_table ->has_word s(strlit "t")tab ->
evaluate(function_body guestFn_htab_del,s)=(Some(panSem.Return(ValWord(n2w 1))),t) ->
disjoint_cells(cells p)(journal_cell tab nodes order cap) ->holds p(memory s) ->holds p(memory t).
Proof.
intros T Positive Code Tab Run Sep H;destruct(indexed_successful_delete _ _ _ _ _ _ _ _ _ _ _ T Code Tab Run) as(i & L & Leaf & _ & ->).
exact(indexed_delete_frame s tab nodes order root bytes current cap live tag i p T L Leaf Positive Sep H).
Qed.
End Qzdaf.

Module Qzdb0.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import extra.
Import option.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1 Qz18 Qz14a Qz7f Qzdac Qz868 Qzdad Qz14b Qz6f5 Qz8c Qz51e Qz863 Qz378 Qzd9b Qzdae Qzdaf Qzd87 Qzd89 Qz867 Qz866 Qz527 Qzd8a Qz4d Qz51 Qz67 Qz3 Qz5 Qz161 Qzf Qz8f Qz150 Qzdab Qzd2 Qzd4.
Open Scope N_scope.
Local Opaque evaluate.

Definition journal_region {F} tab bytes nodes order cap (m:word_heap) :=
load_table m tab 56=n2w 0 \/
exists (s:state 64 F) root current live tag, memory s=m /\
linked_journal_table s tab nodes order root bytes current cap live tag.
End Qzdb0.

Module Qzdb1.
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
Import Qz6f4 Qz505.
Import Qz521 Qz159 Qzd83.
Import Qzd84 Qz527 Qz151 Qz4a.
Import Qzd85 Qzd86 Qz378.
Import Qzd87.
Import Qz864 Qz867.
Import Qzd8a Qzd8e Qzd8f Qzd90 Qzd8c.
Import Qzd91 Qzd8d.
Import Qzd93 Qzd94 Qzd95.
Import Qzd96.
Import Qzd97 Qzd98 Qzd99 Qzd9a.
Import Qzd9b Qzdae Qzd89 Qzd88.
Definition journal_memory {F} tab bytes (m:repair_memory):Prop:=
load_table m tab 56=n2w 0 \/ exists (s:state 64 F) nodes order root current cap live tag,
memory s=m /\ linked_journal_table s tab nodes order root bytes current cap live tag.
Lemma empty_covered depth m nodes bits accept:
covered_lookup_leaves depth m nodes bits accept(n2w 0).
Proof. destruct depth;cbn [covered_lookup_leaves];exact I. Qed.
Theorem linked_journal_pass_bound {F} tab bytes saved m:
@journal_memory F tab bytes m ->
exists n,rollback_pass_bound (N.to_nat(w2n(load_table m tab 24)-w2n saved))
(N.to_nat(w2n(bytes*n2w 8)%w)) m tab saved=Some n /\
N.of_nat n<=w2n(load_table m tab 24)-w2n saved.
Proof.
intro Initial;eapply(symbolic_rollback_bound _ tab saved (@journal_memory F tab bytes));[|exact Initial|lia].
intros u [Empty|(s & nodes & order & root & current & cap & live & tag & <- & Linked)] Need.
- rewrite Empty;apply empty_covered.
- pose proof Linked as(T & Parents & Entries);pose proof T as(_ & _ & [_ Bytes] & [_ Count] & [_ Nodes] & _ & [_ Root] & (Order & L & _) & _).
assert(B:load_table(memory s)tab 0=bytes) by(unfold load_table,gas_cell in *;rewrite Bytes;reflexivity).
assert(C:load_table(memory s)tab 24=current) by(unfold load_table,gas_cell in *;rewrite Count;reflexivity).
assert(N:load_table(memory s)tab 40=nodes) by(unfold load_table,gas_cell in *;rewrite Nodes;reflexivity).
assert(R:load_table(memory s)tab 56=root) by(unfold load_table,gas_cell in *;rewrite Root;reflexivity).
rewrite B,N,R,C;rewrite C in Need;assert(Pos:0<w2n current) by lia.
eapply(ordered_lookup_covered s nodes (bytes*n2w 8)%w live tag _ Order);[|exact L|lia].
intros i V Tag;split.
+ destruct(classical_dec(i=root)) as[Eq|D].
* left;subst i;exact(removed_journal_root s tab nodes order root bytes current cap live tag T Tag Pos).
* right;set(after:=selected_delete(memory s)tab i);exists(set_memory after s),nodes,order,(load_table after tab 56),(current-n2w 1)%w,cap,(bypass_live live(lookup_word(memory s)nodes i 0)i),tag.
split;[reflexivity|exact(delete_linked_nonroot s tab nodes order root bytes current cap live tag i Linked Pos V Tag D)].
+ rewrite(indexed_selected_count s tab nodes order root bytes current cap live tag i T V Tag Pos);exact(positive_word_predecessor current Pos).
Qed.
End Qzdb1.

Module Qzdb2.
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
Import Qz161 Qz162.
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
Import Qz6f4 Qz505.
Import Qz521 Qz159 Qzd83.
Import Qzd84 Qz527 Qz151 Qz4a.
Import Qzd85 Qzd86 Qz378.
Import Qzd87.
Import Qz864 Qz867.
Import Qzd8a Qzd8e Qzd8f Qzd90 Qzd8c.
Import Qzd91 Qzd8d.
Import Qzd93 Qzd94 Qzd95.
Import Qzd96.
Import Qzd97 Qzd98 Qzd99 Qzd9a.
Import Qzd9b Qzdae Qzd89 Qzd88.
Import Qzdb1 Qz89c Qz508 Qze3 Qz81.
Lemma empty_pass_estimate depth m tab saved:
load_table m tab 56=n2w 0 ->
exists n,rollback_pass_bound 1 depth m tab saved=Some n /\(n<=1)%nat.
Proof.
intro Empty;cbn [rollback_pass_bound];destruct(w2n(load_table m tab 24)<=?w2n saved);[exists O;split;[reflexivity|lia]|].
rewrite Empty;destruct depth;exists 1%nat;split;[reflexivity|lia|reflexivity|lia].
Qed.
End Qzdb2.

Module Qzdb3.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qz1e Qz5 Qz3 Qz1 Qz18 Qz81 Qz2ac Qzdab Qz7 Qz14a Qzdb0 Qzdaa Qzdb1 Qzdb2 Qzd87 Qz6f5 Qz378.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Definition journal_assertion (F:Type) (tab bytes nodes order:word 64) (cap:N):heap_assertion.
Proof.
refine {|cells:=journal_reads tab nodes order cap; holds:=@journal_region F tab bytes nodes order cap|}.
intros m other Same [Empty|(s & root & count & live & tag & <- & T)].
- left;unfold load_table in *;rewrite Same;[exact Empty|left;exists 56;split;[lia|reflexivity]].
- right;exists(set_memory other s),root,count,live,tag;split;[reflexivity|].
exact(linked_table_local s other tab nodes order root bytes count cap live tag T Same).
Defined.
End Qzdb3.

Module Qzdb4.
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
Import Qz606 Qz3ab Qz41.
Import Qz76e Qz607 Qz5ba.

Import Qz2ac Qzda6.
Import Qz14e Qzdb3 Qzdaa Qz378 Qzdb0 Qz521 Qz6f5 Qz384 Qzda5 Qzda4.

Definition start_storage_warming:=match after_addresses with Seq _ (DecCall _ _ _ _ b)=>b|_=>panLang.Skip end.
End Qzdb4.

Module Qzdb5.
Import Base Classical.
Import words.
Import lemmas.
Import panLang.
Import panSem.
Import SourceSemantics.
Import Qz4a Qz3a Qz16.

Import finite_map.
Import string.
Import mlstring.
Import asm.

Import panProps.
Import Ast.
Import Qz3 Qz1 Qz5 Qz67 Qzc Qz10 Qz157 Qz169 Qz167 Qz18 Qz80 Qz12f Qz14a Qzd4 Qz8c.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz159 Qz154 Qz4f Qz50 Qz51 Qz4d Qz8f Qz40 Qz156 Qz152 Qz68 Qz150 Qz1c Qzde Qz16a Qz86 Qz9d.
Import Qz155 Qz9e Qz16b Qz16c.
Import Qz16d.
Import Qz17e Qz183.
Import Qz186 Qz14e Qz153.
Import Qz184.
Import Qz187 Qz188.
Import Qz189 Qz501 Qz502.
Import Qz7 Qz19.
Import Qz503 Qz151 Qz506.
Import Qz504 Qz505.
Import Qz677.
Lemma marked_parent_survives {F} (s t:state 64 F) tab nodes idx bytes pos order cap ret value:
array_ranges tab nodes order cap ->w2n idx<=cap ->w2n pos<=cap ->
has_word s(strlit "t")tab ->has_word s(strlit "nodes")nodes ->has_word s(strlit "n")idx ->
has_word s(strlit "klen")bytes ->has_word s(strlit "pos")pos ->leaf_table_slot s tab 48 order ->
memory s(node_field_word nodes idx(n2w 0))=value -> evaluate(leaf_mark_code,s)=(Some(panSem.Return ret),t) ->
memory t(node_field_word nodes idx(n2w 0))=value.
Proof.
intros R Ix P T B I K LP [D O] Pos Run.
destruct(leaf_allocation_separation _ _ _ _ _ _ R Ix P) as (A & B' & C & E & _).
pose proof(leaf_mark_footprint s t tab nodes idx bytes pos order ret T B I K LP D O A B' C E Run) as Mem.
rewrite Mem;[exact Pos|apply node_offsets_diff;[reflexivity|reflexivity|discriminate]| |].
- destruct R as (Low & NR & OR);change(w2n heap_limit) with 2952790016 in OR.
intro Eq;apply(f_equal w2n) in Eq;rewrite (bounded_node_field nodes idx (n2w 0) cap ltac:(change(dimword 64) with 18446744073709551616;lia) Ix ltac:(reflexivity)) in Eq.
unfold order_slot,word_add,word_mul in Eq;rewrite !w2n_n2w in Eq;change(w2n(n2w 8:word 64)) with 8 in Eq;change(dimword 64) with 18446744073709551616 in *;repeat rewrite N.mod_small in Eq by lia;lia.
- intro Eq;apply (count_outside_nodes tab nodes cap idx (n2w 0));[destruct R as (Lo & NR & OR);unfold nodes_separate;pose proof(w2n_lt order);split;[lia|split;[lia|auto]]|exact Ix|reflexivity|symmetry;exact Eq].
Qed.

Theorem leaf_copy_parent {F} (s t:state 64 F) tab nodes idx bytes value pos order cap ret:
array_ranges tab nodes order cap -> w2n idx<=cap -> w2n pos<=cap ->
has_word s (strlit "t") tab -> has_word s (strlit "n") idx -> has_word s (strlit "klen") bytes ->
FLOOKUP (locals s) (strlit "value")=Some(Val value) ->
leaf_table_slot s tab 40 nodes -> leaf_table_slot s tab 24 pos -> leaf_table_slot s tab 48 order ->
evaluate(leaf_after_copy,s)=(Some(panSem.Return ret),t) ->
memory t(node_field_word nodes idx(n2w 0))=Word(n2w 0).
Proof.
intros Layout Ix Bound T I K V (Dn & Mn) Count Ord Run.
destruct (returned_decl _ _ _ _ _ _ _ Run) as (v & last & Read & Body & ->).
change (eval s (table_arg 40)=Some v) in Read;rewrite (header_read_at _ _ _ _ T Dn Mn) in Read;injection Read as <-.
set (one:=set_var (strlit "nodes") (ValWord nodes) s) in *.
assert (B:has_word one (strlit "nodes") nodes) by apply bind_same.
assert (I1:has_word one (strlit "n") idx) by (apply bind_other;[discriminate|exact I]).
destruct (return_after_store _ _ _ _ _ _ Body) as (u & S0 & Tail).
pose proof (leaf_node_header_store one u tab nodes order idx cap (n2w 0) (panLang.Const(n2w 0)) _ Layout Ix ltac:(reflexivity) B I1 eq_refl S0) as F0.
destruct F0 as (Lu & Du & Hu).
assert (Bu:has_word u (strlit "nodes") nodes) by (unfold has_word;rewrite Lu;exact B).
assert (Iu:has_word u (strlit "n") idx) by (unfold has_word;rewrite Lu;exact I1).
assert (Vu:eval u (Var Local(strlit "value"))=Some(Val value)) by (cbn [eval];rewrite Lu;unfold one;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact V).
destruct (return_after_store _ _ _ _ _ _ Tail) as (z & S8 & More).
destruct (leaf_node_header_store u z tab nodes order idx cap (n2w 8) _ _ Layout Ix ltac:(reflexivity) Bu Iu Vu S8) as (Lz & Dz & Hz).
assert (Tz:has_word z (strlit "t") tab) by (unfold has_word;rewrite Lz,Lu;apply bind_other;[discriminate|exact T]).
destruct (returned_decl _ _ _ _ _ _ _ More) as (v & fin & Read & Writes & ->).
change (eval z (table_arg 24)=Some v) in Read.
assert (CountZ:leaf_table_slot z tab 24 pos).
{ destruct Count as (D & C);split;[rewrite Dz,Du|rewrite Hz,Hu by reflexivity];assumption. }
rewrite (header_read_at _ _ _ _ Tz (proj1 CountZ) (proj2 CountZ)) in Read;injection Read as <-.
set (pre:=set_var (strlit "pos") (ValWord pos) z) in *.
assert (P:has_word pre (strlit "pos") pos) by apply bind_same.
assert (Bp:has_word pre (strlit "nodes") nodes) by (apply bind_other;[discriminate|unfold has_word;rewrite Lz;exact Bu]).
assert (Ip:has_word pre (strlit "n") idx) by (apply bind_other;[discriminate|unfold has_word;rewrite Lz;exact Iu]).
destruct (return_after_store _ _ _ _ _ _ Writes) as (endst & S16 & Mark).
destruct (leaf_node_header_store pre endst tab nodes order idx cap (n2w 16) (Var Local(strlit "pos")) _ Layout Ix ltac:(reflexivity) Bp Ip P S16) as (Le & De & He).
assert (OrdE:leaf_table_slot endst tab 48 order).
{ destruct Ord as (D & C);split;[rewrite De;change (memaddrs z (tab+n2w 48)%w);rewrite Dz,Du|rewrite He by reflexivity;change (gas_cell z tab 48=panSem.Word order);rewrite Hz,Hu by reflexivity];assumption. }
assert(Value:memory z(node_field_word nodes idx(n2w 0))=Word(n2w 0)).
{ destruct(stored_scalar u z _ _ _ _ (node_field_eval u _ _ _ (n2w 8) Bu Iu) Vu S8) as(_ & _ & Keep).
rewrite Keep by (apply node_offsets_diff;[reflexivity|reflexivity|discriminate]).
exact(proj1(proj2(stored_word one u _ (panLang.Const(n2w 0)) _ _ (node_field_eval one _ _ _ (n2w 0) B I1) eq_refl S0))). }
destruct(stored_word pre endst _ (Var Local(strlit "pos")) _ _ (node_field_eval pre _ _ _ (n2w 16) Bp Ip) P S16) as(_ & _ & Other).
change(memory fin(node_field_word nodes idx(n2w 0))=Word(n2w 0)).
eapply(marked_parent_survives endst fin tab nodes idx bytes pos order cap ret (Word(n2w 0)) Layout Ix Bound);try exact Mark;try exact OrdE.
all:try (unfold has_word;rewrite Le;first [exact Bp|exact Ip|exact P|apply bind_other;[discriminate|first [exact Tz|unfold has_word;rewrite Lz,Lu;apply bind_other;[discriminate|exact K]]]]).
rewrite Other;[exact Value|apply node_offsets_diff;[reflexivity|reflexivity|discriminate]].
Qed.
Theorem constructed_leaf_parent {F} (s t:state 64 F) tab idx size stride keys nodes order pos cap value ret:
code s=guest_table -> has_word s (strlit "t") tab -> has_word s (strlit "n") idx ->
FLOOKUP (locals s) (strlit "value")=Some(Val value) ->
leaf_array_layout s tab idx size stride keys nodes order pos cap ->
evaluate(leaf_after_node,s)=(Some(panSem.Return ret),t) ->
memory t(node_field_word nodes idx(n2w 0))=Word(n2w 0).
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
destruct (leaf_key_copy two u tab keys nodes (w2n idx) stride size Code T2 (proj1 Key) (proj2 Key) Id (bind_same _ _ _) K2 Low Room ltac:(pose proof(w2n_lt nodes);lia) Small Copy) as (Lu & Hu & _).
pose proof (proj1(evaluate_invariants _ _ _ _ Copy)) as Du.
assert (Slots:forall f x,f+8<=88 -> leaf_table_slot s tab f x -> leaf_table_slot u tab f x).
{ intros f x B (D & C);split;[rewrite Du|rewrite Hu by exact B];assumption. }
assert (Vu:FLOOKUP (locals u) (strlit "value")=Some(Val value)) by (rewrite Lu;unfold two,one;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact V).
exact (leaf_copy_parent u fin tab nodes idx (n2w size) value pos order cap ret Ranges Ix Bound
ltac:(unfold has_word;rewrite Lu;exact T2) ltac:(unfold has_word;rewrite Lu;exact I2) ltac:(unfold has_word;rewrite Lu;exact K2) Vu
(Slots 40 _ ltac:(lia) Nodes) (Slots 24 _ ltac:(lia) Count) (Slots 48 _ ltac:(lia) Ord) Stores).
Qed.

Import Qz50f Qz513.
Theorem in_capacity_leaf_parent {F} (s t:state 64 F) tab next size stride keys nodes order pos cap value ret :
mapped s -> has_word s (strlit "t") tab -> FLOOKUP(locals s)(strlit "value")=Some(Val value) ->
node_header s tab (n2w 0) next cap stride -> w2n next<=cap -> w2n pos<cap ->
insertion_table_layout s tab keys nodes order pos size stride cap ->
evaluate(function_body guestFn_htab_new_leaf,s)=(Some(panSem.Return ret),t) ->
node_link t nodes next 0 (n2w 0).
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
pose proof(in_capacity_node_globals entry z tab next (n2w cap) id (proj1 M) eq_refl H Ixw Node) as Gz.
destruct(allocate_unused_node entry z tab next (n2w cap) id eq_refl H Ixw Node) as (-> & Changed & Outside).
assert (Cp:code pre=guest_table) by (change (code z=guest_table);rewrite (evaluate_code_invariant _ _ _ _ Node);exact(proj1 M)).
assert (Tp:has_word pre (strlit "t") tab) by (apply bind_other;[discriminate|exact T]).
assert (Vp:FLOOKUP(locals pre)(strlit "value")=Some(Val value)) by (unfold pre;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact V).
assert (Dz:memaddrs pre=memaddrs s) by exact(proj1(evaluate_invariants _ _ _ _ Node)).
assert (Post:forall off w,off+8<=88 -> off<>64 -> leaf_table_slot s tab off w -> leaf_table_slot pre tab off w).
{ intros off w B Diff [Dom Old];split;[rewrite Dz;exact Dom|].
change(memory z (tab+n2w off)%w=panSem.Word w);rewrite Outside;[exact Old|].
intro Eq;apply offset_equal in Eq;[lia|change(off<18446744073709551616);lia|reflexivity]. }
assert(HeadP:node_header pre tab (n2w 0) (next+n2w 1)%w cap stride).
{ intros off w Case;destruct Case as [[= -> ->]|[[= -> ->]|[[= -> ->]|[= -> ->]]]].
1,3,4:apply Post;[lia|discriminate|apply Head;auto 8].
split;[rewrite Dz;exact(proj1(Head 64 next (or_intror(or_introl eq_refl))))|exact Changed]. }
assert(LayoutP:insertion_table_layout pre tab keys nodes order pos size stride cap).
{ unfold insertion_table_layout;repeat first [assumption|solve[eapply Post;[lia|discriminate|assumption]]|split|lia]. }
assert(Ready:leaf_array_layout pre tab next size stride keys nodes order pos cap).
{ destruct LayoutP as (R & KL & KR & W & S & L & StrideSlot & KeySlot & NodeSlot & LengthSlot & OrderSlot).
assert(Times:w2n next*stride<=cap*stride) by (apply N.mul_le_mono_r;exact Ix).
unfold leaf_array_layout;repeat first[assumption|split|lia]. }
pose proof(constructed_leaf_parent pre fin tab next size stride keys nodes order pos cap value ret Cp Tp (bind_same _ _ _) Vp Ready Tail) as Result.
exact Result.
Qed.
End Qzdb5.

Module Qzdb6.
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

Import Qz505 Qz50f Qz514 Qzdb5 Qz58d Qzd9b Qz866 Qzd91 Qzd8d Qz51e.
Lemma publish_parent {F} (s t:state 64 F) tab nodes order cap idx ret :
array_ranges tab nodes order cap -> w2n idx<=cap -> has_word s(strlit "t")tab -> has_word s(strlit "nl")idx ->
node_link s nodes idx 0 (n2w 0) -> evaluate(publish_leaf,s)=(Some(panSem.Return ret),t) ->node_link t nodes idx 0 (n2w 0).
Proof.
intros (Lo & NR & OR) Ix T I Parent Run.
destruct(return_after_store _ _ _ _ _ _ Run) as (u & Put & End).
destruct(stored_word _ _ _ (Var Local(strlit "nl")) _ _ (increment_eval _ _ _ (n2w 56) T) I Put) as (_ & _ & Other).
rewrite evaluate_eqn in End;cbn [evaluate_body eval] in End;destruct(_<=?_) in End;[injection End as _ <-|discriminate].
change(node_link u nodes idx 0 (n2w 0));unfold node_link;rewrite Other;[exact Parent|].
intro Eq;apply(header_outside_nodes tab nodes cap idx (n2w 0) 56);[unfold nodes_separate;pose proof(w2n_lt order);split;[lia|split;[lia|auto]]|exact Ix|reflexivity|reflexivity|symmetry;exact Eq].
Qed.
Lemma first_insert_parent {F} (s t:state 64 F) tab idx size stride keys nodes order pos cap value ret:
mapped s -> has_word s (strlit "t") tab -> FLOOKUP(locals s)(strlit "value")=Some(Val value) ->
node_header s tab (n2w 0) idx cap stride -> w2n idx<=cap -> w2n pos<cap ->
insertion_table_layout s tab keys nodes order pos size stride cap ->
evaluate(first_insert_arm,s)=(Some(panSem.Return ret),t) -> node_link t nodes idx 0 (n2w 0).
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
pose proof(in_capacity_leaf_parent entry z tab idx size stride keys nodes order pos cap value val M eq_refl eq_refl Head Ix Bound Layout Call) as Parent.
subst val;lazymatch type of Tail with evaluate(_,?st)=_=>set(pre:=st) in * end.
exact(publish_parent pre u tab nodes order cap idx ret (proj1 Layout) Ix (bind_other s (strlit "nl") (ValWord idx) (strlit "t") tab ltac:(discriminate) T) (bind_same _ _ _) Parent Tail).
Qed.
Theorem empty_table_set_parent {F} (s t:state 64 F) tab idx size stride keys nodes order pos cap value ret:
mapped s -> has_word s (strlit "t") tab -> FLOOKUP(locals s)(strlit "value")=Some(Val value) ->
root_known_empty s tab -> node_header s tab (n2w 0) idx cap stride -> w2n idx<=cap -> w2n pos<cap ->
insertion_table_layout s tab keys nodes order pos size stride cap ->
evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) -> node_link t nodes idx 0 (n2w 0).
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
exact(first_insert_parent st0 fin tab idx size stride keys nodes order pos cap value ret (mapped_preserved _ entry _ _ Call M) T0 V0 Head0 Ix Bound Layout0 R).
Qed.

Theorem singleton_linked {F} (s:state 64 F) tab keys nodes order size stride cap:
1<=cap -> ready_singleton s tab keys nodes order (n2w 0) (n2w 1) size stride cap ->
node_link s nodes (n2w 1) 0 (n2w 0) ->
linked_journal_table s tab nodes order (n2w 1) (n2w size) (n2w 1) cap (fun i=>i=n2w 1) (fun _=>n2w(size*8)).
Proof.
intros Cap Ready Parent;split;[exact(singleton_indexed s tab keys nodes order size stride cap Cap Ready)|].
rewrite word_mul_n2w;split.
- constructor.
+ intros i ->;discriminate.
+ unfold lookup_word,node_link in *;rewrite Parent;reflexivity.
+ intros i off L D;contradiction.
+ intros i L D;contradiction.
+ intros i L D;contradiction.
- destruct Ready as(_ & _ & _ & _ & Entry & Back).
intros j Small;change(w2n j<1) in Small;assert(E:w2n j=0) by lia.
rewrite <-(n2w_w2n j),E;exists(n2w 1);split;[exact Entry|].
split;[reflexivity|split;[reflexivity|unfold lookup_word,node_link in *;rewrite Back;reflexivity]].
Qed.
End Qzdb6.

Module Qzdb7.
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
Import Qz606 Qz3ab Qz41.
Import Qz76e Qz607 Qz5ba.

Import Qz2ac Qzda6.
Import Qz14e Qzdb3 Qzdaa Qz378 Qzdb0 Qz521 Qz6f5 Qz384 Qzda5 Qzda4.

Import Qz58d Qzdb4 Qzdb6 Qz58e Qz58f.
Definition storage_iteration:=match start_storage_warming with Seq _ (Seq (While _ p) _)=>p|_=>panLang.Skip end.
Definition storage_key:=match storage_iteration with Seq(Call _ _ [_;k;_]) _=>k|_=>Const(n2w 0) end.
Definition storage_set:=Call(Some(None,None))(strlit "htab_set")[loc "ak";storage_key;Const(n2w 1)].



Definition storage_rows {F}(s:state 64 F) tab cap keys nodes order pos next:=
linked_ready s tab keys nodes order 52 56 cap pos next /\backed_arrays s keys nodes order cap /\2<=cap /\0<w2n next<=cap+1 /\w2n pos<=cap /\w2n next=2*w2n pos /\exists half,cap=2*half.
Definition storage_layout {F}(s:state 64 F) tab:=exists cap keys nodes order pos next,storage_rows s tab cap keys nodes order pos next.

Local Opaque storage_key.
End Qzdb7.

Module Qzdb8.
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
Import Qz606 Qz3ab.
Import Qz76e Qz607 Qz5ba.

Import Qz2ac Qzda6.
Import Qz14e Qzdb3 Qzdaa Qz378 Qzdb0 Qz521 Qz6f5 Qz384 Qzda5 Qzda4.

Import Qz7 Qzdb4 Qzdb7 Qz41.
Definition storage_table_state {F}(s:state 64 F) tab:=
(exists keys nodes order,fresh_layout s tab keys nodes order(n2w 0)52 56 16(n2w 1) /\root_known_empty s tab /\backed_arrays s keys nodes order 16) \/storage_layout s tab.
End Qzdb8.

Module Qzdb9.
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
Import Qz606 Qz3ab.
Import Qz76e Qz607 Qz5ba.

Import Qz2ac Qzda6.
Import Qz14e Qzdb3 Qzdaa Qz378 Qzdb0 Qz521 Qz6f5 Qz384 Qzda5 Qzda4.

Import Qzdb4 Qzdb7 Qz41.
Import Qzdb8.
Definition storage_guard:=Cmp Less(Var Local warm_index)(loc "nkeys"):exp 64.
Definition storage_loop:=While storage_guard storage_iteration.
Definition after_storage_warming:=match start_storage_warming with Seq _ (Seq _ b)=>b|_=>panLang.Skip end.
End Qzdb9.

Module Qzdba.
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
Import Qz606 Qz3ab Qz41.
Import Qz76e Qz607 Qz5ba.

Import Qz2ac Qzda6.
Import Qz14e Qzdb3 Qzdaa Qz378 Qzdb0 Qz521 Qz6f5 Qz384 Qzda5 Qzda4.

Import Qzdb9 Qzdb4 Qzdb8 Qzdb7 Qz6a1 Qz7ca.
Definition prefix_snapshot (hp:word 64) (old:word_heap):heap_assertion.
Proof.
refine {|cells:=fun a=>w2n a+8<=w2n hp;holds:=fun m=>forall a,w2n a+8<=w2n hp ->m a=old a|}.
intros m other Same Old a Low;exact(eq_trans(Same a Low)(Old a Low)).
Defined.
End Qzdba.

Module Qzdbb.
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
Import Qz6f5 Qzdba Qz16b Qzdb8.
Definition destination_tables {F}(s:state 64 F) (aa ak hp:word 64):=
exists ks ns ord cap pos next sn so sc,
linked_access_table s aa cap ks ns ord pos next /\w2n ord+(cap+1)*8<=w2n ak /\
array_ranges ak sn so sc /\w2n so+(sc+1)*8<=w2n hp /\holds(journal_assertion F ak(n2w 52)sn so sc)(memory s).
End Qzdbb.

Module Qzdbc.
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
Open Scope N_scope.

Import Qz77 Qz28 Qz20 Qz21 Qz27 Qz38 Qz37 Qz76.

Import Qz83 Qz7f Qzcf Qzc8 Qzc7 Qzc Qz10 Qz80.
Import Qz4d Qz67 Qz5c Qz8c Qz50.
Import Qz51 Qz68.
Import Qzd1.
Local Opaque evaluate.
Import Qzd2.


Import Qzd3.

Import Qzd4 Qz4a Qz4e Qz63 Qz9f Qzdd Qz42 Qz73.
Import alignment.
Local Opaque guest_table.

Import Qzde.

Import Qzf2 Qz2c3 Qz2c0 Qz18 Qz2b6 Qz1bf Qz2b7.
Import Qz4e8 Qz2c4 Qz60f Qz2c2.
Import Qz6ae Qz76 Qz67 Qz40.
Import Qzd79 Qz61d.
Import Qzd7b Qz159 Qzd7c Qzd7d Qzd7e Qzd81 Qz17c Qz6f5 Qzdbb.
Definition opening_calls (name:funname):=existsb(fun f=>bool_decide(name=f))
[strlit "compute_jumpdests";strlit "frame_mem_alloc";strlit "frame_mem_mark";strlit "frame_new";strlit "frame_open";
strlit "htab_count";strlit "htab_new_scratch";strlit "lst_new_scratch";strlit "memzero";strlit "scratch_alloc";strlit "scratch_mark";strlit "trap_with"].
Example opening_heap_table:List.forallb(entry_ok(strlit "heap_ptr")opening_calls)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Example opening_heap_check:keeps_key(strlit "heap_ptr")opening_calls(function_body guestFn_frame_open)=true.
Proof. vm_compute;reflexivity. Qed.

Theorem opening_heap_frame {F}(s t:state 64 F)parent kind msg hp fp sp ret:
mapped s ->empty_word s ->arena_pointers s hp fp sp ->ordered_arenas hp fp sp ->
(w2n msg+176<=w2n fp \/w2n sp<=w2n msg) ->w2n msg+176<=dimword 64 ->
w2n(load_table(memory s)msg 120)+63<dimword 64 ->
FLOOKUP(globals s)(strlit "ev")=Some(ValWord parent) ->continuation_word s ->
has_word s(strlit "kind")kind ->has_word s(strlit "msg")msg ->
evaluate(function_body guestFn_frame_open,s)=(Some(panSem.Return ret),t) ->
heap_ptr_at t hp /\(forall a,w2n a<scratchStart ->memory t a=memory s a) /\
exists child,ret=ValWord child /\scratchStart<=w2n child /\handler_frame_cells child.
Proof.
intros Map Empty Ptr Order Sep Room Fit Ev Cont K Msg E.
assert(Arenas:guest_arenas s)by(exists hp,fp,sp;auto).
pose proof(run_keeps_key _ _ opening_heap_table (function_body guestFn_frame_open,s) (proj1 Map) opening_heap_check _ t E)as Heap.
destruct Ptr as(Hp & Fp & Sp);destruct Order as(_ & Limit & InitialFloor & Ord & _).
assert(Ht:heap_ptr_at t hp)by(unfold heap_ptr_at;rewrite Heap;exact Hp).
assert(Post:(forall a,w2n a<scratchStart ->memory t a=memory s a) /\exists child,ret=ValWord child /\scratchStart<=w2n child /\handler_frame_cells child).
{
destruct (frame_open_link s t parent kind msg ret Ev Cont K Msg E) as (active & rec & prev & Ret & Global & _).
destruct (returned_decl _ _ _ _ _ _ _ E) as (pv & last & Read & Body & ->).
change (FLOOKUP (globals s) (strlit "ev")=Some pv) in Read;rewrite Ev in Read;injection Read as <-.
destruct (returned_bind_state _ _ _ _ _ _ _ _ Body) as (vs & pc & ls & sh & val & u & z & Args & Lookup & New & Tail & ->).
assert (Arg:vs=[ValWord msg]).
{ cbn [extra.OPT_MMAP eval set_var set_locals locals] in Args;rewrite FLOOKUP_UPDATE in Args;cbn in Args;rewrite Msg in Args;injection Args as <-;reflexivity. }
subst vs.
assert (Fn:FLOOKUP guest_table (strlit "frame_new")=Some([(strlit "msg",One)],(function_body guestFn_frame_new,One))) by (vm_compute;reflexivity).
unfold lookup_code in Lookup;cbn [set_var set_locals code] in Lookup;rewrite (proj1 Map),Fn in Lookup;destruct (_ && _)%bool in Lookup;[injection Lookup as <- <- <-|discriminate Lookup].
lazymatch type of New with evaluate(_,?st)=_=>set (entry:=st) in New end.
destruct (frame_new_publishes_message entry u msg val Map eq_refl New) as (child & -> & Arena & Cells & Field).
lazymatch type of Tail with evaluate(_,?st)=_=>set (v:=st) in Tail end.
assert (Ch:has_word v (strlit "child") child) by (unfold v,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
pose proof (returns_binding_sound _ _ checked_open_return v z child ret Ch Tail) as Result.
rewrite Result in Ret;injection Ret as <-.
assert (Cv:code v=guest_table) by exact (eq_trans (evaluate_code_invariant _ _ _ _ New) (proj1 Map)).
assert(Av:guest_arenas v) by exact(frame_new_keeps_arenas entry u _ Map Arenas New Logic.I).
destruct(frame_open_tail_record_floor v z child parent kind msg ret Cv Av Arena (continuation_word_preserved _ _ _ _ (Cont:continuation_word entry) New))
as(ptr & Cur & Floor);try exact Ch;try exact Tail;try solve[unfold v,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;assumption || reflexivity].
destruct(continuation_record_writes v z child parent kind msg ret Cv Arena (continuation_word_preserved _ _ _ _ (Cont:continuation_word entry) New))as(ptr2 & Cur2 & Gap & Written);try exact Ch;try exact Tail;try solve[unfold v,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;assumption || reflexivity].
rewrite Cur in Cur2;injection Cur2 as <-.
split;[|exists child;split;[exact Result|split;[lia|exact Cells]]].
intros a Below;change(memory z a=memory s a);rewrite Written by(left;lia);change(memory u a=memory entry a).
exact(frame_new_preserves_heap entry u msg fp sp (load_table(memory s)msg 120)(load_table(memory s)msg 40)(load_table(memory s)msg 48) (ValWord child) Map Arenas Empty eq_refl Fp Sp Ord Sep Room
(load_cell_word s msg 120)
Fit (load_cell_word s msg 40)
(load_cell_word s msg 48) New a Below).
}
exact(conj Ht Post).
Qed.
End Qzdbc.

Module Qzdbd.
Import Base Classical.
Import words alignment.
Import extra.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters SourceSemantics.
Import Ast.
Import Qz1e Qz3 Qz5 Qz81 Qze1 Qz2ac Qz18 Qz23 Qz450 Qz3de Qz2ea Qz771 Qz89b Qz8ae Qz5d5 Qz330 Qz63 Qz2e0 Qz897 Qz899 Qz3b4 Qz3da Qz49e Qz2c2 Qzd4 Qz32b Qz3b5 Qz896 Qz1 Qz4a Qz1da Qzef Qz3b6 Qz3dc.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Qzde Qz2c4.
Import Qz8af Qz6f5 Qzdbc Qzd7b.
Definition empty_message {F}(s:state 64 F)msg te:=w2n msg+176<=scratchStart /\w2n te+200<=w2n msg /\
gas_cell s msg 8=panSem.Word te /\gas_cell s te 152=panSem.Word(n2w 0).
Theorem opened_root_heap_words input ctxt s0 k x ls rt t child lower:
evaluate_decls(set_structs ctxt(sourceInitialState input)) guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1e.entry_call start(lower+1) ->saved_pair_words Qz1e.entry_call start(lower+1) ->
reached Qz1e.entry_call start root_open x ->
Qz81.entry_call x(strlit "frame_open")[Var Local(strlit "msg");Const(n2w 0)] frame_open_body ls rt ->
evaluate(frame_open_body,set_locals ls(dec_clock x))=(Some(panSem.Return(ValWord child)),t) ->
lower<=clock t ->forall msg,has_word x(strlit "msg")msg ->w2n msg+176<=scratchStart ->
gas_cell t child 112=panSem.Word msg /\(forall a,w2n a<scratchStart ->memory t a=memory x a).
Proof.
intros D start U P Site Enter Run Time msg Mx Sized.
assert(C:code start=guest_table)by exact(evaluate_decls_functions _ guestAst s0 D).
assert(M:mapped start)by(split;[exact C|exact(declaration_domain guestAst _ s0 D)]).
assert(B:base_addr start=n2w sourceBase)by exact(declaration_base _ _ _ D).
set(en:=set_locals ls(dec_clock x)) in *.
assert(Visit:reached Qz1e.entry_call start frame_open_body en).
{ eapply reached_child;[exact Site|unfold root_open;apply bound_run with(rt:=rt);exact Enter]. }
assert(Me:=path_mapped _ _ _ _ M Visit).
pose proof(opening_uses_clock en t _ Run)as Strict.
pose proof(opening_entry_arenas start en (lower+1) M B U P Visit ltac:(lia))as Arena.
assert(Binds:has_word en(strlit "kind")(n2w 0) /\exists msg,has_word x(strlit "msg")msg /\has_word en(strlit "msg")msg).
{ destruct Enter as(vs & Args & Lookup & Tick).
cbn [extra.OPT_MMAP eval]in Args;destruct(FLOOKUP(locals x)(strlit "msg"))as[v|]eqn:V in Args;[injection Args as <-|discriminate Args].
unfold lookup_code in Lookup;rewrite(path_code _ _ C _ _ Site),open_decl in Lookup.
destruct(_ && _)%bool eqn:Sh in Lookup;[injection Lookup as L _|discriminate Lookup].
apply andb_true_iff in Sh as(_ & S);apply bool_decide_spec in S;inversion S as[|a a' b b' Shape Rest];subst.
destruct(shaped_one v (eq_sym Shape))as[other ->].
unfold en,has_word;cbn [set_locals locals];split;[vm_compute;reflexivity|exists other;split;[exact V|vm_compute;reflexivity]]. }
destruct Binds as(Kind & m & Arg & Msg);unfold has_word in Arg,Mx;rewrite Mx in Arg;injection Arg as <-.
destruct(Arena)as(hp & fp & sp & (Hp & Fp & Sp) & Lo & Hi & Floor & Order & Top & Ah & Af & As_).
pose proof(installed_frame_words input ctxt s0 k Qz1e.entry_call frame_open_body en (strlit "evm_empty") D Visit ltac:(cbn;auto))as Empty.
pose proof(installed_frame_words input ctxt s0 k Qz1e.entry_call frame_open_body en (strlit "cur_cont") D Visit ltac:(cbn;auto))as Cur.
destruct(installed_frame_words input ctxt s0 k Qz1e.entry_call frame_open_body en (strlit "ev") D Visit ltac:(cbn;auto))as(parent & Ev).
assert(Gap:w2n msg+176<=w2n fp)by lia.
assert(Room:w2n msg+176<=dimword 64)by(pose proof(w2n_lt fp);lia).
set(len:=load_table(memory en)msg 120);pose proof(load_cell_word en msg 120)as L.
pose proof(returned_frame_open_length en t parent msg fp sp len _ Me Ev Msg Fp Sp Order (or_introl Gap) Room L Run)as Fit.
destruct(frame_open_disjoint_memory en t parent(n2w 0)msg fp sp len _ _ _ Me Ev Cur Kind Msg Fp Sp Order
(or_introl Gap) Room L Fit (load_cell_word en msg 40)(load_cell_word en msg 48) Run)as(ch & _ & Ret & _ & _ & Field & _).
injection Ret as <-.
destruct(opening_heap_frame en t parent(n2w 0)msg hp fp sp _ Me Empty (conj Hp(conj Fp Sp))
(conj Lo(conj Hi(conj Floor(conj Order(conj Top(conj Ah(conj Af As_))))))) (or_introl Gap) Room Fit Ev Cur Kind Msg Run)as(_ & Keep & _).
exact(conj Field Keep).
Qed.
Theorem opened_system_environment_heap input ctxt s0 k x ls rt t child lower:
evaluate_decls(set_structs ctxt(sourceInitialState input)) guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1e.entry_call start(lower+1) ->saved_pair_words Qz1e.entry_call start(lower+1) ->
reached Qz1e.entry_call start root_open x ->
Qz81.entry_call x(strlit "frame_open")[Var Local(strlit "msg");Const(n2w 0)] frame_open_body ls rt ->
evaluate(frame_open_body,set_locals ls(dec_clock x))=(Some(panSem.Return(ValWord child)),t) ->
lower<=clock t ->forall msg te,has_word x(strlit "msg")msg ->empty_message x msg te ->
gas_cell t child 112=panSem.Word msg /\empty_message t msg te /\(forall a,w2n a<scratchStart ->memory t a=memory x a).
Proof.
intros D start U P Site Enter Run Time msg te Named (Sized & OrderEnv & Link & Zero).
destruct(opened_root_heap_words input ctxt s0 k x ls rt t child lower D U P Site Enter Run Time msg Named Sized)as(Field & Keep).
split;[exact Field|split;[|exact Keep]].
split;[exact Sized|split;[exact OrderEnv|]].
split;unfold gas_cell;rewrite Keep;[exact Link|rewrite frame_slot_offset by(pose proof(w2n_lt msg);unfold scratchStart in *;change(dimword 64)with 18446744073709551616;lia);lia|exact Zero|rewrite frame_slot_offset by(pose proof(w2n_lt msg);lia);lia].
Qed.
Theorem opened_system_environment input ctxt s0 k x ls rt t child lower:
evaluate_decls(set_structs ctxt(sourceInitialState input)) guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1e.entry_call start(lower+1) ->saved_pair_words Qz1e.entry_call start(lower+1) ->
reached Qz1e.entry_call start root_open x ->
Qz81.entry_call x(strlit "frame_open")[Var Local(strlit "msg");Const(n2w 0)] frame_open_body ls rt ->
evaluate(frame_open_body,set_locals ls(dec_clock x))=(Some(panSem.Return(ValWord child)),t) ->
lower<=clock t ->forall msg te,has_word x(strlit "msg")msg ->empty_message x msg te ->
gas_cell t child 112=panSem.Word msg /\empty_message t msg te.
Proof.
intros D start U P Site Enter Run Time msg te Mx Empty.
destruct(opened_system_environment_heap input ctxt s0 k x ls rt t child lower D U P Site Enter Run Time msg te Mx Empty)as(Field & Env & _);auto.
Qed.
End Qzdbd.

Module Qzdbe.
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


Lemma process_message_open_prefix {F}(s b:state 64 F)msg:
caller_path(child_binding(strlit "frame_open"))root_open b process_body s ->has_word s(strlit "msg")msg ->
has_word b(strlit "msg")msg /\memory b=memory s.
Proof.
intros Path Msg;pose proof(caller_follows_spine _ _ _ _ _ Path)as Steps.
change(follows_route [seq_second;seq_second;declaration_tail;declaration_tail]
(Seq depth_guard_command guarded_open)s root_open b)in Steps.
destruct Steps as(x & u & [= <-] & Guard & x1 & v & [= <-] & Skip & x2 & w & [= <-] & Parent & x3 & z & [= <-] & Cont & _ & <-).
inversion Guard;subst;match goal with E:evaluate(depth_guard_command,_)=(None,_) |- _=>apply depth_guard_state in E;subst end.
unfold guarded_open in Skip;inversion Skip;subst;match goal with E:evaluate(panLang.Skip,_)=(None,_) |- _=>rewrite evaluate_eqn in E;injection E as <- end.
unfold parent_bind in Parent;inversion Parent;subst;unfold parent_cont_bind in Cont;inversion Cont;subst.
split;[unfold has_word;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Msg|reflexivity].
Qed.
End Qzdbe.

Module Qzdbf.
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
Import Qz4a1 Qza1 Qzf5 Qzd0.
Import Qz51 Qz4a2 Qz4a6 Qz50 Qz74 Qz4a5 Qz376 Qz385 Qz384.
Import Qz4a7.
Import Qz31b Qz4a8 Qz8da Qz8be Qz8db Qz8bc Qz8cc Qz4f9 Qz8ae Qz5d5 Qz330 Qz776 Qze3 Qz2ac Qz4ff.
Import Qz159 Qz8cf Qz8e0 Qz770 Qz3de Qz450 Qz23.
Import SourceSemantics.
Local Opaque guestAst guest_table evaluate.
Theorem system_message_authorization input ctxt s0 k last msg lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->
let start:=set_clock k s0 in reached Qz1e.entry_call start system_route last ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
lower<=clock last ->has_word last(strlit "m")msg ->
exists te,sourceBase<=w2n te /\w2n te+200<=w2n msg /\w2n msg+176<=scratchStart /\
gas_cell last msg 8=panSem.Word te /\gas_cell last te 152=panSem.Word(n2w 0).
Proof.
intros D start Site U P Time M.
assert(Map0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(declaration_base _ _ _ D)as B;pose proof(proj1 Map0)as C.
destruct(reached_system_first_read_target start last C Site)as(sys & mid & ex & ef & ptr & ev & mark & after & Root & Route & _ & _ & _ & Target & _).
assert(Last:has_word last(strlit "target")ptr).
{ unfold has_word;rewrite(lexical_slot _ _ _ _ (strlit "target") _ _ system_prefix_to_out ltac:(vm_compute;reflexivity) (path_code _ _ C _ _ Root) Route);exact Target. }
destruct(recover_route _ _ _ _ _ _ system_constructor_route C Site)as(en & At & Steps).
pose proof(route_reaches _ _ _ _ _ Steps)as Reach.
pose proof(path_clock_bound _ _ _ _ Reach)as Order.
pose proof(paired_earlier_constructors start lower Map0 B U P _ en (or_introl eq_refl) At ltac:(lia))as Arena.
pose proof(path_mapped _ _ _ _ Map0 At)as Map.
assert(T:has_word en(strlit "target")ptr).
{ unfold has_word in Last|-*;rewrite(lexical_slot _ _ _ _ (strlit "target") _ _ system_constructor_route ltac:(vm_compute;reflexivity) (proj1 Map) Steps)in Last;exact Last. }
destruct(constructed_system_environment input ctxt s0 k en ptr D At T)as(te & Te & Low & Top & Al & Zero & Next & Gap).
rewrite(proj1 system_fields_shape),(proj2 system_fields_shape) in Steps.
destruct Steps as(q & u & [= <-] & New & Rest).
assert(Fn:FLOOKUP guest_table(strlit "msg_new")=Some([],(function_body guestFn_msg_new,One))) by(vm_compute;reflexivity).
inversion New;subst.
- match goal with E:Qz81.entry_call _ _ _ _ _ _ |- _=>destruct E as(vs & _ & L & _);
pose proof(mapped_body _ _ _ _ _ _ _ _ _ (proj1 Map) Fn L) as Bad;discriminate Bad end.
- lazymatch goal with E:Qz81.entry_call _ _ _ _ _ _,B:evaluate(_,?st)=(Some(panSem.Return _),_) |- _=>
destruct E as(vs & _ & L & _);pose proof(mapped_body _ _ _ _ _ _ _ _ _ (proj1 Map) Fn L) as Eq;rewrite Eq in B;
pose proof(mapped_preserved _ _ _ _ B Map) as Mu;
destruct(new_message_heap_prefix st _ _ (proj1 Map) B)as(base & Old & Ret & Keep);
change(heap_ptr_at en base)in Old;unfold heap_ptr_at in Old,Next;rewrite Next in Old;injection Old as <-;
destruct(constructed_region st _ _ (proj1 Map) Arena B) as(m & Eqm & Region);rewrite Ret in Eqm;injection Eqm as <-;subst end.
lazymatch type of Rest with follows_route _ _ ?st _ _=>set(entry:=st) in Rest end.
assert(W:has_word entry(strlit "m")(heap_next te(n2w 200))) by(unfold entry,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
set(m:=heap_next te(n2w 200))in *.
assert(Tb:has_word entry(strlit "te")te)by(unfold entry,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Te).
assert(Range:w2n m+176<=scratchStart)by(destruct Region as(hp & fp & sp & Ptr & Order' & Bound);destruct Order' as(_ & Hi & _);change(w2n hp<=scratchStart)in Hi;lia).
assert(Room:w2n m+176<=dimword 64)by(change(dimword 64)with 18446744073709551616;change(w2n m+176<=2952790016)in Range;lia).
set(slot:=(te+n2w 152)%w).
assert(A:w2n slot=w2n te+152)by(unfold slot;rewrite frame_slot_offset by lia;reflexivity).
assert(Z:memory entry slot=panSem.Word(n2w 0)).
{ unfold entry;cbn[set_var set_locals memory];rewrite Keep by lia;exact Zero. }
assert(Fact:environment_fact te slot (panSem.Word(n2w 0)) false entry m).
{ split;[exact Mu|split;[exact W|split;[exact Region|split;[exact Tb|split;[discriminate|split;[lia|exact Z]]]]]]. }
destruct(installed_environment_fields te slot (panSem.Word(n2w 0)) entry last m Fact Rest)as(_ & Ml & _ & _ & Field & _ & Clean).
unfold has_word in Ml,M;rewrite M in Ml;injection Ml as <-;exists te;auto 6.
Qed.
End Qzdbf.

Module Qzdc0.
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
Import Qzaae Qzaad.
Import Qzaaf Qz8b5 Qz8b1.
Import Qz1c4 Qz362 Qz544.
Definition delegation_site (p:prog 64):=match p with
|Call _ f _|DecCall _ _ f _ _=>bool_decide(f=strlit "set_delegation")|_=>false end.
Definition auth_guard:=Cmp NotEqual (header_load(strlit "te")152)(Const(n2w 0)).
Definition auth_work:=match depth_authorizations with If _ yes _=>yes|_=>Skip end.
Example authorization_shape:depth_authorizations=If auth_guard auth_work Skip.
Proof. reflexivity. Qed.
Example nested_delegation_excluded:forallb(excluded_entry delegation_site nested_prepare)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma zero_authorization_test {F}(s:state 64 F) te w:
has_word s(strlit "te")te ->gas_cell s te 152=panSem.Word(n2w 0) ->
eval s auth_guard=Some(ValWord w) ->w=n2w 0.
Proof.
intros Te V Test;unfold auth_guard in Test;cbn [eval]in Test.
destruct(eval s(header_load(strlit "te")152))as[[[val]| |]|]eqn:R;try discriminate Test.
destruct(local_field_pointer s _ _ val R)as(p & P & Read);unfold has_word in P,Te;rewrite Te in P;injection P as <-.
rewrite V in Read;injection Read as <-;now injection Test.
Qed.
Lemma zero_authorization_excludes {F}(s t:state 64 F)te site:
code s=guest_table ->has_word s(strlit "te")te ->gas_cell s te 152=panSem.Word(n2w 0) ->
reached depth_authorizations s site t ->delegation_site site=false.
Proof.
intros C Te V R;rewrite authorization_shape in R;destruct(reach_first _ _ _ _ R)as[(<- & _)|(q & u & Edge & Tail)];[reflexivity|].
inversion Edge;subst;match goal with H:eval _ auth_guard=Some(ValWord ?w) |- _=>rewrite(zero_authorization_test _ te w Te V H)in Tail end.
exact(excluded_reach _ _ nested_delegation_excluded Skip _ site t C eq_refl Tail).
Qed.
Definition dispatch_after_authorizations:=match after_message_read with Dec _ _ _ (Seq _ q)=>q|_=>Skip end.
Example depth_environment_shape:after_message_read=Dec(strlit "te") One (header_load(strlit "msg")8)
(Seq depth_authorizations dispatch_after_authorizations).
Proof. reflexivity. Qed.
Example dispatch_suffix_excludes:excludes_site delegation_site nested_prepare dispatch_after_authorizations=true.
Proof. vm_compute;reflexivity. Qed.
Lemma empty_depth_no_delegation {F}(en t:state 64 F) ev msg te site:
code en=guest_table ->FLOOKUP(globals en)(strlit "ev")=Some(ValWord ev) ->
memaddrs en(ev+n2w 112)%w ->gas_cell en ev 112=panSem.Word msg ->
gas_cell en msg 8=panSem.Word te ->gas_cell en te 152=panSem.Word(n2w 0) ->
reached depth_prepare en site t ->delegation_site site=false.
Proof.
intros C Ev De Msg Te Zero R;rewrite depth_message_origin in R.
destruct(reach_first _ _ _ _ R)as[(<- & _)|(a & u & Edge & Tail)];[reflexivity|];inversion Edge;subst.
- exact(excluded_reach _ _ nested_delegation_excluded Skip _ _ _ C eq_refl Tail).
- match goal with E:evaluate(Skip,_)=(None,_) |- _=>rewrite evaluate_eqn in E;injection E as <- end.
destruct(reach_first _ _ _ _ Tail)as[(<- & _)|(q & v & E & Path)];[reflexivity|];unfold depth_message_decl in E;inversion E;subst.
match goal with H:eval en _=Some _ |- _=>rewrite(frame_slot_read en ev 112 msg Ev De Msg)in H;injection H as <- end.
rewrite depth_environment_shape in Path.
set(ms:=set_var(strlit "msg")(ValWord msg)en)in *.
assert(Bind:has_word ms(strlit "msg")msg)by(unfold ms,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Read:forall v,eval ms(header_load(strlit "msg")8)=Some v ->v=ValWord te).
{ intros v H;unfold header_load in H;cbn[eval]in H;rewrite(increment_eval ms _ _ (n2w 8) Bind)in H;cbn[ValWord mem_load mem_load_f is_wf_shape]in H.
destruct(classical_dec _)in H;[change(memory ms(msg+n2w 8)%w)with(gas_cell en msg 8)in H;rewrite Te in H;now injection H|discriminate H]. }
destruct(reach_first _ _ _ _ Path)as[(<- & _)|(q & v & Step & More)];[reflexivity|];inversion Step;subst.
match goal with H:eval ms _=Some _ |- _=>pose proof(Read _ H)as -> end.
destruct(reach_first _ _ _ _ More)as[(<- & _)|(q & v & Step' & Rest)];[reflexivity|];inversion Step';subst.
+ refine(zero_authorization_excludes (set_var(strlit "te")(ValWord te)ms) t te site C _ Zero Rest);unfold has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
+ refine(excluded_reach _ _ nested_delegation_excluded _ _ _ _ _ dispatch_suffix_excludes Rest).
match goal with E:evaluate(depth_authorizations,_)=(None,_) |- _=>exact(eq_trans(evaluate_code_invariant _ _ _ _ E)C) end.
Qed.
End Qzdc0.

Module Qzdc1.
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
Theorem system_packet_before_incorporation input ctxt s0 k before out lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->
let start:=set_clock k s0 in
unpaired_releases_from Qz1e.entry_call start(lower+1) ->saved_pair_words Qz1e.entry_call start(lower+1) ->
opened_tail_preserves_marks start lower ->
reached Qz1e.entry_call start system_incorporate_then_mark before ->has_word before(strlit "out")out ->lower<=clock before ->
returned_packet before out.
Proof.
intros D start U P Process Parent Out Time.
assert(C:code start=guest_table)by exact(evaluate_decls_functions _ guestAst s0 D).
assert(M:mapped start)by(split;[exact C|exact(declaration_domain guestAst _ s0 D)]).
assert(B:base_addr start=n2w sourceBase)by exact(declaration_base _ _ _ D).
destruct(system_incorporation_message start before out C Parent Out)as(call & en & ret & msg & Site & Msg & Enter & In & Run & Frame & Mem & T & Strict).
pose proof(evaluate_clock _ _ _ _ Run)as EndTime.
destruct(system_message_target start call msg (lower+1) M B Site U P ltac:(lia) Msg)as(ptr & Low & Region & Value).
assert(R:allocated_region en msg /\ gas_cell en msg 24=panSem.Word ptr).
{ change(allocated_region(state_frame en)msg /\gas_cell(state_frame en)msg 24=panSem.Word ptr);rewrite Frame;auto. }
destruct R as(R & V).
assert(Packet:returned_packet ret out).
{ refine(ordinary_target_packet en ret msg ptr out (path_code _ _ C _ _ Enter) In R V Low Run _).
intros x mid frame At Call Cut;pose proof(reached_trans _ _ _ _ _ _ Enter At)as Root.
destruct(wrapper_frame_record start x mid process_body frame lower M B U P (or_introl eq_refl) Root Call ltac:(lia))as(Floor & Fit & _).
destruct(opened_process_returns_marks input ctxt s0 k lower D U P Process x mid frame Root Call ltac:(lia))as(sp & fp & X & Y & Bound & Al & Ord).
split;[exact Floor|split;[change(w2n frame+280<=18446744073709551616);change(w2n frame+280<=2965299200)in Fit;lia|]].
exists sp,fp;auto. }
destruct Packet as(sp & fp & H & Ord);exists sp,fp;rewrite Mem;auto.
Qed.
End Qzdc1.

Module Qzdc2.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz8af Qz8b0 Qz8b2 Qz899 Qz54 Qzd4 Qz378 Qz5 Qz3 Qz81 Qze1 Qz64e Qz14b Qzd86 Qz6e5 Qz55 Qz36d Qz36e Qz867 Qz2b5 Qz1 Qz173.
Open Scope N_scope.


Definition restore_body:=function_body guestFn_state_restore.






Local Opaque evaluate guest_table restore_body.
End Qzdc2.

Module Qzdc3.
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
Import Qz4a1 Qz4a2 Qz4a6 Qzdf Qz320.
Local Opaque route_site evaluate guestAst guest_table.
Import Qzd76.
Lemma output_prefix_heap {F}(s t:state 64 F)q hp fp sp:
code s=guest_table ->arena_pointers s hp fp sp ->ordered_arenas hp fp sp ->follows_route out_path route_body s q t ->
let next:=heap_next hp(n2w 96) in arena_pointers t next fp sp /\ordered_arenas next fp sp /\w2n hp+96<=w2n next /\forall a,w2n a+8<=w2n hp ->memory t a=memory s a.
Proof.
intros C P O H next;unfold next;rewrite route_prefix_shape in H.
destruct H as(p & a & [= <-] & Skip & b & v & [= <-] & Alloc & c & z & [= <-] & Clear & f & last & [= <-] & Decl & Q & T);subst q t.
inversion Skip;subst;match goal with E:evaluate(panLang.Skip,_)=(None,_) |- _=>rewrite evaluate_eqn in E;injection E as <- end.
unfold obtain_output in Alloc;inversion Alloc;subst.
- match goal with E:Qz81.entry_call _ _ _ _ _ _ |- _=>destruct E as(vs & Args & L & _);injection Args as <-;
unfold lookup_code in L;rewrite C,alloc_lookup_fields in L;destruct(_ && _)%bool in L;discriminate L end.
- match goal with Enter:Qz81.entry_call _ _ _ _ _ _,Body:evaluate(_,_)=(Some(panSem.Return _),_) |- _=>
destruct Enter as(vs & A & L & _);injection A as <-;rewrite C in L;
destruct(alloc_array_call _ _ _ _ (dec_clock s) _ hp fp sp _ C P O L Body) as(-> & Room & New & Order & Mem) end.
change(w2n hp+96<=w2n(heap_next hp(n2w 96))) in Room.
unfold after_output in Clear;inversion Clear;subst.
assert(Cu:code u=guest_table) by exact(eq_trans(evaluate_code_invariant _ _ _ _ H7) C).
lazymatch goal with E:evaluate(output_clear,?st)=(None,?u) |- _=>
assert(AtOut:eval st(loc "out")=Some(ValWord hp)) by(unfold loc;cbn [eval set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity);
pose proof(dynamic_clear_range st u (loc "out")(Const(n2w 96)) hp 96
Cu AtOut eq_refl ltac:(vm_compute;reflexivity)
ltac:(pose proof(w2n_lt(heap_next hp(n2w 96)));lia) E) as (Loc & Glob & Clean) end.
unfold frame_local in Decl;inversion Decl;subst;split;[unfold arena_pointers;cbn[set_var set_locals globals];rewrite Glob;exact New|split;[exact Order|split;[exact Room|]]].
intros cell Below;cbn[set_var set_locals memory];rewrite Clean.
+ cbn[set_var set_locals memory];rewrite Mem;reflexivity.
+ left;lia.
Qed.
End Qzdc3.

Module Qzdc4.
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
Import Qz4a1 Qza1 Qzf5 Qzd0.
Import Qz51 Qz4a2 Qz4a6 Qz50 Qz74 Qz4a5 Qz376 Qz385 Qz384.
Import Qz4a7.
Import Qz31b Qz4a8 Qz8da Qz8be Qz8db Qz8bc Qz8cc Qz4f9 Qz8ae Qz5d5 Qz330 Qz776 Qze3 Qz2ac Qz4ff.
Import Qz159 Qz8cf Qz8e0 Qz770 Qz3de Qz450 Qz23.
Import SourceSemantics.
Local Opaque guestAst guest_table evaluate.
Import Qz8e2 Qz8e3 Qz8d0 Qz8e4.
Import Qz8e5 Qz4b7.
Section Flag.
Context {F:Type}(entry:state 64 F)(msg:word 64).
Context (slot:N)(slot_range:56<=slot<=80).
Definition value_fact (early:bool)(s:state 64 F):=mapped s /\has_word s(strlit "m")msg /\allocated_region s msg /\
gas_cell s msg slot=gas_cell entry msg slot /\(early=true ->locals s=locals entry /\globals s=globals entry).
Definition value_phase early ds p:=forall s last,value_fact early s ->follows_route ds p s system_route last ->gas_cell last msg slot=gas_cell entry msg slot.
Lemma value_store early off e ds b:
(early=true /\ off+8<=slot /\List.In e system_scalar_rhs \/slot<off<176) ->
Store(increment(strlit "m")(n2w off))e<>b ->scalar_inputs entry ->
value_phase early ds b ->value_phase early (seq_second::ds)(Seq(Store(increment(strlit "m")(n2w off))e)b).
Proof.
intros Bound Dist Width More s last (Map & M & Region & Old & Eq) (q & u & [= <-] & Edge & Tail).
inversion Edge;subst;[congruence|].
match goal with W:evaluate(Store _ _,s)=(None,u) |- _=>pose proof(store_keeps_bindings _ _ _ _ W)as(L & G);rename W into Run end.
apply(More u last);[|exact Tail];split;[eapply mapped_preserved;eassumption|split;[unfold has_word;now rewrite L|split;[eapply region_globals;eassumption|split]]].
- destruct Region as(hp & fp & sp & Ptr & Ord & End);pose proof(w2n_lt hp)as Top;rewrite <-Old;unfold gas_cell.
destruct Bound as[(-> & Small & Member)|Large].
+ destruct(Eq eq_refl)as(Le & Ge).
destruct(bounded_store_effect _ _ s u None _ 8 (increment_eval s _ msg(n2w off) M)
ltac:(rewrite frame_slot_offset by lia;lia) ltac:(intros v E;pose proof(Width s Le Ge e Member v E);lia) Run)as(_ & Keep).
apply Keep;right;rewrite !frame_slot_offset by lia;lia.
+ apply(store_above s u _ _ (msg+n2w off)%w(w2n msg+off) Map (increment_eval _ _ _ _ M) ltac:(rewrite frame_slot_offset by lia;lia) Run);rewrite frame_slot_offset by lia;lia.
- intro Paid;rewrite L,G;exact(Eq Paid).
Qed.
Lemma value_table early key args b ds:key<>strlit "m" ->b<>function_body guestFn_htab_new ->
value_phase false ds b ->value_phase early (binding_tail::ds)(DecCall key One(strlit "htab_new")args b).
Proof.
intros Ne Dist More s last (Map & M & (hp & fp & sp & Ptr & Ord & End) & Old & Eq) (q & u & [= <-] & Edge & Tail).
assert(Fn:FLOOKUP guest_table(strlit "htab_new")=Some([(strlit "key_len",One);(strlit "cap",One)],(function_body guestFn_htab_new,One))) by(vm_compute;reflexivity).
inversion Edge;subst.
- match goal with E:Qz81.entry_call _ _ _ _ _ _ |- _=>destruct E as(vs & _ & L & _);exfalso;apply Dist;exact(mapped_body _ _ _ _ _ _ _ _ _ (proj1 Map) Fn L) end.
- match goal with E:Qz81.entry_call _ _ _ _ _ _,B:evaluate(_,_)=(Some(panSem.Return _),_) |- _=>
destruct E as(vs & _ & L & _);pose proof(proj1(new_table_effect _ _ _ _ _ _ _ (msg+n2w slot)%w L Map B)) as Frame;
pose proof(mapped_preserved _ _ _ _ B Map) as Mt end.
destruct(Frame _ _ _ Ptr Ord ltac:(rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia)) as(next & P & O & Grow & Clean).
eapply More;[|exact Tail];split;[exact Mt|split].
+ unfold has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);[congruence|exact M].
+ split;[exists next,fp,sp;split;[exact P|split;[exact O|lia]]|split;[unfold gas_cell;cbn[set_var set_locals memory];rewrite Clean;exact Old|discriminate]].
Qed.
Lemma value_skip early ds b:Skip<>b ->value_phase early ds b ->value_phase early (seq_second::ds)(Seq Skip b).
Proof.
intros Dist More s last H (q & u & [= <-] & Edge & Tail);inversion Edge;subst;[congruence|].
match goal with E:evaluate(Skip,_)=(None,_) |- _=>rewrite evaluate_eqn in E;injection E as <- end;eapply More;eassumption.
Qed.
Theorem constructed_value_footprint:scalar_inputs entry ->value_phase true system_field_steps system_fields.
Proof.
intro Width;repeat first [apply value_store;[first[right;split;lia|left;split;[reflexivity|split;[lia|cbn[system_scalar_rhs List.In];tauto]]]|discriminate|exact Width|]|
apply value_table;[discriminate|discriminate|]|apply value_skip;[discriminate|]].
intros s last (_ & _ & _ & Old & _) (_ & <-);exact Old.
Qed.
End Flag.

Theorem system_value_after_fields {F}(entry last:state 64 F) slot (slot_range:56<=slot<=80) msg te target data len be sender c n:
mapped entry ->has_word entry(strlit "m")msg ->allocated_region entry msg ->
has_word entry(strlit "te")te ->has_word entry(strlit "target")target ->
has_word entry(strlit "data")data ->has_word entry(strlit "data_n")len ->
FLOOKUP(globals entry)(strlit "be")=Some(ValWord be) ->
FLOOKUP(globals entry)(strlit "vm_system_address")=Some(ValWord sender) ->
FLOOKUP(locals entry)(strlit "code")=Some(panSem.RStruct[ValWord c;ValWord n]) ->
follows_route system_field_steps system_fields entry system_route last ->
gas_cell last msg slot=gas_cell entry msg slot.
Proof.
intros Map M Region T Target Data Len Be Sender Code Route.
refine(constructed_value_footprint entry msg slot slot_range _ entry last _ _);[|split;[exact Map|split;[exact M|split;[exact Region|split;[reflexivity|auto]]]]|exact Route].
intros s L G e Member v V;unfold has_word in *;cbn[system_scalar_rhs List.In]in Member.
repeat destruct Member as[<-|Member];try contradiction;
cbn[eval extra.OPT_MMAP]in V;rewrite ?L,?G,?T,?Target,?Data,?Len,?Be,?Sender,?Code in V;
injection V as <-;reflexivity.
Qed.
Lemma fresh_value_region {F}(s t:state 64 F) ret j:j<22 ->code s=guest_table ->guest_arenas s ->
evaluate(function_body guestFn_msg_new,s)=(Some(panSem.Return ret),t) ->
exists m,ret=ValWord m /\allocated_region t m /\gas_cell t m (8*j)=panSem.Word(n2w 0).
Proof.
intros Small C Arena Run;destruct(constructed_region s t ret C Arena Run)as(m & -> & R).
destruct(new_message_heap_prefix s t _ C Run)as(p & Hp & V & _);injection V as <-.
destruct Arena as(hp & fp & sp & (H & _) & Ord);unfold heap_ptr_at in Hp;rewrite H in Hp;injection Hp as <-.
assert(Fit:w2n hp+176<=dimword 64)by(destruct R as(h & f & a & _ & _ & Bound);pose proof(w2n_lt h);lia).
destruct(fresh_message_words s t hp _ C H ltac:(unfold ordered_arenas in Ord;tauto) Fit Run)as(_ & Zero).
exists hp;split;[reflexivity|split;[exact R|exact(Zero j Small)]].
Qed.
Theorem reached_system_value_word input ctxt s0 k last msg lower j:7<=j<=10 ->
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->
let start:=set_clock k s0 in reached Qz1e.entry_call start system_route last ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
lower<=clock last ->has_word last(strlit "m")msg ->gas_cell last msg (8*j)=panSem.Word(n2w 0).
Proof.
intros Small D start Site U P Time M.
assert(Map0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(declaration_base _ _ _ D)as B;pose proof(proj1 Map0)as C.
destruct(recover_route _ _ _ _ _ _ system_constructor_route C Site)as(en & At & Steps).
pose proof(path_clock_bound _ _ _ _ (route_reaches _ _ _ _ _ Steps))as Order.
pose proof(paired_earlier_constructors start lower Map0 B U P _ en (or_introl eq_refl) At ltac:(lia))as Arena.
pose proof(path_mapped _ _ _ _ Map0 At)as Map.
destruct(reached_constructor_inputs _ _ C At)as(ptr & d & n & c & len & T & Data & Len & Code).
destruct(constructed_system_environment input ctxt s0 k en ptr D At T)as(te & Te & _).
rewrite(proj1 system_fields_shape),(proj2 system_fields_shape)in Steps.
destruct Steps as(q & u & [= <-] & New & Rest).
assert(Fn:FLOOKUP guest_table(strlit "msg_new")=Some([],(function_body guestFn_msg_new,One)))by(vm_compute;reflexivity).
assert(Ru:reached Qz1e.entry_call start Qz4a8.system_fields u)by(eapply reached_child;[exact At|exact New]).
assert(Glob:forall key,global_word s0 key ->global_word u key).
{ intros key H;apply(reached_global_word _ _ _ _ _ Ru);exact H. }
assert(Be:global_word u(strlit "be"))by(apply Glob;eapply(install_word _ guestAst _ s0 false);[discriminate|exact D|vm_compute;reflexivity]).
assert(Send:global_word u(strlit "vm_system_address"))by(apply Glob;eapply(install_word _ guestAst _ s0 false);[discriminate|exact D|vm_compute;reflexivity]).
destruct Be as(be & Be);destruct Send as(sender & Send).
inversion New;subst.
- match goal with E:Qz81.entry_call _ _ _ _ _ _ |- _=>destruct E as(vs & _ & L & _);pose proof(mapped_body _ _ _ _ _ _ _ _ _ (proj1 Map) Fn L)as Bad;discriminate Bad end.
- lazymatch goal with E:Qz81.entry_call _ _ _ _ _ _,B:evaluate(_,?st)=(Some(panSem.Return _),_) |- _=>
destruct E as(vs & _ & L & _);pose proof(mapped_body _ _ _ _ _ _ _ _ _ (proj1 Map) Fn L)as Eq;rewrite Eq in B;
pose proof(mapped_preserved _ _ _ _ B Map)as Mu;destruct(fresh_value_region st _ _ j ltac:(lia) (proj1 Map) Arena B)as(m & -> & Region & Zero) end.
lazymatch type of Rest with follows_route _ _ ?st _ _=>set(entry:=st)in * end.
assert(W:has_word entry(strlit "m")m)by(unfold entry,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
unfold has_word in M;rewrite(lexical_slot _ _ _ _ (strlit "m") entry last message_flag_route ltac:(vm_compute;reflexivity) (proj1 Mu) Rest)in M.
unfold has_word in W;rewrite W in M;injection M as <-.
rewrite(system_value_after_fields entry last (8*j) ltac:(lia) m te ptr d n be sender c len Mu W Region);try exact Rest;try exact Be;try exact Send;try exact Zero;
unfold entry,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;assumption.
Qed.
End Qzdc4.

Module Qzdc5.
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
Import Qzdc4 Qz8dc Qz3b7.
Definition system_dispatch_inputs {F}(s:state 64 F)msg :=
(exists ptr,sourceBase<=w2n ptr /\gas_cell s msg 24=panSem.Word ptr /\gas_cell s msg 32=panSem.Word ptr) /\
forall j,7<=j<=10 ->gas_cell s msg (8*j)=panSem.Word(n2w 0).
End Qzdc5.

Module Qzdc6.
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
Import Qzaae Qzaad.
Import Qzaaf Qz8b5 Qz8b1.
Import Qz1c4 Qz362 Qz544.
Import Qzdc0.
Lemma empty_authorization_return {F}(en s t:state 64 F) ev msg te:
code en=guest_table ->FLOOKUP(globals en)(strlit "ev")=Some(ValWord ev) ->
memaddrs en(ev+n2w 112)%w ->gas_cell en ev 112=panSem.Word msg ->
gas_cell en msg 8=panSem.Word te ->gas_cell en te 152=panSem.Word(n2w 0) ->
reached depth_prepare en depth_authorizations s ->evaluate(depth_authorizations,s)=(None,t) ->t=s.
Proof.
intros C Ev Dom Msg Env Zero At Run;rewrite authorization_shape in At,Run.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
destruct(eval s auth_guard)as[[[w]| |]|]eqn:V;try discriminate Run.
pose proof(branch_run auth_guard auth_work Skip s w V)as Step.
destruct(negb(bool_decide(w=n2w 0)))eqn:Branch.
- assert(R:reached depth_prepare en auth_work s)by(eapply reached_child;[exact At|exact Step]).
set(site:=Call(Some(None,None))(strlit "set_delegation")[]:prog 64).
assert(Here:reached depth_prepare en site s)by(eapply reached_child;[exact R|apply seq_left_run]).
pose proof(empty_depth_no_delegation en s ev msg te site C Ev Dom Msg Env Zero Here)as Bad;discriminate Bad.
- rewrite evaluate_eqn in Run;injection Run as <-;reflexivity.
Qed.

Import Qz54.
Section Paths.
Context {F:Type}(en:state 64 F).
Definition preserves_frame_on_return p:=forall s t, reached depth_prepare en p s ->
evaluate(p,s)=(None,t) ->state_frame t=state_frame s.
Fixpoint frame_path(p:prog 64):Prop:=
if excludes_site dispatch_mark nested_prepare p then True else match p with
|Dec _ _ _ b=>frame_path b
|Seq a b=>frame_path a /\frame_path b /\
(excludes_site dispatch_mark nested_prepare b=false ->preserves_frame_on_return a)
|Call(Some(None,None)) f _=>nested_prepare f=true
|_=>False end.
Local Opaque guest_table evaluate.
Lemma frame_path_sound p:frame_path p ->forall s site t,code s=guest_table ->
reached depth_prepare en p s ->reached p s site t ->dispatch_mark site=true ->state_frame t=state_frame s.
Proof.
induction p;intros Check st site fin C At R Mark;
cbn [frame_path] in Check;
match type of Check with context[if ?test then _ else _]=>destruct test eqn:Safe end;
try solve[pose proof(excluded_reach _ _ inside_depth_excludes_dispatch _ _ _ _ C Safe R);congruence];
try contradiction;
destruct(reach_first _ _ _ _ R)as[(_ & ->)|(x & u & E & Tail)];try reflexivity;
pose proof(child_code _ _ _ _ C E)as Cu;pose proof(reached_child _ _ _ _ _ _ At E)as Next.
- inversion E;subst;exact(IHp Check _ _ _ Cu Next Tail Mark).
- destruct Check as(L & Right & Fr);inversion E;subst.
+ eapply IHp1;eassumption.
+ rewrite(IHp2 Right _ _ _ Cu Next Tail Mark);eapply Fr;[|eapply reached_child;[exact At|apply seq_left_run]|eassumption].
match goal with |- ?test=false=>destruct test eqn:Q end;[|reflexivity].
pose proof(excluded_reach _ _ inside_depth_excludes_dispatch _ _ _ _ Cu Q Tail);congruence.
- destruct o as[[dst handler]|];try contradiction;destruct dst,handler;try contradiction.
inversion E;subst.
match goal with H:Qz81.entry_call _ _ _ _ _ _ |- _=>
pose proof(excluded_body _ _ inside_depth_excludes_dispatch _ _ _ _ _ _ C H Check) as Off end.
pose proof(excluded_reach _ _ inside_depth_excludes_dispatch _ _ _ _ Cu Off Tail);congruence.
Qed.
Lemma frame_skip_prefix:preserves_frame_on_return Skip.
Proof. intros s t _ Run;rewrite evaluate_eqn in Run;injection Run as <-;reflexivity. Qed.
Lemma installed_frame_path:preserves_frame_on_return depth_authorizations ->frame_path depth_prepare.
Proof.
intro Auth;change (True /\ (True /\ (True /\ ((nested_prepare (strlit "prepare_dispatch")=true) /\ True /\ (true=false ->preserves_frame_on_return (Call (Some (None,None)) (strlit "prepare_dispatch") []))) /\ (false=false ->preserves_frame_on_return Skip)) /\ (false=false ->preserves_frame_on_return depth_authorizations)) /\ (false=false ->preserves_frame_on_return Skip)).
repeat split;intros;try discriminate;try exact Auth;apply frame_skip_prefix.
Qed.
End Paths.
Theorem empty_dispatch_caller_frame {F}(en st:state 64 F) ev msg te site args:
code en=guest_table ->FLOOKUP(globals en)(strlit "ev")=Some(ValWord ev) ->
memaddrs en(ev+n2w 112)%w ->gas_cell en ev 112=panSem.Word msg ->
gas_cell en msg 8=panSem.Word te ->gas_cell en te 152=panSem.Word(n2w 0) ->
reached depth_prepare en site st ->calls_here site(strlit "prepare_dispatch")args ->
state_frame st=state_frame en.
Proof.
intros C Ev Dom Msg Env Zero At Here.
assert(Mark:dispatch_mark site=true)by(destruct site;cbn[calls_here]in Here;try contradiction;destruct Here as[-> _];reflexivity).
assert(Auth:preserves_frame_on_return en depth_authorizations).
{ intros s t P E;rewrite(empty_authorization_return en s t ev msg te C Ev Dom Msg Env Zero P E);reflexivity. }
exact(frame_path_sound en depth_prepare (installed_frame_path en Auth) en site st C (reached_root _ _) At Mark).
Qed.
Import Qz31f Qz32a Qz8aa.
Definition dispatch_entry_mark(p:prog 64):=match p with
|Dec k One _ (Seq (If _ (DecCall _ _ f _ _) _) _)=>bool_decide(k=strlit "msg") &&bool_decide(f=strlit "get_pre_state_account")
|_=>false end.
Definition dispatch_named(f:funname):=bool_decide(f=strlit "prepare_dispatch").
Example dispatch_call_origin:origins_checked dispatch_entry_mark no_origin dispatch_named.
Proof. vm_compute;repeat split;reflexivity. Qed.
Example dispatch_body_marked:dispatch_entry_mark dispatch_body=true.
Proof. reflexivity. Qed.
Theorem empty_dispatch_entry_frame {F}(en st:state 64 F) ev msg te:
code en=guest_table ->FLOOKUP(globals en)(strlit "ev")=Some(ValWord ev) ->
memaddrs en(ev+n2w 112)%w ->gas_cell en ev 112=panSem.Word msg ->
gas_cell en msg 8=panSem.Word te ->gas_cell en te 152=panSem.Word(n2w 0) ->
reached depth_prepare en dispatch_body st ->state_frame st=state_frame en.
Proof.
intros C Ev Dom Msg Env Zero At;destruct dispatch_call_origin as(D & Parents).
destruct(reached_incoming _ _ _ D Parents depth_prepare en st dispatch_body C eq_refl eq_refl At dispatch_body_marked)
as(site & s & R & _ & [Bad|(f & args & ls & rt & Name & Here & Enter & ->)]);[discriminate Bad|].
unfold dispatch_named in Name;apply bool_decide_spec in Name;subst f.
exact(empty_dispatch_caller_frame en s ev msg te site args C Ev Dom Msg Env Zero R Here).
Qed.
End Qzdc6.

Module Qzdc7.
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
Definition dispatch_value_load:exp 64:=panLang.Load (Comb[One;One;One;One])(increment(strlit "msg")(n2w 56)).


Lemma system_dispatch_creation_guard {F}(s:state 64 F)msg w:
has_word s(strlit "msg")msg ->system_dispatch_inputs s msg ->eval s route_guard=Some(ValWord w) ->w=n2w 0.
Proof.
intros Msg ((ptr & Low & Cell & Recipient) & _) G.
change(eval s(Cmp Equal message_target_load(Const(n2w 0)))=Some(ValWord w))in G;cbn[eval]in G.
destruct(eval s message_target_load)as[[[v]| |]|]eqn:V;try discriminate G.
destruct(frame_operand_cell s _ 24 v V)as(m & Ptr & Read);unfold has_word in Ptr,Msg;rewrite Msg in Ptr;injection Ptr as <-;rewrite Cell in Read;injection Read as <-.
change(Some(ValWord(if bool_decide(ptr=n2w 0)then n2w 1 else n2w 0))=Some(ValWord w))in G.
destruct(bool_decide(ptr=n2w 0))eqn:Z;[apply bool_decide_spec in Z;subst ptr;change(w2n(n2w 0:word 64))with 0 in Low;unfold sourceBase in Low;lia|now injection G].
Qed.
Lemma system_dispatch_value_load {F}(s:state 64 F)msg v:
has_word s(strlit "msg")msg ->system_dispatch_inputs s msg ->eval s dispatch_value_load=Some v ->v=zero256.
Proof.
intros Msg (_ & Values) Read;unfold dispatch_value_load in Read;cbn[eval]in Read;rewrite(increment_eval _ _ _ _ Msg)in Read.
change(mem_load(Comb[One;One;One;One])(msg+n2w 56)%w(memaddrs s)(memory s)(structs s)=Some v)in Read.
cbn[mem_load mem_load_f]in Read.
change(byte.bytes_in_word*n2w(size_of_sh_with_ctxt(structs s)One))%w with(n2w 8:word 64)in Read.
repeat rewrite <-WORD_ADD_ASSOC in Read;repeat rewrite word_add_n2w in Read.
change(56+8)with 64 in Read;change(56+(8+8))with 72 in Read;change(56+(8+(8+8)))with 80 in Read.
repeat match type of Read with context[classical_dec ?R]=>destruct(classical_dec R);try discriminate Read end.
pose proof(Values 7 ltac:(lia))as A;pose proof(Values 8 ltac:(lia))as B;pose proof(Values 9 ltac:(lia))as C;pose proof(Values 10 ltac:(lia))as D.
unfold gas_cell in A,B,C,D;change(8*7)with 56 in A;change(8*8)with 64 in B;change(8*9)with 72 in C;change(8*10)with 80 in D.
rewrite A,B,C,D in Read;now injection Read as <-.
Qed.
Theorem system_dispatch_value_test {F}(s t:state 64 F)msg pc ls sh vs ret:
code s=guest_table ->has_word s(strlit "msg")msg ->system_dispatch_inputs s msg ->
extra.OPT_MMAP(eval s)[dispatch_value_load]=Some vs ->lookup_code guest_table(strlit "u256_is_zero")vs=Some(pc,(ls,sh)) ->
evaluate(pc,set_locals ls(dec_clock s))=(Some(panSem.Return ret),t) ->ret=ValWord(n2w 1).
Proof.
intros C M V A L Run;cbn[extra.OPT_MMAP]in A;destruct(eval s dispatch_value_load)as[x|]eqn:E;try discriminate A.
rewrite(system_dispatch_value_load s msg x M V E)in A;injection A as <-;exact(iszero_call pc ls sh (dec_clock s) t ret C L Run).
Qed.
End Qzdc7.

Module Qzdc8.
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
Definition recipient_code_site := match dispatch_tail with Seq _ (Dec _ _ _ (DecCall _ _ _ _ (Seq _ r)))=>r|_=>Skip end.
Definition recipient_load:exp 64:=panLang.Load One(increment(strlit "msg")(n2w 32)).
Definition create_arm:=match dispatch_tail with Seq (If _ a _) _=>a|_=>Skip end.
Definition live_arm:=match dispatch_tail with Seq _ (Dec _ _ _ (DecCall _ _ _ _ (Seq (If _ a _) _)))=>a|_=>Skip end.
Definition live_guard:exp 64:=Cmp Equal(Var Local(strlit "vz"))(Const(n2w 0)).
Example recipient_prefix:dispatch_tail=Seq(If route_guard create_arm Skip)
(Dec(strlit "recipient")One recipient_load(DecCall(strlit "vz")One(strlit "u256_is_zero")[dispatch_value_load]
(Seq(If live_guard live_arm Skip)recipient_code_site))).
Proof. reflexivity. Qed.
Local Opaque recipient_code_site live_arm create_arm route_guard dispatch_tail.
Local Lemma past_skipped_branch {F}(s u:state 64 F)g arm rest q f args:
(forall w,eval s g=Some(ValWord w) ->w=n2w 0) ->calls_here q f args ->
reached (Seq(If g arm Skip)rest)s q u ->reached rest s q u /\
reached (Seq(If g arm Skip)rest)s rest s.
Proof.
intros Zero Here Visit;destruct(reach_first _ _ _ _ Visit)as[(<- & _)|(p & st & Edge & Tail)];[contradiction|].
inversion Edge;subst.
- destruct(reach_first _ _ _ _ Tail)as[(<- & _)|(b & t & Branch & Sub)];[contradiction|].
inversion Branch;subst;match goal with E:eval _ _=Some(ValWord ?w) |- _=>rewrite(Zero w E)in Sub end.
lazymatch type of Sub with reached _ ?src _ _=>change(reached Skip src q u)in Sub end;destruct(reach_first _ _ _ _ Sub)as[(<- & _)|(? & ? & Bad & _)];[contradiction|inversion Bad].
- match goal with E:evaluate(If _ _ _,_)=(None,_) |- _=>pose proof E as Run end.
rewrite(evaluate_eqn(If _ _ _))in Run;cbn[evaluate_body]in Run.
destruct(eval s g)as[[[w]| |]|]eqn:W;try discriminate Run.
specialize(Zero w eq_refl);subst w;cbn in Run.
rewrite(evaluate_eqn Skip)in Run;injection Run as <-.
split;[exact Tail|eapply reached_child;[apply reached_root|apply seq_right_run;assumption]].
Qed.
End Qzdc8.

Module Qzdc9.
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
Definition code_resume_tail:=local_tail recipient_code_site.
Definition delegation_guard_tail:=match code_resume_tail with Dec _ _ _ (Dec _ _ _ (DecCall _ _ _ _ rest))=>rest|_=>Skip end.
Definition result_field i:=RField i (Var Local(strlit "rcode")):exp 64.
Example code_resume_shape:code_resume_tail=Dec(strlit "code")One(result_field 0)(Dec(strlit "code_n")One(result_field 1)
(DecCall(strlit "da")One(strlit "get_delegated_code_address")[result_field 0;result_field 1]delegation_guard_tail)).
Proof. reflexivity. Qed.
Lemma returning_declaration_frame {F} name sh e p root(start s t:state 64 F)ret:
reached root start (Dec name sh e p)s ->evaluate(Dec name sh e p,s)=(Some(panSem.Return ret),t) ->
exists v last,reached root start p (set_var name v s) /\evaluate(p,set_var name v s)=(Some(panSem.Return ret),last) /\state_frame t=state_frame last.
Proof.
intros Site Run;destruct(returning_declaration _ _ _ _ _ _ _ _ _ Site Run)as(v & last & Read & _ & At & Tail).
destruct(returned_decl _ _ _ _ _ _ _ Run)as(w & z & R & E & Final);rewrite Read in R;injection R as <-;rewrite Tail in E;injection E as <-.
exists v,last;split;[exact At|split;[exact Tail|rewrite Final;reflexivity]].
Qed.
Lemma delegation_test_frame {F} : @Qz54.preserves_observation F _ (fun x=>x)(function_body guestFn_get_delegated_code_address).
Proof.
apply(read_only_observation (fun x:state 64 F=>x)(fun f=>bool_decide(f=strlit "is_valid_delegation")));[|vm_compute;reflexivity].
intros f H;apply bool_decide_spec in H;subst f.
assert(Fn:FLOOKUP guest_table(strlit "is_valid_delegation")=Some([(strlit "code",One);(strlit "n",One)],(function_body guestFn_is_valid_delegation,One)))by(vm_compute;reflexivity).
refine(@obs_decl F (strlit "is_valid_delegation") [(strlit "code",One);(strlit "n",One)] (function_body guestFn_is_valid_delegation) One Fn _).
exact(@Qz54.read_only_observation F _ (fun x=>x)(fun _=>false) no_observed_calls (function_body guestFn_is_valid_delegation) eq_refl).
Qed.
Theorem returning_delegation_guard {F} root(start s t:state 64 F)msg ret:
code s=guest_table ->reached root start code_resume_tail s ->has_word s(strlit "msg")msg ->
evaluate(code_resume_tail,s)=(Some(panSem.Return ret),t) ->
exists u z,reached root start delegation_guard_tail u /\has_word u(strlit "msg")msg /\state_frame u=state_frame s /\evaluate(delegation_guard_tail,u)=(Some(panSem.Return ret),z) /\state_frame t=state_frame z.
Proof.
intros C At Msg Run;rewrite code_resume_shape in At,Run.
destruct(returning_declaration_frame _ _ _ _ _ _ _ _ _ At Run)as(v & l & A & Body & Exit).
destruct(returning_declaration_frame _ _ _ _ _ _ _ _ _ A Body)as(n & l' & A' & Next & Exit').
destruct(binding_returns_to_frame _ _ _ _ _ _ _ _ _ _ A' Next)as(vs & pc & ls & rt & val & z & last & Args & Look & _ & Test & Post & Tail & Final).
assert(Fn:FLOOKUP guest_table(strlit "get_delegated_code_address")=Some([(strlit "code",One);(strlit "n",One)],(function_body guestFn_get_delegated_code_address,One)))by(vm_compute;reflexivity).
change(lookup_code(code s)(strlit "get_delegated_code_address")vs=Some(pc,(ls,rt)))in Look;pose proof(mapped_body _ _ _ _ _ _ _ _ _ C Fn Look)as ->.
lazymatch type of Tail with evaluate(_,?post)=_=>exists post,last end;split;[exact Post|split].
- unfold has_word;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Msg.
- split;[lazymatch type of Test with evaluate(_,?callee)=_=>exact(delegation_test_frame callee _ _ C Test)end|split;[exact Tail|now rewrite Exit,Exit',Final]].
Qed.
End Qzdc9.

Module Qzdca.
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
Import Qz18 Qz8c Qz184 Qz158 Qz680 Qze1 Qz4d Qz67 Qz4a Qz55 Qz4f5 Qz82 Qz3 Qz5 Qz67e Qz150 Qz1 Qzd4.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz81 Qz1e Qze3 Qz69f Qz5f3 Qz479 Qz54 Qz42 Qz8f Qz8b8.
Import Qzd73 Qz679 Qzf0 Qzdc9 Qze0 Qz890 Qz173 Qz1c6 Qz4d Qz3b8.
Import Qz677 Qzd52 Qz378 Qz4a Qz4f Qz51.
Definition journal_address (off:N):exp 64:=if off=?0 then Var Local(strlit "r") else increment(strlit "r")(n2w off).
Definition journal_store_list (fields:list(N*exp 64))(tail:prog 64):=fold_right(fun '(off,e) q=>Seq(Store(journal_address off)e)q)tail fields.
Definition journal_fields:list(N*exp 64):=[
(0,Var Local(strlit "t"));(8,Var Local(strlit "kc"));(16,RField 0(Var Local(strlit "old")));(24,RField 1(Var Local(strlit "old")))].
Definition journal_record_cells (slot:word 64):footprint:=fun a=>w2n slot<=w2n a<w2n slot+32.
Lemma journal_address_eval {F}(s:state 64 F) slot off:has_word s(strlit "r") slot ->
eval s(journal_address off)=Some(ValWord(slot+n2w off)%w).
Proof. intro W;unfold journal_address;destruct(off=?0)eqn:E;[apply N.eqb_eq in E;subst;rewrite(proj1 WORD_ADD_0);exact W|exact(increment_eval _ _ _ _ W)]. Qed.
Lemma returning_journal_stores {F} root(start s t:state 64 F)fields tail slot ret:
(forall off e,List.In(off,e)fields ->off+8<=32) -> w2n slot+32<=dimword 64 ->
has_word s(strlit "r")slot ->
(forall (u:state 64 F) off e,locals u=locals s ->List.In(off,e)fields ->exists w,eval u e=Some(Val w)) ->
reached root start(journal_store_list fields tail)s ->evaluate(journal_store_list fields tail,s)=(Some(panSem.Return ret),t) ->
exists z,reached root start tail z /\evaluate(tail,z)=(Some(panSem.Return ret),t) /\locals z=locals s /\globals z=globals s /\memaddrs z=memaddrs s /\be z=be s /\writes_within(journal_record_cells slot)(memory s)(memory z).
Proof.
revert s;induction fields as[|[off e] fs IH];intros s Sizes Bound R Types At Run.
- exists s;repeat split;assumption||reflexivity.
- cbn[journal_store_list fold_right]in Run,At.
destruct(returning_sequence (Store(journal_address off)e) _ s t ret eq_refl Run)as(u & Write & Tail).
destruct(Types s off e eq_refl(or_introl eq_refl))as(w & Scalar).
pose proof(journal_address_eval s slot off R)as Addr.
pose proof(stored_scalar _ _ _ _ _ _ Addr Scalar Write)as(_ & _ & Away).
assert(Same:locals u=locals s /\ globals u=globals s).
{ rewrite evaluate_eqn in Write;cbn[evaluate_body]in Write;rewrite Addr,Scalar in Write;cbn[ValWord flatten mem_stores]in Write;
unfold mem_store in Write;destruct(classical_dec _)in Write;[injection Write as <-;auto|discriminate Write]. }
destruct Same as(L & G);destruct(evaluate_invariants _ _ _ _ Write)as(D & _ & B & _).
destruct(IH u (fun k x H=>Sizes k x(or_intror H)) Bound ltac:(unfold has_word;rewrite L;exact R)
(fun v k x Lv H=>Types v k x(eq_trans Lv L)(or_intror H))
(reached_child _ _ _ _ _ _ At(seq_right_run _ _ _ _ Write)) Tail)as(z & Next & Ev & Lz & Gz & Dz & Bz & Wz).
exists z;split;[exact Next|split;[exact Ev|split;[congruence|split;[congruence|split;[congruence|split;[congruence|]]]]]].
intros a Out;rewrite(Wz a Out);apply Away;intros ->;apply Out;unfold journal_record_cells;specialize(Sizes off e(or_introl eq_refl));rewrite frame_slot_offset by lia;lia.
Qed.
End Qzdca.

Module Qzdcb.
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
Import Qz18 Qz8c Qz184 Qz158 Qz680 Qze1 Qz4d Qz67 Qz4a Qz55 Qz4f5 Qz82 Qz3 Qz5 Qz67e Qz150 Qz1 Qzd4.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz81 Qz1e Qze3 Qz69f Qz5f3 Qz479 Qz54 Qz42 Qz8f Qz8b8.
Import Qzd73 Qz679 Qzf0 Qzdc9 Qze0 Qz890 Qz173 Qz1c6 Qz4d Qz3b8.
Import Qz677 Qzd52 Qz378 Qz4a Qz4f Qz51.
Import Qz49 Qzdca.
Definition journal_guard:prog 64:=If(Cmp asm.NotLower(Var Global(strlit "journal_n"))(Var Global(strlit "journal_cap")))
(Call(Some(None,None))(strlit "trap_with")[Const(n2w 4)]) Skip.
Definition publish_journal:prog 64:=Seq(Assign Global(strlit "journal_n")(Op asm.Add[Var Global(strlit "journal_n");Const(n2w 1)]))
(Seq(Call(Some(None,None))(strlit "htab_set")[Var Local(strlit "t");Var Local(strlit "key");Var Local(strlit "value")])(panLang.Return(Const(n2w 0)))).
Definition journal_slot(log n:word 64):word 64:=(log+n*n2w 32)%w.
Definition journal_slot_exp:exp 64:=Op asm.Add[Var Global(strlit "journal");Panop panLang.Mul[Var Global(strlit "journal_n");Const(n2w 32)]].
Lemma guard_has_room {F}(s t:state 64 F)cap:code s=guest_table ->
FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord cap) ->evaluate(journal_guard,s)=(None,t) ->
t=s /\exists n,FLOOKUP(globals s)(strlit "journal_n")=Some(ValWord n) /\w2n n<w2n cap.
Proof.
intros C Cap E;unfold journal_guard in E;rewrite evaluate_eqn in E;cbn[evaluate_body eval]in E;rewrite Cap in E.
destruct(FLOOKUP(globals s)(strlit "journal_n"))as[[[n]| |]|]eqn:N in E;try discriminate E.
destruct(word_lo n cap)eqn:B.
- assert(L:asm.word_cmp asm.NotLower n cap=false)by(change(negb(word_lo n cap)=false);now rewrite B).
cbn[ValWord]in E;rewrite L in E;change(evaluate(Skip,s)=(None,t))in E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;injection E as <-;split;[reflexivity|exists n;split;[exact N|exact(proj1(WORD_LO n cap)B)]].
- assert(L:asm.word_cmp asm.NotLower n cap=true)by(change(negb(word_lo n cap)=true);now rewrite B).
cbn[ValWord]in E;rewrite L in E;exfalso;exact(trap_no_success s t _ None C E).
Qed.
Lemma journal_slot_range(log n:word 64):w2n n<journal_capacity ->w2n log+journal_bytes<=dimword 64 ->
w2n(journal_slot log n)=w2n log+w2n n*32 /\ w2n(journal_slot log n)+32<=w2n log+journal_bytes.
Proof.
intros N Fit;unfold journal_slot,word_add,word_mul;rewrite !w2n_n2w;change(w2n(n2w 32:word 64))with 32 || idtac;
change(journal_capacity)with 524288 in *;change(journal_bytes)with 16777216 in *;change(dimword 64)with 18446744073709551616 in *;repeat rewrite N.mod_small by lia;lia.
Qed.
Lemma journal_slot_eval {F}(s:state 64 F)log n:FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->
FLOOKUP(globals s)(strlit "journal_n")=Some(ValWord n) ->eval s journal_slot_exp=Some(ValWord(journal_slot log n)).
Proof. intros G N;cbn[journal_slot_exp eval extra.OPT_MMAP];rewrite G,N;change(Some(ValWord(log+(n*n2w 32+n2w 0))%w)=Some(ValWord(journal_slot log n)));rewrite(proj1 WORD_ADD_0);reflexivity. Qed.
Lemma journal_fields_bindings {F}(s:state 64 F) t kc x y:
FLOOKUP(locals s)(strlit "t")=Some(Val t) ->FLOOKUP(locals s)(strlit "kc")=Some(Val kc) ->
FLOOKUP(locals s)(strlit "old")=Some(panSem.RStruct[Val x;Val y]) ->
forall(u:state 64 F) off e,locals u=locals s ->List.In(off,e)journal_fields ->exists w,eval u e=Some(Val w).
Proof.
intros T K O u off e L [E|[E|[E|[E|[]]]]];injection E as <- <-;cbn[eval];rewrite L;first[exists t;exact T|exists kc;exact K|rewrite O;first[exists x;reflexivity|exists y;reflexivity]].
Qed.
End Qzdcb.

Module Qzdcc.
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
Import Qz3 Qz1 Qz150 Qz378 Qzd52 Qzdca Qzdcb Qze0 Qz81 Qz54 Qz5 Qz4d.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation append_record:=(Dec(strlit "r")One journal_slot_exp(journal_store_list journal_fields publish_journal)).


Theorem journal_record_before_publish {F} root(start s t:state 64 F)log n table copy x y ret:
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_n")=Some(ValWord n) ->
w2n n<journal_capacity ->w2n log+journal_bytes<=dimword 64 ->
FLOOKUP(locals s)(strlit "t")=Some(Val table) ->FLOOKUP(locals s)(strlit "kc")=Some(Val copy) ->
FLOOKUP(locals s)(strlit "old")=Some(panSem.RStruct[Val x;Val y]) ->
reached root start append_record s ->evaluate(append_record,s)=(Some(panSem.Return ret),t) ->
exists z fin,reached root start publish_journal z /\evaluate(publish_journal,z)=(Some(panSem.Return ret),fin) /\
state_frame t=state_frame fin /\clock t=clock fin /\globals z=globals s /\memaddrs z=memaddrs s /\be z=be s /\
locals z=locals s |+(strlit "r",ValWord(journal_slot log n)) /\
writes_within(fun a=>w2n log<=w2n a<w2n log+journal_bytes)(memory s)(memory z).
Proof.
intros J N Room Fit T K O At Run;pose proof(journal_slot_eval s log n J N)as Addr.
destruct(returning_declaration _ _ _ _ _ _ _ _ _ At Run)as(slot & last & Read & Shape & In & Ev);rewrite Addr in Read;injection Read as <-.
destruct(returned_decl _ _ _ _ _ _ _ Run)as(w & fin & E & Body & ->);rewrite Addr in E;injection E as <-;rewrite Ev in Body;injection Body as <-.
set(en:=set_var(strlit "r")(ValWord(journal_slot log n))s)in *.
destruct(journal_slot_range log n Room Fit)as(Pos & End).
assert(Sizes:forall off e,List.In(off,e)journal_fields ->off+8<=32)by(intros off e [Q|[Q|[Q|[Q|[]]]]];injection Q as <- <-;lia).
assert(Types:forall(u:state 64 F) off e,locals u=locals en ->List.In(off,e)journal_fields ->exists v,eval u e=Some(Val v)).
{ eapply(journal_fields_bindings en table copy x y);unfold en;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;assumption. }
destruct(returning_journal_stores root start en last journal_fields publish_journal (journal_slot log n) ret Sizes ltac:(lia)
ltac:(apply bind_same) Types In Ev)as(z & Next & Final & L & G & D & B & W).
exists z,last;split;[exact Next|split;[exact Final|split;[reflexivity|split;[reflexivity|split;[exact G|split;[exact D|split;[exact B|split;[exact L|]]]]]]]].
intros a Away;apply(W a);unfold journal_record_cells;intro Inside;apply Away;lia.
Qed.
End Qzdcc.

Module Qzdcd.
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
Import Qz1 Qz150 Qzd52 Qzd72 Qzdcc Qzdcb Qzdca Qze0 Qz18 Qz81 Qz54 Qz5 Qz4d Qz159 Qz4f.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Definition journal_key_length:exp 64:=panLang.Load One(increment(strlit "t")(n2w 0)).
Definition journal_after_guard:=Dec(strlit "klen")One journal_key_length(copied_key_before(Dec(strlit "r")One journal_slot_exp(journal_store_list journal_fields publish_journal))).
Definition journal_older_frame {F}(s t:state 64 F)(hp log:word 64):=forall a,w2n a+8<=w2n hp ->
~(w2n log<=w2n a<w2n log+journal_bytes) ->memory t a=memory s a.
Definition journal_write_frame {F}(s t:state 64 F)(hp next log:word 64):=
forall a,w2n a+8<=w2n hp \/w2n next<=w2n a ->
~(w2n log<=w2n a<w2n log+journal_bytes) ->memory t a=memory s a.
Lemma journal_before_increment_frame {F} root(start s t:state 64 F)hp log n tab x y ret:
mapped s ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->
FLOOKUP(globals s)(strlit "journal_n")=Some(ValWord n) ->w2n n<journal_capacity ->w2n log+journal_bytes<=dimword 64 ->
has_word s(strlit "t")tab ->FLOOKUP(locals s)(strlit "old")=Some(panSem.RStruct[Val x;Val y]) ->
reached root start journal_after_guard s ->evaluate(journal_after_guard,s)=(Some(panSem.Return ret),t) ->
exists z fin next,reached root start publish_journal z /\evaluate(publish_journal,z)=(Some(panSem.Return ret),fin) /\
state_frame t=state_frame fin /\clock t=clock fin /\aligned 3 next /\w2n hp<=w2n next<=w2n heap_limit /\
globals z=globals s |+(strlit "heap_ptr",ValWord next) /\memaddrs z=memaddrs s /\be z=be s /\
journal_write_frame s z hp next log /\ forall k,List.In k [strlit "t";strlit "key";strlit "value"] ->FLOOKUP(locals z)k=FLOOKUP(locals s)k.
Proof.
intros M H Fit J N Room Bound T O At Run.
destruct(returning_declaration _ _ _ _ _ _ _ _ _ At Run)as(v & last & Read & Sh & Visit & Ev).
destruct(returned_decl _ _ _ _ _ _ _ Run)as(w & u & Read' & Ev' & ->);rewrite Read in Read';injection Read' as <-;rewrite Ev in Ev';injection Ev' as <-.
destruct v as[[bytes]| |];try discriminate Sh;set(en:=set_var(strlit "klen")(ValWord bytes)s)in *.
destruct(copied_key_continuation_frame _ root start en last hp bytes ret M H Fit ltac:(apply bind_same) Visit Ev)
as(mid & done_ & Record & Body & Frame & Cl & L & (G & W) & D & B & Span & Top).
assert(Jm:FLOOKUP(globals mid)(strlit "journal")=Some(ValWord log))by(rewrite G,FLOOKUP_UPDATE;exact J).
assert(Nm:FLOOKUP(globals mid)(strlit "journal_n")=Some(ValWord n))by(rewrite G,FLOOKUP_UPDATE;exact N).
assert(Tm:FLOOKUP(locals mid)(strlit "t")=Some(ValWord tab))by(rewrite L;unfold en;cbn[set_var set_locals locals];repeat rewrite FLOOKUP_UPDATE;exact T).
assert(K:FLOOKUP(locals mid)(strlit "kc")=Some(ValWord hp))by(rewrite L,FLOOKUP_UPDATE;reflexivity).
assert(Om:FLOOKUP(locals mid)(strlit "old")=Some(panSem.RStruct[Val x;Val y]))by(rewrite L;unfold en;cbn[set_var set_locals locals];repeat rewrite FLOOKUP_UPDATE;exact O).
destruct(journal_record_before_publish root start mid done_ log n (Word tab)(Word hp)x y ret Jm Nm Room Bound Tm K Om Record Body)
as(z & fin & Next & Pub & Last & Cfin & Gz & Dz & Bz & Lz & Away).
exists z,fin,(heap_next hp bytes);split;[exact Next|split;[exact Pub|split;[exact(eq_trans Frame Last)|split;[exact(eq_trans Cl Cfin)|split;[apply aligned_align|split;[lia|split;[exact(eq_trans Gz G)|split;[exact(eq_trans Dz D)|split;[exact(eq_trans Bz B)|]]]]]]]]].
split;[intros a OutsideCopy Outside;rewrite(Away a Outside);apply W;destruct OutsideCopy as[Low|High];[left;exact Low|right;lia]|].
intros k [<-|[<-|[<-|[]]]];rewrite Lz,L;unfold en;cbn[set_var set_locals locals];repeat rewrite FLOOKUP_UPDATE;reflexivity.
Qed.
End Qzdcd.

Module Qzdce.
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
Import Qz8dd Qz670.
Import Qz8de Qz8d5 Qz66f Qz66e.
Import Qz44f Qz8f3.
Import Qzbfe Qzbff Qzbfd Qz663.
Import Qzc00 Qzc01.
Import Qzc02 Qzc04.
Import Qzcd1 Qzcd0 Qzcd7 Qzce1 Qzce0 Qz8c7 Qz31b Qz5d5 Qz6ad Qz6ac Qze1 Qz1e Qz450 Qz679.
Import Qzce2 Qzd50 Qzd55 Qzd1f Qzd22 Qzd4 Qz4a.
Import Qzd57 Qzd54 Qzd52 Qzd69 Qzd6b Qz8cb Qz6a5 Qz6a4 Qz8c5 Qz378.
Import Qzd6c Qzc09 Qzd6d Qzc06 Qzc08.
Import Qzd6e Qzd5b Qzd4f Qz5bc Qz17c.
Import Qzd6f Qz662.
Import Qzdcd.
Lemma tables_across_journal_frame {F}(s t:state 64 F)bo arr idx w hp next:
withdrawal_tables s bo arr idx w ->heap_ptr_at s hp ->heap_ptr_at t next ->aligned 3 next ->w2n hp<=w2n next<=w2n heap_limit ->
withdrawal_global_frame s t ->memaddrs t=memaddrs s ->be t=be s ->journal_older_frame s t hp(w_log w) ->
withdrawal_tables t bo arr idx w.
Proof.
intros State Hp Ht Al Span Gl D B W.
pose proof State as(old & a & d & e & P & _ & _ & _ & _ & _ & _ & _ & _ & _ & Past & Gap & Fit & _ & Bgap & Bt & Lr & Lw & Ls & End & _ & _ & _ & _ & _ & _ & Sep & Gr).
unfold heap_ptr_at in Hp,P;rewrite Hp in P;injection P as <-.
assert(H:header_words_frame s t w bo).
{ intros b n cell Header [Lo Hi];apply W.
- destruct Header as[(-> & ->)|[(-> & ->)|[(-> & ->)|(-> & ->)]]];lia.
- destruct Header as[(-> & ->)|[(-> & ->)|[(-> & ->)|(-> & ->)]]];try lia.
destruct(Sep(w_log w)journal_bytes(or_intror(conj eq_refl eq_refl)));lia. }
refine(withdrawal_tables_transfer s t bo arr idx w hp next State Hp Ht Al Span Gl D H _);exists a,d,e.
apply(group_older_frame s t hp next (withdrawal_owned w bo arr)(withdrawal_table_list w a d e) Gr (proj1 Span) D B).
intros x Old Away;apply(W x Old);apply(Away (w_log w) journal_bytes);unfold withdrawal_owned,withdrawal_regions,journal_output_regions;auto 8.
Qed.
End Qzdce.

Module Qzdcf.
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
Import Qz8dd Qz670.
Import Qz8de Qz8d5 Qz66f Qz66e.
Import Qz44f Qz8f3.
Import Qzbfe Qzbff Qzbfd Qz663.
Import Qzc00 Qzc01.
Import Qzc02 Qzc04.
Import Qzcd1 Qzcd0 Qzcd7 Qzce1 Qzce0 Qz8c7 Qz31b Qz5d5 Qz6ad Qz6ac Qze1 Qz1e Qz450 Qz679.
Import Qzce2 Qzd50 Qzd55 Qzd1f Qzd22 Qzd4 Qz4a.
Import Qzd57 Qzd54 Qzd52 Qzd69 Qzd6b Qz8cb Qz6a5 Qz6a4 Qz8c5 Qz378.
Import Qzd6c Qzc09 Qzd6d Qzc06 Qzc08.
Import Qzd6e Qzd5b Qzd4f Qz5bc Qz17c.
Import Qzd6f Qz662.
Lemma withdrawal_set_bounds {F}(s:state 64 F)bo arr idx w hp:
withdrawal_tables s bo arr idx w ->heap_ptr_at s hp ->forall b n,withdrawal_owned w bo arr b n ->88<=w2n b /\24<=n /\w2n b+n<=w2n hp.
Proof.
intros(old & a & d & e & P & _ & _ & _ & _ & _ & _ & _ & Low & Key & Past & Gap & Fit & Floor & BGap & Bt & Lr & Lw & Ls & End & _)H.
unfold heap_ptr_at in H,P;rewrite H in P;injection P as <-;change(w2n sponge_frontier)with 2701132496 in Floor.
intros b n [[[(-> & ->)|[(-> & ->)|(-> & ->)]]|(-> & ->)]|[(-> & ->)|[(-> & ->)|[(-> & ->)|(-> & ->)]]]];change(w2n(n2w sourceBase:word 64))with 2701131776 in *;change sourceBase with 2701131776 in *;change journal_bytes with 16777216 in *;lia.
Qed.
Lemma withdrawal_key_segment w bo arr (key:word 64):sourceBase<=w2n key ->w2n key+27<=w2n(w_bs w) ->
forall cell,query_words key 20 cell ->exists b n,withdrawal_owned w bo arr b n /\contained_word b n cell.
Proof.
intros Lo Hi cell(j & J & ->);exists(n2w sourceBase),(w2n(w_bs w)-sourceBase);split;[unfold withdrawal_owned,withdrawal_regions;auto 8|].
unfold contained_word;rewrite(query_cell_address key 20 j)by(pose proof(w2n_lt(w_bs w));lia).
change(w2n(n2w sourceBase:word 64))with 2701131776;change sourceBase with 2701131776 in *;lia.
Qed.
Theorem withdrawal_set_keeps_tables {F}(s t:state 64 F)bo arr idx w dest key val ret:
mapped s ->withdrawal_tables s bo arr idx w ->
(dest=w_bt w \/dest=w_rd w \/dest=w_wr w) ->
sourceBase<=w2n key ->w2n key+27<=w2n(w_bs w) ->
has_word s(strlit "t")dest ->has_word s(strlit "key")key ->has_word s(strlit "value")val ->
evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->withdrawal_tables t bo arr idx w.
Proof.
intros M State Select Low Before T K V Run.
pose proof State as(hp & a & d & e & Hp & Al & Fit & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bgap & Bt & Lr & Lw & Ls & _ & _ & _ & _ & _ & _ & _ & _ & Group).
pose proof(withdrawal_set_bounds s bo arr idx w hp State Hp)as Bounds;pose proof(withdrawal_key_segment w bo arr key Low Before)as Query.
assert(Span:w2n key+20<=dimword 64)by(pose proof(w2n_lt(w_bs w));lia).
assert(Work:forall target others,target=address_table dest a \/target=address_table dest d \/target=address_table dest e ->
(forall q,List.In q others ->table_address target<>table_address q) ->
(forall q,List.In q(target::others) ->List.In q(withdrawal_table_list w a d e)) ->
exists stop new,heap_ptr_at t stop /\aligned 3 stop /\w2n hp<=w2n stop<=w2n heap_limit /\
instance_group t stop(withdrawal_owned w bo arr)(replace_arrays target new::others) /\header_words_frame s t w bo).
{ intros target others Which Diff Included.
assert(Group':instance_group s hp(withdrawal_owned w bo arr)(target::others))by(exact(same_table_members _ _ _ _ _ Included Group)).
assert(Addr:table_address target=dest)by(destruct Which as[->|[->| ->]];reflexivity).
assert(Bytes:table_bytes target=20)by(destruct Which as[->|[->| ->]];reflexivity).
destruct(insert_in_table_group s t hp (withdrawal_owned w bo arr) target others key val ret Group' Diff Bounds
ltac:(rewrite Bytes;intros cell Read;destruct(Query cell Read)as(b & n & O & C);exists b,n;split;[left;exact O|exact C])
ltac:(rewrite Bytes;exact Span) Hp Al Fit M ltac:(rewrite Addr;exact T) K V Run)
as(stop & new & H & A & R & Gr & Frame);exists stop,new;split;[exact H|split;[exact A|split;[exact R|split;[exact Gr|]]]].
intros b n cell Head C;apply(Frame b n cell);[left;exact(header_segment_owned _ _ _ _ _ Head)|exact C]. }
assert(Final:forall stop a' d' e',heap_ptr_at t stop ->aligned 3 stop ->w2n hp<=w2n stop<=w2n heap_limit ->
instance_group t stop(withdrawal_owned w bo arr)(withdrawal_table_list w a' d' e') ->header_words_frame s t w bo ->withdrawal_tables t bo arr idx w).
{ intros stop a' d' e' P A Sz G W;eapply(withdrawal_tables_transfer s t bo arr idx w hp stop State Hp P A Sz (set_frames_withdrawal_globals s t ret(proj1 M) Run)(proj1(evaluate_invariants _ _ _ _ Run))W);exists a',d',e';exact G. }
Ltac instance_diff:=intros q [<-|[<-|[]]] Eq;apply(f_equal w2n)in Eq;cbn[address_table table_address]in Eq;lia.
Ltac members:=intros q;cbn[withdrawal_table_list List.In];tauto.
destruct Select as[->|[->| ->]].
- destruct(Work (address_table(w_bt w)a)[address_table(w_rd w)d;address_table(w_wr w)e](or_introl eq_refl)ltac:(instance_diff)ltac:(members))as(stop & new & H & A & Span' & G & W).
exact(Final stop new d e H A Span' G W).
- destruct(Work (address_table(w_rd w)d)[address_table(w_bt w)a;address_table(w_wr w)e](or_intror(or_introl eq_refl))ltac:(instance_diff)ltac:(members))as(stop & new & H & A & Span' & G & W).
refine(Final stop a new e H A Span' _ W);eapply same_table_members;[|exact G];members.
- destruct(Work (address_table(w_wr w)e)[address_table(w_bt w)a;address_table(w_rd w)d](or_intror(or_intror eq_refl))ltac:(instance_diff)ltac:(members))as(stop & new & H & A & Span' & G & W).
refine(Final stop a d new H A Span' _ W);eapply same_table_members;[|exact G];members.
Qed.
End Qzdcf.

Module Qzdd0.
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
Import Parameters.
Import Qz95a Qz95b Qz95e Qz4f Qz159 Qz40 Qz1c.
Import Qzd47 Qzaf0 Qz1c6 Qzce2 Qzc02 Qz1.
Import Qz173 Qzd48 Qz184 Qzd4b Qzd19 Qzd1e Qz8bd Qzcea Qzc01 Qzcd0 Qzcd1 Qz1e Qz81 Qze1 Qz8f Qz890 Qz2ac Qzd4e.
Import Qzd4f Qzd50 Qzc05.
Import Qzd67 Qz4a Qzd4 Qzd1f Qzcd7.
Definition deposit_heap_frame {F}(root s:state 64 F)(floor hp:word 64):=
globals s=globals root |+(strlit "heap_ptr",ValWord hp) /\
forall a,w2n a+8<=w2n floor ->memory s a=memory root a.
Definition deposit_loop_state {F}(root s:state 64 F)floor:=exists base used cap hp,
has_word s(strlit "dep")base /\has_word s(strlit "dep_n")used /\has_word s(strlit "dep_cap")cap /\
deposit_buffer_bounds floor base used cap hp /\deposit_heap_frame root s floor hp.
Lemma deposit_frame_output {F}(s t:state 64 F) bo arr idx floor hp:
heap_ptr_at s floor ->request_output_state s bo arr idx ->deposit_heap_frame s t floor hp ->
w2n floor<=w2n hp<=w2n heap_limit ->memaddrs t=memaddrs s ->be t=be s ->
request_output_state t bo arr idx.
Proof.
intros Q (old & buf & bs & tab & H & Sk & Low & Gap & (Bo & Bound & (cap & Pc & Fits & Hi) & Cells) & Rows) (G & W) Size D B.
unfold heap_ptr_at in Q,H;rewrite Q in H,Pc;injection H as <-;injection Pc as <-.
exists hp,buf,bs,tab;split;[unfold heap_ptr_at;rewrite G,FLOOKUP_UPDATE;reflexivity|split;[rewrite G,FLOOKUP_UPDATE;exact Sk|split;[exact Low|split;[exact Gap|split]]]].
- split;[rewrite G,FLOOKUP_UPDATE;exact Bo|split;[exact Bound|split;[exists hp;split;[rewrite G,FLOOKUP_UPDATE;reflexivity|lia]|]]].
intros off v Member;destruct(Cells _ _ Member)as(Sz & Dom & V);split;[exact Sz|split;[rewrite D;exact Dom|unfold gas_cell;rewrite W;[exact V|rewrite frame_slot_offset by(pose proof(w2n_lt floor);lia);lia]]].
- apply(enlarge_block_cap t floor hp bs tab _);[|lia].
apply(block_middle_frame s t floor bs tab _ Rows);[rewrite G,FLOOKUP_UPDATE;reflexivity|exact D|exact B|intros;apply W;assumption].
Qed.
Lemma deposit_frame_allocate {F}(root s t:state 64 F)floor hp next:
deposit_heap_frame root s floor hp ->globals t=globals s |+(strlit "heap_ptr",ValWord next) ->
memory t=memory s ->deposit_heap_frame root t floor next.
Proof.
intros(G & W)New Mem;split;[rewrite New,G;apply fmap_ext;intro x;rewrite !FLOOKUP_UPDATE;destruct(decide _);reflexivity|intros a A;rewrite Mem;exact(W a A)].
Qed.
Lemma deposit_frame_write {F}(root s t:state 64 F)floor hp low len:
deposit_heap_frame root s floor hp ->globals t=globals s ->w2n floor<=low ->
unchanged_around_bytes s t low len ->deposit_heap_frame root t floor hp.
Proof. intros(G & W)New Order Write;split;[congruence|intros a A;rewrite Write by(left;lia);exact(W a A)]. Qed.
End Qzdd0.

Module Qzdd1.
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
Import Qz3 Qz1 Qz4a Qz4b7 Qz5.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Definition after_account_lookup:=match function_body guestFn_create_ether with DecCall _ _ _ _ q=>q|_=>Skip end.
Definition after_account_copy:=match after_account_lookup with Seq _ q=>q|_=>Skip end.
Definition account_copy_call:=match after_account_lookup with Seq p _=>p|_=>Skip end.
Definition after_account_add:=match after_account_copy with DecCall _ _ _ _ q=>q|_=>Skip end.
Definition commit_balance:=match after_account_add with Seq _ q=>q|_=>Skip end.
Lemma return_bind_width {F} key sh f args q(s t:state 64 F)rv vs pc ls rt val z:
evaluate(DecCall key sh f args q,s)=(Some(panSem.Return rv),t) ->
extra.OPT_MMAP(eval s)args=Some vs ->lookup_code(code s)f vs=Some(pc,(ls,rt)) ->
evaluate(pc,set_locals ls(dec_clock s))=(Some(panSem.Return val),z) ->shape_of val=sh.
Proof. intros Run A L B;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite A,L in Run;destruct(clock s=?0);[discriminate Run|];rewrite fix_clock_evaluate,B in Run;destruct(_ && _)%bool eqn:Check;[apply andb_true_iff in Check as(X & _);apply bool_decide_spec in X;exact X|discriminate Run]. Qed.
Lemma copied_balance_store {F}(s t:state 64 F)hp v:
has_word s(strlit "a")hp ->FLOOKUP(locals s)(strlit "nb")=Some v ->shape_of v=Comb[One;One;One;One] ->
w2n hp+56<dimword 64 ->evaluate(Store(Op asm.Add[Var Local(strlit "a");Const(n2w 8)])(Var Local(strlit "nb")),s)=(None,t) ->
globals t=globals s /\forall a,w2n a+8<=w2n hp ->memory t a=memory s a.
Proof.
intros A V Shape Room Run;set(dst:=(hp+n2w 8)%w).
assert(E:eval s(Op asm.Add[Var Local(strlit "a");Const(n2w 8)])=Some(ValWord dst)).
{ cbn[eval extra.OPT_MMAP];unfold has_word in A;rewrite A;change(Some(ValWord(hp+(n2w 8+n2w 0))%w)=Some(ValWord dst));rewrite(proj1 WORD_ADD_0);reflexivity. }
assert(Off:w2n dst=w2n hp+8)by(apply frame_slot_offset;lia).
assert(Width:forall w,eval s(Var Local(strlit "nb"))=Some w ->8*N.of_nat(List.length(flatten w))<=32).
{ intros w Ev;change(FLOOKUP(locals s)(strlit "nb")=Some w)in Ev;rewrite V in Ev;injection Ev as <-.
pose proof(length_flatten_eq_size_of_shape v ltac:(rewrite Shape;reflexivity))as Size.
assert(Len:forall(xs:list(word_lab 64)),N.of_nat(List.length xs)=list.LENGTH xs)by(induction xs;[reflexivity|cbn[List.length list.LENGTH];rewrite Nat2N.inj_succ,IHxs;reflexivity]). rewrite Len,Size,Shape;reflexivity. }
destruct(bounded_store_effect _ (Var Local(strlit "nb")) s t None dst 32 E ltac:(lia) Width Run)as(G & W);split;[exact G|intros a Old;apply W;left;lia].
Qed.
End Qzdd1.

Module Qzdd2.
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
Import Qz4f5 Qz1c6 Qz3 Qzdd1 Qz1 Qzd52 Qzdcd Qzdcb Qz18 Qzef Qz81 Qz54 Qzbfc Qz5 Qz159 Qz4f.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Definition before_journal_guard:=DecCall(strlit "old")(Comb[One;One])(strlit "htab_get")[Var Local(strlit "t");Var Local(strlit "key")](Seq journal_guard journal_after_guard).
Example journal_set_shape:function_body guestFn_jset=before_journal_guard.
Proof. reflexivity. Qed.
Lemma jset_before_publication_frame {F} root(start s t:state 64 F)hp log tab ret:
mapped s ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->w2n log+journal_bytes<=dimword 64 ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)) ->
has_word s(strlit "t")tab ->reached root start (function_body guestFn_jset)s ->
evaluate(function_body guestFn_jset,s)=(Some(panSem.Return ret),t) ->
exists z fin next n,reached root start publish_journal z /\evaluate(publish_journal,z)=(Some(panSem.Return ret),fin) /\
state_frame t=state_frame fin /\clock t=clock fin /\aligned 3 next /\ w2n hp<=w2n next<=w2n heap_limit /\
FLOOKUP(globals s)(strlit "journal_n")=Some(ValWord n) /\w2n n<journal_capacity /\globals z=globals s |+(strlit "heap_ptr",ValWord next) /\
memaddrs z=memaddrs s /\be z=be s /\journal_write_frame s z hp next log /\
forall k,List.In k [strlit "t";strlit "key";strlit "value"] ->FLOOKUP(locals z)k=FLOOKUP(locals s)k.
Proof.
intros M H Fit Bound J Cap T At Run;rewrite journal_set_shape in Run,At.
destruct(binding_returns_with_clock _ _ _ _ _ _ _ _ _ _ At Run)as(vs & pc & ls & sh & v & mid & last & Args & L & Enter & Get & Next & Body & End & Cl).
destruct(shaped_pair v(return_bind_width _ _ _ _ _ _ _ _ _ _ _ _ _ _ Run Args L Get))as(x & y & ->).
rewrite(proj1 M)in L;lazymatch type of Get with evaluate(_,?en)=_=>pose proof(arithmetic_reader_sound 8 (strlit "htab_get")ltac:(vm_compute;reflexivity) vs pc ls sh L en mid _ (proj1 M)Get)as Data end.
injection Data as Mem Gl;change(memory mid=memory s)in Mem;change(globals mid=globals s)in Gl.
lazymatch type of Body with evaluate(_,?st)=_=>set(b:=st)in * end.
assert(Mb:mapped b)by(exact(mapped_preserved _ _ _ _ Get M)).
destruct(returning_sequence journal_guard journal_after_guard b last ret eq_refl Body)as(u & Guard & Tail).
assert(G:globals b=globals s)by(exact Gl).
destruct(guard_has_room b u (n2w journal_capacity)(proj1 Mb)ltac:(rewrite G;exact Cap)Guard)as(-> & n & N & Room).
change(w2n n<journal_capacity)in Room.
assert(V:reached root start journal_after_guard b)by(eapply reached_child;[exact Next|apply seq_right_run;exact Guard]).
assert(Tb:has_word b(strlit "t")tab)by(unfold b,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact T).
assert(Old:FLOOKUP(locals b)(strlit "old")=Some(panSem.RStruct[ValWord x;ValWord y]))by(unfold b;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(journal_before_increment_frame root start b last hp log n tab (Word x)(Word y) ret Mb ltac:(unfold heap_ptr_at;rewrite G;exact H) Fit ltac:(rewrite G;exact J) N Room Bound Tb Old V Tail)
as(z & fin & h & Site & Pub & Last & Clock & Al & Size & Gz & Dz & Bz & OldMem & Loc).
destruct(evaluate_invariants _ _ _ _ Get)as(Dm & _ & Bm & _).
exists z,fin,h,n;split;[exact Site|split;[exact Pub|split;[exact(eq_trans End Last)|split;[lia|split;[exact Al|split;[exact Size|split;[now rewrite <-G|split;[exact Room|split;[now rewrite Gz,G|split;[exact(eq_trans Dz Dm)|split;[exact(eq_trans Bz Bm)|]]]]]]]]]]].
split;[intros a Low Out;rewrite(OldMem a Low Out);change(memory mid a=memory s a);now rewrite Mem|].
intros k Name;rewrite(Loc k Name);unfold b;cbn[set_var set_locals locals];destruct Name as[<-|[<-|[<-|[]]]];rewrite FLOOKUP_UPDATE;reflexivity.
Qed.
End Qzdd2.

Module Qzdd3.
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
Import Qz18 Qz8c Qz184 Qz158 Qz680 Qze1 Qz4d Qz67 Qz4a Qz55 Qz4f5 Qz82 Qz3 Qz5 Qz67e Qz150 Qz1 Qzd4.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz81 Qz1e Qze3 Qz69f Qz5f3 Qz479 Qz54 Qz42 Qz8f Qz8b8.
Import Qzd73 Qz679 Qzf0 Qzdc9 Qze0 Qz173 Qz1c6 Qz4d Qz3b8.
Import Qz677 Qzd52 Qz378 Qz4a Qz4f Qz51.
Import Qz49 Qzdca.
Import Qzdcb Qz40.
Import Qzbfc Qz156 Qzfd Qzdd0 Qz159 Qz86 Qz16a Qz9d Qzdcc.

Import Qzdcd Qzdd1 Qzef.
Import Qzdd2 Qz890.
Import alignment.
Definition journal_increment:prog 64:=Assign Global(strlit "journal_n")(Op asm.Add[Var Global(strlit "journal_n");Const(n2w 1)]).
Definition journal_set_call:=Call(Some(None,None))(strlit "htab_set")[Var Local(strlit "t");Var Local(strlit "key");Var Local(strlit "value")]:prog 64.
Theorem returning_jset_writer_frame {F} root(start s t:state 64 F)hp log tab key val ret:
mapped s ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->w2n log+journal_bytes<=dimword 64 ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)) ->
has_word s(strlit "t")tab ->has_word s(strlit "key")key ->has_word s(strlit "value")val ->
reached root start (function_body guestFn_jset)s ->evaluate(function_body guestFn_jset,s)=(Some(panSem.Return ret),t) ->
exists en fin rv next n,reached root start(function_body guestFn_htab_set)en /\
evaluate(function_body guestFn_htab_set,en)=(Some(panSem.Return rv),fin) /\state_frame t=state_frame fin /\clock t=clock fin /\
has_word en(strlit "t")tab /\has_word en(strlit "key")key /\has_word en(strlit "value")val /\
aligned 3 next /\w2n hp<=w2n next<=w2n heap_limit /\w2n n<journal_capacity /\
globals en=(globals s |+(strlit "heap_ptr",ValWord next))|+(strlit "journal_n",ValWord(n+n2w 1)%w) /\
memaddrs en=memaddrs s /\be en=be s /\journal_write_frame s en hp next log.
Proof.
intros M H Fit Bound J Cap T K V At Run.
destruct(jset_before_publication_frame root start s t hp log tab ret M H Fit Bound J Cap T At Run)
as(z & last & next & n & Site & Pub & Frame & Cl & Al & Size & N & Room & G & D & B & Mem & L).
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
assert(SiteEn:reached root start(function_body guestFn_htab_set)en).
{ eapply reached_child;[exact AtCall|apply called_run with(rt:=One);exists [ValWord tab;ValWord key;ValWord val];split;[exact Args|split;[exact Look|exact(returned_discard_has_clock _ _ _ _ Call)]]]. }
exists en,fin,rv,next,n;split;[exact SiteEn|split;[exact Ev|split;[exact Frame|split;[exact Cl|]]]].
split;[reflexivity|split;[reflexivity|split;[reflexivity|split;[exact Al|split;[exact Size|split;[exact Room|split;[|exact(conj D(conj B Mem))]]]]]]].
change(globals z |+(strlit "journal_n",ValWord(n+n2w 1)%w)=(globals s |+(strlit "heap_ptr",ValWord next))|+(strlit "journal_n",ValWord(n+n2w 1)%w));now rewrite G.
Qed.

Theorem returning_jset_writer {F} root(start s t:state 64 F)hp log tab key val ret:
mapped s ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->w2n log+journal_bytes<=dimword 64 ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)) ->
has_word s(strlit "t")tab ->has_word s(strlit "key")key ->has_word s(strlit "value")val ->
reached root start (function_body guestFn_jset)s ->evaluate(function_body guestFn_jset,s)=(Some(panSem.Return ret),t) ->
exists en fin rv next n,reached root start(function_body guestFn_htab_set)en /\
evaluate(function_body guestFn_htab_set,en)=(Some(panSem.Return rv),fin) /\state_frame t=state_frame fin /\clock t=clock fin /\
has_word en(strlit "t")tab /\has_word en(strlit "key")key /\has_word en(strlit "value")val /\
aligned 3 next /\w2n hp<=w2n next<=w2n heap_limit /\w2n n<journal_capacity /\
globals en=(globals s |+(strlit "heap_ptr",ValWord next))|+(strlit "journal_n",ValWord(n+n2w 1)%w) /\
memaddrs en=memaddrs s /\be en=be s /\journal_older_frame s en hp log.
Proof.
intros M H Fit Bound J Cap T K V At Run.
destruct(returning_jset_writer_frame root start s t hp log tab key val ret M H Fit Bound J Cap T K V At Run)
as(en & fin & rv & next & n & Visit & Tail & Frame & Clock & T' & K' & V' & Align & Span & Count & Names & Domain & Byte & Write).
exists en,fin,rv,next,n;repeat first[assumption|split].
intros a Low Away;exact(Write a(or_introl Low)Away).
Qed.
End Qzdd3.

Module Qzdd4.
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
Import Qz8dd Qz670.
Import Qz8de Qz8d5 Qz66f Qz66e.
Import Qz44f Qz8f3.
Import Qzbfe Qzbff Qzbfd Qz663.
Import Qzc00 Qzc01.
Import Qzc02 Qzc04.
Import Qzcd1 Qzcd0 Qzcd7 Qzce1 Qzce0 Qz8c7 Qz31b Qz5d5 Qz6ad Qz6ac Qze1 Qz1e Qz450 Qz679.
Import Qzce2 Qzd50 Qzd55 Qzd1f Qzd22 Qzd4 Qz4a.
Import Qzd57 Qzd54 Qzd52 Qzd69 Qzd6b Qz8cb Qz6a5 Qz6a4 Qz8c5 Qz378.
Import Qzd6c Qzc09 Qzd6d Qzc06 Qzc08.
Import Qzd6e Qzd5b Qzd4f Qz5bc Qz17c.
Import Qzd6f Qz662.
Import Qzdcd.
Import Qzdce Qzdcf Qzdd3 Qz2ac.
Theorem withdrawal_jset_keeps_tables {F}(s t:state 64 F)bo arr idx w dest key val ret:
mapped s ->withdrawal_tables s bo arr idx w ->(dest=w_bt w \/ dest=w_rd w \/dest=w_wr w) ->
sourceBase<=w2n key ->w2n key+27<=w2n(w_bs w) ->
has_word s(strlit "t")dest ->has_word s(strlit "key")key ->has_word s(strlit "value")val ->
evaluate(function_body guestFn_jset,s)=(Some(panSem.Return ret),t) ->withdrawal_tables t bo arr idx w.
Proof.
intros M State Dest Lo Bound T K V Run.
pose proof State as(hp & a & d & e & H & _ & Hi & _ & J & Cap & _ & _ & _ & _ & Past & _).
destruct(returning_jset_writer (function_body guestFn_jset)s s t hp(w_log w)dest key val ret M H Hi ltac:(pose proof(w2n_lt bo);lia)
J Cap T K V(reached_root _ _)Run)as(en & fin & rv & next & n & Site & Call & Frame & Clock & Te & Ke & Ve & Al & Span & _ & G & D & B & Write).
assert(Gl:withdrawal_global_frame s en).
{ intros k Mem;rewrite G;cbn[withdrawal_globals List.map List.In]in Mem;destruct Mem as[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]];rewrite !FLOOKUP_UPDATE;reflexivity. }
assert(Hn:heap_ptr_at en next)by(unfold heap_ptr_at;rewrite G,!FLOOKUP_UPDATE;reflexivity).
pose proof(tables_across_journal_frame s en bo arr idx w hp next State H Hn Al Span Gl D B Write)as In.
pose proof(withdrawal_set_keeps_tables en fin bo arr idx w dest key val rv (path_mapped _ _ _ _ M Site)In Dest Lo Bound Te Ke Ve Call)as Out.
change(withdrawal_tables(state_frame t)bo arr idx w);rewrite Frame;exact Out.
Qed.
End Qzdd4.

Module Qzdd5.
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
Import Qz8dd Qz670.
Import Qz8de Qz8d5 Qz66f Qz66e.
Import Qz44f Qz8f3.
Import Qzbfe Qzbff Qzbfd Qz663.
Import Qzc00 Qzc01.
Import Qzc02 Qzc04.
Import Qzcd1 Qzcd0 Qzcd7 Qzce1 Qzce0 Qz8c7 Qz31b Qz5d5 Qz6ad Qz6ac Qze1 Qz1e Qz450 Qz679.
Import Qzce2 Qzd50 Qzd55 Qzd1f Qzd22 Qzd4 Qz4a.
Import Qzd54 Qzd52 Qzd69 Qz8cb Qz6a5 Qz6a4 Qz8c5 Qz378.
Import Qzd6c Qzd6d Qzc06 Qzc08.
Import Qzd6e Qzd5b Qzd4f Qz5bc Qz17c.
Import Qzd6f Qz662.
Import Qzdcd.
Import Qzd57 Qzc09 Qzd6b Qzd6a.
Lemma withdrawal_tables_empty {F}(s:state 64 F)bo arr idx w:withdrawal_tables s bo arr idx w ->empty_transaction_storage s.
Proof.
intros(hp & a & d & e & _ & _ & _ & _ & _ & _ & _ & Ts & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Slot & (Root & Count) & _).
exists(w_ts w),(w_storage w);auto.
Qed.
End Qzdd5.

Module Qzdd6.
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
Import Qz18 Qz8c Qz184 Qz158 Qz680 Qze1 Qz4d Qz67 Qz4a Qz55 Qz4f5 Qz82 Qz3 Qz5 Qz67e Qz150 Qz1 Qzd4.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz81 Qz1e Qze3 Qz69f Qz5f3 Qz479 Qz54 Qz42 Qz8f Qz8b8.
Import Qzd73 Qz679 Qzf0 Qzdc9 Qze0 Qz890 Qz173 Qz1c6 Qz4d Qz3b8.
Section ReturnPost.
Context {F}(start:state 64 F)(lower:N).
Local Abbreviation root:=Qz1e.entry_call.


Definition data_stable (P:state 64 F->Prop):=forall s t,memory t=memory s ->globals t=globals s ->
memaddrs t=memaddrs s ->be t=be s ->P s ->P t.






End ReturnPost.
End Qzdd6.

Module Qzdd7.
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
Import Qz8dd Qz670.
Import Qz8de Qz8d5 Qz66f Qz66e.
Import Qz44f Qz8f3.
Import Qzbfe Qzbff Qzbfd Qz663.
Import Qzc00 Qzc01.
Import Qzc02 Qzc04.
Import Qzcd1 Qzcd0 Qzcd7 Qzce1 Qzce0 Qz8c7 Qz31b Qz5d5 Qz6ad Qz6ac Qze1 Qz1e Qz450 Qz679.
Import Qzce2 Qzd50 Qzd55 Qzd1f Qzd22 Qz4a.
Import Qzd57 Qzd54 Qzd52 Qzd69 Qzd6b Qz8cb Qz6a5 Qz6a4 Qz8c5 Qz378.
Import Qzd6c Qzc09 Qzd6d Qzc06 Qzc08.
Import Qzd6e Qzd5b Qzd4f Qz5bc Qz17c.
Import Qzd6f Qz662.
Import Qzdcd.
Import Qzdce Qzdcf Qzdd3 Qz2ac.
Import Qzdd4 Qzdd5 Qzdd6 Qz8f Qz8c Qzd4.
Lemma withdrawal_tables_same {F} bo arr idx w:@data_stable F(fun s=>withdrawal_tables s bo arr idx w).
Proof.
intros s t Mem G D B St;pose proof St as(hp & a & d & e & H & Al & Hi & Rest).
apply(tables_across_journal_frame s t bo arr idx w hp hp St H);[unfold heap_ptr_at;rewrite G;exact H|exact Al|lia|intros k _;now rewrite G|exact D|exact B|intros x _ _;now rewrite Mem].
Qed.
Definition withdrawal_table_field name off:exp 64:=panLang.Load One(Op asm.Add[Var Global(strlit name);Const(n2w off)]).
Lemma withdrawal_field_value {F}(s:state 64 F)name base off tab:
FLOOKUP(globals s)(strlit name)=Some(ValWord base) ->leaf_table_slot s base off tab ->
eval s(withdrawal_table_field name off)=Some(ValWord tab).
Proof.
intros G(D & V);cbn[withdrawal_table_field eval extra.OPT_MMAP];rewrite G.
change(mem_load One (base+(n2w off+n2w 0))%w (memaddrs s)(memory s)(structs s)=Some(ValWord tab));rewrite(proj1 WORD_ADD_0);cbn[mem_load mem_load_f];destruct(classical_dec _)as[Yes|No];[unfold gas_cell in V;now rewrite V|contradiction].
Qed.
Inductive withdrawal_writer:=BlockRead|TransactionRead|TransactionWrite.
Definition writer_field f:=match f with BlockRead=>withdrawal_table_field "bs" 72|TransactionRead=>withdrawal_table_field "ts" 8|TransactionWrite=>withdrawal_table_field "ts" 16 end.
Definition writer_table w f:=match f with BlockRead=>w_bt w|TransactionRead=>w_rd w|TransactionWrite=>w_wr w end.
Definition writer_function f:=match f with TransactionWrite=>strlit "jset"|_=>strlit "htab_set" end.
Definition writer_body f:=match f with TransactionWrite=>function_body guestFn_jset|_=>function_body guestFn_htab_set end.
Definition withdrawal_write_call f key v:=Call(Some(None,None))(writer_function f)[writer_field f;key;v].
Example withdrawal_writer_lookup:forall f,FLOOKUP guest_table(writer_function f)=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(writer_body f,One)).
Proof. destruct f;vm_compute;reflexivity. Qed.
Lemma withdraw_write_return {F}(s t:state 64 F)bo arr idx w f key v addr val:
mapped s ->withdrawal_tables s bo arr idx w ->sourceBase<=w2n addr ->w2n addr+27<=w2n(w_bs w) ->
eval s key=Some(ValWord addr) ->eval s v=Some(ValWord val) ->evaluate(withdrawal_write_call f key v,s)=(None,t) ->
withdrawal_tables t bo arr idx w.
Proof.
intros M W Lo End K V Run;pose proof W as(hp & a & d & e & _ & _ & _ & _ & _ & _ & Bs & Ts & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bslot & Rd & Wr & _).
assert(Dst:eval s(writer_field f)=Some(ValWord(writer_table w f)))by(destruct f;first[eapply withdrawal_field_value;[exact Bs|exact Bslot]|eapply withdrawal_field_value;[exact Ts|exact Rd]|eapply withdrawal_field_value;[exact Ts|exact Wr]]).
destruct(ordinary_call_exit _ _ _ _ _ Run Logic.I)as(vs & pc & ls & sh & rv & z & Args & L & Body & _ & ->).
change(extra.OPT_MMAP(eval s)[writer_field f;key;v]=Some vs)in Args;cbn[extra.OPT_MMAP]in Args;rewrite Dst,K,V in Args;injection Args as <-.
unfold lookup_code in L;rewrite(proj1 M),(withdrawal_writer_lookup f)in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in * end.
assert(S:withdrawal_tables en bo arr idx w)by(exact(withdrawal_tables_same bo arr idx w s en eq_refl eq_refl eq_refl eq_refl W)).
assert(D:writer_table w f=w_bt w \/writer_table w f=w_rd w \/writer_table w f=w_wr w)by(destruct f;cbn;auto).
change(withdrawal_tables z bo arr idx w);destruct f;
first[exact(withdrawal_set_keeps_tables en z bo arr idx w _ addr val rv M S D Lo End eq_refl eq_refl eq_refl Body)|
exact(withdrawal_jset_keeps_tables en z bo arr idx w _ addr val rv M S D Lo End eq_refl eq_refl eq_refl Body)].
Qed.
End Qzdd7.

Module Qzdd8.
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
Import Qz8dd Qz670.
Import Qz8de Qz8d5 Qz66f Qz66e.
Import Qz44f Qz8f3.
Import Qzbfe Qzbff Qzbfd Qz663.
Import Qzc00 Qzc01.
Import Qzc02 Qzc04.
Import Qzcd1 Qzcd0 Qzcd7 Qzce1 Qzce0 Qz8c7 Qz31b Qz5d5 Qz6ad Qz6ac Qze1 Qz1e Qz450 Qz679.
Import Qzce2 Qzd50 Qzd55 Qzd1f Qzd22 Qz4a.
Import Qzd57 Qzd54 Qzd52 Qzd69 Qzd6b Qz8cb Qz6a5 Qz6a4 Qz8c5 Qz378.
Import Qzd6c Qzc09 Qzd6d Qzc06 Qzc08.
Import Qzd6e Qzd5b Qzd4f Qz5bc Qz17c.
Import Qzd6f Qz662.
Import Qzdcd.
Import Qzdce Qzdcf Qzdd3 Qz2ac.
Import Qzdd4 Qzdd5 Qzdd6 Qz8f Qz8c Qzd4.
Import alist.
Import Qzdd7 Qz679 Qz7 Qz906.
Definition withdraw_call f args:=Call(Some(None,None))f args:prog 64.
Lemma withdraw_unary {F}(s t:state 64 F)f e name body arg:
code s=guest_table ->FLOOKUP guest_table f=Some([(name,One)],(body,One)) ->eval s e=Some(ValWord arg) ->
evaluate(withdraw_call f[e],s)=(None,t) ->
exists en fin rv,evaluate(body,en)=(Some(panSem.Return rv),fin) /\has_word en name arg /\
state_frame en=state_frame s /\state_frame t=state_frame fin.
Proof.
intros C Fn V Run;destruct(ordinary_call_exit _ _ _ _ _ Run Logic.I)as(vs & pc & ls & sh & rv & z & A & L & E & _ & ->).
change(extra.OPT_MMAP(eval s)[e]=Some vs)in A;cbn[extra.OPT_MMAP]in A;rewrite V in A;injection A as <-.
unfold lookup_code in L;rewrite C,Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of E with evaluate(_,?st)=_=>exists st,z,rv end;split;[exact E|split;[|auto]];unfold has_word;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;cbn;destruct(decide _);congruence.
Qed.
Lemma withdraw_binary {F}(s t:state 64 F)f e1 e2 body addr val:
code s=guest_table ->FLOOKUP guest_table f=Some([(strlit "addr",One);(strlit "a",One)],(body,One)) ->
eval s e1=Some(ValWord addr) ->eval s e2=Some(ValWord val) ->evaluate(withdraw_call f[e1;e2],s)=(None,t) ->
exists en fin rv,evaluate(body,en)=(Some(panSem.Return rv),fin) /\has_word en(strlit "addr")addr /\has_word en(strlit "a")val /\
state_frame en=state_frame s /\state_frame t=state_frame fin.
Proof.
intros C Fn V1 V2 Run;destruct(ordinary_call_exit _ _ _ _ _ Run Logic.I)as(vs & pc & ls & sh & rv & z & A & L & E & _ & ->).
change(extra.OPT_MMAP(eval s)[e1;e2]=Some vs)in A;cbn[extra.OPT_MMAP]in A;rewrite V1,V2 in A;injection A as <-.
unfold lookup_code in L;rewrite C,Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of E with evaluate(_,?st)=_=>exists st,z,rv end;exact(conj E(conj eq_refl(conj eq_refl(conj eq_refl eq_refl)))).
Qed.
Lemma tables_at_frame {F}(s t:state 64 F)bo arr idx w:state_frame t=state_frame s ->withdrawal_tables s bo arr idx w ->withdrawal_tables t bo arr idx w.
Proof. intros E S;change(withdrawal_tables(state_frame t)bo arr idx w);rewrite E;exact S. Qed.
Lemma set_account_withdrawal {F}(s t:state 64 F)bo arr idx w addr val ret:mapped s ->withdrawal_tables s bo arr idx w ->
sourceBase<=w2n addr ->w2n addr+27<=w2n(w_bs w) ->has_word s(strlit "addr")addr ->has_word s(strlit "a")val ->
evaluate(function_body guestFn_set_account,s)=(Some(panSem.Return ret),t) ->withdrawal_tables t bo arr idx w.
Proof.
intros M W Lo Hi A V Run;destruct(returning_sequence(withdrawal_write_call TransactionWrite (Var Local(strlit "addr"))(Var Local(strlit "a"))) _ s t ret eq_refl Run)as(u & Call & End).
apply(tables_at_frame u t _ _ _ _ (direct_return_frame _ _ _ _ End));exact(withdraw_write_return s u bo arr idx w TransactionWrite (Var Local(strlit "addr"))(Var Local(strlit "a")) addr val M W Lo Hi A V Call).
Qed.
Lemma set_account_call_tables {F}(s t:state 64 F)bo arr idx w addr val e1 e2:mapped s ->withdrawal_tables s bo arr idx w ->
sourceBase<=w2n addr ->w2n addr+27<=w2n(w_bs w) ->eval s e1=Some(ValWord addr) ->eval s e2=Some(ValWord val) ->
evaluate(withdraw_call(strlit "set_account")[e1;e2],s)=(None,t) ->withdrawal_tables t bo arr idx w.
Proof.
intros M W Lo Hi A V Run;destruct(withdraw_binary s t (strlit "set_account") e1 e2 (function_body guestFn_set_account) addr val (proj1 M)ltac:(vm_compute;reflexivity)A V Run)
as(en & fin & rv & E & K & Va & Entry & Exit).
assert(Me:mapped en)by(change(mapped(state_frame en));rewrite Entry;exact M).
exact(tables_at_frame fin t _ _ _ _ Exit(set_account_withdrawal en fin bo arr idx w addr val rv Me(tables_at_frame s en _ _ _ _ Entry W)Lo Hi K Va E)).
Qed.
End Qzdd8.

Module Qzdd9.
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
Import Qz5 Qz3 Qz1 Qz40 Qz67 Qz18 Qz55 Qz56 Qz42 Qz378 Qz4f Qz2ef Qz50 Qz4a Qz154 Qz384 Qz629 Qz74 Qz150 Qz51 Qz159.

Open Scope N_scope.
Local Opaque evaluate guest_table.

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

Import Qz653 Qz652.

Import Qz654 Qz659.
Local Abbreviation union_body := (function_body guestFn_htab_union_into).
Local Abbreviation setter := (function_body guestFn_htab_set).
Import Qz65a Qz672 Qz670 Qz66f.
Import Qz673 Qz153 Qz184 Qz662.
Import Qz674 Qz14e Qz521 Qz151 Qz527 Qz560 Qz585 Qz549 Qz535 Qz581 Qz51e Qzd4.
Import Qz675 Qz8bf Qz690.
Import Qz66e Qz671.
Import Qz8c0.

Import Qz693 Qz515 Qz676.


Import Qz8c2 Qz679.
Import Qz8c3 Qz1c6.
Import Qz8c4 Qz680 Qz682.
Local Abbreviation optional_tail:=(after_account_mark(function_body guestFn_get_account_optional)).
Local Abbreviation pre:=(function_body guestFn_get_pre_state_account_optional).
Import Qz8d5 Qz173.
Local Abbreviation record_call:=(Call(Some(None,None))(strlit "record_pre_state_read")[Var Local(strlit "addr")]:prog 64).
Import Qz8d7 Qzcda Qz906.
Local Abbreviation opttail:=(after_account_mark(function_body guestFn_get_account_optional)).
Theorem optional_tail_reached_or_mark {F} root(start s t:state 64 F) addr val:
reached root start opttail s -> code s=guest_table ->has_word s(strlit "addr")addr ->
evaluate(opttail,s)=(Some(panSem.Return val),t) ->
state_frame t=state_frame s \/exists mark done_ fin rv,
state_frame mark=state_frame s /\has_word mark(strlit "addr")addr /\evaluate(mark_read_call 8 "addr",mark)=(None,done_) /\
reached root start block_lookup_tail done_ /\evaluate(block_lookup_tail,done_)=(Some(panSem.Return rv),fin) /\state_frame t=state_frame fin.
Proof.
intros At C Key Run.
destruct(binding_returns_to_frame _ _ _ _ _ _ _ _ _ _ At Run)as(vs & p & ls & rt & v & mid & last & A & L & _ & Get & Post & Tail & Final).
assert(D:FLOOKUP guest_table(strlit "htab_get")=Some([(strlit "t",One);(strlit "key",One)],(function_body guestFn_htab_get,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ C D L)as ->.
lazymatch type of Get with evaluate(_,?st)=_=>pose proof(get_return_frame st mid v C Get)as Frame end.
lazymatch type of Tail with evaluate(_,?st)=_=>set(after:=st)in * end.
assert(K:has_word after(strlit "addr")addr)by(unfold after,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Key).
change(evaluate(Seq(If(Cmp NotEqual(RField 0(Var Local(strlit "w")))(Const(n2w 0)))(panLang.Return(RField 1(Var Local(strlit "w"))))Skip)(DecCall(strlit "a")One(strlit "get_pre_state_account_optional")[Var Local(strlit "addr")](panLang.Return(Var Local(strlit "a")))),after)=(Some(panSem.Return val),last))in Tail.
rewrite evaluate_eqn in Tail;cbn[evaluate_body]in Tail;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in Tail;cbn[evaluate_body]in Tail.
destruct(eval after (Cmp NotEqual(RField 0(Var Local(strlit "w")))(Const(n2w 0))))as[[[w]| |]|]eqn:W;try discriminate Tail.
destruct(negb _)eqn:Test in Tail.
- rewrite(evaluate_eqn(panLang.Return _))in Tail;cbn[evaluate_body]in Tail;destruct(eval after _)as[x|]in Tail;try discriminate Tail;destruct(_ <=? 32)in Tail;try discriminate Tail;injection Tail as _ <-;left;rewrite Final;exact Frame.
- change(evaluate(DecCall(strlit "a")One(strlit "get_pre_state_account_optional")[Var Local(strlit "addr")](panLang.Return(Var Local(strlit "a"))),after)=(Some(panSem.Return val),last))in Tail.
set(cont:=DecCall(strlit "a")One(strlit "get_pre_state_account_optional")[Var Local(strlit "addr")](panLang.Return(Var Local(strlit "a"))):prog 64).
assert(Go:reached root start cont after).
{ eapply reached_child;[exact Post|apply seq_right_run;rewrite evaluate_eqn;cbn[evaluate_body];rewrite W,Test;reflexivity]. }
assert(Fn:FLOOKUP guest_table(strlit "get_pre_state_account_optional")=Some([(strlit "addr",One)],(pre,One)))by(vm_compute;reflexivity).
assert(Ca:code after=guest_table)by(change(code mid=guest_table);rewrite(evaluate_code_invariant _ _ _ _ Get);exact C).
destruct(unary_forward_return root start after last _ _ _ _ _ addr _ val Go ltac:(rewrite Ca;exact Fn) K Tail)as(m & f & v' & Pre & A' & Entry & Body & Forward).
rewrite(proj2 installed_account_marks)in Body,Pre.
destruct(returning_sequence (mark_read_call 8 "addr") _ _ _ _ eq_refl Body)as(z & Mark & Rest).
right;exists m,z,f,v';split;[rewrite Entry;exact Frame|split;[exact A'|split;[exact Mark|split;[eapply reached_child;[exact Pre|apply seq_right_run;exact Mark]|split;[exact Rest|now rewrite Final,Forward]]]]].
Qed.
End Qzdd9.

Module Qzdda.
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
Import Qz8dd Qz670.
Import Qz8de Qz8d5 Qz66f Qz66e.
Import Qz44f Qz8f3.
Import Qzbfe Qzbff Qzbfd Qz663.
Import Qzc00 Qzc01.
Import Qzc02 Qzc04.
Import Qzcd1 Qzcd0 Qzcd7 Qzce1 Qzce0 Qz8c7 Qz31b Qz5d5 Qz6ad Qz6ac Qze1 Qz1e Qz450.
Import Qzce2 Qzd50 Qzd55 Qzd1f Qzd22 Qz4a.
Import Qzd57 Qzd54 Qzd52 Qzd69 Qzd6b Qz8cb Qz6a5 Qz6a4 Qz8c5 Qz378.
Import Qzd6c Qzc09 Qzd6d Qzc06 Qzc08.
Import Qzd6e Qzd5b Qzd4f Qz5bc Qz17c.
Import Qzd6f Qz662.
Import Qzdcd.
Import Qzdce Qzdcf Qzdd3 Qz2ac.
Import Qzdd4 Qzdd6 Qz8f Qz8c Qzd4.
Import Qzdd7 Qz679 Qz7.
Import Qzdd8 Qzd6a Qzdd5 Qz4f5 Qz55 Qz64 Qz906.
Import Qzdd9 Qzcdb Qz8d7 Qz8b8 Qze3 Qz8c4.
Import Qz455 Qz31e Qz319 Qz2f2 Qz197 Qzc54 Qzcee Qzd14 Qzd4d.
Import SourceSemantics.
Import Qz8e9.
Example witness_withdrawal_globals:forallb(fun k=>forallb(Qz17c.entry_ok k ws_member)(functions guestAst)&&keeps_key k ws_member after_block_read)withdrawal_globals=true.
Proof. vm_compute;reflexivity. Qed.
Import Qz23.
Local Opaque guestAst guest_table.
Theorem withdrawal_witness_tables input ctxt s0 k en last bo arr idx w nib lower rv:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start after_block_read en ->withdrawal_tables en bo arr idx w ->
w2n(w_bs w)<=w2n bo ->FLOOKUP(globals en)nibble_key=Some(ValWord nib) ->w2n nib+64<=w2n(w_bs w) ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
evaluate(after_block_read,en)=(Some(panSem.Return rv),last) ->lower<=clock last ->withdrawal_tables last bo arr idx w.
Proof.
intros D start At St Order Nib Nlo U P Run Time.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(declaration_base _ _ _ D)as Base;pose proof(path_code _ _ (proj1 M) _ _ At)as C.
pose proof St as(hp & a & d & e & Hp & Al & Hi & Sk & J & Cap & Bs & Ts & Low & Key & Past & Gap & Fit & Floor & Bgap & Btend & Lr & Lw & Ls & End & Out & Bslot & Rd & Wr & Sto & Root & Sep & Gr).
assert(Old:forall x,w2n(w_bs w)<=w2n x ->w2n x+8<=w2n hp ->memory last x=memory en x).
{ intros x L H;apply(witness_word_kept en last x rv C);[|exact Run].
apply(initialized_witness_word input ctxt s0 k en last hp nib x lower rv D At Hp Hi H Nib);try assumption;lia. }
destruct(returning_marked_heap_floor after_block_read en last(w2n hp)rv C eq_refl eq_refl eq_refl(ex_intro _ hp(conj Hp(conj(N.le_refl _)Hi)))Run)as(next & H & Span).
assert(Range:heap_in_range en).
{ exists hp;split;[exact Hp|unfold valid_heap_mark;change(w2n hp<=scratchStart)in Hi;assert(sourceBase<=w2n sponge_frontier)by(vm_compute;discriminate);split;[lia|exact(conj Hi Al)]]. }
destruct(heap_run_post Qz1e.entry_call start 0 (proj1 M) Base(source_release_marks start M Base)(after_block_read,en)At eq_refl _ _ Run Logic.I (N.le_0_l _)Range)as(other & Ptr & _ & _ & Align).
unfold heap_ptr_at in H;rewrite H in Ptr;injection Ptr as <-.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
apply(withdrawal_tables_transfer en last bo arr idx w hp next St Hp H Align Span).
- intros key In;pose proof witness_withdrawal_globals as All;rewrite forallb_forall in All;specialize(All key In);apply andb_true_iff in All as(OK & Check);exact(run_keeps_key _ _ OK (_,en) C Check _ _ Run).
- exact Dom.
- intros b n x Header [Lo Hx];apply Old;destruct Header as[(-> & ->)|[(-> & ->)|[(-> & ->)|(-> & ->)]]];lia.
- exists a,d,e;apply(group_data_frame en last hp next _ _ Gr (proj1 Span) Dom Byte).
intros row b n x In Seg [Lo Hx];destruct(instance_span en hp row b n (proj1(proj1 Gr row In))Seg)as(L & R).
apply Old;[|lia];destruct In as[<-|[<-|[<-|[]]]];cbn[table_address address_table]in L;lia.
Qed.
End Qzdda.

Module Qzddb.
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
Lemma active_table_frame {F}(en last:state 64 F)bs pl rows n bo arr tx log builder hp next:
active_block_transaction_tables en bs pl rows n bo arr tx log builder ->heap_ptr_at en hp ->
heap_ptr_at last next ->aligned 3 next ->w2n hp<=w2n next<=w2n heap_limit ->
FLOOKUP(globals last)(strlit "bs")=FLOOKUP(globals en)(strlit "bs") ->
FLOOKUP(globals last)(strlit "ts")=FLOOKUP(globals en)(strlit "ts") ->
memaddrs last=memaddrs en ->be last=be en ->
(forall x,w2n bs<=w2n x ->w2n x+8<=w2n hp ->memory last x=memory en x) ->
active_block_transaction_tables last bs pl rows n bo arr tx log builder.
Proof.
intros (h & old & fresh & Ptr & Al & Hi & BsFit & TxFit & Bs & Ts & Block & Tx & Unique & Gr & Bounds) Hp H Align Span G T Dom Byte Old.
unfold heap_ptr_at in Ptr;rewrite Hp in Ptr;injection Ptr as <-.
exists next,old,fresh;split;[exact H|split;[exact Align|split;[lia|split;[exact BsFit|split;[lia|]]]]].
split;[rewrite G;exact Bs|split;[rewrite T;exact Ts|]].
split.
- apply(transfer_table_bindings en last bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x [L E];apply Old;lia]|exact Block].
intros r InR;apply in_app_or in InR as[I|[<-|[]]];[exact(planned_offsets _ _ block_rows_checked _ I)|reflexivity].
- split.
+ apply(transfer_table_bindings en last tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x [L E];apply Old;lia]|exact Tx].
intros r InR;unfold tx_rows in InR;cbn[List.In]in InR;repeat destruct InR as[<-|InR];try contradiction;reflexivity || (vm_compute;discriminate).
+ split;[exact Unique|split;[|intros b len O;specialize(Bounds b len O);lia]].
apply(group_data_frame en last hp next _ _ Gr (proj1 Span) Dom Byte).
intros r b len a R Sg [L E];destruct(proj1 Gr r R)as(Ready & Apart).
destruct(instance_span en hp r b len Ready Sg)as(Lo & End).
assert(ApartPrefix:segment_apart(n2w 88)(w2n bs+80-88)b len).
{ apply Apart;[left;unfold withdrawal_block_regions;right;right;right;right;right;auto|exact Sg]. }
unfold segment_apart in ApartPrefix;change(w2n(n2w 88:word 64))with 88 in ApartPrefix;destruct ApartPrefix;apply Old;try lia.
destruct Ready as(BaseR & _);unfold sourceBase in BaseR;lia.
Qed.
End Qzddb.

Module Qzddc.
Import Qz6a8 Qz6aa.
Import alignment.
Import Qzd5d Qz6a4 Qz8f2.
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
Import Qzc09 Qz8c5 Qzd5b Qz5ad Qzc06.
Lemma tx_row_compatible r:List.In r tx_rows ->row_compatible r.
Proof. cbn[tx_rows List.In];intros H;repeat destruct H as[<-|H];try contradiction;unfold row_compatible,table_key_width;cbn[record_key_size record_stride];intuition (vm_compute;congruence). Qed.
Import Qzd5c Qzd5e Qzd60.
Import Qzd61 Qzd62 Qzc0c Qzd64.
Import Qzd65.
Import Qzd66.
Lemma owned_message_tables_frame {F}(s t:state 64 F)bs tx msg fence first (owns:word 64->N->Prop) hp stop:
message_tables_owning s bs tx msg fence first owns ->heap_ptr_at s hp ->heap_ptr_at t stop ->
aligned 3 stop ->w2n hp<=w2n stop<=w2n heap_limit ->
FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") ->FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts") ->
memaddrs t=memaddrs s ->be t=be s ->(forall a,w2n a+8<=w2n hp ->memory t a=memory s a) ->
message_tables_owning t bs tx msg fence first owns.
Proof.
intros (h & old & fresh & warm & H & Ah & Hi & BsFit & TxFit & Floor & Top & First & Bs & Ts & Block & Tx & Warm & Gr & Unique & Bounds) Ptr Stop Al Span BG TG Dom Byte Keep.
unfold heap_ptr_at in H;rewrite Ptr in H;injection H as <-.
exists stop,old,fresh,warm;split;[exact Stop|split;[exact Al|split;[lia|split;[exact BsFit|split;[exact TxFit|split;[exact Floor|split;[exact Top|split;[lia|]]]]]]]].
split;[rewrite BG;exact Bs|split;[rewrite TG;exact Ts|]].
split.
- apply(transfer_table_bindings s t bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x [L E];apply Keep;lia]|exact Block].
intros row I;apply in_app_or in I as[I|[<-|[]]];[exact(planned_offsets _ _ block_rows_checked _ I)|reflexivity].
- split.
+ apply(transfer_table_bindings s t tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x [L E];apply Keep;lia]|exact Tx].
intros row I;unfold tx_rows in I;cbn[List.In]in I;repeat destruct I as[<-|I];try contradiction;reflexivity || (vm_compute;discriminate).
+ split.
* apply(transfer_table_bindings s t msg _ _ 176 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x [L E];apply Keep;lia]|exact Warm].
intros row [<-|[<-|[]]];vm_compute;discriminate.
* split;[|split;[exact Unique|intros b len O;specialize(Bounds b len O);lia]].
apply(group_data_frame s t hp stop _ _ Gr (proj1 Span) Dom Byte);intros r b len a I Seg [Low End].
pose proof(proj2(instance_span s hp r b len (proj1(proj1 Gr r I))Seg));apply Keep;lia.
Qed.

Lemma message_tables_frame {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp stop:
active_message_tables s bs pl rows n bo arr tx log builder msg fence first ->heap_ptr_at s hp ->heap_ptr_at t stop ->
aligned 3 stop ->w2n hp<=w2n stop<=w2n heap_limit ->
FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") ->FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts") ->
memaddrs t=memaddrs s ->be t=be s ->(forall a,w2n a+8<=w2n hp ->memory t a=memory s a) ->
active_message_tables t bs pl rows n bo arr tx log builder msg fence first.
Proof. exact(owned_message_tables_frame s t bs tx msg fence first _ hp stop). Qed.
End Qzddc.

Module Qzddd.
Import Qz6a8 Qz6aa.
Import alignment.
Import Qzd5d Qz6a4 Qz8f2.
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
Import Qzc09 Qz8c5 Qzd5b Qz5ad Qzc06.
Lemma tx_row_compatible r:List.In r tx_rows ->row_compatible r.
Proof. cbn[tx_rows List.In];intros H;repeat destruct H as[<-|H];try contradiction;unfold row_compatible,table_key_width;cbn[record_key_size record_stride];intuition (vm_compute;congruence). Qed.
Import Qzd5c Qzd5e Qzd60.
Import Qzd61 Qzd62 Qzc0c Qzd64.
Import Qzd65.
Import Qzddb Qzddc.
Record table_heap_frame {F}(s t:state 64 F)(hp stop:word 64):Prop:={
table_heap_before:heap_ptr_at s hp;
table_heap_after:heap_ptr_at t stop;
table_heap_aligned:aligned 3 stop;
table_heap_span:w2n hp<=w2n stop<=w2n heap_limit;
table_block_pointer:FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs");
table_transaction_pointer:FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts");
table_memory_domain:memaddrs t=memaddrs s;
table_byte_order:be t=be s;
table_older_words:forall a,w2n a+8<=w2n hp ->memory t a=memory s a
}.
Lemma frame_message_tables {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp stop:
active_message_tables s bs pl rows n bo arr tx log builder msg fence first ->table_heap_frame s t hp stop ->
active_message_tables t bs pl rows n bo arr tx log builder msg fence first.
Proof. intros G [H E A Span B T D By W];exact(message_tables_frame s t bs pl rows n bo arr tx log builder msg fence first hp stop G H E A Span B T D By W). Qed.
Lemma frame_block_tables {F}(s t:state 64 F)bs pl rows n bo arr tx log builder hp stop:
active_block_transaction_tables s bs pl rows n bo arr tx log builder ->table_heap_frame s t hp stop ->
active_block_transaction_tables t bs pl rows n bo arr tx log builder.
Proof. intros G [H E A Span B T D By W];exact(active_table_frame s t bs pl rows n bo arr tx log builder hp stop G H E A Span B T D By (fun a _=>W a)). Qed.
Lemma table_heap_frame_exit {F}(s t u:state 64 F)hp stop:
state_frame u=state_frame t ->table_heap_frame s t hp stop ->table_heap_frame s u hp stop.
Proof.
intros Eq [Ptr Stop Al Span B T Dom Byte Words].
assert(G:globals u=globals t)by exact(f_equal (@globals _ _)Eq).
assert(M:memory u=memory t)by exact(f_equal (@memory _ _)Eq).
assert(D:memaddrs u=memaddrs t)by exact(f_equal (@memaddrs _ _)Eq).
assert(E:be u=be t)by exact(f_equal (@be _ _)Eq).
constructor;unfold heap_ptr_at in *;rewrite ?G,?D,?E;try assumption.
intros a Below;rewrite M;exact(Words a Below).
Qed.
End Qzddd.

Module Qzdde.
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
Definition table_global_keys:=List.map strlit ["heap_ptr";"bs";"ts"].


Example table_helper_keys:forallb(fun k=>forallb(entry_ok k(member_name mark_slot_helpers))(functions guestAst))table_global_keys=true.
Proof. vm_compute;reflexivity. Qed.


Local Opaque dispatcher evaluate guest_table.
End Qzdde.

Module Qzddf.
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
Lemma mark_active_address {F}(s t:state 64 F) bs pl rows n bo arr tx log builder addr:
mapped s ->active_block_transaction_tables s bs pl rows n bo arr tx log builder ->
96<=w2n addr ->w2n addr+20<=w2n bs ->has_word s(strlit "addr")addr ->evaluate(mark_read_call 8 "addr",s)=(None,t) ->
active_block_transaction_tables t bs pl rows n bo arr tx log builder /\
forall b len a,plus_tx_record(withdrawal_block_regions bs pl rows n log bo arr builder tx)tx b len ->contained_word b len a ->memory t a=memory s a.
Proof.
intros M G Low High Addr Run;pose proof G as(hp & old & fresh & H & Al & End & BsFit & TxFit & Bs & Ts & Block & Tx & Unique & Gr & Bounds).
set(row:=Build_record_table 8 20 24 32).
assert(Member:List.In row tx_rows)by(left;reflexivity).
destruct(row_binding_member s tx tx_rows fresh row Tx Member)as(pre & item & post & _ & (Slot & _)).
destruct(returning_mark_read s t 8 "addr" tx (table_address item)addr (proj1 M) Ts Slot Addr Run)
as(en & fin & rv & T & K & V & Entry & Body & Exit).
assert(Ge:active_block_transaction_tables en bs pl rows n bo arr tx log builder)
by(change(active_block_transaction_tables(state_frame en)bs pl rows n bo arr tx log builder);rewrite Entry;exact G).
assert(Se:gas_cell en tx(record_offset row)=Word(table_address item))
by(change(gas_cell(state_frame en)tx(record_offset row)=Word(table_address item));rewrite Entry;exact(proj2 Slot)).
assert(Me:mapped en)by(change(mapped(state_frame en));rewrite Entry;exact M).
assert(Fit:w2n bs+80<=dimword 64)by(pose proof(w2n_lt tx);lia).
destruct(active_tx_set en fin bs pl rows n bo arr tx log builder row (table_address item) addr (n2w 1) rv Ge Member Se Me T K V
ltac:(change(w2n addr+20<=dimword 64);lia) (preblock_query_covered bs pl rows n log bo arr builder tx addr 20 Low High Fit) Body)as(Done & Words).
split;[change(active_block_transaction_tables(state_frame t)bs pl rows n bo arr tx log builder);rewrite Exit;exact Done|].
intros b len a O C;change(memory(state_frame t)a=memory(state_frame s)a);rewrite Exit,<-Entry;exact(Words b len a O C).
Qed.
End Qzddf.

Module Qzde0.
Import Qz8b7.
Import Qzce0 Qzd5e Qz8f2.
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
Lemma returning_ext_target {F}(s t:state 64 F)ret:
code s=guest_table ->evaluate(system_after_new,s)=(Some(panSem.Return ret),t) ->
exists target,has_word s(strlit "target")target.
Proof.
intros C Run;change(evaluate(DecCall(strlit "code")(Comb[One;One])(strlit "ext_code_of")[Var Local(strlit "target")](local_tail system_after_new),s)=(Some(panSem.Return ret),t))in Run.
destruct(returned_bind_state _ _ _ _ _ _ _ _ Run)as(vs & pc & ls & rt & v & z & u & Args & Look & _).
cbn[extra.OPT_MMAP eval]in Args;destruct(FLOOKUP(locals s)(strlit "target"))as[arg|]eqn:Arg;[injection Args as <-|discriminate Args].
assert(Fn:FLOOKUP guest_table(strlit "ext_code_of")=Some([(strlit "addr",One)],(function_body guestFn_ext_code_of,Comb[One;One])))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite C,Fn in Look;destruct(_ && _)%bool eqn:Check;[|discriminate Look].
apply andb_true_iff in Check as(_ & Sh);apply bool_decide_spec in Sh;inversion Sh as[|a a' l l' Shape Nil];subst.
destruct(shaped_one arg(eq_sym Shape))as[target ->];exists target;exact Arg.
Qed.
Import Qzcbf.
Definition after_code_constructor {F}(sys codefin fin:state 64 F)(ret:v 64):Prop:=
exists ready last,reached (function_body guestFn_process_unchecked_system_transaction) sys system_ext_tail ready /\state_frame ready=state_frame codefin /\evaluate(system_ext_tail,ready)=(Some(panSem.Return ret),last) /\state_frame fin=state_frame last /\clock fin=clock last.
Definition system_code_continuation {F}(sys result fin:state 64 F)(target:word 64)(ret:v 64):Prop:=
exists lookup codefin cv,reached (function_body guestFn_process_unchecked_system_transaction) sys (function_body guestFn_get_code) lookup /\
evaluate(function_body guestFn_get_code,lookup)=(Some(panSem.Return cv),codefin) /\has_word lookup(strlit "addr")target /\after_code_constructor sys codefin fin ret /\
forall hp,heap_ptr_at result hp ->w2n hp<=w2n heap_limit ->exists next,heap_ptr_at lookup next /\w2n hp<=w2n next<=w2n heap_limit /\FLOOKUP(globals lookup)(strlit "ts")=FLOOKUP(globals result)(strlit "ts") /\memaddrs lookup=memaddrs result /\be lookup=be result /\(forall a,w2n a+8<=w2n hp ->memory lookup a=memory result a).
Theorem returning_system_first_group input ctxt s0 k sys fin lower bs pl rows n bo arr ret:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start(function_body guestFn_process_unchecked_system_transaction)sys ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->lower<=clock sys ->
evaluate(function_body guestFn_process_unchecked_system_transaction,sys)=(Some(panSem.Return ret),fin) ->
sourceBase<=w2n bs ->FLOOKUP(globals sys)(strlit "bs")=Some(ValWord bs) ->prepared_block_tables sys bs pl rows n bo arr ->
exists mid mark after target tx log builder,evaluate(Qz8c7.fresh_tx_call,sys)=(None,mid) /\
has_word sys(strlit "target")target /\state_frame mark=state_frame mid /\has_word mark(strlit "addr")target /\
evaluate(mark_read_call 8 "addr",mark)=(None,after) /\active_block_transaction_tables after bs pl rows n bo arr tx log builder /\
(forall b len a,plus_tx_record(withdrawal_block_regions bs pl rows n log bo arr builder tx)tx b len ->contained_word b len a ->memory after a=memory mid a) /\
w2n(block_key_address bs)+64<=w2n tx /\96<=w2n target /\w2n target+24<=w2n bs /\reached (function_body guestFn_process_unchecked_system_transaction)sys(after_account_mark(function_body guestFn_get_account_optional))after /\exists result value,evaluate(after_account_mark(function_body guestFn_get_account_optional),after)=(Some(panSem.Return value),result) /\system_code_continuation sys result fin target ret.
Proof.
intros D start At U P Cut Run Base Bs Init;assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M At)as Ms;pose proof(declaration_base _ _ _ D)as Bs0.
change(evaluate(Seq Qz8c7.fresh_tx_call system_after_new,sys)=(Some(panSem.Return ret),fin))in Run.
destruct(returning_sequence Qz8c7.fresh_tx_call _ _ _ _ eq_refl Run)as(mid & Fresh & Tail).
assert(R:reached Qz1e.entry_call start Qz8c7.fresh_tx_call sys)by(eapply reached_child;[exact At|apply seq_left_run]).
destruct(returning_fresh_table_group start sys mid lower bs pl rows n bo arr M Bs0 R U P Cut Fresh Base Bs Init)as(tx & log & builder & Ready).
assert(EndKey:w2n(block_key_address bs)+64<=w2n tx).
{ pose proof Init as(h & lo & b & buf & olds & Ptr & _ & _ & _ & _ & _ & _ & _ & _ & Bounds).
pose proof Ready as(stop & old & new & _ & _ & _ & _ & _ & _ & Ts & _).
destruct(fresh_call_block_frame start sys mid lower M Bs0 R U P Cut Fresh)as(v & H & T & _).
unfold heap_ptr_at in H;rewrite Ptr in H;injection H as <-;rewrite Ts in T;injection T as <-.
apply(proj2(proj2(Bounds (block_key_address bs)64 ltac:(right;right;right;left;left;left;split;reflexivity)))).
}
pose proof(mapped_preserved _ _ _ _ Fresh Ms)as Mm.
destruct(returning_ext_target mid fin ret (proj1 Mm) Tail)as(target & Key).
assert(KeyS:has_word sys(strlit "target")target).
{ destruct(returning_local_call sys mid None _ _ Fresh)as(sub & lk & rk & vk & fk & En & Body & Fr & Names).
unfold has_word in Key|-*;rewrite Names in Key;exact Key. }
destruct(system_target_origin start sys target (proj1 M) At KeyS)as(g & Member & Actual).
destruct(system_static_target start sys g M Bs0 At Member)as(ptr & G & Lo & _);rewrite Actual in G;injection G as <-.
destruct(initialized_system_target_before_block input ctxt s0 k sys target D At KeyS)as(owner & B & Hi);rewrite Bs in B;injection B as <-.
assert(Fn:FLOOKUP(code mid)(strlit "ext_code_of")=Some([(strlit "addr",One)],(function_body guestFn_ext_code_of,Comb[One;One])))by(rewrite(proj1 Mm);vm_compute;reflexivity).
change(evaluate(DecCall(strlit "code")(Comb[One;One])(strlit "ext_code_of")[Var Local(strlit "target")](local_tail system_after_new),mid)=(Some(panSem.Return ret),fin))in Tail.
assert(Mid:reached (function_body guestFn_process_unchecked_system_transaction)sys system_after_new mid)
by(eapply reached_child;[apply reached_root|exact(seq_right_run _ _ _ _ Fresh)]).
destruct(binding_returns_to_frame _ _ _ _ _ _ _ _ _ _ Mid Tail)as(vs & pc & ls & rt & ev & ef & last & Args & Look & SiteEx & Call & Post & Running & Exit).
cbn[extra.OPT_MMAP eval]in Args;rewrite Key in Args;injection Args as <-.
unfold lookup_code in Look;rewrite Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
destruct(ext_return_code_memory _ _ _ _ target ev SiteEx (proj1 Mm) eq_refl Call)as(mark & after & result & value & lookup & codefin & cv & Addr & Frame & Mark & AfterAt & After & Site & Code & CodeKey & Ef & Credit & Slice & Memory & Carry).
assert(Done:after_code_constructor sys codefin fin ret).
{ lazymatch type of Running with evaluate(_,?ready)=_=>exists ready,last end;split;[exact Post|split;[exact Ef|split;[exact Running|split;[exact Exit|]]]].
destruct(returned_bind_state _ _ _ _ _ _ _ _ Tail)as(vs1 & b1 & ls1 & rt1 & val1 & end1 & last1 & A1 & L1 & E1 & T1 & Close).
cbn[extra.OPT_MMAP eval]in A1;rewrite Key in A1;injection A1 as <-.
unfold lookup_code in L1;rewrite Fn in L1;destruct(_ && _)%bool in L1;[injection L1 as <- <- <-|discriminate L1].
rewrite Call in E1;injection E1 as <- <-;change(evaluate(system_ext_tail,set_var(strlit "code")ev(set_locals(locals mid)ef))=(Some(panSem.Return ret),last1))in T1;change(evaluate(system_ext_tail,set_var(strlit "code")ev(set_locals(locals mid)ef))=(Some(panSem.Return ret),last))in Running;rewrite Running in T1;injection T1 as <-;now rewrite Close.
}
assert(Cont:system_code_continuation sys result fin target ret)by(exists lookup,codefin,cv;split;[exact Site|split;[exact Code|split;[exact CodeKey|split;[exact Done|intros hp;exact(Memory hp Mm)]]]]).
assert(Gm:active_block_transaction_tables mark bs pl rows n bo arr tx log builder)by(change(active_block_transaction_tables(state_frame mark)bs pl rows n bo arr tx log builder);rewrite Frame;exact Ready).
assert(Map:mapped mark)by(change(mapped(state_frame mark));rewrite Frame;exact Mm).
destruct(mark_active_address mark after bs pl rows n bo arr tx log builder target Map Gm ltac:(unfold sourceBase in Lo;lia) ltac:(lia) Addr Mark)as(Result & Kept).
exists mid,mark,after,target,tx,log,builder;split;[exact Fresh|split;[exact KeyS|split;[exact Frame|split;[exact Addr|split;[exact Mark|split;[exact Result|]]]]]].
split;[|split;[exact EndKey|split;[unfold sourceBase in Lo;lia|split;[exact Hi|split;[exact AfterAt|exists result,value;auto]]]]].
intros b len a O Cell;rewrite(Kept b len a O Cell);change(memory(state_frame mark)a=memory mid a);rewrite Frame;reflexivity.
Qed.
End Qzde0.

Module Qzde1.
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
Local Opaque guestAst.
Local Transparent guest_table.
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
Import Qzce1 Qzce0.
Theorem returning_system_lookup_group_with_older_words input ctxt s0 k sys fin lower bs pl rows n bo arr ret:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start(function_body guestFn_process_unchecked_system_transaction)sys ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->lower<=clock fin ->
evaluate(function_body guestFn_process_unchecked_system_transaction,sys)=(Some(panSem.Return ret),fin) ->
sourceBase<=w2n bs ->FLOOKUP(globals sys)(strlit "bs")=Some(ValWord bs) ->prepared_block_tables sys bs pl rows n bo arr ->
exists st last rv target tx log builder,reached (function_body guestFn_process_unchecked_system_transaction)sys block_lookup_tail st /\
evaluate(block_lookup_tail,st)=(Some(panSem.Return rv),last) /\lower<=clock last /\
has_word st(strlit "addr")target /\w2n(block_key_address bs)+64<=w2n tx /\96<=w2n target /\w2n target+24<=w2n bs /\active_block_transaction_tables st bs pl rows n bo arr tx log builder /\
(exists owner,heap_ptr_at sys owner /\ (112<=w2n owner ->block_prefix_frame sys st owner)) /\
exists result,state_frame result=state_frame last /\system_code_continuation sys result fin target ret.
Proof.
intros D start At U P Cut Run Base Bs Init;assert(M:mapped start).
{ split;[change(code s0=guest_table);unfold guest_table;exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]. }
destruct(returning_system_first_group input ctxt s0 k sys fin lower bs pl rows n bo arr ret D At U P ltac:(pose proof(evaluate_clock _ _ _ _ Run);lia) Run Base Bs Init)
as(mid & mark & after & target & tx & log & builder & Fresh & Target & Frame & Addr & Mark & Group & _ & KeyEnd & Low & High & AfterAt & result & value & Tail & Cont).
destruct(ProofBatch0048.Qza9f.confined_first_rows start sys mid mark after target M (declaration_base _ _ _ D) At Fresh Frame Addr Mark)
as(owner & hp & src & frontier & Ma & OwnerLo & Span & Span' & Hi & Ts & H & Src & Live & Later).
set(wr:=Build_record_table 16 20 24 32).
destruct(Later wr ltac:(unfold wr;cbn[tx_rows List.tl List.In];tauto) ltac:(reflexivity || (vm_compute;discriminate)))
as(tab & stop & (Field & Fit & ks & ns & ord & half & Lay & Head & Empty & _) & _).
assert(AddrA:has_word after(strlit "addr")target).
{ destruct(returning_local_call mark after None _ _ Mark)as(pc & l & sh & v & m & Ent & Ev & Eq & Names);unfold has_word;rewrite Names;exact Addr. }
destruct(second_mark_reached_lookup _ _ after result owner tab target value AfterAt (proj1 Ma) Ts Field Empty AddrA Tail)
as(second & st & last & rv & SecondAddr & Entry & Second & St & Read & Final).
assert(Ms:mapped second)by(change(mapped(state_frame second));rewrite Entry;exact Ma).
assert(Gs:active_block_transaction_tables second bs pl rows n bo arr tx log builder)
by(change(active_block_transaction_tables(state_frame second)bs pl rows n bo arr tx log builder);rewrite Entry;exact Group).
destruct(mark_active_address second st bs pl rows n bo arr tx log builder target Ms Gs Low ltac:(lia) SecondAddr Second)as(Post & Keep).
assert(AddrS:has_word st(strlit "addr")target).
{ destruct(returning_local_call second st None _ _ Second)as(pc & l & sh & v & m & Ent & Ev & Eq & Names);unfold has_word;rewrite Names;exact SecondAddr. }
pose proof(reached_return_time _ _ _ _ St)as End;rewrite Run,Read in End;cbn[snd]in End.
assert(Enough:lower<=clock last)by lia.

assert(SecondOwner:FLOOKUP(globals second)(strlit "ts")=Some(ValWord owner)).
{ change(FLOOKUP(globals(state_frame second))(strlit "ts")=Some(ValWord owner));now rewrite Entry. }
assert(SecondHeap:heap_ptr_at second hp).
{ change(heap_ptr_at(state_frame second)hp);now rewrite Entry. }
pose proof(two_marks_older_block_words start sys mid mark after second st target lower owner hp M
(declaration_base _ _ _ D) At Fresh Frame Addr Mark Entry SecondAddr Second SecondOwner SecondHeap
U P ltac:(pose proof(evaluate_clock _ _ _ _ Run);lia))as Old.
exists st,last,rv,target,tx,log,builder;split;[exact St|split;[exact Read|split;[exact Enough|]]].
split;[exact AddrS|split;[exact KeyEnd|split;[exact Low|split;[exact High|split;[exact Post|]]]]].
split;[exists owner;exact Old|exists result;exact(conj Final Cont)].
Qed.

Theorem returning_system_lookup_group input ctxt s0 k sys fin lower bs pl rows n bo arr ret:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start(function_body guestFn_process_unchecked_system_transaction)sys ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->lower<=clock fin ->
evaluate(function_body guestFn_process_unchecked_system_transaction,sys)=(Some(panSem.Return ret),fin) ->
sourceBase<=w2n bs ->FLOOKUP(globals sys)(strlit "bs")=Some(ValWord bs) ->prepared_block_tables sys bs pl rows n bo arr ->
exists st last rv target tx log builder,reached (function_body guestFn_process_unchecked_system_transaction)sys block_lookup_tail st /\
evaluate(block_lookup_tail,st)=(Some(panSem.Return rv),last) /\lower<=clock last /\
has_word st(strlit "addr")target /\w2n(block_key_address bs)+64<=w2n tx /\96<=w2n target /\w2n target+24<=w2n bs /\active_block_transaction_tables st bs pl rows n bo arr tx log builder /\exists result,state_frame result=state_frame last /\system_code_continuation sys result fin target ret.
Proof.
intros D start At U P Cut Run Base Bs Init.
destruct(returning_system_lookup_group_with_older_words input ctxt s0 k sys fin lower bs pl rows n bo arr ret
D At U P Cut Run Base Bs Init)as(st & last & rv & target & tx & log & builder &
Site & Read & Enough & Addr & Order & Lo & Hi & Post & _ & Continuation).
exists st,last,rv,target,tx,log,builder;exact(conj Site(conj Read(conj Enough
(conj Addr(conj Order(conj Lo(conj Hi(conj Post Continuation)))))))).
Qed.
End Qzde1.

Module Qzde2.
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
Theorem withdrawal_group_witness_return input ctxt s0 k en last lower bs pl rows n bo arr tx log builder nib rv:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start after_block_read en ->FLOOKUP(globals en)nibble_key=Some(ValWord nib) ->w2n nib+64<=w2n bs ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
active_block_transaction_tables en bs pl rows n bo arr tx log builder ->w2n sponge_frontier<=w2n bs ->
evaluate(after_block_read,en)=(Some(panSem.Return rv),last) ->lower<=clock last ->
active_block_transaction_tables last bs pl rows n bo arr tx log builder.
Proof.
intros D start At Nib Nlo U P G Floor Run Time.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(declaration_base _ _ _ D)as Base;pose proof(path_code _ _ (proj1 M) _ _ At)as C.
pose proof G as(hp & old & fresh & Hp & Al & Hi & BsFit & TxFit & Bs & Ts & Block & Tx & Unique & Gr & Bounds).

assert(Old:forall x,w2n bs<=w2n x ->w2n x+8<=w2n hp ->memory last x=memory en x).
{ intros x L H;apply(witness_word_kept en last x rv C);[|exact Run].
apply(initialized_witness_word input ctxt s0 k en last hp nib x lower rv D At Hp Hi H Nib);try assumption;lia. }
destruct(returning_marked_heap_floor after_block_read en last(w2n hp)rv C eq_refl eq_refl eq_refl(ex_intro _ hp(conj Hp(conj(N.le_refl _)Hi)))Run)as(next & H & Span).
assert(Range:heap_in_range en).
{ exists hp;split;[exact Hp|unfold valid_heap_mark;change(w2n hp<=scratchStart)in Hi;assert(sourceBase<=w2n sponge_frontier)by(vm_compute;discriminate);split;[lia|exact(conj Hi Al)]]. }
destruct(heap_run_post Qz1e.entry_call start 0 (proj1 M) Base(source_release_marks start M Base)(after_block_read,en)At eq_refl _ _ Run Logic.I (N.le_0_l _)Range)as(other & Ptr & _ & _ & Align).
unfold heap_ptr_at in H;rewrite H in Ptr;injection Ptr as <-.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
assert(Gl:withdrawal_global_frame en last).
{ intros g In;pose proof witness_withdrawal_globals as All;rewrite forallb_forall in All;specialize(All g In);apply andb_true_iff in All as(OK & Check);exact(run_keeps_key _ _ OK (_,en) C Check _ _ Run). }
apply(active_table_frame en last bs pl rows n bo arr tx log builder hp next G Hp H Align Span);try assumption;apply Gl;unfold withdrawal_globals;cbn[List.map List.In];tauto.
Qed.
End Qzde2.

Module Qzde3.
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
Import Qzde2.
Theorem active_witness_return input ctxt s0 k sys en last lower bs pl rows n bo arr tx log builder rv:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start(function_body guestFn_process_unchecked_system_transaction)sys ->
reached (function_body guestFn_process_unchecked_system_transaction)sys after_block_read en ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
active_block_transaction_tables en bs pl rows n bo arr tx log builder ->w2n sponge_frontier<=w2n bs ->
evaluate(after_block_read,en)=(Some(panSem.Return rv),last) ->lower<=clock last ->
active_block_transaction_tables last bs pl rows n bo arr tx log builder.
Proof.
intros D start Sys Site U P G Floor Run Time.
pose proof G as(hp & old & fresh & _ & _ & _ & _ & _ & Bs & _).
destruct(initialized_system_nibble_order input ctxt s0 k sys after_block_read en D Sys Site)as(owner & nib & B & Nib & Nlo).
rewrite Bs in B;injection B as <-.
exact(withdrawal_group_witness_return input ctxt s0 k en last lower bs pl rows n bo arr tx log builder nib rv
D (reached_trans _ _ _ _ _ _ Sys Site) Nib Nlo U P G Floor Run Time).
Qed.
End Qzde3.

Module Qzde4.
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
Import Qz8d5.
Lemma mark_active_block_read {F}(s t:state 64 F) bs pl rows n bo arr tx log builder addr ret:
mapped s ->active_block_transaction_tables s bs pl rows n bo arr tx log builder ->
96<=w2n addr ->w2n addr+20<=w2n bs ->has_word s(strlit "addr")addr ->evaluate(function_body guestFn_record_pre_state_read,s)=(Some(panSem.Return ret),t) ->
active_block_transaction_tables t bs pl rows n bo arr tx log builder /\
forall b len a,plus_tx_record(withdrawal_block_regions bs pl rows n log bo arr builder tx)tx b len ->contained_word b len a ->memory t a=memory s a.
Proof.
intros M G Low High Addr Run;pose proof G as(hp & old & fresh & H & Al & End & BsFit & TxFit & Bs & Ts & Block & Tx & Unique & Gr & Bounds).
set(row:=account_index_table).
assert(Member:List.In row(block_rows++[account_index_table]))by(apply in_or_app;right;left;reflexivity).
destruct(row_binding_member s bs _ old row Block Member)as(pre & item & post & _ & (Slot & _)).
destruct(returning_block_mark s t bs (table_address item) ret (proj1 M) Bs Slot Run)
as(en & fin & rv & key & Entry & Exit & Input & T & K & V & Body).
unfold has_word in Input,Addr;rewrite Addr in Input;injection Input as <-.
assert(Ge:active_block_transaction_tables en bs pl rows n bo arr tx log builder)
by(change(active_block_transaction_tables(state_frame en)bs pl rows n bo arr tx log builder);rewrite Entry;exact G).
assert(Se:gas_cell en bs(record_offset row)=Word(table_address item))
by(change(gas_cell(state_frame en)bs(record_offset row)=Word(table_address item));rewrite Entry;exact(proj2 Slot)).
assert(Me:mapped en)by(change(mapped(state_frame en));rewrite Entry;exact M).
assert(Fit:w2n bs+80<=dimword 64)by(pose proof(w2n_lt tx);lia).
destruct(active_record_set en fin bs pl rows n bo arr tx log builder true row (table_address item) addr (n2w 1) rv Ge Member Se Me T K V
ltac:(change(w2n addr+20<=dimword 64);lia) (preblock_query_covered bs pl rows n log bo arr builder tx addr 20 Low High Fit) Body)as(Done & Words).
split;[change(active_block_transaction_tables(state_frame t)bs pl rows n bo arr tx log builder);rewrite Exit;exact Done|].
intros b len a O C;change(memory(state_frame t)a=memory(state_frame s)a);rewrite Exit,<-Entry;exact(Words b len a O C).
Qed.
End Qzde4.

Module Qzde5.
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
Theorem active_block_lookup_return input ctxt s0 k sys st last lower bs pl rows n bo arr tx log builder target rv:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start(function_body guestFn_process_unchecked_system_transaction)sys ->
reached (function_body guestFn_process_unchecked_system_transaction)sys block_lookup_tail st ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
active_block_transaction_tables st bs pl rows n bo arr tx log builder ->w2n sponge_frontier<=w2n bs ->
has_word st(strlit "addr")target ->96<=w2n target ->w2n target+20<=w2n bs ->
evaluate(block_lookup_tail,st)=(Some(panSem.Return rv),last) ->lower<=clock(snd(evaluate(function_body guestFn_process_unchecked_system_transaction,sys))) ->
active_block_transaction_tables last bs pl rows n bo arr tx log builder.
Proof.
intros D start Sys Site U P G Floor Addr Low High Run Time.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys Site))as Ms.
destruct(block_lookup_frame_reached_read _ _ st last target rv Site (proj1 Ms) Addr Run)as[Eq|(en & fin & before & done_ & v & AtMark & Entry & Key & Mark & Next & _ & AtW & Read & Exit)].
- change(active_block_transaction_tables(state_frame last)bs pl rows n bo arr tx log builder);rewrite Eq;exact G.
- assert(MarkG:active_block_transaction_tables en bs pl rows n bo arr tx log builder)by(change(active_block_transaction_tables(state_frame en)bs pl rows n bo arr tx log builder);rewrite Entry;exact G).
assert(Me:mapped en)by(change(mapped(state_frame en));rewrite Entry;exact Ms).
destruct(mark_active_block_read en fin bs pl rows n bo arr tx log builder target v Me MarkG Low High Key Mark)as(Fin & Kept).
assert(Gw:active_block_transaction_tables before bs pl rows n bo arr tx log builder)by(change(active_block_transaction_tables(state_frame before)bs pl rows n bo arr tx log builder);rewrite Next;exact Fin).
pose proof(reached_return_time _ _ _ _ AtW)as End;rewrite Read in End;cbn[snd]in End.
pose proof(active_witness_return input ctxt s0 k sys before done_ lower bs pl rows n bo arr tx log builder rv D Sys AtW U P Gw Floor Read ltac:(lia))as Gt.
change(active_block_transaction_tables(state_frame last)bs pl rows n bo arr tx log builder);rewrite Exit;exact Gt.
Qed.
End Qzde5.

Module Qzde6.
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
Import Qz3a4 Qz3a5 Qz35c Qz2b5.
Import Qz3a6 Qz3a9 Qz93.
Import Qz3e9 Qz3e8 Qz3ea Qz3eb Qze0 Qz30f Qz309 Qz63.
Import Qz3ec Qz443 Qz446 Qz447.
Import Qz448 Qz449 Qz411 Qz440.
Import Qz318 Qz44a Qz44f Qz44e Qz41a Qz44d Qz44b Qz1e Qz453 Qz23 Qz450.
Import Qz2db Qz2f0 Qz2f1.
Import Qz332 Qz31e Qz31b Qz2f2 Qz319.
Import Qz455 Qz454 Qz5f9 Qz382.
Import Qz5 Qz81 Qz17a Qze1 Qz17b ProtectedGlobal.
Import string.
Open Scope N_scope.


Import Qz17c Qz2f2.
Import Parameters.
Import Qz319 Qz31a Qz31b Qz31c Qz31d.
Import Qz31e Qz2db Qz2f0 Qz2f1 Qz318.
Import Qze3 Qz159 Qz4f Qz601 Qz602 Qz607 Qz5be Qz606 Qz5bc.
Import alignment.
Import Qz608 Qz44f Qz44e Qz453 Qz41a.
Import Qz609 Qz621 Qz623 Qz32b Qz32a Qz67.
Import panLang.
Definition code_lookup_entry(p:prog 64):=match p with DecCall _ _ f [Var Local h;Var Global g;_] _=>
bool_decide(f=strlit "memeq")&&bool_decide(h=strlit "code_hash")&&bool_decide(g=strlit "empty_code_hash")|_=>false end.
Example code_lookup_observer:forallb(excluded_entry code_lookup_entry writer_family)(functions guestAst)=true /\
forallb(excluded_entry code_lookup_entry init_only)(functions guestAst)=true.
Proof. vm_compute;split;reflexivity. Qed.
Theorem reached_code_heap_alignment {F}(start s:state 64 F)hp:
mapped start ->base_addr start=n2w sourceBase ->reached Qz1e.entry_call start(function_body guestFn_get_code)s ->
heap_ptr_at s hp ->aligned 3 hp.
Proof.
intros M Base At H;destruct(source_selected_heap code_lookup_entry (proj1 code_lookup_observer)(proj2 code_lookup_observer)
eq_refl eq_refl eq_refl start s (function_body guestFn_get_code) M Base eq_refl At)as(p & Ptr & _ & _ & Al).
unfold heap_ptr_at in H;rewrite H in Ptr;injection Ptr as <-;exact Al.
Qed.
End Qzde6.

Module Qzde7.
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
Import Qzde0 Qza9f Qzcda Qz8d7 Qz8cb.
Import Qzde1 Qzde5 Qzddb Qzde6.
Theorem returning_system_code_group input ctxt s0 k sys fin lower bs pl rows n bo arr ret:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start(function_body guestFn_process_unchecked_system_transaction)sys ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->lower<=clock fin ->
evaluate(function_body guestFn_process_unchecked_system_transaction,sys)=(Some(panSem.Return ret),fin) ->
sourceBase<=w2n bs ->FLOOKUP(globals sys)(strlit "bs")=Some(ValWord bs) ->prepared_block_tables sys bs pl rows n bo arr ->
w2n sponge_frontier<=w2n bs ->
exists lookup codefin cv target tx log builder,reached (function_body guestFn_process_unchecked_system_transaction)sys (function_body guestFn_get_code)lookup /\
evaluate(function_body guestFn_get_code,lookup)=(Some(panSem.Return cv),codefin) /\has_word lookup(strlit "addr")target /\
w2n(block_key_address bs)+64<=w2n tx /\96<=w2n target /\w2n target+24<=w2n bs /\active_block_transaction_tables lookup bs pl rows n bo arr tx log builder /\after_code_constructor sys codefin fin ret.
Proof.
intros D start At U P Cut Run Base Bs Init Floor.
destruct(returning_system_lookup_group input ctxt s0 k sys fin lower bs pl rows n bo arr ret D At U P Cut Run Base Bs Init)
as(st & last & rv & target & tx & log & builder & Site & Read & Enough & Addr & KeyEnd & Low & High & G & result & Final & lookup & codefin & cv & CodeAt & Code & Key & Done & Memory).
assert(End:lower<=clock(snd(evaluate(function_body guestFn_process_unchecked_system_transaction,sys))))by(rewrite Run;exact Cut).
pose proof(active_block_lookup_return input ctxt s0 k sys st last lower bs pl rows n bo arr tx log builder target rv D At Site U P G Floor Addr Low ltac:(lia) Read End)as After.
assert(Gr:active_block_transaction_tables result bs pl rows n bo arr tx log builder)
by(change(active_block_transaction_tables(state_frame result)bs pl rows n bo arr tx log builder);rewrite Final;exact After).
pose proof Gr as(hp & old & fresh & Ptr & Al & Hi & Fit & TFit & B & _).
destruct(Memory hp Ptr Hi)as(next & Hn & Span & Ts & Dom & Byte & Keep).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
assert(Aln:aligned 3 next)by(exact(reached_code_heap_alignment start lookup next M (declaration_base _ _ _ D) (reached_trans _ _ _ _ _ _ At CodeAt) Hn)).
assert(Bn:FLOOKUP(globals lookup)(strlit "bs")=FLOOKUP(globals result)(strlit "bs")).
{ rewrite B,<-Bs;exact(proj2(reached_keeps_key _ _ (proj1 Qz8eb.block_pointer_after_init) (function_body guestFn_process_unchecked_system_transaction) sys _ lookup (proj1(path_mapped _ _ _ _ M At)) eq_refl CodeAt)). }
exists lookup,codefin,cv,target,tx,log,builder;split;[exact CodeAt|split;[exact Code|split;[exact Key|split;[exact KeyEnd|split;[exact Low|split;[exact High|]]]]]].
split;[|exact Done].
apply(active_table_frame result lookup bs pl rows n bo arr tx log builder hp next);try assumption.
intros a _ Bound;exact(Keep a Bound).
Qed.
End Qzde7.

Module Qzde8.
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
Import Qzf0 Qz97b Qz1c6 Qz8cc Qz3b7.
Fixpoint returning_tail_at(ds:list lexical_edge)(p:prog 64):option(prog 64):=match ds with
|[]=>Some p
|d::more=>match d,p with
|seq_second,Seq a q=>if falls_through a then returning_tail_at more q else None
|binding_tail,DecCall _ _ _ _ q=>returning_tail_at more q
|_,_=>None end end.
Lemma follow_returning_tail {F} ds p goal(s t:state 64 F) ret:
returning_tail_at ds p=Some goal ->evaluate(p,s)=(Some(panSem.Return ret),t) ->
exists en last,follows_route ds p s goal en /\evaluate(goal,en)=(Some(panSem.Return ret),last) /\state_frame t=state_frame last /\clock t=clock last.
Proof.
revert p s t;induction ds as[|d ds IH];intros p s t Path Run.
- injection Path as <-;exists s,t;repeat split;auto.
- destruct d,p;cbn[returning_tail_at]in Path;try discriminate Path.
+ lazymatch type of Path with context[falls_through ?q]=>destruct(falls_through q)eqn:Fall;[|discriminate Path] end.
destruct(returning_sequence _ _ _ _ _ Fall Run)as(mid & Pre & Tail).
destruct(IH _ _ _ Path Tail)as(en & last & Route & E & Frame & Time).
exists en,last;split;[do 2 eexists;split;[reflexivity|split;[apply seq_right_run;exact Pre|exact Route]]|auto].
+ destruct(returning_binding_route _ _ _ _ _ _ _ _ Run)as(mid & done_ & Edge & Tail & ->).
destruct(IH _ _ _ Path Tail)as(en & last & Route & E & Frame & Time).
exists en,last;split;[do 2 eexists;split;[reflexivity|exact(conj Edge Route)]|exact(conj E(conj Frame Time))].
Qed.
Example returning_system_constructor_path:returning_tail_at path_after_ext system_ext_tail=Some system_route.
Proof. reflexivity. Qed.
End Qzde8.

Module Qzde9.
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
Import Qzf0 Qz97b Qz1c6 Qz8cc Qz3b7.
Import Qz2b5.
Fixpoint tail_key_check key depth(ds:list lexical_edge)(p:prog 64):bool:=match ds with
|[]=>true |d::rest=>match d,p with
|seq_second,Seq a q=>call_global_check key(preserves_key key depth)a && tail_key_check key depth rest q
|declaration_tail,Dec _ _ _ q=>true && tail_key_check key depth rest q
|binding_tail,DecCall _ _ f _ q=>preserves_key key depth f && tail_key_check key depth rest q
|_,_=>false end end.
Lemma tail_key_check_sound {F} key depth ds p(s:state 64 F) goal t:
code s=guest_table ->tail_key_check key depth ds p=true ->follows_route ds p s goal t ->
FLOOKUP(globals t)key=FLOOKUP(globals s)key.
Proof.
revert p s;induction ds as[|d ds IH];intros p s C Check Route;[destruct Route as[_ <-];reflexivity|].
destruct Route as(b & u & Below & Edge & Tail).
destruct d,p;cbn[tail_key_check]in Check;try discriminate Check;injection Below as <-;
apply Bool.andb_true_iff in Check as[First More];rewrite(IH _ u (child_code _ _ _ _ C Edge) More Tail).
- inversion Edge;subst;try reflexivity.
eapply(full_globals_sound key _ (preserves_key_sound key depth));eassumption.
- inversion Edge;reflexivity.
- inversion Edge;subst;try reflexivity.
lazymatch goal with En:Qz81.entry_call s ?f _ ?body ?ls ?rt, R:evaluate(?body,_)=(Some(panSem.Return _),?z) |- _=>
destruct En as(vs & _ & Look & _);rewrite C in Look;
exact(preserves_key_sound key depth f First vs body ls rt Look (set_locals ls(dec_clock s)) z _ C R) end.
Qed.
Example system_constructor_keys:tail_key_check(strlit "bs") 6 path_after_ext system_ext_tail=true /\
tail_key_check(strlit "ts") 6 path_after_ext system_ext_tail=true.
Proof. vm_compute;split;reflexivity. Qed.
End Qzde9.

Module Qzdea.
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
Import Qz8dd Qz895.
Import Qzaa1.

Import Qz8cf Qz8ce Qz4f9 Qz4a6 Qz173.

Import Qzaca Qzac9 Qzacb Qz785.
Import Qz3ab Qz5ba.
Import Qzad0 Qz4a0 Qz4d.
Import Qzad1 Qzccc Qz6ad Qzab8 Qz770 Qzbfd Qzcbb.
Local Abbreviation sysbody:=(function_body guestFn_process_unchecked_system_transaction).
Local Definition ctor (env:bool):=if env then function_body guestFn_te_new else function_body guestFn_msg_new.
Lemma constructor_memory_prefix {F} env (s t:state 64 F) hp ret:
code s=guest_table ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->
evaluate(ctor env,s)=(Some(panSem.Return ret),t) ->
forall a,w2n a+8<=w2n hp ->memory t a=memory s a.
Proof.
intros C Hp Hi Run.
destruct env.
- destruct(new_environment_heap_prefix s t ret C Run)as(base & Hb & _ & Keep).
unfold heap_ptr_at in Hb,Hp;rewrite Hp in Hb;injection Hb as <-;apply Keep;change(w2n hp+200<=18446744073709551616);change(w2n hp<=2952790016)in Hi;lia.
- destruct(new_message_heap_prefix s t ret C Run)as(base & Hb & _ & Keep).
unfold heap_ptr_at in Hb,Hp;rewrite Hp in Hb;injection Hb as <-;apply Keep;change(w2n hp+176<=18446744073709551616);change(w2n hp<=2952790016)in Hi;lia.
Qed.
Lemma message_memory_through_fields {F}(sys ready wrapper:state 64 F) hp:
mapped ready ->heap_ptr_at ready hp ->w2n hp<=w2n heap_limit ->
reached sysbody sys system_constructor ready ->follows_route system_to_message system_constructor ready system_route wrapper ->
exists warm,reached sysbody sys system_address_table_binding warm /\
follows_route after_message_fields system_address_table_binding warm system_route wrapper /\
(exists msg,has_word warm(strlit "m")msg /\w2n hp<=w2n msg /\w2n msg<=w2n heap_limit /\allocated_through(w2n msg)(globals warm)) /\
forall a,w2n a+8<=w2n hp ->memory warm a=memory ready a.
Proof.
intros M Hp Hi At Path.
change(follows_route(binding_tail::Qzac9.system_field_steps)system_constructor ready system_route wrapper)in Path.
destruct Path as(q & en & [= <-] & Edge & Rest);pose proof(reached_child _ _ _ _ _ _ At Edge)as Entry.
destruct(installed_binding_edge _ _ _ _ _ _ _ _ ready en system_constructor_route (proj1 M) Edge)as(pc & ls & rt & ret & z & (vs & Args & Look & _) & Run & ->).
assert(Fn:FLOOKUP guest_table(strlit "msg_new")=Some([],(function_body guestFn_msg_new,One)))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ (proj1 M) Fn Look)as ->.
lazymatch type of Run with evaluate(_,?s)=_=>pose proof(message_allocation_fits s z hp ret (proj1 M) Hp Hi Run)as FitMsg;destruct(new_ordinary_message s z ret (proj1 M) Run)as(base & Old & -> & EndHp & _)end.
change(heap_ptr_at ready base)in Old;unfold heap_ptr_at in Old;rewrite Hp in Old;injection Old as <-.
lazymatch type of Rest with follows_route _ _ ?st _ _=>set(en:=st)in * end.
assert(K:has_word en(strlit "m")hp)by(unfold en,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Me:mapped en)by(exact(mapped_preserved _ _ _ _ Run M)).
destruct(record_store_prefix_sound _ _ _ _ _ system_message_store_check en wrapper hp after_message_fields system_route Me K ltac:(change(w2n hp+176<=18446744073709551616);change(w2n hp<=2952790016)in Hi;lia) Rest)
as(warm & Site & Tail & Loc & Glob & _ & Keep).
exists warm;split;[exact(reached_trans _ _ _ _ _ _ Entry Site)|split;[exact Tail|split]].
{ exists hp;split;[unfold has_word;rewrite Loc;exact K|split;[lia|split;[exact Hi|]]].
rewrite Glob;change(allocated_through(w2n hp)(globals z)).
exists(heap_next hp(n2w 176));split;[exact EndHp|change(w2n hp+176<=w2n(heap_next hp(n2w 176))<=w2n heap_limit)in FitMsg;lia]. }
intros a Fit;rewrite Keep by lia;exact(constructor_memory_prefix false (set_locals ls(dec_clock ready)) z hp _ (proj1 M) Hp Hi Run a Fit).
Qed.

Lemma environment_memory_to_address_table {F}(sys ready wrapper:state 64 F) hp:
mapped ready ->heap_ptr_at ready hp ->w2n hp<=w2n heap_limit ->
reached sysbody sys system_ext_tail ready ->follows_route path_after_ext system_ext_tail ready system_route wrapper ->
exists warm,reached sysbody sys system_address_table_binding warm /\
follows_route after_message_fields system_address_table_binding warm system_route wrapper /\
(exists msg,has_word warm(strlit "m")msg /\w2n hp<=w2n msg /\w2n msg<=w2n heap_limit /\allocated_through(w2n msg)(globals warm)) /\
forall a,w2n a+8<=w2n hp ->memory warm a=memory ready a.
Proof.
intros M Hp Hi At Path;change(follows_route(binding_tail::after_environment_route)system_environment_bind ready system_route wrapper)in Path.
destruct Path as(q & env & [= <-] & Edge & Rest);pose proof(reached_child _ _ _ _ _ _ At Edge)as Entry.
destruct(installed_binding_edge _ _ _ _ _ _ _ _ ready env environment_route_to_output (proj1 M) Edge)as(pc & ls & rt & ret & z & (vs & Args & Look & _) & Run & ->).
assert(Fn:FLOOKUP guest_table(strlit "te_new")=Some([],(function_body guestFn_te_new,One)))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ (proj1 M) Fn Look)as ->.
lazymatch type of Run with evaluate(_,?s)=_=>destruct(new_transaction_environment s z ret (proj1 M) Run)as(base & Old & -> & Next & _);
pose proof(environment_allocation_fits s z hp _ (proj1 M) Hp Hi Run)as Bounds end.
change(heap_ptr_at ready base)in Old;unfold heap_ptr_at in Old;rewrite Hp in Old;injection Old as <-.
lazymatch type of Rest with follows_route _ _ ?st _ _=>set(en:=st)in * end.
assert(K:has_word en(strlit "te")hp)by(unfold en,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Me:mapped en)by(exact(mapped_preserved _ _ _ _ Run M)).
destruct(record_store_prefix_sound _ _ _ _ _ system_environment_store_check en wrapper hp system_to_message system_route Me K ltac:(change(w2n hp+200<=18446744073709551616);change(w2n hp<=2952790016)in Hi;lia) Rest)
as(msg & Site & Tail & _ & Globals & _ & Keep).
assert(Heap:heap_ptr_at msg(heap_next hp(n2w 200)))by(unfold heap_ptr_at;rewrite Globals;exact Next).
destruct(message_memory_through_fields sys msg wrapper _ (path_mapped _ _ _ _ Me Site) Heap (proj2 Bounds) (reached_trans _ _ _ _ _ _ Entry Site) Tail)
as(warm & WarmAt & Final & (m & Msg & Gap & HiMsg & Credit) & FinalKeep).
exists warm;split;[exact WarmAt|split;[exact Final|split]].
{ exists m;split;[exact Msg|split;[lia|auto]]. }
intros a Fit;rewrite FinalKeep by lia;rewrite Keep by lia;exact(constructor_memory_prefix true (set_locals ls(dec_clock ready)) z hp _ (proj1 M) Hp Hi Run a Fit).
Qed.
End Qzdea.

Module Qzdeb.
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
Import Qz3ba Qz3b8 Qz8d8 Qz8d6.
Import Qz8dd Qz895.
Import Qzaa1.

Import Qzab8 Qz8cf Qz8ce Qz4f9 Qz4a6 Qz173.

Import Qzaca Qzac9 Qzacb Qz785 Qz770.

Import Qz631 Qz4f8 Qz3ab Qz7ce Qz170 Qz17c Qzab7 Qz50 Qzacd Qzace Qz42 Qz32b.
Import Qz61c Qz5ba.
Import Qzad1 Qz51.
Import Qzccd Qzccc Qzbfd Qzcbb.
Import Qzdea.
Section MemoryWarm.
Context {F:Type}(msg limit:word 64)(orig:state 64 F).
Hypothesis Fits:w2n msg+176<=dimword 64.
Hypothesis Cut:w2n limit<=w2n msg.
Definition warm_inputs(s:state 64 F):=mapped s /\has_word s(strlit "m")msg /\allocated_through(w2n msg)(globals s) /\(forall a,w2n a+8<=w2n limit ->memory s a=memory orig a).
Definition warm_route_frame ds p:=forall(s last:state 64 F),warm_inputs s ->follows_route ds p s system_route last ->warm_inputs last.
Lemma warm_frame_store ds p addr e off:fixed_offset(strlit "m")addr=Some off ->off<176 ->p<>Store addr e ->
warm_route_frame ds p ->warm_route_frame(seq_second::ds)(Seq(Store addr e)p).
Proof.
intros A O Ne More s last (M & Msg & Hp & R)(q & u & [= <-] & Edge & Tail);inversion Edge;subst;[congruence|].
lazymatch goal with E:evaluate(Store _ _,s)=(None,u) |- _=>
pose proof(store_keeps_bindings _ _ _ _ E)as(L & G);destruct(evaluate_invariants _ _ _ _ E)as(D & _ & Byte & _);
apply(More u last);[|exact Tail];split;[exact(mapped_preserved _ _ _ _ E M)|split;[unfold has_word;rewrite L;exact Msg|split;[rewrite G;exact Hp|]]];
intros a Below;rewrite <-(R a Below);exact(proj1(record_store _ _ _ _ _ A O F s u None msg a M Msg Fits ltac:(lia) E)) end.
Qed.
Lemma warm_frame_binding ds bind sh args tail:bind<>strlit "m" ->
unique_route(binding_tail::ds)system_route_mark(DecCall bind sh(strlit "htab_new")args tail)system_route ->
warm_route_frame ds tail ->warm_route_frame(binding_tail::ds)(DecCall bind sh(strlit "htab_new")args tail).
Proof.
intros Ne Unique More s last (M & Msg & Hp & R)(q & u & [= <-] & Edge & Tail).
destruct(installed_binding_edge _ _ _ _ _ _ _ _ s u Unique (proj1 M) Edge)as(pc & ls & rt & ret & z & (vs & Args & Look & _) & Run & ->).
assert(Fn:FLOOKUP guest_table(strlit "htab_new")=Some([(strlit "key_len",One);(strlit "cap",One)],(function_body guestFn_htab_new,One)))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ (proj1 M) Fn Look)as ->.
apply(More (set_var bind ret(set_locals(locals s)z)) last);[|exact Tail];split;[exact(mapped_preserved _ _ _ _ Run M)|split].
- unfold has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);[congruence|exact Msg].
- rewrite(proj1 M)in Look;split.
+ eapply(table_run_floor (set_locals ls(dec_clock s)) z (function_body guestFn_htab_new) (Some(panSem.Return ret)) _ ltac:(vm_compute;reflexivity) M Hp Run);eauto.
+ destruct Hp as(hp & P & Floor & Hi);destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & Byte & _).
intros a Below;rewrite <-(R a Below);exact(fresh_table_keeps_cell (set_locals ls(dec_clock s)) z hp _ a M P Hi ltac:(lia) Run).
Qed.
Lemma warm_to_wrapper:warm_route_frame after_message_fields system_address_table_binding.
Proof.
change(warm_route_frame [binding_tail;seq_second;binding_tail;seq_second;seq_second]
(DecCall(strlit "aa")One(strlit "htab_new")(constructor_operands 20 4)
(Seq(Store(increment(strlit "m")(n2w 152))(Var Local(strlit "aa")))
(DecCall(strlit "ak")One(strlit "htab_new")(constructor_operands 52 4)
(Seq(Store(increment(strlit "m")(n2w 160))(Var Local(strlit "ak")))(Seq Skip system_route)))))).
repeat first[apply warm_frame_binding;[discriminate|vm_compute;repeat split;reflexivity|]|eapply warm_frame_store;[reflexivity|vm_compute;reflexivity|discriminate|]].
intros s last Row (q & u & [= <-] & Edge & _ & <-);inversion Edge;subst;try discriminate.
match goal with E:evaluate(Skip,_)=(None,_) |- _=>rewrite evaluate_eqn in E;injection E as <-;exact Row end.
Qed.
End MemoryWarm.

Theorem environment_memory_at_wrapper {F}(sys ready wrapper:state 64 F) hp:
mapped sys ->mapped ready ->heap_ptr_at ready hp ->w2n hp<=w2n heap_limit ->
reached (function_body guestFn_process_unchecked_system_transaction) sys system_ext_tail ready ->
follows_route path_after_ext system_ext_tail ready system_route wrapper ->
exists msg,has_word wrapper(strlit "m")msg /\w2n hp<=w2n msg /\allocated_through(w2n msg)(globals wrapper) /\(forall a,w2n a+8<=w2n hp ->memory wrapper a=memory ready a).
Proof.
intros Msys M Hp Hi At Path.
destruct(environment_memory_to_address_table sys ready wrapper hp M Hp Hi At Path)as(warm & Warm & Tail & (msg & Msg & Low & Limit & Credit) & Keep).
assert(W:warm_inputs msg hp ready warm)by(exact(conj(path_mapped _ _ _ _ Msys Warm)(conj Msg(conj Credit Keep)))).
destruct(warm_to_wrapper msg hp ready ltac:(change(w2n msg+176<=18446744073709551616);change(w2n msg<=2952790016)in Limit;lia) ltac:(lia) warm wrapper W Tail)as(_ & Name & Floor & End).
exists msg;auto.
Qed.
End Qzdeb.

Module Qzdec.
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
Import Qz3a4 Qz3a5 Qz35c Qz2b5.
Import Qz3a6 Qz3a9 Qz93.
Import Qz3e9 Qz3e8 Qz3ea Qz3eb Qze0 Qz30f Qz309 Qz63.
Import Qz3ec Qz443 Qz446 Qz447.
Import Qz448 Qz449 Qz411 Qz440.
Import Qz318 Qz44a Qz44f Qz44e Qz41a Qz44d Qz44b Qz1e Qz453 Qz23 Qz450.
Import Qz2db Qz2f0 Qz2f1.
Import Qz332 Qz31e Qz31b Qz2f2 Qz319.
Import Qz455 Qz454 Qz5f9 Qz382.
Import Qz5 Qz81 Qz17a Qze1 Qz17b ProtectedGlobal.
Import string.
Open Scope N_scope.


Import Qz17c Qz2f2.
Import Parameters.
Import Qz319 Qz31a Qz31b Qz31c Qz31d.
Import Qz31e Qz2db Qz2f0 Qz2f1 Qz318.
Import Qze3 Qz159 Qz4f Qz601 Qz602 Qz607 Qz5be Qz606 Qz5bc.
Import alignment.
Import Qz608 Qz44f Qz44e Qz453 Qz41a.
Import Qz609 Qz621 Qz623 Qz32b Qz32a Qz67.
Import panLang.
Import Qz4a6 Qz3b7.
Example system_wrapper_heap_observer:forallb(excluded_entry system_route_mark writer_family)(functions guestAst)=true /\
forallb(excluded_entry system_route_mark init_only)(functions guestAst)=true.
Proof. vm_compute;split;reflexivity. Qed.
Theorem system_wrapper_heap_alignment {F}(start s:state 64 F)hp:
mapped start ->base_addr start=n2w sourceBase ->reached Qz1e.entry_call start system_route s ->heap_ptr_at s hp ->aligned 3 hp.
Proof.
intros M Base At H;destruct(source_selected_heap system_route_mark (proj1 system_wrapper_heap_observer)(proj2 system_wrapper_heap_observer)
eq_refl eq_refl eq_refl start s system_route M Base eq_refl At)as(p & Ptr & _ & _ & Al).
unfold heap_ptr_at in H;rewrite H in Ptr;injection Ptr as <-;exact Al.
Qed.
End Qzdec.

Module Qzded.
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
Import Qz4a1 Qzf5 Qzd0.
Import Qz51 Qz159 Qz3bb Qz3bc Qz4d Qz50 Qza1 Qz4f.
Local Opaque evaluate guest_table.
Import Qzaa1 Qz8dd Qz8de Qz66f Qz675 Qz5ae Qz64a Qz50e Qz184 Qz676 Qz770 Qz6a5 Qz5b0 Qz189 Qz17c Qz4a Qz5ad Qz693 Qz1.
Theorem new_environment_heap_prefix {F}(s t:state 64 F) ret:code s=guest_table ->
evaluate(function_body guestFn_te_new,s)=(Some(panSem.Return ret),t) ->
exists m,heap_ptr_at s m /\ret=ValWord m /\
(w2n m+200<=dimword 64 ->forall cell,w2n cell+8<=w2n m ->memory t cell=memory s cell).
Proof.
intros C E;destruct(returned_bind_state _ _ _ _ _ _ _ _ E) as(vs & pc & ls & rt & val & u & last & A & L & B & Body & ->).
injection A as <-;unfold lookup_code in L;rewrite C,alloc_lookup_fields in L;destruct(_ && _)%bool in L;[injection L as BP LS RT;subst pc ls rt|discriminate].
lazymatch type of B with evaluate(_,?st)=_=>destruct(heap_alloc_return st u (n2w 200) val C eq_refl B) as(m & Hp & Space & Lim & -> & Mem & G) end.
lazymatch type of Body with evaluate(_,?st)=_=>set(entry:=st) in Body end.
assert(M:has_word entry(strlit "te")m) by(unfold entry,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(call_then_return _ _ _ _ _ _ Body) as(args & p & ls2 & rt2 & val & z & A & L2 & Clear & End).
cbn [extra.OPT_MMAP eval] in A;rewrite M in A;injection A as <-.
pose proof(returned_expression _ _ _ _ End) as V;change(FLOOKUP(locals entry)(strlit "te")=Some ret) in V;rewrite M in V;injection V as <-.
apply return_local_state in End;subst last;exists m;split;[exact Hp|split;[reflexivity|]].
assert(Ce:code entry=guest_table) by exact(eq_trans(evaluate_code_invariant _ _ _ _ B) C).
unfold lookup_code in L2;rewrite Ce,memzero_lookup_region in L2;destruct(_ && _)%bool in L2;[injection L2 as BP LS RT;subst p ls2 rt2|discriminate L2].
intros Room cell Low;lazymatch type of Clear with evaluate(_,?st)=_=>pose proof(cleared_range st z m 200 _ eq_refl eq_refl ltac:(reflexivity) Room Clear) as Keep end.
change(memory z cell=memory s cell);rewrite Keep by(left;exact Low);change(memory u cell=memory s cell);rewrite Mem;reflexivity.
Qed.

Import Qzab7.
Local Definition ctor (env:bool):=(if env then function_body guestFn_te_new else function_body guestFn_msg_new).
End Qzded.

Module Qzdee.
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
Import Qz54b.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz159 Qz154 Qz4a Qz4f Qz50 Qz51 Qz4d Qz8f Qz8c Qz40 Qz5 Qz3 Qz156 Qz152 Qz68 Qz150 Qz1c Qzde Qz16a Qz86 Qz9d.
Import Qz155 Qz9e Qz169 Qz16b Qz16c.
Import Qz16d.
Import Qz17e Qz183.
Import Qz14e Qz153.
Import Qz184 Qz186.
Import Qz187 Qz188.
Import Qz19.

Import Qz512 Qz505 Qz528.
Import Qz52c Qz531.
Import Qz527 Qz151 Qz51e.
Import Qz54c Qz54d Qz54e.
Import Qz54f.
Import Qz52d Qz550.
Import Qz55f Qz554 Qz556 Qz560 Qz558 Qz559.
Import alignment.
Import Qz549 Qz592 Qz585 Qz581 Qz588 Qz53c Qz536 Qz54a Qz596 Qz56c Qz582 Qz577 Qz572.
Import Qz5ae Qz5a4 Qz528 Qz521 Qz9d Qz535.
Import Qz695 Qz149.
Lemma storage_key_result {F} (s t:state 64 F) buf ret :
code s=guest_table -> FLOOKUP(globals s)(strlit "sk_buf")=Some(ValWord buf) -> w2n buf+52<=dimword 64 ->
evaluate(function_body guestFn_sk_make,s)=(Some(panSem.Return ret),t) ->
ret=ValWord buf.
Proof.
intros C Buf Fit E.
pose proof (globals_check_sound _ copy_globals_env (function_body guestFn_sk_make) eq_refl s t _ C E) as G.
change (evaluate(Seq storage_key_copy1 (Seq storage_key_copy2 storage_key_return),s)=(Some(panSem.Return ret),t)) in E.
destruct (seq_return_after _ _ _ _ _ (frame_statement_exit storage_key_copy1 eq_refl) E) as (u & One & Tail).
destruct (seq_return_after _ _ _ _ _ (frame_statement_exit storage_key_copy2 eq_refl) Tail) as (v & Two & End).
assert (Cu:code u=guest_table) by exact(eq_trans(evaluate_code_invariant _ _ _ _ One) C).
assert (Gu:globals u=globals s) by exact (globals_check_sound _ copy_globals_env storage_key_copy1 eq_refl _ _ _ C One).
assert(Gv:globals v=globals u) by exact(globals_check_sound _ copy_globals_env storage_key_copy2 eq_refl _ _ _ Cu Two).
unfold storage_key_return in End;rewrite evaluate_eqn in End;cbn [evaluate_body eval] in End;rewrite Gv,Gu,Buf in End;destruct(_<=?_) in End;[injection End as <- _;reflexivity|discriminate End].
Qed.
End Qzdee.

Module Qzdef.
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
Import Qzc01 Qz9d.
Lemma active_key_region bs pl rows n bo arr tx log builder:
plus_tx_record(withdrawal_block_regions bs pl rows n log bo arr builder tx)tx (block_key_address bs) 64.
Proof. left;right;right;right;left;left;left;split;reflexivity. Qed.
Lemma active_storage_key_frame {F}(s t:state 64 F)bs pl rows n bo arr tx log builder:
let buf:=block_key_address bs in
active_block_transaction_tables s bs pl rows n bo arr tx log builder ->
w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->
globals t=globals s ->memaddrs t=memaddrs s ->be t=be s ->unchanged_around_bytes s t (w2n buf) 52 ->
active_block_transaction_tables t bs pl rows n bo arr tx log builder.
Proof.
intros buf (hp & old & fresh & Ptr & Al & Hi & BsFit & TxFit & Bs & Ts & Block & Tx & Unique & Gr & Bounds) Lo End Gl Dom Byte W.
exists hp,old,fresh;split;[unfold heap_ptr_at;rewrite Gl;exact Ptr|split;[exact Al|split;[exact Hi|split;[exact BsFit|split;[exact TxFit|]]]]].
split;[rewrite Gl;exact Bs|split;[rewrite Gl;exact Ts|]].
split.
- apply(transfer_table_bindings s t bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros a [L E];apply W;left;lia]|exact Block].
intros r InR;apply in_app_or in InR as[I|[<-|[]]];[exact(planned_offsets _ _ block_rows_checked _ I)|reflexivity].
- split.
+ apply(transfer_table_bindings s t tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros a [L E];apply W;right;lia]|exact Tx].
intros r InR;unfold tx_rows in InR;cbn[List.In]in InR;repeat destruct InR as[<-|InR];try contradiction;reflexivity || (vm_compute;discriminate).
+ split;[exact Unique|split;[|exact Bounds]].
apply(group_data_frame s t hp hp _ _ Gr (N.le_refl _) Dom Byte).
intros r b len a R Sg [L E];destruct(proj1 Gr r R)as(Ready & Away).
specialize(Away buf 64 b len (active_key_region bs pl rows n bo arr tx log builder) Sg).
unfold segment_apart in Away;apply W;lia.
Qed.
End Qzdef.

Module Qzdf0.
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
Lemma mark_active_code_key {F}(s t:state 64 F) bs pl rows n bo arr tx log builder:
mapped s ->active_block_transaction_tables s bs pl rows n bo arr tx log builder ->
let addr:=block_key_address bs in w2n addr+64<=dimword 64 ->has_word s(strlit "k")addr ->evaluate(mark_read_call 40 "k",s)=(None,t) ->
active_block_transaction_tables t bs pl rows n bo arr tx log builder /\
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
destruct(active_tx_set en fin bs pl rows n bo arr tx log builder row (table_address item) addr (n2w 1) rv Ge Member Se Me T K V
ltac:(change(w2n addr+52<=dimword 64);lia) Covered Body)as(Done & Words).
split;[change(active_block_transaction_tables(state_frame t)bs pl rows n bo arr tx log builder);rewrite Exit;exact Done|].
intros b len a O C;change(memory(state_frame t)a=memory(state_frame s)a);rewrite Exit,<-Entry;exact(Words b len a O C).
Qed.
End Qzdf0.

Module Qzdf1.
Import Qz8b7.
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
Lemma active_same_data {F}(s t:state 64 F)bs pl rows n bo arr tx log builder:
active_block_transaction_tables s bs pl rows n bo arr tx log builder ->
memory_globals t=memory_globals s ->memaddrs t=memaddrs s ->be t=be s ->
active_block_transaction_tables t bs pl rows n bo arr tx log builder.
Proof.
intros G Data Dom Byte;pose proof G as(hp & old & fresh & Ptr & Al & Hi & _).
pose proof(f_equal snd Data:globals t=globals s)as Gl.
apply(active_table_frame s t bs pl rows n bo arr tx log builder hp hp);try assumption;try lia;try now rewrite Gl.
- unfold heap_ptr_at;rewrite Gl;exact Ptr.
- intros;now rewrite(f_equal fst Data:memory t=memory s).
Qed.
Import Qz8de Qz670 Qzd5d.
Theorem active_code_return_with_older_words {F}(s t:state 64 F)bs pl rows n bo arr tx log builder ret:
let buf:=block_key_address bs in mapped s ->active_block_transaction_tables s bs pl rows n bo arr tx log builder ->
FLOOKUP(globals s)(strlit "sk_buf")=Some(ValWord buf) ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->
evaluate(getcode,s)=(Some(panSem.Return ret),t) ->active_block_transaction_tables t bs pl rows n bo arr tx log builder /\ Qz8de.older_words s t bs.
Proof.
intros buf M G Buf Lo Floor Run.
pose proof(proj1(evaluate_invariants _ _ _ _ Run))as Dom.
pose proof(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Run))))as Byte.
destruct(reached_read_prefix _ (arithmetic_reader_sound 8) _ _ _ (proj1 get_code_read_prefix) s t ret (proj1 M) Run)
as[Data|(en & last & At & Body & Before & Final)].
- split;[exact(active_same_data s t bs pl rows n bo arr tx log builder G Data Dom Byte)|].
intros addr _ _;now rewrite(f_equal fst Data:memory t=memory s).
- pose proof(path_mapped _ _ _ _ M At)as Me.
assert(De:memaddrs en=memaddrs s)by(rewrite(proj2 Me);exact(eq_sym(proj2 M))).
assert(Be:be en=be s).
{ clear -At;induction At;[reflexivity|];rewrite <-IHAt;destruct H;try reflexivity;try match goal with E:evaluate(_,_) = (_,_) |- _=>exact(proj1(proj2(proj2(evaluate_invariants _ _ _ _ E))))end. }
pose proof(active_same_data s en bs pl rows n bo arr tx log builder G Before De Be)as Ge0.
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
pose proof(active_storage_key_frame entry z bs pl rows n bo arr tx log builder Ge0 Lo Floor Gz (proj1(evaluate_invariants _ _ _ _ Make)) (proj1(proj2(proj2(evaluate_invariants _ _ _ _ Make)))) Around)as Gz0 end.
lazymatch type of Tail with evaluate(_,?bound)=_=>set(u:=bound)in * end.
destruct(returning_sequence (mark_read_call 40 "k") _ _ _ _ eq_refl Tail)as(mid & Write & Last).
assert(Mu:mapped u)by exact(mapped_preserved _ _ _ _ Make Me).
assert(Key:has_word u(strlit "k")buf)by(rewrite <-EqualKey;unfold u;apply bind_same).
destruct(mark_active_code_key u mid bs pl rows n bo arr tx log builder Mu Gz0 ltac:(change(w2n buf+64<=dimword 64);pose proof(w2n_lt tx);lia) Key Write)as(Gm & KeepMark).
pose proof(mapped_preserved _ _ _ _ Write Mu)as Mm;pose proof(mapped_preserved _ _ _ _ Run M)as Mt.
pose proof(arithmetic_read_only_sound _ (arithmetic_reader_sound 8) after_code_insert (proj2 code_insert_suffix) _ _ _ (proj1 Mm) Last)as LastData.
assert(All:memory_globals t=memory_globals mid)by(rewrite Final,Close;exact LastData).
pose proof(f_equal fst All:memory t=memory mid)as Mem;pose proof(f_equal snd All:globals t=globals mid)as Gl.
split.
+ apply(active_same_data mid t bs pl rows n bo arr tx log builder Gm All);[now rewrite(proj2 Mt),(proj2 Mm)|].
pose proof(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Write))))as Bm;pose proof(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Make))))as Bz.
rewrite Byte,Bm;change(be s=be z);rewrite Bz;exact(eq_sym Be).
+ intros addr Low Bound.
rewrite Mem,(KeepMark(n2w 88)(w2n bs+80-88)addr).
* change(memory z addr=memory s addr).
rewrite Around by(left;lia);change(memory en addr=memory s addr).
now rewrite(f_equal fst Before:memory en=memory s).
* left;unfold withdrawal_block_regions;right;right;right;right;right;auto.
* unfold contained_word;change(w2n(n2w 88:word 64))with 88;lia.
Qed.

Theorem active_code_return {F}(s t:state 64 F)bs pl rows n bo arr tx log builder ret:
let buf:=block_key_address bs in mapped s ->active_block_transaction_tables s bs pl rows n bo arr tx log builder ->
FLOOKUP(globals s)(strlit "sk_buf")=Some(ValWord buf) ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->
evaluate(getcode,s)=(Some(panSem.Return ret),t) ->active_block_transaction_tables t bs pl rows n bo arr tx log builder.
Proof.
intros buf M G Buf Lo Floor Run.
exact(proj1(active_code_return_with_older_words s t bs pl rows n bo arr tx log builder ret M G Buf Lo Floor Run)).
Qed.
End Qzdf1.

Module Qzdf2.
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
Inductive message_table_owner:=block_fields|transaction_fields|warm_fields.
Definition owner_rows o:=match o with block_fields=>block_rows++[account_index_table]|transaction_fields=>tx_rows|warm_fields=>message_access_rows end.
Definition owner_record(o:message_table_owner)(bs tx msg:word 64):=match o with block_fields=>bs|transaction_fields=>tx|warm_fields=>msg end.
Import Qzd66.
Theorem owned_message_record_set {F}(s t:state 64 F)bs tx msg fence first (owns:word 64->N->Prop) o row tab key value ret:
owns bs 80 ->owns tx 72 ->owns fence(w2n first-w2n fence) ->
message_tables_owning s bs tx msg fence first owns ->List.In row(owner_rows o) ->
gas_cell s(owner_record o bs tx msg)(record_offset row)=Word tab ->mapped s ->has_word s(strlit "t")tab ->has_word s(strlit "key")key ->has_word s(strlit "value")value ->
w2n key+record_key_size row<=dimword 64 ->(forall a,query_words key(record_key_size row)a ->exists b len,owns b len /\contained_word b len a) ->
evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->message_tables_owning t bs tx msg fence first owns /\
forall b len a,owns b len ->contained_word b len a ->memory t a=memory s a.
Proof.
intros BsR TxR MsgR (hp & old & fresh & warm & H & Al & Limit & BsFit & TxFit & Floor & Top & First & Bs & Ts & Block & Tx & Warm & Group & Unique & Bounds)
Member Slot M T K V Fit Query Run.
assert(Sel:exists pre item post,(old++fresh)++warm=pre++item::post /\represents_block_row s (owner_record o bs tx msg)row item).
{ destruct o;cbn[owner_rows]in Member;cbn[owner_record].
- destruct(row_binding_member _ _ _ _ _ Block Member)as(pre & item & post & -> & Binding).
exists pre,item,(post++(fresh++warm));split;[repeat rewrite <-app_assoc;reflexivity|exact Binding].
- destruct(row_binding_member _ _ _ _ _ Tx Member)as(pre & item & post & -> & Binding).
exists(old++pre),item,(post++warm);split;[repeat rewrite <-app_assoc;reflexivity|exact Binding].
- destruct(row_binding_member _ _ _ _ _ Warm Member)as(pre & item & post & -> & Binding).
exists((old++fresh)++pre),item,post;split;[repeat rewrite <-app_assoc;reflexivity|exact Binding]. }
destruct Sel as(pre & item & post & ListEq & ((_ & Field) & Size & Str)).
rewrite Slot in Field;injection Field as Addr. rewrite ListEq in Unique,Group.
assert(Arg:has_word s(strlit "t")(table_address item))by(congruence).
destruct(set_group_member s t hp owns pre item post key value ret Group Unique Bounds
ltac:(rewrite Size;intros a Q;destruct(Query a Q)as(b & len & O & C);exists b,len;split;[left;exact O|exact C])
ltac:(rewrite Size;exact Fit) H Al Limit M Arg K V Run)as(stop & a & P & Align & Span & Kept & Keep).
assert(W:forall b len x,owns b len ->contained_word b len x ->memory t x=memory s x)
by(intros;apply(Keep b len x);[left;assumption|assumption]).
split;[|exact W].
pose proof(proj1(evaluate_invariants _ _ _ _ Run))as Dom.
pose proof(set_frames_withdrawal_globals s t ret(proj1 M) Run)as Gl.
assert(Bt:FLOOKUP(globals t)(strlit "bs")=Some(ValWord bs))by(rewrite Gl by(unfold withdrawal_globals;cbn[List.map List.In];tauto);exact Bs).
assert(Tt:FLOOKUP(globals t)(strlit "ts")=Some(ValWord tx))by(rewrite Gl by(unfold withdrawal_globals;cbn[List.map List.In];tauto);exact Ts).
assert(Bframe:table_bindings_frame s t bs 80).
{ split;[exact Dom|intros c C;apply(W bs 80 c);[exact BsR|exact C]]. }
assert(Tframe:table_bindings_frame s t tx 72).
{ split;[exact Dom|intros c C;apply(W tx 72 c);[exact TxR|exact C]]. }
assert(Mframe:table_bindings_frame s t msg 176).
{ split;[exact Dom|intros c [L E];apply(W fence (w2n first-w2n fence)c);[exact MsgR|split;lia]]. }
pose proof(replaced_binding_list pre item post a)as Same;rewrite <-ListEq in Same.
destruct(split_bound_lists (old++fresh)warm _ Same)as(both & warm' & NewList & BothSame & WarmSame).
destruct(split_bound_lists old fresh _ BothSame)as(old' & fresh' & MidList & OldSame & TxSame).
exists stop,old',fresh',warm';split;[exact P|split;[exact Align|split;[lia|split;[exact BsFit|split;[exact TxFit|split;[exact Floor|split;[exact Top|split;[lia|split;[exact Bt|split;[exact Tt|]]]]]]]]]].
split.
- refine(same_field_bindings t bs _ old _ old' OldSame).
apply(transfer_table_bindings s t bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|exact Bframe|exact Block].
intros r InR;apply in_app_or in InR as[Old|[<-|[]]];[exact(planned_offsets _ _ block_rows_checked _ Old)|reflexivity].
- split.
+ refine(same_field_bindings t tx _ fresh _ fresh' TxSame).
apply(transfer_table_bindings s t tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|exact Tframe|exact Tx].
intros r InR;unfold tx_rows in InR;cbn[List.In]in InR;repeat destruct InR as[<-|InR];try contradiction;reflexivity || (vm_compute;discriminate).
+ split.
* refine(same_field_bindings t msg _ warm _ warm' WarmSame).
apply(transfer_table_bindings s t msg _ _ 176 ltac:(pose proof(w2n_lt hp);lia));[|exact Mframe|exact Warm].
intros r [<-|[<-|[]]];vm_compute;discriminate.
* rewrite <-MidList,<-NewList;split;[exact Kept|split;[rewrite map_app in Unique|-*;exact Unique|]].
intros b len O;specialize(Bounds b len O);lia.
Qed.
End Qzdf2.

Module Qzdf3.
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
Import Qzcfa Qz874 Qz873 Qz8d6 Qzcfd Qzf7 Qz1c7 Qzbcf Qzcfc Qzd01 Qzd0e Qzcf5.
Import Qz159 Qz4f Qzcd5 Qz676 Qz66f Qz5b2 Qz6a4 Qz5ad Qz5ae.
Definition bounded_setter_table {F}(s:state 64 F)(tab:word 64):=exists hp limit size stride,
heap_ptr_at s hp /\w2n tab+88<=w2n limit /\w2n limit<=w2n hp /\w2n hp<=w2n heap_limit /\table_key_width size /\
(empty_owned_table s limit tab size stride no_segments \/live_heap_table s limit tab size stride).
Lemma bounded_setter_high {F}(s t:state 64 F)field holder tab key addr r:
mapped s ->field_table_entry s field holder tab key ->bounded_setter_table s tab ->w2n heap_limit<=w2n addr ->
evaluate(function_body guestFn_htab_set,s)=(r,t) ->finish_or_error r ->memory t addr=memory s addr.
Proof.
intros M Fields (hp & limit & size & stride & H & Fit & Floor & Hi & W & Shape) High E Done.
destruct(setter_completed_return s t r (proj1 M) E Done)as(rv & ->).
unfold field_table_entry in Fields;destruct(table_source field)as[[g off]name];destruct Fields as(_ & _ & _ & T & K & V).
destruct Shape as[(ks & ns & ord & half & Lay & Head & Empty & Min & _ & _ & _ & End & _)|(ks & ns & ord & half & pos & next & R & Range & Count & Min & _)].
- apply(empty_setter_outside s t tab(n2w 1)size stride ks ns ord(n2w 0)(2*half)_ rv M T V Empty Head ltac:(change(1<=2*half);lia) ltac:(change(0<2*half);lia) Lay E);right;lia.
- exact(public_set_high_cell s t tab hp ks ns ord pos size stride (2*half) next _ key rv R (proj1 Range)(proj2 Range) ltac:(lia) ltac:(lia) H ltac:(lia) Hi M T V K W E addr High).
Qed.
End Qzdf3.

Module Qzdf4.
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
Import Qzdf3 Qz5b2 Qzcd5 Qz66f Qz158 Qzc08 Qzc06 Qzd66 Qzdf2.
Lemma ready_instance_bounded {F}(s:state 64 F)hp r:
heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->instance_ready s hp r ->bounded_setter_table s(table_address r).
Proof.
intros H Hi R;destruct R as(Base & Width & Str & Shape).
pose proof(proj2(table_contents_segments _ _ _ _ _ _ Shape Base Str (table_address r)88 ltac:(left;auto)))as Fit.
destruct Shape as(Min & Ak & An & Ao & End & [(Lay & Head & Nil)|(pos & next & Ready & Range & Count)]).
- exists hp,hp,(table_bytes r),(table_stride r);split;[exact H|split;[exact(proj2 Fit)|split;[lia|split;[exact Hi|split;[exact Width|left]]]]].
eexists _,_,_,_;split;[exact Lay|split;[exact Head|split;[exact Nil|split;[exact Min|split;[exact Ak|split;[exact An|split;[exact Ao|split;[exact End|]]]]]]]].
intros b n False;contradiction.
- exists hp,hp,(table_bytes r),(table_stride r);split;[exact H|split;[exact(proj2 Fit)|split;[lia|split;[exact Hi|split;[exact Width|right]]]]].
eexists _,_,_,_,pos,next;exact(conj Ready(conj Range(conj Count(conj Min(conj Ak(conj An(conj Ao End))))))).
Qed.
Lemma bounded_setter_word {F}(s t:state 64 F)tab key value rv:
mapped s ->has_word s(strlit "t")tab ->has_word s(strlit "key")key ->has_word s(strlit "value")value ->
bounded_setter_table s tab ->evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return rv),t) ->
forall a,w2n heap_limit<=w2n a ->memory t a=memory s a.
Proof.
intros M T K V (hp & limit & size & stride & H & Fit & Floor & Hi & W & Shape) E a High.
destruct Shape as[(ks & ns & ord & half & Lay & Head & Empty & Min & _ & _ & _ & End & _)|(ks & ns & ord & half & pos & next & R & Range & Count & Min & _)].
- apply(empty_setter_outside s t tab(n2w 1)size stride ks ns ord(n2w 0)(2*half)_ rv M T V Empty Head ltac:(change(1<=2*half);lia) ltac:(change(0<2*half);lia) Lay E);right;lia.
- exact(public_set_high_cell s t tab hp ks ns ord pos size stride (2*half) next _ key rv R (proj1 Range)(proj2 Range) ltac:(lia) ltac:(lia) H ltac:(lia) Hi M T V K W E a High).
Qed.
Lemma owned_message_row_bound {F}(s:state 64 F)bs tx msg fence first owns o row tab:
message_tables_owning s bs tx msg fence first owns ->List.In row(owner_rows o) ->
gas_cell s(owner_record o bs tx msg)(record_offset row)=Word tab ->bounded_setter_table s tab.
Proof.
intros (hp & old & fresh & warm & H & Al & Limit & BsFit & TxFit & Floor & Top & First & Bs & Ts & Block & Tx & Warm & Group & Unique & Bounds) In Slot.
assert(Sel:exists item,List.In item((old++fresh)++warm) /\represents_block_row s (owner_record o bs tx msg)row item).
{ destruct o;cbn[owner_rows]in In;cbn[owner_record].
- destruct(row_binding_member _ _ _ _ _ Block In)as(pre & item & post & -> & B);exists item;split;[apply in_or_app;left;apply in_or_app;left;apply in_elt|exact B].
- destruct(row_binding_member _ _ _ _ _ Tx In)as(pre & item & post & -> & B);exists item;split;[apply in_or_app;left;apply in_or_app;right;apply in_elt|exact B].
- destruct(row_binding_member _ _ _ _ _ Warm In)as(pre & item & post & -> & B);exists item;split;[apply in_or_app;right;apply in_elt|exact B]. }
destruct Sel as(item & I & ((_ & Field) & _));rewrite Slot in Field;injection Field as ->.
exact(ready_instance_bounded s hp item H Limit (proj1(proj1 Group item I))).
Qed.
End Qzdf4.

Module Qzdf5.
Import Qz8d5.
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
Import Qzd64 Qzd6f Qz6a8.
Import Qzd71.
Import Qzd65 Qzdf2 Qzd60.
Import Qzde4.
Import Qzd66.
Import Qzdf4.
Definition framed_table_word(owns:word 64->N->Prop)(a:word 64):=(exists b len,owns b len /\contained_word b len a) \/w2n heap_limit<=w2n a.
Lemma owned_mark_message_transaction_words {F}(s t:state 64 F) bs pl rows n bo arr tx log builder msg fence first (owns:word 64->N->Prop)(Cover:forall b l,message_table_regions bs pl rows n bo arr tx log builder fence first b l ->owns b l) row key name:
mapped s ->message_tables_owning s bs tx msg fence first owns ->
List.In row tx_rows ->has_word s(strlit name)key ->w2n key+record_key_size row<=dimword 64 ->
(forall a,query_words key(record_key_size row)a ->exists b len,owns b len /\contained_word b len a) ->
evaluate(mark_read_call (record_offset row) name,s)=(None,t) ->
message_tables_owning t bs tx msg fence first owns /\
forall a,framed_table_word owns a ->memory t a=memory s a.
Proof.
intros M G Member Key Fit Query Run;pose proof G as(hp & old & fresh & warm & H & Al & End & BsFit & TxFit & Floor & Top & First & Bs & Ts & Block & Tx & Warm & Gr & Unique & Bounds).
destruct(row_binding_member s tx tx_rows fresh row Tx Member)as(pre & item & post & _ & (Slot & _)).
destruct(returning_mark_read s t (record_offset row) name tx (table_address item)key (proj1 M) Ts Slot Key Run)
as(en & fin & rv & T & K & V & Entry & Body & Exit).
assert(Ge:message_tables_owning en bs tx msg fence first owns)
by(change(message_tables_owning(state_frame en) bs tx msg fence first owns);rewrite Entry;exact G).
assert(Se:gas_cell en tx(record_offset row)=Word(table_address item))
by(change(gas_cell(state_frame en)tx(record_offset row)=Word(table_address item));rewrite Entry;exact(proj2 Slot)).
assert(Me:mapped en)by(change(mapped(state_frame en));rewrite Entry;exact M).
destruct(owned_message_record_set en fin bs tx msg fence first owns transaction_fields row (table_address item)key(n2w 1) rv ltac:(apply Cover;left;left;left;auto) ltac:(apply Cover;left;right;auto) ltac:(apply Cover;right;auto) Ge Member Se Me T K V Fit Query Body)as(Done & Words).
pose proof(owned_message_row_bound en bs tx msg fence first owns transaction_fields row (table_address item) Ge Member Se)as Live.
pose proof(bounded_setter_word en fin (table_address item) key (n2w 1) rv Me T K V Live Body)as High.
split;[change(message_tables_owning(state_frame t) bs tx msg fence first owns);rewrite Exit;exact Done|].
intros a Obs;change(memory(state_frame t)a=memory(state_frame s)a);rewrite Exit,<-Entry;destruct Obs as[(b & len & O & C)|Above];[exact(Words b len a O C)|exact(High a Above)].
Qed.
Lemma owned_mark_message_transaction {F}(s t:state 64 F) bs pl rows n bo arr tx log builder msg fence first (owns:word 64->N->Prop)(Cover:forall b l,message_table_regions bs pl rows n bo arr tx log builder fence first b l ->owns b l) row key name:
mapped s ->message_tables_owning s bs tx msg fence first owns ->
List.In row tx_rows ->has_word s(strlit name)key ->w2n key+record_key_size row<=dimword 64 ->
(forall a,query_words key(record_key_size row)a ->exists b len,owns b len /\contained_word b len a) ->
evaluate(mark_read_call (record_offset row) name,s)=(None,t) ->
message_tables_owning t bs tx msg fence first owns /\
forall b len a,owns b len ->contained_word b len a ->memory t a=memory s a.
Proof.
intros M G Member Key Fit Q R;destruct(owned_mark_message_transaction_words s t bs pl rows n bo arr tx log builder msg fence first owns Cover row key name M G Member Key Fit Q R)as(Keep & Word);split;[exact Keep|intros b len a O C;apply Word;left;exists b,len;auto].
Qed.


Lemma owned_mark_message_block_read_words {F}(s t:state 64 F) bs pl rows n bo arr tx log builder msg fence first (owns:word 64->N->Prop)(Cover:forall b l,message_table_regions bs pl rows n bo arr tx log builder fence first b l ->owns b l) addr ret:
mapped s ->message_tables_owning s bs tx msg fence first owns ->
w2n addr+20<=dimword 64 ->
(forall a,query_words addr 20 a ->exists b len,owns b len /\contained_word b len a) ->has_word s(strlit "addr")addr ->evaluate(function_body guestFn_record_pre_state_read,s)=(Some(panSem.Return ret),t) ->
message_tables_owning t bs tx msg fence first owns /\
forall a,framed_table_word owns a ->memory t a=memory s a.
Proof.
intros M G Fit Query Addr Run;pose proof G as(hp & old & fresh & warm & H & Al & End & BsFit & TxFit & Floor & Top & First & Bs & Ts & Block & Tx & Warm & Gr & Unique & Bounds).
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
destruct(owned_message_record_set en fin bs tx msg fence first owns block_fields row (table_address item)addr(n2w 1) rv ltac:(apply Cover;left;left;left;auto) ltac:(apply Cover;left;right;auto) ltac:(apply Cover;right;auto) Ge Member Se Me T K V Fit Query Body)as(Done & Words).
pose proof(owned_message_row_bound en bs tx msg fence first owns block_fields row (table_address item) Ge Member Se)as Live.
pose proof(bounded_setter_word en fin (table_address item) addr (n2w 1) rv Me T K V Live Body)as High.
split;[change(message_tables_owning(state_frame t) bs tx msg fence first owns);rewrite Exit;exact Done|].
intros a Obs;change(memory(state_frame t)a=memory(state_frame s)a);rewrite Exit,<-Entry;destruct Obs as[(b & len & O & C)|Above];[exact(Words b len a O C)|exact(High a Above)].
Qed.
Lemma owned_mark_message_block_read {F}(s t:state 64 F) bs pl rows n bo arr tx log builder msg fence first (owns:word 64->N->Prop)(Cover:forall b l,message_table_regions bs pl rows n bo arr tx log builder fence first b l ->owns b l) addr ret:
mapped s ->message_tables_owning s bs tx msg fence first owns ->
w2n addr+20<=dimword 64 ->
(forall a,query_words addr 20 a ->exists b len,owns b len /\contained_word b len a) ->has_word s(strlit "addr")addr ->evaluate(function_body guestFn_record_pre_state_read,s)=(Some(panSem.Return ret),t) ->
message_tables_owning t bs tx msg fence first owns /\
forall b len a,owns b len ->contained_word b len a ->memory t a=memory s a.
Proof.
intros M G Fit Q Key R;destruct(owned_mark_message_block_read_words s t bs pl rows n bo arr tx log builder msg fence first owns Cover addr ret M G Fit Q Key R)as(Keep & Word);split;[exact Keep|intros b len a O C;apply Word;left;exists b,len;auto].
Qed.
End Qzdf5.

Module Qzdf6.
Import Qz670.
Import Qz6a8 Qz6aa.
Import alignment.
Import Qzd5d Qz6a4 Qz8f2.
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
Import Qzc09 Qz8c5 Qzd5b Qz5ad Qzc06.
Lemma tx_row_compatible r:List.In r tx_rows ->row_compatible r.
Proof. cbn[tx_rows List.In];intros H;repeat destruct H as[<-|H];try contradiction;unfold row_compatible,table_key_width;cbn[record_key_size record_stride];intuition (vm_compute;congruence). Qed.
Import Qzd5c Qzd5e Qzd60.
Import Qzd61 Qzd62 Qzc0c Qzd64.
Import Qzd65.
Import Qzd66.
Lemma owned_message_region_frame {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first (owns:word 64->N->Prop)(Cover:forall b l,message_table_regions bs pl rows n bo arr tx log builder fence first b l ->owns b l) hp stop buf size protected len:
message_tables_owning s bs tx msg fence first owns ->heap_ptr_at s hp ->heap_ptr_at t stop ->
aligned 3 stop ->w2n hp<=w2n stop<=w2n heap_limit ->
FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") ->FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts") ->
memaddrs t=memaddrs s ->be t=be s ->owns protected len ->w2n protected<=w2n buf ->w2n buf+size<=w2n protected+len ->
segment_apart buf size bs 80 ->segment_apart buf size tx 72 ->segment_apart buf size msg 176 ->
(forall a,88<=w2n a ->w2n a+8<=w2n hp ->(w2n a+8<=w2n buf \/w2n buf+size<=w2n a) ->memory t a=memory s a) ->
message_tables_owning t bs tx msg fence first owns.
Proof.
intros (h & old & fresh & warm & H & Ah & Hi & BsFit & TxFit & Floor & Top & First & Bs & Ts & Block & Tx & Warm & Gr & Unique & Bounds) Ptr Stop Al Span BG TG Dom Byte Owned Begin End Ab At Am Keep.
assert(BsLo:88<=w2n bs)by(exact(proj1(Bounds bs 80 (Cover _ _ (or_introl(or_introl(or_introl(conj eq_refl eq_refl)))))))).
unfold segment_apart in Ab,At,Am.
unfold heap_ptr_at in H;rewrite Ptr in H;injection H as <-.
exists stop,old,fresh,warm;split;[exact Stop|split;[exact Al|split;[lia|split;[exact BsFit|split;[exact TxFit|split;[exact Floor|split;[exact Top|split;[lia|]]]]]]]].
split;[rewrite BG;exact Bs|split;[rewrite TG;exact Ts|]].
split.
- apply(transfer_table_bindings s t bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x [L E];apply Keep;lia]|exact Block].
intros row I;apply in_app_or in I as[I|[<-|[]]];[exact(planned_offsets _ _ block_rows_checked _ I)|reflexivity].
- split.
+ apply(transfer_table_bindings s t tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x [L E];apply Keep;lia]|exact Tx].
intros row I;unfold tx_rows in I;cbn[List.In]in I;repeat destruct I as[<-|I];try contradiction;reflexivity || (vm_compute;discriminate).
+ split.
* apply(transfer_table_bindings s t msg _ _ 176 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x [L E];apply Keep;lia]|exact Warm].
intros row [<-|[<-|[]]];vm_compute;discriminate.
* split;[|split;[exact Unique|intros b l O;specialize(Bounds b l O);lia]].
apply(group_data_frame s t hp stop _ _ Gr (proj1 Span) Dom Byte);intros r b len0 a I Seg [Low E].
destruct(proj1 Gr r I)as(Ready & Apart);pose proof(instance_span s hp r b len0 Ready Seg)as(Slo & Shi).
specialize(Apart protected len b len0 Owned Seg);unfold segment_apart in Apart.
destruct Ready as(Rlo & _);unfold sourceBase in Rlo;apply Keep;lia.
Qed.
End Qzdf6.

Module Qzdf7.
Import Qz9d Qzd60.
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
Import Qzd65 Qzdf5 Qzdf6 Qzddc.
Definition storage_key_order(bs tx:word 64):=w2n bs+80<=w2n(block_key_address bs) /\w2n(block_key_address bs)+64<=w2n tx.
Import Qzd66.
Lemma owned_message_storage_key_frame {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first (owns:word 64->N->Prop)(Cover:forall b l,message_table_regions bs pl rows n bo arr tx log builder fence first b l ->owns b l):
let buf:=block_key_address bs in message_tables_owning s bs tx msg fence first owns ->storage_key_order bs tx ->
globals t=globals s ->memaddrs t=memaddrs s ->be t=be s ->unchanged_around_bytes s t(w2n buf)52 ->
message_tables_owning t bs tx msg fence first owns.
Proof.
intros buf G (Lo & High) Gl Dom Byte W;pose proof G as(hp & old & fresh & warm & H & Al & Hi & Bf & Tf & Mf & _).
assert(Ht:heap_ptr_at t hp)by(unfold heap_ptr_at;rewrite Gl;exact H).
change(w2n bs+80<=w2n buf)in Lo;change(w2n buf+64<=w2n tx)in High.
refine(owned_message_region_frame s t bs pl rows n bo arr tx log builder msg fence first owns Cover hp hp buf 52 buf 64 G H Ht Al (conj (N.le_refl _) Hi) (f_equal (fun g=>FLOOKUP g(strlit "bs")) Gl) (f_equal (fun g=>FLOOKUP g(strlit "ts")) Gl) Dom Byte _ (N.le_refl _) _ _ _ _ _).
- apply Cover;left;apply active_key_region.
- lia.
- right;exact Lo.
- left;lia.
- left;lia.
- intros a _ _;exact(W a).
Qed.


Lemma owned_message_same_data {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first (owns:word 64->N->Prop)(Cover:forall b l,message_table_regions bs pl rows n bo arr tx log builder fence first b l ->owns b l):
message_tables_owning s bs tx msg fence first owns ->memory_globals t=memory_globals s ->memaddrs t=memaddrs s ->be t=be s ->
message_tables_owning t bs tx msg fence first owns.
Proof.
intros G Data Dom Byte;pose proof G as(hp & old & fresh & warm & H & Al & Hi & _).
pose proof(f_equal snd Data:globals t=globals s)as Gl.
apply(owned_message_tables_frame s t bs tx msg fence first owns hp hp);try assumption;try lia;try now rewrite Gl.
- unfold heap_ptr_at;rewrite Gl;exact H.
- intros;now rewrite(f_equal fst Data:memory t=memory s).
Qed.


Lemma owned_mark_message_code_key_words {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first (owns:word 64->N->Prop)(Cover:forall b l,message_table_regions bs pl rows n bo arr tx log builder fence first b l ->owns b l):
mapped s ->message_tables_owning s bs tx msg fence first owns ->
let addr:=block_key_address bs in w2n addr+64<=dimword 64 ->has_word s(strlit "k")addr ->evaluate(mark_read_call 40 "k",s)=(None,t) ->
message_tables_owning t bs tx msg fence first owns /\forall a,framed_table_word owns a ->memory t a=memory s a.
Proof.
intros M G addr Fit Key Run;set(row:=Build_record_table 40 52 56 8).
refine(owned_mark_message_transaction_words s t bs pl rows n bo arr tx log builder msg fence first owns Cover row addr "k" M G ltac:(unfold row,tx_rows;cbn[List.In];tauto) Key ltac:(change(w2n addr+52<=dimword 64);lia) _ Run).
intros cell(j & J & ->);change(j<52)in J;exists addr,64;split;[apply Cover;left;apply active_key_region|].
unfold contained_word;rewrite(query_cell_address addr 52 j ltac:(lia) J).
assert(A:aligned 3 addr)by(apply aligned_align);apply aligned_w2n in A;change(w2n addr mod 8=0)in A.
pose proof(N.div_mod(w2n addr)8 ltac:(discriminate));lia.
Qed.
End Qzdf7.

Module Qzdf8.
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
Theorem returning_system_wrapper_group input ctxt s0 k sys fin lower bs pl rows n bo arr ret:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start(function_body guestFn_process_unchecked_system_transaction)sys ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->lower<=clock fin ->
evaluate(function_body guestFn_process_unchecked_system_transaction,sys)=(Some(panSem.Return ret),fin) ->
sourceBase<=w2n bs ->FLOOKUP(globals sys)(strlit "bs")=Some(ValWord bs) ->prepared_block_tables sys bs pl rows n bo arr ->
w2n sponge_frontier<=w2n bs ->
w2n bs+80<=w2n(block_key_address bs) ->
exists wrapper last msg tx log builder,reached (function_body guestFn_process_unchecked_system_transaction)sys system_route wrapper /\
evaluate(system_route,wrapper)=(Some(panSem.Return ret),last) /\state_frame fin=state_frame last /\clock fin=clock last /\
has_word wrapper(strlit "m")msg /\(storage_key_order bs tx /\w2n sponge_frontier<=w2n bs) /\active_block_transaction_tables wrapper bs pl rows n bo arr tx log builder /\exists fence first,active_message_tables wrapper bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros D start At U P Cut Run Base Bs Init Floor Lo.
destruct(returning_system_code_group input ctxt s0 k sys fin lower bs pl rows n bo arr ret D At U P Cut Run Base Bs Init Floor)
as(lookup & codefin & cv & target & tx & log & builder & CodeAt & Code & Key & End & Low & High & Group & ready & extlast & Ready & Frame & Ext & Exit & Time).
destruct(initialized_system_key_address input ctxt s0 k sys _ lookup D At CodeAt)as(owner & B & Buf).
pose proof Group as(h & old & fresh & _ & _ & _ & _ & _ & BG & _);rewrite BG in B;injection B as <-.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M At)as Ms;pose proof(path_mapped _ _ _ _ Ms Ready)as Mr.
pose proof(active_code_return lookup codefin bs pl rows n bo arr tx log builder cv (path_mapped _ _ _ _ Ms CodeAt) Group Buf Lo End Code)as Fin.
assert(Gr:active_block_transaction_tables ready bs pl rows n bo arr tx log builder)by(change(active_block_transaction_tables(state_frame ready)bs pl rows n bo arr tx log builder);rewrite Frame;exact Fin).
destruct(follow_returning_tail path_after_ext system_ext_tail system_route ready extlast ret returning_system_constructor_path Ext)
as(wrapper & last & Route & Wrap & Frames & Times).
pose proof(route_reaches _ _ _ _ _ Route)as From.
pose proof(reached_trans _ _ _ _ _ _ Ready From)as W;pose proof(path_mapped _ _ _ _ Ms W)as Mw.
pose proof Gr as(hp & o & f & Ptr & Al & Hi & _).
destruct(environment_memory_at_wrapper sys ready wrapper hp Ms Mr Ptr Hi Ready Route)
as(msg & Name & LowMsg & (next & Hn & Span) & Keep).
pose proof(system_wrapper_heap_alignment start wrapper next M (declaration_base _ _ _ D) (reached_trans _ _ _ _ _ _ At W) Hn)as Aln.
pose proof(reached_return_time _ _ _ _ W)as T;rewrite Run,Wrap in T;cbn[snd]in T.
pose proof(evaluate_clock _ _ _ _ Wrap)as Tw.
destruct(initialized_warm_pair input ctxt s0 k wrapper msg lower D (reached_trans _ _ _ _ _ _ At W) U P ltac:(lia) Name)
as(first & ak & stop & P1 & P2 & BaseF & BeforeF & GapF & Cold & Storage).
pose proof(proj1 Storage)as Hs;unfold heap_ptr_at in Hs;rewrite Hn in Hs;injection Hs as <-.
assert(Fr:table_heap_frame ready wrapper hp next).
{ constructor;try assumption;try lia.
- exact(tail_key_check_sound _ _ _ _ _ _ _ (proj1 Mr)(proj1 system_constructor_keys)Route).
- exact(tail_key_check_sound _ _ _ _ _ _ _ (proj1 Mr)(proj2 system_constructor_keys)Route).
- now rewrite(proj2 Mw),(proj2 Mr).
- clear -From;induction From;[reflexivity|];rewrite <-IHFrom;destruct H;try reflexivity;try match goal with E:evaluate(_,_) = (_,_) |- _=>exact(proj1(proj2(proj2(evaluate_invariants _ _ _ _ E))))end.
}

exists wrapper,last,msg,tx,log,builder;split;[exact W|split;[exact Wrap|split;[now rewrite Exit|split;[lia|split;[exact Name|]]]]].
split;[exact(conj (conj Lo End) Floor)|].
split;[exact(frame_block_tables ready wrapper bs pl rows n bo arr tx log builder hp next Gr Fr)|].
exists hp,first;destruct Fr as[_ _ _ _ Bsg Tsg Dom Byte _].
exact(install_message_tables ready wrapper bs pl rows n bo arr tx log builder msg hp first ak next Gr Ptr LowMsg Dom Byte Keep Bsg Tsg P1 P2 BaseF BeforeF GapF Cold Storage).
Qed.
End Qzdf8.

Module Qzdf9.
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
Import Qz4a1 Qz4a2 Qz4a6 Qzdf Qz320.
Local Opaque route_site evaluate guestAst guest_table.
Import Qzd76.
Lemma output_prefix_memory {F}(s t:state 64 F)q msg:
code s=guest_table ->allocated_region s msg ->follows_route out_path route_body s q t ->
forall a,w2n a+8<=w2n msg+176 ->memory t a=memory s a.
Proof.
intros C (hp & fp & sp & P & O & End) H cell Below;rewrite route_prefix_shape in H.
destruct H as(p & a & [= <-] & Skip & b & v & [= <-] & Alloc & c & z & [= <-] & Clear & f & last & [= <-] & Decl & Q & T);subst q t.
inversion Skip;subst;match goal with E:evaluate(panLang.Skip,_)=(None,_) |- _=>rewrite evaluate_eqn in E;injection E as <- end.
unfold obtain_output in Alloc;inversion Alloc;subst.
- match goal with E:Qz81.entry_call _ _ _ _ _ _ |- _=>destruct E as(vs & Args & L & _);injection Args as <-;
unfold lookup_code in L;rewrite C,alloc_lookup_fields in L;destruct(_ && _)%bool in L;discriminate L end.
- match goal with Enter:Qz81.entry_call _ _ _ _ _ _,Body:evaluate(_,_)=(Some(panSem.Return _),_) |- _=>
destruct Enter as(vs & A & L & _);injection A as <-;rewrite C in L;
destruct(alloc_array_call _ _ _ _ (dec_clock s) _ hp fp sp _ C P O L Body) as(-> & Room & New & Order & Mem) end.
change(w2n hp+96<=w2n(heap_next hp(n2w 96))) in Room.
unfold after_output in Clear;inversion Clear;subst.
assert(Cu:code u=guest_table) by exact(eq_trans(evaluate_code_invariant _ _ _ _ H7) C).
lazymatch goal with E:evaluate(output_clear,?st)=(None,?u) |- _=>
assert(AtOut:eval st(loc "out")=Some(ValWord hp)) by(unfold loc;cbn [eval set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity);
pose proof(dynamic_clear_range st u (loc "out")(Const(n2w 96)) hp 96
Cu AtOut eq_refl ltac:(vm_compute;reflexivity)
ltac:(pose proof(w2n_lt(heap_next hp(n2w 96)));lia) E) as (Loc & Glob & Clean) end.
unfold frame_local in Decl;inversion Decl;subst;cbn[set_var set_locals memory];rewrite Clean.
+ cbn[set_var set_locals memory];rewrite Mem;reflexivity.
+ left;lia.
Qed.
End Qzdf9.

Module Qzdfa.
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
Import Qz4fd Qz1c Qz9a.
Local Opaque create_branch collision_guard collision_stores evaluate guest_table.
Import Qz891 Qz893 Qz892 Qz4f.
Import Qz894 Qz378 Qz62d Qz1e Qz602 Qz3de Qz23 Qz631 Qz630.
Import SourceSemantics Parameters.
Import alignment.
Import Qz3b5 Qz54 Qze1 Qz159 Qz5f9 Qz450 Qz378.
Import ffi.
Import Qz3ba Qz3b8 Qz3b7 Qz895 Qzd76 Qz4a2 Qz4a1 Qz4a6 Qz323.
Import Qz4a Qzd77 Qzdf9.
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
Import Qz3.
Local Lemma ordinary_route_frame {F} (s t:state 64 F) rv msg :
has_word s(strlit "msg")msg ->
code s=guest_table ->eval s route_guard=Some(ValWord(n2w 0)) ->
evaluate(route_site,s)=(Some(panSem.Return rv),t) ->
exists entry mid out frame,has_word s(strlit "out")out /\reached route_site s process_body entry /\
evaluate(process_body,entry)=(Some(panSem.Return(ValWord frame)),mid) /\
state_frame entry=state_frame s /\has_word entry(strlit "msg")msg.
Proof.
intros Msg C Guard E;rewrite(proj2 wrapper_route) in E.
set(sel:=If route_guard create_branch process_call).
assert(Route:evaluate(sel,s)=evaluate(process_call,s)) by (unfold sel;rewrite (evaluate_eqn (If _ _ _));cbn [evaluate_body];rewrite Guard;reflexivity).
rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite fix_clock_evaluate in E;fold sel in E;rewrite Route in E.
destruct(evaluate(process_call,s)) as [[r|] u] eqn:Call.
{ injection E as -> ->;exfalso;exact(Qzf0.falls_through_sound process_call eq_refl _ _ _ Call). }
destruct(assignment_call _ _ _ _ _ Call) as (vs & p & ls & rt & ret & mid & Args & Look & Exec & ->).
assert(D:FLOOKUP guest_table(strlit "process_message")=Some([(strlit "msg",One)],(process_body,One))) by (vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ C D Look) as ->.
assert(Clock:clock s<>0) by (intro Z;unfold process_call in Call;rewrite evaluate_eqn in Call;cbn [evaluate_body] in Call;rewrite Args,Look,Z in Call;discriminate Call).
set(entry:=set_locals ls(dec_clock s)) in *;set(post:=set_var(strlit "frame")ret(set_locals(locals s)mid)) in *.
destruct(result_pointers post t rv E) as (out & frame & Out & Frame).
assert(Ret:ret=ValWord frame) by (unfold post,has_word in Frame;cbn [set_var set_locals locals] in Frame;rewrite FLOOKUP_UPDATE in Frame;injection Frame as Eq;exact Eq).
subst ret.
assert(Reach:reached route_site s process_body entry).
{ rewrite(proj2 wrapper_route);eapply reached_child;[eapply reached_child;[eapply reached_child;[apply reached_root|apply seq_left_run]|exact(branch_run _ _ _ _ _ Guard)]|].
eapply(called_run _ _ _ _ process_body ls rt);exists vs;auto. }
exists entry,mid,out,frame;split;[exact Out|split;[exact Reach|split;[exact Exec|]]].
split;[reflexivity|].
cbn [extra.OPT_MMAP eval]in Args;rewrite Msg in Args;injection Args as <-.
unfold lookup_code in Look;rewrite C,D in Look;destruct(_ && _)%bool in Look;[injection Look as Ls _;unfold entry;rewrite <-Ls;reflexivity|discriminate Look].
Qed.
Import Qz63 Qz2ac Qzdc3 Qzace Qz6a5 Qz6a4 Qzacc Qz184 Qz64a.


Import Qzd74 Qz5ff Qz4a8 Qzd75 Qz330 Qz5d5 Qz31b Qz450.
Import Qzdbf Qzdbe Qzdbd.
End Qzdfa.

Module Qzdfb.
Import Qzddd.
Import Qzdbd.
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
Import Qz4fd Qz1c Qz9a.
Local Opaque create_branch collision_guard collision_stores evaluate guest_table.
Import Qz891 Qz893 Qz892 Qz4f.
Import Qz894 Qz378 Qz62d Qz1e Qz602 Qz3de Qz23 Qz631 Qz630.
Import SourceSemantics Parameters.
Import alignment.
Import Qz3b5 Qz54 Qze1 Qz159 Qz5f9 Qz450 Qz378.
Import ffi.
Import Qz3ba Qz3b8 Qz3b7 Qz895 Qzd76 Qz4a2 Qz4a1 Qz4a6 Qz323.
Import Qz4a Qzd77 Qzdf9.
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
Import Qz3.
Import Qzddb Qzd64 Qzde9.
Example wrapper_allocation_keys:tail_key_check(strlit "bs") 5 out_path route_body=true /\tail_key_check(strlit "ts") 5 out_path route_body=true.
Proof. vm_compute;split;reflexivity. Qed.
Import Qzdfa Qzdc3 Qz2ac Qz63.
Lemma active_wrapper_process {F}(s t:state 64 F)msg ptr te bs pl rows n bo arr tx log builder out:
mapped s ->has_word s(strlit "msg")msg ->allocated_region s msg ->gas_cell s msg 24=panSem.Word ptr ->sourceBase<=w2n ptr ->
empty_message s msg te ->active_block_transaction_tables s bs pl rows n bo arr tx log builder ->evaluate(message_wrapper,s)=(Some(panSem.Return(ValWord out)),t) ->
exists en mid frame,reached message_wrapper s process_body en /\evaluate(process_body,en)=(Some(panSem.Return(ValWord frame)),mid) /\
has_word en(strlit "msg")msg /\empty_message en msg te /\active_block_transaction_tables en bs pl rows n bo arr tx log builder /\exists hp stop,table_heap_frame s en hp stop.
Proof.
intros M Msg Region Cell Bound Empty G Run;pose proof(proj1 M)as C.
destruct(checked_prefix_path _ _ _ _ (proj1 wrapper_route) _ _ _ _ _ (reached_root message_wrapper s) Run)as(route & last & Path & Visit & _ & R).
pose proof(caller_follows_spine _ _ _ _ _ Path)as Steps;change(follows_route out_path route_body s route_site route) in Steps.
destruct(output_prefix_target s route route_site msg ptr C Msg Region Cell Steps)as(_ & Arg & Read & base & Out & Fit).
destruct(Qzdfa.ordinary_route_frame route last _ msg Arg (path_code _ _ C _ _ Visit) (system_guard_on_return route last msg ptr _ Arg Read Bound R) R)
as(en & mid & base' & frame & Out' & Sub & Call & Frame & In).
pose proof(reached_trans _ _ _ _ _ _ Visit Sub)as RR.
destruct Region as(hp & fp & sp & P & O & End).
pose proof G as(h & old & fresh & H & Al & Hi & _);pose proof(proj1 P)as Hp;unfold heap_ptr_at in H;rewrite Hp in H;injection H as <-.
destruct(output_prefix_heap s route route_site hp fp sp C P O Steps)as(Ptrs & Order & Span & Keep).
set(stop:=heap_next hp(n2w 96))in *.
pose proof(path_mapped _ _ _ _ M Visit)as Mr.
assert(Gr:table_heap_frame s route hp stop).
{ constructor;[exact(proj1 P)|exact(proj1 Ptrs)|..].
- destruct Order as(_ & _ & _ & _ & _ & Aln & _);exact Aln.
- change(w2n hp<=w2n stop<=scratchStart);destruct Order as(_ & HiStop & _);lia.
- exact(tail_key_check_sound _ _ _ _ _ _ _ C (proj1 wrapper_allocation_keys) Steps).
- exact(tail_key_check_sound _ _ _ _ _ _ _ C (proj2 wrapper_allocation_keys) Steps).
- now rewrite(proj2 Mr),(proj2 M).
- clear -Visit;induction Visit;[reflexivity|];rewrite <-IHVisit;destruct H;try reflexivity;try match goal with E:evaluate(_,_) = (_,_) |- _=>exact(proj1(proj2(proj2(evaluate_invariants _ _ _ _ E))))end.
- exact Keep. }
exists en,mid,frame;split;[exact RR|split;[exact Call|split;[exact In|]]].
split.
- destruct Empty as(Sz & Gap & Link & Zero);split;[exact Sz|split;[exact Gap|]].
assert(W:forall a,w2n a+8<=w2n hp ->memory en a=memory s a)by(intros a B;change(memory(state_frame en)a=memory s a);rewrite Frame;exact(Keep a B)).
split;unfold gas_cell in *;rewrite W;first[assumption|rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia].
- assert(Ge:table_heap_frame s en hp stop)by(exact(table_heap_frame_exit s route en hp stop Frame Gr)).
split;[exact(frame_block_tables s en bs pl rows n bo arr tx log builder hp stop G Ge)|exists hp,stop;exact Ge].
Qed.
End Qzdfb.

Module Qzdfc.
Import Base Classical.
Import string.
Import words.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Qz5 Qz1 Qz81 Qze1 Qz1e Qz32b Qz316 Qz330 Qz331 Qz5fe Qz6ce Qz323 Qzd4 Qz5fd.
Import Qz6fa Qz5ff Qz5c0 Qz382 Qz42 Qz173.
Import Parameters.
Import Qz5 Qz18 Qz1 Qz81 Qze1 Qz31e Qz319 Qz3ac Qz333 Qz3ae Qz318 Qz5bd Qz5be Qz5bf Qz317 Qz5c0 Qz382 Qz3b3 Qz5fa Qz5fb Qz331 Qz5fc Qz5fd Qz316 Qz330 Qz5d5 Qz1e Qzd4 Qz2ac.
Import Qz62e Qz5ff Qz5fe Qz323 Qz42.
Import Qz6fa Qz6fc Qz6fb.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz54 Qz3b7 Qz6fd Qzef Qz4a.
Import extra.
Example actual_system_out_bind:system_out_bind=system_route /\system_out_bind=DecCall(strlit "out")One(strlit "process_message_call")[Var Local(strlit "m")]system_out_tail.
Proof. split;reflexivity. Qed.
End Qzdfc.

Module Qzdfd.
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
Import Qz8f2.
Import Qzce6 Qzce7 Qzccc Qz8f3.
Import Qz8dc Qz4f9 Qz8cc Qz4a6 Qz3b7 Qz895 Qzc74.
Import Qz5d5.
Theorem initialized_recipient_before_block input ctxt s0 k call msg lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start system_route call ->has_word call(strlit "m")msg ->lower<=clock call ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
exists target bs,gas_cell call msg 24=panSem.Word target /\FLOOKUP(globals call)(strlit "bs")=Some(ValWord bs) /\w2n target+24<=w2n bs.
Proof.
intros D start Site Msg Cut U P.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
destruct(reached_system_first_read_target start call (proj1 M) Site)as(sys & mid & ex & ef & target & ev & mark & after & Root & Route & _ & _ & _ & Target & _).
destruct(initialized_system_target_before_block input ctxt s0 k sys target D Root Target)as(bs & B & Old).
destruct(system_message_recipient start call msg lower M (declaration_base _ _ _ D) Site U P Cut Msg)as(p & Name & _ & _ & Cell & _).
assert(T:has_word call(strlit "target")target)by(unfold has_word;rewrite(lexical_slot _ _ _ _ (strlit "target") _ _ system_prefix_to_out ltac:(vm_compute;reflexivity) (path_code _ _ (proj1 M) _ _ Root) Route);exact Target).
unfold has_word in Name,T;rewrite T in Name;injection Name as <-.
exists target,bs;split;[exact Cell|split;[|exact Old]].
rewrite(proj2(reached_keeps_key _ _ (proj1 Qzc74.block_pointer_after_init) _ _ _ _ (path_code _ _ (proj1 M) _ _ Root) (eq_refl:keeps_key(strlit "bs")after_init_name (function_body guestFn_process_unchecked_system_transaction)=true) (route_reaches _ _ _ _ _ Route)));exact B.
Qed.
End Qzdfd.

Module Qzdfe.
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
Import Qzdfd Qz8dc Qzdc4 Qzdc5.
Import Qzac9 Qz8e5.
Definition system_recipient_inputs {F}(s:state 64 F)(msg bs:word 64):=
exists ptr,sourceBase<=w2n ptr /\w2n ptr+24<=w2n bs /\gas_cell s msg 24=Word ptr /\gas_cell s msg 32=Word ptr /\
gas_cell s msg 104=Word ptr /\gas_cell s msg 136=Word(n2w 0) /\forall j,7<=j<=10 ->gas_cell s msg (8*j)=Word(n2w 0).
Lemma system_recipient_dispatch_inputs {F}(s:state 64 F)msg bs:system_recipient_inputs s msg bs ->system_dispatch_inputs s msg.
Proof. intros(ptr & L & _ & V & R & _ & _ & Z);split;[exists ptr;auto|exact Z]. Qed.
Lemma system_recipient_inputs_frame {F}(s t:state 64 F)msg bs hp stop:
system_recipient_inputs s msg bs ->table_heap_frame s t hp stop ->w2n msg+176<=w2n hp ->system_recipient_inputs t msg bs.
Proof.
intros(ptr & L & End & V & R & Code & Flag & Z)[_ _ _ _ _ _ _ _ Keep] Fit.
exists ptr;split;[exact L|split;[exact End|]];unfold gas_cell in *.
assert(K:forall off,off+8<=176 ->memory t(msg+n2w off)%w=memory s(msg+n2w off)%w).
{ intros off Small;apply Keep;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia. }
split;[rewrite K by lia;exact V|split;[rewrite K by lia;exact R|split;[rewrite K by lia;exact Code|split;[rewrite K by lia;exact Flag|intros j J;rewrite K by lia;exact(Z j J)]]]].
Qed.
Lemma message_before_frame {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp stop:
active_message_tables s bs pl rows n bo arr tx log builder msg fence first ->table_heap_frame s t hp stop ->w2n msg+176<=w2n hp.
Proof.
intros(h & old & fresh & warm & H & _ & _ & _ & _ & _ & Top & Limit & _) [P _ _ _ _ _ _ _ _].
unfold heap_ptr_at in H;rewrite P in H;injection H as <-;lia.
Qed.
Theorem initialized_system_recipient_inputs input ctxt s0 k wrapper msg lower bs:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start system_route wrapper ->unpaired_releases_from Qz1e.entry_call start lower ->
saved_pair_words Qz1e.entry_call start lower ->lower<=clock wrapper ->has_word wrapper(strlit "m")msg ->
FLOOKUP(globals wrapper)(strlit "bs")=Some(ValWord bs) ->system_recipient_inputs wrapper msg bs.
Proof.
intros D start At U P Time Msg Bs;assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
destruct(system_message_recipient start wrapper msg lower M (declaration_base _ _ _ D) At U P Time Msg)as(ptr & Target & L & _ & V & Rec).
destruct(initialized_recipient_before_block input ctxt s0 k wrapper msg lower D At Msg Time U P)as(v & base & Q & B & End).
rewrite V in Q;injection Q as <-;rewrite Bs in B;injection B as <-.
exists ptr;split;[exact L|split;[exact End|split;[exact V|split;[exact Rec|split;[exact(constructed_system_code_address start wrapper msg ptr lower M (declaration_base _ _ _ D) At U P Time Msg Target)|split;[exact(reached_system_transfer_flag input ctxt s0 k wrapper msg lower D At U P Time Msg)|]]]]]].
intros j J;exact(reached_system_value_word input ctxt s0 k wrapper msg lower j J D At U P Time Msg).
Qed.
End Qzdfe.

Module Qzdff.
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
Theorem initialized_beacon_block_instances input ctxt s0 k sys lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start(function_body guestFn_process_unchecked_system_transaction)sys ->
lower<=clock sys ->unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
exists b first bo arr pl rows n bs,reached Qz1e.entry_call start beacon_call_site b /\
reached beacon_call_site b(function_body guestFn_process_unchecked_system_transaction)first /\
state_frame first=state_frame b /\(first=sys \/after_system_return beacon_args b after_beacon first sys) /\
journal_output_state first bo arr(n2w 0) /\withdrawal_inputs b pl rows n bs /\w2n bs+80<=w2n(block_key_address bs) /\prepared_block_tables first bs pl rows n bo arr.
Proof.
intros D start Sys Cut U P.
destruct(first_beacon_table_groups input ctxt s0 k sys lower D Sys Cut U P)as(b & first & hdr & bo & arr & pl & rows & n & bs & Visit & At & Frame & Which & J & W & KeyEnd & Low & Group & Builder).
pose proof(initialized_system_key_address input ctxt s0 k first _ first D (reached_trans _ _ _ _ _ _ Visit At)(reached_root _ _))as Key.
exists b,first,bo,arr,pl,rows,n,bs;exact(conj Visit(conj At(conj Frame(conj Which(conj J(conj W(conj (proj1(proj2 Group))(prepare_block_instances b first hdr bs pl rows n bo arr Frame W Group KeyEnd Low Key J Builder)))))))).
Qed.
End Qzdff.
