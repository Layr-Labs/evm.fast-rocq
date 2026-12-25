From Candidate Require Import ProofBatch0044 ProofBatch0075 ProofBatch0057 ProofBatch0025 ProofBatch0035 ProofBatch0000 ProofBatch0029 ProofBatch0004 ProofBatch0007 ProofBatch0021 ProofBatch0013 ProofBatch0006 ProofBatch0002 ProofBatch0036 ProofBatch0023 ProofBatch0030 ProofBatch0001 ProofBatch0022 ProofBatch0011 ProofBatch0031 ProofBatch0014 ProofBatch0065 ProofBatch0043 ProofBatch0024 ProofBatch0038 ProofBatch0041 ProofBatch0039 ProofBatch0034 ProofBatch0010 ProofBatch0064 ProofBatch0040 ProofBatch0056 ProofBatch0055 ProofBatch0073 ProofBatch0003 ProofBatch0059 ProofBatch0069 ProofBatch0012 ProofBatch0027 ProofBatch0053 ProofBatch0054 ProofBatch0058 ProofBatch0009 ProofBatch0070 ProofBatch0005 ProofBatch0037 ProofBatch0063 ProofBatch0042 ProofBatch0048 ProofBatch0052 ProofBatch0071 ProofBatch0050 ProofBatch0051 ProofBatch0067 ProofBatch0068 ProofBatch0032 ProofBatch0045 ProofBatch0072 ProofBatch0061 ProofBatch0028 ProofBatch0060 ProofBatch0049 ProofBatch0008 ProofBatch0016 ProofBatch0026 ProofBatch0033 ProofBatch0020 ProofBatch0046 ProofBatch0047.
From Galette Require Base Classical.
From Galette.HOL.src.n_bit Require words alignment.
From Galette.HOL.src.string Require string.
From Galette.HOL.src.finite_maps Require finite_map alist.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.cakeml.pancake Require panLang.
From Galette.cakeml.pancake.semantics Require panSem panProps.
From InitE.Guest Require Ast.
From InitE.InitE Require SourceSemantics Parameters SourceAllocation.
From Galette.cakeml.semantics.ffi Require ffi.
From Galette.HOL.src.list.src.list Require extra.
From Galette.HOL.src.n_bit.words Require lemmas.
From Galette.cakeml.compiler.encoders.asm Require asm.
From Galette.HOL.src.list.src Require list extra.
From Galette.HOL.src.coretypes Require option.

Module Qz1880.
Import Qz8b8.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz187e Qzf4f Qzf4a Qz325 Qz46d Qzf50 Qz1e Qz3b8 Qz81 Qze1 Qz2ac Qz18 Qz5 Qz3 Qz1b3 Qz1b0 Qz1 Qzd4 Qz4f Qz54 Qz1af Qz1a9 Qz4a Qz3b7 Qz4ff Qzf46 Qz2e5 Qzf Qz1b4 Qz8b1 Qz3de Qz23 Qz2c2 Qzf49 Qz187f Qz17c Qz3e4 Qzf51 Qze3 Qz1da.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import Qz1374 Qz3d1 Qz3cb Qz89d Qz3b9 Qz86a Qz3be Qz8b1 Qz3d2.
Import Qz1877 Qz465 Qz31b Qz5d5 Qz1873 Qz323 Qzf2 Qz1874 Qz630 Qz17a Qz467.

Import Qz46a Qz46b Qz44a Qz31e Qz46c Qz1875 Qz148 Qz1876 Qz46d Qz458 Qz318 Qz45c Qz12a6 Qz6b4 Qz60f Qze82 Qze78 Qz1b0 Qz8c Qz44f Qz2e5 Qz81 Qz740 Qz1732 Qz1870 Qz321 Qzde Qz4d Qz2b5.
Local Example root_start_cap:
excludes_site sp_unsafe neutral Qz321.start_call=true /\check_live false Qz321.start_call=true /\directly_safe Qz321.start_call.
Proof. vm_compute;repeat split;reflexivity. Qed.
Local Example epilogue_cursor_keys:
forallb(fun k=>call_global_check k(preserves_key k 18)Qz46d.epilogue_call)
[strlit "scratch_ptr";strlit "frame_mem_ptr";strlit "cur_cont"]=true.
Proof. vm_compute;reflexivity. Qed.
Theorem driver_initial_cursor {F}(start head:state 64 F):
code start=guest_table ->reached Qz1e.entry_call start driver head ->ordered_record_globals(globals head).
Proof.
intros C At;destruct(timed_driver_startup_cutoff _ _ C At)as(x & y & _ & _ & Xt & Run & End).
destruct(timed_prepared_scratch_cap start x C Xt)as(rec & Cur & Order).
pose proof(path_code _ _ C _ _ Xt)as Cx;destruct root_start_cap as(Ex & Live & Safe).
rewrite(f_equal snd End:globals head=globals y);exists rec;split.
- rewrite(run_keeps_key _ _ (proj2 active_writer_table)(Qz321.start_call,x) Cx eq_refl _ _ Run);exact Cur.
- exact(cap_run Qz321.start_call x y (w2n rec) None Cx Ex Live Safe Order Run I).
Qed.

Lemma finish_entry_cursor_key {F}(s fin:state 64 F) key:
List.In key [strlit "scratch_ptr";strlit "frame_mem_ptr";strlit "cur_cont"] ->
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
{ pose proof epilogue_cursor_keys as All;rewrite forallb_forall in All.
exact(full_globals_sound key _ (preserves_key_sound key 18)Qz46d.epilogue_call(All key Key)mid ep None Cm Run). }
rewrite Same.
change(FLOOKUP(globals(state_frame mid))key=FLOOKUP(globals s)key);now rewrite Frame.
Qed.
End Qz1880.

Module Qz1881.
Import Qz8ad.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz1e Qz5d5 Qz1873 Qz89d Qz1874 Qz6f9 Qz6f8 Qz81 Qze1 Qze3 Qz63 Qz23 Qz450 Qz1b4 Qz1b3 Qz2e5 Qzf46 Qz2e2 Qzf4a Qz325 Qzf4f Qz465 Qz46d Qzf50 Qzf42 Qzf3d Qz3b7 Qz4ff Qz330 Qz316 Qz466 Qz469 Qz54 Qz18 Qz2ac Qz5 Qz3 Qz3b8 Qz3e4 Qz323 Qz1da Qz31b Qz463 Qzd4 Qz1 Qz8c Qz8b1 Qzf Qz55 Qz17c Qz3e7.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import alignment.
Import Qz6e0 Qz2e0 Qzde Qz6f5 Qz4a Qz2c2 Qz4f Qz1877 Qz187d Qz630 Qz3de Qz1880 Qze5c Qz1870 Qz321 Qz323 Qz6f9 Qz1732 Qz8b4.
(* The guard only asks about an allocated frame while run_frames is about to execute its body. *)
Definition saved_words_check (sp fp:word 64):=(w2n sp<=?scratchEnd)&&aligned 3 sp&&frame_order_check sp fp.
Definition executing_record {F}(s:state 64 F):=exists ev rec,
active_child s ev /\FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) /\
frame_record ev /\scratchStart<=w2n rec /\w2n rec+104<=w2n ev /\
(gas_cell s rec 16=Word(n2w 0) \/saved_words_check(load_table(memory s)rec 48)(load_table(memory s)rec 56)=true).
Definition executing_frame_records {F}(start:state 64 F):=forall lower,
unpaired_releases_from Qz1e.entry_call start(lower+1) ->saved_pair_words Qz1e.entry_call start(lower+1) ->
forall head pre,reached Qz1e.entry_call start driver head ->Qzf46.driver_prefix head pre ->
enters_loop frame_guard pre=true ->lower+1<=clock pre ->executing_record pre.
Lemma saved_words_valid sp fp:saved_words_check sp fp=true ->
w2n sp<=scratchEnd /\aligned 3 sp /\safe_frame_mark sp fp.
Proof. unfold saved_words_check;rewrite !andb_true_iff,N.leb_le,frame_order_exact;tauto. Qed.
End Qz1881.

Module Qz1882.
Import Qzd4.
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
Import Qz1e Qze5c Qz1870 Qz5d5 Qz17c Qz3e4 Qz321 Qz2e5 Qz81 Qze1 Qz3 Qz5 Qz23 Qz3de Qz450 Qz18 Qzde Qz326 Qz1da Qz8b1 Qze3 Qz54 Qz1b4 Qz1b3.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import Qz1881 Qz1874 Qz60b Qzf Qzf46 Qz740.
Theorem driver_record_geometry input ctxt s0 k lower head ev rec:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1e.entry_call start(lower+1) ->saved_pair_words Qz1e.entry_call start(lower+1) ->
reached Qz1e.entry_call start driver_body head ->lower<=clock head+1 ->
active_child head ev ->FLOOKUP(globals head)(strlit "cur_cont")=Some(ValWord rec) ->
frame_record ev /\scratchStart<=w2n rec /\w2n rec+104<=w2n ev.
Proof.
intros D start U P At Time Ev Cur.
assert(C:code start=guest_table)by exact(evaluate_decls_functions _ guestAst s0 D).
destruct(timed_driver_startup_cutoff _ _ C At)as(x & y & Cl & _ & Xt & Call & End).
assert(Cx:=path_code _ _ C _ _ Xt).
assert(Eq:globals head=globals y)by exact(f_equal snd End).
unfold active_child in Ev;rewrite Eq in Ev,Cur.
rewrite(run_keeps_key _ _ (proj1 active_writer_table)(Qz321.start_call,x) Cx eq_refl _ _ Call)in Ev.
rewrite(run_keeps_key _ _ (proj2 active_writer_table)(Qz321.start_call,x) Cx eq_refl _ _ Call)in Cur.
destruct(initialized_launch_record input ctxt s0 k lower x ev D U P Xt ltac:(lia) Ev)as(r & Fr & Ptr & Low & Gap).
change(FLOOKUP(globals x)(strlit "cur_cont")=Some(ValWord rec))in Cur;rewrite Cur in Ptr;injection Ptr as <-;auto.
Qed.

Lemma executing_record_globals_memory {F}(s t:state 64 F):
memory t=memory s ->globals t=globals s ->executing_record s ->executing_record t.
Proof.
intros M G(ev & rec & E & R & Fr & Lo & Gap & Valid);exists ev,rec;unfold active_child,gas_cell in *;now rewrite M,G.
Qed.

Theorem executing_record_seed input ctxt s0 k lower head:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1e.entry_call start(lower+1) ->saved_pair_words Qz1e.entry_call start(lower+1) ->
reached Qz1e.entry_call start driver head ->lower<=clock head+1 ->root_structure head ->executing_record(initial_frames head).
Proof.
intros D start U P At Time(ev & rec & Ev & Cur & Tag).
destruct(driver_record_geometry input ctxt s0 k lower head ev rec D U P At Time Ev Cur)as(Fr & Lo & Gap).
apply(executing_record_globals_memory head _ eq_refl eq_refl).
exists ev,rec;exact(conj Ev(conj Cur(conj Fr(conj Lo(conj Gap(or_introl Tag)))))).
Qed.

Definition executing_record_steps {F}(start:state 64 F) lower:=forall head x y,
reached Qz1e.entry_call start driver head ->Qzf46.driver_prefix head x ->
enters_loop frame_guard x=true ->evaluate(frame_iteration,dec_clock x)=(None,y) ->enters_loop frame_guard y=true ->
lower<=clock y ->executing_record x ->executing_record y.

Theorem seeded_executing_records input ctxt s0 k:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
timed_driver_meter start ->
(forall lower,unpaired_releases_from Qz1e.entry_call start(lower+1) ->saved_pair_words Qz1e.entry_call start(lower+1) ->
executing_record_steps start(lower+1)) ->executing_frame_records start.
Proof.
intros D start Roots Next lower U P head pre At Prefix;induction Prefix as[|x y Past IH On Step];intros Active Time.
- assert(T:lower+1<=clock head+1)by(change(lower+1<=clock head)in Time;lia).
destruct(Roots (lower+1) U P head T At)as(n & Credit).
exact(executing_record_seed input ctxt s0 k lower head D U P At ltac:(lia)(singleton_meter_structure head n Credit)).
- apply(Next lower U P head x y At Past On Step Active Time).
apply IH;[exact On|];pose proof(evaluate_clock _ _ _ _ Step)as T;change(clock y<=clock x-1)in T;lia.
Qed.
End Qz1882.

Module Qz1883.
Import Qz5.
Import Qz6f5.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import SourceSemantics Parameters.
Import Qz1881 Qz2ec Qz3bf Qz1bd Qz4a Qzde Qz8b1 Qzd4 Qz2ac Qz18.
Open Scope N_scope.

Lemma executing_inside_frame {F}(s t:state 64 F):
executing_record s ->(forall ev,active_child s ev ->frame_record ev ->inside_frame_effect s t ev) ->
executing_record t.
Proof.
intros (ev & rec & E & R & Fr & Lo & Gap & Valid) Eff.
destruct(Eff ev E Fr)as(Ev & Cur & Cells).
assert(K:forall off,off<104 ->gas_cell t rec off=gas_cell s rec off).
{ intros off Bound;apply Cells;left;rewrite frame_slot_offset by(pose proof(w2n_lt ev);lia);lia. }
exists ev,rec;unfold active_child in *;rewrite Ev,Cur.
split;[exact E|split;[exact R|split;[exact Fr|split;[exact Lo|split;[exact Gap|]]]]].
destruct Valid as[Tag|Safe].
- left;now rewrite K by lia.
- right;unfold load_table in *;change(saved_words_check(theWord(gas_cell t rec 48))(theWord(gas_cell t rec 56))=true).
now rewrite !K by lia.
Qed.




Import Classical.
Import panProps.
Import Qze63 Qz1882 Qz2ee Qz2c2 Qz3c9 Qz3c8 Qz1 Qz3cc Qz2ed Qz1b3 Qz1b0 Qz1a9 Qz54.
Local Opaque evaluate guest_table guestAst.
Lemma executing_exception_body {F}(s t:state 64 F) err rv:
mapped s ->empty_word s ->executing_record s ->has_word s(strlit "err")err ->
evaluate(exception_fn,s)=(Some(panSem.Return rv),t) ->executing_record t.
Proof.
intros M Empty (ev & rec & E & R & Fr & Lo & Gap & Valid) Err Run.
destruct(exception_frame_keys s t ev rec err rv [strlit "ev";strlit "cur_cont"] eq_refl
M Empty E R Fr Gap Err Run)as(Keys & Cells).
assert(K:forall off,off<104 ->off<>32 ->gas_cell t rec off=gas_cell s rec off).
{ intros off Bound Other;apply Cells;split.
- intros i I Eq;assert(Small:i<280)by(cbn [List.In] in I;intuition lia).
destruct Fr as(_ & Hi & _);change(w2n ev+280<=2965299200)in Hi.
apply(f_equal w2n)in Eq;rewrite !frame_slot_offset in Eq by(change(dimword 64)with 18446744073709551616;lia);lia.
- intro Eq;apply(f_equal w2n)in Eq;rewrite !frame_slot_offset in Eq by(pose proof(w2n_lt ev);lia);lia. }
exists ev,rec;unfold active_child in *;rewrite !Keys by(cbn;auto).
split;[exact E|split;[exact R|split;[exact Fr|split;[exact Lo|split;[exact Gap|]]]]].
destruct Valid as[Tag|Safe].
- left;now rewrite K by lia.
- right;unfold load_table in *;change(saved_words_check(theWord(gas_cell t rec 48))(theWord(gas_cell t rec 56))=true).
now rewrite !K by lia.
Qed.





Import Qz1e Qzf46 Qz740 Qz81 Qze1 Qze3 Qzf Qz3de Qz1b4 Qz2e5 Qz1da Qz23 Qz10 Qzc.
End Qz1883.

Module Qz1884.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz17c Qz467.
Open Scope N_scope.
Definition preserves_empty_key (f:funname):=negb(bool_decide(f=strlit "main") || bool_decide(f=strlit "evm_init")).
Example empty_key_call_graph:List.forallb(entry_ok(strlit "evm_empty")preserves_empty_key)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma creation_prefix_empty {F}(s t:state 64 F) r:code s=guest_table ->evaluate(creation_finish_prefix,s)=(r,t) ->
FLOOKUP(globals t)(strlit "evm_empty")=FLOOKUP(globals s)(strlit "evm_empty").
Proof. intros Code Run;exact(run_keeps_key _ _ empty_key_call_graph (creation_finish_prefix,s) Code eq_refl r t Run). Qed.
End Qz1884.

Module Qz1885.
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

Import Qz1875 Qz6b4 Qz60f Qz456 Qz458 Qz2df Qze78 Qze82 Qz45c Qz319 Qz2b5.
Import Qz1883 Qz1882 Qz1881 Qz2c8 Qz17b ProtectedGlobal Qz2ec Qz3bf Qzde Qz8b1.
Definition record_offsets_ok:list N:=[0;8;16;24;32;40;48;56;64;72;80;88;96;104;112;120;128;136;144;152;160;168;176;184;192;200;208;216;224;232;240;248;256;264;272].
Definition record_leaf p:=frame_writes(fun _=>false)record_offsets_ok p &&Qz17b.checked_writes p &&
globals_check(strlit "cur_cont")(fun _=>false)p.
Fixpoint record_callee fuel f:bool:=if bool_decide(f=strlit "stack_pop") then true else match FLOOKUP guest_table f with Some(_,(p,_))=>
match fuel with O=>record_leaf p |S d=>invariant_check record_leaf(record_callee d)p end|None=>false end.


Import Qz4b5 Qz190 Qz4c6 Qz3d2 Qz149 Qzd4.
Local Opaque dispatcher.
Section Sound.
Context {F:Type}(root:prog 64)(start:state 64 F).
Hypothesis Map:mapped start.
Let Code:=proj1 Map.
Local Lemma same_record (x y:state 64 F):memory_globals y=memory_globals x ->@executing_record F x ->executing_record y.
Proof. intro Eq;exact(executing_record_globals_memory x y (f_equal fst Eq)(f_equal snd Eq)). Qed.
Local Lemma record_leaf_sound p:record_leaf p=true ->preserves_phrase root start executing_record p.
Proof.
intros Check s r t At Rec Run Flow;unfold record_leaf in Check;rewrite !andb_true_iff in Check;destruct Check as((Wr & Valid) & Cur).
pose proof(path_code _ _ Code _ _ At)as C.
assert(NoG:forall key,@global_env key F (fun _=>false))by(intros key f H;discriminate H).
apply(executing_inside_frame s t Rec);intros ev Active Fr;split.
- exact(globals_check_sound _ _ (NoG _) p (writes_keep_pointer _ _ _ Wr) s t r C Run).
- split;[exact(globals_check_sound _ _ (NoG _) p Cur s t r C Run)|].
intros a Out;destruct Fr as(_ & Hi & _);change(w2n ev+280<=2965299200)in Hi.
assert(Sep:forall i,List.In i record_offsets_ok ->a<>(ev+n2w i)%w).
{ intros i I;apply separated_live_slot;[exact Out|change(dimword 64)with 18446744073709551616;lia|].
cbv [record_offsets_ok List.In] in I;intuition lia. }
pose proof(frame_slots_separate p s ev _ _ a C Active (NoG _) ltac:(intros f vs b ls rt H;discriminate H) Wr Sep)as Safe.
exact(run_memory_cell p s a C Safe (p,s)(reached_root _ _) Valid r t Run).
Qed.
Local Lemma pop_record site args:preserves_invocation root start executing_record site(strlit "stack_pop")args.
Proof.
intros s b ls rt r z At Rec Enter Run Flow;pose proof(path_mapped _ _ _ _ Map At)as M.
destruct Enter as(vs & _ & L & _);pose proof(mapped_body _ _ _ _ _ _ _ _ _ (proj1 M) stack_lookup L)as ->.
set(en:=set_locals ls(dec_clock s)) in *.
assert(Re:executing_record en)by(exact(executing_record_globals_memory s en eq_refl eq_refl Rec)).
destruct r as[[| | | |v|tag exn|evt]|];try contradiction.
- apply(executing_inside_frame en z Re);intros ev E Fr.
destruct(gas_cell en ev 16)as[sp]eqn:S.
pose proof(scalar_frame_access en ev 16 M Fr ltac:(vm_compute;reflexivity) eq_refl)as D.
destruct(stack_pop_frame en z ev sp v E (frame_slot_read en ev 16 sp E D S) Run)as(G & _ & Mem).
split;[now rewrite G|split;[now rewrite G|]];intros a Out;apply Mem;apply separated_live_slot;[exact Out| |lia].
destruct Fr as(_ & Hi & _);change(w2n ev+280<=2965299200)in Hi;change(dimword 64)with 18446744073709551616;lia.
- exact(same_record en z (pop_exception_memory en z tag exn (proj1 M) Run) Re).
Qed.
Local Lemma record_call fuel site f args:record_callee fuel f=true ->calls_here site f args ->
preserves_invocation root start executing_record site f args.
Proof.
revert site f args;induction fuel as[|fuel IH];intros site f args Good Here;cbn[record_callee]in Good;
destruct(bool_decide(f=strlit "stack_pop"))eqn:Pop in Good.
1,3:apply bool_decide_spec in Pop;subst f;apply pop_record.
all:destruct(FLOOKUP guest_table f)as[[ps [body sh]]|]eqn:Fn in Good;[|discriminate Good];
intros s b ls rt r z At Prior Enter Run Flow;pose proof(path_code _ _ Code _ _ At)as C;
pose proof(entry_reached _ _ _ _ _ _ _ _ _ At Here Enter)as Inside;
destruct Enter as(vs & _ & L & _);pose proof(mapped_body _ _ _ _ _ _ _ _ _ C Fn L)as ->.
- exact(record_leaf_sound body Good _ r z Inside Prior Run ltac:(destruct r;exact Flow || contradiction)).
- exact(invariant_check_sound root start executing_record same_record _ _ record_leaf_sound IH body Good _ r z Inside Prior Run ltac:(destruct r;exact Flow || contradiction)).
Qed.
End Sound.





Import Qz1884 Qz1bd Qz1b3 Qz1b0 Qz3cc Qz2ee Qz2c2.
End Qz1885.

Module Qz1886.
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
Import Qz8c Qz190 Qz4c6 Qz473 Qze66 Qz4c0 Qz4b7 Qzd4 Qz4a.
Import Qze6e Qze6d Qze67 Qz4c4.
Import Qzf23 Qzf24 Qzf21 Qze6f Qzde Qz68.
Import Qz3d2 Qzf22 Qzf27 Qzf63 Qz3c9 Qz4e8 Qz8b4.
Import Qzfb1 Qz1881 Qz1882 Qz6f5 Qz8b1 Qz2ec Qz3e4.
Local Opaque evaluate guest_table guestAst.
Theorem push_continuation_cells {F}(s t:state 64 F) ev rec r:
mapped s ->frame_record ev ->active_child s ev ->w2n rec+104<=w2n ev ->placed_stack s ev ->
stack_beside_rec s ev rec ->
(forall top,FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord top) ->w2n top<=w2n rec) ->
(forall v,FLOOKUP(locals s)(strlit "v")=Some v ->N.of_nat(List.length(flatten v))<=4) ->
evaluate(function_body guestFn_stack_push,s)=(r,t) ->finish_or_error r ->
forall off,off<64 ->gas_cell t rec off=gas_cell s rec off.
Proof.
intros M Fr Ev Gap (base & sp & cap & fp & top & B & Sp & Cap & Size & Limit & Low & High & Hptr & Bottom & Floor & Ordered & Top)
(b & c & B' & C' & Side) Cursor Width Run Flow off Small.
rewrite B in B';injection B' as <-;rewrite Cap in C';injection C' as <-.
assert(Ceiling:=Cursor top Hptr).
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
Theorem push_executing_record {F}(s t:state 64 F)r:
mapped s ->executing_record s ->
(forall ev rec,active_child s ev ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->
placed_stack s ev /\stack_beside_rec s ev rec /\forall top,FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord top) ->w2n top<=w2n rec) ->
(forall v,FLOOKUP(locals s)(strlit "v")=Some v ->N.of_nat(List.length(flatten v))<=4) ->
evaluate(function_body guestFn_stack_push,s)=(r,t) ->finish_or_error r ->executing_record t.
Proof.
intros M (ev & rec & E & R & Fr & Lo & Gap & Valid) Sites Width Run Flow.
destruct(Sites ev rec E R)as(Stack & Beside & Cursor).
pose proof(push_continuation_cells s t ev rec r M Fr E Gap Stack Beside Cursor Width Run Flow)as K.
destruct active_writer_table as(EvKeys & CurKeys).
exists ev,rec;unfold active_child in *.
rewrite(run_keeps_key _ _ EvKeys (function_body guestFn_stack_push,s)(proj1 M) eq_refl _ _ Run),
(run_keeps_key _ _ CurKeys (function_body guestFn_stack_push,s)(proj1 M) eq_refl _ _ Run).
split;[exact E|split;[exact R|split;[exact Fr|split;[exact Lo|split;[exact Gap|]]]]].
destruct Valid as[Tag|Safe];[left;now rewrite K by lia|right].
unfold load_table in *;change(saved_words_check(theWord(gas_cell t rec 48))(theWord(gas_cell t rec 56))=true).
now rewrite !K by lia.
Qed.
End Qz1886.

Module Qz1887.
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
Import Qz8c Qz190 Qz4c6 Qze66 Qz4c0 Qzd4.
Import Qze67 Qze6a Qze68 Qz173 Qz479 Qz31e Qze50 Qzdf7 Qz473 Qz2ac Qz120 Qzdb Qze1.
Import Qze6b Qz4eb Qz4e9 Qzf2 Qz4b7 Qz63 Qz2c0 Qz4a.
Import Qz55 Qz4c4 Qz4be Qz4b9 Qze6d Qze6e Qz4bf Qz4bd Qz4bc Qz50 Qz51 Qz3d2 Qz149.
Import Qze6f Qz1596 Qze91.
Import Qz1597 Qze72 Qzf24 Qzf23 Qzf64.
Import Qzfb1 Qz1886 Qz1881 Qz1882.
Lemma push_preserves_bank {F}(s t:state 64 F)child rec r:
mapped s ->frame_record child ->active_child s child ->placed_stack s child ->bank_excludes_record s child rec ->
(forall v,FLOOKUP(locals s)(strlit "v")=Some v ->N.of_nat(List.length(flatten v))<=4) ->
evaluate(function_body guestFn_stack_push,s)=(r,t) ->finish_or_error r ->bank_excludes_record t child rec.
Proof.
intros M Fc Ev (base & sp & cap & fp & top & B & S & C & Size & Limit & Low & Gap & Hi & Lo & Floor & Ordered & Top)
(base' & cap' & top' & B' & C' & Hi' & Below & Apart) Width Run Flow.
rewrite B in B';injection B' as <-;rewrite C in C';injection C' as <-;rewrite Hi in Hi';injection Hi' as <-.
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction Flow.
- destruct(N.lt_ge_cases(w2n sp)(w2n cap))as[Room|Full].
+ destruct(room_push_bank_fields s t child base sp cap fp top rv M Fc Ev B S C Room (proj2 Limit) Low Gap Hi Lo Floor Ordered Top Width Run)as(Gl & Bt & Ct).
exists base,cap,top;rewrite Gl;auto 8.
+ destruct(N.lt_ge_cases(w2n cap)1024)as[Grow|Max].
* destruct(grown_push_above_and_fields s t child sp cap fp top rv M Fc Ev S C Hi Lo Floor Ordered ltac:(lia) ltac:(lia) Width Run)as(_ & New).
destruct(New Top)as(ns & Bn & Height & Cn & NewLow & Span & Fpn & Topn & NewOrder).
assert(Sz:w2n(n2w(increase_capacity cap):word 64)=increase_capacity cap)by(rewrite w2n_n2w,N.mod_small;[reflexivity|unfold increase_capacity;change(dimword 64)with 18446744073709551616;lia]).
exists ns,(n2w(increase_capacity cap)),ns;split;[exact Bn|split;[exact Cn|split;[exact Topn|rewrite Sz;split;[lia|left;lia]]]].
* destruct(full_stack_exit s t child sp cap _ M Fc Ev S C Max Full Run)as([Bad|Bad] & _);discriminate Bad.
- change(tag=strlit "EvmErr")in Flow;subst tag;destruct(caught_stack_push s t child sp cap ex M Fc Ev S C Size (proj2 Limit) Run)as(_ & _ & Eq).
apply(bank_exclusion_data s t child rec Eq);exists base,cap,top;auto 8.
Qed.

Lemma bank_supplies_push {F}(s:state 64 F)ev rec:bank_excludes_record s ev rec ->
stack_beside_rec s ev rec /\forall top,FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord top) ->w2n top<=w2n rec.
Proof.
intros(base & cap & top & B & C & T & Cursor & Side);split.
- exists base,cap;split;[exact B|split;[exact C|lia]].
- intros actual A;rewrite T in A;now injection A as <-.
Qed.
End Qz1887.

Module Qz1888.
Import Qz68 Qz4e8.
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
Import Qzdde Qz3c8.
Import Qz8c Qz190 Qz4c6 Qze66 Qz4c0 Qz4b7 Qzd4 Qz4a.
Import Qze67 Qze6a Qze68 Qz173 Qz479 Qz31e Qze50 Qzdf7 Qz473 Qz2ac Qz120 Qzdb Qze1.
Import Qze6b Qze6c Qz2ee Qz2c2 Qz1a9 Qze65 Qz10 Qzc Qz477 Qz55.
Import Qze72 Qze73 Qze6f Qze71.
Local Opaque guest_table guestAst evaluate dispatcher.
Import Qzf02 Qz4f6.
Import Qzf21 Qzf22 Qzf25 Qze93.
Import Qzf64 Qzf26.
Import Qz1596 Qz1597 Qz1598 Qz1599.
Import Qz1887 Qz1886 Qz1881 Qz1882 Qz1885.
Local Lemma scalar_keeps_bank {F}(s t:state 64 F) ev rec offsets:
(forall i,List.In i offsets ->i<280 /\i<>8 /\i<>232) ->
FLOOKUP(globals t)(strlit "scratch_ptr")=FLOOKUP(globals s)(strlit "scratch_ptr") ->
(forall a,(forall i,List.In i offsets ->a<>(ev+n2w i)%w) ->memory t a=memory s a) ->
bank_excludes_record s ev rec ->bank_excludes_record t ev rec.
Proof.
intros Off Key Cells (base & cap & top & B & C & T & Rest).
assert(H:forall j,List.In j [8;232] ->gas_cell t ev j=gas_cell s ev j).
{ intros j J;unfold gas_cell;apply Cells;intros i I Eq;destruct(Off i I)as(L & I8 & I232).
apply offset_equal in Eq;destruct J as[<-|[<-|[]]];change(dimword 64)with 18446744073709551616 in *;lia. }
exists base,cap,top;rewrite !H by(cbn;auto);now rewrite Key.
Qed.
Lemma slot_bank {F}(s t:state 64 F)f args p ls rt ev rec r:
member_name mark_slot_helpers f=true ->mapped s ->active_child s ev ->Qz81.entry_call s f args p ls rt ->
evaluate(p,set_locals ls(dec_clock s))=(r,t) ->bank_excludes_record s ev rec ->bank_excludes_record t ev rec.
Proof.
intros Name M Ev Enter Run;apply(scalar_keeps_bank s t ev rec mark_safe_slots).
- intros i [<-|[<-|[<-|[<-|[]]]]];lia.
- destruct Enter as(vs & _ & L & _);rewrite(proj1 M)in L.
pose proof((proj1(forallb_forall _ _))placed_slot_keys (strlit "scratch_ptr") (or_introl eq_refl))as K.
exact(preserves_key_sound _ 5 f ((proj1(forallb_forall _ _))K f (member_name_in _ _ Name)) vs p ls rt L (set_locals ls(dec_clock s)) t r (proj1 M) Run).
- destruct mark_slot_programs as(Calls & Globals);pose proof Enter as(vs & _ & L & _);rewrite(proj1 M)in L.
pose proof(slot_calls_checked _ _ Calls f vs p ls rt Name L)as Check.
intros addr Away;set(en:=set_locals ls(dec_clock s))in *.
pose proof(frame_slots_separate p en ev _ _ addr (proj1 M) Ev(slot_globals_checked _ _ Globals)(slot_calls_checked _ _ Calls)Check Away)as Foot.
exact(run_memory_cell p en addr (proj1 M) Foot (_,_) (reached_root _ _) (Qz17b.checked_callee _ _ _ _ _ _ (proj1 M)Enter) r t Run).
Qed.
Lemma pop_bank {F}(s t:state 64 F)ev rec r:
mapped s ->active_child s ev ->frame_record ev ->evaluate(function_body guestFn_stack_pop,s)=(r,t) ->
finish_or_error r ->bank_excludes_record s ev rec ->bank_excludes_record t ev rec.
Proof.
intros M E Fr Run Flow B;destruct r as[[| | | |rv|tag ex|evt]|];try contradiction Flow.
- destruct(active_frame_read s ev 16 M Fr E ltac:(lia) eq_refl)as(sp & Read).
destruct(stack_pop_frame s t ev sp rv E Read Run)as(G & _ & Cells).
apply(scalar_keeps_bank s t ev rec [16]);[intros i[<-|[]];lia|now rewrite G|intros a Away;apply Cells;apply Away;cbn;auto|exact B].
- exact(bank_exclusion_data s t ev rec (pop_exception_memory s t tag ex (proj1 M)Run) B).
Qed.
End Qz1888.

Module Qz1889.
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
Import Qzdde Qz3c8.
Import Qz8c Qz190 Qz4c6 Qze66 Qz4c0 Qz4b7 Qzd4 Qz4a.
Import Qze67 Qze6a Qze68 Qz173 Qz479 Qz31e Qze50 Qzdf7 Qz473 Qz2ac Qz120 Qzdb Qze1.
Import Qze6b Qze6c Qz2ee Qz2c2 Qz1a9 Qze65 Qz10 Qzc Qz477 Qz55.
Import Qze72 Qze73 Qze6f Qze71.
Local Opaque guest_table guestAst evaluate dispatcher.
Import Qzf02 Qz4f6.
Import Qzf21 Qzf22 Qzf25 Qze93.
Import Qzf64 Qzf26.
Import Qz1596 Qz1597 Qz1598 Qz1599.
Import Qz1887 Qz1888 Qz1886 Qz1881 Qz1882 Qz1885.
Local Example scalar_helpers_checked:forallb(record_callee 4)mark_slot_helpers=true.
Proof. vm_compute;reflexivity. Qed.
Definition executing_stack_words {F}(s:state 64 F) ev rec:=startup_stack s ev rec /\bank_excludes_record s ev rec /\executing_record s.
Lemma executing_stack_writer {F} stmt (s:state 64 F) ev rec:
mapped s ->frame_record ev ->forall site f args,stack_effect f=true ->calls_here site f args ->
preserves_invocation stmt s (fun x=>executing_stack_words x ev rec) site f args.
Proof.
intros M Fr.
intros site f args Check Here x p ls rt o z Visit ((Ex & Cur & Empty & St) & Bx & Px) Enter Body Good;pose proof(path_mapped _ _ _ _ M Visit)as Mx.
pose proof Enter as(vs & _ & L & _);rewrite(proj1 Mx)in L.
assert(KeysZ:forall k,List.In k (map strlit ["ev";"cur_cont";"evm_empty"]) ->FLOOKUP(globals z)k=FLOOKUP(globals x)k).
{ intros k In;pose proof((proj1(forallb_forall _ _))effect_handler_keys k In)as Ks.
exact(preserves_key_sound k 7 f ((proj1(forallb_forall _ _))Ks f(effect_member f Check)) vs p ls rt L (set_locals ls(dec_clock x)) z o (proj1 Mx) Body). }
split.
{ split;[unfold active_child;rewrite KeysZ by(cbn;auto);exact Ex|split;[rewrite KeysZ by(cbn;auto);exact Cur|split]].
- destruct Empty as(w & W);exists w;rewrite KeysZ by(cbn;auto);exact W.
- unfold stack_effect in Check;repeat rewrite orb_true_iff in Check;destruct Check as[[Slot|Pop]|Push].
+ exact(slot_helper_placed x z f args p ls rt ev o Slot Mx Ex St Enter Body).
+ apply bool_decide_spec in Pop;subst f.
assert(D:FLOOKUP guest_table(strlit "stack_pop")=Some([],(function_body guestFn_stack_pop,Comb[One;One;One;One])))by(vm_compute;reflexivity).
pose proof Enter as(vv & _ & Look & _);pose proof(mapped_body _ _ _ _ _ _ _ _ _ (proj1 Mx) D Look)as ->.
exact(stack_pop_placed (set_locals ls(dec_clock x)) z ev o Mx Fr Ex St Body Good).
+ apply bool_decide_spec in Push;subst f;destruct(stack_push_entry_width x args p ls rt (proj1 Mx) Enter)as(-> & Width);exact(stack_push_placed (set_locals ls(dec_clock x)) z ev o Mx Fr Ex St Width Body Good). }
unfold stack_effect in Check;repeat rewrite orb_true_iff in Check;destruct Check as[[Slot|Pop]|Push].
- split;[exact(slot_bank x z f args p ls rt ev rec o Slot Mx Ex Enter Body Bx)|].
exact(Qz1885.record_call stmt s M 4 site f args
((proj1(forallb_forall _ _))scalar_helpers_checked f (member_name_in _ _ Slot)) Here x p ls rt o z Visit Px Enter Body Good).
- apply bool_decide_spec in Pop;subst f;split.
+ assert(D:FLOOKUP guest_table(strlit "stack_pop")=Some([],(function_body guestFn_stack_pop,Comb[One;One;One;One])))by(vm_compute;reflexivity).
pose proof Enter as(vv & _ & Look & _);pose proof(mapped_body _ _ _ _ _ _ _ _ _ (proj1 Mx) D Look)as ->.
exact(pop_bank (set_locals ls(dec_clock x)) z ev rec o Mx Ex Fr Body Good Bx).
+ exact(Qz1885.record_call stmt s M 0 site (strlit "stack_pop") args eq_refl Here x p ls rt o z Visit Px Enter Body Good).
- apply bool_decide_spec in Push;subst f;destruct(stack_push_entry_width x args p ls rt(proj1 Mx) Enter)as(-> & Width).
set(en:=set_locals ls(dec_clock x))in *;split.
+ exact(push_preserves_bank en z ev rec o Mx Fr Ex St Bx Width Body Good).
+ refine(push_executing_record en z o Mx (Qz1885.same_record x en eq_refl Px) _ Width Body Good). intros child used E' R';change(active_child x child)in E';unfold active_child in Ex,E';rewrite Ex in E';injection E' as <-.
change(FLOOKUP(globals x)(strlit "cur_cont")=Some(ValWord used))in R';rewrite Cur in R';injection R' as <-.
exact(conj St (bank_supplies_push en ev rec Bx)).
Qed.

Theorem executing_stack_phrase {F}stmt(s t:state 64 F)ev rec fuel r:
checked_effects(effect_function stack_effect fuel)stmt=true ->mapped s ->frame_record ev ->
startup_stack s ev rec ->bank_excludes_record s ev rec ->executing_record s ->
evaluate(stmt,s)=(r,t) ->launch_flow r ->startup_stack t ev rec /\bank_excludes_record t ev rec /\executing_record t.
Proof.
intros Static M Fr Live Bank Record Run Flow;set(P:=fun x:state 64 F=>startup_stack x ev rec /\bank_excludes_record x ev rec /\executing_record x).
assert(Transport:forall x y,memory_globals y=memory_globals x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y).
{ intros x y E D B(S & Bankx & Px);split;[exact(startup_stack_data x y ev rec E S)|split;[exact(bank_exclusion_data x y ev rec E Bankx)|exact(Qz1885.same_record x y E Px)]]. }
assert(Init:P s)by(exact(conj Live(conj Bank Record))).
exact(checked_effects_sound stmt s P Transport _ (checked_function_invocation stmt s P Transport stack_effect
(executing_stack_writer stmt s ev rec M Fr) M fuel) M stmt Static s r t (reached_root _ _) Init Run Flow).
Qed.
End Qz1889.

Module Qz188a.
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
Import Qzdde Qz3c8.
Import Qz8c Qz190 Qz4c6 Qze66 Qz4c0 Qz4b7 Qzd4 Qz4a.
Import Qze67 Qze6a Qze68 Qz173 Qz479 Qz31e Qze50 Qzdf7 Qz473 Qz2ac Qz120 Qzdb Qze1.
Import Qze6b Qze6c Qz2ee Qz2c2 Qz1a9 Qze65 Qz10 Qzc Qz477 Qz55.
Import Qze72 Qze73 Qze6f Qze71.
Local Opaque guest_table guestAst evaluate dispatcher.
Import Qze92.
Import Qzf07 Qzf02.
Import Qzf0a Qzf44 Qzf43.
Import Qz1596 Qz3de Qz50 Qz3c9 Qz3e4 Qz8b4 Qze93 Qz704 Qz4e8 Qz3d2.
Import Qz1597 Qz159a Qz1b9 Qz1b0 Qz68.
Import Qz1883 Qz1885 Qz1889 Qz1881.
Definition executing_stack_state {F}(s:state 64 F) child rec:=
startup_stack s child rec /\bank_excludes_record s child rec /\executing_record s.
Lemma executing_stack_data {F}(s t:state 64 F) child rec:
memory_globals t=memory_globals s ->executing_stack_state s child rec ->executing_stack_state t child rec.
Proof.
intros Eq (Stack & Bank & P);split;[exact(startup_stack_data s t child rec Eq Stack)|split;[exact(bank_exclusion_data s t child rec Eq Bank)|exact(Qz1885.same_record s t Eq P)]].
Qed.
Lemma executing_stack_exception {F}(s t:state 64 F)child rec err rv:
mapped s ->frame_record child ->w2n rec+104<=w2n child ->
executing_stack_state s child rec ->has_word s(strlit "err")err ->
evaluate(exception_fn,s)=(Some(panSem.Return rv),t) ->executing_stack_state t child rec.
Proof.
intros M Fc Gap ((Ev & Cur & Empty & Pl) & (base & cap & top & B & C & T & Geo) & P) Err Run.
assert(Cells:handler_frame_cells child)by(apply constructor_cells;rewrite <-(proj2 M);apply(scalar_frame_access s child _ M Fc);[lia|reflexivity|lia|reflexivity]).
assert(Keep:forall addr,handler_outside child rec addr ->memory t addr=memory s addr)by(intros addr Away;exact(proj2(proj2(mapped_handler_cell s t child rec err rv addr (memory s addr) M Empty (conj Ev(conj Cur eq_refl)) Gap Cells Away Err Run)))).
split;[exact(exception_stack_placement s t child rec err rv M Empty Ev Fc Cur Gap Pl Err Run)|split;[|exact(executing_exception_body s t err rv M Empty P Err Run)]].
assert(H:forall i,List.In i [8;232] ->gas_cell t child i=gas_cell s child i).
{ intros i I;apply Keep;split.
- intros j J Eq;apply offset_equal in Eq;destruct I as[<-|[<-|[]]], J as[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]];try discriminate Eq;reflexivity.
- pose proof(proj1 Cells)as Roof;intro Eq;apply(f_equal w2n)in Eq;destruct I as[<-|[<-|[]]];rewrite !frame_slot_offset in Eq by lia;lia. }
assert(Key:FLOOKUP(globals t)(strlit "scratch_ptr")=FLOOKUP(globals s)(strlit "scratch_ptr")).
{ refine(run_keeps_key _ (fun f=>bool_decide(f=strlit "refill_frame_state_gas")||bool_decide(f=strlit "frame_halt")) _ (exception_fn,s)(proj1 M) _ _ _ Run);vm_compute;reflexivity. }
exists base,cap,top;rewrite !H by(cbn;auto);now rewrite Key.
Qed.
Theorem executing_stack_frame_call {F}(s t:state 64 F)child rec op fuel:
opcode_effect_check stack_effect fuel op=true ->eval s frame_opcode_fetch=Some(ValWord op) ->
mapped s ->frame_record child ->w2n rec+104<=w2n child ->
executing_stack_state s child rec ->evaluate(frame_dispatch_call,s)=(None,t) ->executing_stack_state t child rec.
Proof.
intros Check Fetch M Fc Gap (Stack & Bank & P) Call;set(en:=dispatch_entry s op).
assert(Action:forall z r,evaluate(dispatcher,en)=(r,z) ->finish_or_error r ->executing_stack_state z child rec).
{ intros z r Run Flow;unfold opcode_effect_check in Check;destruct(dispatch_route op dispatcher)as[[cost[leaf|]]|]eqn:R;try discriminate Check.
destruct(dispatch_route_sound _ _ _ R en eq_refl)as(_ & Same & _);rewrite Same in Run.
apply(executing_stack_phrase leaf en z child rec fuel r Check M Fc Stack Bank P Run);destruct r as[[| | | |rv|tag ex|evt]|];exact Flow ||contradiction. }
destruct(source_work_total statement_steps frame_dispatch_call s)as(k & W).
destruct(frame_call_execution s t op k (proj1 M) Fetch Call W)as(z & j & J & [(rv & Run & -> & _)|(exn & h & Run & Handler & H & _)]).
- exact(Action z _ Run Logic.I).
- pose proof(Action z _ Run eq_refl)as Live;pose proof(mapped_preserved _ en _ _ Run M)as Mz.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in * end.
destruct(caught_handler_body caught t exn (proj1 Mz) eq_refl Handler)as(err & ls & u & v & _ & Arg & Body & End).
set(entry:=set_locals ls(dec_clock caught))in *;apply(executing_stack_data u t child rec (f_equal (@memory_globals _)End)).
exact(executing_stack_exception entry u child rec err v Mz Fc Gap Live Arg Body).
Qed.
End Qz188a.

Module Qz188b.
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
Import Qzdde Qz3c8.
Import Qz8c Qz190 Qz4c6 Qze66 Qz4c0 Qz4b7 Qzd4 Qz4a.
Import Qze67 Qze6a Qze68 Qz173 Qz479 Qz31e Qze50 Qzdf7 Qz473 Qz2ac Qz120 Qzdb Qze1.
Import Qze6b Qze6c Qz2ee Qz2c2 Qz1a9 Qze65 Qz10 Qzc Qz477 Qz55.
Import Qze72 Qze73 Qze6f Qze71.
Local Opaque guest_table guestAst evaluate dispatcher.
Import Qzf02 Qz4f6.
Import Qzf21 Qzf22 Qzf25 Qze93.
Import Qzf64 Qzf26.
Import Qz1596 Qz1597 Qz1598 Qz1599.
Import Qz1887 Qz1888 Qz1886 Qz1881 Qz1882 Qz1885.
Import Qz1889 Qz3ca Qz3be Qz1374 Qz4b6 Qz3b9 Qz2ec Qz3d2.
Definition record_observation(ev rec a:word 64):=(exists off,off<64 /\ a=(rec+n2w off)%w) \/w2n ev+280<=w2n a.
Lemma observation_outside ev rec a:w2n rec+104<=w2n ev ->record_observation ev rec a ->outside_live_frame ev a.
Proof.
intros Gap [(off & L & ->)|Hi];[left;rewrite frame_slot_offset by(pose proof(w2n_lt ev);lia);lia|now right].
Qed.
Lemma stack_writer_cell {F} stmt (s:state 64 F) ev rec a value:
mapped s ->frame_record ev ->w2n rec+104<=w2n ev ->record_observation ev rec a ->
forall site f args,stack_effect f=true ->calls_here site f args ->
preserves_invocation stmt s (fun x=>executing_stack_words x ev rec /\memory x a=value) site f args.
Proof.
intros M Fr Gap Watch site f args Check Here x p ls rt o z At (Words & Old) Enter Body Good.
split;[exact(executing_stack_writer stmt s ev rec M Fr site f args Check Here x p ls rt o z At Words Enter Body Good)|].
rewrite <-Old;destruct Words as((Ex & Cur & Empty & St) & Bank & Rx).
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof(proj1(proj2 Fr))as Hi;change(w2n ev+280<=2965299200)in Hi.
assert(Away:forall i,i<280 ->a<>(ev+n2w i)%w).
{ intros i Small;apply separated_live_slot;[exact(observation_outside ev rec a Gap Watch)|change(dimword 64)with 18446744073709551616;lia|exact Small]. }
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
+ destruct(bank_supplies_push en ev rec Bank)as(Beside & Cursor).
exact(push_continuation_cells en z ev rec o Mx Fr Ex Gap St Beside Cursor Width Body Good off Small).
+ exact(push_above_frame en z ev o Mx Fr Ex St Width Body Good a High).
Qed.

Theorem stack_phrase_cells {F}stmt(s t:state 64 F)ev rec fuel r:
checked_effects(effect_function stack_effect fuel)stmt=true ->mapped s ->frame_record ev ->w2n rec+104<=w2n ev ->
executing_stack_words s ev rec ->evaluate(stmt,s)=(r,t) ->launch_flow r ->
forall a,record_observation ev rec a ->memory t a=memory s a.
Proof.
intros Check M Fr Gap Live Run Flow a Watch.
set(P:=fun x:state 64 F=>executing_stack_words x ev rec /\memory x a=memory s a).
assert(Transfer:forall x y,memory_globals y=memory_globals x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y).
{ intros x y Eq D B ((Stack & Bank & Record) & Old);split;[split;[exact(startup_stack_data x y ev rec Eq Stack)|split;[exact(bank_exclusion_data x y ev rec Eq Bank)|exact(Qz1885.same_record x y Eq Record)]]|now rewrite(f_equal fst Eq:memory y=memory x)]. }
exact(proj2(checked_effects_sound stmt s P Transfer _ (checked_function_invocation stmt s P Transfer stack_effect
(stack_writer_cell stmt s ev rec a (memory s a) M Fr Gap Watch) M fuel) M stmt Check s r t (reached_root _ _) (conj Live eq_refl) Run Flow)).
Qed.
End Qz188b.

Module Qz188c.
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

Import Qz1867 Qz3d1 Qz3b9 Qz136c Qz1369 Qz1279.
Open Scope N_scope.
Local Opaque evaluate.

Lemma ready_stride {F}(s:state 64 F) tab ok on oo oc size stride:
deletion_ready s tab ok on oo oc size stride ->gas_cell s tab 8=panSem.Word(n2w stride) /\stride<1048576.
Proof.
intros(keys & nodes & ord & pos & next & root & tag & cap & (O & Head & _) & _ & _ & _ & _ & _ & _ & _ & Sb & _).
split;[exact(proj2(Head 8 _(or_intror(or_intror(or_intror eq_refl)))))|exact Sb].
Qed.

(* Separation of the suspended frames' relocated segments from the active table's current arrays. *)
Definition active_sep {F}(s:state 64 F)(ev:word 64)(tail:list(word 64*word 64)):=forall tab stride,
gas_cell s ev 136=panSem.Word tab ->gas_cell s tab 8=panSem.Word(n2w stride) ->stride<1048576 ->
forall p r b len,List.In(p,r)tail ->relocated_segment s p b len ->forall a,contained_word b len a ->deletion_arrays_clear s tab stride a.

Definition packet_state {F}(s:state 64 F)(ev rec:word 64)(tail:list(word 64*word 64)):=full_packet s ev rec /\tail_full s tail /\active_sep s ev tail.



Lemma sep_instance {F}(s:state 64 F) ev tail tab keys nodes ord cap size stride:
active_sep s ev tail ->gas_cell s ev 136=panSem.Word tab ->deletion_ready s tab keys nodes ord cap size stride ->
forall p r b len,List.In(p,r)tail ->relocated_segment s p b len ->forall a,contained_word b len a ->deletion_arrays_clear s tab stride a.
Proof. intros Sep P136 R;destruct(ready_stride s tab keys nodes ord cap size stride R)as(S8 & Sb);exact(Sep tab stride P136 S8 Sb). Qed.

(* Generic step: memory from the active record up, the live relocated segments, memaddrs and the heap floor. *)
Theorem packet_state_frame {F}(s t:state 64 F) root stack ev rec tail hp:
nested_frames root stack ((ev,rec)::tail) ->packet_state s ev rec tail ->heap_ptr_at s hp ->
memaddrs t=memaddrs s ->(forall low,allocated_through low(globals s) ->allocated_through low(globals t)) ->
(forall a,w2n rec+104<=w2n a ->memory t a=memory s a) ->
(forall p r b len,List.In(p,r)((ev,rec)::tail) ->relocated_segment s p b len ->forall a,contained_word b len a ->memory t a=memory s a) ->
packet_state t ev rec tail.
Proof.
intros N (Act & Tl & Sep) Hp Dom Mono High Seg.
destruct(nested_frame_geometry _ _ _ N)as((Fe & Gap & _) & _).
split;[|split].
- apply(full_packet_frame s t ev rec Act Dom Mono).
intros a A;destruct(pair_cells_above s ev rec hp(full_pair s ev rec Act)Hp Fe a A)as[H|H].
+ destruct(packet_heap_reserved s ev rec hp a(full_pair s ev rec Act)Fe Hp A H)as(b & len & Rs & Cw).
exact(Seg ev rec b len(or_introl eq_refl)Rs a Cw).
+ exact(High a H).
- apply(tail_full_reserved s t root stack ev rec tail hp N Tl Hp Dom Mono).
+ intros a A;apply High;lia.
+ intros p r b len In;exact(Seg p r b len(or_intror In)).
- intros tab stride T136 T8 Sb p r b len In Rt a Cw.
destruct(nested_records_above _ _ _ _ _ N p r In)as(Above & Fr).
pose proof Act as(tab0 & k0 & n0 & o0 & c0 & z0 & st0 & P136 & R0 & O0 & _ & Rb & _).
pose proof O0 as(O1 & O2 & O3 & O4 & O5).
pose proof Fe as(_ & Roof & _);change scratchEnd with 2965299200 in Roof.
assert(E136:gas_cell t ev 136=gas_cell s ev 136)by(unfold gas_cell;apply High;rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia).
rewrite E136,P136 in T136;injection T136 as <-.
assert(Hdr:forall i,i<88 ->gas_cell t tab0 i=gas_cell s tab0 i)
by(intros i I;unfold gas_cell;apply High;rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia).
rewrite Hdr in T8 by lia.
pose proof(full_pair s p r(Tl p r In))as(tab' & ok & on & oo & oc & size' & stride' & Q136 & R' & Order' & _ & Rb' & _).
pose proof Order' as(Q1 & Q2 & Q3 & Q4 & Q5).
pose proof Fr as(_ & Roof' & _);change scratchEnd with 2965299200 in Roof'.
assert(KH:forall i,i<=136 ->gas_cell t tab' i=gas_cell s tab' i /\gas_cell t p i=gas_cell s p i).
{ intros i I;unfold gas_cell;split;apply High;rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia. }
assert(Rs:relocated_segment s p b len).
{ destruct Rt as(tb & k & n & o & c & R136 & K32 & N40 & O48 & C80 & Cb & Low & -> & Len).
rewrite(proj2(KH 136 ltac:(lia)))in R136;rewrite Q136 in R136;injection R136 as <-.
rewrite(proj1(KH 32 ltac:(lia)))in K32;rewrite(proj1(KH 40 ltac:(lia)))in N40;
rewrite(proj1(KH 48 ltac:(lia)))in O48;rewrite(proj1(KH 80 ltac:(lia)))in C80.
exists tab',k,n,o,c;repeat split;first[assumption|reflexivity|lia]. }
exact(clear_transfer s t tab0 stride a Hdr(Sep tab0 stride P136 T8 Sb p r b len In Rs a Cw)).
Qed.

(* Precise version: only the active packet's own cells, memory above the active frame, and the suspended
   frames' relocated segments must be kept (active record and operand bank writes are allowed). *)
Theorem packet_state_precise {F}(s t:state 64 F) root stack ev rec tail hp:
nested_frames root stack ((ev,rec)::tail) ->packet_state s ev rec tail ->heap_ptr_at s hp ->
memaddrs t=memaddrs s ->(forall low,allocated_through low(globals s) ->allocated_through low(globals t)) ->
(forall a,owned_packet_cell s ev a ->memory t a=memory s a) ->
(forall a,w2n ev+280<=w2n a ->memory t a=memory s a) ->
(forall p r b len,List.In(p,r)tail ->relocated_segment s p b len ->forall a,contained_word b len a ->memory t a=memory s a) ->
packet_state t ev rec tail.
Proof.
intros N (Act & Tl & Sep) Hp Dom Mono Own High Seg.
destruct(nested_frame_geometry _ _ _ N)as((Fe & Gap & _) & _).
split;[exact(full_packet_frame s t ev rec Act Dom Mono Own)|split].
- exact(tail_full_reserved s t root stack ev rec tail hp N Tl Hp Dom Mono High Seg).
- intros tab stride T136 T8 Sb p r b len In Rt a Cw.
destruct(nested_records_above _ _ _ _ _ N p r In)as(Above & Fr).
pose proof Act as(tab0 & k0 & n0 & o0 & c0 & z0 & st0 & P136 & R0 & O0 & _ & Rb & _).
pose proof O0 as(O1 & O2 & O3 & O4 & O5).
pose proof Fe as(_ & Roof & _);change scratchEnd with 2965299200 in Roof.
assert(E136:gas_cell t ev 136=gas_cell s ev 136)by(unfold gas_cell;apply Own;left;exists tab0;split;[exact P136|right;left;reflexivity]).
rewrite E136,P136 in T136;injection T136 as <-.
assert(Hdr:forall i,i<88 ->gas_cell t tab0 i=gas_cell s tab0 i).
{ intros i I;unfold gas_cell;apply Own;left;exists tab0;split;[exact P136|right;right;left].
rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia. }
rewrite Hdr in T8 by lia.
pose proof(full_pair s p r(Tl p r In))as(tab' & ok & on & oo & oc & size' & stride' & Q136 & R' & Order' & _ & Rb' & _).
pose proof Order' as(Q1 & Q2 & Q3 & Q4 & Q5).
pose proof Fr as(_ & Roof' & _);change scratchEnd with 2965299200 in Roof'.
assert(KH:forall i,i<=136 ->gas_cell t tab' i=gas_cell s tab' i /\gas_cell t p i=gas_cell s p i).
{ intros i I;unfold gas_cell;split;apply High;rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia. }
assert(Rs:relocated_segment s p b len).
{ destruct Rt as(tb & k & n & o & c & R136 & K32 & N40 & O48 & C80 & Cb & Low & -> & Len).
rewrite(proj2(KH 136 ltac:(lia)))in R136;rewrite Q136 in R136;injection R136 as <-.
rewrite(proj1(KH 32 ltac:(lia)))in K32;rewrite(proj1(KH 40 ltac:(lia)))in N40;
rewrite(proj1(KH 48 ltac:(lia)))in O48;rewrite(proj1(KH 80 ltac:(lia)))in C80.
exists tab',k,n,o,c;repeat split;first[assumption|reflexivity|lia]. }
exact(clear_transfer s t tab0 stride a Hdr(Sep tab0 stride P136 T8 Sb p r b len In Rs a Cw)).
Qed.

Import Qz1369 Qz1372 Qz136f.
(* The active operand bank [base,base+32cap) (above the log header, or below the frame's record) misses every
   cell of the active packet. *)
Theorem bank_misses_packet {F}(s:state 64 F)(ev rec base:word 64) cap (hp:word 64):
pair_packet s ev rec ->frame_record ev ->heap_ptr_at s hp ->scratchStart<=w2n base ->w2n base+32*cap<=w2n ev ->
(forall l,gas_cell s ev 88=panSem.Word l ->w2n l+24<=w2n base) \/w2n base+32*cap<=w2n rec+104 ->
forall a,owned_packet_cell s ev a ->w2n a+8<=w2n base \/w2n base+32*cap<=w2n a.
Proof.
intros(tab & keys & nodes & ord & c & size & stride & P136 & R & Order & Own & Rb & Lh) Fr Hp Lo Hi Place a A.
pose proof Fr as(_ & Roof & _);change scratchEnd with 2965299200 in Roof.
pose proof Order as(O1 & O2 & O3 & O4 & O5).
destruct Own as(l & data & count & cp & L88 & _ & Sl & Lp & _).
pose proof(Lh l L88)as Tl.
assert(Pl:w2n l+24<=w2n base \/w2n base+32*cap<=w2n rec+104)by(destruct Place as[P|P];[left;exact(P l L88)|right;exact P]).
assert(Off:forall i,i<=136 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i B;apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
pose proof(ready_heap s tab keys nodes ord c size stride R)as(h & Hh & Hl).
unfold heap_ptr_at in Hh,Hp;rewrite Hp in Hh;injection Hh as <-;change(w2n heap_limit)with scratchStart in Hl.
destruct A as[(t' & T' & D)|(l' & L' & i & I & ->)].
- rewrite P136 in T';injection T' as <-.
destruct D as[->|[->|B]];[right;rewrite Off by lia;lia|right;rewrite Off by lia;lia|].
destruct(deletion_log_band s ev hp tab keys nodes ord c size stride Hp R Order a B)as[H|H].
+ left;lia.
+ destruct(deletion_cell_floor s ev hp tab keys nodes ord c size stride Hp R Order a B)as[H2|H2];lia.
- rewrite L88 in L';injection L' as <-.
destruct I as[<-|[<-|[<-|[]]]];rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.

Import Qz157c Qz4b7 Qz188a Qze93 Qze6f Qz1597.
(* One placed bank write: stack_swap_positions keeps the whole packet state, given the bank lies above the
   log header or below the frame's record. *)
Theorem swap_keeps_packet {F}(s t:state 64 F) root stack ev rec tail i j sp hp rv:
nested_frames root stack ((ev,rec)::tail) ->packet_state s ev rec tail ->heap_ptr_at s hp ->mapped s ->
has_word s(strlit "i")i ->has_word s(strlit "j")j ->gas_cell s ev 16=panSem.Word sp ->w2n i<w2n sp ->w2n j<w2n sp ->
executing_stack_state s ev rec ->
(forall base cap,gas_cell s ev 8=panSem.Word base ->gas_cell s ev 232=panSem.Word cap ->
(forall l,gas_cell s ev 88=panSem.Word l ->w2n l+24<=w2n base) \/w2n base+32*w2n cap<=w2n rec+104) ->
evaluate(function_body guestFn_stack_swap_positions,s)=(Some(panSem.Return rv),t) ->packet_state t ev rec tail.
Proof.
intros N Ps Hp M I J Height Li Lj ((Ev & R & Empty & Placed) & Bank & Record) Place Run.
destruct(nested_frame_geometry _ _ _ N)as((Fe & Gap & _) & _).
destruct Placed as(b & h & c & fp & top & B & H & C & Size & Limit & Floor & Fit & Top & Fpt & Lo & Order & End).
rewrite Height in H;injection H as <-.
destruct(swap_positions_memory s t ev i j sp b c rv M Fe Ev I J Height B Fit Size Li Lj Run)as(G & Keep).
pose proof Ps as(Act & Tl & _).
apply(packet_state_precise s t root stack ev rec tail hp N Ps Hp).
- exact(proj1(evaluate_invariants _ _ _ _ Run)).
- intros low A;unfold allocated_through in *;rewrite G;exact A.
- intros a A;apply Keep;unfold outside_interval.
destruct(bank_misses_packet s ev rec b(w2n c)hp(full_pair s ev rec Act)Fe Hp Floor Fit (Place b c B C) a A)as[X|X];lia.
- intros a A;apply Keep;unfold outside_interval;lia.
- intros p r b0 len In Rs a Cw;apply Keep;unfold outside_interval.
destruct(reserved_allocated s p r b0 len a(full_pair s p r(Tl p r In))Rs Cw)as(h2 & H2 & Lo2 & Hi2).
change(w2n heap_limit)with scratchStart in Hi2;left;lia.
Qed.
End Qz188c.

Module Qz188d.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.

Import Qz3 Qz5 Qz1 Qzd4 Qz2bd Qz67 Qz2bf Qz50 Qz51 Qz2b6 Qz8c Qz18 Qz68 Qzde Qz4a.
Import Qz1275 Qz6b1 Qz2c2 Qzd7a Qz6b0 Qz6af Qz2be Qz2b5 Qz6b2 Qz4e8 Qz1277 Qz1044 Qz6f5.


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
Import Qz3 Qz5 Qz1 Qz4d Qz8c Qz67 Qzdd Qz8f Qzef Qzd0 Qza1 Qzed Qzf0 Qzd4 Qz2c.
Import Qzf1.
Import Qz4c Qz42 Qzf2.
Import Qzf3 Qz51 Qz50 Qzd1 Qzf4 Qz5c Qzf5 Qzde Qz68.
Import Qzf6 Qzdb Qz122.
Import MessageFields Qz4e Qz4a Qz40.
Import alignment.
Import Qz1cf Qz1d0.
Import Qz2b7 Qz2b8.
Import Qz2b9 Qz2bb.

Import Qz18 Qz3d5 Qz2c2 Qz2bf Qz4c8 Qz4ca Qz4cb Qz2bc.
Import Qz1278 Qz4cc.
Open Scope N_scope.
Local Opaque evaluate guest_table.

(* The log list allocated by after_bitmap lies below the incoming scratch pointer. *)
Theorem after_bitmap_log_below {F}(s t:state 64 F) fp sp e msg rv:
mapped s ->FLOOKUP(globals s)frame_key=Some(ValWord fp) ->FLOOKUP(globals s)scratch_key=Some(ValWord sp) ->
w2n fp<=w2n sp ->w2n sp<=w2n e ->has_word s(strlit "e")e ->has_word s(strlit "msg")msg ->w2n e+280<=dimword 64 ->
evaluate(after_bitmap,s)=(Some(panSem.Return rv),t) ->exists l,gas_cell t e 88=panSem.Word l /\w2n l+24<=w2n sp.
Proof.
intros M Fp Sp Ord Ceiling Ev Mg Room Run.
destruct(returned_bind_state _ _ _ _ _ _ _ _ Run)as(args & b & ls & sh & ret & z & last & [= <-] & Look & Call & Body & ->).
assert(Fn:FLOOKUP guest_table(strlit "lst_new_scratch")=Some([(strlit "esz",One);(strlit "cap",One)],(function_body guestFn_lst_new_scratch,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?en)=_=>destruct(new_frame_log_list en z fp sp ret (proj1 M) eq_refl eq_refl Fp Sp Ord Call)
as(l & data & -> & Floor & Buf & Header & Fz & Sz & D & N & Cap)end.
destruct(return_after_store _ _ _ _ _ _ Body)as(u & Store & Tail).
lazymatch type of Store with evaluate(_,?st)=_=>set(entry:=st)in Store end.
assert(Ptr:has_word entry(strlit "e")e /\has_word entry(strlit "logs")l /\has_word entry(strlit "msg")msg)by
(unfold entry,has_word;cbn [locals set_var set_locals];rewrite !FLOOKUP_UPDATE;auto).
destruct Ptr as(Base & Logs & Mge).
destruct(stored_word entry u _ (Var Local(strlit "logs")) _ _ (increment_eval entry _ e (n2w 88) Base) Logs Store)as(_ & Pub & Other).
destruct(store_keeps_bindings _ _ _ _ Store)as(Loc & Gl).
assert(Eu:has_word u(strlit "e")e)by(unfold has_word;rewrite Loc;exact Base).
assert(Au:scratch_below u fp data)by(exists data;rewrite Gl;exact(conj Fz(conj Sz(conj Floor (N.le_refl _))))).
assert(Mu:mapped u)by(exact(mapped_preserved _ _ _ _ Store (mapped_preserved _ _ _ _ Call M))).
exists l;split;[|lia].
change(memory last(e+n2w 88)%w=panSem.Word l);rewrite(proj2(log_header_survives_suffix u last fp data e (e+n2w 88)%w rv Mu Au Eu Room ltac:(rewrite frame_slot_offset by lia;lia) Tail)).
exact Pub.
Qed.

(* after_header: the log header lies below the incoming scratch pointer (the bitmap comes first). *)
Theorem after_header_log_below {F}(s t:state 64 F) e msg fp sp ret:
mapped s ->has_word s(strlit "e")e ->has_word s(strlit "msg")msg ->
FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord fp) ->
FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp) ->
w2n fp<=w2n sp ->w2n sp<=w2n e ->w2n e+280<=dimword 64 ->
evaluate(after_header,s)=(Some(panSem.Return ret),t) ->exists l,gas_cell t e 88=panSem.Word l /\w2n l+24<=w2n sp.
Proof.
intros Map De Sr Fp Sp Order Below Room E;pose proof(proj1 Map) as C.
destruct (returned_bind_state _ _ _ _ _ _ _ _ E) as (vs & pc & ls & sh & rv & z & last & Args & L & Call & Tail & ->).
change (extra.OPT_MMAP (eval s) [panLang.Load One (source_slot 112);panLang.Load One (source_slot 120)]=Some vs) in Args.
cbn [extra.OPT_MMAP] in Args;destruct (eval s (panLang.Load One (source_slot 112))) as [codeval|] in Args;try discriminate Args.
cbn [eval] in Args;unfold source_slot in Args;rewrite (increment_eval s _ _ (n2w 120) Sr) in Args;cbn [ValWord mem_load mem_load_f is_wf_shape] in Args.
destruct (classical_dec _) as [Accessible|] in Args;try discriminate Args;destruct(memory s (msg+n2w 120)%w)as[len]in Args;injection Args as <-.
assert (Fn:FLOOKUP guest_table (strlit "compute_jumpdests")=Some([(strlit "code",One);(strlit "n",One)],(function_body guestFn_compute_jumpdests,One))) by (vm_compute;reflexivity).
unfold lookup_code in L;rewrite C,Fn in L;destruct (_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Call with evaluate(_,?st)=_=>set (entry:=st) in Call end.
pose proof(returning_bitmap_length entry z len rv Map eq_refl Call)as Fit.
destruct (compute_jumpdest_footprint entry z len fp sp rv C ltac:(reflexivity) Fit Fp Sp Order Call)
as (bm & -> & Low & Size & Gl & Mem).
lazymatch type of Tail with evaluate(_,?st)=_=>set (next:=st) in Tail end.
assert (Ptrs:has_word next (strlit "e") e /\ has_word next (strlit "msg") msg /\ has_word next (strlit "jd") bm)
by (unfold next,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;repeat split;auto).
destruct Ptrs as [En [Mn Jd]];destruct (return_after_store _ _ _ _ _ _ Tail) as (u & Put & End).
destruct (store_keeps_bindings _ _ _ _ Put) as (Lu & Gu).
assert(Eu:has_word u (strlit "e")e) by(unfold has_word;rewrite Lu;exact En).
assert(Mu:has_word u (strlit "msg")msg) by(unfold has_word;rewrite Lu;exact Mn).
assert(MapU:mapped u) by(exact(mapped_preserved _ _ _ _ Put (mapped_preserved _ _ _ _ Call Map:mapped next))).
assert(Fu:FLOOKUP(globals u)frame_key=Some(ValWord fp)).
{ rewrite Gu;change(globals next) with (globals z);rewrite Gl,FLOOKUP_UPDATE;exact Fp. }
assert(Su:FLOOKUP(globals u)scratch_key=Some(ValWord bm)).
{ rewrite Gu;change(globals next) with (globals z);rewrite Gl,FLOOKUP_UPDATE;reflexivity. }
destruct(after_bitmap_log_below u last fp bm e msg ret MapU Fu Su Low ltac:(lia) Eu Mu Room End)as(l & Pl & Hl).
exists l;split;[exact Pl|lia].
Qed.


Import Qz3 Qz5 Qz1 Qz4d Qz8c Qz67 Qzdd Qz8f Qzef Qzd0 Qza1 Qzed Qzf0 Qzd4 Qz2c.
Import Qzf1.
Import Qz4c Qz42 Qzf2.
Import Qzf3 Qz51 Qz50 Qzd1 Qzf4 Qz5c Qzf5 Qzde Qz68.
Import Qzf6 Qzdb Qz122.
Import MessageFields Qz4e Qz4a Qz40.
Import Qz1cf Qz1d0.
Import Qz2b7 Qz2b8.
Import Qz2ba Qz1bf.
Import Qz18.
Import Qz2c0 Qz3d4 Qz3d6 Qz2c2.
Import Qz3d7.
Import Qz1c1 Qz1c0 Qz4cc Qz4c8.
Import Qz4cd Qz4c9.
(* frame constructor tail: the operand bank lies above the frame log header. *)
Theorem initialized_stack_above_logs {F} (s t:state 64 F) e msg sm fm ret:
mapped s ->empty_word s ->child_arena s e ->has_word s(strlit "e")e ->has_word s(strlit "msg")msg ->
has_word s(strlit "stack_mark")sm ->has_word s(strlit "mem_mark")fm ->
aligned 3 e ->w2n e+280<=dimword 64 ->
evaluate(frame_constructor_tail,s)=(Some(panSem.Return ret),t) ->
exists base,w2n base+1024<=w2n e /\child_arena t base /\gas_cell t e 8=panSem.Word base /\gas_cell t e 16=panSem.Word(n2w 0) /\gas_cell t e 232=panSem.Word(n2w 32) /\gas_cell t e 128=panSem.Word(n2w 0) /\
exists l,gas_cell t e 88=panSem.Word l /\w2n l+24<=w2n base.
Proof.
intros Map Empty Arena De Sr Sm Fm Align Bounds E;pose proof(proj1 Map) as C.
destruct (call_then_return _ _ _ _ _ _ E) as (vs & pc & ls & sh & rv & z & A & L & Clear & Body).
cbn [extra.OPT_MMAP eval] in A;rewrite De in A;injection A as <-.
pose proof(fresh_frame_zero_words _ _ _ _ _ _ _ C L Align Bounds Clear)as Cleared.
pose proof(Cleared 2 ltac:(lia))as Fresh;pose proof(Cleared 16 ltac:(lia))as FreshOutput.
destruct (clear_word_call s z 280 e _ _ _ _ ltac:(vm_compute;reflexivity) eq_refl C L Align ltac:(lia) Clear) as (Gz & Clean).
pose proof (evaluate_code_invariant _ _ _ _ Clear) as Cz.
change (code z=code s) in Cz.
destruct (returned_bind_state _ _ _ _ _ _ _ _ Body) as (args & pc2 & ls2 & sh2 & ptr & v & endstate & A2 & L2 & Alloc & Stores & ->).
change (Some[ValWord(n2w 1024)]=Some args) in A2;injection A2 as <-.
unfold lookup_code in L2;change (code (set_locals (locals s) z)) with (code z) in L2;rewrite Cz,C,scratch_lookup_sized in L2.
destruct (_ && _)%bool in L2;[injection L2 as <- <- <-|discriminate L2].
pose proof (evaluate_code_invariant _ _ _ _ Alloc) as Cv.
apply (scratch_sized_return (n2w 1024) _ _ _) in Alloc;[|exact (eq_trans Cz C)|reflexivity].
destruct Alloc as (hi & low & Hi & Low & Avail & Cap & -> & Mem & Gl).
set (stack:=scratch_base (n2w 1024) hi) in *.
lazymatch type of Stores with evaluate(_,?st)=_=>set (entry:=st) in Stores end.
assert (Keys:has_word entry (strlit "e") e /\ has_word entry (strlit "msg") msg /\
has_word entry (strlit "mem_mark") fm /\ has_word entry (strlit "stack_mark") sm /\ has_word entry (strlit "stk") stack)
by (unfold entry,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;repeat split;auto).
destruct Keys as (De0 & Sr0 & Fm0 & Sm0 & Stk).
destruct(return_after_store _ _ _ _ _ _ Stores) as (x & Put & T1).
destruct(store_keeps_bindings _ _ _ _ Put) as [Lx Gx].
destruct(stored_word entry x _ (local_arg "stack_mark") _ sm (increment_eval _ _ _ (n2w 208) De0) Sm0 Put) as (_ & W208 & Ox).
assert (Kx:has_word x (strlit "e") e /\ has_word x (strlit "stk") stack) by (unfold has_word;rewrite Lx;auto).
destruct Kx as [Ex Sx].
destruct(return_after_store _ _ _ _ _ _ T1) as (y & Put8 & T2).
destruct(store_keeps_bindings _ _ _ _ Put8) as (Ly & Gy).
destruct(stored_word x y _ (local_arg "stk") _ stack (increment_eval _ _ _ (n2w 8) Ex) Sx Put8) as (_ & W8 & Oy).
assert (Ey:has_word y (strlit "e") e) by (unfold has_word;rewrite Ly;exact Ex).
destruct(return_after_store _ _ _ _ _ _ T2) as (w & Put232 & Tail).
destruct(store_keeps_bindings _ _ _ _ Put232) as (Lw & Gw).
destruct(stored_word y w _ (panLang.Const(n2w 32)) _ (n2w 32) (increment_eval _ _ _ (n2w 232) Ey) eq_refl Put232) as (_ & W232 & Ow).
assert (Keys:has_word w (strlit "e") e /\ has_word w (strlit "msg") msg /\ has_word w (strlit "mem_mark") fm)
by (unfold has_word;rewrite Lw,Ly,Lx;auto).
destruct Keys as (Ew & Sw & Fw).
assert(Cell:gas_cell w e 208=panSem.Word sm).
{ unfold gas_cell;rewrite Ow,Oy;[exact W208|..];intro Eq;apply(f_equal w2n) in Eq;rewrite !frame_slot_offset in Eq by lia;lia. }
assert (Cw:code w=guest_table).
{ pose proof (evaluate_code_invariant _ _ _ _ Tail) as Last.
pose proof (evaluate_code_invariant _ _ _ _ Stores) as Earlier.
rewrite Last in Earlier;exact (eq_trans Earlier (eq_trans Cv (eq_trans Cz C))). }
assert(Mw:mapped w) by(exact(mapped_backward _ _ _ _ Tail (mapped_preserved _ _ _ _ E Map))).
destruct(header_operand_context _ _ _ _ _ _ _ Cw Ew Sw Fw Cell Bounds Tail)
as (u & last & R208 & R224 & Keep & MapU & Eu & Mu & (q & sp & Gu & Spw & Order) & Out & -> & End).
assert(Size:w2n stack+1024<=w2n e).
{ destruct Arena as (f & p & Fp & Sp & Ord & Bnd);change(FLOOKUP(globals z)(strlit "scratch_ptr")=Some(ValWord hi)) in Hi;change(FLOOKUP(globals z)(strlit "frame_mem_ptr")=Some(ValWord low)) in Low;rewrite Gz,Sp in Hi;rewrite Gz,Fp in Low;injection Hi as <-;injection Low as <-;specialize(Cap Ord);change(w2n stack+1024<=w2n p) in Cap;lia. }
assert(Au:child_arena u e).
{ destruct Arena as (oldfp & oldsp & Gfp & Gsp & Ordered & Below).
change (FLOOKUP (globals z) (strlit "scratch_ptr")=Some(ValWord hi)) in Hi.
change (FLOOKUP (globals z) (strlit "frame_mem_ptr")=Some(ValWord low)) in Low.
rewrite Gz,Gsp in Hi;injection Hi as <-;rewrite Gz,Gfp in Low;injection Low as <-.
specialize (Cap Ordered);change (w2n stack+1024<=w2n oldsp) in Cap.
assert (Gs:globals w=globals z |+ (strlit "scratch_ptr",ValWord stack)) by (rewrite Gw,Gy,Gx;exact Gl).
rewrite Gs,FLOOKUP_UPDATE in Spw;injection Spw as <-.
exists q,stack;rewrite Gu,!FLOOKUP_UPDATE,Gs,FLOOKUP_UPDATE;repeat split;try reflexivity;lia. }
assert(EmptyU:empty_word u).
{ destruct Empty as [v0 V0];exists v0;rewrite Gu,FLOOKUP_UPDATE,Gw,Gy,Gx;change(globals entry) with (globals v);rewrite Gl,FLOOKUP_UPDATE;change(globals (set_locals _ (dec_clock _))) with (globals z);rewrite Gz;exact V0. }
destruct Au as (lowF & hiF & Fptr & Sptr & Ord & Bound).
assert(W16:gas_cell w e 16=panSem.Word(n2w 0)).
{ unfold gas_cell;rewrite Ow,Oy,Ox;[change(memory v (e+n2w 16)%w=panSem.Word(n2w 0));rewrite Mem;exact Fresh|..];
intro Eq;apply WORD_EQ_ADD_LCANCEL in Eq;discriminate Eq. }
assert(W128:gas_cell w e 128=panSem.Word(n2w 0)).
{ unfold gas_cell;rewrite Ow,Oy,Ox;[change(memory v (e+n2w 128)%w=panSem.Word(n2w 0));rewrite Mem;exact FreshOutput|..];
intro Eq;apply WORD_EQ_ADD_LCANCEL in Eq;discriminate Eq. }
pose proof(returned_operand_fields_kept _ _ _ _ _ _ _ (MapU Mw) EmptyU Eu Mu Fptr Sptr Ord Bound Bounds End) as [FinalArena K].
assert(SpStack:FLOOKUP(globals u)(strlit "scratch_ptr")=Some(ValWord stack)).
{ rewrite Gu,FLOOKUP_UPDATE,Gw,Gy,Gx;change(globals entry) with (globals v);rewrite Gl,FLOOKUP_UPDATE;reflexivity. }
rewrite Sptr in SpStack;injection SpStack as ->.
destruct(after_header_log_below u last e msg lowF stack ret (MapU Mw) Eu Mu Fptr Sptr Ord Bound Bounds End)as(l & L88 & Lb).
exists stack;split;[exact Size|];split;[exists lowF;exact FinalArena|].
change(gas_cell last e 8=panSem.Word stack /\gas_cell last e 16=panSem.Word(n2w 0) /\gas_cell last e 232=panSem.Word(n2w 32) /\gas_cell last e 128=panSem.Word(n2w 0) /\
exists l,gas_cell last e 88=panSem.Word l /\w2n l+24<=w2n stack).
cut(gas_cell last e 8=panSem.Word stack /\gas_cell last e 16=panSem.Word(n2w 0) /\gas_cell last e 232=panSem.Word(n2w 32) /\gas_cell last e 128=panSem.Word(n2w 0));
[intros(A1 & A2 & A3 & A4);exact(conj A1(conj A2(conj A3(conj A4(ex_intro _ l(conj L88 Lb))))))|].
rewrite !K,!Keep by(unfold operand_offset;auto).
repeat split;[unfold gas_cell;rewrite Ow;[exact W8|intro Eq;apply WORD_EQ_ADD_LCANCEL in Eq;discriminate Eq]|exact W16|exact W232|exact W128].
Qed.


Import Qz3 Qz5 Qz1 Qz4d Qz8c Qz67 Qzdd Qz8f Qzef Qzd0 Qza1 Qzed Qzf0 Qzd4 Qz2c.
Import Qzf1.
Import Qz4c Qz42 Qzf2.
Import Qzf3 Qz51 Qz50 Qzd1 Qzf4 Qz5c Qzf5 Qzde Qz68.
Import Qzf6 Qzdb Qz122.
Import MessageFields Qz4e Qz4a Qz40.
Import Qz1cf Qz1d0.
Import Qz2b7 Qz2b8.
Import Qz2ba Qz1bf.
Import Qz18.
Import Qz2c0 Qz3d8 Qz2c2.
Import Qz4cd Qz4e8.
Import Qz4e9.
(* frame_new: the operand bank lies above the frame log header. *)
Theorem frame_new_stack_above_logs {F} (s t:state 64 F) msg ret:
mapped s ->empty_word s ->has_word s(strlit "msg")msg ->
evaluate(function_body guestFn_frame_new,s)=(Some(panSem.Return ret),t) ->
exists fp sp child base,FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord fp) /\FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp) /\ret=ValWord child /\w2n child+280<=dimword 64 /\w2n fp<=w2n child /\(w2n fp<=w2n sp ->w2n child+280<=w2n sp) /\
w2n base+1024<=w2n child /\child_arena t base /\gas_cell t child 8=panSem.Word base /\gas_cell t child 16=panSem.Word(n2w 0) /\gas_cell t child 232=panSem.Word(n2w 32) /\gas_cell t child 128=panSem.Word(n2w 0) /\
exists l,gas_cell t child 88=panSem.Word l /\w2n l+24<=w2n base.
Proof.
intros Map Empty Msg E;pose proof(proj1 Map) as C.
assert (SM:FLOOKUP (code s) (strlit "scratch_mark")=Some([],(panLang.Return(Var Global(strlit "scratch_ptr")),One))) by (rewrite C;vm_compute;reflexivity).
destruct (returned_bind_state _ _ _ _ _ _ _ _ E) as (vs & pc & ls & sh & m & u & last & Args & Look & M & Tail & ->).
injection Args as <-;destruct(read_constructor_mark _ _ _ _ _ _ _ _ SM Look M)as(Gu & Cu & Smark).
destruct (returned_bind_state _ _ _ _ _ _ _ _ Tail) as (vs & pc' & ls' & sh' & m' & v & last' & Args & Look' & M' & Tail' & ->).
injection Args as <-.
lazymatch type of Look' with lookup_code (code ?st) _ _=_=>set (mid:=st) in Look' end.
assert (FM:FLOOKUP (code mid) (strlit "frame_mem_mark")=Some([],(panLang.Return(Var Global(strlit "frame_mem_ptr")),One))) by (change (code mid) with (code u);rewrite Cu,C;vm_compute;reflexivity).
destruct(read_constructor_mark mid _ _ _ _ _ _ _ FM Look' M')as(Gv & Cv & Fmark).
destruct (returned_bind_state _ _ _ _ _ _ _ _ Tail') as (vs & pc'' & ls'' & sh'' & ptr & z & last'' & Args & Look'' & Alloc & Rest & ->).
injection Args as <-;change (code v=code u) in Cv.
unfold lookup_code in Look'';change (code (set_var _ _ _)) with (code v) in Look'';rewrite Cv,Cu,C,scratch_lookup_sized in Look''.
destruct (_ && _)%bool in Look'';[injection Look'' as <- <- <-|discriminate Look''].
pose proof (evaluate_code_invariant _ _ _ _ Alloc) as Cz.
apply (scratch_sized_return (n2w 280) _ _ _) in Alloc;[|exact (eq_trans Cv (eq_trans Cu C))|reflexivity].
destruct Alloc as (sp & fp & S0 & F0 & Above & Room & -> & Mz & Gz).
change (globals v=globals u) in Gv.
cbn [set_var set_locals globals dec_clock set_clock] in S0,F0;rewrite Gv,Gu in S0,F0.
change(FLOOKUP(globals u)(strlit "frame_mem_ptr")=Some m')in Fmark;rewrite Gu,F0 in Fmark;rewrite S0 in Smark;injection Fmark as <-;injection Smark as <-.
set (e:=scratch_base (n2w 280) sp) in *;change(w2n fp<=w2n sp ->w2n e+280<=w2n sp)in Room.
lazymatch type of Rest with evaluate(_,?st)=_=>set (entry:=st) in Rest end.
assert (Keys:has_word entry (strlit "e") e /\ has_word entry (strlit "msg") msg /\ has_word entry (strlit "stack_mark") sp /\ has_word entry (strlit "mem_mark") fp)
by (unfold entry,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;repeat split;auto).
destruct Keys as (De & Sr & Stack & Mark).
assert (Al:aligned 3 e=true) by (unfold e,scratch_base;change (n2w 0-n2w 8:word 64)%w with ((UINT_MAXw:word 64)<<3)%w;rewrite <-align_bitwise_and;apply aligned_align).
assert (Ret:ret=ValWord e) by (eapply (returns_binding_sound _ _ frame_constructor_returns_allocation);[exact De|exact Rest]).
assert (A0:child_arena entry e).
{ exists fp,e;change (globals entry) with (globals z);rewrite Gz,!FLOOKUP_UPDATE;change (globals (set_locals _ (dec_clock _))) with (globals v);rewrite Gv,Gu;repeat split;try reflexivity;assumption || lia. }
assert(Ma:mapped entry) by(exact(mapped_backward _ _ _ _ Rest (mapped_preserved _ _ _ _ E Map))).
assert(Em:empty_word entry).
{ destruct Empty as [w W];exists w;change(globals entry) with (globals z);rewrite Gz,FLOOKUP_UPDATE;change(globals(set_locals _ (dec_clock _))) with (globals v);rewrite Gv,Gu;exact W. }
assert(Cells:handler_frame_cells e).
{ apply constructor_cells.
- exact(constructor_writes_sound _ _ _ (proj1 constructor_required_stores) entry last'' e ret Ma De Rest).
- exact(constructor_writes_sound _ _ _ (proj2 constructor_required_stores) entry last'' e ret Ma De Rest). }
destruct(initialized_stack_above_logs entry last'' e msg sp fp ret Ma Em A0 De Sr Stack Mark Al (proj1 Cells) Rest) as (base & Limit & FinalArena & Slot & Height & Cap & Output & Logs).
pose proof(proj1 Cells)as End;exists fp,sp,e,base.
cut(FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord fp) /\FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp) /\ret=ValWord e /\w2n e+280<=dimword 64 /\w2n fp<=w2n e /\(w2n fp<=w2n sp ->w2n e+280<=w2n sp) /\
w2n base+1024<=w2n e /\child_arena last'' base /\gas_cell last'' e 8=panSem.Word base /\gas_cell last'' e 16=panSem.Word(n2w 0) /\gas_cell last'' e 232=panSem.Word(n2w 32) /\gas_cell last'' e 128=panSem.Word(n2w 0));
[intros(A1 & A2 & A3 & A4 & A5 & A6 & A7 & A8 & A9 & A10 & A11 & A12);exact(conj A1(conj A2(conj A3(conj A4(conj A5(conj A6(conj A7(conj A8(conj A9(conj A10(conj A11(conj A12 Logs))))))))))))|].
repeat split;assumption || reflexivity.
Qed.

Import Qz3 Qz5 Qz1 Qz4d Qz8c Qz67 Qzdd Qz8f Qzef Qzd0 Qza1 Qzed Qzf0 Qzd4 Qz2c.
Import Qzf1.
Import Qz4c Qz42.
Import Qzf3 Qz51 Qz50 Qzd1 Qzf4 Qz5c Qzf5 Qzde Qz68.
Import Qzf6 Qzdb Qz122.
Import MessageFields Qz4e Qz4a Qz40.
Import Qz1cf Qz1d0.
Import Qz2b7 Qz2b8.
Import Qz2ba Qz1bf.
Import Qz18.
Import Qz2c0 Qz3d8 Qz2c2.
Import Qz2b6 Qz2c4 Qz2c3 Qz2b5.
Import Qz3d9 Qzf2.
Import Qz4e9 Qz4ea.
Import Qz4eb.

(* frame_open: the operand bank (+8) lies above the log header (+88) and below the frame record. *)
Theorem frame_open_stack_above_logs {F} (s t:state 64 F) parent kind msg ret :
mapped s ->empty_word s -> FLOOKUP (globals s) (strlit "ev")=Some(ValWord parent) -> continuation_word s ->
has_word s (strlit "kind") kind -> has_word s (strlit "msg") msg ->
evaluate(function_body guestFn_frame_open,s)=(Some(panSem.Return ret),t) ->
exists child rec base l,ret=ValWord child /\ FLOOKUP(globals t)(strlit "cur_cont")=Some(ValWord rec) /\w2n rec+104<=w2n base /\
w2n base+1024<=w2n child /\gas_cell t child 8=panSem.Word base /\gas_cell t child 88=panSem.Word l /\w2n l+24<=w2n base.
Proof.
intros Map Empty Ev Cont K Msg E.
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
destruct(frame_new_stack_above_logs entry u msg val Map Empty eq_refl New) as (fp & sp & child & base & Fp & Sp & -> & Room & Low & Gap & Size & Arena & Base & Height & Cap & Output & (l & L88 & Lb)).
lazymatch type of Tail with evaluate(_,?st)=_=>set (v:=st) in Tail end.
assert (Ch:has_word v (strlit "child") child) by (unfold v,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
pose proof (returns_binding_sound _ _ checked_open_return v z child ret Ch Tail) as Result.
rewrite Result in Ret;injection Ret as <-.
assert (Cv:code v=guest_table) by exact (eq_trans (evaluate_code_invariant _ _ _ _ New) (proj1 Map)).
assert (Post:(exists ptr,FLOOKUP (globals z) (strlit "cur_cont")=Some(ValWord ptr) /\ w2n ptr+104<=w2n base /\child_arena z ptr) /\ (forall a,w2n base<=w2n a -> memory z a=memory u a)).
{ apply (frame_open_tail_below v z child parent kind msg base ret Cv Arena (continuation_word_preserved _ _ _ _ (Cont:continuation_word entry) New));try exact Ch;try exact Tail;
unfold v,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;assumption || reflexivity. }
destruct Post as ((ptr & Cur & Below & NewArena) & Keep).
exists child,ptr,base,l;split;[exact Result|split;[exact Cur|split;[exact Below|split;[exact Size|split;[|split;[|exact Lb]]]]]].
- change(memory z(child+n2w 8)%w=panSem.Word base);rewrite Keep;[exact Base|rewrite frame_slot_offset by lia;lia].
- change(memory z(child+n2w 88)%w=panSem.Word l);rewrite Keep;[exact L88|rewrite frame_slot_offset by lia;lia].
Qed.
End Qz188d.

Module Qz188e.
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
Import Qz8c Qz190 Qz4c6 Qze66 Qz4c0 Qzd4.
Import Qze67 Qze6a Qze68 Qz173 Qz479 Qz31e Qze50 Qzdf7 Qz473 Qz2ac Qz120 Qzdb Qze1.
Import Qze6b Qz4eb Qz4e9 Qzf2 Qz4b7 Qz63 Qz2c0 Qz4a.
Import Qz55 Qz4c4 Qz4be Qz4b9 Qze6d Qze6e Qz4bf Qz4bd Qz4bc Qz50 Qz51 Qz3d2 Qz149.
Import Qze6f Qz1596 Qze91.
Import Qz1597 Qze72 Qzf24 Qzf23 Qzf64.
Import Qzfb1 Qz1886 Qz1881 Qz1882.

Import Qz1887.

(* The active operand bank lies above the frame's log header l, or below its continuation record. *)
Definition bank_placement {F}(s:state 64 F)(ev rec l:word 64):=forall base cap,
gas_cell s ev 8=panSem.Word base ->gas_cell s ev 232=panSem.Word cap ->
w2n l+24<=w2n base \/w2n base+32*w2n cap<=w2n rec+104.

Lemma push_keeps_placement {F}(s t:state 64 F)child rec l r:
mapped s ->frame_record child ->active_child s child ->placed_stack s child ->bank_excludes_record s child rec ->
(forall v,FLOOKUP(locals s)(strlit "v")=Some v ->N.of_nat(List.length(flatten v))<=4) ->
bank_placement s child rec l ->
evaluate(function_body guestFn_stack_push,s)=(r,t) ->finish_or_error r ->bank_placement t child rec l.
Proof.
intros M Fc Ev (base & sp & cap & fp & top & B & S & C & Size & Limit & Low & Gap & Hi & Lo & Floor & Ordered & Top)
(base' & cap' & top' & B' & C' & Hi' & Below & Apart) Width Place Run Flow.
rewrite B in B';injection B' as <-;rewrite C in C';injection C' as <-;rewrite Hi in Hi';injection Hi' as <-.
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction Flow.
- destruct(N.lt_ge_cases(w2n sp)(w2n cap))as[Room|Full].
+ destruct(room_push_bank_fields s t child base sp cap fp top rv M Fc Ev B S C Room (proj2 Limit) Low Gap Hi Lo Floor Ordered Top Width Run)as(Gl & Bt & Ct).
intros b c Bb Cc;rewrite Bt in Bb;injection Bb as <-;rewrite Ct in Cc;injection Cc as <-;exact(Place base cap B C).
+ destruct(N.lt_ge_cases(w2n cap)1024)as[Grow|Max].
* destruct(grown_push_above_and_fields s t child sp cap fp top rv M Fc Ev S C Hi Lo Floor Ordered ltac:(lia) ltac:(lia) Width Run)as(_ & New).
destruct(New Top)as(ns & Bn & Height & Cn & NewLow & Span & Fpn & Topn & NewOrder).
assert(Sz:w2n(n2w(increase_capacity cap):word 64)=increase_capacity cap)by(rewrite w2n_n2w,N.mod_small;[reflexivity|unfold increase_capacity;change(dimword 64)with 18446744073709551616;lia]).
intros b c Bb Cc;rewrite Bn in Bb;injection Bb as <-;rewrite Cn in Cc;injection Cc as <-;rewrite Sz;right;lia.
* destruct(full_stack_exit s t child sp cap _ M Fc Ev S C Max Full Run)as([Bad|Bad] & _);discriminate Bad.
- change(tag=strlit "EvmErr")in Flow;subst tag;destruct(caught_stack_push s t child sp cap ex M Fc Ev S C Size (proj2 Limit) Run)as(_ & _ & Eq).
intros b c Bb Cc;unfold gas_cell in Bb,Cc;rewrite(f_equal fst Eq:memory t=memory s)in Bb,Cc;exact(Place b c Bb Cc).
Qed.

Import Qz188d.
Theorem frame_open_placement {F} (s t:state 64 F) parent kind msg ret :
mapped s ->empty_word s -> FLOOKUP (globals s) (strlit "ev")=Some(ValWord parent) -> continuation_word s ->
has_word s (strlit "kind") kind -> has_word s (strlit "msg") msg ->
evaluate(function_body guestFn_frame_open,s)=(Some(panSem.Return ret),t) ->
exists child rec l,ret=ValWord child /\FLOOKUP(globals t)(strlit "cur_cont")=Some(ValWord rec) /\
gas_cell t child 88=panSem.Word l /\bank_placement t child rec l.
Proof.
intros M Em Ev Cont K Msg E.
destruct(frame_open_stack_above_logs s t parent kind msg ret M Em Ev Cont K Msg E)as(child & rec & base & l & R & Cur & _ & _ & B8 & L88 & Lb).
exists child,rec,l;split;[exact R|split;[exact Cur|split;[exact L88|]]].
intros b c Bb Cc;rewrite B8 in Bb;injection Bb as <-;left;exact Lb.
Qed.
End Qz188e.

Module Qz188f.
Import Qz68.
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
Import Qzdde Qz3c8.
Import Qz8c Qz190 Qz4c6 Qze66 Qz4c0 Qz4b7 Qzd4 Qz4a.
Import Qze67 Qze6a Qze68 Qz173 Qz479 Qz31e Qze50 Qzdf7 Qz473 Qz2ac Qz120 Qzdb Qze1.
Import Qze6b Qze6c Qz2ee Qz2c2 Qz1a9 Qze65 Qz10 Qzc Qz477 Qz55.
Import Qze72 Qze73 Qze6f Qze71.
Local Opaque guest_table guestAst evaluate dispatcher.
Import Qzf02 Qz4f6.
Import Qzf21 Qzf22 Qzf25 Qze93.
Import Qzf64 Qzf26.
Import Qz1596 Qz1597 Qz1598 Qz1599.
Import Qz1887 Qz1888 Qz1886 Qz1881 Qz1882 Qz1885.
Import Qz1889 Qz3ca Qz3be Qz1374 Qz4b6 Qz3b9 Qz2ec Qz3d2.
Import Qz188b Qz704 Qz466 Qz1b4.
Definition observed_link ev rec a:=record_observation ev rec a /\a<>(rec+n2w 32)%w.
Lemma band_observes_link ev rec p off:
w2n rec+104<=w2n ev ->record_band ev rec p ->off<64 ->off<>32 ->observed_link ev rec(p+n2w off)%w.
Proof.
intros Gap [->|(High & Roof)] Small Diff;split.
- left;exists off;auto.
- intros Eq;apply offset_equal in Eq;change(dimword 64)with 18446744073709551616 in *;lia.
- right;rewrite frame_slot_offset by lia;lia.
- intro Eq;apply(f_equal w2n)in Eq;rewrite !frame_slot_offset in Eq by(pose proof(w2n_lt ev);lia);lia.
Qed.
Lemma nested_link_cells root stack ev rec tail:
nested_frames root stack ((ev,rec)::tail) ->
(forall f,List.In f ((ev,rec)::tail) ->protected_offsets(snd f)link_offsets(observed_link ev rec)) /\
launch_cells root stack (observed_link ev rec).
Proof.
intro Nest;destruct(nested_frame_geometry _ _ _ Nest)as((Fr & Gap & Rest) & Root & Older).
split.
- intros f [<-|In] i I.
+ apply band_observes_link;[exact Gap|left;reflexivity| |];cbv [link_offsets List.In]in I;intuition lia.
+ assert(H:chain_footprint tail(fun a=>w2n ev+280<=w2n a)).
{ inversion Nest;subst;[contradiction|].
match goal with Old:nested_frames _ _ ((?parent,?prev)::?older) |- _ =>
destruct(nested_frame_geometry _ _ _ Old)as(G & _);
exact(parent_cells_above parent prev older (w2n ev+280) G ltac:(lia))end. }
assert(High:w2n ev+280<=w2n(snd f+n2w i)%w).
{ apply(proj2(H f In));cbv[record_offsets List.In link_offsets]in *;tauto. }
split;[now right|];intro Eq;rewrite Eq in High;rewrite frame_slot_offset in High by(pose proof(w2n_lt ev);lia);lia.
- split;[apply band_observes_link;try assumption;lia|].
intros p In off I;apply band_observes_link;[exact Gap|exact(Older p In)| |];cbn[List.In]in I;intuition lia.
Qed.

Theorem preserve_driver_chains {F}(start s t:state 64 F)root stack ev rec tail:
nested_frames root stack ((ev,rec)::tail) ->spill_chain s ev rec ((ev,rec)::tail) ->launch_chain start s root rec stack ->
clock t<=clock s ->(forall a,observed_link ev rec a ->memory t a=memory s a) ->
spill_chain t ev rec ((ev,rec)::tail) /\launch_chain start t root rec stack.
Proof.
intros Nest Spill Launch Time Mem;destruct(nested_link_cells _ _ _ _ _ Nest)as(Links & Root & Others);split.
- exact(transport_spill_links s t ev rec _ _ Spill Links Mem).
- apply(transport_launch_chain start s t root rec stack Launch Time);split;[exact(Mem _ Root)|].
intros p In i I;exact(Mem _ (Others p In i I)).
Qed.
End Qz188f.

Module Qz1890.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qz1374 Qz4ec Qz3d2 Qz3be Qz4b6 Qzde Qz6f5 Qz86a Qz71b Qz86b Qzd4 Qz3b9 Qz18 Qz1 Qz3 Qz2c2 Qz4eb Qz63 Qz2b6 Qz2c0.
Open Scope N_scope.

Lemma older_cells_above_frame root stack ev rec tail :
nested_frames root stack ((ev,rec)::tail) ->chain_footprint tail(fun a=>w2n ev<=w2n a).
Proof.
intros Fm;inversion Fm;subst.
- intros f I;contradiction.
- match goal with H:nested_frames _ _ ((?parent,?prev)::?older) |- _ =>
destruct(nested_frame_geometry _ _ _ H)as(Geo & _);
refine(footprint_implies _ _ _ _ (parent_cells_above parent prev older (w2n prev) Geo (N.le_refl _)))
end;intros a High;lia.
Qed.

Theorem active_bank_from_fields {F}(s:state 64 F) root stack ev rec tail base height cap scratch :
nested_frames root stack ((ev,rec)::tail) ->gas_cell s ev 8=panSem.Word base ->
gas_cell s ev 16=panSem.Word height ->gas_cell s ev 232=panSem.Word cap ->
w2n base+32*w2n cap<=w2n ev ->
(w2n base+32*w2n cap<=w2n rec \/w2n rec+104<=w2n base) ->
w2n height<=w2n cap ->0<w2n cap<=1024 ->w2n scratch<=w2n rec ->
parent_result_bank s ev rec tail /\stack_check(memory s)scratch ev rec tail=true /\
(w2n height<w2n cap ->suspended_bank_check(memory s)ev rec tail=true).
Proof.
intros Frames B H C High Side Sp Limit Order.
destruct(nested_frame_geometry _ _ _ Frames)as(Geo & _).
pose proof(operand_region_below ev rec tail base (w2n cap) Geo (older_cells_above_frame _ _ _ _ _ Frames) High Side)as Region.
assert(Bank:parent_result_bank s ev rec tail)by(exists base,height,cap;auto 8).
split;[exact Bank|split].
- assert(Read:forall i,gas_cell s ev i=panSem.Word(load_table(memory s)ev i))by(intros;apply loaded_word).
rewrite Read in B,H,C;injection B as B;injection H as H;injection C as C.
unfold stack_check;rewrite B,H,C,!Bool.andb_true_iff,stack_region_exact,!N.leb_le,N.ltb_lt;intuition.
- intro Room;apply suspended_bank_exact;split;[exact Bank|unfold parent_push_fits,cell_nat;rewrite H,C;cbn;lia].
Qed.
End Qz1890.

Module Qz1891.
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
Import Qz3 Qz5 Qz1 Qz4d Qz8c Qz67 Qzdd Qz8f Qzef Qzd0 Qza1 Qzed Qzf0 Qzd4 Qz2c.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qzf1.
Import Qz4c Qz42 Qzf2.
Import Qzf3 Qz51 Qz50 Qzd1 Qzf4 Qz5c Qzf5 Qzde Qz68.
Import Qzf6 Qzdb Qz122.
Import MessageFields Qz4e Qz4a Qz40.
Import alignment.
Import Qz1cf Qz1d0.
Import Qz55 Qz2c4 Qz18 Qz2b6.
Import Qz2c2 Qz2c5 Qz3da.
Import Qz3dc Qz1af Qz54 Qz3df Qz3d1 Qz3b9.
Import Qz4a9 Qz4ac Qz1d7.
Import Qz13a.
Import Qz4af Qz4ae Qz4b0 Qz4b1.
Import Qz4b5 Qz190 Qz47a Qz4ad Qz47b Qzeb Qz1c8 Qz171 Qz56 Qzed Qz149.
Import Qz4b8 Qz3cb Qz1bd Qz1b3 Qz1b0 Qz1a9 Qz2e2 Qz1b4 Qz3cf Qzec Qz3be Qz3e1 Qz81.
Import Qz4c7 Qz73f Qz3d3 Qz3de Qz2ee Qz3cc.
Import Qzc Qz1b9 Qz740 Qz3d0 Qz2ed Qz3d2 Qz3ce Qz3c2.
Import SourceSemantics.
Import Qz741 Qz749.
Import Qz74a Qz752 Qz751 Qz750 Qz758.
Import Qz759 Qz3d1 Qz3be.
Lemma local_frame_debit {F}(s t:state 64 F)n:
mapped s ->empty_word s ->frame_chain_layout s ->
(forall e,event_step(dec_clock s)t e ->push_event e=true ->active_operands s) ->
(forall e,event_step(dec_clock s)t e ->immediate_event e=true ->active_operands s /\Qz63.guest_arenas s) ->
(forall e,event_step(dec_clock s)t e ->needs_transition_proof e ->push_event e=false ->immediate_event e=false ->
gas_potential s n ->exists m,gas_potential t m /\m<n) ->
evaluate(frame_iteration,dec_clock s)=(None,t) ->gas_potential s n ->exists m,gas_potential t m /\m<n.
Proof.
intros M Em Geo Operands Immediate Other Run Pot.
destruct(Qz10.source_work_total statement_steps frame_iteration (dec_clock s)) as (j & W).
assert(Cleanup:cleanup_step(dec_clock s)t j ->exists m,gas_potential t m /\m<n).
{ intro Step;apply(Other (frame_cleanup j) Step);[split;exact Logic.I|reflexivity|reflexivity|exact Pot]. }
destruct(runnable_or_cleanup (dec_clock s)t j Run W) as [Clean|Live];[exact(Cleanup Clean)|].
destruct(detailed_frame_row (dec_clock s)t j (proj1 M) Run W) as [Clean|[(b & z & Ret)|(b & z & h & Failed & Path)]];[exact(Cleanup Clean)| |].
- destruct(positive_quote b) eqn:Quoted.
+ unfold positive_quote in Quoted;destruct(paid_opcode b) as [w|] eqn:Q;[apply N.ltb_lt in Quoted|discriminate].
destruct(paid_returned_event s t b w z n M Geo Q Pot Ret) as (m & P & B);exists m;split;[exact P|lia].
+ destruct(push_positive b) eqn:Push.
{ pose proof(Operands _ Ret Push) as Layout;unfold push_positive in Push;destruct(reflected_push_opcode b) as [w|] eqn:Q;[apply N.ltb_lt in Push|discriminate].
destruct(push_returned_event s t b w z n M Geo Layout Q Pot Ret) as (m & P & B);exists m;split;[exact P|lia]. }
destruct(immediate_byte b) eqn:Imm.
{ destruct(Immediate _ Ret Imm) as (Lay & Ar).
destruct(immediate_returned_event s t b z n M Geo Lay Ar (immediate_byte_range b Imm) Pot Ret) as (m & P & B);exists m;split;[exact P|unfold push_byte_price in B;destruct(_=?_) in B;lia]. }
destruct(classical_dec(b=n2w 0 \/b=n2w 91)) as [Known|No].
* apply(basic_event_debit s t b z n (proj1 M) Known (basic_geometry_active s Live (fun ev rec tail Ch=>placed_basic _ _ _ (Geo ev rec tail Ch))) Pot Ret).
* apply(Other (opcode_returned b z) Ret);[split;[exact Quoted|split;[exact(returned_byte_valid (dec_clock s)t b z Ret)|tauto]]|exact Push|exact Imm|exact Pot].
- destruct(positive_quote b) eqn:Quoted.
+ unfold positive_quote in Quoted;destruct(paid_opcode b) as [w|] eqn:Q;[apply N.ltb_lt in Quoted|discriminate].
exact(caught_paid_debit s t b w n M Em Geo Live Q Quoted Pot Path).
+ destruct(push_positive b) eqn:Push.
{ pose proof(Operands _ Failed Push) as Layout;unfold push_positive in Push;destruct(reflected_push_opcode b) as [w|] eqn:Q;[apply N.ltb_lt in Push|discriminate].
exact(caught_push_debit s t b w n M Em Geo Layout Live Q Push Pot Path). }
destruct(immediate_byte b) eqn:Imm.
{ destruct(Immediate _ Failed Imm) as (Lay & Ar).
exact(caught_immediate_debit s t b n M Em Geo Lay Live Ar (immediate_byte_range b Imm) Pot Path). }
destruct(raises_directly b) eqn:B.
* assert(G:frame_chain_layout(state_frame s)).
{ intros ev rec tail Ch;apply(Geo ev rec tail);exact(proj1(same_memory_chain (state_frame s) s _ _ _ eq_refl Ch)). }
exact(invalid_opcode_pays (dec_clock s)t b n (proj1 M) (exception_geometry_active (state_frame s) Live (placed_exception (state_frame s) M Em G)) (potential_memory s (dec_clock s) n eq_refl eq_refl Pot) B Path).
* exact(Other (opcode_failed b z h) Failed (conj Quoted B) Push Imm Pot).
Qed.
End Qz1891.

Module Qz1892.
Import Qz741.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz1e Qz5d5 Qz5f7 Qz1873 Qz89d Qz749 Qz1bd Qz759 Qz6f6 Qz3b9 Qz3c2 Qz2e2 Qz1b4 Qz1b3 Qz3d1 Qz3d2 Qz63 Qz1891 Qz3de Qz74a Qz18 Qz23 Qz450 Qz81 Qze1 Qze3 Qz5 Qz3 Qz1 Qz740 Qz54 Qz2e5 Qzf46 Qzf Qz2c2 Qze6f Qz1da Qz2ac Qz86a Qz3ce Qz3e1.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import Qz8ad Qz6f8 Qz751.
Import Qz188a Qz1881 Qz1890 Qz1597 Qz1374 Qz8b1 Qze93 Qzd4 Qz71b.
Definition executing_allocated_head {F}(s:state 64 F):=exists ev rec tail root stack,
executing_stack_state s ev rec /\spill_chain s ev rec ((ev,rec)::tail) /\nested_frames root stack ((ev,rec)::tail).
Theorem executing_allocated_checks {F}(s:state 64 F)d ev rec tail:
executing_allocated_head s ->frame_inputs s d ev rec tail ->
located_frame_check ev rec tail=true /\forall hp fp scratch,arena_pointers s hp fp scratch ->
parent_result_bank s ev rec tail /\stack_check(memory s)scratch ev rec tail=true.
Proof.
intros (child & cur & rest & root & stack & ((E & R & Empty & Placed) & Bank & Record) & Chain & Nest) (Active & Cur & Read).
unfold active_child in E;unfold active_pointer in Active,Cur;rewrite E in Active;injection Active as <-;rewrite R in Cur;injection Cur as <-.
pose proof(chain_determined s _ _ _ Chain _ (read_frames_sound d s _ _ _ Read))as Eq;injection Eq as <-.
split;[apply located_frame_exact;exact(proj1(nested_frame_geometry _ _ _ Nest))|].
intros hp fp scratch (_ & _ & S).
destruct Bank as(base & cap & top & B & C & T & Order & Side).
destruct Placed as(b & h & c & f & sp & B' & H & C' & Size & Limit & Low & Gap & Rest).
rewrite B in B';injection B' as <-;rewrite C in C';injection C' as <-;rewrite S in T;injection T as <-.
destruct(active_bank_from_fields s root stack child cur rest base h cap scratch Nest B H C Gap Side Size Limit Order)
as(P & Check & _);exact(conj P Check).
Qed.
End Qz1892.

Module Qz1893.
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
Import Qzdde Qz3c8.
Import Qz8c Qz190 Qz4c6 Qze66 Qz4c0 Qz4b7 Qzd4 Qz4a.
Import Qze67 Qze6a Qze68 Qz173 Qz479 Qz31e Qze50 Qzdf7 Qz473 Qz2ac Qz120 Qzdb Qze1.
Import Qze6b Qze6c Qz2ee Qz2c2 Qz1a9 Qze65 Qz10 Qzc Qz477 Qz55.
Import Qze72 Qze73 Qze6f Qze71.
Local Opaque guest_table guestAst evaluate dispatcher.
Import Qze92.
Import Qzf07 Qzf02.
Import Qzf0a Qzf44 Qzf43.
Import Qz1596 Qz3de Qz50 Qz3c9 Qz3e4 Qz8b4 Qze93 Qz704 Qz4e8 Qz3d2.
Import Qz1597 Qz159a Qz1b9 Qz1b0 Qz68.
Import Qz1883 Qz1885 Qz1881.
Import Qz188f Qz188b Qz188a Qz1889 Qz466 Qz3b9 Qz1374 Qze63 Qz2ec Qz1890 Qz1892.
Definition observed_equal {F}(s t:state 64 F)ev rec:=forall a,observed_link ev rec a ->memory t a=memory s a.
Lemma caught_observed {F}(s t:state 64 F)ev rec err rv:
mapped s ->frame_record ev ->w2n rec+104<=w2n ev ->startup_stack s ev rec ->has_word s(strlit "err")err ->
evaluate(exception_fn,s)=(Some(panSem.Return rv),t) ->observed_equal s t ev rec.
Proof.
intros M Fr Gap (Ev & R & Empty & _) Err Run a (Watch & Done).
destruct(exception_frame_keys s t ev rec err rv [] eq_refl M Empty Ev R Fr Gap Err Run)as(_ & Keep).
apply Keep;split;[|exact Done]. intros i I;apply separated_live_slot;[exact(observation_outside ev rec a Gap Watch)| |].
- destruct Fr as(_ & Hi & _);change(w2n ev+280<=2965299200)in Hi;change(dimword 64)with 18446744073709551616;lia.
- cbn[List.In]in I;intuition lia.
Qed.

Lemma checked_frame_observed {F}(s t:state 64 F)ev rec op fuel:
opcode_effect_check stack_effect fuel op=true ->eval s frame_opcode_fetch=Some(ValWord op) ->
mapped s ->frame_record ev ->w2n rec+104<=w2n ev ->executing_stack_state s ev rec ->
evaluate(frame_dispatch_call,s)=(None,t) ->observed_equal s t ev rec.
Proof.
intros Check Fetch M Fr Gap Live Call;set(en:=dispatch_entry s op).
assert(Action:forall z r,evaluate(dispatcher,en)=(r,z) ->finish_or_error r ->
executing_stack_state z ev rec /\observed_equal s z ev rec).
{ intros z r Run Good;unfold opcode_effect_check in Check;destruct(dispatch_route op dispatcher)as[[cost[leaf|]]|]eqn:R;try discriminate Check.
destruct(dispatch_route_sound _ _ _ R en eq_refl)as(_ & Same & _);rewrite Same in Run.
assert(Flow:launch_flow r)by(destruct r;exact Good ||contradiction).
destruct Live as(Stack & Bank & Record);split.
- exact(executing_stack_phrase leaf en z ev rec fuel r Check M Fr Stack Bank Record Run Flow).
- intros a (Observe & _);exact(stack_phrase_cells leaf en z ev rec fuel r Check M Fr Gap (conj Stack(conj Bank Record)) Run Flow a Observe). }
destruct(source_work_total statement_steps frame_dispatch_call s)as(k & W).
destruct(frame_call_execution s t op k (proj1 M) Fetch Call W)as(z & j & J & [(rv & Run & -> & _)|(exn & h & Run & Handler & H & _)]).
- exact(proj2(Action z _ Run Logic.I)).
- destruct(Action z _ Run eq_refl)as(Lz & Before);pose proof(mapped_preserved _ en _ _ Run M)as Mz.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in * end.
destruct(caught_handler_body caught t exn (proj1 Mz) eq_refl Handler)as(err & ls & u & v & _ & Arg & Body & End).
set(entry:=set_locals ls(dec_clock caught))in *;intros a Watch;rewrite(f_equal (@memory 64 F) End:memory t=memory u).
exact(eq_trans(caught_observed entry u ev rec err v Mz Fr Gap (proj1 Lz) Arg Body a Watch)(Before a Watch)).
Qed.

Definition allocated_launch_head {F}(start s:state 64 F):=exists ev rec tail root stack,
executing_stack_state s ev rec /\nested_frames root stack ((ev,rec)::tail) /\
spill_chain s ev rec ((ev,rec)::tail) /\launch_chain start s root rec stack.
End Qz1893.

Module Qz1894.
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
Import Qz8b6 Qzd65 Qzd66 Qzddd Qz18 Qz17c ProtectedGlobal Qz17a Qze3.
Import Qzdde Qze65 Qz2ee Qz2c2 Qz3c8 Qzc Qz10.
Import Qz8c Qz190 Qz4c6 Qzd4.
Import Qze67 Qze6a Qze68 Qz173 Qz479 Qz31e Qze50 Qzdf7 Qz2ac Qz120 Qzdb Qze1.
Import Qze6b Qz4eb Qz4e9 Qzf2 Qz63 Qz2c0 Qz4a.
Import Qz55 Qz4be Qz4b9 Qz4bf Qz4bd Qz4bc Qz50 Qz51 Qz3d2 Qz149.
Import Qz1596 Qze91.
Import Qze72 Qzf64.
Import Qzfb1 Qz1886 Qz1881 Qz1882.


Import Qz1887 Qz188e Qz188c Qz1867 Qz1377 Qz1376 Qz136f Qz1375 Qz1374 Qz136c Qz670 Qze66 Qze6e Qzf23 Qze6d Qz3ab Qz159 Qz4f Qz2b5 Qz1369 Qz1372 Qz4b7 Qz188a Qze93 Qze6f Qz1597 Qz4c4 Qz4c0 Qzf24 Qz473.

Lemma active_cell_classify {F}(s:state 64 F) ev rec hp a:
pair_packet s ev rec ->frame_record ev ->heap_ptr_at s hp ->owned_packet_cell s ev a ->
w2n a+8<=scratchStart \/(w2n rec+104<=w2n a /\forall i,List.In i [8;16;232] ->a<>(ev+n2w i)%w).
Proof.
intros(tab & keys & nodes & ord & c & size & stride & P136 & R & Order & Own & Rb & Lh) Fr Hp A.
pose proof Fr as(_ & Roof & _);change scratchEnd with 2965299200 in Roof.
pose proof Order as(O1 & O2 & O3 & O4 & O5).
pose proof(ready_heap s tab keys nodes ord c size stride R)as(h & Hh & Hl).
unfold heap_ptr_at in Hh,Hp;rewrite Hp in Hh;injection Hh as <-;change(w2n heap_limit)with scratchStart in Hl.
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
assert(Below:forall a,w2n a<w2n ev ->forall i,List.In i [8;16;232] ->a<>(ev+n2w i)%w).
{ intros x X i I E;subst x;rewrite Off in X by(destruct I as[<-|[<-|[<-|[]]]];lia);lia. }
destruct A as[(t' & T' & D)|(l' & L' & i & I & ->)].
- rewrite P136 in T';injection T' as <-.
destruct D as[->|[->|B]].
+ right;rewrite Off by lia;split;[lia|].
intros i I E;apply(f_equal(@w2n 64))in E;rewrite !Off in E by(destruct I as[<-|[<-|[<-|[]]]];lia);destruct I as[<-|[<-|[<-|[]]]];lia.
+ right;rewrite Off by lia;split;[lia|].
intros i I E;apply(f_equal(@w2n 64))in E;rewrite !Off in E by(destruct I as[<-|[<-|[<-|[]]]];lia);destruct I as[<-|[<-|[<-|[]]]];lia.
+ destruct(deletion_log_band s ev hp tab keys nodes ord c size stride Hp R Order a B)as[H|H];[left;lia|].
destruct(deletion_cell_floor s ev hp tab keys nodes ord c size stride Hp R Order a B)as[H2|H2];[left;lia|].
right;split;[lia|apply Below;lia].
- destruct Own as(l & data & count & cp & L88 & _ & Sl & Lp & _).
rewrite L88 in L';injection L' as <-;pose proof(Lh l L88)as Tl.
assert(Li:w2n(l+n2w i)%w=w2n l+i)by(apply frame_slot_offset;destruct I as[<-|[<-|[<-|[]]]];change(dimword 64)with 18446744073709551616;lia).
right;rewrite Li;split;[destruct I as[<-|[<-|[<-|[]]]];lia|apply Below;rewrite Li;destruct I as[<-|[<-|[<-|[]]]];lia].
Qed.






(* stack_push keeps the packet state: room (one slot of the bank and ev+16), growth (scratch below the old
   cursor, which is below the record), caught exception (no change). *)



Import Qz190 Qz4c6 Qz8b1.
(* stack_pop writes only ev+16 (or nothing on exception). *)



Import Qze63 Qz3c9 Qz1893.
Lemma cell_handler_outside {F}(s:state 64 F) ev rec hp a:
pair_packet s ev rec ->frame_record ev ->heap_ptr_at s hp ->scratchStart<=w2n rec ->owned_packet_cell s ev a ->handler_outside ev rec a.
Proof.
intros(tab & keys & nodes & ord & c & size & stride & P136 & R & Order & Own & Rb & Lh) Fr Hp Rlow A.
pose proof Fr as(_ & Roof & _);change scratchEnd with 2965299200 in Roof.
pose proof Order as(O1 & O2 & O3 & O4 & O5).
pose proof(ready_heap s tab keys nodes ord c size stride R)as(h & Hh & Hl).
unfold heap_ptr_at in Hh,Hp;rewrite Hp in Hh;injection Hh as <-;change(w2n heap_limit)with scratchStart in Hl.
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
assert(R32:w2n(rec+n2w 32)%w=w2n rec+32)by(apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
assert(Gen:forall x,(w2n x<w2n rec \/(w2n rec+104<=w2n x /\w2n x<w2n ev)) ->handler_outside ev rec x).
{ intros x X;split;[intros i I E;subst x;rewrite Off in X by(destruct I as[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]];lia);lia|intro E;subst x;rewrite R32 in X;lia]. }
destruct A as[(t' & T' & D)|(l' & L' & i & I & ->)].
- rewrite P136 in T';injection T' as <-.
destruct D as[->|[->|B]].
+ split;[intros i I E;apply(f_equal(@w2n 64))in E;rewrite !Off in E by(destruct I as[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]];lia);destruct I as[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]];lia|].
intro E;apply(f_equal(@w2n 64))in E;rewrite Off,R32 in E by lia;lia.
+ split;[intros i I E;apply(f_equal(@w2n 64))in E;rewrite !Off in E by(destruct I as[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]];lia);destruct I as[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]];lia|].
intro E;apply(f_equal(@w2n 64))in E;rewrite Off,R32 in E by lia;lia.
+ apply Gen;destruct(deletion_log_band s ev hp tab keys nodes ord c size stride Hp R Order a B)as[H|H];[left;lia|].
destruct(deletion_cell_floor s ev hp tab keys nodes ord c size stride Hp R Order a B)as[H2|H2];[left;lia|right;lia].
- destruct Own as(l & data & count & cp & L88 & _ & Sl & Lp & _).
rewrite L88 in L';injection L' as <-;pose proof(Lh l L88)as Tl.
assert(Li:w2n(l+n2w i)%w=w2n l+i)by(apply frame_slot_offset;destruct I as[<-|[<-|[<-|[]]]];change(dimword 64)with 18446744073709551616;lia).
apply Gen;right;rewrite Li;destruct I as[<-|[<-|[<-|[]]]];lia.
Qed.

(* The caught exception handler keeps the packet state. *)
Theorem exception_keeps_packet {F}(s t:state 64 F) root stack ev rec tail hp err rv:
nested_frames root stack ((ev,rec)::tail) ->packet_state s ev rec tail ->heap_ptr_at s hp ->mapped s ->
empty_word s ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->
scratchStart<=w2n rec ->has_word s(strlit "err")err ->
evaluate(exception_fn,s)=(Some(panSem.Return rv),t) ->packet_state t ev rec tail.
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
apply(packet_state_precise s t root stack ev rec tail hp N Ps Hp).
- exact(proj1(evaluate_invariants _ _ _ _ Run)).
- intros low(h & H & Bd);exists h;rewrite(Keys _ (or_introl eq_refl));exact(conj H Bd).
- intros a A;exact(Keep a(cell_handler_outside s ev rec hp a(full_pair s ev rec Act)Fe Hp Rlow A)).
- intros a A;apply Keep,Gen;right;exact A.
- intros p q b len In Rs a Cw;apply Keep,Gen;left.
destruct(reserved_allocated s p q b len a(full_pair s p q(Tl p q In))Rs Cw)as(h & _ & Lo2 & Hb).
change(w2n heap_limit)with scratchStart in Hb;lia.
Qed.
End Qz1894.

Module Qz1895.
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
Import Qzdde Qz3c8.
Import Qz8c Qz190 Qz4c6 Qze66 Qz4c0 Qz4b7 Qzd4 Qz4a.
Import Qze67 Qze6a Qze68 Qz173 Qz479 Qz31e Qze50 Qzdf7 Qz473 Qz2ac Qz120 Qzdb Qze1.
Import Qze6b Qze6c Qz2ee Qz2c2 Qz1a9 Qze65 Qz10 Qzc Qz477 Qz55.
Import Qze72 Qze73 Qze6f Qze71.
Local Opaque guest_table guestAst evaluate dispatcher.
Import Qzf02 Qz4f6.
Import Qzf21 Qzf22 Qzf25 Qze93.
Import Qzf64 Qzf26.
Import Qz1596 Qz1597 Qz1598 Qz1599.
Import Qz1887 Qz1888 Qz1886 Qz1881 Qz1882 Qz1885.
Import Qz3ca Qz3be Qz1374 Qz4b6 Qz3b9 Qz2ec Qz3d2.

Import Qz4bd Qz188b Qz1889 Qzf24 Qze6e Qzf23 Qze6d Qz4c4.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Definition bank_apart {F}(s:state 64 F)(ev a:word 64):=forall base cap,
gas_cell s ev 8=panSem.Word base ->gas_cell s ev 232=panSem.Word cap ->w2n a+8<=w2n base \/w2n base+32*w2n cap<=w2n a.
Definition kept_class(ev rec a:word 64):=(w2n a+8<=scratchStart \/w2n rec+104<=w2n a) /\
forall i,List.In i [0;8;16;64;104;184;232] ->a<>(ev+n2w i)%w.

(* Every stack writer keeps a classified cell apart from the operand bank, and keeps it apart. *)
Lemma packet_stack_writer {F} stmt (s:state 64 F) ev rec a value:
mapped s ->frame_record ev ->w2n rec+104<=w2n ev ->kept_class ev rec a ->
forall site f args,stack_effect f=true ->calls_here site f args ->
preserves_invocation stmt s (fun x=>executing_stack_words x ev rec /\bank_apart x ev a /\memory x a=value) site f args.
Proof.
intros M Fr Gap (Lev & Away) site f args Check Here x p ls rt o z At (Words & Ba & Old) Enter Body Good.
split;[exact(executing_stack_writer stmt s ev rec M Fr site f args Check Here x p ls rt o z At Words Enter Body Good)|].
rewrite <-Old;destruct Words as((Ex & Cur & Empty & St) & Bank & Rx).
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof(proj1(proj2 Fr))as Hi;change(w2n ev+280<=2965299200)in Hi.
assert(Off:forall i,i<280 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
assert(Fd:forall j,List.In j [8;232] ->forall i,List.In i [0;16;64;104;184] ->(ev+n2w j)%w<>(ev+n2w i)%w).
{ intros j J i I E;apply(f_equal(@w2n 64))in E;rewrite !Off in E by(destruct J as[<-|[<-|[]]];destruct I as[<-|[<-|[<-|[<-|[<-|[]]]]]];lia);
destruct J as[<-|[<-|[]]];destruct I as[<-|[<-|[<-|[<-|[<-|[]]]]]];lia. }
assert(Transfer:forall y:state 64 F,memory y(ev+n2w 8)%w=memory x(ev+n2w 8)%w ->memory y(ev+n2w 232)%w=memory x(ev+n2w 232)%w ->bank_apart y ev a).
{ intros y K8 K232 base cap B C;unfold gas_cell in B,C;rewrite K8 in B;rewrite K232 in C;exact(Ba base cap B C). }
unfold stack_effect in Check;repeat rewrite orb_true_iff in Check;destruct Check as[[Slot|Pop]|Push].
- destruct mark_slot_programs as(Calls & Globals);pose proof Enter as(vs & _ & L & _);rewrite(proj1 Mx)in L.
pose proof(slot_calls_checked _ _ Calls f vs p ls rt Slot L)as Foot.
set(en:=set_locals ls(dec_clock x))in *.
assert(Keep:forall addr,(forall i,List.In i mark_safe_slots ->addr<>(ev+n2w i)%w) ->memory z addr=memory x addr).
{ intros addr Ap.
pose proof(frame_slots_separate p en ev _ _ addr (proj1 Mx) Ex (slot_globals_checked _ _ Globals)
(slot_calls_checked _ _ Calls) Foot Ap)as Safe.
exact(run_memory_cell p en addr (proj1 Mx) Safe (p,en)(reached_root _ _)(Qz17b.checked_callee _ _ _ _ _ _ (proj1 Mx) Enter) o z Body). }
split.
+ apply Transfer;apply Keep;intros i I;apply Fd;[cbn;auto|cbn in I|-*;tauto|cbn;auto|cbn in I|-*;tauto].
+ apply Keep;intros i I;apply Away;cbn in I|-*;tauto.
- apply bool_decide_spec in Pop;subst f;pose proof Enter as(vs & _ & L & _).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ (proj1 Mx) Qz4b5.stack_lookup L)as ->.
set(en:=set_locals ls(dec_clock x))in *;destruct o as[[| | | |rv|tag ex|evt]|];try contradiction Good.
+ destruct(active_frame_read en ev 16 Mx Fr Ex ltac:(lia) eq_refl)as(sp & Read).
destruct(stack_pop_frame en z ev sp rv Ex Read Body)as(_ & _ & K).
split;[apply Transfer;apply K;[apply(Fd 8 ltac:(cbn;auto) 16 ltac:(cbn;auto))|apply(Fd 232 ltac:(cbn;auto) 16 ltac:(cbn;auto))]|apply K,Away;cbn;auto 8].
+ pose proof(pop_exception_memory en z tag ex (proj1 Mx) Body)as Eq.
pose proof(f_equal fst Eq:memory z=memory en)as Mem.
split;[apply Transfer;rewrite Mem;reflexivity|rewrite Mem;reflexivity].
- apply bool_decide_spec in Push;subst f;destruct(stack_push_entry_width x args p ls rt(proj1 Mx) Enter)as(-> & Width).
set(en:=set_locals ls(dec_clock x))in *.
pose proof St as(base & sp & cap & fp & top & B & S & C & Size & Limit & Low & Fit & Hp & Lo & Floor & Ordered & Top).
destruct Bank as(base' & cap' & top' & B' & C' & Hp' & Below & Apart).
rewrite B in B';injection B' as <-;rewrite C in C';injection C' as <-;rewrite Hp in Hp';injection Hp' as <-.
pose proof(Ba base cap B C)as Bb.
destruct o as[[| | | |rv|tag ex|evt]|];try contradiction Good.
+ destruct(N.lt_ge_cases(w2n sp)(w2n cap))as[Room|Full].
* destruct(room_push_bank_fields en z ev base sp cap fp top rv Mx Fr Ex B S C Room (proj2 Limit) Low Fit Hp Lo Floor Ordered Top Width Body)as(_ & Bt & Ct).
pose proof(returning_stack_push_frame en z ev base cap sp rv Mx Fr Ex B S C Room (proj2 Limit) ltac:(change(dimword 64)with 18446744073709551616;lia) Width Body)as Keep.
split.
-- intros b c Bz Cz;rewrite Bt in Bz;injection Bz as <-;rewrite Ct in Cz;injection Cz as <-;exact Bb.
-- apply Keep;[unfold outside_interval;lia|apply Away;cbn;auto].
* destruct(N.lt_ge_cases(w2n cap)1024)as[Grow|Max].
-- destruct(grown_push_above_and_fields en z ev sp cap fp top rv Mx Fr Ex S C Hp Lo Floor Ordered ltac:(lia) ltac:(lia) Width Body)as(Above & New).
pose proof(returning_grown_push_heap en z ev sp cap fp top rv Mx Fr Ex S C Hp Lo Floor Ordered ltac:(lia) ltac:(lia) Width Body)as Heap.
destruct(New Top)as(ns & Bn & Height & Cn & NewLow & Span & Fpn & Topn & NewOrder).
split.
++ intros b c Bz Cz;rewrite Bn in Bz;injection Bz as <-;rewrite Cn in Cz;injection Cz as <-.
assert(Sz:w2n(n2w(increase_capacity cap):word 64)=increase_capacity cap)by(rewrite w2n_n2w,N.mod_small;[reflexivity|unfold increase_capacity;change(dimword 64)with 18446744073709551616;lia]).
rewrite Sz;destruct Lev;lia.
++ destruct Lev as[H|H];[exact(Heap a H)|apply Above;[lia|intros i I;apply Away;destruct I as[<-|[<-|[<-|[]]]];cbn;auto 8]].
-- destruct(full_stack_exit en z ev sp cap _ Mx Fr Ex S C Max Full Body)as([Bad|Bad] & _);discriminate Bad.
+ change(tag=strlit "EvmErr")in Good;subst tag;destruct(caught_stack_push en z ev sp cap ex Mx Fr Ex S C Size (proj2 Limit) Body)as(_ & _ & Eq).
pose proof(f_equal fst Eq:memory z=memory en)as Mem.
split;[apply Transfer;rewrite Mem;reflexivity|rewrite Mem;reflexivity].
Qed.

Theorem stack_phrase_kept {F}stmt(s t:state 64 F)ev rec fuel r a:
checked_effects(effect_function stack_effect fuel)stmt=true ->mapped s ->frame_record ev ->w2n rec+104<=w2n ev ->
executing_stack_words s ev rec ->bank_apart s ev a ->kept_class ev rec a ->evaluate(stmt,s)=(r,t) ->launch_flow r ->
memory t a=memory s a.
Proof.
intros Check M Fr Gap Live Ba Cls Run Flow.
set(P:=fun x:state 64 F=>executing_stack_words x ev rec /\bank_apart x ev a /\memory x a=memory s a).
assert(Transfer:forall x y,memory_globals y=memory_globals x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y).
{ intros x y Eq D B ((Stack & Bank & Record) & Bx & Old);pose proof(f_equal fst Eq:memory y=memory x)as Mem.
split;[split;[exact(startup_stack_data x y ev rec Eq Stack)|split;[exact(bank_exclusion_data x y ev rec Eq Bank)|exact(Qz1885.same_record x y Eq Record)]]|].
split;[intros base cap Bb Cc;unfold gas_cell in Bb,Cc;rewrite Mem in Bb,Cc;exact(Bx base cap Bb Cc)|now rewrite Mem]. }
exact(proj2(proj2(checked_effects_sound stmt s P Transfer _ (checked_function_invocation stmt s P Transfer stack_effect
(packet_stack_writer stmt s ev rec a (memory s a) M Fr Gap Cls) M fuel) M stmt Check s r t (reached_root _ _) (conj Live(conj Ba eq_refl)) Run Flow))).
Qed.

Import Qz188c Qz1894 Qz188e Qz1376 Qz136f Qz1377 Qz1867 Qz136c Qz1374 Qz1577 Qz1576 Qzdde Qze6c Qz1369 Qz1372.

Lemma active_cell_shape {F}(s:state 64 F) ev rec hp a:
pair_packet s ev rec ->frame_record ev ->heap_ptr_at s hp ->owned_packet_cell s ev a ->
w2n a+8<=scratchStart \/(w2n rec+104<=w2n a /\w2n a<w2n ev) \/a=(ev+n2w 88)%w \/a=(ev+n2w 136)%w.
Proof.
intros(tab & keys & nodes & ord & c & size & stride & P136 & R & Order & Own & Rb & Lh) Fr Hp A.
pose proof Fr as(_ & Roof & _);change scratchEnd with 2965299200 in Roof.
pose proof Order as(O1 & O2 & O3 & O4 & O5).
pose proof(ready_heap s tab keys nodes ord c size stride R)as(h & Hh & Hl).
unfold heap_ptr_at in Hh,Hp;rewrite Hp in Hh;injection Hh as <-;change(w2n heap_limit)with scratchStart in Hl.
destruct A as[(t' & T' & D)|(l' & L' & i & I & ->)].
- rewrite P136 in T';injection T' as <-.
destruct D as[->|[->|B]];[right;right;left;reflexivity|right;right;right;reflexivity|].
destruct(deletion_log_band s ev hp tab keys nodes ord c size stride Hp R Order a B)as[H|H];[left;lia|].
destruct(deletion_cell_floor s ev hp tab keys nodes ord c size stride Hp R Order a B)as[H2|H2];[left;lia|right;left;lia].
- destruct Own as(l & data & count & cp & L88 & _ & Sl & Lp & _).
rewrite L88 in L';injection L' as <-;pose proof(Lh l L88)as Tl.
assert(Li:w2n(l+n2w i)%w=w2n l+i)by(apply frame_slot_offset;destruct I as[<-|[<-|[<-|[]]]];change(dimword 64)with 18446744073709551616;lia).
right;left;rewrite Li;destruct I as[<-|[<-|[<-|[]]]];lia.
Qed.

(* A checked stack phrase keeps the packet state. *)
Theorem stack_phrase_packet {F}stmt(s t:state 64 F) root stack ev rec tail l hp fuel r:
checked_effects(effect_function stack_effect fuel)stmt=true ->mapped s ->
nested_frames root stack ((ev,rec)::tail) ->packet_state s ev rec tail ->heap_ptr_at s hp ->
executing_stack_words s ev rec ->gas_cell s ev 88=panSem.Word l ->bank_placement s ev rec l ->
evaluate(stmt,s)=(r,t) ->launch_flow r ->packet_state t ev rec tail.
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
apply(packet_state_precise s t root stack ev rec tail hp N Ps Hp).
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

(* Bank placement and the log header handle survive every stack writer and hence checked stack phrases. *)
Lemma placement_stack_writer {F} stmt (s:state 64 F) ev rec l:
mapped s ->frame_record ev ->w2n rec+104<=w2n ev ->
forall site f args,stack_effect f=true ->calls_here site f args ->
preserves_invocation stmt s (fun x=>executing_stack_words x ev rec /\bank_placement x ev rec l /\gas_cell x ev 88=panSem.Word l) site f args.
Proof.
intros M Fr Gap site f args Check Here x p ls rt o z At (Words & Pl & L88) Enter Body Good.
split;[exact(executing_stack_writer stmt s ev rec M Fr site f args Check Here x p ls rt o z At Words Enter Body Good)|].
pose proof Words as((Ex & Cur & Empty & St) & Bank & Rx).
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof(proj1(proj2 Fr))as Hi;change(w2n ev+280<=2965299200)in Hi.
assert(Off:forall i,i<280 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
assert(Fd:forall j,List.In j [8;88;232] ->forall i,List.In i [0;16;64;104;184] ->(ev+n2w j)%w<>(ev+n2w i)%w).
{ intros j J i I E;apply(f_equal(@w2n 64))in E;
destruct J as[<-|[<-|[<-|[]]]];destruct I as[<-|[<-|[<-|[<-|[<-|[]]]]]];rewrite !Off in E by lia;lia. }
assert(Transfer:forall y:state 64 F,(forall j,List.In j [8;88;232] ->memory y(ev+n2w j)%w=memory x(ev+n2w j)%w) ->
bank_placement y ev rec l /\gas_cell y ev 88=panSem.Word l).
{ intros y K;split;[intros b c Bb Cc;unfold gas_cell in Bb,Cc;rewrite K in Bb,Cc by(cbn;auto);exact(Pl b c Bb Cc)|unfold gas_cell;rewrite K by(cbn;auto);exact L88]. }
unfold stack_effect in Check;repeat rewrite orb_true_iff in Check;destruct Check as[[Slot|Pop]|Push].
- destruct mark_slot_programs as(Calls & Globals);pose proof Enter as(vs & _ & L & _);rewrite(proj1 Mx)in L.
pose proof(slot_calls_checked _ _ Calls f vs p ls rt Slot L)as Foot.
set(en:=set_locals ls(dec_clock x))in *.
apply Transfer;intros j J.
pose proof(frame_slots_separate p en ev _ _ (ev+n2w j)%w (proj1 Mx) Ex (slot_globals_checked _ _ Globals)
(slot_calls_checked _ _ Calls) Foot ltac:(intros i I;apply Fd;[exact J|cbn in I|-*;tauto]))as Safe.
exact(run_memory_cell p en _ (proj1 Mx) Safe (p,en)(reached_root _ _)(Qz17b.checked_callee _ _ _ _ _ _ (proj1 Mx) Enter) o z Body).
- apply bool_decide_spec in Pop;subst f;pose proof Enter as(vs & _ & L & _).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ (proj1 Mx) Qz4b5.stack_lookup L)as ->.
set(en:=set_locals ls(dec_clock x))in *;destruct o as[[| | | |rv|tag ex|evt]|];try contradiction Good.
+ destruct(active_frame_read en ev 16 Mx Fr Ex ltac:(lia) eq_refl)as(sp & Read).
destruct(stack_pop_frame en z ev sp rv Ex Read Body)as(_ & _ & K).
apply Transfer;intros j J;apply K;apply(Fd j J 16 ltac:(cbn;auto)).
+ pose proof(f_equal fst(pop_exception_memory en z tag ex (proj1 Mx) Body):memory z=memory en)as Mem.
apply Transfer;intros j J;rewrite Mem;reflexivity.
- apply bool_decide_spec in Push;subst f;destruct(stack_push_entry_width x args p ls rt(proj1 Mx) Enter)as(-> & Width).
set(en:=set_locals ls(dec_clock x))in *.
pose proof(push_keeps_placement en z ev rec l o Mx Fr Ex St Bank Width Pl Body Good)as Pz.
pose proof St as(base & sp & cap & fp & top & B & S & C & Size & Limit & Low & Fit & Hp & Lo & Floor & Ordered & Top).
split;[exact Pz|].
destruct o as[[| | | |rv|tag ex|evt]|];try contradiction Good.
+ destruct(N.lt_ge_cases(w2n sp)(w2n cap))as[Room|Full].
* pose proof(returning_stack_push_frame en z ev base cap sp rv Mx Fr Ex B S C Room (proj2 Limit) ltac:(change(dimword 64)with 18446744073709551616;lia) Width Body)as Keep.
unfold gas_cell;rewrite Keep;[exact L88|unfold outside_interval;rewrite Off by lia;lia|intro E;apply(f_equal(@w2n 64))in E;rewrite !Off in E by lia;lia].
* destruct(N.lt_ge_cases(w2n cap)1024)as[Grow|Max].
-- destruct(grown_push_above_and_fields en z ev sp cap fp top rv Mx Fr Ex S C Hp Lo Floor Ordered ltac:(lia) ltac:(lia) Width Body)as(Above & _).
unfold gas_cell;rewrite Above;[exact L88|rewrite Off by lia;lia|intros i I E;apply(f_equal(@w2n 64))in E;destruct I as[<-|[<-|[<-|[]]]];rewrite !Off in E by lia;lia].
-- destruct(full_stack_exit en z ev sp cap _ Mx Fr Ex S C Max Full Body)as([Bad|Bad] & _);discriminate Bad.
+ change(tag=strlit "EvmErr")in Good;subst tag;destruct(caught_stack_push en z ev sp cap ex Mx Fr Ex S C Size (proj2 Limit) Body)as(_ & _ & Eq).
unfold gas_cell;rewrite(f_equal fst Eq:memory z=memory en);exact L88.
Qed.

Theorem stack_phrase_placement {F}stmt(s t:state 64 F)ev rec l fuel r:
checked_effects(effect_function stack_effect fuel)stmt=true ->mapped s ->frame_record ev ->w2n rec+104<=w2n ev ->
executing_stack_words s ev rec ->bank_placement s ev rec l ->gas_cell s ev 88=panSem.Word l ->evaluate(stmt,s)=(r,t) ->launch_flow r ->
bank_placement t ev rec l /\gas_cell t ev 88=panSem.Word l.
Proof.
intros Check M Fr Gap Live Pl L88 Run Flow.
set(P:=fun x:state 64 F=>executing_stack_words x ev rec /\bank_placement x ev rec l /\gas_cell x ev 88=panSem.Word l).
assert(Transfer:forall x y,memory_globals y=memory_globals x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y).
{ intros x y Eq D B ((Stack & Bank & Record) & Px & Lx);pose proof(f_equal fst Eq:memory y=memory x)as Mem.
split;[split;[exact(startup_stack_data x y ev rec Eq Stack)|split;[exact(bank_exclusion_data x y ev rec Eq Bank)|exact(Qz1885.same_record x y Eq Record)]]|].
split;[intros b c Bb Cc;unfold gas_cell in Bb,Cc;rewrite Mem in Bb,Cc;exact(Px b c Bb Cc)|unfold gas_cell in *;now rewrite Mem]. }
exact(proj2(checked_effects_sound stmt s P Transfer _ (checked_function_invocation stmt s P Transfer stack_effect
(placement_stack_writer stmt s ev rec l M Fr Gap) M fuel) M stmt Check s r t (reached_root _ _) (conj Live(conj Pl L88)) Run Flow)).
Qed.
End Qz1895.

Module Qz1896.
Import Base Classical.
Import words.
Import finite_map.
Import list.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Parameters.
Import Qz1210 Qz1212 Qz318 Qz3ad Qz319 Qz3ae Qz2db Qz5be Qz7c1 Qz31e Qz3ab Qz81 Qze1 Qz5 Qz3 Qz4f Qz159.

Import Qzf4d Qz148 Qz1b3.
Open Scope N_scope.
Local Opaque evaluate guest_table.




(* The heap floor at an iteration's start still holds at its finish_dispatch site (pop gap P1). *)



Import Qz1273 Qz135f Qz6c0 Qzd4 Qz8c Qz4a.
(* Pop adapter for P2: a heap-relocated deletion table is clear of any word outside its whole array span. *)
Lemma heap_ready_clear {F}(s:state 64 F) tab ok on oo oc size stride a:
deletion_ready s tab ok on oo oc size stride ->
(forall keys ord cap,gas_cell s tab 32=panSem.Word keys ->gas_cell s tab 48=panSem.Word ord ->
gas_cell s tab 80=panSem.Word(n2w cap) ->cap<134217728 ->w2n keys<=w2n ord ->w2n a+8<=w2n keys \/w2n ord+(cap+1)*8<=w2n a) ->
forall ns,gas_cell s tab 40=panSem.Word ns ->w2n ns<scratchStart ->deletion_arrays_clear s tab stride a.
Proof.
intros R Apart ns N40 Heap keys nodes ord cap K N O C Small.
pose proof R as(keys' & nodes' & ord' & pos & next & root & tag & cap' & (O' & Head & Lay & Rs) & KN & Mapped & Shape & Nc & Ev & C2 & Cb & Sb & Bsz & Width & An & Hi & Floor & Place).
pose proof Lay as(_ & _ & _ & _ & _ & _ & _ & _ & Ks & Ns & _ & Os).
assert(V80:gas_cell s tab 80=panSem.Word(n2w cap'))by exact(proj2(Head 80 _(or_intror(or_intror(or_introl eq_refl))))).
rewrite V80 in C;injection C as Eq.
rewrite !N.mod_small in Eq by(change(dimword 64)with 18446744073709551616 in *;lia);subst cap.
rewrite(proj2 Ks)in K;injection K as <-.
rewrite(proj2 Ns)in N;injection N as <-.
rewrite(proj2 Os)in O;injection O as <-.
rewrite(proj2 Ns)in N40;injection N40 as <-.
change(w2n heap_limit)with scratchStart in *.
destruct Place as[(Ek & En & Eo & Ec & Hn & _)|(Sk & KE & NO & _)];[lia|].
destruct(Apart keys' ord' cap'(proj2 Ks)(proj2 Os)V80 Cb ltac:(nia))as[Lo|Hi'];unfold seg_apart;repeat split;lia.
Qed.
End Qz1896.

Module Qz1897.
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
Import Qzdde Qz3c8.
Import Qz8c Qz190 Qz4c6 Qze66 Qz4c0 Qz4b7 Qzd4 Qz4a.
Import Qze67 Qze6a Qze68 Qz173 Qz479 Qz31e Qze50 Qzdf7 Qz473 Qz2ac Qz120 Qzdb Qze1.
Import Qze6b Qze6c Qz2ee Qz2c2 Qz1a9 Qze65 Qz10 Qzc Qz477 Qz55.
Import Qze72 Qze73 Qze6f Qze71.
Local Opaque guest_table guestAst evaluate dispatcher.
Import Qzf02.
Import Qzf04 Qz4f4 Qz4f0 Qz755 Qz4f2 Qz197 Qzf05 Qz68 Qz4f6.
Import Qz4b7 Qz4bc Qzd1 Qzdd Qz4b9 Qze6f Qz51 Qz40 Qz9d.
Import asm.
Import lemmas.
Import Qzf06 Qz8ce Qz4d Qz150.
Import Qz491 Qz48e Qze6b Qzf07 Qz7 Qz149 Qz3d2.
Import asm.
Import lemmas.
Import Qzf09 Qzf08 Qze93.
Import Qz1576.
Import Qz157e.
Section SwapInvariantMem.
Context {F:Type} (ev rec:word 64)(P:state 64 F->Prop).
Hypothesis data:forall s t,memory_globals t=memory_globals s ->memaddrs t=memaddrs s ->P s ->P t.
Hypothesis stack:forall s,P s ->startup_stack s ev rec.
Hypothesis phrase:forall stmt s t fuel r,checked_effects(effect_function stack_effect fuel)stmt=true ->
mapped s ->frame_record ev ->P s ->evaluate(stmt,s)=(r,t) ->launch_flow r ->P t.
Hypothesis positions:forall s t i j sp rv,mapped s ->frame_record ev ->has_word s(strlit "i")i ->has_word s(strlit "j")j ->
gas_cell s ev 16=panSem.Word sp ->w2n i<w2n sp ->w2n j<w2n sp ->P s ->
evaluate(function_body guestFn_stack_swap_positions,s)=(Some(panSem.Return rv),t) ->P t.
Lemma swap_call_invariant_mem (s t:state 64 F) item sp r:
mapped s ->frame_record ev ->has_word s(strlit "item")item ->gas_cell s ev 16=panSem.Word sp ->w2n item<w2n sp ->
P s ->evaluate(swap_call,s)=(r,t) ->launch_flow r ->
P t.
Proof.
intros M Fr Item Height Fits Live E Flow;unfold swap_call in E;rewrite evaluate_eqn in E;cbn[evaluate_body swap_args extra.OPT_MMAP eval]in E;rewrite Item in E;cbn[option.OPTION_BIND]in E.
assert(Fn:FLOOKUP guest_table(strlit "stack_swap_positions")=Some([(strlit "i",One);(strlit "j",One)],(function_body guestFn_stack_swap_positions,One)))by(vm_compute;reflexivity).
unfold lookup_code in E;rewrite(proj1 M),Fn in E;destruct(_ && _)%bool in E;[|injection E as <- <-;contradiction].
destruct(clock s=?0)in E;[injection E as <- <-;contradiction|];rewrite fix_clock_evaluate in E.
lazymatch type of E with context[evaluate(function_body guestFn_stack_swap_positions,?st)]=>set(en:=st)in E end.
destruct(evaluate(function_body guestFn_stack_swap_positions,en))as[[res|]u]eqn:Body;try rewrite Body in E.
2:{ injection E as <- <-;contradiction. }
destruct res as[| | | |v|tag ex|evt];try solve[injection E as <- <-;contradiction].
- destruct(negb _)in E;injection E as <- <-;[contradiction|].
apply(data u (set_locals (locals s) u) eq_refl eq_refl);exact(positions en u (n2w 0) item sp _ M Fr eq_refl eq_refl Height ltac:(change(0<w2n sp);lia) Fits (data s en eq_refl eq_refl Live) Body).
- injection E as <- <-;change(tag=strlit "EvmErr")in Flow;subst tag.
exfalso;exact(evm_error_free_sound (fun _=>false)(fun _ Bad=>False_rect _ ltac:(discriminate Bad)) (function_body guestFn_stack_swap_positions) eq_refl en u _ (proj1 M) Body).
Qed.
Theorem op_swap_invariant_mem (s t:state 64 F) item r:
mapped s ->frame_record ev ->has_word s(strlit "item")item ->
P s ->evaluate(function_body guestFn_op_swap,s)=(r,t) ->finish_or_error r ->
P t.
Proof.
intros M Fr Item Live Run Flow;rewrite swap_shape,evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(push_charge(n2w 1),s))as[[err|]x]eqn:Charge in Run.
- injection Run as <- <-;exact(phrase _ s x 1 _ (push_charge_checked _) M Fr Live Charge Flow).
- pose proof(phrase _ s x 1 _ (push_charge_checked _) M Fr Live Charge Logic.I)as Lx.
pose proof(mapped_preserved _ _ _ _ Charge M)as Mx.
pose proof(stack x Lx)as(V & _ & _ & (_base & sp & _cap & _fp & _top & _ & Height & _)).
assert(It:has_word x(strlit "item")item)by(unfold has_word;rewrite(discard_call_locals _ _ _ _ Charge);exact Item).
assert(H:eval x(gas_load(strlit "ev")16)=Some(ValWord sp))by(apply(frame_slot_read x ev _ _ V);[apply(scalar_frame_access x ev _ Mx Fr);[lia|reflexivity]|exact Height]).
assert(Guard:eval x swap_guard=Some(@ValWord 64 (if w2n sp<=?w2n item then n2w 1 else n2w 0))).
{ unfold swap_guard;change(match FLOOKUP(locals x)(strlit "item") with Some(Val(panSem.Word a))=>match eval x(gas_load(strlit "ev")16)with Some(Val(panSem.Word b))=>Some(@ValWord 64 (if word_cmp NotLower a b then n2w 1 else n2w 0))|_=>None end|_=>None end=Some(@ValWord 64 (if w2n sp<=?w2n item then n2w 1 else n2w 0))).
rewrite It,H;cbn[ValWord word_cmp];rewrite word_lo_w2n;destruct(w2n item<?w2n sp)eqn:L, (w2n sp<=?w2n item)eqn:R;try reflexivity;apply N.ltb_lt in L || apply N.ltb_ge in L;apply N.leb_le in R || apply N.leb_gt in R;lia. }
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in Run;cbn[evaluate_body]in Run;rewrite Guard in Run.
destruct(w2n sp<=?w2n item)eqn:Test;cbn[ValWord]in Run.
+ change(negb(bool_decide(n2w 1=n2w 0:>word 64)))with true in Run;cbn iota in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body eval]in Run;destruct(FLOOKUP(eshapes x)(strlit "EvmErr"))in Run;[destruct(_ && _)%bool in Run|];injection Run as <- <-;first[exact Lx|exact(data x (empty_locals x) eq_refl eq_refl Lx)].
+ change(negb(bool_decide(n2w 0=n2w 0:>word 64)))with false in Run;cbn iota in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
apply N.leb_gt in Test;destruct(evaluate(swap_call,x))as[[err|]u]eqn:Swap in Run.
* injection Run as <- <-;exact(swap_call_invariant_mem x u item sp _ Mx Fr It Height Test Lx Swap Flow).
* pose proof(swap_call_invariant_mem x u item sp _ Mx Fr It Height Test Lx Swap Logic.I)as Lu.
exact(phrase swap_end u t 1 r eq_refl (mapped_preserved _ _ _ _ Swap Mx) Fr Lu Run ltac:(destruct r as[[| | | |v|tag ex|evt]|];exact Flow || contradiction)).
Qed.
Theorem swap_dispatch_invariant_mem b (s t:state 64 F) r:
144<=b<=159 ->has_word s(strlit "op")(n2w b) ->mapped s ->frame_record ev ->
P s ->evaluate(dispatcher,s)=(r,t) ->finish_or_error r ->
P t.
Proof.
intros Range O M Fr Live Run Good;pose proof(swap_byte_route b Range)as L.
unfold Qzf09.routed_leaf in L;destruct(dispatch_route _ _)as[[cost [leaf|]]|]eqn:R;try discriminate L;injection L as ->.
destruct(dispatch_route_sound _ _ _ R s O)as(_ & Path & _);rewrite Path in Run.
set(en:=set_locals(swap_locals(n2w(b-143)))(dec_clock s)).
assert(A:has_word en(strlit "item")(n2w(b-143)))by(unfold has_word,en,swap_locals;cbn[locals set_locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Exit:exists result u,evaluate(function_body guestFn_op_swap,en)=(result,u) /\finish_or_error result /\memory_globals t=memory_globals u).
{ destruct r as[[| | | |v|tag ex|evt]|];try contradiction.
- destruct(swap_leaf_returns b s t v Range (proj1 M) O Run)as(value & u & Body & End);exists(Some(panSem.Return value)),u;auto.
- change(tag=strlit "EvmErr")in Good;subst tag;destruct(swap_leaf_exception b s t ex Range (proj1 M) O Run)as(u & Body & End);exists(Some(Exception(strlit "EvmErr")ex)),u;exact(conj Body(conj eq_refl End)). }
destruct Exit as(result & u & Body & G & End).
pose proof(op_swap_invariant_mem en u _ result M Fr A (data s en eq_refl eq_refl Live) Body G)as Lu.
apply(data u t End);[|exact Lu].
rewrite(proj1(evaluate_invariants _ _ _ _ Run)).
exact(eq_sym(proj1(evaluate_invariants _ _ _ _ Body))).
Qed.
End SwapInvariantMem.
End Qz1897.

Module Qz1898.
Import Qzd4.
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
Import Qz1e Qze5c Qz1870 Qz5d5 Qz17c Qz3e4 Qz321 Qz2e5 Qz81 Qze1 Qz3 Qz5 Qz23 Qz3de Qz450 Qz18 Qzde Qz326 Qz1da Qz8b1 Qze3 Qz54 Qz1b4 Qz1b3.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import Qz1881 Qz1874 Qz60b Qzf Qzf46 Qz740.
Import Qz1882 Qz188a Qz1893 Qze6f Qz1597 Qze93 Qz2c2 Qz1374 Qz466 Qz3b9.

Definition root_operand_placement {F}(s:state 64 F):=forall ev rec,
active_child s ev ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->
placed_stack s ev /\bank_excludes_record s ev rec.

Lemma allocated_root_seed input ctxt s0 k lower head:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1e.entry_call start(lower+1) ->saved_pair_words Qz1e.entry_call start(lower+1) ->
reached Qz1e.entry_call start driver head ->lower<=clock head+1 ->root_structure head ->
root_operand_placement head ->allocated_launch_head start(initial_frames head).
Proof.
intros D start U P At Time Root Place;pose proof(executing_record_seed input ctxt s0 k lower head D U P At Time Root)as Record.
destruct Root as(ev & rec & E & C & Tag).
destruct(driver_record_geometry input ctxt s0 k lower head ev rec D U P At Time E C)as(Fr & Floor & Gap).
destruct(Place ev rec E C)as(Stack & Bank).
pose proof(installed_frame_words input ctxt s0 k Qz1e.entry_call driver head (strlit "evm_empty") D At (or_introl eq_refl))as Empty.
exists ev,rec,[],rec,[];split.
- split;[exact(conj E(conj C(conj Empty Stack)))|exact(conj Bank Record)].
- split;[now constructor|split;constructor;exact Tag].
Qed.




Definition allocated_driver_prefixes {F}(start:state 64 F):=forall lower,
unpaired_releases_from Qz1e.entry_call start(lower+1) ->saved_pair_words Qz1e.entry_call start(lower+1) ->
forall head x,reached Qz1e.entry_call start driver head ->Qzf46.driver_prefix head x ->
enters_loop frame_guard x=true ->lower+1<=clock x ->allocated_launch_head start x.




Lemma allocated_prefix_records {F}(start:state 64 F):allocated_driver_prefixes start ->
forall lower,unpaired_releases_from Qz1e.entry_call start(lower+1) ->saved_pair_words Qz1e.entry_call start(lower+1) ->
executing_record_steps start(lower+1).
Proof.
intros All lower U P head x y At Past On Step Active Time _.
destruct(All lower U P head y At (prefix_next head x y Past On Step) Active Time)
as(ev & rec & tail & root & stack & (_ & _ & Record) & _);exact Record.
Qed.
End Qz1898.

Module Qz1899.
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
Import Qzdde Qz3c8.
Import Qz8c Qz190 Qz4c6 Qze66 Qz4c0 Qz4b7 Qzd4 Qz4a.
Import Qze67 Qze6a Qze68 Qz173 Qz479 Qz31e Qze50 Qzdf7 Qz473 Qz2ac Qz120 Qzdb Qze1.
Import Qze6b Qze6c Qz2ee Qz2c2 Qz1a9 Qze65 Qz10 Qzc Qz477 Qz55.
Import Qze72 Qze73 Qze6f Qze71.
Local Opaque guest_table guestAst evaluate dispatcher.
Import Qzf02.
Import Qzf04 Qz4f4 Qz4f0 Qz755 Qz4f2 Qz197 Qz9d Qzf05 Qz68 Qz4f6.
Import Qz159b Qz159a Qz1596 Qze93 Qz1597.
Import Qz188a Qz1889 Qz1881 Qz6f5.
Lemma executing_stack_high_data {F}(s t:state 64 F)ev rec:
frame_record ev ->w2n rec+104<=w2n ev ->
globals t=globals s ->(forall addr,w2n rec<=w2n addr ->memory t addr=memory s addr) ->
executing_stack_state s ev rec ->executing_stack_state t ev rec.
Proof.
intros (Lo & Roof & _) Gap Gl Mem ((V & C & B & Stack) & Bank & Packet).
change(w2n ev+280<=2965299200)in Roof.
assert(Upper:forall i,i<=232 ->gas_cell t ev i=gas_cell s ev i).
{ intros i Small;unfold gas_cell;apply Mem;rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia. }
split;[|split].
- split;[unfold active_child;now rewrite Gl|split;[now rewrite Gl|split;[unfold empty_word in *;now rewrite Gl|]]].
destruct Stack as(base & h & cap & fp & top & Facts);exists base,h,cap,fp,top;rewrite !Upper by lia;now rewrite Gl.
- destruct Bank as(base & cap & top & Facts);exists base,cap,top;rewrite (Upper 8 ltac:(lia)),(Upper 232 ltac:(lia)),Gl;exact Facts.
- destruct Packet as(ev' & rec' & E & R & Fr & Bound & G & Valid).
unfold active_child in V,E;rewrite V in E;injection E as <-;rewrite C in R;injection R as <-.
exists ev,rec;unfold active_child;rewrite Gl;split;[exact V|split;[exact C|split;[exact Fr|split;[exact Bound|split;[exact G|]]]]].
assert(K:forall off,off<64 ->gas_cell t rec off=gas_cell s rec off).
{ intros off Small;apply Mem;rewrite frame_slot_offset by(pose proof(w2n_lt ev);lia);lia. }
destruct Valid as[Tag|Safe];[left;now rewrite K by lia|right];unfold load_table in *.
change(saved_words_check(theWord(gas_cell t rec 48))(theWord(gas_cell t rec 56))=true);now rewrite !K by lia.
Qed.
Import Qz1893 Qz188b Qz188f.
Theorem executing_immediate_suffix {F}(s t:state 64 F)ev rec hp nbytes r:
mapped s ->frame_record ev ->scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->w2n hp<=w2n heap_limit ->has_word s(strlit "nbytes")nbytes ->w2n nbytes<=32 ->
executing_stack_state s ev rec ->evaluate(immediate_suffix,s)=(r,t) ->finish_or_error r ->
executing_stack_state t ev rec /\observed_equal s t ev rec.
Proof.
intros M Fr Low Gap Hp Hi Arg Size Live Run Good.
assert(Buf:exists (x last:state 64 F),be x=be s /\mapped x /\memory x=memory s /\globals x=globals s |+ (strlit "heap_ptr",ValWord(heap_next hp(n2w 32))) /\
has_word x(strlit "mark")hp /\has_word x(strlit "tmp")hp /\has_word x(strlit "nbytes")nbytes /\
w2n hp+32<=w2n heap_limit /\evaluate(immediate_buffer,x)=(r,last) /\memory_globals t=memory_globals last).
{ destruct r as[[| | | |v|tag ex|evt]|];try contradiction;[exact(immediate_buffer_allocated_order s t hp nbytes v M Hp Hi Arg Run)|change(tag=strlit "EvmErr")in Good;subst tag;exact(immediate_alloc_exception_order s t hp nbytes ex M Hp Hi Arg Run)]. }
destruct Buf as(x & last & Bx & Mx & Mem & Gx & Mk & Tmp & Nbytes & Fit & Buf & End).
assert(Tail:exists u z,be u=be x /\mapped u /\globals u=globals x |+ (strlit "heap_ptr",ValWord hp) /\unchanged_around_bytes x u(w2n hp)(w2n nbytes) /\evaluate(immediate_push_end,u)=(r,z) /\memory_globals last=memory_globals z).
{ destruct r as[[| | | |v|tag ex|evt]|];try contradiction;[exact(immediate_buffer_return_order x last hp nbytes hp v Mx Tmp Nbytes Mk Size ltac:(pose proof(w2n_lt heap_limit);lia) Buf)|change(tag=strlit "EvmErr")in Good;subst tag;exact(immediate_buffer_exception_order x last hp nbytes hp ex Mx Tmp Nbytes Mk Size ltac:(pose proof(w2n_lt heap_limit);lia) Buf)]. }
destruct Tail as(u & z & Bu & Mu & Gu & Outside & Tail & Last).
assert(Gl:globals u=globals s)by(rewrite Gu,Gx,FUPDATE_EQ;apply fmap_eq_flookup;intro key;rewrite FLOOKUP_UPDATE;destruct(decide _)as[E|];[subst key;symmetry;exact Hp|reflexivity]).
assert(Lu:executing_stack_state u ev rec).
{ apply(executing_stack_high_data s u ev rec Fr Gap Gl);[|exact Live].
intros addr High;rewrite Outside;[now rewrite Mem|right;change(w2n heap_limit)with scratchStart in Fit;lia]. }
assert(Flow:launch_flow r)by(destruct r;exact Good ||exact Logic.I).
pose proof(stack_phrase_cells immediate_push_end u z ev rec 2 r immediate_tail_checked Mu Fr Gap Lu Tail Flow)as Cells.
destruct Lu as(Stack & Bank & Packet);split.
- apply(executing_stack_data z t ev rec (eq_trans End Last)).
exact(executing_stack_phrase immediate_push_end u z ev rec 2 r immediate_tail_checked Mu Fr Stack Bank Packet Tail Flow).
- intros addr (Watch & _);rewrite(f_equal fst (eq_trans End Last):memory t=memory z), (Cells addr Watch).
rewrite Outside;[now rewrite Mem|right];change(w2n heap_limit)with scratchStart in Fit.
destruct Watch as[(off & Small & ->)|HiAddr];[rewrite frame_slot_offset by(pose proof(w2n_lt ev);lia)|];lia.
Qed.

Import Qz7 Qzed Qz74d Qz74e Qz757.
Import Qz17c Qze93 Qz159b Qz159a Qz159d Qzf07 Qzf0a Qz1b9 Qz1b0.
Lemma executing_immediate_body {F}(s t:state 64 F)ev rec hp nbytes r:
mapped s ->frame_record ev ->scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->
FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->w2n hp<=w2n heap_limit ->has_word s(strlit "nbytes")nbytes ->w2n nbytes<=32 ->
executing_stack_state s ev rec ->evaluate(function_body guestFn_op_push,s)=(r,t) ->finish_or_error r ->executing_stack_state t ev rec /\observed_equal s t ev rec.
Proof.
intros M Fr Low Gap Hp Hi Arg Size (Stack & Bank & Packet) Run Good;rewrite(immediate_charge_selected s nbytes Arg)in Run.
change(evaluate(Seq(push_charge nbytes)immediate_suffix,s)=(r,t))in Run.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(push_charge nbytes,s))as[[ex|]u]eqn:E in Run.
- injection Run as <- <-;split.
+ exact(executing_stack_phrase (push_charge nbytes) s u ev rec 1 _ (push_charge_checked nbytes) M Fr Stack Bank Packet E Good).
+ intros addr (W & _);exact(stack_phrase_cells _ s u ev rec 1 _ (push_charge_checked nbytes) M Fr Gap (conj Stack(conj Bank Packet)) E Good addr W).
- pose proof(executing_stack_phrase (push_charge nbytes) s u ev rec 1 _ (push_charge_checked nbytes) M Fr Stack Bank Packet E Logic.I)as Lu.
pose proof(stack_phrase_cells _ s u ev rec 1 _ (push_charge_checked nbytes) M Fr Gap (conj Stack(conj Bank Packet)) E Logic.I)as Before.
assert(A:has_word u(strlit "nbytes")nbytes)by(unfold has_word;rewrite(discard_call_locals s u _ _ E);exact Arg).
assert(Ptr:FLOOKUP(globals u)(strlit "heap_ptr")=FLOOKUP(globals s)(strlit "heap_ptr")).
{ refine(run_keeps_key _ (fun f=>bool_decide(f=strlit "charge_gas")) _ (push_charge nbytes,s)(proj1 M) _ _ _ E);vm_compute;reflexivity. }
destruct(executing_immediate_suffix u t ev rec hp nbytes r (mapped_preserved _ _ _ _ E M) Fr Low Gap (eq_trans Ptr Hp) Hi A Size Lu Run Good)as(Next & After);split;[exact Next|].
intros addr W;exact(eq_trans(After addr W)(Before addr(proj1 W))).
Qed.
Theorem executing_immediate_dispatch {F} b (s t:state 64 F)ev rec hp r:
95<=b<=127 ->has_word s(strlit "op")(n2w b) ->mapped s ->frame_record ev ->scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->w2n hp<=w2n heap_limit ->
executing_stack_state s ev rec ->evaluate(dispatcher,s)=(r,t) ->finish_or_error r ->
executing_stack_state t ev rec /\observed_equal s t ev rec.
Proof.
intros Range O M Fr Low Gap Hp Hi Live Run Good;pose proof(push_byte_route b Range)as L.
unfold routed_leaf in L;destruct(dispatch_route _ _)as[[cost [leaf|]]|]eqn:R;try discriminate L;injection L as ->.
destruct(dispatch_route_sound _ _ _ R s O)as(_ & Path & _);rewrite Path in Run.
set(en:=set_locals(push_locals(n2w(b-95)))(dec_clock s)).
assert(A:has_word en(strlit "nbytes")(n2w(b-95)))by(unfold has_word,en,push_locals;cbn[locals set_locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Size:w2n(n2w(b-95):word 64)<=32)by(rewrite w2n_n2w,N.mod_small;[lia|change(b-95<18446744073709551616);lia]).
assert(Exit:exists result u,evaluate(function_body guestFn_op_push,en)=(result,u) /\finish_or_error result /\memory_globals t=memory_globals u).
{ destruct r as[[| | | |v|tag ex|evt]|];try contradiction.
- destruct(push_leaf_returns b s t v Range (proj1 M) O Run)as(value & u & Body & End);exists(Some(panSem.Return value)),u;auto.
- change(tag=strlit "EvmErr")in Good;subst tag;destruct(push_leaf_exception b s t ex Range (proj1 M) O Run)as(u & Body & End);exists(Some(Exception(strlit "EvmErr")ex)),u;exact(conj Body(conj eq_refl End)). }
destruct Exit as(result & u & Body & G & End).
destruct(executing_immediate_body en u ev rec hp _ result M Fr Low Gap Hp Hi A Size Live Body G)as(Next & Keep).
split;[exact(executing_stack_data u t ev rec End Next)|intros addr W;rewrite(f_equal fst End:memory t=memory u);exact(Keep addr W)].
Qed.
Theorem executing_placed_byte_frame {F}(s t:state 64 F)ev rec hp b:
placed_byte_check b=true ->eval s frame_opcode_fetch=Some(ValWord(n2w b)) ->mapped s ->frame_record ev ->
scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->w2n hp<=w2n heap_limit ->executing_stack_state s ev rec ->
evaluate(frame_dispatch_call,s)=(None,t) ->executing_stack_state t ev rec /\observed_equal s t ev rec.
Proof.
intros Test Fetch M Fr Low Gap Hp Hi Live Call;apply Bool.orb_true_iff in Test as[Imm|Static].
2:{ exact(conj(executing_stack_frame_call s t ev rec _ 3 Static Fetch M Fr Gap Live Call)(checked_frame_observed s t ev rec _ 3 Static Fetch M Fr Gap Live Call)). }
apply Bool.andb_true_iff in Imm as(A & B);apply N.leb_le in A,B.
set(en:=dispatch_entry s (n2w b)).
assert(Transfer:forall z r,evaluate(dispatcher,en)=(r,z) ->finish_or_error r ->executing_stack_state z ev rec /\observed_equal s z ev rec).
{ intros z r Run Good;exact(executing_immediate_dispatch b en z ev rec hp r (conj A B) eq_refl M Fr Low Gap Hp Hi Live Run Good). }
destruct(source_work_total statement_steps frame_dispatch_call s)as(k & W).
destruct(frame_call_execution s t (n2w b) k (proj1 M) Fetch Call W)as(z & j & J & [(rv & Run & -> & _)|(exn & h & Run & Handler & H & _)]).
- exact(Transfer z _ Run Logic.I).
- destruct(Transfer z _ Run eq_refl)as(Lz & Before);pose proof(mapped_preserved _ en _ _ Run M)as Mz.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in * end.
destruct(caught_handler_body caught t exn (proj1 Mz) eq_refl Handler)as(err & ls & u & v & _ & Arg & Body & End).
set(entry:=set_locals ls(dec_clock caught))in *;split.
+ apply(executing_stack_data u t ev rec (f_equal (@memory_globals _)End));exact(executing_stack_exception entry u ev rec err v Mz Fr Gap Lz Arg Body).
+ intros addr Watch;rewrite(f_equal (@memory 64 F)End:memory t=memory u);exact(eq_trans(caught_observed entry u ev rec err v Mz Fr Gap (proj1 Lz) Arg Body addr Watch)(Before addr Watch)).
Qed.
Lemma executing_stack_floor {F}(s:state 64 F) ev rec:
executing_stack_state s ev rec ->scratchStart<=w2n rec.
Proof.
intros((_ & _ & _ & base & height & cap & fp & top & _ & _ & _ & _ & _ & _ & _ & T & _ & Low & Gap & _) & (b & c & top' & _ & _ & T' & Below & _) & _).
rewrite T in T';injection T' as <-;lia.
Qed.
End Qz1899.

Module Qz189a.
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
Import Qzf46 Qz12d4 Qz12d2 Qze70 Qz8c.
Import Qz12d5 Qz12d7.
Import Qz12d9 Qz4f.
Import Qz12da.
Import Qz5f7 Qz5d5 Qz8b8 Qz63.
Lemma buffer_prefix_reached {F}(s x:state 64 F):driver_prefix s x ->reached driver s frame_loop x.
Proof.
intro P;induction P as[|u v Past Inside On Iter];[apply reaches_frame_loop|].
destruct(frame_loop_enter u On)as(w & Guard & NZ & Cl);eapply reached_child;[exact Inside|exact(while_next_run _ _ _ w None v Guard NZ Cl Iter (or_introl eq_refl))].
Qed.
End Qz189a.

Module Qz189b.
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
Import Qzdde Qz3c8.
Import Qz8c Qz190 Qz4c6 Qze66 Qz4c0 Qz4b7 Qzd4 Qz4a.
Import Qze67 Qze6a Qze68 Qz173 Qz479 Qz31e Qze50 Qzdf7 Qz473 Qz2ac Qz120 Qzdb Qze1.
Import Qze6b Qze6c Qz2ee Qz2c2 Qz1a9 Qze65 Qz10 Qzc Qz477 Qz55.
Import Qze72 Qze73 Qze6f Qze71.
Local Opaque guest_table guestAst evaluate dispatcher.
Import Qze92.
Import Qzf07 Qzf02.
Import Qzf0a Qzf44 Qzf43.
Import Qz1596 Qz3de Qz50 Qz3c9 Qz3e4 Qz8b4 Qze93 Qz704 Qz4e8 Qz3d2.
Import Qz1597 Qz159a Qz1b9 Qz1b0 Qz68.
Import Qz1883 Qz1885 Qz1881.
Import Qz188f Qz188b Qz188a Qz1889 Qz466 Qz3b9 Qz1374 Qze63 Qz2ec Qz1890 Qz1892.
Import Qz1893 Qz1898 Qz1899 Qz5f7 Qz5d5 Qz189a Qzf46 Qz1e Qze1 Qz450 Qzf Qz23 Qz2e5 Qz63 Qz1b4.
Import SourceSemantics.

Import Qz157c Qz157e.
Lemma swap_positions_executing {F}(s t:state 64 F)ev rec i j sp rv:
mapped s ->frame_record ev ->w2n rec+104<=w2n ev ->has_word s(strlit "i")i ->has_word s(strlit "j")j ->
gas_cell s ev 16=panSem.Word sp ->w2n i<w2n sp ->w2n j<w2n sp ->executing_stack_state s ev rec ->
evaluate(function_body guestFn_stack_swap_positions,s)=(Some(panSem.Return rv),t) ->
executing_stack_state t ev rec /\observed_equal s t ev rec.
Proof.
intros M Fr Gap I J Height Li Lj ((Ev & R & Empty & Placed) & Bank & Record) Run.
destruct Placed as(b & h & c & fp & top & B & H & C & Size & Limit & Floor & Fit & Top & Fp & Lo & Order & End).
rewrite Height in H;injection H as <-.
destruct Bank as(base & cap & top' & B' & C' & T & Le & Side).
rewrite B in B';injection B' as <-;rewrite C in C';injection C' as <-;rewrite Top in T;injection T as <-.
destruct(swap_positions_memory s t ev i j sp b c rv M Fr Ev I J Height B Fit Size Li Lj Run)as(G & Keep).
assert(Flds:forall off,off<=232 ->gas_cell t ev off=gas_cell s ev off).
{ intros off Bound;apply Keep;right;rewrite frame_slot_offset by(destruct Fr as(_ & Hi & _);change(w2n ev+280<=2965299200)in Hi;change(dimword 64)with 18446744073709551616;lia);lia. }
assert(Watch:forall a,record_observation ev rec a ->memory t a=memory s a).
{ intros a [(off & Bound & ->)|Hi];apply Keep;unfold outside_interval.
- rewrite frame_slot_offset by(pose proof(w2n_lt ev);lia);lia.
- lia. }
split;[|intros a (W & _);exact(Watch a W)].
split.
- unfold startup_stack,active_child,empty_word in *;rewrite G;split;[exact Ev|split;[exact R|split;[exact Empty|]]].
exists b,sp,c,fp,top;rewrite !Flds by lia;rewrite G;auto 12.
- split;[exists b,c,top;rewrite !Flds by lia;rewrite G;auto|].
destruct Record as(child & r & A & Cur & _ & Low & _ & Valid);unfold active_child in *;rewrite Ev in A;injection A as <-;rewrite R in Cur;injection Cur as <-.
exists ev,rec;unfold active_child;rewrite G;split;[exact Ev|split;[exact R|split;[exact Fr|split;[exact Low|split;[exact Gap|]]]]].
assert(Cell:forall off,off<64 ->gas_cell t rec off=gas_cell s rec off)by(intros;apply Watch;left;eauto).
destruct Valid as[Tag|Safe];[left;now rewrite Cell by lia|right].
change(saved_words_check(theWord(gas_cell t rec 48))(theWord(gas_cell t rec 56))=true);now rewrite !Cell by lia.
Qed.

Theorem swap_dispatch_executing {F} b(s t:state 64 F)ev rec r:
144<=b<=159 ->has_word s(strlit "op")(n2w b) ->mapped s ->frame_record ev ->w2n rec+104<=w2n ev ->
executing_stack_state s ev rec ->evaluate(dispatcher,s)=(r,t) ->finish_or_error r ->
executing_stack_state t ev rec /\observed_equal s t ev rec.
Proof.
intros Range O M Fr Gap Live Run Flow.
set(P:=fun x:state 64 F=>executing_stack_state x ev rec /\observed_equal s x ev rec).
refine(swap_dispatch_invariant ev rec P _ _ _ _ b s t r Range O M Fr _ Run Flow).
- intros x y D (S & K);split;[exact(executing_stack_data x y ev rec D S)|].
intros a A;rewrite(f_equal fst D:memory y=memory x);exact(K a A).
- intros x (S & _);exact(proj1 S).
- intros stmt x y fuel rr Checked Mx Fx (S & Words) E Good.
destruct S as(St & Bk & R);split;[exact(executing_stack_phrase stmt x y ev rec fuel rr Checked Mx Fx St Bk R E Good)|].
intros a A;rewrite(stack_phrase_cells stmt x y ev rec fuel rr Checked Mx Fx Gap (conj St(conj Bk R)) E Good a(proj1 A));exact(Words a A).
- intros x y i j sp rv Mx Fx I J H Li Lj (S & W) E.
destruct(swap_positions_executing x y ev rec i j sp rv Mx Fx Gap I J H Li Lj S E)as(Sy & K).
exact(conj Sy(fun a A=>eq_trans(K a A)(W a A))).
- exact(conj Live(fun _ _=>eq_refl)).
Qed.

Import Qzf2e.
Theorem executing_swap_byte_frame {F}(s t:state 64 F) ev rec hp b:
swap_byte_check b=true ->eval s frame_opcode_fetch=Some(ValWord(n2w b)) ->
mapped s ->frame_record ev ->scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->
FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->w2n hp<=w2n heap_limit ->
executing_stack_state s ev rec ->evaluate(frame_dispatch_call,s)=(None,t) ->
executing_stack_state t ev rec /\observed_equal s t ev rec.
Proof.
intros Check Fetch M Fr Low Gap Hp Hi Live Call;apply Bool.orb_true_iff in Check as[Swap|Other].
2:{ exact(executing_placed_byte_frame s t ev rec hp b Other Fetch M Fr Low Gap Hp Hi Live Call). }
apply Bool.andb_true_iff in Swap as(Lo & Up);apply N.leb_le in Lo,Up.
set(en:=dispatch_entry s(n2w b)).
assert(Action:forall z r,evaluate(dispatcher,en)=(r,z) ->finish_or_error r ->
executing_stack_state z ev rec /\observed_equal s z ev rec).
{ intros z r Run Good;exact(swap_dispatch_executing b en z ev rec r (conj Lo Up) eq_refl M Fr Gap Live Run Good). }
destruct(source_work_total statement_steps frame_dispatch_call s)as(k & W).
destruct(frame_call_execution s t (n2w b) k (proj1 M) Fetch Call W)
as(z & j & J & [(rv & Run & -> & _)|(exn & h & Run & Handler & H & _)]).
- exact(Action z _ Run Logic.I).
- destruct(Action z _ Run eq_refl)as(Lz & Keep);pose proof(mapped_preserved _ en _ _ Run M)as Mz.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in * end.
destruct(caught_handler_body caught t exn (proj1 Mz) eq_refl Handler)as(err & ls & u & v & _ & Arg & Body & End).
set(entry:=set_locals ls(dec_clock caught))in *;split.
+ exact(executing_stack_data u t ev rec(f_equal (@memory_globals _)End)(executing_stack_exception entry u ev rec err v Mz Fr Gap Lz Arg Body)).
+ intros a Watch;rewrite(f_equal (@memory 64 F) End:memory t=memory u).
exact(eq_trans(caught_observed entry u ev rec err v Mz Fr Gap (proj1 Lz) Arg Body a Watch)(Keep a Watch)).
Qed.
End Qz189b.

Module Qz189c.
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
Import Qzdde Qz3c8.
Import Qz8c Qz190 Qz4c6 Qze66 Qz4c0 Qz4b7 Qzd4 Qz4a.
Import Qze67 Qze6a Qze68 Qz173 Qz479 Qz31e Qze50 Qzdf7 Qz473 Qz2ac Qz120 Qzdb Qze1.
Import Qze6b Qze6c Qz2ee Qz2c2 Qz1a9 Qze65 Qz10 Qzc Qz477 Qz55.
Import Qze72 Qze73 Qze6f Qze71.
Local Opaque guest_table guestAst evaluate dispatcher.
Import Qzf02 Qz4f6.
Import Qzf21 Qzf22 Qzf25.
Import Qzf64 Qzf26.
Import Qz1596 Qz1597 Qz1598 Qz1599.
Import Qz1887 Qz1888 Qz1886 Qz1881 Qz1882 Qz1885.
Import Qz3ca Qz3be Qz4b6 Qz3b9 Qz2ec Qz3d2.

Import Qz4bd Qzf24 Qze6e Qzf23 Qze6d Qz4c4.

Import Qz1895 Qz1897 Qz189b Qz157c Qz188c Qz1894 Qz188e Qz1376 Qz136f Qz1867 Qz1372 Qz1374 Qz188a Qze93 Qze6f Qz4b7 Qz3ab Qz159 Qz1889 Qz188b.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Lemma packet_hp {F}(x:state 64 F) ev rec tail:packet_state x ev rec tail ->exists hp,heap_ptr_at x hp.
Proof.
intros((tab & keys & nodes & ord & cap & size & stride & _ & R & _) & _).
destruct(ready_heap x tab keys nodes ord cap size stride R)as(hp & H & _);exists hp;exact H.
Qed.

Lemma packet_state_data {F}(x y:state 64 F) root stack ev rec tail:
nested_frames root stack ((ev,rec)::tail) ->memory_globals y=memory_globals x ->memaddrs y=memaddrs x ->
packet_state x ev rec tail ->packet_state y ev rec tail.
Proof.
intros N D A Px;destruct(packet_hp x ev rec tail Px)as(hp & Hp).
pose proof(f_equal fst D:memory y=memory x)as Mem;pose proof(f_equal snd D:globals y=globals x)as Gl.
apply(packet_state_frame x y root stack ev rec tail hp N Px Hp A);[intros low L;unfold allocated_through in *;rewrite Gl;exact L|intros;rewrite Mem;reflexivity|intros;rewrite Mem;reflexivity].
Qed.

(* The SWAP dispatcher keeps the packet state, the bank placement and the log handle. *)
Theorem swap_dispatch_packet {F} b(s t:state 64 F) root stack ev rec tail l r:
144<=b<=159 ->has_word s(strlit "op")(n2w b) ->mapped s ->nested_frames root stack ((ev,rec)::tail) ->
executing_stack_state s ev rec ->packet_state s ev rec tail ->bank_placement s ev rec l ->gas_cell s ev 88=panSem.Word l ->
evaluate(dispatcher,s)=(r,t) ->finish_or_error r ->
executing_stack_state t ev rec /\packet_state t ev rec tail /\bank_placement t ev rec l /\gas_cell t ev 88=panSem.Word l.
Proof.
intros Range O M N Live Ps Pl L88 Run Flow.
destruct(nested_frame_geometry _ _ _ N)as((Fe & Gap & _) & _).
pose proof Fe as(_ & Roof & _);change scratchEnd with 2965299200 in Roof.
set(P:=fun x:state 64 F=>executing_stack_state x ev rec /\packet_state x ev rec tail /\bank_placement x ev rec l /\gas_cell x ev 88=panSem.Word l).
change(P t).
refine(swap_dispatch_invariant_mem ev rec P _ _ _ _ b s t r Range O M Fe _ Run Flow).
- intros x y D A(Sx & Px & Plx & Lx);pose proof(f_equal fst D:memory y=memory x)as Mem.
split;[exact(executing_stack_data x y ev rec D Sx)|split;[exact(packet_state_data x y root stack ev rec tail N D A Px)|]].
split;[intros b0 c Bb Cc;unfold gas_cell in Bb,Cc;rewrite Mem in Bb,Cc;exact(Plx b0 c Bb Cc)|unfold gas_cell in *;rewrite Mem;exact Lx].
- intros x(Sx & _);exact(proj1 Sx).
- intros stmt x y fuel rr Checked Mx Fx(Sx & Px & Plx & Lx) E Good.
destruct(packet_hp x ev rec tail Px)as(hp & Hp).
pose proof Sx as(St & Bk & R).
split;[exact(executing_stack_phrase stmt x y ev rec fuel rr Checked Mx Fx St Bk R E Good)|].
split;[exact(stack_phrase_packet stmt x y root stack ev rec tail l hp fuel rr Checked Mx N Px Hp Sx Lx Plx E Good)|].
exact(stack_phrase_placement stmt x y ev rec l fuel rr Checked Mx Fx Gap Sx Plx Lx E Good).
- intros x y i j sp rv Mx Fx I J H Li Lj(Sx & Px & Plx & Lx) E.
destruct(packet_hp x ev rec tail Px)as(hp & Hp).
destruct(swap_positions_executing x y ev rec i j sp rv Mx Fx Gap I J H Li Lj Sx E)as(Sy & _).
pose proof Sx as((Ev & Cur & Empty & Placed) & _ & _).
pose proof Placed as(b0 & h & c & fp & top & B & Hh & C & Size & Limit & Floor & Fit & Top & Fpt & Lo & Order & End).
rewrite H in Hh;injection Hh as <-.
destruct(swap_positions_memory x y ev i j sp b0 c rv Mx Fx Ev I J H B Fit Size Li Lj E)as(G & Keep).
assert(Off:forall k,k<=232 ->w2n(ev+n2w k)%w=w2n ev+k)by(intros k K;apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
assert(Fk:forall k,k<=232 ->memory y(ev+n2w k)%w=memory x(ev+n2w k)%w)by(intros k K;apply Keep;unfold outside_interval;rewrite Off by lia;lia).
split;[exact Sy|split].
+ apply(swap_keeps_packet x y root stack ev rec tail i j sp hp rv N Px Hp Mx I J H Li Lj Sx);[|exact E].
intros b1 c1 Bb Cc;destruct(Plx b1 c1 Bb Cc)as[P1|P1];[left;intros l' L';rewrite Lx in L';injection L' as <-;exact P1|right;exact P1].
+ split;[intros b1 c1 Bb Cc;unfold gas_cell in Bb,Cc;rewrite Fk in Bb,Cc by lia;exact(Plx b1 c1 Bb Cc)|unfold gas_cell in *;rewrite Fk by lia;exact Lx].
- exact(conj Live(conj Ps(conj Pl L88))).
Qed.

Import Qz1899 Qz2ee Qz3c8 Qze63 Qz3c9 Qz1a9 Qzc Qz10 Qzf2e.
(* The full SWAP opcode step (bytes 144..159) keeps the packet state, placement and log handle, including the
   caught-exception handler. *)
Theorem swap_byte_packet {F}(s t:state 64 F) root stack ev rec tail l b:
144<=b<=159 ->eval s frame_opcode_fetch=Some(ValWord(n2w b)) ->mapped s ->nested_frames root stack ((ev,rec)::tail) ->
executing_stack_state s ev rec ->packet_state s ev rec tail ->bank_placement s ev rec l ->gas_cell s ev 88=panSem.Word l ->
evaluate(frame_dispatch_call,s)=(None,t) ->
executing_stack_state t ev rec /\packet_state t ev rec tail /\bank_placement t ev rec l /\gas_cell t ev 88=panSem.Word l.
Proof.
intros Range Fetch M N Live Ps Pl L88 Call.
destruct(nested_frame_geometry _ _ _ N)as((Fe & Gap & _) & _).
pose proof Fe as(_ & Roof & _);change scratchEnd with 2965299200 in Roof.
set(en:=dispatch_entry s(n2w b)).
assert(Action:forall z r,evaluate(dispatcher,en)=(r,z) ->finish_or_error r ->
executing_stack_state z ev rec /\packet_state z ev rec tail /\bank_placement z ev rec l /\gas_cell z ev 88=panSem.Word l).
{ intros z r Run Good;exact(swap_dispatch_packet b en z root stack ev rec tail l r Range eq_refl M N Live Ps Pl L88 Run Good). }
destruct(source_work_total statement_steps frame_dispatch_call s)as(k & W).
destruct(frame_call_execution s t (n2w b) k (proj1 M) Fetch Call W)
as(z & j & J & [(rv & Run & -> & _)|(exn & h & Run & Handler & H & _)]).
- exact(Action z _ Run Logic.I).
- destruct(Action z _ Run eq_refl)as(Lz & Pz & Plz & Lxz);pose proof(mapped_preserved _ en _ _ Run M)as Mz.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in * end.
destruct(caught_handler_body caught t exn (proj1 Mz) eq_refl Handler)as(err & ls & u & v & _ & Arg & Body & End).
set(entry:=set_locals ls(dec_clock caught))in *.
pose proof Lz as((Ev & Cur & Empty & _) & _ & _).
pose proof(executing_stack_floor z ev rec Lz)as Rlow.
assert(Mem:memory t=memory u)by exact(f_equal (@memory 64 F) End).
assert(Gl:globals t=globals u)by exact(f_equal (@globals 64 F) End).
assert(Ad:memaddrs t=memaddrs u)by exact(f_equal (@memaddrs 64 F) End).
destruct(packet_hp z ev rec tail Pz)as(hpz & Hpz).
assert(Pu:packet_state u ev rec tail)
by exact(exception_keeps_packet entry u root stack ev rec tail hpz err v N Pz Hpz Mz Empty Ev Cur Rlow Arg Body).
destruct(exception_frame_keys entry u ev rec err v [] eq_refl Mz Empty Ev Cur Fe Gap Arg Body)as(_ & Keep).
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
assert(R32:w2n(rec+n2w 32)%w=w2n rec+32)by(apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
assert(Fk:forall q,List.In q [8;88;232] ->memory u(ev+n2w q)%w=memory entry(ev+n2w q)%w).
{ intros q K;apply Keep;split.
- intros i I E;apply(f_equal(@w2n 64))in E;destruct K as[<-|[<-|[<-|[]]]];destruct I as[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]];rewrite !Off in E by lia;lia.
- intro E;apply(f_equal(@w2n 64))in E;rewrite Off,R32 in E by(destruct K as[<-|[<-|[<-|[]]]];lia);destruct K as[<-|[<-|[<-|[]]]];lia. }
split;[exact(executing_stack_data u t ev rec(f_equal (@memory_globals _)End)(executing_stack_exception entry u ev rec err v Mz Fe Gap Lz Arg Body))|].
split;[exact(packet_state_data u t root stack ev rec tail N(f_equal (@memory_globals _)End) Ad Pu)|].
split.
+ intros b1 c1 Bb Cc;unfold gas_cell in Bb,Cc;rewrite Mem,Fk in Bb,Cc by(cbn;auto);exact(Plz b1 c1 Bb Cc).
+ unfold gas_cell;rewrite Mem,Fk by(cbn;auto);exact Lxz.
Qed.
End Qz189c.

Module Qz189d.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import asm.
Import Qze72 Qze6f Qze93 Qz54 Qz55 Qz18 Qz1e Qz4f5 Qze1 Qz3 Qz5 Qzde Qz4a Qzd4 Qz2c2 Qz8b1 Qz4b7 Qz477 Qz473 Qze6a Qze68 Qze6b Qz1b0 Qz1 Qz173 Qz81 Qzec Qz1587 Qz158a Qz1589 Qz1590 Qz158c Qz158f Qz158e Qz158d Qz158b Qz1588 Qze4 Qz4f0 Qz2c Qz2ea Qz1a9 Qzf07 Qzf06 Qz197 Qz8c Qze71 Qz40 Qz149 Qz31e Qz2ed.
Import Qzef Qz157a Qz3d2.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz3 Qz5 Qz1 Qz2c8 Qz2b5 Qz17b Qz2c Qz899 Qz8b0 Qz378 Qzde Qz4a Qzd4 Qz8b1 Qz8b5 Qz1bd Qz1da Qz1a9 Qz1b3 Qz81 Qz54.
Import Parameters.
Import extra.
Import Qz18 Qz1e Qz473 Qz55.
Import Qz1581 Qzf33 Qz157d Qz1580 Qze93 Qz1576 Qzed.
Import Qz1591 Qz1582.
Section ExtendedSwapsMem.
Context {F:Type}(ev rec:word 64)(P:state 64 F->Prop).
Hypothesis Stack:forall s,P s ->startup_stack s ev rec.
Hypothesis Data:forall s t,memory_globals t=memory_globals s ->memaddrs t=memaddrs s ->P s ->P t.
Hypothesis Checked:forall stmt s t r,In stmt [extended_swap_end;exchange_branch;exchange_guard] ->
mapped s ->frame_record ev ->P s ->evaluate(stmt,s)=(r,t) ->launch_flow r ->P t.
Hypothesis Positions:forall x u a b i j sp r,mapped x ->frame_record ev ->
eval x a=Some(ValWord i) ->eval x b=Some(ValWord j) ->gas_cell x ev 16=panSem.Word sp ->
w2n i<w2n sp ->w2n j<w2n sp ->P x ->evaluate(positioned_swap_call a b,x)=(r,u) ->launch_flow r ->P u.
Local Lemma Same_mem(s t:state 64 F):state_frame t=state_frame s ->P s ->P t.
Proof. intros E;exact(Data s t(f_equal (@memory_globals F) E)(f_equal (@memaddrs 64 F) E)). Qed.
Theorem guarded_swap_preserves_mem (x t:state 64 F)key a b i j mx r:
mapped x ->frame_record ev ->has_word x key mx ->w2n mx+1<dimword 64 ->w2n i<=w2n mx ->w2n j<=w2n mx ->
eval x a=Some(ValWord i) ->eval x b=Some(ValWord j) ->
P x ->evaluate(guarded_swap_suffix key a b,x)=(r,t) ->finish_or_error r ->
P t.
Proof.
intros Mx Fr Max Fit I J A B Lx Run Flow.
pose proof(Stack x Lx)as(V & _ & _ & (_base & sp & _cap & _fp & _top & _ & Height & _)).
assert(H:eval x(gas_load(strlit "ev")16)=Some(ValWord sp))by(apply(frame_slot_read x ev _ _ V);[apply(scalar_frame_access x ev _ Mx Fr);[lia|reflexivity]|exact Height]).
assert(Lim:eval x(swap_limit key)=Some(ValWord(n2w(w2n mx+1)))).
{ cbn[swap_limit eval extra.OPT_MMAP];rewrite Max;change(Some(ValWord(mx+(n2w 1+n2w 0))%w)=Some(ValWord(n2w(w2n mx+1))));rewrite(proj1 WORD_ADD_0);rewrite <-(n2w_w2n mx)at 1;now rewrite word_add_n2w. }
assert(Guard:eval x(extended_swap_guard key)=Some(@ValWord 64(if w2n sp<?w2n mx+1 then n2w 1 else n2w 0))).
{ unfold extended_swap_guard;change(match eval x(gas_load(strlit "ev")16)with Some(Val(panSem.Word h))=>match eval x(swap_limit key)with Some(Val(panSem.Word l))=>Some(@ValWord 64(if word_cmp Lower h l then n2w 1 else n2w 0))|_=>None end|_=>None end=Some(@ValWord 64(if w2n sp<?w2n mx+1 then n2w 1 else n2w 0))).
rewrite H,Lim;cbn[ValWord word_cmp];rewrite word_lo_w2n,w2n_n2w,N.mod_small by exact Fit;reflexivity. }
unfold guarded_swap_suffix in Run;
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in Run;cbn[evaluate_body]in Run;rewrite Guard in Run.
destruct(w2n sp<?w2n mx+1)eqn:Test;cbn[ValWord]in Run.
+ change(negb(bool_decide(n2w 1=n2w 0:>word 64)))with true in Run;cbn iota in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body eval]in Run;destruct(FLOOKUP(eshapes x)(strlit "EvmErr"))in Run;[destruct(_ && _)%bool in Run|];injection Run as <- <-;first[exact Lx|exact(Same_mem x (empty_locals x) eq_refl Lx)].
+ change(negb(bool_decide(n2w 0=n2w 0:>word 64)))with false in Run;cbn iota in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
apply N.ltb_ge in Test;destruct(evaluate(positioned_swap_call a b,x))as[[err|]u]eqn:Swap in Run.
* injection Run as <- <-;exact(Positions x u a b i j sp _ Mx Fr A B Height ltac:(lia) ltac:(lia) Lx Swap Flow).
* pose proof(Positions x u a b i j sp _ Mx Fr A B Height ltac:(lia) ltac:(lia) Lx Swap Logic.I)as Lu.
exact(Checked extended_swap_end u t r (or_introl eq_refl) (mapped_preserved _ _ _ _ Swap Mx) Fr Lu Run ltac:(destruct r as[[| | | |v|tag ex|evt]|];exact Flow || contradiction)).
Qed.

Theorem swapn_decode_preserves_mem (s t:state 64 F)imm r:
mapped s ->frame_record ev ->has_word s(strlit "imm")imm ->P s ->
evaluate(swapn_decode,s)=(r,t) ->finish_or_error r ->P t.
Proof.
intros M Fr Imm Live E Flow.
assert(Fn:FLOOKUP guest_table(strlit "decode_single")=Some([(strlit "x",One)],(function_body guestFn_decode_single,One)))by(vm_compute;reflexivity).
unfold swapn_decode in E;rewrite evaluate_eqn in E;cbn[evaluate_body extra.OPT_MMAP eval]in E;rewrite Imm in E;cbn[option.OPTION_BIND]in E.
unfold lookup_code in E;rewrite(proj1 M),Fn in E;destruct(_ && _)%bool in E;[|injection E as <- <-;contradiction].
destruct(clock s=?0)in E;[injection E as <- <-;contradiction|];rewrite fix_clock_evaluate in E.
lazymatch type of E with context[evaluate(function_body guestFn_decode_single,?st)]=>set(en:=st)in E end.
destruct(evaluate(function_body guestFn_decode_single,en))as[o u]eqn:Body.
assert(Mu:mapped u)by(exact(mapped_preserved _ _ _ _ Body M)).
assert(Eq:memory_globals u=memory_globals en).
{ apply(arithmetic_read_only_sound (arithmetic_reader 1)(arithmetic_reader_sound 1)(function_body guestFn_decode_single) ltac:(vm_compute;reflexivity) en u o (proj1 M) Body). }
assert(Lu:P u).
{ exact(Data s u Eq (proj1(evaluate_invariants _ _ _ _ Body)) Live). }
destruct o as[[| | | |v|tag ex|evt]|];try solve[injection E as <- <-;contradiction].
- destruct(_ && _)%bool in E;[|injection E as <- <-;contradiction].
destruct(decode_single_returns_byte en u imm v eq_refl Body)as(idx & -> & Small).
lazymatch type of E with context[evaluate(swapn_suffix,?st)]=>set(x:=st)in E end.
destruct(evaluate(swapn_suffix,x))as[res last]eqn:Tail;injection E as <- <-.
assert(Nval:has_word x(strlit "n")idx)by(reflexivity).
match goal with |- P ?dst=>apply(Same_mem last dst eq_refl)end.
exact(guarded_swap_preserves_mem x last (strlit "n")(panLang.Const(n2w 0))(Var Local(strlit "n")) (n2w 0) idx idx res Mu Fr Nval ltac:(change(dimword 64)with 18446744073709551616;lia) (N.le_0_l _) (N.le_refl _) eq_refl Nval (Same_mem u x eq_refl Lu) Tail Flow).
- injection E as <- <-;match goal with |- P ?dst=>exact(Same_mem u dst eq_refl Lu)end.
Qed.

Theorem swapn_read_preserves_mem (s t:state 64 F)r:
mapped s ->frame_record ev ->P s ->
evaluate(swapn_read,s)=(r,t) ->finish_or_error r ->P t.
Proof.
intros M Fr Live E Flow.
assert(Fn:FLOOKUP guest_table(strlit "code_imm")=Some([],(function_body guestFn_code_imm,One)))by(vm_compute;reflexivity).
unfold swapn_read in E;rewrite evaluate_eqn in E;cbn[evaluate_body extra.OPT_MMAP eval]in E.
unfold lookup_code in E;rewrite(proj1 M),Fn in E;destruct(_ && _)%bool in E;[|injection E as <- <-;contradiction].
destruct(clock s=?0)in E;[injection E as <- <-;contradiction|];rewrite fix_clock_evaluate in E.
lazymatch type of E with context[evaluate(function_body guestFn_code_imm,?st)]=>set(en:=st)in E end.
destruct(evaluate(function_body guestFn_code_imm,en))as[o u]eqn:Body.
assert(Mu:mapped u)by(exact(mapped_preserved _ _ _ _ Body M)).
assert(Eq:memory_globals u=memory_globals en).
{ apply(arithmetic_read_only_sound (arithmetic_reader 1)(arithmetic_reader_sound 1)(function_body guestFn_code_imm) ltac:(vm_compute;reflexivity) en u o (proj1 M) Body). }
assert(Lu:P u).
{ exact(Data s u Eq (proj1(evaluate_invariants _ _ _ _ Body)) Live). }
destruct o as[[| | | |v|tag ex|evt]|];try solve[injection E as <- <-;contradiction].
- destruct(_ && _)%bool eqn:Shapes in E;[|injection E as <- <-;contradiction].
apply andb_true_iff in Shapes as(S & T);apply bool_decide_spec in S,T.
destruct(shaped_one v ltac:(congruence))as[imm ->].
lazymatch type of E with context[evaluate(swapn_decode,?st)]=>set(x:=st)in E end.
destruct(evaluate(swapn_decode,x))as[res last]eqn:Tail;injection E as <- <-.
assert(Nval:has_word x(strlit "imm")imm)by(reflexivity).
match goal with |- P ?dst=>apply(Same_mem last dst eq_refl)end.
exact(swapn_decode_preserves_mem x last imm res Mu Fr Nval (Same_mem u x eq_refl Lu) Tail Flow).
- injection E as <- <-;match goal with |- P ?dst=>exact(Same_mem u dst eq_refl Lu)end.
Qed.



Theorem exchange_max_preserves_mem (s t:state 64 F)i j r:
mapped s ->frame_record ev ->has_word s(strlit "n")i ->has_word s(strlit "m")j ->w2n i<=16 ->w2n j<=29 ->P s ->
evaluate(exchange_max,s)=(r,t) ->finish_or_error r ->P t.
Proof.
intros M Fr I J Bi Bj Live E Flow.
assert(Fn:FLOOKUP guest_table(strlit "max")=Some([(strlit "a",One);(strlit "b",One)],(function_body guestFn_max,One)))by(vm_compute;reflexivity).
unfold exchange_max in E;rewrite evaluate_eqn in E;cbn[evaluate_body extra.OPT_MMAP eval]in E;rewrite I,J in E;cbn[option.OPTION_BIND]in E.
unfold lookup_code in E;rewrite(proj1 M),Fn in E;destruct(_ && _)%bool in E;[|injection E as <- <-;contradiction].
destruct(clock s=?0)in E;[injection E as <- <-;contradiction|];rewrite fix_clock_evaluate in E.
lazymatch type of E with context[evaluate(function_body guestFn_max,?st)]=>set(en:=st)in E end.
destruct(evaluate(function_body guestFn_max,en))as[o u]eqn:Body.
assert(Mu:mapped u)by(exact(mapped_preserved _ _ _ _ Body M)).
assert(Eq:memory_globals u=memory_globals en).
{ apply(arithmetic_read_only_sound (arithmetic_reader 1)(arithmetic_reader_sound 1)(function_body guestFn_max) ltac:(vm_compute;reflexivity) en u o (proj1 M) Body). }
assert(Lu:P u).
{ exact(Data s u Eq (proj1(evaluate_invariants _ _ _ _ Body)) Live). }
destruct o as[[| | | |v|tag ex|evt]|];try solve[injection E as <- <-;contradiction].
- destruct(_ && _)%bool in E;[|injection E as <- <-;contradiction].
pose proof(guest_select_body false en i j eq_refl eq_refl _ _ Body)as ->.
lazymatch type of E with context[evaluate(exchange_suffix,?st)]=>set(x:=st)in E end.
destruct(evaluate(exchange_suffix,x))as[res last]eqn:Tail;injection E as <- <-.
assert(Nval:has_word x(strlit "mx")(select_word false i j))by(reflexivity).
assert(L:has_word x(strlit "n")i)by(unfold has_word,x;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact I).
assert(R:has_word x(strlit "m")j)by(unfold has_word,x;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact J).
pose proof(selected_nat false i j)as Bound;cbn iota in Bound.
match goal with |- P ?dst=>apply(Same_mem last dst eq_refl)end.
exact(guarded_swap_preserves_mem x last (strlit "mx")(Var Local(strlit "n"))(Var Local(strlit "m")) i j (select_word false i j) res Mu Fr Nval ltac:(change(dimword 64)with 18446744073709551616;lia) ltac:(lia) ltac:(lia) L R (Same_mem u x eq_refl Lu) Tail Flow).
- injection E as <- <-;match goal with |- P ?dst=>exact(Same_mem u dst eq_refl Lu)end.
Qed.

Theorem exchange_selected_preserves_mem (s t:state 64 F)imm r:
mapped s ->frame_record ev ->w2n imm<256 ->
let k:=word_xor imm(n2w 143) in has_word s(strlit "q")(word_lsr k 4) ->has_word s(strlit "r")(word_and k(n2w 15)) ->
P s ->
evaluate(exchange_selected,s)=(r,t) ->finish_or_error r ->P t.
Proof.
intros M Fr Small k Q R Live Run Flow;unfold exchange_selected in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(exchange_branch,s))as[[err|]x]eqn:Branch in Run.
- injection Run as <- <-;exact(Checked exchange_branch s x _ (or_intror(or_introl eq_refl)) M Fr Live Branch Flow).
- pose proof(exchange_branch_positions s x _ _ Q R Branch)as Facts.
pose proof(exchange_positions_bounded imm Small)as Fit;unfold exchange_positions in Fit;fold k in Fit.
destruct(w2n(word_lsr k 4)<?w2n(word_and k(n2w 15)))eqn:Choose;cbn iota in Facts,Fit;
destruct Facts as(E & I & J);destruct Fit as(Bi & Bj);
exact(exchange_max_preserves_mem x t _ _ r (mapped_preserved _ _ _ _ Branch M) Fr I J Bi Bj (Same_mem s x E Live) Run Flow).
Qed.

Theorem exchange_locals_preserves_mem (s t:state 64 F)imm r:
mapped s ->frame_record ev ->has_word s(strlit "imm")imm ->w2n imm<256 ->P s ->
evaluate(exchange_locals,s)=(r,t) ->finish_or_error r ->P t.
Proof.
intros M Fr Imm Small Live Run Flow.
set(k:=word_xor imm(n2w 143)).
assert(K:eval s exk=Some(ValWord k))by(cbn[exk exlocal eval extra.OPT_MMAP];rewrite Imm;reflexivity).
unfold exchange_locals in Run;destruct(ex_word_declaration _ _ _ _ _ _ _ K Run)as(t1 & E1 & F1).
lazymatch type of E1 with evaluate(_,?st)=_=>set(s1:=st)in E1 end.
assert(Q:eval s1 exq=Some(ValWord(word_lsr k 4)))by reflexivity.
destruct(ex_word_declaration _ _ _ _ _ _ _ Q E1)as(t2 & E2 & F2).
lazymatch type of E2 with evaluate(_,?st)=_=>set(s2:=st)in E2 end.
assert(R:eval s2 exr=Some(ValWord(word_and k(n2w 15))))by reflexivity.
destruct(ex_word_declaration _ _ _ _ _ _ _ R E2)as(t3 & E3 & F3).
destruct(ex_word_declaration _ _ _ (panLang.Const(n2w 0)) _ (n2w 0) _ eq_refl E3)as(t4 & E4 & F4).
destruct(ex_word_declaration _ _ _ (panLang.Const(n2w 0)) _ (n2w 0) _ eq_refl E4)as(t5 & E5 & F5).
lazymatch type of E5 with evaluate(_,?st)=_=>set(s5:=st)in E5 end.
apply(Same_mem t5 t ltac:(congruence)).
exact(exchange_selected_preserves_mem s5 t5 imm r M Fr Small eq_refl eq_refl (Same_mem s s5 eq_refl Live) E5 Flow).
Qed.

Lemma exchange_decode_preserves_mem (s t:state 64 F)imm r:
mapped s ->frame_record ev ->has_word s(strlit "imm")imm ->w2n imm<256 ->P s ->
evaluate(exchange_decode,s)=(r,t) ->finish_or_error r ->P t.
Proof.
intros M Fr Imm Small Live E Good;unfold exchange_decode in E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(evaluate(exchange_guard,s))as[[err|]x]eqn:G in E.
- injection E as <- <-;exact(Checked exchange_guard s x _ (or_intror(or_intror(or_introl eq_refl))) M Fr Live G Good).
- assert(x=s)as ->.
{ rewrite evaluate_eqn in G;cbn[exchange_guard function_body guestFn_op_exchange body evaluate_body]in G.
lazymatch type of G with context[eval s ?e]=>destruct(eval s e)as[[[w]| | ]|]in G end;try discriminate.
destruct(negb _)in G;rewrite evaluate_eqn in G;cbn[evaluate_body eval]in G.
- destruct(FLOOKUP _ _)in G;[destruct(_ && _)%bool in G|];discriminate.
- now injection G. }
exact(exchange_locals_preserves_mem s t imm r M Fr Imm Small Live E Good).
Qed.

Theorem exchange_read_preserves_mem (s t:state 64 F)r:
mapped s ->frame_record ev ->P s ->
evaluate(exchange_read,s)=(r,t) ->finish_or_error r ->P t.
Proof.
intros M Fr Live E Flow.
assert(Fn:FLOOKUP guest_table(strlit "code_imm")=Some([],(function_body guestFn_code_imm,One)))by(vm_compute;reflexivity).
unfold exchange_read in E;rewrite evaluate_eqn in E;cbn[evaluate_body extra.OPT_MMAP eval]in E.
unfold lookup_code in E;rewrite(proj1 M),Fn in E;destruct(_ && _)%bool in E;[|injection E as <- <-;contradiction].
destruct(clock s=?0)in E;[injection E as <- <-;contradiction|];rewrite fix_clock_evaluate in E.
lazymatch type of E with context[evaluate(function_body guestFn_code_imm,?st)]=>set(en:=st)in E end.
destruct(evaluate(function_body guestFn_code_imm,en))as[o u]eqn:Body.
assert(Mu:mapped u)by(exact(mapped_preserved _ _ _ _ Body M)).
assert(Eq:memory_globals u=memory_globals en).
{ apply(arithmetic_read_only_sound (arithmetic_reader 1)(arithmetic_reader_sound 1)(function_body guestFn_code_imm) ltac:(vm_compute;reflexivity) en u o (proj1 M) Body). }
assert(Lu:P u).
{ exact(Data s u Eq (proj1(evaluate_invariants _ _ _ _ Body)) Live). }
destruct o as[[| | | |v|tag ex|evt]|];try solve[injection E as <- <-;contradiction].
- destruct(_ && _)%bool eqn:Shapes in E;[|injection E as <- <-;contradiction].
apply andb_true_iff in Shapes as(S & T);apply bool_decide_spec in S,T.
destruct(code_immediate_byte en u v Body)as(imm & -> & Small).
lazymatch type of E with context[evaluate(exchange_decode,?st)]=>set(x:=st)in E end.
destruct(evaluate(exchange_decode,x))as[res last]eqn:Tail;injection E as <- <-.
assert(Nval:has_word x(strlit "imm")imm)by(reflexivity).
match goal with |- P ?dst=>apply(Same_mem last dst eq_refl)end.
exact(exchange_decode_preserves_mem x last imm res Mu Fr Nval Small (Same_mem u x eq_refl Lu) Tail Flow).
- injection E as <- <-;match goal with |- P ?dst=>exact(Same_mem u dst eq_refl Lu)end.
Qed.


End ExtendedSwapsMem.

Section ChargedExtendedSwapsMem.
Context {F:Type}(ev rec:word 64)(P:state 64 F->Prop).
Hypothesis Stack:forall s,P s ->startup_stack s ev rec.
Hypothesis Data:forall s t,memory_globals t=memory_globals s ->memaddrs t=memaddrs s ->P s ->P t.
Hypothesis Checked:forall stmt s t fuel r,checked_effects(effect_function stack_effect fuel)stmt=true ->
mapped s ->frame_record ev ->P s ->evaluate(stmt,s)=(r,t) ->launch_flow r ->P t.
Hypothesis Positions:forall x u a b i j sp r,mapped x ->frame_record ev ->
eval x a=Some(ValWord i) ->eval x b=Some(ValWord j) ->gas_cell x ev 16=panSem.Word sp ->
w2n i<w2n sp ->w2n j<w2n sp ->P x ->evaluate(positioned_swap_call a b,x)=(r,u) ->launch_flow r ->P u.
Local Lemma checked_swap_tail_mem stmt s t r:In stmt [extended_swap_end;exchange_branch;exchange_guard] ->
mapped s ->frame_record ev ->P s ->evaluate(stmt,s)=(r,t) ->launch_flow r ->P t.
Proof. intros [<-|[<-|[<-|[]]]];apply(Checked _ s t 1 r);reflexivity. Qed.
Theorem op_swapn_preserves_mem (s t:state 64 F)r:
mapped s ->frame_record ev ->P s ->
evaluate(function_body guestFn_op_swapn,s)=(r,t) ->finish_or_error r ->P t.
Proof.
intros M Fr Live Run Flow;change(evaluate(Seq(push_charge(n2w 1))swapn_read,s)=(r,t))in Run.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(push_charge(n2w 1),s))as[[err|]x]eqn:Charge in Run.
- injection Run as <- <-;exact(Checked _ s x 1 _ (push_charge_checked _) M Fr Live Charge Flow).
- exact(swapn_read_preserves_mem ev rec P Stack Data checked_swap_tail_mem Positions x t r (mapped_preserved _ _ _ _ Charge M) Fr (Checked _ s x 1 _ (push_charge_checked _) M Fr Live Charge Logic.I) Run Flow).
Qed.
Theorem op_exchange_preserves_mem (s t:state 64 F)r:
mapped s ->frame_record ev ->P s ->
evaluate(function_body guestFn_op_exchange,s)=(r,t) ->finish_or_error r ->P t.
Proof.
intros M Fr Live Run Flow;change(evaluate(Seq(push_charge(n2w 1))exchange_read,s)=(r,t))in Run.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(push_charge(n2w 1),s))as[[err|]x]eqn:Charge in Run.
- injection Run as <- <-;exact(Checked _ s x 1 _ (push_charge_checked _) M Fr Live Charge Flow).
- exact(exchange_read_preserves_mem ev rec P Stack Data checked_swap_tail_mem Positions x t r (mapped_preserved _ _ _ _ Charge M) Fr (Checked _ s x 1 _ (push_charge_checked _) M Fr Live Charge Logic.I) Run Flow).
Qed.
End ChargedExtendedSwapsMem.


Lemma nullary_catalog_dispatch_mem {F}(s t:state 64 F)op f p (P:state 64 F->Prop) r:
(exists cost,dispatch_route op dispatcher=Some(cost,Some(nullary_leaf f))) ->
lookup_code guest_table f (@nil(panSem.v 64))=Some(p,(FEMPTY,One)) ->
has_word s(strlit "op")op ->mapped s ->
(forall x y,memory_globals y=memory_globals x ->memaddrs y=memaddrs x ->P x ->P y) ->
(forall z out,evaluate(p,set_locals FEMPTY(dec_clock s))=(out,z) ->finish_or_error out ->P z) ->
evaluate(dispatcher,s)=(r,t) ->finish_or_error r ->P t.
Proof.
intros(cost & Route) Look Op M Move Body Run Flow.
destruct(dispatch_route_sound _ _ _ Route s Op)as(_ & Eq & _);rewrite Eq in Run.
unfold nullary_leaf in Run;rewrite(evaluate_eqn(Seq _ _))in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate,(evaluate_eqn(panLang.Call _ _ _))in Run;cbn[evaluate_body extra.OPT_MMAP]in Run.
rewrite(proj1 M),Look in Run;destruct(clock s=?0);[injection Run as <- <-;contradiction|];rewrite fix_clock_evaluate in Run.
destruct(evaluate(p,set_locals FEMPTY(dec_clock s)))as[[o|]u]eqn:Inner.
2:{ injection Run as <- <-;contradiction. }
destruct o;try solve[injection Run as <- <-;contradiction].
- destruct(negb _)in Run;[injection Run as <- <-;contradiction|].
rewrite evaluate_eqn in Run;cbn[evaluate_body eval]in Run;destruct(_<=?_)in Run;injection Run as <- <-;[|contradiction].
eapply(Move u);[reflexivity|reflexivity|exact(Body u _ eq_refl Logic.I)].
- injection Run as <- <-;eapply(Move u);[reflexivity|reflexivity|exact(Body u _ eq_refl Flow)].
Qed.
End Qz189d.

Module Qz189e.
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
Import Qzdde Qz3c8.
Import Qz8c Qz190 Qz4c6 Qze66 Qz4c0 Qz4b7 Qzd4 Qz4a.
Import Qze67 Qze6a Qze68 Qz173 Qz479 Qz31e Qze50 Qzdf7 Qz473 Qz2ac Qz120 Qzdb Qze1.
Import Qze6b Qze6c Qz2ee Qz2c2 Qz1a9 Qze65 Qz10 Qzc Qz477 Qz55.
Import Qze72 Qze73 Qze6f Qze71.
Local Opaque guest_table guestAst evaluate dispatcher.
Import Qze92.
Import Qzf07 Qzf02.
Import Qzf0a Qzf44 Qzf43.
Import Qz1596 Qz3de Qz50 Qz3c9 Qz3e4 Qz8b4 Qze93 Qz704 Qz4e8 Qz3d2.
Import Qz1597 Qz159a Qz1b9 Qz1b0 Qz68.
Import Qz1883 Qz1885 Qz1881.
Import Qz188f Qz188b Qz188a Qz1889 Qz466 Qz3b9 Qz1374 Qze63 Qz2ec Qz1890 Qz1892.
Import Qz1893 Qz1898 Qz1899 Qz5f7 Qz5d5 Qz189a Qzf46 Qz1e Qze1 Qz450 Qzf Qz23 Qz2e5 Qz63 Qz1b4.
Import SourceSemantics.

Import Qz157c Qz157e.
Import Qz189b Qz1594 Qz1591 Qz1582 Qz491 Qz48e Qz1593 Qzf2e.
Definition bank_words {F}(origin x:state 64 F) ev rec:=executing_stack_state x ev rec /\observed_equal origin x ev rec.
Lemma bank_words_data {F}(origin x y:state 64 F)ev rec:
memory_globals y=memory_globals x ->bank_words origin x ev rec ->bank_words origin y ev rec.
Proof.
intros D (S & K);split;[exact(executing_stack_data x y ev rec D S)|].
intros a A;rewrite(f_equal fst D:memory y=memory x);exact(K a A).
Qed.
Lemma executing_positioned_call {F}(origin s t:state 64 F)ev rec left_arg right_arg i j sp r:
w2n rec+104<=w2n ev ->mapped s ->frame_record ev ->eval s left_arg=Some(ValWord i) ->eval s right_arg=Some(ValWord j) ->gas_cell s ev 16=panSem.Word sp ->w2n i<w2n sp ->w2n j<w2n sp ->
bank_words origin s ev rec ->evaluate(panLang.Call(Some(None,None))(strlit "stack_swap_positions")[left_arg;right_arg],s)=(r,t) ->launch_flow r ->
bank_words origin t ev rec.
Proof.
intros Gap M Fr Left Right Height FitsI FitsJ Live E Flow;rewrite evaluate_eqn in E;cbn[evaluate_body extra.OPT_MMAP]in E;rewrite Left,Right in E;cbn[option.OPTION_BIND]in E.
assert(Fn:FLOOKUP guest_table(strlit "stack_swap_positions")=Some([(strlit "i",One);(strlit "j",One)],(function_body guestFn_stack_swap_positions,One)))by(vm_compute;reflexivity).
unfold lookup_code in E;rewrite(proj1 M),Fn in E;destruct(_ && _)%bool in E;[|injection E as <- <-;contradiction].
destruct(clock s=?0)in E;[injection E as <- <-;contradiction|];rewrite fix_clock_evaluate in E.
lazymatch type of E with context[evaluate(function_body guestFn_stack_swap_positions,?st)]=>set(en:=st)in E end.
destruct(evaluate(function_body guestFn_stack_swap_positions,en))as[[res|]u]eqn:Body;try rewrite Body in E.
2:{ injection E as <- <-;contradiction. }
destruct res as[| | | |v|tag ex|evt];try solve[injection E as <- <-;contradiction].
- destruct(negb _)in E;injection E as <- <-;[contradiction|].
apply(bank_words_data origin u (set_locals(locals s)u) ev rec eq_refl).
destruct Live as(L & W).
destruct(swap_positions_executing en u ev rec i j sp v M Fr Gap eq_refl eq_refl Height FitsI FitsJ L Body)as(N & K).
exact(conj N(fun a A=>eq_trans(K a A)(W a A))).
- injection E as <- <-;change(tag=strlit "EvmErr")in Flow;subst tag.
exfalso;exact(evm_error_free_sound (fun _=>false)(fun _ Bad=>False_rect _ ltac:(discriminate Bad)) (function_body guestFn_stack_swap_positions) eq_refl en u _ (proj1 M) Body).
Qed.


Theorem executing_extended_swap {F} exchange(s t:state 64 F) ev rec:
eval s frame_opcode_fetch=Some(ValWord(n2w(extended_swap_byte exchange))) ->mapped s ->frame_record ev ->
w2n rec+104<=w2n ev ->executing_stack_state s ev rec ->evaluate(frame_dispatch_call,s)=(None,t) ->
executing_stack_state t ev rec /\observed_equal s t ev rec.
Proof.
intros Fetch M Fr Gap Live Call.
set(en:=dispatch_entry s(n2w(extended_swap_byte exchange))).
assert(Action:forall z r,evaluate(dispatcher,en)=(r,z) ->finish_or_error r ->bank_words s z ev rec).
{ intros z r Run Good;destruct(extended_swap_route exchange)as(Route & Look).
apply(nullary_catalog_dispatch en z _ _ _ (fun x=>bank_words s x ev rec) r Route Look eq_refl M
(fun x y=>bank_words_data s x y ev rec));[|exact Run|exact Good].
intros u out Body Flow;set(entry:=set_locals FEMPTY(dec_clock en))in *.
assert(S:bank_words s entry ev rec)by(exact(conj Live(fun _ _=>eq_refl))).
destruct exchange;
[refine(op_exchange_preserves ev rec (fun x=>bank_words s x ev rec) _ _ _ _ entry u out M Fr S Body Flow)|
refine(op_swapn_preserves ev rec (fun x=>bank_words s x ev rec) _ _ _ _ entry u out M Fr S Body Flow)];
first [exact(fun x (w:bank_words s x ev rec)=>proj1(proj1 w))
|exact(fun x y=>bank_words_data s x y ev rec)
|exact(fun x y a b i j sp r=>executing_positioned_call s x y ev rec a b i j sp r Gap)|idtac].
all:intros stmt x y fuel rr Checked Mx Fx ((St & Bk & R) & W) E Fw;split;
[exact(executing_stack_phrase stmt x y ev rec fuel rr Checked Mx Fx St Bk R E Fw)|].
all:intros a A;rewrite(stack_phrase_cells stmt x y ev rec fuel rr Checked Mx Fx Gap (conj St(conj Bk R)) E Fw a(proj1 A));exact(W a A). }
destruct(source_work_total statement_steps frame_dispatch_call s)as(k & W).
destruct(frame_call_execution s t (n2w(extended_swap_byte exchange)) k (proj1 M) Fetch Call W)
as(z & j & J & [(rv & Run & -> & _)|(exn & h & Run & Handler & H & _)]).
- exact(Action z _ Run Logic.I).
- destruct(Action z _ Run eq_refl)as(Lz & Keep);pose proof(mapped_preserved _ en _ _ Run M)as Mz.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in * end.
destruct(caught_handler_body caught t exn (proj1 Mz) eq_refl Handler)as(err & ls & u & v & _ & Arg & Body & End).
set(entry:=set_locals ls(dec_clock caught))in *;split.
+ exact(executing_stack_data u t ev rec(f_equal (@memory_globals _)End)(executing_stack_exception entry u ev rec err v Mz Fr Gap Lz Arg Body)).
+ intros a Watch;rewrite(f_equal (@memory 64 F) End:memory t=memory u).
exact(eq_trans(caught_observed entry u ev rec err v Mz Fr Gap (proj1 Lz) Arg Body a Watch)(Keep a Watch)).
Qed.

Definition extended_bank_byte b:=(b=?231)||(b=?232)||swap_byte_check b.
Theorem extended_bank_byte_frame {F}(s t:state 64 F) ev rec hp b:
extended_bank_byte b=true ->eval s frame_opcode_fetch=Some(ValWord(n2w b)) ->
mapped s ->frame_record ev ->scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->
FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->w2n hp<=w2n heap_limit ->
executing_stack_state s ev rec ->evaluate(frame_dispatch_call,s)=(None,t) ->
executing_stack_state t ev rec /\observed_equal s t ev rec.
Proof.
intros Check Fetch M Fr Low Gap Hp Hi Live Run;apply orb_true_iff in Check as[Ext|Old].
- apply orb_true_iff in Ext as[A|A];apply N.eqb_eq in A;subst b.
+ exact(executing_extended_swap false s t ev rec Fetch M Fr Gap Live Run).
+ exact(executing_extended_swap true s t ev rec Fetch M Fr Gap Live Run).
- exact(executing_swap_byte_frame s t ev rec hp b Old Fetch M Fr Low Gap Hp Hi Live Run).
Qed.
End Qz189e.

Module Qz189f.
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
Import Qzdde Qz3c8.
Import Qz8c Qz190 Qz4c6 Qze66 Qz4c0 Qz4b7 Qzd4 Qz4a.
Import Qze67 Qze6a Qze68 Qz173 Qz479 Qz31e Qze50 Qzdf7 Qz473 Qz2ac Qz120 Qzdb Qze1.
Import Qze6b Qze6c Qz2ee Qz2c2 Qz1a9 Qze65 Qz10 Qzc Qz477 Qz55.
Import Qze72 Qze73 Qze6f Qze71.
Local Opaque guest_table guestAst evaluate dispatcher.
Import Qz4f6.
Import Qzf21 Qzf22 Qzf25.
Import Qzf64 Qzf26.
Import Qz1598 Qz1599.
Import Qz1887 Qz1888 Qz1886 Qz1882.
Import Qz3ca Qz3be Qz4b6.

Import Qz4bd Qzf24 Qze6e Qzf23 Qze6d Qz4c4.

Import Qz1895 Qz1897 Qz188c Qz1894 Qz188e Qz1376 Qz136f Qz1867 Qz1372 Qz3ab.

Import Qz3 Qz5 Qz1 Qz2c8 Qz2b5 Qz17b Qz2c Qz899 Qz8b0 Qz378 Qzde Qz8b1 Qz8b5 Qz1bd Qz1da Qz1b3 Qz81 Qz54.
Import Qz8b6 Qzd65 Qzd66 Qzddd Qz18 Qz17c ProtectedGlobal Qz17a Qz159 Qz4f Qze3.
Import Qzdde.
Import Qz8c Qz190 Qz4c6 Qze66 Qz4c0 Qz4b7 Qzd4 Qz4a.
Import Qze67 Qze6a Qze68 Qz173 Qz479 Qz31e Qze50 Qzdf7 Qz473 Qz2ac Qz120 Qzdb.
Import Qze6b Qze6c Qz2c2 Qze65 Qz477 Qz55.
Import Qze72 Qze73 Qze6f Qze71.
Import Qze92.
Import Qzf07 Qzf02.
Import Qzf0a Qzf44 Qzf43.
Import Qz1596 Qz3de Qz50 Qz3e4 Qz8b4 Qze93 Qz704 Qz4e8 Qz3d2.
Import Qz1597 Qz159a Qz1b9 Qz1b0 Qz68.
Import Qz1883 Qz1885 Qz1881.
Import Qz188f Qz188b Qz188a Qz1889 Qz466 Qz3b9 Qz1374 Qz2ec Qz1890 Qz1892.
Import Qz1893 Qz1898 Qz5f7 Qz5d5 Qz189a Qzf46 Qz1e Qze1 Qz450 Qzf Qz23 Qz2e5 Qz63 Qz1b4.
Import Qz157c Qz157e.
Import Qz189b Qz1591 Qz1582 Qz491 Qz48e Qz1593 Qzf2e.
Import Qz189c Qz189d Qz1587 Qz1594 Qz189e Qz1899 Qz2ee Qz3c8 Qze63 Qz3c9 Qz1a9 Qzc Qz10.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Definition xinv {F}(ev rec:word 64) tail l (x:state 64 F):=
executing_stack_state x ev rec /\packet_state x ev rec tail /\bank_placement x ev rec l /\gas_cell x ev 88=panSem.Word l.

Lemma xinv_data {F}(x y:state 64 F) root stack ev rec tail l:
nested_frames root stack ((ev,rec)::tail) ->memory_globals y=memory_globals x ->memaddrs y=memaddrs x ->xinv ev rec tail l x ->xinv ev rec tail l y.
Proof.
intros N D A(Sx & Px & Plx & Lx);pose proof(f_equal fst D:memory y=memory x)as Mem.
split;[exact(executing_stack_data x y ev rec D Sx)|split;[exact(packet_state_data x y root stack ev rec tail N D A Px)|]].
split;[intros b0 c Bb Cc;unfold gas_cell in Bb,Cc;rewrite Mem in Bb,Cc;exact(Plx b0 c Bb Cc)|unfold gas_cell in *;rewrite Mem;exact Lx].
Qed.

Lemma xinv_phrase {F}stmt(x y:state 64 F) root stack ev rec tail l fuel rr:
nested_frames root stack ((ev,rec)::tail) ->checked_effects(effect_function stack_effect fuel)stmt=true ->mapped x ->
xinv ev rec tail l x ->evaluate(stmt,x)=(rr,y) ->launch_flow rr ->xinv ev rec tail l y.
Proof.
intros N Checked Mx(Sx & Px & Plx & Lx) E Good.
destruct(nested_frame_geometry _ _ _ N)as((Fx & Gap & _) & _).
destruct(packet_hp x ev rec tail Px)as(hp & Hp).
pose proof Sx as(St & Bk & R).
split;[exact(executing_stack_phrase stmt x y ev rec fuel rr Checked Mx Fx St Bk R E Good)|].
split;[exact(stack_phrase_packet stmt x y root stack ev rec tail l hp fuel rr Checked Mx N Px Hp Sx Lx Plx E Good)|].
exact(stack_phrase_placement stmt x y ev rec l fuel rr Checked Mx Fx Gap Sx Plx Lx E Good).
Qed.

Lemma xinv_positions {F}(x y:state 64 F) root stack ev rec tail l i j sp rv:
nested_frames root stack ((ev,rec)::tail) ->mapped x ->has_word x(strlit "i")i ->has_word x(strlit "j")j ->
gas_cell x ev 16=panSem.Word sp ->w2n i<w2n sp ->w2n j<w2n sp ->xinv ev rec tail l x ->
evaluate(function_body guestFn_stack_swap_positions,x)=(Some(panSem.Return rv),y) ->xinv ev rec tail l y.
Proof.
intros N Mx I J H Li Lj(Sx & Px & Plx & Lx) E.
destruct(nested_frame_geometry _ _ _ N)as((Fx & Gap & _) & _).
pose proof Fx as(_ & Roof & _);change scratchEnd with 2965299200 in Roof.
destruct(packet_hp x ev rec tail Px)as(hp & Hp).
destruct(swap_positions_executing x y ev rec i j sp rv Mx Fx Gap I J H Li Lj Sx E)as(Sy & _).
pose proof Sx as((Ev & Cur & Empty & Placed) & _ & _).
pose proof Placed as(b0 & h & c & fp & top & B & Hh & C & Size & Limit & Floor & Fit & Top & Fpt & Lo & Order & End).
rewrite H in Hh;injection Hh as <-.
destruct(swap_positions_memory x y ev i j sp b0 c rv Mx Fx Ev I J H B Fit Size Li Lj E)as(G & Keep).
assert(Off:forall k,k<=232 ->w2n(ev+n2w k)%w=w2n ev+k)by(intros k K;apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
assert(Fk:forall k,k<=232 ->memory y(ev+n2w k)%w=memory x(ev+n2w k)%w)by(intros k K;apply Keep;unfold outside_interval;rewrite Off by lia;lia).
split;[exact Sy|split].
+ apply(swap_keeps_packet x y root stack ev rec tail i j sp hp rv N Px Hp Mx I J H Li Lj Sx);[|exact E].
intros b1 c1 Bb Cc;destruct(Plx b1 c1 Bb Cc)as[P1|P1];[left;intros l' L';rewrite Lx in L';injection L' as <-;exact P1|right;exact P1].
+ split;[intros b1 c1 Bb Cc;unfold gas_cell in Bb,Cc;rewrite Fk in Bb,Cc by lia;exact(Plx b1 c1 Bb Cc)|unfold gas_cell in *;rewrite Fk by lia;exact Lx].
Qed.

(* positioned_swap_call keeps the invariant (mirror of executing_positioned_call). *)
Lemma xinv_positioned {F}(s t:state 64 F) root stack ev rec tail l left_arg right_arg i j sp r:
nested_frames root stack ((ev,rec)::tail) ->mapped s ->eval s left_arg=Some(ValWord i) ->eval s right_arg=Some(ValWord j) ->
gas_cell s ev 16=panSem.Word sp ->w2n i<w2n sp ->w2n j<w2n sp ->
xinv ev rec tail l s ->evaluate(panLang.Call(Some(None,None))(strlit "stack_swap_positions")[left_arg;right_arg],s)=(r,t) ->launch_flow r ->
xinv ev rec tail l t.
Proof.
intros N M Left Right Height FitsI FitsJ Live E Flow;rewrite evaluate_eqn in E;cbn[evaluate_body extra.OPT_MMAP]in E;rewrite Left,Right in E;cbn[option.OPTION_BIND]in E.
assert(Fn:FLOOKUP guest_table(strlit "stack_swap_positions")=Some([(strlit "i",One);(strlit "j",One)],(function_body guestFn_stack_swap_positions,One)))by(vm_compute;reflexivity).
unfold lookup_code in E;rewrite(proj1 M),Fn in E;destruct(_ && _)%bool in E;[|injection E as <- <-;contradiction].
destruct(clock s=?0)in E;[injection E as <- <-;contradiction|];rewrite fix_clock_evaluate in E.
lazymatch type of E with context[evaluate(function_body guestFn_stack_swap_positions,?st)]=>set(en:=st)in E end.
destruct(evaluate(function_body guestFn_stack_swap_positions,en))as[[res|]u]eqn:Body;try rewrite Body in E.
2:{ injection E as <- <-;contradiction. }
destruct res as[| | | |v|tag ex|evt];try solve[injection E as <- <-;contradiction].
- destruct(negb _)in E;injection E as <- <-;[contradiction|].
apply(xinv_data u(set_locals(locals s)u) root stack ev rec tail l N eq_refl eq_refl).
exact(xinv_positions en u root stack ev rec tail l i j sp v N M eq_refl eq_refl Height FitsI FitsJ Live Body).
- injection E as <- <-;change(tag=strlit "EvmErr")in Flow;subst tag.
exfalso;exact(evm_error_free_sound (fun _=>false)(fun _ Bad=>False_rect _ ltac:(discriminate Bad)) (function_body guestFn_stack_swap_positions) eq_refl en u _ (proj1 M) Body).
Qed.

(* The extended swap opcodes (bytes 231/232) keep the invariant, including the caught-exception handler. *)
Theorem extended_swap_packet {F} exchange(s t:state 64 F) root stack ev rec tail l:
eval s frame_opcode_fetch=Some(ValWord(n2w(extended_swap_byte exchange))) ->mapped s ->nested_frames root stack ((ev,rec)::tail) ->
xinv ev rec tail l s ->evaluate(frame_dispatch_call,s)=(None,t) ->xinv ev rec tail l t.
Proof.
intros Fetch M N Live Call.
destruct(nested_frame_geometry _ _ _ N)as((Fe & Gap & _) & _).
pose proof Fe as(_ & Roof & _);change scratchEnd with 2965299200 in Roof.
set(en:=dispatch_entry s(n2w(extended_swap_byte exchange))).
assert(Action:forall z r,evaluate(dispatcher,en)=(r,z) ->finish_or_error r ->xinv ev rec tail l z).
{ intros z r Run Good;destruct(extended_swap_route exchange)as(Route & Look).
apply(nullary_catalog_dispatch_mem en z _ _ _ (xinv ev rec tail l) r Route Look eq_refl M
(fun x y D A=>xinv_data x y root stack ev rec tail l N D A));[|exact Run|exact Good].
intros u out Body Flow;set(entry:=set_locals FEMPTY(dec_clock en))in *.
assert(S:xinv ev rec tail l entry)by exact Live.
destruct exchange;
[refine(op_exchange_preserves_mem ev rec (xinv ev rec tail l) _ _ _ _ entry u out M Fe S Body Flow)|
refine(op_swapn_preserves_mem ev rec (xinv ev rec tail l) _ _ _ _ entry u out M Fe S Body Flow)].
all:first[exact(fun x (w:xinv ev rec tail l x)=>proj1(proj1 w))
|exact(fun x y D A=>xinv_data x y root stack ev rec tail l N D A)
|exact(fun x y a b i j sp r Mx _ Le Ri H Li Lj Lx E Fl=>xinv_positioned x y root stack ev rec tail l a b i j sp r N Mx Le Ri H Li Lj Lx E Fl)
|exact(fun stmt x y fuel rr Checked Mx _ Lx E Fw=>xinv_phrase stmt x y root stack ev rec tail l fuel rr N Checked Mx Lx E Fw)
|idtac].
}
destruct(source_work_total statement_steps frame_dispatch_call s)as(k & W).
destruct(frame_call_execution s t (n2w(extended_swap_byte exchange)) k (proj1 M) Fetch Call W)
as(z & j & J & [(rv & Run & -> & _)|(exn & h & Run & Handler & H & _)]).
- exact(Action z _ Run Logic.I).
- pose proof(Action z _ Run eq_refl)as(Lz & Pz & Plz & Lxz);pose proof(mapped_preserved _ en _ _ Run M)as Mz.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in * end.
destruct(caught_handler_body caught t exn (proj1 Mz) eq_refl Handler)as(err & ls & u & v & _ & Arg & Body & End).
set(entry:=set_locals ls(dec_clock caught))in *.
pose proof Lz as((Ev & Cur & Empty & _) & _ & _).
pose proof(executing_stack_floor z ev rec Lz)as Rlow.
assert(Mem:memory t=memory u)by exact(f_equal (@memory 64 F) End).
assert(Ad:memaddrs t=memaddrs u)by exact(f_equal (@memaddrs 64 F) End).
destruct(packet_hp z ev rec tail Pz)as(hpz & Hpz).
assert(Pu:packet_state u ev rec tail)
by exact(exception_keeps_packet entry u root stack ev rec tail hpz err v N Pz Hpz Mz Empty Ev Cur Rlow Arg Body).
destruct(exception_frame_keys entry u ev rec err v [] eq_refl Mz Empty Ev Cur Fe Gap Arg Body)as(_ & Keep).
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
assert(R32:w2n(rec+n2w 32)%w=w2n rec+32)by(apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
assert(Fk:forall q,List.In q [8;88;232] ->memory u(ev+n2w q)%w=memory entry(ev+n2w q)%w).
{ intros q K;apply Keep;split.
- intros i I E;apply(f_equal(@w2n 64))in E;destruct K as[<-|[<-|[<-|[]]]];destruct I as[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]];rewrite !Off in E by lia;lia.
- intro E;apply(f_equal(@w2n 64))in E;rewrite Off,R32 in E by(destruct K as[<-|[<-|[<-|[]]]];lia);destruct K as[<-|[<-|[<-|[]]]];lia. }
split;[exact(executing_stack_data u t ev rec(f_equal (@memory_globals _)End)(executing_stack_exception entry u ev rec err v Mz Fe Gap Lz Arg Body))|].
split;[exact(packet_state_data u t root stack ev rec tail N(f_equal (@memory_globals _)End) Ad Pu)|].
split.
+ intros b1 c1 Bb Cc;unfold gas_cell in Bb,Cc;rewrite Mem,Fk in Bb,Cc by(cbn;auto);exact(Plz b1 c1 Bb Cc).
+ unfold gas_cell;rewrite Mem,Fk by(cbn;auto);exact Lxz.
Qed.
End Qz189f.

Module Qz18a0.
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
Import Qzdde Qz3c8.
Import Qz8c Qz190 Qz4c6 Qze66 Qz4c0 Qz4b7 Qzd4 Qz4a.
Import Qze67 Qze6a Qze68 Qz173 Qz479 Qz31e Qze50 Qzdf7 Qz473 Qz2ac Qz120 Qzdb Qze1.
Import Qze6b Qze6c Qz2ee Qz2c2 Qz1a9 Qze65 Qz10 Qzc Qz477 Qz55.
Import Qze72 Qze73 Qze6f Qze71.
Local Opaque guest_table guestAst evaluate dispatcher.

Import Qzf21 Qzf22 Qzf25.
Import Qzf64 Qzf26.
Import Qz1598 Qz1599.
Import Qz1887 Qz1888 Qz1886 Qz1882.
Import Qz3ca Qz3be Qz4b6.

Import Qz4bd Qzf24 Qze6e Qzf23 Qze6d Qz4c4.

Import Qz1895 Qz1897 Qz1894 Qz188e Qz1372.








Import Qze92.
Import Qzf07.
Import Qzf0a Qzf44 Qzf43.
Import Qz3de Qz50 Qz3e4 Qz8b4 Qz704 Qz4e8 Qz3d2.
Import Qz1b9 Qz1b0.
Import Qz1883 Qz1885.
Import Qz466 Qz3b9 Qz2ec Qz1890 Qz1892.
Import Qz1898 Qz5f7 Qz5d5 Qz189a Qzf46 Qz1e Qz450 Qzf Qz23 Qz2e5 Qz63 Qz1b4.
Import Qz157c Qz157e.
Import Qz189b Qz1591 Qz1582 Qz491 Qz48e Qz1593 Qzf2e.
Import Qz189c Qz189d Qz1587 Qz1594 Qz189e Qze63 Qz3c9.

Import Qz3 Qz5 Qz1 Qz2c8 Qz2b5 Qz17b Qz2c Qz899 Qz8b0 Qz378 Qzde Qz8b1 Qz8b5 Qz1bd Qz1da Qz1b3 Qz81 Qz54.
Import Qz8b6 Qzd65 Qzd66 Qzddd Qz17c ProtectedGlobal Qz17a Qz4f Qze3.
Import Qzdde Qz3c8.
Import Qz8c Qz190 Qz4c6 Qze66 Qz4c0 Qz4b7 Qzd4 Qz4a.
Import Qze67 Qze6a Qze68 Qz173 Qz479 Qz31e Qze50 Qzdf7 Qz473 Qz2ac Qz120 Qzdb Qze1.
Import Qze6b Qze6c Qz2ee Qz2c2 Qz1a9 Qze65 Qz10 Qzc Qz477 Qz55.
Import Qze72 Qze73 Qze6f Qze71.
Import Qzf02.
Import Qzf04 Qz4f4 Qz4f0 Qz755 Qz4f2 Qz197 Qzf05 Qz68 Qz4f6.
Import Qz159b Qz159a Qz1596 Qze93 Qz1597.
Import Qz1889 Qz1881 Qz6f5.
Import Qz1893 Qz188b Qz188f.
Import Qz189f Qz1899 Qz9d Qz18 Qz1377 Qz670 Qz188c Qz1376 Qz136f Qz1867 Qz1374 Qz3ab Qz159 Qz188a.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Lemma mapped_addrs {F}(x y:state 64 F):mapped x ->mapped y ->memaddrs y=memaddrs x.
Proof. intros(_ & A)(_ & B);rewrite A,B;reflexivity. Qed.

(* The PUSH immediate suffix: a temporary heap buffer above hp (pointer rewound) and a checked stack phrase. *)
Theorem xinv_immediate_suffix {F}(s t:state 64 F) root stack ev rec tail l hp nbytes r:
mapped s ->nested_frames root stack ((ev,rec)::tail) ->FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->w2n hp<=w2n heap_limit ->
has_word s(strlit "nbytes")nbytes ->w2n nbytes<=32 ->
xinv ev rec tail l s ->evaluate(immediate_suffix,s)=(r,t) ->finish_or_error r ->xinv ev rec tail l t.
Proof.
intros M N Hp Hi Arg Size Live Run Good.
destruct(nested_frame_geometry _ _ _ N)as((Fr & Gap & _) & _).
pose proof Live as(Ls & Ps & Pl & L88).
pose proof(executing_stack_floor s ev rec Ls)as Low.
assert(Buf:exists (x last:state 64 F),be x=be s /\mapped x /\memory x=memory s /\globals x=globals s |+ (strlit "heap_ptr",ValWord(heap_next hp(n2w 32))) /\
has_word x(strlit "mark")hp /\has_word x(strlit "tmp")hp /\has_word x(strlit "nbytes")nbytes /\
w2n hp+32<=w2n heap_limit /\evaluate(immediate_buffer,x)=(r,last) /\memory_globals t=memory_globals last).
{ destruct r as[[| | | |v|tag ex|evt]|];try contradiction;[exact(immediate_buffer_allocated_order s t hp nbytes v M Hp Hi Arg Run)|change(tag=strlit "EvmErr")in Good;subst tag;exact(immediate_alloc_exception_order s t hp nbytes ex M Hp Hi Arg Run)]. }
destruct Buf as(x & last & Bx & Mx & Mem & Gx & Mk & Tmp & Nbytes & Fit & Buf & End).
assert(Tail:exists u z,be u=be x /\mapped u /\globals u=globals x |+ (strlit "heap_ptr",ValWord hp) /\unchanged_around_bytes x u(w2n hp)(w2n nbytes) /\evaluate(immediate_push_end,u)=(r,z) /\memory_globals last=memory_globals z).
{ destruct r as[[| | | |v|tag ex|evt]|];try contradiction;[exact(immediate_buffer_return_order x last hp nbytes hp v Mx Tmp Nbytes Mk Size ltac:(pose proof(w2n_lt heap_limit);lia) Buf)|change(tag=strlit "EvmErr")in Good;subst tag;exact(immediate_buffer_exception_order x last hp nbytes hp ex Mx Tmp Nbytes Mk Size ltac:(pose proof(w2n_lt heap_limit);lia) Buf)]. }
destruct Tail as(u & z & Bu & Mu & Gu & Outside & Tail & Last).
assert(Gl:globals u=globals s)by(rewrite Gu,Gx,FUPDATE_EQ;apply fmap_eq_flookup;intro key;rewrite FLOOKUP_UPDATE;destruct(decide _)as[E|];[subst key;symmetry;exact Hp|reflexivity]).
change(w2n heap_limit)with scratchStart in Fit.
assert(KeepU:forall a,(w2n a+8<=w2n hp \/scratchStart<=w2n a) ->memory u a=memory s a).
{ intros a A;rewrite Outside;[now rewrite Mem|destruct A;[left;lia|right;lia]]. }
pose proof Fr as(Pf & Roof & _);change scratchEnd with 2965299200 in Roof;change(scratchStart<=w2n ev)in Pf.
assert(Lu:xinv ev rec tail l u).
{ assert(Su:executing_stack_state u ev rec).
{ apply(executing_stack_high_data s u ev rec Fr Gap Gl);[|exact Ls].
intros addr High;apply KeepU;right;lia. }
pose proof Ps as(Act & Tl & _).
assert(Seg:forall p q b len,List.In(p,q)((ev,rec)::tail) ->relocated_segment s p b len ->forall a,contained_word b len a ->memory u a=memory s a).
{ intros p q b len In Rs a Cw;apply KeepU;left.
assert(Pp:pair_packet s p q)by(destruct In as[E|In];[injection E as <- <-;exact(full_pair s ev rec Act)|exact(full_pair s p q(Tl p q In))]).
destruct(reserved_allocated s p q b len a Pp Rs Cw)as(h & H & Lo2 & _).
rewrite Hp in H;injection H as <-;exact Lo2. }
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
assert(Fk:forall i,i<=232 ->memory u(ev+n2w i)%w=memory s(ev+n2w i)%w)by(intros i I;apply KeepU;right;rewrite Off by lia;lia).
split;[exact Su|split;[|split]].
- apply(packet_state_frame s u root stack ev rec tail hp N Ps Hp (mapped_addrs s u M Mu)).
+ intros low L;unfold allocated_through in *;rewrite Gl;exact L.
+ intros a A;apply KeepU;right;lia.
+ exact Seg.
- intros b0 c Bb Cc;unfold gas_cell in Bb,Cc;rewrite Fk in Bb,Cc by lia;exact(Pl b0 c Bb Cc).
- unfold gas_cell;rewrite Fk by lia;exact L88. }
assert(Flow:launch_flow r)by(destruct r;exact Good ||exact Logic.I).
pose proof(xinv_phrase immediate_push_end u z root stack ev rec tail l 2 r N immediate_tail_checked Mu Lu Tail Flow)as Lz.
apply(xinv_data z t root stack ev rec tail l N (eq_trans End Last));[|exact Lz].
apply mapped_addrs;[exact(mapped_preserved _ _ _ _ Tail Mu)|exact(mapped_preserved _ _ _ _ Run M)].
Qed.

Import Qz7 Qzed Qz74d Qz74e Qz757 Qz17c Qze93 Qz159b Qz159a Qz159d Qzf07 Qzf0a Qz1b9 Qz1b0 Qz2ee Qz3c8 Qze63 Qz3c9 Qz1a9 Qzc Qz10 Qz1894.

Lemma xinv_immediate_body {F}(s t:state 64 F) root stack ev rec tail l hp nbytes r:
mapped s ->nested_frames root stack ((ev,rec)::tail) ->FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->w2n hp<=w2n heap_limit ->
has_word s(strlit "nbytes")nbytes ->w2n nbytes<=32 ->
xinv ev rec tail l s ->evaluate(function_body guestFn_op_push,s)=(r,t) ->finish_or_error r ->xinv ev rec tail l t.
Proof.
intros M N Hp Hi Arg Size Live Run Good;rewrite(immediate_charge_selected s nbytes Arg)in Run.
change(evaluate(Seq(push_charge nbytes)immediate_suffix,s)=(r,t))in Run.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(push_charge nbytes,s))as[[ex|]u]eqn:E in Run.
- injection Run as <- <-;exact(xinv_phrase (push_charge nbytes) s u root stack ev rec tail l 1 _ N (push_charge_checked nbytes) M Live E Good).
- pose proof(xinv_phrase (push_charge nbytes) s u root stack ev rec tail l 1 _ N (push_charge_checked nbytes) M Live E Logic.I)as Lu.
assert(A:has_word u(strlit "nbytes")nbytes)by(unfold has_word;rewrite(discard_call_locals s u _ _ E);exact Arg).
assert(Ptr:FLOOKUP(globals u)(strlit "heap_ptr")=FLOOKUP(globals s)(strlit "heap_ptr")).
{ refine(run_keeps_key _ (fun f=>bool_decide(f=strlit "charge_gas")) _ (push_charge nbytes,s)(proj1 M) _ _ _ E);vm_compute;reflexivity. }
exact(xinv_immediate_suffix u t root stack ev rec tail l hp nbytes r (mapped_preserved _ _ _ _ E M) N (eq_trans Ptr Hp) Hi A Size Lu Run Good).
Qed.

Theorem xinv_immediate_dispatch {F} b (s t:state 64 F) root stack ev rec tail l hp r:
95<=b<=127 ->has_word s(strlit "op")(n2w b) ->mapped s ->nested_frames root stack ((ev,rec)::tail) ->
FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->w2n hp<=w2n heap_limit ->
xinv ev rec tail l s ->evaluate(dispatcher,s)=(r,t) ->finish_or_error r ->xinv ev rec tail l t.
Proof.
intros Range O M N Hp Hi Live Run Good;pose proof(push_byte_route b Range)as L.
unfold routed_leaf in L;destruct(dispatch_route _ _)as[[cost [leaf|]]|]eqn:R;try discriminate L;injection L as ->.
destruct(dispatch_route_sound _ _ _ R s O)as(_ & Path & _);rewrite Path in Run.
set(en:=set_locals(push_locals(n2w(b-95)))(dec_clock s)).
assert(A:has_word en(strlit "nbytes")(n2w(b-95)))by(unfold has_word,en,push_locals;cbn[locals set_locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Size:w2n(n2w(b-95):word 64)<=32)by(rewrite w2n_n2w,N.mod_small;[lia|change(b-95<18446744073709551616);lia]).
assert(Exit:exists result u,evaluate(function_body guestFn_op_push,en)=(result,u) /\finish_or_error result /\memory_globals t=memory_globals u).
{ destruct r as[[| | | |v|tag ex|evt]|];try contradiction.
- destruct(push_leaf_returns b s t v Range (proj1 M) O Run)as(value & u & Body & End);exists(Some(panSem.Return value)),u;auto.
- change(tag=strlit "EvmErr")in Good;subst tag;destruct(push_leaf_exception b s t ex Range (proj1 M) O Run)as(u & Body & End);exists(Some(Exception(strlit "EvmErr")ex)),u;exact(conj Body(conj eq_refl End)). }
destruct Exit as(result & u & Body & G & End).
pose proof(xinv_immediate_body en u root stack ev rec tail l hp _ result M N Hp Hi A Size Live Body G)as Lu.
apply(xinv_data u t root stack ev rec tail l N End);[|exact Lu].
apply mapped_addrs;[exact(mapped_preserved _ _ _ _ Body M)|exact(mapped_preserved _ _ _ _ Run M)].
Qed.

(* The caught exception handler step at frame level, shared by the opcode frames. *)
Lemma xinv_caught {F}(z t:state 64 F) root stack ev rec tail l exn:
mapped z ->nested_frames root stack ((ev,rec)::tail) ->xinv ev rec tail l z ->
FLOOKUP(locals z)(strlit "err")=Some exn ->evaluate(frame_error_call,z)=(None,t) ->xinv ev rec tail l t.
Proof.
intros Mz N(Lz & Pz & Plz & Lxz) Er Handler.
destruct(nested_frame_geometry _ _ _ N)as((Fe & Gap & _) & _).
pose proof Fe as(_ & Roof & _);change scratchEnd with 2965299200 in Roof.
destruct(caught_handler_body z t exn (proj1 Mz) Er Handler)as(err & ls & u & v & _ & Arg & Body & End).
set(entry:=set_locals ls(dec_clock z))in *.
pose proof Lz as((Ev & Cur & Empty & _) & _ & _).
pose proof(executing_stack_floor z ev rec Lz)as Rlow.
assert(Mem:memory t=memory u)by exact(f_equal (@memory 64 F) End).
assert(Ad:memaddrs t=memaddrs u)by exact(f_equal (@memaddrs 64 F) End).
destruct(packet_hp z ev rec tail Pz)as(hpz & Hpz).
assert(Pu:packet_state u ev rec tail)
by exact(exception_keeps_packet entry u root stack ev rec tail hpz err v N Pz Hpz Mz Empty Ev Cur Rlow Arg Body).
destruct(exception_frame_keys entry u ev rec err v [] eq_refl Mz Empty Ev Cur Fe Gap Arg Body)as(_ & Keep).
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
assert(R32:w2n(rec+n2w 32)%w=w2n rec+32)by(apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
assert(Fk:forall q,List.In q [8;88;232] ->memory u(ev+n2w q)%w=memory entry(ev+n2w q)%w).
{ intros q K;apply Keep;split.
- intros i I E;apply(f_equal(@w2n 64))in E;destruct K as[<-|[<-|[<-|[]]]];destruct I as[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]];rewrite !Off in E by lia;lia.
- intro E;apply(f_equal(@w2n 64))in E;rewrite Off,R32 in E by(destruct K as[<-|[<-|[<-|[]]]];lia);destruct K as[<-|[<-|[<-|[]]]];lia. }
split;[exact(executing_stack_data u t ev rec(f_equal (@memory_globals _)End)(executing_stack_exception entry u ev rec err v Mz Fe Gap Lz Arg Body))|].
split;[exact(packet_state_data u t root stack ev rec tail N(f_equal (@memory_globals _)End) Ad Pu)|].
split.
- intros b1 c1 Bb Cc;unfold gas_cell in Bb,Cc;rewrite Mem,Fk in Bb,Cc by(cbn;auto);exact(Plz b1 c1 Bb Cc).
- unfold gas_cell;rewrite Mem,Fk by(cbn;auto);exact Lxz.
Qed.

Theorem xinv_push_byte {F}(s t:state 64 F) root stack ev rec tail l hp b:
95<=b<=127 ->eval s frame_opcode_fetch=Some(ValWord(n2w b)) ->mapped s ->nested_frames root stack ((ev,rec)::tail) ->
FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->w2n hp<=w2n heap_limit ->
xinv ev rec tail l s ->evaluate(frame_dispatch_call,s)=(None,t) ->xinv ev rec tail l t.
Proof.
intros Range Fetch M N Hp Hi Live Call.
set(en:=dispatch_entry s (n2w b)).
assert(Transfer:forall z r,evaluate(dispatcher,en)=(r,z) ->finish_or_error r ->xinv ev rec tail l z).
{ intros z r Run Good;exact(xinv_immediate_dispatch b en z root stack ev rec tail l hp r Range eq_refl M N Hp Hi Live Run Good). }
destruct(source_work_total statement_steps frame_dispatch_call s)as(k & W).
destruct(frame_call_execution s t (n2w b) k (proj1 M) Fetch Call W)as(z & j & J & [(rv & Run & -> & _)|(exn & h & Run & Handler & H & _)]).
- exact(Transfer z _ Run Logic.I).
- pose proof(Transfer z _ Run eq_refl)as Lz;pose proof(mapped_preserved _ en _ _ Run M)as Mz.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in * end.
exact(xinv_caught caught t root stack ev rec tail l exn Mz N Lz eq_refl Handler).
Qed.

Import Qz188a Qze6a Qz189c Qz1594 Qz189e Qz189b Qzf2e.
(* Opcodes whose leaf is a checked stack phrase keep the invariant. *)
Theorem xinv_static_byte {F}(s t:state 64 F) root stack ev rec tail l op fuel:
opcode_effect_check stack_effect fuel op=true ->eval s frame_opcode_fetch=Some(ValWord op) ->mapped s ->nested_frames root stack ((ev,rec)::tail) ->
xinv ev rec tail l s ->evaluate(frame_dispatch_call,s)=(None,t) ->xinv ev rec tail l t.
Proof.
intros Check Fetch M N Live Call;set(en:=dispatch_entry s op).
assert(Action:forall z r,evaluate(dispatcher,en)=(r,z) ->finish_or_error r ->xinv ev rec tail l z).
{ intros z r Run Flow;unfold opcode_effect_check in Check;destruct(dispatch_route op dispatcher)as[[cost[leaf|]]|]eqn:R;try discriminate Check.
destruct(dispatch_route_sound _ _ _ R en eq_refl)as(_ & Same & _);rewrite Same in Run.
apply(xinv_phrase leaf en z root stack ev rec tail l fuel r N Check M Live Run);destruct r as[[| | | |rv|tag ex|evt]|];exact Flow ||contradiction. }
destruct(source_work_total statement_steps frame_dispatch_call s)as(k & W).
destruct(frame_call_execution s t op k (proj1 M) Fetch Call W)as(z & j & J & [(rv & Run & -> & _)|(exn & h & Run & Handler & H & _)]).
- exact(Action z _ Run Logic.I).
- pose proof(Action z _ Run eq_refl)as Lz;pose proof(mapped_preserved _ en _ _ Run M)as Mz.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in * end.
exact(xinv_caught caught t root stack ev rec tail l exn Mz N Lz eq_refl Handler).
Qed.

(* All bytes the banked driver places (extended bank bytes) keep the packet invariant. *)
Theorem xinv_extended_bank_byte {F}(s t:state 64 F) root stack ev rec tail l hp b:
extended_bank_byte b=true ->eval s frame_opcode_fetch=Some(ValWord(n2w b)) ->mapped s ->nested_frames root stack ((ev,rec)::tail) ->
FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->w2n hp<=w2n heap_limit ->
xinv ev rec tail l s ->evaluate(frame_dispatch_call,s)=(None,t) ->xinv ev rec tail l t.
Proof.
intros Check Fetch M N Hp Hi Live Call;apply orb_true_iff in Check as[Ext|Old].
- apply orb_true_iff in Ext as[A|A];apply N.eqb_eq in A;subst b.
+ exact(extended_swap_packet false s t root stack ev rec tail l Fetch M N Live Call).
+ exact(extended_swap_packet true s t root stack ev rec tail l Fetch M N Live Call).
- apply orb_true_iff in Old as[Swap|Placed].
+ apply andb_true_iff in Swap as(Lo & Up);apply N.leb_le in Lo,Up.
pose proof Live as(Ls & Ps & Pl & L88).
exact(swap_byte_packet s t root stack ev rec tail l b (conj Lo Up) Fetch M N Ls Ps Pl L88 Call).
+ apply orb_true_iff in Placed as[Imm|Static].
* apply andb_true_iff in Imm as(A & B);apply N.leb_le in A,B.
exact(xinv_push_byte s t root stack ev rec tail l hp b (conj A B) Fetch M N Hp Hi Live Call).
* exact(xinv_static_byte s t root stack ev rec tail l _ 3 Static Fetch M N Live Call).
Qed.
End Qz18a0.

Module Qz18a1.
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
Import Qz3 Qz5 Qz1 Qz4d Qz8c Qz67 Qzdd Qz8f Qzef Qzd0 Qza1 Qzed Qzf0 Qzd4 Qz2c.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qzf1.
Import Qz4c Qz42 Qzf2.
Import Qzf3 Qz51 Qz50 Qzd1 Qzf4 Qz5c Qzf5 Qzde Qz68.
Import Qzf6 Qzdb Qz122.
Import MessageFields Qz4e Qz4a Qz40.
Import alignment.
Import Qz1cf Qz1d0.
Import Qz55 Qz2c4 Qz18 Qz2b6.
Import Qz2c2 Qz2c5 Qz3da.
Import Qz3db Qz3dc Qz2ee Qz1a9 Qz54.
Import Qz3dd Qz186e Qz81.
Theorem frame_start_bound_result {F} (s t:state 64 F) ret:
code s=guest_table ->evaluate(function_body guestFn_frame_start,s)=(Some(panSem.Return ret),t) ->
exists (entry z before last:state 64 F),state_frame entry=state_frame s /\code entry=guest_table /\ reached (function_body guestFn_frame_start) s prologue entry /\
((exists v,evaluate(prologue,entry)=(Some(panSem.Return v),z) /\FLOOKUP(locals before)(strlit "done")=Some v /\state_frame before=state_frame z) \/
(exists err (handler:state 64 F),evaluate(prologue,entry)=(Some(panSem.Exception (strlit "EvmErr") err),z) /\
FLOOKUP(locals handler)(strlit "err")=Some err /\state_frame handler=state_frame z /\code handler=guest_table /\evaluate(startup_catch,handler)=(None,before))) /\
evaluate(startup_tail,before)=(Some(panSem.Return ret),last) /\state_frame t=state_frame last.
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
destruct(clock _=?0) eqn:Tick in B2;[discriminate B2|];apply N.eqb_neq in Tick.
rewrite fix_clock_evaluate in B2.
lazymatch type of B2 with context[evaluate(prologue,?st)]=>set(entry:=st) in B2 end.
assert(Inside:reached (function_body guestFn_frame_start) s prologue entry)by(exact(frame_start_reaches_prologue s C Tick)).
destruct(evaluate(prologue,entry)) as [r z] eqn:Run in B2.
destruct r as [res|];[destruct res|];try discriminate B2.
all:try (lazymatch type of B2 with context[if bool_decide (?tag=strlit "EvmErr") then _ else _] => destruct(bool_decide(tag=strlit "EvmErr")) eqn:Tag in B2;[apply bool_decide_spec in Tag;subst tag|discriminate B2] end).
all:repeat match type of B2 with context[match FLOOKUP ?m ?k with _=>_ end] =>destruct(FLOOKUP m k) in B2;try discriminate B2 end.
all:repeat match type of B2 with context[if ?b then _ else _]=>destruct b in B2;try discriminate B2 end.
all:try solve[lazymatch type of B2 with evaluate(_,?before)=_=>exists entry,z,before,last;split;[reflexivity|split;[exact C|split;[exact Inside|split;[left;exists v;split;[exact Run|split;reflexivity]|auto]]] ] end].
lazymatch type of B2 with context[evaluate(?p,?st)]=>set(handler:=st) in B2;change p with startup_catch in B2 end.
destruct(evaluate(startup_catch,handler)) as [[o|] before] eqn:Catch in B2.
- injection B2 as -> _;exact(False_rect _ (falls_through_sound startup_catch eq_refl _ _ _ Catch)).
- exists entry,z,before,last;split;[reflexivity|split;[exact C|split;[exact Inside|split;[right|auto]]]].
exists v,handler;split;[exact Run|split;[reflexivity|split;[reflexivity|split;[|exact Catch]]]].
exact(eq_trans (evaluate_code_invariant _ _ _ _ Run) C).
Qed.
End Qz18a1.

Module Qz18a2.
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
Import Qz1597.
Theorem initialized_preparation_operand_bank input ctxt s0 k lower s:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1e.entry_call start(lower+1) ->saved_pair_words Qz1e.entry_call start(lower+1) ->
reached Qz1e.entry_call start preparation s ->lower<=clock s ->
exists child rec,frame_record child /\scratchStart<=w2n rec /\w2n rec+104<=w2n child /\startup_stack s child rec /\bank_excludes_record s child rec.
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
as(ch & rec & Ret' & Ac & C & Low & Gap & Stack & _);rewrite Ret in Ret';injection Ret' as <-.
destruct(opening_bank_excludes_record op z parent (n2w 0) msg fp sp _ ret Mo Em Ev Cur K Arg Fp Sp Order Sep Room (load_cell_word op msg 120) Len Run)
as(c' & r' & Ret2 & Cur2 & Bank);rewrite Ret in Ret2;injection Ret2 as <-;rewrite C in Cur2;injection Cur2 as <-.
exists c,rec;split;[exact Fr|split;[exact Low|split;[exact Gap|]]].
split;[|apply(bank_exclusion_data z s c rec);[exact(f_equal (@memory_globals _) End)|exact Bank]].
change(startup_stack(state_frame s)c rec);rewrite End.
split;[exact Ac|split;[exact C|split;[|exact Stack]]].
change(empty_word z);unfold empty_word in *;rewrite <-(f_equal (@globals _ _) End:globals s=globals z);exact Es.
Qed.

Theorem initialized_preparation_stack input ctxt s0 k lower s:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1e.entry_call start(lower+1) ->saved_pair_words Qz1e.entry_call start(lower+1) ->
reached Qz1e.entry_call start preparation s ->lower<=clock s ->
exists child rec,frame_record child /\scratchStart<=w2n rec /\w2n rec+104<=w2n child /\startup_stack s child rec.
Proof.
intros D start U P At Time;destruct(initialized_preparation_operand_bank input ctxt s0 k lower s D U P At Time)
as(ev & rec & Fr & Lo & Gap & Stack & Bank);exists ev,rec;auto.
Qed.
End Qz18a2.

Module Qz18a3.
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
Import Qzd0b Qzd0a Qz60f Qz36d ProtectedGlobal Qz36e Qz17c Qz456 Qzc Qz10 Qz45c.
Lemma normal_depth_scratch_order {F}(en z:state 64 F)v cap:
code en=guest_table ->scratch_order cap(globals en) ->evaluate(depth_prepare,en)=(Some(panSem.Return v),z) ->scratch_order cap(globals z).
Proof.
intros C Order Run.
assert(Marks:before_depth_marks en cap 0)by(intros st sh tail R _;exact(depth_reached_order en st cap _ C Order R eq_refl)).
exact(depth_post en cap 0 C Marks (depth_prepare,en)(reached_root _ _)depth_locally_safe _ _ Run Logic.I (N.le_0_l _) Order).
Qed.
Example depth_keeps_frame_floor:call_global_check(strlit "frame_mem_ptr")(enabled(checked_keys(strlit "frame_mem_ptr")))depth_prepare=true.
Proof. vm_compute;reflexivity. Qed.
End Qz18a3.

Module Qz18a4.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Parameters.
Import Ast.
Import Qz171a Qze6f Qz18a3 Qze01 Qzd0b Qzd0a Qz60f Qz36d Qz2b5 ProtectedGlobal Qz36e Qz17c Qz456 Qz45c Qz5 Qz18 Qz1e Qze3 Qz81 Qz1 Qzd4 Qzde Qz4a.
Open Scope N_scope.

Lemma placed_stack_from_fields {F}(s t:state 64 F)ev:
placed_stack s ev ->
(forall a,operand_stack_field ev a ->memory t a=memory s a) ->
(exists fp top,FLOOKUP(globals t)(strlit "frame_mem_ptr")=Some(ValWord fp) /\
FLOOKUP(globals t)(strlit "scratch_ptr")=Some(ValWord top) /\scratchStart<=w2n fp /\w2n fp<=w2n top<=w2n ev) ->
placed_stack t ev.
Proof.
intros (base & sp & cap & oldfp & oldtop & B & S & C & Size & Limit & Floor & Fit & _) Cells
(fp & top & Fp & Top & Lower & Order & Upper).
assert(W:forall i,List.In i [8;16;232] ->gas_cell t ev i=gas_cell s ev i)by(intros i I;apply Cells;exists i;auto).
exists base,sp,cap,fp,top;rewrite !W by(cbn;auto);repeat split;try assumption;lia.
Qed.

Lemma snapshot_placed_fields {F}(s t:state 64 F)ev rec:
frame_record ev ->w2n rec+104<=w2n ev ->placed_stack s ev ->globals t=globals s ->
(forall a,a<>(rec+n2w 24)%w ->memory t a=memory s a) ->placed_stack t ev.
Proof.
intros Fr Gap St G Keep;apply(placed_stack_from_fields s t ev St).
- intros a W;apply Keep;pose proof(proj2(operand_stack_field_offset ev rec a Fr Gap W))as Above.
intro E;subst a;rewrite frame_slot_offset in Above by(pose proof(w2n_lt ev);lia);lia.
- destruct St as(b & h & cap & fp & top & _ & _ & _ & _ & _ & _ & _ & T & Fp & Lo & Ord & Hi).
exists fp,top;rewrite G;auto.
Qed.

Lemma depth_stack_from_fields {F}(s t:state 64 F)ev raised v:
code s=guest_table ->placed_stack s ev ->evaluate(depth_prepare,s)=(preparation_outcome raised v,t) ->
(forall a,operand_stack_field ev a ->memory t a=memory s a) ->placed_stack t ev.
Proof.
intros C Stack Run Cells;apply(placed_stack_from_fields s t ev Stack Cells).
destruct Stack as(b & h & cap & fp & top & _ & _ & _ & _ & _ & _ & _ & Top & Fp & Floor & Order & Hi).
assert(Initial:scratch_order(w2n ev)(globals s))by(exists fp,top;auto).
assert(Marks:before_depth_marks s (w2n ev) 0)by(intros st sh tail R _;exact(depth_reached_order s st _ _ C Initial R eq_refl)).
destruct(depth_post s (w2n ev) 0 C Marks (depth_prepare,s)(reached_root _ _)depth_locally_safe _ _ Run
ltac:(destruct raised;exact Logic.I)(N.le_0_l _) Initial)as(f & p & Fz & Tz & Bounds).
pose proof(full_globals_sound _ _ (@checked_keys_sound _ _) _ depth_keeps_frame_floor s t _ C Run)as K.
rewrite K,Fp in Fz;injection Fz as <-;exists fp,p;rewrite K;auto.
Qed.
End Qz18a4.

Module Qz18a5.
Import Qzd4.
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
Import Qz1e Qze5c Qz1870 Qz5d5 Qz17c Qz3e4 Qz321 Qz2e5 Qz81 Qze1 Qz3 Qz5 Qz23 Qz3de Qz450 Qz18 Qzde Qz326 Qz1da Qz8b1 Qze3 Qz54 Qz1b4 Qz1b3.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import Qz1881 Qz1874 Qz60b Qzf Qzf46 Qz740.
Import Qz1898 Qz18a2 Qz171a Qz18a4 Qz1597 Qze93 Qz5f7 Qz63 Qz1880 Qz6b4 Qz60f Qz189a Qz771 Qz36e Qz49f Qz329 Qz328 Qze6f Qz173 Qz4a Qz8c Qz18 Qz2c2 Qz3d2 Qze34 Qz2ac Qz32b Qz50 Qz51.
Definition operand_fields_preserved {F}(s t:state 64 F)ev:=
forall a,operand_stack_field ev a ->memory t a=memory s a.
End Qz18a5.

Module Qz18a6.
Import Base Classical.
Import words.
Import string.

Import mlstring.
Import panLang.
Import panSem panProps.
Import Qz3 Qz5 Qz55 Qz18 Qz3dc Qz4ac.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Section Continuation.
Context {F:Type}.
Definition continues_zero (r:option(result 64)) := match r with
| None => True | Some(panSem.Return v) => v=ValWord(n2w 0) | _=>False end.
Definition preserves_zero (p:prog 64):=forall (s t:state 64 F) r,mapped s ->
evaluate(p,s)=(r,t) ->continues_zero r ->memory_globals t=memory_globals s.
Lemma zero_read p:read_only index_allow p=true ->preserves_zero p.
Proof. intros A s t r M E _;exact(read_only_sound _ index_allow_sound p A s t r (proj1 M) E). Qed.
Lemma zero_seq a b:preserves_zero a ->preserves_zero b ->preserves_zero(Seq a b).
Proof.
intros A B s t r M E Z;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(evaluate(a,s))as[[x|]u]eqn:H;[injection E as <- <-;exact(A _ _ _ M H Z)|].
exact(eq_trans(B u t r (mapped_preserved _ _ _ _ H M) E Z)(A s u None M H Logic.I)).
Qed.
Lemma zero_if g a b:preserves_zero a ->preserves_zero b ->preserves_zero(If g a b).
Proof.
intros A B s t r M E Z;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s g)as[[[w]| |]|];try solve[injection E as _ <-;reflexivity].
destruct(negb _);[exact(A _ _ _ M E Z)|exact(B _ _ _ M E Z)].
Qed.
Lemma zero_dec x sh e p:preserves_zero p ->preserves_zero(Dec x sh e p).
Proof.
intros P s t r M E Z;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s e);[destruct(bool_decide _)|];try solve[injection E as _ <-;reflexivity].
destruct(evaluate(p,_))as[o u]eqn:B;injection E as <- <-;lazymatch type of B with evaluate(_,?st)=_=>exact(P st u o M B Z) end.
Qed.
Lemma zero_bind key sh f args p:index_allow f=true ->preserves_zero p ->preserves_zero(DecCall key sh f args p).
Proof.
intros A P s t r M E Z;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP _ _)as[vs|];[|injection E as _ <-;reflexivity].
rewrite(proj1 M)in E;destruct(lookup_code _ _ _)as[[b[ls rt]]|]eqn:L;[|injection E as _ <-;reflexivity].
destruct(clock s=?0);[injection E as _ <-;reflexivity|];rewrite fix_clock_evaluate in E.
destruct(evaluate(b,_))as[o u]eqn:B.
pose proof(index_allow_sound _ A _ _ _ _ L (set_locals ls(dec_clock s)) u o (proj1 M) B)as Eq.
destruct o as[res|];[destruct res|];try solve[injection E as _ <-;exact Eq].
destruct(_ && _)%bool;[|injection E as _ <-;exact Eq].
destruct(evaluate(p,_))as[z y]eqn:Y;injection E as <- <-.
lazymatch type of Y with evaluate(_,?st)=_=>exact(eq_trans(P st y z (mapped_preserved _ _ _ _ B M) Y Z) Eq) end.
Qed.
Lemma ordinary_no_return f args (s t:state 64 F) v:
evaluate(Call(Some(None,None)) f args,s)<>(Some(panSem.Return v),t).
Proof.
intro E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP _ _);[|discriminate];destruct(lookup_code _ _ _)as[[b[ls sh]]|];[|discriminate].
destruct(clock s=?0);[discriminate|];rewrite fix_clock_evaluate in E.
destruct(evaluate(b,_))as[[x|]u];[destruct x|];try discriminate;destruct(negb _);discriminate.
Qed.
Lemma zero_finish g f args:preserves_zero(Seq (If g (Call(Some(None,None)) f args) Skip)(panLang.Return(Const(n2w 1)))).
Proof.
intros s t r M E Z;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(evaluate(If g _ _,s))as[[o|]u]eqn:H.
- injection E as <- <-;destruct o;try contradiction;rewrite evaluate_eqn in H;cbn[evaluate_body]in H.
destruct(eval s g)as[[[w]| |]|];try discriminate;destruct(negb _);[exfalso;eapply ordinary_no_return;exact H|].
rewrite evaluate_eqn in H;discriminate.
- rewrite evaluate_eqn in E;injection E as <- <-;discriminate Z.
Qed.
Theorem prologue_dispatch_zero:preserves_zero prologue_dispatch.
Proof.
apply zero_dec;apply zero_seq;[apply zero_if;[apply zero_bind;[reflexivity|apply zero_if;[apply zero_finish|apply zero_read;reflexivity]]|apply zero_read;reflexivity]|apply zero_read;reflexivity].
Qed.
End Continuation.
End Qz18a6.

Module Qz18a7.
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
Import Qz4f5 Qz3e2 Qz60c Qz479 Qz473 Qz477 Qz31e.
Import Qz4d Qz18a6 Qz60d Qz82.
Definition transfer_writer f:=bool_decide(f=strlit "move_ether") ||bool_decide(f=strlit "emit_transfer_log").
End Qz18a7.

Module Qz18a8.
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
Definition dispatch_journal_calls:=let fs:=call_closure 5000 [] [strlit "run_precompile";strlit "precompile_index"] in fun f=>memb f fs.
Example dispatch_journal_check:
List.forallb(entry_ok(strlit "journal_n")dispatch_journal_calls)(functions guestAst)=true /\
keeps_key(strlit "journal_n")dispatch_journal_calls prologue_dispatch=true.
Proof. vm_compute;split;reflexivity. Qed.
Theorem transfer_free_journal_count {F}(s t:state 64 F) ev msg r:
code s=guest_table ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->
gas_cell s ev 112=panSem.Word msg ->gas_cell s msg 136=panSem.Word(n2w 0) ->
evaluate(prologue,s)=(r,t) ->r<>Some Error ->
FLOOKUP(globals t)(strlit "journal_n")=FLOOKUP(globals s)(strlit "journal_n").
Proof.
intros C Ev Ptr NoTransfer Run Good.
destruct(prologue_domains s t ev msg r Ev Ptr Run Good)as(Dp & Dm).
destruct(ordinary_prologue_dispatch s t ev msg r Ev Dp Ptr Dm NoTransfer Run)as(u & Tail & End).
rewrite(f_equal snd End:globals t=globals u).
exact(run_keeps_key _ _ (proj1 dispatch_journal_check)(prologue_dispatch,prologue_entry s msg) C (proj2 dispatch_journal_check) r u Tail).
Qed.
End Qz18a8.

Module Qz18a9.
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
Definition catch_journal_calls:=let fs:=call_closure 5000 [] [strlit "frame_exception"] in fun f=>memb f fs.
Example catch_journal_checked:
List.forallb(entry_ok(strlit "journal_n")catch_journal_calls)(functions guestAst)=true /\
keeps_key(strlit "journal_n")catch_journal_calls startup_catch=true /\
keeps_key(strlit "journal_n")catch_journal_calls startup_tail=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem transfer_free_start_count {F}(s t:state 64 F) ev msg ret:
code s=guest_table ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->
gas_cell s ev 112=panSem.Word msg ->gas_cell s msg 136=panSem.Word(n2w 0) ->
evaluate(function_body guestFn_frame_start,s)=(Some(panSem.Return ret),t) ->
FLOOKUP(globals t)(strlit "journal_n")=FLOOKUP(globals s)(strlit "journal_n").
Proof.
intros C Ev Ptr NoTransfer Run.
destruct(frame_start_bound_result _ _ _ C Run)as(en & z & before & last & Entry & Code & Inside & Path & Tail & End).
set(J:=fun u:state 64 F=>FLOOKUP(globals u)(strlit "journal_n")).
assert(Same:forall u v,state_frame u=state_frame v ->J u=J v)by(intros u v E;exact(f_equal J E)).
assert(Body:forall r,evaluate(prologue,en)=(r,z) ->r<>Some Error ->J z=J s).
{ intros r B Good;rewrite <-(Same _ _ Entry);apply(transfer_free_journal_count en z ev msg r Code);try assumption.
- rewrite(f_equal globals Entry:globals en=globals s);exact Ev.
- unfold gas_cell;rewrite(f_equal memory Entry:memory en=memory s);exact Ptr.
- unfold gas_cell;rewrite(f_equal memory Entry:memory en=memory s);exact NoTransfer. }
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
End Qz18a9.

Module Qz18aa.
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
Theorem reached_snapshot_matches {F}(start x:state 64 F):code start=guest_table ->
reached Qz1e.entry_call start process_launch_tail x ->exists w,eval x (gas_load(strlit "cur_cont")24)=Some(ValWord w) /\FLOOKUP(globals x)(strlit "journal_n")=Some(ValWord w).
Proof.
intros Code X;destruct snapshot_origins as((D & P) & (D1 & P1) & (D2 & P2)).
destruct(reached_incoming _ _ _ D P Qz1e.entry_call start x process_launch_tail Code eq_refl eq_refl X eq_refl)
as(p & z & At & Edge & [Mark|(f & a & ls & sh & Bad & _)]);[|discriminate Bad].
apply before_start_exact in Mark;subst p;unfold snapshot_before_start in Edge;inversion Edge;subst.
destruct(reached_incoming _ _ _ D1 P1 Qz1e.entry_call start z snapshot_before_start Code eq_refl eq_refl At eq_refl)
as(p & v & R & Step & [Mark|(f & a & ls & sh & Bad & _)]);[|discriminate Bad].
apply snapshot_bind_exact in Mark;subst p.
assert(Mem:exists w,has_word z(strlit "snapshot")w /\FLOOKUP(globals z)(strlit "journal_n")=Some(ValWord w)).
{ unfold root_snapshot_bind in Step;inversion Step;subst.
- match goal with E:Qz81.entry_call _ _ _ _ _ _ |- _=>destruct E as(args & _ & L & _);
assert(Fn:FLOOKUP guest_table(strlit "state_snapshot")=Some([],(panLang.Return(Var Global(strlit "journal_n")),One))) by(vm_compute;reflexivity);
pose proof(mapped_body _ _ _ _ _ _ _ _ _ (path_code _ _ Code _ _ R) Fn L) as Bad;discriminate Bad end.
- match goal with E:Qz81.entry_call _ _ _ _ _ _ |- _=>destruct E as(args & _ & L & _);
assert(Fn:FLOOKUP guest_table(strlit "state_snapshot")=Some([],(panLang.Return(Var Global(strlit "journal_n")),One))) by(vm_compute;reflexivity);
pose proof(mapped_body _ _ _ _ _ _ _ _ _ (path_code _ _ Code _ _ R) Fn L) as Eq;match goal with B:evaluate(_,_)=(Some(panSem.Return _),_) |- _=>rewrite Eq in B end end.
match goal with H:shape_of ?a=One |- _=>destruct(shaped_one a H)as[w ->];exists w end.
split;[unfold has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity|].
lazymatch goal with B:evaluate(panLang.Return _,?st)=(_,?last) |- _=>
pose proof(returned_expression _ _ _ _ B)as Val;
pose proof(read_only_sound (fun _=>false) ltac:(intros f Bad;discriminate Bad) (panLang.Return(Var Global(strlit "journal_n"))) eq_refl st last _ (path_code _ _ Code _ _ R) B)as Data;
change(FLOOKUP(globals last)(strlit "journal_n")=Some(ValWord w));rewrite(f_equal snd Data:globals last=globals st);exact Val end. }
destruct Mem as(w & Val & Journal);exists w.
assert(Store:evaluate(snapshot_store,z)=(None,x))by assumption.
assert(G:=proj2(store_keeps_bindings _ _ _ _ Store)).
split;[|rewrite G;exact Journal].
assert(Rec:exists rec,FLOOKUP(globals z)(strlit "cur_cont")=Some(ValWord rec)).
{ pose proof Store as E;rewrite evaluate_eqn in E;cbn[snapshot_store evaluate_body gas_addr eval extra.OPT_MMAP]in E;
destruct(FLOOKUP(globals z)(strlit "cur_cont"))as[[[rec]| |]|]eqn:H;try discriminate E;eexists;reflexivity. }
destruct Rec as(rec & Cur).
destruct(stored_word z x (gas_addr(strlit "cur_cont")24)(Var Local(strlit "snapshot")) _ w (gas_address_eval z _ rec 24 Cur) Val Store)as(Domain & W & _).
apply(read_stored_scalar x _ (rec+n2w 24)%w _);[apply gas_address_eval;now rewrite G|rewrite(proj1(evaluate_invariants _ _ _ _ Store));exact Domain|exact W].
Qed.
End Qz18aa.

Module Qz18ab.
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
Lemma quiet_start_journal {F}(s t:state 64 F) child rec ret:
mapped s ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord child) ->
FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->quiet_system_message s child ->
evaluate(function_body guestFn_frame_start,s)=(Some(panSem.Return ret),t) ->
FLOOKUP(globals t)(strlit "journal_n")=FLOOKUP(globals s)(strlit "journal_n").
Proof.
intros M Ev Cur Quiet Run.
destruct(frame_start_path _ _ _ (proj1 M) Run)as(en & z & before & last & Entry & C & Path & Tail & End).
assert(Pre:FLOOKUP(globals before)(strlit "cur_cont")=Some(ValWord rec) /\
FLOOKUP(globals before)(strlit "journal_n")=FLOOKUP(globals s)(strlit "journal_n")).
{ destruct Path as[(v & Body & Eq)|(v & handler & Body & Err & Eq & Hcode & Catch)].
- pose proof(eq_trans Eq (quiet_prologue_data s en z child (Some(panSem.Return v)) M Ev Quiet Entry ltac:(discriminate) Body))as Same.
pose proof(f_equal snd Same:globals before=globals s)as Gt;split.
+ exact(eq_trans(f_equal(fun g=>FLOOKUP g (strlit "cur_cont"))Gt) Cur).
+ exact(f_equal(fun g=>FLOOKUP g (strlit "journal_n"))Gt).
- pose proof(quiet_prologue_data s en z child (Some(panSem.Exception(strlit "EvmErr")v)) M Ev Quiet Entry ltac:(discriminate) Body)as Same.
destruct(caught_handler_body handler before v Hcode Err Catch)as(err & ls & u & rv & _ & Loc & Hand & Res).
set(st:=set_locals ls(dec_clock handler))in Hand.
assert(Hst:state_frame st=state_frame z)by exact Eq.
assert(Men:mapped en)by(change(mapped(state_frame en));rewrite Entry;exact M).
assert(Mst:mapped st)by(change(mapped(state_frame st));rewrite Hst;exact(mapped_preserved _ _ _ _ Body Men)).
pose proof(eq_trans(f_equal (@memory_globals F) Hst) Same)as St;pose proof(f_equal snd St:globals st=globals s)as Gt.
assert(V:FLOOKUP(globals st)(strlit "ev")=Some(ValWord child))by now rewrite Gt.
assert(R:FLOOKUP(globals st)(strlit "cur_cont")=Some(ValWord rec))by now rewrite Gt.
destruct(handler_stops_pc st u child rec rv (proj1 Mst) V R Hand)as(_ & Cu & _).
assert(K:FLOOKUP(globals u)(strlit "journal_n")=FLOOKUP(globals st)(strlit "journal_n")).
{ refine(full_globals_sound _ _ (preserves_key_sound _ 5) exception_fn _ st u _ (proj1 Mst) Hand);vm_compute;reflexivity. }
pose proof(f_equal (@memory_globals F) Res)as Before;change(memory_globals before=memory_globals u)in Before;injection Before as Bm Bg.
rewrite Bg;split;[exact Cu|exact(eq_trans K(f_equal(fun g=>FLOOKUP g (strlit "journal_n"))Gt))]. }
destruct Pre as(R & K);destruct(startup_tail_writes _ _ _ _ R Tail)as(Gl & Writes).
injection End as Mt Gt;now rewrite Gt,Gl.
Qed.

Definition journal_matches {F}(s:state 64 F) rec :=
exists w,gas_cell s rec 24=panSem.Word w /\ FLOOKUP(globals s)(strlit "journal_n")=Some(ValWord w).
Theorem quiet_start_matches {F}(s t:state 64 F) child rec ret:
mapped s ->empty_word s ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord child) ->
FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->frame_record child ->
w2n rec+104<=w2n child ->quiet_system_message s child ->
evaluate(function_body guestFn_frame_start,s)=(Some(panSem.Return ret),t) ->
journal_matches s rec ->journal_matches t rec.
Proof.
intros M Empty Ev Cur Fr Gap Q Run (w & At & Key).
destruct(quiet_start_table_words _ _ _ _ _ M Empty Ev Cur Fr Gap Q Run)as(_ & Keep).
pose proof(quiet_start_journal _ _ _ _ _ M Ev Cur Q Run)as Journal.
exists w;split;[|exact(eq_trans Journal Key)].
unfold gas_cell in *;rewrite Keep;[exact At|].
pose proof(proj1(proj2 Fr))as Top;change(w2n child+280<=2965299200) in Top.
split.
- intros i In Eq;assert(i<=192)by(repeat destruct In as[<-|In];try contradiction;lia).
apply(f_equal w2n)in Eq;rewrite !frame_slot_offset in Eq by(change(dimword 64)with 18446744073709551616;lia);lia.
- intro Eq;apply(f_equal w2n)in Eq;rewrite !frame_slot_offset in Eq by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
End Qz18ab.

Module Qz18ac.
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
Import Qz186e Qze3 Qz186f Qz49f Qzd78 Qze63 Qz1d5 Qz3dc Qz54.
Local Opaque evaluate guest_table guestAst.
Import Qz18a7.
Import Qz2ac Qz18a9 Qz18aa Qz18ab Qzf50 Qz703.
Import Qz473 Qzde Qz18a1 Qze63 Qz3e4 Qz17c.
Example prologue_keeps_active_pair:
keeps_key(strlit "ev")leaves_active prologue=true /\keeps_key(strlit "cur_cont")leaves_active prologue=true.
Proof. vm_compute;split;reflexivity. Qed.
Theorem startup_protected_cell {F}(s t:state 64 F) ev rec a ret:
mapped s ->empty_word s ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->
FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->
frame_record ev ->w2n rec+104<=w2n ev ->handler_outside ev rec a ->
(forall en z r,reached(function_body guestFn_frame_start)s prologue en ->state_frame en=state_frame s ->
evaluate(prologue,en)=(r,z) ->finish_or_error r ->memory z a=memory en a) ->
evaluate(function_body guestFn_frame_start,s)=(Some(panSem.Return ret),t) ->
FLOOKUP(globals t)(strlit "cur_cont")=Some(ValWord rec) /\memory t a=memory s a.
Proof.
intros M Empty Ev Cur Fr Gap Away Keep Run.
destruct(frame_start_bound_result _ _ _ (proj1 M) Run)as(en & z & before & last & Entry & C & Site & Path & Tail & End).
assert(Men:mapped en)by(change(mapped(state_frame en));rewrite Entry;exact M).
assert(Bind:forall r,evaluate(prologue,en)=(r,z) ->FLOOKUP(globals z)(strlit "ev")=Some(ValWord ev) /\
FLOOKUP(globals z)(strlit "cur_cont")=Some(ValWord rec)).
{ intros r B;split.
- transitivity(FLOOKUP(globals en)(strlit "ev"));[exact(run_keeps_key _ _ (proj1 active_writer_table)(prologue,en) C (proj1 prologue_keeps_active_pair) r z B)|].
rewrite(f_equal globals Entry:globals en=globals s);exact Ev.
- transitivity(FLOOKUP(globals en)(strlit "cur_cont"));[exact(run_keeps_key _ _ (proj2 active_writer_table)(prologue,en) C (proj2 prologue_keeps_active_pair) r z B)|].
rewrite(f_equal globals Entry:globals en=globals s);exact Cur. }
assert(Pre:FLOOKUP(globals before)(strlit "cur_cont")=Some(ValWord rec) /\memory before a=memory s a).
{ destruct Path as[(v & B & _ & S)|(v & handler & B & Err & S & Ch & Catch)].
- rewrite(f_equal globals S:globals before=globals z),(f_equal memory S:memory before=memory z),
(Keep en z _ Site Entry B Logic.I),(f_equal memory Entry:memory en=memory s);exact(conj(proj2(Bind _ B))eq_refl).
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
destruct(exception_frame_keys st u ev rec err rv [] eq_refl Mst Em V R Fr Gap Loc Hand)as(_ & Safe).
destruct(handler_stops_pc st u ev rec rv (proj1 Mst) V R Hand)as(_ & Cu & _).
rewrite(f_equal globals Res:globals before=globals u),(f_equal memory Res:memory before=memory u),
(Safe a Away),(f_equal memory Hst:memory st=memory z),(Keep en z _ Site Entry B eq_refl),(f_equal memory Entry:memory en=memory s);auto. }
destruct Pre as(R & Word);destruct(startup_tail_writes _ _ _ _ R Tail)as(G & W).
rewrite(f_equal globals End:globals t=globals last),(f_equal memory End:memory t=memory last),G.
split;[exact R|];destruct W as[->|(_ & Safe)];[exact Word|rewrite Safe by exact(proj2 Away);exact Word].
Qed.
End Qz18ac.

Module Qz18ad.
Import Qzd4.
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
Import Qz1e Qze5c Qz1870 Qz5d5 Qz17c Qz3e4 Qz321 Qz2e5 Qz81 Qze1 Qz3 Qz5 Qz23 Qz3de Qz450 Qz18 Qzde Qz326 Qz1da Qz8b1 Qze3 Qz54 Qz1b4 Qz1b3.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import Qz1881 Qz1874 Qz60b Qzf Qzf46 Qz740.
Import Qz1898 Qz18a2 Qz171a Qz18a4 Qz1597 Qze93 Qz5f7 Qz63 Qz1880 Qz6b4 Qz60f Qz189a Qz771 Qz36e Qz329 Qz328 Qze6f Qz173 Qz4a Qz8c Qz18 Qz2c2 Qz3d2 Qze34 Qz2ac Qz32b Qz50 Qz51.
Import Qz18a5 Qz36d Qzc Qz10 Qz4e8 Qz8b4 Qze63 Qz473 Qz3df Qz55 Qzd78 Qz8f Qz49f Qz3dc Qzf2 Qz186f.

Definition depth_operand_fields {F}(start:state 64 F) lower:=forall s en fin ev rec v,
reached Qz1e.entry_call start preparation s ->active_child s ev ->
FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->frame_record ev ->w2n rec+104<=w2n ev ->
reached preparation s depth_prepare en ->memory_globals en=memory_globals s ->
evaluate(depth_prepare,en)=(Some(panSem.Return v),fin) ->lower<=clock fin ->
operand_fields_preserved en fin ev.

Import Qz18ac Qz60d Qz60c Qz477 Qz4f5 Qz56 Qz31b Qz31e Qz479 Qz165f.
End Qz18ad.

Module Qz18ae.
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

Local Example gas_used_decl:
FLOOKUP guest_table(strlit "frame_state_gas_used")=
Some([(strlit "e",One)],(function_body guestFn_frame_state_gas_used,One)).
Proof. vm_compute;reflexivity. Qed.

Local Opaque guest_table guestAst.

Import Qz1731 Qze7b Qz4a Qz8b1 Qze7c Qz4b7 Qz171a Qz18ad Qz18a5 Qz614 Qz3d2 Qze34 Qz23 Qz450 Qze3 Qz31b Qz5d5 Qz63 Qz186f.
Definition buffer_header_field (ev a:word 64):=exists i,List.In i [24;32;40] /\ a=(ev+n2w i)%w.
Definition prepared_layout_field (ev a:word 64):=operand_stack_field ev a \/buffer_header_field ev a.
Lemma prepared_layout_offset ev a:prepared_layout_field ev a ->
exists i,List.In i [8;16;232;24;32;40] /\ a=(ev+n2w i)%w.
Proof. intros[(i & I & ->)|(i & I & ->)];exists i;split;auto;cbn in *;tauto. Qed.
Lemma depth_layout_store {F}(s t:state 64 F) ev a e off:
frame_record ev ->active_child s ev ->prepared_layout_field ev a ->(off=192 \/ off=200) ->
Qze7b.word_locals s ->word_value e=true ->
evaluate(Store(gas_addr(strlit "ev")off)e,s)=(None,t) ->memory t a=memory s a.
Proof.
intros (_ & Bound & _) Current Field O Loc One Run.
destruct(prepared_layout_offset _ _ Field)as(i & I & ->).
change(w2n ev+280<=2965299200)in Bound.
assert(Roof:w2n ev+280<dimword 64)by(change(dimword 64)with 18446744073709551616;lia).
assert(Addr:w2n(ev+n2w off)%w=w2n ev+off)by(rewrite frame_slot_offset by lia;reflexivity).
destruct(bounded_store_effect _ e s t None (ev+n2w off)%w 8 (gas_address_eval s _ ev off Current)
ltac:(rewrite Addr;lia) ltac:(intros v V;rewrite(word_value_length s e v Loc One V);reflexivity) Run)as(_ & Keep).
apply Keep;unfold outside_interval;rewrite Addr;rewrite frame_slot_offset by (cbn in I;intuition lia);cbn in I;intuition lia.
Qed.


Theorem depth_prepare_layout_field {F}(en t:state 64 F)ev msg ret a:
mapped en ->active_child en ev ->gas_cell en ev 112=panSem.Word msg ->handler_frame_cells ev ->frame_record ev ->
w2n msg+176<=scratchStart ->prepared_layout_field ev a ->
(forall p s,reached depth_prepare en p s ->Qze7b.word_locals s) ->depth_prepare_outcome_cells en a ->
evaluate(depth_prepare,en)=(Some(panSem.Return ret),t) ->memory t a=memory en a.
Proof.
intros Map Active Message Cells Fr MsgFit Field Loc Calls Run.
assert(Above:scratchStart<=w2n a).
{ destruct(prepared_layout_offset _ _ Field)as(i & I & ->);destruct Fr as(Lo & Hi & _);change(w2n ev+280<=2965299200)in Hi;rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;cbn in I;intuition lia);lia. }
set(P:=@tracked_word F a(memory en a)).
assert(Plan:preserves_phrase depth_prepare en P depth_prepare).
{ refine(invariant_check_sound depth_prepare en P(tracked_word_frame a(memory en a))
direct_prepare preparation_callee _ _ depth_prepare direct_prepare_plan).
- intros p Checked s outcome z Visit Prior Eval Flow.
pose proof(path_mapped _ _ _ _ Map Visit)as Ms.
unfold direct_prepare in Checked;apply orb_true_iff in Checked as[Pure|Stores].
+ apply(tracked_word_frame _ _ s z);[|exact Prior].
exact(arithmetic_read_only_sound no_reads no_reads_sound p Pure s z outcome(proj1 Ms)Eval).
+ apply prepare_store_exact in Stores;unfold P,tracked_word in *.
pose proof(proj2(reached_keeps_key _ _(proj1 active_writer_table)depth_prepare en p s
(proj1 Map)depth_keeps_active Visit))as Current.
rewrite Active in Current.
destruct Stores as[->|[->| ->]];pose proof(normal_store_flow _ _ _ _ _ Eval Flow)as ->.
* rewrite(depth_layout_store s z ev a (Var Local(strlit "used")) 200 Fr Current Field (or_intror eq_refl)(Loc _ _ Visit) eq_refl Eval);exact Prior.
* rewrite(depth_layout_store s z ev a (panLang.Const(n2w 0)) 192 Fr Current Field (or_introl eq_refl)(Loc _ _ Visit) eq_refl Eval);exact Prior.
* assert(EnSlot:memaddrs en(ev+n2w 112)%w).
{ rewrite(proj2 Map);apply(proj2 Cells);try lia;reflexivity. }
pose proof(reservoir_message_read en s ev msg(proj1 Map)Active EnSlot Message Visit)as LocalMsg.
destruct(gas_cell s ev 72)as[w]eqn:Read.
assert(Slot:memaddrs s(ev+n2w 72)%w).
{ rewrite(proj2 Ms);apply(proj2 Cells);try lia;reflexivity. }
pose proof(frame_slot_read s ev 72 w Current Slot Read)as Value.
destruct(stored_word s z _ _ _ _(increment_eval s _ msg(n2w 48)LocalMsg)Value Eval)as(_ & _ & Keep).
rewrite Keep;[exact Prior|].
intro Eq;apply(f_equal w2n)in Eq;rewrite frame_address in Eq by
(unfold scratchStart in MsgFit;change(dimword 64)with 18446744073709551616;lia);lia.
- intros p f args Checked Here s body ls rt outcome z Visit Prior Enter Eval Flow.
pose proof(path_code _ _ (proj1 Map) _ _ Visit)as Code.
apply orb_true_iff in Checked as[Helper|Reader].
+ unfold P,tracked_word in *.
rewrite(Calls p f args s body ls rt outcome z Helper Here Visit Enter Eval Flow);exact Prior.
+ apply bool_decide_spec in Reader;subst f;pose proof Enter as(vs & Args & Lookup & Tick).
pose proof(mapped_body s _ _ _ _ _ _ _ _ Code gas_used_decl Lookup)as ->.
apply(tracked_word_frame _ _ s z);[|exact Prior].
exact(arithmetic_read_only_sound _ no_reads_sound (function_body guestFn_frame_state_gas_used)
eq_refl (set_locals ls(dec_clock s))z outcome Code Eval). }
exact(Plan en _ t(reached_root _ _)eq_refl Run Logic.I).
Qed.







Lemma declarations_keep_word_locals {F} ds(s t:state 64 F):
evaluate_decls s ds=Some t ->Qze7b.word_locals s ->Qze7b.word_locals t.
Proof.
revert s t;induction ds as[|d ds IH];intros s t E W;[injection E as <-;exact W|].
destruct d;rewrite evaluate_decls_cons_cases in E;
repeat match type of E with context[match ?x with _=>_ end]=>destruct x eqn:?;cbn beta iota zeta in E end;
try discriminate E;exact(IH _ _ E W).
Qed.
End Qz18ae.

Module Qz18af.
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
Import Qzd05.
Lemma direct_dispatch_offsets_cell {F}(en s t:state 64 F) ev msg addr a e r:
mapped en ->FLOOKUP(globals en)(strlit "ev")=Some(ValWord ev) ->handler_frame_cells ev ->
gas_cell en ev 112=panSem.Word msg ->w2n msg+176<=scratchStart ->scratchStart<=w2n addr ->
(forall i,List.In i [48;56;80] ->addr<>(ev+n2w i)%w) ->
reached dispatch_body en(Store a e)s ->dispatch_direct a e=true ->evaluate(Store a e,s)=(r,t) ->
memory t addr=memory s addr.
Proof.
intros M Ev Cells V Extent Floor Away At Q E;pose proof(proj1 M) as C.
assert(Sep:forall dst v,eval s a=Some(ValWord dst) ->eval s e=Some v ->misses_words addr dst(flatten v)).
{ intros dst v Dest Val;unfold dispatch_direct in Q;apply Bool.orb_true_iff in Q as[Message|Frame].
+ apply(dispatch_message_store_separate en s ev msg addr a e dst v C Ev);try assumption.
rewrite(proj2 M);apply(proj2 Cells);try lia;reflexivity.
+ destruct(scoped_stores_scalar dispatch_frame_write dispatch_member dispatch_frame_nested dispatch_body FEMPTY dispatch_frame_shapes
en s a e C ltac:(intros k sh Bad;discriminate Bad) At Frame v Val) as(w & ->).
destruct(dispatch_frame_offset a e Frame) as(i & Inside & ->).
pose proof(proj2(reached_keeps_key _ _ (proj1 active_writer_table) _ en _ _ C dispatch_keeps_ev At))as G.
change(eval s(gas_addr(strlit "ev")i)=Some(ValWord dst))in Dest;
rewrite(gas_address_eval s _ ev i (eq_trans G Ev)) in Dest;injection Dest as <-;split;[|exact Logic.I].
exact(Away i Inside). }
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s a)as[[[dst]| | ]|]eqn:A in E;try solve[injection E as <- <-;reflexivity].
destruct(eval s e)as[v|]eqn:Val in E;[|injection E as <- <-;reflexivity].
destruct(mem_stores _ _ _ _)as[m|]eqn:Put in E;injection E as <- <-;[|reflexivity].
exact(misses_words_sound _ _ _ _ _ _ (Sep dst v A Val) Put).
Qed.
Theorem dispatch_exact_offsets_from_accounts input ctxt s0 k en ev msg addr r t:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start dispatch_body en ->FLOOKUP(globals en)(strlit "ev")=Some(ValWord ev) ->
handler_frame_cells ev ->gas_cell en ev 112=panSem.Word msg ->w2n msg+176<=scratchStart ->
scratchStart<=w2n addr ->(forall i,List.In i [48;56;80;64;72;184;192] ->addr<>(ev+n2w i)%w) ->
(forall p args,calls_here p(strlit "compute_jumpdests")args ->
preserves_invocation dispatch_body en (tracked_word addr(memory en addr))p(strlit "compute_jumpdests")args) ->
(forall p f args,List.In f account_queries ->calls_here p f args ->
preserves_invocation dispatch_body en (tracked_word addr(memory en addr))p f args) ->
evaluate(dispatch_body,en)=(r,t) ->finish_or_error r ->memory t addr=memory en addr.
Proof.
intros D start Root Ev Cells Value Ext Floor Away Bitmap Data Run Flow.
assert(M:mapped start) by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M Root)as Me;pose proof(proj1 Me)as C.
lazymatch type of en with state 64 ?F=>set(P:=@tracked_word F addr(memory en addr))end.
assert(Keep:preserves_phrase dispatch_body en P dispatch_body).
{ refine(invariant_check_sound _ _ P (tracked_word_frame addr(memory en addr)) semantic_dispatch_leaf semantic_dispatch_callee _ _ _ semantic_dispatch_check).
- intros p H s o z Visit Val E Good;unfold semantic_dispatch_leaf in H;repeat rewrite Bool.orb_true_iff in H;destruct H as[[Pure|Copy]|Direct].
+ exact(tracked_word_frame _ _ _ _ (arithmetic_read_only_sound _ (@no_reads_sound _) p Pure s z o (path_code _ _ C _ _ Visit) E) Val).
+ apply dispatch_copy_exact in Copy;subst p.
refine(preserves_plain_call dispatch_body en P (tracked_word_frame addr(memory en addr)) None _ _ eq_refl _ s o z Visit Val E Good).
intros u b ls rt rr v At Prior Enter Body _;pose proof(dispatch_copy_separates_scratch start u b ls rt addr M
(declaration_base _ _ _ D)(reached_trans _ _ _ _ _ _ Root At) Enter Floor)as Foot.
pose proof(path_code _ _ C _ _ At)as Cu;unfold P,tracked_word in *;
rewrite(run_memory_cell b (set_locals ls(dec_clock u))addr Cu Foot (_,_) (reached_root _ _)
(Qz17b.checked_callee _ _ _ _ _ _ Cu Enter) rr v Body);exact Prior.
+ destruct p;try discriminate Direct;unfold P,tracked_word in *;
rewrite(direct_dispatch_offsets_cell en s z ev msg addr _ _ o Me Ev Cells Value Ext Floor (fun i H=>Away i (in_or_app [48;56;80] [64;72;184;192] i (or_introl H))) Visit Direct E);exact Val.
- intros p f args H Here;unfold semantic_dispatch_callee in H;repeat rewrite Bool.orb_true_iff in H;destruct H as[[[Read|Fee]|Bit]|Query].
+ intros s b ls rt o z At Prior Enter E _;pose proof(path_code _ _ C _ _ At)as Cu.
pose proof(excluded_body any_store dispatch_reader dispatch_readers_closed s f args b ls rt Cu Enter Read)as Safe.
assert(Foot:table_writes_separate b(set_locals ls(dec_clock s))addr).
{ split;intros a e st dst;[intros v Visit|intro Visit];pose proof(excluded_reach any_store dispatch_reader dispatch_readers_closed _ (set_locals ls(dec_clock s)) _ st Cu Safe Visit)as Bad;discriminate Bad. }
unfold P,tracked_word in *;rewrite(run_memory_cell b (set_locals ls(dec_clock s)) addr Cu Foot (_,_) (reached_root _ _)
(Qz17b.checked_callee _ _ _ _ _ _ Cu Enter) o z E);exact Prior.
+ intros s b ls rt o z At Prior Enter E _;pose proof(path_code _ _ C _ _ At)as Cu.
pose proof(proj2(reached_keeps_key _ _ (proj1 active_writer_table) _ en _ _ C dispatch_keeps_ev At))as G.
assert(AwayFee:forall i,List.In i [64;72;184;192] ->addr<>(ev+n2w i)%w).
{ intros i H;apply Away;exact(in_or_app [48;56;80] [64;72;184;192] i (or_intror H)). }
pose proof(separated_fee_writes s f args b ls rt ev addr Cu(eq_trans G Ev)AwayFee Fee Enter)as Foot.
unfold P,tracked_word in *;rewrite(run_memory_cell b (set_locals ls(dec_clock s)) addr Cu Foot (_,_) (reached_root _ _)
(Qz17b.checked_callee _ _ _ _ _ _ Cu Enter) o z E);exact Prior.
+ apply bool_decide_spec in Bit;subst f;exact(Bitmap p args Here).
+ unfold query_name in Query;apply existsb_exists in Query as(g & In & Eq);apply bool_decide_spec in Eq;subst g;
exact(Data p f args In Here). }
apply(Keep _ r _ (reached_root _ _) eq_refl Run);destruct r as[[| | | |v|tag ex|event]|];exact Flow || contradiction.
Qed.
End Qz18af.

Module Qz18b0.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qz36d Qz81 Qz3 Qz5 Qz18 Qzd4 Qzab0 Qz4e8 Qz8b1 Qz621 Qzcf7.
Open Scope N_scope.
Local Opaque evaluate guestAst.
Import Qzdc0 Qz876.
Definition delegation_body_test(p:prog 64):=match p with
|Dec a _ _ (Dec b _ _ (Dec c _ _ (DecCall d _ _ _ _)))=>
bool_decide(a=strlit "msg") && bool_decide(b=strlit "te") &&
bool_decide(c=strlit "benv") && bool_decide(d=strlit "written")
|_=>false end.
Definition outside_delegation f:=negb(bool_decide(f=strlit "set_delegation")).
Example delegation_body_cut:
forallb(cut_entry delegation_site delegation_body_test outside_delegation)(functions guestAst)=true /\
before_cut delegation_site delegation_body_test outside_delegation depth_prepare=true /\
before_cut delegation_site delegation_body_test outside_delegation deleg_body=false.
Proof. vm_compute;repeat split;reflexivity. Qed.

Theorem delegation_requires_authorizations {F}(en entry:state 64 F) ev msg:
mapped en ->FLOOKUP(globals en)(strlit "ev")=Some(ValWord ev) ->handler_frame_cells ev ->gas_cell en ev 112=panSem.Word msg ->
reached depth_prepare en deleg_body entry ->exists te count,
gas_cell en msg 8=panSem.Word te /\gas_cell en te 152=panSem.Word count /\count<>n2w 0.
Proof.
intros M E Cells Message At.
destruct delegation_body_cut as(Closed & Init & End).
destruct(reached_cut _ _ _ Closed _ _ _ _ (proj1 M) Init End At)as(q & x & Call & Site & _).
destruct(gas_cell en msg 8)as[te]eqn:T;destruct(gas_cell en te 152)as[count]eqn:N.
exists te,count;split;[reflexivity|split;[exact N|]].
intros ->;assert(Dom:memaddrs en(ev+n2w 112)%w)by(rewrite(proj2 M);apply(proj2 Cells);[lia|reflexivity]).
pose proof(empty_depth_no_delegation en x ev msg te q (proj1 M) E Dom Message T N Site);congruence.
Qed.
End Qz18b0.

Module Qz18b1.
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

Import Qzd04 Qz18b0.
Definition authorization_word_sites {F}(en:state 64 F) msg addr:=
forall te count,gas_cell en msg 8=panSem.Word te ->gas_cell en te 152=panSem.Word count ->count<>n2w 0 ->
forall entry,reached depth_prepare en deleg_body entry ->forall site s f args b ls rt,
reached deleg_body entry site s ->calls_here site f args ->delegation_unproved f=true ->
Qz81.entry_call s f args b ls rt ->table_writes_separate b(set_locals ls(dec_clock s))addr.
Theorem initialized_delegation_word input ctxt s0 k en ev msg addr:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start depth_prepare en ->FLOOKUP(globals en)(strlit "ev")=Some(ValWord ev) ->
handler_frame_cells ev ->gas_cell en ev 112=panSem.Word msg ->scratchStart<=w2n addr ->
(forall i,List.In i [64;72;184;192] ->addr<>(ev+n2w i)%w) ->authorization_word_sites en msg addr ->
forall site s args b ls rt,reached depth_prepare en site s ->calls_here site(strlit "set_delegation")args ->
Qz81.entry_call s(strlit "set_delegation")args b ls rt ->table_writes_separate b(set_locals ls(dec_clock s))addr.
Proof.
intros D start Root Ev Cells Msg Floor Away Data site s args b ls rt At Here Enter.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M Root)as Me;pose proof(proj1 Me)as C.
pose proof(path_code _ _ C _ _ At)as Cs.
assert(Fn:FLOOKUP guest_table(strlit "set_delegation")=Some([],(deleg_body,One)))by(vm_compute;reflexivity).
pose proof Enter as(vs & Args & Look & Tick);pose proof(mapped_body _ _ _ _ _ _ _ _ _ Cs Fn Look)as ->.
set(entry:=set_locals ls(dec_clock s))in *.
assert(Body:reached depth_prepare en deleg_body entry).
{ eapply reached_child;[exact At|];destruct site;cbn[calls_here]in Here;try contradiction;destruct Here as[-> ->];
first[exact(called_run _ _ _ _ _ _ _ Enter)|exact(bound_run _ _ _ _ _ _ _ _ _ Enter)]. }
destruct(delegation_requires_authorizations en entry ev msg Me Ev Cells Msg Body)as(te & count & Te & N & Pos).
pose proof(reached_trans _ _ _ _ _ _ Root Body)as Hit.
pose proof(proj2(reached_keeps_key _ _ (proj1 active_writer_table) _ en _ _ C depth_keeps_active At))as G.
apply(delegation_data_footprint input ctxt s0 k entry ev addr D Hit (eq_trans G Ev) Floor Away).
intros p u f xs q loc sh V Call Sel H;destruct(delegation_cases f Sel)as[Id|[Id|Other]];[subst f|subst f|exact(Data te count Te N Pos entry Body p u f xs q loc sh V Call Other H)].
- exact(heap_table_constructor_writes start u p xs q loc sh addr M (declaration_base _ _ _ D)(reached_trans _ _ _ _ _ _ Hit V) Call H Floor).
- exact(delegation_nibble_writes input ctxt s0 k entry p u xs q loc sh addr D Hit V Call H Floor).
Qed.
End Qz18b1.

Module Qz18b2.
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
Import Qzd0f Qz8b1 Qz54 Qz8aa Qz173 Qze7 Qz329.
Import Qze34 Qze3 Qze43 Qzd0d Qzd0b Qz60f Qzd08 Qz6b4 Qzd0e Qz621 Qz8b5 Qz8af Qz55 Qz36d.
Theorem opened_record_order_at_dispatch {F}(start x en entry:state 64 F) lower child rec a:
mapped start ->base_addr start=n2w sourceBase ->
unpaired_releases_from Qz1e.entry_call start(lower+1) ->saved_pair_words Qz1e.entry_call start(lower+1) ->
reached Qz1e.entry_call start preparation x ->lower<=clock x ->opened_child_layout x child ->
reached preparation x depth_prepare en ->memory_globals en=memory_globals x ->
reached depth_prepare en dispatch_body entry ->FLOOKUP(globals x)(strlit "cur_cont")=Some(ValWord rec) ->w2n rec<=w2n a ->dispatch_order entry a.
Proof.
intros M B U P Rx T Layout Re Eq Visit Cur Above;pose proof(proj1 M)as C.
destruct(preparation_open_field_path start x C Rx)as(op & z & msg & ret & Open & _ & _ & _ & Run & End & Clock).
pose proof(opening_uses_clock op z ret Run)as Tick.
pose proof(opening_entry_arenas start op (lower+1) M B U P Open ltac:(lia))as Arena.
destruct(open_preserves_arenas op z _ (path_mapped _ _ _ _ M Open) Arena Run Logic.I)as(hp & fp & sp & Ptr & Ordered).
assert(G:globals en=globals x)by exact(f_equal snd Eq).
assert(A:guest_arenas en).
{ exists hp,fp,sp;split;[unfold arena_pointers;rewrite G,(f_equal (@globals _ _) End:globals x=globals z);exact Ptr|exact Ordered]. }
pose proof(reached_trans _ _ _ _ _ _ Rx Re)as Depth;pose proof(path_code _ _ C _ _ Depth)as Ce.
destruct(reached_depth_record_order start en C Depth)as(_ & other & R & Init);rewrite G,Cur in R;injection R as <-.
intros q u Seen Observer;pose proof(reached_trans _ _ _ _ _ _ Visit Seen)as Path.
split;[|exact(depth_observed_arenas start en u q M B Depth A Path Observer)].
destruct(depth_reached_order en u (w2n rec)q Ce Init Path Observer)as(lo & hi & Lo & Hi & Bound).
exists lo,hi;split;[exact Lo|split;[exact Hi|lia]].
Qed.
End Qz18b2.

Module Qz18b3.
Import Base.
Import string.
Import mlstring.
Import panSem.
Import Qz1e Qz81 Qze1 Qz621 Qz31e Qz55 Qzdf3 Qzf1b Qz874 Qze6a.
Definition reached_dispatch_setter_tables {F}(start:state 64 F):Prop:=
forall en site s xs b ls rt,reached Qz1e.entry_call start dispatch_body en ->
reached dispatch_body en site s ->calls_here site(strlit "htab_set")xs ->
Qz81.entry_call s(strlit "htab_set")xs b ls rt ->
forall field h tab key,field_table_entry(set_locals ls(dec_clock s))field h tab key ->
bounded_setter_table(set_locals ls(dec_clock s))tab \/reusable_setter_table(set_locals ls(dec_clock s))tab.
End Qz18b3.

Module Qz18b4.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qzbcc Qzab2 Qz3 Qzc14 Qz1268 Qze1 Qz81 Qz3ab Qz1269 Qze3 Qz5 Qz1010.

Open Scope N_scope.
Local Opaque evaluate guest_table.
Local Abbreviation log_body:=(function_body guestFn_op_log).
Import Qz318 Qz3ad Qz319 Qz3ae Qz2db Qz5be Qz7c1 Qz31e Qz3b7.
Local Example log_floor_checks:
check_marks [] log_body=true /\writes_other_heap log_body=true /\
excludes_site mem_init_mark after_memory_init log_body=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem log_heap_floor_at_destination {F}(en s:state 64 F) floor p:
code en=guest_table ->allocated_through floor(globals en) ->
reached log_body en p s ->replay_writes_destination p=true ->
allocated_through floor(globals s).
Proof.
intros Code Alloc Site Observer;destruct log_floor_checks as(Marks & Pure & NoInit).
assert(NoReset:forall q y args,reached log_body en q y ->calls_here q(strlit "mem_init")args ->False).
{ intros q y args Visit Here;destruct permanent_sponge_checks as(Closed & _).
pose proof(excluded_reach _ _ Closed _ _ _ _ Code NoInit Visit)as Off.
destruct q;cbn[calls_here]in Here;try contradiction;destruct Here as[-> _];discriminate Off. }
exact(runtime_heap_floor log_body en floor Code NoReset replay_writes_destination
(proj2(proj2(proj2 ProofBatch0063.Qz1269.replay_heap_observers_checked))) Marks Pure Alloc p s Site Observer).
Qed.

Local Lemma log_local_output_buffer {F}(en entry caller:state 64 F)root p floor span key target:
code en=guest_table ->allocated_through floor(globals en) ->
reached log_body en root entry ->
keeps_local key root=true ->retains_allocated_buffer key span target false root=true ->
lreach root entry p caller ->target p=true ->
placed_lexical_buffer caller key span floor.
Proof.
intros Code Alloc From Keep Check Site Mark.
pose proof(path_code _ _ Code _ _ From)as EntryCode.
refine(lexical_allocated_buffer root entry key span floor target p caller EntryCode Keep Check _ Site Mark).
intros alloc state At;destruct alloc;try exact Logic.I.
intros _ Fixed;apply andb_true_iff in Fixed as(Name & _);apply bool_decide_spec in Name;subst m0.
refine(log_heap_floor_at_destination en state floor _ Code Alloc
(reached_trans _ _ _ _ _ _ From(lreach_reached _ _ _ _ At))_).
vm_compute;reflexivity.
Qed.

Definition log_record_store (p:prog 64):=match p with
|Store(Op asm.Add[Var Local k;panLang.Const off]) _=>bool_decide(k=strlit "log") && (w2n off<=?32)
|_=>false end.
Definition log_address_copy(p:prog 64):=match p with
|panLang.Call _ f [Var Local k;_;panLang.Const n]=>bool_decide(f=strlit "memcpy") &&bool_decide(k=strlit "log_address") &&(w2n n=?20)
|_=>false end.
Theorem log_record_layout {F}(en caller:state 64 F)floor p:
code en=guest_table ->allocated_through floor(globals en) ->
lreach log_body en p caller ->log_record_store p=true ->placed_lexical_buffer caller(strlit "log")40 floor.
Proof. intros C A At Hit;exact(log_local_output_buffer en en caller _ p floor 40 (strlit "log") log_record_store C A (reached_root _ _) ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) At Hit). Qed.
Theorem log_address_layout {F}(en caller:state 64 F)floor p:
code en=guest_table ->allocated_through floor(globals en) ->
lreach log_body en p caller ->log_address_copy p=true ->placed_lexical_buffer caller(strlit "log_address")24 floor.
Proof. intros C A At Hit;exact(log_local_output_buffer en en caller _ p floor 24 (strlit "log_address") log_address_copy C A (reached_root _ _) ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) At Hit). Qed.

Import Qz32a.


Import Qz1 Qz4a.
Import Parameters.
Theorem log_store_address {F}(en caller:state 64 F)floor off value dst:
code en=guest_table ->allocated_through floor(globals en) ->
lreach log_body en (Store(increment(strlit "log")off)value) caller ->w2n off<=32 ->
eval caller(increment(strlit "log")off)=Some(ValWord dst) ->floor<=w2n dst /\w2n dst+8<=scratchStart.
Proof.
intros C A At Small Address.
assert(Test:log_record_store(Store(increment(strlit "log")off)value)=true).
{ change((true && (w2n off<=?32))%bool=true);cbn;apply N.leb_le;exact Small. }
destruct(log_record_layout en caller floor _ C A At Test)as(base & Ptr & Low & High).
rewrite(increment_eval caller _ base off Ptr)in Address;injection Address as <-.
replace (w2n(base+off)%w) with (w2n base+w2n off);[change(w2n Qz4f.heap_limit)with scratchStart in High;lia|].
symmetry;rewrite <-(n2w_w2n off) at 1;rewrite frame_slot_offset by(change(w2n Qz4f.heap_limit)with 2952790016 in High;change(dimword 64)with 18446744073709551616;lia);reflexivity.
Qed.

Import extra.
Theorem log_address_copy_window {F}(en caller:state 64 F) floor src dst from len:
code en=guest_table ->allocated_through floor(globals en) ->
lreach log_body en (panLang.Call(Some(None,None))(strlit "memcpy")[Var Local(strlit "log_address");src;panLang.Const(n2w 20)]) caller ->
extra.OPT_MMAP(eval caller)[Var Local(strlit "log_address");src;panLang.Const(n2w 20)]=Some[ValWord dst;ValWord from;ValWord len] ->
floor<=w2n dst /\w2n dst+w2n len<=scratchStart.
Proof.
intros C A At Args;destruct(log_address_layout en caller floor _ C A At eq_refl)as(base & Ptr & Low & High).
cbn[extra.OPT_MMAP eval]in Args;unfold has_word in Ptr;rewrite Ptr in Args;destruct(eval caller src);[|discriminate];injection Args as <- _ <-.
change(w2n(n2w 20:word 64))with 20;change(w2n Qz4f.heap_limit)with scratchStart in High;lia.
Qed.
End Qz18b4.

Module Qz18b5.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qzbcc Qzab2 Qz3 Qzc14 Qz1268 Qze1 Qz81 Qz3ab Qz1269 Qze3 Qz5 Qz1010.

Open Scope N_scope.
Local Opaque evaluate guest_table.
Local Abbreviation emitter_body:=(function_body guestFn_emit_transfer_log).
Import Qz318 Qz3ad Qz319 Qz3ae Qz2db Qz5be Qz7c1 Qz31e Qz3b7.
Local Example emitter_floor_checks:
check_marks [] emitter_body=true /\writes_other_heap emitter_body=true /\
excludes_site mem_init_mark after_memory_init emitter_body=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem emitter_heap_floor_at_destination {F}(en s:state 64 F) floor p:
code en=guest_table ->allocated_through floor(globals en) ->
reached emitter_body en p s ->replay_writes_destination p=true ->
allocated_through floor(globals s).
Proof.
intros Code Alloc Site Observer;destruct emitter_floor_checks as(Marks & Pure & NoInit).
assert(NoReset:forall q y args,reached emitter_body en q y ->calls_here q(strlit "mem_init")args ->False).
{ intros q y args Visit Here;destruct permanent_sponge_checks as(Closed & _).
pose proof(excluded_reach _ _ Closed _ _ _ _ Code NoInit Visit)as Off.
destruct q;cbn[calls_here]in Here;try contradiction;destruct Here as[-> _];discriminate Off. }
exact(runtime_heap_floor emitter_body en floor Code NoReset replay_writes_destination
(proj2(proj2(proj2 ProofBatch0063.Qz1269.replay_heap_observers_checked))) Marks Pure Alloc p s Site Observer).
Qed.

Local Lemma emitter_buffer_at {F}(en entry caller:state 64 F)root p floor span key target:
code en=guest_table ->allocated_through floor(globals en) ->
reached emitter_body en root entry ->
keeps_local key root=true ->retains_allocated_buffer key span target false root=true ->
lreach root entry p caller ->target p=true ->
placed_lexical_buffer caller key span floor.
Proof.
intros Code Alloc From Keep Check Site Mark.
pose proof(path_code _ _ Code _ _ From)as EntryCode.
refine(lexical_allocated_buffer root entry key span floor target p caller EntryCode Keep Check _ Site Mark).
intros alloc state At;destruct alloc;try exact Logic.I.
intros _ Fixed;apply andb_true_iff in Fixed as(Name & _);apply bool_decide_spec in Name;subst m0.
refine(emitter_heap_floor_at_destination en state floor _ Code Alloc
(reached_trans _ _ _ _ _ _ From(lreach_reached _ _ _ _ At))_).
vm_compute;reflexivity.
Qed.

Import Qz18b4.
Definition emitter_topics_write(p:prog 64):=match p with
|panLang.Call _ f _|DecCall _ _ f _ _=>bool_decide(f=strlit "memcpy") || bool_decide(f=strlit "memzero")
|_=>false end.
Definition emitter_data_write(p:prog 64):=match p with
|panLang.Call _ f _|DecCall _ _ f _ _=>bool_decide(f=strlit "u256_to_be32")
|_=>false end.

Theorem emitter_write_buffers {F}(en caller:state 64 F)floor p:
code en=guest_table ->allocated_through floor(globals en) ->lreach emitter_body en p caller ->
(log_record_store p=true ->placed_lexical_buffer caller(strlit "log")40 floor) /\
(emitter_topics_write p=true ->placed_lexical_buffer caller(strlit "topics")96 floor) /\
(emitter_data_write p=true ->placed_lexical_buffer caller(strlit "data")32 floor).
Proof.
intros C A At;repeat split;intros Hit.
- exact(emitter_buffer_at en en caller _ p floor 40 (strlit "log") log_record_store C A(reached_root _ _) ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) At Hit).
- exact(emitter_buffer_at en en caller _ p floor 96 (strlit "topics") emitter_topics_write C A(reached_root _ _) ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) At Hit).
- exact(emitter_buffer_at en en caller _ p floor 32 (strlit "data") emitter_data_write C A(reached_root _ _) ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) At Hit).
Qed.

Definition emitter_publishes(k:varname)(p:prog 64):=match p with
|Store _ (Var Local name)=>bool_decide(name=k)|_=>false end.
Lemma emitter_published_buffers {F}(en caller:state 64 F)floor p:
code en=guest_table ->allocated_through floor(globals en) ->lreach emitter_body en p caller ->
(emitter_publishes(strlit "topics")p=true ->placed_lexical_buffer caller(strlit "topics")96 floor) /\
(emitter_publishes(strlit "data")p=true ->placed_lexical_buffer caller(strlit "data")32 floor).
Proof.
intros C A At;split;intros Hit.
- exact(emitter_buffer_at en en caller _ p floor 96 (strlit "topics") (emitter_publishes(strlit "topics")) C A(reached_root _ _) ltac:(vm_compute;reflexivity) ltac:(change(retains_allocated_buffer (strlit "topics") 96 (emitter_publishes(strlit "topics")) false emitter_body=true);vm_compute;reflexivity) At Hit).
- exact(emitter_buffer_at en en caller _ p floor 32 (strlit "data") (emitter_publishes(strlit "data")) C A(reached_root _ _) ltac:(vm_compute;reflexivity) ltac:(change(retains_allocated_buffer (strlit "data") 32 (emitter_publishes(strlit "data")) false emitter_body=true);vm_compute;reflexivity) At Hit).
Qed.
End Qz18b5.

Module Qz18b6.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz144d Qzc5b Qzcb8 Qz144c Qze0 Qzfc Qz2e9 Qz55 Qz1010 Qz1011 Qz101e Qz31e Qz81.
Open Scope N_scope.
Import Qz32a.
Local Lemma selected_lexical_site {F} root(start s:state 64 F) q select:
lreach root start q s ->select q=true ->List.In q(collect_sites select root).
Proof.
intros At Mark.
assert(Found:forall p,List.In p(collect_sites select q) ->List.In p(collect_sites select root)).
{ clear Mark;induction At as[|a x b y Prefix IH Edge];[auto|].
intros p InSite;apply IH;destruct Edge;try exact InSite;cbn[collect_sites];try solve[apply in_or_app;right;assumption].
all:try solve[apply in_or_app;right;apply in_or_app;auto].
all:destruct(negb _)in InSite;apply in_or_app;right;apply in_or_app;auto. }
apply Found;destruct q;cbn[collect_sites];apply in_or_app;left;rewrite Mark;left;reflexivity.
Qed.
Fixpoint binding_before_sites(mark select:prog 64->bool)(p:prog 64):option(prog 64):=
if mark p then Some p else if select p then None else match p with
|Dec _ _ _ q|DecCall _ _ _ _ q=>binding_before_sites mark select q
|Seq a b=>match collect_sites select a with []=>binding_before_sites mark select b|_=>None end
|_=>None end.
Theorem binding_before_sites_sound {F} mark select p q(s u:state 64 F)site:
binding_before_sites mark select p=Some q ->lreach p s site u ->select site=true ->
exists mid,caller_path mark q mid p s /\lreach q mid site u.
Proof.
revert s;induction p;intros entry Check Path Here;cbn[binding_before_sites]in Check;
lazymatch type of Check with context[if mark ?cmd then _ else _]=>destruct(mark cmd)eqn:On in Check end;
try solve[injection Check as <-;exists entry;split;[apply at_mark;exact On|exact Path]];
lazymatch type of Check with context[if select ?cmd then _ else _]=>destruct(select cmd)eqn:Off in Check end;try discriminate Check.
- destruct(lreach_first _ _ _ _ Path)as[(-> & _)|(q0 & t & Edge & Way)];[congruence|].
inversion Edge;subst;destruct(IHp _ Check Way Here)as(mid & Cut & Tail);exists mid;split;[eapply after_dec;first[eassumption|reflexivity]|exact Tail].
- destruct(collect_sites select p1)eqn:NoneLeft in Check;[|discriminate].
destruct(lreach_seq _ _ _ _ _ Path)as[(-> & _)|[Left|(v & Run & Rest)]];[congruence| |].
+ pose proof(selected_lexical_site _ _ _ _ _ Left Here)as Member;rewrite NoneLeft in Member;contradiction.
+ destruct(IHp2 _ Check Rest Here)as(mid & Cut & Tail);exists mid;split;[eapply after_seq;eassumption|exact Tail].
- destruct(lreach_first _ _ _ _ Path)as[(-> & _)|(q0 & t & Edge & Way)];[congruence|].
inversion Edge;subst;destruct(IHp _ Check Way Here)as(mid & Cut & Tail);exists mid;split;[eapply after_bind;first[eassumption|reflexivity]|exact Tail].
Qed.
End Qz18b6.

Module Qz18b7.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qzbcc Qzab2 Qz3 Qzc14 Qz1268 Qze1 Qz81 Qz3ab Qz1269 Qze3 Qz5 Qz1010.

Open Scope N_scope.
Local Opaque evaluate guest_table.
Local Abbreviation emitter_body:=(function_body guestFn_emit_transfer_log).
Import Qz318 Qz3ad Qz319 Qz3ae Qz2db Qz5be Qz7c1 Qz31e Qz3b7.
Import Qz18b5 Qz18b4 Qz18b6 Qz32a Qz123d Qz9d Qze8d Qzfd Qz17b Qz4a Qz1 Qz67 Qz1018 Qz4f.
Import finite_map.
Import lemmas.
Import Qz61a Qz50 Qz3de Qz60c Qz477.
Local Definition put off value:prog 64:=Store(increment(strlit "log")(n2w off))value.
Local Example record_stores:collect_sites log_record_store emitter_body=
[put 0(Var Global(strlit "vm_system_address"));put 8(Var Local(strlit "topics"));put 16(Const(n2w 3));put 24(Var Local(strlit "data"));put 32(Const(n2w 32))].
Proof. reflexivity. Qed.

Theorem emitter_store_frame {F}(en x t:state 64 F) floor q r a:
code en=guest_table ->global_word en(strlit "vm_system_address") ->allocated_through floor(globals en) ->
lreach emitter_body en q x ->log_record_store q=true ->evaluate(q,x)=(r,t) ->launch_flow r ->
w2n a+8<=floor ->memory t a=memory x a.
Proof.
intros C Sys Floor Site Mark Run Flow Low.
destruct(proj1(emitter_write_buffers en x floor q C Floor Site)Mark)as(base & Log & Bound & High).
assert(Put:forall off val w,off<=32 ->eval x val=Some(ValWord w) ->q=put off val ->memory t a=memory x a).
{ intros off val w Lim Value ->;unfold put in Run.
pose proof(normal_store_flow _ _ _ _ _ Run Flow)as Normal;subst r.
apply(proj2(proj2(stored_word x t _ _ _ w(increment_eval _ _ base(n2w off)Log)Value Run))).
intro Bad;apply(f_equal w2n)in Bad;rewrite frame_slot_offset in Bad by(change(w2n heap_limit)with 2952790016 in High;change(dimword 64)with 18446744073709551616;lia);lia. }
pose proof(emitter_published_buffers en x floor q C Floor Site)as(Topics & Data).
destruct(reached_global_word _ _ _ _ _ (lreach_reached _ _ _ _ Site)Sys)as(address & Addr).
pose proof(Qz18b6.selected_lexical_site _ _ _ _ _ Site Mark)as Places;rewrite record_stores in Places.
destruct Places as[<-|[<-|[<-|[<-|[<-|[]]]]]].
- exact(Put 0 (Var Global(strlit "vm_system_address")) address ltac:(lia) Addr eq_refl).
- destruct(Topics eq_refl)as(w & V & _);exact(Put 8 (Var Local(strlit "topics")) w ltac:(lia) V eq_refl).
- exact(Put 16 (Const(n2w 3)) (n2w 3) ltac:(lia) eq_refl eq_refl).
- destruct(Data eq_refl)as(w & V & _);exact(Put 24 (Var Local(strlit "data")) w ltac:(lia) V eq_refl).
- exact(Put 32 (Const(n2w 32)) (n2w 32) ltac:(lia) eq_refl eq_refl).
Qed.
End Qz18b7.

Module Qz18b8.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qzbcc Qzab2 Qz3 Qzc14 Qz1268 Qze1 Qz81 Qz3ab Qz1269 Qze3 Qz5 Qz1010.

Open Scope N_scope.
Local Opaque evaluate guest_table.
Local Abbreviation emitter_body:=(function_body guestFn_emit_transfer_log).
Import Qz318 Qz3ad Qz319 Qz3ae Qz2db Qz5be Qz7c1 Qz31e Qz3b7.
Import Qz18b5 Qz18b4 Qz18b6 Qz32a Qz123d Qz9d Qze8d Qzfd Qz17b Qz4a Qz1 Qz67 Qz1018 Qz4f.
Import finite_map.
Import lemmas.
Local Definition target_off(off:N):exp 64:=if off=?0 then Var Local(strlit "topics")else increment(strlit "topics")(n2w off).
Local Definition copy_at off src len:prog 64:=panLang.Call(Some(None,None))(strlit "memcpy")[target_off off;src;Const(n2w len)].
Local Definition zero_at off len:prog 64:=panLang.Call(Some(None,None))(strlit "memzero")[target_off off;Const(n2w len)].
Local Example topic_calls:
collect_sites emitter_topics_write emitter_body=[copy_at 0 (Var Global(strlit "transfer_topic"))32;zero_at 32 12;copy_at 44 (Var Local(strlit "sender"))20;zero_at 64 12;copy_at 76 (Var Local(strlit "recipient"))20].
Proof. reflexivity. Qed.

Local Lemma topic_address {F}(s:state 64 F)base off:
has_word s(strlit "topics")base ->eval s(target_off off)=Some(ValWord(base+n2w off)%w).
Proof. intros Ptr;unfold target_off;destruct(N.eqb_spec off 0)as[->|Diff];[rewrite(proj1 WORD_ADD_0);exact Ptr|exact(increment_eval _ _ _ _ Ptr)]. Qed.

Local Example topic_decls:
FLOOKUP guest_table(strlit "memcpy")=Some([(strlit "dst",One);(strlit "src",One);(strlit "n",One)],(function_body guestFn_memcpy,One)) /\
FLOOKUP guest_table(strlit "memzero")=Some([(strlit "dst",One);(strlit "n",One)],(function_body guestFn_memzero,One)).
Proof. vm_compute;split;reflexivity. Qed.

Local Lemma topic_copy_frame {F}(x z:state 64 F)src off size body ls rt v a base:
code x=guest_table ->has_word x(strlit "topics")base ->w2n a+8<=w2n base ->w2n base+96<=w2n heap_limit ->off+size<=96 ->
entry_call x(strlit "memcpy")[target_off off;src;Const(n2w size)]body ls rt ->evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->memory z a=memory x a.
Proof.
intros C Ptr Low High Fit Enter Run.
destruct(checked_scalar_call_argument x _ _ _ _ _ _ _ _ 0%nat _ _ C Enter (proj1 topic_decls)eq_refl eq_refl)as(dst & -> & Addr & D).
destruct(checked_scalar_call_argument x _ _ _ _ _ _ _ _ 2%nat _ _ C Enter (proj1 topic_decls)eq_refl eq_refl)as(n & _ & Len & Nw).
rewrite(topic_address x base off Ptr)in Addr;injection Addr as <-.
change(Some(ValWord(n2w size))=Some(ValWord n))in Len;injection Len as <-.
change(w2n heap_limit)with 2952790016 in High.
assert(Off:w2n(base+n2w off)%w=w2n base+off)by(apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
apply(copied_range _ z _ size v D Nw ltac:(change(dimword 64)with 18446744073709551616;lia) ltac:(change(dimword 64)with 18446744073709551616;lia) Run);left;lia.
Qed.
Local Lemma topic_zero_frame {F}(x z:state 64 F)off size body ls rt v a base:
code x=guest_table ->has_word x(strlit "topics")base ->w2n a+8<=w2n base ->w2n base+96<=w2n heap_limit ->off+size<=96 ->
entry_call x(strlit "memzero")[target_off off;Const(n2w size)]body ls rt ->evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->memory z a=memory x a.
Proof.
intros C Ptr Low High Fit Enter Run.
destruct(checked_scalar_call_argument x _ _ _ _ _ _ _ _ 0%nat _ _ C Enter (proj2 topic_decls)eq_refl eq_refl)as(dst & -> & Addr & D).
destruct(checked_scalar_call_argument x _ _ _ _ _ _ _ _ 1%nat _ _ C Enter (proj2 topic_decls)eq_refl eq_refl)as(n & _ & Len & Nw).
rewrite(topic_address x base off Ptr)in Addr;injection Addr as <-.
change(Some(ValWord(n2w size))=Some(ValWord n))in Len;injection Len as <-.
change(w2n heap_limit)with 2952790016 in High.
assert(Off:w2n(base+n2w off)%w=w2n base+off)by(apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
set(en:=set_locals ls(dec_clock x))in *.
assert(Below:w2n a+8<=w2n(base+n2w off)%w)by lia.
pose proof(memzero_separate_range en (base+n2w off)%w size a D Nw ltac:(change(dimword 64)with 18446744073709551616;lia) ltac:(change(dimword 64)with 18446744073709551616;lia) (or_introl Below))as Sep.
exact(run_memory_cell(function_body guestFn_memzero)en a C Sep(_,en)(reached_root _ _)eq_refl _ _ Run).
Qed.
Theorem emitter_topic_frame {F}(en x z:state 64 F) floor q f args body ls rt v a:
code en=guest_table ->allocated_through floor(globals en) ->lreach emitter_body en q x ->emitter_topics_write q=true ->
calls_here q f args ->entry_call x f args body ls rt ->evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->
w2n a+8<=floor ->memory z a=memory x a.
Proof.
intros C Floor Site Mark Here Enter Run Low.
destruct(proj1(proj2(emitter_write_buffers en x floor q C Floor Site))Mark)as(base & Ptr & Bound & High).
pose proof(lreach_code _ _ _ _ C Site)as Cx.
pose proof(Qz18b6.selected_lexical_site _ _ _ _ _ Site Mark)as Places;rewrite topic_calls in Places.
destruct Places as[<-|[<-|[<-|[<-|[<-|[]]]]]];destruct Here as[Fname Arg];subst f args.
all:first[refine(topic_copy_frame x z _ _ _ body ls rt v a base Cx Ptr ltac:(lia) High _ Enter Run);lia|
refine(topic_zero_frame x z _ _ body ls rt v a base Cx Ptr ltac:(lia) High _ Enter Run);lia].
Qed.
End Qz18b8.

Module Qz18b9.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz3 Qz76 Qz334 Qz3ab Qz335.
Import Qz4f Qz64c Qz2b2 Qz159 Qz18 Qzc Qz10 Qz18d Qz8c Qz81.
Import alignment.
Import finite_map.
Open Scope N_scope.
Import Qz8b6 ProtectedGlobal Qz2b5 Qz17a Qz15bf Qzf0d Qzddd Qz710 Qz172e Qz4a Qzd4 Qz2ac.
Import Parameters.
Local Abbreviation emitter:=(function_body guestFn_emit_transfer_log).
Local Abbreviation append:=(function_body guestFn_log_append).
Local Definition helpers:=map strlit ["memcpy";"memzero";"bswap64";"st_be32";"st_be64";"u256_to_be32";"u256_is_zero";"lst_push";"log_append"].
Local Definition table:=fold_left add_arena_routine helpers allocator_only.
Local Definition registration_names:=map strlit ["bs";"ts";"bal_accounts";"bal_idx_accts"].
Local Example log_effects:forallb(fun p=>arena_check table p &&forallb(fun k=>call_global_check k(preserves_key k 8)p)registration_names)[emitter;append]=true.
Proof. vm_compute;reflexivity. Qed.

Theorem transfer_log_heap_frame {F}(s t:state 64 F)b hp ret:
List.In b [emitter;append] ->mapped s ->heap_ptr_at s hp ->aligned 3 hp ->w2n hp<=w2n heap_limit ->
evaluate(b,s)=(Some(panSem.Return ret),t) ->
(forall a,w2n a+8<=w2n hp ->memory t a=memory s a) ->
exists top,table_heap_frame s t hp top /\
FLOOKUP(globals t)(strlit "bal_accounts")=FLOOKUP(globals s)(strlit "bal_accounts") /\
FLOOKUP(globals t)(strlit "bal_idx_accts")=FLOOKUP(globals s)(strlit "bal_idx_accts").
Proof.
intros In M Ptr Al Limit E Words;pose proof log_effects as Tests;apply forallb_forall with(x:=b)in Tests;[|exact In].
apply andb_true_iff in Tests as(Arena & Keys).
assert(Frontier:@credit_effect(allocated_through(w2n hp))F b).
{ refine(credit_check_sound _ (unrelated_heap_floor(w2n hp)) _ _ _ Arena).
exact(fold_property add_arena_routine (@credit_env(allocated_through(w2n hp))F)
(@extend_credit_env (allocated_through(w2n hp))(unrelated_heap_floor(w2n hp))F) helpers allocator_only (allocator_heap_floor(w2n hp))). }
assert(Alignment:@credit_effect aligned_heap_global F b).
{ refine(credit_check_sound _ unrelated_heap_alignment _ _ _ Arena).
exact(fold_property add_arena_routine (@credit_env aligned_heap_global F)
(@extend_credit_env aligned_heap_global unrelated_heap_alignment F) helpers allocator_only allocator_aligned_heap). }
destruct(Frontier s t _ M (ex_intro _ hp(conj Ptr(conj (N.le_refl _) Limit))) E Logic.I)as(top & End & Span).
destruct(Alignment s t _ M (ex_intro _ hp(conj Ptr Al)) E Logic.I)as(w & W & Alw);rewrite End in W;injection W as <-.
assert(Names:forall k,List.In k registration_names ->FLOOKUP(globals t)k=FLOOKUP(globals s)k).
{ intros k K;exact(full_globals_sound k _ (preserves_key_sound k 8) _ (proj1(forallb_forall _ _) Keys k K) s t _ (proj1 M) E). }
destruct(evaluate_invariants _ _ _ _ E)as(D & _ & B & _);exists top;split;[constructor|split];try assumption;apply Names;cbn;tauto.
Qed.

Import Qzde Qz1 Qze1.
Import lemmas.
End Qz18b9.

Module Qz18ba.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qzbcc Qzab2 Qz3 Qzc14 Qz1268 Qze1 Qz81 Qz3ab Qz1269 Qze3 Qz5 Qz1010.

Open Scope N_scope.
Local Opaque evaluate guest_table.
Local Abbreviation emitter_body:=(function_body guestFn_emit_transfer_log).
Import Qz318 Qz3ad Qz319 Qz3ae Qz2db Qz5be Qz7c1 Qz31e Qz3b7.
Import Qz18b5 Qz18b4 Qz18b6 Qz32a Qz123d Qz9d Qze8d Qzfd Qz17b Qz4a Qz1 Qz67 Qz1018 Qz4f.
Import finite_map.
Import lemmas.
Import Qz61a Qz50 Qz3de Qz60c Qz477.
Import Qz18b7 Qz18b8 Qz18b9 Qz6a1 Qz15bf Qzf0d Qzddd Qz159 Qz1715 Qz1483 Qze89 Qz123e Qzd4 Qz172e Qz710 Qz82 Qz55 Qz54 Qz18.
Import Parameters.
Local Abbreviation append:=(function_body guestFn_log_append).
Local Definition names:=map strlit["u256_is_zero";"alloc";"memcpy";"memzero";"u256_to_be32";"log_append"].
Local Definition allows f:=existsb(fun k=>bool_decide(k=f))names.
Local Definition leaf q:=neutral_statement q ||log_record_store q.
Local Example log_checked:invariant_check leaf allows emitter_body=true /\forallb evm_quiet_fn names=true.
Proof. vm_compute;split;reflexivity. Qed.
Local Example encode_decl:FLOOKUP guest_table(strlit "u256_to_be32")=Some([(strlit "a",Comb[One;One;One;One]);(strlit "out",One)],(function_body guestFn_u256_to_be32,One)).
Proof. vm_compute;reflexivity. Qed.
Local Example data_site:collect_sites emitter_data_write emitter_body=[Call(Some(None,None))(strlit "u256_to_be32")[Var Local(strlit "amount");Var Local(strlit "data")]].
Proof. reflexivity. Qed.
Definition first_append_layout {F}(en:state 64 F):=forall q x args b ls rt,
lreach emitter_body en q x ->calls_here q(strlit "log_append")args ->entry_call x(strlit "log_append")args b ls rt ->
let call:=set_locals ls(dec_clock x)in exists ev log l data,b=append /\has_word call(strlit "e")ev /\has_word call(strlit "log")log /\
gas_cell call ev 88=Word l /\gas_cell call l 0=Word data /\gas_cell call l 8=Word(n2w 0) /\gas_cell call l 16=Word(n2w 4) /\
scratchStart<=w2n data /\w2n data+32<=w2n l /\w2n l+24<=w2n ev.

Theorem transfer_log_older_words {F}(en t:state 64 F) hp ret:
mapped en ->global_word en(strlit "vm_system_address") ->heap_ptr_at en hp ->w2n hp<=w2n heap_limit ->
first_append_layout en ->evaluate(emitter_body,en)=(Some(panSem.Return ret),t) ->
forall a,w2n a+8<=w2n hp ->memory t a=memory en a.
Proof.
intros M Sys H Max Layout Run a Low.
assert(Floor:allocated_through(w2n hp)(globals en))by(exists hp;split;[exact H|lia]).
set(P:=fun x:state 64 F=>memory x a=memory en a).
assert(Same:forall x y,memory_globals y=memory_globals x ->P x ->P y).
{ intros x y D Prev;unfold P in *;now rewrite(f_equal fst D:memory y=memory x). }
refine(lexical_phrase_check emitter_body en P Same leaf allows _ _ emitter_body (proj1 log_checked) en _ t (lr0 _ _) eq_refl Run Logic.I).
- intros q L;apply orb_true_iff in L as[Pure|Put].
+ exact(ProofBatch0068.Qz1483.neutral_statement_sound emitter_body en P Same (proj1 M) q Pure).
+ intros x r y At Prior Ex Flow;unfold P in *;rewrite(emitter_store_frame en x y(w2n hp)q r a(proj1 M) Sys Floor At Put Ex Flow Low);exact Prior.
- intros q f args Good Here x b ls rt r y At Prior Enter Ex Flow.
apply existsb_exists in Good as(k & K & Eq);apply bool_decide_spec in Eq;subst k.
pose proof(lreach_code _ _ _ _ (proj1 M)At)as C.
destruct(quiet_call_finishes_as_return x y f args b ls rt r C(proj1(forallb_forall _ _)(proj2 log_checked)f K)Enter Ex Flow)as(value & ->).
unfold P in *;transitivity(memory x a);[|exact Prior].
destruct K as[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]].
+ destruct Enter as(vs & _ & L & _);rewrite C in L.
exact(f_equal(fun z=>fst z a)(@arithmetic_functions_sound F 2 (strlit "u256_is_zero")eq_refl vs b ls rt L(set_locals ls(dec_clock x)) y _ C Ex)).
+ destruct Enter as(vs & _ & L & _);rewrite C in L;exact(f_equal(fun m=>m a)(allocating_call_memory vs b ls rt (dec_clock x)y value L C Ex)).
+ refine(emitter_topic_frame en x y(w2n hp) q _ args b ls rt value a(proj1 M) Floor At _ Here Enter Ex Low).
destruct q;cbn[calls_here]in Here;try contradiction;destruct Here as[-> _];reflexivity.
+ refine(emitter_topic_frame en x y(w2n hp) q _ args b ls rt value a(proj1 M) Floor At _ Here Enter Ex Low).
destruct q;cbn[calls_here]in Here;try contradiction;destruct Here as[-> _];reflexivity.
+ assert(Mark:emitter_data_write q=true)by(destruct q;cbn[calls_here]in Here;try contradiction;destruct Here as[-> _];reflexivity).
destruct(proj2(proj2(emitter_write_buffers en x(w2n hp)q(proj1 M) Floor At))Mark)as(data & D & B & High).
pose proof(Qz18b6.selected_lexical_site _ _ _ _ _ At Mark)as Places;rewrite data_site in Places;destruct Places as[<-|[]].
destruct Here as(_ & Args);subst args.
destruct(checked_scalar_call_argument x _ _ _ _ _ _ _ _ 1%nat _ _ C Enter encode_decl eq_refl eq_refl)as(out & -> & Ep & Out).
change(has_word x(strlit "data")out)in Ep;unfold has_word in Ep,D;rewrite D in Ep;injection Ep as <-.
apply(proj2(u256_writes (set_locals ls(dec_clock x)) y data value C Out ltac:(pose proof(w2n_lt heap_limit);lia) Ex));left;lia.
+ destruct(Layout q x args b ls rt At Here Enter)as(ev & log & l & data & -> & Ev & Lg & L & D & N & Cap & Above & Gap & Span).
apply(append_with_spare_slot (set_locals ls(dec_clock x)) y ev log l data (n2w 0)(n2w 4)value C Ev Lg L D N Cap ltac:(vm_compute;reflexivity) Ex a).
* intro Bad;apply(f_equal w2n)in Bad;rewrite frame_slot_offset in Bad by(pose proof(w2n_lt ev);lia);change(w2n heap_limit)with scratchStart in Max;lia.
* rewrite word_mul_n2w,(proj1 WORD_ADD_0);intro Bad;subst a;change(w2n heap_limit)with scratchStart in Max;lia.
Qed.

Import Qz15be Qz15bf.
Theorem registered_transfer_log {F}(en t:state 64 F)bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes (watch:word64->Prop) ret:
let reg:=fun s=>registered_heap s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes in
mapped en ->reg en ->owns packet bytes ->w2n msg+176<=w2n packet ->
(forall a,watch a ->w2n a+8<=w2n packet) ->global_word en(strlit "vm_system_address") ->
first_append_layout en ->evaluate(emitter_body,en)=(Some(panSem.Return ret),t) ->
reg t /\forall a,watch a ->memory t a=memory en a.
Proof.
intros reg M Init Owned Room Before Sys Layout Run.
pose proof(proj1 Init)as(h & os & fs & warm & Ptr & Al & Max & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Fits).
pose proof(transfer_log_older_words en t h ret M Sys Ptr Max Layout Run)as Words.
destruct(transfer_log_heap_frame en t emitter_body h ret (or_introl eq_refl) M Ptr Al Max Run Words)as(top & Frame & Names & Ix).
split;[exact(registered_table_heap_frame en t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h top M Init Owned Room Frame Names Ix)|].
intros a A;apply Words;pose proof(Before a A);pose proof(Fits _ _ Owned);lia.
Qed.
End Qz18ba.

Module Qz18bb.
Import Base.
Import words.
Import mlstring.
Import panLang.
Import panSem.
Import Qze0 Qz81 Qz1010 Qz5 Qz3.

Open Scope N_scope.

Section LinearPrefix.
Variables (mark atom:prog 64->bool) (binding:funname->bool).

Fixpoint lexical_spine_frame_check (p:prog 64):bool:=
if mark p then true else
match p with
| Seq a b=>atom a &&lexical_spine_frame_check b
| Dec _ _ _ b=>lexical_spine_frame_check b
| DecCall _ _ f _ b=>binding f &&lexical_spine_frame_check b
|_=>false
end.

Context {F:Type}(root:prog 64)(start:state 64 F)(cell:word 64).
Hypothesis atoms:forall p s t,
lreach root start p s ->atom p=true ->
evaluate(p,s)=(None,t) ->memory t cell=memory s cell.
Hypothesis calls:forall k sh f args tail s b ls rt value mid,
lreach root start(DecCall k sh f args tail)s ->binding f=true ->
Qz81.entry_call s f args b ls rt ->
evaluate(b,set_locals ls(dec_clock s))=(Some(panSem.Return value),mid) ->
memory mid cell=memory s cell.

Theorem lexical_spine_keeps_cell p (s finish:state 64 F) target:
lexical_spine_frame_check p=true ->lreach root start p s ->
caller_path mark target finish p s ->memory finish cell=memory s cell.
Proof.
intros Check Visit Path;induction Path as[
|key sh e body st val Unmarked Eval Shape Tail IH
|left right st mid Unmarked Eval Tail IH
|key sh f args body st pc ls rt val mid Unmarked Entry Eval Shape Ret Tail IH].
- reflexivity.
- cbn[lexical_spine_frame_check]in Check;rewrite Unmarked in Check.
assert(At:lreach root start body(set_var key val st)).
{ exact(lrs _ _ _ _ _ _ Visit(l_dec _ _ _ _ _ _ Eval Shape)). }
exact(IH Check At).
- cbn[lexical_spine_frame_check]in Check;rewrite Unmarked in Check.
apply andb_true_iff in Check as(Left & Right).
pose proof(atoms left st mid(lrs _ _ _ _ _ _ Visit(l_seql _ _ _))Left Eval)as Before.
exact(eq_trans(IH Right(lrs _ _ _ _ _ _ Visit(l_seqr _ _ _ _ Eval)))Before).
- cbn[lexical_spine_frame_check]in Check;rewrite Unmarked in Check.
apply andb_true_iff in Check as(Call & Rest).
pose proof(calls key sh f args body st pc ls rt val mid Visit Call Entry Eval)as Before.
exact(eq_trans(IH Rest(lrs _ _ _ _ _ _ Visit(l_cont _ _ _ _ _ _ _ _ _ _ _ Entry Eval Shape Ret)))Before).
Qed.
End LinearPrefix.
End Qz18bb.

Module Qz18bc.
Import Base.
Import words.
Import finite_map.
Import list.
Import string.
Import mlstring.

Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qze3 Qz12a7 Qzbfc Qz679 Qzdd1 Qz12b Qzdb Qz8f Qz1c Qz82 Qz55 Qz56 Qz48 Qz4d Qz51 Qz173 Qz54 Qz81 Qz31e Qze1 Qz5 Qz3 Qz1 Qz1e Qzc14.

Open Scope N_scope.
Local Opaque evaluate.

Local Definition move_ether_body:=function_body guestFn_move_ether.
Local Definition balance_arguments key:list(exp 64):=
[panLang.Load quad_shape(Op asm.Add[Var Local key;Const(n2w 8)]);Var Local(strlit "amount")].
Local Definition load_account key addr tail:prog 64:=
DecCall key One(strlit "get_account")[Var Local addr]tail.
Local Definition commit_at key addr:prog 64:=
panLang.Call(Some(None,None))(strlit "modify_state_commit")[Var Local addr;Var Local key].
Local Definition move_return:prog 64:=panLang.Return(Const(n2w 0)).
Local Definition recipient_add:prog 64:=
panLang.Call(Some(Some(Local,strlit "nb"),None))(strlit "u256_add")(balance_arguments(strlit "r")).
Local Definition recipient_body:prog 64:=
load_account (strlit "r")(strlit "recipient")
(Seq(copy_local_account(strlit "r"))(Seq recipient_add
(Seq(copied_balance_store_at(strlit "r"))(Seq(commit_at(strlit "r")(strlit "recipient"))move_return)))).
Local Definition sender_sub:prog 64:=
DecCall(strlit "nb")quad_shape(strlit "u256_sub")(balance_arguments(strlit "s"))
(Seq(copied_balance_store_at(strlit "s"))(Seq(commit_at(strlit "s")(strlit "sender"))recipient_body)).
Local Definition checked_balance_test:prog 64:=
If(Cmp asm.NotEqual(Var Local(strlit "lt"))(Const(n2w 0)))
(Raise(strlit "StateErr")(Const(n2w 4)))panLang.Skip.
Local Definition sender_test:prog 64:=
DecCall(strlit "lt")One(strlit "u256_lt")(balance_arguments(strlit "s"))
(Seq checked_balance_test(Seq(copy_local_account(strlit "s"))sender_sub)).

Local Example move_ether_shape:
move_ether_body=load_account (strlit "s")(strlit "sender")sender_test.
Proof. reflexivity. Qed.

Local Example get_account_decl:
FLOOKUP guest_table(strlit "get_account")=
Some([(strlit "addr",One)],(function_body guestFn_get_account,One)).
Proof. vm_compute;reflexivity. Qed.
Local Example commit_decl:
FLOOKUP guest_table(strlit "modify_state_commit")=
Some([(strlit "addr",One);(strlit "a",One)],(function_body guestFn_modify_state_commit,One)).
Proof. vm_compute;reflexivity. Qed.
Local Example add_decl:
FLOOKUP guest_table(strlit "u256_add")=
Some([(strlit "a",quad_shape);(strlit "b",quad_shape)],(function_body guestFn_u256_add,quad_shape)).
Proof. vm_compute;reflexivity. Qed.
Local Example move_decl:
FLOOKUP guest_table(strlit "move_ether")=
Some([(strlit "sender",One);(strlit "recipient",One);(strlit "amount",quad_shape)],(move_ether_body,One)).
Proof. vm_compute;reflexivity. Qed.

Local Opaque guest_table move_ether_body.

Definition returning_transfer_cells_from {F} root(start:state 64 F)a:Prop:=
forall body s t value,
(body=function_body guestFn_get_account \/body=function_body guestFn_modify_state_commit) ->
reached root start body s ->
evaluate(body,s)=(Some(panSem.Return value),t) ->
memory t a=memory s a.




Local Lemma loaded_account_keeps_cell {F} root(start s t:state 64 F)key addr tail ret a:
code s=guest_table ->returning_transfer_cells_from root start a ->
reached root start(load_account key addr tail)s ->
evaluate(load_account key addr tail,s)=(Some(panSem.Return ret),t) ->
exists en last:state 64 F,reached root start tail en /\
evaluate(tail,en)=(Some(panSem.Return ret),last) /\memory en a=memory s a /\
memory t a=memory last a.
Proof.
intros Code Summary At Run.
destruct(binding_returns_with_clock _ _ _ _ _ _ _ _ _ _ At Run)
as(vs & body & ls & rt & value & mid & last & Args & Lookup & Read & Get & Post & Tail & Frame & _).
pose proof(mapped_body s _ _ _ _ _ _ _ _ Code get_account_decl Lookup)as ->.
lazymatch type of Tail with evaluate(_,?u)=_=>exists u,last end.
split;[exact Post|split;[exact Tail|split;[|exact(f_equal(fun x=>memory x a)Frame)]]].
exact(Summary _ _ mid value(or_introl eq_refl)Read Get).
Qed.

Local Lemma commit_account_keeps_cell {F} root(start s t:state 64 F)key addr a:
code s=guest_table ->returning_transfer_cells_from root start a ->
reached root start(commit_at key addr)s ->
evaluate(commit_at key addr,s)=(None,t) ->
memory t a=memory s a.
Proof.
intros Code Summary At Run.
destruct(returning_local_call s t None(strlit "modify_state_commit")[Var Local addr;Var Local key]Run)
as(body & ls & rt & value & out & Enter & Body & Frame & _).
pose proof Enter as(vs & Args & Lookup & Tick).
pose proof(mapped_body s _ _ _ _ _ _ _ _ Code commit_decl Lookup)as ->.
assert(Visit:reached root start(function_body guestFn_modify_state_commit)
(set_locals ls(dec_clock s))).
{ exact(reached_child _ _ _ _ _ _ At(called_run _ _ _ _ _ _ _ Enter)). }
change(memory(state_frame t)a=memory s a);rewrite Frame.
exact(Summary _ _ out value(or_intror eq_refl)Visit Body).
Qed.

Local Lemma returning_path_then {F} root(start s t:state 64 F)p q ret:
no_return p=true ->reached root start(Seq p q)s ->
evaluate(Seq p q,s)=(Some(panSem.Return ret),t) ->
exists mid,evaluate(p,s)=(None,mid) /\evaluate(q,mid)=(Some(panSem.Return ret),t) /\
reached root start p s /\reached root start q mid.
Proof.
intros No At Run.
destruct(seq_return_after _ _ _ _ _
(fun s t value E=>no_return_sound(p,s)No _ _ E value eq_refl)Run)as(mid & First & Rest).
exists mid;split;[exact First|split;[exact Rest|split]].
- exact(reached_child _ _ _ _ _ _ At(seq_left_run _ _ _)).
- exact(reached_child _ _ _ _ _ _ At(seq_right_run _ _ _ _ First)).
Qed.

Local Lemma balance_test_keeps_memory {F}(s t:state 64 F):
evaluate(checked_balance_test,s)=(None,t) ->memory t=memory s.
Proof.
unfold checked_balance_test;rewrite evaluate_eqn;cbn[evaluate_body].
destruct(eval s _)as[[[w]| | ]|];try discriminate.
destruct(negb _);rewrite evaluate_eqn;cbn[evaluate_body].
- repeat match goal with |-context[match ?x with _=>_ end]=>destruct x end;try discriminate.
- intros[= <-];reflexivity.
Qed.

Local Lemma recipient_balance_frame input ctxt initial k root scope s t ret a:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let start:=set_clock k initial in
code start=guest_table ->reached Qz1e.entry_call start root scope ->
returning_transfer_cells_from root scope a ->scratchStart<=w2n a ->
reached root scope recipient_body s ->
evaluate(recipient_body,s)=(Some(panSem.Return ret),t) ->
memory t a=memory s a.
Proof.
intros D start Code Root Summary Above At Run.
pose proof(path_code Qz1e.entry_call start Code _ _ Root)as ScopeCode.
destruct(loaded_account_keeps_cell root scope s t _ _ _ ret a
(path_code root scope ScopeCode _ _ At)Summary At Run)as(en & final & En & Tail & Before & Exit).
destruct(returning_path_then _ _ _ _ (copy_local_account(strlit "r")) _ ret eq_refl En Tail)
as(mid & Copy & Next & AtCopy & AtNext).
destruct(initialized_copy_local_account input ctxt initial k (strlit "r")en mid a D (reached_trans _ _ _ _ _ _ Root AtCopy)
(path_code root scope ScopeCode _ _ AtCopy)Above Copy)as(base & Bound & Fit & Copied).
destruct(returning_path_then _ _ _ _ recipient_add _ ret eq_refl AtNext Next)
as(sum & Add & StoreTail & AtAdd & AtStore).
pose proof(path_code root scope ScopeCode _ _ AtAdd)as Cm.
destruct(returning_local_call mid sum(Some(strlit "nb"))(strlit "u256_add")(balance_arguments(strlit "r"))Add)
as(body & ls & rt & value & out & (vs & Args & Lookup & Clock) & Pure & Frame & Bind).
rewrite Cm in Lookup.
pose proof(@arithmetic_functions_sound _ 8 (strlit "u256_add") eq_refl vs body ls rt
Lookup (set_locals ls(dec_clock mid))out _ Cm Pure)as Same.
assert(SumMemory:memory sum=memory mid).
{ change(memory(state_frame sum)=memory mid);rewrite Frame;exact(f_equal fst Same). }
assert(Ptr:has_word sum(strlit "r")base).
{ unfold has_word in *;rewrite Bind;cbn[restored_bindings];rewrite FLOOKUP_UPDATE;exact Bound. }
destruct(assigned_return_shape mid sum (strlit "nb")(strlit "u256_add")(balance_arguments(strlit "r"))
_ _ _ ltac:(rewrite Cm;exact add_decl)Add)as(word & Value & Shape).
destruct(returning_path_then _ _ _ _ (copied_balance_store_at(strlit "r")) _ ret eq_refl AtStore StoreTail)
as(updated & Write & CommitTail & _ & CommitAt).
pose proof(upper_frame_of_copied_balance sum updated (strlit "r") base word a
Ptr Value Shape Fit Above Write)as Record.
destruct(returning_path_then _ _ _ _ (commit_at(strlit "r")(strlit "recipient")) _ ret eq_refl CommitAt CommitTail)
as(committed & Commit & Return & Reached & _).
pose proof(commit_account_keeps_cell root scope updated committed (strlit "r")(strlit "recipient")a
(path_code root scope ScopeCode _ _ Reached)Summary Reached Commit)as Cmtd.
change(evaluate(panLang.Return(Const(n2w 0)),committed)=(Some(panSem.Return ret),final))in Return.
apply return_zero_state in Return;subst final.
rewrite Exit;change(memory committed a=memory s a).
rewrite Cmtd,Record,SumMemory,Copied,Before;reflexivity.
Qed.

Theorem returning_scoped_move_ether_keeps_cell input ctxt initial k root scope s t ret a:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let start:=set_clock k initial in
code start=guest_table ->reached Qz1e.entry_call start root scope ->
returning_transfer_cells_from root scope a ->scratchStart<=w2n a ->
reached root scope move_ether_body s ->
evaluate(move_ether_body,s)=(Some(panSem.Return ret),t) ->
memory t a=memory s a.
Proof.
intros D start Code Root Summary Above At Run;rewrite move_ether_shape in At,Run.
pose proof(path_code Qz1e.entry_call start Code _ _ Root)as ScopeCode.
destruct(loaded_account_keeps_cell root scope s t _ _ _ ret a
(path_code root scope ScopeCode _ _ At)Summary At Run)as(en & final & En & Tail & Before & Exit).
destruct(binding_returns_with_clock _ _ _ _ _ _ _ _ _ _ En Tail)
as(vs & body & ls & rt & flag & out & last & A & L & _ & Pure & AtTest & TestTail & Last & _).
pose proof(path_code root scope ScopeCode _ _ En)as Ce.
rewrite Ce in L.
pose proof(@arithmetic_functions_sound _ 8 (strlit "u256_lt")eq_refl vs body ls rt
L (set_locals ls(dec_clock en))out _ Ce Pure)as TestMem.
lazymatch type of TestTail with evaluate(_,?state)=_=>set(tested:=state)in * end.
destruct(returning_path_then _ _ _ _ checked_balance_test _ ret eq_refl AtTest TestTail)
as(passed & Test & Continue & _ & Passed).
destruct(returning_path_then _ _ _ _ (copy_local_account(strlit "s")) _ ret eq_refl Passed Continue)
as(copied & Copy & Sub & AtCopy & AtSub).
destruct(initialized_copy_local_account input ctxt initial k (strlit "s")passed copied a D (reached_trans _ _ _ _ _ _ Root AtCopy)
(path_code root scope ScopeCode _ _ AtCopy)Above Copy)as(base & Bound & Fit & CopyMem).
destruct(binding_returns_with_clock _ _ _ _ _ _ _ _ _ _ AtSub Sub)
as(vs1 & b1 & ls1 & rt1 & word & result & post & A1 & L1 & _ & Pure1 & AtStore & StoreTail & End & _).
pose proof(return_bind_width (strlit "nb") quad_shape (strlit "u256_sub") (balance_arguments(strlit "s")) _ copied last ret vs1 b1 ls1 rt1 word result Sub A1 L1 Pure1)as Shape.
pose proof(path_code root scope ScopeCode _ _ AtSub)as Cs.
rewrite Cs in L1.
pose proof(@arithmetic_functions_sound _ 8 (strlit "u256_sub")eq_refl vs1 b1 ls1 rt1
L1(set_locals ls1(dec_clock copied))result _ Cs Pure1)as SubMem.
lazymatch type of StoreTail with evaluate(_,?state)=_=>set(bound:=state)in * end.
assert(Ptr:has_word bound(strlit "s")base).
{ unfold bound,has_word in *;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Bound. }
assert(Value:FLOOKUP(locals bound)(strlit "nb")=Some word).
{ unfold bound;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity. }
destruct(returning_path_then _ _ _ _ (copied_balance_store_at(strlit "s")) _ ret eq_refl AtStore StoreTail)
as(updated & Write & CommitTail & _ & CommitAt).
pose proof(upper_frame_of_copied_balance bound updated (strlit "s") base word a
Ptr Value Shape Fit Above Write)as StoreMem.
destruct(returning_path_then _ _ _ _ (commit_at(strlit "s")(strlit "sender")) _ ret eq_refl CommitAt CommitTail)
as(committed & Commit & Recip & Reached & R).
pose proof(commit_account_keeps_cell root scope updated committed (strlit "s")(strlit "sender")a
(path_code root scope ScopeCode _ _ Reached)Summary Reached Commit)as CommitMem.
rewrite Exit;change(memory(state_frame final)a=memory s a);rewrite Last.
change(memory(state_frame last)a=memory s a);rewrite End.
change(memory post a=memory s a).
rewrite(recipient_balance_frame input ctxt initial k root scope committed post ret a D Code Root Summary Above R Recip),
CommitMem,StoreMem.
change(memory result a=memory s a).
pose proof(f_equal fst SubMem)as SubSame.
change(memory result=memory copied)in SubSame.
rewrite SubSame,CopyMem,(balance_test_keeps_memory _ _ Test).
pose proof(f_equal fst TestMem)as TestSame.
change(memory out=memory en)in TestSame.
change(memory out a=memory s a);rewrite TestSame;exact Before.
Qed.




Import Qze89 Qz473 Qze3.

Local Example move_ether_quiet:evm_quiet_fn(strlit "move_ether")=true.
Proof. vm_compute;reflexivity. Qed.

Theorem initialized_scoped_move_ether_frame input ctxt initial k site caller args body ls rt a:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let start:=set_clock k initial in
code start=guest_table ->
reached Qz1e.entry_call start site caller ->
calls_here site(strlit "move_ether")args ->
Qz81.entry_call caller(strlit "move_ether")args body ls rt ->
(reached Qz1e.entry_call start move_ether_body (set_locals ls(dec_clock caller)) ->
returning_transfer_cells_from move_ether_body (set_locals ls(dec_clock caller)) a) ->
scratchStart<=w2n a ->
forall outcome t,evaluate(body,set_locals ls(dec_clock caller))=(outcome,t) ->
finish_or_error outcome ->memory t a=memory caller a.
Proof.
intros D start Code Visit Called Entry Summary Above outcome t Run Flow.
pose proof(path_code _ _ Code _ _ Visit)as CallerCode.
destruct outcome as[[| | | |ret|tag payload|event]|];cbn[finish_or_error]in Flow;try contradiction.
2:{ subst tag;exfalso.
pose proof(quiet_callee caller (strlit "move_ether") args body ls rt CallerCode Entry move_ether_quiet)as Quiet.
exact(evm_free_sound (body,set_locals ls(dec_clock caller)) CallerCode Quiet _ _ Run payload eq_refl). }
pose proof Entry as(vs & Args & Lookup & Tick).
pose proof(mapped_body caller _ _ _ _ _ _ _ _ CallerCode move_decl Lookup)as ->.
assert(Edge:child_run site caller move_ether_body(set_locals ls(dec_clock caller))).
{ destruct site;cbn[calls_here]in Called;try contradiction;destruct Called as[-> ->].
- exact(called_run _ _ _ _ _ _ _ Entry).
- exact(bound_run _ _ _ _ _ _ _ _ _ Entry). }
pose proof(reached_child _ _ _ _ _ _ Visit Edge)as Actual.
exact(returning_scoped_move_ether_keeps_cell input ctxt initial k move_ether_body
(set_locals ls(dec_clock caller))(set_locals ls(dec_clock caller))t ret a
D Code Actual (Summary Actual)Above(reached_root _ _)Run).
Qed.
End Qz18bc.

Module Qz18bd.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz60d Qz3dc Qz18bc Qz172f Qz172e Qzde Qze38 Qzab4 Qz479 Qz4f5 Qz473 Qz55 Qz81 Qz31e Qze1 Qze3 Qz1e Qz5 Qz3 Qz318 Qze78.

Open Scope N_scope.
Local Opaque evaluate.

Definition transfer_log_call_site(p:prog 64):bool:=
match p with Call _ f _=>bool_decide(f=strlit "emit_transfer_log")|_=>false end.

Local Definition transfer_earlier_calls:=
let fs:=call_closure 5000 [](Qze78.callees prologue)in fun f=>existsb(fun g=>bool_decide(g=f))fs.
Local Definition transfer_prologue_summary f:=
prologue_reads f ||bool_decide(f=strlit "move_ether").

Local Example transfer_prefix_checked:
forallb(excluded_entry transfer_log_call_site transfer_earlier_calls)(functions guestAst)=true /\
reached_prefix_check transfer_log_call_site transfer_earlier_calls
(arithmetic_read_only prologue_reads)transfer_prologue_summary prologue=true.
Proof. vm_compute;split;reflexivity. Qed.

Definition prologue_transfer_scopes {F}(start en:state 64 F)a:Prop:=
forall site s args body ls rt,
reached prologue en site s ->calls_here site(strlit "move_ether")args ->
Qz81.entry_call s(strlit "move_ether")args body ls rt ->
reached Qz1e.entry_call start(function_body guestFn_move_ether)(set_locals ls(dec_clock s)) ->
returning_transfer_cells_from (function_body guestFn_move_ether)(set_locals ls(dec_clock s))a.

Import Qz1af.
Definition transfer_call_frame {F}(en:state 64 F)a:=forall site caller args body ls rt,
reached prologue en site caller ->calls_here site(strlit "move_ether")args ->
Qz81.entry_call caller(strlit "move_ether")args body ls rt ->forall outcome t,
evaluate(body,set_locals ls(dec_clock caller))=(outcome,t) ->finish_or_error outcome ->memory t a=memory caller a.

Lemma transfer_scopes_frame input ctxt initial k en a:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let start:=set_clock k initial in
reached Qz1e.entry_call start prologue en ->scratchStart<=w2n a ->
prologue_transfer_scopes start en a ->transfer_call_frame en a.
Proof.
intros D start Pro High Sites p s args b ls sh At Here Enter.
exact(initialized_scoped_move_ether_frame input ctxt initial k p s args b ls sh a D
(evaluate_decls_functions _ guestAst initial D)(reached_trans _ _ _ _ _ _ Pro At)Here Enter
(Sites p s args b ls sh At Here Enter) High).
Qed.

Theorem transfer_prefix_log_cell input ctxt initial k en s site a:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let start:=set_clock k initial in
reached Qz1e.entry_call start prologue en ->
transfer_call_frame en a ->scratchStart<=w2n a ->
reached prologue en site s ->transfer_log_call_site site=true ->
memory s a=memory en a.
Proof.
intros D start Root Transfer Above Visit Here.
assert(C0:code start=guest_table).
{ change(code initial=guest_table);exact(evaluate_decls_functions _ guestAst initial D). }
pose proof(path_code _ _ C0 _ _ Root)as C.
pose proof(transfer_prefix_checked)as(Closed & Prefix).
refine(reached_prefix_sound transfer_log_call_site transfer_earlier_calls
(arithmetic_read_only prologue_reads)transfer_prologue_summary prologue en
(tracked_word a(memory en a))(tracked_word_frame a(memory en a)) _ _ Closed prologue Prefix
en site s C (reached_root _ _) eq_refl Visit Here).
- intros p Pure u outcome t At Prior Run Flow.
apply(tracked_word_frame _ _ u t);[|exact Prior].
exact(arithmetic_read_only_sound prologue_reads prologue_reader_sound p Pure u t outcome
(path_code _ _ C _ _ At) Run).
- intros p f args Summary Called u body ls rt outcome t At Prior Enter Run Flow.
unfold transfer_prologue_summary in Summary;apply orb_true_iff in Summary as[Pure|Move].
+ pose proof Enter as(vs & Operands & Lookup & Tick).
pose proof(path_code _ _ C _ _ At)as Cu;rewrite Cu in Lookup.
apply(tracked_word_frame _ _ u t);[|exact Prior].
exact(prologue_reader_sound f Pure vs body ls rt Lookup (set_locals ls(dec_clock u))t outcome Cu Run).
+ apply bool_decide_spec in Move;subst f;unfold tracked_word in *.
rewrite(Transfer p u args body ls rt At Called Enter outcome t Run Flow).
exact Prior.
Qed.







Theorem transfer_preserves_log_fields input ctxt initial k en site s ev a:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let start:=set_clock k initial in
reached Qz1e.entry_call start prologue en ->frame_record ev ->fresh_logs_above en ev a ->
(forall cell,w2n a<w2n cell ->transfer_call_frame en cell) ->
scratchStart<=w2n a ->reached prologue en site s ->transfer_log_call_site site=true ->
fresh_logs_above s ev a.
Proof.
intros D start Root Record Logs Transfer Above Visit Here.
apply(fresh_log_fields_memory_frame en s ev a Record Logs).
intros cell Later;assert(High:scratchStart<=w2n cell)by lia.
exact(transfer_prefix_log_cell input ctxt initial k en s site cell D Root
(Transfer cell Later)High Visit Here).
Qed.
End Qz18bd.

Module Qz18be.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qz3 Qz318 Qz32a Qz31f Qz876 Qze78 Qz18bd Qz3dc Qze1 Qz31e Qz81 Qz5 Qz173.

Open Scope N_scope.

Local Definition emit_name:=strlit "emit_transfer_log".
Local Definition emit_body:=function_body guestFn_emit_transfer_log.
Local Definition emitting f:=bool_decide(f=emit_name).

Local Definition emit_mark(p:prog 64):bool:=
match p with
| DecCall k One f [Var Local amount] (Seq (If _ (panLang.Return _) Skip)
(DecCall log One alloc [Const bytes] _)) =>
bool_decide(k=strlit "z")&&bool_decide(f=strlit "u256_is_zero")&&
bool_decide(amount=strlit "amount")&&bool_decide(log=strlit "log")&&
bool_decide(alloc=strlit "alloc")&&bool_decide(bytes=n2w 40)
| _=>false
end.

Local Definition append_mark (p:prog 64):bool:=
match p with
| Call _ f _|DecCall _ _ f _ _=>bool_decide(f=strlit "log_append")
| _=>false
end.

Local Definition bad_emit_site(p:prog 64):bool:=
match p with DecCall _ _ f _ _=>emitting f|_=>false end.

Local Definition prologue_names:=
Eval vm_compute in call_closure 5000 [](Qze78.callees prologue).
Local Definition prologue_names_has f:=existsb(fun n=>bool_decide(n=f))prologue_names.

Local Example append_needs_emit:
forallb(cut_entry emit_mark append_mark prologue_names_has)(functions guestAst)=true /\
before_cut emit_mark append_mark prologue_names_has prologue=true /\
guest_sites emit_mark prologue=[emit_body].
Proof. vm_compute;repeat split;reflexivity. Qed.

Local Example append_emit_incoming:
forallb(declaration_origin emit_mark emitting)(functions guestAst)=true /\
forallb(excluded_entry(disallowed_parent emit_mark(fun _=>false))(fun _=>true))(functions guestAst)=true /\
excludes_site(disallowed_parent emit_mark(fun _=>false))(fun _=>true)prologue=true /\
emit_mark prologue=false /\
forallb(excluded_entry bad_emit_site prologue_names_has)(functions guestAst)=true /\
excludes_site bad_emit_site prologue_names_has prologue=true.
Proof. vm_compute;repeat split;reflexivity. Qed.

Local Opaque guest_table guestAst.

Theorem prologue_append_has_reached_emitter {F}(en s:state 64 F) site xs:
code en=guest_table ->reached prologue en site s ->calls_here site(strlit "log_append")xs ->
exists p caller args ls rt,
reached prologue en p caller /\transfer_log_call_site p=true /\
calls_here p emit_name args /\Qz81.entry_call caller emit_name args emit_body ls rt /\
reached emit_body(set_locals ls(dec_clock caller))site s.
Proof.
intros Code Visit Called.
assert(Target:append_mark site=true).
{ destruct site;cbn[calls_here]in Called;try contradiction;destruct Called as[-> _];reflexivity. }
destruct append_needs_emit as(Closed & Start & Sites).
assert(Past:before_cut emit_mark append_mark prologue_names_has site=false).
{ destruct site;cbn[append_mark before_cut]in *;try discriminate Target;
rewrite Target;cbn [negb andb];try reflexivity.
rewrite orb_false_r;apply bool_decide_spec in Target;subst m0.
unfold emit_mark;
repeat match goal with |-context[match ?x with _=>_ end]=>is_var x;destruct x;try reflexivity end;rewrite ?Bool.andb_false_r;reflexivity. }
destruct(reached_cut _ _ _ Closed _ _ _ _ Code Start Past Visit)as(q & inner & Mark & Prefix & Suffix).
pose proof(reached_selected _ _ _ _ _ Code Prefix Mark)as Member.
rewrite Sites in Member;destruct Member as[<-|[]].
destruct append_emit_incoming as(Decl & Parents & Root & Off & NoBound & Clean).
destruct(reached_incoming emit_mark (fun _=>false) emitting Decl Parents prologue en inner _
Code Root Off Prefix Mark)
as(p & caller & Path & _ & [No|(f & args & ls & rt & Name & Here & Entry & ->)]);
[discriminate No|].
apply bool_decide_spec in Name;subst f.
exists p,caller,args,ls,rt;split;[exact Path|split;[|auto]].
pose proof(excluded_reach _ _ NoBound prologue en p caller Code Clean Path)as Ordinary.
destruct p;cbn[calls_here]in Here;try contradiction;destruct Here as[-> _];
[reflexivity|discriminate Ordinary].
Qed.

Definition before_emit_append(p:prog 64):bool:=
match p with Seq head tail=>append_mark head&&negb(append_mark tail)|_=>false end.

Local Example append_parent_checked:
forallb(declaration_origin append_mark(fun _=>false))(functions guestAst)=true /\
forallb(excluded_entry(disallowed_parent append_mark before_emit_append)(fun _=>true))(functions guestAst)=true /\
excludes_site(disallowed_parent append_mark before_emit_append)(fun _=>true)emit_body=true /\
append_mark emit_body=false.
Proof. vm_compute;repeat split;reflexivity. Qed.

Theorem reached_emit_before_append {F}(en s:state 64 F)site xs:
code en=guest_table ->reached emit_body en site s ->calls_here site(strlit "log_append")xs ->
exists p,reached emit_body en p s /\before_emit_append p=true.
Proof.
intros Code Visit Called.
assert(Mark:append_mark site=true).
{ destruct site;cbn[calls_here]in Called;try contradiction;destruct Called as[-> _];reflexivity. }
destruct append_parent_checked as(Decl & Parents & Root & Off).
destruct(reached_incoming append_mark before_emit_append (fun _=>false) Decl Parents
emit_body en s site Code Root Off Visit Mark)
as(p & u & Path & Edge & [Good|(f & args & ls & rt & Bad & _)]);[|discriminate Bad].
destruct p;try discriminate Good.
cbn[before_emit_append]in Good;apply andb_true_iff in Good as(Left & Right).
inversion Edge;subst.
- exists(Seq site p2);split;[exact Path|unfold before_emit_append;now rewrite Left,Right].
- rewrite Mark in Right;discriminate Right.
Qed.
End Qz18be.

Module Qz18bf.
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
Import Qz2ef Qz82 Qz3 Qz1 Qz318 Qz51 Qz50 Qz44a Qz3de Qz67 Qz18be Qze1 Qz31e Qz81 Qz54 Qze3 Qz5 Qz12a6 Qz1e Qz4f.

Open Scope N_scope.

Local Definition emitter_body:=function_body guestFn_emit_transfer_log.
Definition emitter_payload_suffix:=
match emitter_body with
| DecCall _ _ _ _ (Seq _ (DecCall _ _ _ _ (Seq _ suffix)))=>suffix
| _=>Skip
end.
Local Definition emitter_initial_store:prog 64:=Store(increment(strlit "log")(n2w 0))
(Var Global(strlit "vm_system_address")).
Local Definition emitter_reserve:prog 64:=DecCall(strlit "log")One(strlit "alloc")[Const(n2w 40)]
(Seq emitter_initial_store emitter_payload_suffix).
Local Definition emitter_nonzero:prog 64:=
If(Cmp asm.NotEqual(Var Local(strlit "z"))(Const(n2w 0)))(panLang.Return(Const(n2w 0)))Skip.
Local Example emitter_prefix_shape:
emitter_body=DecCall(strlit "z")One(strlit "u256_is_zero")[Var Local(strlit "amount")]
(Seq emitter_nonzero emitter_reserve).
Proof. reflexivity. Qed.

Local Definition before_payload_callee f:=bool_decide(f=strlit "alloc")||bool_decide(f=strlit "u256_is_zero")
||bool_decide(f=strlit "trap_with").
Local Example before_payload_closed:
forallb(excluded_entry before_emit_append before_payload_callee)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.

Local Opaque emitter_body emitter_payload_suffix evaluate.

Local Lemma emitter_binding_to_mark {F} key sh f args tail(en s:state 64 F) q:
code en=guest_table ->before_payload_callee f=true ->
before_emit_append(DecCall key sh f args tail)=false ->
reached(DecCall key sh f args tail)en q s ->before_emit_append q=true ->
exists b ls rt value done_,
Qz81.entry_call en f args b ls rt /\
evaluate(b,set_locals ls(dec_clock en))=(Some(panSem.Return value),done_) /\
child_run(DecCall key sh f args tail)en tail(set_var key value(set_locals(locals en)done_)) /\
reached tail(set_var key value(set_locals(locals en)done_))q s.
Proof.
intros Code Allowed Off Visit Mark.
destruct(reach_first _ _ _ _ Visit)as[(<- & <-)|(body & entered & Step & Rest)];[congruence|].
inversion Step;subst.
- match goal with Enter:Qz81.entry_call _ _ _ _ _ _|-_=>pose proof(excluded_body _ _ before_payload_closed _ _ _ _ _ _ Code Enter Allowed)as Safe end.
pose proof(excluded_reach _ _ before_payload_closed body (set_locals ls(dec_clock en)) _ _ Code Safe Rest)as No;congruence.
- do 5 eexists;split;[eassumption|split;[eassumption|split;[exact Step|exact Rest]]].
Qed.

Local Lemma emitter_sequence_to_mark {F} first tail(en s:state 64 F)q:
code en=guest_table ->before_emit_append(Seq first tail)=false ->
excludes_site before_emit_append before_payload_callee first=true ->
reached(Seq first tail)en q s ->before_emit_append q=true ->
exists mid,evaluate(first,en)=(None,mid) /\reached tail mid q s.
Proof.
intros Code Off Before Visit Mark.
destruct(reach_first _ _ _ _ Visit)as[(<- & <-)|(body & entered & Step & Rest)];[congruence|].
inversion Step;subst.
- pose proof(excluded_reach _ _ before_payload_closed _ _ _ _ Code Before Rest)as No;congruence.
- eexists;split;eassumption.
Qed.

Local Lemma emitter_guard_no_write {F}(s t:state 64 F):
evaluate(emitter_nonzero,s)=(None,t) ->t=s.
Proof.
intro Run;unfold emitter_nonzero in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
destruct(eval s _)as[[[test]| |]|]in Run;try discriminate Run.
destruct(negb _)in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body eval]in Run;
try(destruct(_<=?_)in Run);congruence.
Qed.

Theorem reached_emitter_payload_prefix input ctxt initial k en q s a:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let start:=set_clock k initial in
code start=guest_table ->reached Qz1e.entry_call start emitter_body en ->
scratchStart<=w2n a ->reached emitter_body en q s ->before_emit_append q=true ->
exists entry log,
reached Qz1e.entry_call start emitter_payload_suffix entry /\
reached emitter_payload_suffix entry q s /\
has_word entry(strlit "log")log /\w2n log+40<=scratchStart /\
memory entry a=memory en a.
Proof.
intros D start Code Visit High Within Mark.
pose proof(path_code _ _ Code _ _ Visit)as Ce.
rewrite emitter_prefix_shape in Visit,Within.
destruct(emitter_binding_to_mark (strlit "z")One(strlit "u256_is_zero")[Var Local(strlit "amount")]
(Seq emitter_nonzero emitter_reserve)en s q Ce eq_refl eq_refl Within Mark)
as(b & ls & rt & value & tested & TestEntry & Test & Step & Rest).
pose proof TestEntry as(vs & Args & Lookup & Tick);rewrite Ce in Lookup.
pose proof(@arithmetic_functions_sound _ 2 (strlit "u256_is_zero")eq_refl vs b ls rt
Lookup (set_locals ls(dec_clock en))tested _ Ce Test)as Pure.
assert(TestMem:memory tested=memory en)by exact(f_equal fst Pure).
lazymatch type of Rest with reached _ ?st _ _=>set(guard_entry:=st)in * end.
assert(Cguard:code guard_entry=guest_table)by exact(eq_trans(evaluate_code_invariant _ _ _ _ Test)Ce).
destruct(emitter_sequence_to_mark emitter_nonzero emitter_reserve guard_entry s q Cguard eq_refl eq_refl Rest Mark)
as(mid & Guard & Reserve).
assert(AtReserve:reached Qz1e.entry_call start emitter_reserve mid).
{ exact(reached_child _ _ _ _ _ _ (reached_child _ _ _ _ _ _ Visit Step)(seq_right_run _ _ _ _ Guard)). }
pose proof(path_code _ _ Code _ _ AtReserve)as Cm.
destruct(initialized_allocation_room input ctxt initial k(strlit "log")One[Const(n2w 40)]
(Seq emitter_initial_store emitter_payload_suffix)mid D AtReserve)as(hp & Ptr & _ & Upper & _).
destruct(emitter_binding_to_mark (strlit "log")One(strlit "alloc")[Const(n2w 40)]
(Seq emitter_initial_store emitter_payload_suffix)mid s q Cm eq_refl eq_refl Reserve Mark)
as(body & sl & sh & v & allocated & AllocEntry & Allocation & AllocStep & Body).
pose proof AllocEntry as(values & Operands & L & Clock);injection Operands as <-.
rewrite Cm in L;destruct(unary_entry_value _ _ _ _ _ _ _ _ alloc_lookup_fields L)as(n & Eq & Narg & ->).
injection Eq as <-.
destruct(heap_alloc_return (set_locals sl(dec_clock mid))allocated(n2w 40)v Cm Narg Allocation)
as(base & Base & Room & Fit & -> & Same & _).
change(FLOOKUP(globals mid)(strlit "heap_ptr")=Some(ValWord base))in Base.
rewrite Ptr in Base;injection Base as <-;specialize(Room Upper).
change(w2n hp+40<=w2n(heap_next hp(n2w 40)))in Room.
change(w2n(heap_next hp(n2w 40))<=scratchStart)in Fit.
lazymatch type of Body with reached _ ?st _ _=>set(first_store:=st)in * end.
assert(Cstore:code first_store=guest_table)by exact(eq_trans(evaluate_code_invariant _ _ _ _ Allocation)Cm).
destruct(emitter_sequence_to_mark emitter_initial_store emitter_payload_suffix first_store s q Cstore eq_refl eq_refl Body Mark)
as(entry & StoreRun & Suffix).
pose proof(reached_child _ _ _ _ _ _ AtReserve AllocStep)as AtStore.
assert(AtWord:reached Qz1e.entry_call start emitter_initial_store first_store)
by exact(reached_child _ _ _ _ _ _ AtStore(seq_left_run _ _ _)).
assert(Owner:global_word first_store(strlit "vm_system_address")).
{ apply(reached_global_word _ _ _ _ _ AtWord).
change(global_word initial(strlit "vm_system_address")).
refine(install_word _ guestAst _ initial false _ D _);[discriminate|vm_compute;reflexivity]. }
destruct Owner as(address & Address).
assert(Destination:has_word first_store(strlit "log")hp).
{ unfold first_store,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity. }
destruct(stored_word first_store entry (increment(strlit "log")(n2w 0))
(Var Global(strlit "vm_system_address"))(hp+n2w 0)%w address
(increment_eval first_store _ hp(n2w 0)Destination)Address StoreRun)as(_ & _ & Keep).
assert(Outside:a<>hp)by(intro Eq0;apply(f_equal w2n)in Eq0;lia).
exists entry,hp;split;[exact(reached_child _ _ _ _ _ _ AtStore(seq_right_run _ _ _ _ StoreRun))|].
split;[exact Suffix|split;[|split;[lia|]]].
- unfold has_word in *;rewrite(proj1(store_keeps_bindings _ _ _ _ StoreRun));exact Destination.
- rewrite Keep by(rewrite(proj1 WORD_ADD_0);exact Outside).
change(memory allocated a=memory en a);rewrite Same.
change(memory mid a=memory en a);rewrite(emitter_guard_no_write _ _ Guard).
exact(f_equal(fun m=>m a)TestMem).
Qed.

Import Qz172e Qz172f Qzde Qz18bd Qz3dc.

Theorem transfer_append_from_log_fields input ctxt initial k en ev a:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let start:=set_clock k initial in
code start=guest_table ->reached Qz1e.entry_call start prologue en ->
frame_record ev ->fresh_logs_above en ev a ->scratchStart<=w2n a ->
(forall cell,w2n a<w2n cell ->transfer_call_frame en cell) ->
(forall entry log p s cell,
reached Qz1e.entry_call start emitter_payload_suffix entry ->
has_word entry(strlit "log")log ->w2n log+40<=scratchStart ->
scratchStart<=w2n cell ->reached emitter_payload_suffix entry p s ->
before_emit_append p=true ->memory s cell=memory entry cell) ->
forall site s xs,reached prologue en site s ->calls_here site(strlit "log_append")xs ->
fresh_logs_above s ev a.
Proof.
intros D start Code Root Record Fresh Above Transfer Payload site s xs Visit Append.
pose proof(path_code _ _ Code _ _ Root)as Ce.
destruct(prologue_append_has_reached_emitter en s site xs Ce Visit Append)
as(p & caller & args & ls & rt & AtCall & MarkCall & Here & Enter & Inside).
pose proof(transfer_preserves_log_fields input ctxt initial k en p caller ev a
D Root Record Fresh Transfer Above AtCall MarkCall)as Initial.
apply(fresh_log_fields_memory_frame caller s ev a Record Initial).
intros cell Later.
set(entered:=set_locals ls(dec_clock caller))in *.
assert(Centered:code entered=guest_table)by exact(path_code prologue en Ce _ _ AtCall).
assert(Invoke:child_run p caller emitter_body entered).
{ destruct p;cbn[calls_here]in Here;try contradiction;destruct Here as[-> ->].
- exact(called_run _ _ _ _ _ _ _ Enter).
- exact(bound_run _ _ _ _ _ _ _ _ _ Enter). }
pose proof(reached_child _ _ _ _ _ _ (reached_trans _ _ _ _ _ _ Root AtCall)Invoke)as Actual.
destruct(reached_emit_before_append entered s site xs Centered Inside Append)as(q & Before & Mark).
assert(High:scratchStart<=w2n cell)by lia.
destruct(reached_emitter_payload_prefix input ctxt initial k entered q s cell
D Code Actual High Before Mark)as(t & log & Start & Path & Log & Fit & Prefix).
rewrite(Payload t log q s cell Start Log Fit High Path Mark),Prefix;reflexivity.
Qed.







Import Qz1c6.

Local Definition unexpected_emitter_append p:=
before_emit_append p &&negb(before_call "log_append" p).

Local Example emitter_append_form_checked:
forallb(excluded_entry unexpected_emitter_append (fun _=>true))(functions guestAst)=true /\
excludes_site unexpected_emitter_append (fun _=>true)emitter_payload_suffix=true.
Proof. vm_compute;split;reflexivity. Qed.

Theorem emitter_payload_append_is_plain {F}(en s:state 64 F)p:
code en=guest_table ->reached emitter_payload_suffix en p s ->
before_emit_append p=true ->before_call "log_append" p=true.
Proof.
intros Code Visit Mark;destruct emitter_append_form_checked as(Closed & Safe).
pose proof(excluded_reach _ _ Closed _ _ _ _ Code Safe Visit)as Form.
unfold unexpected_emitter_append in Form;rewrite Mark in Form;apply Bool.negb_false_iff;exact Form.
Qed.
End Qz18bf.

Module Qz18c0.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import list.
Import extra.
Import string.
Import mlstring.
Import panLang.

Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz1024 Qz1211 Qz123d Qz1233 Qz123f Qz123b Qz1232 Qzbcd Qz623 Qz123c Qze89 Qze78 Qz123e Qz55 Qz54 Qz82 Qz12a6 Qz2f2 Qz81 Qz31e Qze1 Qze3 Qz1e Qz5 Qz3 Qz17b Qz318 Qze79 Qze7a Qz1010 Qz1218 Qzfcf SiteEm Qz17a Qz101e Qz3de Qz67 Qzbfc Qz8f Qz51 Qz50 Qz2ec Qz1 Qz4f Qz2ef Qzc14.

Open Scope N_scope.
Local Opaque evaluate.

Local Definition emit_name:=strlit "emit_transfer_log".
Local Definition emit_body:=function_body guestFn_emit_transfer_log.
Local Definition emit_guard:prog 64:=
If(Cmp asm.NotEqual(Var Local(strlit "z"))(Const(n2w 0)))
(panLang.Return(Const(n2w 0)))panLang.Skip.
Local Definition initial_log_store:prog 64:=
Store(Op asm.Add[Var Local(strlit "log");Const(n2w 0)])(Var Global(strlit "vm_system_address")).
Local Definition emit_suffix:=
match emit_body with DecCall _ _ _ _ (Seq _ (DecCall _ _ _ _ (Seq _ q)))=>q|_=>panLang.Skip end.
Local Definition allocate_log:=DecCall(strlit "log")One(strlit "alloc")[Const(n2w 40)]
(Seq initial_log_store emit_suffix).
Local Example emit_lexical_path:
emit_body=DecCall(strlit "z")One(strlit "u256_is_zero")[Var Local(strlit "amount")]
(Seq emit_guard allocate_log).
Proof. reflexivity. Qed.

Local Definition summarized(_:funname):bool:=true.
Local Definition no_span(_:funname):list(nat*N):=[].
Local Definition ordinary(_:funname):bool:=false.
Local Definition emit_wreq f args :=
if bool_decide(f=strlit "log_append") then Some[]
else wreq1 f args.
Local Definition emit_calls:=map strlit["alloc";"memcpy";"memzero";"u256_to_be32";"log_append"].
Local Definition log_shape:senv:=[(strlit "log",One)].
Local Definition log_room:renv:=[(strlit "log",40)].
Local Definition emit_reachable:=
let fs:=call_closure 5000 [] [emit_name]in fun f=>memb f fs.
Local Definition bad_handler p:=negb(handler_resumes p).
Local Definition active_store(p:prog 64):bool:=
match p with Store dst _=>match ev_offset dst with Some _=>true|_=>false end|_=>false end.

Local Example emit_checked:
chk summarized emit_wreq no_span ordinary [] log_shape log_room [] emit_suffix=true /\
forallb(fun f=>memb f emit_calls)(Qz1218.callees emit_suffix)=true /\
forallb(fun p=>negb(active_store p))(Qz1218.subs emit_suffix)=true /\
excludes_site bad_handler emit_reachable emit_suffix=true /\
checked_writes emit_suffix=true.
Proof. vm_compute;repeat split;reflexivity. Qed.

Local Example emit_handlers_checked:
forallb(excluded_entry bad_handler emit_reachable)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.

Local Example emit_quiet:evm_quiet_fn emit_name=true.
Proof. vm_compute;reflexivity. Qed.

Local Example scratch_word:scratchStart+32<dimword 64.
Proof. vm_compute;reflexivity. Qed.

Local Example emit_decl:
FLOOKUP guest_table emit_name=
Some([(strlit "sender",One);(strlit "recipient",One);
(strlit "amount",Comb[One;One;One;One])],(emit_body,One)).
Proof. vm_compute;reflexivity. Qed.

Local Strategy opaque [emit_reachable].
Local Opaque guest_table emit_body emit_suffix.

Local Lemma all_summarized_lexical {F}(en:state 64 F)b entry p s:
act summarized emit_suffix en b entry p s ->lreach emit_suffix en p s.
Proof. destruct 1;[assumption|discriminate]. Qed.

Local Lemma transfer_log_suffix_site_frames input ctxt initial k scope origin en base a:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
reached Qz1e.entry_call (set_clock k initial)scope origin ->
reached scope origin emit_suffix en ->
code en=guest_table ->has_word en(strlit "log")base ->w2n base+40<=scratchStart ->
scratchStart<=w2n a ->
(forall p s, reached emit_suffix en p s ->handler_resumes p=true) /\
(forall p s,lreach emit_suffix en p s ->local_store_frame a p s) /\
(forall p s f actual bd als art,lreach emit_suffix en p s ->
calls_here p f actual ->f<>strlit "log_append" ->
Qz81.entry_call s f actual bd als art ->
invocation_cell_post a s bd als).
Proof.
intros Decls Parent Actual Code Base Span Above.
assert(Alloc:forall key sh es tail s,
lreach emit_suffix en(DecCall key sh(strlit "alloc")es tail)s ->
exists hp,FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) /\w2n hp<=scratchStart).
{ intros key sh es tail s At.
destruct(initialized_allocation_room input ctxt initial k key sh es tail s Decls
(reached_trans _ _ _ _ _ _ Parent(reached_trans _ _ _ _ _ _ Actual(lreach_reached _ _ _ _ At))))
as(hp & Ptr & _ & Upper & _);exists hp;auto. }
destruct emit_checked as(Syntax & Names & NoActive & Handlers & Safe).
assert(Hd:scratchStart<dimword 64)by(pose proof scratch_word;lia).
assert(Globals:forall p s,lreach emit_suffix en p s ->okG scratchStart [] s).
{ intros p s _ key size ptr Member _;contradiction. }
assert(Checked:forall p s,lreach emit_suffix en p s ->
exists se env ix,chk summarized emit_wreq no_span ordinary [] se env ix p=true /\
okH scratchStart env s /\okIx ix s /\sok se s).
{ intros p s At.
exact(chk_sound summarized emit_wreq no_span ordinary [] scratchStart emit_suffix en
Code Hd(N.le_refl _)Alloc Globals log_shape log_room [] p s Syntax
ltac:(intros key size ptr [Eq|Bad] Read;[|contradiction];
injection Eq as <- <-;unfold has_word in Base;rewrite Base in Read;
injection Read as <-;exact Span)(okIx_nil en)
ltac:(intros key shape Eq;unfold log_shape in Eq;cbn[sget]in Eq;
destruct(bool_decide _)eqn:Hit;[|discriminate Eq];apply bool_decide_spec in Hit;
subst key;injection Eq as <-;exists(ValWord base);exact(conj Base eq_refl))
At). }
split.
{ intros p s At.
pose proof(excluded_reach _ _ emit_handlers_checked _ _ _ _ Code Handlers At)as No.
apply Bool.negb_false_iff;exact No. }
split.
- intros p s Lex.
destruct(Checked p s Lex)as(se & env & ix & Valid & Room & Indices & Shapes).
destruct p;try exact Logic.I.
+ intros dst v Address Value.
pose proof(proj1(forallb_forall _ _)NoActive _
(lreach_sub _ _ _ _ Lex))as Off.
apply Bool.negb_true_iff in Off.
assert(No:ev_offset e=None).
{ cbn[active_store]in Off;destruct(ev_offset e);congruence. }
apply misses_below;exact(N.le_trans _ _ _
(store_site summarized emit_wreq no_span ordinary [] scratchStart se env ix e e0
s dst v Hd Valid No Room Indices(Globals _ _ Lex)Shapes Address Value)Above).
+ intros dst Address Eq;apply(f_equal w2n)in Eq.
unfold byte_align in Eq;rewrite w2n_align in Eq.
change(w2n a=w2n dst/8*8)in Eq.
pose proof(byte_site summarized emit_wreq no_span ordinary [] scratchStart se env ix e e0
s dst Hd Valid Room Indices(Globals _ _ Lex)Address);lia.
- intros p s f actual bd als art Lex Called Apart Enter.
pose proof(lreach_code emit_suffix en p s Code Lex)as Cs.
pose proof(memb_in _ _
(proj1(forallb_forall _ _)Names f(calls_callees _ _ _ _ (lreach_sub _ _ _ _ Lex)Called)))as Known.
destruct(Checked p s Lex)as(se & env & ix & Valid & Room & Indices & Shapes).
destruct(wcall_site summarized emit_wreq no_span ordinary [] scratchStart env ix f actual s Hd
(callok_of summarized emit_wreq no_span ordinary [] se env ix p f actual Valid Called)
eq_refl Room Indices(Globals _ _ Lex))as(rs & Need & Fits).
cbn[emit_calls map In]in Known;destruct Known as[<-|[<-|[<-|[<-|[<-|[]]]]]].
+ intros outcome last Eval _;exact(heap_helper_keeps_cell s last (strlit "alloc")
actual bd als art outcome Cs eq_refl Enter Eval a).
+ apply(invocation_cell_from_stores s _ actual bd als art a Cs Enter).
exact(checked_memcpy_stores s actual bd als art scratchStart rs Cs Enter
Need Fits scratch_word a Above).
+ apply(invocation_cell_from_stores s _ actual bd als art a Cs Enter).
exact(checked_memzero_stores s actual bd als art scratchStart rs Cs Enter
Need Fits scratch_word a Above).
+ apply(invocation_cell_from_stores s _ actual bd als art a Cs Enter).
exact(checked_scalar_writer_stores s (strlit "u256_to_be32") actual bd als art
scratchStart rs ltac:(cbn[scalar_writer_names map In];auto) Cs Enter
Need Fits(N.le_refl _)Hd a Above).
+ contradiction Apart;reflexivity.
Qed.

Local Lemma transfer_log_suffix_keeps_high input ctxt initial k scope origin en t base ret a:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
reached Qz1e.entry_call (set_clock k initial)scope origin ->
reached scope origin emit_suffix en ->
code en=guest_table ->has_word en(strlit "log")base ->w2n base+40<=scratchStart ->
scratchStart<=w2n a ->
(forall p s actual bd als art,reached scope origin p s ->
calls_here p(strlit "log_append")actual ->code s=guest_table ->
Qz81.entry_call s(strlit "log_append")actual bd als art ->
invocation_cell_post a s bd als) ->
evaluate(emit_suffix,en)=(Some(panSem.Return ret),t) ->
memory t a=memory en a.
Proof.
intros Decls Parent Actual Code Base Span Above Log Run.
destruct(transfer_log_suffix_site_frames input ctxt initial k scope origin en base a
Decls Parent Actual Code Base Span Above)as(Handlers & Stores & Calls).
refine(activation_keeps_cell summarized emit_suffix en a Code
(proj2(proj2(proj2(proj2 emit_checked))))Handlers _ _(Some(panSem.Return ret))t Run Logic.I).
- intros b entry p s At;exact(Stores p s(all_summarized_lexical en b entry p s At)).
- intros b entry p s f actual bd als art At Called Sum Enter.
pose proof(all_summarized_lexical en b entry p s At)as Lex.
destruct(decide(f=strlit "log_append"))as[->|Apart].
+ exact(Log p s actual bd als art(reached_trans _ _ _ _ _ _ Actual(lreach_reached _ _ _ _ Lex))
Called (lreach_code emit_suffix en p s Code Lex)Enter).
+ exact(Calls p s f actual bd als art Lex Called Apart Enter).
Qed.

Local Lemma emit_guard_keeps_memory {F}(s t:state 64 F)r:
evaluate(emit_guard,s)=(r,t) ->memory t=memory s.
Proof.
unfold emit_guard;rewrite evaluate_eqn;cbn[evaluate_body].
destruct(eval s _)as[[[w]| | ]|];try solve[intros[= _ <-];reflexivity].
destruct(negb _);rewrite evaluate_eqn;cbn[evaluate_body eval];
try destruct(_<=?_);intros[= _ <-];reflexivity.
Qed.

Theorem initialized_transfer_log_frame input ctxt initial k scope origin site caller args body ls rt a:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
reached Qz1e.entry_call (set_clock k initial)scope origin ->
reached scope origin site caller ->
calls_here site emit_name args ->code caller=guest_table ->
Qz81.entry_call caller emit_name args body ls rt ->
scratchStart<=w2n a ->
(forall p s actual bd als art,reached scope origin p s ->
calls_here p(strlit "log_append")actual ->code s=guest_table ->
Qz81.entry_call s(strlit "log_append")actual bd als art ->
invocation_cell_post a s bd als) ->
invocation_cell_post a caller body ls.
Proof.
intros Decls Parent Visit Here Code Entry Above Log r t Run Flow.
destruct(quiet_call_finishes_as_return caller t emit_name args body ls rt r
Code emit_quiet Entry Run Flow)as(ret & ->).
pose proof Entry as(vs & Operands & Lookup & Tick).
unfold lookup_code in Lookup;rewrite Code,emit_decl in Lookup.
destruct(_&&_)%bool in Lookup;[injection Lookup as <- _ _|discriminate Lookup].
set(en:=set_locals ls(dec_clock caller)).
set(start:=set_clock k initial)in *.
assert(Actual:reached scope origin emit_body en).
{ exact(reached_child _ _ _ _ _ _ Visit(call_child site caller emit_name args _ ls rt Here Entry)). }
rewrite emit_lexical_path in Actual,Run.
destruct(binding_returns_with_clock _ _ _ _ _ _ _ _ _ _ Actual Run)
as(values & body & als & art & test & z & finish & Args & Look & _ & Pure & Rest & Tail & LastFrame & _).
change(memory(state_frame t)a=memory caller a);rewrite LastFrame.
change(code en=guest_table)in Code.
rewrite Code in Look.
pose proof(@arithmetic_functions_sound _ 2 (strlit "u256_is_zero") eq_refl values
body als art Look (set_locals als(dec_clock en))z _ Code Pure)as Arithmetic.
assert(Before:memory z=memory caller)by exact(f_equal fst Arithmetic).
lazymatch type of Tail with evaluate(_,?st)=_=>set(guard_entry:=st)in * end.
rewrite evaluate_eqn in Tail;cbn[evaluate_body]in Tail;rewrite fix_clock_evaluate in Tail.
destruct(evaluate(emit_guard,guard_entry))as[[outcome|] mid]eqn:Guard.
{ injection Tail as _ <-;change(memory mid a=memory caller a).
rewrite(emit_guard_keeps_memory guard_entry mid _ Guard);exact(f_equal(fun m=>m a)Before). }
assert(AtAlloc:reached scope origin allocate_log mid).
{ exact(reached_child _ _ _ _ _ _ Rest(seq_right_run _ _ _ _ Guard)). }
assert(Cm:code mid=guest_table).
{ exact(eq_trans(evaluate_code_invariant _ _ _ _ Guard)
(eq_trans(evaluate_code_invariant _ _ _ _ Pure)Code)). }
change(reached scope origin
(DecCall(strlit "log")One(strlit "alloc")[Const(n2w 40)](Seq initial_log_store emit_suffix))mid)in AtAlloc.
destruct(initialized_allocation_room input ctxt initial k (strlit "log")One[Const(n2w 40)]
(Seq initial_log_store emit_suffix)mid Decls(reached_trans _ _ _ _ _ _ Parent AtAlloc))as(hp & Ptr & _ & Upper & _).
destruct(binding_returns_with_clock _ _ _ _ _ _ _ _ _ _ AtAlloc Tail)
as(xs & b & sl & sh & value & alloc & after & Aa & Ll & _ & Allocation & AtStore & Body & AfterFrame & _).
change(memory(state_frame finish)a=memory caller a);rewrite AfterFrame.
injection Aa as <-.
rewrite Cm in Ll.
destruct(unary_entry_value _ _ _ _ _ _ _ _ alloc_lookup_fields Ll)as(n & Eq & Narg & ->).
injection Eq as <-.
destruct(heap_alloc_return (set_locals sl(dec_clock mid))alloc(n2w 40)value Cm Narg Allocation)
as(base & Base & Room & Fit & -> & Same & _).
change(FLOOKUP(globals mid)(strlit "heap_ptr")=Some(ValWord base))in Base.
rewrite Ptr in Base;injection Base as <-;specialize(Room Upper).
change(w2n hp+40<=w2n(heap_next hp(n2w 40)))in Room.
change(w2n(heap_next hp(n2w 40))<=scratchStart)in Fit.
lazymatch type of Body with evaluate(_,?st)=_=>set(allocated:=st)in * end.
destruct(seq_return_after _ _ _ _ _
(fun s t value E=>Qzc14.no_return_sound(initial_log_store,s)eq_refl _ _ E value eq_refl)Body)
as(next & StoreRun & End).
assert(AtWord:reached scope origin initial_log_store allocated)
by exact(reached_child _ _ _ _ _ _ AtStore(seq_left_run _ _ _)).
assert(Owner:global_word allocated(strlit "vm_system_address")).
{ apply(reached_global_word _ _ _ _ _ (reached_trans _ _ _ _ _ _ Parent AtWord));change(global_word initial(strlit "vm_system_address")).
refine(install_word _ guestAst _ initial false _ Decls _);[discriminate|vm_compute;reflexivity]. }
destruct Owner as(address & Address).
assert(Destination:has_word allocated(strlit "log")hp).
{ unfold allocated,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity. }
assert(AtNext:reached scope origin emit_suffix next)
by exact(reached_child _ _ _ _ _ _ AtStore(seq_right_run _ _ _ _ StoreRun)).
destruct(stored_word allocated next (Op asm.Add[Var Local(strlit "log");Const(n2w 0)])
(Var Global(strlit "vm_system_address")) (hp+n2w 0)%w address
(increment_eval allocated _ hp(n2w 0)Destination)Address StoreRun)as(_ & _ & Keep).
assert(Outside:a<>hp).
{ intro Eq0;apply(f_equal w2n)in Eq0;lia. }
assert(DestinationNext:has_word next(strlit "log")hp).
{ unfold has_word in *;rewrite(proj1(store_keeps_bindings _ _ _ _ StoreRun));exact Destination. }
assert(CodeNext:code next=guest_table).
{ exact(eq_trans(evaluate_code_invariant _ _ _ _ StoreRun)
(eq_trans(evaluate_code_invariant _ _ _ _ Allocation)Cm)). }
change(memory after a=memory caller a).
rewrite(transfer_log_suffix_keeps_high input ctxt initial k scope origin next after hp ret a Decls
Parent AtNext CodeNext DestinationNext ltac:(lia)Above Log End).
rewrite Keep by(rewrite(proj1 WORD_ADD_0);exact Outside).
change(memory alloc a=memory caller a);rewrite Same.
change(memory mid a=memory caller a).
rewrite(emit_guard_keeps_memory guard_entry mid None Guard).
exact(f_equal(fun m=>m a)Before).
Qed.

Import Qzae5 Qz18bb Qz1c6.

Local Definition append_mark:=before_call "log_append".
Local Definition append_prefix_entry f:=bool_decide(f=strlit "alloc").
Local Definition append_prefix_atom(p:prog 64):bool:=
match p with
|Store _ _=>true
|Call(Some(None,None)) f _=>negb(bool_decide(f=strlit "log_append"))
|_=>false end.

Local Definition append_prefix_calls:=
let fs:=call_closure 5000 [](Qz1218.callees emit_suffix)in fun f=>memb f fs.

Local Example emit_append_prefix_checked:
forallb(excluded_entry append_mark append_prefix_calls)(functions guestAst)=true /\
checked_spine append_mark append_prefix_calls emit_suffix=true /\
lexical_spine_frame_check append_mark append_prefix_atom append_prefix_entry emit_suffix=true.
Proof.
Local Transparent emit_suffix.
vm_compute;repeat split;reflexivity.
Qed.

Local Lemma emit_suffix_prefix_keeps_cell input ctxt initial k scope origin en base a p s:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
reached Qz1e.entry_call (set_clock k initial)scope origin ->
reached scope origin emit_suffix en ->
code en=guest_table ->has_word en(strlit "log")base ->w2n base+40<=scratchStart ->
scratchStart<=w2n a ->reached emit_suffix en p s ->append_mark p=true ->
memory s a=memory en a.
Proof.
intros D Parent Actual Code Base Span Above At Mark.
destruct emit_append_prefix_checked as(Closed & Path & Checked).
destruct(transfer_log_suffix_site_frames input ctxt initial k scope origin en base a
D Parent Actual Code Base Span Above)as(Handlers & Stores & Calls).
pose proof(spine_caller_path append_mark append_prefix_calls Closed emit_suffix Path en s p Code At Mark)as Steps.
refine(lexical_spine_keeps_cell append_mark append_prefix_atom append_prefix_entry
emit_suffix en a _ _ emit_suffix en s p Checked(lr0 _ _)Steps).
- intros atom u t Visit Atomic Run.
destruct atom;cbn[append_prefix_atom]in Atomic;try discriminate Atomic.
+ exact(resumable_memory_step a (Store e e0)u eq_refl eq_refl (Stores _ _ Visit)
ltac:(intros q v Edge;inversion Edge)ltac:(intros f args bd ls rt Here;contradiction)
None t Run Logic.I).
+ destruct o as[[dst handler]|];try discriminate Atomic.
destruct dst,handler;try discriminate Atomic.
apply Bool.negb_true_iff in Atomic.
refine(resumable_memory_step a (Call(Some(None,None))m l)u eq_refl eq_refl
(Stores _ _ Visit) _ _ None t Run Logic.I).
* intros q v Edge;inversion Edge.
* intros f args bd ls rt Here Entry.
exact(Calls _ _ f args bd ls rt Visit Here
ltac:(destruct Here as[-> _];intro Eq;rewrite(proj2(bool_decide_spec _)Eq)in Atomic;discriminate Atomic)
Entry).
- intros key sh f args tail u bd ls rt value mid Visit Alloc Entry Run.
apply bool_decide_spec in Alloc;subst f.
exact(Calls _ _ (strlit "alloc")args bd ls rt Visit (conj eq_refl eq_refl)
ltac:(discriminate)Entry _ _ Run Logic.I).
Qed.

Import Qz18bf Qz18bd Qz172f Qz3dc Qzde Qz172e.

Theorem transfer_append_layout input ctxt initial k en ev a:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let start:=set_clock k initial in
code start=guest_table ->reached Qz1e.entry_call start prologue en ->
frame_record ev ->fresh_logs_above en ev a ->scratchStart<=w2n a ->
(forall cell,w2n a<w2n cell ->transfer_call_frame en cell) ->
forall site s xs,reached prologue en site s ->calls_here site(strlit "log_append")xs ->
fresh_logs_above s ev a.
Proof.
intros D start Code Root Record Fresh Above Transfer.
refine(transfer_append_from_log_fields input ctxt initial k en ev a
D Code Root Record Fresh Above Transfer _).
intros entry log p s cell Visit Log Fits High Path Mark.
pose proof(path_code _ _ Code _ _ Visit)as Ce.
pose proof(emitter_payload_append_is_plain entry s p Ce Path Mark)as Append.
assert(Suffix:emitter_payload_suffix=emit_suffix)by reflexivity.
rewrite Suffix in Visit,Path.
exact(emit_suffix_prefix_keeps_cell input ctxt initial k Qz1e.entry_call start entry log cell p s
D (reached_root _ _)Visit Ce Log Fits High Path Append).
Qed.
End Qz18c0.

Module Qz18c1.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz3 Qz5 Qz1 Qz2c8 Qz2b5 Qz17b Qz2c Qz899 Qz8b0 Qz378 Qz101d Qzde Qz4a Qzd4 Qz8b1 Qz8b5 Qz1bd Qz1da Qz1a9 Qz1b3 Qz81 Qz54.
Open Scope N_scope.
Import Parameters.
Import Qzd65 Qzd66 Qzddd Qz18 ProtectedGlobal Qz159 Qze3.
Import Qzdde Qz3c8.
Import Qze66 Qz4c0 Qz4b7 Qzd4 Qz4a.
Import Qze67 Qze6a Qze68 Qz479 Qz31e Qze50 Qzdf7 Qz2ac Qze1.
Import Qze6b Qz2ee Qz2c2 Qz1a9 Qze65 Qz10 Qzc Qz477.
Import Qze72 Qze6f.
Import Qzfc7 Qz4c4 Qz4c6 Qze73 Qz8b6 Qz2c8 Qz2b5 Qze71 Qze6c Qzf24 Qz60f Qzfd3 RunInvCont Qzfcc Qzfaf Qzf98 Qzfa1.
Import SiteEm Qzfd4 Qzfd1 Qz459 Qz458 Qz45c Qze82 Qz318 Qze78 Qzfd6 PlacedSites Qze8f Qze79 HandlerFam3 Qze8e Qzfd7 Qz17c Qzfc8 CoreSites2 Qzfa3 Qzfc3 Qze7a Qze7e Qze7d Qz1a8 Qzfc9 Qzfca Qze89 Qz473 Qz4f Qz63 Qz67 Qz2ef Qzc14 Qz4f9 Qz1010 Qzfb5 Qzfb4 Qzea Qzfab Qz8c Qz18e Qz190 Qz120 Qz4f5 Qzfbd Qzfbe Qzfbb Qzfbc Qz173 Qz55 Qzf9f Qzdd Qzdb Qzf9e Qzfa9 Qz149 Qz3d2 Qze77 Qz68 Qz1011 Qz1018 Qz1019 Qz101a Qz101c Qz418 Qz416 Qz414 Qz7 Qz378 Qz101d Qzfbf Qz1017 Qz17d Qz9d Qz100e Qz100f Qzfd5 Qzfcf CoreSites3 Qz4d Qz1c6 Qz100d Qz17b Qz101e Qz17a Qz97d.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import Qz101f Qz16f6 Qz101b Qz100f Qz100d Qz101e Qzfbb Qz1c6 Qz97d Qz2b5 Qz304.
Local Opaque guest_table guestAst evaluate dispatcher.
(* A bound call that continues normally or returns: the callee returned and the continuation ran from the bound state. *)
Lemma dcall_ret {F} k sh f args p(s t:state 64 F) r:evaluate(DecCall k sh f args p,s)=(r,t) ->(r=None \/exists v0,r=Some(panSem.Return v0)) ->
exists b ls rt v u z,Qz81.entry_call s f args b ls rt /\evaluate(b,set_locals ls(dec_clock s))=(Some(panSem.Return v),u) /\
evaluate(p,set_var k v(set_locals(locals s)u))=(r,z) /\memory t=memory z /\globals t=globals z /\code t=code z /\
(forall x,x<>k ->FLOOKUP(locals t)x=FLOOKUP(locals z)x).
Proof.
intros E Rr;rewrite evaluate_eqn in E;cbn [evaluate_body] in E.
destruct(extra.OPT_MMAP _ _) as [vs|] eqn:A in E;[|injection E as <- _;destruct Rr as[Q|(v0 & Q)];discriminate Q].
destruct(lookup_code _ _ _) as [[b [ls rt]]|] eqn:L in E;[|injection E as <- _;destruct Rr as[Q|(v0 & Q)];discriminate Q].
destruct(clock s=?0) eqn:Tick in E;[injection E as <- _;destruct Rr as[Q|(v0 & Q)];discriminate Q|apply N.eqb_neq in Tick];rewrite fix_clock_evaluate in E.
assert(Enter:Qz81.entry_call s f args b ls rt) by(exists vs;auto).
destruct(evaluate(b,_)) as [[res|] u] eqn:B in E;[destruct res as [| | | |v|tag exn|evt]|];
try solve[injection E as <- _;destruct Rr as[Q|(v0 & Q)];discriminate Q].
- destruct(_ && _)%bool eqn:Sh in E;[|injection E as <- _;destruct Rr as[Q|(v0 & Q)];discriminate Q].
lazymatch type of E with context[evaluate(p,?st)]=>destruct(evaluate(p,st))as[o z]eqn:P in E end;injection E as <- <-.
exists b,ls,rt,v,u,z;repeat split;try assumption;try reflexivity.
intros x Nx;cbn[set_locals locals];unfold res_var;destruct(FLOOKUP(locals s)k);
[rewrite FLOOKUP_UPDATE|rewrite DOMSUB_FLOOKUP_THM];destruct(decide(k=x));congruence.
Qed.
Lemma loc_addr {F}(s:state 64 F) k p off:FLOOKUP(locals s)k=Some(ValWord p) ->
eval s(Op asm.Add[Var Local k;Const(n2w off)])=Some(ValWord(p+n2w off)%w).
Proof. intro P;cbn[eval extra.OPT_MMAP];rewrite P;cbn;rewrite ?(proj1 WORD_ADD_0);reflexivity. Qed.
Lemma loc_load {F}(s:state 64 F) k p off v c:FLOOKUP(locals s)k=Some(ValWord p) ->
eval s(panLang.Load One(Op asm.Add[Var Local k;Const(n2w off)]))=Some v ->gas_cell s p off=panSem.Word c ->v=ValWord c.
Proof.
intros P E Cell;destruct(load_scalar_word _ _ _ _(loc_addr s k p off P)E)as(x & -> & M).
change(gas_cell s p off=panSem.Word x)in M;rewrite Cell in M;injection M as ->;reflexivity.
Qed.
(* A word store to a local base plus offset keeps every other word. *)
Lemma loc_store {F} k off ve(s t:state 64 F) r(p a:word 64):evaluate(panLang.Store(Op asm.Add[Var Local k;Const(n2w off)])ve,s)=(r,t) ->
FLOOKUP(locals s)k=Some(ValWord p) ->(forall v,eval s ve=Some v ->exists w,v=ValWord w) ->a<>(p+n2w off)%w ->
(r=Some Error \/r=None) /\memory t a=memory s a /\locals t=locals s /\globals t=globals s /\code t=code s.
Proof.
intros E P Vw Ne;destruct(store_step _ _ _ _ _ E)as[(-> & ->)|(-> & dst & v & m & D & V & M & ->)];
[split;[left;reflexivity|repeat split]|].
split;[right;reflexivity|].
rewrite(loc_addr s k p off P)in D;injection D as <-.
destruct(Vw v V)as(w & ->).
cbn[memory set_memory locals globals code];repeat split;try reflexivity.
assert(Mi:misses_words a(p+n2w off)%w(flatten(ValWord w)))by(cbn;split;[exact Ne|exact I]).
exact(misses_words_sound _ _ _ _ _ _ Mi M).
Qed.
(* lst_push keeps every word below the heap pointer that misses its 24-byte list header: a grown buffer is a fresh alloc block. *)
Theorem lst_push_keep {F}(s t:state 64 F)(lw ew bw nw cw hp a:word 64) ret:code s=guest_table ->
FLOOKUP(locals s)(strlit "l")=Some(ValWord lw) ->FLOOKUP(locals s)(strlit "esz")=Some(ValWord ew) ->
gas_cell s lw 0=panSem.Word bw ->gas_cell s lw 8=panSem.Word nw ->gas_cell s lw 16=panSem.Word cw ->
w2n lw+24<dimword 64 ->w2n nw<=w2n cw ->w2n ew*(2*w2n cw)+32<dimword 64 ->
FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->w2n hp<=scratchStart ->
w2n a+8<=w2n hp ->(w2n a+8<=w2n lw \/w2n lw+24<=w2n a) ->
evaluate(function_body guestFn_lst_push,s)=(Some(panSem.Return ret),t) ->memory t a=memory s a.
Proof.
intros C Ll Le C0 C8 C16 Lfit Ncap Sfit Hp Hpl Ha Away E.
assert(Dw:dimword 64=18446744073709551616)by reflexivity.
assert(Ne:forall off,off<24 ->a<>(lw+n2w off)%w).
{ intros off O Eq;apply(f_equal w2n)in Eq;rewrite frame_slot_offset in Eq by lia;lia. }
unfold function_body in E;cbn[guestFn_lst_push body]in E.
destruct(returned_decl _ _ _ _ _ _ _ E)as(nv & u1 & Env & E3 & ->).
pose proof(loc_load _ _ lw 8 nv nw Ll Env C8)as ->.
destruct(returned_decl _ _ _ _ _ _ _ E3)as(cv & u2 & Ecv & E4 & ->).
assert(Ll1:FLOOKUP(locals(set_var(strlit "n")(ValWord nw)s))(strlit "l")=Some(ValWord lw))by(rewrite setv_other by discriminate;exact Ll).
pose proof(loc_load _ _ lw 16 cv cw Ll1 Ecv C16)as ->.
cbn[memory set_locals].
set(x2:=set_var(strlit "cap")(ValWord cw)(set_var(strlit "n")(ValWord nw)s))in E4.
assert(Ll2:FLOOKUP(locals x2)(strlit "l")=Some(ValWord lw))by(unfold x2;rewrite !setv_other by discriminate;exact Ll).
assert(Le2:FLOOKUP(locals x2)(strlit "esz")=Some(ValWord ew))by(unfold x2;rewrite !setv_other by discriminate;exact Le).
assert(Ln2:FLOOKUP(locals x2)(strlit "n")=Some(ValWord nw))by(unfold x2;rewrite setv_other by discriminate;exact(setv_here _ _ _)).
assert(Lc2:FLOOKUP(locals x2)(strlit "cap")=Some(ValWord cw))by exact(setv_here _ _ _).
assert(C2:code x2=guest_table)by exact C.
assert(Hp2:FLOOKUP(globals x2)(strlit "heap_ptr")=Some(ValWord hp))by exact Hp.
eapply returning_sequence in E4;[|vm_compute;reflexivity];destruct E4 as(w & E5 & E6).
assert(Inv:memory w a=memory s a /\code w=guest_table /\FLOOKUP(locals w)(strlit "l")=Some(ValWord lw) /\
FLOOKUP(locals w)(strlit "n")=Some(ValWord nw) /\FLOOKUP(locals w)(strlit "esz")=Some(ValWord ew)).
{ destruct(ifskip_none _ _ _ _ E5)as(g2 & G2 & [(Nz2 & Et)|(Z2 & ->)]);[|repeat split;assumption].
destruct(dcall_ret _ _ _ _ _ _ _ _ Et(or_introl eq_refl))as(ba & lsa & rta & va & za & z1 & Ena & Eba & Ecn & Mw & Gw & Cw & Lw).
set(bytes:=(ew*cw*n2w 2)%w).
assert(Ar:extra.OPT_MMAP(eval x2)[Panop Mul[Panop Mul[Var Local(strlit "esz");Var Local(strlit "cap")];Const(n2w 2)]]=Some[ValWord bytes]).
{ cbn[extra.OPT_MMAP eval];rewrite Le2,Lc2;reflexivity. }
destruct(alloc_dest_region x2 za _ ba lsa rta bytes va(w2n hp)C2 Ena Ar(ex_intro _ hp(conj Hp2(conj(N.le_refl _)Hpl)))Eba)as(pp & -> & Fl & Bd).
assert(Dal:FLOOKUP guest_table(strlit "alloc")=Some([(strlit "n",One)],(function_body guestFn_alloc,One)))by(vm_compute;reflexivity).
destruct(entry_locals x2 _ _ ba lsa rta _ _ _ _ C2 Dal Ena Ar)as(-> & ->).
lazymatch type of Eba with evaluate(_,?en)=_=>
destruct(heap_alloc_return en za bytes(ValWord pp)(C2:code en=guest_table)
ltac:(unfold has_word;cbn[set_locals locals ZIP MAP fst];rewrite FLOOKUP_FUPDATE_LIST;reflexivity)Eba)
as(hq & _ & _ & _ & _ & Mza & Gza) end.
set(m1:=set_var(strlit "np")(ValWord pp)(set_locals(locals x2)za))in Ecn.
assert(Lm:forall k,k<>strlit "np" ->FLOOKUP(locals m1)k=FLOOKUP(locals x2)k)by(intros k Nk;unfold m1;rewrite setv_other by(intro Q;apply Nk;exact(eq_sym Q));reflexivity).
assert(Ldm:FLOOKUP(locals m1)(strlit "np")=Some(ValWord pp))by exact(setv_here _ _ _).
assert(Mm1:memory m1=memory x2)by(unfold m1;cbn[memory set_var set_locals];exact Mza).
assert(Cm1:code m1=guest_table)by(unfold m1;cbn[code set_var set_locals];rewrite(evaluate_code_invariant _ _ _ _ Eba);exact C2).
destruct(seq_none _ _ _ _ Ecn)as(m2 & Emc & Est).
destruct(call_none _ _ _ _ Emc)as(bm & lsm & rtm & vm & zm & Enm & Ebm & ->).
assert(Bfit:w2n(ew*nw)%w=w2n ew*w2n nw /\w2n bytes=w2n ew*w2n cw*2).
{ unfold bytes;split;rewrite ?word_mul_n2w_w2n || idtac;unfold word_mul;rewrite ?w2n_n2w;
rewrite ?N.mod_small;try lia;change(w2n(n2w 2:word 64))with 2;rewrite ?w2n_n2w,?N.mod_small;nia. }
assert(Av:memcpy_avoids m1[Var Local(strlit "np");panLang.Load One(Op asm.Add[Var Local(strlit "l");Const(n2w 0)]);
Panop Mul[Var Local(strlit "esz");Var Local(strlit "n")]]a).
{ intros d0 s0 n0 A;destruct(mmap3 _ _ _ _ _ _ _ A)as(A1 & _ & A3).
cbn[eval extra.OPT_MMAP]in A1,A3;rewrite Ldm in A1;rewrite(Lm(strlit "esz")),(Lm(strlit "n"))in A3 by discriminate;rewrite Le2,Ln2 in A3;injection A1 as <-;cbn in A3;injection A3 as <-.
destruct Bfit as(B1 & B2);rewrite B1;rewrite B2 in Bd;change scratchStart with 2952790016 in *;rewrite Dw in *.
assert(Mle:w2n ew*w2n nw<=w2n ew*w2n cw)by(apply N.mul_le_mono_l;exact Ncap).
split;[lia|split;[lia|left;lia]]. }
pose proof(mc_keep m1 zm _ bm lsm rtm _ a Cm1 Enm Av Ebm)as Mz.
set(m3:=set_locals(locals m1)zm)in Est.
assert(Lm3:forall k,FLOOKUP(locals m3)k=FLOOKUP(locals m1)k)by(intros;reflexivity).
destruct(seq_none _ _ _ _ Est)as(m4 & Es1 & Es2).
destruct(loc_store _ 0 _ _ _ _ lw a Es1 ltac:(rewrite Lm3,Lm by discriminate;exact Ll2)(vw_local _ _ _ ltac:(rewrite Lm3;exact Ldm))(Ne 0 ltac:(lia)))
as(_ & M4 & L4 & G4 & C4).
destruct(loc_store _ 16 _ _ _ _ lw a Es2 ltac:(rewrite L4,Lm3,Lm by discriminate;exact Ll2)
ltac:(intros v V;cbn[eval extra.OPT_MMAP]in V;rewrite L4,Lm3,(Lm(strlit "cap"))in V by discriminate;rewrite Lc2 in V;cbn in V;injection V as <-;eexists;reflexivity)(Ne 16 ltac:(lia)))
as(_ & M5 & L5 & G5 & C5).
split;[rewrite Mw,M5,M4;unfold m3;cbn[memory set_locals];rewrite Mz,Mm1;reflexivity|].
split;[rewrite Cw,C5,C4;unfold m3;cbn[code set_locals];rewrite(evaluate_code_invariant _ _ _ _ Ebm);exact Cm1|].
repeat split;rewrite Lw by discriminate;rewrite L5,L4,Lm3,Lm by discriminate;assumption. }
destruct Inv as(Mw & Cw & Llw & Lnw & Lew).
destruct(seq_some _ _ _ _ _ E6)as[Es|(m4 & Es & Er)];
[destruct(loc_store _ 8 _ _ _ _ lw a Es Llw ltac:(intros v V;cbn[eval extra.OPT_MMAP]in V;rewrite Lnw in V;cbn in V;injection V as <-;eexists;reflexivity)(Ne 8 ltac:(lia)))as[[Q|Q]_];discriminate Q|].
destruct(loc_store _ 8 _ _ _ _ lw a Es Llw ltac:(intros v V;cbn[eval extra.OPT_MMAP]in V;rewrite Lnw in V;cbn in V;injection V as <-;eexists;reflexivity)(Ne 8 ltac:(lia)))as(_ & M4 & _).
destruct(return_mem _ _ _ _ Er)as(Mt & _);rewrite Mt,M4;exact Mw.
Qed.
Lemma mul_small(a b:word 64):w2n a*w2n b<dimword 64 ->w2n(a*b)%w=w2n a*w2n b.
Proof. intro B;unfold word_mul;rewrite w2n_n2w;apply N.mod_small,B. Qed.
Lemma bytes_w2n(ew cw:word 64):w2n ew*(2*w2n cw)+32<dimword 64 ->w2n(ew*cw*n2w 2)%w=w2n ew*w2n cw*2.
Proof.
intro Fit;assert(P1:w2n ew*w2n cw<dimword 64)by nia.
rewrite mul_small;rewrite(mul_small ew cw P1);[change(w2n(n2w 2:word 64))with 2;reflexivity|change(w2n(n2w 2:word 64))with 2;nia].
Qed.
Lemma add2_eval {F}(s:state 64 F) e1 e2 v:eval s(Op asm.Add[e1;e2])=Some v ->
exists w1 w2,eval s e1=Some(ValWord w1) /\eval s e2=Some(ValWord w2) /\v=ValWord(w1+w2)%w.
Proof.
cbn[eval extra.OPT_MMAP];destruct(eval s e1)as[[[w1]| |]|];destruct(eval s e2)as[[[w2]| |]|];cbn;intro H;try discriminate H.
injection H as <-;exists w1,w2;repeat split;rewrite ?(proj1 WORD_ADD_0);reflexivity.
Qed.
Lemma return_value {F} ex(s t:state 64 F) v:evaluate(panLang.Return ex,s)=(Some(panSem.Return v),t) ->eval s ex=Some v /\globals t=globals s.
Proof.
intro E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s ex)as[w|]eqn:W;[|discriminate E].
repeat(match type of E with context[if ?c then _ else _]=>destruct c end);try discriminate E;injection E as <- <-;split;reflexivity.
Qed.
(* lst_push returns base+n*esz, where base is the old buffer (and n<cap) or a fresh block at or above the heap pointer;
   the heap pointer only grows. *)
Theorem lst_push_out {F}(s t:state 64 F)(lw ew bw nw cw hp:word 64) ret:code s=guest_table ->
FLOOKUP(locals s)(strlit "l")=Some(ValWord lw) ->FLOOKUP(locals s)(strlit "esz")=Some(ValWord ew) ->
gas_cell s lw 0=panSem.Word bw ->gas_cell s lw 8=panSem.Word nw ->gas_cell s lw 16=panSem.Word cw ->
w2n lw+24<dimword 64 ->w2n nw<=w2n cw ->w2n ew*(2*w2n cw)+32<dimword 64 ->
FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->aligned 3 hp ->w2n hp<=w2n heap_limit ->
evaluate(function_body guestFn_lst_push,s)=(Some(panSem.Return ret),t) ->
heap_grown t hp /\exists base,ret=ValWord(base+nw*ew)%w /\
((base=bw /\w2n nw<w2n cw) \/(w2n hp<=w2n base /\w2n base+w2n ew*w2n cw*2<=w2n heap_limit)).
Proof.
intros C Ll Le C0 C8 C16 Lfit Ncap Sfit Hp Al Hl E.
assert(Dw:dimword 64=18446744073709551616)by reflexivity.
assert(Here:forall x:state 64 F,FLOOKUP(globals x)(strlit "heap_ptr")=Some(ValWord hp) ->heap_grown x hp)
by(intros x Hx;exists hp;repeat split;[exact Hx|exact Al|lia|exact Hl]).
assert(St:forall de ve(x y:state 64 F) r,evaluate(panLang.Store de ve,x)=(r,y) ->globals y=globals x)
by(intros de ve x y r Es;destruct(store_step _ _ _ _ _ Es)as[(_ & ->)|(_ & d0 & v0 & m0 & _ & _ & _ & ->)];reflexivity).
assert(Ne:forall off,off<24 ->forall o2,o2<24 ->off<>o2 ->(lw+n2w off)%w<>(lw+n2w o2)%w).
{ intros off O o2 O2 D Eq;apply(f_equal w2n)in Eq;rewrite!frame_slot_offset in Eq by lia;lia. }
unfold function_body in E;cbn[guestFn_lst_push body]in E.
destruct(returned_decl _ _ _ _ _ _ _ E)as(nv & u1 & Env & E3 & ->).
pose proof(loc_load _ _ lw 8 nv nw Ll Env C8)as ->.
destruct(returned_decl _ _ _ _ _ _ _ E3)as(cv & u2 & Ecv & E4 & ->).
assert(Ll1:FLOOKUP(locals(set_var(strlit "n")(ValWord nw)s))(strlit "l")=Some(ValWord lw))by(rewrite setv_other by discriminate;exact Ll).
pose proof(loc_load _ _ lw 16 cv cw Ll1 Ecv C16)as ->.
cbn[globals set_locals].
set(x2:=set_var(strlit "cap")(ValWord cw)(set_var(strlit "n")(ValWord nw)s))in E4.
assert(Ll2:FLOOKUP(locals x2)(strlit "l")=Some(ValWord lw))by(unfold x2;rewrite !setv_other by discriminate;exact Ll).
assert(Le2:FLOOKUP(locals x2)(strlit "esz")=Some(ValWord ew))by(unfold x2;rewrite !setv_other by discriminate;exact Le).
assert(Ln2:FLOOKUP(locals x2)(strlit "n")=Some(ValWord nw))by(unfold x2;rewrite setv_other by discriminate;exact(setv_here _ _ _)).
assert(Lc2:FLOOKUP(locals x2)(strlit "cap")=Some(ValWord cw))by exact(setv_here _ _ _).
assert(C2:code x2=guest_table)by exact C.
assert(Hp2:FLOOKUP(globals x2)(strlit "heap_ptr")=Some(ValWord hp))by exact Hp.
eapply returning_sequence in E4;[|vm_compute;reflexivity];destruct E4 as(w & E5 & E6).
assert(Inv:heap_grown w hp /\code w=guest_table /\FLOOKUP(locals w)(strlit "l")=Some(ValWord lw) /\
FLOOKUP(locals w)(strlit "n")=Some(ValWord nw) /\FLOOKUP(locals w)(strlit "esz")=Some(ValWord ew) /\
exists base,gas_cell w lw 0=panSem.Word base /\((base=bw /\w2n nw<w2n cw) \/(w2n hp<=w2n base /\w2n base+w2n ew*w2n cw*2<=w2n heap_limit))).
{ destruct(ifskip_none _ _ _ _ E5)as(g2 & G2 & [(Nz2 & Et)|(Z2 & ->)]);rewrite(cmp_eval _ _ _ _ nw cw Ln2 Lc2)in G2;injection G2 as G2.
2:{ assert(Lt:w2n nw<w2n cw).
{ destruct(nw <+ cw)%w eqn:Q;[exact(proj1(WORD_LO nw cw)Q)|exfalso].
cbn in G2;rewrite Z2 in G2;apply(f_equal w2n)in G2;vm_compute in G2;discriminate G2. }
split;[exact(Here x2 Hp2)|repeat split;try assumption].
exists bw;split;[exact C0|left;split;[reflexivity|exact Lt]]. }
destruct(dcall_ret _ _ _ _ _ _ _ _ Et(or_introl eq_refl))as(ba & lsa & rta & va & za & z1 & Ena & Eba & Ecn & Mw & Gw & Cw & Lw).
set(bytes:=(ew*cw*n2w 2)%w).
assert(Ar:extra.OPT_MMAP(eval x2)[Panop Mul[Panop Mul[Var Local(strlit "esz");Var Local(strlit "cap")];Const(n2w 2)]]=Some[ValWord bytes]).
{ cbn[extra.OPT_MMAP eval];rewrite Le2,Lc2;reflexivity. }
assert(Dal:FLOOKUP guest_table(strlit "alloc")=Some([(strlit "n",One)],(function_body guestFn_alloc,One)))by(vm_compute;reflexivity).
destruct(alloc_dest_region x2 za _ ba lsa rta bytes va(w2n hp)C2 Ena Ar(ex_intro _ hp(conj Hp2(conj(N.le_refl _)Hl)))Eba)as(pp & -> & Fl & Bd).
destruct(entry_locals x2 _ _ ba lsa rta _ _ _ _ C2 Dal Ena Ar)as(-> & ->).
lazymatch type of Eba with evaluate(_,?en)=_=>
destruct(heap_alloc_return en za bytes(ValWord pp)(C2:code en=guest_table)
ltac:(unfold has_word;cbn[set_locals locals ZIP MAP fst];rewrite FLOOKUP_FUPDATE_LIST;reflexivity)Eba)
as(hq & Pq & Room & Upper & _ & Mza & Gza) end.
change(FLOOKUP(globals x2)(strlit "heap_ptr")=Some(ValWord hq))in Pq;rewrite Hp2 in Pq;injection Pq as <-.
set(m1:=set_var(strlit "np")(ValWord pp)(set_locals(locals x2)za))in Ecn.
assert(Lm:forall k,k<>strlit "np" ->FLOOKUP(locals m1)k=FLOOKUP(locals x2)k)by(intros k Nk;unfold m1;rewrite setv_other by(intro Q;apply Nk;exact(eq_sym Q));reflexivity).
assert(Ldm:FLOOKUP(locals m1)(strlit "np")=Some(ValWord pp))by exact(setv_here _ _ _).
assert(Cm1:code m1=guest_table)by(unfold m1;cbn[code set_var set_locals];rewrite(evaluate_code_invariant _ _ _ _ Eba);exact C2).
destruct(seq_none _ _ _ _ Ecn)as(m2 & Emc & Est).
destruct(call_none _ _ _ _ Emc)as(bm & lsm & rtm & vm & zm & Enm & Ebm & ->).
assert(Pk:preserves_key(strlit "heap_ptr")7(strlit "memcpy")=true)by(vm_compute;reflexivity).
pose proof Enm as(vsm & _ & Lkm & _);rewrite Cm1 in Lkm.
pose proof(preserves_key_sound(strlit "heap_ptr")7(strlit "memcpy")Pk vsm _ _ _ Lkm(set_locals lsm(dec_clock m1))zm _ Cm1 Ebm)as Kz.
set(m3:=set_locals(locals m1)zm)in Est.
destruct(seq_none _ _ _ _ Est)as(m4 & Es1 & Es2).
assert(Ll3:FLOOKUP(locals m3)(strlit "l")=Some(ValWord lw))by(unfold m3;cbn[locals set_locals];rewrite Lm by discriminate;exact Ll2).
destruct(store_step _ _ _ _ _ Es1)as[(Q & _)|(_ & d1 & v1 & mm1 & D1 & V1 & M1 & ->)];[discriminate Q|].
rewrite(loc_addr m3 _ lw 0 Ll3)in D1;injection D1 as <-.
cbn[eval]in V1;unfold m3 in V1;cbn[locals set_locals]in V1;rewrite Ldm in V1;injection V1 as <-.
destruct(store_step _ _ _ _ _ Es2)as[(Q & _)|(_ & d2 & v2 & mm2 & D2 & V2 & M2 & ->)];[discriminate Q|].
rewrite(loc_addr(set_memory mm1 m3)_ lw 16 Ll3)in D2;injection D2 as <-.
split.
- exists(heap_next hp bytes);split;[|split;[unfold heap_next;apply aligned_align|split;[pose proof(Room Hl);lia|exact Upper]]].
rewrite Gw;cbn[globals set_memory];unfold m3;cbn[globals set_locals];rewrite Kz;unfold m1;cbn[globals set_var set_locals];
change(FLOOKUP(globals(set_locals(locals x2)za))(strlit "heap_ptr")=Some(ValWord(heap_next hp bytes)));cbn[globals set_locals];
rewrite Gza,FLOOKUP_UPDATE;destruct(decide _)as[_|Nq];[reflexivity|exfalso;exact(Nq eq_refl)].
- split;[rewrite Cw;cbn[code set_memory];exact Cm1 || (unfold m3;cbn[code set_locals];rewrite(evaluate_code_invariant _ _ _ _ Ebm);exact Cm1)|].
repeat split;try(rewrite Lw by discriminate;cbn[locals set_memory];unfold m3;cbn[locals set_locals];rewrite Lm by discriminate;assumption).
exists pp;split.
+ unfold gas_cell;rewrite Mw;cbn[memory set_memory].
assert(Mi:misses_words(lw+n2w 0)%w(lw+n2w 16)%w(flatten v2)).
{ destruct(store_step _ _ _ _ _ Es2)as[(Q & _)|_];[discriminate Q|].
cbn[eval extra.OPT_MMAP]in V2;unfold m3 in V2;cbn[locals set_locals set_memory]in V2;rewrite(Lm(strlit "cap"))in V2 by discriminate;rewrite Lc2 in V2;cbn in V2;injection V2 as <-.
cbn;split;[apply(Ne 0 ltac:(lia)16 ltac:(lia));discriminate|exact I]. }
rewrite(misses_words_sound _ _ _ _ _ _ Mi M2).
exact(store_one _ _ _ _ _ M1).
+ right;split;[exact Fl|].
assert(Bw:w2n bytes=w2n ew*w2n cw*2)by exact(bytes_w2n ew cw Sfit).
change scratchStart with(w2n heap_limit)in Bd;lia. }
destruct Inv as((h1 & H1 & A1 & L1 & U1) & Cw & Llw & Lnw & Lew & base & Cb & Base).
destruct(seq_some _ _ _ _ _ E6)as[Es|(m4 & Es & Er)];[destruct(store_step _ _ _ _ _ Es)as[(Q & _)|(Q & _)];discriminate Q|].
destruct(store_step _ _ _ _ _ Es)as[(Q & _)|(_ & d1 & v1 & mm1 & D1 & V1 & M1 & ->)];[discriminate Q|].
rewrite(loc_addr w _ lw 8 Llw)in D1;injection D1 as <-.
destruct(return_value _ _ _ _ Er)as(Rv & Gr).
split.
- exists h1;split;[|exact(conj A1(conj L1 U1))].
cbn[globals set_locals];rewrite Gr;cbn[globals set_memory];exact H1.
- exists base;split;[|exact Base].
destruct(add2_eval _ _ _ _ Rv)as(w1 & w2 & E1 & E2 & ->).
destruct(load_scalar_word _ _ _ _(loc_addr(set_memory mm1 w)_ lw 0 Llw)E1)as(x & Ex & Mx);injection Ex as <-.
cbn[memory set_memory]in Mx.
assert(Mi:misses_words(lw+n2w 0)%w(lw+n2w 8)%w(flatten v1)).
{ cbn[eval extra.OPT_MMAP]in V1;rewrite Lnw in V1;cbn in V1;injection V1 as <-.
cbn;split;[apply(Ne 0 ltac:(lia)8 ltac:(lia));discriminate|exact I]. }
rewrite(misses_words_sound _ _ _ _ _ _ Mi M1)in Mx.
change(gas_cell w lw 0=panSem.Word w1)in Mx;rewrite Cb in Mx;injection Mx as <-.
cbn[eval extra.OPT_MMAP locals set_memory]in E2;rewrite Lnw,Lew in E2;cbn in E2;injection E2 as <-.
reflexivity.
Qed.
Import Qz167d Qz16b5 Qz16b4 Qz1720 Qze97 Qz1ba Qzd52 Qz17c Qz1011 Qz670 Qz159.
Definition logapp_allow f:=existsb(fun g=>bool_decide(f=g))(List.map strlit["lst_push";"alloc";"memcpy";"trap_with"]).


Theorem log_append_footprint {F}(s t:state 64 F)(ew lw bw nw cw lg hp:word 64) ret:
mapped s ->heap_ptr_at s hp ->aligned 3 hp ->w2n hp<=w2n heap_limit ->
FLOOKUP(locals s)(strlit "e")=Some(ValWord ew) ->FLOOKUP(locals s)(strlit "log")=Some(ValWord lg) ->gas_cell s ew 88=panSem.Word lw ->
gas_cell s lw 0=panSem.Word bw ->gas_cell s lw 8=panSem.Word nw ->gas_cell s lw 16=panSem.Word cw ->
w2n lw+24<dimword 64 ->w2n nw<=w2n cw ->8*(2*w2n cw)+32<dimword 64 ->w2n bw+8*w2n cw<dimword 64 ->
evaluate(function_body guestFn_log_append,s)=(Some(panSem.Return ret),t) ->
exists stop,heap_ptr_at t stop /\aligned 3 stop /\w2n hp<=w2n stop<=w2n heap_limit /\
forall a,w2n a+8<=w2n hp ->(w2n a+8<=w2n lw \/w2n lw+24<=w2n a) ->
(w2n a+8<=w2n bw \/w2n bw+8*w2n cw<=w2n a) ->memory t a=memory s a.
Proof.
intros M Hp Al Lim Le Lg C88 C0 C8 C16 Lfit Ncap Sfit Bfit Run.
assert(Dw:dimword 64=18446744073709551616)by reflexivity.
unfold function_body in Run;cbn[guestFn_log_append body]in Run.
destruct(dcall_ret _ _ _ _ _ _ _ _ Run(or_intror(ex_intro _ ret eq_refl)))as(bp & lsp & rtp & v & u & z & Enp & Ebp & Ecn & Mt & Gt & Ct & _).
assert(Ar:extra.OPT_MMAP(eval s)[panLang.Load One(Op asm.Add[Var Local(strlit "e");Const(n2w 88)]);Const(n2w 8)]=Some[ValWord lw;ValWord(n2w 8)]).
{ pose proof Enp as(vs & A & _).
cbn[extra.OPT_MMAP]in A|-*.
destruct(eval s(panLang.Load One(Op asm.Add[Var Local(strlit "e");Const(n2w 88)])))as[x|]eqn:X;[|discriminate A].
rewrite(loc_load s _ ew 88 x lw Le X C88);reflexivity. }
assert(Dl:FLOOKUP guest_table(strlit "lst_push")=Some([(strlit "l",One);(strlit "esz",One)],(function_body guestFn_lst_push,One)))by(vm_compute;reflexivity).
destruct(entry_locals s _ _ bp lsp rtp _ _ _ _(proj1 M)Dl Enp Ar)as(-> & ->).
lazymatch type of Ebp with evaluate(_,?en0)=_=>set(en:=en0)in Ebp end.
assert(Cen:code en=guest_table)by exact(proj1 M).
assert(Lle:FLOOKUP(locals en)(strlit "l")=Some(ValWord lw))by(unfold en;cbn[set_locals locals ZIP MAP fst];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(Lee:FLOOKUP(locals en)(strlit "esz")=Some(ValWord(n2w 8)))by(unfold en;cbn[set_locals locals ZIP MAP fst];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(Sf8:w2n(n2w 8:word 64)*(2*w2n cw)+32<dimword 64)by(change(w2n(n2w 8:word 64))with 8;exact Sfit).
assert(Hpe:FLOOKUP(globals en)(strlit "heap_ptr")=Some(ValWord hp))by exact Hp.
destruct(lst_push_out en u lw(n2w 8)bw nw cw hp v Cen Lle Lee C0 C8 C16 Lfit Ncap Sf8 Hpe Al Lim Ebp)as((stop & Pu & As & Lo & Hi) & base & -> & Base).
set(m:=set_var(strlit "slot")(ValWord(base+nw*n2w 8)%w)(set_locals(locals s)u))in Ecn.
destruct(seq_some _ _ _ _ _ Ecn)as[Es|(m4 & Es & Er)];[destruct(store_step _ _ _ _ _ Es)as[(Q & _)|(Q & _)];discriminate Q|].
destruct(store_step _ _ _ _ _ Es)as[(Q & _)|(_ & dst & vv & mm & D & V & Mm & ->)];[discriminate Q|].
cbn[eval]in D;unfold m in D;rewrite setv_here in D;injection D as <-.
cbn[eval]in V;unfold m in V;rewrite setv_other in V by discriminate;cbn[locals set_locals]in V;rewrite Lg in V;injection V as <-.
destruct(return_value _ _ _ _ Er)as(_ & Gr).
assert(Pt:heap_ptr_at t stop).
{ unfold heap_ptr_at;rewrite Gt,Gr;cbn[globals set_memory];unfold m;cbn[globals set_var set_locals];exact Pu. }
exists stop;split;[exact Pt|split;[exact As|split;[lia|]]];intros a Ba Ah Ab.
assert(Mu:memory u a=memory en a)by exact(lst_push_keep en u lw(n2w 8)bw nw cw hp a _ Cen Lle Lee C0 C8 C16 Lfit Ncap Sf8 Hpe
ltac:(change(w2n hp<=scratchStart)in Lim;exact Lim)Ba Ah Ebp).
assert(Slot:a<>(base+nw*n2w 8)%w).
{ intro Eq;apply(f_equal w2n)in Eq.
assert(Wm:w2n(nw*n2w 8)%w=w2n nw*8)by(rewrite mul_small;change(w2n(n2w 8:word 64))with 8;[reflexivity|lia]).
destruct Base as[(-> & Lt)|(Lb & Ub)].
- rewrite wadd in Eq by(rewrite Wm;lia);rewrite Wm in Eq;lia.
- change(w2n heap_limit)with scratchStart in Ub;change scratchStart with 2952790016 in *.
rewrite wadd in Eq by(rewrite Wm;lia);rewrite Wm in Eq;lia. }
assert(Mi:misses_words a(base+nw*n2w 8)%w(flatten(ValWord lg)))by(cbn;split;[exact Slot|exact I]).
destruct(return_mem _ _ _ _ Er)as(Mr & _);rewrite Mt,Mr;cbn[memory set_memory].
rewrite(misses_words_sound _ _ _ _ _ _ Mi Mm);unfold m;cbn[memory set_var set_locals];rewrite Mu;reflexivity.
Qed.

(* log_append keeps rollback_live, given that the frame's log list header and current buffer miss the witness footprint. *)
End Qz18c1.

Module Qz18c2.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qz18c1 Qz165a Qz15bf Qz17c Qz107e Qz4f Qz159 Qz18 Qz1e Qz5 Qz3 Qzd4 Qzde.
Open Scope N_scope.

Definition log_registered_keys:=[strlit "bs";strlit "ts";strlit "bal_accounts";builder_index_name false].
Example checked_log_registered_keys:forallb(fun key=>forallb(Qz17c.entry_ok key logapp_allow)(functions guestAst) &&
Qz17c.keeps_key key logapp_allow(function_body guestFn_log_append))log_registered_keys=true.
Proof. vm_compute;reflexivity. Qed.

Theorem registered_log_append {F}(s t:state 64 F)bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes
(watch:word 64->Prop)(ew lw bw nw cw lg hp:word 64)ret:
mapped s ->registered_heap s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes ->
heap_ptr_at s hp ->aligned 3 hp ->w2n hp<=w2n heap_limit ->
FLOOKUP(locals s)(strlit "e")=Some(ValWord ew) ->FLOOKUP(locals s)(strlit "log")=Some(ValWord lg) ->
gas_cell s ew 88=panSem.Word lw ->gas_cell s lw 0=panSem.Word bw ->gas_cell s lw 8=panSem.Word nw ->gas_cell s lw 16=panSem.Word cw ->
w2n lw+24<dimword 64 ->w2n nw<=w2n cw ->8*(2*w2n cw)+32<dimword 64 ->w2n bw+8*w2n cw<dimword 64 ->
(forall a,watch a ->w2n a+8<=w2n hp) ->
(forall a,registered_read_cell s bs tx msg dir hp owns a \/watch a ->
(w2n a+8<=w2n lw \/w2n lw+24<=w2n a) /\(w2n a+8<=w2n bw \/w2n bw+8*w2n cw<=w2n a)) ->
evaluate(function_body guestFn_log_append,s)=(Some(panSem.Return ret),t) ->
registered_heap t bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes /\forall a,watch a ->memory t a=memory s a.
Proof.
intros M Reg H Al Lim E L C88 C0 C8 C16 Fit Ncap Sfit Bfit Below Apart Run.
destruct(log_append_footprint s t ew lw bw nw cw lg hp ret M H Al Lim E L C88 C0 C8 C16 Fit Ncap Sfit Bfit Run)
as(stop & P & A & Grow & Keep).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
split.
- refine(registered_read_frame s bs tx msg fence first dir hp owns t pl rows n bo arr log buf ws floor packet bytes stop
M Reg H P A Grow _ Dom Byte _).
+ intros key In;pose proof(proj1(forallb_forall _ _) checked_log_registered_keys key In)as OK.
apply andb_true_iff in OK as(Closed & Check).
exact(Qz17c.run_keeps_key key logapp_allow Closed(_,s)(proj1 M)Check _ _ Run).
+ intros a R;destruct(Apart a(or_introl R))as(X & Y);exact(Keep a (registered_read_below s bs tx msg dir hp owns a R) X Y).
- intros a W;destruct(Apart a(or_intror W))as(X & Y);exact(Keep a (Below a W) X Y).
Qed.
End Qz18c2.

Module Qz18c3.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qz1437 Qz143c Qz102b Qzc08 Qzd5f Qze97 Qz670 Qz81 Qze1 Qze3 Qz54 Qz2ac Qz1 Qz159 Qz378 Qz165a Qz15bf Qz17c Qz107e Qz4f Qz18 Qz1e Qz5 Qz3 Qzd4 Qzde.
Open Scope N_scope.

Definition union_registered_keys:=[strlit "bs";strlit "ts";strlit "bal_accounts";builder_index_name false].
Example checked_union_registered_keys:forallb(fun key=>forallb(Qz17c.entry_ok key union_member)(functions guestAst) &&
Qz17c.keeps_key key union_member(function_body guestFn_htab_union_into))union_registered_keys=true.
Proof. vm_compute;reflexivity. Qed.

Theorem registered_child_union {F}(initial s t:state 64 F)bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes
(watch:word 64->Prop)(hp:word 64)regions pre dst post src rv:
mapped initial ->reached Qz1e.entry_call initial(function_body guestFn_htab_union_into)s ->
registered_heap s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes ->
heap_ptr_at s hp ->aligned 3 hp ->w2n hp<=w2n heap_limit ->
has_word s(strlit "src")(table_address src) ->has_word s(strlit "dst")(table_address dst) ->
List.In src(pre++post) ->table_bytes src=table_bytes dst ->List.NoDup(map table_address(pre++dst::post)) ->
(forall b len,regions b len ->88<=w2n b /\24<=len /\w2n b+len<=w2n hp) ->
instance_ready s hp dst ->reusable_instance_group s hp regions(pre++dst::post) ->
(forall a,registered_read_cell s bs tx msg dir hp owns a \/watch a ->
exists b len,other_segments regions(pre++post)b len /\contained_word b len a) ->
evaluate(function_body guestFn_htab_union_into,s)=(Some(panSem.Return rv),t) ->
registered_heap t bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes /\forall a,watch a ->memory t a=memory s a.
Proof.
intros M R Reg H A Lim S D In Width ND Fit Ready Group Cover Run.
destruct(mixed_ordered_union initial s t hp regions pre dst post src rv M R S D In Width ND Fit H A Lim Ready Group Run)
as(stop & arrays & P & Al & Grow & _ & _ & _ & Frame).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
pose proof(path_mapped _ _ _ _ M R)as Ms.
assert(Keep:forall a,registered_read_cell s bs tx msg dir hp owns a \/watch a ->memory t a=memory s a).
{ intros a C;destruct(Cover a C)as(b & len & Seg & Word);exact(Frame b len a Seg Word). }
split.
- refine(registered_read_frame s bs tx msg fence first dir hp owns t pl rows n bo arr log buf ws floor packet bytes stop
Ms Reg H P Al Grow _ Dom Byte (fun a X=>Keep a(or_introl X))).
intros key I;pose proof(proj1(forallb_forall _ _) checked_union_registered_keys key I)as OK.
apply andb_true_iff in OK as(Closed & Check).
exact(Qz17c.run_keeps_key key union_member Closed(_,s)(proj1 Ms)Check _ _ Run).
- intros a W;exact(Keep a(or_intror W)).
Qed.
End Qz18c3.

Module Qz18c4.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import list.
Import Parameters.
Import Qz2ef Qz8b1 Qz81 Qze1 Qz5 Qz3 Qz1710 Qz170f Qzde Qz4a Qz2c8 Qz18 ProtectedGlobal Qz17c Qze89 Qz123e Qz150a Qz4f5 Qz55 Qz1454 Qz64f Qz64e Qz1024 Qz1238 Qze7a Qz1231 Qze78 Qz3e4 Qz1010 Qz31e Qze3 Qz479 Qz17a Qz101f Qz473 Qzd4 Qz314.
Open Scope N_scope.
Import Qz1711 Qz15c3 Qz15bf Qz15c4 Qz1712 Qz54 Qz2ac Qz8b8 Qz477 Qz1.
Local Abbreviation success:= (function_body guestFn_incorporate_child_on_success).
Definition collection_writer f:=bool_decide(f=strlit "log_append") ||bool_decide(f=strlit "htab_union_into").
Definition success_writer f:=bool_decide(f=strlit "incorporate_child_on_error") ||collection_writer f.
Local Example success_layout_checked:
ep_bodyof(strlit "incorporate_child_on_success")=success /\
evm_quiet_fn(strlit "incorporate_child_on_success")=true /\leaves_active(strlit "incorporate_child_on_success")=true /\
ev_stores_fit(params(strlit "incorporate_child_on_success"))success=true /\
checked_frame_control frame_write success_writer success=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Local Opaque evaluate guest_table.
Section Merge.
Context {F:Type}(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(msg fence first packet:word 64)(bytes:N)(owns:word 64->N->Prop)(watch:word 64->Prop).
Local Abbreviation reg s:=(@registered_heap F s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes).
Local Abbreviation step:=(registered_frame_step bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns watch).
Definition collection_writer_sites(en:state 64 F) lower:=
forall q x f args p ls rt fin rv,lreach success en q x ->calls_here q f args ->collection_writer f=true ->
Qz81.entry_call x f args p ls rt ->let call:=set_locals ls(dec_clock x)in
evaluate(p,call)=(Some(panSem.Return rv),fin) ->lower<=clock fin ->step call fin.
Theorem registered_success_merge(x z:state 64 F) args p ls rt r ev lower:
mapped x ->owns packet bytes ->w2n msg+176<=w2n packet ->(forall a,watch a ->w2n a+8<=w2n packet) ->
active_child x ev ->frame_record ev ->Qz81.entry_call x(strlit "incorporate_child_on_success")args p ls rt ->
let call:=set_locals ls(dec_clock x)in collection_writer_sites call lower ->
evaluate(p,call)=(r,z) ->finish_or_error r ->lower<=clock z ->step call z.
Proof.
intros M Owned Room Before Ev Fr Enter en Children Run Flow Time Init.
destruct success_layout_checked as(Name & Quiet & Active & Fits & Checked).
pose proof(ep_entry_body x _ args p ls rt (proj1 M) Enter)as Name';rewrite Name in Name';subst p.
destruct(quiet_call_finishes_as_return x z _ args success ls rt r(proj1 M) Quiet Enter Run Flow)as(rv & ->).
set(P:=fun u:state 64 F=>reg u /\forall a,watch a ->memory u a=memory en a).
assert(Move:forall a b:state 64 F,state_frame b=state_frame a ->P a ->P b).
{ intros a b E (R & W);split;[exact(registered_message_frame a b _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ E R)|].
intros addr A;exact(eq_trans(f_equal(fun z=>memory z addr)E)(W addr A)). }
assert(EvAt:forall q u,lreach success en q u ->active_child u ev).
{ intros q u At;pose proof(proj1 active_writer_table)as Closed.
pose proof(allowed_callee _ _ Closed _ _ _ _ _ _ (proj1 M) Enter Active)as Keep.
exact(eq_trans(proj2(reached_keeps_key _ _ Closed success en _ _ (proj1 M) Keep (lreach_reached _ _ _ _ At))) Ev). }
assert(Carry:forall u v,step u v ->P(state_frame u) ->P(state_frame v)).
{ intros u v Change At;destruct(Move (state_frame u) u eq_refl At)as(R & W).
destruct(Change R)as(Post & Words);apply(Move v (state_frame v) eq_refl);exact(conj Post(fun a A=>eq_trans(Words a A)(W a A))). }
apply(Move (state_frame z) z eq_refl).
refine(checked_lexical_frame_control success en P(proj1 M) frame_write success_writer _ _ success Checked en z _ (lr0 _ _) Run Logic.I _).
- intros q u f actual body locals sh At Here Good E t v Body.
pose proof(lreach_reached _ _ _ _ At)as Visit;pose proof(path_mapped success en _ _ M Visit)as Mu.
change(P(state_frame(set_locals locals(dec_clock u))) ->P(state_frame t)).
apply Carry. apply orb_true_iff in Good as[Error|Other].
+ apply bool_decide_spec in Error;subst f.
refine(scratch_registered_step body (set_locals locals(dec_clock u)) t (Some(panSem.Return v)) _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Mu Owned Room Before _ Body).
exact(finish_helper_frame u t (strlit "incorporate_child_on_error") actual body locals sh _ ev eq_refl Mu (EvAt q u At) Fr E Body Logic.I).
+ refine(Children q u f actual body locals sh t v At Here Other E Body _).
pose proof(reached_return_time _ _ _ _ (entry_reached _ _ _ _ _ _ _ _ _ Visit Here E))as T;rewrite Run,Body in T;cbn[snd]in T;lia.
- intros q Good u t o At E End;apply Carry.
destruct q;cbn[frame_write]in Good;try discriminate Good.
destruct(ev_offset e)as[k|]eqn:Off in Good;[|discriminate Good].
pose proof(path_mapped success en _ _ M (lreach_reached _ _ _ _ At))as Mu.
refine(scratch_registered_step _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Mu Owned Room Before _ E).
split.
+ intros key _;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;
repeat match type of E with context[match ?c with _=>_ end]=>destruct c end;injection E as _ <-;reflexivity.
+ intros a Low;destruct(store_step _ _ _ _ _ E)as[(_ & ->)|(_ & dst & val & mem & Dst & Val & Write & ->)];[reflexivity|].
refine(misses_words_sound _ _ _ _ _ _ _ Write).
rewrite(ev_offset_eval u e k ev dst Off (EvAt _ u At) Dst).
apply(frame_words_miss ev a (w2n k)(flatten val) Fr).
* rewrite <-LENGTH_length;exact(lexical_ev_store_fits success en u(params(strlit "incorporate_child_on_success"))e e0 k val Fits
(Qz1238.entry_sok x _ args success ls rt(proj1 M)Enter)At Off Val).
* left;destruct Fr;lia.
- apply(Move en (state_frame en) eq_refl);exact(conj Init(fun _ _=>eq_refl)).
Qed.
End Merge.
End Qz18c4.

Module Qz18c5.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qz1318 Qz18c2 Qz18c3 Qz165a Qz18c4 Qz15bf Qze97 Qzc08 Qz670 Qz18 Qz1e Qz5 Qz81 Qze1 Qze3 Qz2ac Qz31e Qz1010 Qz1 Qz150a Qzd4 Qzde Qz4f Qz378 Qz159 Qz3.
Open Scope N_scope.
Local Abbreviation success:=(function_body guestFn_incorporate_child_on_success).
Section Sites.
Context {F:Type}(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(msg fence first packet:word 64)(bytes:N)(owns:word 64->N->Prop)(watch:word 64->Prop).
Local Abbreviation reg s:=(@registered_heap F s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes).
Definition append_layout(s:state 64 F) hp:=
exists ew lw bw nw cw lg,has_word s(strlit "e")ew /\has_word s(strlit "log")lg /\gas_cell s ew 88=panSem.Word lw /\
gas_cell s lw 0=panSem.Word bw /\gas_cell s lw 8=panSem.Word nw /\gas_cell s lw 16=panSem.Word cw /\
w2n lw+24<dimword 64 /\w2n nw<=w2n cw /\8*(2*w2n cw)+32<dimword 64 /\w2n bw+8*w2n cw<dimword 64 /\
(forall a,watch a ->w2n a+8<=w2n hp) /\
forall a,registered_read_cell s bs tx msg dir hp owns a \/watch a ->
(w2n a+8<=w2n lw \/w2n lw+24<=w2n a) /\(w2n a+8<=w2n bw \/w2n bw+8*w2n cw<=w2n a).
Definition vacant_union(s:state 64 F):=exists src,has_word s(strlit "src")src /\gas_cell s src 24=panSem.Word(n2w 0).
Definition union_layout(s:state 64 F) hp:=
exists regions pre dst post src,has_word s(strlit "src")(table_address src) /\has_word s(strlit "dst")(table_address dst) /\
List.In src(pre++post) /\table_bytes src=table_bytes dst /\List.NoDup(map table_address(pre++dst::post)) /\
(forall b len,regions b len ->88<=w2n b /\24<=len /\w2n b+len<=w2n hp) /\
instance_ready s hp dst /\reusable_instance_group s hp regions(pre++dst::post) /\
forall a,registered_read_cell s bs tx msg dir hp owns a \/watch a ->
exists b len,other_segments regions(pre++post)b len /\contained_word b len a.
Definition collection_layouts(en:state 64 F) lower:=
forall q x f args p ls rt fin rv,lreach success en q x ->calls_here q f args ->collection_writer f=true ->
Qz81.entry_call x f args p ls rt ->let call:=set_locals ls(dec_clock x)in
evaluate(p,call)=(Some(panSem.Return rv),fin) ->lower<=clock fin ->reg call ->forall hp,heap_ptr_at call hp ->
if bool_decide(f=strlit "log_append") then append_layout call hp else (~vacant_union call ->union_layout call hp).
Local Example collection_bodies:ep_bodyof(strlit "log_append")=function_body guestFn_log_append /\
ep_bodyof(strlit "htab_union_into")=function_body guestFn_htab_union_into.
Proof. vm_compute;split;reflexivity. Qed.
Local Opaque evaluate guest_table.
Theorem collection_sites_from_layout initial en lower:
mapped initial ->reached Qz1e.entry_call initial success en ->collection_layouts en lower ->
collection_writer_sites bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns watch en lower.
Proof.
intros M R Layout q x f args p ls rt fin rv At Here Good Entry call Run Time Reg.
pose proof(lreach_reached _ _ _ _ At)as Visit.
pose proof(entry_reached _ _ _ _ _ _ _ _ _ Visit Here Entry)as Inside.
pose proof(reached_trans _ _ _ _ _ _ R Visit)as Rx.
pose proof(path_mapped _ _ _ _ M Rx)as Mx.
pose proof(ep_entry_body x f args p ls rt(proj1 Mx)Entry)as Body.
destruct(proj1 Reg)as(hp & os & fs & warm & H & A & Lim & _).
pose proof(Layout q x f args p ls rt fin rv At Here Good Entry Run Time Reg hp H)as L.
unfold collection_writer in Good;apply orb_true_iff in Good as[Log|Union].
- rewrite Log in L;apply bool_decide_spec in Log;subst f;rewrite(proj1 collection_bodies)in Body;subst p.
destruct L as(ew & lw & bw & nw & cw & lg & E & G & C88 & C0 & C8 & C16 & Fit & Ncap & Sfit & Bfit & Below & Apart).
exact(registered_log_append call fin bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes watch
ew lw bw nw cw lg hp rv Mx Reg H A Lim E G C88 C0 C8 C16 Fit Ncap Sfit Bfit Below Apart Run).
- apply bool_decide_spec in Union;subst f;cbn in L;rewrite(proj2 collection_bodies)in Body;subst p.
destruct(classic(vacant_union call))as[(src & Name & Count)|Nonempty].
+ destruct(empty_union_state call fin src rv Name Count Run)as(Mem & Gl).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
split;[|intros;now rewrite Mem].
refine(registered_read_frame call bs tx msg fence first dir hp owns fin pl rows n bo arr log buf ws floor packet bytes hp
Mx Reg H _ A (conj(N.le_refl _)Lim) _ Dom Byte _).
* unfold heap_ptr_at;now rewrite Gl.
* intros;now rewrite Gl.
* intros;now rewrite Mem.
+ specialize(L Nonempty);destruct L as(regions & pre & dst & post & src & S & D & In & Width & ND & Fit & Ready & Group & Cover).
refine(registered_child_union initial call fin bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes watch hp
regions pre dst post src rv M _ Reg H A Lim S D In Width ND Fit Ready Group Cover Run).
exact(reached_trans _ _ _ _ _ _ R Inside).
Qed.
End Sites.
End Qz18c5.

Module Qz18c6.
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
Import Qz5 Qz3 Qz1 Qz8c Qzd4 Qz4d Qz50 Qz51 Qz1d0 Qz68 Qzd1.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Import Qz710 Qz8f Qz18 Qz67 Qz40.

Import Qz1044 Qz1128 Qz1043 Qz159 Qz4f Qz4a Qz2bf Qz6b1 Qz378 Qz2b6 Qz150.
Import alignment.
Import Parameters.
Definition frame_log_storage {F}(s:state 64 F) (ev l hp:word 64) (P:footprint):=
exists data n cap,heap_ptr_at s hp /\w2n hp<=scratchStart /\vector_words s l data n cap /\
0<cap /\n<=cap /\scratchStart<=w2n l /\w2n l+24<=w2n ev /\w2n data+8*cap<=w2n l /\
(forall a,P a ->w2n a+8<=w2n hp /\(w2n a+8<=w2n data \/w2n data+8*cap<=w2n a)).


Theorem push_frame_log_storage {F}(s z t:state 64 F) ev l hp P key e rv value:
mapped s ->w2n ev<=scratchEnd ->frame_log_storage s ev l hp P ->
evaluate(function_body guestFn_lst_push,log_push_entry s l)=(Some(panSem.Return rv),z) ->
let writer:=set_var key rv(set_locals(locals s)z)in
eval writer e=Some(ValWord value) ->evaluate(Store(Var Local key)e,writer)=(None,t) ->
exists stop,frame_log_storage t ev l stop P /\w2n hp<=w2n stop /\(aligned 3 hp ->aligned 3 stop) /\
forall a,P a \/w2n ev<=w2n a ->memory t a=memory s a.
Proof.
intros M EvBound (data & n & cap & Heap & Limit & (B & Len & K) & Pos & Size & Lower & Header & End & Sep) Run.
change scratchStart with (w2n heap_limit)in Limit,Lower.
assert(Fit:16*cap<dimword 64)by(change scratchEnd with 2965299200 in EvBound;change(dimword 64)with 18446744073709551616;lia).
set(R:=fun a=>P a \/w2n ev<=w2n a).
assert(Protected:returning_log_slot s l R).
{ apply(log_slot_from_layout s l data hp n cap R M Heap Limit Fit Size B Len K).
- intros Spare a [Old|High] [Eq|Eq];try specialize(Sep a Old);apply(f_equal w2n)in Eq;
first[rewrite word_mul_n2w,frame_slot_offset in Eq by(pose proof(w2n_lt ev);lia)|rewrite frame_slot_offset in Eq by(pose proof(w2n_lt ev);lia)];lia.
- intros Full Span a Side [(off & In & Eq)|(Over & Before)].
+ destruct In as[<-|[<-|[<-|[]]]];apply(f_equal w2n)in Eq;rewrite frame_slot_offset in Eq by(pose proof(w2n_lt ev);lia);
destruct Side as[Old|High];try specialize(Sep a Old);lia.
+ destruct Side as[Old|High];try specialize(Sep a Old);lia. }
destruct(Protected z rv Run)as(slot & Value & Other).
destruct(pushed_list_frontier (log_push_entry s l) z l hp n cap 8 rv M Heap Limit ltac:(lia) Size ltac:(lia) eq_refl eq_refl Len K Run)as(Frontier & Gain).
destruct(pushed_log_header s z l data hp n cap rv M Heap Limit Fit Size (conj B(conj Len K)) Run)as(-> & New & Span).
set(base:=if n<?cap then data else hp)in *;set(capacity:=if n<?cap then cap else 2*cap)in *.
set(stop:=if n<?cap then hp else heap_next hp(n2w(8*cap*2)))in *;injection Value as <-.
intros writer Val Write;destruct(stored_word writer t (Var Local key)e _ value (bind_same _ _ _) Val Write)as(_ & _ & Keep).
assert(Shape:0<capacity /\n<capacity /\w2n base+8*capacity<=w2n l /\w2n hp<=w2n stop<=w2n heap_limit).
{ unfold base,capacity,stop in *;destruct(n<?cap)eqn:Test;[apply N.ltb_lt in Test|apply N.ltb_ge in Test];lia. }
assert(Index:w2n(base+n2w n*n2w 8)%w=w2n base+n*8)by(rewrite word_mul_n2w,frame_slot_offset by(pose proof(w2n_lt l);lia);reflexivity).
exists stop;split.
- exists base,(n+1),capacity;split;[unfold heap_ptr_at;rewrite(proj2(store_keeps_bindings _ _ _ _ Write));exact Frontier|].
split;[unfold scratchStart;change(w2n stop<=2952790016);change(w2n heap_limit)with 2952790016 in *;lia|split].
+ destruct New as(B' & N' & K');unfold vector_words,gas_cell in *;split;[|split];rewrite Keep;try assumption;
intro Clash;apply(f_equal w2n)in Clash;rewrite Index,frame_slot_offset in Clash by(pose proof(w2n_lt ev);lia);lia.
+ split;[lia|split;[lia|split;[exact Lower|split;[exact Header|split;[lia|]]]]].
intros a Old;specialize(Sep a Old);unfold base,capacity;destruct(n<?cap);lia.
- split;[lia|split;[unfold stop;destruct(n<?cap);[auto|intros;apply aligned_align]|]].
intros a A;destruct(Other a A)as(Away & Before);rewrite(Keep a Away);exact Before.
Qed.
End Qz18c6.

Module Qz18c7.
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
Import Qz5 Qz3 Qz1 Qz8c Qzd4 Qz4d Qz50 Qz51 Qz1d0 Qz68 Qzd1.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Import Qz710 Qz8f Qz18 Qz67 Qz40.
Import Qz18c6 Qz4a.
Import Parameters.
Import alignment.
Theorem append_frame_log {F}(s t:state 64 F) ev log l hp rv P:
mapped s ->w2n ev+280<=scratchEnd ->has_word s(strlit "e")ev ->has_word s(strlit "log")log ->
gas_cell s ev 88=panSem.Word l ->frame_log_storage s ev l hp P ->
evaluate(function_body guestFn_log_append,s)=(Some(panSem.Return rv),t) ->
exists stop,frame_log_storage t ev l stop P /\gas_cell t ev 88=panSem.Word l /\w2n hp<=w2n stop /\(aligned 3 hp ->aligned 3 stop) /\forall a,P a \/w2n ev<=w2n a ->memory t a=memory s a.
Proof.
intros M EvBound E Lg List Layout Run;pose proof(proj1 M:code s=guest_table)as C.
destruct(returned_bind_state _ _ _ _ _ _ _ _ Run)as(args & b & ls & sh & slot & z & last & Args & Look & Call & Body & ->).
lazymatch type of Args with extra.OPT_MMAP _ [?read;_] = _=>set(field:=read)in Args end.
cbn [extra.OPT_MMAP]in Args;destruct(eval s field)as[v|]eqn:R;[|discriminate Args].
pose proof(list_field_value s _ ev 88 _ v E List R)as ->;injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "lst_push")=Some([(strlit "l",One);(strlit "esz",One)],(function_body guestFn_lst_push,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite C,Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
destruct(return_after_store _ _ _ _ _ _ Body)as(u & Put & End);apply return_zero_state in End;subst last.
assert(Val:eval(set_var(strlit "slot")slot(set_locals(locals s)z))(Var Local(strlit "log"))=Some(ValWord log)).
{ cbn [eval set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Lg. }
destruct(push_frame_log_storage s z u ev l hp P (strlit "slot")(Var Local(strlit "log"))slot log M ltac:(lia) Layout Call Val Put)as(stop & Next & Span & Align & Keep).
exists stop;split;[exact Next|split;[|exact(conj Span(conj Align Keep))]].
change(gas_cell u ev 88=panSem.Word l);unfold gas_cell;rewrite Keep;[exact List|right;rewrite frame_slot_offset by(change scratchEnd with 2965299200 in EvBound;change(dimword 64)with 18446744073709551616;lia);lia].
Qed.
End Qz18c7.

Module Qz18c8.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import Parameters.
Import Qz18c6 Qz4a Qzde Qz18 Qzd4 Qz1 Qz3 Qz5.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz135b Qz1350 Qz135a Qz134e Qz378 Qz1044 Qz486 Qz8b1 Qz2b2 Qz159 Qz4f.
Definition merge_protected(parent:word 64)(P:footprint):footprint:=fun a=>P a \/a=(parent+n2w 88)%w.
Theorem frame_storage_merge_extra {F}(s:state 64 F)parent l hp(P X:footprint):
(forall a,X a ->w2n parent<=w2n a) ->
frame_record parent ->gas_cell s parent 88=panSem.Word l ->frame_log_storage s parent l hp P ->
owned_merge_log s parent(fun a=>P a \/X a).
Proof.
intros Extra (_ & Roof & _) Slot (data & n & cap & Heap & Limit & Words & Pos & Fit & Floor & Head & End & Sep).
assert(Room:w2n parent+280<dimword 64)by(change scratchEnd with 2965299200 in Roof;change(dimword 64)with 18446744073709551616;lia).
exists l,data,n,cap;split;[exact Slot|split;[exact Words|split;[exact Floor|split;[exact Head|split;[exact Pos|split;[exact Fit|split;[exact End|]]]]]]].
intros a Own Vector;assert(Band:(w2n a+8<=w2n hp /\(w2n a+8<=w2n data \/w2n data+8*cap<=w2n a)) \/w2n parent<=w2n a).
{ destruct Own as[A|High];[left;exact(Sep a A)|right;exact(Extra a High)]. }
destruct Vector as[(i & [<-|[<-|[<-|[]]]] & ->)|(Lo & Hi)];rewrite ?frame_slot_offset in Band by lia;lia.
Qed.
End Qz18c8.

Module Qz18c9.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qz1318 Qz18c2 Qz18c3 Qz165a Qz18c4 Qz15bf Qze97 Qzc08 Qz670 Qz18 Qz1e Qz5 Qz81 Qze1 Qze3 Qz2ac Qz31e Qz1010 Qz1 Qz150a Qzd4 Qzde Qz4f Qz378 Qz159 Qz3.
Open Scope N_scope.
Import Qz165a Qz134c Qz76 Qz1d0 Qz8b1 Qz2b2 Qz17c Qz18c1.
Import Qz18c8 Qz135b Qz135a Qz486 Qz4a Qz318 Qz18c5.
Local Abbreviation success:=(function_body guestFn_incorporate_child_on_success).
Local Definition merge_allow f:=existsb(fun k=>bool_decide(k=f))(map strlit["alloc";"trap_with"]++success_heap_helpers).
Local Example body_checks:arena_check success_heap_table success=true /\
forallb(fun key=>forallb(Qz17c.entry_ok key merge_allow)(functions guestAst) &&
Qz17c.keeps_key key merge_allow success)log_registered_keys=true.
Proof. vm_compute;split;reflexivity. Qed.

Local Definition child_argument(xs:list(exp 64)):=match xs with [Var Local k]=>bool_decide(k=strlit "child")|_=>false end.
Local Definition other_child_argument(p:prog 64):=match p with
| Call _ f xs|DecCall _ _ f xs _=>bool_decide(f=strlit "incorporate_child_on_success") &&negb(child_argument xs)
| _=>false end.
Local Example child_arguments_checked:
forallb(excluded_entry other_child_argument(fun _=>true))(functions guestAst)=true /\
excludes_site other_child_argument(fun _=>true) Qz1e.entry_call=true.
Proof. vm_compute;split;reflexivity. Qed.
Lemma reached_success_body {F}(initial x:state 64 F)site args p ls rt:
mapped initial ->reached Qz1e.entry_call initial site x ->calls_here site(strlit "incorporate_child_on_success") args ->
Qz81.entry_call x(strlit "incorporate_child_on_success")args p ls rt ->
reached incorporate_success_call x p(set_locals ls(dec_clock x)).
Proof.
intros M R Here E.
pose proof(excluded_reach _ _ (proj1 child_arguments_checked) _ _ _ _ (proj1 M)(proj2 child_arguments_checked) R)as Check.
assert(Yes:child_argument args=true).
{ destruct site;cbn[calls_here]in Here;try contradiction;destruct Here as[-> ->];
cbn[other_child_argument]in Check;destruct(child_argument args);[reflexivity|discriminate Check|reflexivity|discriminate Check]. }
assert(Args:args=[Var Local(strlit "child")]).
{ destruct args as[|e [|u tl]];try discriminate Yes;destruct e;try discriminate Yes;
destruct v;try discriminate Yes;cbn[child_argument]in Yes;apply bool_decide_spec in Yes;now subst. }
subst args;exact(reached_child _ _ _ _ _ _ (reached_root _ _)(called_run _ _ _ _ _ _ _ E)).
Qed.
Section Merge.
Context {F:Type}(s en:state 64 F)(bs tx msg dir hp parent:word 64)(owns:word 64->N->Prop)(watch:word 64->Prop).
Local Definition reads a:=registered_read_cell en bs tx msg dir hp owns a \/watch a.
Local Definition fields(a:word 64):=a=(parent+n2w 88)%w \/a=(parent+n2w 216)%w.
Definition live_merge_input:=(exists l,gas_cell en parent 88=panSem.Word l /\Qz18c6.frame_log_storage en parent l hp reads) /\repayment_union_sites s(fun a=>reads a \/fields a).
Theorem registered_live_merge t child rv pl rows n bo arr log buf ws floor fence first packet bytes:
mapped s ->reached incorporate_success_call s success en ->
frame_record parent ->w2n child+280<=w2n parent ->active_child s parent ->active_child en parent ->has_word en(strlit "child")child ->
heap_ptr_at s hp ->heap_ptr_at en hp ->live_merge_input ->
registered_heap en bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes ->
evaluate(success,en)=(Some(panSem.Return rv),t) ->
registered_heap t bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes /\
(forall a,watch a ->memory t a=memory en a) /\gas_cell t parent 216=gas_cell en parent 216.
Proof.
intros M R Fr Gap Ev Evc Ch Ps H ((l & Field & Storage) & Union) Reg Run.
pose proof(path_mapped _ _ _ _ M R)as Me.
pose proof(proj1 Fr)as Low;pose proof(proj1(proj2 Fr))as Roof.
change(w2n parent+280<=2965299200)in Roof.
assert(Room:w2n parent+280<dimword 64)by(change(dimword 64)with 18446744073709551616;lia).
assert(High:forall a,fields a ->w2n parent<=w2n a).
{ intros a [->| ->];rewrite frame_slot_offset by lia;lia. }
pose proof(frame_storage_merge_extra en parent l hp reads fields High Fr Field Storage)as Own.
pose proof Storage as(data & count & cap & _ & Lim & _ & _ & _ & _ & _ & _ & Sep).
assert(Bound:forall a,reads a ->w2n a+8<=w2n hp)by(intros;apply Sep;assumption).
assert(Away:forall a,reads a \/fields a ->outside_refund parent a /\a<>(parent+n2w 96)%w).
{ intros a Held;assert(Off:forall i,List.In i [64;72;184;192;96] ->a<>(parent+n2w i)%w).
{ intros i I Eq;destruct Held as[Old|[F1|F2]].
- specialize(Bound a Old);rewrite Eq,frame_slot_offset in Bound by(cbn in I;lia);cbn in I;lia.
- rewrite F1 in Eq;apply(f_equal w2n)in Eq;cbn in I;rewrite !frame_slot_offset in Eq by lia;lia.
- rewrite F2 in Eq;apply(f_equal w2n)in Eq;cbn in I;rewrite !frame_slot_offset in Eq by lia;lia. }
split;[intros i I;apply Off;cbn in *;tauto|apply Off;cbn;tauto]. }
pose proof(success_body_owned_log_frame s en t parent child hp rv (fun a=>reads a \/fields a)
M R Fr Gap Ev Evc Ch Ps Lim (fun a I=>match I with or_introl A=>or_introl(Bound a A)|or_intror B=>or_intror(High a B)end)
(or_intror(or_introl eq_refl)) Away Own Union Run)as Keep.
destruct(proj1 Reg)as(h & os & fs & ws0 & Ptr & A & _).
unfold heap_ptr_at in Ptr,H;rewrite H in Ptr;injection Ptr as <-.
destruct(checked_success_heap_growth success en t hp _ (proj1 body_checks) Me H A Lim Run Logic.I)as(top & End & Al & Grow).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
split;[|exact(conj(fun a W=>Keep a(or_introl(or_intror W)))(Keep _ (or_intror(or_intror eq_refl))))].
refine(registered_read_frame en bs tx msg fence first dir hp owns t pl rows n bo arr log buf ws floor packet bytes top
Me Reg H End Al Grow _ Dom Byte (fun a X=>Keep a(or_introl(or_introl X)))).
intros key I;pose proof(proj1(forallb_forall _ _)(proj2 body_checks)key I)as OK.
apply andb_true_iff in OK as(Closed & Check);exact(Qz17c.run_keeps_key key merge_allow Closed(_,en)(proj1 Me)Check _ _ Run).
Qed.
End Merge.
End Qz18c9.

Module Qz18ca.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qz18c2 Qz18c3 Qz165a Qz18c4 Qz15bf Qze97 Qzc08 Qz670 Qz18 Qz1e Qz5 Qz81 Qze1 Qze3 Qz2ac Qz31e Qz1010 Qz1 Qz150a Qzd4 Qzde Qz4f Qz378 Qz159 Qz3.
Open Scope N_scope.
Import lemmas.
Import Qz18c5 Qz18c6 Qz6b1 Qz2bf Qz4a Qz2b6 Qz1044.
Import Qz172e Qz18c7 Qz134f Qz18c9 Qz135a.
Import Qz1277.
Lemma fresh_scratch_log_vector {F}(s:state 64 F)parent cursor:
scratchStart<=w2n cursor ->fresh_logs_above s parent cursor ->scratch_log_vector_from s parent (w2n cursor+1).
Proof.
intros Low(l & data & Start & Span & End & Slot & D & N & C).
exists l,data,0,4;refine(conj Slot(conj(conj D(conj N C)) _));repeat split;lia.
Qed.
Lemma scratch_vector_storage {F}(s:state 64 F)parent l data count cap hp (P:word 64->Prop):
heap_ptr_at s hp ->w2n hp<=scratchStart ->(forall a,P a ->w2n a+8<=w2n hp) ->
vector_words s l data count cap ->0<cap ->count<=cap ->scratchStart<=w2n data ->
w2n data+8*cap<=w2n l ->w2n l+24<=w2n parent ->frame_log_storage s parent l hp P.
Proof.
intros H High Below Vec Pos Size Low Span End.
exists data,count,cap;refine(conj H(conj High(conj Vec(conj Pos(conj Size _))))).
split;[lia|split;[exact End|split;[exact Span|]]];intros a W;specialize(Below a W);split;[exact Below|left;lia].
Qed.
Theorem append_spare_scratch_vector {F}(s t:state 64 F) parent l data count cap hp entry rv:
mapped s ->frame_record parent ->heap_ptr_at s hp ->w2n hp<=scratchStart ->gas_cell s parent 88=panSem.Word l ->
vector_words s l data count cap ->count<cap ->scratchStart<=w2n data ->w2n data+8*cap<=w2n l ->w2n l+24<=w2n parent ->
has_word s(strlit "e")parent ->has_word s(strlit "log")entry ->evaluate(function_body guestFn_log_append,s)=(Some(panSem.Return rv),t) ->
gas_cell t data(count*8)=panSem.Word entry /\scratch_log_vector_from t parent (w2n data).
Proof.
intros M Fr H Lim Field Vec Fit Low Span End E L Run.
pose proof(proj1(proj2 Fr))as Roof.
assert(Store:frame_log_storage s parent l hp (fun _=>False)).
{ exact(scratch_vector_storage s parent l data count cap hp _ H Lim (fun _ Abs=>False_rect _ Abs) Vec ltac:(lia) ltac:(lia) Low Span End). }
destruct(append_frame_log s t parent entry l hp rv _ M Roof E L Field Store Run)as(top & _ & Field' & _).
change scratchEnd with 2965299200 in Roof.
destruct(appended_log_header s t parent entry l data hp count cap rv M H Lim ltac:(change(w2n heap_limit)with scratchStart;lia)
ltac:(lia) ltac:(lia) Span ltac:(change(dimword 64)with 18446744073709551616;lia) ltac:(change(dimword 64)with 18446744073709551616;lia)
E L Field Vec Run)as(Next & Size & Bounds & Cell & _).
assert(Spare:(count<?cap)=true)by(now apply N.ltb_lt).
rewrite Spare in Next,Size,Bounds,Cell;split;[exact Cell|].
exists l,data,(count+1),cap;refine(conj Field'(conj Next _));repeat split;lia.
Qed.
End Qz18ca.

Module Qz18cb.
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
Import Qz5 Qz3 Qz1 Qz40 Qz67 Qz18 Qz55 Qz56 Qz378 Qz4f Qz2ef Qz50 Qz4a Qz154 Qz384 Qz629 Qz74 Qz150 Qz51 Qz159.
Import Qz81 Qze1 Qz1c7 Qz600 Qz62f Qz5ff Qz62d Qz5d5 Qz330 Qz1e.
Import Qzfe4 Qz631 Qz630 Qz628 Qz317.
Import Qzd4 Qz6f9 Qz6f8 Qzfe3 Qz42 Qz316 Qz323 Qz2e0.
Import alignment.
Import Qzae5 Qz4f5 Qz55 Qz479 Qz615 Qz60c Qz477 Qz17b Qz17a.
Import Qzfe7 Qz5be Qz3ae Qz3ab Qz631.
Import Qz327.
Import Qzfea Qz1d0.
Import Qz1057 Qzef.
Import Qzfec Qz1058 Qz1059 Qzfed Qz1c5 Qz8c Qzfeb.
Import Qz105a Qz105c.
Import Qz1068 Qz105d Qz473.
Import Qz15f3 Qz15f2 Qz105f Qz15f4 Qz15f5 Qz6ac.
Import Qz1609.
Import Qz3 Qz5 Qz81 Qze1 Qz31e Qz329 Qz6ad Qz45a Qz318 Qz31f Qzaac Qzcf0 Qzab6 Qz8e9 Qz159 Qz1e Qz4a Qze3 Qz18 Qz3b3 Qz1 Qz9d Qz378 Qz62d.
Import Qzcf1 Qz3de Qzd03 Qzbcc Qz5d5 Qz330 Qzbce Qz630 Qzab1.
Import Qzfdb Qz1061 Qzf7 Qz63 Qzfe4 Qze0 Qzfc Qz5f7 Qz2ac Qz5bf Qzfe8 Qz600.
Import Qzbcf Qz1064 Qz106c Qz106a Qz1060 Qz15f6 Qz1062 Qzfe2 Qz64f Qz4f Qzcfc Qz2e9 Qz32b Qz5fb.
Import Qzfde Qz1069 Qzfe5 Qz382 Qzfe6 Qz8e8 Qz17c ProtectedGlobal Qz3ac Qz3ad Qz333 Qz5c0 Qz173.
Import words alignment.
Import Qz3 Qz5 Qz81 Qz318 Qz31f Qzab2 Qzcf0 Qz4f Qzab1 Qzfdc Qzcef Qz7 Qz697 Qz414 Qz416 Qz41a Qz44f Qz159 Qz1e Qz4a Qz329 Qze3 Qz18 Qz1 Qz378 Qz62d Qz32b.
Import Qzfdd Qz1062 Qz44e Qz333 Qz3ac Qz3ad.
Import Qzfe5 Qzf7 Qzae5 Qze0 Qz2e9 Qzfc Qz4f5 Qz55 Qz479 Qz615 Qz60c Qz31e Qz477 Qz17b Qz17a.
Import Qzfe6 Qz382 Qz173 Qz5c0 Qz895.
Import Qzfe8 Qz5fb Qz5fa Qz3b3 Qz2ac.
Import Qzfed Qz105e.
Import Qzfda Qz876 Qz6ad Qz8e6 Qz32a Qz6ac Qz17c Qz16a Qz9d Qze1.
Import alist.
Import option.

Import Qz1c6 Qz3 Qzdd1 Qz10a4 Qz378 Qz18 Qz2ac Qze1 Qz81 Qz54 Qzbfc Qz679 Qz5 Qz159 Qz173 Qz4f.
Import Qz106a Qz106c Qz1064 Qz15f5 Qz15f2.
Import Qz160b Qz160c Qzfe0 Qzab6 Qz6ad Qzfda Qz1c3 Qz5fa Qzfed Qze3 Qz17c.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst message_wrapper.
(* The create_ether premise of ReceiptFieldDestinations.matched_receipt_array_addresses: the
   nibble buffer, the storage key and the permanent sponge all lie below the block record bo, so
   only the account table writers (htab_set/jset/jdel) remain, as receipt_account_leaves for the
   word bo+32. *)
Import Qz1255 Qzd54 Qz160d.
Import SourceSemantics.
Import Qz8f3 Qzc74 Qzd51 Qz6ad Qz876.
Import Qz160e Qz96c Qz1773.
Theorem initialized_output_key_floor input ctxt s0 k s bo:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
mapped start ->reached Qz1e.entry_call start output_init s ->heap_ptr_at s bo ->start_key_before start bo.
Proof.
intros D start M At H;destruct output_init_after_tail as(Closed & Good & Bad).
destruct(reached_cut _ _ _ Closed _ _ _ _ (proj1 M) Good Bad At)as(q & st & K & Reach & Sub).
pose proof(reached_selected tail_marker _ _ _ _ (proj1 M) Reach K)as Member;rewrite unique_initialized_tail in Member;destruct Member as[<-|[]].
destruct(block_index_order_in_attempt input ctxt s0 k st output_init s D Reach Sub)as(key & bs & Key & B & Low).
destruct(initialized_state_record_before_output input ctxt s0 k s bo D M At H)as(bs' & Fit & Glob).
rewrite(Glob _ _ (reached_root _ _))in B;injection B as <-.
intros other G;fold start in Key;rewrite Key in G;injection G as <-;lia.
Qed.
End Qz18cb.

Module Qz18cc.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz3 Qz5 Qz1 Qz1010 Qz81 Qz31e Qze3 Qz1011 Qz101e Qz8f7 Qz8fa Qz7d1 Qz18 Qz362 Qz42 Qz4a.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Lemma reached_call_after_sequence {F} p tail(s caller:state 64 F)site name args:
lreach(Seq p tail)s site caller ->calls_here site name args ->allcalls name p=[] ->
exists u,evaluate(p,s)=(None,u) /\ lreach tail u site caller.
Proof.
intros Path Call Empty;destruct(lreach_seq _ _ _ _ _ Path)as[(-> & _)|[Inside|Right]];[contradiction| |exact Right].
pose proof(allcalls_reach _ _ _ _ _ _ Inside Call)as Bad;now rewrite Empty in Bad.
Qed.
Definition header_fields_before_builder(p:prog 64):=forall F(s caller:state 64 F) q args hdr,
mapped s ->has_word s(strlit "h")hdr ->8<=w2n hdr ->w2n hdr+248<=dimword 64 ->
lreach p s q caller ->calls_here q(strlit "build_mpt_indexed")args ->
exists u,reached p s header_ommer_alloc u /\lreach header_ommer_alloc u q caller /\mapped u /\
locals u=locals s /\globals u=globals s /\(forall a,w2n a+8<=w2n hdr ->memory u a=memory s a).

Local Lemma header_fields_here:header_fields_before_builder header_ommer_alloc.
Proof. intros F s caller q args hdr M H Low Fit Path Call;exists s;split;[apply reached_root|auto 8]. Qed.
Local Lemma header_fields_step x p:
allcalls(strlit "build_mpt_indexed")x=[] ->header_write_frame x ->header_fields_before_builder p ->header_fields_before_builder(Seq x p).
Proof.
intros Empty Frame Tail F s caller q args hdr M H Low Fit Path Call.
destruct(reached_call_after_sequence _ _ _ _ _ _ _ Path Call Empty)as(u & Run & Sub).
destruct(Frame F s u hdr (n2w 0) M H Fit Low Run)as(L & G & _).
assert(Hu:has_word u(strlit "h")hdr)by(unfold has_word;rewrite L;exact H).
destruct(Tail F u caller q args hdr (mapped_preserved _ _ _ _ Run M) Hu Low Fit Sub Call)
as(v & Re & Lex & Mv & Lv & Gv & Words).
exists v;split;[eapply reached_trans;[eapply reached_child;[apply reached_root|apply seq_right_run,Run]|exact Re]|].
split;[exact Lex|split;[exact Mv|split;[congruence|split;[congruence|]]]].
intros a Below;rewrite Words by exact Below;exact(proj2(proj2(Frame F s u hdr a M H Fit Below Run))).
Qed.
Theorem header_stores_before_builder:header_fields_before_builder header_record_fields.
Proof.
unfold header_record_fields;cbn[payload_header_body function_body guestFn_payload_header body].
repeat first[exact header_fields_here|apply header_fields_step;[reflexivity|first[exact header_clear_frame|eapply header_store_frame;[reflexivity|vm_compute;reflexivity]]|]].
Qed.
End Qz18cc.

Module Qz18cd.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz1 Qz18 Qz42 Qz31e Qz81 Qz1010 Qz1011 Qze3 Qz4f Qz159 Qz67 Qz18cc.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Lemma builder_after_literal_alloc {F}(s caller:state 64 F) key tail n hp q args:
mapped s ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->n<dimword 64 ->
let p:=DecCall key One(strlit "alloc")[panLang.Const(n2w n)]tail in
lreach p s q caller ->calls_here q(strlit "build_mpt_indexed")args ->
exists b,reached p s tail b /\lreach tail b q caller /\mapped b /\locals b=locals s |+(key,ValWord hp) /\memory b=memory s /\
globals b=globals s |+(strlit "heap_ptr",ValWord(heap_next hp(n2w n))) /\
w2n hp+n<=w2n(heap_next hp(n2w n)) /\w2n(heap_next hp(n2w n))<=w2n heap_limit.
Proof.
intros M H Cap Small p Path Here.
destruct(lreach_first _ _ _ _ Path)as[(-> & _)|(r & b & Step & Sub)].
{ unfold p in Here;destruct Here as[Bad _];discriminate. }
assert(At:reached p s r b)by(eapply reached_child;[apply reached_root|apply lchild_child,Step]).
unfold p in Step;inversion Step;subst.
match goal with E:entry_call s _ _ ?pc ?ls ?rt |- _ =>
destruct(entry_locals s _ _ pc ls rt _ _ _ [ValWord(n2w n)] (proj1 M) alloc_lookup_fields E eq_refl)as(-> & ->) end.
match goal with R:evaluate(_,?en)=(Some(panSem.Return ?val),?z) |- _ =>
destruct(heap_alloc_return en z (n2w n) val (proj1 M) eq_refl R)as(ptr & Ptr & Room & Limit & -> & Mem & G);
pose proof(mapped_preserved _ _ _ _ R M)as Map end.
change(heap_ptr_at s ptr)in Ptr;unfold heap_ptr_at in H,Ptr;rewrite H in Ptr;injection Ptr as <-.
specialize(Room Cap);rewrite w2n_n2w,N.mod_small in Room by exact Small.
eexists;exact(conj At(conj Sub(conj Map(conj eq_refl(conj Mem(conj G(conj Room Limit))))))).
Qed.
End Qz18cd.

Module Qz18ce.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz1 Qz18 Qz42 Qz31e Qz81 Qz1010 Qz1011 Qze3 Qz4f Qz159 Qz67 Qz18cc.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz18cd Qz8fc Qz8f7 Qz362 Qz1019 Qz1c5 Qz4a Qz8c Qz101e Qz1c4 Qzd4.
Theorem reached_header_alloc_before_builder {F}(s caller:state 64 F) si pl hp site args:
mapped s ->has_word s(strlit "si")si ->memory s si=panSem.Word pl ->
heap_ptr_at s hp ->8<=w2n hp ->w2n hp<=w2n heap_limit ->
lreach payload_header_body s site caller ->calls_here site(strlit "build_mpt_indexed")args ->
exists u,reached payload_header_body s header_ommer_alloc u /\lreach header_ommer_alloc u site caller /\mapped u /\has_word u(strlit "h")hp /\has_word u(strlit "pl")pl /\
globals u=globals s |+(strlit "heap_ptr",ValWord(heap_next hp(n2w 248))) /\
(forall a,w2n a+8<=w2n hp ->memory u a=memory s a) /\w2n hp+248<=w2n(heap_next hp(n2w 248)) /\w2n(heap_next hp(n2w 248))<=w2n heap_limit.
Proof.
intros M Si Obj Ptr Low Cap Path Here.
change(lreach(Dec(strlit "pl")One(header_load(strlit "si")0)header_raw_decl)s site caller)in Path.
destruct(lreach_dec _ _ _ _ _ _ _ Path)as[(-> & _)|(v & Read & Sub)];[contradiction|].
destruct(scalar_load_word _ _ _ Read)as(w & ->);destruct(local_field_pointer _ _ _ _ Read)as(x & X & W).
unfold has_word in X,Si;rewrite Si in X;injection X as <-;unfold gas_cell in W;rewrite(proj1 WORD_ADD_0),Obj in W;injection W as <-.
destruct(lreach_dec _ _ _ _ _ _ _ Sub)as[(-> & _)|(raw & ReadRaw & Tail)];[contradiction|].
destruct(builder_after_literal_alloc (set_var(strlit "raw")raw(set_var(strlit "pl")(ValWord pl)s)) caller (strlit "h") header_record_fields 248 hp site args M Ptr Cap eq_refl Tail Here)
as(b & First & R & Mb & L & Mem & G & Room & Fit).
assert(H:has_word b(strlit "h")hp)by(unfold has_word;rewrite L,FLOOKUP_UPDATE;reflexivity).
assert(P:has_word b(strlit "pl")pl)by(unfold has_word;rewrite L;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
destruct(header_stores_before_builder F b caller site args hp Mb H Low ltac:(pose proof(w2n_lt(heap_next hp(n2w 248)));lia) R Here)
as(u & Stores & Lex & Mu & Lu & Gu & Words).
assert(V:exists w,raw=ValWord w)by(exact(scalar_load_word _ _ _ ReadRaw)).
destruct V as(w & ->).
exists u;split.
{ eapply reached_trans;[|exact Stores];eapply reached_trans;[|exact First].
eapply reached_child;[eapply reached_child;[apply reached_root|eapply dec_run;[exact Read|reflexivity]]|eapply dec_run;[exact ReadRaw|reflexivity]]. }
split;[exact Lex|split;[exact Mu|]];unfold has_word in *;rewrite Lu,Gu,G.
split;[exact H|split;[exact P|split;[reflexivity|split;[|auto]]]].
intros a Below;rewrite Words,Mem by exact Below;reflexivity.
Qed.
End Qz18ce.

Module Qz18cf.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz8f6 Qz18cc Qz1011 Qz81 Qz31e Qz1010 Qz3 Qz5 Qz1019 Qz362 Qz1 Qz42 Qz7d1 Qz7ce Qz51 Qze0 Qz6a1 Qze3 Qz18 Qz150 Qz170.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Definition copy_before_builder(p:prog 64):=forall F(s caller:state 64 F)h pl q args,
mapped s ->has_word s(strlit "h")h ->has_word s(strlit "pl")pl ->w2n h+248<=dimword 64 ->
lreach p s q caller ->calls_here q(strlit "build_mpt_indexed")args ->
exists u,reached p s limit_store_tail u /\lreach limit_store_tail u q caller /\mapped u /\has_word u(strlit "h")h /\has_word u(strlit "pl")pl /\
forall a,w2n a<w2n h ->memory u a=memory s a.
Local Lemma copy_here:copy_before_builder limit_store_tail.
Proof. intros F s caller h pl q args M H P Fit R C;exists s;split;[apply reached_root|auto 8]. Qed.
Local Lemma copy_store addr val off tail:fixed_offset(strlit "h")addr=Some off ->off<248 ->copy_before_builder tail ->
copy_before_builder(Seq(Store addr val)tail).
Proof.
intros O B Tail F s caller h pl q args M H P Fit R C.
destruct(reached_call_after_sequence _ _ _ _ _ _ _ R C eq_refl)as(u & S & Rest).
pose proof(proj1(store_keeps_bindings _ _ _ _ S))as L.
assert(Hu:has_word u(strlit "h")h)by(unfold has_word;rewrite L;exact H).
assert(Pu:has_word u(strlit "pl")pl)by(unfold has_word;rewrite L;exact P).
destruct(Tail F u caller h pl q args (mapped_preserved _ _ _ _ S M) Hu Pu Fit Rest C)
as(v & At & Lex & Mv & Hv & Pv & Keep).
exists v;split;[eapply reached_trans;[eapply reached_child;[apply reached_root|apply seq_right_run,S]|exact At]|];repeat first[assumption|split];intros a Lo;rewrite Keep by exact Lo.
exact(proj1(record_store _ 248 addr val off O B F s u None h a M H Fit Lo S)).
Qed.
Local Lemma copy_alloc k sh xs tail:k<>strlit "h" ->k<>strlit "pl" ->copy_before_builder tail ->
copy_before_builder(DecCall k sh(strlit "alloc")xs tail).
Proof.
intros D E Tail F s caller h pl q args M H P Fit R C.
destruct(lreach_first _ _ _ _ R)as[(-> & _)|(t & b & Step & Rest)];[destruct C as[Bad _];discriminate|].
assert(Atb:reached (DecCall k sh(strlit "alloc")xs tail)s t b)by(eapply reached_child;[apply reached_root|apply lchild_child,Step]).
inversion Step;subst.
match goal with Enter:entry_call _ _ _ _ _ _,Run:evaluate(_,_)=(Some(panSem.Return _),_) |- _ =>
destruct Enter as(vs & A & Look & _);rename Run into Call end.
rewrite(proj1 M)in Look.
pose proof(allocating_call_memory _ _ _ _ (dec_clock s) _ _ Look (proj1 M) Call)as Same.
lazymatch type of Rest with lreach _ ?u _ _=>set(b:=u)in * end.
assert(Hb:has_word b(strlit "h")h)by(apply bind_other;assumption).
assert(Pb:has_word b(strlit "pl")pl)by(apply bind_other;assumption).
destruct(Tail F b caller h pl q args (mapped_preserved _ _ _ _ Call M) Hb Pb Fit Rest C)as(v & At & Lex & Mv & Hv & Pv & Keep).
exists v;split;[exact(reached_trans _ _ _ _ _ _ Atb At)|];repeat first[assumption|split];intros a Lo;rewrite Keep by exact Lo;unfold b;cbn[set_var set_locals memory];now rewrite Same.
Qed.
Theorem copy_fields_before_builder:copy_before_builder after_ommers_hash.
Proof.
unfold after_ommers_hash,byte_tail,marked_tail;cbn[prefix_target byte_prefix payload_header_body function_body guestFn_payload_header body].
repeat first[exact copy_here|eapply copy_store;[reflexivity|vm_compute;reflexivity|]|apply copy_alloc;[discriminate|discriminate|]].
Qed.
End Qz18cf.

Module Qz18d0.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Qz18cf Qz8f8 Qz18cc Qz8f6 Qz362 Qze7 Qz698 Qz9d Qz7 Qz41a Qz1c4 Qz42 Qz18 Qz3 Qz5 Qz1 Qz81 Qz31e Qz1010 Qze3.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Theorem hash_before_builder {F}(s caller:state 64 F) q args hdr pl tmp oh st pad frontier:
mapped s ->has_word s(strlit "h")hdr ->has_word s(strlit "pl")pl ->has_word s(strlit "tmp")tmp ->has_word s(strlit "oh")oh ->
keccak_scratch_layout s st pad frontier ->w2n hdr+248<=dimword 64 ->w2n hdr<=w2n tmp ->
w2n hdr<=w2n oh ->w2n oh+32<=dimword 64 ->
lreach(Seq byte_command byte_tail)s q caller ->calls_here q(strlit "build_mpt_indexed")args ->
exists pre,reached(Seq byte_command byte_tail)s limit_store_tail pre /\lreach limit_store_tail pre q caller /\mapped pre /\
has_word pre(strlit "h")hdr /\has_word pre(strlit "pl")pl /\
forall a,w2n frontier<=w2n a ->w2n a+8<=w2n hdr ->memory pre a=memory s a.
Proof.
intros M H P Tmp Out (St & Pad & As & Ap & Bst & Bp) Fit Bt Bo Of Path C.
destruct(reached_call_after_sequence _ _ _ _ _ _ _ Path C eq_refl)as(b & Byte & More).
destruct(byte_write_range (loc "tmp") (panLang.Const(n2w 192)) s b tmp (w2n tmp) 1 Tmp ltac:(lia) Byte)as(LocB & GlB & ByteMem).
rewrite ommers_hash_site in More;destruct(reached_call_after_sequence _ _ _ _ _ _ _ More C eq_refl)as(c & Hash & Rest).
pose proof(mapped_preserved _ _ _ _ Byte M)as Mb;pose proof(mapped_preserved _ _ _ _ Hash Mb)as Mc.
assert(O:eval b(loc "oh")=Some(ValWord oh))by(change(FLOOKUP(locals b)(strlit "oh")=Some(ValWord oh));rewrite LocB;exact Out).
pose proof(discard_call_locals _ _ _ _ Hash)as LocC.
assert(Hc:has_word c(strlit "h")hdr)by(unfold has_word;rewrite LocC,LocB;exact H).
assert(Pc:has_word c(strlit "pl")pl)by(unfold has_word;rewrite LocC,LocB;exact P).
destruct(copy_fields_before_builder F c caller hdr pl q args Mc Hc Pc Fit Rest C)as(pre & At & Lex & Mp & Hp & Pp & Mem).
exists pre;split.
- eapply reached_trans;[|exact At];eapply reached_child;[|apply seq_right_run,Hash].
rewrite <-ommers_hash_site;eapply reached_child;[apply reached_root|apply seq_right_run,Byte].
- split;[exact Lex|split;[exact Mp|split;[exact Hp|split;[exact Pp|]]]].
intros a Low Below;rewrite Mem by lia.
rewrite(keccak_preserves_low_cell b c (loc "tmp")(panLang.Const(n2w 1))(loc "oh") st pad oh (n2w 1) a (proj1 Mb)
ltac:(rewrite GlB;exact St) ltac:(rewrite GlB;exact Pad) O eq_refl As Ap ltac:(lia) ltac:(lia) ltac:(lia) Of Hash).
apply ByteMem;left;lia.
Qed.
End Qz18d0.

Module Qz18d1.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Qz18ce Qz18d0 Qz18cd Qz8f6 Qz8f7 Qz8fc Qz362 Qz41a Qz1c4 Qz44f Qz42 Qz18 Qz3 Qz5 Qz1 Qz81 Qz31e Qz1010 Qze3 Qz159 Qz4f Qz8fe Qz8f3 Qz3ab Qz17c Qz8eb Qz6ad.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Theorem header_metadata_before_builder {F}(s caller:state 64 F) q args hdr si pl st pad:
mapped s ->has_word s(strlit "si")si ->memory s si=panSem.Word pl ->heap_ptr_at s hdr ->8<=w2n hdr ->
w2n hdr<=w2n heap_limit ->sponge_block_table s hdr ->keccak_scratch_layout s st pad sponge_frontier ->
lreach payload_header_body s q caller ->calls_here q(strlit "build_mpt_indexed")args ->
exists pre,reached payload_header_body s limit_store_tail pre /\lreach limit_store_tail pre q caller /\mapped pre /\
has_word pre(strlit "h")hdr /\has_word pre(strlit "pl")pl /\allocated_through(w2n hdr)(globals pre) /\sponge_block_table pre hdr /\
forall a,w2n sponge_frontier<=w2n a ->w2n a+8<=w2n hdr ->memory pre a=memory s a.
Proof.
intros M Si Obj Ptr Low Cap Table Layout Path C.
destruct(reached_header_alloc_before_builder s caller si pl hdr q args M Si Obj Ptr Low Cap Path C)
as(u & ToU & Rest & Mu & H & P & G & Old & Room & Fit).
set(oh:=heap_next hdr(n2w 248))in *.
assert(Hu:heap_ptr_at u oh)by(unfold heap_ptr_at;rewrite G,FLOOKUP_UPDATE;reflexivity).
destruct(builder_after_literal_alloc u caller (strlit "oh") header_tmp_alloc 32 oh q args Mu Hu Fit eq_refl Rest C)
as(d & ToD & Rd & Md & Ld & Memd & Gd & Second & Cap2).
set(tmp:=heap_next oh(n2w 32)) in *.
assert(Hd:heap_ptr_at d tmp)by(unfold heap_ptr_at;rewrite Gd,FLOOKUP_UPDATE;reflexivity).
destruct(builder_after_literal_alloc d caller (strlit "tmp") (Seq byte_command byte_tail) 8 tmp q args Md Hd Cap2 eq_refl Rd C)
as(e & ToE & Re & Me & Le & Meme & Ge & Third & Cap3).
assert(He:has_word e(strlit "h")hdr)by(unfold has_word;rewrite Le,Ld,!FLOOKUP_UPDATE;exact H).
assert(Pe:has_word e(strlit "pl")pl)by(unfold has_word;rewrite Le,Ld,!FLOOKUP_UPDATE;exact P).
assert(Oe:has_word e(strlit "oh")oh)by(unfold has_word;rewrite Le,Ld,!FLOOKUP_UPDATE;reflexivity).
assert(Te:has_word e(strlit "tmp")tmp)by(unfold has_word;rewrite Le,FLOOKUP_UPDATE;reflexivity).
assert(Ke:keccak_scratch_layout e st pad sponge_frontier)by(unfold keccak_scratch_layout;rewrite Ge,Gd,G,!FLOOKUP_UPDATE;exact Layout).
destruct(hash_before_builder e caller q args hdr pl tmp oh st pad sponge_frontier Me He Pe Te Oe Ke
ltac:(pose proof(w2n_lt oh);lia) ltac:(lia) ltac:(lia) ltac:(pose proof(w2n_lt tmp);lia) Re C)
as(pre & ToPre & Lex & Mp & Hp & Pp & Same).
assert(At:reached payload_header_body s limit_store_tail pre)
by(eapply reached_trans;[exact ToU|];eapply reached_trans;[exact ToD|];eapply reached_trans;[exact ToE|exact ToPre]).
assert(W:forall a,w2n sponge_frontier<=w2n a ->w2n a+8<=w2n hdr ->memory pre a=memory s a)
by(intros a Bot Top;rewrite Same,Meme,Memd,Old by assumption;reflexivity).
exists pre;refine(conj At(conj Lex(conj Mp(conj Hp(conj Pp(conj _ (conj _ W))))))).
- eapply header_copy_heap_floor;[exact(proj1 M)|exists hdr;exact(conj Ptr(conj (N.le_refl _) Cap))|exact At].
- apply(sponge_block_table_frame s pre hdr hdr Table (N.le_refl _));[| |exact W].
+ assert(Key:keeps_key(strlit "bs")after_init_name payload_header_body=true)by(vm_compute;reflexivity).
exact(proj2(reached_keeps_key _ _ (proj1 block_pointer_after_init) _ s _ pre (proj1 M) Key At)).
+ rewrite(proj2 M),(proj2 Mp);reflexivity.
Qed.
End Qz18d1.

Module Qz18d2.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Qz18ce Qz18d0 Qz18cd Qz8f6 Qz8f7 Qz8fc Qz362 Qz41a Qz1c4 Qz44f Qz42 Qz18 Qz3 Qz5 Qz1 Qz81 Qz31e Qz1010 Qze3 Qz159 Qz4f Qz8fe Qz8f3 Qz3ab Qz17c Qz8eb Qz6ad.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Ast.
Import Qz3bc Qz900 Qze0 Qz51 Qz170 Qze7 Qz150 Qz18cc Qz1011.
Definition builder_length_prefix p:=forall F(s t:state 64 F) site args hdr,
mapped s ->has_word s(strlit "h")hdr ->w2n hdr+248<=dimword 64 ->allocated_through(w2n hdr)(globals s) ->
lreach p s site t ->calls_here site(strlit "build_mpt_indexed")args ->
exists u,reached p s header_length_binding u /\lreach header_length_binding u site t /\
has_word u(strlit "h")hdr /\allocated_through(w2n hdr)(globals u) /\
forall a,w2n a+8<=w2n hdr ->memory u a=memory s a.
Lemma builder_length_done:builder_length_prefix header_length_binding.
Proof. intros F s t site args hdr M H Fit Floor E C;exists s;split;[apply reached_root|auto 8]. Qed.
Lemma builder_length_store a v q off:fixed_offset(strlit "h")a=Some off ->off<248 ->builder_length_prefix q ->builder_length_prefix(Seq(panLang.Store a v)q).
Proof.
intros A Small More F s t site args hdr M H Fit Floor E C.
destruct(reached_call_after_sequence _ _ _ _ _ _ _ E C eq_refl)as(z & W & Run).
destruct(store_keeps_bindings _ _ _ _ W)as(L & G).
destruct(More F z t site args hdr (mapped_preserved _ _ _ _ W M) ltac:(unfold has_word;rewrite L;exact H) Fit ltac:(rewrite G;exact Floor) Run C)as(u & At & End & Hu & Credit & Keep).
exists u;split;[eapply reached_trans;[eapply reached_child;[apply reached_root|apply seq_right_run,W]|exact At]|split;[exact End|split;[exact Hu|split;[exact Credit|]]]].
intros cell Low;rewrite(Keep cell Low);exact(proj2(proj2(header_store_frame a v off A Small F s z hdr cell M H Fit Low W))).
Qed.
Lemma builder_length_decl k sh e q:k<>strlit "h" ->builder_length_prefix q ->builder_length_prefix(Dec k sh e q).
Proof.
intros Ne More F s t site args hdr M H Fit Floor E C.
destruct(lreach_first _ _ _ _ E)as[(-> & _)|(r & u & Edge & Run)];[contradiction|].
assert(At:reached(Dec k sh e q)s r u)by(eapply reached_child;[apply reached_root|apply lchild_child,Edge]).
inversion Edge;subst.
destruct(More F (set_var k val s) t site args hdr M (bind_other s k val _ hdr Ne H) Fit Floor Run C)as(z & Site & End & Hz & Credit & Keep).
exists z;split;[eapply reached_trans;[exact At|exact Site]|auto 8].
Qed.
Lemma builder_length_alloc k n q:k<>strlit "h" ->n<dimword 64 ->builder_length_prefix q ->
builder_length_prefix(DecCall k One(strlit "alloc")[panLang.Const(n2w n)]q).
Proof.
intros Ne Small More F s t site args hdr M H Fit (hp & Hp & Low & Hi) E C.
destruct(builder_after_literal_alloc s t k q n hp site args M Hp Hi Small E C)
as(b & At & Run & Mb & L & Mem & G & Space & Lim).
assert(Hb:has_word b(strlit "h")hdr)by(unfold has_word;rewrite L,FLOOKUP_UPDATE;destruct(decide _);[congruence|exact H]).
assert(Credit:allocated_through(w2n hdr)(globals b))by(exists(heap_next hp(n2w n));split;[rewrite G,FLOOKUP_UPDATE;reflexivity|lia]).
destruct(More F b t site args hdr Mb Hb Fit Credit Run C)as(z & Site & End & Hz & Cz & Keep).
exists z;split;[eapply reached_trans;[exact At|exact Site]|split;[exact End|split;[exact Hz|split;[exact Cz|]]]].
intros cell Below;rewrite(Keep cell Below),Mem;reflexivity.
Qed.

Lemma builder_length_zero_alloc name n q:strlit name<>strlit "h" ->n+32<dimword 64 ->builder_length_prefix q ->
builder_length_prefix(DecCall(strlit name) One(strlit "alloc")[panLang.Const(n2w n)](Seq(dynamic_clear(loc name)(panLang.Const(n2w n)))q)).
Proof.
intros Ne Small More F s t site args hdr M H Fit (hp & Hp & Low & Hi) E C.
destruct(builder_after_literal_alloc s t (strlit name) _ n hp site args M Hp Hi ltac:(lia) E C)
as(b & At & Run & Mb & L & Mem & G & Space & Lim).
assert(Hb:has_word b(strlit "h")hdr)by(unfold has_word;rewrite L,FLOOKUP_UPDATE;destruct(decide _);[congruence|exact H]).
assert(K:has_word b(strlit name)hp)by(unfold has_word;rewrite L,FLOOKUP_UPDATE;destruct(decide _);congruence).
destruct(reached_call_after_sequence _ _ _ _ _ _ _ Run C eq_refl)as(z & Clear & Tail).
destruct(dynamic_clear_range b z (loc name)(panLang.Const(n2w n)) hp n (proj1 Mb) K eq_refl Small ltac:(pose proof(w2n_lt(heap_next hp(n2w n)));lia) Clear)as(Lz & Gz & Same).
assert(Credit:allocated_through(w2n hdr)(globals z))by(exists(heap_next hp(n2w n));split;[rewrite Gz,G,FLOOKUP_UPDATE;reflexivity|lia]).
destruct(More F z t site args hdr (mapped_preserved _ _ _ _ Clear Mb) ltac:(unfold has_word;rewrite Lz;exact Hb) Fit Credit Tail C)as(u & Site & End & Hz & Cz & Keep).
exists u;split;[eapply reached_trans;[eapply reached_child;[exact At|apply seq_right_run,Clear]|exact Site]|split;[exact End|split;[exact Hz|split;[exact Cz|]]]].
intros cell Below;assert(Enough:w2n cell+8<=w2n hp)by lia;rewrite(Keep cell Below),(Same cell (or_introl Enough)),Mem;reflexivity.
Qed.
Theorem metadata_before_builder_length:builder_length_prefix limit_store_tail.
Proof.
unfold limit_store_tail,Qz362.copy_tail;cbn[marked_tail prefix_target payload_header_body function_body guestFn_payload_header body].
repeat first[exact builder_length_done|eapply builder_length_store;[reflexivity|vm_compute;reflexivity|]|apply builder_length_decl;[discriminate|]|
apply builder_length_zero_alloc;[discriminate|vm_compute;reflexivity|]|apply builder_length_alloc;[discriminate|vm_compute;reflexivity|]].
Qed.
End Qz18d2.

Module Qz18d3.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Qz18ce Qz18d0 Qz18cd Qz8f6 Qz8f7 Qz8fc Qz362 Qz41a Qz1c4 Qz44f Qz42 Qz18 Qz3 Qz5 Qz1 Qz81 Qz31e Qz1010 Qze3 Qz159 Qz4f Qz8fe Qz8f3 Qz3ab Qz17c Qz8eb Qz6ad.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Ast.
Import Qz18d1 Qzb03 Qz18d2 Qz900 Qz905 Qz173 Qz18cc Qz1011 Qz1c5 Qzb1d Qz2ac.
Import Qzae4 Qzb01 Qzae6 Qzae5 Qze0 Qzb05 Qz67 Qz1019 Qz7c1 Qz3ac Qz2db Qz3ae Qz318 Qz8fe.
Definition literal32(sh:shape)(args:list(exp 64)):bool:=match sh,args with One,[panLang.Const z]=>bool_decide(z=n2w 32)|_,_=>false end.
Lemma literal32_sound sh args:literal32 sh args=true ->sh=One /\args=[panLang.Const(n2w 32)].
Proof.
destruct sh,args as[|a rest];try discriminate;destruct a;try discriminate;destruct rest;try discriminate.
intro E;apply bool_decide_spec in E;subst;auto.
Qed.
Fixpoint reaches_alloc32 (mark:prog 64->bool) key (p:prog 64):bool:=
if mark p then false else match p with
|Dec _ _ _ q|Seq _ q=>reaches_alloc32 mark key q
|DecCall k sh f args q=>if (bool_decide(k=key /\f=strlit "alloc") &&literal32 sh args)%bool
then byte_spine_slot mark key q else reaches_alloc32 mark key q
|_=>false end.
Lemma allocated_slot_on_path {F} mark target(pre:state 64 F) p s root(start:state 64 F) key low:
caller_path mark target pre p s ->reaches_alloc32 mark key p=true ->
reached root start p s ->mapped start ->
(forall q t,reached root start (DecCall key One(strlit "alloc")[panLang.Const(n2w 32)]q)t ->allocated_through low(globals t)) ->
exists dst,has_word pre key dst /\low<=w2n dst /\w2n dst+32<=w2n heap_limit.
Proof.
intros Path;induction Path;intros Test At M Floor;cbn[reaches_alloc32]in Test.
- destruct target;cbn[reaches_alloc32]in Test;rewrite H in Test;discriminate.
- rewrite H in Test;eapply IHPath;[exact Test|eapply reached_child;[exact At|eapply dec_run;eassumption]|exact M|exact Floor].
- rewrite H in Test;eapply IHPath;[exact Test|eapply reached_child;[exact At|eapply seq_right_run;eassumption]|exact M|exact Floor].
- rewrite H in Test;destruct(_ && _)%bool eqn:B in Test.
+ apply andb_true_iff in B as(Name & Lit);apply bool_decide_spec in Name;destruct Name as(-> & ->);apply literal32_sound in Lit as(-> & ->).
destruct(Floor q s At)as(dst & Hp & Low & Cap).
pose proof(path_mapped _ _ _ _ M At)as Ms.
destruct(entry_locals s _ _ pc ls rt _ _ _ [ValWord(n2w 32)] (proj1 Ms) alloc_lookup_fields H0 eq_refl)as(-> & ->).
lazymatch type of H1 with evaluate(_,?en)=_=>destruct(heap_alloc_return en mid (n2w 32) v (proj1 Ms) eq_refl H1)
as(ptr & Ptr & Room & Limit & -> & Mem & G)end.
change(FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord ptr))in Ptr;rewrite Hp in Ptr;injection Ptr as <-.
exists dst;split;[unfold has_word;rewrite(byte_spine_slot_sound _ _ _ _ _ _ Path Test);cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence|].
specialize(Room Cap);change(w2n dst+32<=w2n(heap_next dst(n2w 32)))in Room;lia.
+ eapply IHPath;[exact Test|eapply reached_child;[exact At|eapply continuation_run;eassumption]|exact M|exact Floor].
Qed.
Lemma header_tx_buffer_on_partial_run {F}(en pre:state 64 F)hdr:
mapped en ->heap_ptr_at en hdr ->w2n hdr<=w2n heap_limit ->reached payload_header_body en Qzb03.indexed_transactions pre ->
exists dst,has_word pre(strlit "txr")dst /\w2n hdr<=w2n dst /\w2n dst+32<=w2n heap_limit.
Proof.
intros M Hp Cap Site;destruct header_trie_single_site as(Closed & Spine).
pose proof(spine_caller_path at_tx_trie header_trie_leaf Closed payload_header_body Spine en pre _ (proj1 M) Site eq_refl)as Path.
assert(Test:reaches_alloc32 at_tx_trie(strlit "txr")payload_header_body=true)by(vm_compute;reflexivity).
apply(allocated_slot_on_path _ _ _ _ _ _ en _ _ Path Test (reached_root _ _) M).
intros q t At;destruct payload_floor_checks as(_ & Marks & Pure & No);destruct permanent_sponge_checks as(C & _).
refine(runtime_heap_floor payload_header_body en (w2n hdr) (proj1 M) _ tx_root_binding (proj2(proj2 tx_root_steps)) Marks Pure _ _ t At eq_refl).
- intros p y args Visit Here;pose proof(excluded_reach _ _ C _ _ _ _ (proj1 M) No Visit)as Off.
destruct p;cbn[calls_here]in Here;try contradiction;destruct Here as[-> _];discriminate Off.
- exists hdr;exact(conj Hp(conj(N.le_refl _)Cap)).
Qed.
End Qz18d3.

Module Qz18d4.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qze1 Qz23 Qz18cb Qz1773 Qzc14 Qz144c Qzc5f Qz144b Qz101e Qz1011 Qzc5b Qzc5a Qz81 Qz31e Qz1010 Qz1 Qz1e Qz18 Qz5 Qz3 Qze3 Qz450 Qz5d5 Qz6f8 Qz8ad Qz4f Qz159 Qz67 Qz18d3 Qz4a.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import Qz104d Qz32b Qz31f Qz318 Qz1c3 Qzfdf Qz51 Qz50 Qz8c Qzd4 Qz2ac Qz44f Qz330 Qz44a Qzfda Qz17c Qz4a Qz38a Qz378.
Local Definition pending_publication(p:prog 64):=match p with
|Seq (Store _ (Var Local k)) _=>bool_decide(k=strlit "rcs")|_=>false end.
Local Example unique_publication_parent:sole_parent pending_publication receipt_alloc.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem pending_descriptor_publication input ctxt s0 k rows tx rc:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
checked_live_saved_pairs start ->reached Qz1e.entry_call start receipt_tail rows ->
has_word rows(strlit "txs")tx ->has_word rows(strlit "rcs")rc ->
exists bo,FLOOKUP(globals rows)(strlit "bo")=Some(ValWord bo) /\memaddrs rows(bo+n2w 24)%w /\
gas_cell rows bo 24=Word tx /\w2n sponge_frontier<=w2n bo /\w2n bo+88<=w2n tx.
Proof.
intros D start Sites At Tx Rc.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
pose proof(declaration_base _ _ _ D)as Base.
destruct(recover_sole_parent _ _ _ _ _ unique_publication_parent (proj1 M) At eq_refl)as(u & Pub & Edge).
destruct(reached_array_publication_locals start u M Base Sites Pub)
as(bo & arr & w & top & (init & Seen & Heap) & A & _ & Bo & Dom & Slot & Gap & _).
destruct(output_record_permanent_floor start init output_init M Base eq_refl Seen)as(ptr & Hp & Low & _).
unfold heap_ptr_at in Heap;rewrite Heap in Hp;injection Hp as <-.
assert(C:code u=guest_table)by exact(path_code _ _ (proj1 M) _ _ Pub).
inversion Edge;subst.
- match goal with H:Qz81.entry_call _ _ _ _ _ _ |- _=>destruct H as(vs & Args & Look & Tick)end.
unfold lookup_code in Look;rewrite C,alloc_lookup_fields in Look;destruct(_ && _)%bool in Look;discriminate Look.
- match goal with H:Qz81.entry_call _ _ _ _ _ _ |- _=>destruct H as(vs & Args & Look & Tick)end.
destruct(count_bytes_read u vs Args)as(n & N & ->).
destruct(entry_locals u _ _ _ _ _ _ _ _ _ C alloc_lookup_fields (ex_intro _ _ (conj Args(conj Look Tick))) Args)as(Sh & Ls).
unfold lookup_code in Look;rewrite C,alloc_lookup_fields in Look;destruct(_ && _)%bool in Look;[injection Look as <- _ _|discriminate].
match goal with E:evaluate(_,?en)=(Some(panSem.Return ?rv),?z) |- _=>
destruct(heap_alloc_return en z (array_bytes n) rv C ltac:(subst;reflexivity) E)
as(old & Hp & Space & Cap & -> & Mem & G)end.
unfold has_word in Tx;cbn[set_var set_locals locals]in Tx;rewrite FLOOKUP_UPDATE,A in Tx;injection Tx as <-.
exists bo;cbn[set_var set_locals globals];rewrite G,FLOOKUP_UPDATE;split;[exact Bo|].
split;[rewrite(proj2(path_mapped _ _ _ _ M At)),<-(proj2(path_mapped _ _ _ _ M Pub));exact Dom|].
unfold gas_cell in *;cbn[set_var set_locals memory];rewrite Mem;auto.
Qed.
End Qz18d4.

Module Qz18d5.
Import Base Classical.
Import words.
Import panSem.
Import Qz378 Qzaff Qzb5b Qz82c Qz4a Qzb5c Qz69.
Open Scope N_scope.

Definition descriptor_prefix_assertion(arr h:word 64)(count:N):heap_assertion.
Proof.
refine {|cells:=fun a=>exists j,j<count /\(a=(arr+n2w(16*j))%w \/a=tx_length_cell arr j);
holds:=fun m=>forall j,j<count ->exists ptr len,m(arr+n2w(16*j))%w=Word ptr /\
m(tx_length_cell arr j)=Word len /\indexed_value_range h ptr len /\len<>n2w 0|}.
intros m next Same Old j J;destruct(Old j J)as(ptr & len & P & L & R).
exists ptr,len;rewrite !Same;[auto|exists j;auto|exists j;auto].
Defined.




Theorem descriptor_prefix_append {F}(s t:state 64 F) arr h i ptr len:
w2n arr+16*(i+1)<=w2n h ->indexed_descriptor_values s arr h i ->
indexed_value_range h ptr len ->len<>n2w 0 ->
memory t(arr+n2w(16*i))%w=Word ptr ->memory t(tx_length_cell arr i)=Word len ->
(forall a,a<>(arr+n2w(16*i))%w ->a<>tx_length_cell arr i ->memory t a=memory s a) ->
indexed_descriptor_values t arr h (i+1).
Proof.
intros Room Old R Nz Ptr Len Keep.
set(written:=fun a=>a=(arr+n2w(16*i))%w \/a=tx_length_cell arr i).
assert(W:writes_within written(memory s)(memory t))by(intros a N;apply Keep;unfold written in N;tauto).
assert(Apart:disjoint_cells(cells(descriptor_prefix_assertion arr h i))written).
{ intros a(j & J & [->| ->])[Eq|Eq];apply(f_equal w2n)in Eq;unfold tx_length_cell in Eq;
rewrite !frame_slot_offset in Eq by(pose proof(w2n_lt h);lia);lia. }
pose proof(heap_frame (descriptor_prefix_assertion arr h i) written (memory s)(memory t) W Apart Old)as Prior.
intros j J;destruct(N.eq_dec j i)as[->|Ne];[exists ptr,len;auto|apply Prior;lia].
Qed.
End Qz18d5.

Module Qz18d6.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qz15ee Qz18d5 Qzaff Qzb5b Qz82c Qz69 Qz1 Qz1af Qzd4 Qz378.
Open Scope N_scope.
Local Opaque evaluate.
Theorem append_execution_descriptor {F}(s u t:state 64 F) bo arr h i off key ptr len frame:
FLOOKUP(globals s)(strlit "bo")=Some(ValWord bo) ->memaddrs s(bo+n2w off)%w ->
gas_cell s bo off=Word arr ->has_word s(strlit "index")(n2w i) ->
FLOOKUP(locals s)key=Some(panSem.RStruct[ValWord ptr;ValWord len]) ->
(bo+n2w off)%w<>slice_address arr(n2w i) ->
w2n arr+16*(i+1)<=w2n h ->indexed_value_range h ptr len ->len<>n2w 0 ->
indexed_descriptor_values s arr h i ->holds frame(memory s) ->
disjoint_cells(cells frame)(fun a=>a=(arr+n2w(16*i))%w \/a=tx_length_cell arr i) ->
evaluate(output_descriptor_store off key false,s)=(None,u) ->evaluate(output_descriptor_store off key true,u)=(None,t) ->
indexed_descriptor_values t arr h(i+1) /\holds frame(memory t).
Proof.
intros Bo D W Ix Value Away Room Range Nonzero Prefix Frame Sep First Second.
destruct(execution_descriptor_stores s u t bo arr (n2w i) off key ptr len Bo D W Ix Value Away First Second)
as(Ptr & Len & Other).
destruct(descriptor_offset arr i 8)as[Low High];rewrite N.mul_comm in Low,High.
rewrite Low in Ptr;rewrite High in Len;rewrite High,Low in Other.
split.
- exact(descriptor_prefix_append s t arr h i ptr len Room Prefix Range Nonzero Ptr Len Other).
- eapply(heap_frame frame _ (memory s)(memory t));[|exact Sep|exact Frame].
intros a Out;apply Other;tauto.
Qed.
End Qz18d6.

Module Qz18d7.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qz15ee Qz18d5 Qzaff Qzb5b Qz82c Qz69 Qz1 Qz1af Qzd4 Qz378.
Open Scope N_scope.
Local Opaque evaluate.
Import Qz18d6 Qz4a.
Lemma prefix_cell_range arr h n a:cells(descriptor_prefix_assertion arr h n)a ->
w2n arr+16*n<=w2n h ->w2n arr<=w2n a /\w2n a+8<=w2n arr+16*n.
Proof.
intros (j & J & [->| ->]) Fit.
- rewrite(frame_slot_offset arr (16*j))by(pose proof(w2n_lt h);lia);lia.
- unfold tx_length_cell;rewrite(frame_slot_offset arr (16*j+8))by(pose proof(w2n_lt h);lia);lia.
Qed.
Lemma store_disjoint_prefix src other h i k:
w2n src+16*(i+1)<=w2n h ->w2n other+16*k<=w2n h ->
(w2n src+16*(i+1)<=w2n other \/w2n other+16*k<=w2n src) ->
disjoint_cells(cells(descriptor_prefix_assertion other h k))(fun a=>a=(src+n2w(16*i))%w \/a=tx_length_cell src i).
Proof.
intros Fit Other Order a Cell Write;pose proof(prefix_cell_range _ _ _ _ Cell Other)as Old.
assert(New:cells(descriptor_prefix_assertion src h(i+1))a)by(exists i;split;[lia|exact Write]).
pose proof(prefix_cell_range _ _ _ _ New Fit);lia.
Qed.
Theorem append_with_companion_array {F}(s u t:state 64 F) bo arr other mark i k off key ptr len:
FLOOKUP(globals s)(strlit "bo")=Some(ValWord bo) ->memaddrs s(bo+n2w off)%w ->
gas_cell s bo off=Word arr ->has_word s(strlit "index")(n2w i) ->
FLOOKUP(locals s)key=Some(panSem.RStruct[ValWord ptr;ValWord len]) ->
(bo+n2w off)%w<>slice_address arr(n2w i) ->
w2n arr+16*(i+1)<=w2n mark ->w2n other+16*k<=w2n mark ->
(w2n arr+16*(i+1)<=w2n other \/w2n other+16*k<=w2n arr) ->
indexed_value_range mark ptr len ->len<>n2w 0 ->
indexed_descriptor_values s arr mark i ->indexed_descriptor_values s other mark k ->
evaluate(output_descriptor_store off key false,s)=(None,u) ->evaluate(output_descriptor_store off key true,u)=(None,t) ->
indexed_descriptor_values t arr mark(i+1) /\indexed_descriptor_values t other mark k.
Proof.
intros Bo Slot Array Ix Value Away Fit Room Order Range Nz Prefix Other First Second.
exact(append_execution_descriptor s u t bo arr mark i off key ptr len (descriptor_prefix_assertion other mark k)
Bo Slot Array Ix Value Away Fit Range Nz Prefix Other (store_disjoint_prefix arr other mark i k Fit Room Order) First Second).
Qed.
End Qz18d7.

Module Qz18d8.
Import Base Classical.
Import words.
Import panSem.
Import Parameters.
Import Ast.
Import Qz5c1 Qz15f7 Qz1608 Qzbb3 Qzaff Qzb56 Qz18 Qz159 Qz76 Qz44f Qz41a Qz4a Qz4f Qz63 Qz3.
Open Scope N_scope.
Local Opaque evaluate guestAst.
Local Lemma descriptor_length (n:N):1<=n<=heapEnd ->
w2n(n2w n:word 64)=n /\(n2w n:word 64)<>n2w 0.
Proof.
intros Range;assert(Hi:heapEnd<dimword 64)by(vm_compute;reflexivity).
assert(E:w2n(n2w n:word 64)=n)by(rewrite w2n_n2w,N.mod_small;lia).
split;[exact E|intro Z;apply(f_equal w2n)in Z;rewrite E in Z;change(n=0)in Z;lia].
Qed.
Theorem returned_transaction_descriptor {F}(s t:state 64 F) hp fp sp mark ret:
mapped s ->arena_pointers s hp fp sp ->ordered_arenas hp fp sp ->
w2n sponge_frontier<=w2n hp ->w2n hp+17<=w2n mark ->w2n mark<=w2n heap_limit ->
evaluate(function_body guestFn_encode_transaction,s)=(Some(panSem.Return ret),t) ->
exists ptr len,ret=panSem.RStruct[ValWord ptr;ValWord len] /\indexed_value_range mark ptr len /\len<>n2w 0.
Proof.
intros M A O Low Room Cap Run;destruct(wrapper_encoding_result s t hp fp sp ret M A O Run)as[Result _].
assert(Floor:256<=w2n hp)by(change(w2n sponge_frontier)with 2701132496 in Low;lia).
destruct(Result Floor)as(ptr & n & Bound & Size & ->);destruct(descriptor_length n Size)as[E Nz].
exists ptr,(n2w n);split;[reflexivity|split;[apply heap_buffer_indexed_value;lia|exact Nz]].
Qed.
Theorem returned_receipt_descriptor {F}(s t:state 64 F) hp st pad front mark ret:
mapped s ->heap_ptr_at s hp ->keccak_scratch_layout s st pad front ->
w2n sponge_frontier<=w2n hp ->w2n hp+9<=w2n mark ->w2n mark<=w2n heap_limit ->
evaluate(function_body guestFn_encode_receipt,s)=(Some(panSem.Return ret),t) ->
exists ptr len,ret=panSem.RStruct[ValWord ptr;ValWord len] /\indexed_value_range mark ptr len /\len<>n2w 0.
Proof.
intros M H S Low Room Cap Run;destruct(encoded_receipt_result s t hp st pad front ret M H ltac:(lia) S Run)as[Result _].
assert(Floor:64<=w2n hp)by(change(w2n sponge_frontier)with 2701132496 in Low;lia).
destruct(Result eq_refl eq_refl Floor)as(ptr & n & Dest & Size & ->);destruct(descriptor_length n Size)as[E Nz].
assert(P:w2n hp<=w2n ptr<=w2n hp+1).
{ destruct Dest as[->| ->];[lia|rewrite frame_slot_offset by(pose proof(w2n_lt mark);lia);lia]. }
exists ptr,(n2w n);split;[reflexivity|split;[apply heap_buffer_indexed_value;lia|exact Nz]].
Qed.
End Qz18d8.

Module Qz18d9.
Import Qz10 Qzc.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem.
Import Ast.
Import SourceSemantics.
Import Qz1c2 Qz1c7 Qz26 Qz2 Qz1 Qzf Qz5 Qz3 Qz4f Qze7.
Open Scope N_scope.
Import Qz71f Qzc5a Qz81 Qzb5b.
Definition output_descriptor_prefixes {F}(s:state 64 F)tx rc mark i:=
indexed_descriptor_values s tx mark i /\indexed_descriptor_values s rc mark i.
End Qz18d9.

Module Qz18da.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Qz81 Qzdf Qz42.
Import extra.
Import Qze0 Qz81.
Local Opaque evaluate.
Lemma returning_pair_store_site {F} k sh f args p q tail (s t:state 64 F)ret vs pc ls rt val z mid after:
let binding:=DecCall k sh f args (Seq p(Seq q tail)) in let bound:=set_var k val(set_locals(locals s)z)in
evaluate(binding,s)=(Some(panSem.Return ret),t) ->OPT_MMAP(eval s)args=Some vs ->
lookup_code(code s)f vs=Some(pc,(ls,rt)) ->evaluate(pc,set_locals ls(dec_clock s))=(Some(panSem.Return val),z) ->
evaluate(p,bound)=(None,mid) ->evaluate(q,mid)=(None,after) ->reached binding s tail after.
Proof.
intros binding bound Run A L Body First Second.
destruct(returning_binding _ _ _ _ _ _ _ _ _ _ (reached_root binding s) Run)
as(vals & pc' & ls' & rt' & val' & z' & last & A' & L' & _ & Body' & At & _).
rewrite A in A';injection A' as <-;rewrite L in L';injection L' as <- <- <-;rewrite Body in Body';injection Body' as <- <-.
eapply reached_child;[eapply reached_child;[exact At|apply seq_right_run;exact First]|apply seq_right_run;exact Second].
Qed.
End Qz18da.

Module Qz18db.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qz15ee Qz18d5 Qzaff Qzb5b Qz82c Qz69 Qz1 Qz1af Qzd4 Qz378.
Open Scope N_scope.
Local Opaque evaluate.
Import Qz18d7 Qz18d6 Qz18d8 Qzbb3 Qz38a Qzbb4 Qz81 Qz18 Qz5 Qz173 Qz1c6 Qz67 Qz18d9 Qz4a Qz63 Qz4f Qz159 Qz44f Qz23 Qz3.
Import panLang.
Import panProps.
Import Ast.
Local Opaque evaluate guest_table.
Import Qz18da.
Import Qz51.
Theorem transaction_encoding_appends_at_site {F}(s t:state 64 F)ret bo tx rc mark hp fp sp i:
mapped s ->arena_pointers s hp fp sp ->ordered_arenas hp fp sp ->
FLOOKUP(globals s)(strlit "bo")=Some(ValWord bo) ->memaddrs s(bo+n2w 24)%w ->
gas_cell s bo 24=Word tx ->has_word s(strlit "index")(n2w i) ->
w2n bo+88<=w2n tx ->w2n tx+16*(i+1)<=w2n rc ->w2n rc+16*i<=w2n hp ->
w2n sponge_frontier<=w2n hp ->w2n hp+17<=w2n mark ->w2n mark<=w2n heap_limit ->
output_descriptor_prefixes s tx rc mark i ->evaluate(from_encoding,s)=(Some(panSem.Return ret),t) ->
exists (v finish:state 64 F),reached from_encoding s descriptor_tail v /\has_word v(strlit "index")(n2w i) /\evaluate(descriptor_tail,v)=(Some(panSem.Return ret),finish) /\memory t=memory finish /\
indexed_descriptor_values v tx mark(i+1) /\indexed_descriptor_values v rc mark i.
Proof.
intros M A O Bo Dom Slot Index BoLow Order Fit Front Room Cap [Tx Rc] Run.
destruct(returned_bind_state _ _ _ _ _ _ _ _ Run)as(vs & pc & ls & rt & val & z & finish & Args & Look & Wrap & End & ->).
assert(Fn:FLOOKUP guest_table(strlit "encode_transaction")=Some([(strlit "tx",One)],(function_body guestFn_encode_transaction,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ (proj1 M) Fn Look)as ->.
set(en:=set_locals ls(dec_clock s))in *.
destruct(returned_transaction_descriptor en z hp fp sp mark val M A O Front Room Cap Wrap)as(ptr & len & -> & Range & Nz).
set(u:=set_var(strlit "enc")(panSem.RStruct[ValWord ptr;ValWord len])(set_locals(locals s)z))in *.
destruct(proj2(wrapper_encoding_result en z hp fp sp _ M A O Wrap))as(next & P & Ord & Grow & Keep).
assert(Old:forall arr,w2n arr+16*i<=w2n hp ->indexed_descriptor_values s arr mark i ->indexed_descriptor_values u arr mark i).
{ intros arr Bound H;apply(holds_local(descriptor_prefix_assertion arr mark i)(memory s)(memory u));[|exact H].
intros a Cell;apply Keep;pose proof(prefix_cell_range arr mark i a Cell ltac:(lia));lia. }
assert(BoU:FLOOKUP(globals u)(strlit "bo")=Some(ValWord bo))by(change(FLOOKUP(globals z)(strlit "bo")=Some(ValWord bo));rewrite(encoding_keeps_block_pointer en z _ (proj1 M) Wrap);exact Bo).
assert(SlotU:gas_cell u bo 24=Word tx).
{ unfold gas_cell;change(memory z(bo+n2w 24)%w=Word tx);rewrite Keep;[exact Slot|rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia]. }
assert(Du:memaddrs u(bo+n2w 24)%w)by(change(memaddrs z(bo+n2w 24)%w);rewrite(proj1(evaluate_invariants _ _ _ _ Wrap));exact Dom).
assert(Iu:has_word u(strlit "index")(n2w i))by(unfold u,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Index).
assert(Enc:FLOOKUP(locals u)(strlit "enc")=Some(panSem.RStruct[ValWord ptr;ValWord len]))by(unfold u;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(returning_sequence (descriptor_write false) _ u finish ret eq_refl End)as(mid & First & Rest).
destruct(returning_sequence (descriptor_write true) _ mid finish ret eq_refl Rest)as(v & Second & Tail).
assert(Away:(bo+n2w 24)%w<>slice_address tx(n2w i)).
{ intro Eq;apply(f_equal w2n)in Eq;rewrite(proj1(descriptor_offset tx i 8)),!frame_slot_offset in Eq by(pose proof(w2n_lt hp);lia);lia. }
exists v,finish;split.
{ eapply returning_pair_store_site;[exact Run|exact Args|exact Look|exact Wrap|exact First|exact Second]. }
split;[unfold has_word;rewrite(proj1(store_keeps_bindings _ _ _ _ Second)),(proj1(store_keeps_bindings _ _ _ _ First));exact Iu|].
split;[exact Tail|split;[reflexivity|]].
exact(append_with_companion_array u mid v bo tx rc mark i i 24 (strlit "enc") ptr len BoU Du SlotU Iu Enc Away ltac:(lia) ltac:(lia) (or_introl Order) Range Nz (Old tx ltac:(lia) Tx) (Old rc Fit Rc) First Second).
Qed.
End Qz18db.

Module Qz18dc.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qz15ee Qz18d5 Qzaff Qzb5b Qz82c Qz69 Qz1 Qz1af Qzd4 Qz378.
Open Scope N_scope.
Local Opaque evaluate.
Import Qz18d7 Qz18d6 Qz18d8 Qzbb3 Qz38a Qzbb4 Qz81 Qz18 Qz5 Qz173 Qz1c6 Qz67 Qz18d9 Qz4a Qz63 Qz4f Qz159 Qz44f Qz23 Qz3.
Import panLang.
Import panProps.
Import Ast.
Local Opaque evaluate guest_table.
Import Qz18da.
Import Qz18db Qz376 Qz2ac Qze3 Qze1.
Theorem process_transaction_first_append {F}(s t:state 64 F)ret bo tx rc mark hp fp sp i:
mapped s ->arena_pointers s hp fp sp ->ordered_arenas hp fp sp ->
FLOOKUP(globals s)(strlit "bo")=Some(ValWord bo) ->memaddrs s(bo+n2w 24)%w ->
gas_cell s bo 24=Word tx ->has_word s(strlit "index")(n2w i) ->
w2n bo+88<=w2n tx ->w2n tx+16*(i+1)<=w2n rc ->w2n rc+16*i<=w2n hp ->
w2n sponge_frontier<=w2n hp ->w2n mark<=w2n heap_limit ->
(forall enc next,reached tx_body s from_encoding enc ->heap_ptr_at enc next ->w2n next+17<=w2n mark) ->
output_descriptor_prefixes s tx rc mark i ->evaluate(tx_body,s)=(Some(panSem.Return ret),t) ->
exists (v finish:state 64 F),reached tx_body s descriptor_tail v /\has_word v(strlit "index")(n2w i) /\evaluate(descriptor_tail,v)=(Some(panSem.Return ret),finish) /\
memory t=memory finish /\indexed_descriptor_values v tx mark(i+1) /\indexed_descriptor_values v rc mark i.
Proof.
intros M A O Bo Dom Slot Index BoLow Order Fit Front Cap Room [T R] Run.
destruct(transaction_encoding_frame s t ret M Run)as(enc & Site & Whole & Loc & Gb & Old).
assert(Cell:w2n(bo+n2w 24)%w+8<=w2n hp)by(rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia).
destruct(Old _ hp fp sp A O Cell)as(next & P & Ord & Grow & Same).
pose proof(path_mapped _ _ _ _ M Site)as Me.
assert(DomE:memaddrs enc(bo+n2w 24)%w)by(rewrite(proj2 Me),<-(proj2 M);exact Dom).
assert(SlotE:gas_cell enc bo 24=Word tx)by(unfold gas_cell;rewrite Same;exact Slot).
assert(IndexE:has_word enc(strlit "index")(n2w i))by(unfold has_word;rewrite Loc;exact Index).
assert(Keep:forall arr,w2n arr+16*i<=w2n hp -> indexed_descriptor_values s arr mark i ->indexed_descriptor_values enc arr mark i).
{ intros arr Span Init;apply(holds_local(descriptor_prefix_assertion arr mark i)(memory s)(memory enc));[|exact Init].
intros a Owned;pose proof(prefix_cell_range arr mark i a Owned ltac:(specialize(Room enc next Site (proj1 P));lia)).
destruct(Old a hp fp sp A O ltac:(lia))as(_ & _ & _ & _ & Ecell);exact Ecell. }
destruct(transaction_encoding_appends_at_site enc t ret bo tx rc mark next fp sp i Me P Ord (eq_trans Gb Bo) DomE SlotE IndexE BoLow Order ltac:(lia) ltac:(lia) (Room enc next Site (proj1 P)) Cap (conj(Keep tx ltac:(lia) T)(Keep rc Fit R)) Whole)
as(v & finish & At & IndexV & Tail & End & Pair).
exists v,finish;exact(conj(reached_trans _ _ _ _ _ _ Site At)(conj IndexV(conj Tail(conj End Pair)))).
Qed.
End Qz18dc.

Module Qz18dd.
Import Qze6.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qz15ee Qz18d5 Qzaff Qzb5b Qz82c Qz69 Qz1 Qz1af Qzd4 Qz378.
Open Scope N_scope.
Local Opaque evaluate.
Import Qz18d7 Qz18d6 Qz18d8 Qzbb3 Qz38a Qzbb4 Qz81 Qz18 Qz5 Qz173 Qz1c6 Qz67 Qz18d9 Qz4a Qz63 Qz4f Qz159 Qz44f Qz23 Qz3.
Import panLang.
Import panProps.
Import Ast.
Local Opaque evaluate guest_table.
Import Qz1608 Qz41a ProtectedGlobal Qz2b5 Qzf7 Qze0.
Definition receipt_encoding_binding:=match find_binding(strlit "rc")message_continuation with Some p=>p|_=>Skip end.
Definition receipt_encoding_suffix:=match receipt_encoding_binding with DecCall _ _ _ _ (Seq _ (Seq _ tl))=>tl|_=>Skip end.
Local Lemma receipt_keeps_bo {F}:@global_frame (strlit "bo") F (function_body guestFn_encode_receipt).
Proof. apply(full_globals_sound _ _ (preserves_key_sound _ 16));vm_compute;reflexivity. Qed.
Import Qz18da.
Theorem receipt_encoding_appends_at_site {F}(s t:state 64 F)ret bo tx rc mark hp st pad front i:
mapped s ->heap_ptr_at s hp ->keccak_scratch_layout s st pad front ->
FLOOKUP(globals s)(strlit "bo")=Some(ValWord bo) ->memaddrs s(bo+n2w 32)%w ->
gas_cell s bo 32=Word rc ->has_word s(strlit "index")(n2w i) ->
w2n front<=w2n bo ->w2n bo+88<=w2n tx ->w2n tx+16*(i+1)<=w2n rc ->w2n rc+16*(i+1)<=w2n hp ->
w2n sponge_frontier<=w2n hp ->w2n hp+9<=w2n mark ->w2n mark<=w2n heap_limit ->
indexed_descriptor_values s tx mark(i+1) ->indexed_descriptor_values s rc mark i ->
evaluate(receipt_encoding_binding,s)=(Some(panSem.Return ret),t) ->
exists(v finish:state 64 F),reached receipt_encoding_binding s receipt_encoding_suffix v /\evaluate(receipt_encoding_suffix,v)=(Some(panSem.Return ret),finish) /\memory t=memory finish /\
output_descriptor_prefixes v tx rc mark(i+1).
Proof.
intros M A O Bo Dom Slot Index Floor BoLow Order Fit Front Room Cap Tx Rc Run.
destruct(returned_bind_state _ _ _ _ _ _ _ _ Run)as(vs & pc & ls & rt & val & z & finish & Args & Look & Wrap & End & ->).
assert(Fn:FLOOKUP guest_table(strlit "encode_receipt")=Some([(strlit "tx_type",One);(strlit "succeeded",One);(strlit "cumulative_gas",One);(strlit "logs",One)],(function_body guestFn_encode_receipt,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ (proj1 M) Fn Look)as ->.
set(en:=set_locals ls(dec_clock s))in *.
destruct(returned_receipt_descriptor en z hp st pad front mark val M A O Front Room Cap Wrap)as(ptr & len & -> & Range & Nz).
set(u:=set_var(strlit "rc")(panSem.RStruct[ValWord ptr;ValWord len])(set_locals(locals s)z))in *.
pose proof(encoded_receipt_frame en z hp st pad front _ M A ltac:(lia) O Wrap)as Keep.
assert(Old:forall arr k,w2n front<=w2n arr ->w2n arr+16*k<=w2n hp ->indexed_descriptor_values s arr mark k ->indexed_descriptor_values u arr mark k).
{ intros arr k Low Bound H;apply(holds_local(descriptor_prefix_assertion arr mark k)(memory s)(memory u));[|exact H].
intros a Cell;pose proof(prefix_cell_range arr mark k a Cell ltac:(lia));apply Keep;lia. }
assert(BoU:FLOOKUP(globals u)(strlit "bo")=Some(ValWord bo))by(change(FLOOKUP(globals z)(strlit "bo")=Some(ValWord bo));rewrite(receipt_keeps_bo en z _ (proj1 M) Wrap);exact Bo).
assert(SlotU:gas_cell u bo 32=Word rc).
{ unfold gas_cell;change(memory z(bo+n2w 32)%w=Word rc);rewrite Keep;[exact Slot| |];rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia. }
assert(Du:memaddrs u(bo+n2w 32)%w)by(change(memaddrs z(bo+n2w 32)%w);rewrite(proj1(evaluate_invariants _ _ _ _ Wrap));exact Dom).
assert(Iu:has_word u(strlit "index")(n2w i))by(unfold u,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Index).
assert(Enc:FLOOKUP(locals u)(strlit "rc")=Some(panSem.RStruct[ValWord ptr;ValWord len]))by(unfold u;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(returning_sequence (output_descriptor_store 32(strlit "rc")false) _ u finish ret eq_refl End)as(mid & First & Rest).
destruct(returning_sequence (output_descriptor_store 32(strlit "rc")true) _ mid finish ret eq_refl Rest)as(v & Second & Tail).
assert(Away:(bo+n2w 32)%w<>slice_address rc(n2w i)).
{ intro Eq;apply(f_equal w2n)in Eq;rewrite(proj1(descriptor_offset rc i 8)),!frame_slot_offset in Eq by(pose proof(w2n_lt hp);lia);lia. }
exists v,finish;split.
{ eapply returning_pair_store_site;[exact Run|exact Args|exact Look|exact Wrap|exact First|exact Second]. }
split;[exact Tail|split;[reflexivity|]].
destruct(append_with_companion_array u mid v bo rc tx mark i (i+1) 32 (strlit "rc") ptr len BoU Du SlotU Iu Enc Away ltac:(lia) ltac:(lia) (or_intror Order) Range Nz (Old rc i ltac:(lia) ltac:(lia) Rc) (Old tx (i+1) ltac:(lia) ltac:(lia) Tx) First Second)as(R & T);exact(conj T R).
Qed.
End Qz18dd.

Module Qz18de.
Import Qze6.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qz15ee Qz18d5 Qzaff Qzb5b Qz82c Qz69 Qz1 Qz1af Qzd4 Qz378.
Open Scope N_scope.
Local Opaque evaluate.
Import Qz18d7 Qz18d6 Qz18d8 Qzbb3 Qz38a Qzbb4 Qz81 Qz18 Qz5 Qz173 Qz1c6 Qz67 Qz18d9 Qz4a Qz63 Qz4f Qz159 Qz44f Qz23 Qz3.
Import panLang.
Import panProps.
Import Ast.
Import Qz18dd Qze0 Qzc5b Qz320 Qz55.
Example receipt_after_transaction_stores:
prefix_target(bind_key(strlit "rc"))[strlit "index"]descriptor_tail=Some receipt_encoding_binding.
Proof. vm_compute;reflexivity. Qed.
Theorem returning_receipt_after_transaction {F}(s t:state 64 F)ret:
evaluate(descriptor_tail,s)=(Some(panSem.Return ret),t) ->
exists u last,caller_path(bind_key(strlit "rc"))receipt_encoding_binding u descriptor_tail s /\
FLOOKUP(locals u)(strlit "index")=FLOOKUP(locals s)(strlit "index") /\
evaluate(receipt_encoding_binding,u)=(Some(panSem.Return ret),last) /\memory last=memory t /\globals last=globals t.
Proof.
intros Run;destruct(checked_prefix_path _ _ _ _ receipt_after_transaction_stores descriptor_tail s s t ret (reached_root _ _) Run)
as(u & last & Cut & At & Slots & End).
destruct(caller_path_exit_memory _ _ _ _ _ Cut _ _ End)as(finish & Body & Mg);rewrite Run in Body;injection Body as <-.
exists u,last;split;[exact Cut|split;[apply Slots;auto with datatypes|split;[exact End|]]].
split;[exact(eq_sym(f_equal fst Mg))|exact(eq_sym(f_equal snd Mg))].
Qed.
End Qz18de.

Module Qz18df.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qz15ee Qz18d5 Qzaff Qzb5b Qz82c Qz69 Qz1 Qz1af Qzd4 Qz378.
Open Scope N_scope.
Local Opaque evaluate.
Import Qz18d7 Qz18d6 Qz18d8 Qzbb3 Qz38a Qzbb4 Qz81 Qz18 Qz5 Qz173 Qz1c6 Qz67 Qz18d9 Qz4a Qz63 Qz4f Qz159 Qz44f Qz23 Qz3.
Import panLang.
Import panProps.
Import Ast.
Local Opaque evaluate guest_table.
Import Qz18da.
Import Qz18db Qz376 Qz2ac Qze3 Qze1.
Import Qz18dc Qz18de Qz18dd Qze0 Qzc5b Qz144e Qz31e Qz1010 Qz41a.
Definition process_output_layout {F}(s:state 64 F) tx rc (mark:word 64) i:=exists bo hp fp sp,
arena_pointers s hp fp sp /\ordered_arenas hp fp sp /\FLOOKUP(globals s)(strlit "bo")=Some(ValWord bo) /\
memaddrs s(bo+n2w 24)%w /\gas_cell s bo 24=Word tx /\w2n bo+88<=w2n tx /\
w2n tx+16*(i+1)<=w2n rc /\w2n rc+16*i<=w2n hp /\w2n sponge_frontier<=w2n hp /\w2n mark<=w2n heap_limit /\
(forall enc next,reached tx_body s from_encoding enc ->heap_ptr_at enc next ->w2n next+17<=w2n mark) /\
(forall u,reached tx_body s receipt_encoding_binding u ->exists heap st pad front,
heap_ptr_at u heap /\keccak_scratch_layout u st pad front /\FLOOKUP(globals u)(strlit "bo")=Some(ValWord bo) /\
memaddrs u(bo+n2w 32)%w /\gas_cell u bo 32=Word rc /\w2n front<=w2n bo /\w2n rc+16*(i+1)<=w2n heap /\
w2n sponge_frontier<=w2n heap /\w2n heap+9<=w2n mark).
Definition process_output_preservation {F}(s:state 64 F) tx rc mark i:=
(forall v u,reached tx_body s descriptor_tail v ->caller_path(bind_key(strlit "rc"))receipt_encoding_binding u descriptor_tail v ->
indexed_descriptor_values v tx mark(i+1) ->indexed_descriptor_values v rc mark i ->
indexed_descriptor_values u tx mark(i+1) /\indexed_descriptor_values u rc mark i) /\
(forall v finish ret,reached tx_body s receipt_encoding_suffix v ->
evaluate(receipt_encoding_suffix,v)=(Some(panSem.Return ret),finish) ->
output_descriptor_prefixes v tx rc mark(i+1) ->output_descriptor_prefixes finish tx rc mark(i+1)).
Theorem process_transaction_appends_outputs {F}(s t:state 64 F)ret tx rc mark i:
mapped s ->has_word s(strlit "index")(n2w i) ->process_output_layout s tx rc mark i ->
process_output_preservation s tx rc mark i ->output_descriptor_prefixes s tx rc mark i ->
evaluate(tx_body,s)=(Some(panSem.Return ret),t) ->output_descriptor_prefixes t tx rc mark(i+1).
Proof.
intros M Index (bo & hp & fp & sp & A & O & Bo & Dom & Slot & BL & Order & Fit & Front & Cap & Room & Layout) [Middle Suffix] Initial Run.
destruct(process_transaction_first_append s t ret bo tx rc mark hp fp sp i M A O Bo Dom Slot Index BL Order Fit Front Cap Room Initial Run)
as(v & end1 & At & Iv & Tail & Mt & Tx & Rc).
destruct(returning_receipt_after_transaction v end1 ret Tail)as(u & last & Cut & Lu & Receipt & Ml & _).
assert(AtU:reached tx_body s receipt_encoding_binding u)by(eapply reached_trans;[exact At|apply lreach_reached;exact(caller_path_lexical _ _ _ _ _ Cut)]).
destruct(Layout u AtU)as(heap & st & pad & front & H & Scr & Bu & Du & SlotU & Floor & FitU & FrontU & RoomU).
destruct(Middle v u At Cut Tx Rc)as(Tu & Ru).
assert(Iu:has_word u(strlit "index")(n2w i))by(unfold has_word;rewrite Lu;exact Iv).
destruct(receipt_encoding_appends_at_site u last ret bo tx rc mark heap st pad front i (path_mapped _ _ _ _ M AtU) H Scr Bu Du SlotU Iu Floor BL Order FitU FrontU RoomU Cap Tu Ru Receipt)
as(w & finish & Step & End & Mw & Pair).
pose proof(Suffix w finish ret (reached_trans _ _ _ _ _ _ AtU Step) End Pair)as Kept.
unfold output_descriptor_prefixes,indexed_descriptor_values in *;rewrite Mt,<-Ml,Mw;exact Kept.
Qed.
End Qz18df.

Module Qz18e0.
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
Import Qz608 Qz44f Qz44e Qz453.
Import Qz77f Qz173 Qz41a Qz3ae.
Import Qz7c1 Qz8d4.
Import Qz8df Qz1c3 Qzfda Qz876 Qz32a Qz600 Qz5bf Qz3ad Qz3ab Qz5f7 Qz5d5 Qz323 Qz2e0 Qzc5e Qz63 Qz4f Qz18 Qz17c Qz333 Qz3ac Qzf7 Qz318 Qz31e Qz8b8 Qz2ac Qz4f9 Qz31b Qz44a.
Local Opaque guestAst guest_table message_wrapper.
(* The block output record is allocated above the permanent sponge, so every observer of the
   block record sees sponge_frontier<=bo as well as bo+88<=heap_ptr. *)

Import Qzfdf Qz44f Qz44e Qz41a Qze3.
Theorem output_descendant_sponge {F}(s u v:state 64 F) p q:mapped s ->base_addr s=n2w sourceBase ->
alloc_output_mark p=true ->reached Qz1e.entry_call s p u ->reached p u q v ->keccak_scratch_layout v sponge_state_address sponge_pad_address sponge_frontier.
Proof.
intros M Base Mark Path Child;destruct(reach_first _ _ _ _ Path) as [(<- & <-)|(first & t & Edge & Tail)];[discriminate|].
inversion Edge;subst.
match goal with E:Qz81.entry_call _ _ _ _ _ _ |- _=>destruct E as (vs & Args & L & _);
unfold lookup_code in L;rewrite(proj1 M),entry_declaration in L;destruct(_ && _)%bool in L;[injection L as <- _ _|discriminate] end.
lazymatch type of Tail with reached _ ?x _ _=>change(reached(function_body guestFn_main)x p u) in Tail end.
rewrite main_scratch_prefix in Tail.
lazymatch type of Tail with reached _ ?x _ _=>set(entry:=x) in Tail end.
assert(C:code entry=guest_table) by exact(proj1 M).
destruct(before_output_record first_initializer _ entry u p C eq_refl eq_refl Mark Tail) as (a & Mem & T1).
pose proof(evaluate_code_invariant _ _ _ _ Mem) as Ca;rewrite C in Ca.
destruct(before_output_record sha_start _ a u p Ca eq_refl eq_refl Mark T1) as (b & Sha & T2).
pose proof(evaluate_code_invariant _ _ _ _ Sha) as Cb;rewrite Ca in Cb.
destruct(before_output_record sponge_start _ b u p Cb eq_refl eq_refl Mark T2) as (c & Sponge & T3).
exact(fixed_runtime_scratch_layout entry a b c M Base Mem Sha Sponge q v (Qze3.reached_trans _ _ _ _ _ _ T3 Child)).
Qed.
End Qz18e0.

Module Qz18e1.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qze1 Qz23 Qz18cb Qz1773 Qzc14 Qz144c Qzc5f Qz144b Qz101e Qz1011 Qzc5b Qzc5a Qz81 Qz31e Qz1010 Qz1 Qz1e Qz18 Qz5 Qz3 Qze3 Qz450 Qz5d5 Qz6f8 Qz8ad Qz4f Qz159 Qz67 Qz18d3 Qz4a.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import Qz104d Qz32b Qz31f Qz318 Qz1c3 Qzfdf Qz51 Qz50 Qz8c Qzd4 Qz44f Qz330 Qz44a Qzfda Qz17c Qz4a Qz38a Qz378.
Import Qz1c2 Qz173 Qzc5a.
Import Qzc59 Qz63 Qzc58 Qz18df Qz18dd Qz323 Qz3ad Qz3ac Qz5bf Qz18e0 Qz600 Qz3ab Qz876 Qz41a Qz2ac.
Local Definition processor_heap_site(p:prog 64):=process_body_mark p || match p with
|DecCall k _ f _ _=>bool_decide(k=strlit "rc" /\f=strlit "encode_receipt")|_=>false end.
Local Example outside_heap_writers:forallb(excluded_entry processor_heap_site Qz3ad.writer_family)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Local Example body_after_output:
forallb(cut_entry alloc_output_mark process_body_mark before_block_output)(functions guestAst)=true /\
before_cut alloc_output_mark process_body_mark before_block_output Qz1e.entry_call=true /\
before_cut alloc_output_mark process_body_mark before_block_output tx_body=false.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem initialized_processor_geometry input ctxt s0 k rows en top:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
checked_live_saved_pairs start ->reached Qz1e.entry_call start receipt_tail rows ->
reached receipt_tail rows tx_body en ->heap_ptr_at rows top ->w2n top<=w2n heap_limit ->
(exists hp fp sp,arena_pointers en hp fp sp /\ordered_arenas hp fp sp /\w2n top<=w2n hp) /\
forall u,reached tx_body en receipt_encoding_binding u ->exists hp,heap_ptr_at u hp /\w2n top<=w2n hp<=w2n heap_limit /\
keccak_scratch_layout u sponge_state_address sponge_pad_address sponge_frontier.
Proof.
intros D start Sites Rows Within Top Cap.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
pose proof(declaration_base _ _ _ D)as Base.
pose proof(reached_trans _ _ _ _ _ _ Rows Within)as At.
assert(Floor:allocated_through(w2n top)(globals rows))by(exists top;split;[exact Top|lia]).
assert(Heap:forall p u,reached receipt_tail rows p u ->processor_heap_site p=true ->
exists hp,heap_ptr_at u hp /\w2n top<=w2n hp<=w2n heap_limit).
{ intros p u Site Mark;exact(observed_output_floor processor_heap_site receipt_tail rows u p (w2n top) outside_heap_writers
(path_code _ _ (proj1 M) _ _ Rows) ltac:(pose proof receipt_array_cuts;tauto) Floor Site Mark). }
split.
- destruct(transaction_entry_arenas start en M Base Sites At)as(hp & fp & sp & Ptr & Ord).
destruct(Heap _ _ Within eq_refl)as(h & H & Low & _).
pose proof(proj1 Ptr)as P;change(heap_ptr_at en hp)in P;unfold heap_ptr_at in H,P;rewrite P in H;injection H as <-.
exists hp,fp,sp;auto.
- intros u Visit;destruct(Heap _ _(reached_trans _ _ _ _ _ _ Within Visit)eq_refl)as(hp & H & B).
exists hp;split;[exact H|split;[exact B|]].
destruct body_after_output as(Closed & Root & Bad).
destruct(reached_cut _ _ _ Closed _ _ _ _ (proj1 M) Root Bad At)as(p & s & Mark & Seen & Path).
exact(output_descendant_sponge start s u p receipt_encoding_binding M Base Mark Seen (reached_trans _ _ _ _ _ _ Path Visit)).
Qed.
End Qz18e1.

Module Qz18e2.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qze1 Qz23 Qz18cb Qz1773 Qzc14 Qz144c Qzc5f Qz144b Qz101e Qz1011 Qzc5b Qzc5a Qz81 Qz31e Qz1010 Qz1 Qz1e Qz18 Qz5 Qz3 Qze3 Qz450 Qz5d5 Qz6f8 Qz8ad Qz4f Qz159 Qz67 Qz18d3 Qz4a.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import Qz104d Qz32b Qz31f Qz318 Qz1c3 Qzfdf Qz51 Qz50 Qz8c Qzd4 Qz44f Qz330 Qz44a Qzfda Qz17c Qz4a Qz38a Qz378.
Import Qz18d4 Qz1c2 Qz173 Qzc5a.
Theorem descriptor_publication_before_processor input ctxt s0 k rows en tx rc:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
checked_live_saved_pairs start ->reached Qz1e.entry_call start receipt_tail rows ->
has_word rows(strlit "txs")tx ->has_word rows(strlit "rcs")rc ->reached receipt_tail rows tx_body en ->
exists bo published,reached receipt_tail rows after_receipt_array published /\reached after_receipt_array published tx_body en /\
FLOOKUP(globals published)(strlit "bo")=Some(ValWord bo) /\memaddrs published(bo+n2w 24)%w /\
memaddrs published(bo+n2w 32)%w /\gas_cell published bo 24=Word tx /\gas_cell published bo 32=Word rc /\
w2n sponge_frontier<=w2n bo /\w2n bo+88<=w2n tx.
Proof.
intros D start Sites At Tx Rc To.
destruct(pending_descriptor_publication input ctxt s0 k rows tx rc D Sites At Tx Rc)as(bo & Bo & Dom & Slot & Front & Gap).
pose proof receipt_array_cuts as(_ & _ & _ & _ & _ & _ & _ & Shape).
rewrite Shape in To.
destruct(reach_first _ _ _ _ To)as[(Bad & _)|(q & t & Edge & Way)];[discriminate Bad|].
destruct(seq_child_cases _ _ _ _ _ Edge)as[(-> & ->)|(-> & Put)].
{ destruct(reach_first _ _ _ _ Way)as[(Bad & _)|(p & u & E & _)];[discriminate Bad|inversion E]. }
destruct(stored_word rows t _ (Var Local(strlit "rcs")) _ rc (gas_address_eval rows _ _ 32 Bo) Rc Put)as(Address & Written & Other).
assert(Diff:(bo+n2w 24)%w<>(bo+n2w 32)%w)by(intro Eq;apply(f_equal w2n)in Eq;rewrite !frame_slot_offset in Eq by(pose proof(w2n_lt tx);lia);lia).
destruct(store_keeps_bindings _ _ _ _ Put)as(_ & G).
exists bo,t;split;[rewrite Shape;eapply reached_child;[apply reached_root|exact Edge]|].
split;[exact Way|rewrite G;split;[exact Bo|]].
rewrite(proj1(evaluate_invariants _ _ _ _ Put));split;[exact Dom|split;[exact Address|]].
unfold gas_cell in *;rewrite Other by exact Diff;auto.
Qed.
End Qz18e2.

Module Qz18e3.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qze1 Qz23 Qz18cb Qz1773 Qzc14 Qz144c Qzc5f Qz144b Qz101e Qz1011 Qzc5b Qzc5a Qz81 Qz31e Qz1010 Qz1 Qz1e Qz18 Qz5 Qz3 Qze3 Qz450 Qz5d5 Qz6f8 Qz8ad Qz4f Qz159 Qz67 Qz18d3 Qz4a.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Local Example receipt_tail_slots:
forallb(fun k=>keeps_local k receipt_tail &&nobind k receipt_tail)
[strlit "txs";strlit "rcs";strlit "ntx"]=true.
Proof. vm_compute;reflexivity. Qed.

Import Qz1771.
Theorem reached_execution_builder_arrays input ctxt s0 k en site caller args:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
checked_live_saved_pairs start ->
(forall u w,reached Qz1e.entry_call start receipt_alloc u ->has_word u(strlit "ntx")w ->exists n,n<=2^32 /\n2w n=w) ->
reached Qz1e.entry_call start(function_body guestFn_execute_block)en ->
lreach(function_body guestFn_execute_block)en site caller ->calls_here site(strlit "build_mpt_indexed")args ->
exists source rows tx rc n top,
reached Qz1e.entry_call start receipt_alloc source /\reached Qz1e.entry_call start receipt_tail rows /\lreach receipt_tail rows site caller /\
has_word caller(strlit "txs")tx /\has_word caller(strlit "rcs")rc /\has_word caller(strlit "ntx")(n2w n) /\
start_key_before start tx /\start_key_before start rc /\n<=2^32 /\w2n tx+16*n+16<=w2n rc /\w2n rc+16*n+16<=w2n top /\w2n top<=w2n heap_limit /\heap_ptr_at rows top.
Proof.
intros D start Sites Counts En Path Here.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
pose proof(declaration_base _ _ _ D)as B.
destruct(prefix_before_calls_sound _ _ _ _ en caller _ _ receipt_binding_before_builders Path Here)as(u & At & To).
pose proof(reached_trans _ _ _ _ _ _ En At)as Pub.
destruct(reached_array_publication_locals start u M B Sites Pub)
as(bo & tx & w & rc & (init & Begin & BoHeap) & Tx & N & Bo & Dom & Slot & Gap & Fit & Hp & Cap).
pose proof(initialized_output_key_floor input ctxt s0 k init bo D M Begin BoHeap)as Scratch.
destruct(Counts u w Pub N)as(n & Bound & <-).
destruct(lreach_deccall _ _ _ _ _ _ _ _ To)as[(-> & _)|(body & ls & rt & val & z & Enter & Run & Sh & Rest)];
[destruct Here as[Bad _];discriminate Bad|].
pose proof Enter as(vs & Args & Look & Tick).
assert(Ret:rt=One)by exact(proj2(proj2(mapped_call_signature u _ _ _ _ _ _ _ _ (path_code _ _ (proj1 M) _ _ Pub) alloc_lookup_fields Look))).
assert(Edge:reached Qz1e.entry_call start receipt_tail(set_var(strlit "rcs")val(set_locals(locals u)z)))by(eapply reached_child;[exact Pub|eapply continuation_run;[exact Enter|exact Run|exact Sh|rewrite Ret;exact Sh]]).
destruct(count_bytes_read u vs Args)as(arg & A & ->).
unfold has_word in A;rewrite N in A;injection A as <-.
destruct(entry_locals u _ _ _ _ _ _ _ _ _ (path_code _ _ (proj1 M) _ _ Pub)
alloc_lookup_fields Enter Args)as(-> & ->).
lazymatch type of Run with evaluate(_,?st)=_=>destruct(heap_alloc_return st z (array_bytes(n2w n)) val
(path_code _ _ (proj1 M) _ _ Pub) eq_refl Run)as(ptr & P0 & Space & Limit & -> & Mem & G)end.
change(heap_ptr_at u ptr)in P0;unfold heap_ptr_at in Hp,P0;rewrite Hp in P0;injection P0 as <-.
specialize(Space Cap).
assert(Bytes:w2n(array_bytes(n2w n))=16*n+16).
{ unfold array_bytes,word_mul,word_add;rewrite !w2n_n2w;change(dimword 64)with 18446744073709551616;
change(n<=4294967296)in Bound;rewrite !N.mod_small by lia;lia. }
lazymatch type of Rest with lreach _ ?st _ _=>set(rows:=st)in * end.
assert(Local:forall key,In key[strlit "txs";strlit "rcs";strlit "ntx"] ->FLOOKUP(locals caller)key=FLOOKUP(locals rows)key).
{ intros key In;apply(lreach_lkeep key receipt_tail rows site caller);[|exact Rest].
exact(proj1(forallb_forall _ _)receipt_tail_slots key In). }
exists u,rows,tx,rc,n,(heap_next rc(array_bytes(n2w n)));split;[exact Pub|split;[exact Edge|split;[exact Rest|]]].
unfold has_word;rewrite !Local by(cbv;tauto);unfold rows;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE.
split;[exact Tx|split;[reflexivity|split;[exact N|]]];rewrite Bytes in Fit,Space.
split;[intros key K;specialize(Scratch key K);lia|split;[intros key K;specialize(Scratch key K);lia|]].
split;[exact Bound|split;[lia|split;[lia|split;[exact Limit|]]]].
unfold heap_ptr_at;cbn[set_var set_locals globals];rewrite G,FLOOKUP_UPDATE;reflexivity.
Qed.
End Qz18e3.

Module Qz18e4.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz144d Qzc5b Qz7 Qze7 Qz378 Qz159 Qze1 Qz5 Qz3 Qz81 Qz1010 Qz31e Qz4f Qz1 Qz101e Qz1011.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Theorem execution_index_output_stage {F}(s caller:state 64 F) key actual site args next hp frame:
let call:=build_indexed actual in let tail:=Seq call next in let root:=allocated_call key 32 tail in
code s=guest_table ->lreach root s site caller ->calls_here site(strlit "build_mpt_indexed")args ->
~In args(allcalls(strlit "build_mpt_indexed")call) ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->
holds frame(memory s) ->
(forall u z,lreach root s call u ->has_word u(strlit key)hp ->heap_ptr_at u(heap_next hp(n2w 32)) ->
w2n hp+32<=w2n(heap_next hp(n2w 32)) ->w2n(heap_next hp(n2w 32))<=w2n heap_limit ->
holds frame(memory u) ->evaluate(call,u)=(None,z) ->
holds frame(memory z) /\heap_ptr_at z(heap_next hp(n2w 32))) ->
exists z,lreach root s next z /\lreach next z site caller /\holds frame(memory z) /\
heap_ptr_at z(heap_next hp(n2w 32)) /\w2n hp+32<=w2n(heap_next hp(n2w 32)) /\w2n(heap_next hp(n2w 32))<=w2n heap_limit.
Proof.
intros call tail root C Path Here Apart Hp Cap Held Preserve.
destruct(execution_output_binding s caller key 32 tail site args hp C Hp Cap Path Here)as(u & Step & Rest & Out & Mem & H & Room & Limit).
destruct(final_call_before_withdrawals u caller call next site args Apart Rest Here)as(z & Run & Edge & Fin).
assert(Call:lreach root s call u)by(eapply lrs;[exact Step|apply l_seql]).
assert(HeldU:holds frame(memory u))by(now rewrite Mem).
destruct(Preserve u z Call Out H Room Limit HeldU Run)as(Kept & Hafter).
exists z;split;[exact(lexical_route_append _ _ _ _ _ _ Step Edge)|auto 8].
Qed.
End Qz18e4.

Module Qz18e5.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz144d Qz18e4 Qzc5b Qz1c2 Qz7 Qze7 Qz378 Qz159 Qze1 Qz5 Qz3 Qz81 Qz1010 Qz31e Qz4f Qz1 Qz101e Qz1011 Qz144b.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Theorem execution_two_roots_before_bloom {F}(block s caller:state 64 F)site args hp frame:
code block=guest_table ->lreach block_body block tx_root_allocation s ->lreach tx_root_allocation s site caller ->
calls_here site(strlit "build_mpt_indexed")args ->Some args=List.nth_error execute_builder_args 2 ->
heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->holds frame(memory s) ->
(forall u z key x y dest mark,let actual:=[x;y;Var Local(strlit key)] in
(Some actual=List.nth_error execute_builder_args 0 \/Some actual=List.nth_error execute_builder_args 1) ->
lreach block_body block(build_indexed actual)u ->has_word u(strlit key)dest ->heap_ptr_at u mark ->
w2n hp<=w2n dest ->w2n dest+32<=w2n mark ->w2n mark<=w2n heap_limit ->
holds frame(memory u) ->evaluate(build_indexed actual,u)=(None,z) ->
holds frame(memory z) /\heap_ptr_at z mark) ->
exists b top,lreach block_body block bloom_allocation b /\lreach bloom_allocation b site caller /\
heap_ptr_at b top /\w2n hp+64<=w2n top /\w2n top<=w2n heap_limit /\holds frame(memory b).
Proof.
intros C Start Trail Here Which Hp Bound Held Preserve.
destruct final_execution_builder_shapes as(Tx & Rc & _).
assert(C0:=lreach_code _ _ _ _ C Start).
rewrite Tx in Start,Trail.
destruct(execution_index_output_stage s caller "txroot" [loc "txs";loc "ntx";loc "txroot"] site args receipt_root_allocation hp frame C0 Trail Here
ltac:(injection Which as ->;cbn;intros [Eq|[]];discriminate Eq) Hp Bound Held
ltac:(intros u z P O H Room Limit F0 Run;eapply Preserve;[left;reflexivity|exact(lexical_route_append _ _ _ _ _ _ Start P)|exact O|exact H|lia|exact Room|exact Limit|exact F0|exact Run]))
as(r & Step & Rest & Fr & Hr & Grow & Cap).
pose proof(lexical_route_append _ _ _ _ _ _ Start Step)as AtR.
assert(Cr:=lreach_code _ _ _ _ C AtR).
rewrite Rc in AtR,Rest.
destruct(execution_index_output_stage r caller "rroot" [loc "rcs";loc "ntx";loc "rroot"] site args bloom_allocation _ frame Cr Rest Here
ltac:(injection Which as ->;cbn;intros [Eq|[]];discriminate Eq) Hr Cap Fr
ltac:(intros u z P O H Room Limit F0 Run;eapply Preserve;[right;reflexivity|exact(lexical_route_append _ _ _ _ _ _ AtR P)|exact O|exact H|lia|exact Room|exact Limit|exact F0|exact Run]))
as(b & StepB & RestB & Fb & Hb & GrowB & CapB).
exists b,(heap_next(heap_next hp(n2w 32))(n2w 32));split;[exact(lexical_route_append _ _ _ _ _ _ AtR StepB)|];repeat first[assumption|split|lia].
Qed.
End Qz18e5.

Module Qz18e6.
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
Import Qz31f Qz318 Qz32a Qzc Qz327 Qz93f.
Import Qz945 Qz946 Qz947 Qz94b Qz94d Qz94e Qz94a Qz94f Qze3 Qz937 Qz921.
Import Qz950 Qz933 Qz67 Qz932 Qz935 Qz3ab Qz927.
Import Qz951.
Import Qz956 Qz955 Qz282 Qz388.
Import Qz968 Qz969 Qz954 Qz967 Qz966.
Import Qz8f3 Qz96d Qz96b Qz44f Qz676 Qz184 Qz8c Qz18 Qzef Qz7 Qz450 Qz389 Qzd4 Qz6a5 Qz23 Qz2ac Qz6a4.
Import SourceSemantics.
Import Qz414 Qz8fb Qz934 Qz907 Qz16a Qz389 Qz904 Qz1c4 Qz334 Qz76 Qz1c6 Qz4d Qz86.
Local Opaque guestAst guest_table evaluate.
Import Qz96f Qz9cd Qz9b9 Qz6e3 Qz9a6 Qz973.
Import Qz2ef Qz159 Qz67 Qz9ce Qz906 Qz8f8 Qz51.
Import Qz9cf Qz9d0 Qz7ab.
Import Qz415 Qz1c5 Qz3f9 Qz94 Qz890 Qz8f Qz4f6.
Import Qz9d1 Qz9d2.
Import Qz9d3 Qz968 Qz282 Qz9d4 Qz9d5 Qz9d6 Qz9d8 Qz9b1.
Import Qz9d9 Qz5e9 Qz3e9 Qz332 Qz334 Qz173 ProtectedGlobal Qz2b5.
Import Qzb11 Qzb52.
Definition encoding_heap_scratch {F}(s:state 64 F)(hdr:word 64):=
exists hp,heap_ptr_at s hp /\ w2n hdr<=w2n hp /\ w2n hp<=w2n heap_limit /\
keccak_scratch_layout s sponge_state_address sponge_pad_address sponge_frontier.
Lemma encoding_heap_scratch_globals {F}(s t:state 64 F)hdr:
globals t=globals s ->encoding_heap_scratch s hdr ->encoding_heap_scratch t hdr.
Proof. unfold encoding_heap_scratch,heap_ptr_at,keccak_scratch_layout;intros ->;auto. Qed.
Lemma fill_keeps_heap_scratch {F}(s t:state 64 F)hdr ret:
mapped s ->encoding_heap_scratch s hdr ->
evaluate(function_body guestFn__node_rlp_fill,s)=(Some(panSem.Return ret),t) ->encoding_heap_scratch t hdr.
Proof.
intros M (hp & Hp & Low & Fit & St & Pad & A & P & H & H2) E.
assert(Floor:allocated_through(w2n hdr)(globals s))by(exists hp;auto).
destruct(credit_check_sound _ (unrelated_heap_floor _) _ (fill_floor_sound _) _ fill_floor_checked s t _ M Floor E Logic.I)as(next & Next & L & Bound).
exists next;split;[exact Next|split;[exact L|split;[exact Bound|]]].
split;[|split;[|auto]].
- rewrite(full_globals_sound _ _ (preserves_key_sound (strlit "keccak_st") 12)(function_body guestFn__node_rlp_fill)ltac:(vm_compute;reflexivity) s t _ (proj1 M) E);exact St.
- rewrite(full_globals_sound _ _ (preserves_key_sound (strlit "keccak_pad") 12)(function_body guestFn__node_rlp_fill)ltac:(vm_compute;reflexivity) s t _ (proj1 M) E);exact Pad.
Qed.

Theorem returning_node_encoding_heap_scratch {F} root(start s t:state 64 F)hp hdr node ret:
mapped start ->typed_root_runtime root start ->reached root start(function_body guestFn_node_rlp)s ->
heap_ptr_at s hp -> w2n hdr<=w2n hp ->has_word s(strlit "node")node ->
evaluate(function_body guestFn_node_rlp,s)=(Some(panSem.Return ret),t) ->
exists ptr len,ret=panSem.RStruct[ValWord ptr;ValWord len] /\encoding_heap_scratch t hdr.
Proof.
intros M (Runtime & _) At Hp Low Nd E.
destruct(returning_node_rlp_view_from root start s t node ret M At Nd E)as(ptr & len & -> & Arms).
destruct(Runtime s hp At Hp)as(Cap & Layout).
assert(Initial:encoding_heap_scratch s hdr)by(exists hp;auto).
exists ptr,len;split;[reflexivity|].
destruct Arms as[(_ & G & _)|(en & z & rv & Ent & _ & Same & _ & Run & _ & G & _)].
- exact(encoding_heap_scratch_globals s t hdr G Initial).
- apply(encoding_heap_scratch_globals z t hdr G).
eapply fill_keeps_heap_scratch;[exact(path_mapped _ _ _ _ M Ent)| |exact Run].
apply(encoding_heap_scratch_globals s en hdr);[rewrite Same;reflexivity|exact Initial].
Qed.
End Qz18e6.

Module Qz18e7.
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
Import Qz31f Qz318 Qz32a Qzc Qz327 Qz93f.
Import Qz945 Qz946 Qz947 Qz94b Qz94d Qz94e Qz94a Qz94f Qze3 Qz937 Qz921.
Import Qz950 Qz933 Qz67 Qz932 Qz935 Qz3ab Qz927.
Import Qz951.
Import Qz956 Qz955 Qz282 Qz388.
Import Qz968 Qz969 Qz954 Qz967 Qz966.
Import Qz8f3 Qz96d Qz96b Qz44f Qz676 Qz184 Qz8c Qz18 Qzef Qz7 Qz450 Qz389 Qzd4 Qz6a5 Qz23 Qz2ac Qz6a4.
Import SourceSemantics.
Import Qz414 Qz8fb Qz934 Qz907 Qz16a Qz389 Qz904 Qz1c4 Qz334 Qz76 Qz1c6 Qz4d Qz86.
Local Opaque guestAst guest_table evaluate.
Import Qz96f Qz9b1 Qz9b9 Qz6e3.
Import Qz9d6 Qz9d7 Qz890 Qz4f6 Qz8f Qz9d3 Qz173 Qz968 Qz282.

Import Qz7ab Qzb52 Qz9cd Qz9cf Qzb24 Qz930 Qz9d2.
Import Qzd30 Qzb53.
Import Qz18e6 Qzd34 Qzd33.
Theorem execution_uncached_digest_prefix_frame {F}(root:prog 64)(start s t:state 64 F)h hp hdr live kinds node ret:
mapped start ->w2n hdr<=w2n h ->typed_root_runtime root start ->reached root start node_hash_uncached s ->
split_path_pool s h hp live kinds ->indexed_node_data s h live kinds ->live node ->has_word s(strlit "node")node ->
evaluate(node_hash_uncached,s)=(Some(panSem.Return ret),t) ->encoding_prefix_frame s t hdr.
Proof.
intros M Low Runtime At Pool Data In Nd E.
destruct(tail_binding_view _ _ _ _ _ _ _ _ _ _ At E)as(vs & pc & ls & rt & val & z & last & Args & Look & Enter & Run & _ & Site & Tail & ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite Nd in Args;injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "node_rlp")=Some([(strlit "node",One)],(function_body guestFn_node_rlp,Comb[One;One])))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(path_code _ _(proj1 M)_ _ At),Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Run with evaluate(_,?st)=_=>set(en:=st)in * end.
assert(N:has_word en(strlit "node")node)by(unfold en,has_word;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
pose proof(node_rlp_prefix_frame root start en z h hp hdr live kinds node val M Low Runtime Enter Pool Data In N Run)as First.
pose proof Pool as(_ & _ & _ & Hp0 & _ & _ & Floor & _).
destruct(returning_node_encoding_heap_scratch root start en z hp hdr node val M Runtime Enter Hp0 ltac:(lia) N Run)
as(ptr & len & -> & next & Hp & Base & Cap & Scratch).
lazymatch type of Tail with evaluate(_,?st)=_=>set(after:=st)in * end.
assert(Na:has_word after(strlit "node")node)by(unfold after,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Nd).
assert(Addr:w2n hdr<=w2n(node+n2w 24)%w).
{ destruct Pool as(out & dst & sec & _ & _ & _ & _ & _ & _ & High & _ & Blocks & _).
specialize(High node In).
destruct Blocks as(Bounds & _);specialize(Bounds node In).
rewrite frame_slot_offset;[lia|].
destruct(kinds node);cbn in Bounds;pose proof(w2n_lt hp);lia. }
pose proof(allocate_digest_prefix_frame after last hdr node next ptr len ret (path_code _ _(proj1 M)_ _ Site) Scratch Hp Cap Na eq_refl Addr Base Tail)as K.
intros addr Lo Top;change(memory last addr=memory en addr);rewrite (K addr Lo Top);apply First;assumption.
Qed.
Theorem execution_node_hash_prefix_frame {F} (root:prog 64)(start s t:state 64 F)h hp live kinds hdr node ret:
mapped start ->w2n hdr<=w2n h ->typed_root_runtime root start ->reached root start(function_body guestFn_node_hash)s ->split_path_pool s h hp live kinds ->
indexed_node_data s h live kinds ->live node ->has_word s(strlit "node")node ->
evaluate(function_body guestFn_node_hash,s)=(Some(panSem.Return ret),t) ->encoding_prefix_frame s t hdr.
Proof.
intros M Low Runtime At P Data In Nd E.
destruct(declaration_return_frame _ _ _ _ _ _ _ _ _ At E)as(v & last & Read & _ & Site & Run & ->).
destruct(memory s(node+n2w 24)%w)as[cached]eqn:Cell;pose proof(node_field_value s node 24 cached v Nd Cell Read)as ->.
lazymatch type of Run with evaluate(Seq ?p ?q,?st)=_=>set(en:=st)in *;set(test:=p)in * end.
assert(K:has_word en(strlit "cached")cached)by reflexivity.
destruct(decide(cached=n2w 0))as[->|Nonzero].
- assert(Skip:evaluate(test,en)=(None,en)).
{ unfold test;rewrite evaluate_eqn;cbn[evaluate_body eval];rewrite K;reflexivity. }
assert(Next:reached root start node_hash_uncached en)by(eapply reached_child;[exact Site|apply seq_right_run;exact Skip]).
rewrite(evaluate_eqn(Seq _ _))in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate,Skip in Run.
change(encoding_prefix_frame en last hdr);apply(execution_uncached_digest_prefix_frame root start en last h hp hdr live kinds node ret M Low Runtime Next P Data In);[unfold en,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Nd|exact Run].
- assert(Bd:bool_decide(cached=n2w 0)=false)by(destruct(bool_decide _)eqn:V;[apply bool_decide_spec in V;contradiction|reflexivity]).
assert(Done:evaluate(test,en)=(Some(panSem.Return(ValWord cached)),empty_locals en)).
{ unfold test;rewrite evaluate_eqn;cbn[evaluate_body eval];rewrite K;cbn[ValWord asm.word_cmp];rewrite Bd;cbn;rewrite evaluate_eqn;cbn[evaluate_body eval];rewrite K;reflexivity. }
rewrite(evaluate_eqn(Seq _ _))in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate,Done in Run;injection Run as _ <-;intros a _ _;reflexivity.
Qed.
Theorem execution_nonempty_root_output_frame {F} (root:prog 64)(start s t:state 64 F)h hp live kinds hdr node dst ret:
mapped start ->w2n hdr<=w2n h ->typed_root_runtime root start ->reached root start nonempty_root_hash s ->
split_path_pool s h hp live kinds ->indexed_node_data s h live kinds ->live node ->has_word s(strlit "root")node ->has_word s(strlit "out")dst ->
w2n dst+32<=dimword 64 ->evaluate(nonempty_root_hash,s)=(Some(panSem.Return ret),t) ->digest_output_frame s t hdr dst.
Proof.
intros M Hlow Runtime At Pool Data In R Out Fit E.
destruct(tail_binding_view _ _ _ _ _ _ _ _ _ _ At E)as(vs & pc & ls & rt & val & z & last & Args & Look & Enter & Run & _ & Site & Tail & ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite R in Args;injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "node_hash")=Some([(strlit "node",One)],(function_body guestFn_node_hash,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(path_code _ _(proj1 M)_ _ At),Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Run with evaluate(_,?st)=_=>set(en:=st)in * end.
assert(N:has_word en(strlit "node")node)by(unfold en,has_word;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(Tz:encoding_prefix_frame en z hdr).
{ exact(execution_node_hash_prefix_frame root start en z h hp live kinds hdr node val M Hlow Runtime Enter Pool Data In N Run). }
lazymatch type of Tail with evaluate(Seq ?copy ?p,?st)=_=>set(after:=st)in *;destruct(returning_sequence copy p after last ret eq_refl Tail)as(u & Copy & Return)end.
destruct(encoding_return u last (panLang.Const(n2w 0))(n2w 0)ret eq_refl Return)as(-> & ->).
assert(O:has_word after(strlit "out")dst)by(unfold after,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Out).
pose proof(path_code _ _(proj1 M)_ _ Site)as C.
pose proof(Qz414.copy_call_range after u (Var Local(strlit "out"))(Var Local(strlit "h"))(panLang.Const(n2w 32))dst 32 C O eq_refl eq_refl Fit Copy)as Away.
intros a A B Apart;change(memory u a=memory s a);rewrite Away by exact Apart;apply Tz;assumption.
Qed.
Theorem execution_index_root_output_frame {F} (origin:prog 64)(start s t:state 64 F)h hdr dst ret:
mapped start ->w2n hdr<=w2n h ->typed_root_runtime origin start ->reached origin start(function_body guestFn_mpt_root)s ->
typed_root_handle s h ->has_word s(strlit "m")h ->has_word s(strlit "out")dst ->
w2n dst+32<=dimword 64 ->evaluate(function_body guestFn_mpt_root,s)=(Some(panSem.Return ret),t) ->digest_output_frame s t hdr dst.
Proof.
intros M Hlow Runtime At (hp & root & live & kinds & Pool & Data & Cell & Valid) H O Fit E.
pose proof(path_code _ _(proj1 M)_ _ At)as C.
destruct(decide(root=n2w 0))as[->|Nz].
- destruct(empty_index_root_around s t h dst ret C H Cell O Fit E)as(G & Before).
intros a A B Apart;apply Before;exact Apart.
- destruct Valid as[Z|In];[contradiction|].
destruct(declaration_return_frame _ _ _ _ _ _ _ _ _ At E)as(v & last & Read & _ & Site & Run & ->).
destruct(setter_root_read s v Read)as(m & old & Key & Stored & ->);unfold has_word in Key;rewrite H in Key;injection Key as <-;rewrite Cell in Stored;injection Stored as <-.
set(en:=set_var(strlit "root")(ValWord root)s)in *.
assert(R:has_word en(strlit "root")root)by reflexivity.
lazymatch type of Run with evaluate(Seq ?p ?q,_)=_=>set(test:=p)in * end.
pose proof(branch_guard en _ root(n2w 0)R)as G;destruct(bool_decide(root=n2w 0))eqn:X;[apply bool_decide_spec in X;contradiction|].
assert(Skip:evaluate(test,en)=(None,en))by(unfold test;rewrite(take_false _ _ _ _ G);rewrite evaluate_eqn;reflexivity).
assert(Next:reached origin start nonempty_root_hash en)by(eapply reached_child;[exact Site|apply seq_right_run;exact Skip]).
rewrite(evaluate_eqn(Seq _ _))in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate,Skip in Run.
exact(execution_nonempty_root_output_frame origin start en last h hp live kinds hdr root dst ret M Hlow Runtime Next Pool Data In R O Fit Run).
Qed.
Theorem execution_index_tail_output_frame {F} (origin:prog 64)(start s t:state 64 F)h hdr dst mark ret:
mapped start ->w2n hdr<=w2n h ->typed_root_runtime origin start ->reached origin start index_root_tail s ->
typed_root_handle s h ->has_word s(strlit "m")h ->has_word s(strlit "out")dst ->has_word s(strlit "mark")mark ->
w2n dst+32<=dimword 64 ->
evaluate(index_root_tail,s)=(Some(panSem.Return ret),t) ->digest_output_frame s t hdr dst.
Proof.
intros M Hlow Runtime At Graph Mh Dh Mark Fit E.
destruct(returning_sequence (panLang.Call(Some(None,None))(strlit "mpt_root")[Var Local(strlit "m");Var Local(strlit "out")]) _ s t ret eq_refl E)as(after & Root & Rest).
pose proof(path_code _ _(proj1 M)_ _ At)as C.
destruct(ordinary_call_exit _ _ _ _ _ Root Logic.I)as(args & root & rs & shape & value & mid & A & Find & Call & _ & ->).
cbn[OPT_MMAP eval]in A;rewrite Mh,Dh in A;injection A as <-.
assert(Decl:FLOOKUP guest_table(strlit "mpt_root")=Some([(strlit "m",One);(strlit "out",One)],(function_body guestFn_mpt_root,One)))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ C Decl Find)as ->.
assert(Entry:reached origin start(function_body guestFn_mpt_root)(set_locals rs(dec_clock s))).
{ eapply reached_child;[eapply reached_child;[exact At|apply seq_left_run]|].
apply called_run with(rt:=shape);exists [ValWord h;ValWord dst];split;[cbn[OPT_MMAP eval];rewrite Mh,Dh;reflexivity|];split;[exact Find|exact(returned_discard_has_clock _ _ _ _ Root)]. }
unfold lookup_code in Find;rewrite C,Decl in Find;destruct(_ && _)%bool in Find;[|discriminate Find];injection Find as <- <-.
pose proof(execution_index_root_output_frame origin start _ mid h hdr dst value M Hlow Runtime Entry Graph eq_refl eq_refl Fit Call)as Tmid.
destruct(returning_sequence (panLang.Call(Some(None,None))(strlit "heap_release")[Var Local(strlit "mark")]) _ _ t ret eq_refl Rest)as(released & Release & End).
destruct(release_mark_effect (set_locals(locals s)mid) released mark (eq_trans(evaluate_code_invariant _ _ _ _ Call)C) Mark Release)as(_ & Mem & Gr).
destruct(encoding_return released t (panLang.Const(n2w 0))(n2w 0)ret eq_refl End)as(-> & ->).
intros a A B Apart;change(memory released a=memory s a);rewrite Mem;apply Tmid;assumption.
Qed.
End Qz18e7.

Module Qz18e8.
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
Import Qz950 Qz933 Qz67 Qz932 Qz935 Qz3ab Qz927.
Import Qz951.
Import Qz956 Qz955 Qz282 Qz388.
Import Qz968 Qz969 Qz954 Qz967 Qz966.
Import Qz977 Qz64.
Import Qz9e8 Qz978 Qz8f3.
Import SourceSemantics.
Local Opaque guestAst guest_table evaluate.
Import Qz5f3.
Import Qz9f6 Qz9f5 Qz9b5 Qz9b1.
Import Qz9f7 Qza20 Qza1e Qz5d5.

Import Qzb1e Qz450 Qz23 Qz159 Qze0 Qzb54 Qzb5c Qzb5e Qzb55 Qzb5b Qzaff Qzb24 Qzae1 Qz955 Qz973 Qz2.
Import Qzb53 Qz954 Qz18.
Import Qz1772 Qz378.
Theorem execution_index_loop_frame {F}(start head t:state 64 F)mark arr n frame:
mapped start ->base_addr start=n2w sourceBase ->separated_index_rows start ->
reached Qz1e.entry_call start index_loop head ->has_word head(strlit "m")mark ->
typed_root_handle head mark ->has_word head(strlit "slice_arr")arr ->has_word head(strlit "n")(n2w n) ->
n<=2^32 ->w2n arr+16*n<=w2n mark ->indexed_descriptor_values head arr mark n ->
(0<n ->forall key,FLOOKUP(globals(startup_mpt_state start))(strlit "mpt_key_scratch")=Some(ValWord key) ->w2n key+16<=w2n arr) ->
holds frame(memory head) ->
(forall s u i,reached Qz1e.entry_call start trie_row s ->has_word s(strlit "m")mark ->
typed_root_handle s mark ->has_word s(strlit "slice_arr")arr ->has_word s(strlit "n")(n2w n) ->
has_word s(strlit "i")(n2w i) ->i<n ->indexed_descriptor_values s arr mark n ->
holds frame(memory s) ->evaluate(trie_row,s)=(None,u) ->holds frame(memory u)) ->
evaluate(index_loop,head)=(None,t) ->typed_root_handle t mark /\holds frame(memory t).
Proof.
intros M Base RowResult Site Hm Initial Arr Count Bound Room V Order Held RowFrame Loop.
assert(All:forall fuel s,clock s=fuel ->reached index_loop head index_loop s ->has_word s(strlit "m")mark ->
typed_root_handle s mark ->has_word s(strlit "slice_arr")arr ->has_word s(strlit "n")(n2w n) ->indexed_descriptor_values s arr mark n ->
holds frame(memory s) ->evaluate(index_loop,s)=(None,t) ->typed_root_handle t mark /\holds frame(memory t)).
{ induction fuel as[fuel IH]using(well_founded_induction N.lt_wf_0);intros s <- Path Tree Typed A N Values Fs E.
change(evaluate(While(Cmp asm.Lower(Var Local(strlit "i"))(Var Local(strlit "n")))trie_row,s)=(None,t))in E.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s (Cmp asm.Lower(Var Local(strlit "i"))(Var Local(strlit "n"))))as[[[w]| |]|]eqn:G;try discriminate E.
destruct(negb _)eqn:On in E;[|injection E as <-;exact(conj Typed Fs)].
destruct(clock s=?0)eqn:Tick in E;[discriminate|apply N.eqb_neq in Tick].
assert(Nz:w<>n2w 0)by(intro Eq;subst w;discriminate On).
pose proof(reached_child _ _ _ _ _ _ Path (while_body_run _ _ _ _ G Nz Tick))as Visit;pose proof(reached_trans _ _ _ _ _ _ Site Visit)as Row.
rewrite fix_clock_evaluate in E;destruct(evaluate(trie_row,dec_clock s))as[[r|]u]eqn:B in E.
- pose proof(byte_flow_sound trie_row eq_refl _ _ _ B)as Exit;destruct r;discriminate || contradiction.
- destruct(lower_true s _ _ _ G Nz)as(ix & up & Ix & U & Lt);change(FLOOKUP(locals s)(strlit "n")=Some(ValWord up))in U;rewrite N in U;injection U as <-.
rewrite w2n_n2w,N.mod_small in Lt by(change(dimword 64)with 18446744073709551616;lia).
assert(Iw:has_word s(strlit "i")(n2w(w2n ix)))by(now rewrite n2w_w2n).
destruct(installed_index_workspace start (dec_clock s) trie_row M Base eq_refl Row)as(key & K & Kr & _).
destruct(RowResult (dec_clock s) u mark arr n (w2n ix) Row Tree Typed A N Iw Lt Bound Room Values
(ex_intro _ key (conj Kr(Order ltac:(lia) key K))) B)as(Tu & Vu).
pose proof(RowFrame (dec_clock s) u (w2n ix) Row Tree Typed A N Iw Lt Values Fs B)as Fu.
assert(TreeU:has_word u(strlit "m")mark)by(unfold has_word;rewrite(framed_sound(strlit "m")trie_row eq_refl _ _ _ B Logic.I);exact Tree).
pose proof(evaluate_clock _ _ _ _ B)as Drop;change(clock u<=clock s-1)in Drop.
apply(IH(clock u)ltac:(lia) u eq_refl (reached_child _ _ _ _ _ _ Path (while_next_run _ _ _ _ _ _ G Nz Tick B (or_introl eq_refl))) TreeU Tu);try assumption.
+ unfold has_word;rewrite(framed_sound (strlit "slice_arr") trie_row eq_refl _ _ _ B Logic.I);exact A.
+ unfold has_word;rewrite(framed_sound (strlit "n") trie_row eq_refl _ _ _ B Logic.I);exact N. }
exact(All _ head eq_refl(reached_root _ _) Hm Initial Arr Count V Held Loop).
Qed.
End Qz18e8.

Module Qz18e9.
Import Base.
Import words.
Import mlstring.
Import string.
Import panSem.
Import Qzb62 Qzb67 Qzb54 Qzb53 Qz9b5 Qz9b9 Qz970 Qz1.
Open Scope N_scope.
Local Opaque evaluate.
Theorem tracked_publish_full_index_handle `{pair_check : DescriptorPairCheck} {F}
(s t:state 64 F) h root ret arr n:
has_word s(strlit "m")h ->has_word s(strlit "root")root ->typed_returned_node s h root ->
tracked_indexed_descriptor_values s arr h n ->w2n arr+16*n<=w2n h ->
evaluate(setter_update_tail,s)=(Some(panSem.Return ret),t) ->
typed_root_handle t h /\tracked_indexed_descriptor_values t arr h n.
Proof.
intros M R Node Values Fit Run.
destruct(tracked_publish_typed_indexed_root s t h root ret arr n M R Node Values Fit Run)as[Fields Final].
split;[apply join_indexed_root_fields;[|exact Fields]|exact Final].
apply(path_store_result s t h ret);[|exact Run].
exists root;split;[exact M|split;[exact R|]].
apply(proj2(pool_returned_root s h root)).
destruct Node as(hp & live & kinds & Pool & _ & In).
exists hp,live,kinds;exact(conj Pool In).
Qed.
End Qz18e9.

Module Qz18ea.
Import Qzb62.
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
Import Qz950 Qz933 Qz67 Qz932 Qz935 Qz927.
Import Qz951.
Import Qz956 Qz955 Qz282 Qz388.
Import Qz968 Qz9e9 Qz957 Qz9e8 Qz8f3 Qz2ac Qz23 Qz1e Qz3ab Qz450 Qz924 Qz966.
Import SourceSemantics.
Local Opaque guestAst guest_table evaluate.
Import Qz9f0 Qz890 Qz8f Qz2d8 Qz173.
Import Qz9f5 Qz9f3 Qz9e7 Qz9b1 Qz9b5 Qz978 Qz1c Qz64.
Local Opaque guestAst guest_table evaluate.
Import Qza1f Qza1e Qz5d5 Qz9f6.

Import Qzb61 Qzb63 Qzb65 Qzb54 Qzaff Qzb53 Qzb5b Qz9f2 Qz954 Qzb55 Qz9e8.
Import Qz1772 Qzb9a.
Local Opaque guestAst.
Definition separated_setter_effect `{pair_check : DescriptorPairCheck} {F}(start:state 64 F):=forall s t h arr n ptr len ret,
reached Qz1e.entry_call start setter_body s ->has_word s(strlit "m")h ->typed_root_handle s h ->
has_word s(strlit "vptr")ptr ->has_word s(strlit "vlen")len ->(indexed_value_range h ptr len /\len<>n2w 0) ->
tracked_indexed_descriptor_values s arr h n ->w2n arr+16*n<=w2n h ->
(exists out key,FLOOKUP(globals s)(strlit "mpt_hash_scratch")=Some(ValWord out) /\FLOOKUP(globals s)(strlit "mpt_key_scratch")=Some(ValWord key) /\w2n out+40<=w2n key /\w2n key+16<=w2n arr) ->evaluate(setter_body,s)=(Some(panSem.Return ret),t) ->
typed_root_handle t h /\tracked_indexed_descriptor_values t arr h n.
Theorem separated_rows_via_setter input ctxt s0 k:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
@separated_setter_effect positive_descriptor_check _ start ->separated_index_rows start.
Proof.
intros D start Effect row t h arr n i Seen Hr Typed Ar Count Ix LT Bound Room Values (key & Key & Safe) Run.
pose proof(structural_typed_handle row h Typed)as Graph.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(declaration_base _ _ _ D)as Base.
destruct(normal_binding_route _ _ _ _ _ _ _ Run)as(st & last & Bind & Tail & ->).
destruct(seq_done _ _ _ _ Tail)as(done_ & Step & Inc).
assert(Path:follows_route[binding_tail;seq_first]trie_row row indexed_set_call st).
{ do 2 eexists;split;[reflexivity|split;[exact Bind|]];do 2 eexists;split;[reflexivity|split;[apply seq_left_run|split;reflexivity]]. }
pose proof(lexical_reached _ _ _ _ _ _ _ Seen Path)as At.
destruct(paths_at_set_call start row st h (n2w i) M Base Seen Hr Ix Graph Path)as(H & Owned).
destruct(ordinary_call_exit _ _ _ _ _ Step Logic.I)as(vs & pc & ls & rt & v & mid & Args & Look & Call & _ & EndState).
pose proof(path_code _ _ (proj1 M) _ _ At)as C.
pose proof(mapped_body _ _ _ _ _ _ _ _ _ C declmpt_set Look)as ->.
assert(Enter:Qz81.entry_call st(strlit "mpt_set")indexed_args setter_body ls rt)by(exists vs;split;[exact Args|split;[exact Look|eapply returned_discard_has_clock;exact Step]]).
assert(Visit:reached Qz1e.entry_call start setter_body(set_locals ls(dec_clock st)))by(eapply reached_child;[exact At|eapply called_run;exact Enter]).
assert(ArgLocal:forall k,k<>strlit "klen" ->FLOOKUP(locals st)k=FLOOKUP(locals row)k).
{ destruct Path as(b & en & [= <-] & Bind0 & b2 & en2 & [= <-] & Edge & _ & <-);inversion Edge;subst.
destruct(installed_binding_edge _ _ _ _ _ _ _ _ _ _ index_encoder_path (path_code _ _(proj1 M)_ _ Seen) Bind0)as(pc0 & ls0 & rt0 & val & z & _ & _ & ->).
intros name N;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence. }
assert(Ast:has_word st(strlit "slice_arr")arr)by(unfold has_word;rewrite ArgLocal by discriminate;exact Ar).
assert(Ist:has_word st(strlit "i")(n2w i))by(unfold has_word;rewrite ArgLocal by discriminate;exact Ix).
destruct(indexed_row_descriptor_frame row st h arr key (n2w i)n (path_code _ _(proj1 M)_ _ Seen) Ix Key Safe Room Values
Typed Path)as(Fst & Vst & Gl).
destruct(after_startup_index_hash_order start row trie_row M Base eq_refl Seen)as(out & dst & Hash & Dst & Range);rewrite Key in Dst;injection Dst as <-.
assert(Ord:exists out key,FLOOKUP(globals st)(strlit "mpt_hash_scratch")=Some(ValWord out) /\FLOOKUP(globals st)(strlit "mpt_key_scratch")=Some(ValWord key) /\w2n out+40<=w2n key /\w2n key+16<=w2n arr)by(exists out,key;rewrite Gl;auto).
destruct(indexed_setter_value st arr h n i ls rt C Ast Ist Vst LT Enter)as(ptr & len & Ptr & Len & Good).
pose proof(setter_entry_handle st h (strlit "m") _ _ _ _ ls rt C H Enter)as Hin.
subst done_;destruct(assignment_state _ _ _ _ Inc)as(val & _ & ->).
exact(Effect (set_locals ls(dec_clock st)) mid h arr n ptr len v Visit Hin (join_indexed_root_fields st h Owned Fst) Ptr Len Good Vst Room Ord Call).
Qed.
End Qz18ea.

Module Qz18eb.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.

Import Ast.
Import Parameters.
Import Qz5 Qz1c6 Qz1 Qz921 Qzb62 Qz44f Qz9da Qz9b3 Qz97b Qzaff Qzb54 Qz4f9 Qze0 Qz18 Qzb9a Qz18e9 Qzb67 Qze1 Qz937 Qz81 Qz4d Qz18ea Qz973 Qzb69 Qzb6a Qz934 Qz935 Qz1e Qzb76 Qzb53 Qzb96 Qz65.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.
Definition internal_index_insertion `{pair_check : DescriptorPairCheck} {F}(start:state 64 F):=forall (s t:state 64 F) h node vp vl arr count,
mapped start ->base_addr start=n2w sourceBase ->reached Qz1e.entry_call start insert_set_call s ->
has_word s(strlit "m")h ->has_word s(strlit "root")node ->encoded_index_paths s h ->memory s h=Word node ->node<>n2w 0 ->(theWord(memory s node)=n2w 2 \/theWord(memory s node)=n2w 3) ->
typed_root_handle s h ->has_word s(strlit "vptr")vp ->has_word s(strlit "vlen")vl ->indexed_value_range h vp vl ->tracked_indexed_descriptor_values s arr h count ->w2n arr+16*count<=w2n h ->
evaluate(insert_set_call,s)=(None,t) ->exists r,has_word t(strlit "m")h /\has_word t(strlit "root")r /\typed_returned_node t h r /\tracked_indexed_descriptor_values t arr h count.
Theorem separated_typed_setter_arm `{pair_check : DescriptorPairCheck} {F}(start s t:state 64 F)h arr n old ptr len:
mapped start ->base_addr start=n2w sourceBase ->reached Qz1e.entry_call start setter_update_arm s ->
has_word s(strlit "m")h ->has_word s(strlit "root")old ->memory s h=Word old ->encoded_index_paths s h ->typed_root_handle s h ->
has_word s(strlit "vptr")ptr ->has_word s(strlit "vlen")len ->indexed_value_range h ptr len ->len<>n2w 0 ->
tracked_indexed_descriptor_values s arr h n ->w2n arr+16*n<=w2n h ->internal_index_insertion start ->
evaluate(setter_update_arm,s)=(None,t) ->exists r,has_word t(strlit "m")h /\has_word t(strlit "root")r /\typed_returned_node t h r /\tracked_indexed_descriptor_values t arr h n.
Proof.
intros M B At H R Cell Paths Typed P L Range Nonzero V Room Internal Run.
destruct(decide(old=n2w 0))as[->|Nz].
{ apply(tracked_typed_empty_path_arm start s t h arr n M B At H R Paths);[exists ptr,len;auto|exact Run]. }
assert(Pos:(n2w 0<+len)%w=true).
{ apply WORD_LO;change(0<w2n len);destruct(N.eq_dec (w2n len) 0)as[Eq|Ne];[exfalso;apply Nonzero;rewrite <-(n2w_w2n len),Eq;reflexivity|lia]. }
assert(Ptr:ptr<>n2w 0).
{ intro Eq;subst ptr;destruct(proj2 Range Pos)as(_ & Lo & _);change(w2n sponge_frontier<=0)in Lo;vm_compute in Lo;lia. }
let g:=eval hnf in setter_update_arm in lazymatch g with If ?guard _ _=>change(evaluate(If guard setter_delete insert_set_call,s)=(None,t))in Run;
assert(G:eval s guard=Some(ValWord(n2w 0))) end.
{ cbn [eval extra.OPT_MMAP asm.word_cmp];rewrite P,L;cbn [ValWord];assert(X:bool_decide(ptr=n2w 0)=false)by(destruct(bool_decide(ptr=n2w 0))eqn:Q;[apply bool_decide_spec in Q;contradiction|reflexivity]);assert(Y:bool_decide(len=n2w 0)=false)by(destruct(bool_decide(len=n2w 0))eqn:Q;[apply bool_decide_spec in Q;contradiction|reflexivity]);rewrite X,Y;reflexivity. }
pose proof(reached_child _ _ _ _ _ _ At(branch_run _ _ _ s _ G))as Visit;rewrite(take_false _ _ _ _ G)in Run.
destruct(decide(theWord(memory s old)=n2w 1))as[Tag|Other].
- exact(tracked_typed_leaf_insert_update start s t h old ptr len arr n M B Visit H R Paths Cell Nz Tag Typed P L Range V Room Run).
- assert(Tags:theWord(memory s old)=n2w 2 \/theWord(memory s old)=n2w 3).
{ destruct Typed as(hp & r & live & kinds & (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Graph & _) & (_ & _ & Edges) & Stored & Member).
rewrite Cell in Stored;injection Stored as <-;destruct Member as[Z|In];[contradiction|].
pose proof(proj1(Graph old In))as Tag;specialize(Edges old In);destruct(kinds old);cbn[trie_block_tag]in Tag;intuition congruence. }
exact(Internal s t h old ptr len arr n M B Visit H R Paths Cell Nz Tags Typed P L Range V Room Run).
Qed.
Theorem separated_descriptor_setter `{pair_check : DescriptorPairCheck} {F}(start:state 64 F):
mapped start ->base_addr start=n2w sourceBase ->internal_index_insertion start ->separated_setter_effect start.
Proof.
intros M B Internal s t h arr n ptr len ret At H Typed Ptr Len (Valid & Nz) V Size (out & dst & O & D & OL & DL) E.
pose proof(structural_typed_handle s h Typed)as Own.
destruct(returning_binding_route _ _ _ _ _ _ _ _ E)as(en & last & Edge & Tail & ->).
pose proof(indexed_path_key_binding start s en h M B At H Own Edge)as(Hm & Data).
pose proof(setter_hash_above_sponge start s setter_body M B eq_refl At out O)as Sponge.
assert(WS:key_workspace_end out<=w2n arr)by(unfold key_workspace_end;apply N.max_lub;lia).
destruct(tracked_setter_binding_fields start s en h arr n out M B At H Typed V O WS Size Edge)as(Fields & Ven).
assert(Args:has_word en(strlit "vptr")ptr /\has_word en(strlit "vlen")len).
{ destruct(installed_binding_edge _ _ _ _ _ _ _ _ _ _ setter_binding_path (path_code _ _(proj1 M)_ _ At) Edge) as(pc & ls & rt & val & z & _ & _ & ->).
unfold has_word;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto. }
pose proof(reached_child _ _ _ _ _ _ At Edge) as RootSite.
destruct(returned_decl _ _ _ _ _ _ _ Tail) as(v & end_ & Read & Rest & ->).
destruct(returning_declaration _ _ _ _ _ _ _ _ _ RootSite Tail) as(v2 & z & Read2 & _ & Parent & _).
rewrite Read in Read2;injection Read2 as <-.
destruct(setter_root_read en v Read) as(handle & old & Handle & Cell & ->).
unfold has_word in Handle;rewrite Hm in Handle;injection Handle as <-.
lazymatch type of Rest with evaluate(Seq ?p ?q,?st)=_=>destruct(returning_sequence p q st end_ ret eq_refl Rest) as(before & Step & Store) end.
pose proof(reached_child _ _ _ _ _ _ Parent(seq_left_run _ _ _)) as Site.
assert(Data':encoded_index_paths(set_var(strlit "root")(ValWord old)en)h).
{ destruct Data as(hpv & o0 & d0 & root & sec & live & kinds & key & sz & Graph & Pair & More).
exists hpv,o0,d0,root,sec,live,kinds,key,sz;split;[exact Graph|split;[|exact More]].
cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Pair. }
assert(HH:has_word (set_var(strlit "root")(ValWord old)en)(strlit "m")h)by(unfold has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Hm).
assert(RR:has_word (set_var(strlit "root")(ValWord old)en)(strlit "root")old)by reflexivity.
destruct Args as(PtrE & LenE).
set(row:=set_var(strlit "root")(ValWord old)en)in *.
assert(Args':has_word row(strlit "vptr")ptr /\has_word row(strlit "vlen")len)by(unfold row,has_word;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto).
destruct(separated_typed_setter_arm start row before h arr n old ptr len M B Site HH RR Cell Data' (join_indexed_root_fields row h (encoded_index_paths_valid row h Data') Fields) (proj1 Args') (proj2 Args') Valid Nz Ven Size Internal Step)as(r & Hafter & Rafter & Node & Vafter).
exact(tracked_publish_full_index_handle before end_ h r ret arr n Hafter Rafter Node Vafter Size Store).
Qed.
End Qz18eb.

Module Qz18ec.
Import Base.
Import words.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import Qz18eb Qz18ea Qz1772 Qzb98 Qzb95 Qzb62 Qz18 Qz1e Qz5 Qz1 Qz23 Qz450 Qz31e Qz9c4.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Theorem execution_internal_index_insertion `{pair_check : DescriptorPairCheck} {F}(start:state 64 F):
internal_index_insertion start.
Proof.
intros s t h node vp vl arr count M B At H Old Own Cell Nz Tags Typed P L Range Values Room Run.
exact(framed_tracked_typed_internal_insert_update false start s t h node vp vl arr count (n2w 0)
M B At H Old Own Cell Nz Tags Typed P L Range Values Room (N.le_0_l _) I
(framed_tracked_typed_extension_rows_closed false start h (n2w 0) arr count M B) Run).
Qed.

Theorem initialized_execution_index_rows input ctxt s0 k:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->
separated_index_rows(set_clock k s0).
Proof.
intros D;apply(separated_rows_via_setter input ctxt s0 k D).
apply separated_descriptor_setter.
- exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
- exact(declaration_base _ _ _ D).
- apply execution_internal_index_insertion.
Qed.
End Qz18ec.

Module Qz18ed.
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
Import Qz950 Qz933 Qz67 Qz932 Qz935 Qz927.
Import Qz951.
Import Qz956 Qz955 Qz282 Qz388.
Import Qz968 Qz9e9 Qz957 Qz9e8 Qz8f3 Qz2ac Qz23 Qz1e Qz3ab Qz450 Qz924 Qz966.
Import SourceSemantics.
Local Opaque guestAst guest_table evaluate.
Import Qz9f0 Qz890 Qz8f Qz2d8 Qz173.
Import Qz9f5 Qz9f3 Qz9e7 Qz9b1 Qz9b5 Qz978 Qz1c Qz64.
Local Opaque guestAst guest_table evaluate.
Import Qza1f Qza1e Qz5d5 Qz9f6.

Import Qzb61 Qzb63 Qzb65 Qzaff Qzb53 Qzb5b Qz9f2 Qz954 Qzb55 Qz9e8.
Import Qz9f7 Qzb54 Qz389 Qzb62 Qzb9a Qzb66.
Import Qzd2e Qz18eb Qz18ea Qz18ec.
Theorem execution_row_keeps_pair input ctxt s0 k row t h arr n i key slot first second:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start trie_row row ->typed_root_handle row h ->has_word row(strlit "m")h ->
has_word row(strlit "slice_arr")arr ->has_word row(strlit "n")(n2w n) ->has_word row(strlit "i")(n2w i) ->
i<n ->n<=2^32 ->w2n arr+16*n<=w2n h ->indexed_descriptor_values row arr h n ->
FLOOKUP(globals row)(strlit "mpt_key_scratch")=Some(ValWord key) ->w2n key+16<=w2n arr ->
w2n key+16<=w2n slot ->w2n slot+16<=w2n h ->remembered_pair row slot first second ->
evaluate(trie_row,row)=(None,t) ->remembered_pair t slot first second.
Proof.
intros D start Seen Typed Hr Ar Count Ix LT Bound Room Values Key Safe Before Fits W Run.
pose proof(structural_typed_handle row h Typed)as Graph.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(declaration_base _ _ _ D)as Base.
destruct(normal_binding_route _ _ _ _ _ _ _ Run)as(st & last & Bind & Tail & ->).
destruct(seq_done _ _ _ _ Tail)as(done_ & Step & Inc).
assert(Path:follows_route[binding_tail;seq_first]trie_row row indexed_set_call st).
{ do 2 eexists;split;[reflexivity|split;[exact Bind|]];do 2 eexists;split;[reflexivity|split;[apply seq_left_run|split;reflexivity]]. }
pose proof(lexical_reached _ _ _ _ _ _ _ Seen Path)as At.
destruct(paths_at_set_call start row st h (n2w i) M Base Seen Hr Ix Graph Path)as(H & Owned).
destruct(ordinary_call_exit _ _ _ _ _ Step Logic.I)as(vs & pc & ls & rt & v & mid & Args & Look & Call & _ & EndState).
pose proof(path_code _ _ (proj1 M) _ _ At)as C.
pose proof(mapped_body _ _ _ _ _ _ _ _ _ C declmpt_set Look)as ->.
assert(Enter:Qz81.entry_call st(strlit "mpt_set")indexed_args setter_body ls rt)by(exists vs;split;[exact Args|split;[exact Look|eapply returned_discard_has_clock;exact Step]]).
assert(Visit:reached Qz1e.entry_call start setter_body(set_locals ls(dec_clock st)))by(eapply reached_child;[exact At|eapply called_run;exact Enter]).
assert(ArgLocal:forall k,k<>strlit "klen" ->FLOOKUP(locals st)k=FLOOKUP(locals row)k).
{ destruct Path as(b & en & [= <-] & Bind0 & b2 & en2 & [= <-] & Edge & _ & <-);inversion Edge;subst.
destruct(installed_binding_edge _ _ _ _ _ _ _ _ _ _ index_encoder_path (path_code _ _(proj1 M)_ _ Seen) Bind0)as(pc0 & ls0 & rt0 & val & z & _ & _ & ->).
intros name N;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence. }
assert(Ast:has_word st(strlit "slice_arr")arr)by(unfold has_word;rewrite ArgLocal by discriminate;exact Ar).
assert(Ist:has_word st(strlit "i")(n2w i))by(unfold has_word;rewrite ArgLocal by discriminate;exact Ix).
destruct(indexed_row_descriptor_frame row st h arr key (n2w i)n (path_code _ _(proj1 M)_ _ Seen) Ix Key Safe Room Values
Typed Path)as(Fst & Vst & Gl).
destruct(after_startup_index_hash_order start row trie_row M Base eq_refl Seen)as(out & dst & Hash & Dst & Range);rewrite Key in Dst;injection Dst as <-.
assert(Wst:remembered_pair st slot first second)by(apply(index_encoder_keeps_pair row st key (n2w i) slot first second (path_code _ _(proj1 M)_ _ Seen) Ix Key Before);[pose proof(w2n_lt h);lia|exact W|exact Path]).
assert(Ord:exists out key,FLOOKUP(globals st)(strlit "mpt_hash_scratch")=Some(ValWord out) /\FLOOKUP(globals st)(strlit "mpt_key_scratch")=Some(ValWord key) /\w2n out+40<=w2n key /\w2n key+16<=w2n slot)by(exists out,key;rewrite Gl;auto).
destruct(indexed_setter_value st arr h n i ls rt C Ast Ist Vst LT Enter)as(ptr & len & Ptr & Len & Good).
pose proof(setter_entry_handle st h (strlit "m") _ _ _ _ ls rt C H Enter)as Hin.
subst done_;destruct(assignment_state _ _ _ _ Inc)as(val & _ & ->).
pose proof(separated_descriptor_setter (pair_check:=exact_pair first second) start M Base (execution_internal_index_insertion start))as Effect.
destruct(Effect (set_locals ls(dec_clock st)) mid h slot 1 ptr len v Visit Hin (join_indexed_root_fields st h Owned Fst) Ptr Len Good
(proj1(remember_as_descriptor st slot h first second)Wst) ltac:(lia) Ord Call)as(_ & After).
exact(proj2(remember_as_descriptor mid slot h first second)After).
Qed.
End Qz18ed.

Module Qz18ee.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import Qz18e8 Qz18ed Qz18ec Qz378 Qzd2e Qz1772 Qz954 Qz927 Qz3 Qz1 Qz968 Qz282 Qz9f7 Qzaff Qzb5b Qzb53 Qz1e Qz18 Qz5 Qz81 Qz23 Qz450 Qz173.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Theorem execution_trie_loop_preserves_earlier_words input ctxt s0 k head t mark arr n frame:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start index_loop head ->has_word head(strlit "m")mark ->
typed_root_handle head mark ->has_word head(strlit "slice_arr")arr ->has_word head(strlit "n")(n2w n) ->
n<=2^32 ->w2n arr+16*n<=w2n mark ->indexed_descriptor_values head arr mark n ->
(0<n ->forall key,FLOOKUP(globals(startup_mpt_state start))(strlit "mpt_key_scratch")=Some(ValWord key) ->w2n key+16<=w2n arr) ->
(forall a,cells frame a ->w2n a+16<=w2n mark /\
(forall key,FLOOKUP(globals(startup_mpt_state start))(strlit "mpt_key_scratch")=Some(ValWord key) ->w2n key+16<=w2n a)) ->
holds frame(memory head) ->evaluate(index_loop,head)=(None,t) ->typed_root_handle t mark /\holds frame(memory t).
Proof.
intros D start Site H Typed Arr Count Bound Room Values Order Cells Held Loop.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
pose proof(declaration_base _ _ _ D)as Base.
apply(execution_index_loop_frame start head t mark arr n frame M Base (initialized_execution_index_rows input ctxt s0 k D) Site H Typed Arr Count Bound Room Values Order Held);[|exact Loop].
intros row u i Row Tree Tr A N Ix Lt V Keep Run.
destruct(installed_index_workspace start row trie_row M Base eq_refl Row)as(key & K & Kr & _).
apply(holds_local frame (memory row)(memory u));[|exact Keep].
intros slot Read;destruct(Cells slot Read)as(Fit & Low).
destruct(memory row slot)as[first]eqn:P;destruct(memory row(slot+n2w 8)%w)as[second]eqn:S.
exact(proj1(execution_row_keeps_pair input ctxt s0 k row u mark arr n i key slot first second D Row Tr Tree A N Ix Lt Bound Room V Kr
(Order ltac:(lia) key K) (Low key K) Fit (conj P S) Run)).
Qed.
End Qz18ee.

Module Qz18ef.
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
Import Qz31f Qz318 Qz32a Qzc Qz327 Qz93f.
Import Qz945 Qz946 Qz947 Qz94b Qz94d Qz94e Qz94a Qz94f Qze3 Qz937 Qz921.
Import Qz950 Qz933 Qz67 Qz932 Qz935 Qz3ab Qz927.
Import Qz951.
Import Qz956 Qz955 Qz282 Qz388.
Import Qz968 Qz969 Qz954 Qz967 Qz966.
Import Qz8f3 Qz96d Qz96b Qz44f Qz676 Qz184 Qz8c Qz18 Qzef Qz7 Qz450 Qz389 Qzd4 Qz6a5 Qz23 Qz2ac Qz6a4.
Import SourceSemantics.
Import Qz414 Qz8fb Qz934 Qz907 Qz16a Qz389 Qz904 Qz1c4 Qz334 Qz76 Qz1c6 Qz4d Qz86.
Local Opaque guestAst guest_table evaluate.
Import Qz96f Qz9cd Qz9b9 Qz6e3 Qz9a6 Qz973.
Import Qz2ef Qz67 Qz9ce Qz906 Qz8f8 Qz51.
Import Qz9cf Qz9d0.
Import Qz415 Qz1c5 Qz3f9 Qz94 Qz890 Qz8f Qz4f6.
Import Qz9d1 Qz9d2.
Import Qz9d3 Qz968 Qz282 Qz9d5 Qz9d6 Qz9d8.
Import Qz7ab Qz173 Qz9d9 Qzae1 Qz9f7 Qz9b1 Qz954 Qz956 Qz159 Qz932 Qz197.


Import Qzb54 Qzb53 Qzb52 Qz5f7 Qz9d4 Qz5d5 Qz630.
Import Qzd2e Qzd32 Qzd34 Qzd30 Qzb55 Qzb5c Qzb1e Qzb61 Qzb9b Qzb9c Qzb9a.
Import Qz18e7 Qz18ee Qz1773 Qz378.
Theorem execution_builder_preserves_earlier_frame input ctxt s0 k s t mark dst lower ret arr n frame:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start(function_body guestFn_build_mpt_indexed)s ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
indexed_descriptor_call s mark arr n ->(0<n ->start_key_before start arr) ->
w2n mark<=w2n heap_limit ->has_word s(strlit "out")dst ->w2n dst+32<=dimword 64 ->
(forall a,cells frame a ->w2n sponge_frontier<=w2n a /\ w2n a+16<=w2n mark /\
start_key_before start a /\ (w2n a+8<=w2n dst \/ w2n dst+32<=w2n a)) ->
holds frame(memory s) ->evaluate(function_body guestFn_build_mpt_indexed,s)=(Some(panSem.Return ret),t) ->
lower<=clock t ->holds frame(memory t).
Proof.
intros D start At Prior Saved Call Order Fit Out Dfit Cells Held E Time.
pose proof(proj1 Call)as Hp.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(declaration_base _ _ _ D)as B;pose proof(path_code _ _(proj1 M)_ _ At)as C.
destruct(tail_binding_view _ _ _ _ _ _ _ _ _ _ (reached_root _ _) E)as(vs & pc & ls & rt & val & z & last & Args & Look & Enter & Run & X & Site & Tail & ->).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ C heap_mark_entry Look)as ->.
destruct(encoding_return(set_locals ls(dec_clock s)) z (Var Global(strlit "heap_ptr"))mark val Hp Run)as(-> & ->).
lazymatch type of Tail with evaluate(_,?st)=_=>set(en:=st)in * end.
destruct(tail_binding_view _ _ _ _ _ _ _ _ _ _ Site Tail)as(av & body & ps & sh & h & fin & end_ & A & L & Ent & New & _ & Init & Body & ->).
cbn in A;injection A as <-.
assert(Fn:FLOOKUP guest_table(strlit "mpt_new")=Some([(strlit "root_node",One);(strlit "secured",One)],(function_body guestFn_mpt_new,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;change(code en)with(code s)in L;rewrite C,Fn in L;destruct(_ && _)%bool in L;[|discriminate L];injection L as <- <- <-.
lazymatch type of New with evaluate(_,?st)=_=>set(inside:=st)in * end.
assert(R:has_word inside(strlit "root_node")(n2w 0))by reflexivity.
assert(S:has_word inside(strlit "secured")(n2w 0))by reflexivity.
destruct(mpt_new_publishes_root inside fin mark _ _ h C Hp Fit R S New)as((-> & Room & Cap & G & Mem) & _).
lazymatch type of Body with evaluate(_,?st)=_=>set(u:=st)in * end.
destruct(reached_indexed_empty_layout start u M B (reached_trans _ _ _ _ _ _ At Init))as(h & Key & Owned).
assert(H:has_word u(strlit "m")mark)by reflexivity;unfold has_word in Key;rewrite H in Key;injection Key as <-.
destruct(declaration_return_frame _ _ _ _ _ _ _ _ _ Init Body)as(v & final & Read & _ & To & Phase & ->).
set(head:=set_var(strlit "i")v u)in *.
change(evaluate(Seq index_loop index_root_tail,head)=(Some(panSem.Return ret),final))in Phase.
rewrite(evaluate_eqn(Seq _ _))in Phase;cbn[evaluate_body]in Phase;rewrite fix_clock_evaluate in Phase.
destruct(evaluate(index_loop,head))as[[r|]post]eqn:Loop.
{ injection Phase as -> _;pose proof(byte_flow_sound index_loop eq_refl _ _ _ Loop)as Bad;contradiction. }
rename Phase into Finish.
assert(LocalHead:reached(function_body guestFn_build_mpt_indexed)s index_loop head)by(eapply reached_child;[exact To|apply seq_left_run]).
pose proof(reached_trans _ _ _ _ _ _ At LocalHead)as Head.
assert(Post:reached Qz1e.entry_call start index_root_tail post)by(eapply reached_trans;[exact At|];eapply reached_child;[exact To|apply seq_right_run;exact Loop]).
assert(O:has_word head(strlit "out")dst)by(unfold head,u,en,has_word;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Out).
assert(Mark:has_word head(strlit "mark")mark)by(unfold head,u,en,has_word;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
assert(I0:has_word head(strlit "i")(n2w 0))by(injection Read as <-;unfold head,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Keys:forall key,In key[strlit "slice_arr";strlit "n"] ->FLOOKUP(locals head)key=FLOOKUP(locals s)key)
by(intros key [<-|[<-|[]]];unfold head,u,en;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
assert(Old:forall a,w2n a+8<=w2n mark ->memory head a=memory s a)by(intros a Small;change(memory fin a=memory s a);apply Mem;left;lia).
destruct Call as(_ & Arr0 & N0 & Bound & Size & V0).
destruct(matched_descriptor_entry s head mark arr n (conj Hp(conj Arr0(conj N0(conj Bound(conj Size V0))))) Keys Old)as(Ah & Nh & Vh).
assert(Hm:has_word head(strlit "m")mark)by(unfold head,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact H).
assert(Typed:typed_root_handle head mark)by(apply join_indexed_root_fields;[exact(empty_index_path_graph u mark Owned)|exact(empty_index_root_fields head mark Owned)]).
assert(HeldHead:holds frame(memory head)).
{ apply(holds_local frame (memory s)(memory head));[|exact Held];intros a Cell;apply Old;destruct(Cells a Cell)as(_ & Small & _);lia. }
destruct(execution_trie_loop_preserves_earlier_words input ctxt s0 k head post mark arr n frame D Head Hm Typed Ah Nh Bound Size Vh Order
ltac:(intros a Cell;destruct(Cells a Cell)as(_ & Small & KeyBefore & _);exact(conj Small KeyBefore)) HeldHead Loop)as(Tree & HeldPost).
assert(Handle:has_word post(strlit "m")mark)by(unfold has_word;rewrite(framed_sound (strlit "m") index_loop eq_refl head post None Loop Logic.I);exact Hm).
assert(EndFrame:digest_output_frame post final mark dst).
{ apply(execution_index_tail_output_frame index_root_tail post post final mark mark dst mark ret (path_mapped _ _ _ _ M Post) (N.le_refl _) (timed_typed_root_runtime start post final ret lower M B Prior Saved Post Finish Time) (reached_root _ _) Tree Handle);try assumption.
- unfold has_word;rewrite(framed_sound (strlit "out") index_loop eq_refl head post None Loop Logic.I);exact O.
- unfold has_word;rewrite(framed_sound (strlit "mark") index_loop eq_refl head post None Loop Logic.I);exact Mark. }
change(holds frame(memory final));apply(holds_local frame (memory post)(memory final));[|exact HeldPost].
intros a Cell;destruct(Cells a Cell)as(Base & Small & _ & Apart);apply EndFrame;try assumption;lia.
Qed.
End Qz18ef.

Module Qz18f0.
Import alist.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import Qz18ef Qz1773 Qzb5c Qze1 Qz5 Qz3 Qz81 Qz1 Qz1011 Qz8f Qz890 Qzae2 Qz159 Qz378 Qz1e Qz18 Qz8ad Qz6f8 Qz450 Qz173 Qz7 Qz44f Qz23 Qz5d5 Qz144b Qz31e Qz4f.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Qz1771.
Local Lemma mapped_last_word {A B}(f:A->option B)x y z c vs:
f z=Some c ->OPT_MMAP f[x;y;z]=Some vs ->exists a b,vs=[a;b;c].
Proof. intros Z;cbn[OPT_MMAP];rewrite Z;destruct(f x), (f y);try discriminate;intros[= <-];eauto. Qed.

Theorem execution_discard_builder_frame input ctxt s0 k s t x y out dst hp frame:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
checked_live_saved_pairs start ->let args:=[x;y;Var Local out] in
reached Qz1e.entry_call start(discard "build_mpt_indexed" args)s ->
(forall ls, Qz81.entry_call s(strlit "build_mpt_indexed")args(function_body guestFn_build_mpt_indexed)ls One ->
execution_index_inputs start(set_locals ls(dec_clock s))) ->
has_word s out dst ->heap_ptr_at s hp ->w2n dst+32<=dimword 64 ->
(forall a,cells frame a ->w2n sponge_frontier<=w2n a /\w2n a+16<=w2n hp /\
start_key_before start a /\ (w2n a+8<=w2n dst \/ w2n dst+32<=w2n a)) ->
holds frame(memory s) ->evaluate(discard "build_mpt_indexed" args,s)=(None,t) ->
holds frame(memory t) /\heap_ptr_at t hp.
Proof.
intros D start Sites args Site Inputs Out Hp Dest Cells Held Run.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
pose proof(path_code _ _ (proj1 M) _ _ Site)as C.
destruct(checked_pair_order _ M (declaration_base _ _ _ D)(live_saved_pairs_sound _ (proj1 M) Sites))as(Prior & Saved).
destruct(ordinary_call_exit _ _ _ _ _ Run Logic.I)as(vs & body & ls & rt & val & z & A & Look & Body & _ & ->).
destruct(mapped_last_word (eval s) x y (Var Local out) _ _ Out A)as(v & w & ->).
assert(E:Qz81.entry_call s(strlit "build_mpt_indexed")args body ls rt)
by(exists[v;w;ValWord dst];exact(conj A(conj Look(returned_discard_has_clock _ _ _ _ Run)))).
destruct(mapped_call_signature s _ _ _ _ _ _ _ _ C builder_decl Look)as(-> & -> & ->).
lazymatch type of Body with evaluate(_,?en)=_=>set(entry:=en)in * end.
destruct(Inputs _ E)as(mark & arr & n & Call & Order & Cap).
pose proof(proj1 Call)as H;change(heap_ptr_at s mark)in H;unfold heap_ptr_at in H;rewrite Hp in H;injection H as <-.
assert(At:reached Qz1e.entry_call start(function_body guestFn_build_mpt_indexed)entry)by(eapply reached_child;[exact Site|apply called_run with(rt:=One);exact E]).
assert(O:has_word entry(strlit "out")dst)by(unfold entry,has_word;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
split;[|exact(indexed_builder_restores_heap entry z hp val C Hp Body)].
exact(execution_builder_preserves_earlier_frame input ctxt s0 k entry z hp dst 0 val arr n frame D At Prior Saved Call Order Cap O Dest Cells Held Body (N.le_0_l _)).
Qed.
End Qz18f0.

Module Qz18f1.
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
Import Qz608 Qz44f Qz44e Qz453.
Import Qz77f Qz173 Qz3ab Qz41a Qz3ae Qz3ac.
Import Qz7c1 Qz332.
Import Qz378 Qz8f Qz890 Qze7 Qz7.
Definition bloom_call_site(p:prog 64):=match p with
|panLang.Call _ f _=>bool_decide(f=strlit "logs_bloom")|_=>false end.
Lemma bloom_excluded:forallb(excluded_entry bloom_call_site early_calls)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma skip_before_bloom {F} a b (s dest:state 64 F) p:
code s=guest_table ->excludes_site bloom_call_site early_calls a=true ->bloom_call_site p=true ->
reached(Seq a b)s p dest ->exists u,evaluate(a,s)=(None,u) /\reached b u p dest.
Proof.
intros C Early Mark Visit;destruct(reach_first _ _ _ _ Visit) as [(<- & <-)|(q & t & Edge & Tail)];[discriminate|].
inversion Edge;subst.
- pose proof(excluded_reach _ _ bloom_excluded _ _ _ _ C Early Tail);congruence.
- eauto.
Qed.
Theorem reached_bloom_layout {F}(s u:state 64 F) p:mapped s ->base_addr s=n2w sourceBase ->
bloom_call_site p=true ->reached Qz1e.entry_call s p u ->keccak_scratch_layout u sponge_state_address sponge_pad_address sponge_frontier.
Proof.
intros M Base Mark Path;destruct(reach_first _ _ _ _ Path) as [(<- & <-)|(q & t & Edge & Tail)];[discriminate|].
inversion Edge;subst.
match goal with E:Qz81.entry_call _ _ _ _ _ _ |- _=>destruct E as (vs & Args & L & _);
unfold lookup_code in L;rewrite(proj1 M),entry_declaration in L;destruct(_ && _)%bool in L;[injection L as <- _ _|discriminate] end.
lazymatch type of Tail with reached _ ?x _ _=>change(reached(function_body guestFn_main)x p u) in Tail end.
rewrite main_scratch_prefix in Tail.
lazymatch type of Tail with reached _ ?x _ _=>set(entry:=x) in Tail end.
assert(C:code entry=guest_table) by exact(proj1 M).
destruct(skip_before_bloom first_initializer _ entry u p C eq_refl Mark Tail) as (a & Mem & T1).
pose proof(evaluate_code_invariant _ _ _ _ Mem) as Ca;rewrite C in Ca.
destruct(skip_before_bloom sha_start _ a u p Ca eq_refl Mark T1) as (b & Sha & T2).
pose proof(evaluate_code_invariant _ _ _ _ Sha) as Cb;rewrite Ca in Cb.
destruct(skip_before_bloom sponge_start _ b u p Cb eq_refl Mark T2) as (c & Sponge & T3).
exact(fixed_runtime_scratch_layout entry a b c M Base Mem Sha Sponge p u T3).
Qed.
End Qz18f1.

Module Qz18f2.
Import extra.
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
Import Qz608 Qz44f Qz44e Qz453.
Import Qz77f Qz173 Qz3ab Qz41a Qz3ae Qz3ac.
Import Qz7c1 Qz332.
Import Qz1602 Qz378 Qz8f Qz890 Qze7 Qz7.
Import Qz18f1 Qz2ac.
Import Qz1771.
Theorem execution_bloom_frame {F}(start s t:state 64 F) expr out hp frame:
mapped start ->base_addr start=n2w sourceBase ->
reached Qz1e.entry_call start(discard "logs_bloom"[expr;loc "bloom"])s ->
has_word s(strlit "bloom")out ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->w2n out<=heapEnd ->
(forall a,cells frame a ->w2n sponge_frontier<=w2n a /\w2n a+8<=w2n hp /\w2n a+8<=w2n out) ->
holds frame(memory s) ->evaluate(discard "logs_bloom"[expr;loc "bloom"],s)=(None,t) ->
holds frame(memory t).
Proof.
intros M Base At Out Hp Cap Fit Cells Held Run.
pose proof(path_mapped _ _ _ _ M At)as Ms.
pose proof(reached_bloom_layout start s (discard "logs_bloom"[expr;loc "bloom"]) M Base eq_refl At)as Scratch.
destruct(ordinary_call_exit _ _ _ _ _ Run Logic.I)as(vs & body & ls & rt & val & z & A & Look & Body & _ & ->).
change(OPT_MMAP(eval s)[expr;loc "bloom"]=Some vs)in A.
cbn[OPT_MMAP eval loc]in A;rewrite Out in A;destruct(eval s expr)as[v|]in A;[injection A as <-|discriminate A].
assert(Fn:FLOOKUP guest_table(strlit "logs_bloom")=Some([(strlit "logs",One);(strlit "out",One)],(function_body guestFn_logs_bloom,One)))by(vm_compute;reflexivity).
destruct(mapped_call_signature s _ _ _ _ _ _ _ _ (proj1 Ms) Fn Look)as(-> & -> & ->).
lazymatch type of Body with evaluate(_,?en)=_=>set(entry:=en)in * end.
assert(O:has_word entry(strlit "out")out)by(unfold entry,has_word;cbn [set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
apply(holds_local frame (memory s)(memory z));[|exact Held];intros a Own.
destruct(Cells a Own)as(High & Low & Before);exact(logs_bloom_frame entry z hp out _ _ _ val Ms Hp Cap Scratch O Fit Body a High Low Before).
Qed.
End Qz18f2.

Module Qz18f3.

Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qzc5b Qzcb8 Qz1c2 Qze6 Qz144c Qz31e Qz1011 Qze7 Qz7 Qz8c Qz5 Qz1010 Qz81 Qz1 Qz144b.
Open Scope N_scope.
Import extra.
Import Qz144d Qz4f Qze1 Qz3 Qz67 Qz101e.
Local Definition wroot_body:=match withdrawal_root_allocation with DecCall _ _ _ _ q=>q|_=>Skip end.
Local Definition wroot_tail:=match wroot_body with Seq _ q=>q|_=>Skip end.
Local Definition wroot_args:=List.nth 2 execute_builder_args [].
Local Example actual_withdrawal_output:
withdrawal_root_allocation=allocated_call "wroot" 32 (Seq(build_indexed wroot_args) wroot_tail) /\
allcalls(strlit "build_mpt_indexed")wroot_tail=[].
Proof. split;reflexivity. Qed.

Theorem execution_last_output_memory {F}(s caller:state 64 F)site args:
code s=guest_table ->lreach withdrawal_root_allocation s site caller ->calls_here site(strlit "build_mpt_indexed")args ->
memory caller=memory s.
Proof.
intros C Path Here;rewrite(proj1 actual_withdrawal_output)in Path.
destruct(lreach_deccall _ _ _ _ _ _ _ _ Path)as[(-> & _)|(body & ls & rt & val & z & Entry & Run & Shape & Rest)];
[destruct Here as[Bad _];discriminate Bad|].
assert(A:OPT_MMAP(eval s)[Const(n2w 32)]=Some[ValWord(n2w 32)])by reflexivity.
destruct(entry_locals s _ _ _ _ _ _ _ _ _ C alloc_lookup_fields Entry A)as(-> & ->).
lazymatch type of Run with evaluate(_,?en)=_=>destruct(heap_alloc_return en z _ val C eq_refl Run)as(ptr & _ & _ & _ & -> & Mem & _)end.
destruct(lreach_seq _ _ _ _ _ Rest)as[(-> & _)|[Left|(u & _ & Right)]];[contradiction| |].
- destruct(lreach_first _ _ _ _ Left)as[(_ & ->)|(p & st & Edge & _)];[exact Mem|inversion Edge].
- pose proof(allcalls_reach _ _ _ _ _ _ Right Here)as Bad;rewrite(proj2 actual_withdrawal_output)in Bad;contradiction.
Qed.
End Qz18f3.

Module Qz18f4.
Import Qze3.
Import Base Classical.
Import words.

Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz18f2 Qz144d Qz18f3 Qz7 Qze7 Qz378 Qz159 Qze1 Qz5 Qz3 Qz81 Qz1010 Qz31e Qz4f Qz18 Qz1e Qz44f Qz23 Qz1 Qz2ac Qz101e.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Theorem bloom_allocation_to_withdrawal_builder {F}(start s caller:state 64 F)site args hp frame:
mapped start ->base_addr start=n2w sourceBase ->reached Qz1e.entry_call start bloom_allocation s ->
lreach bloom_allocation s site caller ->calls_here site(strlit "build_mpt_indexed")args ->
heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->
(forall a,cells frame a ->w2n sponge_frontier<=w2n a /\w2n a+8<=w2n hp) ->
holds frame(memory s) ->holds frame(memory caller).
Proof.
intros M Base At Path Here Hp Bound Cells Held.
pose proof(path_code _ _ (proj1 M) _ _ At)as C.
destruct final_execution_builder_shapes as(_ & _ & Shape).
rewrite Shape in Path,At.
destruct(execution_output_binding s caller "bloom" 256 _ site args hp C Hp Bound Path Here)
as(u & Step & Rest & Out & Mem & H & Room & Limit).
set(expr:=panLang.Load One(Op asm.Add[Var Global(strlit "bo");Const(n2w 40)]):exp 64).
set(call:=discard "logs_bloom"[expr;loc "bloom"]).
change(lreach(Seq call withdrawal_root_allocation)u site caller)in Rest.
destruct(final_call_before_withdrawals u caller call withdrawal_root_allocation site args
ltac:(change(~In args []);auto) Rest Here)as(z & Bloom & Next & To).
pose proof(reached_trans _ _ _ _ _ _ At (lreach_reached _ _ _ _ Step))as A.
assert(B:reached Qz1e.entry_call start call u)by(eapply reached_child;[exact A|apply seq_left_run]).
assert(HeldU:holds frame(memory u))by(now rewrite Mem).
assert(Phys:w2n heap_limit<=heapEnd)by(vm_compute;discriminate || reflexivity).
assert(HeldZ:holds frame(memory z)).
{ apply(execution_bloom_frame start u z expr hp (heap_next hp(n2w 256)) frame M Base B Out H Limit ltac:(lia));try assumption.
intros a Cell;destruct(Cells a Cell)as(Front & Old);repeat split;try assumption;lia. }
rewrite(execution_last_output_memory z caller site args (lreach_code _ _ _ _ (path_code _ _ (proj1 M) _ _ A) Next) To Here);exact HeldZ.
Qed.
End Qz18f4.

Module Qz18f5.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import Qz163e Qz18e3 Qz1773 Qzc5b Qz31e Qz81 Qze1 Qz1010 Qz1e Qz23 Qz18 Qz8ad Qz6f8 Qz5d5 Qz1 Qz450 Qz8c Qz159 Qz3 Qz5 Qz8f Qzd4 Qz4f.
Open Scope N_scope.
Local Opaque evaluate guestAst.
Theorem initialized_execution_array_rows input ctxt s0 k en site caller args:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
checked_live_saved_pairs start ->reached Qz1e.entry_call start(function_body guestFn_execute_block)en ->
lreach(function_body guestFn_execute_block)en site caller ->calls_here site(strlit "build_mpt_indexed")args ->
exists source rows tx rc n top,
reached Qz1e.entry_call start receipt_alloc source /\reached Qz1e.entry_call start receipt_tail rows /\lreach receipt_tail rows site caller /\
has_word caller(strlit "txs")tx /\has_word caller(strlit "rcs")rc /\has_word caller(strlit "ntx")(n2w n) /\
start_key_before start tx /\start_key_before start rc /\n<=2^32 /\w2n tx+16*n+16<=w2n rc /\
w2n rc+16*n+16<=w2n top /\w2n top<=w2n heap_limit /\heap_ptr_at rows top.
Proof.
intros D start Sites En Path Here.
refine(reached_execution_builder_arrays input ctxt s0 k en site caller args D Sites _ En Path Here).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
destruct(checked_pair_order start M (declaration_base _ _ _ D)(live_saved_pairs_sound _ (proj1 M) Sites))as[Pr Sv].
intros u w Pub N;destruct(timed_validation_count start u w M Pub N)as(s & si & AtS & Late & Si & Transfer).
destruct(initialized_timed_payload_count input ctxt s0 k 0 D Pr Sv s si AtS(N.le_0_l _)Si)
as(hp & fp & sp & pl & P & O & SiFit & Obj & PlFit & n & Bound & Word).
pose proof(Transfer _ _ _ _ P O SiFit Obj PlFit)as Stored;unfold gas_cell in Stored;rewrite Word in Stored;injection Stored as <-.
exists n;auto.
Qed.
Theorem initialized_execution_arrays input ctxt s0 k en site caller args:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
checked_live_saved_pairs start ->reached Qz1e.entry_call start(function_body guestFn_execute_block)en ->
lreach(function_body guestFn_execute_block)en site caller ->calls_here site(strlit "build_mpt_indexed")args ->
exists source rows tx rc n top,
reached Qz1e.entry_call start receipt_alloc source /\lreach receipt_tail rows site caller /\
has_word caller(strlit "txs")tx /\has_word caller(strlit "rcs")rc /\has_word caller(strlit "ntx")(n2w n) /\
start_key_before start tx /\start_key_before start rc /\n<=2^32 /\w2n tx+16*n+16<=w2n rc /\
w2n rc+16*n+16<=w2n top /\w2n top<=w2n heap_limit /\heap_ptr_at rows top.
Proof.
intros D start Sites En Path Here.
destruct(initialized_execution_array_rows input ctxt s0 k en site caller args D Sites En Path Here)
as(u & rows & tx & rc & n & top & Pub & _ & Rest & All).
exists u,rows,tx,rc,n,top;exact(conj Pub(conj Rest All)).
Qed.
End Qz18f5.

Module Qz18f6.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qz600 Qz3ad Qz3ac Qz104d Qzc5b Qz318 Qz1e Qz1010 Qz31e Qz81 Qzf7 Qz159 Qz4f Qz5.
Open Scope N_scope.
Local Definition builder_site(p:prog 64):=match p with
|panLang.Call _ f _|DecCall _ _ f _ _=>bool_decide(f=strlit "build_mpt_indexed")|_=>false end.
Local Example outside_writers:forallb(excluded_entry builder_site writer_family)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Theorem execution_descriptor_frontier {F}(rows caller:state 64 F)site args top:
code caller=guest_table ->lreach receipt_tail rows site caller ->calls_here site(strlit "build_mpt_indexed")args ->
heap_ptr_at rows top ->w2n top<=w2n heap_limit ->
exists mark,heap_ptr_at caller mark /\w2n top<=w2n mark<=w2n heap_limit.
Proof.
intros C Path Here Hp Fit.
assert(P:=lreach_reached _ _ _ _ Path).
assert(C0:code rows=guest_table)by(rewrite <-(reached_code _ _ _ _ P);exact C).
assert(On:builder_site site=true)by(destruct site;cbn[calls_here]in Here;try contradiction;destruct Here as[-> _];reflexivity).
refine(observed_output_floor builder_site receipt_tail rows caller site (w2n top) outside_writers C0
ltac:(pose proof receipt_array_cuts;tauto) _ P On).
exists top;split;[exact Hp|lia].
Qed.
End Qz18f6.

Module Qz18f7.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Qz18ce Qz18d0 Qz18cd Qz8f6 Qz8f7 Qz8fc Qz362 Qz41a Qz1c4 Qz44f Qz42 Qz18 Qz3 Qz5 Qz1 Qz81 Qz31e Qz1010 Qze3 Qz159 Qz4f Qz8fe Qz8f3 Qz3ab Qz17c Qz8eb Qz6ad.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Ast.
Import Qz18d1 Qzb03 Qz18d2 Qz900 Qz905 Qz173 Qz18cc Qz1011 Qz1c5 Qzb1d Qz2ac.
Lemma builder_binding_step {F} k sh name xs tail(s caller:state 64 F)site args:
name<>strlit "build_mpt_indexed" ->lreach(DecCall k sh name xs tail)s site caller ->calls_here site(strlit "build_mpt_indexed")args ->
exists b ls rt val fin,entry_call s name xs b ls rt /\evaluate(b,set_locals ls(dec_clock s))=(Some(panSem.Return val),fin) /\
shape_of val=sh /\let u:=set_var k val(set_locals(locals s)fin)in reached(DecCall k sh name xs tail)s tail u /\lreach tail u site caller.
Proof.
intros Diff R C;destruct(lreach_first _ _ _ _ R)as[(-> & _)|(p & u & E & Rest)].
{ destruct C as[Bad _];congruence. }
assert(At:reached(DecCall k sh name xs tail)s p u)by(eapply reached_child;[apply reached_root|apply lchild_child,E]).
inversion E;subst;do 5 eexists;split;[eassumption|split;[eassumption|split;[reflexivity|auto]]].
Qed.
Theorem header_transaction_words {F}(s caller:state 64 F) q args hdr si pl st pad:
mapped s ->has_word s(strlit "si")si ->memory s si=panSem.Word pl ->heap_ptr_at s hdr ->8<=w2n hdr ->
w2n hdr<=w2n heap_limit ->sponge_block_table s hdr ->keccak_scratch_layout s st pad sponge_frontier ->
lreach payload_header_body s q caller ->calls_here q(strlit "build_mpt_indexed")args ->
exists pre,reached payload_header_body s indexed_transactions pre /\lreach indexed_transactions pre q caller /\mapped pre /\
has_word pre(strlit "pl")pl /\allocated_through(w2n hdr)(globals pre) /\sponge_block_table pre hdr /\
forall a,w2n sponge_frontier<=w2n a ->w2n a+8<=w2n hdr ->memory pre a=memory s a.
Proof.
intros M Si Obj Ptr Low Cap Table Layout Path C.
destruct(header_metadata_before_builder s caller q args hdr si pl st pad M Si Obj Ptr Low Cap Table Layout Path C)
as(m & ToM & Rest & Mm & H & P & Floor & Tm & Old).
destruct(metadata_before_builder_length F m caller q args hdr Mm H
ltac:(change(w2n hdr+248<=18446744073709551616);change(w2n hdr<=2952790016)in Cap;lia) Floor Rest C)
as(en & ToEn & Ren & Hen & (base & Hb & Below & Fit) & Kept).
pose proof(path_mapped _ _ _ _ Mm ToEn)as Me.
rewrite header_size_call in Ren.
destruct(builder_binding_step _ _ (strlit "block_rlp_length") _ _ _ _ _ _ ltac:(discriminate) Ren C)
as(body0 & ls & rt & val & fin & (vs & A & Look & _) & Run & Shape & ToGuard & Guard).
assert(Fn:FLOOKUP guest_table(strlit "block_rlp_length")=Some([(strlit "hdr",One);(strlit "pl",One)],(function_body guestFn_block_rlp_length,One)))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ (proj1 Me) Fn Look)as ->.
lazymatch type of Run with evaluate(_,?st0)=_=>destruct(block_rlp_length_frame st0 fin base _ Me Hb Fit Run)as(Hf & Same)end.
destruct(reached_call_after_sequence _ _ _ _ _ _ _ Guard C eq_refl)as(pre & Pass & Sub).
apply if_raise_none in Pass as Eq;subst pre.
lazymatch type of Sub with lreach _ ?u _ _=>set(pre:=u)in * end.
assert(Step:reached (Seq reject_size indexed_transactions) pre indexed_transactions pre).
{ destruct(reached_call_after_sequence _ _ _ _ _ _ _ Guard C eq_refl)as(z & Passed & _).
pose proof(if_raise_none _ _ _ _ _ Passed)as ->;eapply reached_child;[apply reached_root|apply seq_right_run,Passed]. }
assert(At:reached payload_header_body s indexed_transactions pre).
{ eapply reached_trans;[exact ToM|];eapply reached_trans;[exact ToEn|];rewrite header_size_call.
eapply reached_trans;[exact ToGuard|exact Step]. }
pose proof(path_mapped _ _ _ _ M At)as Mp.
assert(W:forall a,w2n sponge_frontier<=w2n a ->w2n a+8<=w2n hdr ->memory pre a=memory s a).
{ intros a Bot Top;change(memory fin a=memory s a);rewrite Same by lia;change(memory en a=memory s a);rewrite Kept,Old by lia;reflexivity. }
exists pre;refine(conj At(conj Sub(conj Mp(conj (header_trie_payload_slot s pre si pl M Si Obj At)(conj _ (conj _ W)))))).
- exists base;exact(conj Hf(conj Below Fit)).
- apply(sponge_block_table_frame s pre hdr hdr Table (N.le_refl _));[|rewrite(proj2 M),(proj2 Mp);reflexivity|exact W].
assert(Key:keeps_key(strlit "bs")after_init_name payload_header_body=true)by(vm_compute;reflexivity).
exact(proj2(reached_keeps_key _ _ (proj1 block_pointer_after_init) _ s _ pre (proj1 M) Key At)).
Qed.
End Qz18f7.

Module Qz18f8.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Qz18ce Qz18d0 Qz18cd Qz8f6 Qz8f7 Qz8fc Qz362 Qz41a Qz1c4 Qz44f Qz42 Qz18 Qz3 Qz5 Qz1 Qz81 Qz31e Qz1010 Qze3 Qz159 Qz4f Qz8fe Qz8f3 Qz3ab Qz17c Qz8eb Qz6ad.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Ast.
Import Qz18d1 Qzb03 Qz18d2 Qz900 Qz905 Qz173 Qz18cc Qz1011 Qz1c5 Qzb1d Qz2ac.
Import Qz18f7 Qz957 Qz101e Qz144b Qzb5b Qzb1e Qzb5c Qz4a Qz82c Qzd4.
Import extra.
Local Example transaction_args_unique:
allcalls(strlit "build_mpt_indexed")after_header_trie=[ [Var Global(strlit "wd_rlp_slices");Var Local(strlit "nwd");Var Local(strlit "wr")] ].
Proof. vm_compute;reflexivity. Qed.
Lemma first_transaction_caller {F}(pre caller:state 64 F)site:
lreach indexed_transactions pre site caller ->calls_here site(strlit "build_mpt_indexed")header_trie_args ->caller=pre.
Proof.
intros R C;change(lreach(Seq(Call(Some(None,None))(strlit "build_mpt_indexed")header_trie_args)after_header_trie)pre site caller)in R;destruct(lreach_seq _ _ _ _ _ R)as[(-> & _)|[Left|(u & _ & Tail)]];[contradiction| |].
- destruct(lreach_first _ _ _ _ Left)as[(_ & E)|(p & s & Edge & _)];[exact E|inversion Edge].
- pose proof(allcalls_reach _ _ _ _ _ _ Tail C)as In;rewrite transaction_args_unique in In;destruct In as[Impossible|[]];discriminate.
Qed.
Theorem header_transaction_arguments {F}(start en caller:state 64 F)site hdr si pl st pad arr n ls:
mapped en ->has_word en(strlit "si")si ->memory en si=panSem.Word pl ->heap_ptr_at en hdr ->
w2n hdr<=w2n heap_limit ->sponge_block_table en hdr ->keccak_scratch_layout en st pad sponge_frontier ->
w2n sponge_frontier<=w2n pl ->w2n pl+48<=w2n hdr ->
memory en(pl+n2w 32)%w=panSem.Word arr ->memory en(pl+n2w 40)%w=panSem.Word(n2w n) ->n<=2^32 ->
(0<n ->w2n sponge_frontier<=w2n arr /\descriptor_order start hdr arr) ->w2n arr+16*n<=w2n hdr ->indexed_descriptor_values en arr hdr n ->
lreach payload_header_body en site caller ->calls_here site(strlit "build_mpt_indexed")header_trie_args ->
entry_call caller(strlit "build_mpt_indexed")header_trie_args(function_body guestFn_build_mpt_indexed)ls One ->
builder_argument_bounds start caller header_trie_args.
Proof.
intros M Si Obj Ptr Cap Table Layout Low Room Arr Count Bound Ord Size Values Lex Site (vs & Args & Look & Tick).
destruct(header_transaction_words en caller site header_trie_args hdr si pl st pad M Si Obj Ptr ltac:(lia) Cap Table Layout Lex Site)
as(pre & To & Sub & Mp & Pl & (mark & Hp & Grow & Limit) & T & Keep).
pose proof(first_transaction_caller pre caller site Sub Site)as ->.
assert(A:memory pre(pl+n2w 32)%w=panSem.Word arr)by(rewrite Keep;[exact Arr|rewrite frame_slot_offset;pose proof(w2n_lt hdr);lia|rewrite frame_slot_offset;pose proof(w2n_lt hdr);lia]).
assert(N:memory pre(pl+n2w 40)%w=panSem.Word(n2w n))by(rewrite Keep;[exact Count|rewrite frame_slot_offset;pose proof(w2n_lt hdr);lia|rewrite frame_slot_offset;pose proof(w2n_lt hdr);lia]).
assert(Vpre:indexed_descriptor_values pre arr mark n).
{ intros j J;destruct(Values j J)as(ptr & len & Pj & Lj & Range & Nz);exists ptr,len;unfold tx_length_cell in *.
destruct(Ord ltac:(lia))as(Base & _);rewrite !Keep by(rewrite frame_slot_offset;pose proof(w2n_lt hdr);lia).
exact(conj Pj(conj Lj(conj(indexed_values_raise hdr mark ptr len Grow Range)Nz))). }
change(extra.OPT_MMAP(eval pre)[header_load(strlit "pl")32;header_load(strlit "pl")40;Var Local(strlit "txr")]=Some vs)in Args.
cbn[extra.OPT_MMAP]in Args.
destruct(eval pre(header_load(strlit "pl")32))as[x|]eqn:X;[|discriminate].
destruct(eval pre(header_load(strlit "pl")40))as[y|]eqn:Y;[|discriminate].
destruct(scalar_load_word _ _ _ X)as(wx & ->);destruct(scalar_load_word _ _ _ Y)as(wy & ->).
destruct(local_field_pointer _ _ _ _ X)as(px & Px & Ax);destruct(local_field_pointer _ _ _ _ Y)as(py & Py & Ay).
unfold has_word in Px,Py,Pl;rewrite Pl in Px,Py;injection Px as <-;injection Py as <-;unfold gas_cell in Ax,Ay;rewrite A in Ax;rewrite N in Ay;injection Ax as <-;injection Ay as <-.
destruct(eval pre(Var Local(strlit "txr")))as[out|]eqn:O;[|discriminate].
exists hdr,mark,arr,n,out;split;[unfold header_trie_args;cbn[extra.OPT_MMAP];rewrite X,Y,O;reflexivity|].
split;[exact Hp|split;[exact Bound|split;[lia|split;[exact Vpre|split;[intro J;exact(proj2(Ord J))|auto]]]]].
Qed.
End Qz18f8.

Module Qz18f9.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Qz18ce Qz18d0 Qz18cd Qz8f6 Qz8f7 Qz8fc Qz362 Qz41a Qz1c4 Qz44f Qz42 Qz18 Qz3 Qz5 Qz1 Qz81 Qz31e Qz1010 Qze3 Qz159 Qz4f Qz8fe Qz8f3 Qz3ab Qz17c Qz8eb Qz6ad.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Ast.
Import Qz18d1 Qzb03 Qz18d2 Qz900 Qz905 Qz173 Qz18cc Qz1011 Qz1c5 Qzb1d Qz2ac.
Import Qz18f7 Qz957 Qz101e Qz144b Qzb5b Qzb1e Qzb5c Qz4a Qz82c Qzd4.
Import extra.
Import SourceSemantics.
Import Qz18f8 Qz1628 Qz8ff Qz31f Qz318 Qz8ea Qz32a Qze1 Qz1e Qz23 Qz450 Qz54.
Local Definition header_fn(f:funname):=bool_decide(f=strlit "payload_header").
Local Definition header_call_site(p:prog 64):=match p with Call _ f _|DecCall _ _ f _ _=>header_fn f|_=>false end.
Local Example header_origins:
forallb(declaration_origin header_entry_mark header_fn)(functions guestAst)=true /\
forallb(excluded_entry(disallowed_parent header_entry_mark(fun _=>false))(fun _=>true))(functions guestAst)=true /\
excludes_site(disallowed_parent header_entry_mark(fun _=>false))(fun _=>true)Qz1e.entry_call=true /\
guest_sites header_call_site Qz1e.entry_call=[header_binding].
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma payload_header_binding_entry {F}(start en:state 64 F):
code start=guest_table ->reached Qz1e.entry_call start payload_header_body en ->
exists h ls rt,reached Qz1e.entry_call start header_binding h /\
Qz81.entry_call h(strlit "payload_header")[Var Local(strlit "si")]payload_header_body ls rt /\en=set_locals ls(dec_clock h).
Proof.
intros C At;destruct header_origins as(D & Ps & X & Sites).
destruct(reached_incoming header_entry_mark(fun _=>false)header_fn D Ps _ start en _ C X eq_refl At eq_refl)
as(p & h & R & Edge & [Bad|(f & args & ls & rt & Name & Call & Enter & Eq)]);[discriminate|].
unfold header_fn in Name;apply bool_decide_spec in Name;subst f.
assert(Mark:header_call_site p=true)by(destruct p;cbn[calls_here]in Call;try contradiction;destruct Call as[-> _];reflexivity).
pose proof(reached_selected header_call_site _ _ _ _ C R Mark)as Hit;rewrite Sites in Hit;destruct Hit as[<-|[]].
change(strlit "payload_header"=strlit "payload_header" /\[Var Local(strlit "si")]=args)in Call.
destruct Call as[_ <-];exists h,ls,rt;auto.
Qed.
Local Opaque guestAst.
Theorem initialized_header_transaction_inputs input ctxt s0 k en caller site ls:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start payload_header_body en ->
lreach payload_header_body en site caller ->calls_here site(strlit "build_mpt_indexed")header_trie_args ->
Qz81.entry_call caller(strlit "build_mpt_indexed")header_trie_args(function_body guestFn_build_mpt_indexed)ls One ->
builder_argument_bounds start caller header_trie_args.
Proof.
intros D start At Lex Site Enter.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
pose proof(payload_header_scratch_layout start en M (declaration_base _ _ _ D) At)as Layout.
pose proof(path_mapped _ _ _ _ M At)as Me.
destruct(payload_header_binding_entry start en (proj1 M) At)as(h & bindings & rt & To & Act & Eq).
destruct(initialized_header_binding_descriptors input ctxt s0 k h D To)
as(hdr & si & pl & arr & n & Ptr & Cap & Table & Si & Obj & Low & Room & Arr & Count & Bound & Ord & Size & Values).
assert(Fn:FLOOKUP guest_table(strlit "payload_header")=Some([(strlit "si",One)],(payload_header_body,One)))by(vm_compute;reflexivity).
assert(A:extra.OPT_MMAP(eval h)[Var Local(strlit "si")]=Some[ValWord si])by(cbn[extra.OPT_MMAP eval];rewrite Si;reflexivity).
destruct(entry_locals h _ _ _ _ _ _ _ _ [ValWord si] (path_code _ _ (proj1 M) _ _ To) Fn Act A)as(_ & B);subst en;subst bindings.
eapply(header_transaction_arguments start _ caller site hdr si pl sponge_state_address sponge_pad_address arr n ls);
first[exact Me|reflexivity|exact Obj|exact Ptr|exact Cap|exact Table|exact Layout|exact Low|exact Room|exact Arr|exact Count|exact Bound|exact Ord|exact Size|exact Values|exact Lex|exact Site|exact Enter].
Qed.
End Qz18f9.

Module Qz18fa.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Qz18ce Qz18d0 Qz18cd Qz8f6 Qz8f7 Qz8fc Qz362 Qz41a Qz1c4 Qz44f Qz42 Qz18 Qz3 Qz5 Qz1 Qz81 Qz31e Qz1010 Qze3 Qz159 Qz4f Qz8fe Qz8f3 Qz3ab Qz17c Qz8eb Qz6ad.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Ast.
Import Qz18d1 Qzb03 Qz18d2 Qz900 Qz905 Qz173 Qz18cc Qz1011 Qz1c5 Qzb1d Qz2ac.
Import Qz18f7 Qz957 Qz101e Qz144b Qzb5b Qzb1e Qzb5c Qz4a Qz82c Qzd4.
Import extra.
Import SourceSemantics.
Import Qz18f8 Qz1628 Qz8ff Qz31f Qz318 Qz8ea Qz32a Qze1 Qz1e Qz23 Qz450 Qz54.
Import lemmas.
Import Qzae8 Qzb5d Qzaf4 Qzb16 Qzb5e Qzaea Qz42 Qz5f3 Qze1 Qz8f Qzb56 Qzae7 Qz1019.
Local Opaque evaluate guest_table guestAst.
Definition withdrawal_args:list(exp 64):=[Var Global(strlit "wd_rlp_slices");Var Local(strlit "nwd");Var Local(strlit "wr")].
Theorem header_withdrawal_arguments {F}(start s caller:state 64 F)site hdr n ls:
mapped s ->allocated_through(w2n hdr)(globals s) ->sponge_block_table s hdr ->
eval s(header_load(strlit "pl")56)=Some(ValWord(n2w n)) ->n<=2^32 ->
lreach after_header_trie s site caller ->calls_here site(strlit "build_mpt_indexed")withdrawal_args ->
Qz81.entry_call caller(strlit "build_mpt_indexed")withdrawal_args(function_body guestFn_build_mpt_indexed)ls One ->
builder_argument_bounds start caller withdrawal_args.
Proof.
intros M (base & Hb & Before & Cap) Table Count Bound Path Here (vs & Args & Look & Tick).
destruct(lreach_dec _ _ _ _ _ _ _ Path)as[(-> & _)|(v & V & Rest)];[contradiction|].
change(eval s(header_load(strlit "pl")56)=Some v)in V.
rewrite Count in V;injection V as <-.
set(en:=set_var(strlit "nwd")(ValWord(n2w n))s)in *.
destruct(reached_call_after_sequence _ _ _ _ _ _ _ Rest Here eq_refl)as(u & Alloc & Tail).
assert(N:has_word en(strlit "nwd")(n2w n))by reflexivity.
destruct(withdrawal_array_allocated en u base (n2w n) (proj1 M) Hb N Alloc)as(Gu & Lu & Mem & Limit & Room).
set(hp:=heap_next base((n2w n*n2w 16)+n2w 16)%w)in *.
specialize(Room Cap);rewrite word_mul_n2w,word_add_n2w,w2n_n2w,N.mod_small in Room by
(change(dimword 64)with 18446744073709551616;change(2^32)with 4294967296 in Bound;lia).
destruct(lreach_dec _ _ _ _ _ _ _ Tail)as[(-> & _)|(i & [= <-] & Phase)];[contradiction|].
set(head:=set_var(strlit "i")(ValWord(n2w 0))u)in *.
change(lreach(Seq withdrawals_loop withdrawal_builder_tail)head site caller)in Phase.
destruct(reached_call_after_sequence _ _ _ _ _ _ _ Phase Here eq_refl)as(b & Loop & B).
assert(Array:FLOOKUP(globals head)(strlit "wd_rlp_slices")=Some(ValWord base))by(change(FLOOKUP(globals u)(strlit "wd_rlp_slices")=Some(ValWord base));rewrite Gu,FLOOKUP_UPDATE;reflexivity).
assert(Hp:heap_ptr_at head hp)by(unfold head,heap_ptr_at;cbn[set_var set_locals globals];rewrite Gu,!FLOOKUP_UPDATE;reflexivity).
assert(Nn:has_word head(strlit "nwd")(n2w n))by(unfold head,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE,Lu;exact N).
assert(Mh:mapped head)by exact(mapped_preserved _ _ _ _ Alloc M).
assert(Prefix:withdrawal_prefix head base n 0(w2n hp))by(intros j J;lia).
destruct(withdrawal_loop_descriptors head b base hp 0 n Mh Hp Limit ltac:(lia) Array eq_refl Nn ltac:(lia) Bound Prefix Loop)
as(top & Ht & TRange & Filled & Keys & Older).
change(lreach(Seq(Call(Some(None,None))(strlit "build_mpt_indexed")withdrawal_args)after_withdrawal_trie)b site caller)in B.
destruct(lreach_seq _ _ _ _ _ B)as[(-> & _)|[At|(z & _ & Suffix)]];[contradiction| |exact(False_rect _ (allcalls_reach _ _ _ _ _ _ Suffix Here))].
destruct(lreach_first _ _ _ _ At)as[(_ & ->)|(p & st & Edge & _)];[|inversion Edge].
assert(Arr:FLOOKUP(globals b)(strlit "wd_rlp_slices")=Some(ValWord base))by(rewrite Keys by discriminate;exact Array).
assert(Num:has_word b(strlit "nwd")(n2w n))by(unfold has_word;rewrite(framed_sound(strlit "nwd")withdrawals_loop eq_refl _ _ _ Loop Logic.I);exact Nn).
assert(Tab:sponge_block_table b hdr).
{ apply(sponge_block_table_frame s b hdr hdr Table(N.le_refl _)).
- rewrite Keys by discriminate;change(FLOOKUP(globals u)(strlit "bs")=FLOOKUP(globals s)(strlit "bs"));rewrite Gu,!FLOOKUP_UPDATE;reflexivity.
- rewrite(proj2(mapped_preserved _ _ _ _ Loop Mh)),(proj2 M);reflexivity.
- intros a Bot Fit;rewrite Older by lia;change(memory u a=memory s a);rewrite Mem;reflexivity. }
unfold withdrawal_args in Args;cbn[extra.OPT_MMAP eval]in Args;rewrite Arr,Num in Args.
destruct(FLOOKUP(locals b)(strlit "wr"))as[out|]eqn:Out;[|discriminate].
exists hdr,top,base,n,out;split;[unfold withdrawal_args;cbn[extra.OPT_MMAP eval];rewrite Arr,Num,Out;reflexivity|].
split;[exact Ht|split;[exact Bound|split;[lia|split;[|split;[intro J;left;exact Before|split;[lia|split;[lia|exact Tab]]]]]]].
apply(withdrawal_descriptor_values b base top n Filled);[destruct Table as(bs & tab & _ & _ & Bot & Gap & Fit & _);lia|lia].
Qed.
End Qz18fa.

Module Qz18fb.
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
Import Qz1628 Qzd2c Qzd29 Qz4a Qzd2e.
Import Qzd2a.
Theorem initialized_header_withdrawal_workspace_pair input ctxt s0 k h hdr si pl:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start header_binding h ->heap_ptr_at h hdr ->has_word h(strlit "si")si ->memory h si=Word pl ->
digit_workspace_before start si /\ w2n si+96<=w2n pl /\ exists rows count,remembered_pair h(pl+n2w 48)%w rows count /\w2n count<=2^32 /\
w2n sponge_frontier<=w2n(pl+n2w 48)%w /\w2n(pl+n2w 48)%w+16<=w2n hdr /\descriptor_order start hdr(pl+n2w 48)%w.
Proof.
intros D start Site Ptr Si Obj;assert(C:code start=guest_table)by exact(evaluate_decls_functions _ guestAst s0 D).
destruct(recover_route _ _ _ _ _ _ (proj1 header_scan_checked) C Site)as(st & Reach & Route).
destruct(initialized_setup_descriptors input ctxt s0 k st D Reach)
as(si0 & p & fin & key & Si0 & Pl & Obj0 & Gap & Key & Front & Room & _ & _ & arr & n & Arr & Num & Bound & _).
destruct(header_binding_scan_data st h p arr n (path_code _ _ C _ _ Reach) Pl Arr Num ltac:(lia) Route)
as(_ & Mem & G & _ & _ & Loc).
unfold has_word in Si,Si0;rewrite Loc,Si0 in Si;injection Si as <-.
rewrite Mem,Obj0 in Obj;injection Obj as <-.
destruct(initialized_setup_withdrawal_workspace input ctxt s0 k st D Reach)
as(si' & p' & fin' & bs & Digit & S & P & O & Bot & W & Top & (hp & Hp & Floor & Limit) & (rows & cnt & R & N & _ & Small) & _).
unfold has_word in S,P;rewrite Si0 in S;injection S as <-;rewrite Obj0 in O;injection O as <-.
unfold heap_ptr_at in Ptr;rewrite G,Hp in Ptr;injection Ptr as <-.
assert(F:w2n(p+n2w 48)%w=w2n p+48)by(apply frame_slot_offset;pose proof(w2n_lt hp);lia).
split;[exact Digit|split;[exact W|]];exists rows,cnt;split.
- unfold remembered_pair;rewrite Mem;split;[exact R|rewrite <-WORD_ADD_ASSOC,word_add_n2w;exact N].
- split;[change(2^32)with 4294967296;change(w2n hp<=2952790016)in Limit;lia|].
rewrite F;split;[lia|split;[lia|right;intros x Hx;unfold start in Hx;rewrite Key in Hx;injection Hx as <-;rewrite F;lia]].
Qed.

Theorem initialized_header_withdrawal_pair input ctxt s0 k h hdr si pl:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start header_binding h ->heap_ptr_at h hdr ->has_word h(strlit "si")si ->memory h si=Word pl ->
exists rows count,remembered_pair h(pl+n2w 48)%w rows count /\w2n count<=2^32 /\
w2n sponge_frontier<=w2n(pl+n2w 48)%w /\w2n(pl+n2w 48)%w+16<=w2n hdr /\descriptor_order start hdr(pl+n2w 48)%w.
Proof. intros D start Site Ptr Si Obj;exact(proj2(proj2(initialized_header_withdrawal_workspace_pair input ctxt s0 k h hdr si pl D Site Ptr Si Obj))). Qed.
End Qz18fb.

Module Qz18fc.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Qz18ce Qz18d0 Qz18cd Qz8f6 Qz8f7 Qz8fc Qz362 Qz41a Qz1c4 Qz44f Qz42 Qz18 Qz3 Qz5 Qz1 Qz81 Qz31e Qz1010 Qze3 Qz159 Qz4f Qz8fe Qz8f3 Qz3ab Qz17c Qz8eb Qz6ad.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Ast.
Import Qz18d1 Qzb03 Qz18d2 Qz900 Qz905 Qz173 Qz18cc Qz1011 Qz1c5 Qzb1d Qz2ac.
Import Qz18f7 Qz957 Qz101e Qz144b Qzb5b Qzb1e Qzb5c Qz4a Qz82c Qzd4.
Import extra.
Import SourceSemantics.
Import Qz18f8 Qz1628 Qz8ff Qz31f Qz318 Qz8ea Qz32a Qze1 Qz1e Qz23 Qz450 Qz54.
Import Qzd36 Qzd35 Qzd2e Qzb9b Qzb55 Qzae3 Qz957 Qz197 Qz630 Qz7 Qz9d7 Qzae2 Qz144a Qzb5e Qz18d3 Qz5d5 Qz55 Qz890 Qz8f.
Local Opaque evaluate guest_table guestAst.
Theorem transaction_call_keeps_pair input ctxt s0 k pre b hdr dst arr (n:N) mark lower slot first second:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start indexed_transactions pre ->evaluate(Call(Some(None,None))(strlit "build_mpt_indexed")header_trie_args,pre)=(None,b) ->
allocated_through(w2n hdr)(globals pre) ->sponge_block_table pre hdr ->
has_word pre(strlit "txr")dst ->w2n hdr<=w2n dst ->w2n dst+32<=w2n heap_limit ->
heap_ptr_at pre mark ->eval pre(header_load(strlit "pl")32)=Some(ValWord arr) ->eval pre(header_load(strlit "pl")40)=Some(ValWord(n2w n)) ->
(0<n ->descriptor_order start hdr arr) ->n<=2^32 ->w2n arr+16*n<=w2n mark ->indexed_descriptor_values pre arr mark n ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
descriptor_order start hdr slot ->w2n sponge_frontier<=w2n slot ->w2n slot+16<=w2n hdr ->remembered_pair pre slot first second ->lower<=clock b ->
allocated_through(w2n hdr)(globals b) /\locals b=locals pre /\sponge_block_table b hdr /\remembered_pair b slot first second.
Proof.
intros D start At Call Floor Table Dest Low Fit Hp Ar Count Order Bound Room V Prior Saved SlotOrder Front SlotFit Pair Time;assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_code _ _ (proj1 M) _ _ At)as C.
split;[exact(indexed_call_heap_floor pre b header_trie_args (w2n hdr) C Floor Call)|].
split;[exact(discard_call_locals _ _ _ _ Call)|].
destruct(ordinary_call_exit _ _ _ _ _ Call Logic.I)as(vs & pc & ls & sh & rv & mid & Args & Look & Body & _ & ->).
assert(Fn:FLOOKUP guest_table(strlit "build_mpt_indexed")=Some([(strlit "slice_arr",One);(strlit "n",One);(strlit "out",One)],(function_body guestFn_build_mpt_indexed,One)))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ C Fn Look)as ->.
lazymatch type of Body with evaluate(_,?st)=_=>set(entry:=st)in * end.
assert(Enter:reached Qz1e.entry_call start(function_body guestFn_build_mpt_indexed)entry).
{ eapply reached_child;[eapply reached_child;[exact At|exact(seq_left_run (panLang.Call(Some(None,None))(strlit "build_mpt_indexed")header_trie_args)after_header_trie pre)]|].
apply called_run with(rt:=sh);exists vs;split;[exact Args|split;[exact Look|exact(returned_discard_has_clock _ _ _ _ Call)]]. }
change(extra.OPT_MMAP(eval pre)[header_load(strlit "pl")32;header_load(strlit "pl")40;Var Local(strlit "txr")]=Some vs)in Args.
cbn[extra.OPT_MMAP]in Args;change(eval pre(Var Local(strlit "txr")))with(FLOOKUP(locals pre)(strlit "txr"))in Args;rewrite Dest in Args.
rewrite Ar,Count in Args;injection Args as <-.
unfold lookup_code in Look;rewrite C,Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <-|discriminate Look].
assert(O:has_word entry(strlit "out")dst)by(unfold entry,has_word;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(CallFields:indexed_descriptor_call entry mark arr n).
{ split;[exact Hp|split;[unfold entry,has_word;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity|split;[unfold entry,has_word;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity|exact(conj Bound(conj Room V))]]]. }
split;[exact(typed_returning_indexed_builder_table input ctxt s0 k entry mid hdr dst lower rv D Enter Prior Saved (validated_descriptor_builder input ctxt s0 k hdr lower D Prior Saved entry mark arr n Enter CallFields Order) Floor Table O Low ltac:(pose proof(w2n_lt heap_limit);lia) Body ltac:(change(lower<=clock mid)in Time;lia))|].
exact(indexed_builder_keeps_pair input ctxt s0 k entry mid hdr dst lower rv mark arr n slot first second D Enter Prior Saved CallFields Order SlotOrder Front SlotFit Pair Floor Table O Low ltac:(pose proof(w2n_lt heap_limit);lia) Body ltac:(change(lower<=clock mid)in Time;lia)).
Qed.
End Qz18fc.

Module Qz18fd.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Qz18ce Qz18d0 Qz18cd Qz8f6 Qz8f7 Qz8fc Qz362 Qz41a Qz1c4 Qz44f Qz42 Qz18 Qz3 Qz5 Qz1 Qz81 Qz31e Qz1010 Qze3 Qz159 Qz4f Qz8fe Qz8f3 Qz3ab Qz17c Qz8eb Qz6ad.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Ast.
Import Qz18d1 Qzb03 Qz18d2 Qz900 Qz905 Qz173 Qz18cc Qz1011 Qz1c5 Qzb1d Qz2ac.
Import Qz18f7 Qz957 Qz101e Qz144b Qzb5b Qzb1e Qzb5c Qz4a Qz82c Qzd4.
Import extra.
Import SourceSemantics.
Import Qz18f8 Qz1628 Qz8ff Qz31f Qz318 Qz8ea Qz32a Qze1 Qz1e Qz23 Qz450 Qz54.
Import lemmas.
Import Qz18fa Qz18fb Qz18fc Qz18d3 Qz18f9 Qzd2e Qz6f8 Qz8ad Qz5d5 Qz8f Qz890 Qz1019.
Local Opaque evaluate guest_table guestAst.
Import Qz101e.
Theorem header_withdrawal_count_and_arguments input ctxt s0 k en caller site hdr si pl arr n rows count ls:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
checked_live_saved_pairs start ->reached Qz1e.entry_call start payload_header_body en ->
heap_ptr_at en hdr ->w2n hdr<=w2n heap_limit ->sponge_block_table en hdr ->has_word en(strlit "si")si ->memory en si=panSem.Word pl ->
w2n sponge_frontier<=w2n pl ->w2n pl+48<=w2n hdr ->
memory en(pl+n2w 32)%w=panSem.Word arr ->memory en(pl+n2w 40)%w=panSem.Word(n2w n) ->n<=2^32 ->
(0<n ->w2n sponge_frontier<=w2n arr /\descriptor_order start hdr arr) ->w2n arr+16*n<=w2n hdr ->indexed_descriptor_values en arr hdr n ->
remembered_pair en(pl+n2w 48)%w rows count ->w2n count<=2^32 ->w2n sponge_frontier<=w2n(pl+n2w 48)%w ->
w2n(pl+n2w 48)%w+16<=w2n hdr ->descriptor_order start hdr(pl+n2w 48)%w ->
lreach payload_header_body en site caller ->calls_here site(strlit "build_mpt_indexed")withdrawal_args ->
Qz81.entry_call caller(strlit "build_mpt_indexed")withdrawal_args(function_body guestFn_build_mpt_indexed)ls One ->
has_word caller(strlit "nwd")count /\ builder_argument_bounds start caller withdrawal_args.
Proof.
intros D start Sites ToEn Hp Cap Tbl Si Obj Bot Room Arr Num Bound Ord Size Values Pair CountBound Front Fit Order R Here Enter.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M ToEn)as Me;pose proof(declaration_base _ _ _ D)as Base.
destruct(checked_pair_order start M Base(live_saved_pairs_sound _ (proj1 M) Sites))as[Prior Saved].
destruct(header_transaction_words en caller site withdrawal_args hdr si pl _ _ Me Si Obj Hp ltac:(lia) Cap Tbl
(payload_header_scratch_layout start en M Base ToEn) R Here)
as(pre & To & Sub & Mp & Pl & (mark & Hm & Grow & Limit) & T & Keep).
destruct(header_tx_buffer_on_partial_run en pre hdr Me Hp Cap To)as(dst & Dest & Low & End).
change(lreach(Seq(panLang.Call(Some(None,None))(strlit "build_mpt_indexed")header_trie_args)after_header_trie)pre site caller)in Sub.
destruct(lreach_seq _ _ _ _ _ Sub)as[(-> & _)|[Left|(post & Call & Tail)]];[contradiction| |].
{ destruct(lreach_first _ _ _ _ Left)as[(-> & _)|(p & st & Edge & _)];[destruct Here as[_ Bad];discriminate|inversion Edge]. }
assert(A:memory pre(pl+n2w 32)%w=panSem.Word arr)by(rewrite Keep;[exact Arr|rewrite frame_slot_offset;pose proof(w2n_lt hdr);lia|rewrite frame_slot_offset;pose proof(w2n_lt hdr);lia]).
assert(N:memory pre(pl+n2w 40)%w=panSem.Word(n2w n))by(rewrite Keep;[exact Num|rewrite frame_slot_offset;pose proof(w2n_lt hdr);lia|rewrite frame_slot_offset;pose proof(w2n_lt hdr);lia]).
assert(Vpre:indexed_descriptor_values pre arr mark n).
{ intros j J;destruct(Values j J)as(ptr & len & Pj & Lj & Range & Nz);exists ptr,len;unfold tx_length_cell in *.
destruct(Ord ltac:(lia))as(L & _);rewrite !Keep by(rewrite frame_slot_offset;pose proof(w2n_lt hdr);lia).
exact(conj Pj(conj Lj(conj(indexed_values_raise hdr mark ptr len Grow Range)Nz))). }
assert(P:remembered_pair pre(pl+n2w 48)%w rows count).
{ destruct Pair as[P1 P2];split;[rewrite Keep;[exact P1|exact Front|lia]|rewrite Keep;[exact P2|rewrite frame_slot_offset;pose proof(w2n_lt hdr);lia|rewrite frame_slot_offset;pose proof(w2n_lt hdr);lia]]. }
destruct(ordinary_call_exit _ _ _ _ _ Call Logic.I)as(vs & pc & bindings & rt & val & mid & Args & _).
change(extra.OPT_MMAP(eval pre)[header_load(strlit "pl")32;header_load(strlit "pl")40;Var Local(strlit "txr")]=Some vs)in Args.
cbn[extra.OPT_MMAP]in Args.
destruct(eval pre(header_load(strlit "pl")32))as[x|]eqn:X;[|discriminate].
destruct(eval pre(header_load(strlit "pl")40))as[y|]eqn:Y;[|discriminate].
destruct(scalar_load_word _ _ _ X)as(wx & ->);destruct(scalar_load_word _ _ _ Y)as(wy & ->).
destruct(local_field_pointer _ _ _ _ X)as(px & Px & Ax);destruct(local_field_pointer _ _ _ _ Y)as(py & Py & Ay).
unfold has_word in Px,Py,Pl;rewrite Pl in Px,Py;injection Px as <-;injection Py as <-;unfold gas_cell in Ax,Ay;rewrite A in Ax;rewrite N in Ay;injection Ax as <-;injection Ay as <-.
destruct(transaction_call_keeps_pair input ctxt s0 k pre post hdr dst arr n mark 0 (pl+n2w 48)%w rows count D
(reached_trans _ _ _ _ _ _ ToEn To) Call ltac:(exists mark;auto) T Dest Low End Hm X Y (fun J=>proj2(Ord J)) Bound ltac:(lia) Vpre Prior Saved Order Front Fit P (N.le_0_l _))
as(Floor & Loc & Tp & [_ Cnt]).
assert(Seen:eval post(header_load(strlit "pl")56)=Some(ValWord count)).
{ destruct(lreach_dec _ _ _ _ _ _ _ Tail)as[(-> & _)|(w & Read & _)];[contradiction|].
change(eval post(header_load(strlit "pl")56)=Some w)in Read.
destruct(scalar_load_word _ _ _ Read)as(sw & ->);destruct(local_field_pointer _ _ _ _ Read)as(p & Pp & Cell).
unfold has_word in Pp;rewrite Loc,Pl in Pp;injection Pp as <-.
unfold gas_cell in Cell;rewrite <-WORD_ADD_ASSOC,word_add_n2w in Cnt;change(memory post(pl+n2w 56)%w=panSem.Word count)in Cnt;rewrite Cnt in Cell;injection Cell as <-;exact Read. }
split.
{ destruct(lreach_dec _ _ _ _ _ _ _ Tail)as[(-> & _)|(v & V & Rest)];[contradiction|].
change(eval post(header_load(strlit "pl")56)=Some v)in V;rewrite Seen in V;injection V as <-.
unfold has_word;lazymatch type of Rest with lreach ?body ?st _ _=>rewrite(lreach_lkeep (strlit "nwd") body st site caller eq_refl Rest) end;reflexivity. }
apply(header_withdrawal_arguments start post caller site hdr (w2n count) ls (mapped_preserved _ _ _ _ Call Mp) Floor Tp);try assumption.
rewrite n2w_w2n;exact Seen.
Qed.
End Qz18fd.

Module Qz18fe.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Qz18ce Qz18d0 Qz18cd Qz8f6 Qz8f7 Qz8fc Qz362 Qz41a Qz1c4 Qz44f Qz42 Qz18 Qz3 Qz5 Qz1 Qz81 Qz31e Qz1010 Qze3 Qz159 Qz4f Qz8fe Qz8f3 Qz3ab Qz17c Qz8eb Qz6ad.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Ast.
Import Qz18d1 Qzb03 Qz18d2 Qz900 Qz905 Qz173 Qz18cc Qz1011 Qz1c5 Qzb1d Qz2ac.
Import Qz18f7 Qz957 Qz101e Qz144b Qzb5b Qzb1e Qzb5c Qz4a Qz82c Qzd4.
Import extra.
Import SourceSemantics.
Import Qz18f8 Qz1628 Qz8ff Qz31f Qz318 Qz8ea Qz32a Qze1 Qz1e Qz23 Qz450 Qz54.
Import Qz18f9 Qz18fa Qz18fd Qz18fb Qz8ad Qz144a.
Local Opaque guestAst.
Import Qzd2e Qzc54 Qzd2a Qzd3a Qz6f8 Qz5d5 Qz8f.
Import lemmas.
Theorem initialized_header_withdrawal_count input ctxt s0 k en caller site ls:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
checked_live_saved_pairs start ->reached Qz1e.entry_call start payload_header_body en ->
lreach payload_header_body en site caller ->calls_here site(strlit "build_mpt_indexed")withdrawal_args ->
Qz81.entry_call caller(strlit "build_mpt_indexed")withdrawal_args(function_body guestFn_build_mpt_indexed)ls One ->
(exists si pl count (hdr:word 64),has_word en(strlit "si")si /\memory en si=Word pl /\memory en(pl+n2w 56)%w=Word count /\
has_word caller(strlit "nwd")count /\w2n count<=2^32 /\w2n sponge_frontier<=w2n(pl+n2w 56)%w /\
w2n(pl+n2w 56)%w+8<=w2n hdr /\digit_workspace_before start(pl+n2w 56)%w /\
(forall rv fin,evaluate(payload_header_body,en)=(Some(panSem.Return rv),fin) ->allocated_through(w2n hdr)(globals fin) /\memory fin(pl+n2w 56)%w=Word count)) /\builder_argument_bounds start caller withdrawal_args.
Proof.
intros D start Sites At Lex Site Enter.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
pose proof(payload_header_scratch_layout start en M (declaration_base _ _ _ D) At)as Layout.
pose proof(path_mapped _ _ _ _ M At)as Me.
destruct(payload_header_binding_entry start en (proj1 M) At)as(h & bindings & rt & To & Act & Eq).
destruct(initialized_header_binding_descriptors input ctxt s0 k h D To)
as(hdr & si & pl & arr & n & Ptr & Cap & Table & Si & Obj & Low & Room & Arr & Count & Bound & Ord & Size & Values).
destruct(initialized_header_withdrawal_workspace_pair input ctxt s0 k h hdr si pl D To Ptr Si Obj)
as(Digit & Gap & rows & count & Pair & CountBound & Front & Fit & Order).
assert(Fn:FLOOKUP guest_table(strlit "payload_header")=Some([(strlit "si",One)],(payload_header_body,One)))by(vm_compute;reflexivity).
assert(A:extra.OPT_MMAP(eval h)[Var Local(strlit "si")]=Some[ValWord si])by(cbn[extra.OPT_MMAP eval];rewrite Si;reflexivity).
destruct(entry_locals h _ _ _ _ _ _ _ _ [ValWord si] (path_code _ _ (proj1 M) _ _ To) Fn Act A)as(_ & B);subst en;subst bindings.
destruct(header_withdrawal_count_and_arguments input ctxt s0 k _ caller site hdr si pl arr n rows count ls D Sites At
Ptr Cap Table eq_refl Obj Low Room Arr Count Bound Ord Size Values Pair CountBound Front Fit Order Lex Site Enter)as(Num & Bounds).
destruct(checked_pair_order start M (declaration_base _ _ _ D)(live_saved_pairs_sound _ (proj1 M) Sites))as[Prior Saved].
assert(Eq56:((pl+n2w 48)+n2w 8)%w=(pl+n2w 56)%w)by(rewrite <-WORD_ADD_ASSOC,word_add_n2w;reflexivity).
split;[|exact Bounds];exists si,pl,count,hdr;split;[reflexivity|split;[exact Obj|split;[rewrite <-Eq56;exact(proj2 Pair)|]]].
split;[exact Num|split;[exact CountBound|split]].
- rewrite <-Eq56,frame_slot_offset by(pose proof(w2n_lt hdr);lia);lia.
- assert(Off48:w2n(pl+n2w 48)%w=w2n pl+48)by(apply frame_slot_offset;pose proof(w2n_lt hdr);lia).
pose proof Fit as Numeric;rewrite Off48 in Numeric.
assert(Slot:w2n(pl+n2w 56)%w=w2n pl+56)by(apply frame_slot_offset;pose proof(w2n_lt hdr);lia).
split;[rewrite Slot;lia|split].
+ intros ws W;specialize(Digit ws W);rewrite Slot;lia.
+ intros rv fin Whole;split.
* eapply returning_payload_header_floor;[exact(proj1 Me)|exists hdr;exact(conj Ptr(conj(N.le_refl _)Cap))|exact Whole].
* rewrite <-Eq56.
exact(proj2(returning_header_pair input ctxt s0 k _ fin hdr si pl arr n rv 0 (pl+n2w 48)%w rows count D At Ptr Cap Table eq_refl Obj Low Room Arr Count Bound Ord Size Values Pair Front Fit Order Prior Saved Whole (N.le_0_l _))).
Qed.
Theorem initialized_header_withdrawal_inputs input ctxt s0 k en caller site ls:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
checked_live_saved_pairs start ->reached Qz1e.entry_call start payload_header_body en ->
lreach payload_header_body en site caller ->calls_here site(strlit "build_mpt_indexed")withdrawal_args ->
Qz81.entry_call caller(strlit "build_mpt_indexed")withdrawal_args(function_body guestFn_build_mpt_indexed)ls One ->
builder_argument_bounds start caller withdrawal_args.
Proof.
intros D start Sites At Lex Here Enter;exact(proj2(initialized_header_withdrawal_count input ctxt s0 k en caller site ls D Sites At Lex Here Enter)).
Qed.
End Qz18fe.

Module Qz18ff.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import Qz1446 Qz1447 Qz1449 Qzb53 Qzb51 Qzb5c Qzb1e Qz159 Qz4f Qz8f3 Qz1e Qz1010 Qz81 Qz31e Qze1 Qz3 Qz5 Qz1 Qz450 Qz23 Qz5d5 Qz54 Qz1444 Qz1011.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Local Lemma root_handle_argument {F}(s:state 64 F) key dst ls h:
code s=guest_table ->
Qz81.entry_call s(strlit "mpt_root")[Var Local key;Var Local dst](function_body guestFn_mpt_root)ls One ->
has_word(set_locals ls(dec_clock s))(strlit "m")h ->has_word s key h.
Proof.
intros C Enter H;pose proof Enter as(vs & A & _).
cbn[extra.OPT_MMAP eval]in A.
destruct(FLOOKUP(locals s)key)as[v|]eqn:V;[|discriminate A].
destruct(FLOOKUP(locals s)dst)as[out|]eqn:O;[|discriminate A];injection A as <-.
destruct(entry_locals s _ _ _ _ _ _ _ _ [v;out] C (proj2(proj2 wrapper_decls)) Enter
ltac:(cbn[extra.OPT_MMAP eval];rewrite V,O;reflexivity))as(_ & ->).
unfold has_word in H;cbn[set_locals locals list.ZIP list.MAP List.map]in H;rewrite FLOOKUP_FUPDATE_LIST in H.
injection H as ->;exact V.
Qed.

Import Qz1773 Qz1772 Qz144b Qz18fe Qz18f9 Qz18fa Qz144a Qz362 Qz6f8 Qz8ad Qz18.
Definition execution_index_entries {F}(start:state 64 F):=forall en site caller args ls,
reached Qz1e.entry_call start(function_body guestFn_execute_block)en ->lreach(function_body guestFn_execute_block)en site caller ->
calls_here site(strlit "build_mpt_indexed")args ->Qz81.entry_call caller(strlit "build_mpt_indexed")args(function_body guestFn_build_mpt_indexed)ls One ->
In args execute_builder_args ->execution_index_inputs start(set_locals ls(dec_clock caller)).
Theorem reached_builder_root_handle input ctxt s0 k entry site caller args:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
checked_live_saved_pairs start ->separated_index_rows start ->execution_index_entries start ->
reached Qz1e.entry_call start(function_body guestFn_build_mpt_indexed)entry ->
lreach(function_body guestFn_build_mpt_indexed)entry site caller ->calls_here site(strlit "mpt_root")args ->
exists mark,has_word caller(strlit "m")mark /\typed_root_handle caller mark.
Proof.
intros D start Sites Rows Exec At Path Call.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
destruct(reached_builder_owner start entry (proj1 M) At)as(body0 & u & q & c & xs & ls & To & Lex & Here & Enter & Eq & Cases).
destruct Cases as[(-> & Args)|(-> & A)].
- assert(Facts:builder_argument_bounds start c xs).
{ destruct Args as[<-|[<-|[]]].
- exact(initialized_header_transaction_inputs input ctxt s0 k u c q ls D To Lex Here Enter).
- exact(initialized_header_withdrawal_inputs input ctxt s0 k u c q ls D Sites To Lex Here Enter). }
pose proof(builder_input_from_arguments start c xs ls (lreach_code _ _ _ _ (path_code _ _ (proj1 M) _ _ To) Lex) Enter Facts)as F.
rewrite <-Eq in F;destruct F as(hdr & mark & arr & n & Fields & Order & Low & Cap & Table).
destruct(checked_pair_order start M (declaration_base _ _ _ D)(live_saved_pairs_sound _ (proj1 M) Sites))as[Prior Saved].
exists mark;exact(indexed_root_caller_handle input ctxt s0 k entry site caller args hdr mark arr n 0 D At Path Call Prior Saved Fields Order Low Cap Table (N.le_0_l _)).
- pose proof(Exec u q c xs ls To Lex Here Enter A)as F;rewrite <-Eq in F.
destruct F as(mark & arr & n & Fields & Order & Cap);exists mark.
exact(execution_root_caller_handle input ctxt s0 k entry site caller args mark arr n D At Path Call Rows Fields Order Cap).
Qed.
Theorem mixed_fill_layout_cases input ctxt s0 k fill:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
checked_live_saved_pairs start ->separated_index_rows start ->execution_index_entries start ->
reached Qz1e.entry_call start(function_body guestFn__node_rlp_fill)fill ->
exists h node,has_word fill(strlit "node")node /\node<>n2w 0 /\
(typed_encoding_root fill h node \/exists en site caller args,
reached Qz1e.entry_call start(function_body guestFn_compute_state_root)en /\
lreach(function_body guestFn_compute_state_root)en site caller /\calls_here site(strlit "mpt_root")args /\
((args=[Var Local(strlit "mpt");Var Local(strlit "root")] /\has_word caller(strlit "mpt")h) \/(args=[Var Local(strlit "state_mpt");Var Local(strlit "out")] /\has_word caller(strlit "state_mpt")h)) /\
state_frame caller=state_frame fill /\memory caller h=panSem.Word node).
Proof.
intros D start Sites Rows Inputs Visit;assert(C:code start=guest_table)by exact(evaluate_decls_functions _ guestAst s0 D).
destruct(fill_origin_layout start fill C Visit)as(root & h & node & Root & H & Dom & LoadNode & N & Nd & Frame & Typed).
exists h,node;split;[exact Nd|split;[exact N|]].
destruct(reached_root_owner start root C Root)as(body & en & site & caller & args & ls & At & Path & Call & Enter & -> & Cases).
destruct Cases as[(-> & ->)|(-> & Cases)].
- left;apply Typed;destruct(reached_builder_root_handle input ctxt s0 k en site caller _ D Sites Rows Inputs At Path Call)as(mark & Mark & Handle).
pose proof(lreach_code _ _ _ _ (path_code _ _ C _ _ At) Path)as Code.
pose proof(root_handle_argument caller _ _ ls h Code Enter H)as Bound.
unfold has_word in Bound;rewrite Mark in Bound;injection Bound as <-;exact Handle.
- right;exists en,site,caller,args;refine(conj At(conj Path(conj Call(conj _ (conj (eq_sym Frame) LoadNode))))).
pose proof(lreach_code _ _ _ _ (path_code _ _ C _ _ At) Path)as Code.
destruct Cases as[->| ->];[left|right];split;[reflexivity| |reflexivity|];exact(root_handle_argument caller _ _ ls h Code Enter H).
Qed.
End Qz18ff.
