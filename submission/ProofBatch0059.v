From Candidate Require Import ProofBatch0000 ProofBatch0003 ProofBatch0012 ProofBatch0023 ProofBatch0024 ProofBatch0025 ProofBatch0021 ProofBatch0026 ProofBatch0013 ProofBatch0002 ProofBatch0035 ProofBatch0022 ProofBatch0036 ProofBatch0001 ProofBatch0006 ProofBatch0005 ProofBatch0029 ProofBatch0007 ProofBatch0054 ProofBatch0045 ProofBatch0058 ProofBatch0056 ProofBatch0004 ProofBatch0008 ProofBatch0028 ProofBatch0014 ProofBatch0018 ProofBatch0027 ProofBatch0009 ProofBatch0020 ProofBatch0030 ProofBatch0033 ProofBatch0031 ProofBatch0032 ProofBatch0034 ProofBatch0039 ProofBatch0038 ProofBatch0046 ProofBatch0040 ProofBatch0042 ProofBatch0053 ProofBatch0010 ProofBatch0011 ProofBatch0048 ProofBatch0043 ProofBatch0055 ProofBatch0057 ProofBatch0052 ProofBatch0050 ProofBatch0019 ProofBatch0041 ProofBatch0017 ProofBatch0047 ProofBatch0049 ProofBatch0044 ProofBatch0051 ProofBatch0037.
From Galette Require Base Classical.
From Galette.HOL.src.n_bit Require words alignment.
From Galette.HOL.src.finite_maps Require finite_map alist.
From Galette.HOL.src.string Require string.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.cakeml.pancake Require panLang.
From Galette.cakeml.pancake.semantics Require panSem panProps.
From InitE.Guest Require Ast GasLimit HostMemory.
From Galette.cakeml.compiler.encoders.asm Require asm.
From InitE.InitE Require Parameters SourceSemantics Challenge NatE SubmissionModel Observations.
From Galette.HOL.src.n_bit.words Require lemmas.
From Galette.HOL.src.list.src Require list.
From Galette.HOL.src.list.src.list Require extra.
From Galette.HOL.src.coretypes Require option.
From Galette.cakeml.compiler.backend.proofs Require stack_removeProof.
From Galette.cakeml.semantics.ffi Require ffi.
From InitE.Baseline Require Submission.

Module Qz1000.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz7e Qz19d Qz2f4 Qz31f Qz320 Qz322 Qz2a3 Qz34e Qz1d Qz1a2 Qz51.
Import asm.
Import panLang.
Import Qz34f Qz469 Qz19d Qz1.
Import Qz46a Qz46b Qz2c9 Qz195 Qz191.
Import Qz4d0 Qz4ba Qz194 Qz19b.
Import Qz4d1 Qz4be.
Import Qz3e Qzdb Qz2cd Qz63 Qz64 Qz4d2 Qz5f Qz4b Qza6 Qz51 Qz4d4 Qz4bb Qz7f Qz46 Qza4 Qz17 Qz2c7 Qz3a5 Qz196.
Import Parameters.
Import lemmas.
Import Qz4d5 Qz4d6 Qz4da Qze6 Qz321.
Import Qzd87.
Import Qzdcf Qz942 Qz2f5 Qzfff Qzfec Qz31f.
Open Scope N_scope.
(* The process_message call of the message wrapper: its only lexical path is to_ordinary, through
   the allocated prefix (alloc, clear, frame := 0) and the routing If. The callee entry keeps the
   msg word, the transported arena pointers, the memory below hp, and every global key that
   alloc and trap_with never assign (ev, cur_cont, evm_empty). *)
Definition alloc_closure:=call_closure 5000 [] [strlit "alloc"].
Definition in_alloc f:=existsb(fun g=>bool_decide(g=f))alloc_closure.
Definition alloc_key key:=List.forallb(Qz2f5.entry_ok key in_alloc)(functions guestAst)=true.
Example alloc_keys:alloc_key(strlit "evm_empty") /\alloc_key(strlit "ev") /\alloc_key(strlit "cur_cont") /\in_alloc(strlit "alloc")=true.
Proof. unfold alloc_key;vm_compute;repeat split;reflexivity. Qed.
Lemma prefix_keeps_key {F} key(Ok:alloc_key key)(s t:state 64 F)q hp fp sp:
code s=guest_table ->arena_pointers s hp fp sp ->ordered_arenas hp fp sp ->follows_route out_path route_body s q t ->
FLOOKUP(globals t)key=FLOOKUP(globals s)key.
Proof.
intros C P O H;rewrite route_prefix_shape in H.
destruct H as(p & a & [= <-] & Skip & b & v & [= <-] & Alloc & c & z & [= <-] & Clear & f & last & [= <-] & Decl & Q & T);subst q t.
inversion Skip;subst;match goal with E:evaluate(panLang.Skip,_)=(None,_) |- _=>rewrite evaluate_eqn in E;injection E as <- end.
unfold obtain_output in Alloc;inversion Alloc;subst.
- match goal with E:Qz7e.entry_call _ _ _ _ _ _ |- _=>destruct E as(vs & Args & L & _);injection Args as <-;
unfold lookup_code in L;rewrite C,alloc_lookup_fields in L;destruct(_ && _)%bool in L;discriminate L end.
- match goal with Enter:Qz7e.entry_call _ _ _ _ _ _,Body:evaluate(?pb,?sb)=(Some(panSem.Return _),_) |- _=>
pose proof(run_keeps_key key in_alloc Ok(pb,sb)C(allowed_callee key in_alloc Ok _ _ _ _ _ _ C Enter(proj2(proj2(proj2 alloc_keys))))_ _ Body)as KA;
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
unfold frame_local in Decl;inversion Decl;subst;cbn[set_var set_locals globals];rewrite Glob;exact KA.
Qed.
Definition process_mark(p:prog 64):bool:=match p with panLang.Call _ g _|DecCall _ _ g _ _=>bool_decide(g=strlit "process_message")|_=>false end.
Example ordinary_paths:mark_paths process_mark message_wrapper=[to_ordinary].
Proof. vm_compute;reflexivity. Qed.
Lemma process_message_table:FLOOKUP guest_table(strlit "process_message")=Some([(strlit "msg",One)],(function_body guestFn_process_message,One)).
Proof. vm_compute;reflexivity. Qed.
Theorem process_call_entry {F}(en st:state 64 F) m ptr hp fp sp p args pc ls sh:
code en=guest_table ->has_word en(strlit "msg")m ->arena_pointers en hp fp sp ->ordered_arenas hp fp sp ->w2n m+176<=w2n hp ->
gas_cell en m 24=panSem.Word ptr ->
top_reached message_wrapper en p st ->calls_here p(strlit "process_message")args ->Qz7e.entry_call st(strlit "process_message")args pc ls sh ->
let e:=set_locals ls(dec_clock st) in
pc=function_body guestFn_process_message /\has_word e(strlit "msg")m /\
arena_pointers e(heap_next hp(n2w 96))fp sp /\ordered_arenas(heap_next hp(n2w 96))fp sp /\
(forall a,w2n a+8<=w2n hp ->memory e a=memory en a) /\
(forall key,alloc_key key ->FLOOKUP(globals e)key=FLOOKUP(globals en)key).
Proof.
intros C Msg P O Fit Cell R Here Entry e.
pose proof(path_code _ _ C _ _(top_reached_reached R))as Cs.
destruct(top_follows _ _ _ _ R)as(ds & Fo).
assert(Mk:process_mark p=true).
{ destruct p;cbn [calls_here] in Here;try contradiction;destruct Here as[-> _];cbn [process_mark];apply bool_decide_spec;reflexivity. }
pose proof(mark_paths_sound _ _ _ _(follows_lex _ _ _ _ _ Fo)Mk)as In.
rewrite ordinary_paths in In;destruct In as[<-|[]].
change(follows_route(out_path++[seq_first;conditional_no])route_body en p st)in Fo.
destruct(follows_app _ _ _ _ _ _ Fo)as(b & u & Pre & Rest).
assert(Region:allocated_region en m)by(exists hp,fp,sp;auto).
destruct(output_prefix_target en u b m ptr C Msg Region Cell Pre)as(-> & Mu & Cu & _).
destruct(output_prefix_heap en u route_site hp fp sp C P O Pre)as(Pu & Ou & _ & Keep).
pose proof(fun key Ok=>prefix_keeps_key key Ok en u route_site hp fp sp C P O Pre)as Gk.
destruct Rest as(b1 & u1 & D1 & C1 & b2 & u2 & D2 & C2 & <- & <-).
rewrite(proj2 wrapper_route)in D1,C1;cbn [descend] in D1;injection D1 as <-.
destruct(seq_child _ _ _ _ _ C1)as[[_ ->]|[E _]];[|exfalso;exact(proj2 route_parts E)].
cbn [descend] in D2;injection D2 as <-.
destruct(if_child _ _ _ _ _ _ C2)as(w & _ & _ & ->).
cbn [process_call calls_here] in Here;destruct Here as[_ <-].
pose proof Entry as(vs & Args & L & _).
cbn [extra.OPT_MMAP eval]in Args;unfold has_word in Mu;rewrite Mu in Args;injection Args as <-.
unfold lookup_code in L;rewrite Cs,process_message_table in L;destruct(_ && _)%bool in L;[|discriminate L];injection L as Pc Ls _;subst pc ls.
split;[reflexivity|split].
- unfold e,has_word;cbn [locals set_locals].
rewrite FLOOKUP_FUPDATE_LIST;reflexivity.
- split;[exact Pu|split;[exact Ou|split]];[intros a Lo;exact(Keep a Lo)|intros key Ok;exact(Gk key Ok)].
Qed.
Import Qzffd Qzee5 Qz2b2 Qzdb Qz2ff.
Import Parameters.
(* The message fields the open path reads, stated at the wrapper entry. *)
Definition entry_message_fields {F}(en:state 64 F)(m:word 64):=exists len gas bank oev ocont,
FLOOKUP(globals en)(strlit "ev")=Some(ValWord oev) /\FLOOKUP(globals en)(strlit "cur_cont")=Some(ValWord ocont) /\empty_word en /\
gas_cell en m 120=panSem.Word len /\gas_cell en m 40=panSem.Word gas /\gas_cell en m 48=panSem.Word bank.
Theorem process_entry_ready {F}(en st:state 64 F) m ptr p args pc ls sh:
mapped en ->has_word en(strlit "msg")m ->allocated_region en m ->gas_cell en m 24=panSem.Word ptr ->entry_message_fields en m ->
top_reached message_wrapper en p st ->calls_here p(strlit "process_message")args ->Qz7e.entry_call st(strlit "process_message")args pc ls sh ->
pc=function_body guestFn_process_message /\pm_open_ready(set_locals ls(dec_clock st)) /\empty_shaped(set_locals ls(dec_clock st)).
Proof.
intros M Msg(hp & fp & sp & P & O & Fit)Cell(len & gas & bank & oev & ocont & Ev & Cc & (w & Em) & Len & Gas & Bank)R Here Entry.
destruct(process_call_entry en st m ptr hp fp sp p args pc ls sh(proj1 M)Msg P O Fit Cell R Here Entry)as(Pc & Me & Pe & Oe & Keep & Gk).
destruct alloc_keys as(Ke & Kv & Kc & _).
pose proof(w2n_lt hp)as Hl.
assert(Field:forall k,k<=168 ->gas_cell(set_locals ls(dec_clock st))m k=gas_cell en m k).
{ intros k Kb;unfold gas_cell;apply Keep;rewrite frame_slot_offset by lia;lia. }
pose proof(path_mapped _ _ _ _ M(top_reached_reached R))as Ms.
split;[exact Pc|split].
- split;[exact Ms|].
exists m,(heap_next hp(n2w 96)),fp,sp,len,gas,bank,oev,ocont.
split;[exact Me|split;[exact Pe|split;[|split;[rewrite(Gk _ Kv);exact Ev|split;[rewrite(Gk _ Kc);exact Cc|]]]]].
+ exact Oe.
+ pose proof Oe as(_ & _ & Sf & _);destruct O as(_ & Hs & _);split;[left;lia|split;[lia|]].
rewrite !Field by lia;split;[exact Len|split;[exact Gas|split;[exact Bank|]]].
exists w;rewrite(Gk _ Ke);exact Em.
- exists(ValWord w);split;[rewrite(Gk _ Ke);exact Em|reflexivity].
Qed.
End Qz1000.

Module Qz1001.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qz4b Qz63 Qz5 Qz1.
Import panLang.
Import Qz94 Qz49 Qz4a Qz2f9 Qz356 Qz72 Qz17.
Import Qz3.
Import Qz357 Qz3c Qz95 Qz105 Qz77.
Import Qz358 Qz359 Qz7e Qz38b Qz7a Qz30f Qz303 Qz78 Qz304 Qz1d9 Qzc Qz7b.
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
Import Qz3c3 Qz3c4 Qz3c5.
Import Qz3c6.
Import Qz3c7 ProtectedGlobal Qz3c8 Qz37e Qz2a5.
Import Qz3c9 Qz3cc Qz9a.
Import Qz3ce Qz3cd Qz3cf Qz3d0 Qz191 Qz342 Qz33c.
Import Qz3d1 Qz42a Qz42d Qz42e.
Import Qz42f Qz430 Qz3f7 Qz427.
Import Qz431 Qz436 Qz435 Qz400 Qz434 Qz432 Qz1d Qz43a Qz22 Qz437.
Import Qz316 Qz317 Qz318.
Import Qz43b Qz319 Qz31a.
Import Qz1a3 Qz43d Qz43e Qz440 Qz441 Qz346 Qz327 Qz323 Qz2f7 Qz2f9 Qz2f6 Qz2f5.
Import Qz442 Qz443 Qz447 Qz444 Qz31c Qz43c.
Import Qz19d Qz1c5 Qz1c6.
Import Qz611 Qz60f Qz5ef.
Import Qz62f Qz2b9 Qz2f4 Qz5f2 Qz347 Qz9d3 Qzfec Qz31f Qz3a5 Qz17 Qz2ff Qz5f.
Import Parameters.
Open Scope N_scope.
(* Arena pointers at the reached open sites Seq q after_open of a run nested in the source run.
   Every such q is the frame_open call (no other node has after_open as its tail), and the
   paired source traversal gives ordered arenas at any frame_open site whose clock is at least
   the level L of the release facts. *)
Definition open_call(p:prog 64):bool:=match p with Seq(panLang.Call _ f _)_=>bool_decide(f=strlit "frame_open")|_=>false end.
Definition other_open(p:prog 64):bool:=match p with
|Seq q(Seq panLang.Skip(Seq panLang.Skip(DecCall k _ f [] _)))=>bool_decide(k=strlit "snapshot") &&bool_decide(f=strlit "state_snapshot") &&negb(open_call(Seq q panLang.Skip))|_=>false end.
Example open_tables:forallb(excluded_entry open_call arena_family)(functions guestAst)=true /\
forallb(excluded_entry open_call init_only)(functions guestAst)=true /\excludes_site open_call init_only first_initializer=true /\
forallb(excluded_entry other_open(fun _=>true))(functions guestAst)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma other_open_site q:other_open(Seq q after_open)=negb(open_call(Seq q after_open)).
Proof.
unfold other_open,after_open,resume_setup.
replace(bool_decide(strlit "snapshot"=strlit "snapshot"))with true by(symmetry;apply bool_decide_spec;reflexivity).
replace(bool_decide(strlit "state_snapshot"=strlit "state_snapshot"))with true by(symmetry;apply bool_decide_spec;reflexivity).
destruct q;reflexivity.
Qed.
Theorem nested_open_arenas {F}(start e:state 64 F) pc L:
mapped start ->base_addr start=n2w sourceBase ->
unpaired_releases_from Qz1d.entry_call start L ->saved_pair_words Qz1d.entry_call start L ->
reached Qz1d.entry_call start pc e ->excludes_site other_open(fun _=>true)pc=true ->
forall q u,reached pc e(Seq q after_open)u ->L<=clock u ->exists hp fp sp,arena_pointers u hp fp sp /\ordered_arenas hp fp sp.
Proof.
intros M B U P Root X q u Path Low.
destruct open_tables as(T1 & T2 & T3 & T4).
pose proof(path_code _ _(proj1 M)_ _ Root)as Ce.
pose proof(excluded_reach other_open(fun _=>true)T4 pc e _ _ Ce X Path)as Off.
rewrite other_open_site in Off;apply Bool.negb_false_iff in Off.
exact(paired_source_arena open_call start u(Seq q after_open)L T1 T2 eq_refl eq_refl T3
ltac:(intro tag;destruct tag;reflexivity) ltac:(intros tag tail;destruct tag;vm_compute;reflexivity)
M B U P Off(reached_trans _ _ _ _ _ _ Root Path)Low).
Qed.
Example process_open_excluded:excludes_site other_open(fun _=>true)(function_body guestFn_process_message)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma open_site_call {F}(e u:state 64 F) pc q:code e=guest_table ->excludes_site other_open(fun _=>true)pc=true ->
reached pc e(Seq q after_open)u ->exists kind args,q=panLang.Call kind(strlit "frame_open")args.
Proof.
intros Ce X Path;destruct open_tables as(_ & _ & _ & T4).
pose proof(excluded_reach other_open(fun _=>true)T4 pc e _ _ Ce X Path)as Off.
rewrite other_open_site in Off;apply Bool.negb_false_iff in Off.
destruct q;try discriminate Off;cbn [open_call] in Off;apply bool_decide_spec in Off;subst;eauto.
Qed.
End Qz1001.

Module Qz1002.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qz4b Qz63 Qz5 Qz1.
Import panLang.
Import Qz94 Qz49 Qz4a Qz2f9 Qz356 Qz72 Qz17.
Import Qz3.
Import Qz357 Qz3c Qz95 Qz105 Qz77.
Import Qz358 Qz359 Qz7e Qz38b Qz7a Qz30f Qz303 Qz78 Qz304 Qz1d9 Qzc Qz7b.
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
Import Qz3c3 Qz3c4 Qz3c5.
Import Qz3c6.
Import Qz3c7 ProtectedGlobal Qz3c8 Qz37e Qz2a5.
Import Qz3c9 Qz3cc Qz9a.
Import Qz3ce Qz3cd Qz3cf Qz3d0 Qz191 Qz342 Qz33c.
Import Qz3d1 Qz42a Qz42d Qz42e.
Import Qz42f Qz430 Qz3f7 Qz427.
Import Qz431 Qz436 Qz435 Qz400 Qz434 Qz432 Qz1d Qz43a Qz22 Qz437.
Import Qz316 Qz317 Qz318.
Import Qz43b Qz319 Qz31a.
Import Qz1a3 Qz43d Qz43e Qz440 Qz441 Qz346 Qz327 Qz323 Qz2f7 Qz2f9 Qz2f6 Qz2f5.
Import Qz442 Qz443 Qz447 Qz444 Qz31c Qz43c.
Import Qz19d Qz1c5 Qz1c6.
Import Qz611 Qz60f Qz5ef.
Import Qz62f Qz2b9 Qz2f4 Qz5f2 Qz347 Qz9d3 Qzfec Qz31f Qz3a5 Qz17 Qz2ff Qz5f.
Import Parameters.
Open Scope N_scope.
(* Arena pointers at the reached child_message call nodes of a run nested in the source run, from
   the paired source traversal, for states whose clock is at least the release level L. *)
Definition cm_call(p:prog 64):bool:=match p with
|panLang.Call _ f _|DecCall _ _ f _ _=>bool_decide(f=strlit "child_message")|_=>false end.
Example cm_call_tables:forallb(excluded_entry cm_call arena_family)(functions guestAst)=true /\
forallb(excluded_entry cm_call init_only)(functions guestAst)=true /\excludes_site cm_call init_only first_initializer=true /\
cm_call Qz1d.entry_call=false /\cm_call(Seq first_initializer after_mem_init)=false.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem cm_call_arenas {F}(start e:state 64 F) pc L p s args:
mapped start ->base_addr start=n2w sourceBase ->
unpaired_releases_from Qz1d.entry_call start L ->saved_pair_words Qz1d.entry_call start L ->
reached Qz1d.entry_call start pc e ->reached pc e p s ->calls_here p(strlit "child_message")args ->L<=clock s ->
exists hp fp sp,arena_pointers s hp fp sp /\ordered_arenas hp fp sp.
Proof.
intros M B U P Root Path Here Low.
destruct cm_call_tables as(T1 & T2 & T3 & T4 & T5).
assert(Obs:cm_call p=true).
{ destruct p;cbn [calls_here] in Here;try contradiction;destruct Here as[-> _];cbn [cm_call];apply bool_decide_spec;reflexivity. }
exact(paired_source_arena cm_call start s p L T1 T2 T4 T5 T3
ltac:(intro tag;destruct tag;vm_compute;reflexivity) ltac:(intros tag tail;destruct tag;reflexivity)
M B U P Obs(reached_trans _ _ _ _ _ _ Root Path)Low).
Qed.
End Qz1002.

Module Qz1003.
Import Base Classical.
Import words.
Import finite_map.
Import panLang.
Import panSem panProps.
Import Qz7e Qz63b.
Open Scope N_scope.
Local Opaque evaluate.
(* A TimeOut at a reached child is the root's result. *)
Local Ltac resume_entry H :=
destruct H as (vs & Args & Lookup & Nonzero);
rewrite Args, Lookup, (proj2 (N.eqb_neq _ _) Nonzero), fix_clock_evaluate.
Lemma child_abort {F} x p (s:state 64 F) q u:x=TimeOut \/x=Error ->
child_run p s q u ->fst(evaluate(q,u))=Some x ->fst(evaluate(p,s))=Some x.
Proof.
intros X Edge T;destruct X as[->| ->];(
destruct Edge;rewrite(evaluate_eqn _);cbn [evaluate_body];try rewrite fix_clock_evaluate;
[rewrite H,(proj2(bool_decide_spec _)H0);
change(set_var x val s)with(set_locals(locals s |+ (x,val))s) in T;
destruct(evaluate(p,set_locals(locals s |+ (x,val))s));exact T
|destruct(evaluate(p,s))as[[res|]next];cbn [fst] in T|-*;[exact T|discriminate T]
|rewrite H;exact T
|rewrite H;cbn [ValWord];destruct(negb _);exact T
|resume_entry H;
destruct(evaluate(body,set_locals ls(dec_clock s)))as[[res|]next];cbn [fst] in T;[|discriminate T];
injection T as ->;destruct kind as[[[[k name]|]handler]|];reflexivity
|resume_entry H;
destruct(evaluate(body,set_locals ls(dec_clock s)))as[[res|]next];cbn [fst] in T;[|discriminate T];
injection T as ->;reflexivity
|rewrite H;cbn [ValWord];assert(Nonzero:bool_decide(w=n2w 0)=false);
[destruct(bool_decide _)eqn:Zero;[apply bool_decide_spec in Zero;contradiction|reflexivity]|];
rewrite Nonzero,(proj2(N.eqb_neq _ _)H1);cbn [negb];
destruct(evaluate(p,dec_clock s))as[[res|]next];cbn [fst] in T;[|discriminate T];injection T as ->;reflexivity
|rewrite H;cbn [ValWord];assert(Nonzero:bool_decide(w=n2w 0)=false);
[destruct(bool_decide _)eqn:Zero;[apply bool_decide_spec in Zero;contradiction|reflexivity]|];
rewrite Nonzero,(proj2(N.eqb_neq _ _)H1);cbn [negb];rewrite H2;destruct H3 as[->| ->];exact T
|resume_entry H;rewrite H0;
rewrite(proj2(bool_decide_spec _)eq_refl),H1;
rewrite(proj2(bool_decide_spec _)H2),H3;exact T
|resume_entry H;rewrite H0;
rewrite(proj2(bool_decide_spec _)H1),(proj2(bool_decide_spec _)H2);
destruct(evaluate(q,_))eqn:E;cbn [fst] in T|-*;exact T]).
Qed.
Theorem reached_abort {F} x root(start:state 64 F) p s:x=TimeOut \/x=Error ->
reached root start p s ->fst(evaluate(p,s))=Some x ->fst(evaluate(root,start))=Some x.
Proof. intros X;induction 1;intro T;[exact T|exact(IHreached(child_abort _ _ _ _ _ X H0 T))]. Qed.
(* A reached call site of a returning run has a nonzero clock and consumes a tick. *)
Theorem reached_call_slack {F} root(start t:state 64 F) v p s kind f args:
evaluate(root,start)=(Some(Return v),t) ->reached root start(Seq(panLang.Call kind f args)p)s ->clock t<clock s.
Proof.
intros Run R.
assert(Abort:forall x,x=TimeOut \/x=Error ->fst(evaluate(Seq(panLang.Call kind f args)p,s))<>Some x).
{ intros x X Tc;pose proof(reached_abort _ _ _ _ _ X R Tc)as Root;rewrite Run in Root;cbn [fst] in Root;destruct X as[->| ->];discriminate Root. }
assert(Unf:forall w,evaluate(panLang.Call kind f args,s)=w ->fst(evaluate(Seq(panLang.Call kind f args)p,s))=
match w with(None,s1)=>fst(evaluate(p,s1))|(r,_)=>r end).
{ intros w Ew;rewrite(evaluate_eqn(Seq _ _));cbn [evaluate_body];rewrite fix_clock_evaluate,Ew;destruct w as[[r|]x];reflexivity. }
destruct(extra.OPT_MMAP(eval s)args)as[vs|]eqn:Args.
2:{ exfalso;refine(Abort Error(or_intror eq_refl)_);rewrite(Unf(Some Error,s));[reflexivity|].
rewrite(evaluate_eqn(panLang.Call _ _ _));cbn [evaluate_body];rewrite Args;reflexivity. }
destruct(lookup_code(code s)f vs)as[[body[ls rt]]|]eqn:Look.
2:{ exfalso;refine(Abort Error(or_intror eq_refl)_);rewrite(Unf(Some Error,s));[reflexivity|].
rewrite(evaluate_eqn(panLang.Call _ _ _));cbn [evaluate_body];rewrite Args,Look;reflexivity. }
destruct(N.eq_dec(clock s)0)as[Z|Nz].
- exfalso;refine(Abort TimeOut(or_introl eq_refl)_);rewrite(Unf(Some TimeOut,empty_locals s));[reflexivity|].
rewrite(evaluate_eqn(panLang.Call _ _ _));cbn [evaluate_body];rewrite Args,Look,Z;reflexivity.
- assert(E:Qz7e.entry_call s f args body ls rt)by(exists vs;auto).
pose proof(reached_exit_clock _ _ _ _(reached_child _ _ _ _ _ _(reached_child _ _ _ _ _ _ R(seq_left_run _ _ _))(called_run _ _ _ _ _ _ _ E)))as Le.
rewrite Run in Le;change(clock t<=clock s-1)in Le;lia.
Qed.
Import Qz31f.
(* Any reached call node (Call or DecCall) of a returning run consumes a tick. *)
Theorem reached_calls_slack {F} root(start t:state 64 F) v p s f args:
evaluate(root,start)=(Some(Return v),t) ->reached root start p s ->calls_here p f args ->clock t<clock s.
Proof.
intros Run R Here.
assert(Abort:forall x,x=TimeOut \/x=Error ->fst(evaluate(p,s))<>Some x).
{ intros x X Tc;pose proof(reached_abort _ _ _ _ _ X R Tc)as Root;rewrite Run in Root;cbn [fst] in Root;destruct X as[->| ->];discriminate Root. }
destruct p;cbn [calls_here] in Here;try contradiction;destruct Here as[-> ->].
- destruct(extra.OPT_MMAP(eval s)args)as[vs|]eqn:Args.
2:{ exfalso;refine(Abort Error(or_intror eq_refl)_);rewrite evaluate_eqn;cbn [evaluate_body];rewrite Args;reflexivity. }
destruct(lookup_code(code s)f vs)as[[body[ls rt]]|]eqn:Look.
2:{ exfalso;refine(Abort Error(or_intror eq_refl)_);rewrite evaluate_eqn;cbn [evaluate_body];rewrite Args,Look;reflexivity. }
destruct(N.eq_dec(clock s)0)as[Z|Nz].
+ exfalso;refine(Abort TimeOut(or_introl eq_refl)_);rewrite evaluate_eqn;cbn [evaluate_body];rewrite Args,Look,Z;reflexivity.
+ assert(E:Qz7e.entry_call s f args body ls rt)by(exists vs;auto).
pose proof(reached_exit_clock _ _ _ _(reached_child _ _ _ _ _ _ R(called_run _ _ _ _ _ _ _ E)))as Le.
rewrite Run in Le;change(clock t<=clock s-1)in Le;lia.
- destruct(extra.OPT_MMAP(eval s)args)as[vs|]eqn:Args.
2:{ exfalso;refine(Abort Error(or_intror eq_refl)_);rewrite evaluate_eqn;cbn [evaluate_body];rewrite Args;reflexivity. }
destruct(lookup_code(code s)f vs)as[[body[ls rt]]|]eqn:Look.
2:{ exfalso;refine(Abort Error(or_intror eq_refl)_);rewrite evaluate_eqn;cbn [evaluate_body];rewrite Args,Look;reflexivity. }
destruct(N.eq_dec(clock s)0)as[Z|Nz].
+ exfalso;refine(Abort TimeOut(or_introl eq_refl)_);rewrite evaluate_eqn;cbn [evaluate_body];rewrite Args,Look,Z;reflexivity.
+ assert(E:Qz7e.entry_call s f args body ls rt)by(exists vs;auto).
pose proof(reached_exit_clock _ _ _ _(reached_child _ _ _ _ _ _ R(bound_run _ _ _ _ _ _ _ _ _ E)))as Le.
rewrite Run in Le;change(clock t<=clock s-1)in Le;lia.
Qed.
End Qz1003.

Module Qz1004.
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
Import Qz6ba Qz975 Qz6ca Qz972 Qz973 Qz79b Qz123 Qzfd7 Qz29d Qz9dc Qz5dc Qz2f5 Qzfd8 Qzd0e Qzfda Qzfdb Qz977 Qz6c5 Qz159 Qz9de Qzd0f Qz5fa Qz2f4 Qz436 Qz46 Qz2b8 Qz46b Qz22 Qz31a Qz5db Qz5d9 Qz5da Qz31c Qz39b Qz320 Qz99a Qz97e Qz431 Qz442 Qz6c0 Qz2f0 Qz7 Qz3fa Qz3fc Qz400 Qz17 Qz655 Qz654 Qz5f7 Qz5ed Qz4b8 Qz4cb Qz5f8 Qz631 Qz3a4 Qz9e3 Qza4 Qzd13 Qz3a5 Qz5f9 Qz5dd Qzfdd Qz2ff Qz60f Qz5d6 Qz4c1 Qz19d Qz63b Qz31f Qz630 Qz7e Qz9b3 Qz632 Qz50 Qz51 Qz349 Qz5f2 Qz633 Qz659 Qz3ac Qz46c Qz46a Qz1a3 Qzd6c Qz638 Qz954 Qz1d Qz6b8 Qz5f3 Qz634 Qz5f5 Qz652 Qz162 Qzfed Qzfec Qzfee Qz1a2 Qz19e Qz2b7 Qz5d2 Qz4b Qz6a2 Qzd10 Qzaea Qzfd9 Qzfeb Qzfde.
Import Qz3 Qz5 Qz1 Qz49 Qz7f Qz63 Qze4 Qz8c Qz196 Qzd7 Qza8 Qz126 Qz131 Qzdb Qz90. Import Qzef4 Qzff1 Qz1002 Qz1003.
Open Scope N_scope. Local Opaque evaluate guest_table. Import Qz197. Import Qz48 Qz3e. Import Qz3c3 Qz2a5 Qz2b9 Qz17 Qz4ab Qz4ad Qz150 Qz2cb Qz2f5 Qz352 Qz51. Import Qz7e Qz19d Qz2b7 Qz93f Qz9b0. Import Qz1a3 Qz2b8 Qze5 Qz942 Qz943 Qzee4 Qzee5 Qzee6 Qzee7 Qz2b2 Qz2f4 Qzeea Qzeeb Qzeee Qzeef Qz2b4 Qzfa3 Qzd91 Qz2a8 Qza8 Qz93e ProtectedGlobal Qz337 Qz8c Qzfa4 Qz944 Qzfcd Qzfef Qzff5 Qz31f Qz43e Qz440 Qz2f6 Qz31a Qz444 Qzee9 Qz4ac Qz941 Qz940 Qz2ff Qzff6 LowCells Qzff7 Qzff8 Qzffb Qz5f Qzffc Qzee0 Qzdc8 Qz843 Qz6d1 Qz198 Qzffd Qzfec Qz3a5.
Import Qzffe.
Import Parameters.
Import Qzfff Qz4d6 Qz1000.
Import Qz1001 Qz9d3.
Open Scope N_scope.
(* The Arena obligation from the paired source traversal. Clients supply either a strict clock
   slack at the open sites inside the process_message call, or lower+1 <= clock ret. *)
Definition process_core_obligations {F}(pc:prog 64)(e:state 64 F)(a:word 64):=
marked_w pc e /\low_w pc e a /\
(forall base oev ocont p s args pc' ls sh rec ev,reached pc e p s ->calls_here p(strlit "start_child")args ->
entry_call s(strlit "start_child")args pc' ls sh ->marked_placement s base oev ocont rec ev ->scratch_order(w2n rec)(globals s) ->
forall c v m,launch_at s rec c v m ->start_site_ready(set_locals ls(dec_clock s))m v).
Lemma wrapper_callee_reached {F}(en st:state 64 F) p f args pc ls sh:
top_reached message_wrapper en p st ->calls_here p f args ->Qz7e.entry_call st f args pc ls sh ->
reached message_wrapper en pc(set_locals ls(dec_clock st)).
Proof.
intros R Here Entry;eapply reached_child;[exact(top_reached_reached R)|];destruct p;cbn [calls_here]in Here;try contradiction;destruct Here as[-> ->];
first[exact(called_run _ _ _ _ _ _ _ Entry)|exact(bound_run _ _ _ _ _ _ _ _ _ Entry)].
Qed.




(* General wrapper: every open site inside the process_message call is a reached frame_open call
   of the returning wrapper run, so the run's final clock is strictly below the site's. *)
End Qz1004.

Module Qz1005.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qz4b Qz63 Qz5 Qz1.
Import panLang.
Import Qz94 Qz49 Qz4a Qz2f9 Qz356 Qz72 Qz17.
Import Qz3.
Import Qz357 Qz3c Qz95 Qz105 Qz77.
Import Qz358 Qz359 Qz7e Qz38b Qz7a Qz30f Qz303 Qz78 Qz304 Qz1d9 Qzc Qz7b.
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
Import Qz3c3 Qz3c4 Qz3c5.
Import Qz3c6.
Import Qz3c7 ProtectedGlobal Qz3c8 Qz37e Qz2a5.
Import Qz3c9 Qz3cc Qz9a.
Import Qz3ce Qz3cd Qz3cf Qz3d0 Qz191 Qz342 Qz33c.
Import Qz3d1 Qz42a Qz42d Qz42e.
Import Qz42f Qz430 Qz3f7 Qz427.
Import Qz431 Qz436 Qz435 Qz400 Qz434 Qz432 Qz1d Qz43a Qz22 Qz437.
Import Qz316 Qz317 Qz318.
Import Qz43b Qz319 Qz31a.
Import Qz1a3 Qz43d Qz43e Qz440 Qz441 Qz346 Qz327 Qz323 Qz2f7 Qz2f9 Qz2f6 Qz2f5.
Import Qz442 Qz443 Qz447 Qz444 Qz31c Qz43c.
Import Qz19d Qz1c5 Qz1c6.
Import Qz611 Qz60f Qz5ef.
Import Qz62f Qz2b9 Qz2f4 Qz5f2 Qz347 Qz9d3 Qzfec Qz31f Qz3a5 Qz17 Qz2ff Qz5f.
Import Parameters.
Open Scope N_scope.
(* Arena pointers at the reached start_child call nodes of a run nested in the source run, from
   the paired source traversal, for states whose clock is at least the release level L. *)
Definition start_call(p:prog 64):bool:=match p with
|panLang.Call _ f _|DecCall _ _ f _ _=>bool_decide(f=strlit "start_child")|_=>false end.
Example start_call_tables:forallb(excluded_entry start_call arena_family)(functions guestAst)=true /\
forallb(excluded_entry start_call init_only)(functions guestAst)=true /\excludes_site start_call init_only first_initializer=true /\
start_call Qz1d.entry_call=false /\start_call(Seq first_initializer after_mem_init)=false.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem start_call_arenas {F}(start e:state 64 F) pc L p s args:
mapped start ->base_addr start=n2w sourceBase ->
unpaired_releases_from Qz1d.entry_call start L ->saved_pair_words Qz1d.entry_call start L ->
reached Qz1d.entry_call start pc e ->reached pc e p s ->calls_here p(strlit "start_child")args ->L<=clock s ->
exists hp fp sp,arena_pointers s hp fp sp /\ordered_arenas hp fp sp.
Proof.
intros M B U P Root Path Here Low.
destruct start_call_tables as(T1 & T2 & T3 & T4 & T5).
assert(Obs:start_call p=true).
{ destruct p;cbn [calls_here] in Here;try contradiction;destruct Here as[-> _];cbn [start_call];apply bool_decide_spec;reflexivity. }
exact(paired_source_arena start_call start s p L T1 T2 T4 T5 T3
ltac:(intro tag;destruct tag;vm_compute;reflexivity) ltac:(intros tag tail;destruct tag;reflexivity)
M B U P Obs(reached_trans _ _ _ _ _ _ Root Path)Low).
Qed.
End Qz1005.

Module Qz1006.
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
Import Qz6ba Qz975 Qz6ca Qz972 Qz973 Qz79b Qz123 Qzfd7 Qz29d Qz9dc Qz5dc Qz2f5 Qzfd8 Qzd0e Qzfda Qzfdb Qz977 Qz6c5 Qz159 Qz9de Qzd0f Qz5fa Qz2f4 Qz436 Qz46 Qz2b8 Qz46b Qz22 Qz31a Qz5db Qz5d9 Qz5da Qz31c Qz39b Qz320 Qz99a Qz97e Qz431 Qz442 Qz6c0 Qz2f0 Qz7 Qz3fa Qz3fc Qz400 Qz17 Qz655 Qz654 Qz5f7 Qz5ed Qz4b8 Qz4cb Qz5f8 Qz631 Qz3a4 Qz9e3 Qza4 Qzd13 Qz3a5 Qz5f9 Qz5dd Qzfdd Qz2ff Qz60f Qz5d6 Qz4c1 Qz19d Qz63b Qz31f Qz630 Qz7e Qz9b3 Qz632 Qz50 Qz51 Qz349 Qz5f2 Qz633 Qz659 Qz3ac Qz46c Qz46a Qz1a3 Qzd6c Qz638 Qz954 Qz1d Qz6b8 Qz5f3 Qz634 Qz5f5 Qz652 Qz162 Qzfed Qzfec Qzfee Qz1a2 Qz19e Qz2b7 Qz5d2 Qz4b Qz6a2 Qzd10 Qzaea Qzfd9 Qzfeb Qzfde.
Import Qz3 Qz5 Qz1 Qz49 Qz7f Qz63 Qze4 Qz8c Qz196 Qzd7 Qza8 Qz126 Qz131 Qzdb Qz90. Import Qzef4 Qzff1.
Open Scope N_scope. Local Opaque evaluate guest_table. Import Qz197. Import Qz48 Qz3e. Import Qz3c3 Qz2a5 Qz2b9 Qz17 Qz4ab Qz4ad Qz150 Qz2cb Qz2f5 Qz352 Qz51. Import Qz7e Qz19d Qz2b7 Qz93f Qz9b0. Import Qz1a3 Qz2b8 Qze5 Qz942 Qz943 Qzee4 Qzee5 Qzee6 Qzee7 Qz2b2 Qz2f4 Qzeea Qzeeb Qzeee Qzeef Qz2b4 Qzfa3 Qzd91 Qz2a8 Qza8 Qz93e ProtectedGlobal Qz337 Qz8c Qzfa4 Qz944 Qzfcd Qzfef Qzff5 Qz31f Qz43e Qz440 Qz2f6 Qz31a Qz444 Qzee9 Qz4ac Qz941 Qz940 Qz2ff Qzff6 LowCells Qzff7 Qzff8 Qzffb Qz5f Qzffc Qzee0 Qzdc8 Qz843 Qz6d1 Qz198 Qzffd Qzfec Qz3a5.
Import Qzffe.
Import Parameters.
Import Qzfff Qz4d6.

Import Qz1004 Qz1000 Qz1001 Qz1003 Qz1005 Qz2f5 Qz9d3.
Open Scope N_scope.
(* The start_child site readiness inside the process_message call, discharged:
   mapped by path_mapped, evm_empty kept (only evm_init and main can assign it), and
   scratchStart <= child_mem_mark from the arenas at the call (paired source traversal plus the
   call's clock slack in the returning wrapper run). Only the residual store obligations remain. *)
Definition empty_keep_allow(f:funname):bool:=negb(bool_decide(f=strlit "evm_init")) && negb(bool_decide(f=strlit "main")).
Example empty_kept:List.forallb(Qz2f5.entry_ok(strlit "evm_empty")empty_keep_allow)(functions guestAst)=true /\
Qz2f5.keeps_key(strlit "evm_empty")empty_keep_allow(function_body guestFn_process_message)=true.
Proof. vm_compute;split;reflexivity. Qed.
Definition process_residuals {F}(pc:prog 64)(e:state 64 F)(a:word 64):=marked_w pc e /\low_w pc e a.
Lemma wrapper_process_residual_core {F}(start en ret:state 64 F) out lower mw ptr p st args pc ls sh cell:
mapped start ->base_addr start=n2w sourceBase ->
unpaired_releases_from Qz1d.entry_call start(lower+1) ->saved_pair_words Qz1d.entry_call start(lower+1) ->
reached Qz1d.entry_call start message_wrapper en ->lower<=clock ret ->
evaluate(message_wrapper,en)=(Some(panSem.Return(ValWord out)),ret) ->
has_word en(strlit "msg")mw ->allocated_region en mw ->gas_cell en mw 24=panSem.Word ptr ->
entry_message_fields en mw ->top_reached message_wrapper en p st ->calls_here p(strlit "process_message")args ->
Qz7e.entry_call st(strlit "process_message")args pc ls sh ->
process_residuals pc(set_locals ls(dec_clock st))cell ->process_core_obligations pc(set_locals ls(dec_clock st))cell.
Proof.
intros M B Prior Saved Enter Time Run Msg Region Cell Fields R Here Entry (Rm & Rl).
pose proof(path_mapped _ _ _ _ M Enter)as Me.
split;[exact Rm|split;[exact Rl|]].
intros base oev ocont p' s args' pc' ls' sh' rec ev Path Here' Entry' Placed Order c v m La.
destruct(process_entry_ready en st mw ptr p args pc ls sh Me Msg Region Cell Fields R Here Entry)as(Pc & Ready & _).
destruct Ready as(Map & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Ew).
assert(Ce:code(set_locals ls(dec_clock st))=guest_table)by exact(proj1 Map).
pose proof(reached_trans _ _ _ _ _ _(wrapper_callee_reached en st p _ args pc ls sh R Here Entry)Path)as Rw.
split;[exact(path_mapped _ _ _ _ Map Path)|split].
- destruct Ew as(w & Gw);exists w.
destruct empty_kept as(Ek & Kp).
rewrite <-Pc in Kp.
pose proof(proj2(reached_keeps_key(strlit "evm_empty")empty_keep_allow Ek pc _ p' s Ce Kp Path))as G.
change(FLOOKUP(globals s)(strlit "evm_empty")=Some(ValWord w));rewrite G;exact Gw.
- pose proof(reached_calls_slack _ _ _ _ _ _ _ _ Run Rw Here')as Strict.
destruct(start_call_arenas start(set_locals ls(dec_clock st))pc(lower+1)p' s args' M B Prior Saved
(reached_trans _ _ _ _ _ _ Enter(wrapper_callee_reached en st p _ args pc ls sh R Here Entry))Path Here' ltac:(lia))
as(hp & fp & sp & (_ & Fp & _) & Ord).
destruct La as(_ & _ & _ & _ & _ & Fv & _);rewrite Fp in Fv;injection Fv as ->.
unfold ordered_arenas in Ord;lia.
Qed.
End Qz1006.

Module Qz1007.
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
Import Qz3 Qz5 Qz1 Qz49 Qz7f Qz63 Qze4 Qz8c Qz196 Qzd7 Qza8 Qz126 Qz131 Qzdb Qz90.
Open Scope N_scope.
Import Qz197.
Import Qz48 Qz3e.
Import Qz3c3 Qz2a5 Qz198 Qz2b9 Qz17 Qz4ab Qz4ad Qz150 Qz2cb Qz2f5 Qz352 Qz51.
Import Qz7e Qz19d Qz2b7 Qz93f Qz9b0 Qzee0.
Import Qz1a3 Qz2b8 Qze5 Qz940 Qz941 Qz942 Qz943 Qzee4 Qzee5 Qzee6 Qzee7 Qzee9 Qz4ac Qz6d1 Qz2b2 Qz440 Qz43e Qz31a Qz2f6 Qz444 Qz2f4 Qzeea Qzeeb Qzeee Qzeef Qz2b4 Qzfa3 Qz944 Qzef1 Qz474 Qzfcd Qz31f.
Import Parameters.
Import alignment.
Import LowCells Qz2b7 Qzef3 Qz5e4 Qz2f4.
Import list.
Import alist.
Import Qzef4.
Open Scope N_scope.
(* Layered families: stores outside W0 calls split into those outside W0 and W calls, and those
   inside a W call reached outside both. Summaries for the W calls then reduce the residual
   obligations relative to W0 u W to those relative to W0. *)
Section Layer.
Context {F:Type}(W0 W:funname->bool).








End Layer.
End Qz1007.

Module Qz1008.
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
Import Qz6ba Qz975 Qz6ca Qz972 Qz973 Qz79b Qz123 Qzfd7 Qz29d Qz9dc Qz5dc Qz2f5 Qzfd8 Qzd0e Qzfda Qzfdb Qz977 Qz6c5 Qz159 Qz9de Qzd0f Qz5fa Qz2f4 Qz436 Qz46 Qz2b8 Qz46b Qz22 Qz31a Qz5db Qz5d9 Qz5da Qz31c Qz39b Qz320 Qz99a Qz97e Qz431 Qz442 Qz6c0 Qz2f0 Qz7 Qz3fa Qz3fc Qz400 Qz17 Qz655 Qz654 Qz5f7 Qz5ed Qz4b8 Qz4cb Qz5f8 Qz631 Qz3a4 Qz9e3 Qza4 Qzd13 Qz3a5 Qz5f9 Qz5dd Qzfdd Qz2ff Qz60f Qz5d6 Qz4c1 Qz19d Qz63b Qz31f Qz630 Qz7e Qz9b3 Qz632 Qz50 Qz51 Qz349 Qz5f2 Qz633 Qz659 Qz3ac Qz46c Qz46a Qz1a3 Qzd6c Qz638 Qz954 Qz1d Qz6b8 Qz5f3 Qz634 Qz5f5 Qz652 Qz162 Qzfed Qzfec Qzfee Qz1a2 Qz19e Qz2b7 Qz5d2 Qz4b Qz6a2 Qzd10 Qzaea Qzfd9 Qzfeb Qzfde.
Import Qz3 Qz5 Qz1 Qz49 Qz7f Qz63 Qze4 Qz8c Qz196 Qzd7 Qza8 Qz126 Qz131 Qzdb Qz90. Open Scope N_scope. Local Opaque evaluate guest_table. Import Qz197. Import Qz48 Qz3e. Import Qz3c3 Qz2a5 Qz2b9 Qz17 Qz4ab Qz4ad Qz150 Qz2cb Qz2f5 Qz352 Qz51. Import Qz7e Qz19d Qz2b7 Qz93f Qz9b0. Import Qz1a3 Qz2b8 Qze5 Qz942 Qz943 Qzee4 Qzee5 Qzee6 Qzee7 Qz2b2 Qz2f4 Qzeea Qzeeb Qzeee Qzeef Qz2b4 Qzfa3 Qzd91 Qz2a8 Qza8 Qz93e ProtectedGlobal Qz337 Qz8c Qzfa4 Qz944 Qzfcd Qzfef Qzff5 Qz31f Qz43e Qz440 Qz2f6 Qz31a Qz444 Qzee9 Qz4ac Qz941 Qz940 Qz2ff Qzff6 LowCells Qzff7 Qzff8 Qzffb Qz5f Qzffc Qzee0 Qzdc8 Qz843 Qz6d1 Qz198 Qzffd Qzfec Qz3a5.
Import Qzffe.
Import Parameters.
Import Qzfff Qz4d6.

Import Qz1004 Qz1000 Qz1001 Qz1003 Qz1005 Qz2f5 Qz9d3.
Import Qz1006 Qzef4 Qzff2.
Import Qzff3 Qz1007 Qzff1.
Open Scope N_scope.
(* The writer family {memzero, msg_new_scratch}. *)
Definition w2(f:funname):bool:=memzero_w f || msg_scratch_w f.












(* process_residuals_w2 was replaced by process_residuals_w4 (option (b): the marked summaries take scratch_order at the call). *)
End Qz1008.

Module Qz1009.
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

Import Qz5e4 Qz5e5.
Open Scope N_scope.
Local Opaque evaluate guest_table.
(* memcpy with the destination range on either side of the protected word. *)
Theorem separate_copy_block {F} d p:copy_block d p ->forall(s:state 64 F) dst x size addr,
has_word s(strlit "dst")dst ->has_word s(strlit "i")(n2w x) ->x+d<=size ->
w2n dst+size<=dimword 64 -> (w2n addr+8<=w2n dst \/w2n dst+size<=w2n addr) ->all_writes_safe addr p s.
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
Definition sep_write_prefix {F} dst size addr p := @copy_prefix F dst size p /\
forall s:state 64 F,copy_cursor s dst size ->all_writes_safe addr p s.
Lemma sep_copy_loop {F} dst size addr full d p:
copy_block d p ->store_body p=true ->counter_effect(strlit "i")p=Some d ->
counter_effect(strlit "dst")p=Some 0 ->counter_effect(strlit "n")p=Some 0 ->
0<d ->(full=false ->d=1) ->size+d<dimword 64 ->w2n dst+size<=dimword 64 ->(w2n addr+8<=w2n dst \/w2n dst+size<=w2n addr) ->
@sep_write_prefix F dst size addr (While(chunk_guard(strlit "i")(strlit "n")d full)p).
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
- eapply(separate_copy_block d _ Shape (dec_clock s) dst x size addr D (proj1 Cur));try eassumption;eapply Go;eassumption.
- match goal with B:evaluate(p,dec_clock s)=(?r,?mid),A:?r=None \/ ?r=Some Continue |- _=>
assert(Done:evaluate(p,dec_clock s)=(None,mid)) by(destruct A as[->| ->];[exact B|pose proof(stores_finish p (dec_clock s) Ordinary) as Bad;rewrite B in Bad;contradiction]) end.
assert(Next:x+d<=size) by(eapply Go;eassumption).
destruct Cur as(I & Narg).
pose proof(counter_effect_sound _ _ _ Step (dec_clock s) _ I) as NI;rewrite Done in NI;cbn [effect_post] in NI;rewrite word_add_n2w in NI.
pose proof(counter_effect_sound _ _ _ Out (dec_clock s) _ D) as ND;rewrite Done in ND;cbn [effect_post] in ND;rewrite(proj1 WORD_ADD_0) in ND.
pose proof(counter_effect_sound _ _ _ Len (dec_clock s) _ Narg) as NN;rewrite Done in NN;cbn [effect_post] in NN;rewrite(proj1 WORD_ADD_0) in NN.
exact(IH(size-(x+d)) ltac:(lia) (x+d) eq_refl u Next (conj NI NN) ND _ _ More).
Qed.
Lemma sep_write_seq {F} dst size addr p q:@sep_write_prefix F dst size addr p -> @sep_write_prefix F dst size addr q ->
@sep_write_prefix F dst size addr(Seq p q).
Proof.
intros(P & L)(Q & R);split;[exact(copy_prefix_seq _ _ _ _ P Q)|].
intros s Cur;apply safe_write_seq;[exact(L s Cur)|intros u E;exact(R u(proj1(proj2 P s u Cur E)))].
Qed.
Lemma sep_write_if {F} dst size addr g p:@sep_write_prefix F dst size addr p -> @sep_write_prefix F dst size addr(If g p Skip).
Proof.
intros(P & S);split;[exact(copy_prefix_if _ _ _ _ P)|].
intros s Cur;apply safe_write_if;[exact(S s Cur)|apply safe_simple_write;[exact Logic.I|intros q t E;inversion E]].
Qed.
Lemma sep_write_tail {F} dst size addr p q:@sep_write_prefix F dst size addr p ->
(forall s:state 64 F,copy_cursor s dst size ->all_writes_safe addr q s) ->
forall s:state 64 F,copy_cursor s dst size ->all_writes_safe addr(Seq p q)s.
Proof. intros(P & L) R s Cur;apply safe_write_seq;[exact(L s Cur)|intros u E;exact(R u(proj1(proj2 P s u Cur E)))]. Qed.
Theorem memcpy_separate_range {F}(s:state 64 F) dst size addr:
has_word s(strlit "dst")dst ->has_word s(strlit "n")(n2w size) ->size+32<dimword 64 ->
w2n dst+size<=dimword 64 ->(w2n addr+8<=w2n dst \/w2n dst+size<=w2n addr) ->table_writes_separate(function_body guestFn_memcpy)s addr.
Proof.
intros D Nw Fits Room Beyond.
apply writes_safe_separate;intros q t At;destruct(reach_first _ _ _ _ At) as [(<- & <-)|(p & u & Edge & More)];[exact Logic.I|].
lazymatch type of Edge with child_run ?body _ _ _=>change body with (scan_program (strlit "i")(strlit "n") memcpy_parts) in Edge end.
unfold scan_program in Edge;inversion Edge;subst.
match goal with H:eval s (Const _)=Some _ |- _=>injection H as <- end.
set(en:=set_var(strlit "i")(ValWord(n2w 0))s) in *.
assert(C:copy_cursor en dst size) by(exists 0;split;[lia|];unfold cursor,en,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto).
lazymatch type of More with reached ?cmd en _ _=>enough(Safe:forall st:state 64 F,copy_cursor st dst size ->all_writes_safe addr cmd st) by exact(Safe en C q t More) end.
apply(sep_write_tail dst size addr).
2:{ apply sep_write_tail;[|apply sep_write_tail;[|intros st _;apply safe_simple_write;[exact Logic.I|intros q0 t0 E;inversion E]]].
all:first [apply(sep_copy_loop dst size addr true 8)|apply(sep_copy_loop dst size addr false 1)];
[cbv beta iota zeta delta [byte_block word_block wide_block last_byte memcpy_parts recover_scan guestFn_memcpy body];check_copy_block|reflexivity|reflexivity|reflexivity|reflexivity|lia|discriminate || reflexivity|lia|exact Room|exact Beyond]. }
apply sep_write_if,sep_write_seq.
all:first [apply(sep_copy_loop dst size addr true 32)|apply(sep_copy_loop dst size addr true 8)];
[cbv beta iota zeta delta [byte_block word_block wide_block last_byte memcpy_parts recover_scan guestFn_memcpy body];check_copy_block|reflexivity|reflexivity|reflexivity|reflexivity|lia|discriminate|lia|exact Room|exact Beyond].
Qed.
End Qz1009.

Module Qz100a.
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
Import Qz6ba Qz975 Qz6ca Qz972 Qz973 Qz79b Qz123 Qzfd7 Qz29d Qz9dc Qz5dc Qz2f5 Qzfd8 Qzd0e Qzfda Qzfdb Qz977 Qz6c5 Qz159 Qz9de Qzd0f Qz5fa Qz2f4 Qz436 Qz46 Qz2b8 Qz46b Qz22 Qz31a Qz5db Qz5d9 Qz5da Qz31c Qz39b Qz320 Qz99a Qz97e Qz431 Qz442 Qz6c0 Qz2f0 Qz7 Qz3fa Qz3fc Qz400 Qz17 Qz655 Qz654 Qz5f7 Qz5ed Qz4b8 Qz4cb Qz5f8 Qz631 Qz3a4 Qz9e3 Qza4 Qzd13 Qz3a5 Qz5f9 Qz5dd Qzfdd Qz2ff Qz60f Qz5d6 Qz4c1 Qz19d Qz63b Qz31f Qz630 Qz7e Qz9b3 Qz632 Qz50 Qz51 Qz349 Qz5f2 Qz633 Qz659 Qz3ac Qz46c Qz46a Qz1a3 Qzd6c Qz638 Qz954 Qz1d Qz6b8 Qz5f3 Qz634 Qz5f5 Qz652 Qz162 Qzfed Qzfec Qzfee Qz1a2 Qz19e Qz2b7 Qz5d2 Qz4b Qz6a2 Qzd10 Qzaea Qzfd9 Qzfeb Qzfde.
Import Qz3 Qz5 Qz1 Qz49 Qz7f Qz63 Qze4 Qz8c Qz196 Qzd7 Qza8 Qz126 Qz131 Qzdb Qz90. Open Scope N_scope. Local Opaque evaluate guest_table. Import Qz197. Import Qz48 Qz3e. Import Qz3c3 Qz2a5 Qz2b9 Qz17 Qz4ab Qz4ad Qz150 Qz2cb Qz2f5 Qz352 Qz51. Import Qz7e Qz19d Qz2b7 Qz93f Qz9b0. Import Qz1a3 Qz2b8 Qze5 Qz942 Qz943 Qzee4 Qzee5 Qzee6 Qzee7 Qz2b2 Qz2f4 Qzeea Qzeeb Qzeee Qzeef Qz2b4 Qzfa3 Qzd91 Qz2a8 Qza8 Qz93e ProtectedGlobal Qz337 Qz8c Qzfa4 Qz944 Qzfcd Qzfef Qzff5 Qz31f Qz43e Qz440 Qz2f6 Qz31a Qz444 Qzee9 Qz4ac Qz941 Qz940 Qz2ff Qzff6 LowCells Qzff7 Qzff8 Qzffb Qz5f Qzffc Qzee0 Qzdc8 Qz843 Qz6d1 Qz198 Qzffd Qzfec Qz3a5.
Import Qzffe.
Import Parameters.
Import Qzfff Qz4d6.

Import Qz1004 Qz1000 Qz1001 Qz1003 Qz1005 Qz2f5 Qz9d3.
Import Qz1006 Qzef4 Qzff2.
Import Qzff3 Qz1007 Qzff1.
Import Qz1008 Qz1009 Qzff0 Qz196.
Import list.
Import alist.
Open Scope N_scope.
(* The memcpy family member and the family {memzero, msg_new_scratch, memcpy}. *)
Definition memcpy_w(f:funname):bool:=bool_decide(f=strlit "memcpy").
Lemma memcpy_table:FLOOKUP guest_table(strlit "memcpy")=Some([(strlit "dst",One);(strlit "src",One);(strlit "n",One)],(function_body guestFn_memcpy,One)).
Proof. vm_compute;reflexivity. Qed.
Definition memcpy_avoids {F}(s:state 64 F)(args:list(exp 64))(a:word 64):=forall d src n,
extra.OPT_MMAP(eval s)args=Some[ValWord d;ValWord src;ValWord n] ->
w2n n+32<dimword 64 /\w2n d+w2n n<=dimword 64 /\(w2n a+8<=w2n d \/w2n d+w2n n<=w2n a).
Lemma memcpy_summary {F}(s:state 64 F) args q ls rt a:code s=guest_table ->entry_call s(strlit "memcpy")args q ls rt ->
memcpy_avoids s args a ->table_writes_separate q(set_locals ls(dec_clock s))a.
Proof.
intros C(vs & A & L & _)Ok.
unfold lookup_code in L;rewrite C,memcpy_table in L.
destruct(_ && _)%bool eqn:B in L;[|discriminate L];injection L as <- <- _.
apply Bool.andb_true_iff in B as(_ & B);apply bool_decide_spec in B;cbn [List.map] in B.
destruct(rel_cons _ _ _ _ B)as(y0 & r0 & -> & S0 & B0);destruct(rel_cons _ _ _ _ B0)as(y1 & r1 & -> & S1 & B1).
destruct(rel_cons _ _ _ _ B1)as(y2 & r2 & -> & S2 & B2);rewrite(rel_nil _ _ B2)in A.
cbn [snd] in S0,S1,S2;destruct(shaped_one y0(eq_sym S0))as(d & ->);destruct(shaped_one y1(eq_sym S1))as(sr & ->);
destruct(shaped_one y2(eq_sym S2))as(n & ->).
destruct(Ok d sr n A)as(Fit & Room & Sep).
apply(memcpy_separate_range _ d(w2n n)a);[| |exact Fit|exact Room|exact Sep];
unfold has_word;cbn [set_locals locals ZIP List.map];rewrite FLOOKUP_FUPDATE_LIST;cbn;[reflexivity|rewrite n2w_w2n;reflexivity].
Qed.
Definition w3(f:funname):bool:=w2 f || memcpy_w f.












(* process_residuals_w3 was replaced by process_residuals_w4 (option (b): the marked summaries take scratch_order at the call). *)
End Qz100a.

Module Qz100b.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz3 Qz5 Qz1 Qz2bf Qz2a5 Qz2b8 Qz90 Qz9df Qzd89 Qz39b Qze5 Qz46 Qzdb Qzd8a Qzd8d Qz251 Qz2a3 Qz1bf Qz1c5 Qz7e Qz50.
Open Scope N_scope.
Import Parameters.
Import Qzd6b Qzd77 Qzde9 Qz17 ProtectedGlobal Qz2b7 Qz162 Qz4b Qz1a3.
Import Qze5f Qz2d9.
Import Qz7f Qzed3 Qz4f4 Qz4eb Qzdb Qz46.
Import Qzed4 Qzed6 Qzdff Qz1a2 Qz461 Qz31f Qzdf8 Qzdfe Qz2ff Qz106 Qze2 Qz19d.
Import Qzed7 Qz2df Qz2b2 Qz1bf Qzed2 Qz10 Qzc Qz45f Qz51.
Import Qzede Qzedb.
Import Qz464 Qzfc4 Qz4f8 Qz1a8 Qz4fa Qzedf Qzdef Qz2bf Qz2b8 Qz2a5 Qzedd Qzed8 Qzf21 Qz4ac Qz64 Qz152 Qz2e4 Qzfd0 RunInvCont Qzfc9 Qzfbb Qzfba Qzfa6 Qzfac Qzf95 Qzfb9 Qzf9e.
Import Qzfcc SiteEm Qzfd1 Qzfd2 Qzfce Qz441 Qz440 Qz444 Qzee9 Qz2f4 Qz942 Qzfd3 PlacedSites Qzef5 Qz943 HandlerFam3 Qzef4 Qzfd4 Qzfb8 Qz2f5 Qzfc5 CoreSites2 Qzfa0 Qzfc0 Qzee1 Qzee5 Qzee4 Qz941 CoreSites3 Qz100a Qz1a4 Qza4 Qz1be Qzfc6 Qzfc7 Qz944 Qz45b.
Import alignment.
Import lemmas.
Import list.
Import alist.
Local Opaque guest_table guestAst evaluate dispatcher.
(* Reusable heap-writer rule in run-level form (a helper keeping the protected globals keeps pcore
   when its run keeps the protected cells), and the actual footprints of memcpy, st_be32 and st_be64
   under a destination-below-cur_cont site premise (as W4's bulk_below). *)


Lemma hcell_above(ev rec a:word 64):frame_record ev ->w2n rec+104<=w2n ev ->hcell ev a ->w2n rec+8<=w2n a.
Proof.
intros Fr B Ha;destruct(hcell_offsets ev a Ha)as(j & -> & J);pose proof(off_le ev Fr j ltac:(lia))as L.
destruct(frame_record_room ev Fr)as(Hi & _);change scratchEnd with 2965299200 in Hi.
rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.


Lemma two_word_entry {F}(x:state 64 F) f args p ls rt b(pv v:panSem.v 64):code x=guest_table ->
FLOOKUP guest_table f=Some([(strlit "p",One);(strlit "v",One)],(b,One)) ->entry_call x f args p ls rt ->
extra.OPT_MMAP(eval x)args=Some[pv;v] ->p=b /\FLOOKUP ls(strlit "p")=Some pv.
Proof.
intros C D(vs & A' & L & _)A;rewrite A in A';injection A' as <-.
unfold lookup_code in L;rewrite C,D in L;destruct(_ && _)%bool in L;[injection L as <- <- _|discriminate L].
split;[reflexivity|cbn[ZIP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity].
Qed.






(* The handler-step site theorem with the run-level heap rule. *)
Section CoreSites5.
Context {F:Type}(root:prog 64)(start:state 64 F)(ev rec:word 64).
Hypothesis M:mapped start.
Hypothesis Dr:decls_good size_good root=true.
Hypothesis Dd:decls_good dest_good root=true.
Hypothesis Gs:good_locals size_good start.
Hypothesis Gd:good_locals dest_good start.
Hypothesis Es:empty_shaped start.
Hypothesis Fr:frame_record ev.
Hypothesis RawRes:forall de dv(s:state 64 F) dst v,reached root start(panLang.Store de dv)s ->ev_offset de=None ->pcore ev rec s ->
eval s de=Some(ValWord dst) ->eval s dv=Some v ->forall a,hcell ev a ->misses_words a dst(flatten v).
Hypothesis ByteRes:forall de dv(s:state 64 F) dst,reached root start(StoreByte de dv)s ->pcore ev rec s ->
eval s de=Some(ValWord dst) ->forall a,hcell ev a ->a<>byte_align dst.
Hypothesis Brec:w2n rec+104<=w2n ev.
Hypothesis X:excludes_site expansion_mark em_allow root=true.
Hypothesis SO:forall site f args(x:state 64 F),bnd4 f=true ->calls_here site f args ->reached root start site x ->scratch_order(w2n rec)(globals x).
Hypothesis HeapKeep:forall site f args(x:state 64 F) p ls rt o z,hk4 f=true ->calls_here site f args ->reached root start site x ->
pcore ev rec x ->entry_call x f args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(o,z) ->finish_or_error o ->
forall a,hcell ev a ->memory z a=memory x a.




End CoreSites5.
End Qz100b.

Module Qz100c.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz3 Qz5 Qz1 Qz2bf Qz2a5 Qz2b8 Qz90 Qz9df Qzd89 Qz39b Qze5 Qz46 Qzdb Qzd8a Qzd8d Qz251 Qz2a3 Qz1bf Qz1c5 Qz7e Qz50.
Open Scope N_scope.
Import Parameters.
Import Qzd6b Qzd77 Qzde9 Qz17 ProtectedGlobal Qz2b7 Qz162 Qz1a3.
Import Qze5f Qz2d9.
Import Qz7f Qzed3 Qz4f4 Qz4eb Qzdb Qz46.
Import Qzed4 Qzed6 Qzdff Qz1a2 Qz461 Qz31f Qzdf8 Qzdfe Qz2ff Qz106 Qze2 Qz19d.
Import Qzed7 Qz2df Qz2b2 Qz1bf Qzed2 Qz10 Qzc Qz45f Qz51.
Import Qzede Qzedb.
Import Qz464 Qzfc4 Qz4f8 Qz1a8 Qz4fa Qzedf Qzdef Qz2bf Qz2b8 Qz2a5 Qzedd Qzed8 Qzf21 Qz4ac Qz64 Qz152 Qz2e4 Qzfd0 RunInvCont Qzfc9 Qzfbb Qzfba Qzfa6 Qzfac Qzf95 Qzfb9 Qzf9e.
Import Qzfcc SiteEm Qzfd1 Qzfd2 Qzfce Qz441 Qz440 Qz444 Qzee9 Qz2f4 Qz942 Qzfd3 PlacedSites Qzef5 Qz943 HandlerFam3 Qzef4 Qzfd4 Qzfb8 Qz2f5 Qzfc5 CoreSites2 Qzfa0 Qzfc0 Qzee1 Qzee5 Qzee4 Qz941 CoreSites3 Qz100a Qz1a4 Qza4 Qz1be Qzfc6 Qzfc7 Qz944 Qz45b Qz100b Qz4b Qz5f Qz63 Qz2f9.
Import alignment.
Import lemmas.
Import list.
Import alist.
Local Opaque guest_table guestAst evaluate dispatcher.
(* Destination bounds for the heap-helper footprints. An alloc result of size n ends at or below
   scratchStart (alloc's own limit check) when heap_ptr <= scratchStart at the call; an EVM-memory
   window [mem+off, mem+off+n) with off+n <= len ends at or below frame_mem_ptr. Both lie at or below
   cur_cont under the scratch order, which is the site premise of memcpy_hkeep/st_be*_hkeep. *)
Theorem alloc_dest {F}(x z:state 64 F) args b ls rt(nv:word 64) v:code x=guest_table ->
entry_call x(strlit "alloc")args b ls rt ->extra.OPT_MMAP(eval x)args=Some[ValWord nv] ->
(exists hp,FLOOKUP(globals x)(strlit "heap_ptr")=Some(ValWord hp) /\w2n hp<=scratchStart) ->
evaluate(b,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->exists p,v=ValWord p /\w2n p+w2n nv<=scratchStart.
Proof.
intros C(vs & A' & L & _)A(hp & Hp & Hle)E;rewrite A in A';injection A' as <-.
rewrite C in L;destruct(unary_entry_value _ _ _ _ _ _ _ _ alloc_lookup_fields L)as(m & Eq & Arg & ->).
injection Eq as <-.
assert(Ce:code(set_locals ls(dec_clock x))=guest_table)by exact C.
destruct(heap_alloc_return(set_locals ls(dec_clock x))z nv v Ce Arg E)as(p & Hp' & Room & Upper & -> & _ & _).
change(FLOOKUP(globals x)(strlit "heap_ptr")=Some(ValWord p))in Hp';rewrite Hp in Hp';injection Hp' as <-.
exists hp;split;[reflexivity|].
change(w2n heap_limit)with 2952790016 in *;change scratchStart with 2952790016 in *;specialize(Room Hle);lia.
Qed.




(* The composed site facts: memcpy into an alloc block of the same size, and memcpy into the EVM window. *)
End Qz100c.

Module Qz100d.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz3 Qz5 Qz1 Qz2bf Qz2a5 Qz2b8 Qz90 Qz9df Qzd89 Qz39b Qze5 Qz46 Qzdb Qzd8a Qzd8d Qz251 Qz2a3 Qz1bf Qz1c5 Qz7e Qz50.
Open Scope N_scope.
Import Parameters.
Import Qzd6b Qzd77 Qzde9 Qz17 ProtectedGlobal Qz2b7 Qz162 Qz1a3.
Import Qze5f Qz2d9.
Import Qz7f Qzed3 Qz4f4 Qz4eb Qzdb Qz46.
Import Qzed4 Qzed6 Qzdff Qz1a2 Qz461 Qz31f Qzdf8 Qzdfe Qz2ff Qz106 Qze2 Qz19d.
Import Qzed7 Qz2df Qz2b2 Qz1bf Qzed2 Qz10 Qzc Qz45f Qz51.
Import Qzede Qzedb.
Import Qz464 Qzfc4 Qz4f8 Qz1a8 Qz4fa Qzedf Qzdef Qz2bf Qz2b8 Qz2a5 Qzedd Qzed8 Qzf21 Qz4ac Qz64 Qz152 Qz2e4 Qzfd0 RunInvCont Qzfc9 Qzfbb Qzfba Qzfa6 Qzfac Qzf95 Qzfb9 Qzf9e.
Import Qzfcc SiteEm Qzfd1 Qzfd2 Qzfce Qz441 Qz440 Qz444 Qzee9 Qz2f4 Qz942 Qzfd3 PlacedSites Qzef5 Qz943 HandlerFam3 Qzef4 Qzfd4 Qzfb8 Qz2f5 Qzfc5 CoreSites2 Qzfa0 Qzfc0 Qzee1 Qzee5 Qzee4 Qz941 CoreSites3 Qz1a4 Qza4 Qz1be Qzfc6 Qzfc7 Qz944 Qz45b Qz100b Qz4b Qz5f Qz63 Qz2f9 Qz100c Qz93e Qz4bf Qz100a.
Import alignment.
Import lemmas.
Import list.
Import alist.
Local Opaque guest_table guestAst evaluate dispatcher.
(* Intra-procedural reach: child steps that stay in the current activation (no callee entry). *)
Inductive lchild {F}:prog 64 ->state 64 F ->prog 64 ->state 64 F ->Prop:=
| l_dec x sh e p s val:eval s e=Some val ->sh=shape_of val ->lchild(Dec x sh e p)s p(set_var x val s)
| l_seql p q s:lchild(Seq p q)s p s
| l_seqr p q s u:evaluate(p,s)=(None,u) ->lchild(Seq p q)s q u
| l_branch g p q s w:eval s g=Some(ValWord w) ->lchild(If g p q)s(if negb(bool_decide(w=n2w 0))then p else q)s
| l_wbody g p s w:eval s g=Some(ValWord w) ->w<>n2w 0 ->clock s<>0 ->lchild(While g p)s p(dec_clock s)
| l_wnext g p s w r u:eval s g=Some(ValWord w) ->w<>n2w 0 ->clock s<>0 ->evaluate(p,dec_clock s)=(r,u) ->(r=None \/r=Some Continue) ->
lchild(While g p)s(While g p)u
| l_handler dst tag key h f args s body ls rt exn u sh:entry_call s f args body ls rt ->
evaluate(body,set_locals ls(dec_clock s))=(Some(Exception tag exn),u) ->FLOOKUP(eshapes s)tag=Some sh ->shape_of exn=sh ->
is_valid_value s Local key exn=true ->lchild(panLang.Call(Some(dst,Some(tag,(key,h))))f args)s h(set_var key exn(set_locals(locals s)u))
| l_cont key sh f args q s body ls rt val u:entry_call s f args body ls rt ->
evaluate(body,set_locals ls(dec_clock s))=(Some(panSem.Return val),u) ->shape_of val=sh ->shape_of val=rt ->
lchild(DecCall key sh f args q)s q(set_var key val(set_locals(locals s)u)).
Lemma lchild_child {F} p(s:state 64 F) q u:lchild p s q u ->child_run p s q u.
Proof. destruct 1;econstructor;eassumption. Qed.
Lemma child_cases {F} p(s:state 64 F) q u:child_run p s q u ->
lchild p s q u \/exists f args ls rt,calls_here p f args /\entry_call s f args q ls rt /\u=set_locals ls(dec_clock s).
Proof.
destruct 1;try(left;econstructor;eassumption).
- right;exists f,args,ls,rt;split;[split;reflexivity|split;[exact H|reflexivity]].
- right;exists f,args,ls,rt;split;[split;reflexivity|split;[exact H|reflexivity]].
Qed.
Inductive lreach {F}(root:prog 64)(start:state 64 F):prog 64 ->state 64 F ->Prop:=
| lr0:lreach root start root start
| lrs p s q u:lreach root start p s ->lchild p s q u ->lreach root start q u.
Lemma lreach_reached {F} root(start:state 64 F) q u:lreach root start q u ->reached root start q u.
Proof. induction 1 as[|p s q u R IH L];[apply reached_root|exact(reached_child _ _ _ _ _ _ IH(lchild_child _ _ _ _ L))]. Qed.
(* Every reached node lies in the root activation or in the activation of some reached call. *)
Theorem activation_split {F} root(start:state 64 F) q u:reached root start q u ->
lreach root start q u \/exists p s f args b ls rt,reached root start p s /\calls_here p f args /\entry_call s f args b ls rt /\
lreach b(set_locals ls(dec_clock s))q u.
Proof.
induction 1 as[|p s q u R IH Edge].
- left;apply lr0.
- destruct(child_cases p s q u Edge)as[L|(f & args & ls & rt & Here & En & ->)].
+ destruct IH as[A|(p0 & s0 & f & args & b & ls & rt & R0 & H0 & E0 & A)];[left;exact(lrs _ _ _ _ _ _ A L)|].
right;exists p0,s0,f,args,b,ls,rt;repeat split;try assumption;exact(lrs _ _ _ _ _ _ A L).
+ right;exists p,s,f,args,q,ls,rt;repeat split;try assumption;apply lr0.
Qed.
Lemma lreach_code {F} root(start:state 64 F) q u:code start=guest_table ->lreach root start q u ->code u=guest_table.
Proof. intros C R;exact(path_code _ _ C _ _(lreach_reached _ _ _ _ R)). Qed.
(* The alloc tracker: env pairs (x,n) such that local x holds an alloc block of the size held in n. *)


Definition kl(pr:varname->bool)(env:list(varname*varname)):=filter(fun e=>pr(fst e)&&pr(snd e))env.
Definition neqv(y:varname)(k:varname):bool:=negb(bool_decide(k=y)).
Definition pmem(x n:varname)(env:list(varname*varname)):bool:=existsb(fun e=>bool_decide(fst e=x)&&bool_decide(snd e=n))env.
Definition ab_site(env:list(varname*varname))(f:funname)(args:list(exp 64)):bool:=
if bool_decide(f=strlit "memcpy") then match args with [Var Local x;_;Var Local n]=>pmem x n env |_=>true end else true.
Definition envdc(y:varname)(f:funname)(args:list(exp 64))(env:list(varname*varname)):=
let e':=kl(neqv y)env in if bool_decide(f=strlit "alloc") then match args with [Var Local n]=>if bool_decide(n=y) then e' else(y,n)::e' |_=>e' end else e'.
Fixpoint ab(env:list(varname*varname))(p:prog 64):bool:=match p with
| Seq a b=>ab env a && ab(kl(fun k=>keeps_local k a)env)b
| If _ a b=>ab env a && ab env b
| While _ b=>ab(kl(fun k=>keeps_local k b)env)b
| Dec y _ _ b=>ab(kl(neqv y)env)b
| DecCall y _ f args b=>ab_site env f args && ab(envdc y f args env)b
| panLang.Call o f args=>ab_site env f args && match o with Some(_,Some(_,(key,h)))=>ab(kl(neqv key)env)h |_=>true end
| _=>true end.








Section Tracker.
Context {F:Type}(b:prog 64)(e:state 64 F).
Hypothesis C:code e=guest_table.
Hypothesis HA:forall y sh args tl(s:state 64 F),lreach b e(DecCall y sh(strlit "alloc")args tl)s ->
exists hp,FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) /\w2n hp<=scratchStart.
Lemma neqv_true y k:neqv y k=true ->y<>k.
Proof. unfold neqv;intros H E;subst;rewrite(proj2(bool_decide_spec _)eq_refl)in H;discriminate H. Qed.








End Tracker.
End Qz100d.

Module Qz100e.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz3 Qz5 Qz1 Qz2bf Qz2a5 Qz2b8 Qz90 Qz9df Qzd89 Qz39b Qze5 Qz46 Qzdb Qzd8a Qzd8d Qz251 Qz2a3 Qz1bf Qz1c5 Qz7e Qz50.
Open Scope N_scope.
Import Parameters.
Import Qzd6b Qzd77 Qzde9 Qz17 ProtectedGlobal Qz2b7 Qz162 Qz1a3.
Import Qze5f Qz2d9.
Import Qzed3 Qz4f4 Qz4eb Qzdb Qz46.
Import Qzed4 Qzed6 Qzdff Qz461 Qz31f Qzdf8 Qzdfe Qz2ff Qz19d.
Import Qzed7 Qz2df Qz2b2 Qz1bf Qzed2 Qz10 Qzc Qz45f.
Import Qzede Qzedb.
Import Qzfc4 Qz4f8 Qz4fa Qzedf Qzdef Qz2bf Qz2b8 Qz2a5 Qzedd Qzed8 Qzf21 Qz4ac Qzfd0 RunInvCont Qzfc9 Qzfac Qzf95 Qzf9e.
Import Qzfcc SiteEm Qzfd1 Qzfd2 Qzfce Qz441 Qz440 Qz444 Qzee9 Qz2f4 Qz942 Qzfd3 PlacedSites Qzef5 Qz943 HandlerFam3 Qzef4 Qzfd4 Qz2f5 Qzfc5 CoreSites2 Qzfa0 Qzfc0 Qzee1 Qzee5 Qzee4 CoreSites3 Qz1a4 Qza4 Qz1be Qzfc6 Qzfc7 Qz944 Qz45b Qz100b Qz4b Qz5f Qz63 Qz2f9 Qz100c Qz93e Qz4bf Qz100a Qz100d Qzfb2 Qzfb1 Qz11f Qzfa8 Qz7f Qz1a6 Qz1a8 Qz106 Qz464 Qzfba Qzfbb Qzfb8 Qzfb9 Qz1a2 Qz51 Qzf9c Qze4 Qze2 Qzf9b Qzfa6 Qz152 Qz2e4 Qz941 Qz64.
Import alignment.
Import lemmas.
Import list.
Import alist.
Local Opaque guest_table guestAst evaluate dispatcher.
(* First-step decompositions of the intra-procedural reach. *)
Lemma lreach_first {F} p(s:state 64 F) q u:lreach p s q u ->(q=p /\u=s) \/exists r w,lchild p s r w /\lreach r w q u.
Proof.
induction 1 as[|p0 s0 q u R IH L];[left;auto|].
destruct IH as[(-> & ->)|(r & w & L0 & R0)];right;[exists q,u;split;[exact L|apply lr0]|exists r,w;split;[exact L0|exact(lrs _ _ _ _ _ _ R0 L)]].
Qed.
Lemma lreach_deccall {F} k sh f args tl(s:state 64 F) q u:lreach(DecCall k sh f args tl)s q u ->
(q=DecCall k sh f args tl /\u=s) \/exists body ls rt val z,entry_call s f args body ls rt /\
evaluate(body,set_locals ls(dec_clock s))=(Some(panSem.Return val),z) /\shape_of val=sh /\lreach tl(set_var k val(set_locals(locals s)z))q u.
Proof.
intro R;destruct(lreach_first _ _ _ _ R)as[E|(r & w & L & R')];[left;exact E|right].
inversion L;subst;do 5 eexists;split;[eassumption|split;[eassumption|split;[reflexivity|eassumption]]].
Qed.
Lemma lreach_seq {F} a b(s:state 64 F) q u:lreach(Seq a b)s q u ->
(q=Seq a b /\u=s) \/lreach a s q u \/exists w,evaluate(a,s)=(None,w) /\lreach b w q u.
Proof.
intro R;destruct(lreach_first _ _ _ _ R)as[E|(r & w & L & R')];[left;exact E|right].
inversion L;subst;[left;exact R'|right;exists w;split;assumption].
Qed.
Lemma lreach_if {F} g a b(s:state 64 F) q u:lreach(If g a b)s q u ->
(q=If g a b /\u=s) \/exists w,eval s g=Some(ValWord w) /\lreach(if negb(bool_decide(w=n2w 0))then a else b)s q u.
Proof.
intro R;destruct(lreach_first _ _ _ _ R)as[E|(r & w & L & R')];[left;exact E|right].
inversion L;subst;exists w0;split;assumption.
Qed.
Lemma lreach_plain {F} o f args(s:state 64 F) q u:lreach(panLang.Call(Some(o,None))f args)s q u ->q=panLang.Call(Some(o,None))f args.
Proof. intro R;destruct(lreach_first _ _ _ _ R)as[(E & _)|(r & w & L & _)];[exact E|inversion L]. Qed.
Lemma lreach_plain2 {F} o f args(s:state 64 F) q u:lreach(panLang.Call(Some(o,None))f args)s q u ->q=panLang.Call(Some(o,None))f args /\u=s.
Proof. intro R;destruct(lreach_first _ _ _ _ R)as[E|(r & w & L & _)];[exact E|inversion L]. Qed.
Lemma lreach_leaf {F} p(s:state 64 F) q u:(forall r w,~lchild p s r w) ->lreach p s q u ->q=p.
Proof. intros N R;destruct(lreach_first _ _ _ _ R)as[(E & _)|(r & w & L & _)];[exact E|destruct(N r w L)]. Qed.
(* State-keeping callees. *)
Lemma reader_keep {F}(s z:state 64 F) f args body ls rt r:arithmetic_reader 5 f=true ->code s=guest_table ->
entry_call s f args body ls rt ->evaluate(body,set_locals ls(dec_clock s))=(r,z) ->memory z=memory s /\globals z=globals s.
Proof.
intros Rd C(vs & _ & L & _)E;rewrite C in L.
pose proof(arithmetic_reader_sound 5 f Rd vs body ls rt L(set_locals ls(dec_clock s))z r C E)as MG.
exact(conj(f_equal fst MG)(f_equal snd MG)).
Qed.
Lemma pop_keep {F}(s z:state 64 F)(ev sp:word 64) body ls rt v:mapped s ->frame_record ev ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->
gas_cell s ev 16=panSem.Word sp ->entry_call s(strlit "stack_pop")[]body ls rt ->
evaluate(body,set_locals ls(dec_clock s))=(Some(panSem.Return v),z) ->
globals z=globals s /\(forall a,a<>(ev+n2w 16)%w ->memory z a=memory s a) /\gas_cell z ev 16=panSem.Word(sp-n2w 1)%w.
Proof.
intros M Fr Ev S En E.
assert(D:FLOOKUP guest_table(strlit "stack_pop")=Some([],(function_body guestFn_stack_pop,Comb[One;One;One;One])))by(vm_compute;reflexivity).
pose proof En as(_vs & _ & Look & _);pose proof(mapped_body _ _ _ _ _ _ _ _ _(proj1 M)D Look)as ->.
assert(Me:mapped(set_locals ls(dec_clock s)))by exact M.
assert(Read:eval(set_locals ls(dec_clock s))(gas_load(strlit "ev")16)=Some(ValWord sp)).
{ apply(frame_slot_read _ ev 16 sp Ev);[apply(scalar_frame_access _ ev 16 Me Fr);[lia|reflexivity]|exact S]. }
destruct(stack_pop_frame(set_locals ls(dec_clock s))z ev sp v Ev Read E)as(G & S16 & Rest);exact(conj G(conj Rest S16)).
Qed.
Lemma cont_key {F}(s z:state 64 F) k v x:x<>k ->FLOOKUP(locals(set_var k v(set_locals(locals s)z)))x=FLOOKUP(locals s)x.
Proof. intro N;rewrite set_var_key by(intro E;exact(N(eq_sym E)));reflexivity. Qed.
Lemma cont_here {F}(s z:state 64 F) k v:FLOOKUP(locals(set_var k v(set_locals(locals s)z)))k=Some v.
Proof. cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|N];[reflexivity|contradiction N;reflexivity]. Qed.
Lemma entry_locals {F}(s:state 64 F) f args body ls rt params b0 r0 vs:code s=guest_table ->
FLOOKUP guest_table f=Some(params,(b0,r0)) ->entry_call s f args body ls rt ->extra.OPT_MMAP(eval s)args=Some vs ->
body=b0 /\ls=FEMPTY |++ ZIP(List.map fst params,vs).
Proof.
intros C D(vs' & A & L & _)A';rewrite A' in A;injection A as <-.
unfold lookup_code in L;rewrite C,D in L;destruct(_ && _)%bool in L;[injection L;intros;subst;auto|discriminate L].
Qed.
Lemma if_raise_none {F} g x e(s t:state 64 F):evaluate(If g(Raise x e)panLang.Skip,s)=(None,t) ->t=s.
Proof.
rewrite evaluate_eqn;cbn[evaluate_body];destruct(eval s g)as[[[w]| |]|];try(intro E;injection E as E _;discriminate E).
destruct(negb _);rewrite evaluate_eqn;cbn[evaluate_body];[|intro E;injection E;intros;subst;reflexivity].
destruct(FLOOKUP _ _),(eval s e);try(intro E;injection E as E _;discriminate E);destruct(_ && _)%bool;intro E;injection E as E _;discriminate E.
Qed.
Ltac notsite Here:=cbn[calls_here]in Here;first[(let Hf:=fresh in destruct Here as[Hf _];discriminate Hf)|exact(False_ind _ Here)].
Section RdcWalk.
Context {F:Type}(e:state 64 F)(ev mem cur cap:word 64).
Definition Wst(g:fmap mlstring(panSem.v 64))(s:state 64 F):=code s=guest_table /\mapped s /\globals s=g /\
gas_cell s ev 24=panSem.Word mem /\gas_cell s ev 32=panSem.Word cur /\gas_cell s ev 40=panSem.Word cap.
Lemma W_reader g(s:state 64 F) f args b ls rt k v z:Wst g s ->arithmetic_reader 5 f=true ->entry_call s f args b ls rt ->
evaluate(b,set_locals ls(dec_clock s))=(Some(panSem.Return v),z) ->Wst g(set_var k v(set_locals(locals s)z)) /\memory z=memory s.
Proof.
intros(C & M & G & C24 & C32 & C40)Rd En E;destruct(reader_keep s z f args b ls rt _ Rd C En E)as(Mz & Gz).
split;[|exact Mz].
split;[cbn[code set_var set_locals];rewrite(evaluate_code_invariant _ _ _ _ E);exact C|].
split;[exact(mapped_preserved _ _ _ _ E(M:mapped(set_locals ls(dec_clock s))))|].
split;[cbn[globals set_var set_locals];rewrite Gz;exact G|].
unfold gas_cell;cbn[memory set_var set_locals];rewrite Mz;repeat split;assumption.
Qed.
Lemma W_pop g(s:state 64 F) b ls rt k v z sp0:Wst g s ->frame_record ev ->FLOOKUP g(strlit "ev")=Some(ValWord ev) ->
gas_cell s ev 16=panSem.Word sp0 ->entry_call s(strlit "stack_pop")[]b ls rt ->
evaluate(b,set_locals ls(dec_clock s))=(Some(panSem.Return v),z) ->
Wst g(set_var k v(set_locals(locals s)z)) /\gas_cell(set_var k v(set_locals(locals s)z))ev 16=panSem.Word(sp0-n2w 1)%w /\
memory z(ev+n2w 64)%w=memory s(ev+n2w 64)%w.
Proof.
intros(C & M & G & C24 & C32 & C40)Fr Ev S16 En E.
destruct(pop_keep s z ev sp0 b ls rt v M Fr ltac:(rewrite G;exact Ev)S16 En E)as(Gz & Rest & N16).
pose proof(off_ne ev Fr)as NO.
split;[|split;[exact N16|apply Rest;apply NO;lia]].
split;[cbn[code set_var set_locals];rewrite(evaluate_code_invariant _ _ _ _ E);exact C|].
split;[exact(mapped_preserved _ _ _ _ E(M:mapped(set_locals ls(dec_clock s))))|].
split;[cbn[globals set_var set_locals];rewrite Gz;exact G|].
unfold gas_cell in *;cbn[memory set_var set_locals];rewrite !Rest by(apply NO;lia);repeat split;assumption.
Qed.
End RdcWalk.
Lemma mmap3 {A B}(f:A->option B) x0 x1 x2 y0 y1 y2:extra.OPT_MMAP f[x0;x1;x2]=Some[y0;y1;y2] ->f x0=Some y0 /\f x1=Some y1 /\f x2=Some y2.
Proof. cbn[extra.OPT_MMAP];destruct(f x0),(f x1),(f x2);intro H;try discriminate H;injection H as -> -> ->;auto. Qed.
Lemma no_lchild_leaf {F} p(s:state 64 F):match p with Raise _ _|panLang.Skip|panLang.Return _=>True|_=>False end ->forall r w,~lchild p s r w.
Proof. intros H r w L;destruct L;contradiction. Qed.


(* The memcpy footprint at op_returndatacopy's copy site. *)
End Qz100e.

Module Qz100f.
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
Import Qz3b7 Qz3ae Qz51.
Import Qz3b9 Qz3ba.
Import Qz3bb Qz3ca Qz29f.
Import Qz851 Qz19d Qz854 Qz853 Qz191.
Import Qz855 Qz3b8 Qz3bf Qz3bd.

Import Parameters.
Import Qz123 Qz2c8 Qz248 Qz3a2 Qz2ff.
Import Qz852.
Import Qz46 Qz1a3.

Import Qz319.
Import Qz61f Qz427 Qz3b8 Qz1 Qz100e Qz412 Qz411 Qz5f Qz7e.
Import Qz320 Qz46b Qz2f4 Qz3f2 Qz1d Qz31f.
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
End Qz100f.

Module Qz1010.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import option.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz3 Qz5 Qz1 Qz3e Qz51 Qz123 Qz79b Qz17 Qzcae.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qzcaf.
Import Qzcb0.
Lemma point_while_frame {F} key limit test body:
framed key body=true -> @lower_frame F key limit body ->
@lower_frame F key limit (While test body).
Proof.
intros Fr Run s;remember(clock s) as fuel;revert s Heqfuel.
induction fuel as [fuel IH] using (well_founded_induction N.lt_wf_0).
intros s -> t base r M K Room E a Low.
rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite fix_clock_evaluate in E.
destruct(eval s test) as [[[w]| | ]|];try solve[injection E as <- <-;reflexivity].
destruct(negb _);[|injection E as <- <-;reflexivity].
destruct(clock s=?0) eqn:C;[injection E as <- <-;reflexivity|apply N.eqb_neq in C].
destruct(evaluate(body,dec_clock s)) as [o u] eqn:H.
pose proof(Run (dec_clock s) u base o M K Room H a Low) as Mem.
pose proof(evaluate_clock _ _ _ _ H) as Spent;cbn [clock set_clock dec_clock] in Spent.
destruct o as [res|];[destruct res|];try solve[injection E as <- <-;exact Mem].
all: assert(Ku:has_word u key base) by (unfold has_word;rewrite(framed_sound _ _ Fr _ _ _ H Logic.I);exact K);
rewrite(IH (clock u) ltac:(lia) u eq_refl t base r (mapped_preserved _ _ _ _ H M) Ku Room E a Low);exact Mem.
Qed.

Definition multiplication_target:=strlit "out".
Definition multiplication_step (p:prog 64):=match p with
|Call(Some(None,None)) f (Var Local k::_)=>
bool_decide(k=multiplication_target) &&
(bool_decide(f=strlit "ec_double") || bool_decide(f=strlit "ec_add_affine"))
|_=>false end.
Lemma addition_contract {F}:@point_call_contract F (strlit "ec_add_affine").
Proof.
intros base vs body ls sh L;set(wide:=Comb[One;One;One;One]).
assert(D:FLOOKUP guest_table(strlit "ec_add_affine")=Some([(pt,One);(strlit "ax",wide);(strlit "ay",wide)],(function_body guestFn_ec_add_affine,One))) by (vm_compute;reflexivity).
destruct(point_dispatch _ _ _ _ D _ _ _ _ L) as (-> & ->);split;[|apply ec_add_affine_frame].
destruct vs as [|v [|w rest]];cbn [list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity.
Qed.
Lemma multiplication_step_frame {F} p:multiplication_step p=true ->@lower_frame F multiplication_target 95 p.
Proof.
destruct p;cbn [multiplication_step];try discriminate.
destruct o as [[[dest|][handler|]]|];try discriminate.
destruct l as [|x rest];try discriminate;destruct x;try discriminate;destruct v;try discriminate.
intros H;apply andb_true_iff in H as (K & Ok);apply bool_decide_spec in K;subst;apply forwarded_point.
apply Bool.orb_true_iff in Ok as [D|A];[apply bool_decide_spec in D;subst;apply second_stage_contract;reflexivity|apply bool_decide_spec in A;subst;apply addition_contract].
Qed.
Definition multiplication_leaf p:=multiplication_step p || arithmetic_body(arithmetic_function 4)p.
Lemma multiplication_leaf_sound {F} p:multiplication_leaf p=true ->@lower_frame F multiplication_target 95 p.
Proof.
intro H;apply Bool.orb_true_iff in H as [A|B];[apply multiplication_step_frame,A|].
intros s t base r M K Room E a Low;exact(f_equal (fun x=>fst x a)
(arithmetic_body_sound _ (@arithmetic_functions_sound F 4) _ B _ _ _ (proj1 M) E)).
Qed.
Fixpoint first_while (p:prog 64):option(prog 64):=match p with
|While _ _=>Some p
|Seq h t|If _ h t=>match first_while h with Some loop=>Some loop|None=>first_while t end
|Dec _ _ _ t|DecCall _ _ _ _ t=>first_while t
|_=>None end.
Definition multiplication_loop:=match first_while(function_body guestFn_ec_mul2) with Some p=>p|None=>Skip end.
Theorem multiplication_loop_frame {F}:@lower_frame F multiplication_target 95 multiplication_loop.
Proof.
apply point_while_frame;[vm_compute;reflexivity|].
apply(lower_check_sound multiplication_target 95 multiplication_leaf (arithmetic_function 4) (@multiplication_leaf_sound F) (@arithmetic_functions_sound F 4)).
vm_compute;reflexivity.
Qed.
End Qz1010.

Module Qz1011.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import option.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz3 Qz5 Qz1 Qz3e Qz51 Qz123 Qz79b Qz17 Qzcae.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qzcaf.
Import Qzcb0.
Import Qz1010.
Definition point_operation f:=
second_stage_point f || (bool_decide(f=strlit "ec_add_affine") ||
(bool_decide(f=strlit "ec_to_affine") || bool_decide(f=strlit "ec_set_infinity"))).
Theorem point_operation_contract {F} f:point_operation f=true ->@point_call_contract F f.
Proof.
intro H;apply Bool.orb_true_iff in H as [S|H];[apply second_stage_contract,S|].
apply Bool.orb_true_iff in H as [A|H];[apply bool_decide_spec in A;subst;apply addition_contract|].
apply Bool.orb_true_iff in H as [A|I].
- apply bool_decide_spec in A;subst;intros base vs b ls sh L.
assert(D:FLOOKUP guest_table(strlit "ec_to_affine")=Some([(pt,One)],(function_body guestFn_ec_to_affine,One))) by (vm_compute;reflexivity).
destruct(point_dispatch _ _ _ _ D _ _ _ _ L) as (-> & ->);split;[|apply ec_to_affine_frame].
destruct vs;cbn [list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity.
- apply bool_decide_spec in I;subst;intros base vs b ls sh L.
assert(D:FLOOKUP guest_table(strlit "ec_set_infinity")=Some([(pt,One)],(function_body guestFn_ec_set_infinity,One))) by (vm_compute;reflexivity).
destruct(point_dispatch _ _ _ _ D _ _ _ _ L) as (-> & ->);split.
+ destruct vs;cbn [list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity.
+ intros s t ptr r M K Room E a Low;eapply (point_initialiser_frame _ _ _ _ _ (or_introl eq_refl));eassumption || lia.
Qed.

Definition point_at key (p:prog 64):=match p with
|Call(Some(None,None)) f (Var Local k::_ )=>bool_decide(k=key) && point_operation f
|_=>false end.
Lemma point_at_sound {F} key p:point_at key p=true ->@lower_frame F key 95 p.
Proof.
destruct p;cbn [point_at];try discriminate.
destruct o as [[[dest|][handler|]]|];try discriminate.
destruct l as [|x rest];try discriminate;destruct x;try discriminate;destruct v;try discriminate.
intros H;apply andb_true_iff in H as (K & Ok);apply bool_decide_spec in K;subst;apply forwarded_point,point_operation_contract,Ok.
Qed.
Definition point_or_pure key depth p:=point_at key p || arithmetic_body(arithmetic_function depth)p.
Lemma point_or_pure_sound {F} key depth p:point_or_pure key depth p=true ->@lower_frame F key 95 p.
Proof.
intro H;apply Bool.orb_true_iff in H as [A|B];[apply point_at_sound,A|].
intros s t base r M K Room E a Low;exact(f_equal (fun x=>fst x a)
(arithmetic_body_sound _ (@arithmetic_functions_sound F depth) _ B _ _ _ (proj1 M) E)).
Qed.
Theorem decompress_frame {F}:@lower_frame F (strlit "out") 95 (function_body guestFn_secp256k1_decompress_r).
Proof.
apply(lower_check_sound _ 95 (point_or_pure (strlit "out") 7) (arithmetic_function 7)
(@point_or_pure_sound F _ 7) (@arithmetic_functions_sound F 7)).
vm_compute;reflexivity.
Qed.
End Qz1011.

Module Qz1012.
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
Import Qz3a1 Qz1c1 Qz3ad.
Import Qzbe8 Qz123 Qz3a6.
Fixpoint arithmetic_prefix (mark:prog 64->bool) (p:prog 64):bool :=
if mark p then true else match p with
|Seq a b=>arithmetic_body (arithmetic_function 4) a && arithmetic_prefix mark b
|Dec _ _ _ b=>arithmetic_prefix mark b
|DecCall _ _ f _ b=>arithmetic_function 4 f && arithmetic_prefix mark b
|_=>false end.
Lemma arithmetic_prefix_data {F} mark target (u:state 64 F) p s:
caller_path mark target u p s ->arithmetic_prefix mark p=true ->code s=guest_table ->
memory_globals u=memory_globals s.
Proof.
induction 1;intros Check C;[reflexivity| | |].
- cbn [arithmetic_prefix] in Check;rewrite H in Check;exact(IHcaller_path Check C).
- cbn [arithmetic_prefix] in Check;rewrite H in Check;apply andb_true_iff in Check as (A & B).
exact(eq_trans(IHcaller_path B (eq_trans(evaluate_code_invariant _ _ _ _ H0) C))
(arithmetic_body_sound _ (@arithmetic_functions_sound F 4) _ A _ _ _ C H0)).
- cbn [arithmetic_prefix] in Check;rewrite H in Check;apply andb_true_iff in Check as (A & B).
destruct H0 as (vs & Args & L & Clock);rewrite C in L.
exact(eq_trans(IHcaller_path B (eq_trans(evaluate_code_invariant _ _ _ _ H1) C))
(arithmetic_functions_sound 4 _ A _ _ _ _ L (set_locals ls(dec_clock s)) mid _ C H1)).
Qed.
Definition sender_body:=match descriptor_tail with Seq _ (DecCall _ _ _ _ (Seq _ (DecCall _ _ _ _ q)))=>q|_=>Skip end.
Definition sender_allocation:=DecCall (strlit "sender") One (strlit "alloc") [Const(n2w 24)] sender_body.
Example sender_path:prefix_target(binding_name "sender")[tx_key] descriptor_tail=Some sender_allocation.
Proof. reflexivity. Qed.
Example chain_id_prefix_read_only:arithmetic_prefix(binding_name "sender")descriptor_tail=true.
Proof. vm_compute;reflexivity. Qed.
End Qz1012.

Module Qz1013.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import option.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz3 Qz5 Qz1 Qz3e Qz51 Qz123 Qz79b Qz17 Qzcae.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qzcaf.
Import Qzcb0.
Import Qz1010.
Import Qz1011 Qz191 Qz7e Qz321 Qz1012.
Fixpoint lower_prefix (mark:prog 64->bool) key depth (p:prog 64):=if mark p then true else
match p with
|Dec k _ _ t=>negb(bool_decide(key=k)) && lower_prefix mark key depth t
|Seq h t=>framed key h && lower_check key (point_or_pure key depth) (arithmetic_function depth) h && lower_prefix mark key depth t
|DecCall k _ f _ t=>negb(bool_decide(key=k)) && arithmetic_function depth f && lower_prefix mark key depth t
|_=>false end.
Theorem lower_prefix_sound {F} mark key depth q (u:state 64 F) p s:
caller_path mark q u p s -> lower_prefix mark key depth p=true ->forall base,
mapped s ->has_word s key base ->w2n base+95<dimword 64 ->
forall cell,w2n cell<w2n base ->memory u cell=memory s cell.
Proof.
induction 1;intros Check base M K Room cell Low;[reflexivity| | |];
cbn [lower_prefix] in Check;rewrite H in Check;apply andb_true_iff in Check as (Front & Rest).
- assert(Ne:key<>k) by (intro Eq;assert(Q:bool_decide(key=k)=true) by (apply bool_decide_spec;exact Eq);rewrite Q in Front;discriminate).
assert(Ku:has_word(set_var k v s)key base) by (unfold has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence || exact K).
exact(IHcaller_path Rest base M Ku Room cell Low).
- apply andb_true_iff in Front as (Fr & Run).
pose proof(lower_check_sound key 95 _ _ (@point_or_pure_sound F key depth) (@arithmetic_functions_sound F depth) _ Run s mid base None M K Room H0 cell Low) as Mem.
assert(Ku:has_word mid key base) by (unfold has_word;rewrite(framed_sound _ _ Fr _ _ _ H0 Logic.I);exact K).
rewrite(IHcaller_path Rest base (mapped_preserved _ _ _ _ H0 M) Ku Room cell Low);exact Mem.
- apply andb_true_iff in Front as (Fresh & Pure).
assert(Ne:key<>k) by (intro Eq;assert(Q:bool_decide(key=k)=true) by (apply bool_decide_spec;exact Eq);rewrite Q in Fresh;discriminate).
destruct H0 as (vs & Args & L & _);rewrite(proj1 M) in L.
pose proof(arithmetic_functions_sound depth _ Pure _ _ _ _ L (set_locals ls(dec_clock s)) mid _ (proj1 M) H1) as Data.
assert(Ku:has_word(set_var k v(set_locals(locals s)mid))key base) by (unfold has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence || exact K).
rewrite(IHcaller_path Rest base (mapped_preserved _ _ _ _ H1 M) Ku Room cell Low);exact(f_equal(fun x=>fst x cell)Data).
Qed.
End Qz1013.

Module Qz1014.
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
Import Qz3ff Qz1ad Qz3b2 Qz387 Qz131 Qza6 Qz1a3.
Lemma marked_scope_domain {F} (s t:state 64 F) key size tail hp ret:
code s=guest_table ->FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->w2n hp<=w2n heap_limit ->
key<>strlit "mark" ->size<dimword 64 ->evaluate(marked_buffer key size tail,s)=(Some(panSem.Return ret),t) ->
exists (u last:state 64 F), evaluate(tail,u)=(Some(panSem.Return ret),last) /\
code u=guest_table /\has_word u(strlit "mark")hp /\has_word u key hp /\
memory u=memory s /\globals u=globals s |+ (strlit "heap_ptr",ValWord(heap_next hp(n2w size))) /\
w2n hp+size<=w2n(heap_next hp(n2w size)) /\w2n(heap_next hp(n2w size))<=w2n heap_limit /\
(forall k,k<>key ->k<>strlit "mark" ->FLOOKUP(locals u)k=FLOOKUP(locals s)k) /\
globals t=globals last /\memory t=memory last /\memaddrs u=memaddrs s.
Proof.
intros C Hp Hi Ne Fit E.
destruct(returned_bind_state _ _ _ _ _ _ _ _ E) as (v0 & p0 & ls0 & sh0 & mark & z0 & t0 & _ & L0 & Mark & E0 & ->).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ C heap_mark_entry L0) as ->.
destruct(encoding_return (set_locals ls0(dec_clock s)) z0 (Var Global(strlit "heap_ptr")) hp mark Hp Mark) as (-> & ->).
lazymatch type of E0 with evaluate(_,?a)=_=>set(m:=a) in * end.
destruct(returned_bind_state _ _ _ _ _ _ _ _ E0) as (vs & p1 & ls1 & sh1 & tmp & z1 & t1 & [= <-] & L1 & Allocate & E1 & ->).
unfold lookup_code in L1;rewrite (C:code m=guest_table),alloc_lookup_fields in L1;destruct(_ && _)%bool in L1;[injection L1 as <- <- <-|discriminate L1].
lazymatch type of Allocate with evaluate(_,?a)=_=>set(alloc:=a) in * end.
assert(Bytes:has_word alloc(strlit "n")(n2w size)) by (unfold alloc,has_word;cbn [set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
destruct(heap_alloc_return alloc z1 _ tmp C Bytes Allocate) as (base & At & Room & Lim & -> & Mem & Gl).
change(FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord base)) in At;rewrite Hp in At;injection At as <-.
specialize(Room Hi);rewrite w2n_n2w,N.mod_small in Room by exact Fit.
lazymatch type of E1 with evaluate(_,?st)=_=>exists st,t1 end;split;[exact E1|split;[exact(eq_trans(evaluate_code_invariant _ _ _ _ Allocate) C)|]].
unfold has_word,m;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;repeat destruct(decide _);try congruence.
assert(Domain:memaddrs z1=memaddrs s) by exact(proj1(evaluate_invariants _ _ _ _ Allocate)).
do 8 (split;[first[reflexivity|assumption|intros k N1 N2;rewrite !FLOOKUP_UPDATE;repeat destruct(decide _);congruence]|]);split;[reflexivity|exact Domain].
Qed.
Lemma marked_scope {F} (s t:state 64 F) key size tail hp ret:
code s=guest_table ->FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->w2n hp<=w2n heap_limit ->
key<>strlit "mark" ->size<dimword 64 ->evaluate(marked_buffer key size tail,s)=(Some(panSem.Return ret),t) ->
exists (u last:state 64 F), evaluate(tail,u)=(Some(panSem.Return ret),last) /\
code u=guest_table /\has_word u(strlit "mark")hp /\has_word u key hp /\
memory u=memory s /\globals u=globals s |+ (strlit "heap_ptr",ValWord(heap_next hp(n2w size))) /\
w2n hp+size<=w2n(heap_next hp(n2w size)) /\w2n(heap_next hp(n2w size))<=w2n heap_limit /\
(forall k,k<>key ->k<>strlit "mark" ->FLOOKUP(locals u)k=FLOOKUP(locals s)k) /\
globals t=globals last /\memory t=memory last.
Proof.
intros C Hp Hi Ne Fit Run.
destruct(marked_scope_domain s t key size tail hp ret C Hp Hi Ne Fit Run) as
(u & last & E & Cu & Mark & Buffer & Mem & G & Room & Top & Local & Gt & Mt & _).
exists u,last;repeat first [assumption|split].
Qed.
Lemma release_mark_call {F} (s t:state 64 F) hp:
code s=guest_table ->has_word s(strlit "mark")hp ->evaluate(address_release,s)=(None,t) ->
FLOOKUP(globals t)(strlit "heap_ptr")=Some(ValWord hp) /\memory t=memory s.
Proof.
intros C Mark E;destruct(ordinary_call_exit _ _ _ _ _ E Logic.I) as (vs & pc & ls & sh & rv & z & Args & L & B & _ & ->).
cbn [extra.OPT_MMAP eval local_arg] in Args;rewrite Mark in Args;injection Args as <-.
unfold lookup_code in L;rewrite C,heap_release_entry in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of B with evaluate(_,?a)=_=>set(entry:=a) in * end.
assert(A:has_word entry(strlit "m")hp) by (unfold entry,has_word;cbn [set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
destruct(release_heap_state entry z hp rv A B) as (G & W);split;[change(globals(set_locals(locals s)z)) with (globals z);rewrite G,FLOOKUP_UPDATE;reflexivity|exact W].
Qed.

Definition signature_finish:=match public_key_hash_tail with DecCall _ _ _ _ (DecCall _ _ _ _ (Seq _ after))=>after|_=>Skip end.
Theorem public_key_restores_heap {F} (s t:state 64 F) hp ret:
code s=guest_table ->FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->w2n hp<=w2n heap_limit ->
evaluate(public_key_routine,s)=(Some(panSem.Return ret),t) ->
FLOOKUP(globals t)(strlit "heap_ptr")=Some(ValWord hp).
Proof.
intros C Hp Hi E;destruct(marked_scope s t (strlit "h") 32 public_key_hash_tail hp ret C Hp Hi ltac:(discriminate) eq_refl E)
as (u & last & Tail & Cu & Mark & _ & _ & _ & _ & _ & _ & G & _).
destruct(returned_bind_state _ _ _ _ _ _ _ _ Tail) as (vs & pc & ls & sh & recid & mid & finish & Args & Look & Sign & T1 & ->).
lazymatch type of T1 with evaluate(_,?a)=_=>set(u1:=a) in * end.
destruct(returned_bind_state _ _ _ _ _ _ _ _ T1) as (vs2 & pc2 & ls2 & sh2 & ok & mid2 & fin2 & Args2 & Look2 & Secp & T2 & ->).
lazymatch type of T2 with evaluate(_,?a)=_=>set(u2:=a) in * end.
destruct(returning_sequence address_release signature_finish u2 fin2 ret eq_refl T2) as (v & Release & End).
assert(C1:code u1=guest_table) by exact(eq_trans(evaluate_code_invariant _ _ _ _ Sign) Cu).
assert(C2:code u2=guest_table) by exact(eq_trans(evaluate_code_invariant _ _ _ _ Secp) C1).
assert(M2:has_word u2(strlit "mark")hp) by (unfold u2,u1,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Mark).
destruct(release_mark_call u2 v hp C2 M2 Release) as (Restored & _).
pose proof(Qz2a5.full_globals_sound (strlit "heap_ptr") _ (@Qz2a5.preserves_key_sound F _ 1) signature_finish eq_refl v fin2 _
(eq_trans(evaluate_code_invariant _ _ _ _ Release) C2) End) as Effect.
rewrite G;exact(eq_trans Effect Restored).
Qed.
End Qz1014.

Module Qz1015.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import option.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz3 Qz5 Qz1 Qz3e Qz51 Qz123 Qz79b Qz17 Qzcae.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qzcaf.
Import Qzcb0.
Import Qz1010.
Import Qz1011 Qz191 Qz7e Qz321 Qz1012.
Import Qz1013 Qz3ff Qz1014 Qz401 Qz2a0 Qz3b2 Qz8c Qze6 Qz19b Qz3ac Qz1c8 Qz1a3 Qz131 Qz4b.
Import Qz1a4 Qz19f Qz70 Qz46 Qza4.
Definition output_key:=strlit "out".
Definition output_store (p:prog 64):=match p with
|Store addr _=>match fixed_offset output_key addr with Some d=>d<=?31|None=>false end
|_=>false end.
Lemma output_store_sound {F} p:output_store p=true ->@lower_frame F output_key 31 p.
Proof.
destruct p;try discriminate;cbn [output_store].
destruct(fixed_offset output_key e) as [off|] eqn:A;[|discriminate].
intros Le s t base r M Ptr Fit E cell Low;apply N.leb_le in Le.
rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite(fixed_address _ _ _ _ _ A Ptr) in E.
destruct(eval s e0);[|injection E as <- <-;reflexivity].
cbn [ValWord] in E;rewrite(proj2 M) in E;destruct(mem_stores _ _ _ _) as [m|] eqn:W;[|injection E as <- <-;reflexivity].
injection E as <- <-;assert(B:w2n base<=w2n(base+n2w off)%w) by (rewrite frame_slot_offset by lia;lia).
exact(stores_above _ _ _ _ _ B W cell Low).
Qed.
Definition swap_or_store p:=output_store p || arithmetic_body(arithmetic_function 2)p.
Lemma swap_or_store_sound {F} p:swap_or_store p=true ->@lower_frame F output_key 31 p.
Proof.
intro H;apply Bool.orb_true_iff in H as [A|B];[apply output_store_sound,A|].
intros s t base r M K Room E a Low;exact(f_equal (fun x=>fst x a)
(arithmetic_body_sound _ (@arithmetic_functions_sound F 2) _ B _ _ _ (proj1 M) E)).
Qed.
Definition be32_emitter:=function_body guestFn_u256_to_be32.
Definition fast_output:=match be32_emitter with Seq p _=>p|_=>Skip end.
Definition slow_output:=match be32_emitter with Seq _ p=>p|_=>Skip end.
Lemma fast_output_frame {F}:@lower_frame F output_key 31 fast_output.
Proof.
apply(lower_check_sound _ 31 swap_or_store (arithmetic_function 2) (@swap_or_store_sound F) (@arithmetic_functions_sound F 2)).
vm_compute;reflexivity.
Qed.
Lemma output_limb {F} (s t:state 64 F) base off value tail ret:
off<=24 ->code s=guest_table ->has_word s output_key base ->w2n base+32<=dimword 64 ->
evaluate(Seq(Call(Some(None,None))(strlit "st_be64")[local_offset_expr output_key off;value])tail,s)=(Some(panSem.Return ret),t) ->
exists u,code u=guest_table /\has_word u output_key base /\ writes_in s u (w2n base) 32 /\evaluate(tail,u)=(Some(panSem.Return ret),t).
Proof.
intros Bound C P Fit E.
assert(D:FLOOKUP guest_table(strlit "st_be64")=Some([(strlit "p",One);(strlit "v",One)],(function_body guestFn_st_be64,One))) by (vm_compute;reflexivity).
pose proof(local_offset_value s output_key off base P) as Ptr.
assert(Loc:w2n(base+n2w off)%w=w2n base+off) by (apply frame_slot_offset;lia).
destruct(call_store_range _ _ _ _ _ _ _ _ _ _ _ D C Ptr ltac:(intros st z rv Cst Arg H;apply(st_be64_writes st z (base+n2w off)%w rv (w2n base) 32);assumption || (rewrite Loc;lia)) E)
as (u & L & Cu & W & Run).
exists u;split;[exact Cu|split;[unfold has_word;rewrite L;exact P|auto]].
Qed.
Lemma slow_output_frame {F} (s t:state 64 F) base ret:
code s=guest_table ->has_word s output_key base ->w2n base+32<=dimword 64 ->
evaluate(slow_output,s)=(Some(panSem.Return ret),t) ->writes_in s t (w2n base)32.
Proof.
intros C P Fit E.
Ltac limb off := match goal with H:evaluate(_,?st)=_ , Code:code ?st=guest_table, K:has_word ?st output_key ?base |- _ =>
let u:=fresh "u" in let Cu:=fresh "Code" in let Pu:=fresh "Ptr" in let W:=fresh "Write" in let T:=fresh "Tail" in
destruct(output_limb st _ base off _ _ _ ltac:(lia) Code K ltac:(assumption) H) as (u & Cu & Pu & W & T);clear H;eapply writes_in_trans;[exact W|] end.
limb 0;limb 8;limb 16;limb 24;eapply return_writes_in;eassumption.
Qed.
Theorem emitted_word_frame {F} (s t:state 64 F) base ret:
mapped s ->has_word s output_key base ->w2n base+32<=dimword 64 ->
evaluate(be32_emitter,s)=(Some(panSem.Return ret),t) ->
forall cell,w2n cell+8<=w2n base ->memory t cell=memory s cell.
Proof.
intros M Ptr Fit E cell Low;change(evaluate(Seq fast_output slow_output,s)=(Some(panSem.Return ret),t)) in E.
rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite fix_clock_evaluate in E.
destruct(evaluate(fast_output,s)) as [o u] eqn:H.
pose proof(fast_output_frame s u base o M Ptr ltac:(lia) H cell ltac:(lia)) as Fast.
destruct o;[injection E as _ <-;exact Fast|].
assert(Pu:has_word u output_key base) by (unfold has_word;rewrite(framed_sound output_key fast_output eq_refl _ _ _ H Logic.I);exact Ptr).
destruct(slow_output_frame _ _ _ _ (eq_trans(evaluate_code_invariant _ _ _ _ H)(proj1 M)) Pu Fit E) as (_ & Rest).
rewrite(Rest cell (or_introl Low));exact Fast.
Qed.
End Qz1015.

Module Qz1016.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz3 Qz5 Qz1 Qz2bf Qz2a5 Qz2b8 Qz90 Qz9df Qzd89 Qz39b Qze5 Qz46 Qzdb Qzd8a Qzd8d Qz251 Qz2a3 Qz1bf Qz1c5 Qz7e Qz50.
Open Scope N_scope.
Import Parameters.
Import Qzd6b Qzd77 Qzde9 Qz17 ProtectedGlobal Qz2b7 Qz162 Qz4b Qz1a3.
Import Qze5f Qz2d9.
Import Qzed3 Qz4f4 Qz4eb Qzdb Qz46.
Import Qzed4 Qzed6 Qzdff Qz1a2 Qz461 Qz31f Qzdf8 Qzdfe Qz2ff Qz106 Qze2 Qz19d.
Import Qzed7 Qz2df Qz2b2 Qz1bf Qzed2 Qz10 Qzc Qz45f Qz51.
Import Qzede Qzedb.
Import Qz464 Qzfc4 Qz4f8 Qz1a8 Qz4fa Qzedf Qzdef Qz2bf Qz2b8 Qz2a5 Qzedd Qzed8 Qzf21 Qz4ac Qz64 Qz152 Qz2e4 Qzfd0 RunInvCont Qzfc9 Qzfbb Qzfba Qzfa6 Qzfac Qzf95 Qzfb9 Qzf9e.
Import Qzfcc SiteEm Qzfd1 Qzfd2 Qzfce Qz441 Qz440 Qz444 Qzee9 Qz2f4 Qz942 Qzfd3 PlacedSites Qzef5 Qz943 HandlerFam3 Qzef4 Qzfd4 Qzfb8 Qz2f5 Qzfc5 CoreSites2 Qzfa0 Qzfc0 Qzee1 Qzee5 Qzee4 Qz941 CoreSites3 Qz100a Qz1a4 Qza4 Qz1be Qzfc6 Qzfc7 Qz944 Qz45b Qz100b Qz1015 Qzca Qz7f Qz4c Qz4d Qz159 Qz154 Qz50 Qzcae Qz63 Qz3c Qz93e Qz25a.
Import alignment.
Import lemmas.
Import list.
Import alist.
Local Opaque guest_table guestAst evaluate dispatcher.
(* Footprint of u256_to_be32(a,out): its run writes only within [out,out+32), on both the aligned
   path (four word stores after bswap64) and the unaligned one (four st_be64 calls). *)
Lemma assign_bswap {F} k args q(s t:state 64 F) v:code s=guest_table ->
evaluate(Seq(panLang.Call(Some(Some(Local,k),None))(strlit "bswap64")args)q,s)=(Some(panSem.Return v),t) ->
exists u x,memory u=memory s /\globals u=globals s /\code u=guest_table /\FLOOKUP(locals u)k=Some(ValWord x) /\
(forall j,j<>k ->FLOOKUP(locals u)j=FLOOKUP(locals s)j) /\evaluate(q,u)=(Some(panSem.Return v),t).
Proof.
intros C E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(evaluate(panLang.Call(Some(Some(Local,k),None))(strlit "bswap64")args,s))as[[r|]u]eqn:Cl in E.
- exfalso;injection E as -> ->.
rewrite evaluate_eqn in Cl;cbn[evaluate_body]in Cl.
destruct(extra.OPT_MMAP _ _);[|discriminate Cl];destruct(lookup_code _ _ _)as[[pc[ls sh]]|];[|discriminate Cl].
destruct(clock s=?0);[discriminate Cl|];rewrite fix_clock_evaluate in Cl.
destruct(evaluate(pc,_))as[[res|]z];[destruct res|];try discriminate Cl.
destruct(negb _);[discriminate Cl|];destruct(is_valid_value _ _ _ _);discriminate Cl.
- destruct(assignment_call _ _ _ _ _ Cl)as(vs & pc & ls & sh & val & z & A & L & Run & ->).
assert(Fn:FLOOKUP guest_table(strlit "bswap64")=Some([(strlit "x",One)],(function_body guestFn_bswap64,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite C,Fn in L;destruct(_ && _)%bool in L;[injection L as <- _ <-|discriminate L].
destruct(bswap64_word _ _ _ Run)as(x & ->).
pose proof(bswap64_frame(set_locals ls(dec_clock s))_ _ C Run)as Frame.
exists(set_var k(ValWord x)(set_locals(locals s)z)),x.
split;[cbn[memory set_var set_locals];exact(f_equal(@memory 64 F)Frame)|].
split;[cbn[globals set_var set_locals];exact(f_equal(@globals 64 F)Frame)|].
split;[cbn[code set_var set_locals];rewrite(evaluate_code_invariant _ _ _ _ Run);exact C|].
split;[apply bind_same|].
split;[intros j N;rewrite set_var_key by(intro E0;exact(N(eq_sym E0)));reflexivity|exact E].
Qed.
Lemma limb_store {F}(s t:state 64 F) w q base off x ret:off<=24 ->w2n base+32<=dimword 64 ->
has_word s output_key base ->has_word s w x ->
evaluate(Seq(panLang.Store(local_offset_expr output_key off)(Var Local w))q,s)=(Some(panSem.Return ret),t) ->
exists u,writes_in s u(w2n base)32 /\locals u=locals s /\code u=code s /\evaluate(q,u)=(Some(panSem.Return ret),t).
Proof.
intros Bd Fit P W E.
destruct(return_after_store _ _ _ _ _ _ E)as(u & Write & Tail).
pose proof(local_offset_value s output_key off base P)as Ptr.
assert(Loc:w2n(base+n2w off)%w=w2n base+off)by(apply frame_slot_offset;lia).
destruct(stored_word s u _ _ _ x Ptr(W:eval s(Var Local w)=Some(ValWord x))Write)as(_ & _ & Other).
destruct(store_keeps_bindings _ _ _ _ Write)as(Lu & Gu).
exists u;split;[|split;[exact Lu|split;[exact(evaluate_code_invariant _ _ _ _ Write)|exact Tail]]].
split;[exact Gu|intros a A;apply Other;intro Eq;subst a;rewrite Loc in A;lia].
Qed.
Lemma deccall_no_fall {F} k sh f args tl(s t:state 64 F):Qz25a.ends_in_return tl=true ->evaluate(DecCall k sh f args tl,s)<>(None,t).
Proof.
intros Q E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP _ _);[|discriminate E];destruct(lookup_code _ _ _)as[[pc[ls rt]]|];[|discriminate E].
destruct(clock s=?0);[discriminate E|];rewrite fix_clock_evaluate in E.
destruct(evaluate(pc,_))as[[res|]z];[destruct res|];try discriminate E.
destruct(_ && _)%bool;[|discriminate E].
destruct(evaluate(tl,_))as[[o|]z']eqn:T;[discriminate E|exact(no_fallthrough tl Q _ _ T)].
Qed.
Definition aligned_part:prog 64:=match fast_output with If _ p _=>p |_=>panLang.Skip end.
Lemma wi_same {F}(s u:state 64 F) b n:memory u=memory s ->globals u=globals s ->writes_in s u b n.
Proof. intros M G;split;[exact G|intros a _;rewrite M;reflexivity]. Qed.
Lemma aligned_writes {F}(s t:state 64 F) base ret:code s=guest_table ->has_word s output_key base ->w2n base+32<=dimword 64 ->
evaluate(aligned_part,s)=(Some(panSem.Return ret),t) ->writes_in s t(w2n base)32.
Proof.
intros C P Fit E;cbv[aligned_part fast_output be32_emitter function_body guestFn_u256_to_be32 body]in E.
destruct(returned_bind_state _ _ _ _ _ _ _ _ E)as(vs & b & ls & sh & rv & z & u0 & _ & L & Call & Run & ->).
assert(Fn:FLOOKUP guest_table(strlit "bswap64")=Some([(strlit "x",One)],(function_body guestFn_bswap64,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite C,Fn in L;destruct(_ && _)%bool in L;[injection L as <- _ <-|discriminate L].
destruct(bswap64_word _ _ _ Call)as(x & ->).
pose proof(bswap64_frame(set_locals ls(dec_clock s))_ _ C Call)as Frame.
lazymatch type of Run with evaluate(_,?st)=_=>set(st0:=st)in Run end.
assert(P0:has_word st0 output_key base)by(unfold st0;apply bind_other;[discriminate|exact P]).
assert(W0:has_word st0(strlit "w")x)by apply bind_same.
assert(C0:code st0=guest_table)by(unfold st0;cbn[code set_var set_locals];rewrite(evaluate_code_invariant _ _ _ _ Call);exact C).
assert(Ws:writes_in s st0(w2n base)32)by(apply wi_same;[exact(f_equal(@memory 64 F)Frame)|exact(f_equal(@globals 64 F)Frame)]).
clearbody st0.
destruct(limb_store st0 _ _ _ base 0 x ret ltac:(lia)Fit P0 W0 Run)as(u1 & W1 & L1 & C1 & R1).
rewrite C0 in C1.
destruct(assign_bswap _ _ _ u1 _ _ C1 R1)as(u2 & x2 & M2 & G2 & C2 & H2 & K2 & R2).
assert(P2:has_word u2 output_key base)by(unfold has_word;rewrite K2 by discriminate;unfold has_word in P0;rewrite L1;exact P0).
destruct(limb_store u2 _ _ _ base 8 x2 ret ltac:(lia)Fit P2 H2 R2)as(u3 & W3 & L3 & C3 & R3).
rewrite C2 in C3.
destruct(assign_bswap _ _ _ u3 _ _ C3 R3)as(u4 & x4 & M4 & G4 & C4 & H4 & K4 & R4).
assert(P4:has_word u4 output_key base)by(unfold has_word;rewrite K4 by discriminate;rewrite L3;exact P2).
destruct(limb_store u4 _ _ _ base 16 x4 ret ltac:(lia)Fit P4 H4 R4)as(u5 & W5 & L5 & C5 & R5).
rewrite C4 in C5.
destruct(assign_bswap _ _ _ u5 _ _ C5 R5)as(u6 & x6 & M6 & G6 & C6 & H6 & K6 & R6).
assert(P6:has_word u6 output_key base)by(unfold has_word;rewrite K6 by discriminate;rewrite L5;exact P4).
destruct(limb_store u6 _ _ _ base 24 x6 ret ltac:(lia)Fit P6 H6 R6)as(u7 & W7 & L7 & C7 & R7).
pose proof(return_writes_in _ _ _ _(w2n base)32 R7)as W8.
assert(Wt:writes_in s u0(w2n base)32).
{ eapply writes_in_trans;[exact Ws|eapply writes_in_trans;[exact W1|eapply writes_in_trans;[exact(wi_same _ _ _ _ M2 G2)|
eapply writes_in_trans;[exact W3|eapply writes_in_trans;[exact(wi_same _ _ _ _ M4 G4)|eapply writes_in_trans;[exact W5|
eapply writes_in_trans;[exact(wi_same _ _ _ _ M6 G6)|eapply writes_in_trans;[exact W7|exact W8]]]]]]]]. }
destruct Wt as(Gt & Mt);split;[unfold leave_local;cbn[globals set_locals];exact Gt|intros a A;unfold leave_local;cbn[memory set_locals];exact(Mt a A)].
Qed.
Theorem u256_writes {F}(s t:state 64 F) base ret:code s=guest_table ->has_word s output_key base ->w2n base+32<=dimword 64 ->
evaluate(be32_emitter,s)=(Some(panSem.Return ret),t) ->writes_in s t(w2n base)32.
Proof.
intros C P Fit E;change(evaluate(Seq fast_output slow_output,s)=(Some(panSem.Return ret),t))in E.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(evaluate(fast_output,s))as[o u]eqn:H.
pose proof H as H0;cbv[fast_output be32_emitter function_body guestFn_u256_to_be32 body]in H0.
rewrite evaluate_eqn in H0;cbn[evaluate_body]in H0.
lazymatch type of H0 with context[eval s ?g]=>destruct(eval s g)as[[[w]| |]|]in H0 end;
try(injection H0 as <- <-;discriminate E).
destruct(negb _)in H0.
- change(evaluate(aligned_part,s)=(o,u))in H0.
destruct o as[r|];[injection E as -> ->;exact(aligned_writes s t base ret C P Fit H0)|].
exfalso;cbv[aligned_part fast_output be32_emitter function_body guestFn_u256_to_be32 body]in H0;refine(deccall_no_fall _ _ _ _ _ _ _ _ H0);reflexivity.
- rewrite evaluate_eqn in H0;cbn[evaluate_body]in H0;injection H0 as <- <-.
exact(slow_output_frame s t base ret C P Fit E).
Qed.
(* Callee footprint: u256_to_be32 keeps every protected frame cell outside [out,out+32). *)


(* to_address_masked writes only [ev+240,ev+260), above every protected cell. *)
End Qz1016.

Module Qz1017.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz3 Qz5 Qz1 Qz2bf Qz2a5 Qz2b8 Qz90 Qz9df Qzd89 Qz39b Qze5 Qz46 Qzdb Qzd8a Qzd8d Qz251 Qz2a3 Qz1bf Qz1c5 Qz7e Qz50.
Open Scope N_scope.
Import Parameters.
Import Qzd6b Qzd77 Qzde9 Qz17 ProtectedGlobal Qz2b7 Qz162 Qz1a3.
Import Qze5f Qz2d9.
Import Qzed3 Qz4f4 Qz4eb Qzdb Qz46.
Import Qzed4 Qzed6 Qzdff Qz461 Qz31f Qzdf8 Qzdfe Qz2ff Qz19d.
Import Qzed7 Qz2df Qz2b2 Qz1bf Qzed2 Qz10 Qzc Qz45f.
Import Qzede Qzedb.
Import Qzfc4 Qz4f8 Qz4fa Qzedf Qzdef Qz2bf Qz2b8 Qz2a5 Qzedd Qzed8 Qzf21 Qz4ac Qzfd0 RunInvCont Qzfc9 Qzfac Qzf95 Qzf9e.
Import SiteEm Qzfd1 Qzfce Qz441 Qz440 Qz444 Qzee9 Qz2f4 Qz942 Qzfd3 PlacedSites Qzef5 Qz943 HandlerFam3 Qzef4 Qzfd4 Qz2f5 Qzfc5 CoreSites2 Qzfa0 Qzfc0 Qzee1 Qzee5 Qzee4 Qz1be Qzfc6 Qzfc7 Qz944 Qz45b Qz4b Qz5f Qz63 Qz2f9 Qz93e Qz4bf Qz100a Qz100d Qzfb2 Qzfb1 Qz11f Qzfa8 Qz7f Qz1a6 Qz1a8 Qz106 Qz464 Qzfba Qzfbb Qzfb8 Qzfb9 Qz1a2 Qz51 Qzf9c Qze4 Qze2 Qzf9b Qzfa6 Qz152 Qz2e4 Qz941 Qz64 Qz100e Qz1016 Qzfbc Qz1015 Qz1a4 Qza4 Qz100b Qz100c Qzfd2 Qzfcc CoreSites3.
Import alignment.
Import lemmas.
Import list.
Import alist.
Local Opaque guest_table guestAst evaluate dispatcher.
(* No syntactic call to f anywhere in a program (handlers included). *)
Fixpoint nocall(f:mlstring)(p:prog 64):bool:=match p with
|Dec _ _ _ b|While _ b=>nocall f b
|Seq a b|If _ a b=>nocall f a && nocall f b
|DecCall _ _ g _ b=>negb(bool_decide(g=f)) && nocall f b
|panLang.Call k g _=>negb(bool_decide(g=f)) && match k with Some(_,Some(_,(_,h)))=>nocall f h |_=>true end
|_=>true end.
Lemma nocall_child {F} f p(s:state 64 F) q u:lchild p s q u ->nocall f p=true ->nocall f q=true.
Proof.
destruct 1;cbn[nocall];intro N;try(apply andb_true_iff in N as[N1 N2]);try assumption.
destruct(negb _);assumption.
Qed.
Lemma nocall_reach {F} f p(s:state 64 F) q u:lreach p s q u ->nocall f p=true ->nocall f q=true.
Proof. induction 1 as[|p0 s0 q0 u0 R IH L];intro N;[exact N|exact(nocall_child f _ _ _ _ L(IH N))]. Qed.
Lemma nocall_site f q args:nocall f q=true ->~calls_here q f args.
Proof.
destruct q;cbn[nocall calls_here];intros N H;try exact H;destruct H as[-> _];apply andb_true_iff in N as[N _];
rewrite bool_decide_eq_true_2 in N by reflexivity;discriminate N.
Qed.
Lemma lreach_dec {F} x sh e p(s:state 64 F) q u:lreach(Dec x sh e p)s q u ->
(q=Dec x sh e p /\u=s) \/exists v,eval s e=Some v /\lreach p(set_var x v s)q u.
Proof.
intro R;destruct(lreach_first _ _ _ _ R)as[E|(r & w & L & R')];[left;exact E|right].
inversion L;subst;exists val;split;assumption.
Qed.
(* A global key along the prefix: callees that preserve it, and the local continuation state. *)
Lemma dc_gkeep {F} key d f args body ls rt r(z s:state 64 F) k v:code s=guest_table ->
entry_call s f args body ls rt ->evaluate(body,set_locals ls(dec_clock s))=(r,z) ->preserves_key key d f=true ->
FLOOKUP(globals(set_var k v(set_locals(locals s)z)))key=FLOOKUP(globals s)key /\code(set_var k v(set_locals(locals s)z))=guest_table.
Proof.
intros C(vs & _ & L & _)E P;rewrite C in L;cbn[globals code set_var set_locals].
split;[exact(preserves_key_sound key d f P vs body ls rt L(set_locals ls(dec_clock s))z r C E)|rewrite(evaluate_code_invariant _ _ _ _ E);exact C].
Qed.
Lemma st_gkeep {F} key d c(s w:state 64 F) r:code s=guest_table ->
evaluate(c,s)=(r,w) ->call_global_check key(preserves_key key d)c=true ->FLOOKUP(globals w)key=FLOOKUP(globals s)key /\code w=guest_table.
Proof.
intros C E P;split;[exact(full_globals_sound key _(preserves_key_sound key d)c P s w r C E)|rewrite(evaluate_code_invariant _ _ _ _ E);exact C].
Qed.
Lemma key_local {F}(w:state 64 F) v va o kv:FLOOKUP(globals w)(strlit "evm_key_buf")=Some v ->
extra.OPT_MMAP(eval(set_var(strlit "key")v w))[Var Local kv;Var Local(strlit "key")]=Some[va;ValWord o] ->
FLOOKUP(globals w)(strlit "evm_key_buf")=Some(ValWord o).
Proof.
intros G A;cbn[extra.OPT_MMAP]in A.
destruct(eval _(Var Local kv));[|discriminate A].
assert(Lk:eval(set_var(strlit "key")v w)(Var Local(strlit "key"))=Some v).
{ cbn[eval set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|N];[reflexivity|contradiction N;reflexivity]. }
rewrite Lk in A;injection A as _ ->;exact G.
Qed.


Ltac kb_tail R Here:=apply(nocall_reach(strlit "u256_to_be32"))in R;[exact(False_ind _(nocall_site _ _ _ R Here))|vm_compute;reflexivity].
Ltac kb_dc R Here G C:=
let b:=fresh "b" in let ls:=fresh "ls" in let rt:=fresh "rt" in let v:=fresh "v" in let z:=fresh "z" in
let En:=fresh "En" in let E:=fresh "E" in let R':=fresh "R" in
destruct(lreach_deccall _ _ _ _ _ _ _ _ R)as[(-> & _)|(b & ls & rt & v & z & En & E & _ & R')];[notsite Here|];
let P:=fresh "P" in lazymatch type of R' with lreach _(set_var ?k _ _)_ _=>pose proof(dc_gkeep(strlit "evm_key_buf")8 _ _ _ _ _ _ _ _ k v C En E)as P end;
specialize(P ltac:(vm_compute;reflexivity));destruct P as[G' C'];
rewrite G in G';clear G C;rename G' into G,C' into C;clear R;rename R' into R.
Ltac kb_call R Here G C:=
let w:=fresh "w" in let E:=fresh "E" in let Rl:=fresh "Rl" in let R':=fresh "R" in
destruct(lreach_seq _ _ _ _ _ R)as[(-> & _)|[Rl|(w & E & R')]];[notsite Here|apply lreach_plain in Rl;rewrite Rl in Here;notsite Here|];
let P:=fresh "P" in pose proof(st_gkeep(strlit "evm_key_buf")8 _ _ _ _ C E)as P;
specialize(P ltac:(vm_compute;reflexivity));destruct P as[G' C'];
rewrite G in G';clear G C;rename G' into G,C' into C;clear R;rename R' into R.
Ltac kb_finish R Here G:=
let v:=fresh "v" in let Ev:=fresh "Ev" in let R2:=fresh "R" in let Rl:=fresh "Rl" in let w:=fresh "w" in
destruct(lreach_dec _ _ _ _ _ _ _ R)as[(-> & _)|(v & Ev & R2)];[notsite Here|];
destruct(lreach_seq _ _ _ _ _ R2)as[(-> & _)|[Rl|(w & _ & R3)]];[notsite Here| |kb_tail R3 Here];
apply lreach_plain2 in Rl;destruct Rl as(-> & ->);cbn[calls_here]in Here;destruct Here as[_ <-];
cbn[eval]in Ev;intros va o A;pose proof(key_local _ _ va o _ Ev A)as K;rewrite G in K;injection K as ->;reflexivity.
(* At each storage handler's u256_to_be32 site the destination is the entry value of global evm_key_buf. *)
Definition key_handlers:=[guestFn_op_sload;guestFn_op_sstore;guestFn_op_tload;guestFn_op_tstore].
Theorem key_window {F} fn(e u:state 64 F) q args kb:List.In fn key_handlers ->code e=guest_table ->
FLOOKUP(globals e)(strlit "evm_key_buf")=Some(ValWord kb) ->
lreach(function_body fn)e q u ->calls_here q(strlit "u256_to_be32")args ->
forall va o,extra.OPT_MMAP(eval u)args=Some[va;ValWord o] ->o=kb.
Proof.
intros In C G R Here;unfold key_handlers in In;cbn[List.In]in In;unfold function_body in R.
destruct In as[<-|[<-|[<-|[<-|[]]]]];cbn[guestFn_op_sload guestFn_op_sstore guestFn_op_tload guestFn_op_tstore body]in R.
- kb_dc R Here G C;kb_finish R Here G.
- kb_call R Here G C;kb_dc R Here G C;kb_dc R Here G C;kb_finish R Here G.
- kb_dc R Here G C;kb_call R Here G C;kb_finish R Here G.
- kb_call R Here G C;kb_dc R Here G C;kb_dc R Here G C;kb_call R Here G C;kb_finish R Here G.
Qed.
(* Caller contract at the four storage handlers: with the explicit premise that the static key buffer's
   32-byte span ends at or below rec, the u256_to_be32 run keeps every protected frame cell. *)
End Qz1017.

Module Qz1018.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz3 Qz5 Qz1 Qz2bf Qz2a5 Qz2b8 Qz90 Qz9df Qzd89 Qz39b Qze5 Qz46 Qzdb Qzd8a Qzd8d Qz251 Qz2a3 Qz1bf Qz1c5 Qz7e Qz50.
Open Scope N_scope.
Import Parameters.
Import Qzd6b Qzd77 Qzde9 Qz17 ProtectedGlobal Qz2b7 Qz162 Qz1a3.
Import Qze5f Qz2d9.
Import Qzed3 Qz4f4 Qz4eb Qzdb Qz46.
Import Qzed4 Qzed6 Qzdff Qz461 Qz31f Qzdf8 Qzdfe Qz2ff Qz19d.
Import Qzed7 Qz2df Qz2b2 Qz1bf Qzed2 Qz10 Qzc Qz45f.
Import Qzede Qzedb.
Import Qzfc4 Qz4f8 Qz4fa Qzedf Qzdef Qz2bf Qz2b8 Qz2a5 Qzedd Qzed8 Qzf21 Qz4ac Qzfd0 RunInvCont Qzfc9 Qzfac Qzf95 Qzf9e.
Import SiteEm Qzfd1 Qzfce Qz441 Qz440 Qz444 Qzee9 Qz2f4 Qz942 Qzfd3 PlacedSites Qzef5 Qz943 HandlerFam3 Qzef4 Qzfd4 Qz2f5 Qzfc5 CoreSites2 Qzfa0 Qzfc0 Qzee1 Qzee5 Qzee4 Qz1be Qzfc6 Qzfc7 Qz944 Qz45b Qz4b Qz5f Qz63 Qz2f9 Qz93e Qz4bf Qz100a Qz100d Qzfb2 Qzfb1 Qz11f Qzfa8 Qz7f Qz1a6 Qz1a8 Qz106 Qz464 Qzfba Qzfbb Qzfb8 Qzfb9 Qz1a2 Qz51 Qzf9c Qze4 Qze2 Qzf9b Qzfa6 Qz152 Qz2e4 Qz941 Qz64 Qz100e Qz1016 Qz1017 Qzfbc Qz1015 Qz1a4 Qza4 Qz100b Qz100c Qzfd2 Qzfcc CoreSites3.
Import alignment.
Import lemmas.
Import list.
Import alist.
Local Opaque guest_table guestAst evaluate dispatcher.
(* Constant-size alloc tracker: env pairs (x,c) such that local x holds a block with x+c <= scratchStart. *)
Definition cb_ok {F}(env:list(varname*N))(s:state 64 F):=forall x c,In(x,c)env ->
exists p,FLOOKUP(locals s)x=Some(ValWord p) /\w2n p+c<=scratchStart.
Definition ck(pr:varname->bool)(env:list(varname*N)):=filter(fun e=>pr(fst e))env.
Definition cmem(x:varname)(m:N)(env:list(varname*N)):bool:=existsb(fun e=>bool_decide(fst e=x)&&N.leb m(snd e))env.
Definition cb_site(env:list(varname*N))(f:funname)(args:list(exp 64)):bool:=
if bool_decide(f=strlit "u256_to_be32") then match args with [_;Var Local x]=>cmem x 32 env |_=>false end else true.
Definition cbdc(y:varname)(f:funname)(args:list(exp 64))(env:list(varname*N)):=
let e':=ck(neqv y)env in if bool_decide(f=strlit "alloc") then match args with [Const w]=>(y,w2n w)::e' |_=>e' end else e'.
Fixpoint cb(env:list(varname*N))(p:prog 64):bool:=match p with
| Seq a b=>cb env a && cb(ck(fun k=>keeps_local k a)env)b
| If _ a b=>cb env a && cb env b
| While _ b=>cb(ck(fun k=>keeps_local k b)env)b
| Dec y _ _ b=>cb(ck(neqv y)env)b
| DecCall y _ f args b=>cb_site env f args && cb(cbdc y f args env)b
| panLang.Call o f args=>cb_site env f args && match o with Some(_,Some(_,(key,h)))=>cb(ck(neqv key)env)h |_=>true end
| _=>true end.
Lemma ck_sub pr env x c:In(x,c)(ck pr env) ->In(x,c)env /\pr x=true.
Proof. unfold ck;intro H;apply filter_In in H as(I & P);cbn in P;tauto. Qed.
Lemma ck_idem pr env:ck pr(ck pr env)=ck pr env.
Proof. unfold ck;induction env as[|e0 env IH];cbn;[reflexivity|];destruct(pr(fst e0))eqn:H;cbn;[rewrite H,IH|];reflexivity||exact IH. Qed.
Lemma cb_ok_keep {F}(s u:state 64 F) env pr:cb_ok env s ->(forall k,pr k=true ->FLOOKUP(locals u)k=FLOOKUP(locals s)k) ->cb_ok(ck pr env)u.
Proof. intros O K x c I;destruct(ck_sub pr env x c I)as(I' & Px);rewrite(K x Px);exact(O x c I'). Qed.
Section CTracker.
Context {F:Type}(b:prog 64)(e:state 64 F).
Hypothesis C:code e=guest_table.
Hypothesis HA:forall y sh args tl(s:state 64 F),lreach b e(DecCall y sh(strlit "alloc")args tl)s ->
exists hp,FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) /\w2n hp<=scratchStart.




(* At a tracked u256_to_be32 site the 32-byte destination lies in a constant-size alloc block. *)


End CTracker.


(* Caller contract at tracked roots (op_create2's salt, emit_transfer_log's data): the u256_to_be32 run
   into a constant alloc block keeps every protected frame cell. *)
End Qz1018.

Module Qz1019.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Parameters.
Import Qz7e Qz3 Qz5 Qz4b Qz63 Qz2f9.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Theorem alloc_dest_region {F}(x z:state 64 F) args b ls rt(nv:word 64) v (floor:N):code x=guest_table ->
entry_call x(strlit "alloc")args b ls rt ->extra.OPT_MMAP(eval x)args=Some[ValWord nv] ->
(exists hp,FLOOKUP(globals x)(strlit "heap_ptr")=Some(ValWord hp) /\floor<=w2n hp<=scratchStart) ->
evaluate(b,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->exists p,v=ValWord p /\floor<=w2n p /\w2n p+w2n nv<=scratchStart.
Proof.
intros C(vs & A' & L & _)A(hp & Hp & Low & Hle)E;rewrite A in A';injection A' as <-.
rewrite C in L;destruct(unary_entry_value _ _ _ _ _ _ _ _ alloc_lookup_fields L)as(m & Eq & Arg & ->).
injection Eq as <-.
assert(Ce:code(set_locals ls(dec_clock x))=guest_table)by exact C.
destruct(heap_alloc_return(set_locals ls(dec_clock x))z nv v Ce Arg E)as(p & Hp' & Room & Upper & -> & _ & _).
change(FLOOKUP(globals x)(strlit "heap_ptr")=Some(ValWord p))in Hp';rewrite Hp in Hp';injection Hp' as <-.
exists hp;split;[reflexivity|split;[exact Low|]].
change(w2n heap_limit)with 2952790016 in *;change scratchStart with 2952790016 in *;specialize(Room Hle);lia.
Qed.
End Qz1019.

Module Qz101a.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz3 Qz5 Qz1 Qz2bf Qz2a5 Qz2b8 Qz90 Qz9df Qzd89 Qz39b Qze5 Qz46 Qzdb Qzd8a Qzd8d Qz251 Qz2a3 Qz1bf Qz1c5 Qz7e Qz50.
Open Scope N_scope.
Import Parameters.
Import Qzd6b Qzd77 Qzde9 Qz17 ProtectedGlobal Qz2b7 Qz162 Qz1a3.
Import Qze5f Qz2d9.
Import Qzed3 Qz4f4 Qz4eb Qzdb Qz46.
Import Qzed4 Qzed6 Qzdff Qz461 Qz31f Qzdf8 Qzdfe Qz2ff Qz19d.
Import Qzed7 Qz2df Qz2b2 Qz1bf Qzed2 Qz10 Qzc Qz45f.
Import Qzede Qzedb.
Import Qzfc4 Qz4f8 Qz4fa Qzedf Qzdef Qz2bf Qz2b8 Qz2a5 Qzedd Qzed8 Qzf21 Qz4ac Qzfd0 RunInvCont Qzfc9 Qzfac Qzf95 Qzf9e.
Import SiteEm Qzfd1 Qzfce Qz441 Qz440 Qz444 Qzee9 Qz2f4 Qz942 Qzfd3 PlacedSites Qzef5 Qz943 HandlerFam3 Qzef4 Qzfd4 Qz2f5 Qzfc5 CoreSites2 Qzfa0 Qzfc0 Qzee1 Qzee5 Qzee4 Qz1be Qzfc6 Qzfc7 Qz944 Qz45b Qz4b Qz5f Qz63 Qz2f9 Qz93e Qz4bf Qz100a Qz100d Qzfb2 Qzfb1 Qz11f Qzfa8 Qz7f Qz1a6 Qz1a8 Qz106 Qz464 Qzfba Qzfbb Qzfb8 Qzfb9 Qz1a2 Qz51 Qzf9c Qze4 Qze2 Qzf9b Qzfa6 Qz152 Qz2e4 Qz941 Qz64 Qz100e Qz1016 Qz1017 Qz1018 Qzfbc Qz1015 Qz1a4 Qza4 Qz100b Qz100c Qzfd2 Qzfcc CoreSites3.
Import alignment.
Import lemmas.
Import list.
Import alist.
Local Opaque guest_table guestAst evaluate dispatcher.
Lemma call_no_cont {F} g args(s w:state 64 F):evaluate(panLang.Call(Some(None,None))g args,s)<>(Some Continue,w).
Proof.
intro E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E.
destruct(extra.OPT_MMAP _ _);[|discriminate E];destruct(lookup_code _ _ _)as[[b[ls rt]]|];[|discriminate E].
destruct(clock s=?0);[discriminate E|];rewrite fix_clock_evaluate in E.
destruct(evaluate(b,_))as[[res|]z];[destruct res|];try discriminate E;destruct(negb _);discriminate E.
Qed.
Lemma incr_body {F} t sh f g args(s u:state 64 F) r iv:t<>strlit "i" ->keeps_local(strlit "i")(panLang.Call(Some(None,None))g args)=true ->
FLOOKUP(locals s)(strlit "i")=Some(ValWord iv) ->
evaluate(DecCall t sh f [] (Seq(panLang.Call(Some(None,None))g args)(Assign Local(strlit "i")(Op asm.Add[Var Local(strlit "i");Const(n2w 1)]))),s)=(r,u) ->
(r=None \/r=Some Continue) ->FLOOKUP(locals u)(strlit "i")=Some(ValWord(iv+n2w 1)%w).
Proof.
intros Nt Kc Li E R.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP _ _);[|injection E as <- _;destruct R as[R|R];discriminate R].
destruct(lookup_code _ _ _)as[[pc[ls rt]]|];[|injection E as <- _;destruct R as[R|R];discriminate R].
destruct(clock s=?0);[injection E as <- _;destruct R as[R|R];discriminate R|];rewrite fix_clock_evaluate in E.
destruct(evaluate(pc,_))as[[res|]z];[destruct res|];try(injection E as <- _;destruct R as[R|R];discriminate R).
all:try(destruct(negb _);injection E as <- _;destruct R as[R|R];discriminate R).
destruct(_ && _)%bool;[|injection E as <- _;destruct R as[R|R];discriminate R].
lazymatch type of E with context[evaluate(?p,?x)]=>destruct(evaluate(p,x))as[o z']eqn:T end;injection E as <- <-.
rewrite evaluate_eqn in T;cbn[evaluate_body]in T;rewrite ?fix_clock_evaluate in T.
lazymatch type of T with context[evaluate(?p,?x)]=>destruct(evaluate(p,x))as[[res2|]w]eqn:Tc end.
{ injection T as <- _;destruct R as[R|R];[discriminate R|injection R as ->;exfalso;exact(call_no_cont _ _ _ _ Tc)]. }
pose proof(keeps_local_sound(strlit "i")(_,_)Kc None w Tc(or_introl eq_refl))as Lw;cbn[snd]in Lw.
rewrite set_var_key in Lw by(intro Q;exact(Nt Q));cbn[locals set_locals]in Lw;rewrite Li in Lw.
rewrite evaluate_eqn in T;cbn[evaluate_body eval extra.OPT_MMAP]in T;rewrite Lw in T.
cbn in T;destruct(is_valid_value _ _ _ _)in T;[injection T as <- Hz|injection T as <- _;destruct R as[R|R];discriminate R].
assert(Lz:FLOOKUP(locals z')(strlit "i")=Some(ValWord(iv+n2w 1)%w)).
{ rewrite<-Hz;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|N0];[|contradiction N0;reflexivity].
rewrite(proj1 WORD_ADD_0);reflexivity. }
destruct(FLOOKUP(locals s)t);cbn[set_locals locals];[rewrite FLOOKUP_UPDATE|rewrite DOMSUB_FLOOKUP_THM];
(destruct(decide _)as[Q|_];[exfalso;exact(Nt Q)|exact Lz]).
Qed.
(* Walk steps that keep the root-relative reach. *)
Lemma rl_first {F} root(e:state 64 F) p s q u:lreach root e p s ->lreach p s q u ->
(q=p /\u=s) \/exists r w,lchild p s r w /\lreach root e r w /\lreach r w q u.
Proof.
intros Rt R;destruct(lreach_first _ _ _ _ R)as[E|(r & w & L & R')];[left;exact E|right].
exists r,w;split;[exact L|split;[exact(lrs _ _ _ _ _ _ Rt L)|exact R']].
Qed.
Lemma rl_deccall {F} root(e:state 64 F) k sh f args tl s q u:lreach root e(DecCall k sh f args tl)s ->lreach(DecCall k sh f args tl)s q u ->
(q=DecCall k sh f args tl /\u=s) \/exists body ls rt val z,entry_call s f args body ls rt /\
evaluate(body,set_locals ls(dec_clock s))=(Some(panSem.Return val),z) /\
lreach root e tl(set_var k val(set_locals(locals s)z)) /\lreach tl(set_var k val(set_locals(locals s)z))q u.
Proof.
intros Rt R;destruct(rl_first _ _ _ _ _ _ Rt R)as[E|(r & w & L & Rt' & R')];[left;exact E|right].
inversion L;subst;do 5 eexists;split;[eassumption|split;[eassumption|split;eassumption]].
Qed.
Lemma rl_seq {F} root(e:state 64 F) a b s q u:lreach root e(Seq a b)s ->lreach(Seq a b)s q u ->
(q=Seq a b /\u=s) \/lreach a s q u \/exists w,evaluate(a,s)=(None,w) /\lreach root e b w /\lreach b w q u.
Proof.
intros Rt R;destruct(rl_first _ _ _ _ _ _ Rt R)as[E|(r & w & L & Rt' & R')];[left;exact E|right].
inversion L;subst;[left;exact R'|right;exists w;split;[assumption|split;assumption]].
Qed.
Lemma rl_dec {F} root(e:state 64 F) x sh ex p s q u:lreach root e(Dec x sh ex p)s ->lreach(Dec x sh ex p)s q u ->
(q=Dec x sh ex p /\u=s) \/exists v,eval s ex=Some v /\lreach root e p(set_var x v s) /\lreach p(set_var x v s)q u.
Proof.
intros Rt R;destruct(rl_first _ _ _ _ _ _ Rt R)as[E|(r & w & L & Rt' & R')];[left;exact E|right].
inversion L;subst;exists val;split;[assumption|split;assumption].
Qed.
(* A loop invariant along the intra-procedural reach of a While. *)
Lemma lreach_while {F} g p(s:state 64 F)(Inv:state 64 F->Prop) q u:Inv s ->
(forall x y r w,Inv x ->eval x g=Some(ValWord w) ->w<>n2w 0 ->clock x<>0 ->evaluate(p,dec_clock x)=(r,y) ->(r=None \/r=Some Continue) ->Inv y) ->
lreach(While g p)s q u ->(q=While g p /\Inv u) \/exists x w,Inv x /\eval x g=Some(ValWord w) /\w<>n2w 0 /\lreach p(dec_clock x)q u.
Proof.
intros I0 Step R;induction R as[|p0 s0 q u R IH L];[left;split;[reflexivity|exact I0]|].
destruct IH as[(-> & I1)|(x & w & Ix & G & Nz & Rp)].
- inversion L;subst;[right;exists s0,w;split;[exact I1|split;[assumption|split;[assumption|apply lr0]]]|left;split;[reflexivity|eapply Step;eassumption]].
- right;exists x,w;split;[exact Ix|split;[exact G|split;[exact Nz|exact(lrs _ _ _ _ _ _ Rp L)]]].
Qed.
Lemma wmul32(a:word 64):w2n a<=4 ->w2n(a*n2w 32)%w=w2n a*32.
Proof. intro H;unfold word_mul;rewrite w2n_n2w;change(w2n(n2w 32:word 64))with 32;apply N.mod_small;change(dimword 64)with 18446744073709551616;lia. Qed.
Lemma mul_eval {F}(s:state 64 F) k(iv:word 64):FLOOKUP(locals s)k=Some(ValWord iv) ->
eval s(Panop Mul[Var Local k;Const(n2w 32)])=Some(ValWord(iv*n2w 32)%w).
Proof.
intro L;cbn[eval extra.OPT_MMAP];rewrite L.
reflexivity.
Qed.
Lemma size_eval {F}(s:state 64 F)(nt:word 64):FLOOKUP(locals s)(strlit "ntopics")=Some(ValWord nt) ->
extra.OPT_MMAP(eval s)[Op asm.Add[Panop Mul[Var Local(strlit "ntopics");Const(n2w 32)];Const(n2w 8)]]=Some[ValWord(nt*n2w 32+n2w 8)%w].
Proof.
intro L;cbn[extra.OPT_MMAP eval];rewrite L;cbn.
rewrite(proj1 WORD_ADD_0);reflexivity.
Qed.
Lemma less_self {F}(s:state 64 F) a b(w x:word 64):FLOOKUP(locals s)a=Some(ValWord w) ->FLOOKUP(locals s)b=Some(ValWord x) ->
eval s(Cmp asm.Less(Var Local a)(Var Local b))=Some(ValWord(if asm.word_cmp asm.Less w x then n2w 1 else n2w 0)).
Proof. intros La Lb;cbn[eval];rewrite La,Lb;reflexivity. Qed.
Lemma guard_lt {F}(x:state 64 F)(iv nt w:word 64):FLOOKUP(locals x)(strlit "i")=Some(ValWord iv) ->
FLOOKUP(locals x)(strlit "ntopics")=Some(ValWord nt) ->
eval x(Cmp asm.Less(Var Local(strlit "i"))(Var Local(strlit "ntopics")))=Some(ValWord w) ->w<>n2w 0 ->w2n iv<=w2n nt ->w2n iv<w2n nt.
Proof.
intros Li Ln G Nz Le;rewrite(less_self x _ _ iv nt Li Ln)in G;injection G as G.
assert(Ne:w2n iv<>w2n nt).
{ intro Q;apply w2n_11 in Q;subst iv;cbn[asm.word_cmp]in G.
destruct(word_lt nt nt)eqn:Q;[exact(WORD_LESS_REFL nt Q)|exact(Nz(eq_sym G))]. }
lia.
Qed.
Ltac lg_dc R Rt Here Ln:=
let b:=fresh "b" in let ls:=fresh "ls" in let rt:=fresh "rt" in let v:=fresh "v" in let z:=fresh "z" in
let En:=fresh "En" in let E:=fresh "E" in let R':=fresh "R" in let Rt':=fresh "Rt" in let Ln':=fresh "Ln" in
destruct(rl_deccall _ _ _ _ _ _ _ _ _ _ Rt R)as[(-> & _)|(b & ls & rt & v & z & En & E & Rt' & R')];[notsite Here|];
lazymatch type of R' with lreach _ ?s1 _ _=>assert(Ln':FLOOKUP(locals s1)(strlit "ntopics")=FLOOKUP(locals s1)(strlit "ntopics"))by reflexivity end;
rewrite cont_key in Ln' at 2 by discriminate;rewrite Ln in Ln';clear R Rt Ln En E;rename R' into R,Rt' into Rt,Ln' into Ln.
Ltac lg_seq R Rt Here Ln:=
let w:=fresh "w" in let E:=fresh "E" in let Rl:=fresh "Rl" in let R':=fresh "R" in let Rt':=fresh "Rt" in let Ln':=fresh "Ln" in
destruct(rl_seq _ _ _ _ _ _ _ Rt R)as[(-> & _)|[Rl|(w & E & Rt' & R')]];[notsite Here|kb_tail Rl Here|];
lazymatch type of E with evaluate(?a,?s0)=_=>
pose proof(keeps_local_sound(strlit "ntopics")(a,s0)ltac:(vm_compute;reflexivity)None w E(or_introl eq_refl))as Ln' end;
cbn[snd]in Ln';rewrite Ln in Ln';clear R Rt Ln E;rename R' into R,Rt' into Rt,Ln' into Ln.
(* op_log's u256_to_be32 site: topics+i*32 with i<ntopics, inside the alloc(ntopics*32+8) block. *)
Import Qz1019.
Theorem log_topic_region {F}(e u:state 64 F) q args nt (floor:N):code e=guest_table ->
FLOOKUP(locals e)(strlit "ntopics")=Some(ValWord nt) ->w2n nt<=4 ->
(forall y sh args tl(s:state 64 F),lreach(function_body guestFn_op_log)e(DecCall y sh(strlit "alloc")args tl)s ->
exists hp,FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) /\floor<=w2n hp<=scratchStart) ->
lreach(function_body guestFn_op_log)e q u ->calls_here q(strlit "u256_to_be32")args ->
forall va o,extra.OPT_MMAP(eval u)args=Some[va;ValWord o] ->floor<=w2n o /\w2n o+32<=scratchStart.
Proof.
intros C Ln Nt HA R Here.
pose proof(lr0(function_body guestFn_op_log)e)as Rt.
unfold function_body in R,Rt,HA;cbn[guestFn_op_log body]in R,Rt,HA.
lg_dc R Rt Here Ln;lg_dc R Rt Here Ln;lg_seq R Rt Here Ln.
lg_dc R Rt Here Ln;lg_dc R Rt Here Ln;lg_dc R Rt Here Ln;lg_dc R Rt Here Ln.
lg_seq R Rt Here Ln;lg_seq R Rt Here Ln.
(* topics := alloc(ntopics*32+8) *)
pose proof(lreach_code _ _ _ _ C Rt)as Cs;pose proof(HA _ _ _ _ _ Rt)as Heap.
destruct(rl_deccall _ _ _ _ _ _ _ _ _ _ Rt R)as[(-> & _)|(ba & lsa & rta & va0 & za & Ena & Ea & Rt2 & R2)];[notsite Here|].
destruct(alloc_dest_region _ za _ ba lsa rta(nt*n2w 32+n2w 8)%w va0 floor Cs Ena(size_eval _ nt Ln)Heap Ea)as(tp & -> & Low & Bd).
rewrite wadd in Bd by(rewrite wmul32 by exact Nt;change(w2n(n2w 8:word 64))with 8;change(dimword 64)with 18446744073709551616;lia).
rewrite wmul32 in Bd by exact Nt;change(w2n(n2w 8:word 64))with 8 in Bd.
set(s2:=set_var(strlit "topics")_ _)in Rt2,R2.
assert(Lt2:FLOOKUP(locals s2)(strlit "topics")=Some(ValWord tp))by exact(cont_here _ _ _ _).
assert(Ln2:FLOOKUP(locals s2)(strlit "ntopics")=Some(ValWord nt))by(unfold s2;rewrite cont_key by discriminate;exact Ln).
clearbody s2;clear R Rt Heap Ena Ea.
(* i := 0 *)
destruct(rl_dec _ _ _ _ _ _ _ _ _ Rt2 R2)as[(-> & _)|(vz & Ev0 & Rt3 & R3)];[notsite Here|].
cbn[eval]in Ev0;injection Ev0 as <-.
destruct(rl_seq _ _ _ _ _ _ _ Rt3 R3)as[(-> & _)|[Rw|(w4 & _ & _ & R4)]];[notsite Here| |kb_tail R4 Here].
clear Rt2 R2 Rt3 R3.
set(Inv:=fun x:state 64 F=>FLOOKUP(locals x)(strlit "topics")=Some(ValWord tp) /\FLOOKUP(locals x)(strlit "ntopics")=Some(ValWord nt) /\
exists iv,FLOOKUP(locals x)(strlit "i")=Some(ValWord iv) /\w2n iv<=w2n nt).
assert(I0:Inv(set_var(strlit "i")(ValWord(n2w 0))s2)).
{ split;[rewrite set_var_key by discriminate;exact Lt2|split;[rewrite set_var_key by discriminate;exact Ln2|]].
exists(n2w 0);split;[cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|N0];[reflexivity|contradiction N0;reflexivity]|].
change(w2n(n2w 0:word 64))with 0;lia. }
assert(Step:forall x y r w,Inv x ->eval x(Cmp asm.Less(Var Local(strlit "i"))(Var Local(strlit "ntopics")))=Some(ValWord w) ->w<>n2w 0 ->clock x<>0 ->
evaluate(DecCall(strlit "t")(Comb[One;One;One;One])(strlit "stack_pop")[]
(Seq(panLang.Call(Some(None,None))(strlit "u256_to_be32")[Var Local(strlit "t");Op asm.Add[Var Local(strlit "topics");Panop Mul[Var Local(strlit "i");Const(n2w 32)]]])
(Assign Local(strlit "i")(Op asm.Add[Var Local(strlit "i");Const(n2w 1)]))),dec_clock x)=(r,y) ->(r=None \/r=Some Continue) ->Inv y).
{ intros xq yq rq wq(Lt & Ln' & iv & Li & Le)G Nz _ Ev Rr.
pose proof(guard_lt xq iv nt wq Li Ln' G Nz Le)as Lt'.
assert(NE:normal_end rq)by(destruct Rr as[-> | ->];[left|right;right];reflexivity).
lazymatch type of Ev with evaluate(?pb,_)=_=>
split;[rewrite(keeps_local_sound(strlit "topics")(pb,dec_clock xq)ltac:(vm_compute;reflexivity)rq yq Ev NE);exact Lt|];
split;[rewrite(keeps_local_sound(strlit "ntopics")(pb,dec_clock xq)ltac:(vm_compute;reflexivity)rq yq Ev NE);exact Ln'|] end.
exists(iv+n2w 1)%w;split.
- refine(incr_body _ _ _ _ _(dec_clock xq)yq rq iv _ _ Li Ev Rr);[discriminate|vm_compute;reflexivity].
- rewrite wadd by(change(w2n(n2w 1:word 64))with 1;change(dimword 64)with 18446744073709551616;lia).
change(w2n(n2w 1:word 64))with 1;lia. }
destruct(lreach_while _ _ _ Inv _ _ I0 Step Rw)as[(-> & _)|(xq & wq & (Lt & Ln' & iv & Li & Le) & G & Nz & Rp)];[notsite Here|].
pose proof(guard_lt xq iv nt wq Li Ln' G Nz Le)as Lt'.
destruct(lreach_deccall _ _ _ _ _ _ _ _ Rp)as[(-> & _)|(bq & lsq & rtq & vq & zq & Enq & Eq & _ & R1)];[notsite Here|].
destruct(lreach_seq _ _ _ _ _ R1)as[(-> & _)|[Rl|(wq2 & _ & Rq2)]];[notsite Here| |apply lreach_leaf in Rq2;[rewrite Rq2 in Here;notsite Here|intros rl0 wl0 Ll0;inversion Ll0]].
apply lreach_plain2 in Rl;destruct Rl as(-> & ->);cbn[calls_here]in Here;destruct Here as[_ <-].
intros va o A.
set(s1:=set_var _ _ _)in A.
assert(Lt1:FLOOKUP(locals s1)(strlit "topics")=Some(ValWord tp))by(unfold s1;rewrite cont_key by discriminate;exact Lt).
assert(Li1:FLOOKUP(locals s1)(strlit "i")=Some(ValWord iv))by(unfold s1;rewrite cont_key by discriminate;exact Li).
cbn[extra.OPT_MMAP]in A;destruct(eval s1(Var Local(strlit "t")));[|discriminate A].
destruct(eval s1(Op asm.Add _))as[ov|]eqn:Ao;[|discriminate A];injection A as _ ->.
destruct(add_inputs _ _ _ _ Ao)as(a1 & b1' & A1 & B1 & Ed);injection Ed as ->.
cbn[eval]in A1;rewrite Lt1 in A1;injection A1 as <-.
rewrite(mul_eval s1 _ iv Li1)in B1;injection B1 as <-.
change scratchStart with 2952790016 in *.
rewrite wadd by(rewrite wmul32 by lia;change(dimword 64)with 18446744073709551616;lia).
rewrite wmul32 by lia;lia.
Qed.


(* Caller contract at op_log: each loop iteration's u256_to_be32 run into the topics block keeps every protected frame cell. *)
End Qz101a.

Module Qz101b.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz3 Qz5 Qz1 Qz2bf Qz2a5 Qz2b8 Qz90 Qz9df Qzd89 Qz39b Qze5 Qz46 Qzdb Qzd8a Qzd8d Qz251 Qz2a3 Qz1bf Qz1c5 Qz7e Qz50.
Open Scope N_scope.
Import Parameters.
Import Qzd6b Qzd77 Qzde9 Qz17 ProtectedGlobal Qz2b7 Qz162 Qz1a3.
Import Qze5f Qz2d9.
Import Qzed3 Qz4f4 Qz4eb Qzdb Qz46.
Import Qzed4 Qzed6 Qzdff Qz461 Qz31f Qzdf8 Qzdfe Qz2ff Qz19d.
Import Qzed7 Qz2df Qz2b2 Qz1bf Qzed2 Qz10 Qzc Qz45f.
Import Qzede Qzedb.
Import Qzfc4 Qz4f8 Qz4fa Qzedf Qzdef Qz2bf Qz2b8 Qz2a5 Qzedd Qzed8 Qzf21 Qz4ac Qzfd0 RunInvCont Qzfc9 Qzfac Qzf95 Qzf9e.
Import SiteEm Qzfd1 Qzfce Qz441 Qz440 Qz444 Qzee9 Qz2f4 Qz942 Qzfd3 PlacedSites Qzef5 Qz943 HandlerFam3 Qzef4 Qzfd4 Qz2f5 Qzfc5 CoreSites2 Qzfa0 Qzfc0 Qzee1 Qzee5 Qzee4 Qz1be Qzfc6 Qzfc7 Qz944 Qz45b Qz4b Qz5f Qz63 Qz2f9 Qz93e Qz4bf Qz100a Qz100d Qzfb2 Qzfb1 Qz11f Qzfa8 Qz7f Qz1a6 Qz1a8 Qz106 Qz464 Qzfba Qzfbb Qzfb8 Qzfb9 Qz1a2 Qz51 Qzf9c Qze4 Qze2 Qzf9b Qzfa6 Qz152 Qz2e4 Qz941 Qz64 Qz100e Qz1016 Qz1017 Qz1018 Qz101a Qz3fe Qz3fc Qz3fa Qz7 Qz39b Qzfbc Qz1015 Qz1a4 Qza4 Qz100b Qz100c Qzfd2 Qzfcc CoreSites3.
Import alignment.
Import lemmas.
Import list.
Import alist.
Local Opaque guest_table guestAst evaluate dispatcher.
(* A global preserved along the intra-procedural reach of a checked root. *)
Lemma lchild_gkeep {F} key d p(s:state 64 F) q u:code s=guest_table ->call_global_check key(preserves_key key d)p=true ->lchild p s q u ->
call_global_check key(preserves_key key d)q=true /\FLOOKUP(globals u)key=FLOOKUP(globals s)key.
Proof.
intros C A L;destruct L;cbn[call_global_check]in A;repeat rewrite andb_true_iff in A.
- split;[exact A|reflexivity].
- split;[tauto|reflexivity].
- split;[tauto|exact(full_globals_sound key _(preserves_key_sound key d)p(proj1 A)s u None C H)].
- split;[destruct(negb _);tauto|reflexivity].
- split;[exact A|reflexivity].
- split;[cbn[call_global_check];exact A|exact(full_globals_sound key _(preserves_key_sound key d)p A(dec_clock s)u r C H2)].
- destruct dst as[[[|] nm]|];cbn[call_global_check]in A;try discriminate A;apply andb_true_iff in A as[Pf Ah];
(split;[exact Ah|]);destruct H as(vs & _ & Lk & _);rewrite C in Lk;cbn[globals set_var set_locals];
exact(preserves_key_sound key d f Pf vs body ls rt Lk(set_locals ls(dec_clock s))u _ C H0).
- destruct A as[Pf Aq];split;[exact Aq|];destruct H as(vs & _ & Lk & _);rewrite C in Lk;cbn[globals set_var set_locals].
exact(preserves_key_sound key d f Pf vs body ls rt Lk(set_locals ls(dec_clock s))u _ C H0).
Qed.
Lemma lreach_gkeep {F} key d root(e:state 64 F) q u:code e=guest_table ->call_global_check key(preserves_key key d)root=true ->
lreach root e q u ->FLOOKUP(globals u)key=FLOOKUP(globals e)key.
Proof.
intros C A R;enough(H:call_global_check key(preserves_key key d)q=true /\FLOOKUP(globals u)key=FLOOKUP(globals e)key)by exact(proj2 H).
induction R as[|p s q u R IH L];[split;[exact A|reflexivity]|].
destruct IH as[Ap Gs];destruct(lchild_gkeep key d p s q u(lreach_code _ _ _ _ C R)Ap L)as[Aq Gu];split;[exact Aq|rewrite Gu;exact Gs].
Qed.
(* Constant-size alloc tracker for a target call's out argument at position pos (size >= 32). *)
Section PTracker.
Variable tgt:funname.
Variable pos:nat.
Definition pb_site(env:list(varname*N))(f:funname)(args:list(exp 64)):bool:=
if bool_decide(f=tgt) then match nth_error args pos with Some(Var Local x)=>cmem x 32 env |_=>false end else true.
Fixpoint pb(env:list(varname*N))(p:prog 64):bool:=match p with
| Seq a b=>pb env a && pb(ck(fun k=>keeps_local k a)env)b
| If _ a b=>pb env a && pb env b
| While _ b=>pb(ck(fun k=>keeps_local k b)env)b
| Dec y _ _ b=>pb(ck(neqv y)env)b
| DecCall y _ f args b=>pb_site env f args && pb(cbdc y f args env)b
| panLang.Call o f args=>pb_site env f args && match o with Some(_,Some(_,(key,h)))=>pb(ck(neqv key)env)h |_=>true end
| _=>true end.
Context {F:Type}(b:prog 64)(e:state 64 F).
Hypothesis C:code e=guest_table.
Hypothesis HA:forall y sh args tl(s:state 64 F),lreach b e(DecCall y sh(strlit "alloc")args tl)s ->
exists hp,FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) /\w2n hp<=scratchStart.
Lemma ptracker_step env p(s:state 64 F) q u:lreach b e p s ->pb env p=true ->cb_ok env s ->lchild p s q u ->
exists env',pb env' q=true /\cb_ok env' u.
Proof.
intros At A O L;pose proof(lreach_code b e p s C At)as Cs.
destruct L;cbn[pb]in A;repeat rewrite andb_true_iff in A.
- exists(ck(neqv x)env);split;[exact A|apply(cb_ok_keep s _ env _ O);intros k K;apply set_var_key;exact(neqv_true x k K)].
- exists env;split;[tauto|exact O].
- exists(ck(fun k=>keeps_local k p)env);split;[tauto|apply(cb_ok_keep s u env _ O)].
intros k K;exact(keeps_local_sound k(p,s)K None u H(or_introl eq_refl)).
- exists env;split;[destruct(negb _);tauto|exact O].
- exists(ck(fun k=>keeps_local k p)env);split;[exact A|apply(cb_ok_keep s _ env _ O);intros k K;reflexivity].
- exists(ck(fun k=>keeps_local k p)env);split;[cbn[pb];rewrite ck_idem;exact A|].
apply(cb_ok_keep s u env _ O);intros k K.
rewrite(keeps_local_sound k(p,dec_clock s)K r u H2 ltac:(destruct H3 as[-> | ->];[left|right;right];reflexivity));reflexivity.
- destruct A as(_ & A);exists(ck(neqv key)env);split;[exact A|apply(cb_ok_keep s _ env _ O)].
intros k K;rewrite set_var_key by exact(neqv_true key k K);reflexivity.
- destruct A as(_ & A);exists(cbdc key f args env);split;[exact A|].
assert(Keep:cb_ok(ck(neqv key)env)(set_var key val(set_locals(locals s)u))).
{ apply(cb_ok_keep s _ env _ O);intros k K;rewrite set_var_key by exact(neqv_true key k K);reflexivity. }
destruct(bool_decide(f=strlit "alloc"))eqn:Fa;[|unfold cbdc;rewrite Fa;exact Keep].
apply bool_decide_spec in Fa;subst f;unfold cbdc;rewrite(proj2(bool_decide_spec _)eq_refl).
destruct args as[|a0[|a1 rest]];try exact Keep;destruct a0;try exact Keep.
assert(Ar':extra.OPT_MMAP(eval s)[Const w]=Some[ValWord w])by reflexivity.
destruct(alloc_dest s u _ body ls rt w val Cs H Ar'(HA key sh _ q s At)H0)as(pp & -> & Bd).
intros x0 c0[Eq|I].
+ injection Eq as <- <-;exists pp;split;[cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|N0];[reflexivity|contradiction N0;reflexivity]|exact Bd].
+ exact(Keep x0 c0 I).
Qed.
Theorem ptracker_sound env q(u:state 64 F):pb env b=true ->cb_ok env e ->lreach b e q u ->exists env',pb env' q=true /\cb_ok env' u.
Proof.
intros A O R;induction R as[|p s q u R IH L];[exists env;split;assumption|].
destruct IH as(env' & A' & O');exact(ptracker_step env' p s q u R A' O' L).
Qed.
Corollary ptracker_site q(u:state 64 F) args:pb [] b=true ->lreach b e q u ->calls_here q tgt args ->
forall vs o,extra.OPT_MMAP(eval u)args=Some vs ->nth_error vs pos=Some(ValWord o) ->w2n o+32<=scratchStart.
Proof.
intros A R Here vs o Ev Nv;destruct(ptracker_sound [] q u A(fun x c I=>match I with end)R)as(env & Aq & O).
assert(S:pb_site env tgt args=true).
{ destruct q;cbn[calls_here]in Here;try contradiction;destruct Here as[-> ->];cbn[pb]in Aq;apply andb_true_iff in Aq;tauto. }
unfold pb_site in S;rewrite(proj2(bool_decide_spec _)eq_refl)in S.
destruct(nth_error args pos)as[ex|]eqn:Na;[|discriminate S];destruct ex;try discriminate S;destruct v;try discriminate S.
unfold cmem in S;apply existsb_exists in S as([x' c'] & I & Q);apply andb_true_iff in Q as(Q1 & Q2);
apply bool_decide_spec in Q1;apply N.leb_le in Q2;cbn in Q1,Q2;subst x'.
destruct(O _ _ I)as(p & Lx & Bd).
assert(Ex:forall xs ys,extra.OPT_MMAP(eval u)xs=Some ys ->forall k ex y,nth_error xs k=Some ex ->nth_error ys k=Some y ->eval u ex=Some y).
{ induction xs as[|x0 xs IH];intros ys M k ex y N1 N2;[destruct k;discriminate N1|].
cbn[extra.OPT_MMAP]in M;destruct(eval u x0)as[y0|]eqn:E0;[|discriminate M].
destruct(extra.OPT_MMAP(eval u)xs)as[ys'|]eqn:M';[|discriminate M];cbn in M;injection M as <-.
destruct k as[|k];cbn in N1,N2;[injection N1 as <-;injection N2 as <-;exact E0|exact(IH ys' eq_refl k ex y N1 N2)]. }
pose proof(Ex args vs Ev pos _ _ Na Nv)as Eo;cbn[eval]in Eo;rewrite Lx in Eo;injection Eo as ->;lia.
Qed.
End PTracker.


(* keccak256 keeps every protected frame cell when its two static buffers and out end at or below rec. *)






(* Caller contract at op_keccak: the keccak256 run (input in the EVM window, out an alloc(32) block,
   static keccak_st/keccak_pad buffers below rec) keeps every protected frame cell. *)
End Qz101b.

Module Qz101c.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz3 Qz5 Qz1 Qz2bf Qz2a5 Qz2b8 Qz90 Qz9df Qzd89 Qz39b Qz101b Qze5 Qz46 Qzdb Qzd8a Qzd8d Qz251 Qz2a3 Qz1bf Qz1c5 Qz7e Qz50.
Open Scope N_scope.
Import Parameters.
Import Qzd6b Qzd77 Qzde9 Qz17 ProtectedGlobal Qz2b7 Qz162 Qz1a3.
Import Qze5f Qz2d9.
Import Qzed3 Qz4f4 Qz4eb Qzdb Qz46.
Import Qzed4 Qzed6 Qzdff Qz461 Qz31f Qzdf8 Qzdfe Qz2ff Qz19d.
Import Qzed7 Qz2df Qz2b2 Qz1bf Qzed2 Qz10 Qzc Qz45f.
Import Qzede Qzedb.
Import Qzfc4 Qz4f8 Qz4fa Qzedf Qzdef Qz2bf Qz2a5 Qzedd Qzed8 Qzf21 Qz4ac Qzfd0 RunInvCont Qzfc9 Qzfac Qzf95 Qzf9e.
Import SiteEm Qzfd1 Qzfce Qz441 Qz440 Qz444 Qzee9 Qz2f4 Qz942 Qzfd3 PlacedSites Qzef5 Qz943 HandlerFam3 Qzef4 Qzfd4 Qz2f5 Qzfc5 CoreSites2 Qzfa0 Qzfc0 Qzee1 Qzee5 Qzee4 Qz1be Qzfc6 Qzfc7 Qz944 Qz45b Qz4b Qz5f Qz63 Qz2f9 Qz93e Qz4bf Qz100d Qzfb2 Qzfb1 Qz11f Qzfa8 Qz7f Qz1a6 Qz1a8 Qz106 Qz464 Qzfba Qzfbb Qzfb8 Qzfb9 Qz1a2 Qz51 Qzf9c Qze4 Qze2 Qzf9b Qzfa6 Qz152 Qz2e4 Qz941 Qz64 Qz100e Qz1016 Qz1017 Qz1018 Qz101a Qz3fe Qz3fc Qz3fa Qz7 Qz39b Qz101b Qzfbc Qz1015 Qz1a4 Qza4 Qz100b Qz100c Qzfd2 Qzfcc CoreSites3 Qz49 Qz2a0 Qz100a Qz2b8.
Import alignment.
Import lemmas.
Import list.
Import alist.
Local Opaque guest_table guestAst evaluate dispatcher.
(* Statement-level steps under a normal (None) exit. *)
Lemma seq_none {F} p q(s w:state 64 F):evaluate(Seq p q,s)=(None,w) ->exists m,evaluate(p,s)=(None,m) /\evaluate(q,m)=(None,w).
Proof.
intro E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite ?fix_clock_evaluate in E.
destruct(evaluate(p,s))as[[r|]m]eqn:P;[injection E as E _;discriminate E|exists m;split;[reflexivity|exact E]].
Qed.
Lemma assign_none {F} k ex(s w:state 64 F):evaluate(Assign Local k ex,s)=(None,w) ->exists v,eval s ex=Some v /\w=set_var k v s.
Proof.
intro E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s ex)as[v|];[|discriminate E].
destruct(is_valid_value _ _ _ _);[|discriminate E];injection E as <-;exists v;split;reflexivity.
Qed.
Lemma ifskip_none {F} g p(s w:state 64 F):evaluate(If g p panLang.Skip,s)=(None,w) ->
exists gv,eval s g=Some(ValWord gv) /\((gv<>n2w 0 /\evaluate(p,s)=(None,w)) \/(gv=n2w 0 /\w=s)).
Proof.
intro E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s g)as[[[gv]| |]|];try discriminate E;exists gv;split;[reflexivity|].
destruct(bool_decide(gv=n2w 0))eqn:Bd;cbn[negb]in E.
- right;apply bool_decide_spec in Bd;split;[exact Bd|rewrite evaluate_eqn in E;cbn[evaluate_body]in E;injection E as <-;reflexivity].
- left;split;[intro Z;rewrite(proj2(bool_decide_spec _)Z)in Bd;discriminate Bd|exact E].
Qed.
Lemma cmp_eval {F}(s:state 64 F) c x y(a b:word 64):FLOOKUP(locals s)x=Some(ValWord a) ->FLOOKUP(locals s)y=Some(ValWord b) ->
eval s(Cmp c(Var Local x)(Var Local y))=Some(ValWord(if asm.word_cmp c a b then n2w 1 else n2w 0)).
Proof. intros La Lb;cbn[eval];rewrite La,Lb;reflexivity. Qed.
Lemma cmp_true(c:asm.cmp)(a b g:word 64):(if asm.word_cmp c a b then n2w 1 else n2w 0)=g ->g<>n2w 0 ->asm.word_cmp c a b=true.
Proof. destruct(asm.word_cmp c a b);[reflexivity|intros <- N;contradiction N;reflexivity]. Qed.
Lemma cmp_false(c:asm.cmp)(a b g:word 64):(if asm.word_cmp c a b then n2w 1 else n2w 0)=g ->g=n2w 0 ->asm.word_cmp c a b=false.
Proof. destruct(asm.word_cmp c a b);[intros <- Z;vm_compute in Z;discriminate Z|reflexivity]. Qed.
Lemma setv_other {F}(s:state 64 F) k v x:k<>x ->FLOOKUP(locals(set_var k v s))x=FLOOKUP(locals s)x.
Proof. intro N;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);[contradiction|reflexivity]. Qed.
Lemma setv_here {F}(s:state 64 F) k v:FLOOKUP(locals(set_var k v s))k=Some v.
Proof. cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|N];[reflexivity|contradiction N;reflexivity]. Qed.
Lemma op_word {F}(s:state 64 F) op es v:eval s(Op op es)=Some v ->exists w,v=ValWord w.
Proof.
cbn[eval];destruct(extra.OPT_MMAP _ _);[|discriminate];destruct(EVERY _ _);[|discriminate].
destruct(wordLang.word_op _ _)as[w|];[|discriminate];intro E;injection E as <-;exists w;reflexivity.
Qed.
Lemma mc_keep {F}(u z:state 64 F) args p ls rt o a:code u=guest_table ->entry_call u(strlit "memcpy")args p ls rt ->
memcpy_avoids u args a ->evaluate(p,set_locals ls(dec_clock u))=(o,z) ->memory z a=memory u a.
Proof.
intros Cu En Av Run.
exact(run_memory_cell p(set_locals ls(dec_clock u))a Cu(memcpy_summary u args p ls rt a Cu En Av)(p,set_locals ls(dec_clock u))(reached_root _ _)(Qz2b8.checked_callee _ _ _ _ _ _ Cu En)o z Run).
Qed.
(* buffer_read writes only [out,out+size): with that span at or below rec every protected frame cell is kept. *)


(* A local fixed along the intra-procedural reach. *)
Fixpoint nobind(k:varname)(p:prog 64):bool:=match p with
| Dec x _ _ b|DecCall x _ _ _ b=>negb(bool_decide(k=x)) && nobind k b
| While _ b=>nobind k b
| Seq a b|If _ a b=>nobind k a && nobind k b
| panLang.Call(Some(_,Some(_,(_,h))))_ _=>nobind k h
| _=>true end.
Lemma lk_child {F} k p(s:state 64 F) q u:keeps_local k p && nobind k p=true ->lchild p s q u ->
keeps_local k q && nobind k q=true /\FLOOKUP(locals u)k=FLOOKUP(locals s)k.
Proof.
intros A L;destruct L;cbn[keeps_local nobind]in A;repeat rewrite andb_true_iff in A.
- split;[apply andb_true_iff;tauto|apply set_var_key;intro Q;subst;destruct A as(_ & N & _);rewrite bool_decide_eq_true_2 in N by reflexivity;discriminate N].
- split;[apply andb_true_iff;tauto|reflexivity].
- split;[apply andb_true_iff;tauto|exact(keeps_local_sound k(p,s)(proj1(proj1 A))None u H(or_introl eq_refl))].
- split;[destruct(negb _);apply andb_true_iff;tauto|reflexivity].
- split;[apply andb_true_iff;tauto|reflexivity].
- split;[cbn[keeps_local nobind];apply andb_true_iff;tauto|].
exact(keeps_local_sound k(p,dec_clock s)(proj1 A)r u H2 ltac:(destruct H3 as[-> | ->];[left|right;right];reflexivity)).
- destruct dst as[[[|] nm]|];cbn[keeps_local nobind]in A;repeat rewrite andb_true_iff in A;
(split;[apply andb_true_iff;tauto|]);rewrite set_var_key;try reflexivity;
intro Q;subst;decompose[and]A;
match goal with H:negb(bool_decide(@eq _ ?x0 ?x0))=true |- _=>rewrite bool_decide_eq_true_2 in H by reflexivity;discriminate H end.
- split;[apply andb_true_iff;tauto|].
rewrite set_var_key;[reflexivity|intro Q;subst;destruct A as(_ & N & _);rewrite bool_decide_eq_true_2 in N by reflexivity;discriminate N].
Qed.
Lemma lreach_lkeep {F} k root(e:state 64 F) q u:keeps_local k root && nobind k root=true ->lreach root e q u ->FLOOKUP(locals u)k=FLOOKUP(locals e)k.
Proof.
intros A R;enough(H:keeps_local k q && nobind k q=true /\FLOOKUP(locals u)k=FLOOKUP(locals e)k)by exact(proj2 H).
induction R as[|p s q u R IH L];[split;[exact A|reflexivity]|].
destruct IH as[Ap Gs];destruct(lk_child k p s q u Ap L)as[Aq Gu];split;[exact Aq|rewrite Gu;exact Gs].
Qed.
(* Every reached call site's argument list occurs syntactically in the root. *)
Fixpoint allcalls(f:funname)(p:prog 64):list(list(exp 64)):=match p with
| Dec _ _ _ b|While _ b=>allcalls f b
| Seq a b|If _ a b=>allcalls f a++allcalls f b
| DecCall _ _ g args b=>(if bool_decide(g=f) then [args] else [])++allcalls f b
| panLang.Call k g args=>(if bool_decide(g=f) then [args] else [])++match k with Some(_,Some(_,(_,h)))=>allcalls f h |_=>[] end
| _=>[] end.
Lemma allcalls_child {F} f p(s:state 64 F) q u:lchild p s q u ->forall x,In x(allcalls f q) ->In x(allcalls f p).
Proof.
destruct 1;intros y I;cbn[allcalls];rewrite ?in_app_iff;auto.
destruct(negb _);auto.
Qed.
Lemma allcalls_reach {F} f root(e:state 64 F) q u args:lreach root e q u ->calls_here q f args ->In args(allcalls f root).
Proof.
intros R Here;enough(H:forall x,In x(allcalls f q) ->In x(allcalls f root)).
{ apply H;destruct q;cbn[calls_here]in Here;try contradiction;destruct Here as[-> ->];cbn[allcalls];
rewrite bool_decide_eq_true_2 by reflexivity;apply in_or_app;left;left;reflexivity. }
clear Here;induction R as[|p s q u R IH L];[auto|intros x I;exact(IH x(allcalls_child f p s q u L x I))].
Qed.
Lemma mmap_nth {A B}(f:A->option B) xs ys k x:extra.OPT_MMAP f xs=Some ys ->nth_error xs k=Some x ->exists y,nth_error ys k=Some y /\f x=Some y.
Proof.
revert ys k;induction xs as[|x0 xs IH];intros ys k M N;[destruct k;discriminate N|].
cbn[extra.OPT_MMAP]in M;destruct(f x0)as[y0|]eqn:E0;[|discriminate M].
destruct(extra.OPT_MMAP f xs)as[ys'|]eqn:M';[|discriminate M];cbn in M;injection M as <-.
destruct k as[|k];cbn in N|-*;[injection N as <-;exists y0;auto|exact(IH ys' k eq_refl N)].
Qed.
(* buffer_read caller contract over its evaluated out (position 4) and size (position 3). *)




Lemma site_arg {F} f root(e u:state 64 F) q args k ex vs y:lreach root e q u ->calls_here q f args ->
map(fun a=>nth_error a k)(allcalls f root)=[Some ex] ->extra.OPT_MMAP(eval u)args=Some vs ->nth_error vs k=Some y ->eval u ex=Some y.
Proof.
intros R Here M Av Nv;pose proof(allcalls_reach f root e q u args R Here)as I.
apply in_map with(f:=fun a=>nth_error a k)in I;rewrite M in I;destruct I as[Nk|[]].
destruct(mmap_nth _ _ _ k ex Av(eq_sym Nk))as(y' & Ny & Ey);rewrite Nv in Ny;injection Ny as <-;exact Ey.
Qed.
(* buffer_read caller contracts at op_push (tmp=alloc(32), size=nbytes<=32) and op_calldataload (tmp=alloc(32), size 32). *)
End Qz101c.

Module Qz101d.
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
Import Qz3b7 Qz3ae Qz51.
Import Qz3b9 Qz3ba.
Import Qz3bb Qz3ca Qz29f.
Import Qz851 Qz19d Qz854 Qz853 Qz191.
Import Qz855 Qz3b8 Qz3bf Qz3bd.

Import Parameters.
Import Qz123 Qz2c8 Qz248 Qz3a2 Qz2ff.
Import Qz852.
Import Qz46 Qz1a3.

Import Qz319.
Import Qz100f Qz320 Qz46b Qz2f4 Qz3f2 Qz1d Qz31f.
Import Qz3f6 Qz358 Qz77 Qz93e Qzfb8 Qz101c.
Import Qz61f Qz3c8 Qz37e Qz3f7 Qz425 Qz61 Qz427 Qz5f.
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
excludes_site(disallowed_parent m pm)(fun _=>true)Qz1d.entry_call=true /\m Qz1d.entry_call=false.




Lemma back_step {F} m pm(start s:state 64 F) q:back_props m pm ->code start=guest_table ->
reached Qz1d.entry_call start q s ->m q=true ->
exists p x,reached Qz1d.entry_call start p x /\child_run p x q s /\pm p=true.
Proof.
intros(Dc & Pa & Ex & Rm)C At M.
destruct(reached_incoming m pm(fun _=>false)Dc Pa Qz1d.entry_call start s q C Ex Rm At M)
as(p & x & Rp & Ed & [Ok|(f & args & ls & rt & Bad & _)]);[exists p,x;auto|discriminate Bad].
Qed.
Lemma pin {F} m(start x:state 64 F) p t:code start=guest_table ->guest_sites m Qz1d.entry_call=[t] ->
reached Qz1d.entry_call start p x ->m p=true ->p=t.
Proof. intros C G R M;pose proof(reached_selected m Qz1d.entry_call start x p C R M)as I;rewrite G in I;destruct I as[<-|[]];reflexivity. Qed.




(* Composition with the ready walk. ready_choice_sites is ReadyWalkCertificate.ready_finish_sites without the premise that
   the finish call returns normally; readiness is a property of the choice state, and a reached finish entry need not
   return. choice_walks is the packed frame stack at reached choice states. *)
End Qz101d.

Module Qz101e.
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
Import Qz15f Qz63 Qza6 Qz5f Qz131 Qz37b Qz93 Qz17e Qz17 Qz37e.
Import Qz37c Qz61 Qz4c.
Import Qza1 Qz199.
Import Qza0 Qz4b Qz8b.
Import Parameters.
Import alist.
Import Qz37f Qz380 Qz381 Qz46 Qza1 Qz63 Qz3c.
Import Qz382.
Import Qz7e Qz1 Qz2 Qz3e Qz4d Qz60 Qz1b Qz385.
Import Qz386 Qz51 Qz52 Qzdb Qz387.
Import Qz388 Qz389 Qzca.
Import Qz38a Qz19d.
Import Qz7a Qz78 Qz1d9 Qz7b Qz32 Qz30f Qz304 Qz301 Qz17 Qzc Qzb Qz303.
Import Qz38b Qzba Qzce Qz7d Qz313 Qz263 Qz72 Qzbe Qz277 Qz77.
Import Qz1d Qz6e6 Qz726 Qz312 Qz71d.
Import Qz739.
Import Qz73a Qz3ba.
Import Qz3c8.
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
End Qz101e.

Module Qz101f.
Import Base Classical.
Import panLang.
Import panSem panProps.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit.
Import words.
Import Submission.
Import Qze9 Qz1d Qz3 Qz17 Qz5f Qz7e Qzf9 Qz230 Qz237 Qz23a Qz23e Qz23c.
Open Scope N_scope.
Import string.
Import mlstring.
Import finite_map.
Import Qz240 Qz23f Qz1c7 Qz241 Qz243 Qz233 Qz235 Qz5.
Import Qz244 Qz245 Qz278 Qz279.
Import Qz27a Qz27f.
Import Qz293 Qz292 Qz294 Qz28f Qz28a.
Import Qz295 Qz296.
Import Qz6df.
Import Qz6e0 Qz6e3.
Import Qz6e4 Qz27c Qz1a2.
Import Qz6e5 Qz2c1 Qzce.
Import Qz303 Qz313.
Import Qz236 Qz1ce Qz1df Qz22f.
Import HostMemory.
Import Qz1c5.
Import Qz6e6 Qz6e7 Qz6e8 Qz37c Qze8 Qz6ed.
Import Qz6ee Qz43a.
Import Qz6f4 Qz1 Qz6f5 Qz6f6 Qz289 Qz6e1.
Import Qz6fc Qz6fe Qz1ab Qz2d3 Qz2e1.
Import Qz2f3 Qz6ff Qz700.
Import Qz701 Qz71c.
Import Qz16a.
Import Qz73a.
Import Qz101e.
Definition scratch_traversal_root_quote:=full_root_calc fallback_set_price scratch_trie_root from_witness_work.
Definition scratch_traversal_root_price:=Eval vm_compute in match scratch_traversal_root_quote with Some n=>n|None=>0 end.
End Qz101f.

Module Qz1020.
Import Base Classical.
Import panLang.
Import panSem panProps.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit.
Import words.
Import Submission.
Import Qze9 Qz1d Qz3 Qz17 Qz5f Qz7e Qzf9 Qz230 Qz237 Qz23a Qz23e Qz23c.
Open Scope N_scope.
Import string.
Import mlstring.
Import finite_map.
Import Qz240 Qz23f Qz1c7 Qz241 Qz243 Qz233 Qz235 Qz5.
Import Qz244 Qz245 Qz278 Qz279.
Import Qz27a Qz27f.
Import Qz293 Qz292 Qz294 Qz28f Qz28a.
Import Qz295 Qz296.
Import Qz6df.
Import Qz6e0 Qz6e3.
Import Qz6e4 Qz27c Qz1a2.
Import Qz6e5 Qz2c1 Qzce.
Import Qz303 Qz313.
Import Qz236 Qz1ce Qz1df Qz22f.
Import HostMemory.
Import Qz1c5.
Import Qz6e6 Qz6e7 Qz6e8 Qz37c Qze8 Qz6ed.
Import Qz6ee Qz43a.
Import Qz6f4 Qz1 Qz6f5 Qz6f6 Qz289 Qz6e1.
Import Qz6fc Qz6fe Qz1ab Qz2d3 Qz2e1.
Import Qz2f3 Qz6ff Qz700.
Import Qz701 Qz71c.
Import Qz16a.
Import Qz312 Qz71d Qz73a Qz3ba.
Import Qz3c8 Qz101e Qz101f.
Import Qz828.
Section MappedInverseCertificate.
Variable rollback:prog 64->state 64 HostMemory->Prop.
Hypothesis priced:forall root start,rollback root start ->reached_budget root start (function_body guestFn_htab_truncate)(8+truncate_cost(2^64)).




Local Opaque sorted_bal_price capped_word_price scratch_traversal_root_price counted_access_price full_root_calc transaction_cost incorporation_work capped_message_price.




End MappedInverseCertificate.
End Qz1020.

Module Qz1021.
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
Import Qz3f5 Qz3f2 Qz3cb Qz5f.
Import Qz3f6.









Lemma walk_backedge {F} (s t:state 64 F):
child_run (While stack_guard rlp_walk) s (While stack_guard rlp_walk) t ->
trie_loop_on stack_guard s /\clock s<>0 /\evaluate(rlp_walk,dec_clock s)=(None,t).
Proof.
intro Edge;inversion Edge;subst;try discriminate.
destruct H6 as [->| ->].
- split;[eexists;split;eassumption|auto].
- exfalso;eapply(row_free_sound rlp_walk eq_refl F);eassumption.
Qed.
End Qz1021.

Module Qz1022.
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
Import Qz71f Qz726 Qz3b6 Qz1d Qz3ba.
Import alist.
Import Qz851 Qz19d.
Local Opaque guest_table.
Import Qz852.
Import Qz191.
Import Qz3d1 Qz3d0.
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
End Qz1022.

Module Qz1023.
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
Import Qz71f Qz726 Qz3b6 Qz1d Qz3ba.
Import alist.
Import Qz851 Qz19d.
Local Opaque guest_table.
Import Qz852.
Import Qz191.
Import Qz3d1 Qz3d0 Qz1022 Qz313 Qz3c8 Qz5f.
Local Opaque guest_table.
Section Transfers.
Context {F:Type} (post:state 64 F->Prop) (start:state 64 F).
Hypothesis finish:forall st,reached Qz1d.entry_call start (function_body guestFn__node_rlp_fill) st ->
walk_path_post post (function_body guestFn__node_rlp_fill) st.
Definition spine_fact p s:=walk_spine p=true /\walk_path_post post p s.
Lemma off_spine p s:has_walk_tail p=false ->spine_fact p s.
Proof. intro H;exact(conj(clean_walk_spine p H)(clean_buffer_post post p s H)). Qed.
Lemma enter_spine s f args b ls rt:code s=guest_table ->Qz7e.entry_call s f args b ls rt ->
reached Qz1d.entry_call start b(set_locals ls(dec_clock s)) ->spine_fact b(set_locals ls(dec_clock s)).
Proof.
intros C (vs & _ & L & _) R;unfold lookup_code in L;rewrite C in L.
destruct(FLOOKUP guest_table f) as [[ps [p sh]]|] eqn:D;[|discriminate L].
destruct(_ && _)%bool in L;[injection L as <- _ _|discriminate L];destruct(proj1(andb_true_iff _ _)(all_spines _ _ _ _ D)) as [Name Sp].
split;[exact Sp|destruct(has_walk_tail p) eqn:Has;[|exact(clean_buffer_post post _ _ Has)]].
cbn in Name;apply bool_decide_spec in Name;subst f;rewrite decl_node_rlp_fill in D;injection D as _ <- _;apply finish,R.
Qed.
Theorem every_spine_post p s:code start=guest_table ->reached Qz1d.entry_call start p s ->spine_fact p s.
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
Theorem at_guest_walk_tail s:code start=guest_table ->reached Qz1d.entry_call start fill_loop_tail s ->post s.
Proof. intros C Site;exact(proj2(every_spine_post _ _ C Site) s (at_mark marks_walk_tail fill_loop_tail s eq_refl)). Qed.
End Transfers.

Import Qz2ff.
Theorem installed_walk_tail {F} (start s:state 64 F): mapped start ->
(forall st,reached Qz1d.entry_call start (function_body guestFn__node_rlp_fill) st ->
guest_arenas st) ->
reached Qz1d.entry_call start fill_loop_tail s ->guest_arenas s /\exists q,packed_walk s q [q].
Proof.
intros M Sites Visit;eapply(at_guest_walk_tail (fun st=>guest_arenas st /\exists q,packed_walk st q [q]) start);[|exact(proj1 M)|exact Visit].
intros st R dest Path;destruct(first_fill_path st dest (path_mapped _ _ _ _ M R) (Sites _ R) Path) as (A & q & node & Stack & _);split;[exact A|exists q;exact Stack].
Qed.
End Qz1023.

Module Qz1024.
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
Import Qz71f Qz726 Qz3b6 Qz1d Qz3ba.
Import alist.
Import Qz851 Qz19d.
Local Opaque guest_table.
Import Qz852.
Import Qz191.
Import Qz3d1 Qz3d0.
Import Qz1021 Qz1023.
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
End Qz1024.

Module Qz1025.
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
Import Qz71f Qz726 Qz3b6 Qz1d Qz3ba.
Import alist.
Import Qz851 Qz19d.
Local Opaque guest_table.
Import Qz852.
Import Qz191.
Import Qz3d1.

Import Qz1024 Qz1023 Qz1021 Qz3c8 Qz3f6 Qz3d0 Qz5f.
Lemma parent_at_call {F} (s:state 64 F) name args b ls rt:code s=guest_table ->
Qz7e.entry_call s name args b ls rt ->valid_parents b /\looks_like_walk b=false.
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
reached Qz1d.entry_call start p s ->valid_parents p.
Proof.
intros C Site;induction Site;[intros q []|].
exact(proj1(live_walk_edge _ _ _ _ (path_code _ _ C _ _ Site) IHSite H)).
Qed.
Import Qz2ff Qz3ce.
Definition healthy_walk {F} (s:state 64 F):=guest_arenas s /\exists sp frames,packed_walk s sp frames.
Definition fill_entry_arenas {F} (start:state 64 F):=
forall st,reached Qz1d.entry_call start (function_body guestFn__node_rlp_fill) st ->guest_arenas st.

Lemma installed_first_entry {F} (start s u:state 64 F) p:mapped start ->fill_entry_arenas start ->
p<>While stack_guard rlp_walk ->reached Qz1d.entry_call start p s ->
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
preserved_finish_links Qz1d.entry_call start ->reached Qz1d.entry_call start (While stack_guard rlp_walk) s ->healthy_walk s.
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
preserved_finish_links Qz1d.entry_call start ->scratch_walk_sites Qz1d.entry_call start.
Proof.
intros M Init Protect;split.
- intros s Visit _;exact(proj2(every_walk_layout start s M Init Protect Visit)).
- intros s t sp frames Visit Map Stack On Clock Run _.
exact(packed_guard_move _ _ _ _ _ _ Visit Map (proj1(every_walk_layout start s M Init Protect Visit)) Stack On Clock Protect Run).
Qed.
End Qz1025.

Module Qz1026.
Import Base Classical.
Import panLang.
Import panSem panProps.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit.
Import words.
Import Submission.
Import Qze9 Qz1d Qz3 Qz17 Qz5f Qz7e Qzf9 Qz230 Qz237 Qz23a Qz23e Qz23c.
Open Scope N_scope.
Import string.
Import mlstring.
Import finite_map.
Import Qz240 Qz23f Qz1c7 Qz241 Qz243 Qz233 Qz235 Qz5.
Import Qz244 Qz245 Qz278 Qz279.
Import Qz27a Qz27f.
Import Qz293 Qz292 Qz294 Qz28f Qz28a.
Import Qz295 Qz296.
Import Qz6df.
Import Qz6e0 Qz6e3.
Import Qz6e4 Qz27c Qz1a2.
Import Qz6e5 Qz2c1 Qzce.
Import Qz303 Qz313.
Import Qz236 Qz1ce Qz1df Qz22f.
Import HostMemory.
Import Qz1c5.
Import Qz6e6 Qz6e7 Qz6e8 Qz37c Qze8 Qz6ed.
Import Qz6ee Qz43a.
Import Qz6f4 Qz1 Qz6f5 Qz6f6 Qz289 Qz6e1.
Import Qz6fc Qz6fe Qz1ab Qz2d3 Qz2e1.
Import Qz2f3 Qz6ff Qz700.
Import Qz701 Qz71c.
Import Qz16a.
Import Qz312 Qz71d Qz73a Qz3ba.
Import Qz3c8 Qz101e Qz101f.
Import Qz828.
Import Qz1020 Qz1025 Qz3f6 Qz22.
Import Qz3f3 Qz423 Qz426 Qz2ff Qz3f2 Qz3c.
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
End Qz1026.

Module Qz1027.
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
Import Qz3b7 Qz3ae Qz51.
Import Qz3b9 Qz3ba.
Import Qz3bb Qz3ca Qz29f.
Import Qz851 Qz19d Qz854 Qz853 Qz191.
Import Qz855 Qz3b8 Qz3bf Qz3bd.

Import Parameters.
Import Qz123 Qz2c8 Qz248 Qz3a2 Qz2ff.
Import Qz852.
Import Qz46 Qz1a3.

Import Qz319.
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
Import Qz7f Qz1a3.
Import Qz5 Qz3 Qz1 Qz2a0 Qz17 Qza4 Qz3b1 Qz3b5 Qza17 Qz3ac Qz3ab Qz63 Qz2a6 Qz46 Qz195 Qz60.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qzb29 Qzb28 Qzb31 Qzb2d Qzb30 Qz436 Qzdb Qz3d Qz7 Qz1b Qz4b.
Import Qzb32 Qz7f9 Qz465 Qz3e.

Import Qzb7f Qz162 Qzb42 Qz3c Qz3cc Qz3f5.
Import Qz101d Qzb82 Qzb81 Qzb6d Qzb61 Qzb6c Qzb80 Qzb7b Qzb70 Qz921 Qzb58 Qz400 Qz7a Qz3cb Qz1026 Qz42a Qz3c8 Qz5f Qz61 Qz37e Qz3f1 Qz29f Qz8d4 Qz93e Qz17.
Import Qz2a5 ProtectedGlobal Qz51 Qzb Qz3ce Qz1021 Qz303.
Import Qz320 Qz46b Qz2f4 Qz3f2 Qz1d Qz31f Qz3f6 Qz77 Qz7e.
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
Local Example site_checks2:guest_sites mS Qz1d.entry_call=[scan_seq] /\guest_sites mF Qz1d.entry_call=[found_dec] /\
guest_sites mCh Qz1d.entry_call=[child_dec] /\guest_sites mK Qz1d.entry_call=[k_dec] /\
guest_sites mR Qz1d.entry_call=[rlp_walk] /\guest_sites mL Qz1d.entry_call=[walk_loop].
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
End Qz1027.

Module Qz1028.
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
Import Qz3cd.
Local Lemma normal_sequence {F} a b (s u t:state 64 F):evaluate(a,s)=(None,u) ->evaluate(b,u)=(None,t) ->evaluate(Seq a b,s)=(None,t).
Proof. intros H B;rewrite evaluate_eqn;cbn [evaluate_body];rewrite fix_clock_evaluate,H;exact B. Qed.
Import Qz7e Qzb3f Qz82e Qz3d0 Qz347 Qz465 Qz2a0 Qz3ac.
Import Qz3ce Qz2a8 Qz40a Qz17 Qz1a3 Qzb40 Qz5f Qz778 Qz1d.
Import Qz42a Qz42d Qzb53.
Import Qzb65 Qzb61 Qz162 Qz8d4 Qz436.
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
Import Qz7f Qz1a3.
Import Qz5 Qz3 Qz1 Qz2a0 Qz17 Qza4 Qz3b1 Qz3b5 Qza17 Qz3ac Qz3ab Qz63 Qz2a6 Qz46 Qz195 Qz60.
Import Qzb29 Qzb28 Qzb31 Qzb2d Qzb30 Qzdb Qz29f Qz3d Qz7 Qz1b Qz4b.
Import Qzb32 Qz7f9 Qz465 Qz3e.
Import Qzb54 Qzb5a Qzb5b Qzb58 Qz921 Qz162 Qz400 Qz5f Qz3c8 Qz3f6 Qz3cd Qz42a Qz7e Qz1c8 Qz797 Qz89f Qz3f2 Qzb53 Qz436.
Import Parameters.
Import Qzb66 Qzb6d Qzb61 Qz8d4.
Import Qz1027 Qz101d Qz320 Qz46b Qz3d0 Qz3cd Qzb65 Qzb5c Qzb3f Qz3ce Qzb83 Qzb5b Qzb5a Qzb58 Qz5eb Qz7e Qz1d Qz31f Qz100e Qzb85 Qzb64 Qz1c8 Qz1026.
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
Local Example first_sites:guest_sites gLT Qz1d.entry_call=[fill_loop_tail] /\guest_sites gTop Qz1d.entry_call=[top_dec] /\
guest_sites gR3 Qz1d.entry_call=[rb3] /\guest_sites gR2 Qz1d.entry_call=[rb2] /\guest_sites gR1 Qz1d.entry_call=[rb1] /\
guest_sites gR0 Qz1d.entry_call=[root_body] /\guest_sites gFr Qz1d.entry_call=[fr_dec] /\guest_sites gMk Qz1d.entry_call=[FB] /\
guest_sites sBad Qz1d.entry_call=[].
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma no_loop_body {F}(s:state 64 F) f args ls rt:code s=guest_table ->Qz7e.entry_call s f args walk_loop ls rt ->False.
Proof.
intros C En;destruct first_checks as(_ & _ & _ & _ & _ & _ & _ & DcL).
pose proof(marked_call_origin mL(fun _=>false)DcL s f args walk_loop ls rt C En eq_refl)as Bad;discriminate Bad.
Qed.
(* Only fill_loop_tail enters the loop through a normal edge. *)
Lemma first_edge {F}(start s u:state 64 F) p:code start=guest_table ->p<>walk_loop ->
reached Qz1d.entry_call start p s ->child_run p s walk_loop u ->p=fill_loop_tail /\u=s.
Proof.
intros C Other Rp Edge;destruct first_checks as(_ & _ & _ & _ & _ & _ & _ & DcL);destruct first_sites as(S1 & _ & _ & _ & _ & _ & _ & _ & SB).
inversion Edge;subst.
all:try solve[exfalso;pose proof(reached_selected sBad _ _ _ _ C Rp ltac:(vm_compute;reflexivity))as I;rewrite SB in I;exact I].
all:try solve[exfalso;match goal with En:Qz7e.entry_call _ _ _ _ _ _ |- _=>
pose proof(marked_call_origin mL(fun _=>false)DcL _ _ _ _ _ _(path_code _ _ C _ _ Rp)En ltac:(vm_compute;reflexivity))as Bad;discriminate Bad end].
all:try solve[exfalso;apply Other;assumption].
all:try solve[split;[exact(pin _ _ _ _ _ C S1 Rp ltac:(vm_compute;reflexivity))|reflexivity]].
all:try solve[exfalso;match goal with H:(if ?c then _ else _)=walk_loop |- _=>destruct c;subst end;
pose proof(reached_selected sBad _ _ _ _ C Rp ltac:(cbn[sBad];apply Bool.orb_true_iff;first[left;vm_compute;reflexivity|right;vm_compute;reflexivity]))as I;
rewrite SB in I;exact I].
all:try solve[exfalso;apply Other;reflexivity].
all:exfalso;match goal with Rx:reached _ _ _ ?x,En:Qz7e.entry_call ?x _ _ _ _ _ |- _=>exact(no_loop_body _ _ _ _ _(Qz19d.path_code _ _ C _ _ Rx)En) end.
Qed.




(* The reached-choice producer: typed fill entries give measured finish data at every reached walk choice. *)
End Qz1028.

Module Qz1029.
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
Import Qz3cd.
Local Lemma normal_sequence {F} a b (s u t:state 64 F):evaluate(a,s)=(None,u) ->evaluate(b,u)=(None,t) ->evaluate(Seq a b,s)=(None,t).
Proof. intros H B;rewrite evaluate_eqn;cbn [evaluate_body];rewrite fix_clock_evaluate,H;exact B. Qed.
Import Qz7e Qzb3f Qz82e Qz3d0 Qz347 Qz465 Qz2a0 Qz3ac.
Import Qz3ce Qz2a8 Qz40a Qz17 Qz1a3 Qzb40 Qz5f Qz778 Qz1d.
Import Qz42a Qz42d Qzb53.
Import Qzb65 Qzb61 Qz162 Qz8d4 Qz436.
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
Import Qz7f Qz1a3.
Import Qz5 Qz3 Qz1 Qz2a0 Qz17 Qza4 Qz3b1 Qz3b5 Qza17 Qz3ac Qz3ab Qz63 Qz2a6 Qz46 Qz195 Qz60.
Import Qzb29 Qzb28 Qzb31 Qzb2d Qzb30 Qzdb Qz29f Qz3d Qz7 Qz1b Qz4b.
Import Qzb32 Qz7f9 Qz465 Qz3e.
Import Qzb54 Qzb5a Qzb5b Qzb58 Qz921 Qz162 Qz400 Qz5f Qz3c8 Qz3f6 Qz3cd Qz42a Qz7e Qz1c8 Qz797 Qz89f Qz3f2 Qzb53 Qz436.
Import Parameters.
Import Qzb66 Qzb6d Qzb61 Qz8d4.
Import Qz320 Qz46b Qz3d0 Qz3cd Qzb65 Qzb5c Qzb3f Qz3ce Qzb83 Qzb5b Qzb5a Qzb58 Qz5eb Qz7e Qz1d Qz31f Qz100e Qzb85 Qzb64 Qz1c8 Qz1026.
Import Qz3cb Qz101d Qz1027 Qz1028.
Local Example first_checks:back_props gLT gTop /\back_props gTop gR3 /\back_props gR3 gR2 /\back_props gR2 gR1 /\back_props gR1 gR0 /\
back_props gR0 gFr /\back_props gFr gMk /\forallb(declaration_origin mL(fun _=>false))(functions guestAst)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Local Example first_sites:guest_sites gLT Qz1d.entry_call=[fill_loop_tail] /\guest_sites gTop Qz1d.entry_call=[top_dec] /\
guest_sites gR3 Qz1d.entry_call=[rb3] /\guest_sites gR2 Qz1d.entry_call=[rb2] /\guest_sites gR1 Qz1d.entry_call=[rb1] /\
guest_sites gR0 Qz1d.entry_call=[root_body] /\guest_sites gFr Qz1d.entry_call=[fr_dec] /\guest_sites gMk Qz1d.entry_call=[FB] /\
guest_sites sBad Qz1d.entry_call=[].
Proof. vm_compute;repeat split;reflexivity. Qed.
Local Example back_checks2:back_props mW mS /\back_props mS mF /\back_props mF mCh /\back_props mCh mK /\back_props mK mR /\back_props mR mL.
Proof. vm_compute;repeat split;reflexivity. Qed.
Local Example site_checks2:guest_sites mS Qz1d.entry_call=[scan_seq] /\guest_sites mF Qz1d.entry_call=[found_dec] /\
guest_sites mCh Qz1d.entry_call=[child_dec] /\guest_sites mK Qz1d.entry_call=[k_dec] /\
guest_sites mR Qz1d.entry_call=[rlp_walk] /\guest_sites mL Qz1d.entry_call=[walk_loop].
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
Theorem choice_path {F}(start u:state 64 F):code start=guest_table ->reached Qz1d.entry_call start walk_choice u ->
exists w vnd vk,reached Qz1d.entry_call start walk_loop w /\eval(dec_clock w)nd_read=Some vnd /\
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
Definition fill_setup_all {F}(start:state 64 F):=forall e,reached Qz1d.entry_call start FB e ->
mapped e /\guest_arenas e /\keccak_scratch_layout e sponge_state_address sponge_pad_address sponge_frontier.
Definition typed_root_entry {F}(e:state 64 F):=exists h node,has_word e(strlit "node")node /\typed_encoding_root e h node.
End Qz1029.

Module Qz102a.
Import Base Classical.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qz19d Qz101c Qz3 Qz5 Qz7e Qz31f Qz100d Qz1d.

Definition calls_from f (d:funname*(list(varname*shape)*(prog 64*shape))) :=
match allcalls f (fst(snd(snd d))) with []=>[]|_=>[fst d] end.
Definition guest_callers f:=flat_map(calls_from f)(functions guestAst).

Lemma calling_declaration fs g ps b rt f args:
FLOOKUP(FUPDATE_LIST FEMPTY fs)g=Some(ps,(b,rt)) ->In args(allcalls f b) ->In g(flat_map(calls_from f)fs).
Proof.
intros D Site;rewrite FLOOKUP_FUPDATE_LIST in D.
destruct(ALOOKUP _ _)as[v|]eqn:V;[|discriminate];injection D as ->.
apply ALOOKUP_In in V;apply List.in_rev in V.
apply in_flat_map;exists(g,(ps,(b,rt)));split;[exact V|].
unfold calls_from;cbn[fst snd];destruct(allcalls f b);[contradiction|now left].
Qed.

Local Opaque guestAst.
Theorem unique_guest_caller {F} root(start caller:state 64 F) q f args g params body result:
code start=guest_table ->allcalls f root=[] ->guest_callers f=[g] ->
FLOOKUP guest_table g=Some(params,(body,result)) ->
reached root start q caller ->calls_here q f args ->
exists site before xs ls,reached root start site before /\calls_here site g xs /\
Qz7e.entry_call before g xs body ls result /\lreach body(set_locals ls(dec_clock before))q caller.
Proof.
intros C Init Only Decl At Here.
destruct(activation_split _ _ _ _ At)as[Local|(p & s & name & xs & b & ls & rt & Path & Call & Enter & Local)].
{ pose proof(allcalls_reach _ _ _ _ _ _ Local Here)as I;now rewrite Init in I. }
pose proof Enter as(vs & _ & L & _);unfold lookup_code in L;rewrite(path_code _ _ C _ _ Path)in L.
destruct(FLOOKUP guest_table name)as[[ps [pc sh]]|]eqn:D;[|discriminate].
destruct(_ && _)%bool in L;[injection L as <- _ <-|discriminate].
assert(DF:FLOOKUP(FUPDATE_LIST FEMPTY (functions guestAst))name=Some(ps,(pc,sh))) by exact D.
pose proof(calling_declaration (functions guestAst) _ _ _ _ _ _ DF (allcalls_reach _ _ _ _ _ _ Local Here))as Member.
change(In name(guest_callers f))in Member;rewrite Only in Member;destruct Member as[Eq|[]];subst name;rewrite Decl in D;injection D as <- <- <-.
exists p,s,xs,ls;auto.
Qed.

Example reflected_fill_callers:
guest_callers(strlit "_node_rlp_fill")=[strlit "node_rlp"] /\
guest_callers(strlit "node_rlp")=[strlit "node_hash"] /\
guest_callers(strlit "node_hash")=[strlit "mpt_root"].
Proof. vm_compute;repeat split;reflexivity. Qed.

Local Abbreviation rlp_name:=(strlit "node_rlp").
Local Abbreviation hash_name:=(strlit "node_hash").
Local Abbreviation root_name:=(strlit "mpt_root").
Local Abbreviation fill_name:=(strlit "_node_rlp_fill").
Example wrapper_decls:
FLOOKUP guest_table rlp_name=Some([(strlit "node",One)],(function_body guestFn_node_rlp,Comb[One;One])) /\
FLOOKUP guest_table hash_name=Some([(strlit "node",One)],(function_body guestFn_node_hash,One)) /\
FLOOKUP guest_table root_name=Some([(strlit "m",One);(strlit "out",One)],(function_body guestFn_mpt_root,One)).
Proof. vm_compute;repeat split;reflexivity. Qed.

Theorem fill_call_root_chain {F}(start caller:state 64 F) q args:
code start=guest_table ->reached Qz1d.entry_call start q caller ->calls_here q fill_name args ->
exists root_entry hash_site hash_caller hash_args hash_locals
rlp_site rlp_caller rlp_args rlp_locals,
reached Qz1d.entry_call start(function_body guestFn_mpt_root)root_entry /\
lreach(function_body guestFn_mpt_root)root_entry hash_site hash_caller /\
calls_here hash_site hash_name hash_args /\
Qz7e.entry_call hash_caller hash_name hash_args(function_body guestFn_node_hash)hash_locals One /\
lreach(function_body guestFn_node_hash)(set_locals hash_locals(dec_clock hash_caller))rlp_site rlp_caller /\
calls_here rlp_site rlp_name rlp_args /\
Qz7e.entry_call rlp_caller rlp_name rlp_args(function_body guestFn_node_rlp)rlp_locals (Comb[One;One]) /\
lreach(function_body guestFn_node_rlp)(set_locals rlp_locals(dec_clock rlp_caller))q caller.
Proof.
intros C At Here;destruct reflected_fill_callers as(R & H & T);destruct wrapper_decls as(DR & DH & DT).
destruct(unique_guest_caller Qz1d.entry_call start caller q fill_name args _ _ _ _ C eq_refl R DR At Here)
as(r & v & ra & rl & AR & CR & ER & LR).
destruct(unique_guest_caller Qz1d.entry_call start v r rlp_name ra _ _ _ _ C eq_refl H DH AR CR)
as(h & u & ha & hl & AH & CH & EH & LH).
destruct(unique_guest_caller Qz1d.entry_call start u h hash_name ha _ _ _ _ C eq_refl T DT AH CH)
as(p & z & xs & ls & AP & CP & EP & LP).
exists(set_locals ls(dec_clock z)),h,u,ha,hl,r,v,ra,rl.
split;[|auto 8].
refine(reached_child _ _ _ _ _ _ AP _).
destruct p;cbn[calls_here]in CP;try contradiction;destruct CP as[-> ->];
first[eapply called_run;exact EP|eapply bound_run;exact EP].
Qed.
End Qz102a.

Module Qz102b.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import asm.
Import Ast.
Import Qzc21 Qzb78 Qz5 Qz3 Qz1 Qz346 Qz29f Qz684 Qz2f9.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Lemma passed_zero_test {F}(s:state 64 F) e:
eval s(Cmp Equal e(panLang.Const(n2w 0)))=Some(ValWord(n2w 0)) ->
exists w,eval s e=Some(ValWord w) /\w<>n2w 0.
Proof.
cbn[eval];destruct(eval s e)as[[[w]| |]|];try discriminate;intros Test.
exists w;split;[reflexivity|intros ->;discriminate Test].
Qed.
Lemma passed_nonzero_test {F}(s:state 64 F) e:
eval s(Cmp NotEqual e(panLang.Const(n2w 0)))=Some(ValWord(n2w 0)) ->
eval s e=Some(ValWord(n2w 0)).
Proof.
cbn[eval];destruct(eval s e)as[[[w]| |]|];try discriminate;cbn[ValWord word_cmp].
destruct(bool_decide(w=n2w 0))eqn:Z;[apply bool_decide_spec in Z;now subst|discriminate].
Qed.
Theorem selected_child_fields {F}(s t:state 64 F) child ret:
has_word s(strlit "child")child ->ret<>ValWord(n2w 0) ->
evaluate(function_body guestFn__node_needs_rlp,s)=(Some(panSem.Return ret),t) ->
child<>n2w 0 /\memaddrs s child /\memory s child<>panSem.Word(n2w 0) /\
memaddrs s(child+n2w 8)%w /\memory s(child+n2w 8)%w=panSem.Word(n2w 0).
Proof.
intros Child Non Run.
destruct(passing_zero_return_guard _ _ _ _ _ Non Run)as(G1 & Rest).
destruct(passing_zero_return_guard _ _ _ _ _ Non Rest)as(G2 & Last).
destruct(passing_zero_return_guard _ _ _ _ _ Non Last)as(G3 & _).
destruct(passed_zero_test _ _ G1)as(c & Read & C);change(has_word s(strlit "child")c)in Read.
unfold has_word in Read;rewrite Child in Read;injection Read as <-.
destruct(passed_zero_test _ _ G2)as(tag & Read & NZ).
destruct(loaded_value_address _ _ _ Read)as(a & Addr & Dom & Value).
change(eval s(increment(strlit "child")(n2w 0))=Some(ValWord a))in Addr.
rewrite(increment_eval s _ _ (n2w 0) Child),(proj1 WORD_ADD_0)in Addr;injection Addr as <-.
destruct(loaded_value_address _ _ _ (passed_nonzero_test _ _ G3))as(b & B & Bd & Cell).
change(eval s(increment(strlit "child")(n2w 8))=Some(ValWord b))in B.
rewrite(increment_eval s _ _ (n2w 8) Child)in B;injection B as <-.
split;[exact C|split;[exact Dom|split;[rewrite Value;congruence|auto]]].
Qed.

Theorem found_child_fields {F}(s t:state 64 F) child found:
code s=guest_table ->has_word s(strlit "child")child ->evaluate(scan_needs_call,s)=(None,t) ->
has_word t(strlit "found")found ->found<>n2w 0 ->
child<>n2w 0 /\memaddrs s child /\memory s child<>panSem.Word(n2w 0) /\
memaddrs s(child+n2w 8)%w /\memory s(child+n2w 8)%w=panSem.Word(n2w 0).
Proof.
intros C Ch Run Fd Non.
destruct(returning_local_call s t (Some(strlit "found")) _ _ Run)
as(pc & ls & sh & ret & u & (vs & A & L & _) & Body & _ & Loc).
cbn[extra.OPT_MMAP eval]in A;rewrite Ch in A;injection A as <-.
rewrite C in L;assert(D:FLOOKUP guest_table(strlit "_node_needs_rlp")=Some([(strlit "child",One)],(function_body guestFn__node_needs_rlp,One)))by(vm_compute;reflexivity).
destruct(unary_entry_value _ _ _ _ _ _ _ _ D L)as(m & [= <-] & Arg & ->).
unfold has_word in Fd;rewrite Loc in Fd;cbn[restored_bindings]in Fd;rewrite FLOOKUP_UPDATE in Fd;injection Fd as ->.
apply(selected_child_fields (set_locals ls(dec_clock s)) u child (ValWord found));[exact Arg|intro Eq;apply Non;now injection Eq|exact Body].
Qed.
End Qz102b.

Module Qz102c.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qz101c Qz3 Qz5 Qz7e Qz31f Qz100d Qz1d Qz1017 Qz100e Qz3fb Qz9b Qz50 Qz1.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Local Lemma reach_after_early_return {F} g early tail (s u:state 64 F) q f args:
lreach(Seq(If g early panLang.Skip)tail)s q u ->calls_here q f args ->
ends_in_return early=true ->allcalls f (If g early panLang.Skip)=[] ->
eval s g=Some(ValWord(n2w 0)) /\lreach tail s q u.
Proof.
intros At Here Stops Empty;destruct(lreach_seq _ _ _ _ _ At)as[(-> & _)|[Inside|(v & Guard & Rest)]].
- contradiction.
- pose proof(allcalls_reach _ _ _ _ _ _ Inside Here)as I;now rewrite Empty in I.
- rewrite evaluate_eqn in Guard;cbn[evaluate_body]in Guard.
destruct(eval s g)as[[[w]| |]|]eqn:G;try discriminate Guard.
destruct(bool_decide(w=n2w 0))eqn:Z;cbn[negb]in Guard.
+ apply bool_decide_spec in Z;subst w;rewrite evaluate_eqn in Guard;injection Guard as <-;auto.
+ exfalso;exact(return_never_normal early Stops s v Guard).
Qed.

Local Lemma binding_call_state {F} k sh name xs tail (s u:state 64 F) q args:
lreach(DecCall k sh name xs tail)s q u ->calls_here q name args ->allcalls name tail=[] ->u=s /\args=xs.
Proof.
intros At Here Empty;destruct(lreach_deccall _ _ _ _ _ _ _ _ At)as[(-> & ->)|(b & ls & rt & val & z & _ & _ & _ & Inside)].
- destruct Here as[_ ->];auto.
- pose proof(allcalls_reach _ _ _ _ _ _ Inside Here)as I;now rewrite Empty in I.
Qed.

Theorem root_hash_prefix {F}(en caller:state 64 F) q args:
lreach(function_body guestFn_mpt_root)en q caller ->calls_here q(strlit "node_hash")args ->
exists v,eval en(panLang.Load One(increment(strlit "m")(n2w 0)))=Some v /\
caller=set_var(strlit "root")v en /\args=[Var Local(strlit "root")] /\v<>ValWord(n2w 0).
Proof.
intros At Here;cbn[function_body guestFn_mpt_root body]in At.
destruct(lreach_dec _ _ _ _ _ _ _ At)as[(-> & _)|(v & R & Tail)];[contradiction|].
destruct(reach_after_early_return _ _ _ _ _ _ _ _ Tail Here eq_refl eq_refl)as(G & ToHash).
destruct(binding_call_state _ _ _ _ _ _ _ _ _ ToHash Here eq_refl)as(S & A).
exists v;split;[exact R|split;[exact S|split;[exact A|]]].
intro Eq;subst v;cbn[eval set_var set_locals locals]in G;rewrite FLOOKUP_UPDATE in G;discriminate G.
Qed.

Import Qz102b.
Theorem hash_rlp_checked_prefix {F}(en caller:state 64 F) q args:
lreach(function_body guestFn_node_hash)en q caller ->calls_here q(strlit "node_rlp")args ->
eval en(panLang.Load One(increment(strlit "node")(n2w 24)))=Some(ValWord(n2w 0)) /\
caller=set_var(strlit "cached")(ValWord(n2w 0))en /\args=[Var Local(strlit "node")].
Proof.
intros At Here;cbn[function_body guestFn_node_hash body]in At.
destruct(lreach_dec _ _ _ _ _ _ _ At)as[(-> & _)|(v & R & Tail)];[contradiction|].
destruct(reach_after_early_return _ _ _ _ _ _ _ _ Tail Here eq_refl eq_refl)as(G & ToRlp).
pose proof(passed_nonzero_test _ _ G)as Zero.
cbn[eval set_var set_locals locals]in Zero;rewrite FLOOKUP_UPDATE in Zero;injection Zero as ->.
destruct(binding_call_state _ _ _ _ _ _ _ _ _ ToRlp Here eq_refl)as(S & A).
auto.
Qed.




Import Qza1.
Local Lemma mpt_guard_false {F} g args(s t:state 64 F):
code s=guest_table ->evaluate(If g(Call(Some(None,None))(strlit "mpt_fail")args)panLang.Skip,s)=(None,t) ->
eval s g=Some(ValWord(n2w 0)).
Proof.
intros C E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s g)as[[[w]| |]|]eqn:G;try discriminate E.
destruct(bool_decide(w=n2w 0))eqn:Z;cbn[negb]in E.
- apply bool_decide_spec in Z;now subst.
- exfalso;exact(mpt_fail_cannot_finish s t args None C E Logic.I).
Qed.

Theorem rlp_fill_checked_prefix {F}(en caller:state 64 F) q args:
code en=guest_table ->lreach(function_body guestFn_node_rlp)en q caller ->calls_here q(strlit "_node_rlp_fill")args ->
eval en(panLang.Load One(increment(strlit "node")(n2w 8)))=Some(ValWord(n2w 0)) /\
(exists tag,eval(set_var(strlit "cached")(ValWord(n2w 0))en)(panLang.Load One(increment(strlit "node")(n2w 0)))=Some(ValWord tag) /\ tag<>n2w 0) /\
caller=set_var(strlit "cached")(ValWord(n2w 0)) en /\args=[Var Local(strlit "node")].
Proof.
intros C At Here;cbn[function_body guestFn_node_rlp body]in At.
destruct(lreach_dec _ _ _ _ _ _ _ At)as[(-> & _)|(v & R & Tail)];[contradiction|].
destruct(reach_after_early_return _ _ _ _ _ _ _ _ Tail Here eq_refl eq_refl)as(G & ToCheck).
pose proof(passed_nonzero_test _ _ G)as Zero.
cbn[eval set_var set_locals locals]in Zero;rewrite FLOOKUP_UPDATE in Zero;injection Zero as ->.
destruct(lreach_seq _ _ _ _ _ ToCheck)as[(-> & _)|[Inside|(w & Guard & Rest)]];[contradiction| |].
{ pose proof(allcalls_reach _ _ _ _ _ _ Inside Here)as I;exact(False_rect _ I). }
pose proof(passed_zero_test _ _ (mpt_guard_false _ _ (set_var(strlit "cached")(ValWord(n2w 0))en) w C Guard))as Tag.
pose proof(mpt_fail_guard _ _ (set_var(strlit "cached")(ValWord(n2w 0)) en) _ C Guard)as ->.
destruct(lreach_seq _ _ _ _ _ Rest)as[(-> & _)|[Inside|(w & _ & End)]];[contradiction| |].
- destruct(lreach_first _ _ _ _ Inside)as[(-> & ->)|(b & u & Edge & _)];[|inversion Edge].
destruct Here as[_ ->];auto.
- pose proof(allcalls_reach _ _ _ _ _ _ End Here)as I;exact(False_rect _ I).
Qed.
End Qz102c.

Module Qz102d.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qz102a Qz102c Qz7e Qz31f Qz320 Qz2f4 Qz1d Qz3 Qz5 Qz19d Qz100d Qz1 Qz100e Qz29f Qzfb8 Qz346 Qz50.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Local Definition fill_marker(p:prog 64):bool:=
match p with DecCall _ One f [] (DecCall _ One g _ _) =>
bool_decide(f=strlit "scratch_mark") && bool_decide(g=strlit "scratch_alloc")
| _=>false end.
Local Definition fill_name(f:funname):bool:=bool_decide(f=strlit "_node_rlp_fill").
Local Example origin_checks:
forallb(declaration_origin fill_marker fill_name)(functions guestAst)=true /\
forallb(excluded_entry(disallowed_parent fill_marker(fun _=>false))(fun _=>true))(functions guestAst)=true /\
excludes_site(disallowed_parent fill_marker(fun _=>false))(fun _=>true)Qz1d.entry_call=true.
Proof. vm_compute;repeat split;reflexivity. Qed.

Local Lemma node_entry {F}(s:state 64 F) f body ls sh key node:
code s=guest_table ->
FLOOKUP guest_table f=Some([(strlit "node",One)],(body,sh)) ->
Qz7e.entry_call s f [Var Local key] body ls sh ->has_word s key node ->
has_word(set_locals ls(dec_clock s))(strlit "node")node.
Proof.
intros C Decl En Key;destruct(entry_locals _ _ _ _ _ _ _ _ _ [ValWord node] C Decl En
ltac:(cbn[extra.OPT_MMAP eval];now rewrite Key))as(_ & ->);reflexivity.
Qed.

Theorem reached_fill_cache_misses {F}(start en:state 64 F):
code start=guest_table ->reached Qz1d.entry_call start(function_body guestFn__node_rlp_fill)en ->
exists root h node,reached Qz1d.entry_call start(function_body guestFn_mpt_root)root /\
has_word root(strlit "m")h /\memaddrs root h /\memory root h=panSem.Word node /\
node<>n2w 0 /\has_word en(strlit "node")node /\state_frame en=state_frame root /\
memaddrs en node /\ memory en node<>panSem.Word(n2w 0) /\
memaddrs en(node+n2w 8)%w /\memory en(node+n2w 8)%w=panSem.Word(n2w 0) /\
memaddrs en(node+n2w 24)%w /\memory en(node+n2w 24)%w=panSem.Word(n2w 0).
Proof.
intros C At;destruct origin_checks as(D & P & X).
destruct(reached_incoming fill_marker(fun _=>false)fill_name D P _ start en _ C X eq_refl At eq_refl)
as(q & caller & Path & _ & [Bad|(f & args & ls & sh & Name & Here & Enter & ->)]);[discriminate Bad|].
unfold fill_name in Name;apply bool_decide_spec in Name;subst f.
destruct(fill_call_root_chain start caller q args C Path Here)
as(root & hsite & hc & hargs & hls & rsite & rc & rargs & rls & Root & HPath & HSite & HEnter & RPath & RSite & REnter & FPath).
destruct(root_hash_prefix _ _ _ _ HPath HSite)as(rv & Read & -> & -> & Nonzero).
destruct(scalar_load_word _ _ _ Read)as(node & ->).
destruct(loaded_value_address _ _ _ Read)as(addr & E & Mem & Value).
destruct(add_inputs _ _ _ _ E)as(h & z & H & Z & A);cbn[eval]in Z;injection Z as <-.
injection A as ->;rewrite(proj1 WORD_ADD_0)in Mem,Value.
pose proof(path_code _ _ C _ _ Root)as Code.
assert(Key:has_word(set_var(strlit "root")(ValWord node)root)(strlit "root")node) by reflexivity.
lazymatch type of HEnter with Qz7e.entry_call ?st _ _ _ _ _=>pose proof(node_entry st _ _ _ _ _ _ Code (proj1(proj2 wrapper_decls)) HEnter Key)as HashNode end.
destruct(hash_rlp_checked_prefix _ _ _ _ RPath RSite)as(Digest & -> & ->).
destruct(loaded_value_address _ _ _ Digest)as(address & A24 & D24 & V24).
lazymatch type of HashNode with has_word ?st _ _=>
change(eval st(increment(strlit "node")(n2w 24))=Some(ValWord address))in A24;
rewrite(increment_eval st _ _ (n2w 24) HashNode)in A24 end.
injection A24 as <-.
lazymatch type of FPath with lreach _ ?en0 _ _=>assert(RlpNode:has_word en0(strlit "node")node) end.
{ eapply node_entry;[exact Code|exact(proj1 wrapper_decls)|exact REnter|].
unfold has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact HashNode. }
lazymatch type of FPath with lreach _ ?st _ _=>destruct(rlp_fill_checked_prefix st _ _ _ Code FPath Here)as(Miss & (tag & Tag & NZ) & -> & ->) end.
destruct(loaded_value_address _ _ _ Miss)as(a & Ea & Da & Va).
destruct(loaded_value_address _ _ _ Tag)as(b & Eb & Db & Vb).
lazymatch type of RlpNode with has_word ?st _ _=>
change(eval st(increment(strlit "node")(n2w 8))=Some(ValWord a))in Ea;
rewrite(increment_eval st _ _ (n2w 8) RlpNode)in Ea;
assert(TNode:has_word(set_var(strlit "cached")(ValWord(n2w 0))st)(strlit "node")node)
by(unfold has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact RlpNode)
end.
lazymatch type of TNode with has_word ?st _ _=>
change(eval st(increment(strlit "node")(n2w 0))=Some(ValWord b))in Eb;
rewrite(increment_eval st _ _ (n2w 0) TNode),(proj1 WORD_ADD_0)in Eb end.
injection Ea as <-;injection Eb as <-.
assert(Fn:FLOOKUP guest_table(strlit "_node_rlp_fill")=Some([(strlit "node",One)],(function_body guestFn__node_rlp_fill,One)))
by(vm_compute;reflexivity).
pose proof Enter as(vs & _ & Look & _);unfold lookup_code in Look.
lazymatch type of Look with context[code ?st]=>change(code st)with(code root)in Look end.
rewrite Code,Fn in Look;destruct(_ && _)%bool in Look;[injection Look as _ Eq|discriminate].
subst sh.
exists root,h,node;refine(conj Root(conj H(conj Mem(conj Value(conj _ (conj _ (conj eq_refl (conj Db(conj _ (conj Da (conj Va (conj D24 V24)))))))))))).
- intros ->;apply Nonzero;reflexivity.
- eapply node_entry;[exact Code|exact Fn|exact Enter|].
unfold has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact RlpNode.
- intros Z;apply NZ.
assert(Eq:panSem.Word tag=panSem.Word(n2w 0))by exact(eq_trans(eq_sym Vb)Z).
now injection Eq.
Qed.

Theorem reached_fill_eligible_origin {F}(start en:state 64 F):
code start=guest_table ->reached Qz1d.entry_call start(function_body guestFn__node_rlp_fill)en ->
exists root h node,reached Qz1d.entry_call start(function_body guestFn_mpt_root)root /\
has_word root(strlit "m")h /\memaddrs root h /\memory root h=panSem.Word node /\
node<>n2w 0 /\has_word en(strlit "node")node /\state_frame en=state_frame root /\
memaddrs en node /\ memory en node<>panSem.Word(n2w 0) /\
memaddrs en(node+n2w 8)%w /\memory en(node+n2w 8)%w=panSem.Word(n2w 0).
Proof.
intros C At;destruct(reached_fill_cache_misses start en C At)
as(root & h & n & R & H & D & Read & NZ & N & Frame & T & Non & DC & Miss & _).
exists root,h,n;exact(conj R(conj H(conj D(conj Read(conj NZ(conj N(conj Frame(conj T(conj Non(conj DC Miss)))))))))).
Qed.

Theorem reached_fill_root_origin {F}(start en:state 64 F):
code start=guest_table ->reached Qz1d.entry_call start(function_body guestFn__node_rlp_fill)en ->
exists root h node,reached Qz1d.entry_call start(function_body guestFn_mpt_root)root /\
has_word root(strlit "m")h /\memaddrs root h /\memory root h=panSem.Word node /\
node<>n2w 0 /\has_word en(strlit "node")node /\state_frame en=state_frame root.
Proof.
intros C At;destruct(reached_fill_eligible_origin start en C At)as(root & h & node & Visit & Handle & D & Read & NZ & Nd & Frame & _).
exists root,h,node;exact(conj Visit(conj Handle(conj D(conj Read(conj NZ(conj Nd Frame)))))).
Qed.

Import Qzb87 Qzb85.
Corollary fill_origin_layout {F}(start en:state 64 F):
code start=guest_table ->reached Qz1d.entry_call start(function_body guestFn__node_rlp_fill)en ->
exists root h node,reached Qz1d.entry_call start(function_body guestFn_mpt_root)root /\
has_word root(strlit "m")h /\memaddrs root h /\memory root h=panSem.Word node /\node<>n2w 0 /\
has_word en(strlit "node")node /\state_frame en=state_frame root /\
(typed_root_handle root h ->typed_encoding_root en h node).
Proof.
intros C At;destruct(reached_fill_root_origin start en C At)
as(root & h & node & Visit & Handle & Domain & Cell & Live & Local & Frame).
exists root,h,node;split;[exact Visit|split;[exact Handle|split;[exact Domain|split;[exact Cell|split;[exact Live|split;[exact Local|split;[exact Frame|]]]]]]].
intros(hp & rootnode & nodes & kinds & Pool & Data & Read & Child).
rewrite Cell in Read;injection Read as <-;destruct Child as[Z|In];[contradiction|].
change(typed_encoding_root (state_frame en) h node);rewrite Frame.
exists hp,nodes,kinds;exact(conj Pool(conj Data In)).
Qed.

Example reflected_root_owners:
guest_callers(strlit "mpt_root")=[strlit "build_mpt_indexed";strlit "compute_state_root"].
Proof. vm_compute;reflexivity. Qed.

Theorem reached_fill_rlp_frame {F}(start en:state 64 F):
code start=guest_table ->reached Qz1d.entry_call start(function_body guestFn__node_rlp_fill)en ->
exists rlp,reached Qz1d.entry_call start(function_body guestFn_node_rlp)rlp /\state_frame en=state_frame rlp.
Proof.
intros C At;destruct origin_checks as(D & P & X).
destruct(reached_incoming fill_marker(fun _=>false)fill_name D P _ start en _ C X eq_refl At eq_refl)
as(q & u & Path & _ & [Bad|(f & args & ls & sh & Name & Here & Enter & ->)]);[discriminate Bad|].
apply bool_decide_spec in Name;subst f.
destruct(unique_guest_caller Qz1d.entry_call start u q (strlit "_node_rlp_fill") args _ _ _ _ C eq_refl
(proj1 reflected_fill_callers)(proj1 wrapper_decls) Path Here)as(p & s & xs & bindings & Earlier & Call & Act & Local).
set(rlp:=set_locals bindings(dec_clock s))in *.
assert(Visit:reached Qz1d.entry_call start(function_body guestFn_node_rlp)rlp).
{ refine(reached_child _ _ _ _ _ _ Earlier _);destruct p;cbn[calls_here]in Call;try contradiction;
destruct Call as[-> ->];first[eapply called_run;exact Act|eapply bound_run;exact Act]. }
destruct(rlp_fill_checked_prefix rlp _ _ _ (path_code _ _ C _ _ Visit) Local Here)as(_ & _ & -> & _).
exists rlp;exact(conj Visit eq_refl).
Qed.
End Qz102d.

Module Qz102e.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qz102a Qz102d Qz320 Qz19d Qz31f Qz1d Qz100d Qz7e Qz2f4 Qz5 Qz3 Qz101c.
Open Scope N_scope.
Local Definition root_shape(p:prog 64):bool:=
match p with Dec k One _ (Seq (If _ _ panLang.Skip) (DecCall _ One f _ _))=>
bool_decide(k=strlit "root") && bool_decide(f=strlit "node_hash")
|_=>false end.
Local Definition root_name(f:funname):bool:=bool_decide(f=strlit "mpt_root").
Local Example origin_checks:
forallb(declaration_origin root_shape root_name)(functions guestAst)=true /\
forallb(excluded_entry(disallowed_parent root_shape(fun _=>false))(fun _=>true))(functions guestAst)=true /\
excludes_site(disallowed_parent root_shape(fun _=>false))(fun _=>true)Qz1d.entry_call=true.
Proof. vm_compute;repeat split;reflexivity. Qed.

Local Definition arg k:=Var Local(strlit k):exp 64.
Local Example root_args:
allcalls(strlit "mpt_root")(function_body guestFn_build_mpt_indexed)=[[arg "m";arg "out"]] /\
allcalls(strlit "mpt_root")(function_body guestFn_compute_state_root)=[[arg "mpt";arg "root"];[arg "state_mpt";arg "out"]].
Proof. vm_compute;auto. Qed.
Local Example declarations:
FLOOKUP guest_table(strlit "build_mpt_indexed")=Some([(strlit "slice_arr",One);(strlit "n",One);(strlit "out",One)],(function_body guestFn_build_mpt_indexed,One)) /\
FLOOKUP guest_table(strlit "compute_state_root")=Some([(strlit "out",One)],(function_body guestFn_compute_state_root,One)).
Proof. vm_compute;auto. Qed.
Local Transparent guest_table.
Local Opaque guestAst.
Theorem reached_root_owner {F}(start root:state 64 F):
code start=guest_table ->reached Qz1d.entry_call start(function_body guestFn_mpt_root)root ->
exists body en site caller args ls,
reached Qz1d.entry_call start body en /\lreach body en site caller /\calls_here site(strlit "mpt_root")args /\
Qz7e.entry_call caller(strlit "mpt_root")args(function_body guestFn_mpt_root)ls One /\root=set_locals ls(dec_clock caller) /\
((body=function_body guestFn_build_mpt_indexed /\args=[arg "m";arg "out"]) \/
(body=function_body guestFn_compute_state_root /\(args=[arg "mpt";arg "root"] \/args=[arg "state_mpt";arg "out"]))).
Proof.
intros C At;destruct origin_checks as(D & P & X).
destruct(reached_incoming root_shape(fun _=>false)root_name D P _ start root _ C X eq_refl At eq_refl)
as(q & u & Path & _ & [Bad|(f & args & ls & sh & Name & Here & Enter & ->)]);[discriminate Bad|].
apply bool_decide_spec in Name;subst f.
pose proof Enter as(vs & _ & L & _);unfold lookup_code in L;rewrite(path_code _ _ C _ _ Path),(proj2(proj2 wrapper_decls))in L.
destruct(_ && _)%bool in L;[injection L as _ <-|discriminate].
destruct(activation_split _ _ _ _ Path)as[Local|(p & s & name & xs & body & bindings & rt & Earlier & Call & Act & Local)].
{ exact(False_rect _ (allcalls_reach _ _ _ _ _ _ Local Here)). }
pose proof Act as(av & _ & Look & _);unfold lookup_code in Look;rewrite(path_code _ _ C _ _ Earlier)in Look.
destruct(FLOOKUP guest_table name)as[[params [pc r]]|]eqn:Decl;[|discriminate].
destruct(_ && _)%bool in Look;[injection Look as <- _ <-|discriminate].
assert(Visited:reached Qz1d.entry_call start pc(set_locals bindings(dec_clock s))).
{ refine(reached_child _ _ _ _ _ _ Earlier _);destruct p;cbn[calls_here]in Call;try contradiction;
destruct Call as[-> ->];first[eapply called_run;exact Act|eapply bound_run;exact Act]. }
pose proof(allcalls_reach _ _ _ _ _ _ Local Here)as A.
pose proof Decl as DF;unfold guest_table in DF.
pose proof(calling_declaration (functions guestAst) name params pc r (strlit "mpt_root") args DF A)as M.
change(In name(guest_callers(strlit "mpt_root")))in M;rewrite reflected_root_owners in M.
exists pc,(set_locals bindings(dec_clock s)),q,u,args,ls;refine(conj Visited(conj Local(conj Here(conj Enter(conj eq_refl _))))).
destruct declarations as(B & S);destruct root_args as(BA & SA).
destruct M as[<-|[<-|[]]].
- rewrite B in Decl;assert(T:pc=function_body guestFn_build_mpt_indexed)by congruence;subst pc;change(In args(allcalls(strlit "mpt_root")(function_body guestFn_build_mpt_indexed)))in A;rewrite BA in A;destruct A as[<-|[]];auto.
- rewrite S in Decl;assert(T:pc=function_body guestFn_compute_state_root)by congruence;subst pc;change(In args(allcalls(strlit "mpt_root")(function_body guestFn_compute_state_root)))in A;rewrite SA in A;destruct A as[<-|[<-|[]]];auto.
Qed.
End Qz102e.

Module Qz102f.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qz102a Qz19d Qz31f Qz100d Qz7e Qz5 Qz3 Qz101c Qz1017 Qz100e Qz8c8 Qz8c6 Qz8c5.
Local Definition index_root_tail:=match initialized_index with Dec _ _ _ (Seq _ q)=>q|_=>panLang.Skip end.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Local Lemma inside_binding {F} k sh name xs tail(s u:state 64 F) q args:
lreach(DecCall k sh name xs tail)s q u ->calls_here q(strlit "mpt_root")args ->name<>strlit "mpt_root" ->
exists v,lchild(DecCall k sh name xs tail)s tail v /\lreach tail v q u.
Proof.
intros R Here Diff;destruct(lreach_first _ _ _ _ R)as[(-> & _)|(t & v & E & Rest)].
- destruct Here as[X _];congruence.
- inversion E;subst;eexists;split;[exact E|exact Rest].
Qed.
Theorem indexed_root_call_prefix {F}(en caller:state 64 F) q args:
lreach(function_body guestFn_build_mpt_indexed)en q caller ->calls_here q(strlit "mpt_root")args ->
exists marked init,
lchild(function_body guestFn_build_mpt_indexed)en index_new_call marked /\
lchild index_new_call marked initialized_index init /\
let head:=set_var(strlit "i")(ValWord(n2w 0))init in
reached(function_body guestFn_build_mpt_indexed)en index_loop head /\
evaluate(index_loop,head)=(None,caller) /\
reached(function_body guestFn_build_mpt_indexed)en index_root_tail caller.
Proof.
intros R Here;destruct(inside_binding _ _ _ _ _ _ _ _ _ R Here ltac:(discriminate))as(m & Mark & R1).
destruct(inside_binding _ _ _ _ _ _ _ _ _ R1 Here ltac:(discriminate))as(init & New & R2).
destruct(lreach_dec _ _ _ _ _ _ _ R2)as[(-> & _)|(v & Read & R3)];[contradiction|].
injection Read as <-.
destruct(lreach_seq _ _ _ _ _ R3)as[(-> & _)|[InLoop|(post & Run & R4)]];[contradiction| |].
{ exact(False_rect _ (allcalls_reach _ _ _ _ _ _ InLoop Here)). }
destruct(lreach_seq _ _ _ _ _ R4)as[(-> & _)|[InCall|(end_ & _ & Suffix)]];[contradiction| |].
2:{ exact(False_rect _ (allcalls_reach _ _ _ _ _ _ Suffix Here)). }
destruct(lreach_first _ _ _ _ InCall)as[(_ & ->)|(p & s & E & _)];[|inversion E].
exists m,init;split;[exact Mark|split;[exact New|]].
set(head:=set_var(strlit "i")(ValWord(n2w 0))init).
assert(I:reached(function_body guestFn_build_mpt_indexed)en initialized_index init)
by exact(reached_child _ _ _ _ _ _ (reached_child _ _ _ _ _ _ (reached_root _ _) (lchild_child _ _ _ _ Mark)) (lchild_child _ _ _ _ New)).
assert(P:reached(function_body guestFn_build_mpt_indexed)en(Seq index_loop index_root_tail)head).
{ eapply reached_child;[exact I|apply dec_run;reflexivity]. }
split;[exact(reached_child _ _ _ _ _ _ P (seq_left_run _ _ _))|].
split;[exact Run|exact(reached_child _ _ _ _ _ _ P (seq_right_run _ _ _ _ Run))].
Qed.
End Qz102f.

Module Qz1030.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import Qz102f Qzb15 Qzbcf Qzb90 Qzb52 Qz162 Qzb88 Qzb87 Qza4c Qz90e Qz9ed Qz8c6 Qz8c5 Qz1ad Qz89c Qz3ac Qz1a2 Qz1d Qz7e Qz100e Qz19d Qz1a3 Qz31f Qz100d Qz1 Qz3 Qz5 Qz22 Qz869 Qz437 Qz60f Qz436 Qz17 Qz3e Qz8c8 Qz23b Qz4b Qz8c1 Qzbce.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Local Lemma binding_values {F} k sh name xs tail(s t:state 64 F):
lchild(DecCall k sh name xs tail)s tail t ->
exists b ls rt val z,Qz7e.entry_call s name xs b ls rt /\
evaluate(b,set_locals ls(dec_clock s))=(Some(panSem.Return val),z) /\t=set_var k val(set_locals(locals s)z).
Proof. intro E;inversion E;subst;do 5 eexists;split;[eassumption|split;[eassumption|reflexivity]]. Qed.

Theorem indexed_root_caller_handle input ctxt s0 k entry site caller args hdr mark arr n lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1d.entry_call start(function_body guestFn_build_mpt_indexed)entry ->
lreach(function_body guestFn_build_mpt_indexed)entry site caller ->calls_here site(strlit "mpt_root")args ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
indexed_descriptor_call entry mark arr n ->(0<n ->descriptor_order start hdr arr) ->
w2n hdr<=w2n mark ->w2n mark<=w2n heap_limit ->sponge_block_table entry hdr ->lower<=clock caller ->
has_word caller(strlit "m")mark /\typed_root_handle caller mark.
Proof.
intros D start At Lex Here Prior Saved Call Order Low Fit Tab Cut.
pose proof Call as(Hp & _).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
pose proof(path_code _ _(proj1 M)_ _ At)as C.
destruct(indexed_root_call_prefix entry caller site args Lex Here)as(en & init & Mark & New & Head & Loop & Tail).
assert(Init:reached Qz1d.entry_call start initialized_index init).
{ exact(reached_child _ _ _ _ _ _ (reached_child _ _ _ _ _ _ At (lchild_child _ _ _ _ Mark)) (lchild_child _ _ _ _ New)). }
destruct(binding_values _ _ _ _ _ _ _ Mark)as(pc & ls & rt & val & z & (vs & A & Look & Tick) & Run & ->).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ C heap_mark_entry Look)as ->.
destruct(encoding_return(set_locals ls(dec_clock entry)) z (Var Global(strlit "heap_ptr"))mark val Hp Run)as(-> & ->).
destruct(binding_values _ _ _ _ _ _ _ New)as(b & ps & sh & v & fin & Enter & Build & ->).
assert(Fn:FLOOKUP guest_table(strlit "mpt_new")=Some([(strlit "root_node",One);(strlit "secured",One)],(function_body guestFn_mpt_new,One)))by(vm_compute;reflexivity).
lazymatch type of Enter with Qz7e.entry_call ?st ?name ?xs ?body ?ls ?rt=>
destruct(entry_locals st name xs body ls rt _ _ _ [ValWord(n2w 0);ValWord(n2w 0)] C Fn Enter eq_refl)as(-> & ->) end.
lazymatch type of Build with evaluate(_,?st)=_=>set(inside:=st)in * end.
assert(R:has_word inside(strlit "root_node")(n2w 0))by reflexivity.
assert(S:has_word inside(strlit "secured")(n2w 0))by reflexivity.
destruct(mpt_new_publishes_root inside fin mark _ _ v C Hp Fit R S Build)as((-> & Room & Cap & G & Mem) & _).
lazymatch type of Init with reached _ _ _ ?st=>set(u:=st)in * end.
set(head:=set_var(strlit "i")(ValWord(n2w 0))u)in *.
destruct(reached_indexed_empty_layout start u M (declaration_base _ _ _ D) Init)as(h & Key & Owned).
assert(H:has_word u(strlit "m")mark)by reflexivity;unfold has_word in Key;rewrite H in Key;injection Key as <-.
assert(Tu:sponge_block_table u hdr).
{ apply(sponge_block_table_frame entry u hdr hdr Tab(N.le_refl _)).
- change(FLOOKUP(globals fin)(strlit "bs")=FLOOKUP(globals entry)(strlit "bs"));rewrite G,FLOOKUP_UPDATE;reflexivity.
- exact(proj1(evaluate_invariants _ _ _ _ Build)).
- intros a _ Small;apply Mem;left;lia. }
assert(Inv:table_and_tree head hdr mark).
{ split;[exact(empty_index_path_graph u mark Owned)|split;[exact Tu|unfold head,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact H]]. }
pose proof(reached_trans _ _ _ _ _ _ At Head)as Actual.
destruct(initialized_index_loop_closed input ctxt s0 k head caller hdr mark lower D Prior Saved Low Actual Inv Loop Cut)as(Graph & _ & Handle).
split;[exact Handle|apply(join_indexed_root_fields caller mark Graph)].
apply(validated_descriptor_builder input ctxt s0 k hdr lower D Prior Saved entry mark arr n At Call Order
mark head caller Hp Low Owned Inv Head);try assumption.
- intros key [<-|[<-|[]]];unfold head,u,has_word;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity.
- intros a Small;change(memory fin a=memory entry a);apply Mem;left;lia.
Qed.
End Qz1030.

Module Qz1031.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import Qz102d Qz102e Qz1030 Qzb87 Qzb85 Qzb90 Qzb52 Qz162 Qz4b Qz9ed Qz1d Qz100d Qz7e Qz31f Qz19d Qz3 Qz5 Qz1 Qz437 Qz22 Qz60f Qz50 Qz102a Qz100e.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Local Lemma root_handle_argument {F}(s:state 64 F) key dst ls h:
code s=guest_table ->
Qz7e.entry_call s(strlit "mpt_root")[Var Local key;Var Local dst](function_body guestFn_mpt_root)ls One ->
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

Definition builder_encoding_inputs {F}(start entry:state 64 F):=exists hdr mark arr n,
indexed_descriptor_call entry mark arr n /\(0<n ->descriptor_order start hdr arr) /\
w2n hdr<=w2n mark /\ w2n mark<=w2n heap_limit /\ sponge_block_table entry hdr.
End Qz1031.

Module Qz1032.
Import Base Classical.
Import words.
Import panSem.
Import Ast.
Import Parameters.
Import Qz102d Qza35 Qz40a Qz62f Qz60f Qz436 Qz400 Qz17 Qz1d Qz3 Qz5 Qz7e Qz19d Qz1a3 Qz2ff Qz50 Qz5f.
Open Scope N_scope.
Theorem reached_fill_setup {F}(start e:state 64 F):
mapped start ->base_addr start=n2w sourceBase ->
unpaired_releases_from Qz1d.entry_call start 0 ->saved_pair_words Qz1d.entry_call start 0 ->
reached Qz1d.entry_call start(function_body guestFn__node_rlp_fill)e ->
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
End Qz1032.

Module Qz1033.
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
Import Qz7f Qz1a3.
Import Qz5 Qz3 Qz1 Qz2a0 Qz17 Qza4 Qz3b1 Qz3b5 Qza17 Qz3ac Qz3ab Qz63 Qz2a6 Qz46 Qz195 Qz60.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qzb29 Qzb28 Qzb31 Qzb2d Qzb30 Qz436 Qzdb Qz29f Qz3d Qz7 Qz1b Qz4b.
Import Qzb32 Qz7f9 Qz465 Qz3e.

Import Qzb5f Qzb58 Qz42a Qz61f Qz3f3 Qz921 Qz8d4 Qz162 Qz5f Qz400 Qz427 Qz3f7 Qz425 Qz89f.
Import alignment.
Import Parameters.
Import Qz39b Qz8d4 Qzb61 Qzc3f Qzc3e Qzb55.
(* Per-pop evidence for a witness frame: the finished frame's node is never hash-only (its saved frame data excludes
   hashed_block), so the witness forest gives begin_input at that node from local edge facts only, and the saved frame
   data then yields finish_data, exactly as for indexed frames. No global proper_index_edges is needed. *)
Lemma frame_node_tag {F}(s:state 64 F) fr node hp live kinds:holds(trie_graph_assertion kinds live)(memory s) ->live node ->
indexed_frame_data s fr node hp live kinds ->memory s node<>panSem.Word(n2w 0).
Proof.
intros Graph In Saved Z;pose proof(proj1(Graph node In))as T;rewrite Z in T;unfold indexed_frame_data in Saved.
destruct(kinds node);[contradiction| | |];apply(f_equal w2n)in T;vm_compute in T;discriminate T.
Qed.
End Qz1033.

Module Qz1034.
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
Import Qz7f Qz1a3.
Import Qz5 Qz3 Qz1 Qz2a0 Qz17 Qza4 Qz3b1 Qz3b5 Qza17 Qz3ac Qz3ab Qz63 Qz2a6 Qz46 Qz195 Qz60.
Import Qzb29 Qzb28 Qzb31 Qzb2d Qzb30 Qz436 Qzdb Qz29f Qz3d Qz7 Qz1b Qz4b.
Import Qzb32 Qz7f9 Qz465 Qz3e.
Import Qzb81 Qzb6d Qzb61 Qzb6c Qzb58 Qzb7f Qz77 Qz3c8 Qz921 Qz8d4 Qz400 Qz5f Qz162 Qzb42 Qz42a Qz3c Qz3cc Qz3f1 Qz37e Qz61 Qz3f6 Qz3f5.
Import Parameters.
Import Qzb70 Qzb75 Qzb77 Qzb7a Qzb6d Qzb80 Qzb7b Qzb7f Qzb6c Qzb61 Qz921 Qzb58 Qz3c8 Qz37e Qz5f Qz358 Qz3cb Qz8d4 Qz400 Qzb42 Qzb7d Qz3c6 Qz3cc Qz191 Qz61.
Import alignment.
Import Qzb7b Qzb7f Qz620 Qz61f.
Import Qz3f5.
Import Qzb5a Qz3c9.
Import Qzb73 Qzb74 Qzb6f Qzb6d Qz5f Qzb72 Qz4a.
Import Qzb47 Qzb43 Qz40a Qz43b.
Import Qzb76 Qzb6c Qzb42 Qz61.
Import Qzb68 Qzb69 Qzb6a Qzb5e Qz89f Qz623 Qz3ce Qz2a5 ProtectedGlobal.
Import Qzb67 Qz619.
Import Qzb59 Qzb33 Qzb55 Qz8d5 Qz87c Qz895 Qz908 Qz909 Qz90e Qz6be Qz6bc Qz54c.
Import Qz18 Qz358 Qzb7e Qzb79 Qz3cc Qz3c8 Qz37e.
Import Qzb7c Qz2 Qz387.
Import Qz684.
Import Qzb7d Qz3c Qz305.
Import Qzb78 Qz77 Qz3cb Qz191 Qz427 Qz40c Qz89a Qz39b Qz3f1 Qz3c5.
Import Qzb5f Qzb61 Qzb5d Qzb6b Qzb58 Qz42a Qz921 Qz8d4 Qz162 Qz400 Qz3f2.
Import Qz869.
Import finite_map alist.
Import Qz19d Qz1d Qz5 Qz3 Qz1 Qz7e Qz4bf Qz46c Qz87f Qz87e Qz87c Qz4b.
Import Qz1b Qz3a3 Qz159 Qz359 Qz881 Qz883 Qz62b.
Import Qz884 Qz37d Qz30c Qz96 Qz465 Qz7a.
Import Qz88d Qz31c Qz31f.
Import Qz887 Qz885 Qz88b Qz9a.
Import Qz892 Qz894 Qz893 Qz400 Qz39b Qz3fc Qz3fa Qz40c Qz46 Qz89e.
Import Qz88c Qz888 Qz86c Qz86f Qz89a Qz8a4 Qz62c Qz5f Qz61 Qz3c Qz3e Qz896 Qz72 Qz433.
Import Qz8a6 Qz62a Qz37e Qz86d Qz617 Qz382 Qz625 Qz626 Qz3c5 Qz4c Qz38a Qzca.
Import Qz8ad Qz8ac Qz8ae Qz880 Qz882 Qz86b Qz4be Qz6be Qzba.
Import Qz8af Qz4d.
Import Qz320 Qz2f4 Qz46b Qzc Qz34f Qz8a5.
Import Qz8b0 Qz8b1 Qz8b2 Qz8a9 Qz8ab Qz8b3 Qz870 Qz8b4 Qz1a3 Qz8a1 Qz886.
Import Qz8c0 Qz89d Qz63 Qz89c Qz89f Qz40a Qz891.
Import Qz8c1.
Import Qz8c6 Qz8c5 Qz23b Qz3ab.
Import Qz8c8 Qz8c9 Qz8c4 Qz8c7 Qz8bd.
Import Qz9ed Qza22 Qza20 Qz436 Qz681 Qz183 Qz7f Qz17 Qz196 Qz7 Qz437 Qz3ac Qzdb Qz6b0 Qz22 Qz2ff Qz6af.
Import SourceSemantics.
Import Qz3fa Qza07 Qz89e Qza13 Qz17e Qz3ac Qza10 Qz29e Qz356 Qz72 Qz2a0 Qz49 Qz93.

Import Qz40d Qz407 Qz427 Qzb42.
Import Qz50e Qz3c8 Qz3f6.
Import Qzb47 Qzb46 Qz61e Qz8c.
Import Qzb5d Qzb5e Qz620 Qz61f Qz921 Qz909.
Import Qzb67 Qzb55 Qzb33 Qzb59 Qz8d4 Qz39b Qz42a Qz619 Qz400 Qz3f2 Qz162.
Import panSem.
Import asm.
Import Qzc21 Qzb78 Qz5 Qz3 Qz1 Qz346 Qz29f Qz684 Qz2f9.
Import Qzb58 Qz42a Qz61f Qz3f3 Qz921 Qz8d4 Qz162 Qz5f Qz400 Qz427 Qz3f7 Qz425 Qz89f.
Import Qzb82 Qzb81 Qzb80 Qzb7b Qzb74 Qzb75 Qzb76 Qzb77 Qzb6b Qzb69 Qzb5a Qzb7f Qzb7d Qzb7c Qzb7e Qzb79 Qzb6c Qzb47 Qzb5d Qzb46 Qzb5f Qzb6a Qz102b Qzb61 Qz1033 Qzc3f Qzc3e.
Open Scope N_scope.
Local Opaque evaluate guest_table.
(* Scan selection with tags: a child selected by the scan (found<>0) is live and has a nonzero tag, because
   _node_needs_rlp returned nonzero for it (SelectedTrieChild.found_child_fields). So a pushed child is never hash-only. *)
Definition tag_selection {F}(t:state 64 F)(live:word 64->Prop)(m:word 64->word_lab 64):=forall found,has_word t(strlit "found")found ->found<>n2w 0 ->
exists c,has_word t(strlit "child")c /\live c /\m c<>panSem.Word(n2w 0).
Lemma tag_child_step {F}(s t:state 64 F) n i:code s=guest_table ->has_word s(strlit "nd")n ->has_word s(strlit "i")(n2w i) ->
evaluate(child_step,s)=(None,t) ->
forall found,has_word t(strlit "found")found ->found<>n2w 0 ->memory s(slot_at(memory s)n i)<>panSem.Word(n2w 0).
Proof.
intros C Nd Idx Run f Fd Non.
destruct(seq_done _ _ _ _ Run)as(x & Select & Rest);destruct(seq_done _ _ _ _ Rest)as(y & Inc & Call).
destruct(assignment_state _ _ _ _ Select)as(v & Read & ->);pose proof(scan_selected_slot s n i v Nd Idx Read)as ->.
destruct(assignment_state _ _ _ _ Inc)as(w & ReadI & ->).
lazymatch type of Call with evaluate(_,?entry)=_=>set(en:=entry)in Call end.
assert(Ch:has_word en(strlit "child")(slot_at(memory s)n i))by(unfold en,has_word;cbn[set_var locals];try rewrite !FLOOKUP_UPDATE;reflexivity).
destruct(found_child_fields en t _ f C Ch Call Fd Non)as(_ & _ & Tag & _);exact Tag.
Qed.
Theorem tag_scan_loop {F}(s t:state 64 F)live kinds n i m:
code s=guest_table ->holds(trie_graph_assertion kinds live)(memory s) ->live n ->kinds n=branch_block ->
has_word s(strlit "nd")n ->has_word s(strlit "i")(n2w i) ->i<=16 ->memory s=m ->tag_selection s live m ->
evaluate(While child_guard child_step,s)=(None,t) ->
(exists j,i<=j<=16 /\has_word t(strlit "i")(n2w j)) /\tag_selection t live m /\memory t=m.
Proof.
remember(clock s)as fuel eqn:Fuel;revert s t i Fuel;induction fuel as[fuel IH]using(well_founded_induction N.lt_wf_0).
intros s t i Fuel C Graph In K Nd Idx Bound Mm Sel E.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s child_guard)as[[[w]| | ]|]eqn:G;try discriminate E.
destruct(negb(bool_decide(w=n2w 0)))eqn:Active;[|injection E as <-;split;[exists i;split;[lia|exact Idx]|exact(conj Sel Mm)]].
assert(Nz:w<>n2w 0)by(intros ->;discriminate Active).
destruct(active_child_limit s w G Nz)as(j & J & Small);unfold has_word in J,Idx;rewrite Idx in J;injection J as <-.
assert(Lt:i<16).
{ change(signed_index(n2w i)<signed_index(n2w 16))in Small;unfold signed_index in Small.
change(INT_MIN 64)with 9223372036854775808 in Small;change(dimword 64)with 18446744073709551616 in Small.
rewrite !w2n_n2w in Small;change(dimword 64)with 18446744073709551616 in Small;rewrite !N.mod_small in Small by lia;lia. }
destruct(clock s=?0)eqn:Empty;[discriminate|apply N.eqb_neq in Empty];rewrite fix_clock_evaluate in E.
destruct(evaluate(child_step,dec_clock s))as[[r|]mid]eqn:Step.
{ pose proof(ordinary_or_raise_sound child_step eq_refl _ _ _ Step)as Ordinary;destruct r;contradiction || discriminate E. }
destruct(branch_scan_live_child (dec_clock s) mid live kinds n i C Graph In K Nd Idx Lt Step)as(Next & Ch & When).
pose proof(tag_child_step(dec_clock s)mid n i C Nd Idx Step)as TagW.
pose proof(scan_readonly child_step (dec_clock s) mid None eq_refl C Step)as Mem.
assert(Gm:holds(trie_graph_assertion kinds live)(memory mid))by(rewrite Mem;exact Graph).
assert(Nm:has_word mid(strlit "nd")n)by(unfold has_word;rewrite(framed_sound (strlit "nd") child_step eq_refl _ _ _ Step Logic.I);exact Nd).
assert(Mmid:memory mid=m)by(rewrite Mem;exact Mm).
assert(Sm:tag_selection mid live m).
{ intros f Fd Non;eexists;split;[exact Ch|split;[exact(When f Fd Non)|rewrite<-Mm;exact(TagW f Fd Non)]]. }
pose proof(evaluate_clock _ _ _ _ Step)as B;cbn[clock dec_clock set_clock]in B.
destruct(IH (clock mid) ltac:(lia) mid t (i+1) eq_refl (eq_trans(evaluate_code_invariant _ _ _ _ Step) C) Gm In K Nm Next ltac:(lia) Mmid Sm E)
as((j & Bounds & Final) & Good & Mt);split;[exists j;split;[lia|exact Final]|exact(conj Good Mt)].
Qed.
Theorem tag_branch_scan {F}(s t:state 64 F)n fr i live kinds:
code s=guest_table ->holds(trie_graph_assertion kinds live)(memory s) ->live n ->kinds n=branch_block ->
has_word s(strlit "nd")n ->has_word s(strlit "top")fr ->has_word s(strlit "found")(n2w 0) ->
memory s(fr+n2w 16)%w=Word(n2w i) ->i<=16 ->(forall c,live c ->c<>(fr+n2w 16)%w) ->evaluate(branch_scan,s)=(None,t) ->
(exists j,i<=j<=16 /\memory t(fr+n2w 16)%w=Word(n2w j)) /\tag_selection t live(memory t).
Proof.
intros C Graph In K Nd Top Zero Cur B Away Run.
destruct(normal_decl _ _ _ _ _ _ Run)as(v & u & Read & Body & ->);pose proof(actual_frame_value s _ fr 16 _ v Top Cur Read)as ->.
destruct(seq_done _ _ _ _ Body)as(mid & Loop & Store).
lazymatch type of Loop with evaluate(_,?st)=_=>set(en:=st)in * end.
assert(Ne:has_word en(strlit "nd")n)by(unfold en,has_word;cbn[set_var locals];try rewrite FLOOKUP_UPDATE;exact Nd).
assert(Ie:has_word en(strlit "i")(n2w i))by(unfold en,has_word;cbn[set_var locals];try rewrite FLOOKUP_UPDATE;reflexivity).
assert(Init:tag_selection en live(memory s)).
{ intros f Fd Non;unfold en,has_word in Fd;cbn[set_var locals]in Fd;try rewrite FLOOKUP_UPDATE in Fd;rewrite Zero in Fd;injection Fd as E;congruence. }
destruct(tag_scan_loop en mid live kinds n i(memory s) C Graph In K Ne Ie B eq_refl Init Loop)as((j & Bounds & Idx) & Sel & Mm).
assert(Tm:has_word mid(strlit "top")fr).
{ unfold has_word;rewrite(framed_sound (strlit "top")(While child_guard child_step) eq_refl _ _ _ Loop Logic.I);unfold en;cbn[set_var locals];try rewrite FLOOKUP_UPDATE;exact Top. }
destruct(Qz3c5.header_store mid u _ fr 16 (Var Local(strlit "i"))(n2w j) Tm Idx Store)as(L & _ & W).
split;[exists j;split;[exact Bounds|change(memory u(fr+n2w 16)%w=Word(n2w j));rewrite W;destruct(decide _);congruence]|].
intros f Fd Non;assert(Fm:has_word mid(strlit "found")f).
{ unfold has_word in Fd;rewrite leave_other_local in Fd by discriminate;rewrite L in Fd;exact Fd. }
destruct(Sel f Fm Non)as(c & Ch & Good & Tag);exists c;split;[apply leave_word;[discriminate|unfold has_word;rewrite L;exact Ch]|split;[exact Good|]].
change(memory u c<>Word(n2w 0));rewrite W;destruct(decide _)as[E|_];[exfalso;exact(Away c Good E)|rewrite Mm;exact Tag].
Qed.
Theorem tag_extension_scan {F}(s t:state 64 F)n fr i live kinds:
code s=guest_table ->holds(trie_graph_assertion kinds live)(memory s) ->live n ->kinds n=extension_block ->
has_word s(strlit "nd")n ->has_word s(strlit "top")fr ->has_word s(strlit "found")(n2w 0) ->
memory s(fr+n2w 16)%w=Word(n2w i) ->i<=16 ->(n+n2w 48)%w<>(fr+n2w 16)%w ->
evaluate(extension_scan,s)=(None,t) ->
(exists j,j<=16 /\memory t(fr+n2w 16)%w=Word(n2w j)) /\tag_selection t live(memory t).
Proof.
intros C Graph In K Nd Top Zero Cur B Away Run;destruct(if_or_skip _ _ _ _ Run)as[(w & Guard & NZ & Take)| ->].
2:{split;[exists i;auto|intros found Fd Non;unfold has_word in Fd,Zero;rewrite Zero in Fd;injection Fd as Eq;exfalso;apply Non;symmetry;exact Eq]. }
destruct(seq_done _ _ _ _ Take)as(x & Store & Tail);destruct(seq_done _ _ _ _ Tail)as(y & Assign & Call).
destruct(Qz3c5.header_store s x (strlit "top")fr 16 (panLang.Const(n2w 1))(n2w 1) Top eq_refl Store)as(Lx & _ & Mx).
assert(Nx:has_word x(strlit "nd")n)by(unfold has_word;rewrite Lx;exact Nd).
destruct(memory s(n+n2w 48)%w)as[c]eqn:Cell.
assert(Cx:memory x(n+n2w 48)%w=Word c)by(rewrite Mx;destruct(decide _);congruence).
destruct(assignment_state _ _ _ _ Assign)as(v & Read & ->);pose proof(actual_frame_value x _ n 48 c v Nx Cx Read)as ->.
pose proof(proj2(Graph n In))as Edge;unfold stored_edges in Edge;rewrite K,Cell in Edge.
lazymatch type of Call with evaluate(_,?st)=_=>set(en:=st)in Call end.
assert(Ch:has_word en(strlit "child")c)by(unfold en,has_word;cbn[set_var locals];try rewrite FLOOKUP_UPDATE;reflexivity).
assert(Ce:code en=guest_table)by(exact(eq_trans(evaluate_code_invariant _ _ _ _ Store) C)).
destruct(scan_needs_child en t live c Ce Ch Edge Call)as(CT & Live).
pose proof(scan_readonly scan_needs_call en t None eq_refl Ce Call)as Mt.
split;[exists 1;split;[lia|]|intros f Fd Non;exists c;split;[exact CT|split;[exact(Live f Fd Non)|]]].
- rewrite Mt;change(memory x(fr+n2w 16)%w=Word(n2w 1));rewrite Mx;destruct(decide _);congruence.
- rewrite Mt;destruct(found_child_fields en t c f Ce Ch Call Fd Non)as(_ & _ & Tag & _);exact Tag.
Qed.
Theorem witness_scan_selection {F}(s t:state 64 F)hp live kinds n fr sp rest i:
mapped s ->heap_ptr_at s hp ->trie_blocks(w2n hp)live kinds ->holds(trie_graph_assertion kinds live)(memory s) ->
packed_walk s sp(fr::rest) ->w2n hp<=w2n heap_limit ->live n ->
has_word s(strlit "nd")n ->has_word s(strlit "k")(trie_block_tag(kinds n)) ->has_word s(strlit "found")(n2w 0) ->
memory s(fr+n2w 16)%w=Word(n2w i) ->i<=16 ->evaluate(scan_choices,s)=(None,t) ->
(exists j,j<=16 /\memory t(fr+n2w 16)%w=Word(n2w j)) /\tag_selection t live(memory t).
Proof.
intros M Hp Blocks Graph Stack Cap In Nd Tag Zero Cur B Run.
pose proof Stack as(_ & Low & Top & Base & _ & _ & Tail).
pose proof(packed_rlp_space _ _ _ Tail)as End;pose proof(w2n_lt hp).
assert(Fr16:w2n(fr+n2w 16)%w=w2n fr+16)by(apply frame_slot_offset;unfold scratchEnd in End;change(dimword 64)with 18446744073709551616;lia).
assert(Away:forall a,w2n a+8<=w2n hp ->a<>(fr+n2w 16)%w).
{ intros a Fit Eq;apply(f_equal w2n)in Eq;rewrite Fr16 in Eq;change(w2n hp<=2952790016)in Cap;change(2952790016<=w2n sp)in Low;lia. }
assert(Idle:t=s ->(exists j,j<=16 /\memory t(fr+n2w 16)%w=Word(n2w j)) /\tag_selection t live(memory t)).
{ intros ->;split;[exists i;auto|intros f Fd Non;unfold has_word in Fd,Zero;rewrite Zero in Fd;injection Fd as Eq;exfalso;apply Non;symmetry;exact Eq]. }
destruct(kinds n)eqn:K;cbn[trie_block_tag]in Tag.
all:change(evaluate(If (Cmp asm.Equal (Var Local(strlit "k"))(panLang.Const(n2w 2))) extension_scan branch_select,s)=(None,t))in Run.
all:rewrite evaluate_eqn in Run;cbn[evaluate_body eval]in Run;rewrite Tag in Run.
3:{ change(evaluate(extension_scan,s)=(None,t))in Run.
apply(tag_extension_scan s t n fr i live kinds (proj1 M) Graph In K Nd Top Zero Cur B);[|exact Run].
pose proof(proj1 Blocks n In)as Fit;rewrite K in Fit;cbn[trie_block_bytes]in Fit.
apply Away;rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616 in *;lia);lia. }
all:change(evaluate(branch_select,s)=(None,t))in Run;cbv[branch_select scan_choices rlp_walk first_loop function_body guestFn__node_rlp_fill body]in Run;
rewrite evaluate_eqn in Run;cbn[evaluate_body eval]in Run;rewrite Tag in Run.
1,2:change(evaluate(panLang.Skip,s)=(None,t))in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;injection Run as <-;apply Idle;reflexivity.
destruct(tag_branch_scan s t n fr i live kinds (proj1 M) Graph In K Nd Top Zero Cur B
ltac:(intros c Lc;apply Away;pose proof(proj1 Blocks c Lc);pose proof(trie_minimum_block(kinds c));lia) Run)as((j & Bounds & Cell) & Sel).
split;[exists j;split;[lia|exact Cell]|exact Sel].
Qed.
End Qz1034.

Module Qz1035.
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
Import Qz7f Qz1a3.
Import Qz5 Qz3 Qz1 Qz2a0 Qz17 Qza4 Qz3b1 Qz3b5 Qza17 Qz3ac Qz3ab Qz63 Qz2a6 Qz46 Qz195 Qz60.
Import Qzb29 Qzb28 Qzb31 Qzb2d Qzb30 Qz436 Qzdb Qz29f Qz3d Qz7 Qz1b Qz4b.
Import Qzb32 Qz7f9 Qz465 Qz3e.
Import Qzb81 Qzb6d Qzb61 Qzb6c Qzb58 Qzb7f Qz77 Qz3c8 Qz921 Qz8d4 Qz400 Qz5f Qz162 Qzb42 Qz42a Qz3c Qz3cc Qz3f1 Qz37e Qz61 Qz3f6 Qz3f5.
Import Parameters.
Import Qzb70 Qzb75 Qzb77 Qzb7a Qzb6d Qzb80 Qzb7b Qzb7f Qzb6c Qzb61 Qz921 Qzb58 Qz3c8 Qz37e Qz5f Qz358 Qz3cb Qz8d4 Qz400 Qzb42 Qzb7d Qz3c6 Qz3cc Qz191 Qz61.
Import alignment.
Import Qzb7b Qzb7f Qz620 Qz61f.
Import Qz3f5.
Import Qzb5a Qz3c9.
Import Qzb73 Qzb74 Qzb6f Qzb6d Qz5f Qzb72 Qz4a.
Import Qzb47 Qzb43 Qz40a Qz43b.
Import Qzb76 Qzb6c Qzb42 Qz61.
Import Qzb68 Qzb69 Qzb6a Qzb5e Qz89f Qz623 Qz3ce Qz2a5 ProtectedGlobal.
Import Qzb67 Qz619.
Import Qzb59 Qzb33 Qzb55 Qz8d5 Qz87c Qz895 Qz908 Qz909 Qz90e Qz6be Qz6bc Qz54c.
Import Qz18 Qz358 Qzb7e Qzb79 Qz3cc Qz3c8 Qz37e.
Import Qzb7c Qz2 Qz387.
Import Qz684.
Import Qzb7d Qz3c Qz305.
Import Qzb78 Qz77 Qz3cb Qz191 Qz427 Qz40c Qz89a Qz39b Qz3f1 Qz3c5.
Import Qzb5f Qzb61 Qzb5d Qzb6b Qzb58 Qz42a Qz921 Qz8d4 Qz162 Qz400 Qz3f2.
Import Qz869.
Import finite_map alist.
Import Qz19d Qz1d Qz5 Qz3 Qz1 Qz7e Qz4bf Qz46c Qz87f Qz87e Qz87c Qz4b.
Import Qz1b Qz3a3 Qz159 Qz359 Qz881 Qz883 Qz62b.
Import Qz884 Qz37d Qz30c Qz96 Qz465 Qz7a.
Import Qz88d Qz31c Qz31f.
Import Qz887 Qz885 Qz88b Qz9a.
Import Qz892 Qz894 Qz893 Qz400 Qz39b Qz3fc Qz3fa Qz40c Qz46 Qz89e.
Import Qz88c Qz888 Qz86c Qz86f Qz89a Qz8a4 Qz62c Qz5f Qz61 Qz3c Qz3e Qz896 Qz72 Qz433.
Import Qz8a6 Qz62a Qz37e Qz86d Qz617 Qz382 Qz625 Qz626 Qz3c5 Qz4c Qz38a Qzca.
Import Qz8ad Qz8ac Qz8ae Qz880 Qz882 Qz86b Qz4be Qz6be Qzba.
Import Qz8af Qz4d.
Import Qz320 Qz2f4 Qz46b Qzc Qz34f Qz8a5.
Import Qz8b0 Qz8b1 Qz8b2 Qz8a9 Qz8ab Qz8b3 Qz870 Qz8b4 Qz1a3 Qz8a1 Qz886.
Import Qz8c0 Qz89d Qz63 Qz89c Qz89f Qz40a Qz891.
Import Qz8c1.
Import Qz8c6 Qz8c5 Qz23b Qz3ab.
Import Qz8c8 Qz8c9 Qz8c4 Qz8c7 Qz8bd.
Import Qz9ed Qza22 Qza20 Qz436 Qz681 Qz183 Qz7f Qz17 Qz196 Qz7 Qz437 Qz3ac Qzdb Qz6b0 Qz22 Qz2ff Qz6af.
Import SourceSemantics.
Import Qz3fa Qza07 Qz89e Qza13 Qz17e Qz3ac Qza10 Qz29e Qz356 Qz72 Qz2a0 Qz49 Qz93.

Import Qz40d Qz407 Qz427 Qzb42.
Import Qz50e Qz3c8 Qz3f6.
Import Qzb47 Qzb46 Qz61e Qz8c.
Import Qzb5d Qzb5e Qz620 Qz61f Qz921 Qz909.
Import Qzb67 Qzb55 Qzb33 Qzb59 Qz8d4 Qz39b Qz42a Qz619 Qz400 Qz3f2 Qz162.
Import panSem.
Import asm.
Import Qzc21 Qzb78 Qz346 Qz684 Qz2f9.
Import Qzb58 Qz42a Qz61f Qz3f3 Qz921 Qz162 Qz5f Qz400 Qz427 Qz3f7 Qz425 Qz89f.
Import Qzb82 Qzb81 Qzb80 Qzb7b Qzb74 Qzb75 Qzb76 Qzb77 Qzb6b Qzb69 Qzb5a Qzb7f Qzb7d Qzb7c Qzb7e Qzb79 Qzb6c Qzb47 Qzb5d Qzb46 Qzb5f Qzb6a Qz102b Qzb61 Qz1033 Qzc3f Qzc3e.
Import Qza4 Qz3b1 Qz3b5 Qza17 Qz3ac Qz3ab Qz2a6.
Import Qzb29 Qzb28 Qzb31 Qzb2d Qzb30 Qz436 Qz7.
Import Qzb33 Qz8d4 Qz39b Qz40c.
Import Qz3 Qz7f Qz153 Qz157 Qz159 Qz15a Qz15b Qz4c Qz4d.
Import Qz15d Qz4b Qz63 Qz5 Qz64 Qz15c.
Import Qzd7 Qz241 Qze6 Qz49 Qz1 Qz191 Qz1a2 Qz19b Qz195 Qz7e Qz243.
Import Qz3c Qz60 Qz1b Qz2a0.
Import Qz38d Qz38e Qz12 Qz38c Qz46 Qz17 Qz321 Qz51 Qz52 Qz58 Qz96 Qz72 Qz1c8.
Import Qz29f Qz3d Qzdb Qz131.
Import Parameters SourceSemantics.

Import Qz387 Qz18d Qz18c Qz31 Qz194 Qz390 Qz2a5 ProtectedGlobal.
Import Qz393.
Import Qz395 Qz391 Qz64 Qz4d Qz396.
Import Qza5 Qza6 Qz65 Qz66 Qz6f Qz6c Qz5a Qz8c Qz8b.
Import Qz397 Qz398 Qz97.
Import Qz399.
Import Qz39a Qz39c Qz39e.
Import Qz39f Qz3a0.
Import Qz3a1 Qz1b0 Qz3a2 Qz248 Qz3a5.
Import Qz3a6 Qz1c7.
Import Qz3a8.
Import Qz3ab Qz3a9 Qza4 Qz384.
Import Qz3ae Qz3ad.
Import Qz148 Qz10c.
Import Qz14f Qz17e.
Import Qz3b0 Qz3d2.
Import Qz3d7 Qz3d4 Qz3d5 Qz3d6.
Import Qz3da.
Import Qz3db Qz3d9 Qz3dc.
Import Qz3dd.
Import Qz3de Qz3ba.
Import Qz3df.
Import Qz3e0 Qz3e2 Qz3e1.
Import Qz3e3.
Import Qz3b7 Qz3bb Qz3d8.
Import Qz3be.
Import Qz3c2 Qz3e5 Qz3e6.
Import Qz3e7 Qz3bf Qz3c1 Qz3c4.
Import Qz3e8.
Import Qz3e9 Qz3ea Qz3eb.
Import Qz3ee Qz3f3.
Import Qz3f1 Qz9a Qz3f4 Qz3f6 Qz3cb Qz3c8 Qz3cc.
Import Qz3e4 Qz3b8 Qz3cd Qz3ec.
Import Qz3f7 Qz425 Qz429 Qz426 Qz423.
Import Qz412 Qz41a Qz422 Qz3bd.
Import Qz61a Qz61d Qz402 Qz407 Qz408 Qz40d.
Import Qz61e Qz620 Qz61f Qz357 Qz356.
Import Qz4a Qz71 Qz3ce Qz3c9 Qz3f5 Qz358 Qz94 Qz77 Qz2f9.
Import Qz19d Qz1d Qz5 Qz3 Qz1 Qz196 Qz7e Qz4bf Qz46c Qz87f Qz87e Qz87c Qz4b.
Import Qz1b Qz3a3 Qz159 Qz359 Qz17 Qz881 Qz883 Qz62b Qz7f.
Import Qz884 Qz37d Qz30c Qz96 Qz465 Qz7a.
Import Qz88d Qz320 Qz46b Qz34f Qz31c Qz887 Qz31f.
Import Qz892 Qz894 Qz893 Qz436 Qz3fc Qz40c Qz46 Qz89e.
Import Qz88c Qz888 Qz86c Qz86f Qz89a Qz8a4 Qz62c Qz5f Qz61 Qz3c Qz3e Qz896 Qz72 Qz433.
Import Qz8a6 Qz62a Qz37e Qz86d Qz617 Qz382 Qz625 Qz626 Qz4c Qz38a Qzca.
Import Qz8ad Qz8ac Qz8ae Qz880 Qz882 Qz8a5 Qz86b Qz4be Qz6be Qzba.
Import Qz8b0 Qz8b1 Qz8b2 Qz8a9 Qz8ab Qz8b3 Qz870 Qz8b4 Qz1a3 Qz8a1 Qz886.
Import Qz8c0 Qz89d Qz63 Qz89c Qz89f Qz40a Qz891.
Import Qz8c9 Qz8ce.
Import Qz427.
Import Qz3c5 Qz49 Qz3ac Qz2a0.
Import Qzb59 Qz619.
Import Qzb55 Qzb33 Qz8d4 Qz39b Qz42a Qz624 Qzb46 Qz622 Qz3fa Qz400 Qz3f2 Qz162 Qz909.
Import Base.
Import Qzb33 Qz8d4 Qz39b Qz346 Qz29f Qz46b Qzc00 Qz3 Qz5 Qz1.
Import Qzb59 Qz162 Qz623 Qz8d5 Qzb67 Qzb5e Qzc01 Qz1034.
Open Scope N_scope.
Local Opaque evaluate guest_table.
(* Witness-tolerant loop invariant for the trie encoder walk. Hash-only (hashed_block) nodes may be live and may be
   children of live nodes; their edge clause is True. Every node actually begun (the root and each pushed child) has
   a nonzero tag, so the begin step never needs the hashed case. *)
Definition witness_edges {F}(s:state 64 F)live kinds:=forall n,live n ->match kinds n with
|hashed_block=>True|extension_block=>theWord(memory s(n+n2w 48)%w)<>n
|branch_block=>forall i,i<16 ->slot_at(memory s)n i<>n|leaf_block=>True end.
Definition witness_pool {F}(s:state 64 F)(ws hp:word 64) lo hi live kinds:=
heap_ptr_at s hp /\w2n sponge_frontier<=lo /\lo<=hi /\hi<=w2n ws /\aligned 3 ws /\w2n ws+40<=w2n hp /\
witness_forest s hp lo hi kinds live /\witness_range_separated 0(w2n ws+40)kinds live /\
holds(indexed_cache_nodes live)(memory s) /\witness_edges s live kinds.




(* Memory below the old heap pointer is untouched and the heap pointer only grows. *)
Theorem witness_pool_frame {F}(s t:state 64 F) ws hp next lo hi live kinds:
witness_pool s ws hp lo hi live kinds ->w2n hp<=w2n next ->heap_ptr_at t next ->
(forall a,w2n a+8<=w2n hp ->memory t a=memory s a) ->witness_pool t ws next lo hi live kinds.
Proof.
intros(H & L1 & L2 & L3 & Al & Room & (Blocks & Graph & Slices) & Sep & Cache & Edges) Grow Next Old;pose proof(w2n_lt hp)as Limit.
assert(Field:forall n off,live n ->off+8<=trie_block_bytes(kinds n) ->memory t(n+n2w off)%w=memory s(n+n2w off)%w).
{ intros n off I Fit;pose proof(proj1 Blocks n I);apply Old;rewrite frame_slot_offset by lia;lia. }
assert(G:forall a,structural_cell kinds live a ->memory t a=memory s a).
{ intros a(n & In & Edge);pose proof(proj1 Blocks n In);destruct(structural_word_in_block(kinds n)n a ltac:(lia) Edge);apply Old;lia. }
split;[exact Next|split;[exact L1|split;[exact L2|split;[exact L3|split;[exact Al|split;[lia|]]]]]].
split;[split;[split;[intros n I;pose proof(proj1 Blocks n I);lia|exact(proj2 Blocks)]|split]|split;[exact Sep|split]].
- exact(holds_local (trie_graph_assertion kinds live) (memory s) (memory t) G Graph).
- apply(holds_local (witness_value_slices lo hi kinds live)(memory s)(memory t));[|exact Slices];intros a Cell;destruct(trie_value_cell_offset _ _ _ Cell)as(n & off & I & -> & Fit & _);exact(Field n off I Fit).
- apply(holds_local (indexed_cache_nodes live)(memory s)(memory t));[|exact Cache];intros a(n & I & ->);apply Field;[assumption|pose proof(trie_minimum_block(kinds n));lia].
- intros n I;pose proof(Edges n I)as E;destruct(kinds n)eqn:K;try exact E.
+ rewrite G;[exact E|exists n;split;[exact I|right;rewrite K;reflexivity]].
+ intros i B;unfold slot_at;rewrite G;[exact(E i B)|exists n;split;[exact I|right;rewrite K;exists i;auto]].
Qed.
(* begin_input at a node with a nonzero tag, from the witness forest and that node's own edge clause. *)


(* Publication (the finish call) keeps the witness pool: graph and edge clauses, value-range slices and cached lengths. *)


(* The finish call leaves scratch words (at or above heap_limit) alone; witness counterparts of pool_finish_permission,
   indexed_finish_scratch, finish_suspended_compact and finish_waiting_frames, needing only heap pointer, blocks and graph. *)
Lemma witness_finish_permission {F}(s:state 64 F) hp live kinds node a value:
heap_ptr_at s hp ->trie_blocks(w2n hp)live kinds ->holds(trie_graph_assertion kinds live)(memory s) ->live node ->
w2n hp<=w2n heap_limit ->keccak_scratch_layout s sponge_state_address sponge_pad_address sponge_frontier ->
w2n heap_limit<=w2n a ->caller_finish_permission s node(word_points_to a value).
Proof.
intros Heap Blocks Graph In Fit (St & Pad & Al & Ap & Rs & Rp) Region.
assert(Above:w2n sponge_frontier<=w2n a)by(change(2701132496<=w2n a);change(2952790016<=w2n a)in Region;lia).
assert(Away:forall n,live n ->forall off,off<=24 ->a<>(n+n2w off)%w).
{ intros n Member off Small Eq;destruct Blocks as(Bounds & _);specialize(Bounds n Member).
assert(Room:w2n n+32<=w2n hp)by(destruct(kinds n);cbn in Bounds;lia).
subst a;rewrite frame_slot_offset in Region by(pose proof(w2n_lt hp);lia);lia. }
split;[|split;[intro Eq;apply(Away node In 8 ltac:(lia));symmetry;exact Eq|split;[intro Eq;apply(Away node In 16 ltac:(lia));symmetry;exact Eq|split]]].
- intros b P;unfold heap_ptr_at in Heap;rewrite Heap in P;injection P as <-;intros x Eq;change(x=a)in Eq;subst x;right;exact Region.
- intros _ st pad S P;rewrite St in S;injection S as <-;rewrite Pad in P;injection P as <-.
split;intros x Eq Over;change(x=a)in Eq;subst x;unfold overlaps_bytes in Over;lia.
- intros child C (Nz & _);intro Eq;apply(Away child (pool_digest_child s live kinds node child Graph In Nz C) 24 ltac:(lia));symmetry;exact Eq.
Qed.
Theorem witness_finish_scratch {F}(s t:state 64 F)hp live kinds node q:
mapped s ->has_word s(strlit "top")q ->has_word s(strlit "nd")node ->
heap_ptr_at s hp ->trie_blocks(w2n hp)live kinds ->holds(trie_graph_assertion kinds live)(memory s) ->live node ->w2n hp<=w2n heap_limit ->
keccak_scratch_layout s sponge_state_address sponge_pad_address sponge_frontier ->finish_data s q node ->
evaluate(fill_finish_call,s)=(None,t) ->forall a,w2n heap_limit<=w2n a ->memory t a=memory s a.
Proof.
intros M Top Nd Heap Blocks Graph InN Fit Scratch Data E a Region.
destruct(ordinary_call_exit _ _ _ _ _ E Logic.I)as(vs & pc & ls & sh & rv & mid & A & L & Run & _ & ->).
cbn[extra.OPT_MMAP eval]in A;rewrite Top,Nd in A;injection A as <-.
assert(Fn:FLOOKUP guest_table(strlit "_node_rlp_finish")=Some([(strlit "fr",One);(strlit "node",One)],(function_body guestFn__node_rlp_finish,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Run with evaluate(_,?st)=_=>set(en:=st)in * end.
assert(Fr:has_word en(strlit "fr")q)by(unfold en,has_word;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(N:has_word en(strlit "node")node)by reflexivity.
assert(P:caller_finish_permission en node(word_points_to a(memory s a))).
{ exact(witness_finish_permission en hp live kinds node a (memory s a) Heap Blocks Graph InN Fit Scratch Region). }
exact(node_finish_frame_rule en mid node q (word_points_to a(memory s a)) rv M Fr N Data P eq_refl Run).
Qed.
Theorem witness_finish_suspended {F}(s t:state 64 F)hp next live kinds node q fr:
mapped s ->has_word s(strlit "top")q ->has_word s(strlit "nd")node ->
heap_ptr_at s hp ->trie_blocks(w2n hp)live kinds ->holds(trie_graph_assertion kinds live)(memory s) ->
live node ->w2n hp<=w2n heap_limit ->w2n hp<=w2n next ->w2n heap_limit<=w2n fr ->w2n fr+48<=dimword 64 ->
keccak_scratch_layout s sponge_state_address sponge_pad_address sponge_frontier ->finish_data s q node ->
suspended_compact s fr hp live kinds ->evaluate(fill_finish_call,s)=(None,t) ->suspended_compact t fr next live kinds.
Proof.
intros M Top Nd Hp Blocks Graph In Cap Grow Low Room Lay Data Susp Run;pose proof Susp as(Saved & Safe).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Be & _).
apply(suspended_compact_frame s t fr hp next live kinds Susp Grow Dom Be).
intros a [Fields|[Pos ->]].
- apply(witness_finish_scratch s t hp live kinds node q M Top Nd Hp Blocks Graph In Cap Lay Data Run).
destruct Fields as[<-|[<-|[<-|[]]]];rewrite frame_slot_offset by lia;lia.
- destruct(Safe Pos)as(Above & Disj);apply(finish_borrowed_word s t hp live kinds q node _ M Hp Blocks Graph In Above);try assumption.
destruct Saved as(buf & len & f & Buf & Len & _ & _ & Size & _).
unfold compact_length in Pos;unfold compact_bytes;rewrite Buf;rewrite Len in Pos;exact(Size Pos).
Qed.
Theorem witness_finish_waiting {F}(s t:state 64 F)(frames:list word64)hp next live kinds n q:
mapped s ->has_word s(strlit "top")q ->has_word s(strlit "nd")n ->
heap_ptr_at s hp ->trie_blocks(w2n hp)live kinds ->holds(trie_graph_assertion kinds live)(memory s) ->
live n ->w2n hp<=w2n heap_limit ->w2n hp<=w2n next ->
keccak_scratch_layout s sponge_state_address sponge_pad_address sponge_frontier ->finish_data s q n ->
evaluate(fill_finish_call,s)=(None,t) ->(forall fr,List.In fr frames ->waiting_indexed_frame s fr hp live kinds) ->
forall fr,List.In fr frames ->waiting_indexed_frame t fr next live kinds.
Proof.
intros M Top Nd Hp Blocks Graph In Cap Grow Lay Data Run Old fr Member;specialize(Old fr Member).
pose proof Old as(Low & Room & _);apply(frame_waiting_indexed s t fr hp next live kinds Old).
- intros off O;apply(witness_finish_scratch s t hp live kinds n q M Top Nd Hp Blocks Graph In Cap Lay Data Run).
rewrite frame_slot_offset by lia;lia.
- intros Susp;exact(witness_finish_suspended s t hp next live kinds n q fr M Top Nd Hp Blocks Graph In Cap Grow Low Room Lay Data Susp Run).
Qed.
(* Scan: only the frame cursor fr+16 changes. *)
Theorem witness_scan_pool {F}(s t:state 64 F) ws hp lo hi sp live kinds fr rest:
mapped s ->packed_walk s sp(fr::rest) ->witness_pool s ws hp lo hi live kinds ->
w2n hp<=w2n heap_limit ->evaluate(scan_choices,s)=(None,t) ->
packed_walk t sp(fr::rest) /\witness_pool t ws hp lo hi live kinds /\forall a,a<>(fr+n2w 16)%w ->memory t a=memory s a.
Proof.
intros M Stack Pool Cap Run;pose proof Pool as(Hp & _).
pose proof Stack as(Sp & Low & Top & Base & NZ & Parent & Tail).
pose proof(packed_rlp_space _ _ _ Tail)as Room.
assert(W:forall a,a<>(fr+n2w 16)%w ->memory t a=memory s a)by(intros;apply(scan_frame_cell s t fr _ (proj1 M) Top);assumption).
assert(Ht:heap_ptr_at t hp)by(unfold heap_ptr_at;rewrite(full_globals_sound (strlit "heap_ptr") _ (preserves_key_sound _ 4) scan_choices (scan_preserves_pointer (strlit "heap_ptr") ltac:(cbn;auto)) s t None (proj1 M) Run);exact Hp).
assert(Old:forall a,w2n a+8<=w2n hp ->memory t a=memory s a).
{ intros a B;apply W;intros ->;rewrite frame_slot_offset in B by(unfold scratchEnd in Room;change(dimword 64)with 18446744073709551616;lia).
change(w2n hp<=2952790016)in Cap;change(2952790016<=w2n sp)in Low;lia. }
exact(conj(packed_scan s t sp fr rest (proj1 M) Stack Run)(conj(witness_pool_frame s t ws hp hp lo hi live kinds Pool(N.le_refl _)Ht Old)W)).
Qed.
Theorem witness_scan_frame {F}(s t:state 64 F) ws hp lo hi sp live kinds fr rest node i:
mapped s ->packed_walk s sp(fr::rest) ->witness_pool s ws hp lo hi live kinds ->
w2n hp<=w2n heap_limit ->live node ->has_word s(strlit "nd")node ->
has_word s(strlit "k")(trie_block_tag(kinds node)) ->has_word s(strlit "found")(n2w 0) ->
memory s(fr+n2w 8)%w=Word node ->memory s(fr+n2w 16)%w=Word(n2w i) ->i<=16 ->
indexed_frame_data s fr node hp live kinds ->evaluate(scan_choices,s)=(None,t) ->
indexed_frame_data t fr node hp live kinds /\(exists j,j<=16 /\memory t(fr+n2w 16)%w=Word(n2w j)) /\
tag_selection t live(memory t) /\memory t(fr+n2w 8)%w=Word node.
Proof.
intros M Stack Pool Cap In Nd Tag Zero Ncell Cur B Saved Run.
pose proof Pool as(Hp & _ & _ & _ & _ & _ & (Blocks & Graph & _) & _).
destruct(witness_scan_selection s t hp live kinds node fr sp rest i M Hp Blocks Graph Stack Cap In Nd Tag Zero Cur B Run)as(J & Sel).
destruct(witness_scan_pool s t ws hp lo hi sp live kinds fr rest M Stack Pool Cap Run)as(_ & _ & W).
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


(* Pop: publication keeps the pool and every waiting ancestor. *)




(* One full iteration of rlp_walk keeps the witness pool and the frame invariant. *)
End Qz1035.

Module Qz1036.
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
Import Qz3cd.
Local Lemma normal_sequence {F} a b (s u t:state 64 F):evaluate(a,s)=(None,u) ->evaluate(b,u)=(None,t) ->evaluate(Seq a b,s)=(None,t).
Proof. intros H B;rewrite evaluate_eqn;cbn [evaluate_body];rewrite fix_clock_evaluate,H;exact B. Qed.
Import Qz7e Qzb3f Qz82e Qz3d0 Qz347 Qz465 Qz2a0 Qz3ac.
Import Qz3ce Qz2a8 Qz40a Qz17 Qz1a3 Qzb40 Qz5f Qz778 Qz1d.
Import Qz42a Qz42d Qzb53.
Import Qzb65 Qzb61 Qz162 Qz8d4 Qz436.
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
Import Qz7f Qz1a3.
Import Qz5 Qz3 Qz1 Qz2a0 Qz17 Qza4 Qz3b1 Qz3b5 Qza17 Qz3ac Qz3ab Qz63 Qz2a6 Qz46 Qz195 Qz60.
Import Qzb29 Qzb28 Qzb31 Qzb2d Qzb30 Qzdb Qz29f Qz3d Qz7 Qz1b Qz4b.
Import Qzb32 Qz7f9 Qz465 Qz3e.
Import Qzb54 Qzb5a Qzb5b Qzb58 Qz921 Qz162 Qz400 Qz5f Qz3c8 Qz3f6 Qz3cd Qz42a Qz7e Qz1c8 Qz797 Qz89f Qz3f2 Qzb53 Qz436.
Import Parameters.
Import Qzb66 Qzb6d Qzb61 Qz8d4.
Import Qz320 Qz46b Qz3d0 Qz3cd Qzb65 Qzb5c Qzb3f Qz3ce Qzb83 Qzb5b Qzb5a Qzb58 Qz5eb Qz7e Qz1d Qz31f Qz100e Qzb85 Qzb64 Qz1c8 Qz1026.
Import Qz3cb Qz101d Qz1027 Qz1028 Qz1029.
Local Example first_checks:back_props gLT gTop /\back_props gTop gR3 /\back_props gR3 gR2 /\back_props gR2 gR1 /\back_props gR1 gR0 /\
back_props gR0 gFr /\back_props gFr gMk /\forallb(declaration_origin mL(fun _=>false))(functions guestAst)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Local Example first_sites:guest_sites gLT Qz1d.entry_call=[fill_loop_tail] /\guest_sites gTop Qz1d.entry_call=[top_dec] /\
guest_sites gR3 Qz1d.entry_call=[rb3] /\guest_sites gR2 Qz1d.entry_call=[rb2] /\guest_sites gR1 Qz1d.entry_call=[rb1] /\
guest_sites gR0 Qz1d.entry_call=[root_body] /\guest_sites gFr Qz1d.entry_call=[fr_dec] /\guest_sites gMk Qz1d.entry_call=[FB] /\
guest_sites sBad Qz1d.entry_call=[].
Proof. vm_compute;repeat split;reflexivity. Qed.
Local Example back_checks2:back_props mW mS /\back_props mS mF /\back_props mF mCh /\back_props mCh mK /\back_props mK mR /\back_props mR mL.
Proof. vm_compute;repeat split;reflexivity. Qed.
Local Example site_checks2:guest_sites mS Qz1d.entry_call=[scan_seq] /\guest_sites mF Qz1d.entry_call=[found_dec] /\
guest_sites mCh Qz1d.entry_call=[child_dec] /\guest_sites mK Qz1d.entry_call=[k_dec] /\
guest_sites mR Qz1d.entry_call=[rlp_walk] /\guest_sites mL Qz1d.entry_call=[walk_loop].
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
Import Qz7f Qz1a3.
Import Qz5 Qz3 Qz1 Qz2a0 Qz17 Qza4 Qz3b1 Qz3b5 Qza17 Qz3ac Qz3ab Qz63 Qz2a6 Qz46 Qz195 Qz60.
Import Qzb29 Qzb28 Qzb31 Qzb2d Qzb30 Qz436 Qzdb Qz29f Qz3d Qz7 Qz1b Qz4b.
Import Qzb32 Qz7f9 Qz465 Qz3e.
Import Qzb81 Qzb6d Qzb61 Qzb6c Qzb58 Qzb7f Qz77 Qz3c8 Qz921 Qz8d4 Qz400 Qz5f Qz162 Qzb42 Qz42a Qz3c Qz3cc Qz3f1 Qz37e Qz61 Qz3f6 Qz3f5.
Import Parameters.
Import Qzb70 Qzb75 Qzb77 Qzb7a Qzb6d Qzb80 Qzb7b Qzb7f Qzb6c Qzb61 Qz921 Qzb58 Qz3c8 Qz37e Qz5f Qz358 Qz3cb Qz8d4 Qz400 Qzb42 Qzb7d Qz3c6 Qz3cc Qz191 Qz61.
Import alignment.
Import Qzb7b Qzb7f Qz620 Qz61f.
Import Qz3f5.
Import Qzb5a Qz3c9.
Import Qzb73 Qzb74 Qzb6f Qzb6d Qz5f Qzb72 Qz4a.
Import Qzb47 Qzb43 Qz40a Qz43b.
Import Qzb76 Qzb6c Qzb42 Qz61.
Import Qzb68 Qzb69 Qzb6a Qzb5e Qz89f Qz623 Qz3ce Qz2a5 ProtectedGlobal.
Import Qzb67 Qz619.
Import Qzb59 Qzb33 Qzb55 Qz8d5 Qz87c Qz895 Qz908 Qz909 Qz90e Qz6be Qz6bc Qz54c.
Import Qz18 Qz358 Qzb7e Qzb79 Qz3cc Qz3c8 Qz37e.
Import Qzb7c Qz2 Qz387.
Import Qz684.
Import Qzb7d Qz3c Qz305.
Import Qzb78 Qz77 Qz3cb Qz191 Qz427 Qz40c Qz89a Qz39b Qz3f1 Qz3c5.
Import Qzb5f Qzb61 Qzb5d Qzb6b Qzb58 Qz42a Qz921 Qz8d4 Qz162 Qz400 Qz3f2.
Import Qz869.
Import finite_map alist.
Import Qz19d Qz1d Qz5 Qz3 Qz1 Qz7e Qz4bf Qz46c Qz87f Qz87e Qz87c Qz4b.
Import Qz1b Qz3a3 Qz159 Qz359 Qz881 Qz883 Qz62b.
Import Qz884 Qz37d Qz30c Qz96 Qz465 Qz7a.
Import Qz88d Qz31c Qz31f.
Import Qz887 Qz885 Qz88b Qz9a.
Import Qz892 Qz894 Qz893 Qz400 Qz39b Qz3fc Qz3fa Qz40c Qz46 Qz89e.
Import Qz88c Qz888 Qz86c Qz86f Qz89a Qz8a4 Qz62c Qz5f Qz61 Qz3c Qz3e Qz896 Qz72 Qz433.
Import Qz8a6 Qz62a Qz37e Qz86d Qz617 Qz382 Qz625 Qz626 Qz3c5 Qz4c Qz38a Qzca.
Import Qz8ad Qz8ac Qz8ae Qz880 Qz882 Qz86b Qz4be Qz6be Qzba.
Import Qz8af Qz4d.
Import Qz320 Qz2f4 Qz46b Qzc Qz34f Qz8a5.
Import Qz8b0 Qz8b1 Qz8b2 Qz8a9 Qz8ab Qz8b3 Qz870 Qz8b4 Qz1a3 Qz8a1 Qz886.
Import Qz8c0 Qz89d Qz63 Qz89c Qz89f Qz40a Qz891.
Import Qz8c1.
Import Qz8c6 Qz8c5 Qz23b Qz3ab.
Import Qz8c8 Qz8c9 Qz8c4 Qz8c7 Qz8bd.
Import Qz9ed Qza22 Qza20 Qz436 Qz681 Qz183 Qz7f Qz17 Qz196 Qz7 Qz437 Qz3ac Qzdb Qz6b0 Qz22 Qz2ff Qz6af.
Import SourceSemantics.
Import Qz3fa Qza07 Qz89e Qza13 Qz17e Qz3ac Qza10 Qz29e Qz356 Qz72 Qz2a0 Qz49 Qz93.

Import Qz40d Qz407 Qz427 Qzb42.
Import Qz50e Qz3c8 Qz3f6.
Import Qzb47 Qzb46 Qz61e Qz8c.
Import Qzb5d Qzb5e Qz620 Qz61f Qz921 Qz909.
Import Qzb67 Qzb55 Qzb33 Qzb59 Qz8d4 Qz39b Qz42a Qz619 Qz400 Qz3f2 Qz162.
Import panSem.
Import asm.
Import Qzc21 Qzb78 Qz346 Qz684 Qz2f9.
Import Qzb58 Qz42a Qz61f Qz3f3 Qz921 Qz162 Qz5f Qz400 Qz427 Qz3f7 Qz425 Qz89f.
Import Qzb82 Qzb81 Qzb80 Qzb7b Qzb74 Qzb75 Qzb76 Qzb77 Qzb6b Qzb69 Qzb5a Qzb7f Qzb7d Qzb7c Qzb7e Qzb79 Qzb6c Qzb47 Qzb5d Qzb46 Qzb5f Qzb6a Qz102b Qzb61 Qz1033 Qzc3f Qzc3e.
Import Qzb33 Qz8d4 Qz39b Qz40c.
Import Qz3 Qz7f Qz153 Qz157 Qz159 Qz15a Qz15b Qz4c Qz4d.
Import Qz15d Qz4b Qz63 Qz5 Qz64 Qz15c.
Import Qzd7 Qz241 Qze6 Qz49 Qz1 Qz191 Qz1a2 Qz19b Qz195 Qz7e Qz243.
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
Import Qz3ae Qz3ad.
Import Qz148 Qz10c.
Import Qz14f Qz17e.
Import Qz3b0 Qz3d2.
Import Qz3e Qz3d7 Qz3d4 Qz3d5 Qz3d6.
Import Qz3da.
Import Qz3db Qz3d9 Qz3dc.
Import Qz3dd.
Import Qz3de Qz3ba.
Import Qz3df.
Import Qz3e0 Qz3e2 Qz3e1.
Import Qz3e3.
Import Qz3b7 Qz3bb Qz3d8.
Import Qz3be.
Import Qz3c2 Qz3e5 Qz3e6.
Import Qz3e7 Qz3bf Qz3c1 Qz3c4.
Import Qz3e8.
Import Qz3e9 Qz3ea Qz3eb.
Import Qz3ee Qz3f3.
Import Qz61 Qz3f1 Qz9a Qz3f4 Qz3f6 Qz3cb Qz3c8 Qz7a Qz37e Qz3cc.
Import Qz3e4 Qz3b8 Qz3cd Qz3ec.
Import Qz3f7 Qz425 Qz429 Qz426 Qz423.
Import Qz412 Qz41a Qz422 Qz3bd.
Import Qz40c Qz61a Qz61d Qz402 Qz407 Qz408 Qz40d.
Import Qz61e Qz620 Qz61f Qz40a Qz357 Qz356.
Import Qz4a Qz71 Qz3ce Qz3c9 Qz3f5 Qz358 Qz94 Qz77 Qz2f9.
Import Qz8c9 Qz8ce.
Import Qz427.
Import Qz3c5 Qz49 Qz3ac Qz2a0.
Import Qzb59 Qz619.
Import Qzb55 Qzb33 Qz8d4 Qz39b Qz42a Qz624 Qzb46 Qz622 Qz3fa Qz400 Qz3f2 Qz162 Qz909.
Import Base.
Import Qzb33 Qz8d4 Qz39b Qz346 Qz29f Qz46b Qzc00.
Import Qzb59 Qz162 Qz623 Qz8d5 Qzb67 Qzb5e Qzc01 Qz1034.
Import Qz4b Qz63 Qz5 Qz1.
Import Qz94 Qz49 Qz4a Qz2f9 Qz356 Qz72 Qz17.
Import Qz3.
Import Qz357 Qz3c Qz95 Qz105 Qz77.
Import Qz358 Qz359 Qz7e Qz38b Qz7a Qz30f Qz303 Qz78 Qz304 Qz1d9 Qzc Qz7b.
Import Qz387 Qz8c Qz249.
Import Qzd7 Qze6 Qz3b6.
Import Qz3e.
Import panProps.
Import Qz60 Qz37f Qz386 Qz4d Qz2.

Import Qz3ba.
Import Qz3ca.
Import Qz851 Qz19d Qz854 Qz853 Qz191.
Import Qz855.

Import Qz2c8 Qz248 Qz3a2 Qz2ff.
Import Qz852.


Import Qz319.
Import Qzb82 Qzb81 Qzb6c Qzb80 Qzb7b Qzb70 Qz7a Qz61 Qz3f1 Qz93e.
Import Qzb Qz1021 Qz303.
Import Qz2f4.
Import Qz3b7 Qz7f Qz4c Qze5 Qza4.
Import Qz3b8 Qz3b9.
Import Qz123 Qz1b Qz7 Qz77 Qz31 Qz29f Qz3ae Qz51 Qz33d.
Import Qz64 Qz46.
Import Qzca Qz3bc Qz75 Qz3bb.
Import Qz3bd Qz3bf Qz3be Qz3c0 Qz3c1.
Import Qz3c2.
Import Qz3c3 Qz3c4 Qz3c5.
Import Qz3c6.
Import Qz3c7 ProtectedGlobal Qz37e Qz2a5.
Import Qz3c9 Qz3cc Qz9a.

Import Qz82e Qz347 Qz465 Qz2a0 Qz3ac.
Import Qz2a8 Qz40a Qz17 Qzb40 Qz778.
Import Qz42d.

Import Qzb54 Qz921 Qz162 Qz400 Qz5f Qz3c8 Qz3f6 Qz42a Qz797 Qz89f Qz3f2 Qzb53 Qz436.
Import Qzb66 Qzb6d Qzb61 Qz8d4.
Import Qz320 Qz46b Qz3d0 Qz3cd Qzb65 Qzb5c Qzb3f Qz3ce Qzb83 Qzb5b Qzb5a Qzb58 Qz5eb Qz1d Qz31f Qz100e Qzb85 Qzb64 Qz1c8 Qz1026.
Import Qz3cb Qz101d.
Import Qz7e.
Import Qz1a3 Qz1027 Qz1028 Qz1029 Qz1034 Qz1035.
Local Opaque evaluate guest_table.
Import Qz50.


(* First loop head of a fill: the recovered entry x gives loop_inv when typed and wloop_inv when it is a witness root. *)


(* Attribution over reached loop heads, carrying both owner classes. *)




(* Owner classes per reached fill: typed root, local measured finish sites, or witness root. *)


(* Eligible witness roots. With the shared fill setup (reached_fill_setup) and the root's nonzero tag
   (reached_fill_eligible_origin), a fill is a witness root once the installed forest holds at its entry. *)




(* The pool depends only on memory and globals, so it transports from the mpt_root caller frame (state_frame) to the fill. *)
End Qz1036.

Module Qz1037.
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
Import Qz7f Qz1a3.
Import Qz5 Qz3 Qz1 Qz2a0 Qz17 Qza4 Qz3b1 Qz3b5 Qza17 Qz3ac Qz3ab Qz63 Qz2a6 Qz46 Qz195 Qz60.
Import Qzb29 Qzb28 Qzb31 Qzb2d Qzb30 Qz436 Qzdb Qz29f Qz3d Qz7 Qz1b Qz4b.
Import Qzb32 Qz7f9 Qz465 Qz3e.
Import Qzb81 Qzb6d Qzb61 Qzb6c Qzb58 Qzb7f Qz77 Qz3c8 Qz921 Qz8d4 Qz400 Qz5f Qz162 Qzb42 Qz42a Qz3c Qz3cc Qz3f1 Qz37e Qz61 Qz3f6 Qz3f5.
Import Parameters.
Import Qzb70 Qzb75 Qzb77 Qzb7a Qzb6d Qzb80 Qzb7b Qzb7f Qzb6c Qzb61 Qz921 Qzb58 Qz3c8 Qz37e Qz5f Qz358 Qz3cb Qz8d4 Qz400 Qzb42 Qzb7d Qz3c6 Qz3cc Qz191 Qz61.
Import alignment.
Import Qzb7b Qzb7f Qz620 Qz61f.
Import Qz3f5.
Import Qzb5a Qz3c9.
Import Qzb73 Qzb74 Qzb6f Qzb6d Qz5f Qzb72 Qz4a.
Import Qzb47 Qzb43 Qz40a Qz43b.
Import Qzb76 Qzb6c Qzb42 Qz61.
Import Qzb68 Qzb69 Qzb6a Qzb5e Qz89f Qz623 Qz3ce Qz2a5 ProtectedGlobal.
Import Qzb67 Qz619.
Import Qzb59 Qzb33 Qzb55 Qz8d5 Qz87c Qz895 Qz908 Qz909 Qz90e Qz6be Qz6bc Qz54c.
Import Qz18 Qz358 Qzb7e Qzb79 Qz3cc Qz3c8 Qz37e.
Import Qzb7c Qz2 Qz387.
Import Qz684.
Import Qzb7d Qz3c Qz305.
Import Qzb78 Qz77 Qz3cb Qz191 Qz427 Qz40c Qz89a Qz39b Qz3f1 Qz3c5.
Import Qzb5f Qzb61 Qzb5d Qzb6b Qzb58 Qz42a Qz921 Qz8d4 Qz162 Qz400 Qz3f2.
Import Qz869.
Import finite_map alist.
Import Qz19d Qz1d Qz5 Qz3 Qz1 Qz7e Qz4bf Qz46c Qz87f Qz87e Qz87c Qz4b.
Import Qz1b Qz3a3 Qz159 Qz359 Qz881 Qz883 Qz62b.
Import Qz884 Qz37d Qz30c Qz96 Qz465 Qz7a.
Import Qz88d Qz31c Qz31f.
Import Qz887 Qz885 Qz88b Qz9a.
Import Qz892 Qz894 Qz893 Qz400 Qz39b Qz3fc Qz3fa Qz40c Qz46 Qz89e.
Import Qz88c Qz888 Qz86c Qz86f Qz89a Qz8a4 Qz62c Qz5f Qz61 Qz3c Qz3e Qz896 Qz72 Qz433.
Import Qz8a6 Qz62a Qz37e Qz86d Qz617 Qz382 Qz625 Qz626 Qz3c5 Qz4c Qz38a Qzca.
Import Qz8ad Qz8ac Qz8ae Qz880 Qz882 Qz86b Qz4be Qz6be Qzba.
Import Qz8af Qz4d.
Import Qz320 Qz2f4 Qz46b Qzc Qz34f Qz8a5.
Import Qz8b0 Qz8b1 Qz8b2 Qz8a9 Qz8ab Qz8b3 Qz870 Qz8b4 Qz1a3 Qz8a1 Qz886.
Import Qz8c0 Qz89d Qz63 Qz89c Qz89f Qz40a Qz891.
Import Qz8c1.
Import Qz8c6 Qz8c5 Qz23b Qz3ab.
Import Qz8c8 Qz8c9 Qz8c4 Qz8c7 Qz8bd.
Import Qz9ed Qza22 Qza20 Qz436 Qz681 Qz183 Qz7f Qz17 Qz196 Qz7 Qz437 Qz3ac Qzdb Qz6b0 Qz22 Qz2ff Qz6af.
Import SourceSemantics.
Import Qz3fa Qza07 Qz89e Qza13 Qz17e Qz3ac Qza10 Qz29e Qz356 Qz72 Qz2a0 Qz49 Qz93.

Import Qz40d Qz407 Qz427 Qzb42.
Import Qz50e Qz3c8 Qz3f6.
Import Qzb47 Qzb46 Qz61e Qz8c.
Import Qzb5d Qzb5e Qz620 Qz61f Qz921 Qz909.
Import Qzb67 Qzb55 Qzb33 Qzb59 Qz8d4 Qz39b Qz42a Qz619 Qz400 Qz3f2 Qz162.
Import panSem.
Import asm.
Import Qzc21 Qzb78 Qz346 Qz684 Qz2f9.
Import Qzb58 Qz42a Qz61f Qz3f3 Qz921 Qz162 Qz5f Qz400 Qz427 Qz3f7 Qz425 Qz89f.
Import Qzb82 Qzb81 Qzb80 Qzb7b Qzb74 Qzb75 Qzb76 Qzb77 Qzb6b Qzb69 Qzb5a Qzb7f Qzb7d Qzb7c Qzb7e Qzb79 Qzb6c Qzb47 Qzb5d Qzb46 Qzb5f Qzb6a Qz102b Qzb61 Qz1033 Qzc3f Qzc3e.
Import Qza4 Qz3b1 Qz3b5 Qza17 Qz3ac Qz3ab Qz2a6.
Import Qzb29 Qzb28 Qzb31 Qzb2d Qzb30 Qz436 Qz7.
Import Qzb33 Qz8d4 Qz39b Qz40c.
Import Qz3 Qz7f Qz153 Qz157 Qz159 Qz15a Qz15b Qz4c Qz4d.
Import Qz15d Qz4b Qz63 Qz5 Qz64 Qz15c.
Import Qzd7 Qz241 Qze6 Qz49 Qz1 Qz191 Qz1a2 Qz19b Qz195 Qz7e Qz243.
Import Qz3c Qz60 Qz1b Qz2a0.
Import Qz38d Qz38e Qz12 Qz38c Qz46 Qz17 Qz321 Qz51 Qz52 Qz58 Qz96 Qz72 Qz1c8.
Import Qz29f Qz3d Qzdb Qz131.
Import Parameters SourceSemantics.

Import Qz387 Qz18d Qz18c Qz31 Qz194 Qz390 Qz2a5 ProtectedGlobal.
Import Qz393.
Import Qz395 Qz391 Qz64 Qz4d Qz396.
Import Qza5 Qza6 Qz65 Qz66 Qz6f Qz6c Qz5a Qz8c Qz8b.
Import Qz397 Qz398 Qz97.
Import Qz399.
Import Qz39a Qz39c Qz39e.
Import Qz39f Qz3a0.
Import Qz3a1 Qz1b0 Qz3a2 Qz248 Qz3a5.
Import Qz3a6 Qz1c7.
Import Qz3a8.
Import Qz3ab Qz3a9 Qza4 Qz384.
Import Qz3ae Qz3ad.
Import Qz148 Qz10c.
Import Qz14f Qz17e.
Import Qz3b0 Qz3d2.
Import Qz3d7 Qz3d4 Qz3d5 Qz3d6.
Import Qz3da.
Import Qz3db Qz3d9 Qz3dc.
Import Qz3dd.
Import Qz3de Qz3ba.
Import Qz3df.
Import Qz3e0 Qz3e2 Qz3e1.
Import Qz3e3.
Import Qz3b7 Qz3bb Qz3d8.
Import Qz3be.
Import Qz3c2 Qz3e5 Qz3e6.
Import Qz3e7 Qz3bf Qz3c1 Qz3c4.
Import Qz3e8.
Import Qz3e9 Qz3ea Qz3eb.
Import Qz3ee Qz3f3.
Import Qz3f1 Qz9a Qz3f4 Qz3f6 Qz3cb Qz3c8 Qz3cc.
Import Qz3e4 Qz3b8 Qz3cd Qz3ec.
Import Qz3f7 Qz425 Qz429 Qz426 Qz423.
Import Qz412 Qz41a Qz422 Qz3bd.
Import Qz61a Qz61d Qz402 Qz407 Qz408 Qz40d.
Import Qz61e Qz620 Qz61f Qz357 Qz356.
Import Qz4a Qz71 Qz3ce Qz3c9 Qz3f5 Qz358 Qz94 Qz77 Qz2f9.
Import Qz19d Qz1d Qz5 Qz3 Qz1 Qz196 Qz7e Qz4bf Qz46c Qz87f Qz87e Qz87c Qz4b.
Import Qz1b Qz3a3 Qz159 Qz359 Qz17 Qz881 Qz883 Qz62b Qz7f.
Import Qz884 Qz37d Qz30c Qz96 Qz465 Qz7a.
Import Qz88d Qz320 Qz46b Qz34f Qz31c Qz887 Qz31f.
Import Qz892 Qz894 Qz893 Qz436 Qz3fc Qz40c Qz46 Qz89e.
Import Qz88c Qz888 Qz86c Qz86f Qz89a Qz8a4 Qz62c Qz5f Qz61 Qz3c Qz3e Qz896 Qz72 Qz433.
Import Qz8a6 Qz62a Qz37e Qz86d Qz617 Qz382 Qz625 Qz626 Qz4c Qz38a Qzca.
Import Qz8ad Qz8ac Qz8ae Qz880 Qz882 Qz8a5 Qz86b Qz4be Qz6be Qzba.
Import Qz8b0 Qz8b1 Qz8b2 Qz8a9 Qz8ab Qz8b3 Qz870 Qz8b4 Qz1a3 Qz8a1 Qz886.
Import Qz8c0 Qz89d Qz63 Qz89c Qz89f Qz40a Qz891.
Import Qz8c9 Qz8ce.
Import Qz427.
Import Qz3c5 Qz49 Qz3ac Qz2a0.
Import Qzb59 Qz619.
Import Qzb55 Qzb33 Qz8d4 Qz39b Qz42a Qz624 Qzb46 Qz622 Qz3fa Qz400 Qz3f2 Qz162 Qz909.
Import Base.
Import Qzb33 Qz8d4 Qz39b Qz346 Qz29f Qz46b Qzc00 Qz3 Qz5 Qz1.
Import Qzb59 Qz162 Qz623 Qz8d5 Qzb67 Qzb5e Qzc01 Qz1034.
Import alignment.
Import Parameters SourceSemantics.
Import Qz1034 Qz1035 Qz872 Qz5e1 Qzb55 Qzb56 Qzb57 Qzb33 Qz3dd Qz328 Qz427 Qzc01.
Open Scope N_scope.
Local Opaque evaluate guest_table.
(* Value footprints disjoint from every live node, under a heap ceiling. A nonempty value occupies the aligned words
   [byte_align ptr, value_end ptr len); value_end<=hp also rules out wrap. This replaces the split "values below h,
   nodes above h+16", which fails once mpt_set interleaves fresh value buffers with fresh nodes. *)
Definition value_end(ptr len:word64):N:=(w2n ptr+w2n len+7)/8*8.
Definition dv_range(hp:word64) kinds (live:word64->Prop)(ptr len:word64):Prop:=w2n len<=heapEnd /\
((n2w 0<+len)%w=true ->ordinaryDomain(byte_align ptr) /\w2n sponge_frontier<=w2n(byte_align ptr) /\value_end ptr len<=w2n hp /\
forall n,live n ->value_end ptr len<=w2n n \/w2n n+trie_block_bytes(kinds n)<=w2n(byte_align ptr)).
Definition disjoint_values(hp:word64)(kinds:word64->trie_block_kind)(live:word64->Prop):heap_assertion.
Proof.
refine {|cells:=trie_value_cells kinds live;holds:=fun m=>forall n off,live n ->trie_value_offset(kinds n)=Some off ->
ordinaryDomain(n+n2w off)%w /\ordinaryDomain(n+n2w(off+8))%w /\dv_range hp kinds live(theWord(m(n+n2w off)%w))(theWord(m(n+n2w(off+8))%w))|}.
intros m m' W H n off In Eq;destruct(H n off In Eq)as(A & B & V);split;[exact A|split;[exact B|]].
rewrite (W(n+n2w off)%w),(W(n+n2w(off+8))%w);[exact V|exists n,off;auto|exists n,off;auto].
Defined.
Lemma byte_align_w2n(p:word64):w2n(byte_align p)=w2n p/8*8.
Proof. unfold byte_align;rewrite w2n_align;reflexivity. Qed.
Lemma positive_length(len:word64):(n2w 0<+len)%w=true ->1<=w2n len.
Proof.
intros Pos;destruct(N.eq_dec(w2n len)0)as[Z|NZ];[|lia].
assert(E:len=n2w 0)by(rewrite <-(n2w_w2n len)at 1;now rewrite Z);subst len;discriminate Pos.
Qed.
(* The first word read lies inside the footprint. *)
Lemma value_end_first(ptr len:word64):(n2w 0<+len)%w=true ->w2n(byte_align ptr)+8<=value_end ptr len.
Proof.
intros Pos;pose proof(positive_length len Pos)as L;rewrite byte_align_w2n;unfold value_end.
assert(D:(w2n ptr+8)/8=w2n ptr/8+1)by(rewrite <-(N.div_add(w2n ptr)1 8)by discriminate;reflexivity).
assert(M:(w2n ptr+8)/8<=(w2n ptr+w2n len+7)/8)by(apply N.div_le_mono;[discriminate|lia]).
nia.
Qed.
Lemma value_end_le(ptr len:word64)(w:N):w2n ptr+w2n len<=w ->w mod 8=0 ->value_end ptr len<=w.
Proof.
intros B Al;unfold value_end.
assert(K:w=w/8*8)by(pose proof(N.div_mod w 8 ltac:(discriminate));lia).
assert(Le:(w2n ptr+w2n len+7)/8<=(w+7)/8)by(apply N.div_le_mono;[discriminate|lia]).
assert(E:(w+7)/8=w/8)by(rewrite K at 1;rewrite(N.div_add_l(w/8)8 7)by discriminate;change(7/8)with 0;lia).
lia.
Qed.
Lemma dv_raise hp hp' kinds live m:w2n hp<=w2n hp' ->holds(disjoint_values hp kinds live)m ->holds(disjoint_values hp' kinds live)m.
Proof.
intros G H n off In Eq;destruct(H n off In Eq)as(A & B & L & V);split;[exact A|split;[exact B|split;[exact L|]]].
intros Pos;destruct(V Pos)as(D & Sp & E & Dj);split;[exact D|split;[exact Sp|split;[lia|exact Dj]]].
Qed.
(* Compatibility: the decoded-witness split (values in [lo,hi], hi<=ws aligned, nodes at or above ws+40) is a sufficient case. *)


Lemma dv_leaf_input {F}(s:state 64 F) hp live kinds n:
mapped s ->trie_blocks(w2n hp)live kinds ->holds(trie_graph_assertion kinds live)(memory s) ->
holds(disjoint_values hp kinds live)(memory s) ->live n ->kinds n=leaf_block ->leaf_input s hp n.
Proof.
intros M (Room & _) Graph Values In K;specialize(Room n In);rewrite K in Room;cbn[trie_block_bytes]in Room.
destruct(Graph n In)as(Tag & _);rewrite K in Tag;specialize(Values n 48 In ltac:(rewrite K;reflexivity)).
change(ordinaryDomain(n+n2w 48)%w /\ordinaryDomain(n+n2w 56)%w /\dv_range hp kinds live(theWord(memory s(n+n2w 48)%w))(theWord(memory s(n+n2w 56)%w)))in Values.
destruct(memory s(n+n2w 48)%w)as[ptr]eqn:P;destruct(memory s(n+n2w 56)%w)as[len]eqn:L.
destruct Values as(Pd & Ld & Bound & First);change(w2n len<=heapEnd)in Bound.
destruct(first_at_from_domain s ptr len)as(f & Byte);[intro Pos;rewrite(proj2 M);exact(proj1(First Pos))|].
exists ptr,len,f;split;[destruct(memory s n);change(theWord(Word w)=n2w 1)in Tag;cbn[theWord]in Tag;congruence|].
split;[exact Room|split;[exact P|split;[exact L|split;[rewrite(proj2 M);exact Pd|split;[rewrite(proj2 M);exact Ld|split;[exact Byte|split;[|exact Bound]]]]]]].
intro Pos;cbn[theWord]in First;destruct(First Pos)as(_ & _ & E & _);pose proof(value_end_first ptr len Pos);lia.
Qed.
Theorem dv_branch_input {F}(s:state 64 F) hp kinds live node:
mapped s ->w2n hp<=w2n heap_limit ->(forall n,live n ->w2n sponge_frontier+16<=w2n n) ->
trie_blocks(w2n hp)live kinds ->holds(trie_graph_assertion kinds live)(memory s) ->
holds(disjoint_values hp kinds live)(memory s) ->holds(indexed_cache_nodes live)(memory s) ->
live node ->kinds node=branch_block ->(forall i,i<16 ->slot_at(memory s)node i<>node) ->
keccak_scratch_layout s sponge_state_address sponge_pad_address sponge_frontier ->
branch_input s node hp sponge_state_address sponge_pad_address.
Proof.
intros M Cap High (Fit & Apart) Graph Values Cache In K NotSelf (_ & _ & As & Ap & S & P).
destruct(Graph node In)as(Tag & Edges);rewrite K in Tag,Edges;cbn[stored_edges]in Edges.
assert(TagW:memory s node=Word(n2w 3))by(destruct(memory s node)as[w];change(w=n2w 3)in Tag;rewrite Tag;reflexivity).
specialize(Values node 160 In ltac:(rewrite K;reflexivity)).
change(ordinaryDomain(node+n2w 160)%w /\ordinaryDomain(node+n2w 168)%w /\dv_range hp kinds live(theWord(memory s(node+n2w 160)%w))(theWord(memory s(node+n2w 168)%w)))in Values.
destruct Values as(_ & _ & Length & Value).
assert(Geo:forall c,live c ->32<=trie_block_bytes(kinds c) /\w2n c+trie_block_bytes(kinds c)<=w2n hp /\w2n sponge_frontier+16<=w2n c)
by(intros c H;auto using trie_minimum_block).
destruct(Geo node In)as(_ & Size & Above);rewrite K in Size;cbn[trie_block_bytes]in Size.
pose proof(Cache node In)as(Al & _).
apply(branch_pool_input s (fun c=>live c /\c<>node) node hp _ _ M).
split;[change sourceBase with 2701131776;change(w2n sponge_frontier)with 2701132496 in Above;lia|split;[exact Al|split;[exact Size|split;[exact Cap|split;[exact As|split;[exact Ap|split;[unfold after_workspace;lia|split;[exact TagW|split;[exact Length|]]]]]]]]].
split.
- intros Pos;destruct(Value Pos)as(Dom & Spg & End & Disj);pose proof(value_end_first(theWord(memory s(node+n2w 160)%w))_ Pos)as First.
split;[rewrite(proj2 M);exact Dom|split;[lia|split;[unfold after_workspace;lia|]]].
destruct(Disj node In)as[E|E];[left;lia|right;rewrite K in E;cbn[trie_block_bytes]in E;exact E].
- split;[intros i I Non;destruct(Edges i I)as[Zero|Member];[contradiction|split;[exact Member|apply NotSelf;exact I]]|].
split.
+ intros c (Ic & Ne);destruct(Geo c Ic)as(Min & FitC & Hi);destruct(Cache c Ic)as(_ & Dom & Len).
split;[lia|split;[unfold after_workspace;lia|split;[destruct(Apart c node Ic In Ne)as[X|X];[left;lia|right;rewrite K in X;exact X]|split;[exact Dom|split;[exact Len|]]]]].
intros Pos;destruct(Value Pos)as(_ & _ & _ & Disj);pose proof(value_end_first(theWord(memory s(node+n2w 160)%w))_ Pos)as First.
destruct(Disj c Ic)as[E|E];[left;lia|right;lia].
+ intros c d (Ic & _) (Id & _);destruct(decide(c=d))as[Eq|Ne];[left;exact Eq|right;destruct(Geo c Ic), (Geo d Id);destruct(Apart c d Ic Id Ne);unfold disjoint_intervals;lia].
Qed.
(* The disjoint-value pool. *)
Definition dv_pool {F}(s:state 64 F)(hp:word64) live kinds:=
heap_ptr_at s hp /\trie_blocks(w2n hp)live kinds /\holds(trie_graph_assertion kinds live)(memory s) /\
(forall n,live n ->w2n sponge_frontier+16<=w2n n) /\holds(disjoint_values hp kinds live)(memory s) /\
holds(indexed_cache_nodes live)(memory s) /\witness_edges s live kinds.
Theorem dv_pool_begin {F}(s:state 64 F) hp live kinds node:
mapped s ->dv_pool s hp live kinds ->w2n hp<=w2n heap_limit ->live node ->memory s node<>panSem.Word(n2w 0) ->
keccak_scratch_layout s sponge_state_address sponge_pad_address sponge_frontier ->begin_input s node hp.
Proof.
intros M (H & Blocks & Graph & High & V & Cache & Edges) Cap In NonHash Layout.
pose proof(Edges node In)as Ed;destruct(kinds node)eqn:K.
- exfalso;apply NonHash;pose proof(proj1(Graph node In))as Tag;rewrite K in Tag.
destruct(memory s node)as[w];change(w=n2w 0)in Tag;now subst.
- left;exact(dv_leaf_input s hp live kinds node M Blocks Graph V In K).
- right;exists sponge_state_address,sponge_pad_address;split;[exact(proj1 Layout)|split;[exact(proj1(proj2 Layout))|left]].
rename Ed into E;destruct(memory s(node+n2w 48)%w)as[c]eqn:Child;change(c<>node)in E.
destruct(decide(c=n2w 0))as[->|Non].
+ pose proof(proj1 Blocks node In)as Size;rewrite K in Size;cbn[trie_block_bytes]in Size.
pose proof(High node In);pose proof(proj1(Cache node In))as Al;pose proof(proj1(Graph node In))as T;rewrite K in T.
apply(null_indexed_extension s node hp M ltac:(lia) Al Size Cap);[destruct(memory s node)as[w];change(w=n2w 2)in T;rewrite T;reflexivity|exact Child].
+ exact(indexed_extension_input s sponge_frontier hp kinds live node c M(N.le_refl _)Cap High Blocks Graph Cache In K Child Non E Layout).
- right;exists sponge_state_address,sponge_pad_address;split;[exact(proj1 Layout)|split;[exact(proj1(proj2 Layout))|right;split]].
+ pose proof(proj1 Blocks node In)as Size;rewrite K in Size;cbn[trie_block_bytes]in Size;lia.
+ exact(dv_branch_input s hp kinds live node M Cap High Blocks Graph V Cache In K Ed Layout).
Qed.
Theorem dv_pool_frame {F}(s t:state 64 F) hp next live kinds:
dv_pool s hp live kinds ->w2n hp<=w2n next ->heap_ptr_at t next ->
(forall a,w2n a+8<=w2n hp ->memory t a=memory s a) ->dv_pool t next live kinds.
Proof.
intros(H & Blocks & Graph & High & Values & Cache & Edges) Grow Next Old;pose proof(w2n_lt hp)as Limit.
assert(Field:forall n off,live n ->off+8<=trie_block_bytes(kinds n) ->memory t(n+n2w off)%w=memory s(n+n2w off)%w).
{ intros n off I Fit;pose proof(proj1 Blocks n I);apply Old;rewrite frame_slot_offset by lia;lia. }
assert(G:forall a,structural_cell kinds live a ->memory t a=memory s a).
{ intros a(n & In & Edge);pose proof(proj1 Blocks n In);destruct(structural_word_in_block(kinds n)n a ltac:(lia) Edge);apply Old;lia. }
split;[exact Next|split;[split;[intros n I;pose proof(proj1 Blocks n I);lia|exact(proj2 Blocks)]|split;[|split;[exact High|split;[|split]]]]].
- exact(holds_local (trie_graph_assertion kinds live) (memory s) (memory t) G Graph).
- apply(dv_raise hp next kinds live _ Grow);apply(holds_local (disjoint_values hp kinds live)(memory s)(memory t));[|exact Values].
intros a Cell;destruct(trie_value_cell_offset _ _ _ Cell)as(n & off & I & -> & Fit & _);exact(Field n off I Fit).
- apply(holds_local (indexed_cache_nodes live)(memory s)(memory t));[|exact Cache];intros a(n & I & ->);apply Field;[assumption|pose proof(trie_minimum_block(kinds n));lia].
- intros n I;pose proof(Edges n I)as E;destruct(kinds n)eqn:K;try exact E.
+ rewrite G;[exact E|exists n;split;[exact I|right;rewrite K;reflexivity]].
+ intros i B;unfold slot_at;rewrite G;[exact(E i B)|exists n;split;[exact I|right;rewrite K;exists i;auto]].
Qed.
(* Publication keeps the pool: the finish call writes only the finished node's cache fields (8/16/24) and fresh heap, so
   graph, edge clauses and value pointers survive, the cached length of the finished node is bounded, and the value
   footprints stay below the (grown) ceiling. *)
Theorem dv_pool_finish {F}(s t:state 64 F) hp live kinds fr node:
mapped s ->dv_pool s hp live kinds ->w2n hp<=w2n heap_limit ->live node ->
keccak_scratch_layout s sponge_state_address sponge_pad_address sponge_frontier ->
has_word s(strlit "top")fr ->has_word s(strlit "nd")node ->finish_data s fr node ->evaluate(fill_finish_call,s)=(None,t) ->
exists next,w2n hp<=w2n next<=w2n heap_limit /\dv_pool t next live kinds.
Proof.
intros M (H & Blocks & Graph & High & Values & Cache & Edges) Cap In Layout Top Nd Data Run.
assert(Nodes:forall n,live n ->w2n sponge_frontier<=w2n n)by(intros n I;pose proof(High n I);lia).
destruct(walk_heap_monotone fill_finish_call s t hp None ltac:(vm_compute;reflexivity) M H Cap Run Logic.I)as(next & Next & Growth).
assert(Field:forall n off,live n ->off+8<=trie_block_bytes(kinds n) ->(node<>n \/(off<>8 /\off<>16)) ->off<>24 ->
memory t(n+n2w off)%w=memory s(n+n2w off)%w).
{ intros n off Nn Fit O O24;exact(indexed_finish_cell s t hp live kinds fr node n off M H Blocks Graph Nodes In Nn Fit O O24 Layout Top Nd Data Run). }
assert(Frame:forall a,structural_cell kinds live a ->memory t a=memory s a).
{ intros a(n & Nn & [->|E]).
- pose proof(Field n 0 Nn ltac:(pose proof(trie_minimum_block(kinds n));lia) ltac:(right;lia) ltac:(lia))as W;rewrite(proj1 WORD_ADD_0)in W;exact W.
- destruct(kinds n)eqn:K in E;try contradiction.
+ subst a;exact(Field n 48 Nn ltac:(rewrite K;cbn[trie_block_bytes];lia) ltac:(right;lia) ltac:(lia)).
+ destruct E as(i & I & ->);exact(Field n (32+i*8) Nn ltac:(rewrite K;cbn[trie_block_bytes];lia) ltac:(right;lia) ltac:(lia)). }
exists next;split;[exact Growth|].
split;[exact Next|split;[split;[intros n I;pose proof(proj1 Blocks n I);lia|exact(proj2 Blocks)]|split;[|split;[exact High|split;[|split]]]]].
- exact(holds_local (trie_graph_assertion kinds live) (memory s) (memory t) Frame Graph).
- apply(dv_raise hp next kinds live _ (proj1 Growth));apply(holds_local (disjoint_values hp kinds live)(memory s)(memory t));[|exact Values].
intros a Cell;destruct(trie_value_cell_offset _ _ _ Cell)as(n & off & Nn & -> & Fit & K).
apply Field;[exact Nn|exact Fit| |];destruct K as[[_ L]|[_ L]];intuition lia.
- intros n Nn;destruct(Cache n Nn)as(Al & Dom & Old);split;[exact Al|split;[exact Dom|]].
destruct(decide(n=node))as[->|Ne].
+ destruct(finish_call_packet s t fr node M Top Nd Data Run)as(buf & bytes & _ & Room & _ & Len & _).
rewrite Len;change(w2n(n2w bytes:word64)<=heapEnd);change(w2n heap_limit)with 2952790016 in Room;rewrite w2n_n2w,N.mod_small;[change heapEnd with 33806089704;lia|change(dimword 64)with 18446744073709551616;lia].
+ pose proof(trie_minimum_block(kinds n))as Size.
rewrite(Field n 16 Nn ltac:(lia) (or_introl(not_eq_sym Ne)) ltac:(lia));exact Old.
- intros n Nn;pose proof(Edges n Nn)as E;destruct(kinds n)eqn:K;try exact E.
+ rewrite Frame;[exact E|exists n;split;[exact Nn|right;rewrite K;reflexivity]].
+ intros i I;unfold slot_at;rewrite Frame;[exact(E i I)|exists n;split;[exact Nn|right;rewrite K;exists i;auto]].
Qed.
(* Compatibility: the published witness split gives the disjoint-value pool. *)


Theorem dv_resume_frame {F}(s:state 64 F)(hp fp sp:word 64) fr node live kinds:
mapped s ->arena_pointers s hp fp sp ->ordered_arenas hp fp sp ->dv_pool s hp live kinds ->live node ->
keccak_scratch_layout s sponge_state_address sponge_pad_address sponge_frontier ->
indexed_frame_data s fr node hp live kinds ->finish_data s fr node.
Proof.
intros M Ap Ord Pool In Layout Saved.
pose proof Pool as(_ & _ & Graph & _).
pose proof(frame_node_tag s fr node hp live kinds Graph In Saved)as NonHash.
pose proof(dv_pool_begin s hp live kinds node M Pool(proj1(proj2 Ord))In NonHash Layout)as Input.
pose proof(proj1(Graph node In))as Tag;unfold indexed_frame_data in Saved.
destruct(kinds node)eqn:K;[contradiction|left;exact Saved| |].
all:apply ready_finish_data;exists hp,fp,sp;split;[exact Ap|split;[exact Ord|right]];
destruct Input as[(v & len & f & TL & _)|(st & pad & St & Pad & [Ext|(_ & Br)])].
all:try solve[rewrite TL in Tag;discriminate].
all:exists st,pad;split;[exact St|split;[exact Pad|]].
- left;exact(conj Ext(proj1 Saved)).
- pose proof(proj1 Br)as TB;rewrite TB in Tag;discriminate.
- destruct Ext as(c & tag & len & TE & _);rewrite TE in Tag;discriminate.
- right;exact(conj Br Saved).
Qed.
End Qz1037.

Module Qz1038.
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
Import Qz7f Qz1a3.
Import Qz5 Qz3 Qz1 Qz2a0 Qz17 Qza4 Qz3b1 Qz3b5 Qza17 Qz3ac Qz3ab Qz63 Qz2a6 Qz46 Qz195 Qz60.
Import Qzb29 Qzb28 Qzb31 Qzb2d Qzb30 Qz436 Qzdb Qz29f Qz3d Qz7 Qz1b Qz4b.
Import Qzb32 Qz7f9 Qz465 Qz3e.
Import Qzb81 Qzb6d Qzb61 Qzb6c Qzb58 Qzb7f Qz77 Qz3c8 Qz921 Qz8d4 Qz400 Qz5f Qz162 Qzb42 Qz42a Qz3c Qz3cc Qz3f1 Qz37e Qz61 Qz3f6 Qz3f5.
Import Parameters.
Import Qzb70 Qzb75 Qzb77 Qzb7a Qzb6d Qzb80 Qzb7b Qzb7f Qzb6c Qzb61 Qz921 Qzb58 Qz3c8 Qz37e Qz5f Qz358 Qz3cb Qz8d4 Qz400 Qzb42 Qzb7d Qz3c6 Qz3cc Qz191 Qz61.
Import alignment.
Import Qzb7b Qzb7f Qz620 Qz61f.
Import Qz3f5.
Import Qzb5a Qz3c9.
Import Qzb73 Qzb74 Qzb6f Qzb6d Qz5f Qzb72 Qz4a.
Import Qzb47 Qzb43 Qz40a Qz43b.
Import Qzb76 Qzb6c Qzb42 Qz61.
Import Qzb68 Qzb69 Qzb6a Qzb5e Qz89f Qz623 Qz3ce Qz2a5 ProtectedGlobal.
Import Qzb67 Qz619.
Import Qzb59 Qzb33 Qzb55 Qz8d5 Qz87c Qz895 Qz908 Qz909 Qz90e Qz6be Qz6bc Qz54c.
Import Qz18 Qz358 Qzb7e Qzb79 Qz3cc Qz3c8 Qz37e.
Import Qzb7c Qz2 Qz387.
Import Qz684.
Import Qzb7d Qz3c Qz305.
Import Qzb78 Qz77 Qz3cb Qz191 Qz427 Qz40c Qz89a Qz39b Qz3f1 Qz3c5.
Import Qzb5f Qzb61 Qzb5d Qzb6b Qzb58 Qz42a Qz921 Qz8d4 Qz162 Qz400 Qz3f2.
Import Qz869.
Import finite_map alist.
Import Qz19d Qz1d Qz5 Qz3 Qz1 Qz7e Qz4bf Qz46c Qz87f Qz87e Qz87c Qz4b.
Import Qz1b Qz3a3 Qz159 Qz359 Qz881 Qz883 Qz62b.
Import Qz884 Qz37d Qz30c Qz96 Qz465 Qz7a.
Import Qz88d Qz31c Qz31f.
Import Qz887 Qz885 Qz88b Qz9a.
Import Qz892 Qz894 Qz893 Qz400 Qz39b Qz3fc Qz3fa Qz40c Qz46 Qz89e.
Import Qz88c Qz888 Qz86c Qz86f Qz89a Qz8a4 Qz62c Qz5f Qz61 Qz3c Qz3e Qz896 Qz72 Qz433.
Import Qz8a6 Qz62a Qz37e Qz86d Qz617 Qz382 Qz625 Qz626 Qz3c5 Qz4c Qz38a Qzca.
Import Qz8ad Qz8ac Qz8ae Qz880 Qz882 Qz86b Qz4be Qz6be Qzba.
Import Qz8af Qz4d.
Import Qz320 Qz2f4 Qz46b Qzc Qz34f Qz8a5.
Import Qz8b0 Qz8b1 Qz8b2 Qz8a9 Qz8ab Qz8b3 Qz870 Qz8b4 Qz1a3 Qz8a1 Qz886.
Import Qz8c0 Qz89d Qz63 Qz89c Qz89f Qz40a Qz891.
Import Qz8c1.
Import Qz8c6 Qz8c5 Qz23b Qz3ab.
Import Qz8c8 Qz8c9 Qz8c4 Qz8c7 Qz8bd.
Import Qz9ed Qza22 Qza20 Qz436 Qz681 Qz183 Qz7f Qz17 Qz196 Qz7 Qz437 Qz3ac Qzdb Qz6b0 Qz22 Qz2ff Qz6af.
Import SourceSemantics.
Import Qz3fa Qza07 Qz89e Qza13 Qz17e Qz3ac Qza10 Qz29e Qz356 Qz72 Qz2a0 Qz49 Qz93.

Import Qz40d Qz407 Qz427 Qzb42.
Import Qz50e Qz3c8 Qz3f6.
Import Qzb47 Qzb46 Qz61e Qz8c.
Import Qzb5d Qzb5e Qz620 Qz61f Qz921 Qz909.
Import Qzb67 Qzb55 Qzb33 Qzb59 Qz8d4 Qz39b Qz42a Qz619 Qz400 Qz3f2 Qz162.
Import panSem.
Import asm.
Import Qzc21 Qzb78 Qz346 Qz684 Qz2f9.
Import Qzb58 Qz42a Qz61f Qz3f3 Qz921 Qz162 Qz5f Qz400 Qz427 Qz3f7 Qz425 Qz89f.
Import Qzb82 Qzb81 Qzb80 Qzb7b Qzb74 Qzb75 Qzb76 Qzb77 Qzb6b Qzb69 Qzb5a Qzb7f Qzb7d Qzb7c Qzb7e Qzb79 Qzb6c Qzb47 Qzb5d Qzb46 Qzb5f Qzb6a Qz102b Qzb61 Qz1033 Qzc3f Qzc3e.
Import Qza4 Qz3b1 Qz3b5 Qza17 Qz3ac Qz3ab Qz2a6.
Import Qzb29 Qzb28 Qzb31 Qzb2d Qzb30 Qz436 Qz7.
Import Qzb33 Qz8d4 Qz39b Qz40c.
Import Qz3 Qz7f Qz153 Qz157 Qz159 Qz15a Qz15b Qz4c Qz4d.
Import Qz15d Qz4b Qz63 Qz5 Qz64 Qz15c.
Import Qzd7 Qz241 Qze6 Qz49 Qz1 Qz191 Qz1a2 Qz19b Qz195 Qz7e Qz243.
Import Qz3c Qz60 Qz1b Qz2a0.
Import Qz38d Qz38e Qz12 Qz38c Qz46 Qz17 Qz321 Qz51 Qz52 Qz58 Qz96 Qz72 Qz1c8.
Import Qz29f Qz3d Qzdb Qz131.
Import Parameters SourceSemantics.

Import Qz387 Qz18d Qz18c Qz31 Qz194 Qz390 Qz2a5 ProtectedGlobal.
Import Qz393.
Import Qz395 Qz391 Qz64 Qz4d Qz396.
Import Qza5 Qza6 Qz65 Qz66 Qz6f Qz6c Qz5a Qz8c Qz8b.
Import Qz397 Qz398 Qz97.
Import Qz399.
Import Qz39a Qz39c Qz39e.
Import Qz39f Qz3a0.
Import Qz3a1 Qz1b0 Qz3a2 Qz248 Qz3a5.
Import Qz3a6 Qz1c7.
Import Qz3a8.
Import Qz3ab Qz3a9 Qza4 Qz384.
Import Qz3ae Qz3ad.
Import Qz148 Qz10c.
Import Qz14f Qz17e.
Import Qz3b0 Qz3d2.
Import Qz3d7 Qz3d4 Qz3d5 Qz3d6.
Import Qz3da.
Import Qz3db Qz3d9 Qz3dc.
Import Qz3dd.
Import Qz3de Qz3ba.
Import Qz3df.
Import Qz3e0 Qz3e2 Qz3e1.
Import Qz3e3.
Import Qz3b7 Qz3bb Qz3d8.
Import Qz3be.
Import Qz3c2 Qz3e5 Qz3e6.
Import Qz3e7 Qz3bf Qz3c1 Qz3c4.
Import Qz3e8.
Import Qz3e9 Qz3ea Qz3eb.
Import Qz3ee Qz3f3.
Import Qz3f1 Qz9a Qz3f4 Qz3f6 Qz3cb Qz3c8 Qz3cc.
Import Qz3e4 Qz3b8 Qz3cd Qz3ec.
Import Qz3f7 Qz425 Qz429 Qz426 Qz423.
Import Qz412 Qz41a Qz422 Qz3bd.
Import Qz61a Qz61d Qz402 Qz407 Qz408 Qz40d.
Import Qz61e Qz620 Qz61f Qz357 Qz356.
Import Qz4a Qz71 Qz3ce Qz3c9 Qz3f5 Qz358 Qz94 Qz77 Qz2f9.
Import Qz19d Qz1d Qz5 Qz3 Qz1 Qz196 Qz7e Qz4bf Qz46c Qz87f Qz87e Qz87c Qz4b.
Import Qz1b Qz3a3 Qz159 Qz359 Qz17 Qz881 Qz883 Qz62b Qz7f.
Import Qz884 Qz37d Qz30c Qz96 Qz465 Qz7a.
Import Qz88d Qz320 Qz46b Qz34f Qz31c Qz887 Qz31f.
Import Qz892 Qz894 Qz893 Qz436 Qz3fc Qz40c Qz46 Qz89e.
Import Qz88c Qz888 Qz86c Qz86f Qz89a Qz8a4 Qz62c Qz5f Qz61 Qz3c Qz3e Qz896 Qz72 Qz433.
Import Qz8a6 Qz62a Qz37e Qz86d Qz617 Qz382 Qz625 Qz626 Qz4c Qz38a Qzca.
Import Qz8ad Qz8ac Qz8ae Qz880 Qz882 Qz8a5 Qz86b Qz4be Qz6be Qzba.
Import Qz8b0 Qz8b1 Qz8b2 Qz8a9 Qz8ab Qz8b3 Qz870 Qz8b4 Qz1a3 Qz8a1 Qz886.
Import Qz8c0 Qz89d Qz63 Qz89c Qz89f Qz40a Qz891.
Import Qz8c9 Qz8ce.
Import Qz427.
Import Qz3c5 Qz49 Qz3ac Qz2a0.
Import Qzb59 Qz619.
Import Qzb55 Qzb33 Qz8d4 Qz39b Qz42a Qz624 Qzb46 Qz622 Qz3fa Qz400 Qz3f2 Qz162 Qz909.
Import Base.
Import Qzb33 Qz8d4 Qz39b Qz346 Qz29f Qz46b Qzc00 Qz3 Qz5 Qz1.
Import Qzb59 Qz162 Qz623 Qz8d5 Qzb67 Qzb5e Qzc01 Qz1034.
Import alignment.
Import Parameters SourceSemantics.
Import Qz1034 Qz1035 Qz872 Qz5e1 Qzb55 Qzb56 Qzb57 Qzb33 Qz3dd Qz328 Qz427 Qzc01.
Open Scope N_scope.
Import Qz1037.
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
End Qz1038.

Module Qz1039.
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
Import Qz3cd.
Local Lemma normal_sequence {F} a b (s u t:state 64 F):evaluate(a,s)=(None,u) ->evaluate(b,u)=(None,t) ->evaluate(Seq a b,s)=(None,t).
Proof. intros H B;rewrite evaluate_eqn;cbn [evaluate_body];rewrite fix_clock_evaluate,H;exact B. Qed.
Import Qz7e Qzb3f Qz82e Qz3d0 Qz347 Qz465 Qz2a0 Qz3ac.
Import Qz3ce Qz2a8 Qz40a Qz17 Qz1a3 Qzb40 Qz5f Qz778 Qz1d.
Import Qz42a Qz42d Qzb53.
Import Qzb65 Qzb61 Qz162 Qz8d4 Qz436.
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
Import Qz7f Qz1a3.
Import Qz5 Qz3 Qz1 Qz2a0 Qz17 Qza4 Qz3b1 Qz3b5 Qza17 Qz3ac Qz3ab Qz63 Qz2a6 Qz46 Qz195 Qz60.
Import Qzb29 Qzb28 Qzb31 Qzb2d Qzb30 Qzdb Qz29f Qz3d Qz7 Qz1b Qz4b.
Import Qzb32 Qz7f9 Qz465 Qz3e.
Import Qzb54 Qzb5a Qzb5b Qzb58 Qz921 Qz162 Qz400 Qz5f Qz3c8 Qz3f6 Qz3cd Qz42a Qz7e Qz1c8 Qz797 Qz89f Qz3f2 Qzb53 Qz436.
Import Parameters.
Import Qzb66 Qzb6d Qzb61 Qz8d4.
Import Qz320 Qz46b Qz3d0 Qz3cd Qzb65 Qzb5c Qzb3f Qz3ce Qzb83 Qzb5b Qzb5a Qzb58 Qz5eb Qz7e Qz1d Qz31f Qz100e Qzb85 Qzb64 Qz1c8 Qz1026.
Import Qz3cb Qz101d Qz1027 Qz1028 Qz1029.
Local Example first_checks:back_props gLT gTop /\back_props gTop gR3 /\back_props gR3 gR2 /\back_props gR2 gR1 /\back_props gR1 gR0 /\
back_props gR0 gFr /\back_props gFr gMk /\forallb(declaration_origin mL(fun _=>false))(functions guestAst)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Local Example first_sites:guest_sites gLT Qz1d.entry_call=[fill_loop_tail] /\guest_sites gTop Qz1d.entry_call=[top_dec] /\
guest_sites gR3 Qz1d.entry_call=[rb3] /\guest_sites gR2 Qz1d.entry_call=[rb2] /\guest_sites gR1 Qz1d.entry_call=[rb1] /\
guest_sites gR0 Qz1d.entry_call=[root_body] /\guest_sites gFr Qz1d.entry_call=[fr_dec] /\guest_sites gMk Qz1d.entry_call=[FB] /\
guest_sites sBad Qz1d.entry_call=[].
Proof. vm_compute;repeat split;reflexivity. Qed.
Local Example back_checks2:back_props mW mS /\back_props mS mF /\back_props mF mCh /\back_props mCh mK /\back_props mK mR /\back_props mR mL.
Proof. vm_compute;repeat split;reflexivity. Qed.
Local Example site_checks2:guest_sites mS Qz1d.entry_call=[scan_seq] /\guest_sites mF Qz1d.entry_call=[found_dec] /\
guest_sites mCh Qz1d.entry_call=[child_dec] /\guest_sites mK Qz1d.entry_call=[k_dec] /\
guest_sites mR Qz1d.entry_call=[rlp_walk] /\guest_sites mL Qz1d.entry_call=[walk_loop].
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
Import Qz7f Qz1a3.
Import Qz5 Qz3 Qz1 Qz2a0 Qz17 Qza4 Qz3b1 Qz3b5 Qza17 Qz3ac Qz3ab Qz63 Qz2a6 Qz46 Qz195 Qz60.
Import Qzb29 Qzb28 Qzb31 Qzb2d Qzb30 Qz436 Qzdb Qz29f Qz3d Qz7 Qz1b Qz4b.
Import Qzb32 Qz7f9 Qz465 Qz3e.
Import Qzb81 Qzb6d Qzb61 Qzb6c Qzb58 Qzb7f Qz77 Qz3c8 Qz921 Qz8d4 Qz400 Qz5f Qz162 Qzb42 Qz42a Qz3c Qz3cc Qz3f1 Qz37e Qz61 Qz3f6 Qz3f5.
Import Parameters.
Import Qzb70 Qzb75 Qzb77 Qzb7a Qzb6d Qzb80 Qzb7b Qzb7f Qzb6c Qzb61 Qz921 Qzb58 Qz3c8 Qz37e Qz5f Qz358 Qz3cb Qz8d4 Qz400 Qzb42 Qzb7d Qz3c6 Qz3cc Qz191 Qz61.
Import alignment.
Import Qzb7b Qzb7f Qz620 Qz61f.
Import Qz3f5.
Import Qzb5a Qz3c9.
Import Qzb73 Qzb74 Qzb6f Qzb6d Qz5f Qzb72 Qz4a.
Import Qzb47 Qzb43 Qz40a Qz43b.
Import Qzb76 Qzb6c Qzb42 Qz61.
Import Qzb68 Qzb69 Qzb6a Qzb5e Qz89f Qz623 Qz3ce Qz2a5 ProtectedGlobal.
Import Qzb67 Qz619.
Import Qzb59 Qzb33 Qzb55 Qz8d5 Qz87c Qz895 Qz908 Qz909 Qz90e Qz6be Qz6bc Qz54c.
Import Qz18 Qz358 Qzb7e Qzb79 Qz3cc Qz3c8 Qz37e.
Import Qzb7c Qz2 Qz387.
Import Qz684.
Import Qzb7d Qz3c Qz305.
Import Qzb78 Qz77 Qz3cb Qz191 Qz427 Qz40c Qz89a Qz39b Qz3f1 Qz3c5.
Import Qzb5f Qzb61 Qzb5d Qzb6b Qzb58 Qz42a Qz921 Qz8d4 Qz162 Qz400 Qz3f2.
Import Qz869.
Import finite_map alist.
Import Qz19d Qz1d Qz5 Qz3 Qz1 Qz7e Qz4bf Qz46c Qz87f Qz87e Qz87c Qz4b.
Import Qz1b Qz3a3 Qz159 Qz359 Qz881 Qz883 Qz62b.
Import Qz884 Qz37d Qz30c Qz96 Qz465 Qz7a.
Import Qz88d Qz31c Qz31f.
Import Qz887 Qz885 Qz88b Qz9a.
Import Qz892 Qz894 Qz893 Qz400 Qz39b Qz3fc Qz3fa Qz40c Qz46 Qz89e.
Import Qz88c Qz888 Qz86c Qz86f Qz89a Qz8a4 Qz62c Qz5f Qz61 Qz3c Qz3e Qz896 Qz72 Qz433.
Import Qz8a6 Qz62a Qz37e Qz86d Qz617 Qz382 Qz625 Qz626 Qz3c5 Qz4c Qz38a Qzca.
Import Qz8ad Qz8ac Qz8ae Qz880 Qz882 Qz86b Qz4be Qz6be Qzba.
Import Qz8af Qz4d.
Import Qz320 Qz2f4 Qz46b Qzc Qz34f Qz8a5.
Import Qz8b0 Qz8b1 Qz8b2 Qz8a9 Qz8ab Qz8b3 Qz870 Qz8b4 Qz1a3 Qz8a1 Qz886.
Import Qz8c0 Qz89d Qz63 Qz89c Qz89f Qz40a Qz891.
Import Qz8c1.
Import Qz8c6 Qz8c5 Qz23b Qz3ab.
Import Qz8c8 Qz8c9 Qz8c4 Qz8c7 Qz8bd.
Import Qz9ed Qza22 Qza20 Qz436 Qz681 Qz183 Qz7f Qz17 Qz196 Qz7 Qz437 Qz3ac Qzdb Qz6b0 Qz22 Qz2ff Qz6af.
Import SourceSemantics.
Import Qz3fa Qza07 Qz89e Qza13 Qz17e Qz3ac Qza10 Qz29e Qz356 Qz72 Qz2a0 Qz49 Qz93.

Import Qz40d Qz407 Qz427 Qzb42.
Import Qz50e Qz3c8 Qz3f6.
Import Qzb47 Qzb46 Qz61e Qz8c.
Import Qzb5d Qzb5e Qz620 Qz61f Qz921 Qz909.
Import Qzb67 Qzb55 Qzb33 Qzb59 Qz8d4 Qz39b Qz42a Qz619 Qz400 Qz3f2 Qz162.
Import panSem.
Import asm.
Import Qzc21 Qzb78 Qz346 Qz684 Qz2f9.
Import Qzb58 Qz42a Qz61f Qz3f3 Qz921 Qz162 Qz5f Qz400 Qz427 Qz3f7 Qz425 Qz89f.
Import Qzb82 Qzb81 Qzb80 Qzb7b Qzb74 Qzb75 Qzb76 Qzb77 Qzb6b Qzb69 Qzb5a Qzb7f Qzb7d Qzb7c Qzb7e Qzb79 Qzb6c Qzb47 Qzb5d Qzb46 Qzb5f Qzb6a Qz102b Qzb61 Qz1033 Qzc3f Qzc3e.
Import Qzb33 Qz8d4 Qz39b Qz40c.
Import Qz3 Qz7f Qz153 Qz157 Qz159 Qz15a Qz15b Qz4c Qz4d.
Import Qz15d Qz4b Qz63 Qz5 Qz64 Qz15c.
Import Qzd7 Qz241 Qze6 Qz49 Qz1 Qz191 Qz1a2 Qz19b Qz195 Qz7e Qz243.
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
Import Qz3ae Qz3ad.
Import Qz148 Qz10c.
Import Qz14f Qz17e.
Import Qz3b0 Qz3d2.
Import Qz3e Qz3d7 Qz3d4 Qz3d5 Qz3d6.
Import Qz3da.
Import Qz3db Qz3d9 Qz3dc.
Import Qz3dd.
Import Qz3de Qz3ba.
Import Qz3df.
Import Qz3e0 Qz3e2 Qz3e1.
Import Qz3e3.
Import Qz3b7 Qz3bb Qz3d8.
Import Qz3be.
Import Qz3c2 Qz3e5 Qz3e6.
Import Qz3e7 Qz3bf Qz3c1 Qz3c4.
Import Qz3e8.
Import Qz3e9 Qz3ea Qz3eb.
Import Qz3ee Qz3f3.
Import Qz61 Qz3f1 Qz9a Qz3f4 Qz3f6 Qz3cb Qz3c8 Qz7a Qz37e Qz3cc.
Import Qz3e4 Qz3b8 Qz3cd Qz3ec.
Import Qz3f7 Qz425 Qz429 Qz426 Qz423.
Import Qz412 Qz41a Qz422 Qz3bd.
Import Qz40c Qz61a Qz61d Qz402 Qz407 Qz408 Qz40d.
Import Qz61e Qz620 Qz61f Qz40a Qz357 Qz356.
Import Qz4a Qz71 Qz3ce Qz3c9 Qz3f5 Qz358 Qz94 Qz77 Qz2f9.
Import Qz8c9 Qz8ce.
Import Qz427.
Import Qz3c5 Qz49 Qz3ac Qz2a0.
Import Qzb59 Qz619.
Import Qzb55 Qzb33 Qz8d4 Qz39b Qz42a Qz624 Qzb46 Qz622 Qz3fa Qz400 Qz3f2 Qz162 Qz909.
Import Base.
Import Qzb33 Qz8d4 Qz39b Qz346 Qz29f Qz46b Qzc00.
Import Qzb59 Qz162 Qz623 Qz8d5 Qzb67 Qzb5e Qzc01 Qz1034.
Import Qz4b Qz63 Qz5 Qz1.
Import Qz94 Qz49 Qz4a Qz2f9 Qz356 Qz72 Qz17.
Import Qz3.
Import Qz357 Qz3c Qz95 Qz105 Qz77.
Import Qz358 Qz359 Qz7e Qz38b Qz7a Qz30f Qz303 Qz78 Qz304 Qz1d9 Qzc Qz7b.
Import Qz387 Qz8c Qz249.
Import Qzd7 Qze6 Qz3b6.
Import Qz3e.
Import panProps.
Import Qz60 Qz37f Qz386 Qz4d Qz2.

Import Qz3ba.
Import Qz3ca.
Import Qz851 Qz19d Qz854 Qz853 Qz191.
Import Qz855.

Import Qz2c8 Qz248 Qz3a2 Qz2ff.
Import Qz852.


Import Qz319.
Import Qzb82 Qzb81 Qzb6c Qzb80 Qzb7b Qzb70 Qz7a Qz61 Qz3f1 Qz93e.
Import Qzb Qz1021 Qz303.
Import Qz2f4.
Import Qz3b7 Qz7f Qz4c Qze5 Qza4.
Import Qz3b8 Qz3b9.
Import Qz123 Qz1b Qz7 Qz77 Qz31 Qz29f Qz3ae Qz51 Qz33d.
Import Qz64 Qz46.
Import Qzca Qz3bc Qz75 Qz3bb.
Import Qz3bd Qz3bf Qz3be Qz3c0 Qz3c1.
Import Qz3c2.
Import Qz3c3 Qz3c4 Qz3c5.
Import Qz3c6.
Import Qz3c7 ProtectedGlobal Qz37e Qz2a5.
Import Qz3c9 Qz3cc Qz9a.

Import Qz82e Qz347 Qz465 Qz2a0 Qz3ac.
Import Qz2a8 Qz40a Qz17 Qzb40 Qz778.
Import Qz42d.

Import Qzb54 Qz921 Qz162 Qz400 Qz5f Qz3c8 Qz3f6 Qz42a Qz797 Qz89f Qz3f2 Qzb53 Qz436.
Import Qzb66 Qzb6d Qzb61 Qz8d4.
Import Qz320 Qz46b Qz3d0 Qz3cd Qzb65 Qzb5c Qzb3f Qz3ce Qzb83 Qzb5b Qzb5a Qzb58 Qz5eb Qz1d Qz31f Qz100e Qzb85 Qzb64 Qz1c8 Qz1026.
Import Qz3cb Qz101d.
Import Qz7e.
Import Qz1a3 Qz1027 Qz1028 Qz1029 Qz1034 Qz1035.
Local Opaque evaluate guest_table.
Import Qz50.
Import Qz1036 Qz1037 Qz1038.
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
reached Qz1d.entry_call start fill_loop_tail s ->
exists x,reached Qz1d.entry_call start FB x /\reached FB x walk_loop s /\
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
{ exfalso;pose proof(marked_call_origin gR0(fun _=>false)Dc0 _ _ _ _ _ _(Qz19d.path_code _ _ C _ _ R7)EnB ltac:(vm_compute;reflexivity))as Bad;discriminate Bad. }
(* mark := scratch_mark() *)
destruct(back_step _ _ start _ _ B7 C R7 ltac:(vm_compute;reflexivity))as(p8 & x8 & R8 & E8' & M8).
pose proof(pin _ _ _ _ _ C S8 R8 M8)as ->;pose proof E8' as E8c;rewrite fb_eq in E8'.
inversion E8' as[| | | | |? ? ? ? ? ? ? ? ? EnB| | | |? ? ? ? ? ? ? ? ? vm zm EnM EvM ShM RtM];subst.
{ exfalso;pose proof(marked_call_origin gFr(fun _=>false)DcF _ _ _ _ _ _(Qz19d.path_code _ _ C _ _ R8)EnB ltac:(vm_compute;reflexivity))as Bad;discriminate Bad. }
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
{ rewrite setup_eq;exact(Qz5eb.normal_sequence _ _ _ _ _ E0(Qz5eb.normal_sequence _ _ _ _ _ E8
(Qz5eb.normal_sequence _ _ _ _ _ E16 Ebeg))). }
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
(reached_domain _ _ _ _ At)(Qz797.reached_byte_order _ _ _ _ At)Old)as(PH & DH).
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
{ rewrite setup_eq;exact(Qz5eb.normal_sequence _ _ _ _ _ E0(Qz5eb.normal_sequence _ _ _ _ _ E8
(Qz5eb.normal_sequence _ _ _ _ _ E16 Ebeg))). }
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
forall w,reached Qz1d.entry_call start walk_loop w ->
exists x,reached Qz1d.entry_call start FB x /\reached FB x walk_loop w /\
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
(forall x,reached Qz1d.entry_call start FB x ->typed_root_entry x \/witness_fill_entry x \/installed_dv_root x) ->
measured_finish_sites Qz1d.entry_call start.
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
End Qz1039.

Module Qz103a.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Parameters.
Import Qz1d Qz7e Qz17 Qz3 Qz5 Qz22 Qz865 Qz869 Qz62f Qz2f4 Qz441 Qz263 Qz43c Qz72 Qz434 Qz437 Qz43a Qz5f Qz101e Qz1025 Qz1026 Qz823 Qz304 Qz6e6 Qzce Qz7d Qz313 Qz277 Qz77.
Open Scope N_scope.
Theorem paired_fill_entry_arenas {F}(start:state 64 F):
mapped start ->base_addr start=n2w sourceBase ->checked_live_saved_pairs start ->fill_entry_arenas start.
Proof.
intros M B P u At.
destruct(checked_pair_order _ M B (live_saved_pairs_sound _ (proj1 M) P)) as [Prior Saved].
exact(consumer_arenas start u (function_body guestFn__node_rlp_fill) 0 M B Prior Saved eq_refl At (N.le_0_l _)).
Qed.

Import Qz30f.
Local Opaque trie_ops_table guest_table panSem.evaluate normal_lookup.
Local Lemma scratch_fill_fits_unit: scratch_fill_cost<=unit_fill_price.
Proof. vm_compute;discriminate. Qed.

Theorem measured_walk_unit_root {F}(start:state 64 F):
mapped start ->base_addr start=n2w sourceBase ->checked_live_saved_pairs start ->
measured_finish_sites Qz1d.entry_call start ->
reached_budget Qz1d.entry_call start(function_body guestFn_mpt_root)unit_root_price.
Proof.
intros M B P Measured;set(root:=Qz1d.entry_call).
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
End Qz103a.

Module Qz103b.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz1029 Qz1031 Qz1032 Qz1026 Qz1d Qz7e Qz31f Qz100d Qz3 Qz5 Qz1 Qz50 Qz17 Qz437 Qz22 Qz865 Qz869 Qz60f.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import Qz102d Qz1035 Qz1036 Qz1037 Qz1039.
Definition state_root_disjoint_pools {F}(start:state 64 F):=forall node h en site caller args,
reached Qz1d.entry_call start(function_body guestFn_compute_state_root)en ->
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
Import Qz81a Qz3 Qz81 Qz437 Qz22 Qz2f3 Qz869 Qz17 Qz82 Qz7e Qze8 Qz861 Qz860 Qz5 Qze5e Qz8cd Qz1d Qze9 Qz82a Qz823.

Open Scope N_scope.

Import Qz103a.
Import Qz1031.
End Qz103b.

Module Qz103c.
Import Qz869.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz19d Qz1d Qz5 Qz3 Qz1 Qz196 Qz7e Qz4be Qz4bf Qz46c Qz87f Qz87e Qz87c Qz4b.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz1b Qz3e Qz3a3 Qz159 Qz3c Qz359 Qz17 Qz37e Qz880 Qz881 Qz882 Qz883 Qz62b Qz7f.
Import lemmas.
Import Qz884 Qzba Qz37d Qz30c Qz96 Qz465 Qz62c Qz888 Qz88c Qz7a.
Import Parameters.
Import Qz88d Qz62c Qz320 Qz46b Qz34f Qz31c Qzba Qz31f.
Import Qz886 Qz887 Qz888 Qz88c Qz885 Qz88b Qz9a.
Import Qz892 Qz894 Qz893 Qz436 Qz400 Qz39b Qz3fc Qz3fa Qz89c Qz89d Qz89a Qz40c Qz46 Qz40a Qz89e Qz891.
Import Parameters.
Import Qz8a1 Qz88c Qz888 Qz86c Qz86f Qz89a Qz8a4 Qz8a5 Qz62c Qz5f Qz61 Qz3c Qz3e Qz896 Qz86b Qz72 Qz433.
Import Qz8a6 Qz62a Qz37e Qz86d Qz617 Qz382 Qz625 Qz626 Qz3c5 Qz4c Qz38a Qzca.

Import Qz8ad Qz8ac Qz8ae Qz880 Qz882 Qz86b Qz4be Qz6be Qzba.
Import Qz8af Qz4d.
Import Qz320 Qz2f4 Qz46b Qzc Qz196 Qz34f Qz8a5.
Import Qz8b0 Qz8b1 Qz8b2 Qz8a9 Qz8ab Qz8b3 Qz870 Qz8b4 Qz1a3 Qz8a1 Qz886.
Import Qz8c0 Qz89d Qz63 Qz89c Qz89f Qz40a Qz891.
Import Qz8c1.
Import Qz8c6 Qz8c5 Qz23b Qz3ab.
Import Qz8c8 Qz8c9 Qz8c4 Qz8c7 Qz8bd.
Import Qz8ca Qz60.
Import Qza3d Qz8cb Qz9ed.
Import SourceSemantics.
Local Opaque guestAst guest_table evaluate.
Import Qz465.
Import Qza4b Qza4a Qz911 Qz90e.
Import Qza4c Qza67 Qza65 Qz60f.

Import Qzb52 Qz437 Qz22 Qz162 Qz191 Qzb88 Qzb90 Qzb92 Qzb89 Qzb8f Qzb33 Qzb58 Qzb15 Qz8c5 Qz8d4 Qz2.
Import Qzb87 Qz8c4 Qz17.
Definition separated_index_rows {F}(start:state 64 F):=forall row t h arr n i,
reached Qz1d.entry_call start trie_row row ->has_word row(strlit "m")h ->typed_root_handle row h ->
has_word row(strlit "slice_arr")arr ->has_word row(strlit "n")(n2w n) ->has_word row(strlit "i")(n2w i) ->
i<n ->n<=2^32 ->w2n arr+16*n<=w2n h ->indexed_descriptor_values row arr h n ->
(exists key,FLOOKUP(globals row)(strlit "mpt_key_scratch")=Some(ValWord key) /\w2n key+16<=w2n arr) ->
evaluate(trie_row,row)=(None,t) ->typed_root_handle t h /\indexed_descriptor_values t arr h n.
Theorem separated_index_loop {F}(start head t:state 64 F)mark arr n:
mapped start ->base_addr start=n2w sourceBase ->separated_index_rows start ->
reached Qz1d.entry_call start index_loop head ->has_word head(strlit "m")mark ->
typed_root_handle head mark ->has_word head(strlit "slice_arr")arr ->has_word head(strlit "n")(n2w n) ->
n<=2^32 ->w2n arr+16*n<=w2n mark ->indexed_descriptor_values head arr mark n ->
(0<n ->forall key,FLOOKUP(globals(startup_mpt_state start))(strlit "mpt_key_scratch")=Some(ValWord key) ->w2n key+16<=w2n arr) ->
evaluate(index_loop,head)=(None,t) ->typed_root_handle t mark.
Proof.
intros M Base RowResult Site Hm Initial Arr Count Bound Room V Order Loop.
assert(All:forall fuel s,clock s=fuel ->reached index_loop head index_loop s ->has_word s(strlit "m")mark ->
typed_root_handle s mark ->has_word s(strlit "slice_arr")arr ->has_word s(strlit "n")(n2w n) ->indexed_descriptor_values s arr mark n ->
evaluate(index_loop,s)=(None,t) ->typed_root_handle t mark).
{ induction fuel as[fuel IH]using(well_founded_induction N.lt_wf_0);intros s <- Path Tree Typed A N Values E.
change(evaluate(While(Cmp asm.Lower(Var Local(strlit "i"))(Var Local(strlit "n")))trie_row,s)=(None,t))in E.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s (Cmp asm.Lower(Var Local(strlit "i"))(Var Local(strlit "n"))))as[[[w]| |]|]eqn:G;try discriminate E.
destruct(negb _)eqn:On in E;[|injection E as <-;exact Typed].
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
assert(TreeU:has_word u(strlit "m")mark)by(unfold has_word;rewrite(framed_sound(strlit "m")trie_row eq_refl _ _ _ B Logic.I);exact Tree).
pose proof(evaluate_clock _ _ _ _ B)as Drop;change(clock u<=clock s-1)in Drop.
apply(IH(clock u)ltac:(lia) u eq_refl (reached_child _ _ _ _ _ _ Path (while_next_run _ _ _ _ _ _ G Nz Tick B (or_introl eq_refl))) TreeU Tu);try assumption.
+ unfold has_word;rewrite(framed_sound (strlit "slice_arr") trie_row eq_refl _ _ _ B Logic.I);exact A.
+ unfold has_word;rewrite(framed_sound (strlit "n") trie_row eq_refl _ _ _ B Logic.I);exact N. }
exact(All _ head eq_refl(reached_root _ _) Hm Initial Arr Count V Loop).
Qed.
End Qz103c.

Module Qz103d.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import Qz102f Qzb15 Qzbcf Qzb90 Qzb52 Qz162 Qzb88 Qzb87 Qza4c Qz90e Qz9ed Qz8c6 Qz8c5 Qz1ad Qz89c Qz3ac Qz1a2 Qz1d Qz7e Qz100e Qz19d Qz1a3 Qz31f Qz100d Qz1 Qz3 Qz5 Qz22 Qz869 Qz437 Qz60f Qz436 Qz17 Qz3e Qz8c8 Qz23b Qz4b Qz8c1 Qzbce.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Local Lemma binding_values {F} k sh name xs tail(s t:state 64 F):
lchild(DecCall k sh name xs tail)s tail t ->
exists b ls rt val z,Qz7e.entry_call s name xs b ls rt /\
evaluate(b,set_locals ls(dec_clock s))=(Some(panSem.Return val),z) /\t=set_var k val(set_locals(locals s)z).
Proof. intro E;inversion E;subst;do 5 eexists;split;[eassumption|split;[eassumption|reflexivity]]. Qed.

Import Qz103c Qzb95 Qz891 Qzb8f Qz3ac.
Definition start_key_before {F}(start:state 64 F)(arr:word 64):=
forall key,FLOOKUP(globals(startup_mpt_state start))(strlit "mpt_key_scratch")=Some(ValWord key) ->w2n key+16<=w2n arr.
Definition execution_index_inputs {F}(start entry:state 64 F):=exists mark arr n,
indexed_descriptor_call entry mark arr n /\(0<n ->start_key_before start arr) /\w2n mark<=w2n heap_limit.
Theorem execution_root_caller_handle input ctxt s0 k entry site caller args mark arr n:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1d.entry_call start(function_body guestFn_build_mpt_indexed)entry ->
lreach(function_body guestFn_build_mpt_indexed)entry site caller ->calls_here site(strlit "mpt_root")args ->
separated_index_rows start ->
indexed_descriptor_call entry mark arr n ->(0<n ->start_key_before start arr) ->
w2n mark<=w2n heap_limit ->
has_word caller(strlit "m")mark /\typed_root_handle caller mark.
Proof.
intros D start At Lex Here Rows Call Order Fit.
pose proof Call as(Hp & _).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
pose proof(path_code _ _(proj1 M)_ _ At)as C.
destruct(indexed_root_call_prefix entry caller site args Lex Here)as(en & init & Mark & New & Head & Loop & Tail).
assert(Init:reached Qz1d.entry_call start initialized_index init).
{ exact(reached_child _ _ _ _ _ _ (reached_child _ _ _ _ _ _ At (lchild_child _ _ _ _ Mark)) (lchild_child _ _ _ _ New)). }
destruct(binding_values _ _ _ _ _ _ _ Mark)as(pc & ls & rt & val & z & (vs & A & Look & Tick) & Run & ->).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ C heap_mark_entry Look)as ->.
destruct(encoding_return(set_locals ls(dec_clock entry)) z (Var Global(strlit "heap_ptr"))mark val Hp Run)as(-> & ->).
destruct(binding_values _ _ _ _ _ _ _ New)as(b & ps & sh & v & fin & Enter & Build & ->).
assert(Fn:FLOOKUP guest_table(strlit "mpt_new")=Some([(strlit "root_node",One);(strlit "secured",One)],(function_body guestFn_mpt_new,One)))by(vm_compute;reflexivity).
lazymatch type of Enter with Qz7e.entry_call ?st ?name ?xs ?body ?ls ?rt=>
destruct(entry_locals st name xs body ls rt _ _ _ [ValWord(n2w 0);ValWord(n2w 0)] C Fn Enter eq_refl)as(-> & ->) end.
lazymatch type of Build with evaluate(_,?st)=_=>set(inside:=st)in * end.
assert(R:has_word inside(strlit "root_node")(n2w 0))by reflexivity.
assert(S:has_word inside(strlit "secured")(n2w 0))by reflexivity.
destruct(mpt_new_publishes_root inside fin mark _ _ v C Hp Fit R S Build)as((-> & Room & Cap & G & Mem) & _).
lazymatch type of Init with reached _ _ _ ?st=>set(u:=st)in * end.
set(head:=set_var(strlit "i")(ValWord(n2w 0))u)in *.
destruct(reached_indexed_empty_layout start u M (declaration_base _ _ _ D) Init)as(h & Key & Owned).
assert(H:has_word u(strlit "m")mark)by reflexivity;unfold has_word in Key;rewrite H in Key;injection Key as <-.
assert(Handle:has_word head(strlit "m")mark)by(unfold head,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact H).
assert(Typed:typed_root_handle head mark).
{ apply(join_indexed_root_fields head mark (empty_index_path_graph u mark Owned));exact(empty_index_root_fields head mark Owned). }
assert(Keys:forall key,In key[strlit "slice_arr";strlit "n"] ->FLOOKUP(locals head)key=FLOOKUP(locals entry)key).
{ intros key [<-|[<-|[]]];unfold head,u,has_word;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity. }
assert(Old:forall a,w2n a+8<=w2n mark ->memory head a=memory entry a).
{ intros a Small;change(memory fin a=memory entry a);apply Mem;left;lia. }
destruct(matched_descriptor_entry entry head mark arr n Call Keys Old)as(Ar & Count & V).
pose proof Call as(_ & _ & _ & Bound & Space & _).
assert(Inv:=separated_index_loop start head caller mark arr n M (declaration_base _ _ _ D) Rows
(reached_trans _ _ _ _ _ _ At Head) Handle Typed Ar Count Bound Space V Order Loop).
split;[unfold has_word;rewrite(framed_sound(strlit "m")index_loop eq_refl _ _ _ Loop Logic.I);exact Handle|exact Inv].
Qed.
End Qz103d.

Module Qz103e.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qz102a Qz102d Qz320 Qz19d Qz31f Qz1d Qz100d Qz7e Qz2f4 Qz5 Qz3 Qz101c.
Open Scope N_scope.
Local Definition builder_shape(p:prog 64):bool:=
match p with DecCall _ One f [] (DecCall _ One g _ _)=>
bool_decide(f=strlit "heap_mark") && bool_decide(g=strlit "mpt_new")|_=>false end.
Local Definition builder_named(f:funname):bool:=bool_decide(f=strlit "build_mpt_indexed").
Local Example origin_checks:
forallb(declaration_origin builder_shape builder_named)(functions guestAst)=true /\
forallb(excluded_entry(disallowed_parent builder_shape(fun _=>false))(fun _=>true))(functions guestAst)=true /\
excludes_site(disallowed_parent builder_shape(fun _=>false))(fun _=>true)Qz1d.entry_call=true.
Proof. vm_compute;repeat split;reflexivity. Qed.


Import Qz100e Qz1031 Qzb90 Qzb8f Qz162 Qz9ed Qzb52 Qz4b Qz1.
Local Definition arg k:=Var Local(strlit k):exp 64.
Local Definition wd:=Var Global(strlit "wd_rlp_slices"):exp 64.
Local Definition payload_word k:=panLang.Load One(increment(strlit "pl")(n2w k)).
Definition header_builder_args: list(list(exp 64)):=
[[payload_word 32;payload_word 40;arg "txr"];[wd;arg "nwd";arg "wr"]].
Definition execute_builder_args: list(list(exp 64)):=
[[arg "txs";arg "ntx";arg "txroot"];[arg "rcs";arg "ntx";arg "rroot"];[wd;payload_word 56;arg "wroot"]].
Local Example lists_checked:
guest_callers(strlit "build_mpt_indexed")=[strlit "payload_header";strlit "execute_block"] /\
allcalls(strlit "build_mpt_indexed")(function_body guestFn_payload_header)=header_builder_args /\
allcalls(strlit "build_mpt_indexed")(function_body guestFn_execute_block)=execute_builder_args.
Proof. vm_compute;repeat split;reflexivity. Qed.
Local Example declarations:
FLOOKUP guest_table(strlit "payload_header")=Some([(strlit "si",One)],(function_body guestFn_payload_header,One)) /\
FLOOKUP guest_table(strlit "execute_block")=Some([(strlit "si",One);(strlit "hdr",One)],(function_body guestFn_execute_block,One)).
Proof. vm_compute;auto. Qed.
Example builder_decl:
FLOOKUP guest_table(strlit "build_mpt_indexed")=Some([(strlit "slice_arr",One);(strlit "n",One);(strlit "out",One)],(function_body guestFn_build_mpt_indexed,One)).
Proof. vm_compute;reflexivity. Qed.
Local Transparent guest_table.
Local Opaque guestAst.
Theorem reached_builder_owner {F}(start entry:state 64 F):
code start=guest_table ->reached Qz1d.entry_call start(function_body guestFn_build_mpt_indexed)entry ->
exists body en site caller args ls,
reached Qz1d.entry_call start body en /\lreach body en site caller /\calls_here site(strlit "build_mpt_indexed")args /\
Qz7e.entry_call caller(strlit "build_mpt_indexed")args(function_body guestFn_build_mpt_indexed)ls One /\entry=set_locals ls(dec_clock caller) /\
((body=function_body guestFn_payload_header /\In args header_builder_args) \/
(body=function_body guestFn_execute_block /\In args execute_builder_args)).
Proof.
intros C At;destruct origin_checks as(D & P & X).
destruct(reached_incoming builder_shape(fun _=>false)builder_named D P _ start entry _ C X eq_refl At eq_refl)
as(q & u & Path & _ & [Bad|(f & args & ls & sh & Name & Here & Enter & ->)]);[discriminate Bad|].
apply bool_decide_spec in Name;subst f.
pose proof Enter as(vs & _ & L & _);unfold lookup_code in L;rewrite(path_code _ _ C _ _ Path),builder_decl in L.
destruct(_ && _)%bool in L;[injection L as _ <-|discriminate].
destruct(activation_split _ _ _ _ Path)as[Local|(p & s & name & xs & body & bindings & rt & Earlier & Call & Act & Local)].
{ exact(False_rect _ (allcalls_reach _ _ _ _ _ _ Local Here)). }
pose proof Act as(av & _ & Look & _);unfold lookup_code in Look;rewrite(path_code _ _ C _ _ Earlier)in Look.
destruct(FLOOKUP guest_table name)as[[params [pc r]]|]eqn:Decl;[|discriminate].
destruct(_ && _)%bool in Look;[injection Look as <- _ <-|discriminate].
assert(Visited:reached Qz1d.entry_call start pc(set_locals bindings(dec_clock s))).
{ refine(reached_child _ _ _ _ _ _ Earlier _);destruct p;cbn[calls_here]in Call;try contradiction;
destruct Call as[-> ->];first[eapply called_run;exact Act|eapply bound_run;exact Act]. }
pose proof(allcalls_reach _ _ _ _ _ _ Local Here)as A.
pose proof Decl as DF;unfold guest_table in DF.
pose proof(calling_declaration (functions guestAst) name params pc r (strlit "build_mpt_indexed") args DF A)as M.
change(In name(guest_callers(strlit "build_mpt_indexed")))in M;rewrite (proj1 lists_checked) in M.
exists pc,(set_locals bindings(dec_clock s)),q,u,args,ls;refine(conj Visited(conj Local(conj Here(conj Enter(conj eq_refl _))))).
destruct declarations as(B & S);destruct lists_checked as(_ & BA & SA).
destruct M as[<-|[<-|[]]].
- rewrite B in Decl;assert(T:pc=function_body guestFn_payload_header)by congruence;subst pc.
left;split;[reflexivity|rewrite <-BA;exact A].
- rewrite S in Decl;assert(T:pc=function_body guestFn_execute_block)by congruence;subst pc.
right;split;[reflexivity|rewrite <-SA;exact A].
Qed.

Definition builder_argument_bounds {F}(start caller:state 64 F) args:=exists hdr mark arr n out,
extra.OPT_MMAP(eval caller)args=Some[ValWord arr;ValWord(n2w n);out] /\
heap_ptr_at caller mark /\ n<=2^32 /\w2n arr+16*n<=w2n mark /\indexed_descriptor_values caller arr mark n /\
(0<n ->descriptor_order start hdr arr) /\w2n hdr<=w2n mark /\w2n mark<=w2n heap_limit /\sponge_block_table caller hdr.
Theorem builder_input_from_arguments {F}(start caller:state 64 F)args ls:
code caller=guest_table ->
Qz7e.entry_call caller(strlit "build_mpt_indexed")args(function_body guestFn_build_mpt_indexed)ls One ->
builder_argument_bounds start caller args ->builder_encoding_inputs start(set_locals ls(dec_clock caller)).
Proof.
intros C Enter(hdr & mark & arr & n & out & Args & Hp & Bound & Room & Values & Order & Low & Cap & Tab).
destruct(entry_locals caller _ _ _ _ _ _ _ _ _ C builder_decl Enter Args)as(_ & ->).
exists hdr,mark,arr,n;split;[|exact(conj Order(conj Low(conj Cap Tab)))].
unfold indexed_descriptor_call;split;[exact Hp|split;[reflexivity|split;[reflexivity|exact(conj Bound(conj Room Values))]]].
Qed.
End Qz103e.

Module Qz103f.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz3 Qz5 Qz1 Qz100d Qz7e Qz31f Qz1a3 Qz100e Qz101c Qza03 Qza06 Qz79f Qz17 Qz384 Qz3e Qz46.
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
End Qz103f.

Module Qz1040.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz1 Qz17 Qz3e Qz31f Qz7e Qz100d Qz100e Qz1a3 Qz4b Qz162 Qz63 Qz103f.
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
End Qz1040.

Module Qz1041.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz1 Qz17 Qz3e Qz31f Qz7e Qz100d Qz100e Qz1a3 Qz4b Qz162 Qz63 Qz103f.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz1040 Qza08 Qza03 Qz384 Qz1017 Qz29f Qz46 Qz7f Qz101c Qz29e Qzdb.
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
End Qz1041.

Module Qz1042.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qza02 Qz103f Qz100e Qz7e Qz31f Qz100d Qz3 Qz5 Qz1017 Qz384 Qz1 Qz3e Qz79f Qz79c Qz4d Qz191 Qz6ac Qz1a3 Qz17 Qz159 Qz19f.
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
End Qz1042.

Module Qz1043.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Qz1042 Qza04 Qz103f Qza02 Qz384 Qz195 Qz6a3 Qza4 Qz7 Qz400 Qz29e Qz3e Qz17 Qz3 Qz5 Qz1 Qz7e Qz31f Qz100d Qz1a3.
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
End Qz1043.

Module Qz1044.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Qz1041 Qz1043 Qz1040 Qza02 Qza03 Qza08 Qz384 Qz400 Qz29e Qz436 Qz3e Qz17 Qz3 Qz5 Qz1 Qz7e Qz31f Qz100d Qz1a3 Qz162 Qz4b Qza0a Qz9ed Qz40a Qz2f5 Qz9e5 Qz99a.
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
End Qz1044.

Module Qz1045.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Qz1041 Qz1043 Qz1040 Qza02 Qza03 Qza08 Qz384 Qz400 Qz29e Qz436 Qz3e Qz17 Qz3 Qz5 Qz1 Qz7e Qz31f Qz100d Qz1a3 Qz162 Qz4b Qza0a Qz9ed Qz40a Qz2f5 Qz9e5 Qz99a.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Ast.
Import Qz4d4 Qza0c Qz191 Qz4d Qz19f Qz195 Qz159 Qz103f Qz100e.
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
unfold limit_store_tail,Qz384.copy_tail;cbn[marked_tail prefix_target payload_header_body function_body guestFn_payload_header body].
repeat first[exact builder_length_done|eapply builder_length_store;[reflexivity|vm_compute;reflexivity|]|apply builder_length_decl;[discriminate|]|
apply builder_length_zero_alloc;[discriminate|vm_compute;reflexivity|]|apply builder_length_alloc;[discriminate|vm_compute;reflexivity|]].
Qed.
End Qz1045.

Module Qz1046.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Qz1041 Qz1043 Qz1040 Qza02 Qza03 Qza08 Qz384 Qz400 Qz29e Qz436 Qz3e Qz17 Qz3 Qz5 Qz1 Qz7e Qz31f Qz100d Qz1a3 Qz162 Qz4b Qza0a Qz9ed Qz40a Qz2f5 Qz9e5 Qz99a.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Ast.
Import Qz1044 Qzb37 Qz1045 Qza0c Qza11 Qz1a2 Qz103f Qz100e Qz29f Qzb51 Qz2ff.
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
End Qz1046.

Module Qz1047.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Qz1041 Qz1043 Qz1040 Qza02 Qza03 Qza08 Qz384 Qz400 Qz29e Qz436 Qz3e Qz17 Qz3 Qz5 Qz1 Qz7e Qz31f Qz100d Qz1a3 Qz162 Qz4b Qza0a Qz9ed Qz40a Qz2f5 Qz9e5 Qz99a.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Ast.
Import Qz1044 Qzb37 Qz1045 Qza0c Qza11 Qz1a2 Qz103f Qz100e Qz29f Qzb51 Qz2ff.
Import Qz1046 Qza15 Qz101c Qz103e Qzb8f Qzb52 Qzb90 Qz46 Qz7fa Qzdb.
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
End Qz1047.

Module Qz1048.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzc6c Qzc6a Qza22 Qzc6d Qz99b Qz99a Qz99c Qz1a3 Qz7e Qz19d Qz31f Qz2f4 Qz46b Qz1d Qz9e4 Qz3e Qz52 Qz51 Qz3 Qz5 Qz1 Qz29f Qz431 Qz30c Qzdb Qz194 Qz9e5.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Qz4be Qzd40.
Lemma route_after_seq {F} p q ds (s h:state 64 F) target:
follows_route(seq_second::ds)(Seq p q)s target h ->p<>q ->
exists u,evaluate(p,s)=(None,u) /\follows_route ds q u target h.
Proof.
intros(b & u & D & E & Rest) Diff;injection D as <-;inversion E;subst;try congruence;eauto.
Qed.
Lemma route_after_decl {F} k sh e p ds (s h:state 64 F) target:
follows_route(declaration_tail::ds)(Dec k sh e p)s target h ->
exists v,eval s e=Some v /\follows_route ds p(set_var k v s)target h.
Proof. intros(b & u & D & E & Rest);injection D as <-;inversion E;subst;eauto. Qed.
Theorem header_binding_scan_data {F}(s h:state 64 F)pl arr n:
code s=guest_table ->has_word s(strlit "pl")pl ->memory s(pl+n2w 32)%w=Word arr ->memory s(pl+n2w 40)%w=Word(n2w n) ->
n<9223372036854775808 ->follows_route header_scan_route initialized_attempt_tail s header_binding h ->
positive_tx_lengths h arr n /\memory h=memory s /\globals h=globals s /\memaddrs h=memaddrs s /\be h=be s /\FLOOKUP(locals h)(strlit "si")=FLOOKUP(locals s)(strlit "si").
Proof.
intros C Pl Arr Count Cap Path;rewrite checked_header_scan_shape in Path;unfold checked_header_scan,header_scan_route in Path.
destruct(route_after_seq panLang.Skip _ _ _ _ _ Path ltac:(discriminate))as(s1 & Skip & P1);rewrite evaluate_eqn in Skip;injection Skip as <-.
destruct(route_after_decl _ _ _ _ _ _ _ _ P1)as(v & Read & P2).
destruct(scalar_load_word _ _ _ Read)as(w & ->);pose proof(read_cell_word _ _ _ _(increment_eval _ _ _ _ Pl)Read)as A;rewrite Arr in A;injection A as <-.
set(s2:=set_var(strlit "txs")(ValWord arr)s)in *.
assert(Pl2:has_word s2(strlit "pl")pl)by(unfold s2,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Pl).
destruct(route_after_decl _ _ _ _ _ _ _ _ P2)as(v & ReadN & P3).
destruct(scalar_load_word _ _ _ ReadN)as(w & ->);pose proof(read_cell_word _ _ _ _(increment_eval _ _ _ _ Pl2)ReadN)as A;change(memory s(pl+n2w 40)%w=Word w)in A;rewrite Count in A;injection A as <-.
destruct(route_after_decl _ _ _ _ _ _ _ _ P3)as(v & [= <-] & P4).
lazymatch type of P4 with follows_route _ _ ?en _ _=>set(entry:=en)in * end.
destruct(route_after_seq _ _ _ _ _ _ P4 ltac:(discriminate))as(mid & Scan & Suffix).
assert(Args:has_word entry(strlit "txs")arr /\has_word entry(strlit "ntx")(n2w n) /\has_word entry(strlit "i")(n2w 0)).
{ unfold entry,s2,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto. }
destruct Args as(T & Nn & I);destruct(normal_nonempty_tx_scan entry mid arr n Cap T Nn I Scan)as(Pos & Same).
destruct(route_after_seq _ _ _ _ _ _ Suffix ltac:(discriminate))as(last & End & [_ Eq]);rewrite evaluate_eqn in End;injection End as <-;subst h.
pose proof(read_only_sound _ (@no_reads_sound F) nonempty_tx_scan eq_refl entry _ _ C Scan)as Data.
destruct(evaluate_invariants _ _ _ _ Scan)as(Dom & _ & Byte & _).
split;[exact Pos|split;[exact Same|split;[exact(f_equal snd Data)|split;[exact Dom|split;[exact Byte|]]]]].
transitivity(FLOOKUP(locals entry)(strlit "si"));[exact(framed_sound (strlit "si") nonempty_tx_scan eq_refl _ _ _ Scan Logic.I)|].
unfold entry,s2;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity.
Qed.

Import SourceSemantics.
Import Qzc69 Qz9e6 Qz9ed Qz436 Qz162 Qz4b Qzb8f Qzb52 Qzb90 Qzc6b Qz22 Qzbd0.
Theorem initialized_header_binding_descriptors input ctxt s0 k h:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1d.entry_call start header_binding h ->
exists hdr si pl arr n,
heap_ptr_at h hdr /\w2n hdr<=w2n heap_limit /\sponge_block_table h hdr /\has_word h(strlit "si")si /\
memory h si=Word pl /\w2n sponge_frontier<=w2n pl /\w2n pl+48<=w2n hdr /\
memory h(pl+n2w 32)%w=Word arr /\memory h(pl+n2w 40)%w=Word(n2w n) /\n<=2^32 /\
(0<n ->w2n sponge_frontier<=w2n arr /\descriptor_order start hdr arr) /\w2n arr+16*n<=w2n hdr /\indexed_descriptor_values h arr hdr n.
Proof.
intros D start Root;assert(C:code start=guest_table)by exact(evaluate_decls_functions _ guestAst s0 D).
destruct(recover_route _ _ _ _ _ _ (proj1 header_scan_checked) C Root)as(st & Reach & Route).
destruct(initialized_empty_sponge_table input ctxt s0 k st D Reach)as(hdr & H & Hi & Layout).
destruct(initialized_setup_descriptors input ctxt s0 k st D Reach)
as(si & pl & fin & key & Si & Pl & Obj & Gap & Key & Front & Room & (hp & Hp & Floor & _) & Size & arr & n & Arr & Num & Bound & Order & Fits & Raw).
unfold heap_ptr_at in H;rewrite H in Hp;injection Hp as <-.
destruct(header_binding_scan_data st h pl arr n (path_code _ _ C _ _ Reach) Pl Arr Num ltac:(lia) Route)
as(Pos & Mem & Gl & Dom & Byte & Loc).
exists hdr,si,pl,arr,n;split;[unfold heap_ptr_at;rewrite Gl;exact H|split;[exact Hi|]].
split;[apply(sponge_block_table_frame st h hdr hdr Layout (N.le_refl _));[rewrite Gl;reflexivity|exact Dom|intros;rewrite Mem;reflexivity]|].
split;[unfold has_word;rewrite Loc;exact Si|];rewrite Mem;split;[exact Obj|split;[lia|split;[lia|split;[exact Arr|split;[exact Num|split;[lia|]]]]]].
split.
- intro Nonempty;specialize(Order Nonempty);split;[lia|right;intros k' K';unfold start in K';rewrite Key in K';injection K' as <-;lia].
- split;[lia|apply(validate_scanned_descriptors st h arr fin hdr n Raw Pos);[lia|lia|intros;rewrite Mem;auto]].
Qed.
End Qz1048.

Module Qz1049.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Qz1041 Qz1043 Qz1040 Qza02 Qza03 Qza08 Qz384 Qz400 Qz29e Qz436 Qz3e Qz17 Qz3 Qz5 Qz1 Qz7e Qz31f Qz100d Qz1a3 Qz162 Qz4b Qza0a Qz9ed Qz40a Qz2f5 Qz9e5 Qz99a.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Ast.
Import Qz1044 Qzb37 Qz1045 Qza0c Qza11 Qz1a2 Qz103f Qz100e Qz29f Qzb51 Qz2ff.
Import Qz1046 Qza15 Qz101c Qz103e Qzb8f Qzb52 Qzb90 Qz46 Qz7fa Qzdb.
Import extra.
Import SourceSemantics.
Import Qz1047 Qz1048 Qza0b Qz320 Qz2f4 Qz9e4 Qz46b Qz19d Qz1d Qz22 Qz437 Qz50.
Local Definition header_fn(f:funname):=bool_decide(f=strlit "payload_header").
Local Definition header_call_site(p:prog 64):=match p with Call _ f _|DecCall _ _ f _ _=>header_fn f|_=>false end.
Local Example header_origins:
forallb(declaration_origin header_entry_mark header_fn)(functions guestAst)=true /\
forallb(excluded_entry(disallowed_parent header_entry_mark(fun _=>false))(fun _=>true))(functions guestAst)=true /\
excludes_site(disallowed_parent header_entry_mark(fun _=>false))(fun _=>true)Qz1d.entry_call=true /\
guest_sites header_call_site Qz1d.entry_call=[header_binding].
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma payload_header_binding_entry {F}(start en:state 64 F):
code start=guest_table ->reached Qz1d.entry_call start payload_header_body en ->
exists h ls rt,reached Qz1d.entry_call start header_binding h /\
Qz7e.entry_call h(strlit "payload_header")[Var Local(strlit "si")]payload_header_body ls rt /\en=set_locals ls(dec_clock h).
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
reached Qz1d.entry_call start payload_header_body en ->
lreach payload_header_body en site caller ->calls_here site(strlit "build_mpt_indexed")header_trie_args ->
Qz7e.entry_call caller(strlit "build_mpt_indexed")header_trie_args(function_body guestFn_build_mpt_indexed)ls One ->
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
End Qz1049.

Module Qz104a.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Qz1041 Qz1043 Qz1040 Qza02 Qza03 Qza08 Qz384 Qz400 Qz29e Qz436 Qz3e Qz17 Qz3 Qz5 Qz1 Qz7e Qz31f Qz100d Qz1a3 Qz162 Qz4b Qza0a Qz9ed Qz40a Qz2f5 Qz9e5 Qz99a.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Ast.
Import Qz1044 Qzb37 Qz1045 Qza0c Qza11 Qz1a2 Qz103f Qz100e Qz29f Qzb51 Qz2ff.
Import Qz1046 Qza15 Qz101c Qz103e Qzb8f Qzb52 Qzb90 Qz46 Qz7fa Qzdb.
Import extra.
Import SourceSemantics.
Import Qz1047 Qz1048 Qza0b Qz320 Qz2f4 Qz9e4 Qz46b Qz19d Qz1d Qz22 Qz437 Qz50.
Import lemmas.
Import Qzb1c Qzb91 Qzb28 Qzb4a Qzb92 Qzb1e Qz3e Qz465 Qz19d Qz8c Qzb8a Qzb1b Qz1017.
Local Opaque evaluate guest_table guestAst.
Definition withdrawal_args:list(exp 64):=[Var Global(strlit "wd_rlp_slices");Var Local(strlit "nwd");Var Local(strlit "wr")].
Theorem header_withdrawal_arguments {F}(start s caller:state 64 F)site hdr n ls:
mapped s ->allocated_through(w2n hdr)(globals s) ->sponge_block_table s hdr ->
eval s(header_load(strlit "pl")56)=Some(ValWord(n2w n)) ->n<=2^32 ->
lreach after_header_trie s site caller ->calls_here site(strlit "build_mpt_indexed")withdrawal_args ->
Qz7e.entry_call caller(strlit "build_mpt_indexed")withdrawal_args(function_body guestFn_build_mpt_indexed)ls One ->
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
End Qz104a.

Module Qz104b.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzc6c Qzc6a Qza22 Qzc6d Qz99b Qz99a Qz99c Qz1a3 Qz7e Qz19d Qz31f Qz2f4 Qz46b Qz1d Qz9e4 Qz3e Qz52 Qz51 Qz3 Qz5 Qz1 Qz29f Qz431 Qz30c Qzdb Qz194 Qz9e5.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Qz4be Qzd40.
Import SourceSemantics.
Import Qzc69 Qz9e6 Qz9ed Qz436 Qz162 Qz4b Qzb8f Qzb52 Qzb90 Qzc6b Qz22 Qzbd0.
Import Qz1048 Qzd31 Qzd2e Qz46 Qzd33.
Import Qzd2f.
Theorem initialized_header_withdrawal_workspace_pair input ctxt s0 k h hdr si pl:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1d.entry_call start header_binding h ->heap_ptr_at h hdr ->has_word h(strlit "si")si ->memory h si=Word pl ->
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
reached Qz1d.entry_call start header_binding h ->heap_ptr_at h hdr ->has_word h(strlit "si")si ->memory h si=Word pl ->
exists rows count,remembered_pair h(pl+n2w 48)%w rows count /\w2n count<=2^32 /\
w2n sponge_frontier<=w2n(pl+n2w 48)%w /\w2n(pl+n2w 48)%w+16<=w2n hdr /\descriptor_order start hdr(pl+n2w 48)%w.
Proof. intros D start Site Ptr Si Obj;exact(proj2(proj2(initialized_header_withdrawal_workspace_pair input ctxt s0 k h hdr si pl D Site Ptr Si Obj))). Qed.
End Qz104b.

Module Qz104c.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Qz1041 Qz1043 Qz1040 Qza02 Qza03 Qza08 Qz384 Qz400 Qz29e Qz436 Qz3e Qz17 Qz3 Qz5 Qz1 Qz7e Qz31f Qz100d Qz1a3 Qz162 Qz4b Qza0a Qz9ed Qz40a Qz2f5 Qz9e5 Qz99a.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Ast.
Import Qz1044 Qzb37 Qz1045 Qza0c Qza11 Qz1a2 Qz103f Qz100e Qz29f Qzb51 Qz2ff.
Import Qzb18 Qzb35 Qzb1a Qzb19 Qz191 Qzb39 Qz63 Qz1017 Qz78e Qz5db Qz316 Qz5dc Qz2f4 Qza0a.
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
mapped en ->heap_ptr_at en hdr ->w2n hdr<=w2n heap_limit ->reached payload_header_body en Qzb37.indexed_transactions pre ->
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
End Qz104c.

Module Qz104d.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Qz1041 Qz1043 Qz1040 Qza02 Qza03 Qza08 Qz384 Qz400 Qz29e Qz436 Qz3e Qz17 Qz3 Qz5 Qz1 Qz7e Qz31f Qz100d Qz1a3 Qz162 Qz4b Qza0a Qz9ed Qz40a Qz2f5 Qz9e5 Qz99a.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Ast.
Import Qz1044 Qzb37 Qz1045 Qza0c Qza11 Qz1a2 Qz103f Qz100e Qz29f Qzb51 Qz2ff.
Import Qz1046 Qza15 Qz101c Qz103e Qzb8f Qzb52 Qzb90 Qz46 Qz7fa Qzdb.
Import extra.
Import SourceSemantics.
Import Qz1047 Qz1048 Qza0b Qz320 Qz2f4 Qz9e4 Qz46b Qz19d Qz1d Qz22 Qz437 Qz50.
Import Qzd3b Qzd3a Qzd33 Qzbcf Qzb89 Qzb17 Qza15 Qz1ad Qz63b Qz7 Qza38 Qzb16 Qz1031 Qzb92 Qz104c Qz60f Qz51 Qz9b4 Qz8c.
Local Opaque evaluate guest_table guestAst.
Theorem transaction_call_keeps_pair input ctxt s0 k pre b hdr dst arr (n:N) mark lower slot first second:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1d.entry_call start indexed_transactions pre ->evaluate(Call(Some(None,None))(strlit "build_mpt_indexed")header_trie_args,pre)=(None,b) ->
allocated_through(w2n hdr)(globals pre) ->sponge_block_table pre hdr ->
has_word pre(strlit "txr")dst ->w2n hdr<=w2n dst ->w2n dst+32<=w2n heap_limit ->
heap_ptr_at pre mark ->eval pre(header_load(strlit "pl")32)=Some(ValWord arr) ->eval pre(header_load(strlit "pl")40)=Some(ValWord(n2w n)) ->
(0<n ->descriptor_order start hdr arr) ->n<=2^32 ->w2n arr+16*n<=w2n mark ->indexed_descriptor_values pre arr mark n ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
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
assert(Enter:reached Qz1d.entry_call start(function_body guestFn_build_mpt_indexed)entry).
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
End Qz104d.

Module Qz104e.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Qz1041 Qz1043 Qz1040 Qza02 Qza03 Qza08 Qz384 Qz400 Qz29e Qz436 Qz3e Qz17 Qz3 Qz5 Qz1 Qz7e Qz31f Qz100d Qz1a3 Qz162 Qz4b Qza0a Qz9ed Qz40a Qz2f5 Qz9e5 Qz99a.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Ast.
Import Qz1044 Qzb37 Qz1045 Qza0c Qza11 Qz1a2 Qz103f Qz100e Qz29f Qzb51 Qz2ff.
Import Qz1046 Qza15 Qz101c Qz103e Qzb8f Qzb52 Qzb90 Qz46 Qz7fa Qzdb.
Import extra.
Import SourceSemantics.
Import Qz1047 Qz1048 Qza0b Qz320 Qz2f4 Qz9e4 Qz46b Qz19d Qz1d Qz22 Qz437 Qz50.
Import lemmas.
Import Qz104a Qz104b Qz104d Qz104c Qz1049 Qzd33 Qz865 Qz869 Qz60f Qz8c Qz9b4 Qz1017.
Local Opaque evaluate guest_table guestAst.
Import Qz101c.
Theorem header_withdrawal_count_and_arguments input ctxt s0 k en caller site hdr si pl arr n rows count ls:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
checked_live_saved_pairs start ->reached Qz1d.entry_call start payload_header_body en ->
heap_ptr_at en hdr ->w2n hdr<=w2n heap_limit ->sponge_block_table en hdr ->has_word en(strlit "si")si ->memory en si=panSem.Word pl ->
w2n sponge_frontier<=w2n pl ->w2n pl+48<=w2n hdr ->
memory en(pl+n2w 32)%w=panSem.Word arr ->memory en(pl+n2w 40)%w=panSem.Word(n2w n) ->n<=2^32 ->
(0<n ->w2n sponge_frontier<=w2n arr /\descriptor_order start hdr arr) ->w2n arr+16*n<=w2n hdr ->indexed_descriptor_values en arr hdr n ->
remembered_pair en(pl+n2w 48)%w rows count ->w2n count<=2^32 ->w2n sponge_frontier<=w2n(pl+n2w 48)%w ->
w2n(pl+n2w 48)%w+16<=w2n hdr ->descriptor_order start hdr(pl+n2w 48)%w ->
lreach payload_header_body en site caller ->calls_here site(strlit "build_mpt_indexed")withdrawal_args ->
Qz7e.entry_call caller(strlit "build_mpt_indexed")withdrawal_args(function_body guestFn_build_mpt_indexed)ls One ->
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
End Qz104e.

Module Qz104f.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Qz1041 Qz1043 Qz1040 Qza02 Qza03 Qza08 Qz384 Qz400 Qz29e Qz436 Qz3e Qz17 Qz3 Qz5 Qz1 Qz7e Qz31f Qz100d Qz1a3 Qz162 Qz4b Qza0a Qz9ed Qz40a Qz2f5 Qz9e5 Qz99a.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Ast.
Import Qz1044 Qzb37 Qz1045 Qza0c Qza11 Qz1a2 Qz103f Qz100e Qz29f Qzb51 Qz2ff.
Import Qz1046 Qza15 Qz101c Qz103e Qzb8f Qzb52 Qzb90 Qz46 Qz7fa Qzdb.
Import extra.
Import SourceSemantics.
Import Qz1047 Qz1048 Qza0b Qz320 Qz2f4 Qz9e4 Qz46b Qz19d Qz1d Qz22 Qz437 Qz50.
Import Qz1049 Qz104a Qz104e Qz104b Qz869 Qz1031.
Local Opaque guestAst.
Import Qzd33 Qzc77 Qzd2f Qzd3f Qz865 Qz60f Qz8c.
Import lemmas.
Theorem initialized_header_withdrawal_count input ctxt s0 k en caller site ls:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
checked_live_saved_pairs start ->reached Qz1d.entry_call start payload_header_body en ->
lreach payload_header_body en site caller ->calls_here site(strlit "build_mpt_indexed")withdrawal_args ->
Qz7e.entry_call caller(strlit "build_mpt_indexed")withdrawal_args(function_body guestFn_build_mpt_indexed)ls One ->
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
checked_live_saved_pairs start ->reached Qz1d.entry_call start payload_header_body en ->
lreach payload_header_body en site caller ->calls_here site(strlit "build_mpt_indexed")withdrawal_args ->
Qz7e.entry_call caller(strlit "build_mpt_indexed")withdrawal_args(function_body guestFn_build_mpt_indexed)ls One ->
builder_argument_bounds start caller withdrawal_args.
Proof.
intros D start Sites At Lex Here Enter;exact(proj2(initialized_header_withdrawal_count input ctxt s0 k en caller site ls D Sites At Lex Here Enter)).
Qed.
End Qz104f.

Module Qz1050.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import Qz102d Qz102e Qz1030 Qzb87 Qzb85 Qzb90 Qzb52 Qz162 Qz4b Qz9ed Qz1d Qz100d Qz7e Qz31f Qz19d Qz3 Qz5 Qz1 Qz437 Qz22 Qz60f Qz50 Qz102a Qz100e.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Local Lemma root_handle_argument {F}(s:state 64 F) key dst ls h:
code s=guest_table ->
Qz7e.entry_call s(strlit "mpt_root")[Var Local key;Var Local dst](function_body guestFn_mpt_root)ls One ->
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

Import Qz103d Qz103c Qz103e Qz104f Qz1049 Qz104a Qz1031 Qz384 Qz865 Qz869 Qz17.
Definition execution_index_entries {F}(start:state 64 F):=forall en site caller args ls,
reached Qz1d.entry_call start(function_body guestFn_execute_block)en ->lreach(function_body guestFn_execute_block)en site caller ->
calls_here site(strlit "build_mpt_indexed")args ->Qz7e.entry_call caller(strlit "build_mpt_indexed")args(function_body guestFn_build_mpt_indexed)ls One ->
In args execute_builder_args ->execution_index_inputs start(set_locals ls(dec_clock caller)).
Theorem reached_builder_root_handle input ctxt s0 k entry site caller args:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
checked_live_saved_pairs start ->separated_index_rows start ->execution_index_entries start ->
reached Qz1d.entry_call start(function_body guestFn_build_mpt_indexed)entry ->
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
reached Qz1d.entry_call start(function_body guestFn__node_rlp_fill)fill ->
exists h node,has_word fill(strlit "node")node /\node<>n2w 0 /\
(typed_encoding_root fill h node \/exists en site caller args,
reached Qz1d.entry_call start(function_body guestFn_compute_state_root)en /\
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
End Qz1050.

Module Qz1051.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz1029 Qz1031 Qz1032 Qz1026 Qz1d Qz7e Qz31f Qz100d Qz3 Qz5 Qz1 Qz50 Qz17 Qz437 Qz22 Qz865 Qz869 Qz60f.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import Qz102d Qz1035 Qz1036 Qz1037 Qz1039.
Import Qz103b Qz1050 Qz103c.
Theorem measured_walk_from_mixed_roots input ctxt s0 k:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
checked_live_saved_pairs start ->
separated_index_rows start ->execution_index_entries start ->
state_root_disjoint_pools start ->measured_finish_sites Qz1d.entry_call start.
Proof.
intros D start Pairs Row Entries Witness.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
pose proof(declaration_base _ _ _ D)as Base.
destruct(checked_pair_order start M Base(live_saved_pairs_sound _ (proj1 M) Pairs))as[Prior Saved].
apply(measured_from_dv_roots start (proj1 M)).
{ intros fill At;destruct(reached_fill_setup start fill M Base Prior Saved At)as(Map & Arenas & _ & Layout).
exact(conj Map(conj Arenas Layout)). }
intros fill At.
destruct(mixed_fill_layout_cases input ctxt s0 k fill D Pairs Row Entries At)
as(h & node & Node & Non & [Typed|(en & site & caller & args & En & Path & Call & Args & Eq & Word)]).
- left;exists h,node;exact(conj Node Typed).
- right;right.
destruct(reached_fill_cache_misses start fill (proj1 M) At)as(root & handle & n & _ & _ & _ & _ & _ & N & _ & _ & Tag & _ & Miss & _ & Digest).
unfold has_word in N;rewrite Node in N;injection N as <-.
assert(Same:memory caller=memory fill)by exact(f_equal memory Eq).
destruct(Witness node h en site caller args En Path Call Args Word Non ltac:(now rewrite Same)
ltac:(now rewrite Same) ltac:(now rewrite Same))as(hp & live & kinds & Pool & In).
exists node,hp,live,kinds;exact(conj Node(conj Tag(conj(dv_pool_state_frame caller fill hp live kinds Eq Pool)In))).
Qed.

Import Base.
Import panSem panProps.
Import ffi.
Import Ast GasLimit.
Import Challenge NatE Observations SourceSemantics SubmissionModel.
Import Submission.
Import Qz81a Qz3 Qz81 Qz437 Qz22 Qz2f3 Qz869 Qz17 Qz82 Qz7e Qze8 Qz861 Qz860 Qz5 Qze5e Qz8cd Qz1d Qze9 Qz82a Qz823.

Open Scope N_scope.

Import Qz103a.
Import Qz1031.
End Qz1051.

Module Qz1052.
Import Base.
Import words.
Import mlstring.
Import string.
Import panSem.
Import Qzb96 Qzb9b Qzb88 Qzb87 Qz911 Qz921 Qz8ce Qz1.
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
End Qz1052.

Module Qz1053.
Import Qzb96.
Import Qz869.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz19d Qz1d Qz5 Qz3 Qz1 Qz196 Qz7e Qz4be Qz4bf Qz46c Qz87f Qz87e Qz87c Qz4b.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz1b Qz3e Qz3a3 Qz159 Qz3c Qz359 Qz17 Qz37e Qz880 Qz881 Qz882 Qz883 Qz62b Qz7f.
Import lemmas.
Import Qz884 Qzba Qz37d Qz30c Qz96 Qz465 Qz62c Qz888 Qz88c Qz7a.
Import Parameters.
Import Qz88d Qz62c Qz320 Qz46b Qz34f Qz31c Qzba Qz31f.
Import Qz886 Qz887 Qz888 Qz88c Qz885 Qz88b Qz9a.
Import Qz892 Qz894 Qz893 Qz436 Qz400 Qz39b Qz3fc Qz3fa Qz89c Qz89d Qz89a Qz40c Qz46 Qz40a Qz89e Qz891.
Import Parameters.
Import Qz8a1 Qz88c Qz888 Qz86c Qz86f Qz89a Qz8a4 Qz8a5 Qz62c Qz5f Qz61 Qz3c Qz3e Qz896 Qz86b Qz72 Qz433.
Import Qz8a6 Qz62a Qz37e Qz86d Qz617 Qz382 Qz625 Qz626 Qz3c5 Qz4c Qz38a Qzca.

Import Qz8ad Qz8ac Qz8ae Qz880 Qz882 Qz86b Qz4be Qz6be Qzba.
Import Qz8af Qz4d.
Import Qz320 Qz2f4 Qz46b Qzc Qz196 Qz34f Qz8a5.
Import Qz8b0 Qz8b1 Qz8b2 Qz8a9 Qz8ab Qz8b3 Qz870 Qz8b4 Qz1a3 Qz8a1 Qz886.
Import Qz8c0 Qz89d Qz63 Qz89c Qz89f Qz891.
Import Qz8c1.
Import Qz8c6 Qz8c5 Qz23b Qz3ab.
Import Qz8c8 Qza3e Qza15 Qza3d Qz9ed Qz2ff Qz22 Qz1d Qz40a Qz437 Qz88b Qz8bd.
Import SourceSemantics.
Local Opaque guestAst guest_table evaluate.
Import Qza45 Qz9b4 Qz8c Qz313 Qz1a2.
Import Qza4a Qza48 Qza3c Qz90e Qz911 Qz8cb Qz1b Qz60.
Local Opaque guestAst guest_table evaluate.
Import Qza66 Qza65 Qz60f Qza4b.

Import Qzb95 Qzb97 Qzb99 Qzb88 Qzb33 Qzb87 Qzb8f Qza47 Qz8c4 Qzb89 Qza3d.
Import Qz103c Qzbce.
Local Opaque guestAst.
Definition separated_setter_effect `{pair_check : DescriptorPairCheck} {F}(start:state 64 F):=forall s t h arr n ptr len ret,
reached Qz1d.entry_call start setter_body s ->has_word s(strlit "m")h ->typed_root_handle s h ->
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
assert(Enter:Qz7e.entry_call st(strlit "mpt_set")indexed_args setter_body ls rt)by(exists vs;split;[exact Args|split;[exact Look|eapply returned_discard_has_clock;exact Step]]).
assert(Visit:reached Qz1d.entry_call start setter_body(set_locals ls(dec_clock st)))by(eapply reached_child;[exact At|eapply called_run;exact Enter]).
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
End Qz1053.

Module Qz1054.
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
Import Qz5 Qz2a0 Qz1 Qz886 Qzb96 Qz436 Qz8d3 Qz910 Qz8d2 Qzb33 Qzb88 Qz4bf Qz191 Qz17 Qzbce Qz1052 Qzb9b Qz19d Qz8a1 Qz7e Qz49 Qz1053 Qz8d4 Qzb9d Qzb9e Qz89e Qz89f Qz1d Qzbaa Qzb87 Qzbca Qz61.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.
Definition internal_index_insertion `{pair_check : DescriptorPairCheck} {F}(start:state 64 F):=forall (s t:state 64 F) h node vp vl arr count,
mapped start ->base_addr start=n2w sourceBase ->reached Qz1d.entry_call start insert_set_call s ->
has_word s(strlit "m")h ->has_word s(strlit "root")node ->encoded_index_paths s h ->memory s h=Word node ->node<>n2w 0 ->(theWord(memory s node)=n2w 2 \/theWord(memory s node)=n2w 3) ->
typed_root_handle s h ->has_word s(strlit "vptr")vp ->has_word s(strlit "vlen")vl ->indexed_value_range h vp vl ->tracked_indexed_descriptor_values s arr h count ->w2n arr+16*count<=w2n h ->
evaluate(insert_set_call,s)=(None,t) ->exists r,has_word t(strlit "m")h /\has_word t(strlit "root")r /\typed_returned_node t h r /\tracked_indexed_descriptor_values t arr h count.
Theorem separated_typed_setter_arm `{pair_check : DescriptorPairCheck} {F}(start s t:state 64 F)h arr n old ptr len:
mapped start ->base_addr start=n2w sourceBase ->reached Qz1d.entry_call start setter_update_arm s ->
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
End Qz1054.

Module Qz1055.
Import Base.
Import words.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import Qz1054 Qz1053 Qz103c Qzbcc Qzbc9 Qzb96 Qz17 Qz1d Qz5 Qz1 Qz22 Qz437 Qz31f Qza25.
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
End Qz1055.

Module Qz1056.
Import Base Classical.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qz2f5 Qz7e Qz5 Qz99a Qz9e4 Qz3a6 Qzb1c.
Definition published_withdrawals_key:=strlit "wd_rlp_slices".
Local Definition after_publication f:=after_init_name f && negb(bool_decide(f=strlit "payload_header")).
Local Example withdrawals_closed:
forallb(entry_ok published_withdrawals_key after_publication)(functions guestAst)=true /\
keeps_key published_withdrawals_key after_publication withdrawal_builder_tail=true /\
keeps_key published_withdrawals_key after_publication (binding_continuation header_binding)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.

Theorem execution_withdrawal_pointer {F}(header last resumed caller:state 64 F) r site:
code header=guest_table -> code resumed=guest_table ->
evaluate(withdrawal_builder_tail,header)=(r,last) ->
FLOOKUP(globals resumed)published_withdrawals_key=FLOOKUP(globals last)published_withdrawals_key ->
reached(binding_continuation header_binding)resumed site caller ->
FLOOKUP(globals caller)published_withdrawals_key=FLOOKUP(globals header)published_withdrawals_key.
Proof.
intros C C' Run Resume Path. destruct withdrawals_closed as(Closed & Tail & Cont).
rewrite(proj2(reached_keeps_key _ _ Closed _ _ _ _ C' Cont Path)),Resume.
exact(run_keeps_key _ _ Closed (_,header) C Tail _ _ Run).
Qed.
End Qz1056.

Module Qz1057.
Import Base Classical.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz7e Qz99b Qzd40 Qz46b Qz9e4 Qz5 Qz1d Qz2a0 Qz2f4 Qz1056 Qzc84 Qz2ff Qz1a2 Qza01 Qz384 Qz19d Qza00 Qz431.
Local Definition at_execute(p:prog 64):=match p with
|panLang.Call _ f _=>bool_decide(f=strlit "execute_block")|_=>false end.
Local Example header_before_execute:
guest_sites header_bind_mark Qz1d.entry_call=[header_binding] /\
forallb(cut_entry header_bind_mark at_execute (fun _=>true))(functions guestAst)=true /\
before_cut header_bind_mark at_execute (fun _=>true) Qz1d.entry_call=true /\
before_cut header_bind_mark at_execute (fun _=>true) exec_call=false /\
forallb(excluded_entry at_execute outside_system)(functions guestAst)=true /\
excludes_site at_execute outside_system payload_header_body=true.
Proof. vm_compute;repeat split;reflexivity. Qed.





Import Qz321 Qzb19 Qzb1c Qzb1a Qz51.
Local Definition at_withdrawal_builder(p:prog 64):=match p with
|Seq(Call _ f (Var Global k::_)) _=>bool_decide(f=strlit "build_mpt_indexed" /\k=strlit "wd_rlp_slices")
|_=>false end.
Local Definition header_children f:=header_trie_leaf f && negb(bool_decide(f=strlit "execute_block")).
Local Example withdrawals_spine:
forallb(excluded_entry at_withdrawal_builder header_children)(functions guestAst)=true /\
checked_spine at_withdrawal_builder header_children payload_header_body=true.
Proof. vm_compute;split;reflexivity. Qed.

Theorem execution_uses_published_pointer {F}(en rows caller h fin:state 64 F) ret site:
code en=guest_table ->reached payload_header_body en withdrawal_builder_tail rows ->
evaluate(payload_header_body,en)=(Some(panSem.Return ret),fin) ->
reached constructor_tail(set_var(strlit "hdr")ret(set_locals(locals h)fin))site caller ->
FLOOKUP(globals caller)published_withdrawals_key=FLOOKUP(globals rows)published_withdrawals_key.
Proof.
intros C At Run Path. destruct withdrawals_spine as(Closed & Spine).
pose proof(spine_caller_path at_withdrawal_builder header_children Closed payload_header_body Spine en rows withdrawal_builder_tail C At eq_refl)as P.
destruct(evaluate(withdrawal_builder_tail,rows))as[result last]eqn:E.
destruct(caller_path_exit_memory _ _ _ _ _ P _ _ E)as(t & Whole & Same).
rewrite Run in Whole;injection Whole as <- <-.
unfold memory_globals in Same;injection Same as Mem G.
eapply (execution_withdrawal_pointer rows last (set_var(strlit "hdr")ret(set_locals(locals h)fin)) caller _ site);[exact(path_code _ _ C _ _ At)|exact(eq_trans(evaluate_code_invariant _ _ _ _ Run) C)|exact E| |exact Path].
change(FLOOKUP(globals fin)published_withdrawals_key=FLOOKUP(globals last)published_withdrawals_key);rewrite G;reflexivity.
Qed.
Import Qz82e Qz465 Qz8c.
Fixpoint returned_tail(mark:prog 64->bool)(p:prog 64):option(prog 64):=
if mark p then Some p else match p with
|Dec _ _ _ q|DecCall _ _ _ _ q=>returned_tail mark q
|Seq a q=>if ordinary_with_bytes a then returned_tail mark q else None
|_=>None end.
Lemma returned_tail_sound {F} mark p target:returned_tail mark p=Some target ->
forall root(start s t:state 64 F)ret,reached root start p s ->
evaluate(p,s)=(Some(panSem.Return ret),t) ->exists u last,reached root start target u /\ evaluate(target,u)=(Some(panSem.Return ret),last).
Proof.
induction p;intros Check root start st fin ret Path Run;
cbn[returned_tail]in Check;
match type of Check with context[if ?test then _ else _]=>destruct test eqn:Test in Check end;
try solve[injection Check as <-;eauto];try discriminate.
- destruct(declaration_return_frame _ _ _ _ _ _ _ _ _ Path Run)as(v & last & _ & _ & R & E & _).
eapply IHp;eassumption.
- destruct(ordinary_with_bytes p1)eqn:Fall;[|discriminate].
destruct(Qz8c.seq_return_after p1 p2 st fin ret (fun x y v E=>byte_flow_sound p1 Fall x y _ E) Run)as(mid & A & B).
eapply IHp2;[exact Check|eapply reached_child;[exact Path|eapply seq_right_run;exact A]|exact B].
- destruct(binding_return_frame _ _ _ _ _ _ _ _ _ _ Path Run)as(vs & b & ls & rt & val & z & last & _ & _ & _ & _ & R & E & _).
eapply IHp;eassumption.
Qed.
Local Example withdrawals_on_return:
returned_tail at_withdrawal_builder payload_header_body=Some withdrawal_builder_tail.
Proof. vm_compute;reflexivity. Qed.



Import Qz1c7 Qz2f5 Qz17.
End Qz1057.

Module Qz1058.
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
Import Qz1056 Qz1057 Qzb1c Qz104a Qz104f Qz103e Qz1c7 Qz17 Qz22 Qz437 Qz19d Qz7e Qz1d Qz100d Qz191 Qzb19 Qz869 Qz8c Qz2a0 Qz9b4 Qzb1e Qz1a2 Qz384 Qz1a3 Qz3 Qz5 Qz436 Qz162 Qz4b Qzb8f Qzb52 Qz9ed.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Lemma caller_spine_lexical {F} mark target (u:state 64 F) p s:
caller_path mark target u p s ->forall root st,lreach root st p s ->lreach root st target u.
Proof.
induction 1;intros root st Hit;try exact Hit.
all:apply IHcaller_path;eapply lrs;[exact Hit|];econstructor;eassumption.
Qed.
End Qz1058.

Module Qz1059.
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
Import Qz5e2 Qz436 Qz435 Qz43a.
Import Qz74c Qz1a2 Qz40a Qz400 Qz5dc Qz5db.
Import Qz78e Qz9cc.

Import Qza02 Qz19f.
Import Qza14 Qza05 Qz191 Qza15 Qza0a Qz384 Qz2ff.
Import Qzb19 Qzb18 Qzb1a.
Import Qzb35 Qzb4c Qz1057 Qz634 Qz5f9 Qz5da Qzb1c Qz104a Qz22 Qz1.
Local Definition at_withdrawal_count(p:prog 64):=match p with Dec k _ _ _=>bool_decide(k=strlit "nwd")|_=>false end.
Local Example withdrawal_count_path:
prefix_target at_withdrawal_count [strlit "wr"] withdrawal_root_body=Some after_header_trie /\
output_tail_floor_check withdrawal_root_body=true /\
forallb(excluded_entry at_withdrawal_count Qz5da.writer_family)(functions guestAst)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.

Theorem header_withdrawal_array_apart {F}(s t rows:state 64 F) hdr ret:
mapped s ->heap_ptr_at s hdr ->w2n hdr<=w2n heap_limit ->
evaluate(payload_header_body,s)=(Some(panSem.Return ret),t) ->
reached payload_header_body s withdrawal_builder_tail rows ->
exists dst arr,has_word rows(strlit "wr")dst /\
FLOOKUP(globals rows)(strlit "wd_rlp_slices")=Some(ValWord arr) /\
w2n hdr<=w2n dst /\ w2n dst+32<=w2n arr /\ w2n arr<=w2n heap_limit.
Proof.
intros M H Cap Run Hit;destruct withdrawal_root_steps as(A & B & Closed).
destruct(checked_prefix _ _ _ _ first_byte_site _ _ _ _ _ (reached_root _ _) Run)as(first & lastb & Rb & _ & Byte).
destruct(after_byte_store _ _ _ _ _ _ Byte)as(c & Put & More).
assert(Rc:reached payload_header_body s byte_tail c)by(eapply reached_child;[exact Rb|apply seq_right_run,Put]).
destruct(checked_prefix _ _ _ _ A _ _ _ _ _ Rc More)as(entry & z & At & _ & Body).
assert(Floor:allocated_through(w2n hdr)(globals entry)).
{ destruct payload_floor_checks as(_ & Marks & Pure & No);destruct permanent_sponge_checks as(C & _).
refine(runtime_heap_floor payload_header_body s (w2n hdr) (proj1 M) _ withdrawal_root_binding Closed Marks Pure _ _ entry At eq_refl).
- intros q y args Visit Here;pose proof(excluded_reach _ _ C _ _ _ _ (proj1 M) No Visit)as Off.
destruct q;cbn[calls_here]in Here;try contradiction;destruct Here as[-> _];discriminate Off.
- exists hdr;exact(conj H(conj(N.le_refl _)Cap)). }
destruct Floor as(dst & Ptr & Low & Fit).
destruct(reached_literal_allocation s entry z payload_header_body (strlit "wr") withdrawal_root_body 32 dst ret (path_mapped _ _ _ _ M At) Ptr Fit ltac:(vm_compute;reflexivity) At Body)as(bound & fin & Site & Mb & L & _ & Globals & Room & Limit & Tail).

destruct withdrawal_count_path as(WP & Flow & Obs).
destruct(checked_prefix _ _ _ _ WP withdrawal_root_body bound bound fin ret (reached_root _ _) Tail)
as(post & last & Path & Slots & E).
assert(W:has_word post(strlit "wr")dst)by(unfold has_word;rewrite(Slots _ (or_introl eq_refl)),L,FLOOKUP_UPDATE;reflexivity).
set(next:=heap_next dst(n2w 32)).
assert(Hp:heap_ptr_at bound next)by(unfold heap_ptr_at;rewrite Globals,FLOOKUP_UPDATE;reflexivity).
pose proof(observed_output_floor at_withdrawal_count withdrawal_root_body bound post after_header_trie (w2n next) Obs (proj1 Mb) Flow
(ex_intro _ next (conj Hp(conj(N.le_refl _)Limit))) Path eq_refl)as HpPost.
destruct(header_withdrawal_builder_state post last next dst ret (path_mapped _ _ _ _ Mb Path) HpPost W E)
as(arr & top & count & u & end_ & Pub & Phase & Count & Arr & Nwd & Wr & _ & Fits & CapTop & _).
assert(U:u=rows).
{ destruct Qz1057.withdrawals_spine as(Cl & Sp).
apply(spine_site_unique _ _ Cl payload_header_body s u rows withdrawal_builder_tail Sp (proj1 M) eq_refl);
[exact(reached_trans _ _ _ _ _ _ Site (reached_trans _ _ _ _ _ _ Path Pub))|exact Hit]. }
subst u;exists dst,arr;split;[exact Wr|split;[exact Arr|unfold next in *;lia]].
Qed.
End Qz1059.

Module Qz105a.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import lemmas.
Import Qz5 Qz1 Qz869 Qzdb.
Import Ast.
Import SourceSemantics.
Import Qzd3a Qzb90 Qz3 Qz7e Qz1d Qz60f Qzb52 Qz162 Qz9ed Qz40a Qz436 Qzb8f Qz7fa Qzd33 Qz46 Qz29f.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Theorem builder_preserves_input_descriptors input ctxt s0 k s t hdr dst lower ret mark arr n:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1d.entry_call start(function_body guestFn_build_mpt_indexed)s ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
indexed_descriptor_call s mark arr n ->(0<n ->descriptor_order start hdr arr) ->
(0<n ->w2n sponge_frontier<=w2n arr) ->allocated_through(w2n hdr)(globals s) ->
sponge_block_table s hdr ->has_word s(strlit "out")dst ->
(w2n arr+16*n<=w2n dst \/w2n dst+32<=w2n arr) ->w2n dst+32<=dimword 64 ->
evaluate(function_body guestFn_build_mpt_indexed,s)=(Some(panSem.Return ret),t) ->
lower<=clock t ->indexed_descriptor_values t arr mark n.
Proof.
intros D start At Prior Saved Call Order Floor Alloc Tab Out Apart Fit Run Time j J.
pose proof Call as(_ & _ & _ & _ & Room & Values).
destruct(Values j J)as(ptr & len & P & L & R).
set(slot:=(arr+n2w(16*j))%w).
assert(S:w2n slot=w2n arr+16*j)by(unfold slot;apply frame_slot_offset;pose proof(w2n_lt mark);lia).
assert(Len:(slot+n2w 8)%w=tx_length_cell arr j).
{ unfold tx_length_cell,slot;rewrite <-WORD_ADD_ASSOC,word_add_n2w;reflexivity. }
assert(Ord:descriptor_order start hdr slot).
{ destruct(Order ltac:(lia))as[Low|Keys];[left;lia|right;intros key H;specialize(Keys key H);lia]. }
destruct(indexed_builder_keeps_separate_pair input ctxt s0 k s t hdr dst lower ret mark arr n slot ptr len
D At Prior Saved Call Order Ord ltac:(specialize(Floor ltac:(lia));lia) ltac:(lia)
(conj P (eq_ind_r (fun a=>memory s a=Word len) L Len)) Alloc Tab Out ltac:(lia) Fit Run Time)as(P2 & L2).
exists ptr,len;rewrite Len in L2;auto.
Qed.
End Qz105a.

Module Qz105b.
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
Import Qz1056 Qz1057 Qzb1c Qz104a Qz104f Qz103e Qz1c7 Qz17 Qz22 Qz437 Qz19d Qz7e Qz1d Qz100d Qz191 Qzb19 Qz869 Qz8c Qz2a0 Qz9b4 Qzb1e Qz1a2 Qz384 Qz1a3 Qz3 Qz5 Qz436 Qz162 Qz4b Qzb8f Qzb52 Qz9ed.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import Qz1058 Qz1059 Qz105a Qz1048 Qz1049 Qz865 Qz321 Qzb90 Qz100e Qz2ff Qz101c Qzdb Qz22 Qz437 Qz1.
Theorem returning_header_withdrawal_values input ctxt s0 k en rows ret last:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
checked_live_saved_pairs start ->reached Qz1d.entry_call start payload_header_body en ->
reached payload_header_body en withdrawal_builder_tail rows ->evaluate(withdrawal_builder_tail,rows)=(Some(panSem.Return ret),last) ->
exists after hdr mark arr n,reached Qz1d.entry_call start withdrawal_builder_tail rows /\
FLOOKUP(globals rows)published_withdrawals_key=Some(ValWord arr) /\
evaluate(panLang.Call(Some(None,None))(strlit "build_mpt_indexed")withdrawal_args,rows)=(None,after) /\
reached Qz1d.entry_call start after_withdrawal_trie after /\heap_ptr_at rows mark /\ has_word rows(strlit "nwd")(n2w n) /\ w2n sponge_frontier<=w2n arr /\ n<=2^32 /\w2n arr+16*n<=w2n mark /\indexed_descriptor_values after arr mark n /\
(0<n ->descriptor_order start hdr arr) /\sponge_block_table rows hdr /\w2n mark<=w2n heap_limit.
Proof.
intros D start Sites En Hit Run.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
pose proof(path_code _ _ (proj1 M) _ _ En)as Ce.
destruct Qz1057.withdrawals_spine as(Closed & Spine).
pose proof(spine_caller_path _ _ Closed _ Spine en rows withdrawal_builder_tail Ce Hit eq_refl)as P.

destruct(caller_path_exit_memory _ _ _ _ _ P _ _ Run)as(fin & Whole & Same).
destruct(payload_header_binding_entry start en (proj1 M) En)as(h & bindings & rt & To & Act & Eq).
destruct(initialized_header_binding_descriptors input ctxt s0 k h D To)
as(base & si & pl & tx & count & Base & Cap0 & Tab0 & _).
assert(BaseEn:heap_ptr_at en base)by(rewrite Eq;exact Base).
destruct(header_withdrawal_array_apart en fin rows base ret (path_mapped _ _ _ _ M En) BaseEn Cap0 Whole Hit)
as(dst & array & Dest & Array & Dlow & Apart & End).
pose proof(caller_spine_lexical _ _ _ _ _ P _ _ (lr0 _ _))as Lex.
set(call:=panLang.Call(Some(None,None))(strlit "build_mpt_indexed")withdrawal_args).
change(evaluate(Seq call after_withdrawal_trie,rows)=(Some(panSem.Return ret),last))in Run.
destruct(returning_sequence call _ rows last ret eq_refl Run)as(mid & Called & _).
destruct(ordinary_call_exit _ _ _ _ _ Called Logic.I)as(vs & b & ls & sh & v & u & Args & Look & Body & _ & Mid).
assert(Cr:code rows=guest_table)by exact(path_code _ _ Ce _ _ Hit).
assert(Entry:Qz7e.entry_call rows(strlit "build_mpt_indexed")withdrawal_args(function_body guestFn_build_mpt_indexed)ls One).
{ exists vs;split;[exact Args|split;[|exact(returned_discard_has_clock _ _ _ _ Called)]].
unfold lookup_code in Look|-*;rewrite Cr,builder_decl in Look|-*;destruct(_ && _)%bool;congruence. }
pose proof(lrs _ _ _ _ _ _ Lex (l_seql call after_withdrawal_trie rows))as CallSite.
destruct(initialized_header_withdrawal_inputs input ctxt s0 k en rows call ls D Sites En CallSite ltac:(split;reflexivity) Entry)
as(hdr & mark & arr & n & out & A & Hp & Bound & Room & Values & Order & Low & Cap & Table).

assert(ArgVals:arr=array /\out=ValWord dst /\ has_word rows(strlit "nwd")(n2w n)).
{ unfold withdrawal_args in A;cbn[OPT_MMAP eval]in A;rewrite Array,Dest in A.
unfold has_word;destruct(FLOOKUP(locals rows)(strlit "nwd"));[injection A;intros;subst;auto|discriminate]. }
destruct ArgVals as[-> [-> Nwd]].
pose proof(reached_trans _ _ _ _ _ _ En Hit)as Rows.
assert(Site:reached Qz1d.entry_call start call rows)by(eapply reached_child;[exact Rows|apply seq_left_run]).
assert(Enter:reached Qz1d.entry_call start(function_body guestFn_build_mpt_indexed)(set_locals ls(dec_clock rows))).
{ eapply reached_child;[exact Site|apply called_run with(rt:=One);exact Entry]. }
assert(B:b=function_body guestFn_build_mpt_indexed /\sh=One).
{ unfold lookup_code in Look;rewrite Cr,builder_decl in Look;destruct(_ && _)%bool;split;congruence. }
destruct B as[-> ->].
destruct(entry_locals rows _ _ _ _ _ _ _ _ _ Cr builder_decl Entry A)as(_ & EqLs);subst ls.
destruct(checked_pair_order start M (declaration_base _ _ _ D)(live_saved_pairs_sound _ (proj1 M) Sites))as[Pr Sv].
assert(Front:w2n sponge_frontier<=w2n array)by(destruct Tab0 as(bs & tab & _ & _ & Bot & Gap & Fit & _);lia).
exists mid,hdr,mark,array,n;split;[exact Rows|split;[exact Array|split;[exact Called|]]].
split;[eapply reached_child;[exact Rows|apply seq_right_run;exact Called]|].
split;[exact Hp|];split;[exact Nwd|];split;[exact Front|];split;[exact Bound|split;[exact Room|split;[|auto]]].
subst mid;unfold indexed_descriptor_values;cbn[set_locals memory].
eapply(builder_preserves_input_descriptors input ctxt s0 k _ u hdr dst 0 v mark array n D Enter Pr Sv).
- unfold indexed_descriptor_call;split;[exact Hp|split;[reflexivity|split;[reflexivity|exact(conj Bound(conj Room Values))]]].
- exact Order.
- auto.
- exists mark;exact(conj Hp(conj Low Cap)).
- exact Table.
- reflexivity.
- right;exact Apart.
- pose proof(w2n_lt heap_limit);lia.
- exact Body.
- lia.
Qed.
End Qz105b.

Module Qz105c.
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
Import Qz7f Qz1a3.
Import Qz5 Qz3 Qz1 Qz2a0 Qz17 Qza4 Qz3b1 Qz3b5 Qza17 Qz3ac Qz3ab Qz63 Qz2a6 Qz46 Qz195 Qz60.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qzb29 Qzb28 Qzb31 Qzb2d Qzb30 Qz436 Qzdb Qz29f Qz3d Qz7 Qz1b Qz4b.
Import Qzb32 Qz7f9 Qz465 Qz3e.
Import list.
Import Qzb3d Qz162 Qz49.
Import Qzb29 Qzb28 Qzb31 Qzb2d Qzb30 Qz436 Qzdb Qz29f Qz3d Qz7 Qz1b Qz4b.
Import Qzb32 Qz7f9 Qz465 Qz3e.
Import Qz9ed Qz400 Qz191 ProtectedGlobal Qz2a5 Qz29e Qz8c.
Import Qzc72 Qzb3e Qz6a3 Qz39b Qz3fa Qz3fc.
Theorem header_request_hash_memory {F}(s t:state 64 F) base hp n dst hdr:
mapped s ->sha_globals s sha_state_address sha_pad_address ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->
FLOOKUP(locals s)(strlit "reqs")=Some(panSem.RStruct[ValWord base;ValWord(n2w n)]) ->has_word s(strlit "rh")dst ->
n<=5 ->w2n hdr<=w2n base ->w2n base+80<=w2n hp ->w2n dst+32<=dimword 64 ->
request_prefix s base n(w2n hp) ->w2n sponge_frontier<=w2n base ->
evaluate(discard "compute_requests_hash" header_request_args,s)=(None,t) ->globals t=globals s /\forall a,above_sha_before hdr a ->(w2n a+8<=w2n dst \/w2n dst+32<=w2n a) ->memory t a=memory s a.
Proof.
intros M SG H Cap Reqs Dest Small Low Room Fit Prefix Before E.
destruct(ordinary_call_exit _ _ _ _ _ E Logic.I)as(vs & pc & ls & sh & rv & z & Args & Look & Run & _ & ->).
unfold header_request_args,loc in Args;cbn[OPT_MMAP eval]in Args;rewrite Reqs,Dest in Args;injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "compute_requests_hash")=Some([(strlit "arr",One);(strlit "n",One);(strlit "out",One)],(function_body guestFn_compute_requests_hash,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Run with evaluate(_,?st)=_=>set(entry:=st)in * end.
Ltac param st := unfold st,has_word;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity.
destruct(request_hash_outside entry z base hp n dst hdr rv M SG H Cap ltac:(param entry) ltac:(param entry) ltac:(param entry)
Small Before Room ltac:(lia) Fit Prefix Run)as(G & W).
exact(conj G W).
Qed.
Theorem header_final_keccak_memory {F}(s t:state 64 F) dst ret:
mapped s ->keccak_scratch_layout s sponge_state_address sponge_pad_address sponge_frontier ->
has_word s(strlit "bh")dst ->w2n dst+32<=dimword 64 ->
evaluate(header_final_keccak,s)=(Some(panSem.Return ret),t) ->
FLOOKUP(locals s)(strlit "h")=Some ret /\forall a,w2n sponge_frontier<=w2n a ->(w2n a+8<=w2n dst \/w2n dst+32<=w2n a) ->memory t a=memory s a.
Proof.
intros M (St & Pad & As & Ap & Rs & Rp) Dst Fit E.
destruct(returning_sequence (discard "keccak256" header_keccak_args) _ _ _ _ eq_refl E)as(u & Hash & End).
pose proof(discard_call_locals _ _ _ _ Hash)as Lu.
assert(Len:exists n,eval s(header_load(strlit "pl")72)=Some(ValWord n)).
{ destruct(ordinary_call_exit _ _ _ _ _ Hash Logic.I)as(vs & pc & ls & sh & rv & z & Args & _).
unfold header_keccak_args in Args;cbn[OPT_MMAP]in Args;destruct(eval s(header_load(strlit "pl")64))in Args;[|discriminate Args].
destruct(eval s(header_load(strlit "pl")72))as[value|]eqn:V in Args;[|discriminate Args].
destruct(scalar_load_word s _ _ V)as(w & Eq);exists w;rewrite Eq in V;exact V. }
destruct Len as(n & Len).
rewrite evaluate_eqn in End;cbn[evaluate_body eval loc]in End;rewrite Lu in End.
destruct(FLOOKUP(locals s)(strlit "h"))as[val|]eqn:H in End;[|discriminate End];destruct(_<=?_)in End;[injection End as <- <-|discriminate End].
split;[exact H|intros a Above Apart].
apply(word_keccak_call_frame s u (header_load(strlit "pl")64)(header_load(strlit "pl")72)(loc "bh") _ _ dst n (proj1 M) St Pad Dst Len As Ap ltac:(pose proof(w2n_lt sponge_frontier);lia) ltac:(pose proof(w2n_lt sponge_frontier);lia) Fit Hash (word_points_to a(memory s a))).
- unfold hash_permissions,disjoint_cells,overlaps_bytes;cbn[word_points_to cells];repeat split;intros x Eq Over;subst x;lia.
- reflexivity.
Qed.
End Qz105c.

Module Qz105d.
Import Qz869.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz19d Qz1d Qz5 Qz3 Qz1 Qz196 Qz7e Qz4be Qz4bf Qz46c Qz87f Qz87e Qz87c Qz4b.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz1b Qz3e Qz3a3 Qz159 Qz3c Qz359 Qz17 Qz37e Qz880 Qz881 Qz882 Qz883 Qz62b Qz7f.
Import lemmas.
Import Qz884 Qzba Qz37d Qz30c Qz96 Qz465 Qz62c Qz888 Qz88c Qz7a.
Import Parameters.
Import Qz88d Qz62c Qz320 Qz46b Qz34f Qz31c Qzba Qz31f.
Import Qz886 Qz887 Qz888 Qz88c Qz885 Qz88b Qz9a.
Import Qz892 Qz894 Qz893 Qz436 Qz400 Qz39b Qz3fc Qz3fa Qz89c Qz89d Qz89a Qz40c Qz46 Qz40a Qz89e Qz891.
Import Parameters.
Import Qz8a1 Qz88c Qz888 Qz86c Qz86f Qz89a Qz8a4 Qz8a5 Qz62c Qz5f Qz61 Qz3c Qz3e Qz896 Qz86b Qz72 Qz433.
Import Qz8a6 Qz62a Qz37e Qz86d Qz617 Qz382 Qz625 Qz626 Qz3c5 Qz4c Qz38a Qzca.

Import Qz8ad Qz8ac Qz8ae Qz880 Qz882 Qz86b Qz4be Qz6be Qzba.
Import Qz8af Qz4d.
Import Qz320 Qz2f4 Qz46b Qzc Qz34f Qz8a5.
Import Qz8b0 Qz8b1 Qz8b2 Qz8a9 Qz8ab Qz8b3 Qz870 Qz8b4 Qz1a3 Qz8a1 Qz886.
Import Qz8c0 Qz89d Qz63 Qz89c Qz89f Qz40a Qz891.
Import Qz8c1.
Import Qz8c6 Qz8c5 Qz23b Qz3ab.
Import Qz8c8 Qz8c9 Qz8c4 Qz8c7 Qz8bd.
Import Qz9ed Qza22 Qza20 Qz436 Qz681 Qz183 Qz7f Qz17 Qz196 Qz7 Qz437 Qz3ac Qzdb Qz6b0 Qz22 Qz2ff Qz6af.
Import SourceSemantics.
Import Qz3fa Qza07 Qz89e Qza13 Qz17e Qz3ac Qza10 Qz29e Qz356 Qz72 Qz2a0 Qz49 Qz93.
Local Opaque guestAst guest_table evaluate.
Import Qza24 Qza2e Qz921 Qz82e Qz903 Qz8d4.
Import Qz2f9 Qz63 Qza2f Qza12 Qza04 Qz4d.
Import Qza30 Qza31.
Import Qz3fb Qz29f Qz3df Qz9b Qz9b4 Qz8c Qz50e.
Import Qza32 Qza33.
Import Qza34 Qz8c8 Qz23b Qza35 Qza36 Qza37 Qza39.
Import Qz60f Qz778 Qz1a2 Qza3a Qzb15 Qza4c Qz90e Qz8c4 Qz8c6 Qz162 Qz89c Qz1ad.
Import Qzb16 Qza14 Qzb17 Qzb1a Qza15 Qz63b Qza02 Qz9e4 Qz384 Qza01.
Import Qzb49.
Import Qzb1e Qzb4d Qz9ff.
Import Qzb4f Qzb29.
Definition after_request_encoding:=match after_withdrawal_trie with DecCall _ _ _ _ q=>q|_=>Skip end.
Import Qz105c Qzb3e Qzc72 Qzc6f Qzc70 Qzb31 Qzb2d Qzb30 Qz400 Qzb8f Qz7fa Qzb90 Qz46 Qz8c Qz3e.
Theorem withdrawal_header_suffix {F}(start s t:state 64 F) mark arr nwd rh bh ret:
mapped start ->base_addr start=n2w sourceBase ->reached Qz1d.entry_call start after_withdrawal_trie s ->
allocated_through(w2n mark)(globals s) ->w2n sponge_frontier<=w2n arr ->w2n arr+16*nwd<=w2n mark ->
has_word s(strlit "rh")rh ->has_word s(strlit "bh")bh ->w2n rh+32<=w2n arr ->w2n bh+32<=w2n arr ->
indexed_descriptor_values s arr mark nwd ->evaluate(after_withdrawal_trie,s)=(Some(panSem.Return ret),t) ->
indexed_descriptor_values t arr mark nwd.
Proof.
intros M0 Base At (base & Hp & Low & Limit) Front Room Rh Bh Rfit Bfit Values E.
pose proof(path_mapped _ _ _ _ M0 At)as M.
destruct(tail_binding_view _ _ _ _ _ _ _ _ _ _ (reached_root _ _) E)as(vs & pc & ls & sh & val & z & fin & Args & Look & Enter & Call & X & Site & Tail & ->).
assert(Fn:FLOOKUP guest_table(strlit "encode_execution_requests")=Some([(strlit "rq",One)],(function_body guestFn_encode_execution_requests,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ (proj1 M) Fn Look)as ->.
lazymatch type of Call with evaluate(_,?en)=_=>destruct(framed_request_array en z base val M Hp Limit Call)as(n & top & Bound & -> & Hz & Range & Pref & Keys & Older)end.
lazymatch type of Tail with evaluate(_,?st)=_=>set(u:=st)in * end.

pose proof(reached_trans _ _ _ _ _ _ At Site)as Pub.
pose proof(request_hash_sha_globals start u M0 Base Pub)as SG.
pose proof(request_hash_keccak_layout start u M0 Base Pub)as Layout.
assert(R:has_word u(strlit "rh")rh)by(unfold u,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Rh).
assert(B:has_word u(strlit "bh")bh)by(unfold u,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Bh).
destruct(returning_sequence (discard "compute_requests_hash" header_request_args) header_final_keccak u fin ret eq_refl Tail)as(y & SHA & Kec).
destruct(header_request_hash_memory u y base top n rh mark (path_mapped _ _ _ _ M0 Pub) SG Hz (proj2 Range)
eq_refl R Bound Low (proj1 Range) ltac:(pose proof(w2n_lt arr);lia) Pref ltac:(lia) SHA)as(G & Wsha).
assert(By:has_word y(strlit "bh")bh)by(unfold has_word;rewrite(discard_call_locals _ _ _ _ SHA);exact B).
assert(Ly:keccak_scratch_layout y sponge_state_address sponge_pad_address sponge_frontier)by(unfold keccak_scratch_layout;rewrite G;exact Layout).
destruct(header_final_keccak_memory y fin bh ret (mapped_preserved _ _ _ _ SHA (path_mapped _ _ _ _ M0 Pub))
Ly By ltac:(pose proof(w2n_lt arr);lia) Kec)as(_ & Wkeccak).
assert(Same:forall a,w2n arr<=w2n a ->w2n a+8<=w2n mark ->memory fin a=memory s a).
{ intros a Lo Hi;rewrite Wkeccak by (try right;lia);rewrite Wsha by(first[split;lia|right;lia]);apply Older;lia. }
change(indexed_descriptor_values fin arr mark nwd).
intros j J;destruct(Values j J)as(ptr & len & P & L & Rest).
exists ptr,len;split;[rewrite Same;try exact P|split;[rewrite Same;try exact L|exact Rest]];
unfold tx_length_cell;rewrite frame_slot_offset by(pose proof(w2n_lt mark);lia);lia.
Qed.
End Qz105d.

Module Qz105e.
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
Import Qz5e2 Qz436 Qz435 Qz43a.
Import Qz74c Qz1a2 Qz40a Qz400 Qz5dc Qz5db.
Import Qz78e Qz9cc.

Import Qza02 Qz19f.
Import Qza14 Qza05 Qz191 Qza15 Qza0a Qz384 Qz2ff.
Import Qzb19 Qzb18 Qzb1a.
Import Qzb35 Qzb4c Qz1057 Qz634 Qz5f9 Qz5da Qzb1c Qz104a Qz22 Qz1.
Import Qz1059 Qzc74 Qz93e Qz101c Qz1058 Qz100d.
Local Definition at_count(p:prog 64):=match p with Dec k _ _ _=>bool_decide(k=strlit "nwd")|_=>false end.
Local Example digest_count_path which:
prefix_target at_count [digest_key which] (digest_body which)=Some after_header_trie /\
output_tail_floor_check (digest_body which)=true /\
forallb(excluded_entry at_count Qz5da.writer_family)(functions guestAst)=true /\
returned_tail Qz1057.at_withdrawal_builder after_header_trie=Some withdrawal_builder_tail /\
checked_spine Qz1057.at_withdrawal_builder Qz1057.header_children after_header_trie=true /\
keeps_local (digest_key which) after_header_trie && nobind (digest_key which) after_header_trie=true /\
keeps_local (strlit "wr") after_header_trie && nobind (strlit "wr") after_header_trie=true.
Proof. destruct which;vm_compute;repeat split;reflexivity. Qed.

Theorem late_digest_before_withdrawals {F} which(s t rows:state 64 F) hdr ret:
mapped s ->heap_ptr_at s hdr ->w2n hdr<=w2n heap_limit ->
evaluate(payload_header_body,s)=(Some(panSem.Return ret),t) ->
reached payload_header_body s withdrawal_builder_tail rows ->
exists dst arr,has_word rows(digest_key which)dst /\
FLOOKUP(globals rows)(strlit "wd_rlp_slices")=Some(ValWord arr) /\
w2n hdr<=w2n dst /\ w2n dst+32<=w2n arr /\ w2n arr<=w2n heap_limit.
Proof.
intros M H Cap Run Hit;destruct(digest_steps which) as(A & B & Closed).
destruct(checked_prefix _ _ _ _ first_byte_site _ _ _ _ _ (reached_root _ _) Run)as(first & lastb & Rb & _ & Byte).
destruct(after_byte_store _ _ _ _ _ _ Byte)as(c & Put & More).
assert(Rc:reached payload_header_body s byte_tail c)by(eapply reached_child;[exact Rb|apply seq_right_run,Put]).
destruct(checked_prefix _ _ _ _ A _ _ _ _ _ Rc More)as(entry & z & At & _ & Body).
assert(Floor:allocated_through(w2n hdr)(globals entry)).
{ destruct payload_floor_checks as(_ & Marks & Pure & No);destruct permanent_sponge_checks as(C & _).
refine(runtime_heap_floor payload_header_body s (w2n hdr) (proj1 M) _ (digest_binding which) Closed Marks Pure _ _ entry At ltac:(destruct which;reflexivity)).
- intros q y args Visit Here;pose proof(excluded_reach _ _ C _ _ _ _ (proj1 M) No Visit)as Off.
destruct q;cbn[calls_here]in Here;try contradiction;destruct Here as[-> _];discriminate Off.
- exists hdr;exact(conj H(conj(N.le_refl _)Cap)). }
destruct Floor as(dst & Ptr & Low & Fit).
destruct(reached_literal_allocation s entry z payload_header_body (digest_key which) (digest_body which) 32 dst ret (path_mapped _ _ _ _ M At) Ptr Fit ltac:(vm_compute;reflexivity) At Body)as(bound & fin & Site & Mb & L & _ & Globals & Room & Limit & Tail).

destruct(digest_count_path which)as(WP & Flow & Obs & RP & Sp0 & Keep & KeepWr).
destruct(checked_prefix _ _ _ _ WP (digest_body which) bound bound fin ret (reached_root _ _) Tail)
as(post & last & Path & Slots & E).
assert(W:has_word post(digest_key which)dst)by(unfold has_word;rewrite(Slots _ (or_introl eq_refl)),L,FLOOKUP_UPDATE;destruct which;reflexivity).
set(next:=heap_next dst(n2w 32)).
assert(Hp:heap_ptr_at bound next)by(unfold heap_ptr_at;rewrite Globals,FLOOKUP_UPDATE;reflexivity).
pose proof(observed_output_floor at_count (digest_body which) bound post after_header_trie (w2n next) Obs (proj1 Mb) Flow
(ex_intro _ next (conj Hp(conj(N.le_refl _)Limit))) Path eq_refl)as HpPost.
destruct Qz1057.withdrawals_spine as(Cl & Sp).
assert(Unique:forall u,reached after_header_trie post withdrawal_builder_tail u ->u=rows).
{ intros u Pub;apply(spine_site_unique _ _ Cl payload_header_body s u rows withdrawal_builder_tail Sp (proj1 M) eq_refl);
[exact(reached_trans _ _ _ _ _ _ Site (reached_trans _ _ _ _ _ _ Path Pub))|exact Hit]. }
destruct(returned_tail_sound _ _ _ RP _ post post last ret (reached_root _ _) E)as(again & fin2 & Pub & _).
pose proof(spine_caller_path _ _ Cl after_header_trie Sp0 post again withdrawal_builder_tail (proj1(path_mapped _ _ _ _ Mb Path)) Pub eq_refl)as P.
pose proof(caller_spine_lexical _ _ _ _ _ P _ _ (lr0 _ _))as Lex.
pose proof(lreach_lkeep _ _ _ _ _ Keep Lex)as KeyEq.
pose proof(lreach_lkeep _ _ _ _ _ KeepWr Lex)as WrEq.
pose proof(Unique again Pub)as U1;subst again.
destruct(header_withdrawal_array_apart s t rows hdr ret M H Cap Run Hit)as(wd & arr & Wr & Arr & Dlow & Apart & End).
assert(Wpost:has_word post(strlit "wr")wd)by(unfold has_word in *;rewrite <-WrEq;exact Wr).
destruct(header_withdrawal_builder_state post last next wd ret (path_mapped _ _ _ _ Mb Path) HpPost Wpost E)
as(arr2 & top & count & u & end_ & Pub2 & _ & _ & Arr2 & _ & _ & _ & Fits & _).
pose proof(Unique u Pub2)as U2;subst u;rewrite Arr in Arr2;injection Arr2 as <-.
exists dst,arr;split;[unfold has_word;rewrite KeyEq;exact W|split;[exact Arr|unfold next in *;lia]].
Qed.
End Qz105e.

Module Qz105f.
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
Import Qz1056 Qz1057 Qzb1c Qz104a Qz104f Qz103e Qz1c7 Qz17 Qz22 Qz437 Qz19d Qz7e Qz1d Qz100d Qz191 Qzb19 Qz869 Qz8c Qz2a0 Qz9b4 Qzb1e Qz1a2 Qz384 Qz1a3 Qz3 Qz5 Qz436 Qz162 Qz4b Qzb8f Qzb52 Qz9ed.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import Qz1058 Qz321 Qz2ff Qz101c Qz100e Qzdb Qz1 Qz40a Qzd2f.
Definition published_count_at_return {F}(start en fin:state 64 F)(n:N):=
exists si pl (hdr:word 64),has_word en(strlit "si")si /\memory en si=Word pl /\memory en(pl+n2w 56)%w=Word(n2w n) /\
w2n sponge_frontier<=w2n(pl+n2w 56)%w /\w2n(pl+n2w 56)%w+8<=w2n hdr /\digit_workspace_before start(pl+n2w 56)%w /\
allocated_through(w2n hdr)(globals fin) /\memory fin(pl+n2w 56)%w=Word(n2w n).
Theorem matched_header_withdrawal_count input ctxt s0 k en fin ret rows after n:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
checked_live_saved_pairs start ->reached Qz1d.entry_call start payload_header_body en ->
reached payload_header_body en withdrawal_builder_tail rows ->
evaluate(payload_header_body,en)=(Some(panSem.Return ret),fin) ->
evaluate(panLang.Call(Some(None,None))(strlit "build_mpt_indexed")withdrawal_args,rows)=(None,after) ->
has_word rows(strlit "nwd")(n2w n) ->published_count_at_return start en fin n.
Proof.
intros D start Sites En Hit Whole Called Num.
assert(C:code start=guest_table)by exact(evaluate_decls_functions _ guestAst s0 D).
pose proof(path_code _ _ C _ _ En)as Ce.
destruct Qz1057.withdrawals_spine as(Closed & Spine).
pose proof(spine_caller_path _ _ Closed _ Spine en rows withdrawal_builder_tail Ce Hit eq_refl)as P.
pose proof(caller_spine_lexical _ _ _ _ _ P _ _ (lr0 _ _))as Lex.
set(call:=panLang.Call(Some(None,None))(strlit "build_mpt_indexed")withdrawal_args).
destruct(ordinary_call_exit _ _ _ _ _ Called Logic.I)as(vs & b & ls & sh & v & u & Args & Look & Body & _ & Mid).
assert(Cr:code rows=guest_table)by exact(path_code _ _ Ce _ _ Hit).
assert(Entry:Qz7e.entry_call rows(strlit "build_mpt_indexed")withdrawal_args(function_body guestFn_build_mpt_indexed)ls One).
{ exists vs;split;[exact Args|split;[|exact(returned_discard_has_clock _ _ _ _ Called)]].
unfold lookup_code in Look|-*;rewrite Cr,builder_decl in Look|-*;destruct(_ && _)%bool;congruence. }
pose proof(lrs _ _ _ _ _ _ Lex (l_seql call after_withdrawal_trie rows))as CallSite.
destruct(initialized_header_withdrawal_count input ctxt s0 k en rows call ls D Sites En CallSite ltac:(split;reflexivity) Entry)
as[(si & pl & count & hdr & Si & Obj & Original & Nwd & _ & Front & Room & Digit & Kept) _].
unfold has_word in Num,Nwd;rewrite Num in Nwd;injection Nwd as <-.
exists si,pl,hdr;exact(conj Si(conj Obj(conj Original(conj Front(conj Room(conj Digit(Kept ret fin Whole))))))).
Qed.
End Qz105f.

Module Qz1060.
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
Import Qz1056 Qz1057 Qzb1c Qz104a Qz104f Qz103e Qz1c7 Qz17 Qz22 Qz437 Qz19d Qz7e Qz1d Qz100d Qz191 Qzb19 Qz869 Qz8c Qz2a0 Qz9b4 Qzb1e Qz1a2 Qz384 Qz1a3 Qz3 Qz5 Qz436 Qz162 Qz4b Qzb8f Qzb52 Qz9ed.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import Qz1058 Qz1059 Qz105a Qz1049 Qz865 Qz321 Qzb90 Qz100e Qz2ff Qz101c Qzdb Qz22 Qz437 Qz1.
Import Qz105b Qz105d Qz105e Qzc74 Qz634 Qz5da Qz5db Qz40a Qz7 Qzc77 Qz316 Qzc6c Qz99a Qz2f5 Qz5f9 Qz51 Qz2f4 Qz1048 Qz3e.
Local Definition at_requests(p:prog 64):=match p with DecCall _ _ f _ _=>bool_decide(f=strlit "encode_execution_requests")|_=>false end.
Local Example withdrawals_heap_returns:
forallb(excluded_entry at_requests Qz5da.writer_family)(functions guestAst)=true /\
output_tail_floor_check withdrawal_builder_tail=true.
Proof. vm_compute;split;reflexivity. Qed.

Import Qz105f.
Theorem returned_header_count_and_descriptors input ctxt s0 k en fin ret:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
checked_live_saved_pairs start ->reached Qz1d.entry_call start payload_header_body en ->
evaluate(payload_header_body,en)=(Some(panSem.Return ret),fin) ->
exists rows arr n hdr mark,reached payload_header_body en withdrawal_builder_tail rows /\
FLOOKUP(globals rows)published_withdrawals_key=Some(ValWord arr) /\
has_word rows(strlit "nwd")(n2w n) /\n<=2^32 /\w2n sponge_frontier<=w2n arr /\
w2n arr+16*n<=w2n mark /\w2n mark<=w2n heap_limit /\
(0<n ->descriptor_order start hdr arr) /\sponge_block_table rows hdr /\(exists bs,FLOOKUP(globals fin)(strlit "bs")=Some(ValWord bs) /\w2n bs<=w2n arr) /\allocated_through(w2n mark)(globals fin) /\(indexed_descriptor_values fin arr mark n /\ published_count_at_return start en fin n).
Proof.
intros D start Sites En Run.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M En)as Me.
destruct(returned_tail_sound _ _ _ Qz1057.withdrawals_on_return _ en en fin ret (reached_root _ _) Run)
as(rows & last & Hit & E).
destruct(returning_header_withdrawal_values input ctxt s0 k en rows ret last D Sites En Hit E)
as(after & hdr & mark & arr & n & Rows & Addr & Called & After & Hp & Num & Front & Bound & Room & Values & Order & Table & Cap).
destruct Qz1057.withdrawals_spine as(Closed & Spine).
pose proof(spine_caller_path _ _ Closed _ Spine en rows withdrawal_builder_tail (proj1 Me) Hit eq_refl)as P.
destruct(caller_path_exit_memory _ _ _ _ _ P _ _ E)as(z & Whole & Same);rewrite Run in Whole;injection Whole as <-.
unfold memory_globals in Same;injection Same as Mem G.
destruct(payload_header_binding_entry start en (proj1 M) En)as(h & bindings & rt & To & Act & Eq).
destruct(initialized_header_binding_descriptors input ctxt s0 k h D To)
as(base & si & pl & tx & count & Base & Cap0 & Tab0 & _).
assert(BaseEn:heap_ptr_at en base)by(rewrite Eq;exact Base).
destruct(late_digest_before_withdrawals true en fin rows base ret Me BaseEn Cap0 Run Hit)as(rh & arr1 & R & A1 & RhBase & Rlow & _).
destruct(late_digest_before_withdrawals false en fin rows base ret Me BaseEn Cap0 Run Hit)as(bh & arr2 & B & A2 & _ & Blow & _).
change(FLOOKUP(globals rows)(strlit "wd_rlp_slices")=Some(ValWord arr))in Addr;rewrite Addr in A1,A2;injection A1 as <-;injection A2 as <-.
set(call:=panLang.Call(Some(None,None))(strlit "build_mpt_indexed")withdrawal_args)in *.
assert(FinHeap:allocated_through(w2n mark)(globals fin)).
{ rewrite G;eapply(returning_marked_heap_floor withdrawal_builder_tail rows last (w2n mark) ret (path_code _ _ (proj1 Me) _ _ Hit));[reflexivity|reflexivity|reflexivity|exists mark;exact(conj Hp(conj(N.le_refl _)Cap))|exact E]. }
change(evaluate(Seq call after_withdrawal_trie,rows)=(Some(panSem.Return ret),last))in E.
rewrite(evaluate_eqn(Seq _ _))in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate,Called in E.
assert(Visit:reached withdrawal_builder_tail rows after_withdrawal_trie after)by(eapply reached_child;[apply reached_root|eapply seq_right_run;exact Called]).
destruct withdrawals_heap_returns as(Obs & Flow).
pose proof(observed_output_floor at_requests withdrawal_builder_tail rows after after_withdrawal_trie (w2n mark) Obs
(path_code _ _ (proj1 Me) _ _ Hit) Flow (ex_intro _ mark (conj Hp(conj(N.le_refl _)Cap))) Visit eq_refl)as Floor.
assert(Local:locals after=locals rows)by exact(discard_call_locals _ _ _ _ Called).
assert(Rh:has_word after(strlit "rh")rh)by(unfold has_word;rewrite Local;exact R).
assert(Bh:has_word after(strlit "bh")bh)by(unfold has_word;rewrite Local;exact B).
assert(Bs:exists bs,FLOOKUP(globals fin)(strlit "bs")=Some(ValWord bs) /\w2n bs<=w2n arr).
{ destruct Tab0 as(bs & tab & B0 & _ & _ & Gap & Fit & _).
exists bs;split;[|lia].
rewrite(run_keeps_key _ _ (proj1 block_pointer_after_init)(payload_header_body,en)(proj1 Me) eq_refl _ _ Run).
rewrite Eq;exact B0. }
exists rows,arr,n,hdr,mark;split;[exact Hit|split;[exact Addr|split;[exact Num|split;[exact Bound|split;[exact Front|split;[exact Room|split;[exact Cap|split;[exact Order|split;[exact Table|split;[exact Bs|];split;[exact FinHeap|]]]]]]]]]].
split.
2:{ exact(matched_header_withdrawal_count input ctxt s0 k en fin ret rows after n D Sites En Hit Run Called Num). }
unfold indexed_descriptor_values;rewrite Mem;exact(withdrawal_header_suffix start after last mark arr n rh bh ret M
(declaration_base _ _ _ D) After Floor Front Room Rh Bh Rlow Blow Values E).
Qed.
End Qz1060.

Module Qz1061.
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
Import Qz437 Qzdb Qz1 Qz63 Qz7f Qz46 Qz9e6 Qz436 Qz9e5.
Import Qz9ed Qz9e4 Qz46b Qz99b Qz9e2 Qz46c Qz792 Qza00 Qz384 Qz9a8 Qz431 Qz2ff Qz1a2 Qz194 Qz51.
Local Abbreviation sysbody:=(function_body guestFn_process_unchecked_system_transaction).
Import Qz2a0 Qza01 Qzc98 Qz4be Qzc95.
Local Definition exec_marker(p:prog 64):=match p with Call _ f _=>bool_decide(f=strlit "execute_block")|_=>false end.
Local Example outside_constructor:forallb(excluded_entry exec_marker outside_system)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Definition execution_route_through(ds:list lexical_edge)(from target:prog 64):=forall F(s sys:state 64 F),
code s=guest_table ->reached from s exec_call sys ->
exists t,follows_route ds from s target t /\reached target t exec_call sys.
Lemma execution_route_seq ds a b target:exec_marker(Seq a b)=false ->excludes_site exec_marker outside_system a=true ->
execution_route_through ds b target ->execution_route_through(seq_second::ds)(Seq a b)target.
Proof.
intros Off Ex Next F s sys C R;destruct(reach_first _ _ _ _ R)as[(Eq & _)|(q & t & Edge & Tail)].
{ assert(M:exec_marker exec_call=true)by reflexivity;congruence. }
inversion Edge;subst;[pose proof(excluded_reach _ _ outside_constructor _ _ _ _ C Ex Tail);discriminate|].
destruct(Next F _ sys (child_code _ _ _ _ C Edge) Tail)as(last & Path & Rest).
exists last;split;[eexists; eexists;split;[reflexivity|split;[exact Edge|exact Path]]|exact Rest].
Qed.
Lemma execution_route_bound ds key sh f args q target:outside_system f=true ->
execution_route_through ds q target ->execution_route_through(binding_tail::ds)(DecCall key sh f args q)target.
Proof.
intros Allowed Next F s sys C R;destruct(reach_first _ _ _ _ R)as[(Eq & _)|(cmd & t & Edge & Tail)];[discriminate Eq|].
inversion Edge;subst.
- match goal with E:Qz7e.entry_call _ _ _ _ _ _ |- _=>pose proof(excluded_body _ _ outside_constructor _ _ _ _ _ _ C E Allowed)as No end.
pose proof(excluded_reach _ _ outside_constructor _ _ _ _ (child_code _ _ _ _ C Edge) No Tail);discriminate.
- destruct(Next F _ sys (child_code _ _ _ _ C Edge) Tail)as(last & Path & Rest).
exists last;split;[eexists;eexists;split;[reflexivity|split;[exact Edge|exact Path]]|exact Rest].
Qed.
Lemma execution_route_stop p:execution_route_through [] p p.
Proof. intros F s sys C R;exists s;split;[split;reflexivity|exact R]. Qed.
Theorem execution_crosses_versioned:execution_route_through to_versioned block_hash_allocation vvh_site.
Proof. unfold to_versioned;repeat first[apply execution_route_stop|apply execution_route_seq;[reflexivity|vm_compute;reflexivity|]|apply execution_route_bound;[reflexivity|]]. Qed.
Theorem execution_crosses_validation:execution_route_through vvh_to_header vvh_site validation_site.
Proof. unfold vvh_to_header;repeat first[apply execution_route_stop|apply execution_route_seq;[reflexivity|vm_compute;reflexivity|]|apply execution_route_bound;[reflexivity|]]. Qed.
End Qz1061.

Module Qz1062.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters SourceSemantics.
Import Ast.
Import Qz4b Qz7f Qzdb Qz162 Qz5 Qz3 Qz1 Qz17 Qz2ff Qz1d Qz7e Qz3ad Qz1a2 Qz8c Qz49 Qz5f Qz3a8 Qzbe9 Qz65.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.
Import lemmas.
Import Qzc79 Qzc7a Qzc7c Qz1c7 Qz1c8 Qzc7e Qz4be Qz46c Qz31 Qz31c Qzf Qzc7d Qz2 Qz3a6.
Open Scope N_scope.
Import Qzc7f Qz4da Qz4bf.
Import Qzc80 Qzc82 Qz869 Qz39b Qz40a Qz46 Qz65 Qz4b.
Import Qz29d Qz384 Qz29f.
Import Qz2a0 Qzc83 Qzc84 Qzc85 Qz2c8 Qz511 Qz248.
Import Qzc86 Qzc92 Qzc87 Qz805.
Import Qz1b Qz194 Qz191 Qz321 Qz51 Qz52 Qz4be Qz19b Qz1.
Import Qz195 Qz2a5 Qz7 Qzc95 Qzc96 Qz400 Qzc94 Qza6 Qz2f9 Qz2ff Qz72.
Import extra.
Import Qz2f5 Qz99a Qzc97 Qz1a3 ProtectedGlobal Qz436 Qzc98 Qzc99 Qzc9a Qz9ed Qz60f Qz611 Qz31c Qzca1.
Import Qz1061 Qz2a0.
Theorem execution_versioned_memory {F}(start s sys:state 64 F)(hdr:word 64) lower:
mapped start ->base_addr start=n2w sourceBase ->reached Qz1d.entry_call start block_hash_allocation s ->
reached block_hash_allocation s exec_call sys ->
allocated_through(w2n hdr)(globals s) ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->lower<=clock sys ->
exists t,reached Qz1d.entry_call start vvh_site t /\reached block_hash_allocation s vvh_site t /\reached vvh_site t exec_call sys /\
guest_arenas t /\allocated_through(w2n hdr)(globals t) /\FLOOKUP(locals t)(strlit "si")=FLOOKUP(locals s)(strlit "si") /\
(forall a,w2n sponge_frontier<=w2n a ->w2n a+8<=w2n hdr ->memory t a=memory s a) .
Proof.
intros M Base At Sys (floor & Ptr & Low & Cap) Prior Saved Cut.
pose proof(path_mapped _ _ _ _ M At)as Ms.
destruct(execution_crosses_versioned F s sys (proj1 Ms) Sys)as(t & Path & End).
assert(To:reached block_hash_allocation s vvh_site t).
{ destruct Path as(q1 & t1 & _ & E1 & q2 & t2 & _ & E2 & q3 & t3 & _ & E3 & q4 & t4 & _ & E4 & q5 & t5 & _ & E5 & Eq & Final);subst.
eapply reached_child;[eapply reached_child;[eapply reached_child;[eapply reached_child;[eapply reached_child;[apply reached_root|exact E1]|exact E2]|exact E3]|exact E4]|exact E5]. }
destruct(header_buffer_arenas start s lower M Base Prior Saved At ltac:(pose proof(path_clock_bound _ _ _ _ Sys);lia))as(hp & fp & sp & P & O).
rewrite(proj1 P)in Ptr;injection Ptr as <-.
pose proof(header_buffer_scratch_layout start s M Base At)as Scratch.
destruct allocated_hash_route as(U & Slot & Check & Pure).
pose proof(lexical_slot _ _ _ _ (strlit "si") s t U eq_refl (proj1 Ms) Path)as Si.
destruct Path as(q & b & [= <-] & Al & q2 & u & [= <-] & Ha & Steps).
destruct(installed_binding_edge [seq_second;binding_tail;seq_second;seq_second] versioned_binding_mark _ _ _ _ _ vvh_site s b U (proj1 Ms) Al)
as(pc & ls & rt & ret & mid & (vs & Args & L & _) & Run & ->).
cbn [extra.OPT_MMAP eval] in Args;injection Args as <-;rewrite(proj1 Ms) in L.
destruct(alloc_array_call _ _ _ _ (dec_clock s) mid hp fp sp ret (proj1 Ms) P O L Run) as(-> & Fit & Pm & Om & Mem).
lazymatch type of Ha with child_run _ ?en _ _=>set(b:=en) in * end.
assert(Hash:evaluate(discard "header_hash"[loc "hdr";loc "bh"],b)=(None,u)) by(inversion Ha;subst;assumption).
assert(Mb:mapped b) by(exact(mapped_preserved _ (set_locals ls(dec_clock s)) _ _ Run Ms)).
assert(Sc:keccak_scratch_layout b sponge_state_address sponge_pad_address sponge_frontier).
{ destruct Scratch as(S & Pa & Rest);split;[|split;[|exact Rest]];change(globals b) with(globals mid);
[rewrite(Qz2a5.preserves_key_sound (strlit "keccak_st") 2 (strlit "alloc") ltac:(vm_compute;reflexivity) _ _ _ _ L (set_locals ls(dec_clock s)) mid _ (proj1 Ms) Run);exact S |rewrite(Qz2a5.preserves_key_sound (strlit "keccak_pad") 2 (strlit "alloc") ltac:(vm_compute;reflexivity) _ _ _ _ L (set_locals ls(dec_clock s)) mid _ (proj1 Ms) Run);exact Pa]. }
assert(Bh:has_word b(strlit "bh")hp) by(unfold b,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
set(next:=heap_next hp(n2w 32)) in *;change(w2n hp+32<=w2n next) in Fit.
destruct(hash_header_call_frame b u (loc "hdr")(loc "bh")next fp sp sponge_state_address sponge_pad_address sponge_frontier hp Mb Pm Om Sc Bh ltac:(pose proof(w2n_lt next);lia) Hash) as(Pu & Su & W).
assert(Tail:unique_route [binding_tail;seq_second;seq_second] versioned_binding_mark compare_header_hash vvh_site) by(exact(proj2(proj2 U))).
pose proof(mapped_preserved _ _ _ _ Hash Mb) as Mu.
destruct(before_mark_state _ _ _ _ _ (lexical_prefix _ _ _ _ _ _ _ Tail Check (proj1 Mu) Steps)) as(end_ & Prefix & Mg).
assert(Same:memory_globals t=memory_globals u) by(rewrite <-Mg;exact(read_only_sound _ version_read_sound _ Pure u end_ _ (proj1 Mu) Prefix)).
pose proof(f_equal fst Same) as Mt;pose proof(f_equal snd Same) as Gt;change(memory t=memory u) in Mt;change(globals t=globals u) in Gt.
assert(Keep:forall a,w2n sponge_frontier<=w2n a ->w2n a+8<=w2n hdr ->memory t a=memory s a)by(intros a A B;rewrite Mt,W by lia;change(memory mid a=memory s a);rewrite Mem;reflexivity).
exists t;split;[exact(reached_trans _ _ _ _ _ _ At To)|split;[exact To|split;[exact End|split]]].
- exists next,fp,sp;split;[unfold arena_pointers;rewrite Gt;exact Pu|exact Om].
- split.
+ exists next;rewrite Gt;split;[exact(proj1 Pu)|split;[lia|exact(proj1(proj2 Om))]].
+ exact(conj Si Keep).
Qed.
End Qz1062.

Module Qz1063.
Import Qz436 Qz4bf.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters SourceSemantics.
Import Ast.
Import Qz4b Qz7f Qzdb Qz162 Qz5 Qz3 Qz1 Qz17 Qz2ff Qz1d Qz7e Qz3ad Qz1a2 Qz8c Qz49 Qz5f Qz3a8 Qzbe9 Qz65.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.
Import lemmas.
Import Qzc79 Qzc7a Qzc7c Qz1c7 Qz1c8 Qzc7e Qz4be Qz46c Qz31 Qz31c Qzf Qzc7d Qz2 Qz3a6.
Open Scope N_scope.
Import Qzc7f Qz4da Qz4bf.
Import Qzc80 Qzc82 Qz869 Qz39b Qz40a Qz46 Qz65 Qz4b.
Import Qz29d Qz384 Qz29f.
Import Qz2a0 Qzc83 Qzc84 Qzc85 Qz2c8 Qz511 Qz248.
Import Qzc86 Qzc92 Qzc87 Qz805.
Import Qz1b Qz194 Qz191 Qz321 Qz51 Qz52 Qz4be Qz19b Qz1.
Import Qz195 Qz2a5 Qz7 Qzc95 Qzc96 Qz400 Qzc94 Qza6 Qz2f9 Qz2ff Qz72.
Import extra.
Import Qz2f5 Qz99a Qzc97 Qz1a3 ProtectedGlobal Qzc9a Qz9ed.
Import Qz1061 Qzc98 Qz431 Qz1062 Qz2a0 Qza00.
Theorem execution_validation_memory {F}(start b sys:state 64 F)(hdr:word 64):
mapped start ->reached Qz1d.entry_call start vvh_site b ->reached vvh_site b exec_call sys ->
guest_arenas b ->allocated_through(w2n hdr)(globals b) ->
exists s,reached Qz1d.entry_call start validation_site s /\reached vvh_site b validation_site s /\reached validation_site s exec_call sys /\
guest_arenas s /\allocated_through(w2n hdr)(globals s) /\FLOOKUP(locals s)(strlit "si")=FLOOKUP(locals b)(strlit "si") /\
(forall a,w2n sponge_frontier<=w2n a ->w2n a+8<=w2n hdr ->memory s a=memory b a) .
Proof.
intros M V Sys (hp & fp & sp & Ptr & Order) (floor & Hp & Low & High);rewrite(proj1 Ptr)in Hp;injection Hp as <-.
pose proof(path_mapped _ _ _ _ M V)as Mb.
destruct(execution_crosses_validation F b sys (proj1 Mb) Sys)as(s & Steps & End).
assert(To:reached vvh_site b validation_site s).
{ destruct Steps as(q1 & t1 & _ & E1 & q2 & t2 & _ & E2 & q3 & t3 & _ & E3 & q4 & t4 & _ & E4 & Eq & Final);subst.
eapply reached_child;[eapply reached_child;[eapply reached_child;[eapply reached_child;[apply reached_root|exact E1]|exact E2]|exact E3]|exact E4]. }
destruct count_validation_path as(_ & U & Slot & Spine & Pure).
pose proof(lexical_slot _ _ _ _ (strlit "si") b s U eq_refl (proj1 Mb) Steps)as Si.
destruct Steps as(q & c & [= <-] & Bound & Rest).
destruct(installed_binding_edge [seq_second;seq_second;seq_second] (before_call "validate_header") _ _ _ _ _ validation_site b c U (proj1 Mb) Bound) as(pc & ls & rt & rv & mid & (vs & Args & Look & _) & Run & ->).
assert(Fn:FLOOKUP guest_table(strlit "is_valid_versioned_hashes")=Some([(strlit "si",One)],(function_body guestFn_is_valid_versioned_hashes,One))) by(vm_compute;reflexivity).
pose proof(mapped_body b _ _ _ _ _ _ _ _ (proj1 Mb) Fn Look) as ->.
lazymatch type of Run with evaluate(_,?en)=_=>set(entry:=en)in * end.
assert(Init:prior_heap entry entry hp fp sp)by(split;[exact Mb|exists hp;split;[exact Ptr|split;[exact Order|split;[lia|intros;reflexivity]]]]).
destruct(versioned_prefix entry entry mid hp fp sp _ Init Run Logic.I)as(_ & fin & Pf & Ofn & Gr & Cells).
lazymatch type of Rest with follows_route _ _ ?cont _ _=>set(c:=cont) in * end.
assert(Mc:mapped c) by(exact(mapped_preserved _ (set_locals ls(dec_clock b)) _ _ Run Mb)).
assert(Tail:unique_route [seq_second;seq_second;seq_second] (before_call "validate_header") vvh_cont validation_site) by(exact(proj2 U)).
destruct(before_mark_state _ _ _ _ _ (lexical_prefix _ _ _ _ _ _ _ Tail Spine (proj1 Mc) Rest)) as(last & Prefix & Mg).
assert(Same:memory_globals s=memory_globals mid) by(rewrite <-Mg;exact(read_only_sound no_reads no_reads_sound _ Pure c last _ (proj1 Mc) Prefix)).
pose proof(f_equal fst Same)as Mem;pose proof(f_equal snd Same)as Gl;change(memory s=memory mid)in Mem;change(globals s=globals mid)in Gl.
exists s;split;[exact(reached_trans _ _ _ _ _ _ V To)|split;[exact To|split;[exact End|split]]].
- exists fin,fp,sp;split;[unfold arena_pointers;rewrite Gl;exact Pf|exact Ofn].
- split;[exists fin;rewrite Gl;split;[exact(proj1 Pf)|split;[lia|exact(proj1(proj2 Ofn))]]|].
split;[exact Si|intros;rewrite Mem;apply Cells;lia].
Qed.
Import Qz865 Qz869 Qz437 Qz1049.

Import Qz60f.
Theorem execution_constructor_to_validation_cut {F}(start resumed before:state 64 F)(floor:word 64) lower:
mapped start ->base_addr start=n2w sourceBase ->unpaired_releases_from Qz1d.entry_call start lower ->
saved_pair_words Qz1d.entry_call start lower ->lower<=clock before ->
reached Qz1d.entry_call start constructor_tail resumed ->reached constructor_tail resumed exec_call before ->
allocated_through(w2n floor)(globals resumed) ->
exists v,reached Qz1d.entry_call start validation_site v /\reached constructor_tail resumed validation_site v /\reached validation_site v exec_call before /\
guest_arenas v /\allocated_through(w2n floor)(globals v) /\
(forall a,w2n sponge_frontier<=w2n a ->w2n a+8<=w2n floor ->memory v a=memory resumed a).
Proof.
intros M Base Pr Sv Cut At Path Heap.
change(reached(Seq Skip block_hash_allocation)resumed exec_call before)in Path.
destruct(reach_first _ _ _ _ Path)as[(Bad & _)|(q & t & Edge & Tail)];[discriminate Bad|].
inversion Edge;subst.
- destruct(reach_first _ _ _ _ Tail)as[(Bad & _)|(? & ? & Impossible & _)];[discriminate Bad|inversion Impossible].
- match goal with E:evaluate(Skip,_)=(None,_) |- _=>rewrite evaluate_eqn in E;injection E as <- end.
assert(S:reached Qz1d.entry_call start block_hash_allocation resumed)by(eapply reached_child;[exact At|exact Edge]).
destruct(execution_versioned_memory start resumed before floor lower M Base S Tail Heap Pr Sv Cut)
as(b & V & ToB & Next & A & H & _ & W).
destruct(execution_validation_memory start b before floor M V Next A H)
as(v & Valid & ToV & Path' & Av & Hv & _ & W').
assert(From:reached constructor_tail resumed block_hash_allocation resumed)by(eapply reached_child;[apply reached_root|exact Edge]).
exists v;split;[exact Valid|];split;[exact(reached_trans _ _ _ _ _ _ From (reached_trans _ _ _ _ _ _ ToB ToV))|split;[exact Path'|split;[exact Av|split;[exact Hv|]]]].
intros a L U;rewrite W',W by assumption;reflexivity.
Qed.

Theorem execution_constructor_to_validation {F}(start resumed before:state 64 F)(floor:word 64):
mapped start ->base_addr start=n2w sourceBase ->checked_live_saved_pairs start ->
reached Qz1d.entry_call start constructor_tail resumed ->reached constructor_tail resumed exec_call before ->
allocated_through(w2n floor)(globals resumed) ->
exists v,reached Qz1d.entry_call start validation_site v /\reached constructor_tail resumed validation_site v /\reached validation_site v exec_call before /\
guest_arenas v /\allocated_through(w2n floor)(globals v) /\
(forall a,w2n sponge_frontier<=w2n a ->w2n a+8<=w2n floor ->memory v a=memory resumed a).
Proof.
intros M Base Sites At Path Heap.
destruct(checked_pair_order start M Base(live_saved_pairs_sound _ (proj1 M) Sites))as[Prior Saved].
exact(execution_constructor_to_validation_cut start resumed before floor 0 M Base Prior Saved (N.le_0_l _) At Path Heap).
Qed.
End Qz1063.

Module Qz1064.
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
Import Qz9ed Qz9e4 Qz46b Qz99b Qz9e2 Qz46c Qz792 Qz384 Qz9a8 Qz431 Qz2ff Qz1a2 Qz194 Qz51.
Import Qza01 Qza09 Qza0a Qza0b Qza02.
Import Qzb18 Qzb19.
Import Qzb35 Qzb1a.
Import Qzb36 Qzb37 Qzb51 Qzb93 Qzbd0 Qzb52 Qzb90 Qzb8f Qz7fa Qza14 Qz436.
Import Qzbd1 Qzbd4.
Import Qz31c Qzc6d Qzc76 Qzc77.
Import Qz5f Qzc78 Qzca2 Qzca3 Qzc98.
Import Qzca4 Qzcaa Qzca8 Qzcab Qz8c.
Import Qz1061 Qz1063 Qz2a0 Qza00 Qzccd Qzc6c Qz5ea.
Theorem execution_validated_memory_above_workspace input ctxt s0 k v before floor low:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1d.entry_call start validation_site v ->reached validation_site v exec_call before ->
guest_arenas v ->allocated_through(w2n(floor:word 64))(globals v) ->
(exists ws,FLOOKUP(globals v)workspace_key=Some(ValWord ws) /\w2n ws+640<=low) ->
exists env,reached Qz1d.entry_call start environment_setup env /\reached environment_setup env exec_call before /\
allocated_through(w2n floor)(globals env) /\
forall a,low<=w2n a ->w2n sponge_frontier<=w2n a ->w2n a+8<=w2n floor ->memory env a=memory v a.
Proof.
intros D start Visit Next (hp & fp & sp & P & O) (top & Hp & Low & High) (ws & W & Region).
rewrite(proj1 P)in Hp;injection Hp as <-.

assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M Visit)as Ms.
pose proof(header_validation_scratch_layout start v M(declaration_base _ _ _ D) Visit)as Sc.
change(reached(Seq validation_call environment_setup)v exec_call before)in Next.
destruct(reach_first _ _ _ _ Next)as[(Bad & _)|(q & u & Edge & Rest)];[discriminate Bad|].
inversion Edge;subst.
- pose proof(excluded_reach _ _ Qz1061.outside_constructor validation_call _ _ before (proj1 Ms) eq_refl Rest)as Bad;discriminate Bad.
- match goal with E:evaluate(validation_call,v)=(None,_) |- _=>pose proof E as Normal;destruct(ordinary_call_exit _ _ _ _ _ E Logic.I)as(vs & pc & ls & rt & rv & mid & Args & Look & Body & _ & ->)end.
assert(Fn:FLOOKUP guest_table(strlit "validate_header")=Some([(strlit "parent",One);(strlit "h",One)],(header_body,One)))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ (proj1 Ms) Fn Look)as ->.
set(en:=set_locals ls(dec_clock v))in *.
assert(At:reached Qz1d.entry_call start header_body en).
{ eapply reached_child;[eapply reached_child;[exact Visit|apply seq_left_run]|].
apply called_run with(rt:=rt);exists vs;split;[exact Args|split;[exact Look|exact(returned_discard_has_clock _ _ _ _ Normal)]]. }
destruct(returning_validation_words en mid floor ws hp fp sp rv Ms P O Low Sc (validator_division_frame start en ws M At W) Body)as(H & Keep).
eexists;split;[eapply reached_child;[exact Visit|exact Edge]|split;[exact Rest|split;[exact H|]]].
intros a A S U;apply Keep;lia.
Qed.

Theorem execution_validated_memory input ctxt s0 k v before floor low:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1d.entry_call start validation_site v ->reached validation_site v exec_call before ->
guest_arenas v ->allocated_through(w2n(floor:word 64))(globals v) ->
(exists bs,FLOOKUP(globals v)(strlit "bs")=Some(ValWord bs) /\w2n bs<=low) ->
exists env,reached Qz1d.entry_call start environment_setup env /\reached environment_setup env exec_call before /\
allocated_through(w2n floor)(globals env) /\
forall a,low<=w2n a ->w2n sponge_frontier<=w2n a ->w2n a+8<=w2n floor ->memory env a=memory v a.
Proof.
intros D start Visit Next Arenas Floor (bs & B & Low).
destruct(initialized_validator_after_digits input ctxt s0 k v D Visit)as(bb & ws & Bs & W & Room).
rewrite B in Bs;injection Bs as <-.
eapply(execution_validated_memory_above_workspace input ctxt s0 k v before floor low D Visit Next Arenas Floor).
exists ws;split;[exact W|lia].
Qed.
End Qz1064.

Module Qz1065.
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
Import Qzc78 Qzca2 Qzca3 Qzc98.
Import Qzca4 Qzcaa Qzca8 Qzcab Qz8c.
Import Qzcce Qzccf Qzc83 Qz248 Qz2c8 Qz511 Qz516 Qzc6c Qz5f Qz2f5.
Import Qz356 Qz94 Qz357.
Import Qz1061 Qz99a Qza01 Qzc86 Qz2a0 Qzc9a Qz1063 Qz865 Qz869 Qz5ea.
Local Example outside_execute_call:forallb(excluded_entry Qz1061.exec_marker after_init_name)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.

Lemma execute_suffix_caller {F}(s t:state 64 F):
code s=guest_table ->reached execute_suffix s exec_call t ->s=t.
Proof.
intros C At;destruct(reach_first _ _ _ _ At)as[(Bad & _)|(q & u & Edge & Tail)];[discriminate Bad|].
inversion Edge;subst.
- destruct(reach_first _ _ _ _ Tail)as[(_ & Eq)|(child & child_state & E & Rest)];[congruence|].
inversion E;subst.
match goal with A:Qz7e.entry_call _ _ _ _ _ _ |- _=>
pose proof(excluded_body _ _ outside_execute_call _ _ _ _ _ _ C A eq_refl)as No end.
pose proof(excluded_reach _ _ outside_execute_call _ _ _ _ (child_code _ _ _ _ C E) No Rest)as Bad;discriminate Bad.
- pose proof(excluded_reach _ _ outside_execute_call exec_tail u exec_call t (child_code _ _ _ _ C Edge) eq_refl Tail)as Bad;discriminate Bad.
Qed.
Local Lemma execution_environment_route:execution_route_through to_execute environment_setup execute_suffix.
Proof. unfold to_execute;repeat first[apply execution_route_stop|apply execution_route_seq;[reflexivity|vm_compute;reflexivity|]]. Qed.

Import Qz60f.
Theorem execution_environment_preserves_cut {F}(start s before:state 64 F)(floor:word 64) lower:
mapped start ->base_addr start=n2w sourceBase ->unpaired_releases_from Qz1d.entry_call start lower ->
saved_pair_words Qz1d.entry_call start lower ->lower<=clock before ->
reached Qz1d.entry_call start environment_setup s ->reached environment_setup s exec_call before ->
allocated_through(w2n floor)(globals s) ->
allocated_through(w2n floor)(globals before) /\
forall a,w2n a+8<=w2n floor ->memory before a=memory s a.
Proof.
intros M Base Prior Saved Cut Site Next (ptr & Ptr & Low & High).
pose proof(path_clock_bound _ _ _ _ Next)as Time.
pose proof(path_mapped _ _ _ _ M Site)as Ms.
destruct(environment_arenas start s lower M Base Prior Saved Site ltac:(lia))as(hp & fp & sp & P & O).
rewrite(proj1 P)in Ptr;injection Ptr as <-.
destruct(execution_environment_route _ s before (proj1 Ms) Next)as(t & Path & Rest).
pose proof(route_reaches _ _ _ _ _ Path)as At.
pose proof(execute_suffix_caller t before (path_code _ _ (proj1 Ms) _ _ At) Rest)as ->.
destruct execute_from_setup as(_ & U & Ch & _).
destruct(before_mark_state _ _ _ _ _ (lexical_prefix _ _ _ _ _ _ _ U Ch (proj1 Ms) Path))as(last & Run & Mg).
split.
- rewrite <-(f_equal snd Mg:globals last=globals before);refine(credit_check_sound _ (unrelated_heap_floor _) _ (helper_heap_floor _) (before_mark(before_call "execute_block")environment_setup) _ s last None Ms _ Run Logic.I);[vm_compute;reflexivity|exists hp;exact(conj (proj1 P)(conj Low High))].
- intros a Bound;rewrite <-(f_equal fst Mg:memory last=memory before);apply(before_execute_words s last hp fp sp Ms P O Run);lia.
Qed.

Theorem execution_environment_preserves {F}(start s before:state 64 F)(floor:word 64):
mapped start ->base_addr start=n2w sourceBase ->checked_live_saved_pairs start ->
reached Qz1d.entry_call start environment_setup s ->reached environment_setup s exec_call before ->
allocated_through(w2n floor)(globals s) ->
allocated_through(w2n floor)(globals before) /\
forall a,w2n a+8<=w2n floor ->memory before a=memory s a.
Proof.
intros M Base Sites Site Next H.
destruct(checked_pair_order start M Base(live_saved_pairs_sound _ (proj1 M) Sites))as[Prior Saved].
exact(execution_environment_preserves_cut start s before floor 0 M Base Prior Saved (N.le_0_l _) Site Next H).
Qed.
End Qz1065.

Module Qz1066.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Ast.
Import SourceSemantics.
Import Qz2a0 Qz1063 Qz1064 Qz1065 Qz17 Qz1d Qz7e Qz869 Qz9e4 Qza00 Qz436 Qz40a Qz22 Qz437 Qz1a3 Qzd2f Qzd43 Qz5eb Qz5 Qz3 Qzc6c.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Theorem execution_payload_word_to_caller input ctxt s0 k resumed before (floor slot:word 64):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
checked_live_saved_pairs start ->reached Qz1d.entry_call start constructor_tail resumed ->
reached constructor_tail resumed exec_call before ->digit_workspace_before start slot ->
w2n sponge_frontier<=w2n slot ->w2n slot+8<=w2n floor ->allocated_through(w2n floor)(globals resumed) ->
memory before slot=memory resumed slot.
Proof.
intros D start Sites At Path Digit Front Fit Heap.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
pose proof(declaration_base _ _ _ D)as Base.
destruct(execution_constructor_to_validation start resumed before floor M Base Sites At Path Heap)
as(v & Root & _ & Next & Arenas & Floor & Earlier).
destruct(reached_validator_workspace start v validation_site M Base (declared_workspace_zero _ _ D) eq_refl Root)as(ws & HpW & W).
destruct(execution_validated_memory_above_workspace input ctxt s0 k v before floor (w2n slot) D Root Next Arenas Floor (ex_intro _ ws (conj W (Digit ws HpW))))
as(env & E & Rest & Ae & Words).
destruct(execution_environment_preserves start env before floor M Base Sites E Rest Ae)as(_ & End).
rewrite(End slot Fit),(Words slot (N.le_refl _) Front Fit);apply Earlier;assumption.
Qed.
End Qz1066.

Module Qz1067.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzc6c Qzc6a Qza22 Qzc6d Qz99b Qz99a Qz99c Qz1a3 Qz7e Qz19d Qz31f Qz2f4 Qz46b Qz1d Qz9e4 Qz3e Qz52 Qz51 Qz3 Qz5 Qz1 Qz29f Qz431 Qz30c Qzdb Qz194 Qz9e5.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Qz4be Qzd40.
Import SourceSemantics.
Import Qzc69 Qz9e6 Qz9ed Qz436 Qz162 Qz4b Qzb8f Qzb52 Qzb90 Qzc6b Qz22 Qzbd0.
Import Qz1048 Qzd31 Qzd2e Qz46 Qzd33.
Import Qzd2f Qz891.
Lemma header_input_before_payload input ctxt s0 k h si pl:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1d.entry_call start header_binding h ->has_word h(strlit "si")si ->memory h si=Word pl ->
w2n sponge_frontier<=w2n si /\ w2n si+96<=w2n pl /\digit_workspace_before start si /\
(forall x,FLOOKUP(globals(startup_mpt_state start))(strlit "mpt_key_scratch")=Some(ValWord x) ->w2n x+16<=w2n si).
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
as(si' & p' & fin' & bs & Digit & S & P & O & Bot & W & Top & (hp & Hp & Floor & Limit) & (rows & cnt & R & N & _ & Small) & _).
unfold has_word in S,P;rewrite Si0 in S;injection S as <-;rewrite Obj0 in O;injection O as <-.
split;[lia|split;[exact W|split;[exact Digit|]]].
intros x X;unfold start in X;rewrite Key in X;injection X as <-;lia.
Qed.
Import Qzd3f Qz384 Qz40a Qz17 Qz2ff Qz437 Qz1a2 Qz1048 Qz1049 Qz100e Qzc77 Qz869 Qz865 Qz60f Qz8c Qz1.
Import extra.
Theorem returning_header_input_object input ctxt s0 k en fin ret si0 pl0:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
checked_live_saved_pairs start ->reached Qz1d.entry_call start payload_header_body en ->
has_word en(strlit "si")si0 ->memory en si0=Word pl0 ->evaluate(payload_header_body,en)=(Some(panSem.Return ret),fin) ->
exists (hdr:word 64),digit_workspace_before start si0 /\w2n sponge_frontier<=w2n si0 /\w2n si0+16<=w2n hdr /\
allocated_through(w2n hdr)(globals fin) /\memory fin si0=Word pl0.
Proof.
intros D start Sites At Input Payload Run.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M At)as Me.
destruct(payload_header_binding_entry start en (proj1 M) At)as(h & bindings & rt & To & Act & Eq).
destruct(initialized_header_binding_descriptors input ctxt s0 k h D To)
as(hdr & si & pl & arr & n & Ptr & Cap & Table & Si & Obj & Low & Room & Arr & Count & Bound & Ord & Size & Values).
assert(Fn:FLOOKUP guest_table(strlit "payload_header")=Some([(strlit "si",One)],(payload_header_body,One)))by(vm_compute;reflexivity).
assert(A:extra.OPT_MMAP(eval h)[Var Local(strlit "si")]=Some[ValWord si])by(cbn[extra.OPT_MMAP eval];rewrite Si;reflexivity).
destruct(entry_locals h _ _ _ _ _ _ _ _ [ValWord si] (path_code _ _ (proj1 M) _ _ To) Fn Act A)as(_ & B);subst en;subst bindings.
change(Some(ValWord si)=Some(ValWord si0))in Input;injection Input as <-.
change(memory h si=Word pl0)in Payload;rewrite Obj in Payload;injection Payload as <-.
destruct(header_input_before_payload input ctxt s0 k h si pl D To Si Obj)as(Front & Gap & Digit & Keys).
destruct(checked_pair_order start M (declaration_base _ _ _ D)(live_saved_pairs_sound _ (proj1 M) Sites))as[Prior Saved].
exists hdr;split;[exact Digit|split;[exact Front|split;[lia|split]]].
- eapply returning_payload_header_floor;[exact(proj1 Me)|exists hdr;exact(conj Ptr(conj(N.le_refl _)Cap))|exact Run].
- destruct(memory h(si+n2w 8)%w)as[other]eqn:Other.
exact(proj1(returning_header_pair input ctxt s0 k _ fin hdr si pl arr n ret 0 si pl other D At Ptr Cap Table eq_refl Obj Low Room Arr Count Bound Ord Size Values (conj Obj Other) Front ltac:(lia) (or_intror Keys) Prior Saved Run (N.le_0_l _))).
Qed.
Import Qz1059 Qzb1c Qz104b Qz1056.
Theorem returned_count_before_array input ctxt s0 k en fin ret rows si0 pl0 arr0:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1d.entry_call start payload_header_body en ->has_word en(strlit "si")si0 ->memory en si0=Word pl0 ->
evaluate(payload_header_body,en)=(Some(panSem.Return ret),fin) ->reached payload_header_body en withdrawal_builder_tail rows ->
FLOOKUP(globals rows)published_withdrawals_key=Some(ValWord arr0) ->
w2n(pl0+n2w 56)%w+8<=w2n arr0.
Proof.
intros D start At Input Payload Run Hit Array.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M At)as Me.
destruct(payload_header_binding_entry start en (proj1 M) At)as(h & bindings & rt & To & Act & Eq).
destruct(initialized_header_binding_descriptors input ctxt s0 k h D To)
as(hdr & si & pl & tx & n & Ptr & Cap & Table & Si & Obj & Low & Room & _).
destruct(initialized_header_withdrawal_pair input ctxt s0 k h hdr si pl D To Ptr Si Obj)as(wr & count & _ & _ & _ & Fit & _).
assert(Fn:FLOOKUP guest_table(strlit "payload_header")=Some([(strlit "si",One)],(payload_header_body,One)))by(vm_compute;reflexivity).
assert(A:OPT_MMAP(eval h)[Var Local(strlit "si")]=Some[ValWord si])by(cbn[OPT_MMAP eval];rewrite Si;reflexivity).
destruct(entry_locals h _ _ _ _ _ _ _ _ _ (path_code _ _ (proj1 M) _ _ To) Fn Act A)as(_ & B);subst en;subst bindings.
change(Some(ValWord si)=Some(ValWord si0))in Input;injection Input as <-.
change(memory h si=Word pl0)in Payload;rewrite Obj in Payload;injection Payload as <-.
destruct(header_withdrawal_array_apart _ fin rows hdr ret Me Ptr Cap Run Hit)as(dst & a & _ & Published & Before & Apart & _).
change(FLOOKUP(globals rows)(strlit "wd_rlp_slices")=Some(ValWord arr0))in Array;rewrite Array in Published;injection Published as <-.
rewrite frame_slot_offset in Fit by(pose proof(w2n_lt hdr);lia).
rewrite frame_slot_offset by(pose proof(w2n_lt hdr);lia);lia.
Qed.
End Qz1067.

Module Qz1068.
Import Base Classical.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz7e Qz99b Qzd40 Qz46b Qz9e4 Qz5 Qz1d Qz2a0 Qz2f4 Qz1056 Qzc84 Qz2ff Qz1a2 Qza01 Qz384 Qz19d Qza00 Qz431.
Import extra.
Import Qz1057 Qz100e.
Theorem reached_returned_header_input {F}(start caller:state 64 F):
code start=guest_table ->reached Qz1d.entry_call start exec_call caller ->
exists h en ret fin,reached Qz1d.entry_call start header_binding h /\
reached Qz1d.entry_call start payload_header_body en /\
evaluate(payload_header_body,en)=(Some(panSem.Return ret),fin) /\
reached Qz1d.entry_call start constructor_tail(set_var(strlit "hdr")ret(set_locals(locals h)fin)) /\
reached constructor_tail(set_var(strlit "hdr")ret(set_locals(locals h)fin))exec_call caller /\ FLOOKUP(locals en)(strlit "si")=FLOOKUP(locals h)(strlit "si").
Proof.
intros C At. destruct Qz1057.header_before_execute as(Unique & Closed & Good & Bad & Outside & Safe).
destruct(reached_cut _ _ _ Closed _ _ _ _ C Good Bad At)as(q & h & Mark & H & Path).
pose proof(reached_selected header_bind_mark _ _ _ _ C H Mark)as Member.
rewrite Unique in Member;destruct Member as[<-|[]].
pose proof(path_code _ _ C _ _ H)as Ch.
change(reached(DecCall(strlit "hdr")One(strlit "payload_header")[Var Local(strlit "si")]constructor_tail)h exec_call caller)in Path.
destruct(reach_first _ _ _ _ Path)as[(BadEq & _)|(q & b & Edge & Tail)];[discriminate BadEq|].
assert(Fn:FLOOKUP guest_table(strlit "payload_header")=Some([(strlit "si",One)],(payload_header_body,One)))by(vm_compute;reflexivity).
inversion Edge;subst.
- match goal with E:Qz7e.entry_call _ _ _ _ _ _ |- _=>destruct E as(vs & Args & L & _);pose proof(mapped_body _ _ _ _ _ _ _ _ _ Ch Fn L)as -> end.
pose proof(excluded_reach _ _ Outside payload_header_body (set_locals ls(dec_clock h)) exec_call caller Ch Safe Tail)as No;discriminate No.
- match goal with E:Qz7e.entry_call _ _ _ _ _ _ |- _=>pose proof E as Origin;destruct E as(vs & Args & L & _);pose proof(mapped_body _ _ _ _ _ _ _ _ _ Ch Fn L)as -> end.
do 4 eexists;split;[exact H|split;[eapply reached_child;[exact H|eapply bound_run;exact Origin]|split;[eassumption|split;[eapply reached_child;[exact H|exact Edge]|split;[exact Tail|]]]]].
cbn[OPT_MMAP eval]in Args;destruct(FLOOKUP(locals h)(strlit "si"))as[value|]eqn:Si;[injection Args as <-|discriminate].
assert(A:OPT_MMAP(eval h)[Var Local(strlit "si")]=Some[value])by(cbn[OPT_MMAP eval];rewrite Si;reflexivity).
destruct(entry_locals h _ _ _ _ _ _ _ _ _ Ch Fn Origin A)as(_ & ->);reflexivity.
Qed.
Import Qz195 Qz1 Qz1c7.
Lemma execute_input_local {F}(s block:state 64 F) si:
code s=guest_table ->child_run exec_call s block_body block ->has_word s(strlit "si")si ->has_word block(strlit "si")si.
Proof.
intros C Edge Si;inversion Edge;subst.
match goal with E:Qz7e.entry_call _ _ _ _ _ _ |- _=>pose proof E as Origin;destruct E as(vs & Args & Look & Tick)end.
change(OPT_MMAP(eval s)[loc "si";loc "hdr"]=Some vs)in Args.
cbn[OPT_MMAP eval loc]in Args;rewrite Si in Args.
destruct(FLOOKUP(locals s)(strlit "hdr"))as[hdr|]eqn:H;[injection Args as <-|discriminate].
assert(Fn:FLOOKUP guest_table(strlit "execute_block")=Some([(strlit "si",One);(strlit "hdr",One)],(block_body,One)))by(vm_compute;reflexivity).
assert(A:OPT_MMAP(eval s)[loc "si";loc "hdr"]=Some[ValWord si;hdr])by(cbn[OPT_MMAP eval loc];rewrite Si,H;reflexivity).
destruct(entry_locals _ _ _ _ _ _ _ _ _ _ C Fn Origin A)as(_ & ->);reflexivity.
Qed.
End Qz1068.

Module Qz1069.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzc86 Qz1061 Qz4bf Qz431 Qz100e Qz1065 Qza01 Qz7e Qz19d Qz2f4 Qz9e4 Qz2a0 Qz93e Qz3e Qz31f Qza00 Qz1a2 Qz5 Qz3 Qz1c7 Qz1a3.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Local Definition input_to_execution(p:prog 64):=forall F(s caller:state 64 F),
code s=guest_table ->reached p s exec_call caller ->
FLOOKUP(locals caller)(strlit "si")=FLOOKUP(locals s)(strlit "si").
Local Lemma input_seq p q:excludes_site Qz1061.exec_marker outside_system p=true ->
keeps_local(strlit "si")p=true ->input_to_execution q ->input_to_execution(Seq p q).
Proof.
intros Ex Frame Next F s caller C R.
destruct(reach_first _ _ _ _ R)as[(Bad & _)|(a & u & E & Tail)];[discriminate Bad|].
inversion E;subst.
- pose proof(excluded_reach _ _ Qz1061.outside_constructor _ _ _ _ C Ex Tail)as Bad;discriminate Bad.
- match goal with W:evaluate(p,s)=(None,_) |- _=>rewrite(Next F _ caller (child_code _ _ _ _ C E) Tail);exact(keeps_local_sound _ (p,s) Frame _ _ W (or_introl eq_refl))end.
Qed.
Local Lemma input_binding key sh f args q:outside_system f=true ->key<>strlit "si" ->
input_to_execution q ->input_to_execution(DecCall key sh f args q).
Proof.
intros Allowed Ne Next F s caller C R.
destruct(reach_first _ _ _ _ R)as[(Bad & _)|(a & u & E & Tail)];[discriminate Bad|].
inversion E;subst.
- match goal with Call:Qz7e.entry_call _ _ _ _ _ _ |- _=>pose proof(excluded_body _ _ Qz1061.outside_constructor _ _ _ _ _ _ C Call Allowed)as No end.
pose proof(excluded_reach _ _ Qz1061.outside_constructor _ _ _ _ (child_code _ _ _ _ C E) No Tail)as Bad;discriminate Bad.
- rewrite(Next F _ caller (child_code _ _ _ _ C E) Tail);cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence.
Qed.
Local Lemma input_decl key sh exp q:key<>strlit "si" ->input_to_execution q ->input_to_execution(Dec key sh exp q).
Proof.
intros Ne Next F s caller C R.
destruct(reach_first _ _ _ _ R)as[(Bad & _)|(a & u & E & Tail)];[discriminate Bad|].
inversion E;subst;rewrite(Next F _ caller (child_code _ _ _ _ C E) Tail);cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence.
Qed.
Theorem execution_caller_input_slot:input_to_execution constructor_tail.
Proof.
assert(Stop:input_to_execution execute_suffix)by(intros F s caller C Path;rewrite(execute_suffix_caller s caller C Path);reflexivity).
repeat first[exact Stop|apply input_seq;[vm_compute;reflexivity|vm_compute;reflexivity|]|apply input_binding;[vm_compute;reflexivity|discriminate|]|apply input_decl;[discriminate|]].
Qed.
End Qz1069.

Module Qz106a.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Ast.
Import Qz4b Qz7f Qzdb Qz162 Qz5 Qz3 Qz1 Qz17 Qz2ff Qz1d Qz7e Qz3ad Qz1a2 Qz8c Qz49 Qz5f Qz3a8 Qzbe9 Qz65.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.
Import extra.
Import Qz31f Qz320 Qz2f4 Qz1c7 Qzc7b Qz34f Qz195.
Import Qz2a0 Qzc82 Qz4be Qzc7e.
Import Qzc84 Qz1057 Qz1060 Qz105b Qz1059 Qz1d Qz869 Qzb52 Qzb8f Qz9ed Qz40a Qz436 Qz162 Qz19d Qz9e4 Qza00 Qz1a3 Qz22 Qz437 Qz384 Qzb1c Qz1056 Qz3a6 Qz104a.
Import SourceSemantics.
Import Qz105f Qz1066 Qz1067 Qz1068 Qz1069.
Lemma reached_execute_edge {F}(start en:state 64 F):mapped start ->
reached Qz1d.entry_call start block_body en ->
exists u,reached Qz1d.entry_call start exec_call u /\child_run exec_call u block_body en.
Proof.
intros M Site;destruct execute_entry_origins as(Decl & Parents & Calls).
destruct(reached_incoming execute_body_mark no_origin execute_name Decl Parents Qz1d.entry_call start en block_body
(proj1 M) eq_refl eq_refl Site eq_refl) as(p & u & At & Edge & [Impossible|(f & args & ls & rt & Name & Actual & (vs & A & L & _) & ->)]);[discriminate Impossible|].
apply bool_decide_spec in Name;subst f.
pose proof(excluded_reach other_execute_call (fun _=>true) Calls Qz1d.entry_call start p u (proj1 M) eq_refl At) as Good.
destruct(only_execute_call p args Actual Good) as(-> & ->).
exists u;exact(conj At Edge).
Qed.

Theorem execution_after_counted_withdrawal_header input ctxt s0 k block site caller:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
checked_live_saved_pairs start ->reached Qz1d.entry_call start block_body block ->
reached block_body block site caller ->
exists resumed before rows arr n hdr mark,
reached Qz1d.entry_call start constructor_tail resumed /\ reached constructor_tail resumed exec_call before /\ reached exec_call before site caller /\
FLOOKUP(globals caller)published_withdrawals_key=Some(ValWord arr) /\
has_word rows(strlit "nwd")(n2w n) /\n<=2^32 /\w2n sponge_frontier<=w2n arr /\
w2n arr+16*n<=w2n mark /\w2n mark<=w2n heap_limit /\
reached Qz1d.entry_call start withdrawal_builder_tail rows /\(0<n ->descriptor_order start hdr arr) /\
sponge_block_table rows hdr /\(exists bs,FLOOKUP(globals resumed)(strlit "bs")=Some(ValWord bs) /\w2n bs<=w2n arr) /\allocated_through(w2n mark)(globals resumed) /\indexed_descriptor_values resumed arr mark n /\ child_run exec_call before block_body block /\
(exists en si pl,reached Qz1d.entry_call start payload_header_body en /\has_word en(strlit "si")si /\
memory en si=Word pl /\memory en(pl+n2w 56)%w=Word(n2w n) /\memory before(pl+n2w 56)%w=Word(n2w n) /\has_word block(strlit "si")si /\memory block si=Word pl /\w2n(pl+n2w 56)%w+8<=w2n arr).
Proof.
intros D start Sites At Inside.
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
pose proof(returned_count_before_array input ctxt s0 k en fin ret rows si pl arr D En Si Obj Whole Hit Addr)as CountRoom.
exists resumed,before,rows,arr,n,hdr,mark;split;[exact Resume|];split;[exact To|].
split;[eapply reached_trans;[eapply reached_child;[apply reached_root|exact Edge]|exact Inside]|].
split;[rewrite Ptr;exact Addr|];split;[exact Num|];split;[exact Bound|];split;[exact Front|];split;[exact Room|];split;[exact Cap|].
split;[exact(reached_trans _ _ _ _ _ _ En Hit)|];split;[exact Order|];split;[exact Table|];split;[exact Bs|];split;[exact Heap|];split;[exact Values|];split;[exact Edge|].
exists en,si,pl;repeat first[assumption|split].
Qed.
End Qz106a.

Module Qz106b.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Ast.
Import Qz4b Qz7f Qzdb Qz162 Qz5 Qz3 Qz1 Qz17 Qz2ff Qz1d Qz7e Qz3ad Qz1a2 Qz8c Qz49 Qz5f Qz3a8 Qzbe9 Qz65.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.
Import extra.
Import Qz31f Qz320 Qz2f4 Qz1c7 Qzc7b Qz34f Qz195.
Import Qz2a0 Qzc82 Qz4be Qzc7e.
Import Qzc84 Qz1057 Qz1060 Qz105b Qz1059 Qz1d Qz869 Qzb52 Qzb8f Qz9ed Qz40a Qz436 Qz162 Qz19d Qz9e4 Qza00 Qz1a3 Qz22 Qz437 Qz384 Qzb1c Qz1056 Qz3a6 Qz104a.
Import SourceSemantics.
Import Qz1063 Qz1064 Qz1065 Qzca8 Qz9b3 Qz9cc Qz46 Qz65.
Import Qz2f5 Qz9e5 Qz7fa Qza21 Qz99b Qz46c Qz99a Qz46b Qz9b4 Qza20 Qz891.
Theorem execution_descriptor_memory_before input ctxt s0 k resumed before arr (mark:word 64) n:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
checked_live_saved_pairs start ->reached Qz1d.entry_call start constructor_tail resumed ->
reached constructor_tail resumed exec_call before ->w2n sponge_frontier<=w2n arr ->
w2n arr+16*n<=w2n mark ->(exists bs,FLOOKUP(globals resumed)(strlit "bs")=Some(ValWord bs) /\w2n bs<=w2n arr) ->
allocated_through(w2n mark)(globals resumed) ->indexed_descriptor_values resumed arr mark n ->
(forall key,FLOOKUP(globals(startup_mpt_state start))(strlit "mpt_key_scratch")=Some(ValWord key) ->w2n key+16<=w2n arr) /\ allocated_through(w2n mark)(globals before) /\ indexed_descriptor_values before arr mark n.
Proof.
intros D start Sites At Path Front Room (bs & B & Low) Alloc Rows.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
pose proof(declaration_base _ _ _ D)as Base.
destruct(execution_constructor_to_validation start resumed before mark M Base Sites At Path Alloc)
as(v & V & From & Next & Arenas & Av & Wv).
assert(Bv:FLOOKUP(globals v)(strlit "bs")=Some(ValWord bs)).
{ rewrite(proj2(reached_keeps_key _ _ (proj1 block_pointer_after_init) constructor_tail resumed _ v (path_code _ _ (proj1 M) _ _ At) eq_refl From));exact B. }
destruct(execution_validated_memory input ctxt s0 k v before mark (w2n arr) D V Next Arenas Av (ex_intro _ bs (conj Bv Low)))
as(env & E & Rest & Ae & We).
destruct(execution_environment_preserves start env before mark M Base Sites E Rest Ae)as(A & W).
split.
{ intros key K;destruct validation_after_init_checked as(Closed & Init & Bad).
destruct(reached_cut _ _ _ Closed _ _ _ _ (proj1 M) Init Bad V)as(q & st & Q & R & T).
pose proof(reached_selected tail_marker _ _ _ _ (proj1 M) R Q)as Member.
rewrite unique_initialized_tail in Member;destruct Member as[<-|[]].
destruct(block_index_order_in_attempt input ctxt s0 k st _ v D R T)as(kk & bb & KR & BR & Order).
fold start in KR;rewrite K in KR;injection KR as <-;rewrite Bv in BR;injection BR as <-;lia. }
split;[exact A|].
assert(Same:forall a,w2n arr<=w2n a ->w2n a+8<=w2n mark ->memory before a=memory resumed a).
{ intros a Lo Hi;rewrite W,We,Wv;auto;lia. }
intros j J;destruct(Rows j J)as(ptr & len & P & L & R);exists ptr,len.
assert(Poff:w2n(arr+n2w(16*j))%w=w2n arr+16*j)by(apply frame_slot_offset;pose proof(w2n_lt mark);lia).
assert(Loff:w2n(tx_length_cell arr j)=w2n arr+(16*j+8))by(unfold tx_length_cell;apply frame_slot_offset;pose proof(w2n_lt mark);lia).
rewrite !Same by lia;auto.
Qed.
Import Qz106a.
Theorem execution_counted_withdrawal_block_descriptors input ctxt s0 k block site caller:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
checked_live_saved_pairs start ->reached Qz1d.entry_call start block_body block ->
reached block_body block site caller ->
exists rows arr n hdr mark,
reached Qz1d.entry_call start withdrawal_builder_tail rows /\
FLOOKUP(globals caller)published_withdrawals_key=Some(ValWord arr) /\
has_word rows(strlit "nwd")(n2w n) /\n<=2^32 /\w2n sponge_frontier<=w2n arr /\
w2n arr+16*n<=w2n mark /\w2n mark<=w2n heap_limit /\(0<n ->descriptor_order start hdr arr) /\
(forall key,FLOOKUP(globals(startup_mpt_state start))(strlit "mpt_key_scratch")=Some(ValWord key) ->w2n key+16<=w2n arr) /\ allocated_through(w2n mark)(globals block) /\indexed_descriptor_values block arr mark n /\
(exists en si pl,reached Qz1d.entry_call start payload_header_body en /\has_word en(strlit "si")si /\
memory en si=Word pl /\memory en(pl+n2w 56)%w=Word(n2w n) /\memory block(pl+n2w 56)%w=Word(n2w n) /\has_word block(strlit "si")si /\memory block si=Word pl /\w2n(pl+n2w 56)%w+8<=w2n arr).
Proof.
intros D start Sites At Path.
destruct(execution_after_counted_withdrawal_header input ctxt s0 k block site caller D Sites At Path)
as(resumed & before & rows & arr & n & hdr & mark & A & To & _ & Ptr & Count & Bound & Front & Room & Cap & Hit & Order & _ & Bs & Alloc & Values & Edge & Source).
destruct(execution_descriptor_memory_before input ctxt s0 k resumed before arr mark n D Sites A To Front Room Bs Alloc Values)as(Key & Heap & Rows).
exists rows,arr,n,hdr,mark;split;[exact Hit|];split;[exact Ptr|];split;[exact Count|];split;[exact Bound|];split;[exact Front|];split;[exact Room|];split;[exact Cap|];split;[exact Order|].
split;[exact Key|];inversion Edge;subst;exact(conj Heap(conj Rows Source)).
Qed.
End Qz106b.

Module Qz106c.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz29d Qzcd3 Qzcd1 Qzcd2 Qz39b Qz40a Qz17 Qz7f Qz7e Qz19d Qz100d Qz100e Qz70 Qz46 Qz162 Qz3 Qz5 Qz1 Qz1a3 Qz4b Qz1a2 Qz31f Qz101c Qz102d Qz5db ProtectedGlobal Qz4c Qz4d Qzdb.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.
Definition execution_factory_route(p:prog 64):=forall F(s caller:state 64 F) target args bo frame,
mapped s ->FLOOKUP(globals s)(strlit "bo")=Some(ValWord bo) ->
allocated_through(w2n bo+88)(globals s) ->owned_below frame bo ->holds frame(memory s) ->
lreach p s target caller ->calls_here target(strlit "build_mpt_indexed")args ->
exists t,reached p s bal_initialization_site t /\lreach bal_initialization_site t target caller /\
FLOOKUP(globals t)(strlit "bo")=Some(ValWord bo) /\allocated_through(w2n bo+88)(globals t) /\holds frame(memory t).

Lemma factory_route_store off val q:off<88 ->execution_factory_route q ->
execution_factory_route(Seq(Store(gas_addr(strlit "bo")off)val)q).
Proof.
intros O Next F s caller target args bo frame M Bo Floor Below Held Path Here.
destruct(lreach_seq _ _ _ _ _ Path)as[(-> & _)|[Left|(u & W & Right)]];[contradiction| |].
{ exact(False_rect _ (allcalls_reach _ _ _ _ _ _ Left Here)). }
destruct(store_keeps_bindings _ _ _ _ W)as(_ & G).
assert(Word:w2n(bo+n2w off)%w=w2n bo+off).
{ destruct Floor as(h & _ & Hi & _);apply frame_slot_offset;pose proof(w2n_lt h);lia. }
assert(Keep:holds frame(memory u)).
{ apply(frame_below frame bo (memory s)(memory u));[|exact Below|exact Held].
intros a A;apply(store_above s u (gas_addr(strlit "bo")off) val (bo+n2w off)%w (w2n bo) M (gas_address_eval s _ bo off Bo));[lia|exact W|lia]. }
destruct(Next F u caller target args bo frame (mapped_preserved _ _ _ _ W M) ltac:(rewrite G;exact Bo) ltac:(rewrite G;exact Floor) Below Keep Right Here)as(t & R & Rest).
exists t;split;[eapply reached_trans;[eapply reached_child;[apply reached_root|eapply seq_right_run;exact W]|exact R]|exact Rest].
Qed.

Lemma factory_route_binding kind key sh args q:block_factory_name kind<>strlit "build_mpt_indexed" ->
execution_factory_route q ->execution_factory_route(DecCall key sh(block_factory_name kind)args q).
Proof.
intros Ne Next F s caller target xs bo frame M Bo Floor Below Held Path Here.
destruct(lreach_first _ _ _ _ Path)as[(-> & _)|(a & u & Edge & Tail)].
{ destruct Here as[Eq _];congruence. }
pose proof(lchild_child _ _ _ _ Edge)as Step;inversion Edge;subst.
match goal with C:Qz7e.entry_call _ _ _ _ _ _ |- _=>rename C into Call end.
match goal with W:evaluate(_,_)=(Some(panSem.Return _),_) |- _=>rename W into Run end.
assert(Fits:forall a,cells frame a ->w2n a+8<=w2n bo+88)by(intros addr Cell;specialize(Below addr Cell);lia).
destruct(block_factory_frame kind _ _ _ _ _ _ _ (w2n bo+88) frame M Call Floor Fits Held Run)as(Floor' & Held').
pose proof(block_factory_globals kind _ _ _ _ _ _ _ (proj1 M) Call Run (strlit "bo")(or_introl eq_refl))as B.
pose proof(mapped_preserved _ _ _ _ Run M)as Map.
lazymatch type of Tail with lreach _ ?st _ _=>set(resume:=st)in * end.
destruct(Next F resume caller target xs bo frame Map (eq_trans B Bo) Floor' Below Held' Tail Here)as(t & R & Rest).
exists t;split;[eapply reached_trans;[eapply reached_child;[apply reached_root|exact Step]|exact R]|exact Rest].
Qed.

Theorem execution_factories_preserve_frame:execution_factory_route output_tail.
Proof.
assert(Stop:execution_factory_route bal_initialization_site).
{ intros F s caller target args bo frame M Bo Floor Below Held Path Here;exists s;split;[apply reached_root|auto]. }
repeat first[exact Stop|apply factory_route_store;[vm_compute;reflexivity|]|apply(factory_route_binding BlockAllocate);[discriminate|]|apply(factory_route_binding BlockList);[discriminate|]].
Qed.
End Qz106c.

Module Qz106d.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz29d Qzcd3 Qzcd1 Qzcd2 Qz39b Qz40a Qz17 Qz7f Qz7e Qz19d Qz100d Qz100e Qz70 Qz46 Qz162 Qz3 Qz5 Qz1 Qz1a3 Qz4b Qz1a2 Qz31f Qz101c Qz102d Qz5db ProtectedGlobal Qz4c Qz4d Qzdb.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.
Import Qz106c Qz2ff Qz1c7 Qz1a3 Qz1d Qzc82 Qz62f Qz865 Qz869 Qz60f Qzc81 Qzd49 Qzd48 Qz5f Qz8c Qz29f Qz49 Qz2a0 Qz437 Qz1017 Qz3ad.
Import SourceSemantics Parameters.

Lemma execution_output_start {F}(en caller:state 64 F) target args:
lreach block_body en target caller ->calls_here target(strlit "build_mpt_indexed")args ->
exists s,reached block_body en output_init s /\lreach output_init s target caller /\
memory s=memory en /\globals s=globals en.
Proof.
intros Path Here.
destruct(lreach_first _ _ _ _ Path)as[(-> & _)|(q & t & E & Rest)];[contradiction|].
pose proof(lchild_child _ _ _ _ E)as First;inversion E;subst.
destruct(lreach_first _ _ _ _ Rest)as[(-> & _)|(q & s & E2 & More)];[contradiction|].
pose proof(lchild_child _ _ _ _ E2)as Second;inversion E2;subst.
eexists;split;[eapply reached_child;[eapply reached_child;[apply reached_root|exact First]|exact Second]|split;[exact More|split;reflexivity]].
Qed.

Theorem execution_frame_to_balance_init {F}(start en caller:state 64 F) target args (mark:word 64) frame:
mapped start ->base_addr start=n2w sourceBase ->checked_live_saved_pairs start ->
reached Qz1d.entry_call start block_body en -> lreach block_body en target caller ->
calls_here target(strlit "build_mpt_indexed")args ->
allocated_through(w2n mark)(globals en) ->owned_below frame mark ->holds frame(memory en) ->
exists t bo,reached block_body en bal_initialization_site t /\lreach bal_initialization_site t target caller /\
FLOOKUP(globals t)(strlit "bo")=Some(ValWord bo) /\w2n mark<=w2n bo /\allocated_through(w2n bo+88)(globals t) /\holds frame(memory t).
Proof.
intros M Base Sites At Path Here Floor Below Held.
destruct(execution_output_start _ _ _ _ Path Here)as(s & Out & Rest & Mem & G).
pose proof(reached_trans _ _ _ _ _ _ At Out)as Begin.
destruct(checked_pair_order _ M Base (live_saved_pairs_sound _ (proj1 M) Sites))as(Stand & Pair).
assert(Arenas:guest_arenas s).
{ refine(paired_source_arena alloc_output_mark start s output_init 0 output_observer_external output_observer_init eq_refl eq_refl _ _ _ M Base Stand Pair eq_refl Begin (N.le_0_l _)).
- vm_compute;reflexivity.
- destruct tag;reflexivity.
- intros tag tail;destruct tag;reflexivity. }
destruct Arenas as(bo & fp & sp & P & O).
pose proof(path_mapped _ _ _ _ M Begin)as Ms.
destruct(lreach_seq _ _ _ _ _ Rest)as[(-> & _)|[Left|(a & Alloc & R1)]];[contradiction|exact(False_rect _ (allcalls_reach _ _ _ _ _ _ Left Here))|].
destruct(lreach_seq _ _ _ _ _ R1)as[(-> & _)|[Left|(u & Clear & R2)]];[contradiction|exact(False_rect _ (allcalls_reach _ _ _ _ _ _ Left Here))|].
destruct Floor as(h & H & Lo & Cap);rewrite <-G in H;rewrite(proj1 P)in H;injection H as <-.
destruct(initialized_output_prefix_frame s a u mark bo fp sp Ms P O Lo Alloc Clear)as(_ & _ & Keep).
assert(Fu:holds frame(memory u))by(eapply(frame_below frame mark (memory s));[exact Keep|exact Below|rewrite Mem;exact Held]).
destruct(allocated_block_frontier s a bo fp sp Ms P O Alloc)as(Bo & Pa & Oa & Space).
pose proof(mapped_preserved _ _ _ _ Alloc Ms)as Ma.
assert(Gu:globals u=globals a)by(exact(clearing_block_globals a u bo (proj1 Ma) Bo (proj1(proj2(proj2(proj2(proj2(proj2 O)))))) ltac:(pose proof(w2n_lt(heap_next bo(n2w 88)));lia) Clear)).
assert(Au:allocated_through(w2n bo+88)(globals u))by(rewrite Gu;exists(heap_next bo(n2w 88));exact(conj(proj1 Pa)(conj Space(proj1(proj2 Oa))))).
destruct(execution_factories_preserve_frame F u caller target args bo frame (mapped_preserved _ _ _ _ Clear Ma) ltac:(rewrite Gu;exact Bo) Au ltac:(intros x X;specialize(Below x X);lia) Fu R2 Here)as(t & R & T & B & Fl & Fh).
exists t,bo;split;[|exact(conj T(conj B(conj Lo(conj Fl Fh))))].
eapply reached_trans;[exact Out|];eapply reached_trans;[|exact R];eapply reached_child;[eapply reached_child;[apply reached_root|eapply seq_right_run;exact Alloc]|eapply seq_right_run;exact Clear].
Qed.
End Qz106d.

Module Qz106e.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz29d Qzcd3 Qzcd1 Qzcd2 Qz39b Qz40a Qz17 Qz7f Qz7e Qz19d Qz100d Qz100e Qz70 Qz46 Qz162 Qz3 Qz5 Qz1 Qz1a3 Qz4b Qz1a2 Qz31f Qz101c Qz102d Qz5db ProtectedGlobal Qz4c Qz4d Qzdb.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.
Import Qzcdb Qzcda Qz5f Qz8c Qz2f5 Qz6ae Qz2ff Qz1d Qz869 Qz865 Qz60f Qzdb Qz2a0 Qz3ad.
Import SourceSemantics Parameters.
Theorem execution_balance_frame {F}(start s caller:state 64 F) target args bo frame:
mapped start ->base_addr start=n2w sourceBase ->checked_live_saved_pairs start ->
reached Qz1d.entry_call start bal_initialization_site s ->lreach bal_initialization_site s target caller ->
calls_here target(strlit "build_mpt_indexed")args ->FLOOKUP(globals s)(strlit "bo")=Some(ValWord bo) ->
allocated_through(w2n bo+88)(globals s) ->owned_below frame bo ->holds frame(memory s) ->
exists t,reached bal_initialization_site s beacon_call_site t /\lreach beacon_call_site t target caller /\
FLOOKUP(globals t)(strlit "bo")=Some(ValWord bo) /\allocated_through(w2n bo+88)(globals t) /\holds frame(memory t).
Proof.
intros M Base Sites At Path Here Bo Floor Below Held.
destruct(checked_pair_order _ M Base(live_saved_pairs_sound _ (proj1 M) Sites))as(Prior & Saved).
destruct(bal_site_arenas start s 0 M Base Prior Saved At (N.le_0_l _))as(hp & fp & sp & P & O).
pose proof(path_mapped _ _ _ _ M At)as Ms.
destruct Floor as(h & H & Low & High);rewrite(proj1 P)in H;injection H as <-.
rewrite bal_site_shape in Path.
destruct(lreach_seq _ _ _ _ _ Path)as[(-> & _)|[Left|(u & Run & R1)]];[contradiction|exact(False_rect _ (allcalls_reach _ _ _ _ _ _ Left Here))|].
destruct(lreach_seq _ _ _ _ _ R1)as[(-> & _)|[Left|(t & Skip & R2)]];[contradiction|exact(False_rect _ (allcalls_reach _ _ _ _ _ _ Left Here))|].
rewrite evaluate_eqn in Skip;injection Skip as <-.
assert(Visit:reached bal_initialization_site s beacon_call_site u).
{ rewrite bal_site_shape;eapply reached_child;[eapply reached_child;[apply reached_root|eapply seq_right_run;exact Run]|apply seq_right_run;rewrite evaluate_eqn;reflexivity]. }
destruct(ordinary_call_exit _ _ _ _ _ Run Logic.I)as(vs & pc & ls & rt & rv & mid & Args & Look & Body & _ & ->).
assert(Fn:FLOOKUP guest_table(strlit "bal_init")=Some([],(function_body guestFn_bal_init,One)))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ (proj1 Ms) Fn Look)as ->.
lazymatch type of Body with evaluate(_,?en)=_=>set(entry:=en)in * end.
destruct(builder_initialization entry mid hp rv Ms (proj1 P)(proj1 O) High (proj1(proj2(proj2(proj2(proj2(proj2 O)))))) Body)
as(buf & stop & Stop & _ & Lo & _ & Space & _ & _ & Mem).
assert(Kept:FLOOKUP(globals mid)(strlit "bo")=FLOOKUP(globals s)(strlit "bo")).
{ refine(run_keeps_key _ field_constructors _ (function_body guestFn_bal_init,entry) (proj1 Ms) _ _ _ Body);vm_compute;reflexivity. }
eexists;split;[exact Visit|split;[exact R2|split;[exact(eq_trans Kept Bo)|split]]].
- exists stop;split;[exact Stop|lia].
- apply(frame_below frame bo (memory s)(memory mid));[intros a Bound;apply Mem;lia|exact Below|exact Held].
Qed.
End Qz106e.

Module Qz106f.
Import Base Classical.
Import words.
Import panSem.
Import Qz39b Qzb33 Qzb8f Qz7fa Qz46 Qzb90 Qz65.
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
End Qz106f.

Module Qz1070.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz106b Qz106d Qz106e Qzcdb Qz106f Qz39b Qzb52 Qz162 Qz46 Qz7fa Qzb8f Qzcd3 Qz1056 Qzb1c Qz436 Qz891 Qz1a3 Qz7e Qz31f Qz100d Qz1c7 Qz869 Qz17 Qz1d Qz40a Qz22 Qz437 Qz1a2 Qz1 Qz4b Qz5.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import Qz7f Qz101c Qz29f Qz384 Qz1017 Qzdb Qz195 Qz1a3 Qz19d.
Import lemmas.
Lemma builder_payload_local {F}(en caller:state 64 F)site args si pl:
has_word en(strlit "si")si ->memory en si=Word pl ->lreach block_body en site caller ->
calls_here site(strlit "build_mpt_indexed")args ->has_word caller(strlit "pl")pl.
Proof.
intros Si Obj Path Here.
destruct(lreach_dec _ _ _ _ _ _ _ Path)as[(-> & _)|(v & Read & Rest)];[contradiction|].
destruct(scalar_load_word _ _ _ Read)as(w & ->);destruct(local_field_pointer _ _ _ _ Read)as(x & X & W).
unfold has_word in X;rewrite Si in X;injection X as <-.
unfold gas_cell in W;rewrite(proj1 WORD_ADD_0),Obj in W;injection W as <-.
unfold has_word;lazymatch type of Rest with lreach ?body ?st _ _=>rewrite(lreach_lkeep (strlit "pl") body st site caller eq_refl Rest)end;reflexivity.
Qed.

Definition execution_withdrawal_frame pl arr mark n:=
separating_conjunction (word_points_to(pl+n2w 56)%w (Word(n2w n))) (descriptor_prefix_assertion arr mark n).
Theorem counted_withdrawals_at_beacon input ctxt s0 k block site caller args:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
checked_live_saved_pairs start ->reached Qz1d.entry_call start block_body block ->
lreach block_body block site caller ->calls_here site(strlit "build_mpt_indexed")args ->
exists t bo pl arr n mark,reached block_body block beacon_call_site t /\lreach beacon_call_site t site caller /\
has_word caller(strlit "pl")pl /\FLOOKUP(globals caller)published_withdrawals_key=Some(ValWord arr) /\
n<=2^32 /\w2n(pl+n2w 56)%w+8<=w2n arr /\w2n arr+16*n<=w2n mark /\ w2n mark<=w2n bo /\
(forall key,FLOOKUP(globals(startup_mpt_state start))(strlit "mpt_key_scratch")=Some(ValWord key) ->w2n key+16<=w2n arr) /\
FLOOKUP(globals t)(strlit "bo")=Some(ValWord bo) /\allocated_through(w2n bo+88)(globals t) /\
owned_below(execution_withdrawal_frame pl arr mark n)mark /\ holds(execution_withdrawal_frame pl arr mark n)(memory t).
Proof.
intros D start Sites At Path Here.
destruct(execution_counted_withdrawal_block_descriptors input ctxt s0 k block site caller D Sites At (lreach_reached _ _ _ _ Path))
as(rows & arr & n & hdr & mark & Hit & Ptr & Count & Bound & Front & Room & Cap & Order & Key & Alloc & Values & en & si & pl & _ & _ & _ & _ & Cnt & Si & Obj & Fits).
pose proof(builder_payload_local block caller site args si pl Si Obj Path Here)as Pl.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
set(frame:=execution_withdrawal_frame pl arr mark n).
assert(Geometry:forall a,cells(descriptor_prefix_assertion arr mark n)a ->w2n arr<=w2n a /\w2n a+8<=w2n mark).
{ intros a(j & J & [->| ->]);unfold tx_length_cell;rewrite frame_slot_offset by(pose proof(w2n_lt mark);lia);lia. }
assert(Held:holds frame(memory block)).
{ split;[|exact(conj Cnt Values)];intros a Eq Cell;change(a=(pl+n2w 56)%w)in Eq;subst a;specialize(Geometry _ Cell);lia. }
assert(Below:owned_below frame mark).
{ intros a[Eq|Cell];[change(a=(pl+n2w 56)%w)in Eq;subst a;lia|exact(proj2(Geometry _ Cell))]. }
destruct(execution_frame_to_balance_init start block caller site args mark frame M (declaration_base _ _ _ D) Sites At Path Here Alloc Below Held)
as(mid & bo & Reach & Tail & Bo & Before & Fl & F).
destruct(execution_balance_frame start mid caller site args bo frame M (declaration_base _ _ _ D) Sites (reached_trans _ _ _ _ _ _ At Reach) Tail Here Bo Fl
ltac:(intros a Cell;specialize(Below a Cell);lia) F)as(t & Next & To & Bt & Ft & V).
exists t,bo,pl,arr,n,mark;split;[exact(reached_trans _ _ _ _ _ _ Reach Next)|];repeat first[assumption|split].
Qed.
End Qz1070.

Module Qz1071.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz106b Qz106d Qz106e Qzcdb Qz106f Qz39b Qzb52 Qz162 Qz46 Qz7fa Qzb8f Qzcd3 Qz1056 Qzb1c Qz436 Qz891 Qz1a3 Qz7e Qz31f Qz100d Qz1c7 Qz869 Qz17 Qz1d Qz40a Qz22 Qz437 Qz1a2 Qz1 Qz4b Qz5.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import extra.
Import Qz634 Qz5da Qz5db Qz5f9 Qz2f4 Qz29e Qz103e Qzb90 Qzb33 Qz19d Qz1a3 Qz100e Qz19b Qz3 Qz437 Qz1a2.
Local Definition at_index_call(p:prog 64):=match p with
|panLang.Call _ f _|DecCall _ _ f _ _=>bool_decide(f=strlit "build_mpt_indexed")|_=>false end.
Local Example frontier_checks:
forallb(excluded_entry at_index_call writer_family)(functions guestAst)=true /\
output_tail_floor_check beacon_call_site=true.
Proof. vm_compute;split;reflexivity. Qed.

Local Lemma three_builder_arguments {A B}(f:A->option B) x y z a b vs:
f x=Some a ->f y=Some b ->OPT_MMAP f[x;y;z]=Some vs ->
exists c,OPT_MMAP f[x;y;z]=Some[a;b;c].
Proof. intros X Y;cbn[OPT_MMAP];rewrite X,Y;destruct(f z)as[c|];[intros _;exists c;reflexivity|discriminate]. Qed.
End Qz1071.

Module Qz1072.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qz100d Qz100e Qz102d Qz7e Qz31f Qz19d Qz5 Qz3 Qzc7e Qz103e Qz101c Qz1a3.

Fixpoint prefix_before_calls (depth:nat)(name:mlstring)(p:prog 64):option(prog 64):=
match depth with
|O=>Some p
|S n=>match p with
|Dec _ _ _ q=>prefix_before_calls n name q
|DecCall _ _ f _ q=>if bool_decide(f=name) then None else prefix_before_calls n name q
|Seq a b=>match allcalls name a with []=>prefix_before_calls n name b|_=>None end
|_=>None end end.

Lemma prefix_before_calls_sound {F} depth name p q (s u:state 64 F) target args:
prefix_before_calls depth name p=Some q ->lreach p s target u ->calls_here target name args ->
exists mid,reached p s q mid /\lreach q mid target u.
Proof.
revert p s;induction depth as[|d IH];intros p s Pr Path Here.
- injection Pr as ->;exists s;split;[apply reached_root|exact Path].
- destruct p;cbn[prefix_before_calls]in Pr;try discriminate Pr.
+ destruct(lreach_first _ _ _ _ Path)as[(-> & _)|(q0 & st & Edge & Rest)];[contradiction|].
pose proof(lchild_child _ _ _ _ Edge)as Step;inversion Edge;subst.
destruct(IH _ _ Pr Rest Here)as(mid & At & Final);exists mid;split;[|exact Final].
eapply reached_trans;[eapply reached_child;[apply reached_root|exact Step]|exact At].
+ lazymatch type of Pr with context[allcalls name ?a]=>destruct(allcalls name a)eqn:No in Pr end;[|discriminate].
destruct(lreach_seq _ _ _ _ _ Path)as[(-> & _)|[Left|(v & Run & Rest)]];[contradiction| |].
* pose proof(allcalls_reach _ _ _ _ _ _ Left Here)as Bad;rewrite No in Bad;contradiction.
* destruct(IH _ _ Pr Rest Here)as(mid & At & Final);exists mid;split;[|exact Final].
eapply reached_trans;[eapply reached_child;[apply reached_root|eapply seq_right_run;exact Run]|exact At].
+ destruct(bool_decide _)eqn:N in Pr;[discriminate|].
destruct(lreach_first _ _ _ _ Path)as[(-> & _)|(q0 & st & Edge & Rest)].
* destruct Here as[Same _];subst;rewrite(proj2(bool_decide_spec _)eq_refl)in N;discriminate.
* pose proof(lchild_child _ _ _ _ Edge)as Step;inversion Edge;subst.
destruct(IH _ _ Pr Rest Here)as(mid & At & Final);exists mid;split;[|exact Final].
eapply reached_trans;[eapply reached_child;[apply reached_root|exact Step]|exact At].
Qed.

Example receipt_binding_before_builders:
prefix_before_calls 6 (strlit "build_mpt_indexed")(function_body guestFn_execute_block)=Some receipt_alloc.
Proof. reflexivity. Qed.
End Qz1072.

Module Qz1073.

Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qzc7e Qzcdb Qz1c7 Qz194 Qz1072 Qz31f Qz100e Qz195 Qz7 Qz7f Qz5 Qz100d Qz7e Qz1 Qz103e.
Open Scope N_scope.
Local Definition binding name:=match find_binding(strlit name)block_body with Some p=>p|None=>Skip end.
Definition tx_root_allocation:=binding "txroot".
Definition receipt_root_allocation:=binding "rroot".
Definition bloom_allocation:=binding "bloom".
Definition withdrawal_root_allocation:=binding "wroot".
Definition allocated_call key size next:=DecCall(strlit key) One(strlit "alloc")[Const(n2w size)] next :prog 64.
Definition build_indexed args:=discard "build_mpt_indexed" args.
Example final_execution_builder_shapes:
tx_root_allocation=allocated_call "txroot" 32 (Seq(build_indexed [loc "txs";loc "ntx";loc "txroot"]) receipt_root_allocation) /\
receipt_root_allocation=allocated_call "rroot" 32 (Seq(build_indexed [loc "rcs";loc "ntx";loc "rroot"]) bloom_allocation) /\
bloom_allocation=allocated_call "bloom" 256 (Seq(discard "logs_bloom"[panLang.Load One (Op asm.Add[Var Global(strlit "bo");Const(n2w 40)]);loc "bloom"])withdrawal_root_allocation).
Proof. repeat split;reflexivity. Qed.
Local Fixpoint tx_allocation_depth (p:prog 64):nat:=
match p with DecCall k _ _ _ q=>if decide(k=strlit "txroot") then O else S(tx_allocation_depth q)
|Dec _ _ _ q|Seq _ q=>S(tx_allocation_depth q)|_=>O end.




Import finite_map.
Import extra.
Import Qz4b Qz39b Qz162 Qz19d Qz3 Qz63 Qz101c.
Lemma execution_output_binding {F}(s caller:state 64 F) key size tail site args hp:
code s=guest_table ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->
lreach(allocated_call key size tail)s site caller ->calls_here site(strlit "build_mpt_indexed")args ->
exists u,lreach(allocated_call key size tail)s tail u /\lreach tail u site caller /\
has_word u(strlit key)hp /\memory u=memory s /\heap_ptr_at u(heap_next hp(n2w size)) /\
w2n hp+w2n(n2w size:word 64)<=w2n(heap_next hp(n2w size)) /\w2n(heap_next hp(n2w size))<=w2n heap_limit.
Proof.
intros C Hp Cap Path Here.
destruct(lreach_deccall _ _ _ _ _ _ _ _ Path)as[(-> & _)|(body & ls & rt & val & z & Entry & Run & Shape & Rest)];
[destruct Here as[Bad _];discriminate Bad|].
assert(A:OPT_MMAP(eval s)[Const(n2w size)]=Some[ValWord(n2w size)])by reflexivity.
assert(Rt:rt=One).
{ destruct Entry as(vs & Ar & L & _);rewrite A in Ar;injection Ar as <-;unfold lookup_code in L;rewrite C,alloc_lookup_fields in L;destruct(_ && _)%bool in L;[injection L;auto|discriminate]. }
subst rt.
destruct(entry_locals s _ _ _ _ _ _ _ _ _ C alloc_lookup_fields Entry A)as(-> & ->).
lazymatch type of Run with evaluate(_,?en)=_=>destruct(heap_alloc_return en z _ val C eq_refl Run)as(ptr & P & Space & Limit & -> & Mem & G)end.
change(heap_ptr_at s ptr)in P;unfold heap_ptr_at in Hp,P;rewrite Hp in P;injection P as <-.
lazymatch type of Rest with lreach _ ?next _ _=>exists next end.
split;[eapply lrs;[apply lr0|eapply l_cont;[exact Entry|exact Run|reflexivity|reflexivity]]|].
split;[exact Rest|split;[unfold has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide(strlit key=strlit key));congruence|split;[exact Mem|split;[|auto]]]].
unfold heap_ptr_at;cbn[set_var set_locals globals];rewrite G,FLOOKUP_UPDATE;reflexivity.
Qed.
Lemma final_call_before_withdrawals {F}(s caller:state 64 F) call tail site args:
~In args(allcalls(strlit "build_mpt_indexed")call) ->
lreach(Seq call tail)s site caller ->calls_here site(strlit "build_mpt_indexed")args ->
exists u,evaluate(call,s)=(None,u) /\lreach(Seq call tail)s tail u /\lreach tail u site caller.
Proof.
intros Ex Path Here;destruct(lreach_seq _ _ _ _ _ Path)as[(-> & _)|[Left|(u & Run & Rest)]].
- contradiction.
- exact(False_rect _ (Ex(allcalls_reach _ _ _ _ _ _ Left Here))).
- exists u;split;[exact Run|split;[eapply lrs;[apply lr0|apply l_seqr;exact Run]|exact Rest]].
Qed.
Lemma lexical_route_append {F} p(s:state 64 F) q u r v:
lreach p s q u ->lreach q u r v ->lreach p s r v.
Proof. intros H R;induction R;[exact H|eapply lrs;eassumption]. Qed.
End Qz1073.

Module Qz1074.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1073 Qzc7e Qz7 Qz195 Qz39b Qz162 Qz19d Qz5 Qz3 Qz7e Qz100d Qz31f Qz4b Qz1 Qz101c Qz100e.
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
End Qz1074.

Module Qz1075.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1073 Qz1074 Qzc7e Qz1c7 Qz7 Qz195 Qz39b Qz162 Qz19d Qz5 Qz3 Qz7e Qz100d Qz31f Qz4b Qz1 Qz101c Qz100e Qz103e.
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
End Qz1075.

Module Qz1076.
Import Qz869.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz19d Qz1d Qz5 Qz3 Qz1 Qz196 Qz7e Qz4be Qz4bf Qz46c Qz87f Qz87e Qz87c Qz4b.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz1b Qz3e Qz3a3 Qz159 Qz3c Qz359 Qz17 Qz37e Qz880 Qz881 Qz882 Qz883 Qz62b Qz7f.
Import lemmas.
Import Qz884 Qzba Qz37d Qz30c Qz96 Qz465 Qz62c Qz888 Qz88c Qz7a.
Import Parameters.
Import Qz88d Qz62c Qz320 Qz46b Qz34f Qz31c Qzba Qz31f.
Import Qz886 Qz887 Qz888 Qz88c Qz885 Qz88b Qz9a.
Import Qz892 Qz894 Qz893 Qz436 Qz400 Qz39b Qz3fc Qz3fa Qz89c Qz89d Qz89a Qz40c Qz46 Qz40a Qz89e Qz891.
Import Parameters.
Import Qz8a1 Qz88c Qz888 Qz86c Qz86f Qz89a Qz8a4 Qz8a5 Qz62c Qz5f Qz61 Qz3c Qz3e Qz896 Qz86b Qz72 Qz433.
Import Qz8a6 Qz62a Qz37e Qz86d Qz617 Qz382 Qz625 Qz626 Qz3c5 Qz4c Qz38a Qzca.

Import Qz8ad Qz8ac Qz8ae Qz880 Qz882 Qz86b Qz4be Qz6be Qzba.
Import Qz8af Qz4d.
Import Qz320 Qz2f4 Qz46b Qzc Qz34f Qz8a5.
Import Qz8b0 Qz8b1 Qz8b2 Qz8a9 Qz8ab Qz8b3 Qz870 Qz8b4 Qz1a3 Qz8a1 Qz886.
Import Qz8c0 Qz89d Qz63 Qz89c Qz89f Qz40a Qz891.
Import Qz8c1.
Import Qz8c6 Qz8c5 Qz23b Qz3ab.
Import Qz8c8 Qz8c9 Qz8c4 Qz8c7 Qz8bd.
Import Qz9ed Qza22 Qza20 Qz436 Qz681 Qz183 Qz7f Qz17 Qz196 Qz7 Qz437 Qz3ac Qzdb Qz6b0 Qz22 Qz2ff Qz6af.
Import SourceSemantics.
Import Qz3fa Qza07 Qz89e Qza13 Qz17e Qz3ac Qza10 Qz29e Qz356 Qz72 Qz2a0 Qz49 Qz93.
Local Opaque guestAst guest_table evaluate.
Import Qza24 Qza2e Qz921 Qz82e Qz903 Qz8d4.
Import Qz2f9 Qz162 Qz63 Qza2f Qza12 Qza04 Qz4d.
Import Qza30 Qza31 Qz778.
Import Qz3fb Qz29f Qz3df Qz9b Qz9b4 Qz8c Qz50e.
Import Qza32 Qza33.
Import Qza34 Qz8c8 Qz23b Qza35 Qza36 Qza37 Qza39 Qz90e.
Import Qza3a Qz623 Qz3ce Qz43b Qz356 Qz1a2 ProtectedGlobal Qz2a5.
Import Qzb45 Qzb86.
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
End Qz1076.

Module Qz1077.
Import Qz869.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz19d Qz1d Qz5 Qz3 Qz1 Qz196 Qz7e Qz4be Qz4bf Qz46c Qz87f Qz87e Qz87c Qz4b.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz1b Qz3e Qz3a3 Qz159 Qz3c Qz359 Qz17 Qz37e Qz880 Qz881 Qz882 Qz883 Qz62b Qz7f.
Import lemmas.
Import Qz884 Qzba Qz37d Qz30c Qz96 Qz465 Qz62c Qz888 Qz88c Qz7a.
Import Parameters.
Import Qz88d Qz62c Qz320 Qz46b Qz34f Qz31c Qzba Qz31f.
Import Qz886 Qz887 Qz888 Qz88c Qz885 Qz88b Qz9a.
Import Qz892 Qz894 Qz893 Qz436 Qz400 Qz39b Qz3fc Qz3fa Qz89c Qz89d Qz89a Qz40c Qz46 Qz40a Qz89e Qz891.
Import Parameters.
Import Qz8a1 Qz88c Qz888 Qz86c Qz86f Qz89a Qz8a4 Qz8a5 Qz62c Qz5f Qz61 Qz3c Qz3e Qz896 Qz86b Qz72 Qz433.
Import Qz8a6 Qz62a Qz37e Qz86d Qz617 Qz382 Qz625 Qz626 Qz3c5 Qz4c Qz38a Qzca.

Import Qz8ad Qz8ac Qz8ae Qz880 Qz882 Qz86b Qz4be Qz6be Qzba.
Import Qz8af Qz4d.
Import Qz320 Qz2f4 Qz46b Qzc Qz34f Qz8a5.
Import Qz8b0 Qz8b1 Qz8b2 Qz8a9 Qz8ab Qz8b3 Qz870 Qz8b4 Qz1a3 Qz8a1 Qz886.
Import Qz8c0 Qz89d Qz63 Qz89c Qz89f Qz40a Qz891.
Import Qz8c1.
Import Qz8c6 Qz8c5 Qz23b Qz3ab.
Import Qz8c8 Qz8c9 Qz8c4 Qz8c7 Qz8bd.
Import Qz9ed Qza22 Qza20 Qz436 Qz681 Qz183 Qz7f Qz17 Qz196 Qz7 Qz437 Qz3ac Qzdb Qz6b0 Qz22 Qz2ff Qz6af.
Import SourceSemantics.
Import Qz3fa Qza07 Qz89e Qza13 Qz17e Qz3ac Qza10 Qz29e Qz356 Qz72 Qz2a0 Qz49 Qz93.
Local Opaque guestAst guest_table evaluate.
Import Qza24 Qz90e Qz921 Qz82e.
Import Qza37 Qza38 Qz9b4 Qz50e Qz8c Qza34 Qz1a2 Qz8c8 Qz23b.

Import Qz778 Qzb86 Qza2e Qza30 Qzb58 Qz89a Qza33.
Import Qzd35 Qzb87.
Import Qz1076 Qzd39 Qzd38.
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
pose proof(Qz3fa.copy_call_range after u (Var Local(strlit "out"))(Var Local(strlit "h"))(panLang.Const(n2w 32))dst 32 C O eq_refl eq_refl Fit Copy)as Away.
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
End Qz1077.

Module Qz1078.
Import Qz869.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz19d Qz1d Qz5 Qz3 Qz1 Qz196 Qz7e Qz4be Qz4bf Qz46c Qz87f Qz87e Qz87c Qz4b.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz1b Qz3e Qz3a3 Qz159 Qz3c Qz359 Qz17 Qz37e Qz880 Qz881 Qz882 Qz883 Qz62b Qz7f.
Import lemmas.
Import Qz884 Qzba Qz37d Qz30c Qz96 Qz465 Qz62c Qz888 Qz88c Qz7a.
Import Parameters.
Import Qz88d Qz62c Qz320 Qz46b Qz34f Qz31c Qzba Qz31f.
Import Qz886 Qz887 Qz888 Qz88c Qz885 Qz88b Qz9a.
Import Qz892 Qz894 Qz893 Qz436 Qz400 Qz39b Qz3fc Qz3fa Qz89c Qz89d Qz89a Qz40c Qz46 Qz40a Qz89e Qz891.
Import Parameters.
Import Qz8a1 Qz88c Qz888 Qz86c Qz86f Qz89a Qz8a4 Qz8a5 Qz62c Qz5f Qz61 Qz3c Qz3e Qz896 Qz86b Qz72 Qz433.
Import Qz8a6 Qz62a Qz37e Qz86d Qz617 Qz382 Qz625 Qz626 Qz3c5 Qz4c Qz38a Qzca.

Import Qz8ad Qz8ac Qz8ae Qz880 Qz882 Qz86b Qz4be Qz6be Qzba.
Import Qz8af Qz4d.
Import Qz320 Qz2f4 Qz46b Qzc Qz196 Qz34f Qz8a5.
Import Qz8b0 Qz8b1 Qz8b2 Qz8a9 Qz8ab Qz8b3 Qz870 Qz8b4 Qz1a3 Qz8a1 Qz886.
Import Qz8c0 Qz89d Qz63 Qz89c Qz89f Qz40a Qz891.
Import Qz8c1.
Import Qz8c6 Qz8c5 Qz23b Qz3ab.
Import Qz8c8 Qz8c9 Qz8c4 Qz8c7 Qz8bd.
Import Qz8ca Qz60.
Import Qza3d Qz8cb Qz9ed.
Import SourceSemantics.
Local Opaque guestAst guest_table evaluate.
Import Qz465.
Import Qza4b Qza4a Qz911 Qz90e.
Import Qza4c Qza67 Qza65 Qz60f.

Import Qzb52 Qz437 Qz22 Qz162 Qz191 Qzb88 Qzb90 Qzb92 Qzb89 Qzb8f Qzb33 Qzb58 Qzb15 Qz8c5 Qz8d4 Qz2.
Import Qzb87 Qz8c4 Qz17.
Import Qz103c Qz39b.
Theorem execution_index_loop_frame {F}(start head t:state 64 F)mark arr n frame:
mapped start ->base_addr start=n2w sourceBase ->separated_index_rows start ->
reached Qz1d.entry_call start index_loop head ->has_word head(strlit "m")mark ->
typed_root_handle head mark ->has_word head(strlit "slice_arr")arr ->has_word head(strlit "n")(n2w n) ->
n<=2^32 ->w2n arr+16*n<=w2n mark ->indexed_descriptor_values head arr mark n ->
(0<n ->forall key,FLOOKUP(globals(startup_mpt_state start))(strlit "mpt_key_scratch")=Some(ValWord key) ->w2n key+16<=w2n arr) ->
holds frame(memory head) ->
(forall s u i,reached Qz1d.entry_call start trie_row s ->has_word s(strlit "m")mark ->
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
End Qz1078.

Module Qz1079.
Import Qz869.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz19d Qz1d Qz5 Qz3 Qz1 Qz196 Qz7e Qz4be Qz4bf Qz46c Qz87f Qz87e Qz87c Qz4b.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz1b Qz3e Qz3a3 Qz159 Qz3c Qz359 Qz17 Qz37e Qz880 Qz881 Qz882 Qz883 Qz62b Qz7f.
Import lemmas.
Import Qz884 Qzba Qz37d Qz30c Qz96 Qz465 Qz62c Qz888 Qz88c Qz7a.
Import Parameters.
Import Qz88d Qz62c Qz320 Qz46b Qz34f Qz31c Qzba Qz31f.
Import Qz886 Qz887 Qz888 Qz88c Qz885 Qz88b Qz9a.
Import Qz892 Qz894 Qz893 Qz436 Qz400 Qz39b Qz3fc Qz3fa Qz89c Qz89d Qz89a Qz40c Qz46 Qz40a Qz89e Qz891.
Import Parameters.
Import Qz8a1 Qz88c Qz888 Qz86c Qz86f Qz89a Qz8a4 Qz8a5 Qz62c Qz5f Qz61 Qz3c Qz3e Qz896 Qz86b Qz72 Qz433.
Import Qz8a6 Qz62a Qz37e Qz86d Qz617 Qz382 Qz625 Qz626 Qz3c5 Qz4c Qz38a Qzca.

Import Qz8ad Qz8ac Qz8ae Qz880 Qz882 Qz86b Qz4be Qz6be Qzba.
Import Qz8af Qz4d.
Import Qz320 Qz2f4 Qz46b Qzc Qz196 Qz34f Qz8a5.
Import Qz8b0 Qz8b1 Qz8b2 Qz8a9 Qz8ab Qz8b3 Qz870 Qz8b4 Qz1a3 Qz8a1 Qz886.
Import Qz8c0 Qz89d Qz63 Qz89c Qz89f Qz891.
Import Qz8c1.
Import Qz8c6 Qz8c5 Qz23b Qz3ab.
Import Qz8c8 Qza3e Qza15 Qza3d Qz9ed Qz2ff Qz22 Qz1d Qz40a Qz437 Qz88b Qz8bd.
Import SourceSemantics.
Local Opaque guestAst guest_table evaluate.
Import Qza45 Qz9b4 Qz8c Qz313 Qz1a2.
Import Qza4a Qza48 Qza3c Qz90e Qz911 Qz8cb Qz1b Qz60.
Local Opaque guestAst guest_table evaluate.
Import Qza66 Qza65 Qz60f Qza4b.

Import Qzb95 Qzb97 Qzb99 Qzb33 Qzb87 Qzb8f Qza47 Qz8c4 Qzb89 Qza3d.
Import Qza4c Qzb88 Qz3ac Qzb96 Qzbce Qzb9a.
Import Qzd33 Qz1054 Qz1053 Qz1055.
Theorem execution_row_keeps_pair input ctxt s0 k row t h arr n i key slot first second:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1d.entry_call start trie_row row ->typed_root_handle row h ->has_word row(strlit "m")h ->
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
assert(Enter:Qz7e.entry_call st(strlit "mpt_set")indexed_args setter_body ls rt)by(exists vs;split;[exact Args|split;[exact Look|eapply returned_discard_has_clock;exact Step]]).
assert(Visit:reached Qz1d.entry_call start setter_body(set_locals ls(dec_clock st)))by(eapply reached_child;[exact At|eapply called_run;exact Enter]).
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
End Qz1079.

Module Qz107a.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import Qz1078 Qz1079 Qz1055 Qz39b Qzd33 Qz103c Qz8c4 Qz891 Qz3 Qz1 Qz8c8 Qz23b Qza4c Qzb33 Qzb8f Qzb87 Qz1d Qz17 Qz5 Qz7e Qz22 Qz437 Qz1a2.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Theorem execution_trie_loop_preserves_earlier_words input ctxt s0 k head t mark arr n frame:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1d.entry_call start index_loop head ->has_word head(strlit "m")mark ->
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
End Qz107a.

Module Qz107b.
Import Qz869.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz19d Qz1d Qz5 Qz3 Qz1 Qz196 Qz7e Qz4be Qz4bf Qz46c Qz87f Qz87e Qz87c Qz4b.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz1b Qz3e Qz3a3 Qz159 Qz3c Qz359 Qz17 Qz37e Qz880 Qz881 Qz882 Qz883 Qz62b Qz7f.
Import lemmas.
Import Qz884 Qzba Qz37d Qz30c Qz96 Qz465 Qz62c Qz888 Qz88c Qz7a.
Import Parameters.
Import Qz88d Qz62c Qz320 Qz46b Qz34f Qz31c Qzba Qz31f.
Import Qz886 Qz887 Qz888 Qz88c Qz885 Qz88b Qz9a.
Import Qz892 Qz894 Qz893 Qz436 Qz400 Qz39b Qz3fc Qz3fa Qz89c Qz89d Qz89a Qz40c Qz46 Qz40a Qz89e Qz891.
Import Parameters.
Import Qz8a1 Qz88c Qz888 Qz86c Qz86f Qz89a Qz8a4 Qz8a5 Qz62c Qz5f Qz61 Qz3c Qz3e Qz896 Qz86b Qz72 Qz433.
Import Qz8a6 Qz62a Qz37e Qz86d Qz617 Qz382 Qz625 Qz626 Qz3c5 Qz4c Qz38a Qzca.

Import Qz8ad Qz8ac Qz8ae Qz880 Qz882 Qz86b Qz4be Qz6be Qzba.
Import Qz8af Qz4d.
Import Qz320 Qz2f4 Qz46b Qzc Qz34f Qz8a5.
Import Qz8b0 Qz8b1 Qz8b2 Qz8a9 Qz8ab Qz8b3 Qz870 Qz8b4 Qz1a3 Qz8a1 Qz886.
Import Qz8c0 Qz89d Qz63 Qz89c Qz89f Qz40a Qz891.
Import Qz8c1.
Import Qz8c6 Qz8c5 Qz23b Qz3ab.
Import Qz8c8 Qz8c9 Qz8c4 Qz8c7 Qz8bd.
Import Qz9ed Qza22 Qza20 Qz436 Qz681 Qz183 Qz7f Qz17 Qz196 Qz7 Qz437 Qz3ac Qzdb Qz6b0 Qz22 Qz2ff Qz6af.
Import SourceSemantics.
Import Qz3fa Qza07 Qz89e Qza13 Qz17e Qz3ac Qza10 Qz29e Qz356 Qz72 Qz2a0 Qz49 Qz93.
Local Opaque guestAst guest_table evaluate.
Import Qza24 Qza2e Qz921 Qz82e Qz903 Qz8d4.
Import Qz2f9 Qz63 Qza2f Qza12 Qza04 Qz4d.
Import Qza30 Qza31.
Import Qz3fb Qz29f Qz3df Qz9b Qz9b4 Qz8c Qz50e.
Import Qza32 Qza33.
Import Qza34 Qz8c8 Qz23b Qza36 Qza37 Qza39.
Import Qz778 Qz1a2 Qza3a Qzb15 Qza4c Qz90e Qz8c4 Qz8c6 Qz162 Qz89c Qz1ad.


Import Qzb88 Qzb87 Qzb86 Qz62f Qza35 Qz60f Qz63b.
Import Qzd33 Qzd37 Qzd39 Qzd35 Qzb89 Qzb90 Qzb52 Qzb95 Qzbcf Qzbd0 Qzbce.
Import Qz1077 Qz107a Qz103d Qz39b.
Theorem execution_builder_preserves_earlier_frame input ctxt s0 k s t mark dst lower ret arr n frame:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1d.entry_call start(function_body guestFn_build_mpt_indexed)s ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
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
assert(Post:reached Qz1d.entry_call start index_root_tail post)by(eapply reached_trans;[exact At|];eapply reached_child;[exact To|apply seq_right_run;exact Loop]).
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
End Qz107b.

Module Qz107c.
Import Base Classical.
Import finite_map.
Import extra.
Import panSem.
Import Ast.
Import Qz5.
Lemma mapped_call_signature {F}(s:state 64 F) f (vs:list(panSem.v 64)) ps fn sh b ls rt:
code s=guest_table ->FLOOKUP guest_table f=Some(ps,(fn,sh)) ->
lookup_code(code s)f vs=Some(b,(ls,rt)) ->
b=fn /\ls=FEMPTY |++ list.ZIP(List.map fst ps,vs) /\rt=sh.
Proof.
intros C Decl L;unfold lookup_code in L;rewrite C,Decl in L;destruct(_ && _)%bool in L;[injection L;auto|discriminate L].
Qed.
End Qz107c.

Module Qz107d.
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
Import Qz107b Qz103d Qzb90 Qz19d Qz5 Qz3 Qz7e Qz1 Qz100e Qz8c Qz9b4 Qzb16 Qz162 Qz39b Qz1d Qz17 Qz869 Qz865 Qz437 Qz1a2 Qz7 Qz436 Qz22 Qz60f Qz103e Qz31f Qz4b.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Qz107c.
Local Lemma mapped_last_word {A B}(f:A->option B)x y z c vs:
f z=Some c ->OPT_MMAP f[x;y;z]=Some vs ->exists a b,vs=[a;b;c].
Proof. intros Z;cbn[OPT_MMAP];rewrite Z;destruct(f x), (f y);try discriminate;intros[= <-];eauto. Qed.

Theorem execution_discard_builder_frame input ctxt s0 k s t x y out dst hp frame:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
checked_live_saved_pairs start ->let args:=[x;y;Var Local out] in
reached Qz1d.entry_call start(discard "build_mpt_indexed" args)s ->
(forall ls, Qz7e.entry_call s(strlit "build_mpt_indexed")args(function_body guestFn_build_mpt_indexed)ls One ->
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
assert(E:Qz7e.entry_call s(strlit "build_mpt_indexed")args body ls rt)
by(exists[v;w;ValWord dst];exact(conj A(conj Look(returned_discard_has_clock _ _ _ _ Run)))).
destruct(mapped_call_signature s _ _ _ _ _ _ _ _ C builder_decl Look)as(-> & -> & ->).
lazymatch type of Body with evaluate(_,?en)=_=>set(entry:=en)in * end.
destruct(Inputs _ E)as(mark & arr & n & Call & Order & Cap).
pose proof(proj1 Call)as H;change(heap_ptr_at s mark)in H;unfold heap_ptr_at in H;rewrite Hp in H;injection H as <-.
assert(At:reached Qz1d.entry_call start(function_body guestFn_build_mpt_indexed)entry)by(eapply reached_child;[exact Site|apply called_run with(rt:=One);exact E]).
assert(O:has_word entry(strlit "out")dst)by(unfold entry,has_word;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
split;[|exact(indexed_builder_restores_heap entry z hp val C Hp Body)].
exact(execution_builder_preserves_earlier_frame input ctxt s0 k entry z hp dst 0 val arr n frame D At Prior Saved Call Order Cap O Dest Cells Held Body (N.le_0_l _)).
Qed.
End Qz107d.

Module Qz107e.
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
Import Qz7f Qz1a3.
Import Qz5 Qz3 Qz1 Qz2a0 Qz17 Qza4 Qz3b1 Qz3b5 Qza17 Qz3ac Qz3ab Qz63 Qz2a6 Qz46 Qz195 Qz60.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz3fa Qz7 Qz5ff Qz17e Qz93 Qz8c Qz29f Qz15f Qz3ac.
Definition finish_list_tail :=
match function_body guestFn_rlp_finish_list with Dec _ _ _ (DecCall _ _ _ _ q)=>q|_=>Skip end.
Definition finish_copy_dst:exp 64:=Op asm.Add[loc "dst";loc "hl"].
Definition finish_copy_source:exp 64:=Op asm.Add[loc "dst";Const(n2w 9)].
Import Qzb20 Qz3d4 Qz3d6 Qz49.
Theorem finish_list_reserved_tail {F}(s t:state 64 F) dst h n ret:
mapped s ->has_word s(strlit "dst")dst ->has_word s(strlit "hl")(n2w h) ->
has_word s(strlit "payload")(n2w n) ->1<=h<=9 ->w2n dst+9+n+32<dimword 64 ->
evaluate(finish_list_tail,s)=(Some(panSem.Return ret),t) ->
ret=ValWord(n2w(h+n)) /\globals t=globals s /\unchanged_around_bytes s t (w2n dst)(9+n).
Proof.
intros M D H P B Fit E.
set(copy:=discard "memcpy"[finish_copy_dst;finish_copy_source;loc "payload"]).
set(header:=discard "rlp_encode_list_header"[loc "dst";loc "payload"]).
change(evaluate(Seq copy(Seq header(panLang.Return(Op asm.Add[loc "hl";loc "payload"]))),s)=(Some(panSem.Return ret),t)) in E.
destruct(returning_sequence copy _ _ _ _ eq_refl E) as(u & Copy & R).
destruct(returning_sequence header _ _ _ _ eq_refl R) as(v & Header & End).
assert(A:eval s finish_copy_dst=Some(ValWord(dst+n2w h)%w)) by
(unfold finish_copy_dst;cbn [eval OPT_MMAP loc];rewrite D,H;change(Some(ValWord(dst+(n2w h+n2w 0))%w)=Some(ValWord(dst+n2w h)%w));rewrite(proj1 WORD_ADD_0);reflexivity).
assert(Pos:w2n(dst+n2w h)%w=w2n dst+h) by (apply frame_slot_offset;lia).
destruct(Qz15f.copy_call_range s u finish_copy_dst finish_copy_source (loc "payload") _ n (proj1 M) A P
ltac:(lia) ltac:(lia) Copy) as(Lu & W).
assert(Gu:globals u=globals s) by(exact(globals_check_sound _ copy_globals_env copy eq_refl s u _ (proj1 M) Copy)).
pose proof(mapped_preserved _ _ _ _ Copy M) as Mu.
destruct(ordinary_call_exit _ _ _ _ _ Header Logic.I) as(vs & pc & ls & rt & val & z & Args & Look & Call & _ & ->).
change(OPT_MMAP(eval u)[loc "dst";loc "payload"]=Some vs) in Args.
cbn [OPT_MMAP eval loc] in Args;rewrite Lu,D,P in Args;injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "rlp_encode_list_header")=Some([(strlit "dst",One);(strlit "payload_len",One)],(function_body guestFn_rlp_encode_list_header,One))) by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 Mu),Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?entry)=_ =>
destruct(returning_list_header entry z dst val (proj1 Mu) eq_refl ltac:(lia) Call) as(k & K & _ & Gz & Z) end.
assert(Rv:eval(set_locals(locals u)z)(Op asm.Add[loc "hl";loc "payload"])=Some(ValWord(n2w(h+n)))).
{ cbn [eval OPT_MMAP loc set_locals locals];rewrite Lu,H,P;change(Some(@ValWord 64 (n2w h+(n2w n+n2w 0))%w)=Some(ValWord(n2w(h+n))));rewrite(proj1 WORD_ADD_0),word_add_n2w;reflexivity. }
destruct(encoding_return _ _ _ _ _ Rv End) as(-> & ->).
split;[reflexivity|split;[exact(eq_trans Gz Gu)|intros a Outside;change(memory z a=memory s a);rewrite Z by (cbn [set_locals dec_clock] in *;lia);apply W;lia]].
Qed.

Theorem finish_list_reserved_range {F}(s t:state 64 F) dst n ret:
mapped s ->has_word s(strlit "dst")dst ->has_word s(strlit "payload_end")(dst+n2w(9+n))%w ->
w2n dst+9+n+32<dimword 64 ->evaluate(function_body guestFn_rlp_finish_list,s)=(Some(panSem.Return ret),t) ->
ret=ValWord(n2w(header_width(n2w n)+n)) /\globals t=globals s /\unchanged_around_bytes s t (w2n dst)(9+n).
Proof.
intros M D P Fit Run.
destruct(returned_decl _ _ _ _ _ _ _ Run) as(v & z & V & E & ->).
cbn [eval OPT_MMAP] in V;rewrite P,D in V.
change(Some(ValWord((dst+n2w(9+n))-(dst+n2w 9))%w)=Some v) in V.
rewrite <-word_add_n2w,WORD_ADD_ASSOC,WORD_ADD_SUB2 in V;injection V as <-.
set(st:=set_var(strlit "payload")(ValWord(n2w n))s) in E.
assert(Pay:has_word st(strlit "payload")(n2w n)) by(unfold st,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(measure_list_continuation st z (n2w n) finish_list_tail ret M Pay E)
as(entry & fin & Tail & Mem & Gl & L & Me & Ge & We & _).
assert(Ds:has_word entry(strlit "dst")dst) by(unfold has_word;rewrite L,FLOOKUP_UPDATE;unfold st;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact D).
assert(H:has_word entry(strlit "hl")(n2w(header_width(n2w n)))) by(unfold has_word;rewrite L,FLOOKUP_UPDATE;reflexivity).
assert(Pn:has_word entry(strlit "payload")(n2w n)) by(unfold has_word;rewrite L,FLOOKUP_UPDATE;exact Pay).
destruct(finish_list_reserved_tail entry fin dst _ n ret Me Ds H Pn (header_width_bounds _) Fit Tail) as(R & G & Out).
split;[exact R|split;[exact(eq_trans Gl(eq_trans G Ge))|intros a Outside;change(memory z a=memory s a);rewrite Mem,Out by exact Outside;exact(f_equal(fun m=>m a)We)]].
Qed.
End Qz107e.

Module Qz107f.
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
Import Qz7f Qz1a3.
Import Qz5 Qz3 Qz1 Qz2a0 Qz17 Qza4 Qz3b1 Qz3b5 Qza17 Qz3ac Qz3ab Qz63 Qz2a6 Qz46 Qz195 Qz60.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz3fa Qz7 Qz5ff Qz17e Qz93 Qz8c Qz29f Qz15f Qz3ac.
Import Qz3b0 Qz3da.
Import Parameters.
Import Qz5fd.
Import Qz3d6 Qz107e Qz3d4 Qz1b Qz3b0 Qz3da.
Definition older_words {F}(s t:state 64 F) floor:=forall a,w2n a+8<=floor ->memory t a=memory s a.
Lemma receipt_finish_call {F}(s u:state 64 F) a b dst endp:
mapped s ->eval s a=Some(ValWord dst) ->eval s b=Some(ValWord endp) ->
w2n dst+9<=w2n endp ->w2n endp+32<dimword 64 ->
evaluate(width_call(strlit "rlp_finish_list")[a;b],s)=(None,u) ->
exists size,has_word u(strlit "w")(n2w size) /\1<=size /\w2n dst+size<=w2n endp /\
globals u=globals s /\older_words s u (w2n dst) /\
forall k,k<>strlit "w" ->FLOOKUP(locals u)k=FLOOKUP(locals s)k.
Proof.
intros M A B Lo Fit Call;destruct(width_call_result _ _ _ _ Call)as(vs & pc & ls & sh & val & z & Args & Look & Run & ->).
cbn [OPT_MMAP]in Args;rewrite A,B in Args;injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "rlp_finish_list")=Some([(strlit "dst",One);(strlit "payload_end",One)],(function_body guestFn_rlp_finish_list,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
set(n:=w2n endp-(w2n dst+9)).
assert(Off:9+n+w2n dst=w2n endp)by(unfold n;lia).
assert(V:(dst+n2w(9+n))%w=endp)by(rewrite <-(n2w_w2n dst)at 1;rewrite word_add_n2w,N.add_comm,Off,n2w_w2n;reflexivity).
lazymatch type of Run with evaluate(_,?st)=_=>set(entry:=st)in * end.
assert(D:has_word entry(strlit "dst")dst)by(unfold entry,has_word;cbn [set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(E:has_word entry(strlit "payload_end")(dst+n2w(9+n))%w)by(rewrite V;unfold entry,has_word;cbn [set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
destruct(finish_list_reserved_range entry z dst n val M D E ltac:(lia) Run)as(-> & G & Mem).
pose proof(header_width_bounds(n2w n))as Size.
exists(header_width(n2w n)+n);split;[unfold has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity|].
split;[lia|split;[lia|split;[exact G|split;[intros addr Low;apply Mem;left;lia|]]]].
intros k K;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence.
Qed.
End Qz107f.
