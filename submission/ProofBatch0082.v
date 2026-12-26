From Candidate Require Import ProofBatch0043 ProofBatch0000 ProofBatch0042 ProofBatch0045 ProofBatch0041 ProofBatch0061 ProofBatch0014 ProofBatch0015 ProofBatch0005 ProofBatch0001 ProofBatch0034 ProofBatch0016 ProofBatch0022 ProofBatch0057 ProofBatch0025 ProofBatch0035 ProofBatch0026 ProofBatch0037 ProofBatch0023 ProofBatch0027 ProofBatch0024 ProofBatch0009 ProofBatch0006 ProofBatch0054 ProofBatch0003 ProofBatch0018 ProofBatch0028 ProofBatch0004 ProofBatch0066 ProofBatch0056 ProofBatch0011 ProofBatch0007 ProofBatch0012 ProofBatch0051 ProofBatch0046 ProofBatch0030 ProofBatch0019 ProofBatch0055 ProofBatch0013 ProofBatch0036 ProofBatch0063 ProofBatch0081 ProofBatch0077 ProofBatch0062 ProofBatch0072 ProofBatch0058 ProofBatch0059 ProofBatch0010 ProofBatch0033 ProofBatch0044 ProofBatch0049 ProofBatch0038 ProofBatch0021 ProofBatch0029 ProofBatch0073 ProofBatch0064 ProofBatch0039 ProofBatch0080 ProofBatch0075 ProofBatch0053 ProofBatch0047 ProofBatch0069 ProofBatch0078 ProofBatch0079 ProofBatch0067 ProofBatch0074 ProofBatch0070 ProofBatch0020 ProofBatch0071 ProofBatch0017 ProofBatch0008 ProofBatch0040 ProofBatch0031 ProofBatch0050 ProofBatch0052 ProofBatch0060 ProofBatch0032 ProofBatch0065.
From Galette Require Base Classical.
From Galette.HOL.src.n_bit Require words alignment.
From Galette.HOL.src.string Require string.
From Galette.HOL.src.finite_maps Require finite_map alist.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.cakeml.pancake Require panLang.
From Galette.cakeml.pancake.semantics Require panSem panProps.
From InitE.Guest Require Ast GasLimit HostMemory.
From InitE.InitE Require SourceSemantics Parameters SourceAllocation Challenge NatE SubmissionModel Observations.
From Galette.HOL.src.n_bit.words Require lemmas.
From Galette.cakeml.compiler.encoders.asm Require asm.
From Galette.HOL.src.list.src Require list.
From Galette.HOL.src.list.src.list Require extra.
From Galette.cakeml.compiler.backend.proofs Require stack_removeProof.
From Stdlib Require ZArith.
From Galette.HOL.src.coretypes Require option.
From Galette.cakeml.semantics.ffi Require ffi.
From InitE.Baseline Require Submission.
From Galette.cakeml.compiler.backend Require backend_common.

Module Qz1b80.
Import Qz87e.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz15 Qz7ca Qz95f Qz777 Qz111c Qz950 Qz87a Qz1d0 Qz1dd Qz1e3 Qzaf Qz26 Qz45f Qz207 Qz206 Qz2df Qzf58 Qz2dc Qzf5c Qz33d Qzf61 Qz475 Qz47d Qzf62 Qzf54 Qzf4f Qz350 Qz50f Qz7ad Qz339 Qz476 Qz479 Qza0 Qz1e Qz2ef Qzf Qzd Qz351 Qz37d Qz33b Qz2c4 Qz30c Qz473 Qz12c Qzb Qzc4 Qzd9f Qz70 Qza1 Qz257 Qz380.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import alignment.
Import Qz878 Qz25e Qz136 Qz769 Qz96 Qz2d0 Qz9b Qz13c2 Qz13d2 Qz7d9 Qz377 Qz13c8 Qzede Qz95c Qz312 Qz33b Qz950 Qz13c7 Qzda1.
Import Qz13d3 Qz13b8 Qz36b.
(* The safety of a saved pair belongs to the allocation that captured it.
   After a pop only the resumed parent's three cells have to survive. *)
Lemma executing_launch_words {F}(start s:state 64 F) lower rec:
mapped start ->base_addr start=n2w sourceBase ->
unpaired_releases_from Qz15.entry_call start(lower+1) ->
saved_pair_words Qz15.entry_call start(lower+1) ->lower<=clock s ->
launched_record start s rec ->saved_words_check(load_table(memory s)rec 48)(load_table(memory s)rec 56)=true.
Proof.
intros M Base U P Cut (sp & fp & S & Fm & Site).
destruct(narrow_pair_history Qz15.entry_call start (lower+1)(clock s+1) ltac:(lia) U P)as(U' & P').
destruct(paired_launch_words start s sp fp M Base U' P' Site)as(End & Al & Order).
unfold load_table;change(saved_words_check(theWord(gas_cell s rec 48))(theWord(gas_cell s rec 56))=true).
rewrite S,Fm;change(saved_words_check sp fp=true);unfold saved_words_check;rewrite !andb_true_iff,N.leb_le,frame_order_exact;auto.
Qed.

Theorem executing_resumed_parent {F}(start s t:state 64 F)lower root stack child rec parent prev tail:
mapped start ->base_addr start=n2w sourceBase ->
unpaired_releases_from Qz15.entry_call start(lower+1) ->saved_pair_words Qz15.entry_call start(lower+1) ->
lower<=clock s ->nested_frames root (rec::stack)((child,rec)::(parent,prev)::tail) ->
launch_chain start s root prev stack ->
active_child t parent ->FLOOKUP(globals t)(strlit "cur_cont")=Some(ValWord prev) ->
(forall i,List.In i [16;48;56] ->gas_cell t prev i=gas_cell s prev i) ->executing_record t.
Proof.
intros M Base U P Cut Nest Launch E R Keep.
inversion Nest;subst.
match goal with H:nested_frames _ _ ((parent,prev)::tail) |- _ =>
destruct(nested_frame_geometry _ _ _ H)as((Fr & Gap & Rest) & _) end.
assert(Floor:scratchStart<=w2n prev).
{ match goal with H:frame_record child |- _=>destruct H as(Low & _)end;lia. }
exists parent,prev;split;[exact E|split;[exact R|split;[exact Fr|split;[exact Floor|split;[exact Gap|]]]]].
inversion Launch;subst.
- left;rewrite Keep by(cbn;auto);assumption.
- right;unfold load_table;change(saved_words_check(theWord(gas_cell t prev 48))(theWord(gas_cell t prev 56))=true).
rewrite !Keep by(cbn;auto).
apply(executing_launch_words start s lower prev M Base U P Cut);assumption.
Qed.
End Qz1b80.

Module Qz1b81.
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
Import Qzd Qzf Qzb Qz99 Qzc4 Qzb0 Qz135 Qzc7 Qz1d6 Qz128 Qzd9 Qz166 Qz171 Qz12c Qzfa.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz1d7.
Import Qz98 Qz8e Qz18e.
Import Qz1d8 Qz9d Qz9c Qz129 Qz13a Qza8 Qz1d9 Qz136 Qzb4.
Import Qz1da Qz133 Qz162.
Import MessageFields Qz9a Qz96 Qz8a.
Import alignment.
Import Qz25b Qz1c6.
Import Qz2d2 Qz2c6.

Import Qz2d4 Qza1 Qz2d0.
Import Qz2d5 Qz1e.
Import Qzf01.

Import Qzf02 Qz34d Qzc41 Qz1e2 Qz95b Qz30c Qz1e3 Qz1d0 Qza0 Qz473 Qz471.
(* Publish the capture and the parent link in the same frame_start entry at which
   older frames are preserved. *)
Theorem publish_resume_capture {F} root (start s t:state 64 F) rec parent prev kind msg sp fp ret:
reached root start after_open s ->mapped s ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->
frame_link s rec parent prev kind msg ->has_word s(strlit "child_mark")sp ->
has_word s(strlit "child_mem_mark")fp ->scalar_locals s(strlit "csnap"::resume_args) ->
launched_pair start s sp fp ->evaluate(after_open,s)=(Some(panSem.Return ret),t) ->
exists entry final out,reached root start(function_body guestFn_frame_start)entry /\mapped entry /\
clock t<=clock final /\clock final<=clock entry<=clock s /\globals entry=globals s /\frame_link entry rec parent prev kind msg /\launched_record start entry rec /\
(forall a,~resume_record_cells rec a ->memory entry a=memory s a) /\
evaluate(function_body guestFn_frame_start,entry)=(Some(panSem.Return out),final) /\memory_globals t=memory_globals final.
Proof.
intros Path M Cur (Parent & Prev & Kind & Msg) Mark Mem Keys Launch Run.
assert(Path0:reached after_open s resume_setup s).
{ eapply reached_child;[eapply reached_child;[apply reached_root|apply(seq_right_run panLang.Skip);rewrite evaluate_eqn;reflexivity]|apply(seq_right_run panLang.Skip);rewrite evaluate_eqn;reflexivity]. }
pose proof Run as Bound;unfold after_open in Bound;do 2(rewrite(evaluate_eqn(Seq _ _))in Bound;cbn[evaluate_body]in Bound;rewrite fix_clock_evaluate,(evaluate_eqn panLang.Skip)in Bound;cbn[evaluate_body]in Bound).
destruct(binding_returns_with_clock after_open s s t _ _ _ _ _ ret Path0 Bound)
as(vs & b & ls & sh & v & mid & last & Args & Lookup & _ & Call & Here & Tail & End & _).
pose proof(returning_bind_shape _ _ _ _ s t ret vs b ls sh v mid Bound Args Lookup Call)as Shape.
assert(Fn:FLOOKUP guest_table(strlit "state_snapshot")=Some([],(panLang.Return(Var Global(strlit "journal_n")),One)))by(vm_compute;reflexivity).
pose proof(mapped_body s _ _ _ _ _ _ _ _ (proj1 M) Fn Lookup)as ->.
destruct v as[[w]|fs|ty fs];try discriminate Shape.
rewrite evaluate_eqn in Call;cbn[evaluate_body eval]in Call;destruct(FLOOKUP _ _)in Call;try discriminate Call;
destruct(_ <=? 32)in Call;try discriminate Call;injection Call as _ <-.
set(u:=set_var (strlit "snapshot")(ValWord w)(set_locals(locals s)(empty_locals(set_locals ls(dec_clock s))))) in *.
assert(Ks:forall off key,List.In(off,key)resume_fields ->off<104 /\exists x,has_word u key x).
{ intros off key I;cbn[resume_fields List.In]in I.
repeat destruct I as[Eq|I];try contradiction;injection Eq as <- <-;split;try(vm_compute;reflexivity).
all:try solve[exists w;unfold u,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity].
all:lazymatch goal with |-exists _,has_word _ ?k _=>destruct(Keys k ltac:(cbn[resume_args List.map List.In];intuition))as(x & X);exists x end;
unfold u,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact X. }
destruct(fill_resume_record_frame after_open s resume_fields u last rec ret Here M Cur Ks Tail)
as(entry & final & out & Site & Me & Ge & Fields & Keep & Body & Last).
assert(Cells:forall i,i=0 \/i=8 \/i=16 \/i=40 ->gas_cell entry rec i=gas_cell s rec i).
{ intros i[->|[->|[->| ->]]];lazymatch goal with |-gas_cell _ _ ?i=_=>exact(Fields i ltac:(lia))end. }
assert(Time:clock entry<=clock s).
{ exact(path_clock_bound _ _ _ _ Site). }
exists entry,final,out;split;[exact(reached_trans _ _ _ _ _ _ Path Site)|split;[exact Me|split;[exact(reached_subrun_clock _ _ _ _ _ _ _ _ Site Run Body)|split;[|split;[exact Ge|]]]]].
{ pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ Site Run Body);pose proof(evaluate_clock _ _ _ _ Body);lia. }
assert(Zero:memory entry rec=memory s rec).
{ pose proof(Cells 0 ltac:(auto))as Z;unfold gas_cell in Z;now rewrite(proj1 WORD_ADD_0)in Z. }
split;[unfold frame_link;rewrite Zero,!Cells by tauto;auto|split].
- exists sp,fp;split;[apply(Fields 48 ltac:(lia));unfold u,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Mark|split;[apply(Fields 56 ltac:(lia));unfold u,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Mem|]].
destruct Launch as(p & site & args & Visit & Called & Cut & Words).
exists p,site,args;split;[exact Visit|split;[exact Called|split;[lia|exact Words]]].
- exact(conj Keep(conj Body(eq_trans(f_equal (@memory_globals F) End) Last))).
Qed.
End Qz1b81.

Module Qz1b82.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzd Qzf Qzb Qz2da Qz258 Qz256 Qzfa Qz9f4 Qzd9e Qz3c6 Qz136 Qz96 Qz12c Qzd9f Qzda2 Qz275 Qz2c4 Qz200 Qz206 Qz1d0 Qza0.
Open Scope N_scope.
Import Parameters.
Import Qze04 Qzd80 Qzd8c Qzdfe Qz1e Qz257 ProtectedGlobal Qz255 Qz1a0 Qz9b Qz1e3.
Import Qze74 Qz361.
Import Qzc4 Qz1e8 Qz4d6 Qzee8 Qz4d0 Qz4c7 Qz12c Qz96.
Import Qzee9 Qzeeb Qze14 Qz1e2 Qz489 Qz30f Qze0d Qze13 Qz483 Qz2ef Qz160 Qz133 Qz1dd.
Import Qzeec Qzeed Qz2e8 Qz2d0 Qz200 Qzee7 Qzeb Qz6f Qz487 Qza1.
Import Qzef3 Qzef4 Qzef0 Qzef2.
Local Opaque guest_table guestAst evaluate dispatcher.
Import Qzf0d.
Import Qzf1a Qzf15.
Import Qzf1d Qzf56 Qzf55.
Import Qz122e Qz377 Qz9c Qz362 Qz37d Qzda1 Qzf0e Qz965 Qz4f8 Qz36b.
Import Qz122f Qz13d9 Qz274 Qz203 Qzb4.
Import Qz13da Qz13dc Qz13d3.
Import Qz13e2 Qz13e1 Qz13e3 Qz13e0 Qz476 Qz352 Qz13b8 Qzee5 Qz2e6 Qz13e4 Qz13e6.
Import Qz13e7 Qz13e8 Qz13eb Qz7cd Qz7ca Qz13d6 Qzf58 Qz15 Qz1dd Qz45f Qz70 Qz26 Qz2df Qzaf Qz207.
Import SourceSemantics.

Import Qz1b7d Qz1b7e Qz782 Qz111c Qz13d4 Qz980 Qz981 Qz36a.
Import Qz1b7f Qz1b33 Qz197c Qzf02 Qz1b80 Qz473 Qz18e.
Import Qzda3 Qzee5.
Import Qz1b3b Qz1b34 Qz1b3c Qz37c Qz788 Qzefe Qz468 Qz248 Qz46c Qz1192 Qz487 Qza1 Qz312 Qz957 Qz375.
Local Example child_start_cap:
excludes_site sp_unsafe neutral (function_body guestFn_frame_start)=true /\
check_live false (function_body guestFn_frame_start)=true /\directly_safe(function_body guestFn_frame_start).
Proof. vm_compute;repeat split;reflexivity. Qed.
End Qz1b82.

Module Qz1b83.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzd Qzf Qzb Qz2da Qz258 Qz256 Qzfa Qz9f4 Qzd9e Qz3c6 Qz136 Qz96 Qz12c Qzd9f Qzda2 Qz275 Qz2c4 Qz200 Qz206 Qz1d0 Qza0.
Open Scope N_scope.
Import Parameters.
Import Qze04 Qzd80 Qzd8c Qzdfe Qz1e Qz257 ProtectedGlobal Qz255 Qz1a0 Qz9b Qz1e3.
Import Qze74 Qz361.
Import Qzc4 Qz1e8 Qz4d6 Qzee8 Qz4d0 Qz4c7 Qz12c Qz96.
Import Qzee9 Qzeeb Qze14 Qz1e2 Qz489 Qz30f Qze0d Qze13 Qz483 Qz2ef Qz160 Qz133 Qz1dd.
Import Qzeec Qzeed Qz2e8 Qz2d0 Qz200 Qzee7 Qzeb Qz6f Qz487 Qza1.
Import Qzef3 Qzef4 Qzef0 Qzef2.
Local Opaque guest_table guestAst evaluate dispatcher.
Import Qzf0d.
Import Qzf1a Qzf15.
Import Qzf1d Qzf56 Qzf55.
Import Qz122e Qz377 Qz9c Qz362 Qz37d Qzda1 Qzf0e Qz965 Qz4f8 Qz36b.
Import Qz122f Qz13d9 Qz274 Qz203 Qzb4.
Import Qz13da Qz13dc Qz13d3.
Import Qz13e2 Qz13e1 Qz13e3 Qz13e0 Qz476 Qz352 Qz13b8 Qzee5 Qz2e6 Qz13e4 Qz13e6.
Import Qz13e7 Qz13e8 Qz13eb Qz7cd Qz7ca Qz13d6 Qzf58 Qz15 Qz1dd Qz45f Qz70 Qz26 Qz2df Qzaf Qz207.
Import SourceSemantics.

Import Qz1b7d Qz1b7e Qz782 Qz111c Qz13d4 Qz980 Qz981 Qz36a.
Import Qz1b7f Qz1b33 Qz197c Qzf02 Qz1b80 Qz473 Qz18e.
Import Qz1b81 Qz471 Qz2d4 Qz30c Qz95b.
Import Qzda3 Qzf70 Qzef5 Qzd9 Qz1d8 Qz99 Qz96 Qza1 Qzaf.
Import Qz1b82 Qz1b3b Qz1b3c Qz786 Qz785 Qz487 Qz505 Qza2 Qz30f Qz489 Qz1930 Qz375.
Lemma prologue_writer_cell {F}(en z:state 64 F)a lower rr:
code en=guest_table ->evaluate(prologue,en)=(rr,z) ->finish_or_error rr ->lower<=clock z ->
(forall site f args u body ls rt r t,prologue_mutates f=true ->calls_here site f args ->
reached prologue en site u ->Qz1d0.entry_call u f args body ls rt ->
evaluate(body,set_locals ls(dec_clock u))=(r,t) ->finish_or_error r ->lower<=clock t ->
memory t a=memory u a) ->memory z a=memory en a.
Proof.
intros Code Run Flow Cut Writers;set(P:=fun s:state 64 F=>memory s a=memory en a).
assert(Frame:forall u t,memory_globals t=memory_globals u ->P u ->P t).
{ intros u t Eq;unfold P;rewrite(f_equal fst Eq:memory t=memory u);auto. }
assert(Plan:preserves_phrase prologue en P prologue).
{ refine(invariant_check_sound prologue en P Frame (arithmetic_read_only prologue_reads)
(fun f=>prologue_reads f ||prologue_mutates f) _ _ prologue reflected_prologue).
- intros p Q u r t At Prev E _;apply(Frame u t);[|exact Prev].
exact(arithmetic_read_only_sound prologue_reads (@prologue_reader_sound F)p Q u t r(path_code _ _ Code _ _ At)E).
- intros site f args K Here u body ls rt r t At Prev Enter E Good.
apply orb_true_iff in K as[Reader|Writer].
+ destruct Enter as(vs & _ & L & _);pose proof(path_code _ _ Code _ _ At)as C;rewrite C in L.
apply(Frame u t);[exact(prologue_reader_sound _ Reader vs body ls rt L(set_locals ls(dec_clock u))t r C E)|exact Prev].
+ assert(Sub:reached prologue en body(set_locals ls(dec_clock u))).
{ eapply reached_child;[exact At|];destruct site;cbn[calls_here]in Here;try contradiction;
destruct Here as[-> ->];eauto using called_run,bound_run. }
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ Sub Run E)as T.
unfold P;rewrite(Writers site f args u body ls rt r t Writer Here At Enter E Good ltac:(lia));exact Prev.
}
apply(Plan en rr z (reached_root _ _) eq_refl Run);destruct rr;[exact Flow|contradiction].
Qed.
End Qz1b83.

Module Qz1b84.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzd Qzf Qzb Qz2da Qz258 Qz256 Qzfa Qz9f4 Qzd9e Qz3c6 Qz136 Qz96 Qz12c Qzd9f Qzda2 Qz275 Qz2c4 Qz200 Qz206 Qz1d0 Qza0.
Open Scope N_scope.
Import Parameters.
Import Qze04 Qzd80 Qzd8c Qzdfe Qz1e Qz257 ProtectedGlobal Qz255 Qz1a0 Qz9b Qz1e3.
Import Qze74 Qz361.
Import Qzc4 Qz1e8 Qz4d6 Qzee8 Qz4d0 Qz4c7 Qz12c Qz96.
Import Qzee9 Qzeeb Qze14 Qz1e2 Qz489 Qz30f Qze0d Qze13 Qz483 Qz2ef Qz160 Qz133 Qz1dd.
Import Qzeec Qzeed Qz2e8 Qz2d0 Qz200 Qzee7 Qzeb Qz6f Qz487 Qza1.
Import Qzef3 Qzef4 Qzef0 Qzef2.
Local Opaque guest_table guestAst evaluate dispatcher.
Import Qzf0d.
Import Qzf1a Qzf15.
Import Qzf1d Qzf56 Qzf55.
Import Qz122e Qz377 Qz9c Qz362 Qz37d Qzda1 Qzf0e Qz965 Qz4f8 Qz36b.
Import Qz122f Qz13d9 Qz274 Qz203 Qzb4.
Import Qz13da Qz13dc Qz13d3.
Import Qz13e2 Qz13e1 Qz13e3 Qz13e0 Qz476 Qz352 Qz13b8 Qzee5 Qz2e6 Qz13e4 Qz13e6.
Import Qz13e7 Qz13e8 Qz13eb Qz7cd Qz7ca Qz13d6 Qzf58 Qz15 Qz1dd Qz45f Qz70 Qz26 Qz2df Qzaf Qz207.
Import SourceSemantics.

Import Qz1b7d Qz1b7e Qz782 Qz111c Qz13d4 Qz980 Qz981 Qz36a.
Import Qz1b7f Qz1b33 Qz197c Qzf02 Qz1b80 Qz473 Qz18e.
Import Qz1b81 Qz471 Qz2d4 Qz30c Qz95b.
Import Qzda3 Qzf70 Qzef5 Qzd9 Qz1d8 Qz99 Qz96 Qza1 Qzaf.
Import Qz1b82 Qz1b3b Qz1b3c Qz786 Qz785 Qz487 Qz505 Qza2 Qz30f Qz489 Qz1930 Qz375.
Import Qz1b83 Qz1e.

(* Any invariant stable under equal memory/globals survives the prologue, given every mutating call keeps it. *)
Lemma prologue_writer_inv {F}(en z:state 64 F)(P:state 64 F->Prop) lower rr:
code en=guest_table ->evaluate(prologue,en)=(rr,z) ->finish_or_error rr ->lower<=clock z ->
(forall u t,memory_globals t=memory_globals u ->P u ->P t) ->P en ->
(forall site f args u body ls rt r t,prologue_mutates f=true ->calls_here site f args ->
reached prologue en site u ->Qz1d0.entry_call u f args body ls rt ->
evaluate(body,set_locals ls(dec_clock u))=(r,t) ->finish_or_error r ->lower<=clock t ->P u ->
P t) ->P z.
Proof.
intros Code Run Flow Cut Frame Init Writers.
assert(Plan:preserves_phrase prologue en P prologue).
{ refine(invariant_check_sound prologue en P Frame (arithmetic_read_only prologue_reads)
(fun f=>prologue_reads f ||prologue_mutates f) _ _ prologue reflected_prologue).
- intros p Q u r t At Prev E _;apply(Frame u t);[|exact Prev].
exact(arithmetic_read_only_sound prologue_reads (@prologue_reader_sound F)p Q u t r(path_code _ _ Code _ _ At)E).
- intros site f args K Here u body ls rt r t At Prev Enter E Good.
apply orb_true_iff in K as[Reader|Writer].
+ destruct Enter as(vs & _ & L & _);pose proof(path_code _ _ Code _ _ At)as C;rewrite C in L.
apply(Frame u t);[exact(prologue_reader_sound _ Reader vs body ls rt L(set_locals ls(dec_clock u))t r C E)|exact Prev].
+ assert(Sub:reached prologue en body(set_locals ls(dec_clock u))).
{ eapply reached_child;[exact At|];destruct site;cbn[calls_here]in Here;try contradiction;
destruct Here as[-> ->];eauto using called_run,bound_run. }
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ Sub Run E)as T.
exact(Writers site f args u body ls rt r t Writer Here At Enter E Good ltac:(lia) Prev).
}
apply(Plan en rr z (reached_root _ _) Init Run);destruct rr;[exact Flow|contradiction].
Qed.

(* Lift a memaddrs-sensitive predicate to one stable under equal memory/globals, via mapped. *)
Definition mapped_lift {F}(Q:state 64 F->Prop)(x:state 64 F):=forall y,memory_globals y=memory_globals x ->mapped y ->Q y.
Lemma mapped_lift_frame {F}(Q:state 64 F->Prop) u t:memory_globals t=memory_globals u ->mapped_lift Q u ->mapped_lift Q t.
Proof. intros E L y Ey My;exact(L y(eq_trans Ey E)My). Qed.
Lemma mapped_lift_get {F}(Q:state 64 F->Prop) x:mapped x ->mapped_lift Q x ->Q x.
Proof. intros M L;exact(L x eq_refl M). Qed.
End Qz1b84.

Module Qz1b85.
Import Base.
Import list.
Import panLang.
Import panSem.
Import Qz78f Qz16af Qz3c6 Qz16ca Qz489 Qz78e Qz505 Qza2 Qza1 Qzfe8 SiteEm Qz487 Qz483 Qz1d0 Qz1dd Qzf Qzd Qz125c Qz30f.

Local Opaque evaluate.

Local Example dispatch_routes_portable:
forallb(fun p=>forallb portable_precompile(callees p))
(invariant_sites pure_statement precompile_dispatch)=true.
Proof. vm_compute;reflexivity. Qed.

Theorem dispatch_keeps_assertion {F}(en t:state 64 F) r (frame:heap_assertion):
code en=guest_table ->
(forall site s f args body ls rt,
In site(invariant_sites pure_statement precompile_dispatch) ->
reached precompile_dispatch en site s ->calls_here site f args ->
portable_precompile f=true ->Qz1d0.entry_call s f args body ls rt ->
forall a,cells frame a ->invocation_cell_post a s body ls) ->
evaluate(precompile_dispatch,en)=(r,t) ->finish_or_error r ->
holds frame(memory en) ->holds frame(memory t).
Proof.
intros Code Calls Run Flow Own.
set(P:=fun s:state 64 F=>holds frame(memory s)).
assert(Same:forall s t,memory_globals t=memory_globals s ->P s ->P t).
{ intros s u Eq;pose proof(f_equal fst Eq)as Mem.
change(memory u=memory s)in Mem;unfold P;rewrite Mem;exact(fun OwnS=>OwnS). }
assert(Keep:preserves_phrase precompile_dispatch en P precompile_dispatch).
{ refine(checked_sites_sound precompile_dispatch en P Same pure_statement precompile_callee_quote
precompile_dispatch complete_precompile_funding_plan _ _).
- intros p _ Pure s o u At Prior Eval _.
exact(Same s u(arithmetic_read_only_sound _ (@no_reads_sound F) p Pure s u o
(path_code _ _ Code _ _ At)Eval)Prior).
- intros site f args Member _ Here s body ls rt o u At Prior Entry Eval Out.
assert(Portable:portable_precompile f=true).
{ pose proof(proj1(forallb_forall _ _)dispatch_routes_portable site Member)as Listed.
apply(proj1(forallb_forall _ _)Listed).
destruct site;cbn[calls_here]in Here;try contradiction;destruct Here as[-> ->];
cbn[callees];left;reflexivity. }
apply(holds_local frame(memory s)(memory u));[|exact Prior].
intros a InFrame;exact(Calls site s f args body ls rt Member At Here Portable Entry a InFrame o u Eval Out). }
exact(Keep en r t (reached_root _ _) Own Run
ltac:(destruct r;[exact Flow|contradiction])).
Qed.
End Qz1b85.

Module Qz1b86.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzd Qzf Qzb Qz2da Qz258 Qz256 Qzfa Qz9f4 Qzd9e Qz3c6 Qz1037 Qz136 Qz96 Qz12c Qzd9f Qzda2 Qz275 Qz2c4 Qz200 Qz206 Qz1d0 Qza0.
Open Scope N_scope.
Import Parameters.
Import Qzd80 Qzd8c Qzdfe Qz1e ProtectedGlobal Qz1a0 Qz1e3.
Import Qze74 Qz361.
Import Qzee8 Qz4d0 Qz4c7 Qz12c Qz96.
Import Qzee9 Qzeeb Qze14 Qz489 Qz30f Qze0d Qze13 Qz2ef Qz1dd.
Import Qzeec Qz2e8 Qz2d0 Qz200 Qzee7 Qzeb Qz6f Qz487.
Import Qzef3 Qzef0.
Import Qzfe0 Qz4d4 Qz4d6 Qzef4 Qze04 Qz2da Qz258 Qzef2 Qzeed Qzf36 Qz788 Qzfec RunInvCont Qzfe5 Qzfc1 Qzfaa Qzfb3.
Import SiteEm Qzfed Qzfea Qz469 Qz468 Qz46c Qzefe Qz248 Qz957 Qzfef PlacedSites Qzf0a HandlerFam3 Qzf09 Qzff0 Qzfe1 CoreSites2 Qzfb5 Qzfdc Qzef6 Qzefa Qzef9 Qz1ff Qzfe2 Qzfe3 Qz959 Qz483 Qz9b Qzaf Qzb0 Qz2e9 Qz509 Qz1029 Qzfcf Qzfce Qz15e Qzfbd Qzc4 Qz1e6 Qz1e8 Qz160 Qz505 Qzfd6 Qzfd7 Qzfc9 Qzfd5 Qz1e2 Qza1 Qzfb1 Qz135 Qz133 Qzfb0 Qzfbb Qz190 Qz36b Qz956 Qzb4 Qz102a Qz1032 Qz1033 Qz1034 Qz1036 Qz426 Qz424 Qz422 Qz11 Qz3c6 Qz1037 Qzfd8 Qz1031 Qz1e4 Qzd5 Qz1027 Qz1028 Qzfee Qzfe8 CoreSites3 Qz99 Qz2c1 Qz1026 Qz256 Qz1038 Qz255 Qz8ee Qz1252 Qz1253 Qz1254 Qz953 Qz958 Qz1255 Qz1257 Qz1264 Qz257 Qz1258 Qz1259 Qz13ba.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import Qz16c5 Qz125a Qz16b9.
Local Opaque guest_table guestAst evaluate dispatcher.
(* Fourth batch: pre_blake2f, closed with the interval-aware checker (ProvCheckI): signed i<8/16 loops give the indexed
   destinations h+i*8, m+i*8, out+i*8; blake2b_f has the explicit span h:64; blake2_g has the parameter interval
   contracts a,b,c,d in [0,15] (all call sites pass constants), so pa..pd = b2_v+a*8.. get the room 128-120=8.
   No new summarized calls and no new startup span: b2_v 128 is in statT. *)
Definition b2R:=strlit "pre_blake2f".
Definition b2S:=rootS3 b2R.
Definition b2T:=iter3 30 b2S [].
Definition b2sp(f:funname):list(nat*N):=if bool_decide(f=strlit "blake2b_f") then[(1%nat,64)] else tlook b2T f.
Definition b2isp(f:funname):list(nat*(N*N)):=if bool_decide(f=strlit "blake2_g") then[(0%nat,(0,15));(1%nat,(0,15));(2%nat,(0,15));(3%nat,(0,15))] else [].
Definition inB g:=memb g b2S.
Example b2_ok:chkI isW3 wreq3 b2sp inB statT b2isp [] [] [] [] (bodyof b2R)=true /\forallb(fcheckI isW3 wreq3 b2sp inB statT b2isp)b2S=true /\
root_keeps(bodyof b2R)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Strategy opaque [b2S b2T b2sp b2isp inB].
Section Closed4.
Context {F:Type}(H:N)(start:state 64 F).
Hypothesis C:code start=guest_table.
Hypothesis Hd:H<dimword 64.
Hypothesis HS:scratchStart<=H.
Hypothesis HAall:forall y sh args tl(s:state 64 F),reached(bodyof b2R)start(DecCall y sh(strlit "alloc")args tl)s ->
exists hp,FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) /\w2n hp<=scratchStart.
Hypothesis Start:okG H statT start.
Lemma b4_fall f:inB f=true ->fcheckI isW3 wreq3 b2sp inB statT b2isp f=true.
Proof. intro M;pose proof(proj1(proj2 b2_ok))as A;rewrite forallb_forall in A;exact(A f(memb_in f _ M)). Qed.
Lemma b4_HG q(u:state 64 F):reached(bodyof b2R)start q u ->okG H statT u.
Proof. exact(okG_reached H(bodyof b2R)start C(proj2(proj2 b2_ok))Start q u). Qed.
Lemma okH4:okH H [] start.
Proof. intros x c p I;destruct I. Qed.
Lemma sok4:sok [] start.
Proof. intros x sh G;discriminate G. Qed.


Theorem closed4_byte b0 e0 de dv(s:state 64 F) dst:act isW3(bodyof b2R)start b0 e0(StoreByte de dv)s ->eval s de=Some(ValWord dst) ->w2n dst+1<=H.
Proof. exact(actI_byte isW3 wreq3 b2sp inB statT b2isp H(bodyof b2R)start [] [] C Hd HS HAall(proj1 b2_ok)b4_HG okH4 sok4 b4_fall b0 e0 de dv s dst). Qed.
Theorem closed4_wcall b0 e0 q(s:state 64 F) f args:act isW3(bodyof b2R)start b0 e0 q s ->calls_here q f args ->isW3 f=true ->
exists rs,wreq3 f args=Some rs /\forall x n a,In(x,n)rs ->eval s x=Some(ValWord a) ->w2n a+n<=H.
Proof. exact(actI_wcall isW3 wreq3 b2sp inB statT b2isp H(bodyof b2R)start [] [] C Hd HS HAall(proj1 b2_ok)b4_HG okH4 sok4 b4_fall b0 e0 q s f args). Qed.


End Closed4.
End Qz1b86.

Module Qz1b87.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzd Qzf Qzb Qz2da Qz258 Qz256 Qzfa Qz9f4 Qzd9e Qz3c6 Qz1037 Qz136 Qz96 Qz12c Qzd9f Qzda2 Qz275 Qz2c4 Qz200 Qz206 Qz1d0 Qza0.
Open Scope N_scope.
Import Parameters.
Import Qzd80 Qzd8c Qzdfe Qz1e ProtectedGlobal Qz1a0 Qz1e3.
Import Qze74 Qz361.
Import Qzee8 Qz4d0 Qz4c7 Qz12c Qz96.
Import Qzee9 Qzeeb Qze14 Qz489 Qz30f Qze0d Qze13 Qz2ef Qz1dd.
Import Qzeec Qz2e8 Qz2d0 Qz200 Qzee7 Qzeb Qz6f Qz487.
Import Qzef3 Qzef0.
Import Qzfe0 Qz4d4 Qz4d6 Qzef4 Qze04 Qz2da Qz258 Qzef2 Qzeed Qzf36 Qz788 Qzfec RunInvCont Qzfe5 Qzfc1 Qzfaa Qzfb3.
Import SiteEm Qzfed Qzfea Qz469 Qz468 Qz46c Qzefe Qz248 Qz957 Qzfef PlacedSites Qzf0a HandlerFam3 Qzf09 Qzff0 Qzfe1 CoreSites2 Qzfb5 Qzfdc Qzef6 Qzefa Qzef9 Qz1ff Qzfe2 Qzfe3 Qz959 Qz483 Qz9b Qzaf Qzb0 Qz2e9 Qz509 Qz1029 Qzfcf Qzfce Qz15e Qzfbd Qzc4 Qz1e6 Qz1e8 Qz160 Qz505 Qzfd6 Qzfd7 Qzfc9 Qzfd5 Qz1e2 Qza1 Qzfb1 Qz135 Qz133 Qzfb0 Qzfbb Qz190 Qz36b Qz956 Qzb4 Qz102a Qz1032 Qz1033 Qz1034 Qz1036 Qz426 Qz424 Qz422 Qz11 Qz3c6 Qz1037 Qzfd8 Qz1031 Qz1e4 Qzd5 Qz1027 Qz1028 Qzfee Qzfe8 CoreSites3 Qz99 Qz2c1 Qz1026 Qz256 Qz1038 Qz255 Qz8ee Qz1252 Qz1253 Qz1254 Qz953 Qz958 Qz1255 Qz1257 Qz1264 Qz257 Qz1258 Qz1259 Qz13ba.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import Qz16c5 Qz125a Qz16b9 Qz16ba.
Local Opaque guest_table guestAst evaluate dispatcher.
(* Fifth batch: pre_alt_bn128_add, pre_alt_bn128_mul and pre_alt_bn128_pairing_check, closed with ProvCheckA.
   - Field-size contract alternatives: every function whose first parameter is fld is checked for fld in {1,2,12}
     (Fp, Fp2, Fq12; all entry points pass these literals), with its written point/element parameter spanning
     96*fld (out, else pt) or 32*fld (d, num, den).
   - Explicit spans where inference is too weak: fq12_reduce t:544, fq12_frob d:384.
   - Summarized calls beyond batch 3: bn254_init (requirement-free; its guarded summary is on lead) and fq12_inv
     (requirement d+384; its writers are covered by lead's EuclidUpdateFootprint/allocation/rotation modules).
   - Statics: statT ++ [bn_gamma 384; bn_expw 352] (installed by bn254_init in main's startup); okG over this table at
     reached states is the hypothesis HGB. *)
Definition isWB f:=isW3 f || bool_decide(f=strlit "bn254_init") || bool_decide(f=strlit "fq12_inv").
Definition wreqB f args:=if bool_decide(f=strlit "bn254_init") then Some [] else
if bool_decide(f=strlit "fq12_inv") then match args with [d;_]=>Some[(d,384)] |_=>None end else wreq3 f args.
Definition statB:renv:=statT++[(strlit "bn_gamma",384);(strlit "bn_expw",352)].
Fixpoint reachB(n:nat)(seen todo:list funname):list funname:=match n with O=>seen |S n=>match todo with []=>seen
| f::rest=>if memb f seen then reachB n seen rest else if isWB f then reachB n seen rest else reachB n(f::seen)(callees(bodyof f)++rest) end end.
Definition rootSB r:=filter(fun f=>negb(isWB f))(reachB 5000 [] [r]).
Definition closed5:=map strlit["pre_alt_bn128_add";"pre_alt_bn128_mul";"pre_alt_bn128_pairing_check"].
Definition nSB:=fold_left(fun acc r=>acc++filter(fun f=>negb(memb f acc))(rootSB r))closed5 [].
Definition nTB:=iter3 30 nSB [].
Definition hasfld f:=match Qz1257.params f with (k,_)::_=>bool_decide(k=strlit "fld") |_=>false end.
Fixpoint pidx(ps:list(varname*shape))(x:varname)(n:nat):option nat:=match ps with []=>None|(y,_)::r=>if bool_decide(y=x) then Some n else pidx r x(S n) end.
Definition pnames f:=map fst(Qz1257.params f).
Definition wrooms(f:funname):list(varname*N):=
if memb(strlit "out")(pnames f) then[(strlit "out",3)] else if memb(strlit "pt")(pnames f) then[(strlit "pt",3)]
else filter(fun p=>memb(fst p)(pnames f))[(strlit "d",1);(strlit "num",1);(strlit "den",1)].
Definition falt(f:funname)(c:N):list(nat*N)*list(nat*(N*N)):=
(flat_map(fun p=>match pidx(Qz1257.params f)(fst p)0 with Some j=>[(j,32*c*snd p)] |None=>[] end)(wrooms f),[(0%nat,(c,c))]).
Definition nspB(f:funname):list(nat*N):=if bool_decide(f=strlit "fq12_reduce") then[(0%nat,544)] else
if bool_decide(f=strlit "fq12_frob") then[(0%nat,384)] else tlook nTB f.
Definition nalts(f:funname):list(list(nat*N)*list(nat*(N*N))):=if hasfld f then map(falt f)[1;2;12] else [(nspB f,[])].
Example b5_ok:forallb(fun r=>chkA isWB wreqB nalts (fun g=>memb g nSB) statB [] [] [] [] (bodyof r))closed5=true /\
forallb(fcheckA isWB wreqB nalts (fun g=>memb g nSB) statB)nSB=true.
Proof. vm_compute;split;reflexivity. Qed.
Strategy opaque [nSB nTB nalts nspB rootSB].
Section Closed5.
Context {F:Type}(r:funname)(H:N)(start:state 64 F).
Hypothesis Ir:In r closed5.
Hypothesis C:code start=guest_table.
Hypothesis Hd:H<dimword 64.
Hypothesis HS:scratchStart<=H.
Hypothesis HAall:forall y sh args tl(s:state 64 F),reached(bodyof r)start(DecCall y sh(strlit "alloc")args tl)s ->
exists hp,FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) /\w2n hp<=scratchStart.
(* Startup/runtime obligation (lead: statT ++ bn_workspace_spans at every reached state). *)
Hypothesis HGB:forall q(u:state 64 F),reached(bodyof r)start q u ->okG H statB u.
Lemma b5_root:chkA isWB wreqB nalts (fun g=>memb g nSB) statB [] [] [] [] (bodyof r)=true.
Proof. pose proof(proj1 b5_ok)as A;rewrite forallb_forall in A;exact(A r Ir). Qed.
Lemma b5_fall f:memb f nSB=true ->fcheckA isWB wreqB nalts (fun g=>memb g nSB) statB f=true.
Proof. intro M;pose proof(proj2 b5_ok)as A;rewrite forallb_forall in A;exact(A f(memb_in f _ M)). Qed.
Lemma okH5:okH H [] start.
Proof. intros x c p I;destruct I. Qed.
Lemma sok5:sok [] start.
Proof. intros x sh G;discriminate G. Qed.


Theorem closed5_byte b0 e0 de dv(s:state 64 F) dst:act isWB(bodyof r)start b0 e0(StoreByte de dv)s ->eval s de=Some(ValWord dst) ->w2n dst+1<=H.
Proof. exact(actA_byte isWB wreqB nalts (fun g=>memb g nSB) statB H(bodyof r)start [] [] C Hd HS HAall b5_root HGB okH5 sok5 b5_fall b0 e0 de dv s dst). Qed.
Theorem closed5_wcall b0 e0 q(s:state 64 F) f args:act isWB(bodyof r)start b0 e0 q s ->calls_here q f args ->isWB f=true ->
exists ie rs,iok ie s /\wreqB f(map(csub ie)args)=Some rs /\(forall x n a,In(x,n)rs ->eval s x=Some(ValWord a) ->w2n a+n<=H) /\
forall e v,eval s e=Some v ->eval s(csub ie e)=Some v.
Proof. exact(actA_wcall isWB wreqB nalts (fun g=>memb g nSB) statB H(bodyof r)start [] [] C Hd HS HAall b5_root HGB okH5 sok5 b5_fall b0 e0 q s f args). Qed.


End Closed5.
End Qz1b87.

Module Qz1b88.
Import Qz16d1.
Import Base Classical.
Import words.
Import finite_map.
Import list.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import SourceSemantics Parameters.
Import Qz16c5 Qz13ba Qz1264 Qz1257 Qz16da Qz16af Qz1259 ShaEffect RmdEffect Qzb42 Qzb45 Qz16d5 Qz959 Qz95a Qz16cc Qz16cb Qz16d0 Qz16d2 Qz16ca Qz136 Qzef6 Qz15 Qz1d0 Qz30f Qz1dd Qzf Qzd Qz1e Qz9b Qz1a0 Qzfe8 SiteEm.

Open Scope N_scope.
Local Opaque evaluate.

Local Definition omitted3 := map strlit["divmnu";"keccak256"].
Local Example known_helpers_checked:
forallb(fun f=>standard_precompile_helper f || memb f omitted3)g1W=true.
Proof. vm_compute;reflexivity. Qed.

Local Example batch3_omits:
forallb(fun r=>forallb(fun f=>checked_activation_arguments isW3
(Qz13ba.bodyof r)(rootS3 r) f (fun _=>false))omitted3)closed3=true.
Proof. vm_compute;reflexivity. Qed.
Local Strategy opaque [rootS3].
Local Opaque guest_table.

Local Lemma batch3_helper_cases f:isW3 f=true ->
standard_precompile_helper f=true \/f=strlit "sha256" \/f=strlit "ripemd160" \/In f omitted3.
Proof.
unfold isW3;rewrite orb_true_iff;intros[Ordinary|Hash].
- unfold isW1 in Ordinary;apply memb_in in Ordinary.
pose proof(proj1(forallb_forall _ _)known_helpers_checked f Ordinary)as Check.
apply orb_true_iff in Check as[Known|Other];[left;exact Known|].
right;right;right;apply memb_in;exact Other.
- apply memb_in in Hash;cbn[hashW map In]in Hash.
destruct Hash as[<-|[<-|[]]];auto.
Qed.
Local Lemma batch3_portable r:In r closed3 ->portable_precompile r=true.
Proof. cbn[closed3 map In];intros[<-|[<-|[<-|[]]]];vm_compute;reflexivity. Qed.
Local Example scratch_word:scratchStart<dimword 64.
Proof. vm_compute;reflexivity. Qed.

Theorem initialized_batch3_whole_frame_observed input ctxt initial k site caller r args ls rt ev a:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
reached Qz15.entry_call (set_clock k initial)site caller ->
In r closed3 ->calls_here site r args ->
Qz1d0.entry_call caller r args(Qz13ba.bodyof r)ls rt ->
FLOOKUP(globals caller)(strlit "ev")=Some(ValWord ev) ->
frame_record ev ->scratchStart<=w2n a ->
precompile_observed_cell ev a ->
invocation_cell_post a caller(Qz13ba.bodyof r)ls.
Proof.
intros Decls Visit Batch Here Entry Active Record Above Outside.
pose proof(batch3_portable r Batch)as Name.
set(en:=set_locals ls(dec_clock caller)).
destruct(initialized_precompile_entry_layout input ctxt initial k site caller r args
(Qz13ba.bodyof r)ls rt Decls Visit Name Here Entry)
as(Map & Room & Sha & Rmd & Heap).
assert(Code:code caller=guest_table)by exact(proj1 Map).
refine(portable_precompile_observed_cell isW3 caller r args _ ls rt ev a Code Name Entry Active
Record Above Outside _ _ _).
- intros b be de dv s dst v At Raw Address Value.
exact(act_store isW3 wreq3 spT3 _ statT scratchStart (Qz13ba.bodyof r)en [] []
(proj1 Map)scratch_word(N.le_refl _)Heap(c3_chk r Batch)
(c3_HG r scratchStart en Batch (proj1 Map)Room)(okH3 _ _)(sok3 _)
(c3_fall r Batch)b be de dv s dst v At Raw Address Value).
- exact(closed3_byte r scratchStart en Batch (proj1 Map)scratch_word(N.le_refl _)Heap Room).
- intros b be p s f actual bd als art At Called Summary Enter.
pose proof(act_reached isW3 _ _ _ _ _ _ At)as AtSite.
pose proof(path_code _ _ (proj1 Map) _ _ AtSite)as Cs.
destruct(batch3_helper_cases f Summary)as[Standard|[Hash|[Ripe|Omitted]]].
+ pose proof(portable_precompile_keeps_active caller r args _ ls rt ev Code Name Entry Active _ _ AtSite)as Current.
destruct(closed3_wcall r scratchStart en Batch (proj1 Map)scratch_word(N.le_refl _)Heap Room
b be p s f actual At Called Summary)as(rs & Need & Fits).
unfold wreq3 in Need.
assert(NotSHA:bool_decide(f=strlit "sha256")=false).
{ apply Bool.not_true_iff_false;intro Same;apply bool_decide_spec in Same;
subst f;discriminate Standard. }
assert(NotRMD:bool_decide(f=strlit "ripemd160")=false).
{ apply Bool.not_true_iff_false;intro Same;apply bool_decide_spec in Same;
subst f;discriminate Standard. }
rewrite NotSHA,NotRMD in Need.
exact(standard_helper_observed_cell s f actual bd als art ev a rs
Cs Standard Enter Current Record Above Outside Need Fits).
+ subst f;intros o t Run Flow.
destruct(quiet_call_finishes_as_return s t (strlit "sha256") actual bd als art o Cs
ltac:(vm_compute;reflexivity)Enter Run Flow)as(ret & ->).
exact(proj2(closed3_sha256_effect r scratchStart en Batch (proj1 Map)scratch_word
(N.le_refl _)Heap Room Map Sha b be p s actual bd als art ret t At Called Enter Run)a Above).
+ subst f;intros o t Run Flow.
destruct(quiet_call_finishes_as_return s t (strlit "ripemd160") actual bd als art o Cs
ltac:(vm_compute;reflexivity)Enter Run Flow)as(ret & ->).
exact(closed3_ripemd160_effect r scratchStart en Batch (proj1 Map)scratch_word
(N.le_refl _)Heap Room Rmd b be p s actual bd als art ret t At Called Enter Run a Above).
+ exfalso.
pose proof(proj1(forallb_forall _ _)batch3_omits r Batch)as Check.
exact(Bool.diff_false_true(activation_arguments_sound isW3 (Qz13ba.bodyof r)en
(rootS3 r) f (fun _=>false)b be p s actual (proj1 Map)
(proj1(forallb_forall _ _)Check f Omitted)At Called)).
Qed.
End Qz1b88.

Module Qz1b89.
Import Qz16d1.
Import Base Classical.
Import words.
Import finite_map.
Import list.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import SourceSemantics Parameters.
Import Qz13ba Qz16c5 Qz1b86 Qz1264 Qz1257 Qz16b9 Qz16da Qz16af Qz1259 Qz16cc Qz16d0 Qz16d2 Qz16ca Qz136 Qz15 Qz1d0 Qz30f Qz1dd Qzf Qzd Qz1e.

Open Scope N_scope.
Local Opaque evaluate.

Local Example batch1_call_check:
forallb(fun r=>checked_activation_calls isW1
(Qz13ba.bodyof r)(rootS r)standard_precompile_helper)closed=true.
Proof. vm_compute;reflexivity. Qed.

Local Example batch4_call_check:
checked_activation_calls isW3
(Qz13ba.bodyof b2R)b2S standard_precompile_helper=true.
Proof. vm_compute;reflexivity. Qed.

Local Lemma batch1_portable r:In r closed ->portable_precompile r=true.
Proof.
cbn[closed map In];intro Seen.
repeat destruct Seen as[<-|Seen];try contradiction;vm_compute;reflexivity.
Qed.

Local Example scratch_word:scratchStart<dimword 64.
Proof. vm_compute;reflexivity. Qed.

Local Strategy opaque [b2S rootS].

Theorem initialized_batch1_whole_frame_observed input ctxt initial k site caller r args ls rt ev a:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
reached Qz15.entry_call (set_clock k initial)site caller ->
In r closed ->calls_here site r args ->
Qz1d0.entry_call caller r args(Qz13ba.bodyof r)ls rt ->
FLOOKUP(globals caller)(strlit "ev")=Some(ValWord ev) ->
frame_record ev ->scratchStart<=w2n a ->
precompile_observed_cell ev a ->
invocation_cell_post a caller(Qz13ba.bodyof r)ls.
Proof.
intros Decls Visit Batch Here Entry Active Record Above Outside.
pose proof(batch1_portable r Batch)as Name.
set(en:=set_locals ls(dec_clock caller)).
destruct(initialized_precompile_entry_layout input ctxt initial k site caller r args
(Qz13ba.bodyof r)ls rt Decls Visit Name Here Entry)
as(Map & _ & _ & _ & Heap).
assert(Code:code caller=guest_table)by exact(proj1 Map).
refine(portable_precompile_observed_cell isW1 caller r args _ ls rt ev a Code Name Entry Active
Record Above Outside _ _ _).
- exact(act_store isW1 wreq1 spT _ [] scratchStart (Qz13ba.bodyof r)en [] []
(proj1 Map)scratch_word(N.le_refl _)Heap(closed_chk r Batch)
(okG0 r scratchStart en)(okH0 _ _)(sok0 _)(closed_fall r Batch)).
- exact(closed_byte r scratchStart en Batch (proj1 Map)scratch_word(N.le_refl _)Heap).
- intros b be p s f actual bd als art At Called Summary Enter.
pose proof(act_reached isW1 _ _ _ _ _ _ At)as AtSite.
pose proof(path_code _ _ (proj1 Map) _ _ AtSite)as Cs.
pose proof(activation_calls_sound isW1 (Qz13ba.bodyof r)en
(rootS r)standard_precompile_helper b be p s f actual (proj1 Map)
(proj1(forallb_forall _ _)batch1_call_check r Batch)At Called Summary)as Standard.
pose proof(portable_precompile_keeps_active caller r args _ ls rt ev Code Name Entry Active _ _ AtSite)
as Current.
destruct(closed_wcall r scratchStart en Batch (proj1 Map)scratch_word(N.le_refl _)Heap
b be p s f actual At Called Summary)as(rs & Need & Fits).
exact(standard_helper_observed_cell s f actual bd als art ev a rs
Cs Standard Enter Current Record Above Outside Need Fits).
Qed.




Theorem initialized_batch4_whole_frame_observed input ctxt initial k site caller args ls rt ev a:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
reached Qz15.entry_call (set_clock k initial)site caller ->
calls_here site b2R args ->
Qz1d0.entry_call caller b2R args(Qz13ba.bodyof b2R)ls rt ->
FLOOKUP(globals caller)(strlit "ev")=Some(ValWord ev) ->
frame_record ev ->scratchStart<=w2n a ->
precompile_observed_cell ev a ->
invocation_cell_post a caller(Qz13ba.bodyof b2R)ls.
Proof.
intros Decls Visit Here Entry Active Record Above Outside.
assert(Name:portable_precompile b2R=true)by(vm_compute;reflexivity).
set(en:=set_locals ls(dec_clock caller)).
destruct(initialized_precompile_entry_layout input ctxt initial k site caller b2R args
(Qz13ba.bodyof b2R)ls rt Decls Visit Name Here Entry)
as(Map & Room & _ & _ & Heap).
assert(Code:code caller=guest_table)by exact(proj1 Map).
refine(portable_precompile_observed_cell isW3 caller b2R args _ ls rt ev a Code Name Entry
Active Record Above Outside _ _ _).
- exact(actI_store isW3 wreq3 b2sp inB statT b2isp scratchStart(Qz13ba.bodyof b2R)en
[] [] (proj1 Map)scratch_word(N.le_refl _)Heap(proj1 b2_ok)
(b4_HG scratchStart en (proj1 Map)Room)(okH4 _ _)(sok4 _)b4_fall).
- exact(closed4_byte scratchStart en (proj1 Map)scratch_word(N.le_refl _)Heap Room).
- intros b be p s f actual bd als art At Called Summary Enter.
pose proof(act_reached isW3 _ _ _ _ _ _ At)as AtSite.
pose proof(path_code _ _ (proj1 Map) _ _ AtSite)as Cs.
pose proof(activation_calls_sound isW3 (Qz13ba.bodyof b2R)en
b2S standard_precompile_helper b be p s f actual (proj1 Map)
batch4_call_check At Called Summary)as Standard.
pose proof(portable_precompile_keeps_active caller b2R args _ ls rt ev Code Name Entry Active _ _ AtSite)
as Current.
destruct(closed4_wcall scratchStart en (proj1 Map)scratch_word(N.le_refl _)Heap Room
b be p s f actual At Called Summary)as(rs & Need & Fits).
unfold wreq3 in Need.
assert(NotSHA:bool_decide(f=strlit "sha256")=false).
{ apply Bool.not_true_iff_false;intro Same;apply bool_decide_spec in Same;
subst f;discriminate Standard. }
assert(NotRMD:bool_decide(f=strlit "ripemd160")=false).
{ apply Bool.not_true_iff_false;intro Same;apply bool_decide_spec in Same;
subst f;discriminate Standard. }
rewrite NotSHA,NotRMD in Need.
exact(standard_helper_observed_cell s f actual bd als art ev a rs
Cs Standard Enter Current Record Above Outside Need Fits).
Qed.
End Qz1b89.

Module Qz1b8a.
Import Base Classical.
Import words.
Import finite_map.
Import list.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import SourceSemantics Parameters.
Import Qz13ba Qz13c0 Qz1264 Qz1257 Qz16da Qz16b1 Qz16af Qz16d2 Qz1265 Qz45e Qz45d Qz428 Qz426 Qz424 Qz422 Qz11 Qz257 Qz1d0 Qz1dd Qz30f Qz15 Qzf Qzd Qz1e Qz3c6.

Open Scope N_scope.
Local Opaque evaluate.

Local Definition recovery_keccak_length(args:list(exp 64)):bool:=
match nth_error args 1 with
|Some(Const size)=>bool_decide(size=n2w 64)
|_=>false
end.

Local Example signature_keccak_arguments:
forallb(fun r=>checked_activation_arguments isW1 (Qz13ba.bodyof r)(rootS r)
(strlit "keccak256")recovery_keccak_length)closed2=true.
Proof. vm_compute;reflexivity. Qed.

Local Example signature_keccak_keys:
forallb(fun r=>keeps_key(strlit "keccak_st")after_keccak_init(Qz13ba.bodyof r) &&
keeps_key(strlit "keccak_pad")after_keccak_init(Qz13ba.bodyof r))closed2=true.
Proof. vm_compute;reflexivity. Qed.

Local Example observed_keccak_decl:
FLOOKUP guest_table(strlit "keccak256")=
Some([(strlit "p",One);(strlit "n",One);(strlit "out",One)],
(function_body guestFn_keccak256,One)).
Proof. vm_compute;reflexivity. Qed.

Local Lemma batch2_portable r:In r closed2 ->portable_precompile r=true.
Proof. cbn[closed2 map In];intros[<-|[<-|[]]];vm_compute;reflexivity. Qed.

Local Opaque guest_table.

Theorem initialized_signature_keccak_keeps_assertion input ctxt initial k site caller r args ls rt:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
reached Qz15.entry_call (set_clock k initial)site caller ->
In r closed2 ->calls_here site r args ->
Qz1d0.entry_call caller r args(Qz13ba.bodyof r)ls rt ->
let en:=set_locals ls(dec_clock caller)in
forall b entry p s actual bd actual_ls actual_rt ret t,
act isW1(Qz13ba.bodyof r)en b entry p s ->
calls_here p(strlit "keccak256")actual ->
Qz1d0.entry_call s(strlit "keccak256")actual bd actual_ls actual_rt ->
evaluate(bd,set_locals actual_ls(dec_clock s))=(Some(panSem.Return ret),t) ->
forall frame, (forall a,cells frame a ->scratchStart<=w2n a) ->
holds frame(memory s) ->holds frame(memory t).
Proof.
intros Decls Visit Batch Here Enter en b entry p s actual bd als art ret t
At Call EnterHash Return frame Above Own.
pose proof(batch2_portable r Batch)as Name.
assert(Mark:portable_precompile_call site=true).
{ destruct site;cbn[calls_here]in Here;try contradiction;destruct Here as[-> _];exact Name. }
destruct(initialized_precompile_entry_layout input ctxt initial k site caller r args
(Qz13ba.bodyof r)ls rt Decls Visit Name Here Enter)
as(Map & Rooms & _ & _ & Alloc).
assert(Code:code en=guest_table)by exact(proj1 Map).
assert(Hd:scratchStart<dimword 64)by(vm_compute;reflexivity).
pose proof(act_reached isW1 _ _ _ _ _ _ At)as Path.
pose proof(path_code _ _ Code _ _ Path)as SiteCode.
destruct(closed2_wcall r scratchStart en Batch Code Hd (N.le_refl _) Alloc Rooms
b entry p s(strlit "keccak256") actual At Call eq_refl)as(rs & Need & Room).
pose proof(proj1(forallb_forall _ _)signature_keccak_arguments r Batch)as Checked.
pose proof(activation_arguments_sound isW1(Qz13ba.bodyof r)en(rootS r)
(strlit "keccak256")recovery_keccak_length b entry p s actual Code Checked At Call)as ExactLength.
destruct actual as[|source[|length[|dest[|extra more]]]];try discriminate Need.
change(Some[(dest,32)]=Some rs)in Need;injection Need as <-.
change((match length with Const w=>bool_decide(w=n2w 64)|_=>false end)=true)in ExactLength.
destruct length;try discriminate ExactLength.
apply bool_decide_spec in ExactLength;subst.
destruct(checked_scalar_call_argument s(strlit "keccak256")[source;Const(n2w 64);dest]
bd als art _ _ _ 2%nat(strlit "out")dest SiteCode EnterHash observed_keccak_decl eq_refl eq_refl)
as(out & -> & EvalOut & Out).
destruct(checked_scalar_call_argument s(strlit "keccak256")[source;Const(n2w 64);dest]
_ als art _ _ _ 1%nat(strlit "n")(Const(n2w 64))SiteCode EnterHash observed_keccak_decl eq_refl eq_refl)
as(n & _ & EvalLen & Len).
change(Some(ValWord(n2w 64:word 64))=Some(ValWord n))in EvalLen;injection EvalLen as <-.
pose proof(Room dest 32 out(or_introl eq_refl)EvalOut)as OutRoom.
destruct(initialized_precompile_heap_and_sponge input ctxt initial k site caller Decls Visit Mark)
as(_ & StatePtr & PadPtr & AlignState & AlignPad & StateRoom & PadRoom).
pose proof(proj1(forallb_forall _ _)signature_keccak_keys r Batch)as Keeps.
apply andb_true_iff in Keeps as(KeepState & KeepPad).
destruct(proj1(andb_true_iff _ _)checked_scratch_keys)as(ClosedState & ClosedPad).
pose proof(proj2(reached_keeps_key _ _ ClosedState _ en _ _ Code KeepState Path))as StateAt.
pose proof(proj2(reached_keeps_key _ _ ClosedPad _ en _ _ Code KeepPad Path))as PadAt.
change(FLOOKUP(globals s)(strlit "keccak_st")=FLOOKUP(globals caller)(strlit "keccak_st"))in StateAt.
change(FLOOKUP(globals s)(strlit "keccak_pad")=FLOOKUP(globals caller)(strlit "keccak_pad"))in PadAt.
rewrite StatePtr in StateAt;rewrite PadPtr in PadAt.
assert(Front:w2n sponge_frontier<=scratchStart)by(vm_compute;discriminate).
assert(Fits:hash_permissions frame sponge_state_address sponge_pad_address out).
{ repeat split;intros a Cell [Hit _];specialize(Above a Cell);lia. }
exact(keccak256_preserves_frame (set_locals als(dec_clock s)) t
sponge_state_address sponge_pad_address out 64 ret SiteCode StateAt PadAt Out Len
ltac:(vm_compute;reflexivity) AlignState AlignPad ltac:(lia) ltac:(lia) ltac:(lia)
Return frame Fits Own).
Qed.
End Qz1b8a.

Module Qz1b8b.
Import Qz16d1.
Import Base Classical.
Import words.
Import finite_map.
Import list.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import SourceSemantics Parameters.
Import Qz13c0 Qz13ba Qz1264 Qz1257 Qz16da Qz16af Qz1259 Qz16cc Qz16d0 Qz16d2 Qz16ca Qz136 Qz1b8a Qz13c1 Qz125c Qz248 Qz1e3 Qz959 Qz95a Qz15 Qz1d0 Qz30f Qz1dd Qzf Qzd Qz1e Qz3c6 Qzef6 Qz255 Qzfe8 SiteEm.

Open Scope N_scope.
Local Opaque evaluate.

Local Definition division_callers f:=memb f(strlit "divmnu"::dvC).
Local Definition byte_store (p:prog 64):bool:=match p with StoreByte _ _=>true|_=>false end.
Local Example division_without_bytes:
forallb(excluded_entry byte_store division_callers)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.

Local Definition signature_helper f:=standard_precompile_helper f ||
bool_decide(f=strlit "divmnu") || bool_decide(f=strlit "keccak256").
Local Example signature_helpers_checked:
forallb(fun r=>checked_activation_calls isW1 (Qz13ba.bodyof r)(rootS r)
signature_helper)closed2=true.
Proof. vm_compute;reflexivity. Qed.

Local Lemma batch2_portable r:In r closed2 ->portable_precompile r=true.
Proof. cbn[closed2 map In];intros[<-|[<-|[]]];vm_compute;reflexivity. Qed.
Local Example scratch_word:scratchStart<dimword 64.
Proof. vm_compute;reflexivity. Qed.

Local Strategy opaque [rootS].
Local Opaque guest_table.

Theorem initialized_batch2_whole_frame_observed input ctxt initial k site caller r args ls rt ev a:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
reached Qz15.entry_call (set_clock k initial)site caller ->
In r closed2 ->calls_here site r args ->
Qz1d0.entry_call caller r args(Qz13ba.bodyof r)ls rt ->
FLOOKUP(globals caller)(strlit "ev")=Some(ValWord ev) ->
frame_record ev ->scratchStart<=w2n a ->
precompile_observed_cell ev a ->
invocation_cell_post a caller(Qz13ba.bodyof r)ls.
Proof.
intros Decls Visit Batch Here Entry Active Record Above Outside.
pose proof(batch2_portable r Batch)as Name.
set(en:=set_locals ls(dec_clock caller)).
destruct(initialized_precompile_entry_layout input ctxt initial k site caller r args
(Qz13ba.bodyof r)ls rt Decls Visit Name Here Entry)
as(Map & Room & _ & _ & Heap).
assert(Code:code caller=guest_table)by exact(proj1 Map).
refine(portable_precompile_observed_cell isW1 caller r args _ ls rt ev a Code Name Entry Active
Record Above Outside _ _ _).
- exact(act_store isW1 wreq1 spT _ statT scratchStart (Qz13ba.bodyof r)en [] []
(proj1 Map)scratch_word(N.le_refl _)Heap(c2_chk r Batch)
(c2_HG r scratchStart en Batch (proj1 Map)Room)(okH2 _ _)(sok2 _)(c2_fall r Batch)).
- exact(closed2_byte r scratchStart en Batch (proj1 Map)scratch_word(N.le_refl _)Heap Room).
- intros b be p s f actual bd als art At Called Summary Enter.
pose proof(act_reached isW1 _ _ _ _ _ _ At)as AtSite.
pose proof(path_code _ _ (proj1 Map) _ _ AtSite)as Cs.
pose proof(activation_calls_sound isW1 (Qz13ba.bodyof r)en (rootS r)
signature_helper b be p s f actual (proj1 Map)
(proj1(forallb_forall _ _)signature_helpers_checked r Batch)At Called Summary)as Checked.
unfold signature_helper in Checked;repeat rewrite orb_true_iff in Checked.
destruct Checked as[[Standard|Div]|Hash].
+ pose proof(portable_precompile_keeps_active caller r args _ ls rt ev Code Name Entry Active _ _ AtSite)
as Current.
destruct(closed2_wcall r scratchStart en Batch (proj1 Map)scratch_word(N.le_refl _)Heap Room
b be p s f actual At Called Summary)as(rs & Need & Fits).
exact(standard_helper_observed_cell s f actual bd als art ev a rs
Cs Standard Enter Current Record Above Outside Need Fits).
+ apply bool_decide_spec in Div;subst f.
apply(invocation_cell_from_stores s _ actual bd als art a Cs Enter).
split.
* intros de dv u dst v AtWrite Address Value.
destruct(ev_offset de)as[offset|]eqn:Place.
-- assert(Descendant:reached(Qz13ba.bodyof r)en(Store de dv)u).
{ eapply reached_trans;[|exact AtWrite].
eapply reached_child;[exact AtSite|exact(call_child p s _ actual bd als art Called Enter)]. }
exact(precompile_observed_store caller u r args _ ls rt de dv offset dst v ev a
Code Name Entry Active Descendant Record Outside Place Address Value).
-- apply misses_below.
pose proof(closed2_divmnu_stores r scratchStart en Batch (proj1 Map)scratch_word
(N.le_refl _)Heap Room Map b be p s actual bd als art de dv u dst v At Called Enter
AtWrite Place Address Value)as Bound.
exact(N.le_trans _ _ _ Bound Above).
* intros de dv u dst AtWrite _.
assert(Safe:excludes_site byte_store division_callers bd=true).
{ exact(excluded_body _ _ division_without_bytes _ _ _ _ _ _ Cs Enter eq_refl). }
pose proof(excluded_reach _ _ division_without_bytes bd(set_locals als(dec_clock s))
_ _ Cs Safe AtWrite)as Impossible.
discriminate Impossible.
+ apply bool_decide_spec in Hash;subst f;intros o t Run Flow.
destruct(quiet_call_finishes_as_return s t (strlit "keccak256") actual bd als art o Cs
ltac:(vm_compute;reflexivity)Enter Run Flow)as(ret & ->).
assert(Own:holds(word_points_to a(memory s a))(memory s))by reflexivity.
assert(Fits:forall addr,cells(word_points_to a(memory s a))addr ->scratchStart<=w2n addr).
{ intros addr Eq;change(addr=a)in Eq;subst;exact Above. }
exact(initialized_signature_keccak_keeps_assertion input ctxt initial k site caller r args ls rt
Decls Visit Batch Here Entry b be p s actual bd als art ret t At Called Enter Run
(word_points_to a(memory s a))Fits Own).
Qed.
End Qz1b8b.

Module Qz1b8c.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import list.
Import extra.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qz1da Qz9d Qzc4 Qz2c1 Qz428 Qz9b Qz432 Qz1259 Qz1257 Qz257 ProtectedGlobal Qz30b Qzf Qzd Qz1d0 Qz466.

Open Scope N_scope.
Local Opaque evaluate guest_table.

Definition bn_workspace_globals (g:fmap mlstring(panSem.v 64)):Prop:=
exists gamma exponents,
FLOOKUP g(strlit "bn_gamma")=Some(ValWord gamma) /\
FLOOKUP g(strlit "bn_expw")=Some(ValWord exponents) /\
gamma<>n2w 0 /\w2n gamma+384<=scratchStart /\w2n exponents+352<=scratchStart.

Definition bn_workspace_rooms {F}(s:state 64 F):Prop:=bn_workspace_globals(globals s).
Definition bn_keys:=[strlit "bn_gamma";strlit "bn_expw"].

Definition bn_workspace_spans:renv:=[(strlit "bn_gamma",384);(strlit "bn_expw",352)].

Local Abbreviation bn_initializer:=(function_body guestFn_bn254_init).
Local Definition bn_loaded_guard:exp 64:=
Cmp NotEqual (Var Global(strlit "bn_gamma")) (Const(n2w 0)).
Local Definition bn_loaded_check:prog 64:=If bn_loaded_guard (panLang.Return(Const(n2w 0))) panLang.Skip.

Local Definition alloc_product key left right:prog 64:=
Call(Some(Some(Global,key),None))(strlit "alloc")[Panop Mul[Const(n2w left);Const(n2w right)]].
Local Definition make_gamma:=alloc_product(strlit "bn_gamma")6 64.
Local Definition make_exponents:=alloc_product(strlit "bn_expw")44 8.
Local Definition after_gamma_alloc:prog 64:=
match bn_initializer with Seq _ (Seq _ tail)=>tail|_=>panLang.Skip end.
Local Definition exponent_scope:=after_stores 12 after_gamma_alloc.
Local Definition after_exponent_alloc:prog 64:=
match exponent_scope with Seq _ tail=>tail|_=>panLang.Skip end.
Local Example bn_initializer_shape:
bn_initializer=Seq bn_loaded_check(Seq make_gamma after_gamma_alloc) /\
exponent_scope=Seq make_exponents after_exponent_alloc.
Proof. split;reflexivity. Qed.

Local Lemma gamma_test_value {F}(s:state 64 F) gamma:
FLOOKUP(globals s)(strlit "bn_gamma")=Some(ValWord gamma) ->
eval s bn_loaded_guard=Some(ValWord(if bool_decide(gamma=n2w 0)then n2w 0 else n2w 1)).
Proof.
intro Pointer;unfold bn_loaded_guard;cbn[eval];rewrite Pointer.
change(Some(ValWord((if negb(bool_decide(gamma=n2w 0))then n2w 1 else n2w 0):word 64))=
Some(ValWord(if bool_decide(gamma=n2w 0)then n2w 0 else n2w 1))).
destruct(bool_decide(gamma=n2w 0));reflexivity.
Qed.

Local Lemma loaded_check_returns {F}(s:state 64 F) gamma:
FLOOKUP(globals s)(strlit "bn_gamma")=Some(ValWord gamma) ->gamma<>n2w 0 ->
evaluate(bn_loaded_check,s)=(Some(panSem.Return(ValWord(n2w 0))),empty_locals s).
Proof.
intros Pointer Nonzero.
rewrite(evaluate_eqn bn_loaded_check);cbn[bn_loaded_check evaluate_body].
rewrite(gamma_test_value s gamma Pointer).
destruct(bool_decide(gamma=n2w 0))eqn:Test;
[apply bool_decide_spec in Test;contradiction|].
cbn[ValWord].
change(negb(bool_decide((n2w 1:word 64)=n2w 0)))with true.
rewrite(evaluate_eqn(panLang.Return _));cbn[evaluate_body eval];reflexivity.
Qed.

Theorem initialized_bn254_guard_returns {F}(s:state 64 F) gamma:
FLOOKUP(globals s)(strlit "bn_gamma")=Some(ValWord gamma) ->gamma<>n2w 0 ->
evaluate(bn_initializer,s)=(Some(panSem.Return(ValWord(n2w 0))),empty_locals s).
Proof.
intros Pointer Nonzero.
rewrite(proj1 bn_initializer_shape),evaluate_eqn;cbn[evaluate_body];rewrite fix_clock_evaluate.
rewrite(loaded_check_returns s gamma Pointer Nonzero);reflexivity.
Qed.

Local Lemma same_global_allocation {F}(s:state 64 F) key e n:
eval s e=Some(ValWord(n2w n)) ->
evaluate(Call(Some(Some(Global,key),None))(strlit "alloc")[e],s)=
evaluate(allocate_global_bytes key n,s).
Proof.
intro Exact;unfold allocate_global_bytes.
rewrite(evaluate_eqn(Call(Some(Some(Global,key),None))(strlit "alloc")[e])).
rewrite(evaluate_eqn(Call(Some(Some(Global,key),None))(strlit "alloc")[Const(n2w n)])).
cbn[evaluate_body OPT_MMAP];rewrite Exact;reflexivity.
Qed.

Local Lemma prefix_stores_keep_globals {F} n p(s t:state 64 F) ret:
evaluate(p,s)=(Some(panSem.Return ret),t) ->
exists en,globals en=globals s /\code en=code s /\
evaluate(after_stores n p,en)=(Some(panSem.Return ret),t).
Proof.
revert p s;induction n as[|n IH];intros p s Run;[exists s;auto|].
destruct p;try(exists s;split;[reflexivity|split;[reflexivity|exact Run]]).
destruct p1;try(exists s;split;[reflexivity|split;[reflexivity|exact Run]]).
destruct(return_after_store _ _ _ _ _ _ Run)as(u & Write & Tail).
destruct(IH _ _ Tail)as(en & Globals & Code & Rest).
exists en;split;[rewrite Globals;exact(proj2(store_keeps_bindings _ _ _ _ Write))|].
split;[rewrite Code;exact(evaluate_code_invariant _ _ _ _ Write)|exact Rest].
Qed.

Theorem bn254_init_installs_workspaces {F}(s t:state 64 F)hp ret:
code s=guest_table ->
FLOOKUP(globals s)(strlit "bn_gamma")=Some(ValWord(n2w 0)) ->
FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->
sourceBase<=w2n hp<=w2n heap_limit ->
evaluate(bn_initializer,s)=(Some(panSem.Return ret),t) ->
bn_workspace_rooms t.
Proof.
intros Code Zero Heap (Low & High) Run.
rewrite(proj1 bn_initializer_shape),evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
rewrite(evaluate_eqn bn_loaded_check)in Run;cbn[bn_loaded_check evaluate_body]in Run.
rewrite(gamma_test_value s (n2w 0) Zero)in Run.
cbn[ValWord]in Run.
change(negb(bool_decide((n2w 0:word 64)=n2w 0)))with false in Run.
rewrite(evaluate_eqn panLang.Skip)in Run;cbn[evaluate_body]in Run.
destruct(returning_sequence make_gamma after_gamma_alloc s t ret eq_refl Run)as(u & GAllocate & Gamma).
unfold make_gamma,alloc_product in GAllocate;
rewrite(same_global_allocation s (strlit "bn_gamma") (Panop Mul[Const(n2w 6);Const(n2w 64)]) 384 eq_refl)in GAllocate.
destruct(allocate_global_layout s u(strlit "bn_gamma")384 hp Code Heap High
ltac:(vm_compute;reflexivity)GAllocate)as(Grow & NextLimit & _ & GGlobals).
set(next:=heap_next hp(n2w 384))in *.
destruct(prefix_stores_keep_globals 12 after_gamma_alloc u t ret Gamma)as(v & Before & CodeBefore & Exp).
change(evaluate(exponent_scope,v)=(Some(panSem.Return ret),t))in Exp.
rewrite(proj2 bn_initializer_shape)in Exp.
destruct(returning_sequence make_exponents after_exponent_alloc v t ret eq_refl Exp)as(w & EAllocate & End).
unfold make_exponents,alloc_product in EAllocate;
rewrite(same_global_allocation v (strlit "bn_expw") (Panop Mul[Const(n2w 44);Const(n2w 8)]) 352 eq_refl)in EAllocate.
assert(Cv:code v=guest_table).
{ rewrite CodeBefore,(evaluate_code_invariant _ _ _ _ GAllocate);exact Code. }
assert(NextHeap:FLOOKUP(globals v)(strlit "heap_ptr")=Some(ValWord next)).
{ rewrite Before,GGlobals,!FLOOKUP_UPDATE;reflexivity. }
destruct(allocate_global_layout v w(strlit "bn_expw")352 next Cv NextHeap NextLimit
ltac:(vm_compute;reflexivity)EAllocate)as(ExpRoom & ExpLimit & _ & ExpGlobals).
assert(Cw:code w=guest_table)by(rewrite(evaluate_code_invariant _ _ _ _ EAllocate);exact Cv).
assert(GammaAfter:FLOOKUP(globals t)(strlit "bn_gamma")=FLOOKUP(globals w)(strlit "bn_gamma")).
{ exact(run_keeps_key _ _ (no_callees_checked _) (after_exponent_alloc,w) Cw
ltac:(vm_compute;reflexivity) _ _ End). }
assert(ExpAfter:FLOOKUP(globals t)(strlit "bn_expw")=FLOOKUP(globals w)(strlit "bn_expw")).
{ exact(run_keeps_key _ _ (no_callees_checked _) (after_exponent_alloc,w) Cw
ltac:(vm_compute;reflexivity) _ _ End). }
exists hp,next;split.
- rewrite GammaAfter,ExpGlobals,Before,GGlobals,!FLOOKUP_UPDATE;reflexivity.
- split;[rewrite ExpAfter,ExpGlobals,!FLOOKUP_UPDATE;reflexivity|].
change(w2n heap_limit)with scratchStart in *.
split.
+ intro Empty;rewrite Empty in Low.
exact(Low eq_refl).
+ exact(conj(N.le_trans _ _ _ Grow NextLimit)(N.le_trans _ _ _ ExpRoom ExpLimit)).
Qed.

Lemma bn_guarded_child {F}(s:state 64 F)p t:
bn_workspace_rooms s ->child_run bn_initializer s p t ->
local_global_check bn_keys p /\bn_workspace_rooms t.
Proof.
intros Live Step;pose proof Live as(gamma & exponents & G & E & NZ & B & C).
rewrite(proj1 bn_initializer_shape)in Step;inversion Step;subst.
- split;[|exact Live].
intros key Member;reflexivity.
- match goal with Run:evaluate(bn_loaded_check,s)=(None,_)|-_=>
rewrite(loaded_check_returns s gamma G NZ)in Run;discriminate Run end.
Qed.
End Qz1b8c.

Module Qz1b8d.
Import Base.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem.
Import Qz257 Qz466 Qz256 Qz30a Qz1d0 Qz30f Qz1dd Qzf Qz1029.

Open Scope N_scope.

Section GuardedGlobals.
Context {F : Type} (keys : list mlstring) (valid : fmap mlstring (panSem.v 64) -> Prop).
Hypothesis agrees : forall g h,
(forall k, List.In k keys -> FLOOKUP h k = FLOOKUP g k) -> valid g -> valid h.

Variable guarded : prog 64 -> Prop.
Hypothesis guarded_return : forall p (s : state 64 F),
guarded p -> global_post valid 0 p s.
Hypothesis guarded_child : forall p (s : state 64 F) q u,
guarded p -> valid (globals s) -> child_run p s q u ->
local_global_check keys q /\ valid (globals u).
Hypothesis checked_entry : forall (s : state 64 F) f args body ls rt,
code s=guest_table -> Qz1d0.entry_call s f args body ls rt ->
guarded body \/ local_global_check keys body.

Local Definition screened p := guarded p \/ local_global_check keys p.
Local Opaque evaluate guest_table.

Local Lemma checked_local_child p (s : state 64 F) q u :
local_global_check keys p -> lchild p s q u -> local_global_check keys q.
Proof.
intros Checked Step key Member.
specialize(Checked key Member).
destruct Step;try exact Checked;cbn[keeps_key]in Checked.
all:try(apply Bool.andb_true_iff in Checked as[A B];try assumption).
- destruct(negb _);assumption.
- apply Bool.andb_true_iff in B;tauto.
Qed.

Local Lemma checked_child p (s : state 64 F) q u :
code s=guest_table -> local_global_check keys p -> child_run p s q u -> screened q.
Proof.
intros Code Check Step.
destruct(child_cases p s q u Step)as[Local|(f & args & ls & rt & _ & Entry & ->)].
- right;exact(checked_local_child p s q u Check Local).
- exact(checked_entry s f args q ls rt Code Entry).
Qed.

Local Lemma screened_post (x : prog 64 * state 64 F) :
code (snd x)=guest_table -> screened (fst x) -> global_post valid 0 (fst x) (snd x).
Proof.
induction x as[[p s] IH] using(well_founded_induction eval_lt_wf).
cbn[fst snd];intros Code [Guard|Check];[exact(guarded_return p s Guard)|].
refine(global_step_post keys valid agrees 0 p s Code Check _).
intros q u Step.
assert(Cu:code u=guest_table).
{ exact(path_code p s Code q u(reached_child _ _ _ _ _ _ (reached_root p s) Step)). }
exact(IH(q,u)(child_decreases _ _ _ _ Step)Cu(checked_child p s q u Code Check Step)).
Qed.

Theorem guarded_globals_at_sites root (start : state 64 F) :
code start=guest_table -> local_global_check keys root -> valid (globals start) ->
forall p s, reached root start p s -> valid (globals s).
Proof.
intros Code Check First p s Route.
assert(Each : screened p /\ valid(globals s)).
{ induction Route as[|a en b out Route [Safe Live] Step].
- exact(conj(or_intror Check)First).
- destruct Safe as[Guard|Safe].
+ destruct(guarded_child a en b out Guard Live Step)as[CheckB LiveB].
exact(conj(or_intror CheckB)LiveB).
+ assert(Ce:code en=guest_table)by exact(path_code _ _ Code _ _ Route).
split;[exact(checked_child a en b out Ce Safe Step)|].
assert(Post:forall q u,child_run a en q u ->global_post valid 0 q u).
{ intros q u Edge.
pose proof(path_code _ _ Code _ _ (reached_child _ _ _ _ _ _ Route Edge))as Cu.
exact(screened_post(q,u)Cu(checked_child a en q u Ce Safe Edge)). }
destruct Step;try exact Live.
* exact(Post _ _ (seq_left_run _ _ _) _ _ H Logic.I (N.le_0_l _) Live).
* exact(Post _ _ (while_body_run _ _ _ _ H H0 H1) _ _ H2
ltac:(destruct H3 as[->| ->];exact Logic.I) (N.le_0_l _) Live).
* exact(Post _ _ (called_run _ _ _ _ _ _ _ H) _ _ H0 Logic.I (N.le_0_l _) Live).
* exact(Post _ _ (bound_run _ _ _ _ _ _ _ _ _ H) _ _ H0 Logic.I (N.le_0_l _) Live). }
exact(proj2 Each).
Qed.
End GuardedGlobals.
End Qz1b8d.

Module Qz1b8e.
Import Base Classical.
Import words.
Import finite_map.
Import list.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz1b8c Qz1b8d Qz466 Qz257 Qz958 Qzf Qzd Qz1d0 Qz1dd Qz5d1 Qz16af Qz7a6 Qz45b Qz45c Qzed Qzaf Qz9b Qz1e Qz459 Qz462 Qze Qzc7 Qz1e2 Qz45f Qz15 Qz26 Qz1e3 Qz1257 Qz1259.

Open Scope N_scope.
Local Opaque evaluate.

Local Abbreviation init_body := (function_body guestFn_bn254_init).
Local Definition bn_init_name := strlit "bn254_init".

Local Definition checks_bn p :=
keeps_key (strlit "bn_gamma") (fun _=>true) p &&
keeps_key (strlit "bn_expw") (fun _=>true) p.
Local Definition checks_bn_entry (e:funname*(list(varname*shape)*(prog 64*shape))) :=
bool_decide(fst e=bn_init_name) || checks_bn(fst(snd(snd e))).
Local Example bn_entries_checked:
forallb checks_bn_entry (functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Local Example bn_init_decl:
FLOOKUP guest_table bn_init_name=Some([],(init_body,One)).
Proof. vm_compute;reflexivity. Qed.
Local Opaque guest_table.

Local Lemma checks_bn_sound p:checks_bn p=true ->local_global_check bn_keys p.
Proof.
unfold checks_bn,bn_keys;rewrite andb_true_iff;intros[A B] k [<-|[<-|[]]];assumption.
Qed.

Local Lemma bn_entry {F}(s:state 64 F) f args body ls rt:
code s=guest_table -> Qz1d0.entry_call s f args body ls rt ->
body=init_body \/local_global_check bn_keys body.
Proof.
intros Code (vs & Args & Lookup & Tick).
destruct(bool_decide(f=bn_init_name))eqn:IsInit.
- left;apply bool_decide_spec in IsInit;subst f.
exact(mapped_body _ _ _ _ _ _ _ _ _ Code bn_init_decl Lookup).
- right;unfold lookup_code in Lookup;rewrite Code in Lookup.
destruct(FLOOKUP guest_table f)as[[params[pc result_shape]]|]eqn:Decl;[|discriminate Lookup].
destruct(_&&_)%bool in Lookup;[injection Lookup as <- _ _|discriminate Lookup].
pose proof(proj1(forallb_forall _ _)bn_entries_checked _
(Qz958.guest_table_in _ _ Decl))as Check.
unfold checks_bn_entry in Check;cbn[fst snd]in Check;rewrite IsInit in Check.
exact(checks_bn_sound _ Check).
Qed.

Local Lemma bn_agrees g h:
(forall k,In k bn_keys ->FLOOKUP h k=FLOOKUP g k) ->
bn_workspace_globals g ->bn_workspace_globals h.
Proof.
intros Same(gamma & exponents & G & E & NZ & B & C).
exists gamma,exponents;rewrite (Same(strlit "bn_gamma")),(Same(strlit "bn_expw")) by (cbn[bn_keys In];auto).
exact(conj G(conj E(conj NZ(conj B C)))).
Qed.

Lemma bn_warm_return {F}(s:state 64 F):
bn_workspace_rooms s ->
evaluate(init_body,s)=(Some(panSem.Return(ValWord(n2w 0))),empty_locals s).
Proof.
intros(gamma & exponents & G & E & NZ & B & C).
exact(initialized_bn254_guard_returns s gamma G NZ).
Qed.

Theorem bn_workspaces_at_sites {F} p (s:state 64 F):
code s=guest_table ->checks_bn p=true ->bn_workspace_rooms s ->
forall q t,reached p s q t ->bn_workspace_rooms t.
Proof.
intros Code Check First.
refine(guarded_globals_at_sites bn_keys bn_workspace_globals bn_agrees
(fun body=>body=init_body) _ _ bn_entry p s Code(checks_bn_sound _ Check)First).
- intros body en -> r out Run _ _ Live.
rewrite(bn_warm_return en Live)in Run;injection Run as <- <-;exact Live.
- intros body en q out -> Live Step;exact(bn_guarded_child en q out Live Step).
Qed.

Local Definition before_bn_init := fst(split_sequence 7 main_body).
Local Definition after_mem_before_bn := fst(split_sequence 6 after_mem_init).
Local Definition bn_call :prog 64:=panLang.Call(Some(None,None))bn_init_name [].
Local Definition bn_runtime := snd(split_sequence 8 main_body).

Local Definition bn_cold_callees f:=fork_startup f && negb(bool_decide(f=bn_init_name)).
Local Example bn_cold_closed:
forallb(Qz257.entry_ok(strlit "bn_gamma")bn_cold_callees)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.

Local Example bn_startup_checked:
init_spine portable_precompile_call fork_startup 8 main_body=true /\
arena_check checkpoint_env after_mem_before_bn=true /\
keeps_key (strlit "bn_gamma") bn_cold_callees before_bn_init=true /\
checks_bn bn_runtime=true /\
declared_literal(strlit "bn_gamma")(n2w 0)false guestAst=true.
Proof.
vm_compute;repeat split;reflexivity.
Qed.
Local Opaque before_bn_init after_mem_before_bn bn_runtime.

Local Lemma none_sequence {F} a b (s t:state 64 F):
evaluate(Seq a b,s)=(None,t) ->
exists en,evaluate(a,s)=(None,en) /\evaluate(b,en)=(None,t).
Proof.
rewrite evaluate_eqn;cbn[evaluate_body];rewrite fix_clock_evaluate.
destruct(evaluate(a,s))as[[flow|]en]eqn:A;[discriminate|].
intro B;exists en;exact(conj eq_refl B).
Qed.

Local Transparent before_bn_init after_mem_before_bn.
Local Lemma returning_startup_bn {F}(s t:state 64 F):
mapped s ->base_addr s=n2w sourceBase ->
FLOOKUP(globals s)(strlit "bn_gamma")=Some(ValWord(n2w 0)) ->
evaluate(fst(split_sequence 8 main_body),s)=(None,t) ->
bn_workspace_rooms t.
Proof.
intros Map Base Zero Boot.
pose proof(split_sequence_evaluate 7(fst(split_sequence 8 main_body))s)as Split.
change(evaluate(fst(split_sequence 8 main_body),s)=
evaluate(Seq before_bn_init(Seq bn_call panLang.Skip),s))in Split.
rewrite Split in Boot.
destruct(none_sequence _ _ _ _ Boot)as(en & Prefix & Rest).
destruct(none_sequence _ _ _ _ Rest)as(done & Init & End).
rewrite(evaluate_eqn panLang.Skip)in End;injection End as <-.
pose proof(mapped_preserved _ _ _ _ Prefix Map)as At.
destruct bn_startup_checked as(_ & ArenaCheck & KeepGamma & _ & _).
assert(Gamma:FLOOKUP(globals en)(strlit "bn_gamma")=Some(ValWord(n2w 0))).
{ rewrite(run_keeps_key _ _ bn_cold_closed (before_bn_init,s) (proj1 Map) KeepGamma _ _ Prefix).
exact Zero. }
assert(Arenas:guest_arenas en).
{ change(evaluate(Seq first_initializer after_mem_before_bn,s)=(None,en))in Prefix.
destruct(none_sequence _ _ _ _ Prefix)as(mid & Mem & Tail).
exact(arena_check_sound checkpoint_env checkpoint_env_sound _ ArenaCheck
mid en None (mapped_preserved _ _ _ _ Mem Map)(first_initializer_arenas s mid Map Base Mem)Tail Logic.I). }
destruct Arenas as(hp & fp & sp & (Heap & _ & _) & (Low & High & _)).
destruct(ordinary_call_exit _ _ _ _ _ Init Logic.I)
as(vs & body & ls & sh & value & out & Args & Lookup & Return & _ & ->).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ (proj1 At) bn_init_decl Lookup)as ->.
exact(bn254_init_installs_workspaces (set_locals ls(dec_clock en)) out hp value
(proj1 At) Gamma Heap (conj Low High) Return).
Qed.

Local Transparent guest_table bn_runtime.
Theorem initialized_bn_workspaces input ctxt initial k site caller:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
reached Qz15.entry_call (set_clock k initial)site caller ->
portable_precompile_call site=true ->
forall p t,reached site caller p t ->bn_workspace_rooms t.
Proof.
intros Decls Visit Mark p t Tail.
set(start:=set_clock k initial)in *.
assert(Map:mapped start).
{ split.
- change(code initial=guest_table);unfold guest_table;exact(evaluate_decls_functions _ guestAst initial Decls).
- change(memaddrs initial=ordinaryDomain);exact(declaration_domain guestAst _ initial Decls). }
assert(Base:base_addr start=n2w sourceBase)by exact(Qz45f.declaration_base _ _ _ Decls).
destruct bn_startup_checked as(Spine & _ & _ & Safe & CheckZero).
assert(Zero:FLOOKUP(globals start)(strlit "bn_gamma")=Some(ValWord(n2w 0))).
{ exact(declared_literal_sound (strlit "bn_gamma")(n2w 0)guestAst _ initial false
(fun Bad=>False_rect _(Bool.diff_false_true Bad))Decls CheckZero). }
destruct(reach_first _ _ _ _ Visit)as[(<- & <-)|(body & used & Edge & Within)];[discriminate Mark|].
inversion Edge;subst.
lazymatch goal with E:Qz1d0.entry_call _ _ _ _ _ _|-_=>
destruct E as(vs & Args & Lookup & Tick);unfold lookup_code in Lookup;
rewrite(proj1 Map),entry_declaration in Lookup;
destruct(_ && _)%bool in Lookup;[injection Lookup as <- _ _|discriminate Lookup]
end.
lazymatch type of Within with reached _ ?entry _ _=>set(main:=entry)in * end.
destruct(skipped_init_spine portable_precompile_call fork_startup 8 main_body main site caller
(proj1 portable_precompiles_after_startup)(proj1 Map)Spine Mark Within)
as(ready & Boot & At).
change(reached bn_runtime ready site caller)in At.
pose proof(returning_startup_bn main ready Map Base Zero Boot)as Rooms.
pose proof(mapped_preserved _ _ _ _ Boot (Map:mapped main))as Ready.
exact(bn_workspaces_at_sites bn_runtime ready (proj1 Ready)Safe Rooms p t
(reached_trans _ _ _ _ _ _ At Tail)).
Qed.

Lemma bn_workspace_okG {F}(s:state 64 F):
bn_workspace_rooms s ->okG scratchStart bn_workspace_spans s.
Proof.
intros(gamma & exponents & G & E & NZ & B & C) key size ptr Member Bind.
cbn[bn_workspace_spans In]in Member;destruct Member as[Eq|[Eq|[]]];
injection Eq as <- <-.
- rewrite G in Bind;injection Bind as <-;exact B.
- rewrite E in Bind;injection Bind as <-;exact C.
Qed.
End Qz1b8e.

Module Qz1b8f.
Import Base.
Import words.
Import list.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import SourceSemantics Parameters.
Import Qz1b8c Qz1b8e Qz1b87 Qz16da Qz16af Qz1259 Qz1257 Qz13ba Qz15 Qz1d0 Qz1dd Qz30f Qzf Qzd Qz1e3 Qz1e Qz9b Qz1a0 Qz125c.

Open Scope N_scope.
Local Opaque evaluate guest_table.

Local Lemma batch5_portable r:In r closed5 ->portable_precompile r=true.
Proof. cbn[closed5 map In];intros[<-|[<-|[<-|[]]]];vm_compute;reflexivity. Qed.

Local Example batch5_keeps_statics:
forallb(fun r=>root_keeps(Qz13ba.bodyof r))closed5=true.
Proof. vm_compute;reflexivity. Qed.

Theorem initialized_batch5_layout input ctxt initial k site caller r args ls rt:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
reached Qz15.entry_call (set_clock k initial)site caller ->
In r closed5 ->calls_here site r args ->
Qz1d0.entry_call caller r args(Qz13ba.bodyof r)ls rt ->
let en:=set_locals ls(dec_clock caller)in
mapped en /\
(forall y sh args0 tail s,reached(Qz13ba.bodyof r)en(DecCall y sh(strlit "alloc")args0 tail)s ->
exists hp,heap_ptr_at s hp /\w2n hp<=scratchStart) /\
(forall p s,reached(Qz13ba.bodyof r)en p s ->
bn_workspace_rooms s /\okG scratchStart statB s).
Proof.
intros Decls Visit Batch Here Entry en.
pose proof(batch5_portable r Batch)as Name.
assert(Mark:portable_precompile_call site=true).
{ destruct site;cbn[calls_here]in Here;try contradiction;destruct Here as[-> _];exact Name. }
destruct(initialized_precompile_entry_layout input ctxt initial k site caller r args
(Qz13ba.bodyof r)ls rt Decls Visit Name Here Entry)
as(Map & Room & _ & _ & Heap).
refine(conj Map(conj Heap _)).
intros p s Route.
assert(FromCaller:reached site caller p s).
{ eapply reached_trans;[|exact Route].
eapply reached_child;[apply reached_root|exact(call_child site caller r args _ ls rt Here Entry)]. }
pose proof(initialized_bn_workspaces input ctxt initial k site caller Decls Visit Mark p s FromCaller)
as Bn.
split;[exact Bn|].
pose proof(okG_reached scratchStart (Qz13ba.bodyof r)en (proj1 Map)
(proj1(forallb_forall _ _)batch5_keeps_statics r Batch)Room p s Route)as Static.
pose proof(bn_workspace_okG s Bn)as Pairing.
change(okG scratchStart(statT++bn_workspace_spans)s).
intros key span base Member Value;apply in_app_or in Member as[InStatic|InPairing].
- exact(Static key span base InStatic Value).
- exact(Pairing key span base InPairing Value).
Qed.

Theorem initialized_bn_warm_call input ctxt initial k site caller p s args body ls rt r t:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
reached Qz15.entry_call (set_clock k initial)site caller ->
portable_precompile_call site=true ->
reached site caller p s ->calls_here p(strlit "bn254_init")args ->
code s=guest_table ->Qz1d0.entry_call s(strlit "bn254_init")args body ls rt ->
evaluate(body,set_locals ls(dec_clock s))=(r,t) ->memory t=memory s.
Proof.
intros Decls Visit Mark At Here Code Entry Run.
pose proof(reached_child _ _ _ _ _ _ At(call_child p s _ args body ls rt Here Entry))as Entered.
pose proof(initialized_bn_workspaces input ctxt initial k site caller
Decls Visit Mark body(set_locals ls(dec_clock s))Entered)as Warm.
pose proof(Qz125c.entry_body s _ args body ls rt Code Entry)as ->.
change(evaluate(function_body guestFn_bn254_init,set_locals ls(dec_clock s))=(r,t))in Run.
rewrite(bn_warm_return _ Warm)in Run;injection Run as <- <-;reflexivity.
Qed.
End Qz1b8f.

Module Qz1b90.
Import Qz16d1.
Import Base Classical.
Import words.
Import finite_map.
Import list.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import SourceSemantics Parameters.
Import Qz1b87 Qz13ba Qz16c5 Qz1264 Qz1257 Qz16ba Qz1b8f Qz16af Qz16cc Qz16cb Qz16d0 Qz16d2 Qz1265 Qz16ca Qz136 Qz15 Qz1d0 Qz30f Qz1dd Qzf Qzd Qz1e3 Qz1e Qzfe8 SiteEm.

Open Scope N_scope.
Local Opaque evaluate.

Local Definition pairing_helper f:=standard_precompile_helper f ||
bool_decide(f=strlit "bn254_init") || bool_decide(f=strlit "fq12_inv").
Local Example pairing_helpers_checked:
forallb(fun r=>checked_activation_calls isWB
(Qz13ba.bodyof r)nSB pairing_helper)closed5=true.
Proof. vm_compute;reflexivity. Qed.

Local Lemma batch5_portable r:In r closed5 ->portable_precompile r=true.
Proof. cbn[closed5 map In];intros[<-|[<-|[<-|[]]]];vm_compute;reflexivity. Qed.
Local Example scratch_word:scratchStart<dimword 64.
Proof. vm_compute;reflexivity. Qed.
Local Strategy opaque [nSB].
Local Opaque guest_table.

Local Lemma entered_equivalent_operands {F}(s:state 64 F) f args body ls rt rewrite_arg:
Qz1d0.entry_call s f args body ls rt ->
(forall e v,eval s e=Some v ->eval s(rewrite_arg e)=Some v) ->
Qz1d0.entry_call s f(map rewrite_arg args)body ls rt.
Proof.
intros(vs & Args & Lookup & Tick) Same.
exists vs;split;[|exact(conj Lookup Tick)].
clear Lookup Tick;revert vs Args;induction args as[|e args IH];intros vs Args;[exact Args|].
cbn[extra.OPT_MMAP map]in *.
destruct(eval s e)as[v|]eqn:Read;[|discriminate Args].
destruct(extra.OPT_MMAP(eval s)args)as[rest|]eqn:Reads;[|discriminate Args].
injection Args as <-;rewrite(Same _ _ Read),(IH _ eq_refl);reflexivity.
Qed.

Definition inverse_summary {F}(s:state 64 F) args body ls rt a:Prop:=
code s=guest_table -> Qz1d0.entry_call s(strlit "fq12_inv")args body ls rt ->
(exists dst src addr,args=[dst;src] /\eval s dst=Some(ValWord addr) /\
w2n addr+384<=scratchStart) ->
invocation_cell_post a s body ls.

Theorem initialized_batch5_whole_frame_observed input ctxt initial k site caller r args ls rt ev a:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
reached Qz15.entry_call (set_clock k initial)site caller ->
In r closed5 ->calls_here site r args ->
Qz1d0.entry_call caller r args(Qz13ba.bodyof r)ls rt ->
FLOOKUP(globals caller)(strlit "ev")=Some(ValWord ev) ->
frame_record ev ->scratchStart<=w2n a ->
precompile_observed_cell ev a ->
let en:=set_locals ls(dec_clock caller)in
(forall p s actual body als art,reached(Qz13ba.bodyof r)en p s ->
calls_here p(strlit "fq12_inv")actual ->inverse_summary s actual body als art a) ->
invocation_cell_post a caller(Qz13ba.bodyof r)ls.
Proof.
intros Decls Visit Batch Here Entry Active Record Above Outside en Inverse.
pose proof(batch5_portable r Batch)as Name.
assert(Mark:portable_precompile_call site=true).
{ destruct site;cbn[calls_here]in Here;try contradiction;destruct Here as[-> _];exact Name. }
destruct(initialized_batch5_layout input ctxt initial k site caller r args ls rt
Decls Visit Batch Here Entry)as(Map & Heap & Statics).
assert(Code:code caller=guest_table)by exact(proj1 Map).
assert(Room:forall p s,reached(Qz13ba.bodyof r)en p s ->okG scratchStart statB s)
by(intros p s At;exact(proj2(Statics p s At))).
refine(portable_precompile_observed_cell isWB caller r args _ ls rt ev a Code Name Entry Active
Record Above Outside _ _ _).
- exact(actA_store isWB wreqB nalts (fun g=>memb g nSB) statB scratchStart
(Qz13ba.bodyof r)en [] [] (proj1 Map)scratch_word(N.le_refl _)Heap
(b5_root r Batch)Room(okH5 _ _)(sok5 _)(b5_fall)).
- exact(closed5_byte r scratchStart en Batch (proj1 Map)scratch_word(N.le_refl _)Heap Room).
- intros b be p s f actual bd als art At Called Summary Enter.
pose proof(act_reached isWB _ _ _ _ _ _ At)as AtSite.
pose proof(path_code _ _ (proj1 Map) _ _ AtSite)as Cs.
pose proof(activation_calls_sound isWB (Qz13ba.bodyof r)en nSB
pairing_helper b be p s f actual (proj1 Map)
(proj1(forallb_forall _ _)pairing_helpers_checked r Batch)At Called Summary)as Checked.
unfold pairing_helper in Checked;repeat rewrite orb_true_iff in Checked.
destruct Checked as[[Standard|Init]|Invert].
+ pose proof(portable_precompile_keeps_active caller r args _ ls rt ev Code Name Entry Active _ _ AtSite)
as Current.
destruct(closed5_wcall r scratchStart en Batch (proj1 Map)scratch_word(N.le_refl _)Heap Room
b be p s f actual At Called Summary)as(ie & rs & _ & Need & Fits & Same).
assert(Ordinary:forall name,In name(map strlit["bn254_init";"fq12_inv";"sha256";"ripemd160"]) ->
bool_decide(f=name)=false).
{ intros name Member;apply Bool.not_true_iff_false;intro SameName.
apply bool_decide_spec in SameName;subst f;cbn[map In]in Member.
destruct Member as[<-|[<-|[<-|[<-|[]]]]];discriminate Standard. }
unfold wreqB,wreq3 in Need.
rewrite(Ordinary (strlit "bn254_init") ltac:(cbn[map In];auto)),
(Ordinary (strlit "fq12_inv") ltac:(cbn[map In];auto)),
(Ordinary (strlit "sha256") ltac:(cbn[map In];auto)),
(Ordinary (strlit "ripemd160") ltac:(cbn[map In];auto))in Need.
exact(standard_helper_observed_cell s f _ bd als art ev a rs Cs Standard
(entered_equivalent_operands s _ _ _ _ _ _ Enter Same)Current
Record Above Outside Need Fits).
+ apply bool_decide_spec in Init;subst f.
assert(ReachedInit:reached site caller p s).
{ eapply reached_trans;[|exact AtSite].
eapply reached_child;[apply reached_root|exact(call_child site caller r args _ ls rt Here Entry)]. }
intros flow out Run _.
exact(f_equal(fun m=>m a)(initialized_bn_warm_call input ctxt initial k site caller p s
actual bd als art flow out Decls Visit Mark ReachedInit Called Cs Enter Run)).
+ apply bool_decide_spec in Invert;subst f.
destruct(closed5_wcall r scratchStart en Batch (proj1 Map)scratch_word(N.le_refl _)Heap Room
b be p s(strlit "fq12_inv")actual At Called Summary)as(ie & rs & _ & Need & Fits & Same).
destruct actual as[|dst[|src[|extra more]]];try discriminate Need.
change(Some[(csub ie dst,384)]=Some rs)in Need;injection Need as <-.
refine(Inverse p s [dst;src] bd als art AtSite Called Cs Enter _).
assert(Declaration:FLOOKUP guest_table(strlit "fq12_inv")=
Some([(strlit "d",One);(strlit "a",One)],(function_body guestFn_fq12_inv,One))).
{ vm_compute;reflexivity. }
destruct(checked_scalar_call_argument s(strlit "fq12_inv")[dst;src]bd als art
_ _ _ 0%nat(strlit "d")dst Cs Enter Declaration eq_refl eq_refl)
as(addr & _ & Address & _).
exists dst,src,addr;split;[reflexivity|split;[exact Address|]].
exact(Fits(csub ie dst)384 addr(or_introl eq_refl)(Same _ _ Address)).
Qed.
End Qz1b90.

Module Qz1b91.
Import Base.
Import words.
Import finite_map.
Import list.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qz319 Qz318 Qzaf Qz1e Qzb Qzf Qzd Qz214 Qz170 Qz12c Qz2e6.

Open Scope N_scope.
Local Opaque evaluate.

Definition polynomial_room {F}(s:state 64 F) key:Prop:=
exists base,has_word s key base /\polynomial_region base.




Theorem polynomial_submul_keeps_high_cell {F}(s t:state 64 F) dst shift degree ret a:
code s=guest_table ->
has_word s(strlit "a")dst ->has_word s(strlit "s")(n2w shift) ->
has_word s(strlit "db")(n2w degree) ->shift+degree<13 ->
w2n dst+416<=scratchStart ->scratchStart<=w2n a ->
evaluate(function_body guestFn_fq_poly_submul,s)=(Some(panSem.Return ret),t) ->
memory t a=memory s a.
Proof.
intros Code A S D Fits Room Above Run.
refine(bounded_submul_preserves s t dst shift degree ret a Code A S D Fits _ Run).
intros i Index;unfold outside_slot;intros j Lane Eq.
apply(f_equal w2n)in Eq.
rewrite frame_address in Eq by (unfold scratchStart in Room;
change(dimword 64)with 18446744073709551616;lia).
lia.
Qed.

Import Qz218 Qz213 Qz22 Qz8e Qz9d Qz19d Qz505 Qza2 Qza1 Qzd5 Qz8a.

Local Ltac array_name := cbn[array_names map In];auto 8.

Theorem rotation_keeps_polynomial_rooms {F}(s t:state 64 F):
code s=guest_table ->
(forall key,In key array_names ->polynomial_room s key) ->
evaluate(rotate_after_division,s)=(None,t) ->
forall key,In key array_names ->polynomial_room t key.
Proof.
intros Code Rooms Run.
destruct(Rooms(strlit "r0")ltac:(array_name))as(a & R0 & A).
destruct(Rooms(strlit "r1")ltac:(array_name))as(b & R1 & B).
destruct(Rooms(strlit "s0")ltac:(array_name))as(x & S0 & X).
destruct(Rooms(strlit "s1")ltac:(array_name))as(y & S1 & Y).
destruct(Rooms(strlit "tmp")ltac:(array_name))as(tmp & Tmp & T).
destruct(Rooms(strlit "q")ltac:(array_name))as(q & Q & Qroom).
assert(Narrow:w2n tmp+416<dimword 64).
{ destruct T as(_ & Bound & _);unfold scratchStart in Bound.
change(dimword 64)with 18446744073709551616;lia. }
destruct(euclid_rotation_result s t a b x y tmp Code R0 R1 S0 S1 Tmp Narrow Run)
as(R0' & R1' & S0' & S1' & Tmp' & _).
assert(Q':has_word t(strlit "q")q).
{ unfold has_word;rewrite(framed_sound (strlit "q")rotate_after_division eq_refl _ _ _ Run Logic.I).
exact Q. }
cbn[array_names map In];intros key InArray.
destruct InArray as[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]].
- exists b;exact(conj R0' B).
- exists a;exact(conj R1' A).
- exists y;exact(conj S0' Y).
- exists tmp;exact(conj S1' T).
- exists q;exact(conj Q' Qroom).
- exists x;exact(conj Tmp' X).
Qed.

Theorem rotation_keeps_high_cell {F}(s t:state 64 F) tmp a:
code s=guest_table ->has_word s(strlit "tmp")tmp ->
w2n tmp+416<=scratchStart ->scratchStart<=w2n a ->
evaluate(rotate_after_division,s)=(None,t) ->
memory t a=memory s a.
Proof.
intros Code Tmp Room Above Run.
destruct(seq_done _ _ _ _ Run)as(v & Copy & Decl).
destruct(normal_decl _ _ _ _ _ _ Decl)as(j & z & [= <-] & Tail & ->).
set(entry:=set_var(strlit "j")(ValWord(n2w 0))v)in Tail.
destruct(seq_done _ _ _ _ Tail)as(u & Loop & Swap).
destruct(Qz19d.copy_call_range s v
(Var Local(strlit "tmp"))(Var Local(strlit "s0"))(Const(n2w 416))tmp 416
Code Tmp eq_refl ltac:(vm_compute;reflexivity)
ltac:(unfold scratchStart in Room;change(dimword 64)with 18446744073709551616;lia)
Copy)as(Locals & Copied).
assert(TmpStart:has_word entry(strlit "tmp")tmp).
{ unfold entry,has_word;cbn [set_var upd_locals set_locals locals].
rewrite FLOOKUP_UPDATE,Locals;exact Tmp. }
assert(Cv:code v=guest_table).
{ exact(eq_trans(evaluate_code_invariant _ _ _ _ Copy)Code). }
assert(Cu:code u=guest_table).
{ exact(eq_trans(evaluate_code_invariant _ _ _ _ Loop)Cv). }
pose proof(arithmetic_read_only_sound _ (@no_reads_sound F)
polynomial_swap eq_refl u z None Cu Swap)as Clean.
pose proof(f_equal fst Clean)as Memory;change(memory z=memory u)in Memory.
change(memory z a=memory s a);rewrite Memory.
assert(Apart:forall i,i<13 ->outside_slot tmp a i).
{ intros i Index j Lane Eq;apply(f_equal w2n)in Eq.
rewrite frame_address in Eq by (unfold scratchStart in Room;
change(dimword 64)with 18446744073709551616;lia).
lia. }
rewrite(update_loop_other entry u tmp a Cv TmpStart Apart Loop).
exact(Copied a(or_intror(N.le_trans _ _ _ Room Above))).
Qed.
End Qz1b91.

Module Qz1b92.
Import Base Classical.
Import words alignment.
Import finite_map.
Import list.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Qz319 Qze Qz1257 Qz1264 Qzb Qzd Qzf Qz125c Qz1b91 Qz248 Qz16ca Qz16d0 Qz163 Qz1265 Qz16ce Qz1d0 Qzfe8 SiteEm Qzef6 Qz256.

Open Scope N_scope.
Local Opaque evaluate.

Definition inverse_prefix:=fst(split_sequence 9 initialized_body).
Definition inverse_outer_loop :=
match snd(split_sequence 9 initialized_body)with Seq p _=>p|_=>panLang.Skip end.
Definition inverse_post :=
match snd(split_sequence 9 initialized_body)with Seq _ p=>p|_=>panLang.Skip end.

Lemma inverse_split_at_allocations {F}(s:state 64 F):
evaluate(initialized_body,s)=
evaluate(Seq inverse_prefix(Seq inverse_outer_loop inverse_post),s).
Proof. exact(split_sequence_evaluate 9 initialized_body s). Qed.

Local Definition inverse_ranges:renv:=(strlit "d",384)::map(fun x=>(x,416))array_names.
Local Definition summarized(_:funname):bool:=true.
Local Definition ordinary(_:funname):bool:=false.
Local Definition no_span(_:funname):list(nat*N):=[].
Local Definition phase_wreq f args :=
if arithmetic_function 20 f then Some [] else wreq1 f args.
Local Definition phase_known f:bool:=arithmetic_function 20 f ||
memb f(map strlit["memzero";"memcpy";"heap_release"]).
Local Definition not_allocator f:=negb(bool_decide(f=strlit "alloc")).
Local Definition no_active_store p:bool:=
match p with Store dst _=>match ev_offset dst with Some _=>false|None=>true end|_=>true end.

Local Definition phase_check p:bool:=
chk summarized phase_wreq no_span ordinary [] [] inverse_ranges [] p &&
forallb phase_known(Qz125c.callees p) &&
forallb not_allocator(Qz125c.callees p) &&
forallb(fun q=>handler_resumes q && no_active_store q)(Qz125c.subs p) &&
checked_writes p.
Local Example inverse_prefix_checked:phase_check inverse_prefix=true.
Proof. vm_compute;reflexivity. Qed.
Local Example inverse_post_checked:phase_check inverse_post=true.
Proof. vm_compute;reflexivity. Qed.

Import Qz1029 Qz1038 Qz30f Qz1dd Qz16cb Qz255 Qza1.

Local Opaque guest_table inverse_prefix inverse_post.

Local Lemma phase_ranges {F}(s:state 64 F) out:
(forall key,In key array_names ->polynomial_room s key) ->
has_word s(strlit "d")out ->w2n out+384<=scratchStart ->
okH scratchStart inverse_ranges s.
Proof.
intros Rooms D Output key size ptr [Item|Item] Read.
- injection Item as <- <-;unfold has_word in D;rewrite D in Read;injection Read as <-;exact Output.
- apply in_map_iff in Item as(name & Eq & Member).
injection Eq as <- <-.
destruct(Rooms name Member)as(base & Has & _ & Fits & _).
unfold has_word in Has;rewrite Has in Read;injection Read as <-;exact Fits.
Qed.

Local Example scratch_word:scratchStart+32<dimword 64.
Proof. vm_compute;reflexivity. Qed.

Local Lemma checked_inverse_phase_keeps_cell {F} root(start:state 64 F) a:
code start=guest_table ->phase_check root=true ->
okH scratchStart inverse_ranges start ->scratchStart<=w2n a ->
cell_post a root start.
Proof.
intros Code Check Input Above.
unfold phase_check in Check;repeat rewrite Bool.andb_true_iff in Check.
destruct Check as((((Body & Calls) & NoAlloc) & Sites) & Writes).
assert(Hd:scratchStart<dimword 64)by(pose proof scratch_word;lia).
assert(Alloc:forall y sh args tail s,
lreach root start(DecCall y sh(strlit "alloc")args tail)s ->
exists hp,FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) /\w2n hp<=scratchStart).
{ intros y sh args tail s At.
pose proof(calls_callees root (DecCall y sh(strlit "alloc")args tail)
(strlit "alloc")args(lreach_sub _ _ _ _ At)(conj eq_refl eq_refl))as Has.
pose proof(proj1(forallb_forall _ _)NoAlloc _ Has)as Bad;discriminate Bad. }
assert(Globals:forall p s,lreach root start p s ->okG scratchStart [] s).
{ intros p s _ key size ptr Member _;contradiction. }
assert(Shape:sok [] start)by(intros key shape Eq;discriminate Eq).
assert(ReachedCheck:forall p s,lreach root start p s ->
exists se env ix,chk summarized phase_wreq no_span ordinary [] se env ix p=true /\
okH scratchStart env s /\okIx ix s /\sok se s).
{ intros p s At.
exact(chk_sound summarized phase_wreq no_span ordinary [] scratchStart root start
Code Hd (N.le_refl _)Alloc Globals [] inverse_ranges [] p s
Body Input(okIx_nil start)Shape At). }
assert(Run:forall x:prog 64*state 64 F,
lreach root start(fst x)(snd x) ->cell_post a(fst x)(snd x)).
{ induction x as[[p s] IH] using(well_founded_induction eval_lt_wf).
cbn[fst snd];intro At.
assert(Cs:code s=guest_table)by exact(lreach_code root start p s Code At).
pose proof(lreach_sub _ _ _ _ At)as Member.
pose proof(proj1(forallb_forall _ _)Sites p Member)as CheckedSite.
apply andb_true_iff in CheckedSite as(Handlers & Ordinary).
destruct(ReachedCheck p s At)as(se & env & ix & Valid & Room & Indices & Shapes).
refine(resumable_memory_step a p s
(reached_checked _ _ _ _ Code Writes(lreach_reached _ _ _ _ At))Handlers _ _ _).
- destruct p;try exact Logic.I.
+ intros dst v Address Value.
cbn[no_active_store]in Ordinary;destruct(ev_offset e)as[offset|]eqn:Place;[discriminate Ordinary|].
apply misses_below.
exact(N.le_trans _ _ _
(store_site summarized phase_wreq no_span ordinary [] scratchStart se env ix e e0
s dst v Hd Valid Place Room Indices(Globals _ _ At)Shapes Address Value)Above).
+ intros dst Address Eq;apply(f_equal w2n)in Eq.
unfold byte_align in Eq;rewrite w2n_align in Eq.
change(w2n a=w2n dst/8*8)in Eq.
pose proof(byte_site summarized phase_wreq no_span ordinary [] scratchStart se env ix e e0
s dst Hd Valid Room Indices(Globals _ _ At)Address);lia.
- intros q t Step.
exact(IH(q,t)(child_decreases _ _ _ _(lchild_child _ _ _ _ Step)) (lrs _ _ _ _ _ _ At Step)).
- intros f args body ls rt Here Entry.
pose proof(proj1(forallb_forall _ _)Calls f(calls_callees _ _ _ _ Member Here))as Known.
unfold phase_known in Known;destruct(arithmetic_function 20 f)eqn:Arithmetic.
+ intros r t Eval _.
destruct Entry as(vs & Args & Lookup & Tick);rewrite Cs in Lookup.
pose proof(@arithmetic_functions_sound F 20 f Arithmetic vs body ls rt Lookup
(set_locals ls(dec_clock s))t r Cs Eval)as Same.
exact(f_equal(fun x=>fst x a)Same).
+ change(memb f (map strlit ["memzero";"memcpy";"heap_release"])=true)in Known;apply memb_in in Known.
destruct(wcall_site summarized phase_wreq no_span ordinary [] scratchStart env ix f args s
Hd(callok_of summarized phase_wreq no_span ordinary [] se env ix p f args Valid Here)
eq_refl Room Indices(Globals _ _ At))as(rs & Need & Fits).
unfold phase_wreq in Need;rewrite Arithmetic in Need.
destruct Known as[<-|[<-|[<-|[]]]].
* apply(invocation_cell_from_stores s _ args body ls rt a Cs Entry).
exact(checked_memzero_stores s args body ls rt scratchStart rs Cs Entry
Need Fits scratch_word a Above).
* apply(invocation_cell_from_stores s _ args body ls rt a Cs Entry).
exact(checked_memcpy_stores s args body ls rt scratchStart rs Cs Entry
Need Fits scratch_word a Above).
* intros r t Eval _.
exact(heap_helper_keeps_cell s t (strlit "heap_release") args body ls rt r Cs eq_refl Entry Eval a). }
exact(Run(root,start)(lr0 _ _)).
Qed.

Theorem inverse_fixed_phase_keeps_cell {F} p(s:state 64 F) out a:
p=inverse_prefix \/p=inverse_post ->
code s=guest_table ->
(forall key,In key array_names ->polynomial_room s key) ->
has_word s(strlit "d")out ->w2n out+384<=scratchStart ->
scratchStart<=w2n a ->
cell_post a p s.
Proof.
intros Phase Code Rooms D Out Above.
assert(Check:phase_check p=true).
{ destruct Phase as[->| ->];[exact inverse_prefix_checked|exact inverse_post_checked]. }
exact(checked_inverse_phase_keeps_cell p s a Code Check (phase_ranges s out Rooms D Out)Above).
Qed.
End Qz1b92.

Module Qz1b93.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import list.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.

Import Parameters SourceSemantics.
Import Qz17f Qz18c Qz17e Qz8a Qz22 Qz133 Qz147 Qz17a Qz163 Qza2 Qza1 Qz162 Qz9d Qzb Qzd Qzf Qz2e6 Qz173 Qz1b91 Qz319 Qz318 Qz1e Qz8e Qz8b Qz17d Qz17b Qz170 Qz171 Qzb4 Qz217.
Import extra.

Open Scope N_scope.
Local Opaque evaluate guest_table.

Lemma resuming_local_binding {F} name sh f es p(s t:state 64 F) r:
resumes r ->evaluate(DecCall name sh f es p,s)=(r,t) ->
exists vs b ls rt val z u,
extra.OPT_MMAP(eval s)es=Some vs /\
lookup_code(code s)f vs=Some(b,(ls,rt)) /\
evaluate(b,set_locals ls(dec_clock s))=(Some(panSem.Return val),z) /\
shape_of val=sh /\
evaluate(p,set_var name val(set_locals(locals s)z))=(r,u) /\
t=leave_local s u name.
Proof.
intro Flow;rewrite evaluate_eqn;cbn[evaluate_body].
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:Args;[|intros[= <- _];contradiction].
destruct(lookup_code _ _ _)as[[b[ls rt]]|]eqn:Look;[|intros[= <- _];contradiction].
destruct(clock s=?0);[intros[= <- _];contradiction|];rewrite fix_clock_evaluate.
destruct(evaluate(b,_))as[[res|]z]eqn:B;[destruct res|];
try solve[intros [= <- _];contradiction].
destruct(_&&_)%bool eqn:Typed;[|intros [= <- _];contradiction].
apply andb_true_iff in Typed as[Value Result];apply bool_decide_spec in Value.
destruct(evaluate(p,_))as[outcome u]eqn:U.
intros[= <- <-];exists vs,b,ls,rt,v,z,u;auto 8.
Qed.

Local Lemma quad_number v : shape_of v=quad_shape -> exists n,number v n.
Proof.
destruct v as[w|xs|nm xs];try discriminate.
destruct xs as[|a[|b[|c[|d[|q tl]]]]];try discriminate.
intros Eq;change(Comb(map shape_of[a;b;c;d])=quad_shape)in Eq.
injection Eq as A B C D.
destruct a,b,c,d;try discriminate.
destruct w,w0,w1,w2;eexists;do 4 eexists;split;reflexivity.
Qed.

Local Lemma quotient_store_keeps_high {F}(s t:state 64 F) q d n cf x a:
has_word s(strlit "q")q ->has_word s(strlit "d0")(n2w d) ->
has_word s(strlit "d1")(n2w n) ->n<=d<13 ->
FLOOKUP(locals s)(strlit "cf")=Some cf ->number cf x ->
w2n q+416<=scratchStart ->scratchStart<=w2n a ->
evaluate(Store quotient_address(Var Local(strlit "cf")),s)=(None,t) ->
memory t a=memory s a.
Proof.
intros Q D Nn Bound V (w0 & w1 & w2 & w3 & -> & Num) Room Above StoreRun.
assert(Sub:(n2w d-n2w n:word 64)%w=n2w(d-n)).
{ replace d with((d-n)+n)at 1 by lia;rewrite <-word_add_n2w;stack_removeProof.wring. }
assert(At:eval s quotient_address=Some(ValWord(q+n2w(32*(d-n)))%w)).
{ cbn[quotient_address difference_expr eval extra.OPT_MMAP];rewrite Q,D,Nn.
change(Some(ValWord(q+(((n2w d-n2w n)*n2w 32)+n2w 0))%w)=
Some(ValWord(q+n2w(32*(d-n)))%w));rewrite Sub,(proj1 WORD_ADD_0),word_mul_n2w,N.mul_comm;reflexivity. }
rewrite(store_coefficient_effect s t quotient_address(Var Local(strlit "cf"))
q (32*(d-n)) w0 w1 w2 w3 At V StoreRun a).
assert(Apart:outside_slot q a(d-n)).
{ intros j J Eq;apply(f_equal w2n)in Eq.
rewrite frame_address in Eq by(unfold scratchStart in Room;
change(dimword 64)with 18446744073709551616;lia).
lia. }
cbn[limb_writes written_value].
assert(A0:=Apart 0 ltac:(lia));rewrite N.add_0_r in A0.
assert(A1:=Apart 1 ltac:(lia));assert(A2:=Apart 2 ltac:(lia));assert(A3:=Apart 3 ltac:(lia)).
change(8*1)with 8 in A1;change(8*2)with 16 in A2;change(8*3)with 24 in A3.
repeat rewrite <-N.add_assoc.
repeat match goal with |-context[if decide ?P then _ else _]=>destruct(decide P);[contradiction|]end.
reflexivity.
Qed.

Local Lemma assigned_division_index {F}(s t:state 64 F) base:
code s=guest_table ->has_word s(strlit "r0")base ->accessible_coefficients s base ->
evaluate(degree_call(strlit "r0"),s)=(None,t) ->
exists fuel,division_index t base fuel.
Proof.
intros Code Base Access Run.
destruct(assigned_degree s t _ base Code Base Access Run)as(v & Locals & Mem & Known).
assert(Val:FLOOKUP(locals t)(strlit "d0")=Some v)by(rewrite Locals,FLOOKUP_UPDATE;reflexivity).
destruct Known as[(-> & _)|(d & D & -> & _ & Above)].
- exists 0;left;auto.
- exists(d+1);right;exists d;repeat split;try assumption.
unfold zero_suffix,coefficient_cell in *;rewrite Mem;exact Above.
Qed.

Theorem division_iteration_keeps_high {F}(s t:state 64 F) dst src qb d n a:
mapped s ->has_word s(strlit "r0")dst ->has_word s(strlit "r1")src ->
has_word s(strlit "q")qb ->has_word s(strlit "d0")(n2w d) ->
has_word s(strlit "d1")(n2w n) ->n<=d<13 ->
polynomial_region dst ->w2n qb+416<=scratchStart ->scratchStart<=w2n a ->
evaluate(division_iteration,s)=(None,t) ->
memory t a=memory s a /\exists fuel,division_index t dst fuel.
Proof.
intros Map R0 R1 Q D0 D1 Degree Room Qroom Above Run.
pose proof(proj1 Map)as Code.
destruct(normal_decl _ _ _ _ _ _ Run)as(top & lead & _ & Bind & ->).
set(st:=set_var(strlit "top")top s)in *.
destruct(resuming_local_binding _ _ _ _ _ _ _ None Logic.I Bind)
as(vs & body & ls & rt & cf & z & finish & Args & Lookup & Mul & Shape & Tail & ->).
destruct(quad_number cf Shape)as(x & Number).
assert(MulMemory:memory z=memory s).
{ change(code st)with(code s)in Lookup;rewrite Code in Lookup.
exact(f_equal fst ((proj1(@fq_arithmetic_frames F)) _ _ _ _ Lookup
(set_locals ls(dec_clock st))z _ Code Mul)). }
set(sc:=set_var(strlit "cf")cf(set_locals(locals st)z))in *.
destruct(seq_done _ _ _ _ Tail)as(mid & StoreRun & Rest).
assert(Locals:has_word sc(strlit "q")qb /\has_word sc(strlit "d0")(n2w d) /\
has_word sc(strlit "d1")(n2w n) /\FLOOKUP(locals sc)(strlit "cf")=Some cf).
{ unfold has_word,sc,st;cbn[locals set_var set_locals];rewrite !FLOOKUP_UPDATE;auto. }
destruct Locals as(Qc & Dc & Nc & Cf).
pose proof(quotient_store_keeps_high sc mid qb d n cf x a Qc Dc Nc Degree Cf Number
Qroom Above StoreRun)as StoreMemory.
destruct(Qz9d.store_keeps_bindings _ _ _ _ StoreRun)as(Lm & _).
assert(Cm:code mid=guest_table).
{ exact(eq_trans(evaluate_code_invariant _ _ _ _ StoreRun)
(eq_trans(evaluate_code_invariant _ _ _ _ Mul)Code)). }
assert(Slots:has_word mid(strlit "r0")dst /\has_word mid(strlit "r1")src /\
has_word mid(strlit "d0")(n2w d) /\has_word mid(strlit "d1")(n2w n) /\
local_number mid(strlit "cf")x).
{ unfold has_word,local_number;rewrite Lm;unfold sc,st;cbn[locals set_var set_locals].
rewrite !FLOOKUP_UPDATE;repeat split;auto;exists cf;auto. }
destruct Slots as(M0 & M1 & Md & Mn & Mx).
destruct(seq_done _ _ _ _ Rest)as(u & Reduce & Scan).
destruct(submul_call_entry mid u dst src d n x Cm M0 M1 Md Mn (proj1 Degree)Mx Reduce)
as(en & last & ret & SubArgs & Db & EnMem & Sub & UMem & UL).
destruct SubArgs as(EnCode & EnDst & _ & Sh & _).
pose proof(polynomial_submul_keeps_high_cell en last dst(d-n)n ret a EnCode EnDst Sh Db
ltac:(lia)(proj1(proj2 Room))Above Sub)as Reduced.
assert(U0:has_word u(strlit "r0")dst)by(unfold has_word;rewrite UL;exact M0).
assert(Um:mapped u).
{ exact(mapped_preserved _ _ _ _ Reduce(mapped_preserved _ _ _ _ StoreRun
(mapped_preserved _ _ _ _ Mul Map))). }
pose proof(polynomial_region_access u dst Um Room)as Access.
destruct(assigned_division_index u finish dst(proj1 Um)U0 Access Scan)as(fuel & Index).
destruct(assigned_degree u finish _ dst(proj1 Um)U0 Access Scan)as(_ & _ & Scanned & _).
split.
- change(memory finish a=memory s a).
rewrite Scanned,UMem,Reduced,EnMem,StoreMemory.
change(memory z a=memory s a);rewrite MulMemory;reflexivity.
- exists fuel;destruct Index as[Neg|(degree & Cap & Rank & Word & TailZero)].
+ left;destruct Neg as(-> & Word);split;[reflexivity|].
apply leave_word;[discriminate|apply leave_word;[discriminate|exact Word]].
+ right;exists degree;repeat split;try assumption.
apply leave_word;[discriminate|apply leave_word;[discriminate|exact Word]].
Qed.

Import Qzfe8.

Lemma returning_while_frame {F} g body P (s t:state 64 F) a:
(forall (u v:state 64 F) flag r,
P u ->eval u g=Some(ValWord flag) ->flag<>n2w 0 ->
evaluate(body,dec_clock u)=(r,v) ->
resumes r ->P v /\memory v a=memory u a) ->
P s ->evaluate(While g body,s)=(None,t) ->
P t /\memory t a=memory s a.
Proof.
intros Step;remember(clock s)as fuel eqn:Fuel;revert s Fuel.
induction fuel as[fuel IH]using(well_founded_induction N.lt_wf_0).
intros s Fuel Start Run;subst fuel;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
destruct(eval s g)as[[[flag]|xs|nm xs]|]eqn:Guard;try discriminate Run.
destruct(negb(bool_decide(flag=n2w 0)))eqn:Active;[|injection Run as <-;auto].
apply Bool.negb_true_iff in Active.
assert(Nonzero:flag<>n2w 0).
{ intro Eq;apply (proj2(bool_decide_spec _)) in Eq;congruence. }
destruct(clock s=?0)eqn:Live;[discriminate Run|apply N.eqb_neq in Live].
rewrite fix_clock_evaluate in Run.
destruct(evaluate(body,dec_clock s))as[[res|]u]eqn:Body;[destruct res|];try discriminate Run.
all:try solve[injection Run as <-;exact(Step s u flag _ Start Guard Nonzero Body Logic.I)].
all:destruct(Step s u flag _ Start Guard Nonzero Body Logic.I)as(Next & Mem).
all:rewrite <-Mem;apply(IH(clock u));try exact eq_refl;try exact Run;try exact Next.
all:pose proof(evaluate_clock _ _ _ _ Body)as Spent;cbn[clock dec_clock set_clock]in Spent;lia.
Qed.

Lemma division_keeps_polynomial_rooms {F}(s t:state 64 F):
(forall key,In key array_names ->polynomial_room s key) ->
evaluate(While division_guard division_iteration,s)=(None,t) ->
forall key,In key array_names ->polynomial_room t key.
Proof.
intros Rooms Run key Member;destruct(Rooms key Member)as(base & Bound & Span).
assert(Check:framed key (While division_guard division_iteration)=true).
{ cbn[array_names map In]in Member;destruct Member as[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]];
reflexivity. }
exists base;split;[|exact Span].
unfold has_word in *;rewrite(framed_sound key _ Check _ _ _ Run Logic.I);exact Bound.
Qed.


Definition division_counter {F}(s:state 64 F):Prop:=
has_word s(strlit "d0")(n2w 0-n2w 1)%w \/
exists d,d<13 /\has_word s(strlit "d0")(n2w d).

Local Lemma division_counter_taken {F}(s:state 64 F)n flag:
n<13 ->division_counter s ->has_word s(strlit "d1")(n2w n) ->
eval s division_guard=Some(ValWord flag) ->flag<>n2w 0 ->
exists d,n<=d<13 /\has_word s(strlit "d0")(n2w d).
Proof.
intros N [Neg|(d & D & Word)] Nn Guard Nonzero.
- rewrite(sentinel_guard s n N Neg Nn)in Guard;injection Guard as Same;subst flag;contradiction.
- rewrite(small_signed_guard s d n D N Word Nn)in Guard.
destruct(N.leb_spec n d)as[L|H];[exists d;auto|injection Guard as Same;subst flag;contradiction].
Qed.

Local Lemma division_index_counter {F}(s:state 64 F) dst fuel:
division_index s dst fuel ->division_counter s.
Proof. intros[(_ & Word)|(d & D & _ & Word & _)];[left;exact Word|right;exists d;auto]. Qed.

Theorem division_loop_keeps_high {F}(s t:state 64 F) dst src qb n a:
mapped s ->has_word s(strlit "r0")dst ->has_word s(strlit "r1")src ->
has_word s(strlit "q")qb ->has_word s(strlit "d1")(n2w n) ->
n<13 ->division_counter s ->polynomial_region dst ->
w2n qb+416<=scratchStart ->scratchStart<=w2n a ->
evaluate(While division_guard division_iteration,s)=(None,t) ->
memory t a=memory s a.
Proof.
intros Map R0 R1 Q D1 N Index Span Room Above Run.
set(P:=fun(u:state 64 F)=>mapped u /\has_word u(strlit "r0")dst /\
has_word u(strlit "r1")src /\has_word u(strlit "q")qb /\
has_word u(strlit "d1")(n2w n) /\division_counter u).
refine(proj2(returning_while_frame _ _ P s t a _ (conj Map(conj R0(conj R1(conj Q(conj D1 Index)))))Run)).
intros u v flag r (M & Dr & Sr & Qr & Nr & I) G Active Body Res.
assert(Normal:r=None).
{ destruct r as[r|];[|reflexivity];destruct r;try contradiction;
exact(False_rect _(falls_through_sound division_iteration eq_refl (dec_clock u) v _ Body)). }
subst r.
destruct(division_counter_taken u n flag N I Nr G Active)as(d & Degree & D).
destruct(division_iteration_keeps_high(dec_clock u)v dst src qb d n a
M Dr Sr Qr D Nr Degree Span Room Above Body)as(Mem & (fuel & New)).
refine(conj (conj(mapped_preserved _ _ _ _ Body M)_) Mem).
unfold has_word in *;repeat split;try exact(division_index_counter v dst fuel New);
match goal with |-FLOOKUP _ ?key=_=>
rewrite(framed_sound key division_iteration eq_refl _ _ _ Body Logic.I);assumption end.
Qed.
End Qz1b93.

Module Qz1b94.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import list.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz31d Qz2f1 Qz21a Qz2ea Qz31b Qz31c Qz218 Qz1b93 Qz1b91 Qz1b92 Qz319 Qz318 Qz17f Qz2bb Qz8e Qzb Qzf Qzd Qz1e Qz17e Qz8a Qz22 Qz135 Qz133 Qz163 Qz7bc Qza1 Qza2 Qz255 Qz9d Qz17d Qzc7.
Import extra.

Open Scope N_scope.
Local Opaque evaluate.

Definition inverse_locals {F}(s:state 64 F) out:Prop:=
has_word s(strlit "d")out /\forall key,In key array_names ->polynomial_room s key.
Local Definition inverse_key key:=key=strlit "d" \/In key array_names.

Local Ltac array_name:=cbn[array_names map In];auto 8.
Local Definition inverse_keyb key:bool:=
existsb(fun candidate=>bool_decide(key=candidate))(strlit "d"::array_names).
Local Lemma inverse_key_absent key:inverse_keyb key=false ->~inverse_key key.
Proof.
intros Absent Member.
assert(Yes:inverse_keyb key=true).
{ unfold inverse_keyb;apply existsb_exists;exists key;split.
- destruct Member as[->|InArray];[left;reflexivity|right;exact InArray].
- apply bool_decide_spec;reflexivity. }
congruence.
Qed.
Local Ltac missing_inverse_key:=apply inverse_key_absent;vm_compute;reflexivity.

Local Lemma inverse_locals_same {F}(s t:state 64 F) out:
inverse_locals s out ->
(forall key,inverse_key key ->FLOOKUP(locals t)key=FLOOKUP(locals s)key) ->
inverse_locals t out.
Proof.
intros(D & Rooms) Same;split.
- unfold has_word in *;rewrite Same by(left;reflexivity);exact D.
- intros key Member;destruct(Rooms key Member)as(base & Word & Room).
exists base;split;[|exact Room];unfold has_word in *;rewrite Same by(right;exact Member);exact Word.
Qed.

Local Lemma inverse_locals_bind {F}(s u:state 64 F) out key value:
~inverse_key key ->inverse_locals s out ->
inverse_locals(set_var key value(set_locals(locals s)u))out.
Proof.
intros Temp Slots;apply(inverse_locals_same s _ out Slots);intros k K.
cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[->|D];[contradiction|reflexivity].
Qed.

Local Lemma inverse_locals_leave {F}(s t:state 64 F) out key:
~inverse_key key ->inverse_locals t out ->inverse_locals(leave_local s t key)out.
Proof.
intros Temp Slots;apply(inverse_locals_same t _ out Slots);intros k K.
cbn[leave_local set_locals locals];rewrite FLOOKUP_pan_res_var_thm;destruct(decide _)as[->|D];[contradiction|reflexivity].
Qed.

Local Example degree_decl:
FLOOKUP guest_table(strlit "fq_poly_deg")=
Some([(strlit "a",One);(strlit "n",One)],(function_body guestFn_fq_poly_deg,One)).
Proof. vm_compute;reflexivity. Qed.

Local Opaque guest_table.

Local Lemma polynomial_degree_bind {F} key src tail(s t:state 64 F) base r:
mapped s ->has_word s src base ->polynomial_region base ->resumes r ->
evaluate(degree_bind key src tail,s)=(r,t) ->
exists v en finish,known_degree s base v /\memory en=memory s /\mapped en /\
locals en=locals s |+ (key,v) /\evaluate(tail,en)=(r,finish) /\t=leave_local s finish key /\
(forall out,~inverse_key key ->inverse_locals s out ->inverse_locals en out).
Proof.
intros Map Ptr Room Flow Run.
destruct(resuming_local_binding _ _ _ _ _ _ _ r Flow Run)
as(vs & body & ls & rt & val & z & finish & Args & Lookup & Read & _ & Tail & ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite Ptr in Args;injection Args as <-.
pose proof(proj1 Map)as Code.
unfold lookup_code in Lookup;rewrite Code,degree_decl in Lookup.
destruct(_&&_)%bool in Lookup;[injection Lookup as <- <- <-|discriminate Lookup].
lazymatch type of Read with evaluate(_,?st)=_=>set(callee:=st)in Read end.
pose proof(polynomial_region_access s base Map Room)as Access.
pose proof(fq_degree_exact callee z base val Code eq_refl eq_refl Access Read)as Degree.
pose proof(f_equal fst (@arithmetic_body_sound F _ (arithmetic_functions_sound 2)
(function_body guestFn_fq_poly_deg) eq_refl callee z _ Code Read))as Mem.
exists val,(set_var key val(set_locals(locals s)z)),finish.
split;[exact Degree|split;[exact Mem|split]].
- exact(mapped_preserved _ _ _ _ Read Map).
- refine(conj eq_refl(conj Tail(conj eq_refl _))).
intros out Temp Locals;exact(inverse_locals_bind s z out key val Temp Locals).
Qed.

Local Lemma degree_guard_unchanged {F}(s t:state 64 F)r:
evaluate(degree_guard,s)=(r,t) ->r=None /\t=s \/r=Some panSem.Break /\t=s \/~resumes r.
Proof.
unfold degree_guard;rewrite evaluate_eqn;cbn[evaluate_body].
destruct(eval s _)as[[[w]| | ]|];try solve[intros[= <- _];right;right;exact(fun H=>H)].
destruct(negb _);rewrite evaluate_eqn;cbn[evaluate_body];
intros[= <- <-];auto.
Qed.

Local Lemma clear_quotient_keeps_high {F}(s t:state 64 F)q a:
code s=guest_table ->has_word s(strlit "q")q ->polynomial_region q ->
scratchStart<=w2n a ->evaluate(clear_quotient,s)=(None,t) ->
locals t=locals s /\memory t a=memory s a.
Proof.
intros Code Q (_ & Room & Align) Above Run.
destruct(ordinary_call_exit _ _ _ _ _ Run Logic.I)
as(vs & body & ls & rt & val & z & Args & Look & Body & _ & ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite Q in Args;injection Args as <-.
destruct(clear_word_call s z 416 q body ls rt val ltac:(vm_compute;reflexivity)
eq_refl Code Look Align ltac:(unfold scratchStart in Room;
change(dimword 64)with 18446744073709551616;lia) Body)as(_ & Mem).
split;[reflexivity|apply Mem;right;exact(N.le_trans _ _ _ Room Above)].
Qed.

Local Lemma reduction_and_rotation_frame {F}(s t:state 64 F)out n a:
mapped s ->inverse_locals s out ->has_word s(strlit "d1")(n2w n) ->
n<13 ->division_counter s ->scratchStart<=w2n a ->
evaluate(reduce_then_rotate,s)=(None,t) ->
inverse_locals t out /\memory t a=memory s a.
Proof.
intros Map Slots D1 Cap Index Above Run.
destruct(seq_done _ _ _ _ Run)as(u & Div & Rot).
destruct Slots as(D & Rooms).
destruct(Rooms(strlit "r0")ltac:(array_name))as(dst & R0 & Dst).
destruct(Rooms(strlit "r1")ltac:(array_name))as(src & R1 & Src).
destruct(Rooms(strlit "q")ltac:(array_name))as(q & Q & Qroom).
pose proof(division_loop_keeps_high s u dst src q n a Map R0 R1 Q D1 Cap Index Dst
(proj1(proj2 Qroom))Above Div)as Division.
pose proof(division_keeps_polynomial_rooms s u Rooms Div)as U.
destruct(U(strlit "tmp")ltac:(array_name))as(tmp & Tmp & TmpRoom).
pose proof(eq_trans(evaluate_code_invariant _ _ _ _ Div)(proj1 Map))as Cu.
pose proof(rotation_keeps_high_cell u t tmp a Cu Tmp(proj1(proj2 TmpRoom))Above Rot)as Rotation.
refine(conj(conj _ (rotation_keeps_polynomial_rooms u t Cu U Rot))(eq_trans Rotation Division)).
unfold has_word in *.
rewrite(framed_sound (strlit "d") rotate_after_division eq_refl _ _ _ Rot Logic.I).
rewrite(framed_sound (strlit "d") (While division_guard division_iteration) eq_refl _ _ _ Div Logic.I).
exact D.
Qed.

Local Lemma inverse_lead_frame {F}(s t:state 64 F)out n a:
mapped s ->inverse_locals s out ->has_word s(strlit "d1")(n2w n) ->
n<13 ->division_counter s ->scratchStart<=w2n a ->
evaluate(read_lead,s)=(None,t) ->
inverse_locals t out /\memory t a=memory s a.
Proof.
intros Map Slots D1 Cap Counter Above Run.
destruct(normal_decl _ _ _ _ _ _ Run)as(lead & v & _ & Bind & ->).
set(with_lead:=set_var(strlit "lead")lead s)in *.
destruct(normal_bind _ _ _ _ _ _ _ Bind)
as(vs & body & ls & rt & inv & z & finish & _ & Lookup & Read & Tail & ->).
pose proof(proj1 Map)as Code.
assert(Decl:FLOOKUP guest_table(strlit "fq_inv")=
Some([(strlit "a",quad_shape)],(function_body guestFn_fq_inv,quad_shape))).
{ vm_compute;reflexivity. }
unfold lookup_code in Lookup;change(code with_lead)with(code s)in Lookup;rewrite Code,Decl in Lookup.
destruct(_&&_)%bool in Lookup;[injection Lookup as <- _ _|discriminate Lookup].
lazymatch type of Read with evaluate(_,?st)=_=>set(callee:=st)in Read end.
pose proof(f_equal fst (@arithmetic_body_sound F _ (arithmetic_functions_sound 9)
(function_body guestFn_fq_inv) inverse_data callee z _ Code Read))as Mem.
lazymatch type of Tail with evaluate(_,?st)=_=>set(en:=st)in * end.
assert(MapE:mapped en)by exact(mapped_preserved _ _ _ _ Read Map).
assert(SlotsE:inverse_locals en out).
{ refine(inverse_locals_bind with_lead z out (strlit "linv") inv _ _).
- missing_inverse_key.
- exact(inverse_locals_bind s s out (strlit "lead")lead ltac:(missing_inverse_key)Slots). }
assert(D1E:has_word en(strlit "d1")(n2w n)).
{ unfold en,with_lead,has_word in *;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact D1. }
assert(IndexE:division_counter en).
{ unfold division_counter,has_word in *;unfold en,with_lead;cbn[set_var set_locals locals].
rewrite !FLOOKUP_UPDATE;exact Counter. }
destruct(reduction_and_rotation_frame en finish out n a MapE SlotsE D1E Cap IndexE Above Tail)
as(Final & Rotate).
split.
- apply inverse_locals_leave;[missing_inverse_key|].
apply inverse_locals_leave;[missing_inverse_key|exact Final].
- change(memory finish a=memory s a);rewrite Rotate.
change(memory z=memory s)in Mem.
change(memory z a=memory s a);rewrite Mem;reflexivity.
Qed.

Local Lemma dividend_scan_frame {F}(s t:state 64 F)out n a:
mapped s ->inverse_locals s out ->has_word s(strlit "d1")(n2w n) ->
n<13 ->scratchStart<=w2n a ->evaluate(dividend_scan,s)=(None,t) ->
inverse_locals t out /\memory t a=memory s a.
Proof.
intros Map Slots D1 Cap Above Run.
destruct((proj2 Slots)(strlit "r0")ltac:(array_name))as(dst & Dst & Room).
destruct(polynomial_degree_bind _ _ _ s t dst None Map Dst Room Logic.I Run)
as(v & en & final & Degree & Mem & MapE & Locals & Tail & -> & SlotsE).
specialize(SlotsE out ltac:(missing_inverse_key)Slots).
destruct(seq_done _ _ _ _ Tail)as(u & Clear & Lead).
destruct((proj2 SlotsE)(strlit "q")ltac:(array_name))as(q & Q & Qroom).
destruct(clear_quotient_keeps_high en u q a (proj1 MapE)Q Qroom Above Clear)as(Lu & Low).
assert(Counter:division_counter u).
{ unfold division_counter,has_word;rewrite Lu,Locals,FLOOKUP_UPDATE.
destruct Degree as[(-> & _)|(d & D & -> & _)];[left;reflexivity|right;exists d;auto]. }
assert(D1U:has_word u(strlit "d1")(n2w n)).
{ unfold has_word in *;rewrite Lu,Locals,FLOOKUP_UPDATE;exact D1. }
assert(SlotsU:inverse_locals u out).
{ apply(inverse_locals_same en u out SlotsE);intro key;rewrite Lu;auto. }
destruct(inverse_lead_frame u final out n a
(mapped_preserved _ _ _ _ Clear MapE)SlotsU D1U Cap Counter Above Lead)as(Done & Rest).
split;[apply inverse_locals_leave;[missing_inverse_key|exact Done]|].
change(memory final a=memory s a);rewrite Rest,Low,Mem;reflexivity.
Qed.

Theorem euclid_pass_preserves_layout {F}(s t:state 64 F)r out a:
mapped s ->inverse_locals s out ->scratchStart<=w2n a ->
evaluate(euclid_pass,s)=(r,t) ->resumes r ->
inverse_locals t out /\memory t a=memory s a.
Proof.
intros Map Slots Above Run Flow.
destruct((proj2 Slots)(strlit "r1")ltac:(array_name))as(base & Ptr & Room).
rewrite pass_scan_shape in Run.
destruct(polynomial_degree_bind _ _ _ s t base r Map Ptr Room Flow Run)
as(v & en & finish & Degree & Mem & MapE & Locals & Tail & -> & SlotsE).
specialize(SlotsE out ltac:(missing_inverse_key)Slots).
assert(TailProof:inverse_locals finish out /\memory finish a=memory en a).
{ rewrite evaluate_eqn in Tail;cbn[evaluate_body]in Tail;rewrite fix_clock_evaluate in Tail.
destruct(evaluate(degree_guard,en))as[guard u]eqn:Guard.
destruct(degree_guard_unchanged en u guard Guard)as[(-> & ->)|[(-> & ->)|Bad]].
- assert(Normal:r=None).
{ destruct r as[r|];[|reflexivity];destruct r;try contradiction.
- exact(False_rect _(closed_break_sound dividend_scan eq_refl _ _ Tail)).
- exact(False_rect _(pass_cont_free _ _ _ Run)). }
subst r.
assert(Word:FLOOKUP(locals en)(strlit "d1")=Some v)by(rewrite Locals,FLOOKUP_UPDATE;reflexivity).
destruct Degree as[(-> & _)|(n & Cap & -> & _)].
+ exact(False_rect _(guard_rejects_empty en en Word Guard)).
+ exact(dividend_scan_frame en finish out n a MapE SlotsE Word Cap Above Tail).
- injection Tail as <- <-;auto.
- destruct guard;[injection Tail as <- _;contradiction|exact(False_rect _(Bad Logic.I))]. }
destruct TailProof as(Final & Kept).
split;[apply inverse_locals_leave;[missing_inverse_key|exact Final]|].
change(memory finish a=memory s a);rewrite Kept,Mem;reflexivity.
Qed.

Theorem euclid_outer_preserves_layout {F}(s t:state 64 F)out a:
mapped s ->inverse_locals s out ->scratchStart<=w2n a ->
evaluate(euclid_outer,s)=(None,t) ->
inverse_locals t out /\memory t a=memory s a.
Proof.
intros Map Locals Above Run.
assert(Step:forall (u v:state 64 F) flag r,mapped u /\inverse_locals u out ->
eval u euclid_guard=Some(ValWord flag) ->flag<>n2w 0 ->
evaluate(euclid_pass,dec_clock u)=(r,v) ->resumes r ->
(mapped v /\inverse_locals v out) /\memory v a=memory u a).
{ intros u v flag r (M & Slots) _ _ Body Flow.
destruct(euclid_pass_preserves_layout(dec_clock u)v r out a M Slots Above Body Flow)as(Next & Mem).
exact(conj(conj(mapped_preserved _ _ _ _ Body M)Next)Mem). }
destruct(returning_while_frame euclid_guard euclid_pass
(fun u=>mapped u /\inverse_locals u out) s t a Step (conj Map Locals)Run)
as((_ & Slots) & Keep);exact(conj Slots Keep).
Qed.
End Qz1b94.

Module Qz1b95.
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
Import Qz319 Qz318 Qz1b91 Qz1ee Qz309 Qz9b Qz2e9 Qz1e Qzb Qzf Qzd Qz8a.

Open Scope N_scope.
Local Opaque evaluate.

Local Lemma return_scoped_binding {F} key sh f args tail(s t:state 64 F)ret:
evaluate(DecCall key sh f args tail,s)=(Some(panSem.Return ret),t) ->
exists vs body ls rt v z finish,
extra.OPT_MMAP(eval s)args=Some vs /\lookup_code(code s)f vs=Some(body,(ls,rt)) /\
evaluate(body,set_locals ls(dec_clock s))=(Some(panSem.Return v),z) /\
evaluate(tail,set_var key v(set_locals(locals s)z))=(Some(panSem.Return ret),finish) /\
t=leave_local s finish key.
Proof.
rewrite evaluate_eqn;cbn[evaluate_body].
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:Args;[|discriminate].
destruct(lookup_code _ _ _)as[[body[ls rt]]|]eqn:Look;[|discriminate].
destruct(clock s=?0);[discriminate|];rewrite fix_clock_evaluate.
destruct(evaluate(body,_))as[[r|]z]eqn:B;[destruct r|];try discriminate.
destruct(_&&_)%bool;[|discriminate].
destruct(evaluate(tail,_))as[r finish]eqn:T.
intros[= -> <-];exists vs,body,ls,rt,v,z,finish;auto.
Qed.

Local Example alloc_decl:FLOOKUP guest_table(strlit "alloc")=
Some([(strlit "n",One)],(function_body guestFn_alloc,One)).
Proof. vm_compute;reflexivity. Qed.

Local Opaque guest_table.

Local Definition array_cursor {F}(s:state 64 F)hp i:Prop:=
mapped s /\FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord(array_base hp i)) /\
valid_heap_mark(array_base hp i) /\w2n(array_base hp i)=w2n hp+416*i.

Local Lemma array_alloc_next {F}(s t:state 64 F)hp i body ls rt val key:
array_cursor s hp i ->
lookup_code(code s)(strlit "alloc")[ValWord(n2w 416)]=Some(body,(ls,rt)) ->
evaluate(body,set_locals ls(dec_clock s))=(Some(panSem.Return val),t) ->
let en:=set_var key val(set_locals(locals s)t)in
val=ValWord(array_base hp i) /\array_cursor en hp(i+1) /\memory en=memory s.
Proof.
intros(Map & Ptr & (Low & High & Align) & Offset) Lookup Run en.
pose proof(proj1 Map)as Code;rewrite Code in Lookup.
destruct(unary_entry_value _ _ _ _ _ _ _ _ alloc_decl Lookup)as(n & Eq & Arg & ->).
injection Eq as <-.
destruct(heap_alloc_return (set_locals ls(dec_clock s))t (n2w 416)val Code Arg Run)
as(old & Old & Room & Fit & Value & Mem & G).
change(FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord old))in Old.
rewrite Ptr in Old;injection Old as <-.
pose proof(next_polynomial_heap(array_base hp i)Align High)as Next.
change(w2n(heap_next(array_base hp i)(n2w 416))<=scratchStart)in Fit.
assert(Add:heap_next(array_base hp i)(n2w 416)=array_base hp(i+1)).
{ apply word_eq_w2n;rewrite Next,Offset,array_base_value;[lia|].
rewrite Next,Offset in Fit;unfold scratchStart in Fit.
change(dimword 64)with 18446744073709551616;lia. }
split;[exact Value|split;[|exact Mem]].
split;[exact(mapped_preserved _ _ _ _ Run Map)|].
split.
- change(FLOOKUP(globals t)(strlit "heap_ptr")=Some(ValWord(array_base hp(i+1)))).
rewrite G,FLOOKUP_UPDATE,Add;reflexivity.
- split.
+ split;[rewrite <-Add,Next;lia|split;[rewrite <-Add;exact Fit|]].
rewrite <-Add;unfold heap_next;apply aligned_align.
+ rewrite <-Add,Next,Offset;lia.
Qed.

Local Lemma allocated_tail {F} names tail hp i(s t:state 64 F)ret:
array_cursor s hp i ->evaluate(alloc_prefix names tail,s)=(Some(panSem.Return ret),t) ->
exists en finish:state 64 F,array_cursor en hp(i+N.of_nat(length names)) /\
locals en=bind_arrays hp i names(locals s) /\memory en=memory s /\
evaluate(tail,en)=(Some(panSem.Return ret),finish) /\memory t=memory finish.
Proof.
revert i s t;induction names as[|key names IH];intros i s t Entry Run.
- exists s,t;rewrite N.add_0_r;auto.
- destruct(return_scoped_binding _ _ _ _ _ _ _ _ Run)
as(vs & body & ls & rt & val & z & last & Args & Lookup & Alloc & Tail & ->).
injection Args as <-.
destruct(array_alloc_next s z hp i body ls rt val key Entry Lookup Alloc)
as(-> & New & Same).
destruct(IH _ _ _ New Tail)as(en & finish & Cursor & Locals & Before & End & After).
exists en,finish;split.
+ change(length(key::names))with(S(length names));rewrite Nat2N.inj_succ.
replace(i+N.succ(N.of_nat(length names)))with(i+1+N.of_nat(length names))by lia;exact Cursor.
+ exact(conj Locals(conj(eq_trans Before Same)(conj End After))).
Qed.

Theorem returning_inverse_allocated_tail {F}(s t:state 64 F)ret out:
mapped s ->heap_in_range s ->has_word s(strlit "d")out ->
evaluate(function_body guestFn_fq12_inv,s)=(Some(panSem.Return ret),t) ->
exists en finish:state 64 F,
mapped en /\(forall key,In key array_names ->polynomial_room en key) /\
has_word en(strlit "d")out /\memory en=memory s /\
evaluate(initialized_body,en)=(Some(panSem.Return ret),finish) /\memory t=memory finish.
Proof.
intros Map(hp & Ptr & Bounds)Out Run;rewrite checked_allocation_prefix in Run.
destruct(return_scoped_binding _ _ _ _ _ _ _ _ Run)
as(vs & body & ls & rt & mark & z & last & Args & Lookup & Mark & Tail & ->).
injection Args as <-.
unfold lookup_code in Lookup;rewrite(proj1 Map),heap_mark_entry in Lookup.
destruct(_&&_)%bool in Lookup;[injection Lookup as <- <- <-|discriminate Lookup].
unfold function_body in Mark;cbn[guestFn_heap_mark body]in Mark.
rewrite evaluate_eqn in Mark;cbn[evaluate_body eval lookup_kvar set_locals globals dec_clock set_clock]in Mark.
rewrite Ptr in Mark;destruct(_<=?_)in Mark;[injection Mark as <- <-|discriminate Mark].
lazymatch type of Tail with evaluate(_,?st)=_=>set(start:=st)in * end.
assert(Entry:array_cursor start hp 0).
{ unfold array_cursor,array_base;change(416*0)with 0;rewrite(proj1 WORD_ADD_0),N.add_0_r;auto. }
destruct(allocated_tail array_names initialized_body hp 0 start last ret Entry Tail)
as(en & finish & (MapE & _ & (_ & Upper & _) & Offset) & Locals & Before & End & After).
assert(Space:inverse_space hp).
{ destruct Bounds as(Low & _ & Align);split;[exact Low|split;[|exact Align]].
rewrite Offset in Upper;exact Upper. }
exists en,finish;refine(conj MapE(conj _ (conj _ (conj Before(conj End After))))).
- intros key Member;apply In_nth_error in Member as(idx & Item).
exists(array_base hp(N.of_nat idx));split.
+ exact(six_bindings en hp _ Locals key idx Item).
+ assert(I:(idx<length array_names)%nat)by(apply nth_error_Some;rewrite Item;discriminate).
change((idx<6)%nat)in I;exact(inverse_region hp(N.of_nat idx)Space ltac:(lia)).
- unfold has_word in *;rewrite Locals.
unfold start;cbn[array_names map bind_arrays set_var set_locals locals].
rewrite !FLOOKUP_UPDATE;exact Out.
Qed.
End Qz1b95.

Module Qz1b96.
Import Base Classical.
Import words.
Import finite_map.
Import list.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz2ef.
Import Qz319 Qz1b91 Qz1b92 Qz1b94 Qz2ea Qz1b95 Qz309 Qz1e Qz465 Qz463 Qz15 Qz45f Qz26 Qz30f Qz1dd Qz1e3 Qz1257 Qz8e Qzb Qzf Qzd Qz953 Qzc7 Qz959 Qz95a Qz16ca Qz1265 Qz1d0.

Open Scope N_scope.
Local Opaque evaluate.

Local Example outer_is_euclid:inverse_outer_loop=euclid_outer.
Proof. reflexivity. Qed.

Local Example inverse_prefix_preserves_slots:
forallb(fun k=>framed k inverse_prefix)(strlit "d"::array_names)=true.
Proof. vm_compute;reflexivity. Qed.

Local Example inverse_prefix_no_ret:no_return inverse_prefix=true.
Proof. vm_compute;reflexivity. Qed.

Local Example inverse_outer_no_ret:no_return euclid_outer=true.
Proof. vm_compute;reflexivity. Qed.

Local Example inverse_quiet:evm_quiet_fn(strlit "fq12_inv")=true.
Proof. vm_compute;reflexivity. Qed.

Local Example inverse_decl:FLOOKUP guest_table(strlit "fq12_inv")=
Some([(strlit "d",One);(strlit "a",One)],(function_body guestFn_fq12_inv,One)).
Proof. vm_compute;reflexivity. Qed.

Local Lemma inverse_initial_code input ctxt initial:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->code initial=guest_table.
Proof. intro D;exact(evaluate_decls_functions _ guestAst initial D). Qed.

Local Opaque guest_table inverse_prefix inverse_post euclid_outer.

Local Lemma inverse_prefix_preserves_key {F}(s t:state 64 F) key:
In key(strlit "d"::array_names) ->evaluate(inverse_prefix,s)=(None,t) ->
FLOOKUP(locals t)key=FLOOKUP(locals s)key.
Proof.
intros Member Run.
exact(framed_sound key inverse_prefix
(proj1(forallb_forall _ _)inverse_prefix_preserves_slots key Member) _ _ _ Run Logic.I).
Qed.

Theorem returning_pairing_inverse_frame {F}(s t:state 64 F) ret out a:
mapped s ->heap_in_range s ->has_word s(strlit "d")out ->
w2n out+384<=scratchStart ->scratchStart<=w2n a ->
evaluate(function_body guestFn_fq12_inv,s)=(Some(panSem.Return ret),t) ->
memory t a=memory s a.
Proof.
intros Map Arena D Dest Above Run.
destruct(returning_inverse_allocated_tail s t ret out Map Arena D Run)
as(en & last & MapE & Rooms & Dx & Before & Tail & Mem).
rewrite inverse_split_at_allocations,outer_is_euclid in Tail.
destruct(seq_return_after _ _ _ _ _
(fun u v w E=>no_return_sound(inverse_prefix,u)inverse_prefix_no_ret _ _ E w eq_refl)Tail)
as(mid & Prefix & LoopPost).
destruct(seq_return_after _ _ _ _ _
(fun u v w E=>no_return_sound(euclid_outer,u)inverse_outer_no_ret _ _ E w eq_refl)LoopPost)
as(after & Loop & Post).
assert(Slots:inverse_locals mid out).
{ split.
- unfold has_word in *;rewrite(inverse_prefix_preserves_key en mid(strlit "d")
(or_introl eq_refl)Prefix);exact Dx.
- intros key Member;destruct(Rooms key Member)as(base & Bound & Span).
exists base;split;[|exact Span].
unfold has_word in *;rewrite(inverse_prefix_preserves_key en mid key(or_intror Member)Prefix);exact Bound. }
assert(MapM:mapped mid)by exact(mapped_preserved _ _ _ _ Prefix MapE).
destruct(euclid_outer_preserves_layout mid after out a MapM Slots Above Loop)as((Da & Ra) & Kept).
assert(MapA:mapped after)by exact(mapped_preserved _ _ _ _ Loop MapM).
pose proof(inverse_fixed_phase_keeps_cell inverse_prefix en out a (or_introl eq_refl)
(proj1 MapE)Rooms Dx Dest Above None mid Prefix Logic.I)as Init.
pose proof(inverse_fixed_phase_keeps_cell inverse_post after out a (or_intror eq_refl)
(proj1 MapA)Ra Da Dest Above (Some(panSem.Return ret))last Post Logic.I)as Final.
rewrite Mem,Final,Kept,Init,Before;reflexivity.
Qed.

Theorem pairing_inverse_invocation_frame {F}(s:state 64 F) args body ls rt a:
mapped s ->heap_in_range s ->scratchStart<=w2n a ->
Qz1d0.entry_call s(strlit "fq12_inv")args body ls rt ->
(exists dst src addr,args=[dst;src] /\eval s dst=Some(ValWord addr) /\
w2n addr+384<=scratchStart) ->
invocation_cell_post a s body ls.
Proof.
intros Map Arena Above Entry (dst & src & addr & -> & Addr & Fit) r t Run Flow.
pose proof(proj1 Map)as Code.
destruct(quiet_call_finishes_as_return s t (strlit "fq12_inv") _ body ls rt r
Code inverse_quiet Entry Run Flow)as(ret & ->).
destruct(checked_scalar_call_argument s (strlit "fq12_inv")[dst;src] body ls rt
_ _ _ 0%nat(strlit "d")dst Code Entry inverse_decl eq_refl eq_refl)as(w & -> & Actual & Dest).
rewrite Addr in Actual;injection Actual as <-.
exact(returning_pairing_inverse_frame (set_locals ls(dec_clock s))t ret addr a Map Arena Dest Fit Above Run).
Qed.

Local Example inverse_heap_mark:
Qz463.heap_observer(function_body guestFn_fq12_inv)=true.
Proof. reflexivity. Qed.

Theorem initialized_inverse_invocation_frame input ctxt initial k p s args body ls rt a:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
reached Qz15.entry_call (set_clock k initial)p s ->
calls_here p(strlit "fq12_inv")args ->scratchStart<=w2n a ->
code s=guest_table ->Qz1d0.entry_call s(strlit "fq12_inv")args body ls rt ->
(exists dst src addr,args=[dst;src] /\eval s dst=Some(ValWord addr) /\
w2n addr+384<=scratchStart) ->
invocation_cell_post a s body ls.
Proof.
intros Decls Visit Called Above Code Entry Dest.
set(start:=set_clock k initial)in *.
assert(Map:mapped start).
{ split.
- change(code initial=guest_table);exact(inverse_initial_code input ctxt initial Decls).
- change(memaddrs initial=ordinaryDomain);exact(declaration_domain guestAst _ initial Decls). }
pose proof(Qz45f.declaration_base _ _ _ Decls)as Base.
assert(Body:body=function_body guestFn_fq12_inv).
{ destruct(Dest)as(dst & src & addr & -> & _ & _).
destruct(checked_scalar_call_argument s (strlit "fq12_inv")[dst;src] body ls rt
_ _ _ 0%nat(strlit "d")dst Code Entry inverse_decl eq_refl eq_refl)as(w & Exact & _).
exact Exact. }
subst body.
assert(Entered:reached Qz15.entry_call start(function_body guestFn_fq12_inv)(set_locals ls(dec_clock s))).
{ exact(reached_child _ _ _ _ _ _ Visit(call_child p s _ args _ ls rt Called Entry)). }
pose proof(source_observer_heap start _ _ Map Base inverse_heap_mark Entered)as Cursor.
exact(pairing_inverse_invocation_frame s args _ ls rt a(path_mapped _ _ _ _ Map Visit)
Cursor Above Entry Dest).
Qed.
End Qz1b96.

Module Qz1b97.
Import Qz16d1.
Import Base Classical.
Import words.
Import finite_map.
Import list.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz1b85 Qz78f Qz13ba Qz13c0 Qz16c5 Qz1b86 Qz1b87 Qz1b88 Qz1b89 Qz1b8b Qz1b90 Qz1b96 Qz16db Qz16ca Qz16af Qz37d Qz257 Qz136 Qz15 Qz1d0 Qz30f Qz1dd Qzf Qzd Qz1e3 Qz1257 Qz125c Qz3c6 Qz483 Qzfe8 SiteEm.

Open Scope N_scope.
Local Opaque evaluate.

Local Definition dispatch_cases:=closed++closed2++closed3++[b2R]++
closed5++[strlit "pre_modexp"].
Local Example portable_cases_checked:
forallb(fun f=>memb f dispatch_cases)portable_precompile_names=true.
Proof. vm_compute;reflexivity. Qed.

Local Lemma portable_cases f:portable_precompile f=true ->
In f closed \/In f closed2 \/In f closed3 \/f=b2R \/In f closed5 \/f=strlit "pre_modexp".
Proof.
unfold portable_precompile;rewrite existsb_exists;intros(g & In & Eq).
apply bool_decide_spec in Eq;subst g.
pose proof(memb_in _ _ (proj1(forallb_forall _ _)portable_cases_checked f In))as Cases.
unfold dispatch_cases in Cases;repeat rewrite in_app_iff in Cases.
cbn[List.In]in Cases;intuition congruence.
Qed.

Local Example dispatch_keeps_ev:leaves_active(strlit "run_precompile")=true.
Proof. vm_compute;reflexivity. Qed.

Local Lemma declared_code input ctxt initial k:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
code(set_clock k initial)=guest_table.
Proof. intro D;change(code initial=guest_table);exact(evaluate_decls_functions _ _ _ D). Qed.
Local Opaque guest_table.

Theorem initialized_dispatch_keeps_observed_cell input ctxt initial k site caller args ls rt ev a r t:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
reached Qz15.entry_call (set_clock k initial)site caller ->
calls_here site(strlit "run_precompile")args ->
Qz1d0.entry_call caller(strlit "run_precompile")args precompile_dispatch ls rt ->
FLOOKUP(globals caller)(strlit "ev")=Some(ValWord ev) ->
frame_record ev ->scratchStart<=w2n a ->
precompile_observed_cell ev a ->
let en:=set_locals ls(dec_clock caller)in
@modular_division_memory_frame HostMemory.HostMemory a ->
evaluate(precompile_dispatch,en)=(r,t) ->finish_or_error r ->
memory t a=memory caller a.
Proof.
intros Decls Visit Here Entry Active Record Above Outside en Modexp Run Flow.
pose proof(declared_code input ctxt initial k Decls)as C0.
pose proof(path_code _ _ C0 _ _ Visit)as Code.
assert(Dispatch:reached Qz15.entry_call(set_clock k initial)precompile_dispatch en).
{ exact(reached_child _ _ _ _ _ _ Visit(call_child site caller _ args _ ls rt Here Entry)). }
pose proof(allowed_callee _ _ (proj1 active_writer_table) _ _ _ _ _ _ Code Entry dispatch_keeps_ev)
as Preserve.
pose proof(dispatch_keeps_assertion en t r (word_points_to a(memory caller a)) Code)as Frame.
refine(Frame _ Run Flow _);[|reflexivity].
intros p s f actual bd als art _ At Called Name Enter addr Eq.
change(addr=a)in Eq;subst addr.
assert(Actual:reached Qz15.entry_call(set_clock k initial)p s).
{ exact(reached_trans _ _ _ _ _ _ Dispatch At). }
assert(Current:FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev)).
{ rewrite(proj2(reached_keeps_key _ _ (proj1 active_writer_table) precompile_dispatch en
p s Code Preserve At));exact Active. }
pose proof(path_code precompile_dispatch en Code p s At)as Cs.
pose proof(Qz125c.entry_body s f actual bd als art Cs Enter)as ->.
destruct(portable_cases f Name)as[B1|[B2|[B3|[B4|[B5|Exp]]]]].
- exact(initialized_batch1_whole_frame_observed input ctxt initial k p s f actual als art ev a
Decls Actual B1 Called Enter Current Record Above Outside).
- exact(initialized_batch2_whole_frame_observed input ctxt initial k p s f actual als art ev a
Decls Actual B2 Called Enter Current Record Above Outside).
- exact(initialized_batch3_whole_frame_observed input ctxt initial k p s f actual als art ev a
Decls Actual B3 Called Enter Current Record Above Outside).
- subst f;exact(initialized_batch4_whole_frame_observed input ctxt initial k p s actual als art ev a
Decls Actual Called Enter Current Record Above Outside).
- refine(initialized_batch5_whole_frame_observed input ctxt initial k p s f actual als art ev a
Decls Actual B5 Called Enter Current Record Above Outside _).
intros q u inverse_args inv ils irt Route CallInverse Cu InverseEntry Target.
assert(InverseSite:reached Qz15.entry_call (set_clock k initial)q u).
{ eapply reached_trans;[|exact Route].
exact(reached_child _ _ _ _ _ _ Actual(call_child p s f actual _ als art Called Enter)). }
exact(initialized_inverse_invocation_frame input ctxt initial k q u inverse_args inv ils irt a Decls
InverseSite CallInverse Above Cu InverseEntry Target).
- subst f;exact(initialized_modexp_batch7_frame_observed input ctxt initial k p s actual als art ev a
Decls Actual Called Enter Current Record Above Outside Modexp).
Qed.

Theorem initialized_dispatch_keeps_cell input ctxt initial k site caller args ls rt ev a r t:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
reached Qz15.entry_call (set_clock k initial)site caller ->
calls_here site(strlit "run_precompile")args ->
Qz1d0.entry_call caller(strlit "run_precompile")args precompile_dispatch ls rt ->
FLOOKUP(globals caller)(strlit "ev")=Some(ValWord ev) ->
frame_record ev ->scratchStart<=w2n a ->
(w2n a<w2n ev \/w2n ev+280<=w2n a) ->
let en:=set_locals ls(dec_clock caller)in
@modular_division_memory_frame HostMemory.HostMemory a ->
evaluate(precompile_dispatch,en)=(r,t) ->finish_or_error r ->
memory t a=memory caller a.
Proof.
intros D At Call Entry Active Fr Above Outside.
exact (initialized_dispatch_keeps_observed_cell input ctxt initial k site caller args ls rt ev a r t
D At Call Entry Active Fr Above (or_introl Outside)).
Qed.
End Qz1b97.

Module Qz1b98.
Import Base Classical.
Import words alignment.
Import finite_map.
Import list.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Parameters.
Import Qz96 Qz1255 Qz953 Qz16cb Qz16af Qz37d Qz257 Qz136 Qzef6 Qz957 Qz1d0 Qz1dd Qzf Qzd Qz1257 Qz13c1 Qz1029 Qz255 Qz958 Qzef9 Qz16ca Qz256 Qz30f.

Open Scope N_scope.

(* Check the entire width of each ev-relative store against the message pointer, log, deletion and access handles
   and the operand-stack base, height and capacity. Local declarations determine aggregate widths. *)
Fixpoint ev_stores_avoid_handles_log (se:senv)(p:prog 64):bool:=
match p with
|Seq a b|If _ a b=>ev_stores_avoid_handles_log se a && ev_stores_avoid_handles_log se b
|While _ b=>ev_stores_avoid_handles_log se b
|Dec key sh _ b|DecCall key sh _ _ b=>ev_stores_avoid_handles_log((key,sh)::se)b
|Call(Some(_,Some(_,(key,b))))_ _=>ev_stores_avoid_handles_log(srem key se)b
|Store dst value=>match ev_offset dst with
|None=>true
|Some offset=>match vsize se value with
|Some count=>(w2n offset+8*count<=?8) ||
((24<=?w2n offset) && (w2n offset+8*count<=?88)) ||
((96<=?w2n offset) && (w2n offset+8*count<=?112)) ||
((120<=?w2n offset) && (w2n offset+8*count<=?136)) ||
((144<=?w2n offset) && (w2n offset+8*count<=?168)) ||
((184<=?w2n offset) && (w2n offset+8*count<=?232)) ||
((240<=?w2n offset) && (w2n offset+8*count<=?280))
|None=>false
end
end
|_=>true
end.

Local Lemma ev_stores_avoid_handles_step_log {F} p(s:state 64 F) q u se:
ev_stores_avoid_handles_log se p=true ->sok se s ->lchild p s q u ->
exists se',ev_stores_avoid_handles_log se' q=true /\sok se' u.
Proof.
intros Check Shape Step;destruct Step;cbn[ev_stores_avoid_handles_log]in Check.
- exists((x,sh)::se);split;[exact Check|exact(sok_cons _ _ _ _ _ Shape(eq_sym H0))].
- exists se;apply andb_true_iff in Check;tauto.
- exists se;apply andb_true_iff in Check as[_ Right];split;[exact Right|].
exact(sok_SP se s u Shape(run_keeps_shapes(p,s)None u H (or_introl eq_refl))).
- exists se;apply andb_true_iff in Check as[Left Right];split;[destruct(negb _);assumption|exact Shape].
- exists se;exact(conj Check Shape).
- exists se;split;[exact Check|].
exact(sok_SP se(dec_clock s)u Shape(run_keeps_shapes(p,dec_clock s)r u H2
ltac:(destruct H3 as[->| ->];[left|right;right];reflexivity))).
- exists(srem key se);split;[exact Check|].
apply(sok_rem se s _ key Shape);intros x Apart.
rewrite set_var_key by(intro Eq;apply Apart;exact(eq_sym Eq));reflexivity.
- exists((key,sh)::se);split;[exact Check|].
exact(sok_cons se(set_locals(locals s)u)key sh val Shape H1).
Qed.

Local Lemma ev_stores_avoid_handles_at_log {F} root(start s:state 64 F) se p:
ev_stores_avoid_handles_log se root=true ->sok se start ->lreach root start p s ->
exists se',ev_stores_avoid_handles_log se' p=true /\sok se' s.
Proof.
intros Check Shape At.
induction At as[|a u b t Path [se' [Ok Exact]] Edge];[exists se;auto|].
exact(ev_stores_avoid_handles_step_log a u b t se' Ok Exact Edge).
Qed.

Theorem lexical_ev_store_avoids_handles_log {F} root(start s:state 64 F) se dst value offset v:
ev_stores_avoid_handles_log se root=true ->sok se start ->
lreach root start (Store dst value) s ->
ev_offset dst=Some offset ->eval s value=Some v ->
w2n offset+8*LENGTH(flatten v)<=8 \/
(24<=w2n offset /\ w2n offset+8*LENGTH(flatten v)<=88) \/
(96<=w2n offset /\ w2n offset+8*LENGTH(flatten v)<=112) \/
(120<=w2n offset /\ w2n offset+8*LENGTH(flatten v)<=136) \/
(144<=w2n offset /\ w2n offset+8*LENGTH(flatten v)<=168) \/
(184<=w2n offset /\ w2n offset+8*LENGTH(flatten v)<=232) \/
(240<=w2n offset /\ w2n offset+8*LENGTH(flatten v)<=280).
Proof.
intros Check Shape At Offset Value.
destruct(ev_stores_avoid_handles_at_log root start s se _ Check Shape At)as(se' & Test & Exact).
cbn[ev_stores_avoid_handles_log]in Test;rewrite Offset in Test.
destruct(vsize se' value)as[count|]eqn:Size;[|discriminate Test].
rewrite(vsize_sound se' s value v count Exact Value Size).
rewrite !orb_true_iff, !andb_true_iff, !N.leb_le in Test; tauto.
Qed.
Local Example precompile_handle_table_log:
forallb(fun item=>negb(precompile_reachable(fst item)) ||
ev_stores_avoid_handles_log(fst(snd item))(fst(snd(snd item))))(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.

Local Opaque evaluate guest_table.
Local Strategy opaque [precompile_reachable].
Local Lemma entered_handle_check_log {F}(s:state 64 F) f args body ls rt:
code s=guest_table ->precompile_reachable f=true ->
Qz1d0.entry_call s f args body ls rt ->ev_stores_avoid_handles_log(params f)body=true.
Proof.
intros Code Reach(vs & Args & Lookup & Tick).
unfold lookup_code in Lookup;rewrite Code in Lookup.
destruct(FLOOKUP guest_table f)as[[ps[p result_shape]]|]eqn:D;[|discriminate Lookup].
destruct(_&&_)%bool in Lookup;[injection Lookup as <- _ _|discriminate Lookup].
pose proof(proj1(forallb_forall _ _)precompile_handle_table_log _
(Qz958.guest_table_in _ _ D))as Checked.
cbn[fst snd]in Checked;rewrite Reach in Checked.
unfold params;rewrite D;exact Checked.
Qed.

Import Qz16cc Qzfd9.
Theorem precompile_handle_store_log {F}
(caller u:state 64 F) f args body ls rt e value offset dst v ev off:
code caller=guest_table ->portable_precompile f=true ->
Qz1d0.entry_call caller f args body ls rt ->
FLOOKUP(globals caller)(strlit "ev")=Some(ValWord ev) ->
reached body(set_locals ls(dec_clock caller))(Store e value)u ->
frame_record ev ->(off=88 \/ off=136 \/ off=112) ->
ev_offset e=Some offset ->eval u e=Some(ValWord dst) ->eval u value=Some v ->
misses_words (ev+n2w off)%w dst(flatten v).
Proof.
intros Code Name Entry Active Visit Record Outside Offset Address Value.
pose proof(portable_precompile_keeps_active caller f args body ls rt ev Code Name Entry Active _ _ Visit)
as At.
rewrite(ev_offset_eval u e offset ev dst Offset At Address).
assert (Safe : w2n offset+8*LENGTH(flatten v)<=8 \/
(24<=w2n offset /\ w2n offset+8*LENGTH(flatten v)<=88) \/
(96<=w2n offset /\ w2n offset+8*LENGTH(flatten v)<=112) \/
(120<=w2n offset /\ w2n offset+8*LENGTH(flatten v)<=136) \/
(144<=w2n offset /\ w2n offset+8*LENGTH(flatten v)<=168) \/
(184<=w2n offset /\ w2n offset+8*LENGTH(flatten v)<=232) \/
(240<=w2n offset /\ w2n offset+8*LENGTH(flatten v)<=280)).
{
destruct(activation_split body(set_locals ls(dec_clock caller))_ _ Visit)
as[Within|(p & s & g & actual & b & als & art & Site & Here & Call & Within)].
- exact(lexical_ev_store_avoids_handles_log body(set_locals ls(dec_clock caller))u(params f)e value offset v
(entered_handle_check_log caller f args body ls rt Code(portable_precompile_reachable f Name)Entry)
(entry_sok caller f args body ls rt Code Entry)Within Offset Value).
- assert(Cs:code s=guest_table).
{ exact(path_code body(set_locals ls(dec_clock caller))Code p s Site). }
pose proof(portable_precompile_callees caller f args body ls rt Code Name Entry p s g actual Site Here)
as Reach.
exact(lexical_ev_store_avoids_handles_log b(set_locals als(dec_clock s))u(params g)e value offset v
(entered_handle_check_log s g actual b als art Cs Reach Call)
(entry_sok s g actual b als art Cs Call)Within Offset Value). }
pose proof (proj1 (proj2 Record)) as Bound.
change scratchEnd with 2965299200 in Bound.
rewrite LENGTH_length in Safe.
apply outside_misses; rewrite !frame_slot_offset by
(change (dimword 64) with 18446744073709551616; lia).
- change (dimword 64) with 18446744073709551616; lia.
- lia.
Qed.
End Qz1b98.

Module Qz1b99.
Import Base Classical.
Import words alignment.
Import finite_map.
Import list.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Parameters.
Import Qz16c9 Qz16cb Qz16af Qz37d Qz257 Qz136 Qzef6 Qz957 Qz1d0 Qz1dd Qzf Qzd Qz1257 Qz13c1 Qz1029 Qz255 Qz958 Qzef9 Qz16ca Qz256 Qz30f.

Open Scope N_scope.

Import Qz16cd Qz16cc Qz96.
(* An observed word may be an access handle or an operand-stack field, or it
   may lie outside the active frame as in the original precompile summaries. *)
Import Qz16d1 Qz1b98.

(* The observed cells widened by the frame's log and deletion handles and message pointer. *)
Definition precompile_observed_cell_lh (ev a:word 64) :=
precompile_observed_cell ev a \/(exists off, (off=88 \/ off=136 \/ off=112) /\ a=(ev+n2w off)%w).

Theorem precompile_observed_store_lh {F}
(caller u:state 64 F) f args body ls rt e value offset dst v ev a:
code caller=guest_table ->portable_precompile f=true ->
Qz1d0.entry_call caller f args body ls rt ->
FLOOKUP(globals caller)(strlit "ev")=Some(ValWord ev) ->
reached body(set_locals ls(dec_clock caller))(Store e value)u ->
frame_record ev ->precompile_observed_cell_lh ev a ->
ev_offset e=Some offset ->eval u e=Some(ValWord dst) ->eval u value=Some v ->
misses_words a dst(flatten v).
Proof.
intros C Family Entry Active Reach Fr [Old|(i & Off & ->)] Offset Address Value.
- exact (precompile_observed_store caller u f args body ls rt e value offset dst v ev a
C Family Entry Active Reach Fr Old Offset Address Value).
- exact (precompile_handle_store_log caller u f args body ls rt e value offset dst v ev i
C Family Entry Active Reach Fr Off Offset Address Value).
Qed.

Theorem portable_precompile_observed_cell_lh {F}
summary (caller:state 64 F) f args body ls rt ev a:
code caller=guest_table ->portable_precompile f=true ->
Qz1d0.entry_call caller f args body ls rt ->
FLOOKUP(globals caller)(strlit "ev")=Some(ValWord ev) ->
frame_record ev ->scratchStart<=w2n a ->
precompile_observed_cell_lh ev a ->
let en:=set_locals ls(dec_clock caller)in
(forall b entry dst value s ptr v,act summary body en b entry (Store dst value) s ->
ev_offset dst=None ->eval s dst=Some(ValWord ptr) ->eval s value=Some v ->
w2n ptr+8*LENGTH(flatten v)<=scratchStart) ->
(forall b entry dst value s ptr,act summary body en b entry (StoreByte dst value) s ->
eval s dst=Some(ValWord ptr) ->w2n ptr+1<=scratchStart) ->
(forall b entry site s g actual pc ls0 sh0,
act summary body en b entry site s ->calls_here site g actual ->summary g=true ->
Qz1d0.entry_call s g actual pc ls0 sh0 ->invocation_cell_post a s pc ls0) ->
invocation_cell_post a caller body ls.
Proof.
intros Code Name Entry Active Record Above Outside en Raw Bytes Called r t Run Flow.
refine(activation_keeps_cell summary body en a Code
(checked_callee _ _ _ _ _ _ Code Entry)
(portable_precompile_handlers caller f args body ls rt Code Name Entry)
_ Called r t Run _).
- intros b entry p s At.
destruct p;try exact Logic.I.
+ intros dst v Address Value.
destruct(ev_offset e)as[offset|]eqn:Place.
* exact(precompile_observed_store_lh caller s f args body ls rt e e0 offset dst v ev a
Code Name Entry Active (act_reached _ _ _ _ _ _ _ At) Record Outside Place Address Value).
* apply misses_below.
pose proof(Raw b entry e e0 s dst v At Place Address Value);lia.
+ intros dst Address Same;apply(f_equal w2n)in Same.
unfold byte_align in Same;rewrite w2n_align in Same.
change(w2n a=w2n dst/8*8)in Same.
pose proof(Bytes b entry e e0 s dst At Address);lia.
- destruct r as[[| | | |ret|tag payload|event]|];first[exact Flow|exact Logic.I].
Qed.

Import Qz16ca Qz16ce Qz1264 Qz16cf Qz1265 Qz95a Qz959 Qz2e6 Qz136 Qz256 Qz255 Qzfe8 SiteEm Qz1d0 Qzf Qzd.

Import Qz16d0.
Local Example buffer_read_quiet:evm_quiet_fn(strlit "buffer_read")=true.
Proof. vm_compute;reflexivity. Qed.

Local Example scratch_narrow:scratchStart+32<dimword 64.
Proof. vm_compute;reflexivity. Qed.

Theorem standard_helper_observed_cell_lh {F}(s:state 64 F) f args body ls rt ev a rs:
code s=guest_table ->standard_precompile_helper f=true ->
Qz1d0.entry_call s f args body ls rt ->
FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->
frame_record ev ->scratchStart<=w2n a ->
precompile_observed_cell_lh ev a ->
wreq1 f args=Some rs ->
(forall e n addr,In(e,n)rs ->eval s e=Some(ValWord addr) ->w2n addr+n<=scratchStart) ->
invocation_cell_post a s body ls.
Proof.
intros Code Standard Entry Active Record Above Outside Need Fits.
destruct Outside as [Old|(off & Handle & ->)].
{ exact (standard_helper_observed_cell s f args body ls rt ev a rs Code Standard Entry Active Record Above Old Need Fits). }
set (a := (ev+n2w off)%w) in *.
unfold standard_precompile_helper in Standard;repeat rewrite orb_true_iff in Standard.
destruct Standard as[[Heap|Scalar]|Mem].
- intros r t Run _;exact(heap_helper_keeps_cell s t f args body ls rt r Code Heap Entry Run a).
- apply(invocation_cell_from_stores s f args body ls rt a Code Entry).
exact(checked_scalar_writer_stores s f args body ls rt scratchStart rs
(memb_in _ _ Scalar)Code Entry Need Fits(N.le_refl _)ltac:(pose proof scratch_narrow;lia)a Above).
- apply memb_in in Mem;cbn[map In]in Mem;destruct Mem as[<-|[<-|[<-|[<-|[]]]]].
+ apply(invocation_cell_from_stores s _ args body ls rt a Code Entry).
exact(checked_memzero_stores s args body ls rt scratchStart rs Code Entry Need Fits scratch_narrow a Above).
+ apply(invocation_cell_from_stores s _ args body ls rt a Code Entry).
exact(checked_memcpy_stores s args body ls rt scratchStart rs Code Entry Need Fits scratch_narrow a Above).
+ intros r t Run Flow.
destruct(quiet_call_finishes_as_return s t (strlit "buffer_read") args body ls rt r Code
buffer_read_quiet Entry Run Flow)as(ret & ->).
exact(proj2(checked_buffer_read_effect s t args body ls rt ret scratchStart rs
Code Entry Need Fits scratch_narrow Run)a Above).
+ intros r t Run Flow.
refine(charge_gas_keeps_cell s t args body ls rt r ev Code Active Entry Run Flow a _ _).
all:intro Eq;apply(f_equal w2n)in Eq;unfold a in Eq;rewrite !frame_address in Eq
by (destruct Record as(_ & Room & _);unfold scratchEnd in Room;
change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
End Qz1b99.

Module Qz1b9a.
Import Qz16d1.
Import Base Classical.
Import words.
Import finite_map.
Import list.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import SourceSemantics Parameters.
Import Qz13ba Qz16c5 Qz1b86 Qz1264 Qz1257 Qz16b9 Qz16da Qz16af Qz1259 Qz16cc Qz16d0 Qz16d2 Qz16ca Qz136 Qz15 Qz1d0 Qz30f Qz1dd Qzf Qzd Qz1e.

Open Scope N_scope.
Local Opaque evaluate.

Import Qz1b89 Qz1b99.
Local Example batch1_call_check_lh:
forallb(fun r=>checked_activation_calls isW1
(Qz13ba.bodyof r)(rootS r)standard_precompile_helper)closed=true.
Proof. vm_compute;reflexivity. Qed.

Local Example batch4_call_check_lh:
checked_activation_calls isW3
(Qz13ba.bodyof b2R)b2S standard_precompile_helper=true.
Proof. vm_compute;reflexivity. Qed.

Local Lemma batch1_portable_lh r:In r closed ->portable_precompile r=true.
Proof.
cbn[closed map In];intro Seen.
repeat destruct Seen as[<-|Seen];try contradiction;vm_compute;reflexivity.
Qed.

Local Example scratch_word_lh:scratchStart<dimword 64.
Proof. vm_compute;reflexivity. Qed.

Local Strategy opaque [b2S rootS].

Theorem initialized_batch1_whole_frame_observed_lh input ctxt initial k site caller r args ls rt ev a:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
reached Qz15.entry_call (set_clock k initial)site caller ->
In r closed ->calls_here site r args ->
Qz1d0.entry_call caller r args(Qz13ba.bodyof r)ls rt ->
FLOOKUP(globals caller)(strlit "ev")=Some(ValWord ev) ->
frame_record ev ->scratchStart<=w2n a ->
precompile_observed_cell_lh ev a ->
invocation_cell_post a caller(Qz13ba.bodyof r)ls.
Proof.
intros Decls Visit Batch Here Entry Active Record Above Outside.
pose proof(batch1_portable_lh r Batch)as Name.
set(en:=set_locals ls(dec_clock caller)).
destruct(initialized_precompile_entry_layout input ctxt initial k site caller r args
(Qz13ba.bodyof r)ls rt Decls Visit Name Here Entry)
as(Map & _ & _ & _ & Heap).
assert(Code:code caller=guest_table)by exact(proj1 Map).
refine(portable_precompile_observed_cell_lh isW1 caller r args _ ls rt ev a Code Name Entry Active
Record Above Outside _ _ _).
- exact(act_store isW1 wreq1 spT _ [] scratchStart (Qz13ba.bodyof r)en [] []
(proj1 Map)scratch_word_lh(N.le_refl _)Heap(closed_chk r Batch)
(okG0 r scratchStart en)(okH0 _ _)(sok0 _)(closed_fall r Batch)).
- exact(closed_byte r scratchStart en Batch (proj1 Map)scratch_word_lh(N.le_refl _)Heap).
- intros b be p s f actual bd als art At Called Summary Enter.
pose proof(act_reached isW1 _ _ _ _ _ _ At)as AtSite.
pose proof(path_code _ _ (proj1 Map) _ _ AtSite)as Cs.
pose proof(activation_calls_sound isW1 (Qz13ba.bodyof r)en
(rootS r)standard_precompile_helper b be p s f actual (proj1 Map)
(proj1(forallb_forall _ _)batch1_call_check_lh r Batch)At Called Summary)as Standard.
pose proof(portable_precompile_keeps_active caller r args _ ls rt ev Code Name Entry Active _ _ AtSite)
as Current.
destruct(closed_wcall r scratchStart en Batch (proj1 Map)scratch_word_lh(N.le_refl _)Heap
b be p s f actual At Called Summary)as(rs & Need & Fits).
exact(standard_helper_observed_cell_lh s f actual bd als art ev a rs
Cs Standard Enter Current Record Above Outside Need Fits).
Qed.




Theorem initialized_batch4_whole_frame_observed_lh input ctxt initial k site caller args ls rt ev a:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
reached Qz15.entry_call (set_clock k initial)site caller ->
calls_here site b2R args ->
Qz1d0.entry_call caller b2R args(Qz13ba.bodyof b2R)ls rt ->
FLOOKUP(globals caller)(strlit "ev")=Some(ValWord ev) ->
frame_record ev ->scratchStart<=w2n a ->
precompile_observed_cell_lh ev a ->
invocation_cell_post a caller(Qz13ba.bodyof b2R)ls.
Proof.
intros Decls Visit Here Entry Active Record Above Outside.
assert(Name:portable_precompile b2R=true)by(vm_compute;reflexivity).
set(en:=set_locals ls(dec_clock caller)).
destruct(initialized_precompile_entry_layout input ctxt initial k site caller b2R args
(Qz13ba.bodyof b2R)ls rt Decls Visit Name Here Entry)
as(Map & Room & _ & _ & Heap).
assert(Code:code caller=guest_table)by exact(proj1 Map).
refine(portable_precompile_observed_cell_lh isW3 caller b2R args _ ls rt ev a Code Name Entry
Active Record Above Outside _ _ _).
- exact(actI_store isW3 wreq3 b2sp inB statT b2isp scratchStart(Qz13ba.bodyof b2R)en
[] [] (proj1 Map)scratch_word_lh(N.le_refl _)Heap(proj1 b2_ok)
(b4_HG scratchStart en (proj1 Map)Room)(okH4 _ _)(sok4 _)b4_fall).
- exact(closed4_byte scratchStart en (proj1 Map)scratch_word_lh(N.le_refl _)Heap Room).
- intros b be p s f actual bd als art At Called Summary Enter.
pose proof(act_reached isW3 _ _ _ _ _ _ At)as AtSite.
pose proof(path_code _ _ (proj1 Map) _ _ AtSite)as Cs.
pose proof(activation_calls_sound isW3 (Qz13ba.bodyof b2R)en
b2S standard_precompile_helper b be p s f actual (proj1 Map)
batch4_call_check_lh At Called Summary)as Standard.
pose proof(portable_precompile_keeps_active caller b2R args _ ls rt ev Code Name Entry Active _ _ AtSite)
as Current.
destruct(closed4_wcall scratchStart en (proj1 Map)scratch_word_lh(N.le_refl _)Heap Room
b be p s f actual At Called Summary)as(rs & Need & Fits).
unfold wreq3 in Need.
assert(NotSHA:bool_decide(f=strlit "sha256")=false).
{ apply Bool.not_true_iff_false;intro Same;apply bool_decide_spec in Same;
subst f;discriminate Standard. }
assert(NotRMD:bool_decide(f=strlit "ripemd160")=false).
{ apply Bool.not_true_iff_false;intro Same;apply bool_decide_spec in Same;
subst f;discriminate Standard. }
rewrite NotSHA,NotRMD in Need.
exact(standard_helper_observed_cell_lh s f actual bd als art ev a rs
Cs Standard Enter Current Record Above Outside Need Fits).
Qed.
End Qz1b9a.

Module Qz1b9b.
Import Qz16d1.
Import Base Classical.
Import words.
Import finite_map.
Import list.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import SourceSemantics Parameters.
Import Qz13c0 Qz13ba Qz1264 Qz1257 Qz16da Qz16af Qz1259 Qz16cc Qz16d0 Qz16d2 Qz16ca Qz136 Qz1b8a Qz13c1 Qz125c Qz248 Qz1e3 Qz959 Qz95a Qz15 Qz1d0 Qz30f Qz1dd Qzf Qzd Qz1e Qz3c6 Qzef6 Qz255 Qzfe8 SiteEm.

Open Scope N_scope.
Local Opaque evaluate.

Import Qz1b8b Qz1b99 Qz1b9a.
Local Definition division_callers_lh f:=memb f(strlit "divmnu"::dvC).
Local Definition byte_store_lh (p:prog 64):bool:=match p with StoreByte _ _=>true|_=>false end.
Local Example division_without_bytes_lh:
forallb(excluded_entry byte_store_lh division_callers_lh)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.

Local Definition signature_helper_lh f:=standard_precompile_helper f ||
bool_decide(f=strlit "divmnu") || bool_decide(f=strlit "keccak256").
Local Example signature_helpers_checked_lh:
forallb(fun r=>checked_activation_calls isW1 (Qz13ba.bodyof r)(rootS r)
signature_helper_lh)closed2=true.
Proof. vm_compute;reflexivity. Qed.

Local Lemma batch2_portable_lh r:In r closed2 ->portable_precompile r=true.
Proof. cbn[closed2 map In];intros[<-|[<-|[]]];vm_compute;reflexivity. Qed.
Local Example scratch_word_lh:scratchStart<dimword 64.
Proof. vm_compute;reflexivity. Qed.

Local Strategy opaque [rootS].
Local Opaque guest_table.

Theorem initialized_batch2_whole_frame_observed_lh input ctxt initial k site caller r args ls rt ev a:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
reached Qz15.entry_call (set_clock k initial)site caller ->
In r closed2 ->calls_here site r args ->
Qz1d0.entry_call caller r args(Qz13ba.bodyof r)ls rt ->
FLOOKUP(globals caller)(strlit "ev")=Some(ValWord ev) ->
frame_record ev ->scratchStart<=w2n a ->
precompile_observed_cell_lh ev a ->
invocation_cell_post a caller(Qz13ba.bodyof r)ls.
Proof.
intros Decls Visit Batch Here Entry Active Record Above Outside.
pose proof(batch2_portable_lh r Batch)as Name.
set(en:=set_locals ls(dec_clock caller)).
destruct(initialized_precompile_entry_layout input ctxt initial k site caller r args
(Qz13ba.bodyof r)ls rt Decls Visit Name Here Entry)
as(Map & Room & _ & _ & Heap).
assert(Code:code caller=guest_table)by exact(proj1 Map).
refine(portable_precompile_observed_cell_lh isW1 caller r args _ ls rt ev a Code Name Entry Active
Record Above Outside _ _ _).
- exact(act_store isW1 wreq1 spT _ statT scratchStart (Qz13ba.bodyof r)en [] []
(proj1 Map)scratch_word_lh(N.le_refl _)Heap(c2_chk r Batch)
(c2_HG r scratchStart en Batch (proj1 Map)Room)(okH2 _ _)(sok2 _)(c2_fall r Batch)).
- exact(closed2_byte r scratchStart en Batch (proj1 Map)scratch_word_lh(N.le_refl _)Heap Room).
- intros b be p s f actual bd als art At Called Summary Enter.
pose proof(act_reached isW1 _ _ _ _ _ _ At)as AtSite.
pose proof(path_code _ _ (proj1 Map) _ _ AtSite)as Cs.
pose proof(activation_calls_sound isW1 (Qz13ba.bodyof r)en (rootS r)
signature_helper_lh b be p s f actual (proj1 Map)
(proj1(forallb_forall _ _)signature_helpers_checked_lh r Batch)At Called Summary)as Checked.
unfold signature_helper_lh in Checked;repeat rewrite orb_true_iff in Checked.
destruct Checked as[[Standard|Div]|Hash].
+ pose proof(portable_precompile_keeps_active caller r args _ ls rt ev Code Name Entry Active _ _ AtSite)
as Current.
destruct(closed2_wcall r scratchStart en Batch (proj1 Map)scratch_word_lh(N.le_refl _)Heap Room
b be p s f actual At Called Summary)as(rs & Need & Fits).
exact(standard_helper_observed_cell_lh s f actual bd als art ev a rs
Cs Standard Enter Current Record Above Outside Need Fits).
+ apply bool_decide_spec in Div;subst f.
apply(invocation_cell_from_stores s _ actual bd als art a Cs Enter).
split.
* intros de dv u dst v AtWrite Address Value.
destruct(ev_offset de)as[offset|]eqn:Place.
-- assert(Descendant:reached(Qz13ba.bodyof r)en(Store de dv)u).
{ eapply reached_trans;[|exact AtWrite].
eapply reached_child;[exact AtSite|exact(call_child p s _ actual bd als art Called Enter)]. }
exact(precompile_observed_store_lh caller u r args _ ls rt de dv offset dst v ev a
Code Name Entry Active Descendant Record Outside Place Address Value).
-- apply misses_below.
pose proof(closed2_divmnu_stores r scratchStart en Batch (proj1 Map)scratch_word_lh
(N.le_refl _)Heap Room Map b be p s actual bd als art de dv u dst v At Called Enter
AtWrite Place Address Value)as Bound.
exact(N.le_trans _ _ _ Bound Above).
* intros de dv u dst AtWrite _.
assert(Safe:excludes_site byte_store_lh division_callers_lh bd=true).
{ exact(excluded_body _ _ division_without_bytes_lh _ _ _ _ _ _ Cs Enter eq_refl). }
pose proof(excluded_reach _ _ division_without_bytes_lh bd(set_locals als(dec_clock s))
_ _ Cs Safe AtWrite)as Impossible.
discriminate Impossible.
+ apply bool_decide_spec in Hash;subst f;intros o t Run Flow.
destruct(quiet_call_finishes_as_return s t (strlit "keccak256") actual bd als art o Cs
ltac:(vm_compute;reflexivity)Enter Run Flow)as(ret & ->).
assert(Own:holds(word_points_to a(memory s a))(memory s))by reflexivity.
assert(Fits:forall addr,cells(word_points_to a(memory s a))addr ->scratchStart<=w2n addr).
{ intros addr Eq;change(addr=a)in Eq;subst;exact Above. }
exact(initialized_signature_keccak_keeps_assertion input ctxt initial k site caller r args ls rt
Decls Visit Batch Here Entry b be p s actual bd als art ret t At Called Enter Run
(word_points_to a(memory s a))Fits Own).
Qed.
End Qz1b9b.

Module Qz1b9c.
Import Qz16d1.
Import Base Classical.
Import words.
Import finite_map.
Import list.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import SourceSemantics Parameters.
Import Qz16c5 Qz13ba Qz1264 Qz1257 Qz16da Qz16af Qz1259 ShaEffect RmdEffect Qzb42 Qzb45 Qz16d5 Qz959 Qz95a Qz16cc Qz16cb Qz16d0 Qz16d2 Qz16ca Qz136 Qzef6 Qz15 Qz1d0 Qz30f Qz1dd Qzf Qzd Qz1e Qz9b Qz1a0 Qzfe8 SiteEm.

Open Scope N_scope.
Local Opaque evaluate.

Import Qz1b88 Qz1b99 Qz1b9a Qz1b9b.
Local Definition omitted3_lh := map strlit["divmnu";"keccak256"].
Local Example known_helpers_checked_lh:
forallb(fun f=>standard_precompile_helper f || memb f omitted3_lh)g1W=true.
Proof. vm_compute;reflexivity. Qed.

Local Example batch3_omits_lh:
forallb(fun r=>forallb(fun f=>checked_activation_arguments isW3
(Qz13ba.bodyof r)(rootS3 r) f (fun _=>false))omitted3_lh)closed3=true.
Proof. vm_compute;reflexivity. Qed.
Local Strategy opaque [rootS3].
Local Opaque guest_table.

Local Lemma batch3_helper_cases_lh f:isW3 f=true ->
standard_precompile_helper f=true \/f=strlit "sha256" \/f=strlit "ripemd160" \/In f omitted3_lh.
Proof.
unfold isW3;rewrite orb_true_iff;intros[Ordinary|Hash].
- unfold isW1 in Ordinary;apply memb_in in Ordinary.
pose proof(proj1(forallb_forall _ _)known_helpers_checked_lh f Ordinary)as Check.
apply orb_true_iff in Check as[Known|Other];[left;exact Known|].
right;right;right;apply memb_in;exact Other.
- apply memb_in in Hash;cbn[hashW map In]in Hash.
destruct Hash as[<-|[<-|[]]];auto.
Qed.
Local Lemma batch3_portable_lh r:In r closed3 ->portable_precompile r=true.
Proof. cbn[closed3 map In];intros[<-|[<-|[<-|[]]]];vm_compute;reflexivity. Qed.
Local Example scratch_word_lh:scratchStart<dimword 64.
Proof. vm_compute;reflexivity. Qed.

Theorem initialized_batch3_whole_frame_observed_lh input ctxt initial k site caller r args ls rt ev a:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
reached Qz15.entry_call (set_clock k initial)site caller ->
In r closed3 ->calls_here site r args ->
Qz1d0.entry_call caller r args(Qz13ba.bodyof r)ls rt ->
FLOOKUP(globals caller)(strlit "ev")=Some(ValWord ev) ->
frame_record ev ->scratchStart<=w2n a ->
precompile_observed_cell_lh ev a ->
invocation_cell_post a caller(Qz13ba.bodyof r)ls.
Proof.
intros Decls Visit Batch Here Entry Active Record Above Outside.
pose proof(batch3_portable_lh r Batch)as Name.
set(en:=set_locals ls(dec_clock caller)).
destruct(initialized_precompile_entry_layout input ctxt initial k site caller r args
(Qz13ba.bodyof r)ls rt Decls Visit Name Here Entry)
as(Map & Room & Sha & Rmd & Heap).
assert(Code:code caller=guest_table)by exact(proj1 Map).
refine(portable_precompile_observed_cell_lh isW3 caller r args _ ls rt ev a Code Name Entry Active
Record Above Outside _ _ _).
- intros b be de dv s dst v At Raw Address Value.
exact(act_store isW3 wreq3 spT3 _ statT scratchStart (Qz13ba.bodyof r)en [] []
(proj1 Map)scratch_word_lh(N.le_refl _)Heap(c3_chk r Batch)
(c3_HG r scratchStart en Batch (proj1 Map)Room)(okH3 _ _)(sok3 _)
(c3_fall r Batch)b be de dv s dst v At Raw Address Value).
- exact(closed3_byte r scratchStart en Batch (proj1 Map)scratch_word_lh(N.le_refl _)Heap Room).
- intros b be p s f actual bd als art At Called Summary Enter.
pose proof(act_reached isW3 _ _ _ _ _ _ At)as AtSite.
pose proof(path_code _ _ (proj1 Map) _ _ AtSite)as Cs.
destruct(batch3_helper_cases_lh f Summary)as[Standard|[Hash|[Ripe|Omitted]]].
+ pose proof(portable_precompile_keeps_active caller r args _ ls rt ev Code Name Entry Active _ _ AtSite)as Current.
destruct(closed3_wcall r scratchStart en Batch (proj1 Map)scratch_word_lh(N.le_refl _)Heap Room
b be p s f actual At Called Summary)as(rs & Need & Fits).
unfold wreq3 in Need.
assert(NotSHA:bool_decide(f=strlit "sha256")=false).
{ apply Bool.not_true_iff_false;intro Same;apply bool_decide_spec in Same;
subst f;discriminate Standard. }
assert(NotRMD:bool_decide(f=strlit "ripemd160")=false).
{ apply Bool.not_true_iff_false;intro Same;apply bool_decide_spec in Same;
subst f;discriminate Standard. }
rewrite NotSHA,NotRMD in Need.
exact(standard_helper_observed_cell_lh s f actual bd als art ev a rs
Cs Standard Enter Current Record Above Outside Need Fits).
+ subst f;intros o t Run Flow.
destruct(quiet_call_finishes_as_return s t (strlit "sha256") actual bd als art o Cs
ltac:(vm_compute;reflexivity)Enter Run Flow)as(ret & ->).
exact(proj2(closed3_sha256_effect r scratchStart en Batch (proj1 Map)scratch_word_lh
(N.le_refl _)Heap Room Map Sha b be p s actual bd als art ret t At Called Enter Run)a Above).
+ subst f;intros o t Run Flow.
destruct(quiet_call_finishes_as_return s t (strlit "ripemd160") actual bd als art o Cs
ltac:(vm_compute;reflexivity)Enter Run Flow)as(ret & ->).
exact(closed3_ripemd160_effect r scratchStart en Batch (proj1 Map)scratch_word_lh
(N.le_refl _)Heap Room Rmd b be p s actual bd als art ret t At Called Enter Run a Above).
+ exfalso.
pose proof(proj1(forallb_forall _ _)batch3_omits_lh r Batch)as Check.
exact(Bool.diff_false_true(activation_arguments_sound isW3 (Qz13ba.bodyof r)en
(rootS3 r) f (fun _=>false)b be p s actual (proj1 Map)
(proj1(forallb_forall _ _)Check f Omitted)At Called)).
Qed.
End Qz1b9c.

Module Qz1b9d.
Import Qz16d1.
Import Base Classical.
Import words.
Import finite_map.
Import list.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import SourceSemantics Parameters.
Import Qz1b87 Qz13ba Qz16c5 Qz1264 Qz1257 Qz16ba Qz1b8f Qz16af Qz16cc Qz16cb Qz16d0 Qz16d2 Qz1265 Qz16ca Qz136 Qz15 Qz1d0 Qz30f Qz1dd Qzf Qzd Qz1e3 Qz1e Qzfe8 SiteEm.

Open Scope N_scope.
Local Opaque evaluate.

Import Qz1b90 Qz1b99 Qz1b9a Qz1b9b Qz1b9c.
Local Definition pairing_helper_lh f:=standard_precompile_helper f ||
bool_decide(f=strlit "bn254_init") || bool_decide(f=strlit "fq12_inv").
Local Example pairing_helpers_checked_lh:
forallb(fun r=>checked_activation_calls isWB
(Qz13ba.bodyof r)nSB pairing_helper_lh)closed5=true.
Proof. vm_compute;reflexivity. Qed.

Local Lemma batch5_portable_lh r:In r closed5 ->portable_precompile r=true.
Proof. cbn[closed5 map In];intros[<-|[<-|[<-|[]]]];vm_compute;reflexivity. Qed.
Local Example scratch_word_lh:scratchStart<dimword 64.
Proof. vm_compute;reflexivity. Qed.
Local Strategy opaque [nSB].
Local Opaque guest_table.

Local Lemma entered_equivalent_operands_lh {F}(s:state 64 F) f args body ls rt rewrite_arg:
Qz1d0.entry_call s f args body ls rt ->
(forall e v,eval s e=Some v ->eval s(rewrite_arg e)=Some v) ->
Qz1d0.entry_call s f(map rewrite_arg args)body ls rt.
Proof.
intros(vs & Args & Lookup & Tick) Same.
exists vs;split;[|exact(conj Lookup Tick)].
clear Lookup Tick;revert vs Args;induction args as[|e args IH];intros vs Args;[exact Args|].
cbn[extra.OPT_MMAP map]in *.
destruct(eval s e)as[v|]eqn:Read;[|discriminate Args].
destruct(extra.OPT_MMAP(eval s)args)as[rest|]eqn:Reads;[|discriminate Args].
injection Args as <-;rewrite(Same _ _ Read),(IH _ eq_refl);reflexivity.
Qed.

Definition inverse_summary_lh {F}(s:state 64 F) args body ls rt a:Prop:=
code s=guest_table -> Qz1d0.entry_call s(strlit "fq12_inv")args body ls rt ->
(exists dst src addr,args=[dst;src] /\eval s dst=Some(ValWord addr) /\
w2n addr+384<=scratchStart) ->
invocation_cell_post a s body ls.

Theorem initialized_batch5_whole_frame_observed_lh input ctxt initial k site caller r args ls rt ev a:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
reached Qz15.entry_call (set_clock k initial)site caller ->
In r closed5 ->calls_here site r args ->
Qz1d0.entry_call caller r args(Qz13ba.bodyof r)ls rt ->
FLOOKUP(globals caller)(strlit "ev")=Some(ValWord ev) ->
frame_record ev ->scratchStart<=w2n a ->
precompile_observed_cell_lh ev a ->
let en:=set_locals ls(dec_clock caller)in
(forall p s actual body als art,reached(Qz13ba.bodyof r)en p s ->
calls_here p(strlit "fq12_inv")actual ->inverse_summary_lh s actual body als art a) ->
invocation_cell_post a caller(Qz13ba.bodyof r)ls.
Proof.
intros Decls Visit Batch Here Entry Active Record Above Outside en Inverse.
pose proof(batch5_portable_lh r Batch)as Name.
assert(Mark:portable_precompile_call site=true).
{ destruct site;cbn[calls_here]in Here;try contradiction;destruct Here as[-> _];exact Name. }
destruct(initialized_batch5_layout input ctxt initial k site caller r args ls rt
Decls Visit Batch Here Entry)as(Map & Heap & Statics).
assert(Code:code caller=guest_table)by exact(proj1 Map).
assert(Room:forall p s,reached(Qz13ba.bodyof r)en p s ->okG scratchStart statB s)
by(intros p s At;exact(proj2(Statics p s At))).
refine(portable_precompile_observed_cell_lh isWB caller r args _ ls rt ev a Code Name Entry Active
Record Above Outside _ _ _).
- exact(actA_store isWB wreqB nalts (fun g=>memb g nSB) statB scratchStart
(Qz13ba.bodyof r)en [] [] (proj1 Map)scratch_word_lh(N.le_refl _)Heap
(b5_root r Batch)Room(okH5 _ _)(sok5 _)(b5_fall)).
- exact(closed5_byte r scratchStart en Batch (proj1 Map)scratch_word_lh(N.le_refl _)Heap Room).
- intros b be p s f actual bd als art At Called Summary Enter.
pose proof(act_reached isWB _ _ _ _ _ _ At)as AtSite.
pose proof(path_code _ _ (proj1 Map) _ _ AtSite)as Cs.
pose proof(activation_calls_sound isWB (Qz13ba.bodyof r)en nSB
pairing_helper_lh b be p s f actual (proj1 Map)
(proj1(forallb_forall _ _)pairing_helpers_checked_lh r Batch)At Called Summary)as Checked.
unfold pairing_helper_lh in Checked;repeat rewrite orb_true_iff in Checked.
destruct Checked as[[Standard|Init]|Invert].
+ pose proof(portable_precompile_keeps_active caller r args _ ls rt ev Code Name Entry Active _ _ AtSite)
as Current.
destruct(closed5_wcall r scratchStart en Batch (proj1 Map)scratch_word_lh(N.le_refl _)Heap Room
b be p s f actual At Called Summary)as(ie & rs & _ & Need & Fits & Same).
assert(Ordinary:forall name,In name(map strlit["bn254_init";"fq12_inv";"sha256";"ripemd160"]) ->
bool_decide(f=name)=false).
{ intros name Member;apply Bool.not_true_iff_false;intro SameName.
apply bool_decide_spec in SameName;subst f;cbn[map In]in Member.
destruct Member as[<-|[<-|[<-|[<-|[]]]]];discriminate Standard. }
unfold wreqB,wreq3 in Need.
rewrite(Ordinary (strlit "bn254_init") ltac:(cbn[map In];auto)),
(Ordinary (strlit "fq12_inv") ltac:(cbn[map In];auto)),
(Ordinary (strlit "sha256") ltac:(cbn[map In];auto)),
(Ordinary (strlit "ripemd160") ltac:(cbn[map In];auto))in Need.
exact(standard_helper_observed_cell_lh s f _ bd als art ev a rs Cs Standard
(entered_equivalent_operands_lh s _ _ _ _ _ _ Enter Same)Current
Record Above Outside Need Fits).
+ apply bool_decide_spec in Init;subst f.
assert(ReachedInit:reached site caller p s).
{ eapply reached_trans;[|exact AtSite].
eapply reached_child;[apply reached_root|exact(call_child site caller r args _ ls rt Here Entry)]. }
intros flow out Run _.
exact(f_equal(fun m=>m a)(initialized_bn_warm_call input ctxt initial k site caller p s
actual bd als art flow out Decls Visit Mark ReachedInit Called Cs Enter Run)).
+ apply bool_decide_spec in Invert;subst f.
destruct(closed5_wcall r scratchStart en Batch (proj1 Map)scratch_word_lh(N.le_refl _)Heap Room
b be p s(strlit "fq12_inv")actual At Called Summary)as(ie & rs & _ & Need & Fits & Same).
destruct actual as[|dst[|src[|extra more]]];try discriminate Need.
change(Some[(csub ie dst,384)]=Some rs)in Need;injection Need as <-.
refine(Inverse p s [dst;src] bd als art AtSite Called Cs Enter _).
assert(Declaration:FLOOKUP guest_table(strlit "fq12_inv")=
Some([(strlit "d",One);(strlit "a",One)],(function_body guestFn_fq12_inv,One))).
{ vm_compute;reflexivity. }
destruct(checked_scalar_call_argument s(strlit "fq12_inv")[dst;src]bd als art
_ _ _ 0%nat(strlit "d")dst Cs Enter Declaration eq_refl eq_refl)
as(addr & _ & Address & _).
exists dst,src,addr;split;[reflexivity|split;[exact Address|]].
exact(Fits(csub ie dst)384 addr(or_introl eq_refl)(Same _ _ Address)).
Qed.
End Qz1b9d.

Module Qz1b9e.
Import Qz16d1.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import list.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import ZArith.
Import Ast.
Import SourceSemantics Parameters.
Import Qz16c8 Qz16c6 Qz13ba Qz16c5 Qz1257 Qz16be LinRel Qz16cc Qz16cb Qz16d0 Qz16d2 Qz1265 Qz16ca Qz136 Qz16ce Qz95a Qz959 Qz502 Qz16da Qz7a0 Qz98b Qz1d0 Qz30f Qz1dd Qzf Qzd Qz15 Qz1e Qzfe8 SiteEm Qz16af Qzb Qz1259.

Open Scope N_scope.
Local Opaque evaluate.

Import Qz16db Qz1b99 Qz1b9a Qz1b9b Qz1b9c Qz1b9d.
Local Definition modular_helpers_lh f:=heap_helper f ||
memb f(map strlit["charge_gas";"buffer_read";"memcpy";"memzero";"bn_divmnu"]).
Local Example modular_helpers_checked_lh:
checked_activation_calls isWR (Qz13ba.bodyof mR)rS modular_helpers_lh=true.
Proof. vm_compute;reflexivity. Qed.

Local Example modular_portable_lh:portable_precompile mR=true.
Proof. vm_compute;reflexivity. Qed.

Local Example scratch_word_lh:scratchStart+32<dimword 64.
Proof. vm_compute;reflexivity. Qed.

Local Example memcpy_decl_lh:
FLOOKUP guest_table(strlit "memcpy")=
Some([(strlit "dst",One);(strlit "src",One);(strlit "n",One)],(function_body guestFn_memcpy,One)).
Proof. vm_compute;reflexivity. Qed.
Local Example memzero_decl_lh:
FLOOKUP guest_table(strlit "memzero")=
Some([(strlit "dst",One);(strlit "n",One)],(function_body guestFn_memzero,One)).
Proof. vm_compute;reflexivity. Qed.
Local Example buffer_decl_lh:
FLOOKUP guest_table(strlit "buffer_read")=
Some([(strlit "buf",One);(strlit "buf_len",One);(strlit "start",One);
(strlit "size",One);(strlit "out",One)],(function_body guestFn_buffer_read,One)).
Proof. vm_compute;reflexivity. Qed.
Local Example buffer_quiet_lh:evm_quiet_fn(strlit "buffer_read")=true.
Proof. vm_compute;reflexivity. Qed.
Local Example division_decl_lh:
FLOOKUP guest_table(strlit "bn_divmnu")=
Some(map(fun key=>(strlit key,One))["q";"r";"u";"m";"v";"n";"un";"vn"],
(function_body guestFn_bn_divmnu,One)).
Proof. vm_compute;reflexivity. Qed.

Local Strategy opaque [rS].
Local Opaque guest_table.

Local Lemma evaluated_nth_lh {A B}(f:A->option B) xs ys i x y:
extra.OPT_MMAP f xs=Some ys ->nth_error xs i=Some x ->f x=Some y ->nth_error ys i=Some y.
Proof.
revert ys i;induction xs as[|a rest IH];intros ys i M Index E;[destruct i;discriminate Index|].
cbn[extra.OPT_MMAP]in M;destruct(f a)as[b|]eqn:Read;[|discriminate M].
destruct(extra.OPT_MMAP f rest)as[List|]eqn:Map;[|discriminate M].
injection M as <-;destruct i as[|j];cbn[nth_error]in Index|-*.
- injection Index as <-;rewrite Read in E;exact E.
- exact(IH List j eq_refl Index E).
Qed.

Local Lemma relative_argument_room_lh {F}(s:state 64 F) args vs i j dx ex dst len:
extra.OPT_MMAP(eval s)args=Some vs ->
nth_error args i=Some dx ->nth_error args j=Some ex ->
eval s dx=Some(ValWord dst) ->eval s ex=Some(ValWord len) ->
prel_holds scratchStart(i,(0%Z,[(j,1%Z)]))vs ->
w2n dst+w2n len<=scratchStart.
Proof.
intros Map D L EvalD EvalL Room.
pose proof(evaluated_nth_lh _ _ _ _ _ _ Map D EvalD)as AtD.
pose proof(evaluated_nth_lh _ _ _ _ _ _ Map L EvalL)as AtL.
destruct(Room dst AtD)as(pv & PV & Fit).
unfold pval in PV;cbn[fst snd]in PV;rewrite(pvt_cons vs j 1%Z [] len AtL),pvt_nil in PV.
cbn[option_map]in PV;injection PV as <-.
apply N2Z.inj_le;rewrite N2Z.inj_add.
change((Z.of_N(w2n dst)+(0+(1*Z.of_N(w2n len)+0))<=Z.of_N scratchStart)%Z)in Fit.
rewrite Z.mul_1_l,!Z.add_0_r,Z.add_0_l in Fit;exact Fit.
Qed.

Local Lemma mapped_argument_length_lh {A B}(f:A->option B) xs ys:
extra.OPT_MMAP f xs=Some ys ->length xs=length ys.
Proof.
revert ys;induction xs as[|x xs IH];intros ys E;cbn[extra.OPT_MMAP]in E.
- injection E as <-;reflexivity.
- destruct(f x)as[v|];[|discriminate E].
destruct(extra.OPT_MMAP f xs)as[vals|];[|discriminate E].
injection E as <-;cbn[length];rewrite(IH vals eq_refl);reflexivity.
Qed.

Local Lemma entered_values_length_lh {F}(s:state 64 F) f params (vs:list(panSem.v 64)) body ls rt rt0:
code s=guest_table ->lookup_code(code s)f vs=Some(body,(ls,rt)) ->
(exists program,FLOOKUP guest_table f=Some(params,(program,rt0))) ->
length vs=length params.
Proof.
intros Code Lookup(program & Decl);unfold lookup_code in Lookup;rewrite Code,Decl in Lookup.
destruct(_&&_)%bool eqn:Valid in Lookup;[|discriminate Lookup].
apply andb_true_iff in Valid as(_ & Shape);apply bool_decide_spec in Shape.
symmetry;exact(rel_len _ _ Shape).
Qed.

Local Lemma entered_arguments_length_lh {F}(s:state 64 F) f args body ls rt params rt0:
code s=guest_table ->Qz1d0.entry_call s f args body ls rt ->
(exists program,FLOOKUP guest_table f=Some(params,(program,rt0))) ->
length args=length params.
Proof.
intros Code(vs & Args & Lookup & Tick) Decl.
rewrite(mapped_argument_length_lh _ _ _ Args).
exact(entered_values_length_lh s f params vs body ls rt rt0 Code Lookup Decl).
Qed.

Local Lemma modular_copy_frame_lh {F}(s:state 64 F)args vs body ls rt a:
code s=guest_table ->Qz1d0.entry_call s(strlit "memcpy")args body ls rt ->
extra.OPT_MMAP(eval s)args=Some vs ->
prel_holds scratchStart(0%nat,(0%Z,[(2%nat,1%Z)]))vs ->
scratchStart<=w2n a ->invocation_cell_post a s body ls.
Proof.
intros Code Enter Map Room Above.
pose proof(entered_arguments_length_lh s _ _ _ _ _ _ _ Code Enter(ex_intro _ _ memcpy_decl_lh))as Arity.
destruct args as[|dst[|src[|size[|extra remaining]]]];cbn[length]in Arity;try lia.
destruct(checked_scalar_call_argument s (strlit "memcpy")[dst;src;size] body ls rt
_ _ _ 0%nat(strlit "dst")dst Code Enter memcpy_decl_lh eq_refl eq_refl)
as(base & -> & EvalD & Base).
destruct(checked_scalar_call_argument s (strlit "memcpy")[dst;src;size] _ ls rt
_ _ _ 2%nat(strlit "n")size Code Enter memcpy_decl_lh eq_refl eq_refl)
as(len & _ & EvalL & Count).
pose proof(relative_argument_room_lh s _ vs 0%nat 2%nat dst size base len
Map eq_refl eq_refl EvalD EvalL Room)as Fits.
apply(invocation_cell_from_stores s _ _ _ ls rt a Code Enter).
assert(Length:has_word (set_locals ls(dec_clock s))(strlit "n")(n2w(w2n len)))by(rewrite n2w_w2n;exact Count).
exact(memcpy_reached_writes (set_locals ls(dec_clock s))base(w2n len)a Base Length
ltac:(pose proof scratch_word_lh;lia)ltac:(lia)).
Qed.

Local Lemma modular_zero_frame_lh {F}(s:state 64 F)args vs body ls rt a:
code s=guest_table ->Qz1d0.entry_call s(strlit "memzero")args body ls rt ->
extra.OPT_MMAP(eval s)args=Some vs ->
prel_holds scratchStart(0%nat,(0%Z,[(1%nat,1%Z)]))vs ->
scratchStart<=w2n a ->invocation_cell_post a s body ls.
Proof.
intros Code Enter Map Room Above.
pose proof(entered_arguments_length_lh s _ _ _ _ _ _ _ Code Enter(ex_intro _ _ memzero_decl_lh))as Count.
destruct args as[|dst[|size[|extra remaining]]];cbn[length]in Count;try lia.
destruct(checked_scalar_call_argument s (strlit "memzero")[dst;size] body ls rt
_ _ _ 0%nat(strlit "dst")dst Code Enter memzero_decl_lh eq_refl eq_refl)
as(base & -> & EvalD & Base).
destruct(checked_scalar_call_argument s (strlit "memzero")[dst;size] _ ls rt
_ _ _ 1%nat(strlit "n")size Code Enter memzero_decl_lh eq_refl eq_refl)
as(len & _ & EvalL & Length).
pose proof(relative_argument_room_lh s _ vs 0%nat 1%nat dst size base len
Map eq_refl eq_refl EvalD EvalL Room)as Fits.
apply(invocation_cell_from_stores s _ _ _ ls rt a Code Enter).
refine(memzero_reached_writes (set_locals ls(dec_clock s))base(w2n len)a Base _ _ _).
- rewrite n2w_w2n;exact Length.
- pose proof scratch_word_lh;lia.
- lia.
Qed.

Local Lemma modular_buffer_frame_lh {F}(s:state 64 F)args vs body ls rt a:
code s=guest_table ->Qz1d0.entry_call s(strlit "buffer_read")args body ls rt ->
extra.OPT_MMAP(eval s)args=Some vs ->
prel_holds scratchStart(4%nat,(0%Z,[(3%nat,1%Z)]))vs ->
scratchStart<=w2n a ->invocation_cell_post a s body ls.
Proof.
intros Code Enter Map Room Above.
pose proof(entered_arguments_length_lh s _ _ _ _ _ _ _ Code Enter(ex_intro _ _ buffer_decl_lh))as Count.
destruct args as[|buf[|len[|start[|size[|out[|extra remaining]]]]]];
cbn[length]in Count;try lia.
destruct(checked_scalar_call_argument s (strlit "buffer_read")[buf;len;start;size;out] body ls rt
_ _ _ 4%nat(strlit "out")out Code Enter buffer_decl_lh eq_refl eq_refl)
as(dst & -> & EvalD & Dst).
destruct(checked_scalar_call_argument s (strlit "buffer_read")[buf;len;start;size;out] _ ls rt
_ _ _ 3%nat(strlit "size")size Code Enter buffer_decl_lh eq_refl eq_refl)
as(n & _ & EvalL & Size).
destruct(checked_scalar_call_argument s (strlit "buffer_read")[buf;len;start;size;out] _ ls rt
_ _ _ 1%nat(strlit "buf_len")len Code Enter buffer_decl_lh eq_refl eq_refl)
as(total & _ & _ & Length).
destruct(checked_scalar_call_argument s (strlit "buffer_read")[buf;len;start;size;out] _ ls rt
_ _ _ 2%nat(strlit "start")start Code Enter buffer_decl_lh eq_refl eq_refl)
as(off & _ & _ & Offset).
pose proof(relative_argument_room_lh s _ vs 4%nat 3%nat out size dst n
Map eq_refl eq_refl EvalD EvalL Room)as Fits.
intros r t Run Flow.
destruct(quiet_call_finishes_as_return s t (strlit "buffer_read") _ _ ls rt r
Code buffer_quiet_lh Enter Run Flow)as(ret & ->).
pose proof scratch_word_lh as Narrow.
destruct(buffer_read_range (set_locals ls(dec_clock s))t dst n total off ret
Code Dst Size Length Offset ltac:(lia)ltac:(lia)Run)as(_ & Outside).
change(memory s a)with(memory(set_locals ls(dec_clock s))a).
apply Outside;right;lia.
Qed.

Definition modexp_division_room_lh (vs:list(panSem.v 64))(H:N):Prop:=
exists q r u m v n un vn,
vs=[q;r;u;ValWord m;v;ValWord n;un;vn] /\
w2n n<=w2n m /\1<=w2n n /\w2n m<=4096 /\
(forall p,q=ValWord p ->w2n p+8*w2n m<=H) /\
(forall p,r=ValWord p ->w2n p+8*w2n n<=H) /\
(forall p,un=ValWord p ->w2n p+8*w2n m+8<=H) /\
(forall p,vn=ValWord p ->w2n p+8*w2n n<=H).

Definition modular_division_memory_frame_lh {F}(a:word 64):Prop:=
forall(s:state 64 F) args vs body ls rt,
code s=guest_table ->
Qz1d0.entry_call s(strlit "bn_divmnu")args body ls rt ->
extra.OPT_MMAP(eval s)args=Some vs ->
modexp_division_room_lh vs scratchStart ->
invocation_cell_post a s body ls.

Theorem initialized_modexp_batch7_frame_observed_lh input ctxt initial k site caller args ls rt ev a:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
reached Qz15.entry_call (set_clock k initial)site caller ->
calls_here site mR args ->
Qz1d0.entry_call caller mR args(Qz13ba.bodyof mR)ls rt ->
FLOOKUP(globals caller)(strlit "ev")=Some(ValWord ev) ->
frame_record ev ->scratchStart<=w2n a ->
precompile_observed_cell_lh ev a ->
@modular_division_memory_frame_lh HostMemory.HostMemory a ->
invocation_cell_post a caller(Qz13ba.bodyof mR)ls.
Proof.
intros Decls Visit Here Entry Active Record Above Outside Division.
set(en:=set_locals ls(dec_clock caller)).
destruct(initialized_precompile_entry_layout input ctxt initial k site caller mR args _ ls rt
Decls Visit modular_portable_lh Here Entry)as(Map & Statics & _ & _ & Alloc).
assert(Code:code caller=guest_table)by exact(proj1 Map).
assert(Hd:scratchStart<dimword 64)by(pose proof scratch_word_lh;lia).
refine(portable_precompile_observed_cell_lh isWR caller mR args _ ls rt ev a Code modular_portable_lh Entry Active
Record Above Outside _ _ _).
- exact(actR_store isWR ralts (fun g=>memb g rS) statT retsR prelR prrR rrelR scratchStart
(Qz13ba.bodyof mR)en [] [] ([],[]) Code Hd(N.le_refl _)Alloc(proj1 b7_ok)
(b7_HG scratchStart en Code Statics)(okH7 _ _)(okR_nil _ _)(sok7 _)(b7_fall)
retsR_sound rrelR_sound).
- exact(closed7_byte scratchStart en Code Hd(N.le_refl _)Alloc Statics).
- intros b be p s f actual bd als art At Called Summary Enter.
pose proof(act_reached isWR _ _ _ _ _ _ At)as AtSite.
pose proof(path_code _ en Code _ _ AtSite)as Cs.
pose proof(activation_calls_sound isWR (Qz13ba.bodyof mR)en rS
modular_helpers_lh b be p s f actual Code modular_helpers_checked_lh At Called Summary)as Checked.
pose proof Enter as(vs & Operands & Lookup & Tick).
destruct(closed7_wcall scratchStart en Code Hd(N.le_refl _)Alloc Statics
b be p s f actual vs At Called Operands)as(Relative & Relations).
unfold modular_helpers_lh in Checked;apply orb_true_iff in Checked as[Heap|Other].
+ intros r out Run _;exact(heap_helper_keeps_cell s out f actual bd als art r Cs Heap Enter Run a).
+ apply memb_in in Other;cbn[map In]in Other;destruct Other as[<-|[<-|[<-|[<-|[<-|[]]]]]].
* pose proof(portable_precompile_keeps_active caller mR args _ ls rt ev Code modular_portable_lh Entry Active
_ _ AtSite)as Current.
exact(standard_helper_observed_cell_lh s (strlit "charge_gas") actual bd als art ev a [] Cs
eq_refl Enter Current Record Above Outside eq_refl ltac:(intros e n addr Empty;contradiction)).
* exact(modular_buffer_frame_lh s actual vs bd als art a Cs Enter Operands
(Relative _(or_introl eq_refl))Above).
* exact(modular_copy_frame_lh s actual vs bd als art a Cs Enter Operands
(Relative _(or_introl eq_refl))Above).
* exact(modular_zero_frame_lh s actual vs bd als art a Cs Enter Operands
(Relative _(or_introl eq_refl))Above).
* apply(Division s actual vs bd als art Cs Enter Operands).
pose proof(entered_values_length_lh s _ _ vs bd als art _ Cs Lookup(ex_intro _ _ division_decl_lh))as Arity.
destruct vs as[|q[|r[|u[|m[|v[|n[|un[|vn[|extra remaining]]]]]]]]];
cbn[length map]in Arity;try lia.
destruct(closed7_divmnu scratchStart en Code Hd(N.le_refl _)Alloc Statics
b be p s actual q r u m v n un vn At Called Operands)
as(mw & nw & -> & -> & Order & Pos & Limit & Q & R & Un & Vn).
exists q,r,u,mw,v,nw,un,vn;auto 8.
Qed.
End Qz1b9e.

Module Qz1b9f.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzd Qzf Qzb Qz2da Qz258 Qz256 Qzfa Qz9f4 Qzd9e Qz3c6 Qz1037 Qz136 Qz96 Qz12c Qzd9f Qzda2 Qz275 Qz2c4 Qz200 Qz206 Qz1d0 Qza0.
Open Scope N_scope.
Import Parameters.
Import Qzd80 Qzd8c Qzdfe Qz1e ProtectedGlobal Qz1a0 Qz1e3.
Import Qze74 Qz361.
Import Qzee8 Qz4d0 Qz4c7 Qz12c Qz96.
Import Qzee9 Qzeeb Qze14 Qz489 Qz30f Qze0d Qze13 Qz2ef Qz1dd.
Import Qzeec Qz2e8 Qz2d0 Qz200 Qzee7 Qzeb Qz6f Qz487.
Import Qzef3 Qzef0.
Import Qzfe0 Qz4d4 Qz4d6 Qzef4 Qze04 Qz2da Qz258 Qzef2 Qzeed Qzf36 Qz788 Qzfec RunInvCont Qzfe5 Qzfc1 Qzfaa Qzfb3.
Import SiteEm Qzfed Qzfea Qz469 Qz468 Qz46c Qzefe Qz248 Qz957 Qzfef PlacedSites Qzf0a HandlerFam3 Qzf09 Qzff0 Qzfe1 CoreSites2 Qzfb5 Qzfdc Qzef6 Qzefa Qzef9 Qz1ff Qzfe2 Qzfe3 Qz959 Qz483 Qz9b Qzaf Qzb0 Qz2e9 Qz509 Qz1029 Qzfcf Qzfce Qz15e Qzfbd Qzc4 Qz1e6 Qz1e8 Qz160 Qz505 Qzfd6 Qzfd7 Qzfc9 Qzfd5 Qz1e2 Qza1 Qzfb1 Qz135 Qz133 Qzfb0 Qzfbb Qz190 Qz36b Qz956 Qzb4 Qz102a Qz1032 Qz1033 Qz1034 Qz1036 Qz426 Qz424 Qz422 Qz11 Qz3c6 Qzfd8 Qz1031 Qz1e4 Qzd5 Qz1027 Qz1028 Qzfee Qzfe8 CoreSites3 Qz99 Qz2c1 Qz1026 Qz256 Qz1038 Qz255 Qz8ee Qz1252 Qz1253 Qz1254 Qz953 Qz958 Qz1255 Qz1256 Qz1257 Qz1037 Qz257 Qz1258.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import Qz1257 Qz125a Qz16b9 Qz16ba Qz16bb LinDom LinRel Qz16be Qz2ef Qz8a Qz3b1 Qz22 Qz1028 Qz1038 Qz8e Qz123 Qz17 Qzfe9.
Import Qz16bf Qz125c Qz16c0 Qz16c1 Qz1d0.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.
(* bn_divmnu entered with the summarized pre_modexp contract keeps every cell at or above H:
   the lexical store bounds of DivmnuLex, with word rooms conditional as in modexp_division_room. *)
Lemma division_decl_frame:FLOOKUP guest_table(strlit "bn_divmnu")=
Some(map(fun key=>(strlit key,One))["q";"r";"u";"m";"v";"n";"un";"vn"],(function_body guestFn_bn_divmnu,One)).
Proof. vm_compute;reflexivity. Qed.
Lemma division_lookup(q r u m v n un vn:panSem.v 64) body ls rt:
lookup_code guest_table(strlit "bn_divmnu")[q;r;u;m;v;n;un;vn]=Some(body,(ls,rt)) ->
body=bn_division_body /\
ls=(FEMPTY |+ (strlit "q",q) |+ (strlit "r",r) |+ (strlit "u",u) |+ (strlit "m",m) |+ (strlit "v",v) |+ (strlit "n",n) |+ (strlit "un",un) |+ (strlit "vn",vn)).
Proof. unfold lookup_code;rewrite division_decl_frame;destruct(_ && _)%bool;[intros [= <- <- <-];auto|discriminate]. Qed.
(* DivmnuLex.bn_division_bounds with the pointer rooms conditional on the entry locals being words. *)
Theorem bn_division_bounds_rooms {F}(en:state 64 F)(H:N) q r m n un vn:code en=guest_table ->H<dimword 64 ->
FLOOKUP(locals en)vq=Some q ->FLOOKUP(locals en)vr=Some r ->FLOOKUP(locals en)vm=Some(ValWord m) ->
FLOOKUP(locals en)vn'=Some(ValWord n) ->FLOOKUP(locals en)vun=Some un ->FLOOKUP(locals en)vvn=Some vn ->
w2n n<=w2n m ->1<=w2n n ->w2n m<=4096 ->
(forall p,q=ValWord p ->w2n p+8*w2n m<=H) ->(forall p,r=ValWord p ->w2n p+8*w2n n<=H) ->
(forall p,un=ValWord p ->w2n p+8*w2n m+8<=H) ->(forall p,vn=ValWord p ->w2n p+8*w2n n<=H) ->
bn_division_store_bounds en H.
Proof.
intros C Hd Lq Lr Lm Ln Lun Lvn Nm N1 M4 Bq Br Bun Bvn de dv s dst v R D V.
destruct dv_ok as(Ck & Na & No).
assert(HA:forall y sh args tl(s0:state 64 F),lreach bn_division_body en(DecCall y sh(strlit "alloc")args tl)s0 ->
scratchStart<=H /\exists hp,FLOOKUP(globals s0)(strlit "heap_ptr")=Some(ValWord hp) /\w2n hp<=scratchStart).
{ intros y sh args tl s0 R0;exfalso;pose proof(proj1(forallb_forall _ _)Na _(lreach_sub _ _ _ _ R0))as X.
unfold dv_noalloc in X;rewrite(proj2(bool_decide_spec _)eq_refl)in X;discriminate X. }
assert(HG:forall p(s0:state 64 F),lreach bn_division_body en p s0 ->okG H [] s0) by(intros p s0 _ g c p0[]).
assert(OR:okR H dv_lr en).
{ split.
- intros x L px I Lx;cbn[dv_lr fst In]in I.
destruct I as[Eq|[Eq|[Eq|[Eq|[]]]]];injection Eq as <- <-.
+ rewrite Lq in Lx;injection Lx as Eq;pose proof(Bq _ Eq);exists(8*Z.of_N(w2n m))%Z;split;[exact(leval_scale en 8(lx vm)_(leval_lx en vm m Lm))|lia].
+ rewrite Lr in Lx;injection Lx as Eq;pose proof(Br _ Eq);exists(8*Z.of_N(w2n n))%Z;split;[exact(leval_scale en 8(lx vn')_(leval_lx en vn' n Ln))|lia].
+ rewrite Lun in Lx;injection Lx as Eq;pose proof(Bun _ Eq);exists(8+8*Z.of_N(w2n m))%Z;split;
[exact(leval_add en(lconst 8)(lscale 8(lx vm))_ _(leval_const en 8)(leval_scale en 8(lx vm)_(leval_lx en vm m Lm)))|lia].
+ rewrite Lvn in Lx;injection Lx as Eq;pose proof(Bvn _ Eq);exists(8*Z.of_N(w2n n))%Z;split;[exact(leval_scale en 8(lx vn')_(leval_lx en vn' n Ln))|lia].
- intros L I;cbn[dv_lr snd In]in I;destruct I as[<-|[<-|[]]].
+ exists(Z.of_N(w2n n)-Z.of_N(w2n m))%Z;split;[exact(leval_sub en(lx vn')(lx vm)_ _(leval_lx en vn' n Ln)(leval_lx en vm m Lm))|lia].
+ exists(1-Z.of_N(w2n n))%Z;split;[exact(leval_sub en(lconst 1)(lx vn')_ _(leval_const en 1)(leval_lx en vn' n Ln))|lia]. }
assert(Ii:iok dv_ie en).
{ intros x lo hi[Eq|[Eq|[]]];injection Eq as <- <- <-;[exists m|exists n];split;try assumption;lia. }
destruct(chkL_sound(fun _=>true)dvA(fun _=>false)[] dvRets dvL dvP dvRR H bn_division_body en C Hd HA HG
(fun s0 f args body ls rt val u ie lo hi _ _ Rt=>ltac:(discriminate Rt))(fun s0 f args vs body ls rt val u _ _ _ _ pb I=>ltac:(destruct I))
[] [] dv_lr [] dv_ie _ _ Ck(fun x c p I=>ltac:(destruct I))OR(okIx_nil _)Ii(fun x sh G=>ltac:(discriminate G))R)
as(se & env & lr & ix & ie & A & O & ORs & Oi & Is & So).
assert(K:ev_offset de=None).
{ pose proof(proj1(forallb_forall _ _)No _(lreach_sub _ _ _ _ R))as X;cbn[dv_nooff]in X;destruct(ev_offset de);[discriminate X|reflexivity]. }
exact(storeL_site(fun _=>true)dvA(fun _=>false)[] dvRets dvL dvP dvRR H se env lr ix ie de dv s dst v Hd A K O ORs Oi Is(HG _ _ R)So D V).
Qed.
(* The reached call bridge: a bn_divmnu activation entered with the pre_modexp contract at bound H leaves every
   cell a with H<=a unchanged, whatever the callee's result. *)
Theorem divmnu_entry_frame {F} a(s:state 64 F) args body ls rt q r u m v n un vn(H:N):
code s=guest_table ->H<=w2n a ->Qz1d0.entry_call s(strlit "bn_divmnu")args body ls rt ->
extra.OPT_MMAP(eval s)args=Some[q;r;u;ValWord m;v;ValWord n;un;vn] ->
w2n n<=w2n m ->1<=w2n n ->w2n m<=4096 ->
(forall p,q=ValWord p ->w2n p+8*w2n m<=H) ->(forall p,r=ValWord p ->w2n p+8*w2n n<=H) ->
(forall p,un=ValWord p ->w2n p+8*w2n m+8<=H) ->(forall p,vn=ValWord p ->w2n p+8*w2n n<=H) ->
forall res t,evaluate(body,set_locals ls(dec_clock s))=(res,t) ->memory t a=memory s a.
Proof.
intros Code Ha(vs & Args & Look & _)Ops Nm N1 M4 Bq Br Bun Bvn res t Run.
rewrite Ops in Args;injection Args as <-;rewrite Code in Look.
destruct(division_lookup _ _ _ _ _ _ _ _ _ _ _ Look)as(-> & ->).
set(en:=set_locals _(dec_clock s)) in Run.
assert(Ce:code en=guest_table) by exact Code.
assert(Bd:bn_division_store_bounds en(w2n a)).
{ apply(bn_division_bounds_rooms en(w2n a)q r m n un vn Ce(w2n_lt a));try reflexivity;try assumption;
intros p E;[pose proof(Bq p E)|pose proof(Br p E)|pose proof(Bun p E)|pose proof(Bvn p E)];lia. }
exact(bn_division_keeps_separated_cell en t a res Ce Bd Run).
Qed.
End Qz1b9f.

Module Qz1ba0.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import list.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import ZArith.
Import Ast.
Import SourceSemantics Parameters.
Import Qz16db Qz1b9f Qz16c8 Qz16c6 Qz13ba Qz16c5 Qz1257 Qz16be LinRel Qz16cc Qz16cb Qz16d0 Qz16d2 Qz1265 Qz16ca Qz136 Qz16ce Qz95a Qz959 Qz502 Qz16da Qz7a0 Qz98b Qz1d0 Qz30f Qz1dd Qzf Qzd Qz15 Qz1e Qzfe8 SiteEm Qz16af Qzb Qz1259.

Open Scope N_scope.

(* The reached bn_divmnu call bridge: under the summarized pre_modexp contract at scratchStart, the division
   activation keeps every cell at or above scratchStart (DivmnuEntryFrame.divmnu_entry_frame). *)
Theorem modexp_division_frame {F}(a:word 64):scratchStart<=w2n a ->@modular_division_memory_frame F a.
Proof.
intros Above s args vs body ls rt Code Entry Ops Room.
destruct Room as(q & r & u & m & v & n & un & vn & -> & Nm & N1 & M4 & Bq & Br & Bun & Bvn).
intros res t Run _.
exact(divmnu_entry_frame a s args body ls rt q r u m v n un vn scratchStart Code Above Entry Ops
Nm N1 M4 Bq Br Bun Bvn res t Run).
Qed.

(* initialized_modexp_batch7_frame with its division hypothesis discharged. *)
End Qz1ba0.

Module Qz1ba1.
Import Qz16d1.
Import Base Classical.
Import words.
Import finite_map.
Import list.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz1b85 Qz78f Qz13ba Qz13c0 Qz16c5 Qz1b86 Qz1b87 Qz1b88 Qz1b89 Qz1b8b Qz1b90 Qz1b96 Qz16db Qz16ca Qz16af Qz37d Qz257 Qz136 Qz15 Qz1d0 Qz30f Qz1dd Qzf Qzd Qz1e3 Qz1257 Qz125c Qz3c6 Qz483 Qzfe8 SiteEm.

Open Scope N_scope.
Local Opaque evaluate.

Import Qz1b97 Qz1b99 Qz1b9a Qz1b9b Qz1b9c Qz1b9d Qz1b9e.
Local Definition dispatch_cases_lh:=closed++closed2++closed3++[b2R]++
closed5++[strlit "pre_modexp"].
Local Example portable_cases_checked_lh:
forallb(fun f=>memb f dispatch_cases_lh)portable_precompile_names=true.
Proof. vm_compute;reflexivity. Qed.

Local Lemma portable_cases_lh f:portable_precompile f=true ->
In f closed \/In f closed2 \/In f closed3 \/f=b2R \/In f closed5 \/f=strlit "pre_modexp".
Proof.
unfold portable_precompile;rewrite existsb_exists;intros(g & In & Eq).
apply bool_decide_spec in Eq;subst g.
pose proof(memb_in _ _ (proj1(forallb_forall _ _)portable_cases_checked_lh f In))as Cases.
unfold dispatch_cases_lh in Cases;repeat rewrite in_app_iff in Cases.
cbn[List.In]in Cases;intuition congruence.
Qed.

Local Example dispatch_keeps_ev_lh:leaves_active(strlit "run_precompile")=true.
Proof. vm_compute;reflexivity. Qed.

Local Lemma declared_code_lh input ctxt initial k:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
code(set_clock k initial)=guest_table.
Proof. intro D;change(code initial=guest_table);exact(evaluate_decls_functions _ _ _ D). Qed.
Local Opaque guest_table.

Theorem initialized_dispatch_keeps_observed_cell_lh input ctxt initial k site caller args ls rt ev a r t:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
reached Qz15.entry_call (set_clock k initial)site caller ->
calls_here site(strlit "run_precompile")args ->
Qz1d0.entry_call caller(strlit "run_precompile")args precompile_dispatch ls rt ->
FLOOKUP(globals caller)(strlit "ev")=Some(ValWord ev) ->
frame_record ev ->scratchStart<=w2n a ->
precompile_observed_cell_lh ev a ->
let en:=set_locals ls(dec_clock caller)in
@modular_division_memory_frame_lh HostMemory.HostMemory a ->
evaluate(precompile_dispatch,en)=(r,t) ->finish_or_error r ->
memory t a=memory caller a.
Proof.
intros Decls Visit Here Entry Active Record Above Outside en Modexp Run Flow.
pose proof(declared_code_lh input ctxt initial k Decls)as C0.
pose proof(path_code _ _ C0 _ _ Visit)as Code.
assert(Dispatch:reached Qz15.entry_call(set_clock k initial)precompile_dispatch en).
{ exact(reached_child _ _ _ _ _ _ Visit(call_child site caller _ args _ ls rt Here Entry)). }
pose proof(allowed_callee _ _ (proj1 active_writer_table) _ _ _ _ _ _ Code Entry dispatch_keeps_ev_lh)
as Preserve.
pose proof(dispatch_keeps_assertion en t r (word_points_to a(memory caller a)) Code)as Frame.
refine(Frame _ Run Flow _);[|reflexivity].
intros p s f actual bd als art _ At Called Name Enter addr Eq.
change(addr=a)in Eq;subst addr.
assert(Actual:reached Qz15.entry_call(set_clock k initial)p s).
{ exact(reached_trans _ _ _ _ _ _ Dispatch At). }
assert(Current:FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev)).
{ rewrite(proj2(reached_keeps_key _ _ (proj1 active_writer_table) precompile_dispatch en
p s Code Preserve At));exact Active. }
pose proof(path_code precompile_dispatch en Code p s At)as Cs.
pose proof(Qz125c.entry_body s f actual bd als art Cs Enter)as ->.
destruct(portable_cases_lh f Name)as[B1|[B2|[B3|[B4|[B5|Exp]]]]].
- exact(initialized_batch1_whole_frame_observed_lh input ctxt initial k p s f actual als art ev a
Decls Actual B1 Called Enter Current Record Above Outside).
- exact(initialized_batch2_whole_frame_observed_lh input ctxt initial k p s f actual als art ev a
Decls Actual B2 Called Enter Current Record Above Outside).
- exact(initialized_batch3_whole_frame_observed_lh input ctxt initial k p s f actual als art ev a
Decls Actual B3 Called Enter Current Record Above Outside).
- subst f;exact(initialized_batch4_whole_frame_observed_lh input ctxt initial k p s actual als art ev a
Decls Actual Called Enter Current Record Above Outside).
- refine(initialized_batch5_whole_frame_observed_lh input ctxt initial k p s f actual als art ev a
Decls Actual B5 Called Enter Current Record Above Outside _).
intros q u inverse_args inv ils irt Route CallInverse Cu InverseEntry Target.
assert(InverseSite:reached Qz15.entry_call (set_clock k initial)q u).
{ eapply reached_trans;[|exact Route].
exact(reached_child _ _ _ _ _ _ Actual(call_child p s f actual _ als art Called Enter)). }
exact(initialized_inverse_invocation_frame input ctxt initial k q u inverse_args inv ils irt a Decls
InverseSite CallInverse Above Cu InverseEntry Target).
- subst f;exact(initialized_modexp_batch7_frame_observed_lh input ctxt initial k p s actual als art ev a
Decls Actual Called Enter Current Record Above Outside Modexp).
Qed.




Import Qz1ba0 Qz96.
(* run_precompile keeps the frame's log and deletion handles ev+88 and ev+136. *)
Theorem initialized_dispatch_keeps_handles input ctxt initial k site caller args ls rt ev off r t:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
reached Qz15.entry_call (set_clock k initial)site caller ->
calls_here site(strlit "run_precompile")args ->
Qz1d0.entry_call caller(strlit "run_precompile")args precompile_dispatch ls rt ->
FLOOKUP(globals caller)(strlit "ev")=Some(ValWord ev) ->
frame_record ev ->(off=88 \/off=136) ->
let en:=set_locals ls(dec_clock caller)in
evaluate(precompile_dispatch,en)=(r,t) ->finish_or_error r ->
memory t(ev+n2w off)%w=memory caller(ev+n2w off)%w.
Proof.
intros D Visit Here Entry Active Record Off en Run Flow.
assert(Above:scratchStart<=w2n(ev+n2w off)%w).
{ pose proof Record as(Lo & Roof & _);change scratchEnd with 2965299200 in Roof;change(scratchStart<=w2n ev)in Lo.
rewrite frame_slot_offset by(destruct Off as[->| ->];change(dimword 64)with 18446744073709551616;lia);lia. }
assert(Wide:off=88 \/off=136 \/off=112)by tauto.
exact(initialized_dispatch_keeps_observed_cell_lh input ctxt initial k site caller args ls rt ev _ r t D Visit Here Entry Active Record Above
(or_intror(ex_intro _ off(conj Wide eq_refl))) (modexp_division_frame _ Above) Run Flow).
Qed.
End Qz1ba1.

Module Qz1ba2.
Import Base Classical.
Import words alignment.
Import finite_map.
Import list.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Parameters.
Import Qz96 Qz1255 Qz953 Qz16cb Qz16af Qz37d Qz257 Qz136 Qzef6 Qz957 Qz1d0 Qz1dd Qzf Qzd Qz1257 Qz13c1 Qz1029 Qz255 Qz958 Qzef9 Qz16ca Qz256 Qz30f.

Open Scope N_scope.

(* Reflect the full width of every frame-relative store, excluding the buffer fields at offsets 24, 32 and 40. *)
Fixpoint ev_stores_avoid_buffers (se:senv)(p:prog 64):bool:=
match p with
|Seq a b|If _ a b=>ev_stores_avoid_buffers se a && ev_stores_avoid_buffers se b
|While _ b=>ev_stores_avoid_buffers se b
|Dec key sh _ b|DecCall key sh _ _ b=>ev_stores_avoid_buffers((key,sh)::se)b
|Call(Some(_,Some(_,(key,b))))_ _=>ev_stores_avoid_buffers(srem key se)b
|Store dst value=>match ev_offset dst with
|None=>true
|Some offset=>match vsize se value with
|Some count=>(w2n offset+8*count<=?8) ||
((48<=?w2n offset) && (w2n offset+8*count<=?168)) ||
((184<=?w2n offset) && (w2n offset+8*count<=?232)) ||
((240<=?w2n offset) && (w2n offset+8*count<=?280))
|None=>false
end
end
|_=>true
end.

Local Lemma ev_stores_avoid_buffers_step {F} p(s:state 64 F) q u se:
ev_stores_avoid_buffers se p=true ->sok se s ->lchild p s q u ->
exists se',ev_stores_avoid_buffers se' q=true /\sok se' u.
Proof.
intros Check Shape Step;destruct Step;cbn[ev_stores_avoid_buffers]in Check.
- exists((x,sh)::se);split;[exact Check|exact(sok_cons _ _ _ _ _ Shape(eq_sym H0))].
- exists se;apply andb_true_iff in Check;tauto.
- exists se;apply andb_true_iff in Check as[_ Right];split;[exact Right|].
exact(sok_SP se s u Shape(run_keeps_shapes(p,s)None u H (or_introl eq_refl))).
- exists se;apply andb_true_iff in Check as[Left Right];split;[destruct(negb _);assumption|exact Shape].
- exists se;exact(conj Check Shape).
- exists se;split;[exact Check|].
exact(sok_SP se(dec_clock s)u Shape(run_keeps_shapes(p,dec_clock s)r u H2
ltac:(destruct H3 as[->| ->];[left|right;right];reflexivity))).
- exists(srem key se);split;[exact Check|].
apply(sok_rem se s _ key Shape);intros x Apart.
rewrite set_var_key by(intro Eq;apply Apart;exact(eq_sym Eq));reflexivity.
- exists((key,sh)::se);split;[exact Check|].
exact(sok_cons se(set_locals(locals s)u)key sh val Shape H1).
Qed.

Local Lemma ev_stores_avoid_buffers_at {F} root(start s:state 64 F) se p:
ev_stores_avoid_buffers se root=true ->sok se start ->lreach root start p s ->
exists se',ev_stores_avoid_buffers se' p=true /\sok se' s.
Proof.
intros Check Shape At.
induction At as[|a u b t Path [se' [Ok Exact]] Edge];[exists se;auto|].
exact(ev_stores_avoid_buffers_step a u b t se' Ok Exact Edge).
Qed.

Theorem lexical_ev_store_avoids_buffers {F} root(start s:state 64 F) se dst value offset v:
ev_stores_avoid_buffers se root=true ->sok se start ->
lreach root start (Store dst value) s ->
ev_offset dst=Some offset ->eval s value=Some v ->
w2n offset+8*LENGTH(flatten v)<=8 \/
(48<=w2n offset /\ w2n offset+8*LENGTH(flatten v)<=168) \/
(184<=w2n offset /\ w2n offset+8*LENGTH(flatten v)<=232) \/
(240<=w2n offset /\ w2n offset+8*LENGTH(flatten v)<=280).
Proof.
intros Check Shape At Offset Value.
destruct(ev_stores_avoid_buffers_at root start s se _ Check Shape At)as(se' & Test & Exact).
cbn[ev_stores_avoid_buffers]in Test;rewrite Offset in Test.
destruct(vsize se' value)as[count|]eqn:Size;[|discriminate Test].
rewrite(vsize_sound se' s value v count Exact Value Size).
rewrite !orb_true_iff, !andb_true_iff, !N.leb_le in Test; tauto.
Qed.
Local Example precompile_buffer_table:
forallb(fun item=>negb(precompile_reachable(fst item)) ||
ev_stores_avoid_buffers(fst(snd item))(fst(snd(snd item))))(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.

Local Opaque evaluate guest_table.
Local Strategy opaque [precompile_reachable].
Local Lemma entered_buffer_check {F}(s:state 64 F) f args body ls rt:
code s=guest_table ->precompile_reachable f=true ->
Qz1d0.entry_call s f args body ls rt ->ev_stores_avoid_buffers(params f)body=true.
Proof.
intros Code Reach(vs & Args & Lookup & Tick).
unfold lookup_code in Lookup;rewrite Code in Lookup.
destruct(FLOOKUP guest_table f)as[[ps[p result_shape]]|]eqn:D;[|discriminate Lookup].
destruct(_&&_)%bool in Lookup;[injection Lookup as <- _ _|discriminate Lookup].
pose proof(proj1(forallb_forall _ _)precompile_buffer_table _
(Qz958.guest_table_in _ _ D))as Checked.
cbn[fst snd]in Checked;rewrite Reach in Checked.
unfold params;rewrite D;exact Checked.
Qed.

Import Qz16cc Qzfd9.
Theorem precompile_buffer_store {F}
(caller u:state 64 F) f args body ls rt e value offset dst v ev off:
code caller=guest_table ->portable_precompile f=true ->
Qz1d0.entry_call caller f args body ls rt ->
FLOOKUP(globals caller)(strlit "ev")=Some(ValWord ev) ->
reached body(set_locals ls(dec_clock caller))(Store e value)u ->
frame_record ev ->(off=24 \/ off=32 \/ off=40) ->
ev_offset e=Some offset ->eval u e=Some(ValWord dst) ->eval u value=Some v ->
misses_words (ev+n2w off)%w dst(flatten v).
Proof.
intros Code Name Entry Active Visit Record Outside Offset Address Value.
pose proof(portable_precompile_keeps_active caller f args body ls rt ev Code Name Entry Active _ _ Visit)
as At.
rewrite(ev_offset_eval u e offset ev dst Offset At Address).
assert (Safe : w2n offset+8*LENGTH(flatten v)<=8 \/
(48<=w2n offset /\ w2n offset+8*LENGTH(flatten v)<=168) \/
(184<=w2n offset /\ w2n offset+8*LENGTH(flatten v)<=232) \/
(240<=w2n offset /\ w2n offset+8*LENGTH(flatten v)<=280)).
{
destruct(activation_split body(set_locals ls(dec_clock caller))_ _ Visit)
as[Within|(p & s & g & actual & b & als & art & Site & Here & Call & Within)].
- exact(lexical_ev_store_avoids_buffers body(set_locals ls(dec_clock caller))u(params f)e value offset v
(entered_buffer_check caller f args body ls rt Code(portable_precompile_reachable f Name)Entry)
(entry_sok caller f args body ls rt Code Entry)Within Offset Value).
- assert(Cs:code s=guest_table).
{ exact(path_code body(set_locals ls(dec_clock caller))Code p s Site). }
pose proof(portable_precompile_callees caller f args body ls rt Code Name Entry p s g actual Site Here)
as Reach.
exact(lexical_ev_store_avoids_buffers b(set_locals als(dec_clock s))u(params g)e value offset v
(entered_buffer_check s g actual b als art Cs Reach Call)
(entry_sok s g actual b als art Cs Call)Within Offset Value). }
pose proof (proj1 (proj2 Record)) as Bound.
change scratchEnd with 2965299200 in Bound.
rewrite LENGTH_length in Safe.
apply outside_misses; rewrite !frame_slot_offset by
(change (dimword 64) with 18446744073709551616; lia).
- change (dimword 64) with 18446744073709551616; lia.
- lia.
Qed.
End Qz1ba2.

Module Qz1ba3.
Import Base Classical.
Import words alignment.
Import finite_map.
Import list.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Parameters.
Import Qz16c9 Qz16cb Qz16af Qz37d Qz257 Qz136 Qzef6 Qz957 Qz1d0 Qz1dd Qzf Qzd Qz1257 Qz13c1 Qz1029 Qz255 Qz958 Qzef9 Qz16ca Qz256 Qz30f.

Open Scope N_scope.

Import Qz1ba2 Qz16cc Qz96.
(* Track the buffer base, length and capacity through precompile calls. *)
Definition precompile_buffered_cell (ev a:word 64) :=
(w2n a < w2n ev \/ w2n ev+280 <= w2n a) \/
(exists off, (off=24 \/ off=32 \/ off=40) /\ a=(ev+n2w off)%w).

Theorem precompile_buffered_store {F}
(caller u:state 64 F) f args body ls rt e value offset dst v ev a:
code caller=guest_table ->portable_precompile f=true ->
Qz1d0.entry_call caller f args body ls rt ->
FLOOKUP(globals caller)(strlit "ev")=Some(ValWord ev) ->
reached body(set_locals ls(dec_clock caller))(Store e value)u ->
frame_record ev ->precompile_buffered_cell ev a ->
ev_offset e=Some offset ->eval u e=Some(ValWord dst) ->eval u value=Some v ->
misses_words a dst(flatten v).
Proof.
intros C Family Entry Active Reach Fr [Away|(i & Off & ->)] Offset Address Value.
- exact (portable_precompile_ev_store caller u f args body ls rt e value offset dst v ev a
C Family Entry Active Reach Fr Away Offset Address Value).
- exact (precompile_buffer_store caller u f args body ls rt e value offset dst v ev i
C Family Entry Active Reach Fr Off Offset Address Value).
Qed.

Theorem portable_precompile_buffered_cell {F}
summary (caller:state 64 F) f args body ls rt ev a:
code caller=guest_table ->portable_precompile f=true ->
Qz1d0.entry_call caller f args body ls rt ->
FLOOKUP(globals caller)(strlit "ev")=Some(ValWord ev) ->
frame_record ev ->scratchStart<=w2n a ->
precompile_buffered_cell ev a ->
let en:=set_locals ls(dec_clock caller)in
(forall b entry dst value s ptr v,act summary body en b entry (Store dst value) s ->
ev_offset dst=None ->eval s dst=Some(ValWord ptr) ->eval s value=Some v ->
w2n ptr+8*LENGTH(flatten v)<=scratchStart) ->
(forall b entry dst value s ptr,act summary body en b entry (StoreByte dst value) s ->
eval s dst=Some(ValWord ptr) ->w2n ptr+1<=scratchStart) ->
(forall b entry site s g actual pc ls0 sh0,
act summary body en b entry site s ->calls_here site g actual ->summary g=true ->
Qz1d0.entry_call s g actual pc ls0 sh0 ->invocation_cell_post a s pc ls0) ->
invocation_cell_post a caller body ls.
Proof.
intros Code Name Entry Active Record Above Outside en Raw Bytes Called r t Run Flow.
refine(activation_keeps_cell summary body en a Code
(checked_callee _ _ _ _ _ _ Code Entry)
(portable_precompile_handlers caller f args body ls rt Code Name Entry)
_ Called r t Run _).
- intros b entry p s At.
destruct p;try exact Logic.I.
+ intros dst v Address Value.
destruct(ev_offset e)as[offset|]eqn:Place.
* exact(precompile_buffered_store caller s f args body ls rt e e0 offset dst v ev a
Code Name Entry Active (act_reached _ _ _ _ _ _ _ At) Record Outside Place Address Value).
* apply misses_below.
pose proof(Raw b entry e e0 s dst v At Place Address Value);lia.
+ intros dst Address Same;apply(f_equal w2n)in Same.
unfold byte_align in Same;rewrite w2n_align in Same.
change(w2n a=w2n dst/8*8)in Same.
pose proof(Bytes b entry e e0 s dst At Address);lia.
- destruct r as[[| | | |ret|tag payload|event]|];first[exact Flow|exact Logic.I].
Qed.
Import Qz16ca Qz16ce Qz1264 Qz16cf Qz1265 Qz95a Qz959 Qz2e6 Qz136 Qz256 Qz255 Qzfe8 SiteEm Qz1d0 Qzf Qzd.

Import Qz16d0.
Local Example buffer_read_quiet:evm_quiet_fn(strlit "buffer_read")=true.
Proof. vm_compute;reflexivity. Qed.

Local Example scratch_narrow:scratchStart+32<dimword 64.
Proof. vm_compute;reflexivity. Qed.

Theorem standard_helper_buffered_cell {F}(s:state 64 F) f args body ls rt ev a rs:
code s=guest_table ->standard_precompile_helper f=true ->
Qz1d0.entry_call s f args body ls rt ->
FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->
frame_record ev ->scratchStart<=w2n a ->
precompile_buffered_cell ev a ->
wreq1 f args=Some rs ->
(forall e n addr,In(e,n)rs ->eval s e=Some(ValWord addr) ->w2n addr+n<=scratchStart) ->
invocation_cell_post a s body ls.
Proof.
intros Code Standard Entry Active Record Above Outside Need Fits.
destruct Outside as [Beyond|(off & Handle & ->)].
{ exact (standard_precompile_helper_frame s f args body ls rt ev a rs Code Standard Entry Active Record Above Beyond Need Fits). }
set (a := (ev+n2w off)%w) in *.
unfold standard_precompile_helper in Standard;repeat rewrite orb_true_iff in Standard.
destruct Standard as[[Heap|Scalar]|Mem].
- intros r t Run _;exact(heap_helper_keeps_cell s t f args body ls rt r Code Heap Entry Run a).
- apply(invocation_cell_from_stores s f args body ls rt a Code Entry).
exact(checked_scalar_writer_stores s f args body ls rt scratchStart rs
(memb_in _ _ Scalar)Code Entry Need Fits(N.le_refl _)ltac:(pose proof scratch_narrow;lia)a Above).
- apply memb_in in Mem;cbn[map In]in Mem;destruct Mem as[<-|[<-|[<-|[<-|[]]]]].
+ apply(invocation_cell_from_stores s _ args body ls rt a Code Entry).
exact(checked_memzero_stores s args body ls rt scratchStart rs Code Entry Need Fits scratch_narrow a Above).
+ apply(invocation_cell_from_stores s _ args body ls rt a Code Entry).
exact(checked_memcpy_stores s args body ls rt scratchStart rs Code Entry Need Fits scratch_narrow a Above).
+ intros r t Run Flow.
destruct(quiet_call_finishes_as_return s t (strlit "buffer_read") args body ls rt r Code
buffer_read_quiet Entry Run Flow)as(ret & ->).
exact(proj2(checked_buffer_read_effect s t args body ls rt ret scratchStart rs
Code Entry Need Fits scratch_narrow Run)a Above).
+ intros r t Run Flow.
refine(charge_gas_keeps_cell s t args body ls rt r ev Code Active Entry Run Flow a _ _).
all:intro Eq;apply(f_equal w2n)in Eq;unfold a in Eq;rewrite !frame_address in Eq
by (destruct Record as(_ & Room & _);unfold scratchEnd in Room;
change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
End Qz1ba3.

Module Qz1ba4.
Import Qz1ba3.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import list.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import ZArith.
Import Ast.
Import SourceSemantics Parameters.
Import Qz16c8 Qz16c6 Qz13ba Qz16c5 Qz1257 Qz16be LinRel Qz16cc Qz16cb Qz16d0 Qz16d2 Qz1265 Qz16ca Qz136 Qz16ce Qz95a Qz959 Qz502 Qz16da Qz7a0 Qz98b Qz1d0 Qz30f Qz1dd Qzf Qzd Qz15 Qz1e Qzfe8 SiteEm Qz16af Qzb Qz1259.

Open Scope N_scope.
Local Opaque evaluate.

Local Definition modular_helpers f:=heap_helper f ||
memb f(map strlit["charge_gas";"buffer_read";"memcpy";"memzero";"bn_divmnu"]).
Local Example modular_helpers_checked:
checked_activation_calls isWR (Qz13ba.bodyof mR)rS modular_helpers=true.
Proof. vm_compute;reflexivity. Qed.

Local Example modular_portable:portable_precompile mR=true.
Proof. vm_compute;reflexivity. Qed.

Local Example scratch_word:scratchStart+32<dimword 64.
Proof. vm_compute;reflexivity. Qed.

Local Example memcpy_decl:
FLOOKUP guest_table(strlit "memcpy")=
Some([(strlit "dst",One);(strlit "src",One);(strlit "n",One)],(function_body guestFn_memcpy,One)).
Proof. vm_compute;reflexivity. Qed.
Local Example memzero_decl:
FLOOKUP guest_table(strlit "memzero")=
Some([(strlit "dst",One);(strlit "n",One)],(function_body guestFn_memzero,One)).
Proof. vm_compute;reflexivity. Qed.
Local Example buffer_decl:
FLOOKUP guest_table(strlit "buffer_read")=
Some([(strlit "buf",One);(strlit "buf_len",One);(strlit "start",One);
(strlit "size",One);(strlit "out",One)],(function_body guestFn_buffer_read,One)).
Proof. vm_compute;reflexivity. Qed.
Local Example buffer_quiet:evm_quiet_fn(strlit "buffer_read")=true.
Proof. vm_compute;reflexivity. Qed.
Local Example division_decl:
FLOOKUP guest_table(strlit "bn_divmnu")=
Some(map(fun key=>(strlit key,One))["q";"r";"u";"m";"v";"n";"un";"vn"],
(function_body guestFn_bn_divmnu,One)).
Proof. vm_compute;reflexivity. Qed.

Local Strategy opaque [rS].
Local Opaque guest_table.

Local Lemma evaluated_nth {A B}(f:A->option B) xs ys i x y:
extra.OPT_MMAP f xs=Some ys ->nth_error xs i=Some x ->f x=Some y ->nth_error ys i=Some y.
Proof.
revert ys i;induction xs as[|a rest IH];intros ys i M Index E;[destruct i;discriminate Index|].
cbn[extra.OPT_MMAP]in M;destruct(f a)as[b|]eqn:Read;[|discriminate M].
destruct(extra.OPT_MMAP f rest)as[List|]eqn:Map;[|discriminate M].
injection M as <-;destruct i as[|j];cbn[nth_error]in Index|-*.
- injection Index as <-;rewrite Read in E;exact E.
- exact(IH List j eq_refl Index E).
Qed.

Local Lemma relative_argument_room {F}(s:state 64 F) args vs i j dx ex dst len:
extra.OPT_MMAP(eval s)args=Some vs ->
nth_error args i=Some dx ->nth_error args j=Some ex ->
eval s dx=Some(ValWord dst) ->eval s ex=Some(ValWord len) ->
prel_holds scratchStart(i,(0%Z,[(j,1%Z)]))vs ->
w2n dst+w2n len<=scratchStart.
Proof.
intros Map D L EvalD EvalL Room.
pose proof(evaluated_nth _ _ _ _ _ _ Map D EvalD)as AtD.
pose proof(evaluated_nth _ _ _ _ _ _ Map L EvalL)as AtL.
destruct(Room dst AtD)as(pv & PV & Fit).
unfold pval in PV;cbn[fst snd]in PV;rewrite(pvt_cons vs j 1%Z [] len AtL),pvt_nil in PV.
cbn[option_map]in PV;injection PV as <-.
apply N2Z.inj_le;rewrite N2Z.inj_add.
change((Z.of_N(w2n dst)+(0+(1*Z.of_N(w2n len)+0))<=Z.of_N scratchStart)%Z)in Fit.
rewrite Z.mul_1_l,!Z.add_0_r,Z.add_0_l in Fit;exact Fit.
Qed.

Local Lemma mapped_argument_length {A B}(f:A->option B) xs ys:
extra.OPT_MMAP f xs=Some ys ->length xs=length ys.
Proof.
revert ys;induction xs as[|x xs IH];intros ys E;cbn[extra.OPT_MMAP]in E.
- injection E as <-;reflexivity.
- destruct(f x)as[v|];[|discriminate E].
destruct(extra.OPT_MMAP f xs)as[vals|];[|discriminate E].
injection E as <-;cbn[length];rewrite(IH vals eq_refl);reflexivity.
Qed.

Local Lemma entered_values_length {F}(s:state 64 F) f params (vs:list(panSem.v 64)) body ls rt rt0:
code s=guest_table ->lookup_code(code s)f vs=Some(body,(ls,rt)) ->
(exists program,FLOOKUP guest_table f=Some(params,(program,rt0))) ->
length vs=length params.
Proof.
intros Code Lookup(program & Decl);unfold lookup_code in Lookup;rewrite Code,Decl in Lookup.
destruct(_&&_)%bool eqn:Valid in Lookup;[|discriminate Lookup].
apply andb_true_iff in Valid as(_ & Shape);apply bool_decide_spec in Shape.
symmetry;exact(rel_len _ _ Shape).
Qed.

Local Lemma entered_arguments_length {F}(s:state 64 F) f args body ls rt params rt0:
code s=guest_table ->Qz1d0.entry_call s f args body ls rt ->
(exists program,FLOOKUP guest_table f=Some(params,(program,rt0))) ->
length args=length params.
Proof.
intros Code(vs & Args & Lookup & Tick) Decl.
rewrite(mapped_argument_length _ _ _ Args).
exact(entered_values_length s f params vs body ls rt rt0 Code Lookup Decl).
Qed.

Local Lemma modular_copy_frame {F}(s:state 64 F)args vs body ls rt a:
code s=guest_table ->Qz1d0.entry_call s(strlit "memcpy")args body ls rt ->
extra.OPT_MMAP(eval s)args=Some vs ->
prel_holds scratchStart(0%nat,(0%Z,[(2%nat,1%Z)]))vs ->
scratchStart<=w2n a ->invocation_cell_post a s body ls.
Proof.
intros Code Enter Map Room Above.
pose proof(entered_arguments_length s _ _ _ _ _ _ _ Code Enter(ex_intro _ _ memcpy_decl))as Arity.
destruct args as[|dst[|src[|size[|extra remaining]]]];cbn[length]in Arity;try lia.
destruct(checked_scalar_call_argument s (strlit "memcpy")[dst;src;size] body ls rt
_ _ _ 0%nat(strlit "dst")dst Code Enter memcpy_decl eq_refl eq_refl)
as(base & -> & EvalD & Base).
destruct(checked_scalar_call_argument s (strlit "memcpy")[dst;src;size] _ ls rt
_ _ _ 2%nat(strlit "n")size Code Enter memcpy_decl eq_refl eq_refl)
as(len & _ & EvalL & Count).
pose proof(relative_argument_room s _ vs 0%nat 2%nat dst size base len
Map eq_refl eq_refl EvalD EvalL Room)as Fits.
apply(invocation_cell_from_stores s _ _ _ ls rt a Code Enter).
assert(Length:has_word (set_locals ls(dec_clock s))(strlit "n")(n2w(w2n len)))by(rewrite n2w_w2n;exact Count).
exact(memcpy_reached_writes (set_locals ls(dec_clock s))base(w2n len)a Base Length
ltac:(pose proof scratch_word;lia)ltac:(lia)).
Qed.

Local Lemma modular_zero_frame {F}(s:state 64 F)args vs body ls rt a:
code s=guest_table ->Qz1d0.entry_call s(strlit "memzero")args body ls rt ->
extra.OPT_MMAP(eval s)args=Some vs ->
prel_holds scratchStart(0%nat,(0%Z,[(1%nat,1%Z)]))vs ->
scratchStart<=w2n a ->invocation_cell_post a s body ls.
Proof.
intros Code Enter Map Room Above.
pose proof(entered_arguments_length s _ _ _ _ _ _ _ Code Enter(ex_intro _ _ memzero_decl))as Count.
destruct args as[|dst[|size[|extra remaining]]];cbn[length]in Count;try lia.
destruct(checked_scalar_call_argument s (strlit "memzero")[dst;size] body ls rt
_ _ _ 0%nat(strlit "dst")dst Code Enter memzero_decl eq_refl eq_refl)
as(base & -> & EvalD & Base).
destruct(checked_scalar_call_argument s (strlit "memzero")[dst;size] _ ls rt
_ _ _ 1%nat(strlit "n")size Code Enter memzero_decl eq_refl eq_refl)
as(len & _ & EvalL & Length).
pose proof(relative_argument_room s _ vs 0%nat 1%nat dst size base len
Map eq_refl eq_refl EvalD EvalL Room)as Fits.
apply(invocation_cell_from_stores s _ _ _ ls rt a Code Enter).
refine(memzero_reached_writes (set_locals ls(dec_clock s))base(w2n len)a Base _ _ _).
- rewrite n2w_w2n;exact Length.
- pose proof scratch_word;lia.
- lia.
Qed.

Local Lemma modular_buffer_frame {F}(s:state 64 F)args vs body ls rt a:
code s=guest_table ->Qz1d0.entry_call s(strlit "buffer_read")args body ls rt ->
extra.OPT_MMAP(eval s)args=Some vs ->
prel_holds scratchStart(4%nat,(0%Z,[(3%nat,1%Z)]))vs ->
scratchStart<=w2n a ->invocation_cell_post a s body ls.
Proof.
intros Code Enter Map Room Above.
pose proof(entered_arguments_length s _ _ _ _ _ _ _ Code Enter(ex_intro _ _ buffer_decl))as Count.
destruct args as[|buf[|len[|start[|size[|out[|extra remaining]]]]]];
cbn[length]in Count;try lia.
destruct(checked_scalar_call_argument s (strlit "buffer_read")[buf;len;start;size;out] body ls rt
_ _ _ 4%nat(strlit "out")out Code Enter buffer_decl eq_refl eq_refl)
as(dst & -> & EvalD & Dst).
destruct(checked_scalar_call_argument s (strlit "buffer_read")[buf;len;start;size;out] _ ls rt
_ _ _ 3%nat(strlit "size")size Code Enter buffer_decl eq_refl eq_refl)
as(n & _ & EvalL & Size).
destruct(checked_scalar_call_argument s (strlit "buffer_read")[buf;len;start;size;out] _ ls rt
_ _ _ 1%nat(strlit "buf_len")len Code Enter buffer_decl eq_refl eq_refl)
as(total & _ & _ & Length).
destruct(checked_scalar_call_argument s (strlit "buffer_read")[buf;len;start;size;out] _ ls rt
_ _ _ 2%nat(strlit "start")start Code Enter buffer_decl eq_refl eq_refl)
as(off & _ & _ & Offset).
pose proof(relative_argument_room s _ vs 4%nat 3%nat out size dst n
Map eq_refl eq_refl EvalD EvalL Room)as Fits.
intros r t Run Flow.
destruct(quiet_call_finishes_as_return s t (strlit "buffer_read") _ _ ls rt r
Code buffer_quiet Enter Run Flow)as(ret & ->).
pose proof scratch_word as Narrow.
destruct(buffer_read_range (set_locals ls(dec_clock s))t dst n total off ret
Code Dst Size Length Offset ltac:(lia)ltac:(lia)Run)as(_ & Outside).
change(memory s a)with(memory(set_locals ls(dec_clock s))a).
apply Outside;right;lia.
Qed.

Definition modexp_division_room (vs:list(panSem.v 64))(H:N):Prop:=
exists q r u m v n un vn,
vs=[q;r;u;ValWord m;v;ValWord n;un;vn] /\
w2n n<=w2n m /\1<=w2n n /\w2n m<=4096 /\
(forall p,q=ValWord p ->w2n p+8*w2n m<=H) /\
(forall p,r=ValWord p ->w2n p+8*w2n n<=H) /\
(forall p,un=ValWord p ->w2n p+8*w2n m+8<=H) /\
(forall p,vn=ValWord p ->w2n p+8*w2n n<=H).

Definition modular_division_memory_frame {F}(a:word 64):Prop:=
forall(s:state 64 F) args vs body ls rt,
code s=guest_table ->
Qz1d0.entry_call s(strlit "bn_divmnu")args body ls rt ->
extra.OPT_MMAP(eval s)args=Some vs ->
modexp_division_room vs scratchStart ->
invocation_cell_post a s body ls.

Theorem initialized_modexp_batch7_frame_buffered input ctxt initial k site caller args ls rt ev a:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
reached Qz15.entry_call (set_clock k initial)site caller ->
calls_here site mR args ->
Qz1d0.entry_call caller mR args(Qz13ba.bodyof mR)ls rt ->
FLOOKUP(globals caller)(strlit "ev")=Some(ValWord ev) ->
frame_record ev ->scratchStart<=w2n a ->
precompile_buffered_cell ev a ->
@modular_division_memory_frame HostMemory.HostMemory a ->
invocation_cell_post a caller(Qz13ba.bodyof mR)ls.
Proof.
intros Decls Visit Here Entry Active Record Above Outside Division.
set(en:=set_locals ls(dec_clock caller)).
destruct(initialized_precompile_entry_layout input ctxt initial k site caller mR args _ ls rt
Decls Visit modular_portable Here Entry)as(Map & Statics & _ & _ & Alloc).
assert(Code:code caller=guest_table)by exact(proj1 Map).
assert(Hd:scratchStart<dimword 64)by(pose proof scratch_word;lia).
refine(portable_precompile_buffered_cell isWR caller mR args _ ls rt ev a Code modular_portable Entry Active
Record Above Outside _ _ _).
- exact(actR_store isWR ralts (fun g=>memb g rS) statT retsR prelR prrR rrelR scratchStart
(Qz13ba.bodyof mR)en [] [] ([],[]) Code Hd(N.le_refl _)Alloc(proj1 b7_ok)
(b7_HG scratchStart en Code Statics)(okH7 _ _)(okR_nil _ _)(sok7 _)(b7_fall)
retsR_sound rrelR_sound).
- exact(closed7_byte scratchStart en Code Hd(N.le_refl _)Alloc Statics).
- intros b be p s f actual bd als art At Called Summary Enter.
pose proof(act_reached isWR _ _ _ _ _ _ At)as AtSite.
pose proof(path_code _ en Code _ _ AtSite)as Cs.
pose proof(activation_calls_sound isWR (Qz13ba.bodyof mR)en rS
modular_helpers b be p s f actual Code modular_helpers_checked At Called Summary)as Checked.
pose proof Enter as(vs & Operands & Lookup & Tick).
destruct(closed7_wcall scratchStart en Code Hd(N.le_refl _)Alloc Statics
b be p s f actual vs At Called Operands)as(Relative & Relations).
unfold modular_helpers in Checked;apply orb_true_iff in Checked as[Heap|Other].
+ intros r out Run _;exact(heap_helper_keeps_cell s out f actual bd als art r Cs Heap Enter Run a).
+ apply memb_in in Other;cbn[map In]in Other;destruct Other as[<-|[<-|[<-|[<-|[<-|[]]]]]].
* pose proof(portable_precompile_keeps_active caller mR args _ ls rt ev Code modular_portable Entry Active
_ _ AtSite)as Current.
exact(standard_helper_buffered_cell s (strlit "charge_gas") actual bd als art ev a [] Cs
eq_refl Enter Current Record Above Outside eq_refl ltac:(intros e n addr Empty;contradiction)).
* exact(modular_buffer_frame s actual vs bd als art a Cs Enter Operands
(Relative _(or_introl eq_refl))Above).
* exact(modular_copy_frame s actual vs bd als art a Cs Enter Operands
(Relative _(or_introl eq_refl))Above).
* exact(modular_zero_frame s actual vs bd als art a Cs Enter Operands
(Relative _(or_introl eq_refl))Above).
* apply(Division s actual vs bd als art Cs Enter Operands).
pose proof(entered_values_length s _ _ vs bd als art _ Cs Lookup(ex_intro _ _ division_decl))as Arity.
destruct vs as[|q[|r[|u[|m[|v[|n[|un[|vn[|extra remaining]]]]]]]]];
cbn[length map]in Arity;try lia.
destruct(closed7_divmnu scratchStart en Code Hd(N.le_refl _)Alloc Statics
b be p s actual q r u m v n un vn At Called Operands)
as(mw & nw & -> & -> & Order & Pos & Limit & Q & R & Un & Vn).
exists q,r,u,mw,v,nw,un,vn;auto 8.
Qed.
End Qz1ba4.

Module Qz1ba5.
Import Qz1b01.
Import Qz30f Qz2ef.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz1b47 Qz1b4d Qz13c3 Qz1b4a Qz375 Qz15 Qz1dd Qz1d0 Qz1029 Qz174f Qz342 Qzda0 Qz257 Qz1e3 Qz1265 Qz1e Qzd Qzf Qz136.
Open Scope N_scope.
Local Abbreviation emitter:=(function_body guestFn_emit_transfer_log).

Import Qz1b57 Qz754 Qz1b77 Qz1073 Qz505 Qz163 Qza1 Qz1252 Qzb0 Qza0 Qzc7 Qz2c1 Qz1c4 Qz6f Qzeb Qz1978 Qzd9f Qz13c3 Qz1b78 Qz248 Qz5d7 Qz5d5 Qz30a Qz306 Qz5d8 Qz12de Qz633 Qz432 Qz1b43 Qz1b79.
Local Definition tail_test(p:prog 64):=match p with Seq(Call _ f _) _=>bool_decide(f=strlit "log_append")|_=>false end.
Local Definition log_args:list(exp 64):=[Var Global(strlit "ev");Var Local(strlit "log")].
Local Definition log_site:prog 64:=Call(Some(None,None))(strlit "log_append")log_args.
Local Definition payload:=match emitter with DecCall _ _ _ _ (Seq _ q)=>q|_=>panLang.Skip end.
Local Definition test:=match emitter with DecCall _ _ _ _ (Seq p _)=>p|_=>panLang.Skip end.
Local Example tail_checked:returned_tail tail_test payload=Some(Seq log_site(panLang.Return(Const(n2w 0)))).
Proof. reflexivity. Qed.
Local Opaque evaluate guest_table.

Import Qz1b7b Qz1b7a Qz1b20 Qz1b31 Qz1b1b Qz1b17 Qz1e Qz1b1a Qz1b14 Qz1b0d Qz1b7c Qz1b84 Qz1b97 Qz1ba1 Qz12c Qz1acb Qz96.
Open Scope N_scope.
Local Opaque evaluate.

(* If a step keeps every owned packet cell, the owned cells themselves are unchanged. *)
Lemma owned_cell_transfer {F}(s t:state 64 F) p r a:
full_packet s p r ->(forall b,owned_packet_cell s p b ->memory t b=memory s b) ->
owned_packet_cell t p a ->owned_packet_cell s p a.
Proof.
intros(tab & keys & nodes & ord & cap & size & stride & P136 & R & Order & Own & Rb & Lh & Cl) Keep A.
pose proof Order as(_ & _ & _ & _ & Top).
assert(Room:w2n tab+88<=dimword 64)by(pose proof(w2n_lt p);lia).
assert(K136:gas_cell t p 136=gas_cell s p 136)by(unfold gas_cell;apply Keep;left;exists tab;split;[exact P136|right;left;reflexivity]).
assert(Bd:forall b,bounded_deletion_cell s tab b ->memory t b=memory s b)by(intros b B;apply Keep;left;exists tab;split;[exact P136|right;right;exact B]).
destruct A as[(t' & T' & D)|(l & L & i & I & ->)].
- rewrite K136,P136 in T';injection T' as <-.
left;exists tab;split;[exact P136|exact(proj1(deletion_cells_transfer s t tab p Room Bd a)D)].
- destruct Own as(l' & data & count & c & L88 & _).
assert(K88:gas_cell t p 88=gas_cell s p 88)by(unfold gas_cell;apply Keep;left;exists tab;split;[exact P136|left;reflexivity]).
rewrite K88,L88 in L;injection L as <-.
right;exists l';split;[exact L88|exists i;split;[exact I|reflexivity]].
Qed.

(* Owned cells transfer when only the deletion cells (with both handles) are kept. *)
Lemma owned_cell_transfer_dl {F}(s t:state 64 F) p r a:
full_packet s p r ->(forall tab,gas_cell s p 136=panSem.Word tab ->forall b,deletion_log_cells s tab p b ->memory t b=memory s b) ->
owned_packet_cell t p a ->owned_packet_cell s p a.
Proof.
intros(tab & keys & nodes & ord & cap & size & stride & P136 & R & Order & Own & Rb & Lh & Cl) Keep A.
pose proof Order as(_ & _ & _ & _ & Top).
assert(Room:w2n tab+88<=dimword 64)by(pose proof(w2n_lt p);lia).
specialize(Keep tab P136).
assert(K136:gas_cell t p 136=gas_cell s p 136)by(unfold gas_cell;apply Keep;right;left;reflexivity).
assert(Bd:forall b,bounded_deletion_cell s tab b ->memory t b=memory s b)by(intros b B;apply Keep;right;right;exact B).
destruct A as[(t' & T' & D)|(l & L & i & I & ->)].
- rewrite K136,P136 in T';injection T' as <-.
left;exists tab;split;[exact P136|exact(proj1(deletion_cells_transfer s t tab p Room Bd a)D)].
- destruct Own as(l' & data & count & c & L88 & _).
assert(K88:gas_cell t p 88=gas_cell s p 88)by(unfold gas_cell;apply Keep;left;reflexivity).
rewrite K88,L88 in L;injection L as <-.
right;exists l';split;[exact L88|exists i;split;[exact I|reflexivity]].
Qed.

Import Qz1d0 Qz1e3 Qz257 Qzda0 Qz375 Qz786 Qz1b4a Qz2ef Qz1dd Qz959 Qz78f Qz1ba4 Qz1b1d Qzd9f Qz15 Qz1ba0 Qz125c Qz483 Qz1e Qz96 Qz1a0 Qz9b.

(* The prologue invariant: full packet, owned cells only from the entry set, operand bank fields kept. *)
Definition prologue_packet_q {F}(p:state 64 F) ev rec (x:state 64 F):=
full_packet x ev rec /\(forall a,owned_packet_cell x ev a ->owned_packet_cell p ev a) /\
memory x(ev+n2w 8)%w=memory p(ev+n2w 8)%w /\memory x(ev+n2w 232)%w=memory p(ev+n2w 232)%w /\
memory x(ev+n2w 88)%w=memory p(ev+n2w 88)%w.

Lemma q_transfer {F}(p x y:state 64 F) ev rec:
memory_globals y=memory_globals x ->mapped x ->mapped y ->prologue_packet_q p ev rec x ->prologue_packet_q p ev rec y.
Proof.
intros E Mx My(Pk & Ow & K8 & K232 & K88).
pose proof(f_equal fst E:memory y=memory x)as Mem;pose proof(f_equal snd E:globals y=globals x)as Gl.
split;[|split;[|split;[|split]]].
- apply(full_packet_frame x y ev rec Pk(mapped_addrs x y Mx My));[intros low L;unfold allocated_through in *;rewrite Gl;exact L|intros a _;rewrite Mem;reflexivity].
- intros a A;apply Ow;exact(owned_cell_transfer x y ev rec a Pk ltac:(intros b _;rewrite Mem;reflexivity) A).
- rewrite Mem;exact K8.
- rewrite Mem;exact K232.
- rewrite Mem;exact K88.
Qed.

Lemma q_step {F}(p u t:state 64 F) ev rec:
prologue_packet_q p ev rec u ->mapped u ->mapped t ->
(forall low,allocated_through low(globals u) ->allocated_through low(globals t)) ->
(forall a,owned_packet_cell u ev a \/a=(ev+n2w 8)%w \/a=(ev+n2w 232)%w ->memory t a=memory u a) ->
prologue_packet_q p ev rec t.
Proof.
intros(Pk & Ow & K8 & K232 & K88) Mu Mt Mono Keep.
assert(O88:owned_packet_cell u ev(ev+n2w 88)%w)
by(destruct Pk as(tab & keys & nodes & ord & cap & size & stride & P136 & _);left;exists tab;split;[exact P136|left;reflexivity]).
split;[|split;[|split;[|split]]].
- exact(full_packet_frame u t ev rec Pk(mapped_addrs u t Mu Mt)Mono(fun b B=>Keep b(or_introl B))).
- intros a A;apply Ow;exact(owned_cell_transfer u t ev rec a Pk(fun b B=>Keep b(or_introl B))A).
- rewrite(Keep _(or_intror(or_introl eq_refl)));exact K8.
- rewrite(Keep _(or_intror(or_intror eq_refl)));exact K232.
- rewrite(Keep _(or_introl O88));exact K88.
Qed.

Lemma mutates_names f:prologue_mutates f=true ->f=strlit "move_ether" \/f=strlit "run_precompile" \/f=strlit "emit_transfer_log".
Proof.
unfold prologue_mutates,prologue_writers;cbn[existsb];intros H;rewrite !orb_true_iff in H.
destruct H as[H|[H|[H|H]]];try discriminate H;apply bool_decide_spec in H;tauto.
Qed.

Local Example writer_bodies:bodyof(strlit "run_precompile")=precompile_dispatch /\
bodyof(strlit "emit_transfer_log")=function_body guestFn_emit_transfer_log /\evm_quiet_fn(strlit "emit_transfer_log")=true.
Proof. split;[|split];vm_compute;reflexivity. Qed.

(* The frame_prologue keeps the active frame's full packet, its owned cells and its operand bank fields. *)
Theorem prologue_keeps_packet input ctxt s0 k p z rr ev rec:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
mapped start ->reached Qz15.entry_call start prologue p ->
active_child p ev ->frame_record ev ->full_packet p ev rec ->
(forall a,owned_packet_cell p ev a ->scratchStart<=w2n a) ->
(forall a,owned_packet_cell p ev a ->a=(ev+n2w 88)%w \/a=(ev+n2w 136)%w \/w2n a<w2n ev \/w2n ev+280<=w2n a) ->
(forall a,owned_packet_cell p ev a \/a=(ev+n2w 8)%w \/a=(ev+n2w 232)%w ->transfer_call_frame p a) ->
evaluate(prologue,p)=(rr,z) ->finish_or_error rr ->prologue_packet_q p ev rec z.
Proof.
intros D start M Root Act Fr Pk0 Scr Out Move Run Flow.
pose proof(path_mapped _ _ _ _ M Root)as Mp.
pose proof(path_code _ _ (proj1 M) _ _ Root)as Cp.
pose proof Fr as(Pf & Roof & _);change scratchEnd with 2965299200 in Roof;change(scratchStart<=w2n ev)in Pf.
assert(Off:forall j,j<=232 ->w2n(ev+n2w j)%w=w2n ev+j)by(intros j J;apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
apply(mapped_lift_get _ z(mapped_preserved _ _ _ _ Run Mp)).
apply(prologue_writer_inv p z _ 0 rr Cp Run Flow(N.le_0_l _)).
- intros u t E L;exact(mapped_lift_frame _ u t E L).
- intros y E My;apply(q_transfer p p y ev rec E Mp My);split;[exact Pk0|split;[auto|split;[reflexivity|split;reflexivity]]].
- intros site f args u body ls rt r t Wr Here At Enter Ex Fl _ Pu y E My.
pose proof(reached_trans _ _ _ _ _ _ Root At)as Ru.
pose proof(path_mapped _ _ _ _ M Ru)as Mu.
pose proof(path_code _ _ Cp _ _ At)as Cu.
pose proof(mapped_lift_get _ u Mu Pu)as Qu.
set(en:=set_locals ls(dec_clock u))in *.
assert(Child:child_run site u body en).
{ destruct site;cbn[calls_here]in Here;try contradiction;destruct Here as[-> ->];
[exact(called_run _ _ _ _ _ _ _ Enter)|exact(bound_run _ _ _ _ _ _ _ _ _ Enter)]. }
pose proof(reached_child _ _ _ _ _ _ Ru Child)as Ren.
pose proof(path_mapped _ _ _ _ M Ren)as Men.
pose proof(mapped_preserved _ _ _ _ Ex Men)as Mt.
apply(q_transfer p t y ev rec E Mt My).
pose proof(eq_trans(proj2(reached_keeps_key _ _ (proj1 closed_active_frame) _ _ _ _ Cp (proj1 prologue_keeps_active) At))Act)as EvU.
assert(Mono:forall low,allocated_through low(globals u) ->allocated_through low(globals t))
by(intros low L;exact(prologue_writer_heap_floor u t f args body ls rt r low Cu(mutates_names f Wr)Enter L Ex Fl)).
destruct Qu as(Pk & Ow & K8 & K232 & K88).
assert(Sub:forall a,owned_packet_cell u ev a \/a=(ev+n2w 8)%w \/a=(ev+n2w 232)%w ->owned_packet_cell p ev a \/a=(ev+n2w 8)%w \/a=(ev+n2w 232)%w)
by(intros a[O|R];[left;exact(Ow a O)|right;exact R]).
destruct(mutates_names f Wr)as[->|[->| ->]].
+ apply(q_step p u t ev rec(conj Pk(conj Ow(conj K8(conj K232 K88))))Mu Mt Mono).
intros a A;exact(Move a(Sub a A)site u args body ls rt At Here Enter r t Ex Fl).
+ apply(q_step p u t ev rec(conj Pk(conj Ow(conj K8(conj K232 K88))))Mu Mt Mono).
pose proof(entry_body u _ args body ls rt Cu Enter)as Eb;rewrite(proj1 writer_bodies)in Eb;subst body.
intros a A;assert(High:scratchStart<=w2n a)by(destruct(Sub a A)as[B|[->| ->]];[exact(Scr a B)|rewrite Off by lia;lia|rewrite Off by lia;lia]).
pose proof(@Qz1ba0.modexp_division_frame HostMemory.HostMemory a High)as Ma.
destruct A as[O|[->| ->]].
* destruct(Out a(Ow a O))as[->|[->|Outside]].
-- exact(initialized_dispatch_keeps_handles input ctxt s0 k site u args ls rt ev 88 r t D Ru Here Enter EvU Fr(or_introl eq_refl)Ex Fl).
-- exact(initialized_dispatch_keeps_handles input ctxt s0 k site u args ls rt ev 136 r t D Ru Here Enter EvU Fr(or_intror eq_refl)Ex Fl).
-- exact(initialized_dispatch_keeps_observed_cell input ctxt s0 k site u args ls rt ev a r t D Ru Here Enter EvU Fr(Scr a(Ow a O))(or_introl Outside)Ma Ex Fl).
* refine(initialized_dispatch_keeps_observed_cell input ctxt s0 k site u args ls rt ev _ r t D Ru Here Enter EvU Fr _ _ Ma Ex Fl);
[rewrite Off by lia;lia|right;exists 8;split;[right;left;reflexivity|reflexivity]].
* refine(initialized_dispatch_keeps_observed_cell input ctxt s0 k site u args ls rt ev _ r t D Ru Here Enter EvU Fr _ _ Ma Ex Fl);
[rewrite Off by lia;lia|right;exists 232;split;[right;right;right;reflexivity|reflexivity]].
+ pose proof(quiet_callee u _ args body ls rt Cu Enter(proj2(proj2 writer_bodies)))as Quiet.
pose proof(entry_body u _ args body ls rt Cu Enter)as Eb;rewrite(proj1(proj2 writer_bodies))in Eb;subst body.
destruct r as[res|];[|contradiction].
destruct res;cbn in Fl;try contradiction.
2:{ subst;exfalso;exact(evm_free_sound(_,en)(path_code _ _ (proj1 M) _ _ Ren)Quiet _ _ Ex _ eq_refl). }
assert(Hp:exists hp,heap_ptr_at u hp /\w2n hp<=w2n heap_limit)
by(destruct Pk as(tab & keys & nodes & ord & cap & size & stride & _ & R & _);exact(ready_heap u _ _ _ _ _ _ _ R)).
destruct Hp as(hp & H & Hi).
assert(Pen:full_packet en ev rec)by(apply(full_packet_frame u en ev rec Pk eq_refl);[intros low L;exact L|intros;reflexivity]).
assert(Sen:forall a,owned_packet_cell en ev a ->scratchStart<=w2n a)
by(intros a A;exact(Scr a(Ow a(owned_cell_transfer u en ev rec a Pk ltac:(intros;reflexivity) A)))).
split;[|split;[|split;[|split]]].
* exact(emitter_keeps_packet input ctxt s0 k en t ev rec hp _ D M Ren Fr EvU H Hi Pen Sen Ex).
* intros a A;apply Ow;apply(owned_cell_transfer_dl u t ev rec a Pk);[|exact A].
intros tab T b B;exact(emitter_keeps_dl input ctxt s0 k en t ev rec hp _ tab b D M Ren Fr EvU H Hi Pen Sen T B Ex).
* rewrite(emitter_keeps_bank_fields input ctxt s0 k en t ev rec hp _ 8 D M Ren Fr EvU H Hi Pen Sen(or_introl eq_refl)Ex);exact K8.
* rewrite(emitter_keeps_bank_fields input ctxt s0 k en t ev rec hp _ 232 D M Ren Fr EvU H Hi Pen Sen(or_intror(or_intror eq_refl))Ex);exact K232.
* rewrite(emitter_keeps_bank_fields input ctxt s0 k en t ev rec hp _ 88 D M Ren Fr EvU H Hi Pen Sen(or_intror(or_introl eq_refl))Ex);exact K88.
Qed.
End Qz1ba5.

Module Qz1ba6.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz793 Qz483 Qz859 Qz85b Qz78f Qz505 Qza1 Qza2 Qz3ba Qz791 Qz785 Qz489 Qz864 Qz487 Qz4f8 Qz136 Qz2e6 Qz9c Qz9d Qzc4 Qz12c Qzb Qz37d Qz257 Qz1d0 Qz30f Qz1dd Qz2ef Qz1e Qz256 Qz15 Qzf Qzd Qz255 Qzc0 Qz190 Qz1e2.

Open Scope N_scope.
Local Opaque evaluate.

Local Opaque guest_table guestAst.

Import Qz13c6 Qzd9f Qzef8 Qz4c7 Qz78d Qz36b Qz26 Qz1e3 Qz30c Qz7ca Qz95b.

Import Qz2c4 Qz79a Qz1b3d Qz1b34 Qz197c Qz1b3c Qz1b3e Qz1b40 Qz11fa Qz9f5 Qz1b41 Qze6e Qz876 Qz85b Qz85a Qz85c Qz853 Qz870 Qz4f8 Qzec0 Qz1d0 Qz30f Qz791 Qz96 Qz45f Qzef7 Qz487 Qza1.
Import Qz13c7 Qz13c4 Qz1b20 Qz1b17 Qz1b31 Qz1857 Qz30a Qz306 Qz5d8 Qz633 Qz248 Qz3ba Qz13c3 Qzaf Qz788 Qz1ba5 Qz432 Qzeb Qz6f.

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
End Qz1ba6.

Module Qz1ba7.
Import Qzd77.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Qzd80 Qz12c Qzd Qzb Qzd71 Qz96 Qzd6c Qzdee Qz1210 Qz1e Qz2ef Qzd78 Qzf2c Qza0 Qz1d0 Qzdf4 Qzd81 Qzf Qz819 Qz1a0 Qz9b.

Open Scope N_scope.

Import Qzdff Qzc45 Qz84d Qzd7b Qz84b Qzd75 Qz89e Qza0c Qzf20.
Import Qzf0f Qz848 Qza0f.
Import Qz1569 Qz1210 Qz819 Qzd81.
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

Import Qz1b21 Qz1b2c Qz1212 Qz1add Qz1b03.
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

Import Qz19ce Qz18f Qz206 Qz1b20 Qz769 Qz432 Qz1a0 Qz9b.
(* continuing_joint_full's P2 callback, discharged from C at the iteration start and the finish_dispatch view. *)



Import Qz1b17 Qz1b0d Qz1b14.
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

Import Qzd80 Qz1ae7.
(* C at a joint-live state whose single active frame is scratch-only. *)



Import Qz1a68 Qz1b20 Qz1acb Qz196e Qz96.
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

Import Qz1b1a Qz1a0 Qz9b Qz136.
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

Import Qzddd Qz2d2 Qzaf Qz258 Qz769 Qz2d0 Qzb Qzf Qzd Qz18e.
Local Example open_registered_keys:forallb(fun k=>call_global_check k(preserves_key k 5)(function_body guestFn_frame_open))registered_handler_keys=true.
Proof. vm_compute;reflexivity. Qed.

(* frame_open keeps C for the existing frames. *)



Import Qzf02 Qz2d4 Qz143a Qz1b31 Qza1 Qz1d0.
(* The snapshot and resume-record stores after frame_open keep C up to the frame_start entry. *)



Import Qz1b32 Qzee5 Qz2e8 Qz361 Qz374 Qz362 Qz375 Qz483 Qz1e Qz1ba6 Qz1b3b Qz257 Qzda0 Qz37d Qz377.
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

Import Qz17aa Qzdfe.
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

Import Qz1b47 Qz1b46 Qz377.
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

Import Qz1b25.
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
End Qz1ba7.

Module Qz1ba8.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz128 Qz8a Qzd Qzf Qzb Qzc4 Qzd9 Qz136 Qza0 Qz99 Qzb0 Qz25 Qz191 Qz8e.
Import Qz192 Qz1f Qz12c Qz9c Qz171.
Import asm.
Import Qz193 Qz13a Qz9d Qz129.
Import Qz194 Qz8b.
Import Qz195.
Import Qz197.
Import Qz1a7.
Import Qz196 Qz1e Qzf6 Qz70 Qz6f Qzeb Qzbf.
Import Qz1a8 Qz1d0 Qz1a9.
Import alignment.

Import Qz18e.
Import Qz572 Qz571 Qz52e Qz197.
Import Qz1a0 Qz5c8 Qz9b Qz1ae Qz1b9 Qz1ada Qz19d Qzd5 Qz9c Qz9d Qzc4 Qzb Qzc7 Qz136 Qz1b8 Qzfe Qz1bd Qz819 Qz12c Qz1acd Qzb4 Qz96 Qz199 Qz99 Qz8a Qzf Qzd Qz318 Qz1700 Qz1e Qz1ad8 Qz198 Qz195.
Import Parameters SourceSemantics.
Import Qz1b5 Qz19c Qz7e2 Qz1bb Qz1b6 Qz22 Qz99e.

Import Qz7e3 Qz512 Qz5a4 Qz514 Qz16fe Qz16fd Qz1ac9 Qz16ff Qz1b7 Qz1bc Qz1ad0 Qz515 Qz197 Qz564 Qz1b6 Qz1e Qz19a Qz59c Qz594 Qz1c3 Qz1b0 Qz1b3 Qz54d Qza0 Qz1ad9 Qz534 Qz192 Qz1ad Qz1ad7.
Import Qz1adc Qz1adb Qz5ca Qz432 Qz1aca Qz19f Qz1acd Qz1ada Qz53d Qz7fc Qz7fe Qz2ef Qz1ad3 Qz1acb Qz1ad2.
Import SourceAllocation.
Import Qz1add Qz1b02.
Import Qz1b03 Qz1b06.
Import Qz1b07 Qz1adc Qz1b25.
Import Qz1b21 Qz1b20 Qz1b1f Qz13b8 Qz819 Qz7f5 Qz1acd.
Import Qz1b26 Qz36a Qz352 Qz1b17 Qz1b0d.
Import Qz1b14 Qz1b1d Qz1b1a.
Import Qz13ff Qz4c7 Qz13e3 Qzf0e Qzef0 Qz122f.
Import Qzd Qzf Qzb Qz2da Qz258 Qz256 Qzfa Qz9f4 Qzd9e Qz3c6 Qz136 Qz96 Qz12c Qzd9f Qzda2 Qz275 Qz2c4 Qz200 Qz206 Qz1d0 Qza0.
Import Parameters.
Import Qze04 Qzd80 Qzd8c Qzdfe Qz1e Qz257 ProtectedGlobal Qz255 Qz1e3.
Import Qz361.
Import Qzc4 Qz12c.
Import Qzee9 Qzeeb Qze14 Qz1e2 Qz489 Qz30f Qze0d Qze13 Qz2ef Qz160 Qz133 Qz1dd.
Import Qz2e8 Qz2d0 Qz200 Qzee7 Qzeb Qz6f Qz487.
Import Qzef4 Qzef2.
Import Qzf15 Qz506.
Import Qzf33 Qzf34 Qzf37.
Import Qzf38.
Import Qz13d7 Qz13d8.
Import Qz13df Qz13dc.
Import Qz363 Qz357 Qz4c6 Qz352 Qz2e6.
Import Qz13e1 Qz13e0.
Import Qz13fe Qz13fd Qze74 Qzeed.
Import Qzeec Qz4fb Qz4f9 Qz18e Qzaf Qz2ce Qz96.
Import Qza1 Qz4ce Qz4c9 Qz4cf Qz4cd Qz4cc Qz9c Qz9d Qz36b Qz190.
Import Qz122e Qzf0c.
Import Qzef3 Qzf76.
Import Qzfcb Qz13dd Qz13d3 Qz13d4.
Import Qz13de Qz1b29 Qz1b26 Qz1b20 Qz1b1a Qz1b1f Qz13b8 Qz1b17 Qz819 Qzee8 Qzeef Qzf35 Qzeee Qz432 Qz1a0 Qz9b Qz258 Qz1b14 Qz1b1d Qz4c7 Qz13e3 Qzf0e Qzef0 Qz122f Qz4d4 Qz4d0 Qzf36 Qz483.
Import Qz1e8 Qz4d6 Qzd9f.
Import Qzee5 Qz362 Qz13e7.
Import Qz1b27 Qz1b2b Qz1b2a Qz1ba7 Qz1b21.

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
End Qz1ba8.

Module Qz1ba9.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz128 Qz8a Qzd Qzf Qzb Qzc4 Qzd9 Qz136 Qza0 Qz99 Qzb0 Qz25 Qz191 Qz8e.
Import Qz192 Qz1f Qz12c Qz9c Qz171.
Import asm.
Import Qz193 Qz13a Qz9d Qz129.
Import Qz194 Qz8b.
Import Qz195.
Import Qz197.
Import Qz1a7.
Import Qz196 Qz1e Qzf6 Qz70 Qz6f Qzeb Qzbf.
Import Qz1a8 Qz1d0 Qz1a9.
Import alignment.

Import Qz18e.
Import Qz572 Qz571 Qz52e Qz197.
Import Qz1a0 Qz5c8 Qz9b Qz1ae Qz1b9 Qz1ada Qz19d Qzd5 Qz9c Qz9d Qzc4 Qzb Qzc7 Qz136 Qz1b8 Qzfe Qz1bd Qz819 Qz12c Qz1acd Qzb4 Qz96 Qz199 Qz99 Qz8a Qzf Qzd Qz318 Qz1700 Qz1e Qz1ad8 Qz198 Qz195.
Import Parameters SourceSemantics.
Import Qz1b5 Qz19c Qz7e2 Qz1bb Qz1b6 Qz22 Qz99e.

Import Qz7e3 Qz512 Qz5a4 Qz514 Qz16fe Qz16fd Qz1ac9 Qz16ff Qz1b7 Qz1bc Qz1ad0 Qz515 Qz197 Qz564 Qz1b6 Qz1e Qz19a Qz59c Qz594 Qz1c3 Qz1b0 Qz1b3 Qz54d Qza0 Qz1ad9 Qz534 Qz192 Qz1ad Qz1ad7.
Import Qz1adc Qz1adb Qz5ca Qz432 Qz1aca Qz19f Qz1acd Qz1ada Qz53d Qz7fc Qz7fe Qz2ef Qz1ad3 Qz1acb Qz1ad2.
Import SourceAllocation.
Import Qz1add Qz1b02.
Import Qz1b03 Qz1b06.
Import Qz1b07 Qz1adc Qz1b25.
Import Qz1b21 Qz1b20 Qz1b1f Qz13b8 Qz819 Qz7f5 Qz1acd.
Import Qz1b26 Qz36a Qz352 Qz1b17 Qz1b0d.
Import Qz1b14 Qz1b1d Qz1b1a.
Import Qz13ff Qz4c7 Qz13e3 Qzf0e Qzef0 Qz122f.
Import Qzd Qzf Qzb Qz2da Qz258 Qz256 Qzfa Qz9f4 Qzd9e Qz3c6 Qz136 Qz96 Qz12c Qzd9f Qzda2 Qz275 Qz2c4 Qz200 Qz206 Qz1d0 Qza0.
Import Parameters.
Import Qze04 Qzd80 Qzd8c Qzdfe Qz1e Qz257 ProtectedGlobal Qz255 Qz1e3.
Import Qz361.
Import Qzc4 Qz12c.
Import Qzee9 Qzeeb Qze14 Qz1e2 Qz489 Qz30f Qze0d Qze13 Qz2ef Qz160 Qz133 Qz1dd.
Import Qz2e8 Qz2d0 Qz200 Qzee7 Qzeb Qz6f Qz487.
Import Qzef4 Qzef2.
Import Qzf15 Qz506.
Import Qzf33 Qzf34 Qzf37.
Import Qzf38.
Import Qz13d7 Qz13d8.
Import Qz13df Qz13dc.
Import Qz363 Qz357 Qz4c6 Qz352 Qz2e6.
Import Qz13e1 Qz13e0.
Import Qz13fe Qz13fd Qze74 Qzeed.
Import Qzeec Qz4fb Qz4f9 Qz18e Qzaf Qz2ce Qz96.
Import Qza1 Qz4ce Qz4c9 Qz4cf Qz4cd Qz4cc Qz9c Qz9d Qz36b Qz190.
Import Qz122e Qzf0c.
Import Qzef3 Qzf76.
Import Qzfcb Qz13dd Qz13d3 Qz13d4.
Import Qz13de Qz1b29 Qz1b26 Qz1b20 Qz1b1a Qz1b1f Qz13b8 Qz1b17 Qz819 Qzee8 Qzeef Qzf35 Qzeee Qz432 Qz1a0 Qz9b Qz258 Qz1b14 Qz1b1d Qz4c7 Qz13e3 Qzf0e Qzef0 Qz122f Qz4d4 Qz4d0 Qzf36 Qz483.
Import Qz1e8 Qz4d6 Qzd9f.
Import Qzee5 Qz362 Qz13e7.
Import Qz1b27 Qz1b2b Qz1b2a Qz1ba7 Qz1b21.

Open Scope N_scope.

Import Qz1ba8 Qz13fe Qz1b2b Qz1b27 Qz1b2e Qz1b30 Qz489.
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


Import Qz17aa Qz1ba7 Qz1b1f Qz1b0d Qzf20.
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
End Qz1ba9.

Module Qz1baa.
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
Import Qz1e Qzc4 Qz1bd Qz19f Qz829 Qz1dd Qz99 Qzb0 Qz96 Qza1 Qz505 Qz163 Qzd Qzf Qz827 Qz197 Qzb Qz12c.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz1d0 Qz15 Qz1e3 Qz5f2 Qz5cd Qz489 Qza0 Qz8e Qzc7 Qza14.
Import Qzd99 Qz822 Qz171 Qzdea Qz1d1 Qz9c9 Qz1e2 Qz2c1 Qz99 Qz351.
Import Qz820 Qzd6c Qz3c6 Qz96 Qz9b Qz9d.
Import Qzdeb Qz142d Qzdec.
Import Qz142e Qza12 Qz15fd Qzc42 Qzc45.

Import Qz342 Qz248 Qz30f Qz33f.


Import Qz2ef Qz34e Qz310 Qz177b Qz281 Qz6f Qzeb.
Definition decrement_mark(p:prog 64):=match p with Assign Global k(Op asm.Sub _) =>bool_decide(k=journal_key)|_=>false end.
Definition decrement_parent(p:prog 64):=match p with Seq a _=>decrement_mark a|_=>false end.
Example decrement_origins:sole_parent decrement_mark journal_body /\sole_parent decrement_parent restore_loop.
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma reached_count_decrement_positive {F}(start s:state 64 F):
code start=guest_table ->reached Qz15.entry_call start count_decrement s ->
exists n,FLOOKUP(globals s)journal_key=Some(ValWord n) /\0<w2n n.
Proof.
intros C At;destruct decrement_origins as(A & B).
destruct(recover_sole_parent _ _ _ _ _ A C At eq_refl)as(body & AtBody & Step).
destruct(recover_sole_parent _ _ _ _ _ B C AtBody eq_refl)as(head & AtHead & Enter).
change(child_run (Seq count_decrement journal_tail) body count_decrement s)in Step;inversion Step;subst.
change(child_run (While Qz281.journal_guard journal_body)head journal_body s)in Enter;inversion Enter;subst.
match goal with G:eval _ Qz281.journal_guard=Some(ValWord _),Nz:_<>n2w 0 |- _ =>
destruct(journal_guard_live _ _ G Nz)as(snap & n & S & N & Less);exists n;split;[exact N|lia] end.
Qed.
End Qz1baa.

Module Qz1bab.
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
Import Qz1e Qzc4 Qz1bd Qz19f Qz829 Qz1dd Qz99 Qzb0 Qz96 Qza1 Qz505 Qz163 Qzd Qzf Qz827 Qz197 Qzb Qz12c.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz1d0 Qz15 Qz1e3 Qz5f2 Qz5cd Qz489 Qza0 Qz8e Qzc7 Qza14.
Import Qzd99 Qz822 Qz171 Qzdea Qz1d1 Qz9c9 Qz1e2 Qz2c1 Qz99 Qz351.
Import Qz820 Qzd6c Qz3c6 Qz96 Qz9b Qz9d.
Import Qzdeb Qz142d Qzdec.
Import Qz142e Qza12 Qz15fd Qzc42 Qzc45.

Import Qz310 Qz30f Qz33f.

Import Qz281 Qz7a7 ProtectedGlobal Qz257 Qz466 Qz342 Qz248.

Import Qz1644 Qz177c Qz1baa Qz177b.
Definition increment_site(p:prog 64):=match p with Assign Global k(Op asm.Add _)=>bool_decide(k=journal_key)|_=>false end.
Definition room_guard(p:prog 64):=match p with If(Cmp asm.NotLower(Var Global k)(Var Global c)) _ _=>bool_decide(k=journal_key)&&bool_decide(c=cap_key)|_=>false end.
Definition copy_callee(f:funname):=bool_decide(f=strlit "alloc")||bool_decide(f=strlit "memcpy")||bool_decide(f=strlit "trap_with").
Definition carry_room live p:=room_guard p ||(live && keeps_key journal_key copy_callee p).
Fixpoint checks_room(live:bool)(p:prog 64):bool:=
(negb(increment_site p)||live) &&
match p with
|Seq a b=>checks_room live a && checks_room(carry_room live a)b
|If _ a b=>checks_room live a &&checks_room live b
|Dec _ _ _ a=>checks_room live a
|DecCall _ _ f _ a=>checks_room(live &&copy_callee f)a
|While _ a=>checks_room false a
|Call(Some(_,Some(_,(_,a)))) _ _=>checks_room false a
|_=>true end.
Definition checked_room_entry(d:funname*(list(varname*shape)*(prog 64*shape))):=checks_room false(fst(snd(snd d))).
Example room_checks:forallb checked_room_entry(functions guestAst)=true /\
forallb(entry_ok journal_key copy_callee)(functions guestAst)=true /\
guest_sites room_guard Qz15.entry_call=[Qzdec.journal_guard;delete_guard].
Proof. vm_compute;repeat split;reflexivity. Qed.
Local Transparent guest_table.
Local Opaque guestAst checks_room checked_room_entry.
Lemma call_room_check {F}(s:state 64 F) f args b ls sh:
code s=guest_table ->Qz1d0.entry_call s f args b ls sh ->checks_room false b=true.
Proof.
intros C(vs & A & L & Tick);unfold lookup_code in L;rewrite C in L.
destruct(FLOOKUP guest_table f)as[[ps[q rt]]|]eqn:D;[|discriminate L];destruct(_ && _)%bool in L;[injection L as <- _ _|discriminate L].
assert(Table:forall fs,forallb checked_room_entry fs=true ->FLOOKUP(FUPDATE_LIST FEMPTY fs) f=Some(ps,(q,rt)) ->checks_room false q=true).
{ intros fs T Found;rewrite FLOOKUP_FUPDATE_LIST in Found;destruct(ALOOKUP _ _)as[v|]eqn:V;[|discriminate Found];injection Found as ->.
apply ALOOKUP_In in V;apply List.in_rev in V;apply forallb_forall with(x:=(f,(ps,(q,rt))))in T;assumption. }
apply(Table (functions guestAst));[exact(proj1 room_checks)|unfold guest_table in D;exact D].
Qed.
Local Opaque guest_table guestAst.
Definition has_room {F}(s:state 64 F):=exists n,FLOOKUP(globals s)journal_key=Some(ValWord n) /\w2n n<journal_capacity.
Lemma room_after_seq {F}(start s t:state 64 F)live a:
code start=guest_table ->cap_range(globals start) ->reached Qz15.entry_call start a s ->
evaluate(a,s)=(None,t) ->(live=true ->has_room s) ->carry_room live a=true ->has_room t.
Proof.
intros C Seed At E Was H;unfold carry_room in H;apply orb_true_iff in H as[G|Old].
- pose proof(reached_selected room_guard _ _ _ _ C At G)as Sites;rewrite(proj2(proj2 room_checks))in Sites.
destruct(reached_capacity_bound start C Seed _ _ At)as(cap & V & Size);pose proof(path_code _ _ C _ _ At)as Cs.
destruct Sites as[<-|[<-|[]]];[destruct(guard_has_room s t cap Cs V E)as(-> & n & N & L)|destruct(deletion_guard_has_room s t cap Cs V E)as(-> & n & N & L)];exists n;split;[exact N|lia|exact N|lia].
- apply andb_true_iff in Old as[On Keep];destruct(Was On)as(n & N & Size);exists n;split;[|exact Size].
rewrite(run_keeps_key _ _ (proj1(proj2 room_checks))(a,s)(path_code _ _ C _ _ At)Keep _ _ E);exact N.
Qed.
End Qz1bab.

Module Qz1bac.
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
Import Qz1e Qzc4 Qz1bd Qz19f Qz829 Qz1dd Qz99 Qzb0 Qz96 Qza1 Qz505 Qz163 Qzd Qzf Qz827 Qz197 Qzb Qz12c.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz1d0 Qz15 Qz1e3 Qz5f2 Qz5cd Qz489 Qza0 Qz8e Qzc7 Qza14.
Import Qzd99 Qz822 Qz171 Qzdea Qz1d1 Qz9c9 Qz1e2 Qz2c1 Qz99 Qz351.
Import Qz820 Qzd6c Qz3c6 Qz96 Qz9b Qz9d.
Import Qzdeb Qz142d Qzdec.
Import Qz142e Qza12 Qz15fd Qzc42 Qzc45.

Import Qz310 Qz30f Qz33f.

Import Qz281 Qz7a7 ProtectedGlobal Qz257 Qz466 Qz342 Qz248.

Import Qz1bab Qz177c Qz1baa Qz177b Qz6f Qzeb.
Local Opaque guestAst guest_table.
Lemma reached_room_flow {F}(start:state 64 F):
code start=guest_table ->cap_range(globals start) ->
forall p s,reached Qz15.entry_call start p s ->
exists live,checks_room live p=true /\(live=true ->has_room s).
Proof.
intros C Seed p s At;induction At as[|p u q z At IH Step].
{ exists false;split;[reflexivity|discriminate]. }
destruct IH as(live & Check & Room);pose proof(path_code _ _ C _ _ At)as Cu.
destruct Step;cbn[checks_room increment_site negb orb andb]in Check;repeat rewrite andb_true_iff in Check.
- exists live;split;[exact Check|exact Room].
- exists live;split;[tauto|exact Room].
- eexists;split;[exact(proj2 Check)|eapply room_after_seq;[exact C|exact Seed|eapply reached_child;[exact At|apply seq_left_run]|eassumption|exact Room]].
- exists live;destruct(negb _);split;tauto.
- exists false;split;[eapply call_room_check;eassumption|discriminate].
- exists false;split;[eapply call_room_check;eassumption|discriminate].
- exists false;split;[exact Check|discriminate].
- exists false;split;[exact Check|discriminate].
- exists false;split;[exact Check|discriminate].
- exists(live && copy_callee f);split;[exact Check|].
intros Flag;apply andb_true_iff in Flag as[On Allowed];destruct(Room On)as(n & N & Size);exists n;split;[|exact Size].
pose proof(allowed_callee journal_key copy_callee(proj1(proj2 room_checks)) _ _ _ _ _ _ Cu H Allowed)as K.
lazymatch type of H0 with evaluate(?b,?en)=(_,?fin)=>change(FLOOKUP(globals fin)journal_key=Some(ValWord n));rewrite(run_keeps_key _ _ (proj1(proj2 room_checks))(b,en) Cu K _ _ H0);exact N end.
Qed.
End Qz1bac.

Module Qz1bad.
Import Base Classical.
Import panLang.
Import panSem.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit.
Import Submission.
Import Qz0 Qz15 Qzd Qz1e Qzaf Qz1d0 Qz233 Qz246 Qz268 Qz26c Qz26a.
Open Scope N_scope.
Import string.
Import mlstring.
Import finite_map.
Import Qz26e Qz26d Qz208 Qz26f Qz270 Qz262 Qz264 Qzf.
Import Qz271 Qz272 Qz299 Qz29a.
Import Qz29b Qz2a0.
Import Qz2b4 Qz2b3 Qz2b5 Qz2b0 Qz2ab.
Import Qz2b6 Qz2b7.
Import Qz2ad Qz2ac Qz144 Qz29d Qz1e2.
Import Qz116 Qz2c5 Qz1fc Qz285 Qz298.
Import Qz127 Qz16 Qzed Qz106 Qzfc Qz284 Qz326 Qz2f0 Qz318 Qzaf Qzb Qzf6.
Import alignment.
Import Qz6c2 Qz740.
Import Qz743.
Import Qz744 Qz281 Qzd6c Qz1bac Qz94f.
Definition capacity_message_table driver:=fold_left add_counted_call message_helpers
(message_seed_at driver |+(strlit "state_restore",restore_price journal_capacity)).
Local Opaque depth_table root_startup driver_allowance guest_table function_body guestAst normal_lookup.




Definition capacity_message_quote:=normal_lookup(capacity_message_table word_driver)(strlit "process_message_call").
End Qz1bad.

Module Qz1bae.
Import Base Classical.
Import panLang.
Import panSem panProps.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit.
Import words.
Import Submission.
Import Qz0 Qz15 Qzd Qz1e Qzaf Qz1d0 Qz233 Qz246 Qz268 Qz26c Qz26a.
Open Scope N_scope.
Import string.
Import mlstring.
Import finite_map.
Import Qz26e Qz26d Qz208 Qz26f Qz270 Qz262 Qz264 Qzf.
Import Qz271 Qz272 Qz299 Qz29a.
Import Qz29b Qz2a0.
Import Qz2b4 Qz2b3 Qz2b5 Qz2b0 Qz2ab.
Import Qz2b6 Qz2b7.
Import Qz668.
Import Qz6c9 Qz6c6.
Import Qz6c2 Qz29d Qz1e2.
Import Qz6c3 Qz2dc Qz116.
Import Qz2f3 Qz303.
Import Qz265 Qz20e Qz223 Qz245.
Import HostMemory.
Import Qz206.
Import Qz6ca Qz6cb Qz6c7 Qz3a8 Qz139 Qz247.
Import Qz6cc Qz462.
Import Qz6d0 Qz6d1 Qz6c8 Qz2aa Qz6c4.
Import Qz6d7 Qz6d9 Qz1ec Qz35b Qz368.
Import Qz37a Qz6da Qz6db.
Import Qz6dc Qz6f7.
Import Qz1a8.
Import Qz302 Qz6f8 Qz716 Qz3e2.
Import Qz73c Qz736 Qz733 Qz71c Qz717 Qz719 Qz71a.
Import Qz744 Qz745 Qz73f Qz746 Qz26 Qz6c1 Qz11d Qz11c.
Import Qz6f Qzb Qz1e3 Qz102 Qz747 Qz269 Qz209 Qzf6 Qz263 Qz45f.
Import Qz748 Qz75d Qz75b Qz757 Qz52e.
Import Qz12c Qz70 Qz193 Qz194 Qz191 Qz752 Qz762 Qz760 Qz530 Qzc4 Qzb0 Qz75c.
Import words.

Import Qz771 Qz197 Qzeb Qz6f Qz772 Qz104 Qz105.
Import Qz207 Qz773 Qz774 Qz775 Qz769 Qz275 Qz364 Qz6df Qz6e8 Qz6f0 Qz6f7 Qz36b Qz36a Qz6e7 Qz352 Qz37a Qz776.
Import Parameters.
Import Qz777.
Import Qz3df Qz77d Qz77a Qz77b Qz779 Qz3f2 Qz77c Qz778 Qz3e1 Qz746 Qz384 Qz1dd Qz747.
Import Qz77e Qz749 Qz74a.
Import Qz751.
Import Qz77f Qz94e Qz782 Qz6c7 Qz6c2.
Import Qz94f.
Import Qz1bad.
Definition capacity_message:=Eval vm_compute in match capacity_message_quote with Some n=>n|None=>0 end.


Definition capacity_transaction_quote:=transaction_cost capacity_message incorporation_work.
Definition capacity_transaction:=Eval vm_compute in match capacity_transaction_quote with Some n=>n|None=>0 end.












Local Opaque normal_lookup message_table_at reached_budget transaction_cost block_work_total capacity_message capacity_transaction sorted_bal_price incorporation_work running_state_root counted_access_price.
End Qz1bae.

Module Qz1baf.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzd Qzf Qzb Qz2da Qz258 Qz256 Qzfa Qz9f4 Qzd9e Qz3c6 Qz136 Qz96 Qz12c Qzd9f Qzda2 Qz275 Qz2c4 Qz200 Qz206 Qz1d0 Qza0.
Import Parameters.
Import Qze04 Qzd80 Qzd8c Qzdfe Qz1e Qz257 ProtectedGlobal Qz255 Qz1a0 Qz9b Qz1e3.
Import Qze74 Qz361.
Import Qzc4 Qz1e8 Qz4d6 Qzee8 Qz4d0 Qz12c Qz96.
Import Qzee9 Qzeeb Qze14 Qz1e2 Qz489 Qz30f Qze0d Qze13 Qz483 Qz2ef Qz160 Qz133 Qz1dd.
Import Qzeec Qzeed Qz2e8 Qz2d0 Qz200 Qzee7 Qzeb Qz6f Qz487 Qza1.
Import Qzef3 Qzef4 Qzef2.
Import Qzf15.
Import Qzf17 Qz504 Qz500 Qz6f3 Qz502 Qz1ee Qzf18 Qzb4 Qz506.
Import Qz4c7 Qz4cc Qz129 Qz135 Qz4c9 Qzef0 Qz9d Qz8a Qzd5.
Import asm.
Import lemmas.
Import Qzf19 Qz9db Qz99 Qz197.
Import Qz4a1 Qz49e Qzeec Qzf1a Qz11 Qz190 Qz36b.
Import Qz1214.
Import Qz120e.
Import Qz1404 Qz505 Qzef3.
Import Qz1d6.
Import Qz1d2.

Import Qz1409.

Import Qz1407.
Import Qz1402 Qz1403 Qz1405 Qz1406 Qz1408 Qz140a Qz140b Qz140c Qzf38 Qzf3c.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Lemma linked_swap_positions_call {F}(s t:state 64 F)ev rec left_arg right_arg i j sp r bs pl rows n bo arr tx log builder msg fence first account storage:
mapped s ->frame_record ev ->eval s left_arg=Some(ValWord i) ->eval s right_arg=Some(ValWord j) ->gas_cell s ev 16=panSem.Word sp ->w2n i<w2n sp ->w2n j<w2n sp ->
linked_frame_state s ev rec bs pl rows n bo arr tx log builder msg fence first account storage ->evaluate(panLang.Call(Some(None,None))(strlit "stack_swap_positions")[left_arg;right_arg],s)=(r,t) ->launch_flow r ->
linked_frame_state t ev rec bs pl rows n bo arr tx log builder msg fence first account storage.
Proof.
intros M Fr Left Right Height FitsI FitsJ Live E Flow;rewrite evaluate_eqn in E;cbn[evaluate_body extra.OPT_MMAP]in E;rewrite Left,Right in E;cbn[option.OPTION_BIND]in E.
assert(Fn:FLOOKUP guest_table(strlit "stack_swap_positions")=Some([(strlit "i",One);(strlit "j",One)],(function_body guestFn_stack_swap_positions,One)))by(vm_compute;reflexivity).
unfold lookup_code in E;rewrite(proj1 M),Fn in E;destruct(_ && _)%bool in E;[|injection E as <- <-;contradiction].
destruct(clock s=?0)in E;[injection E as <- <-;contradiction|];rewrite fix_clock_evaluate in E.
lazymatch type of E with context[evaluate(function_body guestFn_stack_swap_positions,?st)]=>set(en:=st)in E end.
destruct(evaluate(function_body guestFn_stack_swap_positions,en))as[[res|]u]eqn:Body;try rewrite Body in E.
2:{ injection E as <- <-;contradiction. }
destruct res as[| | | |v|tag ex|evt];try solve[injection E as <- <-;contradiction].
- destruct(negb _)in E;injection E as <- <-;[contradiction|].
apply(linked_frame_transfer u (set_locals (locals s) u) ev rec bs pl rows n bo arr tx log builder msg fence first account storage eq_refl);exact(stack_swap_linked_return en u ev rec i j sp _ bs pl rows n bo arr tx log builder msg fence first account storage M Fr eq_refl eq_refl Height FitsI FitsJ (linked_frame_transfer s en ev rec bs pl rows n bo arr tx log builder msg fence first account storage eq_refl Live) Body).
- injection E as <- <-;change(tag=strlit "EvmErr")in Flow;subst tag.
exfalso;exact(evm_error_free_sound (fun _=>false)(fun _ Bad=>False_rect _ ltac:(discriminate Bad)) (function_body guestFn_stack_swap_positions) eq_refl en u _ (proj1 M) Body).
Qed.
Theorem linked_guarded_swap {F}(x t:state 64 F)ev rec key a b i j mx r bs pl rows n bo arr tx log builder msg fence first account storage:
mapped x ->frame_record ev ->has_word x key mx ->w2n mx+1<dimword 64 ->w2n i<=w2n mx ->w2n j<=w2n mx ->
eval x a=Some(ValWord i) ->eval x b=Some(ValWord j) ->
linked_frame_state x ev rec bs pl rows n bo arr tx log builder msg fence first account storage ->evaluate(guarded_swap_suffix key a b,x)=(r,t) ->finish_or_error r ->
linked_frame_state t ev rec bs pl rows n bo arr tx log builder msg fence first account storage.
Proof.
intros Mx Fr Max Fit I J A B Lx Run Flow.
pose proof Lx as((V & _ & _ & (_base & sp & _cap & _fp & _top & _ & Height & _)) & _).
assert(H:eval x(gas_load(strlit "ev")16)=Some(ValWord sp))by(apply(frame_slot_read x ev _ _ V);[apply(scalar_frame_access x ev _ Mx Fr);[lia|reflexivity]|exact Height]).
assert(Lim:eval x(swap_limit key)=Some(ValWord(n2w(w2n mx+1)))).
{ cbn[swap_limit eval extra.OPT_MMAP];rewrite Max;change(Some(ValWord(mx+(n2w 1+n2w 0))%w)=Some(ValWord(n2w(w2n mx+1))));rewrite(proj1 WORD_ADD_0);rewrite <-(n2w_w2n mx)at 1;now rewrite word_add_n2w. }
assert(Guard:eval x(extended_swap_guard key)=Some(@ValWord 64(if w2n sp<?w2n mx+1 then n2w 1 else n2w 0))).
{ unfold extended_swap_guard;change(match eval x(gas_load(strlit "ev")16)with Some(Val(panSem.Word h))=>match eval x(swap_limit key)with Some(Val(panSem.Word l))=>Some(@ValWord 64(if word_cmp Lower h l then n2w 1 else n2w 0))|_=>None end|_=>None end=Some(@ValWord 64(if w2n sp<?w2n mx+1 then n2w 1 else n2w 0))).
rewrite H,Lim;cbn[ValWord word_cmp];rewrite word_lo_w2n,w2n_n2w,N.mod_small by exact Fit;reflexivity. }
unfold guarded_swap_suffix in Run;
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in Run;cbn[evaluate_body]in Run;rewrite Guard in Run.
destruct(w2n sp<?w2n mx+1)eqn:Test;cbn[ValWord]in Run.
+ change(negb(bool_decide(n2w 1=n2w 0:>word 64)))with true in Run;cbn iota in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body eval]in Run;destruct(FLOOKUP(eshapes x)(strlit "EvmErr"))in Run;[destruct(_ && _)%bool in Run|];injection Run as <- <-;first[exact Lx|exact(linked_frame_transfer x (empty_locals x) ev rec bs pl rows n bo arr tx log builder msg fence first account storage eq_refl Lx)].
+ change(negb(bool_decide(n2w 0=n2w 0:>word 64)))with false in Run;cbn iota in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
apply N.ltb_ge in Test;destruct(evaluate(positioned_swap_call a b,x))as[[err|]u]eqn:Swap in Run.
* injection Run as <- <-;exact(linked_swap_positions_call x u ev rec a b i j sp _ bs pl rows n bo arr tx log builder msg fence first account storage Mx Fr A B Height ltac:(lia) ltac:(lia) Lx Swap Flow).
* pose proof(linked_swap_positions_call x u ev rec a b i j sp _ bs pl rows n bo arr tx log builder msg fence first account storage Mx Fr A B Height ltac:(lia) ltac:(lia) Lx Swap Logic.I)as Lu.
exact(linked_phrase_flow extended_swap_end u t ev rec 1 r bs pl rows n bo arr tx log builder msg fence first account storage eq_refl (mapped_preserved _ _ _ _ Swap Mx) Fr Lu Run ltac:(destruct r as[[| | | |v|tag ex|evt]|];exact Flow || contradiction)).
Qed.
Theorem swapn_decode_linked {F}(s t:state 64 F)ev rec imm r bs pl rows n bo arr tx log builder msg fence first account storage:
mapped s ->frame_record ev ->has_word s(strlit "imm")imm ->linked_frame_state s ev rec bs pl rows n bo arr tx log builder msg fence first account storage ->
evaluate(swapn_decode,s)=(r,t) ->finish_or_error r ->linked_frame_state t ev rec bs pl rows n bo arr tx log builder msg fence first account storage.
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
assert(Lu:linked_frame_state u ev rec bs pl rows n bo arr tx log builder msg fence first account storage).
{ apply(linked_frame_same_data s u ev rec bs pl rows n bo arr tx log builder msg fence first account storage Eq);[rewrite(proj2 Mu),(proj2 M);reflexivity|exact(evaluated_byte_order _ _ _ _ Body)|exact Live]. }
destruct o as[[| | | |v|tag ex|evt]|];try solve[injection E as <- <-;contradiction].
- destruct(_ && _)%bool in E;[|injection E as <- <-;contradiction].
destruct(decode_single_returns_byte en u imm v eq_refl Body)as(idx & -> & Small).
lazymatch type of E with context[evaluate(swapn_suffix,?st)]=>set(x:=st)in E end.
destruct(evaluate(swapn_suffix,x))as[res last]eqn:Tail;injection E as <- <-.
assert(Nval:has_word x(strlit "n")idx)by(reflexivity).
match goal with |- linked_frame_state ?dst _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _=>apply(linked_frame_transfer last dst ev rec bs pl rows n bo arr tx log builder msg fence first account storage eq_refl)end.
exact(linked_guarded_swap x last ev rec (strlit "n")(panLang.Const(n2w 0))(Var Local(strlit "n")) (n2w 0) idx idx res bs pl rows n bo arr tx log builder msg fence first account storage Mu Fr Nval ltac:(change(dimword 64)with 18446744073709551616;lia) (N.le_0_l _) (N.le_refl _) eq_refl Nval (linked_frame_transfer u x ev rec bs pl rows n bo arr tx log builder msg fence first account storage eq_refl Lu) Tail Flow).
- injection E as <- <-;match goal with |- linked_frame_state ?dst _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _=>exact(linked_frame_transfer u dst ev rec bs pl rows n bo arr tx log builder msg fence first account storage eq_refl Lu)end.
Qed.
Theorem swapn_read_linked {F}(s t:state 64 F)ev rec r bs pl rows n bo arr tx log builder msg fence first account storage:
mapped s ->frame_record ev ->linked_frame_state s ev rec bs pl rows n bo arr tx log builder msg fence first account storage ->
evaluate(swapn_read,s)=(r,t) ->finish_or_error r ->linked_frame_state t ev rec bs pl rows n bo arr tx log builder msg fence first account storage.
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
assert(Lu:linked_frame_state u ev rec bs pl rows n bo arr tx log builder msg fence first account storage).
{ apply(linked_frame_same_data s u ev rec bs pl rows n bo arr tx log builder msg fence first account storage Eq);[rewrite(proj2 Mu),(proj2 M);reflexivity|exact(evaluated_byte_order _ _ _ _ Body)|exact Live]. }
destruct o as[[| | | |v|tag ex|evt]|];try solve[injection E as <- <-;contradiction].
- destruct(_ && _)%bool eqn:Shapes in E;[|injection E as <- <-;contradiction].
apply andb_true_iff in Shapes as(S & T);apply bool_decide_spec in S,T.
destruct(shaped_one v ltac:(congruence))as[imm ->].
lazymatch type of E with context[evaluate(swapn_decode,?st)]=>set(x:=st)in E end.
destruct(evaluate(swapn_decode,x))as[res last]eqn:Tail;injection E as <- <-.
assert(Nval:has_word x(strlit "imm")imm)by(reflexivity).
match goal with |- linked_frame_state ?dst _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _=>apply(linked_frame_transfer last dst ev rec bs pl rows n bo arr tx log builder msg fence first account storage eq_refl)end.
exact(swapn_decode_linked x last ev rec imm res bs pl rows n bo arr tx log builder msg fence first account storage Mu Fr Nval (linked_frame_transfer u x ev rec bs pl rows n bo arr tx log builder msg fence first account storage eq_refl Lu) Tail Flow).
- injection E as <- <-;match goal with |- linked_frame_state ?dst _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _=>exact(linked_frame_transfer u dst ev rec bs pl rows n bo arr tx log builder msg fence first account storage eq_refl Lu)end.
Qed.
Theorem op_swapn_linked {F}(s t:state 64 F)ev rec r bs pl rows n bo arr tx log builder msg fence first account storage:
mapped s ->frame_record ev ->linked_frame_state s ev rec bs pl rows n bo arr tx log builder msg fence first account storage ->
evaluate(function_body guestFn_op_swapn,s)=(r,t) ->finish_or_error r ->linked_frame_state t ev rec bs pl rows n bo arr tx log builder msg fence first account storage.
Proof.
intros M Fr Live Run Flow;change(evaluate(Seq(push_charge(n2w 1))swapn_read,s)=(r,t))in Run.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(push_charge(n2w 1),s))as[[err|]x]eqn:Charge in Run.
- injection Run as <- <-;exact(linked_phrase_flow _ s x ev rec 1 _ bs pl rows n bo arr tx log builder msg fence first account storage (push_charge_checked _) M Fr Live Charge Flow).
- exact(swapn_read_linked x t ev rec r bs pl rows n bo arr tx log builder msg fence first account storage (mapped_preserved _ _ _ _ Charge M) Fr (linked_phrase_flow _ s x ev rec 1 _ bs pl rows n bo arr tx log builder msg fence first account storage (push_charge_checked _) M Fr Live Charge Logic.I) Run Flow).
Qed.
Theorem exchange_max_linked {F}(s t:state 64 F)ev rec i j r bs pl rows n bo arr tx log builder msg fence first account storage:
mapped s ->frame_record ev ->has_word s(strlit "n")i ->has_word s(strlit "m")j ->w2n i<=16 ->w2n j<=29 ->linked_frame_state s ev rec bs pl rows n bo arr tx log builder msg fence first account storage ->
evaluate(exchange_max,s)=(r,t) ->finish_or_error r ->linked_frame_state t ev rec bs pl rows n bo arr tx log builder msg fence first account storage.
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
assert(Lu:linked_frame_state u ev rec bs pl rows n bo arr tx log builder msg fence first account storage).
{ apply(linked_frame_same_data s u ev rec bs pl rows n bo arr tx log builder msg fence first account storage Eq);[rewrite(proj2 Mu),(proj2 M);reflexivity|exact(evaluated_byte_order _ _ _ _ Body)|exact Live]. }
destruct o as[[| | | |v|tag ex|evt]|];try solve[injection E as <- <-;contradiction].
- destruct(_ && _)%bool in E;[|injection E as <- <-;contradiction].
pose proof(guest_select_body false en i j eq_refl eq_refl _ _ Body)as ->.
lazymatch type of E with context[evaluate(exchange_suffix,?st)]=>set(x:=st)in E end.
destruct(evaluate(exchange_suffix,x))as[res last]eqn:Tail;injection E as <- <-.
assert(Nval:has_word x(strlit "mx")(select_word false i j))by(reflexivity).
assert(L:has_word x(strlit "n")i)by(unfold has_word,x;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact I).
assert(R:has_word x(strlit "m")j)by(unfold has_word,x;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact J).
pose proof(selected_nat false i j)as Bound;cbn iota in Bound.
match goal with |- linked_frame_state ?dst _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _=>apply(linked_frame_transfer last dst ev rec bs pl rows n bo arr tx log builder msg fence first account storage eq_refl)end.
exact(linked_guarded_swap x last ev rec (strlit "mx")(Var Local(strlit "n"))(Var Local(strlit "m")) i j (select_word false i j) res bs pl rows n bo arr tx log builder msg fence first account storage Mu Fr Nval ltac:(change(dimword 64)with 18446744073709551616;lia) ltac:(lia) ltac:(lia) L R (linked_frame_transfer u x ev rec bs pl rows n bo arr tx log builder msg fence first account storage eq_refl Lu) Tail Flow).
- injection E as <- <-;match goal with |- linked_frame_state ?dst _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _=>exact(linked_frame_transfer u dst ev rec bs pl rows n bo arr tx log builder msg fence first account storage eq_refl Lu)end.
Qed.
Theorem exchange_selected_linked {F}(s t:state 64 F)ev rec imm r bs pl rows n bo arr tx log builder msg fence first account storage:
mapped s ->frame_record ev ->w2n imm<256 ->
let k:=word_xor imm(n2w 143) in has_word s(strlit "q")(word_lsr k 4) ->has_word s(strlit "r")(word_and k(n2w 15)) ->
linked_frame_state s ev rec bs pl rows n bo arr tx log builder msg fence first account storage ->
evaluate(exchange_selected,s)=(r,t) ->finish_or_error r ->linked_frame_state t ev rec bs pl rows n bo arr tx log builder msg fence first account storage.
Proof.
intros M Fr Small k Q R Live Run Flow;unfold exchange_selected in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(exchange_branch,s))as[[err|]x]eqn:Branch in Run.
- injection Run as <- <-;exact(linked_phrase_flow exchange_branch s x ev rec 1 _ bs pl rows n bo arr tx log builder msg fence first account storage eq_refl M Fr Live Branch Flow).
- pose proof(exchange_branch_positions s x _ _ Q R Branch)as Facts.
pose proof(exchange_positions_bounded imm Small)as Fit;unfold exchange_positions in Fit;fold k in Fit.
destruct(w2n(word_lsr k 4)<?w2n(word_and k(n2w 15)))eqn:Choose;cbn iota in Facts,Fit;
destruct Facts as(E & I & J);destruct Fit as(Bi & Bj);
exact(exchange_max_linked x t ev rec _ _ r bs pl rows n bo arr tx log builder msg fence first account storage (mapped_preserved _ _ _ _ Branch M) Fr I J Bi Bj (linked_frame_transfer s x ev rec bs pl rows n bo arr tx log builder msg fence first account storage E Live) Run Flow).
Qed.
Theorem exchange_locals_linked {F}(s t:state 64 F)ev rec imm r bs pl rows n bo arr tx log builder msg fence first account storage:
mapped s ->frame_record ev ->has_word s(strlit "imm")imm ->w2n imm<256 ->linked_frame_state s ev rec bs pl rows n bo arr tx log builder msg fence first account storage ->
evaluate(exchange_locals,s)=(r,t) ->finish_or_error r ->linked_frame_state t ev rec bs pl rows n bo arr tx log builder msg fence first account storage.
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
apply(linked_frame_transfer t5 t ev rec bs pl rows n bo arr tx log builder msg fence first account storage ltac:(congruence)).
exact(exchange_selected_linked s5 t5 ev rec imm r bs pl rows n bo arr tx log builder msg fence first account storage M Fr Small eq_refl eq_refl (linked_frame_transfer s s5 ev rec bs pl rows n bo arr tx log builder msg fence first account storage eq_refl Live) E5 Flow).
Qed.
Lemma exchange_decode_linked {F}(s t:state 64 F)ev rec imm r bs pl rows n bo arr tx log builder msg fence first account storage:
mapped s ->frame_record ev ->has_word s(strlit "imm")imm ->w2n imm<256 ->linked_frame_state s ev rec bs pl rows n bo arr tx log builder msg fence first account storage ->
evaluate(exchange_decode,s)=(r,t) ->finish_or_error r ->linked_frame_state t ev rec bs pl rows n bo arr tx log builder msg fence first account storage.
Proof.
intros M Fr Imm Small Live E Good;unfold exchange_decode in E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(evaluate(exchange_guard,s))as[[err|]x]eqn:G in E.
- injection E as <- <-;exact(linked_phrase_flow exchange_guard s x ev rec 1 _ bs pl rows n bo arr tx log builder msg fence first account storage eq_refl M Fr Live G Good).
- assert(x=s)as ->.
{ rewrite evaluate_eqn in G;cbn[exchange_guard function_body guestFn_op_exchange body evaluate_body]in G.
lazymatch type of G with context[eval s ?e]=>destruct(eval s e)as[[[w]| | ]|]in G end;try discriminate.
destruct(negb _)in G;rewrite evaluate_eqn in G;cbn[evaluate_body eval]in G.
- destruct(FLOOKUP _ _)in G;[destruct(_ && _)%bool in G|];discriminate.
- now injection G. }
exact(exchange_locals_linked s t ev rec imm r bs pl rows n bo arr tx log builder msg fence first account storage M Fr Imm Small Live E Good).
Qed.
Theorem exchange_read_linked {F}(s t:state 64 F)ev rec r bs pl rows n bo arr tx log builder msg fence first account storage:
mapped s ->frame_record ev ->linked_frame_state s ev rec bs pl rows n bo arr tx log builder msg fence first account storage ->
evaluate(exchange_read,s)=(r,t) ->finish_or_error r ->linked_frame_state t ev rec bs pl rows n bo arr tx log builder msg fence first account storage.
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
assert(Lu:linked_frame_state u ev rec bs pl rows n bo arr tx log builder msg fence first account storage).
{ apply(linked_frame_same_data s u ev rec bs pl rows n bo arr tx log builder msg fence first account storage Eq);[rewrite(proj2 Mu),(proj2 M);reflexivity|exact(evaluated_byte_order _ _ _ _ Body)|exact Live]. }
destruct o as[[| | | |v|tag ex|evt]|];try solve[injection E as <- <-;contradiction].
- destruct(_ && _)%bool eqn:Shapes in E;[|injection E as <- <-;contradiction].
apply andb_true_iff in Shapes as(S & T);apply bool_decide_spec in S,T.
destruct(code_immediate_byte en u v Body)as(imm & -> & Small).
lazymatch type of E with context[evaluate(exchange_decode,?st)]=>set(x:=st)in E end.
destruct(evaluate(exchange_decode,x))as[res last]eqn:Tail;injection E as <- <-.
assert(Nval:has_word x(strlit "imm")imm)by(reflexivity).
match goal with |- linked_frame_state ?dst _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _=>apply(linked_frame_transfer last dst ev rec bs pl rows n bo arr tx log builder msg fence first account storage eq_refl)end.
exact(exchange_decode_linked x last ev rec imm res bs pl rows n bo arr tx log builder msg fence first account storage Mu Fr Nval Small (linked_frame_transfer u x ev rec bs pl rows n bo arr tx log builder msg fence first account storage eq_refl Lu) Tail Flow).
- injection E as <- <-;match goal with |- linked_frame_state ?dst _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _=>exact(linked_frame_transfer u dst ev rec bs pl rows n bo arr tx log builder msg fence first account storage eq_refl Lu)end.
Qed.
Theorem op_exchange_linked {F}(s t:state 64 F)ev rec r bs pl rows n bo arr tx log builder msg fence first account storage:
mapped s ->frame_record ev ->linked_frame_state s ev rec bs pl rows n bo arr tx log builder msg fence first account storage ->
evaluate(function_body guestFn_op_exchange,s)=(r,t) ->finish_or_error r ->linked_frame_state t ev rec bs pl rows n bo arr tx log builder msg fence first account storage.
Proof.
intros M Fr Live Run Flow;change(evaluate(Seq(push_charge(n2w 1))exchange_read,s)=(r,t))in Run.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(push_charge(n2w 1),s))as[[err|]x]eqn:Charge in Run.
- injection Run as <- <-;exact(linked_phrase_flow _ s x ev rec 1 _ bs pl rows n bo arr tx log builder msg fence first account storage (push_charge_checked _) M Fr Live Charge Flow).
- exact(exchange_read_linked x t ev rec r bs pl rows n bo arr tx log builder msg fence first account storage (mapped_preserved _ _ _ _ Charge M) Fr (linked_phrase_flow _ s x ev rec 1 _ bs pl rows n bo arr tx log builder msg fence first account storage (push_charge_checked _) M Fr Live Charge Logic.I) Run Flow).
Qed.
End Qz1baf.

Module Qz1bb0.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzd Qzf Qzb Qz2da Qz258 Qz256 Qzfa Qz9f4 Qzd9e Qz3c6 Qz136 Qz96 Qz12c Qzd9f Qzda2 Qz275 Qz2c4 Qz200 Qz206 Qz1d0 Qza0.
Open Scope N_scope.
Import Parameters.
Import Qze04 Qzd80 Qzd8c Qzdfe Qz1e Qz257 ProtectedGlobal Qz255 Qz1a0 Qz9b Qz1e3.
Import Qze74 Qz361.
Import Qzc4 Qz1e8 Qz4d6 Qzee8 Qz4d0 Qz4c7 Qz12c Qz96.
Import Qzee9 Qzeeb Qze14 Qz1e2 Qz489 Qz30f Qze0d Qze13 Qz483 Qz2ef Qz160 Qz133 Qz1dd.
Import Qzeec Qzeed Qz2e8 Qz2d0 Qz200 Qzee7 Qzeb Qz6f Qz487 Qza1.
Import Qzef3 Qzef4 Qzef0 Qzef2.
Local Opaque guest_table guestAst evaluate dispatcher.
Import Qzf0d.
Import Qzf33 Qzf39 Qzf38 Qzf0e.
Import Qz166 Qzf3a Qz165 Qz4c5.
Import Qzf45 Qzf49 Qzf4a Qzf4b Qzf40.
Import Qz1baf Qz1ae5.
Theorem extended_swap_active_warm {F}(s t:state 64 F)b bs pl rows n bo arr tx log builder msg fence first:
(b=231 \/b=232) ->eval s frame_opcode_fetch=Some(ValWord(n2w b)) ->mapped s ->
active_warm_driver bs pl rows n bo arr tx log builder msg fence first s ->
evaluate(frame_dispatch_call,s)=(None,t) ->active_warm_driver bs pl rows n bo arr tx log builder msg fence first t.
Proof.
intros Choices Fetch M (ev & rec & a & st & Fr & Low & Gap & Live) Call.
exists ev,rec,a,st;refine(conj Fr(conj Low(conj Gap _))).
apply(linked_handler_frame_call s t ev rec (n2w b) bs pl rows n bo arr tx log builder msg fence first a st Fetch M Fr Low Gap Live);[|exact Call].
intros z r Run Flow;set(en:=dispatch_entry s(n2w b))in *.
pose proof(linked_frame_transfer s en ev rec bs pl rows n bo arr tx log builder msg fence first a st eq_refl Live)as Le.
destruct Choices as[E|E];subst b.
- apply(nullary_linked_dispatch en z (n2w 231)(strlit "op_swapn")(function_body guestFn_op_swapn) ev rec r bs pl rows n bo arr tx log builder msg fence first a st);try exact Run;try exact Flow;try exact M;try exact Le.
+ vm_compute;eexists;reflexivity.
+ unfold lookup_code; assert(H:FLOOKUP guest_table(strlit "op_swapn")=Some([],(function_body guestFn_op_swapn,One))) by(vm_compute;reflexivity);rewrite H;match goal with |- context[bool_decide ?P]=>assert(B:bool_decide P=true) by (apply bool_decide_spec;repeat constructor);rewrite B end;reflexivity.
+ reflexivity.
+ intros u result Body Good;set(entry:=set_locals FEMPTY(dec_clock en))in *;exact(op_swapn_linked entry u ev rec result bs pl rows n bo arr tx log builder msg fence first a st M Fr (linked_frame_transfer en entry ev rec bs pl rows n bo arr tx log builder msg fence first a st eq_refl Le) Body Good).
- apply(nullary_linked_dispatch en z (n2w 232)(strlit "op_exchange")(function_body guestFn_op_exchange) ev rec r bs pl rows n bo arr tx log builder msg fence first a st);try exact Run;try exact Flow;try exact M;try exact Le.
+ vm_compute;eexists;reflexivity.
+ unfold lookup_code; assert(H:FLOOKUP guest_table(strlit "op_exchange")=Some([],(function_body guestFn_op_exchange,One))) by(vm_compute;reflexivity);rewrite H;match goal with |- context[bool_decide ?P]=>assert(B:bool_decide P=true) by (apply bool_decide_spec;repeat constructor);rewrite B end;reflexivity.
+ reflexivity.
+ intros u result Body Good;set(entry:=set_locals FEMPTY(dec_clock en))in *;exact(op_exchange_linked entry u ev rec result bs pl rows n bo arr tx log builder msg fence first a st M Fr (linked_frame_transfer en entry ev rec bs pl rows n bo arr tx log builder msg fence first a st eq_refl Le) Body Good).
Qed.
End Qz1bb0.

Module Qz1bb1.
Import Base Classical.
Import words.
Import Qz1ae5 Qzf4c Qzf4d Qzeeb Qzf38 Qze14 Qzeec.
Import panSem.
Open Scope N_scope.
Definition residual_warm_bytes:list nat:=
[4;5;6;7;8;9;32;49;55;57;59;60;62;63;64;71;74;81;82;83;84;85;92;93;94;
160;161;162;163;164;231;232;240;241;242;243;244;245;250;253;255]%nat.

(* Check only bytes outside the explicit residual list. *)
Definition covered_warm_byte(i:nat):=
if List.existsb (Nat.eqb i) residual_warm_bytes then true
else load_jump_byte_check (N.of_nat i).
Lemma warm_byte_coverage:List.forallb covered_warm_byte (List.seq 0 256)=true.
Proof. vm_compute;reflexivity. Qed.
Theorem warm_residual_member {F}(s:state 64 F)(op:word 8):~warm_dispatch_case s op ->List.In(N.to_nat(w2n op)) residual_warm_bytes.
Proof.
intros Other.
pose proof warm_byte_coverage as Check.
apply List.forallb_forall with (x:=N.to_nat(w2n op)) in Check.
2:{ apply List.in_seq;pose proof(w2n_lt op)as Bound;change(w2n op<256)in Bound;lia. }
unfold covered_warm_byte in Check;rewrite N2Nat.id in Check.
destruct(List.existsb _ _)eqn:E.
- apply List.existsb_exists in E as(i & Inside & Equal).
apply Nat.eqb_eq in Equal;now rewrite Equal.
- exfalso;apply Other;left;now left.
Qed.
End Qz1bb1.

Module Qz1bb2.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz15 Qzd Qzf Qz1e Qz136 Qz96 Qz2d0 Qz12c Qz9f5 Qz9f4 Qz9f6 Qzd9f Qz312 Qz2c4 Qz1d0 Qz1dd Qz1e3 Qz9e8 Qz207 Qz206 Qz2df Qz6f Qzeb Qz70 Qz4f8 Qz36b Qzda1 Qz964 Qza0 Qz2c1 Qzc7 Qz1e2 Qzb.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qzd80.
Import Qzf15 Qz200 Qzef2 Qzeeb Qz136 Qz96 Qz2ef Qz482 Qz203 Qz206 Qz47f Qz8a Qzf16 Qza1 Qzfa Qzeec.
Import Parameters.
Import Qzf4d Qzf4f Qzf4b Qzf56 Qzf54 Qzf40 Qzf0e Qzd81.
Import Qzf58 Qz207 Qzd9f Qz70 Qzf64 Qzf3a Qzeeb Qzf38 Qzf63 Qzf33.
Import Qz1ae5 Qz481 Qz47d Qz33d Qz47c Qzf62 Qz2e8 Qz472.
Section Finish.
Context {F:Type}.
Variables bs pl rows n bo arr tx log:word 64.
Variable builder:Qzd77.builder_region.
Variables msg fence first:word 64.
Let live:=@active_warm_driver F bs pl rows n bo arr tx log builder msg fence first.


End Finish.
End Qz1bb2.

Module Qz1bb3.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz15 Qzd Qzf Qz1e Qz136 Qz96 Qz2d0 Qz12c Qz9f5 Qz9f4 Qz9f6 Qzd9f Qz312 Qz2c4 Qz1d0 Qz1dd Qz1e3 Qz9e8 Qz207 Qz206 Qz2df Qz6f Qzeb Qz70 Qz4f8 Qz36b Qzda1 Qz964 Qza0 Qz2c1 Qzc7 Qz1e2 Qzb.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qzd80.
Import Qzf15 Qz200 Qzef2 Qzeeb Qz136 Qz96 Qz2ef Qz482 Qz203 Qz206 Qz47f Qz8a Qzf16 Qza1 Qzfa Qzeec.
Import Parameters.
Import Qzf4d Qzf4f Qzf4b Qzf56 Qzf54 Qzf40 Qzf0e Qzd81.
Import Qzf58 Qz207 Qzd9f Qz70 Qzf64 Qzf3a Qzeeb Qzf38 Qzf63 Qzf33.
Import Qz1ae5 Qz481 Qz47d Qz33d Qz47c Qzf62 Qz2e8 Qz472.
Import extra.
Import Qz483 Qzf0d Qzf39 Qz1c4 Qzeb Qz16 Qz1bb2.


Section Finish.
Context {F:Type}.
Variables bs pl rows n bo arr tx log:word 64.
Variable builder:Qzd77.builder_region.
Variables msg fence first:word 64.
Let live:=@active_warm_driver F bs pl rows n bo arr tx log builder msg fence first.




End Finish.
End Qz1bb3.

Module Qz1bb4.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz15 Qzd Qzf Qz1e Qz136 Qz96 Qz2d0 Qz12c Qz9f5 Qz9f4 Qz9f6 Qzd9f Qz312 Qz2c4 Qz1d0 Qz1dd Qz1e3 Qz9e8 Qz207 Qz206 Qz2df Qz6f Qzeb Qz70 Qz4f8 Qz36b Qzda1 Qz964 Qza0 Qz2c1 Qzc7 Qz1e2 Qzb.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qzd80.
Import Qzf15 Qz200 Qzef2 Qzeeb Qz136 Qz96 Qz2ef Qz482 Qz203 Qz206 Qz47f Qz8a Qzf16 Qza1 Qzfa Qzeec.
Import Parameters.
Import Qzf4d Qzf4f Qzf4b Qzf56 Qzf54 Qzf40 Qzf0e Qzd81.
Import Qzf58 Qz207 Qzd9f Qz70 Qzf64 Qzf3a Qzeeb Qzf38 Qzf63 Qzf33.
Import Qz33f Qz1ae5.
Section Initialized.
Context {F:Type}.
Variable start:state 64 F.


End Initialized.
End Qz1bb4.

Module Qz1bb5.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz15 Qzd Qzf Qz1e Qz136 Qz96 Qz2d0 Qz12c Qz9f5 Qz9f4 Qz9f6 Qzd9f Qz312 Qz2c4 Qz1d0 Qz1dd Qz1e3 Qz9e8 Qz207 Qz206 Qz2df Qz6f Qzeb Qz70 Qz4f8 Qz36b Qzda1 Qz964 Qza0 Qz2c1 Qzc7 Qz1e2 Qzb.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qzd80.
Import Qzf15 Qz200 Qzef2 Qzeeb Qz136 Qz96 Qz2ef Qz482 Qz203 Qz206 Qz47f Qz8a Qzf16 Qza1 Qzfa Qzeec.
Import Parameters.
Import Qzf4d Qzf4f Qzf4b Qzf56 Qzf54 Qzf40 Qzf0e Qzd81.
Import Qzf58 Qz207 Qzd9f Qz70 Qzf64 Qzf3a Qzeeb Qzf38 Qzf63 Qzf33.
Import Qz33f Qz1ae5.
Import Qz1bb0 Qz1bb1 Qz1bb3 Qz1bb4 Qz1bb2 Qz47d Qzf62 Qz33d Qz483.
Definition remaining_warm_opcode_bytes:=List.filter(fun i=>negb(Nat.eqb i 231 || Nat.eqb i 232))residual_warm_bytes.


Section DriverRows.
Context {F:Type}.
Variable head:state 64 F.
Variables bs pl rows n bo arr tx log:word 64.
Variable builder:Qzd77.builder_region.
Variables msg fence first:word 64.
Let live:=@active_warm_driver F bs pl rows n bo arr tx log builder msg fence first.


End DriverRows.
End Qz1bb5.

Module Qz1bb6.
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
Import Qzf Qzd Qz1d0 Qz1dd Qz7f7 Qz9f3 Qz427 Qz1de Qz7b2.
Import alignment.
Import Qz16dd Qz16e0 Qz3d6 Qzbfc Qzaf Qz647 Qz424 Qz422 Qz3c6.
Import Qz16e2 Qz1df Qzcba Qz1de Qz7f7 Qz9f3.
Import Qz15 Qz1d0 Qz248 Qz459 Qz1e Qz5ef Qz45e Qz45d Qz428 Qz462 Qz45c Qz45a Qz16e4 Qz102e Qz16e5 Qz351 Qz509 Qzb Qzf Qzd Qzb0 Qz9b Qz2e9 Qzc7 Qz2ef.
Import Qz11 Qz7a6 Qz8a6 Qz2be Qzff8 Qz432 Qz633 Qz5d7 Qz5d6 Qz306 Qz26 Qz45f Qz257 Qz1dd Qz1e3 Qza1 Qz348 Qz30c.
Import Qz10d5 Qz16e6 Qz7cd Qz7ca Qzff3 Qz1a0 ProtectedGlobal Qz9b0.
Import Qzce0 Qz310 Qz2ee Qz1d6.

Import Qz16ea Qzccc Qzcca Qz4c4 Qzce1 Qz30f Qz342.
Import Qz16eb Qzcdf Qz7a5 Qzcc5 Qz96.
Import Qz16e7 Qz16ed Qz16ec Qz16ee.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Section Division.
Variable wide:bool.
Let arith_body:=if wide then function_body guestFn_u256_mulmod else function_body guestFn_u256_divmod.
Example arith_writers_checked:effect_body loop_control(fun _ _=>false)(returning_tree product_writer 12)arith_body=true.
Proof. destruct wide;vm_compute;reflexivity. Qed.
Definition arith_operands {F}(en:state 64 F) (ws:word64):=
(forall u,reached arith_body en (function_body guestFn_u256_to_digits)u ->
exists p,has_word u(strlit "p")p /\w2n p+64<=w2n ws+640) /\
(forall u,reached arith_body en Qz2ee.scan_body u ->exists buf m,
FLOOKUP(globals u)(strlit "u256_ws")=Some(ValWord ws) /\has_word u(strlit "u")buf /\has_word u(strlit "m")m /\
divisor_nonzero u(strlit "d") /\w2n m<=16).
Theorem arith_word {F}(en z:state 64 F) ws a rv:
mapped en ->w2n ws+640<=w2n a ->arith_operands en ws ->
evaluate(arith_body,en)=(Some(panSem.Return rv),z) ->memory z a=memory en a.
Proof.
intros M Bound (Pack & Dig) Run.
assert(Front:returning_cell_calls arith_body en a product_writer).
{ intros f vs pc ls rt Ok Look u t v At Body;apply orb_true_iff in Ok as[P|D].
- apply bool_decide_spec in P;subst f;lookup_merge_table_body Look (function_body guestFn_u256_to_digits).
destruct(Pack _ At)as(p & Ptr & Fit).
apply(fixed_stores_sound _ _ _ digit_offsets u t p a (Some(panSem.Return v)) Ptr);[|exact Body].
intros off K Eq;assert(S:off<=56)by(simpl in K;intuition lia).
apply(f_equal w2n)in Eq;rewrite frame_slot_offset in Eq by(pose proof(w2n_lt a);lia);lia.
- apply orb_true_iff in D as[D|Trap];[|apply bool_decide_spec in Trap;subst f;lookup_merge_table_body Look (function_body guestFn_trap_with);exact(f_equal(fun mem=>mem a)(trap_memory u t _ Body))].
apply bool_decide_spec in D;subst f;lookup_merge_table_body Look (function_body guestFn_digits_divmod).
destruct(Dig _ At)as(buf & m & W & U & L & N & Cap).
exact(packed_product_preserves_word u t ws buf m a v (path_mapped _ _ _ _ M At) W U L N Cap Bound Body). }
exact(checked_normal_effect_body _ en a (proj1 M) loop_control (fun _ _=>false)
(returning_tree product_writer 12)(returning_tree_sound _ _ en a (proj1 M) Front 12)(loop_control_cell _ en a)
ltac:(intros;discriminate) _ arith_writers_checked _ _ _ (reached_root _ _) Run Logic.I).
Qed.

Theorem arith_division_count {F}(en u:state 64 F):code en=guest_table ->
reached arith_body en Qz2ee.scan_body u ->exists buf m,has_word u(strlit "u")buf /\has_word u(strlit "m")m /\w2n m<=16.
Proof.
intros C R;destruct(digits_body_origin false)as(Mark & _ & Decls & Parents & _).
destruct(reached_incoming (digits_body_mark false)(fun _=>false)(fun f=>bool_decide(f=digits_callee false)) Decls Parents _ en u _ C
(ltac:(destruct wide;reflexivity):excludes_site(disallowed_parent(digits_body_mark false)(fun _=>false))(fun _=>true)arith_body=true) ltac:(destruct wide;reflexivity) R Mark)
as(p & st & At & _ & [Bad|(f & args & ls & rt & Name & Call & (vs & Args & Lookup & _) & ->)]);[discriminate Bad|].
apply bool_decide_spec in Name;subst f.
destruct digit_counts_checked as(All & Root);pose proof(excluded_reach _ _ All arith_body _ _ _ C ltac:(destruct wide;reflexivity) At)as Good.
assert(Count:supported_digit_count args=true).
{ destruct p;cbn[calls_here]in Call;try contradiction;destruct Call as[-> ->];
change(negb(supported_digit_count args)=false)in Good;now apply negb_false_iff in Good. }
destruct(supported_digit_arguments st args vs Count Args)as(inp & m & d & -> & Cap).
assert(Fn:FLOOKUP guest_table(strlit "digits_divmod")=Some(scan_params,(Qz2ee.scan_body,Comb[One;One;One;One])))by(vm_compute;reflexivity).
rewrite(path_code _ _ C _ _ At)in Lookup.
destruct(digit_input_lookup _ _ _ _ _ _ _ _ Fn Lookup)as(buf & U & L).
exists buf,m;exact(conj U(conj L Cap)).
Qed.
Import Qz7a5 Qzcca.
Theorem arith_from_buffers {F}(en z:state 64 F) ws a rv:
mapped en ->FLOOKUP(globals en)workspace_key=Some(ValWord ws) ->w2n ws+640<=w2n a ->
(forall u,reached arith_body en (function_body guestFn_u256_to_digits)u ->
exists p,has_word u(strlit "p")p /\w2n p+64<=w2n ws+640) ->
(forall u,reached arith_body en Qz2ee.scan_body u ->divisor_nonzero u(strlit "d")) ->
evaluate(arith_body,en)=(Some(panSem.Return rv),z) ->memory z a=memory en a.
Proof.
intros M W Room Pack Nonzero Run;apply(arith_word en z ws a rv M Room);[split;[exact Pack|]|exact Run].
intros u R;destruct(arith_division_count en u (proj1 M) R)as(buf & m & U & L & Cap).
exists buf,m;split;[|exact(conj U(conj L(conj(Nonzero u R)Cap)))].
change(FLOOKUP(globals u)workspace_key=Some(ValWord ws)).
rewrite(proj2(reached_keeps_key _ _ workspace_table_checked _ _ _ _ (proj1 M)
(ltac:(destruct wide;reflexivity):keeps_key workspace_key post_workspace_function arith_body=true) R));exact W.
Qed.

Theorem arith_divisor_nonzero {F}(start en u:state 64 F):
code start=guest_table ->reached Qz15.entry_call start arith_body en ->
reached arith_body en Qz2ee.scan_body u ->divisor_nonzero u(strlit "d").
Proof.
intros C Root R;pose proof(path_code _ _ C _ _ Root)as Ce;destruct(digits_body_origin false)as(Mark & _ & Decls & Parents & _).
destruct(reached_incoming (digits_body_mark false)(fun _=>false)(fun f=>bool_decide(f=digits_callee false)) Decls Parents _ en u _ Ce
(ltac:(destruct wide;reflexivity):excludes_site(disallowed_parent(digits_body_mark false)(fun _=>false))(fun _=>true)arith_body=true) ltac:(destruct wide;reflexivity) R Mark)
as(p & st & At & _ & [Bad|(f & args & ls & rt & Name & Call & Entry & ->)]);[discriminate Bad|].
apply bool_decide_spec in Name;subst f;pose proof(reached_trans _ _ _ _ _ _ Root At)as Full.
destruct scalar_divisor_catalogue as(All & Safe & Four & Wide);pose proof(excluded_reach _ _ All arith_body _ _ _ Ce ltac:(destruct wide;reflexivity) At)as Good.
assert(Sel:scalar_divisor_site p=true).
{ destruct p;cbn[calls_here]in Call;try contradiction;destruct Call as[-> _];
lazymatch type of Good with forbidden_scalar_divisor ?q=false=>change(negb(scalar_divisor_site q)=false)in Good end;now apply negb_false_iff in Good. }
apply orb_true_iff in Sel as[Pk|P].
- pose proof(reached_selected _ _ _ _ _ C Full Pk)as I;rewrite(proj2(proj2(proj2 validation_digit_sites)))in I;destruct I as[<-|[]].
change(strlit "digits_divmod"=digits_callee false /\ packed_args=args)in Call;destruct Call as[_ <-].
exact(division_passes_divisor st(strlit "b")8 _ _ _ (path_code _ _ C _ _ Full) Entry(reached_denominator_nonzero _ _ C Full)).
- apply orb_true_iff in P as[P|P];pose proof(reached_selected _ _ _ _ _ C Full P)as I;[rewrite Four in I|rewrite Wide in I];destruct I as[<-|[]];
destruct Call as[_ <-];[exact(division_passes_divisor st(strlit "m")4 _ _ _ (path_code _ _ C _ _ Full) Entry(reached_product_modulus true _ _ C Full))|
exact(division_passes_divisor st(strlit "m")16 _ _ _ (path_code _ _ C _ _ Full) Entry(reached_product_modulus false _ _ C Full))].
Qed.

Theorem reached_arithmetic_word {F}(start en z:state 64 F) ws a rv:
mapped start ->reached Qz15.entry_call start arith_body en ->
FLOOKUP(globals en)workspace_key=Some(ValWord ws) ->w2n ws+640<=w2n a ->
evaluate(arith_body,en)=(Some(panSem.Return rv),z) ->memory z a=memory en a.
Proof.
intros M Root W Room Run;pose proof(path_mapped _ _ _ _ M Root)as Me;pose proof(proj1 Me)as Ce.
apply(arith_from_buffers en z ws a rv Me W Room);[|intros u R;exact(arith_divisor_nonzero start en u (proj1 M) Root R)|exact Run].
intros u R;destruct(digits_body_origin true)as(Mark & _ & Decls & Parents & _).
destruct(reached_incoming (digits_body_mark true)(fun _=>false)(fun f=>bool_decide(f=digits_callee true)) Decls Parents _ en u _ Ce
(ltac:(destruct wide;reflexivity):excludes_site(disallowed_parent(digits_body_mark true)(fun _=>false))(fun _=>true)arith_body=true) ltac:(destruct wide;reflexivity) R Mark)
as(p & st & At & _ & [Bad|(f & args & ls & rt & Name & Call & Entry & ->)]);[discriminate Bad|].
apply bool_decide_spec in Name;subst f;pose proof(reached_trans _ _ _ _ _ _ Root At)as Full.
destruct scalar_pack_catalogue as(All & Safe & Pack);pose proof(excluded_reach _ _ All arith_body _ _ _ Ce ltac:(destruct wide;reflexivity) At)as Good.
assert(Sel:all_pack_sites p=true).
{ destruct p;cbn[calls_here]in Call;try contradiction;destruct Call as[-> _];
lazymatch type of Good with forbidden_scalar_pack ?q=false=>change(negb(all_pack_sites q)=false)in Good end;now apply negb_false_iff in Good. }
assert(Fit:w2n ws+640<dimword 64)by(pose proof(w2n_lt a);lia).
assert(Wst:FLOOKUP(globals st)workspace_key=Some(ValWord ws))by
(rewrite(proj2(reached_keeps_key _ _ workspace_table_checked _ _ _ _ Ce (ltac:(destruct wide;reflexivity):keeps_key workspace_key post_workspace_function arith_body=true) At));exact W).
apply orb_true_iff in Sel as[Pk|P].
- pose proof(reached_selected _ _ _ _ _ (proj1 M) Full Pk)as I;rewrite(proj1(proj2(proj2 validation_digit_sites)))in I;destruct I as[<-|[<-|[]]];
[exact(known_pack_range false start st args ls rt ws (proj1 M) Full Wst Call Entry Fit)|exact(known_pack_range true start st args ls rt ws (proj1 M) Full Wst Call Entry Fit)].
- apply existsb_exists in P as(k & _ & P);pose proof(reached_selected _ _ _ _ _ (proj1 M) Full P)as I.
rewrite(Pack k)in I;destruct I as[<-|[]];exact(product_pack_range k start st args ls rt ws (proj1 M) Full Wst Call Entry Fit).
Qed.

End Division.
End Qz1bb6.

Module Qz1bb7.
Import Qze11 Qzea5 Qzd80.
Import Qza14.
Import Qza2a.
Import Qz7ca Qzb48 Qz96 Qzb49 Qzb33.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzf Qzd Qz1d0 Qz1dd Qz1d1 Qz7b4 Qz257 Qz5d5 Qz7b5 Qz7b3 Qz7d2 Qz7ce Qz7b0 Qz348 Qz34b Qzb Qz432 Qz5d4 Qz5d6 ProtectedGlobal Qz84f Qz7b1 Qz248.
Open Scope N_scope.

Import Parameters.
Import Qz9af Qz9b0 Qz9b1 Qz34e Qz7ad Qz9c8 Qzc7 Qz1e2 Qz11 Qza1 Qzc4 Qz1e.
Import Qz1e3 Qz50f Qz342 Qz9c9 Qz9d4 Qz9dd Qz4b6 Qz4b5 Qz509 Qz351 Qz15 Qz1db Qz1a0 Qz9b Qz30f Qz306.
Import SourceSemantics.
Import Qz2ef Qz26 Qz462 Qz9e1 Qz84d Qz847 Qz849 Qz848 Qz1bd Qz7f3 Qz96 Qz459 Qz15 Qz988.
Import Qz9ca Qz9d8 Qz81f.
Local Opaque guestAst guest_table.
Import Qz9d9.
Import lemmas.
Import Qz45f Qz12c Qzb Qzb0 Qzc4 Qz96 Qz9fb Qz9fa.
Import Qza02 Qz9f9 Qz342 Qz9b0 Qz9f7 Qz34e Qz637 Qza15 Qz3b0 Qz9bd Qz459 Qz2ef Qz1e2 Qz1d4 Qza1.
Import Qza1e Qza1f Qza20 Qza17.
Import Qzb2d Qzb2e.
Import Qzb4a Qzb2f.
Import Qzb4b Qzb4c Qzb66 Qzba8 Qzbe5 Qzb67 Qzba5 Qzba4 Qz6a7 Qza29 Qz45e.
Import Qzbe6 Qzbe9.
Import Qz30c Qzc82 Qzc8b Qzc8c.
Import Qzc8d Qzcb7 Qzcb8 Qzcad Qz2c1.
Import Qzcb9 Qzcbf Qzcbd Qzcc0 Qz7a5 Qzc7.
Import Qzce3 Qzce4 Qzcaf Qzc9b Qzc98 Qz24e Qz2e3 Qz50a Qz50f Qzc81 Qzaf Qz257.
Import Qzce5 Qz208 Qza16.
Import Qzce8 Qzce7 Qz2be Qzceb Qzcf0.
Import Qzcf1 Qzd39 Qzd3a Qzd3b Qzd3c Qzd3d.
Import Qzd5f Qzd5d Qzd5b Qzd60.
Import Qzd71 Qzd72 Qzcf9 Qzcfb Qzcfa Qza0.
Import Qza01 Qzc44.
Import Qzd73 Qzc45 Qza12 Qzd02 Qzcef Qzd74 Qzd69 Qzd6c.
Import Qzc42 Qz89e Qzd75 Qz5bd.
Import Qza0c Qz80c Qza11 Qz80b Qz819.
Import alignment.
Import Qzd79 Qzd78 Qzd7a Qz9a8.
Import Qzd7b Qzd7f Qzd8a Qz84b.
Import Qzd97.
Import Qzdfb Qz465 Qz30f Qz30a Qz309 Qz1ee Qzc8c Qzd22 Qzd2e Qz9f8 Qz9cc Qzd2d.
Import alignment.
Import Qzdfc.
Import Qze79 Qze0f Qzd0f.
Import Qzd8c.
Import Qzea7 Qze11 Qzd22 Qzd2e Qzeb8 Qz876 Qz79a.
Import Qzebd Qzf14 Qz136 Qz769 Qzf2c Qzf2b Qzf2d Qzf2e.
Import Qze13 Qze0e Qzd5 Qzd81 Qz819 Qzf2f Qzf11 Qze32 Qze6a Qzf1f.
Import Qz192c.
Lemma below_block_child_rows {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first child hp a b:
runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->
child_access_rows s hp child a b ->child_message_links s child msg ->frame_record child ->
memaddrs t=memaddrs s ->be t=be s ->(forall addr,w2n bs<=w2n addr ->memory t addr=memory s addr) ->
child_access_rows t hp child a b /\child_message_links t child msg.
Proof.
intros G R L Fr Dom Byte Around;pose proof R as(Pa & Pb & Wa & Wb & Ra & Rb & Apart & Ca & Cb).
destruct(runtime_warm_regions s bs pl rows n bo arr tx log builder msg fence first child hp a b G R (proj1 L)(proj2 L))as(A & B).
set(owns:=message_table_regions bs pl rows n bo arr tx log builder fence first).
pose proof(message_prefix_region bs pl rows n bo arr tx log builder fence first)as O.
assert(P:forall r,truncate_row s hp r ->apart_from owns r ->truncate_row t hp r).
{ intros r Row Sep;apply(truncate_row_segments s t hp r Row Dom Byte);intros base len addr Seg (Start & End);apply Around;specialize(Sep _ _ base len O Seg);pose proof(table_segment_above_prefix s hp r bs base len (proj1 Row) Seg Sep);lia. }
pose proof G as(h & _ & _ & _ & _ & _ & Limit & BsF & TxF & Mf & Top & First & _).

assert(KeepC:forall off,off<=176 ->load_table(memory t)child off=load_table(memory s)child off).
{ intros off Small;unfold load_table;f_equal;apply Around;destruct Fr as(Floor & End & _);change(w2n h<=scratchStart)in Limit;change(w2n child+280<=2965299200)in End;rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia. }
assert(KeepM:forall off,off+8<=176 ->load_table(memory t)msg off=load_table(memory s)msg off).
{ intros off Small;unfold load_table;f_equal;apply Around;rewrite frame_slot_offset by(pose proof(w2n_lt h);lia);lia. }
split;[unfold child_access_rows;rewrite !KeepC by lia;exact(conj Pa(conj Pb(conj Wa(conj Wb(conj(P a Ra A)(conj(P b Rb B)(conj Apart(conj Ca Cb))))))))|].
unfold child_message_links in *;rewrite !KeepC,!KeepM by lia;exact L.
Qed.
Import Qzf33 Qzf38 Qzef0 Qzf0e Qzd9f Qz2d0 Qzf0d Qz1ae5.
Theorem linked_below_block_frame {F}(s t:state 64 F)ev rec bs pl rows n bo arr tx log builder msg fence first a b:
frame_record ev ->globals t=globals s ->memaddrs t=memaddrs s ->be t=be s ->
(forall addr,w2n bs<=w2n addr ->memory t addr=memory s addr) ->linked_frame_state s ev rec bs pl rows n bo arr tx log builder msg fence first a b ->
linked_frame_state t ev rec bs pl rows n bo arr tx log builder msg fence first a b.
Proof.
intros Fr Gl Dom Byte W ((Ev & Cur & Empty & St) & G & (hp & Rows) & Links).
pose proof(below_block_child_rows s t _ _ _ _ _ _ _ _ _ _ _ _ ev hp a b G Rows Links Fr Dom Byte W)as(Rt & Lt).
pose proof(runtime_below_block_frame s t _ _ _ _ _ _ _ _ _ _ _ _ G Gl Dom Byte W)as Gt.
split;[|exact(conj Gt(conj(ex_intro _ hp Rt)Lt))].
assert(Keep:forall off,off<=232 ->gas_cell t ev off=gas_cell s ev off).
{ intros off Small;unfold gas_cell;apply W.
destruct G as(h & _ & _ & _ & _ & _ & Limit & BsF & TxF & Mf & Top & First & _);destruct Fr as(Floor & End & _).
change(w2n h<=scratchStart)in Limit;change(w2n ev+280<=2965299200)in End;rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia. }
unfold startup_stack,active_child,empty_word,placed_stack in *;rewrite Gl;rewrite !Keep by lia;auto.
Qed.
End Qz1bb7.

Module Qz1bb8.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzd Qzf Qzb Qz2da Qz258 Qz256 Qzfa Qz9f4 Qzd9e Qz3c6 Qz1037 Qz136 Qz96 Qz12c Qzd9f Qzda2 Qz275 Qz2c4 Qz200 Qz206 Qz1d0 Qza0.
Open Scope N_scope.
Import Parameters.
Import Qzd80 Qzd8c Qzdfe Qz1e ProtectedGlobal Qz1a0 Qz1e3.
Import Qze74 Qz361.
Import Qzee8 Qz4d0 Qz4c7 Qz12c Qz96.
Import Qzee9 Qzeeb Qze14 Qz489 Qz30f Qze0d Qze13 Qz1dd.
Import Qzeec Qz2e8 Qz2d0 Qz200 Qzee7 Qzeb Qz6f Qz487.
Import Qzef3 Qzef0.
Import Qzfe0 Qz4d4 Qz4d6 Qzef4 Qze04 Qz2da Qz258 Qzef2 Qzeed Qzf36 Qz788 Qzfec RunInvCont Qzfe5 Qzfc1 Qzfaa Qzfb3.
Import SiteEm Qzfed Qzfea Qz469 Qz468 Qz46c Qzefe Qz248 Qz957 Qzfef PlacedSites Qzf0a HandlerFam3 Qzf09 Qzff0 Qzfe1 CoreSites2 Qzfb5 Qzfdc Qzef6 Qzefa Qzef9 Qz1ff Qzfe2 Qzfe3 Qz959 Qz483 Qz9b Qzaf Qzb0 Qz2e9 Qz509 Qzfcf Qzfce Qz15e Qzfbd Qzc4 Qz1e6 Qz1e8 Qz160 Qz505 Qzfd6 Qzfd7 Qzfc9 Qzfd5 Qz1e2 Qza1 Qzfb1 Qz135 Qz133 Qzfb0 Qzfbb Qz190 Qz36b Qz956 Qzb4 Qz102a Qz1032 Qz1033 Qz1034 Qz1036 Qz426 Qz424 Qz422 Qz11 Qz3c6 Qzfd8 Qz1031 Qz1e4 Qzd5 Qz1027 Qz1028 Qzfee Qzfe8 CoreSites3 Qz99 Qz2c1 Qz1026 Qz8ee Qz1252 Qz1253 Qz1254 Qz953 Qz958 Qz1255 Qz1256 Qz1257 Qz1037 Qz257 Qz1258 Qz1259 Qz125a Qz1038 Qz125b Qz1029 Qz125c Qz256 Qz255 Qz13bb Qzcd2 Qz2ee Qzcd1 Qzcca Qz2ef.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import Qz13bc Qzc7 Qz2c1 Qzcc5 Qz2ee Qz4c4 Qzccf Qzcd0 Qz163 Qz1e Qz99 Qzcd1 Qzcd2.
Import extra.
Import Qz13bd Qzcd3 Qzdea Qzcca Qzcc6 Qz11 Qz1e3 Qz1d1 Qzccb Qzccc Qz15 Qz13be.
Local Opaque guest_table guestAst evaluate dispatcher.
Import Qz1bb6 Qz1bb7 Qzf38 Qz258 Qz192f Qz98d Qz4a1 Qz7a5 Qz483.
Definition arithmetic_kernel(wide:bool):=if wide then function_body guestFn_u256_mulmod else function_body guestFn_u256_divmod.
Theorem reached_arithmetic_linked {F} wide(start s t:state 64 F) ev rec ws r bs pl rows n bo arr tx log builder msg fence first a b:
mapped start ->reached Qz15.entry_call start(arithmetic_kernel wide)s ->frame_record ev ->
FLOOKUP(globals s)workspace_key=Some(ValWord ws) ->w2n ws+640<=w2n bs ->
linked_frame_state s ev rec bs pl rows n bo arr tx log builder msg fence first a b ->
evaluate(arithmetic_kernel wide,s)=(r,t) ->finish_or_error r ->
linked_frame_state t ev rec bs pl rows n bo arr tx log builder msg fence first a b.
Proof.
intros M At Fr Ws Fit L Run Flow;pose proof(path_code _ _ (proj1 M) _ _ At)as C.
assert(Gl:globals t=globals s).
{ apply fmap_eq_flookup;intro key.
exact(full_globals_sound key _ (preserves_key_sound key 8)(arithmetic_kernel wide) ltac:(destruct wide;vm_compute;reflexivity) s t r C Run). }
pose proof(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
apply(linked_below_block_frame s t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Fr Gl Dom Byte);[|exact L].
intros addr Above;destruct r as[[| | | |rv|tag ex|evt]|];try contradiction.
- exact(reached_arithmetic_word wide start s t ws addr rv M At Ws ltac:(lia) Run).
- change(tag=strlit "EvmErr")in Flow;subst tag.
exfalso;exact(primitive_evm_error_free_sound _ (primitive_evm_safe_callee_sound 14)(arithmetic_kernel wide) ltac:(destruct wide;vm_compute;reflexivity) s t _ C Run).
Qed.
End Qz1bb8.

Module Qz1bb9.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzd Qzf Qzb Qz2da Qz258 Qz256 Qzfa Qz9f4 Qzd9e Qz3c6 Qz136 Qz96 Qz12c Qzd9f Qzda2 Qz275 Qz2c4 Qz200 Qz206 Qz1d0 Qza0.
Open Scope N_scope.
Import Parameters.
Import Qze04 Qzd80 Qzd8c Qzdfe Qz1e Qz257 ProtectedGlobal Qz255 Qz1a0 Qz9b Qz1e3.
Import Qze74 Qz361.
Import Qzc4 Qz1e8 Qz4d6 Qzee8 Qz4d0 Qz4c7 Qz12c Qz96.
Import Qzee9 Qzeeb Qze14 Qz1e2 Qz489 Qz30f Qze0d Qze13 Qz483 Qz2ef Qz160 Qz133 Qz1dd.
Import Qzeec Qzeed Qz2e8 Qz2d0 Qz200 Qzee7 Qzeb Qz6f Qz487 Qza1.
Import Qzef3 Qzef4 Qzef0 Qzef2.
Local Opaque guest_table guestAst evaluate dispatcher.
Import Qzf15 Qz506.
Import Qzf33 Qzf34 Qzf37 Qzf0e.
Import Qzf38 Qz1bb8 Qz7a5 Qz486 Qz1930 Qz1ae5 Qzf3a.
Definition division_boundary(f:mlstring):=stack_effect f || bool_decide(f=strlit "u256_divmod") || bool_decide(f=strlit "u256_mulmod").
Definition division_dispatch_check op:=opcode_effect_check division_boundary 5 op.
Section ArithmeticDispatch.
Context {F:Type}.
Variables start s:state 64 F.
Variables ev rec bs pl rows n bo arr tx log:word 64.
Variable builder:Qzd77.builder_region.
Variables msg fence first:word 64.
Variables a b:Qza12.table_instance.
Let P:=fun x:state 64 F=>linked_frame_state x ev rec bs pl rows n bo arr tx log builder msg fence first a b.
Hypothesis M:mapped start.
Hypothesis Root:reached Qz15.entry_call start frame_dispatch_call s.
Hypothesis Fr:frame_record ev.
Variable ws:word 64.
Hypothesis Ws:FLOOKUP(globals s)workspace_key=Some(ValWord ws).
Hypothesis Fit:w2n ws+640<=w2n bs.
Lemma arithmetic_stack_writer site f args:stack_effect f=true ->calls_here site f args ->
preserves_invocation frame_dispatch_call s P site f args.
Proof.
intros Check Here;pose proof(path_mapped _ _ _ _ M Root)as Ms.
intros x p ls rt o z Visit ((Ex & Cur & Empty & St) & Gx) Enter Body Good;pose proof(path_mapped _ _ _ _ Ms Visit)as Mx.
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
+ exact(slot_helper_linked_memory x z f args p ls rt ev o bs pl rows n bo arr tx log builder msg fence first a b Slot Mx Ex Fr Gx Enter Body).
+ apply bool_decide_spec in Pop;subst f.
assert(D:FLOOKUP guest_table(strlit "stack_pop")=Some([],(function_body guestFn_stack_pop,Comb[One;One;One;One])))by(vm_compute;reflexivity).
pose proof Enter as(vv & _ & Look & _);pose proof(mapped_body _ _ _ _ _ _ _ _ _ (proj1 Mx) D Look)as ->.
exact(pop_linked_memory (set_locals ls(dec_clock x)) z ev o bs pl rows n bo arr tx log builder msg fence first a b Mx Ex Fr (linked_driver_same_data x (set_locals ls(dec_clock x)) _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ eq_refl eq_refl eq_refl Gx) Body Good).
+ apply bool_decide_spec in Push;subst f;destruct(stack_push_entry_width x args p ls rt (proj1 Mx) Enter)as(-> & Width).
exact(push_linked_memory (set_locals ls(dec_clock x)) z ev o bs pl rows n bo arr tx log builder msg fence first a b Mx Fr Ex St Width (linked_driver_same_data x (set_locals ls(dec_clock x)) _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ eq_refl eq_refl eq_refl Gx) Body Good).
Qed.
Lemma arithmetic_writer site f args:division_boundary f=true ->calls_here site f args ->
preserves_invocation frame_dispatch_call s P site f args.
Proof.
intros B Here;unfold division_boundary in B;repeat rewrite orb_true_iff in B.
destruct B as[[Stack|Div]|Mul];[exact(arithmetic_stack_writer _ _ _ Stack Here)|apply bool_decide_spec in Div;subst f|apply bool_decide_spec in Mul;subst f];
intros x p ls rt o z Visit L Enter Run Good;
pose proof(path_code _ _ (proj1 M) _ _ (reached_trans _ _ _ _ _ _ Root Visit))as C;
pose proof Enter as(vs & _ & Look & _).
- assert(Fn:FLOOKUP guest_table(strlit "u256_divmod")=Some([(strlit "a",Comb[One;One;One;One]);(strlit "b",Comb[One;One;One;One])],(arithmetic_kernel false,Comb[One;One;One;One;One;One;One;One])))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ C Fn Look)as ->.
assert(Entry:reached frame_dispatch_call s (arithmetic_kernel false)(set_locals ls(dec_clock x)))by(eapply reached_child;[exact Visit|destruct site;cbn[calls_here]in Here;try contradiction;destruct Here as[-> ->];eapply called_run || eapply bound_run;exact Enter]).
apply(reached_arithmetic_linked false start _ z ev rec ws o bs pl rows n bo arr tx log builder msg fence first a b M (reached_trans _ _ _ _ _ _ Root Entry) Fr);[|exact Fit|exact(linked_frame_transfer x (set_locals ls(dec_clock x)) ev rec _ _ _ _ _ _ _ _ _ _ _ _ a b eq_refl L)|exact Run|exact Good].
rewrite(proj2(reached_keeps_key _ _ workspace_table_checked _ _ _ _ (path_code _ _ (proj1 M) _ _ Root) (eq_refl:keeps_key workspace_key post_workspace_function frame_dispatch_call=true) Entry));exact Ws.
- assert(Fn:FLOOKUP guest_table(strlit "u256_mulmod")=Some([(strlit "a",Comb[One;One;One;One]);(strlit "b",Comb[One;One;One;One]);(strlit "m",Comb[One;One;One;One])],(arithmetic_kernel true,Comb[One;One;One;One])))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ C Fn Look)as ->.
assert(Entry:reached frame_dispatch_call s (arithmetic_kernel true)(set_locals ls(dec_clock x)))by(eapply reached_child;[exact Visit|destruct site;cbn[calls_here]in Here;try contradiction;destruct Here as[-> ->];eapply called_run || eapply bound_run;exact Enter]).
apply(reached_arithmetic_linked true start _ z ev rec ws o bs pl rows n bo arr tx log builder msg fence first a b M (reached_trans _ _ _ _ _ _ Root Entry) Fr);[|exact Fit|exact(linked_frame_transfer x (set_locals ls(dec_clock x)) ev rec _ _ _ _ _ _ _ _ _ _ _ _ a b eq_refl L)|exact Run|exact Good].
rewrite(proj2(reached_keeps_key _ _ workspace_table_checked _ _ _ _ (path_code _ _ (proj1 M) _ _ Root) (eq_refl:keeps_key workspace_key post_workspace_function frame_dispatch_call=true) Entry));exact Ws.
Qed.
Theorem arithmetic_dispatch_frame (t:state 64 F) op:
division_dispatch_check op=true ->eval s frame_opcode_fetch=Some(ValWord op) ->
scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->P s ->evaluate(frame_dispatch_call,s)=(None,t) ->P t.
Proof.
intros Check Fetch Low Gap Live Run;pose proof(path_mapped _ _ _ _ M Root)as Ms.
apply(linked_handler_frame_call s t ev rec op bs pl rows n bo arr tx log builder msg fence first a b Fetch Ms Fr Low Gap Live);[|exact Run].
intros z r Body Good.
unfold division_dispatch_check,opcode_effect_check in Check;destruct(dispatch_route op dispatcher)as[[cost[leaf|]]|]eqn:Path;try discriminate Check.
set(en:=dispatch_entry s op)in *;assert(O:has_word en(strlit "op")op)by reflexivity.
pose proof(reached_dispatch_entry frame_dispatch_call s s t op (proj1 Ms)(reached_root _ _) Fetch Run)as Dispatch.
pose proof(reached_dispatch_route _ _ _ _ _ _ _ Path O Dispatch)as At.
destruct(dispatch_route_sound _ _ _ Path en O)as(_ & Eq & _);rewrite Eq in Body.
assert(Transport:forall x y,memory_globals y=memory_globals x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y)
by(exact(fun x y=>linked_frame_same_data x y ev rec bs pl rows n bo arr tx log builder msg fence first a b)).
refine(checked_effects_sound frame_dispatch_call s P Transport _ (checked_function_invocation _ _ P Transport division_boundary arithmetic_writer Ms 5) Ms leaf Check en r z At _ Body _).
- exact(linked_frame_transfer s en ev rec bs pl rows n bo arr tx log builder msg fence first a b eq_refl Live).
- destruct r as[[| | | |v|tag ex|evt]|];exact Good || contradiction.
Qed.
End ArithmeticDispatch.
Example arithmetic_dispatch_bytes:List.forallb(fun i=>division_dispatch_check(n2w i))[4;5;6;7;9]=true.
Proof. vm_compute;reflexivity. Qed.
End Qz1bb9.

Module Qz1bba.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz15 Qzd Qzf Qz1e Qz136 Qz96 Qz2d0 Qz12c Qz9f5 Qz9f4 Qz9f6 Qzd9f Qz312 Qz2c4 Qz1d0 Qz1dd Qz1e3 Qz9e8 Qz207 Qz206 Qz2df Qz6f Qzeb Qz70 Qz4f8 Qz36b Qzda1 Qz964 Qza0 Qz2c1 Qzc7 Qz1e2 Qzb.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Qzd80.
Import Qzf15 Qz200 Qzef2 Qzeeb Qz136 Qz96 Qz2ef Qz482 Qz203 Qz206 Qz47f Qz8a Qzf16 Qza1 Qzfa Qzeec.
Import Parameters.
Import Qzf4d Qzf4f Qzf4b Qzf56 Qzf54 Qzf40 Qzf0e Qzd81.
Import Qzf58 Qz207 Qzd9f Qz70 Qzf64 Qzf3a Qzeeb Qzf38 Qzf63 Qzf33.
Import Qz33f Qz1ae5.
Import Qz1bb0 Qz1bb1 Qz1bb3 Qz1bb4 Qz1bb2 Qz47d Qzf62 Qz33d Qz483.
Import Qz1bb5.
Import SourceSemantics.
Import Qz1bb9 Qz1719 Qzcbd Qz45f Qz26 Qz7a5.
Definition arithmetic_warm_bytes:list N:=[4;5;6;7;9].
Definition after_arithmetic_bytes:=List.filter(fun i=>negb(existsb(N.eqb(N.of_nat i))arithmetic_warm_bytes))remaining_warm_opcode_bytes.




Theorem initialized_arithmetic_warm input ctxt s0 k s t op bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz15.entry_call start frame_dispatch_call s ->List.In(w2n op)arithmetic_warm_bytes ->
eval s frame_opcode_fetch=Some(ValWord(w2w (op:word 8))) ->active_warm_driver bs pl rows n bo arr tx log builder msg fence first s ->
evaluate(frame_dispatch_call,s)=(None,t) ->active_warm_driver bs pl rows n bo arr tx log builder msg fence first t.
Proof.
intros D start Site In Fetch (ev & rec & a & b & Fr & Lo & Gap & L) Call.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions (set_structs ctxt(sourceInitialState input)) guestAst s0 D)|exact(Qz26.declaration_domain guestAst (set_structs ctxt(sourceInitialState input)) s0 D)]).
destruct(initialized_dispatch_after_digits input ctxt s0 k s D Site)as(block & ws & B & W & Fit).
pose proof(proj1(proj2 L))as(hp & old & fresh & warm & _ & _ & _ & _ & _ & _ & _ & _ & Bs & _).
rewrite Bs in B;injection B as <-.
pose proof(proj1(forallb_forall _ _)arithmetic_dispatch_bytes _ In)as Check.
exists ev,rec,a,b;refine(conj Fr(conj Lo(conj Gap _))).
exact(arithmetic_dispatch_frame start s ev rec bs pl rows n bo arr tx log builder msg fence first a b M Site Fr ws W Fit t _ Check Fetch Lo Gap L Call).
Qed.
End Qz1bba.

Module Qz1bbb.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzd Qzf Qzb Qz2da Qz258 Qz256 Qzfa Qz9f4 Qzd9e Qz3c6 Qz136 Qz96 Qz12c Qzd9f Qzda2 Qz275 Qz2c4 Qz200 Qz206 Qz1d0 Qza0.
Open Scope N_scope.
Import Parameters.
Import Qze04 Qzd80 Qzd8c Qzdfe Qz1e Qz257 ProtectedGlobal Qz255 Qz1a0 Qz9b Qz1e3.
Import Qz505 Qza1 Qza2 Qz785 Qz489 Qz488 Qz487 Qz483 Qze0d Qze13 Qz30f Qz2ef Qz1dd.
Import Qz1248 Qz1029.
Section effect_proof.
Context {F:Type}(root:prog 64)(start:state 64 F)(P:state 64 F->Prop).
Variable transfer:forall x y,memory_globals y=memory_globals x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y.
Variable allow:funname->bool.
Hypothesis calls:forall site f args,allow f=true ->calls_here site f args ->preserves_lexical_invocation root start P site f args.
Hypothesis mapped_start:mapped start.
Theorem checked_lexical_exit:invariant_check neutral_statement allow root=true ->
forall r t,P start ->evaluate(root,start)=(r,t) ->launch_flow r ->P t.
Proof using Type*.
intro Check;set(Lift:=fun x:state 64 F=>exists u,P u /\memaddrs u=memaddrs start /\be u=be start /\memory_globals x=memory_globals u).
assert(Same:forall x y:state 64 F,memory_globals y=memory_globals x ->Lift x ->Lift y).
{ intros x y E (u & Pu & Du & Bu & Eq);exists u;split;[exact Pu|split;[exact Du|split;[exact Bu|exact(eq_trans E Eq)]]]. }
assert(Get:forall x:state 64 F,memaddrs x=memaddrs start ->be x=be start ->Lift x ->P x).
{ intros x D B (u & Pu & Du & Bu & Eq);eapply transfer;[exact Eq|exact(eq_trans D (eq_sym Du))|exact(eq_trans B (eq_sym Bu))|exact Pu]. }
assert(Run:forall q x r t,reached root start q x ->evaluate(q,x)=(r,t) ->memaddrs t=memaddrs start /\be t=be start).
{ intros q x r t At E;pose proof(path_mapped root start q x mapped_start At)as M;pose proof(mapped_preserved q x t r E M)as Mt;split;[rewrite(proj2 Mt),(proj2 mapped_start);reflexivity|].
rewrite(proj1(proj2(proj2(evaluate_invariants _ _ _ _ E))));exact(reached_byte_order _ _ _ _ At). }
assert(Calls:forall site f args,allow f=true ->calls_here site f args ->preserves_lexical_invocation root start Lift site f args).
{ intros site f args Write Here x b ls rt r t At L Enter E Flow.
pose proof(lreach_reached _ _ _ _ At)as Reach.
pose proof(path_mapped _ _ _ _ mapped_start Reach)as Mx.
assert(Px:P x)by(apply Get;[rewrite(proj2 Mx),(proj2 mapped_start);reflexivity|exact(reached_byte_order _ _ _ _ Reach)|exact L]).
pose proof(calls site f args Write Here x b ls rt r t At Px Enter E Flow)as Pt.
exists t;split;[exact Pt|]. pose proof(mapped_preserved _ _ _ _ E (Mx:mapped(set_locals ls(dec_clock x))))as Mt.
split;[rewrite(proj2 Mt),(proj2 mapped_start);reflexivity|split;[rewrite(proj1(proj2(proj2(evaluate_invariants _ _ _ _ E))));exact(reached_byte_order _ _ _ _ Reach)|reflexivity]]. }
intros r t Init E Flow.
destruct(Run root start r t (reached_root _ _) E)as(D & B);apply(Get t D B).
eapply(ProofBatch0063.Qz1248.lexical_check_sound root start Lift Same (proj1 mapped_start) allow Calls root Check start r t).
- constructor.
- exists start;auto.
- exact E.
- exact Flow.
Qed.
End effect_proof.
End Qz1bbb.

Module Qz1bbc.
Import Qze11 Qzea5 Qzd80.
Import Qza14.
Import Qza2a.
Import Qz7ca Qzb48 Qz96 Qzb49 Qzb33.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzf Qzd Qz1d0 Qz1dd Qz1d1 Qz7b4 Qz257 Qz5d5 Qz7b5 Qz7b3 Qz7d2 Qz7ce Qz7b0 Qz348 Qz34b Qzb Qz432 Qz5d4 Qz5d6 ProtectedGlobal Qz84f Qz7b1 Qz248.
Open Scope N_scope.

Import Parameters.
Import Qz9af Qz9b0 Qz9b1 Qz34e Qz7ad Qz9c8 Qzc7 Qz1e2 Qz11 Qza1 Qzc4 Qz1e.
Import Qz1e3 Qz50f Qz342 Qz9c9 Qz9d4 Qz9dd Qz4b6 Qz4b5 Qz509 Qz351 Qz15 Qz1db Qz1a0 Qz9b Qz30f Qz306.
Import SourceSemantics.
Import Qz2ef Qz26 Qz462 Qz9e1 Qz84d Qz847 Qz849 Qz848 Qz1bd Qz7f3 Qz96 Qz459 Qz15 Qz988.
Import Qz9ca Qz9d8 Qz81f.
Local Opaque guestAst guest_table.
Import Qz9d9.
Import lemmas.
Import Qz45f Qz12c Qzb Qzb0 Qzc4 Qz96 Qz9fb Qz9fa.
Import Qza02 Qz9f9 Qz342 Qz9b0 Qz9f7 Qz34e Qz637 Qza15 Qz3b0 Qz9bd Qz459 Qz2ef Qz1e2 Qz1d4 Qza1.
Import Qza1e Qza1f Qza20 Qza17.
Import Qzb2d Qzb2e.
Import Qzb4a Qzb2f.
Import Qzb4b Qzb4c Qzb66 Qzba8 Qzbe5 Qzb67 Qzba5 Qzba4 Qz6a7 Qza29 Qz45e.
Import Qzbe6 Qzbe9.
Import Qz30c Qzc82 Qzc8b Qzc8c.
Import Qzc8d Qzcb7 Qzcb8 Qzcad Qz2c1.
Import Qzcb9 Qzcbf Qzcbd Qzcc0 Qz7a5 Qzc7.
Import Qzce3 Qzce4 Qzcaf Qzc9b Qzc98 Qz24e Qz2e3 Qz50a Qz50f Qzc81 Qzaf Qz257.
Import Qzce5 Qz208 Qza16.
Import Qzce8 Qzce7 Qz2be Qzceb Qzcf0.
Import Qzcf1 Qzd39 Qzd3a Qzd3b Qzd3c Qzd3d.
Import Qzd5f Qzd5d Qzd5b Qzd60.
Import Qzd71 Qzd72 Qzcf9 Qzcfb Qzcfa Qza0.
Import Qza01 Qzc44.
Import Qzd73 Qzc45 Qza12 Qzd02 Qzcef Qzd74 Qzd69 Qzd6c.
Import Qzc42 Qz89e Qzd75 Qz5bd.
Import Qza0c Qz80c Qza11 Qz80b Qz819.
Import alignment.
Import Qzd79 Qzd78 Qzd7a Qz9a8.
Import Qzd7b Qzd7f Qzd8a Qz84b.
Import Qzd97.
Import Qzdfb Qz465 Qz30f Qz30a Qz309 Qz1ee Qzc8c Qzd22 Qzd2e Qz9f8 Qz9cc Qzd2d.
Import alignment.
Import Qzdfc.
Import Qze79 Qze0f Qzd0f.
Import Qzd8c.
Import Qzea7 Qze11 Qzd22 Qzd2e Qzeb8 Qz876 Qz79a.
Import Qzebd Qzf14 Qz136 Qz769 Qzf2c Qzf2b Qzf2d Qzf2e.
Import Qze0e Qzd5 Qzd81 Qz819 Qzf2f Qzf11 Qze32 Qze6a Qzf1f.
Import Qz192c.
Import Qzf33 Qzf38 Qzef0 Qzf0e Qzd9f Qz2d0 Qzf0d Qz1ae5.
Import Qzf32 Qz1b8 Qz116a Qze13 Qza01.
Theorem linked_storage_key_return {F}(s t:state 64 F) ev rec bs pl rows n bo arr tx log builder msg fence first a b ret:
frame_record ev ->code s=guest_table ->FLOOKUP(globals s)sk_key=Some(ValWord(block_key_address bs)) ->
storage_key_order bs tx ->linked_frame_state s ev rec bs pl rows n bo arr tx log builder msg fence first a b ->
evaluate(function_body guestFn_sk_make,s)=(Some(panSem.Return ret),t) ->
linked_frame_state t ev rec bs pl rows n bo arr tx log builder msg fence first a b.
Proof.
intros Fr C Key Ord ((Ev & Cur & Empty & St) & G & (hp & Rows) & Links) Run.
destruct Ord as(Lo & Hi).
destruct(storage_key_range s t (block_key_address bs)ret C Key ltac:(pose proof(w2n_lt tx);lia) Run)as(Gl & W).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
destruct(key_buffer_child_rows s t _ _ _ _ _ _ _ _ _ _ _ _ ev hp a b G Rows Links Fr (conj Lo Hi) Dom Byte W)as(Rt & Lt).
pose proof(runtime_storage_key_frame s t _ _ _ _ _ _ _ _ _ _ _ _ G Lo Hi Gl Dom Byte W)as Gt.
split;[|exact(conj Gt(conj(ex_intro _ hp Rt)Lt))].
assert(Keep:forall off,off<=232 ->gas_cell t ev off=gas_cell s ev off).
{ intros off Small;unfold gas_cell;apply W;right.
destruct G as(h & _ & _ & _ & _ & _ & Limit & BsF & TxF & Mf & Top & First & _);destruct Fr as(Floor & End & _).
change(w2n h<=scratchStart)in Limit;change(w2n ev+280<=2965299200)in End;rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia. }
unfold startup_stack,active_child,empty_word,placed_stack in *;rewrite Gl;rewrite !Keep by lia;auto.
Qed.
End Qz1bbc.

Module Qz1bbd.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzd Qzf Qzb Qz2da Qz258 Qz256 Qzfa Qz9f4 Qzd9e Qz3c6 Qz136 Qz96 Qz12c Qzd9f Qzda2 Qz275 Qz2c4 Qz200 Qz206 Qz1d0 Qza0.
Open Scope N_scope.
Import Parameters.
Import Qze04 Qzd80 Qzd8c Qzdfe Qz1e Qz257 ProtectedGlobal Qz255 Qz1a0 Qz9b Qz1e3.
Import Qze74 Qz361.
Import Qzc4 Qz1e8 Qz4d6 Qzee8 Qz4d0 Qz4c7 Qz12c Qz96.
Import Qzee9 Qzeeb Qze14 Qz1e2 Qz489 Qz30f Qze0d Qze13 Qz483 Qz2ef Qz160 Qz133 Qz1dd.
Import Qzeec Qzeed Qz2e8 Qz2d0 Qz200 Qzee7 Qzeb Qz6f Qz487 Qza1.
Import Qzef3 Qzef4 Qzef0 Qzef2.
Local Opaque guest_table guestAst evaluate dispatcher.
Import Qzf15 Qz506.
Import Qzf33 Qzf34 Qzf37 Qzf0e.
Import Qzf38 Qz1bb8 Qz7a5 Qz486 Qz1930 Qz1ae5 Qzf3a.
Import Qz1bbc Qz84f Qza01 Qzd02 Qz1e4 Qz192f.
Definition sk_boundary(f:mlstring):=bool_decide(f=strlit "sk_make").
Section TransientRead.
Context {F:Type}.
Variables start s:state 64 F.
Variables ev rec bs pl rows n bo arr tx log:word 64.
Variable builder:Qzd77.builder_region.
Variables msg fence first:word 64.
Variables a b:Qza12.table_instance.
Let P:=fun x:state 64 F=>linked_frame_state x ev rec bs pl rows n bo arr tx log builder msg fence first a b.

Hypothesis Ms:mapped s.
Hypothesis Fr:frame_record ev.
Hypothesis Order:storage_key_order bs tx.
Hypothesis Keys:forall q u,reached frame_dispatch_call s q u ->installed_key_address u.
Lemma transient_storage_read:preserves_phrase frame_dispatch_call s P (function_body guestFn_get_transient_storage).
Proof.
refine(checked_effects_sound frame_dispatch_call s P (fun x y=>linked_frame_same_data x y ev rec bs pl rows n bo arr tx log builder msg fence first a b) sk_boundary _ Ms _ _).
2:vm_compute;reflexivity.
intros site f args Check Here x p ls rt r z At L En Run Flow;apply bool_decide_spec in Check;subst f.
pose proof(path_code _ _ (proj1 Ms) _ _ At)as C.
assert(D:FLOOKUP guest_table(strlit "sk_make")=Some([(strlit "addr",One);(strlit "key",One)],(function_body guestFn_sk_make,One)))by(vm_compute;reflexivity).
pose proof En as(vs & _ & Look & _);pose proof(mapped_body _ _ _ _ _ _ _ _ _ C D Look)as ->.
destruct(Keys _ _ At)as(bs' & B & K).
pose proof L as(_ & (hp & old & fresh & warm & Ptr & Al & Limit & BsF & TxF & Mf & Top & First & Bs & _) & _).
rewrite Bs in B;injection B as <-.
destruct r as[[| | | |ret|tag ex|evt]|];try contradiction.
- apply(linked_storage_key_return (set_locals ls(dec_clock x)) z ev rec bs pl rows n bo arr tx log builder msg fence first a b ret Fr C K Order);[exact(linked_frame_transfer x (set_locals ls(dec_clock x)) ev rec _ _ _ _ _ _ _ _ _ _ _ _ a b eq_refl L)|exact Run].
- change(tag=strlit "EvmErr")in Flow;subst tag.
exfalso;exact(primitive_evm_error_free_sound _ (primitive_evm_safe_callee_sound 6) (function_body guestFn_sk_make) ltac:(vm_compute;reflexivity) (set_locals ls(dec_clock x)) z _ C Run).
Qed.
End TransientRead.
End Qz1bbd.

Module Qz1bbe.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzd Qzf Qzb Qz2da Qz258 Qz256 Qzfa Qz9f4 Qzd9e Qz3c6 Qz136 Qz96 Qz12c Qzd9f Qzda2 Qz275 Qz2c4 Qz200 Qz206 Qz1d0 Qza0.
Open Scope N_scope.
Import Parameters.
Import Qzd80 Qzd8c Qzdfe Qz1e ProtectedGlobal Qz255 Qz1a0 Qz1e3.
Import Qze74 Qz361.
Import Qzee8 Qz4d0 Qz4c7 Qz12c Qz96.
Import Qzee9 Qzeeb Qze14 Qz489 Qz30f Qze0d Qze13 Qz2ef Qz1dd.
Import Qzeec Qz2e8 Qz2d0 Qz200 Qzee7 Qzeb Qz6f Qz487.
Import Qzef3 Qzef0.
Import Qzfe0 Qz4d4 Qz4d6 Qzef4 Qze04 Qz2da Qz256 Qz258 Qzef2 Qzeed Qzf36 Qz788 Qzfec RunInvCont Qzfe5 Qzfc1 Qzfaa Qzfb3.
Import SiteEm Qzfed Qzfea Qz469 Qz468 Qz46c Qzefe Qz248 Qz957 Qzfef PlacedSites Qzf0a Qz958 HandlerFam3 Qzf09 Qzff0 Qz257 Qzfe1 CoreSites2 Qzfb5 Qzfdc Qzef6 Qzefa Qzef9 Qz1ff Qzfe2 Qzfe3 Qz959 Qz483 Qz9b Qzaf Qzb0 Qz2e9 Qz953 Qz509 Qz1026 Qz1029 Qzfcf Qzfce Qz15e Qzfbd Qzc4 Qz1e6 Qz1e8 Qz160 Qz505 Qzfd6 Qzfd7 Qzfc9 Qzfd5 Qz1e2 Qza1 Qzfb1 Qz135 Qz133 Qzfb0 Qzfbb Qz190 Qz36b Qz956 Qzb4 Qz102a Qz1032 Qzfd8 Qz1031 Qz1e4 Qzd5 Qz1027 Qz1028 Qzfee Qzfe8 CoreSites3.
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
Import Qz1033 Qz1bb7 Qzf38 Qz1e4 Qz192f Qz483.
Theorem storage_opcode_key_write {F} fn(e u z:state 64 F) q args body ls rt r(ev rec kb:word 64) bs pl rows n bo arr tx log builder msg fence first a b:
List.In fn key_handlers ->code e=guest_table ->FLOOKUP(globals e)(strlit "evm_key_buf")=Some(ValWord kb) ->w2n kb+32<=w2n bs ->
frame_record ev ->lreach(function_body fn)e q u ->calls_here q(strlit "u256_to_be32")args ->entry_call u(strlit "u256_to_be32")args body ls rt ->
let en:=set_locals ls(dec_clock u) in
linked_frame_state en ev rec bs pl rows n bo arr tx log builder msg fence first a b ->
evaluate(body,en)=(r,z) ->finish_or_error r ->linked_frame_state z ev rec bs pl rows n bo arr tx log builder msg fence first a b.
Proof.
intros In C Kb Bound Fr R Here En en Live Run Flow;unfold en in *.
assert(Cu:code u=guest_table)by exact(lreach_code _ _ _ _ C R).
assert(Du:FLOOKUP guest_table(strlit "u256_to_be32")=Some([(strlit "a",Comb[One;One;One;One]);(strlit "out",One)],(function_body guestFn_u256_to_be32,One)))by(vm_compute;reflexivity).
pose proof En as(vs & A & L & _);unfold lookup_code in L;rewrite Cu,Du in L.
destruct(_ && _)%bool eqn:Acc in L;[injection L as <- <- <-|discriminate L].
apply andb_true_iff in Acc as(_ & Shapes);apply bool_decide_spec in Shapes.
inversion Shapes as[|p1 v1 ps1 vs1 Sh1 Tail];subst.
inversion Tail as[|p2 v2 ps2 vs2 Sh2 Tail2];subst;inversion Tail2;subst.
destruct v2 as[[o]|fs|nm fs];cbn in Sh2;try discriminate Sh2.
pose proof(key_window fn e u q args kb In C Kb R Here v1 o A)as ->.
assert(Ce:code(set_locals(FEMPTY |++ ZIP(MAP fst [(strlit "a",Comb[One;One;One;One]);(strlit "out",One)],[v1;ValWord kb]))(dec_clock u))=guest_table)by exact Cu.
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction.
- lazymatch type of Run with evaluate(_,?st)=_=>set(entry:=st)in * end.
assert(Out:has_word entry output_key kb)by(unfold entry,has_word;cbn[set_locals locals ZIP MAP fst];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
destruct(u256_writes entry z kb rv Ce Out ltac:(pose proof(w2n_lt bs);lia) Run)as(Gl & W).
pose proof(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
apply(linked_below_block_frame entry z ev rec _ _ _ _ _ _ _ _ _ _ _ _ a b Fr Gl Dom Byte);[intros;apply W;right;lia|exact Live].
- change(tag=strlit "EvmErr")in Flow;subst tag.
exfalso;exact(primitive_evm_error_free_sound _ (primitive_evm_safe_callee_sound 6) (function_body guestFn_u256_to_be32) ltac:(vm_compute;reflexivity) _ z _ Ce Run).
Qed.
End Qz1bbe.

Module Qz1bbf.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzd Qzf Qzb Qz2da Qz258 Qz256 Qzfa Qz9f4 Qzd9e Qz3c6 Qz136 Qz96 Qz12c Qzd9f Qzda2 Qz275 Qz2c4 Qz200 Qz206 Qz1d0 Qza0.
Open Scope N_scope.
Import Parameters.
Import Qze04 Qzd80 Qzd8c Qzdfe Qz1e Qz257 ProtectedGlobal Qz255 Qz1a0 Qz9b Qz1e3.
Import Qze74 Qz361.
Import Qzc4 Qz1e8 Qz4d6 Qzee8 Qz4d0 Qz4c7 Qz12c Qz96.
Import Qzee9 Qzeeb Qze14 Qz1e2 Qz489 Qz30f Qze0d Qze13 Qz483 Qz2ef Qz160 Qz133 Qz1dd.
Import Qzeec Qzeed Qz2e8 Qz2d0 Qz200 Qzee7 Qzeb Qz6f Qz487 Qza1.
Import Qzef3 Qzef4 Qzef0 Qzef2.
Local Opaque guest_table guestAst evaluate dispatcher.
Import Qzf15 Qz506.
Import Qzf33 Qzf34 Qzf37 Qzf0e.
Import Qzf38 Qz1bb8 Qz7a5 Qz486 Qz1930 Qz1ae5 Qzf3a.
Import Qz1bb9 Qz1bbb Qz1bbd Qz785 Qz1248 Qz1029 Qz1033 Qz1bbe Qzd02.
Definition tload_callees f:=stack_effect f || bool_decide(f=strlit "u256_to_be32") || bool_decide(f=strlit "get_transient_storage").
Example tload_callees_checked:invariant_check neutral_statement tload_callees(function_body guestFn_op_tload)=true.
Proof. vm_compute;reflexivity. Qed.
Section Tload.
Context {F:Type}.
Variables start s:state 64 F.
Variables ev rec bs pl rows n bo arr tx log:word 64.
Variable builder:Qzd77.builder_region.
Variables msg fence first:word 64.
Variables a b:Qza12.table_instance.
Let P:=fun x:state 64 F=>linked_frame_state x ev rec bs pl rows n bo arr tx log builder msg fence first a b.

Hypothesis M:mapped start.
Hypothesis Root:reached Qz15.entry_call start frame_dispatch_call s.
Hypothesis Fr:frame_record ev.
Hypothesis Order:storage_key_order bs tx.
Hypothesis Keys:forall q u,reached frame_dispatch_call s q u ->installed_key_address u.
Theorem tload_body_linked e kb:
reached frame_dispatch_call s (function_body guestFn_op_tload)e ->
FLOOKUP(globals e)(strlit "evm_key_buf")=Some(ValWord kb) ->w2n kb+32<=w2n bs ->
forall r z,P e ->evaluate(function_body guestFn_op_tload,e)=(r,z) ->launch_flow r ->P z.
Proof.
intros At Kb Fit;pose proof(path_mapped _ _ _ _ M Root)as Ms;pose proof(path_mapped _ _ _ _ Ms At)as Me.
refine(checked_lexical_exit _ e P (fun x y=>linked_frame_same_data x y ev rec bs pl rows n bo arr tx log builder msg fence first a b) tload_callees _ Me tload_callees_checked).
Unshelve.
intros site f args Check Here x p ls rt o z Reach L En Run Flow.
pose proof(reached_trans _ _ _ _ _ _ At (lreach_reached _ _ _ _ Reach))as Visit.
unfold tload_callees in Check;repeat rewrite orb_true_iff in Check;destruct Check as[[Stack|Emit]|Get].
- exact(arithmetic_stack_writer start s ev rec bs pl rows n bo arr tx log builder msg fence first a b M Root Fr site f args Stack Here x p ls rt o z Visit L En Run Flow).
- apply bool_decide_spec in Emit;subst f.
exact(storage_opcode_key_write guestFn_op_tload e x z site args p ls rt o ev rec kb bs pl rows n bo arr tx log builder msg fence first a b (or_intror(or_intror(or_introl eq_refl))) (proj1 Me) Kb Fit Fr Reach Here En (linked_frame_transfer x (set_locals ls(dec_clock x)) ev rec _ _ _ _ _ _ _ _ _ _ _ _ a b eq_refl L) Run Flow).
- apply bool_decide_spec in Get;subst f.
assert(D:FLOOKUP guest_table(strlit "get_transient_storage")=Some([(strlit "addr",One);(strlit "key",One)],(function_body guestFn_get_transient_storage,Comb[One;One;One;One])))by(vm_compute;reflexivity).
pose proof En as(vs & _ & Look & _);pose proof(mapped_body _ _ _ _ _ _ _ _ _ (path_code _ _ (proj1 Ms) _ _ Visit) D Look)as ->.
eapply(transient_storage_read s ev rec bs pl rows n bo arr tx log builder msg fence first a b Ms Fr Order Keys).
+ eapply reached_child;[exact Visit|destruct site;cbn[calls_here]in Here;try contradiction;destruct Here as[-> ->];eapply called_run || eapply bound_run;exact En].
+ exact(linked_frame_transfer x (set_locals ls(dec_clock x)) ev rec _ _ _ _ _ _ _ _ _ _ _ _ a b eq_refl L).
+ exact Run.
+ destruct o;exact Flow || exact Logic.I.
Qed.
End Tload.
End Qz1bbf.

Module Qz1bc0.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzd Qzf Qzb Qz2da Qz258 Qz256 Qzfa Qz9f4 Qzd9e Qz3c6 Qz136 Qz96 Qz12c Qzd9f Qzda2 Qz275 Qz2c4 Qz200 Qz206 Qz1d0 Qza0.
Open Scope N_scope.
Import Parameters.
Import Qze04 Qzd80 Qzd8c Qzdfe Qz1e Qz257 ProtectedGlobal Qz255 Qz1a0 Qz9b Qz1e3.
Import Qze74 Qz361.
Import Qzc4 Qz1e8 Qz4d6 Qzee8 Qz4d0 Qz4c7 Qz12c Qz96.
Import Qzee9 Qzeeb Qze14 Qz1e2 Qz489 Qz30f Qze0d Qze13 Qz483 Qz2ef Qz160 Qz133 Qz1dd.
Import Qzeec Qzeed Qz2e8 Qz2d0 Qz200 Qzee7 Qzeb Qz6f Qz487 Qza1.
Import Qzef3 Qzef4 Qzef0 Qzef2.
Local Opaque guest_table guestAst evaluate dispatcher.
Import Qzf15 Qz506.
Import Qzf33 Qzf34 Qzf37 Qzf0e.
Import Qzf38 Qz1bb8 Qz7a5 Qz486 Qz1930 Qz1ae5 Qzf3a.
Import Qz1bb9 Qz1bbf Qzd02 Qz1623 Qz1622.
Definition tload_boundary(f:mlstring):=bool_decide(f=strlit "op_tload").
Definition tload_dispatch_check op:=opcode_effect_check tload_boundary 1 op.
Example tload_dispatch_checked:tload_dispatch_check(n2w 92)=true.
Proof. vm_compute;reflexivity. Qed.
Section TloadDispatch.
Context {F:Type}.
Variables start s:state 64 F.
Variables ev rec bs pl rows n bo arr tx log:word 64.
Variable builder:Qzd77.builder_region.
Variables msg fence first:word 64.
Variables a b:Qza12.table_instance.
Let P:=fun x:state 64 F=>linked_frame_state x ev rec bs pl rows n bo arr tx log builder msg fence first a b.

Hypothesis M:mapped start.
Hypothesis Root:reached Qz15.entry_call start frame_dispatch_call s.
Hypothesis Fr:frame_record ev.
Hypothesis Order:storage_key_order bs tx.
Hypothesis Keys:forall q u,reached frame_dispatch_call s q u ->installed_key_address u.
Variable kb:word 64.
Hypothesis Kb:FLOOKUP(globals s)evm_key_name=Some(ValWord kb).
Hypothesis Fit:w2n kb+32<=w2n bs.
Lemma tload_writer site f args:tload_boundary f=true ->calls_here site f args ->preserves_invocation frame_dispatch_call s P site f args.
Proof.
intros Check Here x p ls rt o z Visit L En Run Flow;apply bool_decide_spec in Check;subst f.
pose proof(path_code _ _ (proj1 M) _ _ Root)as Cs.
assert(D:FLOOKUP guest_table(strlit "op_tload")=Some([],(function_body guestFn_op_tload,One)))by(vm_compute;reflexivity).
pose proof En as(vs & _ & Look & _);pose proof(mapped_body _ _ _ _ _ _ _ _ _ (path_code _ _ Cs _ _ Visit) D Look)as ->.
set(e:=set_locals ls(dec_clock x))in *.
assert(At:reached frame_dispatch_call s (function_body guestFn_op_tload)e)by(eapply reached_child;[exact Visit|destruct site;cbn[calls_here]in Here;try contradiction;destruct Here as[-> ->];eapply called_run || eapply bound_run;exact En]).
refine(tload_body_linked start s ev rec bs pl rows n bo arr tx log builder msg fence first a b M Root Fr Order Keys e kb At _ Fit o z (linked_frame_transfer x e ev rec _ _ _ _ _ _ _ _ _ _ _ _ a b eq_refl L) Run _).
- change(FLOOKUP(globals e)evm_key_name=Some(ValWord kb));rewrite(proj2(reached_keeps_key _ _ (proj1(proj2(proj2 evm_startup_checks))) _ _ _ _ Cs (eq_refl:keeps_key evm_key_name key_after_init_calls frame_dispatch_call=true) At));exact Kb.
- destruct o;exact Flow || exact Logic.I.
Qed.
Theorem tload_dispatch_frame (t:state 64 F) op:
tload_dispatch_check op=true ->eval s frame_opcode_fetch=Some(ValWord op) ->
scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->P s ->evaluate(frame_dispatch_call,s)=(None,t) ->P t.
Proof.
intros Check Fetch Low Gap Live Run;pose proof(path_mapped _ _ _ _ M Root)as Ms.
apply(linked_handler_frame_call s t ev rec op bs pl rows n bo arr tx log builder msg fence first a b Fetch Ms Fr Low Gap Live);[|exact Run].
intros z r Body Good.
unfold tload_dispatch_check,opcode_effect_check in Check;destruct(dispatch_route op dispatcher)as[[cost[leaf|]]|]eqn:Path;try discriminate Check.
set(en:=dispatch_entry s op)in *;assert(O:has_word en(strlit "op")op)by reflexivity.
pose proof(reached_dispatch_entry frame_dispatch_call s s t op (proj1 Ms)(reached_root _ _) Fetch Run)as Dispatch.
pose proof(reached_dispatch_route _ _ _ _ _ _ _ Path O Dispatch)as At.
destruct(dispatch_route_sound _ _ _ Path en O)as(_ & Eq & _);rewrite Eq in Body.
assert(Transport:forall x y,memory_globals y=memory_globals x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y)
by(exact(fun x y=>linked_frame_same_data x y ev rec bs pl rows n bo arr tx log builder msg fence first a b)).
refine(checked_effects_sound frame_dispatch_call s P Transport _ (checked_function_invocation _ _ P Transport tload_boundary tload_writer Ms 1) Ms leaf Check en r z At _ Body _).
- exact(linked_frame_transfer s en ev rec bs pl rows n bo arr tx log builder msg fence first a b eq_refl Live).
- destruct r as[[| | | |v|tag ex|evt]|];exact Good || contradiction.
Qed.

End TloadDispatch.
End Qz1bc0.

Module Qz1bc1.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qz9b Qzb0 Qzf Qzb.
Open Scope N_scope.
Import panLang.
Import Qz381 Qzff Qz99 Qz9a Qz2e9 Qz382 Qzed Qz1e.
Import Qzd.
Import Qz383 Qz8a Qz100 Qz159 Qzf2.
Import Qz384 Qz385 Qz1d0 Qz3b6 Qzf5 Qz2ff Qz2f3 Qzf3 Qz2f4 Qz21f Qz6f Qzf6.
Local Opaque evaluate.
Import Qz343 Qzc7 Qz250.
Import Ast.
Import Qz128 Qz137 Qz3de.
Import lemmas.
Import Qz8e.
Import alist.
Import panProps.
Import Qzb1 Qz3ab Qz3b2 Qz9d Qzb2 Qzc.
Import asm.
Import Qz3df Qzc4 Qz9c Qz136 Qzd5.
Import Qz3e0 Qz3e1.
Import Qz163 Qz22 Qz11 Qzf2 Qz76 Qz2c0 Qz3d6 Qza1 Qz32d.
Import Qzb4 Qz96.
Import Qz112 Qz3e4 Qzf0 Qz3e3.
Import Parameters.
Import Qz3e5 Qz3e7 Qz3e6 Qz3e8 Qz3e9.
Import Qz3ea.
Local Opaque guest_table.
Import Qz3eb Qz3ec Qz3ed.
Import Qz3ee.
Local Opaque guest_table.
Import Qz3ef Qz3f0 Qz3aa Qz258.
Import Qz3f1 Qz3f4 Qzcb.
Import Qz3f6 Qz3f5 Qz3f7 Qz3f8 Qz1d1 Qz332 Qz32c Qzaf.
Import Qz3f9 Qz452 Qz455 Qz456.
Import Qz457 Qz458 Qz41f Qz44f.
Import Qz248 Qz459 Qz45e Qz45d Qz428 Qz45c Qz45a Qz15 Qz462 Qz26 Qz45f.
Import Qz306 Qz307 Qz308.
Import Qz463 Qz30f Qz30c Qz309 Qz30a.
Import Qz465 Qz464 Qz5ec Qz348.
Import Qzf Qz1d0 Qz255 Qz1dd Qz256 ProtectedGlobal.
Import string.
Open Scope N_scope.


Import Qz257 Qz309.
Import Parameters.
Import Qz30a Qz30b Qz30c Qz30d Qz30e.
Import Qz30f Qz306 Qz307 Qz308 Qz248.
Import Qz1e3 Qz1a0 Qz9b Qz5ce Qz5ed Qz5da Qz5d8 Qz5cf Qz5cc.
Import alignment.
Import Qz5ef Qz45e Qz45d Qz462 Qz428.
Import Qz79e Qz79a Qz7a0 Qz34e Qz342 Qzb0.
Import panLang.
Import Qz7a6 Qz7a7 Qz466 Qz84d Qz341 Qz1d6.
Import Qz5d6 Qz84e Qz9af Qz7d2 Qz5d5 Qz5d4 Qz7b4.
Local Abbreviation txkey:=(strlit "ts").
Definition tx_alloc_mark:=buffer_alloc_mark txkey 72.
Definition tx_foreign:=foreign_buffer_update txkey 72.
Example tx_attempt_checks:
forallb(excluded_entry tx_foreign after_init_name)(functions guestAst)=true /\
excludes_site tx_foreign after_init_name initialized_attempt_tail=true /\
forallb(excluded_entry tx_alloc_mark Qz5d5.writer_family)(functions guestAst)=true /\
forallb(entry_ok txkey Qz5d5.writer_family)(functions guestAst)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Definition zero_or_after(low:N)(g:fmap mlstring(panSem.v 64)):=exists w,FLOOKUP g txkey=Some(ValWord w) /\(w=n2w 0 \/low<=w2n w).
Lemma tx_alloc_above {F}(s:state 64 F) low:code s=guest_table ->pointer_property(above_floor low)s ->global_post (zero_or_after low) 0 (buffer_alloc txkey 72) s.
Proof.
intros C (hp & Hp & Floor) r t Run Ok Low (old & Old & OldRange).
unfold buffer_alloc in Run;rewrite evaluate_eqn in Run;cbn [evaluate_body eval extra.OPT_MMAP option.OPTION_BIND] in Run.
destruct(lookup_code(code s)(strlit "alloc")[ValWord(n2w 72)]) as[[p [ls rt]]|] eqn:L;[|injection Run as <- <-;contradiction].
destruct(clock s=?0);[injection Run as <- <-;contradiction|];rewrite fix_clock_evaluate in Run.
destruct(evaluate(p,set_locals ls(dec_clock s))) as[res fin] eqn:Body.
unfold lookup_code in L;rewrite C,alloc_lookup_fields in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
pose proof(proj2(proj2(proj2 tx_attempt_checks)))as Callees.
assert(G:FLOOKUP(globals fin)txkey=Some(ValWord old)).
{ lazymatch type of Body with evaluate(?body,?entry)=_=>rewrite(run_keeps_key _ _ Callees (body,entry) C ltac:(apply(lookup_guest_entry _ _ _ _ _ _ Callees alloc_lookup_fields);reflexivity) _ _ Body);exact Old end. }
destruct res as[[| | | |v|tag ex|event]|];try solve[injection Run as <- <-;contradiction || (exists old;split;assumption)].
destruct(negb _) in Run;[injection Run as <- <-;contradiction|];destruct(is_valid_value _ _ _ _) in Run;[injection Run as <- <-|injection Run as <- <-;contradiction].
lazymatch type of Body with evaluate(_,?entry)=_=>destruct(heap_alloc_return entry fin (n2w 72) v C eq_refl Body) as(ptr & Start & Space & End & -> & _) end.
change(FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord ptr)) in Start;rewrite Hp in Start;injection Start as <-.
exists hp;split;[cbn [set_kvar set_global set_globals globals];rewrite FLOOKUP_UPDATE;reflexivity|right;exact(proj1 Floor)].
Qed.
Theorem tx_floor_in_attempt {F}(st:state 64 F) low:code st=guest_table ->pointer_property(above_floor low)st ->
FLOOKUP(globals st)txkey=Some(ValWord(n2w 0)) ->forall p s,reached initialized_attempt_tail st p s ->zero_or_after low(globals s).
Proof.
intros C Floor Zero;destruct tx_attempt_checks as(Closed & Safe & Obs & Callees).
apply(global_at_sites [txkey] (zero_or_after low)).
- intros g h Same(w & W & Bound);exists w;rewrite(Same _ (or_introl eq_refl));auto.
- exact C.
- intros p s At Simple;pose proof(excluded_reach _ _ Closed _ _ _ _ C Safe At)as Good.
unfold tx_foreign,foreign_buffer_update in Good;rewrite Simple in Good;cbn [negb andb]in Good.
destruct(keeps_key txkey(fun _=>true)p)eqn:Keeps;[left;intros k [<-|[]];exact Keeps|right].
assert(Mark:tx_alloc_mark p=true)by(unfold tx_alloc_mark;destruct(buffer_alloc_mark txkey 72 p);[reflexivity|discriminate Good]).
pose proof(buffer_alloc_exact _ _ _ Mark)as E;subst p.
apply tx_alloc_above;[exact(path_code _ _ C _ _ At)|].
exact(observed_output_floor tx_alloc_mark initialized_attempt_tail st s _ low Obs C (proj1(proj2 initialized_tail_checked)) Floor At Mark).
- exists(n2w 0);auto.
Qed.
End Qz1bc1.

Module Qz1bc2.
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
Import Qzf Qzd Qzb Qz8a Qzb0 Qz1e Qza1 Qza2 Qz8e Qz3c6 Qz9b Qz2e9 Qz9c Qz96 Qz19b Qz3cf Qz7b2 Qzc0 Qz197 Qz9d.
Import Qz1d0 Qz1dd Qz209 Qz7d2 Qz7d8 Qz7b0 Qz7d6 Qz7ca Qz7ad Qz15.
Import Qz7da Qz7d9 Qz7b1.
Import Qz1e3 Qz7db Qz7ee Qz7ef Qz7e9 Qz5bd Qz19f Qz1c0 Qz1b6 Qz1a0.
Import Qz7f0 Qz7f2 Qz7f1 Qza0.
Import Qz7f3 Qz51e Qz5da Qz432.
Import Qz5bf Qz5be Qz55b.
Import alignment.
Import Qz7f4 Qz382.
Import Qz5c9.
Import Qz7f6 Qz525 Qz5c7.
Import Qz7fc Qz7fb.
Import Qz7fd Qz802.
Import Qz803 Qz81b Qz819 Qz818.
Import Qz81c Qz19a Qz80b.
Import Qz81d Qz195 Qz531 Qz198 Qz537 Qz570 Qz595 Qz559 Qz545 Qz591 Qz52e.
Import Qz81e Qz81f Qz83a Qz838 Qz82c Qz834.
Import Qz83b Qz822 Qz5ca Qz823 Qz83c.
Import Qz847 Qz1bd.
Import Qz848.
Import Qz2c1 Qz849 Qz845 Qz846.
Import Qz84a Qz84b Qz84c Qz7f5.
Import Qz84d Qz820 Qz12c.
Import Qz9de Qz9df.
Import Qz9e0 Qz24e Qz2e3 Qz9c7 Qz311 Qz428 Qzaf Qzed.
Import Qz9e2 Qz9fa Qz9e1 Qz45e Qz2ef.
Import Qz9fb Qzc2c Qz7a5.
Import Qzf Qzd Qz1d0 Qz1dd Qz1d1 Qz7b4 Qz257 Qz5d5 Qz7b5 Qz7b3 Qz7d2 Qz7ce Qz7b0 Qz348 Qz34b Qzb Qz432 Qz5d4 Qz5d6 ProtectedGlobal Qz84f Qz7b1 Qz248.
Import Qz9af Qz9b0 Qz9b1 Qz34e Qz7ad Qz9c8 Qzc7 Qz1e2 Qz11 Qza1 Qzc4 Qz1e.
Import Qz1e3 Qz50f Qz342 Qz9c9 Qz9d4 Qz9dd Qz4b6 Qz4b5 Qz509 Qz351 Qz15 Qz1db Qz1a0 Qz9b Qz30f Qz306.
Import SourceSemantics.
Import Qz2ef Qz26 Qz462 Qz9e1 Qz84d Qz847 Qz849 Qz848 Qz1bd Qz7f3 Qz459 Qz15 Qz988.
Import Qz9ca Qz9d8 Qz81f.
Import Qz9d9.
Import Qz45f Qz12c Qzb Qzb0 Qzc4 Qz96 Qz45e Qz9fa.
Import Qza02 Qzcbc Qz7a6 Qz7a5 Qz9fb Qz9b0 Qz342 Qz9f7 Qz34e Qz2c1.
Import alignment.
Import Qz1718 Qz1623 Qz1624 Qz1622 Qz1719 Qz200 Qzcbc Qzcbd.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.
Definition tx_zero_suffix:prog 64:=Seq(Assign Global(strlit "ts")(Const(n2w 0)))(panLang.Return(Const(n2w 0))).
Definition tx_zero_mark(p:prog 64):=match p with Seq(Assign Global k _) _=>bool_decide(k=strlit "ts")|_=>false end.
Example tx_zero_reached:prefix_target tx_zero_mark [] (function_body guestFn_state_init)=Some tx_zero_suffix.
Proof. vm_compute;reflexivity. Qed.
Lemma state_init_tx_zero {F}(s t:state 64 F) ret:evaluate(function_body guestFn_state_init,s)=(Some(panSem.Return ret),t) ->
FLOOKUP(globals t)(strlit "ts")=Some(ValWord(n2w 0)).
Proof.
intro Run;set(root:=function_body guestFn_state_init)in *.
destruct(checked_prefix_path _ _ _ _ tx_zero_reached root s s t ret (reached_root _ _) Run)as(u & last & Path & At & _ & Whole).
destruct(caller_path_exit_memory _ _ _ _ _ Path _ _ Whole)as(z & All & Keep);change(evaluate(root,s)=(Some(panSem.Return ret),z))in All;rewrite Run in All;injection All as <-.
pose proof(f_equal snd Keep)as Gl;change(globals t=globals last)in Gl;rewrite Gl.
destruct(returning_sequence (Assign Global(strlit "ts")(Const(n2w 0))) _ u last ret eq_refl Whole)as(e & T & Done).
change(evaluate(panLang.Return(Const(n2w 0)),e)=(Some(panSem.Return ret),last))in Done;rewrite evaluate_eqn in Done;cbn[evaluate_body eval]in Done;injection Done as _ <-.
rewrite evaluate_eqn in T;cbn[evaluate_body eval]in T;destruct(is_valid_value _ _ _ _)in T;[injection T as <-|discriminate T].
cbn[empty_locals set_locals set_global set_globals globals];rewrite FLOOKUP_UPDATE;reflexivity.
Qed.
Theorem initialized_attempt_tx_zero input ctxt s0 k st:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz15.entry_call start initialized_attempt_tail st ->FLOOKUP(globals st)(strlit "ts")=Some(ValWord(n2w 0)).
Proof.
intros D start Site.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
destruct(recover_sole_parent _ _ _ _ _ initialized_tail_parent (proj1 M) Site eq_refl)as(pre & P & Edge).
rewrite initialize_then_tail_shape in Edge;destruct(seq_child_cases _ _ _ _ _ Edge)as[[Bad _]|[_ Returned]].
{ assert(N:initialized_attempt_tail<>Call(Some(None,None))(strlit "state_init")state_setup_args)by(vm_compute;discriminate);congruence. }
destruct(ordinary_call_exit _ _ _ _ _ Returned Logic.I)as(vs & body & ls & sh & v & last & Args & Look & Run & _ & ->).
assert(C:code pre=guest_table)by exact(path_code _ _ (proj1 M) _ _ P).
assert(Fn:FLOOKUP guest_table(strlit "state_init")=Some([(strlit "nodedb",One);(strlit "state_root",One);(strlit "codedb",One)],(function_body guestFn_state_init,One)))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ C Fn Look)as ->.
assert(Tick:clock pre<>0).
{ exact(returned_discard_has_clock _ _ _ _ Returned). }
assert(E:reached Qz15.entry_call start(function_body guestFn_state_init)(set_locals ls(dec_clock pre))).
{ eapply reached_child;[eapply reached_child;[exact P|rewrite initialize_then_tail_shape;apply seq_left_run]|].
apply called_run with (rt:=sh);exists vs;auto. }
exact(state_init_tx_zero _ _ _ Run).
Qed.
End Qz1bc2.

Module Qz1bc3.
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
Import Qzf Qzd Qzb Qz8a Qzb0 Qz1e Qza1 Qza2 Qz8e Qz3c6 Qz9b Qz2e9 Qz9c Qz96 Qz19b Qz3cf Qz7b2 Qzc0 Qz197 Qz9d.
Import Qz1d0 Qz1dd Qz209 Qz7d2 Qz7d8 Qz7b0 Qz7d6 Qz7ca Qz7ad Qz15.
Import Qz7da Qz7d9 Qz7b1.
Import Qz1e3 Qz7db Qz7ee Qz7ef Qz7e9 Qz5bd Qz19f Qz1c0 Qz1b6 Qz1a0.
Import Qz7f0 Qz7f2 Qz7f1 Qza0.
Import Qz7f3 Qz51e Qz5da Qz432.
Import Qz5bf Qz5be Qz55b.
Import alignment.
Import Qz7f4 Qz382.
Import Qz5c9.
Import Qz7f6 Qz525 Qz5c7.
Import Qz7fc Qz7fb.
Import Qz7fd Qz802.
Import Qz803 Qz81b Qz819 Qz818.
Import Qz81c Qz19a Qz80b.
Import Qz81d Qz195 Qz531 Qz198 Qz537 Qz570 Qz595 Qz559 Qz545 Qz591 Qz52e.
Import Qz81e Qz81f Qz83a Qz838 Qz82c Qz834.
Import Qz83b Qz822 Qz5ca Qz823 Qz83c.
Import Qz847 Qz1bd.
Import Qz848.
Import Qz2c1 Qz849 Qz845 Qz846.
Import Qz84a Qz84b Qz84c Qz7f5.
Import Qz84d Qz820 Qz12c.
Import Qz9de Qz9df.
Import Qz9e0 Qz24e Qz2e3 Qz9c7 Qz311 Qz428 Qzaf Qzed.
Import Qz9e2 Qz9fa Qz9e1 Qz45e Qz2ef.
Import Qz9fb Qzc2c Qz7a5.
Import Qzf Qzd Qz1d0 Qz1dd Qz1d1 Qz7b4 Qz257 Qz5d5 Qz7b5 Qz7b3 Qz7d2 Qz7ce Qz7b0 Qz348 Qz34b Qzb Qz432 Qz5d4 Qz5d6 ProtectedGlobal Qz84f Qz7b1 Qz248.
Import Qz9af Qz9b0 Qz9b1 Qz34e Qz7ad Qz9c8 Qzc7 Qz1e2 Qz11 Qza1 Qzc4 Qz1e.
Import Qz1e3 Qz50f Qz342 Qz9c9 Qz9d4 Qz9dd Qz4b6 Qz4b5 Qz509 Qz351 Qz15 Qz1db Qz1a0 Qz9b Qz30f Qz306.
Import SourceSemantics.
Import Qz2ef Qz26 Qz462 Qz9e1 Qz84d Qz847 Qz849 Qz848 Qz1bd Qz7f3 Qz459 Qz15 Qz988.
Import Qz9ca Qz9d8 Qz81f.
Import Qz9d9.
Import Qz45f Qz12c Qzb Qzb0 Qzc4 Qz96 Qz45e Qz9fa.
Import Qza02 Qzcbc Qz7a6 Qz7a5 Qz9fb Qz9b0 Qz342 Qz9f7 Qz34e Qz2c1.
Import alignment.
Import Qz1718 Qz1623 Qz1624 Qz1622 Qz1719 Qz200 Qzcbc Qzcbd.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.
Import Qz1bc1 Qz1bc2 Qzd02 Qzd6c Qzd6e Qza01 Qz1518 Qze13.
Theorem initialized_dispatch_key_order input ctxt s0 k s bs tx:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz15.entry_call start frame_dispatch_call s ->FLOOKUP(globals s)(strlit "bs")=Some(ValWord bs) ->
FLOOKUP(globals s)(strlit "ts")=Some(ValWord tx) ->w2n bs+80<=w2n tx ->w2n bs<=w2n heap_limit ->storage_key_order bs tx.
Proof.
intros D start Site Bs Ts Fit Limit.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions (set_structs ctxt(sourceInitialState input)) guestAst s0 D)|exact(Qz26.declaration_domain guestAst (set_structs ctxt(sourceInitialState input)) s0 D)]).
destruct dispatch_after_init_checked as(Closed & Init & Bad).
destruct(reached_cut _ _ _ Closed _ _ _ _ (proj1 M) Init Bad Site)as(q & st & K & Visit & From).
pose proof(reached_selected tail_marker _ _ _ _ (proj1 M) Visit K)as In;rewrite unique_initialized_tail in In;destruct In as[<-|[]].
pose proof(path_code _ _ (proj1 M) _ _ Visit)as Cs.
destruct(initialized_block_key_address input ctxt s0 k st D Visit)as(block & B & Key).
rewrite(proj2(reached_keeps_key _ _ (proj1 block_pointer_after_init) _ _ _ _ Cs (proj2 block_pointer_after_init) From))in Bs;rewrite B in Bs;injection Bs as <-.
destruct(initialized_tail_journal start st M (declaration_base _ _ _ D) Visit)as(buf & log & stop & (Buf & J & Cap & Pt) & Pre & Size).
change(FLOOKUP(globals st)sk_key=Some(ValWord buf))in Buf;rewrite Key in Buf;injection Buf as <-.
assert(Floor:pointer_property(above_floor(w2n(block_key_address block)+64))st).
{ exists stop;split;[exact Pt|unfold above_floor;lia]. }
destruct(tx_floor_in_attempt st _ Cs Floor (initialized_attempt_tx_zero input ctxt s0 k st D Visit) _ _ From)as(w & W & Bound).
rewrite Ts in W;injection W as <-;split;[exact(block_key_above_record _ Limit)|].
destruct Bound as[->|Ok];[change(w2n block+80<=0)in Fit;lia|exact Ok].
Qed.
End Qz1bc3.

Module Qz1bc4.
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
Import Qzf Qzd Qzb Qz8a Qzb0 Qz1e Qza1 Qza2 Qz8e Qz3c6 Qz9b Qz2e9 Qz9c Qz96 Qz19b Qz3cf Qz7b2 Qzc0 Qz197 Qz9d.
Import Qz1d0 Qz1dd Qz209 Qz7d2 Qz7d8 Qz7b0 Qz7d6 Qz7ca Qz7ad Qz15.
Import Qz7da Qz7d9 Qz7b1.
Import Qz1e3 Qz7db Qz7ee Qz7ef Qz7e9 Qz5bd Qz19f Qz1c0 Qz1b6 Qz1a0.
Import Qz7f0 Qz7f2 Qz7f1 Qza0.
Import Qz7f3 Qz51e Qz5da Qz432.
Import Qz5bf Qz5be Qz55b.
Import alignment.
Import Qz7f4 Qz382.
Import Qz5c9.
Import Qz7f6 Qz525 Qz5c7.
Import Qz7fc Qz7fb.
Import Qz7fd Qz802.
Import Qz803 Qz81b Qz819 Qz818.
Import Qz81c Qz19a Qz80b.
Import Qz81d Qz195 Qz531 Qz198 Qz537 Qz570 Qz595 Qz559 Qz545 Qz591 Qz52e.
Import Qz81e Qz81f Qz83a Qz838 Qz82c Qz834.
Import Qz83b Qz822 Qz5ca Qz823 Qz83c.
Import Qz847 Qz1bd.
Import Qz848.
Import Qz2c1 Qz849 Qz845 Qz846.
Import Qz84a Qz84b Qz84c Qz7f5.
Import Qz84d Qz820 Qz12c.
Import Qz9de Qz9df.
Import Qz9e0 Qz24e Qz2e3 Qz9c7 Qz311 Qz428 Qzaf Qzed.
Import Qz9e2 Qz9fa Qz9e1 Qz45e Qz2ef.
Import Qz9fb Qzc2c Qz7a5.
Import Qzf Qzd Qz1d0 Qz1dd Qz1d1 Qz7b4 Qz257 Qz5d5 Qz7b5 Qz7b3 Qz7d2 Qz7ce Qz7b0 Qz348 Qz34b Qzb Qz432 Qz5d4 Qz5d6 ProtectedGlobal Qz84f Qz7b1 Qz248.
Import Qz9af Qz9b0 Qz9b1 Qz34e Qz7ad Qz9c8 Qzc7 Qz1e2 Qz11 Qza1 Qzc4 Qz1e.
Import Qz1e3 Qz50f Qz342 Qz9c9 Qz9d4 Qz9dd Qz4b6 Qz4b5 Qz509 Qz351 Qz15 Qz1db Qz1a0 Qz9b Qz30f Qz306.
Import SourceSemantics.
Import Qz2ef Qz26 Qz462 Qz9e1 Qz84d Qz847 Qz849 Qz848 Qz1bd Qz7f3 Qz459 Qz15 Qz988.
Import Qz9ca Qz9d8 Qz81f.
Import Qz9d9.
Import Qz45f Qz12c Qzb Qzb0 Qzc4 Qz96 Qz45e Qz9fa.
Import Qza02 Qzcbc Qz7a6 Qz7a5 Qz9fb Qz9b0 Qz342 Qz9f7 Qz34e Qz2c1.
Import alignment.
Import Qz1718 Qz1623 Qz1624 Qz1622 Qz1719 Qz200 Qzcbc Qzcbd.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.
Import Qzd02.
Theorem initialized_dispatch_storage_key input ctxt s0 k s p u:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz15.entry_call start frame_dispatch_call s ->
reached frame_dispatch_call s p u ->installed_key_address u.
Proof.
intros D start Site Later;assert(C:code start=guest_table)by exact(evaluate_decls_functions _ guestAst s0 D).
destruct dispatch_after_init_checked as(Closed & Init & Bad).
destruct(reached_cut _ _ _ Closed _ _ _ _ C Init Bad Site)as(q & st & K & Visit & From).
pose proof(reached_selected tail_marker _ _ _ _ C Visit K)as In;rewrite unique_initialized_tail in In;destruct In as[<-|[]].
destruct(initialized_block_key_address input ctxt s0 k st D Visit)as(bs & B & P).
pose proof(reached_trans _ _ _ _ _ _ From Later)as Full;pose proof(path_code _ _ C _ _ Visit)as Cs.
destruct initialized_tail_checked as(_ & _ & _ & _ & Stable & Keeps & _).
exists bs;split;[rewrite(proj2(reached_keeps_key _ _ (proj1 block_pointer_after_init) _ _ _ _ Cs (proj2 block_pointer_after_init) Full));exact B|rewrite(proj2(reached_keeps_key _ _ Keeps _ _ _ _ Cs Stable Full));exact P].
Qed.
End Qz1bc4.

Module Qz1bc5.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz15 Qzd Qzf Qz1e Qz136 Qz96 Qz2d0 Qz12c Qz9f5 Qz9f4 Qz9f6 Qzd9f Qz312 Qz2c4 Qz1d0 Qz1dd Qz1e3 Qz9e8 Qz207 Qz206 Qz2df Qz6f Qzeb Qz70 Qz4f8 Qz36b Qzda1 Qz964 Qza0 Qz2c1 Qzc7 Qz1e2 Qzb.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Qzd80.
Import Qzf15 Qz200 Qzef2 Qzeeb Qz136 Qz96 Qz2ef Qz482 Qz203 Qz206 Qz47f Qz8a Qzf16 Qza1 Qzfa Qzeec.
Import Parameters.
Import Qzf4d Qzf4f Qzf4b Qzf56 Qzf54 Qzf40 Qzf0e Qzd81.
Import Qzf58 Qz207 Qzd9f Qz70 Qzf64 Qzf3a Qzeeb Qzf38 Qzf63 Qzf33.
Import Qz33f Qz1ae5.
Import Qz1bb0 Qz1bb1 Qz1bb3 Qz1bb4 Qz1bb2 Qz47d Qzf62 Qz33d Qz483.
Import Qz1bb5.
Import SourceSemantics.
Import Qz1bb9 Qz1719 Qzcbd Qz45f Qz26 Qz7a5.
Import Qz1bba Qz1bc0 Qz1bc3 Qz171a Qz1bc4.
Definition after_tload_bytes:=List.filter(fun i=>negb(N.eqb(N.of_nat i)92))after_arithmetic_bytes.




Theorem initialized_tload_warm input ctxt s0 k s t op bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz15.entry_call start frame_dispatch_call s ->w2n op=92 ->
eval s frame_opcode_fetch=Some(ValWord(w2w (op:word 8))) ->active_warm_driver bs pl rows n bo arr tx log builder msg fence first s ->
evaluate(frame_dispatch_call,s)=(None,t) ->active_warm_driver bs pl rows n bo arr tx log builder msg fence first t.
Proof.
intros D start Site In Fetch (ev & rec & a & b & Fr & Lo & Gap & L) Call.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions (set_structs ctxt(sourceInitialState input)) guestAst s0 D)|exact(Qz26.declaration_domain guestAst (set_structs ctxt(sourceInitialState input)) s0 D)]).
destruct(initialized_dispatch_after_evm_key input ctxt s0 k s D Site)as(block & key & Al & B & K & Space).
pose proof(proj1(proj2 L))as(hp & old & fresh & warm & Ptr & A & Limit & BsF & TxF & Mf & Top & First & Bs & Ts & _).
rewrite Bs in B;injection B as <-.
pose proof(initialized_dispatch_key_order input ctxt s0 k s bs tx D Site Bs Ts BsF ltac:(lia))as Ord.
assert(Op:w2w op=(n2w 92:word 64))by(unfold w2w;now rewrite In).
rewrite Op in Fetch.
exists ev,rec,a,b;refine(conj Fr(conj Lo(conj Gap _))).
exact(tload_dispatch_frame start s ev rec bs pl rows n bo arr tx log builder msg fence first a b M Site Fr Ord (fun q u=>initialized_dispatch_storage_key input ctxt s0 k s q u D Site) key K ltac:(lia) t _ tload_dispatch_checked Fetch Lo Gap L Call).
Qed.
End Qz1bc5.

Module Qz1bc6.
Import Qz84b Qz84d.
Import alignment.
Import Qzd78 Qz847 Qza01.
Import Qza14.
Import Qza2a.
Import Qz7ca Qzb48 Qz96 Qzb49 Qzb33.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzf Qzd Qz1d0 Qz1dd Qz1d1 Qz7b4 Qz257 Qz5d5 Qz7b5 Qz7b3 Qz7d2 Qz7ce Qz7b0 Qz348 Qz34b Qzb Qz432 Qz5d4 Qz5d6 ProtectedGlobal Qz84f Qz7b1 Qz248.
Open Scope N_scope.

Import Parameters.
Import Qz9af Qz9b0 Qz9b1 Qz34e Qz7ad Qz9c8 Qzc7 Qz1e2 Qz11 Qza1 Qzc4 Qz1e.
Import Qz1e3 Qz50f Qz342 Qz9c9 Qz9d4 Qz9dd Qz4b6 Qz4b5 Qz509 Qz351 Qz15 Qz1db Qz1a0 Qz9b Qz30f Qz306.
Import SourceSemantics.
Import Qz2ef Qz26 Qz462 Qz9e1 Qz84d Qz847 Qz849 Qz848 Qz1bd Qz7f3 Qz96 Qz459 Qz15 Qz988.
Import Qz9ca Qz9d8 Qz81f.
Local Opaque guestAst guest_table.
Import Qz9d9.
Import lemmas.
Import Qz45f Qz12c Qzb Qzb0 Qzc4 Qz96 Qz9fb Qz9fa.
Import Qza02 Qz9f9 Qz342 Qz9b0 Qz9f7 Qz34e Qz637 Qza15 Qz3b0 Qz9bd Qz459 Qz2ef Qz1e2 Qz1d4 Qza1.
Import Qza1e Qza1f Qza20 Qza17.
Import Qzb2d Qzb2e.
Import Qzb4a Qzb2f.
Import Qzb4b Qzb4c Qzb66 Qzba8 Qzbe5 Qzb67 Qzba5 Qzba4 Qz6a7 Qza29 Qz45e.
Import Qzbe6 Qzbe9.
Import Qz30c Qzc82 Qzc8b Qzc8c.
Import Qzc8d Qzcb7 Qzcb8 Qzcad Qz2c1.
Import Qzcb9 Qzcbf Qzcbd Qzcc0 Qz7a5 Qzc7.
Import Qzce3 Qzce4 Qzcaf Qzc9b Qzc98 Qz24e Qz2e3 Qz50a Qz50f Qzc81 Qzaf Qz257.
Import Qzce5 Qz208 Qza16.
Import Qzce8 Qzce7 Qz2be Qzceb Qzcf0.
Import Qzcf1 Qzd39 Qzd3a Qzd3b Qzd3c Qzd3d.
Import Qzd5f Qzd5d Qzd5b Qzd60.
Import Qzd71 Qzd72 Qzcf9 Qzcfb Qzcfa Qza0.
Import Qzc44.
Import Qzd73 Qzc45 Qza12 Qzd02 Qzcef Qzd74 Qzd69 Qzd6c.
Import Qzc42 Qz89e Qzd75 Qz5bd Qza0c.
Import Qz819 Qzd7b Qz84b Qzd81 Qzd80 Qzdff Qze0e Qza01 Qzd5 Qza07.
Import Qz192c.
Lemma table_segment_above_block {F}(s:state 64 F)hp r (bs:word 64) base len:
reusable_instance_ready s hp r ->instance_segments r base len ->
segment_apart(n2w 88)(w2n bs+80-88)base len ->w2n bs+80<=w2n base.
Proof.
intros(Base & Width & Wide & Rep) Seg Sep.
destruct(reusable_table_contents_segments s hp _ _ _ _ Rep Base Wide base len Seg)as(Low & Pos & _).
unfold segment_apart in Sep;change(w2n(n2w 88:word 64))with 88 in Sep;lia.
Qed.
Lemma runtime_block_fields_frame {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first:

runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->

globals t=globals s ->memaddrs t=memaddrs s ->be t=be s ->(forall row,List.In row(block_rows++[account_index_table]) ->gas_cell t bs(record_offset row)=gas_cell s bs(record_offset row)) ->
(forall addr,w2n bs+80<=w2n addr ->memory t addr=memory s addr) ->
runtime_message_tables t bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros (hp & old & fresh & warm & Ptr & Al & Limit & BsFit & TxFit & Floor & Top & First & Bs & Ts & Block & Tx & Warm & Gr & Unique & Bounds) Gl Dom Byte Fields W.
exists hp,old,fresh,warm;split;[unfold heap_ptr_at;now rewrite Gl|].
split;[exact Al|split;[exact Limit|split;[exact BsFit|split;[exact TxFit|split;[exact Floor|split;[exact Top|split;[exact First|]]]]]]].
split;[rewrite Gl;exact Bs|split;[rewrite Gl;exact Ts|]].
split.
- clear Tx Warm Gr Unique Bounds. revert Fields.
induction Block as[|row item more tail Entry Rest IH];intro Fields;constructor.
+ destruct Entry as((D & V) & Width & Stride);split;[split;[rewrite Dom;exact D|rewrite(Fields _ (or_introl eq_refl));exact V]|exact(conj Width Stride)].
+ apply IH;intros row' In;exact(Fields row' (or_intror In)).
- split.
+ apply(transfer_table_bindings s t tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x [L E];apply W;lia]|exact Tx].
intros row I;unfold tx_rows in I;cbn[List.In]in I;repeat destruct I as[<-|I];try contradiction;reflexivity || (vm_compute;discriminate).
+ split.
* apply(transfer_table_bindings s t msg _ _ 176 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x [L E];apply W;lia]|exact Warm].
intros row [<-|[<-|[]]];vm_compute;discriminate.
* split;[|exact(conj Unique Bounds)].
apply(runtime_group_data_frame s t hp hp _ _ Gr (N.le_refl _) Dom Byte).
intros r b len a R Seg [L E];destruct(proj1 Gr r R)as(Ready & Away).
specialize(Away _ _ b len (message_prefix_region bs pl rows n bo arr tx log builder fence first) Seg).
pose proof(table_segment_above_block s hp r bs b len Ready Seg Away);apply W;lia.
Qed.
End Qz1bc6.

Module Qz1bc7.
Import Qze11 Qzea5 Qzd80.
Import Qza14.
Import Qza2a.
Import Qz7ca Qzb48 Qz96 Qzb49 Qzb33.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzf Qzd Qz1d0 Qz1dd Qz1d1 Qz7b4 Qz257 Qz5d5 Qz7b5 Qz7b3 Qz7d2 Qz7ce Qz7b0 Qz348 Qz34b Qzb Qz432 Qz5d4 Qz5d6 ProtectedGlobal Qz84f Qz7b1 Qz248.
Open Scope N_scope.

Import Parameters.
Import Qz9af Qz9b0 Qz9b1 Qz34e Qz7ad Qz9c8 Qzc7 Qz1e2 Qz11 Qza1 Qzc4 Qz1e.
Import Qz1e3 Qz50f Qz342 Qz9c9 Qz9d4 Qz9dd Qz4b6 Qz4b5 Qz509 Qz351 Qz15 Qz1db Qz1a0 Qz9b Qz30f Qz306.
Import SourceSemantics.
Import Qz2ef Qz26 Qz462 Qz9e1 Qz84d Qz847 Qz849 Qz848 Qz1bd Qz7f3 Qz96 Qz459 Qz15 Qz988.
Import Qz9ca Qz9d8 Qz81f.
Local Opaque guestAst guest_table.
Import Qz9d9.
Import lemmas.
Import Qz45f Qz12c Qzb Qzb0 Qzc4 Qz96 Qz9fb Qz9fa.
Import Qza02 Qz9f9 Qz342 Qz9b0 Qz9f7 Qz34e Qz637 Qza15 Qz3b0 Qz9bd Qz459 Qz2ef Qz1e2 Qz1d4 Qza1.
Import Qza1e Qza1f Qza20 Qza17.
Import Qzb2d Qzb2e.
Import Qzb4a Qzb2f.
Import Qzb4b Qzb4c Qzb66 Qzba8 Qzbe5 Qzb67 Qzba5 Qzba4 Qz6a7 Qza29 Qz45e.
Import Qzbe6 Qzbe9.
Import Qz30c Qzc82 Qzc8b Qzc8c.
Import Qzc8d Qzcb7 Qzcb8 Qzcad Qz2c1.
Import Qzcb9 Qzcbf Qzcbd Qzcc0 Qz7a5 Qzc7.
Import Qzce3 Qzce4 Qzcaf Qzc9b Qzc98 Qz24e Qz2e3 Qz50a Qz50f Qzc81 Qzaf Qz257.
Import Qzce5 Qz208 Qza16.
Import Qzce8 Qzce7 Qz2be Qzceb Qzcf0.
Import Qzcf1 Qzd39 Qzd3a Qzd3b Qzd3c Qzd3d.
Import Qzd5f Qzd5d Qzd5b Qzd60.
Import Qzd71 Qzd72 Qzcf9 Qzcfb Qzcfa Qza0.
Import Qza01 Qzc44.
Import Qzd73 Qzc45 Qza12 Qzd02 Qzcef Qzd74 Qzd69 Qzd6c.
Import Qzc42 Qz89e Qzd75 Qz5bd.
Import Qza0c Qz80c Qza11 Qz80b Qz819.
Import alignment.
Import Qzd79 Qzd78 Qzd7a Qz9a8.
Import Qzd7b Qzd7f Qzd8a Qz84b.
Import Qzd97.
Import Qzdfb Qz465 Qz30f Qz30a Qz309 Qz1ee Qzc8c Qzd22 Qzd2e Qz9f8 Qz9cc Qzd2d.
Import alignment.
Import Qzdfc.
Import Qze79 Qze0f Qzd0f.
Import Qzd8c.
Import Qzea7 Qze11 Qzd22 Qzd2e Qzeb8 Qz876 Qz79a.
Import Qzebd Qzf14 Qz136 Qz769 Qzf2c Qzf2b Qzf2d Qzf2e.
Import Qze13 Qze0e Qzd5 Qzd81 Qz819 Qzf2f Qzf11 Qze32 Qze6a Qzf1f.
Import Qz192c.
Import Qz1bc6.
Lemma block_fields_child_rows {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first child hp a b:
runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->
child_access_rows s hp child a b ->child_message_links s child msg ->frame_record child ->
memaddrs t=memaddrs s ->be t=be s ->(forall addr,w2n bs+80<=w2n addr ->memory t addr=memory s addr) ->
child_access_rows t hp child a b /\child_message_links t child msg.
Proof.
intros G R L Fr Dom Byte Around;pose proof R as(Pa & Pb & Wa & Wb & Ra & Rb & Apart & Ca & Cb).
destruct(runtime_warm_regions s bs pl rows n bo arr tx log builder msg fence first child hp a b G R (proj1 L)(proj2 L))as(A & B).
set(owns:=message_table_regions bs pl rows n bo arr tx log builder fence first).
pose proof(message_prefix_region bs pl rows n bo arr tx log builder fence first)as O.
assert(P:forall r,truncate_row s hp r ->apart_from owns r ->truncate_row t hp r).
{ intros r Row Sep;apply(truncate_row_segments s t hp r Row Dom Byte);intros base len addr Seg (Start & End);apply Around;specialize(Sep _ _ base len O Seg);pose proof(table_segment_above_block s hp r bs base len (proj1 Row) Seg Sep);lia. }
pose proof G as(h & _ & _ & _ & _ & _ & Limit & BsF & TxF & Mf & Top & First & _).

assert(KeepC:forall off,off<=176 ->load_table(memory t)child off=load_table(memory s)child off).
{ intros off Small;unfold load_table;f_equal;apply Around;destruct Fr as(Floor & End & _);change(w2n h<=scratchStart)in Limit;change(w2n child+280<=2965299200)in End;rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia. }
assert(KeepM:forall off,off+8<=176 ->load_table(memory t)msg off=load_table(memory s)msg off).
{ intros off Small;unfold load_table;f_equal;apply Around;rewrite frame_slot_offset by(pose proof(w2n_lt h);lia);lia. }
split;[unfold child_access_rows;rewrite !KeepC by lia;exact(conj Pa(conj Pb(conj Wa(conj Wb(conj(P a Ra A)(conj(P b Rb B)(conj Apart(conj Ca Cb))))))))|].
unfold child_message_links in *;rewrite !KeepC,!KeepM by lia;exact L.
Qed.
Import Qzf33 Qzf38 Qzef0 Qzf0e Qzd9f Qz2d0 Qzf0d Qz1ae5.
Theorem linked_block_fields_frame {F}(s t:state 64 F)ev rec bs pl rows n bo arr tx log builder msg fence first a b:
frame_record ev ->globals t=globals s ->memaddrs t=memaddrs s ->be t=be s ->
(forall row,List.In row(block_rows++[account_index_table]) ->gas_cell t bs(record_offset row)=gas_cell s bs(record_offset row)) ->
(forall addr,w2n bs+80<=w2n addr ->memory t addr=memory s addr) ->linked_frame_state s ev rec bs pl rows n bo arr tx log builder msg fence first a b ->
linked_frame_state t ev rec bs pl rows n bo arr tx log builder msg fence first a b.
Proof.
intros Fr Gl Dom Byte Fields W ((Ev & Cur & Empty & St) & G & (hp & Rows) & Links).
pose proof(block_fields_child_rows s t _ _ _ _ _ _ _ _ _ _ _ _ ev hp a b G Rows Links Fr Dom Byte W)as(Rt & Lt).
pose proof(runtime_block_fields_frame s t _ _ _ _ _ _ _ _ _ _ _ _ G Gl Dom Byte Fields W)as Gt.
split;[|exact(conj Gt(conj(ex_intro _ hp Rt)Lt))].
assert(Keep:forall off,off<=232 ->gas_cell t ev off=gas_cell s ev off).
{ intros off Small;unfold gas_cell;apply W.
destruct G as(h & _ & _ & _ & _ & _ & Limit & BsF & TxF & Mf & Top & First & _);destruct Fr as(Floor & End & _).
change(w2n h<=scratchStart)in Limit;change(w2n ev+280<=2965299200)in End;rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia. }
unfold startup_stack,active_child,empty_word,placed_stack in *;rewrite Gl;rewrite !Keep by lia;auto.
Qed.
End Qz1bc7.

Module Qz1bc8.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzd Qzf Qzb Qz2da Qz258 Qz256 Qzfa Qz9f4 Qzd9e Qz3c6 Qz136 Qz96 Qz12c Qzd9f Qzda2 Qz275 Qz2c4 Qz200 Qz206 Qz1d0 Qza0.
Open Scope N_scope.
Import Parameters.
Import Qze04 Qzd80 Qzd8c Qzdfe Qz1e Qz257 ProtectedGlobal Qz255 Qz1a0 Qz9b Qz1e3.
Import Qze74 Qz361.
Import Qzc4 Qz1e8 Qz4d6 Qzee8 Qz4d0 Qz4c7 Qz12c Qz96.
Import Qzee9 Qzeeb Qze14 Qz1e2 Qz489 Qz30f Qze0d Qze13 Qz483 Qz2ef Qz160 Qz133 Qz1dd.
Import Qzeec Qzeed Qz2e8 Qz2d0 Qz200 Qzee7 Qzeb Qz6f Qz487 Qza1.
Import Qzef3 Qzef4 Qzef0 Qzef2.
Local Opaque guest_table guestAst evaluate dispatcher.
Import Qzf15 Qz506.
Import Qzf33 Qzf34 Qzf37 Qzf0e.
Import Qzf38 Qz1bb8 Qz7a5 Qz486 Qz1930 Qz1ae5 Qzf3a.
Import Qz1bc7 Qz1306 Qz848 Qz1bb9 Qz2e9 Qz1e4 Qz192f Qz84d Qz84b Qzc45.
Definition ancestor_boundary f:=stack_effect f || bool_decide(f=strlit "track_ancestor_access").
Definition ancestor_dispatch_check op:=opcode_effect_check ancestor_boundary 5 op.
Example ancestor_byte_checked:ancestor_dispatch_check(n2w 64)=true.
Proof. vm_compute;reflexivity. Qed.
Section AncestorDispatch.
Context {F:Type}.
Variables start s:state 64 F.
Variables ev rec bs pl rows n bo arr tx log:word 64.
Variable builder:Qzd77.builder_region.
Variables msg fence first:word 64.
Variables a b:Qza12.table_instance.
Let P:=fun x:state 64 F=>linked_frame_state x ev rec bs pl rows n bo arr tx log builder msg fence first a b.

Hypothesis M:mapped start.
Hypothesis Root:reached Qz15.entry_call start frame_dispatch_call s.
Hypothesis Fr:frame_record ev.
Lemma ancestor_writer site f args:ancestor_boundary f=true ->calls_here site f args ->preserves_invocation frame_dispatch_call s P site f args.
Proof.
intros Check Here;apply orb_true_iff in Check as[Stack|Action];[exact(arithmetic_stack_writer start s ev rec bs pl rows n bo arr tx log builder msg fence first a b M Root Fr site f args Stack Here)|].
apply bool_decide_spec in Action;subst f;intros x p ls rt o z Visit L En Run Flow.
pose proof(path_code _ _ (proj1 M) _ _ (reached_trans _ _ _ _ _ _ Root Visit))as C.
assert(D:FLOOKUP guest_table(strlit "track_ancestor_access")=Some([(strlit "offset",One)],(function_body guestFn_track_ancestor_access,One)))by(vm_compute;reflexivity).
pose proof En as(vs & _ & Look & _);rewrite C in Look.
destruct(unary_entry_value _ _ _ _ _ _ _ _ D Look)as(off & _ & Of & ->).
set(en:=set_locals ls(dec_clock x))in *.
destruct o as[[| | | |ret|tag ex|evt]|];try contradiction.
- pose proof L as(_ & (hp & old & fresh & warm & Ptr & A & Limit & BsF & TxF & Mf & Top & First & Bs & _) & _).
assert(Bound:w2n bs+80<dimword 64)by(pose proof(w2n_lt hp);lia).
pose proof(ancestor_return_word_frame en z bs off (n2w 0) ret Bs Of Bound ltac:(left;change(w2n(n2w 0:word 64))with 0;lia) Run)as(Gl & _).
pose proof(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
apply(linked_block_fields_frame en z ev rec _ _ _ _ _ _ _ _ _ _ _ _ a b Fr Gl Dom Byte).
+ intros row In;unfold gas_cell.
assert(Range:record_offset row<=48 \/record_offset row=72)by(apply in_app_or in In as[Old|[<-|[]]];[pose proof(planned_offsets 56 block_rows eq_refl row Old);left;lia|right;reflexivity]).
assert(Off:record_offset row<=72)by lia.
refine(proj2(ancestor_return_word_frame en z bs off _ ret Bs Of Bound _ Run));rewrite frame_slot_offset by lia;lia.
+ intros addr Above;assert(Away:w2n bs+72<=w2n addr)by lia;exact(proj2(ancestor_return_word_frame en z bs off addr ret Bs Of Bound (or_intror Away) Run)).
+ exact(linked_frame_transfer x en ev rec _ _ _ _ _ _ _ _ _ _ _ _ a b eq_refl L).
- change(tag=strlit "EvmErr")in Flow;subst tag.
exfalso;exact(primitive_evm_error_free_sound _ (primitive_evm_safe_callee_sound 6) (function_body guestFn_track_ancestor_access) ltac:(vm_compute;reflexivity) en z _ C Run).
Qed.
Theorem ancestor_dispatch_frame (t:state 64 F) op:
ancestor_dispatch_check op=true ->eval s frame_opcode_fetch=Some(ValWord op) ->
scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->P s ->evaluate(frame_dispatch_call,s)=(None,t) ->P t.
Proof.
intros Check Fetch Low Gap Live Run;pose proof(path_mapped _ _ _ _ M Root)as Ms.
apply(linked_handler_frame_call s t ev rec op bs pl rows n bo arr tx log builder msg fence first a b Fetch Ms Fr Low Gap Live);[|exact Run].
intros z r Body Good.
unfold ancestor_dispatch_check,opcode_effect_check in Check;destruct(dispatch_route op dispatcher)as[[cost[leaf|]]|]eqn:Path;try discriminate Check.
set(en:=dispatch_entry s op)in *;assert(O:has_word en(strlit "op")op)by reflexivity.
pose proof(reached_dispatch_entry frame_dispatch_call s s t op (proj1 Ms)(reached_root _ _) Fetch Run)as Dispatch.
pose proof(reached_dispatch_route _ _ _ _ _ _ _ Path O Dispatch)as At.
destruct(dispatch_route_sound _ _ _ Path en O)as(_ & Eq & _);rewrite Eq in Body.
assert(Transport:forall x y,memory_globals y=memory_globals x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y)
by(exact(fun x y=>linked_frame_same_data x y ev rec bs pl rows n bo arr tx log builder msg fence first a b)).
refine(checked_effects_sound frame_dispatch_call s P Transport _ (checked_function_invocation _ _ P Transport ancestor_boundary ancestor_writer Ms 5) Ms leaf Check en r z At _ Body _).
- exact(linked_frame_transfer s en ev rec bs pl rows n bo arr tx log builder msg fence first a b eq_refl Live).
- destruct r as[[| | | |v|tag ex|evt]|];exact Good || contradiction.
Qed.

End AncestorDispatch.
End Qz1bc8.

Module Qz1bc9.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz15 Qzd Qzf Qz1e Qz136 Qz96 Qz2d0 Qz12c Qz9f5 Qz9f4 Qz9f6 Qzd9f Qz312 Qz2c4 Qz1d0 Qz1dd Qz1e3 Qz9e8 Qz207 Qz206 Qz2df Qz6f Qzeb Qz70 Qz4f8 Qz36b Qzda1 Qz964 Qza0 Qz2c1 Qzc7 Qz1e2 Qzb.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Qzd80.
Import Qzf15 Qz200 Qzef2 Qzeeb Qz136 Qz96 Qz2ef Qz482 Qz203 Qz206 Qz47f Qz8a Qzf16 Qza1 Qzfa Qzeec.
Import Parameters.
Import Qzf4d Qzf4f Qzf4b Qzf56 Qzf54 Qzf40 Qzf0e Qzd81.
Import Qzf58 Qz207 Qzd9f Qz70 Qzf64 Qzf3a Qzeeb Qzf38 Qzf63 Qzf33.
Import Qz33f Qz1ae5.
Import Qz1bb0 Qz1bb1 Qz1bb3 Qz1bb4 Qz1bb2 Qz47d Qzf62 Qz33d Qz483.
Import Qz1bb5.
Import SourceSemantics.
Import Qz1bb9 Qz1719 Qzcbd Qz45f Qz26 Qz7a5.
Import Qz1bba Qz1bc0 Qz1bc3 Qz171a Qz1bc4.
Definition byte_startup_obligations (bytes:list nat) {F}(start:state 64 F):Prop:=
forall x y,reached Qz15.entry_call start process_launch_tail x ->evaluate(start_call,x)=(None,y) ->
exists bs pl rows n bo arr tx log builder msg fence first,
let live:=active_warm_driver bs pl rows n bo arr tx log builder msg fence first in
live y /\ forall head,reached Qz15.entry_call start driver head ->state_frame head=state_frame y ->
(forall s ep,reached driver head frame_finish_select s ->has_word s(strlit "done")(n2w 1) ->live s ->
evaluate(epilogue_call,s)=(None,ep) ->~unchanged_epilogue_entry s ->live ep) /\
(forall en r z,reached driver head finish_body en ->live en ->
evaluate(finish_body,en)=(r,z) ->finish_or_error r ->live z) /\
(forall s t(op:word 8),reached driver head frame_dispatch_call s ->eval s frame_opcode_fetch=Some(ValWord(w2w op)) ->
List.In(N.to_nat(w2n op))bytes ->~warm_dispatch_case s op ->
evaluate(frame_dispatch_call,s)=(None,t) ->live s ->live t).
Definition without_byte(bytes:list nat)(done:N):=List.filter(fun i=>negb(N.eqb(N.of_nat i)done))bytes.
End Qz1bc9.

Module Qz1bca.
Import Base.
Import words.
Import panSem panProps.
Import ffi.
Import Ast GasLimit.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Submission.
Import Qz1e Qz15 Qzd Qzf Qz1d0 Qz26 Qz11c Qz11d Qz139 Qz87e Qz37a Qz8e2 Qz10f1 Qz1057 Qze73 Qz77f Qz94f Qz71c Qz0 Qz751 Qz746 Qz73f.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Qz13b3 Qz1308 Qz130b Qz12f2 Qzcf0.
Import Qz1bae.

Import Qz1bba.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz15 Qzd Qzf Qz1e Qz136 Qz96 Qz2d0 Qz12c Qz9f5 Qz9f4 Qz9f6 Qzd9f Qz312 Qz2c4 Qz1d0 Qz1dd Qz1e3 Qz9e8 Qz207 Qz206 Qz2df Qz6f Qzeb Qz70 Qz4f8 Qz36b Qzda1 Qz964 Qza0 Qz2c1 Qzc7 Qz1e2 Qzb.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qzd80.
Import Qzf15 Qz200 Qzef2 Qzeeb Qz136 Qz96 Qz2ef Qz482 Qz203 Qz206 Qz47f Qz8a Qzf16 Qza1 Qzfa Qzeec.
Import Parameters.
Import Qzf4d Qzf4f Qzf33 Qzf38 Qzf4b Qzf56 Qzf54 Qzf40 Qzf0e Qzd81.
Import Qzf57.
Import Qz310 Qz342 Qz33f Qz7ad Qzf58.
Import Qzf59.
Import Qz30f Qz248 Qz351 Qz350 Qzf5a Qz33d Qz33e Qzf5b Qz50f.
Import Qzf5c Qzf5d Qzf11 Qze73.
Import Qz47d Qz202 Qz203.
Import Qzf63 Qzf60 Qz7f8 Qz7f7 Qz7b2 Qzf61 Qz257 Qz37d.
Import Qz13b7 Qz4a9 Qz477 Qz209 Qze0d Qzf62.
Import SourceSemantics.
Import Qzf62 Qz87a Qz87e Qz46a Qz26 Qz45f Qz7ca.
Local Opaque guestAst.


Import Qz1bc5.
Import Qz1bc8 Qz1bc9 Qz26 Qz45f Qzcbd Qz1e.
Definition after_ancestor_bytes:=without_byte after_tload_bytes 64.
End Qz1bca.

Module Qz1bcb.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzd Qzf Qzb Qz2da Qz258 Qz256 Qzfa Qz9f4 Qzd9e Qz3c6 Qz136 Qz96 Qz12c Qzd9f Qzda2 Qz275 Qz2c4 Qz200 Qz206 Qz1d0 Qza0.
Open Scope N_scope.
Import Parameters.
Import Qze04 Qzd80 Qzd8c Qzdfe Qz1e Qz257 ProtectedGlobal Qz255 Qz1a0 Qz9b Qz1e3.
Import Qze74 Qz361.
Import Qzc4 Qz1e8 Qz4d6 Qzee8 Qz4d0 Qz4c7 Qz12c Qz96.
Import Qzee9 Qzeeb Qze14 Qz1e2 Qz489 Qz30f Qze0d Qze13 Qz483 Qz2ef Qz160 Qz133 Qz1dd.
Import Qzeec Qzeed Qz2e8 Qz2d0 Qz200 Qzee7 Qzeb Qz6f Qz487 Qza1.
Import Qzef3 Qzef4 Qzef0 Qzef2.
Local Opaque guest_table guestAst evaluate dispatcher.
Import Qzf15 Qz506.
Import Qzf33 Qzf34 Qzf37 Qzf0e.
Import Qzf38 Qz1bb8 Qz7a5 Qz486 Qz1930 Qz1ae5 Qzf3a.
Import Qz1bb9 Qz95 Qz192f.
Definition trap_boundary f:=division_boundary f || bool_decide(f=strlit "trap_with").
Definition trap_dispatch_check op:=opcode_effect_check trap_boundary 5 op.
Section TrapDispatch.
Context {F:Type}.
Variables start s:state 64 F.
Variables ev rec bs pl rows n bo arr tx log:word 64.
Variable builder:Qzd77.builder_region.
Variables msg fence first:word 64.
Variables a b:Qza12.table_instance.
Let P:=fun x:state 64 F=>linked_frame_state x ev rec bs pl rows n bo arr tx log builder msg fence first a b.
Hypothesis M:mapped start.
Hypothesis Root:reached Qz15.entry_call start frame_dispatch_call s.
Hypothesis Fr:frame_record ev.
Variable ws:word 64.
Hypothesis Ws:FLOOKUP(globals s)workspace_key=Some(ValWord ws).
Hypothesis Fit:w2n ws+640<=w2n bs.

Lemma trap_writer site f args:trap_boundary f=true ->calls_here site f args ->preserves_invocation frame_dispatch_call s P site f args.
Proof.
intros Check Here;apply orb_true_iff in Check as[Other|Trap];[exact(arithmetic_writer start s ev rec bs pl rows n bo arr tx log builder msg fence first a b M Root Fr ws Ws Fit site f args Other Here)|].
apply bool_decide_spec in Trap;subst f;intros x p ls rt o z Visit L En Run Flow.
pose proof(path_code _ _ (proj1 M) _ _ (reached_trans _ _ _ _ _ _ Root Visit))as C.
pose proof En as(vs & _ & Look & _);pose proof(mapped_body _ _ _ _ _ _ _ _ _ C trap_lookup Look)as ->.
destruct o as[[| | | |ret|tag ex|evt]|];try contradiction;exfalso.
- exact(trap_excludes_return _ _ _ Run).
- change(tag=strlit "EvmErr")in Flow;subst tag.
exact(primitive_evm_error_free_sound _ (primitive_evm_safe_callee_sound 1) (function_body guestFn_trap_with) ltac:(vm_compute;reflexivity) (set_locals ls(dec_clock x)) z _ C Run).
Qed.
Theorem trap_dispatch_frame (t:state 64 F) op:
trap_dispatch_check op=true ->eval s frame_opcode_fetch=Some(ValWord op) ->
scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->P s ->evaluate(frame_dispatch_call,s)=(None,t) ->P t.
Proof.
intros Check Fetch Low Gap Live Run;pose proof(path_mapped _ _ _ _ M Root)as Ms.
apply(linked_handler_frame_call s t ev rec op bs pl rows n bo arr tx log builder msg fence first a b Fetch Ms Fr Low Gap Live);[|exact Run].
intros z r Body Good.
unfold trap_dispatch_check,opcode_effect_check in Check;destruct(dispatch_route op dispatcher)as[[cost[leaf|]]|]eqn:Path;try discriminate Check.
set(en:=dispatch_entry s op)in *;assert(O:has_word en(strlit "op")op)by reflexivity.
pose proof(reached_dispatch_entry frame_dispatch_call s s t op (proj1 Ms)(reached_root _ _) Fetch Run)as Dispatch.
pose proof(reached_dispatch_route _ _ _ _ _ _ _ Path O Dispatch)as At.
destruct(dispatch_route_sound _ _ _ Path en O)as(_ & Eq & _);rewrite Eq in Body.
assert(Transport:forall x y,memory_globals y=memory_globals x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y)
by(exact(fun x y=>linked_frame_same_data x y ev rec bs pl rows n bo arr tx log builder msg fence first a b)).
refine(checked_effects_sound frame_dispatch_call s P Transport _ (checked_function_invocation _ _ P Transport trap_boundary trap_writer Ms 5) Ms leaf Check en r z At _ Body _).
- exact(linked_frame_transfer s en ev rec bs pl rows n bo arr tx log builder msg fence first a b eq_refl Live).
- destruct r as[[| | | |v|tag ex|evt]|];exact Good || contradiction.
Qed.

End TrapDispatch.
Example blobbasefee_checked:trap_dispatch_check(n2w 74)=true.
Proof. vm_compute;reflexivity. Qed.
End Qz1bcb.

Module Qz1bcc.
Import Base.
Import words.
Import panSem panProps.
Import ffi.
Import Ast GasLimit.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Submission.
Import Qz1e Qz15 Qzd Qzf Qz1d0 Qz26 Qz11c Qz11d Qz139 Qz87e Qz37a Qz8e2 Qz10f1 Qz1057 Qze73 Qz77f Qz94f Qz71c Qz0 Qz751 Qz746 Qz73f.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Qz13b3 Qz1308 Qz130b Qz12f2 Qzcf0.
Import Qz1bae.

Import Qz1bba.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz15 Qzd Qzf Qz1e Qz136 Qz96 Qz2d0 Qz12c Qz9f5 Qz9f4 Qz9f6 Qzd9f Qz312 Qz2c4 Qz1d0 Qz1dd Qz1e3 Qz9e8 Qz207 Qz206 Qz2df Qz6f Qzeb Qz70 Qz4f8 Qz36b Qzda1 Qz964 Qza0 Qz2c1 Qzc7 Qz1e2 Qzb.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qzd80.
Import Qzf15 Qz200 Qzef2 Qzeeb Qz136 Qz96 Qz2ef Qz482 Qz203 Qz206 Qz47f Qz8a Qzf16 Qza1 Qzfa Qzeec.
Import Parameters.
Import Qzf4d Qzf4f Qzf33 Qzf38 Qzf4b Qzf56 Qzf54 Qzf40 Qzf0e Qzd81.
Import Qzf57.
Import Qz310 Qz342 Qz33f Qz7ad Qzf58.
Import Qzf59.
Import Qz30f Qz248 Qz351 Qz350 Qzf5a Qz33d Qz33e Qzf5b Qz50f.
Import Qzf5c Qzf5d Qzf11 Qze73.
Import Qz47d Qz202 Qz203.
Import Qzf63 Qzf60 Qz7f8 Qz7f7 Qz7b2 Qzf61 Qz257 Qz37d.
Import Qz13b7 Qz4a9 Qz477 Qz209 Qze0d Qzf62.
Import SourceSemantics.
Import Qzf62 Qz87a Qz87e Qz46a Qz26 Qz45f Qz7ca.
Local Opaque guestAst.


Import Qz1bc5.
Import Qz1bc8 Qz1bc9 Qz26 Qz45f Qzcbd Qz1e.
Import Qz1bca Qz1bcb Qz1719.
Definition after_blob_bytes:=without_byte after_ancestor_bytes 74.
End Qz1bcc.

Module Qz1bcd.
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
Import Qzf Qzd Qz1d0 Qz1dd Qz7f7 Qz9f3 Qz427 Qz1de Qz7b2.
Import alignment.
Import Qz16dd Qz16e0 Qz3d6 Qzbfc Qzaf Qz647 Qz424 Qz422 Qz3c6.
Import Qz16e2 Qz1df Qzcba Qz1de Qz7f7 Qz9f3.
Import Qz15 Qz1d0 Qz248 Qz459 Qz1e Qz5ef Qz45e Qz45d Qz428 Qz462 Qz45c Qz45a Qz16e4 Qz102e Qz16e5 Qz351 Qz509 Qzb Qzf Qzd Qzb0 Qz9b Qz2e9 Qzc7 Qz2ef.
Import Qz11 Qz7a6 Qz8a6 Qz2be Qzff8 Qz432 Qz633 Qz5d7 Qz5d6 Qz306 Qz26 Qz45f Qz257 Qz1dd Qz1e3 Qza1 Qz348 Qz30c.
Import Qz10d5 Qz16e6 Qz7cd Qz7ca Qzff3 Qz1a0 ProtectedGlobal Qz9b0.
Import Qzce0 Qz310 Qz2ee Qz1d6.

Import Qz16ea Qzccc Qzcca Qz4c4 Qzce1 Qz30f Qz342.
Import Qz16eb Qzcdf Qz7a5 Qzcc5 Qz96.
Import Qz16e7 Qz16ed Qz16ec Qz16ee.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Qz13be Qz16ea Qzcdf Qz16eb Qz16e9.
Definition add_path:=[seq_second;binding_tail;declaration_tail;seq_second;declaration_tail;seq_second;seq_second;seq_second].
Example add_path_checked:unique_route add_path(product_tail_mark 10)(function_body guestFn_u256_addmod)(product_tail 10) /\branch_slot_route(strlit "m")add_path(function_body guestFn_u256_addmod)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem add_reached_modulus {F}(start s:state 64 F):
code start=guest_table ->reached Qz15.entry_call start(product_tail 10)s ->divisor_nonzero s(strlit "m").
Proof.
intros C At;destruct add_path_checked as(U & Slot).
destruct(recover_route _ _ _ _ _ _ U C At)as(v & V & Path).
pose proof(branch_lexical_slot _ _ _ _ _ _ _ U Slot (path_code _ _ C _ _ V) Path)as Same.
destruct Path as(q & u & [= <-] & Edge & _).
assert(Selected:evaluate(product_zero_guard,v)=(None,u))by(inversion Edge;subst;assumption).
destruct(passed_product_guard _ _ Selected)as(j & x & J & D & X).
exists j,x;split;[exact J|split;[cbn[eval]in D |- *;rewrite Same;exact D|exact X]].
Qed.
Definition division_invocation(p:prog 64):=match p with panLang.Call _ f _|DecCall _ _ f _ _=>bool_decide(f=digits_callee false)|_=>false end.
Example four_division_sites:guest_sites division_invocation Qz15.entry_call=[packed_call_site;product_tail 10;product_tail 4;product_tail 16].
Proof. vm_compute;reflexivity. Qed.
Theorem initialized_digit_operands {F}(start u:state 64 F):code start=guest_table ->
reached Qz15.entry_call start(digits_body false)u ->exists m,has_word u(strlit "m")m /\w2n m<=16 /\divisor_nonzero u(strlit "d").
Proof.
intros C R;destruct(digits_body_origin false)as(Mark & _ & Decls & Parents & _).
destruct(reached_incoming (digits_body_mark false)(fun _=>false)(fun f=>bool_decide(f=digits_callee false)) Decls Parents Qz15.entry_call start u _ C eq_refl eq_refl R Mark)
as(p & st & At & _ & [Bad|(f & args & ls & rt & Name & Call & Entry & ->)]);[discriminate Bad|].
apply bool_decide_spec in Name;subst f.
assert(Mk:division_invocation p=true)by(destruct p;cbn[calls_here]in Call;try contradiction;destruct Call as[-> _];apply bool_decide_spec;reflexivity).
pose proof(reached_selected _ _ _ _ _ C At Mk)as In;rewrite four_division_sites in In;destruct In as[<-|[<-|[<-|[<-|[]]]]].
- change(strlit "digits_divmod"=digits_callee false /\ packed_args=args)in Call;destruct Call as[_ <-].
destruct(digits_entry st(strlit "b")(n2w 8)_ ls rt (path_code _ _ C _ _ At)(reached_denominator_nonzero _ _ C At) Entry)as(_ & L & N);exists(n2w 8);split;[exact L|split;[vm_compute;discriminate|exact N]].
- destruct Call as[_ <-];destruct(digits_entry st(strlit "m")(n2w 10)_ ls rt (path_code _ _ C _ _ At)(add_reached_modulus start st C At) Entry)as(_ & L & N);exists(n2w 10);split;[exact L|split;[vm_compute;discriminate|exact N]].
- destruct Call as[_ <-];destruct(digits_entry st(strlit "m")(n2w 4)_ ls rt (path_code _ _ C _ _ At)(reached_product_modulus true start st C At) Entry)as(_ & L & N);exists(n2w 4);split;[exact L|split;[vm_compute;discriminate|exact N]].
- destruct Call as[_ <-];destruct(digits_entry st(strlit "m")(n2w 16)_ ls rt (path_code _ _ C _ _ At)(reached_product_modulus false start st C At) Entry)as(_ & L & N);exists(n2w 16);split;[exact L|split;[vm_compute;discriminate|exact N]].
Qed.
End Qz1bcd.

Module Qz1bce.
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
Import Qzf Qzd Qz1d0 Qz1dd Qz7f7 Qz9f3 Qz427 Qz1de Qz7b2.
Import alignment.
Import Qz16dd Qz16e0 Qz3d6 Qzbfc Qzaf Qz647 Qz424 Qz422 Qz3c6.
Import Qz16e2 Qz1df Qzcba Qz1de Qz7f7 Qz9f3.
Import Qz15 Qz1d0 Qz248 Qz459 Qz1e Qz5ef Qz45e Qz45d Qz428 Qz462 Qz45c Qz45a Qz16e4 Qz102e Qz16e5 Qz351 Qz509 Qzb Qzf Qzd Qzb0 Qz9b Qz2e9 Qzc7 Qz2ef.
Import Qz11 Qz7a6 Qz8a6 Qz2be Qzff8 Qz432 Qz633 Qz5d7 Qz5d6 Qz306 Qz26 Qz45f Qz257 Qz1dd Qz1e3 Qza1 Qz348 Qz30c.
Import Qz10d5 Qz16e6 Qz7cd Qz7ca Qzff3 Qz1a0 ProtectedGlobal Qz9b0.
Import Qzce0 Qz310 Qz2ee Qz1d6.

Import Qz16ea Qzccc Qzcca Qz4c4 Qzce1 Qz30f Qz342.
Import Qz16eb Qzcdf Qz7a5 Qzcc5 Qz96.
Import Qz16e7 Qz16ed Qz16ec Qz16ee.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Qz16ef Qz16f0 Qz1bcd Qz1bb6 Qz7a5 Qz2ee Qzccb Qzcca.

Definition add_store de dv:=add_mark add_high_one(panLang.Store de dv)||add_mark add_high_zero(panLang.Store de dv).
Example add_body_checked:effect_body loop_control add_store(returning_tree product_writer 12)(function_body guestFn_u256_addmod)=true.
Proof. vm_compute;reflexivity. Qed.
Example high_add_sites k:guest_sites(add_mark(if k:bool then add_high_one else add_high_zero))Qz15.entry_call=[add_site_body(if k then add_high_one else add_high_zero)].
Proof. destruct k;vm_compute;reflexivity. Qed.
Lemma add_high_word {F} k(start s t:state 64 F)ws addr r:
let site:=add_site_body(if k:bool then add_high_one else add_high_zero)in
code start=guest_table ->reached Qz15.entry_call start site s ->FLOOKUP(globals s)workspace_key=Some(ValWord ws) ->
w2n ws+640<=w2n addr ->evaluate(site,s)=(r,t) ->memory t addr=memory s addr.
Proof.
intros site C At W Bound Run.
pose proof(add_site_pointer _ start s ws C At W)as U.
set(off:=if k then 64 else 72);set(v:=if k then 1 else 0).
assert(Shape:site=panLang.Store(Op asm.Add[Var Local(strlit "u");Const(n2w off)])(Const(n2w v)))by(destruct k;reflexivity);rewrite Shape in Run.
assert(Ad:eval s (Op asm.Add[Var Local(strlit "u");Const(n2w off)])=Some(ValWord((ws+n2w 424)+n2w off)%w)).
{ apply(fixed_address (strlit "u") _ off s _);[destruct k;reflexivity|exact U]. }
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite Ad in Run;cbn[eval ValWord flatten mem_stores]in Run;unfold mem_store in Run.
destruct(classical_dec _)in Run;[injection Run as <- <-|injection Run as <- <-;reflexivity].
cbn[set_memory memory];rewrite combin.APPLY_UPDATE_THM;destruct(decide _)as[Eq|Ne];[|reflexivity].
exfalso;apply(f_equal w2n)in Eq;assert(S:off<=72)by(destruct k;vm_compute;discriminate);pose proof(w2n_lt addr);rewrite !frame_slot_offset in Eq by(rewrite ?frame_slot_offset by lia;lia);lia.
Qed.
End Qz1bce.

Module Qz1bcf.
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
Import Qzf Qzd Qz1d0 Qz1dd Qz7f7 Qz9f3 Qz427 Qz1de Qz7b2.
Import alignment.
Import Qz16dd Qz16e0 Qz3d6 Qzbfc Qzaf Qz647 Qz424 Qz422 Qz3c6.
Import Qz16e2 Qz1df Qzcba Qz1de Qz7f7 Qz9f3.
Import Qz15 Qz1d0 Qz248 Qz459 Qz1e Qz5ef Qz45e Qz45d Qz428 Qz462 Qz45c Qz45a Qz16e4 Qz102e Qz16e5 Qz351 Qz509 Qzb Qzf Qzd Qzb0 Qz9b Qz2e9 Qzc7 Qz2ef.
Import Qz11 Qz7a6 Qz8a6 Qz2be Qzff8 Qz432 Qz633 Qz5d7 Qz5d6 Qz306 Qz26 Qz45f Qz257 Qz1dd Qz1e3 Qza1 Qz348 Qz30c.
Import Qz10d5 Qz16e6 Qz7cd Qz7ca Qzff3 Qz1a0 ProtectedGlobal Qz9b0.
Import Qzce0 Qz310 Qz2ee Qz1d6.

Import Qz16ea Qzccc Qzcca Qz4c4 Qzce1 Qz30f Qz342.
Import Qz16eb Qzcdf Qz7a5 Qzcc5 Qz96.
Import Qz16e7 Qz16ed Qz16ec Qz16ee.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Qz16ef Qz1bce Qz16f0 Qz1bcd Qz1bb6 Qz7a5 Qz2ee Qzccb Qzcca.
Theorem global_division_count {F}(en u:state 64 F):code en=guest_table ->
reached Qz15.entry_call en Qz2ee.scan_body u ->exists buf m,has_word u(strlit "u")buf /\has_word u(strlit "m")m /\w2n m<=16.
Proof.
intros C R;destruct(digits_body_origin false)as(Mark & _ & Decls & Parents & _).
destruct(reached_incoming (digits_body_mark false)(fun _=>false)(fun f=>bool_decide(f=digits_callee false)) Decls Parents _ en u _ C
(ltac:(reflexivity):excludes_site(disallowed_parent(digits_body_mark false)(fun _=>false))(fun _=>true)Qz15.entry_call=true) ltac:(reflexivity) R Mark)
as(p & st & At & _ & [Bad|(f & args & ls & rt & Name & Call & (vs & Args & Lookup & _) & ->)]);[discriminate Bad|].
apply bool_decide_spec in Name;subst f.
destruct digit_counts_checked as(All & Root);pose proof(excluded_reach _ _ All Qz15.entry_call _ _ _ C ltac:(reflexivity) At)as Good.
assert(Count:supported_digit_count args=true).
{ destruct p;cbn[calls_here]in Call;try contradiction;destruct Call as[-> ->];
change(negb(supported_digit_count args)=false)in Good;now apply negb_false_iff in Good. }
destruct(supported_digit_arguments st args vs Count Args)as(inp & m & d & -> & Cap).
assert(Fn:FLOOKUP guest_table(strlit "digits_divmod")=Some(scan_params,(Qz2ee.scan_body,Comb[One;One;One;One])))by(vm_compute;reflexivity).
rewrite(path_code _ _ C _ _ At)in Lookup.
destruct(digit_input_lookup _ _ _ _ _ _ _ _ Fn Lookup)as(buf & U & L).
exists buf,m;exact(conj U(conj L Cap)).
Qed.
Local Abbreviation add_body:=(function_body guestFn_u256_addmod).
Theorem reached_addmod_word {F}(start en z:state 64 F) ws a rv:
mapped start ->reached Qz15.entry_call start add_body en ->
FLOOKUP(globals en)workspace_key=Some(ValWord ws) ->w2n ws+640<=w2n a ->
evaluate(add_body,en)=(Some(panSem.Return rv),z) ->memory z a=memory en a.
Proof.
intros M Root W Bound Run;pose proof(path_mapped _ _ _ _ M Root)as Me.
assert(Visit:forall p u,reached add_body en p u ->reached Qz15.entry_call start p u)by(intros;eapply reached_trans;eassumption).
assert(Workspace:forall p u,reached add_body en p u ->FLOOKUP(globals u)workspace_key=Some(ValWord ws)).
{ intros p u At;rewrite(proj2(reached_keeps_key _ _ workspace_table_checked _ _ _ _ (proj1 Me) (eq_refl:keeps_key workspace_key post_workspace_function add_body=true) At));exact W. }
assert(Front:returning_cell_calls add_body en a product_writer).
{ intros f vs pc ls rt Ok Look u t v At Body;apply orb_true_iff in Ok as[P|D].
- apply bool_decide_spec in P;subst f;lookup_merge_table_body Look (function_body guestFn_u256_to_digits).
destruct(initialized_pack_operand start u ws (proj1 M) (Visit _ _ At) (Workspace _ _ At) ltac:(pose proof(w2n_lt a);lia))as(p & Ptr & Fit).
apply(fixed_stores_sound _ _ _ digit_offsets u t p a (Some(panSem.Return v)) Ptr);[|exact Body].
intros off K Eq;assert(S:off<=56)by(simpl in K;intuition lia).
apply(f_equal w2n)in Eq;rewrite frame_slot_offset in Eq by(pose proof(w2n_lt a);lia);lia.
- apply orb_true_iff in D as[D|Trap];[|apply bool_decide_spec in Trap;subst f;lookup_merge_table_body Look (function_body guestFn_trap_with);exact(f_equal(fun mem=>mem a)(trap_memory u t _ Body))].
apply bool_decide_spec in D;subst f;lookup_merge_table_body Look (function_body guestFn_digits_divmod).
destruct(global_division_count start u (proj1 M)(Visit _ _ At))as(buf & len & U & _).
destruct(initialized_digit_operands start u (proj1 M)(Visit _ _ At))as(m & L & Cap & N).
exact(packed_product_preserves_word u t ws buf m a v (path_mapped _ _ _ _ Me At) (Workspace _ _ At) U L N Cap Bound Body). }
refine(checked_normal_effect_body _ en a (proj1 Me) loop_control add_store
(returning_tree product_writer 12)(returning_tree_sound _ _ en a (proj1 Me) Front 12)(loop_control_cell _ en a)
_ _ add_body_checked _ _ _ (reached_root _ _) Run Logic.I).
intros de dv Check u t r At E Good.
apply orb_true_iff in Check as[One|Zero].
- pose proof(reached_selected _ _ _ _ _ (proj1 M) (Visit _ _ At) One)as In;rewrite(high_add_sites true)in In;destruct In as[Eq|[]].
pose proof(Workspace _ _ At)as Wu;pose proof(Visit _ _ At)as Full;rewrite <-Eq in E,Full;exact(add_high_word true start u t ws a r (proj1 M) Full Wu Bound E).
- pose proof(reached_selected _ _ _ _ _ (proj1 M) (Visit _ _ At) Zero)as In;rewrite(high_add_sites false)in In;destruct In as[Eq|[]].
pose proof(Workspace _ _ At)as Wu;pose proof(Visit _ _ At)as Full;rewrite <-Eq in E,Full;exact(add_high_word false start u t ws a r (proj1 M) Full Wu Bound E).
Qed.
End Qz1bcf.

Module Qz1bd0.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzd Qzf Qzb Qz2da Qz258 Qz256 Qzfa Qz9f4 Qzd9e Qz3c6 Qz136 Qz96 Qz12c Qzd9f Qzda2 Qz275 Qz2c4 Qz200 Qz206 Qz1d0 Qza0.
Open Scope N_scope.
Import Parameters.
Import Qze04 Qzd80 Qzd8c Qzdfe Qz1e Qz257 ProtectedGlobal Qz255 Qz1a0 Qz9b Qz1e3.
Import Qze74 Qz361.
Import Qzc4 Qz1e8 Qz4d6 Qzee8 Qz4d0 Qz4c7 Qz12c Qz96.
Import Qzee9 Qzeeb Qze14 Qz1e2 Qz489 Qz30f Qze0d Qze13 Qz483 Qz2ef Qz160 Qz133 Qz1dd.
Import Qzeec Qzeed Qz2e8 Qz2d0 Qz200 Qzee7 Qzeb Qz6f Qz487 Qza1.
Import Qzef3 Qzef4 Qzef0 Qzef2.
Local Opaque guest_table guestAst evaluate dispatcher.
Import Qzf15 Qz506.
Import Qzf33 Qzf34 Qzf37 Qzf0e.
Import Qzf38 Qz1bb8 Qz7a5 Qz486 Qz1930 Qz1ae5 Qzf3a.
Import Qz1bb9 Qz95 Qz192f.
Import Qz1bcf.
Import Qz1bb7.
Definition addmod_boundary f:=stack_effect f || bool_decide(f=strlit "u256_addmod").
Definition addmod_dispatch_check op:=opcode_effect_check addmod_boundary 5 op.
Section AddmodDispatch.
Context {F:Type}.
Variables start s:state 64 F.
Variables ev rec bs pl rows n bo arr tx log:word 64.
Variable builder:Qzd77.builder_region.
Variables msg fence first:word 64.
Variables a b:Qza12.table_instance.
Let P:=fun x:state 64 F=>linked_frame_state x ev rec bs pl rows n bo arr tx log builder msg fence first a b.
Hypothesis M:mapped start.
Hypothesis Root:reached Qz15.entry_call start frame_dispatch_call s.
Hypothesis Fr:frame_record ev.
Variable ws:word 64.
Hypothesis Ws:FLOOKUP(globals s)workspace_key=Some(ValWord ws).
Hypothesis Fit:w2n ws+640<=w2n bs.

Lemma addmod_writer site f args:addmod_boundary f=true ->calls_here site f args ->preserves_invocation frame_dispatch_call s P site f args.
Proof.
intros Check Here;apply orb_true_iff in Check as[Other|Trap];[exact(arithmetic_stack_writer start s ev rec bs pl rows n bo arr tx log builder msg fence first a b M Root Fr site f args Other Here)|].
apply bool_decide_spec in Trap;subst f;intros x p ls rt o z Visit L En Run Flow.
pose proof(path_code _ _ (proj1 M) _ _ (reached_trans _ _ _ _ _ _ Root Visit))as C.
assert(Fn:FLOOKUP guest_table(strlit "u256_addmod")=Some([(strlit "a",Comb[One;One;One;One]);(strlit "b",Comb[One;One;One;One]);(strlit "m",Comb[One;One;One;One])],(function_body guestFn_u256_addmod,Comb[One;One;One;One])))by(vm_compute;reflexivity).
pose proof En as(vs & _ & Look & _);pose proof(mapped_body _ _ _ _ _ _ _ _ _ C Fn Look)as ->.
set(en:=set_locals ls(dec_clock x))in *.
assert(At:reached frame_dispatch_call s (function_body guestFn_u256_addmod)en)by(eapply reached_child;[exact Visit|destruct site;cbn[calls_here]in Here;try contradiction;destruct Here as[-> ->];eapply called_run || eapply bound_run;exact En]).
assert(We:FLOOKUP(globals en)workspace_key=Some(ValWord ws))by(rewrite(proj2(reached_keeps_key _ _ workspace_table_checked _ _ _ _ (path_code _ _ (proj1 M) _ _ Root) (eq_refl:keeps_key workspace_key post_workspace_function frame_dispatch_call=true) At));exact Ws).
assert(Gl:globals z=globals en)by(apply fmap_eq_flookup;intro key;exact(full_globals_sound key _ (preserves_key_sound key 8)(function_body guestFn_u256_addmod) ltac:(vm_compute;reflexivity) en z o C Run)).
pose proof(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
apply(linked_below_block_frame en z ev rec _ _ _ _ _ _ _ _ _ _ _ _ a b Fr Gl Dom Byte);[|exact(linked_frame_transfer x en ev rec _ _ _ _ _ _ _ _ _ _ _ _ a b eq_refl L)].
intros addr Above;destruct o as[[| | | |ret|tag ex|evt]|];try contradiction.
- exact(reached_addmod_word start en z ws addr ret M (reached_trans _ _ _ _ _ _ Root At) We ltac:(lia) Run).
- change(tag=strlit "EvmErr")in Flow;subst tag.
exfalso;exact(primitive_evm_error_free_sound _ (primitive_evm_safe_callee_sound 14) (function_body guestFn_u256_addmod) ltac:(vm_compute;reflexivity) en z _ C Run).
Qed.
Theorem addmod_dispatch_frame (t:state 64 F) op:
addmod_dispatch_check op=true ->eval s frame_opcode_fetch=Some(ValWord op) ->
scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->P s ->evaluate(frame_dispatch_call,s)=(None,t) ->P t.
Proof.
intros Check Fetch Low Gap Live Run;pose proof(path_mapped _ _ _ _ M Root)as Ms.
apply(linked_handler_frame_call s t ev rec op bs pl rows n bo arr tx log builder msg fence first a b Fetch Ms Fr Low Gap Live);[|exact Run].
intros z r Body Good.
unfold addmod_dispatch_check,opcode_effect_check in Check;destruct(dispatch_route op dispatcher)as[[cost[leaf|]]|]eqn:Path;try discriminate Check.
set(en:=dispatch_entry s op)in *;assert(O:has_word en(strlit "op")op)by reflexivity.
pose proof(reached_dispatch_entry frame_dispatch_call s s t op (proj1 Ms)(reached_root _ _) Fetch Run)as Dispatch.
pose proof(reached_dispatch_route _ _ _ _ _ _ _ Path O Dispatch)as At.
destruct(dispatch_route_sound _ _ _ Path en O)as(_ & Eq & _);rewrite Eq in Body.
assert(Transport:forall x y,memory_globals y=memory_globals x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y)
by(exact(fun x y=>linked_frame_same_data x y ev rec bs pl rows n bo arr tx log builder msg fence first a b)).
refine(checked_effects_sound frame_dispatch_call s P Transport _ (checked_function_invocation _ _ P Transport addmod_boundary addmod_writer Ms 5) Ms leaf Check en r z At _ Body _).
- exact(linked_frame_transfer s en ev rec bs pl rows n bo arr tx log builder msg fence first a b eq_refl Live).
- destruct r as[[| | | |v|tag ex|evt]|];exact Good || contradiction.
Qed.

End AddmodDispatch.
Example addmod_byte_checked:addmod_dispatch_check(n2w 8)=true.
Proof. vm_compute;reflexivity. Qed.
End Qz1bd0.

Module Qz1bd1.
Import Base.
Import words.
Import panSem panProps.
Import ffi.
Import Ast GasLimit.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Submission.
Import Qz1e Qz15 Qzd Qzf Qz1d0 Qz26 Qz11c Qz11d Qz139 Qz87e Qz37a Qz8e2 Qz10f1 Qz1057 Qze73 Qz77f Qz94f Qz71c Qz0 Qz751 Qz746 Qz73f.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Qz13b3 Qz1308 Qz130b Qz12f2 Qzcf0.
Import Qz1bae.

Import Qz1bba.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz15 Qzd Qzf Qz1e Qz136 Qz96 Qz2d0 Qz12c Qz9f5 Qz9f4 Qz9f6 Qzd9f Qz312 Qz2c4 Qz1d0 Qz1dd Qz1e3 Qz9e8 Qz207 Qz206 Qz2df Qz6f Qzeb Qz70 Qz4f8 Qz36b Qzda1 Qz964 Qza0 Qz2c1 Qzc7 Qz1e2 Qzb.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qzd80.
Import Qzf15 Qz200 Qzef2 Qzeeb Qz136 Qz96 Qz2ef Qz482 Qz203 Qz206 Qz47f Qz8a Qzf16 Qza1 Qzfa Qzeec.
Import Parameters.
Import Qzf4d Qzf4f Qzf33 Qzf38 Qzf4b Qzf56 Qzf54 Qzf40 Qzf0e Qzd81.
Import Qzf57.
Import Qz310 Qz342 Qz33f Qz7ad Qzf58.
Import Qzf59.
Import Qz30f Qz248 Qz351 Qz350 Qzf5a Qz33d Qz33e Qzf5b Qz50f.
Import Qzf5c Qzf5d Qzf11 Qze73.
Import Qz47d Qz202 Qz203.
Import Qzf63 Qzf60 Qz7f8 Qz7f7 Qz7b2 Qzf61 Qz257 Qz37d.
Import Qz13b7 Qz4a9 Qz477 Qz209 Qze0d Qzf62.
Import SourceSemantics.
Import Qzf62 Qz87a Qz87e Qz46a Qz26 Qz45f Qz7ca.
Local Opaque guestAst.


Import Qz1bc5.
Import Qz1bc8 Qz1bc9 Qz26 Qz45f Qzcbd Qz1e.
Import Qz1bca Qz1bcb Qz1719.
Import Qz1bcc Qz1bd0.
Definition after_addmod_bytes:=without_byte after_blob_bytes 8.
End Qz1bd1.

Module Qz1bd2.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qz9b Qzb0 Qzf Qzb.
Open Scope N_scope.
Import panLang.
Import Qz381 Qzff Qz99 Qz9a Qz2e9 Qz382 Qzed Qz1e.
Import Qzd.
Import Qz383 Qz8a Qz100 Qz159 Qzf2.
Import Qz384 Qz385 Qz1d0 Qz3b6 Qzf5 Qz2ff Qz2f3 Qzf3 Qz2f4 Qz21f Qz6f Qzf6.
Local Opaque evaluate.
Import Qz343 Qzc7 Qz250.
Import Ast.
Import Qz128 Qz137 Qz3de.
Import lemmas.
Import Qz8e.
Import alist.
Import panProps.
Import Qzb1 Qz3ab Qz3b2 Qz9d Qzb2 Qzc.
Import asm.
Import Qz3df Qzc4 Qz9c Qz136 Qzd5.
Import Qz3e0 Qz3e1.
Import Qz163 Qz22 Qz11 Qzf2 Qz76 Qz2c0 Qz3d6 Qza1 Qz32d.
Import Qzb4 Qz96.
Import Qz112 Qz3e4 Qzf0 Qz3e3.
Import Parameters.
Import Qz3e5 Qz3e7 Qz3e6 Qz3e8 Qz3e9.
Import Qz3ea.
Local Opaque guest_table.
Import Qz3eb Qz3ec Qz3ed.
Import Qz3ee.
Local Opaque guest_table.
Import Qz3ef ProtectedGlobal Qz3f0 Qz3aa Qz258.
Import Qz3f1 Qz3f4 Qzcb.
Import Qz3f6 Qz3f5 Qz3f7 Qz3f8 Qz1d1 Qz332 Qz32c Qzaf.
Import Qz3f9 Qz452 Qz455 Qz456.
Import Qz457 Qz458 Qz41f Qz44f.
Import Qz248 Qz459 Qz45e Qz45d Qz428 Qz45c Qz45a Qz15 Qz462 Qz26 Qz45f.
Import Qz306 Qz307 Qz308.
Import Qz463 Qz30f Qz309 Qz30a.
Import Qz1e3 Qz465 Qz466 Qz468 Qz469 Qz336 Qz317 Qz313 Qz25e Qz2e9 Qz259 Qz257.
Import Qz46a Qz46b Qz46f Qz46c Qz30c Qz464.
Import Qz1dd Qz206 Qz207.
Import Qz7cc Qz7ca Qz7aa Qz7ad.
Import Qz7cd Qz87a Qz87e Qz1e2 Qz3d5.
Import Qzfaa.
Definition expansion_entry_observer(p:prog 64):=match p with Seq(If(Cmp _ (Var Local x)(panLang.Const _)) _ _) _=>bool_decide(x=strlit "expand_by")|_=>false end.
Example expansion_external:forallb(excluded_entry expansion_entry_observer arena_family)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Example expansion_after_entry:forallb(excluded_entry expansion_entry_observer init_only)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Theorem expansion_entry_arenas {F}(start u:state 64 F):mapped start ->base_addr start=n2w sourceBase ->
checked_live_saved_pairs start ->reached Qz15.entry_call start expand_body u ->guest_arenas u.
Proof.
intros M B Saved Site;destruct(checked_pair_order _ M B (live_saved_pairs_sound _ (proj1 M) Saved)) as(Standalone & Pairs).
refine(paired_source_arena expansion_entry_observer start u expand_body 0 expansion_external expansion_after_entry eq_refl eq_refl _ _ _ M B Standalone Pairs eq_refl Site (N.le_0_l _)).
- vm_compute;reflexivity.
- destruct tag;reflexivity.
- intros tag tail;destruct tag;reflexivity.
Qed.
End Qz1bd2.

Module Qz1bd3.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzf Qzd Qz1d0 Qz1dd Qzb.
Open Scope N_scope.
Import Qz305.
Import Qz8e.
Import Qz306.
Import asm.
Import Qz314 Qz1ee.
Import Qz315 Qz309.
Import Qz316.
Import Qz336 Qz337 Qz338.
Import Qz339 Qz30f Qz313.
Import Qz33b Qz82 Qz8a Qz12c.
Import Qz33c Qz1d6 Qz1e2.
Import Qz33d Qzc4.
Import Qz248.
Import Qz1bd2 Qzfbb Qzfb4 Qzfaa Qz2da Qz15.
Definition other_expansion_call f:=negb(bool_decide(f=strlit "extend_memory")).
Definition outside_expansion:=excludes_site expansion_entry_observer other_expansion_call.
Definition expansion_owner d:=member_name cm_roots(fst d) ||excluded_entry expansion_entry_observer other_expansion_call d.
Example expansion_owners_checked:forallb expansion_owner(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Definition priced_expansion_body b:=exists f ps sh,List.In f cm_roots /\FLOOKUP guest_table f=Some(ps,(b,sh)).
Lemma expansion_table_safe (fs:list(funname*(list(varname*shape)*(prog 64*shape)))) f ps b sh:
forallb expansion_owner fs=true ->FLOOKUP(FUPDATE_LIST FEMPTY fs)f=Some(ps,(b,sh)) ->
member_name cm_roots f=false ->other_expansion_call f=true ->outside_expansion b=true.
Proof.
intros Checked D Root Allowed;rewrite FLOOKUP_FUPDATE_LIST in D.
destruct(ALOOKUP _ _)as[v|]eqn:V;[|discriminate];injection D as ->.
apply ALOOKUP_In in V;apply List.in_rev in V;rewrite forallb_forall in Checked;specialize(Checked _ V).
unfold expansion_owner,excluded_entry in Checked;cbn[fst snd]in Checked;rewrite Root,Allowed in Checked;exact Checked.
Qed.
Local Opaque guestAst.
Lemma expansion_owner_entry {F}(s:state 64 F) f args b ls rt:
code s=guest_table ->Qz1d0.entry_call s f args b ls rt ->other_expansion_call f=true ->
outside_expansion b=true \/priced_expansion_body b.
Proof.
intros C(vs & _ & L & _) Allowed;unfold lookup_code in L;rewrite C in L.
destruct(FLOOKUP guest_table f)as[[ps[q sh]]|]eqn:D;[|discriminate L];destruct(_ && _)%bool in L;[injection L as -> _ _|discriminate L].
destruct(member_name cm_roots f)eqn:Root;[right;exists f,ps,sh;split;[now apply member_name_in|exact D]|left].
exact(expansion_table_safe (functions guestAst) f ps b sh expansion_owners_checked D Root Allowed).
Qed.
Lemma outside_expansion_step {F} p(s:state 64 F)q u:code s=guest_table ->child_run p s q u ->
outside_expansion p=true ->outside_expansion q=true \/priced_expansion_body q.
Proof.
intros C Edge;destruct Edge;unfold outside_expansion;cbn[excludes_site];intros Q;apply andb_true_iff in Q as[_ Q];try solve[left;exact Q].
- apply andb_true_iff in Q;tauto.
- apply andb_true_iff in Q;tauto.
- apply andb_true_iff in Q;destruct(negb _);tauto.
- apply(expansion_owner_entry _ _ _ _ _ _ C H);destruct kind as[[dst [hd|]]|];try exact Q;destruct hd as[k [sh z]];apply andb_true_iff in Q;tauto.
- apply(expansion_owner_entry _ _ _ _ _ _ C H);apply andb_true_iff in Q;tauto.
- apply andb_true_iff in Q;tauto.
- apply andb_true_iff in Q;tauto.
Qed.
Theorem initialized_expansion_request {F}(start u:state 64 F):code start=guest_table ->
reached Qz15.entry_call start expand_body u ->bounded_request u.
Proof.
intros C Hit.
assert(Paths:forall p s,reached Qz15.entry_call start p s ->
outside_expansion p=true \/exists body en,priced_expansion_body body /\reached Qz15.entry_call start body en /\reached body en p s).
{ intros p s Site;induction Site as[|p s q t Site [Outside|(b & en & Price & At & Path)] Edge];[left;reflexivity| |].
- destruct(outside_expansion_step _ _ _ _ (path_code _ _ C _ _ Site) Edge Outside)as[H|H];[now left|right;exists q,t;split;[exact H|split;[eapply reached_child;eassumption|apply reached_root]]].
- right;exists b,en;split;[exact Price|split;[exact At|eapply reached_child;eassumption]]. }
destruct(Paths _ _ Hit)as[Bad|(b & en & (f & ps & sh & In & Fn) & At & Path)];[discriminate Bad|].
exact(cm_request_bound f ps b sh en u In Fn (path_code _ _ C _ _ At) Path).
Qed.
End Qz1bd3.

Module Qz1bd4.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzd Qzf Qzb Qz2da Qz258 Qz256 Qzfa Qz9f4 Qzd9e Qz3c6 Qz136 Qz96 Qz12c Qzd9f Qzda2 Qz275 Qz2c4 Qz200 Qz206 Qz1d0 Qza0.
Open Scope N_scope.
Import Parameters.
Import Qze04 Qzd80 Qzd8c Qzdfe Qz1e Qz257 ProtectedGlobal Qz255 Qz1a0 Qz9b Qz1e3.
Import Qze74 Qz361.
Import Qzc4 Qz1e8 Qz4d6 Qzee8 Qz4d0 Qz4c7 Qz12c Qz96.
Import Qzee9 Qzeeb Qze14 Qz1e2 Qz489 Qz30f Qze0d Qze13 Qz483 Qz2ef Qz160 Qz133 Qz1dd.
Import Qzeec Qzeed Qz2e8 Qz2d0 Qz200 Qzee7 Qzeb Qz6f Qz487 Qza1.
Import Qzef3 Qzef4 Qzef0 Qzef2.
Local Opaque guest_table guestAst evaluate dispatcher.
Import Qzf15 Qz506.
Import Qzf33 Qzf34 Qzf37 Qzf0e.
Import Qzf38 Qz1bb8 Qz7a5 Qz486 Qz1930 Qz1ae5 Qzf3a.
Import Qz1bb9 Qz95 Qz192f.
Import asm.
Import Qz1bcb.
Lemma zero_expansion_frame {F}(s t:state 64 F)r:
has_word s(strlit "expand_by")(n2w 0) ->evaluate(function_body guestFn_extend_memory,s)=(r,t) ->
state_frame t=state_frame s.
Proof.
intros Zero Run;rewrite evaluate_eqn in Run;cbn[function_body guestFn_extend_memory body evaluate_body]in Run;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in Run;cbn[evaluate_body eval]in Run.
unfold has_word in Zero;rewrite Zero in Run;change(word_cmp Equal (n2w 0)(n2w 0:word 64))with true in Run;cbn[ValWord]in Run.
change(bool_decide(n2w 1=n2w 0:>word 64))with false in Run;cbn iota in Run.
rewrite(evaluate_eqn(panLang.Return _))in Run;cbn[evaluate_body eval]in Run;destruct(_<=?_)in Run;injection Run as <- <-;reflexivity.
Qed.
Definition memory_boundary f:=trap_boundary f || bool_decide(f=strlit "extend_memory").


Section MemoryDispatch.
Context {F:Type}.
Variables start s:state 64 F.
Variables ev rec bs pl rows n bo arr tx log:word 64.
Variable builder:Qzd77.builder_region.
Variables msg fence first:word 64.
Variables a b:Qza12.table_instance.
Let P:=fun x:state 64 F=>linked_frame_state x ev rec bs pl rows n bo arr tx log builder msg fence first a b.
Hypothesis M:mapped start.
Hypothesis Root:reached Qz15.entry_call start frame_dispatch_call s.
Hypothesis Fr:frame_record ev.
Variable ws:word 64.
Hypothesis Ws:FLOOKUP(globals s)workspace_key=Some(ValWord ws).
Hypothesis Fit:w2n ws+640<=w2n bs.

Hypothesis Grow:forall u z r,reached frame_dispatch_call s (function_body guestFn_extend_memory) u ->
~has_word u(strlit "expand_by")(n2w 0) ->P u ->evaluate(function_body guestFn_extend_memory,u)=(r,z) ->finish_or_error r ->P z.





End MemoryDispatch.
End Qz1bd4.

Module Qz1bd5.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzd Qzf Qzb Qz2da Qz258 Qz256 Qzfa Qz9f4 Qzd9e Qz3c6 Qz136 Qz96 Qz12c Qzd9f Qzda2 Qz275 Qz2c4 Qz200 Qz206 Qz1d0 Qza0.
Open Scope N_scope.
Import Parameters.
Import Qze04 Qzd80 Qzd8c Qzdfe Qz1e Qz257 ProtectedGlobal Qz255 Qz1a0 Qz9b Qz1e3.
Import Qze74 Qz361.
Import Qzc4 Qz1e8 Qz4d6 Qzee8 Qz4d0 Qz4c7 Qz12c Qz96.
Import Qzee9 Qzeeb Qze14 Qz1e2 Qz489 Qz30f Qze0d Qze13 Qz483 Qz2ef Qz160 Qz133 Qz1dd.
Import Qzeec Qzeed Qz2e8 Qz2d0 Qz200 Qzee7 Qzeb Qz6f Qz487 Qza1.
Import Qzef3 Qzef4 Qzef0 Qzef2.
Local Opaque guest_table guestAst evaluate dispatcher.
Import Qzf15 Qz506.
Import Qzf33 Qzf34 Qzf37 Qzf0e.
Import Qzf38 Qz1bb8 Qz7a5 Qz486 Qz1930 Qz1ae5 Qzf3a.
Import Qz1bb9 Qz95 Qz192f.
Import asm.
Import Qz1bcb.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzd Qzf Qzb Qz2da Qz258 Qz256 Qzfa Qz9f4 Qzd9e Qz3c6 Qz136 Qz96 Qz12c Qzd9f Qzda2 Qz275 Qz2c4 Qz200 Qz206 Qz1d0 Qza0.
Open Scope N_scope.
Import Parameters.
Import Qze04 Qzd80 Qzd8c Qzdfe Qz1e Qz257 ProtectedGlobal Qz255 Qz1a0 Qz9b Qz1e3.
Import Qze74 Qz361.
Import Qzc4 Qz1e8 Qz4d6 Qzee8 Qz4d0 Qz4c7 Qz12c Qz96.
Import Qzee9 Qzeeb Qze14 Qz1e2 Qz489 Qz30f Qze0d Qze13 Qz483 Qz2ef Qz160 Qz133 Qz1dd.
Import Qzeec Qzeed Qz2e8 Qz2d0 Qz200 Qzee7 Qzeb Qz6f Qz487 Qza1.
Import Qzef3 Qzef4 Qzef0 Qzef2.
Local Opaque guest_table guestAst evaluate dispatcher.
Import Qzf0d.
Import Qzf33 Qzf39 Qzf38 Qzf0e.

Import Qz1bd4 Qzfc5 Qzaf Qz2ce Qz769 Qz1bcb Qz192f Qz1bb9 Qz486 Qz1ae5.


Section GrowingDispatch.
Context {F:Type}.
Variables start s:state 64 F.
Variables ev rec bs pl rows n bo arr tx log:word 64.
Variable builder:Qzd77.builder_region.
Variables msg fence first:word 64.
Let P:=fun x:state 64 F=>exists a b,linked_frame_state x ev rec bs pl rows n bo arr tx log builder msg fence first a b.
Hypothesis M:mapped start.
Hypothesis Root:reached Qz15.entry_call start frame_dispatch_call s.
Hypothesis Fr:frame_record ev.
Hypothesis Gap:w2n rec+104<=w2n ev.
Variable ws:word 64.
Hypothesis Ws:FLOOKUP(globals s)workspace_key=Some(ValWord ws).
Hypothesis Fit:w2n ws+640<=w2n bs.

Hypothesis Geometry:forall u,reached frame_dispatch_call s (function_body guestFn_extend_memory) u ->
~has_word u(strlit "expand_by")(n2w 0) ->P u ->
guest_arenas u /\Qz2ce.child_arena u rec /\placed_frame_buffer u ev /\
exists amount,has_word u(strlit "expand_by")amount /\w2n(load_table(memory u)ev 32)+w2n amount+1024<dimword 64.





End GrowingDispatch.
End Qz1bd5.

Module Qz1bd6.
Import Base.
Import words.
Import panSem panProps.
Import ffi.
Import Ast GasLimit.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Submission.
Import Qz1e Qz15 Qzd Qzf Qz1d0 Qz26 Qz11c Qz11d Qz139 Qz87e Qz37a Qz8e2 Qz10f1 Qz1057 Qze73 Qz77f Qz94f Qz71c Qz0 Qz751 Qz746 Qz73f.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Qz13b3 Qz1308 Qz130b Qz12f2 Qzcf0.
Import Qz1bae.

Import Qz1bba.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz15 Qzd Qzf Qz1e Qz136 Qz96 Qz2d0 Qz12c Qz9f5 Qz9f4 Qz9f6 Qzd9f Qz312 Qz2c4 Qz1d0 Qz1dd Qz1e3 Qz9e8 Qz207 Qz206 Qz2df Qz6f Qzeb Qz70 Qz4f8 Qz36b Qzda1 Qz964 Qza0 Qz2c1 Qzc7 Qz1e2 Qzb.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qzd80.
Import Qzf15 Qz200 Qzef2 Qzeeb Qz136 Qz96 Qz2ef Qz482 Qz203 Qz206 Qz47f Qz8a Qzf16 Qza1 Qzfa Qzeec.
Import Parameters.
Import Qzf4d Qzf4f Qzf33 Qzf38 Qzf4b Qzf56 Qzf54 Qzf40 Qzf0e Qzd81.
Import Qzf57.
Import Qz310 Qz342 Qz33f Qz7ad Qzf58.
Import Qzf59.
Import Qz30f Qz248 Qz351 Qz350 Qzf5a Qz33d Qz33e Qzf5b Qz50f.
Import Qzf5c Qzf5d Qzf11 Qze73.
Import Qz47d Qz202 Qz203.
Import Qzf63 Qzf60 Qz7f8 Qz7f7 Qz7b2 Qzf61 Qz257 Qz37d.
Import Qz13b7 Qz4a9 Qz477 Qz209 Qze0d Qzf62.
Import SourceSemantics.
Import Qzf62 Qz87a Qz87e Qz46a Qz26 Qz45f Qz7ca.
Local Opaque guestAst.


Import Qz1bc5.
Import Qz1bc8 Qz1bc9 Qz26 Qz45f Qzcbd Qz1e.
Import Qz1bca Qz1bcb Qz1719.
Import Qz1bcc Qz1bd0.
Import Qz1bd1 Qz1bd2 Qz1bd3 Qz1bd5 Qzfaa Qzfb4 Qzfc5 Qz1bd4 Qzaf Qz2ce Qz769.
Definition after_mload_bytes:=without_byte after_addmod_bytes 81.
End Qz1bd6.

Module Qz1bd7.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzd Qzf Qzb Qz2da Qz258 Qz256 Qzfa Qz9f4 Qzd9e Qz3c6 Qz136 Qz96 Qz12c Qzd9f Qzda2 Qz275 Qz2c4 Qz200 Qz206 Qz1d0 Qza0.
Open Scope N_scope.
Import Parameters.
Import Qze04 Qzd80 Qzd8c Qzdfe Qz1e Qz257 ProtectedGlobal Qz255 Qz1a0 Qz9b Qz1e3.
Import Qz505 Qza1 Qza2 Qz785 Qz489 Qz488 Qz487 Qz483 Qze0d Qze13 Qz30f Qz2ef Qz1dd.
Import Qze14.
Definition checked_extra_effects special allow:=invariant_check (fun p=>special p || arithmetic_read_only(arithmetic_reader 5)p)(writes_or_reads allow).
Local Opaque arithmetic_reader arithmetic_read_only invariant_check guest_table guestAst evaluate.
Section effect_proof.
Context {F:Type}(root:prog 64)(start:state 64 F)(P:state 64 F->Prop).
Variable transfer:forall x y,memory_globals y=memory_globals x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y.
Variable allow:funname->bool.
Hypothesis calls:forall site f args,allow f=true ->calls_here site f args ->preserves_invocation root start P site f args.
Hypothesis mapped_start:mapped start.
Variable special:prog 64->bool.
Hypothesis special_sound:forall p,special p=true ->preserves_phrase root start P p.
Lemma checked_extra_effects_sound p:checked_extra_effects special allow p=true ->preserves_phrase root start P p.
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
- intros q Pass x r t At L E Flow;apply orb_true_iff in Pass as[Special|Pass].
+ destruct(Run q x r t At E)as(D & B);exists t;refine(conj _ (conj D(conj B eq_refl))).
apply(special_sound q Special x r t At);[apply Get;[rewrite(proj2(path_mapped _ _ _ _ mapped_start At)),(proj2 mapped_start);reflexivity|exact(reached_byte_order _ _ _ _ At)|exact L]|exact E|exact Flow].
+ apply(Same x t);[exact(arithmetic_read_only_sound _ (arithmetic_reader_sound 5) q Pass x t r (path_code _ _ (proj1 mapped_start) _ _ At) E)|exact L].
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
End Qz1bd7.

Module Qz1bd8.
Import Base.
Import words.
Import panSem panProps.
Import ffi.
Import Ast GasLimit.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Submission.
Import Qz1e Qz15 Qzd Qzf Qz1d0 Qz26 Qz11c Qz11d Qz139 Qz87e Qz37a Qz8e2 Qz10f1 Qz1057 Qze73 Qz77f Qz94f Qz71c Qz0 Qz751 Qz746 Qz73f.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Qz13b3 Qz1308 Qz130b Qz12f2 Qzcf0.
Import Qz1bae.

Import Qz1bba.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz15 Qzd Qzf Qz1e Qz136 Qz96 Qz2d0 Qz12c Qz9f5 Qz9f4 Qz9f6 Qzd9f Qz312 Qz2c4 Qz1d0 Qz1dd Qz1e3 Qz9e8 Qz207 Qz206 Qz2df Qz6f Qzeb Qz70 Qz4f8 Qz36b Qzda1 Qz964 Qza0 Qz2c1 Qzc7 Qz1e2 Qzb.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qzd80.
Import Qzf15 Qz200 Qzef2 Qzeeb Qz136 Qz96 Qz2ef Qz482 Qz203 Qz206 Qz47f Qz8a Qzf16 Qza1 Qzfa Qzeec.
Import Parameters.
Import Qzf4d Qzf4f Qzf33 Qzf38 Qzf4b Qzf56 Qzf54 Qzf40 Qzf0e Qzd81.
Import Qzf57.
Import Qz310 Qz342 Qz33f Qz7ad Qzf58.
Import Qzf59.
Import Qz30f Qz248 Qz351 Qz350 Qzf5a Qz33d Qz33e Qzf5b Qz50f.
Import Qzf5c Qzf5d Qzf11 Qze73.
Import Qz47d Qz202 Qz203.
Import Qzf63 Qzf60 Qz7f8 Qz7f7 Qz7b2 Qzf61 Qz257 Qz37d.
Import Qz13b7 Qz4a9 Qz477 Qz209 Qze0d Qzf62.
Import SourceSemantics.
Import Qzf62 Qz87a Qz87e Qz46a Qz26 Qz45f Qz7ca.
Local Opaque guestAst.


Import Qz1bc5.
Import Qz1bc8 Qz1bc9 Qz26 Qz45f Qzcbd Qz1e.
Import Qz1bca Qz1bcb Qz1719.
Import Qz1bcc Qz1bd0.
Import Qzfaa Qzc4 Qz96 Qz795 Qz799 Qz248 Qz2da Qzd9e Qz30f Qzf38 Qzf33 Qzef0 Qz4c7 Qz769.
Definition output_body(revert:bool):=function_body(if revert then guestFn_op_revert else guestFn_op_return).
Definition output_slot (a:exp 64):=match a with Op asm.Add [Var Global k;panLang.Const w]=>bool_decide(k=strlit "ev")&&
(bool_decide(w=n2w 104)||bool_decide(w=n2w 120)||bool_decide(w=n2w 128))|_=>false end.
Definition output_mark(p:prog 64):=match p with Store a _=>output_slot a|_=>false end.
Definition output_helpers:=Eval vm_compute in grow_preparation 12 (source_callees(output_body false)++source_callees(output_body true)).
Definition output_member:=member_name output_helpers.
Example output_helpers_closed:forallb(excluded_entry output_mark output_member)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Example output_scalar_scope revert:scalar_store_scope output_mark output_member FEMPTY(output_body revert)=true.
Proof. destruct revert;vm_compute;reflexivity. Qed.
Lemma output_slot_address a:output_slot a=true ->exists i,(i=104 \/i=120 \/i=128) /\a=gas_addr(strlit "ev")i.
Proof.
intro Q;unfold output_slot in Q;repeat first[discriminate Q|match type of Q with context[match ?x with _=>_ end]=>destruct x end].
apply andb_true_iff in Q as(K & W);apply bool_decide_spec in K;subst.
apply orb_true_iff in W as[W|W];[apply orb_true_iff in W as[W|W]|];apply bool_decide_spec in W;subst;[exists 104|exists 120|exists 128];split;[tauto|reflexivity|tauto|reflexivity|tauto|reflexivity].
Qed.
End Qz1bd8.

Module Qz1bd9.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzd Qzf Qzb Qz2da Qz258 Qz256 Qzfa Qz9f4 Qzd9e Qz3c6 Qz136 Qz96 Qz12c Qzd9f Qzda2 Qz275 Qz2c4 Qz200 Qz206 Qz1d0 Qza0.
Open Scope N_scope.
Import Parameters.
Import Qze04 Qzd80 Qzd8c Qzdfe Qz1e Qz257 ProtectedGlobal Qz255 Qz1a0 Qz9b Qz1e3.
Import Qze74 Qz361.
Import Qzc4 Qz1e8 Qz4d6 Qzee8 Qz4d0 Qz4c7 Qz12c Qz96.
Import Qzee9 Qzeeb Qze14 Qz1e2 Qz489 Qz30f Qze0d Qze13 Qz483 Qz2ef Qz160 Qz133 Qz1dd.
Import Qzeec Qzeed Qz2e8 Qz2d0 Qz200 Qzee7 Qzeb Qz6f Qz487 Qza1.
Import Qzef3 Qzef4 Qzef0 Qzef2.
Local Opaque guest_table guestAst evaluate dispatcher.
Import Qzf15 Qz506.
Import Qzf33 Qzf34 Qzf37 Qzf0e.
Import Qzf38 Qz1bb8 Qz7a5 Qz486 Qz1930 Qz1ae5 Qzf3a.
Import Qz1bb9 Qz95 Qz192f.
Import asm.
Import Qz1bcb.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzd Qzf Qzb Qz2da Qz258 Qz256 Qzfa Qz9f4 Qzd9e Qz3c6 Qz136 Qz96 Qz12c Qzd9f Qzda2 Qz275 Qz2c4 Qz200 Qz206 Qz1d0 Qza0.
Open Scope N_scope.
Import Parameters.
Import Qze04 Qzd80 Qzd8c Qzdfe Qz1e Qz257 ProtectedGlobal Qz255 Qz1a0 Qz9b Qz1e3.
Import Qze74 Qz361.
Import Qzc4 Qz1e8 Qz4d6 Qzee8 Qz4d0 Qz4c7 Qz12c Qz96.
Import Qzee9 Qzeeb Qze14 Qz1e2 Qz489 Qz30f Qze0d Qze13 Qz483 Qz2ef Qz160 Qz133 Qz1dd.
Import Qzeec Qzeed Qz2e8 Qz2d0 Qz200 Qzee7 Qzeb Qz6f Qz487 Qza1.
Import Qzef3 Qzef4 Qzef0 Qzef2.
Local Opaque guest_table guestAst evaluate dispatcher.
Import Qzf0d.
Import Qzf33 Qzf39 Qzf38 Qzf0e.

Import Qz1bd4 Qzfc5 Qzaf Qz2ce Qz769 Qz1bcb Qz192f Qz1bb9 Qz486 Qz1ae5.
Import Qz1bd5 Qz1bd7 Qz1bd8.
Definition output_name(rev:bool):=if rev then strlit "op_revert" else strlit "op_return".
Definition output_byte(rev:bool):N:=if rev then 253 else 243.
Definition output_callee rev f:=bool_decide(f=output_name rev).
Example output_code rev:FLOOKUP guest_table(output_name rev)=Some([],(output_body rev,One)).
Proof. destruct rev;vm_compute;reflexivity. Qed.




Section OutputDispatch.
Context {F:Type}.
Variables start s:state 64 F.
Variables ev rec bs pl rows n bo arr tx log:word 64.
Variable builder:Qzd77.builder_region.
Variables msg fence first:word 64.
Let P:=fun x:state 64 F=>exists a b,linked_frame_state x ev rec bs pl rows n bo arr tx log builder msg fence first a b.
Hypothesis M:mapped start.
Hypothesis Root:reached Qz15.entry_call start frame_dispatch_call s.
Hypothesis Fr:frame_record ev.
Hypothesis Gap:w2n rec+104<=w2n ev.
Variable ws:word 64.
Hypothesis Ws:FLOOKUP(globals s)workspace_key=Some(ValWord ws).
Hypothesis Fit:w2n ws+640<=w2n bs.

Hypothesis Geometry:forall u,reached frame_dispatch_call s (function_body guestFn_extend_memory) u ->
~has_word u(strlit "expand_by")(n2w 0) ->P u ->
guest_arenas u /\Qz2ce.child_arena u rec /\placed_frame_buffer u ev /\
exists amount,has_word u(strlit "expand_by")amount /\w2n(load_table(memory u)ev 32)+w2n amount+1024<dimword 64.
Section HandlerCalls.
Hypothesis HandlerCalls:forall st g argv,memory_boundary g=true ->calls_here st g argv ->preserves_invocation frame_dispatch_call s P st g argv.




End HandlerCalls.




End OutputDispatch.
End Qz1bd9.

Module Qz1bda.
Import Base.
Import words.
Import panSem panProps.
Import ffi.
Import Ast GasLimit.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Submission.
Import Qz1e Qz15 Qzd Qzf Qz1d0 Qz26 Qz11c Qz11d Qz139 Qz87e Qz37a Qz8e2 Qz10f1 Qz1057 Qze73 Qz77f Qz94f Qz71c Qz0 Qz751 Qz746 Qz73f.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Qz13b3 Qz1308 Qz130b Qz12f2 Qzcf0.
Import Qz1bae.

Import Qz1bba.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz15 Qzd Qzf Qz1e Qz136 Qz96 Qz2d0 Qz12c Qz9f5 Qz9f4 Qz9f6 Qzd9f Qz312 Qz2c4 Qz1d0 Qz1dd Qz1e3 Qz9e8 Qz207 Qz206 Qz2df Qz6f Qzeb Qz70 Qz4f8 Qz36b Qzda1 Qz964 Qza0 Qz2c1 Qzc7 Qz1e2 Qzb.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qzd80.
Import Qzf15 Qz200 Qzef2 Qzeeb Qz136 Qz96 Qz2ef Qz482 Qz203 Qz206 Qz47f Qz8a Qzf16 Qza1 Qzfa Qzeec.
Import Parameters.
Import Qzf4d Qzf4f Qzf33 Qzf38 Qzf4b Qzf56 Qzf54 Qzf40 Qzf0e Qzd81.
Import Qzf57.
Import Qz310 Qz342 Qz33f Qz7ad Qzf58.
Import Qzf59.
Import Qz30f Qz248 Qz351 Qz350 Qzf5a Qz33d Qz33e Qzf5b Qz50f.
Import Qzf5c Qzf5d Qzf11 Qze73.
Import Qz47d Qz202 Qz203.
Import Qzf63 Qzf60 Qz7f8 Qz7f7 Qz7b2 Qzf61 Qz257 Qz37d.
Import Qz13b7 Qz4a9 Qz477 Qz209 Qze0d Qzf62.
Import SourceSemantics.
Import Qzf62 Qz87a Qz87e Qz46a Qz26 Qz45f Qz7ca.
Local Opaque guestAst.


Import Qz1bc5.
Import Qz1bc8 Qz1bc9 Qz26 Qz45f Qzcbd Qz1e.
Import Qz1bca Qz1bcb Qz1719.
Import Qz1bcc Qz1bd0.
Import Qz1bd1 Qz1bd2 Qz1bd3 Qz1bd5 Qzfaa Qzfb4 Qzfc5 Qz1bd4 Qzaf Qz2ce Qz769.
Import Qz1bd6 Qz1bd9.
Definition expansion_layout_for (byte:N) {F}(start:state 64 F):=forall s u ev rec bs pl rows n bo arr tx log builder msg fence first a b scratch,
reached Qz15.entry_call start frame_dispatch_call s ->eval s frame_opcode_fetch=Some(ValWord(n2w byte)) ->
reached frame_dispatch_call s expand_body u ->~has_word u(strlit "expand_by")(n2w 0) ->
linked_frame_state u ev rec bs pl rows n bo arr tx log builder msg fence first a b ->
FLOOKUP(globals u)(strlit "scratch_ptr")=Some(ValWord scratch) ->
placed_frame_buffer u ev /\w2n scratch<=w2n rec.








Local Opaque byte_startup_obligations expansion_layout_for after_mload_bytes.
End Qz1bda.

Module Qz1bdb.
Import Base.
Import words.
Import panSem panProps.
Import ffi.
Import Ast GasLimit.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Submission.
Import Qz1e Qz15 Qzd Qzf Qz1d0 Qz26 Qz11c Qz11d Qz139 Qz87e Qz37a Qz8e2 Qz10f1 Qz1057 Qze73 Qz77f Qz94f Qz71c Qz0 Qz751 Qz746 Qz73f.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Qz13b3 Qz1308 Qz130b Qz12f2 Qzcf0.
Import Qz1bae.

Import Qz1bba.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz15 Qzd Qzf Qz1e Qz136 Qz96 Qz2d0 Qz12c Qz9f5 Qz9f4 Qz9f6 Qzd9f Qz312 Qz2c4 Qz1d0 Qz1dd Qz1e3 Qz9e8 Qz207 Qz206 Qz2df Qz6f Qzeb Qz70 Qz4f8 Qz36b Qzda1 Qz964 Qza0 Qz2c1 Qzc7 Qz1e2 Qzb.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qzd80.
Import Qzf15 Qz200 Qzef2 Qzeeb Qz136 Qz96 Qz2ef Qz482 Qz203 Qz206 Qz47f Qz8a Qzf16 Qza1 Qzfa Qzeec.
Import Parameters.
Import Qzf4d Qzf4f Qzf33 Qzf38 Qzf4b Qzf56 Qzf54 Qzf40 Qzf0e Qzd81.
Import Qzf57.
Import Qz310 Qz342 Qz33f Qz7ad Qzf58.
Import Qzf59.
Import Qz30f Qz248 Qz351 Qz350 Qzf5a Qz33d Qz33e Qzf5b Qz50f.
Import Qzf5c Qzf5d Qzf11 Qze73.
Import Qz47d Qz202 Qz203.
Import Qzf63 Qzf60 Qz7f8 Qz7f7 Qz7b2 Qzf61 Qz257 Qz37d.
Import Qz13b7 Qz4a9 Qz477 Qz209 Qze0d Qzf62.
Import SourceSemantics.
Import Qzf62 Qz87a Qz87e Qz46a Qz26 Qz45f Qz7ca.
Local Opaque guestAst.


Import Qz1bc5.
Import Qz1bc8 Qz1bc9 Qz26 Qz45f Qzcbd Qz1e.
Import Qz1bca Qz1bcb Qz1719.
Import Qz1bcc Qz1bd0.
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
Import Qz6f Qzeb Qzd Qzf Qz4cf Qz4d4 Qzc4 Qz11.
Open Scope N_scope.
Import Qzb Qz1e Qz12c Qz12b Qz190 Qz136 Qz352 Qz960 Qz4ff.
Import Qz423 Qz1ba Qz9d Qz9c Qzb4 Qz22 Qz8e.
Import Qz972 Qz277 Qz27c Qz99 Qzc7 Qz1d0 Qza8 Qz278.
Import Qz982 Qze06 Qz27b Qz1d1 Qz24e Qz2e3 Qza1 Qza2 Qz4fe Qz2ce Qz36b Qz1db Qz209 Qzb0 Qz250 Qz34d Qz311 Qze07 Qz1e2.
Import Qze08.
Import alignment.
Import Qze09 Qzdac Qzdab Qz1dd Qz2ef Qz1e3 Qzaf Qz769 Qzda6 Qz191 Qz26 Qz96 Qz2d2 Qz4ae Qz2d0 Qze06 Qz15 Qz377 Qz1d0.
Import SourceSemantics Parameters.
Import Qze0a Qze05.
Import Qz4f7 Qze0c Qzddc Qzdd4 Qz1a0 Qz4f8.
Import Qz258 Qz18e Qzf0c Qzecf Qzf0e Qzdff Qze0d Qzf14 Qzf64 Qzf65 Qzf33 Qzf11 Qzf1f Qzddd Qzf67 Qz257 ProtectedGlobal Qza12 Qza0c Qza0f Qze32.
Import Qzf74 Qzf38 Qzf73 Qzf77 Qz2d4.
Import Qzf78 Qzda3.
Import Qzf76 Qzf75.
Import Qzf7b.
Import Qza0 Qza1.
Import Qzf7f Qz986 Qz490.
Import Qzf7d Qzf69 Qz279 Qz1d1 Qz24e Qzf7a.
Import Qzf80 Qz2da Qzf83 Qz30f Qz489.
Import Qzf85 Qzf9d.
Import Qzf9e Qzfa9.
Import Qzfaa.
Import Qzfae.

Import Qzfb4.

Import Qz1bd4 Qzf57 Qzfc5 Qzf81.
Import Qzfab Qzfac Qz141a Qz141b Qz141c.
Theorem buffered_expansion_frames {F}(v out:state 64 F) ev rec bs pl rows n bo arr tx log builder msg fence first a b amount val:
mapped v ->frame_record ev ->guest_arenas v ->
placed_frame_buffer v ev ->has_word v(strlit "expand_by")amount ->
w2n(load_table(memory v)ev 32)+w2n amount+1024<dimword 64 ->
linked_frame_state v ev rec bs pl rows n bo arr tx log builder msg fence first a b ->
evaluate(expand_body,v)=(Some(panSem.Return val),out) ->
linked_frame_state out ev rec bs pl rows n bo arr tx log builder msg fence first a b.
Proof.
intros Mv Ev Arena (fp & Fp & Floor & Length & Cap) Sz Safe (Stack & Driver) Expand.
destruct(classic(amount=n2w 0))as[->|Nonzero].
- exact(linked_frame_transfer v out ev rec bs pl rows n bo arr tx log builder msg fence first a b (zero_expansion_frame v out _ Sz Expand) (conj Stack Driver)).
- pose proof Stack as(Active & _ & _ & _ & _ & _ & f & sp & _ & _ & _ & _ & _ & _ & _ & Sp & Fp' & Floor' & Ord & Below).
rewrite Fp in Fp';injection Fp' as <-.
apply(linked_expansion_memory v out ev rec bs pl rows n bo arr tx log builder msg fence first a b Ev (expansion_arenas v out val Mv Arena Expand)).
+ intros key Key;exact(expansion_export v out key val Key (proj1 Mv) Expand).
+ exact(proj1(evaluate_invariants _ _ _ _ Expand)).
+ exact(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Expand)))).
+ set(base:=load_table(memory v)ev 24)in *;set(len:=load_table(memory v)ev 32)in *;set(cap:=load_table(memory v)ev 40)in *.
assert(B:gas_cell v ev 24=Word(n2w(w2n base)))by(rewrite n2w_w2n;apply load_cell_word).
assert(L:gas_cell v ev 32=Word(n2w(w2n len)))by(rewrite n2w_w2n;apply load_cell_word).
assert(C:gas_cell v ev 40=Word(n2w(w2n cap)))by(rewrite n2w_w2n;apply load_cell_word).
assert(Sz':has_word v(strlit "expand_by")(n2w(w2n amount)))by(now rewrite n2w_w2n).
assert(NZ:n2w(w2n amount)<>(n2w 0:word 64))by(now rewrite n2w_w2n).
destruct(N.le_gt_cases (w2n len+w2n amount)(w2n cap))as[Within|Grow].
* exact(within_expansion_memory v out ev
(w2n base)(w2n len)(w2n cap)(w2n amount) val Mv Ev Active B L C Sz' NZ Floor Within ltac:(lia) Expand).
* exact(growing_expansion_memory v out ev
(w2n base)(w2n len)(w2n cap)(w2n amount)fp sp val Mv Ev Active Arena B L C Sz' NZ Fp Sp Ord ltac:(lia) Floor Cap Grow Safe Expand).
+ exact(conj Stack Driver).
Qed.
End Qz1bdb.

Module Qz1bdc.
Import Base.
Import words.
Import panSem panProps.
Import ffi.
Import Ast GasLimit.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Submission.
Import Qz1e Qz15 Qzd Qzf Qz1d0 Qz26 Qz11c Qz11d Qz139 Qz87e Qz37a Qz8e2 Qz10f1 Qz1057 Qze73 Qz77f Qz94f Qz71c Qz0 Qz751 Qz746 Qz73f.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Qz13b3 Qz1308 Qz130b Qz12f2 Qzcf0.
Import Qz1bae.

Import Qz1bba.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz15 Qzd Qzf Qz1e Qz136 Qz96 Qz2d0 Qz12c Qz9f5 Qz9f4 Qz9f6 Qzd9f Qz312 Qz2c4 Qz1d0 Qz1dd Qz1e3 Qz9e8 Qz207 Qz206 Qz2df Qz6f Qzeb Qz70 Qz4f8 Qz36b Qzda1 Qz964 Qza0 Qz2c1 Qzc7 Qz1e2 Qzb.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qzd80.
Import Qzf15 Qz200 Qzef2 Qzeeb Qz136 Qz96 Qz2ef Qz482 Qz203 Qz206 Qz47f Qz8a Qzf16 Qza1 Qzfa Qzeec.
Import Parameters.
Import Qzf4d Qzf4f Qzf33 Qzf38 Qzf4b Qzf56 Qzf54 Qzf40 Qzf0e Qzd81.
Import Qzf57.
Import Qz310 Qz342 Qz33f Qz7ad Qzf58.
Import Qzf59.
Import Qz30f Qz248 Qz351 Qz350 Qzf5a Qz33d Qz33e Qzf5b Qz50f.
Import Qzf5c Qzf5d Qzf11 Qze73.
Import Qz47d Qz202 Qz203.
Import Qzf63 Qzf60 Qz7f8 Qz7f7 Qz7b2 Qzf61 Qz257 Qz37d.
Import Qz13b7 Qz4a9 Qz477 Qz209 Qze0d Qzf62.
Import SourceSemantics.
Import Qzf62 Qz87a Qz87e Qz46a Qz26 Qz45f Qz7ca.
Local Opaque guestAst.


Import Qz1bc5.
Import Qz1bc8 Qz1bc9 Qz26 Qz45f Qzcbd Qz1e.
Import Qz1bca Qz1bcb Qz1719.
Import Qz1bcc Qz1bd0.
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
Import Qz6f Qzeb Qzd Qzf Qz4cf Qz4d4 Qzc4 Qz11.
Open Scope N_scope.
Import Qzb Qz1e Qz12c Qz12b Qz190 Qz136 Qz352 Qz960 Qz4ff.
Import Qz423 Qz1ba Qz9d Qz9c Qzb4 Qz22 Qz8e.
Import Qz972 Qz277 Qz27c Qz99 Qzc7 Qz1d0 Qza8 Qz278.
Import Qz982 Qze06 Qz27b Qz1d1 Qz24e Qz2e3 Qza1 Qza2 Qz4fe Qz2ce Qz36b Qz1db Qz209 Qzb0 Qz250 Qz34d Qz311 Qze07 Qz1e2.
Import Qze08.
Import alignment.
Import Qze09 Qzdac Qzdab Qz1dd Qz2ef Qz1e3 Qzaf Qz769 Qzda6 Qz191 Qz26 Qz96 Qz2d2 Qz4ae Qz2d0 Qze06 Qz15 Qz377 Qz1d0.
Import SourceSemantics Parameters.
Import Qze0a Qze05.
Import Qz4f7 Qze0c Qzddc Qzdd4 Qz1a0 Qz4f8.
Import Qz258 Qz18e Qzf0c Qzecf Qzf0e Qzdff Qze0d Qzf14 Qzf64 Qzf65 Qzf33 Qzf11 Qzf1f Qzddd Qzf67 Qz257 ProtectedGlobal Qza12 Qza0c Qza0f Qze32.
Import Qzf74 Qzf38 Qzf73 Qzf77 Qz2d4.
Import Qzf78 Qzda3.
Import Qzf76 Qzf75.
Import Qzf7b.
Import Qza0 Qza1.
Import Qzf7f Qz986 Qz490.
Import Qzf7d Qzf69 Qz279 Qz1d1 Qz24e Qzf7a.
Import Qzf80 Qz2da Qzf83 Qz30f Qz489.
Import Qzf85 Qzf9d.
Import Qzf9e Qzfa9.
Import Qzfaa.
Import Qzfae.

Import Qzfb4.

Import Qz1bd4 Qzf57 Qzfc5 Qzf81.
Import Qzfab Qzfac Qz141a Qz141b Qz141c.
Import Qz11ad Qzef0 Qz141d Qz1bd2 Qz1bd3.
Theorem initialized_buffer_expansion input ctxt s0 k v out ev amount rv:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
checked_live_saved_pairs start ->reached Qz15.entry_call start expand_body v ->
frame_record ev ->active_child v ev ->placed_stack v ev ->placed_frame_buffer v ev ->
has_word v(strlit "expand_by")amount ->evaluate(expand_body,v)=(Some(panSem.Return rv),out) ->placed_frame_buffer out ev.
Proof.
intros D start Pairs Hit Ev Active Stack Buf Sz Expand.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qz26.declaration_domain _ _ _ D)]).
pose proof(path_mapped _ _ _ _ M Hit)as Mv.
destruct(classic(amount=n2w 0))as[->|Nonzero].
- apply(buffer_data_transfer v out ev);[|exact Buf].
pose proof(zero_expansion_frame v out _ Sz Expand)as E;change(memory_globals(state_frame out)=memory_globals(state_frame v));now rewrite E.
- pose proof(expansion_entry_arenas start v M (declaration_base _ _ _ D) Pairs Hit)as Arena.
destruct(initialized_expansion_request start v (proj1 M) Hit)as(d & Arg & Small);unfold has_word in Arg;rewrite Sz in Arg;injection Arg as <-.
pose proof Buf as(fp & Fp & Floor & Length & Cap).
destruct Stack as(b & h & c & f & sp & _ & _ & _ & _ & _ & _ & _ & Sp & Fp' & Floor' & Ord & Below).
rewrite Fp in Fp';injection Fp' as <-.
pose proof(proj1(proj2 Ev))as Roof;change(w2n ev+280<=2965299200)in Roof.
assert(Safe:w2n(load_table(memory v)ev 32)+w2n amount+1024<dimword 64)by(change(dimword 64)with 18446744073709551616;lia).
set(base:=load_table(memory v)ev 24)in *;set(len:=load_table(memory v)ev 32)in *;set(cap:=load_table(memory v)ev 40)in *.
assert(B:gas_cell v ev 24=Word(n2w(w2n base)))by(rewrite n2w_w2n;apply load_cell_word).
assert(L:gas_cell v ev 32=Word(n2w(w2n len)))by(rewrite n2w_w2n;apply load_cell_word).
assert(C:gas_cell v ev 40=Word(n2w(w2n cap)))by(rewrite n2w_w2n;apply load_cell_word).
assert(Sz':has_word v(strlit "expand_by")(n2w(w2n amount)))by(now rewrite n2w_w2n).
assert(NZ:n2w(w2n amount)<>(n2w 0:word 64))by(now rewrite n2w_w2n).
destruct(N.le_gt_cases (w2n len+w2n amount)(w2n cap))as[Within|Grow].
+ exact(within_buffer_placement v out ev
(w2n base)(w2n len)(w2n cap)(w2n amount) rv Mv Ev Active Arena B L C Sz' NZ Floor Within ltac:(lia) Expand Buf).
+ exact(growing_buffer_placement v out ev
(w2n base)(w2n len)(w2n cap)(w2n amount)fp sp rv Mv Ev Active Arena B L C Sz' NZ Fp Sp Ord ltac:(lia) Floor Cap Grow Safe Expand Buf).
Qed.
End Qz1bdc.

Module Qz1bdd.
Import Base.
Import words.
Import panSem panProps.
Import ffi.
Import Ast GasLimit.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Submission.
Import Qz1e Qz15 Qzd Qzf Qz1d0 Qz26 Qz11c Qz11d Qz139 Qz87e Qz37a Qz8e2 Qz10f1 Qz1057 Qze73 Qz77f Qz94f Qz71c Qz0 Qz751 Qz746 Qz73f.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Qz13b3 Qz1308 Qz130b Qz12f2 Qzcf0.
Import Qz1bae.

Import Qz1bba.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz15 Qzd Qzf Qz1e Qz136 Qz96 Qz2d0 Qz12c Qz9f5 Qz9f4 Qz9f6 Qzd9f Qz312 Qz2c4 Qz1d0 Qz1dd Qz1e3 Qz9e8 Qz207 Qz206 Qz2df Qz6f Qzeb Qz70 Qz4f8 Qz36b Qzda1 Qz964 Qza0 Qz2c1 Qzc7 Qz1e2 Qzb.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qzd80.
Import Qzf15 Qz200 Qzef2 Qzeeb Qz136 Qz96 Qz2ef Qz482 Qz203 Qz206 Qz47f Qz8a Qzf16 Qza1 Qzfa Qzeec.
Import Parameters.
Import Qzf4d Qzf4f Qzf33 Qzf38 Qzf4b Qzf56 Qzf54 Qzf40 Qzf0e Qzd81.
Import Qzf57.
Import Qz310 Qz342 Qz33f Qz7ad Qzf58.
Import Qzf59.
Import Qz30f Qz248 Qz351 Qz350 Qzf5a Qz33d Qz33e Qzf5b Qz50f.
Import Qzf5c Qzf5d Qzf11 Qze73.
Import Qz47d Qz202 Qz203.
Import Qzf63 Qzf60 Qz7f8 Qz7f7 Qz7b2 Qzf61 Qz257 Qz37d.
Import Qz13b7 Qz4a9 Qz477 Qz209 Qze0d Qzf62.
Import SourceSemantics.
Import Qzf62 Qz87a Qz87e Qz46a Qz26 Qz45f Qz7ca.
Local Opaque guestAst.


Import Qz1bc5.
Import Qz1bc8 Qz1bc9 Qz26 Qz45f Qzcbd Qz1e.
Import Qz1bca Qz1bcb Qz1719.
Import Qz1bcc Qz1bd0.
Import Qz1bd1 Qz1bd2 Qz1bd3 Qz1bd5 Qzfaa Qzfb4 Qzfc5 Qz1bd4 Qzaf Qz2ce Qz769.
Import Qz1bd6 Qz1bd9.
Import HostMemory.
Import Qz1bda Qz1bdb Qz192f Qz483 Qz489 Qz30f.
Import Qz1bb9 Qz1bd7 Qz95 Qz1bcb Qz11be Qz11ad Qz1bdc Qz11c0 Qz1bd8.
Definition buffer_memory_boundary f:=stack_effect f || bool_decide(f=strlit "trap_with") || bool_decide(f=strlit "extend_memory").




Section Handler.
Context {input:InputBlob} {ctxt:list (stcname * struct_info)} {s0:state 64 HostMemory.HostMemory} {k:N}.
Let start:=set_clock k s0.
Hypothesis D:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0.
Hypothesis M:mapped start.
Hypothesis Pairs:checked_live_saved_pairs start.
Variable s:state 64 HostMemory.HostMemory.
Hypothesis At:reached Qz15.entry_call start frame_dispatch_call s.
Variables ev rec bs pl rows n bo arr tx log msg fence first:word 64.
Variable builder:Qzd77.builder_region.
Variables a b:Qza12.table_instance.
Hypothesis Fr:frame_record ev.
Let P:=fun (x:state 64 HostMemory.HostMemory)=>linked_frame_state x ev rec bs pl rows n bo arr tx log builder msg fence first a b /\placed_frame_buffer x ev.
Lemma buffered_memory_same_data x y:memory_globals y=memory_globals x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y.
Proof. intros E A B (L & Buf);split;[exact(linked_frame_same_data x y ev rec bs pl rows n bo arr tx log builder msg fence first a b E A B L)|exact(buffer_data_transfer x y ev E Buf)]. Qed.
Lemma buffered_stack_call site f args:stack_effect f=true ->calls_here site f args ->preserves_invocation frame_dispatch_call s P site f args.
Proof.
intros Check Here x p ls rt o z Visit (Live & Buf) En Run Good.
split;[exact(arithmetic_stack_writer start s ev rec bs pl rows n bo arr tx log builder msg fence first a b M At Fr site f args Check Here x p ls rt o z Visit Live En Run Good)|].
pose proof(path_mapped _ _ _ _ (path_mapped _ _ _ _ M At) Visit)as Mx.
destruct(proj1 Live)as(Ex & _ & _ & St).
unfold stack_effect in Check;repeat rewrite orb_true_iff in Check;destruct Check as[[Slot|Pop]|Push].
- exact(slot_buffer x z f args p ls rt ev o Slot Mx Ex En Run Buf).
- apply bool_decide_spec in Pop;subst f.
assert(Fn:FLOOKUP guest_table(strlit "stack_pop")=Some([],(function_body guestFn_stack_pop,Comb[One;One;One;One])))by(vm_compute;reflexivity).
pose proof En as(vs & _ & Found & _);pose proof(mapped_body _ _ _ _ _ _ _ _ _ (proj1 Mx) Fn Found)as ->.
exact(pop_buffer (set_locals ls(dec_clock x)) z ev o Mx Fr Ex Run Good Buf).
- apply bool_decide_spec in Push;subst f;destruct(stack_push_entry_width x args p ls rt (proj1 Mx) En)as(-> & Width).
exact(push_buffer (set_locals ls(dec_clock x)) z ev o Mx Fr Ex St Width Run Good Buf).
Qed.
Lemma buffered_memory_call site f args:buffer_memory_boundary f=true ->calls_here site f args ->preserves_invocation frame_dispatch_call s P site f args.
Proof.
intros Check Here;unfold buffer_memory_boundary in Check;repeat rewrite orb_true_iff in Check;destruct Check as[[Stack|Trap]|Grow];[exact(buffered_stack_call site f args Stack Here)| |].
- apply bool_decide_spec in Trap;subst f;intros x p ls rt o z Visit Live En Run Good.
pose proof(path_code _ _ (proj1 M) _ _ (reached_trans _ _ _ _ _ _ At Visit))as C.
pose proof En as(vs & _ & Found & _);pose proof(mapped_body _ _ _ _ _ _ _ _ _ C trap_lookup Found)as ->.
destruct o as[[| | | |rv|tag ex|evt]|];try contradiction;exfalso.
+ exact(trap_excludes_return _ _ _ Run).
+ change(tag=strlit "EvmErr")in Good;subst tag.
exact(primitive_evm_error_free_sound _ (primitive_evm_safe_callee_sound 1) (function_body guestFn_trap_with) ltac:(vm_compute;reflexivity) (set_locals ls(dec_clock x)) z _ C Run).
- apply bool_decide_spec in Grow;subst f;intros x p ls rt o z Visit (Live & Buf) En Run Good.
pose proof(path_code _ _ (proj1 M) _ _ (reached_trans _ _ _ _ _ _ At Visit))as C.
assert(Fn:FLOOKUP guest_table(strlit "extend_memory")=Some([(strlit "expand_by",One)],(expand_body,One)))by(vm_compute;reflexivity).
pose proof En as(vs & _ & Found & _);pose proof(mapped_body _ _ _ _ _ _ _ _ _ C Fn Found)as ->.
set(u:=set_locals ls(dec_clock x))in *.
assert(Hit:reached Qz15.entry_call start expand_body u)by(eapply reached_child;[exact(reached_trans _ _ _ _ _ _ At Visit)|];destruct site;cbn[calls_here]in Here;try contradiction;destruct Here as[-> ->];econstructor;exact En).
destruct o as[[| | | |rv|tag ex|evt]|];try contradiction.
+ pose proof(expansion_entry_arenas start u M (declaration_base _ _ _ D) Pairs Hit)as Arena.
destruct(initialized_expansion_request start u (proj1 M) Hit)as(amount & Arg & Small).
split.
* apply(buffered_expansion_frames u z ev rec bs pl rows n bo arr tx log builder msg fence first a b amount rv (path_mapped _ _ _ _ M Hit) Fr Arena Buf Arg);[|exact(linked_frame_transfer x u ev rec bs pl rows n bo arr tx log builder msg fence first a b eq_refl Live)|exact Run].
destruct Arena as(h & fp & sp & (_ & Fp & Sp) & _ & _ & _ & Ord & Bound & _).
change(placed_frame_buffer u ev)in Buf;destruct Buf as(f & Fp' & Floor & Len & Cap);rewrite Fp in Fp';injection Fp' as <-.
change(w2n sp<=2965299200)in Bound;change(dimword 64)with 18446744073709551616;lia.
* destruct(proj1 Live)as(Ex & _ & _ & St);exact(initialized_buffer_expansion input ctxt s0 k u z ev amount rv D Pairs Hit Fr Ex St Buf Arg Run).
+ change(tag=strlit "EvmErr")in Good;subst tag;exfalso.
exact(primitive_evm_error_free_sound _ (primitive_evm_safe_callee_sound 4) expand_body ltac:(vm_compute;reflexivity) u z _ C Run).
Qed.
End Handler.
End Qz1bdd.

Module Qz1bde.
Import Base.
Import words.
Import panSem panProps.
Import ffi.
Import Ast GasLimit.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Submission.
Import Qz1e Qz15 Qzd Qzf Qz1d0 Qz26 Qz11c Qz11d Qz139 Qz87e Qz37a Qz8e2 Qz10f1 Qz1057 Qze73 Qz77f Qz94f Qz71c Qz0 Qz751 Qz746 Qz73f.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Qz13b3 Qz1308 Qz130b Qz12f2 Qzcf0.
Import Qz1bae.

Import Qz1bba.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz15 Qzd Qzf Qz1e Qz136 Qz96 Qz2d0 Qz12c Qz9f5 Qz9f4 Qz9f6 Qzd9f Qz312 Qz2c4 Qz1d0 Qz1dd Qz1e3 Qz9e8 Qz207 Qz206 Qz2df Qz6f Qzeb Qz70 Qz4f8 Qz36b Qzda1 Qz964 Qza0 Qz2c1 Qzc7 Qz1e2 Qzb.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qzd80.
Import Qzf15 Qz200 Qzef2 Qzeeb Qz136 Qz96 Qz2ef Qz482 Qz203 Qz206 Qz47f Qz8a Qzf16 Qza1 Qzfa Qzeec.
Import Parameters.
Import Qzf4d Qzf4f Qzf33 Qzf38 Qzf4b Qzf56 Qzf54 Qzf40 Qzf0e Qzd81.
Import Qzf57.
Import Qz310 Qz342 Qz33f Qz7ad Qzf58.
Import Qzf59.
Import Qz30f Qz248 Qz351 Qz350 Qzf5a Qz33d Qz33e Qzf5b Qz50f.
Import Qzf5c Qzf5d Qzf11 Qze73.
Import Qz47d Qz202 Qz203.
Import Qzf63 Qzf60 Qz7f8 Qz7f7 Qz7b2 Qzf61 Qz257 Qz37d.
Import Qz13b7 Qz4a9 Qz477 Qz209 Qze0d Qzf62.
Import SourceSemantics.
Import Qzf62 Qz87a Qz87e Qz46a Qz26 Qz45f Qz7ca.
Local Opaque guestAst.


Import Qz1bc5.
Import Qz1bc8 Qz1bc9 Qz26 Qz45f Qzcbd Qz1e.
Import Qz1bca Qz1bcb Qz1719.
Import Qz1bcc Qz1bd0.
Import Qzfaa Qzc4 Qz96 Qz795 Qz799 Qz248 Qz2da Qzd9e Qz30f Qzf38 Qzf33 Qzef0 Qz4c7 Qz769.
Import Qz11ad Qzfc5 Qz1bd8.
Lemma output_slot_effect {F}(en s t:state 64 F)revert ev i rhs r:
mapped en ->frame_record ev ->active_child s ev ->(i=104 \/i=120 \/i=128) ->
reached(output_body revert)en(Store (gas_addr(strlit "ev")i) rhs)s ->
evaluate(Store (gas_addr(strlit "ev")i) rhs,s)=(r,t) ->
globals t=globals s /\forall x,outside_interval (w2n(ev+n2w i)%w) 8 x ->memory t x=memory s x.
Proof.
intros M Fr Ev Off At Run.
assert(Slot:output_slot(gas_addr(strlit "ev")i)=true)by(destruct Off as[->|[->| ->]];reflexivity).
assert(Room:w2n ev+280<dimword 64)by(destruct Fr as(_ & Top & _);change(w2n ev+280<=2965299200)in Top;change(dimword 64)with 18446744073709551616;lia).
assert(I:i+8<=280)by intuition lia.
assert(Width:forall v,eval s rhs=Some v ->8*N.of_nat(List.length(flatten v))<=8).
{ intros v V;destruct(scoped_stores_scalar output_mark output_member output_helpers_closed (output_body revert) FEMPTY (output_scalar_scope revert) en s _ rhs (proj1 M)
ltac:(intros k sh Bad;discriminate Bad) At Slot v V)as(w & ->);cbn;lia. }
exact(bounded_store_effect _ _ s t r (ev+n2w i)%w 8 (gas_address_eval s _ ev i Ev) ltac:(rewrite frame_slot_offset by lia;lia) Width Run).
Qed.
End Qz1bde.

Module Qz1bdf.
Import Base.
Import words.
Import panSem panProps.
Import ffi.
Import Ast GasLimit.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Submission.
Import Qz1e Qz15 Qzd Qzf Qz1d0 Qz26 Qz11c Qz11d Qz139 Qz87e Qz37a Qz8e2 Qz10f1 Qz1057 Qze73 Qz77f Qz94f Qz71c Qz0 Qz751 Qz746 Qz73f.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Qz13b3 Qz1308 Qz130b Qz12f2 Qzcf0.
Import Qz1bae.

Import Qz1bba.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz15 Qzd Qzf Qz1e Qz136 Qz96 Qz2d0 Qz12c Qz9f5 Qz9f4 Qz9f6 Qzd9f Qz312 Qz2c4 Qz1d0 Qz1dd Qz1e3 Qz9e8 Qz207 Qz206 Qz2df Qz6f Qzeb Qz70 Qz4f8 Qz36b Qzda1 Qz964 Qza0 Qz2c1 Qzc7 Qz1e2 Qzb.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qzd80.
Import Qzf15 Qz200 Qzef2 Qzeeb Qz136 Qz96 Qz2ef Qz482 Qz203 Qz206 Qz47f Qz8a Qzf16 Qza1 Qzfa Qzeec.
Import Parameters.
Import Qzf4d Qzf4f Qzf33 Qzf38 Qzf4b Qzf56 Qzf54 Qzf40 Qzf0e Qzd81.
Import Qzf57.
Import Qz310 Qz342 Qz33f Qz7ad Qzf58.
Import Qzf59.
Import Qz30f Qz248 Qz351 Qz350 Qzf5a Qz33d Qz33e Qzf5b Qz50f.
Import Qzf5c Qzf5d Qzf11 Qze73.
Import Qz47d Qz202 Qz203.
Import Qzf63 Qzf60 Qz7f8 Qz7f7 Qz7b2 Qzf61 Qz257 Qz37d.
Import Qz13b7 Qz4a9 Qz477 Qz209 Qze0d Qzf62.
Import SourceSemantics.
Import Qzf62 Qz87a Qz87e Qz46a Qz26 Qz45f Qz7ca.
Local Opaque guestAst.


Import Qz1bc5.
Import Qz1bc8 Qz1bc9 Qz26 Qz45f Qzcbd Qz1e.
Import Qz1bca Qz1bcb Qz1719.
Import Qz1bcc Qz1bd0.
Import Qz1bd1 Qz1bd2 Qz1bd3 Qz1bd5 Qzfaa Qzfb4 Qzfc5 Qz1bd4 Qzaf Qz2ce Qz769.
Import Qz1bd6 Qz1bd9.
Import HostMemory.
Import Qz1bda Qz1bdb Qz483 Qz489 Qz30f.
Import Qz487 Qz1bdd Qzd5 Qz11ad Qzef0 ProtectedGlobal Qzf33 Qz505 Qz9c Qz192f Qz171 Qzbf.
Import Qz1031 Qz1e4 Qz1032.
Theorem active_buffer_writes {F}(s t:state 64 F) ev rec bs pl rows n bo arr tx log builder msg fence first a b start size:
frame_record ev ->w2n(load_table(memory s)ev 24)<=start -> start+size<=w2n(load_table(memory s)ev 24)+w2n(load_table(memory s)ev 32) ->
writes_in s t start size ->memaddrs t=memaddrs s ->be t=be s ->
linked_frame_state s ev rec bs pl rows n bo arr tx log builder msg fence first a b ->placed_frame_buffer s ev ->
linked_frame_state t ev rec bs pl rows n bo arr tx log builder msg fence first a b /\placed_frame_buffer t ev.
Proof.
intros Fr From To (G & W) D Byte (Stack & Driver) Buf.
pose proof Buf as(fp & Fp & Floor & Length & Cap).
pose proof Stack as(Ev & Cur & Empty & base & height & cap & other & sp & B & H & C & Rest).
destruct Rest as(Sz & CapS & Bot & Fit & Sp & Fp' & Floor' & Ord & Below);rewrite Fp in Fp';injection Fp' as <-.
set(mem:=load_table(memory s)ev 24)in *;set(len:=load_table(memory s)ev 32)in *.
assert(Field:forall i,i<=232 ->gas_cell t ev i=gas_cell s ev i).
{ intros i I;unfold gas_cell;apply W;right;destruct Fr as(_ & Top & _);change(w2n ev+280<=2965299200)in Top;rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia. }
split;[split|].
- split;[unfold active_child;now rewrite G|split;[now rewrite G|split;[unfold empty_word in *;now rewrite G|]]].
exists base,height,cap,fp,sp;rewrite !Field by lia;rewrite G;auto 12.
- apply(linked_driver_heap_words s t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Driver).
+ intros;now rewrite G.
+ exact D.
+ exact Byte.
+ intros x X;apply W;left;lia.
+ intros i I;apply Field;cbn in I;intuition lia.
- apply(buffer_fields_transfer s t ev);[now rewrite G|intros i I;apply Field;unfold buffer_offset in I;lia|exact Buf].
Qed.
End Qz1bdf.

Module Qz1be0.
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
Import Qz6f Qzeb Qzd Qzf Qz4cf Qz4d4 Qzc4 Qz11.
Open Scope N_scope.
Import Qzb Qz1e Qz12c Qz12b Qz190 Qz136 Qz352 Qz960 Qz4ff.
Import Qz423 Qz1ba Qz9d Qz9c Qzb4 Qz22 Qz8e.
Import Qz972 Qz277 Qz27c Qz99 Qzc7 Qz1d0 Qza8 Qz278.
Import Qz982 Qze06 Qz27b Qz1d1 Qz24e Qz2e3 Qza1 Qza2 Qz4fe Qz2ce Qz36b Qz1db Qz209 Qzb0 Qz250 Qz34d Qz311 Qze07 Qz1e2.
Import Qze08.
Import alignment.
Import Qze09 Qzdac Qzdab Qz1dd Qz2ef Qz1e3 Qzaf Qz769 Qzda6 Qz191 Qz26 Qz96 Qz2d2 Qz4ae Qz2d0 Qze06 Qz15 Qz377 Qz1d0.
Import SourceSemantics Parameters.
Import Qze0a Qze05.
Import Qz4f7 Qze0c Qzddc Qzdd4 Qz1a0 Qz4f8.
Import Qz258 Qz18e Qzf0c Qzecf Qzf0e Qzdff Qze0d Qzf14 Qzf64 Qzf65 Qzf33 Qzf11 Qzf1f Qzddd Qzf67 Qz257 ProtectedGlobal Qza12 Qza0c Qza0f Qze32.
Import Qzf74 Qzf38 Qzf73 Qzf77 Qz2d4.
Import Qzf78 Qzda3.
Import Qzf76 Qzf75 Qzf57.
Import Qzf7b.
Import Qza0 Qza1.
Import Qzf7f Qz986 Qz490.
Import Qzf7d Qzf69 Qz279 Qz1d1 Qz24e Qzf7a.
Import Qzf80 Qz2da Qzf81 Qzf83 Qz30f Qz489.
Import Qzf85 Qzf9d.
Import Qzf9e Qzfa9.
Import Qzfac Qzfaa.
Import Qzfae.

Import Qz509 Qz795 Qz248 Qz423 Qz459.
Import Qzfb3 Qzfb2 Qzf9c.
Import Qzfb4 Qzfb1.
Import alist.
Import Qzefa Qzef6 Qzf09 Qz958 Qz956 Qz1d0 Qz255 Qz96 Qzef9.
Import Qzfb5 Qz954 Qzefc Qz256 Qzfb7 Qzfb9 Qzfb8 Qz1d8.
Import Qzfd8 Qzfd9 Qzfce Qz1e8 Qz459 Qz15e Qz505 Qz248 Qz257 Qz957 Qzfc9 Qz190 Qz36b Qzd9f.
Import Qzfda Qzd9e Qz2da Qz12b.
Definition wide_body:=function_body guestFn_op_mstore.
Definition wide_args:=[Var Local(strlit "value");Op asm.Add[frame_slot 24;Var Local(strlit "s")]]:list(exp 64).
Definition wide_store:=panLang.Call(Some(None,None))(strlit "u256_to_be32")wide_args.
Definition wide_mark(p:prog 64):=match p with panLang.Call _ f _=>bool_decide(f=strlit "u256_to_be32")|_=>false end.
Definition wide_helpers:=Eval vm_compute in grow_preparation 16(map strlit ["stack_pop";"charge_with_memory";"sat_word";"pc_add";"u256_to_be32"]).
Definition wide_member:=member_name wide_helpers.
Example wide_table:forallb(excluded_entry wide_mark wide_member)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Example wide_callees:wide_member(strlit "stack_pop")=true /\wide_member(strlit "charge_with_memory")=true /\wide_member(strlit "sat_word")=true /\wide_member(strlit "pc_add")=true /\wide_member(strlit "u256_to_be32")=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma wide_no_callee {F}(s:state 64 F) f args body ls rt q u:code s=guest_table ->entry_call s f args body ls rt ->wide_member f=true ->
wide_mark q=true ->reached body(set_locals ls(dec_clock s))q u ->False.
Proof.
intros C E A Mq R;pose proof(excluded_body wide_mark wide_member wide_table s f args body ls rt C E A)as X.
pose proof(excluded_reach wide_mark wide_member wide_table body(set_locals ls(dec_clock s))q u C X R)as B.
congruence.
Qed.
Lemma wide_decall {F}(s:state 64 F) k sh f args q tg u:code s=guest_table ->wide_member f=true ->wide_mark tg=true ->
reached(DecCall k sh f args q)s tg u ->
exists val z body ls rt,entry_call s f args body ls rt /\evaluate(body,set_locals ls(dec_clock s))=(Some(panSem.Return val),z) /\
shape_of val=sh /\reached q(set_var k val(set_locals(locals s)z))tg u.
Proof.
intros C A Mq R;destruct(reach_first _ _ _ _ R)as[(Eq & _)|(p & st & Step & More)].
{ rewrite <-Eq in Mq;discriminate Mq. }
inversion Step;subst.
- exfalso;match goal with H:entry_call _ _ _ _ _ _ |- _=>exact(wide_no_callee _ _ _ _ _ _ _ _ C H A Mq More)end.
- do 5 eexists;split;[eassumption|split;[eassumption|split;[first[eassumption|reflexivity]|exact More]]].
Qed.
Lemma wide_seqcall {F}(s:state 64 F) f args q tg u:code s=guest_table ->wide_member f=true ->bool_decide(f=strlit "u256_to_be32")=false ->wide_mark tg=true ->
reached(Seq(panLang.Call(Some(None,None))f args)q)s tg u ->
exists t',evaluate(panLang.Call(Some(None,None))f args,s)=(None,t') /\reached q t' tg u.
Proof.
intros C A N Mq R;destruct(reach_first _ _ _ _ R)as[(Eq & _)|(p & st & Step & More)].
{ rewrite <-Eq in Mq;discriminate Mq. }
inversion Step;subst.
- exfalso;destruct(reach_first _ _ _ _ More)as[(Eq & _)|(p' & st' & Step' & More')].
{ rewrite <-Eq in Mq;change(bool_decide(f=strlit "u256_to_be32")=true)in Mq;congruence. }
inversion Step';subst;match goal with H:entry_call _ _ _ _ _ _ |- _=>exact(wide_no_callee _ _ _ _ _ _ _ _ C H A Mq More')end.
- exists st;split;assumption.
Qed.
Lemma wide_site_reached {F}(s t:state 64 F)tg:code s=guest_table ->wide_mark tg=true ->reached wide_store s tg t ->tg=wide_store /\t=s.
Proof.
intros C Mark R;destruct(reach_first _ _ _ _ R)as[(<- & <-)|(p & u & Edge & More)];[auto|].
unfold wide_store in Edge;inversion Edge;subst;exfalso;eapply wide_no_callee;[exact C|eassumption|vm_compute;reflexivity|exact Mark|exact More].
Qed.
End Qz1be0.

Module Qz1be1.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import asm.
Import panLang.
Import panSem panProps.
Import Qzb Qzc Qz16 Qz1e Qz25 Qz73 Qz71 Qz76 Qz77.
Open Scope N_scope.

Import Parameters SourceSemantics.
Import Qz1c Qz74 Qz8a.
Import Qz8b Qz8d.

Import string.
Import mlstring.
Import Qzf Qzd Qza.
Import Ast.

Import Qz17 Qz11 Qz12 Qz14 Qz13 Qz75 Qz16.
Import Qz8e Qz8f Qz1f.
Import Qz90 Qz22 Qz8a.
Import Qz10f Qz99.
Import Qz110.
Import backend_common.
Import Qzfaf Qz128 Qzb0 Qz197.
Import Qzfb0 Qz423.
Import Qzfb1 Qz35e.
Local Opaque guest_table evaluate.
Import Qzfbd Qzfcc Qzfbc Qza1 Qz12c Qzd9f Qz136 Qz190 Qz36b Qz9c Qz12b.
Import Qzfcd Qzfcf Qzfce Qz15e Qz133 Qz15d.
Lemma overflow_pricing {F}(s t:state 64 F) off size rv:
mapped s ->has_word s(strlit "s")off ->has_word s(strlit "n")size ->
dimword 64<=w2n off+w2n size ->evaluate(endpoint_pricing,s)=(Some(panSem.Return rv),t) ->
rv=panSem.RStruct[ValWord gas_ceiling_word;ValWord(n2w 0)].
Proof.
intros M Off Size Over Run.
unfold endpoint_pricing,function_body in Run;cbn[guestFn_extend_memory_cost1 body]in Run.
destruct(returned_bind_state _ _ _ _ _ _ _ _ Run)as(vs & pc & ls & rt & out & mid & last & Args & L & Body & Tail & _).
cbn[extra.OPT_MMAP eval]in Args;rewrite Off,Size in Args;injection Args as <-.
assert(D:FLOOKUP guest_table(strlit "add_sat")=Some([(strlit "a",One);(strlit "b",One)],(function_body guestFn_add_sat,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),D in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Body with evaluate(_,?en)=_=>set(entry:=en)in Body end.
destruct(sat_lower entry mid off out eq_refl Body)as(endpoint & -> & Min).
assert(Max:endpoint=gas_ceiling_word).
{ destruct(decide(endpoint=gas_ceiling_word))as[Yes|No];[exact Yes|].
destruct(nonsaturated_add_extent entry mid off size (ValWord endpoint)eq_refl eq_refl Body ltac:(intro H;injection H as H;contradiction))as(w & Eq & Sum).
pose proof(w2n_lt w);lia. }
lazymatch type of Tail with evaluate(_,?st)=_=>set(u:=st)in Tail end.
assert(Ep:has_word u(strlit "endp")endpoint)by(unfold u,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(G:eval u(Cmp Equal(Var Local(strlit "endp"))(panLang.Const gas_ceiling_word))=Some(ValWord(if bool_decide(endpoint=gas_ceiling_word)then n2w 1 else n2w 0)))by(cbn[eval];rewrite Ep;reflexivity).
assert(Test:bool_decide(endpoint=gas_ceiling_word)=true)by(now apply bool_decide_spec).
rewrite Test in G;pose proof(guard_return _ _ _ _ _ _ _ G Tail)as Early.
change(Some(panSem.RStruct[ValWord gas_ceiling_word;ValWord(n2w 0)])=Some rv)in Early;now injection Early.
Qed.
Local Opaque endpoint_pricing.
Lemma overflow_single_quote {F}(s t:state 64 F)a b c d h i j k rv:
mapped s ->FLOOKUP(locals s)(strlit "start")=Some(call_value a b c d) ->FLOOKUP(locals s)(strlit "size")=Some(call_value h i j k) ->
dimword 64<=w2n(saturated_operand a b c d)+w2n(saturated_operand h i j k) ->
evaluate(function_body guestFn_extend_memory_cost1,s)=(Some(panSem.Return rv),t) ->
rv=panSem.RStruct[ValWord gas_ceiling_word;ValWord(n2w 0)].
Proof.
intros M Start Size Over E;destruct(decide(call_value h i j k=zero_value))as[Z|NZ].
{ injection Z as -> -> -> ->;change(w2n(saturated_operand(n2w 0)(n2w 0)(n2w 0)(n2w 0)))with 0 in Over;pose proof(w2n_lt(saturated_operand a b c d));lia. }
unfold function_body in E;cbn[guestFn_extend_memory_cost1 body]in E.
lazymatch type of E with evaluate(DecCall _ _ _ _ ?q,_)=_=>destruct(quote_quad_binding s t (strlit "z")(strlit "size")(strlit "u256_is_zero")(strlit "a")(function_body guestFn_u256_is_zero)q (call_value h i j k)(n2w 0)_ M Size ltac:(vm_compute;reflexivity) eq_refl ltac:(intros en mid out A;exact(nonzero_test en mid h i j k out A NZ)) E)as(u & z & Mu & Du & Lu & Guard) end.
assert(Z:has_word u(strlit "z")(n2w 0))by(unfold has_word;rewrite Lu,FLOOKUP_UPDATE;reflexivity).
lazymatch type of Guard with evaluate(Seq(If ?g _ _) _,_)=_=>assert(G:eval u g=Some(ValWord(n2w 0)))by(cbn[eval];rewrite Z;reflexivity) end.
pose proof(guard_return _ _ _ _ _ _ _ G Guard)as Calls.
assert(St:FLOOKUP(locals u)(strlit "start")=Some(call_value a b c d))by(rewrite Lu,FLOOKUP_UPDATE;exact Start).
destruct(saturated_local _ _ _ _ _ _ _ _ _ _ Mu St Calls)as(v & last & Mv & Dv & Lv & Next).
assert(Sz:FLOOKUP(locals v)(strlit "size")=Some(call_value h i j k))by(rewrite Lv,FLOOKUP_UPDATE;cbn;rewrite Lu,FLOOKUP_UPDATE;exact Size).
destruct(saturated_local _ _ _ _ _ _ _ _ _ _ Mv Sz Next)as(w & final & Mw & Dw & Lw & Run).
apply(overflow_pricing w final (saturated_operand a b c d)(saturated_operand h i j k) rv Mw);try assumption.
- unfold has_word;rewrite Lw,FLOOKUP_UPDATE;cbn;rewrite Lv,FLOOKUP_UPDATE;reflexivity.
- unfold has_word;rewrite Lw,FLOOKUP_UPDATE;reflexivity.
Qed.
End Qz1be1.

Module Qz1be2.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import asm.
Import panLang.
Import panSem panProps.
Import Qzb Qzc Qz16 Qz1e Qz25 Qz73 Qz71 Qz76 Qz77.
Open Scope N_scope.

Import Parameters SourceSemantics.
Import Qz1c Qz74 Qz8a.
Import Qz8b Qz8d.

Import string.
Import mlstring.
Import Qzf Qzd Qza.
Import Ast.

Import Qz17 Qz11 Qz12 Qz14 Qz13 Qz75 Qz16.
Import Qz8e Qz8f Qz1f.
Import Qz90 Qz22 Qz8a.
Import Qz10f Qz99.
Import Qz110.
Import backend_common.
Import Qzfaf Qz128 Qzb0 Qz197.
Import Qzfb0 Qz423.
Import Qzfb1 Qz35e.
Local Opaque guest_table evaluate.
Import Qzfbd Qzfcc Qzfbc Qza1 Qz12c Qzd9f Qz136 Qz190 Qz36b Qz9c Qz12b.
Import Qzfcd Qzfce Qz15e Qz133 Qz15d.
Local Opaque endpoint_pricing.
Import Qzfcf Qzfbf.
Import Qzd9 Qzc7 Qzd4 Qz1e6 Qza0 Qz505 Qza1 Qz1be1 Qzfd8 Qzf9b Qzfd5.
Lemma bound_overflow_quote {F}(s t:state 64 F) q rv a b c d h i j k:
mapped s ->FLOOKUP(locals s)(strlit "start")=Some(call_value a b c d) ->FLOOKUP(locals s)(strlit "size")=Some(call_value h i j k) ->
dimword 64<=w2n(saturated_operand a b c d)+w2n(saturated_operand h i j k) ->
evaluate(DecCall(strlit "x")(Comb[One;One])(strlit "extend_memory_cost1")[Var Local(strlit "start");Var Local(strlit "size")]q,s)=(Some(panSem.Return rv),t) ->
exists f dl(mid last:state 64 F),mapped mid /\memory_globals mid=memory_globals s /\
locals mid=locals s |+ (strlit "x",panSem.RStruct[ValWord f;ValWord dl]) /\evaluate(q,mid)=(Some(panSem.Return rv),last) /\memory t=memory last /\globals t=globals last /\
f=gas_ceiling_word /\dl=n2w 0.
Proof.
intros M Sa Sz Over Run;destruct(returned_bind_state _ _ _ _ _ _ _ _ Run)as(vs & pc & ls & rt & val & z & u & Args & Look & Body & Tail & Et).
cbn[extra.OPT_MMAP eval]in Args;rewrite Sa,Sz in Args;injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "extend_memory_cost1")=Some([(strlit "start",quad_shape);(strlit "size",quad_shape)],(function_body guestFn_extend_memory_cost1,Comb[One;One])))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_ && _)%bool eqn:Well in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Body with evaluate(_,?en)=_=>set(entry:=en)in Body end.
assert(V:val=panSem.RStruct[ValWord gas_ceiling_word;ValWord(n2w 0)])by(exact(overflow_single_quote entry z a b c d h i j k val M eq_refl eq_refl Over Body));subst val.
pose proof(arithmetic_read_only_sound _ (arithmetic_reader_sound 5) _ single_quote_read_only entry z _ (proj1 M) Body)as Data.
lazymatch type of Tail with evaluate(_,?mid)=_=>exists gas_ceiling_word,(n2w 0),mid,u end.
split;[exact(mapped_preserved _ entry z _ Body M)|split;[exact Data|split;[reflexivity|split;[exact Tail|split;[rewrite Et;reflexivity|split;[rewrite Et;reflexivity|split;reflexivity]]]]]].
Qed.
Theorem overflow_charge_frame {F}(s t:state 64 F) ev base a b c d h i j k rv:
mapped s ->active_child s ev ->has_word s(strlit "base")base ->
FLOOKUP(locals s)(strlit "start")=Some(call_value a b c d) ->FLOOKUP(locals s)(strlit "size")=Some(call_value h i j k) ->
dimword 64<=w2n(saturated_operand a b c d)+w2n(saturated_operand h i j k) ->
evaluate(function_body guestFn_charge_with_memory,s)=(Some(panSem.Return rv),t) ->
globals t=globals s /\forall addr,addr<>(ev+n2w 64)%w ->addr<>(ev+n2w 184)%w ->memory t addr=memory s addr.
Proof.
intros M Ev Bs Sa Sz Over Run;unfold function_body in Run;cbn[guestFn_charge_with_memory body]in Run.
destruct(bound_overflow_quote s t _ rv a b c d h i j k M Sa Sz Over Run)as(f & dl & mid & last & Mm & MG & Lmid & Tail & Mtl & Gtl & Max & ->).
pose proof(f_equal fst MG:memory mid=memory s)as Mmid;pose proof(f_equal snd MG:globals mid=globals s)as Gmid.
(* total := add_sat(base, x.0) *)
destruct(returned_bind_state _ _ _ _ _ _ _ _ Tail)as(vs & pc & ls & rt & val & z & u & Args & Look & Add & Tail2 & Elast).
cbn[extra.OPT_MMAP eval]in Args;rewrite Lmid in Args;rewrite !FLOOKUP_UPDATE in Args;cbn in Args;rewrite Bs in Args;cbn in Args;injection Args as <-.
assert(FnA:FLOOKUP guest_table(strlit "add_sat")=Some([(strlit "a",One);(strlit "b",One)],(function_body guestFn_add_sat,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 Mm),FnA in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Add with evaluate(_,?en)=_=>set(aen:=en)in Add end.
assert(Ha:has_word aen(strlit "a")base)by(unfold aen,has_word;cbn;reflexivity).
assert(Hb:has_word aen(strlit "b")f)by(unfold aen,has_word;cbn;reflexivity).
pose proof(evaluate_code_invariant _ _ _ _ Add)as Cz.
(* charge_gas(total) *)
lazymatch type of Tail2 with evaluate(_,?st)=_=>set(w:=st)in Tail2 end.
destruct(call_then_return _ _ _ _ _ _ Tail2)as(vs2 & pc2 & ls2 & sh2 & v2 & z2 & Ar2 & Lr2 & Cr2 & Tail3).
cbn[extra.OPT_MMAP eval]in Ar2;unfold w in Ar2;cbn[set_var set_locals locals]in Ar2;rewrite FLOOKUP_UPDATE in Ar2;cbn in Ar2.
assert(Vw:exists tot,val=ValWord tot).
{ destruct(decide(val=ValWord gas_ceiling_word))as[->|NE];[eexists;reflexivity|].
destruct(nonsaturated_add_extent aen z base f val Ha Hb Add NE)as(sum & -> & _);eexists;reflexivity. }
destruct Vw as(tot & ->);injection Ar2 as <-.
assert(FnG:FLOOKUP guest_table(strlit "charge_gas")=Some([(strlit "amount",One)],(function_body guestFn_charge_gas,One)))by(vm_compute;reflexivity).
assert(Cw:code w=guest_table)by(unfold w;cbn[set_var set_locals code];rewrite Cz;exact(proj1 Mm)).
unfold lookup_code in Lr2;rewrite Cw,FnG in Lr2;destruct(_ && _)%bool in Lr2;[injection Lr2 as <- <- <-|discriminate Lr2].
lazymatch type of Cr2 with evaluate(_,?en)=_=>set(gen:=en)in Cr2 end.
pose proof(arithmetic_read_only_sound _ (arithmetic_reader_sound 5) _ add_read_only aen z _ ltac:(exact(proj1 Mm)) Add)as DataA.
pose proof(f_equal fst DataA:memory z=memory aen)as Mz;pose proof(f_equal snd DataA:globals z=globals aen)as Gz.
assert(Mgen:memory gen=memory s)by(unfold gen,w;cbn[memory set_var set_locals dec_clock set_clock];rewrite Mz;exact Mmid).
assert(Ggen:globals gen=globals s)by(unfold gen,w;cbn[globals set_var set_locals dec_clock set_clock];rewrite Gz;exact Gmid).
assert(EvG:FLOOKUP(globals gen)(strlit "ev")=Some(ValWord ev))by(rewrite Ggen;exact Ev).
destruct(charge_gas_frame gen z2 ev v2 EvG Cr2)as(Gz2 & Mz2).
(* extend_memory(x.1) *)
destruct(call_then_return _ _ _ _ _ _ Tail3)as(vs3 & pc3 & ls3 & sh3 & v3 & z3 & Ar3 & Lr3 & Cr3 & Tail4).
cbn[extra.OPT_MMAP eval set_locals locals]in Ar3;unfold w in Ar3;cbn[set_var set_locals locals]in Ar3;rewrite FLOOKUP_UPDATE in Ar3;cbn in Ar3.
rewrite Lmid,FLOOKUP_UPDATE in Ar3;cbn in Ar3;injection Ar3 as <-.
assert(FnE:FLOOKUP guest_table(strlit "extend_memory")=Some([(strlit "expand_by",One)],(function_body guestFn_extend_memory,One)))by(vm_compute;reflexivity).
assert(Cz2:code z2=guest_table)by(rewrite(evaluate_code_invariant _ _ _ _ Cr2);exact Cw).
unfold lookup_code in Lr3;cbn[code set_locals]in Lr3;rewrite Cz2,FnE in Lr3;destruct(_ && _)%bool in Lr3;[injection Lr3 as <- <- <-|discriminate Lr3].
lazymatch type of Cr3 with evaluate(_,?en)=_=>set(een:=en)in Cr3 end.
assert(Zero:has_word een(strlit "expand_by")(n2w 0))by reflexivity.
pose proof(empty_expansion_returns een z3 v3 Zero Cr3)as Frame.
destruct(ret_state _ _ _ _ Tail4)as(Mt & Gt).
split.
- rewrite Gtl,Elast;change(globals u=globals s);rewrite Gt;change(globals z3=globals s);rewrite(f_equal(@globals 64 F)Frame:globals z3=globals z2),Gz2;exact Ggen.
- intros addr A B;rewrite Mtl,Elast;change(memory u addr=memory s addr);rewrite Mt;change(memory z3 addr=memory s addr);rewrite(f_equal(@memory 64 F)Frame:memory z3=memory z2),Mz2 by assumption;now rewrite <-Mgen.
Qed.
End Qz1be2.

Module Qz1be3.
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
Import Qz6f Qzeb Qzd Qzf Qz4cf Qz4d4 Qzc4 Qz11.
Open Scope N_scope.
Import Qzb Qz1e Qz12c Qz12b Qz190 Qz136 Qz352 Qz960 Qz4ff.
Import Qz423 Qz1ba Qz9d Qz9c Qzb4 Qz22 Qz8e.
Import Qz972 Qz277 Qz27c Qz99 Qzc7 Qz1d0 Qza8 Qz278.
Import Qz982 Qze06 Qz27b Qz1d1 Qz24e Qz2e3 Qza1 Qza2 Qz4fe Qz2ce Qz36b Qz1db Qz209 Qzb0 Qz250 Qz34d Qz311 Qze07 Qz1e2.
Import Qze08.
Import alignment.
Import Qze09 Qzdac Qzdab Qz1dd Qz2ef Qz1e3 Qzaf Qz769 Qzda6 Qz191 Qz26 Qz96 Qz2d2 Qz4ae Qz2d0 Qze06 Qz15 Qz377 Qz1d0.
Import SourceSemantics Parameters.
Import Qze0a Qze05.
Import Qz4f7 Qze0c Qzddc Qzdd4 Qz1a0 Qz4f8.
Import Qz258 Qz18e Qzf0c Qzecf Qzf0e Qzdff Qze0d Qzf14 Qzf64 Qzf65 Qzf33 Qzf11 Qzf1f Qzddd Qzf67 Qz257 ProtectedGlobal Qza12 Qza0c Qza0f Qze32.
Import Qzf74 Qzf38 Qzf73 Qzf77 Qz2d4.
Import Qzf78 Qzda3.
Import Qzf76 Qzf75 Qzf57.
Import Qzf7b.
Import Qza0 Qza1.
Import Qzf7f Qz986 Qz490.
Import Qzf7d Qzf69 Qz279 Qz1d1 Qz24e Qzf7a.
Import Qzf80 Qz2da Qzf81 Qzf83 Qz30f Qz489.
Import Qzf85 Qzf9d.
Import Qzf9e Qzfa9.
Import Qzfac Qzfaa.
Import Qzfae.

Import Qz509 Qz795 Qz248 Qz423 Qz459.
Import Qzfb3 Qzfb2 Qzf9c.
Import Qzfb4 Qzfb1.
Import alist.
Import Qzefa Qzef6 Qzf09 Qz958 Qz956 Qz1d0 Qz255 Qz96 Qzef9.
Import Qzfb5 Qz954 Qzefc Qz256 Qzfb7 Qzfb9 Qzfb8 Qz1d8.
Import Qzfd8 Qzfd9 Qzfce Qz1e8 Qz459 Qz15e Qz505 Qz248 Qz257 Qz957 Qzfc9 Qz190 Qz36b Qzd9f.
Import Qz197 Qz160 Qz133 Qzfda Qz1426.
Import Qz1be0.
Definition wide_t1:=match wide_body with DecCall _ _ _ _ q=>q|_=>panLang.Skip end.
Definition wide_t2:=match wide_t1 with DecCall _ _ _ _ q=>q|_=>panLang.Skip end.
Definition wide_t3:=match wide_t2 with Seq _ q=>q|_=>panLang.Skip end.
Definition wide_cwm:=match wide_t2 with Seq c _=>c|_=>panLang.Skip end.
Definition wide_t4:=match wide_t3 with DecCall _ _ _ _ q=>q|_=>panLang.Skip end.
Definition wide_t5:=match wide_t4 with Seq _ b=>b|_=>panLang.Skip end.
Example wide_shape:
wide_body=DecCall(strlit "start")quad(strlit "stack_pop")[]wide_t1 /\
wide_t1=DecCall(strlit "value")quad(strlit "stack_pop")[]wide_t2 /\
wide_t2=Seq wide_cwm wide_t3 /\
wide_cwm=panLang.Call(Some(None,None))(strlit "charge_with_memory")[panLang.Const(n2w 3);Var Local(strlit "start");panLang.RStruct[panLang.Const(n2w 32);panLang.Const(n2w 0);panLang.Const(n2w 0);panLang.Const(n2w 0)]] /\
wide_t3=DecCall(strlit "s")One(strlit "sat_word")[Var Local(strlit "start")]wide_t4 /\
wide_t4=Seq wide_store wide_t5 /\
wide_t5=Seq(panLang.Call(Some(None,None))(strlit "pc_add")[panLang.Const(n2w 1)])(panLang.Return(panLang.Const(n2w 0))).
Proof. vm_compute;repeat split;reflexivity. Qed.

Import Qz1098.
Local Opaque evaluate guest_table guestAst.
Import Qz1be2 Qz769.
Theorem classified_wide_offset {F}(P:word 64->Prop)(e u:state 64 F) tg(ev cur gas:word 64):
mapped e ->frame_record ev ->active_child e ev ->
gas_cell e ev 32=panSem.Word cur ->gas_cell e ev 64=panSem.Word gas ->(w2n gas<18446744073709551615 \/(forall z a b c d,evaluate(function_body guestFn_stack_pop,set_locals FEMPTY(dec_clock e))=(Some(panSem.Return(call_value a b c d)),z) ->w2n(saturated_operand a b c d)+32<=w2n cur \/ (w2n(saturated_operand a b c d)+32<=dimword 64+w2n(load_table(memory e)ev 40) /\ P(saturated_operand a b c d)))) ->w2n cur mod 32=0 ->
w2n cur<=scratchEnd ->reached wide_body e tg u ->wide_mark tg=true ->
tg=wide_store /\exists len offset,gas_cell u ev 32=panSem.Word len /\has_word u(strlit "s")offset /\(w2n offset+32<=w2n len \/ (heapEnd<=w2n offset /\ w2n offset+32<=dimword 64+w2n(load_table(memory u)ev 40) /\P offset)).
Proof.
intros M Fr Ev M32 M64 Gb Al Limit R Mq;destruct(gas_cell e ev 16)as[sp0]eqn:S16.
pose proof(proj1 M)as C;destruct(frame_record_room ev Fr)as(Hi & _);change scratchEnd with 2965299200 in Hi.
destruct wide_shape as(B0 & B1 & B2 & Bc & B3 & B4 & B5).
destruct wide_callees as(Mp & Mc & Msw & Mpc & _).
assert(Off:forall o o',o<280 ->o'<280 ->o<>o' ->(ev+n2w o)%w<>(ev+n2w o')%w).
{ intros o o' H1 H2 Ne Eq;apply(f_equal(@w2n 64))in Eq;rewrite !frame_slot_offset in Eq by(change(dimword 64)with 18446744073709551616;lia);lia. }
assert(FSP:FLOOKUP guest_table(strlit "stack_pop")=Some([],(function_body guestFn_stack_pop,quad_shape)))by(vm_compute;reflexivity).
(* first stack_pop *)
rewrite B0 in R.
destruct(wide_decall e _ _ _ _ _ _ u C Mp Mq R)as(v1 & z1 & b1 & ls1 & rt1 & E1 & Run1 & Sh1 & R1).
rewrite(entry_body e _ _ _ _ _ _ _ _ C E1 FSP)in Run1.
assert(M1:mapped(set_locals ls1(dec_clock e)))by exact M.
destruct(stack_pop_frame(set_locals ls1(dec_clock e))z1 ev sp0 v1 Ev
(frame_slot_read _ ev 16 sp0 Ev(scalar_frame_access _ ev 16 M1 Fr ltac:(lia) eq_refl)S16)Run1)as(G1 & C16 & Mem1).
set(e1:=set_var(strlit "start")v1(set_locals(locals e)z1))in R1.
assert(Me1:mapped e1)by exact(mapped_preserved _ _ _ _ Run1 M1).
assert(Ge1:globals e1=globals e)by exact G1.
assert(Ke1:forall o,o<280 ->o<>16 ->memory e1(ev+n2w o)%w=memory e(ev+n2w o)%w).
{ intros o Ho N;exact(Mem1 _(Off o 16 Ho ltac:(lia) N)). }
(* second stack_pop *)
rewrite B1 in R1.
assert(C1:code e1=guest_table)by exact(proj1 Me1).
destruct(wide_decall e1 _ _ _ _ _ _ u C1 Mp Mq R1)as(v2 & z2 & b2 & ls2 & rt2 & E2 & Run2 & Sh2 & R2).
rewrite(entry_body e1 _ _ _ _ _ _ _ _ C1 E2 FSP)in Run2.
assert(Ev1:FLOOKUP(globals e1)(strlit "ev")=Some(ValWord ev))by(rewrite Ge1;exact Ev).
assert(M2:mapped(set_locals ls2(dec_clock e1)))by exact Me1.
destruct(stack_pop_frame(set_locals ls2(dec_clock e1))z2 ev(sp0-n2w 1)%w v2 Ev1
(frame_slot_read _ ev 16 _ Ev1(scalar_frame_access _ ev 16 M2 Fr ltac:(lia) eq_refl)C16)Run2)as(G2 & _ & Mem2).
set(e2:=set_var(strlit "value")v2(set_locals(locals e1)z2))in R2.
assert(Me2:mapped e2)by exact(mapped_preserved _ _ _ _ Run2 M2).
assert(Ge2:globals e2=globals e)by(transitivity(globals e1);[exact G2|exact Ge1]).
assert(Ke2:forall o,o<280 ->o<>16 ->memory e2(ev+n2w o)%w=memory e(ev+n2w o)%w).
{ intros o Ho N;transitivity(memory e1(ev+n2w o)%w);[exact(Mem2 _(Off o 16 Ho ltac:(lia) N))|exact(Ke1 o Ho N)]. }
assert(Ls2:FLOOKUP(locals e2)(strlit "start")=Some v1).
{ unfold e2,e1;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity. }
(* charge_with_memory(3, start, <1,0,0,0>) *)
rewrite B2,Bc in R2.
assert(C2:code e2=guest_table)by exact(proj1 Me2).
destruct(wide_seqcall e2 _ _ _ _ u C2 Mc eq_refl Mq R2)as(e3 & Call3 & R3).
destruct(call_none _ _ _ _ Call3)as(b & ls & rt & vr & z & Entry & Run & ->).
assert(FCW:FLOOKUP guest_table(strlit "charge_with_memory")=Some([(strlit "base",One);(strlit "start",quad_shape);(strlit "size",quad_shape)],(function_body guestFn_charge_with_memory,One)))by(vm_compute;reflexivity).
rewrite(entry_body e2 _ _ _ _ _ _ _ _ C2 Entry FCW)in Run.
destruct(shape_is_quad v1 Sh1)as(a1 & b1' & c1 & d1 & ->).
assert(Locs:FLOOKUP ls(strlit "base")=Some(ValWord(n2w 3)) /\FLOOKUP ls(strlit "start")=Some(call_value a1 b1' c1 d1) /\ FLOOKUP ls(strlit "size")=Some(call_value(n2w 32)(n2w 0)(n2w 0)(n2w 0))).
{ destruct Entry as(vs & Args & Look & _).
cbn[extra.OPT_MMAP eval]in Args;rewrite Ls2 in Args;cbn in Args;injection Args as <-.
unfold lookup_code in Look;rewrite C2,FCW in Look;destruct(_ && _)%bool in Look;[injection Look as _ <- _|discriminate Look].
cbn;repeat split;reflexivity. }
destruct Locs as(Lb & Lst & Lsz).
set(en:=set_locals ls(dec_clock e2))in Run.
assert(Men:mapped en)by exact Me2.
assert(Evn:active_child en ev)by(unfold active_child;change(FLOOKUP(globals e2)(strlit "ev")=Some(ValWord ev));rewrite Ge2;exact Ev).
assert(Kn:forall o,o<280 ->o<>16 ->gas_cell en ev o=gas_cell e ev o).
{ intros o Ho N;unfold gas_cell;exact(Ke2 o Ho N). }
assert(Safe:w2n gas<18446744073709551615 \/
w2n(saturated_operand a1 b1' c1 d1)+32<=w2n cur \/ (w2n(saturated_operand a1 b1' c1 d1)+32<=dimword 64+w2n(load_table(memory e)ev 40) /\ P(saturated_operand a1 b1' c1 d1))).
{ destruct Gb as[Low|Fits];[now left|right].
destruct E1 as(vs & [= <-] & Look & _).
pose proof(proj1(proj2(mapped_call_signature e (strlit "stack_pop") [] [] (function_body guestFn_stack_pop) quad_shape b1 ls1 rt1 C FSP Look)))as Empty.
change(ls1=FEMPTY)in Empty;rewrite Empty in Run1.
exact(Fits z1 a1 b1' c1 d1 Run1). }
set(off:=saturated_operand a1 b1' c1 d1)in *.
assert(Class:exists len,gas_cell z ev 32=panSem.Word len /\(w2n off+32<=w2n len \/ (heapEnd<=w2n off /\w2n off+32<=dimword 64+w2n(load_table(memory z)ev 40) /\P off))).
{ destruct(classic(w2n gas<18446744073709551615 \/ w2n off+32<=w2n cur \/w2n off+32<=68719476736))as[Bound|Big].
- destruct(bounded_or_existing_charge_covers en z vr ev cur gas(n2w 3)a1 b1' c1 d1(n2w 32)(n2w 0)(n2w 0)(n2w 0)
Men Fr Evn Lb Lst Lsz ltac:(rewrite Kn by lia;exact M32) ltac:(rewrite Kn by lia;exact M64) Bound Al Limit Run)as[Zero|(len & Z32 & Cov & _)].
{ vm_compute in Zero;discriminate Zero. }
exists len;split;[exact Z32|left;exact Cov].
- destruct Safe as[Low|[Old|[Span Case]]];[tauto|tauto|].
assert(Enough:w2n off+32<=dimword 64+w2n(load_table(memory z)ev 40)).
{ destruct(N.lt_ge_cases(w2n off+32)(dimword 64))as[Small|Over];[lia|].
destruct(overflow_charge_frame en z ev(n2w 3)a1 b1' c1 d1(n2w 32)(n2w 0)(n2w 0)(n2w 0) vr Men Evn Lb Lst Lsz Over Run)as(_ & Words).
assert(Same:gas_cell z ev 40=gas_cell e ev 40).
{ rewrite <-(Kn 40 ltac:(lia) ltac:(lia));apply Words;apply Off;lia. }
change(w2n off+32<=dimword 64+w2n(theWord(gas_cell z ev 40)));now rewrite Same. }
destruct(gas_cell z ev 32)as[len];exists len;split;[reflexivity|right;split;[change heapEnd with 33806089704;lia|auto]]. }
destruct Class as(len & Z32 & Cov);unfold off in Cov.
set(e3:=set_locals(locals e2)z)in R3.
assert(Me3:mapped e3)by exact(mapped_preserved _ _ _ _ Run Men).
assert(C3:code e3=guest_table)by exact(proj1 Me3).
(* s := sat_word(start) *)
rewrite B3 in R3.
destruct(wide_decall e3 _ _ _ _ _ _ u C3 Msw Mq R3)as(v4 & z4 & b4 & ls4 & rt4 & E4 & Run4 & Sh4 & R4).
assert(FSW:FLOOKUP guest_table(strlit "sat_word")=Some([(strlit "v",quad_shape)],(function_body guestFn_sat_word,One)))by(vm_compute;reflexivity).
rewrite(entry_body e3 _ _ _ _ _ _ _ _ C3 E4 FSW)in Run4.
assert(Lv:FLOOKUP ls4(strlit "v")=Some(call_value a1 b1' c1 d1)).
{ destruct E4 as(vs & Args & Look & _).
cbn[extra.OPT_MMAP eval]in Args;unfold e3 in Args;cbn[set_locals locals]in Args;rewrite Ls2 in Args;injection Args as <-.
unfold lookup_code in Look;rewrite C3,FSW in Look;destruct(_ && _)%bool in Look;[injection Look as _ <- _|discriminate Look].
cbn;reflexivity. }
pose proof(sat_word_result(set_locals ls4(dec_clock e3))z4 a1 b1' c1 d1 v4 Lv Run4)as ->.
pose proof(arithmetic_read_only_sound _ (arithmetic_reader_sound 5) _ sat_read_only(set_locals ls4(dec_clock e3))z4 _ C3 Run4)as Data4.
pose proof(f_equal fst Data4:memory z4=memory e3)as Mz4;pose proof(f_equal snd Data4:globals z4=globals e3)as Gz4.
set(e4:=set_var(strlit "s")(ValWord(saturated_operand a1 b1' c1 d1))(set_locals(locals e3)z4))in R4.
(* the reach ends at the st8 node *)
assert(C4:code e4=guest_table)by(unfold e4;cbn[set_var set_locals code];rewrite(evaluate_code_invariant _ _ _ _ Run4);exact C3).
rewrite B4 in R4.
assert(Ue:tg=wide_store /\u=e4).
{ destruct(reach_first _ _ _ _ R4)as[(Eq & _)|(p & st & Step & More)];[rewrite <-Eq in Mq;discriminate Mq|].
inversion Step;subst.
- exact(wide_site_reached _ _ _ C4 Mq More).
- exfalso;rewrite B5 in More.
assert(Cst:code st=guest_table)by(rewrite(evaluate_code_invariant _ _ _ _ H4);exact C4).
destruct(wide_seqcall st _ _ _ _ u Cst Mpc eq_refl Mq More)as(t' & _ & Rr).
destruct(reach_first _ _ _ _ Rr)as[(Eq & _)|(p' & st' & Step' & _)];[rewrite <-Eq in Mq;discriminate Mq|inversion Step']. }
destruct Ue as(-> & ->).
split;[reflexivity|exists len,(saturated_operand a1 b1' c1 d1);split].
- unfold gas_cell;change(memory z4(ev+n2w 32)%w=panSem.Word len);rewrite Mz4;exact Z32.
- split;[apply bind_same|change(memory e4)with(memory z4);rewrite Mz4;exact Cov].
Qed.
End Qz1be3.

Module Qz1be4.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzd Qzf Qzb Qz2da Qz258 Qz256 Qzfa Qz9f4 Qzd9e Qz3c6 Qz1037 Qz136 Qz96 Qz12c Qzd9f Qzda2 Qz275 Qz2c4 Qz200 Qz206 Qz1d0 Qza0.
Import Parameters.
Import Qzd80 Qzd8c Qzdfe Qz1e ProtectedGlobal Qz1a0 Qz1e3.
Import Qze74 Qz361.
Import Qzee8 Qz4d0 Qz4c7 Qz12c Qz96.
Import Qzee9 Qzeeb Qze14 Qz489 Qz30f Qze0d Qze13 Qz2ef Qz1dd.
Import Qzeec Qz2e8 Qz2d0 Qz200 Qzee7 Qzeb Qz6f Qz487.
Import Qzef3 Qzef0.
Import Qzfe0 Qz4d4 Qz4d6 Qzef4 Qze04 Qz2da Qz258 Qzef2 Qzeed Qzf36 Qz788 Qzfec RunInvCont Qzfe5 Qzfc1 Qzfaa Qzfb3.
Import SiteEm Qzfed Qzfea Qz469 Qz468 Qz46c Qzefe Qz248 Qz957 Qzfef PlacedSites Qzf0a HandlerFam3 Qzf09 Qzff0 Qz257 Qzfe1 CoreSites2 Qzfb5 Qzfdc Qzef6 Qzefa Qzef9 Qz1ff Qzfe2 Qzfe3 Qz959 Qz483 Qz9b Qzaf Qzb0 Qz2e9 Qz509 Qz1029 Qzfcf Qzfce Qz15e Qzfbd Qzc4 Qz1e6 Qz1e8 Qz160 Qz505 Qzfd6 Qzfd7 Qzfc9 Qzfd5 Qz1e2 Qza1 Qzfb1 Qz135 Qz133 Qzfb0 Qzfbb Qz190 Qz36b Qz956 Qzb4 Qz102a Qz1032 Qz1033 Qz1034 Qz1036 Qz426 Qz424 Qz422 Qz11 Qz3c6 Qz1037 Qzfd8 Qz1031 Qz1e4 Qzd5 Qz1027 Qz1028 Qzfee Qzfe8 CoreSites3 Qz99 Qz2c1 Qz1026 Qz256 Qz1038 Qz255 Qz8ee Qz1252 Qz1253 Qz1254 Qz953 Qz958 Qz1255 Qz1256.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import Qz1257 Qz1029 Qz1d0 Qz255.
Open Scope N_scope.

(* Every point reached from a root lies in an activation reached through non-summarized calls (ProvCheck.act), or
   inside a summarized (isW) call entered from such an activation. Store bounds over act plus write summaries for the
   isW calls therefore give table_writes_separate for the whole root. *)
Section Split.
Context {F:Type}(isW:funname->bool)(rb:prog 64)(start:state 64 F).

Lemma act_step b0 e0 p(s:state 64 F) q u:act isW rb start b0 e0 p s ->lchild p s q u ->act isW rb start b0 e0 q u.
Proof.
intros A L;inversion A;subst.
- apply act0;eapply lrs;eassumption.
- eapply act1;try eassumption;eapply lrs;eassumption.
Qed.

Theorem act_split q(u:state 64 F):reached rb start q u ->
(exists b0 e0,act isW rb start b0 e0 q u) \/
exists b0 e0 p s f args bd ls rt,act isW rb start b0 e0 p s /\calls_here p f args /\isW f=true /\
Qz1d0.entry_call s f args bd ls rt /\reached bd(set_locals ls(dec_clock s))q u.
Proof.
induction 1 as[|p s q u R IH Step];[left;exists rb,start;apply act0;apply lr0|].
destruct IH as[(b0 & e0 & A)|(b0 & e0 & p0 & s0 & f & args & bd & ls & rt & A & Here & Wf & En & Rb)].
- destruct(child_cases p s q u Step)as[L|(f & args & ls & rt & Here & En & ->)].
+ left;exists b0,e0;exact(act_step b0 e0 p s q u A L).
+ destruct(isW f)eqn:Wf.
* right;exists b0,e0,p,s,f,args,q,ls,rt;split;[exact A|split;[exact Here|split;[exact Wf|split;[exact En|apply reached_root]]]].
* left;exists q,(set_locals ls(dec_clock s));eapply act1;[exact A|exact Here|exact Wf|exact En|apply lr0].
- right;exists b0,e0,p0,s0,f,args,bd,ls,rt;split;[exact A|split;[exact Here|split;[exact Wf|split;[exact En|exact(reached_child _ _ _ _ _ _ Rb Step)]]]].
Qed.

Theorem act_writes_separate(a:word 64):
(forall b0 e0 de dv s dst v,act isW rb start b0 e0(panLang.Store de dv)s ->eval s de=Some(ValWord dst) ->eval s dv=Some v ->
misses_words a dst(flatten v)) ->
(forall b0 e0 de dv s dst,act isW rb start b0 e0(StoreByte de dv)s ->eval s de=Some(ValWord dst) ->a<>byte_align dst) ->
(forall b0 e0 p s f args bd ls rt,act isW rb start b0 e0 p s ->calls_here p f args ->isW f=true ->
Qz1d0.entry_call s f args bd ls rt ->table_writes_separate bd(set_locals ls(dec_clock s))a) ->
table_writes_separate rb start a.
Proof.
intros Ws Wb Calls;split.
- intros de dv s dst v R D V.
destruct(act_split _ _ R)as[(b0 & e0 & A)|(b0 & e0 & p & s0 & f & args & bd & ls & rt & A & Here & Wf & En & Rb)].
+ exact(Ws b0 e0 de dv s dst v A D V).
+ exact(proj1(Calls b0 e0 p s0 f args bd ls rt A Here Wf En)de dv s dst v Rb D V).
- intros de dv s dst R D.
destruct(act_split _ _ R)as[(b0 & e0 & A)|(b0 & e0 & p & s0 & f & args & bd & ls & rt & A & Here & Wf & En & Rb)].
+ exact(Wb b0 e0 de dv s dst A D).
+ exact(proj2(Calls b0 e0 p s0 f args bd ls rt A Here Wf En)de dv s dst Rb D).
Qed.
End Split.
End Qz1be4.

Module Qz1be5.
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
Import Qz2da Qz30f Qzf Qzd Qz1d0 Qz1dd Qz248 Qz1be4 Qz795 Qz1029 Qzd9f.
Lemma reached_mark_is_lexical {F} mark allow root(start:state 64 F) q u:
forallb(excluded_entry mark allow)(functions guestAst)=true ->
forallb(excluded_entry(fun _=>false) allow)(functions guestAst)=true ->
excludes_site(fun _=>false)allow root=true ->code start=guest_table ->
reached root start q u ->mark q=true ->lreach root start q u.
Proof.
intros Marks Calls Root C R Mark;destruct(activation_split _ _ _ _ R)as[L|(site & x & f & args & b & ls & rt & At & Here & En & Inside)];[exact L|].
assert(Scope:excludes_site(fun _=>false)allow site=true).
{ clear -At Root Calls C;induction At;[exact Root|eapply exclusion_step;[exact Calls|exact(path_code _ _ C _ _ At)|eassumption|assumption]]. }
assert(A:allow f=true).
{ destruct site;cbn[calls_here]in Here;try contradiction;destruct Here as[-> ->];cbn[excludes_site]in Scope.
- repeat match type of Scope with context[match ?v with _=>_ end]=>destruct v end;cbn in Scope;try exact Scope;apply andb_true_iff in Scope;tauto.
- cbn in Scope;repeat match type of Scope with context[match ?v with _=>_ end]=>destruct v end;cbn in Scope;try exact Scope;apply andb_true_iff in Scope;tauto. }
pose proof(path_code _ _ C _ _ At)as Cx.
pose proof(excluded_body mark allow Marks _ _ _ _ _ _ Cx En A)as Free.
pose proof(excluded_reach mark allow Marks _ _ _ _ (Cx:code(set_locals ls(dec_clock x))=guest_table) Free (lreach_reached _ _ _ _ Inside))as Bad;congruence.
Qed.
Definition reader_body:=function_body guestFn_copy_from_buffer.
Definition reader_mark(p:prog 64):=match p with panLang.Call _ f _|panLang.DecCall _ _ f _ _=>bool_decide(f=strlit "buffer_read")|_=>false end.
Definition reader_helpers:=Eval vm_compute in grow_preparation 16(source_callees reader_body).
Definition reader_member:=member_name reader_helpers.
Example reader_lexical_scope:
forallb(excluded_entry reader_mark reader_member)(functions guestAst)=true /\
forallb(excluded_entry(fun _=>false)reader_member)(functions guestAst)=true /\excludes_site(fun _=>false)reader_member reader_body=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma buffer_read_lexical {F}(en u:state 64 F)q:code en=guest_table ->reached reader_body en q u ->reader_mark q=true ->lreach reader_body en q u.
Proof. destruct reader_lexical_scope as(M & C & B);exact(reached_mark_is_lexical _ _ _ _ _ _ M C B). Qed.
End Qz1be5.

Module Qz1be6.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Qzfab Qz355 Qzf81 Qz1e Qz9d Qzf82 Qz9c Qzc4 Qz136 Qzaf Qz6f Qza1 Qz15 Qz489 Qz2c1 Qz2da Qzf83.
Import string.
Import mlstring.
Import Ast.
Import asm.
Import Qzfad Qzb Qzd Qz99 Qz197 Qz36b Qz190 Qz12b Qzda6 Qz3ab Qz554 Qzfaa Qzf0e Qzf.
Import Qz11dd Qz22 Qz355 Qzee9 Qz96 Qzf08 Qzfac.
Import Qz11de Qz9b.
Import Qz11df Qz8a.

Import Qz769 Qz12c.
Import Qzfae Qz11e2.
Import Qz11e1 Qzfc5.
Import Qz11e0 Qz11e3 Qz11e4 Qz11e5 Qzd9f Qz141c.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Qz2ef Qz1d0 Qz30f Qz1e3 Qza0 Qz258 Qz257 Qzfc1 SiteEm Qzfc2 Qz8e.
Import Qz141f.
Definition expansion_result_length {F}:=@Qz141f.expansion_result_length F.
Theorem initialized_expansion_alignment {F}(start s t:state 64 F)ev rv:
mapped start ->reached Qz15.entry_call start expand_body s ->frame_record ev ->active_child s ev ->len_aligned s ev ->
evaluate(expand_body,s)=(Some(panSem.Return rv),t) ->len_aligned t ev.
Proof.
intros M At Fr Ev(len & L & Al) Run.
destruct(em_site_aligned Qz15.entry_call start s (proj1 M) eq_refl At)as(size & Sz & Bound & Align).
rewrite <-(n2w_w2n len)in L;rewrite <-(n2w_w2n size)in Sz.
pose proof(expansion_result_length s t ev (w2n len)(w2n size)rv (path_mapped _ _ _ _ M At) Fr Ev L Sz Run)as New.
exists(n2w(w2n len+w2n size));split;[exact New|].
rewrite w2n_n2w;change(dimword 64)with 18446744073709551616.
pose proof(N.div_mod (w2n len+w2n size)18446744073709551616 ltac:(discriminate))as E.
pose proof(N.div_mod (w2n len)32 ltac:(discriminate))as Ld;pose proof(N.div_mod (w2n size)32 ltac:(discriminate))as Sd.
pose proof(N.div_mod ((w2n len+w2n size)mod 18446744073709551616)32 ltac:(discriminate))as Dm.
pose proof(N.mod_lt ((w2n len+w2n size)mod 18446744073709551616)32 ltac:(discriminate))as Range;lia.
Qed.
End Qz1be6.

Module Qz1be7.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzd Qzf Qzb Qz2da Qz258 Qz256 Qzfa Qz9f4 Qzd9e Qz3c6 Qz1037 Qz136 Qz96 Qz12c Qzd9f Qzda2 Qz275 Qz2c4 Qz200 Qz206 Qz1d0 Qza0.
Open Scope N_scope.
Import Parameters.
Import Qzd80 Qzd8c Qzdfe Qz1e Qz257 ProtectedGlobal Qz255 Qz1a0 Qz9b Qz1e3.
Import Qze74 Qz361.
Import Qzee8 Qz4d0 Qz4c7 Qz12c Qz96.
Import Qzee9 Qzeeb Qze14 Qz489 Qze0d Qze13 Qz483 Qz2ef Qz1dd.
Import Qzeec Qz2e8 Qz2d0 Qz200 Qzee7 Qzeb Qz6f Qz487.
Import Qzef3 Qzef0.
Import Qzf0a Qzf09 PlacedSites Qzfe0 Qzfe1 Qz4d4 Qz4d6 Qzef4 Qze04 Qz2da Qz256 Qz258 Qzef2 Qzeed Qzf36 Qz788 Qzfec RunInvCont Qzfe3 Qz959 Qzfe5 SiteEm Qzfc1 Qzfaa Qzfd5 Qzfb3.
Import Qz1be6 Qzfc5 Qzda6 Qz769 Qzfac Qz102a Qz1038 Qzfe2 Qzfb0 Qzfcf Qzfce Qz15e Qzfbd Qzc4 Qz1e6 Qz1e8 Qz160 Qz505 Qzfd6 Qzfd7 Qzfc9 Qz1e2 Qza1 Qzfb1 Qz135 Qz133 Qzfbb Qz190 Qz36b Qz956 Qzb4 Qz248 Qz1029 Qz30f.
Import lemmas.
Import list.
Import alist.
Local Opaque guest_table guestAst evaluate dispatcher.
Theorem returndata_copy_span {F}(e u:state 64 F) q args(ev cur gas:word 64):
mapped e ->frame_record ev ->active_child e ev ->
gas_cell e ev 32=panSem.Word cur ->gas_cell e ev 64=panSem.Word gas ->w2n gas<=200000000 ->w2n cur mod 32=0 ->w2n cur<=scratchEnd ->
lreach(function_body guestFn_op_returndatacopy)e q u ->calls_here q(strlit "memcpy")args ->
placed_frame_buffer u ev ->forall dst src sz,extra.OPT_MMAP(eval u)args=Some[ValWord dst;ValWord src;ValWord sz] ->
w2n(load_table(memory u)ev 24)<=w2n dst /\w2n dst+w2n sz<=w2n(load_table(memory u)ev 24)+w2n(load_table(memory u)ev 32).
Proof.
intros M Fr Ev M32 M64 Gb Al Limit R Here Buf.
destruct(gas_cell e ev 16)as[sp0]eqn:S16;destruct(gas_cell e ev 24)as[mem]eqn:M24;destruct(gas_cell e ev 40)as[cap]eqn:M40.
destruct(frame_record_room ev Fr)as(Hi & _);change scratchEnd with 2965299200 in Hi.
pose proof(off_ne ev Fr)as NO.
assert(W0:Wst ev mem cur cap(globals e)e)by(split;[exact(proj1 M)|split;[exact M|repeat split;assumption]]).
unfold function_body in R;cbn[guestFn_op_returndatacopy body]in R.
(* mstart := stack_pop() *)
destruct(lreach_deccall _ _ _ _ _ _ _ _ R)as[(-> & _)|(b1 & ls1 & rt1 & v1 & z1 & En1 & E1 & Sh1 & R1)];[notsite Here|].
destruct(W_pop ev mem cur cap _ e b1 ls1 rt1(strlit "mstart")v1 z1 sp0 W0 Fr Ev S16 En1 E1)as(W1 & S1 & G1).
destruct(shape_is_quad v1 Sh1)as(a & b & c & d & ->).
set(s1:=set_var _ _ _)in R1,W1,S1.
(* rstart := stack_pop() *)
destruct(lreach_deccall _ _ _ _ _ _ _ _ R1)as[(-> & _)|(b2 & ls2 & rt2 & v2 & z2 & En2 & E2 & Sh2 & R2)];[notsite Here|].
destruct(W_pop ev mem cur cap _ s1 b2 ls2 rt2(strlit "rstart")v2 z2 _ W1 Fr Ev S1 En2 E2)as(W2 & S2 & G2).
set(s2:=set_var _ _ _)in R2,W2,S2.
(* size := stack_pop() *)
destruct(lreach_deccall _ _ _ _ _ _ _ _ R2)as[(-> & _)|(b3 & ls3 & rt3 & v3 & z3 & En3 & E3 & Sh3 & R3)];[notsite Here|].
destruct(W_pop ev mem cur cap _ s2 b3 ls3 rt3(strlit "size")v3 z3 _ W2 Fr Ev S2 En3 E3)as(W3 & S3 & G3).
destruct(shape_is_quad v3 Sh3)as(h & i & j & k & ->).
set(s3:=set_var _ _ _)in R3,W3,S3.
assert(Lm3:FLOOKUP(locals s3)(strlit "mstart")=Some(quad a b c d)).
{ unfold s3;rewrite cont_key by discriminate;unfold s2;rewrite cont_key by discriminate;unfold s1;exact(cont_here _ _ _ _). }
assert(Lz3:FLOOKUP(locals s3)(strlit "size")=Some(quad h i j k))by(unfold s3;exact(cont_here _ _ _ _)).
assert(Dsat:FLOOKUP guest_table(strlit "sat_word")=Some([(strlit "v",quad_shape)],(function_body guestFn_sat_word,One)))by(vm_compute;reflexivity).
assert(Dc1:FLOOKUP guest_table(strlit "extend_memory_cost1")=Some([(strlit "start",quad_shape);(strlit "size",quad_shape)],(function_body guestFn_extend_memory_cost1,Comb[One;One])))by(vm_compute;reflexivity).
(* n := sat_word(size) *)
destruct(lreach_deccall _ _ _ _ _ _ _ _ R3)as[(-> & _)|(b4 & ls4 & rt4 & v4 & z4 & En4 & E4 & Sh4 & R4)];[notsite Here|].
destruct(W_reader ev mem cur cap _ s3(strlit "sat_word")_ b4 ls4 rt4(strlit "n")v4 z4 W3 ltac:(vm_compute;reflexivity)En4 E4)as(W4 & Mz4).
destruct(entry_locals s3 _ _ b4 ls4 rt4 _ _ _[quad h i j k](proj1 W3)Dsat En4 ltac:(cbn[extra.OPT_MMAP eval];rewrite Lz3;reflexivity))as(-> & ->).
assert(FLv:FLOOKUP(locals(set_locals(FEMPTY |++ ZIP(MAP fst [(strlit "v",quad_shape)],[quad h i j k]))(dec_clock s3)))(strlit "v")=Some(call_value h i j k))
by(cbn[set_locals locals ZIP MAP fst];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
pose proof(sat_word_result _ z4 h i j k v4 FLv E4)as ->.
set(s4:=set_var _ _ _)in R4,W4.
(* w := words_of(n) *)
destruct(lreach_deccall _ _ _ _ _ _ _ _ R4)as[(-> & _)|(b5 & ls5 & rt5 & v5 & z5 & En5 & E5 & Sh5 & R5)];[notsite Here|].
destruct(W_reader ev mem cur cap _ s4(strlit "words_of")_ b5 ls5 rt5(strlit "w")v5 z5 W4 ltac:(vm_compute;reflexivity)En5 E5)as(W5 & Mz5).
destruct v5 as[[wv]|fs5|nm5 fs5];try discriminate Sh5.
set(s5:=set_var _ _ _)in R5,W5.
assert(Lm5:FLOOKUP(locals s5)(strlit "mstart")=Some(quad a b c d))by(unfold s5,s4;rewrite !cont_key by discriminate;exact Lm3).
assert(Lz5:FLOOKUP(locals s5)(strlit "size")=Some(quad h i j k))by(unfold s5,s4;rewrite !cont_key by discriminate;exact Lz3).
assert(Ln5:FLOOKUP(locals s5)(strlit "n")=Some(ValWord(saturated_operand h i j k)))by(unfold s5;rewrite cont_key by discriminate;unfold s4;exact(cont_here _ _ _ _)).
(* x := extend_memory_cost1(mstart,size) *)
destruct(lreach_deccall _ _ _ _ _ _ _ _ R5)as[(-> & _)|(b6 & ls6 & rt6 & v6 & z6 & En6 & E6 & Sh6 & R6)];[notsite Here|].
destruct(W_reader ev mem cur cap _ s5(strlit "extend_memory_cost1")_ b6 ls6 rt6(strlit "x")v6 z6 W5 ltac:(vm_compute;reflexivity)En6 E6)as(W6 & Mz6).
destruct(entry_locals s5 _ _ b6 ls6 rt6 _ _ _[quad a b c d;quad h i j k](proj1 W5)Dc1 En6 ltac:(cbn[extra.OPT_MMAP eval];rewrite Lm5,Lz5;reflexivity))as(-> & ->).
pose proof E6 as Q6;apply quote_one_size in Q6;[|exact(proj1 W5)];destruct Q6 as(fee & dl & -> & Bd).
assert(Cov:fee<>gas_ceiling_word ->saturated_operand h i j k=n2w 0 \/
w2n(saturated_operand a b c d)+w2n(saturated_operand h i j k)<=w2n cur+w2n dl).
{ destruct W5 as(C5 & M5 & G5 & C24 & C32 & C40).
refine(single_range_fits _ z6 ev cur a b c d h i j k fee dl(M5:mapped(set_locals _(dec_clock s5)))Fr _ C32 Al _ _ E6);
[unfold active_child;cbn[globals set_locals dec_clock set_clock];rewrite G5;exact Ev|
cbn[set_locals locals ZIP MAP fst];rewrite FLOOKUP_FUPDATE_LIST;reflexivity|
cbn[set_locals locals ZIP MAP fst];rewrite FLOOKUP_FUPDATE_LIST;reflexivity]. }
set(s6:=set_var _ _ _)in R6,W6.
(* gas cell through the prefix *)
assert(Gas6:gas_cell s6 ev 64=panSem.Word gas).
{ unfold gas_cell,s6;cbn[memory set_var set_locals];rewrite Mz6;unfold s5;cbn[memory set_var set_locals];rewrite Mz5;
unfold s4;cbn[memory set_var set_locals];rewrite Mz4;unfold s3;cbn[memory set_var set_locals];rewrite G3;
unfold s2;cbn[memory set_var set_locals];rewrite G2;unfold s1;cbn[memory set_var set_locals];rewrite G1;exact M64. }
assert(Lw6:FLOOKUP(locals s6)(strlit "w")=Some(ValWord wv))by(unfold s6;rewrite cont_key by discriminate;unfold s5;exact(cont_here _ _ _ _)).
assert(Lx6:FLOOKUP(locals s6)(strlit "x")=Some(panSem.RStruct[ValWord fee;ValWord dl]))by(unfold s6;exact(cont_here _ _ _ _)).
(* cost := add_sat(3+3w, x.0) *)
destruct(lreach_deccall _ _ _ _ _ _ _ _ R6)as[(-> & _)|(b7 & ls7 & rt7 & v7 & z7 & En7 & E7 & Sh7 & R7)];[notsite Here|].
destruct(W_reader ev mem cur cap _ s6(strlit "add_sat")_ b7 ls7 rt7(strlit "cost")v7 z7 W6 ltac:(vm_compute;reflexivity)En7 E7)as(W7 & Mz7).
assert(Dadd:FLOOKUP guest_table(strlit "add_sat")=Some([(strlit "a",One);(strlit "b",One)],(function_body guestFn_add_sat,One)))by(vm_compute;reflexivity).
pose proof En7 as(vs7 & A7 & _ & _).
cbn[extra.OPT_MMAP eval]in A7;rewrite Lw6,Lx6 in A7;cbn in A7.
destruct(entry_locals s6 _ _ b7 ls7 rt7 _ _ _ vs7(proj1 W6)Dadd En7 A7)as(-> & ->).
injection A7 as <-.
lazymatch type of E7 with evaluate(_,?en)=_=>set(aen:=en)in E7 end.
assert(Hb:has_word aen(strlit "b")fee)by(unfold aen,has_word;cbn[set_locals locals ZIP MAP fst];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(Ha:exists xa,has_word aen(strlit "a")xa)by(eexists;unfold aen,has_word;cbn[set_locals locals ZIP MAP fst];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
destruct Ha as(xa & Ha).
destruct v7 as[[tot]|fs7|nm7 fs7];try discriminate Sh7.
set(s7:=set_var _ _ _)in R7,W7.
assert(Gas7:gas_cell s7 ev 64=panSem.Word gas)by(unfold gas_cell,s7;cbn[memory set_var set_locals];rewrite Mz7;exact Gas6).
(* charge_gas(cost) *)
destruct(lreach_seq _ _ _ _ _ R7)as[(-> & _)|[Rl|(w8 & E8 & R8)]];[notsite Here|apply lreach_plain in Rl;subst q;notsite Here|].
destruct(call_none _ _ _ _ E8)as(b8 & ls8 & rt8 & v8 & z8 & En8 & Eb8 & ->).
assert(Dcg:FLOOKUP guest_table(strlit "charge_gas")=Some([(strlit "amount",One)],(function_body guestFn_charge_gas,One)))by(vm_compute;reflexivity).
destruct(entry_locals s7 _ _ b8 ls8 rt8 _ _ _[ValWord tot](proj1 W7)Dcg En8 ltac:(cbn[extra.OPT_MMAP eval];unfold s7;rewrite cont_here;reflexivity))as(-> & ->).
lazymatch type of Eb8 with evaluate(_,?en)=_=>set(gen:=en)in Eb8 end.
destruct W7 as(C7 & M7 & G7 & C24_7 & C32_7 & C40_7).
assert(EvG:FLOOKUP(globals gen)(strlit "ev")=Some(ValWord ev))by(unfold gen;cbn[globals set_locals dec_clock set_clock];rewrite G7;exact Ev).
assert(Amt:has_word gen(strlit "amount")tot)by(unfold gen,has_word;cbn[set_locals locals ZIP MAP fst];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(Ld:eval gen(gas_load(strlit "ev")64)=Some(ValWord gas)).
{ apply(frame_slot_read gen ev 64 gas EvG);[exact(scalar_frame_access gen ev 64(M7:mapped gen)Fr ltac:(lia)eq_refl)|exact Gas7]. }
destruct(charge_gas_debit gen z8 ev gas tot v8 EvG Amt Ld Eb8)as(after & _ & Debit).
assert(Fin:fee<>gas_ceiling_word).
{ intro Ff;subst fee;destruct(decide(ValWord tot=ValWord gas_ceiling_word))as[Eq|NE].
- injection Eq as ->;change(w2n gas_ceiling_word)with 18446744073709551615 in Debit;lia.
- destruct(nonsaturated_add_extent aen z7 xa gas_ceiling_word(ValWord tot)Ha Hb E7 NE)as(sum & Es & Ex);injection Es as <-.
change(w2n gas_ceiling_word)with 18446744073709551615 in Ex;pose proof(w2n_lt tot);change(dimword 64)with 18446744073709551616 in *;lia. }
destruct(charge_gas_frame gen z8 ev v8 EvG Eb8)as(Gz8 & Mz8).
set(s8:=set_locals(locals s7)z8)in R8.
assert(W8:Wst ev mem cur cap(globals e)s8).
{ split;[unfold s8;cbn[code set_locals];rewrite(evaluate_code_invariant _ _ _ _ Eb8);exact C7|].
split;[exact(mapped_preserved _ _ _ _ Eb8(M7:mapped gen))|].
split;[unfold s8;cbn[globals set_locals];rewrite Gz8;exact G7|].
unfold gas_cell,s8;cbn[memory set_locals];rewrite !Mz8 by(apply NO;lia);repeat split;assumption. }
assert(Lx8:FLOOKUP(locals s8)(strlit "x")=Some(panSem.RStruct[ValWord fee;ValWord dl]))by(unfold s8,s7;cbn[set_locals locals];rewrite cont_key by discriminate;exact Lx6).
(* rs := sat_word(rstart); endp := add_sat(rs,n) *)
destruct(lreach_deccall _ _ _ _ _ _ _ _ R8)as[(-> & _)|(b9 & ls9 & rt9 & v9 & z9 & En9 & E9 & Sh9 & R9)];[notsite Here|].
destruct(W_reader ev mem cur cap _ s8(strlit "sat_word")_ b9 ls9 rt9(strlit "rs")v9 z9 W8 ltac:(vm_compute;reflexivity)En9 E9)as(W9 & Mz9).
set(s9:=set_var _ _ _)in R9,W9.
destruct(lreach_deccall _ _ _ _ _ _ _ _ R9)as[(-> & _)|(b10 & ls10 & rt10 & v10 & z10 & En10 & E10 & Sh10 & R10)];[notsite Here|].
destruct(W_reader ev mem cur cap _ s9(strlit "add_sat")_ b10 ls10 rt10(strlit "endp")v10 z10 W9 ltac:(vm_compute;reflexivity)En10 E10)as(W10 & Mz10).
set(s10:=set_var _ _ _)in R10,W10.
assert(Lx10:FLOOKUP(locals s10)(strlit "x")=Some(panSem.RStruct[ValWord fee;ValWord dl]))by(unfold s10,s9;rewrite !cont_key by discriminate;exact Lx8).
(* return-buffer guard *)
destruct(lreach_seq _ _ _ _ _ R10)as[(-> & _)|[Rl|(w11 & E11 & R11)]];[notsite Here| |].
{ destruct(lreach_if _ _ _ _ _ _ Rl)as[(-> & _)|(gw & _ & Rb)];[notsite Here|].
destruct(negb _);apply lreach_leaf in Rb;[subst q;notsite Here|(let r0:=fresh in let w0:=fresh in let L0:=fresh in intros r0 w0 L0;inversion L0)|subst q;notsite Here|(let r0:=fresh in let w0:=fresh in let L0:=fresh in intros r0 w0 L0;inversion L0)]. }
apply if_raise_none in E11;subst w11.
(* extend_memory(x.1) *)
destruct(lreach_seq _ _ _ _ _ R11)as[(-> & _)|[Rl|(w12 & E12 & R12)]];[notsite Here|apply lreach_plain in Rl;subst q;notsite Here|].
destruct(call_none _ _ _ _ E12)as(b12 & ls12 & rt12 & v12 & z12 & En12 & Eb12 & ->).
assert(Dem:FLOOKUP guest_table(strlit "extend_memory")=Some([(strlit "expand_by",One)],(function_body guestFn_extend_memory,One)))by(vm_compute;reflexivity).
destruct(entry_locals s10 _ _ b12 ls12 rt12 _ _ _[ValWord dl](proj1 W10)Dem En12 ltac:(cbn[extra.OPT_MMAP eval];rewrite Lx10;reflexivity))as(-> & ->).
lazymatch type of Eb12 with evaluate(_,?en)=_=>set(een:=en)in Eb12 end.
change(evaluate(expand_body,een)=(Some(panSem.Return v12),z12))in Eb12.
destruct W10 as(C10 & M10 & G10 & C24_10 & C32_10 & C40_10).
assert(Ge:globals een=globals e)by exact G10.
assert(Amount:has_word een(strlit "expand_by")dl)by(unfold een,has_word;cbn[set_locals locals ZIP MAP fst];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(T32:gas_cell z12 ev 32=panSem.Word(cur+dl)%w).
{ rewrite <-(n2w_w2n cur),<-(n2w_w2n dl),word_add_n2w.
eapply(expansion_result_length een z12 ev (w2n cur)(w2n dl) v12 M10 Fr);[unfold active_child;rewrite Ge;exact Ev|now rewrite n2w_w2n|now rewrite n2w_w2n|exact Eb12]. }
assert(Te:active_child z12 ev).
{ unfold active_child;rewrite(expansion_export een z12 (strlit "ev")v12 ltac:(cbn;auto 12) C10 Eb12),Ge;exact Ev. }
set(s12:=set_locals(locals s10)z12)in R12.
assert(Ln12:FLOOKUP(locals s12)(strlit "n")=Some(ValWord(saturated_operand h i j k))).
{ unfold s12;cbn[set_locals locals];unfold s10,s9;rewrite !cont_key by discriminate;unfold s8,s7;cbn[set_locals locals];
rewrite !cont_key by discriminate;unfold s6,s5;rewrite !cont_key by discriminate;unfold s4;exact(cont_here _ _ _ _). }
assert(Lm12:FLOOKUP(locals s12)(strlit "mstart")=Some(quad a b c d)).
{ unfold s12;cbn[set_locals locals];unfold s10,s9;rewrite !cont_key by discriminate;unfold s8,s7;cbn[set_locals locals];
rewrite !cont_key by discriminate;unfold s6;rewrite cont_key by discriminate;exact Lm5. }
(* if n<>0: ms := sat_word(mstart); memcpy *)
destruct(lreach_seq _ _ _ _ _ R12)as[(-> & _)|[Rl|(w13 & E13 & R13)]];[notsite Here| |].
2:{ destruct(lreach_seq _ _ _ _ _ R13)as[(-> & _)|[Rl|(w14 & _ & Rr)]];[notsite Here|apply lreach_plain in Rl;subst q;notsite Here|].
apply lreach_leaf in Rr;[subst q;notsite Here|(let r0:=fresh in let w0:=fresh in let L0:=fresh in intros r0 w0 L0;inversion L0)]. }
destruct(lreach_if _ _ _ _ _ _ Rl)as[(-> & _)|(gw & Gw & Rb)];[notsite Here|].
destruct(negb(bool_decide(gw=n2w 0)))eqn:Nz.
2:{ apply lreach_leaf in Rb;[subst q;notsite Here|(let r0:=fresh in let w0:=fresh in let L0:=fresh in intros r0 w0 L0;inversion L0)]. }
destruct(lreach_deccall _ _ _ _ _ _ _ _ Rb)as[(-> & _)|(b14 & ls14 & rt14 & v14 & z14 & En14 & E14 & Sh14 & R14)];[notsite Here|].
apply lreach_plain2 in R14;destruct R14 as(-> & ->).
assert(C12:code s12=guest_table)by(unfold s12;cbn[code set_locals];rewrite(evaluate_code_invariant _ _ _ _ Eb12);exact C10).
destruct(entry_locals s12 _ _ b14 ls14 rt14 _ _ _[quad a b c d]C12 Dsat En14 ltac:(cbn[extra.OPT_MMAP eval];rewrite Lm12;reflexivity))as(-> & ->).
assert(FLm:FLOOKUP(locals(set_locals(FEMPTY |++ ZIP(MAP fst [(strlit "v",quad_shape)],[quad a b c d]))(dec_clock s12)))(strlit "v")=Some(call_value a b c d))
by(cbn[set_locals locals ZIP MAP fst];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
pose proof(sat_word_result _ z14 a b c d v14 FLm E14)as ->.
destruct(reader_keep s12 z14(strlit "sat_word")_ _ _ _ _ ltac:(vm_compute;reflexivity)C12 En14 E14)as(Mz14 & Gz14).
assert(NZ:saturated_operand h i j k<>n2w 0).
{ intro Z;cbn[eval]in Gw;rewrite Ln12,Z in Gw;vm_compute in Gw;injection Gw as <-;vm_compute in Nz;discriminate Nz. }
destruct(Cov Fin)as[Z|Le];[contradiction|].
set(u:=set_var(strlit "ms")(ValWord(saturated_operand a b c d))(set_locals(locals s12)z14)).
set(mem_now:=load_table(memory u)ev 24).
assert(U24:gas_cell u ev 24=panSem.Word mem_now)by apply load_cell_word.
assert(U32:gas_cell u ev 32=panSem.Word(cur+dl)%w)by(unfold gas_cell,u;cbn[memory set_var set_locals];rewrite Mz14;unfold s12;cbn[memory set_locals];exact T32).
assert(Evu:active_child u ev)by(unfold active_child,u;cbn[globals set_var set_locals];rewrite Gz14;unfold s12;cbn[globals set_locals];exact Te).
change(w2n cur<=2965299200)in Limit.
assert(Lw:w2n(cur+dl)%w=w2n cur+w2n dl)by(apply wadd;change(dimword 64)with 18446744073709551616;lia).
cbn[calls_here]in Here;destruct Here as[_ Ea];subst args.
intros dst src sz A;destruct(mmap3 _ _ _ _ _ _ _ A)as(A1 & _ & A3).
destruct(add_inputs _ _ _ _ A1)as(aa1 & bb1 & L1 & B1 & Ed);injection Ed as ->.
pose proof(ev_load _ ev 24 _ mem_now Evu L1 U24)as Ha1;injection Ha1 as ->.
unfold u in B1;cbn[eval]in B1;rewrite cont_here in B1;injection B1 as <-.
unfold u in A3;cbn[eval]in A3;rewrite cont_key in A3 by discriminate;rewrite Ln12 in A3;injection A3 as <-.
assert(End:load_table(memory u)ev 32=(cur+dl)%w)by(unfold load_table;unfold gas_cell in U32;rewrite U32;reflexivity).
change(placed_frame_buffer u ev)in Buf;destruct Buf as(ptr & Ptr & BaseLow & Length & Fit);rewrite End,Lw in Length.
assert(Sum:w2n(mem_now+saturated_operand a b c d)%w=w2n mem_now+w2n(saturated_operand a b c d)).
{ apply wadd;unfold mem_now;pose proof(w2n_lt ptr);lia. }
rewrite End,Lw;fold mem_now;rewrite Sum;lia.
Qed.
End Qz1be7.

Module Qz1be8.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Qz11be Qz11ad Qzef0 Qzf0e Qz2d0 Qzd9f Qz12c Qz10e5 Qz258 Qz3c6 Qz192f Qz483 Qzf Qz1d0 Qzd.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Definition buffered_keys:=List.map strlit ["ev";"cur_cont";"evm_empty";"frame_mem_ptr";"scratch_ptr"].
Lemma buffered_cells_transfer {F}(s t:state 64 F) ev rec:
(forall k,List.In k buffered_keys ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->
(forall off,off<=232 ->gas_cell t ev off=gas_cell s ev off) ->buffered_stack s ev rec ->buffered_stack t ev rec.
Proof.
intros Keys Field ((Ev & Cur & (w & Ew) & base & ht & cap & fp & sp & B & H & C & Rest) & Buf).
split;[unfold startup_stack,active_child,empty_word,placed_stack|].
- rewrite !Keys by(cbn;tauto);split;[exact Ev|split;[exact Cur|split;[exists w;exact Ew|]]].
exists base,ht,cap,fp,sp;rewrite !Field by lia;exact(conj B(conj H(conj C Rest))).
- apply(buffer_fields_transfer s t ev);[apply Keys;cbn;tauto|intros i I;apply Field;unfold buffer_offset in I;lia|exact Buf].
Qed.
Definition temporary_heap_builtin f:=bool_decide(f=strlit "alloc") || bool_decide(f=strlit "heap_mark") || bool_decide(f=strlit "heap_release").
Lemma temporary_builtin_checks f:temporary_heap_builtin f=true ->
returning_memory_reader 6 f=true /\primitive_evm_safe_callee 6 f=true /\
List.forallb(fun k=>preserves_key k 7 f)buffered_keys=true.
Proof.
unfold temporary_heap_builtin;rewrite !Bool.orb_true_iff,!bool_decide_spec;
intros[[->| ->]| ->];vm_compute;repeat split;reflexivity.
Qed.
Theorem temporary_heap_buffered {F}(s t:state 64 F)f (vs:list(panSem.v 64))(b:prog 64) ls rt r ev rec:
temporary_heap_builtin f=true ->code s=guest_table ->lookup_code guest_table f vs=Some(b,(ls,rt)) ->
evaluate(b,s)=(r,t) ->finish_or_error r ->buffered_stack s ev rec ->buffered_stack t ev rec.
Proof.
intros Built C Found Run Flow;destruct(temporary_builtin_checks _ Built)as(Read & NoErr & K).
apply(buffered_cells_transfer s t ev rec).
- intros key I;exact(preserves_key_sound key 7 f ((proj1(List.forallb_forall _ _))K key I) vs b ls rt Found s t r C Run).
- destruct r as[[| | | |rv|tag ex|evt]|];try contradiction.
+ intros off _;unfold gas_cell;set(addr:=(ev+n2w off)%w).
exact(returning_memory_reader_sound b s (word_points_to addr(memory s addr)) 6 C f vs b ls rt Read Found s t rv(reached_root _ _) Run eq_refl).
+ change(tag=strlit "EvmErr")in Flow;subst tag;exfalso.
exact(primitive_evm_safe_callee_sound 6 f NoErr vs b ls rt Found s t ex C Run).
Qed.
End Qz1be8.

Module Qz1be9.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz15 Qzf Qz1d0 Qz207 Qz70 Qz2c4 Qzf58 Qz2df Qza0 Qzd9f Qz11c1 Qzfc5 Qz200.

Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz351 Qz350 Qz206.
Definition dispatch_edges:=Qz13d5.dispatch_edges.
Example dispatch_iteration_route:unique_route dispatch_edges (invokes_name(strlit "op_dispatch")) frame_iteration frame_dispatch_call.
Proof. exact (@Qz13d5.dispatch_iteration_route). Qed.
Lemma first_frame_edge {F} p q (s u:state 64 F):
p<>q ->child_run(Seq p q)s p u ->state_frame u=state_frame s.
Proof. exact (Qz13d5.first_frame_edge p q s u). Qed.
Lemma decl_frame_edge {F}k sh e p(s u:state 64 F):
child_run(Dec k sh e p)s p u ->state_frame u=state_frame s.
Proof. exact (Qz13d5.decl_frame_edge k sh e p s u). Qed.
Lemma if_frame_edge {F}g p q t(s u:state 64 F):
child_run(If g p q)s t u ->state_frame u=state_frame s.
Proof. exact (Qz13d5.if_frame_edge g p q t s u). Qed.
Lemma dispatch_route_frame {F}(s t:state 64 F):
follows_route dispatch_edges frame_iteration s frame_dispatch_call t ->state_frame t=state_frame s.
Proof. exact (Qz13d5.dispatch_route_frame s t). Qed.
End Qz1be9.

Module Qz1bea.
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
Import Qz6f Qzeb Qzd Qzf Qz4cf Qz4d4 Qzc4 Qz11.
Open Scope N_scope.
Import Qzb Qz1e Qz12c Qz12b Qz190 Qz136 Qz352 Qz960 Qz4ff.
Import Qz423 Qz1ba Qz9d Qz9c Qzb4 Qz22 Qz8e.
Import Qz972 Qz277 Qz27c Qz99 Qzc7 Qz1d0 Qza8 Qz278.
Import Qz982 Qze06 Qz27b Qz1d1 Qz24e Qz2e3 Qza1 Qza2 Qz4fe Qz2ce Qz36b Qz1db Qz209 Qzb0 Qz250 Qz34d Qz311 Qze07 Qz1e2.
Import Qze08.
Import alignment.
Import Qze09 Qzdac Qzdab Qz1dd Qz2ef Qz1e3 Qzaf Qz769 Qzda6 Qz191 Qz26 Qz96 Qz2d2 Qz4ae Qz2d0 Qze06 Qz15 Qz377 Qz1d0.
Import SourceSemantics Parameters.
Import Qze0a Qze05.
Import Qz4f7 Qze0c Qzddc Qzdd4 Qz1a0 Qz4f8.
Import Qz258 Qz18e Qzf0c Qzecf Qzf0e Qzdff Qze0d Qzf14 Qzf64 Qzf65 Qzf11 Qzf1f Qzddd Qzf67 Qz257 ProtectedGlobal Qza12 Qza0c Qza0f Qze32.
Import Qzf74 Qzf73 Qzf77 Qz2d4.
Import Qzf78 Qzda3.
Import Qzf76 Qzf75 Qzf57.
Import Qzf7b.
Import Qza0 Qza1.
Import Qzf7f Qz986 Qz490.
Import Qzf7d Qzf69 Qz1d1 Qz24e Qzf7a.
Import Qzf81 Qz30f Qz489.
Import Qz255 Qzf86 Qz985 Qzf83 Qzf82 Qz256 Qz2da Qzc4.
Import Qzf80 Qzf87 Qz505 Qz279.
Import Qzf9a Qzf9b Qz19f.
Import Qzf85 Qzf9c.
Import Qzfa2 Qzf9d.
Import Qz822 Qzee9 Qzfa4 Qzf98 Qz197 Qzb4.
Import Qzd9f Qz355 Qzed Qz25f Qz2e9 Qzdfe.
Import Qzf38 Qzf33 Qzef0.
Import Qzfc5 Qz1bdb Qzfaa Qz1bd4 Qzda6 Qz769 Qz11be Qz11ad Qz1bdc Qz11c0 Qzfab Qzfac Qz141a Qz141b Qz141c Qz1bd3.
Lemma expansion_stack_memory {F}(s t:state 64 F)ev rec:
frame_record ev ->guest_arenas t ->
(forall k,List.In k expansion_global_keys ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->
expansion_memory s t ev ->startup_stack s ev rec ->startup_stack t ev rec.
Proof.
intros Fr (h & fp & top & (Hp & Fp & Top) & _ & _ & Start & Order & Roof & _) Keys (Heap & High) (Ev & Cur & Empty & Stack).
assert(Field:forall off,List.In off [8;16;168;176;232] ->gas_cell t ev off=gas_cell s ev off).
{ intros off I;unfold gas_cell;apply High;[destruct Fr as(_ & Fit & _);change(w2n ev+280<=2965299200)in Fit;rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;cbn in I;intuition lia);lia| |];intro E;apply Qzb4.offset_equal in E;change(dimword 64)with 18446744073709551616 in *;cbn in I;intuition lia. }
split;[unfold active_child;rewrite Keys by(cbn;auto 9);exact Ev|split;[rewrite Keys by(cbn;auto 9);exact Cur|split;[destruct Empty as(v & Ve);exists v;rewrite Keys by(cbn;auto 9);exact Ve|]]].
destruct Stack as(base & height & cap & old & sp & B & S & C & Le & Cap & Place & Bound & OldTop & _ & _ & _ & Upper).
rewrite Keys in Top by(cbn;auto 9);rewrite OldTop in Top;injection Top as <-.
exists base,height,cap,fp,sp;rewrite !Field by(cbn;auto 6);split;[exact B|split;[exact S|split;[exact C|]]].
repeat first[assumption|split|rewrite Keys by(cbn;auto 9)].
Qed.
Theorem buffered_expansion_stack {F}(v out:state 64 F) ev rec amount val:
mapped v ->frame_record ev ->guest_arenas v ->
placed_frame_buffer v ev ->has_word v(strlit "expand_by")amount ->
w2n(load_table(memory v)ev 32)+w2n amount+1024<dimword 64 ->
startup_stack v ev rec ->evaluate(expand_body,v)=(Some(panSem.Return val),out) ->startup_stack out ev rec.
Proof.
intros Mv Ev Arena (fp & Fp & Floor & Length & Cap) Sz Safe Stack Expand.
destruct(classic(amount=n2w 0))as[->|Nonzero].
- apply(startup_stack_data v out ev rec);[|exact Stack]. pose proof(zero_expansion_frame v out _ Sz Expand)as E;change(memory_globals(state_frame out)=memory_globals(state_frame v));now rewrite E.
- pose proof Stack as(Active & _ & _ & _ & _ & _ & f & sp & _ & _ & _ & _ & _ & _ & _ & Sp & Fp' & Floor' & Ord & Below).
rewrite Fp in Fp';injection Fp' as <-.
apply(expansion_stack_memory v out ev rec Ev (expansion_arenas v out val Mv Arena Expand)).
+ intros key Key;exact(expansion_export v out key val Key (proj1 Mv) Expand).
+ set(base:=load_table(memory v)ev 24)in *;set(len:=load_table(memory v)ev 32)in *;set(cap:=load_table(memory v)ev 40)in *.
assert(B:gas_cell v ev 24=Word(n2w(w2n base)))by(rewrite n2w_w2n;apply load_cell_word).
assert(L:gas_cell v ev 32=Word(n2w(w2n len)))by(rewrite n2w_w2n;apply load_cell_word).
assert(C:gas_cell v ev 40=Word(n2w(w2n cap)))by(rewrite n2w_w2n;apply load_cell_word).
assert(Sz':has_word v(strlit "expand_by")(n2w(w2n amount)))by(now rewrite n2w_w2n).
assert(NZ:n2w(w2n amount)<>(n2w 0:word 64))by(now rewrite n2w_w2n).
destruct(N.le_gt_cases (w2n len+w2n amount)(w2n cap))as[Within|Grow].
* exact(within_expansion_memory v out ev
(w2n base)(w2n len)(w2n cap)(w2n amount) val Mv Ev Active B L C Sz' NZ Floor Within ltac:(lia) Expand).
* exact(growing_expansion_memory v out ev
(w2n base)(w2n len)(w2n cap)(w2n amount)fp sp val Mv Ev Active Arena B L C Sz' NZ Fp Sp Ord ltac:(lia) Floor Cap Grow Safe Expand).
+ exact Stack.
Qed.
End Qz1bea.

Module Qz1beb.
Import Base.
Import words.
Import panSem panProps.
Import ffi.
Import Ast GasLimit.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Submission.
Import Qz1e Qz15 Qzd Qzf Qz1d0 Qz26 Qz11c Qz11d Qz139 Qz87e Qz37a Qz8e2 Qz10f1 Qz1057 Qze73 Qz77f Qz94f Qz71c Qz0 Qz751 Qz746 Qz73f.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Qz13b3 Qz1308 Qz130b Qz12f2 Qzcf0.
Import Qz1bae.

Import Qz1bba.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz15 Qzd Qzf Qz1e Qz136 Qz96 Qz2d0 Qz12c Qz9f5 Qz9f4 Qz9f6 Qzd9f Qz312 Qz2c4 Qz1d0 Qz1dd Qz1e3 Qz9e8 Qz207 Qz206 Qz2df Qz6f Qzeb Qz70 Qz4f8 Qz36b Qzda1 Qz964 Qza0 Qz2c1 Qzc7 Qz1e2 Qzb.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qzd80.
Import Qzf15 Qz200 Qzef2 Qzeeb Qz136 Qz96 Qz2ef Qz482 Qz203 Qz206 Qz47f Qz8a Qzf16 Qza1 Qzfa Qzeec.
Import Parameters.
Import Qzf4d Qzf4f Qzf33 Qzf38 Qzf4b Qzf56 Qzf54 Qzf40 Qzf0e Qzd81.
Import Qzf57.
Import Qz310 Qz342 Qz33f Qz7ad Qzf58.
Import Qzf59.
Import Qz30f Qz248 Qz351 Qz350 Qzf5a Qz33d Qz33e Qzf5b Qz50f.
Import Qzf5c Qzf5d Qzf11 Qze73.
Import Qz47d Qz202 Qz203.
Import Qzf63 Qzf60 Qz7f8 Qz7f7 Qz7b2 Qzf61 Qz257 Qz37d.
Import Qz13b7 Qz4a9 Qz477 Qz209 Qze0d Qzf62.
Import SourceSemantics.
Import Qzf62 Qz87a Qz87e Qz46a Qz26 Qz45f Qz7ca.
Local Opaque guestAst.


Import Qz1bc5.
Import Qz1bc8 Qz1bc9 Qz26 Qz45f Qzcbd Qz1e.
Import Qz1bca Qz1bcb Qz1719.
Import Qz1bcc Qz1bd0.
Import Qz1bd1 Qz1bd2 Qz1bd3 Qz1bd5 Qzfaa Qzfb4 Qzfc5 Qz1bd4 Qzaf Qz2ce Qz769.
Import Qz1bd6 Qz1bd9.
Import HostMemory.
Import Qz1bda Qz1bdb Qz192f Qz483 Qz489 Qz30f.
Import Qz1bb9 Qz1bd7 Qz95 Qz1bcb Qz11ad Qz1bdc Qz1bd8.
Import Qz1bdd Qz1bea Qz11c0 Qz11be Qz505 Qz506 Qzeed Qzef2 Qzef4 Qzef0 Qz258 Qzef3 ProtectedGlobal Qz2d0.
Section Handler.
Context {input:InputBlob} {ctxt:list (stcname * struct_info)} {s0:state 64 HostMemory.HostMemory} {k:N}.
Let start:=set_clock k s0.
Hypothesis D:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0.
Hypothesis M:mapped start.
Hypothesis Pairs:checked_live_saved_pairs start.
Variable s:state 64 HostMemory.HostMemory.
Hypothesis At:reached Qz15.entry_call start frame_dispatch_call s.
Variables ev rec:word 64.
Hypothesis Fr:frame_record ev.
Let P:=fun x:state 64 HostMemory.HostMemory=>buffered_stack x ev rec.




End Handler.
End Qz1beb.

Module Qz1bec.
Import Base.
Import words.
Import panSem panProps.
Import ffi.
Import Ast GasLimit.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Submission.
Import Qz1e Qz15 Qzd Qzf Qz1d0 Qz26 Qz11c Qz11d Qz139 Qz87e Qz37a Qz8e2 Qz10f1 Qz1057 Qze73 Qz77f Qz94f Qz71c Qz0 Qz751 Qz746 Qz73f.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Qz13b3 Qz1308 Qz130b Qz12f2 Qzcf0.
Import Qz1bae.

Import Qz1bba.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz15 Qzd Qzf Qz1e Qz136 Qz96 Qz2d0 Qz12c Qz9f5 Qz9f4 Qz9f6 Qzd9f Qz312 Qz2c4 Qz1d0 Qz1dd Qz1e3 Qz9e8 Qz207 Qz206 Qz2df Qz6f Qzeb Qz70 Qz4f8 Qz36b Qzda1 Qz964 Qza0 Qz2c1 Qzc7 Qz1e2 Qzb.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qzd80.
Import Qzf15 Qz200 Qzef2 Qzeeb Qz136 Qz96 Qz2ef Qz482 Qz203 Qz206 Qz47f Qz8a Qzf16 Qza1 Qzfa Qzeec.
Import Parameters.
Import Qzf4d Qzf4f Qzf33 Qzf38 Qzf4b Qzf56 Qzf54 Qzf40 Qzf0e Qzd81.
Import Qzf57.
Import Qz310 Qz342 Qz33f Qz7ad Qzf58.
Import Qzf59.
Import Qz30f Qz248 Qz351 Qz350 Qzf5a Qz33d Qz33e Qzf5b Qz50f.
Import Qzf5c Qzf5d Qzf11 Qze73.
Import Qz47d Qz202 Qz203.
Import Qzf63 Qzf60 Qz7f8 Qz7f7 Qz7b2 Qzf61 Qz257 Qz37d.
Import Qz13b7 Qz4a9 Qz477 Qz209 Qze0d Qzf62.
Import SourceSemantics.
Import Qzf62 Qz87a Qz87e Qz46a Qz26 Qz45f Qz7ca.
Local Opaque guestAst.


Import Qz1bc5.
Import Qz1bc8 Qz1bc9 Qz26 Qz45f Qzcbd Qz1e.
Import Qz1bca Qz1bcb Qz1719.
Import Qz1bcc Qz1bd0.
Import Qz1bd1 Qz1bd2 Qz1bd3 Qz1bd5 Qzfaa Qzfb4 Qzfc5 Qz1bd4 Qzaf Qz2ce Qz769.
Import Qz1bd6 Qz1bd9.
Import HostMemory.
Import Qz1bda Qz1bdb Qz192f Qz483 Qz489 Qz30f.
Import Qz1930 Qzf3a Qz1bdd Qz1bde Qz1bd8 Qz1bd7 Qz11c0 Qz11be Qz11ad.
Import lemmas.
Import Qz1bdf Qz1031 Qz160 Qz133 Qz1be0 Qz1be3 Qzfc9 Qz22 Qz1915 Qzc4 Qz36b Qz190 Qzda6 Qz12b Qz48f Qz166 Qz165 Qz4c5 Qz1416 Qz486 Qzfda Qz1427 Qzfac Qz769 Qzfc2.
Import Qz1be5 Qz102a Qz1029 Qz795 Qz1be7.
Import Qz1be8 Qzf59 Qz1be9 Qz7cd Qz207 Qz2df Qz1beb.
Definition mcopy_body:=function_body guestFn_op_mcopy.
Definition mcopy_mark(p:prog 64):=match p with
|panLang.Call(Some(None,None)) f [dst;src;Var Local n]=>bool_decide(f=strlit "memcpy") &&bool_decide(n=strlit "n") &&
(match dst with Var Local tmp=>bool_decide(tmp=strlit "tmp")|_=>false end ||
match src with Var Local tmp=>bool_decide(tmp=strlit "tmp")|_=>false end)
|_=>false end.
Lemma mcopy_mark_call p:mcopy_mark p=true ->exists args,p=panLang.Call(Some(None,None))(strlit "memcpy")args.
Proof. unfold mcopy_mark;repeat match goal with |-context[match ?v with _=>_ end]=>destruct v end;try discriminate;rewrite !andb_true_iff;intros((E & _) & _);apply bool_decide_spec in E;subst;eauto. Qed.
Definition mcopy_helpers:=Eval vm_compute in grow_preparation 16(source_callees mcopy_body).
Definition mcopy_member:=Qz2da.member_name mcopy_helpers.


Example mcopy_scope:forallb(excluded_entry mcopy_mark mcopy_member)(functions guestAst)=true /\
forallb(excluded_entry(fun _=>false)mcopy_member)(functions guestAst)=true /\excludes_site(fun _=>false)mcopy_member mcopy_body=true.
Proof. vm_compute;repeat split;reflexivity. Qed.


Example mcopy_lookup:FLOOKUP guest_table(strlit "op_mcopy")=Some([],(mcopy_body,One)).
Proof. vm_compute;reflexivity. Qed.
End Qz1bec.

Module Qz1bed.
Import Base.
Import words.
Import panSem panProps.
Import ffi.
Import Ast GasLimit.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Submission.
Import Qz1e Qz15 Qzd Qzf Qz1d0 Qz26 Qz11c Qz11d Qz139 Qz87e Qz37a Qz8e2 Qz10f1 Qz1057 Qze73 Qz77f Qz94f Qz71c Qz0 Qz751 Qz746 Qz73f.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Qz13b3 Qz1308 Qz130b Qz12f2 Qzcf0.
Import Qz1bae.

Import Qz1bba.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz15 Qzd Qzf Qz1e Qz136 Qz96 Qz2d0 Qz12c Qz9f5 Qz9f4 Qz9f6 Qzd9f Qz312 Qz2c4 Qz1d0 Qz1dd Qz1e3 Qz9e8 Qz207 Qz206 Qz2df Qz6f Qzeb Qz70 Qz4f8 Qz36b Qzda1 Qz964 Qza0 Qz2c1 Qzc7 Qz1e2 Qzb.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qzd80.
Import Qzf15 Qz200 Qzef2 Qzeeb Qz136 Qz96 Qz2ef Qz482 Qz203 Qz206 Qz47f Qz8a Qzf16 Qza1 Qzfa Qzeec.
Import Parameters.
Import Qzf4d Qzf4f Qzf33 Qzf38 Qzf4b Qzf56 Qzf54 Qzf40 Qzf0e Qzd81.
Import Qzf57.
Import Qz310 Qz342 Qz33f Qz7ad Qzf58.
Import Qzf59.
Import Qz30f Qz248 Qz351 Qz350 Qzf5a Qz33d Qz33e Qzf5b Qz50f.
Import Qzf5c Qzf5d Qzf11 Qze73.
Import Qz47d Qz202 Qz203.
Import Qzf63 Qzf60 Qz7f8 Qz7f7 Qz7b2 Qzf61 Qz257 Qz37d.
Import Qz13b7 Qz4a9 Qz477 Qz209 Qze0d Qzf62.
Import SourceSemantics.
Import Qzf62 Qz87a Qz87e Qz46a Qz26 Qz45f Qz7ca.
Local Opaque guestAst.


Import Qz1bc5.
Import Qz1bc8 Qz1bc9 Qz26 Qz45f Qzcbd Qz1e.
Import Qz1bca Qz1bcb Qz1719.
Import Qz1bcc Qz1bd0.
Import Qz1bd1 Qz1bd2 Qz1bd3 Qz1bd5 Qzfaa Qzfb4 Qzfc5 Qz1bd4 Qzaf Qz2ce Qz769.
Import Qz1bd6 Qz1bd9.
Import HostMemory.
Import Qz1bda Qz1bdb Qz192f Qz483 Qz489 Qz30f.
Import Qz1930 Qzf3a Qz1bdd Qz1bde Qz1bd8 Qz1bd7 Qz11c0 Qz11be Qz11ad.
Import lemmas.
Import Qz1bdf Qz1031 Qz160 Qz133 Qz1be0 Qz1be3 Qzfc9 Qz22 Qz1915 Qzc4 Qz36b Qz190 Qzda6 Qz12b Qz48f Qz166 Qz165 Qz4c5 Qz1416 Qz486 Qzfda Qz1427 Qzfac Qz769 Qzfc2.
Import Qz1be5 Qz102a Qz1029 Qz795 Qz1be7.
Import Qz1be8 Qzf59 Qz1be9 Qz7cd Qz207 Qz2df Qz1beb.
Import Qz1bec Qz258.

Definition mcopy_temporary_scope : prog 64 :=
(DecCall (strlit "mark") One (strlit "heap_mark") []
(DecCall (strlit "tmp") One (strlit "alloc") [(Var Local (strlit "n"))]
(Seq
(Call (Some (None, ( None))) (strlit "memcpy") [(Var Local (strlit "tmp")); (Op asm.Add [(panLang.Load One (Op asm.Add [(Var Global (strlit "ev")); (panLang.Const (n2w 24))])); (Var Local (strlit "s"))]); (Var Local (strlit "n"))])
(Seq
(Call (Some (None, ( None))) (strlit "memcpy") [(Op asm.Add [(panLang.Load One (Op asm.Add [(Var Global (strlit "ev")); (panLang.Const (n2w 24))])); (Var Local (strlit "d"))]); (Var Local (strlit "tmp")); (Var Local (strlit "n"))])
(Call (Some (None, ( None))) (strlit "heap_release") [(Var Local (strlit "mark"))]))))).
Definition mcopy_temporary_site(p:prog 64):=match p with
|DecCall name _ f [] _=>bool_decide(name=strlit "mark") &&bool_decide(f=strlit "heap_mark") &&bool_decide(p=mcopy_temporary_scope)
|_=>false end.
Lemma mcopy_temporary_site_exact p:mcopy_temporary_site p=true ->p=mcopy_temporary_scope.
Proof. unfold mcopy_temporary_site;destruct p;try discriminate;match goal with |-context[match ?es with []=>_ | _=>_ end]=>destruct es end;try discriminate;rewrite andb_true_iff;intros(_ & E);now apply bool_decide_spec in E. Qed.
End Qz1bed.

Module Qz1bee.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Qzf Qzd Qz1d0 Qza1 Qz483 Qz487 Qz488.
Open Scope N_scope.
Local Opaque evaluate.

Section local_rules.
Context {F:Type}(post:state 64 F->Prop).
Hypothesis same:forall s t,memory_globals t=memory_globals s ->post s ->post t.
Lemma discard_flow f args (s t:state 64 F) r:
(forall b ls sh o u,Qz1d0.entry_call s f args b ls sh ->evaluate(b,set_locals ls(dec_clock s))=(o,u) ->
finish_or_error o ->post u) ->
evaluate(panLang.Call(Some(None,None))f args,s)=(r,t) ->launch_flow r ->post t.
Proof.
intros Fn E Flow;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A in E;[|injection E as <- <-;contradiction].
destruct(lookup_code _ _ _)as[[b[ls rt]]|]eqn:L in E;[|injection E as <- <-;contradiction].
destruct(clock s=?0)eqn:Tick in E;[injection E as <- <-;contradiction|apply N.eqb_neq in Tick];rewrite fix_clock_evaluate in E.
assert(Enter:Qz1d0.entry_call s f args b ls rt)by(exists vs;auto).
destruct(evaluate(b,_))as[[res|]u]eqn:B in E;[destruct res as[| | | |v|tag exn|evt]|];try solve[injection E as <- <-;contradiction].
- destruct(negb _)in E;[injection E as <- <-;contradiction|injection E as <- <-];exact(same u (set_locals(locals s)u) eq_refl (Fn _ _ _ _ _ Enter B I)).
- injection E as <- <-;match goal with |-post ?endp=>exact(same u endp eq_refl (Fn _ _ _ _ _ Enter B Flow))end.
Qed.
Lemma binding_flow key sh f args tail (s t:state 64 F) r:
(forall b ls rt,Qz1d0.entry_call s f args b ls rt ->
(forall v u z o,evaluate(b,set_locals ls(dec_clock s))=(Some(panSem.Return v),u) ->
evaluate(tail,set_var key v(set_locals(locals s)u))=(o,z) ->launch_flow o ->post z) /\
(forall ex u,evaluate(b,set_locals ls(dec_clock s))=(Some(Exception(strlit "EvmErr")ex),u) ->post u)) ->
evaluate(DecCall key sh f args tail,s)=(r,t) ->launch_flow r ->post t.
Proof.
intros Call E Flow;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A in E;[|injection E as <- <-;contradiction].
destruct(lookup_code _ _ _)as[[b[ls rt]]|]eqn:L in E;[|injection E as <- <-;contradiction].
destruct(clock s=?0)eqn:Tick in E;[injection E as <- <-;contradiction|apply N.eqb_neq in Tick];rewrite fix_clock_evaluate in E.
destruct(Call b ls rt ltac:(exists vs;auto))as(Tail & Raised).
destruct(evaluate(b,_))as[[res|]u]eqn:B in E;[destruct res as[| | | |v|tag exn|evt]|];try solve[injection E as <- <-;contradiction].
- destruct(_ && _)%bool in E;[|injection E as <- <-;contradiction].
destruct(evaluate(tail,_))as[o z]eqn:Z in E;injection E as <- <-;match goal with |-post ?endp=>exact(same z endp eq_refl (Tail v u z o B Z Flow))end.
- injection E as <- <-;change(tag=strlit "EvmErr")in Flow;subst tag;match goal with |-post ?endp=>exact(same u endp eq_refl (Raised exn u B))end.
Qed.
End local_rules.
End Qz1bee.

Module Qz1bef.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import Qz16b7 Qz130d Qz7a5 Qz7a6 Qz8a6 Qzd44 Qz1e Qz15 Qzf Qzd Qz26 Qz45f Qz1d0 Qz1a0 Qz9b.
Open Scope N_scope.
Definition blob_price_binding(p:prog 64):=match p with
|DecCall _ _ name _ _=>bool_decide(name=strlit "taylor_exponential")|_=>false end.
Lemma initialized_blob_observer:
digit_observer_checked blob_price_binding=true /\blob_price_binding blob_price_body=true.
Proof. vm_compute;split;reflexivity. Qed.
Theorem initialized_blob_words input ctxt s0 k en t pl rv:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
digit_workspace_before start pl ->reached Qz15.entry_call start blob_price_body en ->
evaluate(blob_price_body,en)=(Some(panSem.Return rv),t) ->
forall a,w2n pl<=w2n a ->memory t a=memory en a.
Proof.
intros D start Dig At Run a Above.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
destruct initialized_blob_observer as(Checked & Mark).
destruct(reached_digit_workspace start en blob_price_binding blob_price_body M (declaration_base _ _ _ D)
(declared_workspace_zero _ _ D) Checked Mark At)as(ws & Heap & Name & _).
apply(blob_price_high_words start en t ws rv M At Name Run).
exact(N.le_trans _ _ _ (Dig ws Heap) Above).
Qed.
End Qz1bef.

Module Qz1bf0.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzd Qzf Qzb Qz2da Qz258 Qz256 Qzfa Qz9f4 Qzd9e Qz3c6 Qz136 Qz96 Qz12c Qzd9f Qzda2 Qz275 Qz2c4 Qz200 Qz206 Qz1d0 Qza0.
Open Scope N_scope.
Import Parameters.
Import Qze04 Qzd80 Qzd8c Qzdfe Qz1e Qz257 ProtectedGlobal Qz255 Qz1a0 Qz9b Qz1e3.
Import Qze74 Qz361.
Import Qzc4 Qz1e8 Qz4d6 Qzee8 Qz4d0 Qz4c7 Qz12c Qz96.
Import Qzee9 Qzeeb Qze14 Qz1e2 Qz489 Qz30f Qze0d Qze13 Qz483 Qz2ef Qz160 Qz133 Qz1dd.
Import Qzeec Qzeed Qz2e8 Qz2d0 Qz200 Qzee7 Qzeb Qz6f Qz487 Qza1.
Import Qzef3 Qzef4 Qzef0 Qzef2.
Local Opaque guest_table guestAst evaluate dispatcher.
Import Qzf15.
Import Qzf17 Qz504 Qz500 Qz6f3 Qz502 Qz1ee Qzf18 Qzb4 Qz506.
Import Qz4c7 Qz4cc Qz129 Qz135 Qz4c9 Qzef0 Qz9d Qz8a Qzd5.
Import asm.
Import lemmas.
Import Qzf38 Qzf33 Qzf19.
Import Qzf41 Qzf42 Qzf44 Qz785 Qz799 Qz509 Qz248 Qz798 Qz2da.
Import Qzf45 Qz1410 Qz1411 Qz13fe Qzf0e Qz13fd.
Import Qz13e0 Qz13e1 Qz1418 Qz13e7 Qz13d3 Qz122f Qzf43 Qz505 Qz87a.
Lemma bank_pc_store {F}(origin s t:state 64 F)ev rec a e r:
frame_record ev ->w2n rec+104<=w2n ev ->eval s a=Some(ValWord(ev+n2w 0)%w) ->
(forall v,eval s e=Some v ->exists w,v=ValWord w) ->
bank_words origin s ev rec ->evaluate(panLang.Store a e,s)=(r,t) ->bank_words origin t ev rec.
Proof.
intros Fr Gap A Width ((St & Bank & Rc) & Old) E;destruct St as(V & Cur & Empty & Stack).
pose proof(proj1(proj2 Fr))as Top;change(w2n ev+280<=2965299200)in Top.
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros;rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);reflexivity).
destruct(bounded_store_effect a e s t r (ev+n2w 0)%w 8 A ltac:(rewrite Off by lia;change(dimword 64)with 18446744073709551616;lia) ltac:(intros v Read;destruct(Width v Read)as(w & ->);cbn;lia) E)as(Gl & Keep).
assert(Fields:forall i,8<=i<=232 ->gas_cell t ev i=gas_cell s ev i)by(intros i H;apply Keep;right;rewrite !Off by lia;lia).
assert(Watch:forall a,record_observation ev rec a ->memory t a=memory s a).
{ intros a0 [(i & L & ->)|Hi];apply Keep;[left|right];rewrite Off by lia;[rewrite frame_slot_offset by(pose proof(w2n_lt ev);lia)|];lia. }
split;[split;[|split]|].
- unfold startup_stack,active_child,empty_word in *;rewrite Gl;split;[exact V|split;[exact Cur|split;[exact Empty|]]].
destruct Stack as(base & h & cap & fp & top & Facts);exists base,h,cap,fp,top;rewrite !Fields by lia;now rewrite Gl.
- destruct Bank as(base & cap & top & Facts);exists base,cap,top;rewrite !Fields by lia;now rewrite Gl.
- destruct Rc as(ev' & rec' & E0 & C0 & _ & Low & _ & Tag);unfold active_child in *;rewrite V in E0;injection E0 as <-;rewrite Cur in C0;injection C0 as <-.
exists ev,rec;unfold active_child;rewrite Gl;split;[exact V|split;[exact Cur|split;[exact Fr|split;[exact Low|split;[exact Gap|]]]]].
assert(Fld:forall i,i<64 ->gas_cell t rec i=gas_cell s rec i)by(intros;apply Watch;left;eauto).
destruct Tag as[Root|Safe];[left;now rewrite Fld by lia|right].
change(saved_words_check(theWord(gas_cell t rec 48))(theWord(gas_cell t rec 56))=true);now rewrite !Fld by lia.
- intros a0 W;rewrite Watch by exact(proj1 W);exact(Old a0 W).
Qed.

Lemma bank_regions {F} root(start origin:state 64 F)ev rec (leaf:prog 64->bool) fuel:
mapped start ->frame_record ev ->w2n rec+104<=w2n ev ->
(forall p,leaf p=true ->preserves_phrase root start (fun x=>bank_words origin x ev rec) p) ->
forall p,invariant_check (fun q=>leaf q ||checked_effects(effect_function stack_effect fuel)q)
(writes_or_reads(effect_function stack_effect fuel)) p=true ->preserves_phrase root start (fun x=>bank_words origin x ev rec) p.
Proof.
intros M Fr Gap Special p Check.
set(P:=fun x=>bank_words origin x ev rec).
assert(T:forall x y,memory_globals y=memory_globals x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y)by(intros x y Eq _ _;exact(bank_words_data origin x y ev rec Eq)).
refine(framed_invariant_check root start P T _ _ _ _ M p Check).
- intros q H;apply orb_true_iff in H as[Chosen|Old];[exact(Special q Chosen)|].
intros x r y At (L & Seen) Run Flow;pose proof(path_mapped _ _ _ _ M At)as Mx.
split;[exact(executing_stack_phrase q x y ev rec fuel r Old Mx Fr (proj1 L)(proj1(proj2 L))(proj2(proj2 L))Run Flow)|].
intros a A;exact(eq_trans(stack_phrase_cells q x y ev rec fuel r Old Mx Fr Gap L Run Flow a(proj1 A))(Seen a A)).
- intros site f args H Here;apply orb_true_iff in H as[Read|Write].
+ intros x body ls rt r z At L Enter E Flow;pose proof(path_mapped _ _ _ _ M At)as Mx.
destruct Enter as(vs & A & Look & _);rewrite(proj1 Mx)in Look;pose proof(arithmetic_reader_sound 5 f Read vs body ls rt Look (set_locals ls(dec_clock x)) z r (proj1 Mx) E)as Eq.
exact(bank_words_data origin x z ev rec Eq L).
+ refine(checked_function_invocation root start P T stack_effect _ M fuel site f args Write Here).
intros q fn argv Eff Call x body ls rt r z At (L & Seen) Enter E Flow;split.
* exact(executing_stack_writer root start ev rec M Fr q fn argv Eff Call x body ls rt r z At L Enter E Flow).
* intros a W;exact(proj2(stack_writer_cell root start ev rec a (memory origin a) M Fr Gap (proj1 W) q fn argv Eff Call x body ls rt r z At (conj L(Seen a W)) Enter E Flow)).
Qed.
Theorem jump_bank_body {F} conditional(origin s t:state 64 F)ev rec r:
mapped s ->frame_record ev ->w2n rec+104<=w2n ev ->bank_words origin s ev rec ->
evaluate(jump_body conditional,s)=(r,t) ->launch_flow r ->bank_words origin t ev rec.
Proof.
intros M Fr Gap L Run Flow.
refine(bank_regions _ s origin ev rec jump_dest_write 2 M Fr Gap _ _ (jump_checked_dest conditional) s r t(reached_root _ _) L Run Flow).
intros q Ch x res y At Live E Good;pose proof(jump_mark_shape q Ch)as ->.
refine(bank_pc_store origin x y ev rec _ _ res Fr Gap (gas_address_eval x _ ev 0 (proj1(proj1(proj1 Live)))) _ Live E).
exact(scoped_projection_stores jump_dest_write jump_dest_helpers jump_helpers_exclude_dest (jump_body conditional) FEMPTY (jump_scoped_dest conditional) s x _ _ (proj1 M) ltac:(intros k sh Bad;discriminate Bad) At Ch).
Qed.
End Qz1bf0.

Module Qz1bf1.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzd Qzf Qzb Qz2da Qz258 Qz256 Qzfa Qz9f4 Qzd9e Qz3c6 Qz136 Qz96 Qz12c Qzd9f Qzda2 Qz275 Qz2c4 Qz200 Qz206 Qz1d0 Qza0.
Open Scope N_scope.
Import Parameters.
Import Qze04 Qzd80 Qzd8c Qzdfe Qz1e Qz257 ProtectedGlobal Qz255 Qz1a0 Qz9b Qz1e3.
Import Qze74 Qz361.
Import Qzc4 Qz1e8 Qz4d6 Qzee8 Qz4d0 Qz4c7 Qz12c Qz96.
Import Qzee9 Qzeeb Qze14 Qz1e2 Qz489 Qz30f Qze0d Qze13 Qz483 Qz2ef Qz160 Qz133 Qz1dd.
Import Qzeec Qzeed Qz2e8 Qz2d0 Qz200 Qzee7 Qzeb Qz6f Qz487 Qza1.
Import Qzef3 Qzef4 Qzef0 Qzef2.
Local Opaque guest_table guestAst evaluate dispatcher.
Import Qzf0d.
Import Qzf1a Qzf15.
Import Qzf1d Qzf56 Qzf55.
Import Qz122e Qz377 Qz9c Qz362 Qz37d Qzda1 Qzf0e Qz965 Qz4f8 Qz36b.
Import Qz122f Qz13d9 Qz274 Qz203 Qzb4.
Import Qz13da Qz13dc Qz13d3.
Import Qz13e2 Qz13e1 Qz13e3 Qz13e0 Qz476 Qz352 Qz13b8 Qzee5 Qz2e6 Qz13e4 Qz13e6.
Import Qz13e7 Qz13e8 Qz13eb Qz7cd Qz7ca Qz13d6 Qzf58 Qz15 Qz1dd Qz45f Qz70 Qz26 Qz2df Qzaf Qz207.
Import SourceSemantics.

Import Qz13ff Qz1400.
Import Qz1401 Qz1417 Qz140f Qz4a1 Qz49e Qz1416 Qzf40.
Import Qz1418 Qz1bf0 Qz1414 Qzf45.
Theorem jump_frame_banks {F} conditional(s t:state 64 F)ev rec:
eval s frame_opcode_fetch=Some(ValWord(n2w(jump_byte conditional))) ->mapped s ->frame_record ev ->
w2n rec+104<=w2n ev ->executing_stack_state s ev rec ->evaluate(frame_dispatch_call,s)=(None,t) ->
bank_words s t ev rec.
Proof.
intros Fetch M Fr Gap Live Call.
set(en:=dispatch_entry s(n2w(jump_byte conditional))).
assert(Action:forall z r,evaluate(dispatcher,en)=(r,z) ->finish_or_error r ->bank_words s z ev rec).
{ intros z r Run Good;destruct(jump_route_entry conditional)as(Route & Look).
apply(nullary_catalog_dispatch en z _ _ _ (fun x=>bank_words s x ev rec) r Route Look eq_refl M
(fun x y=>bank_words_data s x y ev rec));[|exact Run|exact Good].
intros u o Body Flow;apply(jump_bank_body conditional s (set_locals FEMPTY(dec_clock en)) u ev rec o M Fr Gap
(conj Live(fun _ _=>eq_refl)) Body);destruct o;exact Flow ||contradiction. }
destruct(source_work_total statement_steps frame_dispatch_call s)as(k & W).
destruct(frame_call_execution s t (n2w(jump_byte conditional)) k (proj1 M) Fetch Call W)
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
End Qz1bf1.

Module Qz1bf2.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzd Qzf Qzb Qz2da Qz258 Qz256 Qzfa Qz9f4 Qzd9e Qz3c6 Qz136 Qz96 Qz12c Qzd9f Qzda2 Qz275 Qz2c4 Qz200 Qz206 Qz1d0 Qza0.
Open Scope N_scope.
Import Parameters.
Import Qze04 Qzd80 Qzd8c Qzdfe Qz1e Qz257 ProtectedGlobal Qz255 Qz1a0 Qz9b Qz1e3.
Import Qze74 Qz361.
Import Qzc4 Qz1e8 Qz4d6 Qzee8 Qz4d0 Qz4c7 Qz12c Qz96.
Import Qzee9 Qzeeb Qze14 Qz1e2 Qz489 Qz30f Qze0d Qze13 Qz483 Qz2ef Qz160 Qz133 Qz1dd.
Import Qzeec Qzeed Qz2e8 Qz2d0 Qz200 Qzee7 Qzeb Qz6f Qz487 Qza1.
Import Qzef3 Qzef4 Qzef0 Qzef2.
Local Opaque guest_table guestAst evaluate dispatcher.
Import Qzf0d.
Import Qzf1a Qzf15.
Import Qzf1d Qzf56 Qzf55.
Import Qz122e Qz377 Qz9c Qz362 Qz37d Qzda1 Qzf0e Qz965 Qz4f8 Qz36b.
Import Qz122f Qz13d9 Qz274 Qz203 Qzb4.
Import Qz13da Qz13dc Qz13d3.
Import Qz13e2 Qz13e1 Qz13e3 Qz13e0 Qz476 Qz352 Qz13b8 Qzee5 Qz2e6 Qz13e4 Qz13e6.
Import Qz13e7 Qz13e8 Qz13eb Qz7cd Qz7ca Qz13d6 Qzf58 Qz15 Qz1dd Qz45f Qz70 Qz26 Qz2df Qzaf Qz207.
Import SourceSemantics.

Import Qz1b7d Qz1b7e Qz782 Qz111c Qz13d4 Qz980 Qz981 Qz36a.
Import Qz1b7f Qz1bf1 Qz1414 Qz1418.
Definition after_jump_bank_cases {F}(s t:state 64 F) k:=cleanup_step s t k \/
exists pc (b:word 8),eval s(gas_load(strlit "ev")0)=Some pc /\
eval(frame_call_state(before_selection s)pc)frame_opcode_fetch=Some(ValWord(w2w b)) /\
extended_bank_byte(w2n b)=false /\w2n b<>86 /\w2n b<>87.



Lemma fetched_byte_agrees {F}(s:state 64 F) pc pc' (b b':word 8):
eval s(gas_load(strlit "ev")0)=Some pc ->eval s(gas_load(strlit "ev")0)=Some pc' ->
eval(frame_call_state(before_selection s)pc)frame_opcode_fetch=Some(ValWord(w2w b)) ->
eval(frame_call_state(before_selection s)pc')frame_opcode_fetch=Some(ValWord(w2w b')) ->w2n b=w2n b'.
Proof.
intros P P' B B';rewrite P in P';injection P' as <-;rewrite B in B'.
assert(E:(w2w b:word 64)=w2w b')by(unfold ValWord in B';congruence).
change(n2w(w2n b)=n2w(w2n b'):>word 64)in E;apply(f_equal w2n)in E.
rewrite !w2n_n2w,!N.mod_small in E by(pose proof(w2n_lt b);pose proof(w2n_lt b');change(dimword 8)with 256 in *;change(dimword 64)with 18446744073709551616;lia);exact E.
Qed.
Lemma jump_step_observations {F}(s t:state 64 F) ev rec k:
mapped s ->frame_record ev ->w2n rec+104<=w2n ev ->executing_stack_state s ev rec ->
evaluate(frame_iteration,s)=(None,t) ->source_work statement_steps frame_iteration s=Some k ->
unplaced_iteration s t k ->after_jump_bank_cases s t k \/bank_words s t ev rec.
Proof.
intros M Fr Gap L Run Work [Clean|(pc & b & Pc & Fetch & Bad)];[left;now left|].
destruct(N.eq_dec(w2n b)86)as[Plain|N86];[|destruct(N.eq_dec(w2n b)87)as[Cond|N87]].
3:{left;right;exists pc,b;auto. }
all:destruct(frame_iteration_split s t k (proj1 M) Run Work)as[Clean|(p & u & byte & j & P & B & Call & W & End & Cost)];[left;now left|].
all:right;pose proof(fetched_byte_agrees s pc p b byte Pc P Fetch B)as Eq.
all:change(eval(frame_call_state(before_selection s)p)frame_opcode_fetch=Some(ValWord(n2w(w2n byte))))in B.
all:rewrite <-Eq in B;first[rewrite Plain in B;pose proof(jump_frame_banks false _ u ev rec B M Fr Gap L Call)as Live|
rewrite Cond in B;pose proof(jump_frame_banks true _ u ev rec B M Fr Gap L Call)as Live].
all:exact(bank_words_data s u t ev rec(f_equal (@memory_globals F)End)Live).
Qed.
End Qz1bf2.

Module Qz1bf3.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzd Qzf Qzb Qz2da Qz258 Qz256 Qzfa Qz9f4 Qzd9e Qz3c6 Qz136 Qz96 Qz12c Qzd9f Qzda2 Qz275 Qz2c4 Qz200 Qz206 Qz1d0 Qza0.
Open Scope N_scope.
Import Parameters.
Import Qze04 Qzd80 Qzd8c Qzdfe Qz1e Qz257 ProtectedGlobal Qz255 Qz1a0 Qz9b Qz1e3.
Import Qze74 Qz361.
Import Qzc4 Qz1e8 Qz4d6 Qzee8 Qz4d0 Qz4c7 Qz12c Qz96.
Import Qzee9 Qzeeb Qze14 Qz1e2 Qz489 Qz30f Qze0d Qze13 Qz483 Qz2ef Qz160 Qz133 Qz1dd.
Import Qzeec Qzeed Qz2e8 Qz2d0 Qz200 Qzee7 Qzeb Qz6f Qz487 Qza1.
Import Qzef3 Qzef4 Qzef0 Qzef2.
Local Opaque guest_table guestAst evaluate dispatcher.
Import Qzf15.
Import Qzf17 Qz504 Qz500 Qz6f3 Qz502 Qz1ee Qzf18 Qzb4 Qz506.
Import Qz4c7 Qz4cc Qz129 Qz135 Qz4c9 Qzef0 Qz9d Qz8a Qzd5.
Import asm.
Import lemmas.
Import Qzf38 Qzf33 Qzf19.
Import Qzf41 Qzf42 Qzf44 Qz785 Qz799 Qz509 Qz248 Qz798 Qz2da.
Import Qzf45 Qz1410 Qz1411 Qz13fe Qzf0e Qz13fd.
Import Qz13e0 Qz13e1 Qz1418 Qz13e7 Qz13d3 Qz122f Qzf43 Qz505 Qz87a.
Import Qz1bf2 Qz352 Qz35c Qz1bf0.
Lemma scratch_frame_slots {F}(s t:state 64 F) ev:
frame_record ev ->(forall a,scratchStart<=w2n a ->memory t a=memory s a) ->
forall i,i<=232 ->gas_cell t ev i=gas_cell s ev i.
Proof. intros (Lo & Hi & _) Keep i H;apply Keep;rewrite frame_slot_offset;[lia|change(w2n ev+280<=2965299200)in Hi;change(dimword 64)with 18446744073709551616;lia]. Qed.
Theorem scratch_frame_bank {F}(origin s t:state 64 F)ev rec:
frame_record ev ->w2n rec+104<=w2n ev ->globals t=globals s ->
(forall a,scratchStart<=w2n a ->memory t a=memory s a) ->
bank_words origin s ev rec ->bank_words origin t ev rec.
Proof.
intros Fr Gap G Keep (((V & Cur & Empty & Stack) & Bank & Rc) & Old).
destruct Rc as(ev' & rec' & E0 & C0 & _ & Low & _ & Tag);unfold active_child in *;rewrite V in E0;injection E0 as <-;rewrite Cur in C0;injection C0 as <-.
pose proof(scratch_frame_slots s t ev Fr Keep)as Fields.
assert(R:forall i,i<64 ->gas_cell t rec i=gas_cell s rec i)by(intros;apply Keep;rewrite frame_slot_offset by(pose proof(w2n_lt ev);lia);lia).
split;[split;[|split]|].
- unfold startup_stack,active_child,empty_word in *;rewrite G;split;[exact V|split;[exact Cur|split;[exact Empty|]]].
destruct Stack as(base & h & cap & fp & top & Facts);exists base,h,cap,fp,top;rewrite !Fields by lia;now rewrite G.
- destruct Bank as(base & cap & top & Facts);exists base,cap,top;rewrite !Fields by lia;now rewrite G.
- exists ev,rec;unfold active_child;rewrite G;split;[exact V|split;[exact Cur|split;[exact Fr|split;[exact Low|split;[exact Gap|]]]]].
destruct Tag as[Root|Safe];[left;now rewrite R by lia|right].
change(saved_words_check(theWord(gas_cell t rec 48))(theWord(gas_cell t rec 56))=true);now rewrite !R by lia.
- intros a W;rewrite Keep;[exact(Old a W)|];destruct W as[[(i & I & ->)|Hi] _];[rewrite frame_slot_offset by(pose proof(w2n_lt ev);lia)|];lia.
Qed.
Lemma scratch_frame_spendable {F}(s t:state 64 F)ev:frame_record ev ->
(forall a,scratchStart<=w2n a ->memory t a=memory s a) ->spendable t ev=spendable s ev.
Proof. intros Fr Keep;unfold spendable,Qz352.cell_nat;rewrite !(scratch_frame_slots s t ev Fr Keep) by lia;reflexivity. Qed.
End Qz1bf3.

Module Qz1bf4.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzd Qzf Qzb Qz2da Qz258 Qz256 Qzfa Qz9f4 Qzd9e Qz3c6 Qz136 Qz96 Qz12c Qzd9f Qzda2 Qz275 Qz2c4 Qz200 Qz206 Qz1d0 Qza0.
Open Scope N_scope.
Import Parameters.
Import Qze04 Qzd80 Qzd8c Qzdfe Qz1e Qz257 ProtectedGlobal Qz255 Qz1a0 Qz9b Qz1e3.
Import Qze74 Qzee7 Qz2e8 Qz2d0 Qz361 Qz6f Qzeb.
Import Qzc4 Qz1e8 Qz4d6 Qz483 Qzee8 Qz4d0 Qz4c7 Qz12c Qz96.
Import Qzeef Qzeee Qzee9 Qz4d4.
Import Qzf35 Qzf36 Qzf33 Qzef0 Qz136 Qzb4.
Import Qza1 Qz190 Qz36b Qze14 Qzfc5 Qzef4 Qz769 Qzef3.
Import Qz352 Qz35c Qz1e6 Qz275.
Lemma push_spendable {F}(s t:state 64 F)ev r:
mapped s ->frame_record ev ->active_child s ev ->placed_stack s ev ->
(forall v,FLOOKUP(locals s)(strlit "v")=Some v ->N.of_nat(List.length(flatten v))<=4) ->
evaluate(function_body guestFn_stack_push,s)=(r,t) ->finish_or_error r ->spendable t ev=spendable s ev.
Proof.
intros M Fr Ev Stack Width Run Flow.
destruct Stack as(base & sp & cap & fp & top & B & Sp & Cap & Size & Limit & Low & Gap & High & Bottom & Floor & Ordered & Top).
assert(Off:forall i,i=64 \/i=192 ->w2n(ev+n2w i)%w=w2n ev+i).
{ intros i I;rewrite frame_slot_offset by(pose proof(proj1(proj2 Fr))as Bound;change(w2n ev+280<=2965299200)in Bound;change(dimword 64)with 18446744073709551616;lia);reflexivity. }
assert(Free:forall i,i=64 \/i=192 ->away_stack_fields ev(ev+n2w i)%w).
{ intros i I j [<-|[<-|[<-|[]]]] E;apply offset_equal in E;try reflexivity;try(change(dimword 64)with 18446744073709551616;lia);lia. }
assert(Slots:forall i,i=64 \/i=192 ->gas_cell t ev i=gas_cell s ev i).
{ destruct r as[[| | | |rv|tag exn|evt]|];try contradiction Flow.
- intros i I;unfold gas_cell;destruct(N.lt_ge_cases(w2n sp)(w2n cap))as[Room|Full].
+ apply(returning_stack_push_frame s t ev base cap sp rv M Fr Ev B Sp Cap Room (proj2 Limit) ltac:(pose proof(w2n_lt ev);lia) Width Run);[right;rewrite Off by exact I;lia|apply(Free i I);cbn;auto].
+ destruct(N.lt_ge_cases(w2n cap)1024)as[Grow|Max].
* exact(proj1(grown_push_above_and_fields s t ev sp cap fp top rv M Fr Ev Sp Cap High Bottom Floor Ordered ltac:(lia) ltac:(lia) Width Run) _ ltac:(rewrite Off by exact I;lia) (Free i I)).
* destruct(full_stack_exit s t ev sp cap _ M Fr Ev Sp Cap Max Full Run)as([Bad|Bad] & _);discriminate Bad.
- change(tag=strlit "EvmErr")in Flow;subst tag;intros;destruct(caught_stack_push s t ev sp cap exn M Fr Ev Sp Cap Size (proj2 Limit) Run)as(_ & _ & Eq);unfold gas_cell;now rewrite(f_equal fst Eq:memory t=memory s). }
unfold spendable,Qz352.cell_nat;now rewrite !Slots by auto.
Qed.
End Qz1bf4.

Module Qz1bf5.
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
Import Qz2e5 Qz2dd Qz2da Qz2e4 Qz2d6.
Open Scope N_scope.
Import Qz2e6 Qz165 Qz12c Qzf Qzd Qzb Qz203 Qz200 Qza0 Qzfa Qz6f Qz8a.
Import Qz356 Qz2e5 Qz206 Qz275 Qz2e4.
Import Qz18e Qz2d3 Qz190.
Import Qz352 Qz358.
Import Qz359.
Import Qz207 Qz2e7 Qz35a Qz35b Qz2db Qz1d0 Qz2dc.
Import Qz258 ProtectedGlobal Qz202 Qz35d Qz360 Qz35c.
Import Qz361 Qz362 Qz363 Qz357.
Import Qz36a Qz36b Qz1e Qz366 Qz2c6 Qz2d0 Qz96.
Import Qzc4 Qz164 Qz1e6 Qz136 Qzb4 Qzd9f.
Local Opaque evaluate guest_table.
Lemma charge_spendable {F}(s t:state 64 F) ev amount rv:
mapped s ->frame_record ev ->active_child s ev ->has_word s(strlit "amount")amount ->
evaluate(function_body guestFn_charge_gas,s)=(Some(panSem.Return rv),t) ->
spendable t ev+w2n amount=spendable s ev.
Proof.
intros M Fr Ev Amt Run.
destruct(gas_cell s ev 64)as[before]eqn:R.
assert(D:memaddrs s(ev+n2w 64)%w)by(apply(scalar_frame_access _ _ _ M Fr);[lia|reflexivity]).
destruct(charge_gas_debit s t ev before amount rv Ev Amt (frame_slot_read _ ev _ _ Ev D R) Run)as(after & A & Used).
destruct(charge_gas_frame s t ev rv Ev Run)as(G & W).
assert(Keep:gas_cell t ev 192=gas_cell s ev 192).
{ apply W;intro Eq;apply(f_equal w2n)in Eq;destruct Fr as(_ & Hi & _);change(w2n ev+280<=2965299200)in Hi;
rewrite !frame_slot_offset in Eq by(change(dimword 64)with 18446744073709551616;lia);lia. }
unfold spendable,Qz352.cell_nat;rewrite Keep,R;change(gas_cell t ev 64=panSem.Word after)in A;rewrite A;lia.
Qed.
Lemma advance_spendable {F}(s t:state 64 F) ev rv:
active_child s ev ->evaluate(function_body guestFn_pc_add,s)=(Some(panSem.Return rv),t) ->
spendable t ev=spendable s ev.
Proof.
intros Ev Run;unfold spendable,Qz352.cell_nat,gas_cell.
rewrite(proj1(pc_add_keeps_gas s t ev rv Ev Run)).
rewrite(proj1(pc_add_keeps_slot s t ev rv 192 ltac:(vm_compute;reflexivity) ltac:(discriminate) Ev Run));reflexivity.
Qed.
End Qz1bf5.

Module Qz1bf6.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzd Qzf Qzb Qz2da Qz258 Qz256 Qzfa Qz9f4 Qzd9e Qz3c6 Qz136 Qz96 Qz12c Qzd9f Qzda2 Qz275 Qz2c4 Qz200 Qz206 Qz1d0 Qza0.
Open Scope N_scope.
Import Parameters.
Import Qze04 Qzd80 Qzd8c Qzdfe Qz1e Qz257 ProtectedGlobal Qz255 Qz1a0 Qz9b Qz1e3.
Import Qze74 Qz361.
Import Qzc4 Qz1e8 Qz4d6 Qzee8 Qz4d0 Qz4c7 Qz12c Qz96.
Import Qzee9 Qzeeb Qze14 Qz1e2 Qz489 Qz30f Qze0d Qze13 Qz483 Qz2ef Qz160 Qz133 Qz1dd.
Import Qzeec Qzeed Qz2e8 Qz2d0 Qz200 Qzee7 Qzeb Qz6f Qz487 Qza1.
Import Qzef3 Qzef4 Qzef0 Qzef2.
Local Opaque guest_table guestAst evaluate dispatcher.
Import Qzf15 Qz506.
Import Qz13fd Qzeef Qz4d4 Qzf0e Qz256 Qzef0 ProtectedGlobal Qz2d0.
Example checked_stack_catalog_keys:forallb(fun k=>forallb(preserves_key k 7)effect_helpers)catalog_leaf_keys=true.
Proof. vm_compute;reflexivity. Qed.
Import Qz13fe Qz1bf4 Qz1bf5 Qz35c Qz352 Qzb4 Qz4d6 Qz1e8 Qz4a1 Qz164.
Definition neutral_stack_call f:=existsb(fun k=>bool_decide(f=k))(map strlit["stack_push";"stack_pop";"pc_add"]).
Lemma neutral_stack_invocation {F} root(start:state 64 F) ev rec amount:
mapped start ->frame_record ev ->forall site f args,neutral_stack_call f=true ->calls_here site f args ->
preserves_invocation root start(fun x=>startup_stack x ev rec /\spendable x ev=amount) site f args.
Proof.
intros M Fr.
intros site f args Check Here x p ls rt o z Visit (St & Bal) Enter Body Good.
apply existsb_exists in Check as(k & Member & Id);apply bool_decide_spec in Id;subst k.
assert(Effect:stack_effect f=true)by(destruct Member as[<-|[<-|[<-|[]]]];reflexivity).
pose proof(path_mapped _ _ _ _ M Visit)as Mx.
assert(Stz:startup_stack z ev rec).
{ exact(proj1(stack_call_catalog_observation root start x ev rec M Fr site f args Effect Here x p ls rt o z Visit
(conj St(conj(fun _ _=>eq_refl)(fun _ _=>eq_refl))) Enter Body Good)). }
split;[exact Stz|rewrite <-Bal].
set(en:=set_locals ls(dec_clock x))in Body;destruct St as(V & _ & _ & Stack).
destruct Member as[<-|[<-|[<-|[]]]].
- destruct(stack_push_entry_width x args p ls rt (proj1 Mx) Enter)as(-> & Width).
exact(push_spendable en z ev o Mx Fr V Stack Width Body Good).
- assert(D:FLOOKUP guest_table(strlit "stack_pop")=Some([],(function_body guestFn_stack_pop,Comb[One;One;One;One])))by(vm_compute;reflexivity).
destruct Enter as(vs & _ & Look & _);pose proof(mapped_body _ _ _ _ _ _ _ _ _ (proj1 Mx) D Look)as ->.
destruct o as[[| | | |rv|tag ex|evt]|];try contradiction Good.
+ destruct(active_frame_read en ev 16 Mx Fr V ltac:(lia) eq_refl)as(sp & Read).
destruct(stack_pop_frame en z ev sp rv V Read Body)as(_ & _ & Keep).
unfold spendable,Qz352.cell_nat,gas_cell;rewrite !Keep by(intro Eq;apply offset_equal in Eq;try reflexivity;discriminate).
reflexivity.
+ pose proof(pop_exception_memory en z tag ex (proj1 Mx) Body)as Eq.
unfold spendable,Qz352.cell_nat,gas_cell;rewrite(f_equal fst Eq:memory z=memory en);reflexivity.
- assert(D:FLOOKUP guest_table(strlit "pc_add")=Some([(strlit "n",One)],(function_body guestFn_pc_add,One)))by(vm_compute;reflexivity).
destruct Enter as(vs & _ & Look & _);pose proof(mapped_body _ _ _ _ _ _ _ _ _ (proj1 Mx) D Look)as ->.
destruct o as[[| | | |rv|tag ex|evt]|];try contradiction Good.
+ exact(advance_spendable en z ev rv V Body).
+ change(tag=strlit "EvmErr")in Good;subst tag.
exfalso;exact(evm_error_free_sound (fun _=>false)(fun _ Bad=>False_rect _ ltac:(discriminate Bad)) (function_body guestFn_pc_add) eq_refl en z ex (proj1 Mx) Body).
Qed.
Theorem neutral_stack_phrase {F} stmt(s t:state 64 F) ev rec fuel r:
checked_effects(effect_function neutral_stack_call fuel)stmt=true ->mapped s ->frame_record ev ->
startup_stack s ev rec ->evaluate(stmt,s)=(r,t) ->launch_flow r ->
startup_stack t ev rec /\ spendable t ev=spendable s ev.
Proof.
intros Static M Fr Live Run Flow.
set(P:=fun x:state 64 F=>startup_stack x ev rec /\ spendable x ev=spendable s ev).
assert(Transport:forall x y,memory_globals y=memory_globals x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y).
{ intros x y Eq _ _ (St & Bal);split;[exact(startup_stack_data x y ev rec Eq St)|].
unfold spendable,Qz352.cell_nat,gas_cell;rewrite(f_equal fst Eq:memory y=memory x);exact Bal. }
refine(checked_effects_sound stmt s P Transport _ (checked_function_invocation stmt s P Transport neutral_stack_call _ M fuel) M stmt Static s r t (reached_root _ _) (conj Live eq_refl) Run Flow).
exact(neutral_stack_invocation stmt s ev rec (spendable s ev) M Fr).
Qed.
End Qz1bf6.

Module Qz1bf7.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzd Qzf Qzb Qz2da Qz258 Qz256 Qzfa Qz9f4 Qzd9e Qz3c6 Qz136 Qz96 Qz12c Qzd9f Qzda2 Qz275 Qz2c4 Qz200 Qz206 Qz1d0 Qza0.
Open Scope N_scope.
Import Parameters.
Import Qze04 Qzd80 Qzd8c Qzdfe Qz1e Qz257 ProtectedGlobal Qz255 Qz1a0 Qz9b Qz1e3.
Import Qze74 Qz361.
Import Qzc4 Qz1e8 Qz4d6 Qzee8 Qz4d0 Qz4c7 Qz12c Qz96.
Import Qzee9 Qzeeb Qze14 Qz1e2 Qz489 Qz30f Qze0d Qze13 Qz483 Qz2ef Qz160 Qz133 Qz1dd.
Import Qzeec Qzeed Qz2e8 Qz2d0 Qz200 Qzee7 Qzeb Qz6f Qz487 Qza1.
Import Qzef3 Qzef4 Qzef0 Qzef2.
Local Opaque guest_table guestAst evaluate dispatcher.
Import Qzf15.
Import Qzf17 Qz504 Qz500 Qz6f3 Qz502 Qz1ee Qzd5 Qzf18 Qzb4 Qz506.
Import Qz13fe Qz13fd Qzf0e.
Import Qzf46 Qzf48.
Import SourceSemantics.
Import Qz130d Qz1bef Qz45f Qz26 Qz7a5 Qz7a6 Qz16b6 Qz1bf3 Qz1418 Qz1bf0 Qz1bf6 Qz35c Qz352.
Definition calldata_buffer_head(p:prog 64):=match p with
|DecCall mark _ f [] (DecCall tmp _ g [panLang.Const w] _)=>bool_decide(mark=strlit "mark") &&bool_decide(tmp=strlit "tmp") &&
bool_decide(f=strlit "heap_mark") &&bool_decide(g=strlit "alloc") &&bool_decide(w=n2w 32)
|_=>false end.
Example calldata_buffer_observed:digit_observer_checked calldata_buffer_head=true /\calldata_buffer_head calldata_suffix=true.
Proof. vm_compute;split;reflexivity. Qed.
Lemma calldata_to_push input ctxt s0 k s t r:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz15.entry_call start calldata_suffix s ->evaluate(calldata_suffix,s)=(r,t) ->finish_or_error r ->
exists u z:state 64 HostMemory.HostMemory,mapped u /\globals u=globals s /\(forall a,scratchStart<=w2n a ->memory u a=memory s a) /\
evaluate(calldata_push_end,u)=(r,z) /\memory_globals t=memory_globals z.
Proof.
intros D start Site Run Good.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0 Site)as M.
destruct(reached_digit_workspace start s calldata_buffer_head _ M0 (declaration_base _ _ _ D)(declared_workspace_zero _ _ D)
(proj1 calldata_buffer_observed)(proj2 calldata_buffer_observed)Site)as(ws & _ & _ & hp & Hp & _ & Hi).
assert(Buf:exists (x last:state 64 HostMemory.HostMemory),be x=be s /\mapped x /\memory x=memory s /\globals x=globals s |+ (strlit "heap_ptr",ValWord(heap_next hp(n2w 32))) /\
has_word x(strlit "mark")hp /\has_word x(strlit "tmp")hp /\
w2n hp+32<=w2n heap_limit /\evaluate(calldata_buffer,x)=(r,last) /\memory_globals t=memory_globals last).
{ destruct r as[[| | | |v|tag ex|evt]|];try contradiction;[exact(calldata_buffer_allocated_order s t hp v M Hp Hi Run)|change(tag=strlit "EvmErr")in Good;subst tag;exact(calldata_alloc_exception_order s t hp ex M Hp Hi Run)]. }
destruct Buf as(x & last & Bx & Mx & Mem & Gx & Mk & Tmp & Fit & Buf & End).
assert(Tail:exists u z,be u=be x /\mapped u /\globals u=globals x |+ (strlit "heap_ptr",ValWord hp) /\unchanged_around_bytes x u(w2n hp)32 /\evaluate(calldata_push_end,u)=(r,z) /\memory_globals last=memory_globals z).
{ destruct r as[[| | | |v|tag ex|evt]|];try contradiction;[exact(calldata_buffer_return_order x last hp hp v Mx Tmp Mk ltac:(pose proof(w2n_lt heap_limit);lia) Buf)|change(tag=strlit "EvmErr")in Good;subst tag;exact(calldata_buffer_exception_order x last hp hp ex Mx Tmp Mk ltac:(pose proof(w2n_lt heap_limit);lia) Buf)]. }
destruct Tail as(u & z & Bu & Mu & Gu & Outside & Tail & Last).
assert(Gl:globals u=globals s)by(rewrite Gu,Gx,FUPDATE_EQ;apply fmap_eq_flookup;intro key;rewrite FLOOKUP_UPDATE;destruct(decide _)as[E|];[subst key;symmetry;exact Hp|reflexivity]).
exists u,z;split;[exact Mu|split;[exact Gl|split;[|exact(conj Tail(eq_trans End Last))]]].
intros a High;rewrite Outside;[now rewrite Mem|right;change(w2n heap_limit)with scratchStart in Fit;lia].
Qed.
End Qz1bf7.

Module Qz1bf8.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzd Qzf Qzb Qz2da Qz258 Qz256 Qzfa Qz9f4 Qzd9e Qz3c6 Qz136 Qz96 Qz12c Qzd9f Qzda2 Qz275 Qz2c4 Qz200 Qz206 Qz1d0 Qza0.
Open Scope N_scope.
Import Parameters.
Import Qze04 Qzd80 Qzd8c Qzdfe Qz1e Qz257 ProtectedGlobal Qz255 Qz1a0 Qz9b Qz1e3.
Import Qze74 Qz361.
Import Qzc4 Qz1e8 Qz4d6 Qzee8 Qz4d0 Qz4c7 Qz12c Qz96.
Import Qzee9 Qzeeb Qze14 Qz1e2 Qz489 Qz30f Qze0d Qze13 Qz483 Qz2ef Qz160 Qz133 Qz1dd.
Import Qzeec Qzeed Qz2e8 Qz2d0 Qz200 Qzee7 Qzeb Qz6f Qz487 Qza1.
Import Qzef3 Qzef4 Qzef0 Qzef2.
Local Opaque guest_table guestAst evaluate dispatcher.
Import Qzf15 Qz506.
Import Qz13fd Qzeef Qz4d4 Qzf0e Qz256 Qzef0 ProtectedGlobal Qz2d0.
Example checked_stack_catalog_keys:forallb(fun k=>forallb(preserves_key k 7)effect_helpers)catalog_leaf_keys=true.
Proof. vm_compute;reflexivity. Qed.
Import Qz13fe Qz1bf4 Qz1bf5 Qz35c Qz352 Qz4d6 Qz1e8 Qz4a1.
Import Qz1bf6 Qzc4 Qz1e6 Qz136 Qzb4 Qz166 Qz6e2 Qz164 Qz206 Qz203 Qz275 Qzd9.
Definition plain_return (q:prog 64):=match q with panLang.Return _=>true|_=>false end.
Lemma plain_return_shape q:plain_return q=true ->exists a,q=panLang.Return a.
Proof. destruct q;cbn;intros H;try discriminate H;eauto. Qed.
Definition charged_leaf_price fuel p:=match single_push p with
|Some(exist _ (f,(_,q)) _)=>if plain_return q then match FLOOKUP guest_table f with
|Some(_,(body,_))=>match first_debit body with
|Some(exist _ (w,tail) _)=>if checked_effects(effect_function neutral_stack_call fuel)tail then Some w else None
|_=>None end|_=>None end else None|_=>None end.
Definition charged_route_price fuel (b:word 8):=match dispatch_route (w2w b:word 64) dispatcher with
|Some(_,Some p)=>charged_leaf_price fuel p|_=>None end.

Lemma literal_call_prefix {F} f arg pc ls sh rest(s t:state 64 F)rv:
code s=guest_table ->lookup_code guest_table f [ValWord arg]=Some(pc,(ls,sh)) ->
evaluate(Seq(panLang.Call(Some(None,None)) f [panLang.Const arg])rest,s)=(Some(panSem.Return rv),t) ->
exists v u,evaluate(pc,set_locals ls(dec_clock s))=(Some(panSem.Return v),u) /\
evaluate(panLang.Call(Some(None,None))f[panLang.Const arg],s)=(None,set_locals(locals s)u) /\
evaluate(rest,set_locals(locals s)u)=(Some(panSem.Return rv),t).
Proof.
intros C L E;rewrite(evaluate_eqn(Seq _ _))in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
rewrite(evaluate_eqn(panLang.Call _ _ _))in E |- *;cbn[evaluate_body extra.OPT_MMAP eval]in E |- *;
rewrite C in E |- *;cbn[option.OPTION_BIND]in E |- *;rewrite L in E |- *.
destruct(clock s=?0);[discriminate E|];rewrite fix_clock_evaluate in E |- *.
destruct(evaluate(pc,_))as[[r|]u]eqn:B;try discriminate E;destruct r;try discriminate E.
destruct(negb _);[discriminate E|];eauto.
Qed.
Lemma charged_reached_debit {F} root(start:state 64 F) w tail(s t:state 64 F) ev rec rv:
(forall (x u:state 64 F) v,reached root start tail x ->mapped x ->frame_record ev ->startup_stack x ev rec ->evaluate(tail,x)=(Some(panSem.Return v),u) ->spendable u ev=spendable x ev) ->reached root start (charge_first(strlit "charge_gas")w tail)s ->mapped s ->frame_record ev ->startup_stack s ev rec ->
evaluate(charge_first(strlit "charge_gas")w tail,s)=(Some(panSem.Return rv),t) ->
spendable t ev+w2n w=spendable s ev.
Proof.
intros Static At M Fr (V & Cur & Empty & Stack) Run.
destruct(literal_call_prefix _ _ _ _ _ _ s t rv (proj1 M)(literal_charge_lookup w)Run)as(v & x & Charge & Prefix & End).
lazymatch type of Charge with evaluate(_,?st)=_=>set(en:=st)in Charge end.
assert(Amt:has_word en(strlit "amount")w)by(unfold en,has_word;cbn [set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
pose proof(charge_spendable en x ev w v M Fr V Amt Charge)as Pay.
destruct(charge_gas_frame en x ev v V Charge)as(G & W).
set(paid:=set_locals(locals s)x)in End.
assert(Slots:forall i,In i [8;16;232] ->gas_cell paid ev i=gas_cell s ev i).
{ intros i In;apply W;intro Eq;apply(f_equal w2n)in Eq;destruct Fr as(_ & Hi & _);change(w2n ev+280<=2965299200)in Hi;
destruct In as[<-|[<-|[<-|[]]]];rewrite !frame_slot_offset in Eq by(change(dimword 64)with 18446744073709551616;lia);lia. }
assert(Placed:startup_stack paid ev rec).
{ change(globals paid=globals s)in G;unfold startup_stack,active_child,empty_word in *;rewrite G.
split;[exact V|split;[exact Cur|split;[exact Empty|]]].
destruct Stack as(base & sp & cap & fp & top & B & H & C & Rest);exists base,sp,cap,fp,top;rewrite !Slots by(cbn;auto);rewrite G;auto. }
pose proof(Static paid t rv (reached_child _ _ _ _ _ _ At (seq_right_run _ _ _ _ Prefix)) (mapped_preserved _ en _ _ Charge M) Fr Placed End)as Eq.
rewrite Eq;exact Pay.
Qed.

Lemma charged_tail_debit {F} w tail(s t:state 64 F) ev rec rv:
(forall (x u:state 64 F) v,mapped x ->frame_record ev ->startup_stack x ev rec ->evaluate(tail,x)=(Some(panSem.Return v),u) ->spendable u ev=spendable x ev) ->mapped s ->frame_record ev ->startup_stack s ev rec ->
evaluate(charge_first(strlit "charge_gas")w tail,s)=(Some(panSem.Return rv),t) ->
spendable t ev+w2n w=spendable s ev.
Proof. intros Pay;apply(charged_reached_debit (charge_first(strlit "charge_gas")w tail) s w tail s t ev rec rv);[intros x u v _;apply Pay|apply reached_root]. Qed.

Lemma charged_return_body {F} fuel w tail(s t:state 64 F) ev rec rv:
checked_effects(effect_function neutral_stack_call fuel)tail=true ->mapped s ->frame_record ev ->startup_stack s ev rec ->
evaluate(charge_first(strlit "charge_gas")w tail,s)=(Some(panSem.Return rv),t) ->
spendable t ev+w2n w=spendable s ev.
Proof.
intro Check;apply charged_tail_debit;intros x u v M Fr St E.
exact(proj2(neutral_stack_phrase tail x u ev rec fuel _ Check M Fr St E Logic.I)).
Qed.

Theorem charged_route_return {F} fuel b price w(s t:state 64 F) ev rec:
charged_route_price fuel b=Some w ->mapped s ->frame_record ev ->startup_stack s ev rec ->
event_step s t(opcode_returned b price) -> spendable t ev+w2n w=spendable s ev.
Proof.
intros Quote M Fr Stack (pc & z & rv & Pc & Fetch & Work & Run & End).
set(en:=dispatch_entry(frame_call_state(before_selection s)pc)(w2w b))in Run.
unfold charged_route_price in Quote;destruct(dispatch_route _ _)as[[cost [p|]]|]eqn:R;try discriminate Quote.
destruct(dispatch_route_sound _ _ _ R en eq_refl)as(_ & Route & _);rewrite Route in Run.
unfold charged_leaf_price in Quote;destruct(single_push p)as[[[f [args q]] Shape]|];[|discriminate Quote].
destruct(plain_return q)eqn:RetQ;[|discriminate Quote].
destruct(plain_return_shape _ RetQ)as(a & ->).
destruct(FLOOKUP guest_table f)as[[ps [body sh]]|]eqn:Fn;[|discriminate Quote].
destruct(first_debit body)as[[[amount tail] Code]|];[|discriminate Quote].
destruct(checked_effects _ tail)eqn:Static;[injection Quote as ->|discriminate Quote].
rewrite Shape in Run;destruct(call_then_return _ _ _ _ _ _ Run)as(vs & body' & ls & sh' & v & u & Args & Look & Body & Ret).
assert(C:code en=guest_table)by exact(proj1 M).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ C Fn Look)as ->;rewrite Code in Body.
lazymatch type of Body with evaluate(_,?st)=_=>set(entry:=st)in Body end.
pose proof(charged_return_body fuel w tail entry u ev rec v Static M Fr Stack Body)as Pay.
cbn [snd] in Ret.
rewrite evaluate_eqn in Ret;cbn[evaluate_body]in Ret;destruct(eval _ _)in Ret;[destruct(_<=?_)in Ret|];try discriminate Ret;injection Ret as _ <-.
change(spendable(state_frame t)ev+w2n w=spendable s ev);rewrite End;exact Pay.
Qed.
End Qz1bf8.

Module Qz1bf9.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzd Qzf Qzb Qz2da Qz258 Qz256 Qzfa Qz9f4 Qzd9e Qz3c6 Qz136 Qz96 Qz12c Qzd9f Qzda2 Qz275 Qz2c4 Qz200 Qz206 Qz1d0 Qza0.
Open Scope N_scope.
Import Parameters.
Import Qze04 Qzd80 Qzd8c Qzdfe Qz1e Qz257 ProtectedGlobal Qz255 Qz1a0 Qz9b Qz1e3.
Import Qze74 Qz361.
Import Qzc4 Qz1e8 Qz4d6 Qzee8 Qz4d0 Qz4c7 Qz12c Qz96.
Import Qzee9 Qzeeb Qze14 Qz1e2 Qz489 Qz30f Qze0d Qze13 Qz483 Qz2ef Qz160 Qz133 Qz1dd.
Import Qzeec Qzeed Qz2e8 Qz2d0 Qz200 Qzee7 Qzeb Qz6f Qz487 Qza1.
Import Qzef3 Qzef4 Qzef0 Qzef2.
Local Opaque guest_table guestAst evaluate dispatcher.
Import Qzf15 Qz506.
Import Qz13fd Qzeef Qz4d4 Qzf0e Qz256 Qzef0 ProtectedGlobal Qz2d0.
Example checked_stack_catalog_keys:forallb(fun k=>forallb(preserves_key k 7)effect_helpers)catalog_leaf_keys=true.
Proof. vm_compute;reflexivity. Qed.
Import Qz13fe Qz1bf4 Qz1bf5 Qz35c Qz352 Qz4d6 Qz1e8 Qz4a1.
Import Qz1bf6 Qzc4 Qz1e6 Qz136 Qzb4 Qz166 Qz6e2 Qz164 Qz206 Qz203 Qz275 Qzd9.
Import Qz1bf8 Qzb0 Qz4c5 Qzf1c Qz165.
Import Qz8a.
Import Qz754.
Lemma pop_bind_gas_reached {F} root(start:state 64 F) key sh tail(s t:state 64 F) ev rec rv:
reached root start (DecCall key sh (strlit "stack_pop")[] tail)s ->mapped s ->frame_record ev ->startup_stack s ev rec ->
evaluate(DecCall key sh (strlit "stack_pop")[] tail,s)=(Some(panSem.Return rv),t) ->
exists x z:state 64 F,mapped x /\startup_stack x ev rec /\spendable x ev=spendable s ev /\spendable z ev=spendable t ev /\
reached root start tail x /\evaluate(tail,x)=(Some(panSem.Return rv),z).
Proof.
intros At M Fr (V & Cur & Empty & St) Run;destruct(binding_return_frame _ _ _ _ _ root start s t rv At Run)as(vs & body & ls & rt & val & mid & last & Args & Look & _ & Pop & Site & Body & ->).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ (proj1 M) stack_lookup Look)as ->.
set(en:=set_locals ls(dec_clock s))in Pop.
destruct(active_frame_read en ev 16 M Fr V ltac:(lia) eq_refl)as(sp & Read).
destruct(stack_pop_frame en mid ev sp val V Read Pop)as(G & _ & Cells).
pose proof(stack_pop_placed en mid ev (Some(panSem.Return val)) M Fr V St Pop Logic.I)as Prev.
lazymatch type of Body with evaluate(_,?st)=_=>set(x:=st)in Body end.
exists x,last;split;[exact(mapped_preserved _ en _ _ Pop M)|split].
- unfold startup_stack,active_child,empty_word in *;change(globals x=globals s)in G;rewrite G;auto.
- assert(Same:spendable mid ev=spendable s ev).
{ unfold spendable,Qz352.cell_nat,gas_cell;rewrite !Cells by(intro Eq;apply offset_equal in Eq;try reflexivity;discriminate);reflexivity. }
split;[exact Same|split;[|exact(conj Site Body)]].
unfold leave_local;repeat match goal with |-context[match ?x with Some _=>_ |None=>_ end]=>destruct x end;reflexivity.
Qed.
Lemma pop_bind_gas {F} key sh tail(s t:state 64 F) ev rec rv:
mapped s ->frame_record ev ->startup_stack s ev rec ->
evaluate(DecCall key sh (strlit "stack_pop")[] tail,s)=(Some(panSem.Return rv),t) ->
exists x z:state 64 F,mapped x /\startup_stack x ev rec /\spendable x ev=spendable s ev /\spendable z ev=spendable t ev /\
evaluate(tail,x)=(Some(panSem.Return rv),z).
Proof.
intros M Fr S Run;destruct(pop_bind_gas_reached _ s key sh tail s t ev rec rv (reached_root _ _) M Fr S Run)
as(x & z & Mx & St & B & A & _ & E);exists x,z;auto 7.
Qed.
Definition blobhash_tail:=match function_body guestFn_op_blobhash with DecCall _ _ _ _ (Seq _ q)=>q|_=>panLang.Skip end.
Example blobhash_suffix_neutral:checked_effects(effect_function neutral_stack_call 3)blobhash_tail=true.
Proof. vm_compute;reflexivity. Qed.
Theorem blobhash_body_debit {F}(s t:state 64 F)ev rec rv:
mapped s ->frame_record ev ->startup_stack s ev rec ->
evaluate(function_body guestFn_op_blobhash,s)=(Some(panSem.Return rv),t) ->spendable t ev+3=spendable s ev.
Proof.
intros M Fr Stack Run.
change(evaluate(DecCall (strlit "iv")(Comb[One;One;One;One])(strlit "stack_pop")[] (charge_first(strlit "charge_gas")(n2w 3)blobhash_tail),s)=(Some(panSem.Return rv),t))in Run.
destruct(pop_bind_gas _ _ _ s t ev rec rv M Fr Stack Run)as(x & z & Mx & Sx & Before & After & Rest).
rewrite <-Before,<-After;exact(charged_return_body 3 (n2w 3)blobhash_tail x z ev rec rv blobhash_suffix_neutral Mx Fr Sx Rest).
Qed.

Theorem priced_nullary_event {F} f body (b:word 8) price (s t:state 64 F) fee ev rec:
routed_leaf(w2n b)=Some(nullary_leaf f) ->lookup_code guest_table f (@nil(panSem.v 64))=Some(body,(FEMPTY,One)) ->
(forall (x u:state 64 F) rv,mapped x ->frame_record ev ->startup_stack x ev rec ->
evaluate(body,x)=(Some(panSem.Return rv),u) ->spendable u ev+fee<=spendable x ev) ->
mapped s ->frame_record ev ->startup_stack s ev rec ->event_step s t(opcode_returned b price) ->
spendable t ev+fee<=spendable s ev.
Proof.
intros Route Fn Pay M Fr St (pc & z & rv & _ & _ & _ & Run & End).
set(en:=dispatch_entry(frame_call_state(before_selection s)pc)(w2w b))in Run.
unfold routed_leaf in Route;destruct(dispatch_route _ _)as[[cost [p|]]|]eqn:R;try discriminate Route;injection Route as ->.
destruct(dispatch_route_sound _ _ _ R en eq_refl)as(_ & Eq & _);rewrite Eq in Run.
destruct(nullary_leaf_returns f body en z rv (proj1 M) Fn Run)as(v & u & Body & Mem & G).
specialize(Pay (set_locals FEMPTY(dec_clock en)) u v M Fr St Body);change(spendable(state_frame t)ev+fee<=spendable s ev);rewrite End.
change(spendable z ev+fee<=spendable s ev);unfold spendable,Qz352.cell_nat,gas_cell;rewrite Mem;exact Pay.
Qed.

Example blobhash_route:routed_leaf 73=Some(nullary_leaf(strlit "op_blobhash")) /\
lookup_code guest_table(strlit "op_blobhash")(@nil(panSem.v 64))=Some(function_body guestFn_op_blobhash,(FEMPTY,One)).
Proof. split;[vm_compute;reflexivity|]. unfold lookup_code.
assert(Fn:FLOOKUP guest_table(strlit "op_blobhash")=Some([],(function_body guestFn_op_blobhash,One)))by(vm_compute;reflexivity).
rewrite Fn;match goal with |-context[bool_decide ?P]=>assert(B:bool_decide P=true)by(apply bool_decide_spec;repeat constructor);rewrite B end;reflexivity.
Qed.
Theorem blobhash_event_debit {F}(s t:state 64 F)b price ev rec:
w2n b=73 ->mapped s ->frame_record ev ->startup_stack s ev rec ->event_step s t(opcode_returned b price) ->
spendable t ev+3<=spendable s ev.
Proof.
intros Byte;apply(priced_nullary_event (strlit "op_blobhash") (function_body guestFn_op_blobhash) b price s t 3 ev rec);[rewrite Byte;exact(proj1 blobhash_route)|exact(proj2 blobhash_route)|].
intros x u rv M Fr St Body;rewrite(blobhash_body_debit x u ev rec rv M Fr St Body);lia.
Qed.
End Qz1bf9.

Module Qz1bfa.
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
Import Qzef3 Qzef0 Qzf0e Qza0 Qza1 Qz1e Qz15 Qz505 Qz1dd Qzd Qzf Qz136 Qz96 Qz12c Qz2d0 Qzd9f Qz4c7 Qz487 Qz483 Qzeeb Qze14 Qzeec Qz203 Qzb Qz1e2 Qz1d0 Qz165 Qz1403 Qz1406 Qz1405 Qz140c Qz1408 Qz140b Qz140a Qz1409 Qz1407 Qz1404 Qz1d2 Qz500 Qzfa Qz2e4 Qz200 Qzf1a Qzf19 Qz1ee Qzc4 Qzef2 Qz8a Qz190 Qz30f Qz2e7.
Import Qz1d6 Qz140e Qz36b.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz166 Qz1bf8 Qz1bf6 Qz13ff Qz140f Qz1417 Qz35c Qz352 Qz1bf9 Qzf1c Qz275.
Definition swap_gas_state {F} ev rec amount(s:state 64 F):=startup_stack s ev rec /\spendable s ev=amount.
Lemma swap_gas_data {F}(s t:state 64 F) ev rec amount:memory_globals t=memory_globals s ->
swap_gas_state ev rec amount s ->swap_gas_state ev rec amount t.
Proof. intros Eq (St & Bal);split;[exact(startup_stack_data s t ev rec Eq St)|].
unfold spendable,Qz352.cell_nat,gas_cell;rewrite(f_equal fst Eq:memory t=memory s);exact Bal. Qed.

Lemma positioned_gas_call {F}(s t:state 64 F) ev rec amount a b i j sp r:
mapped s ->frame_record ev ->eval s a=Some(ValWord i) ->eval s b=Some(ValWord j) ->gas_cell s ev 16=panSem.Word sp ->
w2n i<w2n sp ->w2n j<w2n sp ->swap_gas_state ev rec amount s ->evaluate(positioned_swap_call a b,s)=(r,t) ->
launch_flow r ->swap_gas_state ev rec amount t.
Proof.
intros M Fr Left Right Height FitsI FitsJ Live E Flow;unfold positioned_swap_call in E;
rewrite evaluate_eqn in E;cbn[evaluate_body extra.OPT_MMAP]in E;rewrite Left,Right in E;cbn[option.OPTION_BIND]in E.
assert(Fn:FLOOKUP guest_table(strlit "stack_swap_positions")=Some([(strlit "i",One);(strlit "j",One)],(function_body guestFn_stack_swap_positions,One)))by(vm_compute;reflexivity).
unfold lookup_code in E;rewrite(proj1 M),Fn in E;destruct(_ && _)%bool in E;[|injection E as <- <-;contradiction].
destruct(clock s=?0)in E;[injection E as <- <-;contradiction|];rewrite fix_clock_evaluate in E.
lazymatch type of E with context[evaluate(function_body guestFn_stack_swap_positions,?st)]=>set(en:=st)in E end.
destruct(evaluate(function_body guestFn_stack_swap_positions,en))as[[res|]u]eqn:Body;try rewrite Body in E.
2:{ injection E as <- <-;contradiction. }
destruct res as[| | | |v|tag ex|evt];try solve[injection E as <- <-;contradiction].
- destruct(negb _)in E;injection E as <- <-;[contradiction|];apply(swap_gas_data u _ ev rec amount eq_refl).
destruct Live as((Ev & Cur & Empty & base & h & cap & fp & top & B & H & C & Size & Limit & Low & Gap & Rest) & Balance).
rewrite Height in H;injection H as <-.
destruct(swap_positions_memory en u ev i j sp base cap v M Fr Ev eq_refl eq_refl Height B Gap Size FitsI FitsJ Body)as(G & W).
assert(Slots:forall i,i<280 ->gas_cell u ev i=gas_cell s ev i).
{ intros k Hi;apply W;right;rewrite frame_slot_offset by(destruct Fr as(_ & Max & _);change(w2n ev+280<=2965299200)in Max;change(dimword 64)with 18446744073709551616;lia);lia. }
change(globals u=globals s)in G.
split;[unfold startup_stack,active_child,empty_word in *;rewrite G;split;[exact Ev|split;[exact Cur|split;[exact Empty|]]]|].
+ exists base,sp,cap,fp,top;rewrite !Slots by lia;rewrite G;auto 8.
+ unfold spendable,Qz352.cell_nat;rewrite !Slots by lia;exact Balance.
- injection E as <- <-;change(tag=strlit "EvmErr")in Flow;subst tag.
exfalso;exact(Qz4a1.evm_error_free_sound (fun _=>false)(fun _ Bad=>False_rect _ ltac:(discriminate Bad)) (function_body guestFn_stack_swap_positions) eq_refl en u _ (proj1 M) Body).
Qed.

Lemma swap_suffix_gas {F} (exchange:bool)(s t:state 64 F)ev rec v:
mapped s ->frame_record ev ->startup_stack s ev rec ->
evaluate((if exchange then exchange_read else swapn_read),s)=(Some(panSem.Return v),t) ->
spendable t ev=spendable s ev.
Proof.
intros M Fr St Body.
set(P:=@swap_gas_state F ev rec (spendable s ev)).
assert(Tail:forall stmt x y r,In stmt [extended_swap_end;exchange_branch;exchange_guard] ->
mapped x ->frame_record ev ->P x ->evaluate(stmt,x)=(r,y) ->launch_flow r ->P y).
{ intros stmt x y r In Mx Field (S & B) E Good.
assert(C:checked_effects(effect_function neutral_stack_call 1)stmt=true)by(destruct In as[<-|[<-|[<-|[]]]];reflexivity).
destruct(neutral_stack_phrase stmt x y ev rec 1 r C Mx Field S E Good)as(Sy & Eq);exact(conj Sy(eq_trans Eq B)). }
assert(Pt:P t).
{ destruct exchange.
all:first[refine(exchange_read_preserves ev rec P _ _ Tail _ s t _ M Fr (conj St eq_refl) Body Logic.I)|
refine(swapn_read_preserves ev rec P _ _ Tail _ s t _ M Fr (conj St eq_refl) Body Logic.I)].
all:first[exact(fun x (S:P x)=>proj1 S)|exact(fun x y=>swap_gas_data x y ev rec _)|exact(fun x y a b i j sp r=>positioned_gas_call x y ev rec _ a b i j sp r)]. }
exact(proj2 Pt).
Qed.

Theorem extended_swap_event_debit {F} exchange(s t:state 64 F)b price ev rec:
w2n b=extended_swap_byte exchange ->mapped s ->frame_record ev ->startup_stack s ev rec ->event_step s t(opcode_returned b price) ->
spendable t ev+3<=spendable s ev.
Proof.
intros Byte;destruct(extended_swap_route exchange)as((cost & R) & Fn).
apply(priced_nullary_event (extended_swap_name exchange)(extended_swap_body exchange) b price s t 3 ev rec);
[unfold routed_leaf;rewrite Byte,R;reflexivity|exact Fn|].
intros x u rv M Fr St Body.
assert(Run:evaluate(charge_first(strlit "charge_gas")(n2w 3)(if exchange then exchange_read else swapn_read),x)=(Some(panSem.Return rv),u))by(destruct exchange;exact Body).
pose proof(charged_tail_debit (n2w 3)_ x u ev rec rv (fun a z v=>swap_suffix_gas exchange a z ev rec v) M Fr St Run)as Eq.
change(spendable u ev+3=spendable x ev)in Eq;lia.
Qed.
End Qz1bfa.

Module Qz1bfb.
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
Import SourceSemantics.
Import Qz1d0 Qz1dd Qz1e3 Qz15 Qzd Qzf Qz26 Qz1e Qz257 Qz342 Qz9fa Qz9b.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.
Import Qzd17 Qz199e Qz1719 Qz9b0 Qza02 Qz505 Qz30f Qz1d0 Qz1930 Qz192f Qz2e9 Qz483.
Definition ancestor_call_mark(p:prog 64):=match p with panLang.Call _ f _|DecCall _ _ f _ _=>bool_decide(f=strlit "track_ancestor_access")|_=>false end.
Definition before_ancestor f:=before_driver_init f &&negb(bool_decide(f=strlit "op_blockhash") || bool_decide(f=strlit "op_dispatch")).
Example ancestor_after_init:
forallb(cut_entry tail_marker ancestor_call_mark before_ancestor)(functions guestAst)=true /\
before_cut tail_marker ancestor_call_mark before_ancestor Qz15.entry_call=true.
Proof. vm_compute;split;reflexivity. Qed.
Lemma ancestor_caller_bounds input ctxt s0 k site args x:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz15.entry_call start site x ->calls_here site(strlit "track_ancestor_access")args ->
exists bs,FLOOKUP(globals x)(strlit "bs")=Some(ValWord bs) /\w2n bs+80<=scratchStart.
Proof.
intros D start At Here;assert(C:code start=guest_table)by exact(evaluate_decls_functions _ guestAst s0 D).
assert(Bad:before_cut tail_marker ancestor_call_mark before_ancestor site=false).
{ destruct site;cbn[calls_here]in Here;try contradiction;destruct Here as[-> ->];reflexivity. }
destruct(reached_cut _ _ _ (proj1 ancestor_after_init) _ _ _ _ C (proj2 ancestor_after_init) Bad At)as(q & st & K & Reach & From).
pose proof(reached_selected tail_marker _ _ _ _ C Reach K)as Member;rewrite unique_initialized_tail in Member;destruct Member as[<-|[]].
destruct(initialized_empty_sponge_table input ctxt s0 k st D Reach)as(hp & Heap & Hi & bs & tab & B & _ & _ & Gap & Fit & _).
exists bs;split;[rewrite(proj2(reached_keeps_key _ _ (proj1 block_pointer_after_init) _ _ _ _ (path_code _ _ C _ _ Reach)(proj2 block_pointer_after_init)From));exact B|change(w2n heap_limit)with scratchStart in Hi;lia].
Qed.
Theorem ancestor_call_scratch input ctxt s0 k x site args p ls rt r z:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz15.entry_call start site x ->calls_here site(strlit "track_ancestor_access")args ->
Qz1d0.entry_call x(strlit "track_ancestor_access")args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(r,z) ->
finish_or_error r ->globals z=globals x /\forall a,scratchStart<=w2n a ->memory z a=memory x a.
Proof.
intros D start At Site Enter Run Good.
destruct(ancestor_caller_bounds input ctxt s0 k site args x D At Site)as(bs & B & Fit).
pose proof(path_code _ start(evaluate_decls_functions _ guestAst s0 D) _ _ At)as C.
assert(Fn:FLOOKUP guest_table(strlit "track_ancestor_access")=Some([(strlit "offset",One)],(function_body guestFn_track_ancestor_access,One)))by(vm_compute;reflexivity).
destruct Enter as(vs & Args & Look & Tick);rewrite C in Look.
destruct(unary_entry_value _ _ _ _ _ _ _ _ Fn Look)as(off & _ & Of & ->);set(en:=set_locals ls(dec_clock x))in *.
destruct r as[[| | | |ret|tag ex|evt]|];try contradiction.
- split;[exact(proj1(ancestor_return_frame en z bs off (n2w scratchStart) ret B Of ltac:(change(w2n(n2w scratchStart:word 64))with scratchStart;lia)Run))|].
intros a A;exact(proj2(ancestor_return_frame en z bs off a ret B Of ltac:(lia)Run)).
- change(tag=strlit "EvmErr")in Good;subst tag;exfalso.
exact(primitive_evm_error_free_sound _ (primitive_evm_safe_callee_sound 6) (function_body guestFn_track_ancestor_access) ltac:(vm_compute;reflexivity) en z _ C Run).
Qed.
End Qz1bfb.

Module Qz1bfc.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzd Qzf Qzb Qz2da Qz258 Qz256 Qzfa Qz9f4 Qzd9e Qz3c6 Qz136 Qz96 Qz12c Qzd9f Qzda2 Qz275 Qz2c4 Qz200 Qz206 Qz1d0 Qza0.
Open Scope N_scope.
Import Parameters.
Import Qze04 Qzd80 Qzd8c Qzdfe Qz1e Qz257 ProtectedGlobal Qz255 Qz1a0 Qz9b Qz1e3.
Import Qze74 Qz361.
Import Qzc4 Qz1e8 Qz4d6 Qzee8 Qz4d0 Qz4c7 Qz12c Qz96.
Import Qzee9 Qzeeb Qze14 Qz1e2 Qz489 Qz30f Qze0d Qze13 Qz483 Qz2ef Qz160 Qz133 Qz1dd.
Import Qzeec Qzeed Qz2e8 Qz2d0 Qz200 Qzee7 Qzeb Qz6f Qz487 Qza1.
Import Qzef3 Qzef4 Qzef0 Qzef2.
Local Opaque guest_table guestAst evaluate dispatcher.
Import Qzf15.
Import Qzf17 Qz504 Qz500 Qz6f3 Qz502 Qz1ee Qzf18 Qzb4 Qz506.
Import Qz4c7 Qz4cc Qz129 Qz135 Qz4c9 Qzef0 Qz9d Qz8a Qzd5.
Import asm.
Import lemmas.
Import Qzf38 Qzf33 Qzf19.
Import Qzf41 Qzf42 Qzf44 Qz785 Qz799 Qz509 Qz248 Qz798 Qz2da.
Import Qzf45 Qz1410 Qz1411 Qz13fe Qzf0e Qz13fd.
Import Qz13e0 Qz13e1 Qz1418 Qz13e7 Qz13d3 Qz122f Qzf43 Qz505 Qz87a.
Import SourceSemantics.
Import Qz16b7 Qz1bcf Qz1bb6 Qz1bef Qz130d Qz7a5 Qz7a6 Qz16b6 Qz192f Qz98d Qz4a1 Qz432 Qz26 Qz45f Qz257.
Inductive workspace_arithmetic:=divide_words | multiply_mod | add_mod | blob_price.
Definition arithmetic_kernel op:=function_body(match op with divide_words=>guestFn_u256_divmod|multiply_mod=>guestFn_u256_mulmod|add_mod=>guestFn_u256_addmod|blob_price=>guestFn_calculate_blob_gas_price end).
Definition arithmetic_head(p:prog 64):=match p with
|Seq (If _ (panLang.Return (panLang.RStruct _)) panLang.Skip) (DecCall _ _ name _ _)=>(bool_decide(name=strlit "u256_lt") || bool_decide(name=strlit "u256_add_carry"))
|Seq (If _ (panLang.Return (panLang.RStruct _)) panLang.Skip) (Dec _ _ (Op _ [Var Global key;_]) _)=>bool_decide(key=workspace_key)
|DecCall _ _ name _ _=>bool_decide(name=strlit "taylor_exponential")
|_=>false end.
Example arithmetic_head_checked:digit_observer_checked arithmetic_head=true.
Proof. vm_compute;reflexivity. Qed.
Lemma arithmetic_head_marks wide:arithmetic_head(arithmetic_kernel wide)=true.
Proof. destruct wide;reflexivity. Qed.
Theorem initialized_arithmetic_scratch input ctxt s0 k wide s t r:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz15.entry_call start(arithmetic_kernel wide)s ->evaluate(arithmetic_kernel wide,s)=(r,t) ->finish_or_error r ->
globals t=globals s /\forall a,scratchStart<=w2n a ->memory t a=memory s a.
Proof.
intros D start At Run Flow.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_code _ _ (proj1 M) _ _ At)as C.
destruct(reached_digit_workspace start s arithmetic_head _ M (declaration_base _ _ _ D)(declared_workspace_zero _ _ D)
arithmetic_head_checked(arithmetic_head_marks wide) At)as(ws & _ & Ws & hp & _ & Fit & Hi).
split.
- apply fmap_eq_flookup;intro key.
exact(full_globals_sound key _ (preserves_key_sound key 8)(arithmetic_kernel wide) ltac:(destruct wide;vm_compute;reflexivity) s t r C Run).
- intros a Above;destruct r as[[| | | |rv|tag ex|evt]|];try contradiction.
+ assert(Fits:w2n ws+640<=w2n a)by(change(w2n heap_limit)with scratchStart in Hi;lia).
destruct wide;[exact(reached_arithmetic_word false start s t ws a rv M At Ws Fits Run)|exact(reached_arithmetic_word true start s t ws a rv M At Ws Fits Run)|exact(reached_addmod_word start s t ws a rv M At Ws Fits Run)|exact(blob_price_high_words start s t ws rv M At Ws Run a Fits)].
+ change(tag=strlit "EvmErr")in Flow;subst tag.
exfalso;exact(primitive_evm_error_free_sound _ (primitive_evm_safe_callee_sound 14)(arithmetic_kernel wide) ltac:(destruct wide;vm_compute;reflexivity) s t _ C Run).
Qed.
End Qz1bfc.

Module Qz1bfd.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzd Qzf Qzb Qz2da Qz258 Qz256 Qzfa Qz9f4 Qzd9e Qz3c6 Qz136 Qz96 Qz12c Qzd9f Qzda2 Qz275 Qz2c4 Qz200 Qz206 Qz1d0 Qza0.
Open Scope N_scope.
Import Parameters.
Import Qze04 Qzd80 Qzd8c Qzdfe Qz1e Qz257 ProtectedGlobal Qz255 Qz1a0 Qz9b Qz1e3.
Import Qze74 Qz361.
Import Qzc4 Qz1e8 Qz4d6 Qzee8 Qz4d0 Qz4c7 Qz12c Qz96.
Import Qzee9 Qzeeb Qze14 Qz1e2 Qz489 Qz30f Qze0d Qze13 Qz483 Qz2ef Qz160 Qz133 Qz1dd.
Import Qzeec Qzeed Qz2e8 Qz2d0 Qz200 Qzee7 Qzeb Qz6f Qz487 Qza1.
Import Qzef3 Qzef4 Qzef0 Qzef2.
Local Opaque guest_table guestAst evaluate dispatcher.
Import Qzf15.
Import Qzf17 Qz504 Qz500 Qz6f3 Qz502 Qz1ee Qzf18 Qzb4 Qz506.
Import Qz4c7 Qz4cc Qz129 Qz135 Qz4c9 Qzef0 Qz9d Qz8a Qzd5.
Import asm.
Import lemmas.
Import Qzf38 Qzf33 Qzf19.
Import Qzf41 Qzf42 Qzf44 Qz785 Qz799 Qz509 Qz248 Qz798 Qz2da.
Import Qzf45 Qz1410 Qz1411 Qz13fe Qzf0e Qz13fd.
Import Qz13e0 Qz13e1 Qz1418 Qz13e7 Qz13d3 Qz122f Qzf43 Qz505 Qz87a.
Import SourceSemantics.
Import Qz1bfb Qz1bfc Qz1bf3 Qz26 Qz45f Qz13e3 Qz1418 Qz1bf0.
Definition workspace_function f:=if bool_decide(f=strlit "u256_divmod")then Some divide_words
else if bool_decide(f=strlit "u256_mulmod")then Some multiply_mod
else if bool_decide(f=strlit "u256_addmod")then Some add_mod else if bool_decide(f=strlit "calculate_blob_gas_price")then Some blob_price else None.
Definition workspace_call f:=bool_decide(f=strlit "track_ancestor_access") || match workspace_function f with Some _=>true|_=>false end.
Lemma workspace_lookup f op:workspace_function f=Some op ->
exists ps rt,FLOOKUP guest_table f=Some(ps,(arithmetic_kernel op,rt)).
Proof.
unfold workspace_function;repeat match goal with |-context[if bool_decide ?T then _ else _]=>destruct(bool_decide T)eqn:? end;try discriminate;
intro H;injection H as <-;match goal with E:bool_decide(_=_)=true |- _=>apply bool_decide_spec in E;subst f end;vm_compute;eauto.
Qed.
Theorem workspace_call_frame input ctxt s0 k root origin (P:state 64 HostMemory.HostMemory->Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz15.entry_call start root origin ->
(forall x z,globals z=globals x ->(forall a,scratchStart<=w2n a ->memory z a=memory x a) ->P x ->P z) ->
forall site f args,workspace_call f=true ->calls_here site f args ->preserves_invocation root origin P site f args.
Proof.
intros D start Root Transfer site f args Selected Here x p ls rt r z At Prior Enter E Flow.
unfold workspace_call in Selected;apply orb_true_iff in Selected as[Ancestor|Selected].
{ apply bool_decide_spec in Ancestor;subst f;destruct(ancestor_call_scratch input ctxt s0 k x site args p ls rt r z D (reached_trans _ _ _ _ _ _ Root At)Here Enter E Flow)as(G & W);exact(Transfer x z G W Prior). }
destruct(workspace_function f)as[op|]eqn:Kind;[|discriminate].
destruct(workspace_lookup _ _ Kind)as(ps & sh & Fn).
pose proof(path_code _ start (evaluate_decls_functions _ guestAst s0 D) _ _ (reached_trans _ _ _ _ _ _ Root At))as C.
pose proof Enter as(vs & _ & L & _);pose proof(mapped_body _ _ _ _ _ _ _ _ _ C Fn L)as ->.
assert(Body:reached Qz15.entry_call start(arithmetic_kernel op)(set_locals ls(dec_clock x))).
{ eapply reached_child;[exact(reached_trans _ _ _ _ _ _ Root At)|];destruct site;cbn[calls_here]in Here;try contradiction;destruct Here as[-> ->];eapply called_run || eapply bound_run;exact Enter. }
destruct(initialized_arithmetic_scratch input ctxt s0 k op _ z r D Body E Flow)as(G & W).
exact(Transfer x z G W Prior).
Qed.
Definition arithmetic_bank_call f:=stack_effect f || workspace_call f.
Definition priced_arithmetic_byte op:=opcode_effect_check arithmetic_bank_call 5 op.
Example arithmetic_bank_bytes:forallb(fun n=>priced_arithmetic_byte(n2w n))[4;5;6;7;8;9;74;64]=true.
Proof. vm_compute;reflexivity. Qed.

Theorem arithmetic_bank_dispatch input ctxt s0 k s z ev rec op r:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz15.entry_call start dispatcher s ->priced_arithmetic_byte op=true ->has_word s(strlit "op")op ->
frame_record ev ->w2n rec+104<=w2n ev ->executing_stack_state s ev rec ->
evaluate(dispatcher,s)=(r,z) ->finish_or_error r ->bank_words s z ev rec.
Proof.
intros D start At Check Arg Fr Gap Live Run Good.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M At)as Ms.
set(P:=fun x=>bank_words s x ev rec).
assert(T:forall x y,memory_globals y=memory_globals x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y)by(intros x y Eq _ _;exact(bank_words_data s x y ev rec Eq)).
refine(checked_opcode_effects dispatcher s P T arithmetic_bank_call _ Ms 5 op s z r Check Arg (reached_root _ _) (conj Live(fun _ _=>eq_refl)) Run Good).
intros site f args Ch Here;apply orb_true_iff in Ch as[Eff|Ws].
- intros x body ls rt o y Visit (Placed & Seen) Entry Body Good0;split.
+ exact(executing_stack_writer dispatcher s ev rec Ms Fr site f args Eff Here x body ls rt o y Visit Placed Entry Body Good0).
+ intros a W;exact(proj2(stack_writer_cell dispatcher s ev rec a (memory s a) Ms Fr Gap (proj1 W) site f args Eff Here x body ls rt o y Visit (conj Placed(Seen a W)) Entry Body Good0)).
- exact(workspace_call_frame input ctxt s0 k dispatcher s P D At (fun x z=>scratch_frame_bank s x z ev rec Fr Gap) site f args Ws Here).
Qed.
End Qz1bfd.

Module Qz1bfe.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzd Qzf Qzb Qz2da Qz258 Qz256 Qzfa Qz9f4 Qzd9e Qz3c6 Qz136 Qz96 Qz12c Qzd9f Qzda2 Qz275 Qz2c4 Qz200 Qz206 Qz1d0 Qza0.
Open Scope N_scope.
Import Parameters.
Import Qze04 Qzd80 Qzd8c Qzdfe Qz1e Qz257 ProtectedGlobal Qz255 Qz1a0 Qz9b Qz1e3.
Import Qze74 Qz361.
Import Qzc4 Qz1e8 Qz4d6 Qzee8 Qz4d0 Qz4c7 Qz12c Qz96.
Import Qzee9 Qzeeb Qze14 Qz1e2 Qz489 Qz30f Qze0d Qze13 Qz483 Qz2ef Qz160 Qz133 Qz1dd.
Import Qzeec Qzeed Qz2e8 Qz2d0 Qz200 Qzee7 Qzeb Qz6f Qz487 Qza1.
Import Qzef3 Qzef4 Qzef0 Qzef2.
Local Opaque guest_table guestAst evaluate dispatcher.
Import Qzf15.
Import Qzf17 Qz504 Qz500 Qz6f3 Qz502 Qz1ee Qzf18 Qzb4 Qz506.
Import Qz4c7 Qz4cc Qz129 Qz135 Qz4c9 Qzef0 Qz9d Qz8a Qzd5.
Import asm.
Import lemmas.
Import Qzf38 Qzf33 Qzf19.
Import Qzf41 Qzf42 Qzf44 Qz785 Qz799 Qz509 Qz248 Qz798 Qz2da.
Import Qzf45 Qz1410 Qz1411 Qz13fe Qzf0e Qz13fd.
Import Qz13e0 Qz13e1 Qz1418 Qz13e7 Qz13d3 Qz122f Qzf43 Qz505 Qz87a.
Import SourceSemantics.
Import Qz1bfd Qz1bf3 Qz26 Qz45f Qz1bf6 Qz35c Qz352 Qz1bfa Qz1bf8 Qz1bf9 Qz166.
Definition workspace_suffix:=invariant_check (checked_effects(effect_function neutral_stack_call 2))(effect_function workspace_call 5).
Lemma workspace_suffix_gas input ctxt s0 k p s t ev rec v:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz15.entry_call start p s ->workspace_suffix p=true ->frame_record ev ->startup_stack s ev rec ->
evaluate(p,s)=(Some(panSem.Return v),t) ->spendable t ev=spendable s ev.
Proof.
intros D start At Check Fr Live Run.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M At)as Ms.
set(P:=@swap_gas_state HostMemory.HostMemory ev rec(spendable s ev)).
assert(T:forall x y,memory_globals y=memory_globals x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y)by(intros x y Eq _ _;exact(swap_gas_data x y _ _ _ Eq)).
assert(W:forall x y,globals y=globals x ->(forall a,scratchStart<=w2n a ->memory y a=memory x a) ->P x ->P y).
{ intros x y G Keeps ((V & Cur & Empty & Stack) & Bal);split;[|rewrite(scratch_frame_spendable x y ev Fr Keeps);exact Bal].
unfold startup_stack,active_child,empty_word in *;rewrite G;split;[exact V|split;[exact Cur|split;[exact Empty|]]].
destruct Stack as(base & h & cap & fp & top & Facts);exists base,h,cap,fp,top;rewrite !(scratch_frame_slots x y ev Fr Keeps) by lia;now rewrite G. }
refine(proj2(framed_invariant_check p s P T _ _ _ (checked_function_invocation p s P T workspace_call (workspace_call_frame input ctxt s0 k p s P D At W) Ms 5) Ms p Check s _ t (reached_root _ _) (conj Live eq_refl)Run I)).
intros q Ch x r y Visit (St & Bal) E Flow;destruct(neutral_stack_phrase q x y ev rec 2 r Ch(path_mapped _ _ _ _ Ms Visit)Fr St E Flow)as(A & B);split;[exact A|congruence].
Qed.

Definition pop_prefix(p:prog 64):option {ksq:varname*shape*prog 64 | p=DecCall(fst(fst ksq))(snd(fst ksq))(strlit "stack_pop")[](snd ksq)}:=
match p as q return option {ksq|q=DecCall(fst(fst ksq))(snd(fst ksq))(strlit "stack_pop")[](snd ksq)} with
|DecCall k sh f [] tail=>match decide(f=strlit "stack_pop")with
|left E=>Some(exist _ (k,sh,tail)(f_equal(fun name=>DecCall k sh name [] tail) E))|right _=>None end
|_=>None end.
Fixpoint workspace_charge_quote depth p:option(word 64):=match first_debit p with
|Some(exist _ (w,tail) _)=>if workspace_suffix tail then Some w else None
|None=>match depth,pop_prefix p with S n,Some(exist _ (_,tail) _)=>workspace_charge_quote n tail|_,_=>None end end.
Theorem workspace_charge_sound input ctxt s0 k depth:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
forall p s t v ev rec fee,reached Qz15.entry_call start p s ->workspace_charge_quote depth p=Some fee ->
frame_record ev ->startup_stack s ev rec ->evaluate(p,s)=(Some(panSem.Return v),t) ->spendable t ev+w2n fee=spendable s ev.
Proof.
intros D start;assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
induction depth as[|n IH];intros p s t v ev rec fee At Check Fr St Run;
pose proof(path_mapped _ _ _ _ M At)as Ms;cbn[workspace_charge_quote]in Check;
destruct(first_debit p)as[[[w tail]Shape]|]eqn:C;try discriminate Check.
1,2:destruct(workspace_suffix tail)eqn:Neutral;[|discriminate Check];injection Check as <-;subst p;
refine(charged_reached_debit _ start w tail s t ev rec v _ At Ms Fr St Run);
intros x u rv Reach _ Fm Sx E;exact(workspace_suffix_gas input ctxt s0 k tail x u ev rec rv D Reach Neutral Fm Sx E).
destruct(pop_prefix p)as[[[[key sh] tail] Shape]|];[|discriminate Check];subst p.
destruct(pop_bind_gas_reached _ start key sh tail s t ev rec v At Ms Fr St Run)as(x & z & Mx & Sx & Before & After & Reach & Body).
rewrite <-Before,<-After;exact(IH tail x z v ev rec fee Reach Check Fr Sx Body).
Qed.
End Qz1bfe.

Module Qz1bff.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzd Qzf Qzb Qz2da Qz258 Qz256 Qzfa Qz9f4 Qzd9e Qz3c6 Qz136 Qz96 Qz12c Qzd9f Qzda2 Qz275 Qz2c4 Qz200 Qz206 Qz1d0 Qza0.
Open Scope N_scope.
Import Parameters.
Import Qze04 Qzd80 Qzd8c Qzdfe Qz1e Qz257 ProtectedGlobal Qz255 Qz1a0 Qz9b Qz1e3.
Import Qze74 Qz361.
Import Qzc4 Qz1e8 Qz4d6 Qzee8 Qz4d0 Qz4c7 Qz12c Qz96.
Import Qzee9 Qzeeb Qze14 Qz1e2 Qz489 Qz30f Qze0d Qze13 Qz483 Qz2ef Qz160 Qz133 Qz1dd.
Import Qzeec Qzeed Qz2e8 Qz2d0 Qz200 Qzee7 Qzeb Qz6f Qz487 Qza1.
Import Qzef3 Qzef4 Qzef0 Qzef2.
Local Opaque guest_table guestAst evaluate dispatcher.
Import Qzf15.
Import Qzf17 Qz504 Qz500 Qz6f3 Qz502 Qz1ee Qzd5 Qzf18 Qzb4 Qz506.
Import Qz13fe Qz13fd Qzf0e.
Import Qzf46 Qzf48.
Import SourceSemantics.
Import Qz130d Qz1bef Qz45f Qz26 Qz7a5 Qz7a6 Qz16b6 Qz1bf3 Qz1418 Qz1bf6 Qz35c Qz352.
Import Qz1bf7 Qz489 Qz505 Qz4cb Qz22 Qz27c Qz1e5 Qz1bfa Qz1bf8 Qz1bf9 Qz1bf0 Qz206 Qz166.
Lemma calldata_suffix_exits {F}(s t:state 64 F):evaluate(calldata_suffix,s)<>(None,t).
Proof.
intro E;unfold calldata_suffix in E;cbn[function_body guestFn_op_calldataload body]in E.
destruct(bind_done_state _ _ _ _ _ s t E)as(vs & p & ls & rt & v & u & z & _ & _ & _ & E1 & _).
destruct(bind_done_state _ _ _ _ _ _ _ E1)as(vs2 & p2 & ls2 & rt2 & v2 & u2 & z2 & _ & _ & _ & E2 & _).
destruct(seq_done _ _ _ _ E2)as(mid & _ & E3).
destruct(bind_done_state _ _ _ _ _ _ _ E3)as(vs3 & p3 & ls3 & rt3 & v3 & u3 & z3 & _ & _ & _ & E4 & _).
lazymatch type of E4 with evaluate(?p,?u)=_=>exact(no_fallthrough p eq_refl u z3 E4)end.
Qed.

Definition calldata_after_fee:=match function_body guestFn_op_calldataload with DecCall _ _ _ _ (Seq _ q)=>q|_=>panLang.Skip end.

Lemma calldata_after_rule input ctxt s0 k (P:state 64 HostMemory.HostMemory->Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
(forall x y,memory_globals y=memory_globals x ->P x ->P y) ->
(forall x y,globals y=globals x ->(forall a,scratchStart<=w2n a ->memory y a=memory x a) ->P x ->P y) ->
(forall u z r,mapped u ->P u ->evaluate(calldata_push_end,u)=(r,z) ->finish_or_error r ->P z) ->
preserves_phrase Qz15.entry_call start P calldata_after_fee.
Proof.
intros D start Same Scratch Tail.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
apply preserves_decl;[exact Same|].
apply preserves_bound_call;[exact Same| |].
- intros x body ls rt r z At Px Enter Run Flow;destruct Enter as(vs & _ & Look & _);pose proof(path_mapped _ _ _ _ M At)as Mx.
rewrite(proj1 Mx)in Look;apply(Same x z);[exact(arithmetic_reader_sound 5 (strlit "sat_word") eq_refl vs body ls rt Look (set_locals ls(dec_clock x)) z r (proj1 Mx) Run)|exact Px].
- change(preserves_phrase Qz15.entry_call start P calldata_suffix).
intros x r y At Px Run Flow;destruct r as[o|];[|exfalso;exact(calldata_suffix_exits _ _ Run)].
destruct(calldata_to_push input ctxt s0 k x y (Some o) D At Run Flow)as(u & z & Mu & Gu & Wu & Push & End).
exact(Same z y End(Tail u z _ Mu(Scratch x u Gu Wu Px)Push Flow)).
Qed.

Import Qz13e0 Qz13e1 Qz13e7 Qz13e6 Qz1418 Qz785 Qzf47 Qzeeb Qze14 Qz1bfe.
Lemma banked_stack_invocation {F} root(start origin:state 64 F) ev rec site f args:
mapped start ->frame_record ev ->w2n rec+104<=w2n ev ->stack_effect f=true ->calls_here site f args ->
preserves_invocation root start(fun x=>bank_words origin x ev rec)site f args.
Proof.
intros M Fr Gap Eff Here x body ls rt r y Visit (Placed & Seen) Entry Body Good;split.
- exact(executing_stack_writer root start ev rec M Fr site f args Eff Here x body ls rt r y Visit Placed Entry Body Good).
- intros a W;exact(proj2(stack_writer_cell root start ev rec a (memory origin a) M Fr Gap (proj1 W) site f args Eff Here x body ls rt r y Visit (conj Placed(Seen a W)) Entry Body Good)).
Qed.
Lemma calldata_bank_body input ctxt s0 k origin ev rec:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
frame_record ev ->w2n rec+104<=w2n ev ->
preserves_phrase Qz15.entry_call start(fun x=>bank_words origin x ev rec)(function_body guestFn_op_calldataload).
Proof.
intros D start Fr Gap;set(P:=fun x=>bank_words origin x ev rec).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
assert(Ord:forall p,checked_effects(effect_function stack_effect 2)p=true ->preserves_phrase Qz15.entry_call start P p).
{ intros p Ch. apply(bank_regions _ start origin ev rec (fun _=>false) 2 M Fr Gap ltac:(intros q H;discriminate H)).
apply checked_leaf_node;exact Ch. }
apply preserves_bound_call;[exact(fun s t=>bank_words_data origin s t ev rec)| |].
- apply(banked_stack_invocation _ start origin ev rec _ (strlit "stack_pop") [] M Fr Gap eq_refl);split;reflexivity.
- apply preserves_seq.
+ apply Ord;vm_compute;reflexivity.
+ refine(calldata_after_rule input ctxt s0 k P D (fun x y=>bank_words_data origin x y ev rec) (fun x y=>scratch_frame_bank origin x y ev rec Fr Gap) _).
intros u z r Mu Seen Push Good;apply(bank_regions _ u origin ev rec(fun _=>false)2 Mu Fr Gap ltac:(intros q H;discriminate H) calldata_push_end ltac:(apply checked_leaf_node;vm_compute;reflexivity) u r z(reached_root _ _) Seen Push).
* destruct r;exact Good ||contradiction.
Qed.

Lemma calldata_gas_body input ctxt s0 k s t ev rec rv:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz15.entry_call start(function_body guestFn_op_calldataload)s ->mapped s ->frame_record ev ->startup_stack s ev rec ->
evaluate(function_body guestFn_op_calldataload,s)=(Some(panSem.Return rv),t) ->spendable t ev+3=spendable s ev.
Proof.
intros D start At M Fr St E;set(fee:=charge_first(strlit "charge_gas")(n2w 3)calldata_after_fee).
change(evaluate(DecCall(strlit "start")(Comb[One;One;One;One])(strlit "stack_pop")[]fee,s)=(Some(panSem.Return rv),t))in E.
destruct(pop_bind_gas_reached _ start _ _ fee s t ev rec rv At M Fr St E)as(x & z & Mx & Sx & Bs & Bt & Site & Body).
rewrite <-Bs,<-Bt;refine(charged_reached_debit _ start (n2w 3) calldata_after_fee x z ev rec rv _ Site Mx Fr Sx Body).
intros y u v Reach My Fm Sy End;set(P:=@swap_gas_state HostMemory.HostMemory ev rec(spendable y ev)).
assert(Scratch:forall x1 x2,globals x2=globals x1 ->(forall a,scratchStart<=w2n a ->memory x2 a=memory x1 a) ->P x1 ->P x2).
{ intros x1 x2 G Keeps ((V & Cur & Empty & Stack) & Bal);split;[|rewrite(scratch_frame_spendable x1 x2 ev Fr Keeps);exact Bal].
unfold startup_stack,active_child,empty_word in *;rewrite G;split;[exact V|split;[exact Cur|split;[exact Empty|]]].
destruct Stack as(base & h & cap & fp & top & Facts);exists base,h,cap,fp,top;rewrite !(scratch_frame_slots x1 x2 ev Fr Keeps) by lia;now rewrite G. }
refine(proj2(calldata_after_rule input ctxt s0 k P D (fun x z=>swap_gas_data x z _ _ _) Scratch _ y _ u Reach (conj Sy eq_refl) End I)).
intros w last r Mw (Sw & Bal) Push Good;assert(Flow:launch_flow r)by(destruct r;exact Good ||contradiction).
destruct(neutral_stack_phrase calldata_push_end w last ev rec 2 r ltac:(vm_compute;reflexivity) Mw Fr Sw Push Flow)as(A & B);split;[exact A|congruence].
Qed.
End Qz1bff.
