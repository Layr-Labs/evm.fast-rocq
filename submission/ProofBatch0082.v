From Candidate Require Import ProofBatch0072 ProofBatch0081 ProofBatch0036 ProofBatch0066 ProofBatch0026 ProofBatch0023 ProofBatch0007 ProofBatch0000 ProofBatch0003 ProofBatch0024 ProofBatch0012 ProofBatch0013 ProofBatch0063 ProofBatch0028 ProofBatch0034 ProofBatch0058 ProofBatch0002 ProofBatch0045 ProofBatch0056 ProofBatch0059 ProofBatch0021 ProofBatch0022 ProofBatch0049 ProofBatch0011 ProofBatch0037 ProofBatch0038 ProofBatch0004 ProofBatch0046 ProofBatch0054 ProofBatch0006 ProofBatch0018 ProofBatch0014 ProofBatch0053 ProofBatch0055 ProofBatch0035 ProofBatch0008 ProofBatch0057 ProofBatch0010 ProofBatch0005 ProofBatch0031 ProofBatch0044 ProofBatch0001 ProofBatch0080 ProofBatch0073 ProofBatch0043 ProofBatch0009 ProofBatch0077 ProofBatch0064 ProofBatch0042 ProofBatch0032 ProofBatch0040 ProofBatch0033 ProofBatch0039 ProofBatch0062 ProofBatch0075 ProofBatch0051 ProofBatch0069 ProofBatch0078 ProofBatch0079 ProofBatch0067 ProofBatch0074 ProofBatch0025 ProofBatch0017 ProofBatch0019 ProofBatch0020 ProofBatch0027 ProofBatch0041 ProofBatch0029 ProofBatch0030 ProofBatch0050 ProofBatch0052 ProofBatch0060 ProofBatch0047 ProofBatch0061 ProofBatch0071 ProofBatch0076 ProofBatch0070.
From Galette Require Base Classical.
From Galette.HOL.src.n_bit Require words alignment.
From Galette.HOL.src.finite_maps Require finite_map alist.
From Galette.HOL.src.list.src Require list.
From Galette.HOL.src.string Require string.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.cakeml.pancake Require panLang.
From Galette.cakeml.pancake.semantics Require panSem panProps.
From InitE.Guest Require Ast GasLimit HostMemory.
From InitE.InitE Require SourceSemantics Parameters SourceAllocation Challenge NatE SubmissionModel Observations.
From Galette.HOL.src.list.src.list Require extra.
From Galette.HOL.src.n_bit.words Require lemmas.
From Stdlib Require ZArith.
From Galette.cakeml.compiler.encoders.asm Require asm.
From Galette.cakeml.semantics.ffi Require ffi.
From InitE.Baseline Require Submission.
From Galette.cakeml.compiler.backend.proofs Require stack_removeProof.
From Galette.cakeml.compiler.backend Require backend_common.

Module Qz1b80.
Import Qz16ba.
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
Import Qz1b6e Qz4b3 Qz13a5 Qz13ab Qz16ae Qz1b6f Qz1b70 Qz1b71 Qz1b72 Qz1b74 Qz1b79 Qz1b7f Qz16c4 Qz16b3 Qz1698 Qz352 Qz2f5 Qze5 Qz1d Qz7e Qz31f Qz19d Qz5 Qz3 Qz1a3 Qz1242 Qz1247 Qz39b Qz45b Qzfcc SiteEm.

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
reached Qz1d.entry_call (set_clock k initial)site caller ->
calls_here site(strlit "run_precompile")args ->
Qz7e.entry_call caller(strlit "run_precompile")args precompile_dispatch ls rt ->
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
assert(Dispatch:reached Qz1d.entry_call(set_clock k initial)precompile_dispatch en).
{ exact(reached_child _ _ _ _ _ _ Visit(call_child site caller _ args _ ls rt Here Entry)). }
pose proof(allowed_callee _ _ (proj1 active_writer_table) _ _ _ _ _ _ Code Entry dispatch_keeps_ev)
as Preserve.
pose proof(dispatch_keeps_assertion en t r (word_points_to a(memory caller a)) Code)as Frame.
refine(Frame _ Run Flow _);[|reflexivity].
intros p s f actual bd als art _ At Called Name Enter addr Eq.
change(addr=a)in Eq;subst addr.
assert(Actual:reached Qz1d.entry_call(set_clock k initial)p s).
{ exact(reached_trans _ _ _ _ _ _ Dispatch At). }
assert(Current:FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev)).
{ rewrite(proj2(reached_keeps_key _ _ (proj1 active_writer_table) precompile_dispatch en
p s Code Preserve At));exact Active. }
pose proof(path_code precompile_dispatch en Code p s At)as Cs.
pose proof(Qz1247.entry_body s f actual bd als art Cs Enter)as ->.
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
assert(InverseSite:reached Qz1d.entry_call (set_clock k initial)q u).
{ eapply reached_trans;[|exact Route].
exact(reached_child _ _ _ _ _ _ Actual(call_child p s f actual _ als art Called Enter)). }
exact(initialized_inverse_invocation_frame input ctxt initial k q u inverse_args inv ils irt a Decls
InverseSite CallInverse Above Cu InverseEntry Target).
- subst f;exact(initialized_modexp_batch7_frame_observed input ctxt initial k p s actual als art ev a
Decls Actual Called Enter Current Record Above Outside Modexp).
Qed.

Theorem initialized_dispatch_keeps_cell input ctxt initial k site caller args ls rt ev a r t:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
reached Qz1d.entry_call (set_clock k initial)site caller ->
calls_here site(strlit "run_precompile")args ->
Qz7e.entry_call caller(strlit "run_precompile")args precompile_dispatch ls rt ->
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
End Qz1b80.

Module Qz1b81.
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
Import Qz46 Qz1240 Qz93e Qz16b4 Qz1698 Qz352 Qz2f5 Qze5 Qzee1 Qz942 Qz7e Qz19d Qz5 Qz3 Qz1242 Qz13ac Qz100d Qz2b7 Qz943 Qzee4 Qz16b3 Qz2b8 Qz31f.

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
Qz7e.entry_call s f args body ls rt ->ev_stores_avoid_handles_log(params f)body=true.
Proof.
intros Code Reach(vs & Args & Lookup & Tick).
unfold lookup_code in Lookup;rewrite Code in Lookup.
destruct(FLOOKUP guest_table f)as[[ps[p result_shape]]|]eqn:D;[|discriminate Lookup].
destruct(_&&_)%bool in Lookup;[injection Lookup as <- _ _|discriminate Lookup].
pose proof(proj1(forallb_forall _ _)precompile_handle_table_log _
(Qz943.guest_table_in _ _ D))as Checked.
cbn[fst snd]in Checked;rewrite Reach in Checked.
unfold params;rewrite D;exact Checked.
Qed.

Import Qz16b5 Qzfbd.
Theorem precompile_handle_store_log {F}
(caller u:state 64 F) f args body ls rt e value offset dst v ev off:
code caller=guest_table ->portable_precompile f=true ->
Qz7e.entry_call caller f args body ls rt ->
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
End Qz1b81.

Module Qz1b82.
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
Import Qz16b2 Qz16b4 Qz1698 Qz352 Qz2f5 Qze5 Qzee1 Qz942 Qz7e Qz19d Qz5 Qz3 Qz1242 Qz13ac Qz100d Qz2b7 Qz943 Qzee4 Qz16b3 Qz2b8 Qz31f.

Open Scope N_scope.

Import Qz16b6 Qz16b5 Qz46.
(* An observed word may be an access handle or an operand-stack field, or it
   may lie outside the active frame as in the original precompile summaries. *)
Import Qz16ba Qz1b81.

(* The observed cells widened by the frame's log and deletion handles and message pointer. *)
Definition precompile_observed_cell_lh (ev a:word 64) :=
precompile_observed_cell ev a \/(exists off, (off=88 \/ off=136 \/ off=112) /\ a=(ev+n2w off)%w).

Theorem precompile_observed_store_lh {F}
(caller u:state 64 F) f args body ls rt e value offset dst v ev a:
code caller=guest_table ->portable_precompile f=true ->
Qz7e.entry_call caller f args body ls rt ->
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
Qz7e.entry_call caller f args body ls rt ->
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
Qz7e.entry_call s g actual pc ls0 sh0 ->invocation_cell_post a s pc ls0) ->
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

Import Qz16b3 Qz16b7 Qz124f Qz16b8 Qz1250 Qz945 Qz944 Qz2cb Qze5 Qz2b8 Qz2b7 Qzfcc SiteEm Qz7e Qz5 Qz3.

Import Qz16b9.
Local Example buffer_read_quiet:evm_quiet_fn(strlit "buffer_read")=true.
Proof. vm_compute;reflexivity. Qed.

Local Example scratch_narrow:scratchStart+32<dimword 64.
Proof. vm_compute;reflexivity. Qed.

Theorem standard_helper_observed_cell_lh {F}(s:state 64 F) f args body ls rt ev a rs:
code s=guest_table ->standard_precompile_helper f=true ->
Qz7e.entry_call s f args body ls rt ->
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
End Qz1b82.

Module Qz1b83.
Import Qz16ba.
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
Import Qz13a5 Qz16ae Qz1b6f Qz124f Qz1242 Qz16a2 Qz16c3 Qz1698 Qz1244 Qz16b5 Qz16b9 Qz16bb Qz16b3 Qze5 Qz1d Qz7e Qz31f Qz19d Qz5 Qz3 Qz17.

Open Scope N_scope.
Local Opaque evaluate.

Import Qz1b72 Qz1b82.
Local Example batch1_call_check_lh:
forallb(fun r=>checked_activation_calls isW1
(Qz13a5.bodyof r)(rootS r)standard_precompile_helper)closed=true.
Proof. vm_compute;reflexivity. Qed.

Local Example batch4_call_check_lh:
checked_activation_calls isW3
(Qz13a5.bodyof b2R)b2S standard_precompile_helper=true.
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
reached Qz1d.entry_call (set_clock k initial)site caller ->
In r closed ->calls_here site r args ->
Qz7e.entry_call caller r args(Qz13a5.bodyof r)ls rt ->
FLOOKUP(globals caller)(strlit "ev")=Some(ValWord ev) ->
frame_record ev ->scratchStart<=w2n a ->
precompile_observed_cell_lh ev a ->
invocation_cell_post a caller(Qz13a5.bodyof r)ls.
Proof.
intros Decls Visit Batch Here Entry Active Record Above Outside.
pose proof(batch1_portable_lh r Batch)as Name.
set(en:=set_locals ls(dec_clock caller)).
destruct(initialized_precompile_entry_layout input ctxt initial k site caller r args
(Qz13a5.bodyof r)ls rt Decls Visit Name Here Entry)
as(Map & _ & _ & _ & Heap).
assert(Code:code caller=guest_table)by exact(proj1 Map).
refine(portable_precompile_observed_cell_lh isW1 caller r args _ ls rt ev a Code Name Entry Active
Record Above Outside _ _ _).
- exact(act_store isW1 wreq1 spT _ [] scratchStart (Qz13a5.bodyof r)en [] []
(proj1 Map)scratch_word_lh(N.le_refl _)Heap(closed_chk r Batch)
(okG0 r scratchStart en)(okH0 _ _)(sok0 _)(closed_fall r Batch)).
- exact(closed_byte r scratchStart en Batch (proj1 Map)scratch_word_lh(N.le_refl _)Heap).
- intros b be p s f actual bd als art At Called Summary Enter.
pose proof(act_reached isW1 _ _ _ _ _ _ At)as AtSite.
pose proof(path_code _ _ (proj1 Map) _ _ AtSite)as Cs.
pose proof(activation_calls_sound isW1 (Qz13a5.bodyof r)en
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
reached Qz1d.entry_call (set_clock k initial)site caller ->
calls_here site b2R args ->
Qz7e.entry_call caller b2R args(Qz13a5.bodyof b2R)ls rt ->
FLOOKUP(globals caller)(strlit "ev")=Some(ValWord ev) ->
frame_record ev ->scratchStart<=w2n a ->
precompile_observed_cell_lh ev a ->
invocation_cell_post a caller(Qz13a5.bodyof b2R)ls.
Proof.
intros Decls Visit Here Entry Active Record Above Outside.
assert(Name:portable_precompile b2R=true)by(vm_compute;reflexivity).
set(en:=set_locals ls(dec_clock caller)).
destruct(initialized_precompile_entry_layout input ctxt initial k site caller b2R args
(Qz13a5.bodyof b2R)ls rt Decls Visit Name Here Entry)
as(Map & Room & _ & _ & Heap).
assert(Code:code caller=guest_table)by exact(proj1 Map).
refine(portable_precompile_observed_cell_lh isW3 caller b2R args _ ls rt ev a Code Name Entry
Active Record Above Outside _ _ _).
- exact(actI_store isW3 wreq3 b2sp inB statT b2isp scratchStart(Qz13a5.bodyof b2R)en
[] [] (proj1 Map)scratch_word_lh(N.le_refl _)Heap(proj1 b2_ok)
(b4_HG scratchStart en (proj1 Map)Room)(okH4 _ _)(sok4 _)b4_fall).
- exact(closed4_byte scratchStart en (proj1 Map)scratch_word_lh(N.le_refl _)Heap Room).
- intros b be p s f actual bd als art At Called Summary Enter.
pose proof(act_reached isW3 _ _ _ _ _ _ At)as AtSite.
pose proof(path_code _ _ (proj1 Map) _ _ AtSite)as Cs.
pose proof(activation_calls_sound isW3 (Qz13a5.bodyof b2R)en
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
End Qz1b83.

Module Qz1b84.
Import Qz16ba.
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
Import Qz13ab Qz13a5 Qz124f Qz1242 Qz16c3 Qz1698 Qz1244 Qz16b5 Qz16b9 Qz16bb Qz16b3 Qze5 Qz1b73 Qz13ac Qz1247 Qz2f4 Qz1a3 Qz944 Qz945 Qz1d Qz7e Qz31f Qz19d Qz5 Qz3 Qz17 Qz39b Qzee1 Qz2b7 Qzfcc SiteEm.

Open Scope N_scope.
Local Opaque evaluate.

Import Qz1b74 Qz1b82 Qz1b83.
Local Definition division_callers_lh f:=memb f(strlit "divmnu"::dvC).
Local Definition byte_store_lh (p:prog 64):bool:=match p with StoreByte _ _=>true|_=>false end.
Local Example division_without_bytes_lh:
forallb(excluded_entry byte_store_lh division_callers_lh)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.

Local Definition signature_helper_lh f:=standard_precompile_helper f ||
bool_decide(f=strlit "divmnu") || bool_decide(f=strlit "keccak256").
Local Example signature_helpers_checked_lh:
forallb(fun r=>checked_activation_calls isW1 (Qz13a5.bodyof r)(rootS r)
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
reached Qz1d.entry_call (set_clock k initial)site caller ->
In r closed2 ->calls_here site r args ->
Qz7e.entry_call caller r args(Qz13a5.bodyof r)ls rt ->
FLOOKUP(globals caller)(strlit "ev")=Some(ValWord ev) ->
frame_record ev ->scratchStart<=w2n a ->
precompile_observed_cell_lh ev a ->
invocation_cell_post a caller(Qz13a5.bodyof r)ls.
Proof.
intros Decls Visit Batch Here Entry Active Record Above Outside.
pose proof(batch2_portable_lh r Batch)as Name.
set(en:=set_locals ls(dec_clock caller)).
destruct(initialized_precompile_entry_layout input ctxt initial k site caller r args
(Qz13a5.bodyof r)ls rt Decls Visit Name Here Entry)
as(Map & Room & _ & _ & Heap).
assert(Code:code caller=guest_table)by exact(proj1 Map).
refine(portable_precompile_observed_cell_lh isW1 caller r args _ ls rt ev a Code Name Entry Active
Record Above Outside _ _ _).
- exact(act_store isW1 wreq1 spT _ statT scratchStart (Qz13a5.bodyof r)en [] []
(proj1 Map)scratch_word_lh(N.le_refl _)Heap(c2_chk r Batch)
(c2_HG r scratchStart en Batch (proj1 Map)Room)(okH2 _ _)(sok2 _)(c2_fall r Batch)).
- exact(closed2_byte r scratchStart en Batch (proj1 Map)scratch_word_lh(N.le_refl _)Heap Room).
- intros b be p s f actual bd als art At Called Summary Enter.
pose proof(act_reached isW1 _ _ _ _ _ _ At)as AtSite.
pose proof(path_code _ _ (proj1 Map) _ _ AtSite)as Cs.
pose proof(activation_calls_sound isW1 (Qz13a5.bodyof r)en (rootS r)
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
-- assert(Descendant:reached(Qz13a5.bodyof r)en(Store de dv)u).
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
End Qz1b84.

Module Qz1b85.
Import Qz16ba.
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
Import Qz16ae Qz13a5 Qz124f Qz1242 Qz16c3 Qz1698 Qz1244 ShaEffect RmdEffect Qzb2d Qzb30 Qz16be Qz944 Qz945 Qz16b5 Qz16b4 Qz16b9 Qz16bb Qz16b3 Qze5 Qzee1 Qz1d Qz7e Qz31f Qz19d Qz5 Qz3 Qz17 Qz4b Qz162 Qzfcc SiteEm.

Open Scope N_scope.
Local Opaque evaluate.

Import Qz1b71 Qz1b82 Qz1b83 Qz1b84.
Local Definition omitted3_lh := map strlit["divmnu";"keccak256"].
Local Example known_helpers_checked_lh:
forallb(fun f=>standard_precompile_helper f || memb f omitted3_lh)g1W=true.
Proof. vm_compute;reflexivity. Qed.

Local Example batch3_omits_lh:
forallb(fun r=>forallb(fun f=>checked_activation_arguments isW3
(Qz13a5.bodyof r)(rootS3 r) f (fun _=>false))omitted3_lh)closed3=true.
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
reached Qz1d.entry_call (set_clock k initial)site caller ->
In r closed3 ->calls_here site r args ->
Qz7e.entry_call caller r args(Qz13a5.bodyof r)ls rt ->
FLOOKUP(globals caller)(strlit "ev")=Some(ValWord ev) ->
frame_record ev ->scratchStart<=w2n a ->
precompile_observed_cell_lh ev a ->
invocation_cell_post a caller(Qz13a5.bodyof r)ls.
Proof.
intros Decls Visit Batch Here Entry Active Record Above Outside.
pose proof(batch3_portable_lh r Batch)as Name.
set(en:=set_locals ls(dec_clock caller)).
destruct(initialized_precompile_entry_layout input ctxt initial k site caller r args
(Qz13a5.bodyof r)ls rt Decls Visit Name Here Entry)
as(Map & Room & Sha & Rmd & Heap).
assert(Code:code caller=guest_table)by exact(proj1 Map).
refine(portable_precompile_observed_cell_lh isW3 caller r args _ ls rt ev a Code Name Entry Active
Record Above Outside _ _ _).
- intros b be de dv s dst v At Raw Address Value.
exact(act_store isW3 wreq3 spT3 _ statT scratchStart (Qz13a5.bodyof r)en [] []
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
exact(Bool.diff_false_true(activation_arguments_sound isW3 (Qz13a5.bodyof r)en
(rootS3 r) f (fun _=>false)b be p s actual (proj1 Map)
(proj1(forallb_forall _ _)Check f Omitted)At Called)).
Qed.
End Qz1b85.

Module Qz1b86.
Import Qz16ba.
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
Import Qz1b70 Qz13a5 Qz16ae Qz124f Qz1242 Qz16a3 Qz1b78 Qz1698 Qz16b5 Qz16b4 Qz16b9 Qz16bb Qz1250 Qz16b3 Qze5 Qz1d Qz7e Qz31f Qz19d Qz5 Qz3 Qz1a3 Qz17 Qzfcc SiteEm.

Open Scope N_scope.
Local Opaque evaluate.

Import Qz1b79 Qz1b82 Qz1b83 Qz1b84 Qz1b85.
Local Definition pairing_helper_lh f:=standard_precompile_helper f ||
bool_decide(f=strlit "bn254_init") || bool_decide(f=strlit "fq12_inv").
Local Example pairing_helpers_checked_lh:
forallb(fun r=>checked_activation_calls isWB
(Qz13a5.bodyof r)nSB pairing_helper_lh)closed5=true.
Proof. vm_compute;reflexivity. Qed.

Local Lemma batch5_portable_lh r:In r closed5 ->portable_precompile r=true.
Proof. cbn[closed5 map In];intros[<-|[<-|[<-|[]]]];vm_compute;reflexivity. Qed.
Local Example scratch_word_lh:scratchStart<dimword 64.
Proof. vm_compute;reflexivity. Qed.
Local Strategy opaque [nSB].
Local Opaque guest_table.

Local Lemma entered_equivalent_operands_lh {F}(s:state 64 F) f args body ls rt rewrite_arg:
Qz7e.entry_call s f args body ls rt ->
(forall e v,eval s e=Some v ->eval s(rewrite_arg e)=Some v) ->
Qz7e.entry_call s f(map rewrite_arg args)body ls rt.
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
code s=guest_table -> Qz7e.entry_call s(strlit "fq12_inv")args body ls rt ->
(exists dst src addr,args=[dst;src] /\eval s dst=Some(ValWord addr) /\
w2n addr+384<=scratchStart) ->
invocation_cell_post a s body ls.

Theorem initialized_batch5_whole_frame_observed_lh input ctxt initial k site caller r args ls rt ev a:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
reached Qz1d.entry_call (set_clock k initial)site caller ->
In r closed5 ->calls_here site r args ->
Qz7e.entry_call caller r args(Qz13a5.bodyof r)ls rt ->
FLOOKUP(globals caller)(strlit "ev")=Some(ValWord ev) ->
frame_record ev ->scratchStart<=w2n a ->
precompile_observed_cell_lh ev a ->
let en:=set_locals ls(dec_clock caller)in
(forall p s actual body als art,reached(Qz13a5.bodyof r)en p s ->
calls_here p(strlit "fq12_inv")actual ->inverse_summary_lh s actual body als art a) ->
invocation_cell_post a caller(Qz13a5.bodyof r)ls.
Proof.
intros Decls Visit Batch Here Entry Active Record Above Outside en Inverse.
pose proof(batch5_portable_lh r Batch)as Name.
assert(Mark:portable_precompile_call site=true).
{ destruct site;cbn[calls_here]in Here;try contradiction;destruct Here as[-> _];exact Name. }
destruct(initialized_batch5_layout input ctxt initial k site caller r args ls rt
Decls Visit Batch Here Entry)as(Map & Heap & Statics).
assert(Code:code caller=guest_table)by exact(proj1 Map).
assert(Room:forall p s,reached(Qz13a5.bodyof r)en p s ->okG scratchStart statB s)
by(intros p s At;exact(proj2(Statics p s At))).
refine(portable_precompile_observed_cell_lh isWB caller r args _ ls rt ev a Code Name Entry Active
Record Above Outside _ _ _).
- exact(actA_store isWB wreqB nalts (fun g=>memb g nSB) statB scratchStart
(Qz13a5.bodyof r)en [] [] (proj1 Map)scratch_word_lh(N.le_refl _)Heap
(b5_root r Batch)Room(okH5 _ _)(sok5 _)(b5_fall)).
- exact(closed5_byte r scratchStart en Batch (proj1 Map)scratch_word_lh(N.le_refl _)Heap Room).
- intros b be p s f actual bd als art At Called Summary Enter.
pose proof(act_reached isWB _ _ _ _ _ _ At)as AtSite.
pose proof(path_code _ _ (proj1 Map) _ _ AtSite)as Cs.
pose proof(activation_calls_sound isWB (Qz13a5.bodyof r)en nSB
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
End Qz1b86.

Module Qz1b87.
Import Qz16ba.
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
Import Qz16b1 Qz16af Qz13a5 Qz16ae Qz1242 Qz16a7 LinRel Qz16b5 Qz16b4 Qz16b9 Qz16bb Qz1250 Qz16b3 Qze5 Qz16b7 Qz945 Qz944 Qz50b Qz16c3 Qz5e5 Qz976 Qz7e Qz31f Qz19d Qz5 Qz3 Qz1d Qz17 Qzfcc SiteEm Qz1698 Qz1 Qz1244.

Open Scope N_scope.
Local Opaque evaluate.

Import Qz16c4 Qz1b82 Qz1b83 Qz1b84 Qz1b85 Qz1b86.
Local Definition modular_helpers_lh f:=heap_helper f ||
memb f(map strlit["charge_gas";"buffer_read";"memcpy";"memzero";"bn_divmnu"]).
Local Example modular_helpers_checked_lh:
checked_activation_calls isWR (Qz13a5.bodyof mR)rS modular_helpers_lh=true.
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
code s=guest_table ->Qz7e.entry_call s f args body ls rt ->
(exists program,FLOOKUP guest_table f=Some(params,(program,rt0))) ->
length args=length params.
Proof.
intros Code(vs & Args & Lookup & Tick) Decl.
rewrite(mapped_argument_length_lh _ _ _ Args).
exact(entered_values_length_lh s f params vs body ls rt rt0 Code Lookup Decl).
Qed.

Local Lemma modular_copy_frame_lh {F}(s:state 64 F)args vs body ls rt a:
code s=guest_table ->Qz7e.entry_call s(strlit "memcpy")args body ls rt ->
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
code s=guest_table ->Qz7e.entry_call s(strlit "memzero")args body ls rt ->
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
code s=guest_table ->Qz7e.entry_call s(strlit "buffer_read")args body ls rt ->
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
Qz7e.entry_call s(strlit "bn_divmnu")args body ls rt ->
extra.OPT_MMAP(eval s)args=Some vs ->
modexp_division_room_lh vs scratchStart ->
invocation_cell_post a s body ls.

Theorem initialized_modexp_batch7_frame_observed_lh input ctxt initial k site caller args ls rt ev a:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
reached Qz1d.entry_call (set_clock k initial)site caller ->
calls_here site mR args ->
Qz7e.entry_call caller mR args(Qz13a5.bodyof mR)ls rt ->
FLOOKUP(globals caller)(strlit "ev")=Some(ValWord ev) ->
frame_record ev ->scratchStart<=w2n a ->
precompile_observed_cell_lh ev a ->
@modular_division_memory_frame_lh HostMemory.HostMemory a ->
invocation_cell_post a caller(Qz13a5.bodyof mR)ls.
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
(Qz13a5.bodyof mR)en [] [] ([],[]) Code Hd(N.le_refl _)Alloc(proj1 b7_ok)
(b7_HG scratchStart en Code Statics)(okH7 _ _)(okR_nil _ _)(sok7 _)(b7_fall)
retsR_sound rrelR_sound).
- exact(closed7_byte scratchStart en Code Hd(N.le_refl _)Alloc Statics).
- intros b be p s f actual bd als art At Called Summary Enter.
pose proof(act_reached isWR _ _ _ _ _ _ At)as AtSite.
pose proof(path_code _ en Code _ _ AtSite)as Cs.
pose proof(activation_calls_sound isWR (Qz13a5.bodyof mR)en rS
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
End Qz1b87.

Module Qz1b88.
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
Import Qzd6b Qzd77 Qzde9 Qz17 ProtectedGlobal Qz162 Qz1a3.
Import Qze5f Qz2d9.
Import Qzed3 Qz4f4 Qz4eb Qzdb Qz46.
Import Qzed4 Qzed6 Qzdff Qz461 Qz31f Qzdf8 Qzdfe Qz2ff Qz19d.
Import Qzed7 Qz2df Qz2b2 Qz1bf Qzed2 Qz10 Qzc Qz45f.
Import Qzede Qzedb.
Import Qzfc4 Qz4f8 Qz4fa Qzedf Qzdef Qz2bf Qz2a5 Qzedd Qzed8 Qzf21 Qz4ac Qzfd0 RunInvCont Qzfc9 Qzfac Qzf95 Qzf9e.
Import SiteEm Qzfd1 Qzfce Qz441 Qz440 Qz444 Qzee9 Qz2f4 Qz942 Qzfd3 PlacedSites Qzef5 HandlerFam3 Qzef4 Qzfd4 Qzfc5 CoreSites2 Qzfa0 Qzfc0 Qzee1 Qzee5 Qzee4 Qz1be Qzfc6 Qzfc7 Qz944 Qz45b Qz4b Qz5f Qz63 Qz2f9 Qz4bf Qz100d Qzfb2 Qzfb1 Qz11f Qzfa8 Qz7f Qz1a6 Qz1a8 Qz106 Qz464 Qzfba Qzfbb Qzfb8 Qzfb9 Qz1a2 Qz51 Qzf9c Qze4 Qze2 Qzf9b Qzfa6 Qz152 Qz2e4 Qz941 Qz64 Qz100e Qz1016 Qz1017 Qz1018 Qz101a Qz3fe Qz3fc Qz3fa Qz7 Qz39b Qzfbc Qz1015 Qz1a4 Qza4 Qz100b Qz100c Qzfd2 Qzfcc CoreSites3 Qz49 Qz2a0 Qz100a Qz2b8 Qz101c Qz2b7 Qz8d9 Qz123d Qz123e Qz123f Qz93e Qz943 Qz1240 Qz1241 Qz1242 Qz101b Qz2f5 Qz1243.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import Qz1242 Qz1245 Qz16a2 Qz16a3 Qz16a4 LinDom LinRel Qz16a7 Qz2ff Qz3c Qz385 Qz1b Qz100c Qz101c Qz3e Qzd0 Qz13 Qzfcd.
Import Qz16a8 Qz1247 Qz16a9 Qz16aa Qz7e.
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
code s=guest_table ->H<=w2n a ->Qz7e.entry_call s(strlit "bn_divmnu")args body ls rt ->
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
End Qz1b88.

Module Qz1b89.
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
Import Qz16c4 Qz1b88 Qz16b1 Qz16af Qz13a5 Qz16ae Qz1242 Qz16a7 LinRel Qz16b5 Qz16b4 Qz16b9 Qz16bb Qz1250 Qz16b3 Qze5 Qz16b7 Qz945 Qz944 Qz50b Qz16c3 Qz5e5 Qz976 Qz7e Qz31f Qz19d Qz5 Qz3 Qz1d Qz17 Qzfcc SiteEm Qz1698 Qz1 Qz1244.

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
End Qz1b89.

Module Qz1b8a.
Import Qz16ba.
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
Import Qz1b6e Qz4b3 Qz13a5 Qz13ab Qz16ae Qz1b6f Qz1b70 Qz1b71 Qz1b72 Qz1b74 Qz1b79 Qz1b7f Qz16c4 Qz16b3 Qz1698 Qz352 Qz2f5 Qze5 Qz1d Qz7e Qz31f Qz19d Qz5 Qz3 Qz1a3 Qz1242 Qz1247 Qz39b Qz45b Qzfcc SiteEm.

Open Scope N_scope.
Local Opaque evaluate.

Import Qz1b80 Qz1b82 Qz1b83 Qz1b84 Qz1b85 Qz1b86 Qz1b87.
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
reached Qz1d.entry_call (set_clock k initial)site caller ->
calls_here site(strlit "run_precompile")args ->
Qz7e.entry_call caller(strlit "run_precompile")args precompile_dispatch ls rt ->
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
assert(Dispatch:reached Qz1d.entry_call(set_clock k initial)precompile_dispatch en).
{ exact(reached_child _ _ _ _ _ _ Visit(call_child site caller _ args _ ls rt Here Entry)). }
pose proof(allowed_callee _ _ (proj1 active_writer_table) _ _ _ _ _ _ Code Entry dispatch_keeps_ev_lh)
as Preserve.
pose proof(dispatch_keeps_assertion en t r (word_points_to a(memory caller a)) Code)as Frame.
refine(Frame _ Run Flow _);[|reflexivity].
intros p s f actual bd als art _ At Called Name Enter addr Eq.
change(addr=a)in Eq;subst addr.
assert(Actual:reached Qz1d.entry_call(set_clock k initial)p s).
{ exact(reached_trans _ _ _ _ _ _ Dispatch At). }
assert(Current:FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev)).
{ rewrite(proj2(reached_keeps_key _ _ (proj1 active_writer_table) precompile_dispatch en
p s Code Preserve At));exact Active. }
pose proof(path_code precompile_dispatch en Code p s At)as Cs.
pose proof(Qz1247.entry_body s f actual bd als art Cs Enter)as ->.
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
assert(InverseSite:reached Qz1d.entry_call (set_clock k initial)q u).
{ eapply reached_trans;[|exact Route].
exact(reached_child _ _ _ _ _ _ Actual(call_child p s f actual _ als art Called Enter)). }
exact(initialized_inverse_invocation_frame input ctxt initial k q u inverse_args inv ils irt a Decls
InverseSite CallInverse Above Cu InverseEntry Target).
- subst f;exact(initialized_modexp_batch7_frame_observed_lh input ctxt initial k p s actual als art ev a
Decls Actual Called Enter Current Record Above Outside Modexp).
Qed.




Import Qz1b89 Qz46.
(* run_precompile keeps the frame's log and deletion handles ev+88 and ev+136. *)
Theorem initialized_dispatch_keeps_handles input ctxt initial k site caller args ls rt ev off r t:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
reached Qz1d.entry_call (set_clock k initial)site caller ->
calls_here site(strlit "run_precompile")args ->
Qz7e.entry_call caller(strlit "run_precompile")args precompile_dispatch ls rt ->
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
End Qz1b8a.

Module Qz1b8b.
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
Import Qz46 Qz1240 Qz93e Qz16b4 Qz1698 Qz352 Qz2f5 Qze5 Qzee1 Qz942 Qz7e Qz19d Qz5 Qz3 Qz1242 Qz13ac Qz100d Qz2b7 Qz943 Qzee4 Qz16b3 Qz2b8 Qz31f.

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
Qz7e.entry_call s f args body ls rt ->ev_stores_avoid_buffers(params f)body=true.
Proof.
intros Code Reach(vs & Args & Lookup & Tick).
unfold lookup_code in Lookup;rewrite Code in Lookup.
destruct(FLOOKUP guest_table f)as[[ps[p result_shape]]|]eqn:D;[|discriminate Lookup].
destruct(_&&_)%bool in Lookup;[injection Lookup as <- _ _|discriminate Lookup].
pose proof(proj1(forallb_forall _ _)precompile_buffer_table _
(Qz943.guest_table_in _ _ D))as Checked.
cbn[fst snd]in Checked;rewrite Reach in Checked.
unfold params;rewrite D;exact Checked.
Qed.

Import Qz16b5 Qzfbd.
Theorem precompile_buffer_store {F}
(caller u:state 64 F) f args body ls rt e value offset dst v ev off:
code caller=guest_table ->portable_precompile f=true ->
Qz7e.entry_call caller f args body ls rt ->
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
End Qz1b8b.

Module Qz1b8c.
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
Import Qz16b2 Qz16b4 Qz1698 Qz352 Qz2f5 Qze5 Qzee1 Qz942 Qz7e Qz19d Qz5 Qz3 Qz1242 Qz13ac Qz100d Qz2b7 Qz943 Qzee4 Qz16b3 Qz2b8 Qz31f.

Open Scope N_scope.

Import Qz1b8b Qz16b5 Qz46.
(* Track the buffer base, length and capacity through precompile calls. *)
Definition precompile_buffered_cell (ev a:word 64) :=
(w2n a < w2n ev \/ w2n ev+280 <= w2n a) \/
(exists off, (off=24 \/ off=32 \/ off=40) /\ a=(ev+n2w off)%w).

Theorem precompile_buffered_store {F}
(caller u:state 64 F) f args body ls rt e value offset dst v ev a:
code caller=guest_table ->portable_precompile f=true ->
Qz7e.entry_call caller f args body ls rt ->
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
Qz7e.entry_call caller f args body ls rt ->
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
Qz7e.entry_call s g actual pc ls0 sh0 ->invocation_cell_post a s pc ls0) ->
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
Import Qz16b3 Qz16b7 Qz124f Qz16b8 Qz1250 Qz945 Qz944 Qz2cb Qze5 Qz2b8 Qz2b7 Qzfcc SiteEm Qz7e Qz5 Qz3.

Import Qz16b9.
Local Example buffer_read_quiet:evm_quiet_fn(strlit "buffer_read")=true.
Proof. vm_compute;reflexivity. Qed.

Local Example scratch_narrow:scratchStart+32<dimword 64.
Proof. vm_compute;reflexivity. Qed.

Theorem standard_helper_buffered_cell {F}(s:state 64 F) f args body ls rt ev a rs:
code s=guest_table ->standard_precompile_helper f=true ->
Qz7e.entry_call s f args body ls rt ->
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
End Qz1b8c.

Module Qz1b8d.
Import Qz1b8c.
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
Import Qz16b1 Qz16af Qz13a5 Qz16ae Qz1242 Qz16a7 LinRel Qz16b5 Qz16b4 Qz16b9 Qz16bb Qz1250 Qz16b3 Qze5 Qz16b7 Qz945 Qz944 Qz50b Qz16c3 Qz5e5 Qz976 Qz7e Qz31f Qz19d Qz5 Qz3 Qz1d Qz17 Qzfcc SiteEm Qz1698 Qz1 Qz1244.

Open Scope N_scope.
Local Opaque evaluate.

Local Definition modular_helpers f:=heap_helper f ||
memb f(map strlit["charge_gas";"buffer_read";"memcpy";"memzero";"bn_divmnu"]).
Local Example modular_helpers_checked:
checked_activation_calls isWR (Qz13a5.bodyof mR)rS modular_helpers=true.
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
code s=guest_table ->Qz7e.entry_call s f args body ls rt ->
(exists program,FLOOKUP guest_table f=Some(params,(program,rt0))) ->
length args=length params.
Proof.
intros Code(vs & Args & Lookup & Tick) Decl.
rewrite(mapped_argument_length _ _ _ Args).
exact(entered_values_length s f params vs body ls rt rt0 Code Lookup Decl).
Qed.

Local Lemma modular_copy_frame {F}(s:state 64 F)args vs body ls rt a:
code s=guest_table ->Qz7e.entry_call s(strlit "memcpy")args body ls rt ->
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
code s=guest_table ->Qz7e.entry_call s(strlit "memzero")args body ls rt ->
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
code s=guest_table ->Qz7e.entry_call s(strlit "buffer_read")args body ls rt ->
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
Qz7e.entry_call s(strlit "bn_divmnu")args body ls rt ->
extra.OPT_MMAP(eval s)args=Some vs ->
modexp_division_room vs scratchStart ->
invocation_cell_post a s body ls.

Theorem initialized_modexp_batch7_frame_buffered input ctxt initial k site caller args ls rt ev a:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
reached Qz1d.entry_call (set_clock k initial)site caller ->
calls_here site mR args ->
Qz7e.entry_call caller mR args(Qz13a5.bodyof mR)ls rt ->
FLOOKUP(globals caller)(strlit "ev")=Some(ValWord ev) ->
frame_record ev ->scratchStart<=w2n a ->
precompile_buffered_cell ev a ->
@modular_division_memory_frame HostMemory.HostMemory a ->
invocation_cell_post a caller(Qz13a5.bodyof mR)ls.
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
(Qz13a5.bodyof mR)en [] [] ([],[]) Code Hd(N.le_refl _)Alloc(proj1 b7_ok)
(b7_HG scratchStart en Code Statics)(okH7 _ _)(okR_nil _ _)(sok7 _)(b7_fall)
retsR_sound rrelR_sound).
- exact(closed7_byte scratchStart en Code Hd(N.le_refl _)Alloc Statics).
- intros b be p s f actual bd als art At Called Summary Enter.
pose proof(act_reached isWR _ _ _ _ _ _ At)as AtSite.
pose proof(path_code _ en Code _ _ AtSite)as Cs.
pose proof(activation_calls_sound isWR (Qz13a5.bodyof mR)en rS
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
End Qz1b8d.

Module Qz1b8e.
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

Import Qz1b64 Qz1b63 Qz1b09 Qz1b1a Qz1b04 Qz1b00 Qz17 Qz1b03 Qz1afd Qz1af6 Qz1b65 Qz1b6d Qz1b80 Qz1b8a Qzdb Qz1ab4 Qz46.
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

Import Qz7e Qz1a3 Qz2f5 Qzd8b Qz2ee Qz467 Qz1b33 Qz2ff Qz19d Qz944 Qz4b3 Qz1b8d Qz1b06 Qzd8a Qz1d Qz1b89 Qz1247 Qz45b Qz17 Qz46 Qz162 Qz4b.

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
mapped start ->reached Qz1d.entry_call start prologue p ->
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
pose proof(@Qz1b89.modexp_division_frame HostMemory.HostMemory a High)as Ma.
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
End Qz1b8e.

Module Qz1b8f.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz4bd Qz45b Qz6c1 Qz6c3 Qz4b3 Qz464 Qz51 Qz52 Qz38f Qz4b5 Qz466 Qz461 Qz6cc Qz45f Qz4ab Qze5 Qz2cb Qz4c Qz4d Qz7f Qzdb Qz1 Qz352 Qz2f5 Qz7e Qz31f Qz19d Qz2ff Qz17 Qz2b8 Qz1d Qz5 Qz3 Qz2b7 Qz70 Qz152 Qz1a2.

Open Scope N_scope.
Local Opaque evaluate.

Local Opaque guest_table guestAst.

Import Qz13b1 Qzd8a Qzee3 Qz4eb Qz4b1 Qz2e4 Qz22 Qz1a3 Qz31c Qz60f Qz946.

Import Qz2a3 Qz4c6 Qz1b26 Qz1b1d Qz1965 Qz1b25 Qz1b27 Qz1b29 Qz11e4 Qz9e0 Qz1b2a Qze59 Qz6de Qz6c3 Qz6c2 Qz6c4 Qz6bb Qz6d8 Qz4ab Qzeab Qz7e Qz31f Qz4b5 Qz46 Qz437 Qzee2 Qz45f Qz51.
Import Qz13b2 Qz13af Qz1b09 Qz1b00 Qz1b1a Qz1840 Qz31a Qz316 Qz5dd Qz78e Qz2f4 Qz38f Qz13ae Qz5f Qz4ac Qz1b8e Qz40a Qz10 Qzc.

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
End Qz1b8f.

Module Qz1b90.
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
Import Qzefa Qz6b0 Qz9fa.
Import Qz1553 Qz11fa Qz67b Qzd6c.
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

Import Qz1b0a Qz1b15 Qz11fc Qz1ac6 Qz1aec.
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

Import Qz19b7 Qz151 Qz1c5 Qz1b09 Qz843 Qz40a Qz162 Qz4b.
(* continuing_joint_full's P2 callback, discharged from C at the iteration start and the finish_dispatch view. *)



Import Qz1b00 Qz1af6 Qz1afd.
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

Import Qzd6b Qz1ad0.
(* C at a joint-live state whose single active frame is scratch-only. *)



Import Qz1a51 Qz1b09 Qz1ab4 Qz1957 Qz46.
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

Import Qz1b03 Qz162 Qz4b Qze5.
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

Import Qzdc8 Qz2b4 Qz5f Qz2a5 Qz843 Qz2b2 Qz1 Qz5 Qz3 Qz150.
Local Example open_registered_keys:forallb(fun k=>call_global_check k(preserves_key k 5)(function_body guestFn_frame_open))registered_handler_keys=true.
Proof. vm_compute;reflexivity. Qed.

(* frame_open keeps C for the existing frames. *)



Import Qzeed Qz2b9 Qz1425 Qz1b1a Qz51 Qz7e.
(* The snapshot and resume-record stores after frame_open keep C up to the frame_start entry. *)



Import Qz1b1b Qzed0 Qz2df Qz2d9 Qz2ed Qz2da Qz2ee Qz45b Qz17 Qz1b8f Qz1b24 Qz2f5 Qzd8b Qz352 Qz2f0.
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

Import Qz1793 Qzde9.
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

Import Qz1b30 Qz1b2f Qz2f0.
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

Import Qz1b0e.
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
End Qz1b90.

Module Qz1b91.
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

Import Qz150.
Import Qz579 Qz578 Qz535 Qz159.
Import Qz162 Qz5cf Qz4b Qz170 Qz17f Qz1ac3 Qz15f Qza4 Qz4c Qz4d Qz7f Qz1 Qz8c Qze5 Qz17e Qz93 Qz183 Qz67b Qzdb Qz1ab6 Qz64 Qz46 Qz15b Qz49 Qz3c Qz5 Qz3 Qz328 Qz16e9 Qz17 Qz1ac1 Qz15a Qz157.
Import Parameters SourceSemantics.
Import Qz17b Qz15e Qz644 Qz181 Qz17c Qz1b Qz989.

Import Qz645 Qz519 Qz5ab Qz51b Qz16e7 Qz16e6 Qz1ab2 Qz16e8 Qz17d Qz182 Qz1ab9 Qz51c Qz159 Qz56b Qz17c Qz17 Qz15c Qz5a3 Qz59b Qz189 Qz176 Qz179 Qz554 Qz50 Qz1ac2 Qz53b Qz154 Qz16f Qz1ac0.
Import Qz1ac5 Qz1ac4 Qz5d1 Qz40a Qz1ab3 Qz161 Qz1ab6 Qz1ac3 Qz544 Qz65e Qz660 Qz2ff Qz1abc Qz1ab4 Qz1abb.
Import SourceAllocation.
Import Qz1ac6 Qz1aeb.
Import Qz1aec Qz1aef.
Import Qz1af0 Qz1ac5 Qz1b0e.
Import Qz1b0a Qz1b09 Qz1b08 Qz13a3 Qz67b Qz657 Qz1ab6.
Import Qz1b0f Qz2e3 Qz2cd Qz1b00 Qz1af6.
Import Qz1afd Qz1b06 Qz1b03.
Import Qz13ea Qz4eb Qz13ce Qzef9 Qzedb Qz1219.
Import Qz3 Qz5 Qz1 Qz2bf Qz2a5 Qz2b8 Qz90 Qz9df Qzd89 Qz39b Qze5 Qz46 Qzdb Qzd8a Qzd8d Qz251 Qz2a3 Qz1bf Qz1c5 Qz7e Qz50.
Import Parameters.
Import Qzdef Qzd6b Qzd77 Qzde9 Qz17 Qz2f5 ProtectedGlobal Qz2b7 Qz1a3.
Import Qz2d9.
Import Qz7f Qzdb.
Import Qzed4 Qzed6 Qzdff Qz1a2 Qz461 Qz31f Qzdf8 Qzdfe Qz2ff Qz106 Qze2 Qz19d.
Import Qz2df Qz2b2 Qz1bf Qzed2 Qz10 Qzc Qz45f.
Import Qzedf Qzedd.
Import Qzf00 Qz50e.
Import Qzf1e Qzf1f Qzf22.
Import Qzf23.
Import Qz13c2 Qz13c3.
Import Qz13ca Qz13c7.
Import Qz2db Qz2ce Qz4ea Qz2cd Qz2cb.
Import Qz13cc Qz13cb.
Import Qz13e9 Qz13e8 Qze5f Qzed8.
Import Qzed7 Qz504 Qz502 Qz150 Qz5f Qz2b0 Qz46.
Import Qz51 Qz4f2 Qz4ed Qz4f3 Qz4f1 Qz4f0 Qz4c Qz4d Qz2e4 Qz152.
Import Qz1218 Qzef7.
Import Qzede Qzf61.
Import Qzfae Qz13c8 Qz13be Qz13bf.
Import Qz13c9 Qz1b12 Qz1b0f Qz1b09 Qz1b03 Qz1b08 Qz13a3 Qz1b00 Qz67b Qzed3 Qzeda Qzf20 Qzed9 Qz40a Qz162 Qz4b Qz2a5 Qz1afd Qz1b06 Qz4eb Qz13ce Qzef9 Qzedb Qz1219 Qz4f8 Qz4f4 Qzf21 Qz45b.
Import Qz1a8 Qz4fa Qzd8a.
Import Qzed0 Qz2da Qz13d2.
Import Qz1b10 Qz1b14 Qz1b13 Qz1b90 Qz1b0a.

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
End Qz1b91.

Module Qz1b92.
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

Import Qz150.
Import Qz579 Qz578 Qz535 Qz159.
Import Qz162 Qz5cf Qz4b Qz170 Qz17f Qz1ac3 Qz15f Qza4 Qz4c Qz4d Qz7f Qz1 Qz8c Qze5 Qz17e Qz93 Qz183 Qz67b Qzdb Qz1ab6 Qz64 Qz46 Qz15b Qz49 Qz3c Qz5 Qz3 Qz328 Qz16e9 Qz17 Qz1ac1 Qz15a Qz157.
Import Parameters SourceSemantics.
Import Qz17b Qz15e Qz644 Qz181 Qz17c Qz1b Qz989.

Import Qz645 Qz519 Qz5ab Qz51b Qz16e7 Qz16e6 Qz1ab2 Qz16e8 Qz17d Qz182 Qz1ab9 Qz51c Qz159 Qz56b Qz17c Qz17 Qz15c Qz5a3 Qz59b Qz189 Qz176 Qz179 Qz554 Qz50 Qz1ac2 Qz53b Qz154 Qz16f Qz1ac0.
Import Qz1ac5 Qz1ac4 Qz5d1 Qz40a Qz1ab3 Qz161 Qz1ab6 Qz1ac3 Qz544 Qz65e Qz660 Qz2ff Qz1abc Qz1ab4 Qz1abb.
Import SourceAllocation.
Import Qz1ac6 Qz1aeb.
Import Qz1aec Qz1aef.
Import Qz1af0 Qz1ac5 Qz1b0e.
Import Qz1b0a Qz1b09 Qz1b08 Qz13a3 Qz67b Qz657 Qz1ab6.
Import Qz1b0f Qz2e3 Qz2cd Qz1b00 Qz1af6.
Import Qz1afd Qz1b06 Qz1b03.
Import Qz13ea Qz4eb Qz13ce Qzef9 Qzedb Qz1219.
Import Qz3 Qz5 Qz1 Qz2bf Qz2a5 Qz2b8 Qz90 Qz9df Qzd89 Qz39b Qze5 Qz46 Qzdb Qzd8a Qzd8d Qz251 Qz2a3 Qz1bf Qz1c5 Qz7e Qz50.
Import Parameters.
Import Qzdef Qzd6b Qzd77 Qzde9 Qz17 Qz2f5 ProtectedGlobal Qz2b7 Qz1a3.
Import Qz2d9.
Import Qz7f Qzdb.
Import Qzed4 Qzed6 Qzdff Qz1a2 Qz461 Qz31f Qzdf8 Qzdfe Qz2ff Qz106 Qze2 Qz19d.
Import Qz2df Qz2b2 Qz1bf Qzed2 Qz10 Qzc Qz45f.
Import Qzedf Qzedd.
Import Qzf00 Qz50e.
Import Qzf1e Qzf1f Qzf22.
Import Qzf23.
Import Qz13c2 Qz13c3.
Import Qz13ca Qz13c7.
Import Qz2db Qz2ce Qz4ea Qz2cd Qz2cb.
Import Qz13cc Qz13cb.
Import Qz13e9 Qz13e8 Qze5f Qzed8.
Import Qzed7 Qz504 Qz502 Qz150 Qz5f Qz2b0 Qz46.
Import Qz51 Qz4f2 Qz4ed Qz4f3 Qz4f1 Qz4f0 Qz4c Qz4d Qz2e4 Qz152.
Import Qz1218 Qzef7.
Import Qzede Qzf61.
Import Qzfae Qz13c8 Qz13be Qz13bf.
Import Qz13c9 Qz1b12 Qz1b0f Qz1b09 Qz1b03 Qz1b08 Qz13a3 Qz1b00 Qz67b Qzed3 Qzeda Qzf20 Qzed9 Qz40a Qz162 Qz4b Qz2a5 Qz1afd Qz1b06 Qz4eb Qz13ce Qzef9 Qzedb Qz1219 Qz4f8 Qz4f4 Qzf21 Qz45b.
Import Qz1a8 Qz4fa Qzd8a.
Import Qzed0 Qz2da Qz13d2.
Import Qz1b10 Qz1b14 Qz1b13 Qz1b90 Qz1b0a.

Open Scope N_scope.

Import Qz1b91 Qz13e9 Qz1b14 Qz1b10 Qz1b17 Qz1b19 Qz461.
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


Import Qz1793 Qz1b90 Qz1b08 Qz1af6 Qzf0b.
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
End Qz1b92.

Module Qz1b93.
Import Base Classical.
Import panLang.
Import panSem.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit.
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
Import Qz28c Qz28b Qzfd Qz27c Qz1a2.
Import Qzce Qz2a4 Qz1bb Qz264 Qz277.
Import Qzd6 Qzb Qz72 Qzbe Qz7d Qz263 Qz336 Qz300 Qz328 Qz5f Qz1 Qz7b.
Import alignment.
Import Qz6e4 Qz824.
Import Qz827.
Import Qz828 Qz260 Qzd57 Qz93a.
Definition capacity_message_table driver:=fold_left add_counted_call message_helpers
(message_seed_at driver |+(strlit "state_restore",restore_price journal_capacity)).
Local Opaque depth_table root_startup driver_allowance guest_table function_body guestAst normal_lookup.




Definition capacity_message_quote:=normal_lookup(capacity_message_table word_driver)(strlit "process_message_call").
End Qz1b93.

Module Qz1b94.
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
Import Qz6f4 Qz6f5 Qz6f6 Qz289 Qz6e1.
Import Qz6fc Qz6fe Qz1ab Qz2d3 Qz2e1.
Import Qz2f3 Qz6ff Qz700.
Import Qz701 Qz71c.
Import Qz16a.
Import Qz312 Qz71d Qz73a Qz3ba.
Import Qz820 Qz62d Qz62a Qz81a Qz815 Qz817 Qz818.
Import Qz828 Qz829 Qz823 Qz82a Qz22 Qz814 Qz82 Qz81.
Import Qzc Qz1 Qz1a3 Qzba Qz62e Qz23b Qz1c8 Qz7b Qz234 Qz437.
Import Qz82b Qz837 Qz835 Qz831 Qz535.
Import Qzdb Qzf Qz155 Qz156 Qz153 Qz82c Qz83c Qz83a Qz537 Qz7f Qz63 Qz836.
Import words.

Import Qz84b Qz159 Qz10 Qzc Qz84c Qzbc Qzbd.
Import Qz1c6 Qz612 Qz84d Qz84e Qz843 Qz251 Qz2dc Qz704 Qz70d Qz715 Qz71c Qz2e4 Qz2e3 Qz70c Qz2cd Qz2f3 Qz84f.
Import Parameters.
Import Qz850.
Import Qz3b7 Qz856 Qz853 Qz854 Qz852 Qz3ca Qz855 Qz851 Qz3b9 Qz82a Qz358 Qz19d Qz62e.
Import Qz857 Qz858 Qz859.
Import Qz860.
Import Qz861 Qz939 Qz463 Qz6e8 Qz6e4.
Import Qz93a.
Import Qz1b93.
Definition capacity_message:=Eval vm_compute in match capacity_message_quote with Some n=>n|None=>0 end.


Definition capacity_transaction_quote:=transaction_cost capacity_message incorporation_work.
Definition capacity_transaction:=Eval vm_compute in match capacity_transaction_quote with Some n=>n|None=>0 end.












Local Opaque normal_lookup message_table_at reached_budget transaction_cost block_work_total capacity_message capacity_transaction sorted_bal_price incorporation_work running_state_root counted_access_price.
End Qz1b94.

Module Qz1b95.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz3 Qz5 Qz1 Qz2bf Qz2a5 Qz2b8 Qz90 Qz9df Qzd89 Qz39b Qze5 Qz46 Qzdb Qzd8a Qzd8d Qz251 Qz2a3 Qz1bf Qz1c5 Qz7e Qz50.
Import Parameters.
Import Qzdef Qzd6b Qzd77 Qzde9 Qz17 Qz2f5 ProtectedGlobal Qz2b7 Qz162 Qz4b Qz1a3.
Import Qze5f Qz2d9.
Import Qz7f Qz1a8 Qz4fa Qzed3 Qz4f4 Qzdb Qz46.
Import Qzed4 Qzed6 Qzdff Qz1a2 Qz461 Qz31f Qzdf8 Qzdfe Qz45b Qz2ff Qz106 Qze2 Qz19d.
Import Qzed7 Qzed8 Qz2df Qz2b2 Qz1bf Qzed2 Qz10 Qzc Qz45f Qz51.
Import Qzede Qzedf Qzedd.
Import Qzf00.
Import Qzf02 Qz50d Qz509 Qz718 Qz50b Qz1ad Qzf03 Qz64 Qz50e.
Import Qz4eb Qz4f0 Qzd8 Qze4 Qz4ed Qzedb Qz4d Qz3c Qza4.
Import asm.
Import lemmas.
Import Qzf04 Qz9c6 Qz49 Qz159.
Import Qz484 Qz481 Qzed7 Qzf05 Qz7 Qz152 Qz2e4.
Import Qz11fe.
Import Qz11f8.
Import Qz13ef Qz464 Qzede.
Import Qz196.
Import Qz192.

Import Qz13f4.

Import Qz13f2.
Import Qz13ed Qz13ee Qz13f0 Qz13f1 Qz13f3 Qz13f5 Qz13f6 Qz13f7 Qzf23 Qzf27.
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
End Qz1b95.

Module Qz1b96.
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
Import Qzdef Qzd6b Qzd77 Qzde9 Qz17 Qz2f5 ProtectedGlobal Qz2b7 Qz162 Qz4b Qz1a3.
Import Qze5f Qz2d9.
Import Qz7f Qz1a8 Qz4fa Qzed3 Qz4f4 Qz4eb Qzdb Qz46.
Import Qzed4 Qzed6 Qzdff Qz1a2 Qz461 Qz31f Qzdf8 Qzdfe Qz45b Qz2ff Qz106 Qze2 Qz19d.
Import Qzed7 Qzed8 Qz2df Qz2b2 Qz1bf Qzed2 Qz10 Qzc Qz45f Qz51.
Import Qzede Qzedf Qzedb Qzedd.
Local Opaque guest_table guestAst evaluate dispatcher.
Import Qzef8.
Import Qzf1e Qzf24 Qzf23 Qzef9.
Import Qz126 Qzf25 Qz125 Qz4e9.
Import Qzf30 Qzf34 Qzf35 Qzf36 Qzf2b.
Import Qz1b95 Qz1ace.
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
End Qz1b96.

Module Qz1b97.
Import Base Classical.
Import words.
Import Qz1ace Qzf37 Qzf38 Qzed6 Qzf23 Qzdff Qzed7.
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
End Qz1b97.

Module Qz1b98.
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
Import Qzf38 Qzf3a Qzf36 Qzf41 Qzf3f Qzf2b Qzef9 Qzd6c.
Import Qzf43 Qz1c6 Qzd8a Qzf Qzf4f Qzf25 Qzed6 Qzf23 Qzf4e Qzf1e.
Import Qz1ace Qz459 Qz455 Qz34d Qz454 Qzf4d Qz2df Qz44a.
Section Finish.
Context {F:Type}.
Variables bs pl rows n bo arr tx log:word 64.
Variable builder:Qzd62.builder_region.
Variables msg fence first:word 64.
Let live:=@active_warm_driver F bs pl rows n bo arr tx log builder msg fence first.


End Finish.
End Qz1b98.

Module Qz1b99.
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
Import Qzf38 Qzf3a Qzf36 Qzf41 Qzf3f Qzf2b Qzef9 Qzd6c.
Import Qzf43 Qz1c6 Qzd8a Qzf Qzf4f Qzf25 Qzed6 Qzf23 Qzf4e Qzf1e.
Import Qz1ace Qz459 Qz455 Qz34d Qz454 Qzf4d Qz2df Qz44a.
Import extra.
Import Qz45b Qzef8 Qzf24 Qz18a Qz10 Qzb Qz1b98.


Section Finish.
Context {F:Type}.
Variables bs pl rows n bo arr tx log:word 64.
Variable builder:Qzd62.builder_region.
Variables msg fence first:word 64.
Let live:=@active_warm_driver F bs pl rows n bo arr tx log builder msg fence first.




End Finish.
End Qz1b99.

Module Qz1b9a.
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
Import Qzf38 Qzf3a Qzf36 Qzf41 Qzf3f Qzf2b Qzef9 Qzd6c.
Import Qzf43 Qz1c6 Qzd8a Qzf Qzf4f Qzf25 Qzed6 Qzf23 Qzf4e Qzf1e.
Import Qz34f Qz1ace.
Section Initialized.
Context {F:Type}.
Variable start:state 64 F.


End Initialized.
End Qz1b9a.

Module Qz1b9b.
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
Import Qzf38 Qzf3a Qzf36 Qzf41 Qzf3f Qzf2b Qzef9 Qzd6c.
Import Qzf43 Qz1c6 Qzd8a Qzf Qzf4f Qzf25 Qzed6 Qzf23 Qzf4e Qzf1e.
Import Qz34f Qz1ace.
Import Qz1b96 Qz1b97 Qz1b99 Qz1b9a Qz1b98 Qz455 Qzf4d Qz34d Qz45b.
Definition remaining_warm_opcode_bytes:=List.filter(fun i=>negb(Nat.eqb i 231 || Nat.eqb i 232))residual_warm_bytes.


Section DriverRows.
Context {F:Type}.
Variable head:state 64 F.
Variables bs pl rows n bo arr tx log:word 64.
Variable builder:Qzd62.builder_region.
Variables msg fence first:word 64.
Let live:=@active_warm_driver F bs pl rows n bo arr tx log builder msg fence first.


End DriverRows.
End Qz1b9b.

Module Qz1b9c.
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
Import Qz5 Qz3 Qz7e Qz19d Qz659 Qz9de Qz3ff Qz19e Qz5f7.
Import alignment.
Import Qz16c6 Qz16c9 Qz3ae Qzbe7 Qz5f Qz6a2 Qz3fc Qz3fa Qz39b.
Import Qz16cb Qz19f Qzca5 Qz19e Qz659 Qz9de.
Import Qz1d Qz7e Qz2f4 Qz431 Qz17 Qz5e2 Qz436 Qz435 Qz400 Qz43a Qz434 Qz432 Qz16cd Qz1012 Qz16ce Qz4be Qz4bf Qz1 Qz5 Qz3 Qz63 Qz4b Qz2f9 Qz8c Qz2ff.
Import Qz7 Qz5eb Qz891 Qz29d Qzfdc Qz40a Qz78e Qz5dc Qz5db Qz316 Qz22 Qz437 Qz2f5 Qz19d Qz1a3 Qz51 Qz3a5 Qz31c.
Import Qz10b9 Qz16cf Qz62f Qz60f Qzfd7 Qz162 ProtectedGlobal Qz99b.
Import Qzccb Qz320 Qz2fe Qz196.

Import Qz16d3 Qzcb7 Qzcb5 Qz4e8 Qzccc Qz31f Qz46b.
Import Qz16d4 Qzcca Qz5ea Qzcb0 Qz46.
Import Qz16d0 Qz16d6 Qz16d5 Qz16d7.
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
(forall u,reached arith_body en Qz2fe.scan_body u ->exists buf m,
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
reached arith_body en Qz2fe.scan_body u ->exists buf m,has_word u(strlit "u")buf /\has_word u(strlit "m")m /\w2n m<=16.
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
assert(Fn:FLOOKUP guest_table(strlit "digits_divmod")=Some(scan_params,(Qz2fe.scan_body,Comb[One;One;One;One])))by(vm_compute;reflexivity).
rewrite(path_code _ _ C _ _ At)in Lookup.
destruct(digit_input_lookup _ _ _ _ _ _ _ _ Fn Lookup)as(buf & U & L).
exists buf,m;exact(conj U(conj L Cap)).
Qed.
Import Qz5ea Qzcb5.
Theorem arith_from_buffers {F}(en z:state 64 F) ws a rv:
mapped en ->FLOOKUP(globals en)workspace_key=Some(ValWord ws) ->w2n ws+640<=w2n a ->
(forall u,reached arith_body en (function_body guestFn_u256_to_digits)u ->
exists p,has_word u(strlit "p")p /\w2n p+64<=w2n ws+640) ->
(forall u,reached arith_body en Qz2fe.scan_body u ->divisor_nonzero u(strlit "d")) ->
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
code start=guest_table ->reached Qz1d.entry_call start arith_body en ->
reached arith_body en Qz2fe.scan_body u ->divisor_nonzero u(strlit "d").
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
mapped start ->reached Qz1d.entry_call start arith_body en ->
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
End Qz1b9c.

Module Qz1b9d.
Import Qzdfc Qze90 Qzd6b.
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
Import Qzde6 Qz43d Qz31f Qz31a Qz319 Qz1ad Qzc77 Qzd0d Qzd19 Qz9e3 Qz9b7 Qzd18.
Import alignment.
Import Qzde7.
Import Qze64 Qzdfa Qzcfa.
Import Qzd77.
Import Qze92 Qzdfc Qzd0d Qzd19 Qzea3 Qz6de Qz4c6.
Import Qzea8 Qzeff Qze5 Qz843 Qzf17 Qzf16 Qzf18 Qzf19.
Import Qzdfe Qzdf9 Qza4 Qzd6c Qz67b Qzf1a Qzefc Qze1d Qze55 Qzf0a.
Import Qz1915.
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
Import Qzf1e Qzf23 Qzedb Qzef9 Qzd8a Qz2b2 Qzef8 Qz1ace.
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
End Qz1b9d.

Module Qz1b9e.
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
Import Qzd6b Qzd77 Qzde9 Qz17 ProtectedGlobal Qz162 Qz1a3.
Import Qze5f Qz2d9.
Import Qzed3 Qz4f4 Qz4eb Qzdb Qz46.
Import Qzed4 Qzed6 Qzdff Qz461 Qz31f Qzdf8 Qzdfe Qz19d.
Import Qzed7 Qz2df Qz2b2 Qz1bf Qzed2 Qz10 Qzc Qz45f.
Import Qzede Qzedb.
Import Qzfc4 Qz4f8 Qz4fa Qzedf Qzdef Qz2bf Qz2a5 Qzedd Qzed8 Qzf21 Qz4ac Qzfd0 RunInvCont Qzfc9 Qzfac Qzf95 Qzf9e.
Import SiteEm Qzfd1 Qzfce Qz441 Qz440 Qz444 Qzee9 Qz2f4 Qz942 Qzfd3 PlacedSites Qzef5 HandlerFam3 Qzef4 Qzfd4 Qzfc5 CoreSites2 Qzfa0 Qzfc0 Qzee1 Qzee5 Qzee4 Qz1be Qzfc6 Qzfc7 Qz944 Qz45b Qz4b Qz5f Qz63 Qz2f9 Qz4bf Qzfb2 Qzfb1 Qz11f Qzfa8 Qz7f Qz1a6 Qz1a8 Qz106 Qz464 Qzfba Qzfbb Qzfb8 Qzfb9 Qz1a2 Qz51 Qzf9c Qze4 Qze2 Qzf9b Qzfa6 Qz152 Qz2e4 Qz941 Qz64 Qz100e Qz1016 Qz1017 Qz1018 Qz101a Qz3fe Qz3fc Qz3fa Qz7 Qz39b Qzfbc Qz1015 Qz1a4 Qza4 Qz100b Qz100c Qzfd2 Qzfcc CoreSites3 Qz49 Qz2a0 Qz100a Qz8d9 Qz123d Qz123e Qz123f Qz93e Qz943 Qz1240 Qz1241 Qz1242 Qz101b Qz2f5 Qz1243 Qz1244 Qz1245 Qz101c Qz1246 Qz100d Qz1247 Qz2b8 Qz2b7 Qz13a6 Qzcbd Qz2fe Qzcbc Qzcb5 Qz2ff.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import Qz13a7 Qz8c Qz2a0 Qzcb0 Qz2fe Qz4e8 Qzcba Qzcbb Qz123 Qz17 Qz49 Qzcbc Qzcbd.
Import extra.
Import Qz13a8 Qzcbe Qzdd5 Qzcb5 Qzcb1 Qz7 Qz1a3 Qz191 Qzcb6 Qzcb7 Qz1d Qz13a9.
Local Opaque guest_table guestAst evaluate dispatcher.
Import Qz1b9c Qz1b9d Qzf23 Qz2a5 Qz1918 Qz978 Qz484 Qz5ea Qz45b.
Definition arithmetic_kernel(wide:bool):=if wide then function_body guestFn_u256_mulmod else function_body guestFn_u256_divmod.
Theorem reached_arithmetic_linked {F} wide(start s t:state 64 F) ev rec ws r bs pl rows n bo arr tx log builder msg fence first a b:
mapped start ->reached Qz1d.entry_call start(arithmetic_kernel wide)s ->frame_record ev ->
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
Import Qz3 Qz5 Qz1 Qz2bf Qz2a5 Qz2b8 Qz90 Qz9df Qzd89 Qz39b Qze5 Qz46 Qzdb Qzd8a Qzd8d Qz251 Qz2a3 Qz1bf Qz1c5 Qz7e Qz50.
Open Scope N_scope.
Import Parameters.
Import Qzdef Qzd6b Qzd77 Qzde9 Qz17 Qz2f5 ProtectedGlobal Qz2b7 Qz162 Qz4b Qz1a3.
Import Qze5f Qz2d9.
Import Qz7f Qz1a8 Qz4fa Qzed3 Qz4f4 Qz4eb Qzdb Qz46.
Import Qzed4 Qzed6 Qzdff Qz1a2 Qz461 Qz31f Qzdf8 Qzdfe Qz45b Qz2ff Qz106 Qze2 Qz19d.
Import Qzed7 Qzed8 Qz2df Qz2b2 Qz1bf Qzed2 Qz10 Qzc Qz45f Qz51.
Import Qzede Qzedf Qzedb Qzedd.
Local Opaque guest_table guestAst evaluate dispatcher.
Import Qzf00 Qz50e.
Import Qzf1e Qzf1f Qzf22 Qzef9.
Import Qzf23 Qz1b9e Qz5ea Qz45e Qz1919 Qz1ace Qzf25.
Definition division_boundary(f:mlstring):=stack_effect f || bool_decide(f=strlit "u256_divmod") || bool_decide(f=strlit "u256_mulmod").
Definition division_dispatch_check op:=opcode_effect_check division_boundary 5 op.
Section ArithmeticDispatch.
Context {F:Type}.
Variables start s:state 64 F.
Variables ev rec bs pl rows n bo arr tx log:word 64.
Variable builder:Qzd62.builder_region.
Variables msg fence first:word 64.
Variables a b:Qz9fd.table_instance.
Let P:=fun x:state 64 F=>linked_frame_state x ev rec bs pl rows n bo arr tx log builder msg fence first a b.
Hypothesis M:mapped start.
Hypothesis Root:reached Qz1d.entry_call start frame_dispatch_call s.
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
End Qz1b9f.

Module Qz1ba0.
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
Local Opaque evaluate guest_table guestAst.
Import Qzd6b.
Import Qzf00 Qz1bf Qzedd Qzed6 Qze5 Qz46 Qz2ff Qz45a Qz1c2 Qz1c5 Qz457 Qz3c Qzf01 Qz51 Qz90 Qzed7.
Import Parameters.
Import Qzf38 Qzf3a Qzf36 Qzf41 Qzf3f Qzf2b Qzef9 Qzd6c.
Import Qzf43 Qz1c6 Qzd8a Qzf Qzf4f Qzf25 Qzed6 Qzf23 Qzf4e Qzf1e.
Import Qz34f Qz1ace.
Import Qz1b96 Qz1b97 Qz1b99 Qz1b9a Qz1b98 Qz455 Qzf4d Qz34d Qz45b.
Import Qz1b9b.
Import SourceSemantics.
Import Qz1b9f Qz1702 Qzca8 Qz437 Qz22 Qz5ea.
Definition arithmetic_warm_bytes:list N:=[4;5;6;7;9].
Definition after_arithmetic_bytes:=List.filter(fun i=>negb(existsb(N.eqb(N.of_nat i))arithmetic_warm_bytes))remaining_warm_opcode_bytes.




Theorem initialized_arithmetic_warm input ctxt s0 k s t op bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1d.entry_call start frame_dispatch_call s ->List.In(w2n op)arithmetic_warm_bytes ->
eval s frame_opcode_fetch=Some(ValWord(w2w (op:word 8))) ->active_warm_driver bs pl rows n bo arr tx log builder msg fence first s ->
evaluate(frame_dispatch_call,s)=(None,t) ->active_warm_driver bs pl rows n bo arr tx log builder msg fence first t.
Proof.
intros D start Site In Fetch (ev & rec & a & b & Fr & Lo & Gap & L) Call.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions (set_structs ctxt(sourceInitialState input)) guestAst s0 D)|exact(Qz22.declaration_domain guestAst (set_structs ctxt(sourceInitialState input)) s0 D)]).
destruct(initialized_dispatch_after_digits input ctxt s0 k s D Site)as(block & ws & B & W & Fit).
pose proof(proj1(proj2 L))as(hp & old & fresh & warm & _ & _ & _ & _ & _ & _ & _ & _ & Bs & _).
rewrite Bs in B;injection B as <-.
pose proof(proj1(forallb_forall _ _)arithmetic_dispatch_bytes _ In)as Check.
exists ev,rec,a,b;refine(conj Fr(conj Lo(conj Gap _))).
exact(arithmetic_dispatch_frame start s ev rec bs pl rows n bo arr tx log builder msg fence first a b M Site Fr ws W Fit t _ Check Fetch Lo Gap L Call).
Qed.
End Qz1ba0.

Module Qz1ba1.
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
Import Qzdef Qzd6b Qzd77 Qzde9 Qz17 Qz2f5 ProtectedGlobal Qz2b7 Qz162 Qz4b Qz1a3.
Import Qz464 Qz51 Qz52 Qz466 Qz461 Qz460 Qz45f Qz45b Qzdf8 Qzdfe Qz31f Qz2ff Qz19d.
Import Qz1233 Qz100d.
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
eapply(ProofBatch0063.Qz1233.lexical_check_sound root start Lift Same (proj1 mapped_start) allow Calls root Check start r t).
- constructor.
- exists start;auto.
- exact E.
- exact Flow.
Qed.
End effect_proof.
End Qz1ba1.

Module Qz1ba2.
Import Qzdfc Qze90 Qzd6b.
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
Import Qzde6 Qz43d Qz31f Qz31a Qz319 Qz1ad Qzc77 Qzd0d Qzd19 Qz9e3 Qz9b7 Qzd18.
Import alignment.
Import Qzde7.
Import Qze64 Qzdfa Qzcfa.
Import Qzd77.
Import Qze92 Qzdfc Qzd0d Qzd19 Qzea3 Qz6de Qz4c6.
Import Qzea8 Qzeff Qze5 Qz843 Qzf17 Qzf16 Qzf18 Qzf19.
Import Qzdf9 Qza4 Qzd6c Qz67b Qzf1a Qzefc Qze1d Qze55 Qzf0a.
Import Qz1915.
Import Qzf1e Qzf23 Qzedb Qzef9 Qzd8a Qz2b2 Qzef8 Qz1ace.
Import Qzf1d Qz17e Qz1154 Qzdfe Qz9ec.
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
End Qz1ba2.

Module Qz1ba3.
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
Import Qzdef Qzd6b Qzd77 Qzde9 Qz17 Qz2f5 ProtectedGlobal Qz2b7 Qz162 Qz4b Qz1a3.
Import Qze5f Qz2d9.
Import Qz7f Qz1a8 Qz4fa Qzed3 Qz4f4 Qz4eb Qzdb Qz46.
Import Qzed4 Qzed6 Qzdff Qz1a2 Qz461 Qz31f Qzdf8 Qzdfe Qz45b Qz2ff Qz106 Qze2 Qz19d.
Import Qzed7 Qzed8 Qz2df Qz2b2 Qz1bf Qzed2 Qz10 Qzc Qz45f Qz51.
Import Qzede Qzedf Qzedb Qzedd.
Local Opaque guest_table guestAst evaluate dispatcher.
Import Qzf00 Qz50e.
Import Qzf1e Qzf1f Qzf22 Qzef9.
Import Qzf23 Qz1b9e Qz5ea Qz45e Qz1919 Qz1ace Qzf25.
Import Qz1ba2 Qz6b7 Qz9ec Qzced Qz1a4 Qz1918.
Definition sk_boundary(f:mlstring):=bool_decide(f=strlit "sk_make").
Section TransientRead.
Context {F:Type}.
Variables start s:state 64 F.
Variables ev rec bs pl rows n bo arr tx log:word 64.
Variable builder:Qzd62.builder_region.
Variables msg fence first:word 64.
Variables a b:Qz9fd.table_instance.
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
End Qz1ba3.

Module Qz1ba4.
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
Import Qz1017 Qz1b9d Qzf23 Qz1a4 Qz1918 Qz45b.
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
End Qz1ba4.

Module Qz1ba5.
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
Import Qzdef Qzd6b Qzd77 Qzde9 Qz17 Qz2f5 ProtectedGlobal Qz2b7 Qz162 Qz4b Qz1a3.
Import Qze5f Qz2d9.
Import Qz7f Qz1a8 Qz4fa Qzed3 Qz4f4 Qz4eb Qzdb Qz46.
Import Qzed4 Qzed6 Qzdff Qz1a2 Qz461 Qz31f Qzdf8 Qzdfe Qz45b Qz2ff Qz106 Qze2 Qz19d.
Import Qzed7 Qzed8 Qz2df Qz2b2 Qz1bf Qzed2 Qz10 Qzc Qz45f Qz51.
Import Qzede Qzedf Qzedb Qzedd.
Local Opaque guest_table guestAst evaluate dispatcher.
Import Qzf00 Qz50e.
Import Qzf1e Qzf1f Qzf22 Qzef9.
Import Qzf23 Qz1b9e Qz5ea Qz45e Qz1919 Qz1ace Qzf25.
Import Qz1b9f Qz1ba1 Qz1ba3 Qz466 Qz1233 Qz100d Qz1017 Qz1ba4 Qzced.
Definition tload_callees f:=stack_effect f || bool_decide(f=strlit "u256_to_be32") || bool_decide(f=strlit "get_transient_storage").
Example tload_callees_checked:invariant_check neutral_statement tload_callees(function_body guestFn_op_tload)=true.
Proof. vm_compute;reflexivity. Qed.
Section Tload.
Context {F:Type}.
Variables start s:state 64 F.
Variables ev rec bs pl rows n bo arr tx log:word 64.
Variable builder:Qzd62.builder_region.
Variables msg fence first:word 64.
Variables a b:Qz9fd.table_instance.
Let P:=fun x:state 64 F=>linked_frame_state x ev rec bs pl rows n bo arr tx log builder msg fence first a b.

Hypothesis M:mapped start.
Hypothesis Root:reached Qz1d.entry_call start frame_dispatch_call s.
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
Import Qz3 Qz5 Qz1 Qz2bf Qz2a5 Qz2b8 Qz90 Qz9df Qzd89 Qz39b Qze5 Qz46 Qzdb Qzd8a Qzd8d Qz251 Qz2a3 Qz1bf Qz1c5 Qz7e Qz50.
Open Scope N_scope.
Import Parameters.
Import Qzdef Qzd6b Qzd77 Qzde9 Qz17 Qz2f5 ProtectedGlobal Qz2b7 Qz162 Qz4b Qz1a3.
Import Qze5f Qz2d9.
Import Qz7f Qz1a8 Qz4fa Qzed3 Qz4f4 Qz4eb Qzdb Qz46.
Import Qzed4 Qzed6 Qzdff Qz1a2 Qz461 Qz31f Qzdf8 Qzdfe Qz45b Qz2ff Qz106 Qze2 Qz19d.
Import Qzed7 Qzed8 Qz2df Qz2b2 Qz1bf Qzed2 Qz10 Qzc Qz45f Qz51.
Import Qzede Qzedf Qzedb Qzedd.
Local Opaque guest_table guestAst evaluate dispatcher.
Import Qzf00 Qz50e.
Import Qzf1e Qzf1f Qzf22 Qzef9.
Import Qzf23 Qz1b9e Qz5ea Qz45e Qz1919 Qz1ace Qzf25.
Import Qz1b9f Qz1ba5 Qzced Qz160c Qz160b.
Definition tload_boundary(f:mlstring):=bool_decide(f=strlit "op_tload").
Definition tload_dispatch_check op:=opcode_effect_check tload_boundary 1 op.
Example tload_dispatch_checked:tload_dispatch_check(n2w 92)=true.
Proof. vm_compute;reflexivity. Qed.
Section TloadDispatch.
Context {F:Type}.
Variables start s:state 64 F.
Variables ev rec bs pl rows n bo arr tx log:word 64.
Variable builder:Qzd62.builder_region.
Variables msg fence first:word 64.
Variables a b:Qz9fd.table_instance.
Let P:=fun x:state 64 F=>linked_frame_state x ev rec bs pl rows n bo arr tx log builder msg fence first a b.

Hypothesis M:mapped start.
Hypothesis Root:reached Qz1d.entry_call start frame_dispatch_call s.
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
End Qz1ba6.

Module Qz1ba7.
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
Import Qz5eb Qz5ec Qz43e Qz6b5 Qz46a Qz196.
Import Qz5db Qz6b6 Qz99a Qz634 Qz5da Qz5d9 Qz5f9.
Local Abbreviation txkey:=(strlit "ts").
Definition tx_alloc_mark:=buffer_alloc_mark txkey 72.
Definition tx_foreign:=foreign_buffer_update txkey 72.
Example tx_attempt_checks:
forallb(excluded_entry tx_foreign after_init_name)(functions guestAst)=true /\
excludes_site tx_foreign after_init_name initialized_attempt_tail=true /\
forallb(excluded_entry tx_alloc_mark Qz5da.writer_family)(functions guestAst)=true /\
forallb(entry_ok txkey Qz5da.writer_family)(functions guestAst)=true.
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
End Qz1ba7.

Module Qz1ba8.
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
Import Qz5 Qz3 Qz1 Qz3c Qz63 Qz17 Qz51 Qz52 Qz3e Qz39b Qz4b Qz2f9 Qz4c Qz46 Qz15d Qz3a7 Qz5f7 Qz70 Qz159 Qz4d.
Import Qz7e Qz19d Qz1c8 Qz634 Qz63a Qz5f5 Qz638 Qz60f Qz5f2 Qz1d.
Import Qz63c Qz63b Qz5f6.
Import Qz1a3 Qz63d Qz650 Qz651 Qz64b Qz5c4 Qz161 Qz186 Qz17c Qz162.
Import Qz652 Qz654 Qz653 Qz50.
Import Qz655 Qz525 Qz5e0 Qz40a.
Import Qz5c6 Qz5c5 Qz562.
Import alignment.
Import Qz656 Qz356.
Import Qz5d0.
Import Qz658 Qz52c Qz5ce.
Import Qz65e Qz65d.
Import Qz65f Qz664.
Import Qz665 Qz67d Qz67b Qz67a.
Import Qz67e Qz15c Qz66d.
Import Qz67f Qz157 Qz538 Qz15a Qz53e Qz577 Qz59c Qz560 Qz54c Qz598 Qz535.
Import Qz680 Qz681 Qz69c Qz69a Qz68e Qz696.
Import Qz69d Qz684 Qz5d1 Qz685 Qz69e.
Import Qz6af Qz183.
Import Qz6b0.
Import Qz2a0 Qz6b1 Qz6ad Qz6ae.
Import Qz6b2 Qz6b3 Qz6b4 Qz657.
Import Qz6b5 Qz682 Qzdb.
Import Qz9c9 Qz9ca.
Import Qz9cb Qz248 Qz2c8 Qz9b2 Qz321 Qz400 Qz5f Qz72.
Import Qz9cd Qz9e5 Qz9cc Qz436 Qz2ff.
Import Qz9e6 Qzc17 Qz5ea.
Import Qz5 Qz3 Qz7e Qz19d Qz191 Qz5f9 Qz2f5 Qz5da Qz5fa Qz5f8 Qz634 Qz630 Qz5f5 Qz3a5 Qz4b8 Qz1 Qz40a Qz5d9 Qz5db ProtectedGlobal Qz6b7 Qz5f6 Qz2f4.
Import Qz99a Qz99b Qz99c Qz46c Qz5f2 Qz9b3 Qz8c Qz1a2 Qz7 Qz51 Qz7f Qz17.
Import Qz1a3 Qz516 Qz46b Qz9b4 Qz9bf Qz9c8 Qz4da Qz4d9 Qz4bf Qz4be Qz1d Qz19b Qz162 Qz4b Qz31f Qz316.
Import SourceSemantics.
Import Qz2ff Qz22 Qz43a Qz9cc Qz6b5 Qz6af Qz6b1 Qz6b0 Qz183 Qz655 Qz431 Qz1d Qz973.
Import Qz9b5 Qz9c3 Qz681.
Import Qz9c4.
Import Qz437 Qzdb Qz1 Qz63 Qz7f Qz46 Qz436 Qz9e5.
Import Qz9ed Qzca7 Qz5eb Qz5ea Qz9e6 Qz99b Qz46b Qz9e2 Qz46c Qz2a0.
Import alignment.
Import Qz1701 Qz160c Qz160d Qz160b Qz1702 Qz1bf Qzca7 Qzca8.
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
reached Qz1d.entry_call start initialized_attempt_tail st ->FLOOKUP(globals st)(strlit "ts")=Some(ValWord(n2w 0)).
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
assert(E:reached Qz1d.entry_call start(function_body guestFn_state_init)(set_locals ls(dec_clock pre))).
{ eapply reached_child;[eapply reached_child;[exact P|rewrite initialize_then_tail_shape;apply seq_left_run]|].
apply called_run with (rt:=sh);exists vs;auto. }
exact(state_init_tx_zero _ _ _ Run).
Qed.
End Qz1ba8.

Module Qz1ba9.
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
Import Qz5 Qz3 Qz1 Qz3c Qz63 Qz17 Qz51 Qz52 Qz3e Qz39b Qz4b Qz2f9 Qz4c Qz46 Qz15d Qz3a7 Qz5f7 Qz70 Qz159 Qz4d.
Import Qz7e Qz19d Qz1c8 Qz634 Qz63a Qz5f5 Qz638 Qz60f Qz5f2 Qz1d.
Import Qz63c Qz63b Qz5f6.
Import Qz1a3 Qz63d Qz650 Qz651 Qz64b Qz5c4 Qz161 Qz186 Qz17c Qz162.
Import Qz652 Qz654 Qz653 Qz50.
Import Qz655 Qz525 Qz5e0 Qz40a.
Import Qz5c6 Qz5c5 Qz562.
Import alignment.
Import Qz656 Qz356.
Import Qz5d0.
Import Qz658 Qz52c Qz5ce.
Import Qz65e Qz65d.
Import Qz65f Qz664.
Import Qz665 Qz67d Qz67b Qz67a.
Import Qz67e Qz15c Qz66d.
Import Qz67f Qz157 Qz538 Qz15a Qz53e Qz577 Qz59c Qz560 Qz54c Qz598 Qz535.
Import Qz680 Qz681 Qz69c Qz69a Qz68e Qz696.
Import Qz69d Qz684 Qz5d1 Qz685 Qz69e.
Import Qz6af Qz183.
Import Qz6b0.
Import Qz2a0 Qz6b1 Qz6ad Qz6ae.
Import Qz6b2 Qz6b3 Qz6b4 Qz657.
Import Qz6b5 Qz682 Qzdb.
Import Qz9c9 Qz9ca.
Import Qz9cb Qz248 Qz2c8 Qz9b2 Qz321 Qz400 Qz5f Qz72.
Import Qz9cd Qz9e5 Qz9cc Qz436 Qz2ff.
Import Qz9e6 Qzc17 Qz5ea.
Import Qz5 Qz3 Qz7e Qz19d Qz191 Qz5f9 Qz2f5 Qz5da Qz5fa Qz5f8 Qz634 Qz630 Qz5f5 Qz3a5 Qz4b8 Qz1 Qz40a Qz5d9 Qz5db ProtectedGlobal Qz6b7 Qz5f6 Qz2f4.
Import Qz99a Qz99b Qz99c Qz46c Qz5f2 Qz9b3 Qz8c Qz1a2 Qz7 Qz51 Qz7f Qz17.
Import Qz1a3 Qz516 Qz46b Qz9b4 Qz9bf Qz9c8 Qz4da Qz4d9 Qz4bf Qz4be Qz1d Qz19b Qz162 Qz4b Qz31f Qz316.
Import SourceSemantics.
Import Qz2ff Qz22 Qz43a Qz9cc Qz6b5 Qz6af Qz6b1 Qz6b0 Qz183 Qz655 Qz431 Qz1d Qz973.
Import Qz9b5 Qz9c3 Qz681.
Import Qz9c4.
Import Qz437 Qzdb Qz1 Qz63 Qz7f Qz46 Qz436 Qz9e5.
Import Qz9ed Qzca7 Qz5eb Qz5ea Qz9e6 Qz99b Qz46b Qz9e2 Qz46c Qz2a0.
Import alignment.
Import Qz1701 Qz160c Qz160d Qz160b Qz1702 Qz1bf Qzca7 Qzca8.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.
Import Qz1ba7 Qz1ba8 Qzced Qzd57 Qzd59 Qz9ec Qz1502 Qzdfe.
Theorem initialized_dispatch_key_order input ctxt s0 k s bs tx:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1d.entry_call start frame_dispatch_call s ->FLOOKUP(globals s)(strlit "bs")=Some(ValWord bs) ->
FLOOKUP(globals s)(strlit "ts")=Some(ValWord tx) ->w2n bs+80<=w2n tx ->w2n bs<=w2n heap_limit ->storage_key_order bs tx.
Proof.
intros D start Site Bs Ts Fit Limit.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions (set_structs ctxt(sourceInitialState input)) guestAst s0 D)|exact(Qz22.declaration_domain guestAst (set_structs ctxt(sourceInitialState input)) s0 D)]).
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
End Qz1ba9.

Module Qz1baa.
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
Import Qz5 Qz3 Qz1 Qz3c Qz63 Qz17 Qz51 Qz52 Qz3e Qz39b Qz4b Qz2f9 Qz4c Qz46 Qz15d Qz3a7 Qz5f7 Qz70 Qz159 Qz4d.
Import Qz7e Qz19d Qz1c8 Qz634 Qz63a Qz5f5 Qz638 Qz60f Qz5f2 Qz1d.
Import Qz63c Qz63b Qz5f6.
Import Qz1a3 Qz63d Qz650 Qz651 Qz64b Qz5c4 Qz161 Qz186 Qz17c Qz162.
Import Qz652 Qz654 Qz653 Qz50.
Import Qz655 Qz525 Qz5e0 Qz40a.
Import Qz5c6 Qz5c5 Qz562.
Import alignment.
Import Qz656 Qz356.
Import Qz5d0.
Import Qz658 Qz52c Qz5ce.
Import Qz65e Qz65d.
Import Qz65f Qz664.
Import Qz665 Qz67d Qz67b Qz67a.
Import Qz67e Qz15c Qz66d.
Import Qz67f Qz157 Qz538 Qz15a Qz53e Qz577 Qz59c Qz560 Qz54c Qz598 Qz535.
Import Qz680 Qz681 Qz69c Qz69a Qz68e Qz696.
Import Qz69d Qz684 Qz5d1 Qz685 Qz69e.
Import Qz6af Qz183.
Import Qz6b0.
Import Qz2a0 Qz6b1 Qz6ad Qz6ae.
Import Qz6b2 Qz6b3 Qz6b4 Qz657.
Import Qz6b5 Qz682 Qzdb.
Import Qz9c9 Qz9ca.
Import Qz9cb Qz248 Qz2c8 Qz9b2 Qz321 Qz400 Qz5f Qz72.
Import Qz9cd Qz9e5 Qz9cc Qz436 Qz2ff.
Import Qz9e6 Qzc17 Qz5ea.
Import Qz5 Qz3 Qz7e Qz19d Qz191 Qz5f9 Qz2f5 Qz5da Qz5fa Qz5f8 Qz634 Qz630 Qz5f5 Qz3a5 Qz4b8 Qz1 Qz40a Qz5d9 Qz5db ProtectedGlobal Qz6b7 Qz5f6 Qz2f4.
Import Qz99a Qz99b Qz99c Qz46c Qz5f2 Qz9b3 Qz8c Qz1a2 Qz7 Qz51 Qz7f Qz17.
Import Qz1a3 Qz516 Qz46b Qz9b4 Qz9bf Qz9c8 Qz4da Qz4d9 Qz4bf Qz4be Qz1d Qz19b Qz162 Qz4b Qz31f Qz316.
Import SourceSemantics.
Import Qz2ff Qz22 Qz43a Qz9cc Qz6b5 Qz6af Qz6b1 Qz6b0 Qz183 Qz655 Qz431 Qz1d Qz973.
Import Qz9b5 Qz9c3 Qz681.
Import Qz9c4.
Import Qz437 Qzdb Qz1 Qz63 Qz7f Qz46 Qz436 Qz9e5.
Import Qz9ed Qzca7 Qz5eb Qz5ea Qz9e6 Qz99b Qz46b Qz9e2 Qz46c Qz2a0.
Import alignment.
Import Qz1701 Qz160c Qz160d Qz160b Qz1702 Qz1bf Qzca7 Qzca8.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.
Import Qzced.
Theorem initialized_dispatch_storage_key input ctxt s0 k s p u:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1d.entry_call start frame_dispatch_call s ->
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
End Qz1baa.

Module Qz1bab.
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
Local Opaque evaluate guest_table guestAst.
Import Qzd6b.
Import Qzf00 Qz1bf Qzedd Qzed6 Qze5 Qz46 Qz2ff Qz45a Qz1c2 Qz1c5 Qz457 Qz3c Qzf01 Qz51 Qz90 Qzed7.
Import Parameters.
Import Qzf38 Qzf3a Qzf36 Qzf41 Qzf3f Qzf2b Qzef9 Qzd6c.
Import Qzf43 Qz1c6 Qzd8a Qzf Qzf4f Qzf25 Qzed6 Qzf23 Qzf4e Qzf1e.
Import Qz34f Qz1ace.
Import Qz1b96 Qz1b97 Qz1b99 Qz1b9a Qz1b98 Qz455 Qzf4d Qz34d Qz45b.
Import Qz1b9b.
Import SourceSemantics.
Import Qz1b9f Qz1702 Qzca8 Qz437 Qz22 Qz5ea.
Import Qz1ba0 Qz1ba6 Qz1ba9 Qz1703 Qz1baa.
Definition after_tload_bytes:=List.filter(fun i=>negb(N.eqb(N.of_nat i)92))after_arithmetic_bytes.




Theorem initialized_tload_warm input ctxt s0 k s t op bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1d.entry_call start frame_dispatch_call s ->w2n op=92 ->
eval s frame_opcode_fetch=Some(ValWord(w2w (op:word 8))) ->active_warm_driver bs pl rows n bo arr tx log builder msg fence first s ->
evaluate(frame_dispatch_call,s)=(None,t) ->active_warm_driver bs pl rows n bo arr tx log builder msg fence first t.
Proof.
intros D start Site In Fetch (ev & rec & a & b & Fr & Lo & Gap & L) Call.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions (set_structs ctxt(sourceInitialState input)) guestAst s0 D)|exact(Qz22.declaration_domain guestAst (set_structs ctxt(sourceInitialState input)) s0 D)]).
destruct(initialized_dispatch_after_evm_key input ctxt s0 k s D Site)as(block & key & Al & B & K & Space).
pose proof(proj1(proj2 L))as(hp & old & fresh & warm & Ptr & A & Limit & BsF & TxF & Mf & Top & First & Bs & Ts & _).
rewrite Bs in B;injection B as <-.
pose proof(initialized_dispatch_key_order input ctxt s0 k s bs tx D Site Bs Ts BsF ltac:(lia))as Ord.
assert(Op:w2w op=(n2w 92:word 64))by(unfold w2w;now rewrite In).
rewrite Op in Fetch.
exists ev,rec,a,b;refine(conj Fr(conj Lo(conj Gap _))).
exact(tload_dispatch_frame start s ev rec bs pl rows n bo arr tx log builder msg fence first a b M Site Fr Ord (fun q u=>initialized_dispatch_storage_key input ctxt s0 k s q u D Site) key K ltac:(lia) t _ tload_dispatch_checked Fetch Lo Gap L Call).
Qed.
End Qz1bab.

Module Qz1bac.
Import Qz6b3 Qz6b5.
Import alignment.
Import Qzd63 Qz6af Qz9ec.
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
Import Qzc2f.
Import Qzd5e Qzc30 Qz9fd Qzced Qzcda Qzd5f Qzd54 Qzd57.
Import Qzc2d Qz889 Qzd60 Qz5c4 Qz9f7.
Import Qz67b Qzd66 Qz6b3 Qzd6c Qzd6b Qzdea Qzdf9 Qz9ec Qza4 Qz9f2.
Import Qz1915.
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
End Qz1bac.

Module Qz1bad.
Import Qzdfc Qze90 Qzd6b.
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
Import Qzde6 Qz43d Qz31f Qz31a Qz319 Qz1ad Qzc77 Qzd0d Qzd19 Qz9e3 Qz9b7 Qzd18.
Import alignment.
Import Qzde7.
Import Qze64 Qzdfa Qzcfa.
Import Qzd77.
Import Qze92 Qzdfc Qzd0d Qzd19 Qzea3 Qz6de Qz4c6.
Import Qzea8 Qzeff Qze5 Qz843 Qzf17 Qzf16 Qzf18 Qzf19.
Import Qzdfe Qzdf9 Qza4 Qzd6c Qz67b Qzf1a Qzefc Qze1d Qze55 Qzf0a.
Import Qz1915.
Import Qz1bac.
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
Import Qzf1e Qzf23 Qzedb Qzef9 Qzd8a Qz2b2 Qzef8 Qz1ace.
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
End Qz1bad.

Module Qz1bae.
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
Import Qzdef Qzd6b Qzd77 Qzde9 Qz17 Qz2f5 ProtectedGlobal Qz2b7 Qz162 Qz4b Qz1a3.
Import Qze5f Qz2d9.
Import Qz7f Qz1a8 Qz4fa Qzed3 Qz4f4 Qz4eb Qzdb Qz46.
Import Qzed4 Qzed6 Qzdff Qz1a2 Qz461 Qz31f Qzdf8 Qzdfe Qz45b Qz2ff Qz106 Qze2 Qz19d.
Import Qzed7 Qzed8 Qz2df Qz2b2 Qz1bf Qzed2 Qz10 Qzc Qz45f Qz51.
Import Qzede Qzedf Qzedb Qzedd.
Local Opaque guest_table guestAst evaluate dispatcher.
Import Qzf00 Qz50e.
Import Qzf1e Qzf1f Qzf22 Qzef9.
Import Qzf23 Qz1b9e Qz5ea Qz45e Qz1919 Qz1ace Qzf25.
Import Qz1bad Qz12f1 Qz6b0 Qz1b9f Qz2f9 Qz1a4 Qz1918 Qz6b5 Qz6b3 Qzc30.
Definition ancestor_boundary f:=stack_effect f || bool_decide(f=strlit "track_ancestor_access").
Definition ancestor_dispatch_check op:=opcode_effect_check ancestor_boundary 5 op.
Example ancestor_byte_checked:ancestor_dispatch_check(n2w 64)=true.
Proof. vm_compute;reflexivity. Qed.
Section AncestorDispatch.
Context {F:Type}.
Variables start s:state 64 F.
Variables ev rec bs pl rows n bo arr tx log:word 64.
Variable builder:Qzd62.builder_region.
Variables msg fence first:word 64.
Variables a b:Qz9fd.table_instance.
Let P:=fun x:state 64 F=>linked_frame_state x ev rec bs pl rows n bo arr tx log builder msg fence first a b.

Hypothesis M:mapped start.
Hypothesis Root:reached Qz1d.entry_call start frame_dispatch_call s.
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
Import Qz1d Qz3 Qz5 Qz17 Qze5 Qz46 Qz2b2 Qzdb Qz9e0 Qz9df Qz9e1 Qzd8a Qz322 Qz2a3 Qz7e Qz19d Qz1a3 Qz9d3 Qz1c6 Qz1c5 Qz2c4 Qzc Qz10 Qzf Qz4ab Qz2e4 Qzd8c Qz94f Qz50 Qz2a0 Qz8c Qz1a2 Qz1.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Qzd6b.
Import Qzf00 Qz1bf Qzedd Qzed6 Qze5 Qz46 Qz2ff Qz45a Qz1c2 Qz1c5 Qz457 Qz3c Qzf01 Qz51 Qz90 Qzed7.
Import Parameters.
Import Qzf38 Qzf3a Qzf36 Qzf41 Qzf3f Qzf2b Qzef9 Qzd6c.
Import Qzf43 Qz1c6 Qzd8a Qzf Qzf4f Qzf25 Qzed6 Qzf23 Qzf4e Qzf1e.
Import Qz34f Qz1ace.
Import Qz1b96 Qz1b97 Qz1b99 Qz1b9a Qz1b98 Qz455 Qzf4d Qz34d Qz45b.
Import Qz1b9b.
Import SourceSemantics.
Import Qz1b9f Qz1702 Qzca8 Qz437 Qz22 Qz5ea.
Import Qz1ba0 Qz1ba6 Qz1ba9 Qz1703 Qz1baa.
Definition byte_startup_obligations (bytes:list nat) {F}(start:state 64 F):Prop:=
forall x y,reached Qz1d.entry_call start process_launch_tail x ->evaluate(start_call,x)=(None,y) ->
exists bs pl rows n bo arr tx log builder msg fence first,
let live:=active_warm_driver bs pl rows n bo arr tx log builder msg fence first in
live y /\ forall head,reached Qz1d.entry_call start driver head ->state_frame head=state_frame y ->
(forall s ep,reached driver head frame_finish_select s ->has_word s(strlit "done")(n2w 1) ->live s ->
evaluate(epilogue_call,s)=(None,ep) ->~unchanged_epilogue_entry s ->live ep) /\
(forall en r z,reached driver head finish_body en ->live en ->
evaluate(finish_body,en)=(r,z) ->finish_or_error r ->live z) /\
(forall s t(op:word 8),reached driver head frame_dispatch_call s ->eval s frame_opcode_fetch=Some(ValWord(w2w op)) ->
List.In(N.to_nat(w2n op))bytes ->~warm_dispatch_case s op ->
evaluate(frame_dispatch_call,s)=(None,t) ->live s ->live t).
Definition without_byte(bytes:list nat)(done:N):=List.filter(fun i=>negb(N.eqb(N.of_nat i)done))bytes.
End Qz1baf.

Module Qz1bb0.
Import Base.
Import words.
Import panSem panProps.
Import ffi.
Import Ast GasLimit.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Submission.
Import Qz17 Qz1d Qz3 Qz5 Qz7e Qz22 Qz81 Qz82 Qze8 Qz869 Qz2f3 Qz8cd Qz10d5 Qz103b Qze5e Qz861 Qz93a Qz81a Qze9 Qz860 Qz82a Qz823.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Qz139e Qz12f3 Qz12f6 Qz12dd Qzcdb.
Import Qz1b94.

Import Qz1ba0.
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
Import Qzf38 Qzf3a Qzf1e Qzf23 Qzf36 Qzf41 Qzf3f Qzf2b Qzef9 Qzd6c.
Import Qzf42.
Import Qz320 Qz46b Qz34f Qz5f2 Qzf43.
Import Qzf44.
Import Qz31f Qz2f4 Qz4be Qz4d1 Qzf45 Qz34d Qz34e Qzf46 Qz516.
Import Qzf47 Qzf48 Qzefc Qze5e.
Import Qz455 Qz1c1 Qz1c2.
Import Qzf4e Qzf4b Qz65a Qz659 Qz5f7 Qzf4c Qz2f5 Qz352.
Import Qz13a2 Qz48c Qz44f Qz1c8 Qzdf8 Qzf4d.
Import SourceSemantics.
Import Qzf4d Qz865 Qz869 Qz442 Qz22 Qz437 Qz60f.
Local Opaque guestAst.


Import Qz1bab.
Import Qz1bae Qz1baf Qz22 Qz437 Qzca8 Qz17.
Definition after_ancestor_bytes:=without_byte after_tload_bytes 64.
End Qz1bb0.

Module Qz1bb1.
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
Import Qzdef Qzd6b Qzd77 Qzde9 Qz17 Qz2f5 ProtectedGlobal Qz2b7 Qz162 Qz4b Qz1a3.
Import Qze5f Qz2d9.
Import Qz7f Qz1a8 Qz4fa Qzed3 Qz4f4 Qz4eb Qzdb Qz46.
Import Qzed4 Qzed6 Qzdff Qz1a2 Qz461 Qz31f Qzdf8 Qzdfe Qz45b Qz2ff Qz106 Qze2 Qz19d.
Import Qzed7 Qzed8 Qz2df Qz2b2 Qz1bf Qzed2 Qz10 Qzc Qz45f Qz51.
Import Qzede Qzedf Qzedb Qzedd.
Local Opaque guest_table guestAst evaluate dispatcher.
Import Qzf00 Qz50e.
Import Qzf1e Qzf1f Qzf22 Qzef9.
Import Qzf23 Qz1b9e Qz5ea Qz45e Qz1919 Qz1ace Qzf25.
Import Qz1b9f Qz45 Qz1918.
Definition trap_boundary f:=division_boundary f || bool_decide(f=strlit "trap_with").
Definition trap_dispatch_check op:=opcode_effect_check trap_boundary 5 op.
Section TrapDispatch.
Context {F:Type}.
Variables start s:state 64 F.
Variables ev rec bs pl rows n bo arr tx log:word 64.
Variable builder:Qzd62.builder_region.
Variables msg fence first:word 64.
Variables a b:Qz9fd.table_instance.
Let P:=fun x:state 64 F=>linked_frame_state x ev rec bs pl rows n bo arr tx log builder msg fence first a b.
Hypothesis M:mapped start.
Hypothesis Root:reached Qz1d.entry_call start frame_dispatch_call s.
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
End Qz1bb1.

Module Qz1bb2.
Import Base.
Import words.
Import panSem panProps.
Import ffi.
Import Ast GasLimit.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Submission.
Import Qz17 Qz1d Qz3 Qz5 Qz7e Qz22 Qz81 Qz82 Qze8 Qz869 Qz2f3 Qz8cd Qz10d5 Qz103b Qze5e Qz861 Qz93a Qz81a Qze9 Qz860 Qz82a Qz823.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Qz139e Qz12f3 Qz12f6 Qz12dd Qzcdb.
Import Qz1b94.

Import Qz1ba0.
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
Import Qzf38 Qzf3a Qzf1e Qzf23 Qzf36 Qzf41 Qzf3f Qzf2b Qzef9 Qzd6c.
Import Qzf42.
Import Qz320 Qz46b Qz34f Qz5f2 Qzf43.
Import Qzf44.
Import Qz31f Qz2f4 Qz4be Qz4d1 Qzf45 Qz34d Qz34e Qzf46 Qz516.
Import Qzf47 Qzf48 Qzefc Qze5e.
Import Qz455 Qz1c1 Qz1c2.
Import Qzf4e Qzf4b Qz65a Qz659 Qz5f7 Qzf4c Qz2f5 Qz352.
Import Qz13a2 Qz48c Qz44f Qz1c8 Qzdf8 Qzf4d.
Import SourceSemantics.
Import Qzf4d Qz865 Qz869 Qz442 Qz22 Qz437 Qz60f.
Local Opaque guestAst.


Import Qz1bab.
Import Qz1bae Qz1baf Qz22 Qz437 Qzca8 Qz17.
Import Qz1bb0 Qz1bb1 Qz1702.
Definition after_blob_bytes:=without_byte after_ancestor_bytes 74.
End Qz1bb2.

Module Qz1bb3.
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
Import Qz5 Qz3 Qz7e Qz19d Qz659 Qz9de Qz3ff Qz19e Qz5f7.
Import alignment.
Import Qz16c6 Qz16c9 Qz3ae Qzbe7 Qz5f Qz6a2 Qz3fc Qz3fa Qz39b.
Import Qz16cb Qz19f Qzca5 Qz19e Qz659 Qz9de.
Import Qz1d Qz7e Qz2f4 Qz431 Qz17 Qz5e2 Qz436 Qz435 Qz400 Qz43a Qz434 Qz432 Qz16cd Qz1012 Qz16ce Qz4be Qz4bf Qz1 Qz5 Qz3 Qz63 Qz4b Qz2f9 Qz8c Qz2ff.
Import Qz7 Qz5eb Qz891 Qz29d Qzfdc Qz40a Qz78e Qz5dc Qz5db Qz316 Qz22 Qz437 Qz2f5 Qz19d Qz1a3 Qz51 Qz3a5 Qz31c.
Import Qz10b9 Qz16cf Qz62f Qz60f Qzfd7 Qz162 ProtectedGlobal Qz99b.
Import Qzccb Qz320 Qz2fe Qz196.

Import Qz16d3 Qzcb7 Qzcb5 Qz4e8 Qzccc Qz31f Qz46b.
Import Qz16d4 Qzcca Qz5ea Qzcb0 Qz46.
Import Qz16d0 Qz16d6 Qz16d5 Qz16d7.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Qz13a9 Qz16d3 Qzcca Qz16d4 Qz16d2.
Definition add_path:=[seq_second;binding_tail;declaration_tail;seq_second;declaration_tail;seq_second;seq_second;seq_second].
Example add_path_checked:unique_route add_path(product_tail_mark 10)(function_body guestFn_u256_addmod)(product_tail 10) /\branch_slot_route(strlit "m")add_path(function_body guestFn_u256_addmod)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem add_reached_modulus {F}(start s:state 64 F):
code start=guest_table ->reached Qz1d.entry_call start(product_tail 10)s ->divisor_nonzero s(strlit "m").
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
Example four_division_sites:guest_sites division_invocation Qz1d.entry_call=[packed_call_site;product_tail 10;product_tail 4;product_tail 16].
Proof. vm_compute;reflexivity. Qed.
Theorem initialized_digit_operands {F}(start u:state 64 F):code start=guest_table ->
reached Qz1d.entry_call start(digits_body false)u ->exists m,has_word u(strlit "m")m /\w2n m<=16 /\divisor_nonzero u(strlit "d").
Proof.
intros C R;destruct(digits_body_origin false)as(Mark & _ & Decls & Parents & _).
destruct(reached_incoming (digits_body_mark false)(fun _=>false)(fun f=>bool_decide(f=digits_callee false)) Decls Parents Qz1d.entry_call start u _ C eq_refl eq_refl R Mark)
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
End Qz1bb3.

Module Qz1bb4.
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
Import Qz5 Qz3 Qz7e Qz19d Qz659 Qz9de Qz3ff Qz19e Qz5f7.
Import alignment.
Import Qz16c6 Qz16c9 Qz3ae Qzbe7 Qz5f Qz6a2 Qz3fc Qz3fa Qz39b.
Import Qz16cb Qz19f Qzca5 Qz19e Qz659 Qz9de.
Import Qz1d Qz7e Qz2f4 Qz431 Qz17 Qz5e2 Qz436 Qz435 Qz400 Qz43a Qz434 Qz432 Qz16cd Qz1012 Qz16ce Qz4be Qz4bf Qz1 Qz5 Qz3 Qz63 Qz4b Qz2f9 Qz8c Qz2ff.
Import Qz7 Qz5eb Qz891 Qz29d Qzfdc Qz40a Qz78e Qz5dc Qz5db Qz316 Qz22 Qz437 Qz2f5 Qz19d Qz1a3 Qz51 Qz3a5 Qz31c.
Import Qz10b9 Qz16cf Qz62f Qz60f Qzfd7 Qz162 ProtectedGlobal Qz99b.
Import Qzccb Qz320 Qz2fe Qz196.

Import Qz16d3 Qzcb7 Qzcb5 Qz4e8 Qzccc Qz31f Qz46b.
Import Qz16d4 Qzcca Qz5ea Qzcb0 Qz46.
Import Qz16d0 Qz16d6 Qz16d5 Qz16d7.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Qz16d8 Qz16d9 Qz1bb3 Qz1b9c Qz5ea Qz2fe Qzcb6 Qzcb5.

Definition add_store de dv:=add_mark add_high_one(panLang.Store de dv)||add_mark add_high_zero(panLang.Store de dv).
Example add_body_checked:effect_body loop_control add_store(returning_tree product_writer 12)(function_body guestFn_u256_addmod)=true.
Proof. vm_compute;reflexivity. Qed.
Example high_add_sites k:guest_sites(add_mark(if k:bool then add_high_one else add_high_zero))Qz1d.entry_call=[add_site_body(if k then add_high_one else add_high_zero)].
Proof. destruct k;vm_compute;reflexivity. Qed.
Lemma add_high_word {F} k(start s t:state 64 F)ws addr r:
let site:=add_site_body(if k:bool then add_high_one else add_high_zero)in
code start=guest_table ->reached Qz1d.entry_call start site s ->FLOOKUP(globals s)workspace_key=Some(ValWord ws) ->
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
End Qz1bb4.

Module Qz1bb5.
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
Import Qz5 Qz3 Qz7e Qz19d Qz659 Qz9de Qz3ff Qz19e Qz5f7.
Import alignment.
Import Qz16c6 Qz16c9 Qz3ae Qzbe7 Qz5f Qz6a2 Qz3fc Qz3fa Qz39b.
Import Qz16cb Qz19f Qzca5 Qz19e Qz659 Qz9de.
Import Qz1d Qz7e Qz2f4 Qz431 Qz17 Qz5e2 Qz436 Qz435 Qz400 Qz43a Qz434 Qz432 Qz16cd Qz1012 Qz16ce Qz4be Qz4bf Qz1 Qz5 Qz3 Qz63 Qz4b Qz2f9 Qz8c Qz2ff.
Import Qz7 Qz5eb Qz891 Qz29d Qzfdc Qz40a Qz78e Qz5dc Qz5db Qz316 Qz22 Qz437 Qz2f5 Qz19d Qz1a3 Qz51 Qz3a5 Qz31c.
Import Qz10b9 Qz16cf Qz62f Qz60f Qzfd7 Qz162 ProtectedGlobal Qz99b.
Import Qzccb Qz320 Qz2fe Qz196.

Import Qz16d3 Qzcb7 Qzcb5 Qz4e8 Qzccc Qz31f Qz46b.
Import Qz16d4 Qzcca Qz5ea Qzcb0 Qz46.
Import Qz16d0 Qz16d6 Qz16d5 Qz16d7.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Qz16d8 Qz1bb4 Qz16d9 Qz1bb3 Qz1b9c Qz5ea Qz2fe Qzcb6 Qzcb5.
Theorem global_division_count {F}(en u:state 64 F):code en=guest_table ->
reached Qz1d.entry_call en Qz2fe.scan_body u ->exists buf m,has_word u(strlit "u")buf /\has_word u(strlit "m")m /\w2n m<=16.
Proof.
intros C R;destruct(digits_body_origin false)as(Mark & _ & Decls & Parents & _).
destruct(reached_incoming (digits_body_mark false)(fun _=>false)(fun f=>bool_decide(f=digits_callee false)) Decls Parents _ en u _ C
(ltac:(reflexivity):excludes_site(disallowed_parent(digits_body_mark false)(fun _=>false))(fun _=>true)Qz1d.entry_call=true) ltac:(reflexivity) R Mark)
as(p & st & At & _ & [Bad|(f & args & ls & rt & Name & Call & (vs & Args & Lookup & _) & ->)]);[discriminate Bad|].
apply bool_decide_spec in Name;subst f.
destruct digit_counts_checked as(All & Root);pose proof(excluded_reach _ _ All Qz1d.entry_call _ _ _ C ltac:(reflexivity) At)as Good.
assert(Count:supported_digit_count args=true).
{ destruct p;cbn[calls_here]in Call;try contradiction;destruct Call as[-> ->];
change(negb(supported_digit_count args)=false)in Good;now apply negb_false_iff in Good. }
destruct(supported_digit_arguments st args vs Count Args)as(inp & m & d & -> & Cap).
assert(Fn:FLOOKUP guest_table(strlit "digits_divmod")=Some(scan_params,(Qz2fe.scan_body,Comb[One;One;One;One])))by(vm_compute;reflexivity).
rewrite(path_code _ _ C _ _ At)in Lookup.
destruct(digit_input_lookup _ _ _ _ _ _ _ _ Fn Lookup)as(buf & U & L).
exists buf,m;exact(conj U(conj L Cap)).
Qed.
Local Abbreviation add_body:=(function_body guestFn_u256_addmod).
Theorem reached_addmod_word {F}(start en z:state 64 F) ws a rv:
mapped start ->reached Qz1d.entry_call start add_body en ->
FLOOKUP(globals en)workspace_key=Some(ValWord ws) ->w2n ws+640<=w2n a ->
evaluate(add_body,en)=(Some(panSem.Return rv),z) ->memory z a=memory en a.
Proof.
intros M Root W Bound Run;pose proof(path_mapped _ _ _ _ M Root)as Me.
assert(Visit:forall p u,reached add_body en p u ->reached Qz1d.entry_call start p u)by(intros;eapply reached_trans;eassumption).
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
End Qz1bb5.

Module Qz1bb6.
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
Import Qzdef Qzd6b Qzd77 Qzde9 Qz17 Qz2f5 ProtectedGlobal Qz2b7 Qz162 Qz4b Qz1a3.
Import Qze5f Qz2d9.
Import Qz7f Qz1a8 Qz4fa Qzed3 Qz4f4 Qz4eb Qzdb Qz46.
Import Qzed4 Qzed6 Qzdff Qz1a2 Qz461 Qz31f Qzdf8 Qzdfe Qz45b Qz2ff Qz106 Qze2 Qz19d.
Import Qzed7 Qzed8 Qz2df Qz2b2 Qz1bf Qzed2 Qz10 Qzc Qz45f Qz51.
Import Qzede Qzedf Qzedb Qzedd.
Local Opaque guest_table guestAst evaluate dispatcher.
Import Qzf00 Qz50e.
Import Qzf1e Qzf1f Qzf22 Qzef9.
Import Qzf23 Qz1b9e Qz5ea Qz45e Qz1919 Qz1ace Qzf25.
Import Qz1b9f Qz45 Qz1918.
Import Qz1bb5.
Import Qz1b9d.
Definition addmod_boundary f:=stack_effect f || bool_decide(f=strlit "u256_addmod").
Definition addmod_dispatch_check op:=opcode_effect_check addmod_boundary 5 op.
Section AddmodDispatch.
Context {F:Type}.
Variables start s:state 64 F.
Variables ev rec bs pl rows n bo arr tx log:word 64.
Variable builder:Qzd62.builder_region.
Variables msg fence first:word 64.
Variables a b:Qz9fd.table_instance.
Let P:=fun x:state 64 F=>linked_frame_state x ev rec bs pl rows n bo arr tx log builder msg fence first a b.
Hypothesis M:mapped start.
Hypothesis Root:reached Qz1d.entry_call start frame_dispatch_call s.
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
End Qz1bb6.

Module Qz1bb7.
Import Base.
Import words.
Import panSem panProps.
Import ffi.
Import Ast GasLimit.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Submission.
Import Qz17 Qz1d Qz3 Qz5 Qz7e Qz22 Qz81 Qz82 Qze8 Qz869 Qz2f3 Qz8cd Qz10d5 Qz103b Qze5e Qz861 Qz93a Qz81a Qze9 Qz860 Qz82a Qz823.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Qz139e Qz12f3 Qz12f6 Qz12dd Qzcdb.
Import Qz1b94.

Import Qz1ba0.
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
Import Qzf38 Qzf3a Qzf1e Qzf23 Qzf36 Qzf41 Qzf3f Qzf2b Qzef9 Qzd6c.
Import Qzf42.
Import Qz320 Qz46b Qz34f Qz5f2 Qzf43.
Import Qzf44.
Import Qz31f Qz2f4 Qz4be Qz4d1 Qzf45 Qz34d Qz34e Qzf46 Qz516.
Import Qzf47 Qzf48 Qzefc Qze5e.
Import Qz455 Qz1c1 Qz1c2.
Import Qzf4e Qzf4b Qz65a Qz659 Qz5f7 Qzf4c Qz2f5 Qz352.
Import Qz13a2 Qz48c Qz44f Qz1c8 Qzdf8 Qzf4d.
Import SourceSemantics.
Import Qzf4d Qz865 Qz869 Qz442 Qz22 Qz437 Qz60f.
Local Opaque guestAst.


Import Qz1bab.
Import Qz1bae Qz1baf Qz22 Qz437 Qzca8 Qz17.
Import Qz1bb0 Qz1bb1 Qz1702.
Import Qz1bb2 Qz1bb6.
Definition after_addmod_bytes:=without_byte after_blob_bytes 8.
End Qz1bb7.

Module Qz1bb8.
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
Import Qz316 Qz317 Qz318.
Import Qz43b Qz31f Qz319 Qz31a.
Import Qz1a3 Qz43d Qz43e Qz440 Qz441 Qz346 Qz327 Qz323 Qz2f7 Qz2f9 Qz2f6 Qz2f5.
Import Qz442 Qz443 Qz447 Qz444 Qz31c Qz43c.
Import Qz19d Qz1c5 Qz1c6.
Import Qz611 Qz60f Qz5ef Qz5f2.
Import Qz62f Qz865 Qz869 Qz1a2 Qz3ad.
Import Qzf95.
Definition expansion_entry_observer(p:prog 64):=match p with Seq(If(Cmp _ (Var Local x)(panLang.Const _)) _ _) _=>bool_decide(x=strlit "expand_by")|_=>false end.
Example expansion_external:forallb(excluded_entry expansion_entry_observer arena_family)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Example expansion_after_entry:forallb(excluded_entry expansion_entry_observer init_only)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Theorem expansion_entry_arenas {F}(start u:state 64 F):mapped start ->base_addr start=n2w sourceBase ->
checked_live_saved_pairs start ->reached Qz1d.entry_call start expand_body u ->guest_arenas u.
Proof.
intros M B Saved Site;destruct(checked_pair_order _ M B (live_saved_pairs_sound _ (proj1 M) Saved)) as(Standalone & Pairs).
refine(paired_source_arena expansion_entry_observer start u expand_body 0 expansion_external expansion_after_entry eq_refl eq_refl _ _ _ M B Standalone Pairs eq_refl Site (N.le_0_l _)).
- vm_compute;reflexivity.
- destruct tag;reflexivity.
- intros tag tail;destruct tag;reflexivity.
Qed.
End Qz1bb8.

Module Qz1bb9.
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
Import Qz316.
Import asm.
Import Qz324 Qz1ad.
Import Qz325 Qz319.
Import Qz326.
Import Qz346 Qz347 Qz348.
Import Qz349 Qz31f Qz323.
Import Qz34b Qz2e Qz3c Qzdb.
Import Qz34c Qz196 Qz1a2.
Import Qz34d Qz7f.
Import Qz2f4.
Import Qz1bb8 Qzfa6 Qzf9f Qzf95 Qz2bf Qz1d.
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
code s=guest_table ->Qz7e.entry_call s f args b ls rt ->other_expansion_call f=true ->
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
reached Qz1d.entry_call start expand_body u ->bounded_request u.
Proof.
intros C Hit.
assert(Paths:forall p s,reached Qz1d.entry_call start p s ->
outside_expansion p=true \/exists body en,priced_expansion_body body /\reached Qz1d.entry_call start body en /\reached body en p s).
{ intros p s Site;induction Site as[|p s q t Site [Outside|(b & en & Price & At & Path)] Edge];[left;reflexivity| |].
- destruct(outside_expansion_step _ _ _ _ (path_code _ _ C _ _ Site) Edge Outside)as[H|H];[now left|right;exists q,t;split;[exact H|split;[eapply reached_child;eassumption|apply reached_root]]].
- right;exists b,en;split;[exact Price|split;[exact At|eapply reached_child;eassumption]]. }
destruct(Paths _ _ Hit)as[Bad|(b & en & (f & ps & sh & In & Fn) & At & Path)];[discriminate Bad|].
exact(cm_request_bound f ps b sh en u In Fn (path_code _ _ C _ _ At) Path).
Qed.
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
Import Qz3 Qz5 Qz1 Qz2bf Qz2a5 Qz2b8 Qz90 Qz9df Qzd89 Qz39b Qze5 Qz46 Qzdb Qzd8a Qzd8d Qz251 Qz2a3 Qz1bf Qz1c5 Qz7e Qz50.
Open Scope N_scope.
Import Parameters.
Import Qzdef Qzd6b Qzd77 Qzde9 Qz17 Qz2f5 ProtectedGlobal Qz2b7 Qz162 Qz4b Qz1a3.
Import Qze5f Qz2d9.
Import Qz7f Qz1a8 Qz4fa Qzed3 Qz4f4 Qz4eb Qzdb Qz46.
Import Qzed4 Qzed6 Qzdff Qz1a2 Qz461 Qz31f Qzdf8 Qzdfe Qz45b Qz2ff Qz106 Qze2 Qz19d.
Import Qzed7 Qzed8 Qz2df Qz2b2 Qz1bf Qzed2 Qz10 Qzc Qz45f Qz51.
Import Qzede Qzedf Qzedb Qzedd.
Local Opaque guest_table guestAst evaluate dispatcher.
Import Qzf00 Qz50e.
Import Qzf1e Qzf1f Qzf22 Qzef9.
Import Qzf23 Qz1b9e Qz5ea Qz45e Qz1919 Qz1ace Qzf25.
Import Qz1b9f Qz45 Qz1918.
Import asm.
Import Qz1bb1.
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
Variable builder:Qzd62.builder_region.
Variables msg fence first:word 64.
Variables a b:Qz9fd.table_instance.
Let P:=fun x:state 64 F=>linked_frame_state x ev rec bs pl rows n bo arr tx log builder msg fence first a b.
Hypothesis M:mapped start.
Hypothesis Root:reached Qz1d.entry_call start frame_dispatch_call s.
Hypothesis Fr:frame_record ev.
Variable ws:word 64.
Hypothesis Ws:FLOOKUP(globals s)workspace_key=Some(ValWord ws).
Hypothesis Fit:w2n ws+640<=w2n bs.

Hypothesis Grow:forall u z r,reached frame_dispatch_call s (function_body guestFn_extend_memory) u ->
~has_word u(strlit "expand_by")(n2w 0) ->P u ->evaluate(function_body guestFn_extend_memory,u)=(r,z) ->finish_or_error r ->P z.





End MemoryDispatch.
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
Import Qz3 Qz5 Qz1 Qz2bf Qz2a5 Qz2b8 Qz90 Qz9df Qzd89 Qz39b Qze5 Qz46 Qzdb Qzd8a Qzd8d Qz251 Qz2a3 Qz1bf Qz1c5 Qz7e Qz50.
Open Scope N_scope.
Import Parameters.
Import Qzdef Qzd6b Qzd77 Qzde9 Qz17 Qz2f5 ProtectedGlobal Qz2b7 Qz162 Qz4b Qz1a3.
Import Qze5f Qz2d9.
Import Qz7f Qz1a8 Qz4fa Qzed3 Qz4f4 Qz4eb Qzdb Qz46.
Import Qzed4 Qzed6 Qzdff Qz1a2 Qz461 Qz31f Qzdf8 Qzdfe Qz45b Qz2ff Qz106 Qze2 Qz19d.
Import Qzed7 Qzed8 Qz2df Qz2b2 Qz1bf Qzed2 Qz10 Qzc Qz45f Qz51.
Import Qzede Qzedf Qzedb Qzedd.
Local Opaque guest_table guestAst evaluate dispatcher.
Import Qzf00 Qz50e.
Import Qzf1e Qzf1f Qzf22 Qzef9.
Import Qzf23 Qz1b9e Qz5ea Qz45e Qz1919 Qz1ace Qzf25.
Import Qz1b9f Qz45 Qz1918.
Import asm.
Import Qz1bb1.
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
Import Qzdef Qzd6b Qzd77 Qzde9 Qz17 Qz2f5 ProtectedGlobal Qz2b7 Qz162 Qz4b Qz1a3.
Import Qze5f Qz2d9.
Import Qz7f Qz1a8 Qz4fa Qzed3 Qz4f4 Qz4eb Qzdb Qz46.
Import Qzed4 Qzed6 Qzdff Qz1a2 Qz461 Qz31f Qzdf8 Qzdfe Qz45b Qz2ff Qz106 Qze2 Qz19d.
Import Qzed7 Qzed8 Qz2df Qz2b2 Qz1bf Qzed2 Qz10 Qzc Qz45f Qz51.
Import Qzede Qzedf Qzedb Qzedd.
Local Opaque guest_table guestAst evaluate dispatcher.
Import Qzef8.
Import Qzf1e Qzf24 Qzf23 Qzef9.

Import Qz1bba Qz113c Qz5f Qz2b0 Qz843 Qz1bb1 Qz1918 Qz1b9f Qz45e Qz1ace.


Section GrowingDispatch.
Context {F:Type}.
Variables start s:state 64 F.
Variables ev rec bs pl rows n bo arr tx log:word 64.
Variable builder:Qzd62.builder_region.
Variables msg fence first:word 64.
Let P:=fun x:state 64 F=>exists a b,linked_frame_state x ev rec bs pl rows n bo arr tx log builder msg fence first a b.
Hypothesis M:mapped start.
Hypothesis Root:reached Qz1d.entry_call start frame_dispatch_call s.
Hypothesis Fr:frame_record ev.
Hypothesis Gap:w2n rec+104<=w2n ev.
Variable ws:word 64.
Hypothesis Ws:FLOOKUP(globals s)workspace_key=Some(ValWord ws).
Hypothesis Fit:w2n ws+640<=w2n bs.

Hypothesis Geometry:forall u,reached frame_dispatch_call s (function_body guestFn_extend_memory) u ->
~has_word u(strlit "expand_by")(n2w 0) ->P u ->
guest_arenas u /\Qz2b0.child_arena u rec /\placed_frame_buffer u ev /\
exists amount,has_word u(strlit "expand_by")amount /\w2n(load_table(memory u)ev 32)+w2n amount+1024<dimword 64.





End GrowingDispatch.
End Qz1bbb.

Module Qz1bbc.
Import Base.
Import words.
Import panSem panProps.
Import ffi.
Import Ast GasLimit.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Submission.
Import Qz17 Qz1d Qz3 Qz5 Qz7e Qz22 Qz81 Qz82 Qze8 Qz869 Qz2f3 Qz8cd Qz10d5 Qz103b Qze5e Qz861 Qz93a Qz81a Qze9 Qz860 Qz82a Qz823.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Qz139e Qz12f3 Qz12f6 Qz12dd Qzcdb.
Import Qz1b94.

Import Qz1ba0.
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
Import Qzf38 Qzf3a Qzf1e Qzf23 Qzf36 Qzf41 Qzf3f Qzf2b Qzef9 Qzd6c.
Import Qzf42.
Import Qz320 Qz46b Qz34f Qz5f2 Qzf43.
Import Qzf44.
Import Qz31f Qz2f4 Qz4be Qz4d1 Qzf45 Qz34d Qz34e Qzf46 Qz516.
Import Qzf47 Qzf48 Qzefc Qze5e.
Import Qz455 Qz1c1 Qz1c2.
Import Qzf4e Qzf4b Qz65a Qz659 Qz5f7 Qzf4c Qz2f5 Qz352.
Import Qz13a2 Qz48c Qz44f Qz1c8 Qzdf8 Qzf4d.
Import SourceSemantics.
Import Qzf4d Qz865 Qz869 Qz442 Qz22 Qz437 Qz60f.
Local Opaque guestAst.


Import Qz1bab.
Import Qz1bae Qz1baf Qz22 Qz437 Qzca8 Qz17.
Import Qz1bb0 Qz1bb1 Qz1702.
Import Qz1bb2 Qz1bb6.
Import Qz1bb7 Qz1bb8 Qz1bb9 Qz1bbb Qzf95 Qzf9f Qz113c Qz1bba Qz5f Qz2b0 Qz843.
Definition after_mload_bytes:=without_byte after_addmod_bytes 81.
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
Import Qz3 Qz5 Qz1 Qz2bf Qz2a5 Qz2b8 Qz90 Qz9df Qzd89 Qz39b Qze5 Qz46 Qzdb Qzd8a Qzd8d Qz251 Qz2a3 Qz1bf Qz1c5 Qz7e Qz50.
Open Scope N_scope.
Import Parameters.
Import Qzdef Qzd6b Qzd77 Qzde9 Qz17 Qz2f5 ProtectedGlobal Qz2b7 Qz162 Qz4b Qz1a3.
Import Qz464 Qz51 Qz52 Qz466 Qz461 Qz460 Qz45f Qz45b Qzdf8 Qzdfe Qz31f Qz2ff Qz19d.
Import Qzdff.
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
End Qz1bbd.

Module Qz1bbe.
Import Base.
Import words.
Import panSem panProps.
Import ffi.
Import Ast GasLimit.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Submission.
Import Qz17 Qz1d Qz3 Qz5 Qz7e Qz22 Qz81 Qz82 Qze8 Qz869 Qz2f3 Qz8cd Qz10d5 Qz103b Qze5e Qz861 Qz93a Qz81a Qze9 Qz860 Qz82a Qz823.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Qz139e Qz12f3 Qz12f6 Qz12dd Qzcdb.
Import Qz1b94.

Import Qz1ba0.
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
Import Qzf38 Qzf3a Qzf1e Qzf23 Qzf36 Qzf41 Qzf3f Qzf2b Qzef9 Qzd6c.
Import Qzf42.
Import Qz320 Qz46b Qz34f Qz5f2 Qzf43.
Import Qzf44.
Import Qz31f Qz2f4 Qz4be Qz4d1 Qzf45 Qz34d Qz34e Qzf46 Qz516.
Import Qzf47 Qzf48 Qzefc Qze5e.
Import Qz455 Qz1c1 Qz1c2.
Import Qzf4e Qzf4b Qz65a Qz659 Qz5f7 Qzf4c Qz2f5 Qz352.
Import Qz13a2 Qz48c Qz44f Qz1c8 Qzdf8 Qzf4d.
Import SourceSemantics.
Import Qzf4d Qz865 Qz869 Qz442 Qz22 Qz437 Qz60f.
Local Opaque guestAst.


Import Qz1bab.
Import Qz1bae Qz1baf Qz22 Qz437 Qzca8 Qz17.
Import Qz1bb0 Qz1bb1 Qz1702.
Import Qz1bb2 Qz1bb6.
Import Qzf95 Qz7f Qz46 Qz4c1 Qz4c5 Qz2f4 Qz2bf Qzd89 Qz31f Qzf23 Qzf1e Qzedb Qz4eb Qz843.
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
Import Qz3 Qz5 Qz1 Qz2bf Qz2a5 Qz2b8 Qz90 Qz9df Qzd89 Qz39b Qze5 Qz46 Qzdb Qzd8a Qzd8d Qz251 Qz2a3 Qz1bf Qz1c5 Qz7e Qz50.
Open Scope N_scope.
Import Parameters.
Import Qzdef Qzd6b Qzd77 Qzde9 Qz17 Qz2f5 ProtectedGlobal Qz2b7 Qz162 Qz4b Qz1a3.
Import Qze5f Qz2d9.
Import Qz7f Qz1a8 Qz4fa Qzed3 Qz4f4 Qz4eb Qzdb Qz46.
Import Qzed4 Qzed6 Qzdff Qz1a2 Qz461 Qz31f Qzdf8 Qzdfe Qz45b Qz2ff Qz106 Qze2 Qz19d.
Import Qzed7 Qzed8 Qz2df Qz2b2 Qz1bf Qzed2 Qz10 Qzc Qz45f Qz51.
Import Qzede Qzedf Qzedb Qzedd.
Local Opaque guest_table guestAst evaluate dispatcher.
Import Qzf00 Qz50e.
Import Qzf1e Qzf1f Qzf22 Qzef9.
Import Qzf23 Qz1b9e Qz5ea Qz45e Qz1919 Qz1ace Qzf25.
Import Qz1b9f Qz45 Qz1918.
Import asm.
Import Qz1bb1.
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
Import Qzdef Qzd6b Qzd77 Qzde9 Qz17 Qz2f5 ProtectedGlobal Qz2b7 Qz162 Qz4b Qz1a3.
Import Qze5f Qz2d9.
Import Qz7f Qz1a8 Qz4fa Qzed3 Qz4f4 Qz4eb Qzdb Qz46.
Import Qzed4 Qzed6 Qzdff Qz1a2 Qz461 Qz31f Qzdf8 Qzdfe Qz45b Qz2ff Qz106 Qze2 Qz19d.
Import Qzed7 Qzed8 Qz2df Qz2b2 Qz1bf Qzed2 Qz10 Qzc Qz45f Qz51.
Import Qzede Qzedf Qzedb Qzedd.
Local Opaque guest_table guestAst evaluate dispatcher.
Import Qzef8.
Import Qzf1e Qzf24 Qzf23 Qzef9.

Import Qz1bba Qz113c Qz5f Qz2b0 Qz843 Qz1bb1 Qz1918 Qz1b9f Qz45e Qz1ace.
Import Qz1bbb Qz1bbd Qz1bbe.
Definition output_name(rev:bool):=if rev then strlit "op_revert" else strlit "op_return".
Definition output_byte(rev:bool):N:=if rev then 253 else 243.
Definition output_callee rev f:=bool_decide(f=output_name rev).
Example output_code rev:FLOOKUP guest_table(output_name rev)=Some([],(output_body rev,One)).
Proof. destruct rev;vm_compute;reflexivity. Qed.




Section OutputDispatch.
Context {F:Type}.
Variables start s:state 64 F.
Variables ev rec bs pl rows n bo arr tx log:word 64.
Variable builder:Qzd62.builder_region.
Variables msg fence first:word 64.
Let P:=fun x:state 64 F=>exists a b,linked_frame_state x ev rec bs pl rows n bo arr tx log builder msg fence first a b.
Hypothesis M:mapped start.
Hypothesis Root:reached Qz1d.entry_call start frame_dispatch_call s.
Hypothesis Fr:frame_record ev.
Hypothesis Gap:w2n rec+104<=w2n ev.
Variable ws:word 64.
Hypothesis Ws:FLOOKUP(globals s)workspace_key=Some(ValWord ws).
Hypothesis Fit:w2n ws+640<=w2n bs.

Hypothesis Geometry:forall u,reached frame_dispatch_call s (function_body guestFn_extend_memory) u ->
~has_word u(strlit "expand_by")(n2w 0) ->P u ->
guest_arenas u /\Qz2b0.child_arena u rec /\placed_frame_buffer u ev /\
exists amount,has_word u(strlit "expand_by")amount /\w2n(load_table(memory u)ev 32)+w2n amount+1024<dimword 64.
Section HandlerCalls.
Hypothesis HandlerCalls:forall st g argv,memory_boundary g=true ->calls_here st g argv ->preserves_invocation frame_dispatch_call s P st g argv.




End HandlerCalls.




End OutputDispatch.
End Qz1bbf.

Module Qz1bc0.
Import Base.
Import words.
Import panSem panProps.
Import ffi.
Import Ast GasLimit.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Submission.
Import Qz17 Qz1d Qz3 Qz5 Qz7e Qz22 Qz81 Qz82 Qze8 Qz869 Qz2f3 Qz8cd Qz10d5 Qz103b Qze5e Qz861 Qz93a Qz81a Qze9 Qz860 Qz82a Qz823.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Qz139e Qz12f3 Qz12f6 Qz12dd Qzcdb.
Import Qz1b94.

Import Qz1ba0.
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
Import Qzf38 Qzf3a Qzf1e Qzf23 Qzf36 Qzf41 Qzf3f Qzf2b Qzef9 Qzd6c.
Import Qzf42.
Import Qz320 Qz46b Qz34f Qz5f2 Qzf43.
Import Qzf44.
Import Qz31f Qz2f4 Qz4be Qz4d1 Qzf45 Qz34d Qz34e Qzf46 Qz516.
Import Qzf47 Qzf48 Qzefc Qze5e.
Import Qz455 Qz1c1 Qz1c2.
Import Qzf4e Qzf4b Qz65a Qz659 Qz5f7 Qzf4c Qz2f5 Qz352.
Import Qz13a2 Qz48c Qz44f Qz1c8 Qzdf8 Qzf4d.
Import SourceSemantics.
Import Qzf4d Qz865 Qz869 Qz442 Qz22 Qz437 Qz60f.
Local Opaque guestAst.


Import Qz1bab.
Import Qz1bae Qz1baf Qz22 Qz437 Qzca8 Qz17.
Import Qz1bb0 Qz1bb1 Qz1702.
Import Qz1bb2 Qz1bb6.
Import Qz1bb7 Qz1bb8 Qz1bb9 Qz1bbb Qzf95 Qzf9f Qz113c Qz1bba Qz5f Qz2b0 Qz843.
Import Qz1bbc Qz1bbf.
Definition expansion_layout_for (byte:N) {F}(start:state 64 F):=forall s u ev rec bs pl rows n bo arr tx log builder msg fence first a b scratch,
reached Qz1d.entry_call start frame_dispatch_call s ->eval s frame_opcode_fetch=Some(ValWord(n2w byte)) ->
reached frame_dispatch_call s expand_body u ->~has_word u(strlit "expand_by")(n2w 0) ->
linked_frame_state u ev rec bs pl rows n bo arr tx log builder msg fence first a b ->
FLOOKUP(globals u)(strlit "scratch_ptr")=Some(ValWord scratch) ->
placed_frame_buffer u ev /\w2n scratch<=w2n rec.








Local Opaque byte_startup_obligations expansion_layout_for after_mload_bytes.
End Qz1bc0.

Module Qz1bc1.
Import Base.
Import words.
Import panSem panProps.
Import ffi.
Import Ast GasLimit.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Submission.
Import Qz17 Qz1d Qz3 Qz5 Qz7e Qz22 Qz81 Qz82 Qze8 Qz869 Qz2f3 Qz8cd Qz10d5 Qz103b Qze5e Qz861 Qz93a Qz81a Qze9 Qz860 Qz82a Qz823.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Qz139e Qz12f3 Qz12f6 Qz12dd Qzcdb.
Import Qz1b94.

Import Qz1ba0.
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
Import Qzf38 Qzf3a Qzf1e Qzf23 Qzf36 Qzf41 Qzf3f Qzf2b Qzef9 Qzd6c.
Import Qzf42.
Import Qz320 Qz46b Qz34f Qz5f2 Qzf43.
Import Qzf44.
Import Qz31f Qz2f4 Qz4be Qz4d1 Qzf45 Qz34d Qz34e Qzf46 Qz516.
Import Qzf47 Qzf48 Qzefc Qze5e.
Import Qz455 Qz1c1 Qz1c2.
Import Qzf4e Qzf4b Qz65a Qz659 Qz5f7 Qzf4c Qz2f5 Qz352.
Import Qz13a2 Qz48c Qz44f Qz1c8 Qzdf8 Qzf4d.
Import SourceSemantics.
Import Qzf4d Qz865 Qz869 Qz442 Qz22 Qz437 Qz60f.
Local Opaque guestAst.


Import Qz1bab.
Import Qz1bae Qz1baf Qz22 Qz437 Qzca8 Qz17.
Import Qz1bb0 Qz1bb1 Qz1702.
Import Qz1bb2 Qz1bb6.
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
Import Qzc Qz10 Qz3 Qz5 Qz4f3 Qz4f8 Qz7f Qz7.
Open Scope N_scope.
Import Qz1 Qz17 Qzdb Qzda Qz152 Qze5 Qz2cd Qz94b Qz508.
Import Qz3fb Qz180 Qz4d Qz4c Qz64 Qz1b Qz3e.
Import Qz95d Qz253 Qz25a Qz49 Qz8c Qz7e Qz58 Qz254.
Import Qz96d Qzdf1 Qz259 Qz191 Qz248 Qz2c8 Qz51 Qz52 Qz507 Qz2b0 Qz2e4 Qz19b Qz1c8 Qz63 Qz249 Qz4d0 Qz321 Qzdf2 Qz1a2.
Import Qzdf3.
Import alignment.
Import Qzdf4 Qzd97 Qzd96 Qz19d Qz2ff Qz1a3 Qz5f Qz843 Qzd91 Qz153 Qz22 Qz46 Qz2b4 Qz4b7 Qz2b2 Qzdf1 Qz1d Qz2f0 Qz7e.
Import SourceSemantics Parameters.
Import Qzdf5 Qzdf0.
Import Qz4aa Qzdf7 Qzdc7 Qzdbf Qz162 Qz4ab.
Import Qz2a5 Qz150 Qzef7 Qzeba Qzef9 Qzdea Qzdf8 Qzeff Qzf4f Qzf50 Qzf1e Qzefc Qzf0a Qzdc8 Qzf52 Qz2f5 ProtectedGlobal Qz9fd Qz9f7 Qz9fa Qze1d.
Import Qzf5f Qzf23 Qzf5e Qzf62 Qz2b9.
Import Qzf63 Qzd8e.
Import Qzf61 Qzf60.
Import Qzf66.
Import Qz50 Qz51.
Import Qzf6a Qz971 Qz473.
Import Qzf68 Qzf54 Qz255 Qz191 Qz248 Qzf65.
Import Qzf6b Qz2bf Qzf6e Qz31f Qz461.
Import Qzf70 Qzf88.
Import Qzf89 Qzf94.
Import Qzf95.
Import Qzf99.

Import Qzf9f.

Import Qz1bba Qzf42 Qz113c Qzf6c.
Import Qzf96 Qzf97 Qz1405 Qz1406 Qz1407.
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
End Qz1bc1.

Module Qz1bc2.
Import Base.
Import words.
Import panSem panProps.
Import ffi.
Import Ast GasLimit.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Submission.
Import Qz17 Qz1d Qz3 Qz5 Qz7e Qz22 Qz81 Qz82 Qze8 Qz869 Qz2f3 Qz8cd Qz10d5 Qz103b Qze5e Qz861 Qz93a Qz81a Qze9 Qz860 Qz82a Qz823.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Qz139e Qz12f3 Qz12f6 Qz12dd Qzcdb.
Import Qz1b94.

Import Qz1ba0.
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
Import Qzf38 Qzf3a Qzf1e Qzf23 Qzf36 Qzf41 Qzf3f Qzf2b Qzef9 Qzd6c.
Import Qzf42.
Import Qz320 Qz46b Qz34f Qz5f2 Qzf43.
Import Qzf44.
Import Qz31f Qz2f4 Qz4be Qz4d1 Qzf45 Qz34d Qz34e Qzf46 Qz516.
Import Qzf47 Qzf48 Qzefc Qze5e.
Import Qz455 Qz1c1 Qz1c2.
Import Qzf4e Qzf4b Qz65a Qz659 Qz5f7 Qzf4c Qz2f5 Qz352.
Import Qz13a2 Qz48c Qz44f Qz1c8 Qzdf8 Qzf4d.
Import SourceSemantics.
Import Qzf4d Qz865 Qz869 Qz442 Qz22 Qz437 Qz60f.
Local Opaque guestAst.


Import Qz1bab.
Import Qz1bae Qz1baf Qz22 Qz437 Qzca8 Qz17.
Import Qz1bb0 Qz1bb1 Qz1702.
Import Qz1bb2 Qz1bb6.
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
Import Qzc Qz10 Qz3 Qz5 Qz4f3 Qz4f8 Qz7f Qz7.
Open Scope N_scope.
Import Qz1 Qz17 Qzdb Qzda Qz152 Qze5 Qz2cd Qz94b Qz508.
Import Qz3fb Qz180 Qz4d Qz4c Qz64 Qz1b Qz3e.
Import Qz95d Qz253 Qz25a Qz49 Qz8c Qz7e Qz58 Qz254.
Import Qz96d Qzdf1 Qz259 Qz191 Qz248 Qz2c8 Qz51 Qz52 Qz507 Qz2b0 Qz2e4 Qz19b Qz1c8 Qz63 Qz249 Qz4d0 Qz321 Qzdf2 Qz1a2.
Import Qzdf3.
Import alignment.
Import Qzdf4 Qzd97 Qzd96 Qz19d Qz2ff Qz1a3 Qz5f Qz843 Qzd91 Qz153 Qz22 Qz46 Qz2b4 Qz4b7 Qz2b2 Qzdf1 Qz1d Qz2f0 Qz7e.
Import SourceSemantics Parameters.
Import Qzdf5 Qzdf0.
Import Qz4aa Qzdf7 Qzdc7 Qzdbf Qz162 Qz4ab.
Import Qz2a5 Qz150 Qzef7 Qzeba Qzef9 Qzdea Qzdf8 Qzeff Qzf4f Qzf50 Qzf1e Qzefc Qzf0a Qzdc8 Qzf52 Qz2f5 ProtectedGlobal Qz9fd Qz9f7 Qz9fa Qze1d.
Import Qzf5f Qzf23 Qzf5e Qzf62 Qz2b9.
Import Qzf63 Qzd8e.
Import Qzf61 Qzf60.
Import Qzf66.
Import Qz50 Qz51.
Import Qzf6a Qz971 Qz473.
Import Qzf68 Qzf54 Qz255 Qz191 Qz248 Qzf65.
Import Qzf6b Qz2bf Qzf6e Qz31f Qz461.
Import Qzf70 Qzf88.
Import Qzf89 Qzf94.
Import Qzf95.
Import Qzf99.

Import Qzf9f.

Import Qz1bba Qzf42 Qz113c Qzf6c.
Import Qzf96 Qzf97 Qz1405 Qz1406 Qz1407.
Import Qz1197 Qzedb Qz1408 Qz1bb8 Qz1bb9.
Theorem initialized_buffer_expansion input ctxt s0 k v out ev amount rv:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
checked_live_saved_pairs start ->reached Qz1d.entry_call start expand_body v ->
frame_record ev ->active_child v ev ->placed_stack v ev ->placed_frame_buffer v ev ->
has_word v(strlit "expand_by")amount ->evaluate(expand_body,v)=(Some(panSem.Return rv),out) ->placed_frame_buffer out ev.
Proof.
intros D start Pairs Hit Ev Active Stack Buf Sz Expand.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qz22.declaration_domain _ _ _ D)]).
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
End Qz1bc2.

Module Qz1bc3.
Import Base.
Import words.
Import panSem panProps.
Import ffi.
Import Ast GasLimit.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Submission.
Import Qz17 Qz1d Qz3 Qz5 Qz7e Qz22 Qz81 Qz82 Qze8 Qz869 Qz2f3 Qz8cd Qz10d5 Qz103b Qze5e Qz861 Qz93a Qz81a Qze9 Qz860 Qz82a Qz823.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Qz139e Qz12f3 Qz12f6 Qz12dd Qzcdb.
Import Qz1b94.

Import Qz1ba0.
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
Import Qzf38 Qzf3a Qzf1e Qzf23 Qzf36 Qzf41 Qzf3f Qzf2b Qzef9 Qzd6c.
Import Qzf42.
Import Qz320 Qz46b Qz34f Qz5f2 Qzf43.
Import Qzf44.
Import Qz31f Qz2f4 Qz4be Qz4d1 Qzf45 Qz34d Qz34e Qzf46 Qz516.
Import Qzf47 Qzf48 Qzefc Qze5e.
Import Qz455 Qz1c1 Qz1c2.
Import Qzf4e Qzf4b Qz65a Qz659 Qz5f7 Qzf4c Qz2f5 Qz352.
Import Qz13a2 Qz48c Qz44f Qz1c8 Qzdf8 Qzf4d.
Import SourceSemantics.
Import Qzf4d Qz865 Qz869 Qz442 Qz22 Qz437 Qz60f.
Local Opaque guestAst.


Import Qz1bab.
Import Qz1bae Qz1baf Qz22 Qz437 Qzca8 Qz17.
Import Qz1bb0 Qz1bb1 Qz1702.
Import Qz1bb2 Qz1bb6.
Import Qz1bb7 Qz1bb8 Qz1bb9 Qz1bbb Qzf95 Qzf9f Qz113c Qz1bba Qz5f Qz2b0 Qz843.
Import Qz1bbc Qz1bbf.
Import HostMemory.
Import Qz1bc0 Qz1bc1 Qz1918 Qz45b Qz461 Qz31f.
Import Qz1b9f Qz1bbd Qz45 Qz1bb1 Qz11a8 Qz1197 Qz1bc2 Qz11aa Qz1bbe.
Definition buffer_memory_boundary f:=stack_effect f || bool_decide(f=strlit "trap_with") || bool_decide(f=strlit "extend_memory").




Section Handler.
Context {input:InputBlob} {ctxt:list (stcname * struct_info)} {s0:state 64 HostMemory.HostMemory} {k:N}.
Let start:=set_clock k s0.
Hypothesis D:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0.
Hypothesis M:mapped start.
Hypothesis Pairs:checked_live_saved_pairs start.
Variable s:state 64 HostMemory.HostMemory.
Hypothesis At:reached Qz1d.entry_call start frame_dispatch_call s.
Variables ev rec bs pl rows n bo arr tx log msg fence first:word 64.
Variable builder:Qzd62.builder_region.
Variables a b:Qz9fd.table_instance.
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
assert(Hit:reached Qz1d.entry_call start expand_body u)by(eapply reached_child;[exact(reached_trans _ _ _ _ _ _ At Visit)|];destruct site;cbn[calls_here]in Here;try contradiction;destruct Here as[-> ->];econstructor;exact En).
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
End Qz1bc3.

Module Qz1bc4.
Import Base.
Import words.
Import panSem panProps.
Import ffi.
Import Ast GasLimit.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Submission.
Import Qz17 Qz1d Qz3 Qz5 Qz7e Qz22 Qz81 Qz82 Qze8 Qz869 Qz2f3 Qz8cd Qz10d5 Qz103b Qze5e Qz861 Qz93a Qz81a Qze9 Qz860 Qz82a Qz823.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Qz139e Qz12f3 Qz12f6 Qz12dd Qzcdb.
Import Qz1b94.

Import Qz1ba0.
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
Import Qzf38 Qzf3a Qzf1e Qzf23 Qzf36 Qzf41 Qzf3f Qzf2b Qzef9 Qzd6c.
Import Qzf42.
Import Qz320 Qz46b Qz34f Qz5f2 Qzf43.
Import Qzf44.
Import Qz31f Qz2f4 Qz4be Qz4d1 Qzf45 Qz34d Qz34e Qzf46 Qz516.
Import Qzf47 Qzf48 Qzefc Qze5e.
Import Qz455 Qz1c1 Qz1c2.
Import Qzf4e Qzf4b Qz65a Qz659 Qz5f7 Qzf4c Qz2f5 Qz352.
Import Qz13a2 Qz48c Qz44f Qz1c8 Qzdf8 Qzf4d.
Import SourceSemantics.
Import Qzf4d Qz865 Qz869 Qz442 Qz22 Qz437 Qz60f.
Local Opaque guestAst.


Import Qz1bab.
Import Qz1bae Qz1baf Qz22 Qz437 Qzca8 Qz17.
Import Qz1bb0 Qz1bb1 Qz1702.
Import Qz1bb2 Qz1bb6.
Import Qzf95 Qz7f Qz46 Qz4c1 Qz4c5 Qz2f4 Qz2bf Qzd89 Qz31f Qzf23 Qzf1e Qzedb Qz4eb Qz843.
Import Qz1197 Qz113c Qz1bbe.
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
End Qz1bc4.

Module Qz1bc5.
Import Base.
Import words.
Import panSem panProps.
Import ffi.
Import Ast GasLimit.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Submission.
Import Qz17 Qz1d Qz3 Qz5 Qz7e Qz22 Qz81 Qz82 Qze8 Qz869 Qz2f3 Qz8cd Qz10d5 Qz103b Qze5e Qz861 Qz93a Qz81a Qze9 Qz860 Qz82a Qz823.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Qz139e Qz12f3 Qz12f6 Qz12dd Qzcdb.
Import Qz1b94.

Import Qz1ba0.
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
Import Qzf38 Qzf3a Qzf1e Qzf23 Qzf36 Qzf41 Qzf3f Qzf2b Qzef9 Qzd6c.
Import Qzf42.
Import Qz320 Qz46b Qz34f Qz5f2 Qzf43.
Import Qzf44.
Import Qz31f Qz2f4 Qz4be Qz4d1 Qzf45 Qz34d Qz34e Qzf46 Qz516.
Import Qzf47 Qzf48 Qzefc Qze5e.
Import Qz455 Qz1c1 Qz1c2.
Import Qzf4e Qzf4b Qz65a Qz659 Qz5f7 Qzf4c Qz2f5 Qz352.
Import Qz13a2 Qz48c Qz44f Qz1c8 Qzdf8 Qzf4d.
Import SourceSemantics.
Import Qzf4d Qz865 Qz869 Qz442 Qz22 Qz437 Qz60f.
Local Opaque guestAst.


Import Qz1bab.
Import Qz1bae Qz1baf Qz22 Qz437 Qzca8 Qz17.
Import Qz1bb0 Qz1bb1 Qz1702.
Import Qz1bb2 Qz1bb6.
Import Qz1bb7 Qz1bb8 Qz1bb9 Qz1bbb Qzf95 Qzf9f Qz113c Qz1bba Qz5f Qz2b0 Qz843.
Import Qz1bbc Qz1bbf.
Import HostMemory.
Import Qz1bc0 Qz1bc1 Qz45b Qz461 Qz31f.
Import Qz45f Qz1bc3 Qza4 Qz1197 Qzedb ProtectedGlobal Qzf1e Qz464 Qz4c Qz1918 Qz131 Qz6f.
Import Qz1015 Qz1a4 Qz1016.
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
End Qz1bc5.

Module Qz1bc6.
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
Import Qzc Qz10 Qz3 Qz5 Qz4f3 Qz4f8 Qz7f Qz7.
Open Scope N_scope.
Import Qz1 Qz17 Qzdb Qzda Qz152 Qze5 Qz2cd Qz94b Qz508.
Import Qz3fb Qz180 Qz4d Qz4c Qz64 Qz1b Qz3e.
Import Qz95d Qz253 Qz25a Qz49 Qz8c Qz7e Qz58 Qz254.
Import Qz96d Qzdf1 Qz259 Qz191 Qz248 Qz2c8 Qz51 Qz52 Qz507 Qz2b0 Qz2e4 Qz19b Qz1c8 Qz63 Qz249 Qz4d0 Qz321 Qzdf2 Qz1a2.
Import Qzdf3.
Import alignment.
Import Qzdf4 Qzd97 Qzd96 Qz19d Qz2ff Qz1a3 Qz5f Qz843 Qzd91 Qz153 Qz22 Qz46 Qz2b4 Qz4b7 Qz2b2 Qzdf1 Qz1d Qz2f0 Qz7e.
Import SourceSemantics Parameters.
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

Import Qz4bf Qz4c1 Qz2f4 Qz3fb Qz431.
Import Qzf9e Qzf9d Qzf87.
Import Qzf9f Qzf9c.
Import alist.
Import Qzee5 Qzee1 Qzef4 Qz943 Qz941 Qz7e Qz2b7 Qz46 Qzee4.
Import Qzfa0 Qz93f Qzee7 Qz2b8 Qzfa2 Qzfa4 Qzfa3 Qz198.
Import Qzfbc Qzfbd Qzfb1 Qz1a8 Qz431 Qz11f Qz464 Qz2f4 Qz2f5 Qz942 Qzfb8 Qz152 Qz2e4 Qzd8a.
Import Qzfbe Qzd89 Qz2bf Qzda.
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
End Qz1bc6.

Module Qz1bc7.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import asm.
Import panLang.
Import panSem panProps.
Import Qz1 Qz2 Qzb Qz17 Qz1f Qz23 Qz20 Qz31 Qz32.
Open Scope N_scope.

Import Parameters SourceSemantics.
Import Qz12 Qz27 Qz3c.
Import Qz3d Qz34.

Import string.
Import mlstring.
Import Qz5 Qz3 Qz0.
Import Ast.

Import Qz13 Qz7 Qz8 Qza Qz9 Qz2a Qzb.
Import Qz3e Qz3f Qz18.
Import Qz40 Qz1b Qz3c.
Import Qzc7 Qz49.
Import Qzc8.
Import backend_common.
Import Qzf9a Qzd7 Qz63 Qz159.
Import Qzf9b Qz3fb.
Import Qzf9c Qz2d6.
Local Opaque guest_table evaluate.
Import Qzfa8 Qzfaf Qzfa7 Qz51 Qzdb Qzd8a Qze5 Qz152 Qz2e4 Qz4c Qzda.
Import Qzfb0 Qzfb2 Qzfb1 Qz11f Qze2 Qz11e.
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
End Qz1bc7.

Module Qz1bc8.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import asm.
Import panLang.
Import panSem panProps.
Import Qz1 Qz2 Qzb Qz17 Qz1f Qz23 Qz20 Qz31 Qz32.
Open Scope N_scope.

Import Parameters SourceSemantics.
Import Qz12 Qz27 Qz3c.
Import Qz3d Qz34.

Import string.
Import mlstring.
Import Qz5 Qz3 Qz0.
Import Ast.

Import Qz13 Qz7 Qz8 Qza Qz9 Qz2a Qzb.
Import Qz3e Qz3f Qz18.
Import Qz40 Qz1b Qz3c.
Import Qzc7 Qz49.
Import Qzc8.
Import backend_common.
Import Qzf9a Qzd7 Qz63 Qz159.
Import Qzf9b Qz3fb.
Import Qzf9c Qz2d6.
Local Opaque guest_table evaluate.
Import Qzfa8 Qzfaf Qzfa7 Qz51 Qzdb Qzd8a Qze5 Qz152 Qz2e4 Qz4c Qzda.
Import Qzfb0 Qzfb1 Qz11f Qze2 Qz11e.
Local Opaque endpoint_pricing.
Import Qzfb2 Qzfaa.
Import Qza8 Qz8c Qza3 Qz1a6 Qz50 Qz464 Qz51 Qz1bc7 Qzfbc Qzf86 Qzfb9.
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
End Qz1bc8.

Module Qz1bc9.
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
Import Qzc Qz10 Qz3 Qz5 Qz4f3 Qz4f8 Qz7f Qz7.
Open Scope N_scope.
Import Qz1 Qz17 Qzdb Qzda Qz152 Qze5 Qz2cd Qz94b Qz508.
Import Qz3fb Qz180 Qz4d Qz4c Qz64 Qz1b Qz3e.
Import Qz95d Qz253 Qz25a Qz49 Qz8c Qz7e Qz58 Qz254.
Import Qz96d Qzdf1 Qz259 Qz191 Qz248 Qz2c8 Qz51 Qz52 Qz507 Qz2b0 Qz2e4 Qz19b Qz1c8 Qz63 Qz249 Qz4d0 Qz321 Qzdf2 Qz1a2.
Import Qzdf3.
Import alignment.
Import Qzdf4 Qzd97 Qzd96 Qz19d Qz2ff Qz1a3 Qz5f Qz843 Qzd91 Qz153 Qz22 Qz46 Qz2b4 Qz4b7 Qz2b2 Qzdf1 Qz1d Qz2f0 Qz7e.
Import SourceSemantics Parameters.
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

Import Qz4bf Qz4c1 Qz2f4 Qz3fb Qz431.
Import Qzf9e Qzf9d Qzf87.
Import Qzf9f Qzf9c.
Import alist.
Import Qzee5 Qzee1 Qzef4 Qz943 Qz941 Qz7e Qz2b7 Qz46 Qzee4.
Import Qzfa0 Qz93f Qzee7 Qz2b8 Qzfa2 Qzfa4 Qzfa3 Qz198.
Import Qzfbc Qzfbd Qzfb1 Qz1a8 Qz431 Qz11f Qz464 Qz2f4 Qz2f5 Qz942 Qzfb8 Qz152 Qz2e4 Qzd8a.
Import Qz159 Qz106 Qze2 Qzfbe Qz1411.
Import Qz1bc6.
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

Import Qz107c.
Local Opaque evaluate guest_table guestAst.
Import Qz1bc8 Qz843.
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
End Qz1bc9.

Module Qz1bca.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz3 Qz5 Qz1 Qz2bf Qz2a5 Qz2b8 Qz90 Qz9df Qzd89 Qz39b Qz101b Qze5 Qz46 Qzdb Qzd8a Qzd8d Qz251 Qz2a3 Qz1bf Qz1c5 Qz7e Qz50.
Import Parameters.
Import Qzd6b Qzd77 Qzde9 Qz17 ProtectedGlobal Qz162 Qz1a3.
Import Qze5f Qz2d9.
Import Qzed3 Qz4f4 Qz4eb Qzdb Qz46.
Import Qzed4 Qzed6 Qzdff Qz461 Qz31f Qzdf8 Qzdfe Qz2ff Qz19d.
Import Qzed7 Qz2df Qz2b2 Qz1bf Qzed2 Qz10 Qzc Qz45f.
Import Qzede Qzedb.
Import Qzfc4 Qz4f8 Qz4fa Qzedf Qzdef Qz2bf Qz2a5 Qzedd Qzed8 Qzf21 Qz4ac Qzfd0 RunInvCont Qzfc9 Qzfac Qzf95 Qzf9e.
Import SiteEm Qzfd1 Qzfce Qz441 Qz440 Qz444 Qzee9 Qz2f4 Qz942 Qzfd3 PlacedSites Qzef5 HandlerFam3 Qzef4 Qzfd4 Qz2f5 Qzfc5 CoreSites2 Qzfa0 Qzfc0 Qzee1 Qzee5 Qzee4 Qz1be Qzfc6 Qzfc7 Qz944 Qz45b Qz4b Qz5f Qz63 Qz2f9 Qz4bf Qz100d Qzfb2 Qzfb1 Qz11f Qzfa8 Qz7f Qz1a6 Qz1a8 Qz106 Qz464 Qzfba Qzfbb Qzfb8 Qzfb9 Qz1a2 Qz51 Qzf9c Qze4 Qze2 Qzf9b Qzfa6 Qz152 Qz2e4 Qz941 Qz64 Qz100e Qz1016 Qz1017 Qz1018 Qz101a Qz3fe Qz3fc Qz3fa Qz7 Qz39b Qz101b Qzfbc Qz1015 Qz1a4 Qza4 Qz100b Qz100c Qzfd2 Qzfcc CoreSites3 Qz49 Qz2a0 Qz100a Qz2b8 Qz101c Qz2b7 Qz8d9 Qz123d Qz123e Qz123f Qz93e Qz943 Qz1240 Qz1241.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import Qz1242 Qz100d Qz7e Qz2b7.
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
Qz7e.entry_call s f args bd ls rt /\reached bd(set_locals ls(dec_clock s))q u.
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
Qz7e.entry_call s f args bd ls rt ->table_writes_separate bd(set_locals ls(dec_clock s))a) ->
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
End Qz1bca.

Module Qz1bcb.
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
Import Qz2bf Qz31f Qz5 Qz3 Qz7e Qz19d Qz2f4 Qz1bca Qz4c1 Qz100d Qzd8a.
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
End Qz1bcb.

Module Qz1bcc.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Qzf96 Qz4d4 Qzf6c Qz17 Qz4d Qzf6d Qz4c Qz7f Qze5 Qz5f Qzc Qz51 Qz1d Qz461 Qz2a0 Qz2bf Qzf6e.
Import string.
Import mlstring.
Import Ast.
Import asm.
Import Qzf98 Qz1 Qz3 Qz49 Qz159 Qz2e4 Qz152 Qzda Qzd91 Qz37f Qz55b Qzf95 Qzef9 Qz5.
Import Qz11c7 Qz1b Qz4d4 Qzed4 Qz46 Qzef3 Qzf97.
Import Qz11c8 Qz4b.
Import Qz11c9 Qz3c.

Import Qz843 Qzdb.
Import Qzf99 Qz11cc.
Import Qz11cb Qz113c.
Import Qz11ca Qz11cd Qz11ce Qz11cf Qzd8a Qz1407.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Qz2ff Qz7e Qz31f Qz1a3 Qz50 Qz2a5 Qz2f5 Qzfac SiteEm Qzfad Qz3e.
Import Qz140a.
Definition expansion_result_length {F}:=@Qz140a.expansion_result_length F.
Theorem initialized_expansion_alignment {F}(start s t:state 64 F)ev rv:
mapped start ->reached Qz1d.entry_call start expand_body s ->frame_record ev ->active_child s ev ->len_aligned s ev ->
evaluate(expand_body,s)=(Some(panSem.Return rv),t) ->len_aligned t ev.
Proof.
intros M At Fr Ev(len & L & Al) Run.
destruct(em_site_aligned Qz1d.entry_call start s (proj1 M) eq_refl At)as(size & Sz & Bound & Align).
rewrite <-(n2w_w2n len)in L;rewrite <-(n2w_w2n size)in Sz.
pose proof(expansion_result_length s t ev (w2n len)(w2n size)rv (path_mapped _ _ _ _ M At) Fr Ev L Sz Run)as New.
exists(n2w(w2n len+w2n size));split;[exact New|].
rewrite w2n_n2w;change(dimword 64)with 18446744073709551616.
pose proof(N.div_mod (w2n len+w2n size)18446744073709551616 ltac:(discriminate))as E.
pose proof(N.div_mod (w2n len)32 ltac:(discriminate))as Ld;pose proof(N.div_mod (w2n size)32 ltac:(discriminate))as Sd.
pose proof(N.div_mod ((w2n len+w2n size)mod 18446744073709551616)32 ltac:(discriminate))as Dm.
pose proof(N.mod_lt ((w2n len+w2n size)mod 18446744073709551616)32 ltac:(discriminate))as Range;lia.
Qed.
End Qz1bcc.

Module Qz1bcd.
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
Import Qzd6b Qzd77 Qzde9 Qz17 Qz2f5 ProtectedGlobal Qz2b7 Qz162 Qz4b Qz1a3.
Import Qze5f Qz2d9.
Import Qzed3 Qz4f4 Qz4eb Qzdb Qz46.
Import Qzed4 Qzed6 Qzdff Qz461 Qzdf8 Qzdfe Qz45b Qz2ff Qz19d.
Import Qzed7 Qz2df Qz2b2 Qz1bf Qzed2 Qz10 Qzc Qz45f.
Import Qzede Qzedb.
Import Qzef5 Qzef4 PlacedSites Qzfc4 Qzfc5 Qz4f8 Qz4fa Qzedf Qzdef Qz2bf Qz2b8 Qz2a5 Qzedd Qzed8 Qzf21 Qz4ac Qzfd0 RunInvCont Qzfc7 Qz944 Qzfc9 SiteEm Qzfac Qzf95 Qzfb9 Qzf9e.
Import Qz1bcc Qz113c Qzd91 Qz843 Qzf97 Qz100e Qz101c Qzfc6 Qzf9b Qzfb2 Qzfb1 Qz11f Qzfa8 Qz7f Qz1a6 Qz1a8 Qz106 Qz464 Qzfba Qzfbb Qzfb8 Qz1a2 Qz51 Qzf9c Qze4 Qze2 Qzfa6 Qz152 Qz2e4 Qz941 Qz64 Qz2f4 Qz100d Qz31f.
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
End Qz1bcd.

Module Qz1bce.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Qz11a8 Qz1197 Qzedb Qzef9 Qz2b2 Qzd8a Qzdb Qz10c9 Qz2a5 Qz39b Qz1918 Qz45b Qz5 Qz7e Qz3.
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
End Qz1bce.

Module Qz1bcf.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1d Qz5 Qz7e Qz1c6 Qzf Qz2a3 Qzf43 Qz2c4 Qz50 Qzd8a Qz11ab Qz113c Qz1bf.

Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz4be Qz4d1 Qz1c5.
Definition dispatch_edges:=Qz13c0.dispatch_edges.
Example dispatch_iteration_route:unique_route dispatch_edges (invokes_name(strlit "op_dispatch")) frame_iteration frame_dispatch_call.
Proof. exact (@Qz13c0.dispatch_iteration_route). Qed.
Lemma first_frame_edge {F} p q (s u:state 64 F):
p<>q ->child_run(Seq p q)s p u ->state_frame u=state_frame s.
Proof. exact (Qz13c0.first_frame_edge p q s u). Qed.
Lemma decl_frame_edge {F}k sh e p(s u:state 64 F):
child_run(Dec k sh e p)s p u ->state_frame u=state_frame s.
Proof. exact (Qz13c0.decl_frame_edge k sh e p s u). Qed.
Lemma if_frame_edge {F}g p q t(s u:state 64 F):
child_run(If g p q)s t u ->state_frame u=state_frame s.
Proof. exact (Qz13c0.if_frame_edge g p q t s u). Qed.
Lemma dispatch_route_frame {F}(s t:state 64 F):
follows_route dispatch_edges frame_iteration s frame_dispatch_call t ->state_frame t=state_frame s.
Proof. exact (Qz13c0.dispatch_route_frame s t). Qed.
End Qz1bcf.

Module Qz1bd0.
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
Import Qzc Qz10 Qz3 Qz5 Qz4f3 Qz4f8 Qz7f Qz7.
Open Scope N_scope.
Import Qz1 Qz17 Qzdb Qzda Qz152 Qze5 Qz2cd Qz94b Qz508.
Import Qz3fb Qz180 Qz4d Qz4c Qz64 Qz1b Qz3e.
Import Qz95d Qz253 Qz25a Qz49 Qz8c Qz7e Qz58 Qz254.
Import Qz96d Qzdf1 Qz259 Qz191 Qz248 Qz2c8 Qz51 Qz52 Qz507 Qz2b0 Qz2e4 Qz19b Qz1c8 Qz63 Qz249 Qz4d0 Qz321 Qzdf2 Qz1a2.
Import Qzdf3.
Import alignment.
Import Qzdf4 Qzd97 Qzd96 Qz19d Qz2ff Qz1a3 Qz5f Qz843 Qzd91 Qz153 Qz22 Qz46 Qz2b4 Qz4b7 Qz2b2 Qzdf1 Qz1d Qz2f0 Qz7e.
Import SourceSemantics Parameters.
Import Qzdf5 Qzdf0.
Import Qz4aa Qzdf7 Qzdc7 Qzdbf Qz162 Qz4ab.
Import Qz2a5 Qz150 Qzef7 Qzeba Qzef9 Qzdea Qzdf8 Qzeff Qzf4f Qzf50 Qzefc Qzf0a Qzdc8 Qzf52 Qz2f5 ProtectedGlobal Qz9fd Qz9f7 Qz9fa Qze1d.
Import Qzf5f Qzf5e Qzf62 Qz2b9.
Import Qzf63 Qzd8e.
Import Qzf61 Qzf60 Qzf42.
Import Qzf66.
Import Qz50 Qz51.
Import Qzf6a Qz971 Qz473.
Import Qzf68 Qzf54 Qz191 Qz248 Qzf65.
Import Qzf6c Qz31f Qz461.
Import Qz2b7 Qzf71 Qz970 Qzf6e Qzf6d Qz2b8 Qz2bf Qz7f.
Import Qzf6b Qzf72 Qz464 Qz255.
Import Qzf85 Qzf86 Qz161.
Import Qzf70 Qzf87.
Import Qzf8d Qzf88.
Import Qz684 Qzed4 Qzf8f Qzf83 Qz159 Qz64.
Import Qzd8a Qz4d4 Qz72 Qz2f8 Qz2f9 Qzde9.
Import Qzf23 Qzf1e Qzedb.
Import Qz113c Qz1bc1 Qzf95 Qz1bba Qzd91 Qz843 Qz11a8 Qz1197 Qz1bc2 Qz11aa Qzf96 Qzf97 Qz1405 Qz1406 Qz1407 Qz1bb9.
Lemma expansion_stack_memory {F}(s t:state 64 F)ev rec:
frame_record ev ->guest_arenas t ->
(forall k,List.In k expansion_global_keys ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->
expansion_memory s t ev ->startup_stack s ev rec ->startup_stack t ev rec.
Proof.
intros Fr (h & fp & top & (Hp & Fp & Top) & _ & _ & Start & Order & Roof & _) Keys (Heap & High) (Ev & Cur & Empty & Stack).
assert(Field:forall off,List.In off [8;16;168;176;232] ->gas_cell t ev off=gas_cell s ev off).
{ intros off I;unfold gas_cell;apply High;[destruct Fr as(_ & Fit & _);change(w2n ev+280<=2965299200)in Fit;rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;cbn in I;intuition lia);lia| |];intro E;apply Qz64.offset_equal in E;change(dimword 64)with 18446744073709551616 in *;cbn in I;intuition lia. }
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
End Qz1bd0.

Module Qz1bd1.
Import Base.
Import words.
Import panSem panProps.
Import ffi.
Import Ast GasLimit.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Submission.
Import Qz17 Qz1d Qz3 Qz5 Qz7e Qz22 Qz81 Qz82 Qze8 Qz869 Qz2f3 Qz8cd Qz10d5 Qz103b Qze5e Qz861 Qz93a Qz81a Qze9 Qz860 Qz82a Qz823.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Qz139e Qz12f3 Qz12f6 Qz12dd Qzcdb.
Import Qz1b94.

Import Qz1ba0.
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
Import Qzf38 Qzf3a Qzf1e Qzf23 Qzf36 Qzf41 Qzf3f Qzf2b Qzef9 Qzd6c.
Import Qzf42.
Import Qz320 Qz46b Qz34f Qz5f2 Qzf43.
Import Qzf44.
Import Qz31f Qz2f4 Qz4be Qz4d1 Qzf45 Qz34d Qz34e Qzf46 Qz516.
Import Qzf47 Qzf48 Qzefc Qze5e.
Import Qz455 Qz1c1 Qz1c2.
Import Qzf4e Qzf4b Qz65a Qz659 Qz5f7 Qzf4c Qz2f5 Qz352.
Import Qz13a2 Qz48c Qz44f Qz1c8 Qzdf8 Qzf4d.
Import SourceSemantics.
Import Qzf4d Qz865 Qz869 Qz442 Qz22 Qz437 Qz60f.
Local Opaque guestAst.


Import Qz1bab.
Import Qz1bae Qz1baf Qz22 Qz437 Qzca8 Qz17.
Import Qz1bb0 Qz1bb1 Qz1702.
Import Qz1bb2 Qz1bb6.
Import Qz1bb7 Qz1bb8 Qz1bb9 Qz1bbb Qzf95 Qzf9f Qz113c Qz1bba Qz5f Qz2b0 Qz843.
Import Qz1bbc Qz1bbf.
Import HostMemory.
Import Qz1bc0 Qz1bc1 Qz1918 Qz45b Qz461 Qz31f.
Import Qz1b9f Qz1bbd Qz45 Qz1bb1 Qz1197 Qz1bc2 Qz1bbe.
Import Qz1bc3 Qz1bd0 Qz11aa Qz11a8 Qz464 Qz50e Qzed8 Qzedd Qzedf Qzedb Qz2a5 Qzede ProtectedGlobal Qz2b2.
Section Handler.
Context {input:InputBlob} {ctxt:list (stcname * struct_info)} {s0:state 64 HostMemory.HostMemory} {k:N}.
Let start:=set_clock k s0.
Hypothesis D:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0.
Hypothesis M:mapped start.
Hypothesis Pairs:checked_live_saved_pairs start.
Variable s:state 64 HostMemory.HostMemory.
Hypothesis At:reached Qz1d.entry_call start frame_dispatch_call s.
Variables ev rec:word 64.
Hypothesis Fr:frame_record ev.
Let P:=fun x:state 64 HostMemory.HostMemory=>buffered_stack x ev rec.




End Handler.
End Qz1bd1.

Module Qz1bd2.
Import Base.
Import words.
Import panSem panProps.
Import ffi.
Import Ast GasLimit.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Submission.
Import Qz17 Qz1d Qz3 Qz5 Qz7e Qz22 Qz81 Qz82 Qze8 Qz869 Qz2f3 Qz8cd Qz10d5 Qz103b Qze5e Qz861 Qz93a Qz81a Qze9 Qz860 Qz82a Qz823.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Qz139e Qz12f3 Qz12f6 Qz12dd Qzcdb.
Import Qz1b94.

Import Qz1ba0.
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
Import Qzf38 Qzf3a Qzf1e Qzf23 Qzf36 Qzf41 Qzf3f Qzf2b Qzef9 Qzd6c.
Import Qzf42.
Import Qz320 Qz46b Qz34f Qz5f2 Qzf43.
Import Qzf44.
Import Qz31f Qz2f4 Qz4be Qz4d1 Qzf45 Qz34d Qz34e Qzf46 Qz516.
Import Qzf47 Qzf48 Qzefc Qze5e.
Import Qz455 Qz1c1 Qz1c2.
Import Qzf4e Qzf4b Qz65a Qz659 Qz5f7 Qzf4c Qz2f5 Qz352.
Import Qz13a2 Qz48c Qz44f Qz1c8 Qzdf8 Qzf4d.
Import SourceSemantics.
Import Qzf4d Qz865 Qz869 Qz442 Qz22 Qz437 Qz60f.
Local Opaque guestAst.


Import Qz1bab.
Import Qz1bae Qz1baf Qz22 Qz437 Qzca8 Qz17.
Import Qz1bb0 Qz1bb1 Qz1702.
Import Qz1bb2 Qz1bb6.
Import Qz1bb7 Qz1bb8 Qz1bb9 Qz1bbb Qzf95 Qzf9f Qz113c Qz1bba Qz5f Qz2b0 Qz843.
Import Qz1bbc Qz1bbf.
Import HostMemory.
Import Qz1bc0 Qz1bc1 Qz1918 Qz45b Qz461 Qz31f.
Import Qz1919 Qzf25 Qz1bc3 Qz1bc4 Qz1bbe Qz1bbd Qz11aa Qz11a8 Qz1197.
Import lemmas.
Import Qz1bc5 Qz1015 Qz106 Qze2 Qz1bc6 Qz1bc9 Qzfb8 Qz1b Qz18fe Qz7f Qz2e4 Qz152 Qzd91 Qzda Qz472 Qz126 Qz125 Qz4e9 Qz1401 Qz45e Qzfbe Qz1412 Qzf97 Qz843 Qzfad.
Import Qz1bcb Qz100e Qz100d Qz4c1 Qz1bcd.
Import Qz1bce Qzf44 Qz1bcf Qz62f Qz1c6 Qz2c4 Qz1bd1.
Definition mcopy_body:=function_body guestFn_op_mcopy.
Definition mcopy_mark(p:prog 64):=match p with
|panLang.Call(Some(None,None)) f [dst;src;Var Local n]=>bool_decide(f=strlit "memcpy") &&bool_decide(n=strlit "n") &&
(match dst with Var Local tmp=>bool_decide(tmp=strlit "tmp")|_=>false end ||
match src with Var Local tmp=>bool_decide(tmp=strlit "tmp")|_=>false end)
|_=>false end.
Lemma mcopy_mark_call p:mcopy_mark p=true ->exists args,p=panLang.Call(Some(None,None))(strlit "memcpy")args.
Proof. unfold mcopy_mark;repeat match goal with |-context[match ?v with _=>_ end]=>destruct v end;try discriminate;rewrite !andb_true_iff;intros((E & _) & _);apply bool_decide_spec in E;subst;eauto. Qed.
Definition mcopy_helpers:=Eval vm_compute in grow_preparation 16(source_callees mcopy_body).
Definition mcopy_member:=Qz2bf.member_name mcopy_helpers.


Example mcopy_scope:forallb(excluded_entry mcopy_mark mcopy_member)(functions guestAst)=true /\
forallb(excluded_entry(fun _=>false)mcopy_member)(functions guestAst)=true /\excludes_site(fun _=>false)mcopy_member mcopy_body=true.
Proof. vm_compute;repeat split;reflexivity. Qed.


Example mcopy_lookup:FLOOKUP guest_table(strlit "op_mcopy")=Some([],(mcopy_body,One)).
Proof. vm_compute;reflexivity. Qed.
End Qz1bd2.

Module Qz1bd3.
Import Base.
Import words.
Import panSem panProps.
Import ffi.
Import Ast GasLimit.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Submission.
Import Qz17 Qz1d Qz3 Qz5 Qz7e Qz22 Qz81 Qz82 Qze8 Qz869 Qz2f3 Qz8cd Qz10d5 Qz103b Qze5e Qz861 Qz93a Qz81a Qze9 Qz860 Qz82a Qz823.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Qz139e Qz12f3 Qz12f6 Qz12dd Qzcdb.
Import Qz1b94.

Import Qz1ba0.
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
Import Qzf38 Qzf3a Qzf1e Qzf23 Qzf36 Qzf41 Qzf3f Qzf2b Qzef9 Qzd6c.
Import Qzf42.
Import Qz320 Qz46b Qz34f Qz5f2 Qzf43.
Import Qzf44.
Import Qz31f Qz2f4 Qz4be Qz4d1 Qzf45 Qz34d Qz34e Qzf46 Qz516.
Import Qzf47 Qzf48 Qzefc Qze5e.
Import Qz455 Qz1c1 Qz1c2.
Import Qzf4e Qzf4b Qz65a Qz659 Qz5f7 Qzf4c Qz2f5 Qz352.
Import Qz13a2 Qz48c Qz44f Qz1c8 Qzdf8 Qzf4d.
Import SourceSemantics.
Import Qzf4d Qz865 Qz869 Qz442 Qz22 Qz437 Qz60f.
Local Opaque guestAst.


Import Qz1bab.
Import Qz1bae Qz1baf Qz22 Qz437 Qzca8 Qz17.
Import Qz1bb0 Qz1bb1 Qz1702.
Import Qz1bb2 Qz1bb6.
Import Qz1bb7 Qz1bb8 Qz1bb9 Qz1bbb Qzf95 Qzf9f Qz113c Qz1bba Qz5f Qz2b0 Qz843.
Import Qz1bbc Qz1bbf.
Import HostMemory.
Import Qz1bc0 Qz1bc1 Qz1918 Qz45b Qz461 Qz31f.
Import Qz1919 Qzf25 Qz1bc3 Qz1bc4 Qz1bbe Qz1bbd Qz11aa Qz11a8 Qz1197.
Import lemmas.
Import Qz1bc5 Qz1015 Qz106 Qze2 Qz1bc6 Qz1bc9 Qzfb8 Qz1b Qz18fe Qz7f Qz2e4 Qz152 Qzd91 Qzda Qz472 Qz126 Qz125 Qz4e9 Qz1401 Qz45e Qzfbe Qz1412 Qzf97 Qz843 Qzfad.
Import Qz1bcb Qz100e Qz100d Qz4c1 Qz1bcd.
Import Qz1bce Qzf44 Qz1bcf Qz62f Qz1c6 Qz2c4 Qz1bd1.
Import Qz1bd2 Qz2a5.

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
End Qz1bd3.

Module Qz1bd4.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Qz5 Qz3 Qz7e Qz51 Qz45b Qz45f Qz460.
Open Scope N_scope.
Local Opaque evaluate.

Section local_rules.
Context {F:Type}(post:state 64 F->Prop).
Hypothesis same:forall s t,memory_globals t=memory_globals s ->post s ->post t.
Lemma discard_flow f args (s t:state 64 F) r:
(forall b ls sh o u,Qz7e.entry_call s f args b ls sh ->evaluate(b,set_locals ls(dec_clock s))=(o,u) ->
finish_or_error o ->post u) ->
evaluate(panLang.Call(Some(None,None))f args,s)=(r,t) ->launch_flow r ->post t.
Proof.
intros Fn E Flow;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A in E;[|injection E as <- <-;contradiction].
destruct(lookup_code _ _ _)as[[b[ls rt]]|]eqn:L in E;[|injection E as <- <-;contradiction].
destruct(clock s=?0)eqn:Tick in E;[injection E as <- <-;contradiction|apply N.eqb_neq in Tick];rewrite fix_clock_evaluate in E.
assert(Enter:Qz7e.entry_call s f args b ls rt)by(exists vs;auto).
destruct(evaluate(b,_))as[[res|]u]eqn:B in E;[destruct res as[| | | |v|tag exn|evt]|];try solve[injection E as <- <-;contradiction].
- destruct(negb _)in E;[injection E as <- <-;contradiction|injection E as <- <-];exact(same u (set_locals(locals s)u) eq_refl (Fn _ _ _ _ _ Enter B I)).
- injection E as <- <-;match goal with |-post ?endp=>exact(same u endp eq_refl (Fn _ _ _ _ _ Enter B Flow))end.
Qed.
Lemma binding_flow key sh f args tail (s t:state 64 F) r:
(forall b ls rt,Qz7e.entry_call s f args b ls rt ->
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
End Qz1bd4.

Module Qz1bd5.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import Qz16a0 Qz12f8 Qz5ea Qz5eb Qz891 Qzd2f Qz17 Qz1d Qz5 Qz3 Qz22 Qz437 Qz7e Qz162 Qz4b.
Open Scope N_scope.
Definition blob_price_binding(p:prog 64):=match p with
|DecCall _ _ name _ _=>bool_decide(name=strlit "taylor_exponential")|_=>false end.
Lemma initialized_blob_observer:
digit_observer_checked blob_price_binding=true /\blob_price_binding blob_price_body=true.
Proof. vm_compute;split;reflexivity. Qed.
Theorem initialized_blob_words input ctxt s0 k en t pl rv:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
digit_workspace_before start pl ->reached Qz1d.entry_call start blob_price_body en ->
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
End Qz1bd5.

Module Qz1bd6.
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
Import Qzdef Qzd6b Qzd77 Qzde9 Qz17 Qz2f5 ProtectedGlobal Qz2b7 Qz162 Qz4b Qz1a3.
Import Qze5f Qz2d9.
Import Qz7f Qz1a8 Qz4fa Qzed3 Qz4f4 Qz4eb Qzdb Qz46.
Import Qzed4 Qzed6 Qzdff Qz1a2 Qz461 Qz31f Qzdf8 Qzdfe Qz45b Qz2ff Qz106 Qze2 Qz19d.
Import Qzed7 Qzed8 Qz2df Qz2b2 Qz1bf Qzed2 Qz10 Qzc Qz45f Qz51.
Import Qzede Qzedf Qzedb Qzedd.
Local Opaque guest_table guestAst evaluate dispatcher.
Import Qzf00.
Import Qzf02 Qz50d Qz509 Qz718 Qz50b Qz1ad Qzf03 Qz64 Qz50e.
Import Qz4eb Qz4f0 Qzd8 Qze4 Qz4ed Qzedb Qz4d Qz3c Qza4.
Import asm.
Import lemmas.
Import Qzf23 Qzf1e Qzf04.
Import Qzf2c Qzf2d Qzf2f Qz466 Qz4c5 Qz4bf Qz2f4 Qz4c4 Qz2bf.
Import Qzf30 Qz13fb Qz13fc Qz13e9 Qzef9 Qz13e8.
Import Qz13cb Qz13cc Qz1403 Qz13d2 Qz13be Qz1219 Qzf2e Qz464 Qz865.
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
Import Qz3 Qz5 Qz1 Qz2bf Qz2a5 Qz2b8 Qz90 Qz9df Qzd89 Qz39b Qze5 Qz46 Qzdb Qzd8a Qzd8d Qz251 Qz2a3 Qz1bf Qz1c5 Qz7e Qz50.
Open Scope N_scope.
Import Parameters.
Import Qzdef Qzd6b Qzd77 Qzde9 Qz17 Qz2f5 ProtectedGlobal Qz2b7 Qz162 Qz4b Qz1a3.
Import Qze5f Qz2d9.
Import Qz7f Qz1a8 Qz4fa Qzed3 Qz4f4 Qz4eb Qzdb Qz46.
Import Qzed4 Qzed6 Qzdff Qz1a2 Qz461 Qz31f Qzdf8 Qzdfe Qz45b Qz2ff Qz106 Qze2 Qz19d.
Import Qzed7 Qzed8 Qz2df Qz2b2 Qz1bf Qzed2 Qz10 Qzc Qz45f Qz51.
Import Qzede Qzedf Qzedb Qzedd.
Local Opaque guest_table guestAst evaluate dispatcher.
Import Qzef8.
Import Qzf05 Qzf00.
Import Qzf08 Qzf41 Qzf40.
Import Qz1218 Qz2f0 Qz4c Qz2da Qz352 Qzd8c Qzef9 Qz950 Qz4ab Qz2e4.
Import Qz1219 Qz13c4 Qz250 Qz1c2 Qz64.
Import Qz13c5 Qz13c7 Qz13be.
Import Qz13cd Qz13cc Qz13ce Qz13cb Qz44e Qz2cd Qz13a3 Qzed0 Qz2cb Qz13cf Qz13d1.
Import Qz13d2 Qz13d3 Qz13d6 Qz62f Qz60f Qz13c1 Qzf43 Qz1d Qz19d Qz437 Qzf Qz22 Qz2c4 Qz5f Qz1c6.
Import SourceSemantics.

Import Qz13ea Qz13eb.
Import Qz13ec Qz1402 Qz13fa Qz484 Qz481 Qz1401 Qzf2b.
Import Qz1403 Qz1bd6 Qz13ff Qzf30.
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
End Qz1bd7.

Module Qz1bd8.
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
Import Qzdef Qzd6b Qzd77 Qzde9 Qz17 Qz2f5 ProtectedGlobal Qz2b7 Qz162 Qz4b Qz1a3.
Import Qze5f Qz2d9.
Import Qz7f Qz1a8 Qz4fa Qzed3 Qz4f4 Qz4eb Qzdb Qz46.
Import Qzed4 Qzed6 Qzdff Qz1a2 Qz461 Qz31f Qzdf8 Qzdfe Qz45b Qz2ff Qz106 Qze2 Qz19d.
Import Qzed7 Qzed8 Qz2df Qz2b2 Qz1bf Qzed2 Qz10 Qzc Qz45f Qz51.
Import Qzede Qzedf Qzedb Qzedd.
Local Opaque guest_table guestAst evaluate dispatcher.
Import Qzef8.
Import Qzf05 Qzf00.
Import Qzf08 Qzf41 Qzf40.
Import Qz1218 Qz2f0 Qz4c Qz2da Qz352 Qzd8c Qzef9 Qz950 Qz4ab Qz2e4.
Import Qz1219 Qz13c4 Qz250 Qz1c2 Qz64.
Import Qz13c5 Qz13c7 Qz13be.
Import Qz13cd Qz13cc Qz13ce Qz13cb Qz44e Qz2cd Qz13a3 Qzed0 Qz2cb Qz13cf Qz13d1.
Import Qz13d2 Qz13d3 Qz13d6 Qz62f Qz60f Qz13c1 Qzf43 Qz1d Qz19d Qz437 Qzf Qz22 Qz2c4 Qz5f Qz1c6.
Import SourceSemantics.

Import Qz1b66 Qz1b67 Qz463 Qz1100 Qz13bf Qz96b Qz96c Qz2e3.
Import Qz1b68 Qz1bd7 Qz13ff Qz1403.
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
Import Qz3 Qz5 Qz1 Qz2bf Qz2a5 Qz2b8 Qz90 Qz9df Qzd89 Qz39b Qze5 Qz46 Qzdb Qzd8a Qzd8d Qz251 Qz2a3 Qz1bf Qz1c5 Qz7e Qz50.
Open Scope N_scope.
Import Parameters.
Import Qzdef Qzd6b Qzd77 Qzde9 Qz17 Qz2f5 ProtectedGlobal Qz2b7 Qz162 Qz4b Qz1a3.
Import Qze5f Qz2d9.
Import Qz7f Qz1a8 Qz4fa Qzed3 Qz4f4 Qz4eb Qzdb Qz46.
Import Qzed4 Qzed6 Qzdff Qz1a2 Qz461 Qz31f Qzdf8 Qzdfe Qz45b Qz2ff Qz106 Qze2 Qz19d.
Import Qzed7 Qzed8 Qz2df Qz2b2 Qz1bf Qzed2 Qz10 Qzc Qz45f Qz51.
Import Qzede Qzedf Qzedb Qzedd.
Local Opaque guest_table guestAst evaluate dispatcher.
Import Qzf00.
Import Qzf02 Qz50d Qz509 Qz718 Qz50b Qz1ad Qzf03 Qz64 Qz50e.
Import Qz4eb Qz4f0 Qzd8 Qze4 Qz4ed Qzedb Qz4d Qz3c Qza4.
Import asm.
Import lemmas.
Import Qzf23 Qzf1e Qzf04.
Import Qzf2c Qzf2d Qzf2f Qz466 Qz4c5 Qz4bf Qz2f4 Qz4c4 Qz2bf.
Import Qzf30 Qz13fb Qz13fc Qz13e9 Qzef9 Qz13e8.
Import Qz13cb Qz13cc Qz1403 Qz13d2 Qz13be Qz1219 Qzf2e Qz464 Qz865.
Import Qz1bd8 Qz2cd Qz2d4 Qz1bd6.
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
Proof. intros Fr Keep;unfold spendable,Qz2cd.cell_nat;rewrite !(scratch_frame_slots s t ev Fr Keep) by lia;reflexivity. Qed.
End Qz1bd9.

Module Qz1bda.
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
Import Qzdef Qzd6b Qzd77 Qzde9 Qz17 Qz2f5 ProtectedGlobal Qz2b7 Qz162 Qz4b Qz1a3.
Import Qze5f Qzed2 Qz2df Qz2b2 Qz2d9 Qzc Qz10.
Import Qz7f Qz1a8 Qz4fa Qz45b Qzed3 Qz4f4 Qz4eb Qzdb Qz46.
Import Qzeda Qzed9 Qzed4 Qz4f8.
Import Qzf20 Qzf21 Qzf1e Qzedb Qze5 Qz64.
Import Qz51 Qz152 Qz2e4 Qzdff Qz113c Qzedf Qz843 Qzede.
Import Qz2cd Qz2d4 Qz1a6 Qz251.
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
unfold spendable,Qz2cd.cell_nat;now rewrite !Slots by auto.
Qed.
End Qz1bda.

Module Qz1bdb.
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
Import Qz2cb Qz125 Qzdb Qz5 Qz3 Qz1 Qz1c2 Qz1bf Qz50 Qz90 Qzc Qz3c.
Import Qz2cc Qz2ca Qz1c5 Qz251 Qz2c9.
Import Qz150 Qz2b5 Qz152.
Import Qz2cd Qz2cf.
Import Qz2d0.
Import Qz1c6 Qz2d1 Qz2d2 Qz2d3 Qz2c0 Qz7e Qz2c1.
Import Qz2a5 ProtectedGlobal Qz1c1 Qz2d5 Qz2d8 Qz2d4.
Import Qz2d9 Qz2da Qz2db Qz2ce.
Import Qz2e3 Qz2e4 Qz17 Qz2de Qz2a6 Qz2b2 Qz46.
Import Qz7f Qz124 Qz1a6 Qze5 Qz64 Qzd8a.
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
unfold spendable,Qz2cd.cell_nat;rewrite Keep,R;change(gas_cell t ev 64=panSem.Word after)in A;rewrite A;lia.
Qed.
Lemma advance_spendable {F}(s t:state 64 F) ev rv:
active_child s ev ->evaluate(function_body guestFn_pc_add,s)=(Some(panSem.Return rv),t) ->
spendable t ev=spendable s ev.
Proof.
intros Ev Run;unfold spendable,Qz2cd.cell_nat,gas_cell.
rewrite(proj1(pc_add_keeps_gas s t ev rv Ev Run)).
rewrite(proj1(pc_add_keeps_slot s t ev rv 192 ltac:(vm_compute;reflexivity) ltac:(discriminate) Ev Run));reflexivity.
Qed.
End Qz1bdb.

Module Qz1bdc.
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
Import Qzdef Qzd6b Qzd77 Qzde9 Qz17 Qz2f5 ProtectedGlobal Qz2b7 Qz162 Qz4b Qz1a3.
Import Qze5f Qz2d9.
Import Qz7f Qz1a8 Qz4fa Qzed3 Qz4f4 Qz4eb Qzdb Qz46.
Import Qzed4 Qzed6 Qzdff Qz1a2 Qz461 Qz31f Qzdf8 Qzdfe Qz45b Qz2ff Qz106 Qze2 Qz19d.
Import Qzed7 Qzed8 Qz2df Qz2b2 Qz1bf Qzed2 Qz10 Qzc Qz45f Qz51.
Import Qzede Qzedf Qzedb Qzedd.
Local Opaque guest_table guestAst evaluate dispatcher.
Import Qzf00 Qz50e.
Import Qz13e8 Qzeda Qz4f8 Qzef9 Qz2b8 Qzedb ProtectedGlobal Qz2b2.
Example checked_stack_catalog_keys:forallb(fun k=>forallb(preserves_key k 7)effect_helpers)catalog_leaf_keys=true.
Proof. vm_compute;reflexivity. Qed.
Import Qz13e9 Qz1bda Qz1bdb Qz2d4 Qz2cd Qz64 Qz4fa Qz1a8 Qz484 Qz124.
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
unfold spendable,Qz2cd.cell_nat,gas_cell;rewrite !Keep by(intro Eq;apply offset_equal in Eq;try reflexivity;discriminate).
reflexivity.
+ pose proof(pop_exception_memory en z tag ex (proj1 Mx) Body)as Eq.
unfold spendable,Qz2cd.cell_nat,gas_cell;rewrite(f_equal fst Eq:memory z=memory en);reflexivity.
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
unfold spendable,Qz2cd.cell_nat,gas_cell;rewrite(f_equal fst Eq:memory y=memory x);exact Bal. }
refine(checked_effects_sound stmt s P Transport _ (checked_function_invocation stmt s P Transport neutral_stack_call _ M fuel) M stmt Static s r t (reached_root _ _) (conj Live eq_refl) Run Flow).
exact(neutral_stack_invocation stmt s ev rec (spendable s ev) M Fr).
Qed.
End Qz1bdc.

Module Qz1bdd.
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
Import Qzdef Qzd6b Qzd77 Qzde9 Qz17 Qz2f5 ProtectedGlobal Qz2b7 Qz162 Qz4b Qz1a3.
Import Qze5f Qz2d9.
Import Qz7f Qz1a8 Qz4fa Qzed3 Qz4f4 Qz4eb Qzdb Qz46.
Import Qzed4 Qzed6 Qzdff Qz1a2 Qz461 Qz31f Qzdf8 Qzdfe Qz45b Qz2ff Qz106 Qze2 Qz19d.
Import Qzed7 Qzed8 Qz2df Qz2b2 Qz1bf Qzed2 Qz10 Qzc Qz45f Qz51.
Import Qzede Qzedf Qzedb Qzedd.
Local Opaque guest_table guestAst evaluate dispatcher.
Import Qzf00.
Import Qzf02 Qz50d Qz509 Qz718 Qz50b Qz1ad Qza4 Qzf03 Qz64 Qz50e.
Import Qz13e9 Qz13e8 Qzef9.
Import Qzf31 Qzf33.
Import SourceSemantics.
Import Qz12f8 Qz1bd5 Qz437 Qz22 Qz5ea Qz5eb Qz169f Qz1bd9 Qz1403 Qz1bd6 Qz1bdc Qz2d4 Qz2cd.
Definition calldata_buffer_head(p:prog 64):=match p with
|DecCall mark _ f [] (DecCall tmp _ g [panLang.Const w] _)=>bool_decide(mark=strlit "mark") &&bool_decide(tmp=strlit "tmp") &&
bool_decide(f=strlit "heap_mark") &&bool_decide(g=strlit "alloc") &&bool_decide(w=n2w 32)
|_=>false end.
Example calldata_buffer_observed:digit_observer_checked calldata_buffer_head=true /\calldata_buffer_head calldata_suffix=true.
Proof. vm_compute;split;reflexivity. Qed.
Lemma calldata_to_push input ctxt s0 k s t r:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1d.entry_call start calldata_suffix s ->evaluate(calldata_suffix,s)=(r,t) ->finish_or_error r ->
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
End Qz1bdd.

Module Qz1bde.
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
Import Qzdef Qzd6b Qzd77 Qzde9 Qz17 Qz2f5 ProtectedGlobal Qz2b7 Qz162 Qz4b Qz1a3.
Import Qze5f Qz2d9.
Import Qz7f Qz1a8 Qz4fa Qzed3 Qz4f4 Qz4eb Qzdb Qz46.
Import Qzed4 Qzed6 Qzdff Qz1a2 Qz461 Qz31f Qzdf8 Qzdfe Qz45b Qz2ff Qz106 Qze2 Qz19d.
Import Qzed7 Qzed8 Qz2df Qz2b2 Qz1bf Qzed2 Qz10 Qzc Qz45f Qz51.
Import Qzede Qzedf Qzedb Qzedd.
Local Opaque guest_table guestAst evaluate dispatcher.
Import Qzf00 Qz50e.
Import Qz13e8 Qzeda Qz4f8 Qzef9 Qz2b8 Qzedb ProtectedGlobal Qz2b2.
Example checked_stack_catalog_keys:forallb(fun k=>forallb(preserves_key k 7)effect_helpers)catalog_leaf_keys=true.
Proof. vm_compute;reflexivity. Qed.
Import Qz13e9 Qz1bda Qz1bdb Qz2d4 Qz2cd Qz4fa Qz1a8 Qz484.
Import Qz1bdc Qz7f Qz1a6 Qze5 Qz64 Qz126 Qz707 Qz124 Qz1c5 Qz1c2 Qz251 Qza8.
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
End Qz1bde.

Module Qz1bdf.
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
Import Qzdef Qzd6b Qzd77 Qzde9 Qz17 Qz2f5 ProtectedGlobal Qz2b7 Qz162 Qz4b Qz1a3.
Import Qze5f Qz2d9.
Import Qz7f Qz1a8 Qz4fa Qzed3 Qz4f4 Qz4eb Qzdb Qz46.
Import Qzed4 Qzed6 Qzdff Qz1a2 Qz461 Qz31f Qzdf8 Qzdfe Qz45b Qz2ff Qz106 Qze2 Qz19d.
Import Qzed7 Qzed8 Qz2df Qz2b2 Qz1bf Qzed2 Qz10 Qzc Qz45f Qz51.
Import Qzede Qzedf Qzedb Qzedd.
Local Opaque guest_table guestAst evaluate dispatcher.
Import Qzf00 Qz50e.
Import Qz13e8 Qzeda Qz4f8 Qzef9 Qz2b8 Qzedb ProtectedGlobal Qz2b2.
Example checked_stack_catalog_keys:forallb(fun k=>forallb(preserves_key k 7)effect_helpers)catalog_leaf_keys=true.
Proof. vm_compute;reflexivity. Qed.
Import Qz13e9 Qz1bda Qz1bdb Qz2d4 Qz2cd Qz4fa Qz1a8 Qz484.
Import Qz1bdc Qz7f Qz1a6 Qze5 Qz64 Qz126 Qz707 Qz124 Qz1c5 Qz1c2 Qz251 Qza8.
Import Qz1bde Qz63 Qz4e9 Qzf07 Qz125.
Import Qz3c.
Import Qz82e.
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
{ unfold spendable,Qz2cd.cell_nat,gas_cell;rewrite !Cells by(intro Eq;apply offset_equal in Eq;try reflexivity;discriminate);reflexivity. }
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
change(spendable z ev+fee<=spendable s ev);unfold spendable,Qz2cd.cell_nat,gas_cell;rewrite Mem;exact Pay.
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
End Qz1bdf.

Module Qz1be0.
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
Import Qzede Qzedb Qzef9 Qz50 Qz51 Qz17 Qz1d Qz464 Qz19d Qz3 Qz5 Qze5 Qz46 Qzdb Qz2b2 Qzd8a Qz4eb Qz45f Qz45b Qzed6 Qzdff Qzed7 Qz1c2 Qz1 Qz1a2 Qz7e Qz125 Qz13ee Qz13f1 Qz13f0 Qz13f7 Qz13f3 Qz13f6 Qz13f5 Qz13f4 Qz13f2 Qz13ef Qz192 Qz509 Qz90 Qz2c9 Qz1bf Qzf05 Qzf04 Qz1ad Qz7f Qzedd Qz3c Qz152 Qz31f Qz2d1.
Import Qz196 Qz13f9 Qz2e4.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz126 Qz1bde Qz1bdc Qz13ea Qz13fa Qz1402 Qz2d4 Qz2cd Qz1bdf Qzf07 Qz251.
Definition swap_gas_state {F} ev rec amount(s:state 64 F):=startup_stack s ev rec /\spendable s ev=amount.
Lemma swap_gas_data {F}(s t:state 64 F) ev rec amount:memory_globals t=memory_globals s ->
swap_gas_state ev rec amount s ->swap_gas_state ev rec amount t.
Proof. intros Eq (St & Bal);split;[exact(startup_stack_data s t ev rec Eq St)|].
unfold spendable,Qz2cd.cell_nat,gas_cell;rewrite(f_equal fst Eq:memory t=memory s);exact Bal. Qed.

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
+ unfold spendable,Qz2cd.cell_nat;rewrite !Slots by lia;exact Balance.
- injection E as <- <-;change(tag=strlit "EvmErr")in Flow;subst tag.
exfalso;exact(Qz484.evm_error_free_sound (fun _=>false)(fun _ Bad=>False_rect _ ltac:(discriminate Bad)) (function_body guestFn_stack_swap_positions) eq_refl en u _ (proj1 M) Body).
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
End Qz1be0.

Module Qz1be1.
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
Import Qz7e Qz19d Qz1a3 Qz1d Qz3 Qz5 Qz22 Qz17 Qz2f5 Qz46b Qz9e5 Qz4b.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.
Import Qzd02 Qz1987 Qz1702 Qz99b Qz9ed Qz464 Qz31f Qz7e Qz1919 Qz1918 Qz2f9 Qz45b.
Definition ancestor_call_mark(p:prog 64):=match p with panLang.Call _ f _|DecCall _ _ f _ _=>bool_decide(f=strlit "track_ancestor_access")|_=>false end.
Definition before_ancestor f:=before_driver_init f &&negb(bool_decide(f=strlit "op_blockhash") || bool_decide(f=strlit "op_dispatch")).
Example ancestor_after_init:
forallb(cut_entry tail_marker ancestor_call_mark before_ancestor)(functions guestAst)=true /\
before_cut tail_marker ancestor_call_mark before_ancestor Qz1d.entry_call=true.
Proof. vm_compute;split;reflexivity. Qed.
Lemma ancestor_caller_bounds input ctxt s0 k site args x:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1d.entry_call start site x ->calls_here site(strlit "track_ancestor_access")args ->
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
reached Qz1d.entry_call start site x ->calls_here site(strlit "track_ancestor_access")args ->
Qz7e.entry_call x(strlit "track_ancestor_access")args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(r,z) ->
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
End Qz1be1.

Module Qz1be2.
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
Import Qzdef Qzd6b Qzd77 Qzde9 Qz17 Qz2f5 ProtectedGlobal Qz2b7 Qz162 Qz4b Qz1a3.
Import Qze5f Qz2d9.
Import Qz7f Qz1a8 Qz4fa Qzed3 Qz4f4 Qz4eb Qzdb Qz46.
Import Qzed4 Qzed6 Qzdff Qz1a2 Qz461 Qz31f Qzdf8 Qzdfe Qz45b Qz2ff Qz106 Qze2 Qz19d.
Import Qzed7 Qzed8 Qz2df Qz2b2 Qz1bf Qzed2 Qz10 Qzc Qz45f Qz51.
Import Qzede Qzedf Qzedb Qzedd.
Local Opaque guest_table guestAst evaluate dispatcher.
Import Qzf00.
Import Qzf02 Qz50d Qz509 Qz718 Qz50b Qz1ad Qzf03 Qz64 Qz50e.
Import Qz4eb Qz4f0 Qzd8 Qze4 Qz4ed Qzedb Qz4d Qz3c Qza4.
Import asm.
Import lemmas.
Import Qzf23 Qzf1e Qzf04.
Import Qzf2c Qzf2d Qzf2f Qz466 Qz4c5 Qz4bf Qz2f4 Qz4c4 Qz2bf.
Import Qzf30 Qz13fb Qz13fc Qz13e9 Qzef9 Qz13e8.
Import Qz13cb Qz13cc Qz1403 Qz13d2 Qz13be Qz1219 Qzf2e Qz464 Qz865.
Import SourceSemantics.
Import Qz16a0 Qz1bb5 Qz1b9c Qz1bd5 Qz12f8 Qz5ea Qz5eb Qz169f Qz1918 Qz978 Qz484 Qz40a Qz22 Qz437 Qz2f5.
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
reached Qz1d.entry_call start(arithmetic_kernel wide)s ->evaluate(arithmetic_kernel wide,s)=(r,t) ->finish_or_error r ->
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
End Qz1be2.

Module Qz1be3.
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
Import Qzdef Qzd6b Qzd77 Qzde9 Qz17 Qz2f5 ProtectedGlobal Qz2b7 Qz162 Qz4b Qz1a3.
Import Qze5f Qz2d9.
Import Qz7f Qz1a8 Qz4fa Qzed3 Qz4f4 Qz4eb Qzdb Qz46.
Import Qzed4 Qzed6 Qzdff Qz1a2 Qz461 Qz31f Qzdf8 Qzdfe Qz45b Qz2ff Qz106 Qze2 Qz19d.
Import Qzed7 Qzed8 Qz2df Qz2b2 Qz1bf Qzed2 Qz10 Qzc Qz45f Qz51.
Import Qzede Qzedf Qzedb Qzedd.
Local Opaque guest_table guestAst evaluate dispatcher.
Import Qzf00.
Import Qzf02 Qz50d Qz509 Qz718 Qz50b Qz1ad Qzf03 Qz64 Qz50e.
Import Qz4eb Qz4f0 Qzd8 Qze4 Qz4ed Qzedb Qz4d Qz3c Qza4.
Import asm.
Import lemmas.
Import Qzf23 Qzf1e Qzf04.
Import Qzf2c Qzf2d Qzf2f Qz466 Qz4c5 Qz4bf Qz2f4 Qz4c4 Qz2bf.
Import Qzf30 Qz13fb Qz13fc Qz13e9 Qzef9 Qz13e8.
Import Qz13cb Qz13cc Qz1403 Qz13d2 Qz13be Qz1219 Qzf2e Qz464 Qz865.
Import SourceSemantics.
Import Qz1be1 Qz1be2 Qz1bd9 Qz22 Qz437 Qz13ce Qz1403 Qz1bd6.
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
reached Qz1d.entry_call start root origin ->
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
assert(Body:reached Qz1d.entry_call start(arithmetic_kernel op)(set_locals ls(dec_clock x))).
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
reached Qz1d.entry_call start dispatcher s ->priced_arithmetic_byte op=true ->has_word s(strlit "op")op ->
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
Import Qz3 Qz5 Qz1 Qz2bf Qz2a5 Qz2b8 Qz90 Qz9df Qzd89 Qz39b Qze5 Qz46 Qzdb Qzd8a Qzd8d Qz251 Qz2a3 Qz1bf Qz1c5 Qz7e Qz50.
Open Scope N_scope.
Import Parameters.
Import Qzdef Qzd6b Qzd77 Qzde9 Qz17 Qz2f5 ProtectedGlobal Qz2b7 Qz162 Qz4b Qz1a3.
Import Qze5f Qz2d9.
Import Qz7f Qz1a8 Qz4fa Qzed3 Qz4f4 Qz4eb Qzdb Qz46.
Import Qzed4 Qzed6 Qzdff Qz1a2 Qz461 Qz31f Qzdf8 Qzdfe Qz45b Qz2ff Qz106 Qze2 Qz19d.
Import Qzed7 Qzed8 Qz2df Qz2b2 Qz1bf Qzed2 Qz10 Qzc Qz45f Qz51.
Import Qzede Qzedf Qzedb Qzedd.
Local Opaque guest_table guestAst evaluate dispatcher.
Import Qzf00.
Import Qzf02 Qz50d Qz509 Qz718 Qz50b Qz1ad Qzf03 Qz64 Qz50e.
Import Qz4eb Qz4f0 Qzd8 Qze4 Qz4ed Qzedb Qz4d Qz3c Qza4.
Import asm.
Import lemmas.
Import Qzf23 Qzf1e Qzf04.
Import Qzf2c Qzf2d Qzf2f Qz466 Qz4c5 Qz4bf Qz2f4 Qz4c4 Qz2bf.
Import Qzf30 Qz13fb Qz13fc Qz13e9 Qzef9 Qz13e8.
Import Qz13cb Qz13cc Qz1403 Qz13d2 Qz13be Qz1219 Qzf2e Qz464 Qz865.
Import SourceSemantics.
Import Qz1be3 Qz1bd9 Qz22 Qz437 Qz1bdc Qz2d4 Qz2cd Qz1be0 Qz1bde Qz1bdf Qz126.
Definition workspace_suffix:=invariant_check (checked_effects(effect_function neutral_stack_call 2))(effect_function workspace_call 5).
Lemma workspace_suffix_gas input ctxt s0 k p s t ev rec v:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1d.entry_call start p s ->workspace_suffix p=true ->frame_record ev ->startup_stack s ev rec ->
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
forall p s t v ev rec fee,reached Qz1d.entry_call start p s ->workspace_charge_quote depth p=Some fee ->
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
End Qz1be4.

Module Qz1be5.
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
Import Qzdef Qzd6b Qzd77 Qzde9 Qz17 Qz2f5 ProtectedGlobal Qz2b7 Qz162 Qz4b Qz1a3.
Import Qze5f Qz2d9.
Import Qz7f Qz1a8 Qz4fa Qzed3 Qz4f4 Qz4eb Qzdb Qz46.
Import Qzed4 Qzed6 Qzdff Qz1a2 Qz461 Qz31f Qzdf8 Qzdfe Qz45b Qz2ff Qz106 Qze2 Qz19d.
Import Qzed7 Qzed8 Qz2df Qz2b2 Qz1bf Qzed2 Qz10 Qzc Qz45f Qz51.
Import Qzede Qzedf Qzedb Qzedd.
Local Opaque guest_table guestAst evaluate dispatcher.
Import Qzf00.
Import Qzf02 Qz50d Qz509 Qz718 Qz50b Qz1ad Qza4 Qzf03 Qz64 Qz50e.
Import Qz13e9 Qz13e8 Qzef9.
Import Qzf31 Qzf33.
Import SourceSemantics.
Import Qz12f8 Qz1bd5 Qz437 Qz22 Qz5ea Qz5eb Qz169f Qz1bd9 Qz1403 Qz1bdc Qz2d4 Qz2cd.
Import Qz1bdd Qz461 Qz464 Qz4ef Qz1b Qz25a Qz1a5 Qz1be0 Qz1bde Qz1bdf Qz1bd6 Qz1c5 Qz126.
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
preserves_phrase Qz1d.entry_call start P calldata_after_fee.
Proof.
intros D start Same Scratch Tail.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
apply preserves_decl;[exact Same|].
apply preserves_bound_call;[exact Same| |].
- intros x body ls rt r z At Px Enter Run Flow;destruct Enter as(vs & _ & Look & _);pose proof(path_mapped _ _ _ _ M At)as Mx.
rewrite(proj1 Mx)in Look;apply(Same x z);[exact(arithmetic_reader_sound 5 (strlit "sat_word") eq_refl vs body ls rt Look (set_locals ls(dec_clock x)) z r (proj1 Mx) Run)|exact Px].
- change(preserves_phrase Qz1d.entry_call start P calldata_suffix).
intros x r y At Px Run Flow;destruct r as[o|];[|exfalso;exact(calldata_suffix_exits _ _ Run)].
destruct(calldata_to_push input ctxt s0 k x y (Some o) D At Run Flow)as(u & z & Mu & Gu & Wu & Push & End).
exact(Same z y End(Tail u z _ Mu(Scratch x u Gu Wu Px)Push Flow)).
Qed.

Import Qz13cb Qz13cc Qz13d2 Qz13d1 Qz1403 Qz466 Qzf32 Qzed6 Qzdff Qz1be4.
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
preserves_phrase Qz1d.entry_call start(fun x=>bank_words origin x ev rec)(function_body guestFn_op_calldataload).
Proof.
intros D start Fr Gap;set(P:=fun x=>bank_words origin x ev rec).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
assert(Ord:forall p,checked_effects(effect_function stack_effect 2)p=true ->preserves_phrase Qz1d.entry_call start P p).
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
reached Qz1d.entry_call start(function_body guestFn_op_calldataload)s ->mapped s ->frame_record ev ->startup_stack s ev rec ->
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
End Qz1be5.

Module Qz1be6.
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
Import Qzdef Qzd6b Qzd77 Qzde9 Qz17 Qz2f5 ProtectedGlobal Qz2b7 Qz162 Qz4b Qz1a3.
Import Qze5f Qz2d9.
Import Qz7f Qz1a8 Qz4fa Qzed3 Qz4f4 Qz4eb Qzdb Qz46.
Import Qzed4 Qzed6 Qzdff Qz1a2 Qz461 Qz31f Qzdf8 Qzdfe Qz45b Qz2ff Qz106 Qze2 Qz19d.
Import Qzed7 Qzed8 Qz2df Qz2b2 Qz1bf Qzed2 Qz10 Qzc Qz45f Qz51.
Import Qzede Qzedf Qzedb Qzedd.
Local Opaque guest_table guestAst evaluate dispatcher.
Import Qzef8.
Import Qzf05 Qzf00.
Import Qzf08 Qzf41 Qzf40.
Import Qz1218 Qz2f0 Qz4c Qz2da Qz352 Qzd8c Qzef9 Qz950 Qz4ab Qz2e4.
Import Qz1219 Qz13c4 Qz250 Qz1c2 Qz64.
Import Qz13c5 Qz13c7 Qz13be.
Import Qz13cd Qz13cc Qz13ce Qz13cb Qz44e Qz2cd Qz13a3 Qzed0 Qz2cb Qz13cf Qz13d1.
Import Qz13d2 Qz13d3 Qz13d6 Qz62f Qz60f Qz13c1 Qzf43 Qz1d Qz19d Qz437 Qzf Qz22 Qz2c4 Qz5f Qz1c6.
Import SourceSemantics.

Import Qz13ea Qz13eb.
Import Qz13ec Qz1402 Qz13fa Qz484 Qz481 Qz1401 Qzf2b.
Import Qz1403 Qz1bd6 Qz13ff Qzf30.
Import Qz1be3 Qz1919.
Lemma frame_call_banked {F}(s t:state 64 F)ev rec op:
eval s frame_opcode_fetch=Some(ValWord op) ->mapped s ->frame_record ev ->w2n rec+104<=w2n ev ->
(forall z r,evaluate(dispatcher,dispatch_entry s op)=(r,z) ->finish_or_error r ->bank_words s z ev rec) ->
evaluate(frame_dispatch_call,s)=(None,t) ->bank_words s t ev rec.
Proof.
intros Fetch M Fr Gap Action Call;set(en:=dispatch_entry s op)in *.
destruct(source_work_total statement_steps frame_dispatch_call s)as(grade & W).
destruct(frame_call_execution s t op grade (proj1 M) Fetch Call W)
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
Theorem arithmetic_frame_banks input ctxt s0 k (s t:state 64 HostMemory.HostMemory)ev rec (op:word 64):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1d.entry_call start frame_dispatch_call s ->priced_arithmetic_byte op=true ->
eval s frame_opcode_fetch=Some(ValWord op) ->mapped s ->frame_record ev ->
w2n rec+104<=w2n ev ->executing_stack_state s ev rec ->evaluate(frame_dispatch_call,s)=(None,t) ->
bank_words s t ev rec.
Proof.
intros D start Root GoodOp Fetch M Fr Gap Live Call.
set(en:=dispatch_entry s op).
pose proof(reached_dispatch_entry _ start s t op (proj1 M) Root Fetch Call)as Reach.
assert(Action:forall z r,evaluate(dispatcher,en)=(r,z) ->finish_or_error r ->bank_words s z ev rec).
{ intros z r Run Good;exact(arithmetic_bank_dispatch input ctxt s0 k en z ev rec op r D Reach GoodOp eq_refl Fr Gap Live Run Good). }
exact(frame_call_banked s t ev rec op Fetch M Fr Gap Action Call).
Qed.
End Qz1be6.

Module Qz1be7.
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
Import Qza4 Qza3 Qz3 Qz63 Qz1 Qz46 Qz8c Qze5 Qz3c Qz5 Qz17 Qza8 Qz7f Qz4c Qz4d Qz159.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qzc Qz10 Qz1a4 Qz49 Qz183 Qzdb Qz64 Qz1a5 Qz1a8 Qz1a9 Qz1bd Qz1a7 Qz152.
Import Qz1be Qz90 Qz170 Qz18a Qz11.

Import Qz1bf Qz1c0 Qz131.
Import Qz1c1 Qz50 Qz60.
Import Qz1c2 Qz1c4 Qz1b.
Import Qz1c5 Qz250.
Lemma cleanup_actual_cost {F}(s t:state 64 F) k other:
code s=guest_table ->evaluate(frame_iteration,s)=(None,t) ->source_work statement_steps frame_iteration s=Some k ->
cleanup_step s t other ->cleanup_step s t k.
Proof.
intros C E W (w & end_ & cost & Selected & Yes & _).
destruct(scoped_step_work _ _ _ _ _ _ _ E W)as(v & fin & b & [= <-] & Body & B & -> & K).
destruct(normal_sequence_work _ _ _ _ _ Body B)as(mid & j & h & Sel & J & Finish & H & ->).
change(evaluate(frame_step_select,before_selection s)=(None,mid))in Sel.
rewrite Sel in Selected;injection Selected as <-.
destruct(frame_step_selection _ _ _ Sel J)as[(D & Data & Choices)|(pc & u & n & Pc & Call & N & -> & ->)].
- exists mid,fin,h;split;[exact Sel|split;[exact D|split;[exact Data|split;[exact Finish|split;[exact H|split;[reflexivity|]]]]]].
change(k=2+(1+j+h))in K;lia.
- assert(D:has_word u(strlit "done")(n2w 0)).
{ unfold has_word;rewrite(frame_call_preserves_done(frame_call_state(before_selection s)pc)u n C Call N).
unfold frame_call_state,before_selection;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity. }
lazymatch type of Yes with has_word ?last _ _=>assert(Dl:has_word last(strlit "done")(n2w 0))end.
{ unfold leave_local,has_word;cbn [set_locals set_var locals res_var].
repeat match goal with |- context[match ?x with Some _=>_ |None=>_ end]=>destruct x end;
rewrite ?FLOOKUP_UPDATE,?FLOOKUP_DOMSUB;exact D. }
unfold has_word in Yes,Dl;rewrite Dl in Yes;discriminate Yes.
Qed.
End Qz1be7.

Module Qz1be8.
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
Import Qza4 Qza3 Qz3 Qz63 Qz1 Qz46 Qz8c Qze5 Qz3c Qz5 Qz17 Qza8 Qz7f Qz4c Qz4d Qz159.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qzc Qz10 Qz1a4 Qz49 Qz183 Qzdb Qz64 Qz1a5 Qz1a8 Qz1a9 Qz1bd Qz1a7 Qz152.
Import Qz1be Qz90 Qz170 Qz18a Qz11.

Import Qz1bf Qz1c0 Qz131.
Import Qz1c1 Qz50.
Import Qz1c2 Qz1c4 Qz1b.
Import Qz1c5 Qz451.
Import Qz457 Qz7e Qz1a3 Qz60 Qz159.
Import Qz458.
Import Qz1be7 Qz250.
Lemma reached_iteration_dispatch {F} root(start s t:state 64 F) k pc:
code s=guest_table ->reached root start frame_iteration s ->evaluate(frame_iteration,s)=(None,t) ->
source_work statement_steps frame_iteration s=Some k ->~cleanup_step s t k ->
eval s(gas_load(strlit "ev")0)=Some pc ->
reached root start frame_dispatch_call(frame_call_state(before_selection s)pc).
Proof.
intros C At Run Work Other Pc;pose proof Run as E.
destruct(step_decl_path _ _ _ _ _ _ _ _ At E)as(x & fin & [= <-] & Sq & B & ->).
destruct(seq_done _ _ _ _ B)as(mid & Left & Right).
assert(Visit:reached root start frame_step_select(before_selection s))by(eapply reached_child;[exact Sq|apply seq_left_run]).
destruct(selector_launch_path _ _ _ _ Visit Left)as[(D & Data)|(p & u & P0 & Path & Call & End)].
- exfalso;apply Other;destruct(source_work_total statement_steps frame_finish_select mid)as(j & Cost).
apply(cleanup_actual_cost s _ k (12+j) C Run Work).
exists mid,fin,j;split;[exact Left|split;[exact D|split;[exact Data|split;[exact Right|split;[exact Cost|split;[reflexivity|auto]]]]]].
- change(eval s(gas_load(strlit "ev")0)=Some p)in P0;rewrite Pc in P0;injection P0 as <-;exact Path.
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
Import Qz3 Qz5 Qz1 Qz2bf Qz2a5 Qz2b8 Qz90 Qz9df Qzd89 Qz39b Qze5 Qz46 Qzdb Qzd8a Qzd8d Qz251 Qz2a3 Qz1bf Qz1c5 Qz7e Qz50.
Open Scope N_scope.
Import Parameters.
Import Qzdef Qzd6b Qzd77 Qzde9 Qz17 Qz2f5 ProtectedGlobal Qz2b7 Qz162 Qz4b Qz1a3.
Import Qze5f Qz2d9.
Import Qz7f Qz1a8 Qz4fa Qzed3 Qz4f4 Qz4eb Qzdb Qz46.
Import Qzed4 Qzed6 Qzdff Qz1a2 Qz461 Qz31f Qzdf8 Qzdfe Qz45b Qz2ff Qz106 Qze2 Qz19d.
Import Qzed7 Qzed8 Qz2df Qz2b2 Qz1bf Qzed2 Qz10 Qzc Qz45f Qz51.
Import Qzede Qzedf Qzedb Qzedd.
Local Opaque guest_table guestAst evaluate dispatcher.
Import Qzf00.
Import Qzf02 Qz50d Qz509 Qz718 Qz50b Qz1ad Qzf03 Qz64 Qz50e.
Import Qz4eb Qz4f0 Qzd8 Qze4 Qz4ed Qzedb Qz4d Qz3c Qza4.
Import asm.
Import lemmas.
Import Qzf23 Qzf1e Qzf04.
Import Qzf2c Qzf2d Qzf2f Qz466 Qz4c5 Qz4bf Qz2f4 Qz4c4 Qz2bf.
Import Qzf30 Qz13fb Qz13fc Qz13e9 Qzef9 Qz13e8.
Import Qz13cb Qz13cc Qz1403 Qz13d2 Qz13be Qz1219 Qzf2e Qz464 Qz865.
Import SourceSemantics.
Import Qz1be4 Qz1be3 Qz1be8 Qz250 Qz251 Qz1c2 Qz1bdb Qz2d4 Qz2cd Qz125 Qz126 Qz13eb Qz710 Qz45e Qz1919 Qz18fe Qz437 Qz22 Qza8 Qz8c.
Definition arithmetic_decl(n:N):=match n with 4=>guestFn_op_div|5=>guestFn_op_sdiv|6=>guestFn_op_mod|7=>guestFn_op_smod|8=>guestFn_op_addmod|64=>guestFn_op_blockhash|74=>guestFn_op_blobbasefee|_=>guestFn_op_mulmod end.
Definition arithmetic_name(n:N):=strlit(match n with 4=>"op_div"|5=>"op_sdiv"|6=>"op_mod"|7=>"op_smod"|8=>"op_addmod"|64=>"op_blockhash"|74=>"op_blobbasefee"|_=>"op_mulmod" end).
Definition arithmetic_fee(n:N):word 64:=if n<=?7 then n2w 5 else if n=?74 then n2w 2 else if n=?64 then n2w 20 else n2w 8.
Lemma arithmetic_byte_checked n:In n [4;5;6;7;8;9;74;64] ->
(exists cost,dispatch_route(n2w n)dispatcher=Some(cost,Some(nullary_leaf(arithmetic_name n)))) /\
FLOOKUP guest_table(arithmetic_name n)=Some([],(function_body(arithmetic_decl n),One)) /\
workspace_charge_quote 3(function_body(arithmetic_decl n))=Some(arithmetic_fee n) /\ 1<=w2n(arithmetic_fee n).
Proof. intros [<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]]]. all:split;[vm_compute;eexists;reflexivity|split;[vm_compute;reflexivity|split;vm_compute;reflexivity || discriminate]].
Qed.

Lemma reached_nullary_return {F} root(start s t:state 64 F) f body rv:
code s=guest_table ->FLOOKUP guest_table f=Some([],(body,One)) ->reached root start(nullary_leaf f)s ->
evaluate(nullary_leaf f,s)=(Some(panSem.Return rv),t) ->
reached root start body(set_locals FEMPTY(dec_clock s)).
Proof.
intros C Fn At Run;pose proof(nullary_lookup _ _ Fn)as L.
assert(Tick:clock s<>0).
{ destruct(seq_return_after _ _ _ _ _ (frame_statement_exit (panLang.Call(Some(None,None)) f [])eq_refl)Run)as(u & Call & _).
exact(normal_call_has_clock _ _ _ s u Call). }
eapply reached_child;[exact(reached_child _ _ _ _ _ _ At(seq_left_run _ _ _))|].
assert(Enter:Qz7e.entry_call s f [] body FEMPTY One)by(exists [];split;[reflexivity|rewrite C;auto]).
exact(called_run _ _ _ _ _ _ _ Enter).
Qed.

Lemma initialized_nullary_debit input ctxt s0 k (b:word 8) price s t j ev rec f p:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1d.entry_call start frame_iteration s ->evaluate(frame_iteration,s)=(None,t) ->
source_work statement_steps frame_iteration s=Some j ->~cleanup_step s t j ->
(exists cost,dispatch_route(w2w b:word 64)dispatcher=Some(cost,Some(nullary_leaf f))) ->
FLOOKUP guest_table f=Some([],(p,One)) ->
(forall x u rv,reached Qz1d.entry_call start p x ->mapped x ->startup_stack x ev rec ->
evaluate(p,x)=(Some(panSem.Return rv),u) ->spendable u ev+1<=spendable x ev) ->frame_record ev ->startup_stack s ev rec ->event_step s t(opcode_returned b price) ->
spendable t ev+1<=spendable s ev.
Proof.
intros D start At Run Work Other (cost & R) Fn Pay Fr St (pc & z & rv & Pc & Fetch & Grade & Body & End).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M At)as Ms.
pose proof(reached_iteration_dispatch _ start s t j pc (proj1 Ms) At Run Work Other Pc)as Caller.
destruct(frame_iteration_split s t j (proj1 Ms) Run Work)as[Clean|(pc2 & u & byte & h & P0 & B0 & Call & _)];[contradiction|].
rewrite Pc in P0;injection P0 as <-;set(a:=frame_call_state(before_selection s)pc)in *;set(en:=dispatch_entry a(w2w b))in *.
pose proof(reached_dispatch_entry _ start a u (w2w b)(proj1 Ms) Caller Fetch Call)as Dispatch.
pose proof(reached_dispatch_route _ _ _ _ _ start en R eq_refl Dispatch)as Leaf.
destruct(dispatch_route_sound _ _ _ R en eq_refl)as(_ & Eq & _);rewrite Eq in Body.
pose proof(reached_nullary_return _ start en z _ _ rv (proj1 Ms) Fn Leaf Body)as Inner.
destruct(nullary_leaf_returns _ _ en z rv (proj1 Ms) (nullary_lookup _ _ Fn) Body)as(v & last & E & Mem & G).
pose proof(Pay _ last v Inner Ms St E)as Debit.
change(spendable(state_frame t)ev+1<=spendable s ev);rewrite End;change(spendable z ev+1<=spendable s ev).
unfold spendable,Qz2cd.cell_nat,gas_cell;rewrite Mem;exact Debit.
Qed.
Theorem reached_arithmetic_gas input ctxt s0 k b price s t j ev rec:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1d.entry_call start frame_iteration s ->evaluate(frame_iteration,s)=(None,t) ->
source_work statement_steps frame_iteration s=Some j ->~cleanup_step s t j ->
In(w2n b)[4;5;6;7;8;9;74;64] ->frame_record ev ->startup_stack s ev rec ->event_step s t(opcode_returned b price) ->
spendable t ev+1<=spendable s ev.
Proof.
intros D start At Run Work Other Member Fr.
destruct(arithmetic_byte_checked _ Member)as(Route & Fn & Quote & Pos).
apply(initialized_nullary_debit input ctxt s0 k b price s t j ev rec _ _ D At Run Work Other Route Fn);[|exact Fr].
intros x u rv Inner M St E;pose proof(workspace_charge_sound input ctxt s0 k 3 D _ x u rv ev rec _ Inner Quote Fr St E);lia.
Qed.
End Qz1be9.

Module Qz1bea.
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
Import Qzdef Qzd6b Qzd77 Qzde9 Qz17 Qz2f5 ProtectedGlobal Qz2b7 Qz162 Qz4b Qz1a3.
Import Qze5f Qz2d9.
Import Qz7f Qz1a8 Qz4fa Qzed3 Qz4f4 Qz4eb Qzdb Qz46.
Import Qzed4 Qzed6 Qzdff Qz1a2 Qz461 Qz31f Qzdf8 Qzdfe Qz45b Qz2ff Qz106 Qze2 Qz19d.
Import Qzed7 Qzed8 Qz2df Qz2b2 Qz1bf Qzed2 Qz10 Qzc Qz45f Qz51.
Import Qzede Qzedf Qzedb Qzedd.
Local Opaque guest_table guestAst evaluate dispatcher.
Import Qzef8.
Import Qzf05 Qzf00.
Import Qzf08 Qzf41 Qzf40.
Import Qz1218 Qz2f0 Qz4c Qz2da Qz352 Qzd8c Qzef9 Qz950 Qz4ab Qz2e4.
Import Qz1219 Qz13c4 Qz250 Qz1c2 Qz64.
Import Qz13c5 Qz13c7 Qz13be.
Import Qz13cd Qz13cc Qz13ce Qz13cb Qz44e Qz2cd Qz13a3 Qzed0 Qz2cb Qz13cf Qz13d1.
Import Qz13d2 Qz13d3 Qz13d6 Qz62f Qz60f Qz13c1 Qzf43 Qz1d Qz19d Qz437 Qzf Qz22 Qz2c4 Qz5f Qz1c6.
Import SourceSemantics.

Import Qz13ea Qz13eb.
Import Qz13ec Qz1402 Qz13fa Qz484 Qz481 Qz1401 Qzf2b.
Import Qz1403 Qz1bd6 Qz13ff Qzf30.
Import Qz1be3 Qz1919.
Import Qz1be5 Qz1be6 Qz1be9 Qz126 Qz18fe Qz45e Qz2d4.
Example calldata_nullary_route:
(exists cost,dispatch_route(n2w 53)dispatcher=Some(cost,Some(nullary_leaf(strlit "op_calldataload")))) /\
FLOOKUP guest_table(strlit "op_calldataload")=Some([],(function_body guestFn_op_calldataload,One)).
Proof. split;[vm_compute;eexists;reflexivity|vm_compute;reflexivity]. Qed.

Lemma nullary_leaf_clock {F}(s t:state 64 F) f r:evaluate(nullary_leaf f,s)=(r,t) ->finish_or_error r ->clock s<>0.
Proof.
intros Run Good Zero;unfold nullary_leaf in Run;rewrite(evaluate_eqn(Seq _ _))in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
rewrite(evaluate_eqn(panLang.Call _ _ _))in Run;cbn[evaluate_body extra.OPT_MMAP]in Run.
destruct(lookup_code(code s)f [])as[[p [ls sh]]|]in Run;[rewrite Zero in Run|];injection Run as <- <-;contradiction.
Qed.

Import Qz461.
Theorem initialized_nullary_bank input ctxt s0 k s t ev rec (op:word 64) f body:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
(exists cost,dispatch_route op dispatcher=Some(cost,Some(nullary_leaf f))) ->
FLOOKUP guest_table f=Some([],(body,One)) ->
preserves_phrase Qz1d.entry_call start(fun x=>bank_words s x ev rec)body ->
reached Qz1d.entry_call start frame_dispatch_call s ->eval s frame_opcode_fetch=Some(ValWord op) ->
mapped s ->frame_record ev ->w2n rec+104<=w2n ev ->executing_stack_state s ev rec ->
evaluate(frame_dispatch_call,s)=(None,t) ->bank_words s t ev rec.
Proof.
intros D start (cost & R) Fn Keep Root Fetch M Fr Gap Live Call.
set(en:=dispatch_entry s op).
pose proof(reached_dispatch_entry _ start s t _ (proj1 M) Root Fetch Call)as Dispatch.
apply(frame_call_banked s t ev rec op Fetch M Fr Gap);[|exact Call].
intros z r Run Good;fold en in Run.
pose proof(reached_dispatch_route _ _ _ _ _ start en R eq_refl Dispatch)as Leaf.
pose proof(nullary_lookup _ _ Fn)as Lookup.
destruct(dispatch_route_sound _ _ _ R en eq_refl)as(_ & Eq & _);pose proof Run as LeafRun;rewrite Eq in LeafRun.
assert(Enter:Qz7e.entry_call en f [] body FEMPTY One).
{ exists [];split;[reflexivity|split;[rewrite (proj1 (M:mapped en));exact Lookup|exact(nullary_leaf_clock en z _ r LeafRun Good)]]. }
assert(Inside:reached Qz1d.entry_call start body (set_locals FEMPTY(dec_clock en))).
{ eapply reached_child;[exact(reached_child _ _ _ _ _ _ Leaf(seq_left_run _ _ _))|exact(called_run _ _ _ _ _ _ _ Enter)]. }
apply(nullary_catalog_dispatch en z _ _ _(fun x=>bank_words s x ev rec)r (ex_intro _ cost R) Lookup eq_refl M (fun x y=>bank_words_data s x y ev rec));[|exact Run|exact Good].
intros y o Body Flow;apply(Keep _ o y Inside (conj Live(fun _ _=>eq_refl)) Body);destruct o;exact Flow ||contradiction.
Qed.
Theorem calldata_frame_bank input ctxt s0 k s t ev rec:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1d.entry_call start frame_dispatch_call s ->eval s frame_opcode_fetch=Some(ValWord(n2w 53)) ->
mapped s ->frame_record ev ->w2n rec+104<=w2n ev ->executing_stack_state s ev rec ->
evaluate(frame_dispatch_call,s)=(None,t) ->bank_words s t ev rec.
Proof.
intros D start;destruct calldata_nullary_route as(R & Fn).
intros Site Fetch M Fr Gap;exact(initialized_nullary_bank input ctxt s0 k s t ev rec _ _ _ D R Fn (calldata_bank_body input ctxt s0 k s ev rec D Fr Gap) Site Fetch M Fr Gap).
Qed.
Theorem reached_calldata_gas input ctxt s0 k b price s t j ev rec:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1d.entry_call start frame_iteration s ->evaluate(frame_iteration,s)=(None,t) ->
source_work statement_steps frame_iteration s=Some j ->~cleanup_step s t j ->
w2n b=53 ->frame_record ev ->startup_stack s ev rec ->event_step s t(opcode_returned b price) ->
spendable t ev+1<=spendable s ev.
Proof.
intros D start At Run Work Other Byte Fr;destruct calldata_nullary_route as(Route & Fn).
assert(R:exists cost,dispatch_route(w2w b:word 64)dispatcher=Some(cost,Some(nullary_leaf(strlit "op_calldataload")))).
{ change(w2w b:word 64)with (n2w(w2n b):word 64);rewrite Byte;exact Route. }
apply(initialized_nullary_debit input ctxt s0 k b price s t j ev rec _ _ D At Run Work Other R Fn);[|exact Fr].
intros x u rv Reach M St E;pose proof(calldata_gas_body input ctxt s0 k x u ev rec rv D Reach M Fr St E);lia.
Qed.
End Qz1bea.

Module Qz1beb.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz3 Qz5 Qz1 Qz2bf Qz2a5 Qz2b8 Qz90 Qz9df Qzd89 Qz39b Qze5 Qz46 Qzdb Qzd8a Qzd8d Qz251 Qz2a3 Qz1bf Qz1c5 Qz7e Qz50.
Import Parameters.
Import Qzdef Qzd6b Qzd77 Qzde9 ProtectedGlobal Qz2b7 Qz4b Qz1a3.
Import Qze5f.
Import Qz7f Qz1a8 Qz4fa Qzed3 Qz4f4 Qzdb Qz46.
Import Qzed4 Qzdff Qz1a2 Qz461 Qz31f Qzdf8 Qzdfe Qz45b Qz2ff Qz106 Qze2.
Import Qzed7 Qzed8 Qz2b2 Qzed2 Qz45f Qz51.
Import Qzede Qzedf Qzedd.

Import Qzf1e Qzf1f Qzf22.
Import Qzf61 Qzf23.
Import Qz13c2 Qz13c3.
Import Qz13c9 Qz13ca Qz13c8 Qz13bf.
Import Qz2db Qz2ce Qz4ea.
Import Qz4f1 Qzf21 Qzeda Qzf20 Qzed9 Qz4f8.
Import Qz1b14 Qz1b16 Qz1b12 Qz1b06 Qzedb Qz4eb.
Import Qzef8.
Import Qzf00.
Import Qzf41 Qzf40.
Import Qz2f0 Qz4c Qz352 Qzd8c Qz950 Qz4ab Qz2e4.

Import Qz13c5 Qz13c7.
Import Qz44e Qz2cd Qz2cb Qz13cf Qz13d1.
Import Qz13d3 Qz62f Qz60f Qz13c1 Qzf43 Qz1d Qz19d Qz437 Qzf Qz22 Qz2c4 Qz5f Qz1c6.
Import Qz13ea Qz13eb.
Import Qz13fa Qz13ff Qz484 Qz481 Qz1401.
Import Qz1b18 Qz13ee.
Import Qzf02 Qz50d Qz509 Qz718 Qz50b Qz1ad Qzf03 Qz64 Qz50e.
Import Qz1218 Qz1219.
Import Qz13cb Qz13be Qz843.
Import Qz13d2 Qz13cc Qz13cd.
Import Qza4 Qz17 Qz67b Qz1b10 Qz1b03 Qz1b0f Qz13a3 Qz40a Qz162.
Import Qz7 Qz126 Qz710 Qz711 Qz71a Qz2f5 Qzef9 Qz13d4 Qz13c4 Qz13d5 Qzf05 Qzf08 Qz250 Qz1c2 Qz1b13.
Import Qz13ce Qzed6 Qz1402 Qz1403 Qz13ec.
Import Qz13d6 Qz2df Qz2d9 Qzed0 Qz2da Qz1bf Qzc Qz10 Qzf2b.
Import Qz1b19 Qz1b1a Qz1b17 Qz1b91 Qz1b90 Qz1b0a Qz1b09.
Open Scope N_scope.

Definition xinvQ {F}(Q:word 64->N->Prop)(ev rec:word 64) tail l (x:state 64 F):=xinv ev rec tail l x /\segQ Q x ev.

Lemma segQ_mem {F}(Q:word 64->N->Prop)(x y:state 64 F) ev:memory y=memory x ->segQ Q x ev ->segQ Q y ev.
Proof.
intros Mem Sq b len(tab & keys & nodes & ord & cap & T & K & N & O & C & R);apply Sq.
unfold gas_cell in *;rewrite Mem in T,K,N,O,C;exists tab,keys,nodes,ord,cap;unfold gas_cell;auto 10.
Qed.

Lemma xinvQ_data {F}(Q:word 64->N->Prop)(x y:state 64 F) root stack ev rec tail l:
nested_frames root stack ((ev,rec)::tail) ->memory_globals y=memory_globals x ->memaddrs y=memaddrs x ->xinvQ Q ev rec tail l x ->xinvQ Q ev rec tail l y.
Proof. intros N D A(X & S);exact(conj(xinv_data x y root stack ev rec tail l N D A X)(segQ_mem Q x y ev(f_equal fst D)S)). Qed.

(* segQ moves along any step keeping the active handle and the five table-header words. *)
Lemma segQ_five {F}(Q:word 64->N->Prop)(s t:state 64 F) ev tab:
gas_cell s ev 136=panSem.Word tab ->memory t(ev+n2w 136)%w=memory s(ev+n2w 136)%w ->
(forall i,List.In i[32;40;48;80] ->memory t(tab+n2w i)%w=memory s(tab+n2w i)%w) ->segQ Q s ev ->segQ Q t ev.
Proof. intros T K Kh Sq b len R;exact(Sq b len(relocated_back_five s t ev tab b len T K Kh R)). Qed.

(* A step keeping every scratch word keeps segQ, given the active full packet. *)
Lemma segQ_scratch {F}(Q:word 64->N->Prop)(s t:state 64 F) ev rec:
full_packet s ev rec ->frame_record ev ->(forall a,scratchStart<=w2n a ->memory t a=memory s a) ->segQ Q s ev ->segQ Q t ev.
Proof.
intros(tab & keys & nodes & ord & cap & size & stride & T & _ &(O1 & O2 & O3 & O4 & O5) & _)Fr Keep.
pose proof Fr as(Pf & Roof & _);change scratchEnd with 2965299200 in Roof;change(scratchStart<=w2n ev)in Pf.
apply(segQ_five Q s t ev tab T).
- apply Keep;rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia.
- intros i I;apply Keep;rewrite frame_slot_offset by(cbn in I;change(dimword 64)with 18446744073709551616;intuition lia);nia.
Qed.

Lemma xinv_phraseQ {F}(Q:word 64->N->Prop)stmt(x y:state 64 F) root stack ev rec tail l fuel rr:
nested_frames root stack ((ev,rec)::tail) ->checked_effects(effect_function stack_effect fuel)stmt=true ->mapped x ->
xinvQ Q ev rec tail l x ->evaluate(stmt,x)=(rr,y) ->launch_flow rr ->xinvQ Q ev rec tail l y.
Proof.
intros N Checked Mx(Lx & Sq) E Good;split;[exact(xinv_phrase stmt x y root stack ev rec tail l fuel rr N Checked Mx Lx E Good)|].
pose proof Lx as(Sx & Px & Plx & L88).
destruct(packet_hp x ev rec tail Px)as(hp & Hp).
exact(proj2(stack_phrase_packetQ Q stmt x y root stack ev rec tail l hp fuel rr Checked Mx N Px Hp Sx L88 Plx E Good Sq)).
Qed.

Lemma xinv_caughtQ {F}(Q:word 64->N->Prop)(z t:state 64 F) root stack ev rec tail l exn:
mapped z ->nested_frames root stack ((ev,rec)::tail) ->xinvQ Q ev rec tail l z ->
FLOOKUP(locals z)(strlit "err")=Some exn ->evaluate(frame_error_call,z)=(None,t) ->xinvQ Q ev rec tail l t.
Proof.
intros Mz N(Lz & Sq) Er Handler;split;[exact(xinv_caught z t root stack ev rec tail l exn Mz N Lz Er Handler)|].
destruct(nested_frame_geometry _ _ _ N)as((Fe & Gap & _) & _).
destruct(caught_handler_body z t exn (proj1 Mz) Er Handler)as(err & ls & u & v & _ & Arg & Body & End).
set(entry:=set_locals ls(dec_clock z))in *.
pose proof Lz as(Sz & Pz & _ & _).
pose proof Sz as((Ev & Cur & Empty & _) & _ & _).
pose proof(executing_stack_floor z ev rec Sz)as Rlow.
destruct(packet_hp z ev rec tail Pz)as(hpz & Hpz).
destruct(exception_keeps_packetQ Q entry u root stack ev rec tail hpz err v N Pz Hpz Mz Empty Ev Cur Rlow Arg Body Sq)as(_ & Su).
exact(segQ_mem Q u t ev(f_equal(@memory 64 F)End)Su).
Qed.

Theorem xinv_immediate_suffixQ {F}(Q:word 64->N->Prop)(s t:state 64 F) root stack ev rec tail l hp nbytes r:
mapped s ->nested_frames root stack ((ev,rec)::tail) ->FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->w2n hp<=w2n heap_limit ->
has_word s(strlit "nbytes")nbytes ->w2n nbytes<=32 ->
xinvQ Q ev rec tail l s ->evaluate(immediate_suffix,s)=(r,t) ->finish_or_error r ->xinvQ Q ev rec tail l t.
Proof.
intros M N Hp Hi Arg Size(Live & Sq) Run Good.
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
assert(Squ:segQ Q u ev)by exact(segQ_scratch Q s u ev rec(proj1 Ps)Fr(fun a A=>KeepU a(or_intror A))Sq).
pose proof(xinv_phraseQ Q immediate_push_end u z root stack ev rec tail l 2 r N immediate_tail_checked Mu(conj Lu Squ)Tail Flow)as Lz.
apply(xinvQ_data Q z t root stack ev rec tail l N (eq_trans End Last));[|exact Lz].
apply mapped_addrs;[exact(mapped_preserved _ _ _ _ Tail Mu)|exact(mapped_preserved _ _ _ _ Run M)].
Qed.

Lemma xinv_immediate_bodyQ {F}(Q:word 64->N->Prop)(s t:state 64 F) root stack ev rec tail l hp nbytes r:
mapped s ->nested_frames root stack ((ev,rec)::tail) ->FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->w2n hp<=w2n heap_limit ->
has_word s(strlit "nbytes")nbytes ->w2n nbytes<=32 ->
xinvQ Q ev rec tail l s ->evaluate(function_body guestFn_op_push,s)=(r,t) ->finish_or_error r ->xinvQ Q ev rec tail l t.
Proof.
intros M N Hp Hi Arg Size Live Run Good;rewrite(immediate_charge_selected s nbytes Arg)in Run.
change(evaluate(Seq(push_charge nbytes)immediate_suffix,s)=(r,t))in Run.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(push_charge nbytes,s))as[[ex|]u]eqn:E in Run.
- injection Run as <- <-;exact(xinv_phraseQ Q (push_charge nbytes) s u root stack ev rec tail l 1 _ N (push_charge_checked nbytes) M Live E Good).
- pose proof(xinv_phraseQ Q (push_charge nbytes) s u root stack ev rec tail l 1 _ N (push_charge_checked nbytes) M Live E Logic.I)as Lu.
assert(A:has_word u(strlit "nbytes")nbytes)by(unfold has_word;rewrite(discard_call_locals s u _ _ E);exact Arg).
assert(Ptr:FLOOKUP(globals u)(strlit "heap_ptr")=FLOOKUP(globals s)(strlit "heap_ptr")).
{ refine(run_keeps_key _ (fun f=>bool_decide(f=strlit "charge_gas")) _ (push_charge nbytes,s)(proj1 M) _ _ _ E);vm_compute;reflexivity. }
exact(xinv_immediate_suffixQ Q u t root stack ev rec tail l hp nbytes r (mapped_preserved _ _ _ _ E M) N (eq_trans Ptr Hp) Hi A Size Lu Run Good).
Qed.

Theorem xinv_immediate_dispatchQ {F}(Q:word 64->N->Prop) b (s t:state 64 F) root stack ev rec tail l hp r:
95<=b<=127 ->has_word s(strlit "op")(n2w b) ->mapped s ->nested_frames root stack ((ev,rec)::tail) ->
FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->w2n hp<=w2n heap_limit ->
xinvQ Q ev rec tail l s ->evaluate(dispatcher,s)=(r,t) ->finish_or_error r ->xinvQ Q ev rec tail l t.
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
pose proof(xinv_immediate_bodyQ Q en u root stack ev rec tail l hp _ result M N Hp Hi A Size Live Body G)as Lu.
apply(xinvQ_data Q u t root stack ev rec tail l N End);[|exact Lu].
apply mapped_addrs;[exact(mapped_preserved _ _ _ _ Body M)|exact(mapped_preserved _ _ _ _ Run M)].
Qed.

Theorem xinv_push_byteQ {F}(Q:word 64->N->Prop)(s t:state 64 F) root stack ev rec tail l hp b:
95<=b<=127 ->eval s frame_opcode_fetch=Some(ValWord(n2w b)) ->mapped s ->nested_frames root stack ((ev,rec)::tail) ->
FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->w2n hp<=w2n heap_limit ->
xinvQ Q ev rec tail l s ->evaluate(frame_dispatch_call,s)=(None,t) ->xinvQ Q ev rec tail l t.
Proof.
intros Range Fetch M N Hp Hi Live Call.
set(en:=dispatch_entry s (n2w b)).
assert(Transfer:forall z r,evaluate(dispatcher,en)=(r,z) ->finish_or_error r ->xinvQ Q ev rec tail l z).
{ intros z r Run Good;exact(xinv_immediate_dispatchQ Q b en z root stack ev rec tail l hp r Range eq_refl M N Hp Hi Live Run Good). }
destruct(source_work_total statement_steps frame_dispatch_call s)as(k & W).
destruct(frame_call_execution s t (n2w b) k (proj1 M) Fetch Call W)as(z & j & J & [(rv & Run & -> & _)|(exn & h & Run & Handler & H & _)]).
- exact(Transfer z _ Run Logic.I).
- pose proof(Transfer z _ Run eq_refl)as Lz;pose proof(mapped_preserved _ en _ _ Run M)as Mz.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in * end.
exact(xinv_caughtQ Q caught t root stack ev rec tail l exn Mz N Lz eq_refl Handler).
Qed.

Theorem xinv_static_byteQ {F}(Q:word 64->N->Prop)(s t:state 64 F) root stack ev rec tail l op fuel:
opcode_effect_check stack_effect fuel op=true ->eval s frame_opcode_fetch=Some(ValWord op) ->mapped s ->nested_frames root stack ((ev,rec)::tail) ->
xinvQ Q ev rec tail l s ->evaluate(frame_dispatch_call,s)=(None,t) ->xinvQ Q ev rec tail l t.
Proof.
intros Check Fetch M N Live Call;set(en:=dispatch_entry s op).
assert(Action:forall z r,evaluate(dispatcher,en)=(r,z) ->finish_or_error r ->xinvQ Q ev rec tail l z).
{ intros z r Run Flow;unfold opcode_effect_check in Check;destruct(dispatch_route op dispatcher)as[[cost[leaf|]]|]eqn:R;try discriminate Check.
destruct(dispatch_route_sound _ _ _ R en eq_refl)as(_ & Same & _);rewrite Same in Run.
apply(xinv_phraseQ Q leaf en z root stack ev rec tail l fuel r N Check M Live Run);destruct r as[[| | | |rv|tag ex|evt]|];exact Flow ||contradiction. }
destruct(source_work_total statement_steps frame_dispatch_call s)as(k & W).
destruct(frame_call_execution s t op k (proj1 M) Fetch Call W)as(z & j & J & [(rv & Run & -> & _)|(exn & h & Run & Handler & H & _)]).
- exact(Action z _ Run Logic.I).
- pose proof(Action z _ Run eq_refl)as Lz;pose proof(mapped_preserved _ en _ _ Run M)as Mz.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in * end.
exact(xinv_caughtQ Q caught t root stack ev rec tail l exn Mz N Lz eq_refl Handler).
Qed.

Import Qz1b16 Qz13ea.
Theorem swap_dispatch_packetQ {F}(Q:word 64->N->Prop) b(s t:state 64 F) root stack ev rec tail l r:
144<=b<=159 ->has_word s(strlit "op")(n2w b) ->mapped s ->nested_frames root stack ((ev,rec)::tail) ->
xinvQ Q ev rec tail l s ->evaluate(dispatcher,s)=(r,t) ->finish_or_error r ->xinvQ Q ev rec tail l t.
Proof.
intros Range O M N Live Run Flow.
destruct(nested_frame_geometry _ _ _ N)as((Fe & Gap & _) & _).
pose proof Fe as(_ & Roof & _);change scratchEnd with 2965299200 in Roof.
set(P:=fun x:state 64 F=>xinvQ Q ev rec tail l x).
change(P t).
refine(swap_dispatch_invariant_mem ev rec P _ _ _ _ b s t r Range O M Fe _ Run Flow).
- intros x y D A H;exact(xinvQ_data Q x y root stack ev rec tail l N D A H).
- intros x((Sx & _) & _);exact(proj1 Sx).
- intros stmt x y fuel rr Checked Mx Fx Lx E Good;exact(xinv_phraseQ Q stmt x y root stack ev rec tail l fuel rr N Checked Mx Lx E Good).
- intros x y i j sp rv Mx Fx I J H Li Lj((Sx & Px & Plx & Lx) & Sq) E.
destruct(packet_hp x ev rec tail Px)as(hp & Hp).
destruct(swap_positions_executing x y ev rec i j sp rv Mx Fx Gap I J H Li Lj Sx E)as(Sy & _).
pose proof Sx as((Ev & Cur & Empty & Placed) & _ & _).
pose proof Placed as(b0 & h & c & fp & top & B & Hh & C & Size & Limit & Floor & Fit & Top & Fpt & Lo & Order & End).
rewrite H in Hh;injection Hh as <-.
destruct(swap_positions_memory x y ev i j sp b0 c rv Mx Fx Ev I J H B Fit Size Li Lj E)as(G & Keep).
assert(Off:forall k,k<=232 ->w2n(ev+n2w k)%w=w2n ev+k)by(intros k K;apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
assert(Fk:forall k,k<=232 ->memory y(ev+n2w k)%w=memory x(ev+n2w k)%w)by(intros k K;apply Keep;unfold outside_interval;rewrite Off by lia;lia).
assert(Bk:forall b1 c1,gas_cell x ev 8=panSem.Word b1 ->gas_cell x ev 232=panSem.Word c1 ->
(forall l',gas_cell x ev 88=panSem.Word l' ->w2n l'+24<=w2n b1) \/w2n b1+32*w2n c1<=w2n rec+104).
{ intros b1 c1 Bb Cc;destruct(Plx b1 c1 Bb Cc)as[P1|P1];[left;intros l' L';rewrite Lx in L';injection L' as <-;exact P1|right;exact P1]. }
destruct(swap_keeps_packetQ Q x y root stack ev rec tail i j sp hp rv N Px Hp Mx I J H Li Lj Sx Bk E Sq)as(Py & Sqy).
split;[split;[exact Sy|split;[exact Py|split]]|exact Sqy].
+ intros b1 c1 Bb Cc;unfold gas_cell in Bb,Cc;rewrite Fk in Bb,Cc by lia;exact(Plx b1 c1 Bb Cc).
+ unfold gas_cell in *;rewrite Fk by lia;exact Lx.
- exact Live.
Qed.

Theorem swap_byte_packetQ {F}(Q:word 64->N->Prop)(s t:state 64 F) root stack ev rec tail l b:
144<=b<=159 ->eval s frame_opcode_fetch=Some(ValWord(n2w b)) ->mapped s ->nested_frames root stack ((ev,rec)::tail) ->
xinvQ Q ev rec tail l s ->evaluate(frame_dispatch_call,s)=(None,t) ->xinvQ Q ev rec tail l t.
Proof.
intros Range Fetch M N Live Call;set(en:=dispatch_entry s(n2w b)).
assert(Action:forall z r,evaluate(dispatcher,en)=(r,z) ->finish_or_error r ->xinvQ Q ev rec tail l z)
by(intros z r Run Good;exact(swap_dispatch_packetQ Q b en z root stack ev rec tail l r Range eq_refl M N Live Run Good)).
destruct(source_work_total statement_steps frame_dispatch_call s)as(k & W).
destruct(frame_call_execution s t (n2w b) k (proj1 M) Fetch Call W)as(z & j & J & [(rv & Run & -> & _)|(exn & h & Run & Handler & H & _)]).
- exact(Action z _ Run Logic.I).
- pose proof(Action z _ Run eq_refl)as Lz;pose proof(mapped_preserved _ en _ _ Run M)as Mz.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in * end.
exact(xinv_caughtQ Q caught t root stack ev rec tail l exn Mz N Lz eq_refl Handler).
Qed.

Lemma xinv_positionsQ {F}(Q:word 64->N->Prop)(x y:state 64 F) root stack ev rec tail l i j sp rv:
nested_frames root stack ((ev,rec)::tail) ->mapped x ->has_word x(strlit "i")i ->has_word x(strlit "j")j ->
gas_cell x ev 16=panSem.Word sp ->w2n i<w2n sp ->w2n j<w2n sp ->xinvQ Q ev rec tail l x ->
evaluate(function_body guestFn_stack_swap_positions,x)=(Some(panSem.Return rv),y) ->xinvQ Q ev rec tail l y.
Proof.
intros N Mx I J H Li Lj(Lx0 & Sq) E;split;[exact(xinv_positions x y root stack ev rec tail l i j sp rv N Mx I J H Li Lj Lx0 E)|].
pose proof Lx0 as(Sx & Px & Plx & Lx).
destruct(packet_hp x ev rec tail Px)as(hp & Hp).
assert(Bk:forall b1 c1,gas_cell x ev 8=panSem.Word b1 ->gas_cell x ev 232=panSem.Word c1 ->
(forall l',gas_cell x ev 88=panSem.Word l' ->w2n l'+24<=w2n b1) \/w2n b1+32*w2n c1<=w2n rec+104).
{ intros b1 c1 Bb Cc;destruct(Plx b1 c1 Bb Cc)as[P1|P1];[left;intros l' L';rewrite Lx in L';injection L' as <-;exact P1|right;exact P1]. }
exact(proj2(swap_keeps_packetQ Q x y root stack ev rec tail i j sp hp rv N Px Hp Mx I J H Li Lj Sx Bk E Sq)).
Qed.

Lemma xinv_positionedQ {F}(Q:word 64->N->Prop)(s t:state 64 F) root stack ev rec tail l left_arg right_arg i j sp r:
nested_frames root stack ((ev,rec)::tail) ->mapped s ->eval s left_arg=Some(ValWord i) ->eval s right_arg=Some(ValWord j) ->
gas_cell s ev 16=panSem.Word sp ->w2n i<w2n sp ->w2n j<w2n sp ->
xinvQ Q ev rec tail l s ->evaluate(panLang.Call(Some(None,None))(strlit "stack_swap_positions")[left_arg;right_arg],s)=(r,t) ->launch_flow r ->
xinvQ Q ev rec tail l t.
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
apply(xinvQ_data Q u(set_locals(locals s)u) root stack ev rec tail l N eq_refl eq_refl).
exact(xinv_positionsQ Q en u root stack ev rec tail l i j sp v N M eq_refl eq_refl Height FitsI FitsJ Live Body).
- injection E as <- <-;change(tag=strlit "EvmErr")in Flow;subst tag.
exfalso;exact(evm_error_free_sound (fun _=>false)(fun _ Bad=>False_rect _ ltac:(discriminate Bad)) (function_body guestFn_stack_swap_positions) eq_refl en u _ (proj1 M) Body).
Qed.

Theorem extended_swap_packetQ {F}(Q:word 64->N->Prop) exchange(s t:state 64 F) root stack ev rec tail l:
eval s frame_opcode_fetch=Some(ValWord(n2w(extended_swap_byte exchange))) ->mapped s ->nested_frames root stack ((ev,rec)::tail) ->
xinvQ Q ev rec tail l s ->evaluate(frame_dispatch_call,s)=(None,t) ->xinvQ Q ev rec tail l t.
Proof.
intros Fetch M N Live Call.
destruct(nested_frame_geometry _ _ _ N)as((Fe & Gap & _) & _).
set(en:=dispatch_entry s(n2w(extended_swap_byte exchange))).
assert(Action:forall z r,evaluate(dispatcher,en)=(r,z) ->finish_or_error r ->xinvQ Q ev rec tail l z).
{ intros z r Run Good;destruct(extended_swap_route exchange)as(Route & Look).
apply(nullary_catalog_dispatch_mem en z _ _ _ (xinvQ Q ev rec tail l) r Route Look eq_refl M
(fun x y D A=>xinvQ_data Q x y root stack ev rec tail l N D A));[|exact Run|exact Good].
intros u out Body Flow;set(entry:=set_locals FEMPTY(dec_clock en))in *.
assert(S:xinvQ Q ev rec tail l entry)by exact Live.
destruct exchange;
[refine(op_exchange_preserves_mem ev rec (xinvQ Q ev rec tail l) _ _ _ _ entry u out M Fe S Body Flow)|
refine(op_swapn_preserves_mem ev rec (xinvQ Q ev rec tail l) _ _ _ _ entry u out M Fe S Body Flow)].
all:first[exact(fun x (w:xinvQ Q ev rec tail l x)=>proj1(proj1(proj1 w)))
|exact(fun x y D A=>xinvQ_data Q x y root stack ev rec tail l N D A)
|exact(fun x y a b i j sp r Mx _ Le Ri H Li Lj Lx E Fl=>xinv_positionedQ Q x y root stack ev rec tail l a b i j sp r N Mx Le Ri H Li Lj Lx E Fl)
|exact(fun stmt x y fuel rr Checked Mx _ Lx E Fw=>xinv_phraseQ Q stmt x y root stack ev rec tail l fuel rr N Checked Mx Lx E Fw)
|idtac].
}
destruct(source_work_total statement_steps frame_dispatch_call s)as(k & W).
destruct(frame_call_execution s t (n2w(extended_swap_byte exchange)) k (proj1 M) Fetch Call W)
as(z & j & J & [(rv & Run & -> & _)|(exn & h & Run & Handler & H & _)]).
- exact(Action z _ Run Logic.I).
- pose proof(Action z _ Run eq_refl)as Lz;pose proof(mapped_preserved _ en _ _ Run M)as Mz.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in * end.
exact(xinv_caughtQ Q caught t root stack ev rec tail l exn Mz N Lz eq_refl Handler).
Qed.

(* Every placed (extended bank) opcode keeps xinvQ. *)
Theorem xinv_extended_bank_byteQ {F}(Q:word 64->N->Prop)(s t:state 64 F) root stack ev rec tail l hp b:
extended_bank_byte b=true ->eval s frame_opcode_fetch=Some(ValWord(n2w b)) ->mapped s ->nested_frames root stack ((ev,rec)::tail) ->
FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->w2n hp<=w2n heap_limit ->
xinvQ Q ev rec tail l s ->evaluate(frame_dispatch_call,s)=(None,t) ->xinvQ Q ev rec tail l t.
Proof.
intros Check Fetch M N Hp Hi Live Call;apply orb_true_iff in Check as[Ext|Old].
- apply orb_true_iff in Ext as[A|A];apply N.eqb_eq in A;subst b.
+ exact(extended_swap_packetQ Q false s t root stack ev rec tail l Fetch M N Live Call).
+ exact(extended_swap_packetQ Q true s t root stack ev rec tail l Fetch M N Live Call).
- apply orb_true_iff in Old as[Swap|Placed].
+ apply andb_true_iff in Swap as(Lo & Up);apply N.leb_le in Lo,Up.
exact(swap_byte_packetQ Q s t root stack ev rec tail l b(conj Lo Up)Fetch M N Live Call).
+ apply orb_true_iff in Placed as[Imm|Static].
* apply andb_true_iff in Imm as(A & B);apply N.leb_le in A,B.
exact(xinv_push_byteQ Q s t root stack ev rec tail l hp b(conj A B)Fetch M N Hp Hi Live Call).
* exact(xinv_static_byteQ Q s t root stack ev rec tail l _ 3 Static Fetch M N Live Call).
Qed.
End Qz1beb.

Module Qz1bec.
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
Import Qzef9 Qz18f9 Qz18fa Qz4b Qz162 Qzdff.
Import Qz13fd Qz13ff Qz18fd Qz1402.
Import Qzedc Qz7f Qz13fb Qz18fe Qz1901 Qz1902.
Import Qz190e.
Import Qzf0b Qz1911 Qz1b90 Qz1793 Qzde9 Qz13e8 Qz1bf.

(* The runtime tables of C across a priced placed opcode dispatch: keys kept and every word below the heap pointer kept. *)
Lemma placed_runtime {F}(a out:state 64 F) ev rec(op:word 8) bs tx msg fence first owns:
priced_stack_at a op ->eval a frame_opcode_fetch=Some(ValWord(w2w op)) ->mapped a ->frame_record ev ->
scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->startup_stack a ev rec ->
evaluate(frame_dispatch_call,a)=(None,out) ->
runtime_tables_owning a bs tx msg fence first owns ->runtime_tables_owning out bs tx msg fence first owns /\
(forall k,List.In k catalog_opcode_keys ->FLOOKUP(globals out)k=FLOOKUP(globals a)k).
Proof.
intros Test Fetch Ma Fr Low Gap St Body Rt.
pose proof Rt as(h & old & fresh & warm & H & Ah & Hi & _).
destruct(priced_dispatch_footprint a out ev rec h op Test Fetch Ma Fr Low Gap St H Hi Body)as(_ & K & W).
destruct(evaluate_invariants _ _ _ _ Body)as(Dom & _ & Be & _).
assert(Kh:FLOOKUP(globals out)(strlit "heap_ptr")=FLOOKUP(globals a)(strlit "heap_ptr"))by(apply K;vm_compute;tauto).
split;[|exact K].
apply(reserved_tables_across_older_frame a out bs tx msg fence first h h owns Rt H);
[unfold heap_ptr_at in *;rewrite Kh;exact H|exact Ah|lia|apply K;vm_compute;tauto|apply K;vm_compute;tauto|exact Dom|exact Be|exact W].
Qed.

(* C across any step that keeps the runtime tables and, for every listed frame, its +136 handle and the five table-header words. *)



Import Qz1403 Qz1402 Qzf2b Qz1beb Qz1b91 Qz1b19 Qz13cc Qz13cd Qz13d2 Qz1b09 Qz1b08 Qz13a3 Qz1b10 Qzf08 Qz13d6 Qz13ce Qz1b0a.
Lemma bank_priced(op:word 8):extended_bank_byte(w2n op)=true ->priced_stack_opcode op.
Proof.
intros C;unfold priced_stack_opcode;apply orb_true_iff in C as[Ext|Old].
- apply orb_true_iff in Ext as[A|A];apply N.eqb_eq in A;right;right;right;right;right;
[exists false|exists true];exact A.
- unfold swap_byte_check in Old;apply orb_true_iff in Old as[Swap|Placed].
+ apply andb_true_iff in Swap as(Lo & Up);apply N.leb_le in Lo,Up;right;right;left;lia.
+ unfold placed_byte_check in Placed;apply orb_true_iff in Placed as[Imm|Static].
* apply andb_true_iff in Imm as(A & B);apply N.leb_le in A,B;right;left;lia.
* left;exact Static.
Qed.

(* C across a placed (extended bank) opcode dispatch on the active frame. *)
Theorem placed_reserved {F}(a out:state 64 F) root stack ev rec tail l hp(op:word 8) bs tx msg fence first:
extended_bank_byte(w2n op)=true ->eval a frame_opcode_fetch=Some(ValWord(w2w op)) ->mapped a ->nested_frames root stack((ev,rec)::tail) ->
FLOOKUP(globals a)(strlit "heap_ptr")=Some(ValWord hp) ->w2n hp<=w2n heap_limit ->
xinv ev rec tail l a ->evaluate(frame_dispatch_call,a)=(None,out) ->
reserved_chain a bs tx msg fence first((ev,rec)::tail) ->reserved_chain out bs tx msg fence first((ev,rec)::tail).
Proof.
intros Check Fetch M N Hp Hi Live Call(owns & Rt & Res).
destruct(nested_frame_geometry _ _ _ N)as((Fe & Gap & _) & _).
pose proof Live as(Sx & Ps & _ & _).
pose proof(executing_stack_floor a ev rec Sx)as Low.
destruct(placed_runtime a out ev rec op bs tx msg fence first owns(or_introl(bank_priced op Check))Fetch M Fe Low Gap(proj1 Sx)Call Rt)as(Rt' & _).
assert(Fetch':eval a frame_opcode_fetch=Some(ValWord(n2w(w2n op))))by exact Fetch.
destruct(xinv_extended_bank_byteQ(relocated_segment a ev)a out root stack ev rec tail l hp(w2n op)Check Fetch' M N Hp Hi
(conj Live(fun b len R=>R))Call)as(_ & SqOut).
destruct(extended_bank_byte_frame a out ev rec hp(w2n op)Check Fetch' M Fe Low Gap Hp Hi Sx Call)as(_ & Obs).
exists owns;split;[exact Rt'|].
intros p r[E|I]b len Seg.
- injection E as E1 E2;subst p r;exact(Res ev rec(or_introl eq_refl)b len(SqOut b len Seg)).
- destruct(nested_records_above _ _ _ _ _ N p r I)as(Above & Fr).
pose proof Ps as(_ & Tl & _).
pose proof(full_pair a p r(Tl p r I))as(tab' & ok & on & oo & oc & size' & stride' & Q136 & _ & Order' & _ & Rb' & _).
pose proof Order' as(Q1 & Q2 & Q3 & Q4 & Q5).
pose proof Fr as(_ & Roof' & _);change scratchEnd with 2965299200 in Roof'.
assert(KH:forall x,w2n ev+280<=w2n x ->memory out x=memory a x).
{ intros x X;apply Obs;split;[right;exact X|].
intro Ex;subst x;rewrite frame_slot_offset in X by(change(dimword 64)with 18446744073709551616;lia);lia. }
apply(Res p r(or_intror I)b len);apply(relocated_back_five a out p tab' b len Q136);[|intros i Ii|exact Seg].
+ apply KH;rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia.
+ apply KH;rewrite frame_slot_offset by(cbn in Ii;change(dimword 64)with 18446744073709551616;intuition lia);lia.
Qed.
End Qz1bec.

Module Qz1bed.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz3 Qz5 Qz1 Qz2bf Qz2a5 Qz2b8 Qz90 Qz9df Qzd89 Qz39b Qze5 Qz46 Qzdb Qzd8a Qzd8d Qz251 Qz2a3 Qz1bf Qz1c5 Qz7e Qz50.
Import Parameters.
Import Qzdef Qzd6b Qzd77 Qzde9 Qz17 Qz2f5 ProtectedGlobal Qz2b7 Qz162 Qz4b Qz1a3.
Import Qze5f Qz2d9.
Import Qz7f Qz1a8 Qz4fa Qzed3 Qz4f4 Qzdb Qz46.
Import Qzed4 Qzed6 Qzdff Qz1a2 Qz461 Qz31f Qzdf8 Qzdfe Qz45b Qz2ff Qz106 Qze2 Qz19d.
Import Qzed7 Qzed8 Qz2df Qz2b2 Qz1bf Qzed2 Qz10 Qzc Qz45f Qz51.
Import Qzede Qzedf Qzedd.
Import Qzf00.
Import Qzf02 Qz50d Qz509 Qz718 Qz50b Qz1ad Qzf03 Qz64 Qz50e.
Import Qz4eb Qz4f0 Qzd8 Qze4 Qz4ed Qzedb Qz4d Qz3c Qza4.
Import asm.
Import lemmas.
Import Qzf23 Qzf1e Qzf04.
Import Qzf2c Qzf2d Qzf2f Qz466 Qz4c5 Qz4bf Qz2f4 Qz4c4 Qz2bf.
Import Qzf30 Qz13fb Qz13fc Qz13e9 Qz13e8.
Import Qz1403 Qzf2e Qz464 Qz865.
Import Qzef8.
Import Qzf05 Qzf00.
Import Qzf08 Qzf41 Qzf40.
Import Qz1218 Qz2f0 Qz4c Qz2da Qz352 Qzd8c Qzef9 Qz950 Qz4ab Qz2e4.
Import Qz1219 Qz13c4 Qz250 Qz1c2 Qz64.
Import Qz13c5 Qz13c7 Qz13be.
Import Qz13cd Qz13cc Qz13ce Qz13cb Qz44e Qz2cd Qz13a3 Qzed0 Qz2cb Qz13cf Qz13d1.
Import Qz13d2 Qz13d3 Qz13d6 Qz62f Qz60f Qz13c1 Qzf43 Qz1d Qz19d Qz437 Qzf Qz22 Qz2c4 Qz5f Qz1c6.
Import SourceSemantics.
Import Qz13ea Qz13eb.
Import Qz13ec Qz1402 Qz13fa Qz484 Qz481 Qz1401 Qzf2b.
Import Qz1403 Qz13ff Qzf30.
Import Qzf1e Qzf1f Qzf22 Qzef9.
Import Qzf61 Qzf23.
Import Qz1218 Qz1219 Qz13c2 Qz13c3.
Import Qz13c9 Qz13ca Qz13c8 Qz13be Qz13bf Qz13c7.
Import Qz2db Qz2ce Qz4ea Qz2cd Qz2cb Qz2e4.
Import Qz4f1 Qz13cc Qz13cb Qzf21 Qzeda Qzf20 Qzed9 Qz4f8.
Import Qz1b10 Qz1b13 Qz1b12 Qz1b09 Qz1b03 Qz1b0a Qz1b0f Qz1b00 Qz13a3 Qz13e9 Qz13e8 Qze5f Qzed8 Qz1afd Qz1b06.
Import Qz1bd6 Qz1bd7 Qz1b14.
Local Opaque guest_table guestAst evaluate dispatcher.
Open Scope N_scope.

(* One classified cell kept from a reference value along with the stack words and bank apartness. *)
Definition cellP {F}(x:state 64 F)(ev rec a:word 64) v:=executing_stack_words x ev rec /\bank_apart x ev a /\memory x a=v.
Lemma cellP_data {F}(x y:state 64 F) ev rec a v:memory_globals y=memory_globals x ->cellP x ev rec a v ->cellP y ev rec a v.
Proof.
intros Eq((Stack & Bank & Record) & Bx & Old);pose proof(f_equal fst Eq:memory y=memory x)as Mem.
split;[split;[exact(startup_stack_data x y ev rec Eq Stack)|split;[exact(bank_exclusion_data x y ev rec Eq Bank)|exact(ProofBatch0066.Qz13c7.same_record x y Eq Record)]]|].
split;[intros base cap Bb Cc;unfold gas_cell in Bb,Cc;rewrite Mem in Bb,Cc;exact(Bx base cap Bb Cc)|now rewrite Mem].
Qed.

Theorem phrase_cell {F}stmt(s t:state 64 F)ev rec fuel r a v:
checked_effects(effect_function stack_effect fuel)stmt=true ->mapped s ->frame_record ev ->w2n rec+104<=w2n ev ->
kept_class ev rec a ->cellP s ev rec a v ->evaluate(stmt,s)=(r,t) ->launch_flow r ->cellP t ev rec a v.
Proof.
intros Check M Fr Gap Cls Live Run Flow.
set(P:=fun x:state 64 F=>cellP x ev rec a v).
assert(Transfer:forall x y,memory_globals y=memory_globals x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y)
by(intros x y Eq _ _;exact(cellP_data x y ev rec a v Eq)).
exact(checked_effects_sound stmt s P Transfer _ (checked_function_invocation stmt s P Transfer stack_effect
(packet_stack_writer stmt s ev rec a v M Fr Gap Cls) M fuel) M stmt Check s r t (reached_root _ _) Live Run Flow).
Qed.

Import Qz4c.
(* A word store changes only its target address (whether or not it succeeds). *)
Lemma store_word_other {F}(s t:state 64 F) a e addr r:
eval s a=Some(ValWord addr) ->(forall v,eval s e=Some v ->exists w,v=ValWord w) ->evaluate(panLang.Store a e,s)=(r,t) ->
forall x,x<>addr ->memory t x=memory s x.
Proof.
intros A Width E x N.
destruct(eval s e)as[v|]eqn:V.
- destruct(Width v eq_refl)as(w & ->).
destruct r as[r|];[|exact(proj2(proj2(stored_word s t a e addr w A V E))x N)].
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite A,V in E;cbn[ValWord]in E.
lazymatch type of E with context[mem_stores ?a ?b ?c ?d]=>destruct(mem_stores a b c d)in E end;
first[discriminate E|injection E as _ <-;reflexivity].
- rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite A,V in E;injection E as _ <-;reflexivity.
Qed.

(* The jump body keeps a classified cell outside the pc word. *)
Theorem jump_body_cell {F} conditional(s t:state 64 F)ev rec a v r:
mapped s ->frame_record ev ->w2n rec+104<=w2n ev ->kept_class ev rec a ->a<>(ev+n2w 0)%w ->
cellP s ev rec a v ->evaluate(jump_body conditional,s)=(r,t) ->launch_flow r ->cellP t ev rec a v.
Proof.
intros M Fr Gap Cls Out Live Run Flow.
set(P:=fun x:state 64 F=>cellP x ev rec a v).
assert(T:forall x y,memory_globals y=memory_globals x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y)
by(intros x y Eq _ _;exact(cellP_data x y ev rec a v Eq)).
pose proof(proj1(proj2 Fr))as Top;change(w2n ev+280<=2965299200)in Top.
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros;rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);reflexivity).
assert(Pres:preserves_phrase(jump_body conditional)s P(jump_body conditional)).
{ refine(framed_invariant_check(jump_body conditional)s P T _ _ _ _ M(jump_body conditional)(jump_checked_dest conditional)).
- intros q H;apply orb_true_iff in H as[Chosen|Old].
+ intros x res y At L E Good;pose proof(jump_mark_shape q Chosen)as ->.
pose proof L as(W & Ba & Old);pose proof W as((Ev & _) & _).
assert(A:eval x(gas_addr(strlit "ev")0)=Some(ValWord(ev+n2w 0)%w))by exact(gas_address_eval x _ ev 0 Ev).
assert(Width:forall v0,eval x(RField 0(Var Local(strlit "dest")))=Some v0 ->exists w,v0=ValWord w)
by exact(scoped_projection_stores jump_dest_write jump_dest_helpers jump_helpers_exclude_dest(jump_body conditional)FEMPTY(jump_scoped_dest conditional)s x _ _(proj1 M)ltac:(intros k sh Bad;discriminate Bad)At Chosen).
destruct(bounded_store_effect _ _ x y res(ev+n2w 0)%w 8 A ltac:(rewrite Off by lia;change(dimword 64)with 18446744073709551616;lia)
ltac:(intros v0 Read;destruct(Width v0 Read)as(w & ->);cbn;lia)E)as(Gl & Keep).
pose proof(bank_pc_store x x y ev rec _ _ res Fr Gap A Width(conj W(fun _ _=>eq_refl))E)as(Wy & _).
assert(Fields:forall i,8<=i<=232 ->gas_cell y ev i=gas_cell x ev i)by(intros i H;apply Keep;right;rewrite !Off by lia;lia).
split;[exact Wy|split].
* intros base cap Bb Cc;rewrite Fields in Bb,Cc by lia;exact(Ba base cap Bb Cc).
* rewrite(store_word_other x y _ _ _ res A Width E a Out);exact Old.
+ intros x res y At L E Good;exact(phrase_cell q x y ev rec 2 res a v Old(path_mapped _ _ _ _ M At)Fr Gap Cls L E Good).
- intros site f args H Here;apply orb_true_iff in H as[Read|Write].
+ intros x body ls rt r0 z At L Enter E Fl;pose proof(path_mapped _ _ _ _ M At)as Mx.
destruct Enter as(vs & A0 & Look & _);rewrite(proj1 Mx)in Look;pose proof(arithmetic_reader_sound 5 f Read vs body ls rt Look(set_locals ls(dec_clock x))z r0(proj1 Mx)E)as Eq.
exact(cellP_data x z ev rec a v Eq L).
+ exact(checked_function_invocation(jump_body conditional)s P T stack_effect(packet_stack_writer(jump_body conditional)s ev rec a v M Fr Gap Cls)M 2 site f args Write Here). }
exact(Pres s r t(reached_root _ _)Live Run Flow).
Qed.

Import Qzed0 Qz2da Qz1209 Qz13ce.
(* A classified cell outside the pc word and the handler fields is kept across a jump dispatch (normal or caught). *)
Theorem jump_frame_cell {F} conditional(s t:state 64 F)ev rec a:
eval s frame_opcode_fetch=Some(ValWord(n2w(jump_byte conditional))) ->mapped s ->frame_record ev ->
w2n rec+104<=w2n ev ->kept_class ev rec a ->a<>(ev+n2w 0)%w ->handler_outside ev rec a ->
cellP s ev rec a(memory s a) ->evaluate(frame_dispatch_call,s)=(None,t) ->memory t a=memory s a.
Proof.
intros Fetch M Fr Gap Cls Out Hand Live Call.
set(en:=dispatch_entry s(n2w(jump_byte conditional))).
assert(Action:forall z r,evaluate(dispatcher,en)=(r,z) ->finish_or_error r ->cellP z ev rec a(memory s a)).
{ intros z r Run Good;destruct(jump_route_entry conditional)as(Route & Look).
apply(nullary_catalog_dispatch en z _ _ _(fun x=>cellP x ev rec a(memory s a))r Route Look eq_refl M
(fun x y=>cellP_data x y ev rec a(memory s a)));[|exact Run|exact Good].
intros u o Body Flow;apply(jump_body_cell conditional(set_locals FEMPTY(dec_clock en))u ev rec a(memory s a)o M Fr Gap Cls Out Live Body);
destruct o;exact Flow ||contradiction. }
destruct(source_work_total statement_steps frame_dispatch_call s)as(k & W).
destruct(frame_call_execution s t(n2w(jump_byte conditional))k(proj1 M)Fetch Call W)
as(z & j & J & [(rv & Run & -> & _)|(exn & h & Run & Handler & H & _)]).
- exact(proj2(proj2(Action z _ Run Logic.I))).
- destruct(Action z _ Run eq_refl)as(Lz & _ & Az);pose proof(mapped_preserved _ en _ _ Run M)as Mz.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in * end.
destruct(caught_handler_body caught t exn(proj1 Mz)eq_refl Handler)as(err & ls & u & v & _ & Arg & Body & End).
set(entry:=set_locals ls(dec_clock caught))in *.
pose proof Lz as((Ev & Cur & Empty & _) & _ & _).
destruct(exception_frame_keys entry u ev rec err v [] eq_refl Mz Empty Ev Cur Fr Gap Arg Body)as(_ & Keep).
rewrite(f_equal(@memory 64 F)End:memory t=memory u),(Keep a Hand);exact Az.
Qed.

Import Qz1bec Qz1911 Qz1b90 Qzf0b Qz1b19 Qz1b12 Qz1b09 Qz1b10 Qz1b08 Qz13a3 Qz1b0a Qz13d6 Qzedb.
(* C across a JUMP/JUMPI dispatch on the active frame. *)
Theorem jump_reserved {F} conditional(a out:state 64 F) root stack ev rec tail l bs tx msg fence first:
eval a frame_opcode_fetch=Some(ValWord(n2w(jump_byte conditional))) ->mapped a ->nested_frames root stack((ev,rec)::tail) ->
xinv ev rec tail l a ->evaluate(frame_dispatch_call,a)=(None,out) ->
reserved_chain a bs tx msg fence first((ev,rec)::tail) ->reserved_chain out bs tx msg fence first((ev,rec)::tail).
Proof.
intros Fetch M N Live Call(owns & Rt & Res).
destruct(nested_frame_geometry _ _ _ N)as((Fe & Gap & _) & _).
pose proof Live as(Sx & Ps & Pl & L88).
pose proof(executing_stack_floor a ev rec Sx)as Low.
set(op:=(n2w(jump_byte conditional)):word 8).
assert(Fop:eval a frame_opcode_fetch=Some(ValWord(w2w op)))by(destruct conditional;exact Fetch).
assert(Pr:priced_stack_at a op)by(left;right;right;right;right;left;exists conditional;destruct conditional;reflexivity).
destruct(placed_runtime a out ev rec op bs tx msg fence first owns Pr Fop M Fe Low Gap(proj1 Sx)Call Rt)as(Rt' & _).
pose proof(jump_frame_banks conditional a out ev rec Fetch M Fe Gap Sx Call)as(_ & Obs).
pose proof Fe as(Pf & Roof & _);change scratchEnd with 2965299200 in Roof;change(scratchStart<=w2n ev)in Pf.
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
assert(R32:w2n(rec+n2w 32)%w=w2n rec+32)by(apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
pose proof(proj1 Ps)as(tab & keys & nodes & ord & tcap & size & stride & T136 & _ &(O1 & O2 & O3 & O4 & O5) & _ & Rord & G & _).
pose proof(G l L88)as Tl.
pose proof Sx as((Ev & Cur & Empty & Placed) & _ & _).
pose proof Placed as(b0 & h0 & c0 & fp & top & B & Hh & C & Size & Limit & Floor & Fit & _).
(* classification of the five active cells *)
assert(Cell:forall x,(x=(ev+n2w 136)%w \/exists i,List.In i[32;40;48;80] /\x=(tab+n2w i)%w) ->
kept_class ev rec x /\x<>(ev+n2w 0)%w /\handler_outside ev rec x /\bank_apart a ev x).
{ intros x X.
assert(W:(w2n x=w2n ev+136) \/(w2n rec+104<=w2n x /\w2n x+8<=w2n tab+88)).
{ destruct X as[->|(i & I & ->)];[left;apply Off;lia|right;rewrite frame_slot_offset by(cbn in I;change(dimword 64)with 18446744073709551616;intuition nia);cbn in I;intuition nia]. }
assert(Ne:forall i,List.In i[0;8;16;64;72;104;120;128;160;184;192;232] ->x<>(ev+n2w i)%w).
{ intros i I E;subst x;rewrite Off in W by(cbn in I;intuition lia);cbn in I;intuition lia. }
split;[split;[right;destruct W;nia|intros i I;apply Ne;cbn in I|-*;intuition]|split;[apply Ne;cbn;tauto|split]].
- split;[intros i I;apply Ne;cbn in I|-*;intuition|intro E;subst x;rewrite R32 in W;nia].
- intros base cap Bb Cb;rewrite B in Bb;injection Bb as <-;rewrite C in Cb;injection Cb as <-.
destruct W as[W|W];[right;lia|destruct(Pl b0 c0 B C)as[P1|P1];[left;nia|right;nia]]. }
assert(KeepA:forall x,(x=(ev+n2w 136)%w \/exists i,List.In i[32;40;48;80] /\x=(tab+n2w i)%w) ->memory out x=memory a x).
{ intros x X;destruct(Cell x X)as(K & O & Hd & Ba).
exact(jump_frame_cell conditional a out ev rec x Fetch M Fe Gap K O Hd(conj(Sx)(conj Ba eq_refl))Call). }
exists owns;split;[exact Rt'|].
intros p r[E|I]b len Seg.
- injection E as E1 E2;subst p r.
apply(Res ev rec(or_introl eq_refl)b len);apply(relocated_back_five a out ev tab b len T136);[|intros i Ii|exact Seg].
+ apply KeepA;left;reflexivity.
+ apply KeepA;right;exists i;auto.
- destruct(nested_records_above _ _ _ _ _ N p r I)as(Above & Fr).
pose proof Ps as(_ & Tl2 & _).
pose proof(full_pair a p r(Tl2 p r I))as(tab' & ok & on & oo & oc & size' & stride' & Q136 & _ & Order' & _ & Rb' & _).
pose proof Order' as(Q1 & Q2 & Q3 & Q4 & Q5).
pose proof Fr as(_ & Roof' & _);change scratchEnd with 2965299200 in Roof'.
assert(KH:forall x,w2n ev+280<=w2n x ->memory out x=memory a x)by(intros x X;apply Obs;split;[right;exact X|intro Ex;subst x;rewrite R32 in X;lia]).
apply(Res p r(or_intror I)b len);apply(relocated_back_five a out p tab' b len Q136);[|intros i Ii|exact Seg].
+ apply KH;rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia.
+ apply KH;rewrite frame_slot_offset by(cbn in Ii;change(dimword 64)with 18446744073709551616;intuition lia);lia.
Qed.

(* Generic lift: runtime tables preserved, observed words kept, and every classified active scratch cell kept give C. *)
Theorem active_cells_reserved {F}(a out:state 64 F) root stack ev rec tail l bs tx msg fence first:
nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l a ->
(forall owns,runtime_tables_owning a bs tx msg fence first owns ->runtime_tables_owning out bs tx msg fence first owns) ->
observed_equal a out ev rec ->
(forall x,scratchStart<=w2n x ->kept_class ev rec x ->x<>(ev+n2w 0)%w ->handler_outside ev rec x ->
bank_apart a ev x ->memory out x=memory a x) ->
reserved_chain a bs tx msg fence first((ev,rec)::tail) ->reserved_chain out bs tx msg fence first((ev,rec)::tail).
Proof.
intros N Live Tables Obs Cells(owns & Rt & Res).
destruct(nested_frame_geometry _ _ _ N)as((Fe & Gap & _) & _).
pose proof Live as(Sx & Ps & Pl & L88).
pose proof(executing_stack_floor a ev rec Sx)as Low.
pose proof Fe as(Pf & Roof & _);change scratchEnd with 2965299200 in Roof;change(scratchStart<=w2n ev)in Pf.
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
assert(R32:w2n(rec+n2w 32)%w=w2n rec+32)by(apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
pose proof(proj1 Ps)as(tab & keys & nodes & ord & tcap & size & stride & T136 & _ &(O1 & O2 & O3 & O4 & O5) & _ & Rord & G & _).
pose proof(G l L88)as Tl.
pose proof Sx as((Ev & Cur & Empty & Placed) & _ & _).
pose proof Placed as(b0 & h0 & c0 & fp & top & B & Hh & C & Size & Limit & Floor & Fit & _).
assert(KeepA:forall x,(x=(ev+n2w 136)%w \/exists i,List.In i[32;40;48;80] /\x=(tab+n2w i)%w) ->memory out x=memory a x).
{ intros x X.
assert(W:(w2n x=w2n ev+136) \/(w2n rec+104<=w2n x /\w2n x+8<=w2n tab+88)).
{ destruct X as[->|(i & I & ->)];[left;apply Off;lia|right;rewrite frame_slot_offset by(cbn in I;change(dimword 64)with 18446744073709551616;intuition nia);cbn in I;intuition nia]. }
assert(Ne:forall i,List.In i[0;8;16;64;72;104;120;128;160;184;192;232] ->x<>(ev+n2w i)%w).
{ intros i I E;subst x;rewrite Off in W by(cbn in I;intuition lia);cbn in I;intuition lia. }
apply Cells.
- destruct W;nia.
- split;[right;destruct W;nia|intros i I;apply Ne;cbn in I|-*;intuition].
- apply Ne;cbn;tauto.
- split;[intros i I;apply Ne;cbn in I|-*;intuition|intro E;subst x;rewrite R32 in W;nia].
- intros base cap Bb Cb;rewrite B in Bb;injection Bb as <-;rewrite C in Cb;injection Cb as <-.
destruct W as[W|W];[right;lia|destruct(Pl b0 c0 B C)as[P1|P1];[left;nia|right;nia]]. }
exists owns;split;[exact(Tables owns Rt)|].
intros p r[E|I]b len Seg.
- injection E as E1 E2;subst p r.
apply(Res ev rec(or_introl eq_refl)b len);apply(relocated_back_five a out ev tab b len T136);[|intros i Ii|exact Seg].
+ apply KeepA;left;reflexivity.
+ apply KeepA;right;exists i;auto.
- destruct(nested_records_above _ _ _ _ _ N p r I)as(Above & Fr).
pose proof Ps as(_ & Tl2 & _).
pose proof(full_pair a p r(Tl2 p r I))as(tab' & ok & on & oo & oc & size' & stride' & Q136 & _ & Order' & _ & Rb' & _).
pose proof Order' as(Q1 & Q2 & Q3 & Q4 & Q5).
pose proof Fr as(_ & Roof' & _);change scratchEnd with 2965299200 in Roof'.
assert(KH:forall x,w2n ev+280<=w2n x ->memory out x=memory a x)by(intros x X;apply Obs;split;[right;exact X|intro Ex;subst x;rewrite R32 in X;lia]).
apply(Res p r(or_intror I)b len);apply(relocated_back_five a out p tab' b len Q136);[|intros i Ii|exact Seg].
+ apply KH;rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia.
+ apply KH;rewrite frame_slot_offset by(cbn in Ii;change(dimword 64)with 18446744073709551616;intuition lia);lia.
Qed.

(* Bank placement and the log header handle across jumps. *)
Definition placeP {F}(x:state 64 F)(ev rec l:word 64):=executing_stack_words x ev rec /\bank_placement x ev rec l /\gas_cell x ev 88=panSem.Word l.
Lemma placeP_data {F}(x y:state 64 F) ev rec l:memory_globals y=memory_globals x ->placeP x ev rec l ->placeP y ev rec l.
Proof.
intros Eq((Stack & Bank & Record) & Pl & L88);pose proof(f_equal fst Eq:memory y=memory x)as Mem.
split;[split;[exact(startup_stack_data x y ev rec Eq Stack)|split;[exact(bank_exclusion_data x y ev rec Eq Bank)|exact(ProofBatch0066.Qz13c7.same_record x y Eq Record)]]|].
split;[intros base cap Bb Cc;unfold gas_cell in Bb,Cc;rewrite Mem in Bb,Cc;exact(Pl base cap Bb Cc)|unfold gas_cell in *;now rewrite Mem].
Qed.

Theorem jump_body_place {F} conditional(s t:state 64 F)ev rec l r:
mapped s ->frame_record ev ->w2n rec+104<=w2n ev ->placeP s ev rec l ->evaluate(jump_body conditional,s)=(r,t) ->launch_flow r ->placeP t ev rec l.
Proof.
intros M Fr Gap Live Run Flow.
set(P:=fun x:state 64 F=>placeP x ev rec l).
assert(T:forall x y,memory_globals y=memory_globals x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y)
by(intros x y Eq _ _;exact(placeP_data x y ev rec l Eq)).
pose proof(proj1(proj2 Fr))as Top;change(w2n ev+280<=2965299200)in Top.
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros;rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);reflexivity).
assert(Ne0:forall i,0<i<=232 ->(ev+n2w i)%w<>(ev+n2w 0)%w)by(intros i I E;apply(f_equal(@w2n 64))in E;rewrite !Off in E by lia;lia).
assert(Pres:preserves_phrase(jump_body conditional)s P(jump_body conditional)).
{ refine(framed_invariant_check(jump_body conditional)s P T _ _ _ _ M(jump_body conditional)(jump_checked_dest conditional)).
- intros q H;apply orb_true_iff in H as[Chosen|Old].
+ intros x res y At L E Good;pose proof(jump_mark_shape q Chosen)as ->.
pose proof L as(W & Pl & L88);pose proof W as((Ev & _) & _).
assert(A:eval x(gas_addr(strlit "ev")0)=Some(ValWord(ev+n2w 0)%w))by exact(gas_address_eval x _ ev 0 Ev).
assert(Width:forall v0,eval x(RField 0(Var Local(strlit "dest")))=Some v0 ->exists w,v0=ValWord w)
by exact(scoped_projection_stores jump_dest_write jump_dest_helpers jump_helpers_exclude_dest(jump_body conditional)FEMPTY(jump_scoped_dest conditional)s x _ _(proj1 M)ltac:(intros k sh Bad;discriminate Bad)At Chosen).
pose proof(bank_pc_store x x y ev rec _ _ res Fr Gap A Width(conj W(fun _ _=>eq_refl))E)as(Wy & _).
assert(Fk:forall i,0<i<=232 ->gas_cell y ev i=gas_cell x ev i)by(intros i I;unfold gas_cell;exact(store_word_other x y _ _ _ res A Width E _(Ne0 i I))).
split;[exact Wy|split].
* intros base cap Bb Cc;rewrite Fk in Bb,Cc by lia;exact(Pl base cap Bb Cc).
* rewrite Fk by lia;exact L88.
+ intros x res y At L E Good;pose proof(path_mapped _ _ _ _ M At)as Mx;pose proof L as(W & Pl & L88).
split;[exact(executing_stack_phrase q x y ev rec 2 res Old Mx Fr(proj1 W)(proj1(proj2 W))(proj2(proj2 W))E Good)|].
exact(stack_phrase_placement q x y ev rec l 2 res Old Mx Fr Gap W Pl L88 E Good).
- intros site f args H Here;apply orb_true_iff in H as[Read|Write].
+ intros x body ls rt r0 z At L Enter E Fl;pose proof(path_mapped _ _ _ _ M At)as Mx.
destruct Enter as(vs & A0 & Look & _);rewrite(proj1 Mx)in Look;pose proof(arithmetic_reader_sound 5 f Read vs body ls rt Look(set_locals ls(dec_clock x))z r0(proj1 Mx)E)as Eq.
exact(placeP_data x z ev rec l Eq L).
+ exact(checked_function_invocation(jump_body conditional)s P T stack_effect(placement_stack_writer(jump_body conditional)s ev rec l M Fr Gap)M 2 site f args Write Here). }
exact(Pres s r t(reached_root _ _)Live Run Flow).
Qed.

Theorem jump_frame_place {F} conditional(s t:state 64 F)ev rec l:
eval s frame_opcode_fetch=Some(ValWord(n2w(jump_byte conditional))) ->mapped s ->frame_record ev ->
w2n rec+104<=w2n ev ->placeP s ev rec l ->evaluate(frame_dispatch_call,s)=(None,t) ->placeP t ev rec l.
Proof.
intros Fetch M Fr Gap Live Call.
set(en:=dispatch_entry s(n2w(jump_byte conditional))).
assert(Action:forall z r,evaluate(dispatcher,en)=(r,z) ->finish_or_error r ->placeP z ev rec l).
{ intros z r Run Good;destruct(jump_route_entry conditional)as(Route & Look).
apply(nullary_catalog_dispatch en z _ _ _(fun x=>placeP x ev rec l)r Route Look eq_refl M
(fun x y=>placeP_data x y ev rec l));[|exact Run|exact Good].
intros u o Body Flow;apply(jump_body_place conditional(set_locals FEMPTY(dec_clock en))u ev rec l o M Fr Gap Live Body);
destruct o;exact Flow ||contradiction. }
destruct(source_work_total statement_steps frame_dispatch_call s)as(k & W).
destruct(frame_call_execution s t(n2w(jump_byte conditional))k(proj1 M)Fetch Call W)
as(z & j & J & [(rv & Run & -> & _)|(exn & h & Run & Handler & H & _)]).
- exact(Action z _ Run Logic.I).
- destruct(Action z _ Run eq_refl)as(Lz & Pz & Lxz);pose proof(mapped_preserved _ en _ _ Run M)as Mz.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in * end.
destruct(caught_handler_body caught t exn(proj1 Mz)eq_refl Handler)as(err & ls & u & v & _ & Arg & Body & End).
set(entry:=set_locals ls(dec_clock caught))in *.
pose proof Lz as((Ev & Cur & Empty & _) & _ & _).
destruct(exception_frame_keys entry u ev rec err v [] eq_refl Mz Empty Ev Cur Fr Gap Arg Body)as(_ & Keep).
pose proof(proj1(proj2 Fr))as Top;change(w2n ev+280<=2965299200)in Top.
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
assert(R32:w2n(rec+n2w 32)%w=w2n rec+32)by(apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
assert(Mem:memory t=memory u)by exact(f_equal(@memory 64 _)End).
assert(Fk:forall q,List.In q [8;88;232] ->memory u(ev+n2w q)%w=memory entry(ev+n2w q)%w).
{ intros q K;apply Keep;split.
- intros i I E;apply(f_equal(@w2n 64))in E;destruct K as[<-|[<-|[<-|[]]]];destruct I as[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]];rewrite !Off in E by lia;lia.
- intro E;apply(f_equal(@w2n 64))in E;rewrite Off,R32 in E by(destruct K as[<-|[<-|[<-|[]]]];lia);destruct K as[<-|[<-|[<-|[]]]];lia. }
split;[exact(executing_stack_data u t ev rec(f_equal(@memory_globals _)End)(executing_stack_exception entry u ev rec err v Mz Fr Gap Lz Arg Body))|].
split.
+ intros b1 c1 Bb Cc;unfold gas_cell in Bb,Cc;rewrite Mem,Fk in Bb,Cc by(cbn;auto);exact(Pz b1 c1 Bb Cc).
+ unfold gas_cell;rewrite Mem,Fk by(cbn;auto);exact Lxz.
Qed.

Import Qz1b06 Qz1b17 Qz1b03 Qz1b08.
(* The packet invariant across a JUMP/JUMPI dispatch on the active frame. *)
Theorem jump_xinv {F} conditional(a out:state 64 F) root stack ev rec tail l:
eval a frame_opcode_fetch=Some(ValWord(n2w(jump_byte conditional))) ->mapped a ->nested_frames root stack((ev,rec)::tail) ->
xinv ev rec tail l a ->evaluate(frame_dispatch_call,a)=(None,out) ->xinv ev rec tail l out.
Proof.
intros Fetch M N Live Call.
destruct(nested_frame_geometry _ _ _ N)as((Fe & Gap & _) & _).
pose proof Live as(Sx & Ps & Pl & L88).
pose proof(executing_stack_floor a ev rec Sx)as Low.
destruct(jump_frame_place conditional a out ev rec l Fetch M Fe Gap(conj Sx(conj Pl L88))Call)as(Wo & Plo & L88o).
split;[exact Wo|split;[|exact(conj Plo L88o)]].
pose proof Ps as(Act & Tl & _).
pose proof Act as(tab0 & k0 & n0 & o0 & c0 & z0 & st0 & _ & R0 & _).
destruct(ready_heap a tab0 k0 n0 o0 c0 z0 st0 R0)as(hp & Hp & Hi).
set(op:=(n2w(jump_byte conditional)):word 8).
assert(Fop:eval a frame_opcode_fetch=Some(ValWord(w2w op)))by(destruct conditional;exact Fetch).
assert(Pr:priced_stack_at a op)by(left;right;right;right;right;left;exists conditional;destruct conditional;reflexivity).
destruct(priced_dispatch_footprint a out ev rec hp op Pr Fop M Fe Low Gap(proj1 Sx)Hp Hi Call)as(_ & Keys & Wlow).
pose proof(jump_frame_banks conditional a out ev rec Fetch M Fe Gap Sx Call)as(_ & Obs).
pose proof Sx as((Ev & Cur & Empty & St) & Bank & Rx).
pose proof St as(base & sp & cap & fp & top & B & S & C & Size & Limit & Lw & Fit & Hpt & Lo & Floor & Ordered & Top).
pose proof Fe as(Pf & Roof & _);change scratchEnd with 2965299200 in Roof;change(scratchStart<=w2n ev)in Pf.
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
assert(R32:w2n(rec+n2w 32)%w=w2n rec+32)by(apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
assert(Ba:forall x,(w2n x+8<=w2n base \/w2n base+32*w2n cap<=w2n x) ->bank_apart a ev x).
{ intros x X b c Bb Cc;rewrite B in Bb;injection Bb as <-;rewrite C in Cc;injection Cc as <-;exact X. }
(* every cell below ev or at +88/+136, or at least ev+280, outside the pc and handler fields *)
assert(Kc:forall x,(w2n x+8<=scratchStart \/(w2n rec+104<=w2n x /\w2n x<w2n ev) \/x=(ev+n2w 88)%w \/x=(ev+n2w 136)%w) ->
bank_apart a ev x ->memory out x=memory a x).
{ intros x X Bx.
assert(Ne:forall i,List.In i[0;8;16;64;72;104;120;128;160;184;192;232] ->x<>(ev+n2w i)%w).
{ intros i I E;subst x;destruct X as[X|[X|[X|X]]];
[rewrite Off in X by(cbn in I;intuition lia);lia|rewrite Off in X by(cbn in I;intuition lia);lia| |];
apply(f_equal(@w2n 64))in X;rewrite !Off in X by(cbn in I;intuition lia);cbn in I;intuition lia. }
assert(Nr:x<>(rec+n2w 32)%w).
{ intro E;subst x;destruct X as[X|[X|[X|X]]];[rewrite R32 in X;lia|rewrite R32 in X;lia|apply(f_equal(@w2n 64))in X;rewrite R32,Off in X by lia;lia|apply(f_equal(@w2n 64))in X;rewrite R32,Off in X by lia;lia]. }
apply(jump_frame_cell conditional a out ev rec x Fetch M Fe Gap).
- split;[destruct X as[X|[X|[X|X]]];[left;exact X|right;exact(proj1 X)|right;subst x;rewrite Off by lia;lia|right;subst x;rewrite Off by lia;lia]|].
intros i I;apply Ne;cbn in I|-*;intuition.
- apply Ne;cbn;tauto.
- split;[intros i I;apply Ne;cbn in I|-*;intuition|exact Nr].
- exact(conj Sx(conj Bx eq_refl)).
- exact Call. }
apply(packet_state_precise a out root stack ev rec tail hp N Ps Hp).
- exact(proj1(evaluate_invariants _ _ _ _ Call)).
- intros low(h & H & Bd);exists h;rewrite(Keys(strlit "heap_ptr")ltac:(vm_compute;tauto));exact(conj H Bd).
- intros x A.
pose proof(bank_misses_packet a ev rec base(w2n cap)hp(full_pair a ev rec Act)Fe Hp Lw Fit
ltac:(destruct(Pl base cap B C)as[P|P];[left;intros l' L';rewrite L88 in L';injection L' as <-;exact P|right;exact P])x A)as Bm.
apply Kc;[|exact(Ba x Bm)].
destruct(active_cell_shape a ev rec hp x(full_pair a ev rec Act)Fe Hp A)as[X|[X|[->| ->]]];auto.
- intros x A;apply Obs;split;[right;exact A|intro E;subst x;rewrite R32 in A;lia].
- intros p q b len In Rs x Cw.
destruct(reserved_allocated a p q b len x(full_pair a p q(Tl p q In))Rs Cw)as(h & H & Lo2 & _).
unfold heap_ptr_at in Hp;rewrite Hp in H;injection H as <-;exact(Wlow x Lo2).
Qed.
End Qz1bed.

Module Qz1bee.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz94e Qz255 Qz19d Qz191 Qz248 Qz2bf Qz2f5 Qz352 Qz123 Qz51 Qz5 Qz3 Qz7e Qz473 Qz2b8 Qza5 Qz46 Qze5 Qz49 Qzdb Qz96c Qz843.
Open Scope N_scope.
Import Qz1a2 Qz256 Qzc Qz10 Qz1 Qz96d Qz96f Qz94b Qz96b Qz2cd Qz4c1 Qz249 Qz4c7 Qz4c8 Qz2f4 Qz431 Qz31f Qz2b7 Qz1b ProtectedGlobal Qz2a5 Qz2b8 Qz2a6 Qz198 Qz1a6 Qz63 Qz2c8.
Import asm.
Import panLang.
Import Qz4c5 Qz31f Qz7f Qz4c7.
Import Qz976 Qz970 Qz4a.
Import Qzf95 Qzff2 Qzfb8.
Import Parameters.
Theorem expand_protects_scratch_word {F}(s:state 64 F) (ev sp addr:word 64):
code s=guest_table ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->w2n sp<=w2n ev ->w2n ev+280<=scratchEnd ->
w2n sp<=w2n addr ->addr<>(ev+n2w 32)%w ->addr<>(ev+n2w 40)%w ->
(forall p u args,reached expand_body s p u ->calls_here p(strlit "memzero")args ->
forall d n,extra.OPT_MMAP(eval u)args=Some[ValWord d;ValWord n] ->w2n d+w2n n<=w2n sp) ->
table_writes_separate expand_body s addr.
Proof.
intros C Ev Ord Roof Above A32 A40 Bounds.
destruct expand_syntax as(Check & Scalar & Globals);destruct expand_helpers_closed as(Closed & Pure).
apply(direct_writer_footprint expand_slot (fun _ _=>false)(fun f=>alloc_member f||bool_decide(f=strlit "memzero")) _ _ _ Check).
- intros p u f args b ls rt At Site Allow En;pose proof(path_code _ _ C _ _ At)as Cu.
apply orb_true_iff in Allow as[Reader|Zero].
+ pose proof(excluded_body any_store alloc_member Pure u f args b ls rt Cu En Reader)as Safe.
split;intros a e st dst;[intros v Reach|intro Reach];pose proof(excluded_reach any_store alloc_member Pure _ (set_locals ls(dec_clock u)) _ st Cu Safe Reach)as Bad;discriminate Bad.
+ apply bool_decide_spec in Zero;subst f;apply(memzero_summary u (strlit "memzero") args b ls rt addr Cu eq_refl En).
intros d n Eval;specialize(Bounds p u args At Site d n Eval);change scratchEnd with 2965299200 in Roof;change(dimword 64)with 18446744073709551616;lia.
- intros a e u dst v At Ok D V;destruct(expand_slot_address a e Ok)as(i & I & ->).
pose proof(proj2(reached_keeps_key _ _ (proj1 active_writer_table) _ _ _ _ C Globals At))as G.
rewrite(gas_address_eval u _ ev i(eq_trans G Ev))in D;injection D as <-.
destruct(scoped_stores_scalar expand_mark expand_member Closed expand_body FEMPTY Scalar s u _ e C
ltac:(intros k sh Bad;discriminate Bad) At Ok v V)as(w & ->).
split;[destruct I as[->| ->];assumption|exact Logic.I].
- intros a e st dst At Bad;discriminate Bad.
Qed.
End Qz1bee.

Module Qz1bef.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz94e Qz255 Qz19d Qz191 Qz248 Qz2bf Qz2f5 Qz352 Qz123 Qz51 Qz5 Qz3 Qz7e Qz473 Qz2b8 Qza5 Qz46 Qze5 Qz49 Qzdb Qz96c Qz843.
Open Scope N_scope.
Import Qz1a2 Qz256 Qzc Qz10 Qz1 Qz96d Qz96f Qz94b Qz96b Qz2cd Qz4c1 Qz249 Qz4c7 Qz4c8 Qz2f4 Qz431 Qz31f Qz2b7 Qz1b ProtectedGlobal Qz2a5 Qz2b8 Qz2a6 Qz198 Qz1a6 Qz63 Qz2c8.
Import asm.
Import panLang.
Import Qz4c5 Qz31f Qz7f Qz4c7.
Import Qz976 Qz970 Qz4a.
Import Qzf95 Qzff2 Qzfb8.
Import Parameters.
Import Qz1bee Qz1bdb Qz2cd Qz2d4.

Theorem ordered_expansion_high {F}(s t:state 64 F) ev mem len cap amount fp sp r:
code s=guest_table ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->has_word s(strlit "expand_by")amount ->
gas_cell s ev 24=Word mem ->gas_cell s ev 32=Word len ->gas_cell s ev 40=Word cap ->
FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord fp) ->FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp) ->
w2n mem+w2n cap<=w2n fp ->w2n fp<=w2n sp ->w2n len<=w2n cap ->w2n sp<=w2n ev ->
w2n ev+280<=scratchEnd ->w2n amount<274877906944 ->evaluate(expand_body,s)=(r,t) ->
forall addr,w2n sp<=w2n addr ->addr<>(ev+n2w 32)%w ->addr<>(ev+n2w 40)%w ->memory t addr=memory s addr.
Proof.
intros C Ev X Mem Len Cap Fp Sp Fit Order Count Before Roof Small Run a High A32 A40.
refine(run_memory_cell expand_body s a C _ (_,s)(reached_root _ _) eq_refl r t Run).
apply(expand_protects_scratch_word s ev sp a C Ev Before Roof High A32 A40).
change scratchEnd with 2965299200 in Roof.
assert(Shape:expand_body=em_shape)by reflexivity.
rewrite Shape;exact(em_zero_dst_ordered s ev mem len cap amount fp sp C Ev X Mem Len Cap Fp Sp Fit Order Count Before ltac:(lia) ltac:(lia) ltac:(lia)).
Qed.
End Qz1bef.

Module Qz1bf0.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import asm.
Import panLang.
Import panSem panProps.
Import Qz1 Qz2 Qzb Qz17 Qz1f Qz23 Qz20 Qz31 Qz32.
Open Scope N_scope.

Import Parameters SourceSemantics.
Import Qz12 Qz27 Qz3c.
Import Qz3d Qz34.

Import string.
Import mlstring.
Import Qz5 Qz3 Qz0.
Import Ast.

Import Qz13 Qz7 Qz8 Qza Qz9 Qz2a Qzb.
Import Qz3e Qz3f Qz18.
Import Qz40 Qz1b Qz3c.
Import Qzc7 Qz49.
Import Qzc8.
Import backend_common.
Import Qzf9a Qzd7 Qz63 Qz159.
Import Qzf9b Qz3fb.
Import Qzf9c Qz2d6.
Local Opaque guest_table evaluate.
Import Qzfa8 Qzfaf Qzfa7 Qz51 Qzdb Qzd8a Qze5 Qz152 Qz2e4 Qz4c Qzda.
Import Qzfb0 Qzfb1 Qz11f Qze2 Qz11e.
Local Opaque endpoint_pricing.
Import Qzfb2 Qzfaa Qz464.
Import Qzfbc Qzfba Qzfbb Qzfb8 Qzfb9 Qz1a6 Qz7f Qzfa8 Qza8 Qz941 Qz152 Qz2e4 Qzda Qzf95 Qz46.
Local Opaque guest_table evaluate.
Import Qz1bef Qz1bdb Qz2cd Qz2d4.
Import Qz1409 Qz113c Qz1197.
Import Qzf96 Qzf97 Qz410 Qz5f.
Theorem memory_charge_debit {F}(s t:state 64 F) rv ev(mem len cap fp sp base:word 64) a b c d h i j k:
mapped s ->frame_record ev ->active_child s ev ->
FLOOKUP(locals s)(strlit "base")=Some(ValWord base) ->
FLOOKUP(locals s)(strlit "start")=Some(call_value a b c d) ->FLOOKUP(locals s)(strlit "size")=Some(call_value h i j k) ->
gas_cell s ev 24=Word mem ->gas_cell s ev 32=Word len ->gas_cell s ev 40=Word cap ->
FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord fp) ->FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp) ->
w2n mem+w2n cap<=w2n fp ->w2n fp<=w2n sp ->w2n len<=w2n cap ->w2n sp<=w2n ev ->
evaluate(function_body guestFn_charge_with_memory,s)=(Some(panSem.Return rv),t) ->
spendable t ev+w2n base<=spendable s ev /\
(guest_arenas s ->placed_frame_buffer s ev ->placed_frame_buffer t ev) /\
(guest_arenas s ->guest_arenas t) /\
(forall key,List.In key expansion_global_keys ->FLOOKUP(globals t)key=FLOOKUP(globals s)key) /\
(forall addr,w2n sp<=w2n addr ->addr<>(ev+n2w 32)%w ->addr<>(ev+n2w 40)%w ->
addr<>(ev+n2w 64)%w ->addr<>(ev+n2w 184)%w ->memory t addr=memory s addr).
Proof.
intros M Fr Ev Bs Sa Sz Mem Len Cap Fp Sp Fit Order Count Before Run.
destruct(frame_record_room ev Fr)as(Hi & _);change scratchEnd with 2965299200 in Hi.
unfold function_body in Run;cbn[guestFn_charge_with_memory body]in Run.
destruct(bound_coverage_quote s t _ rv a b c d h i j k M Sa Sz Run)as(f & dl & mid & last & Mm & MG & Lmid & Tail & Mtl & Gtl & Bd & Ald & Cov).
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
assert(Amt:has_word gen(strlit "amount")tot)by(unfold gen,has_word;cbn;reflexivity).
pose proof(charge_spendable gen z2 ev tot v2 (mapped_preserved _ aen z _ Add Mm) Fr EvG Amt Cr2)as Debit.
assert(Min:w2n base<=w2n tot).
{ destruct(decide(ValWord tot=ValWord gas_ceiling_word))as[Eq|NE].
- injection Eq as ->;pose proof(w2n_lt base);change(dimword 64)with 18446744073709551616 in *;change(w2n gas_ceiling_word)with 18446744073709551615;lia.
- destruct(nonsaturated_add_extent aen z base f (ValWord tot) Ha Hb Add NE)as(sum & Eq & Ext);injection Eq as <-;lia. }
destruct(charge_gas_frame gen z2 ev v2 EvG Cr2)as(Gz2 & Mz2).
(* extend_memory(x.1) *)
destruct(call_then_return _ _ _ _ _ _ Tail3)as(vs3 & pc3 & ls3 & sh3 & v3 & z3 & Ar3 & Lr3 & Cr3 & Tail4).
cbn[extra.OPT_MMAP eval set_locals locals]in Ar3;unfold w in Ar3;cbn[set_var set_locals locals]in Ar3;rewrite FLOOKUP_UPDATE in Ar3;cbn in Ar3.
rewrite Lmid,FLOOKUP_UPDATE in Ar3;cbn in Ar3;injection Ar3 as <-.
assert(FnE:FLOOKUP guest_table(strlit "extend_memory")=Some([(strlit "expand_by",One)],(function_body guestFn_extend_memory,One)))by(vm_compute;reflexivity).
assert(Cz2:code z2=guest_table)by(rewrite(evaluate_code_invariant _ _ _ _ Cr2);exact Cw).
unfold lookup_code in Lr3;cbn[code set_locals]in Lr3;rewrite Cz2,FnE in Lr3;destruct(_ && _)%bool in Lr3;[injection Lr3 as <- <- <-|discriminate Lr3].
lazymatch type of Cr3 with evaluate(_,?en)=_=>set(een:=en)in Cr3 end.
change(evaluate(expand_body,een)=(Some(panSem.Return v3),z3))in Cr3.
assert(Ne:forall o,o=24 \/o=32 \/o=40 ->memory een(ev+n2w o)%w=memory s(ev+n2w o)%w).
{ intros o Ko;change(memory z2(ev+n2w o)%w=memory s(ev+n2w o)%w);rewrite Mz2;[rewrite <-Mgen;reflexivity| |];
intro Eq;apply(f_equal(@w2n 64))in Eq;rewrite !frame_slot_offset in Eq by(change(dimword 64)with 18446744073709551616;lia);lia. }
assert(Ge:globals een=globals s)by(change(globals z2=globals s);rewrite Gz2;exact Ggen).
assert(Me:mapped een)by exact(mapped_preserved _ gen z2 _ Cr2 (mapped_preserved _ aen z _ Add Mm)).
assert(X:has_word een(strlit "expand_by")dl)by(unfold een,has_word;cbn;reflexivity).
assert(E:active_child een ev)by(unfold active_child;now rewrite Ge).
assert(Expand:forall addr,w2n sp<=w2n addr ->addr<>(ev+n2w 32)%w ->addr<>(ev+n2w 40)%w ->memory z3 addr=memory een addr).
{ apply(ordered_expansion_high een z3 ev mem len cap dl fp sp (Some(panSem.Return v3)) (proj1 Me) E X);
try exact Cr3;try assumption;try (rewrite Ge;assumption);
try (unfold gas_cell;rewrite Ne by auto;assumption);lia. }
assert(Keep:forall o,o=64 \/ o=192 ->memory z3(ev+n2w o)%w=memory een(ev+n2w o)%w).
{ intros o Of;apply Expand.
- rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia.
- intro Eq;apply(f_equal (@w2n 64))in Eq;rewrite !frame_slot_offset in Eq by(change(dimword 64)with 18446744073709551616;lia);lia.
- intro Eq;apply(f_equal (@w2n 64))in Eq;rewrite !frame_slot_offset in Eq by(change(dimword 64)with 18446744073709551616;lia);lia. }
destruct(ret_state _ _ _ _ Tail4)as(Mt & Gt).
assert(End:spendable t ev=spendable z2 ev).
{ unfold spendable,Qz2cd.cell_nat,gas_cell;rewrite Mtl,Elast.
change (spendable u ev=spendable z2 ev).
transitivity(spendable z3 ev);unfold spendable,Qz2cd.cell_nat,gas_cell.
- rewrite Mt;reflexivity.
- rewrite !Keep by auto;reflexivity. }
unfold spendable,Qz2cd.cell_nat,gas_cell in Debit;rewrite Mgen in Debit.
split.
- rewrite End;unfold spendable,Qz2cd.cell_nat,gas_cell;lia.
- split.
{ intros Arena Buffer.
apply(buffer_data_transfer z3 t ev).
- unfold memory_globals;rewrite Mtl,Gtl,Elast;change((memory u,globals u)=(memory z3,globals z3));now rewrite Mt,Gt.
- refine(bounded_expansion_buffer een z3 ev dl v3 fp sp Me Fr E
(globals_give_arenas s een (eq_sym Ge) Arena) _ _ Order Before _ X ltac:(lia) Cr3).
+ now rewrite Ge.
+ now rewrite Ge.
+ apply(buffer_fields_transfer s een ev);[now rewrite Ge| |exact Buffer].
intros off Offset;apply Ne;exact Offset. }
split.
{ intros Arena;apply(globals_give_arenas z3 t).
- rewrite Gtl,Elast;change(globals z3=globals u);now rewrite Gt.
- refine(expansion_arenas een z3 v3 Me _ Cr3);exact(globals_give_arenas s een (eq_sym Ge) Arena). }
split.
+ intros key Key;rewrite Gtl,Elast;change(FLOOKUP(globals u)key=FLOOKUP(globals s)key);rewrite Gt.
change(FLOOKUP(globals z3)key=FLOOKUP(globals s)key);rewrite(expansion_export een z3 key v3 Key (proj1 Me) Cr3);now rewrite Ge.
+ intros addr High N32 N40 N64 N184;rewrite Mtl,Elast;change(memory u addr=memory s addr).
rewrite Mt;change(memory z3 addr=memory s addr);rewrite Expand by assumption.
change(memory z2 addr=memory s addr);rewrite Mz2 by assumption;now rewrite Mgen.
Qed.

Import Qz113c Qzedb Qzd91 Qz843.
End Qz1bf0.

Module Qz1bf1.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import asm.
Import panLang.
Import panSem panProps.
Import string.
Import mlstring.
Import Ast.
Import Qz5 Qz3 Qz1 Qzb Qz1bf0 Qzf96 Qz46 Qzdb Qze5 Qz17 Qz11e Qz11f Qz113c Qzedb Qzd91 Qz843 Qz2d4 Qz5f Qzef9 Qz2b2 Qz49 Qz64 Qz1a6 Qz4c Qzd8a.
Open Scope N_scope.
Theorem charge_buffer_stack {F}(s t:state 64 F) rv ev rec base a b c d h i j k:
mapped s ->frame_record ev ->placed_frame_buffer s ev ->startup_stack s ev rec ->guest_arenas s ->
FLOOKUP(locals s)(strlit "base")=Some(ValWord base) ->
FLOOKUP(locals s)(strlit "start")=Some(call_value a b c d) ->FLOOKUP(locals s)(strlit "size")=Some(call_value h i j k) ->
evaluate(function_body guestFn_charge_with_memory,s)=(Some(panSem.Return rv),t) ->
spendable t ev+w2n base<=spendable s ev /\ placed_frame_buffer t ev /\ startup_stack t ev rec.

Proof.
intros M Fr Buf (Ev & Cur & Empty & Stack)
Arena Bs Sa Sz Run.
pose proof Buf as(fp & Fp & Floor & Count & Fit).
destruct Stack as(b0 & h0 & cap & fp' & top & B & H & C & HCap & Limit & Min & Max & Sp & Fp' & _ & Order & Before).
rewrite Fp in Fp';injection Fp' as <-.
destruct(memory_charge_debit s t rv ev (load_table(memory s)ev 24) (load_table(memory s)ev 32)
(load_table(memory s)ev 40) fp top base a b c d h i j k M Fr Ev Bs Sa Sz
(load_cell_word _ _ _) (load_cell_word _ _ _) (load_cell_word _ _ _) Fp Sp Fit Order Count Before Run)
as(Debit & Layouts & Arenas & Keys & Words).
destruct(Arenas Arena)as(hp & fp2 & sp2 & (_ & Fp2 & Sp2) & _ & _ & Floor2 & Order2 & _).
split;[exact Debit|split;[exact(Layouts Arena Buf)|]].
assert(Fields:forall o,List.In o [8;16;232] ->gas_cell t ev o=gas_cell s ev o).
{ intros o Ko;destruct Fr as(_ & Hi & _);change(w2n ev+280<=2965299200)in Hi.
destruct Ko as[<-|[<-|[<-|[]]]];apply Words;
first[rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia|
intro Eq;apply(f_equal (@w2n 64))in Eq;rewrite !frame_slot_offset in Eq by(change(dimword 64)with 18446744073709551616;lia);lia]. }
unfold startup_stack,active_child,empty_word in *.
destruct Empty as(ew & Ew).
split;[rewrite Keys by(cbn;auto 9);exact Ev|split;[rewrite Keys by(cbn;auto 9);exact Cur|split]].
- exists ew;rewrite Keys by(cbn;auto 9);exact Ew.
- rewrite Keys in Sp2 by(cbn;auto 9);rewrite Sp in Sp2;injection Sp2 as <-.
exists b0,h0,cap,fp2,top;rewrite !Fields by(cbn;auto);repeat first[assumption|split|rewrite Keys by(cbn;auto 9)].
Qed.

Corollary memory_charge_stack {F}(s t:state 64 F) rv ev rec base a b c d h i j k:
mapped s ->frame_record ev ->placed_frame_buffer s ev ->startup_stack s ev rec ->guest_arenas s ->
FLOOKUP(locals s)(strlit "base")=Some(ValWord base) ->
FLOOKUP(locals s)(strlit "start")=Some(call_value a b c d) ->FLOOKUP(locals s)(strlit "size")=Some(call_value h i j k) ->
evaluate(function_body guestFn_charge_with_memory,s)=(Some(panSem.Return rv),t) ->
spendable t ev+w2n base<=spendable s ev /\ startup_stack t ev rec.

Proof.
intros M Fr Buf St Arena B Sa Sz E.
destruct(charge_buffer_stack s t rv ev rec base a b c d h i j k M Fr Buf St Arena B Sa Sz E)as(Debit & _ & Stack);auto.
Qed.
End Qz1bf1.

Module Qz1bf2.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import asm.
Import panLang.
Import panSem panProps.
Import string.
Import mlstring.
Import Ast.
Import Qz5 Qz3 Qz1 Qzb Qz1bf0 Qzf96 Qz46 Qzdb Qze5 Qz17 Qz11e Qz11f Qz113c Qzedb Qzd91 Qz843 Qz2d4 Qz5f Qzef9 Qz2b2 Qz49 Qz64 Qz1a6 Qz4c Qzd8a.
Open Scope N_scope.

Import Qz1bf1 Qz1403 Qz13d2 Qz13cd Qz13cc Qz13be Qz13ce Qz1219 Qz2cb.
Theorem returning_charge_bank {F}(origin s t:state 64 F) rv ev rec base a b c d h i j k:
mapped s ->frame_record ev ->placed_frame_buffer s ev ->w2n rec+104<=w2n ev ->bank_words origin s ev rec ->guest_arenas s ->
FLOOKUP(locals s)(strlit "base")=Some(ValWord base) ->
FLOOKUP(locals s)(strlit "start")=Some(call_value a b c d) ->FLOOKUP(locals s)(strlit "size")=Some(call_value h i j k) ->
evaluate(function_body guestFn_charge_with_memory,s)=(Some(panSem.Return rv),t) ->
spendable t ev+w2n base<=spendable s ev /\ bank_words origin t ev rec.


Proof.
intros M Fr Buffer Gap ((Stack & Bank & Rc) & Old) Arena Bs Sa Sz Run.
destruct(memory_charge_stack s t rv ev rec base a b c d h i j k M Fr Buffer Stack Arena Bs Sa Sz Run)as(Debit & St).
split;[exact Debit|].
destruct Stack as(V & Cur & Empty & (b0 & h0 & cap & fp & top & _ & _ & _ & _ & _ & _ & _ & Sp & Fp & _ & Order & Before)).
destruct Buffer as(fp' & Fp' & Floor & Count & Fit);rewrite Fp in Fp';injection Fp' as <-.
destruct(memory_charge_debit s t rv ev (load_table(memory s)ev 24)(load_table(memory s)ev 32)(load_table(memory s)ev 40)
fp top base a b c d h i j k M Fr V Bs Sa Sz (load_cell_word _ _ _)(load_cell_word _ _ _)(load_cell_word _ _ _)
Fp Sp Fit Order Count Before Run)as(_ & _ & _ & Keys & Words).
destruct Bank as(base' & capacity & tp & B & C & T & BT & Apart);rewrite Sp in T;injection T as <-.
assert(Room:w2n ev+280<=dimword 64)by(destruct Fr as(_ & Hi & _);change(w2n ev+280<=2965299200)in Hi;change(dimword 64)with 18446744073709551616;lia).
assert(Watch:forall addr,record_observation ev rec addr ->memory t addr=memory s addr).
{ intros addr Ob;pose proof(observation_outside ev rec addr Gap Ob)as Away;apply Words;
try(apply separated_live_slot;[exact Away|exact Room|lia]).
destruct Ob as[(o & Small & ->)|Far];[rewrite frame_slot_offset by lia|];lia. }
assert(Record:forall o,o<64 ->gas_cell t rec o=gas_cell s rec o).
{ intros o H;apply Watch;left;exists o;auto. }
assert(Operands:forall o,o=8 \/ o=232 ->gas_cell t ev o=gas_cell s ev o).
{ intros o [->| ->];apply Words;first[rewrite frame_slot_offset by lia;lia|
intro Eq;apply(f_equal (@w2n 64))in Eq;rewrite !frame_slot_offset in Eq by lia;lia]. }
destruct Rc as(ev' & rec' & V' & Cur' & _ & Low & _ & Tag);unfold active_child in V,V';rewrite V in V';injection V' as <-;rewrite Cur in Cur';injection Cur' as <-.
split;[split;[exact St|split]|].
- exists base',capacity,top;rewrite !Operands by auto;rewrite Keys by(cbn;auto 9);auto.
- exists ev,rec;unfold active_child;rewrite !Keys by(cbn;auto 9).
split;[exact V|split;[exact Cur|split;[exact Fr|split;[exact Low|split;[exact Gap|]]]]].
destruct Tag as[Root|Safe];[left;now rewrite Record by lia|right].
change(saved_words_check(theWord(gas_cell t rec 48))(theWord(gas_cell t rec 56))=true);now rewrite !Record by lia.
- intros addr Ob;rewrite Watch by exact(proj1 Ob);exact(Old addr Ob).
Qed.
End Qz1bf2.

Module Qz1bf3.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import ffi.
Import Ast.
Import Qz3 Qz5 Qz1a3 Qz7e Qz480 Qz45.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz481.
Import Qz482 Qz484 Qz44f Qz48c.
Import Qz51 Qz50 Qz52 Qz2d6 Qz44.
Import Qz48d Qz46d Qz464.
Lemma arithmetic_error_bind {F} key sh f es q fuel:arithmetic_reader fuel f=true ->
@error_preserves_frame F q ->@error_preserves_frame F (DecCall key sh f es q).
Proof.
intros Pure Safe s t x C E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E;destruct(extra.OPT_MMAP _ _) as[vs|];[|discriminate E].
destruct(lookup_code _ _ _) as[[b[ls rt]]|] eqn:L;[|discriminate E];rewrite C in L.
destruct(clock s=?0);[discriminate E|];rewrite fix_clock_evaluate in E.
destruct(evaluate(b,set_locals ls(dec_clock s))) as[[r|]z] eqn:B;[destruct r as[| | | |v|tag exn|evt]|];try discriminate E.
- destruct(_ && _)%bool in E;[|discriminate E];destruct(evaluate(q,_)) as[o u] eqn:Q in E;injection E as -> <-.
pose proof(Safe (set_var key v(set_locals(locals s)z)) u x (eq_trans(evaluate_code_invariant _ _ _ _ B) C) Q) as End.
exact(eq_trans End (arithmetic_reader_sound fuel f Pure _ _ _ _ L (set_locals ls(dec_clock s)) z _ C B)).
- injection E as -> -> <-;exact(arithmetic_reader_sound fuel f Pure _ _ _ _ L (set_locals ls(dec_clock s)) z _ C B).
Qed.

Lemma gas_error_before_safe_suffix {F} es q:@avoids_evm_error F q ->
@error_preserves_frame F (Seq(Call(Some(None,None))(strlit "charge_gas")es)q).
Proof.
intros Safe s t err C E;rewrite(evaluate_eqn(Seq _ _))in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(evaluate(Call _ _ _,s))as[[r|]z]eqn:Call.
- injection E as -> <-.
rewrite evaluate_eqn in Call;cbn[evaluate_body]in Call;destruct(extra.OPT_MMAP _ _)as[vs|]in Call;[|discriminate Call].
destruct(lookup_code _ _ _)as[[p[ls rt]]|]eqn:L in Call;[|discriminate Call].
destruct(clock s=?0)in Call;[discriminate Call|];rewrite fix_clock_evaluate in Call.
assert(Fn:FLOOKUP guest_table(strlit "charge_gas")=Some([(strlit "amount",One)],(function_body guestFn_charge_gas,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite C,Fn in L;destruct(_ && _)%bool in L;[injection L as <- _ <-|discriminate L].
destruct(evaluate(_,set_locals ls(dec_clock s)))as[[o|]u]eqn:Body in Call;[destruct o|];try discriminate Call.
+ destruct(negb _)in Call;discriminate Call.
+ injection Call as -> -> <-;exact(charge_exception_unchanged (set_locals ls(dec_clock s)) u _ err C Body).
- exfalso;exact(Safe z t err (eq_trans(evaluate_code_invariant _ _ _ _ Call) C) E).
Qed.
Theorem memory_charge_exception_unchanged {F}:@error_preserves_frame F (function_body guestFn_charge_with_memory).
Proof.
apply(arithmetic_error_bind _ _ _ _ _ 12);[vm_compute;reflexivity|].
apply(arithmetic_error_bind _ _ _ _ _ 1);[vm_compute;reflexivity|].
apply gas_error_before_safe_suffix, (evm_error_free_sound _ (@evm_safe_callee_sound F 6));vm_compute;reflexivity.
Qed.
End Qz1bf3.

Module Qz1bf4.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import asm.
Import panLang.
Import panSem panProps.
Import string.
Import mlstring.
Import Ast.
Import Qz5 Qz3 Qz1 Qzb Qz1bf0 Qzf96 Qz46 Qzdb Qze5 Qz17 Qz11e Qz11f Qz113c Qzedb Qzd91 Qz843 Qz2d4 Qz5f Qzef9 Qz2b2 Qz49 Qz64 Qz1a6 Qz4c Qzd8a.
Open Scope N_scope.

Import Qz1bf1 Qz1403 Qz13d2 Qz13cd Qz13cc Qz13be Qz13ce Qz1219 Qz2cb.

Import Qz1bf2 Qz1bf3 Qz106 Qz2ff Qze2 Qz7e Qz51 Qz45b.
Lemma charge_lookup_inputs {F}(s:state 64 F) args p ls rt:
mapped s ->Qz7e.entry_call s(strlit "charge_with_memory")args p ls rt ->
p=function_body guestFn_charge_with_memory /\ exists base a b c d h i j k:word 64,
FLOOKUP ls(strlit "base")=Some(ValWord base) /\
FLOOKUP ls(strlit "start")=Some(call_value a b c d) /\ FLOOKUP ls(strlit "size")=Some(call_value h i j k).
Proof.
intros M (vs & Args & Look & _).
assert(Fn:FLOOKUP guest_table(strlit "charge_with_memory")=Some([(strlit "base",One);(strlit "start",quad_shape);(strlit "size",quad_shape)],(function_body guestFn_charge_with_memory,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_ && _)%bool eqn:Ok in Look;[injection Look as <- <- <-|discriminate Look].
apply Bool.andb_true_iff in Ok as[_ Shapes];apply bool_decide_spec in Shapes;
repeat match goal with H:list.LIST_REL _ (_::_) _ |- _=>inversion H;clear H;subst end.
match goal with H:list.LIST_REL _ [] _ |- _=>inversion H;clear H;subst end.
match goal with H:snd(_,One)=shape_of ?v |- _=>destruct v as[[base]| |];try discriminate H end.
repeat match goal with H:snd(_,quad_shape)=shape_of ?v |- _=>
let a:=fresh "a" in let b:=fresh "b" in let c:=fresh "c" in let d:=fresh "d" in
destruct(shape_is_quad v(eq_sym H))as(a & b & c & d & ->);clear H end.
split;[reflexivity|];do 9 eexists;repeat split;reflexivity.
Qed.
Lemma memory_charge_invocation {F}(origin s t:state 64 F) ev rec args p ls rt r:
mapped s ->frame_record ev ->w2n rec+104<=w2n ev ->bank_words origin s ev rec ->
placed_frame_buffer s ev ->guest_arenas s ->Qz7e.entry_call s(strlit "charge_with_memory")args p ls rt ->
evaluate(p,set_locals ls(dec_clock s))=(r,t) ->finish_or_error r ->bank_words origin t ev rec.
Proof.
intros M Fr Gap Bank Buf Arena Enter Run Flow.
destruct(charge_lookup_inputs s args p ls rt M Enter)as(-> & base & a & b & c & d & h & i & j & k & Base & Start & Size).
lazymatch type of Run with evaluate(_,?en)=_=>set(entry:=en)in Run end.
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction.
- apply(proj2(returning_charge_bank origin entry t rv ev rec base a b c d h i j k M Fr Buf Gap Bank Arena Base Start Size Run)).
- change(tag=strlit "EvmErr")in Flow;subst tag.
exact(bank_words_data origin s t ev rec (memory_charge_exception_unchanged entry t ex (proj1 M) Run) Bank).
Qed.
Import Qz11a8 Qz1197.
Lemma buffered_charge_invocation {F}(s t:state 64 F) ev rec args p ls rt r:
mapped s ->frame_record ev ->buffered_stack s ev rec ->guest_arenas s ->
Qz7e.entry_call s(strlit "charge_with_memory")args p ls rt ->
evaluate(p,set_locals ls(dec_clock s))=(r,t) ->finish_or_error r ->buffered_stack t ev rec.
Proof.
intros M Fr (St & Buf) Arena Enter Run Flow.
destruct(charge_lookup_inputs s args p ls rt M Enter)as(-> & base & a & b & c & d & h & i & j & k & Base & Start & Size).
set(en:=set_locals ls(dec_clock s))in Run.
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction.
- destruct(charge_buffer_stack en t rv ev rec base a b c d h i j k M Fr Buf St Arena Base Start Size Run)as(_ & Layout & Stack);split;assumption.
- change(tag=strlit "EvmErr")in Flow;subst tag.
exact(buffered_same_data s t ev rec (memory_charge_exception_unchanged en t ex (proj1 M) Run)(conj St Buf)).
Qed.
End Qz1bf4.

Module Qz1bf5.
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
Import Qzdef Qzd6b Qzd77 Qzde9 Qz17 Qz2f5 ProtectedGlobal Qz2b7 Qz162 Qz4b Qz1a3.
Import Qze5f Qz2d9.
Import Qz7f Qz1a8 Qz4fa Qzed3 Qz4f4 Qz4eb Qzdb Qz46.
Import Qzed4 Qzed6 Qzdff Qz1a2 Qz461 Qz31f Qzdf8 Qzdfe Qz45b Qz2ff Qz106 Qze2 Qz19d.
Import Qzed7 Qzed8 Qz2df Qz2b2 Qz1bf Qzed2 Qz10 Qzc Qz45f Qz51.
Import Qzede Qzedf Qzedb Qzedd.
Local Opaque guest_table guestAst evaluate dispatcher.
Import Qzf00 Qz50e.
Import Qz13e8 Qzeda Qz4f8 Qzef9 Qz2b8 Qzedb ProtectedGlobal Qz2b2.
Import Qz13e9 Qz1bda Qz1bdb Qz2d4 Qz2cd Qz4fa Qz484.
Import Qz7f Qz1a6 Qze5 Qz64 Qz126 Qz707 Qz124 Qz1c5 Qz1c2 Qz251 Qza8.
Import Qz1bde Qz63 Qz4e9 Qzf07 Qz125.
Import Qz3c.
Import Qz82e.

Import Qz1bf1 Qz113c Qz5f Qz410 Qzd91 Qz843 Qz1bdc Qz11f Qz46 Qz1a8.
Definition mload_after_pop:=match function_body guestFn_op_mload with DecCall _ _ _ _ q=>q|_=>Skip end.
Definition mload_after_charge:=match mload_after_pop with Seq _ q=>q|_=>Skip end.
Lemma mload_suffix_neutral:checked_effects(effect_function neutral_stack_call 8)mload_after_charge=true.
Proof. vm_compute;reflexivity. Qed.

Theorem mload_return_debit {F}(s t:state 64 F) ev rec rv:
mapped s ->frame_record ev ->startup_stack s ev rec ->placed_frame_buffer s ev ->guest_arenas s ->
evaluate(function_body guestFn_op_mload,s)=(Some(panSem.Return rv),t) ->
spendable t ev+3<=spendable s ev.
Proof.
intros M Fr Live Buffer Arena Run.
change(evaluate(DecCall(strlit "start")quad_shape(strlit "stack_pop")[]mload_after_pop,s)=(Some(panSem.Return rv),t))in Run.
destruct(returned_bind_state _ _ _ _ _ _ _ _ Run)as(vs & body & ls & rt & val & mid & last & _ & Look & Pop & Body & ->).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ (proj1 M) stack_lookup Look)as ->.
set(en:=set_locals ls(dec_clock s))in Pop.
destruct Live as(V & Cur & Empty & St).
destruct(active_frame_read en ev 16 M Fr V ltac:(lia) eq_refl)as(sp & Read).
destruct(stack_pop_frame en mid ev sp val V Read Pop)as(G & _ & Cells).
pose proof(stack_pop_placed en mid ev (Some(panSem.Return val)) M Fr V St Pop Logic.I)as Prev.
lazymatch type of Body with evaluate(_,?st)=_=>set(x:=st)in Body end.
assert(Gx:globals x=globals s)by exact G.
assert(Sx:startup_stack x ev rec).
{ unfold startup_stack,active_child,empty_word in *;rewrite Gx;auto. }
assert(Ax:guest_arenas x)by exact(globals_give_arenas s x (eq_sym Gx) Arena).
assert(Mx:mapped x)by exact(mapped_preserved _ en _ _ Pop M).
assert(Slots:forall i,List.In i [24;32;40;64;192] ->memory x(ev+n2w i)%w=memory s(ev+n2w i)%w).
{ intros i In;apply Cells;intro Eq;apply offset_equal in Eq;
destruct In as[<-|[<-|[<-|[<-|[<-|[]]]]]];try reflexivity;discriminate. }
assert(Bx:placed_frame_buffer x ev).
{ unfold placed_frame_buffer,load_table in *;cbn zeta in *;rewrite Gx,!Slots by(cbn;auto 8);exact Buffer. }
assert(Bal:spendable x ev=spendable s ev).
{ unfold spendable,Qz2cd.cell_nat,gas_cell;rewrite !Slots by(cbn;auto 8);reflexivity. }
destruct(call_then_return _ _ _ _ _ _ Body)as(args & pc & ls2 & sh & v & post & Args & Lookup & Charge & End).
change(evaluate(mload_after_charge,set_locals(locals x)post)=(Some(panSem.Return rv),last))in End.
cbn[extra.OPT_MMAP eval]in Args;change(locals x)with(locals s |+ (strlit "start",val))in Args;rewrite FLOOKUP_UPDATE in Args;cbn in Args;injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "charge_with_memory")=Some([(strlit "base",One);(strlit "start",quad_shape);(strlit "size",quad_shape)],(function_body guestFn_charge_with_memory,One)))by(vm_compute;reflexivity).
unfold lookup_code in Lookup;rewrite(proj1 Mx),Fn in Lookup;destruct(_ && _)%bool eqn:Ok in Lookup;[injection Lookup as <- <- <-|discriminate Lookup].
apply Bool.andb_true_iff in Ok as[_ Shapes];apply bool_decide_spec in Shapes;
repeat match goal with H:list.LIST_REL _ (_::_) (_::_) |- _=>inversion H;clear H;subst end.
match goal with H:snd(_,quad_shape)=shape_of val |- _=>destruct(shape_is_quad val(eq_sym H))as(a & b & c & d & ->)end.
lazymatch type of Charge with evaluate(_,?q)=_=>set(entry:=q)in Charge end.
destruct(memory_charge_stack entry post v ev rec (n2w 3) a b c d (n2w 32)(n2w 0)(n2w 0)(n2w 0)
Mx Fr Bx Sx Ax eq_refl eq_refl eq_refl Charge)as(Pay & Placed).
pose proof(neutral_stack_phrase mload_after_charge (set_locals(locals x)post) last ev rec 8 _ mload_suffix_neutral
(mapped_preserved _ entry _ _ Charge Mx) Fr Placed End Logic.I)as(_ & Eq).
change(spendable last ev=spendable post ev)in Eq.
change(spendable post ev+3<=spendable x ev)in Pay.
change(spendable last ev+3<=spendable s ev);lia.
Qed.

Import Qz18fe Qz126 Qz125.
Theorem mload_event_debit {F}(s t:state 64 F)(b:word 8) price ev rec:
w2n b=81 ->mapped s ->frame_record ev ->startup_stack s ev rec ->placed_frame_buffer s ev ->guest_arenas s ->
event_step s t(opcode_returned b price) ->spendable t ev+3<=spendable s ev.
Proof.
intros Byte M Fr St Buf Arena (pc & z & rv & Pc & Fetch & Grade & Body & End).
set(en:=dispatch_entry(frame_call_state(before_selection s)pc)(w2w b))in Body.
assert(Route:exists cost,dispatch_route(w2w b:word 64)dispatcher=Some(cost,Some(nullary_leaf(strlit "op_mload")))).
{ change(w2w b:word 64)with(n2w(w2n b):word 64);rewrite Byte;vm_compute;eexists;reflexivity. }
destruct Route as(cost & R);destruct(dispatch_route_sound _ _ _ R en eq_refl)as(_ & Eq & _);rewrite Eq in Body.
assert(Fn:FLOOKUP guest_table(strlit "op_mload")=Some([],(function_body guestFn_op_mload,One)))by(vm_compute;reflexivity).
destruct(nullary_leaf_returns _ _ en z rv (proj1 M) (nullary_lookup _ _ Fn) Body)as(v & last & E & Mem & G).
pose proof(mload_return_debit (set_locals FEMPTY (dec_clock en)) last ev rec v M Fr St Buf Arena E)as Debit.
change(spendable(state_frame t)ev+3<=spendable s ev);rewrite End;change(spendable z ev+3<=spendable s ev).
unfold spendable,Qz2cd.cell_nat,gas_cell;rewrite Mem;exact Debit.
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
Import Qz3 Qz5 Qz1 Qz2bf Qz2a5 Qz2b8 Qz90 Qz9df Qzd89 Qz39b Qze5 Qz46 Qzdb Qzd8a Qzd8d Qz251 Qz2a3 Qz1bf Qz1c5 Qz7e Qz50.
Import Parameters.
Import Qzdef Qzd6b Qzd77 Qzde9 Qz17 Qz2f5 ProtectedGlobal Qz2b7 Qz162 Qz4b Qz1a3.
Import Qze5f Qz2d9.
Import Qz7f Qz1a8 Qz4fa Qzed3 Qz4f4 Qz4eb Qzdb Qz46.
Import Qzed4 Qzed6 Qzdff Qz1a2 Qz461 Qz31f Qzdf8 Qzdfe Qz45b Qz2ff Qz106 Qze2 Qz19d.
Import Qzed7 Qzed8 Qz2df Qz2b2 Qz1bf Qzed2 Qz10 Qzc Qz45f Qz51.
Import Qzede Qzedf Qzedb Qzedd.
Import Qzf00.
Import Qzf02 Qz50d Qz509 Qz718 Qz50b Qz1ad Qza4 Qzf03 Qz64 Qz50e.
Import Qz13e9 Qz13e8 Qzef9.
Import Qzf31 Qzf33.
Import SourceSemantics.
Import Qz12f8 Qz1bd5 Qz5ea Qz5eb Qz169f Qz1bdc.
Import Qz1bdd Qz464 Qz4ef Qz1b Qz25a Qz1a5 Qz1be0 Qz1bde Qz1bdf Qz1c5.
Import Qz466 Qzf32 Qzed6 Qzdff Qz1be4.
Import Qzef8.
Import Qzf05 Qzf00.
Import Qzf08 Qzf41 Qzf40.
Import Qz1218 Qz2f0 Qz4c Qz2da Qz352 Qzd8c Qzef9 Qz950 Qz4ab Qz2e4.
Import Qz1219 Qz13c4 Qz250 Qz1c2 Qz64.
Import Qz13c5 Qz13c7 Qz13be.
Import Qz13cd Qz13cc Qz13ce Qz13cb Qz44e Qz2cd Qz13a3 Qzed0 Qz2cb Qz13cf Qz13d1.
Import Qz13d2 Qz13d3 Qz13d6 Qz62f Qz60f Qz13c1 Qzf43 Qz1d Qz19d Qz437 Qzf Qz22 Qz2c4 Qz5f Qz1c6.
Import Qz13ea Qz13eb.
Import Qz13ec Qz1402 Qz13fa Qz484 Qz481 Qz1401 Qzf2b.
Import Qz1403 Qz1bd6 Qz13ff Qzf30.
Import Qz1be3 Qz1919.
Import Qz1be6 Qz1be9 Qz126 Qz18fe Qz45e Qz2d4.
Import Qz461.
Import Qz1be5 Qz1bea Qz1bd9 Qz1bed Qz1b14.
Local Opaque guest_table guestAst evaluate dispatcher.
Open Scope N_scope.

(* The CALLDATALOAD body keeps a classified scratch cell. *)
Lemma calldata_cell_body input ctxt s0 k ev rec a v:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
frame_record ev ->w2n rec+104<=w2n ev ->kept_class ev rec a ->scratchStart<=w2n a ->
preserves_phrase Qz1d.entry_call start(fun x=>cellP x ev rec a v)(function_body guestFn_op_calldataload).
Proof.
intros D start Fr Gap Cls Sa;set(P:=fun x=>cellP x ev rec a v).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
assert(Same:forall x y,memory_globals y=memory_globals x ->P x ->P y)by(intros x y E;exact(cellP_data x y ev rec a v E)).
assert(Ord:forall p,checked_effects(effect_function stack_effect 2)p=true ->preserves_phrase Qz1d.entry_call start P p).
{ intros p Ch x r y At L E Fl;exact(phrase_cell p x y ev rec 2 r a v Ch(path_mapped _ _ _ _ M At)Fr Gap Cls L E Fl). }
assert(Scr:forall x y,globals y=globals x ->(forall b,scratchStart<=w2n b ->memory y b=memory x b) ->P x ->P y).
{ intros x y G K(W & Ba & Old).
split;[exact(proj1(scratch_frame_bank x x y ev rec Fr Gap G K(conj W(fun _ _=>eq_refl))))|split].
- intros base cap Bb Cb;rewrite(scratch_frame_slots x y ev Fr K 8 ltac:(lia))in Bb;rewrite(scratch_frame_slots x y ev Fr K 232 ltac:(lia))in Cb;exact(Ba base cap Bb Cb).
- rewrite K by exact Sa;exact Old. }
apply preserves_bound_call;[exact Same| |].
- apply(packet_stack_writer _ start ev rec a v M Fr Gap Cls _(strlit "stack_pop")[] eq_refl);split;reflexivity.
- apply preserves_seq.
+ apply Ord;vm_compute;reflexivity.
+ refine(calldata_after_rule input ctxt s0 k P D Same Scr _).
intros u z r Mu Seen Push Good;exact(phrase_cell calldata_push_end u z ev rec 2 r a v ltac:(vm_compute;reflexivity)Mu Fr Gap Cls Seen Push ltac:(destruct r;exact Good ||contradiction)).
Qed.

Import Qzed0 Qz2da Qz1209 Qz13ce Qz461.
(* A nullary-routed opcode whose body keeps a classified cell keeps it across the dispatch (normal or caught). *)
Theorem nullary_cell input ctxt s0 k(s t:state 64 HostMemory.HostMemory) ev rec(op:word 64) f body a:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
(exists cost,dispatch_route op dispatcher=Some(cost,Some(nullary_leaf f))) ->
FLOOKUP guest_table f=Some([],(body,One)) ->
preserves_phrase Qz1d.entry_call start(fun x=>cellP x ev rec a(memory s a))body ->
reached Qz1d.entry_call start frame_dispatch_call s ->eval s frame_opcode_fetch=Some(ValWord op) ->
mapped s ->frame_record ev ->w2n rec+104<=w2n ev ->handler_outside ev rec a ->cellP s ev rec a(memory s a) ->
evaluate(frame_dispatch_call,s)=(None,t) ->memory t a=memory s a.
Proof.
intros D start(cost & R)Fn Keep Root Fetch M Fr Gap Hand Live Call.
set(en:=dispatch_entry s op).
pose proof(reached_dispatch_entry _ start s t _(proj1 M)Root Fetch Call)as Dispatch.
assert(Action:forall z r,evaluate(dispatcher,en)=(r,z) ->finish_or_error r ->cellP z ev rec a(memory s a)).
{ intros z r Run Good.
pose proof(reached_dispatch_route _ _ _ _ _ start en R eq_refl Dispatch)as Leaf.
pose proof(nullary_lookup _ _ Fn)as Lookup.
destruct(dispatch_route_sound _ _ _ R en eq_refl)as(_ & Eq & _);pose proof Run as LeafRun;rewrite Eq in LeafRun.
assert(Enter:Qz7e.entry_call en f [] body FEMPTY One).
{ exists [];split;[reflexivity|split;[rewrite(proj1(M:mapped en));exact Lookup|exact(nullary_leaf_clock en z _ r LeafRun Good)]]. }
assert(Inside:reached Qz1d.entry_call start body(set_locals FEMPTY(dec_clock en))).
{ eapply reached_child;[exact(reached_child _ _ _ _ _ _ Leaf(seq_left_run _ _ _))|exact(called_run _ _ _ _ _ _ _ Enter)]. }
apply(nullary_catalog_dispatch en z _ _ _(fun x=>cellP x ev rec a(memory s a))r(ex_intro _ cost R)Lookup eq_refl M
(fun x y=>cellP_data x y ev rec a(memory s a)));[|exact Run|exact Good].
intros y o Body Flow;apply(Keep _ o y Inside Live Body);destruct o;exact Flow ||contradiction. }
destruct(source_work_total statement_steps frame_dispatch_call s)as(kk & W).
destruct(frame_call_execution s t op kk(proj1 M)Fetch Call W)as(z & j & J & [(rv & Run & -> & _)|(exn & h & Run & Handler & H & _)]).
- exact(proj2(proj2(Action z _ Run Logic.I))).
- destruct(Action z _ Run eq_refl)as(Lz & _ & Az);pose proof(mapped_preserved _ en _ _ Run M)as Mz.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in * end.
destruct(caught_handler_body caught t exn(proj1 Mz)eq_refl Handler)as(err & ls & u & v & _ & Arg & Body & End).
set(entry:=set_locals ls(dec_clock caught))in *.
pose proof Lz as((Ev & Cur & Empty & _) & _ & _).
destruct(exception_frame_keys entry u ev rec err v [] eq_refl Mz Empty Ev Cur Fr Gap Arg Body)as(_ & Keep2).
rewrite(f_equal(@memory 64 _)End:memory t=memory u),(Keep2 a Hand);exact Az.
Qed.

Import Qz1bec Qz1911 Qz1b90 Qzf0b Qz1b19 Qz13a3 Qz13d6.
(* C across a CALLDATALOAD dispatch on the active frame. *)
Theorem calldata_reserved input ctxt s0 k(a out:state 64 HostMemory.HostMemory) root stack ev rec tail l bs tx msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1d.entry_call start frame_dispatch_call a ->eval a frame_opcode_fetch=Some(ValWord(n2w 53)) ->
mapped a ->nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l a ->evaluate(frame_dispatch_call,a)=(None,out) ->
reserved_chain a bs tx msg fence first((ev,rec)::tail) ->reserved_chain out bs tx msg fence first((ev,rec)::tail).
Proof.
intros D start Site Fetch M N Live Call.
destruct(nested_frame_geometry _ _ _ N)as((Fe & Gap & _) & _).
pose proof Live as(Sx & _ & _ & _).
pose proof(executing_stack_floor a ev rec Sx)as Low.
destruct calldata_nullary_route as(R & Fn).
apply(active_cells_reserved a out root stack ev rec tail l bs tx msg fence first N Live).
- intros owns Rt.
set(op:=(n2w 53):word 8).
assert(Fop:eval a frame_opcode_fetch=Some(ValWord(w2w op)))by exact Fetch.
assert(Pr:priced_stack_at a op)by(left;right;right;right;left;reflexivity).
exact(proj1(placed_runtime a out ev rec op bs tx msg fence first owns Pr Fop M Fe Low Gap(proj1 Sx)Call Rt)).
- exact(proj2(calldata_frame_bank input ctxt s0 k a out ev rec D Site Fetch M Fe Gap Sx Call)).
- intros x Sa Cls Out Hand Ba.
exact(nullary_cell input ctxt s0 k a out ev rec _ _ _ x D R Fn(calldata_cell_body input ctxt s0 k ev rec x(memory a x)D Fe Gap Cls Sa)
Site Fetch M Fe Gap Hand(conj Sx(conj Ba eq_refl))Call).
Qed.

Import Qz1afd Qz1b03 Qz1b00 Qz1b06.
(* Owned packet cells of the active frame: below the heap pointer, scratch cells between rec+104 and ev, or the two handles. *)
Lemma active_cell_shape_hp {F}(s:state 64 F) ev rec hp a:
pair_packet s ev rec ->frame_record ev ->heap_ptr_at s hp ->owned_packet_cell s ev a ->
w2n a+8<=w2n hp \/(w2n rec+104<=w2n a /\w2n a<w2n ev /\scratchStart<=w2n a) \/a=(ev+n2w 88)%w \/a=(ev+n2w 136)%w.
Proof.
intros(tab & keys & nodes & ord & c & size & stride & P136 & R & Order & Own & Rb & Lh) Fr Hp A.
pose proof Fr as(_ & Roof & _);change scratchEnd with 2965299200 in Roof.
pose proof Order as(O1 & O2 & O3 & O4 & O5).
destruct A as[(t' & T' & D)|(l' & L' & i & I & ->)].
- rewrite P136 in T';injection T' as <-.
destruct D as[->|[->|B]];[right;right;left;reflexivity|right;right;right;reflexivity|].
destruct(deletion_log_band s ev hp tab keys nodes ord c size stride Hp R Order a B)as[H|H];[left;exact H|].
destruct(deletion_cell_floor s ev hp tab keys nodes ord c size stride Hp R Order a B)as[H2|H2];[left;exact H2|right;left;lia].
- destruct Own as(l & data & count & cp & L88 & _ & Sl & Lp & _).
rewrite L88 in L';injection L' as <-;pose proof(Lh l L88)as Tl.
assert(Li:w2n(l+n2w i)%w=w2n l+i)by(apply frame_slot_offset;destruct I as[<-|[<-|[<-|[]]]];change(dimword 64)with 18446744073709551616;lia).
right;left;rewrite Li;destruct I as[<-|[<-|[<-|[]]]];lia.
Qed.

(* Bank placement and log handle across the CALLDATALOAD body. *)
Lemma calldata_body_place input ctxt s0 k ev rec l:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
frame_record ev ->w2n rec+104<=w2n ev ->
preserves_phrase Qz1d.entry_call start(fun x=>placeP x ev rec l)(function_body guestFn_op_calldataload).
Proof.
intros D start Fr Gap;set(P:=fun x=>placeP x ev rec l).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
assert(Same:forall x y,memory_globals y=memory_globals x ->P x ->P y)by(intros x y E;exact(placeP_data x y ev rec l E)).
assert(Ord:forall p,checked_effects(effect_function stack_effect 2)p=true ->preserves_phrase Qz1d.entry_call start P p).
{ intros p Ch x r y At(W & Pl & L88)E Fl;pose proof(path_mapped _ _ _ _ M At)as Mx.
split;[exact(executing_stack_phrase p x y ev rec 2 r Ch Mx Fr(proj1 W)(proj1(proj2 W))(proj2(proj2 W))E Fl)|].
exact(stack_phrase_placement p x y ev rec l 2 r Ch Mx Fr Gap W Pl L88 E Fl). }
assert(Scr:forall x y,globals y=globals x ->(forall b,scratchStart<=w2n b ->memory y b=memory x b) ->P x ->P y).
{ intros x y G K(W & Pl & L88).
assert(Sl:forall i,i<=232 ->gas_cell y ev i=gas_cell x ev i)by exact(scratch_frame_slots x y ev Fr K).
split;[exact(proj1(scratch_frame_bank x x y ev rec Fr Gap G K(conj W(fun _ _=>eq_refl))))|split].
- intros base cap Bb Cb;rewrite Sl in Bb,Cb by lia;exact(Pl base cap Bb Cb).
- rewrite Sl by lia;exact L88. }
apply preserves_bound_call;[exact Same| |].
- apply(placement_stack_writer _ start ev rec l M Fr Gap _(strlit "stack_pop")[] eq_refl);split;reflexivity.
- apply preserves_seq.
+ apply Ord;vm_compute;reflexivity.
+ refine(calldata_after_rule input ctxt s0 k P D Same Scr _).
intros u z r Mu(W & Pl & L88)Push Good.
assert(Ch:checked_effects(effect_function stack_effect 2)calldata_push_end=true)by(vm_compute;reflexivity).
assert(Fl:launch_flow r)by(destruct r;exact Good ||contradiction).
split;[exact(executing_stack_phrase calldata_push_end u z ev rec 2 r Ch Mu Fr(proj1 W)(proj1(proj2 W))(proj2(proj2 W))Push Fl)|].
exact(stack_phrase_placement calldata_push_end u z ev rec l 2 r Ch Mu Fr Gap W Pl L88 Push Fl).
Qed.

(* placeP across a nullary-routed dispatch (normal or caught). *)
Theorem nullary_place input ctxt s0 k(s t:state 64 HostMemory.HostMemory) ev rec l(op:word 64) f body:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
(exists cost,dispatch_route op dispatcher=Some(cost,Some(nullary_leaf f))) ->
FLOOKUP guest_table f=Some([],(body,One)) ->
preserves_phrase Qz1d.entry_call start(fun x=>placeP x ev rec l)body ->
reached Qz1d.entry_call start frame_dispatch_call s ->eval s frame_opcode_fetch=Some(ValWord op) ->
mapped s ->frame_record ev ->w2n rec+104<=w2n ev ->placeP s ev rec l ->
evaluate(frame_dispatch_call,s)=(None,t) ->placeP t ev rec l.
Proof.
intros D start(cost & R)Fn Keep Root Fetch M Fr Gap Live Call.
set(en:=dispatch_entry s op).
pose proof(reached_dispatch_entry _ start s t _(proj1 M)Root Fetch Call)as Dispatch.
assert(Action:forall z r,evaluate(dispatcher,en)=(r,z) ->finish_or_error r ->placeP z ev rec l).
{ intros z r Run Good.
pose proof(reached_dispatch_route _ _ _ _ _ start en R eq_refl Dispatch)as Leaf.
pose proof(nullary_lookup _ _ Fn)as Lookup.
destruct(dispatch_route_sound _ _ _ R en eq_refl)as(_ & Eq & _);pose proof Run as LeafRun;rewrite Eq in LeafRun.
assert(Enter:Qz7e.entry_call en f [] body FEMPTY One).
{ exists [];split;[reflexivity|split;[rewrite(proj1(M:mapped en));exact Lookup|exact(nullary_leaf_clock en z _ r LeafRun Good)]]. }
assert(Inside:reached Qz1d.entry_call start body(set_locals FEMPTY(dec_clock en))).
{ eapply reached_child;[exact(reached_child _ _ _ _ _ _ Leaf(seq_left_run _ _ _))|exact(called_run _ _ _ _ _ _ _ Enter)]. }
apply(nullary_catalog_dispatch en z _ _ _(fun x=>placeP x ev rec l)r(ex_intro _ cost R)Lookup eq_refl M
(fun x y=>placeP_data x y ev rec l));[|exact Run|exact Good].
intros y o Body Flow;apply(Keep _ o y Inside Live Body);destruct o;exact Flow ||contradiction. }
destruct(source_work_total statement_steps frame_dispatch_call s)as(kk & W).
destruct(frame_call_execution s t op kk(proj1 M)Fetch Call W)as(z & j & J & [(rv & Run & -> & _)|(exn & h & Run & Handler & H & _)]).
- exact(Action z _ Run Logic.I).
- destruct(Action z _ Run eq_refl)as(Lz & Pz & Lxz);pose proof(mapped_preserved _ en _ _ Run M)as Mz.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in * end.
destruct(caught_handler_body caught t exn(proj1 Mz)eq_refl Handler)as(err & ls & u & v & _ & Arg & Body & End).
set(entry:=set_locals ls(dec_clock caught))in *.
pose proof Lz as((Ev & Cur & Empty & _) & _ & _).
destruct(exception_frame_keys entry u ev rec err v [] eq_refl Mz Empty Ev Cur Fr Gap Arg Body)as(_ & Keep2).
pose proof(proj1(proj2 Fr))as Top;change(w2n ev+280<=2965299200)in Top.
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
assert(R32:w2n(rec+n2w 32)%w=w2n rec+32)by(apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
assert(Mem:memory t=memory u)by exact(f_equal(@memory 64 _)End).
assert(Fk:forall q,List.In q [8;88;232] ->memory u(ev+n2w q)%w=memory entry(ev+n2w q)%w).
{ intros q K;apply Keep2;split.
- intros i I E;apply(f_equal(@w2n 64))in E;destruct K as[<-|[<-|[<-|[]]]];destruct I as[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]];rewrite !Off in E by lia;lia.
- intro E;apply(f_equal(@w2n 64))in E;rewrite Off,R32 in E by(destruct K as[<-|[<-|[<-|[]]]];lia);destruct K as[<-|[<-|[<-|[]]]];lia. }
split;[exact(executing_stack_data u t ev rec(f_equal(@memory_globals _)End)(executing_stack_exception entry u ev rec err v Mz Fr Gap Lz Arg Body))|].
split.
+ intros b1 c1 Bb Cc;unfold gas_cell in Bb,Cc;rewrite Mem,Fk in Bb,Cc by(cbn;auto);exact(Pz b1 c1 Bb Cc).
+ unfold gas_cell;rewrite Mem,Fk by(cbn;auto);exact Lxz.
Qed.

Import Qz1b10 Qz1b17 Qz1b08 Qz1b09 Qz1b0f.
(* The packet invariant across a CALLDATALOAD dispatch on the active frame. *)
Theorem calldata_xinv input ctxt s0 k(a out:state 64 HostMemory.HostMemory) root stack ev rec tail l:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1d.entry_call start frame_dispatch_call a ->eval a frame_opcode_fetch=Some(ValWord(n2w 53)) ->
mapped a ->nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l a ->evaluate(frame_dispatch_call,a)=(None,out) ->
xinv ev rec tail l out.
Proof.
intros D start Site Fetch M N Live Call.
destruct(nested_frame_geometry _ _ _ N)as((Fe & Gap & _) & _).
pose proof Live as(Sx & Ps & Pl & L88).
pose proof(executing_stack_floor a ev rec Sx)as Low.
destruct calldata_nullary_route as(R & Fn).
destruct(nullary_place input ctxt s0 k a out ev rec l _ _ _ D R Fn(calldata_body_place input ctxt s0 k ev rec l D Fe Gap)Site Fetch M Fe Gap
(conj Sx(conj Pl L88))Call)as(Wo & Plo & L88o).
split;[exact Wo|split;[|exact(conj Plo L88o)]].
pose proof Ps as(Act & Tl & _).
pose proof Act as(tab0 & k0 & n0 & o0 & c0 & z0 & st0 & _ & R0 & _).
destruct(ready_heap a tab0 k0 n0 o0 c0 z0 st0 R0)as(hp & Hp & Hi).
set(op:=(n2w 53):word 8).
assert(Fop:eval a frame_opcode_fetch=Some(ValWord(w2w op)))by exact Fetch.
assert(Pr:priced_stack_at a op)by(left;right;right;right;left;reflexivity).
destruct(priced_dispatch_footprint a out ev rec hp op Pr Fop M Fe Low Gap(proj1 Sx)Hp Hi Call)as(_ & Keys & Wlow).
pose proof(proj2(calldata_frame_bank input ctxt s0 k a out ev rec D Site Fetch M Fe Gap Sx Call))as Obs.
pose proof Sx as((Ev & Cur & Empty & St) & Bank & Rx).
pose proof St as(base & sp & cap & fp & top & B & S & C & Size & Limit & Lw & Fit & Hpt & Lo & Floor & Ordered & Top).
pose proof Fe as(Pf & Roof & _);change scratchEnd with 2965299200 in Roof;change(scratchStart<=w2n ev)in Pf.
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
assert(R32:w2n(rec+n2w 32)%w=w2n rec+32)by(apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
assert(Ba:forall x,(w2n x+8<=w2n base \/w2n base+32*w2n cap<=w2n x) ->bank_apart a ev x).
{ intros x X b c Bb Cc;rewrite B in Bb;injection Bb as <-;rewrite C in Cc;injection Cc as <-;exact X. }
assert(Kc:forall x,((w2n rec+104<=w2n x /\w2n x<w2n ev /\scratchStart<=w2n x) \/x=(ev+n2w 88)%w \/x=(ev+n2w 136)%w) ->
bank_apart a ev x ->memory out x=memory a x).
{ intros x X Bx.
assert(Ne:forall i,List.In i[0;8;16;64;72;104;120;128;160;184;192;232] ->x<>(ev+n2w i)%w).
{ intros i I E;subst x;destruct X as[X|[X|X]];
[rewrite Off in X by(cbn in I;intuition lia);lia| |];
apply(f_equal(@w2n 64))in X;rewrite !Off in X by(cbn in I;intuition lia);cbn in I;intuition lia. }
assert(Nr:x<>(rec+n2w 32)%w).
{ intro E;subst x;destruct X as[X|[X|X]];[rewrite R32 in X;lia|apply(f_equal(@w2n 64))in X;rewrite R32,Off in X by lia;lia|apply(f_equal(@w2n 64))in X;rewrite R32,Off in X by lia;lia]. }
assert(Sa:scratchStart<=w2n x)by(destruct X as[X|[X|X]];[lia|subst x;rewrite Off by lia;lia|subst x;rewrite Off by lia;lia]).
assert(Cls:kept_class ev rec x).
{ split;[right;destruct X as[X|[X|X]];[lia|subst x;rewrite Off by lia;lia|subst x;rewrite Off by lia;lia]|].
intros i I;apply Ne;cbn in I|-*;intuition. }
assert(Hd:handler_outside ev rec x)by(split;[intros i I;apply Ne;cbn in I;repeat destruct I as[<-|I];cbn;tauto|exact Nr]).
exact(nullary_cell input ctxt s0 k a out ev rec _ _ _ x D R Fn(calldata_cell_body input ctxt s0 k ev rec x(memory a x)D Fe Gap Cls Sa)
Site Fetch M Fe Gap Hd(conj Sx(conj Bx eq_refl))Call). }
apply(packet_state_precise a out root stack ev rec tail hp N Ps Hp).
- exact(proj1(evaluate_invariants _ _ _ _ Call)).
- intros low(h & H & Bd);exists h;rewrite(Keys(strlit "heap_ptr")ltac:(vm_compute;tauto));exact(conj H Bd).
- intros x A.
destruct(active_cell_shape_hp a ev rec hp x(full_pair a ev rec Act)Fe Hp A)as[X|X];[exact(Wlow x X)|].
pose proof(bank_misses_packet a ev rec base(w2n cap)hp(full_pair a ev rec Act)Fe Hp Lw Fit
ltac:(destruct(Pl base cap B C)as[P|P];[left;intros l' L';rewrite L88 in L';injection L' as <-;exact P|right;exact P])x A)as Bm.
exact(Kc x X(Ba x Bm)).
- intros x A;apply Obs;split;[right;exact A|intro E;subst x;rewrite R32 in A;lia].
- intros p q b len In Rs x Cw.
destruct(reserved_allocated a p q b len x(full_pair a p q(Tl p q In))Rs Cw)as(h & H & Lo2 & _).
unfold heap_ptr_at in Hp;rewrite Hp in H;injection H as <-;exact(Wlow x Lo2).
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
Import Qz3 Qz5 Qz1 Qz2bf Qz2a5 Qz2b8 Qz90 Qz9df Qzd89 Qz39b Qze5 Qz46 Qzdb Qzd8a Qzd8d Qz251 Qz2a3 Qz1bf Qz1c5 Qz7e Qz50.
Open Scope N_scope.
Import Parameters.
Import Qzdef Qzd6b Qzd77 Qzde9 Qz17 Qz2f5 ProtectedGlobal Qz2b7 Qz162 Qz4b Qz1a3.
Import Qze5f Qz2d9.
Import Qz7f Qz1a8 Qz4fa Qzed3 Qz4f4 Qz4eb Qzdb Qz46.
Import Qzed4 Qzed6 Qzdff Qz1a2 Qz461 Qz31f Qzdf8 Qzdfe Qz45b Qz2ff Qz106 Qze2 Qz19d.
Import Qzed7 Qzed8 Qz2df Qz2b2 Qz1bf Qzed2 Qz10 Qzc Qz45f Qz51.
Import Qzede Qzedf Qzedb Qzedd.
Local Opaque guest_table guestAst evaluate dispatcher.
Import Qzf00 Qz50e.
Import Qz13e8 Qzeda Qz4f8 Qzef9 Qz2b8 Qzedb ProtectedGlobal Qz2b2.
Import Qz13e9 Qz1bda Qz1bdb Qz2d4 Qz2cd Qz4fa Qz484.
Import Qz7f Qz1a6 Qze5 Qz64 Qz126 Qz707 Qz124 Qz1c5 Qz1c2 Qz251 Qza8.
Import Qz1bde Qz63 Qz4e9 Qzf07 Qz125.
Import Qz3c.
Import Qz82e.

Import Qz1bf1 Qz113c Qz5f Qz410 Qzd91 Qz843 Qz1bdc Qz11f Qz46 Qz1a8.

Import Qz1bf4 Qz1bd4 Qzf32 Qz1bf5 Qz1bd6 Qz1be5 Qz1403 Qz13ce Qz13d2 Qz466.
Definition mload_charge:=match mload_after_pop with Seq p _=>p|_=>Skip end.
Lemma mload_banked_tail {F}(origin x t:state 64 F) ev rec r:
mapped x ->frame_record ev ->w2n rec+104<=w2n ev ->bank_words origin x ev rec ->
placed_frame_buffer x ev ->guest_arenas x ->
evaluate(mload_after_pop,x)=(r,t) ->launch_flow r ->bank_words origin t ev rec.
Proof.
intros M Fr Gap Bank Buf Arena E Flow.
change(evaluate(Seq mload_charge mload_after_charge,x)=(r,t))in E.
rewrite(evaluate_eqn(Seq _ _))in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
assert(Charge:forall o z,evaluate(mload_charge,x)=(o,z) ->launch_flow o ->bank_words origin z ev rec).
{ intros o z;apply(discard_flow (fun y=>bank_words origin y ev rec)(fun a b=>bank_words_data origin a b ev rec)).
intros b ls sh result u Enter Body Good;exact(memory_charge_invocation origin x u ev rec _ b ls sh result M Fr Gap Bank Buf Arena Enter Body Good). }
destruct(evaluate(mload_charge,x))as[[res|]z]eqn:C in E.
- injection E as <- <-;exact(Charge _ z C Flow).
- pose proof(Charge _ z C I)as Bz;pose proof(mapped_preserved _ x z _ C M)as Mz.
refine(bank_regions mload_after_charge z origin ev rec (fun _=>false) 8 Mz Fr Gap ltac:(intros q H;discriminate H)
mload_after_charge _ z r t (reached_root _ _) Bz E Flow).
apply checked_leaf_node;vm_compute;reflexivity.
Qed.
Theorem mload_banked {F}(origin s t:state 64 F) ev rec r:
mapped s ->frame_record ev ->w2n rec+104<=w2n ev ->bank_words origin s ev rec ->
placed_frame_buffer s ev ->guest_arenas s ->evaluate(function_body guestFn_op_mload,s)=(r,t) ->
launch_flow r ->bank_words origin t ev rec.
Proof.
intros M Fr Gap Bank Buf Arena.
change(evaluate(DecCall(strlit "start")quad_shape(strlit "stack_pop")[]mload_after_pop,s)=(r,t) ->launch_flow r ->bank_words origin t ev rec).
apply(binding_flow (fun y=>bank_words origin y ev rec)(fun a b=>bank_words_data origin a b ev rec)).
intros b ls rt Enter;pose proof Enter as(vs & Args & Look & Tick).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ (proj1 M) stack_lookup Look)as ->.
set(node:=DecCall(strlit "start")quad_shape(strlit "stack_pop")[]mload_after_pop).
split.
- intros v u z o Pop End Flow.
assert(Bu:bank_words origin u ev rec).
{ exact(banked_stack_invocation node s origin ev rec node (strlit "stack_pop") [] M Fr Gap eq_refl
(conj eq_refl eq_refl) s _ ls rt _ u (reached_root _ _) Bank Enter Pop I). }
lazymatch type of End with evaluate(_,?st)=_=>set(x:=st)in End end.
set(en:=set_locals ls(dec_clock s))in Pop.
pose proof(proj1(proj1(proj1 Bank)))as V.
destruct(active_frame_read en ev 16 M Fr V ltac:(lia) eq_refl)as(sp & Read).
destruct(stack_pop_frame en u ev sp v V Read Pop)as(G & _ & Cells).
assert(Gx:globals x=globals s)by exact G.
assert(Bx:placed_frame_buffer x ev).
{ unfold placed_frame_buffer,load_table in *;cbn zeta in *;rewrite Gx.
change(memory x)with(memory u);rewrite !Cells by(intro Eq;apply offset_equal in Eq;try reflexivity;discriminate);exact Buf. }
exact(mload_banked_tail origin x z ev rec o (mapped_preserved _ en u _ Pop M) Fr Gap
(bank_words_data origin u x ev rec eq_refl Bu) Bx (globals_give_arenas s x (eq_sym Gx) Arena) End Flow).
- intros ex u Pop;exact(banked_stack_invocation node s origin ev rec node (strlit "stack_pop") [] M Fr Gap eq_refl
(conj eq_refl eq_refl) s _ ls rt _ u (reached_root _ _) Bank Enter Pop eq_refl).
Qed.
End Qz1bf7.

Module Qz1bf8.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import asm.
Import panLang.
Import panSem panProps.
Import Qz1 Qz2 Qzb Qz17 Qz1f Qz23 Qz20 Qz31 Qz32.
Open Scope N_scope.

Import Parameters SourceSemantics.
Import Qz12 Qz27 Qz3c.
Import Qz3d Qz34.

Import string.
Import mlstring.
Import Qz5 Qz3 Qz0.
Import Ast.

Import Qz13 Qz7 Qz8 Qza Qz9 Qz2a Qzb.
Import Qz3e Qz3f Qz18.
Import Qz40 Qz1b Qz3c.
Import Qzc7 Qz49.
Import Qzc8.
Import backend_common.
Import Qzf9a Qzd7 Qz63 Qz159.
Import Qzf9b Qz3fb.
Import Qzf9c Qz2d6.
Local Opaque guest_table evaluate.
Import Qzfa8 Qzfaf Qzfa7 Qz51 Qzdb Qzd8a Qze5 Qz152 Qz2e4 Qz4c Qzda.
Import Qzfb0 Qzfb1 Qz11f Qze2 Qz11e.
Local Opaque endpoint_pricing.
Import Qzfb2 Qzfaa Qz464.
Import Qzfbc Qzfba Qzfbb Qzfb8 Qzfb9 Qz1a6 Qz7f Qzfa8 Qza8 Qz941 Qz152 Qz2e4 Qzda Qzf95 Qz46.
Local Opaque guest_table evaluate.
Import Qz1bef Qz1bdb Qz2cd Qz2d4.
Import Qz1409 Qz113c Qz1197.
Import Qzf96 Qzf97 Qz410 Qz5f.
Import Qz1406 Qz1407 Qz1bba Qz1bf Qz50.
(* memory_charge_debit with heap words kept: the expansion writes only scratch. *)
Theorem charge_low_debit {F}(s t:state 64 F) rv ev(mem len cap fp sp base:word 64) a b c d h i j k:
mapped s ->frame_record ev ->active_child s ev ->
FLOOKUP(locals s)(strlit "base")=Some(ValWord base) ->
FLOOKUP(locals s)(strlit "start")=Some(call_value a b c d) ->FLOOKUP(locals s)(strlit "size")=Some(call_value h i j k) ->
gas_cell s ev 24=Word mem ->gas_cell s ev 32=Word len ->gas_cell s ev 40=Word cap ->
FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord fp) ->FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp) ->
w2n mem+w2n cap<=w2n fp ->w2n fp<=w2n sp ->w2n len<=w2n cap ->w2n sp<=w2n ev ->
scratchStart<=w2n mem ->guest_arenas s ->
evaluate(function_body guestFn_charge_with_memory,s)=(Some(panSem.Return rv),t) ->
spendable t ev+w2n base<=spendable s ev /\
(guest_arenas s ->placed_frame_buffer s ev ->placed_frame_buffer t ev) /\
(guest_arenas s ->guest_arenas t) /\
(forall key,List.In key expansion_global_keys ->FLOOKUP(globals t)key=FLOOKUP(globals s)key) /\
(forall addr,w2n sp<=w2n addr ->addr<>(ev+n2w 32)%w ->addr<>(ev+n2w 40)%w ->
addr<>(ev+n2w 64)%w ->addr<>(ev+n2w 184)%w ->memory t addr=memory s addr) /\
(forall addr,w2n addr+8<=scratchStart ->memory t addr=memory s addr).
Proof.
intros M Fr Ev Bs Sa Sz Mem Len Cap Fp Sp Fit Order Count Before Floor Arena0 Run.
destruct(frame_record_room ev Fr)as(Hi & _);change scratchEnd with 2965299200 in Hi.
unfold function_body in Run;cbn[guestFn_charge_with_memory body]in Run.
destruct(bound_coverage_quote s t _ rv a b c d h i j k M Sa Sz Run)as(f & dl & mid & last & Mm & MG & Lmid & Tail & Mtl & Gtl & Bd & Ald & Cov).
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
assert(Amt:has_word gen(strlit "amount")tot)by(unfold gen,has_word;cbn;reflexivity).
pose proof(charge_spendable gen z2 ev tot v2 (mapped_preserved _ aen z _ Add Mm) Fr EvG Amt Cr2)as Debit.
assert(Min:w2n base<=w2n tot).
{ destruct(decide(ValWord tot=ValWord gas_ceiling_word))as[Eq|NE].
- injection Eq as ->;pose proof(w2n_lt base);change(dimword 64)with 18446744073709551616 in *;change(w2n gas_ceiling_word)with 18446744073709551615;lia.
- destruct(nonsaturated_add_extent aen z base f (ValWord tot) Ha Hb Add NE)as(sum & Eq & Ext);injection Eq as <-;lia. }
destruct(charge_gas_frame gen z2 ev v2 EvG Cr2)as(Gz2 & Mz2).
(* extend_memory(x.1) *)
destruct(call_then_return _ _ _ _ _ _ Tail3)as(vs3 & pc3 & ls3 & sh3 & v3 & z3 & Ar3 & Lr3 & Cr3 & Tail4).
cbn[extra.OPT_MMAP eval set_locals locals]in Ar3;unfold w in Ar3;cbn[set_var set_locals locals]in Ar3;rewrite FLOOKUP_UPDATE in Ar3;cbn in Ar3.
rewrite Lmid,FLOOKUP_UPDATE in Ar3;cbn in Ar3;injection Ar3 as <-.
assert(FnE:FLOOKUP guest_table(strlit "extend_memory")=Some([(strlit "expand_by",One)],(function_body guestFn_extend_memory,One)))by(vm_compute;reflexivity).
assert(Cz2:code z2=guest_table)by(rewrite(evaluate_code_invariant _ _ _ _ Cr2);exact Cw).
unfold lookup_code in Lr3;cbn[code set_locals]in Lr3;rewrite Cz2,FnE in Lr3;destruct(_ && _)%bool in Lr3;[injection Lr3 as <- <- <-|discriminate Lr3].
lazymatch type of Cr3 with evaluate(_,?en)=_=>set(een:=en)in Cr3 end.
change(evaluate(expand_body,een)=(Some(panSem.Return v3),z3))in Cr3.
assert(Ne:forall o,o=24 \/o=32 \/o=40 ->memory een(ev+n2w o)%w=memory s(ev+n2w o)%w).
{ intros o Ko;change(memory z2(ev+n2w o)%w=memory s(ev+n2w o)%w);rewrite Mz2;[rewrite <-Mgen;reflexivity| |];
intro Eq;apply(f_equal(@w2n 64))in Eq;rewrite !frame_slot_offset in Eq by(change(dimword 64)with 18446744073709551616;lia);lia. }
assert(Ge:globals een=globals s)by(change(globals z2=globals s);rewrite Gz2;exact Ggen).
assert(Me:mapped een)by exact(mapped_preserved _ gen z2 _ Cr2 (mapped_preserved _ aen z _ Add Mm)).
assert(X:has_word een(strlit "expand_by")dl)by(unfold een,has_word;cbn;reflexivity).
assert(E:active_child een ev)by(unfold active_child;now rewrite Ge).
assert(Expand:forall addr,w2n sp<=w2n addr ->addr<>(ev+n2w 32)%w ->addr<>(ev+n2w 40)%w ->memory z3 addr=memory een addr).
{ apply(ordered_expansion_high een z3 ev mem len cap dl fp sp (Some(panSem.Return v3)) (proj1 Me) E X);
try exact Cr3;try assumption;try (rewrite Ge;assumption);
try (unfold gas_cell;rewrite Ne by auto;assumption);lia. }
assert(Keep:forall o,o=64 \/ o=192 ->memory z3(ev+n2w o)%w=memory een(ev+n2w o)%w).
{ intros o Of;apply Expand.
- rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia.
- intro Eq;apply(f_equal (@w2n 64))in Eq;rewrite !frame_slot_offset in Eq by(change(dimword 64)with 18446744073709551616;lia);lia.
- intro Eq;apply(f_equal (@w2n 64))in Eq;rewrite !frame_slot_offset in Eq by(change(dimword 64)with 18446744073709551616;lia);lia. }

assert(Low:forall addr,w2n addr+8<=scratchStart ->memory z3 addr=memory een addr).
{ pose proof Fr as(Pf & Roof & _);change(scratchStart<=w2n ev)in Pf;change scratchEnd with 2965299200 in Roof.
destruct(classic(dl=n2w 0))as[Z|NZ].
- subst dl;intros addr _;pose proof(zero_expansion_frame een z3 _ X Cr3)as Zf.
change(memory(state_frame z3)addr=memory(state_frame een)addr);rewrite Zf;reflexivity.
- assert(Bm:gas_cell een ev 24=Word(n2w(w2n mem)))by(rewrite n2w_w2n;unfold gas_cell;rewrite Ne by auto;exact Mem).
assert(Ln:gas_cell een ev 32=Word(n2w(w2n len)))by(rewrite n2w_w2n;unfold gas_cell;rewrite Ne by auto;exact Len).
assert(Cp:gas_cell een ev 40=Word(n2w(w2n cap)))by(rewrite n2w_w2n;unfold gas_cell;rewrite Ne by auto;exact Cap).
assert(Sz':has_word een(strlit "expand_by")(n2w(w2n dl)))by(now rewrite n2w_w2n).
assert(NZ':n2w(w2n dl)<>(n2w 0:word 64))by(now rewrite n2w_w2n).
assert(Ae:guest_arenas een)by exact(globals_give_arenas s een(eq_sym Ge)Arena0).
assert(Fe:FLOOKUP(globals een)(strlit "frame_mem_ptr")=Some(ValWord fp))by(rewrite Ge;exact Fp).
assert(Se:FLOOKUP(globals een)(strlit "scratch_ptr")=Some(ValWord sp))by(rewrite Ge;exact Sp).
destruct(N.le_gt_cases(w2n len+w2n dl)(w2n cap))as[Within|Grow].
+ assert(Lim:w2n mem+w2n cap<=w2n ev)by lia.
exact(proj1(within_expansion_memory een z3 ev(w2n mem)(w2n len)(w2n cap)(w2n dl)v3 Me Fr E Bm Ln Cp Sz' NZ' Floor Within Lim Cr3)).
+ assert(Safe:w2n len+w2n dl+1024<dimword 64)by(change(dimword 64)with 18446744073709551616;lia).
exact(proj1(growing_expansion_memory een z3 ev(w2n mem)(w2n len)(w2n cap)(w2n dl)fp sp v3 Me Fr E Ae Bm Ln Cp Sz' NZ' Fe Se Order Before Floor Fit Grow Safe Cr3)). }
destruct(ret_state _ _ _ _ Tail4)as(Mt & Gt).
assert(End:spendable t ev=spendable z2 ev).
{ unfold spendable,Qz2cd.cell_nat,gas_cell;rewrite Mtl,Elast.
change (spendable u ev=spendable z2 ev).
transitivity(spendable z3 ev);unfold spendable,Qz2cd.cell_nat,gas_cell.
- rewrite Mt;reflexivity.
- rewrite !Keep by auto;reflexivity. }
unfold spendable,Qz2cd.cell_nat,gas_cell in Debit;rewrite Mgen in Debit.
split.
- rewrite End;unfold spendable,Qz2cd.cell_nat,gas_cell;lia.
- split.
{ intros Arena Buffer.
apply(buffer_data_transfer z3 t ev).
- unfold memory_globals;rewrite Mtl,Gtl,Elast;change((memory u,globals u)=(memory z3,globals z3));now rewrite Mt,Gt.
- refine(bounded_expansion_buffer een z3 ev dl v3 fp sp Me Fr E
(globals_give_arenas s een (eq_sym Ge) Arena) _ _ Order Before _ X ltac:(lia) Cr3).
+ now rewrite Ge.
+ now rewrite Ge.
+ apply(buffer_fields_transfer s een ev);[now rewrite Ge| |exact Buffer].
intros off Offset;apply Ne;exact Offset. }
split.
{ intros Arena;apply(globals_give_arenas z3 t).
- rewrite Gtl,Elast;change(globals z3=globals u);now rewrite Gt.
- refine(expansion_arenas een z3 v3 Me _ Cr3);exact(globals_give_arenas s een (eq_sym Ge) Arena). }
split.
+ intros key Key;rewrite Gtl,Elast;change(FLOOKUP(globals u)key=FLOOKUP(globals s)key);rewrite Gt.
change(FLOOKUP(globals z3)key=FLOOKUP(globals s)key);rewrite(expansion_export een z3 key v3 Key (proj1 Me) Cr3);now rewrite Ge.
+ split.
* intros addr High N32 N40 N64 N184;rewrite Mtl,Elast;change(memory u addr=memory s addr).
rewrite Mt;change(memory z3 addr=memory s addr);rewrite Expand by assumption.
change(memory z2 addr=memory s addr);rewrite Mz2 by assumption;now rewrite Mgen.
* intros addr Small;rewrite Mtl,Elast;change(memory u addr=memory s addr).
rewrite Mt;change(memory z3 addr=memory s addr);rewrite Low by exact Small.
pose proof Fr as(Pf & Roof & _);change(scratchStart<=w2n ev)in Pf;change scratchEnd with 2965299200 in Roof.
change(memory z2 addr=memory s addr);rewrite Mz2;[now rewrite Mgen| |];
intro Eq;apply(f_equal(@w2n 64))in Eq;rewrite frame_slot_offset in Eq by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
End Qz1bf8.

Module Qz1bf9.
Import Base.
Import panSem.
Import Qz162 Qz15ba Qzf0b.

Theorem combine_runtime_regions {F}(s:state 64 F)bs tx msg fence first left right:
runtime_tables_owning s bs tx msg fence first left ->
runtime_tables_owning s bs tx msg fence first right ->
runtime_tables_owning s bs tx msg fence first(fun b len=>left b len \/right b len).
Proof.
intros(h & os & fs & ws & H & A & Max & Bs & Tx & Fence & Msg & Top & B & T & O & R & W & Group & Unique & Bounds)
(h' & os' & fs' & ws' & H' & _ & _ & _ & _ & _ & _ & _ & _ & _ & O' & R' & W' & Group' & _ & Bounds').
unfold heap_ptr_at in H';rewrite H in H';injection H' as <-.
assert(Os:os=os').
{ apply(bound_reusable_rows_unique s h h bs _ os os' O O');intros q I.
- exact(proj1(proj1 Group q(in_or_app _ _ _ (or_introl(in_or_app _ _ _ (or_introl I)))))).
- exact(proj1(proj1 Group' q(in_or_app _ _ _ (or_introl(in_or_app _ _ _ (or_introl I)))))). }
assert(Fs:fs=fs').
{ apply(bound_reusable_rows_unique s h h tx _ fs fs' R R');intros q I.
- exact(proj1(proj1 Group q(in_or_app _ _ _ (or_introl(in_or_app _ _ _ (or_intror I)))))).
- exact(proj1(proj1 Group' q(in_or_app _ _ _ (or_introl(in_or_app _ _ _ (or_intror I)))))). }
assert(Ws:ws=ws').
{ apply(bound_reusable_rows_unique s h h msg _ ws ws' W W');intros q I.
- exact(proj1(proj1 Group q(in_or_app _ _ _ (or_intror I)))).
- exact(proj1(proj1 Group' q(in_or_app _ _ _ (or_intror I)))). }
subst os' fs' ws';exists h,os,fs,ws;do 13(split;[assumption|]).
split;[|split;[exact Unique|intros b len [I|I];[apply Bounds|apply Bounds'];assumption]].
split;[|exact(proj2 Group)];intros item I;split;[exact(proj1(proj1 Group item I))|].
intros b len d size [L|R0] Seg;[exact(proj2(proj1 Group item I)b len d size L Seg)|exact(proj2(proj1 Group' item I)b len d size R0 Seg)].
Qed.
End Qz1bf9.

Module Qz1bfa.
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
Import Qz7e Qz19d Qz1a3 Qz1d Qz3 Qz5 Qz22 Qz17 Qz2f5 Qz46b Qz9e5 Qz4b.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.
Import Qzd02 Qz1987 Qz1702 Qz99b Qz9ed Qz464 Qz31f Qz7e Qz1919 Qz1918 Qz2f9 Qz45b.
Import Qz9e2 Qz1703 Qz160b Qz6b7 Qz99a Qz99c Qz40a Qzced Qz160c Qz1017 Qz17e Qz1016 Qz4bf Qz437 Qz81 Qz39b.
Definition tload_tail:=match function_body guestFn_op_tload with DecCall _ _ _ _ (Seq _ q)=>q|_=>panLang.Skip end.
Definition word_key_binding(p:prog 64):=match p with
|Dec k One (Var Global key) (Seq (panLang.Call _ f [Var Local va;Var Local dest]) _)=>
bool_decide(k=strlit "key") &&bool_decide(key=strlit "evm_key_buf") &&bool_decide(f=strlit "u256_to_be32") &&bool_decide(dest=strlit "key")
|_=>false end.
Definition before_word_key f:=before_driver_init f &&
negb(existsb(fun k=>bool_decide(f=k))(map strlit["op_dispatch";"op_sload";"op_sstore";"op_tload";"op_tstore"])).
Example word_key_after_init:
forallb(cut_entry tail_marker word_key_binding before_word_key)(functions guestAst)=true /\
before_cut tail_marker word_key_binding before_word_key Qz1d.entry_call=true /\
before_cut tail_marker word_key_binding before_word_key tload_tail=false.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem initialized_word_key_regions input ctxt s0 k s:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1d.entry_call start tload_tail s ->
exists kb sk,FLOOKUP(globals s)evm_key_name=Some(ValWord kb) /\w2n kb+32<=scratchStart /\
w2n sk+52<=scratchStart /\forall p x,reached tload_tail s p x ->FLOOKUP(globals x)sk_key=Some(ValWord sk).
Proof.
intros D start Site;assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
destruct word_key_after_init as(Closed & Init & Bad).
destruct(reached_cut _ _ _ Closed _ _ _ _ (proj1 M) Init Bad Site)as(q & st & K & Reach & From).
pose proof(reached_selected tail_marker _ _ _ _ (proj1 M) Reach K)as Member;rewrite unique_initialized_tail in Member;destruct Member as[<-|[]].
pose proof(path_code _ _ (proj1 M) _ _ Reach)as Cs.
destruct(initialized_block_after_evm_key input ctxt s0 k st D Reach)as(bs & kb & Al & B & Key & Space).
destruct(initialized_empty_sponge_table input ctxt s0 k st D Reach)as(hp & Heap & Hi & base & tab & B0 & _ & _ & Gap & Fit & _).
rewrite B in B0;injection B0 as <-.
destruct(initialized_tail_storage_key start st M (declaration_base _ _ _ D) Reach)as(sk & Sk & hp2 & H2 & SkEnd & Hi2).
change(w2n heap_limit)with scratchStart in Hi,Hi2.
exists kb,sk;split;[rewrite(proj2(reached_keeps_key _ _ (proj1(proj2(proj2 evm_startup_checks))) initialized_attempt_tail st _ s Cs eq_refl From));exact Key|].
split;[lia|split;[lia|]];intros p x At;destruct initialized_tail_checked as(_ & _ & _ & _ & Stable & Keeps & _).
rewrite(proj2(reached_keeps_key _ _ Keeps _ st _ x Cs Stable (reached_trans _ _ _ _ _ _ From At)));exact Sk.
Qed.
End Qz1bfa.

Module Qz1bfb.
Import Base Classical.
Import list.
Import alist.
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
Import Qz7e Qz19d Qz1a3 Qz1d Qz3 Qz5 Qz22 Qz17 Qz2f5 Qz46b Qz9e5 Qz4b.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.
Import Qzd02 Qz1987 Qz1702 Qz99b Qz9ed Qz31f Qz7e Qz1919 Qz1918 Qz2f9 Qz45b.
Import Qz9e2 Qz1703 Qz160b Qz99a Qz99c Qz40a Qzced Qz160c Qz437 Qz81 Qz39b.
Import Qz1a2 Qz1 Qz1015 Qz100d Qz16e1 Qz45f Qz1bfa Qz17e ProtectedGlobal Qz4bf Qz51 Qzdff Qz464 Qzed6 Qz1b Qz1017 Qzef5 Qz1233 Qz1ba1 Qz1a4 Qz1016 Qz484.
Definition scratch_cells_same {F}(x z:state 64 F):=globals z=globals x /\forall a,scratchStart<=w2n a ->memory z a=memory x a.
Lemma transient_key_scratch {F} root(start:state 64 F) sk x p ls rt args o z:
mapped start ->w2n sk+52<=scratchStart ->(forall q u,reached root start q u ->FLOOKUP(globals u)(strlit "sk_buf")=Some(ValWord sk)) ->
forall site,reached root start site x ->Qz7e.entry_call x(strlit "get_transient_storage")args p ls rt ->
calls_here site(strlit "get_transient_storage")args ->evaluate(p,set_locals ls(dec_clock x))=(o,z) ->finish_or_error o ->
scratch_cells_same x z.
Proof.
intros M Fit Key site Visit En Here Run Good;set(en:=set_locals ls(dec_clock x))in *.
pose proof(path_code _ _ (proj1 M) _ _ Visit)as C.
assert(D:FLOOKUP guest_table(strlit "get_transient_storage")=Some([(strlit "addr",One);(strlit "key",One)],(function_body guestFn_get_transient_storage,Comb[One;One;One;One])))by(vm_compute;reflexivity).
pose proof En as(vs & _ & Look & _);pose proof(mapped_body _ _ _ _ _ _ _ _ _ C D Look)as ->.
assert(At:reached root start(function_body guestFn_get_transient_storage)en).
{ eapply reached_child;[exact Visit|destruct site;cbn[calls_here]in Here;try contradiction;destruct Here as[-> ->];eapply called_run || eapply bound_run;exact En]. }
set(P:=scratch_cells_same x).
assert(T:forall u v,memory_globals v=memory_globals u ->memaddrs v=memaddrs u ->be v=be u ->P u ->P v).
{ intros u v E _ _ (G & W);split;[rewrite(f_equal snd E:globals v=globals u);exact G|intros a A;rewrite(f_equal fst E:memory v=memory u);auto]. }
set(skcall:=fun f=>bool_decide(f=strlit "sk_make")).
assert(Ch:checked_effects skcall(function_body guestFn_get_transient_storage)=true)by(vm_compute;reflexivity).
refine(checked_effects_sound root start P T _ _ M _ Ch en o z At (conj eq_refl(fun _ _=>eq_refl)) Run _).
- intros q f argv Selected Calls s b l sh r t Reach (G & W) Entry Body Flow;unfold skcall in Selected;apply bool_decide_spec in Selected;subst f.
pose proof(path_code _ _ (proj1 M) _ _ Reach)as Cs.
assert(Fn:FLOOKUP guest_table(strlit "sk_make")=Some([(strlit "addr",One);(strlit "key",One)],(function_body guestFn_sk_make,One)))by(vm_compute;reflexivity).
destruct Entry as(vv & _ & Ll & _);pose proof(mapped_body _ _ _ _ _ _ _ _ _ Cs Fn Ll)as ->.
set(entry:=set_locals l(dec_clock s))in Body;destruct r as[[| | | |ret|tag ex|evt]|];try contradiction.
+ destruct(storage_key_range entry t sk ret Cs (Key q s Reach) ltac:(change(dimword 64)with 18446744073709551616;unfold scratchStart in Fit;lia) Body)as(Gl & Bytes).
split;[exact(eq_trans Gl G)|intros a A;rewrite Bytes by(right;lia);exact(W a A)].
+ change(tag=strlit "EvmErr")in Flow;subst tag;exfalso;exact(primitive_evm_error_free_sound _ (primitive_evm_safe_callee_sound 6) (function_body guestFn_sk_make) ltac:(vm_compute;reflexivity) entry t _ Cs Body).
- destruct o;exact Good ||contradiction.
Qed.

Lemma tload_key_window {F}(e u:state 64 F)q args kb:
FLOOKUP(globals e)(strlit "evm_key_buf")=Some(ValWord kb) ->lreach tload_tail e q u ->calls_here q(strlit "u256_to_be32")args ->
forall va o,extra.OPT_MMAP(eval u)args=Some[va;ValWord o] ->o=kb.
Proof. intros G R Here;unfold tload_tail in R;cbn[function_body guestFn_op_tload body]in R;kb_finish R Here G. Qed.
Lemma tload_key_write {F}(e x z:state 64 F) q args p ls rt r kb:
code e=guest_table ->FLOOKUP(globals e)(strlit "evm_key_buf")=Some(ValWord kb) ->w2n kb+32<=scratchStart ->
lreach tload_tail e q x ->calls_here q(strlit "u256_to_be32")args ->Qz7e.entry_call x(strlit "u256_to_be32")args p ls rt ->
evaluate(p,set_locals ls(dec_clock x))=(r,z) ->finish_or_error r ->scratch_cells_same x z.
Proof.
intros C Kb Fit R Here En Run Flow.
assert(Cu:code x=guest_table)by exact(lreach_code _ _ _ _ C R).
assert(Du:FLOOKUP guest_table(strlit "u256_to_be32")=Some([(strlit "a",Comb[One;One;One;One]);(strlit "out",One)],(function_body guestFn_u256_to_be32,One)))by(vm_compute;reflexivity).
pose proof En as(vs & A & L & _);unfold lookup_code in L;rewrite Cu,Du in L.
destruct(_ && _)%bool eqn:Acc in L;[injection L as <- <- <-|discriminate L].
apply andb_true_iff in Acc as(_ & Shapes);apply bool_decide_spec in Shapes.
inversion Shapes as[|p1 v1 ps1 vs1 Sh1 Tail];subst.
inversion Tail as[|p2 v2 ps2 vs2 Sh2 Tail2];subst;inversion Tail2;subst.
destruct v2 as[[o]|fs|nm fs];cbn in Sh2;try discriminate Sh2.
pose proof(tload_key_window e x q args kb Kb R Here v1 o A)as ->.
assert(Ce:code(set_locals(FEMPTY |++ ZIP(MAP fst [(strlit "a",Comb[One;One;One;One]);(strlit "out",One)],[v1;ValWord kb]))(dec_clock x))=guest_table)by exact Cu.
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction.
- lazymatch type of Run with evaluate(_,?st)=_=>set(entry:=st)in * end.
assert(Out:has_word entry output_key kb)by(unfold entry,has_word;cbn[set_locals locals ZIP MAP fst];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
destruct(u256_writes entry z kb rv Ce Out ltac:(change(dimword 64)with 18446744073709551616;unfold scratchStart in Fit;lia) Run)as(Gl & W).
split;[exact Gl|intros addr High;apply W;right;lia].
- change(tag=strlit "EvmErr")in Flow;subst tag.
exfalso;exact(primitive_evm_error_free_sound _ (primitive_evm_safe_callee_sound 6) (function_body guestFn_u256_to_be32) ltac:(vm_compute;reflexivity) _ z _ Ce Run).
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
Import Qz3 Qz5 Qz1 Qz2bf Qz2a5 Qz2b8 Qz90 Qz9df Qzd89 Qz39b Qze5 Qz46 Qzdb Qzd8a Qzd8d Qz251 Qz2a3 Qz1bf Qz1c5 Qz7e Qz50.
Open Scope N_scope.
Import Parameters.
Import Qzdef Qzd6b Qzd77 Qzde9 Qz17 Qz2f5 ProtectedGlobal Qz2b7 Qz162 Qz4b Qz1a3.
Import Qze5f Qz2d9.
Import Qz7f Qz1a8 Qz4fa Qzed3 Qz4f4 Qz4eb Qzdb Qz46.
Import Qzed4 Qzed6 Qzdff Qz1a2 Qz461 Qz31f Qzdf8 Qzdfe Qz45b Qz2ff Qz106 Qze2 Qz19d.
Import Qzed7 Qzed8 Qz2df Qz2b2 Qz1bf Qzed2 Qz10 Qzc Qz45f Qz51.
Import Qzede Qzedf Qzedb Qzedd.
Local Opaque guest_table guestAst evaluate dispatcher.
Import Qzf00.
Import Qzf02 Qz50d Qz509 Qz718 Qz50b Qz1ad Qza4 Qzf03 Qz64 Qz50e.
Import Qz13e9 Qz13e8 Qzef9.
Import Qzf31 Qzf33.
Import SourceSemantics.
Import Qz12f8 Qz1bd5 Qz437 Qz22 Qz5ea Qz5eb Qz169f Qz1bd9 Qz1bdc Qz2d4 Qz2cd.
Import Qz1bdd Qz461 Qz464 Qz4ef Qz1b Qz25a Qz1a5 Qz1be0 Qz1bde Qz1bdf Qz1bd6 Qz1c5 Qz126.
Import Qz13cb Qz13cc Qz13d2 Qz13d1 Qz1403 Qz466 Qzf32 Qzed6 Qzdff Qz1be4.
Import Qz1be5 Qz1bfb Qz1bfa Qz1ba1 Qz1233 Qz100d Qzef5 Qz51 Qz4bf.
Definition transient_tail_call f:=neutral_stack_call f || bool_decide(f=strlit "u256_to_be32") || bool_decide(f=strlit "get_transient_storage").
Example transient_tail_checked:invariant_check neutral_statement transient_tail_call tload_tail=true.
Proof. vm_compute;reflexivity. Qed.

Lemma transient_tail_rule input ctxt s0 k (P:state 64 HostMemory.HostMemory->Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
(forall x y,memory_globals y=memory_globals x ->P x ->P y) ->
(forall x y,scratch_cells_same x y ->P x ->P y) ->
(forall s,mapped s ->forall site f args,neutral_stack_call f=true ->calls_here site f args ->preserves_invocation tload_tail s P site f args) ->
preserves_phrase Qz1d.entry_call start P tload_tail.
Proof.
intros D start Same Scratch Neutral s r z At Ps E Flow.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M At)as Ms.
destruct(initialized_word_key_regions input ctxt s0 k s D At)as(kb & sk & Kb & Fit & SkFit & Sk).
refine(checked_lexical_exit tload_tail s P (fun x y H _ _=>Same x y H) transient_tail_call _ Ms transient_tail_checked r z Ps E Flow).
intros site f args Ch Here;apply orb_true_iff in Ch as[Ch|Ch].
- apply orb_true_iff in Ch as[Ch|Ch].
+ apply lexical_invocation_from_reached;exact(Neutral s Ms site f args Ch Here).
+ apply bool_decide_spec in Ch;subst f;intros x p ls rt o y Reach Px En Run Good.
exact(Scratch x y(tload_key_write s x y site args p ls rt o kb (proj1 Ms) Kb Fit Reach Here En Run Good)Px).
- apply bool_decide_spec in Ch;subst f;intros x p ls rt o y Reach Px En Run Good.
exact(Scratch x y(transient_key_scratch tload_tail s sk x p ls rt args o y Ms SkFit Sk site (lreach_reached _ _ _ _ Reach) En Here Run Good)Px).
Qed.
Lemma tload_bank_body input ctxt s0 k origin ev rec:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
frame_record ev ->w2n rec+104<=w2n ev ->
preserves_phrase Qz1d.entry_call start(fun x=>bank_words origin x ev rec)(function_body guestFn_op_tload).
Proof.
intros D start Fr Gap;set(P:=fun x=>bank_words origin x ev rec).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
assert(Ord:forall p,checked_effects(effect_function stack_effect 2)p=true ->preserves_phrase Qz1d.entry_call start P p).
{ intros p Ch. apply(bank_regions _ start origin ev rec (fun _=>false) 2 M Fr Gap ltac:(intros q H;discriminate H)).
apply checked_leaf_node;exact Ch. }
apply preserves_bound_call;[exact(fun s t=>bank_words_data origin s t ev rec)| |].
- apply(banked_stack_invocation _ start origin ev rec _ (strlit "stack_pop") [] M Fr Gap eq_refl);split;reflexivity.
- apply preserves_seq.
+ apply Ord;vm_compute;reflexivity.
+ refine(transient_tail_rule input ctxt s0 k P D (fun x y=>bank_words_data origin x y ev rec) _ _).
* intros x y (G & H);exact(scratch_frame_bank origin x y ev rec Fr Gap G H).
* intros x Mx site f args Sel Here;apply existsb_exists in Sel as(key & Member & Id);apply bool_decide_spec in Id;subst key.
apply(banked_stack_invocation _ x origin ev rec site f args Mx Fr Gap);[destruct Member as[<-|[<-|[<-|[]]]];reflexivity|exact Here].
Qed.
Lemma tload_gas_body input ctxt s0 k s t ev rec rv:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1d.entry_call start(function_body guestFn_op_tload)s ->mapped s ->frame_record ev ->startup_stack s ev rec ->
evaluate(function_body guestFn_op_tload,s)=(Some(panSem.Return rv),t) ->spendable t ev+100=spendable s ev.
Proof.
intros D start At M Fr St E;set(fee:=charge_first(strlit "charge_gas")(n2w 100)tload_tail).
change(evaluate(DecCall(strlit "kv")(Comb[One;One;One;One])(strlit "stack_pop")[]fee,s)=(Some(panSem.Return rv),t))in E.
destruct(pop_bind_gas_reached _ start _ _ fee s t ev rec rv At M Fr St E)as(x & z & Mx & Sx & Bs & Bt & Site & Body).
rewrite <-Bs,<-Bt;refine(charged_reached_debit _ start (n2w 100) tload_tail x z ev rec rv _ Site Mx Fr Sx Body).
intros y u v Reach My Fm Sy End;set(P:=@swap_gas_state HostMemory.HostMemory ev rec(spendable y ev)).
assert(Scratch:forall x1 x2,globals x2=globals x1 ->(forall a,scratchStart<=w2n a ->memory x2 a=memory x1 a) ->P x1 ->P x2).
{ intros x1 x2 G Keeps ((V & Cur & Empty & Stack) & Bal);split;[|rewrite(scratch_frame_spendable x1 x2 ev Fr Keeps);exact Bal].
unfold startup_stack,active_child,empty_word in *;rewrite G;split;[exact V|split;[exact Cur|split;[exact Empty|]]].
destruct Stack as(base & h & cap & fp & top & Facts);exists base,h,cap,fp,top;rewrite !(scratch_frame_slots x1 x2 ev Fr Keeps) by lia;now rewrite G. }
refine(proj2(transient_tail_rule input ctxt s0 k P D (fun x z=>swap_gas_data x z _ _ _) _ _ y _ u Reach (conj Sy eq_refl) End I)).
- intros st z0 (G & H);exact(Scratch st z0 G H).
- intros st Match;exact(neutral_stack_invocation tload_tail st ev rec (spendable y ev) Match Fr).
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
Import Qz3 Qz5 Qz1 Qz2bf Qz2a5 Qz2b8 Qz90 Qz9df Qzd89 Qz39b Qze5 Qz46 Qzdb Qzd8a Qzd8d Qz251 Qz2a3 Qz1bf Qz1c5 Qz7e Qz50.
Open Scope N_scope.
Import Parameters.
Import Qzdef Qzd6b Qzd77 Qzde9 Qz17 Qz2f5 ProtectedGlobal Qz2b7 Qz162 Qz4b Qz1a3.
Import Qze5f Qz2d9.
Import Qz7f Qz1a8 Qz4fa Qzed3 Qz4f4 Qz4eb Qzdb Qz46.
Import Qzed4 Qzed6 Qzdff Qz1a2 Qz461 Qz31f Qzdf8 Qzdfe Qz45b Qz2ff Qz106 Qze2 Qz19d.
Import Qzed7 Qzed8 Qz2df Qz2b2 Qz1bf Qzed2 Qz10 Qzc Qz45f Qz51.
Import Qzede Qzedf Qzedb Qzedd.
Local Opaque guest_table guestAst evaluate dispatcher.
Import Qzef8.
Import Qzf05 Qzf00.
Import Qzf08 Qzf41 Qzf40.
Import Qz1218 Qz2f0 Qz4c Qz2da Qz352 Qzd8c Qzef9 Qz950 Qz4ab Qz2e4.
Import Qz1219 Qz13c4 Qz250 Qz1c2 Qz64.
Import Qz13c5 Qz13c7 Qz13be.
Import Qz13cd Qz13cc Qz13ce Qz13cb Qz44e Qz2cd Qz13a3 Qzed0 Qz2cb Qz13cf Qz13d1.
Import Qz13d2 Qz13d3 Qz13d6 Qz62f Qz60f Qz13c1 Qzf43 Qz1d Qz19d Qz437 Qzf Qz22 Qz2c4 Qz5f Qz1c6.
Import SourceSemantics.

Import Qz13ea Qz13eb.
Import Qz13ec Qz1402 Qz13fa Qz484 Qz481 Qz1401 Qzf2b.
Import Qz1403 Qz1bd6 Qz13ff Qzf30.
Import Qz1be3 Qz1919.
Import Qz1be5 Qz1be6 Qz1be9 Qz126 Qz18fe Qz45e Qz2d4.
Import Qz1bea Qz1bfc.
Import Qz1bf7 Qz1bf5 Qz113c Qz5f.
Theorem mload_dispatch_bank {F}(s t:state 64 F) ev rec:
eval s frame_opcode_fetch=Some(ValWord(n2w 81)) ->mapped s ->frame_record ev ->w2n rec+104<=w2n ev ->
executing_stack_state s ev rec ->placed_frame_buffer s ev ->guest_arenas s ->
evaluate(frame_dispatch_call,s)=(None,t) ->bank_words s t ev rec.
Proof.
intros Fetch M Fr Gap Live Buf Arena Call.
apply(frame_call_banked s t ev rec (n2w 81) Fetch M Fr Gap);[|exact Call].
set(en:=dispatch_entry s(n2w 81));intros z r Run Good.
assert(Route:exists c,dispatch_route(n2w 81)dispatcher=Some(c,Some(nullary_leaf(strlit "op_mload"))))by(vm_compute;eexists;reflexivity).
assert(Fn:FLOOKUP guest_table(strlit "op_mload")=Some([],(function_body guestFn_op_mload,One)))by(vm_compute;reflexivity).
apply(nullary_catalog_dispatch en z _ _ _(fun x=>bank_words s x ev rec)r Route (nullary_lookup _ _ Fn) eq_refl M (fun x y=>bank_words_data s x y ev rec));[|exact Run|exact Good].
intros y o Body Flow;apply(mload_banked s (set_locals FEMPTY(dec_clock en)) y ev rec o M Fr Gap (conj Live(fun _ _=>eq_refl)) Buf Arena Body);destruct o;exact Flow ||contradiction.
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
Import Qz3 Qz5 Qz1 Qz2bf Qz2a5 Qz2b8 Qz90 Qz9df Qzd89 Qz39b Qze5 Qz46 Qzdb Qzd8a Qzd8d Qz251 Qz2a3 Qz1bf Qz1c5 Qz7e Qz50.
Open Scope N_scope.
Import Parameters.
Import Qzdef Qzd6b Qzd77 Qzde9 Qz17 Qz2f5 ProtectedGlobal Qz2b7 Qz162 Qz4b Qz1a3.
Import Qze5f Qz2d9.
Import Qz7f Qz1a8 Qz4fa Qzed3 Qz4f4 Qz4eb Qzdb Qz46.
Import Qzed4 Qzed6 Qzdff Qz1a2 Qz461 Qz31f Qzdf8 Qzdfe Qz45b Qz2ff Qz106 Qze2 Qz19d.
Import Qzed7 Qzed8 Qz2df Qz2b2 Qz1bf Qzed2 Qz10 Qzc Qz45f Qz51.
Import Qzede Qzedf Qzedb Qzedd.
Local Opaque guest_table guestAst evaluate dispatcher.
Import Qzf00 Qz50e.
Import Qzf1e Qzf1f Qzf22 Qzef9.
Import Qzf23 Qz1b9e Qz5ea Qz1ace Qzf25.
Import Qz1bad Qz6b0 Qz1b9f Qz2f9 Qz1a4 Qz1918 Qz6b5 Qz6b3 Qzc30.
Import Qz1bae Qz12f1 Qz1bed Qz1b14 Qz1bd9 Qz2da Qzed0 Qz1209 Qz13ce Qz1919 Qz45e Qz1bf Qzc97 Qz99a.
Local Example dispatch_keeps_bs:keeps_key(strlit "bs")after_init_name frame_dispatch_call=true.
Proof. vm_compute;reflexivity. Qed.

(* Every writer of the BLOCKHASH leaf keeps a classified scratch cell. *)
Lemma anc_cell_writer {F}(start s:state 64 F) ev rec a v bs site f args:
mapped start ->reached Qz1d.entry_call start frame_dispatch_call s ->frame_record ev ->w2n rec+104<=w2n ev ->kept_class ev rec a ->
FLOOKUP(globals s)(strlit "bs")=Some(ValWord bs) ->w2n bs+80<=scratchStart ->(w2n a<w2n bs+56 \/w2n bs+72<=w2n a) ->
ancestor_boundary f=true ->calls_here site f args ->preserves_invocation frame_dispatch_call s(fun x=>cellP x ev rec a v)site f args.
Proof.
intros M Root Fr Gap Cls Bs Lb Room Check Here.
pose proof(path_mapped _ _ _ _ M Root)as Ms.
apply orb_true_iff in Check as[Stack|Action].
- exact(packet_stack_writer frame_dispatch_call s ev rec a v Ms Fr Gap Cls site f args Stack Here).
-
apply bool_decide_spec in Action;subst f;intros x p ls rt o z Visit L En Run Flow.
pose proof(path_code _ _(proj1 M)_ _(reached_trans _ _ _ _ _ _ Root Visit))as C.
assert(Dd:FLOOKUP guest_table(strlit "track_ancestor_access")=Some([(strlit "offset",One)],(function_body guestFn_track_ancestor_access,One)))by(vm_compute;reflexivity).
pose proof En as(vs & _ & Look & _);rewrite C in Look.
destruct(unary_entry_value _ _ _ _ _ _ _ _ Dd Look)as(off & _ & Of & ->).
set(en:=set_locals ls(dec_clock x))in *.
assert(Bx:FLOOKUP(globals en)(strlit "bs")=Some(ValWord bs)).
{ change(FLOOKUP(globals x)(strlit "bs")=Some(ValWord bs)).
rewrite(proj2(reached_keeps_key _ _(proj1 block_pointer_after_init)_ _ _ _(proj1 Ms)dispatch_keeps_bs Visit));exact Bs. }
destruct o as[[| | | |ret|tag ex|evt]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Flow;subst tag.
exfalso;exact(primitive_evm_error_free_sound _(primitive_evm_safe_callee_sound 6)(function_body guestFn_track_ancestor_access)ltac:(vm_compute;reflexivity)en z _ C Run). }
assert(Bound:w2n bs+80<dimword 64)by(pose proof(w2n_lt heap_limit)as Hl;change(w2n heap_limit)with scratchStart in Hl;lia).
pose proof(ancestor_return_word_frame en z bs off(n2w 0)ret Bx Of Bound ltac:(left;change(w2n(n2w 0:word 64))with 0;lia)Run)as(G & _).
assert(K:forall b,scratchStart<=w2n b ->memory z b=memory x b)
by(intros b B0;assert(X:w2n bs+72<=w2n b)by lia;exact(proj2(ancestor_return_word_frame en z bs off b ret Bx Of Bound(or_intror X)Run))).
destruct L as(W & Ba & Old).
split;[exact(proj1(scratch_frame_bank x x z ev rec Fr Gap G K(conj W(fun _ _=>eq_refl))))|split].
+ intros base cap Bb Cb;rewrite(scratch_frame_slots x z ev Fr K 8 ltac:(lia))in Bb;rewrite(scratch_frame_slots x z ev Fr K 232 ltac:(lia))in Cb;exact(Ba base cap Bb Cb).
+ rewrite(proj2(ancestor_return_word_frame en z bs off a ret Bx Of Bound Room Run));exact Old.
Qed.

Lemma anc_place_writer {F}(start s:state 64 F) ev rec l bs site f args:
mapped start ->reached Qz1d.entry_call start frame_dispatch_call s ->frame_record ev ->w2n rec+104<=w2n ev ->
FLOOKUP(globals s)(strlit "bs")=Some(ValWord bs) ->w2n bs+80<=scratchStart ->
ancestor_boundary f=true ->calls_here site f args ->preserves_invocation frame_dispatch_call s(fun x=>placeP x ev rec l)site f args.
Proof.
intros M Root Fr Gap Bs Lb Check Here.
pose proof(path_mapped _ _ _ _ M Root)as Ms.
apply orb_true_iff in Check as[Stack|Action].
- exact(placement_stack_writer frame_dispatch_call s ev rec l Ms Fr Gap site f args Stack Here).
-
apply bool_decide_spec in Action;subst f;intros x p ls rt o z Visit L En Run Flow.
pose proof(path_code _ _(proj1 M)_ _(reached_trans _ _ _ _ _ _ Root Visit))as C.
assert(Dd:FLOOKUP guest_table(strlit "track_ancestor_access")=Some([(strlit "offset",One)],(function_body guestFn_track_ancestor_access,One)))by(vm_compute;reflexivity).
pose proof En as(vs & _ & Look & _);rewrite C in Look.
destruct(unary_entry_value _ _ _ _ _ _ _ _ Dd Look)as(off & _ & Of & ->).
set(en:=set_locals ls(dec_clock x))in *.
assert(Bx:FLOOKUP(globals en)(strlit "bs")=Some(ValWord bs)).
{ change(FLOOKUP(globals x)(strlit "bs")=Some(ValWord bs)).
rewrite(proj2(reached_keeps_key _ _(proj1 block_pointer_after_init)_ _ _ _(proj1 Ms)dispatch_keeps_bs Visit));exact Bs. }
destruct o as[[| | | |ret|tag ex|evt]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Flow;subst tag.
exfalso;exact(primitive_evm_error_free_sound _(primitive_evm_safe_callee_sound 6)(function_body guestFn_track_ancestor_access)ltac:(vm_compute;reflexivity)en z _ C Run). }
assert(Bound:w2n bs+80<dimword 64)by(pose proof(w2n_lt heap_limit)as Hl;change(w2n heap_limit)with scratchStart in Hl;lia).
pose proof(ancestor_return_word_frame en z bs off(n2w 0)ret Bx Of Bound ltac:(left;change(w2n(n2w 0:word 64))with 0;lia)Run)as(G & _).
assert(K:forall b,scratchStart<=w2n b ->memory z b=memory x b)
by(intros b B0;assert(X:w2n bs+72<=w2n b)by lia;exact(proj2(ancestor_return_word_frame en z bs off b ret Bx Of Bound(or_intror X)Run))).
destruct L as(W & Pl & L88).
split;[exact(proj1(scratch_frame_bank x x z ev rec Fr Gap G K(conj W(fun _ _=>eq_refl))))|split].
+ intros base cap Bb Cb;rewrite(scratch_frame_slots x z ev Fr K 8 ltac:(lia))in Bb;rewrite(scratch_frame_slots x z ev Fr K 232 ltac:(lia))in Cb;exact(Pl base cap Bb Cb).
+ rewrite(scratch_frame_slots x z ev Fr K 88 ltac:(lia));exact L88.
Qed.

Theorem anc_dispatch_cell {F}(start s t:state 64 F) ev rec a bs op:
mapped start ->reached Qz1d.entry_call start frame_dispatch_call s ->ancestor_dispatch_check op=true ->eval s frame_opcode_fetch=Some(ValWord op) ->
frame_record ev ->w2n rec+104<=w2n ev ->kept_class ev rec a ->handler_outside ev rec a ->
FLOOKUP(globals s)(strlit "bs")=Some(ValWord bs) ->w2n bs+80<=scratchStart ->(w2n a<w2n bs+56 \/w2n bs+72<=w2n a) ->
cellP s ev rec a(memory s a) ->evaluate(frame_dispatch_call,s)=(None,t) ->memory t a=memory s a.
Proof.
intros M Root Check Fetch Fr Gap Cls Hand Bs Lb Room Live Call.
pose proof(path_mapped _ _ _ _ M Root)as Ms.
set(P:=fun x:state 64 F=>cellP x ev rec a(memory s a)).
assert(Transport:forall x y,memory_globals y=memory_globals x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y)
by(intros x y Eq _ _;exact(cellP_data x y ev rec a(memory s a)Eq)).
set(en:=dispatch_entry s op).
assert(Action:forall z r,evaluate(dispatcher,en)=(r,z) ->finish_or_error r ->P z).
{ intros z r Body Good.
unfold ancestor_dispatch_check,opcode_effect_check in Check;destruct(dispatch_route op dispatcher)as[[cost[leaf|]]|]eqn:Path;try discriminate Check.
assert(O:has_word en(strlit "op")op)by reflexivity.
pose proof(reached_dispatch_entry frame_dispatch_call s s t op(proj1 Ms)(reached_root _ _)Fetch Call)as Dispatch.
pose proof(reached_dispatch_route _ _ _ _ _ _ _ Path O Dispatch)as At.
destruct(dispatch_route_sound _ _ _ Path en O)as(_ & Eq & _);rewrite Eq in Body.
refine(checked_effects_sound frame_dispatch_call s P Transport _(checked_function_invocation _ _ P Transport ancestor_boundary
(fun site f args B H=>anc_cell_writer start s ev rec a(memory s a)bs site f args M Root Fr Gap Cls Bs Lb Room B H)Ms 5)Ms leaf Check en r z At _ Body _).
- exact Live.
- destruct r as[[| | | |v|tag ex|evt]|];exact Good || contradiction. }
destruct(source_work_total statement_steps frame_dispatch_call s)as(kk & W).
destruct(frame_call_execution s t op kk(proj1 Ms)Fetch Call W)as(z & j & J & [(rv & Run & -> & _)|(exn & h & Run & Handler & H & _)]).
- exact(proj2(proj2(Action z _ Run Logic.I))).
- destruct(Action z _ Run eq_refl)as(Lz & _ & Az);pose proof(mapped_preserved _ en _ _ Run Ms)as Mz.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in * end.
destruct(caught_handler_body caught t exn(proj1 Mz)eq_refl Handler)as(err & ls & u & v & _ & Arg & Body & End).
set(entry:=set_locals ls(dec_clock caught))in *.
pose proof Lz as((Ev & Cur & Empty & _) & _ & _).
destruct(exception_frame_keys entry u ev rec err v [] eq_refl Mz Empty Ev Cur Fr Gap Arg Body)as(_ & Keep2).
rewrite(f_equal(@memory 64 _)End:memory t=memory u),(Keep2 a Hand);exact Az.
Qed.

Theorem anc_dispatch_place {F}(start s t:state 64 F) ev rec l bs op:
mapped start ->reached Qz1d.entry_call start frame_dispatch_call s ->ancestor_dispatch_check op=true ->eval s frame_opcode_fetch=Some(ValWord op) ->
frame_record ev ->w2n rec+104<=w2n ev ->
FLOOKUP(globals s)(strlit "bs")=Some(ValWord bs) ->w2n bs+80<=scratchStart ->
placeP s ev rec l ->evaluate(frame_dispatch_call,s)=(None,t) ->placeP t ev rec l.
Proof.
intros M Root Check Fetch Fr Gap Bs Lb Live Call.
pose proof(path_mapped _ _ _ _ M Root)as Ms.
set(P:=fun x:state 64 F=>placeP x ev rec l).
assert(Transport:forall x y,memory_globals y=memory_globals x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y)
by(intros x y Eq _ _;exact(placeP_data x y ev rec l Eq)).
set(en:=dispatch_entry s op).
assert(Action:forall z r,evaluate(dispatcher,en)=(r,z) ->finish_or_error r ->P z).
{ intros z r Body Good.
unfold ancestor_dispatch_check,opcode_effect_check in Check;destruct(dispatch_route op dispatcher)as[[cost[leaf|]]|]eqn:Path;try discriminate Check.
assert(O:has_word en(strlit "op")op)by reflexivity.
pose proof(reached_dispatch_entry frame_dispatch_call s s t op(proj1 Ms)(reached_root _ _)Fetch Call)as Dispatch.
pose proof(reached_dispatch_route _ _ _ _ _ _ _ Path O Dispatch)as At.
destruct(dispatch_route_sound _ _ _ Path en O)as(_ & Eq & _);rewrite Eq in Body.
refine(checked_effects_sound frame_dispatch_call s P Transport _(checked_function_invocation _ _ P Transport ancestor_boundary
(fun site f args B H=>anc_place_writer start s ev rec l bs site f args M Root Fr Gap Bs Lb B H)Ms 5)Ms leaf Check en r z At _ Body _).
- exact Live.
- destruct r as[[| | | |v|tag ex|evt]|];exact Good || contradiction. }
destruct(source_work_total statement_steps frame_dispatch_call s)as(kk & W).
destruct(frame_call_execution s t op kk(proj1 Ms)Fetch Call W)as(z & j & J & [(rv & Run & -> & _)|(exn & h & Run & Handler & H & _)]).
- exact(Action z _ Run Logic.I).
- destruct(Action z _ Run eq_refl)as(Lz & Pz & Lxz);pose proof(mapped_preserved _ en _ _ Run Ms)as Mz.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in * end.
destruct(caught_handler_body caught t exn(proj1 Mz)eq_refl Handler)as(err & ls & u & v & _ & Arg & Body & End).
set(entry:=set_locals ls(dec_clock caught))in *.
pose proof Lz as((Ev & Cur & Empty & _) & _ & _).
destruct(exception_frame_keys entry u ev rec err v [] eq_refl Mz Empty Ev Cur Fr Gap Arg Body)as(_ & Keep2).
pose proof(proj1(proj2 Fr))as Top;change(w2n ev+280<=2965299200)in Top.
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
assert(R32:w2n(rec+n2w 32)%w=w2n rec+32)by(apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
assert(Mem:memory t=memory u)by exact(f_equal(@memory 64 _)End).
assert(Fk:forall q,List.In q [8;88;232] ->memory u(ev+n2w q)%w=memory entry(ev+n2w q)%w).
{ intros q K;apply Keep2;split.
- intros i I E;apply(f_equal(@w2n 64))in E;destruct K as[<-|[<-|[<-|[]]]];destruct I as[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]];rewrite !Off in E by lia;lia.
- intro E;apply(f_equal(@w2n 64))in E;rewrite Off,R32 in E by(destruct K as[<-|[<-|[<-|[]]]];lia);destruct K as[<-|[<-|[<-|[]]]];lia. }
split;[exact(executing_stack_data u t ev rec(f_equal(@memory_globals _)End)(executing_stack_exception entry u ev rec err v Mz Fr Gap Lz Arg Body))|].
split.
+ intros b1 c1 Bb Cc;unfold gas_cell in Bb,Cc;rewrite Mem,Fk in Bb,Cc by(cbn;auto);exact(Pz b1 c1 Bb Cc).
+ unfold gas_cell;rewrite Mem,Fk by(cbn;auto);exact Lxz.
Qed.


Import Qzd63.
Import Qz9ff.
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
Import Qzc2f.
Import Qzd5e Qzc30 Qz9fd Qzced Qzcda Qzd5f Qzd54 Qzd57.
Import Qzc2d Qzd60 Qz5c4 Qz9f7.
Import Qz67b Qz6b3 Qzd6c Qzd6b Qzdf9 Qz9ec Qza4 Qz9f2.
Import Qz1915.
Import Qzf0b Qz1bf9 Qz18bb Qzd66 Qzdea Qz1bac Qz889.
(* runtime_block_fields_frame for arbitrary ownership with a message-prefix witness, keys instead of full globals, high words up to hp. *)
Lemma anc_runtime {F}(s t:state 64 F)bs tx msg fence first owns P:
runtime_tables_owning s bs tx msg fence first owns ->runtime_tables_owning s bs tx msg fence first P ->P(n2w 88)(w2n bs+80-88) ->
FLOOKUP(globals t)(strlit "heap_ptr")=FLOOKUP(globals s)(strlit "heap_ptr") ->
FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") ->FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts") ->
memaddrs t=memaddrs s ->be t=be s ->
(forall row,List.In row(block_rows++[account_index_table]) ->gas_cell t bs(record_offset row)=gas_cell s bs(record_offset row)) ->
(forall hp,heap_ptr_at s hp ->forall addr,w2n bs+80<=w2n addr ->w2n addr+8<=w2n hp ->memory t addr=memory s addr) ->
runtime_tables_owning t bs tx msg fence first owns.
Proof.
intros Ro Rp Pfx Kh Kb Kt Dom Byte Fields W0.
pose proof(combine_runtime_regions s bs tx msg fence first owns P Ro Rp)as RU.
apply(runtime_table_restriction t bs tx msg fence first(fun b len=>owns b len \/P b len)owns(fun b len O=>or_introl O)).
destruct RU as(hp & old & fresh & warm & Ptr & Al & Limit & BsFit & TxFit & Floor & Top & First & Bs & Ts & Block & Tx & Warm & Gr & Unique & Bounds).
pose proof(W0 hp Ptr)as W.
exists hp,old,fresh,warm;split;[unfold heap_ptr_at in *;now rewrite Kh|].
split;[exact Al|split;[exact Limit|split;[exact BsFit|split;[exact TxFit|split;[exact Floor|split;[exact Top|split;[exact First|]]]]]]].
split;[rewrite Kb;exact Bs|split;[rewrite Kt;exact Ts|]].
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
specialize(Away _ _ b len(or_intror Pfx)Seg).
pose proof(table_segment_above_block s hp r bs b len Ready Seg Away).
pose proof Ready as(Base & Width & Wide & Rep).
destruct(reusable_table_contents_segments s hp _ _ _ _ Rep Base Wide b len Seg)as(Lo' & Pos & End').
apply W;unfold contained_word in *;lia.
Qed.
Import Qz16a0 Qz12f8 Qz5ea Qz5eb Qz891 Qzd2f Qz17 Qz1d Qz5 Qz3 Qz22 Qz437 Qz7e Qz162 Qz4b.
Import Parameters.
Import Qz13fd Qz13e9 Qz13fb Qzdff Qzed6 Qzed7 Qz13e8 Qz1917 Qzede Qzedb Qzef9 Qz2a5 Qz1918 Qz1919 Qzdb Qze5 Qz46 Qz2e4 Qz461 Qz2ff Qz1a3 Qz50 Qz51 Qz7f Qzc Qz1a2 Qz1 Qz2f5 ProtectedGlobal Qzd8a Qz1bf Qz1c5 Qz19d Qz45b Qz90 Qz9fd Qz1c2 Qz3e Qz4bf Qz2c8 Qz31f.
Import Qz191a.
(* The BLOCKHASH dispatch keeps the catalog keys and every word between bs+72 and scratch. *)
Theorem anc_interval_dispatch {F}(start s t:state 64 F) ev rec op bs:
mapped start ->reached Qz1d.entry_call start frame_dispatch_call s ->ancestor_dispatch_check op=true ->
eval s frame_opcode_fetch=Some(ValWord op) ->frame_record ev ->scratchStart<=w2n rec ->
w2n rec+104<=w2n ev ->startup_stack s ev rec ->FLOOKUP(globals s)(strlit "bs")=Some(ValWord bs) ->w2n bs+80<=scratchStart ->
evaluate(frame_dispatch_call,s)=(None,t) ->
startup_stack t ev rec /\(forall k,List.In k catalog_opcode_keys ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) /\
forall a,w2n bs+72<=w2n a ->w2n a+8<=scratchStart ->memory t a=memory s a.
Proof.
intros M Site Check Fetch Fr Rec Gap St Bs Lb Call.
pose proof(path_mapped _ _ _ _ M Site)as Ms.
apply(dispatch_frame_interval s t ev rec _(w2n bs+72)Fetch Ms Fr Rec Gap St);[|exact Call].
pose proof(reached_dispatch_entry frame_dispatch_call s s t op(proj1 Ms)(reached_root _ _)Fetch Call)as At.
set(P:=fun x=>catalog_interval s x ev rec(w2n bs+72)).
intros z r Run Good.
refine(checked_opcode_effects frame_dispatch_call s P
(fun x y D0 _ _=>catalog_interval_data s x y ev rec(w2n bs+72)D0)ancestor_boundary _ Ms 5 op
(dispatch_entry s op)z r Check eq_refl At(conj St(conj(fun _ _=>eq_refl)(fun _ _ _=>eq_refl)))Run Good).
intros site f args B Here x p ls rt o u Visit(Sx & Kx & Wx)Enter Body Flow.
apply orb_true_iff in B as[Basic|Action].
- destruct(stack_call_catalog_observation frame_dispatch_call s x ev rec Ms Fr site f args Basic Here x p ls rt o u Visit
(conj Sx(conj(fun _ _=>eq_refl)(fun _ _=>eq_refl)))Enter Body Flow)as(Su & Ku & Wu).
exact(conj Su(conj(fun k0 I=>eq_trans(Ku k0 I)(Kx k0 I))(fun a A B0=>eq_trans(Wu a B0)(Wx a A B0)))).
- apply bool_decide_spec in Action;subst f.
pose proof(path_code _ _(proj1 Ms)_ _ Visit)as C.
assert(Dd:FLOOKUP guest_table(strlit "track_ancestor_access")=Some([(strlit "offset",One)],(function_body guestFn_track_ancestor_access,One)))by(vm_compute;reflexivity).
pose proof Enter as(vs & _ & Look & _);rewrite C in Look.
destruct(unary_entry_value _ _ _ _ _ _ _ _ Dd Look)as(off & _ & Of & ->).
set(en:=set_locals ls(dec_clock x))in *.
assert(Bx:FLOOKUP(globals en)(strlit "bs")=Some(ValWord bs)).
{ change(FLOOKUP(globals x)(strlit "bs")=Some(ValWord bs)).
rewrite(proj2(reached_keeps_key _ _(proj1 block_pointer_after_init)_ _ _ _(proj1 Ms)dispatch_keeps_bs Visit));exact Bs. }
destruct o as[[| | | |ret|tag ex|evt]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Flow;subst tag.
exfalso;exact(primitive_evm_error_free_sound _(primitive_evm_safe_callee_sound 6)(function_body guestFn_track_ancestor_access)ltac:(vm_compute;reflexivity)en u _ C Body). }
assert(Bound:w2n bs+80<dimword 64)by(pose proof(w2n_lt heap_limit)as Hl;change(w2n heap_limit)with scratchStart in Hl;lia).
pose proof(ancestor_return_word_frame en u bs off(n2w 0)ret Bx Of Bound ltac:(left;change(w2n(n2w 0:word 64))with 0;lia)Body)as(G & _).
assert(Keep:forall a,w2n bs+72<=w2n a ->memory u a=memory x a)by(intros a A;exact(proj2(ancestor_return_word_frame en u bs off a ret Bx Of Bound(or_intror A)Body))).
assert(Field:forall off0,off0<=232 ->gas_cell u ev off0=gas_cell x ev off0).
{ intros off0 H;unfold gas_cell;apply Keep;destruct Fr as(R & Fit & _);change(w2n ev+280<=2965299200)in Fit.
rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia. }
assert(Gx:globals u=globals x)by exact G.
destruct Sx as(Ex & Cx & Empty & base & h & cap & fp & sp & B0 & H & Cap & Rest).
split.
+ split;[unfold active_child in *;rewrite Gx;exact Ex|split;[rewrite Gx;exact Cx|split]].
* destruct Empty as(w & E);exists w;rewrite Gx;exact E.
* exists base,h,cap,fp,sp;rewrite !Field by lia;rewrite !Gx;auto.
+ split;[intros k0 I;rewrite Gx;exact(Kx k0 I)|].
intros a A Bnd;exact(eq_trans(Keep a A)(Wx a A Bnd)).
Qed.

Import Qz1be6 Qz1be3 Qz1bf6 Qz1b10 Qz1b17 Qz1b08 Qz1b09 Qz1b0f Qz1b06 Qz1b0a Qz67b Qz1b03 Qz1b90 Qz1b19 Qz13d6 Qz13a3.
Import SourceSemantics.
(* Facts for an active cell, shared by the BLOCKHASH packet and companion proofs. *)
Lemma anc_active_cell(ev rec x:word 64):
frame_record ev ->scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->
((w2n rec+104<=w2n x /\w2n x<w2n ev /\scratchStart<=w2n x) \/x=(ev+n2w 88)%w \/x=(ev+n2w 136)%w) ->
kept_class ev rec x /\handler_outside ev rec x /\scratchStart<=w2n x.
Proof.
intros Fe Low Gap X.
pose proof Fe as(Pf & Roof & _);change scratchEnd with 2965299200 in Roof;change(scratchStart<=w2n ev)in Pf.
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
assert(R32:w2n(rec+n2w 32)%w=w2n rec+32)by(apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
assert(Ne:forall i,List.In i[0;8;16;64;72;104;120;128;160;184;192;232] ->x<>(ev+n2w i)%w).
{ intros i I E;subst x;destruct X as[X|[X|X]];
[rewrite Off in X by(cbn in I;intuition lia);lia| |];
apply(f_equal(@w2n 64))in X;rewrite !Off in X by(cbn in I;intuition lia);cbn in I;intuition lia. }
assert(Nr:x<>(rec+n2w 32)%w).
{ intro E;subst x;destruct X as[X|[X|X]];[rewrite R32 in X;lia|apply(f_equal(@w2n 64))in X;rewrite R32,Off in X by lia;lia|apply(f_equal(@w2n 64))in X;rewrite R32,Off in X by lia;lia]. }
assert(Sa:scratchStart<=w2n x)by(destruct X as[X|[X|X]];[lia|subst x;rewrite Off by lia;lia|subst x;rewrite Off by lia;lia]).
split;[|split;[split;[intros i I;apply Ne;cbn in I;repeat destruct I as[<-|I];cbn;tauto|exact Nr]|exact Sa]].
split;[right;destruct X as[X|[X|X]];[lia|subst x;rewrite Off by lia;lia|subst x;rewrite Off by lia;lia]|].
intros i I;apply Ne;cbn in I|-*;intuition.
Qed.

(* The packet invariant across a BLOCKHASH dispatch; C bounds the relocated heap segments above the block structure. *)
Theorem anc_xinv input ctxt s0 k(a out:state 64 HostMemory.HostMemory) root stack ev rec tail l op bs tx msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1d.entry_call start frame_dispatch_call a ->ancestor_dispatch_check op=true ->priced_arithmetic_byte op=true ->
eval a frame_opcode_fetch=Some(ValWord op) ->mapped a ->nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l a ->
reserved_chain a bs tx msg fence first((ev,rec)::tail) ->evaluate(frame_dispatch_call,a)=(None,out) ->xinv ev rec tail l out.
Proof.
intros D start Site Check Priced Fetch M N Live C Call.
assert(Ms:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
destruct(nested_frame_geometry _ _ _ N)as((Fe & Gap & _) & _).
pose proof Live as(Sx & Ps & Pl & L88).
pose proof(executing_stack_floor a ev rec Sx)as Low.
pose proof C as(owns & Rt & Res).
pose proof Rt as(hp & old & fresh & warm & Hp & Al & Hi & BT & TF & FM & MF & FH & Bs & _).
change(w2n heap_limit)with scratchStart in Hi.
assert(Lb:w2n bs+80<=scratchStart)by lia.
destruct(anc_dispatch_place start a out ev rec l bs op Ms Site Check Fetch Fe Gap Bs Lb(conj Sx(conj Pl L88))Call)as(Wo & Plo & L88o).
split;[exact Wo|split;[|exact(conj Plo L88o)]].
pose proof Ps as(Act & Tl & _).
destruct(anc_interval_dispatch start a out ev rec op bs Ms Site Check Fetch Fe Low Gap(proj1 Sx)Bs Lb Call)as(_ & Keys & Wint).
pose proof(proj2(arithmetic_frame_banks input ctxt s0 k a out ev rec op D Site Priced Fetch M Fe Gap Sx Call))as Obs.
pose proof Sx as((Ev & Cur & Empty & St) & Bank & Rx).
pose proof St as(base & sp & cap & fp & top & B0 & S & C0 & Size & Limit & Lw & Fitb & Hpt & Lo & Floor & Ordered & Top).
pose proof Fe as(Pf & Roof & _);change scratchEnd with 2965299200 in Roof;change(scratchStart<=w2n ev)in Pf.
assert(R32:w2n(rec+n2w 32)%w=w2n rec+32)by(apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
assert(Ba:forall x,(w2n x+8<=w2n base \/w2n base+32*w2n cap<=w2n x) ->bank_apart a ev x).
{ intros x X b c Bb Cc;rewrite B0 in Bb;injection Bb as <-;rewrite C0 in Cc;injection Cc as <-;exact X. }
assert(Seg:forall p r b len,List.In(p,r)((ev,rec)::tail) ->relocated_segment a p b len ->forall x,contained_word b len x ->
w2n bs+72<=w2n x /\w2n x+8<=scratchStart).
{ intros p r b len I Rs x Cw.
destruct(Res p r I b len Rs)as(_ & Mb).
assert(Pp:pair_packet a p r)by(destruct I as[E|I];[injection E as <- <-;exact(full_pair a ev rec Act)|exact(full_pair a p r(Tl p r I))]).
destruct(reserved_allocated a p r b len x Pp Rs Cw)as(h & H & Lo2 & Hb).
unfold heap_ptr_at in Hp;rewrite Hp in H;injection H as <-.
unfold contained_word in Cw;split;lia. }
apply(packet_state_precise a out root stack ev rec tail hp N Ps Hp).
- exact(proj1(evaluate_invariants _ _ _ _ Call)).
- intros low(h & H & Bd);exists h;rewrite(Keys(strlit "heap_ptr")ltac:(vm_compute;tauto));exact(conj H Bd).
- intros x A.
destruct(active_cell_shape_hp a ev rec hp x(full_pair a ev rec Act)Fe Hp A)as[X|X].
+ destruct(packet_heap_reserved a ev rec hp x(full_pair a ev rec Act)Fe Hp A X)as(b & len & Rs & Cw).
destruct(Seg ev rec b len(or_introl eq_refl)Rs x Cw)as(S1 & S2);exact(Wint x S1 S2).
+ pose proof(bank_misses_packet a ev rec base(w2n cap)hp(full_pair a ev rec Act)Fe Hp Lw Fitb
ltac:(destruct(Pl base cap B0 C0)as[P|P];[left;intros l' L';rewrite L88 in L';injection L' as <-;exact P|right;exact P])x A)as Bm.
destruct(anc_active_cell ev rec x Fe Low Gap X)as(Cls & Hd & Sa).
assert(Rm:w2n bs+72<=w2n x)by lia.
exact(anc_dispatch_cell start a out ev rec x bs op Ms Site Check Fetch Fe Gap Cls Hd Bs Lb(or_intror Rm)(conj Sx(conj(Ba x Bm)eq_refl))Call).
- intros x A;apply Obs;split;[right;exact A|intro E;subst x;rewrite R32 in A;lia].
- intros p q b len In Rs x Cw.
destruct(Seg p q b len(or_intror In)Rs x Cw)as(S1 & S2);exact(Wint x S1 S2).
Qed.

Import Qz6b3.
(* C across a BLOCKHASH dispatch; the only residual is the message-prefix ownership witness. *)
Theorem anc_reserved_witness input ctxt s0 k(a out:state 64 HostMemory.HostMemory) root stack ev rec tail l op bs tx msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1d.entry_call start frame_dispatch_call a ->ancestor_dispatch_check op=true ->priced_arithmetic_byte op=true ->
eval a frame_opcode_fetch=Some(ValWord op) ->mapped a ->nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l a ->
evaluate(frame_dispatch_call,a)=(None,out) ->
(exists P,runtime_tables_owning a bs tx msg fence first P /\P(n2w 88)(w2n bs+80-88)) ->
reserved_chain a bs tx msg fence first((ev,rec)::tail) ->reserved_chain out bs tx msg fence first((ev,rec)::tail).
Proof.
intros D start Site Check Priced Fetch M N Live Call(P & Rp & Pfx) C.
assert(Ms:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
destruct(nested_frame_geometry _ _ _ N)as((Fe & Gap & _) & _).
pose proof Live as(Sx & _ & _ & _).
pose proof(executing_stack_floor a ev rec Sx)as Low.
pose proof C as(owns0 & Rt0 & _).
pose proof Rt0 as(hp0 & _ & _ & _ & Hp0 & _ & Hi0 & BT & TF & FM & MF & FH & Bs & _).
change(w2n heap_limit)with scratchStart in Hi0.
assert(Lb:w2n bs+80<=scratchStart)by lia.
destruct(anc_interval_dispatch start a out ev rec op bs Ms Site Check Fetch Fe Low Gap(proj1 Sx)Bs Lb Call)as(_ & Keys & Wint).
destruct(evaluate_invariants _ _ _ _ Call)as(Dom & _ & Be & _).
pose proof Sx as((Ev & Cur & Empty & St) & _ & _).
pose proof St as(base & sp & cap & fp & top & B0 & S & C0 & Size & Limit & Lw & Fitb & _).
assert(Bnd:w2n bs+80<dimword 64)by(pose proof(w2n_lt heap_limit)as Hl;change(w2n heap_limit)with scratchStart in Hl;lia).
apply(active_cells_reserved a out root stack ev rec tail l bs tx msg fence first N Live).
- intros owns Ro.
apply(anc_runtime a out bs tx msg fence first owns P Ro Rp Pfx);
[apply Keys;vm_compute;tauto|apply Keys;vm_compute;tauto|apply Keys;vm_compute;tauto|exact Dom|exact Be| |].
+ intros row In;unfold gas_cell.
assert(Range:record_offset row<=48 \/record_offset row=72)by(apply in_app_or in In as[Old|[<-|[]]];[pose proof(planned_offsets 56 block_rows eq_refl row Old);left;lia|right;reflexivity]).
assert(Wx:w2n(bs+n2w(record_offset row))%w=w2n bs+record_offset row)by(apply frame_slot_offset;lia).
set(x:=(bs+n2w(record_offset row))%w)in *.
assert(Cls:kept_class ev rec x).
{ pose proof Fe as(Pf & Roof & _);change(scratchStart<=w2n ev)in Pf.
split;[left;lia|intros i I E;apply(f_equal(@w2n 64))in E;rewrite frame_slot_offset in E by(cbn in I;change scratchEnd with 2965299200 in Roof;change(dimword 64)with 18446744073709551616;intuition lia);cbn in I;intuition lia]. }
assert(Hd:handler_outside ev rec x).
{ pose proof Fe as(Pf & Roof & _);change(scratchStart<=w2n ev)in Pf;change scratchEnd with 2965299200 in Roof.
split;[intros i I E;apply(f_equal(@w2n 64))in E;rewrite frame_slot_offset in E by(cbn in I;change(dimword 64)with 18446744073709551616;intuition lia);cbn in I;intuition lia|].
intro E;apply(f_equal(@w2n 64))in E;rewrite frame_slot_offset in E by(change(dimword 64)with 18446744073709551616;lia);lia. }
assert(Rm:w2n x<w2n bs+56 \/w2n bs+72<=w2n x)by lia.
assert(Bx:bank_apart a ev x)by(intros b c Bb Cc;rewrite B0 in Bb;injection Bb as <-;left;lia).
exact(anc_dispatch_cell start a out ev rec x bs op Ms Site Check Fetch Fe Gap Cls Hd Bs Lb Rm(conj Sx(conj Bx eq_refl))Call).
+ intros hp Hp addr A1 A2.
pose proof Ro as(h & _ & _ & _ & H & _ & Hi & _);change(w2n heap_limit)with scratchStart in Hi.
unfold heap_ptr_at in Hp,H;rewrite H in Hp;injection Hp as <-.
exact(Wint addr ltac:(lia)ltac:(lia)).
- exact(proj2(arithmetic_frame_banks input ctxt s0 k a out ev rec op D Site Priced Fetch M Fe Gap Sx Call)).
- intros x Sa Cls Ne0 Hand Ba.
assert(Rm:w2n x<w2n bs+56 \/w2n bs+72<=w2n x)by lia.
exact(anc_dispatch_cell start a out ev rec x bs op Ms Site Check Fetch Fe Gap Cls Hand Bs Lb Rm(conj Sx(conj Ba eq_refl))Call).
- exact C.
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
Import Qz3 Qz5 Qz1 Qz2bf Qz2a5 Qz2b8 Qz90 Qz9df Qzd89 Qz39b Qze5 Qz46 Qzdb Qzd8a Qzd8d Qz251 Qz2a3 Qz1bf Qz1c5 Qz7e Qz50.
Import Parameters.
Import Qzdef Qzd6b Qzd77 Qzde9 Qz17 Qz2f5 ProtectedGlobal Qz2b7 Qz162 Qz4b Qz1a3.
Import Qze5f Qz2d9.
Import Qz7f Qz1a8 Qz4fa Qzed3 Qz4f4 Qz4eb Qzdb Qz46.
Import Qzed4 Qzed6 Qzdff Qz1a2 Qz461 Qz31f Qzdf8 Qzdfe Qz45b Qz2ff Qz106 Qze2 Qz19d.
Import Qzed7 Qzed8 Qz2df Qz2b2 Qz1bf Qzed2 Qz10 Qzc Qz45f Qz51.
Import Qzede Qzedf Qzedb Qzedd.
Import Qzf00.
Import Qzf02 Qz50d Qz509 Qz718 Qz50b Qz1ad Qza4 Qzf03 Qz64 Qz50e.
Import Qz13e9 Qz13e8 Qzef9.
Import Qzf31 Qzf33.
Import SourceSemantics.
Import Qz12f8 Qz1bd5 Qz5ea Qz5eb Qz169f Qz1bdc.
Import Qz1bdd Qz464 Qz4ef Qz1b Qz25a Qz1a5 Qz1be0 Qz1bde Qz1bdf Qz1c5.
Import Qz466 Qzf32 Qzed6 Qzdff Qz1be4.
Import Qzef8.
Import Qzf05 Qzf00.
Import Qzf08 Qzf41 Qzf40.
Import Qz1218 Qz2f0 Qz4c Qz2da Qz352 Qzd8c Qzef9 Qz950 Qz4ab Qz2e4.
Import Qz1219 Qz13c4 Qz250 Qz1c2 Qz64.
Import Qz13c5 Qz13c7 Qz13be.
Import Qz13cd Qz13cc Qz13ce Qz13cb Qz44e Qz2cd Qz13a3 Qzed0 Qz2cb Qz13cf Qz13d1.
Import Qz13d2 Qz13d3 Qz13d6 Qz62f Qz60f Qz13c1 Qzf43 Qz1d Qz19d Qz437 Qzf Qz22 Qz2c4 Qz5f Qz1c6.
Import Qz13ea Qz13eb.
Import Qz13ec Qz1402 Qz13fa Qz484 Qz481 Qz1401 Qzf2b.
Import Qz1403 Qz1bd6 Qz13ff Qzf30.
Import Qz1be3 Qz1919.
Import Qz1be6 Qz1be9 Qz126 Qz18fe Qz45e Qz2d4.
Import Qz461.
Import Qz1be5 Qz1bea Qz1bd9 Qz1bed Qz1b14.
Local Opaque guest_table guestAst evaluate dispatcher.
Open Scope N_scope.

Import Ast.
Import Qz3 Qz5 Qz1 Qz2bf Qz2a5 Qz2b8 Qz90 Qz9df Qzd89 Qz39b Qze5 Qz46 Qzdb Qzd8a Qzd8d Qz251 Qz2a3 Qz1bf Qz1c5 Qz7e Qz50.
Import Parameters.
Import Qzdef Qzd6b Qzd77 Qzde9 Qz17 Qz2f5 ProtectedGlobal Qz2b7 Qz162 Qz4b Qz1a3.
Import Qze5f Qz2d9.
Import Qz7f Qz1a8 Qz4fa Qzed3 Qz4f4 Qz4eb Qzdb Qz46.
Import Qzed4 Qzed6 Qzdff Qz1a2 Qz461 Qz31f Qzdf8 Qzdfe Qz45b Qz2ff Qz106 Qze2 Qz19d.
Import Qzed7 Qzed8 Qz2df Qz2b2 Qz1bf Qzed2 Qz10 Qzc Qz45f Qz51.
Import Qzede Qzedf Qzedb Qzedd.
Local Opaque guest_table guestAst evaluate dispatcher.
Import Qzf00 Qz50e.
Import Qzeda Qz4f8 Qzef9 Qz2b8 Qzedb ProtectedGlobal Qz2b2.
Import Qz1bda Qz1bdb Qz2d4 Qz2cd Qz4fa Qz484.
Import Qz7f Qz1a6 Qze5 Qz64 Qz126 Qz707 Qz124 Qz1c5 Qz1c2 Qz251 Qza8.
Import Qz1bde Qz63 Qz4e9 Qzf07 Qz125.
Import Qz3c.
Import Qz82e.

Import Qz410 Qzd91 Qz843 Qz1bdc Qz11f Qz46 Qz1a8.

Import Qz1bd4 Qzf32 Qz1bf5 Qz1bd6 Qz1be5 Qz1403 Qz13ce Qz13d2 Qz466.

Import Qz1bf6 Qz1bf7 Qz1bf8 Qz1bf4 Qz1bf1 Qz1bf3 Qz113c Qz5f Qz1b14 Qz1bed Qz13cb Qz13e9 Qzf96 Qz13e8 Qz13fd Qz13ff Qzef8.
Local Opaque guest_table guestAst evaluate dispatcher.

(* The MLOAD body is a stack pop, a memory charge, then a stack phrase; the charge needs the placed buffer and the arenas. *)
Lemma mload_body_rule {F}(s t:state 64 F) ev(P:state 64 F->Prop) r:
mapped s ->frame_record ev ->active_child s ev ->placed_frame_buffer s ev ->guest_arenas s ->
(forall x y,memory_globals y=memory_globals x ->P x ->P y) ->
(forall root site,calls_here site(strlit "stack_pop")[] ->preserves_invocation root s P site(strlit "stack_pop")[]) ->
(forall x args p ls rt o u,mapped x ->P x ->placed_frame_buffer x ev ->guest_arenas x ->
Qz7e.entry_call x(strlit "charge_with_memory")args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(o,u) ->finish_or_error o ->P u) ->
(forall x o z,mapped x ->P x ->evaluate(mload_after_charge,x)=(o,z) ->launch_flow o ->P z) ->
P s ->evaluate(function_body guestFn_op_mload,s)=(r,t) ->launch_flow r ->P t.
Proof.
intros M Fr V Buf Arena Same PopR ChR TailR Ps.
change(evaluate(DecCall(strlit "start")quad_shape(strlit "stack_pop")[]mload_after_pop,s)=(r,t) ->launch_flow r ->P t).
apply(binding_flow P Same).
intros b ls rt Enter;pose proof Enter as(vs & Args & Look & Tick).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ (proj1 M) stack_lookup Look)as ->.
set(node:=DecCall(strlit "start")quad_shape(strlit "stack_pop")[]mload_after_pop).
split.
- intros v u z o Pop End Flow.
assert(Pu:P u)by exact(PopR node node(conj eq_refl eq_refl)s _ ls rt _ u(reached_root _ _)Ps Enter Pop I).
lazymatch type of End with evaluate(_,?st)=_=>set(x:=st)in End end.
set(en:=set_locals ls(dec_clock s))in Pop.
destruct(active_frame_read en ev 16 M Fr V ltac:(lia) eq_refl)as(sp & Read).
destruct(stack_pop_frame en u ev sp v V Read Pop)as(G & _ & Cells).
assert(Gx:globals x=globals s)by exact G.
assert(Bx:placed_frame_buffer x ev).
{ unfold placed_frame_buffer,load_table in *;cbn zeta in *;rewrite Gx.
change(memory x)with(memory u);rewrite !Cells by(intro Eq;apply offset_equal in Eq;try reflexivity;discriminate);exact Buf. }
assert(Px:P x)by exact(Same u x eq_refl Pu).
assert(Mx:mapped x)by exact(mapped_preserved _ en u _ Pop M).
assert(Ax:guest_arenas x)by exact(globals_give_arenas s x(eq_sym Gx)Arena).
change(evaluate(Seq mload_charge mload_after_charge,x)=(o,z))in End.
rewrite(evaluate_eqn(Seq _ _))in End;cbn[evaluate_body]in End;rewrite fix_clock_evaluate in End.
assert(Charge:forall o' z',evaluate(mload_charge,x)=(o',z') ->launch_flow o' ->P z').
{ intros o' z';apply(discard_flow P Same).
intros b' ls' sh result u' Enter' Body Good;exact(ChR x _ b' ls' sh result u' Mx Px Bx Ax Enter' Body Good). }
destruct(evaluate(mload_charge,x))as[[res|]z']eqn:C in End.
+ injection End as <- <-;exact(Charge _ z' C Flow).
+ pose proof(Charge _ z' C I)as Pz;pose proof(mapped_preserved _ x z' _ C Mx)as Mz.
exact(TailR z' o z Mz Pz End Flow).
- intros ex u Pop;exact(PopR node node(conj eq_refl eq_refl)s _ ls rt _ u(reached_root _ _)Ps Enter Pop eq_refl).
Qed.

(* What a memory charge keeps: the startup stack, the expansion keys, high words above the scratch pointer and every heap word. *)
Lemma charge_facts {F}(x u:state 64 F) ev rec args p ls rt o:
mapped x ->frame_record ev ->startup_stack x ev rec ->placed_frame_buffer x ev ->guest_arenas x ->
Qz7e.entry_call x(strlit "charge_with_memory")args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(o,u) ->finish_or_error o ->
startup_stack u ev rec /\(forall k,List.In k expansion_global_keys ->FLOOKUP(globals u)k=FLOOKUP(globals x)k) /\
(forall top,FLOOKUP(globals x)(strlit "scratch_ptr")=Some(ValWord top) ->forall a,w2n top<=w2n a ->
a<>(ev+n2w 32)%w ->a<>(ev+n2w 40)%w ->a<>(ev+n2w 64)%w ->a<>(ev+n2w 184)%w ->memory u a=memory x a) /\
(forall a,w2n a+8<=scratchStart ->memory u a=memory x a).
Proof.
intros M Fr St Buf Arena Enter Run Flow.
destruct(charge_lookup_inputs x args p ls rt M Enter)as(-> & base & a & b & c & d & h & i & j & k & Base & Start & Size).
set(entry:=set_locals ls(dec_clock x))in Run.
destruct o as[[| | | |rv|tag ex|evt]|];try contradiction.
- pose proof St as(V & Cur & Empty & (b0 & h0 & cap & fp & top & _ & _ & _ & _ & _ & _ & _ & Sp & Fp & _ & Order & Before)).
pose proof Buf as(fp' & Fp' & Floor & Count & Fit);rewrite Fp in Fp';injection Fp' as <-.
destruct(charge_buffer_stack entry u rv ev rec base a b c d h i j k M Fr Buf St Arena Base Start Size Run)as(_ & _ & Su).
destruct(charge_low_debit entry u rv ev(load_table(memory x)ev 24)(load_table(memory x)ev 32)(load_table(memory x)ev 40)fp top base a b c d h i j k M Fr V Base Start Size
(load_cell_word _ _ _)(load_cell_word _ _ _)(load_cell_word _ _ _)Fp Sp Fit Order Count Before Floor Arena Run)as(_ & _ & _ & Keys & High & Low).
split;[exact Su|split;[exact Keys|split;[|exact Low]]].
intros top' Sp' addr A N32 N40 N64 N184;rewrite Sp in Sp';injection Sp' as <-;exact(High addr A N32 N40 N64 N184).
- change(tag=strlit "EvmErr")in Flow;subst tag.
pose proof(memory_charge_exception_unchanged entry u ex(proj1 M)Run)as E.
split;[exact(startup_stack_data x u ev rec E St)|split;[intros k0 _;rewrite(f_equal snd E:globals u=globals x);reflexivity|split]].
+ intros top _ addr _ _ _ _ _;rewrite(f_equal fst E:memory u=memory x);reflexivity.
+ intros addr _;rewrite(f_equal fst E:memory u=memory x);reflexivity.
Qed.

(* Frame slots of the active record are kept by a charge: they lie above the scratch pointer. *)
Lemma charge_slot {F}(x u:state 64 F)(ev rec top:word 64)(q:N):
frame_record ev ->w2n rec+104<=w2n ev ->w2n top<=w2n rec ->q<=232 ->q<>32 ->q<>40 ->q<>64 ->q<>184 ->
(forall a,w2n top<=w2n a ->a<>(ev+n2w 32)%w ->a<>(ev+n2w 40)%w ->a<>(ev+n2w 64)%w ->a<>(ev+n2w 184)%w ->memory u a=memory x a) ->
gas_cell u ev q=gas_cell x ev q.
Proof.
intros Fr Gap Tr Q N32 N40 N64 N184 Hu.
pose proof Fr as(Pf & Roof & _);change(scratchStart<=w2n ev)in Pf;change scratchEnd with 2965299200 in Roof.
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
unfold gas_cell;apply Hu;[rewrite Off by lia;lia|..];intro E;apply(f_equal(@w2n 64))in E;rewrite !Off in E by lia;lia.
Qed.

Lemma mload_cell_run {F}(e y:state 64 F) ev rec a v o:
mapped e ->frame_record ev ->w2n rec+104<=w2n ev ->kept_class ev rec a ->w2n rec<=w2n a ->a<>(ev+n2w 32)%w ->a<>(ev+n2w 40)%w ->
placed_frame_buffer e ev ->guest_arenas e ->cellP e ev rec a v ->
evaluate(function_body guestFn_op_mload,e)=(o,y) ->launch_flow o ->cellP y ev rec a v.
Proof.
intros M Fr Gap Cls Ra N32 N40 Buf Arena Live Run Flow.
refine(mload_body_rule e y ev _ o M Fr(proj1(proj1(proj1 Live)))Buf Arena(fun x z E=>cellP_data x z ev rec a v E)_ _ _ Live Run Flow).
- intros root site Here;exact(packet_stack_writer root e ev rec a v M Fr Gap Cls site(strlit "stack_pop")[] eq_refl Here).
- intros x args p ls rt o' u Mx(W & Ba & Old)Bx Ax En Ru Fl.
destruct(charge_facts x u ev rec args p ls rt o' Mx Fr(proj1 W)Bx Ax En Ru Fl)as(_ & _ & Hu & _).
pose proof(proj1(memory_charge_invocation x x u ev rec args p ls rt o' Mx Fr Gap(conj W(fun _ _=>eq_refl))Bx Ax En Ru Fl))as Wu.
pose proof(proj1(proj2 W))as(bb & cc & top & Bb & Cc & T & Tr & _).
assert(N64:a<>(ev+n2w 64)%w)by(apply(proj2 Cls);cbn;tauto).
assert(N184:a<>(ev+n2w 184)%w)by(apply(proj2 Cls);cbn;tauto).
assert(Ta:w2n top<=w2n a)by lia.
split;[exact Wu|split].
+ intros b0 c0 B0 C0;rewrite(charge_slot x u ev rec top 8 Fr Gap Tr ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia)(Hu top T))in B0.
rewrite(charge_slot x u ev rec top 232 Fr Gap Tr ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia)(Hu top T))in C0.
exact(Ba b0 c0 B0 C0).
+ rewrite(Hu top T a Ta N32 N40 N64 N184);exact Old.
- intros x o' z Mx L E Fl;exact(phrase_cell mload_after_charge x z ev rec 8 o' a v ltac:(vm_compute;reflexivity)Mx Fr Gap Cls L E Fl).
Qed.

Lemma mload_place_run {F}(e y:state 64 F) ev rec l o:
mapped e ->frame_record ev ->w2n rec+104<=w2n ev ->placed_frame_buffer e ev ->guest_arenas e ->placeP e ev rec l ->
evaluate(function_body guestFn_op_mload,e)=(o,y) ->launch_flow o ->placeP y ev rec l.
Proof.
intros M Fr Gap Buf Arena Live Run Flow.
refine(mload_body_rule e y ev _ o M Fr(proj1(proj1(proj1 Live)))Buf Arena(fun x z E=>placeP_data x z ev rec l E)_ _ _ Live Run Flow).
- intros root site Here;exact(placement_stack_writer root e ev rec l M Fr Gap site(strlit "stack_pop")[] eq_refl Here).
- intros x args p ls rt o' u Mx(W & Pl & L88)Bx Ax En Ru Fl.
destruct(charge_facts x u ev rec args p ls rt o' Mx Fr(proj1 W)Bx Ax En Ru Fl)as(_ & _ & Hu & _).
pose proof(proj1(memory_charge_invocation x x u ev rec args p ls rt o' Mx Fr Gap(conj W(fun _ _=>eq_refl))Bx Ax En Ru Fl))as Wu.
pose proof(proj1(proj2 W))as(bb & cc & top & Bb & Cc & T & Tr & _).
split;[exact Wu|split].
+ intros b0 c0 B0 C0;rewrite(charge_slot x u ev rec top 8 Fr Gap Tr ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia)(Hu top T))in B0.
rewrite(charge_slot x u ev rec top 232 Fr Gap Tr ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia)(Hu top T))in C0.
exact(Pl b0 c0 B0 C0).
+ rewrite(charge_slot x u ev rec top 88 Fr Gap Tr ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia)(Hu top T));exact L88.
- intros x o' z Mx(W & Pl & L88)E Fl.
assert(Ch:checked_effects(effect_function stack_effect 8)mload_after_charge=true)by(vm_compute;reflexivity).
split;[exact(executing_stack_phrase mload_after_charge x z ev rec 8 o' Ch Mx Fr(proj1 W)(proj1(proj2 W))(proj2(proj2 W))E Fl)|].
exact(stack_phrase_placement mload_after_charge x z ev rec l 8 o' Ch Mx Fr Gap W Pl L88 E Fl).
Qed.


(* nullary_cell / nullary_place with the leaf body given as a run, so callers can use facts about the dispatch state. *)
Theorem nullary_cell_run {F}(s t:state 64 F) ev rec(op:word 64) f body a:
(exists cost,dispatch_route op dispatcher=Some(cost,Some(nullary_leaf f))) ->
FLOOKUP guest_table f=Some([],(body,One)) ->
(forall o y,evaluate(body,set_locals FEMPTY(dec_clock(dispatch_entry s op)))=(o,y) ->launch_flow o ->cellP y ev rec a(memory s a)) ->
eval s frame_opcode_fetch=Some(ValWord op) ->
mapped s ->frame_record ev ->w2n rec+104<=w2n ev ->handler_outside ev rec a ->cellP s ev rec a(memory s a) ->
evaluate(frame_dispatch_call,s)=(None,t) ->memory t a=memory s a.
Proof.
intros(cost & R)Fn Keep Fetch M Fr Gap Hand Live Call.
set(en:=dispatch_entry s op).
assert(Action:forall z r,evaluate(dispatcher,en)=(r,z) ->finish_or_error r ->cellP z ev rec a(memory s a)).
{ intros z r Run Good.
pose proof(nullary_lookup _ _ Fn)as Lookup.
destruct(dispatch_route_sound _ _ _ R en eq_refl)as(_ & Eq & _);pose proof Run as LeafRun;rewrite Eq in LeafRun.
apply(nullary_catalog_dispatch en z _ _ _(fun x=>cellP x ev rec a(memory s a))r(ex_intro _ cost R)Lookup eq_refl M
(fun x y=>cellP_data x y ev rec a(memory s a)));[|exact Run|exact Good].
intros y o Body Flow;apply(Keep o y Body);destruct o;exact Flow ||contradiction. }
destruct(source_work_total statement_steps frame_dispatch_call s)as(kk & W).
destruct(frame_call_execution s t op kk(proj1 M)Fetch Call W)as(z & j & J & [(rv & Run & -> & _)|(exn & h & Run & Handler & H & _)]).
- exact(proj2(proj2(Action z _ Run Logic.I))).
- destruct(Action z _ Run eq_refl)as(Lz & _ & Az);pose proof(mapped_preserved _ en _ _ Run M)as Mz.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in * end.
destruct(caught_handler_body caught t exn(proj1 Mz)eq_refl Handler)as(err & ls & u & v & _ & Arg & Body & End).
set(entry:=set_locals ls(dec_clock caught))in *.
pose proof Lz as((Ev & Cur & Empty & _) & _ & _).
destruct(exception_frame_keys entry u ev rec err v [] eq_refl Mz Empty Ev Cur Fr Gap Arg Body)as(_ & Keep2).
rewrite(f_equal(@memory 64 _)End:memory t=memory u),(Keep2 a Hand);exact Az.
Qed.

Theorem nullary_place_run {F}(s t:state 64 F) ev rec l(op:word 64) f body:
(exists cost,dispatch_route op dispatcher=Some(cost,Some(nullary_leaf f))) ->
FLOOKUP guest_table f=Some([],(body,One)) ->
(forall o y,evaluate(body,set_locals FEMPTY(dec_clock(dispatch_entry s op)))=(o,y) ->launch_flow o ->placeP y ev rec l) ->
eval s frame_opcode_fetch=Some(ValWord op) ->
mapped s ->frame_record ev ->w2n rec+104<=w2n ev ->placeP s ev rec l ->
evaluate(frame_dispatch_call,s)=(None,t) ->placeP t ev rec l.
Proof.
intros(cost & R)Fn Keep Fetch M Fr Gap Live Call.
set(en:=dispatch_entry s op).
assert(Action:forall z r,evaluate(dispatcher,en)=(r,z) ->finish_or_error r ->placeP z ev rec l).
{ intros z r Run Good.
pose proof(nullary_lookup _ _ Fn)as Lookup.
destruct(dispatch_route_sound _ _ _ R en eq_refl)as(_ & Eq & _);pose proof Run as LeafRun;rewrite Eq in LeafRun.
apply(nullary_catalog_dispatch en z _ _ _(fun x=>placeP x ev rec l)r(ex_intro _ cost R)Lookup eq_refl M
(fun x y=>placeP_data x y ev rec l));[|exact Run|exact Good].
intros y o Body Flow;apply(Keep o y Body);destruct o;exact Flow ||contradiction. }
destruct(source_work_total statement_steps frame_dispatch_call s)as(kk & W).
destruct(frame_call_execution s t op kk(proj1 M)Fetch Call W)as(z & j & J & [(rv & Run & -> & _)|(exn & h & Run & Handler & H & _)]).
- exact(Action z _ Run Logic.I).
- destruct(Action z _ Run eq_refl)as(Lz & Pz & Lxz);pose proof(mapped_preserved _ en _ _ Run M)as Mz.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in * end.
destruct(caught_handler_body caught t exn(proj1 Mz)eq_refl Handler)as(err & ls & u & v & _ & Arg & Body & End).
set(entry:=set_locals ls(dec_clock caught))in *.
pose proof Lz as((Ev & Cur & Empty & _) & _ & _).
destruct(exception_frame_keys entry u ev rec err v [] eq_refl Mz Empty Ev Cur Fr Gap Arg Body)as(_ & Keep2).
pose proof(proj1(proj2 Fr))as Top;change(w2n ev+280<=2965299200)in Top.
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
assert(R32:w2n(rec+n2w 32)%w=w2n rec+32)by(apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
assert(Mem:memory t=memory u)by exact(f_equal(@memory 64 _)End).
assert(Fk:forall q,List.In q [8;88;232] ->memory u(ev+n2w q)%w=memory entry(ev+n2w q)%w).
{ intros q K;apply Keep2;split.
- intros i I E;apply(f_equal(@w2n 64))in E;destruct K as[<-|[<-|[<-|[]]]];destruct I as[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]];rewrite !Off in E by lia;lia.
- intro E;apply(f_equal(@w2n 64))in E;rewrite Off,R32 in E by(destruct K as[<-|[<-|[<-|[]]]];lia);destruct K as[<-|[<-|[<-|[]]]];lia. }
split;[exact(executing_stack_data u t ev rec(f_equal(@memory_globals _)End)(executing_stack_exception entry u ev rec err v Mz Fr Gap Lz Arg Body))|].
split.
+ intros b1 c1 Bb Cc;unfold gas_cell in Bb,Cc;rewrite Mem,Fk in Bb,Cc by(cbn;auto);exact(Pz b1 c1 Bb Cc).
+ unfold gas_cell;rewrite Mem,Fk by(cbn;auto);exact Lxz.
Qed.

(* The heap and the expansion keys across the MLOAD body. *)
Definition mload_keys:=map strlit["heap_ptr";"bs";"ts";"ev";"cur_cont";"evm_empty"].
Definition mload_low {F}(origin x:state 64 F)ev rec:=
startup_stack x ev rec /\(forall k,List.In k mload_keys ->FLOOKUP(globals x)k=FLOOKUP(globals origin)k) /\
forall a,w2n a+8<=scratchStart ->memory x a=memory origin a.
Lemma mload_low_data {F}(origin x y:state 64 F)ev rec:
memory_globals y=memory_globals x ->mload_low origin x ev rec ->mload_low origin y ev rec.
Proof.
intros D(St & Kx & W);split;[exact(startup_stack_data x y ev rec D St)|split].
- intros k In;rewrite(f_equal snd D:globals y=globals x);exact(Kx k In).
- intros a A;rewrite(f_equal fst D:memory y=memory x);exact(W a A).
Qed.
Lemma expansion_catalog_keys k:List.In k mload_keys ->List.In k catalog_leaf_keys.
Proof. intros I;cbn in I;repeat destruct I as[<-|I];try contradiction;vm_compute;tauto. Qed.
Lemma mload_expansion_keys k:List.In k mload_keys ->List.In k expansion_global_keys.
Proof. intros I;cbn in I;repeat destruct I as[<-|I];try contradiction;vm_compute;tauto. Qed.
Lemma low_stack_writer {F} root(st origin:state 64 F)ev rec:
mapped st ->frame_record ev ->forall site f args,stack_effect f=true ->calls_here site f args ->
preserves_invocation root st(fun x=>mload_low origin x ev rec)site f args.
Proof.
intros M Fr site f args Ch Here x p ls rt o u Visit(Sx & Kx & Wx)Enter Body Flow.
destruct(stack_call_catalog_observation root st x ev rec M Fr site f args Ch Here x p ls rt o u Visit
(conj Sx(conj(fun _ _=>eq_refl)(fun _ _=>eq_refl)))Enter Body Flow)as(Su & Ku & Wu).
exact(conj Su(conj(fun k I=>eq_trans(Ku k(expansion_catalog_keys k I))(Kx k I))(fun a A=>eq_trans(Wu a A)(Wx a A)))).
Qed.
Lemma mload_low_run {F}(origin e y:state 64 F) ev rec o:
mapped e ->frame_record ev ->placed_frame_buffer e ev ->guest_arenas e ->mload_low origin e ev rec ->
evaluate(function_body guestFn_op_mload,e)=(o,y) ->launch_flow o ->mload_low origin y ev rec.
Proof.
intros M Fr Buf Arena Live Run Flow.
set(P:=fun x=>mload_low origin x ev rec).
assert(T2:forall x z,memory_globals z=memory_globals x ->P x ->P z)by(intros x z E;exact(mload_low_data origin x z ev rec E)).
assert(T4:forall x z,memory_globals z=memory_globals x ->memaddrs z=memaddrs x ->be z=be x ->P x ->P z)by(intros x z E _ _;exact(T2 x z E)).
refine(mload_body_rule e y ev P o M Fr(proj1(proj1 Live))Buf Arena T2 _ _ _ Live Run Flow).
- intros root site Here;exact(low_stack_writer root e origin ev rec M Fr site(strlit "stack_pop")[] eq_refl Here).
- intros x args p ls rt o' u Mx(Sx & Kx & Wx)Bx Ax En Ru Fl.
destruct(charge_facts x u ev rec args p ls rt o' Mx Fr Sx Bx Ax En Ru Fl)as(Su & Ku & _ & Lu).
exact(conj Su(conj(fun k I=>eq_trans(Ku k(mload_expansion_keys k I))(Kx k I))(fun a A=>eq_trans(Lu a A)(Wx a A)))).
- intros x o' z Mx L E Fl.
assert(Ch:checked_effects(effect_function stack_effect 8)mload_after_charge=true)by(vm_compute;reflexivity).
exact(checked_effects_sound mload_after_charge x P T4 _(checked_function_invocation _ _ P T4 stack_effect(low_stack_writer mload_after_charge x origin ev rec Mx Fr)Mx 8)Mx _ Ch x o' z(reached_root _ _)L E Fl).
Qed.

Lemma mload_route:(exists c,dispatch_route(n2w 81)dispatcher=Some(c,Some(nullary_leaf(strlit "op_mload")))) /\
FLOOKUP guest_table(strlit "op_mload")=Some([],(function_body guestFn_op_mload,One)).
Proof. split;[vm_compute;eexists;reflexivity|vm_compute;reflexivity]. Qed.

Theorem mload_dispatch_cell {F}(s t:state 64 F) ev rec a:
eval s frame_opcode_fetch=Some(ValWord(n2w 81)) ->mapped s ->frame_record ev ->w2n rec+104<=w2n ev ->
kept_class ev rec a ->handler_outside ev rec a ->w2n rec<=w2n a ->a<>(ev+n2w 32)%w ->a<>(ev+n2w 40)%w ->
placed_frame_buffer s ev ->guest_arenas s ->cellP s ev rec a(memory s a) ->evaluate(frame_dispatch_call,s)=(None,t) ->memory t a=memory s a.
Proof.
intros Fetch M Fr Gap Cls Hand Ra N32 N40 Buf Arena Live Call.
destruct mload_route as(Route & Fn).
apply(nullary_cell_run s t ev rec(n2w 81)_ _ a Route Fn);[|exact Fetch|exact M|exact Fr|exact Gap|exact Hand|exact Live|exact Call].
intros o y Body Flow;exact(mload_cell_run (set_locals FEMPTY(dec_clock(dispatch_entry s(n2w 81)))) y ev rec a(memory s a)o M Fr Gap Cls Ra N32 N40 Buf Arena Live Body Flow).
Qed.

Theorem mload_dispatch_place {F}(s t:state 64 F) ev rec l:
eval s frame_opcode_fetch=Some(ValWord(n2w 81)) ->mapped s ->frame_record ev ->w2n rec+104<=w2n ev ->
placed_frame_buffer s ev ->guest_arenas s ->placeP s ev rec l ->evaluate(frame_dispatch_call,s)=(None,t) ->placeP t ev rec l.
Proof.
intros Fetch M Fr Gap Buf Arena Live Call.
destruct mload_route as(Route & Fn).
apply(nullary_place_run s t ev rec l(n2w 81)_ _ Route Fn);[|exact Fetch|exact M|exact Fr|exact Gap|exact Live|exact Call].
intros o y Body Flow;exact(mload_place_run (set_locals FEMPTY(dec_clock(dispatch_entry s(n2w 81)))) y ev rec l o M Fr Gap Buf Arena Live Body Flow).
Qed.

Theorem mload_low_dispatch {F}(s t:state 64 F) ev rec:
eval s frame_opcode_fetch=Some(ValWord(n2w 81)) ->mapped s ->frame_record ev ->scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->
startup_stack s ev rec ->placed_frame_buffer s ev ->guest_arenas s ->evaluate(frame_dispatch_call,s)=(None,t) ->
startup_stack t ev rec /\(forall k,List.In k[strlit "heap_ptr";strlit "bs";strlit "ts"] ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) /\
forall a,w2n a+8<=scratchStart ->memory t a=memory s a.
Proof.
intros Fetch M Fr Low Gap St Buf Arena Call;set(en:=dispatch_entry s(n2w 81))in *.
assert(Transfer:forall z r,evaluate(dispatcher,en)=(r,z) ->finish_or_error r ->mload_low s z ev rec).
{ intros z r Run Good;destruct mload_route as(Route & Fn).
apply(nullary_catalog_dispatch en z _ _ _(fun x=>mload_low s x ev rec)r Route(nullary_lookup _ _ Fn)eq_refl M(fun x y=>mload_low_data s x y ev rec));[|exact Run|exact Good].
intros y o Body Flow;apply(mload_low_run s (set_locals FEMPTY(dec_clock(dispatch_entry s(n2w 81)))) y ev rec o M Fr Buf Arena(conj St(conj(fun _ _=>eq_refl)(fun _ _=>eq_refl)))Body);destruct o;exact Flow ||contradiction. }
assert(Ex:forall k,List.In k[strlit "heap_ptr";strlit "bs";strlit "ts"] ->List.In k mload_keys)
by(intros k I;destruct I as[<-|[<-|[<-|[]]]];vm_compute;tauto).
assert(Op:forall k,List.In k[strlit "heap_ptr";strlit "bs";strlit "ts"] ->List.In k catalog_opcode_keys)
by(intros k I;destruct I as[<-|[<-|[<-|[]]]];vm_compute;tauto).
destruct(source_work_total statement_steps frame_dispatch_call s)as(kk & W).
destruct(frame_call_execution s t _ kk(proj1 M)Fetch Call W)as(z & j & J & [(rv & Run & -> & _)|(exn & h & Run & Handler & H & _)]).
- destruct(Transfer z _ Run Logic.I)as(S & K0 & Words);split;[exact(startup_stack_data z _ ev rec eq_refl S)|split;[intros key I;exact(K0 key(Ex key I))|exact Words]].
- destruct(Transfer z _ Run eq_refl)as((Ez & Cz & Bz & Sz) & Keys & Words).
pose proof(mapped_preserved _ en _ _ Run M)as Mz.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in * end.
destruct(caught_handler_body caught t exn(proj1 Mz)eq_refl Handler)as(err & ls & u & v & _ & Arg & Body & End).
set(entry:=set_locals ls(dec_clock caught))in *.
pose proof(exception_stack_placement entry u ev rec err v Mz Bz Ez Fr Cz Gap Sz Arg Body)as Su.
destruct(exception_catalog_footprint entry u ev rec err v Mz Bz Ez Fr Cz Low Gap Arg Body)as(Ku & Wu).
split;[apply(startup_stack_data u t ev rec(f_equal(@memory_globals F)End));exact Su|split].
+ intros key I;rewrite(f_equal(fun x=>FLOOKUP(globals x)key)End:FLOOKUP(globals t)key=FLOOKUP(globals u)key).
exact(eq_trans(Ku key(Op key I))(Keys key(Ex key I))).
+ intros a Small;rewrite(f_equal(fun x=>memory x a)End:memory t a=memory u a).
exact(eq_trans(Wu a ltac:(lia))(Words a Small)).
Qed.


Import Qzd63.
Import Qz9ff.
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
Import Qzc2f.
Import Qzd5e Qzc30 Qz9fd Qzced Qzcda Qzd5f Qzd54 Qzd57.
Import Qzc2d Qzd60 Qz5c4 Qz9f7.
Import Qzd6c Qzd6b Qzdf9 Qz9ec Qza4 Qz9f2.
Import Qz1915.
Import Qz1bac Qzf0b Qz1bf9 Qz18bb Qzdea Qzd66 Qz889 Qz6b3 Qz1bfd.
Import Qz1be6 Qz1be3 Qz1bf6 Qz1b10 Qz1b17 Qz1b08 Qz1b09 Qz1b0f Qz1b06 Qz1b0a Qz67b Qz1b03 Qz1b90 Qz1b19 Qz13d6 Qz13a3.
Import Qz1bfe.
Local Opaque guest_table guestAst evaluate dispatcher.

(* active_cells_reserved with the cell premise narrowed to the cells its proof uses (ev+136 and the active frame below ev). *)
Theorem active_cells_narrow {F}(a out:state 64 F) root stack ev rec tail l bs tx msg fence first:
nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l a ->
(forall owns,runtime_tables_owning a bs tx msg fence first owns ->runtime_tables_owning out bs tx msg fence first owns) ->
observed_equal a out ev rec ->
(forall x,(w2n x=w2n ev+136 \/(w2n rec+104<=w2n x /\w2n x+8<=w2n ev)) ->scratchStart<=w2n x ->kept_class ev rec x ->x<>(ev+n2w 0)%w ->handler_outside ev rec x ->
bank_apart a ev x ->memory out x=memory a x) ->
reserved_chain a bs tx msg fence first((ev,rec)::tail) ->reserved_chain out bs tx msg fence first((ev,rec)::tail).
Proof.
intros N Live Tables Obs Cells(owns & Rt & Res).
destruct(nested_frame_geometry _ _ _ N)as((Fe & Gap & _) & _).
pose proof Live as(Sx & Ps & Pl & L88).
pose proof(executing_stack_floor a ev rec Sx)as Low.
pose proof Fe as(Pf & Roof & _);change scratchEnd with 2965299200 in Roof;change(scratchStart<=w2n ev)in Pf.
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
assert(R32:w2n(rec+n2w 32)%w=w2n rec+32)by(apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
pose proof(proj1 Ps)as(tab & keys & nodes & ord & tcap & size & stride & T136 & _ &(O1 & O2 & O3 & O4 & O5) & _ & Rord & G & _).
pose proof(G l L88)as Tl.
pose proof Sx as((Ev & Cur & Empty & Placed) & _ & _).
pose proof Placed as(b0 & h0 & c0 & fp & top & B & Hh & C & Size & Limit & Floor & Fit & _).
assert(KeepA:forall x,(x=(ev+n2w 136)%w \/exists i,List.In i[32;40;48;80] /\x=(tab+n2w i)%w) ->memory out x=memory a x).
{ intros x X.
assert(W:(w2n x=w2n ev+136) \/(w2n rec+104<=w2n x /\w2n x+8<=w2n tab+88)).
{ destruct X as[->|(i & I & ->)];[left;apply Off;lia|right;rewrite frame_slot_offset by(cbn in I;change(dimword 64)with 18446744073709551616;intuition nia);cbn in I;intuition nia]. }
assert(Ne:forall i,List.In i[0;8;16;64;72;104;120;128;160;184;192;232] ->x<>(ev+n2w i)%w).
{ intros i I E;subst x;rewrite Off in W by(cbn in I;intuition lia);cbn in I;intuition lia. }
apply Cells.
- destruct W as[W|W];[left;exact W|right;split;nia].
- destruct W;nia.
- split;[right;destruct W;nia|intros i I;apply Ne;cbn in I|-*;intuition].
- apply Ne;cbn;tauto.
- split;[intros i I;apply Ne;cbn in I|-*;intuition|intro E;subst x;rewrite R32 in W;nia].
- intros base cap Bb Cb;rewrite B in Bb;injection Bb as <-;rewrite C in Cb;injection Cb as <-.
destruct W as[W|W];[right;lia|destruct(Pl b0 c0 B C)as[P1|P1];[left;nia|right;nia]]. }
exists owns;split;[exact(Tables owns Rt)|].
intros p r[E|I]b len Seg.
- injection E as E1 E2;subst p r.
apply(Res ev rec(or_introl eq_refl)b len);apply(relocated_back_five a out ev tab b len T136);[|intros i Ii|exact Seg].
+ apply KeepA;left;reflexivity.
+ apply KeepA;right;exists i;auto.
- destruct(nested_records_above _ _ _ _ _ N p r I)as(Above & Fr).
pose proof Ps as(_ & Tl2 & _).
pose proof(full_pair a p r(Tl2 p r I))as(tab' & ok & on & oo & oc & size' & stride' & Q136 & _ & Order' & _ & Rb' & _).
pose proof Order' as(Q1 & Q2 & Q3 & Q4 & Q5).
pose proof Fr as(_ & Roof' & _);change scratchEnd with 2965299200 in Roof'.
assert(KH:forall x,w2n ev+280<=w2n x ->memory out x=memory a x)by(intros x X;apply Obs;split;[right;exact X|intro Ex;subst x;rewrite R32 in X;lia]).
apply(Res p r(or_intror I)b len);apply(relocated_back_five a out p tab' b len Q136);[|intros i Ii|exact Seg].
+ apply KH;rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia.
+ apply KH;rewrite frame_slot_offset by(cbn in Ii;change(dimword 64)with 18446744073709551616;intuition lia);lia.
Qed.

(* Runtime tables when every heap word below the heap pointer is kept. *)
Lemma mload_runtime {F}(s t:state 64 F)bs tx msg fence first owns:
runtime_tables_owning s bs tx msg fence first owns ->
FLOOKUP(globals t)(strlit "heap_ptr")=FLOOKUP(globals s)(strlit "heap_ptr") ->
FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") ->FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts") ->
memaddrs t=memaddrs s ->be t=be s ->
(forall row,List.In row(block_rows++[account_index_table]) ->gas_cell t bs(record_offset row)=gas_cell s bs(record_offset row)) ->
(forall hp,heap_ptr_at s hp ->forall addr,w2n addr+8<=w2n hp ->memory t addr=memory s addr) ->
runtime_tables_owning t bs tx msg fence first owns.
Proof.
intros Ro Kh Kb Kt Dom Byte Fields W0.
destruct Ro as(hp & old & fresh & warm & Ptr & Al & Limit & BsFit & TxFit & Floor & Top & First & Bs & Ts & Block & Tx & Warm & Gr & Unique & Bounds).
pose proof(W0 hp Ptr)as W.
exists hp,old,fresh,warm;split;[unfold heap_ptr_at in *;now rewrite Kh|].
split;[exact Al|split;[exact Limit|split;[exact BsFit|split;[exact TxFit|split;[exact Floor|split;[exact Top|split;[exact First|]]]]]]].
split;[rewrite Kb;exact Bs|split;[rewrite Kt;exact Ts|]].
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
pose proof Ready as(Base & Width & Wide & Rep).
destruct(reusable_table_contents_segments s hp _ _ _ _ Rep Base Wide b len Seg)as(Lo' & Pos & End').
apply W;unfold contained_word in *;lia.
Qed.

Theorem mload_xinv(a out:state 64 HostMemory.HostMemory) root stack ev rec tail l bs tx msg fence first:
eval a frame_opcode_fetch=Some(ValWord(n2w 81)) ->mapped a ->nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l a ->
reserved_chain a bs tx msg fence first((ev,rec)::tail) ->placed_frame_buffer a ev ->guest_arenas a ->evaluate(frame_dispatch_call,a)=(None,out) ->xinv ev rec tail l out.
Proof.
intros Fetch M N Live C Buf Arena Call.
destruct(nested_frame_geometry _ _ _ N)as((Fe & Gap & _) & _).
pose proof Live as(Sx & Ps & Pl & L88).
pose proof(executing_stack_floor a ev rec Sx)as Low.
pose proof C as(owns & Rt & Res).
pose proof Rt as(hp & old & fresh & warm & Hp & Al & Hi & BT & TF & FM & MF & FH & Bs & _).
change(w2n heap_limit)with scratchStart in Hi.
assert(Lb:w2n bs+80<=scratchStart)by lia.
destruct(mload_dispatch_place a out ev rec l Fetch M Fe Gap Buf Arena(conj Sx(conj Pl L88))Call)as(Wo & Plo & L88o).
split;[exact Wo|split;[|exact(conj Plo L88o)]].
pose proof Ps as(Act & Tl & _).
destruct(mload_low_dispatch a out ev rec Fetch M Fe Low Gap(proj1 Sx)Buf Arena Call)as(_ & Keys & Wint).
pose proof(proj2(mload_dispatch_bank a out ev rec Fetch M Fe Gap Sx Buf Arena Call))as Obs.
pose proof Sx as((Ev & Cur & Empty & St) & Bank & Rx).
pose proof St as(base & sp & cap & fp & top & B0 & S & C0 & Size & Limit & Lw & Fitb & Hpt & Lo & Floor & Ordered & Top).
pose proof Fe as(Pf & Roof & _);change scratchEnd with 2965299200 in Roof;change(scratchStart<=w2n ev)in Pf.
assert(R32:w2n(rec+n2w 32)%w=w2n rec+32)by(apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
assert(Ba:forall x,(w2n x+8<=w2n base \/w2n base+32*w2n cap<=w2n x) ->bank_apart a ev x).
{ intros x X b c Bb Cc;rewrite B0 in Bb;injection Bb as <-;rewrite C0 in Cc;injection Cc as <-;exact X. }
assert(Seg:forall p r b len,List.In(p,r)((ev,rec)::tail) ->relocated_segment a p b len ->forall x,contained_word b len x ->
w2n bs+72<=w2n x /\w2n x+8<=scratchStart).
{ intros p r b len I Rs x Cw.
destruct(Res p r I b len Rs)as(_ & Mb).
assert(Pp:pair_packet a p r)by(destruct I as[E|I];[injection E as <- <-;exact(full_pair a ev rec Act)|exact(full_pair a p r(Tl p r I))]).
destruct(reserved_allocated a p r b len x Pp Rs Cw)as(h & H & Lo2 & Hb).
unfold heap_ptr_at in Hp;rewrite Hp in H;injection H as <-.
unfold contained_word in Cw;split;lia. }
apply(packet_state_precise a out root stack ev rec tail hp N Ps Hp).
- exact(proj1(evaluate_invariants _ _ _ _ Call)).
- intros low(h & H & Bd);exists h;rewrite(Keys(strlit "heap_ptr")ltac:(vm_compute;tauto));exact(conj H Bd).
- intros x A.
destruct(active_cell_shape_hp a ev rec hp x(full_pair a ev rec Act)Fe Hp A)as[X|X].
+ destruct(packet_heap_reserved a ev rec hp x(full_pair a ev rec Act)Fe Hp A X)as(b & len & Rs & Cw).
destruct(Seg ev rec b len(or_introl eq_refl)Rs x Cw)as(S1 & S2);exact(Wint x S2).
+ pose proof(bank_misses_packet a ev rec base(w2n cap)hp(full_pair a ev rec Act)Fe Hp Lw Fitb
ltac:(destruct(Pl base cap B0 C0)as[P|P];[left;intros l' L';rewrite L88 in L';injection L' as <-;exact P|right;exact P])x A)as Bm.
destruct(anc_active_cell ev rec x Fe Low Gap X)as(Cls & Hd & Sa).
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
assert(Ra:w2n rec<=w2n x /\x<>(ev+n2w 32)%w /\x<>(ev+n2w 40)%w).
{ destruct X as[X|[->| ->]];(split;[|split;intro E;apply(f_equal(@w2n 64))in E;rewrite !Off in E by lia;lia]);rewrite ?Off by lia;lia. }
exact(mload_dispatch_cell a out ev rec x Fetch M Fe Gap Cls Hd(proj1 Ra)(proj1(proj2 Ra))(proj2(proj2 Ra))Buf Arena(conj Sx(conj(Ba x Bm)eq_refl))Call).
- intros x A;apply Obs;split;[right;exact A|intro E;subst x;rewrite R32 in A;lia].
- intros p q b len In Rs x Cw.
destruct(Seg p q b len(or_intror In)Rs x Cw)as(S1 & S2);exact(Wint x S2).
Qed.

Theorem mload_reserved(a out:state 64 HostMemory.HostMemory) root stack ev rec tail l bs tx msg fence first:
eval a frame_opcode_fetch=Some(ValWord(n2w 81)) ->mapped a ->nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l a ->
placed_frame_buffer a ev ->guest_arenas a ->evaluate(frame_dispatch_call,a)=(None,out) ->
reserved_chain a bs tx msg fence first((ev,rec)::tail) ->reserved_chain out bs tx msg fence first((ev,rec)::tail).
Proof.
intros Fetch M N Live Buf Arena Call C.
destruct(nested_frame_geometry _ _ _ N)as((Fe & Gap & _) & _).
pose proof Live as(Sx & _ & _ & _).
pose proof(executing_stack_floor a ev rec Sx)as Low.
pose proof C as(owns0 & Rt0 & _).
pose proof Rt0 as(hp0 & _ & _ & _ & Hp0 & _ & Hi0 & BT & TF & FM & MF & FH & Bs & _).
change(w2n heap_limit)with scratchStart in Hi0.
assert(Lb:w2n bs+80<=scratchStart)by lia.
destruct(mload_low_dispatch a out ev rec Fetch M Fe Low Gap(proj1 Sx)Buf Arena Call)as(_ & Keys & Wint).
destruct(evaluate_invariants _ _ _ _ Call)as(Dom & _ & Be & _).
pose proof Sx as((Ev & Cur & Empty & St) & _ & _).
pose proof St as(base & sp & cap & fp & top & B0 & S & C0 & Size & Limit & Lw & Fitb & _).
assert(Bnd:w2n bs+80<dimword 64)by(pose proof(w2n_lt heap_limit)as Hl;change(w2n heap_limit)with scratchStart in Hl;lia).
apply(active_cells_narrow a out root stack ev rec tail l bs tx msg fence first N Live).
- intros owns Ro.
apply(mload_runtime a out bs tx msg fence first owns Ro);
[apply Keys;vm_compute;tauto|apply Keys;vm_compute;tauto|apply Keys;vm_compute;tauto|exact Dom|exact Be| |].
+ intros row In;unfold gas_cell.
assert(Range:record_offset row<=48 \/record_offset row=72)by(apply in_app_or in In as[Old|[<-|[]]];[pose proof(planned_offsets 56 block_rows eq_refl row Old);left;lia|right;reflexivity]).
assert(Wx:w2n(bs+n2w(record_offset row))%w=w2n bs+record_offset row)by(apply frame_slot_offset;lia).
set(x:=(bs+n2w(record_offset row))%w)in *.
assert(X8:w2n x+8<=scratchStart)by lia.
exact(Wint x X8).
+ intros hp Hp addr A2.
pose proof Ro as(h & _ & _ & _ & H & _ & Hi & _);change(w2n heap_limit)with scratchStart in Hi.
unfold heap_ptr_at in Hp,H;rewrite H in Hp;injection Hp as <-.
assert(X8:w2n addr+8<=scratchStart)by lia.
exact(Wint addr X8).
- exact(proj2(mload_dispatch_bank a out ev rec Fetch M Fe Gap Sx Buf Arena Call)).
- intros x Wx Sa Cls Ne0 Hand Ba.
pose proof Fe as(Pf & Roof & _);change scratchEnd with 2965299200 in Roof;change(scratchStart<=w2n ev)in Pf.
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
assert(Ra:w2n rec<=w2n x /\x<>(ev+n2w 32)%w /\x<>(ev+n2w 40)%w).
{ destruct Wx as[Wx|Wx];(split;[lia|split;intro E;apply(f_equal(@w2n 64))in E;rewrite Off in E by lia;lia]). }
exact(mload_dispatch_cell a out ev rec x Fetch M Fe Gap Cls Hand(proj1 Ra)(proj1(proj2 Ra))(proj2(proj2 Ra))Buf Arena(conj Sx(conj Ba eq_refl))Call).
- exact C.
Qed.
End Qz1bff.
