From Candidate Require Import ProofBatch0000 ProofBatch0014 ProofBatch0018 ProofBatch0045 ProofBatch0015 ProofBatch0004 ProofBatch0009 ProofBatch0056 ProofBatch0025 ProofBatch0006 ProofBatch0005 ProofBatch0011 ProofBatch0007 ProofBatch0012 ProofBatch0022 ProofBatch0031 ProofBatch0036 ProofBatch0042 ProofBatch0023 ProofBatch0027 ProofBatch0046 ProofBatch0043 ProofBatch0035 ProofBatch0024 ProofBatch0001 ProofBatch0003 ProofBatch0008 ProofBatch0028 ProofBatch0034 ProofBatch0016 ProofBatch0029 ProofBatch0054 ProofBatch0030 ProofBatch0019 ProofBatch0055 ProofBatch0013 ProofBatch0037 ProofBatch0038 ProofBatch0053 ProofBatch0047 ProofBatch0049 ProofBatch0026 ProofBatch0033 ProofBatch0039 ProofBatch0050 ProofBatch0040 ProofBatch0052 ProofBatch0021 ProofBatch0051 ProofBatch0044 ProofBatch0048 ProofBatch0041 ProofBatch0020 ProofBatch0010.
From Galette Require Base Classical.
From Galette.HOL.src.n_bit Require words alignment.
From Galette.HOL.src.n_bit.words Require lemmas.
From Galette.HOL.src.list.src Require list.
From Galette.HOL.src.finite_maps Require finite_map alist.
From Galette.HOL.src.string Require string.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.cakeml.pancake Require panLang.
From Galette.cakeml.pancake.semantics Require panSem panProps.
From Galette.cakeml.compiler.encoders.asm Require asm.
From InitE.Guest Require Ast.
From InitE.InitE Require SourceSemantics Parameters.
From Galette.HOL.src.list.src.list Require extra.
From Galette.cakeml.semantics.ffi Require ffi.

Module Qzf00.
Import Base Classical.
Import words alignment.
Import lemmas.
Import list.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import SourceSemantics Parameters.
Import Qzf Qz1d0 Qz255 Qz1dd Qz256 Qz257 Qz248 Qz954 Qz1e3 Qz96 Qz12c Qz136 Qz955 Qz956 Qz957 Qzef6 Qz958 Qzef9 Qzefa Qzefb Qzefc Qzeff Qzb Qz327.
Open Scope N_scope.
Local Opaque evaluate guest_table.
(* Frame-neutral fragments keep the marked placement. The residual obligation now covers the
   marked cells and excludes the two saved-mark stores Store(cur_cont+48|56), which occur only in
   start_child and establish the marks. *)
Definition mark_store(p:prog 64):bool:=match p with
| panLang.Store(Op asm.Add[Var Global c;panLang.Const k])_=>bool_decide(c=strlit "cur_cont") && (bool_decide(k=n2w 48) || bool_decide(k=n2w 56))
| _=>false end.
Example neutral_no_mark_store:forallb(excluded_entry mark_store neutral)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Definition residual_marked {F} root(start:state 64 F):=
(forall dst_e val_e u dst v rec ev,reached root start(panLang.Store dst_e val_e)u ->full_site dst_e val_e=false ->
mark_store(panLang.Store dst_e val_e)=false ->
FLOOKUP(globals u)(strlit "ev")=Some(ValWord ev) ->FLOOKUP(globals u)(strlit "cur_cont")=Some(ValWord rec) ->
frame_record ev ->w2n rec+104<=w2n ev ->eval u dst_e=Some(ValWord dst) ->eval u val_e=Some v ->
forall a,marked_cells rec ev a ->misses_words a dst(flatten v)) /\
(forall dst_e val_e u dst rec ev,reached root start(StoreByte dst_e val_e)u ->
FLOOKUP(globals u)(strlit "ev")=Some(ValWord ev) ->FLOOKUP(globals u)(strlit "cur_cont")=Some(ValWord rec) ->
frame_record ev ->w2n rec+104<=w2n ev ->eval u dst_e=Some(ValWord dst) ->forall a,marked_cells rec ev a ->a<>byte_align dst).
Lemma marked_full_site_misses {F}(u:state 64 F) dst_e val_e(rec ev dst:word 64) v(a:word 64):
good_locals size_good u ->empty_shaped u ->full_site dst_e val_e=true ->FLOOKUP(globals u)(strlit "ev")=Some(ValWord ev) ->
frame_record ev ->w2n rec+104<=w2n ev ->eval u dst_e=Some(ValWord dst) ->eval u val_e=Some v ->
(w2n a<w2n ev \/w2n ev+280<=w2n a) ->misses_words a dst(flatten v).
Proof.
unfold full_site;destruct(ev_offset dst_e)as[k|]eqn:O;[|discriminate];destruct(full_bound val_e)as[n|]eqn:Nb;[|discriminate].
intros W Em G Ev R B D V Where;apply N.leb_le in G.
rewrite(ev_offset_eval u dst_e k ev dst O Ev D).
pose proof(full_bound_length u val_e n v W Em Nb V)as Len.
apply(frame_words_miss ev a(w2n k)_ R);[lia|exact Where].
Qed.
Theorem marked_prog_placement {F} root(start s t:state 64 F) p r base oev ocont rec ev:
code start=guest_table ->checked_writes root=true ->reached root start p s ->
frame_neutral p=true ->decls_good size_good p=true ->excludes_site mark_store neutral p=true ->
good_locals size_good s ->empty_shaped s ->
marked_placement s base oev ocont rec ev ->residual_marked root start ->
evaluate(p,s)=(r,t) ->marked_placement t base oev ocont rec ev /\(forall a,marked_cells rec ev a ->memory t a=memory s a).
Proof.
intros C Qr At Fn Dg Xm Gl Em Placed(Res & Resb)Run.
destruct neutral_frame_globals as(Gev & Gcc);apply Bool.andb_true_iff in Fn as(Kev & Kcc).
pose proof(path_code _ _ C _ _ At)as Cs.
pose proof Placed as(Ev & Cc & Chain & _);destruct(framed_top s base rec ev(marked_framed s base rec ev Chain))as(B & R).
assert(Glob:forall q u,reached p s q u ->FLOOKUP(globals u)(strlit "ev")=Some(ValWord ev) /\FLOOKUP(globals u)(strlit "cur_cont")=Some(ValWord rec)).
{ intros q u Path;split;[rewrite(proj2(reached_keeps_key(strlit "ev")neutral Gev p s q u Cs Kev Path));exact Ev|
rewrite(proj2(reached_keeps_key(strlit "cur_cont")neutral Gcc p s q u Cs Kcc Path));exact Cc]. }
assert(Keep:forall a,marked_cells rec ev a ->memory t a=memory s a).
{ intros a Cell;refine(clocked_run_cell p s a 0 Cs _(p,s)(reached_root _ _)(reached_checked _ _ _ _ C Qr At)_ _ Run(N.le_0_l _)).
split.
+ intros e value u dst v Path _ D V;destruct(Glob _ _ Path)as(Eu & Cu).
destruct(full_site e value)eqn:G.
* destruct Em as(w & Gw & Sw).
assert(Es:empty_shaped u).
{ destruct(reached_global_shape p s _ u _ _ Path Gw)as(x & Gx & Sx);exists x;split;[exact Gx|congruence]. }
exact(marked_full_site_misses u e value rec ev dst v a(proj1(reached_good_locals size_good guest_sizes_good p s _ u Cs Dg Gl Path))
Es G Eu R B D V(marked_cells_outside rec ev a B Cell)).
* pose proof(excluded_reach mark_store neutral neutral_no_mark_store p s _ u Cs Xm Path)as NoMark.
exact(Res e value u dst v rec ev(reached_trans _ _ _ _ _ _ At Path)G NoMark Eu Cu R B D V a Cell).
+ intros e value u dst Path _ D;destruct(Glob _ _ Path)as(Eu & Cu).
exact(Resb e value u dst rec ev(reached_trans _ _ _ _ _ _ At Path)Eu Cu R B D a Cell). }
split;[|exact Keep].
apply(marked_placement_keep s t base oev ocont rec ev Placed Keep).
- exact(run_keeps_key(strlit "ev")neutral Gev(p,s)Cs Kev _ _ Run).
- exact(run_keeps_key(strlit "cur_cont")neutral Gcc(p,s)Cs Kcc _ _ Run).
Qed.
(* finish_child pop on the marked stack: the parent becomes current, and the popped record's
   saved marks are bounded by the parent's record. *)
Theorem marked_finish_pop {F}(u u1 u2:state 64 F) base oev ocont rec ev parent k:
marked_placement u base oev ocont rec ev ->has_word u(strlit "rec")rec ->has_word u(strlit "parent")parent ->
gas_cell u rec 0=panSem.Word parent ->gas_cell u rec 16=panSem.Word k ->k<>n2w 0 ->
evaluate(finish_pop_ev,u)=(None,u1) ->evaluate(finish_pop_cont,u1)=(None,u2) ->
exists prev m48 m56,marked_placement u2 base oev ocont prev parent /\w2n ev+280<=w2n prev /\
gas_cell u rec 48=panSem.Word m48 /\gas_cell u rec 56=panSem.Word m56 /\w2n m56<=w2n m48 /\w2n m48<=w2n prev /\scratchStart<=w2n m56 /\
memory u2=memory u.
Proof.
intros(Ev & Cc & Chain & O0 & O8)R P Saved K Nz E1 E2.
destruct Chain as[ev' B Rd K0|rec0 ev0 parent' prev kind' m48 m56 B Rd P0 V K' Nz' M48 M56 L1 L2 L3 Gap Tail].
{ rewrite K0 in K;injection K as <-;contradiction. }
rewrite Saved in P0;injection P0 as <-.
destruct(global_assign_effect _ _ _ _ E1)as(v1 & V1 & ->);cbn [eval] in V1;unfold has_word in P;rewrite P in V1;injection V1 as <-.
destruct(global_assign_effect _ _ _ _ E2)as(v2 & V2 & ->).
assert(Ru:has_word(set_global(strlit "ev")(ValWord parent)u)(strlit "rec")rec0)by exact R.
destruct(load_scalar_word _ _ _ _ (increment_eval _ _ _ (n2w 8) Ru) V2)as(w & -> & Mw).
change(gas_cell u rec0 8=panSem.Word w)in Mw;rewrite V in Mw;injection Mw as <-.
exists prev,m48,m56;split;[|repeat split;assumption||reflexivity].
refine(conj _(conj _(conj(marked_keep u(set_global(strlit "cur_cont")(ValWord prev)(set_global(strlit "ev")(ValWord parent)u))base prev parent Tail(fun _ _=>eq_refl))(conj O0 O8))));
cbn [set_global set_globals globals];rewrite !FLOOKUP_UPDATE;reflexivity.
Qed.
End Qzf00.

Module Qzf01.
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

Import Qz2d4 Qza1 Qz2d0 Qz1e.
Import Qz1d0 Qz2d5.
Lemma returning_call_ticks {F} fn args p (s t:state 64 F) out:
evaluate(Seq(panLang.Call(Some(None,None))fn args)p,s)=(Some(panSem.Return out),t) ->clock s<>0.
Proof.
rewrite evaluate_eqn;cbn [evaluate_body];rewrite fix_clock_evaluate,(evaluate_eqn(panLang.Call _ _ _));cbn [evaluate_body].
destruct(extra.OPT_MMAP _ _) as [vs|];[|discriminate];destruct(lookup_code _ _ _) as [[pc [ls sh]]|];[|discriminate].
intros E Z;rewrite Z in E;discriminate E.
Qed.
End Qzf01.

Module Qzf02.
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
Import Qz1d0 Qzf01.
Definition resume_record_cells (rec:word 64)(a:word 64):=exists off,off<104 /\a=(rec+n2w off)%w.
(* A reach relation closed under the steps a fragment's proof takes: steps from non-call nodes,
   DecCall continuations, and entries into callees allowed by ok. reached root start is closed
   for any ok; a family-avoiding reach is closed when ok excludes the family. *)
Definition reach_closed {F}(R:prog 64->state 64 F->Prop)(ok:funname->bool):=forall p s q u,R p s ->child_run p s q u ->
(forall k sh f a tl,p=DecCall k sh f a tl ->q=tl \/ok f=true) ->(forall k f a,p=panLang.Call k f a ->ok f=true) ->R q u.
Lemma reached_closed {F} root(start:state 64 F) ok:reach_closed(reached root start)ok.
Proof. intros p s q u R E _ _;exact(reached_child _ _ _ _ _ _ R E). Qed.
Definition fs_ok(f:funname):bool:=bool_decide(f=strlit "frame_start").
Theorem fill_resume_record_frame_R {F}(R:prog 64->state 64 F->Prop)(Cl:reach_closed R fs_ok) fields (s t:state 64 F) rec ret :
R(fill_resume fields)s -> mapped s ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->
(forall off key,List.In (off,key) fields ->off<104 /\ exists w,has_word s key w) ->
evaluate(fill_resume fields,s)=(Some(panSem.Return ret),t) ->
exists (entry final:state 64 F) out,
R(function_body guestFn_frame_start)entry /\ mapped entry /\ globals entry=globals s /\
stored_fields fields s entry rec /\(forall a,~resume_record_cells rec a ->memory entry a=memory s a) /\ evaluate(function_body guestFn_frame_start,entry)=(Some(panSem.Return out),final) /\
memory_globals t=memory_globals final.
Proof.
revert s;induction fields as [|[off key] rest IH];intros s Path M Rec Keys E;pose proof(proj1 M) as C.
- destruct (call_then_return _ _ _ _ _ _ E) as (vs & pc & ls & sh & rv & u & [= <-] & L & Call & End).
assert(Fn:FLOOKUP guest_table (strlit "frame_start")=Some([],(function_body guestFn_frame_start,One))) by (vm_compute;reflexivity).
assert(Tick:clock s<>0) by exact(returning_call_ticks _ _ _ _ _ _ E).
pose proof L as Lookup; unfold lookup_code in L;rewrite C,Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
rewrite evaluate_eqn in End;cbn [evaluate_body eval] in End;destruct(_<=?_) in End;[injection End as _ <-|discriminate End].
lazymatch type of Call with evaluate(_,?st)=_=>exists st,u,rv end;split;[refine(Cl _ _ _ _(Cl _ _ _ _ Path(seq_left_run _ _ _)ltac:(intros;discriminate)ltac:(intros;discriminate))(called_run _ _ _ _ _ _ One _)ltac:(intros;discriminate)ltac:(intros k f a Eq;injection Eq as _ <- _;apply bool_decide_spec;reflexivity));exists [];auto|];split;[exact M|];split;[reflexivity|split;[intros slot H;reflexivity|split;[intros;reflexivity|auto]]].
- destruct(Keys off key (or_introl eq_refl)) as (Bound & w & W).
destruct(return_after_store _ _ _ _ _ _ E) as (u & Put & Tail).
destruct(stored_word s u _ (Var Local key) _ w (gas_address_eval _ _ _ _ Rec) W Put) as (_ & Cell & Other).
destruct(store_keeps_bindings _ _ _ _ Put) as (Lu & Gu).
destruct(IH u (Cl _ _ _ _ Path (seq_right_run _ _ _ _ Put) ltac:(intros;discriminate) ltac:(intros;discriminate)) (mapped_preserved _ _ _ _ Put M) ltac:(rewrite Gu;exact Rec))
as (entry & last & out & At & Code & Cur & Fields & Upper & Start & End).
+ intros i k H;destruct(Keys i k (or_intror H)) as (Rb & x & X);split;[exact Rb|exists x;unfold has_word;rewrite Lu;exact X].
+ exact Tail.
+ exists entry,last,out;split;[exact At|];split;[exact Code|];split;[exact(eq_trans Cur Gu)|split].
{intros slot S;specialize(Fields slot S);cbn [saved_key];destruct(saved_key rest slot) as [k|] eqn:Which.
* intros v V;apply Fields;unfold has_word;rewrite Lu;exact V.
* destruct(N.eqb_spec off slot) as [->|Diff].
-- intros v V;rewrite Fields;unfold has_word in V,W;rewrite V in W;injection W as <-;exact Cell.
-- rewrite Fields;apply Other;intro Eq;assert (D:104<dimword 64) by (vm_compute;reflexivity);apply (proj1(offset_equal rec slot off ltac:(lia) ltac:(lia))) in Eq;congruence. }
split;[|auto].
intros a Apart;rewrite Upper by exact Apart;apply Other;intro Eq;apply Apart;exists off;auto.
Qed.
Theorem fill_resume_record_frame {F} root (start:state 64 F) fields (s t:state 64 F) rec ret :
reached root start(fill_resume fields)s -> mapped s ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->
(forall off key,List.In (off,key) fields ->off<104 /\ exists w,has_word s key w) ->
evaluate(fill_resume fields,s)=(Some(panSem.Return ret),t) ->
exists (entry final:state 64 F) out,
reached root start(function_body guestFn_frame_start)entry /\ mapped entry /\ globals entry=globals s /\
stored_fields fields s entry rec /\(forall a,~resume_record_cells rec a ->memory entry a=memory s a) /\ evaluate(function_body guestFn_frame_start,entry)=(Some(panSem.Return out),final) /\
memory_globals t=memory_globals final.
Proof. exact(fill_resume_record_frame_R(reached root start)(reached_closed root start fs_ok)fields s t rec ret). Qed.
Theorem resume_record_frame {F} root (start s t:state 64 F) rec ret:
reached root start after_open s -> mapped s ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->
scalar_locals s(strlit "csnap"::resume_args) ->
evaluate(after_open,s)=(Some(panSem.Return ret),t) ->
exists (entry final:state 64 F) out,reached root start(function_body guestFn_frame_start)entry /\mapped entry /\globals entry=globals s /\
(forall off,has_word s(strlit "out_start")off ->gas_cell entry rec 72=panSem.Word off) /\
(forall size,has_word s(strlit "out_size")size ->gas_cell entry rec 80=panSem.Word size) /\(forall a,~resume_record_cells rec a ->memory entry a=memory s a) /\
evaluate(function_body guestFn_frame_start,entry)=(Some(panSem.Return out),final) /\memory_globals t=memory_globals final.
Proof.
intros Path Map Rec Keys E;pose proof(proj1 Map) as C;unfold after_open in E.
rewrite (evaluate_eqn (Seq _ _)) in E;cbn [evaluate_body] in E;rewrite fix_clock_evaluate,(evaluate_eqn panLang.Skip) in E;cbn [evaluate_body] in E.
rewrite (evaluate_eqn (Seq _ _)) in E;cbn [evaluate_body] in E;rewrite fix_clock_evaluate,(evaluate_eqn panLang.Skip) in E;cbn [evaluate_body] in E.
unfold resume_setup in E;rewrite evaluate_eqn in E;cbn [evaluate_body extra.OPT_MMAP] in E.
assert (Fn:FLOOKUP guest_table (strlit "state_snapshot")=Some([],(panLang.Return (Var Global (strlit "journal_n")),One))) by (vm_compute;reflexivity).
unfold lookup_code in E;rewrite C,Fn in E.
destruct (_ && _)%bool eqn:Good in E;[|discriminate E];destruct (clock s=?0) eqn:Tick in E;try discriminate E;rewrite fix_clock_evaluate in E.
rewrite (evaluate_eqn (panLang.Return _)) in E;cbn [evaluate_body eval] in E.
cbn [globals set_locals dec_clock set_clock] in E.
destruct (FLOOKUP (globals s) (strlit "journal_n")) as [v|] eqn:J in E;try discriminate E.
destruct (size_of_sh_with_ctxt _ _ <=? 32) eqn:Bound in E;try discriminate E.
destruct (bool_decide (shape_of v=One) && bool_decide (shape_of v=One))%bool eqn:Shape in E;try discriminate E.
apply Bool.andb_true_iff in Shape as [OneV _];apply bool_decide_spec in OneV;destruct v as [[w]|fs|ty fs];try discriminate OneV.
lazymatch type of E with context [evaluate (fill_resume _,?st)]=>set (u:=st) in E end.
destruct (evaluate(fill_resume resume_fields,u)) as [result last] eqn:Tail in E;injection E as -> <-.
assert(Ks:forall off key,List.In(off,key) resume_fields ->off<104 /\ exists x,has_word u key x).
{
intros off key In;cbn [resume_fields List.In] in In.
repeat destruct In as [Eq|In];try contradiction;injection Eq as <- <-;split;try (vm_compute;reflexivity).
all:try solve [exists w;unfold u,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity].
all: lazymatch goal with |- exists _,has_word _ ?k _ =>destruct (Keys k ltac:(cbn [resume_args List.map List.In];intuition)) as (x & X);exists x end;
unfold u,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact X. }
assert(Here:reached root start(fill_resume resume_fields)u).
{ unfold u;eapply reached_child.
- eapply reached_child;[eapply reached_child;[exact Path|apply (seq_right_run panLang.Skip);rewrite evaluate_eqn;reflexivity]|apply (seq_right_run panLang.Skip);rewrite evaluate_eqn;reflexivity].
- eapply continuation_run with (body:=panLang.Return (Var Global (strlit "journal_n"))) (rt:=One).
+ exists [];split;[reflexivity|split;[unfold lookup_code;rewrite C,Fn,Good;reflexivity|apply N.eqb_neq;exact Tick]].
+ rewrite evaluate_eqn;cbn [evaluate_body eval globals set_locals dec_clock set_clock];rewrite J;reflexivity.
+ reflexivity.
+ reflexivity. }
destruct(fill_resume_record_frame root start resume_fields u last rec ret Here Map Rec Ks Tail)
as(entry & final & out & At & Me & Ge & Fields & Upper & Body & End).
exists entry,final,out;split;[exact At|split;[exact Me|split;[exact Ge|]]].
split;[|split;[|exact(conj Upper(conj Body End))]];intros x X.
- apply(Fields 72 ltac:(lia));unfold u,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact X.
- apply(Fields 80 ltac:(lia));unfold u,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact X.
Qed.
End Qzf02.

Module Qzf03.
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
Import Qz1d0 Qzf01.
Import Qzf02.
(* resume_record_frame with the saved marks at +48/+56 and the untouched link cells. *)
Theorem resume_record_marks_R {F}(R:prog 64->state 64 F->Prop)(Cl:reach_closed R fs_ok)(s t:state 64 F) rec ret:
R after_open s -> mapped s ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->
scalar_locals s(strlit "csnap"::resume_args) ->
evaluate(after_open,s)=(Some(panSem.Return ret),t) ->
exists (entry final:state 64 F) out,R(function_body guestFn_frame_start)entry /\mapped entry /\globals entry=globals s /\
(forall m,has_word s(strlit "child_mark")m ->gas_cell entry rec 48=panSem.Word m) /\
(forall m,has_word s(strlit "child_mem_mark")m ->gas_cell entry rec 56=panSem.Word m) /\
(forall k,k=0 \/k=8 \/k=16 ->gas_cell entry rec k=gas_cell s rec k) /\(forall a,~resume_record_cells rec a ->memory entry a=memory s a) /\
evaluate(function_body guestFn_frame_start,entry)=(Some(panSem.Return out),final) /\memory_globals t=memory_globals final.
Proof.
intros Path Map Rec Keys E;pose proof(proj1 Map) as C;unfold after_open in E.
rewrite (evaluate_eqn (Seq _ _)) in E;cbn [evaluate_body] in E;rewrite fix_clock_evaluate,(evaluate_eqn panLang.Skip) in E;cbn [evaluate_body] in E.
rewrite (evaluate_eqn (Seq _ _)) in E;cbn [evaluate_body] in E;rewrite fix_clock_evaluate,(evaluate_eqn panLang.Skip) in E;cbn [evaluate_body] in E.
unfold resume_setup in E;rewrite evaluate_eqn in E;cbn [evaluate_body extra.OPT_MMAP] in E.
assert (Fn:FLOOKUP guest_table (strlit "state_snapshot")=Some([],(panLang.Return (Var Global (strlit "journal_n")),One))) by (vm_compute;reflexivity).
unfold lookup_code in E;rewrite C,Fn in E.
destruct (_ && _)%bool eqn:Good in E;[|discriminate E];destruct (clock s=?0) eqn:Tick in E;try discriminate E;rewrite fix_clock_evaluate in E.
rewrite (evaluate_eqn (panLang.Return _)) in E;cbn [evaluate_body eval] in E.
cbn [globals set_locals dec_clock set_clock] in E.
destruct (FLOOKUP (globals s) (strlit "journal_n")) as [v|] eqn:J in E;try discriminate E.
destruct (size_of_sh_with_ctxt _ _ <=? 32) eqn:Bound in E;try discriminate E.
destruct (bool_decide (shape_of v=One) && bool_decide (shape_of v=One))%bool eqn:Shape in E;try discriminate E.
apply Bool.andb_true_iff in Shape as [OneV _];apply bool_decide_spec in OneV;destruct v as [[w]|fs|ty fs];try discriminate OneV.
lazymatch type of E with context [evaluate (fill_resume _,?st)]=>set (u:=st) in E end.
destruct (evaluate(fill_resume resume_fields,u)) as [result last] eqn:Tail in E;injection E as -> <-.
assert(Ks:forall off key,List.In(off,key) resume_fields ->off<104 /\ exists x,has_word u key x).
{
intros off key In;cbn [resume_fields List.In] in In.
repeat destruct In as [Eq|In];try contradiction;injection Eq as <- <-;split;try (vm_compute;reflexivity).
all:try solve [exists w;unfold u,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity].
all: lazymatch goal with |- exists _,has_word _ ?k _ =>destruct (Keys k ltac:(cbn [resume_args List.map List.In];intuition)) as (x & X);exists x end;
unfold u,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact X. }
assert(Here:R(fill_resume resume_fields)u).
{ unfold u;eapply Cl.
- eapply Cl;[eapply Cl;[exact Path|apply (seq_right_run panLang.Skip);rewrite evaluate_eqn;reflexivity|intros;discriminate|intros;discriminate]
|apply (seq_right_run panLang.Skip);rewrite evaluate_eqn;reflexivity|intros;discriminate|intros;discriminate].
- eapply continuation_run with (body:=panLang.Return (Var Global (strlit "journal_n"))) (rt:=One).
+ exists [];split;[reflexivity|split;[unfold lookup_code;rewrite C,Fn,Good;reflexivity|apply N.eqb_neq;exact Tick]].
+ rewrite evaluate_eqn;cbn [evaluate_body eval globals set_locals dec_clock set_clock];rewrite J;reflexivity.
+ reflexivity.
+ reflexivity.
- intros k0 sh0 f0 a0 tl0 Eq;left;injection Eq;intros;subst;reflexivity.
- intros;discriminate. }
destruct(fill_resume_record_frame_R R Cl resume_fields u last rec ret Here Map Rec Ks Tail)
as(entry & final & out & At & Me & Ge & Fields & Upper & Body & End).
exists entry,final,out;split;[exact At|split;[exact Me|split;[exact Ge|]]].
split;[|split;[|split;[|exact(conj Upper(conj Body End))]]].
- intros x X;apply(Fields 48 ltac:(lia));unfold u,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact X.
- intros x X;apply(Fields 56 ltac:(lia));unfold u,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact X.
- intros k[->|[->| ->]];[exact(Fields 0 ltac:(lia))|exact(Fields 8 ltac:(lia))|exact(Fields 16 ltac:(lia))].
Qed.
Theorem resume_record_marks {F} root (start s t:state 64 F) rec ret:
reached root start after_open s -> mapped s ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->
scalar_locals s(strlit "csnap"::resume_args) ->
evaluate(after_open,s)=(Some(panSem.Return ret),t) ->
exists (entry final:state 64 F) out,reached root start(function_body guestFn_frame_start)entry /\mapped entry /\globals entry=globals s /\
(forall m,has_word s(strlit "child_mark")m ->gas_cell entry rec 48=panSem.Word m) /\
(forall m,has_word s(strlit "child_mem_mark")m ->gas_cell entry rec 56=panSem.Word m) /\
(forall k,k=0 \/k=8 \/k=16 ->gas_cell entry rec k=gas_cell s rec k) /\(forall a,~resume_record_cells rec a ->memory entry a=memory s a) /\
evaluate(function_body guestFn_frame_start,entry)=(Some(panSem.Return out),final) /\memory_globals t=memory_globals final.
Proof. exact(resume_record_marks_R(reached root start)(reached_closed root start fs_ok)s t rec ret). Qed.
End Qzf03.

Module Qzf04.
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
Import Qz98 Qz8e.
Import Qz3eb Qz258 Qz1d8 Qz2d4 Qz1e Qz4f8 Qz789 Qz18e Qz2e6 Qz257 Qz37d Qza1.
Import Qz1d0 Qz1dd Qz255 Qz954 Qz9c5 Qzef5.
Import Qz1e3 Qz256 Qz136 Qz955 Qz956 Qz957 Qz958 Qzef9 Qzefa Qzefb Qzefc Qzefe Qz788 Qz869 Qz2d0 Qz468 Qz466 Qz30a Qz259 Qz46c Qz248.
Import alignment.
Import Parameters.
(* start_child as a frame-stack transition: from a placed frame (rec0, ev0) with the scratch
   pointer at or below rec0, a returning start_child pushes a new record rec and child frame and
   ends placed at (rec, child) with the scratch pointer at or below rec. The neutral prelude and
   resume code keep the placement under the run's residual store obligation; frame_open is the
   push. The message conditions of frame_open are taken at the open site. *)


Example start_child_fragments:
frame_neutral child_prelude=true /\decls_good size_good child_prelude=true /\excludes_site sp_unsafe neutral child_prelude=true /\
check_live false child_prelude=true /\
frame_neutral after_open=true /\decls_good size_good after_open=true /\excludes_site sp_unsafe neutral after_open=true /\
check_live false after_open=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma prelude_direct:directly_safe child_prelude.
Proof. intros k In;cbn [arena_fields List.map List.In] in In;destruct In as[<-|[<-|[<-|[]]]];vm_compute;reflexivity. Qed.
Lemma after_open_direct:directly_safe after_open.
Proof. intros k In;cbn [arena_fields List.map List.In] in In;destruct In as[<-|[<-|[<-|[]]]];vm_compute;reflexivity. Qed.


Definition empty_allow(f:funname):bool:=neutral f && negb(bool_decide(f=strlit "evm_init")).
Example empty_closed:List.forallb(Qz257.entry_ok(strlit "evm_empty")empty_allow)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Example prelude_keeps_empty:keeps_key(strlit "evm_empty")empty_allow child_prelude=true.
Proof. vm_compute;reflexivity. Qed.
End Qzf04.

Module Qzf05.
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
Import Qzd Qzf Qzb Qz14 Qz20 Qz1e Qz7b Qz7c Qz22 Qz11 Qz13 Qze Qz1f.
Import asm.
Import panLang.
Open Scope N_scope.

Import Qzee Qz77 Qz25 Qz71 Qz73 Qz8d Qz84 Qzed.

Import Qz122 Qzf6 Qz127 Qz117 Qz116 Qz6f Qzeb Qzfc.
Import Qz99 Qzb0 Qza8 Qzc4 Qz9c.
Import Qz9d Qzb4.
Import Qz129.
Local Opaque evaluate.
Import Qz12a.


Import Qz12b.

Import Qz12c Qz96 Qz9a Qzaf Qzd7 Qz135 Qz8e Qzbf.
Import alignment.
Local Opaque guest_table.

Import Qz136.

Import Qz18e.
Import Qz18f.
Import Qz1d0 Qzc7 Qz477 Qz37d Qz257 Qz314 Qz313 Qz258 Qza1 Qz2d4 Qz1e.
Definition start_guard_parts:=(match function_body guestFn_start_child with Dec _ _ _ (Seq a(Seq b(Seq c _)))=>(a,b,c)|_=>(panLang.Skip,panLang.Skip,panLang.Skip) end).


Definition start_setup(p:prog 64):=no_body_return p && keeps_key(strlit "ev")leaves_active p &&keeps_key(strlit "cur_cont")leaves_active p &&frame_slot(strlit "cm")p &&frame_slot(strlit "kind")p.
Example start_setup_checked:let '(a,b,c):=start_guard_parts in start_setup a=true /\start_setup c=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Definition start_bindings {F} (s:state 64 F) parent prev msg kind:=
code s=guest_table /\FLOOKUP(globals s)(strlit "ev")=Some(ValWord parent) /\FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord prev) /\has_word s(strlit "cm")msg /\has_word s(strlit "kind")kind.
Lemma advance_start_setup {F} p q (s t:state 64 F) ret parent prev msg kind:start_setup p=true ->
start_bindings s parent prev msg kind ->evaluate(Seq p q,s)=(Some(panSem.Return ret),t) ->
exists u,evaluate(p,s)=(None,u) /\start_bindings u parent prev msg kind /\evaluate(q,u)=(Some(panSem.Return ret),t).
Proof.
unfold start_setup;rewrite !andb_true_iff;intros ((((Flow & E) & R) & M) & K) (Cs & Ev & Rec & Msg & Kind) Run.
destruct(seq_return_after p q s t ret (no_body_return_sound _ Flow) Run) as (u & Pre & Body).
exists u;split;[exact Pre|];split;[|exact Body];unfold start_bindings,has_word;rewrite(evaluate_code_invariant _ _ _ _ Pre),
(run_keeps_key _ _ (proj1 active_writer_table)(p,s) Cs E _ _ Pre),(run_keeps_key _ _ (proj2 active_writer_table)(p,s) Cs R _ _ Pre),
(frame_slot_sound _ _ M _ _ _ Pre I),(frame_slot_sound _ _ K _ _ _ Pre I);auto.
Qed.
End Qzf05.

Module Qzf06.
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
Import Qz316 Qz15.
Import Qz336 Qz337 Qz338.
Import Qz339 Qz30f Qz313.
Import Qz33b Qz1d6 Qz82 Qz8a Qz12c.
Import Qz128 Qz136 Qz37e Qz1e2.
Import Qz37f Qz2d4 Qza1 Qz377.
Import list.
Import Qz1e Qz380 Qz471 Qz2d0.
Import Qz33d.
Import Qz18f Qz18e.
Import Qz473 Qz475.
Import Qz478 Qz477 Qz472.
Import Qz33e Qz459 Qz1e3 Qz207 Qz37a.
Import Qz47d.
Import Qz203 Qz481 Qz482 Qz47f Qz47c Qza1 Qza0 Qz8a.

Import Qz483.
Import Qz37d Qz257 Qz256 Qz1de Qz255 Qz476.
Import Qz484 Qz479 Qz206 Qzfa Qz200.
Import Qz485 Qz486.

Import Qz48a Qz259.
Import Qz491 Qz490 Qzf05.
Definition quiet_name {F} f:=forall vs p ls rt,lookup_code (a:=64) guest_table f vs=Some(p,(ls,rt)) ->@evm_quiet F p.
Local Opaque guest_table.
Lemma named_quiet_decl {F} allow f d: @quiet_environment F allow ->
FLOOKUP guest_table f=Some(fn_params d,(function_body d,One)) ->check_quiet allow(function_body d)=true ->@quiet_name F f.
Proof.
intros Env D Check vs p ls rt L;unfold lookup_code in L;rewrite D in L.
destruct(_ && _)%bool in L;[injection L as <- _ _|discriminate L];exact(check_quiet_sound _ Env _ Check).
Qed.
Local Transparent guest_table.
Definition quiet_names names (f:mlstring):=existsb(fun k=>bool_decide(f=k))names.
Lemma quiet_name_env {F} names:(forall f,List.In f names ->@quiet_name F f) ->@quiet_environment F(quiet_names names).
Proof.
intros H f vs p ls rt Flag L;unfold quiet_names in Flag;apply existsb_exists in Flag as(k & In & Eq);apply bool_decide_spec in Eq;subst;exact(H _ In _ _ _ _ L).
Qed.
Definition basic_names:=map strlit ["state_snapshot";"refill_frame_state_gas";"frame_halt"].
Lemma basic_quiet {F}:@quiet_environment F(quiet_names basic_names).
Proof.
apply quiet_name_env;intros f In;destruct In as[<-|[<-|[<-|[]]]].
- apply(named_quiet_decl (fun _=>false) _ guestFn_state_snapshot);[intros ? ? ? ? ? Flag;discriminate Flag|vm_compute;reflexivity|vm_compute;reflexivity].
- apply(named_quiet_decl (fun _=>false) _ guestFn_refill_frame_state_gas);[intros ? ? ? ? ? Flag;discriminate Flag|vm_compute;reflexivity|vm_compute;reflexivity].
- apply(named_quiet_decl (fun _=>false) _ guestFn_frame_halt);[intros ? ? ? ? ? Flag;discriminate Flag|vm_compute;reflexivity|vm_compute;reflexivity].
Qed.
Lemma frame_exception_quiet {F}:@quiet_name F(strlit "frame_exception").
Proof. apply(named_quiet_decl _ _ guestFn_frame_exception basic_quiet);vm_compute;reflexivity. Qed.
Lemma frame_start_quiet {F}:@quiet_name F(strlit "frame_start").
Proof.
apply(named_quiet_decl (quiet_names [strlit "frame_exception"]) _ guestFn_frame_start);[|vm_compute;reflexivity|vm_compute;reflexivity].
apply quiet_name_env;intros f [<-|[]];exact frame_exception_quiet.
Qed.
Lemma after_open_quiet {F}:@evm_quiet F after_open.
Proof.
apply(check_quiet_sound (quiet_names [strlit "frame_start";strlit "state_snapshot"]));[|vm_compute;reflexivity].
apply quiet_name_env;intros f [<-|[<-|[]]];[exact frame_start_quiet|].
intros vs p ls rt L;exact(basic_quiet (strlit "state_snapshot") _ _ _ _ eq_refl L).
Qed.
End Qzf06.

Module LowCells.
Import Base Classical.
Import words alignment.
Import lemmas.
Import list.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import SourceSemantics Parameters.
Import Qzf Qz1d0 Qz255 Qz1dd Qz256 Qz257 Qz248 Qz954 Qz1e3 Qz96 Qz12c Qz136 Qz955 Qz956 Qz957 Qzef6 Qz958 Qzef9 Qzefa Qzefb Qzefc Qzeff Qzf00 Qzb Qz327.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Open Scope N_scope.
Local Opaque evaluate guest_table.
(* Low cells: a set of words below scratchStart (for the receipt record, the protected bo+off
   word) kept through the process run. Frame-geometry stores miss them; every other store
   except the two saved-mark stores must miss them (residual_low, explicit). *)
Section Low.
Variable low:word 64->Prop.
Hypothesis Low:forall a,low a ->w2n a<scratchStart.
Definition residual_low {F} root(start:state 64 F):=
(forall dst_e val_e u dst v,reached root start(panLang.Store dst_e val_e)u ->full_site dst_e val_e=false ->
mark_store(panLang.Store dst_e val_e)=false ->eval u dst_e=Some(ValWord dst) ->eval u val_e=Some v ->
forall a,low a ->misses_words a dst(flatten v)) /\
(forall dst_e val_e u dst,reached root start(StoreByte dst_e val_e)u ->eval u dst_e=Some(ValWord dst) ->forall a,low a ->a<>byte_align dst).
Definition low_kept {F}(t s:state 64 F):=forall a,low a ->memory t a=memory s a.
Theorem frag_low {F} root(start s t:state 64 F) p r base oev ocont rec ev:
code start=guest_table ->checked_writes root=true ->reached root start p s ->
frame_neutral p=true ->decls_good size_good p=true ->excludes_site mark_store neutral p=true ->
good_locals size_good s ->empty_shaped s ->marked_placement s base oev ocont rec ev ->residual_low root start ->
evaluate(p,s)=(r,t) ->low_kept t s.
Proof.
intros C Qr At Fn Dg Xm Gl Em Placed(Res & Resb)Run a La.
destruct neutral_frame_globals as(Gev & Gcc);apply Bool.andb_true_iff in Fn as(Kev & _).
pose proof(path_code _ _ C _ _ At)as Cs.
pose proof Placed as(Ev & _ & Chain & _);destruct(framed_top s base rec ev(marked_framed s base rec ev Chain))as(B & R).
destruct(frame_record_room ev R)as(_ & Lo).
assert(Below:w2n a<w2n ev)by(pose proof(Low a La)as Hl;unfold scratchStart in *;lia).
refine(clocked_run_cell p s a 0 Cs _(p,s)(reached_root _ _)(reached_checked _ _ _ _ C Qr At)_ _ Run(N.le_0_l _)).
split.
- intros e value u dst v Path _ D V.
assert(Eu:FLOOKUP(globals u)(strlit "ev")=Some(ValWord ev))
by(rewrite(proj2(reached_keeps_key(strlit "ev")neutral Gev p s _ u Cs Kev Path));exact Ev).
destruct(full_site e value)eqn:G.
+ destruct Em as(w & Gw & Sw).
assert(Es:empty_shaped u).
{ destruct(reached_global_shape p s _ u _ _ Path Gw)as(x & Gx & Sx);exists x;split;[exact Gx|congruence]. }
exact(marked_full_site_misses u e value rec ev dst v a(proj1(reached_good_locals size_good guest_sizes_good p s _ u Cs Dg Gl Path))
Es G Eu R B D V(or_introl Below)).
+ pose proof(excluded_reach mark_store neutral neutral_no_mark_store p s _ u Cs Xm Path)as NoMark.
exact(Res e value u dst v(reached_trans _ _ _ _ _ _ At Path)G NoMark D V a La).
- intros e value u dst Path _ D;exact(Resb e value u dst(reached_trans _ _ _ _ _ _ At Path)D a La).
Qed.
End Low.
End LowCells.

Module Qzf08.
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
Import Qzd Qzb Qz9d Qz99 Qzf Qzb1 Qzd5 Qz13a Qz20 Qzc Qz22 Qz96 Qzc7.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import alignment.
Import Qz255 Qz256 Qz13b Qz1d0 Qz459.
Import Qz79f.
Import Qzd8 Qz8e.
Import Qz98b Qz3b0.
Theorem separate_zero_block {F} d p:zero_block d p ->forall(s:state 64 F) dst x size addr,
has_word s(strlit "dst")dst ->has_word s(strlit "i")(n2w x) ->x+d<=size ->
w2n dst+size<=dimword 64 -> (w2n addr+8<=w2n dst \/w2n dst+size<=w2n addr) ->all_writes_safe addr p s.
Proof.
induction 1;intros s dst x size addr D X Bound Fit Beyond.
- apply safe_simple_write;[exact Logic.I|intros q t Step;inversion Step].
- pose proof(copy_address_eval s dst x k D X) as A.
assert(Inside:w2n dst<=w2n(dst+n2w(x+k))%w<w2n dst+size) by(rewrite frame_slot_offset by lia;lia).
apply safe_write_seq.
+ apply safe_simple_write;[|destruct byte;intros q t Step;inversion Step].
destruct byte;cbn [zero_lane single_write_safe].
* intros v V;rewrite A in V;injection V as <-;intro Eq;apply(f_equal w2n) in Eq;unfold byte_align in Eq;rewrite w2n_align in Eq;change(w2n addr=w2n(dst+n2w(x+k))%w/8*8) in Eq;lia.
* intros v val V Read;rewrite A in V;injection V as <-.
injection Read as <-.
split;[intro Eq;apply(f_equal w2n) in Eq;lia|exact Logic.I].
+ intros u Put;assert(L:locals u=locals s).
{ destruct byte;[exact(proj1(byte_write_range _ _ _ _ _ _ _ A Inside Put))|exact(proj1(store_keeps_bindings _ _ _ _ Put))]. }
apply(IHzero_block u dst x size addr);try assumption;unfold has_word;rewrite L;assumption.
Qed.

Lemma separate_zero_loop {F} dst size addr full d p:
zero_block d p ->chunk_checked(strlit "i")(strlit "n")d p ->store_body p=true ->counter_effect(strlit "i")p=Some d ->
counter_effect(strlit "dst")p=Some 0 ->counter_effect(strlit "n")p=Some 0 ->
0<d ->(full=false ->d=1) ->size+d<dimword 64 ->w2n dst+size<=dimword 64 ->(w2n addr+8<=w2n dst \/ w2n dst+size<=w2n addr) ->
@bounded_prefix F dst size addr (While(chunk_guard(strlit "i")(strlit "n")d full)p).
Proof.
intros Shape Check Ordinary Step Out Len Pos Unit Fits Room Beyond;split.
{ intros s t (x & Bound & Cur & D) E.
pose proof(chunk_segment (strlit "i")(strlit "n")x size d full p Bound Pos Fits Unit Check s Cur) as End.
rewrite E in End;exists(chunk_end x size d);split;[apply chunk_end_le,Bound|split;[exact(proj2 End eq_refl)|]].
unfold has_word;rewrite(while_keeps_slot _ _ _ (zero_keeps_slot d p Shape Ordinary) s t None E Logic.I);exact D. }
intros s (x & Bound & Cur & D);remember(size-x) as rem;revert x Heqrem s Bound Cur D.
induction rem as[rem IH] using(well_founded_induction N.lt_wf_0);intros x -> s Bound Cur D q t At.
destruct(reach_first _ _ _ _ At) as[(<- & <-)|(a & u & Edge & More)];[exact Logic.I|].
pose proof(chunk_guard_eval s _ _ d full x size Cur Bound Fits Unit) as Guard.
assert(Go:forall w,eval s(chunk_guard(strlit "i")(strlit "n")d full)=Some(ValWord w) ->w<>n2w 0 ->x+d<=size).
{ intros w E NZ;rewrite Guard in E;destruct(N.leb_spec(x+d)size);[assumption|injection E as <-;contradiction]. }
inversion Edge;subst.
- eapply(separate_zero_block d _ Shape (dec_clock s) dst x size addr D (proj1 Cur));try eassumption;eapply Go;eassumption.
- match goal with B:evaluate(p,dec_clock s)=(?r,?mid),A:?r=None \/ ?r=Some Continue |- _=>
assert(Done:evaluate(p,dec_clock s)=(None,mid)) by(destruct A as[->| ->];[exact B|pose proof(stores_finish p (dec_clock s) Ordinary) as Bad;rewrite B in Bad;contradiction]) end.
assert(Next:x+d<=size) by(eapply Go;eassumption).
destruct Cur as(I & Narg).
pose proof(counter_effect_sound _ _ _ Step (dec_clock s) _ I) as NI;rewrite Done in NI;cbn [effect_post] in NI;rewrite word_add_n2w in NI.
pose proof(counter_effect_sound _ _ _ Out (dec_clock s) _ D) as ND;rewrite Done in ND;cbn [effect_post] in ND;rewrite(proj1 WORD_ADD_0) in ND.
pose proof(counter_effect_sound _ _ _ Len (dec_clock s) _ Narg) as NN;rewrite Done in NN;cbn [effect_post] in NN;rewrite(proj1 WORD_ADD_0) in NN.
exact(IH(size-(x+d)) ltac:(lia) (x+d) eq_refl u Next (conj NI NN) ND _ _ More).
Qed.

Theorem memzero_separate_range {F}(s:state 64 F) dst size addr:
has_word s(strlit "dst")dst ->has_word s(strlit "n")(n2w size) ->size+32<dimword 64 ->
w2n dst+size<=dimword 64 ->(w2n addr+8<=w2n dst \/ w2n dst+size<=w2n addr) ->table_writes_separate(function_body guestFn_memzero)s addr.
Proof.
intros D Nw Fits Room Beyond.
apply writes_safe_separate;intros q t At;destruct(reach_first _ _ _ _ At) as [(<- & <-)|(p & u & Edge & More)];[exact Logic.I|].
lazymatch type of Edge with child_run ?body _ _ _=>change body with (scan_program (strlit "i")(strlit "n") zero_parts) in Edge end.
unfold scan_program in Edge;inversion Edge;subst.
match goal with H:eval s (Const _)=Some _ |- _=>injection H as <- end.
set(en:=set_var(strlit "i")(ValWord(n2w 0))s) in *.
assert(C:copy_cursor en dst size) by(exists 0;split;[lia|];unfold cursor,en,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto).
lazymatch type of More with reached ?cmd en _ _=>enough(Safe:forall st:state 64 F,copy_cursor st dst size ->all_writes_safe addr cmd st) by exact(Safe en C q t More) end.
apply(bounded_tail dst size addr).
2:{ apply bounded_tail;[|apply bounded_tail;[|intros st _;apply safe_simple_write;[exact Logic.I|intros q0 t0 E;inversion E]]].
all:first [apply(separate_zero_loop dst size addr true 8)|apply(separate_zero_loop dst size addr false 1)];
[cbv beta iota zeta delta [byte_block word_block wide_block last_byte zero_parts recover_scan guestFn_memzero body];check_zero_block|repeat split;reflexivity|reflexivity|reflexivity|reflexivity|reflexivity|lia|discriminate || reflexivity|lia|exact Room|exact Beyond]. }
apply bounded_if,bounded_seq.
all:first [apply(separate_zero_loop dst size addr true 32)|apply(separate_zero_loop dst size addr true 8)];
[cbv beta iota zeta delta [byte_block word_block wide_block last_byte zero_parts recover_scan guestFn_memzero body];check_zero_block|repeat split;reflexivity|reflexivity|reflexivity|reflexivity|reflexivity|lia|discriminate|lia|exact Room|exact Beyond].
Qed.
End Qzf08.

Module Qzf09.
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
Import Qz1d7.
Import Qz98 Qz8e.
Import Qz3eb Qz258 Qz1d8 Qz2d4 Qz1e Qz4f8 Qz789 Qz18e Qz2e6 Qz257 Qz37d Qza1.
Import Qz1d0 Qz1dd Qz255 Qz954 Qz9c5 Qzef5.
Import Qz1e3 Qz256 Qz136 Qz955 Qz956 Qz957 Qz958 Qzef9 Qzefa Qzefb Qzefc Qzefe Qz788 Qz869 Qz2d0 Qz468 Qz466 Qz30a Qz259 Qz46c Qz248 Qzeff Qzf00 Qzf03 Qzf04 Qz2d2 Qz959 Qzf06 Qz491 Qz30f.
Import Parameters.
Import alignment.
Import LowCells Qz255 Qzf08 Qz79f Qz248.
Import list.
Import alist.
Open Scope N_scope.
(* Writer families. A run's stores split into those reached without entering a family call,
   and those inside the run of a reached family call. A family summary (all stores of the call
   miss a given address under a region premise at the call site) then discharges the second
   kind, so residual_low and residual_marked reduce to the stores outside family calls plus
   the region premises at the family call sites. *)
Section Family.
Context {F:Type}(W:funname->bool).
(* An entry edge: the target is the callee body, not the caller's continuation or handler (a
   continuation equal to the callee body is treated as not entering). *)
Definition entry_edge(p q:prog 64):Prop:=match p with DecCall _ _ _ _ tl=>q<>tl
|panLang.Call(Some(_,Some(_,(_,h))))_ _=>q<>h |_=>True end.
Definition enters_family(p:prog 64)(s:state 64 F)(q:prog 64)(u:state 64 F):=exists f args ls rt,
W f=true /\calls_here p f args /\entry_call s f args q ls rt /\u=set_locals ls(dec_clock s) /\entry_edge p q.
Inductive reached_av(root:prog 64)(start:state 64 F):prog 64->state 64 F->Prop:=
|av_root:reached_av root start root start
|av_child p s q u:reached_av root start p s ->child_run p s q u ->~enters_family p s q u ->reached_av root start q u.
Definition family_call root(start:state 64 F)(q:prog 64)(e:state 64 F):=exists p s f args ls rt,
reached_av root start p s /\W f=true /\calls_here p f args /\entry_call s f args q ls rt /\e=set_locals ls(dec_clock s).
Lemma av_reached root(start:state 64 F) p s:reached_av root start p s ->reached root start p s.
Proof. induction 1;[apply reached_root|eapply reached_child;eassumption]. Qed.
(* Steps that never enter a family call. *)
Lemma av_step_nc root(start:state 64 F) p s q u:reached_av root start p s ->child_run p s q u ->(forall f a,~calls_here p f a) ->reached_av root start q u.
Proof. intros A E N;apply(av_child _ _ _ _ _ _ A E);intros(f & a & _ & _ & _ & H & _);exact(N f a H). Qed.
Lemma av_step_call root(start:state 64 F) p s q u f a:reached_av root start p s ->child_run p s q u ->calls_here p f a ->W f=false ->reached_av root start q u.
Proof.
intros A E Here Wf;apply(av_child _ _ _ _ _ _ A E);intros(g & b & _ & _ & Wg & H & _).
destruct p;cbn [calls_here] in Here,H;try contradiction;destruct Here as[-> _];destruct H as[<- _];rewrite Wf in Wg;discriminate Wg.
Qed.
Lemma av_step_cont root(start:state 64 F) k sh f a tl s u:reached_av root start(DecCall k sh f a tl)s ->child_run(DecCall k sh f a tl)s tl u ->reached_av root start tl u.
Proof. intros A E;apply(av_child _ _ _ _ _ _ A E);intros(g & b & _ & _ & _ & _ & _ & _ & Ne);exact(Ne eq_refl). Qed.
Theorem family_split root(start:state 64 F) q u:reached root start q u ->
reached_av root start q u \/exists body e,family_call root start body e /\reached body e q u.
Proof.
induction 1 as[|p s q u R IH Edge].
- left;apply av_root.
- destruct IH as[Av|(body & e & Call & In)].
+ destruct(classic(enters_family p s q u))as[(f & args & ls & rt & Wf & Here & Entry & -> & _)|Not].
* right;exists q,(set_locals ls(dec_clock s));split;[exists p,s,f,args,ls,rt;auto 7|apply reached_root].
* left;exact(av_child _ _ _ _ _ _ Av Edge Not).
+ right;exists body,e;split;[exact Call|exact(reached_child _ _ _ _ _ _ In Edge)].
Qed.
(* residual_low from the stores outside family calls and the family summaries *)
Definition residual_low_av(low:word 64->Prop) root(start:state 64 F):=
(forall dst_e val_e u dst v,reached_av root start(panLang.Store dst_e val_e)u ->full_site dst_e val_e=false ->
mark_store(panLang.Store dst_e val_e)=false ->eval u dst_e=Some(ValWord dst) ->eval u val_e=Some v ->
forall a,low a ->misses_words a dst(flatten v)) /\
(forall dst_e val_e u dst,reached_av root start(StoreByte dst_e val_e)u ->eval u dst_e=Some(ValWord dst) ->forall a,low a ->a<>byte_align dst).
Theorem family_residual_low low root(start:state 64 F):residual_low_av low root start ->
(forall body e,family_call root start body e ->forall a,low a ->table_writes_separate body e a) ->
residual_low low root start.
Proof.
intros(Av & Avb)Sum;split.
- intros dst_e val_e u dst v R Fs Ms D V a La.
destruct(family_split _ _ _ _ R)as[A|(body & e & Call & In)];[exact(Av _ _ _ _ _ A Fs Ms D V a La)|].
exact(proj1(Sum body e Call a La)_ _ _ _ _ In D V).
- intros dst_e val_e u dst R D a La.
destruct(family_split _ _ _ _ R)as[A|(body & e & Call & In)];[exact(Avb _ _ _ _ A D a La)|].
exact(proj2(Sum body e Call a La)_ _ _ _ In D).
Qed.
(* residual_marked likewise; ev and cur_cont at a store inside a family call are those of
   the call site (family functions are neutral). *)
Definition residual_marked_av root(start:state 64 F):=
(forall dst_e val_e u dst v rec ev,reached_av root start(panLang.Store dst_e val_e)u ->full_site dst_e val_e=false ->
mark_store(panLang.Store dst_e val_e)=false ->
FLOOKUP(globals u)(strlit "ev")=Some(ValWord ev) ->FLOOKUP(globals u)(strlit "cur_cont")=Some(ValWord rec) ->
frame_record ev ->w2n rec+104<=w2n ev ->eval u dst_e=Some(ValWord dst) ->eval u val_e=Some v ->
forall a,marked_cells rec ev a ->misses_words a dst(flatten v)) /\
(forall dst_e val_e u dst rec ev,reached_av root start(StoreByte dst_e val_e)u ->
FLOOKUP(globals u)(strlit "ev")=Some(ValWord ev) ->FLOOKUP(globals u)(strlit "cur_cont")=Some(ValWord rec) ->
frame_record ev ->w2n rec+104<=w2n ev ->eval u dst_e=Some(ValWord dst) ->forall a,marked_cells rec ev a ->a<>byte_align dst).
Theorem family_residual_marked root(start:state 64 F):code start=guest_table ->(forall f,W f=true ->neutral f=true) ->
residual_marked_av root start ->
(forall p s f args q ls rt,reached_av root start p s ->W f=true ->calls_here p f args ->entry_call s f args q ls rt ->
forall rec ev a,FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->
frame_record ev ->w2n rec+104<=w2n ev ->marked_cells rec ev a ->table_writes_separate q(set_locals ls(dec_clock s))a) ->
residual_marked root start.
Proof.
intros C0 Nw(Av & Avb)Sum;split.
- intros dst_e val_e u dst v rec ev R Fs Ms Ev Cc Fr B D V a Ma.
destruct(family_split _ _ _ _ R)as[A|(body & e & (p & s & f & args & ls & rt & Ap & Wf & Here & Entry & ->) & In)];
[exact(Av _ _ _ _ _ _ _ A Fs Ms Ev Cc Fr B D V a Ma)|].
pose proof(path_code _ _ C0 _ _(av_reached _ _ _ _ Ap))as Cs.
destruct(neutral_reached_globals s f args body ls rt _ u Cs(Nw f Wf)Entry In)as(Ge & Gc).
rewrite Ge in Ev;rewrite Gc in Cc.
exact(proj1(Sum p s f args body ls rt Ap Wf Here Entry rec ev a Ev Cc Fr B Ma)_ _ _ _ _ In D V).
- intros dst_e val_e u dst rec ev R Ev Cc Fr B D a Ma.
destruct(family_split _ _ _ _ R)as[A|(body & e & (p & s & f & args & ls & rt & Ap & Wf & Here & Entry & ->) & In)];
[exact(Avb _ _ _ _ _ _ A Ev Cc Fr B D a Ma)|].
pose proof(path_code _ _ C0 _ _(av_reached _ _ _ _ Ap))as Cs.
destruct(neutral_reached_globals s f args body ls rt _ u Cs(Nw f Wf)Entry In)as(Ge & Gc).
rewrite Ge in Ev;rewrite Gc in Cc.
exact(proj2(Sum p s f args body ls rt Ap Wf Here Entry rec ev a Ev Cc Fr B Ma)_ _ _ _ In D).
Qed.
End Family.

(* Transfer lemmas. *)
Section Transfer.
Context {F:Type}(W:funname->bool).
Lemma av_trans root(start:state 64 F) p s q u:reached_av W root start p s ->reached_av W p s q u ->reached_av W root start q u.
Proof. intros A B;induction B;[exact A|eapply av_child;eassumption]. Qed.
Definition w_call(p:prog 64):bool:=match p with panLang.Call _ f _|DecCall _ _ f _ _=>W f|_=>false end.


(* A fragment reached outside family calls whose reach never enters a family call inherits the
   full residual obligations from the avoiding ones. *)




Lemma residual_marked_av_at root(start:state 64 F) p s:residual_marked_av W root start ->reached_av W root start p s ->residual_marked_av W p s.
Proof.
intros(Av & Avb)Rp;split.
- intros dst_e val_e u dst v rec ev R;exact(Av _ _ _ _ _ _ _(av_trans _ _ _ _ _ _ Rp R)).
- intros dst_e val_e u dst rec ev R;exact(Avb _ _ _ _ _ _(av_trans _ _ _ _ _ _ Rp R)).
Qed.
Lemma residual_low_av_at low root(start:state 64 F) p s:residual_low_av W low root start ->reached_av W root start p s ->residual_low_av W low p s.
Proof.
intros(Av & Avb)Rp;split.
- intros dst_e val_e u dst v R;exact(Av _ _ _ _ _(av_trans _ _ _ _ _ _ Rp R)).
- intros dst_e val_e u dst R;exact(Avb _ _ _ _(av_trans _ _ _ _ _ _ Rp R)).
Qed.


End Transfer.
End Qzf09.

Module Qzf0a.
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
Import Qza1 Qza2 Qz489 Qz488 Qz487 Qz483 Qze0d Qze13 Qz30f Qz2ef Qz1dd.
Import Qzeea Qz1e2 Qzfa.
Import Qzeeb Qze14 Qz785 Qz5cd Qzbf Qz505 Qzf09.
(* Reached-site form of the checked effect framework: if the root passes the effect check, the
   invariant holds at every node reached from the root without entering a boundary function or an
   arithmetic reader (in particular at every boundary call site), not only at the end of the run. *)
Definition eff_B(boundary:funname->bool)(f:funname):bool:=boundary f||arithmetic_reader 5 f.
Local Opaque arithmetic_reader guest_table guestAst evaluate.
Section effect_sites.
Context {F:Type}(root:prog 64)(start:state 64 F)(P:state 64 F->Prop).
Variable transfer:forall x y,memory_globals y=memory_globals x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y.
Variable boundary:funname->bool.
Hypothesis writers:forall site f args,boundary f=true ->calls_here site f args ->preserves_invocation root start P site f args.
Hypothesis M:mapped start.
Definition Lift(x:state 64 F):=exists u,P u /\memaddrs u=memaddrs start /\be u=be start /\memory_globals x=memory_globals u.
Lemma lift_same(x y:state 64 F):memory_globals y=memory_globals x ->Lift x ->Lift y.
Proof. intros E(u & Pu & Du & Bu & Eq);exists u;split;[exact Pu|split;[exact Du|split;[exact Bu|exact(eq_trans E Eq)]]]. Qed.
Lemma lift_get(x:state 64 F):memaddrs x=memaddrs start ->be x=be start ->Lift x ->P x.
Proof. intros D B(u & Pu & Du & Bu & Eq);eapply transfer;[exact Eq|exact(eq_trans D(eq_sym Du))|exact(eq_trans B(eq_sym Bu))|exact Pu]. Qed.
Lemma lift_start:P start ->Lift start.
Proof. intro Ps;exists start;repeat split;assumption. Qed.
Lemma lift_invocation n site f args:writes_or_reads(effect_function boundary n)f=true ->calls_here site f args ->
preserves_invocation root start Lift site f args.
Proof using Type*.
intros Allowed Here x b ls rt r t At L Enter E Flow.
pose proof(path_mapped _ _ _ _ M At)as Mx.
apply orb_true_iff in Allowed as[Read|Write].
- destruct Enter as(vs & A & Look & _);rewrite(proj1 Mx)in Look.
apply(lift_same x t);[exact(arithmetic_reader_sound 5 f Read vs b ls rt Look(set_locals ls(dec_clock x))t r(proj1 Mx)E)|exact L].
- assert(Px:P x)by(apply lift_get;[rewrite(proj2 Mx),(proj2 M);reflexivity|exact(reached_byte_order _ _ _ _ At)|exact L]).
pose proof(checked_function_invocation root start P transfer boundary writers M n site f args Write Here x b ls rt r t At Px Enter E Flow)as Pt.
exists t;split;[exact Pt|]. pose proof(mapped_preserved _ _ _ _ E(Mx:mapped(set_locals ls(dec_clock x))))as Mt.
split;[rewrite(proj2 Mt),(proj2 M);reflexivity|split;[rewrite(proj1(proj2(proj2(evaluate_invariants _ _ _ _ E))));exact(reached_byte_order _ _ _ _ At)|reflexivity]].
Qed.
Lemma lift_phrase n p:checked_effects(effect_function boundary n)p=true ->preserves_phrase root start Lift p.
Proof using Type*.
intro Check;refine(invariant_check_sound root start Lift lift_same _ _ _ _ p Check).
- intros q Pass x r t At L E _;apply(lift_same x t);[exact(arithmetic_read_only_sound _(arithmetic_reader_sound 5)q Pass x t r(path_code _ _(proj1 M)_ _ At)E)|exact L].
- intros site f args Allowed Here;exact(lift_invocation n site f args Allowed Here).
Qed.
Definition RO(p:prog 64):bool:=arithmetic_read_only(arithmetic_reader 5)p.
Definition ck(n:nat)(q:prog 64):=checked_effects(effect_function boundary n)q=true \/RO q=true.
Lemma no_enter_call kind f args(s:state 64 F) body ls rt:eff_B boundary f=true ->entry_call s f args body ls rt ->
(match kind with Some(_,Some _)=>False |_=>True end) ->enters_family(eff_B boundary)(panLang.Call kind f args)s body(set_locals ls(dec_clock s)).
Proof.
intros Bf En K;exists f,args,ls,rt;split;[exact Bf|split;[split;reflexivity|split;[exact En|split;[reflexivity|]]]].
destruct kind as[[d[h|]]|];cbn;[contradiction|exact Logic.I|exact Logic.I].
Qed.
Lemma no_enter_bound key sh f args q(s:state 64 F) body ls rt:eff_B boundary f=true ->entry_call s f args body ls rt ->body<>q ->
enters_family(eff_B boundary)(DecCall key sh f args q)s body(set_locals ls(dec_clock s)).
Proof. intros Bf En N;exists f,args,ls,rt;split;[exact Bf|split;[split;reflexivity|split;[exact En|split;[reflexivity|exact N]]]]. Qed.
Lemma ro_step p(s:state 64 F) q u:RO p=true ->child_run p s q u ->~enters_family(eff_B boundary)p s q u ->code s=guest_table ->
Lift s ->RO q=true /\Lift u.
Proof using Type*.
intros Ro Edge NE C L;unfold RO in *;destruct Edge;cbn[arithmetic_read_only]in Ro;repeat rewrite andb_true_iff in Ro.
- split;[exact Ro|exact(lift_same _ _ eq_refl L)].
- split;[tauto|exact L].
- split;[tauto|].
apply(lift_same s u);[exact(arithmetic_read_only_sound _(arithmetic_reader_sound 5)p(proj1 Ro)s u None C H)|exact L].
- split;[destruct(negb _);tauto|exact L].
- exfalso;apply NE;destruct kind as[[[[[] k]|][h|]]|];cbn[arithmetic_read_only]in Ro;
(lazymatch type of Ro with false=true=>discriminate Ro |_=>idtac end);
(apply(no_enter_call _ f args s body ls rt);[unfold eff_B;rewrite Ro;apply orb_true_r|exact H|exact Logic.I]).
- destruct(classic(body=q))as[->|N];[split;[tauto|exact(lift_same _ _ eq_refl L)]|].
exfalso;apply NE;apply(no_enter_bound key sh f args q s body ls rt);[unfold eff_B;apply orb_true_iff;right;tauto|exact H|exact N].
- split;[exact Ro|exact(lift_same _ _ eq_refl L)].
- split;[cbn[arithmetic_read_only];exact Ro|].
apply(lift_same s u);[|exact L].
exact(arithmetic_read_only_sound _(arithmetic_reader_sound 5)p Ro(dec_clock s)u r C H2).
- destruct dst as[[[] k]|];cbn[arithmetic_read_only]in Ro;discriminate Ro.
- split;[tauto|].
destruct H as(vs & A & Look & _);rewrite C in Look.
apply(lift_same s _);[|exact L].
exact(arithmetic_reader_sound 5 f(proj1 Ro)vs body ls rt Look(set_locals ls(dec_clock s))u _ C H0).
Qed.
Lemma ck_step n p(s:state 64 F) q u:checked_effects(effect_function boundary n)p=true ->RO p=false ->child_run p s q u ->
~enters_family(eff_B boundary)p s q u ->reached root start p s ->Lift s ->(exists m,ck m q) /\Lift u.
Proof using Type*.
intros Ck Ro Edge NE At L;pose proof Ck as Ck0.
pose proof(path_mapped _ _ _ _ M At)as Ms.
unfold checked_effects in Ck;unfold RO in Ro;destruct Edge;cbn[invariant_check]in Ck;rewrite Ro in Ck;repeat rewrite andb_true_iff in Ck.
- split;[exists n;left;exact Ck|exact(lift_same _ _ eq_refl L)].
- split;[exists n;left;tauto|exact L].
- split;[exists n;left;tauto|].
lazymatch type of H with evaluate(?a,_)=_=>exact(lift_phrase n a(proj1 Ck)s None u(reached_child _ _ _ _ _ _ At(seq_left_run _ _ _))L H Logic.I)end.
- split;[exists n;left;destruct(negb _);tauto|exact L].
- destruct kind as[[dst[h|]]|];cbv beta iota in Ck;(lazymatch type of Ck with false=true=>discriminate Ck |_=>idtac end);apply andb_true_iff in Ck as(_ & Wo).
unfold writes_or_reads in Wo;apply orb_true_iff in Wo as[Rd|Wr].
{ exfalso;apply NE;apply(no_enter_call(Some(dst,None))f args s body ls rt);[unfold eff_B;rewrite Rd;apply orb_true_r|exact H|exact Logic.I]. }
destruct(boundary f)eqn:Bf.
{ exfalso;apply NE;apply(no_enter_call(Some(dst,None))f args s body ls rt);[unfold eff_B;rewrite Bf;reflexivity|exact H|exact Logic.I]. }
destruct n as[|m];cbn[effect_function]in Wr;rewrite Bf in Wr;cbv beta iota in Wr;[discriminate Wr|].
destruct(FLOOKUP guest_table f)as[[ps[bd sh]]|]eqn:Fn in Wr;[|discriminate Wr].
pose proof H as(vs & _ & Lk & _);pose proof(mapped_body _ _ _ _ _ _ _ _ _(proj1 Ms)Fn Lk)as ->.
split;[exists m;left;exact Wr|exact(lift_same _ _ eq_refl L)].
- destruct(classic(body=q))as[->|N];[split;[exists n;left;tauto|exact(lift_same _ _ eq_refl L)]|].
destruct Ck as(Wo & _);unfold writes_or_reads in Wo;apply orb_true_iff in Wo as[Rd|Wr].
{ exfalso;apply NE;apply(no_enter_bound key sh f args q s body ls rt);[unfold eff_B;rewrite Rd;apply orb_true_r|exact H|exact N]. }
destruct(boundary f)eqn:Bf.
{ exfalso;apply NE;apply(no_enter_bound key sh f args q s body ls rt);[unfold eff_B;rewrite Bf;reflexivity|exact H|exact N]. }
destruct n as[|m];cbn[effect_function]in Wr;rewrite Bf in Wr;cbv beta iota in Wr;[discriminate Wr|].
destruct(FLOOKUP guest_table f)as[[ps[bd sh']]|]eqn:Fn in Wr;[|discriminate Wr].
pose proof H as(vs & _ & Lk & _);pose proof(mapped_body _ _ _ _ _ _ _ _ _(proj1 Ms)Fn Lk)as ->.
split;[exists m;left;exact Wr|exact(lift_same _ _ eq_refl L)].
- split;[exists n;left;tauto|exact(lift_same _ _ eq_refl L)].
- split;[exists n;left;exact Ck0|].
pose proof(byte_flow_sound p(proj1 Ck)_ _ _ H2)as Ord.
destruct H3 as[-> | ->];[|contradiction Ord].
exact(lift_phrase n p(proj2 Ck)(dec_clock s)None u(reached_child _ _ _ _ _ _ At(while_body_run _ _ _ _ H H0 H1))(lift_same _ _ eq_refl L)H2 Logic.I).
- discriminate Ck.
- split;[exists n;left;tauto|].
exact(lift_same u _ eq_refl(lift_invocation n(DecCall key sh f args q)f args(proj1 Ck)(conj eq_refl eq_refl)s body ls rt _ u At L H H0 Logic.I)).
Qed.
Theorem effect_sites q(x:state 64 F):(exists n,ck n root) ->P start ->reached_av(eff_B boundary)root start q x ->Lift x /\exists n,ck n q.
Proof using Type*.
intros Ck0 Ps R;induction R as[|p s q u R IH Edge NE].
- split;[exact(lift_start Ps)|exact Ck0].
- destruct IH as(L & n & Ck).
pose proof(av_reached _ _ _ _ _ R)as At;pose proof(path_code _ _(proj1 M)_ _ At)as C.
destruct(RO p)eqn:Ro.
+ destruct(ro_step p s q u Ro Edge NE C L)as(Rq & Lu);split;[exact Lu|exists n;right;exact Rq].
+ destruct Ck as[Ck|Ck];[|congruence].
destruct(ck_step n p s q u Ck Ro Edge NE At L)as(Cq & Lu);split;[exact Lu|exact Cq].
Qed.
Corollary effect_sites_P q(x:state 64 F):(exists n,ck n root) ->P start ->reached_av(eff_B boundary)root start q x ->P x.
Proof using Type*.
intros Ck0 Ps R;pose proof(av_reached _ _ _ _ _ R)as At;pose proof(path_mapped _ _ _ _ M At)as Mx.
apply lift_get;[rewrite(proj2 Mx),(proj2 M);reflexivity|exact(reached_byte_order _ _ _ _ At)|exact(proj1(effect_sites q x Ck0 Ps R))].
Qed.
End effect_sites.
End Qzf0a.

Module PlacedSites.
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
Import Qz505 Qzf0a Qzf09.
Local Opaque guest_table guestAst evaluate dispatcher arithmetic_reader.
(* The operand-stack placement at every node reached from a checked root without entering a stack
   effect (stack_push, stack_pop, slot helpers) or an arithmetic reader: in particular at every reached
   stack_push call. Instantiates effect_sites with the placement invariant of placed_opcode_tables. *)
Definition placed_at {F}(ev:word 64)(x:state 64 F):=active_child x ev /\placed_stack x ev.
Section PlacedSites.
Context {F:Type}(root:prog 64)(start:state 64 F)(ev:word 64).
Hypothesis M:mapped start.
Hypothesis Fr:frame_record ev.






End PlacedSites.
End PlacedSites.

Module Qzf0c.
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
Import Qzc4 Qz1e8 Qz4d6 Qzee8 Qz4d0 Qz12c.
Import Qzee9 Qzeeb Qze14 Qz1e2 Qz489 Qz30f Qze0d Qze13 Qz483 Qz2ef Qz160 Qz133 Qz1dd.
Import Qzeec Qz4fb Qz4f9 Qz18e Qz4c7 Qzaf Qz2ce Qz96.
Import Qzef0.
Lemma opened_placed_stack {F}(s t:state 64 F)parent kind msg fp0 top0 len ret:
mapped s ->empty_word s ->active_child s parent ->continuation_word s ->has_word s(strlit "kind")kind ->has_word s(strlit "msg")msg ->
FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord fp0) ->FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord top0) ->
w2n fp0<=w2n top0 ->(w2n msg+176<=w2n fp0 \/w2n top0<=w2n msg) ->w2n msg+176<=dimword 64 ->
gas_cell s msg 120=panSem.Word len ->w2n len+63<dimword 64 ->
evaluate(function_body guestFn_frame_open,s)=(Some(panSem.Return ret),t) ->guest_arenas t ->
exists child rec,ret=ValWord child /\active_child t child /\FLOOKUP(globals t)(strlit "cur_cont")=Some(ValWord rec) /\scratchStart<=w2n rec /\w2n rec+104<=w2n child /\placed_stack t child /\gas_cell t child 16=panSem.Word(n2w 0).
Proof.
intros M Empty Parent Cont Kind Msg F0 T0 O Sep Room Len Fit Run (hp & fp & top & (Hp & Fp & Top) & _ & _ & Floor & Order & _).
destruct(frame_open_operand_stack s t parent kind msg fp0 top0 len ret M Empty Parent Cont Kind Msg F0 T0 O Sep Room Len Fit Run)
as(child & rec & base & -> & Ev & Cur & Arena & Below & Bank & _ & Ptr & Height & Cap).
destruct Arena as(f' & sp' & Fp' & Sp' & Left & Right).
rewrite Fp in Fp';injection Fp' as <-;rewrite Top in Sp';injection Sp' as <-.
exists child,rec;split;[reflexivity|split;[exact Ev|split;[exact Cur|split;[lia|split;[lia|split;[|exact Height]]]]]].
exists base,(n2w 0),(n2w 32),fp,top;split;[exact Ptr|split;[exact Height|split;[exact Cap|]]].
change(0<=32 /\0<32<=1024 /\scratchStart<=w2n base /\w2n base+32*32<=w2n child /\FLOOKUP(globals t)(strlit "scratch_ptr")=Some(ValWord top) /\FLOOKUP(globals t)(strlit "frame_mem_ptr")=Some(ValWord fp) /\scratchStart<=w2n fp /\w2n fp<=w2n top /\w2n top<=w2n child).
repeat split;try assumption;pose proof(w2n_lt child);lia.
Qed.
End Qzf0c.

Module Qzf0d.
Import Qz324.
Import Qze8c.
Import Qzd80.
Import Qz9f4 Qz2c4 Qz7b0.
Import Qze85 Qzd02.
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
Import Qza27 Qz1d6 Qze75 Qz9aa Qz9cb Qz9d5 Qz9d3 Qzd1a Qz822.
Import Qze76 Qzafb Qzd0e Qz9cc Qz9ca.
Import Qze77 Qze7a Qzdfc Qze7b.
Import Qze7c Qze8d Qzd71 Qzd5b Qzcfb Qzcf9 Qzcf0.
Import Qz34c Qz9f5 Qz9f6 Qzdde.

Import Qze92 Qzde9 Qze8f Qze13 Qzdea Qze94.
Import Qze9e.
Import Qz2c4.
Import Qzedc Qzede Qzedf Qzedd Qz312 Qzdaa Qzb05 Qzda3 Qzee6 Qz1bd.
Import Qz36b Qz361 Qz136 Qzda1 Qz362 Qz4f8 Qz2d0 Qz202 Qzdfe Qz257 Qzd9f.
Import Qzef0 Qzb4.
Lemma exception_stack_placement {F}(s t:state 64 F)ev rec err rv:
mapped s ->empty_word s ->active_child s ev ->frame_record ev ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->
w2n rec+104<=w2n ev ->placed_stack s ev ->has_word s(strlit "err")err ->evaluate(exception_fn,s)=(Some(panSem.Return rv),t) ->
active_child t ev /\FLOOKUP(globals t)(strlit "cur_cont")=Some(ValWord rec) /\empty_word t /\placed_stack t ev.
Proof.
intros M Empty Ev Fr Cur Gap (base & sp & cap & fp & top & B & S & C & Size & Limit & Floor & Fit & Hi & Lo & Low & Ordered & Top) Err Run.
set(helpers:=fun f=>bool_decide(f=strlit "refill_frame_state_gas") || bool_decide(f=strlit "frame_halt")).
assert(Keys:forall k,List.In k (List.map strlit ["scratch_ptr";"frame_mem_ptr";"evm_empty"]) ->FLOOKUP(globals t)k=FLOOKUP(globals s)k).
{ intros k In;refine(run_keeps_key k helpers _ (exception_fn,s)(proj1 M) _ _ _ Run);destruct In as[<-|[<-|[<-|[]]]];vm_compute;reflexivity. }
assert(Cells:handler_frame_cells ev)by(apply constructor_cells;rewrite <-(proj2 M);apply(scalar_frame_access s ev _ M Fr);[lia|reflexivity|lia|reflexivity]).
assert(Keep:forall i,List.In i [8;16;232] ->active_cell t ev rec (ev+n2w i)%w (gas_cell s ev i)).
{ intros i In;apply(mapped_handler_cell s t ev rec err rv _ _ M Empty (conj Ev(conj Cur eq_refl)) Gap Cells);[|exact Err|exact Run].
split.
- intros j Mask Eq;apply offset_equal in Eq;destruct In as[<-|[<-|[<-|[]]]],Mask as[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]];try discriminate Eq;try reflexivity.
- assert(I:i<=232)by(destruct In as[<-|[<-|[<-|[]]]];lia).
intro Eq;apply(f_equal w2n)in Eq;rewrite !frame_slot_offset in Eq by(pose proof(proj1 Cells);lia);lia. }
destruct(Keep 8 (or_introl eq_refl))as(Et & Ct & Bt).
split;[exact Et|split;[exact Ct|split;[destruct Empty as(w & Ew);exists w;rewrite Keys by(right;right;left;reflexivity);exact Ew|]]].
exists base,sp,cap,fp,top;unfold gas_cell;rewrite Bt,(proj2(proj2(Keep 16 ltac:(cbn;auto)))),(proj2(proj2(Keep 232 ltac:(cbn;auto)))),!Keys by(cbn;auto).
repeat first[assumption|split].
Qed.
End Qzf0d.

Module Qzf0e.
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
Import Qz2e6 Qz165 Qz164 Qzc4 Qz12c Qzf Qzd Qzb Qz203 Qzfa Qz6f Qz8a.
Import Qz356 Qz2e5 Qz206 Qz275 Qz2e4.
Import Qz18e Qz2d3 Qz190.
Import Qzb4 Qz352 Qz358.
Import Qz359.
Import Qz207 Qz2e7 Qz35a Qz35b Qz2db Qz1d0 Qz2dc.
Import Qz258 ProtectedGlobal Qz202 Qz35d Qz360 Qz35c.
Import Qz361 Qz362 Qz363 Qz357.
Import Qz36a Qz36b Qz1e Qz366 Qz2c6 Qz2d0 Qz96.
Import Qz36c Qz376 Qz374 Qz375 Qz2e8 Qz200 Qza1 Qza0 Qz377.
Import Qz136 Qz9c.
Local Opaque guestAst guest_table evaluate.
Import Qz964 Qzda3 Qzb05 ProtectedGlobal Qz257 Qzee1 Qzee4 Qzb Qz2ef Qz9b Qz1a0 Qzdfd Qzd80 Qzc4 Qz1e.
Import Parameters.

Import Qzef0 Qzee5 Qzf0d Qzd9f.
Definition startup_stack {F}(s:state 64 F)ev rec:=active_child s ev /\FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) /\empty_word s /\placed_stack s ev.
Lemma startup_stack_data {F}(s t:state 64 F)ev rec:memory_globals t=memory_globals s ->startup_stack s ev rec ->startup_stack t ev rec.
Proof.
intros E(V & C & B & P);pose proof(f_equal snd E:globals t=globals s)as G.
split;[unfold active_child in *;now rewrite G|split;[now rewrite G|split;[unfold empty_word in *;now rewrite G|exact(placed_stack_same_data s t ev E P)]]].
Qed.
Theorem quiet_start_stack {F}(s t:state 64 F) ev rec ret:
mapped s ->frame_record ev ->w2n rec+104<=w2n ev ->startup_stack s ev rec ->quiet_system_message s ev ->
evaluate(function_body guestFn_frame_start,s)=(Some(panSem.Return ret),t) ->startup_stack t ev rec.
Proof.
intros M Fr Gap Live Q Run;pose proof Live as(Ev & _).
destruct(frame_start_path _ _ _ (proj1 M) Run)as(en & z & before & last & Entry & C & Path & Tail & End).
assert(Pre:startup_stack before ev rec).
{ destruct Path as[(v & Body & Eq)|(v & handler & Body & Err & Eq & Hcode & Catch)].
- exact(startup_stack_data s before ev rec (eq_trans Eq (quiet_prologue_data s en z ev (Some(panSem.Return v)) M Ev Q Entry ltac:(discriminate) Body)) Live).
- destruct(caught_handler_body handler before v Hcode Err Catch)as(err & ls & u & rv & _ & Loc & Hand & Res).
set(st:=set_locals ls(dec_clock handler))in Hand.
assert(Hst:state_frame st=state_frame z)by exact Eq.
assert(Men:mapped en)by(change(mapped(state_frame en));rewrite Entry;exact M).
assert(Mst:mapped st)by(change(mapped(state_frame st));rewrite Hst;exact(mapped_preserved _ _ _ _ Body Men)).
pose proof(quiet_prologue_data s en z ev (Some(panSem.Exception(strlit "EvmErr")v)) M Ev Q Entry ltac:(discriminate) Body)as Same.
destruct(startup_stack_data s st ev rec (eq_trans(f_equal (@memory_globals F) Hst) Same) Live)as(V & R & B & P).
exact(startup_stack_data u before ev rec (f_equal (@memory_globals F) Res) (exception_stack_placement st u ev rec err rv Mst B V Fr R Gap P Loc Hand)). }
apply(startup_stack_data last t ev rec End);destruct Pre as(V & R & B & base & sp & cap & fp & top & Ptr & Sp & Cap & Rest).
destruct(startup_tail_writes _ _ _ _ R Tail)as(Gl & Keep).
assert(W:forall i,i<=232 ->gas_cell last ev i=gas_cell before ev i).
{ intros i Small;unfold gas_cell;destruct Keep as[Eq|(_ & Safe)];[now rewrite Eq|apply Safe].
intro Eq;apply(f_equal w2n)in Eq;destruct Fr as(_ & Fit & _);change(w2n ev+280<=2965299200)in Fit.
rewrite !frame_slot_offset in Eq by(change(dimword 64)with 18446744073709551616;lia);lia. }
split;[unfold active_child in *;now rewrite Gl|split;[now rewrite Gl|split;[unfold empty_word in *;now rewrite Gl|]]].
exists base,sp,cap,fp,top;rewrite !W by lia;rewrite Gl;auto 8.
Qed.
End Qzf0e.

Module Qzf0f.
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
Import Qzd Qzb Qzf Qzb0 Qz6f Qzeb Qz19e Qz1b5 Qz1ae Qz1e Qzfc Qz175 Qz191 Qz12c Qzc4.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz1a0 Qz19b Qz96 Qz9b Qz9c Qz9d Qz99 Qzc7 Qzc4 Qz8a Qzf Qzd Qz19d Qz199 Qzb4 Qz197 Qz22 Qz136 Qzfe Qzd5.
Import Qz19c Qzd6 Qz1b5 Qz1b6 Qz1b9.
Import Qz1ba.
Import Qz1bb Qz1b7.
Import Qz195 Qz19a.
Import Qz1bd Qz1bc.
Import Qz1be Qz1bf.
Import Qz1c0.
Import Qz510.
Import Qz511 Qz1ad Qz1b8 Qz19f Qz192 Qza0.
Import Qz519 Qz517 Qz1ac Qz1a1 Qz51d Qz51c Qz1ab.
Import Parameters.
Import Qz51e Qz525 Qz524 Qz1aa.
Import Qz198 Qz52c Qz515.
Import Qza0f Qza10 Qza0d Qza0e Qza0c.
Import alignment.
Import Qza12 Qza13 Qzd81 Qze03 Qza0f Qze19 Qze02 Qzd80 Qzc45 Qz19f.
Import Qzd90 Qz53c Qz55d Qz531 Qze1a Qze1b Qze1c Qza0d Qze1e Qz53d Qz318 Qze00 Qze24 Qz537.
Import Qz568 Qz569 Qz564 Qz566 Qz1b7 Qze3a Qz592 Qzdbe.
Import Qze1f Qze40 Qze41 Qze3b.
Import Qz819 Qze53 Qze55.
Definition read_table_word {F}(s:state 64 F)tab off:word 64:=theWord(gas_cell s tab off).
Definition read_table_instance {F}(s:state 64 F)tab:=Build_table_instance tab(w2n(read_table_word s tab 0))(w2n(read_table_word s tab 8)/8)
(Build_table_arrays(read_table_word s tab 32)(read_table_word s tab 40)(read_table_word s tab 48)(w2n(read_table_word s tab 80)/2)).
Lemma read_reusable_instance {F}(s:state 64 F)hp r:
reusable_instance_ready s hp r ->read_table_instance s(table_address r)=r.
Proof.
destruct r as[tab size lanes [ks ns ord half]];intros(_ & _ & _ & Min & _ & _ & _ & _ & pos & next & live & slots & Lay & Head & _).
change(insertion_table_layout s tab ks ns ord pos size(8*lanes)(2*half))in Lay.
destruct Lay as((HR & NR & OR) & KL & KN & P & W & (_ & Len) & (_ & Str) & (_ & Keys) & (_ & Nodes) & _ & (_ & Order)).
change(node_header s tab(pool_head slots)next(2*half)(8*lanes))in Head.
pose proof(proj2(Head 80 (n2w(2*half))ltac:(auto)))as Cap.
unfold read_table_instance,read_table_word;cbn[table_address];rewrite Len,Str,Keys,Nodes,Order,Cap.
cbn[theWord];change(w2n heap_limit)with 2952790016 in OR.
assert(Bounds:size<dimword 64 /\8*lanes<dimword 64 /\2*half<dimword 64).
{ change(dimword 64)with 18446744073709551616;nia. }
rewrite !w2n_n2w;repeat rewrite N.mod_small by lia.
replace(8*lanes/8)with lanes by lia;replace(2*half/2)with half by lia;reflexivity.
Qed.
Lemma reusable_address_unique {F}(s:state 64 F)hp stop a b:
reusable_instance_ready s hp a ->reusable_instance_ready s stop b ->table_address a=table_address b ->a=b.
Proof. intros A B Same;rewrite <-(read_reusable_instance s hp a A),<-(read_reusable_instance s stop b B);now rewrite Same. Qed.
End Qzf0f.

Module Qzf10.
Import Qz84b Qz84d.
Import alignment.
Import Qz847 Qza01.
Import Qzd78.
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
Import Qz45f Qz12c Qzb Qzb0 Qzc4 Qz9fb Qz9fa.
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
Import Qzd73 Qza12 Qzd02 Qzcef Qzd74 Qzd69 Qzd6c.
Import Qzc42 Qz89e Qzd75 Qz5bd Qza0c.
Import Qzd76 Qzd79 Qzd7b.
Import Qzd7c Qzd7d Qzd7f.
Import Qza0f.
Import Qz769 Qze2a Qze32 Qze29 Qzc45 Qzd80 Qzd81 Qz1a0 Qz96 Qz518.
Definition linked_access_group {F}(s:state 64 F) hp msg (other:list table_instance):=
exists account storage, List.Forall2(represents_block_row s msg)message_access_rows [account;storage] /\
linked_or_empty s account /\linked_or_empty s storage /\
exists owns,reusable_instance_group s hp owns(other++[account;storage]) /\
List.NoDup(map table_address(other++[account;storage])).
Lemma linked_access_snapshot {F}(s:state 64 F) hp msg child other:
linked_access_group s hp msg other ->
load_table(memory s)child 168=load_table(memory s)msg 152 ->
load_table(memory s)child 176=load_table(memory s)msg 160 ->
exists account storage,table_address account=load_table(memory s)child 168 /\table_address storage=load_table(memory s)child 176 /\
table_bytes account=20 /\table_bytes storage=52 /\truncate_row s hp account /\truncate_row s hp storage /\
apart_from(instance_segments storage)account.
Proof.
intros(a & b & Rows & A & B & owns & (Items & Apart) & Unique) Ca Cb.
inversion Rows as[|? ? ? ? RA Rest];subst;inversion Rest as[|? ? ? ? RB End];subst.
destruct RA as((Da & Sa) & Wa & _),RB as((Db & Sb) & Wb & _).
change(gas_cell s msg 152=Word(table_address a))in Sa.
change(gas_cell s msg 160=Word(table_address b))in Sb.
assert(Ia:List.In a (other++[a;b]))by(apply in_or_app;right;simpl;auto).
assert(Ib:List.In b (other++[a;b]))by(apply in_or_app;right;simpl;auto).
assert(Ne:table_address a<>table_address b).
{ rewrite map_app in Unique;change(List.NoDup(map table_address other++[table_address a;table_address b]))in Unique.
apply(List.NoDup_remove_2 (map table_address other)[table_address b](table_address a))in Unique.
intro E;apply Unique;apply in_or_app;right;cbn;auto. }
exists a,b;rewrite Ca,Cb;unfold load_table,gas_cell in *;rewrite Sa,Sb.
repeat first[reflexivity|exact Wa|exact Wb|exact A|exact B|apply(proj1(Items a Ia))|apply(proj1(Items b Ib))|exact(Apart a b Ia Ib Ne)|split].
Qed.
End Qzf10.

Module Qzf11.
Import Qz84b Qz84d.
Import alignment.
Import Qz847 Qza01.
Import Qzd78.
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
Import Qz45f Qz12c Qzb Qzb0 Qzc4 Qz9fb Qz9fa.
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
Import Qzd73 Qza12 Qzd02 Qzcef Qzd74 Qzd69 Qzd6c.
Import Qzc42 Qz89e Qzd75 Qz5bd Qza0c.
Import Qzd76 Qzd79 Qzd7b.
Import Qzd7c Qzd7d Qzd7f.
Import Qza0f.
Import Qz769 Qze2a Qze32 Qze29 Qzc45 Qzd80 Qzd81 Qz1a0 Qz96 Qz518.
Import Qzf10 Qze6d Qze6c Qze73 Qzdff Qz819.
Definition child_table_region(child:word 64)(b:word 64)(n:N):=b=child /\n=280.
Definition child_access_rows {F}(s:state 64 F)hp child account storage:=
table_address account=load_table(memory s)child 168 /\table_address storage=load_table(memory s)child 176 /\
table_bytes account=20 /\table_bytes storage=52 /\truncate_row s hp account /\truncate_row s hp storage /\
apart_from(instance_segments storage)account /\apart_from(child_table_region child)account /\apart_from(child_table_region child)storage.
Lemma older_instance_apart_child {F}(s:state 64 F)floor r child:
reusable_instance_ready s floor r ->w2n floor<=w2n child ->apart_from(child_table_region child)r.
Proof.
intros(Base & Width & Wide & Contents) Low b len c n [-> ->] Seg;right.
destruct(reusable_table_contents_segments s floor _ _ _ _ Contents Base Wide c n Seg)as(_ & _ & End);lia.
Qed.


Lemma reached_child_rows_supply_entries {F}(start:state 64 F):
(forall s child,reached Qz15.entry_call start(function_body guestFn_rollback_child_access)s ->
has_word s(strlit "child")child ->exists hp a b,w2n child+280<=dimword 64 /\child_access_rows s hp child a b) ->
separated_rollback_entry_rows start.
Proof.
intros All s child At C;destruct(All s child At C)as(hp & a & b & Room & Pa & Pb & Wa & Wb & Ra & Rb & Sep & ChildA & ChildB).
exists hp,a,b;exact(conj(proj1(child_rollback_cells_apart a child Room ChildA))(conj Pa(conj Pb(conj Wa(conj Wb(conj Ra(conj Rb Sep))))))).
Qed.
End Qzf11.

Module Qzf12.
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
Import Qzd Qzb Qzf Qzb0 Qz6f Qzeb Qz19e Qz1b5 Qz1ae Qz1e Qzfc Qz175 Qz191 Qz12c Qzc4.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz1a0 Qz19b Qz96 Qz9b Qz9c Qz9d Qz99 Qzc7 Qzc4 Qz8a Qzf Qzd Qz19d Qz199 Qzb4 Qz197 Qz22 Qz136 Qzfe Qzd5.
Import Qz19c Qzd6 Qz1b5 Qz1b6 Qz1b9.
Import Qz1ba.
Import Qz1bb Qz1b7.
Import Qz195 Qz19a.
Import Qz1bd Qz1bc.
Import Qz1be Qz1bf.
Import Qz1c0.
Import Qz510.
Import Qz511 Qz1ad Qz1b8 Qz19f Qz192 Qza0.
Import Qz519 Qz517 Qz1ac Qz1a1 Qz51d Qz51c Qz1ab.
Import Parameters.
Import Qz51e Qz525 Qz524 Qz1aa.
Import Qz198 Qz52c Qz515.
Import Qza0f Qza10 Qza0d Qza0e Qza0c.
Import alignment.
Import Qza12 Qza13 Qzd81 Qze03 Qza0f Qz592 Qze19 Qze02 Qzd80 Qzc45.
Import Qzd90 Qz53c Qz55d Qz531 Qze1a Qze1b Qze1c Qza0d Qze1e Qz53d Qz318 Qze00 Qze24 Qz537.
Import Qze25 Qze2c Qze29 Qze1f.
Import Qze2d Qz19f Qz525.
Import Qze2e Qze2f Qze32 Qze2a.
Import Qze33 Qz55b.
Import Qze35 Qze52 Qze4e Qze51 Qz80c Qz80b Qz817.
Import Qze59 Qze5d Qz819 Qz5be Qze34.
Import Qz9a2 Qzdff Qze5e.
Import Qze61.
Import Qze65 Qze62.
Theorem reusable_set_segment {F}(s t:state 64 F)hp r key value ret:
let a:=table_arrays_at r in let tab:=table_address r in let size:=table_bytes r in let cap:=array_capacity a in
reusable_instance_ready s hp r ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->
mapped s ->has_word s(strlit "t")tab ->has_word s(strlit "key")key ->
has_word s(strlit "value")value ->evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
forall base bytes cell,88<=w2n base ->24<=bytes ->w2n base+bytes<=w2n hp ->table_outside_segment base bytes tab(array_keys a)(array_nodes a)(array_order a)cap(Qza12.table_stride r) ->contained_word base bytes cell ->memory t cell=memory s cell.
Proof.
intros a tab size cap Ready Heap Limit M T K V Run base bytes cell LowBase Len Top Apart Own.
pose proof Ready as(Low & Width & Wide & Min & Ak & An & Ao & End & pos & frontier & live & slots & Lay & Head & Pool & Bal & Nx & Bound & Shape).
destruct Shape as[(_ & Empty & _)|(Pos & root & tag & Routed)].
- exact(empty_set_preserves_segment s t hp r _ ret Ready Empty M T V Run base bytes cell Apart Own).
- change(0<w2n frontier<=cap)in Nx;destruct slots as[|i rest].
+ assert(Room:w2n pos<cap)by(unfold pool_balance in Bal;assert(E:(w2n pos=?0)=false)by(apply N.eqb_neq;lia);rewrite E in Bal;cbn[length]in Bal;lia).
pose proof Lay as((HR & NR & OR) & KL & KN & _);change(w2n(array_order a)+(cap+1)*8<=w2n hp)in End.
assert(Floor:w2n tab+88<=w2n hp)by(change(w2n tab+88<=w2n(array_nodes a))in HR;change(w2n(array_nodes a)+(cap+1)*32<=w2n(array_order a))in NR;lia).
assert(MinCap:2<=cap)by(change(1<=array_half a)in Min;unfold cap,array_capacity;lia).
assert(Rdy:ready_routed_table s tab(array_keys a)(array_nodes a)(array_order a)size(Qza12.table_stride r)cap pos frontier)by(split;[exact(conj Lay Head)|exists root,live,tag;auto]).
assert(Bounds:0<w2n frontier /\w2n frontier<=cap+1 /\(w2n frontier<=cap ->w2n pos<cap))by(repeat split;lia).
exact(setter_segment_frame s t tab(array_keys a)(array_nodes a)(array_order a)pos size(Qza12.table_stride r)cap frontier hp key value ret base bytes M Heap Floor Limit MinCap T K V (or_intror(conj Width(conj Rdy Bounds))) LowBase Len Top Apart Run cell Own).
+ refine(public_routed_pool_frame s t r pos frontier live tag i rest root (Word value) key ret Low An Pos _ M T V K Width Run base bytes cell Apart Own).
exact(conj Lay(conj Head(conj Pool(conj Bal(conj Nx(conj Bound Routed)))))).
Qed.
End Qzf12.

Module Qzf13.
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
Import Qzd Qzb Qzf Qzb0 Qz6f Qzeb Qz19e Qz1b5 Qz1ae Qz1e Qzfc Qz175 Qz191 Qz12c Qzc4.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz1a0 Qz19b Qz96 Qz9b Qz9c Qz9d Qz99 Qzc7 Qzc4 Qz8a Qzf Qzd Qz19d Qz199 Qzb4 Qz197 Qz22 Qz136 Qzfe Qzd5.
Import Qz19c Qzd6 Qz1b5 Qz1b6 Qz1b9.
Import Qz1ba.
Import Qz1bb Qz1b7.
Import Qz195 Qz19a.
Import Qz1bd Qz1bc.
Import Qz1be Qz1bf.
Import Qz1c0.
Import Qz510.
Import Qz511 Qz1ad Qz1b8 Qz19f Qz192 Qza0.
Import Qz519 Qz517 Qz1ac Qz1a1 Qz51d Qz51c Qz1ab.
Import Parameters.
Import Qz51e Qz525 Qz524 Qz1aa.
Import Qz198 Qz52c Qz515.
Import Qza0f Qza10 Qza0d Qza0e Qza0c.
Import alignment.
Import Qza12 Qza13 Qzd81 Qze03 Qza0f Qz592 Qze19 Qze02 Qzd80 Qzc45.
Import Qzd90 Qz53c Qz55d Qz531 Qze1a Qze1b Qze1c Qza0d Qze1e Qz53d Qz318 Qze00 Qze24 Qz537.
Import Qze25 Qze2c Qze29 Qze1f.
Import Qze2d Qz19f Qz525.
Import Qze2e Qze2f Qze32 Qze2a.
Import Qze33 Qz55b.
Import Qze52 Qze4e Qze51 Qz80c Qz80b Qz817.
Import Qze59 Qze5d Qz819 Qz5be Qze34.
Import Qze67 Qze68 Qze35 Qzdff Qze5e.
Import Qze01.
Import Qze6b Qze6c Qz769.

Import Qzf12 Qze66 Qzf11 Qze6a Qze6d.
Theorem nonwarm_set_child_rows {F}(s t:state 64 F)hp child account storage target key value ret:
child_access_rows s hp child account storage ->frame_record child ->
reusable_instance_ready s hp target ->apart_from(instance_segments account)target ->apart_from(instance_segments storage)target ->
heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->mapped s ->has_word s(strlit "t")(table_address target) ->
has_word s(strlit "key")key ->has_word s(strlit "value")value ->
evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
child_access_rows t hp child account storage.
Proof.
intros(Pa & Pb & Wa & Wb & Ra & Rb & Apart & Ca & Cb) Fr Ready Aa Ab Ptr Limit M T K V Run.
pose proof(reusable_set_segment s t hp target key value ret Ready Ptr Limit M T K V Run)as W.
pose proof(reusable_set_high s t hp target key value ret Ready Ptr Limit M T K V Run)as High.
assert(P:forall r,truncate_row s hp r ->apart_from(instance_segments r)target ->truncate_row t hp r).
{ intros r R Sep;apply(truncate_row_segments s t hp r R (proj1(evaluate_invariants _ _ _ _ Run))(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Run))))).
pose proof R as((Base & Width & Wide & Contents) & _).
intros b n x Seg Own;destruct(reusable_table_contents_segments s hp _ _ _ _ Contents Base Wide b n Seg)as(Low & Len & Top).
exact(W b n x Low Len Top(proj1(apart_as_segments _ _)Sep b n Seg)Own). }
assert(Keep:forall off,off<=176 ->load_table(memory t)child off=load_table(memory s)child off).
{ intros off Small;unfold load_table;f_equal;apply High;destruct Fr as(Low & End & _);change(w2n heap_limit<=w2n child)in Low;change(w2n child+280<=2965299200)in End;rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia. }
unfold child_access_rows;rewrite !Keep by lia;exact(conj Pa(conj Pb(conj Wa(conj Wb(conj(P _ Ra Aa)(conj(P _ Rb Ab)(conj Apart(conj Ca Cb)))))))).
Qed.
End Qzf13.

Module Qzf14.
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
Import Qzd8b.
Import Qzd80 Qzd7d.
Import Qzd8c.
Import Qz192 Qzd8d Qze01 Qze00 Qzd81 Qzdff Qza0f Qz2da Qze02 Qz5cc ProtectedGlobal Qz257.
Definition delete_family:=member_name(List.map strlit ["htab_find_leaf";"memeq"]).
Definition delete_keeps k:=forallb(Qz257.entry_ok k delete_family)(functions guestAst) && keeps_key k delete_family(function_body guestFn_htab_del).
Lemma delete_globals_checked:List.forallb delete_keeps(List.map strlit ["bs";"ts";"heap_ptr";"cur_cont"])=true.
Proof. vm_compute;reflexivity. Qed.
Lemma delete_global_read {F}(s t:state 64 F)k ret:List.In k(List.map strlit ["bs";"ts";"heap_ptr";"cur_cont"]) ->
code s=guest_table ->evaluate(function_body guestFn_htab_del,s)=(Some(panSem.Return ret),t) ->FLOOKUP(globals t)k=FLOOKUP(globals s)k.
Proof.
intros I C E;pose proof delete_globals_checked as Check;rewrite forallb_forall in Check;specialize(Check k I).
apply Bool.andb_true_iff in Check as(Closed & Body);exact(run_keeps_key k delete_family Closed (_,s) C Body _ _ E).
Qed.
Import Qze5e Qze33 Qze5d Qz19f Qze2a Qze32.
Import Qz136 Qzf0f Qzf11 Qzf13 Qz769.
Lemma rebase_child_rows {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first child floor a b:
runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->child_access_rows s floor child a b ->
load_table(memory s)child 168=load_table(memory s)msg 152 ->load_table(memory s)child 176=load_table(memory s)msg 160 ->
exists hp,heap_ptr_at s hp /\aligned 3 hp /\w2n hp<=w2n heap_limit /\child_access_rows s hp child a b.
Proof.
intros(hp & old & fresh & warm & H & Al & Limit & Bsf & Txf & Floor & Top & First & Bs & Ts & Block & Tx & Warm & Group & Unique & Bounds) C Ac St.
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
exists hp;split;[exact H|split;[exact Al|split;[exact Limit|]]].
unfold child_access_rows;rewrite Ac,St;unfold load_table;rewrite Sa,Sb;split;[exact Pa|split;[exact Pb|]].
rewrite <-Aeq in Aready;rewrite <-Beq in Bready;exact(conj Wa(conj Wb(conj(conj Aready(proj2 Ra))(conj(conj Bready(proj2 Rb))(conj Apart(conj Ca Cb)))))).
Qed.
End Qzf14.

Module Qzf15.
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
Definition stack_tables_state {F}(s:state 64 F)ev rec bs pl rows n bo arr tx log builder msg fence first:=
active_child s ev /\FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) /\empty_word s /\placed_stack s ev /\active_message_tables s bs pl rows n bo arr tx log builder msg fence first.
End Qzf15.

Module Qzf16.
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
Theorem driver_continuing_invariant {F}(Live Result:state 64 F->Prop)(s t:state 64 F)rv lower:
(forall x y:state 64 F,state_frame y=state_frame x ->Live x ->Live y) ->
(forall x y:state 64 F,state_frame y=state_frame x ->Result x ->Result y) ->
Live s ->Result s ->
(forall x y j,reached driver s frame_iteration x ->evaluate(frame_iteration,x)=(None,y) ->
source_work statement_steps frame_iteration x=Some j ->lower<=clock y ->Live x ->
Result y /\(enters_loop frame_guard y=true ->Live y)) ->
evaluate(driver,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->Result t.
Proof.
intros Lf Rf L0 R0 Step Run Time;destruct(source_work_total statement_steps driver s)as(k & W).
destruct(run_frames_trace s t rv k Run W)as(fin & j & Trace & End & _);apply(Rf fin t End).
assert(Keep:forall u z n,frame_trace u z n ->reached driver s frame_loop u ->Result u ->(enters_loop frame_guard u=true ->Live u) ->Result z).
{ intros u z n Tr;induction Tr as[x Off|x y z j' rest On Iter Cost Tail IH];intros At Before More;[exact Before|].
destruct(frame_loop_enter x On)as(w & Guard & NZ & Cl).
pose proof(reached_child _ _ _ _ _ _ At (while_body_run _ _ _ w Guard NZ Cl))as Inside.
pose proof(inner_exit_after_outer _ _ _ _ Inside)as Clock;rewrite Run,Iter in Clock;cbn[snd]in Clock.
destruct(Step (dec_clock x)y j' Inside Iter Cost ltac:(lia) (Lf x (dec_clock x) eq_refl (More On)))as(R & L).
apply IH;[eapply reached_child;[exact At|apply(while_next_run _ _ _ w None y Guard NZ Cl Iter (or_introl eq_refl))]|exact R|exact L]. }
apply(Keep _ _ _ Trace (reaches_frame_loop s));[exact(Rf s (initial_frames s) eq_refl R0)|intros _;exact(Lf s (initial_frames s) eq_refl L0)].
Qed.
End Qzf16.

Module Qzf17.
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
Import Qza1 Qz2d2 Qz1e Qz2c6.
Import Qz2d0 Qz2d4 Qz373.
Import Qz375 Qz202 Qza0 Qz378 Qz36a Qz352.
Import Qz4b9 Qz4bc Qz285 Qz2e8.
Import Qz180.
Import Qz4bf Qz4be Qz4c0 Qz4c1 Qz357.
Import Qz4c5 Qz1e8 Qz48a Qz48b Qz36b Qz164 Qz273 Qz1e0 Qza2 Qz166 Qz190.
Import Qz4c7 Qz4c8.
Import Qz4c9.
Import Qz19d Qz1b8 Qzfe Qz22 Qzd5 Qz9c Qz4bd.
Import Qz4ca Qz9a Qz8a.
Import Qz4cb Qz4cc.
Import Qz4cd Qz171.
Import Qz4d1 Qz4d4 Qz4d7.
Import Qz1e6.
Import Qz4fe.
Import Qz500 Qz1ee Qz9b Qz2ce.
Import Qz506 Qz504 Qz502 Qz4c6 Qz6e2 Qz4ff.
Import Qz6e9.
Import Qz6f2 Qz6f1 Qz503 Qz505.
Lemma evaluated_byte_order {F}p(s t:state 64 F)r:evaluate(p,s)=(r,t) ->be t=be s.
Proof. intro E;exact(proj1(proj2(proj2(evaluate_invariants _ _ _ _ E)))). Qed.
Lemma immediate_buffer_allocated_order {F} (s t:state 64 F) hp n ret:
mapped s ->FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->w2n hp<=w2n heap_limit ->has_word s(strlit "nbytes")n ->
evaluate(immediate_suffix,s)=(Some(panSem.Return ret),t) ->
exists (x last:state 64 F),be x=be s /\mapped x /\memory x=memory s /\globals x=globals s |+ (strlit "heap_ptr",ValWord(heap_next hp(n2w 32))) /\
has_word x(strlit "mark")hp /\has_word x(strlit "tmp")hp /\has_word x(strlit "nbytes")n /\
w2n hp+32<=w2n heap_limit /\evaluate(immediate_buffer,x)=(Some(panSem.Return ret),last) /\memory_globals t=memory_globals last.
Proof.
intros M Hp Hcap N E;destruct(returned_bind_state _ _ _ _ _ _ _ _ E) as (vs & pc & ls & sh & v & u & z & A & L & Mark & Rest & ->);injection A as <-.
assert(Fn:FLOOKUP(code s)(strlit "heap_mark")=Some([],(panLang.Return(Var Global(strlit "heap_ptr")),One))) by(rewrite(proj1 M);exact heap_mark_entry).
pose proof(mark_keeps_memory s u _ _ _ _ _ _ Fn L Mark) as Mu.
destruct(mark_binding_return _ _ _ _ _ s u _ _ Fn Hp L Mark) as (Gu & Cu & ->).
destruct(returned_bind_state _ _ _ _ _ _ _ _ Rest) as (vs & b & ls' & sh' & v & mid & last & Args & Look & Alloc & Tail & ->);injection Args as <-.
unfold lookup_code in Look;change(code(set_var _ _ _)) with (code u) in Look;rewrite Cu,(proj1 M),alloc_lookup_fields in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Alloc with evaluate(_,?st)=_=>set(entry:=st) in Alloc end.
destruct(heap_alloc_return entry mid (n2w 32) v (eq_trans Cu(proj1 M)) eq_refl Alloc) as (p & Ptr & Fits & Top & -> & Mm & Gm).
change(FLOOKUP(globals u)(strlit "heap_ptr")=Some(ValWord p)) in Ptr;rewrite Gu,Hp in Ptr;injection Ptr as <-.
lazymatch type of Tail with evaluate(_,?st)=_=>exists st,last end.
split;[exact(eq_trans(evaluated_byte_order _ _ _ _ Alloc)(evaluated_byte_order _ _ _ _ Mark))|].
assert(Map:mapped mid) by(exact(mapped_preserved _ _ _ _ Alloc (mapped_preserved _ _ _ _ Mark M):mapped mid)).
split;[exact Map|split;[exact(eq_trans Mm Mu)|split;[change(globals mid=globals s |+ (strlit "heap_ptr",ValWord(heap_next hp(n2w 32))));rewrite Gm;change(globals entry) with (globals u);rewrite Gu;reflexivity|]]].
repeat first[exact Tail|reflexivity|split|unfold has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact N|exact(N.le_trans _ _ _ (Fits Hcap) Top)].
Qed.
Lemma immediate_buffer_return_order {F} (s t:state 64 F) dst n mark ret:
mapped s ->has_word s(strlit "tmp")dst ->has_word s(strlit "nbytes")n ->has_word s(strlit "mark")mark ->w2n n<=32 ->
w2n dst+32<dimword 64 ->evaluate(immediate_buffer,s)=(Some(panSem.Return ret),t) ->
exists (x z:state 64 F),be x=be s /\mapped x /\globals x=globals s |+ (strlit "heap_ptr",ValWord mark) /\unchanged_around_bytes s x (w2n dst)(w2n n) /\
evaluate(immediate_push_end,x)=(Some(panSem.Return ret),z) /\memory_globals t=memory_globals z.
Proof.
intros M D N Mk Size Room Run.
lazymatch eval hnf in immediate_buffer with Seq ?p ?q=>destruct(seq_return_after p q s t ret (fun a b w R=>frame_statement_exit p eq_refl a b w R) Run) as (u & Read & Body) end.
lazymatch type of Read with evaluate(Call _ _ [?a;?b;?c;?d;?e],_)=_=>destruct(buffer_call_range s u a b c d e n dst (proj1 M) N D ltac:(change(dimword 64) with 18446744073709551616;lia) ltac:(lia) Read) as (Lu & Gu & W) end.
destruct(returned_bind_state _ _ _ _ _ _ _ _ Body) as (vs & pc & ls & sh & v & y & z & _ & Look & Decode & Rest & ->).
assert(Cu:code u=guest_table) by(exact(eq_trans(evaluate_code_invariant _ _ _ _ Read)(proj1 M))).
rewrite Cu in Look;assert(Ok:arithmetic_reader 5 (strlit "u256_from_be")=true) by(vm_compute;reflexivity).
pose proof(arithmetic_reader_sound 5 _ Ok _ _ _ _ Look (set_locals ls(dec_clock u)) y _ Cu Decode) as Same;injection Same as Mem Gy.
lazymatch type of Rest with evaluate(Seq ?p ?q,?st)=_=>set(entry:=st) in Rest;destruct(seq_return_after p q entry z ret (fun a b w R=>frame_statement_exit p eq_refl a b w R) Rest) as (x & Release & Tail) end.
assert(Ce:code entry=guest_table) by(exact(eq_trans(evaluate_code_invariant _ _ _ _ Decode) Cu)).
assert(Me:has_word entry(strlit "mark")mark) by(unfold entry,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE,Lu;exact Mk).
destruct(release_mark_effect entry x mark Ce Me Release) as (_ & Mx & Gx).
exists x,z;split;[exact(eq_trans(evaluated_byte_order _ _ _ _ Release)(eq_trans(evaluated_byte_order _ _ _ _ Decode)(evaluated_byte_order _ _ _ _ Read)))|].
split;[exact(mapped_preserved _ _ _ _ Release (mapped_preserved _ _ _ _ Decode (mapped_preserved _ _ _ _ Read M)):mapped x)|].
split;[rewrite Gx;change(globals entry) with (globals y);change(globals y=globals u) in Gy;rewrite Gy,Gu;reflexivity|split;[|auto]].
intros a H;rewrite Mx;change(memory y a=memory s a);rewrite Mem;exact(W a H).
Qed.
Lemma immediate_alloc_exception_order {F} (s t:state 64 F) hp n ret:
mapped s ->FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->w2n hp<=w2n heap_limit ->has_word s(strlit "nbytes")n ->
evaluate(immediate_suffix,s)=(Some(Exception(strlit "EvmErr")ret),t) ->
exists (x last:state 64 F),be x=be s /\mapped x /\memory x=memory s /\globals x=globals s |+ (strlit "heap_ptr",ValWord(heap_next hp(n2w 32))) /\
has_word x(strlit "mark")hp /\has_word x(strlit "tmp")hp /\has_word x(strlit "nbytes")n /\
w2n hp+32<=w2n heap_limit /\evaluate(immediate_buffer,x)=(Some(Exception(strlit "EvmErr")ret),last) /\memory_globals t=memory_globals last.
Proof.
intros M Hp Hcap N E;destruct(push_helper_bind_exception _ _ (strlit "heap_mark") _ _ _ _ _ ltac:(cbn;tauto) (proj1 M) E) as (vs & pc & ls & sh & v & u & z & A & L & Mark & Rest & ->);injection A as <-.
assert(Fn:FLOOKUP(code s)(strlit "heap_mark")=Some([],(panLang.Return(Var Global(strlit "heap_ptr")),One))) by(rewrite(proj1 M);exact heap_mark_entry).
pose proof(mark_keeps_memory s u _ _ _ _ _ _ Fn L Mark) as Mu.
destruct(mark_binding_return _ _ _ _ _ s u _ _ Fn Hp L Mark) as (Gu & Cu & ->).
destruct(push_helper_bind_exception _ _ (strlit "alloc") _ _ (set_var(strlit "mark")(ValWord hp)(set_locals(locals s)u)) _ _ ltac:(cbn;tauto) (eq_trans Cu(proj1 M)) Rest) as (vs & b & ls' & sh' & v & mid & last & Args & Look & Alloc & Tail & ->);injection Args as <-.
unfold lookup_code in Look;change(code(set_var _ _ _)) with (code u) in Look;rewrite Cu,(proj1 M),alloc_lookup_fields in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Alloc with evaluate(_,?st)=_=>set(entry:=st) in Alloc end.
destruct(heap_alloc_return entry mid (n2w 32) v (eq_trans Cu(proj1 M)) eq_refl Alloc) as (p & Ptr & Fits & Top & -> & Mm & Gm).
change(FLOOKUP(globals u)(strlit "heap_ptr")=Some(ValWord p)) in Ptr;rewrite Gu,Hp in Ptr;injection Ptr as <-.
lazymatch type of Tail with evaluate(_,?st)=_=>exists st,last end.
split;[exact(eq_trans(evaluated_byte_order _ _ _ _ Alloc)(evaluated_byte_order _ _ _ _ Mark))|].
assert(Map:mapped mid) by(exact(mapped_preserved _ _ _ _ Alloc (mapped_preserved _ _ _ _ Mark M):mapped mid)).
split;[exact Map|split;[exact(eq_trans Mm Mu)|split;[change(globals mid=globals s |+ (strlit "heap_ptr",ValWord(heap_next hp(n2w 32))));rewrite Gm;change(globals entry) with (globals u);rewrite Gu;reflexivity|]]].
repeat first[exact Tail|reflexivity|split|unfold has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact N|exact(N.le_trans _ _ _ (Fits Hcap) Top)].
Qed.

Lemma immediate_buffer_exception_order {F} (s t:state 64 F) dst n mark ret:
mapped s ->has_word s(strlit "tmp")dst ->has_word s(strlit "nbytes")n ->has_word s(strlit "mark")mark ->w2n n<=32 ->
w2n dst+32<dimword 64 ->evaluate(immediate_buffer,s)=(Some(Exception(strlit "EvmErr")ret),t) ->
exists (x z:state 64 F),be x=be s /\mapped x /\globals x=globals s |+ (strlit "heap_ptr",ValWord mark) /\unchanged_around_bytes s x (w2n dst)(w2n n) /\
evaluate(immediate_push_end,x)=(Some(Exception(strlit "EvmErr")ret),z) /\memory_globals t=memory_globals z.
Proof.
intros M D N Mk Size Room Run.
lazymatch eval hnf in immediate_buffer with Seq ?p ?q=>destruct(push_helper_seq_exception (strlit "buffer_read") _ q s t ret ltac:(cbn;tauto) (proj1 M) Run) as (u & Read & Body) end.
lazymatch type of Read with evaluate(Call _ _ [?a;?b;?c;?d;?e],_)=_=>destruct(buffer_call_range s u a b c d e n dst (proj1 M) N D ltac:(change(dimword 64) with 18446744073709551616;lia) ltac:(lia) Read) as (Lu & Gu & W) end.
assert(Code:code u=guest_table) by(exact(eq_trans(evaluate_code_invariant _ _ _ _ Read)(proj1 M))).
destruct(push_helper_bind_exception _ _ (strlit "u256_from_be") _ _ _ _ _ ltac:(cbn;tauto) Code Body) as (vs & pc & ls & sh & v & y & z & _ & Look & Decode & Rest & ->).
assert(Cu:code u=guest_table) by(exact(eq_trans(evaluate_code_invariant _ _ _ _ Read)(proj1 M))).
rewrite Cu in Look;assert(Ok:arithmetic_reader 5 (strlit "u256_from_be")=true) by(vm_compute;reflexivity).
pose proof(arithmetic_reader_sound 5 _ Ok _ _ _ _ Look (set_locals ls(dec_clock u)) y _ Cu Decode) as Same;injection Same as Mem Gy.
lazymatch type of Rest with evaluate(Seq ?p ?q,?st)=_=>set(entry:=st) in Rest;destruct(push_helper_seq_exception (strlit "heap_release") _ q entry z ret ltac:(cbn;tauto) (eq_trans(evaluate_code_invariant _ _ _ _ Decode) Cu) Rest) as (x & Release & Tail) end.
assert(Ce:code entry=guest_table) by(exact(eq_trans(evaluate_code_invariant _ _ _ _ Decode) Cu)).
assert(Me:has_word entry(strlit "mark")mark) by(unfold entry,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE,Lu;exact Mk).
destruct(release_mark_effect entry x mark Ce Me Release) as (_ & Mx & Gx).
exists x,z;split;[exact(eq_trans(evaluated_byte_order _ _ _ _ Release)(eq_trans(evaluated_byte_order _ _ _ _ Decode)(evaluated_byte_order _ _ _ _ Read)))|].
split;[exact(mapped_preserved _ _ _ _ Release (mapped_preserved _ _ _ _ Decode (mapped_preserved _ _ _ _ Read M)):mapped x)|].
split;[rewrite Gx;change(globals entry) with (globals y);change(globals y=globals u) in Gy;rewrite Gy,Gu;reflexivity|split;[|auto]].
intros a H;rewrite Mx;change(memory y a=memory s a);rewrite Mem;exact(W a H).
Qed.
End Qzf17.

Module Qzf18.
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




Example immediate_tail_checked:checked_effects(effect_function stack_effect 2) immediate_push_end=true.
Proof. vm_compute;reflexivity. Qed.
End Qzf18.

Module Qzf19.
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
Definition swap_address key:exp 64:=Op Add[Var Local(strlit "stk");Panop Mul[Op Sub[Op Sub[Var Local(strlit "sp");panLang.Const(n2w 1)];Var Local key];panLang.Const(n2w 32)]].
Definition swap_pointer(base sp index:word 64):=(base+n2w(32*(w2n sp-1-w2n index)))%w.
Lemma swap_address_value {F}(s:state 64 F)key base sp index:
has_word s(strlit "stk")base ->has_word s(strlit "sp")sp ->has_word s key index ->w2n index<w2n sp ->
eval s(swap_address key)=Some(ValWord(swap_pointer base sp index)).
Proof.
intros B H I Range;cbn[swap_address eval extra.OPT_MMAP];rewrite B,H,I;cbn.
assert(U:w2n(sp-n2w 1)%w=w2n sp-1)by(apply word_sub_w2n;rewrite word_ls_w2n;apply N.leb_le;change(1<=w2n sp);lia).
assert(V:w2n(sp-n2w 1-index)%w=w2n sp-1-w2n index)by(rewrite word_sub_w2n;[now rewrite U|rewrite word_ls_w2n;apply N.leb_le;lia]).
rewrite(proj1 WORD_ADD_0).
change(Some(ValWord(base+(sp-n2w 1-index)*n2w 32)%w)=Some(ValWord(swap_pointer base sp index))).
unfold swap_pointer;
replace (32*(w2n sp-1-w2n index)) with (w2n(sp-n2w 1-index)%w*32) by lia.
rewrite <-word_mul_n2w,n2w_w2n;reflexivity.
Qed.
Lemma swap_pointer_bounds(base sp index cap ev:word 64):
w2n base+32*w2n cap<=w2n ev ->w2n sp<=w2n cap ->w2n index<w2n sp ->
w2n base<=w2n(swap_pointer base sp index) /\w2n(swap_pointer base sp index)+32<=w2n ev.
Proof.
intros Fit Size I;unfold swap_pointer;rewrite frame_slot_offset by(pose proof(w2n_lt ev);lia);lia.
Qed.
End Qzf19.

Module Qzf1a.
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
Import Qz11 Qz166 Qz6eb Qz6ec Qz6f5.
Definition push_charge n:=panLang.Call (Some(None,None)) (strlit "charge_gas") [Const (immediate_price n)].
Lemma push_charge_checked n:checked_effects(effect_function stack_effect 1)(push_charge n)=true.
Proof. reflexivity. Qed.
End Qzf1a.

Module Qzf1b.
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
Import Qzf19 Qz9db Qz99 Qz197.
Import Qz4a1 Qz49e Qzeec Qzf1a Qz11 Qz190 Qz36b.
Import asm.
Import lemmas.
Definition swap_args:list(exp 64):=[panLang.Const(n2w 0);Var Local(strlit "item")].
Definition swap_call:prog 64:=panLang.Call(Some(None,None))(strlit "stack_swap_positions")swap_args.
Definition swap_guard:exp 64:=Cmp NotLower (Var Local(strlit "item")) (gas_load(strlit "ev")16).
Definition swap_end:prog 64:=Seq(panLang.Call(Some(None,None))(strlit "pc_add")[panLang.Const(n2w 1)])(panLang.Return(panLang.Const(n2w 0))).
Example swap_shape:function_body guestFn_op_swap=Seq(push_charge(n2w 1))(Seq(If swap_guard (Raise(strlit "EvmErr")(panLang.Const(n2w 2))) panLang.Skip)(Seq swap_call swap_end)).
Proof. reflexivity. Qed.
End Qzf1b.

Module Qzf1c.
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
Import Qza1 Qz2d2 Qz1e Qz2c6.
Import Qz2d0 Qz2d4 Qz373.
Import Qz375 Qz202 Qza0 Qz378 Qz36a Qz352.
Import Qz4b9 Qz4bc Qz285 Qz2e8.
Import Qz180.
Import Qz4bf Qz4be Qz4c0 Qz4c1 Qz357.
Import Qz4c5 Qz1e8 Qz48a Qz48b Qz36b Qz164 Qz273 Qz1e0 Qza2 Qz166 Qz190.
Import Qz4c7 Qz4c8.
Import Qz4c9.
Import Qz19d Qz1b8 Qzfe Qz22 Qzd5 Qz9c Qz4bd.
Import Qz4ca Qz9a Qz8a.
Import Qz4cb Qz4cc.
Import Qz4cd Qz171.
Import Qz4d1 Qz4d4 Qz4d7.
Import Qz1e6.
Import Qz4fe.
Import Qz500 Qz1ee Qz9b Qz2ce.
Import Qz506 Qz504 Qz502 Qz4c6 Qz6e2 Qz4ff.
Import Qz6e9.
Import Qz6ea.
Import Qz6eb.
Definition swap_argument (b:N):exp 64 :=
Op Sub [Var Local(strlit "op");Const(n2w 143)].
Definition swap_leaf b:prog 64 :=
Seq(panLang.Call(Some(None,None))(strlit "op_swap")[swap_argument b])(panLang.Return(Const(n2w 0))).
Definition routed_leaf b:option(prog 64) :=
match dispatch_route(n2w b) dispatcher with Some(_,leaf)=>leaf|None=>None end.
Definition swap_bytes:=List.map N.of_nat (List.seq 144 16).
Example reflected_swap_routes:
List.map routed_leaf swap_bytes=List.map(fun b=>Some(swap_leaf b))swap_bytes.
Proof. vm_compute;reflexivity. Qed.
Lemma swap_byte_route b:144<=b<=159 ->routed_leaf b=Some(swap_leaf b).
Proof.
intros Range;apply(map_agree_inside _ _ _ _ reflected_swap_routes).
unfold swap_bytes;apply List.in_map_iff;exists(N.to_nat b);split;[apply N2Nat.id|apply List.in_seq;lia].
Qed.
Lemma swap_argument_value {F} (s:state 64 F) b:
144<=b<=159 ->has_word s(strlit "op")(n2w b) ->eval s(swap_argument b)=Some(ValWord(n2w(b-143))).
Proof.
intros Range O;unfold swap_argument;cbn [eval extra.OPT_MMAP];rewrite O. change (Some(@ValWord 64 (n2w b-n2w 143)%w)=Some(ValWord(n2w(b-143)))).
assert(Table:List.map(fun i:N=>w2n(n2w i-n2w 143:word 64)%w)swap_bytes=List.map(fun i:N=>w2n(n2w(i-143):word 64))swap_bytes) by(vm_compute;reflexivity).
assert(In:List.In b swap_bytes) by(apply List.in_map_iff;exists(N.to_nat b);split;[apply N2Nat.id|apply List.in_seq;lia]).
f_equal;f_equal;apply word_eq_w2n;exact(map_agree_inside _ _ _ _ Table In).
Qed.
Definition swap_locals (n:word 64):=FEMPTY |+ (strlit "item",ValWord n).
Lemma swap_code_lookup n:
lookup_code guest_table(strlit "op_swap")[ValWord n]=Some(function_body guestFn_op_swap,(swap_locals n,One)).
Proof.
unfold lookup_code;assert(L:FLOOKUP guest_table(strlit "op_swap")=Some([(strlit "item",One)],(function_body guestFn_op_swap,One))) by(vm_compute;reflexivity).
rewrite L;match goal with |- context [bool_decide ?P]=>assert(B:bool_decide P=true) by(apply bool_decide_spec;repeat constructor);rewrite B end;reflexivity.
Qed.
Lemma swap_leaf_returns {F} b (s t:state 64 F) rv:
144<=b<=159 ->code s=guest_table ->has_word s(strlit "op")(n2w b) ->
evaluate(swap_leaf b,s)=(Some(panSem.Return rv),t) ->
exists v u,evaluate(function_body guestFn_op_swap,set_locals(swap_locals(n2w(b-143)))(dec_clock s))=(Some(panSem.Return v),u) /\memory_globals t=memory_globals u.
Proof.
intros Range C O Run;unfold swap_leaf in Run;rewrite(evaluate_eqn(Seq _ _)) in Run;cbn [evaluate_body] in Run;rewrite fix_clock_evaluate in Run.
rewrite(evaluate_eqn(panLang.Call _ _ _)) in Run;cbn [evaluate_body extra.OPT_MMAP] in Run.
rewrite(swap_argument_value s b Range O),C in Run;cbn [option.OPTION_BIND] in Run;rewrite swap_code_lookup in Run.
destruct(clock s=?0);[discriminate Run|];rewrite fix_clock_evaluate in Run.
destruct(evaluate(function_body guestFn_op_swap,_)) as [[r|] u] eqn:Body;try discriminate Run.
destruct r;try discriminate Run;destruct(negb _) in Run;[discriminate Run|].
rewrite evaluate_eqn in Run;cbn [evaluate_body eval] in Run;destruct(_<=?_) in Run;[injection Run as _ <-|discriminate Run].
repeat eexists.
Qed.
Lemma swap_leaf_exception {F} b (s t:state 64 F) rv:
144<=b<=159 ->code s=guest_table ->has_word s(strlit "op")(n2w b) ->
evaluate(swap_leaf b,s)=(Some(Exception(strlit "EvmErr")rv),t) ->
exists u,evaluate(function_body guestFn_op_swap,set_locals(swap_locals(n2w(b-143)))(dec_clock s))=(Some(Exception(strlit "EvmErr")rv),u) /\memory_globals t=memory_globals u.
Proof.
intros Range C O Run;unfold swap_leaf in Run;rewrite(evaluate_eqn(Seq _ _)) in Run;cbn [evaluate_body] in Run;rewrite fix_clock_evaluate in Run.
rewrite(evaluate_eqn(panLang.Call _ _ _)) in Run;cbn [evaluate_body extra.OPT_MMAP] in Run.
rewrite(swap_argument_value s b Range O),C in Run;cbn [option.OPTION_BIND] in Run;rewrite swap_code_lookup in Run.
destruct(clock s=?0);[discriminate Run|];rewrite fix_clock_evaluate in Run.
destruct(evaluate(function_body guestFn_op_swap,_)) as [[r|] u] eqn:Body;try discriminate Run.
destruct r;try discriminate Run.
- destruct(negb _) in Run;[discriminate Run|];rewrite evaluate_eqn in Run;cbn [evaluate_body eval] in Run;destruct(_<=?_) in Run;discriminate Run.
- injection Run as -> -> <-;exists u;auto.
Qed.
End Qzf1c.

Module Qzf1d.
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
Definition placed_byte_check (b:N):= ((95<=?b) && (b<=?127)) || opcode_effect_check stack_effect 3 (n2w b).
End Qzf1d.

Module Qzf1e.
Import Qze8c.
Import Qzd80.
Import Qz9f4 Qz2c4 Qz7b0.
Import Qze85 Qzd02.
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
Import Qza27 Qz1d6 Qze75 Qz9aa Qz9cb Qz9d5 Qz9d3 Qzd1a Qz822.
Import Qze76 Qzafb Qzd0e Qz9cc Qz9ca.
Import Qze77 Qze7a Qzdfc Qze7b.
Import Qze7c Qze8d Qzd71 Qzd5b Qzcfb Qzcf9 Qzcf0.
Import Qz34c Qz9f5 Qz9f6 Qzdde.

Import Qze92 Qzde9 Qze8f Qze13 Qzdea Qze94.
Import Qze9e.
Import Qz2c4.
Import Qzdaa.
Import Qzedc Qzede Qz340 Qz312 Qzedd Qz136 Qzd9f Qz2e3.
Lemma snapshot_heap_words {F}(post u:state 64 F) rec:
code post=guest_table ->globals u=globals post ->FLOOKUP(globals u)(strlit "cur_cont")=Some(ValWord rec) ->
scratchStart<=w2n rec ->w2n rec+104<=dimword 64 ->
caller_path(before_call "frame_start") process_launch_tail u prepared post ->
forall a,w2n a<scratchStart ->memory u a=memory post a.
Proof.
intros C G Cur Low Fit Path a Small;rewrite G in Cur.
destruct(before_mark_state _ _ _ _ _ Path)as(last & Snap & Same).
destruct(snapshot_effect post last rec C Cur Snap)as(_ & Keep);injection Same as Mt _.
rewrite <-Mt;apply Keep;intro E;subst a;rewrite frame_slot_offset in Small by lia;lia.
Qed.
End Qzf1e.

Module Qzf1f.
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
Import Qzea7 Qze11 Qzd22 Qzd2e Qzeb8 Qz876 Qz79a Qz819.
Import Qzf11 Qz136 Qz769.
Definition child_message_links {F}(s:state 64 F)child msg:=
load_table(memory s)child 168=load_table(memory s)msg 152 /\load_table(memory s)child 176=load_table(memory s)msg 160.
Lemma child_message_links_frame {F}(s t:state 64 F)child msg:
memory t=memory s ->child_message_links s child msg ->child_message_links t child msg.
Proof. unfold child_message_links;now intros ->. Qed.
Lemma message_slot_words {F}(s t:state 64 F)bs tx msg fence first owns child:
message_tables_owning s bs tx msg fence first owns ->owns fence(w2n first-w2n fence) ->frame_record child ->
(forall addr,framed_table_word owns addr ->memory t addr=memory s addr) ->
child_message_links s child msg ->child_message_links t child msg.
Proof.
intros G Region Fr Keep (Ac & St).
pose proof G as(hp & old & fresh & warm & _ & _ & _ & _ & _ & _ & MsgEnd & First & _).
destruct Fr as(Scratch & End & _);change(w2n child+280<=2965299200)in End.
assert(C:forall off,off<=176 ->load_table(memory t)child off=load_table(memory s)child off).
{ intros off Small;unfold load_table;f_equal;apply Keep;right;change(w2n heap_limit)with scratchStart;rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia. }
assert(M:forall off,off+8<=176 ->load_table(memory t)msg off=load_table(memory s)msg off).
{ intros off Small;unfold load_table;f_equal;apply Keep;assert(Ext:message_external_word msg(msg+n2w off)%w).
{ left;unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia. }
exact(proj1(message_external_region s bs tx msg fence first owns _ G Region Ext)). }
unfold child_message_links;rewrite !C,!M by lia;auto.
Qed.
End Qzf1f.

Module Qzf20.
Import Qz84b Qz84d.
Import alignment.
Import Qz847 Qza01.
Import Qzd78.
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
Import Qzd73 Qza12 Qzd02 Qzcef Qzd74 Qzd69 Qzd6c.
Import Qzc42 Qz89e Qzd75 Qz5bd Qza0c.
Import Qzd76 Qzd79 Qzd7b.
Import Qzd7c Qzd7d Qzc45 Qzd7f.
Import Qzd80 Qza0f Qzd81 Qzd8c.
Definition runtime_tables_owning {F}(s:state 64 F)(bs tx msg fence first:word 64)(owns:word 64->N->Prop):=
exists hp old fresh warm,heap_ptr_at s hp /\aligned 3 hp /\w2n hp<=w2n heap_limit /\
w2n bs+80<=w2n tx /\w2n tx+72<=w2n fence /\w2n fence<=w2n msg /\w2n msg+176<=w2n first /\w2n first+88<=w2n hp /\
FLOOKUP(globals s)(strlit "bs")=Some(ValWord bs) /\FLOOKUP(globals s)(strlit "ts")=Some(ValWord tx) /\
List.Forall2(represents_block_row s bs)(block_rows++[account_index_table])old /\List.Forall2(represents_block_row s tx)tx_rows fresh /\
List.Forall2(represents_block_row s msg)message_access_rows warm /\
reusable_instance_group s hp owns((old++fresh)++warm) /\List.NoDup(map table_address((old++fresh)++warm)) /\
forall b len,owns b len ->88<=w2n b /\24<=len /\w2n b+len<=w2n hp.
Lemma seed_owned_runtime_tables {F}(s:state 64 F)bs tx msg fence first owns:
message_tables_owning s bs tx msg fence first owns ->
runtime_tables_owning s bs tx msg fence first owns.
Proof.
intros(h & os & fs & ws & H & A & Max & Bs & Tx & Fence & Msg & Top & B & T & O & R & W & Group & Unique & Bounds).
exists h,os,fs,ws;exact(conj H(conj A(conj Max(conj Bs(conj Tx(conj Fence(conj Msg(conj Top(conj B(conj T(conj O(conj R(conj W(conj(seed_runtime_group s h owns _ Group)(conj Unique Bounds))))))))))))))).
Qed.
Lemma runtime_tables_with_packet {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first packet stop:
let base:=message_table_regions bs pl rows n bo arr tx log builder fence first in
runtime_tables_owning s bs tx msg fence first(add_interval base packet stop) ->
runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros base(h & os & fs & ws & H & A & Max & Bs & Tx & Fence & Msg & Top & B & T & O & R & W & (Members & Apart) & Unique & Bounds).
exists h,os,fs,ws;split;[exact H|split;[exact A|split;[exact Max|split;[exact Bs|split;[exact Tx|split;[exact Fence|split;[exact Msg|split;[exact Top|]]]]]]]].
split;[exact B|split;[exact T|split;[exact O|split;[exact R|split;[exact W|]]]]].
split;[split;[|exact Apart]|split;[exact Unique|intros b len Own;apply Bounds;now left]].
intros r In;destruct(Members r In)as(Ready & Places);split;[exact Ready|].
intros b len d size Own Reg;exact(Places b len d size(or_introl Own)Reg).
Qed.
End Qzf20.

Module Qzf21.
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
Import Qzd8b.
Import Qzd80 Qzd7d.
Import Qzd8c.
Import Qz192 Qzd8d Qze01 Qze00 Qzd81 Qzdff Qza0f Qz2da Qze02 Qz5cc ProtectedGlobal Qz257.
Import Qze5e Qze33 Qze5d Qz19f Qze2a Qze32.
Import Qz136 Qzf0f Qzf11 Qzf13 Qz769.
Import Qzf20.
Theorem owned_nonwarm_set_child_rows {F}(s t:state 64 F)bs tx msg fence first owns child hp a b o row tab key value ret:
runtime_tables_owning s bs tx msg fence first owns ->heap_ptr_at s hp ->child_access_rows s hp child a b ->frame_record child ->
load_table(memory s)child 168=load_table(memory s)msg 152 ->load_table(memory s)child 176=load_table(memory s)msg 160 ->
o<>warm_fields ->List.In row(owner_rows o) ->gas_cell s(owner_record o bs tx msg)(record_offset row)=panSem.Word tab ->
mapped s ->has_word s(strlit "t")tab ->has_word s(strlit "key")key ->has_word s(strlit "value")value ->
evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->child_access_rows t hp child a b.
Proof.
intros(h & old & fresh & warm & H & Al & Limit & Bsf & Txf & Floor & Top & First & Bs & Ts & Block & Tx & Warm & Group & Unique & Bounds)Ptr C Fr Ac St Other Member Slot M T K V Run.
unfold heap_ptr_at in Ptr,H;rewrite Ptr in H;injection H as <-.
assert(Sel:exists r,List.In r(old++fresh) /\represents_block_row s(owner_record o bs tx msg)row r).
{ destruct o;cbn[owner_rows]in Member;cbn[owner_record];[| |contradiction].
- destruct(row_binding_member _ _ _ _ _ Block Member)as(pre & r & post & -> & Bind);exists r;split;[apply in_or_app;left;apply in_elt|exact Bind].
- destruct(row_binding_member _ _ _ _ _ Tx Member)as(pre & r & post & -> & Bind);exists r;split;[apply in_or_app;right;apply in_elt|exact Bind]. }
destruct Sel as(r & Ir & ((_ & Tab) & _));rewrite Slot in Tab;injection Tab as ->.
inversion Warm as[|? ? ? ? Ba Tail];subst;inversion Tail as[|? ? ? ? Bb End];subst;inversion End;subst.
destruct Ba as((_ & Sa) & _),Bb as((_ & Sb) & _).
cbn[record_offset]in Sa,Sb.
pose proof C as(Pa & Pb & Wa & Wb & Ra & Rb & _);rewrite Ac in Pa;rewrite St in Pb.
unfold load_table in Pa,Pb;unfold gas_cell in Sa,Sb;rewrite Sa in Pa;rewrite Sb in Pb;cbn[theWord]in Pa,Pb.
lazymatch type of Pa with table_address a=table_address ?x=>set(account:=x) in * end.
lazymatch type of Pb with table_address b=table_address ?x=>set(storage:=x) in * end.
assert(Ia:List.In account((old++fresh)++[account;storage]))by(apply in_or_app;right;cbn;auto).
assert(Ib:List.In storage((old++fresh)++[account;storage]))by(apply in_or_app;right;cbn;auto).
assert(R:List.In r((old++fresh)++[account;storage]))by(apply in_or_app;auto).
assert(Aeq:a=account)by(exact(reusable_address_unique s hp hp a account(proj1 Ra)(proj1(proj1 Group account Ia))Pa)).
assert(Beq:b=storage)by(exact(reusable_address_unique s hp hp b storage(proj1 Rb)(proj1(proj1 Group storage Ib))Pb)).
rewrite map_app in Unique.
assert(Dis:forall q,List.In q [account;storage] ->table_address r<>table_address q).
{ intros q Q Eq;destruct Q as[<-|[<-|[]]].
- apply(List.NoDup_remove_2 (map table_address(old++fresh))[table_address storage](table_address account) Unique).
apply in_or_app;left;rewrite <-Eq;apply in_map;exact Ir.
- change(List.NoDup(map table_address(old++fresh)++[table_address account;table_address storage]))in Unique.
pose proof(List.NoDup_remove_1 (map table_address(old++fresh))[table_address storage](table_address account)Unique)as TailUnique.
apply(List.NoDup_remove_2 (map table_address(old++fresh))[](table_address storage) TailUnique).
apply in_or_app;left;rewrite <-Eq;apply in_map;exact Ir. }
refine(nonwarm_set_child_rows s t hp child a b r key value ret C Fr(proj1(proj1 Group r R)) _ _ Ptr Limit M T K V Run).
- rewrite Aeq;exact(proj2 Group r account R Ia (Dis account ltac:(cbn;auto))).
- rewrite Beq;exact(proj2 Group r storage R Ib (Dis storage ltac:(cbn;auto))).
Qed.
End Qzf21.

Module Qzf22.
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
Import Qzd8b.
Import Qzd80 Qzd7d.
Import Qzd8c.
Import Qz192 Qzd8d Qze01 Qze00 Qzd81 Qzdff Qza0f Qz2da Qze02 Qz5cc ProtectedGlobal Qz257.
Definition delete_family:=member_name(List.map strlit ["htab_find_leaf";"memeq"]).
Definition delete_keeps k:=forallb(Qz257.entry_ok k delete_family)(functions guestAst) && keeps_key k delete_family(function_body guestFn_htab_del).
Lemma delete_globals_checked:List.forallb delete_keeps(List.map strlit ["bs";"ts";"heap_ptr";"cur_cont"])=true.
Proof. vm_compute;reflexivity. Qed.
Lemma delete_global_read {F}(s t:state 64 F)k ret:List.In k(List.map strlit ["bs";"ts";"heap_ptr";"cur_cont"]) ->
code s=guest_table ->evaluate(function_body guestFn_htab_del,s)=(Some(panSem.Return ret),t) ->FLOOKUP(globals t)k=FLOOKUP(globals s)k.
Proof.
intros I C E;pose proof delete_globals_checked as Check;rewrite forallb_forall in Check;specialize(Check k I).
apply Bool.andb_true_iff in Check as(Closed & Body);exact(run_keeps_key k delete_family Closed (_,s) C Body _ _ E).
Qed.
Import Qze5e Qze33 Qze5d Qz19f Qze2a Qze32.
Import Qz136 Qzf0f Qzf11 Qzf13 Qz769.
Import Qzf21.
Theorem runtime_nonwarm_set_child_rows {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first child hp a b o row tab key value ret:
runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->heap_ptr_at s hp ->child_access_rows s hp child a b ->frame_record child ->
load_table(memory s)child 168=load_table(memory s)msg 152 ->load_table(memory s)child 176=load_table(memory s)msg 160 ->
o<>warm_fields ->List.In row(owner_rows o) ->gas_cell s(owner_record o bs tx msg)(record_offset row)=Word tab ->
mapped s ->has_word s(strlit "t")tab ->has_word s(strlit "key")key ->has_word s(strlit "value")value ->
evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->child_access_rows t hp child a b.
Proof.
exact(owned_nonwarm_set_child_rows s t bs tx msg fence first (message_table_regions bs pl rows n bo arr tx log builder fence first) child hp a b o row tab key value ret).
Qed.
End Qzf22.

Module Qzf23.
Import Qz84b Qz84d.
Import alignment.
Import Qz847 Qza01.
Import Qzd78.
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
Import Qz45f Qz12c Qzb Qzb0 Qzc4 Qz9fb Qz9fa.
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
Import Qzd73 Qza12 Qzd02 Qzcef Qzd74 Qzd69 Qzd6c.
Import Qzc42 Qz89e Qzd75 Qz5bd Qza0c.
Import Qzd76 Qzd79 Qzd7b.
Import Qzd7c Qzd7d Qzd7f.
Import Qza0f.
Import Qz769 Qze2a Qze32 Qze29 Qzc45 Qzd80 Qz1a0 Qz96 Qz518.
Import Qz19f Qz1e Qzd81 Qzf10 Qze5e Qze5d Qze33 Qze6a Qz819 Qze00 Qzdff.
Lemma linked_access_data {F}(s t:state 64 F)hp msg other:
memory t=memory s ->memaddrs t=memaddrs s ->be t=be s ->
linked_access_group s hp msg other ->linked_access_group t hp msg other.
Proof.
intros Mem Dom Byte (a & b & Rows & A & B & owns & G & ND).
assert(Items:forall q,List.In q(other++[a;b]) ->linked_or_empty s q ->linked_or_empty t q).
{ intros q I Q;exact(proj2(truncate_row_data s t hp q Mem Dom Byte(conj(proj1(proj1 G q I))Q))). }
exists a,b;split.
- inversion Rows as[|? ? ? ? Ra Rest];subst;inversion Rest as[|? ? ? ? Rb End];subst.
constructor;[|constructor;[|constructor]];unfold represents_block_row,leaf_table_slot,gas_cell in *;rewrite Mem,Dom;assumption.
- split;[apply Items;[apply in_or_app;right;cbn;auto|exact A]|split;[apply Items;[apply in_or_app;right;cbn;auto|exact B]|]].
exists owns;split;[apply(runtime_group_data_frame s t hp hp owns _ G(N.le_refl _)Dom Byte);intros;now rewrite Mem|exact ND].
Qed.
Lemma linked_access_state_frame {F}(s t:state 64 F)hp msg other:
state_frame t=state_frame s ->linked_access_group s hp msg other ->linked_access_group t hp msg other.
Proof. intro Fr;exact(linked_access_data s t hp msg other(f_equal (@memory 64 F)Fr)(f_equal (@memaddrs 64 F)Fr)(f_equal (@be 64 F)Fr)). Qed.
End Qzf23.

Module Qzf24.
Import Base Classical.
Import words alignment.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qz15 Qzd Qzf Qz1d0 Qz1e Qz7b0 Qz348 Qz1dd Qzb Qz7ca Qz7ad Qz339 Qz33b Qz9ec Qz12c Qz3c6 Qz7d6 Qz25e Qz87a Qz950 Qz7da Qz7b2 Qz9f0 Qz7b1.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import finite_map.
Import panLang.
Import Qz9f1 Qz987 Qz988 Qz7f3 Qz7f1 Qz9b Qz96 Qz1a0 Qz9f2 Qz1e3 Qz9c9.
Import SourceSemantics.
Import Qz9e8 Qz9eb Qz9f3 Qz345 Qz2c4 Qz34d Qz349 Qz7f7 Qza0 Qz26 Qz45f Qz136.
Import Qzd9a Qzd9b Qzd9d Qz9f6 Qz4b2 Qz9f4 Qz34c.
Local Opaque guestAst.
Import Qz2ef Qz9f4 Qzd24.
Import Qzda3 Qzdde Qzddf Qzde0 Qzde1 Qz36b Qz4f8 Qz791 Qz255 Qz30f Qzd9f Qzde2 Qz312 Qza1 Qzde3 Qzda2 Qzda1 Qz206 Qz375 Qz9f5 Qz3ba Qza0 Qz377 Qz79d Qz79a.
Import Qzb12 Qz9e7.
Import Qzb17 Qz848 Qz847 Qz1bd Qz1a0 Qzaf Qz9ad Qzde4 Qz96.
Import alignment.
Import Qzde5.
Import Qzde6 Qzde7 Qz79a Qzd9d Qz10f Qz112.
Import lemmas.
Import asm.
Import panLang.
Import Qzde8 Qz33b Qz1d6 Qz1e2 Qz459 Qz248 Qz30f Qz190.
Import Qz99 Qzb0 Qzde9 Qz9aa Qz9cb.
Local Opaque guestAst guest_table evaluate.
Import Qza27.
Import Qz1d1 Qz105 Qza0.
Import Qze96 Qz7a1 Qz918 Qz822 Qz22 Qz9b Qz1a0 Qz13b Qzd5 Qz1b8.
Import Qze97 Qz1bd Qz19f Qz1e6 Qz505 Qzc4 Qza1.

Import Qz525 Qze98 Qz848 Qz81f Qz5c2 Qz5c0 Qz2c1 Qz12b Qz190.
Definition warm_mark_args:list(exp 64):=[frame_slot 168;Var Local(strlit "addr");Const(n2w 1)].
Definition warm_mark:=Call(Some(None,None))(strlit "htab_set")warm_mark_args.


Import Qzd8c Qze02 Qzd80 Qz5bd Qza0c Qz89e Qz80b Qz819.
Import Qzf23 Qzf10 Qz19f.
End Qzf24.

Module Qzf25.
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
Import Qzd Qzb Qzf Qzb0 Qz6f Qzeb Qz19e Qz1b5 Qz1ae Qz1e Qzfc Qz175 Qz191 Qz12c Qzc4.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz1a0 Qz19b Qz96 Qz9b Qz9c Qz9d Qz99 Qzc7 Qzc4 Qz8a Qzf Qzd Qz19d Qz199 Qzb4 Qz197 Qz22 Qz136 Qzfe Qzd5.
Import Qz19c Qzd6 Qz1b5 Qz1b6 Qz1b9.
Import Qz1ba.
Import Qz1bb Qz1b7.
Import Qz195 Qz19a.
Import Qz1bd Qz1bc.
Import Qz1be Qz1bf.
Import Qz1c0.
Import Qz510.
Import Qz511 Qz1ad Qz1b8 Qz19f Qz192 Qza0.
Import Qz519 Qz517 Qz1ac Qz1a1 Qz51d Qz51c Qz1ab.
Import Parameters.
Import Qz51e Qz525 Qz524 Qz1aa.
Import Qz198 Qz52c Qz515.
Import Qza0f Qza10 Qza0d Qza0e Qza0c.
Import alignment.
Import Qza12 Qza13 Qzd81 Qze03 Qza0f Qz592 Qze19 Qze02 Qzd80 Qzc45.
Import Qzd90 Qz53c Qz55d Qz531 Qze1a Qze1b Qze1c Qza0d Qze1e Qz53d Qz318 Qze00 Qze24 Qz537.
Import Qze25 Qze2c Qze29 Qze1f.
Import Qze2d Qz19f Qz525.
Import Qze2e Qze2f Qze32 Qze2a.
Import Qze33 Qz55b.
Import Qze52 Qze4e Qze51 Qz80c Qz80b Qz817.
Import Qze59 Qze5d Qz819 Qz5be Qze34.
Import Qze67 Qze68 Qze35 Qze6a Qzdff Qze5e.
Import Qze01.
Import Qze6b Qze6c Qz769.
Import Qze6d Qzf11.
Lemma truncate_row_heap_limit {F}(s:state 64 F)hp r:
truncate_row s hp r ->truncate_row s heap_limit r.
Proof.
intros((Base & Width & Wide & Min & Ak & An & Ao & End & Rest) & Link).
pose proof Rest as(pos & next & live & slots & Layout & _);pose proof Layout as((_ & _ & Hi) & _).
exact(conj(conj Base(conj Width(conj Wide(conj Min(conj Ak(conj An(conj Ao(conj Hi Rest))))))))Link).
Qed.
End Qzf25.

Module Qzf26.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzf Qzd Qz1d0 Qz1dd Qz248 Qz30f Qz310 Qz312 Qz2c4 Qz33e Qz15 Qz1e2 Qza1.
Open Scope N_scope.
Import asm.
Import panLang.
Import Qz33f Qz340 Qz1dd Qzb.
Import Qz341 Qz342 Qz2e4 Qz1d5 Qz1d1.
Import Qz34d Qz34f Qz1d4 Qz1db.
Import Qz350 Qz351.
Import Qz8e Qz12c Qz352 Qzb0 Qzb4 Qz353 Qzaf Qz9b Qzd7 Qza1 Qz355 Qz4b0 Qzc4 Qz96 Qzd5 Qz1e Qz2e2 Qz348 Qz1d6.
Import Parameters.
Import lemmas.
Import Qz4b1 Qzd9 Qz128.
Import Qz9d Qz4b2 Qz4b6 Qz9c Qzc0 Qz4b5 Qz3c4 Qz3d0 Qz3cf.
Import Qz4b7.
Import Qz4b8.
Import Qz506 Qz1ee Qz3d4 Qz1d9 Qz311 Qz2c1 Qz382 Qz432 Qz258 Qz383 Qzed.
Import Qz99 Qz507 Qz3bb Qz1f2 Qzc1 Qzc8 Qzd2.
Import Qz24e Qz2e3 Qz1f0 Qz209 Qz508 Qz1f4 Qz3cd Qz50a Qz509.
Import Qz50b Qz50c Qz353 Qz255 Qz256 Qz50d Qz34a Qz423 Qz34d.
Import Qz50e Qz1e3.
Import Qz50f.
Import Qz197 Qzc7 Qz19f Qz51e Qz5bf Qz5c2 Qz5c6 Qz5b4 Qz525 Qz5be Qz5c7 Qz5c0 Qz1c0 Qz1a0 Qz51c Qz51f Qz524 Qz1bd.
Import alignment.
Import Qz5cb Qz257 Qz2da Qz55b Qz1b3 Qzc.
Local Opaque guest_table guestAst evaluate.
Import Qz5cc Qz5cd Qzbf.
Import Qz5ce.
Import Qz5bf Qz5c6.
Import Qz5cf Qzdc7 Qz5ca.
Import Qzdc9 Qzdcb Qzdc8 Qzdcc Qz817 Qz80b Qz80c Qz5c9.
Import Qz7e7 Qz55a.
Definition relative_table_key tab ord cap (key hp:word 64) size:=
w2n key+size+7<=w2n(tab:word 64) \/ (key_above_table ord cap key /\ aligned 3 key /\ w2n key+size<=w2n hp).
Lemma relative_key_query {F}(s:state 64 F)tab hp ks ns ord pos cap key size stride:
insertion_table_layout s tab ks ns ord pos size stride cap ->w2n ord+(cap+1)*8<=w2n hp ->aligned 3 hp ->
relative_table_key tab ord cap key hp size ->separated_query tab ord cap key size /\resident_table_query tab hp ks ns ord cap stride key size.
Proof.
intros Lay Room Ah [Below|(After & Align & End)];pose proof Lay as((H & N & O) & K & KN & _).
- split;[right;lia|split;[apply query_below_header;lia|split;[lia|apply(query_before_arrays s tab ks ns ord pos size stride cap key Lay);[apply query_below_header;lia|lia]]]].
- split;[left;exact After|];unfold key_above_table in After.
apply aligned_iff in Align,Ah;change(w2n key mod 8=0)in Align;change(w2n hp mod 8=0)in Ah.
assert(Cells:forall a,query_words key size a ->w2n key<=w2n a /\w2n a+8<=w2n hp).
{ intros a(j & J & ->);rewrite(query_cell_address key size j ltac:(pose proof(w2n_lt hp);lia) J);lia. }
split;[intros a Read;destruct(Cells a Read);split;[assumption|right;lia]|split;[lia|split;[right;lia|]]].
intros a Read;destruct(Cells a Read);unfold outside_array;repeat split;right;lia.
Qed.
End Qzf26.

Module Qzf27.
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
Import Qzd Qzb Qzf Qzb0 Qz6f Qzeb Qz19e Qz1b5 Qz1ae Qz1e Qzfc Qz175 Qz191 Qz12c Qzc4.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz1a0 Qz19b Qz96 Qz9b Qz9c Qz9d Qz99 Qzc7 Qzc4 Qz8a Qzf Qzd Qz19d Qz199 Qzb4 Qz197 Qz22 Qz136 Qzfe Qzd5.
Import Qz19c Qzd6 Qz1b5 Qz1b6 Qz1b9.
Import Qz1ba.
Import Qz1bb Qz1b7.
Import Qz195 Qz19a.
Import Qz1bd Qz1bc.
Import Qz1be Qz1bf.
Import Qz1c0.
Import Qz510.
Import Qz511 Qz1ad Qz1b8 Qz19f Qz192 Qza0.
Import Qz519 Qz517 Qz1ac Qz1a1 Qz51d Qz51c Qz1ab.
Import Parameters.
Import Qz51e Qz525 Qz524 Qz1aa.
Import Qz198 Qz52c Qz515.
Import Qza0f Qza10 Qza0d Qza0e Qza0c.
Import alignment.
Import Qza12 Qza13 Qzd81 Qze03 Qza0f Qz592 Qze19 Qze02 Qzd80 Qzc45.
Import Qzd90 Qz53c Qz55d Qz531 Qze1a Qze1b Qze1c Qza0d Qze1e Qz53d Qz318 Qze00 Qze24 Qz537.
Import Qze25 Qze2c Qze29 Qze1f.
Import Qze2d Qz19f Qz525.
Import Qze2e Qze2f Qze32 Qze2a.
Import Qze33 Qz55b.
Import Qze35 Qze52 Qze4e Qze51 Qz80c Qz80b Qz817 Qzdff.
Import Qzf26.
Theorem public_set_relative_key {F}(s t:state 64 F)hp r key value ret:
let a:=table_arrays_at r in let tab:=table_address r in let size:=table_bytes r in
truncate_row s hp r ->heap_ptr_at s hp ->aligned 3 hp ->w2n hp<=w2n heap_limit ->
relative_table_key tab(array_order a)(array_capacity a)key hp size ->mapped s ->has_word s(strlit "t")tab ->has_word s(strlit "key")key ->
FLOOKUP(locals s)(strlit "value")=Some(Val value) ->evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
truncate_row t hp r \/exists nodes order stop,heap_ptr_at t stop /\aligned 3 stop /\truncate_row t stop(relocated_row r hp nodes order).
Proof.
intros a tab size (Ready & Shape) Heap Al Lim Relative M T K V Run.
pose proof Ready as(_ & _ & _ & _ & _ & _ & _ & End0 & pos0 & z & ls & free & Lay0 & _).
destruct(relative_key_query s tab hp(array_keys a)(array_nodes a)(array_order a)pos0(array_capacity a)key size(Qza12.table_stride r)Lay0 End0 Al Relative)as(Sep & Q).
assert(KeyFit:w2n key+size<=dimword 64)by(destruct Q as(_ & Bound & _);pose proof(w2n_lt hp);lia).
destruct Shape as[Empty|(pos & frontier & live & tag & slots & root & Pos & Row)].
{ left;exact(proj2(empty_linked_set s t hp r value ret Ready Empty M T V Run)). }
set(cap:=array_capacity a).
destruct(classical_dec(slots=[] /\w2n frontier=cap))as[(-> & Full)|Spare].
- exact(growing_set_row s t hp r pos frontier live tag root key value ret Ready Pos Row Full Heap Al Lim Q M T K V Run).
- left;pose proof Row as(Lay & Head & Pool & Bal & Nx & Rest);change(0<w2n frontier<=cap)in Nx.
assert(Room:allocation_room frontier slots cap).
{ intro E;subst slots;assert(Ne:w2n frontier<>cap)by tauto.
unfold pool_balance in Bal;assert(Z:(w2n pos=?0)=false)by(apply N.eqb_neq;lia);rewrite Z in Bal;change(w2n frontier=2*w2n pos+0)in Bal.
unfold cap,array_capacity in *;lia. }
destruct Ready as(Base & Width & Step & Min & Ak & An & Ao & End & Rep).
destruct(public_nongrowing_set s t r pos frontier live tag slots root value key ret Base An Pos Row Room Sep KeyFit M T V K Width Run)as[Old|(p & d & New)].
+ split;[exact(conj Base(conj Width(conj Step(linked_contents t r hp _ _ _ _ _ _ Min Ak An Ao End Pos Old))))|right;do 6 eexists;exact(conj Pos Old)].
+ pose proof Lay as((_ & _ & Limit) & _ & _ & Bound & _);change(w2n heap_limit)with 2952790016 in Limit.
assert(P:0<w2n(pos+n2w 1)%w)by(rewrite frame_slot_offset;[lia|change(dimword 64)with 18446744073709551616;lia]).
split;[exact(conj Base(conj Width(conj Step(linked_contents t r hp _ _ _ _ _ _ Min Ak An Ao End P New))))|right;do 6 eexists;exact(conj P New)].
Qed.
End Qzf27.

Module Qzf28.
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
Import Qzd Qzb Qzf Qzb0 Qz6f Qzeb Qz19e Qz1b5 Qz1ae Qz1e Qzfc Qz175 Qz191 Qz12c Qzc4.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz1a0 Qz19b Qz96 Qz9b Qz9c Qz9d Qz99 Qzc7 Qzc4 Qz8a Qzf Qzd Qz19d Qz199 Qzb4 Qz197 Qz22 Qz136 Qzfe Qzd5.
Import Qz19c Qzd6 Qz1b5 Qz1b6 Qz1b9.
Import Qz1ba.
Import Qz1bb Qz1b7.
Import Qz195 Qz19a.
Import Qz1bd Qz1bc.
Import Qz1be Qz1bf.
Import Qz1c0.
Import Qz510.
Import Qz511 Qz1ad Qz1b8 Qz19f Qz192 Qza0.
Import Qz519 Qz517 Qz1ac Qz1a1 Qz51d Qz51c Qz1ab.
Import Parameters.
Import Qz51e Qz525 Qz524 Qz1aa.
Import Qz198 Qz52c Qz515.
Import Qza0f Qza10 Qza0d Qza0e Qza0c.
Import alignment.
Import Qza12 Qza13 Qzd81 Qze03 Qza0f Qz592 Qze19 Qze02 Qzd80 Qzc45.
Import Qzd90 Qz53c Qz55d Qz531 Qze1a Qze1b Qze1c Qza0d Qze1e Qz53d Qz318 Qze00 Qze24 Qz537.
Import Qze25 Qze2c Qze29 Qze1f.
Import Qze2d Qz19f Qz525.
Import Qze2e Qze2f Qze32 Qze2a.
Import Qze33 Qz55b.
Import Qze35 Qze52 Qze4e Qze51 Qz80c Qz80b Qz817.
Import Qze59 Qze5d Qz819 Qz5be Qze34.
Import Qz9a2 Qzf26 Qzdff Qze5e.
Theorem public_separated_key_frame {F}(s t:state 64 F)hp r key value ret:
let a:=table_arrays_at r in let tab:=table_address r in let size:=table_bytes r in let cap:=array_capacity a in
truncate_row s hp r ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->
separated_query tab(array_order a)cap key size ->w2n key+size<=dimword 64 ->mapped s ->has_word s(strlit "t")tab ->has_word s(strlit "key")key ->
has_word s(strlit "value")value ->evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
forall base bytes cell,(w2n heap_limit<=w2n cell \/ (88<=w2n base /\24<=bytes /\w2n base+bytes<=w2n hp)) ->
table_outside_segment base bytes tab(array_keys a)(array_nodes a)(array_order a)cap(Qza12.table_stride r) ->
contained_word base bytes cell ->memory t cell=memory s cell.
Proof.
intros a tab size cap (Ready & Shape) Heap Limit Sep KeyFit M T K V Run base bytes cell Where Apart Own.
destruct Shape as[Empty|(pos & frontier & live & tag & slots & root & Pos & Row)].
- exact(empty_set_preserves_segment s t hp r _ ret Ready Empty M T V Run base bytes cell Apart Own).
- destruct Ready as(Low & Width & Wide & Min & Ak & An & Ao & End & Rep).
destruct slots as[|i rest].
+ destruct(linked_ready_from_row s r pos frontier live tag root Row)as(Fresh & rt & l & g & (Routed & Journal) & Bound).
destruct Row as(Lay & Head & Pool & Bal & Nx & _);change(0<w2n frontier<=cap)in Nx.
assert(Room:w2n pos<cap)by(unfold pool_balance in Bal;assert(E:(w2n pos=?0)=false)by(apply N.eqb_neq;lia);rewrite E in Bal;cbn[length]in Bal;lia).
pose proof Lay as((HR & NR & OR) & KL & KN & _);change(w2n(array_order a)+(cap+1)*8<=w2n hp)in End.
assert(Floor:w2n tab+88<=w2n hp)by(change(w2n tab+88<=w2n(array_nodes a))in HR;change(w2n(array_nodes a)+(cap+1)*32<=w2n(array_order a))in NR;lia).
assert(MinCap:2<=cap)by(change(1<=array_half a)in Min;unfold cap,array_capacity;lia).
assert(Rdy:ready_routed_table s tab(array_keys a)(array_nodes a)(array_order a)size(Qza12.table_stride r)cap pos frontier)by(split;[exact Fresh|exists rt,l,g;auto]).
destruct Where as[High|(Base & Len & Top)].
* exact(public_set_high_cell s t tab hp(array_keys a)(array_nodes a)(array_order a)pos size(Qza12.table_stride r)cap frontier (Word value)key ret Rdy (proj1 Nx) ltac:(lia) ltac:(lia) MinCap Heap Floor Limit M T V K Width Run cell High).
* assert(Bounds:0<w2n frontier /\w2n frontier<=cap+1 /\(w2n frontier<=cap ->w2n pos<cap))by(repeat split;lia).
exact(setter_segment_frame s t tab(array_keys a)(array_nodes a)(array_order a)pos size(Qza12.table_stride r)cap frontier hp key value ret base bytes M Heap Floor Limit MinCap T K V (or_intror(conj Width(conj Rdy Bounds))) Base Len Top Apart Run cell Own).
+ exact(public_recycled_segment s t r pos frontier live tag i rest root (Word value) key ret Low An Pos Row Sep KeyFit M T V K Width Run base bytes cell Apart Own).
Qed.
End Qzf28.

Module Qzf29.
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
Import Qzd Qzb Qzf Qzb0 Qz6f Qzeb Qz19e Qz1b5 Qz1ae Qz1e Qzfc Qz175 Qz191 Qz12c Qzc4.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz1a0 Qz19b Qz96 Qz9b Qz9c Qz9d Qz99 Qzc7 Qzc4 Qz8a Qzf Qzd Qz19d Qz199 Qzb4 Qz197 Qz22 Qz136 Qzfe Qzd5.
Import Qz19c Qzd6 Qz1b5 Qz1b6 Qz1b9.
Import Qz1ba.
Import Qz1bb Qz1b7.
Import Qz195 Qz19a.
Import Qz1bd Qz1bc.
Import Qz1be Qz1bf.
Import Qz1c0.
Import Qz510.
Import Qz511 Qz1ad Qz1b8 Qz19f Qz192 Qza0.
Import Qz519 Qz517 Qz1ac Qz1a1 Qz51d Qz51c Qz1ab.
Import Parameters.
Import Qz51e Qz525 Qz524 Qz1aa.
Import Qz198 Qz52c Qz515.
Import Qza0f Qza10 Qza0d Qza0e Qza0c.
Import alignment.
Import Qza12 Qza13 Qzd81 Qze03 Qza0f Qz592 Qze19 Qze02 Qzd80 Qzc45.
Import Qzd90 Qz53c Qz55d Qz531 Qze1a Qze1b Qze1c Qza0d Qze1e Qz53d Qz318 Qze00 Qze24 Qz537.
Import Qze25 Qze2c Qze29 Qze1f.
Import Qze2d Qz19f Qz525.
Import Qze2e Qze2f Qze32 Qze2a.
Import Qze33 Qz55b.
Import Qze52 Qze4e Qze51 Qz80c Qz80b Qz817.
Import Qze59 Qze5d Qz819 Qz5be Qze34.
Import Qze67 Qze68 Qze35 Qze6a Qze5e.
Import Qze01.
Import Qze6b Qze6c Qz769.
Import Qze6d Qzf11.
Import Qzf25 Qzf26 Qzf27 Qzf28 Qzdff.
Theorem relative_scratch_set_with_peer {F}(s t:state 64 F)hp r peer child key value ret:
truncate_row s hp r ->truncate_row s hp peer ->apart_from(instance_segments peer)r ->
frame_record child ->
heap_ptr_at s hp ->aligned 3 hp ->w2n hp<=w2n heap_limit ->relative_table_key (table_address r)(array_order(table_arrays_at r))(array_capacity(table_arrays_at r))key hp(table_bytes r) ->
mapped s ->has_word s(strlit "t")(table_address r) ->has_word s(strlit "key")key ->has_word s(strlit "value")value ->
evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
(forall off,off+8<=280 ->load_table(memory t)child off=load_table(memory s)child off) /\
exists stop target,w2n hp<=w2n stop /\table_address target=table_address r /\table_bytes target=table_bytes r /\
truncate_row t stop target /\truncate_row t stop peer /\apart_from(instance_segments peer)target /\
apart_from(fun b n=>b=child /\n=280)target.
Proof.
intros R P Apart Fr Ptr Al Limit Relative M T K V Run.
pose proof R as((Base & Width0 & Wide & Min & Ak & An & Ao & End0 & pos0 & z & ls & slots0 & Lay0 & _) & _).
destruct(relative_key_query s _ hp _ _ _ pos0 _ key _ _ Lay0 End0 Al Relative)as(Sep0 & _ & KeyRoom & _).
pose proof(public_separated_key_frame s t hp r key value ret R Ptr Limit Sep0 ltac:(pose proof(w2n_lt hp);lia) M T K V Run)as W.
pose proof P as((PB & PW & PS & PC) & _).
assert(Pt:truncate_row t hp peer).
{ apply(truncate_row_segments s t hp peer P (proj1(evaluate_invariants _ _ _ _ Run))(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Run))))).
intros b len c Seg Own;destruct(reusable_table_contents_segments s hp _ _ _ _ PC PB PS b len Seg)as(Low & Len & Top).
exact(W b len c (or_intror(conj Low(conj Len Top)))(proj1(apart_as_segments _ _)Apart b len Seg)Own). }
split.
- destruct Fr as(Low & Hi & _);change(w2n heap_limit<=w2n child)in Low;change(w2n child+280<=2965299200)in Hi.
intros off Off;unfold load_table;f_equal;apply(W child 280 _).
+ left;rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia.
+ apply(proj1(apart_as_segments _ _)(older_instance_apart_child s hp r child(proj1 R)ltac:(lia))child 280(conj eq_refl eq_refl)).
+ unfold contained_word;rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia.
- destruct(public_set_relative_key s t hp r key (Word value)ret R Ptr Al Limit Relative M T K V Run)as[Same|(ns & ord & stop & H & Align & New)].
+ pose proof(older_instance_apart_child t heap_limit r child(proj1(truncate_row_heap_limit t hp r Same))(proj1 Fr))as Child.
exists hp,r;exact(conj(N.le_refl _)(conj eq_refl(conj eq_refl(conj Same(conj Pt(conj Apart Child)))))).
+ set(q:=relocated_row r hp ns ord).
pose proof(proj1 New)as Ready;pose proof Ready as(_ & _ & _ & Min2 & Ak2 & An2 & Ao2 & End & pos & next & live & slots & Layout & _).
pose proof Layout as((_ & NR & _) & _ & KN & _).
cbn[relocated_row table_arrays_at array_keys array_nodes array_order]in End,NR,KN.
assert(Grow:w2n hp<=w2n stop)by lia.
pose proof(older_instance_apart_child t heap_limit q child(proj1(truncate_row_heap_limit t stop q New))(proj1 Fr))as Child.
pose proof(relocated_sibling_apart s t hp stop r peer ns ord(proj1 P)(proj1 New)Apart)as Sep.
exists stop,q;exact(conj Grow(conj eq_refl(conj eq_refl(conj New(conj(widen_truncate_row t hp stop peer Grow Pt)(conj Sep Child)))))).
Qed.
End Qzf29.

Module Qzf2a.
Import Qz84b Qz84d.
Import alignment.
Import Qz847 Qza01.
Import Qzd78.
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
Import Qz45f Qz12c Qzb Qzb0 Qzc4 Qz9fb Qz9fa.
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
Import Qzd73 Qza12 Qzd02 Qzcef Qzd74 Qzd69 Qzd6c.
Import Qzc42 Qz89e Qzd75 Qz5bd Qza0c.
Import Qzd76 Qzd79 Qzd7b.
Import Qzd7c Qzd7d Qzd7f.
Import Qza0f.
Import Qz769 Qze2a Qze32 Qze29 Qzc45 Qzd80 Qzd81 Qz1a0 Qz96 Qz518.
Import Qzf10 Qze6d Qze6c Qze73 Qzdff Qz819.
Import Qzf11 Qze6a Qzf25 Qz136.
Import Qzf29 Qzf26 Qz55a.
Theorem buffered_account_set {F}(s t:state 64 F)floor hp child a b key value ret:
child_access_rows s floor child a b ->frame_record child ->w2n floor<=w2n key ->aligned 3 key ->
heap_ptr_at s hp ->aligned 3 hp ->w2n hp<=w2n heap_limit ->w2n key+20<=w2n hp ->
mapped s ->has_word s(strlit "t")(load_table(memory s)child 168) ->has_word s(strlit "key")key ->has_word s(strlit "value")value ->
evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
exists stop target,w2n hp<=w2n stop /\child_access_rows t stop child target b.
Proof.
intros(Pa & Pb & Wa & Wb & Ra & Rb & Apart & Ca & Cb) Fr KeyLow AlKey Ptr Al Lim Fit M T K V Run.
rewrite <-Pa in T.
assert(Rel:relative_table_key(table_address a)(array_order(table_arrays_at a))(array_capacity(table_arrays_at a))key hp(table_bytes a)).
{ right;split;[pose proof Ra as((_ & _ & _ & _ & _ & _ & _ & End & _) & _);unfold key_above_table;lia|rewrite Wa;auto]. }
apply(widen_truncate_row s floor hp a ltac:(lia))in Ra.
apply(widen_truncate_row s floor hp b ltac:(lia))in Rb.
destruct(relative_scratch_set_with_peer s t hp a b child key value ret Ra Rb Apart Fr Ptr Al Lim Rel M T K V Run)as(Keep & stop & target & Grow & Adr & Width & Updated & Peer & Sep & Child).
exists stop,target;split;[exact Grow|unfold child_access_rows;rewrite(Keep 168 ltac:(lia)),(Keep 176 ltac:(lia)),Adr,Width].
exact(conj Pa(conj Pb(conj Wa(conj Wb(conj Updated(conj Peer(conj Sep(conj Child Cb)))))))).
Qed.
End Qzf2a.

Module Qzf2b.
Import Base Classical.
Import words alignment.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qz15 Qzd Qzf Qz1d0 Qz1e Qz7b0 Qz348 Qz1dd Qzb Qz7ca Qz7ad Qz339 Qz33b Qz9ec Qz12c Qz3c6 Qz7d6 Qz25e Qz87a Qz950 Qz7da Qz7b2 Qz9f0 Qz7b1.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import finite_map.
Import panLang.
Import Qz9f1 Qz987 Qz988 Qz7f3 Qz7f1 Qz9b Qz96 Qz1a0 Qz9f2 Qz1e3 Qz9c9.
Import SourceSemantics.
Import Qz9e8 Qz9eb Qz9f3 Qz345 Qz2c4 Qz34d Qz349 Qz7f7 Qza0 Qz26 Qz45f Qz136.
Import Qzd9a Qzd9b Qzd9d Qz9f6 Qz4b2 Qz9f4 Qz34c.
Local Opaque guestAst.
Import Qz2ef Qz9f4 Qzd24.
Import Qzda3 Qzdde Qzddf Qzde0 Qzde1 Qz36b Qz4f8 Qz791 Qz255 Qz30f Qzd9f Qzde2 Qz312 Qza1 Qzde3 Qzda2 Qzda1 Qz206 Qz375 Qz9f5 Qz3ba Qza0 Qz377 Qz79d Qz79a.
Import Qzb12 Qz9e7.
Import Qzb17 Qz848 Qz847 Qz1bd Qz1a0 Qzaf Qz9ad Qzde4 Qz96.
Import alignment.
Import Qzde5.
Import Qzde6 Qzde7 Qz79a Qzd9d Qz10f Qz112.
Import lemmas.
Import asm.
Import panLang.
Import Qzde8 Qz33b Qz1d6 Qz1e2 Qz459 Qz248 Qz30f Qz190.
Import Qz99 Qzb0 Qzde9 Qz9aa Qz9cb.
Local Opaque guestAst guest_table evaluate.
Import Qza27.
Import Qz1d1 Qz105 Qza0.
Import Qze96 Qz7a1 Qz918 Qz822 Qz22 Qz9b Qz1a0 Qz13b Qzd5 Qz1b8.
Import Qze97 Qz1bd Qz19f Qz1e6 Qz505 Qzc4 Qza1.

Import Qz525 Qze98 Qz848 Qz81f Qz5c2 Qz5c0 Qz2c1 Qz12b Qz190.
Import Qzf24 Qzf11 Qzf2a Qze32 Qz769.
Lemma child_access_rows_frame {F}(s t:state 64 F)hp child a b:
state_frame t=state_frame s ->child_access_rows s hp child a b ->child_access_rows t hp child a b.
Proof.
intros Fr (A & B & Wa & Wb & Ra & Rb & Apart & Ca & Cb);pose proof(f_equal (@memory 64 F)Fr:memory t=memory s)as Mem.
unfold child_access_rows;rewrite Mem;exact(conj A(conj B(conj Wa(conj Wb(conj(truncate_row_data s t hp a Mem(f_equal (@memaddrs 64 F)Fr)(f_equal (@be 64 F)Fr)Ra)(conj(truncate_row_data s t hp b Mem(f_equal (@memaddrs 64 F)Fr)(f_equal (@be 64 F)Fr)Rb)(conj Apart(conj Ca Cb)))))))).
Qed.
Theorem warm_buffered_account {F}(s t:state 64 F)child tab key floor hp a b ret:
mapped s ->has_word s(strlit "addr")key ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord child) ->
leaf_table_slot s child 168 tab ->child_access_rows s floor child a b ->frame_record child ->
w2n floor<=w2n key ->aligned 3 key ->heap_ptr_at s hp ->aligned 3 hp ->w2n hp<=w2n heap_limit ->w2n key+20<=w2n hp ->
evaluate(function_body guestFn_warm_address,s)=(Some(panSem.Return ret),t) ->
exists stop target,w2n hp<=w2n stop /\child_access_rows t stop child target b.
Proof.
intros M K Ev (D & Slot) Rows Fr Low Ak Hp Ah Lim Fit Run.
change(evaluate(Seq warm_mark (panLang.Return(Const(n2w 0))),s)=(Some(panSem.Return ret),t))in Run;destruct(returning_sequence warm_mark _ s t ret eq_refl Run)as(mid & Write & End).
assert(EndFrame:state_frame t=state_frame mid).
{ rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;destruct(_<=?_)in End;injection End as _ <-;reflexivity. }
destruct(returning_local_call s mid None _ _ Write)as(pc & l & rt & rv & fin & (vals & Read & L & _) & SetCall & Inner & _).
change(extra.OPT_MMAP(eval s)[frame_slot 168;Var Local(strlit "addr");Const(n2w 1)]=Some vals)in Read.
cbn[extra.OPT_MMAP]in Read;rewrite(frame_slot_read s child 168 tab Ev D Slot)in Read.
change(eval s(Var Local(strlit "addr")))with(FLOOKUP(locals s)(strlit "addr"))in Read;rewrite K in Read;injection Read as <-.
assert(Fs:FLOOKUP guest_table(strlit "htab_set")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(function_body guestFn_htab_set,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fs in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of SetCall with evaluate(_,?st)=_=>set(en:=st)in * end.
assert(Addr:load_table(memory en)child 168=tab)by(change(load_table(memory s)child 168=tab);unfold load_table;unfold gas_cell in Slot;rewrite Slot;reflexivity).
destruct(buffered_account_set en fin floor hp child a b key (n2w 1)rv (child_access_rows_frame s en _ _ _ _ eq_refl Rows)Fr Low Ak Hp Ah Lim Fit M ltac:(rewrite Addr;reflexivity)eq_refl eq_refl SetCall)as(stop & target & Span & Post).
assert(Out:state_frame t=state_frame fin)by(now rewrite EndFrame,Inner).
exists stop,target;exact(conj Span(child_access_rows_frame fin t _ _ _ _ Out Post)).
Qed.
Theorem delegated_buffered_account {F}(s t:state 64 F)child tab key floor hp a b:
mapped s ->has_word s(strlit "daddr")key ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord child) ->
leaf_table_slot s child 168 tab ->child_access_rows s floor child a b ->frame_record child ->
w2n floor<=w2n key ->aligned 3 key ->heap_ptr_at s hp ->aligned 3 hp ->w2n hp<=w2n heap_limit ->w2n key+20<=w2n hp ->evaluate(delegated_warm,s)=(None,t) ->
locals t=locals s /\exists stop target,w2n hp<=w2n stop /\child_access_rows t stop child target b.
Proof.
intros M K Ev Slot Rows Fr Low Ak Hp Ah Lim Fit Run.
destruct(returning_local_call s t None _ _ Run)as(fn & ls & sh & ret & z & (vs & Args & Look & _) & Call & Outer & Names).
cbn[extra.OPT_MMAP eval]in Args;rewrite K in Args;injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "warm_address")=Some([(strlit "addr",One)],(function_body guestFn_warm_address,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st)in * end.
destruct(warm_buffered_account entry z child tab key floor hp a b ret M eq_refl Ev Slot (child_access_rows_frame s entry _ _ _ _ eq_refl Rows)Fr Low Ak Hp Ah Lim Fit Call)as(stop & target & Span & Post).
split;[exact Names|exists stop,target;exact(conj Span(child_access_rows_frame z t _ _ _ _ Outer Post))].
Qed.
End Qzf2b.

Module Qzf2c.
Import Qz9a9.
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
Import Qzd7f Qzd8a Qz84b.
Import Qzd97.
Import Qzd80 Qze02 Qzd7b.
Import Qze0f.
Import Qzd8c.
Import Qze10.
Import Qzf22 Qzdff Qzf11 Qzd81 Qzf2b Qz769 Qz136.
Lemma runtime_msg_state_frame {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first:
state_frame t=state_frame s ->runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->
runtime_message_tables t bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros E G;pose proof G as(hp & old & fresh & warm & H & Al & Lim & _).
assert(Gl:globals t=globals s)by(exact(f_equal (@globals 64 F)E)).
refine(runtime_message_frame s t bs pl rows n bo arr tx log builder msg fence first hp hp G H _ Al(conj(N.le_refl _)Lim) _ _ _ _ _);try now rewrite Gl.
- unfold heap_ptr_at;now rewrite Gl.
- exact(f_equal (@memaddrs 64 F)E).
- exact(f_equal (@be 64 F)E).
- intros;now rewrite(f_equal (@memory 64 F)E:memory t=memory s).
Qed.
Lemma transaction_read_mark_child_rows {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp child a b row key name:
mapped s ->runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->
heap_ptr_at s hp ->frame_record child ->child_access_rows s hp child a b ->
load_table(memory s)child 168=load_table(memory s)msg 152 ->load_table(memory s)child 176=load_table(memory s)msg 160 ->
List.In row tx_rows ->has_word s(strlit name)key ->evaluate(mark_read_call (record_offset row)name,s)=(None,t) ->
child_access_rows t hp child a b.
Proof.
intros M G Ptr Fr R Ac St Member Key Run;pose proof G as(h & old & fresh & warm & H & Al & End & BsFit & TxFit & Floor & Top & First & Bs & Ts & Block & Tx & Warm & Gr & Unique & Bounds).
destruct(row_binding_member s tx tx_rows fresh row Tx Member)as(pre & item & post & _ & (Slot & _)).
destruct(returning_mark_read s t (record_offset row) name tx (table_address item)key (proj1 M) Ts Slot Key Run)
as(en & fin & rv & T & K & V & Entry & Body & Exit).
assert(Me:mapped en)by(change(mapped(state_frame en));rewrite Entry;exact M).
assert(SlotE:gas_cell en(owner_record transaction_fields bs tx msg)(record_offset row)=Word(table_address item))by(change(gas_cell(state_frame en)tx(record_offset row)=Word(table_address item));rewrite Entry;exact(proj2 Slot)).
pose proof(f_equal (@memory 64 F)Entry:memory en=memory s)as Mem.
assert(Hp:heap_ptr_at en hp)by(change(heap_ptr_at(state_frame en)hp);rewrite Entry;exact Ptr).
pose proof(runtime_nonwarm_set_child_rows en fin bs pl rows n bo arr tx log builder msg fence first child hp a b transaction_fields row _ key(n2w 1)rv (runtime_msg_state_frame s en _ _ _ _ _ _ _ _ _ _ _ _ Entry G)Hp(child_access_rows_frame s en _ _ _ _ Entry R)Fr ltac:(now rewrite Mem)ltac:(now rewrite Mem) ltac:(discriminate) Member SlotE Me T K V Body)as New.
exact(child_access_rows_frame fin t _ _ _ _ Exit New).
Qed.
Lemma block_read_mark_child_rows {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp child a b addr ret:
mapped s ->runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->
heap_ptr_at s hp ->frame_record child ->child_access_rows s hp child a b ->
load_table(memory s)child 168=load_table(memory s)msg 152 ->load_table(memory s)child 176=load_table(memory s)msg 160 ->
has_word s(strlit "addr")addr ->evaluate(function_body guestFn_record_pre_state_read,s)=(Some(panSem.Return ret),t) ->
child_access_rows t hp child a b.
Proof.
intros M G Ptr Fr R Ac St Addr Run;pose proof G as(h & old & fresh & warm & H & Al & End & BsFit & TxFit & Floor & Top & First & Bs & Ts & Block & Tx & Warm & Gr & Unique & Bounds).
set(row:=account_index_table).
assert(Member:List.In row(block_rows++[account_index_table]))by(apply in_or_app;right;left;reflexivity).
destruct(row_binding_member s bs _ old row Block Member)as(pre & item & post & _ & (Slot & _)).
destruct(returning_block_mark s t bs (table_address item) ret (proj1 M) Bs Slot Run)
as(en & fin & rv & key & Entry & Exit & Input & T & K & V & Body).
unfold has_word in Input,Addr;rewrite Addr in Input;injection Input as <-.
assert(Me:mapped en)by(change(mapped(state_frame en));rewrite Entry;exact M).
assert(SlotE:gas_cell en(owner_record block_fields bs tx msg)(record_offset row)=Word(table_address item))by(change(gas_cell(state_frame en)bs(record_offset row)=Word(table_address item));rewrite Entry;exact(proj2 Slot)).
pose proof(f_equal (@memory 64 F)Entry:memory en=memory s)as Mem.
assert(Hp:heap_ptr_at en hp)by(change(heap_ptr_at(state_frame en)hp);rewrite Entry;exact Ptr).
pose proof(runtime_nonwarm_set_child_rows en fin bs pl rows n bo arr tx log builder msg fence first child hp a b block_fields row _ addr(n2w 1)rv (runtime_msg_state_frame s en _ _ _ _ _ _ _ _ _ _ _ _ Entry G)Hp(child_access_rows_frame s en _ _ _ _ Entry R)Fr ltac:(now rewrite Mem)ltac:(now rewrite Mem) ltac:(discriminate) Member SlotE Me T K V Body)as New.
exact(child_access_rows_frame fin t _ _ _ _ Exit New).
Qed.
End Qzf2c.

Module Qzf2d.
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
Import Qzea7 Qze11 Qzd22 Qzd2e Qzeb8 Qz876 Qz79a Qz819.
Import Qzf11 Qze6a Qz769 Qzdff Qze32 Qz136 Qzebd.
Theorem dispatch_witness_child_rows input ctxt s0 k sys dispatch en last lower bs child hp a b rv:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz15.entry_call start(function_body guestFn_process_unchecked_system_transaction)sys ->
reached(function_body guestFn_process_unchecked_system_transaction)sys dispatch_body dispatch ->reached dispatch_body dispatch after_block_read en ->
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
FLOOKUP(globals en)(strlit "bs")=Some(ValWord bs) ->heap_ptr_at en hp ->w2n hp<=w2n heap_limit ->w2n sponge_frontier<=w2n bs ->
w2n bs<=w2n(table_address a) ->w2n bs<=w2n(table_address b) ->frame_record child ->
(forall f,f=168 \/f=176 ->dispatch_order dispatch(child+n2w f)%w) ->
child_access_rows en hp child a b ->evaluate(after_block_read,en)=(Some(panSem.Return rv),last) ->lower<=clock last ->
child_access_rows last hp child a b.
Proof.
intros D start Sys Active Site U P Bs Heap Limit Floor LA LB Fr Order (Pa & Pb & Wa & Wb & Ra & Rb & Apart & Ca & Cb) Run Time.
pose proof(reached_trans _ _ _ _ _ _ Active Site)as W;pose proof(reached_trans _ _ _ _ _ _ Sys W)as Root.
destruct(initialized_system_nibble_order input ctxt s0 k sys after_block_read en D Sys W)as(owner & nib & B & Nib & Nlo);rewrite Bs in B;injection B as <-.
assert(C:code start=guest_table)by exact(evaluate_decls_functions _ guestAst s0 D).
assert(Preserve:forall r,w2n bs<=w2n(table_address r) ->truncate_row en hp r ->truncate_row last hp r).
{ intros r Low R;apply(truncate_row_segments en last hp r R(proj1(evaluate_invariants _ _ _ _ Run))(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Run))))).
pose proof R as((Base & Width & Wide & Rep) & _).
pose proof Rep as(_ & _ & _ & _ & _ & pos & next & live & slots & Lay & _).
pose proof Lay as((HR & NR & OR) & KL & KN & _).
intros base len addr Seg (Lo & Hi);pose proof(reusable_table_contents_segments en hp _ _ _ _ Rep Base Wide base len Seg)as(_ & _ & End).
assert(BsLo:w2n bs<=w2n addr)by(destruct Seg as[(-> & ->)|[(-> & ->)|[(-> & ->)|(-> & ->)]]];lia).
apply(witness_word_kept en last addr rv (path_code _ _ C _ _ Root));[|exact Run].
exact(initialized_witness_word input ctxt s0 k en last hp nib addr lower rv D Root Heap Limit ltac:(lia) Nib ltac:(lia)ltac:(lia) U P Run Time). }
assert(Slots:forall f,f=168 \/f=176 ->load_table(memory last)child f=load_table(memory en)child f).
{ intros f Fld;unfold load_table;f_equal.
assert(High:scratchStart<=w2n(child+n2w f)%w)by(destruct Fr as(Low & End & _);change(w2n child+280<=2965299200)in End;rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;destruct Fld as[->| ->];lia);lia).
pose proof Ra as((Base & Width & Wide & Rep) & _).
destruct(reusable_table_contents_segments en hp _ _ _ _ Rep Base Wide (table_address a)88 (or_introl(conj eq_refl eq_refl)))as(_ & _ & Fit).
apply(dispatch_witness_mark_cell input ctxt s0 k dispatch en last rv nib _ D (reached_trans _ _ _ _ _ _ Sys Active)Site High (Order _ Fld) Nib);[change(w2n hp<=scratchStart)in Limit;lia|exact Run]. }
unfold child_access_rows;rewrite !Slots by auto;exact(conj Pa(conj Pb(conj Wa(conj Wb(conj(Preserve a LA Ra)(conj(Preserve b LB Rb)(conj Apart(conj Ca Cb)))))))).
Qed.
End Qzf2d.

Module Qzf2e.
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
Import Qzd8b.
Import Qzd80 Qzd7d.
Import Qzd8c.
Import Qz192 Qzd8d Qze01 Qze00 Qzd81 Qzdff Qza0f Qz2da Qze02 Qz5cc ProtectedGlobal Qz257.
Definition delete_family:=member_name(List.map strlit ["htab_find_leaf";"memeq"]).
Definition delete_keeps k:=forallb(Qz257.entry_ok k delete_family)(functions guestAst) && keeps_key k delete_family(function_body guestFn_htab_del).
Lemma delete_globals_checked:List.forallb delete_keeps(List.map strlit ["bs";"ts";"heap_ptr";"cur_cont"])=true.
Proof. vm_compute;reflexivity. Qed.
Lemma delete_global_read {F}(s t:state 64 F)k ret:List.In k(List.map strlit ["bs";"ts";"heap_ptr";"cur_cont"]) ->
code s=guest_table ->evaluate(function_body guestFn_htab_del,s)=(Some(panSem.Return ret),t) ->FLOOKUP(globals t)k=FLOOKUP(globals s)k.
Proof.
intros I C E;pose proof delete_globals_checked as Check;rewrite forallb_forall in Check;specialize(Check k I).
apply Bool.andb_true_iff in Check as(Closed & Body);exact(run_keeps_key k delete_family Closed (_,s) C Body _ _ E).
Qed.
Import Qze5e Qze33 Qze5d Qz19f Qze2a Qze32.
Import Qze6e.
Lemma owned_runtime_message {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first owns:
message_tables_owning s bs tx msg fence first owns ->
(forall b l,message_table_regions bs pl rows n bo arr tx log builder fence first b l ->owns b l) ->
runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros(hp & old & fresh & warm & H & Al & Limit & BsF & TxF & Fence & Top & First & Bs & Ts & Block & Tx & Warm & (Items & Apart) & Unique & Bounds)Cover.
apply seed_runtime_message;exists hp,old,fresh,warm.
split;[exact H|split;[exact Al|split;[exact Limit|split;[exact BsF|split;[exact TxF|split;[exact Fence|split;[exact Top|split;[exact First|]]]]]]]].
split;[exact Bs|split;[exact Ts|split;[exact Block|split;[exact Tx|split;[exact Warm|split;[split;[|exact Apart]|]]]]]].
- intros r I;destruct(Items r I)as(R & Sep);split;[exact R|intros b len c k O Seg;exact(Sep _ _ _ _ (Cover _ _ O) Seg)].
- split;[exact Unique|intros b len O;apply Bounds;now apply Cover].
Qed.
End Qzf2e.

Module Qzf2f.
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
Import Qzd8b.
Import Qzd80 Qzd7d.
Import Qzd8c.
Import Qz192 Qzd8d Qze01 Qze00 Qzd81 Qzdff Qza0f Qz2da Qze02 Qz5cc ProtectedGlobal Qz257.
Definition delete_family:=member_name(List.map strlit ["htab_find_leaf";"memeq"]).
Definition delete_keeps k:=forallb(Qz257.entry_ok k delete_family)(functions guestAst) && keeps_key k delete_family(function_body guestFn_htab_del).
Lemma delete_globals_checked:List.forallb delete_keeps(List.map strlit ["bs";"ts";"heap_ptr";"cur_cont"])=true.
Proof. vm_compute;reflexivity. Qed.
Lemma delete_global_read {F}(s t:state 64 F)k ret:List.In k(List.map strlit ["bs";"ts";"heap_ptr";"cur_cont"]) ->
code s=guest_table ->evaluate(function_body guestFn_htab_del,s)=(Some(panSem.Return ret),t) ->FLOOKUP(globals t)k=FLOOKUP(globals s)k.
Proof.
intros I C E;pose proof delete_globals_checked as Check;rewrite forallb_forall in Check;specialize(Check k I).
apply Bool.andb_true_iff in Check as(Closed & Body);exact(run_keeps_key k delete_family Closed (_,s) C Body _ _ E).
Qed.
Import Qze5e Qze33 Qze5d Qz19f Qze2a Qze32.
Import Qz136 Qzf0f Qzf11 Qzf13 Qz769.
Lemma runtime_warm_regions {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first child floor a b:
let owns:=message_table_regions bs pl rows n bo arr tx log builder fence first in
runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->child_access_rows s floor child a b ->
load_table(memory s)child 168=load_table(memory s)msg 152 ->load_table(memory s)child 176=load_table(memory s)msg 160 ->
apart_from owns a /\apart_from owns b.
Proof.
intros owns (hp & old & fresh & warm & H & Al & Limit & Bsf & Txf & Floor & Top & First & Bs & Ts & Block & Tx & Warm & Group & Unique & Bounds) C Ac St.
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
rewrite Aeq,Beq;exact(conj(proj2(proj1 Group account Ia))(proj2(proj1 Group storage Ib))).
Qed.
End Qzf2f.

Module Qzf30.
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
Import Qzebd Qz136 Qz769 Qzf2c Qzf2b Qzf2d Qzf2e.
Import Qze13 Qze0e Qzd5 Qzd81 Qz819 Qzf2f Qzf11 Qze32 Qze6a Qzf1f.
Import Qzdff Qza0c Qzf14.
Lemma dispatch_output_child_rows {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first child floor a b hp:
runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->heap_ptr_at s hp ->
child_access_rows s floor child a b ->child_message_links s child msg ->
memaddrs t=memaddrs s ->be t=be s ->
(forall addr,w2n addr+8<=w2n hp ->(forall off,List.In off [104;112;120;168] ->addr<>(msg+n2w off)%w) ->memory t addr=memory s addr) ->
(forall off,off=168 \/off=176 ->gas_cell t child off=gas_cell s child off) ->
child_access_rows t hp child a b /\child_message_links t child msg.
Proof.
intros G Hp R L Dom Byte Keep Slots.
destruct(rebase_child_rows s bs pl rows n bo arr tx log builder msg fence first child floor a b G R (proj1 L)(proj2 L))as(h & H & Al & Lim & R').
assert(h=hp)by(unfold heap_ptr_at in H,Hp;rewrite H in Hp;now injection Hp);subst h.
destruct(runtime_warm_regions s bs pl rows n bo arr tx log builder msg fence first child floor a b G R (proj1 L)(proj2 L))as(A & B).
pose proof G as(h & _ & _ & _ & Ptr & _ & _ & _ & _ & Fence & Top & First & _).
assert(h=hp)by(change(heap_ptr_at s h)in Ptr;unfold heap_ptr_at in Hp,Ptr;rewrite Hp in Ptr;now injection Ptr);subst h.
set(owns:=message_table_regions bs pl rows n bo arr tx log builder fence first).
assert(Reg:owns fence(w2n first-w2n fence))by(right;auto).
assert(Off:forall i,i<=168 ->w2n(msg+n2w i)%w=w2n msg+i)by(intros;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);reflexivity).
assert(Range:forall i,List.In i [104;112;120;168] ->i<=168)by(intros i [<-|[<-|[<-|[<-|[]]]]];lia).
assert(P:forall r,truncate_row s hp r ->apart_from owns r ->truncate_row t hp r).
{ intros r Row Sep;apply(truncate_row_segments s t hp r Row Dom Byte);intros base len addr Seg (Start & End).
pose proof Row as((Base & Width & Wide & Rep) & _).
pose proof(reusable_table_contents_segments s hp _ _ _ _ Rep Base Wide base len Seg)as(_ & _ & Bound).
apply Keep;[lia|];intros i In Eq;apply(f_equal w2n)in Eq;rewrite Off in Eq by exact(Range i In);specialize(Sep fence (w2n first-w2n fence) base len Reg Seg);unfold segment_apart in Sep;pose proof(Range i In);lia. }
assert(C:forall i,i=168 \/i=176 ->load_table(memory t)child i=load_table(memory s)child i)by(intros i I;unfold load_table;f_equal;exact(Slots i I)).
assert(M:forall i,i=152 \/i=160 ->load_table(memory t)msg i=load_table(memory s)msg i).
{ intros i I;unfold load_table;f_equal;apply Keep;[rewrite Off by lia;lia|intros j J Eq;apply(f_equal w2n)in Eq;rewrite !Off in Eq by(pose proof(Range j J);lia);destruct J as[<-|[<-|[<-|[<-|[]]]]];lia]. }
destruct R' as(Pa & Pb & Wa & Wb & Ra & Rb & Apart & Ca & Cb).
split;[unfold child_access_rows;rewrite !C by auto;exact(conj Pa(conj Pb(conj Wa(conj Wb(conj(P a Ra A)(conj(P b Rb B)(conj Apart(conj Ca Cb))))))))|].
unfold child_message_links in *;rewrite !C,!M by auto;exact L.
Qed.
End Qzf30.

Module Qzf31.
Import Qze8c.
Import Qzd80.
Import Qz9f4 Qz2c4 Qz7b0.
Import Qze85 Qzd02.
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
Import Qza27 Qz1d6 Qze75 Qz9aa Qz9cb Qz9d5 Qz9d3 Qzd1a Qz822.
Import Qze76 Qzafb Qzd0e Qz9cc Qz9ca.
Import Qze77 Qze7a Qzdfc Qze7b.
Import Qze7c Qze8d Qzd71 Qzd5b Qzcfb Qzcf9 Qzcf0.
Import Qz34c Qz9f5 Qz9f6 Qzdde.

Import Qze92 Qzde9 Qze8f Qze13 Qzdea Qze94.
Import Qze9e.
Import Qz2c4.
Import Qzdaa.
Import Qzedc Qzede Qz340 Qz312 Qzedd Qz136 Qz2e3.
Import Qz2d0 Qzf1e Qzd80 Qz2c1 Qzd9f Qzf30 Qzd81 Qzf11 Qzf1f Qzee5 Qz362 Qz15 Qz1e Qz45f Qzda3 Qz377.
Lemma scratch_child_rows {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first child floor a b:
runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->child_access_rows s floor child a b ->child_message_links s child msg ->
memaddrs t=memaddrs s ->be t=be s ->(forall addr,w2n addr<scratchStart ->memory t addr=memory s addr) ->
(forall off,off=168 \/off=176 ->gas_cell t child off=gas_cell s child off) ->
exists hp,child_access_rows t hp child a b /\child_message_links t child msg.
Proof.
intros G R L Dom Byte Heap Slots;pose proof G as(hp & _ & _ & _ & H & _ & Limit & _).
exists hp;apply(dispatch_output_child_rows s t bs pl rows n bo arr tx log builder msg fence first child floor a b hp G H R L Dom Byte);[intros addr Bound _;apply Heap;change(w2n hp<=scratchStart)in Limit;lia|exact Slots].
Qed.
Lemma snapshot_child_rows {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first child floor a b rec:
runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->child_access_rows s floor child a b ->child_message_links s child msg ->
memaddrs t=memaddrs s ->be t=be s ->code s=guest_table ->globals t=globals s ->FLOOKUP(globals t)(strlit "cur_cont")=Some(ValWord rec) ->
frame_record child ->scratchStart<=w2n rec ->w2n rec+104<=w2n child ->caller_path(before_call "frame_start") process_launch_tail t prepared s ->
exists hp,child_access_rows t hp child a b /\child_message_links t child msg.
Proof.
intros G R L Dom Byte C Gl Cur Fr Low Gap Path.
apply(scratch_child_rows s t bs pl rows n bo arr tx log builder msg fence first child floor a b G R L Dom Byte).
- exact(snapshot_heap_words s t rec C Gl Cur Low ltac:(pose proof(w2n_lt child);lia) Path).
- intros off O;rewrite Gl in Cur;destruct(before_mark_state _ _ _ _ _ Path)as(last & Snap & Same).
destruct(snapshot_effect s last rec C Cur Snap)as(_ & Keep);injection Same as Mt _;unfold gas_cell;rewrite <-Mt;apply Keep;intro E;apply(f_equal w2n)in E.
pose proof(proj1(proj2 Fr))as End;change(w2n child+280<=2965299200)in End;rewrite !frame_slot_offset in E by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
Lemma quiet_start_child_rows {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first child floor a b rec rv:
runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->child_access_rows s floor child a b ->child_message_links s child msg ->
mapped s ->empty_word s ->active_child s child ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->
frame_record child ->scratchStart<=w2n rec ->w2n rec+104<=w2n child ->quiet_system_message s child ->
evaluate(function_body guestFn_frame_start,s)=(Some(panSem.Return rv),t) ->
exists hp,child_access_rows t hp child a b /\child_message_links t child msg.
Proof.
intros G R L M Empty Ev Cur Fr Low Gap Q Run.
destruct(quiet_start_table_words s t child rec rv M Empty Ev Cur Fr Gap Q Run)as(_ & Keep).
pose proof(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
apply(scratch_child_rows s t bs pl rows n bo arr tx log builder msg fence first child floor a b G R L Dom Byte).
all: pose proof(proj1 Fr)as Base;pose proof(proj1(proj2 Fr))as End;change(w2n child+280<=2965299200)in End.
- intros addr H;apply Keep;split;[intros i I E;apply(f_equal w2n)in E;assert(i<=192)by(repeat destruct I as[<-|I];try contradiction;lia);rewrite frame_slot_offset in E by(change(dimword 64)with 18446744073709551616;lia);lia|intro E;apply(f_equal w2n)in E;rewrite frame_slot_offset in E by(change(dimword 64)with 18446744073709551616;lia);lia].
- intros off O;unfold gas_cell;apply Keep;split.
+ intros i I E;apply(f_equal w2n)in E;repeat destruct I as[<-|I];try contradiction;rewrite !frame_slot_offset in E by(change(dimword 64)with 18446744073709551616;lia);lia.
+ intro E;apply(f_equal w2n)in E;rewrite !frame_slot_offset in E by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
End Qzf31.

Module Qzf32.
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
Lemma child_rows_data {F}(s t:state 64 F)hp child a b:
memory t=memory s ->memaddrs t=memaddrs s ->be t=be s ->child_access_rows s hp child a b ->child_access_rows t hp child a b.
Proof.
intros Mem Dom Byte(Pa & Pb & Wa & Wb & Ra & Rb & Apart & Ca & Cb);unfold child_access_rows;rewrite Mem.
exact(conj Pa(conj Pb(conj Wa(conj Wb(conj(truncate_row_data s t hp a Mem Dom Byte Ra)(conj(truncate_row_data s t hp b Mem Dom Byte Rb)(conj Apart(conj Ca Cb)))))))).
Qed.
Lemma key_buffer_child_rows {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first child hp a b:
let buf:=block_key_address bs in runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->
child_access_rows s hp child a b ->child_message_links s child msg ->frame_record child ->storage_key_order bs tx ->
memaddrs t=memaddrs s ->be t=be s ->unchanged_around_bytes s t(w2n buf)52 ->
child_access_rows t hp child a b /\child_message_links t child msg.
Proof.
intros buf G R L Fr(Lo & Hi)Dom Byte Around;pose proof R as(Pa & Pb & Wa & Wb & Ra & Rb & Apart & Ca & Cb).
destruct(runtime_warm_regions s bs pl rows n bo arr tx log builder msg fence first child hp a b G R (proj1 L)(proj2 L))as(A & B).
set(owns:=message_table_regions bs pl rows n bo arr tx log builder fence first).
assert(O:owns buf 64)by(left;apply active_key_region).
assert(P:forall r,truncate_row s hp r ->apart_from owns r ->truncate_row t hp r).
{ intros r Row Sep;apply(truncate_row_segments s t hp r Row Dom Byte);intros base len addr Seg (Start & End);apply Around;specialize(Sep buf 64 base len O Seg);unfold segment_apart in Sep;lia. }
pose proof G as(h & _ & _ & _ & _ & _ & Limit & BsF & TxF & Mf & Top & First & _).
change(w2n buf+64<=w2n tx)in Hi.
assert(KeepC:forall off,off<=176 ->load_table(memory t)child off=load_table(memory s)child off).
{ intros off Small;unfold load_table;f_equal;apply Around;right;destruct Fr as(Floor & End & _);change(w2n h<=scratchStart)in Limit;change(w2n child+280<=2965299200)in End;rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia. }
assert(KeepM:forall off,off+8<=176 ->load_table(memory t)msg off=load_table(memory s)msg off).
{ intros off Small;unfold load_table;f_equal;apply Around;right;rewrite frame_slot_offset by(pose proof(w2n_lt h);lia);lia. }
split;[unfold child_access_rows;rewrite !KeepC by lia;exact(conj Pa(conj Pb(conj Wa(conj Wb(conj(P a Ra A)(conj(P b Rb B)(conj Apart(conj Ca Cb))))))))|].
unfold child_message_links in *;rewrite !KeepC,!KeepM by lia;exact L.
Qed.
End Qzf32.

Module Qzf33.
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
Import Qzee9 Qz2ef.
Import Qzb4 Qzf31 Qzf11 Qzf1f.
Import Qza1 Qzf32 Qzf14 Qz819 Qzd81 Qzdff Qzf30.
Definition linked_driver_memory {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first child a b:=
runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first /\
(exists hp,child_access_rows s hp child a b) /\child_message_links s child msg.
Lemma linked_driver_heap_words {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first child a b:
linked_driver_memory s bs pl rows n bo arr tx log builder msg fence first child a b ->
(forall k,List.In k table_global_keys ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->
memaddrs t=memaddrs s ->be t=be s ->(forall addr,w2n addr+8<=scratchStart ->memory t addr=memory s addr) ->
(forall off,off=168 \/off=176 ->gas_cell t child off=gas_cell s child off) ->
linked_driver_memory t bs pl rows n bo arr tx log builder msg fence first child a b.
Proof.
intros(G & (floor & R) & L) Keys Dom Byte Heap Slots;pose proof G as(hp & _ & _ & _ & H & Al & Limit & _).
assert(Ht:heap_ptr_at t hp)by(unfold heap_ptr_at;rewrite Keys by(cbn;auto);exact H).
assert(W:forall addr,w2n addr+8<=w2n hp ->memory t addr=memory s addr)by(intros;apply Heap;change(w2n hp<=scratchStart)in Limit;lia).
split;[apply(runtime_message_frame s t bs pl rows n bo arr tx log builder msg fence first hp hp G H Ht Al (conj(N.le_refl _)Limit));try assumption;apply Keys;cbn;auto|].
destruct(dispatch_output_child_rows s t bs pl rows n bo arr tx log builder msg fence first child floor a b hp G H R L Dom Byte (fun addr Bound _=>W addr Bound) Slots)as(Rt & Lt);split;[exists hp;exact Rt|exact Lt].
Qed.
Lemma linked_driver_same_data {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first child a b:
memory_globals t=memory_globals s ->memaddrs t=memaddrs s ->be t=be s ->
linked_driver_memory s bs pl rows n bo arr tx log builder msg fence first child a b ->
linked_driver_memory t bs pl rows n bo arr tx log builder msg fence first child a b.
Proof.
intros E D B L;apply(linked_driver_heap_words s t bs pl rows n bo arr tx log builder msg fence first child a b L);try assumption.
- intros;now rewrite(f_equal snd E:globals t=globals s).
- intros;now rewrite(f_equal fst E:memory t=memory s).
- intros;unfold gas_cell;now rewrite(f_equal fst E:memory t=memory s).
Qed.
End Qzf33.

Module Qzf34.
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
Import Qzee9 Qz2ef.
Import Qzb4 Qzf31 Qzd81 Qzf11 Qzf1f.
Import Qzf33.
Lemma slot_helper_linked_memory {F}(s t:state 64 F)f args p ls rt ev r bs pl rows n bo arr tx log builder msg fence first a b:
member_name mark_slot_helpers f=true ->mapped s ->active_child s ev ->frame_record ev ->
linked_driver_memory s bs pl rows n bo arr tx log builder msg fence first ev a b ->
Qz1d0.entry_call s f args p ls rt ->evaluate(p,set_locals ls(dec_clock s))=(r,t) ->
linked_driver_memory t bs pl rows n bo arr tx log builder msg fence first ev a b.
Proof.
intros Name M Ev Fr G Enter Run;set(en:=set_locals ls(dec_clock s))in *.
destruct mark_slot_programs as(Calls & Globals).
pose proof Enter as(vs & A & Look & _);rewrite(proj1 M)in Look.
pose proof(slot_calls_checked _ _ Calls f vs p ls rt Name Look)as Check.
assert(Keep:forall addr,(forall i,List.In i mark_safe_slots ->addr<>(ev+n2w i)%w) ->memory t addr=memory s addr).
{ intros addr Away;pose proof(frame_slots_separate p en ev _ _ addr (proj1 M) Ev (slot_globals_checked _ _ Globals) (slot_calls_checked _ _ Calls) Check Away)as Safe.
exact(run_memory_cell p en addr (proj1 M) Safe (p,en)(reached_root _ _) (Qz256.checked_callee _ _ _ _ _ _ (proj1 M) Enter) r t Run). }
pose proof(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
apply(linked_driver_heap_words s t bs pl rows n bo arr tx log builder msg fence first ev a b G);try assumption.
- intros k In;pose proof((proj1(forallb_forall _ _))table_helper_keys k In)as Closed.
pose proof(allowed_callee k _ Closed s f args p ls rt (proj1 M) Enter Name)as Bdy.
exact(run_keeps_key _ _ Closed (p,en)(proj1 M) Bdy r t Run).
- intros addr H;apply Keep;intros i [<-|[<-|[<-|[<-|[]]]]];apply scratch_frame_slot_disjoint;try exact Fr;lia.
- intros off O;unfold gas_cell;apply Keep;intros i I E;apply offset_equal in E;[destruct I as[<-|[<-|[<-|[<-|[]]]]];lia|change(dimword 64)with 18446744073709551616;lia|destruct I as[<-|[<-|[<-|[<-|[]]]]];reflexivity].
Qed.
Lemma pop_linked_memory {F}(s t:state 64 F)ev r bs pl rows n bo arr tx log builder msg fence first a b:
mapped s ->active_child s ev ->frame_record ev ->
linked_driver_memory s bs pl rows n bo arr tx log builder msg fence first ev a b ->
evaluate(function_body guestFn_stack_pop,s)=(r,t) ->finish_or_error r ->
linked_driver_memory t bs pl rows n bo arr tx log builder msg fence first ev a b.
Proof.
intros M Ev Fr G Run Flow.
assert(Keep:forall addr,addr<>(ev+n2w 16)%w ->memory t addr=memory s addr).
{ destruct r as[[| | | |rv|tag exn|evt]|];try contradiction Flow.
- destruct(active_frame_read s ev 16 M Fr Ev ltac:(lia) eq_refl)as(sp & Read).
exact(proj2(proj2(stack_pop_frame s t ev sp rv Ev Read Run))).
- intros;now rewrite(f_equal fst(pop_exception_memory s t tag exn (proj1 M) Run):memory t=memory s). }
pose proof(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
apply(linked_driver_heap_words s t bs pl rows n bo arr tx log builder msg fence first ev a b G);try assumption.
- intros k In;destruct r as[[| | | |rv|tag exn|evt]|];try contradiction Flow.
+ destruct(active_frame_read s ev 16 M Fr Ev ltac:(lia) eq_refl)as(sp & Read);now rewrite(proj1(stack_pop_frame s t ev sp rv Ev Read Run)).
+ now rewrite(f_equal snd(pop_exception_memory s t tag exn (proj1 M) Run):globals t=globals s).
- intros addr H;apply Keep;apply scratch_frame_slot_disjoint;try exact Fr;lia.
- intros off O;unfold gas_cell;apply Keep;intro E;destruct O as[->| ->];apply offset_equal in E;[discriminate|reflexivity|reflexivity|discriminate|reflexivity|reflexivity].
Qed.
End Qzf34.

Module Qzf35.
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
Import Qza1 Qz2d2 Qz1e Qz2c6.
Import Qz2d0 Qz2d4 Qz373.
Import Qz375 Qz202 Qza0 Qz378 Qz36a Qz352.
Import Qz4b9 Qz4bc Qz285 Qz2e8.
Import Qz180.
Import Qz4bf Qz4be Qz4c0 Qz4c1 Qz357.
Import Qz4c5 Qz1e8 Qz48a Qz48b Qz36b Qz164 Qz273 Qz1e0 Qza2 Qz166 Qz190.
Import Qz4c7 Qz4c8.
Import Qz4c9.
Import Qz19d Qz1b8 Qzfe Qz4c6 Qz22 Qzd5 Qz9c Qz4bd.
Import Qz4ca Qz9a Qz8a.
Import Parameters.
Import Qzd9f Qzee9 Qz4cb Qz4cd Qz4cf.
Definition away_stack_fields (ev addr:word 64):=forall i,List.In i [8;16;232] ->addr<>(ev+n2w i)%w.
Definition above_stack_frame {F}(s t:state 64 F)(ev top:word 64):=forall addr,w2n top<=w2n addr ->away_stack_fields ev addr ->memory t addr=memory s addr.
Lemma growth_install_above {F}(s t:state 64 F)ev ns sp cap top:
mapped s ->frame_record ev ->active_child s ev ->has_word s(strlit "ns")ns ->has_word s(strlit "sp")sp ->has_word s(strlit "ncap")cap ->
scratchStart<=w2n ns ->w2n sp<=1024 ->w2n ns+32*w2n sp<=w2n top ->evaluate(grow_install,s)=(None,t) ->above_stack_frame s t ev top /\active_child t ev /\gas_cell t ev 8=panSem.Word ns /\locals t=locals s /\gas_cell t ev 232=panSem.Word cap /\globals t=globals s.
Proof.
intros M Fr Ev Ns Sp Cap Low Limit Fit Run;destruct(seq_done _ _ _ _ Run)as(u & Copy & Rest).
destruct(seq_done _ _ _ _ Rest)as(v & Base & Size).
destruct(Qz19d.copy_call_range s u (Var Local(strlit "ns")) (gas_load(strlit "ev")8) (Panop Mul[Var Local(strlit "sp");panLang.Const(n2w 32)]) ns (32*w2n sp) (proj1 M) Ns (times_slot_bytes _ _ _ Sp)
ltac:(change(dimword 64)with 18446744073709551616;lia) ltac:(pose proof(w2n_lt top);lia) Copy)as(Loc & Around).
pose proof(globals_check_sound _ copy_globals_env grow_copy eq_refl s u _ (proj1 M) Copy)as Gu.
assert(Eu:active_child u ev)by(unfold active_child;rewrite Gu;exact Ev).
assert(Nu:has_word u(strlit "ns")ns)by(unfold has_word;rewrite Loc;exact Ns).
destruct(stored_word _ _ _ _ _ _ (gas_address_eval u _ ev 8 Eu) (Nu:eval u(Var Local(strlit "ns"))=Some(ValWord ns)) Base)as(_ & New & B).
destruct(store_keeps_bindings _ _ _ _ Base)as(Lv & Gv).
assert(Ev':active_child v ev)by(unfold active_child;now rewrite Gv,Gu).
assert(Cv:has_word v(strlit "ncap")cap)by(unfold has_word;rewrite Lv,Loc;exact Cap).
destruct(stored_word _ _ _ _ _ _ (gas_address_eval v _ ev 232 Ev') (Cv:eval v(Var Local(strlit "ncap"))=Some(ValWord cap)) Size)as(_ & NewCap & Z).
destruct(store_keeps_bindings _ _ _ _ Size)as(Lt & Gt).
split;[intros a Bound Away;rewrite Z,B by(apply Away;cbn;auto);apply Around;right;lia|].
split;[unfold active_child;now rewrite Gt,Gv,Gu|split;[unfold gas_cell;rewrite Z;[exact New|intro E;apply offset_equal in E;[discriminate|reflexivity|reflexivity]]|split;[congruence|split;[exact NewCap|congruence]]]].
Qed.
Theorem growth_alloc_above {F}(s t:state 64 F)ev sp capacity fp top:
mapped s ->frame_record ev ->active_child s ev ->has_word s(strlit "sp")sp ->has_word s(strlit "ncap")capacity ->
FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord top) ->FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord fp) ->
scratchStart<=w2n fp ->w2n fp<=w2n top ->w2n sp<w2n capacity ->w2n capacity<=1024 ->
evaluate(grow_alloc,s)=(None,t) ->above_stack_frame s t ev top /\active_child t ev /\locals t=locals s /\exists base,gas_cell t ev 8=panSem.Word base /\scratchStart<=w2n base /\w2n base+32*w2n capacity<=w2n top /\gas_cell t ev 232=panSem.Word capacity /\FLOOKUP(globals t)(strlit "frame_mem_ptr")=Some(ValWord fp) /\FLOOKUP(globals t)(strlit "scratch_ptr")=Some(ValWord base) /\w2n fp<=w2n base.
Proof.
intros M Fr Ev Sp Cap Hi Lo Floor Ordered Bigger Limit E.
destruct(bind_done_state _ _ _ _ _ s t E) as (vs & b & ls & rt & val & u & z & A & L & B & Install & ->).
pose proof(times_slot_bytes _ _ _ Cap) as Bytes.
cbn [extra.OPT_MMAP] in A;rewrite Bytes in A;injection A as <-.
unfold lookup_code in L;rewrite(proj1 M),scratch_lookup_sized in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
set(bytes:=n2w(32*w2n capacity):word 64) in *.
lazymatch type of B with evaluate(_,?st)=_=>set(entry:=st) in B end.
destruct(scratch_sized_return bytes entry u val (proj1 M) eq_refl B) as (p & low & H & Fp & Lower & Fits & -> & Mem & G).
change(FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord p)) in H;rewrite Hi in H;injection H as <-.
change(FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord low)) in Fp;rewrite Lo in Fp;injection Fp as <-.
set(ns:=scratch_base bytes top) in *;specialize(Fits Ordered).
assert(Sz:w2n bytes=32*w2n capacity) by(unfold bytes;rewrite w2n_n2w,N.mod_small;[reflexivity|change(32*w2n capacity<18446744073709551616);lia]).
lazymatch type of Install with evaluate(_,?st)=_=>set(x:=st)in Install end.
assert(Map:mapped x)by exact(mapped_preserved _ _ _ _ B M).
assert(Ex:active_child x ev)by(change(FLOOKUP(globals u)(strlit "ev")=Some(ValWord ev));rewrite G,FLOOKUP_UPDATE;exact Ev).
assert(K:has_word x(strlit "sp")sp /\has_word x(strlit "ncap")capacity)by(unfold x,has_word;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto).
pose proof(growth_install_above x z ev ns sp capacity top Map Fr Ex eq_refl (proj1 K)(proj2 K) ltac:(lia) ltac:(lia) ltac:(pose proof(w2n_lt top);lia) Install)as(Copy & Active & Ptr & Loc & NewCap & Gl).
split;[|split;[exact Active|split;[unfold leave_local;cbn[locals set_locals];rewrite Loc;apply restore_single|exists ns;split;[exact Ptr|split;[lia|split;[lia|split;[exact NewCap|]]]];change(globals(leave_local s z(strlit "ns")))with(globals z);rewrite Gl;change(globals x)with(globals u);rewrite G,!FLOOKUP_UPDATE;auto]]].
intros a Bound Away;change(memory z a=memory s a);rewrite(Copy a Bound Away);exact(f_equal(fun mem=>mem a) Mem).
Qed.
End Qzf35.

Module Qzf36.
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
Import Qza1 Qz2d2 Qz1e Qz2c6.
Import Qz2d0 Qz2d4 Qz373.
Import Qz375 Qz202 Qza0 Qz378 Qz36a Qz352.
Import Qz4b9 Qz4bc Qz285 Qz2e8.
Import Qz180.
Import Qz4bf Qz4be Qz4c0 Qz4c1 Qz357.
Import Qz4c5 Qz1e8 Qz48a Qz48b Qz36b Qz164 Qz273 Qz1e0 Qza2 Qz166 Qz190.
Import Qz4c7 Qz4c8.
Import Qz4c9.
Import Qz19d Qz1b8 Qzfe Qz4c6 Qz22 Qzd5 Qz9c Qz4bd.
Import Qz4ca Qz9a Qz8a.
Import Parameters.
Import Qzd9f Qzee9 Qz4cb Qz4cd Qz4cf.
Import Qz4ce Qzeee Qz4cc Qzee8 Qz171 Qze74 Qz257 Qz255.
Import Qzf35.
Lemma growth_body_above {F} (s t:state 64 F) ev sp cap fp top:
mapped s ->frame_record ev ->active_child s ev ->has_word s(strlit "sp")sp ->has_word s(strlit "cap")cap ->
FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord top) ->FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord fp) ->
scratchStart<=w2n fp ->w2n fp<=w2n top ->w2n sp=w2n cap ->0<w2n cap<1024 ->
evaluate(grow_body,s)=(None,t) ->above_stack_frame s t ev top /\active_child t ev /\locals t=locals s /\exists base,gas_cell t ev 8=panSem.Word base /\scratchStart<=w2n base /\w2n base+32*increase_capacity cap<=w2n top /\gas_cell t ev 232=panSem.Word(n2w(increase_capacity cap)) /\FLOOKUP(globals t)(strlit "frame_mem_ptr")=Some(ValWord fp) /\FLOOKUP(globals t)(strlit "scratch_ptr")=Some(ValWord base) /\w2n fp<=w2n base.
Proof.
intros M Fr Ev Sp Cap Hi Lo Floor O At Range E.
set(size:=2*w2n cap).
assert(Fit:size<dimword 64) by(unfold size;change(dimword 64) with 18446744073709551616;lia).
assert(Double:eval s(Panop Mul [Var Local(strlit "cap");panLang.Const(n2w 2)])=Some(ValWord(n2w size))).
{ cbn [eval extra.OPT_MMAP];rewrite Cap;change(Some(ValWord(cap*n2w 2)%w)=Some(ValWord(n2w size)));rewrite <-(n2w_w2n cap) at 1;rewrite word_mul_n2w,N.mul_comm;reflexivity. }
rewrite evaluate_eqn in E;cbn [grow_body evaluate_body] in E;rewrite Double in E.
assert(Sh:bool_decide(One=shape_of(ValWord(n2w size:word 64)))=true) by(apply bool_decide_spec;reflexivity);rewrite Sh in E.
set(x:=set_var(strlit "ncap")(ValWord(n2w size))s).
change(match evaluate(Seq clamp_operand grow_alloc,x) with (o,u)=>(o,leave_local s u (strlit "ncap")) end=(None,t)) in E.
destruct(evaluate(Seq clamp_operand grow_alloc,x)) as [r u] eqn:B in E;injection E as -> <-.
destruct(seq_done _ _ _ _ B) as (y & Clamp & Alloc).
pose proof(clamp_result x y size eq_refl Fit Clamp) as Y.
set(n:=increase_capacity cap).
assert(Ncap:w2n(n2w n:word 64)=n) by(rewrite w2n_n2w,N.mod_small;[reflexivity|unfold n,increase_capacity;change(dimword 64) with 18446744073709551616;lia]).
assert(Env:memory_globals y=memory_globals s /\ mapped y /\locals y=locals s |+ (strlit "ncap",ValWord(n2w n))).
{ rewrite Y;unfold n,increase_capacity;fold size;destruct(N.ltb_spec 1024 size) as [Big|Small].
- rewrite N.min_l by lia;split;[reflexivity|split;[exact M|]];unfold x;cbn [set_var set_locals locals];apply fmap_eq_flookup;intro k;rewrite !FLOOKUP_UPDATE;repeat destruct(decide _);congruence.
- rewrite N.min_r by lia;auto. }
destruct Env as (Eq & My & Loc);pose proof(f_equal snd Eq) as G;change(globals y=globals s) in G.
assert(Keys:has_word y(strlit "sp")sp /\has_word y(strlit "ncap")(n2w n))by(unfold has_word;rewrite Loc,!FLOOKUP_UPDATE;auto).
assert(Ey:active_child y ev)by(unfold active_child;now rewrite G).
destruct(growth_alloc_above y u ev sp (n2w n) fp top My Fr Ey (proj1 Keys)(proj2 Keys)
ltac:(rewrite G;exact Hi) ltac:(rewrite G;exact Lo) Floor O ltac:(rewrite Ncap;unfold n,increase_capacity;lia) ltac:(rewrite Ncap;apply N.le_min_l) Alloc)as(Keep & Eu & Lu & ns & Base & Low & Span & CapU & FpU & TopU & Bound).
split;[intros a BoundA Away;change(memory u a=memory s a);rewrite(Keep a BoundA Away);exact(f_equal(fun mem=>mem a)(f_equal fst Eq))|].
split;[exact Eu|split;[unfold leave_local;cbn[set_locals locals];rewrite Lu,Loc;apply restore_single|exists ns;rewrite Ncap in Span;repeat split;assumption]].
Qed.
Theorem grown_push_above_and_fields {F}(s t:state 64 F)ev sp cap fp top ret:
mapped s ->frame_record ev ->active_child s ev ->gas_cell s ev 16=panSem.Word sp ->gas_cell s ev 232=panSem.Word cap ->
FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord top) ->FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord fp) ->
scratchStart<=w2n fp ->w2n fp<=w2n top ->w2n sp=w2n cap ->0<w2n cap<1024 ->
(forall v,FLOOKUP(locals s)(strlit "v")=Some v ->N.of_nat(List.length(flatten v))<=4) ->
evaluate(function_body guestFn_stack_push,s)=(Some(panSem.Return ret),t) ->above_stack_frame s t ev top /\(w2n top<=w2n ev ->exists base,gas_cell t ev 8=panSem.Word base /\gas_cell t ev 16=panSem.Word(sp+n2w 1)%w /\gas_cell t ev 232=panSem.Word(n2w(increase_capacity cap)) /\scratchStart<=w2n base /\w2n base+32*increase_capacity cap<=w2n top /\FLOOKUP(globals t)(strlit "frame_mem_ptr")=Some(ValWord fp) /\FLOOKUP(globals t)(strlit "scratch_ptr")=Some(ValWord base) /\w2n fp<=w2n base).
Proof.
intros M Fr Ev Sp Cap Hi Lo Floor Ordered At Range Width E.
assert(D:forall i,List.In i [16;232] ->memaddrs s(ev+n2w i)%w) by(intros i In;apply(scalar_frame_access _ _ _ M Fr);destruct In as [<-|[<-|[]]];vm_compute;congruence).
destruct(scalar_decl_result _ _ _ s t sp _ (frame_slot_read s ev 16 sp Ev (D 16 ltac:(cbn;auto)) Sp) E) as (u & B & Last).
set(x:=set_var(strlit "sp")(ValWord sp)s) in B.
destruct(scalar_decl_result _ _ _ x u cap _ (frame_slot_read x ev 232 cap Ev (D 232 ltac:(cbn;auto)) Cap) B) as (v & Body & End).
set(y:=set_var(strlit "cap")(ValWord cap)x) in Body.
assert(K:has_word y(strlit "sp")sp /\has_word y(strlit "cap")cap) by(unfold y,x,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto).
change(evaluate(Seq stack_growth_test after_growth,y)=(Some(panSem.Return ret),v)) in Body.
rewrite evaluate_eqn in Body;cbn [evaluate_body] in Body;rewrite fix_clock_evaluate in Body.
destruct(evaluate(stack_growth_test,y)) as [[out|] mid] eqn:Test.
{ injection Body as -> ->;pose proof(growth_test_normal y v sp cap _ (proj1 K) (proj2 K) At (proj2 Range) Test) as R.
exfalso;exact(falls_through_sound grow_body eq_refl y v _ R). }
rename Body into After.
destruct(growth_body_above y mid ev sp cap fp top M Fr Ev (proj1 K)(proj2 K) Hi Lo Floor Ordered At Range (growth_test_normal y mid sp cap _ (proj1 K)(proj2 K) At (proj2 Range) Test))as(Keep & Em & Loc & ns & Base & Low & Span & CapU & FpU & TopU & Bound).
assert(Sm:has_word mid(strlit "sp")sp) by(unfold has_word;rewrite Loc;apply K).
pose proof(below_limit_tail mid v sp _ Sm ltac:(lia) After) as Tail.
assert(Wid:forall z,FLOOKUP(locals mid)(strlit "v")=Some z ->N.of_nat(List.length(flatten z))<=4).
{ intros z V;apply(Width z);rewrite Loc in V;unfold y,x in V;cbn [set_var set_locals locals] in V;rewrite !FLOOKUP_UPDATE in V;exact V. }
pose proof(mapped_preserved _ _ _ _ Test (M:mapped y))as Mm.
assert(Read:eval mid(gas_load(strlit "ev")8)=Some(ValWord ns))by(apply(frame_slot_read mid ev 8 ns Em);[apply(scalar_frame_access mid ev 8 Mm Fr);vm_compute;congruence|exact Base]).
split.
- intros a BoundA Away;rewrite(f_equal fst(eq_trans Last End):memory t=memory v).
pose proof(returning_push_tail_frame mid v ev ns sp ret Em Read Sm ltac:(unfold increase_capacity in Span;pose proof(w2n_lt top);lia) Wid Tail a)as W.
rewrite W;[exact(Keep a BoundA Away)|right;unfold increase_capacity in Span;lia|apply Away;cbn;auto].
- intro Top;assert(Sz:w2n(n2w(increase_capacity cap):word 64)=increase_capacity cap)by(rewrite w2n_n2w,N.mod_small;[reflexivity|unfold increase_capacity;change(dimword 64)with 18446744073709551616;lia]).
destruct(push_tail_updates_height mid v ev ns sp (n2w(increase_capacity cap)) ret Mm Fr Em Base CapU Sm ltac:(rewrite Sz;lia) ltac:(rewrite Sz;unfold increase_capacity;lia) Wid Tail)as(Gl & Ptr & CapV & Height).
exists ns;pose proof(eq_trans Last End)as Eq;injection Eq as Mem Globals.
unfold gas_cell in *;rewrite Mem,Globals,Gl;repeat split;assumption.
Qed.
End Qzf36.

Module Qzf37.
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
Lemma push_linked_memory {F}(s t:state 64 F)ev r bs pl rows n bo arr tx log builder msg fence first a b:
mapped s ->frame_record ev ->active_child s ev ->placed_stack s ev ->
(forall v,FLOOKUP(locals s)(strlit "v")=Some v ->N.of_nat(List.length(flatten v))<=4) ->
linked_driver_memory s bs pl rows n bo arr tx log builder msg fence first ev a b ->
evaluate(function_body guestFn_stack_push,s)=(r,t) ->finish_or_error r ->
linked_driver_memory t bs pl rows n bo arr tx log builder msg fence first ev a b.
Proof.
intros M Fr Ev Stack Width G Run Flow.
destruct Stack as(base & sp & cap & fp & top & B & Sp & Cap & Size & Limit & Low & Gap & High & Bottom & Floor & Ordered & Top).
assert(Off:forall i,i=168 \/i=176 ->w2n(ev+n2w i)%w=w2n ev+i).
{ intros;rewrite frame_slot_offset by(pose proof(proj1(proj2 Fr))as EndFr;change(w2n ev+280<=2965299200)in EndFr;change(dimword 64)with 18446744073709551616;lia);reflexivity. }
assert(Free:forall i,i=168 \/i=176 ->away_stack_fields ev(ev+n2w i)%w).
{ intros i I j [<-|[<-|[<-|[]]]] E;apply offset_equal in E;try reflexivity;try(change(dimword 64)with 18446744073709551616;lia);lia. }
pose proof(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
apply(linked_driver_heap_words s t bs pl rows n bo arr tx log builder msg fence first ev a b G);try assumption.
{ intros k In;exact(globals_check_sound k _ (routine_keeps_global_sound k 6) _ ((proj1(forallb_forall _ _))push_table_keys k In) s t _ (proj1 M) Run). }
all: destruct r as[[| | | |rv|tag exn|evt]|];try contradiction Flow.
- intros addr Small;destruct(N.lt_ge_cases(w2n sp)(w2n cap))as[Room|Full].
+ apply(returning_stack_push_frame s t ev base cap sp rv M Fr Ev B Sp Cap Room (proj2 Limit) ltac:(pose proof(w2n_lt ev);lia) Width Run addr);[left;lia|apply scratch_frame_slot_disjoint;try exact Fr;lia].
+ destruct(N.lt_ge_cases(w2n cap)1024)as[Grow|Max].
* exact(returning_grown_push_heap s t ev sp cap fp top rv M Fr Ev Sp Cap High Bottom Floor Ordered ltac:(lia) ltac:(lia) Width Run addr Small).
* destruct(full_stack_exit s t ev sp cap _ M Fr Ev Sp Cap Max Full Run)as([Bad|Bad] & _);discriminate Bad.
- change(tag=strlit "EvmErr")in Flow;subst tag;intros;destruct(caught_stack_push s t ev sp cap exn M Fr Ev Sp Cap Size (proj2 Limit) Run)as(_ & _ & Eq);now rewrite(f_equal fst Eq:memory t=memory s).
- intros i I;unfold gas_cell;destruct(N.lt_ge_cases(w2n sp)(w2n cap))as[Room|Full].
+ apply(returning_stack_push_frame s t ev base cap sp rv M Fr Ev B Sp Cap Room (proj2 Limit) ltac:(pose proof(w2n_lt ev);lia) Width Run);[right;rewrite Off by exact I;lia|apply(Free i I);cbn;auto].
+ destruct(N.lt_ge_cases(w2n cap)1024)as[Grow|Max].
* exact(proj1(grown_push_above_and_fields s t ev sp cap fp top rv M Fr Ev Sp Cap High Bottom Floor Ordered ltac:(lia) ltac:(lia) Width Run) _ ltac:(rewrite Off by exact I;lia) (Free i I)).
* destruct(full_stack_exit s t ev sp cap _ M Fr Ev Sp Cap Max Full Run)as([Bad|Bad] & _);discriminate Bad.
- change(tag=strlit "EvmErr")in Flow;subst tag;intros;destruct(caught_stack_push s t ev sp cap exn M Fr Ev Sp Cap Size (proj2 Limit) Run)as(_ & _ & Eq);unfold gas_cell;now rewrite(f_equal fst Eq:memory t=memory s).
Qed.
End Qzf37.

Module Qzf38.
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
Definition linked_frame_state {F}(s:state 64 F)ev rec bs pl rows n bo arr tx log builder msg fence first a b:=
startup_stack s ev rec /\linked_driver_memory s bs pl rows n bo arr tx log builder msg fence first ev a b.
Lemma linked_frame_transfer {F}(s t:state 64 F)ev rec bs pl rows n bo arr tx log builder msg fence first a b:
state_frame t=state_frame s ->linked_frame_state s ev rec bs pl rows n bo arr tx log builder msg fence first a b ->
linked_frame_state t ev rec bs pl rows n bo arr tx log builder msg fence first a b.
Proof.
intros Frame (Stack & G).
assert(E:memory_globals t=memory_globals s)by(change(memory_globals(state_frame t)=memory_globals(state_frame s));now rewrite Frame).
split;[exact(startup_stack_data s t ev rec E Stack)|apply(linked_driver_same_data s t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ E);[exact(f_equal (@memaddrs _ _) Frame)|exact(f_equal (@be _ _) Frame)|exact G]].
Qed.
Lemma linked_frame_same_data {F}(s t:state 64 F)ev rec bs pl rows n bo arr tx log builder msg fence first a b:
memory_globals t=memory_globals s ->memaddrs t=memaddrs s ->be t=be s ->
linked_frame_state s ev rec bs pl rows n bo arr tx log builder msg fence first a b ->linked_frame_state t ev rec bs pl rows n bo arr tx log builder msg fence first a b.
Proof.
intros E D B (Stack & G);split;[exact(startup_stack_data s t ev rec E Stack)|exact(linked_driver_same_data s t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ E D B G)].
Qed.
Lemma linked_phrase_flow {F}stmt(s t:state 64 F)ev rec fuel r bs pl rows n bo arr tx log builder msg fence first a b:
checked_effects(effect_function stack_effect fuel)stmt=true ->mapped s ->frame_record ev ->
linked_frame_state s ev rec bs pl rows n bo arr tx log builder msg fence first a b ->evaluate(stmt,s)=(r,t) ->launch_flow r ->
linked_frame_state t ev rec bs pl rows n bo arr tx log builder msg fence first a b.
Proof.
intros Static M Fr Live Run Flow;set(P:=fun x:state 64 F=>linked_frame_state x ev rec bs pl rows n bo arr tx log builder msg fence first a b).
assert(Transport:forall x y,memory_globals y=memory_globals x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y)by(exact(fun x y=>linked_frame_same_data x y ev rec bs pl rows n bo arr tx log builder msg fence first a b)).
refine(checked_effects_sound stmt s P Transport _ (checked_function_invocation stmt s P Transport stack_effect _ M fuel) M stmt Static s r t (reached_root _ _) Live Run Flow).
intros site f args Check Here x p ls rt o z Visit ((Ex & Cur & Empty & St) & Gx) Enter Body Good;pose proof(path_mapped _ _ _ _ M Visit)as Mx.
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
End Qzf38.

Module Qzf39.
Import Qz324.
Import Qze8c.
Import Qzd80.
Import Qz9f4 Qz2c4 Qz7b0.
Import Qze85 Qzd02.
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
Import Qza27 Qz1d6 Qze75 Qz9aa Qz9cb Qz9d5 Qz9d3 Qzd1a Qz822.
Import Qze76 Qzafb Qzd0e Qz9cc Qz9ca.
Import Qze77 Qze7a Qzdfc Qze7b.
Import Qze7c Qze8d Qzd71 Qzd5b Qzcfb Qzcf9 Qzcf0.
Import Qz34c Qz9f5 Qz9f6 Qzdde.

Import Qze92 Qzde9 Qze8f Qze13 Qzdea Qze94.
Import Qze9e.
Import Qz2c4.
Import Qzedc Qzede Qzedf Qzedd Qz312 Qzdaa Qzb05 Qzda3 Qzee6 Qz1bd.
Import Qz36b Qz361 Qz136 Qzda1 Qz362 Qz4f8 Qz2d0 Qz202 Qzdfe Qz257 Qzd9f.
Import Qzf31 Qzd81 Qzf11 Qzf1f.
Import Qzf33 Qze74.
Lemma exception_linked_memory {F}(s t:state 64 F)ev rec err rv bs pl rows n bo arr tx log builder msg fence first a b:
mapped s ->linked_driver_memory s bs pl rows n bo arr tx log builder msg fence first ev a b ->
empty_word s ->active_child s ev ->frame_record ev ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->
scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->has_word s(strlit "err")err ->
evaluate(exception_fn,s)=(Some(panSem.Return rv),t) ->linked_driver_memory t bs pl rows n bo arr tx log builder msg fence first ev a b.
Proof.
intros M G Empty Ev Fr Cur Low Gap Err Run.
assert(Cells:handler_frame_cells ev)by(apply constructor_cells;rewrite <-(proj2 M);apply(scalar_frame_access s ev _ M Fr);[lia|reflexivity|lia|reflexivity]).
assert(Keep:forall addr,handler_outside ev rec addr ->memory t addr=memory s addr)by(intros addr Away;exact(proj2(proj2(mapped_handler_cell s t ev rec err rv addr (memory s addr) M Empty (conj Ev(conj Cur eq_refl)) Gap Cells Away Err Run)))).
pose proof(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
apply(linked_driver_heap_words s t bs pl rows n bo arr tx log builder msg fence first ev a b G);try assumption.
all: pose proof(proj1 Fr)as Base;pose proof(proj1(proj2 Fr))as End;change(w2n ev+280<=2965299200)in End.
- intros k Member;set(helpers:=fun f=>bool_decide(f=strlit "refill_frame_state_gas") || bool_decide(f=strlit "frame_halt")).
refine(run_keeps_key k helpers _ (exception_fn,s)(proj1 M) _ _ _ Run);destruct Member as[<-|[<-|[<-|[]]]];vm_compute;reflexivity.
- intros addr H;apply Keep;split;[intros i I E;apply(f_equal w2n)in E;assert(i<=192)by(repeat destruct I as[<-|I];try contradiction;lia);rewrite frame_slot_offset in E by(change(dimword 64)with 18446744073709551616;lia);lia|intro E;apply(f_equal w2n)in E;rewrite frame_slot_offset in E by(change(dimword 64)with 18446744073709551616;lia);lia].
- intros off O;unfold gas_cell;apply Keep;split.
+ intros i I E;apply(f_equal w2n)in E;repeat destruct I as[<-|I];try contradiction;rewrite !frame_slot_offset in E by(change(dimword 64)with 18446744073709551616;lia);lia.
+ intro E;apply(f_equal w2n)in E;rewrite !frame_slot_offset in E by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
End Qzf39.

Module Qzf3a.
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
Theorem linked_handler_frame_call {F}(s t:state 64 F)ev rec op bs pl rows n bo arr tx log builder msg fence first a b:
eval s frame_opcode_fetch=Some(ValWord op) ->mapped s ->frame_record ev ->
scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->linked_frame_state s ev rec bs pl rows n bo arr tx log builder msg fence first a b ->
(forall z r,evaluate(dispatcher,dispatch_entry s op)=(r,z) ->finish_or_error r ->linked_frame_state z ev rec bs pl rows n bo arr tx log builder msg fence first a b) ->
evaluate(frame_dispatch_call,s)=(None,t) ->linked_frame_state t ev rec bs pl rows n bo arr tx log builder msg fence first a b.
Proof.
intros Fetch M Fr Low Gap G Transfer Call;set(en:=dispatch_entry s op)in *.
destruct(source_work_total statement_steps frame_dispatch_call s)as(k & W).
destruct(frame_call_execution s t op k (proj1 M) Fetch Call W)as(z & j & J & [(rv & Run & -> & _)|(exn & h & Run & Handler & H & _)]).
- exact(linked_frame_transfer z (set_locals (locals s) z) ev rec bs pl rows n bo arr tx log builder msg fence first a b eq_refl (Transfer z _ Run Logic.I)).
- pose proof(Transfer z _ Run eq_refl)as Pre.
pose proof(mapped_preserved _ en _ _ Run M)as Mz.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in * end.
destruct(caught_handler_body caught t exn (proj1 Mz) eq_refl Handler)as(err & ls & u & v & _ & Arg & Body & End).
set(entry:=set_locals ls(dec_clock caught))in *.
destruct(linked_frame_transfer z entry ev rec bs pl rows n bo arr tx log builder msg fence first a b eq_refl Pre)as((Ez & Cz & Bz & Sz) & Gz).
destruct(exception_stack_placement entry u ev rec err v Mz Bz Ez Fr Cz Gap Sz Arg Body)as(Et & Ct & Bt & St).
apply(linked_frame_transfer u t ev rec bs pl rows n bo arr tx log builder msg fence first a b End);split;[exact(conj Et(conj Ct(conj Bt St)))|].
exact(exception_linked_memory entry u ev rec err v bs pl rows n bo arr tx log builder msg fence first a b Mz Gz Bz Ez Fr Cz Low Gap Arg Body).
Qed.
Theorem stack_frame_linked_rows {F}(s t:state 64 F)ev rec op fuel bs pl rows n bo arr tx log builder msg fence first a b:
opcode_effect_check stack_effect fuel op=true ->eval s frame_opcode_fetch=Some(ValWord op) ->mapped s ->frame_record ev ->
scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->linked_frame_state s ev rec bs pl rows n bo arr tx log builder msg fence first a b ->
evaluate(frame_dispatch_call,s)=(None,t) ->linked_frame_state t ev rec bs pl rows n bo arr tx log builder msg fence first a b.
Proof.
intros Check Fetch M Fr Low Gap L Call;apply(linked_handler_frame_call s t ev rec op bs pl rows n bo arr tx log builder msg fence first a b Fetch M Fr Low Gap L);[|exact Call].
intros z r Run Flow;unfold opcode_effect_check in Check;destruct(dispatch_route op dispatcher)as[[cost [leaf|]]|]eqn:Path;try discriminate Check.
destruct(dispatch_route_sound _ _ _ Path (dispatch_entry s op) eq_refl)as(_ & Eq & _);rewrite Eq in Run.
eapply(linked_phrase_flow leaf (dispatch_entry s op) z ev rec fuel r bs pl rows n bo arr tx log builder msg fence first a b Check M Fr (linked_frame_transfer s (dispatch_entry s op) ev rec bs pl rows n bo arr tx log builder msg fence first a b eq_refl L) Run).
destruct r as[[| | | |v|tag ex|evt]|];exact Flow || contradiction.
Qed.
End Qzf3a.

Module Qzf3b.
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
Lemma linked_stack_store {F}(s t:state 64 F)ev rec a e dst r bs pl rows n bo arr tx log builder msg fence first account storage:
frame_record ev ->scratchStart<=w2n dst ->w2n dst+32<=w2n ev ->eval s a=Some(ValWord dst) ->
(forall v,eval s e=Some v ->N.of_nat(List.length(flatten v))<=4) ->
linked_frame_state s ev rec bs pl rows n bo arr tx log builder msg fence first account storage ->evaluate(panLang.Store a e,s)=(r,t) ->
linked_frame_state t ev rec bs pl rows n bo arr tx log builder msg fence first account storage.
Proof.
intros Fr Low High A Width ((V & C & B & Stack) & G) E.
destruct(bounded_store_effect a e s t r dst 32 A ltac:(pose proof(w2n_lt ev);lia) ltac:(intros v Read;pose proof(Width v Read);lia) E)as(Gl & Keep).
split.
{ split;[unfold active_child;now rewrite Gl|split;[now rewrite Gl|split;[unfold empty_word in *;now rewrite Gl|]]].
destruct Stack as(base & h & cap & fp & top & Fields);exists base,h,cap,fp,top;unfold gas_cell in *;rewrite Gl,!Keep;try exact Fields.
all:right;rewrite frame_slot_offset by(destruct Fr as(_ & Bound & _);change(w2n ev+280<=2965299200)in Bound;change(dimword 64)with 18446744073709551616;lia);lia. }
pose proof(evaluate_invariants _ _ _ _ E)as(Dom & _ & Byte & _).
apply(linked_driver_heap_words s t bs pl rows n bo arr tx log builder msg fence first ev account storage G);try assumption.
- intros;now rewrite Gl.
- intros;apply Keep;left;lia.
- intros off O;unfold gas_cell;apply Keep;right;rewrite frame_slot_offset by(destruct Fr as(_ & Bound & _);change(w2n ev+280<=2965299200)in Bound;change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
End Qzf3b.

Module Qzf3c.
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
Import Qzf19 Qz9db Qz99 Qz197 Qz190 Qz36b.
Import Qzf3b Qzf38.
Lemma stack_swap_linked_return {F}(s t:state 64 F)ev rec i j sp rv bs pl rows n bo arr tx log builder msg fence first account storage:
mapped s ->frame_record ev ->has_word s(strlit "i")i ->has_word s(strlit "j")j ->
gas_cell s ev 16=panSem.Word sp ->w2n i<w2n sp ->w2n j<w2n sp ->
linked_frame_state s ev rec bs pl rows n bo arr tx log builder msg fence first account storage ->
evaluate(function_body guestFn_stack_swap_positions,s)=(Some(panSem.Return rv),t) ->
linked_frame_state t ev rec bs pl rows n bo arr tx log builder msg fence first account storage.
Proof.
intros M Fr I J Height Li Lj Live Run;pose proof Live as((Ev & _ & _ & St) & _);pose proof St as(base & h & cap & fp & top & Ptr & Ht & Cap & Size & Limit & Floor & Gap & Rest).
rewrite Height in Ht;injection Ht as <-.
assert(Rd:forall k v,List.In k [8;16] ->gas_cell s ev k=panSem.Word v ->eval s(gas_load(strlit "ev")k)=Some(ValWord v)).
{ intros k v K Cell;apply(frame_slot_read s ev k v Ev);[apply(scalar_frame_access s ev k M Fr);destruct K as[<-|[<-|[]]];vm_compute;congruence|exact Cell]. }
destruct(returned_decl _ _ _ _ _ _ _ Run)as(v1 & u1 & A1 & B1 & ->).
change(eval s(gas_load(strlit "ev")16)=Some v1)in A1;rewrite(Rd 16 sp ltac:(cbn;auto) Height)in A1;injection A1 as <-.
set(s1:=set_var(strlit "sp")(ValWord sp)s)in B1.
destruct(returned_decl _ _ _ _ _ _ _ B1)as(v2 & u2 & A2 & B2 & ->).
change(eval s1(gas_load(strlit "ev")8)=Some v2)in A2.
assert(D:eval s1(gas_load(strlit "ev")8)=Some(ValWord base))by exact(Rd 8 base ltac:(cbn;auto) Ptr).
rewrite D in A2;injection A2 as <-;set(s2:=set_var(strlit "stk")(ValWord base)s1)in B2.
destruct(returned_decl _ _ _ _ _ _ _ B2)as(v3 & u3 & A3 & B3 & ->).
change(eval s2(swap_address(strlit "i"))=Some v3)in A3.
assert(Sa:has_word s2(strlit "stk")base)by(apply bind_same).
assert(Sh:has_word s2(strlit "sp")sp)by(apply bind_other;[discriminate|apply bind_same]).
assert(Si:has_word s2(strlit "i")i)by(unfold s2,s1;repeat apply bind_other;try discriminate;exact I).
rewrite(swap_address_value s2 _ _ _ _ Sa Sh Si Li)in A3;injection A3 as <-.
set(pa:=swap_pointer base sp i);set(pb:=swap_pointer base sp j);set(s3:=set_var(strlit "pa")(ValWord pa)s2)in B3.
destruct(returned_decl _ _ _ _ _ _ _ B3)as(v4 & u4 & A4 & B4 & ->).
change(eval s3(swap_address(strlit "j"))=Some v4)in A4.
assert(Sj:has_word s3(strlit "j")j)by(unfold s3,s2,s1;repeat apply bind_other;try discriminate;exact J).
assert(Sa3:has_word s3(strlit "stk")base)by(apply bind_other;[discriminate|exact Sa]).
assert(Sh3:has_word s3(strlit "sp")sp)by(apply bind_other;[discriminate|exact Sh]).
rewrite(swap_address_value s3 _ _ _ _ Sa3 Sh3 Sj Lj)in A4;injection A4 as <-.
set(s4:=set_var(strlit "pb")(ValWord pb)s3)in B4.
destruct(returned_decl _ _ _ _ _ _ _ B4)as(va & u5 & ReadA & B5 & ->).
pose proof(quad_setup_width _ _ _ ReadA)as WidthA.
set(s5:=set_var(strlit "a")va s4)in B5.
destruct(returned_decl _ _ _ _ _ _ _ B5)as(vb & u6 & ReadB & B6 & ->).
pose proof(quad_setup_width _ _ _ ReadB)as WidthB.
set(s6:=set_var(strlit "b")vb s5)in B6.
destruct(return_after_store _ _ _ _ _ _ B6)as(u & WriteA & After);destruct(return_after_store _ _ _ _ _ _ After)as(z & WriteB & End).
assert(A:eval s6(Var Local(strlit "pa"))=Some(ValWord pa))by(unfold s6,s5,s4,s3;cbn[eval set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
assert(VB:eval s6(Var Local(strlit "b"))=Some vb)by(unfold s6;cbn[eval set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(swap_pointer_bounds base sp i cap ev Gap Size Li)as(LoA & HiA);destruct(swap_pointer_bounds base sp j cap ev Gap Size Lj)as(LoB & HiB).
pose proof(linked_stack_store s6 u ev rec _ _ pa None bs pl rows n bo arr tx log builder msg fence first account storage Fr ltac:(unfold pa;lia) HiA A ltac:(intros v H;rewrite VB in H;injection H as <-;exact WidthB) (linked_frame_transfer s s6 ev rec bs pl rows n bo arr tx log builder msg fence first account storage eq_refl Live) WriteA)as Lu.
destruct(store_keeps_bindings _ _ _ _ WriteA)as(Loc & _).
assert(B:eval u(Var Local(strlit "pb"))=Some(ValWord pb))by(cbn[eval];rewrite Loc;unfold s6,s5,s4;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
assert(VA:eval u(Var Local(strlit "a"))=Some va)by(cbn[eval];rewrite Loc;unfold s6,s5;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
pose proof(linked_stack_store u z ev rec _ _ pb None bs pl rows n bo arr tx log builder msg fence first account storage Fr ltac:(unfold pb;lia) HiB B ltac:(intros v H;rewrite VA in H;injection H as <-;exact WidthA) Lu WriteB)as Lz.
rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;destruct(_<=?_)in End;[injection End as _ <-;eapply(linked_frame_transfer z);[reflexivity|exact Lz]|discriminate End].
Qed.
End Qzf3c.

Module Qzf3d.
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
Import Qzf19 Qz9db Qz99 Qz197.
Import Qz4a1 Qz49e Qzeec Qzf1a Qz11 Qz190 Qz36b.
Import asm.
Import lemmas.
Definition swap_args:list(exp 64):=[panLang.Const(n2w 0);Var Local(strlit "item")].
Definition swap_call:prog 64:=panLang.Call(Some(None,None))(strlit "stack_swap_positions")swap_args.
Definition swap_guard:exp 64:=Cmp NotLower (Var Local(strlit "item")) (gas_load(strlit "ev")16).
Definition swap_end:prog 64:=Seq(panLang.Call(Some(None,None))(strlit "pc_add")[panLang.Const(n2w 1)])(panLang.Return(panLang.Const(n2w 0))).
Example swap_shape:function_body guestFn_op_swap=Seq(push_charge(n2w 1))(Seq(If swap_guard (Raise(strlit "EvmErr")(panLang.Const(n2w 2))) panLang.Skip)(Seq swap_call swap_end)).
Proof. reflexivity. Qed.
Import Qzf38 Qzf3c.
Lemma swap_call_linked_bounds {F}(s t:state 64 F)ev rec item sp r bs pl rows n bo arr tx log builder msg fence first account storage:
mapped s ->frame_record ev ->has_word s(strlit "item")item ->gas_cell s ev 16=panSem.Word sp ->w2n item<w2n sp ->
linked_frame_state s ev rec bs pl rows n bo arr tx log builder msg fence first account storage ->evaluate(swap_call,s)=(r,t) ->launch_flow r ->
linked_frame_state t ev rec bs pl rows n bo arr tx log builder msg fence first account storage.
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
apply(linked_frame_transfer u (set_locals (locals s) u) ev rec bs pl rows n bo arr tx log builder msg fence first account storage eq_refl);exact(stack_swap_linked_return en u ev rec (n2w 0) item sp _ bs pl rows n bo arr tx log builder msg fence first account storage M Fr eq_refl eq_refl Height ltac:(change(0<w2n sp);lia) Fits (linked_frame_transfer s en ev rec bs pl rows n bo arr tx log builder msg fence first account storage eq_refl Live) Body).
- injection E as <- <-;change(tag=strlit "EvmErr")in Flow;subst tag.
exfalso;exact(evm_error_free_sound (fun _=>false)(fun _ Bad=>False_rect _ ltac:(discriminate Bad)) (function_body guestFn_stack_swap_positions) eq_refl en u _ (proj1 M) Body).
Qed.
Theorem op_swap_linked {F}(s t:state 64 F)ev rec item r bs pl rows n bo arr tx log builder msg fence first account storage:
mapped s ->frame_record ev ->has_word s(strlit "item")item ->
linked_frame_state s ev rec bs pl rows n bo arr tx log builder msg fence first account storage ->evaluate(function_body guestFn_op_swap,s)=(r,t) ->finish_or_error r ->
linked_frame_state t ev rec bs pl rows n bo arr tx log builder msg fence first account storage.
Proof.
intros M Fr Item Live Run Flow;rewrite swap_shape,evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(push_charge(n2w 1),s))as[[err|]x]eqn:Charge in Run.
- injection Run as <- <-;exact(linked_phrase_flow _ s x ev rec 1 _ bs pl rows n bo arr tx log builder msg fence first account storage (push_charge_checked _) M Fr Live Charge Flow).
- pose proof(linked_phrase_flow _ s x ev rec 1 _ bs pl rows n bo arr tx log builder msg fence first account storage (push_charge_checked _) M Fr Live Charge Logic.I)as Lx.
pose proof(mapped_preserved _ _ _ _ Charge M)as Mx.
pose proof Lx as((V & _ & _ & (_base & sp & _cap & _fp & _top & _ & Height & _)) & _).
assert(It:has_word x(strlit "item")item)by(unfold has_word;rewrite(discard_call_locals _ _ _ _ Charge);exact Item).
assert(H:eval x(gas_load(strlit "ev")16)=Some(ValWord sp))by(apply(frame_slot_read x ev _ _ V);[apply(scalar_frame_access x ev _ Mx Fr);[lia|reflexivity]|exact Height]).
assert(Guard:eval x swap_guard=Some(@ValWord 64 (if w2n sp<=?w2n item then n2w 1 else n2w 0))).
{ unfold swap_guard;change(match FLOOKUP(locals x)(strlit "item") with Some(Val(panSem.Word a))=>match eval x(gas_load(strlit "ev")16)with Some(Val(panSem.Word b))=>Some(@ValWord 64 (if word_cmp NotLower a b then n2w 1 else n2w 0))|_=>None end|_=>None end=Some(@ValWord 64 (if w2n sp<=?w2n item then n2w 1 else n2w 0))).
rewrite It,H;cbn[ValWord word_cmp];rewrite word_lo_w2n;destruct(w2n item<?w2n sp)eqn:L, (w2n sp<=?w2n item)eqn:R;try reflexivity;apply N.ltb_lt in L || apply N.ltb_ge in L;apply N.leb_le in R || apply N.leb_gt in R;lia. }
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in Run;cbn[evaluate_body]in Run;rewrite Guard in Run.
destruct(w2n sp<=?w2n item)eqn:Test;cbn[ValWord]in Run.
+ change(negb(bool_decide(n2w 1=n2w 0:>word 64)))with true in Run;cbn iota in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body eval]in Run;destruct(FLOOKUP(eshapes x)(strlit "EvmErr"))in Run;[destruct(_ && _)%bool in Run|];injection Run as <- <-;first[exact Lx|exact(linked_frame_transfer x (empty_locals x) ev rec bs pl rows n bo arr tx log builder msg fence first account storage eq_refl Lx)].
+ change(negb(bool_decide(n2w 0=n2w 0:>word 64)))with false in Run;cbn iota in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
apply N.leb_gt in Test;destruct(evaluate(swap_call,x))as[[err|]u]eqn:Swap in Run.
* injection Run as <- <-;exact(swap_call_linked_bounds x u ev rec item sp _ bs pl rows n bo arr tx log builder msg fence first account storage Mx Fr It Height Test Lx Swap Flow).
* pose proof(swap_call_linked_bounds x u ev rec item sp _ bs pl rows n bo arr tx log builder msg fence first account storage Mx Fr It Height Test Lx Swap Logic.I)as Lu.
exact(linked_phrase_flow swap_end u t ev rec 1 r bs pl rows n bo arr tx log builder msg fence first account storage eq_refl (mapped_preserved _ _ _ _ Swap Mx) Fr Lu Run ltac:(destruct r as[[| | | |v|tag ex|evt]|];exact Flow || contradiction)).
Qed.
End Qzf3d.

Module Qzf3e.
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


Import Qzf38 Qzf33 Qzdff Qzf30 Qzd81 Qzf11 Qzf1f.
Theorem immediate_suffix_linked {F}(s t:state 64 F)ev rec nbytes r bs pl rows n bo arr tx log builder msg fence first a b:
mapped s ->frame_record ev ->has_word s(strlit "nbytes")nbytes ->w2n nbytes<=32 ->
linked_frame_state s ev rec bs pl rows n bo arr tx log builder msg fence first a b ->evaluate(immediate_suffix,s)=(r,t) ->finish_or_error r ->
linked_frame_state t ev rec bs pl rows n bo arr tx log builder msg fence first a b.
Proof.
intros M Fr Arg Size Live Run Good;pose proof Live as((V & C & B & Stack) & G & (floor & Rows) & Links).
pose proof G as(hp & old & fresh & warm & Hp & Al & Hi & _).
assert(Buf:exists (x last:state 64 F),be x=be s /\mapped x /\memory x=memory s /\globals x=globals s |+ (strlit "heap_ptr",ValWord(heap_next hp(n2w 32))) /\
has_word x(strlit "mark")hp /\has_word x(strlit "tmp")hp /\has_word x(strlit "nbytes")nbytes /\
w2n hp+32<=w2n heap_limit /\evaluate(immediate_buffer,x)=(r,last) /\memory_globals t=memory_globals last).
{ destruct r as[[| | | |v|tag ex|evt]|];try contradiction;[exact(immediate_buffer_allocated_order s t hp nbytes v M Hp Hi Arg Run)|change(tag=strlit "EvmErr")in Good;subst tag;exact(immediate_alloc_exception_order s t hp nbytes ex M Hp Hi Arg Run)]. }
destruct Buf as(x & last & Bx & Mx & Mem & Gx & Mk & Tmp & Nbytes & Fit & Buf & End).
assert(Tail:exists u z,be u=be x /\mapped u /\globals u=globals x |+ (strlit "heap_ptr",ValWord hp) /\unchanged_around_bytes x u(w2n hp)(w2n nbytes) /\evaluate(immediate_push_end,u)=(r,z) /\memory_globals last=memory_globals z).
{ destruct r as[[| | | |v|tag ex|evt]|];try contradiction;[exact(immediate_buffer_return_order x last hp nbytes hp v Mx Tmp Nbytes Mk Size ltac:(pose proof(w2n_lt heap_limit);lia) Buf)|change(tag=strlit "EvmErr")in Good;subst tag;exact(immediate_buffer_exception_order x last hp nbytes hp ex Mx Tmp Nbytes Mk Size ltac:(pose proof(w2n_lt heap_limit);lia) Buf)]. }
destruct Tail as(u & z & Bu & Mu & Gu & Outside & Tail & Last).
assert(Gl:globals u=globals s)by(rewrite Gu,Gx,FUPDATE_EQ;apply fmap_eq_flookup;intro key;rewrite FLOOKUP_UPDATE;destruct(decide _)as[E|];[subst key;symmetry;exact Hp|reflexivity]).
assert(Upper:forall i,i<=232 ->gas_cell u ev i=gas_cell s ev i).
{ intros i I;unfold gas_cell;rewrite Outside;[rewrite Mem;reflexivity|right].
destruct Fr as(Low & Top & _);change(w2n ev+280<=2965299200)in Top;rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);change(w2n heap_limit)with scratchStart in Fit;lia. }
assert(Lu:linked_frame_state u ev rec bs pl rows n bo arr tx log builder msg fence first a b).
{ split.
{ split;[unfold active_child;now rewrite Gl|split;[now rewrite Gl|split;[unfold empty_word in *;now rewrite Gl|]]].
destruct Stack as(base & h & cap & fp & top & Facts);exists base,h,cap,fp,top;rewrite !Upper by lia;rewrite Gl;exact Facts. }
split.
- apply(runtime_heap_frame s u bs pl rows n bo arr tx log builder msg fence first hp hp G);constructor;try assumption;try now rewrite Gl.
+ unfold heap_ptr_at;now rewrite Gl.
+ lia.
+ now rewrite(proj2 Mu),(proj2 M).
+ congruence.
+ intros addr A;rewrite Outside by(left;exact A);now rewrite Mem.
- destruct(dispatch_output_child_rows s u bs pl rows n bo arr tx log builder msg fence first ev floor a b hp G Hp Rows Links ltac:(now rewrite(proj2 Mu),(proj2 M)) ltac:(congruence) ltac:(intros addr Bound _;rewrite Outside by(left;exact Bound);now rewrite Mem) ltac:(intros;apply Upper;lia))as(Ru & L);split;[exists hp;exact Ru|exact L]. }
pose proof(linked_phrase_flow immediate_push_end u z ev rec 2 r bs pl rows n bo arr tx log builder msg fence first a b immediate_tail_checked Mu Fr Lu Tail ltac:(destruct r as[[| | | |v|tag ex|evt]|];exact Good || contradiction))as Lz.
apply(linked_frame_same_data z t ev rec bs pl rows n bo arr tx log builder msg fence first a b (eq_trans End Last));[rewrite(proj2(mapped_preserved _ _ _ _ Run M)),(proj2(mapped_preserved _ _ _ _ Tail Mu));reflexivity|rewrite(evaluated_byte_order _ _ _ _ Run),(evaluated_byte_order _ _ _ _ Tail);congruence|exact Lz].
Qed.
End Qzf3e.

Module Qzf3f.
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
Import Qz11 Qz166 Qz6eb Qz6ec Qz6f5.
Definition push_charge n:=panLang.Call (Some(None,None)) (strlit "charge_gas") [Const (immediate_price n)].
Import Qzf38 Qzf3e Qzf1a.
Lemma immediate_body_linked {F}(s t:state 64 F)ev rec nbytes r bs pl rows n bo arr tx log builder msg fence first account storage:
mapped s ->frame_record ev ->has_word s(strlit "nbytes")nbytes ->w2n nbytes<=32 ->
linked_frame_state s ev rec bs pl rows n bo arr tx log builder msg fence first account storage ->evaluate(function_body guestFn_op_push,s)=(r,t) ->finish_or_error r ->
linked_frame_state t ev rec bs pl rows n bo arr tx log builder msg fence first account storage.
Proof.
intros M Fr Arg Size Live Run Good;rewrite(immediate_charge_selected s nbytes Arg)in Run.
change(evaluate(Seq(push_charge nbytes)immediate_suffix,s)=(r,t))in Run.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(push_charge nbytes,s))as[[ex|]u]eqn:E in Run.
- injection Run as <- <-;exact(linked_phrase_flow (push_charge nbytes) s u ev rec 1 _ bs pl rows n bo arr tx log builder msg fence first account storage (push_charge_checked nbytes) M Fr Live E Good).
- pose proof(linked_phrase_flow (push_charge nbytes) s u ev rec 1 _ bs pl rows n bo arr tx log builder msg fence first account storage (push_charge_checked nbytes) M Fr Live E Logic.I)as Lu.
assert(A:has_word u(strlit "nbytes")nbytes)by(unfold has_word;rewrite(discard_call_locals s u _ _ E);exact Arg).
exact(immediate_suffix_linked u t ev rec nbytes r bs pl rows n bo arr tx log builder msg fence first account storage (mapped_preserved _ _ _ _ E M) Fr A Size Lu Run Good).
Qed.
Theorem immediate_dispatch_linked {F} b (s t:state 64 F)ev rec r bs pl rows n bo arr tx log builder msg fence first account storage:
95<=b<=127 ->has_word s(strlit "op")(n2w b) ->mapped s ->frame_record ev ->
linked_frame_state s ev rec bs pl rows n bo arr tx log builder msg fence first account storage ->evaluate(dispatcher,s)=(r,t) ->finish_or_error r ->
linked_frame_state t ev rec bs pl rows n bo arr tx log builder msg fence first account storage.
Proof.
intros Range O M Fr Live Run Good;pose proof(push_byte_route b Range)as L.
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
pose proof(immediate_body_linked en u ev rec _ result bs pl rows n bo arr tx log builder msg fence first account storage M Fr A Size (linked_frame_transfer s en ev rec bs pl rows n bo arr tx log builder msg fence first account storage eq_refl Live) Body G)as Lu.
apply(linked_frame_same_data u t ev rec bs pl rows n bo arr tx log builder msg fence first account storage End);[rewrite(proj2(mapped_preserved _ _ _ _ Run M)),(proj2(mapped_preserved _ _ _ _ Body M));reflexivity|exact(eq_trans(evaluated_byte_order _ _ _ _ Run)(eq_sym(evaluated_byte_order _ _ _ _ Body)))|exact Lu].
Qed.
End Qzf3f.

Module Qzf40.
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
Import Qz11 Qz166 Qz6eb Qz6ec Qz6f5.
Import Qzf1b Qzf1c Qzf1d.


Definition swap_byte_check b:= ((144<=?b) && (b<=?159)) || placed_byte_check b.
End Qzf40.

Module Qzf41.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qzf Qz1d0 Qz1dd Qz8e Qz248 Qz459 Qz509.
Import Qz3eb Qzb Qz1d6.
Open Scope N_scope.
Import Qz798.
Definition scalar_projection (G:lexical_env)(e:exp 64):bool:=match e with
|RField 0 (Var Local k)=>match FLOOKUP G k with Some(Comb(One::_))=>true|_=>false end
|_=>typed_scalar G e end.
Lemma scalar_projection_sound {F} G e(s:state 64 F)v:lexical_state G s ->scalar_projection G e=true ->eval s e=Some v ->exists w,v=ValWord w.
Proof.
intros Env;unfold scalar_projection;destruct e;try solve[intros; eapply typed_scalar_sound;eassumption].
destruct n;[|intros; eapply typed_scalar_sound;eassumption].
destruct e;try solve[intros; eapply typed_scalar_sound;eassumption].
destruct v0;[|intros; eapply typed_scalar_sound;eassumption].
destruct(FLOOKUP G m)as[sh|]eqn:K;try discriminate;destruct sh as[|xs|];try discriminate;destruct xs as[|a xs];try discriminate;destruct a;try discriminate.
intros _ E;specialize(Env _ _ K);unfold slot_shape in Env;destruct(FLOOKUP(locals s)m)as[val|]eqn:Read;[|discriminate];injection Env as S.
destruct val as[w|vs|nm fs];try discriminate;destruct vs as[|w vs];try discriminate.
cbn[shape_of list.MAP]in S;injection S as Sw _.
cbn[eval]in E;rewrite Read in E;replace (0<?list.LENGTH(w::vs))with true in E by(symmetry;apply N.ltb_lt;unfold list.LENGTH;cbn;lia);change(Some w=Some v)in E;injection E as ->;exact(shaped_one _ Sw).
Qed.
Section CheckedStores.
Variable mark:prog 64->bool.
Variable allow:funname->bool.
Hypothesis closed:forallb(excluded_entry mark allow)(functions guestAst)=true.
Fixpoint projection_store_scope (known:lexical_env)(p:prog 64):bool:=match p with
|Seq a b=>shape_checked a && projection_store_scope known a && projection_store_scope known b
|If _ a b=>projection_store_scope known a && projection_store_scope known b
|Dec k sh _ b=>projection_store_scope(known |+ (k,sh))b
|DecCall k sh f _ b=>allow f && projection_store_scope(known |+ (k,sh))b
|Store a e=>negb(mark p) || scalar_projection known e
|_=>excludes_site mark allow p end.
Local Opaque evaluate guest_table.
Theorem scoped_projection_stores {F} p:forall known,projection_store_scope known p=true ->forall(s t:state 64 F) a e,
code s=guest_table ->lexical_state known s ->reached p s (Store a e)t ->mark(Store a e)=true ->
forall v,eval t e=Some v ->exists w,v=ValWord w.
Proof.
induction p;intros known Q st t addr rhs C Keys At W;
try solve[exfalso;pose proof(excluded_reach mark allow closed _ _ _ _ C Q At);congruence];
destruct(reach_first _ _ _ _ At) as[(Eq & ->)|(a & u & Step & More)];try discriminate Eq;
cbn [projection_store_scope] in Q;repeat rewrite andb_true_iff in Q.
- inversion Step;subst;eapply IHp;[exact Q|eapply child_code;eassumption|apply (lexical_extend _ st st);[exact Keys|reflexivity || (symmetry;assumption)]|exact More|exact W].
- injection Eq as -> ->;rewrite W in Q;intros v E;exact(scalar_projection_sound _ _ _ _ Keys Q E).
- inversion Step.
- destruct Q as((Shape & L) & R);inversion Step;subst.
+ eapply IHp1;eassumption.
+ eapply IHp2;[exact R|eapply child_code;eassumption|eapply lexical_after;[exact Keys|exact Shape|eassumption|exact Logic.I]|exact More|exact W].
- destruct Q as(L & R);inversion Step;subst;match type of More with reached(if ?g then _ else _)_ _ _=>destruct g end;
[eapply IHp1|eapply IHp2];eassumption.
- destruct Q as(Allowed & Ok);inversion Step;subst.
+ match goal with H:Qz1d0.entry_call _ _ _ _ _ _ |- _=>pose proof(excluded_body mark allow closed _ _ _ _ _ _ C H Allowed) as Safe end.
exfalso;pose proof(excluded_reach mark allow closed _ _ _ _ (child_code _ _ _ _ C Step) Safe More);congruence.
+ eapply IHp;[exact Ok|eapply child_code;eassumption|eapply lexical_extend;[exact Keys|reflexivity || assumption]|exact More|exact W].
Qed.
End CheckedStores.
End Qzf41.

Module Qzf42.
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
Lemma linked_pc_store {F}(s t:state 64 F)ev rec a e r bs pl rows n bo arr tx log builder msg fence first account storage:
frame_record ev ->eval s a=Some(ValWord(ev+n2w 0)%w) ->(forall v,eval s e=Some v ->exists w,v=ValWord w) ->
linked_frame_state s ev rec bs pl rows n bo arr tx log builder msg fence first account storage ->evaluate(panLang.Store a e,s)=(r,t) ->
linked_frame_state t ev rec bs pl rows n bo arr tx log builder msg fence first account storage.
Proof.
intros Fr A Width ((V & C & B & Stack) & G) E;pose proof(proj1 Fr)as Low;pose proof(proj1(proj2 Fr))as Top;change(w2n ev+280<=2965299200)in Top.
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros;rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);reflexivity).
destruct(bounded_store_effect a e s t r (ev+n2w 0)%w 8 A ltac:(rewrite Off by lia;change(dimword 64)with 18446744073709551616;lia) ltac:(intros v Read;destruct(Width v Read)as(w & ->);cbn;lia) E)as(Gl & Keep).
split.
{ split;[unfold active_child;now rewrite Gl|split;[now rewrite Gl|split;[unfold empty_word in *;now rewrite Gl|]]].
destruct Stack as(base & h & cap & fp & top & Fields);exists base,h,cap,fp,top;unfold gas_cell in *;rewrite Gl,!Keep;try exact Fields.
all:right;rewrite !Off by lia;lia. }
pose proof(evaluate_invariants _ _ _ _ E)as(Dom & _ & Byte & _).
apply(linked_driver_heap_words s t bs pl rows n bo arr tx log builder msg fence first ev account storage G);try assumption.
- intros;now rewrite Gl.
- intros;apply Keep;left;rewrite Off by lia;lia.
- intros off O;unfold gas_cell;apply Keep;right;rewrite !Off by lia;lia.
Qed.
End Qzf42.

Module Qzf43.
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
Local Opaque arithmetic_reader arithmetic_read_only invariant_check guest_table guestAst evaluate.
Section effect_proof.
Context {F:Type}(root:prog 64)(start:state 64 F)(P:state 64 F->Prop).
Variable transfer:forall x y,memory_globals y=memory_globals x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y.
Variable leaf:prog 64->bool.
Hypothesis leaves:forall q,leaf q=true ->preserves_phrase root start P q.
Variable allow:funname->bool.
Hypothesis calls:forall site f args,allow f=true ->calls_here site f args ->preserves_invocation root start P site f args.
Hypothesis mapped_start:mapped start.
Lemma framed_invariant_check p:invariant_check leaf allow p=true ->preserves_phrase root start P p.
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
- intros q Pass x r t At L E Flow;destruct(Run q x r t At E)as(D & B).
assert(Px:P x)by(apply Get;[rewrite(proj2(path_mapped _ _ _ _ mapped_start At)),(proj2 mapped_start);reflexivity|exact(reached_byte_order _ _ _ _ At)|exact L]).
exists t;exact(conj(leaves q Pass x r t At Px E Flow)(conj D(conj B eq_refl))).
- intros site f args Allowed Here x b ls rt r t At L Enter E Flow.
pose proof(path_mapped _ _ _ _ mapped_start At)as Mx.
assert(Px:P x)by(apply Get;[rewrite(proj2 Mx),(proj2 mapped_start);reflexivity|exact(reached_byte_order _ _ _ _ At)|exact L]).
pose proof(calls site f args Allowed Here x b ls rt r t At Px Enter E Flow)as Pt.
exists t;split;[exact Pt|]. pose proof(mapped_preserved _ _ _ _ E (Mx:mapped(set_locals ls(dec_clock x))))as Mt.
split;[rewrite(proj2 Mt),(proj2 mapped_start);reflexivity|split;[rewrite(proj1(proj2(proj2(evaluate_invariants _ _ _ _ E))));exact(reached_byte_order _ _ _ _ At)|reflexivity]]. }
intros x r t At Px E Flow;destruct(Run p x r t At E)as(D & B);apply(Get t D B).
apply(H x r t At);[exists x;split;[exact Px|split;[rewrite(proj2(path_mapped _ _ _ _ mapped_start At)),(proj2 mapped_start);reflexivity|split;[exact(reached_byte_order _ _ _ _ At)|reflexivity]]]|exact E|exact Flow].
Qed.
End effect_proof.
End Qzf43.

Module Qzf44.
Import Qzd77.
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
Import Qz785 Qz505 Qza12 Qzf38 Qzf43.
Section Regions.
Context {F:Type}(root:prog 64)(start:state 64 F)(ev rec bs pl rows n bo arr tx log:word 64)(builder:builder_region)(msg fence first:word 64)(a b:table_instance).
Let P:=fun x:state 64 F=>linked_frame_state x ev rec bs pl rows n bo arr tx log builder msg fence first a b.
Lemma linked_stack_writer:
mapped start ->frame_record ev ->
forall site f args,stack_effect f=true ->calls_here site f args ->preserves_invocation root start P site f args.
Proof.
intros M Fr.
intros site f args Check Here x p ls rt o z Visit ((Ex & Cur & Empty & St) & Gx) Enter Body Good;pose proof(path_mapped _ _ _ _ M Visit)as Mx.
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
Lemma checked_linked_regions (leaf:prog 64->bool) fuel:
mapped start ->frame_record ev ->
(forall p,leaf p=true ->preserves_phrase root start P p) ->
forall p,invariant_check (fun q=>leaf q ||checked_effects(effect_function stack_effect fuel)q)
(writes_or_reads(effect_function stack_effect fuel)) p=true ->preserves_phrase root start P p.
Proof.
intros M Fr Special p Check.
assert(T:forall x y,memory_globals y=memory_globals x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y)by(exact(fun x y=>linked_frame_same_data x y ev rec bs pl rows n bo arr tx log builder msg fence first a b)).
refine(framed_invariant_check root start P T _ _ _ _ M p Check).
- intros q H;apply orb_true_iff in H as[Chosen|Old];[exact(Special q Chosen)|].
intros x r t At L Run Flow;exact(linked_phrase_flow q x t ev rec fuel r bs pl rows n bo arr tx log builder msg fence first a b Old (path_mapped _ _ _ _ M At) Fr L Run Flow).
- intros site f args H Here;apply orb_true_iff in H as[Read|Write].
+ intros x body ls rt r z At L Enter E Flow;pose proof(path_mapped _ _ _ _ M At)as Mx.
destruct Enter as(vs & A & Look & _);rewrite(proj1 Mx)in Look;pose proof(arithmetic_reader_sound 5 f Read vs body ls rt Look (set_locals ls(dec_clock x)) z r (proj1 Mx) E)as Eq.
exact(T x z Eq (proj1(evaluate_invariants _ _ _ _ E))(proj1(proj2(proj2(evaluate_invariants _ _ _ _ E)))) L).
+ exact(checked_function_invocation root start P T stack_effect (linked_stack_writer M Fr) M fuel site f args Write Here).
Qed.
End Regions.
End Qzf44.

Module Qzf45.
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
Definition jump_body (conditional:bool):prog 64:=function_body(if conditional then guestFn_op_jumpi else guestFn_op_jump).
Definition jump_dest_write(p:prog 64):bool:=match p with panLang.Store addr (RField 0 (Var Local k))=>
match frame_offset addr with Some w=>bool_decide(w=n2w 0) && bool_decide(k=strlit "dest")|_=>false end|_=>false end.
Definition jump_dest_helpers:=member_name(map strlit ["stack_pop";"charge_gas";"is_valid_jumpdest";"pc_add";"u256_is_zero"]).
Example jump_helpers_exclude_dest:forallb(excluded_entry jump_dest_write jump_dest_helpers)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Example jump_scoped_dest conditional:projection_store_scope jump_dest_write jump_dest_helpers FEMPTY(jump_body conditional)=true.
Proof. destruct conditional;vm_compute;reflexivity. Qed.
Example jump_checked_dest conditional:invariant_check (fun q=>jump_dest_write q ||checked_effects(effect_function stack_effect 2)q)(writes_or_reads(effect_function stack_effect 2))(jump_body conditional)=true.
Proof. destruct conditional;vm_compute;reflexivity. Qed.
Lemma jump_mark_shape p:jump_dest_write p=true ->p=panLang.Store(gas_addr(strlit "ev")0)(RField 0(Var Local(strlit "dest"))).
Proof.
destruct p;cbn[jump_dest_write];try discriminate.
lazymatch goal with |-context[match ?e with _=>_ end]=>destruct e end;try discriminate.
repeat first[match goal with |-context[match ?v with _=>_ end]=>destruct v eqn:? end|discriminate];intro H;apply andb_true_iff in H as(W & D);apply bool_decide_spec in W,D;subst.
match goal with A:frame_offset _=Some _ |- _=>unfold frame_offset in A;
repeat first[discriminate A|match type of A with context[if bool_decide ?Q then _ else _]=>destruct(bool_decide Q)eqn:K in A;[apply bool_decide_spec in K;subst|discriminate A]end|match type of A with context[match ?x with _=>_ end]=>destruct x end];injection A as ->;reflexivity end.
Qed.
Theorem jump_body_linked {F} conditional(s t:state 64 F)ev rec r bs pl rows n bo arr tx log builder msg fence first a b:
mapped s ->frame_record ev ->linked_frame_state s ev rec bs pl rows n bo arr tx log builder msg fence first a b ->
evaluate(jump_body conditional,s)=(r,t) ->launch_flow r ->linked_frame_state t ev rec bs pl rows n bo arr tx log builder msg fence first a b.
Proof.
intros M Fr L Run Flow.
refine(checked_linked_regions _ s ev rec bs pl rows n bo arr tx log builder msg fence first a b jump_dest_write 2 M Fr _ _ (jump_checked_dest conditional) s r t(reached_root _ _) L Run Flow).
intros q Ch x res y At Live E Good;pose proof(jump_mark_shape q Ch)as ->.
pose proof(proj1(proj1 Live))as Ev.
refine(linked_pc_store x y ev rec _ _ res bs pl rows n bo arr tx log builder msg fence first a b Fr (gas_address_eval x _ ev 0 Ev) _ Live E).
exact(scoped_projection_stores jump_dest_write jump_dest_helpers jump_helpers_exclude_dest (jump_body conditional) FEMPTY (jump_scoped_dest conditional) s x _ _ (proj1 M) ltac:(intros k sh Bad;discriminate Bad) At Ch).
Qed.
End Qzf45.

Module Qzf46.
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
Import Qza1 Qz2d2 Qz1e Qz2c6.
Import Qz2d0 Qz2d4 Qz373.
Import Qz375 Qz202 Qza0 Qz378 Qz36a Qz352.
Import Qz4b9 Qz4bc Qz285 Qz2e8.
Import Qz180.
Import Qz4bf Qz4be Qz4c0 Qz4c1 Qz357.
Import Qz4c5 Qz1e8 Qz48a Qz48b Qz36b Qz164 Qz273 Qz1e0 Qza2 Qz166 Qz190.
Import Qz4c7 Qz4c8.
Import Qz4c9.
Import Qz19d Qz1b8 Qzfe Qz22 Qzd5 Qz9c Qz4bd.
Import Qz4ca Qz9a Qz8a.
Import Qz4cb Qz4cc.
Import Qz4cd Qz171.
Import Qz4d1 Qz4d4 Qz4d7.
Import Qz1e6.
Import Qz4fe.
Import Qz500 Qz1ee Qz9b Qz2ce.
Import Qz506 Qz504 Qz502 Qz4c6 Qz6e2 Qz4ff.
Import Qz6e9.
Import Qz6f2 Qz6f1 Qz503 Qz505.
Lemma evaluated_byte_order {F}p(s t:state 64 F)r:evaluate(p,s)=(r,t) ->be t=be s.
Proof. intro E;exact(proj1(proj2(proj2(evaluate_invariants _ _ _ _ E)))). Qed.
Definition calldata_suffix:prog 64:=match function_body guestFn_op_calldataload with DecCall _ _ _ _ (Seq _ (Dec _ _ _ (DecCall _ _ _ _ q)))=>q|_=>panLang.Skip end.
Definition calldata_buffer:prog 64:=match calldata_suffix with DecCall _ _ _ _ (DecCall _ _ _ _ p)=>p|_=>panLang.Skip end.
Definition calldata_push_end:prog 64:=match calldata_buffer with Seq _ (DecCall _ _ _ _ (Seq _ q))=>q|_=>panLang.Skip end.
Lemma calldata_buffer_allocated_order {F} (s t:state 64 F) hp ret:
mapped s ->FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->w2n hp<=w2n heap_limit ->
evaluate(calldata_suffix,s)=(Some(panSem.Return ret),t) ->
exists (x last:state 64 F),be x=be s /\mapped x /\memory x=memory s /\globals x=globals s |+ (strlit "heap_ptr",ValWord(heap_next hp(n2w 32))) /\
has_word x(strlit "mark")hp /\has_word x(strlit "tmp")hp /\
w2n hp+32<=w2n heap_limit /\evaluate(calldata_buffer,x)=(Some(panSem.Return ret),last) /\memory_globals t=memory_globals last.
Proof.
intros M Hp Hcap E;destruct(returned_bind_state _ _ _ _ _ _ _ _ E) as (vs & pc & ls & sh & v & u & z & A & L & Mark & Rest & ->);injection A as <-.
assert(Fn:FLOOKUP(code s)(strlit "heap_mark")=Some([],(panLang.Return(Var Global(strlit "heap_ptr")),One))) by(rewrite(proj1 M);exact heap_mark_entry).
pose proof(mark_keeps_memory s u _ _ _ _ _ _ Fn L Mark) as Mu.
destruct(mark_binding_return _ _ _ _ _ s u _ _ Fn Hp L Mark) as (Gu & Cu & ->).
destruct(returned_bind_state _ _ _ _ _ _ _ _ Rest) as (vs & b & ls' & sh' & v & mid & last & Args & Look & Alloc & Tail & ->);injection Args as <-.
unfold lookup_code in Look;change(code(set_var _ _ _)) with (code u) in Look;rewrite Cu,(proj1 M),alloc_lookup_fields in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Alloc with evaluate(_,?st)=_=>set(entry:=st) in Alloc end.
destruct(heap_alloc_return entry mid (n2w 32) v (eq_trans Cu(proj1 M)) eq_refl Alloc) as (p & Ptr & Fits & Top & -> & Mm & Gm).
change(FLOOKUP(globals u)(strlit "heap_ptr")=Some(ValWord p)) in Ptr;rewrite Gu,Hp in Ptr;injection Ptr as <-.
lazymatch type of Tail with evaluate(_,?st)=_=>exists st,last end.
split;[exact(eq_trans(evaluated_byte_order _ _ _ _ Alloc)(evaluated_byte_order _ _ _ _ Mark))|].
assert(Map:mapped mid) by(exact(mapped_preserved _ _ _ _ Alloc (mapped_preserved _ _ _ _ Mark M):mapped mid)).
split;[exact Map|split;[exact(eq_trans Mm Mu)|split;[change(globals mid=globals s |+ (strlit "heap_ptr",ValWord(heap_next hp(n2w 32))));rewrite Gm;change(globals entry) with (globals u);rewrite Gu;reflexivity|]]].
repeat first[exact Tail|reflexivity|split|unfold has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact N|exact(N.le_trans _ _ _ (Fits Hcap) Top)].
Qed.
Lemma calldata_buffer_return_order {F} (s t:state 64 F) dst mark ret:
mapped s ->has_word s(strlit "tmp")dst ->has_word s(strlit "mark")mark ->
w2n dst+32<dimword 64 ->evaluate(calldata_buffer,s)=(Some(panSem.Return ret),t) ->
exists (x z:state 64 F),be x=be s /\mapped x /\globals x=globals s |+ (strlit "heap_ptr",ValWord mark) /\unchanged_around_bytes s x (w2n dst)32 /\
evaluate(calldata_push_end,x)=(Some(panSem.Return ret),z) /\memory_globals t=memory_globals z.
Proof.
intros M D Mk Room Run.
lazymatch eval hnf in calldata_buffer with Seq ?p ?q=>destruct(seq_return_after p q s t ret (fun a b w R=>frame_statement_exit p eq_refl a b w R) Run) as (u & Read & Body) end.
lazymatch type of Read with evaluate(Call _ _ [?a;?b;?c;?d;?e],_)=_=>destruct(buffer_call_range s u a b c d e (n2w 32) dst (proj1 M) eq_refl D ltac:(vm_compute;reflexivity) Room Read) as (Lu & Gu & W) end.
destruct(returned_bind_state _ _ _ _ _ _ _ _ Body) as (vs & pc & ls & sh & v & y & z & _ & Look & Decode & Rest & ->).
assert(Cu:code u=guest_table) by(exact(eq_trans(evaluate_code_invariant _ _ _ _ Read)(proj1 M))).
rewrite Cu in Look;assert(Ok:arithmetic_reader 5 (strlit "u256_from_be")=true) by(vm_compute;reflexivity).
pose proof(arithmetic_reader_sound 5 _ Ok _ _ _ _ Look (set_locals ls(dec_clock u)) y _ Cu Decode) as Same;injection Same as Mem Gy.
lazymatch type of Rest with evaluate(Seq ?p ?q,?st)=_=>set(entry:=st) in Rest;destruct(seq_return_after p q entry z ret (fun a b w R=>frame_statement_exit p eq_refl a b w R) Rest) as (x & Release & Tail) end.
assert(Ce:code entry=guest_table) by(exact(eq_trans(evaluate_code_invariant _ _ _ _ Decode) Cu)).
assert(Me:has_word entry(strlit "mark")mark) by(unfold entry,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE,Lu;exact Mk).
destruct(release_mark_effect entry x mark Ce Me Release) as (_ & Mx & Gx).
exists x,z;split;[exact(eq_trans(evaluated_byte_order _ _ _ _ Release)(eq_trans(evaluated_byte_order _ _ _ _ Decode)(evaluated_byte_order _ _ _ _ Read)))|].
split;[exact(mapped_preserved _ _ _ _ Release (mapped_preserved _ _ _ _ Decode (mapped_preserved _ _ _ _ Read M)):mapped x)|].
split;[rewrite Gx;change(globals entry) with (globals y);change(globals y=globals u) in Gy;rewrite Gy,Gu;reflexivity|split;[|auto]].
intros a H;rewrite Mx;change(memory y a=memory s a);rewrite Mem;exact(W a H).
Qed.
Lemma calldata_alloc_exception_order {F} (s t:state 64 F) hp ret:
mapped s ->FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->w2n hp<=w2n heap_limit ->
evaluate(calldata_suffix,s)=(Some(Exception(strlit "EvmErr")ret),t) ->
exists (x last:state 64 F),be x=be s /\mapped x /\memory x=memory s /\globals x=globals s |+ (strlit "heap_ptr",ValWord(heap_next hp(n2w 32))) /\
has_word x(strlit "mark")hp /\has_word x(strlit "tmp")hp /\
w2n hp+32<=w2n heap_limit /\evaluate(calldata_buffer,x)=(Some(Exception(strlit "EvmErr")ret),last) /\memory_globals t=memory_globals last.
Proof.
intros M Hp Hcap E;destruct(push_helper_bind_exception _ _ (strlit "heap_mark") _ _ _ _ _ ltac:(cbn;tauto) (proj1 M) E) as (vs & pc & ls & sh & v & u & z & A & L & Mark & Rest & ->);injection A as <-.
assert(Fn:FLOOKUP(code s)(strlit "heap_mark")=Some([],(panLang.Return(Var Global(strlit "heap_ptr")),One))) by(rewrite(proj1 M);exact heap_mark_entry).
pose proof(mark_keeps_memory s u _ _ _ _ _ _ Fn L Mark) as Mu.
destruct(mark_binding_return _ _ _ _ _ s u _ _ Fn Hp L Mark) as (Gu & Cu & ->).
destruct(push_helper_bind_exception _ _ (strlit "alloc") _ _ (set_var(strlit "mark")(ValWord hp)(set_locals(locals s)u)) _ _ ltac:(cbn;tauto) (eq_trans Cu(proj1 M)) Rest) as (vs & b & ls' & sh' & v & mid & last & Args & Look & Alloc & Tail & ->);injection Args as <-.
unfold lookup_code in Look;change(code(set_var _ _ _)) with (code u) in Look;rewrite Cu,(proj1 M),alloc_lookup_fields in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Alloc with evaluate(_,?st)=_=>set(entry:=st) in Alloc end.
destruct(heap_alloc_return entry mid (n2w 32) v (eq_trans Cu(proj1 M)) eq_refl Alloc) as (p & Ptr & Fits & Top & -> & Mm & Gm).
change(FLOOKUP(globals u)(strlit "heap_ptr")=Some(ValWord p)) in Ptr;rewrite Gu,Hp in Ptr;injection Ptr as <-.
lazymatch type of Tail with evaluate(_,?st)=_=>exists st,last end.
split;[exact(eq_trans(evaluated_byte_order _ _ _ _ Alloc)(evaluated_byte_order _ _ _ _ Mark))|].
assert(Map:mapped mid) by(exact(mapped_preserved _ _ _ _ Alloc (mapped_preserved _ _ _ _ Mark M):mapped mid)).
split;[exact Map|split;[exact(eq_trans Mm Mu)|split;[change(globals mid=globals s |+ (strlit "heap_ptr",ValWord(heap_next hp(n2w 32))));rewrite Gm;change(globals entry) with (globals u);rewrite Gu;reflexivity|]]].
repeat first[exact Tail|reflexivity|split|unfold has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact N|exact(N.le_trans _ _ _ (Fits Hcap) Top)].
Qed.

Lemma calldata_buffer_exception_order {F} (s t:state 64 F) dst mark ret:
mapped s ->has_word s(strlit "tmp")dst ->has_word s(strlit "mark")mark ->
w2n dst+32<dimword 64 ->evaluate(calldata_buffer,s)=(Some(Exception(strlit "EvmErr")ret),t) ->
exists (x z:state 64 F),be x=be s /\mapped x /\globals x=globals s |+ (strlit "heap_ptr",ValWord mark) /\unchanged_around_bytes s x (w2n dst)32 /\
evaluate(calldata_push_end,x)=(Some(Exception(strlit "EvmErr")ret),z) /\memory_globals t=memory_globals z.
Proof.
intros M D Mk Room Run.
lazymatch eval hnf in calldata_buffer with Seq ?p ?q=>destruct(push_helper_seq_exception (strlit "buffer_read") _ q s t ret ltac:(cbn;tauto) (proj1 M) Run) as (u & Read & Body) end.
lazymatch type of Read with evaluate(Call _ _ [?a;?b;?c;?d;?e],_)=_=>destruct(buffer_call_range s u a b c d e (n2w 32) dst (proj1 M) eq_refl D ltac:(vm_compute;reflexivity) Room Read) as (Lu & Gu & W) end.
assert(Code:code u=guest_table) by(exact(eq_trans(evaluate_code_invariant _ _ _ _ Read)(proj1 M))).
destruct(push_helper_bind_exception _ _ (strlit "u256_from_be") _ _ _ _ _ ltac:(cbn;tauto) Code Body) as (vs & pc & ls & sh & v & y & z & _ & Look & Decode & Rest & ->).
assert(Cu:code u=guest_table) by(exact(eq_trans(evaluate_code_invariant _ _ _ _ Read)(proj1 M))).
rewrite Cu in Look;assert(Ok:arithmetic_reader 5 (strlit "u256_from_be")=true) by(vm_compute;reflexivity).
pose proof(arithmetic_reader_sound 5 _ Ok _ _ _ _ Look (set_locals ls(dec_clock u)) y _ Cu Decode) as Same;injection Same as Mem Gy.
lazymatch type of Rest with evaluate(Seq ?p ?q,?st)=_=>set(entry:=st) in Rest;destruct(push_helper_seq_exception (strlit "heap_release") _ q entry z ret ltac:(cbn;tauto) (eq_trans(evaluate_code_invariant _ _ _ _ Decode) Cu) Rest) as (x & Release & Tail) end.
assert(Ce:code entry=guest_table) by(exact(eq_trans(evaluate_code_invariant _ _ _ _ Decode) Cu)).
assert(Me:has_word entry(strlit "mark")mark) by(unfold entry,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE,Lu;exact Mk).
destruct(release_mark_effect entry x mark Ce Me Release) as (_ & Mx & Gx).
exists x,z;split;[exact(eq_trans(evaluated_byte_order _ _ _ _ Release)(eq_trans(evaluated_byte_order _ _ _ _ Decode)(evaluated_byte_order _ _ _ _ Read)))|].
split;[exact(mapped_preserved _ _ _ _ Release (mapped_preserved _ _ _ _ Decode (mapped_preserved _ _ _ _ Read M)):mapped x)|].
split;[rewrite Gx;change(globals entry) with (globals y);change(globals y=globals u) in Gy;rewrite Gy,Gu;reflexivity|split;[|auto]].
intros a H;rewrite Mx;change(memory y a=memory s a);rewrite Mem;exact(W a H).
Qed.
End Qzf46.

Module Qzf47.
Import Base Classical.
Import panLang.
Import Qz785.
Section Nodes.
Variable leaf:prog 64->bool.
Variable callee:funname->bool.
Lemma checked_leaf_node p:leaf p=true ->invariant_check leaf callee p=true.
Proof. intros H;destruct p;cbn[invariant_check];now rewrite H. Qed.
Lemma checked_binding_node k sh f args q:callee f=true ->invariant_check leaf callee q=true ->invariant_check leaf callee (DecCall k sh f args q)=true.
Proof. intros F Q;cbn[invariant_check];destruct(leaf _);[reflexivity|now rewrite F,Q]. Qed.
Lemma checked_sequence_node p q:invariant_check leaf callee p=true ->invariant_check leaf callee q=true ->invariant_check leaf callee (Seq p q)=true.
Proof. intros P Q;cbn[invariant_check];destruct(leaf _);[reflexivity|now rewrite P,Q]. Qed.
Lemma checked_declaration_node k sh e q:invariant_check leaf callee q=true ->invariant_check leaf callee (Dec k sh e q)=true.
Proof. intros Q;cbn[invariant_check];now destruct(leaf _). Qed.
End Nodes.
End Qzf47.

Module Qzf48.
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


Import Qzf38 Qzf33 Qzdff Qzf30 Qzd81 Qzf11 Qzf1f.
Import Qzf46.
Example calldata_end_checked:checked_effects(effect_function stack_effect 2)calldata_push_end=true.
Proof. vm_compute;reflexivity. Qed.
Theorem calldata_suffix_linked {F}(s t:state 64 F)ev rec r bs pl rows n bo arr tx log builder msg fence first a b:
mapped s ->frame_record ev ->
linked_frame_state s ev rec bs pl rows n bo arr tx log builder msg fence first a b ->evaluate(calldata_suffix,s)=(r,t) ->finish_or_error r ->
linked_frame_state t ev rec bs pl rows n bo arr tx log builder msg fence first a b.
Proof.
intros M Fr Live Run Good;pose proof Live as((V & C & B & Stack) & G & (floor & Rows) & Links).
pose proof G as(hp & old & fresh & warm & Hp & Al & Hi & _).
assert(Buf:exists (x last:state 64 F),be x=be s /\mapped x /\memory x=memory s /\globals x=globals s |+ (strlit "heap_ptr",ValWord(heap_next hp(n2w 32))) /\
has_word x(strlit "mark")hp /\has_word x(strlit "tmp")hp /\
w2n hp+32<=w2n heap_limit /\evaluate(calldata_buffer,x)=(r,last) /\memory_globals t=memory_globals last).
{ destruct r as[[| | | |v|tag ex|evt]|];try contradiction;[exact(calldata_buffer_allocated_order s t hp v M Hp Hi Run)|change(tag=strlit "EvmErr")in Good;subst tag;exact(calldata_alloc_exception_order s t hp ex M Hp Hi Run)]. }
destruct Buf as(x & last & Bx & Mx & Mem & Gx & Mk & Tmp & Fit & Buf & End).
assert(Tail:exists u z,be u=be x /\mapped u /\globals u=globals x |+ (strlit "heap_ptr",ValWord hp) /\unchanged_around_bytes x u(w2n hp)32 /\evaluate(calldata_push_end,u)=(r,z) /\memory_globals last=memory_globals z).
{ destruct r as[[| | | |v|tag ex|evt]|];try contradiction;[exact(calldata_buffer_return_order x last hp hp v Mx Tmp Mk ltac:(pose proof(w2n_lt heap_limit);lia) Buf)|change(tag=strlit "EvmErr")in Good;subst tag;exact(calldata_buffer_exception_order x last hp hp ex Mx Tmp Mk ltac:(pose proof(w2n_lt heap_limit);lia) Buf)]. }
destruct Tail as(u & z & Bu & Mu & Gu & Outside & Tail & Last).
assert(Gl:globals u=globals s)by(rewrite Gu,Gx,FUPDATE_EQ;apply fmap_eq_flookup;intro key;rewrite FLOOKUP_UPDATE;destruct(decide _)as[E|];[subst key;symmetry;exact Hp|reflexivity]).
assert(Upper:forall i,i<=232 ->gas_cell u ev i=gas_cell s ev i).
{ intros i I;unfold gas_cell;rewrite Outside;[rewrite Mem;reflexivity|right].
destruct Fr as(Low & Top & _);change(w2n ev+280<=2965299200)in Top;rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);change(w2n heap_limit)with scratchStart in Fit;lia. }
assert(Lu:linked_frame_state u ev rec bs pl rows n bo arr tx log builder msg fence first a b).
{ split.
{ split;[unfold active_child;now rewrite Gl|split;[now rewrite Gl|split;[unfold empty_word in *;now rewrite Gl|]]].
destruct Stack as(base & h & cap & fp & top & Facts);exists base,h,cap,fp,top;rewrite !Upper by lia;rewrite Gl;exact Facts. }
split.
- apply(runtime_heap_frame s u bs pl rows n bo arr tx log builder msg fence first hp hp G);constructor;try assumption;try now rewrite Gl.
+ unfold heap_ptr_at;now rewrite Gl.
+ lia.
+ now rewrite(proj2 Mu),(proj2 M).
+ congruence.
+ intros addr A;rewrite Outside by(left;exact A);now rewrite Mem.
- destruct(dispatch_output_child_rows s u bs pl rows n bo arr tx log builder msg fence first ev floor a b hp G Hp Rows Links ltac:(now rewrite(proj2 Mu),(proj2 M)) ltac:(congruence) ltac:(intros addr Bound _;rewrite Outside by(left;exact Bound);now rewrite Mem) ltac:(intros;apply Upper;lia))as(Ru & L);split;[exists hp;exact Ru|exact L]. }
pose proof(linked_phrase_flow calldata_push_end u z ev rec 2 r bs pl rows n bo arr tx log builder msg fence first a b calldata_end_checked Mu Fr Lu Tail ltac:(destruct r as[[| | | |v|tag ex|evt]|];exact Good || contradiction))as Lz.
apply(linked_frame_same_data z t ev rec bs pl rows n bo arr tx log builder msg fence first a b (eq_trans End Last));[rewrite(proj2(mapped_preserved _ _ _ _ Run M)),(proj2(mapped_preserved _ _ _ _ Tail Mu));reflexivity|rewrite(evaluated_byte_order _ _ _ _ Run),(evaluated_byte_order _ _ _ _ Tail);congruence|exact Lz].
Qed.
End Qzf48.

Module Qzf49.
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


Import Qzf38 Qzf33 Qzdff Qzf30 Qzd81 Qzf11 Qzf1f.
Import Qzf46.
Import Qz22 Qzf47 Qzf44 Qzf48 Qz4cb Qz785 Qz27c.
Local Definition chosen_calldata (p:prog 64):bool:=if classical_dec(p=calldata_suffix) then true else false.
Local Definition data_leaf p:=chosen_calldata p ||checked_effects(effect_function stack_effect 2)p.
Local Definition data_call:=writes_or_reads(effect_function stack_effect 2).
Lemma calldata_load_checked:invariant_check data_leaf data_call (function_body guestFn_op_calldataload)=true.
Proof.
cbn[function_body guestFn_op_calldataload body];apply checked_binding_node;[vm_compute;reflexivity|apply checked_sequence_node].
- apply checked_leaf_node;unfold data_leaf;apply Bool.orb_true_iff;right;vm_compute;reflexivity.
- apply checked_declaration_node,checked_binding_node;[vm_compute;reflexivity|].
change(invariant_check data_leaf data_call calldata_suffix=true);apply checked_leaf_node;unfold data_leaf,chosen_calldata;destruct(classical_dec _);[reflexivity|contradiction].
Qed.
Lemma calldata_suffix_exits {F}(s t:state 64 F):evaluate(calldata_suffix,s)<>(None,t).
Proof.
intro E;unfold calldata_suffix in E;cbn[function_body guestFn_op_calldataload body]in E.
destruct(bind_done_state _ _ _ _ _ s t E)as(vs & p & ls & rt & v & u & z & _ & _ & _ & E1 & _).
destruct(bind_done_state _ _ _ _ _ _ _ E1)as(vs2 & p2 & ls2 & rt2 & v2 & u2 & z2 & _ & _ & _ & E2 & _).
destruct(seq_done _ _ _ _ E2)as(mid & _ & E3).
destruct(bind_done_state _ _ _ _ _ _ _ E3)as(vs3 & p3 & ls3 & rt3 & v3 & u3 & z3 & _ & _ & _ & E4 & _).
lazymatch type of E4 with evaluate(?p,?u)=_=>exact(no_fallthrough p eq_refl u z3 E4)end.
Qed.
Theorem calldata_load_linked {F}(s t:state 64 F)ev rec r bs pl rows n bo arr tx log builder msg fence first a b:
mapped s ->frame_record ev ->linked_frame_state s ev rec bs pl rows n bo arr tx log builder msg fence first a b ->
evaluate(function_body guestFn_op_calldataload,s)=(r,t) ->launch_flow r ->linked_frame_state t ev rec bs pl rows n bo arr tx log builder msg fence first a b.
Proof.
intros M Fr L Run Flow;set(prog:=function_body guestFn_op_calldataload)in *.
refine(checked_linked_regions prog s ev rec bs pl rows n bo arr tx log builder msg fence first a b chosen_calldata 2 M Fr _ prog calldata_load_checked s r t (reached_root _ _) L Run Flow).
intros q Ch x res y At Live E Good;unfold chosen_calldata in Ch;destruct(classical_dec _)as[->|];[|discriminate].
destruct res as[o|];[|exfalso;exact(calldata_suffix_exits x y E)].
apply(calldata_suffix_linked x y ev rec (Some o) bs pl rows n bo arr tx log builder msg fence first a b (path_mapped _ _ _ _ M At) Fr Live E);destruct o;exact Good || contradiction.
Qed.
End Qzf49.

Module Qzf4a.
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
Lemma nullary_linked_dispatch {F}(s t:state 64 F)op f p ev rec r bs pl rows n bo arr tx log builder msg fence first a b:
(exists cost,dispatch_route op dispatcher=Some(cost,Some(nullary_leaf f))) ->lookup_code guest_table f (@nil(panSem.v 64))=Some(p,(FEMPTY,One)) ->
has_word s(strlit "op")op ->mapped s ->linked_frame_state s ev rec bs pl rows n bo arr tx log builder msg fence first a b ->
(forall z out,evaluate(p,set_locals FEMPTY(dec_clock s))=(out,z) ->finish_or_error out ->
linked_frame_state z ev rec bs pl rows n bo arr tx log builder msg fence first a b) ->
evaluate(dispatcher,s)=(r,t) ->finish_or_error r ->linked_frame_state t ev rec bs pl rows n bo arr tx log builder msg fence first a b.
Proof.
intros(cost & Route) Look Op M Live Body Run Flow.
destruct(dispatch_route_sound _ _ _ Route s Op)as(_ & Eq & _);rewrite Eq in Run.
unfold nullary_leaf in Run;rewrite(evaluate_eqn(Seq _ _))in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate,(evaluate_eqn(panLang.Call _ _ _))in Run;cbn[evaluate_body extra.OPT_MMAP]in Run.
rewrite(proj1 M),Look in Run;destruct(clock s=?0);[injection Run as <- <-;contradiction|];rewrite fix_clock_evaluate in Run.
destruct(evaluate(p,set_locals FEMPTY(dec_clock s)))as[[o|]u]eqn:Inner.
2:{ injection Run as <- <-;contradiction. }
destruct o;try solve[injection Run as <- <-;contradiction].
- destruct(negb _)in Run;[injection Run as <- <-;contradiction|].
rewrite evaluate_eqn in Run;cbn[evaluate_body eval]in Run;destruct(_<=?_)in Run;injection Run as <- <-;[|contradiction].
eapply(linked_frame_transfer u);[reflexivity|exact(Body u _ eq_refl Logic.I)].
- injection Run as <- <-;eapply(linked_frame_transfer u);[reflexivity|exact(Body u _ eq_refl Flow)].
Qed.
End Qzf4a.

Module Qzf4b.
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
Import Qz11 Qz166 Qz6eb Qz6ec Qz6f5.
Import Qzf1b Qzf1c Qzf1d.
Import Qzf38 Qzf3a Qzf3d Qzf3f Qzf40.
Theorem swap_dispatch_linked {F} b (s t:state 64 F)ev rec r bs pl rows n bo arr tx log builder msg fence first account storage:
144<=b<=159 ->has_word s(strlit "op")(n2w b) ->mapped s ->frame_record ev ->
linked_frame_state s ev rec bs pl rows n bo arr tx log builder msg fence first account storage ->evaluate(dispatcher,s)=(r,t) ->finish_or_error r ->
linked_frame_state t ev rec bs pl rows n bo arr tx log builder msg fence first account storage.
Proof.
intros Range O M Fr Live Run Good;pose proof(swap_byte_route b Range)as L.
unfold Qzf1c.routed_leaf in L;destruct(dispatch_route _ _)as[[cost [leaf|]]|]eqn:R;try discriminate L;injection L as ->.
destruct(dispatch_route_sound _ _ _ R s O)as(_ & Path & _);rewrite Path in Run.
set(en:=set_locals(swap_locals(n2w(b-143)))(dec_clock s)).
assert(A:has_word en(strlit "item")(n2w(b-143)))by(unfold has_word,en,swap_locals;cbn[locals set_locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Exit:exists result u,evaluate(function_body guestFn_op_swap,en)=(result,u) /\finish_or_error result /\memory_globals t=memory_globals u).
{ destruct r as[[| | | |v|tag ex|evt]|];try contradiction.
- destruct(swap_leaf_returns b s t v Range (proj1 M) O Run)as(value & u & Body & End);exists(Some(panSem.Return value)),u;auto.
- change(tag=strlit "EvmErr")in Good;subst tag;destruct(swap_leaf_exception b s t ex Range (proj1 M) O Run)as(u & Body & End);exists(Some(Exception(strlit "EvmErr")ex)),u;exact(conj Body(conj eq_refl End)). }
destruct Exit as(result & u & Body & G & End).
pose proof(op_swap_linked en u ev rec _ result bs pl rows n bo arr tx log builder msg fence first account storage M Fr A (linked_frame_transfer s en ev rec bs pl rows n bo arr tx log builder msg fence first account storage eq_refl Live) Body G)as Lu.
apply(linked_frame_same_data u t ev rec bs pl rows n bo arr tx log builder msg fence first account storage End);[rewrite(proj2(mapped_preserved _ _ _ _ Run M)),(proj2(mapped_preserved _ _ _ _ Body M));reflexivity|exact(eq_trans(evaluated_byte_order _ _ _ _ Run)(eq_sym(evaluated_byte_order _ _ _ _ Body)))|exact Lu].
Qed.
Theorem linked_byte_frame {F}(s t:state 64 F)ev rec b bs pl rows n bo arr tx log builder msg fence first account storage:
swap_byte_check b=true ->eval s frame_opcode_fetch=Some(ValWord(n2w b)) ->mapped s ->frame_record ev ->
scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->linked_frame_state s ev rec bs pl rows n bo arr tx log builder msg fence first account storage ->
evaluate(frame_dispatch_call,s)=(None,t) ->linked_frame_state t ev rec bs pl rows n bo arr tx log builder msg fence first account storage.
Proof.
intros Test Fetch M Fr Low Gap Live Call;unfold swap_byte_check,placed_byte_check in Test;apply Bool.orb_true_iff in Test as[Sw|Rest].
- apply Bool.andb_true_iff in Sw as(A & B);apply N.leb_le in A,B.
apply(linked_handler_frame_call s t ev rec (n2w b)bs pl rows n bo arr tx log builder msg fence first account storage Fetch M Fr Low Gap Live);[|exact Call].
intros z r Run Good;exact(swap_dispatch_linked b (dispatch_entry s(n2w b)) z ev rec r bs pl rows n bo arr tx log builder msg fence first account storage (conj A B) eq_refl M Fr (linked_frame_transfer s (dispatch_entry s(n2w b)) ev rec bs pl rows n bo arr tx log builder msg fence first account storage eq_refl Live) Run Good).
- apply Bool.orb_true_iff in Rest as[Imm|Static];[|exact(stack_frame_linked_rows s t ev rec _ 3 bs pl rows n bo arr tx log builder msg fence first account storage Static Fetch M Fr Low Gap Live Call)].
apply Bool.andb_true_iff in Imm as(A & B);apply N.leb_le in A,B.
apply(linked_handler_frame_call s t ev rec (n2w b)bs pl rows n bo arr tx log builder msg fence first account storage Fetch M Fr Low Gap Live);[|exact Call].
intros z r Run Good;exact(immediate_dispatch_linked b (dispatch_entry s(n2w b)) z ev rec r bs pl rows n bo arr tx log builder msg fence first account storage (conj A B) eq_refl M Fr (linked_frame_transfer s (dispatch_entry s(n2w b)) ev rec bs pl rows n bo arr tx log builder msg fence first account storage eq_refl Live) Run Good).
Qed.
End Qzf4b.

Module Qzf4c.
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
Definition load_or_jump b:=((b=?53) ||(b=?86) ||(b=?87))%bool.
Definition load_jump_byte_check b:=load_or_jump b ||swap_byte_check b.
Theorem load_jump_byte_frame {F}(s t:state 64 F)ev rec b bs pl rows n bo arr tx log builder msg fence first a st:
load_jump_byte_check b=true ->eval s frame_opcode_fetch=Some(ValWord(n2w b)) ->mapped s ->frame_record ev ->
scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->linked_frame_state s ev rec bs pl rows n bo arr tx log builder msg fence first a st ->
evaluate(frame_dispatch_call,s)=(None,t) ->linked_frame_state t ev rec bs pl rows n bo arr tx log builder msg fence first a st.
Proof.
intros C Fetch M Fr Low Gap Live Call;apply orb_true_iff in C as[New|Old];[|exact(linked_byte_frame s t ev rec b bs pl rows n bo arr tx log builder msg fence first a st Old Fetch M Fr Low Gap Live Call)].
apply(linked_handler_frame_call s t ev rec (n2w b) bs pl rows n bo arr tx log builder msg fence first a st Fetch M Fr Low Gap Live);[|exact Call].
intros z r Run Flow;set(en:=dispatch_entry s(n2w b))in *.
pose proof(linked_frame_transfer s en ev rec bs pl rows n bo arr tx log builder msg fence first a st eq_refl Live)as Le.
unfold load_or_jump in New;repeat rewrite orb_true_iff in New;destruct New as[[E|E]|E];apply N.eqb_eq in E;subst b.
- apply(nullary_linked_dispatch en z (n2w 53)(strlit "op_calldataload")(function_body guestFn_op_calldataload) ev rec r bs pl rows n bo arr tx log builder msg fence first a st);try exact Run;try exact Flow;try exact M;try exact Le.
+ vm_compute;eexists;reflexivity.
+ unfold lookup_code; match goal with |- context[FLOOKUP guest_table ?f] => match goal with |- _=Some(?p,_) => assert(H:FLOOKUP guest_table f=Some([],(p,One))) by (vm_compute;reflexivity);rewrite H end end.
match goal with |- context[bool_decide ?P]=>assert(B:bool_decide P=true) by (apply bool_decide_spec;repeat constructor);rewrite B end;reflexivity.
+ reflexivity.
+ intros u result Body Good;set(entry:=set_locals FEMPTY(dec_clock en))in *;apply(calldata_load_linked entry u ev rec result bs pl rows n bo arr tx log builder msg fence first a st M Fr (linked_frame_transfer en entry ev rec bs pl rows n bo arr tx log builder msg fence first a st eq_refl Le) Body);destruct result as[[| | | |v|tag ex|evt]|];exact Good || contradiction.
- apply(nullary_linked_dispatch en z (n2w 86)(strlit "op_jump")(jump_body false) ev rec r bs pl rows n bo arr tx log builder msg fence first a st);try exact Run;try exact Flow;try exact M;try exact Le.
+ vm_compute;eexists;reflexivity.
+ unfold lookup_code; match goal with |- context[FLOOKUP guest_table ?f] => match goal with |- _=Some(?p,_) => assert(H:FLOOKUP guest_table f=Some([],(p,One))) by (vm_compute;reflexivity);rewrite H end end.
match goal with |- context[bool_decide ?P]=>assert(B:bool_decide P=true) by (apply bool_decide_spec;repeat constructor);rewrite B end;reflexivity.
+ reflexivity.
+ intros u result Body Good;set(entry:=set_locals FEMPTY(dec_clock en))in *;apply(jump_body_linked false entry u ev rec result bs pl rows n bo arr tx log builder msg fence first a st M Fr (linked_frame_transfer en entry ev rec bs pl rows n bo arr tx log builder msg fence first a st eq_refl Le) Body);destruct result as[[| | | |v|tag ex|evt]|];exact Good || contradiction.
- apply(nullary_linked_dispatch en z (n2w 87)(strlit "op_jumpi")(jump_body true) ev rec r bs pl rows n bo arr tx log builder msg fence first a st);try exact Run;try exact Flow;try exact M;try exact Le.
+ vm_compute;eexists;reflexivity.
+ unfold lookup_code; match goal with |- context[FLOOKUP guest_table ?f] => match goal with |- _=Some(?p,_) => assert(H:FLOOKUP guest_table f=Some([],(p,One))) by (vm_compute;reflexivity);rewrite H end end.
match goal with |- context[bool_decide ?P]=>assert(B:bool_decide P=true) by (apply bool_decide_spec;repeat constructor);rewrite B end;reflexivity.
+ reflexivity.
+ intros u result Body Good;set(entry:=set_locals FEMPTY(dec_clock en))in *;apply(jump_body_linked true entry u ev rec result bs pl rows n bo arr tx log builder msg fence first a st M Fr (linked_frame_transfer en entry ev rec bs pl rows n bo arr tx log builder msg fence first a st eq_refl Le) Body);destruct result as[[| | | |v|tag ex|evt]|];exact Good || contradiction.
Qed.
End Qzf4c.

Module Qzf4d.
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
Import Qz11 Qz166 Qz6eb Qz6ec Qz6f5.
Import Qzf1b Qzf1c Qzf1d.
Import Qzf38 Qzf3a Qzf3d Qzf3f Qzf40.
Import Qzef1 Qzf4c.
Definition linked_opcode_case {F}(s:state 64 F)(op:word 8):=
load_jump_byte_check(w2n op)=true \/(pop_opcode(w2w op)=true /\eval s(gas_load(strlit "ev")16)=Some(ValWord(n2w 0))).
Theorem linked_case_frame {F}(s t:state 64 F)ev rec (op:word 8) bs pl rows n bo arr tx log builder msg fence first account storage:
linked_opcode_case s op ->eval s frame_opcode_fetch=Some(ValWord(w2w op)) ->mapped s ->frame_record ev ->
scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->linked_frame_state s ev rec bs pl rows n bo arr tx log builder msg fence first account storage ->
evaluate(frame_dispatch_call,s)=(None,t) ->linked_frame_state t ev rec bs pl rows n bo arr tx log builder msg fence first account storage.
Proof.
intros [Static|(Pop & Empty)] Fetch M Fr Low Gap Live Call;[exact(load_jump_byte_frame s t ev rec (w2n op) bs pl rows n bo arr tx log builder msg fence first account storage Static Fetch M Fr Low Gap Live Call)|].
apply(linked_handler_frame_call s t ev rec (w2w op)bs pl rows n bo arr tx log builder msg fence first account storage Fetch M Fr Low Gap Live);[|exact Call].
intros z r Run Flow;set(en:=dispatch_entry s(w2w op))in *.
pose proof(proj2(empty_pop_dispatch en z (w2w op) r Pop eq_refl (proj1 M) Empty Run))as Eq.
exact(linked_frame_transfer s z ev rec bs pl rows n bo arr tx log builder msg fence first account storage Eq Live).
Qed.
End Qzf4d.

Module Qzf4e.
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
Import Qzd Qzf Qzb Qz14 Qz20 Qz1e Qz7b Qz7c Qz22 Qz11 Qz13 Qze Qz1f.
Import asm.
Import panLang.
Open Scope N_scope.

Import Qzee Qz77 Qz25 Qz71 Qz73 Qz8d Qz84 Qzed.

Import Qz122 Qzf6 Qz127 Qz117 Qz116 Qz6f Qzeb Qzfc.
Import Qz99 Qzb0 Qza8 Qzc4 Qz9c.
Import Qz9d Qzb4.
Import Qz129.
Local Opaque evaluate.
Import Qz12a.


Import Qz12b.

Import Qz12c Qz96 Qz9a Qzaf Qzd7 Qz135 Qz8e Qzbf.
Import alignment.
Local Opaque guest_table.

Import Qz136.

Import Qz18e.
Import Qz18f Qz37d.
Import Qz472 Qz477 Qz314 Qz313 Qz256 Qz255 Qz1de Qz1d0 Qzc7.
Import Qz33d.
Lemma decl_return_reached {F} root (start:state 64 F) key sh e q (s t:state 64 F) v:
reached root start(Dec key sh e q)s ->evaluate(Dec key sh e q,s)=(Some(panSem.Return v),t) ->
exists x u,eval s e=Some x /\reached root start q(set_var key x s) /\evaluate(q,set_var key x s)=(Some(panSem.Return v),u) /\globals t=globals u.
Proof.
intros At E;destruct(decl_return_globals _ _ _ _ _ _ _ E) as(x & u & X & B & End).
rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite X in E;destruct(bool_decide _) eqn:Sh in E;[apply bool_decide_spec in Sh|discriminate E].
exists x,u;split;[exact X|split;[eapply reached_child;[exact At|apply dec_run;assumption]|auto]].
Qed.
Theorem finish_reached_parent {F} (s t:state 64 F) child rec parent previous kind msg ret :
code s=guest_table ->FLOOKUP (globals s) (strlit "cur_cont")=Some(ValWord rec) ->
FLOOKUP (globals s) (strlit "ev")=Some(ValWord child) ->
frame_link s rec parent previous kind msg -> (forall en:state 64 F,reached finish_body s creation_finish_prefix en ->memory en=memory s ->has_word en(strlit "rec")rec ->has_word en(strlit "kind")kind ->
table_writes_separate creation_finish_prefix en (rec+n2w 8)%w) ->
evaluate(function_body guestFn_finish_child,s)=(Some(panSem.Return ret),t) ->
FLOOKUP(globals t)(strlit "ev")=Some(ValWord parent) /\ FLOOKUP(globals t)(strlit "cur_cont")=Some(ValWord previous).
Proof.
intros Code Rec Child (Parent & Prev & Kind & Msg) ParentSlot E.
pose proof(reached_root finish_body s) as Path.
destruct (decl_return_reached _ _ _ _ _ _ _ _ _ Path E) as (r & z & R & Step & Body & M0);clear Path;rename Step into Path;change (FLOOKUP (globals s) (strlit "cur_cont")=Some r) in R;rewrite Rec in R;injection R as <-.
destruct (decl_return_reached _ _ _ _ _ _ _ _ _ Path Body) as (c & z' & C & Step & Body' & M1);clear Path;rename Step into Path;change (FLOOKUP (globals s) (strlit "ev")=Some c) in C;rewrite Child in C;injection C as <-.
assert (P0:gas_cell s rec 0=panSem.Word parent) by (unfold gas_cell;rewrite (proj1 WORD_ADD_0);exact Parent).
Ltac restore_binding rec E i cell site :=
let val:=fresh "value" in let z:=fresh "result_state" in let V:=fresh "read" in let T:=fresh "tail" in
let Mem:=fresh "mem" in destruct (decl_return_reached _ _ _ _ _ _ _ _ _ site E) as (val & z & V & Step & T & Mem);clear site;rename Step into site;
lazymatch type of V with eval ?st _=Some _=>
let H:=fresh "record" in assert (H:has_word st (strlit "rec") rec) by
(unfold has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity);
pose proof (record_value st rec i _ val H cell V) as Eq;subst val;clear H V
end;clear E;rename T into E.
restore_binding rec Body' 0 P0 Path. restore_binding rec Body' 16 Kind Path. restore_binding rec Body' 40 Msg Path.
destruct (decl_return_reached _ _ _ _ _ _ _ _ _ Path Body') as (refund & rz & ReadRefund & Step & RefundBody & RM);clear Path;rename Step into Path.
assert (Refund:forall flag,gas_cell s rec 64=panSem.Word flag -> refund=ValWord flag).
{ intros flag W;lazymatch type of ReadRefund with eval ?st _=Some _=>
apply (record_value st rec 64 flag refund);[unfold has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity|exact W|exact ReadRefund] end. }
clear Body';rename RefundBody into Body'.
do 5 (let val:=fresh "field" in let z:=fresh "last" in let T:=fresh "tail" in
let Mem:=fresh "mem" in destruct (decl_return_reached _ _ _ _ _ _ _ _ _ Path Body') as (val & z & _ & Step & T & Mem);clear Path;rename Step into Path;clear Body';rename T into Body').
lazymatch type of Body' with evaluate(_,?st)=_=>set (entry:=st) in Body' end.
assert (Words:has_word entry (strlit "rec") rec /\ has_word entry (strlit "child") child /\
has_word entry (strlit "kind") kind /\ has_word entry (strlit "msg") msg /\ has_word entry (strlit "parent") parent)
by (unfold entry,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;repeat split;reflexivity).
destruct Words as (Re & Ch & K & M & P).
lazymatch type of Body' with evaluate(Seq ?q ?rest,_) = _ =>
change q with creation_finish_prefix in Body';
destruct(seq_return_after creation_finish_prefix rest entry _ _ (no_body_return_sound _ creation_prefix_returns) Body') as (mid & Pre & After) end.
clear Body';rename After into Body'.
assert(Rm:has_word mid(strlit "rec") rec) by(unfold has_word;rewrite(frame_slot_sound (strlit "rec") creation_finish_prefix eq_refl _ _ _ Pre I);exact Re).
assert(Pm:has_word mid(strlit "parent") parent) by(unfold has_word;rewrite(frame_slot_sound (strlit "parent") creation_finish_prefix eq_refl _ _ _ Pre I);exact P).
assert(Mid:gas_cell mid rec 8=panSem.Word previous).
{ unfold gas_cell;rewrite(run_memory_cell creation_finish_prefix entry (rec+n2w 8)%w Code (ParentSlot entry (reached_child _ _ _ _ _ _ Path (seq_left_run _ _ _)) eq_refl Re K) (creation_finish_prefix,entry) (reached_root _ _) eq_refl _ _ Pre);exact Prev. }
pose proof(evaluate_code_invariant _ _ _ _ Pre) as Cm;change(code mid=code s) in Cm.
apply(set_frame_global _ _ _ mid _ _ _ Pm) in Body'.
set(pstate:=set_global(strlit "ev")(ValWord parent)mid) in *.
rewrite evaluate_eqn in Body';cbn [evaluate_body] in Body';rewrite fix_clock_evaluate,(evaluate_eqn (Assign _ _ _)) in Body';cbn [evaluate_body] in Body'.

lazymatch type of Body' with context [eval ?a ?e]=>destruct (eval a e) as [v|] eqn:Read in Body' end;[|discriminate Body'].
pose proof (record_value pstate rec 8 previous v Rm Mid Read) as ->.
destruct (is_valid_value _ _ _ _) in Body';[|discriminate Body'].
lazymatch type of Body' with evaluate(_,?st)=(_,?last)=>
destruct(finish_dispatch_globals st last _ (eq_trans Cm Code) Body') as (Gev & Gcur);
assert(G:globals t=globals last) by congruence;rewrite G,Gev,Gcur end.
cbn [set_kvar set_global set_globals globals];rewrite !FLOOKUP_UPDATE;split;reflexivity.
Qed.
End Qzf4e.

Module Qzf4f.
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
Import Qz316 Qz15.
Import Qz336 Qz337 Qz338.
Import Qz339 Qz30f Qz313.
Import Qz33b Qz1d6 Qz82 Qz8a Qz12c.
Import Qz128 Qz136 Qz37e Qz1e2.
Import Qz37f Qz2d4 Qza1 Qz377.
Import list.
Import Qz1e Qz380 Qz471 Qz2d0.

Import Qz18f Qz18e Qz256 Qz255 Qz1de.
Import Qz473.
Import Qz476 Qz478 Qz477 Qz472.
Import Qzf4e Qz483 Qz475 Qz377.
Import Qz206 Qz207 Qzc7 Qz12c Qz202 Qza0 Qzc4 Qz33d Qz8a Qzb1 Qz2e8 Qz47d Qz481 Qz47e Qz479 Qz47f Qz280 Qz274 Qz2dc Qz275 Qz47c Qz1d0 Qzf Qz15 Qz482 Qz499 Qz203 Qz6f Qzeb Qzd Qz1dd.
Definition caught_finish_path {F} root(start z t:state 64 F) exn:=exists h last,
reached root start child_catch h /\state_frame h=state_frame z /\FLOOKUP(locals h)(strlit "err2")=Some exn /\
evaluate(child_catch,h)=(None,last) /\state_frame t=state_frame last.
Lemma normal_finish_invocation {F} root (start s t:state 64 F):code s=guest_table ->reached root start child_invoke s ->evaluate(child_invoke,s)=(None,t) ->
exists en,reached root start finish_body en /\state_frame en=state_frame s /\
((exists rv z,evaluate(finish_body,en)=(Some(panSem.Return rv),z) /\state_frame t=state_frame z) \/
(exists exn z,evaluate(finish_body,en)=(Some(Exception(strlit "EvmErr")exn),z) /\caught_finish_path root start z t exn)).
Proof.
intros C At E;rewrite evaluate_eqn in E;cbn [child_invoke evaluate_body extra.OPT_MMAP] in E.
destruct(lookup_code _ _ _) as [[b [ls rt]]|] eqn:L in E;[|discriminate E].
destruct(clock s=?0) eqn:Tick in E;[discriminate E|apply N.eqb_neq in Tick];rewrite fix_clock_evaluate in E.
pose proof(mapped_body _ _ _ _ _ _ _ _ _ C finish_decl L) as ->.
assert(Enter:Qz1d0.entry_call s(strlit "finish_child")[]finish_body ls rt) by(exists [];auto).
set(en:=set_locals ls(dec_clock s)) in *;exists en;split;[eapply reached_child;[exact At|eapply called_run;exact Enter]|split;[reflexivity|]].
destruct(evaluate(finish_body,en)) as [[res|] u] eqn:R in E;[destruct res as[| | | |v|tag exn|evt]|];try discriminate E.
- destruct(negb _) in E;[discriminate E|injection E as <-];left;exists v,u;auto.
- destruct(bool_decide _) eqn:Tag in E;[apply bool_decide_spec in Tag;subst tag|discriminate E].
destruct(FLOOKUP(eshapes s)(strlit "EvmErr")) as[sh|] eqn:Sh in E;[|discriminate E].
destruct(_ && _)%bool eqn:Valid in E;[|discriminate E].
apply Bool.andb_true_iff in Valid as[V S];apply bool_decide_spec in V.
right;exists exn,u;split;[exact R|].
set(h:=set_var(strlit "err2")exn(set_locals(locals s)u)) in *;exists h,t.
split;[eapply reached_child;[exact At|eapply handler_run;[exact Enter|exact R|exact Sh|exact V|exact S]]|].
split;[reflexivity|split;[unfold h;cbn [locals set_var set_locals];rewrite FLOOKUP_UPDATE;reflexivity|auto]].
Qed.
Lemma clean_epilogue_state {F} (s t:state 64 F):code s=guest_table ->eval s (gas_load(strlit "ev")160)=Some(ValWord(n2w 0)) ->
evaluate(Qz47d.epilogue_call,s)=(None,t) ->state_frame t=state_frame s.
Proof.
intros C Clean Run;destruct(ordinary_call_exit _ _ _ _ _ Run I) as(vs & b & ls & rt & rv & z & [= <-] & L & Body & _ & ->).
assert(Fn:FLOOKUP guest_table(strlit "frame_epilogue")=Some([],(function_body guestFn_frame_epilogue,One))) by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ C Fn L) as ->.
lazymatch type of Body with evaluate(_,?st)=_=>destruct(source_work_total statement_steps (function_body guestFn_frame_epilogue)st) as(j & W);
exact(proj1(clean_epilogue st z rv j Clean Body W)) end.
Qed.
End Qzf4f.

Module Qzf50.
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
Import Qz1d0 Qz1dd Qza0 Qzd Qzf Qz137 Qzc7 Qz1e2 Qz3ba Qz86a Qz2c1 Qz171 Qzb Qz1e Qz9d Qz9c Qz96 Qz1e3 Qzd9f Qzd9e Qzde3 Qz9f6 Qz9f5 Qz9f4.
Open Scope N_scope.
Definition error_cleanup:=match prep_handler with Seq _ q=>q|_=>panLang.Skip end.
Definition cleanup_stores:=match error_cleanup with Seq _ q=>q|_=>panLang.Skip end.
Definition journal_call:prog 64:=Call(Some(None,None))(strlit "state_restore")[Var Local(strlit "prep_snapshot")].
Example cleanup_order:prep_handler=Seq child_revert_if error_cleanup /\error_cleanup=Seq journal_call cleanup_stores.
Proof. split;reflexivity. Qed.
Local Opaque evaluate guest_table.
Lemma returning_handler_cleanup {F}(s t:state 64 F) ret:
evaluate(prep_handler,s)=(Some(panSem.Return ret),t) ->
reached prep_handler s error_cleanup s /\evaluate(error_cleanup,s)=(Some(panSem.Return ret),t).
Proof.
intros Run;rewrite(proj1 cleanup_order),evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(child_revert_if,s))as[[r|] mid]eqn:Gate.
{ injection Run as -> ->;exfalso;exact(@all_returns_sound F (fun _=>false)(fun _=>False)
ltac:(intros e Bad;discriminate Bad) child_revert_if eq_refl s t ret Gate). }
assert(Mid:mid=s).
{ pose proof Gate as G;change(evaluate(If (Cmp Equal (Var Local(strlit "perr"))(Const(n2w 1))) child_revert_branch panLang.Skip,s)=(None,mid))in G.
rewrite evaluate_eqn in G;cbn[evaluate_body]in G;destruct(eval s _)as[[[w]| |]|]in G;try discriminate G.
destruct(negb _)in G;[|rewrite(evaluate_eqn panLang.Skip)in G;now injection G].
match type of G with evaluate(?p,?u)=_=>let body:=eval hnf in p in change(evaluate(body,u)=(None,mid))in G end.
do 4 (lazymatch type of G with evaluate(Seq ?first ?tail,?st)=_=>rewrite(evaluate_eqn(Seq first tail)st)in G;cbn[evaluate_body]in G;rewrite fix_clock_evaluate in G;
destruct(evaluate(first,st))as[[?|]?]in G;[discriminate G|]end).
rewrite(evaluate_eqn(Raise _ _))in G;cbn[evaluate_body]in G.
destruct(FLOOKUP _ _)in G;try discriminate G;destruct(eval _ _)in G;try discriminate G;destruct(_ && _)%bool in G;discriminate G. }
subst mid;split;[rewrite(proj1 cleanup_order);eapply reached_child;[apply reached_root|apply seq_right_run;exact Gate]|exact Run].
Qed.
End Qzf50.

Module Qzf51.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import panLang.
Import Parameters.
Import Qz15 Qzd Qzf Qz1d0 Qz1dd Qz34e Qz86a Qzd29 Qzf50 Qz3ba Qz2c4 Qz1e Qz30c Qz7ca Qz7ad Qz1e2 Qz1d6 Qzb.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Lemma returning_handler_error_word {F}(h t:state 64 F) ret:
evaluate(prep_handler,h)=(Some(panSem.Return ret),t) ->exists err,has_word h(strlit "perr")err.
Proof.
intro Run;rewrite(proj1 cleanup_order),evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate,(evaluate_eqn child_revert_if)in Run.
change child_revert_if with (If(Cmp Equal(Var Local(strlit "perr"))(Const(n2w 1)))child_revert_branch panLang.Skip)in Run.
cbn[evaluate_body eval]in Run.
destruct(FLOOKUP(locals h)(strlit "perr"))as[[[w]| |]|]eqn:P;[exists w;exact P|..].
all:discriminate Run.
Qed.
Theorem handler_message_region {F}(start h:state 64 F) lower:mapped start ->base_addr start=n2w sourceBase ->
unpaired_releases_from Qz15.entry_call start(lower+1) ->saved_pair_words Qz15.entry_call start(lower+1) ->
reached Qz15.entry_call start prep_handler h ->lower<=clock h ->
exists msg bank,has_word h(strlit "msg")msg /\w2n msg+176<=scratchStart /\has_word h(strlit "prep_reservoir")bank.
Proof.
intros M Base Prior Saved At Time;pose proof(proj1 M)as C.
destruct checked_child_restore_parents as(_ & _ & _ & H0 & H1 & H2 & H3 & H4 & _).
destruct(recover_sole_parent _ _ _ _ _ H0 C At eq_refl)as(u & P0 & E0).
destruct(recover_sole_parent _ _ _ _ _ H1 C P0 eq_refl)as(v & P1 & E1).
destruct(recover_sole_parent _ _ _ _ _ H2 C P1 eq_refl)as(z & P2 & E2).
destruct(recover_sole_parent _ _ _ _ _ H3 C P2 eq_refl)as(y & P3 & E3).
destruct(recover_sole_parent _ _ _ _ _ H4 C P3 eq_refl)as(x & P4 & E4).
pose proof(child_clock_bound _ _ _ _ E0);pose proof(child_clock_bound _ _ _ _ E1);pose proof(child_clock_bound _ _ _ _ E2);
pose proof(child_clock_bound _ _ _ _ E3);pose proof(child_clock_bound _ _ _ _ E4).
destruct(preparation_message_region start x lower M Base Prior Saved P4 ltac:(lia))as(msg & Msg & Ext).
assert(My:has_word y(strlit "msg")msg)by(inversion E4;subst;exact Msg).
assert(Mz:has_word z(strlit "msg")msg).
{ unfold snapshot_arm in E3;inversion E3;subst.
- match goal with K:Qz1d0.entry_call _ _ _ _ _ _ |- _=>destruct K as(vs & _ & L & _);
assert(Fn:FLOOKUP guest_table(strlit "state_snapshot")=Some([],(snapshot_body,One)))by(vm_compute;reflexivity);
pose proof(mapped_body _ _ _ _ _ _ _ _ _ (path_code _ _ C _ _ P3) Fn L)as Bad;discriminate Bad end.
- unfold has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact My. }
assert(V:has_word v(strlit "msg")msg /\exists bank,has_word v(strlit "prep_reservoir")bank).
{ unfold reservoir_binding in E2;inversion E2;subst.
match goal with H:One=shape_of ?w |- _=>destruct(shaped_one w (eq_sym H))as[b ->] end.
unfold has_word;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;split;[exact Mz|eexists;reflexivity]. }
destruct V as(Mv & bank & Bank).
assert(U:has_word u(strlit "msg")msg /\has_word u(strlit "prep_reservoir")bank).
{ unfold error_binding in E1;inversion E1;subst;unfold has_word;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto. }
unfold catch_prepare in E0;inversion E0;subst.
- match goal with K:Qz1d0.entry_call _ _ _ _ _ _ |- _=>destruct K as(vs & _ & L & _);
assert(Fn:FLOOKUP guest_table(strlit "depth0_prepare")=Some([],(depth_prepare,One)))by(vm_compute;reflexivity);
pose proof(mapped_body _ _ _ _ _ _ _ _ _ (path_code _ _ C _ _ P0) Fn L)as Bad;discriminate Bad end.
- exists msg,bank;unfold has_word;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;destruct U;auto.
Qed.
End Qzf51.

Module Qzf52.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzf Qzd Qz1e Qzb Qz136 Qz96 Qz12c Qzd9e Qz9f4 Qzd9f Qzf50 Qz1e2 Qzc4 Qz9d Qz9c Qz3c6 Qz2c1 Qzc7 Qz9f6 Qz1d0 Qz1dd Qz7f7.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Lemma scalar_store_frames_marks {F}(s t:state 64 F) child addr value dst w:
frame_record child ->captured_frame_packet s child ->eval s addr=Some(ValWord dst) ->
eval s value=Some(ValWord w) ->(forall a,(a=(child+n2w 208)%w \/a=(child+n2w 224)%w) ->a<>dst) ->
evaluate(Store addr value,s)=(None,t) ->captured_frame_packet t child.
Proof.
intros Fr (sp & fp & X & Y & Bound & Al & Safe) A V Sep Run.
destruct(stored_word _ _ _ _ _ _ A V Run)as(_ & _ & Keep).
exists sp,fp;unfold gas_cell in *;rewrite !Keep by(apply Sep;auto);auto.
Qed.
Definition refill_call:prog 64:=Call(Some(None,None))(strlit "refill_frame_state_gas")[].
Definition halt_call:prog 64:=Call(Some(None,None))(strlit "frame_halt")[Var Local(strlit "perr")].
Lemma refill_call_marks {F}(s t:state 64 F) child:
mapped s ->frame_record child ->active_child s child ->captured_frame_packet s child ->
evaluate(refill_call,s)=(None,t) ->locals t=locals s /\active_child t child /\captured_frame_packet t child.
Proof.
intros M Fr Ev Pack Run;destruct(ordinary_call_exit _ _ _ _ _ Run Logic.I)as(vs & b & ls & rt & v & mid & _ & L & Body & _ & ->).
assert(D:FLOOKUP guest_table(strlit "refill_frame_state_gas")=Some([],(function_body guestFn_refill_frame_state_gas,One)))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ (proj1 M) D L)as ->.
split;[reflexivity|exact(refill_child_marks (set_locals ls(dec_clock s)) mid child v M Fr Ev Pack Body)].
Qed.
Lemma halt_call_marks {F}(s t:state 64 F) child err:
mapped s ->frame_record child ->active_child s child ->has_word s(strlit "perr")err ->captured_frame_packet s child ->
evaluate(halt_call,s)=(None,t) ->captured_frame_packet t child.
Proof.
intros M Fr Ev Err Pack Run;destruct(ordinary_call_exit _ _ _ _ _ Run Logic.I)as(vs & b & ls & rt & v & mid & A & L & Body & _ & ->).
assert(D:FLOOKUP guest_table(strlit "frame_halt")=Some([(strlit "err",One)],(function_body guestFn_frame_halt,One)))by(vm_compute;reflexivity).
cbn[extra.OPT_MMAP eval]in A;unfold has_word in Err;rewrite Err in A;injection A as <-.
unfold lookup_code in L;rewrite(proj1 M),D in L;destruct(_ && _)%bool in L;[|discriminate L];injection L as <- <- <-.
lazymatch type of Body with evaluate(_,?en)=_=>eapply(halt_child_marks en mid child err v)end;[exact M|exact Fr|exact Ev|reflexivity|exact Pack|exact Body].
Qed.
Definition restore_parent:=match cleanup_stores with Seq _ (Seq _ (Seq _ (Seq _ q)))=>q|_=>panLang.Skip end.
Theorem cleanup_stores_marks {F}(s t:state 64 F) child msg bank err ret:
mapped s ->frame_record child ->active_child s child ->captured_frame_packet s child ->
has_word s(strlit "msg")msg ->w2n msg+56<=w2n child ->
has_word s(strlit "prep_reservoir")bank ->has_word s(strlit "perr")err ->
evaluate(cleanup_stores,s)=(Some(panSem.Return ret),t) ->captured_frame_packet t child.
Proof.
intros M Fr Ev Pack Msg Gap Bank Err Run.
change(evaluate(Seq(Store(increment(strlit "msg")(n2w 48))(Var Local(strlit "prep_reservoir")))
(Seq(Store(gas_addr(strlit "ev")200)(Const(n2w 0)))(Seq refill_call(Seq halt_call restore_parent))),s)=
(Some(panSem.Return ret),t))in Run.
lazymatch type of Run with evaluate(Seq ?a ?b,?st)=_=>destruct(returning_sequence a b st t ret eq_refl Run)as(u & First & Next)end.
lazymatch type of Next with evaluate(Seq ?a ?b,?st)=_=>destruct(returning_sequence a b st t ret eq_refl Next)as(y & Second & Rest)end.
lazymatch type of Rest with evaluate(Seq ?a ?b,?st)=_=>destruct(returning_sequence a b st t ret eq_refl Rest)as(z & Refill & End)end.
lazymatch type of End with evaluate(Seq ?a ?b,?st)=_=>destruct(returning_sequence a b st t ret eq_refl End)as(last & Halt & Restore)end.
pose proof Fr as(_ & Fit & _);change(w2n child+280<=2965299200)in Fit.
assert(Pu:captured_frame_packet u child).
{ eapply scalar_store_frames_marks;[exact Fr|exact Pack|exact(increment_eval s _ msg (n2w 48) Msg)|exact(Bank:eval s(Var Local(strlit "prep_reservoir"))=Some(ValWord bank))| |exact First].
intros a [->| ->] Eq;apply(f_equal w2n)in Eq;rewrite !frame_slot_offset in Eq by(change(dimword 64)with 18446744073709551616;lia);lia. }
destruct(store_keeps_bindings _ _ _ _ First)as(Lu & Gu),(store_keeps_bindings _ _ _ _ Second)as(Ly & Gy).
assert(Eu:active_child u child)by(unfold active_child;rewrite Gu;exact Ev).
assert(Py:captured_frame_packet y child).
{ eapply scalar_store_frames_marks;[exact Fr|exact Pu|exact(gas_address_eval u _ child 200 Eu)|exact(eq_refl:eval u(Const(n2w 0))=Some(ValWord(n2w 0)))| |exact Second].
intros a H;exact(active_mark_separate child(n2w 0)(n2w 0)a 200 Fr H ltac:(lia)). }
pose proof(mapped_preserved _ _ _ _ First M)as Mu;pose proof(mapped_preserved _ _ _ _ Second Mu)as My.
assert(Ey:active_child y child)by(unfold active_child;rewrite Gy;exact Eu).
destruct(refill_call_marks y z child My Fr Ey Py Refill)as(Lz & Ez & Pz).
assert(Er:has_word z(strlit "perr")err)by(unfold has_word;rewrite Lz,Ly,Lu;exact Err).
pose proof(halt_call_marks z last child err (mapped_preserved _ _ _ _ Refill My) Fr Ez Er Pz Halt)as Final.
assert(Keep:forall a,memory t a=memory last a).
{ intros a.
exact(checked_normal_effect_body restore_parent last a (proj1(mapped_preserved _ _ _ _ Halt(mapped_preserved _ _ _ _ Refill My)))
(fun _=>false)(fun _ _=>false)(fun _=>false) ltac:(intros f vs b ls rt Bad;discriminate Bad)
ltac:(intros p Bad;discriminate Bad) ltac:(intros x e Bad;discriminate Bad) restore_parent eq_refl _ _ _ (reached_root _ _) Restore Logic.I). }
destruct Final as(sp & fp & X & Y & Bound & Al & Safe);exists sp,fp;unfold gas_cell in *;rewrite !Keep;auto.
Qed.
End Qzf52.

Module Qzf53.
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
Import Qz1d0 Qz1dd Qza0 Qzd Qzf Qz137 Qzc7 Qz1e2 Qz3ba Qz86a Qz2c1 Qz171 Qzb Qz1e Qz9d Qz9c Qz96 Qz1e3 Qzd9f Qzd9e Qzde3 Qz9f6 Qz9f5 Qz9f4.
Open Scope N_scope.
Import Parameters.
Import Qz15 Qz1d9 Qzf50 Qze16 Qz281 Qz8a Qz202 Qz348 Qz3bb Qze91 Qz340 Qzf51 Qzf52 Qz26 Qz7ca Qz7ad Qz2ef Qz9eb Qzaf Qz25e Qz1e.
Import lemmas.
Local Opaque evaluate guest_table.
Lemma unchanged_restore {F}(s t:state 64 F)ret:
FLOOKUP(locals s)(strlit "snap")=FLOOKUP(globals s)(strlit "journal_n") ->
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
rewrite <-Sync,L in Q;injection Q as <-;lia. }
destruct(eval s journal_guard)as[[[w]| |]|]eqn:G in Run;try discriminate Run.
rewrite(Never w G)in Run;change(evaluate(panLang.Return(Const(n2w 0)),s)=(Some(panSem.Return ret),t))in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body eval]in Run;destruct(_<=?_)in Run;[now injection Run|discriminate Run].
Qed.
Lemma unchanged_journal_call {F}(s t:state 64 F):
code s=guest_table ->snapshot_matches s ->evaluate(journal_call,s)=(None,t) ->
state_frame t=state_frame s /\locals t=locals s.
Proof.
intros C Sync Call;destruct(ordinary_call_exit _ _ _ _ _ Call Logic.I)as(vs & b & ls & rt & rv & z & Args & L & Body & _ & ->).
cbn[extra.OPT_MMAP eval]in Args;destruct(FLOOKUP(locals s)(strlit "prep_snapshot"))as[val|]eqn:V in Args;[injection Args as <-|discriminate Args].
assert(Fn:FLOOKUP guest_table(strlit "state_restore")=Some([(strlit "snap",One)],(restore_body,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite C,Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Body with evaluate(_,?en)=_=>assert(Same:z=empty_locals en)by(apply(unchanged_restore en z rv);[change(Some val=FLOOKUP(globals s)(strlit "journal_n"));unfold snapshot_matches in Sync;rewrite <-Sync;exact(eq_sym V)|exact Body])end.
subst z;split;reflexivity.
Qed.
Theorem matched_handler_marks {F}(start h t:state 64 F) lower child:
mapped start ->base_addr start=n2w sourceBase ->
unpaired_releases_from Qz15.entry_call start(lower+1) ->saved_pair_words Qz15.entry_call start(lower+1) ->
reached Qz15.entry_call start prep_handler h ->opened_child_layout h child ->captured_frame_packet h child ->
snapshot_matches h ->evaluate(prep_handler,h)=(Some(panSem.Return(ValWord child)),t) ->lower<=clock t ->captured_frame_packet t child.
Proof.
intros M Base Prior Saved At Layout Packet Sync Run Time;pose proof(path_code _ _ (proj1 M) _ _ At)as C.
destruct(handler_message_region start h lower M Base Prior Saved At ltac:(pose proof(evaluate_clock _ _ _ _ Run);lia))as(msg & bank & Msg & Ext & Bank).
destruct(returning_handler_error_word h t _ Run)as(err & Err).
destruct(returning_handler_cleanup h t _ Run)as(Site & End);rewrite(proj2 cleanup_order)in Site,End.
destruct(returning_sequence journal_call cleanup_stores h t _ eq_refl End)as(u & Call & Rest).
destruct(unchanged_journal_call h u C Sync Call)as(Frame & Local).
assert(U:reached prep_handler h cleanup_stores u)by(eapply reached_child;[exact Site|apply seq_right_run;exact Call]).
apply(cleanup_stores_marks u t child msg bank err (ValWord child) (path_mapped _ _ _ _ M (reached_trans _ _ _ _ _ _ At U))(proj1 Layout)).
- change(active_child(state_frame u)child);rewrite Frame;exact(proj1(proj2 Layout)).
- change(captured_frame_packet(state_frame u)child);rewrite Frame;exact Packet.
- unfold has_word;rewrite Local;exact Msg.
- destruct Layout as((Floor & _) & _);lia.
- unfold has_word;rewrite Local;exact Bank.
- unfold has_word;rewrite Local;exact Err.
- exact Rest.
Qed.
End Qzf53.

Module Qzf54.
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
Import Qz1d0 Qz1dd Qza0 Qzd Qzf Qz137 Qzc7 Qz1e2 Qz3ba Qz86a Qz2c1 Qz171 Qzb Qz1e Qz9d Qz9c Qz96 Qz1e3 Qzd9f Qzd9e Qzde3 Qz9f6 Qz9f5 Qz9f4.
Open Scope N_scope.
Import Parameters.
Import Qz15 Qz1d9 Qzf50 Qze16 Qz281 Qz8a Qz202 Qz348 Qz3bb Qze91 Qz340 Qzf51 Qzf52 Qz26 Qz7ca Qz7ad Qz2ef Qz9eb Qzaf Qz25e Qz1e.
Import lemmas.
Local Opaque evaluate guest_table.
Import Qzf53 Qzf4f Qz47d Qzb0 Qz99 Qzc4.
Lemma matched_restore_argument {F}(s t:state 64 F) arg w:
code s=guest_table ->eval s arg=Some(ValWord w) ->FLOOKUP(globals s)(strlit "journal_n")=Some(ValWord w) ->
evaluate(Call(Some(None,None))(strlit "state_restore")[arg],s)=(None,t) ->state_frame t=state_frame s.
Proof.
intros C A Size Call;destruct(ordinary_call_exit _ _ _ _ _ Call Logic.I)as(vs & b & ls & rt & rv & z & Args & L & Body & _ & ->).
cbn[extra.OPT_MMAP]in Args;rewrite A in Args;injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "state_restore")=Some([(strlit "snap",One)],(restore_body,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite C,Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Body with evaluate(_,?en)=_=>assert(Same:z=empty_locals en)by(apply(unchanged_restore en z rv);[exact(eq_sym Size)|exact Body])end.
subst z;reflexivity.
Qed.
Lemma matched_epilogue_state {F}(s t:state 64 F)w:
code s=guest_table ->eval s(gas_load(strlit "cur_cont")24)=Some(ValWord w) ->FLOOKUP(globals s)(strlit "journal_n")=Some(ValWord w) ->
evaluate(Qz47d.epilogue_call,s)=(None,t) ->state_frame t=state_frame s.
Proof.
intros C A Size Run;destruct(ordinary_call_exit _ _ _ _ _ Run Logic.I)as(vs & b & ls & rt & rv & z & [= <-] & L & Body & _ & ->).
assert(Fn:FLOOKUP guest_table(strlit "frame_epilogue")=Some([],(function_body guestFn_frame_epilogue,One)))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ C Fn L)as ->.
set(en:=set_locals ls(dec_clock s))in *.
cbv[function_body guestFn_frame_epilogue body]in Body.
lazymatch type of Body with evaluate(Seq ?p _,_)=_=>destruct(seq_return_after _ _ _ _ _ (fun x y v H=>falls_through_sound p eq_refl x y _ H) Body)as(mid & Choose & End)end.
assert(Same:state_frame mid=state_frame en).
{ rewrite evaluate_eqn in Choose;cbn[evaluate_body]in Choose;destruct(eval en _)as[[[flag]| |]|]in Choose;try discriminate Choose.
destruct(negb _)in Choose.
- exact(matched_restore_argument en mid (gas_load(strlit "cur_cont")24) w C A Size Choose).
- rewrite evaluate_eqn in Choose;injection Choose as <-;reflexivity. }
rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;destruct(_<=?_)in End;try discriminate End;injection End as _ <-;exact Same.
Qed.
End Qzf54.

Module Qzf55.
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
Definition live_driver_tables {F}(s:state 64 F) bs pl rows n bo arr tx log builder msg fence first:=
exists ev rec,frame_record ev /\scratchStart<=w2n rec /\w2n rec+104<=w2n ev /\stack_tables_state s ev rec bs pl rows n bo arr tx log builder msg fence first.
End Qzf55.

Module Qzf56.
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
Import Qz47e Qz47d Qzf54 Qzf4f Qz1e3 Qz47c Qz280 Qz22 Qz474 Qz275 Qz47b Qz2de Qzf55 Qzc4.


Definition unmodified_root {F}(a:state 64 F):=
eval a kind_test=Some(ValWord(n2w 1)) /\
(eval a(gas_load(strlit "ev")160)=Some(ValWord(n2w 0)) \/ exists w,eval a(gas_load(strlit "cur_cont")24)=Some(ValWord w) /\FLOOKUP(globals a)(strlit "journal_n")=Some(ValWord w)).
End Qzf56.

Module Qzf57.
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
Definition root_driver_memory {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first root:=
exists account storage,linked_driver_memory s bs pl rows n bo arr tx log builder msg fence first root account storage.


Lemma root_driver_memory_frame {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first root:
state_frame t=state_frame s ->root_driver_memory s bs pl rows n bo arr tx log builder msg fence first root ->
root_driver_memory t bs pl rows n bo arr tx log builder msg fence first root.
Proof.
intros E(a & b & G);exists a,b;apply(linked_driver_same_data s t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _);[change(memory_globals(state_frame t)=memory_globals(state_frame s));now rewrite E|exact(f_equal (@memaddrs _ _)E)|exact(f_equal (@be _ _)E)|exact G].
Qed.
End Qzf57.

Module Qzf58.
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
Inductive driver_prefix {F}(s:state 64 F):state 64 F ->Prop:=
| prefix_entry:driver_prefix s (initial_frames s)
| prefix_next x y:driver_prefix s x -> enters_loop frame_guard x=true ->
evaluate(frame_iteration,dec_clock x)=(None,y) ->driver_prefix s y.
End Qzf58.

Module Qzf59.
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
Definition marked_guest_parents mark:=guest_sites(immediate_mark mark) Qz15.entry_call.
Lemma concrete_parent {F} mark (start s t:state 64 F)p q:
forallb(declaration_origin mark (@no_origin funname))(functions guestAst)=true ->
code start=guest_table ->reached Qz15.entry_call start p s ->child_run p s q t ->mark q=true ->List.In p(marked_guest_parents mark).
Proof.
intros Closed C At Edge On;apply(reached_selected _ _ _ _ _ C At).
pose proof(path_code _ _ C _ _ At)as Cs;destruct Edge;cbn[immediate_mark];try exact On;try solve[rewrite On;reflexivity|rewrite On;apply orb_true_r].
- destruct(negb _)in On;rewrite On;[reflexivity|apply orb_true_r].
- discriminate(marked_call_origin _ _ Closed _ _ _ _ _ _ Cs H On).
- discriminate(marked_call_origin _ _ Closed _ _ _ _ _ _ Cs H On).
Qed.
Definition loop_header(p:prog 64):=match p with While(Cmp asm.NotEqual(Var Local k)(Const _))(Dec d _ _ _)=>bool_decide(k=strlit "go") &&bool_decide(d=strlit "done")|_=>false end.
Definition driver_sequence:=match driver with Dec _ _ _ q=>q|_=>panLang.Skip end.
Definition sequence_header(p:prog 64):=match p with Seq a _=>loop_header a|_=>false end.
Example loop_parents:marked_guest_parents loop_header=[driver_sequence;frame_loop].
Proof. vm_compute;reflexivity. Qed.
Example sequence_parents:marked_guest_parents sequence_header=[driver].
Proof. vm_compute;reflexivity. Qed.
Example internal_driver_sites:
forallb(declaration_origin loop_header (@no_origin funname))(functions guestAst)=true /\forallb(declaration_origin sequence_header (@no_origin funname))(functions guestAst)=true.
Proof. vm_compute;auto. Qed.
Lemma next_driver_prefix {F} head(s t:state 64 F):driver_prefix head s ->child_run frame_loop s frame_loop t ->driver_prefix head t.
Proof.
intros Prefix Edge;inversion Edge;subst.
assert(On:enters_loop frame_guard s=true).
{ unfold enters_loop;rewrite H1;cbn[ValWord];destruct(bool_decide(w=n2w 0))eqn:Z;[apply bool_decide_spec in Z;contradiction|].
destruct(clock s=?0)eqn:K;[apply N.eqb_eq in K;contradiction|reflexivity]. }
destruct H6 as[->| ->];[exact(prefix_next head s t Prefix On H4)|pose proof(frame_iteration_flow _ _ _ H4)as Bad;contradiction].
Qed.
Theorem reached_frame_prefix {F}(start x:state 64 F):
code start=guest_table ->reached Qz15.entry_call start frame_loop x ->
exists head,reached Qz15.entry_call start driver head /\driver_prefix head x.
Proof.
intros C At;assert(All:forall p s,reached Qz15.entry_call start p s ->
(p=driver_sequence ->exists head,reached Qz15.entry_call start driver head /\s=initial_frames head) /\
(p=frame_loop ->exists head,reached Qz15.entry_call start driver head /\driver_prefix head s)).
{ intros p s Path;induction Path as[|p s q t Here IH Edge];[split;discriminate|split;intros ->].
- pose proof(concrete_parent sequence_header start s t p driver_sequence (proj2 internal_driver_sites) C Here Edge eq_refl)as P;rewrite sequence_parents in P;destruct P as[<-|[]].
exists s;split;[exact Here|];inversion Edge;subst;change(Some(ValWord(n2w 1))=Some val)in H5;injection H5 as <-;reflexivity.
- pose proof(concrete_parent loop_header start s t p frame_loop (proj1 internal_driver_sites) C Here Edge eq_refl)as P;rewrite loop_parents in P;destruct P as[<-|[<-|[]]].
+ destruct(seq_child_cases _ _ _ _ _ Edge)as[(_ & ->)|(Bad & _)];[|discriminate Bad].
destruct(proj1 IH eq_refl)as(head & H & ->);exists head;split;[exact H|constructor].
+ destruct(proj2 IH eq_refl)as(head & H & Seen);exists head;split;[exact H|exact(next_driver_prefix head s t Seen Edge)]. }
exact(proj2(All _ _ At)eq_refl).
Qed.
End Qzf59.

Module Qzf5a.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzf Qzd Qz1d0 Qz1dd Qz248 Qz30f Qz310 Qz312 Qz2c4 Qz33e Qz15 Qz1e2 Qza1.
Open Scope N_scope.
Import asm.
Import panLang.
Import Qz33f Qz340 Qzc4 Qz1dd Qzb.
Import Qz341 Qz342 Qz2e4 Qz1d6 Qz1d5 Qz1d1 Qza1.
Import Qz34d Qz34f Qz1d4 Qz1db.
Import Qza0 Qz350 Qzf11 Qzf2b Qze73.
Definition rollback_name:=strlit "rollback_child_access".
Definition rollback_site:prog 64:=Call(Some(None,None))rollback_name[Var Local(strlit "child")].
Definition rollback_header(p:prog 64):= match p with
|Seq(Call _ f _) (Seq(Call _ g _)(panLang.Return _))=> bool_decide(f=strlit "htab_truncate") &&bool_decide(g=strlit "htab_truncate")
|_=>false end.
Example rollback_origins:
origins_checked rollback_header no_origin (message_named rollback_name) /\
excludes_site(disallowed_parent rollback_header no_origin)(fun _=>true) Qz15.entry_call=true /\
route_sites rollback_name=[rollback_site;rollback_site].
Proof. vm_compute;repeat split;reflexivity. Qed.
Example rollback_decl:FLOOKUP guest_table rollback_name=Some([(strlit "child",One)],(function_body guestFn_rollback_child_access,One)).
Proof. vm_compute;reflexivity. Qed.
Local Opaque guest_table guestAst.
Theorem rollback_operand_origin {F}(start en:state 64 F) child:
code start=guest_table ->reached Qz15.entry_call start(function_body guestFn_rollback_child_access)en ->has_word en(strlit "child")child ->
exists s,reached Qz15.entry_call start rollback_site s /\has_word s(strlit "child")child /\state_frame en=state_frame s.
Proof.
intros C At Ch;destruct rollback_origins as((D & P) & Initial & Only).
destruct(reached_incoming _ _ _ D P Qz15.entry_call start en _ C Initial eq_refl At eq_refl)as(p & s & Visit & Edge & [Bad|(fn & xs & ls & sh & Name & Here & Enter & ->)]);[discriminate Bad|].
unfold message_named in Name;apply bool_decide_spec in Name;subst fn.
assert(Marked:invokes_name rollback_name p=true)by(destruct p;cbn[calls_here]in Here;try contradiction;destruct Here as[-> _];cbn[invokes_name];apply bool_decide_spec;reflexivity).
pose proof(reached_selected _ _ _ _ _ C Visit Marked)as Member;change(List.In p(route_sites rollback_name))in Member;rewrite Only in Member;destruct Member as[<-|[<-|[]]]. all:try clear Edge.
all:destruct Here as(_ & <-);destruct Enter as(vs & Args & Look & Tick);cbn[rollback_site extra.OPT_MMAP eval]in Args;destruct(FLOOKUP(locals s)(strlit "child"))as[v|]eqn:V in Args;[injection Args as <-|discriminate Args].
all:unfold lookup_code in Look;rewrite(path_code _ _ C _ _ Visit),rollback_decl in Look;destruct(_ && _)%bool in Look;[injection Look as <- <-|discriminate Look];unfold has_word in Ch;change(Some v=Some(ValWord child))in Ch;injection Ch as ->;exists s;auto.
Qed.
Theorem rollback_sites_supply_rows {F}(start:state 64 F):
code start=guest_table ->(forall s child,reached Qz15.entry_call start rollback_site s ->has_word s(strlit "child")child ->
exists hp a b,w2n child+280<=dimword 64 /\child_access_rows s hp child a b) ->separated_rollback_entry_rows start.
Proof.
intros C H;apply reached_child_rows_supply_entries;intros en child At Ch;destruct(rollback_operand_origin start en child C At Ch)as(s & Here & Word & E).
destruct(H s child Here Word)as(hp & a & b & Room & Rows);exists hp,a,b;split;[exact Room|exact(child_access_rows_frame s en hp child a b E Rows)].
Qed.
End Qzf5a.

Module Qzf5b.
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
Definition frame_iteration_header(p:prog 64):=match p with Dec k One (Const _)(Seq(If _ (Assign Local d _) _) _)=>bool_decide(k=strlit "done") &&bool_decide(d=strlit "done")|_=>false end.
Example iteration_parent:
marked_guest_parents frame_iteration_header=[frame_loop] /\forallb(declaration_origin frame_iteration_header (@no_origin funname))(functions guestAst)=true.
Proof. vm_compute;auto. Qed.
Theorem reached_iteration_prefix {F}(start x:state 64 F):
code start=guest_table ->reached Qz15.entry_call start frame_iteration x ->
exists head pre,reached Qz15.entry_call start driver head /\driver_prefix head pre /\enters_loop frame_guard pre=true /\x=dec_clock pre.
Proof.
intros C At;inversion At as[|p s q u Here Edge];subst.
pose proof(concrete_parent frame_iteration_header start s x p frame_iteration (proj2 iteration_parent) C Here Edge eq_refl)as P;rewrite(proj1 iteration_parent)in P;destruct P as[<-|[]].
destruct(reached_frame_prefix start s C Here)as(head & Begin & Prefix);inversion Edge;subst.
exists head,s;split;[exact Begin|split;[exact Prefix|split;[|reflexivity]]].
unfold enters_loop;match goal with G:eval s frame_guard=Some(ValWord ?w), NZ:?w<>_,Cl:clock s<>_ |- _=>rewrite G;cbn[ValWord];destruct(bool_decide(w=n2w 0))eqn:Z;[apply bool_decide_spec in Z;contradiction|destruct(clock s=?0)eqn:Time;[apply N.eqb_eq in Time;contradiction|reflexivity]]end.
Qed.
End Qzf5b.

Module Qzf5c.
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
Definition finish_invocation:prog 64:=Call(Some(None,Some(strlit "EvmErr",(strlit "err2",Call(Some(None,None))(strlit "frame_exception")[Var Local(strlit "err2")]))))(strlit "finish_child")[].
Definition finish_edges:=[declaration_tail;seq_second;conditional_yes;seq_second;seq_second;conditional_no;declaration_tail].
Example finish_invocation_route:unique_route finish_edges (invokes_name(strlit "finish_child")) frame_iteration finish_invocation.
Proof. vm_compute;repeat split;reflexivity. Qed.
Definition concrete_finish_header(p:prog 64):=match p with Dec r One(Var Global c)(Dec ch One(Var Global e)_)=>bool_decide(r=strlit "rec") &&bool_decide(c=strlit "cur_cont") &&bool_decide(ch=strlit "child") &&bool_decide(e=strlit "ev")|_=>false end.
Example concrete_finish_calls:origins_checked concrete_finish_header no_origin (message_named(strlit "finish_child")) /\
excludes_site(disallowed_parent concrete_finish_header no_origin)(fun _=>true)Qz15.entry_call=true /\route_sites(strlit "finish_child")=[finish_invocation].
Proof. vm_compute;repeat split;reflexivity. Qed.
Local Opaque guestAst guest_table.
Theorem finish_iteration_origin {F}(start fin:state 64 F):
code start=guest_table ->reached Qz15.entry_call start Qz33d.finish_body fin ->
exists head pre site,reached Qz15.entry_call start driver head /\driver_prefix head pre /\enters_loop frame_guard pre=true /\
follows_route finish_edges frame_iteration (dec_clock pre) finish_invocation site /\child_run finish_invocation site Qz33d.finish_body fin /\state_frame fin=state_frame site.
Proof.
intros C At;destruct concrete_finish_calls as((D & P) & Initial & Only).
destruct(reached_incoming _ _ _ D P Qz15.entry_call start fin _ C Initial eq_refl At eq_refl)as(p & site & Visit & Edge & [Bad|(fn & xs & ls & sh & Name & Here & Enter & ->)]);[discriminate Bad|].
unfold message_named in Name;apply bool_decide_spec in Name;subst fn.
assert(Marked:invokes_name(strlit "finish_child")p=true)by(destruct p;cbn[calls_here]in Here;try contradiction;destruct Here as[-> _];cbn[invokes_name];apply bool_decide_spec;reflexivity).
pose proof(reached_selected (invokes_name(strlit "finish_child")) Qz15.entry_call start site p C Visit Marked)as Member.
change(List.In p(route_sites(strlit "finish_child")))in Member.
rewrite Only in Member.
destruct Member as[<-|[]].
destruct(recover_route _ _ _ _ start site finish_invocation_route C Visit)as(iter & Hit & Follow).
destruct(reached_iteration_prefix start iter C Hit)as(head & pre & Begin & Prefix & On & ->).
exists head,pre,site;auto 9.
Qed.
End Qzf5c.

Module Qzf5d.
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
Import Qz316 Qz15.
Import Qz336 Qz337 Qz338.
Import Qz339 Qz30f Qz313.
Import Qz33b Qz82 Qz8a Qz12c.
Import Qz33c Qz1d6 Qz1e2.
Import Qz33d Qzc4.
Import Qz248.
Section enclosing.
Variable mark:prog 64->bool.
Variable owner:funname.
Variable body:prog 64.
Variable ps:list(varname*shape).
Variable sh:shape.
Definition outside_owner:=excludes_site mark (fun _=>true).
Definition owner_check(d:funname*(list(varname*shape)*(prog 64*shape))):=bool_decide(fst d=owner)||excluded_entry mark (fun _=>true) d.
Hypothesis checked:forallb owner_check(functions guestAst)=true.
Hypothesis decl:FLOOKUP guest_table owner=Some(ps,(body,sh)).
Lemma owner_table_entry fs f params b rt:FLOOKUP(FUPDATE_LIST FEMPTY fs)f=Some(params,(b,rt)) ->forallb owner_check fs=true ->
f<>owner ->outside_owner b=true.
Proof.
intros L T N;rewrite FLOOKUP_FUPDATE_LIST in L;destruct(ALOOKUP _ _) as [v|] eqn:V;[|discriminate L];injection L as ->.
apply ALOOKUP_In in V;apply List.in_rev in V;rewrite forallb_forall in T;specialize(T _ V).
unfold owner_check,excluded_entry in T;cbn [fst snd] in T;destruct(bool_decide _) eqn:B;[apply bool_decide_spec in B;contradiction|exact T].
Qed.
Local Opaque guestAst.
Lemma enter_owner_or_outside {F}(s:state 64 F) f args b ls rt:code s=guest_table ->Qz1d0.entry_call s f args b ls rt ->outside_owner b=true \/b=body.
Proof.
intros C (vs & _ & L & _);destruct(decide(f=owner)) as [->|N];[right;exact(mapped_body _ _ _ _ _ _ _ _ _ C decl L)|left].
unfold lookup_code in L;rewrite C in L;destruct(FLOOKUP guest_table f) as [[params [q ret]]|] eqn:D;[|discriminate L];destruct(_ && _)%bool in L;[injection L as <- _ _|discriminate L].
exact(owner_table_entry _ _ _ _ _ D checked N).
Qed.
Lemma owner_step {F} p (s:state 64 F) q u:code s=guest_table ->child_run p s q u ->outside_owner p=true ->outside_owner q=true \/q=body.
Proof.
intros C Step;destruct Step;unfold outside_owner;cbn [excludes_site];intros Q;try solve[left;exact Q];apply andb_true_iff in Q as [_ Q];try solve[left;exact Q].
- apply andb_true_iff in Q;tauto.
- apply andb_true_iff in Q;tauto.
- apply andb_true_iff in Q;destruct(negb _);tauto.
- apply(enter_owner_or_outside _ _ _ _ _ _ C H).
- apply(enter_owner_or_outside _ _ _ _ _ _ C H).
Qed.
Theorem enclosing_origin {F} root(start s:state 64 F)p:
code start=guest_table ->outside_owner root=true ->reached root start p s ->mark p=true ->
exists en,reached root start body en /\reached body en p s.
Proof.
intros C Init R Mark;assert(All:forall q u,reached root start q u ->outside_owner q=true \/exists en,reached root start body en /\reached body en q u).
{ intros q u Site;induction Site;[now left|].
destruct IHSite as[Safe|(en & At & Within)].
- destruct(owner_step _ _ _ _ (path_code _ _ C _ _ Site) H Safe)as[S| ->];[now left|right;eexists;split;[eapply reached_child;eassumption|apply reached_root]].
- right;exists en;split;[exact At|eapply reached_child;eassumption]. }
destruct(All _ _ R)as[Bad|Ok];[|exact Ok]. unfold outside_owner in Bad;destruct p;cbn[excludes_site]in Bad;rewrite Mark in Bad;discriminate.
Qed.
End enclosing.
End Qzf5d.

Module Qzf5e.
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
Import Qz18f.
Definition register_parent mark key(p:prog 64):=match p with
|Seq _ b=>negb(mark b)|If _ _ _=>true|Dec k _ _ _=>negb(bool_decide(k=key))|_=>false end.
Lemma register_edge {F} mark key p q(s t:state 64 F):
child_run p s q t ->mark q=true ->register_parent mark key p=true ->
state_frame t=state_frame s /\FLOOKUP(locals t)key=FLOOKUP(locals s)key.
Proof.
intros Edge;destruct Edge;cbn[register_parent];intros On Ok;try discriminate Ok;try solve[split;reflexivity].
- split;[reflexivity|];cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide(x=key))as[E|E];[assert(B:bool_decide(x=key)=true)by(now apply bool_decide_spec);rewrite B in Ok;discriminate|reflexivity].
- rewrite On in Ok;discriminate.
Qed.
Fixpoint closed_register_path(n:nat)mark key goal:Prop:=match n with
|O=>guest_sites mark Qz15.entry_call=[goal]
|S rest=>mark Qz15.entry_call=false /\forallb(declaration_origin mark (@no_origin funname))(functions guestAst)=true /\forallb(register_parent mark key)(marked_guest_parents mark)=true /\closed_register_path rest(immediate_mark mark)key goal end.
Theorem register_path_origin {F} n mark key goal(start:state 64 F):closed_register_path n mark key goal ->code start=guest_table ->
forall q t,reached Qz15.entry_call start q t ->mark q=true ->
exists en,reached Qz15.entry_call start goal en /\reached goal en q t /\state_frame t=state_frame en /\FLOOKUP(locals t)key=FLOOKUP(locals en)key.
Proof.
revert mark;induction n as[|n IH];intros mark Checks C q t At On.
- pose proof(reached_selected mark Qz15.entry_call start t q C At On)as Hit;change(guest_sites mark Qz15.entry_call=[goal])in Checks;rewrite Checks in Hit;destruct Hit as[<-|[]];exists t;split;[exact At|split;[apply reached_root|auto]].
- destruct Checks as(Off & Decl & Safe & Next);inversion At as[|p s q0 t0 Here Edge];subst;[congruence|].
pose proof(concrete_parent mark start s t p q Decl C Here Edge On)as Member.
apply forallb_forall with(x:=p)in Safe;[|exact Member].
assert(Up:immediate_mark mark p=true).
{ clear - On Edge C Here Decl;pose proof(path_code _ _ C _ _ Here)as Cs;destruct Edge;cbn[immediate_mark];try exact On;try solve[rewrite On;reflexivity|rewrite On;apply orb_true_r].
- destruct(negb _)in On;rewrite On;[reflexivity|apply orb_true_r].
- discriminate(marked_call_origin _ _ Decl _ _ _ _ _ _ Cs H On).
- discriminate(marked_call_origin _ _ Decl _ _ _ _ _ _ Cs H On). }
destruct(IH _ Next C _ _ Here Up)as(en & First & Path & Frame & Word);destruct(register_edge mark key p q s t Edge On Safe)as(E & W).
exists en;split;[exact First|split;[eapply reached_child;eassumption|split;congruence]].
Qed.
Example rollback_register_path:closed_register_path 5 (invokes_name rollback_name)(strlit "child")finish_dispatch.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem rollback_dispatch_origin {F}(start s:state 64 F)child:
code start=guest_table ->reached Qz15.entry_call start rollback_site s ->has_word s(strlit "child")child ->
exists d,reached Qz15.entry_call start finish_dispatch d /\reached finish_dispatch d rollback_site s /\state_frame s=state_frame d /\has_word d(strlit "child")child.
Proof.
intros C At W;destruct(register_path_origin 5 _ _ _ start rollback_register_path C _ _ At eq_refl)as(d & Hit & Path & Eq & R).
exists d;split;[exact Hit|split;[exact Path|split;[exact Eq|unfold has_word in *;now rewrite <-R]]].
Qed.
End Qzf5e.

Module Qzf5f.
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
Import Qz18f.
Import Qz477 Qz37d Qzf5e.
Definition dispatch_finish_mark(p:prog 64):=match p with Seq(If(Cmp asm.Equal(Var Local k)(Const w))(Dec h _ _ _)_)_=>bool_decide(k=strlit "kind") &&bool_decide(w=n2w 2) &&bool_decide(h=strlit "empty")|_=>false end.
Definition dispatch_finish_edges:=List.repeat declaration_tail 11 ++ [seq_second;seq_second;seq_second].
Example dispatch_finish_route:unique_route dispatch_finish_edges dispatch_finish_mark Qz33d.finish_body finish_dispatch.
Proof. vm_compute;repeat split;reflexivity. Qed.
Fixpoint protected_declarations(n:nat)key(p:prog 64):=match n with O=>true|S m=>match p with Dec k _ _ q=>negb(bool_decide(k=key)) &&protected_declarations m key q|_=>false end end.
Lemma strip_protected_declarations {F} n key rest p (s:state 64 F)q last:
protected_declarations n key p=true ->follows_route(List.repeat declaration_tail n++rest)p s q last ->
exists en,reached p s(drop_declarations n p)en /\state_frame en=state_frame s /\FLOOKUP(locals en)key=FLOOKUP(locals s)key /\follows_route rest(drop_declarations n p)en q last.
Proof.
revert p s;induction n as[|n IH];intros p s Check Path;[exists s;destruct p;split;try apply reached_root;auto|].
destruct p;cbn[protected_declarations]in Check;try discriminate Check;apply andb_true_iff in Check as(Other & Tail).
destruct Path as(b & u & [= <-] & Edge & R);destruct(IH _ u Tail R)as(en & Visit & Frame & Word & Follow).
destruct(register_edge (fun _=>true) key _ _ s u Edge eq_refl Other)as(E & W).
exists en;split;[eapply reached_trans;[eapply reached_child;[apply reached_root|exact Edge]|exact Visit]|split;[congruence|split;[congruence|exact Follow]]].
Qed.
Lemma global_assignment_data {F} k e(s t:state 64 F):evaluate(Assign Global k e,s)=(None,t) ->
memory t=memory s /\memaddrs t=memaddrs s /\be t=be s /\locals t=locals s.
Proof.
rewrite evaluate_eqn;cbn[evaluate_body];destruct(eval s e);[|discriminate];destruct(is_valid_value _ _ _ _);[|discriminate];intro E;injection E as <-;repeat split;reflexivity.
Qed.
Theorem reached_finish_dispatch_data {F}(start d:state 64 F):
code start=guest_table ->reached Qz15.entry_call start finish_dispatch d ->
exists fin ready mid,reached Qz15.entry_call start Qz33d.finish_body fin /\reached Qz33d.finish_body fin creation_finish_prefix ready /\state_frame ready=state_frame fin /\
FLOOKUP(locals ready)(strlit "child")=FLOOKUP(globals fin)(strlit "ev") /\evaluate(creation_finish_prefix,ready)=(None,mid) /\
memory d=memory mid /\memaddrs d=memaddrs mid /\be d=be mid /\FLOOKUP(locals d)(strlit "child")=FLOOKUP(locals mid)(strlit "child").
Proof.
intros C At;destruct(recover_route _ _ _ _ start d dispatch_finish_route C At)as(fin & Hit & q1 & s1 & [= <-] & E1 & q2 & s2 & [= <-] & E2 & Path).
destruct(strip_protected_declarations 9 (strlit "child") [seq_second;seq_second;seq_second] (drop_declarations 2 Qz33d.finish_body) s2 _ d eq_refl Path)as(ready & Decls & Fm & L &
q3 & mid & [= <-] & E3 & q4 & p & [= <-] & E4 & q5 & end_ & [= <-] & E5 & _ & ->).
destruct(seq_child_cases _ _ _ _ _ E3)as[(Bad & _)|(_ & Run)];[discriminate Bad|].
destruct(seq_child_cases _ _ _ _ _ E4)as[(Bad & _)|(_ & Set1)];[discriminate Bad|].
destruct(seq_child_cases _ _ _ _ _ E5)as[(Bad & _)|(_ & Set2)];[discriminate Bad|].
exists fin,ready,mid;split;[exact Hit|split].
{ eapply reached_child;[|apply seq_left_run];eapply reached_trans;[|exact Decls];eapply reached_child;[eapply reached_child;[apply reached_root|exact E1]|exact E2]. }
inversion E1;subst;inversion E2;subst;split;[exact Fm|split].
- rewrite L;cbn[locals set_var set_locals];rewrite FLOOKUP_UPDATE;destruct(decide(strlit "child"=strlit "child"));[|congruence].
match goal with H:eval _ (Var Global (strlit "ev"))=Some ?v |- _=>change(FLOOKUP(globals fin)(strlit "ev")=Some v)in H;exact(eq_sym H)end.
- split;[exact Run|].
destruct(global_assignment_data _ _ _ _ Set1)as(M1 & D1 & B1 & L1);destruct(global_assignment_data _ _ _ _ Set2)as(M2 & D2 & B2 & L2);rewrite M2,M1,D2,D1,B2,B1,L2,L1;auto.
Qed.
End Qzf5f.

Module Qzf60.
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
Import Qzf5f Qzf5e Qz477 Qz314 Qze32 Qz18f.
Lemma rollback_rows_same_heap {F}(s t:state 64 F)hp child a b:memory t=memory s ->memaddrs t=memaddrs s ->be t=be s ->
child_access_rows s hp child a b ->child_access_rows t hp child a b.
Proof.
intros Mem Dom Byte(P & Q & W & V & Ra & Rb & Sep);unfold child_access_rows;rewrite Mem;exact(conj P(conj Q(conj W(conj V(conj(truncate_row_data s t hp a Mem Dom Byte Ra)(conj(truncate_row_data s t hp b Mem Dom Byte Rb)Sep)))))).
Qed.
Theorem reached_rollback_prefix_data {F}(start s:state 64 F)child:
code start=guest_table ->reached Qz15.entry_call start rollback_site s ->has_word s(strlit "child")child ->
exists head pre site fin ready mid,reached Qz15.entry_call start driver head /\driver_prefix head pre /\enters_loop frame_guard pre=true /\
follows_route finish_edges frame_iteration(dec_clock pre)finish_invocation site /\state_frame fin=state_frame site /\
reached Qz15.entry_call start Qz33d.finish_body fin /\active_child fin child /\
reached Qz33d.finish_body fin creation_finish_prefix ready /\state_frame ready=state_frame fin /\has_word ready(strlit "child")child /\
evaluate(creation_finish_prefix,ready)=(None,mid) /\memory s=memory mid /\memaddrs s=memaddrs mid /\be s=be mid.
Proof.
intros C Hit W;destruct(rollback_dispatch_origin start s child C Hit W)as(d & D & Path & Eq & Ch).
destruct(reached_finish_dispatch_data start d C D)as(fin & ready & mid & Within & Stage & Frame & Local & Run & Mem & Dom & Byte & Bound).
destruct(finish_iteration_origin start fin C Within)as(head & pre & site & Start & Prefix & On & Route & Edge & Fs).
assert(Keep:=frame_slot_sound(strlit "child")creation_finish_prefix eq_refl _ _ _ Run Logic.I).
unfold has_word in Ch;rewrite Bound,Keep in Ch;exists head,pre,site,fin,ready,mid.
split;[exact Start|split;[exact Prefix|split;[exact On|split;[exact Route|split;[exact Fs|split;[exact Within|]]]]]].
split;[unfold active_child;now rewrite <-Local|split;[exact Stage|split;[exact Frame|split;[exact Ch|split;[exact Run|]]]]].
change(memory(state_frame s)=memory mid /\memaddrs(state_frame s)=memaddrs mid /\be(state_frame s)=be mid);rewrite Eq;auto.
Qed.
End Qzf60.

Module Qzf61.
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
Theorem finish_route_epilogue {F}(iter site:state 64 F):
code iter=guest_table ->follows_route finish_edges frame_iteration iter finish_invocation site ->
exists mid ep,evaluate(frame_step_select,before_selection iter)=(None,mid) /\state_frame mid=state_frame iter /\evaluate(Qz47d.epilogue_call,mid)=(None,ep) /\state_frame site=state_frame ep.
Proof.
intros Code(q1 & s1 & [= <-] & E1 & q2 & mid & [= <-] & E2 & q3 & s3 & [= <-] & E3 & q4 & s4 & [= <-] & E4 & q5 & ep & [= <-] & E5 & q6 & s6 & [= <-] & E6 & q7 & last & [= <-] & E7 & _ & ->).
assert(S1:s1=before_selection iter).
{ inversion E1;subst;match goal with H:eval _ _=Some ?v |- _=>change(Some(ValWord(n2w 0))=Some v)in H;injection H as <-;reflexivity end. }
subst s1;destruct(seq_child_cases _ _ _ _ _ E2)as[(Bad & _)|(_ & Step)];[discriminate Bad|].
assert(S3:s3=mid)by(inversion E3;reflexivity);subst s3.
destruct(seq_child_cases _ _ _ _ _ E4)as[(Bad & _)|(_ & Skip)];[discriminate Bad|].
change(evaluate(panLang.Skip,mid)=(None,s4))in Skip;rewrite evaluate_eqn in Skip;injection Skip as <-.
destruct(seq_child_cases _ _ _ _ _ E5)as[(Bad & _)|(_ & Epi)];[discriminate Bad|].
assert(S6:s6=ep)by(inversion E6;reflexivity);subst s6.
assert(NotZero:~has_word mid(strlit "done")(n2w 0)).
{ intro D;inversion E3;subst;match goal with Guard:eval _ _=Some(ValWord ?w), Eq:(if _ then _ else _)=_ |- _=>cbn[eval]in Guard;rewrite D in Guard;injection Guard as <-;discriminate Eq end. }
destruct(source_work_total statement_steps frame_step_select(before_selection iter))as(j & W).
destruct(frame_step_selection _ _ j Step W)as[(_ & Same & _)|(pc & u & n & _ & Call & N & Last & _)].
- exists mid,ep;split;[exact Step|split;[exact Same|split;[exact Epi|inversion E7;reflexivity]]].
- exfalso;apply NotZero;rewrite Last.
assert(D:has_word u(strlit "done")(n2w 0)).
{ unfold has_word;rewrite(frame_call_preserves_done (frame_call_state(before_selection iter)pc) u n Code Call N);unfold frame_call_state,before_selection;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity. }
unfold leave_local,has_word;cbn[set_var set_locals locals res_var];repeat match goal with |- context[match ?x with Some _=>_ | None=>_ end]=>destruct x end;rewrite ?FLOOKUP_UPDATE,?FLOOKUP_DOMSUB;exact D.
Qed.
End Qzf61.

Module Qzf62.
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
Import Qzf61 Qzc4.
Definition unchanged_epilogue_entry {F}(s:state 64 F):=
eval s(gas_load(strlit "ev")160)=Some(ValWord(n2w 0)) \/exists w,eval s(gas_load(strlit "cur_cont")24)=Some(ValWord w) /\FLOOKUP(globals s)(strlit "journal_n")=Some(ValWord w).
Theorem clean_nested_finish_frame {F}(iter site fin:state 64 F):
code iter=guest_table ->follows_route finish_edges frame_iteration iter finish_invocation site ->state_frame fin=state_frame site ->
unchanged_epilogue_entry iter ->state_frame fin=state_frame iter.
Proof.
intros C Path E Healthy;destruct(finish_route_epilogue iter site C Path)as(mid & ep & _ & Same & Run & End).
assert(M:code mid=guest_table)by(change(code(state_frame mid)=guest_table);now rewrite Same).
assert(H:unchanged_epilogue_entry mid)by(change(unchanged_epilogue_entry(state_frame mid));now rewrite Same).
rewrite E,End,<-Same;destruct H as[Clean|(w & Snap & Size)];[exact(clean_epilogue_state mid ep M Clean Run)|exact(matched_epilogue_state mid ep w M Snap Size Run)].
Qed.
End Qzf62.

Module Qzf63.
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
Import Qzf5f Qzf5e Qz477 Qz314 Qze32 Qz18f.
Import Qzf60 Qzf62 Qzc4.
Definition nested_child_rows {F}(s:state 64 F)child:=exists hp a b,w2n child+280<=dimword 64 /\child_access_rows s hp child a b.
Lemma noncreation_finish_skip {F}(s t:state 64 F):
~has_word s(strlit "kind")(n2w 2) ->evaluate(creation_finish_prefix,s)=(None,t) ->t=s.
Proof.
intros Other Run;unfold creation_finish_prefix in Run;cbn[drop_declarations function_body guestFn_finish_child body]in Run.
rewrite evaluate_eqn in Run;cbn[evaluate_body eval]in Run.
destruct(FLOOKUP(locals s)(strlit "kind"))as[[[k]| |]|]eqn:K;try discriminate Run.
cbn[ValWord asm.word_cmp]in Run;destruct(bool_decide(k=n2w 2))eqn:Is.
- apply bool_decide_spec in Is;subst k;contradiction.
- change(evaluate(panLang.Skip,s)=(None,t))in Run;rewrite evaluate_eqn in Run;injection Run as <-;reflexivity.
Qed.
Lemma nested_rows_same_heap {F}(s t:state 64 F)child:
memory t=memory s ->memaddrs t=memaddrs s ->be t=be s ->nested_child_rows s child ->nested_child_rows t child.
Proof. intros M D B(hp & a & b & Room & R);exists hp,a,b;split;[exact Room|exact(rollback_rows_same_heap s t hp child a b M D B R)]. Qed.
End Qzf63.

Module Qzf64.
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
Import Qzf4d Qzf4f Qzf4b Qzf56 Qzf54 Qzf40 Qzf0e.
Import Qzf57.
Import Qz310 Qz342 Qz33f Qz7ad Qzf58.
Import Qzf59.
Import Qz30f Qz248 Qz351 Qz350 Qzf5a Qz33d Qz33e Qzf5b Qz50f.
Import Qzf5c Qzf5d Qzf11 Qze73.
Import Qzf5f Qzf5e Qz477 Qz314 Qze32 Qz18f.
Import Qzf60 Qzf62 Qzc4.
Import Qzf63 Qzf14 Qzf1f Qzf33 Qzf38 Qzd81.
Theorem linked_memory_shared_child {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first old child a b:
linked_driver_memory s bs pl rows n bo arr tx log builder msg fence first old a b ->frame_record child ->child_message_links s child msg ->
linked_driver_memory s bs pl rows n bo arr tx log builder msg fence first child a b.
Proof.
intros(G & (floor & R) & (A & B))Fr Links;destruct(rebase_child_rows s bs pl rows n bo arr tx log builder msg fence first old floor a b G R A B)as(hp & H & Al & Cap & Pa & Pb & Wa & Wb & Ra & Rb & Apart & _).
pose proof Links as(Ac & St);split;[exact G|split;[|exact Links]];exists hp.
assert(Floor:w2n hp<=w2n child)by(change(w2n hp<=scratchStart)in Cap;destruct Fr as(Low & _);lia).
split;[congruence|split;[congruence|]].
exact(conj Wa(conj Wb(conj Ra(conj Rb(conj Apart(conj(older_instance_apart_child s hp a child(proj1 Ra)Floor)(older_instance_apart_child s hp b child(proj1 Rb)Floor))))))).
Qed.
End Qzf64.

Module Qzf65.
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
Import Qzf4d Qzf4f Qzf4b Qzf56 Qzf54 Qzf40 Qzf0e.
Import Qzf57.
Import Qz310 Qz342 Qz33f Qz7ad Qzf58.
Import Qzf59.
Import Qz30f Qz248 Qz351 Qz350 Qzf5a Qz33d Qz33e Qzf5b Qz50f.
Import Qzf5c Qzf5d Qzf11 Qze73.
Import Qzf5f Qzf5e Qz477 Qz314 Qze32 Qz18f.
Import Qzf60 Qzf62 Qzc4.
Import Qzf63 Qzf14 Qzf1f Qzf33 Qzf38 Qzd81.
Import Qz1a0 Qzdff Qze6a Qza0f Qza0c Qz769.
Theorem opened_shared_child_memory {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first parent child a b:
linked_driver_memory s bs pl rows n bo arr tx log builder msg fence first parent a b ->frame_record child ->
(forall hp,heap_ptr_at s hp ->heap_ptr_at t hp) ->FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") ->
FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts") ->memaddrs t=memaddrs s ->be t=be s ->
(forall addr,w2n addr<scratchStart ->memory t addr=memory s addr) ->
load_table(memory t)child 168=load_table(memory s)parent 168 ->load_table(memory t)child 176=load_table(memory s)parent 176 ->
linked_driver_memory t bs pl rows n bo arr tx log builder msg fence first child a b.
Proof.
intros(G & (floor & R) & (A & B))Fr Heap Bs Ts Dom Byte Keep Ca Cb.
destruct(rebase_child_rows s bs pl rows n bo arr tx log builder msg fence first parent floor a b G R A B)as(hp & H & Al & Cap & Pa & Pb & Wa & Wb & Ra & Rb & Apart & _).
assert(Hi:w2n hp<=scratchStart)by(exact Cap).
split;[apply(runtime_message_frame s t bs pl rows n bo arr tx log builder msg fence first hp hp G H (Heap hp H) Al (conj(N.le_refl _)Cap) Bs Ts Dom Byte);intros;apply Keep;lia|].
assert(P:forall r,truncate_row s hp r ->truncate_row t hp r).
{ intros r Row;apply(truncate_row_segments s t hp r Row Dom Byte).
destruct Row as((Base & Width & Wide & Rep) & _);intros base len addr Seg (Lo & End).
pose proof(reusable_table_contents_segments s hp _ _ _ _ Rep Base Wide base len Seg)as(_ & _ & Bound);apply Keep;lia. }
assert(Low:w2n hp<=w2n child)by(destruct Fr as(Low & _);lia).
split.
- exists hp;split;[congruence|split;[congruence|]];pose proof(P a Ra)as At;pose proof(P b Rb)as Bt.
exact(conj Wa(conj Wb(conj At(conj Bt(conj Apart(conj(older_instance_apart_child t hp a child(proj1 At)Low)(older_instance_apart_child t hp b child(proj1 Bt)Low))))))).
- destruct G as(h0 & old & fresh & warm & H0 & _ & Bound & _ & _ & _ & Stop & Top & _).
assert(h0=hp)by(unfold heap_ptr_at in H,H0;rewrite H in H0;injection H0 as E;now symmetry);subst h0.
unfold child_message_links;rewrite Ca,Cb,A,B;split;unfold load_table;f_equal;symmetry;apply Keep;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
Qed.
End Qzf65.

Module Qzf66.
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
Import Qz15 Qzd Qzf Qz1d0 Qz1dd Qz2ef Qz1e Qz26 Qz45f Qz377 Qz2e4 Qz5dd Qz9ea Qz9d6 Qz7ca Qz7ad Qzaf Qz25e Qz9eb Qz9f4 Qz34c Qz373 Qz4ae Qz2d0 Qz12c Qz34e Qz34d Qz86f Qzb Qz96 Qz2c4 Qz1d6 Qz34f Qz375.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Qz136 Qz2d2.
Import Qz9f5 Qz769.
Import Qze9e Qze0b Qzddd Qzda6 Qzdde.
Import Qz191.
Theorem opened_message_access_handles input ctxt s0 k x ls rt t child lower:
evaluate_decls(set_structs ctxt(sourceInitialState input)) guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz15.entry_call start(lower+1) ->saved_pair_words Qz15.entry_call start(lower+1) ->
reached Qz15.entry_call start root_open x ->
Qz1d0.entry_call x(strlit "frame_open")[Var Local(strlit "msg");Const(n2w 0)] frame_open_body ls rt ->
evaluate(frame_open_body,set_locals ls(dec_clock x))=(Some(panSem.Return(ValWord child)),t) ->
lower<=clock t ->forall msg tab,w2n msg+176<=scratchStart ->has_word x(strlit "msg")msg ->gas_cell x msg 152=Word tab ->
(forall i,i=152 \/i=160 ->w2n(load_table(memory x)msg i)+32<=scratchStart) ->
message_warm_handle t child msg /\load_table(memory t)child 176=load_table(memory t)msg 160 /\saved_table t child 168 264 /\saved_table t child 176 272.
Proof.
intros D start U P Site Enter Run Time msg tab Sized Mx Slot Tabs.
assert(C:code start=guest_table)by exact(evaluate_decls_functions _ guestAst s0 D).
assert(M:mapped start)by(split;[exact C|exact(declaration_domain guestAst _ s0 D)]).
assert(B:base_addr start=n2w sourceBase)by exact(declaration_base _ _ _ D).
set(en:=set_locals ls(dec_clock x)) in *.
assert(Visit:reached Qz15.entry_call start frame_open_body en).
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
pose proof(installed_frame_words input ctxt s0 k Qz15.entry_call frame_open_body en (strlit "evm_empty") D Visit ltac:(cbn;auto))as Empty.
pose proof(installed_frame_words input ctxt s0 k Qz15.entry_call frame_open_body en (strlit "cur_cont") D Visit ltac:(cbn;auto))as Cur.
destruct(installed_frame_words input ctxt s0 k Qz15.entry_call frame_open_body en (strlit "ev") D Visit ltac:(cbn;auto))as(parent & Ev).
assert(Gap:w2n msg+176<=w2n fp)by lia.
assert(Room:w2n msg+176<=dimword 64)by(pose proof(w2n_lt fp);lia).
set(len:=load_table(memory en)msg 120);pose proof(load_cell_word en msg 120)as L.
pose proof(returned_frame_open_length en t parent msg fp sp len _ Me Ev Msg Fp Sp Order (or_introl Gap) Room L Run)as Fit.
destruct(heap_opened_snapshots input ctxt s0 k en t msg (n2w 0) (ValWord child) hp fp sp D Visit Kind Msg (conj Hp(conj Fp Sp)) (conj Lo(conj Hi(conj Floor(conj Order(conj Top(conj Ah(conj Af As_))))))) Sized Room Fit Tabs Run)as(ch & [= <-] & Global & (Addr & Storage) & Sa & Sb).
destruct(opening_heap_frame en t parent(n2w 0)msg hp fp sp _ Me Empty (conj Hp(conj Fp Sp))
(conj Lo(conj Hi(conj Floor(conj Order(conj Top(conj Ah(conj Af As_))))))) (or_introl Gap) Room Fit Ev Cur Kind Msg Run)as(_ & Keep & _).
split;[|split;[|exact(conj Sa Sb)]].
2: { rewrite Storage;unfold load_table;rewrite Keep;[reflexivity|rewrite frame_slot_offset by lia;lia]. }
exists tab;split;[exact Global|split].
- pose proof(load_cell_word t child 168)as Word;rewrite Addr in Word;unfold load_table in Word;change(gas_cell en msg 152=panSem.Word tab)in Slot;unfold gas_cell in Slot;rewrite Slot in Word;exact Word.
- unfold gas_cell;rewrite Keep;[exact Slot|rewrite frame_slot_offset by lia;lia].
Qed.
End Qzf66.

Module Qzf67.
Import Qzdfe.
Import Qz1a0.
Import Qzddf.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzf Qzd Qzb Qzc4 Qz9c Qz9d Qz8a Qzb1 Qz99 Qzbf Qz2c0 Qzd6 Qzb4 Qz12c.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qzb0 Qzc7 Qz1db Qz1d5.
Import Qz345 Qz25e.
Import Qz137 Qz346 Qz344 Qz8e.
Import Qz347 Qz1e2 Qza1 Qza2.
Import Qz348 Qz349 Qz311 Qz1e3 Qz1d1 Qz1e Qz2c4 Qz1d0 Qz112.
Local Opaque message_wrapper route_site frame_results evaluate guest_table guestAst.
Import Qz34a Qz2d0 Qz171.
Import Qz1d6 Qz136.
Import Qz34d Qz86f Qz7ce Qz9e8 Qz1dd Qz9f5 Qz9f4 Qz1e3 Qz26 Qz7ca Qz7ad Qz2c4 Qz2e4 Qz25e Qz34c Qza0.
Import Parameters SourceSemantics.
Local Opaque guest_table guestAst evaluate.
Import Qzdde Qz9f6 Qzd9c Qz34f Qz351 Qz4b6 Qz12c.
Import Qzd7f Qzdfc Qze7e Qz258 Qz2ef.
Definition opening_group_key(k:mlstring):=
tail_key_check k 4 [seq_second;seq_second;declaration_tail;declaration_tail] process_body &&
call_global_check k(preserves_key k 10)frame_open_body.
Example opening_group_keys:forallb opening_group_key(map strlit ["bs";"ts";"heap_ptr"])=true.
Proof. vm_compute;reflexivity. Qed.
Import Qz769 Qzea0 Qze9e Qzea1 Qzd80 Qzda6.
Import Qzf66 Qz191.
Lemma active_process_access_open input ctxt s0 k lower s t frame msg te bs pl rows n bo arr tx log builder:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz15.entry_call start(lower+1) ->saved_pair_words Qz15.entry_call start(lower+1) ->
reached Qz15.entry_call start process_body s ->has_word s(strlit "msg")msg ->empty_message s msg te ->
active_block_transaction_tables s bs pl rows n bo arr tx log builder ->
evaluate(process_body,s)=(Some(panSem.Return(ValWord frame)),t) ->lower<=clock t ->
exists after last,reached process_body s process_child_tail after /\evaluate(process_child_tail,after)=(Some(panSem.Return(ValWord frame)),last) /\
(has_word after(strlit "child")frame /\has_word after(strlit "msg")msg) /\opened_child_layout after frame /\captured_frame_packet after frame /\
gas_cell after frame 112=panSem.Word msg /\empty_message after msg te /\active_block_transaction_tables after bs pl rows n bo arr tx log builder /\exists hp,table_heap_frame s after hp hp /\forall fence first,active_message_tables s bs pl rows n bo arr tx log builder msg fence first ->message_warm_handle after frame msg /\load_table(memory after)frame 176=load_table(memory after)msg 160 /\saved_table after frame 168 264 /\saved_table after frame 176 272.
Proof.
intros D start Prior Saved Site Msg Fields G Run Time;rename frame into child.
assert(C:code start=guest_table)by exact(evaluate_decls_functions _ guestAst s0 D).
destruct(checked_prefix_path _ _ _ _ process_open_site _ _ _ _ _ (reached_root process_body s) Run)as(b & z & Path & At & _ & E).
destruct(caller_path_exit_memory _ _ _ _ _ Path _ _ E)as(post & Same & Data);rewrite Run in Same;injection Same as <-.
destruct(returning_binding _ _ _ _ _ _ _ _ _ _ At E)as(vs & pc & ls & sh & v & mid & last & A & L & Reach & Body & TailSite & Exec).
pose proof(reached_trans _ _ _ _ _ _ Site At)as Root;pose proof(path_code _ _ C _ _ Root)as Cb;pose proof(mapped_body _ _ _ _ _ _ _ _ _ Cb open_decl L)as ->.
destruct(shaped_one v (returning_bind_shape _ _ _ _ _ _ _ _ _ _ _ _ _ E A L Body))as(rv & ->).
lazymatch type of Exec with evaluate(_,?st)=_=>set(after:=st)in * end.
assert(Ptr:has_word after(strlit "child")rv)by(unfold after,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
pose proof(checked_return_sound 12(strlit "child") _ (proj2 child_return_checks) after last _ rv Ptr Exec)as Value;injection Value as <-.
assert(Tick:clock b<>0)by(pose proof(returning_binding_consumes_clock _ _ _ _ _ _ _ _ E);lia).
assert(Enter:Qz1d0.entry_call b(strlit "frame_open")[Var Local(strlit "msg");Const(n2w 0)] frame_open_body ls sh)by(exists vs;auto).
pose proof(f_equal fst Data:memory t=memory z)as Exit;rewrite(bind_tail_memory _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ E A L Body Exec)in Exit.
pose proof(evaluate_clock _ _ _ _ Exec)as Tm.
pose proof(inner_exit_after_outer _ _ _ _ TailSite)as Clock;rewrite Run,Exec in Clock;cbn[snd]in Clock;assert(Tl:lower<=clock last)by lia.
destruct(opened_root_layout input ctxt s0 k b ls sh mid child lower D Prior Saved Root Enter Body ltac:(unfold after in Tm;exact(N.le_trans _ _ _ Tl Tm)))as(Packet & Layout).
destruct(process_message_open_prefix s b msg Path Msg)as(Bm & Mem).
assert(Fb:empty_message b msg te)by(unfold empty_message,gas_cell in *;now rewrite Mem).
destruct(opened_system_environment_heap input ctxt s0 k b ls sh mid child lower D Prior Saved Root Enter Body ltac:(unfold after in Tm;exact(N.le_trans _ _ _ Tl Tm)) msg te Bm Fb)as(Link & Env & Heap).
assert(M:mapped start)by(split;[exact C|exact(declaration_domain guestAst _ s0 D)]).
pose proof(caller_follows_spine _ _ _ _ _ Path)as Steps;change(follows_route [seq_second;seq_second;declaration_tail;declaration_tail] process_body s root_open b)in Steps.
assert(Keys:forall key,List.In key(map strlit ["bs";"ts";"heap_ptr"]) ->FLOOKUP(globals after)key=FLOOKUP(globals s)key).
{ intros key I;pose proof opening_group_keys as Checks;rewrite forallb_forall in Checks;specialize(Checks key I);unfold opening_group_key in Checks;apply Bool.andb_true_iff in Checks as[Prefix Open].
change(FLOOKUP(globals mid)key=FLOOKUP(globals s)key);rewrite(full_globals_sound key _ (preserves_key_sound key 10) frame_open_body Open (set_locals ls(dec_clock b)) mid _ Cb Body).
exact(tail_key_check_sound _ _ _ _ _ _ _ (path_code _ _ C _ _ Site) Prefix Steps). }
assert(Name:has_word after(strlit "msg")msg)by(unfold after,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Bm).
exists after,last;split;[exact TailSite|split;[exact Exec|split;[exact(conj Ptr Name)|split;[exact Layout|split;[exact Packet|split;[exact Link|split;[exact Env|]]]]]]].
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
split;[exact(frame_block_tables s after bs pl rows n bo arr tx log builder hp hp G Fr)|exists hp;split;[exact Fr|]].
intros fence first Warm;set(owns:=message_table_regions bs pl rows n bo arr tx log builder fence first).
pose proof(message_access_handles s bs tx msg fence first owns Warm)as Handles.
destruct(Handles 152(or_introl eq_refl))as(tab & Addr & FitTab).
assert(Tabs:forall i,i=152 \/i=160 ->w2n(load_table(memory b)msg i)+32<=scratchStart).
{ intros i I;destruct(Handles i I)as(q & Slot & Fit);unfold load_table;rewrite Mem;unfold gas_cell in Slot;rewrite Slot;change(w2n q+32<=scratchStart);lia. }
assert(Slot:gas_cell b msg 152=Word tab)by(unfold gas_cell;rewrite Mem;exact Addr).
exact(opened_message_access_handles input ctxt s0 k b ls sh mid child lower D Prior Saved Root Enter Body ltac:(unfold after in Tm;exact(N.le_trans _ _ _ Tl Tm)) msg tab (proj1 Fb) Bm Slot Tabs).
Qed.
End Qzf67.

Module Qzf68.
Import Base Classical.
Import words.
Import lemmas.
Import panLang.
Import panSem.
Import Qz96 Qz12c Qzee1.
Open Scope N_scope.

Lemma upper_quiet_transfer {F} (s t : state 64 F) msg floor :
w2n msg + 176 <= dimword 64 -> floor <= w2n msg ->
memaddrs t = memaddrs s ->
(forall a, floor <= w2n a -> memory t a = memory s a) ->
quiet_transfer s msg -> quiet_transfer t msg.
Proof.
intros Room Above Domain Keep (flag & Read & Choice).
assert (Fields : forall i, i < 176 ->
memory t (msg + n2w i)%w = memory s (msg + n2w i)%w).
{ intros i B. apply Keep. rewrite frame_slot_offset by lia. lia. }
exists flag. split.
- unfold gas_cell in *. rewrite Fields by lia. exact Read.
- destruct Choice as [Zero | Value]; [left; exact Zero | right].
cbn [mem_load mem_load_f] in Value |- *.
change (byte.bytes_in_word * n2w (size_of_sh_with_ctxt (structs t) One))%w
with (n2w 8 : word 64).
change (byte.bytes_in_word * n2w (size_of_sh_with_ctxt (structs s) One))%w
with (n2w 8 : word 64) in Value.
repeat rewrite <- WORD_ADD_ASSOC in Value |- *.
repeat rewrite word_add_n2w in Value |- *.
rewrite Domain. repeat rewrite Fields by (cbn; lia). exact Value.
Qed.
End Qzf68.

Module Qzf69.
Import Base.
Import string.
Import words.
Import finite_map.
Import mlstring.
Import panSem.
Import Qzb Qz24b Qzf Qz133 Qzee0 Qz15d.
Open Scope N_scope.
Definition quiet_generic_arguments {F}(s:state 64 F):=exists tr addr a b c d,
has_word s(strlit "transfer")tr /\has_word s(strlit "code_address")addr /\
FLOOKUP(locals s)(strlit "value")=Some(quad a b c d) /\(tr=n2w 0 \/quad a b c d=zero_value).
End Qzf69.

Module Qzf6a.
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
Import Qzb Qz1e Qz12c Qz12b Qz190 Qz36b Qz352 Qz960 Qz4ff.
Import Qz423 Qz1ba Qz9d Qz9c Qzb4 Qz22 Qz8e.
Import Qz972 Qz277 Qz27c Qz99 Qzc7 Qz1d0 Qza8 Qz278.
Import Qz1d1 Qze08 Qz1db Qza1 Qz1e3 Qz2e3 Qz24e Qz982 Qze06 Qze07 Qz2d4 Qz136 Qz1d8 Qz133.
Import Qzdaa Qza0.
Lemma successful_generic_slots {F}(s t:state 64 F) ev empty keys:
(forall key,List.In key keys ->framed key clear_at_call=true /\ key<>strlit "msg" /\ key<>strlit "empty") ->
code s=guest_table ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->
FLOOKUP(globals s)(strlit "evm_empty")=Some(ValWord empty) ->
evaluate(begin_generic,s)=(Some(panSem.Return(ValWord(n2w 1))),t) ->
exists u last,reached begin_generic s (snd depth_parts) u /\
evaluate(snd depth_parts,u)=(Some(panSem.Return(ValWord(n2w 1))),last) /\
same_slots keys s u /\ state_frame t=state_frame last /\ globals u=globals s /\
(forall a,(forall off,List.In off [144;152;216] ->a<>(ev+n2w off)%w) ->memory u a=memory s a).
Proof.
intros KeyFrame Code Ev Empty Run.
pose proof(reached_root begin_generic s) as Root;rewrite begin_generic_shape in Run;change(reached begin_generic s (Dec(strlit "empty") One (Var Global(strlit "evm_empty")) (Seq clear_at_call (Dec(strlit "msg") One (gas_load(strlit "ev")112) depth_target))) s) in Root.
destruct(returned_decl _ _ _ _ _ _ _ Run) as(e & z & Read & Next & End).
change(FLOOKUP(globals s)(strlit "evm_empty")=Some e) in Read;rewrite Empty in Read;injection Read as <-.
set(x:=set_var(strlit "empty")(ValWord empty)s) in *.
assert(At:=reached_child _ _ _ _ _ _ Root (dec_run (strlit "empty") One (Var Global(strlit "evm_empty")) _ s (ValWord empty) Empty eq_refl)).
destruct(seq_return_after _ _ _ _ _ (frame_statement_exit clear_at_call eq_refl) Next) as(y & Clear & Body).
assert(Local:has_word x(strlit "empty")empty) by(unfold x,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(clear_at_call_frame x y ev empty Code Local Ev Empty Clear) as(G & Foot).
assert(AtY:=reached_child _ _ _ _ _ _ At (seq_right_run _ _ _ _ Clear)).
destruct(returned_decl _ _ _ _ _ _ _ Body) as(v & last & V & Tail & End2).
destruct(Qz1ba.read_one_scalar _ _ _ V) as([msg] & ->).
set(u:=set_var(strlit "msg")(ValWord msg)y) in *.
pose proof(reached_child _ _ _ _ _ _ AtY (dec_run (strlit "msg") One (gas_load(strlit "ev")112) _ y (ValWord msg) V eq_refl)) as D.
change(evaluate(Seq depth_test (snd depth_parts),u)=(Some(panSem.Return(ValWord(n2w 1))),last)) in Tail.
rewrite (evaluate_eqn (Seq _ _)) in Tail;cbn [evaluate_body] in Tail;rewrite fix_clock_evaluate in Tail.
destruct(evaluate(depth_test,u)) as[[r|] mid] eqn:Guard.
{ injection Tail as -> ->;discriminate(depth_test_returns_zero _ _ _ Guard). }
destruct(success_depth_test _ _ Guard) as(-> & _).
exists u,last;split;[exact(reached_child _ _ _ _ _ _ D (seq_right_run _ _ _ _ Guard))|split;[exact Tail|]].
split.
{ intros key Member. change(FLOOKUP(locals(set_var(strlit "msg")(ValWord msg)y))key=FLOOKUP(locals s)key).
cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE.
destruct(KeyFrame key Member) as(Fk & Kmsg & Kempty). destruct(decide _)as[Bad|];[congruence|].
rewrite(framed_sound key clear_at_call Fk x y None Clear Logic.I).
unfold x;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence. }
split;[rewrite End,End2;reflexivity|exact(conj G Foot)].
Qed.

Theorem generic_binding_slots {F}(s t:state 64 F) ev empty keys:
prefix_target child_msg_mark keys (snd depth_parts)=Some child_msg_site ->
(forall key,List.In key keys ->framed key clear_at_call=true /\ key<>strlit "msg" /\ key<>strlit "empty") ->
code s=guest_table ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->
FLOOKUP(globals s)(strlit "evm_empty")=Some(ValWord empty) ->
evaluate(begin_generic,s)=(Some(panSem.Return(ValWord(n2w 1))),t) ->
exists v last,reached begin_generic s child_msg_site v /\
evaluate(child_msg_site,v)=(Some(panSem.Return(ValWord(n2w 1))),last) /\
state_frame t=state_frame last /\same_slots keys s v /\globals v=globals s /\
(forall a,(forall i,List.In i [144;152;216] ->a<>(ev+n2w i)%w) ->memory v a=memory s a).
Proof.
intros Cut Keys C E Empty Run.
destruct(successful_generic_slots s t ev empty keys Keys C E Empty Run)as(u & z & At & Tail & Slots & Outer & G & Foot).
destruct(checked_prefix_path _ _ _ _ Cut _ _ _ _ _ At Tail)as(v & last & Path & Here & Args & Bind).
destruct(before_mark_state _ _ _ _ _ Path) as(w & Prefix & Data).
assert(Cu:code u=guest_table)by(rewrite(reached_code _ _ _ _ At);exact C).
pose proof(read_only_sound _ (@mark_readers_sound F) _ child_prefix_is_read_only u w None Cu Prefix)as Keep.
pose proof(eq_trans(eq_sym Data)Keep)as Same.
destruct(caller_path_exit_frame _ _ _ _ _ Path _ _ Bind)as(z' & Back & Exit).
rewrite Tail in Back;injection Back as <-.
exists v,last;split;[exact Here|split;[exact Bind|split;[exact(eq_trans Outer Exit)|split]]].
- intros key In;rewrite(Args key In);apply Slots;exact In.
- split;[exact(eq_trans(f_equal snd Same)G)|intros a P;rewrite(f_equal fst Same:memory v=memory u);apply Foot;exact P].
Qed.
End Qzf6a.

Module Qzf6b.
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
Import Qzb Qz1e Qz12c Qz12b Qz190 Qz36b Qz352 Qz960 Qz4ff.
Import Qz423 Qz1ba Qz9d Qz9c Qzb4 Qz22 Qz8e.
Import Qz972 Qz277 Qz27c Qz99 Qzc7 Qz1d0 Qza8 Qz278.
Import Qz1d1 Qze08 Qz1db Qza1 Qz1e3 Qz2e3 Qz24e Qz982 Qze06 Qze07 Qz2d4 Qz136 Qz1d8 Qz133.
Import Qzdaa Qza0.
Import Qzf6a.
Definition child_argument_keys := List.map strlit ["transfer";"code_address";"value";"out_size"].



Theorem generic_message_binding {F}(s t:state 64 F) ev empty:
code s=guest_table ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->
FLOOKUP(globals s)(strlit "evm_empty")=Some(ValWord empty) ->
evaluate(begin_generic,s)=(Some(panSem.Return(ValWord(n2w 1))),t) ->
exists v last,reached begin_generic s child_msg_site v /\
evaluate(child_msg_site,v)=(Some(panSem.Return(ValWord(n2w 1))),last) /\
state_frame t=state_frame last /\same_slots child_argument_keys s v /\globals v=globals s /\
(forall a,(forall i,List.In i [144;152;216] ->a<>(ev+n2w i)%w) ->memory v a=memory s a).
Proof.
apply generic_binding_slots;[reflexivity|].
intros key [<-|[<-|[<-|[<-|[]]]]];repeat split;discriminate ||reflexivity.
Qed.
End Qzf6b.

Module Qzf6c.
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
Import Qz1d8 Qz9d Qz9c Qz129 Qz13a Qza8 Qz1d9 Qz136.
Import Qz1da Qz133.
Import MessageFields Qzb4 Qz162.
Definition input_payload:=firstn 2 payload_fields.
Definition code_payload:=skipn 3 payload_fields.
Definition after_address:=write_fields code_payload depth_program.
Definition write_address:=Seq(Store(message_slot 104)(local_arg "code_address"))after_address.
Lemma stored_value_domain {F}(s t:state 64 F) m a b c d:
has_word s(strlit "m")m ->FLOOKUP(locals s)(strlit "value")=Some(quad a b c d) ->
evaluate(Store(message_slot 56)(local_arg "value"),s)=(None,t) ->
forall off,List.In off [56;64;72;80] ->memaddrs s(m+n2w off)%w.
Proof.
intros M V Put;rewrite evaluate_eqn in Put;cbn [evaluate_body] in Put.
assert(A:eval s(message_slot 56)=Some(ValWord(m+n2w 56)%w))by exact(increment_eval s _ _ (n2w 56) M).
rewrite A in Put;change(eval s(local_arg "value"))with(FLOOKUP(locals s)(strlit "value"))in Put;rewrite V in Put.
change(flatten(quad a b c d))with[panSem.Word a;panSem.Word b;panSem.Word c;panSem.Word d]in Put.
cbn [ValWord mem_stores]in Put;unfold mem_store in Put;change(byte.bytes_in_word:word 64)with(n2w 8:word 64)in Put.
repeat rewrite <-WORD_ADD_ASSOC in Put;repeat rewrite word_add_n2w in Put.
repeat match type of Put with context[classical_dec ?P]=>destruct(classical_dec P)in Put;[|discriminate Put]end.
intros off [<-|[<-|[<-|[<-|[]]]]];assumption.
Qed.
Theorem message_program_startup_fields {F}(s t:state 64 F) m parent gas bank tr st dis addr a b c d ret:
has_word s(strlit "m")m ->has_word s(strlit "pm")parent ->scalar_inputs s ->
has_word s(strlit "gas")gas ->has_word s(strlit "reservoir")bank ->
FLOOKUP(locals s)(strlit "value")=Some(quad a b c d) ->has_word s(strlit "transfer")tr ->
has_word s(strlit "is_static")st ->has_word s(strlit "disable_pre")dis ->has_word s(strlit "code_address")addr ->
evaluate(message_program,s)=(Some(panSem.Return ret),t) ->
(forall off,List.In off [56;64;72;80] ->memaddrs t(m+n2w off)%w) /\ret=ValWord m /\ gas_cell t m 136=panSem.Word tr /\gas_cell t m 104=panSem.Word addr /\
gas_cell t m 56=panSem.Word a /\gas_cell t m 64=panSem.Word b /\gas_cell t m 72=panSem.Word c /\gas_cell t m 80=panSem.Word d.
Proof.
intros M P Sc G B Quad Tr St Dis Addr.
rewrite checked_message_program;intro E.
destruct (written_fields_return first_fields _ _ _ _ _ M Sc first_types E) as (v & Lv & Fv & T).
assert (Mv:has_word v (strlit "m") m) by (unfold has_word;rewrite Lv;exact M).
assert (Gv:has_word v (strlit "gas") gas) by (unfold has_word;rewrite Lv;exact G).
destruct (return_after_store _ _ _ _ _ _ T) as (w & Put & T1).
destruct (local_store_frame _ _ _ _ _ 40 Mv Gv Put) as (Lw & Gas & Fw).
assert (Mw:has_word w (strlit "m") m) by (unfold has_word;rewrite Lw;exact Mv).
assert (Bw:has_word w (strlit "reservoir") bank) by (unfold has_word;rewrite Lw,Lv;exact B).
destruct (return_after_store _ _ _ _ _ _ T1) as (x & Put1 & T2).
destruct (local_store_frame _ _ _ _ _ 48 Mw Bw Put1) as (Lx & Bank & Fx).
assert (Mx:has_word x (strlit "m") m) by (unfold has_word;rewrite Lx;exact Mw).
assert (Qx:FLOOKUP (locals x)(strlit "value")=Some(quad a b c d)) by (rewrite Lx,Lw,Lv;exact Quad).
destruct (return_after_store _ _ _ _ _ _ T2) as (y & Put2 & T3).
pose proof (store_coefficient_effect x y (message_slot 56)(local_arg "value") m 56 a b c d (increment_eval x _ _ _ Mx) Qx Put2)as Wide.
destruct (store_keeps_bindings _ _ _ _ Put2) as (Ly & _).
assert (My:has_word y (strlit "m") m) by (unfold has_word;rewrite Ly;exact Mx).
assert (LS:locals y=locals s) by congruence.
assert (Sy:scalar_inputs y) by (unfold scalar_inputs,has_word;rewrite LS;exact Sc).
change(evaluate(write_fields input_payload write_address,y)=(Some(panSem.Return ret),t))in T3.
assert(First:List.Forall(fun f=>narrow_arg(snd f))input_payload)by(repeat apply List.Forall_cons;try apply List.Forall_nil;cbn;auto 12).
destruct(written_fields_return input_payload _ _ _ _ _ My Sy First T3)as(u & Lu & Fu & Tail).
destruct(return_after_store _ _ _ _ _ _ Tail)as(h & PutAddr & End).
assert(Mu:has_word u(strlit "m")m)by(unfold has_word;rewrite Lu;exact My).
assert(Au:has_word u(strlit "code_address")addr)by(unfold has_word;rewrite Lu,LS;exact Addr).
destruct(local_store_frame _ _ _ _ _ 104 Mu Au PutAddr)as(Lh & NewAddr & Fh).
assert(Lhs:locals h=locals s)by congruence.
assert(Mh:has_word h(strlit "m")m)by(unfold has_word;rewrite Lhs;exact M).
assert(Sh:scalar_inputs h)by(unfold scalar_inputs,has_word;rewrite Lhs;exact Sc).
assert(Rest:List.Forall(fun f=>narrow_arg(snd f))code_payload)by(repeat apply List.Forall_cons;try apply List.Forall_nil;cbn;auto 12).
destruct(written_fields_return code_payload _ _ _ _ _ Mh Sh Rest End)as(z & Lz & Fz & Finish).
assert(L:locals z=locals s)by congruence.
destruct(depth_transfer_return z t m parent tr st dis ret)as(actual & Read & -> & Depth & Flag & Ft);
try solve[unfold has_word;rewrite L;assumption];try exact Finish.
split;[rewrite(proj1(evaluate_invariants _ _ _ _ T2));exact(stored_value_domain x y m a b c d Mx Qx Put2)|].
split;[reflexivity|split;[exact Flag|]].
Ltac other_fields:=intros i I;cbn in I;repeat destruct I as[<-|I];try contradiction;frame_offsets.
split;[unfold gas_cell;rewrite Ft,Fz;[exact NewAddr|other_fields|other_fields]|].
repeat split;unfold gas_cell;rewrite Ft,Fz,Fh,Fu,Wide,read_written_offset;
try other_fields;try frame_offsets;try reflexivity;cbn [limb_writes];repeat constructor;cbn [fst];change(dimword 64)with 18446744073709551616;lia.
Qed.
End Qzf6c.

Module Qzf6d.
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
Import Qz25b Qzf6c Qzee1 Qz15d.
Theorem constructed_child_startup {F}(s t:state 64 F) fp sp gas bank tr addr a b c d ret:
code s=guest_table ->
FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp) ->FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord fp) ->
w2n fp<=w2n sp ->message_arguments s gas bank ->
has_word s(strlit "transfer")tr ->has_word s(strlit "code_address")addr ->
FLOOKUP(locals s)(strlit "value")=Some(quad a b c d) ->
evaluate(function_body guestFn_child_message,s)=(Some(panSem.Return ret),t) ->
exists m,ret=ValWord m /\w2n fp<=w2n m /\w2n m+176<=w2n sp /\gas_cell t m 136=panSem.Word tr /\
gas_cell t m 104=panSem.Word addr /\mem_load(Comb[One;One;One;One])(m+n2w 56)%w(memaddrs t)(memory t)(structs t)=Some(quad a b c d).
Proof.
intros C Sp Fp Ordered Args Tr Addr Value E.
destruct (returned_decl _ _ _ _ _ _ _ E) as (pv & last & Read & Body & ->).
destruct(Qz1ba.read_one_scalar _ _ _ Read)as([parent] & ->).
destruct (returned_bind_state _ _ _ _ _ _ _ _ Body) as (args & pc & ls & sh & val & u & z & V & L & New & Fields & ->).
injection V as <-;assert (Fn:FLOOKUP guest_table (strlit "msg_new_scratch")=Some([],(function_body guestFn_msg_new_scratch,One))) by (vm_compute;reflexivity).
unfold lookup_code in L;cbn [code set_var set_locals] in L;rewrite C,Fn in L;destruct (_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of New with evaluate(_,?st)=_=>set (alloc:=st) in New end.
destruct (new_message_block alloc u fp sp val C Sp Fp Ordered New) as (m & -> & Low & Room & Clean).
lazymatch type of Fields with evaluate(_,?st)=_=>set (entry:=st) in Fields end.
assert (Ptrs:has_word entry (strlit "m") m /\ has_word entry (strlit "pm") parent)
by (unfold entry,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;split;reflexivity).
destruct Ptrs as (M & P).
destruct(constructor_arguments s u parent m gas bank Args)as(Sc & Gas & Bank & _ & tf & st & dis & _ & St & Dis).
assert(Keys:has_word entry(strlit "transfer")tr /\has_word entry(strlit "code_address")addr /\FLOOKUP(locals entry)(strlit "value")=Some(quad a b c d)).
{ unfold entry,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto. }
destruct Keys as(Tf & Address & Quad).
destruct(message_program_startup_fields entry z m parent gas bank tr st dis addr a b c d ret M P Sc Gas Bank Quad Tf St Dis Address Fields)
as(Domain & -> & Flag & Ca & A & B & C0 & D).
exists m;split;[reflexivity|split;[exact Low|split;[exact Room|split;[exact Flag|split;[exact Ca|]]]]].
change(mem_load(Comb[One;One;One;One])(m+n2w 56)%w(memaddrs z)(memory z)(structs z)=Some(quad a b c d)).
cbn [mem_load mem_load_f].
change(byte.bytes_in_word*n2w(size_of_sh_with_ctxt(structs z)One))%w with(n2w 8:word 64).
repeat rewrite <-WORD_ADD_ASSOC;repeat rewrite word_add_n2w.
change(56+8)with 64;change(56+(8+8))with 72;change(56+(8+(8+8)))with 80.
repeat match goal with |-context[classical_dec ?R]=>destruct(classical_dec R)as[In|Missing];[clear In|exfalso;apply Missing;apply Domain;cbn;auto]end.
unfold gas_cell in A,B,C0,D;rewrite A,B,C0,D;reflexivity.
Qed.
End Qzf6d.

Module Qzf6e.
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
Import Qzf6b Qza0.
Import MessageFields Qzf6d Qzf69 Qzee1 Qz133 Qz15d Qz27b.
Lemma quiet_arguments_at_binding {F}(s t:state 64 F):
quiet_generic_arguments s ->same_slots child_argument_keys s t ->quiet_generic_arguments t.
Proof.
intros(tr & addr & a & b & c & d & Tr & Addr & Value & Q) Slots.
exists tr,addr,a,b,c,d;unfold has_word in *;rewrite !Slots by(cbn;tauto);auto.
Qed.

Theorem constructed_generic_quiet {F}(s t:state 64 F) vs ls rt fp sp gas bank m:
code s=guest_table ->quiet_generic_arguments s ->
extra.OPT_MMAP(eval s)binding_actuals=Some vs ->
lookup_code guest_table(strlit "child_message")vs=Some(function_body guestFn_child_message,(ls,rt)) ->
FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp) ->
FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord fp) ->
w2n fp<=w2n sp ->message_arguments(set_locals ls(dec_clock s))gas bank ->
evaluate(function_body guestFn_child_message,set_locals ls(dec_clock s))=(Some(panSem.Return(ValWord m)),t) ->
quiet_transfer t m.
Proof.
intros C (tr & addr & a & b & c & d & Tr & Addr & Value & Choice) Args Look Sp Fp Ord Inputs Body.
assert(Scalars:has_word(set_locals ls(dec_clock s))(strlit "transfer")tr /\
has_word(set_locals ls(dec_clock s))(strlit "code_address")addr /\
FLOOKUP ls(strlit "value")=Some(quad a b c d)).
{ cbn [binding_actuals List.map local_arg extra.OPT_MMAP eval]in Args.
rewrite Tr,Addr,Value in Args.
repeat match type of Args with context[FLOOKUP ?loc ?k]=>destruct(FLOOKUP loc k)in Args;[|cbn in Args;discriminate Args]end.
injection Args as <-;unfold lookup_code in Look;rewrite child_message_lookup in Look;destruct(_ && _)%bool in Look;[injection Look as <- _|discriminate Look].
repeat split;reflexivity. }
destruct Scalars as(T & A & Q).
destruct(constructed_child_startup (set_locals ls(dec_clock s)) t fp sp gas bank tr addr a b c d (ValWord m) C Sp Fp Ord Inputs T A Q Body)
as(msg & [= <-] & _ & _ & Flag & _ & Wide).
exists tr;split;[exact Flag|destruct Choice as[Z|Z];[auto|right;now rewrite <-Z]].
Qed.
End Qzf6e.

Module Qzf6f.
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
Import Qzf6b Qza0.
Import Qzf69 Qzf6e Qzee1.
Theorem returning_generic_launch_message {F}(s t:state 64 F) ev rec tail empty:
code s=guest_table ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->
FLOOKUP(globals s)(strlit "evm_empty")=Some(ValWord empty) ->
child_arena s rec ->separated_records ev rec tail ->
evaluate(begin_generic,s)=(Some(panSem.Return(ValWord(n2w 1))),t) ->
exists site last m fp sp,reached begin_generic s launch_tail site /\
evaluate(launch_tail,site)=(Some(panSem.Return(ValWord(n2w 1))),last) /\
has_word site(strlit "cm")m /\memaddrs s m /\FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp) /\
FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord fp) /\
w2n fp<=w2n m /\w2n m+176<=w2n sp /\globals site=globals s |+ (strlit "scratch_ptr",ValWord m) /\
gas_cell site m 152=gas_cell s ev 168 /\gas_cell site m 160=gas_cell s ev 176 /\
state_frame t=state_frame last /\(forall a,(w2n a<w2n fp \/ (w2n ev<=w2n a /\ forall off,List.In off [144;152;216] ->a<>(ev+n2w off)%w)) ->memory site a=memory s a) /\(quiet_generic_arguments s ->quiet_transfer site m).
Proof.
intros C Ev Empty Arena Geo Run.
destruct(generic_message_binding s t ev empty C Ev Empty Run)as(v & last & Here & Bind & Outer & Slots & G & Frame).
assert(Av:child_arena v rec)by(unfold child_arena;rewrite G;exact Arena).
unfold Qze08.child_msg_site,begin_generic in Bind,Here;rewrite actual_child_binding in Bind,Here.
destruct(returned_bind_state _ _ _ _ _ _ _ _ Bind) as(vs & p & ls & rt & rv & endc & final & Args & Look & Body & Rest & BindingExit).
pose proof(returning_bind_shape _ _ _ _ _ _ _ _ _ _ _ _ _ Bind Args Look Body) as Shape.
destruct(rv) as[[m]| |];try discriminate Shape.
pose proof(returned_continuation_reached _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Here Bind Args Look Body) as Launch.
assert(Cv:code v=guest_table) by(rewrite(reached_code _ _ _ _ Here);exact C).

destruct(Av)as(fp & sp & Fp & Sp & Order & Below).
destruct Geo as((Floor & Fit & Al) & Gap & _);change(w2n ev+280<=2965299200)in Fit.
assert(O:w2n sp<=w2n ev)by lia.
pose proof Look as Fn;rewrite Cv in Fn.
destruct(child_entry_arguments(dec_clock v) vs p ls rt Fn)as(-> & gas & bank & Typed).
assert(EvV:FLOOKUP(globals v)(strlit "ev")=Some(ValWord ev))by(rewrite G;exact Ev).
destruct(child_message_inherits_access (set_locals ls(dec_clock v)) endc ev fp sp gas bank (ValWord m)
Cv EvV Sp Fp Order O ltac:(change(dimword 64)with 18446744073709551616;lia) Typed Body)as(m' & [= <-] & Valid & Low & High & A & B).
destruct(child_message_globals (set_locals ls(dec_clock v)) endc fp sp (ValWord m) Cv Sp Fp Order Body)as(m' & [= <-] & _ & _ & Globals).
assert(Old:forall off,off=168 \/off=176 ->gas_cell v ev off=gas_cell s ev off).
{ intros off I;unfold gas_cell;apply Frame;intros i In Eq;apply Qzb4.offset_equal in Eq;
[cbn in In;intuition lia|change(dimword 64)with 18446744073709551616;lia|cbn in In;change(dimword 64)with 18446744073709551616;intuition lia]. }
destruct(constructed_child_message_footprint (set_locals ls(dec_clock v)) endc fp sp gas bank (ValWord m)
Cv Sp Fp Order Typed Body)as(region & Above & End & Outside).
eexists;exists final,m,fp,sp;split;[exact Launch|split;[exact Rest|]].
split;[unfold has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity|].
split;[change(memaddrs v m)in Valid;rewrite(reached_domain _ _ _ _ Here)in Valid;exact Valid|].
split;[rewrite <-G;exact Sp|split;[rewrite <-G;exact Fp|]].
split;[exact Low|split;[exact High|split;[rewrite <-G;exact Globals|]]].
split;[exact(eq_trans A (Old 168 (or_introl eq_refl)))|split;[exact(eq_trans B (Old 176 (or_intror eq_refl)))|]].
split;[rewrite Outer,BindingExit;reflexivity|].
split.
2:{ intro Q;change(quiet_transfer endc m);eapply constructed_generic_quiet;[exact Cv|exact(quiet_arguments_at_binding s v Q Slots)|exact Args|exact Fn|exact Sp|exact Fp|exact Order|exact Typed|exact Body]. }
intros a [LowCell|[HighCell Away]].
- change(memory endc a=memory s a);rewrite Outside by(left;lia).
change(memory v a=memory s a);apply Frame;intros off Member Eq;subst a.
assert(Bound:off<=216)by(cbn in Member;intuition lia).
rewrite frame_slot_offset in LowCell by(change(dimword 64)with 18446744073709551616;lia);lia.
- change(memory endc a=memory s a);rewrite Outside by(right;lia).
change(memory v a=memory s a);apply Frame;exact Away.
Qed.
End Qzf6f.

Module Qzf70.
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
Import Qzb Qz1e Qz12c Qz12b Qz190 Qz136 Qz960 Qz4ff.
Import Qz423 Qz1ba Qz9c Qzb4 Qz22 Qz8e.
Import Qz972 Qz277 Qz27c Qz99 Qzc7 Qz1d0 Qza8 Qz278.
Import Qz982 Qze06 Qz27b Qza1 Qza2 Qz4fe Qz2ce Qz36b Qz1db Qz209 Qzb0 Qz250 Qz34d Qz311.
Import Qze08 Qz2d2 Qz2d0 Qz96 Qz18e Qz373 Qz9d Qz372 Qz2c6 Qz352.
Import Qz1d1 Qz2e3 Qz24e Qz1d8 Qz128.
Definition open_mark(p:prog 64):=match p with Seq(panLang.Call _ f _) _=>bool_decide(f=strlit "frame_open")|_=>false end.
Definition open_keys:=[strlit "cm";strlit "kind"].
Definition start_program:=function_body guestFn_start_child.
Definition open_target:=match prefix_target open_mark open_keys start_program with Some target=>target|None=>panLang.Skip end.


Definition open_arguments:=[Var Local(strlit "cm");Var Local(strlit "kind")]:list(exp 64).










Import Qzd9 Qz1d6 Qz1c4.
End Qzf70.

Module Qzf71.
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
Import Qzb Qz1e Qz12c Qz12b Qz190 Qz960 Qz4ff.
Import Qz423 Qz1ba Qz9c Qzb4 Qz22 Qz8e.
Import Qz972 Qz277 Qz99 Qzc7 Qz1d0 Qza8 Qz278.
Import Qz982 Qze06 Qza1 Qza2 Qz4fe Qz2ce Qz36b Qz1db Qz209 Qzb0 Qz250 Qz34d Qz311.
Import Qze08 Qz2d2 Qz2d0 Qz96 Qz18e Qz373 Qz9d Qz372 Qz2c6 Qz352.
Import Qz1d1 Qz2e3 Qz24e Qz1d8 Qz128.
Import Qzf70 Qz27b Qz27c Qzd9 Qz136.
Import Qz37e Qz2d4 Qz769 Qz981.
Import Qza0.
Lemma reached_launch_and_exit {F} root(start s t:state 64 F)m ret :
code s=guest_table ->has_word s(strlit "cm")m ->reached root start launch_tail s ->
evaluate(launch_tail,s)=(Some(panSem.Return ret),t) ->
exists entry pushed value,reached root start(function_body guestFn_start_child)entry /\
evaluate(function_body guestFn_start_child,entry)=(Some(panSem.Return value),pushed) /\
state_frame t=state_frame pushed /\state_frame entry=state_frame s /\has_word entry(strlit "cm")m /\has_word entry(strlit "kind")(n2w 1) /\
scalar_locals entry resume_args /\ (forall n,has_word s(strlit "out_size")n ->has_word entry(strlit "out_size")n).
Proof.
intros C Cm Site E.
change(evaluate(Seq(discard "start_child" launch_args)(panLang.Return(panLang.Const(n2w 1))),s)=(Some(panSem.Return ret),t)) in E.
destruct(call_then_return _ _ _ _ _ _ E) as(vs & p & ls & rt & rv & z & A & L & Body & Exit).
rewrite evaluate_eqn in Exit;cbn [evaluate_body eval]in Exit;injection Exit as _ <-.
assert(Tick:clock s<>0).
{ destruct(seq_return_after _ _ _ _ _ (frame_statement_exit (discard "start_child" launch_args) eq_refl) E) as(mid & Call & _).
intro Z;rewrite evaluate_eqn in Call;cbn [discard evaluate_body] in Call;rewrite A,L,Z in Call;discriminate. }
assert(Enter:Qz1d0.entry_call s (strlit "start_child")launch_args p ls rt) by(exists vs;auto).
assert(Here:reached root start p(set_locals ls(dec_clock s))).
{ eapply reached_child;[eapply reached_child;[exact Site|apply seq_left_run]|apply(called_run _ _ _ _ _ _ _ Enter)]. }
pose proof(start_scalar_inputs s vs p ls rt C L) as Keys.
cbn [launch_args launch_tail MessageFields.local_arg extra.OPT_MMAP eval] in A.
change(eval s (Var Local(strlit "cm"))) with (FLOOKUP(locals s)(strlit "cm")) in A;rewrite Cm in A.
repeat lazymatch type of A with context[FLOOKUP(locals s)?k]=>destruct(FLOOKUP(locals s)k) eqn:? in A;[|discriminate A] end.
unfold lookup_code in L;rewrite C in L.
assert(Fn:FLOOKUP guest_table(strlit "start_child")=Some(List.map(fun key=>(strlit key,One))
["cm";"kind";"child_mark";"child_mem_mark";"new_account_charged";"out_start";"out_size";"contract_address"],(start_program,One))) by(vm_compute;reflexivity).
rewrite Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
injection A as <-.
lazymatch type of Body with evaluate(_,?st)=_=>set(entry:=st) in * end.
exists entry,z,rv;split;[exact Here|split;[exact Body|split;[reflexivity|split;[reflexivity|split;[reflexivity|split;[reflexivity|split;[exact Keys|]]]]]]].
intros n Out;unfold has_word in Out.
match goal with Q:FLOOKUP(locals s)(strlit "out_size")=Some ?v |- _=>
change(Some v=Some(ValWord n));congruence end.
Qed.
End Qzf71.

Module Qzf72.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import extra.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzd Qzf Qzb Qzc4 Qz1d8 Qz2d4 Qz1d0 Qzf70 Qza1 Qz99 Qzc7 Qz171 Qz9c5.
Open Scope N_scope.
Local Opaque evaluate.
Theorem ordinary_open_caller {F} root(start s t:state 64 F) msg ret:
reached root start(function_body guestFn_start_child)s ->has_word s(strlit "cm")msg ->
has_word s(strlit "kind")(n2w 1) ->scalar_locals s resume_args ->
evaluate(function_body guestFn_start_child,s)=(Some(panSem.Return ret),t) ->
exists u last,reached root start open_target u /\evaluate(open_target,u)=(Some(panSem.Return ret),last) /\
memory_globals u=memory_globals s /\memory_globals t=memory_globals last /\
has_word u(strlit "cm")msg /\has_word u(strlit "kind")(n2w 1) /\scalar_locals u(strlit "csnap"::resume_args).
Proof.
intros Site M K Scalars E.
destruct(returned_decl _ _ _ _ _ _ _ E)as(v & last & [= <-] & Body & ->).
set(u:=set_var(strlit "csnap")(ValWord(n2w 0))s)in *.
assert(Mu:has_word u(strlit "cm")msg /\has_word u(strlit "kind")(n2w 1))
by(unfold u,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto).
assert(P:evaluate(child_prelude,u)=(None,u)).
{ rewrite evaluate_eqn;cbn [child_prelude function_body guestFn_start_child body evaluate_body eval];rewrite(proj2 Mu).
change(negb(bool_decide((if bool_decide(n2w 1=n2w 2:>word 64)then n2w 1 else n2w 0)=n2w 0:>word 64)))with false.
rewrite evaluate_eqn;reflexivity. }
destruct(seq_return_after child_prelude _ u last ret (fun a b x Bad=>falls_through_sound child_prelude eq_refl a b _ Bad) Body)
as(z & First & Guard);rewrite P in First;injection First as <-.
lazymatch type of Guard with evaluate(Seq ?g ?q,_)=_=>pose proof(raise_guard_passed g q _ _ _ eq_refl Guard)as Pass end.
destruct(after_raise_guard _ _ _ _ _ _ _ Guard)as(_ & Tail).
rewrite evaluate_eqn in Tail;cbn [evaluate_body]in Tail;rewrite fix_clock_evaluate,(evaluate_eqn panLang.Skip)in Tail.
exists u,last;split.
- eapply reached_child;[|apply(seq_right_run panLang.Skip);rewrite evaluate_eqn;reflexivity].
eapply reached_child;[|exact(seq_right_run _ _ _ _ Pass)].
eapply reached_child;[|exact(seq_right_run _ _ _ _ P)].
eapply reached_child;[exact Site|apply dec_run;reflexivity].
- split;[exact Tail|split;[reflexivity|split;[reflexivity|split;[exact(proj1 Mu)|split;[exact(proj2 Mu)|]]]]].
intros key [<-|In].
+ exists(n2w 0);unfold u,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
+ destruct(Scalars key In)as(w & Val);exists w;unfold u,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE.
destruct(decide _)as[Eq|Diff];[subst key;cbn [resume_args List.map List.In]in In;intuition discriminate|exact Val].
Qed.
End Qzf72.

Module Qzf73.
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
Import Qzef5 Qz1d8 Qzd9 Qzf71 Qzf72 Qza0 Qzf70 Qz2d4 Qz1d5 Qz27c Qz2f5 MessageFields.
Theorem launch_open_and_resume {F} root(start s t:state 64 F) m ret:
code start=guest_table ->has_word s(strlit "cm")m ->reached root start Qz27b.launch_tail s ->
evaluate(Qz27b.launch_tail,s)=(Some(panSem.Return ret),t) ->
exists en opened frame ready endcall rv,reached root start(function_body guestFn_frame_open)en /\has_word en(strlit "msg")m /\has_word en(strlit "kind")(n2w 1) /\memory_globals en=memory_globals s /\
evaluate(function_body guestFn_frame_open,en)=(Some(panSem.Return frame),opened) /\
reached root start after_open ready /\state_frame ready=state_frame opened /\scalar_locals ready(strlit "csnap"::resume_args) /\
evaluate(after_open,ready)=(Some(panSem.Return rv),endcall) /\memory_globals t=memory_globals endcall.
Proof.
intros C0 Cm0 Site Exec;pose proof(path_code _ _ C0 _ _ Site)as C;destruct(reached_launch_and_exit root start s t m ret C Cm0 Site Exec)as(st & pushed & rv & Reach & Child & End & EntryFrame & Mc & Kind & Keys & _).
destruct(ordinary_open_caller root start st pushed m rv Reach Mc Kind Keys Child)as(caller & endcall & At & Run & Data & Exit & Cm & K & Scalars).
assert(Cc:code caller=guest_table)by(exact(path_code _ _ C0 _ _ At)).
change(evaluate(Seq(discard "frame_open" open_arguments)after_open,caller)=(Some(panSem.Return rv),endcall))in Run.
change(reached root start(Seq(discard "frame_open" open_arguments)after_open)caller)in At.
destruct(call_then_return _ _ _ _ _ _ Run)as(vs & p & ls & sh & value & opened & Args & Look & Call & Rest).
pose proof(returning_discard_normal _ _ _ _ _ _ _ _ _ _ _ _ Run Args Look Call)as Normal.
assert(Tick:clock caller<>0).
{ intro Z;rewrite evaluate_eqn in Normal;cbn [discard evaluate_body]in Normal;rewrite Args,Look,Z in Normal;discriminate. }
assert(Enter:Qz1d0.entry_call caller(strlit "frame_open")open_arguments p ls sh)by(exists vs;auto).
pose proof(reached_child _ _ _ _ _ _ (reached_child _ _ _ _ _ _ At (seq_left_run _ _ _))(called_run _ _ _ _ _ _ _ Enter))as Reach0.
cbn [open_arguments extra.OPT_MMAP eval]in Args;rewrite Cm,K in Args;injection Args as <-.
unfold lookup_code in Look;rewrite Cc,frame_open_lookup in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate].
lazymatch type of Call with evaluate(_,?e)=_=>set(entry:=e)in * end.
lazymatch type of Rest with evaluate(_,?r)=_=>set(ready:=r)in * end.
exists entry,opened,value,ready,endcall,rv;split;[exact Reach0|split;[reflexivity|split;[reflexivity|split;[|split;[exact Call|]]]]].
- change(memory_globals caller=memory_globals s);exact(eq_trans Data(f_equal (@memory_globals _)EntryFrame)).
- split;[exact(reached_child _ _ _ _ _ _ At(seq_right_run _ _ _ _ Normal))|split;[reflexivity|split;[exact Scalars|split;[exact Rest|exact(eq_trans (f_equal (@memory_globals _)End) Exit)]]]].
Qed.
End Qzf73.

Module Qzf74.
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
Lemma linked_header_below_scratch {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first ev a b:
linked_driver_memory s bs pl rows n bo arr tx log builder msg fence first ev a b ->
forall off,off=168 \/off=176 ->w2n(load_table(memory s)ev off)+32<=scratchStart.
Proof.
intros(G & (h & Rows) & A & B).
destruct(rebase_child_rows s bs pl rows n bo arr tx log builder msg fence first ev h a b G Rows A B)as(hp & H & Al & Limit & Pa & Pb & Wa & Wb & Ra & Rb & _).
assert(Bound:forall r,truncate_row s hp r ->w2n(table_address r)+88<=w2n hp).
{ intros r ((Base & Width & Wide & Rep) & _);exact(proj2(proj2(reusable_table_contents_segments s hp _ _ _ _ Rep Base Wide _ _ (or_introl(conj eq_refl eq_refl))))). }
change(w2n hp<=scratchStart)in Limit;intros off[->| ->];[rewrite <-Pa;pose proof(Bound _ Ra)|rewrite <-Pb;pose proof(Bound _ Rb)];lia.
Qed.
Import Qzf68 Qzee1 Qzf69 Qza0 Qza1 Qzf6f Qzf73 Qzf38.
Theorem generic_open_framed_continuation input ctxt s0 k s t ev rec tail bs pl rows n bo arr tx log builder rootmsg fence first a b:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->
let start:=set_clock k s0 in reached Qz15.entry_call start begin_generic s ->
FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->guest_arenas s ->child_arena s rec ->separated_records ev rec tail ->
linked_driver_memory s bs pl rows n bo arr tx log builder rootmsg fence first ev a b ->
evaluate(begin_generic,s)=(Some(panSem.Return(ValWord(n2w 1))),t) ->
exists en opened child,reached begin_generic s(function_body guestFn_frame_open)en /\reached Qz15.entry_call start(function_body guestFn_frame_open)en /\evaluate(function_body guestFn_frame_open,en)=(Some(panSem.Return(ValWord child)),opened) /\
FLOOKUP(globals opened)(strlit "ev")=Some(ValWord child) /\frame_record child /\w2n child+280<=w2n ev /\
saved_table opened child 168 264 /\saved_table opened child 176 272 /\(exists childrec,scratchStart<=w2n childrec /\w2n childrec+104<=w2n child /\startup_stack opened child childrec) /\linked_driver_memory opened bs pl rows n bo arr tx log builder rootmsg fence first child a b /\
exists ready endcall rv,reached begin_generic s Qz2d4.after_open ready /\state_frame ready=state_frame opened /\Qz2d4.scalar_locals ready(strlit "csnap"::Qz2d4.resume_args) /\evaluate(Qz2d4.after_open,ready)=(Some(panSem.Return rv),endcall) /\memory_globals t=memory_globals endcall /\(forall addr,w2n ev<=w2n addr ->(forall off,List.In off [144;152;216] ->addr<>(ev+n2w off)%w) ->memory ready addr=memory s addr) /\exists cm,gas_cell ready child 112=panSem.Word cm /\w2n child+280<=w2n cm /\w2n cm+176<=dimword 64 /\(quiet_generic_arguments s ->quiet_transfer ready cm).
Proof.
intros D start Site Ev (hp & fp & sp & (Hp & Fp & Sp) & Order) Ar Geo Group Run.
pose proof(linked_header_below_scratch s bs pl rows n bo arr tx log builder rootmsg fence first ev a b Group)as Tabs.
assert(C:code start=guest_table)by exact(evaluate_decls_functions _ guestAst s0 D).
assert(Map:mapped start)by(split;[exact C|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ Map Site)as Ms.
destruct(installed_frame_words input ctxt s0 k _ _ _ (strlit "evm_empty") D Site (or_introl eq_refl))as(empty & Empty).
destruct(returning_generic_launch_message s t ev rec tail empty (proj1 Ms) Ev Empty Ar Geo Run)
as(site & last & msg & fp' & sp' & R & Launch & Cm & Valid & S & Fp' & Low & High & G & Addr & Stor & Outer & Keep & Qmsg).
rewrite Fp in Fp';injection Fp' as <-;rewrite Sp in S;injection S as <-.
pose proof(reached_trans _ _ _ _ _ _ Site R)as At.
destruct(launch_open_and_resume begin_generic s site last msg _ (proj1 Ms) Cm R Launch)
as(en & opened & frame & ready & endcall & rv & LocalOpen & M & K & Data & Open & After & AF & Scalars & Resumed & Last).
pose proof(reached_trans _ _ _ _ _ _ Site LocalOpen)as Reach.
assert(Mem:memory en=memory site)by exact(f_equal fst Data).
assert(Gen:globals en=globals s |+ (strlit "scratch_ptr",ValWord msg))by(rewrite <-G;exact(f_equal snd Data)).
assert(Ee:FLOOKUP(globals en)(strlit "ev")=Some(ValWord ev))by(rewrite Gen,FLOOKUP_UPDATE;exact Ev).
assert(P:arena_pointers en hp fp msg)by(unfold arena_pointers;rewrite Gen,!FLOOKUP_UPDATE;auto).
assert(Ord:ordered_arenas hp fp msg).
{ destruct Order as(B1 & B2 & B3 & B4 & B5 & H & F & _).
assert(Align:aligned 3 msg=true)by(apply ordinary_aligned_cell;rewrite(proj2 Ms)in Valid;exact Valid).
unfold ordered_arenas;repeat split;assumption ||lia. }
assert(Room:w2n msg+176<=dimword 64)by(pose proof(w2n_lt sp);lia).
assert(A:load_table(memory en)msg 152=load_table(memory s)ev 168).
{ unfold load_table;rewrite Mem;unfold gas_cell in Addr;rewrite Addr;reflexivity. }
assert(B:load_table(memory en)msg 160=load_table(memory s)ev 176).
{ unfold load_table;rewrite Mem;unfold gas_cell in Stor;rewrite Stor;reflexivity. }
pose proof Order as(_ & Limit & Floor & _).
assert(Dom:memaddrs en=memaddrs s)by(rewrite(reached_domain _ _ _ _ Reach),(reached_domain _ _ _ _ Site);reflexivity).
assert(Endian:be en=be s)by(rewrite(reached_byte_order _ _ _ _ Reach),(reached_byte_order _ _ _ _ Site);reflexivity).
pose proof P as(_ & Fe & Se).
pose proof(path_mapped _ _ _ _ Map Reach)as Me.
pose proof(returned_frame_open_length en opened ev msg fp msg _ frame Me Ee M Fe Se Low (or_intror(N.le_refl _)) Room (load_cell_word en msg 120) Open)as CodeRoom.
assert(Em:empty_word en)by(exact(installed_frame_words input ctxt s0 k _ _ en (strlit "evm_empty") D Reach (or_introl eq_refl))).
assert(Cont:continuation_word en)by(exact(installed_frame_words input ctxt s0 k _ _ en (strlit "cur_cont") D Reach ltac:(cbn;auto))).
destruct(opening_heap_frame en opened ev (n2w 1) msg hp fp msg frame Me Em P Ord (or_intror(N.le_refl _)) Room CodeRoom Ee Cont K M Open)as(Hend & Old & _).
assert(Before:w2n msg<=w2n ev).
{ destruct Ar as(f & top & _ & T & _ & Cl);rewrite Sp in T;injection T as <-;destruct Geo as(_ & Gap & _);lia. }
destruct(frame_open_separation en opened ev fp msg frame (proj1 Me) Ee Fe Se Floor Low Before (proj1 Geo) Open)as(child & -> & Fr & End & SeparatedRanges).
destruct(older_opened_snapshots input ctxt s0 k en opened msg (n2w 1) (ValWord child) hp fp msg D Reach K M
ltac:(unfold arena_pointers;rewrite Gen,!FLOOKUP_UPDATE;auto) Ord (N.le_refl _) Room CodeRoom
ltac:(intros i [->| ->];[rewrite A;apply Tabs;auto|rewrite B;apply Tabs;auto]) Open)
as(child2 & [= <-] & Active & (H1 & H2) & S1 & S2).
destruct(frame_open_disjoint_memory en opened ev (n2w 1) msg fp msg _ _ _ _ Me Ee Cont K M Fe Se Low (or_intror(N.le_refl _)) Room (load_cell_word en msg 120) CodeRoom (load_cell_word en msg 40) (load_cell_word en msg 48) Open)as(other & Far & [= <-] & _ & _ & Ptr & _).
exists en,opened,child;split;[exact LocalOpen|];split;[exact Reach|split;[exact Open|split;[exact Active|split;[exact Fr|split]]]].
- lia.
- split;[exact S1|split;[exact S2|split]].
{ pose proof(open_preserves_arenas en opened _ Me (ex_intro _ hp(ex_intro _ fp(ex_intro _ msg(conj P Ord)))) Open Logic.I)as Post.
destruct(opened_placed_stack en opened ev (n2w 1) msg fp msg _ _ Me Em Ee Cont K M Fe Se Low (or_intror(N.le_refl _)) Room (load_cell_word en msg 120) CodeRoom Open Post)as(cc & cr & [= <-] & Act & Cur & Bottom & Gap & Stack & _).
exists cr;split;[exact Bottom|split;[exact Gap|split;[exact Act|split;[exact Cur|split;[exact(global_word_after _ _ _ _ (strlit "evm_empty") Em Open)|exact Stack]]]]]. }
split.
2:{ exists ready,endcall,rv;split;[exact After|split;[exact AF|split;[exact Scalars|split;[exact Resumed|split;[exact(eq_trans(f_equal (@memory_globals _)Outer) Last)|]]]]].
split.
2:{ exists msg;split;[change(gas_cell(state_frame ready)child 112=panSem.Word msg);rewrite AF;exact Ptr|split;[exact End|split;[exact Room|]]].
intro Q;change(quiet_transfer(state_frame ready)msg);rewrite AF;change(quiet_transfer opened msg).
apply(upper_quiet_transfer site opened msg (w2n msg) Room (N.le_refl _));[rewrite(proj1(evaluate_invariants _ _ _ _ Open)),(reached_domain _ _ _ _ LocalOpen),(reached_domain _ _ _ _ R);reflexivity|intros x Hi;rewrite(Far Em x Hi),Mem;reflexivity|exact(Qmsg Q)]. }
intros addr H Away;pose proof(f_equal (@memory_globals _) AF)as Frozen;change(memory_globals ready=memory_globals opened)in Frozen;rewrite(f_equal fst Frozen:memory ready=memory opened),(Far Em addr ltac:(lia)),Mem;apply Keep;auto. }
assert(Keys:forall key,List.In key [strlit "bs";strlit "ts"] ->FLOOKUP(globals opened)key=FLOOKUP(globals s)key).
{ intros key In;assert(Full:List.In key(map strlit ["bs";"ts";"heap_ptr"]))by(destruct In as[<-|[<-|[]]];cbn;auto);pose proof((proj1(forallb_forall _ _))opening_group_keys key Full)as Checked;apply andb_true_iff in Checked as(_ & Bound);rewrite(full_globals_sound key _ (preserves_key_sound key 10) _ Bound en opened _ (proj1 Me) Open),Gen;destruct In as[<-|[<-|[]]];rewrite FLOOKUP_UPDATE;reflexivity. }
pose proof(evaluate_invariants _ _ _ _ Open)as(Do & _ & By & _).
apply(opened_shared_child_memory s opened bs pl rows n bo arr tx log builder rootmsg fence first ev child a b Group Fr);[intros h H;unfold heap_ptr_at in H;rewrite Hp in H;injection H as <-;exact Hend|apply Keys;cbn;auto|apply Keys;cbn;auto|congruence|congruence| |congruence|congruence].
intros addr Small;rewrite Old,Mem;[apply Keep;left;lia|exact Small].
Qed.
End Qzf74.

Module Qzf75.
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
Import Qzf4d Qzf4f Qzf4b Qzf56 Qzf54 Qzf40 Qzf0e.
Import Qzf57.
Import Qz310 Qz342 Qz33f Qz7ad Qzf58.
Import Qzf59.
Import Qz30f Qz248 Qz351 Qz350 Qzf5a Qz33d Qz33e Qzf5b Qz50f.
Import Qzf5c Qzf5d Qzf11 Qze73.
Import Qzf5f Qzf5e Qz477 Qz314 Qze32 Qz18f.
Import Qzf60 Qzf62 Qzc4.
Import Qzf63 Qzf14 Qzf1f Qzf33 Qzf38 Qzd81.
Import Qz769 Qzf64.
Definition kept_warm_handles {F}(s t:state 64 F)child:=
load_table(memory t)child 168=load_table(memory s)child 168 /\load_table(memory t)child 176=load_table(memory s)child 176.
End Qzf75.

Module Qzf76.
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
Import Qz36b Qzf34 Qzf39 Qzf75 Qz362 Qz4f8 Qzda1.
Definition above_active_frame {F}(s t:state 64 F)(ev:word 64):=forall addr,w2n ev+280<=w2n addr ->memory t addr=memory s addr.
Lemma above_field_disjoint (ev addr:word 64) off:w2n ev+280<=w2n addr ->off<280 ->addr<>(ev+n2w off)%w.
Proof. intros Low Small E;apply(f_equal (@w2n 64))in E;rewrite frame_slot_offset in E by(pose proof(w2n_lt addr);lia);lia. Qed.
Lemma above_frame_keeps_handles {F}(s t:state 64 F)ev root:
above_active_frame s t ev ->frame_record root ->w2n ev+280<=w2n root ->kept_warm_handles s t root.
Proof.
intros High(_ & Room & _) Order;change(w2n root+280<=2965299200)in Room;split;unfold Qz769.load_table;f_equal;apply High;rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
Lemma slot_above_frame {F}(s t:state 64 F)f args p ls rt ev r:
member_name mark_slot_helpers f=true ->mapped s ->active_child s ev ->
Qz1d0.entry_call s f args p ls rt ->evaluate(p,set_locals ls(dec_clock s))=(r,t) ->above_active_frame s t ev.
Proof.
intros Name M Ev Enter Run;set(en:=set_locals ls(dec_clock s))in *.
destruct mark_slot_programs as(Calls & Globals).
pose proof Enter as(vs & A & Look & _);rewrite(proj1 M)in Look.
pose proof(slot_calls_checked _ _ Calls f vs p ls rt Name Look)as Check.
assert(Keep:forall addr,(forall i,List.In i mark_safe_slots ->addr<>(ev+n2w i)%w) ->memory t addr=memory s addr).
{ intros addr Away;pose proof(frame_slots_separate p en ev _ _ addr (proj1 M) Ev (slot_globals_checked _ _ Globals) (slot_calls_checked _ _ Calls) Check Away)as Safe.
exact(run_memory_cell p en addr (proj1 M) Safe (p,en)(reached_root _ _) (Qz256.checked_callee _ _ _ _ _ _ (proj1 M) Enter) r t Run). }
intros addr High;apply Keep;intros i [<-|[<-|[<-|[<-|[]]]]];apply above_field_disjoint;lia.
Qed.
Lemma pop_above_frame {F}(s t:state 64 F)ev r:
mapped s ->active_child s ev ->frame_record ev ->evaluate(function_body guestFn_stack_pop,s)=(r,t) ->finish_or_error r ->above_active_frame s t ev.
Proof.
intros M Ev Fr Run Flow.
assert(Keep:forall addr,addr<>(ev+n2w 16)%w ->memory t addr=memory s addr).
{ destruct r as[[| | | |rv|tag exn|evt]|];try contradiction Flow.
- destruct(active_frame_read s ev 16 M Fr Ev ltac:(lia) eq_refl)as(sp & Read).
exact(proj2(proj2(stack_pop_frame s t ev sp rv Ev Read Run))).
- intros;now rewrite(f_equal fst(pop_exception_memory s t tag exn (proj1 M) Run):memory t=memory s). }
intros addr High;apply Keep;apply above_field_disjoint;lia.
Qed.
Lemma push_above_frame {F}(s t:state 64 F)ev r:mapped s ->frame_record ev ->active_child s ev ->placed_stack s ev ->
(forall v,FLOOKUP(locals s)(strlit "v")=Some v ->N.of_nat(List.length(flatten v))<=4) ->
evaluate(function_body guestFn_stack_push,s)=(r,t) ->finish_or_error r ->above_active_frame s t ev.
Proof.
intros M Fr Ev Stack Width Run Flow addr High.
destruct Stack as(base & sp & cap & fp & top & B & Sp & Cap & Size & Limit & Low & Gap & Hptr & Bottom & Floor & Ordered & Top).
assert(Free:away_stack_fields ev addr)by(intros i [<-|[<-|[<-|[]]]];apply above_field_disjoint;lia).
destruct r as[[| | | |rv|tag exn|evt]|];try contradiction Flow.
- destruct(N.lt_ge_cases(w2n sp)(w2n cap))as[Room|Full].
+ apply(returning_stack_push_frame s t ev base cap sp rv M Fr Ev B Sp Cap Room (proj2 Limit) ltac:(pose proof(w2n_lt ev);lia) Width Run);[right;lia|apply Free;cbn;auto].
+ destruct(N.lt_ge_cases(w2n cap)1024)as[Grow|Max].
* exact(proj1(grown_push_above_and_fields s t ev sp cap fp top rv M Fr Ev Sp Cap Hptr Bottom Floor Ordered ltac:(lia) ltac:(lia) Width Run) addr ltac:(lia) Free).
* destruct(full_stack_exit s t ev sp cap _ M Fr Ev Sp Cap Max Full Run)as([Bad|Bad] & _);discriminate Bad.
- change(tag=strlit "EvmErr")in Flow;subst tag;destruct(caught_stack_push s t ev sp cap exn M Fr Ev Sp Cap Size (proj2 Limit) Run)as(_ & _ & Eq);now rewrite(f_equal fst Eq:memory t=memory s).
Qed.
End Qzf76.

Module Qzf77.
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
Import Qz258 Qz18e Qzf0c Qzecf Qzf0e Qzdff Qze0d Qzf14 Qzf64 Qzf65 Qzf33 Qzf11 Qzddd Qzf67 Qz257 ProtectedGlobal Qza12 Qza0c Qza0f Qze32.
Import Qzd9f Qzf02 Qzf01 Qz2d4 MessageFields Qzef0 Qzf1f Qzf38.
Import Qzf76.
Theorem resume_framed_linked_stack {F} root(start s t:state 64 F)child rec ret bs pl rows n bo arr tx log builder msg fence first a b:
reached root start after_open s ->mapped s ->frame_record child ->scratchStart<=w2n rec ->w2n rec+104<=w2n child ->
startup_stack s child rec ->linked_driver_memory s bs pl rows n bo arr tx log builder msg fence first child a b ->
scalar_locals s(strlit "csnap"::resume_args) ->evaluate(after_open,s)=(Some(panSem.Return ret),t) ->
exists en last out,reached root start(function_body guestFn_frame_start)en /\mapped en /\
startup_stack en child rec /\linked_driver_memory en bs pl rows n bo arr tx log builder msg fence first child a b /\
evaluate(function_body guestFn_frame_start,en)=(Some(panSem.Return out),last) /\memory_globals t=memory_globals last /\(forall addr,w2n child<=w2n addr ->memory en addr=memory s addr).
Proof.
intros Site M Fr Low Gap (Ev & Cur & Empty & Stack) G Keys Run.
destruct(resume_record_frame root start s t rec ret Site M Cur Keys Run)as(en & last & out & R & Me & Gl & _ & _ & Keep & Body & End).
pose proof(proj1(proj2 Fr))as Roof;change(w2n child+280<=2965299200)in Roof.
assert(Outside:forall addr,w2n addr<w2n rec \/w2n child<=w2n addr ->memory en addr=memory s addr).
{ intros addr Where;apply Keep;intros(off & Size & ->);rewrite frame_slot_offset in Where by(change(dimword 64)with 18446744073709551616;lia);lia. }
assert(Header:forall off,off<=272 ->memory en(child+n2w off)%w=memory s(child+n2w off)%w).
{ intros;apply Outside;right;rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia. }
assert(StackEn:startup_stack en child rec).
{ split;[unfold active_child in *;now rewrite Gl|split;[now rewrite Gl|split;[unfold empty_word in *;now rewrite Gl|]]].
destruct Stack as(base & sp & cap & fp & top & Base & Height & Cap & Rest);exists base,sp,cap,fp,top.
unfold gas_cell in *;rewrite !Header by lia;rewrite Gl;auto. }
exists en,last,out;split;[exact R|split;[exact Me|split;[exact StackEn|split;[|split;[exact Body|split;[exact End|intros addr Hi;apply Outside;right;lia]]]]]].
apply(opened_shared_child_memory s en bs pl rows n bo arr tx log builder msg fence first child child a b G Fr).
- intros hp H;unfold heap_ptr_at in *;now rewrite Gl.
- now rewrite Gl.
- now rewrite Gl.
- rewrite(reached_domain _ _ _ _ R),(reached_domain _ _ _ _ Site);reflexivity.
- rewrite(reached_byte_order _ _ _ _ R),(reached_byte_order _ _ _ _ Site);reflexivity.
- intros addr Hi;apply Outside;left;lia.
- unfold load_table;rewrite Header by lia;reflexivity.
- unfold load_table;rewrite Header by lia;reflexivity.
Qed.
End Qzf77.

Module Qzf78.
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
Import Qzf68 Qzf69 Qzee1.
Theorem generic_start_framed_memory input ctxt s0 k s t ev rec tail bs pl rows n bo arr tx log builder rootmsg fence first a b:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->
let start:=set_clock k s0 in reached Qz15.entry_call start begin_generic s ->
FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->guest_arenas s ->child_arena s rec ->separated_records ev rec tail ->
linked_driver_memory s bs pl rows n bo arr tx log builder rootmsg fence first ev a b ->
evaluate(begin_generic,s)=(Some(panSem.Return(ValWord(n2w 1))),t) ->
exists head last out child cr,reached begin_generic s(function_body guestFn_frame_start)head /\
frame_record child /\w2n child+280<=w2n ev /\scratchStart<=w2n cr /\w2n cr+104<=w2n child /\
linked_frame_state head child cr bs pl rows n bo arr tx log builder rootmsg fence first a b /\
evaluate(function_body guestFn_frame_start,head)=(Some(panSem.Return out),last) /\memory_globals t=memory_globals last /\(forall addr,w2n ev<=w2n addr ->(forall off,List.In off [144;152;216] ->addr<>(ev+n2w off)%w) ->memory head addr=memory s addr) /\(quiet_generic_arguments s -> quiet_transfer head (load_table(memory head)child 112)).
Proof.
intros D start Site Ev Arenas Ar Geo G Run.
destruct(generic_open_framed_continuation input ctxt s0 k s t ev rec tail bs pl rows n bo arr tx log builder rootmsg fence first a b D Site Ev Arenas Ar Geo G Run)as(en & opened & child & _ & _ & Open & Active & Fr & SeparatedRanges & _ & _ & (cr & Low & Gap & Stack) & Rows & ready & endcall & rv & After & AF & Scalars & Resumed & Last & HighReady & cm & Ptr & Csep & Room & Qready).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
destruct(linked_frame_transfer opened ready child cr bs pl rows n bo arr tx log builder rootmsg fence first a b AF (conj Stack Rows))as(St & Gr).
destruct(resume_framed_linked_stack begin_generic s ready endcall child cr rv bs pl rows n bo arr tx log builder rootmsg fence first a b After (path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Site After))Fr Low Gap St Gr Scalars Resumed)as(head & last & out & R & Map & S & Gout & Body & End & HighHead).
exists head,last,out,child,cr;refine(conj R(conj Fr(conj SeparatedRanges(conj Low(conj Gap(conj(conj S Gout)(conj Body(conj(eq_trans Last End) _)))))))).
split;[intros addr H Away;rewrite(HighHead addr ltac:(lia));exact(HighReady addr H Away)|].
intro Q;assert(Key:load_table(memory head)child 112=cm).
{ unfold load_table;rewrite HighHead.
- unfold gas_cell in Ptr;now rewrite Ptr.
- pose proof(proj1(proj2 Fr))as Roof;change(w2n child+280<=2965299200)in Roof;rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia. }
rewrite Key;apply(upper_quiet_transfer ready head cm (w2n child) Room ltac:(lia));[rewrite(reached_domain _ _ _ _ R),(reached_domain _ _ _ _ After);reflexivity|exact HighHead|exact(Qready Q)].
Qed.
End Qzf78.

Module Qzf79.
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
Import Qza1 Qz2d2 Qz1e Qz2c6.
Import Qz2d0 Qz2d4 Qz373.
Import Qz375 Qz202 Qza0 Qz378 Qz36a Qz36b Qz352.
Import Qz4b9 Qz4bc Qz285 Qz2e8.
Import Qz4bb.
Import Qzb04 Qz277 Qz137.
Definition dispatch_guard:=match prologue_dispatch with Dec _ _ _ (Seq g _)=>g|_=>panLang.Skip end.
Lemma lookup_no_action {F}(s t:state 64 F):code s=guest_table ->
evaluate(lookup_branch,s)=(None,t) ->memory_globals t=memory_globals s.
Proof.
intros C E;rewrite evaluate_eqn in E;cbn [lookup_branch prologue_dispatch prologue function_body guestFn_frame_prologue body evaluate_body]in E.
destruct(extra.OPT_MMAP _ _)as[vs|]in E;[|discriminate E].
unfold lookup_code in E;rewrite C,index_declaration in E;destruct(_ && _)%bool in E;[|discriminate E].
destruct(clock s=?0)in E;[discriminate E|];rewrite fix_clock_evaluate in E.
lazymatch type of E with context[evaluate(function_body guestFn_precompile_index,?st)]=>set(entry:=st)in E end.
destruct(evaluate(function_body guestFn_precompile_index,entry))as[[res|]z]eqn:Run in E;[destruct res|];try discriminate E.
destruct(_ && _)%bool in E;[|discriminate E].
rewrite(evaluate_eqn(If _ _ _))in E;cbn [evaluate_body]in E;destruct(eval _ _)as[[[w]| | ]|]in E;try discriminate E.
destruct(negb _)in E.
- rewrite(evaluate_eqn(Seq _ _))in E;cbn [evaluate_body]in E;rewrite fix_clock_evaluate in E;
destruct(evaluate(If _ _ _,_))as[[o|]u]in E;try discriminate E.
- rewrite(evaluate_eqn panLang.Skip)in E;cbn[evaluate_body]in E;injection E as <-;exact(index_read_only entry z _ C Run).
Qed.
Lemma dispatch_guard_fallthrough {F}(s t:state 64 F):code s=guest_table ->
evaluate(dispatch_guard,s)=(None,t) ->memory_globals t=memory_globals s.
Proof.
intros C E;rewrite evaluate_eqn in E;cbn [dispatch_guard prologue_dispatch prologue function_body guestFn_frame_prologue body evaluate_body]in E.
destruct(eval s _)as[[[w]| | ]|]in E;try discriminate E;destruct(negb _)in E.
- exact(lookup_no_action _ _ C E).
- rewrite(evaluate_eqn panLang.Skip)in E;injection E as <-;reflexivity.
Qed.
Theorem dispatch_zero_return_memory {F}(s t:state 64 F):code s=guest_table ->
evaluate(prologue_dispatch,s)=(Some(panSem.Return(ValWord(n2w 0))),t) ->memory_globals t=memory_globals s.
Proof.
intros C E;destruct(returned_decl _ _ _ _ _ _ _ E)as(v & last & _ & Run & ->).
lazymatch type of Run with evaluate(_,?st)=_=>change(evaluate(Seq dispatch_guard lookup_suffix,st)=(Some(panSem.Return(ValWord(n2w 0))),last))in Run end.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(dispatch_guard,_))as[[res|]u]eqn:Guard in Run.
- injection Run as -> ->;assert(Return:forall st t':state 64 F,forall x,evaluate(dispatch_guard,st)=(Some(panSem.Return x),t') ->x=ValWord(n2w 1)).
{ apply(all_returns_sound literal_one (fun v=>v=ValWord(n2w 1))).
- intros e Q st x Eval;destruct e;try discriminate Q;apply bool_decide_spec in Q;subst;injection Eval;auto.
- reflexivity. }
discriminate(Return _ _ _ Guard).
- exact(eq_trans(lookup_suffix_memory u last _ (eq_trans(evaluate_code_invariant _ _ _ _ Guard) C) Run)(dispatch_guard_fallthrough (set_var (strlit "ca") v s) u C Guard)).
Qed.
End Qzf79.

Module Qzf7a.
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
Import Qza1 Qz2d2 Qz1e Qz2c6.
Import Qz2d0 Qz2d4 Qz373.
Import Qz375 Qz202 Qza0 Qz378 Qz36a Qz36b Qz352.
Import Qz374 Qz2e8.
Definition done_word {F}(s:state 64 F):=exists rec,FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) /\gas_cell s rec 32=panSem.Word(n2w 1).
Lemma done_word_frame {F}(s t:state 64 F):memory_globals t=memory_globals s ->done_word s ->done_word t.
Proof. intros Data(rec & R & V);assert(G:globals t=globals s)by exact(f_equal snd Data);assert(M:memory t=memory s)by exact(f_equal fst Data).
exists rec;unfold gas_cell;rewrite G,M;auto. Qed.
Lemma stopped_has_done_word {F}(s:state 64 F):frame_stopped s ->done_word s.
Proof.
unfold frame_stopped,gas_load,gas_addr;cbn [eval extra.OPT_MMAP];destruct(FLOOKUP(globals s)(strlit "cur_cont"))as[[[rec]| | ]|]eqn:R;try discriminate.
change(eval s(gas_load(strlit "cur_cont")32)=Some(ValWord(n2w 1)) ->done_word s) || idtac.
intro LoadedValue;exists rec;split;[exact R|].
assert(A:eval s(gas_addr(strlit "cur_cont")32)=Some(ValWord(rec+n2w 32)%w))by(apply gas_address_eval;exact R).
assert(V:eval s(gas_load(strlit "cur_cont")32)=Some(ValWord(n2w 1))).
{ unfold gas_load;cbn [eval];rewrite A;cbn [eval extra.OPT_MMAP]in LoadedValue;exact LoadedValue. }
exact(read_cell_word s _ _ _ A V).
Qed.
Lemma startup_tail_choice {F}(s t:state 64 F) ret:
evaluate(startup_tail,s)=(Some(panSem.Return ret),t) ->
done_word t \/(has_word s(strlit "done")(n2w 0) /\memory_globals t=memory_globals s).
Proof.
intro E;cbv [startup_tail function_body guestFn_frame_start body]in E.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in E.
cbn[evaluate_body eval]in E;destruct(FLOOKUP(locals s)(strlit "done"))as[[[w]| | ]|]eqn:D;try discriminate E.
destruct(classical_dec(w=n2w 0))as[->|Nz].
- right;split;[exact D|];cbn in E;rewrite(evaluate_eqn panLang.Skip)in E;cbn[evaluate_body]in E;rewrite(evaluate_eqn(panLang.Return _))in E;cbn[evaluate_body eval]in E;destruct(_<=?_)in E;injection E as _ <-;reflexivity.
- left;cbn [word_cmp ValWord]in E;assert(N:bool_decide(w=n2w 0)=false)by(destruct(bool_decide(w=n2w 0))eqn:Z;[apply bool_decide_spec in Z;contradiction|reflexivity]).
rewrite N in E;change(negb(bool_decide((if negb false then n2w 1 else n2w 0)=n2w 0:>word 64)))with true in E;cbn iota in E.
lazymatch type of E with context[evaluate(Store ?a ?v,s)]=>destruct(evaluate(Store a v,s))as[[o|]u]eqn:Write in E end.
+ injection E as -> _;exfalso;lazymatch type of Write with evaluate(?p,_)=_=>exact(falls_through_sound p eq_refl _ _ _ Write)end.
+ rewrite(evaluate_eqn(panLang.Return _))in E;cbn[evaluate_body eval]in E;destruct(_<=?_)in E;[injection E as _ <-|discriminate E].
assert(Cur:exists rec,FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec)).
{ pose proof Write as Check;rewrite evaluate_eqn in Check;cbn [evaluate_body eval extra.OPT_MMAP]in Check.
destruct(FLOOKUP(globals s)(strlit "cur_cont"))as[[[rec]| | ]|]eqn:R;try discriminate Check;eexists;reflexivity. }
destruct Cur as(rec & R);destruct(stored_word s u (gas_addr(strlit "cur_cont")32)(Const(n2w 1)) _ (n2w 1)(gas_address_eval _ _ _ _ R)eq_refl Write)as(_ & Cell & _).
destruct(store_keeps_bindings _ _ _ _ Write)as(_ & G);exists rec;split;[change(FLOOKUP(globals u)(strlit "cur_cont")=Some(ValWord rec));rewrite G;exact R|exact Cell].
Qed.
End Qzf7a.

Module Qzf7b.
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
Import Qza1 Qz2d2 Qz1e Qz2c6.
Import Qz2d0 Qz2d4 Qz373.
Import Qz375 Qz202 Qza0 Qz378 Qz36a Qz36b Qz352.
Import Qz4b9 Qz4bc Qz285 Qz2e8.
Import Qz4bb.
Import Qzee3 Qzb04 Qzee2 Qzee1.
Import Qzee4 Qzf79 Qzf7a Qz376.
Theorem quiet_start_control {F}(s t:state 64 F) child msg ret:
mapped s ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord child) ->
gas_cell s child 112=panSem.Word msg ->quiet_transfer s msg ->
evaluate(function_body guestFn_frame_start,s)=(Some(panSem.Return ret),t) ->
done_word t \/memory_globals t=memory_globals s.
Proof.
intros M Ev Ptr Quiet Run.
destruct(frame_start_done_path s t ret (proj1 M) Run)as(en & z & before & last & Frame & Ce & Path & Tail & End).
destruct(startup_tail_choice before last ret Tail)as[Marked|(Done & Fall)].
{ left;exact(done_word_frame last t End Marked). }
destruct Path as[(v & Body & Same & Result)|(err & handler & Body & Err & State & Ch & Catch)].
- right;unfold has_word in Done;rewrite Result in Done;injection Done as ->.
assert(Data:memory_globals en=memory_globals s)by exact(f_equal (@memory_globals F) Frame).
assert(Ev':FLOOKUP(globals en)(strlit "ev")=Some(ValWord child))by(change(FLOOKUP(globals(state_frame en))(strlit "ev")=Some(ValWord child));rewrite Frame;exact Ev).
assert(P:gas_cell en child 112=panSem.Word msg)by(change(gas_cell(state_frame en)child 112=panSem.Word msg);rewrite Frame;exact Ptr).
assert(Q:quiet_transfer en msg)by(change(quiet_transfer(state_frame en)msg);rewrite Frame;exact Quiet).
destruct(quiet_prologue_dispatch en z child msg (Some(panSem.Return(ValWord(n2w 0)))) Ce Ev' P Q ltac:(discriminate) Body)
as[(Bad & _)|(mid & out & Prefix & Key & Mid & Dispatch & Post)];[discriminate Bad|].
pose proof(dispatch_zero_return_memory mid out (eq_trans(evaluate_code_invariant _ _ _ _ Prefix) Ce) Dispatch)as Pure.
exact(eq_trans End(eq_trans Fall(eq_trans Same(eq_trans Post(eq_trans Pure(eq_trans Mid Data)))))).
- left;apply(done_word_frame before t(eq_trans End Fall)).
apply(stopped_has_done_word before);exact(frame_error_call_stops handler before Ch Catch).
Qed.
Definition continuing_start_case {F}(head s:state 64 F) msg:=
quiet_start_case s msg \/ (quiet_transfer s msg /\ ~done_word head).
Theorem head_start_memory {F}(head s t:state 64 F) child msg ret:
mapped s ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord child) ->gas_cell s child 112=panSem.Word msg ->
continuing_start_case head s msg ->memory_globals head=memory_globals t ->
evaluate(function_body guestFn_frame_start,s)=(Some(panSem.Return ret),t) ->memory_globals t=memory_globals s.
Proof.
intros M Ev Ptr [(Q & addr & Addr & Miss)|(Q & Active)] Same Run.
- exact(quiet_start_memory s t child msg addr ret M Ev Ptr Q Addr Miss Run).
- destruct(quiet_start_control s t child msg ret M Ev Ptr Q Run)as[Marked|Pure];[exfalso;exact(Active(done_word_frame t head Same Marked))|exact Pure].
Qed.
End Qzf7b.

Module Qzf7c.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz963 Qz279 Qz1dd Qz1d1 Qz24e Qz2da Qz257 Qz37d Qz163 Qza1 Qzf Qzd Qz1d0 Qz490 Qz256 Qzd6 Qz96 Qz136 Qz99 Qz12c Qz981 Qz769.
Open Scope N_scope.
Import Qz986 Qz133 Qz24b Qz15d Qz160 Qzf6b Qze06.
Definition generic_formals:list(varname*shape):=
[(strlit "gas",One);(strlit "reservoir",One);(strlit "value",quad_shape);(strlit "caller",One);
(strlit "to",One);(strlit "code_address",One);(strlit "transfer",One);(strlit "is_static",One);
(strlit "in_start",One);(strlit "in_size",One);(strlit "out_start",One);(strlit "out_size",One);
(strlit "code",One);(strlit "code_n",One);(strlit "disable_pre",One);(strlit "new_account_charged",One)].
Example generic_formals_lookup:FLOOKUP guest_table(strlit "generic_call")=Some(generic_formals,(function_body guestFn_generic_call,One)).
Proof. vm_compute;reflexivity. Qed.

Lemma evaluated_argument_at {F}(s:state 64 F) es vs n e v:
extra.OPT_MMAP(eval s)es=Some vs ->List.nth_error es n=Some e ->eval s e=Some v ->
List.nth_error vs n=Some v.
Proof.
revert vs n;induction es as[|h es IH];intros vs [|n] Run At V;try discriminate At;
cbn [extra.OPT_MMAP] in Run;destruct(eval s h)as[x|]eqn:H;[|discriminate Run| |discriminate Run];
destruct(extra.OPT_MMAP(eval s)es)as[xs|]eqn:T;try discriminate Run;injection Run as <-.
- injection At as ->;rewrite H in V;exact V.
- exact(IH xs n eq_refl At V).
Qed.

Lemma handler_generic_arguments {F} op (s:state 64 F) vs p ls rt:
op=244 \/op=250 ->
extra.OPT_MMAP(eval s)(fst(started_parts(operand_suffix op)))=Some vs ->
lookup_code guest_table(strlit "generic_call")vs=Some(p,(ls,rt)) ->
exists tr addr a b c d size,
FLOOKUP ls(strlit "transfer")=Some(ValWord tr) /\ FLOOKUP ls(strlit "code_address")=Some(ValWord addr) /\
FLOOKUP ls(strlit "value")=Some(quad a b c d) /\ FLOOKUP ls(strlit "out_size")=Some(ValWord size) /\
(tr=n2w 0 \/quad a b c d=zero_value).
Proof.
intros Op Eval L.
assert(Quiet:List.nth_error vs 6=Some(ValWord(n2w 0)) \/List.nth_error vs 2=Some zero_value).
{ destruct Op as[->| ->];[left|right];eapply evaluated_argument_at;[exact Eval|reflexivity|reflexivity|exact Eval|reflexivity|reflexivity]. }
unfold lookup_code in L;rewrite generic_formals_lookup in L;destruct(_ && _)%bool eqn:Check;[|discriminate].
apply Bool.andb_true_iff in Check as(_ & Types);apply bool_decide_spec in Types;unfold generic_formals in Types.
inversion Types as[|? v0 ? ? ty0 tail0];subst;clear Types.
inversion tail0 as[|? v1 ? ? ty1 tail1];subst;clear tail0.
inversion tail1 as[|? v2 ? ? ty2 tail2];subst;clear tail1.
inversion tail2 as[|? v3 ? ? ty3 tail3];subst;clear tail2.
inversion tail3 as[|? v4 ? ? ty4 tail4];subst;clear tail3.
inversion tail4 as[|? v5 ? ? ty5 tail5];subst;clear tail4.
inversion tail5 as[|? v6 ? ? ty6 tail6];subst;clear tail5.
inversion tail6 as[|? v7 ? ? ty7 tail7];subst;clear tail6.
inversion tail7 as[|? v8 ? ? ty8 tail8];subst;clear tail7.
inversion tail8 as[|? v9 ? ? ty9 tail9];subst;clear tail8.
inversion tail9 as[|? v10 ? ? ty10 tail10];subst;clear tail9.
inversion tail10 as[|? v11 ? ? ty11 tail11];subst;clear tail10.
inversion tail11 as[|? v12 ? ? ty12 tail12];subst;clear tail11.
inversion tail12 as[|? v13 ? ? ty13 tail13];subst;clear tail12.
inversion tail13 as[|? v14 ? ? ty14 tail14];subst;clear tail13.
inversion tail14 as[|? v15 ? ? ty15 tail15];subst;clear tail14.
inversion tail15;subst. injection L as <- <- <-.
destruct v5 as[[addr]| |];try discriminate ty5.
destruct v6 as[[tr]| |];try discriminate ty6.
destruct v11 as[[size]| |];try discriminate ty11.
destruct(shape_is_quad v2 (eq_sym ty2))as(a & b & c & d & ->).
exists tr,addr,a,b,c,d,size;repeat split;try reflexivity.
destruct Quiet as[A|B].
- left;change(Some(ValWord tr)=Some(ValWord(n2w 0)))in A;injection A as H;exact H.
- right;change(Some(quad a b c d)=Some zero_value)in B;exact(f_equal (fun opt=>match opt with Some x=>x|None=>zero_value end) B).
Qed.
End Qzf7c.

Module Qzf7d.
Import Base.
Import string.
Import words.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz278 Qz253 Qz24b Qz252 Qz251 Qz24e Qzd Qz1d1 Qz6f Qzeb Qzec Qz1e Qz116 Qzfc Qz127 Qz144.
Open Scope N_scope.
Import finite_map.
Import Qzf Qz279 Qz1d0 Qz1db Qz209.
Local Opaque evaluate source_work guest_table function_body.
Import asm.
Import Qz27a Qzdaa Qzb0 Qza0 Qz34d Qzb.
Definition after_started:prog 64:=Seq
(If (Cmp Equal (Var Local(strlit "started")) (panLang.Const(n2w 0)))
(panLang.Call (Some(None,None)) (strlit "pc_add") [panLang.Const(n2w 1)]) panLang.Skip)
(panLang.Return(panLang.Const(n2w 0))).
Lemma started_skip {F}(s t:state 64 F)ret:
has_word s(strlit "started")(n2w 1) ->
evaluate(after_started,s)=(Some(panSem.Return ret),t) ->t=empty_locals s.
Proof.
intros H E;rewrite evaluate_eqn in E;cbn [after_started evaluate_body]in E.
rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in E;cbn [evaluate_body eval]in E.
unfold has_word in H;rewrite H in E.
change(word_cmp Equal (n2w 1)(n2w 0:word 64))with false in E.
cbn [ValWord] in E;change(bool_decide(n2w 0=n2w 0:>word 64))with true in E.
cbn in E;rewrite(evaluate_eqn panLang.Skip)in E;cbn [evaluate_body]in E.
rewrite evaluate_eqn in E;cbn [evaluate_body eval]in E;destruct(_ <=? _)%N in E;congruence.
Qed.

Import Qzf7c Qz133 Qzee0 Qz15d.
Import Qzf69.
Import Qz2e3 Qz986 Qza1.
End Qzf7d.

Module Qzf7e.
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
Import Qzf33 Qzf37 Qzf0e.
Import Qzf76 Qzf38.
Import Qz490 Qz986 Qz2e3 Qz24e Qz1d1 Qzdaa.
Import Qz1ff Qze06 Qz1e8 Qzf34 Qz4f8 Qz1e Qz962 Qz963 Qz1e5 Qzc4 Qz9c.
Theorem linked_operand_binding {F}(s t:state 64 F) key f args ev rec cost bs pl rows n bo arr tx log builder msg fence first a b:
operand_binding_price f=Some cost ->mapped s ->frame_record ev ->
linked_frame_state s ev rec bs pl rows n bo arr tx log builder msg fence first a b ->
binding_reaches s t key f args ->
linked_frame_state t ev rec bs pl rows n bo arr tx log builder msg fence first a b /\above_active_frame s t ev /\globals t=globals s.
Proof.
intros Price M Fr ((Ev & Cur & Empty & St) & G)(vs & p & ls & sh & val & z & Args & Look & Run & ->).
set(en:=set_locals ls(dec_clock s))in *.
change(linked_frame_state (set_var key val(set_locals(locals s)z)) ev rec bs pl rows n bo arr tx log builder msg fence first a b /\above_active_frame s z ev /\globals z=globals s).
assert(Out:state_frame (set_var key val(set_locals(locals s)z))=state_frame z)by reflexivity.
assert(Roof:w2n ev+280<=dimword 64)by(destruct Fr as(_ & Hi & _);change(w2n ev+280<=2965299200)in Hi;change(dimword 64)with 18446744073709551616;lia).
unfold operand_binding_price in Price;destruct(bool_decide(f=strlit "stack_pop"))eqn:Pop.
- apply bool_decide_spec in Pop;subst f.
assert(Fn:FLOOKUP guest_table(strlit "stack_pop")=Some([],(function_body guestFn_stack_pop,Comb[One;One;One;One])))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ (proj1 M) Fn Look)as ->.
destruct(active_frame_read en ev 16 M Fr Ev ltac:(lia) eq_refl)as(sp & Read).
pose proof(proj1(stack_pop_frame en z ev sp val Ev Read Run))as Gl.
split;[apply(linked_frame_transfer z _ ev rec bs pl rows n bo arr tx log builder msg fence first a b Out);split|split;[exact(pop_above_frame en z ev _ M Ev Fr Run Logic.I)|exact Gl]].
+ split;[unfold active_child;rewrite Gl;exact Ev|split;[rewrite Gl;exact Cur|split;[unfold empty_word;rewrite Gl;exact Empty|exact(stack_pop_placed en z ev _ M Fr Ev St Run Logic.I)]]].
+ exact(pop_linked_memory en z ev _ bs pl rows n bo arr tx log builder msg fence first a b M Ev Fr (linked_driver_same_data s en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ eq_refl eq_refl eq_refl G) Run Logic.I).
- destruct(bool_decide(f=strlit "to_address_masked"))eqn:Mask;[apply bool_decide_spec in Mask;subst f|discriminate].
assert(Fn:FLOOKUP guest_table(strlit "to_address_masked")=Some([(strlit "v",Comb[One;One;One;One])],(function_body guestFn_to_address_masked,One)))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ (proj1 M) Fn Look)as ->.
destruct(to_address_masked_writes en z ev val (proj1 M) Ev ltac:(lia) Run)as(Gl & Mem).
assert(Header:forall i,i<=232 ->gas_cell z ev i=gas_cell s ev i)by(intros;unfold gas_cell;apply Mem;left;rewrite frame_slot_offset by lia;lia).
split;[apply(linked_frame_transfer z _ ev rec bs pl rows n bo arr tx log builder msg fence first a b Out);split|split;[intros addr H;apply Mem;right;lia|exact Gl]].
+ split;[unfold active_child;rewrite Gl;exact Ev|split;[rewrite Gl;exact Cur|split;[unfold empty_word;rewrite Gl;exact Empty|]]].
destruct St as(base & sp & cap & fp & top & P & H & C & Rest);exists base,sp,cap,fp,top;rewrite !Header by lia;rewrite Gl;auto.
+ pose proof(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
apply(linked_driver_heap_words s z bs pl rows n bo arr tx log builder msg fence first ev a b G);try assumption.
* intros;rewrite Gl;reflexivity.
* intros addr H;apply Mem;left;pose proof(proj1 Fr);lia.
* intros off [->| ->];apply Header;lia.
Qed.
End Qzf7e.

Module Qzf7f.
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
Import Qzf33 Qzf37 Qzf0e.
Import Qzf76 Qzf38.
Import Qz490 Qz986 Qz2e3 Qz24e Qz1d1 Qzdaa.
Import Qz1ff Qze06 Qz1e8 Qzf34 Qz4f8 Qz1e Qz962 Qz963 Qz1e5 Qzc4 Qz9c.
Import Qzf7e Qzb0 Qz250.
Theorem scanned_linked_operands {F} fuel p root(start s t:state 64 F) ev rec ret tail n bs pl rows count bo arr tx log builder msg fence first a b:
scan_message_operands fuel p=(tail,n) ->mapped s ->frame_record ev ->
linked_frame_state s ev rec bs pl rows count bo arr tx log builder msg fence first a b ->reached root start p s ->
evaluate(p,s)=(Some(panSem.Return ret),t) ->
exists u last,reached root start tail u /\evaluate(tail,u)=(Some(panSem.Return ret),last) /\state_frame t=state_frame last /\
linked_frame_state u ev rec bs pl rows count bo arr tx log builder msg fence first a b /\above_active_frame s u ev /\globals u=globals s.
Proof.
revert p s t tail n;induction fuel as[|k IH];intros p s t tail n Scan M Fr Live Site Run.
Ltac same_operands Scan s t:=injection Scan as <- <-;exists s,t;split;[assumption|split;[assumption|split;[reflexivity|split;[assumption|split;[intros addr _;reflexivity|reflexivity]]]]].
- same_operands Scan s t.
- destruct p;try solve[same_operands Scan s t].
lazymatch type of Scan with context[scan_message_operands _ (DecCall _ _ ?name _ ?q)]=>set(f:=name)in *;set(rest:=q)in * end.
cbn [scan_message_operands]in Scan;destruct(operand_binding_price f)as[cost|]eqn:Price;[|same_operands Scan s t].
destruct(scan_message_operands k rest)as[q consumed]eqn:Next;injection Scan as <- <-.
destruct(returned_bind_state _ _ _ _ _ _ _ _ Run)as(vs & body & ls & rt & val & z & last & Args & Look & Call & Body & End).
pose proof(returned_continuation_reached _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Site Run Args Look Call)as At.
lazymatch type of Body with evaluate(_,?u)=_=>set(mid:=u)in * end.
lazymatch type of Site with reached _ _ (DecCall ?key _ _ ?es _) _=>assert(Bind:binding_reaches s mid key f es)by(exists vs,body,ls,rt,val,z;auto) end.
destruct(linked_operand_binding s mid _ f _ ev rec cost bs pl rows count bo arr tx log builder msg fence first a b Price M Fr Live Bind)as(New & Hi & Gl).
assert(Mid:mapped mid)by exact(mapped_preserved _ _ _ _ Call M).
destruct(IH rest mid last q consumed Next Mid Fr New At Body)as(u & fin & Reach & Eval & Data & Group & High & Gend).
exists u,fin;split;[exact Reach|split;[exact Eval|split;[rewrite End;exact Data|split;[exact Group|]]]].
split;[intros addr H;rewrite(High addr H);exact(Hi addr H)|exact(eq_trans Gend Gl)].
Qed.
End Qzf7f.
