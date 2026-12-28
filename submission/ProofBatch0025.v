From Candidate Require Import ProofBatch0000 ProofBatch0004 ProofBatch0005 ProofBatch0011 ProofBatch0016 ProofBatch0014 ProofBatch0012 ProofBatch0008 ProofBatch0007 ProofBatch0003 ProofBatch0023 ProofBatch0009 ProofBatch0010 ProofBatch0022 ProofBatch0006 ProofBatch0001 ProofBatch0018 ProofBatch0024 ProofBatch0015 ProofBatch0020 ProofBatch0017 ProofBatch0019.
From Galette Require Base Classical.
From Galette.HOL.src.n_bit Require words alignment.
From Galette.HOL.src.string Require string.
From Galette.HOL.src.finite_maps Require finite_map alist.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.cakeml.pancake Require panLang.
From Galette.cakeml.pancake.semantics Require panSem panProps.
From InitE.Guest Require Ast GasLimit.
From Galette.HOL.src.list.src.list Require extra.
From Galette.HOL.src.n_bit.words Require lemmas.
From InitE.InitE Require Parameters SourceSemantics.
From Galette.cakeml.compiler.encoders.asm Require asm.
From Galette.cakeml.compiler.backend Require wordLang.
From Galette.cakeml.semantics Require ast.

Module Qbcx.
Import Base.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QaB QbQ Qatm Qxv QatI Qauy QatJ QatK.
Open Scope N_scope.
Import Ast.
Import QVF QJ Qauz Qaxf QaDC Qgw Qxh.
Import QaK1 Qax1 QcE QaN QaF QQ.
Import QaL QaB QaPD.
Import extra.
Import QaLP QaM Qhi QOZ.
Import QaBM QaPB Qauz Qax1 Qaxf Qaz8 Q4o QaoP Qiw QaAy.
Import Qav6 Qf8 Qce Qgr QaCk QaCl Qe5 QaCR QgV QacJ Qa8 QaCS.
Import lemmas.
Definition lead_expr:=panLang.Load quad_shape (indexed_address (strlit "r1")(strlit "d1") 32).
Definition inverse_bind:=DecCall (strlit "linv") quad_shape (strlit "fq_inv") [Var Local(strlit "lead")] reduce_then_rotate.
Definition read_lead:=Dec(strlit "lead") quad_shape lead_expr inverse_bind.
Example inverse_data:arithmetic_body(arithmetic_function 9)(function_body guestFn_fq_inv)=true.
Proof. vm_compute;reflexivity. Qed.
Definition before_lead {F} (s:state 64 F) n:=exists a b qb x y tmp lead v,
mapped s /\has_word s (strlit "r0") a /\has_word s (strlit "r1") b /\has_word s (strlit "q") qb /\
has_word s (strlit "d1")(n2w n) /\FLOOKUP(locals s)(strlit "d0")=Some v /\degree_certificate s a 13 v /\
n<13 /\0<lead<bn_prime /\slot_number s b n lead /\reduced_array s a /\reduced_array s b /\
accessible_coefficients s a /\array_disjoint a b /\array_disjoint qb a /\array_disjoint qb b /\
has_word s (strlit "s0") x /\has_word s (strlit "s1") y /\has_word s (strlit "tmp") tmp /\
w2n tmp+416<dimword 64 /\w2n a+416<dimword 64 /\separated_ranges tmp a.
Lemma marked_entry {F} mark target (u:state 64 F) p s:caller_path mark target u p s ->mark p=true ->s=u.
Proof. destruct 1;congruence. Qed.
Lemma actual_inverse_bind {F} (s u:state 64 F) n:
before_lead s n ->caller_path reduction_site_mark reduce_then_rotate u read_lead s ->rotation_inputs u n.
Proof.
intros (a & b & qb & x & y & tmp & lead & v & M & A & B & Q & D1 & D0 & Degree & N & Pos & Slot & Ra & Rb & Acc & AB & QA & QB & X & Y & Tmp & Tr & Ar & Sep) Path.
unfold read_lead in Path;inversion Path;subst.
unfold inverse_bind in H7;inversion H7;subst.
pose proof(marked_entry _ _ _ _ _ H14 eq_refl) as Same;subst u.
assert(Num:number v0 lead).
{ apply(loaded_slot s (indexed_address (strlit "r1")(strlit "d1") 32) b n lead v0);[rewrite(indexed_eval _ _ _ _ _ 32 B D1);unfold indexed_word;rewrite word_mul_n2w,N.mul_comm;reflexivity|exact Slot|exact H5]. }
destruct H9 as (vs & Args & Look & _);cbn [extra.OPT_MMAP eval set_var set_locals locals] in Args;rewrite FLOOKUP_UPDATE in Args;injection Args as <-.
pose proof(proj1 M) as Code.
assert(Decl:FLOOKUP guest_table(strlit "fq_inv")=Some([(strlit "a",quad_shape)],(function_body guestFn_fq_inv,quad_shape))) by (vm_compute;reflexivity).
unfold lookup_code in Look;change(code(set_var _ _ s)) with (code s) in Look;rewrite Code,Decl in Look;destruct(_ && _)%bool in Look;[injection Look as <- <-|discriminate Look].
lazymatch type of H11 with evaluate(_,?st)=_=>set (entry:=st) in H11 end.
assert(Answer:fq_inv_result lead v1) by (apply(fq_inv_answer entry mid lead v1 Code);[exists v0;split;[reflexivity|exact Num]|lia|exact H11]).
assert(Mem:memory mid=memory s) by (exact(f_equal fst (@arithmetic_body_sound F _ (arithmetic_functions_sound 9) _ inverse_data entry mid _ Code H11))).
set (u:=set_var(strlit "linv") v1 (set_locals(locals(set_var(strlit "lead") v0 s))mid)).
assert(Dom:memaddrs u=memaddrs s) by exact(proj1(evaluate_invariants _ _ _ _ H11)).
assert(UM:mapped u) by exact(mapped_preserved _ _ _ _ H11 (M:mapped entry)).
assert(Cells:forall base,same_coefficients s u base).
{ intros base j k J K;unfold coefficient_cell;change(memory u) with (memory mid);rewrite Mem;reflexivity. }
assert(Degree':degree_certificate u a 13 v).
{ unfold degree_certificate,zero_suffix,empty_slot,coefficient_cell in Degree|-*;change(memory u) with (memory mid);rewrite Mem;exact Degree. }
exists a,b,qb,x,y,tmp,lead,v1,v;split;[exact N|split;[lia|split;[exact Answer|split;[exact AB|split;[exact QA|split;[exact QB|]]]]]].
assert(Slots:forall key,key<>strlit "linv" ->key<>strlit "lead" ->FLOOKUP(locals u)key=FLOOKUP(locals s)key).
{ intros key I L;unfold u;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;repeat destruct(decide _);congruence. }
split.
- unfold division_context;split;[exact UM|];unfold has_word;repeat first [solve[unfold accessible_coefficients;rewrite Dom;exact Acc]|split|rewrite Slots by discriminate;assumption|exact eq_refl|exact (slot_memory s u b n lead Mem Slot)|apply(reduced_transfer s u _ (Cells _));assumption|unfold accessible_coefficients in *;rewrite Dom;exact Acc].
- split;[rewrite Slots by discriminate;exact D0|split;[exact Degree'|]].
unfold has_word;repeat first [split|rewrite Slots by discriminate;assumption|assumption].
Qed.
End Qbcx.

Module Qbd9.
Import Base.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QaB QbQ Qatm Qxv QatI Qauy QatJ QatK.
Open Scope N_scope.
Import Ast.
Import QVF QJ Qauz Qaxf QaDC Qgw Qxh.
Import QaK1 Qax1 QcE QaN QaF QQ.
Import QaL QaB QaPD.
Import extra.
Import QaLP QaM Qhi QOZ.
Import QaBM QaPB Qauz Qax1 Qaxf Qaz8 Q4o QaoP Qiw QaAy.
Import Qav6 Qf8 Qce Qgr QaCk QaCl Qe5 QaCR QgV QacJ Qa8 QaCS.
Import lemmas.
Import Qbcx QJC Qat QZ Qau QaZ Q92 QaU.
Import alignment.
Definition clear_quotient:=panLang.Call (Some(None,None))(strlit "memzero")
[Var Local(strlit "q");panLang.Const(n2w 416)]:prog 64.
Definition clearing_lead:=Seq clear_quotient read_lead.
Definition clear_mark (p:prog 64):=match p with Seq (panLang.Call _ f _) (Dec key _ _ _)=>
bool_decide(f=strlit "memzero") && bool_decide(key=strlit "lead")|_=>false end.


Lemma quotient_clear_cells {F} (s t:state 64 F) qb :
code s=guest_table ->has_word s (strlit "q") qb ->aligned 3 qb -> w2n qb+416<=dimword 64 ->
evaluate(clear_quotient,s)=(None,t) ->locals t=locals s /\
forall base,w2n base+416<dimword 64 ->separated_ranges qb base ->same_coefficients s t base.
Proof.
intros C Q Align Room E;destruct(ordinary_call_exit _ _ _ _ _ E Logic.I)
as (vs & p & ls & sh & ret & mid & Args & Look & Body & _ & ->).
cbn [extra.OPT_MMAP eval] in Args;rewrite Q in Args;injection Args as <-.
destruct(clear_word_call s mid 416 qb p ls sh ret ltac:(vm_compute;reflexivity) eq_refl C Look Align Room Body) as (_ & Out).
split;[reflexivity|intros base Fit Sep j k J K;unfold coefficient_cell;apply Out].
unfold outside_allocation,separated_ranges in *;rewrite frame_slot_offset by lia;lia.
Qed.
Lemma degree_stable {F} (s t:state 64 F) base n v:n<=13 ->same_coefficients s t base ->
degree_certificate s base n v ->degree_certificate t base n v.
Proof.
intros Bound Cells [Neg|(d & Small & V & NZ & High)];[left;split;[exact(proj1 Neg)|exact(zero_transfer _ _ _ _ Cells (proj2 Neg))]|].
right;exists d;repeat split;try assumption;[|exact(zero_transfer _ _ _ _ Cells High)].
intros Empty;apply NZ;intros k K;rewrite <-(Cells d k ltac:(lia) K);exact(Empty k K).
Qed.
Lemma clearing_preserves_lead {F} (s t:state 64 F) n:
before_lead s n ->
(forall a b qb,has_word s (strlit "r0") a ->has_word s (strlit "r1") b ->has_word s (strlit "q") qb ->
aligned 3 qb /\w2n qb+416<=dimword 64 /\w2n b+416<dimword 64 /\separated_ranges qb a /\separated_ranges qb b) ->
evaluate(clear_quotient,s)=(None,t) ->before_lead t n.
Proof.
intros (a & b & qb & x & y & tmp & lead & v & M & A & B & Q & D1 & D0 & Degree & N & Pos & Slot & Ra & Rb & Acc & AB & QA & QB & X & Y & Tmp & Tr & Ar & Sep) Layout E.
destruct(Layout a b qb A B Q) as (Align & Room & Br & Sa & Sb).
destruct(quotient_clear_cells _ _ qb (proj1 M) Q Align Room E) as (Loc & Cells).
pose proof(Cells a Ar Sa) as Ca;pose proof(Cells b Br Sb) as Cb.
exists a,b,qb,x,y,tmp,lead,v;split;[exact(mapped_preserved _ _ _ _ E M)|].
unfold has_word in *;rewrite Loc.
repeat first [assumption|exact(degree_stable s t a 13 v ltac:(lia) Ca Degree)|exact(slot_cells_transfer s t b n lead (fun k K=>Cb n k N K) Slot)|exact(reduced_transfer s t a Ca Ra)|exact(reduced_transfer s t b Cb Rb)|
solve[unfold accessible_coefficients;rewrite(proj1(evaluate_invariants _ _ _ _ E));exact Acc]|split].
Qed.
Lemma clear_and_bind {F} (s u:state 64 F) n:before_lead s n ->
(forall a b qb,has_word s (strlit "r0") a ->has_word s (strlit "r1") b ->has_word s (strlit "q") qb ->
aligned 3 qb /\w2n qb+416<=dimword 64 /\w2n b+416<dimword 64 /\separated_ranges qb a /\separated_ranges qb b) ->
caller_path reduction_site_mark reduce_then_rotate u clearing_lead s ->rotation_inputs u n.
Proof.
intros Data Layout Path;unfold clearing_lead in Path;inversion Path;subst.
eapply actual_inverse_bind;[eapply clearing_preserves_lead;[exact Data|exact Layout|eassumption]|eassumption].
Qed.
End Qbd9.

Module QaYE.
Import Base.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QaB QbQ Qatm Qxv QatI Qauy QatJ QatK.
Open Scope N_scope.
Import Ast.
Import QVF QJ Qauz Qaxf QaDC Qgw Qxh.
Import QaK1 Qax1 QcE QaN QaF QQ.
Import QaL QaB QaPD.
Import extra.
Import QaLP QaM Qhi QOZ.
Import QaBM QaPB Qauz Qax1 Qaxf Qaz8 Q4o QaoP Qiw QaAy.
Import Qav6 Qf8 Qce Qgr QaCk QaCl Qe5 QaCR QgV QacJ Qa8 QaCS.
Import lemmas.
Import Qbcx Qbd9.
Definition degree_bind key src q:=DecCall key One (strlit "fq_poly_deg")
[Var Local src;panLang.Const(n2w 13)] q:prog 64.
Local Opaque reduce_then_rotate guest_table function_body evaluate.
Lemma observed_degree_bind {F} key src q (s u:state 64 F) ptr:
mapped s ->has_word s src ptr ->accessible_coefficients s ptr ->
caller_path reduction_site_mark reduce_then_rotate u (degree_bind key src q) s ->
exists v st,caller_path reduction_site_mark reduce_then_rotate u q st /\
known_degree s ptr v /\memory st=memory s /\memaddrs st=memaddrs s /\
locals st=locals s |+ (key,v) /\ mapped st.
Proof.
intros M Ptr Acc Path;unfold degree_bind in Path;inversion Path;subst.
match goal with H:entry_call _ _ _ _ _ _|-_=>destruct H as (vs & Args & Look & _) end.
cbn [extra.OPT_MMAP eval] in Args;rewrite Ptr in Args;injection Args as <-.
assert(Decl:FLOOKUP guest_table(strlit "fq_poly_deg")=Some([(strlit "a",One);(strlit "n",One)],(function_body guestFn_fq_poly_deg,One))) by (vm_compute;reflexivity).
pose proof(proj1 M) as C;unfold lookup_code in Look;rewrite C,Decl in Look;destruct(_ && _)%bool in Look;[injection Look as <- <-|discriminate Look].
match goal with H:evaluate(_,?st)=(Some(panSem.Return ?v),?t)|-_=>set(entry:=st) in H;rename H into Body end.
match goal with H:caller_path _ _ _ q ?st|-_=>exists v,st;split;[exact H|] end.
split;[exact(fq_degree_exact entry mid ptr v C eq_refl eq_refl Acc Body)|].
split;[exact(f_equal fst (@arithmetic_body_sound F _ (arithmetic_functions_sound 2) (function_body guestFn_fq_poly_deg) ltac:(vm_compute;reflexivity) entry mid _ C Body))|].
split;[exact(proj1(evaluate_invariants _ _ _ _ Body))|split;[reflexivity|exact(mapped_preserved _ _ _ _ Body (M:mapped entry))]].
Qed.
Definition degree_guard:prog 64:=If (Cmp asm.NotLess (Const(n2w 0))(Var Local(strlit "d1"))) panLang.Break panLang.Skip.
Definition dividend_scan:=degree_bind (strlit "d0")(strlit "r0") clearing_lead.
Example pass_scan_shape:euclid_pass=degree_bind (strlit "d1")(strlit "r1")(Seq degree_guard dividend_scan).
Proof. reflexivity. Qed.
Lemma guard_rejects_empty {F} (s t:state 64 F):
has_word s (strlit "d1")(n2w 0-n2w 1)%w ->evaluate(degree_guard,s)<>(None,t).
Proof.
intros D Run;rewrite evaluate_eqn in Run;cbn [degree_guard evaluate_body eval] in Run;rewrite D in Run.
change(evaluate(panLang.Break,s)=(None,t)) in Run;rewrite evaluate_eqn in Run;discriminate Run.
Qed.
End QaYE.

Module QbmF.
Import Base.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QaB QbQ Qatm Qxv QatI Qauy QatJ QatK.
Open Scope N_scope.
Import Ast.
Import QVF QJ Qauz Qaxf QaDC Qgw Qxh.
Import QaK1 Qax1 QcE QaN QaF QQ.
Import QaL QaB QaPD.
Import extra.
Import QaLP QaM Qhi QOZ.
Import QaBM QaPB Qauz Qax1 Qaxf Qaz8 Q4o QaoP Qiw QaAy.
Import Qav6 Qf8 Qce Qgr QaCk QaCl Qe5 QaCR QgV QacJ Qa8 QaCS.
Import lemmas.
Import Qbcx Qbd9.
Import QaYE.
Import alignment.
Definition pass_arrays {F} (s:state 64 F):=exists a b qb x y tmp,
has_word s (strlit "r0") a /\has_word s (strlit "r1") b /\has_word s (strlit "q") qb /\
has_word s (strlit "s0") x /\has_word s (strlit "s1") y /\has_word s (strlit "tmp") tmp /\
reduced_array s a /\reduced_array s b /\accessible_coefficients s a /\accessible_coefficients s b /\
aligned 3 qb /\w2n qb+416<=dimword 64 /\w2n a+416<dimword 64 /\w2n b+416<dimword 64 /\
w2n tmp+416<dimword 64 /\separated_ranges qb a /\separated_ranges qb b /\separated_ranges a b /\separated_ranges tmp a.
Local Opaque euclid_pass reduce_then_rotate clearing_lead dividend_scan guest_table evaluate.
Lemma guard_path {F} (s u:state 64 F):
caller_path reduction_site_mark reduce_then_rotate u (Seq degree_guard dividend_scan) s ->
evaluate(degree_guard,s)=(None,s) /\caller_path reduction_site_mark reduce_then_rotate u dividend_scan s.
Proof. intros P;inversion P;subst;pose proof(guarded_fallthrough degree_guard s mid eq_refl H2) as Eq;subst mid;auto. Qed.
Theorem pass_supplies_rotation {F} (s u:state 64 F):
mapped s ->pass_arrays s ->caller_path reduction_site_mark reduce_then_rotate u euclid_pass s ->
exists n,rotation_inputs u n.
Proof.
intros M (a & b & qb & x & y & tmp & A & B & Q & X & Y & T & Ra & Rb & Aa & Ab & Align & Rq & Ar & Br & Tr & Qa & Qb & Apart & Sep) Path.
rewrite pass_scan_shape in Path.
destruct(observed_degree_bind _ _ _ _ _ b M B Ab Path) as (d1 & s1 & Guard & Deg1 & Mem1 & Dom1 & Loc1 & M1).
destruct(guard_path _ _ Guard) as (G & Tail).
assert(Have1:FLOOKUP(locals s1)(strlit "d1")=Some d1) by (rewrite Loc1,FLOOKUP_UPDATE;reflexivity).
destruct Deg1 as [[Zero _]|(n & Small & -> & NZ & _)].
{ rewrite Zero in Have1;contradiction(guard_rejects_empty _ _ Have1 G). }
assert(A1:has_word s1 (strlit "r0") a) by (unfold has_word;rewrite Loc1,FLOOKUP_UPDATE;exact A).
assert(Ac1:accessible_coefficients s1 a) by (unfold accessible_coefficients;rewrite Dom1;exact Aa).
destruct(observed_degree_bind _ _ _ _ _ a M1 A1 Ac1 Tail) as (v & st & Rest & Degree & Mem & Dom & Loc & Map).
assert(Data:memory st=memory s) by congruence.
assert(Keys:forall k,k<>strlit "d1" ->k<>strlit "d0" ->FLOOKUP(locals st)k=FLOOKUP(locals s)k).
{ intros k K1 K0;rewrite Loc,Loc1,!FLOOKUP_UPDATE;repeat destruct(decide _);congruence. }
assert(Qst:has_word st (strlit "q") qb) by (unfold has_word;rewrite Keys by discriminate;exact Q).
assert(Ast:has_word st (strlit "r0") a) by (unfold has_word;rewrite Keys by discriminate;exact A).
assert(Bst:has_word st (strlit "r1") b) by (unfold has_word;rewrite Keys by discriminate;exact B).
exists n;eapply clear_and_bind;[| |exact Rest].
- destruct(Rb n Small) as (lead & Slot & L).
assert(Pos:0<lead) by (destruct(N.eq_dec lead 0);[exfalso;exact(NZ (proj2(numbered_slot_empty _ _ _ _ Slot) e))|lia]).
assert(Cells:forall base,same_coefficients s st base) by (intros base j k J K;unfold coefficient_cell;rewrite Data;reflexivity).
exists a,b,qb,x,y,tmp,lead,v;split;[exact Map|split;[exact Ast|split;[exact Bst|split;[exact Qst|]]]].
split;[unfold has_word;rewrite Loc,FLOOKUP_UPDATE;exact Have1|split;[rewrite Loc,FLOOKUP_UPDATE;reflexivity|]].
split;[exact(degree_stable s1 st a 13 v ltac:(lia) (fun j k J K=>ltac:(unfold coefficient_cell;rewrite Mem;reflexivity)) Degree)|].
assert(Access:accessible_coefficients st a) by (unfold accessible_coefficients;rewrite Dom,Dom1;exact Aa).
repeat first [assumption|exact(conj Pos L)|exact(slot_memory s st b n lead Data Slot)|exact(reduced_transfer s st a (Cells a) Ra)|exact(reduced_transfer s st b (Cells b) Rb)|
solve[apply array_disjoint_ranges;unfold separated_ranges in *;lia]|solve[unfold has_word;rewrite Keys by discriminate;assumption]|split].
- intros a' b' qb' A' B' Q';unfold has_word in Ast,Bst,Qst,A',B',Q';rewrite Ast in A';rewrite Bst in B';rewrite Qst in Q';injection A' as <-;injection B' as <-;injection Q' as <-;auto.
Qed.
End QbmF.

Module Qbpl.
Import Base.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QaB QbQ Qatm Qxv QatI Qauy QatJ QatK.
Open Scope N_scope.
Import Ast.
Import QVF QJ Qauz Qaxf QaDC Qgw Qxh.
Import QaK1 Qax1 QcE QaN QaF QQ.
Import QaL QaB QaPD.
Import extra.
Import QaLP Qbu QgH.
Local Opaque evaluate source_work.
Lemma path_result {F} mark target (u:state 64 F) p s:caller_path mark target u p s ->
forall r t,evaluate(p,s)=(r,t) ->exists last,evaluate(target,u)=(r,last).
Proof.
intro Path;induction Path;intros r t E;[eauto|..].
- rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite H0 in E.
assert(B:bool_decide(sh=shape_of v)=true) by (apply bool_decide_spec;exact H1);rewrite B in E.
destruct(evaluate(b,_)) as [res z] eqn:Run;injection E as -> _;exact(IHPath _ z eq_refl).
- rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite fix_clock_evaluate,H0 in E;exact(IHPath _ _ E).
- destruct H0 as (vs & Args & Look & Clock);apply N.eqb_neq in Clock.
rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite Args,Look,Clock,fix_clock_evaluate,H1 in E.
assert(B:bool_decide(shape_of v=sh) && bool_decide(shape_of v=rt)=true) by (apply Bool.andb_true_iff;split;apply bool_decide_spec;assumption).
rewrite B in E;destruct(evaluate(q,_)) as [res z] eqn:Run;injection E as -> _;exact(IHPath _ z eq_refl).
Qed.
Definition bypassed {F} mark p (s:state 64 F):=
evaluate(before_mark mark p,s)=evaluate(p,s) /\
source_work statement_steps (before_mark mark p) s=source_work statement_steps p s.
Local Ltac open_tail_evaluation :=
match goal with |- evaluate(?l,?st)=evaluate(?r,?st)=>
rewrite (evaluate_eqn l st),(evaluate_eqn r st);cbn [evaluate_body] end.
Local Ltac open_tail_work :=
match goal with |- source_work _ ?l ?st=source_work _ ?r ?st=>
rewrite (source_work_unfold _ l st),(source_work_unfold _ r st);cbn [work_layer] end.
Lemma cut_or_visit {F} mark key p target:normal_tail mark key p=Some target ->
forall (s:state 64 F),bypassed mark p s \/ exists u,caller_path mark target u p s.
Proof.
induction p;intros Q st;cbn [normal_tail] in Q;
match type of Q with context [if ?m then _ else _]=>destruct m eqn:Mark end;
try solve [injection Q as <-;right;exists st;apply at_mark;exact Mark];try discriminate Q.
- destruct(bool_decide _) eqn:K in Q;[discriminate Q|].
unfold bypassed;cbn [before_mark];rewrite Mark.
destruct(eval st e) as [v|] eqn:V.
2:{ left;split;[open_tail_evaluation;rewrite V|open_tail_work;rewrite V];reflexivity. }
destruct(bool_decide(s=shape_of v)) eqn:Sh.
2:{ left;split;[open_tail_evaluation;rewrite V,Sh|open_tail_work;rewrite V,Sh];reflexivity. }
destruct(IHp Q (set_var m v st)) as [[E W]|(u & Path)].
+ left;split;[open_tail_evaluation;rewrite V,Sh;unfold set_var in E;rewrite E|open_tail_work;rewrite V,Sh;unfold set_var in W;rewrite <-!source_work_unfold,W];reflexivity.
+ right;exists u;eapply after_dec;[exact Mark|exact V|exact(proj1(bool_decide_spec _) Sh)|exact Path].
- unfold bypassed;cbn [before_mark];rewrite Mark.
destruct(evaluate(p1,st)) as [[r|] z] eqn:A.
+ left;split;[open_tail_evaluation;rewrite !fix_clock_evaluate,A|open_tail_work;rewrite A];reflexivity.
+ destruct(IHp2 Q z) as [[E W]|(u & Path)].
* left;split;[open_tail_evaluation;rewrite !fix_clock_evaluate,A;exact E|open_tail_work;rewrite A,<-!source_work_unfold,W;reflexivity].
* right;exists u;eapply after_seq;eassumption.
- destruct(bool_decide _) eqn:K in Q;[discriminate Q|].
unfold bypassed;cbn [before_mark];rewrite Mark.
Local Ltac bind_bypass := left;split;[open_tail_evaluation|open_tail_work;unfold call_work];repeat first[rewrite fix_clock_evaluate|match goal with H:?x=_ |- context[?x]=>rewrite H end];reflexivity.
destruct(extra.OPT_MMAP (eval st) l) as [vs|] eqn:Args;[|bind_bypass].
destruct(lookup_code(code st)m0 vs) as [[b [ls rt]]|] eqn:Look;[|bind_bypass].
destruct(clock st=?0) eqn:Clock;[bind_bypass|].
destruct(evaluate(b,set_locals ls(dec_clock st))) as [[exit|] mid] eqn:Run;[destruct exit|];try solve[bind_bypass].
destruct(bool_decide(shape_of v=s) && bool_decide(shape_of v=rt)) eqn:Shapes;[|bind_bypass].
destruct(IHp Q (set_var m v (set_locals(locals st)mid))) as [[E W]|(u & Path)].
+ left;split;[open_tail_evaluation;rewrite Args,Look,Clock,!fix_clock_evaluate,Run,Shapes,E|open_tail_work;unfold call_work;rewrite Args,Look,Clock,Run,Shapes,W];reflexivity.
+ right;exists u;eapply after_bind;[exact Mark|exists vs;split;[exact Args|split;[exact Look|apply N.eqb_neq;exact Clock]]|exact Run|exact(proj1(bool_decide_spec _)(proj1(proj1(Bool.andb_true_iff _ _) Shapes)))|exact(proj1(bool_decide_spec _)(proj2(proj1(Bool.andb_true_iff _ _) Shapes)))|exact Path].
Qed.
End Qbpl.

Module QbrW.
Import Base.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QaB QbQ Qatm Qxv QatI Qauy QatJ QatK.
Open Scope N_scope.
Import Ast.
Import QVF QJ Qauz Qaxf QaDC Qgw Qxh.
Import QaK1 Qax1 QcE QaN QaF QQ.
Import QaL QaB QaPD.
Import extra.
Import QaLP QaM Qhi QOZ.
Import QaBM QaPB Qauz Qax1 Qaxf Qaz8 Q4o QaoP Qiw QaAy.
Import Qav6 Qf8 Qce Qgr QaCk QaCl Qe5 QaCR QgV QacJ Qa8 QaCS.
Import lemmas.
Import Qbcx Qbd9.
Import QaYE.
Import alignment.
Import QbmF Qbu QdD.


Abbreviation before_pass_quote:=(normal_quote(normal_lookup scalar_table)(before_mark reduction_site_mark euclid_pass)).
Definition prefix_cost:=12250165209153784684497018429397116824927.
Example reflected_prefix:before_pass_quote=Some prefix_cost.
Proof. vm_compute;reflexivity. Qed.
Import Qbpl Qb85.
Local Opaque euclid_pass reduce_then_rotate normal_lookup scalar_table source_work evaluate.


Import QaFj.
End QbrW.

Module QbyJ.
Import Base.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QaB QbQ Qatm Qxv QatI Qauy QatJ QatK.
Open Scope N_scope.
Import Ast.
Import QVF QJ Qauz Qaxf QaDC Qgw Qxh.
Import QaK1 Qax1 QcE QaN QaF QQ.
Import QaL QaB QaPD.
Import extra.
Import QaLP QaM Qhi QOZ.
Import QaBM QaPB Qauz Qax1 Qaxf Qaz8 Q4o QaoP Qiw QaAy.
Import Qav6 Qf8 Qce Qgr QaCk QaCl Qe5 QaCR QgV QacJ Qa8 QaCS.
Import lemmas.
Import Qbcx Qbd9.
Import QaYE.
Import alignment.
Import QbmF QbrW QaYE.
Lemma path_endpoint_unique {F} mark target (u v:state 64 F) p s:
caller_path mark target u p s ->caller_path mark target v p s ->u=v.
Proof.
intro P;revert v;induction P;intros last Other;inversion Other;subst;try congruence;try reflexivity.
all: repeat match goal with H:entry_call _ _ _ _ _ _|-_=>destruct H as (? & ? & ? & ?) end.
all: repeat match goal with H:?x=Some ?a,G:?x=Some ?b|-_=>rewrite H in G;injection G;clear G;intros;subst end.
all: repeat match goal with H:?x=(?a,?b),G:?x=(?c,?d)|-_=>rewrite H in G;injection G;clear G;intros;subst end.
all:eapply IHP;eassumption.
Qed.
Definition workspace_keys:=List.map strlit ["r0";"r1";"q";"s0";"s1";"tmp"].
Lemma workspace_select key:In key workspace_keys ->
normal_tail reduction_site_mark key euclid_pass=Some reduce_then_rotate /\incoming_slot reduction_site_mark key euclid_pass=true.
Proof. cbn [workspace_keys List.map In];intros [<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]];split;reflexivity. Qed.
Theorem pass_registers {F} (s t u last:state 64 F) key:
In key workspace_keys ->caller_path reduction_site_mark reduce_then_rotate u euclid_pass s ->
evaluate(euclid_pass,s)=(None,t) ->evaluate(reduce_then_rotate,u)=(None,last) ->
FLOOKUP(locals u)key=FLOOKUP(locals s)key /\FLOOKUP(locals t)key=FLOOKUP(locals last)key /\memory t=memory last.
Proof.
intros In Path E Run;destruct(workspace_select _ In) as (Shape & Good);split;[exact(incoming_slot_sound _ key _ _ _ _ Path Good)|].
destruct(normal_tail_run _ _ _ _ Shape _ _ _ _ (reached_root euclid_pass s) E) as (u' & last' & P & _ & R & Mem & Slots).
pose proof(path_endpoint_unique _ _ _ _ _ _ Path P) as Eq;subst u';rewrite Run in R;injection R as <-;auto.
Qed.
End QbyJ.

Module QbCx.
Import Base.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QaB QbQ Qatm Qxv QatI Qauy QatJ QatK.
Open Scope N_scope.
Import Ast.
Import QVF QJ Qauz Qaxf QaDC Qgw Qxh.
Import QaK1 Qax1 QcE QaN QaF QQ.
Import QaL QaB QaPD.
Import extra.
Import QaLP QaM Qhi QOZ.
Import QaBM QaPB Qauz Qax1 Qaxf Qaz8 Q4o QaoP Qiw QaAy.
Import Qav6 Qf8 Qce Qgr QaCk QaCl Qe5 QaCR QgV QacJ Qa8 QaCS.
Import lemmas.
Import Qbcx Qbd9.
Import QaYE.
Import alignment.
Import QbmF QbrW QaYE.
Import QbyJ.
Import alignment.
Definition inverse_scratch (a b x:word 64):=w2n x+416<dimword 64 /\separated_ranges x a /\separated_ranges x b.
Lemma scratch_swapped a b x:inverse_scratch a b x ->inverse_scratch b a x.
Proof. unfold inverse_scratch;tauto. Qed.
Record inverse_workspace {F} (s:state 64 F) (a b qb x y tmp:word 64):Prop:={
workspace_r0:has_word s (strlit "r0") a;workspace_r1:has_word s (strlit "r1") b;
workspace_q:has_word s (strlit "q") qb;workspace_s0:has_word s (strlit "s0") x;
workspace_s1:has_word s (strlit "s1") y;workspace_tmp:has_word s (strlit "tmp") tmp;
workspace_a_reduced:reduced_array s a;workspace_b_reduced:reduced_array s b;
workspace_a_read:accessible_coefficients s a;workspace_b_read:accessible_coefficients s b;
workspace_q_aligned:aligned 3 qb;workspace_q_limit:w2n qb+416<=dimword 64;
workspace_a_limit:w2n a+416<dimword 64;workspace_b_limit:w2n b+416<dimword 64;
workspace_q_a:separated_ranges qb a;workspace_q_b:separated_ranges qb b;workspace_a_b:separated_ranges a b;
workspace_s0_layout:inverse_scratch a b x;workspace_s1_layout:inverse_scratch a b y;workspace_tmp_layout:inverse_scratch a b tmp}.
Definition installed_workspace {F} (s:state 64 F):=exists a b qb x y tmp,inverse_workspace s a b qb x y tmp.
Lemma workspace_arrays {F} (s:state 64 F):installed_workspace s -> pass_arrays s.
Proof.
intros (a & b & qb & x & y & tmp & [A B Q X Y T Ra Rb Aa Ab Al Rq Ar Br Qa Qb AB Sx Sy [Tr [Sa Sb]]]).
exists a,b,qb,x,y,tmp;repeat first[assumption|split].
Qed.
Local Opaque euclid_pass reduce_then_rotate evaluate guest_table.
Lemma rotated_operands {F} (s t:state 64 F) a b qb x y tmp n:
rotation_inputs s n ->has_word s (strlit "r0") a ->has_word s (strlit "r1") b ->
has_word s (strlit "q") qb ->has_word s (strlit "s0") x ->has_word s (strlit "s1") y ->has_word s (strlit "tmp") tmp ->
w2n b+416<dimword 64 ->separated_ranges tmp b ->
evaluate(reduce_then_rotate,s)=(None,t) ->
has_word t (strlit "r0") b /\has_word t (strlit "r1") a /\has_word t (strlit "q") qb /\
has_word t (strlit "s0") y /\has_word t (strlit "s1") tmp /\has_word t (strlit "tmp") x /\
reduced_array t b /\reduced_array t a.
Proof.
intros (a' & b' & qb' & x' & y' & tmp' & lead & inv & v & N & L & Inv & AB & QA & QB & Ctx & D & Degree & X' & Y' & T' & Tr & Ar & Sa)
A B Q X Y T Br Sb Run.
destruct Ctx as (Map & A' & B' & Q' & Rest).
unfold has_word in A',B',Q',X',Y',T';rewrite A in A';rewrite B in B';rewrite Q in Q';rewrite X in X';rewrite Y in Y';rewrite T in T'.
injection A' as <-;injection B' as <-;injection Q' as <-;injection X' as <-;injection Y' as <-;injection T' as <-.
assert(Ctx:division_context s a b qb n lead inv) by exact(conj Map(conj A(conj B(conj Q Rest)))).
destruct(QaZ.seq_done _ _ _ _ Run) as (mid & Div & Rot).
destruct(division_exit _ _ _ _ _ _ _ _ _ N L Inv AB QA QB Ctx D Degree Div)
as ((M & A1 & B1 & _ & _ & _ & _ & Ra & Rb & _) & _).
assert(P:has_word mid (strlit "s0") x /\has_word mid (strlit "s1") y /\has_word mid (strlit "tmp") tmp).
{ unfold has_word;repeat split;match goal with |-FLOOKUP _ ?key=_ =>rewrite(framed_sound key (While division_guard division_iteration) eq_refl _ _ _ Div Logic.I);assumption end. }
destruct P as (Xm & Ym & Tm).
destruct(euclid_rotation_result mid t a b x y tmp (proj1 M) A1 B1 Xm Ym Tm Tr Rot) as (At & Bt & Xt & Yt & Tt & Cells).
assert(Qt:has_word t (strlit "q") qb) by (unfold has_word;rewrite(framed_sound (strlit "q") reduce_then_rotate eq_refl _ _ _ Run Logic.I);exact Q).
repeat first [assumption|exact(stable_reduced_array mid t b (Cells b Br Sb) Rb)|exact(stable_reduced_array mid t a (Cells a Ar Sa) Ra)|split].
Qed.
Theorem workspace_after_pass {F} (s t:state 64 F) a b qb x y tmp:
mapped s ->inverse_workspace s a b qb x y tmp ->evaluate(euclid_pass,s)=(None,t) ->
inverse_workspace t b a qb y tmp x.
Proof.
intros M Workspace Run;assert(Arrays:pass_arrays s) by (apply workspace_arrays;exists a,b,qb,x,y,tmp;exact Workspace).
destruct Workspace as [A B Q X Y T Ra Rb Aa Ab Al Rq Ar Br Qa Qb AB Sx Sy St].
destruct(pass_rotation_run _ _ _ _ (reached_root euclid_pass s) Run) as (u & last & Path & _ & Rot & _).
destruct(pass_supplies_rotation _ _ M Arrays Path) as (n & Inputs).
assert(Registers:forall key,In key workspace_keys ->
FLOOKUP(locals u)key=FLOOKUP(locals s)key /\FLOOKUP(locals t)key=FLOOKUP(locals last)key /\memory t=memory last)
by (intros key In;exact(pass_registers s t u last key In Path Run Rot)).
assert(Enter:forall key w,In key workspace_keys ->has_word s key w ->has_word u key w)
by (intros key w In;unfold has_word;rewrite(proj1(Registers key In));trivial).
assert(Exit:forall key w,In key workspace_keys ->has_word last key w ->has_word t key w)
by (intros key w In;unfold has_word;rewrite(proj1(proj2(Registers key In)));trivial).
Ltac workspace_key := cbn [workspace_keys List.map In];auto 7.
destruct(rotated_operands u last a b qb x y tmp n Inputs
(Enter (strlit "r0") _ ltac:(workspace_key) A) (Enter (strlit "r1") _ ltac:(workspace_key) B) (Enter (strlit "q") _ ltac:(workspace_key) Q)
(Enter (strlit "s0") _ ltac:(workspace_key) X) (Enter (strlit "s1") _ ltac:(workspace_key) Y) (Enter (strlit "tmp") _ ltac:(workspace_key) T) Br (proj2(proj2 St)) Rot)
as (At & Bt & Qt & Xt & Yt & Tt & Rb' & Ra').
pose proof(proj2(proj2(Registers (strlit "r0") ltac:(workspace_key)))) as Mem.
assert(Cells:forall base,stable_coefficients last t base) by (intros base j k J K;unfold coefficient_cell;rewrite Mem;reflexivity).
pose proof(proj1(evaluate_invariants _ _ _ _ Run)) as Dom.
constructor;try assumption;try solve[eapply Exit;[workspace_key|assumption]].
- exact(stable_reduced_array last t b (Cells b) Rb').
- exact(stable_reduced_array last t a (Cells a) Ra').
- unfold accessible_coefficients;rewrite Dom;exact Ab.
- unfold accessible_coefficients;rewrite Dom;exact Aa.
- unfold separated_ranges in *;tauto.
- apply scratch_swapped;exact Sy.
- apply scratch_swapped;exact St.
- apply scratch_swapped;exact Sx.
Qed.
End QbCx.

Module Qbj1.
Import Base.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QaB QbQ Qatm Qxv QatI Qauy QatJ QatK.
Open Scope N_scope.
Import Ast.
Import QVF QJ Qauz Qaxf QaDC Qgw Qxh.
Import QaK1 Qax1 QcE QaN QaF QQ.
Import QaL QaB QaPD.
Import extra.
Import QaLP QaM Qhi QOZ.
Import QaBM QaPB Qauz Qax1 Qaxf Qaz8 Q4o QaoP Qiw QaAy.
Import Qav6 Qf8 Qce Qgr QaCk QaCl Qe5 QaCR QgV QacJ Qa8 QaCS.
Import lemmas.
Import Qbcx Qbd9.
Import QaYE.
Import alignment.
Import QbmF QbrW QaYE.
Import QbyJ.
Import alignment.
Import QbCx Qa7J Qvc.
Import Parameters.
Lemma workspace_separated hp i j:inverse_space hp ->i<6 ->j<6 ->i<>j ->
separated_ranges (array_base hp i)(array_base hp j).
Proof. intros (_ & Cap & _) I J Diff;change(w2n hp+2496<=2952790016) in Cap.
unfold separated_ranges;rewrite !array_base_value by (change(dimword 64) with 18446744073709551616;lia);lia.
Qed.
Lemma workspace_room hp i:inverse_space hp ->i<6 ->w2n(array_base hp i)+416<dimword 64.
Proof. intros (_ & Cap & _) I;change(w2n hp+2496<=2952790016) in Cap.
rewrite array_base_value;change(dimword 64) with 18446744073709551616;lia.
Qed.
End Qbj1.

Module QRZ.
Import Base.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QaB QbQ Qatm Qxv QatI Qauy QatJ QatK.
Open Scope N_scope.
Import Ast.
Import QVF QJ Qauz Qaxf QaDC Qgw Qxh.
Import QaK1 Qax1 QcE QaN QaF QQ.
Import QaL QaB QaPD.
Import extra.
Import QaLP Qbu QgH.
Import Qbpl Qab QQ QcE.
Lemma path_visits {F} mark target (u:state 64 F) p s:caller_path mark target u p s ->
forall root start,reached root start p s ->reached root start target u.
Proof.
induction 1;intros root start R;[exact R|..];apply IHcaller_path;eapply reached_child;[exact R| |exact R| |exact R|].
- eapply dec_run;eassumption.
- eapply seq_right_run;eassumption.
- eapply continuation_run;eassumption.
Qed.
Lemma observed_cut_price {F} mark key p target prefix suffix (s:state 64 F) r t k:
normal_tail mark key p=Some target ->
@fine_budget F statement_steps (before_mark mark p) prefix ->1<=suffix ->
(forall u,caller_path mark target u p s ->mapped u ->forall r last j,
evaluate(target,u)=(r,last) ->r<>Some TimeOut ->source_work statement_steps target u=Some j ->j<=suffix) ->
mapped s ->evaluate(p,s)=(r,t) ->r<>Some TimeOut ->source_work statement_steps p s=Some k ->
k+1<=prefix+suffix.
Proof.
intros Shape Prefix Positive Pay M E Good W;destruct(cut_or_visit _ _ _ _ Shape s) as [[BE BW]|(u & Path)].
- pose proof(Prefix _ _ _ _ M (eq_trans BE E) Good (eq_trans BW W));lia.
- destruct(path_result _ _ _ _ _ Path _ _ E) as (last & Run).
destruct(source_work_total statement_steps target u) as (j & J).
destruct(prefix_work_split _ _ _ _ _ Path _ _ W J) as (z & i & PE & PW & Eq).
pose proof(Prefix _ _ _ _ M PE ltac:(discriminate) PW).
pose proof(Pay u Path (path_mapped p s target u M (path_visits _ _ _ _ _ Path p s (reached_root p s))) r last j Run Good J);lia.
Qed.
End QRZ.

Module QbaO.
Import Base.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QaB QbQ Qatm Qxv QatI Qauy QatJ QatK.
Open Scope N_scope.
Import Ast.
Import QVF QJ Qauz Qaxf QaDC Qgw Qxh.
Import QaK1 Qax1 QcE QaN QaF QQ.
Import QaL QaB QaPD.
Import extra.
Import QaLP QaM Qhi QOZ.
Import QaBM QaPB Qauz Qax1 Qaxf Qaz8 Q4o QaoP Qiw QaAy.
Import Qav6 Qf8 Qce Qgr QaCk QaCl Qe5 QaCR QgV QacJ Qa8 QaCS.
Import lemmas.
Import Qbcx Qbd9.
Import QaYE.
Import alignment.
Import QbmF QbrW QaYE.
Import QbyJ.
Import alignment.
Import QbCx Qbpl Qbu QaFj QdD QgH.




Definition inverse_driver_mark (p:prog 64):=match p with Seq (While (Const _) _) _=>true|_=>false end.
Definition inverse_driver:=match normal_tail inverse_driver_mark (strlit "unused") QaFj.inverse_body with Some p=>p|None=>panLang.Skip end.
Definition inverse_finish:=match inverse_driver with Seq _ q=>q|_=>panLang.Skip end.
Example driver_shape:inverse_driver=Seq euclid_outer inverse_finish.
Proof. reflexivity. Qed.
Example driver_path:normal_tail inverse_driver_mark (strlit "unused") QaFj.inverse_body=Some inverse_driver.
Proof. reflexivity. Qed.
Abbreviation init_quote:=(normal_quote(normal_lookup scalar_table)(before_mark inverse_driver_mark QaFj.inverse_body)).
Abbreviation finish_quote:=(counted_quote(normal_lookup scalar_table) 2 inverse_finish).
Definition init_cost:=14187748937359.
Definition finish_cost:=6125082604576892342248509215993836814691.
Example init_finish_prices:(init_quote,finish_quote)=(Some init_cost,Some finish_cost).
Proof. vm_compute;reflexivity. Qed.
Local Opaque euclid_outer inverse_finish source_work evaluate normal_lookup scalar_table.


Import QRZ.
End QbaO.

Module QbhY.
Import Base.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QaB QbQ Qatm Qxv QatI Qauy QatJ QatK.
Open Scope N_scope.
Import Ast.
Import QVF QJ Qauz Qaxf QaDC Qgw Qxh.
Import QaK1 Qax1 QcE QaN QaF QQ.
Import QaL QaB QaPD.
Import extra.
Import QaLP QaM Qhi QOZ.
Import QaBM QaPB Qauz Qax1 Qaxf Qaz8 Q4o QaoP Qiw QaAy.
Import Qav6 Qf8 Qce Qgr QaCk QaCl Qe5 QaCR QgV QacJ Qa8 QaCS.
Import lemmas.
Import Qbcx Qbd9.
Import QaYE.
Import alignment.
Import QbmF QbrW QaYE.
Import QbyJ.
Import alignment.
Import QbCx Qa7J Qvc.
Import Parameters.
Import QbaO Qay Qc2 Qbj1 QRZ.
Local Opaque evaluate guest_table.




Lemma initialization_registers k:In k workspace_keys ->incoming_slot inverse_driver_mark k initialized_body=true.
Proof. cbn [workspace_keys List.map In];intros [<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]];reflexivity. Qed.
Lemma layout_after_initialization {F} (s u:state 64 F) hp:named_array_layout s hp ->
caller_path inverse_driver_mark inverse_driver u initialized_body s ->named_array_layout u hp.
Proof.
intros Layout Path name i Nth;unfold has_word;rewrite(incoming_slot_sound _ name _ _ _ _ Path).
- exact(Layout name i Nth).
- apply initialization_registers;assert(H:In name array_names) by (eapply nth_error_In;exact Nth).
cbn [array_names workspace_keys List.map In] in H|-*;tauto.
Qed.
End QbhY.

Module Quv.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import extra.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbmD QJC QaI QaC QaZ QbQ QaB.
Open Scope N_scope.
Local Opaque evaluate.
Import QazO Qnj QlJ Qaj QZ Qau.
Definition copy_source off:exp 64:=Op Add ([Var Local(strlit "src");Var Local(strlit "i")]++
if off=?0 then [] else [Const(n2w off)]).
Lemma copy_source_eval {F} (s:state 64 F) src x off:has_word s (strlit "src") src ->has_word s (strlit "i")(n2w x) ->
eval s (copy_source off)=Some(ValWord(src+n2w(x+off))%w).
Proof. intros S I;unfold copy_source;destruct(N.eqb_spec off 0) as [->|NZ];cbn [app eval extra.OPT_MMAP];rewrite S,I.
- change(Some(ValWord(src+(n2w x+n2w 0))%w)=Some(ValWord(src+n2w(x+0))%w));rewrite(proj1 WORD_ADD_0),N.add_0_r;reflexivity.
- change(Some(ValWord(src+(n2w x+(n2w off+n2w 0)))%w)=Some(ValWord(src+n2w(x+off))%w));rewrite(proj1 WORD_ADD_0),word_add_n2w;reflexivity.
Qed.
Lemma load_scalar_word {F} (s:state 64 F) e p v:
eval s e=Some(ValWord p) ->eval s (panLang.Load One e)=Some v ->
exists w,v=ValWord w /\memory s p=panSem.Word w.
Proof.
intros A V;cbn [eval] in V;rewrite A in V;destruct(is_wf_shape _ _) in V;[|discriminate V].
unfold mem_load in V;cbn [mem_load_f ValWord] in V;destruct(classical_dec (pred_set.IN p (memaddrs s))) in V;[|discriminate V].
destruct(memory s p) as [w] eqn:W;injection V as <-;exists w;auto.
Qed.
Definition copied_words {F} (origin s:state 64 F) src dst count:=
(forall k,k<48 ->memory s (src+n2w(8*k))%w=memory origin (src+n2w(8*k))%w) /\
(forall k,k<count ->memory s (dst+n2w(8*k))%w=memory origin (src+n2w(8*k))%w).


Definition copy_lane off:=copy_store false off (copy_source off).


Definition wide_copy_body:prog 64:=Seq(copy_lane 0)(Seq(copy_lane 8)(Seq(copy_lane 16)(Seq(copy_lane 24)
(Assign Local(strlit "i")(increment(strlit "i")(n2w 32)))))).
Example actual_wide_copy:wide_block memcpy_parts=wide_copy_body.
Proof. reflexivity. Qed.






Import QaU Qe2 Qdk.
Lemma copy_mask_union (a b c:word 64):((a||b)&&c)%w=((a&&c)||(b&&c))%w.
Proof. bitwise. Qed.
Lemma aligned_copy_test {F} (s:state 64 F) src dst:
has_word s (strlit "src") src ->has_word s (strlit "dst") dst ->aligned 3 src ->aligned 3 dst ->
eval s (alignment_test memcpy_parts)=Some(ValWord(n2w 1)).
Proof.
intros S D As Ad;apply aligned_bitwise_and in As,Ad;cbn [alignment_test memcpy_parts recover_scan guestFn_memcpy body eval extra.OPT_MMAP];rewrite S,D.
change(Some(ValWord(if bool_decide((((dst||(src||n2w 0))&&n2w 7)%w=n2w 0)) then (n2w 1:word 64) else n2w 0))=Some(ValWord(n2w 1))).
rewrite(proj1(proj2(proj2(proj2(WORD_OR_CLAUSES src))))),copy_mask_union.
change((src && n2w 7)%w=n2w 0) in As;change((dst && n2w 7)%w=n2w 0) in Ad.
rewrite Ad,As;reflexivity.
Qed.
End Quv.

Module QbmG.
Import Base.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QaB QbQ Qatm Qxv QatI Qauy QatJ QatK.
Open Scope N_scope.
Import Ast.
Import QVF QJ Qauz Qaxf QaDC Qgw Qxh.
Import QaK1 Qax1 QcE QaN QaF QQ.
Import QaL QaB QaPD.
Import extra.
Import QaLP QaM Qhi QOZ.
Import QaBM QaPB Qauz Qax1 Qaxf Qaz8 Q4o QaoP Qiw QaAy.
Import Qav6 Qf8 Qce Qgr QaCk QaCl Qe5 QaCR QgV QacJ Qa8 QaCS.
Import lemmas.
Import Qaz8 Qa7J Qa8 Qxv Qax0 QamF QaoP QaC.
Local Opaque evaluate.
Import QazO QbyI Qvc Qbj1 QJC QbaO QbhY Qau QZ Qdk.
Import alignment.
Import Quv QlJ Qa9.
Import QIu QaFj QdD QYr QdV QdQ Qxz QaZX Qaj QaYD QbO QaoV.
Definition pairing_charge_expr:exp 64:=Op asm.Add [Panop Mul [Const(n2w 34000);RField 0 (Var Local(strlit "qr"))];Const(n2w 45000)].
Definition pair_meter:prog 64:=panLang.Call (Some(None,None))(strlit "charge_gas")[pairing_charge_expr].


Definition pair_fee q:=45000+34000*q.
Definition paid_pair_limit:=5881.


Lemma pair_fee_eval {F} (s:state 64 F) q r:
FLOOKUP(locals s)(strlit "qr")=Some(panSem.RStruct [ValWord q;ValWord r]) ->
eval s pairing_charge_expr=Some(ValWord(n2w(pair_fee(w2n q)))).
Proof.
intros Q;cbn [pairing_charge_expr eval extra.OPT_MMAP];rewrite Q.
change(Some(ValWord((n2w 34000*q)+(n2w 45000+n2w 0))%w)=Some(ValWord(n2w(pair_fee(w2n q))))).
rewrite(proj1 WORD_ADD_0);replace q with (n2w(w2n q):word 64) at 1 by apply n2w_w2n;rewrite word_mul_n2w,word_add_n2w;unfold pair_fee;rewrite N.add_comm;reflexivity.
Qed.
Theorem paid_pair_count {F} (s t:state 64 F) ev balance q r:
code s=guest_table ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->
eval s (gas_load(strlit "ev")64)=Some(ValWord balance) ->
FLOOKUP(locals s)(strlit "qr")=Some(panSem.RStruct[ValWord q;ValWord r]) ->
pair_fee(w2n q)<dimword 64 ->w2n balance<=200000000 ->evaluate(pair_meter,s)=(None,t) ->
exists left,memory t (ev+n2w 64)%w=panSem.Word left /\w2n left+pair_fee(w2n q)=w2n balance /\w2n q<=paid_pair_limit.
Proof.
intros C Ev Gas QR Fits Cap E;destruct(ordinary_call_exit _ _ _ _ _ E Logic.I) as (vs & p & ls & sh & ret & mid & Args & Look & Run & _ & ->).
change(match eval s pairing_charge_expr with Some v=>Some[v]|None=>None end=Some vs) in Args.
rewrite(pair_fee_eval s q r QR) in Args;injection Args as <-.
assert(Decl:FLOOKUP guest_table(strlit "charge_gas")=Some([(strlit "amount",One)],(function_body guestFn_charge_gas,One))) by (vm_compute;reflexivity).
unfold lookup_code in Look;rewrite C,Decl in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Run with evaluate(_,?entry)=_=>destruct(charge_gas_debit entry mid ev balance (n2w(pair_fee(w2n q))) ret Ev eq_refl Gas Run) as (left & Cell & Eq) end.
rewrite w2n_n2w,N.mod_small in Eq by exact Fits;exists left;split;[exact Cell|split;[lia|unfold pair_fee in Eq;unfold paid_pair_limit;lia]].
Qed.
End QbmG.

Module QaLQ.
Import Base.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QaB QbQ Qatm Qxv QatI Qauy QatJ QatK.
Open Scope N_scope.
Import Ast.
Import QVF QJ Qauz Qaxf QaDC Qgw Qxh.
Import QaK1 Qax1 QcE QaN QaF QQ.
Import QaL QaB QaPD.
Import extra.
Import QaLP QaM Qhi QOZ.
Import QaBM QaPB Qauz Qax1 Qaxf Qaz8 Q4o QaoP Qiw QaAy.
Import Qav6 Qf8 Qce Qgr QaCk QaCl Qe5 QaCR QgV QacJ Qa8 QaCS.
Import lemmas.
Import Qaz8 Qa7J Qa8 Qxv Qax0 QamF QaoP QaC.
Local Opaque evaluate.
Import QazO QbyI Qvc Qbj1 QJC QbaO QbhY Qau QZ Qdk.
Import alignment.
Import Quv QlJ Qa9.
Import QIu QaFj QdD QYr QdV QdQ Qxz QaZX Qaj QaYD QbO QaoV.
Import QbmG.
Definition pre_pair:=function_body guestFn_pre_alt_bn128_pairing_check.
Definition bind_result:=match pre_pair with Dec _ _ _ (Dec _ _ _ (DecCall _ _ _ _ (Seq _ (Seq _ p))))=>p|_=>panLang.Skip end.
Definition length_guard:=match pre_pair with Dec _ _ _ (Dec _ _ _ (DecCall _ _ _ _ (Seq _ (Seq p _))))=>p|_=>panLang.Skip end.
Definition check_args:=match bind_result with DecCall _ _ _ es _=>es|_=>[] end.




Lemma length_fallthrough {F} (s t:state 64 F):evaluate(length_guard,s)=(None,t) ->t=s.
Proof.
intro E;rewrite evaluate_eqn in E;cbn [length_guard pre_pair function_body guestFn_pre_alt_bn128_pairing_check body evaluate_body] in E.
lazymatch type of E with context[eval s ?g]=>destruct(eval s g) as [[[w]|vs|nm vs]|] end;try discriminate E.
destruct(negb _) in E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E.
- repeat match type of E with context[match ?x with _=>_ end]=>destruct x eqn:? in E end;discriminate E.
- injection E as <-;reflexivity.
Qed.
Lemma paid_check_entry {F} (charge paid at_call:state 64 F) ev balance q rem pc ls rt:
code charge=guest_table ->FLOOKUP(globals charge)(strlit "ev")=Some(ValWord ev) ->
eval charge (gas_load(strlit "ev")64)=Some(ValWord balance) ->
FLOOKUP(locals charge)(strlit "qr")=Some(panSem.RStruct[ValWord q;ValWord rem]) ->
pair_fee(w2n q)<dimword 64 ->w2n balance<=200000000 ->evaluate(pair_meter,charge)=(None,paid) ->
evaluate(length_guard,paid)=(None,at_call) ->
entry_call at_call (strlit "bn254_pairing_check") check_args pc ls rt ->
pc=function_body guestFn_bn254_pairing_check /\has_word (set_locals ls(dec_clock at_call)) (strlit "n_pairs") q /\w2n q<=paid_pair_limit.
Proof.
intros C Ev G QR Fit Cap E Guard Entry;pose proof(length_fallthrough _ _ Guard);subst at_call.
destruct(paid_pair_count _ _ _ _ _ _ C Ev G QR Fit Cap E) as (left & _ & _ & Bound).
assert(Loc:locals paid=locals charge) by (exact(proj1(QaZ.discard_done _ _ _ _ E))).
destruct Entry as (vs & Args & Look & _).
change(check_args) with ([panLang.Load One(Op asm.Add[Var Local(strlit "msg");Const(n2w 88)]);RField 0(Var Local(strlit "qr"))]:list(exp 64)) in Args.
cbn [extra.OPT_MMAP] in Args;destruct(eval paid (panLang.Load One(Op asm.Add[Var Local(strlit "msg");Const(n2w 88)]))) as [ptr|] eqn:ReadPtr in Args;[|discriminate Args].
assert(Q:eval paid (RField 0(Var Local(strlit "qr")))=Some(ValWord q)) by (cbn [eval];rewrite Loc,QR;reflexivity).
rewrite Q in Args;injection Args as <-.
assert(Decl:FLOOKUP guest_table(strlit "bn254_pairing_check")=Some([(strlit "pairs",One);(strlit "n_pairs",One)],(function_body guestFn_bn254_pairing_check,One))) by (vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(evaluate_code_invariant _ _ _ _ E),C,Decl in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
split;[reflexivity|split;[reflexivity|exact Bound]].
Qed.
End QaLQ.

Module QbVu.
Import Base.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QaB QbQ Qatm Qxv QatI Qauy QatJ QatK.
Open Scope N_scope.
Import Ast.
Import QVF QJ Qauz Qaxf QaDC Qgw Qxh.
Import QaK1 Qax1 QcE QaN QaF QQ.
Import QaL QaB QaPD.
Import extra.
Import QaLP QaM Qhi QOZ.
Import QaBM QaPB Qauz Qax1 Qaxf Qaz8 Q4o QaoP Qiw QaAy.
Import Qav6 Qf8 Qce Qgr QaCk QaCl Qe5 QaCR QgV QacJ Qa8 QaCS.
Import lemmas.
Import Qaz8 Qa7J Qa8 Qxv Qax0 QamF QaoP QaC.
Local Opaque evaluate.
Import QazO QbyI Qvc Qbj1 QJC QbaO QbhY Qau QZ Qdk.
Import alignment.
Import Quv QlJ Qa9.
Import QIu QaFj QdD QYr QdV QdQ Qxz QaZX Qaj QaYD QbO QaoV.
Import QbmG.
Definition pairing_check:=function_body guestFn_bn254_pairing_check.
Definition pair_body:=match first_while pairing_check with Some(While _ p)=>p|_=>panLang.Skip end.
Definition pair_guard:=Cmp asm.Lower (Var Local(strlit "i")) (Var Local(strlit "n_pairs")):exp 64.
Definition pair_loop:=While pair_guard pair_body.




Abbreviation iteration_quote:=(normal_quote(normal_lookup scalar_table) pair_body).
Import Qbu Qbpl QRZ.
Definition pair_iteration_cost:=1309720288254072318578631282303176487215519498.
Definition pair_driver_mark (p:prog 64):=match p with Seq(While _ _) _=>true|_=>false end.
Definition pair_driver:=match normal_tail pair_driver_mark (strlit "n_pairs") pairing_check with Some p=>p|None=>panLang.Skip end.
Definition pair_finish:=match pair_driver with Seq _ q=>q|_=>panLang.Skip end.






Abbreviation prefix_quote:=(normal_quote(normal_lookup scalar_table)(before_mark pair_driver_mark pairing_check)).
Abbreviation finish_quote:=(normal_quote(normal_lookup(inverse_table QaFj.inverse_cost))pair_finish).
Import Qtv Qq2.
Definition pair_prefix_cost:=5180919557135.
Definition pair_finish_cost:=7094887353231421776903066116751113958866061.


Example checked_prefix:prefix_quote=Some pair_prefix_cost.
Proof. vm_compute;reflexivity. Qed.


Definition pair_loop_cost_at count:=statement_steps pair_loop+(statement_steps pair_loop+pair_iteration_cost)*count.
Definition pair_loop_cost:=pair_loop_cost_at paid_pair_limit.
Definition pair_check_cost_at count:=pair_prefix_cost+pair_loop_cost_at count+pair_finish_cost.
Definition paid_check_cost:=pair_check_cost_at paid_pair_limit.







Local Opaque pair_body statement_steps normal_lookup scalar_table source_work ranked_fine_work.


Local Opaque pair_loop pair_finish evaluate source_work.
End QbVu.

Module QbyK.
Import Base.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QaB QbQ Qatm Qxv QatI Qauy QatJ QatK.
Open Scope N_scope.
Import Ast.
Import QVF QJ Qauz Qaxf QaDC Qgw Qxh.
Import QaK1 Qax1 QcE QaN QaF QQ.
Import QaL QaB QaPD.
Import extra.
Import QaLP QaM Qhi QOZ.
Import QaBM QaPB Qauz Qax1 Qaxf Qaz8 Q4o QaoP Qiw QaAy.
Import Qav6 Qf8 Qce Qgr QaCk QaCl Qe5 QaCR QgV QacJ Qa8 QaCS.
Import lemmas.
Import Qaz8 Qa7J Qa8 Qxv Qax0 QamF QaoP QaC.
Local Opaque evaluate.
Import QazO QbyI Qvc Qbj1 QJC QbaO QbhY Qau QZ Qdk.
Import alignment.
Import Quv QlJ Qa9.
Import QIu QaFj QdD QYr QdV QdQ Qxz QaZX Qaj QaYD QbO QaoV.
Import QbVu QbmG Q1s Qa2A QPa.
Definition paid_pair_table:=(inverse_table QaFj.inverse_cost) |+ (strlit "bn254_pairing_check",paid_check_cost).
Definition paid_pre_table:=add_counted_call paid_pair_table (strlit "pre_alt_bn128_pairing_check").
Abbreviation paid_dispatch_quote:=(import_quote modexp_table paid_pre_table (strlit "pre_alt_bn128_pairing_check") pre_body).
Import QaLQ Qay.
Definition paid_dispatch_cost:=39809379277935734712148267198675288452418250709401114605982490.










Local Opaque normal_lookup guest_table paid_check_cost paid_pair_table paid_pre_table paid_dispatch_cost.


Import QbKZ QUm QbGc.
Import GasLimit.
End QbyK.

Module Qmj.
Import Base.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaL QJ QbmG QaLQ QbyK Qaj QN QU QQ QaDC.
Open Scope N_scope.

Definition checker_binding (p:prog 64) :=
match p with DecCall _ _ f _ _=>bool_decide(f=strlit "bn254_pairing_check")|_=>false end.





Lemma follow_sequence {F} mark target (u s:state 64 F) a b :
mark (Seq a b)=false -> caller_path mark target u (Seq a b) s ->
exists z,evaluate(a,s)=(None,z) /\caller_path mark target u b z.
Proof. intros Off P;inversion P;subst;try congruence;eauto. Qed.
Lemma marked_state {F} mark p (u s:state 64 F):
mark p=true -> caller_path mark p u p s ->u=s.
Proof. intros On P;inversion P;subst;congruence. Qed.

Import Qaa QbO.



Definition charge_inputs {F} (s:state 64 F):=exists ev balance q rem,
code s=guest_table /\ FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) /\
eval s (gas_load(strlit "ev")64)=Some(ValWord balance) /\
FLOOKUP(locals s)(strlit "qr")=Some(panSem.RStruct[ValWord q;ValWord rem]) /\
pair_fee(w2n q)<dimword 64 /\w2n balance<=200000000.
End Qmj.

Module Qji.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import asm.
Import panLang.
Import panSem panProps.
Import QU QdQ Qg3 QQ Qhv QqU QtF QdV Qlj.
Open Scope N_scope.

Import Parameters SourceSemantics.
Import string.
Import mlstring.
Import QN QT Qje.
Import Ast.

Import QsG Qa1 Qsx Qk2 QmS QSE Qg3.
Import QuA Qvy QbQ Qu4 QaZ QaB QaU.


Local Opaque evaluate.
Definition q_update:exp 64:=Op Or [local_arg "q";panLang.Shift ast.Lsl (Const(n2w 1)) (local_arg "i")].
Definition bit_body:=Seq (subtract_one(strlit "i")) division32_tail.
Definition bit_loop:=While (countdown_guard(strlit "i")) bit_body.
Definition rem_shift:=match division32_tail with Seq (Assign _ _ e) _=>e|_=>Const(n2w 0) end.
Definition rem_test:=match division32_tail with Seq _ (If e _ _)=>e|_=>Const(n2w 0) end.
Definition rem_sub:=match division32_tail with Seq _ (If _ (Seq (Assign _ _ e) _) _)=>e|_=>Const(n2w 0) end.
Definition small_quotient (q:word 64):=w2n q<2^32.

Lemma or_fits x y bits:0<bits -> x<2^bits -> y<2^bits -> N.lor x y<2^bits.
Proof.
intros B X Y;destruct (N.eq_dec x 0) as [->|X0];[rewrite N.lor_0_l;exact Y|].
destruct (N.eq_dec y 0) as [->|Y0];[rewrite N.lor_0_r;exact X|].
destruct (N.eq_dec (N.lor x y) 0) as [->|NZ];[lia|].
apply (proj2(N.log2_lt_pow2 (N.lor x y) bits ltac:(lia)));rewrite N.log2_lor.
apply N.max_lub_lt;[apply (proj1(N.log2_lt_pow2 x bits ltac:(lia)))|apply (proj1(N.log2_lt_pow2 y bits ltac:(lia)))];assumption.
Qed.
Lemma update_fits {F} (s:state 64 F) q i v :
has_word s (strlit "q") q -> has_word s (strlit "i") i ->
small_quotient q -> w2n i<32 -> eval s q_update=Some v ->
exists w,v=ValWord w /\ small_quotient w.
Proof.
intros Q I Low Bits E;cbn [q_update local_arg eval extra.OPT_MMAP] in E;rewrite Q,I in E.
cbn [ValWord wordLang.word_sh] in E.
assert (Lt:(dimindex 64 <=? w2n i)=false) by (apply N.leb_gt;change (w2n i<64);lia).
unfold wordLang.word_sh in E;rewrite Lt,Bool.andb_false_r in E.
change (Some(ValWord(word_or q (word_or (word_lsl (n2w 1) (w2n i)) (n2w 0))))=Some v) in E.
injection E as <-;eexists;split;[reflexivity|]. unfold small_quotient,word_or.
rewrite word_lsl_n2w;change (dimindex 64-1) with 63;destruct (N.ltb_spec 63 (w2n i));[lia|].
rewrite N.mul_1_l;change (w2n(n2w 0:word 64)) with 0;rewrite !w2n_n2w,N.lor_0_r.
assert (S:2^w2n i<2^32) by (apply N.pow_lt_mono_r;lia).
change (dimword 64) with 18446744073709551616 in *.
assert (S64:2^w2n i<18446744073709551616) by (eapply N.lt_trans;[exact S|reflexivity]).
rewrite !(N.mod_small (2^w2n i) _ S64).
assert (O:=or_fits (w2n q) (2^w2n i) 32 ltac:(lia) Low S).
rewrite N.mod_small;[exact O|eapply N.lt_trans;[exact O|reflexivity]].
Qed.

Definition bit_invariant {F} (s:state 64 F) := exists i q,
has_word s (strlit "i") i /\ has_word s (strlit "q") q /\ w2n i<=32 /\ small_quotient q.
Lemma bit_step {F} (s t:state 64 F) i q :
has_word s (strlit "i") i -> has_word s (strlit "q") q ->
0<w2n i<=32 -> small_quotient q -> evaluate(bit_body,s)=(None,t) -> bit_invariant t.
Proof.
intros I Q Range Low Run.
change bit_body with (Seq (subtract_one(strlit "i")) (Seq (Assign Local (strlit "r") rem_shift)
(If rem_test (Seq (Assign Local(strlit "r") rem_sub) (Assign Local(strlit "q") q_update)) Skip))) in Run.
destruct (seq_done _ _ _ _ Run) as (u & Dec & Tail).
destruct (assignment_state _ _ _ _ Dec) as (iv & V & ->).
cbn [eval extra.OPT_MMAP] in V;rewrite I in V;injection V as <-.
set (j:=(i-n2w 1)%w);set (u:=set_var (strlit "i") (ValWord j) s) in *.
assert (J:w2n j<32) by (unfold j;rewrite word_sub_w2n;[change (w2n(n2w 1:word 64)) with 1;lia|apply WORD_LS;change (1<=w2n i);lia]).
destruct (seq_done _ _ _ _ Tail) as (z & Shift & Branch);destruct (assignment_state _ _ _ _ Shift) as (rv & _ & ->).
set (z:=set_var (strlit "r") rv u) in *.
assert (Slots:has_word z (strlit "q") q /\ has_word z (strlit "i") j).
{ unfold z,u,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto. }
destruct Slots as (ZQ & ZI).
destruct (if_or_skip _ _ _ _ Branch) as [(flag & _ & _ & Take)| ->].
- destruct (seq_done _ _ _ _ Take) as (z' & R & WriteQ);destruct (assignment_state _ _ _ _ R) as (v & _ & ->).
set (b:=set_var (strlit "r") v z) in *.
assert (B:has_word b (strlit "q") q /\ has_word b (strlit "i") j).
{ unfold b,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto. }
destruct (assignment_state _ _ _ _ WriteQ) as (x & X & ->).
destruct (update_fits b q j x (proj1 B) (proj2 B) Low J X) as (w & -> & W).
exists j,w;unfold has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;repeat split;try apply (proj2 B);auto;lia.
- exists j,q;repeat split;auto;lia.
Qed.

Fixpoint assignments_only (p:prog 64) := match p with
|Assign _ _ _|Skip=>true |Seq a b|If _ a b=>assignments_only a && assignments_only b | _=>false end.
Lemma assignment_outcomes {F} p : assignments_only p=true -> forall (s t:state 64 F) r,
evaluate(p,s)=(r,t) -> r=None \/ r=Some Error.
Proof.
induction p;intros Check st fin r E;try discriminate Check;rewrite evaluate_eqn in E;cbn [evaluate_body] in E.
- injection E as <- <-;auto.
- destruct (eval st e);[destruct (is_valid_value _ _ _ _)|];injection E as <- <-;auto.
- apply Bool.andb_true_iff in Check as (A & B);rewrite fix_clock_evaluate in E.
destruct (evaluate(p1,st)) as [res u] eqn:L;destruct (IHp1 A _ _ _ L) as [Normal|Bad];subst res;[exact (IHp2 B _ _ _ E)|injection E as <- <-;auto].
- apply Bool.andb_true_iff in Check as (A & B);destruct (eval st e) as [[[v]| | ]|];try solve [injection E as <- <-;auto].
destruct (negb _);[exact (IHp1 A _ _ _ E)|exact (IHp2 B _ _ _ E)].
Qed.

Lemma bit_loop_post {F} (s t:state 64 F) :
bit_invariant s -> evaluate(bit_loop,s)=(None,t) -> bit_invariant t.
Proof.
remember (clock s) as fuel;revert s Heqfuel;induction fuel as [fuel IH] using (well_founded_induction N.lt_wf_0).
intros s -> Inv E;rewrite evaluate_eqn in E;cbn [bit_loop evaluate_body] in E;rewrite fix_clock_evaluate in E.
destruct Inv as (i & q & I & Q & Small & Low).
cbn [countdown_guard eval] in E;rewrite I in E;cbn [ValWord word_cmp] in E;rewrite word_lt_Zs in E.
destruct (Z.ltb_spec (Zs(n2w 0:word 64)) (Zs i)) as [l|neg];[|injection E as <-;exists i,q;auto].
assert (Pos:0<w2n i) by (change (0<Zs i)%Z in l;unfold Zs in l;destruct (_<=?_) in l;lia).
destruct (clock s=?0) eqn:C;[discriminate|apply N.eqb_neq in C].
destruct (evaluate(bit_body,dec_clock s)) as [res u] eqn:B.
destruct (assignment_outcomes bit_body eq_refl _ _ _ B) as [Normal|Bad];subst res;[|discriminate E].
pose proof (evaluate_clock _ _ _ _ B) as Time;change (clock u<=clock s-1) in Time.
apply (IH (clock u) ltac:(lia) u eq_refl);[exact (bit_step (dec_clock s) u i q I Q ltac:(lia) Low B)|exact E].
Qed.

Import Qgg.
Theorem division32_quotient {F} (s t:state 64 F) val :
evaluate(function_body guestFn_div64by32,s)=(Some(panSem.Return val),t) ->
exists q remainder,val=panSem.RStruct[ValWord q;remainder] /\ small_quotient q.
Proof.
intro E;destruct (returned_decl _ _ _ _ _ _ _ E) as (q0 & s1 & Init & B1 & _);injection Init as <-.
destruct (returned_decl _ _ _ _ _ _ _ B1) as (r0 & s2 & _ & B2 & _).
destruct (returned_decl _ _ _ _ _ _ _ B2) as (i0 & s3 & Init & B3 & _);injection Init as <-.
set (entry:=set_var (strlit "i") (ValWord(n2w 32)) (set_var (strlit "r") r0 (set_var (strlit "q") (ValWord(n2w 0)) s))).
change (evaluate(Seq bit_loop division32_result,entry)=(Some(panSem.Return val),s3)) in B3.
rewrite evaluate_eqn in B3;cbn [evaluate_body] in B3;rewrite fix_clock_evaluate in B3.
destruct (evaluate(bit_loop,entry)) as [r u] eqn:L.
destruct r as [r|];[injection B3 as -> ->;exfalso;exact (all_returns_sound (fun _=>false) (fun _=>False) ltac:(intros e H;discriminate H) bit_loop eq_refl _ _ _ L)|].
assert (Init:bit_invariant entry).
{ exists (n2w 32),(n2w 0);unfold has_word,entry;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;repeat split;reflexivity. }
destruct (bit_loop_post entry u Init L) as (i & q & _ & Q & _ & Small).
change division32_result with (panLang.Return (panLang.RStruct[local_arg "q";local_arg "r"])) in B3.
rewrite evaluate_eqn in B3;cbn [evaluate_body eval local_arg extra.OPT_MMAP] in B3;rewrite Q in B3.
destruct (FLOOKUP(locals u)(strlit "r")) as [v|];[|discriminate].
cbn [option.OPTION_BIND option_map] in B3;destruct (_<=?_) in B3;[injection B3 as <- _;exists q,v;auto|discriminate].
Qed.

Import QaF QaN Qq2 QoH.
Local Opaque guest_table function_body.
Fixpoint estimate_site (p:prog 64) : option (prog 64) :=
match p with
|Seq a (Dec name _ _ b as tail) => if bool_decide(name=aga) then Some p else
match estimate_site a with Some q=>Some q|None=>estimate_site tail end
|Seq a b|If _ a b=>match estimate_site a with Some q=>Some q|None=>estimate_site b end
|Dec _ _ _ b|While _ b|DecCall _ _ _ _ b=>estimate_site b|_=>None end.
Definition estimate_region:=match estimate_site (function_body guestFn_divmnu) with Some p=>p|None=>Skip end.
Definition quotient_estimate:=match estimate_region with Seq a _=>a|_=>Skip end.
Definition correction_tail:=match estimate_region with Seq _ (Dec _ _ _ (Seq _ b))=>b|_=>Skip end.
Example estimate_region_ast:estimate_region=Seq quotient_estimate (Dec aga One (Const(n2w 1)) (Seq divmnu_correction correction_tail)).
Proof. reflexivity. Qed.
Definition estimate_guard:=match quotient_estimate with If g _ _=>g|_=>Const(n2w 0) end.
Definition estimate_remainder:=match quotient_estimate with If _ (Seq _ (Assign _ _ e)) _=>e|_=>Const(n2w 0) end.
Definition estimate_args:=map local_arg ["ujn";"ujn1";"vtop"].
Definition select_pair:=Seq (Assign Local qhat (RField 0 (local_arg "qr"))) (Assign Local (strlit "rhat") (RField 1 (local_arg "qr"))).
Example estimate_ast : quotient_estimate=If estimate_guard
(Seq (Assign Local qhat (Const(n2w 4294967295))) (Assign Local (strlit "rhat") estimate_remainder))
(DecCall (strlit "qr") (Comb[One;One]) (strlit "div64by32") estimate_args select_pair).
Proof. reflexivity. Qed.

Lemma keep_first {F} (s t:state 64 F) e value r :
eval s e=Some(ValWord value) ->
evaluate(Seq (Assign Local qhat e) (Assign Local(strlit "rhat") r),s)=(None,t) ->
has_word t qhat value.
Proof.
intros V E;destruct (seq_done _ _ _ _ E) as (u & A & B);destruct (assignment_state _ _ _ _ A) as (w & W & ->).
rewrite V in W;injection W as <-;destruct (assignment_state _ _ _ _ B) as (z & _ & ->).
unfold has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity.
Qed.
Lemma if_normal_side {F} (s t:state 64 F) g a b :
evaluate(If g a b,s)=(None,t) -> evaluate(a,s)=(None,t) \/ evaluate(b,s)=(None,t).
Proof.
rewrite evaluate_eqn;cbn [evaluate_body];destruct (eval s g) as [[[w]| | ]|];try discriminate.
destruct (negb _);auto.
Qed.
Lemma estimate_width {F} (s t:state 64 F) :
code s=guest_table -> evaluate(quotient_estimate,s)=(None,t) -> exists q,has_word t qhat q /\ small_quotient q.
Proof.
intros Code E;rewrite estimate_ast in E;destruct (if_normal_side _ _ _ _ _ E) as [Take|Take];clear E;rename Take into E.
- exists (n2w 4294967295);split;[eapply keep_first;[|exact E];reflexivity|reflexivity].
- destruct (normal_bind _ _ _ _ _ _ _ E) as (vs & pc & ls & rt & val & z & last & _ & L & Call & Body & ->).
assert (D:FLOOKUP guest_table (strlit "div64by32")=Some([(strlit "hi",One);(strlit "lo",One);(strlit "d",One)],(function_body guestFn_div64by32,Comb[One;One]))) by (vm_compute;reflexivity).
assert (P:pc=function_body guestFn_div64by32).
{ rewrite Code in L;exact (lookup_body _ _ _ _ _ _ _ _ D L). }
subst pc;destruct (division32_quotient _ _ _ Call) as (q & rem & -> & Bound).
exists q;split;[|exact Bound]. apply leave_word;[discriminate|].
eapply keep_first;[|exact Body];cbn [local_arg eval set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
Qed.
Example correction_coefficients : loop_prices statement_steps divmnu_correction=Some(4,33).
Proof. reflexivity. Qed.
Definition correction_price:=4+33*2^32.
Theorem estimated_correction_work {F} (s mid t:state 64 F) r k :
mapped s -> evaluate(quotient_estimate,s)=(None,mid) ->
let entry:=set_var aga (ValWord(n2w 1)) mid in
evaluate(divmnu_correction,entry)=(r,t) -> r<>Some TimeOut ->
source_work statement_steps divmnu_correction entry=Some k -> k<=correction_price.
Proof.
intros Map Setup entry Run NT Work.
destruct (estimate_width _ _ (proj1 Map) Setup) as (q & Q & Low).
assert (Slot:has_word entry qhat q) by
(unfold entry,qhat,aga,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Q).
pose proof (divmnu_correction_bound entry t r (mapped_preserved _ _ _ _ Setup Map) Run NT) as Ticks.
unfold again_rank in Ticks;rewrite (ordered_index_word _ _ _ _ Slot) in Ticks.
pose proof (reflected_loop_work _ _ _ _ entry k correction_coefficients Work) as Fine.
rewrite Run in Fine;cbn [snd] in Fine;unfold correction_price,small_quotient in *;destruct (bool_decide _) in Ticks;lia.
Qed.

Import Qbvc Qbph Qfz Qw3 Qtv QdD QcE.
Definition estimate_price:=normal_quote div_digit_seed quotient_estimate.
Example estimate_price_checked : estimate_price=Some 1150.
Proof. reflexivity. Qed.

Definition tail_price:=normal_quote_using (division_loop_extra 1) division_fine_seed correction_tail.
Definition corrected_region_price:=option_map (fun tail=>1+(1150+(2+(1+(correction_price+tail))))) tail_price.
Local Transparent function_body.
Lemma correction_tail_budget {F} n : tail_price=Some n -> @fine_budget F statement_steps correction_tail n.
Proof.
apply normal_quote_using_sound;[apply division_fine_seed_sound|].
unfold correction_tail,estimate_region;cbn [function_body guestFn_divmnu body estimate_site];cbn [loop_obligations];repeat split;division_obligations.
Qed.
Local Opaque tail_price estimate_region quotient_estimate correction_tail correction_price divmnu_correction.
Theorem corrected_region_sound {F} n : corrected_region_price=Some n -> @fine_budget F statement_steps estimate_region n.
Proof.
unfold corrected_region_price;destruct tail_price as [tail|] eqn:Cost;[|discriminate];intros [= <-] s r t k Map E NT W.
rewrite estimate_region_ast in E,W.
refine (seq_after_work s _ _ 1150 _ _ _ r t k E NT W).
- intros o u h;apply (normal_quote_sound _ div_digit_seed_sound quotient_estimate 1150 estimate_price_checked s o u h Map).
- intros mid Setup res last h Run Good Work;refine (fine_decl_at _ _ _ _ _ _ _ _ _ _ Run Good Work).
intros v [= <-] z o j;refine (seq_after_work (set_var aga (ValWord(n2w 1)) mid) divmnu_correction correction_tail correction_price tail _ _ o z j).
+ intros out fin price;apply (estimated_correction_work s mid fin out price Map Setup).
+ intros u Loop out fin price;apply (correction_tail_budget tail Cost u out fin price).
exact (mapped_preserved _ _ _ _ Loop (mapped_preserved _ _ _ _ Setup Map)).
Qed.
Example region_price_checked : corrected_region_price=Some 1752440687144141325498.
Proof. vm_compute;reflexivity. Qed.
End Qji.

Module Q5a.
Import Base.
Import words.
Import lemmas.
Import Qax0.
Open Scope N_scope.

Definition prefix_division a i q r :=
exists hi,q=hi*2^i /\ a/2^i=192*hi+r /\ r<192.
Definition next_remainder a j r := 2*r+(a/2^j mod 2).
Lemma prefix_halving a j :
a/2^j=2*(a/2^(N.succ j))+(a/2^j mod 2).
Proof.
rewrite N.pow_succ_r' by lia.
replace (2*2^j) with (2^j*2) by ring.
rewrite <-N.Div0.div_div by (try apply N.pow_nonzero;discriminate).
exact(N.div_mod (a/2^j) 2 ltac:(discriminate)).
Qed.

Lemma division_initial a : a<2^64 ->prefix_division a 64 0 0.
Proof. intro Fit;exists 0;rewrite N.div_small by exact Fit;repeat split;reflexivity. Qed.
Lemma division_bit a j q r : prefix_division a (N.succ j) q r ->
let v:=next_remainder a j r in
if v <? 192 then prefix_division a j q v
else prefix_division a j (N.lor q (2^j)) (v-192).
Proof.
intros (hi & -> & Prefix & Small) v.
pose proof(prefix_halving a j) as Split;rewrite Prefix in Split.
assert(Next:a/2^j=192*(2*hi)+v) by (unfold v,next_remainder;lia).
pose proof(N.mod_lt (a/2^j) 2 ltac:(discriminate)) as Bit.
rewrite N.pow_succ_r' by lia.
destruct(N.ltb_spec v 192) as [Low|High].
- exists(2*hi);repeat split;auto;ring.
- assert(Or:N.lor (hi*(2*2^j)) (2^j)=(2*hi+1)*2^j).
{ replace (hi*(2*2^j)) with ((2*hi)*2^j) by ring.
replace (2^j) with (1*2^j) at 2 by ring.
rewrite <-!N.shiftl_mul_pow2,<-N.shiftl_lor,N.shiftl_mul_pow2.
rewrite N.shiftl_mul_pow2.
change (N.lor (2*hi) 1*2^j=(2*hi+1)*2^j).
replace (2*hi) with (hi*2) by ring;change (N.lor (hi*2^1) 1*2^j=(hi*2+1)*2^j).
rewrite N.lor_comm,pack_lanes by reflexivity;change (2^1) with 2;ring. }
exists (2*hi+1);repeat split;try assumption;unfold v,next_remainder in *;lia.
Qed.
Lemma division_answer a q r:prefix_division a 0 q r ->q=a/192 /\r=a mod 192.
Proof.
intros (hi & Q & A & R);change(2^0) with 1 in *;rewrite N.mul_1_r in Q;rewrite N.div_1_r in A.
subst q;split;[eapply N.div_unique|eapply N.mod_unique];eauto.
Qed.
Lemma pairing_fee_fits_length a : a<=2^32 ->
45000+34000*(a/192)<dimword 64.
Proof. intro Len;pose proof(N.div_mod a 192 ltac:(discriminate));change(dimword 64) with 18446744073709551616;change(2^32) with 4294967296 in Len;lia. Qed.
End Q5a.

Module QbVv.
Import Base.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.


Import Ast.
Import Qji Q5a QT QU QsG QamF QbQ QN Qax0 Qvy.
Open Scope N_scope.

Definition read_dividend_bit:exp 64:=Op And [panLang.Shift ast.Lsr (local_arg "a") (local_arg "i");panLang.Const(n2w 1)].
Definition shift_remainder:exp 64:=Op Or [panLang.Shift ast.Lsl (local_arg "r") (panLang.Const(n2w 1));read_dividend_bit].
Definition reduce_remainder:prog 64:=If (Cmp NotLower (local_arg "r") (local_arg "b"))
(Seq (Assign Local(strlit "r")(Op Sub[local_arg "r";local_arg "b"])) (Assign Local(strlit "q") q_update)) panLang.Skip.
Definition division_step:=Seq (subtract_one(strlit "i"))
(Seq (Assign Local(strlit "r") shift_remainder) reduce_remainder).
Definition division_loop:=While(countdown_guard(strlit "i")) division_step.



Lemma read_bit {F} (s:state 64 F) a i :has_word s (strlit "a") a ->has_word s (strlit "i") i ->
w2n i<64 ->eval s read_dividend_bit=Some(ValWord(n2w(w2n a/2^w2n i mod 2))).
Proof.
intros A I Bits;cbn [read_dividend_bit eval local_arg extra.OPT_MMAP];rewrite A,I.
assert(Lt:(dimindex 64<=?w2n i)=false) by (apply N.leb_gt;exact Bits).
cbn [ValWord wordLang.word_sh];unfold wordLang.word_sh;rewrite Lt,Bool.andb_false_r.
change (Some(ValWord(word_and (word_lsr a (w2n i)) (n2w 1)))=Some(ValWord(n2w(w2n a/2^w2n i mod 2)))).
unfold word_and;rewrite w2n_lsr;change(w2n(n2w 1:word 64)) with (N.ones 1).
rewrite N.land_ones;reflexivity.
Qed.
Lemma shift_input {F} (s:state 64 F) a i r :has_word s (strlit "a") a ->has_word s (strlit "i") i ->
has_word s (strlit "r") r ->w2n i<64 ->w2n r<192 ->
eval s shift_remainder=Some(ValWord(n2w(next_remainder(w2n a)(w2n i)(w2n r)))).
Proof.
intros A I R Small Low;pose proof(read_bit _ _ _ A I Small) as Bit.
unfold shift_remainder;cbn [eval extra.OPT_MMAP local_arg];rewrite R,Bit.
set (b:=w2n a/2^w2n i mod 2).
change (Some(ValWord(word_or (word_lsl r 1) (word_or(n2w b)(n2w 0))))=
Some(ValWord(n2w (2*w2n r+b)))).
rewrite or_zero_64;replace r with (n2w(w2n r):word 64) at 1 by apply n2w_w2n.
rewrite word_lsl_n2w;change(dimindex 64-1<?1) with false;unfold word_or.
rewrite !w2n_n2w;assert(B:b<2) by (unfold b;apply N.mod_lt;discriminate).
rewrite !N.mod_small by (change(dimword 64) with 18446744073709551616;change(2^1) with 2;lia).
rewrite N.lor_comm,pack_lanes by exact B;change(2^1) with 2;replace (b+w2n r*2) with (2*w2n r+b) by ring;reflexivity.
Qed.

Lemma set_quotient_bit {F} (s:state 64 F) q i :
has_word s (strlit "q") q ->has_word s (strlit "i") i ->w2n i<64 ->
eval s q_update=Some(ValWord(n2w(N.lor(w2n q)(2^w2n i)))).
Proof.
intros Q I Bits;cbn [q_update eval Qvy.local_arg Qa1.local_arg extra.OPT_MMAP];rewrite Q,I.
assert(Lt:(dimindex 64<=?w2n i)=false) by (apply N.leb_gt;exact Bits).
cbn [ValWord wordLang.word_sh];unfold wordLang.word_sh;rewrite Lt,Bool.andb_false_r.
change (Some(ValWord(word_or q (word_or (word_lsl(n2w 1)(w2n i))(n2w 0))))=Some(ValWord(n2w(N.lor(w2n q)(2^w2n i))))).
rewrite or_zero_64,word_lsl_n2w;change(dimindex 64-1) with 63;destruct(N.ltb_spec 63 (w2n i));[lia|].
unfold word_or;rewrite w2n_n2w,N.mul_1_l,N.mod_small;[reflexivity|change(2^w2n i<2^64);apply N.pow_lt_mono_r;lia].
Qed.
End QbVv.

Module Qcuy.
Import Base.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.


Import Ast.
Import Qji Q5a QT QU QsG QamF QbQ QN Qax0 Qvy.
Open Scope N_scope.

Import QbVv QaZ QaB.
Local Opaque evaluate.
Definition division_state {F} (s:state 64 F) a (i:N):=exists iw q r,
has_word s (strlit "a") a /\has_word s (strlit "b") (n2w 192) /\
has_word s (strlit "i") iw /\has_word s (strlit "q") q /\has_word s (strlit "r") r /\
w2n iw=i /\ prefix_division (w2n a) i (w2n q) (w2n r).
Local Ltac slots:=unfold has_word in *;cbn [set_var set_locals locals] in *;repeat rewrite FLOOKUP_UPDATE;auto.
Lemma division_iteration {F} (s t:state 64 F) a j :
j<64 -> division_state s a (N.succ j) ->evaluate(division_step,s)=(None,t) ->division_state t a j.
Proof.
intros Bits (iw & q & r & A & B & I & Q & R & Index & Inv) Run.
destruct(seq_done _ _ _ _ Run) as (u & Dec & Tail).
destruct(assignment_state _ _ _ _ Dec) as (iv & V & ->).
cbn [eval extra.OPT_MMAP] in V;rewrite I in V;injection V as <-.
set (jw:=(iw-n2w 1)%w);set (u:=set_var(strlit "i")(ValWord jw)s) in *.
assert(J:w2n jw=j) by (unfold jw;rewrite word_sub_w2n;[change(w2n(n2w 1:word 64)) with 1;lia|apply WORD_LS;change(1<=w2n iw);lia]).
destruct(seq_done _ _ _ _ Tail) as (z & Shift & Branch).
destruct(assignment_state _ _ _ _ Shift) as (rv & V & ->).
assert(Low:w2n r<192) by (destruct Inv as (? & _ & _ & L);exact L).
change(eval u shift_remainder=Some rv) in V.
rewrite (shift_input u a jw r ltac:(unfold u;slots) ltac:(unfold u;slots) ltac:(unfold u;slots) ltac:(lia) Low),J in V.
injection V as <-;set (v:=next_remainder(w2n a) j (w2n r)) in *.
set (z:=set_var(strlit "r")(ValWord(n2w v))u) in *.
assert(Fit:v<dimword 64) by (unfold v,next_remainder;pose proof(N.mod_lt (w2n a/2^j) 2 ltac:(discriminate));change(dimword 64) with 18446744073709551616;lia).
assert(Zr:has_word z (strlit "r")(n2w v)) by (unfold z;slots).
assert(Zb:has_word z (strlit "b")(n2w 192)) by (unfold z,u;slots).
pose proof(division_bit _ _ _ _ Inv) as Step;cbv zeta in Step;fold v in Step.
change(evaluate(reduce_remainder,z)=(None,t)) in Branch.
rewrite evaluate_eqn in Branch;cbn [reduce_remainder evaluate_body eval Qvy.local_arg] in Branch;rewrite Zr,Zb in Branch.
cbn [ValWord word_cmp] in Branch.
rewrite word_lo_w2n in Branch;change(w2n(n2w 192:word 64)) with 192 in Branch.
rewrite w2n_n2w,N.mod_small in Branch by exact Fit.
destruct (v<?192) eqn:Less;try rewrite Less in Step.
- change(evaluate(panLang.Skip,z)=(None,t)) in Branch;rewrite evaluate_eqn in Branch;cbn [evaluate_body] in Branch;injection Branch as <-.
exists jw,q,(n2w v);repeat split;try (unfold z,u;slots);try exact J.
rewrite w2n_n2w,N.mod_small by exact Fit;exact Step.
- destruct(seq_done _ _ _ _ Branch) as (y & Sub & Write).
destruct(assignment_state _ _ _ _ Sub) as (rv & V & ->).
cbn [eval Qvy.local_arg extra.OPT_MMAP] in V;rewrite Zr,Zb in V;injection V as <-.
set (rw:=(n2w v-n2w 192)%w:word 64);set (y:=set_var(strlit "r")(ValWord rw)z) in *.
destruct(assignment_state _ _ _ _ Write) as (val & V & ->).
change(eval y q_update=Some val) in V.
rewrite(set_quotient_bit y q jw ltac:(unfold y,z,u;slots) ltac:(unfold y,z,u;slots) ltac:(lia)),J in V;injection V as <-.
exists jw,(n2w(N.lor(w2n q)(2^j))),rw;repeat split;try (unfold y,z,u;slots);try exact J.
assert(High:192<=v) by (apply N.ltb_ge;exact Less).
assert(Rw:w2n rw=v-192).
{ unfold rw;rewrite word_sub_w2n;[rewrite w2n_n2w,N.mod_small by exact Fit;reflexivity|apply WORD_LS;change(192<=w2n(n2w v:word 64));rewrite w2n_n2w,N.mod_small by exact Fit;exact High]. }
rewrite Rw,w2n_n2w,N.mod_small;[exact Step|].
change(N.lor(w2n q)(2^j)<2^64);apply or_fits;[lia|exact(w2n_lt q)|apply N.pow_lt_mono_r;lia].
Qed.
End Qcuy.

Module Q62.
Import Base.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.


Import Ast.
Import Qji Q5a QT QU QsG QamF QbQ QN Qax0 Qvy.
Open Scope N_scope.

Import QbVv QaZ QaB.
Import Qcuy Qgg QaU.
Local Opaque evaluate.
Lemma division_loop_exit {F} (s t:state 64 F) a i:
i<=64 ->division_state s a i ->evaluate(division_loop,s)=(None,t) ->division_state t a 0.
Proof.
revert s;induction i using (well_founded_induction N.lt_wf_0).
intros s Small Inv E.
destruct Inv as (iw & q & r & A & B & I & Q & R & Index & D).
rewrite evaluate_eqn in E;cbn [division_loop evaluate_body] in E;rewrite fix_clock_evaluate in E.
cbn [countdown_guard eval] in E;rewrite I in E;cbn [ValWord word_cmp] in E;rewrite word_lt_Zs in E.
assert(Signed:Zs iw=Z.of_N i).
{ unfold Zs;change(INT_MIN 64) with 9223372036854775808;rewrite Index;destruct(N.leb_spec 9223372036854775808 i);[lia|reflexivity]. }
rewrite Signed in E;change(Zs(n2w 0:word 64)) with 0%Z in E.
destruct(Z.ltb_spec 0 (Z.of_N i)) as [Pos|Zero].
- destruct(clock s=?0);[discriminate|].
destruct(evaluate(division_step,dec_clock s)) as [res u] eqn:Body.
destruct(assignment_outcomes division_step eq_refl _ _ _ Body) as [Ok|Bad];subst res;[|discriminate].
assert(Succ:i=N.succ(i-1)) by lia.
apply(H (i-1) ltac:(lia) u ltac:(lia));[|exact E].
apply(division_iteration (dec_clock s) u a (i-1) ltac:(lia));[|exact Body].
rewrite <-Succ;exists iw,q,r;repeat split;assumption.
- assert(Z:i=0) by lia;rewrite Z in D,Index;injection E as <-;exists iw,q,r;repeat split;assumption || reflexivity.
Qed.
Definition qr_result:=panLang.Return(panLang.RStruct[local_arg "q";local_arg "r"]):prog 64.
Definition initialize_division:=Dec (strlit "q") One (panLang.Const(n2w 0))
(Dec (strlit "r") One (panLang.Const(n2w 0)) (Dec (strlit "i") One (panLang.Const(n2w 64))
(Seq division_loop qr_result))).
Definition quotient_result (a:word 64):=panSem.RStruct[ValWord(n2w(w2n a/192):word 64);ValWord(n2w(w2n a mod 192):word 64)].
Local Ltac slots:=unfold has_word in *;cbn [set_var set_locals locals];repeat rewrite FLOOKUP_UPDATE;auto.
Lemma initialized_answer {F} (s t:state 64 F) a val:
has_word s (strlit "a") a ->has_word s (strlit "b")(n2w 192) ->
evaluate(initialize_division,s)=(Some(panSem.Return val),t) ->val=quotient_result a.
Proof.
intros A B E;destruct(returned_decl _ _ _ _ _ _ _ E) as (q0 & t1 & Init & B1 & _);injection Init as <-.
destruct(returned_decl _ _ _ _ _ _ _ B1) as (r0 & t2 & Init & B2 & _);injection Init as <-.
destruct(returned_decl _ _ _ _ _ _ _ B2) as (i0 & t3 & Init & B3 & _);injection Init as <-.
set (entry:=set_var(strlit "i")(ValWord(n2w 64))(set_var(strlit "r")(ValWord(n2w 0))(set_var(strlit "q")(ValWord(n2w 0))s))).
change(evaluate(Seq division_loop qr_result,entry)=(Some(panSem.Return val),t3)) in B3.
rewrite evaluate_eqn in B3;cbn [evaluate_body] in B3;rewrite fix_clock_evaluate in B3.
destruct(evaluate(division_loop,entry)) as [[res|] u] eqn:L.
{ injection B3 as -> ->;exfalso;exact(all_returns_sound (fun _=>false) (fun _=>False) ltac:(intros e X;discriminate X) division_loop eq_refl _ _ _ L). }
assert(Init:division_state entry a 64).
{ exists(n2w 64),(n2w 0),(n2w 0);repeat split;try (unfold entry;slots);apply division_initial;exact(w2n_lt a). }
destruct(division_loop_exit entry u a 64 ltac:(lia) Init L) as (iw & q & r & _ & _ & _ & Q & R & _ & D).
destruct(division_answer _ _ _ D) as (Qu & Re).
rewrite evaluate_eqn in B3;cbn [qr_result evaluate_body eval local_arg extra.OPT_MMAP] in B3;rewrite Q,R in B3.
cbn [option.OPTION_BIND option_map] in B3;destruct(_<=?_) in B3;[injection B3 as <- _|discriminate].
unfold quotient_result;rewrite <-Qu,<-Re,!n2w_w2n;reflexivity.
Qed.

Definition zero_divisor_guard:=match function_body guestFn_udivmod with Seq p _=>p|_=>panLang.Skip end.
Definition short_dividend_guard:=match function_body guestFn_udivmod with Seq _ (Seq p _)=>p|_=>panLang.Skip end.
Example division_shape:function_body guestFn_udivmod=Seq zero_divisor_guard (Seq short_dividend_guard initialize_division).
Proof. reflexivity. Qed.
Theorem guest_divide_192 {F} (s t:state 64 F) a val:
has_word s (strlit "a") a ->has_word s (strlit "b")(n2w 192) ->
evaluate(function_body guestFn_udivmod,s)=(Some(panSem.Return val),t) ->val=quotient_result a.
Proof.
intros A B E;rewrite division_shape,evaluate_eqn in E;cbn [evaluate_body] in E;rewrite fix_clock_evaluate in E.
assert(Guard:evaluate(zero_divisor_guard,s)=(None,s)).
{ rewrite evaluate_eqn;cbn [zero_divisor_guard function_body guestFn_udivmod body evaluate_body eval];rewrite B.
change(evaluate(panLang.Skip,s)=(None,s));rewrite evaluate_eqn;reflexivity. }
rewrite Guard in E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite fix_clock_evaluate in E.
assert(Cond:eval s (Cmp Lower (local_arg "a") (local_arg "b"))=
Some(ValWord(if w2n a<?192 then n2w 1 else n2w 0))).
{ cbn [local_arg eval];rewrite A,B;cbn [ValWord word_cmp];rewrite word_lo_w2n;reflexivity. }
rewrite (evaluate_eqn short_dividend_guard s) in E.
change short_dividend_guard with (If (Cmp Lower (local_arg "a")(local_arg "b"))
(panLang.Return(panLang.RStruct[panLang.Const(n2w 0);local_arg "a"])) panLang.Skip) in E.
cbn [evaluate_body] in E;rewrite Cond in E;destruct(N.ltb_spec (w2n a) 192) as [Small|Large].
- change(match evaluate(panLang.Return(panLang.RStruct[panLang.Const(n2w 0);local_arg "a"]),s) with
|(None,u)=>evaluate(initialize_division,u)|(Some _ as res,u)=>(res,u) end=(Some(panSem.Return val),t)) in E.
rewrite evaluate_eqn in E;cbn [evaluate_body eval local_arg extra.OPT_MMAP] in E;rewrite A in E.
cbn [option.OPTION_BIND option_map] in E;destruct(_<=?_) in E;[injection E as <- _|discriminate].
unfold quotient_result;rewrite N.div_small,N.mod_small by exact Small;rewrite n2w_w2n;reflexivity.
- change(match evaluate(panLang.Skip,s) with
|(None,u)=>evaluate(initialize_division,u)|(Some _ as res,u)=>(res,u) end=(Some(panSem.Return val),t)) in E.
rewrite (evaluate_eqn panLang.Skip s) in E;exact(initialized_answer s t a val A B E).
Qed.
End Q62.

Module QjY.
Import Base.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaL QJ QbmG QaLQ QbyK Qaj QN QU QQ QaDC.
Open Scope N_scope.

Import Q62 Q5a Qmj QU QT QQ QbO Qaa.
Import extra.
Definition pairing_div_args:list(exp 64):=[Var Local(strlit "n");panLang.Const(n2w 192)].
Example udivmod_declaration:FLOOKUP guest_table(strlit "udivmod")=
Some([(strlit "a",One);(strlit "b",One)],(function_body guestFn_udivmod,Comb[One;One])).
Proof. vm_compute;reflexivity. Qed.
Local Opaque guest_table evaluate.
Import Qag Qce.
Lemma division_preserves_frame {F} (s t:state 64 F) r:
code s=guest_table ->has_word s (strlit "b")(n2w 192) ->
evaluate(function_body guestFn_udivmod,s)=(r,t) ->memory_globals t=memory_globals s.
Proof.
intros C B E;rewrite division_shape,evaluate_eqn in E;cbn [evaluate_body] in E;rewrite fix_clock_evaluate in E.
assert(Guard:evaluate(zero_divisor_guard,s)=(None,s)).
{ rewrite evaluate_eqn;cbn [zero_divisor_guard function_body guestFn_udivmod body evaluate_body eval];rewrite B.
change(evaluate(panLang.Skip,s)=(None,s));rewrite evaluate_eqn;reflexivity. }
rewrite Guard in E;exact(read_only_sound no_reads no_reads_sound (Seq short_dividend_guard initialize_division) ltac:(reflexivity) s t r C E).
Qed.
Lemma pairing_division_effect {F} (s mid:state 64 F) n pc ls rt v:
code s=guest_table ->has_word s (strlit "n") n ->
entry_call s (strlit "udivmod") pairing_div_args pc ls rt ->
evaluate(pc,set_locals ls(dec_clock s))=(Some(panSem.Return v),mid) ->
v=quotient_result n /\memory_globals mid=memory_globals s.
Proof.
intros C N (vs & Args & Look & Clock) Run.
cbn [pairing_div_args extra.OPT_MMAP eval] in Args;rewrite N in Args;injection Args as <-.
unfold lookup_code in Look;rewrite C,udivmod_declaration in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate].
lazymatch type of Run with evaluate(_,?entry)=_=>split;[exact(guest_divide_192 entry mid n v eq_refl eq_refl Run)|exact(division_preserves_frame entry mid _ C eq_refl Run)] end.
Qed.




Definition msg_expr:=match pre_pair with Dec _ _ e _=>e|_=>panLang.Const(n2w 0) end.
Definition length_expr:=match pre_pair with Dec _ _ _ (Dec _ _ e _)=>e|_=>panLang.Const(n2w 0) end.
Definition tail_after_div:=Seq pair_meter (Seq length_guard bind_result).
Definition division_binding:=DecCall(strlit "qr")(Comb[One;One])(strlit "udivmod") pairing_div_args tail_after_div.
Example wrapper_reads:pre_pair=Dec(strlit "msg") One msg_expr (Dec(strlit "n") One length_expr division_binding).
Proof. reflexivity. Qed.
Definition pairing_input_length {F} (s:state 64 F) n:=exists msg,
eval s msg_expr=Some(ValWord msg) /\
eval (set_var(strlit "msg")(ValWord msg)s) length_expr=Some(ValWord n).

Lemma word_path_decl {F} mark target (u s:state 64 F) key sh e b w:
mark(Dec key sh e b)=false ->eval s e=Some(ValWord w) ->
caller_path mark target u (Dec key sh e b) s ->caller_path mark target u b (set_var key(ValWord w)s).
Proof. intros Off Val P;inversion P;subst;try congruence;match goal with H:eval s e=Some _ |- _=>rewrite Val in H;injection H as <- end;assumption. Qed.
Lemma path_binding_result {F} mark target (u s:state 64 F) key sh f args b:
mark(DecCall key sh f args b)=false ->caller_path mark target u (DecCall key sh f args b) s ->
exists pc ls rt v mid,entry_call s f args pc ls rt /\evaluate(pc,set_locals ls(dec_clock s))=(Some(panSem.Return v),mid) /\
caller_path mark target u b (set_var key v (set_locals(locals s)mid)).
Proof. intros Off P;inversion P;subst;try congruence;eauto 9. Qed.
Theorem wrapper_division_frame {F} (s caller:state 64 F) n:
code s=guest_table ->pairing_input_length s n ->
caller_path checker_binding bind_result caller pre_pair s ->
exists charge paid,memory_globals charge=memory_globals s /\code charge=guest_table /\
FLOOKUP(locals charge)(strlit "qr")=Some(quotient_result n) /\
reached pre_pair s pair_meter charge /\ evaluate(pair_meter,charge)=(None,paid) /\
evaluate(length_guard,paid)=(None,caller).
Proof.
intros C (msg & M & N) P;rewrite wrapper_reads in P.
pose proof(word_path_decl _ _ _ _ _ _ _ _ _ eq_refl M P) as PM.
pose proof(word_path_decl _ _ _ _ _ _ _ _ _ eq_refl N PM) as PN.
set (s1:=set_var(strlit "msg")(ValWord msg)s) in *.
set (s2:=set_var(strlit "n")(ValWord n)s1) in *.
destruct(path_binding_result checker_binding _ _ _ _ _ (strlit "udivmod") _ _ ltac:(vm_compute;reflexivity) PN)
as (pc & ls & rt & v & mid & Entry & Run & Rest).
destruct(pairing_division_effect s2 mid n pc ls rt v C eq_refl Entry Run) as (Val & Frame).
set (charge:=set_var(strlit "qr")v(set_locals(locals s2)mid)) in *.
destruct(follow_sequence _ _ _ _ _ _ eq_refl Rest) as (paid & Meter & PG).
destruct(follow_sequence _ _ _ _ _ _ eq_refl PG) as (here & Guard & PB).
pose proof(marked_state checker_binding bind_result _ _ ltac:(vm_compute;reflexivity) PB) as Eq;subst here.
exists charge,paid;split;[exact Frame|];split;[exact(eq_trans(evaluate_code_invariant _ _ _ _ Run) C)|].
split;[unfold charge;rewrite <-Val;reflexivity|].
split;[|auto].
rewrite wrapper_reads;eapply reached_child;[eapply reached_child;[eapply reached_child;[eapply reached_child;[apply reached_root|eapply dec_run;[exact M|reflexivity]]|eapply dec_run;[exact N|reflexivity]]|eapply continuation_run;[exact Entry|exact Run|rewrite Val;reflexivity|]]|apply seq_left_run].
destruct Entry as (vs & Args & Look & Clock);unfold lookup_code in Look;change(code s2) with (code s) in Look;rewrite C,udivmod_declaration in Look;destruct(_ && _)%bool in Look;[injection Look as _ _ <-;rewrite Val;reflexivity|discriminate].
Qed.




Definition regular_meter_balance {F} (s:state 64 F):=exists ev bal,
FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) /\
eval s (gas_load(strlit "ev")64)=Some(ValWord bal) /\w2n bal<=200000000.



Import Classical.
Import Qab.
Lemma balance_preserved {F} (s t:state 64 F):
memory_globals t=memory_globals s ->memaddrs t=memaddrs s ->
regular_meter_balance s ->regular_meter_balance t.
Proof.
intros Frame Domain (ev & bal & Ev & Read & Cap);unfold memory_globals in Frame;injection Frame as Mem Globals.
exists ev,bal;rewrite Globals;split;[exact Ev|split;[|exact Cap]].
unfold gas_load in Read|-*;cbn [eval] in Read|-*.
rewrite (gas_address_eval s _ _ _ Ev) in Read;rewrite (gas_address_eval t _ ev _ ltac:(rewrite Globals;exact Ev)).
cbn [ValWord mem_load mem_load_f is_wf_shape] in Read|-*;rewrite Domain,Mem;exact Read.
Qed.
Theorem entry_balance_debit {F} (s caller:state 64 F) n:
mapped s ->pairing_input_length s n ->w2n n<=2^32 ->regular_meter_balance s ->
caller_path checker_binding bind_result caller pre_pair s ->
exists charge paid,charge_inputs charge /\evaluate(pair_meter,charge)=(None,paid) /\
evaluate(length_guard,paid)=(None,caller).
Proof.
intros M Len Fit Balance Path.
destruct(wrapper_division_frame _ _ _ (proj1 M) Len Path) as (charge & paid & Frame & Code & QR & R & Fee & Guard).
pose proof(path_mapped _ _ _ _ M R) as MC.
destruct(balance_preserved s charge Frame (eq_trans(proj2 MC)(eq_sym(proj2 M))) Balance)
as (ev & bal & Ev & G & Cap).
exists charge,paid;split;[|auto].
exists ev,bal,(n2w(w2n n/192)),(n2w(w2n n mod 192));repeat split;try assumption.
unfold pair_fee;rewrite w2n_n2w,N.mod_small;[apply pairing_fee_fits_length;exact Fit|].
pose proof(N.div_mod (w2n n) 192 ltac:(discriminate));pose proof(w2n_lt n);lia.
Qed.
End QjY.

Module QciO.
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
Import QT QN QU Qk2 Qnj QQ QBN Qy9 QaZ Qa1 QmS Qmo Qgz.
Import asm.
Import panLang.
Open Scope N_scope.

Import QEA Qlj Qhv QtF QqU Qrv Qu3 QbW.

Import QvI QcE QrC QrV Qgw QaF QaN QdD.
Import QaU Qat Qfn Qaj QaC.
Import QaI Qa8.
Import Qdf Qau.
Local Opaque evaluate.
Import Qag Qlk QaGh QU2 Qdk.
Import QbhV Q1r.
Import QJV QLI Qtv.
Import QrC.
Import QgH Qg3 QaSk QhS QbO Qfz.

Import QaoV.
Fixpoint selected_leaf idx p (plan:pre_plan p):option(mlstring*N):=
match plan with
|Last _=>None
|Arm i name tail rest=>if word_cmp Equal idx i then Some(name,5)
else option_map (fun '(f,n)=>(f,6+n)) (selected_leaf idx tail rest)
end.





Import QOZ QId.







Fixpoint route_max leaf fallback p (plan:pre_plan p):option N:=match plan with
|Last q=>fallback q
|Arm i name tail rest=>prefix_grade 5 (both_cost N.max (leaf name) (prefix_grade 1 (route_max leaf fallback tail rest)))
end.
End QciO.

Module QaMn.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import QaN QgH QaF Qg3 QT QN QQ QcE Qq2.
Open Scope N_scope.

Import Qay Qfz QdD.
Import Q0o.
Import QJ.
Lemma entry_binding_work {F} key sh f args tail a b (s:state 64 F) :
mapped s ->
(forall body ls rt,entry_call s f args body ls rt ->work_at (set_locals ls (dec_clock s)) body a) ->
@fine_budget F statement_steps tail b ->
work_at s (DecCall key sh f args tail) (statement_steps (DecCall key sh f args tail)+(a+b)).
Proof.
intros M call cont r t k E good W.
rewrite source_work_unfold in W;cbn [work_layer] in W;unfold call_work in W.
rewrite evaluate_eqn in E;cbn [evaluate_body] in E.
destruct (OPT_MMAP _ _) as [vs|] eqn:Args;[|injection W as <-;lia].
destruct (lookup_code (code s) f vs) as [[body [ls ret]]|] eqn:Look;[|injection W as <-;lia].
destruct (clock s=?0) eqn:Clock;[injection W as <-;lia|].
assert(Entry:entry_call s f args body ls ret) by (exists vs;split;[exact Args|split;[exact Look|apply N.eqb_neq;exact Clock]]).
rewrite ?fix_clock_evaluate in E.
lazymatch type of W with context [evaluate (?callee_body,?entry)] =>
destruct (evaluate(callee_body,entry)) as [res u] eqn:R;
assert (ok:res<>Some TimeOut) by (intros ->;injection E as <- _;contradiction);
destruct (source_work_total statement_steps callee_body entry) as [j J];rewrite J in W;
pose proof(call body ls ret Entry) as paid;
pose proof (paid res u j R ok J) as body_bound;
pose proof (mapped_preserved _ _ _ _ R (M:mapped entry)) as mid end.
destruct res as [res|];[destruct res|];cbn beta iota in W;try solve [injection W as <-;lia].
destruct (andb _ _);[|injection W as <-;lia].
match type of W with context [source_work _ tail ?entry] =>
destruct (source_work_total statement_steps tail entry) as [z H];rewrite H in W;
destruct (evaluate(tail,entry)) as [o final] eqn:T;injection E as <- _;
pose proof (cont entry o final z mid T good H) end.
injection W as <-;lia.
Qed.

Import Qmj QaLQ QbyK QaLP Qbu QRZ QbVu QaFj QaDC QaL Qgw Qxh.
Definition payment_prefix:=before_mark checker_binding pre_pair.
Definition post_check:=match bind_result with DecCall _ _ _ _ q=>q|_=>Skip end.
Import QbmG.
Definition payment_prefix_cost:=2360.
Definition post_check_cost:=2590459777903.
Example prefix_price:normal_quote(normal_lookup scalar_table) payment_prefix=Some payment_prefix_cost.
Proof. vm_compute;reflexivity. Qed.
Example post_price:normal_quote(normal_lookup scalar_table) post_check=Some post_check_cost.
Proof. vm_compute;reflexivity. Qed.
Example checker_cut:normal_tail checker_binding (strlit "ev") pre_pair=Some bind_result.
Proof. reflexivity. Qed.
Definition wrapper_cost:=payment_prefix_cost + statement_steps bind_result + paid_check_cost + post_check_cost - 1.
Definition path_debits {F} (s:state 64 F):=forall caller,
caller_path checker_binding bind_result caller pre_pair s ->exists charge paid,
charge_inputs charge /\evaluate(pair_meter,charge)=(None,paid) /\evaluate(length_guard,paid)=(None,caller).







Import QIu Qa2A QPa Q1s QbaO QaoV.
Import Ast.








Local Opaque pre_body wrapper_cost modexp_table normal_lookup guest_table paid_dispatch_cost.






Import QbKZ QbO QaYD QU QbGc.



Import QjY.







Import Qc7 Qaq QhC QvM QY Qaj MessageFields.
Import Classical.
Definition frame_message_inputs {F} (s:state 64 F):= exists ev msg n gas,
FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) /\
memaddrs s (ev+n2w 112)%w /\gas_cell s ev 112=panSem.Word msg /\
memaddrs s (msg+n2w 96)%w /\gas_cell s msg 96=panSem.Word n /\
memaddrs s (ev+n2w 64)%w /\gas_cell s ev 64=panSem.Word gas /\w2n n<=2^32 /\w2n gas<=200000000.
Lemma frame_input_debit {F} (s:state 64 F):mapped s ->frame_message_inputs s ->path_debits s.
Proof.
intros M (ev & msg & n & gas & Ev & DM & Msg & DN & Len & DG & Gas & Fit & Cap) caller.
apply(entry_balance_debit s caller n M).
- exists msg;split;[exact(frame_slot_read _ _ _ _ Ev DM Msg)|].
set (st:=set_var(strlit "msg")(ValWord msg)s).
change(eval st (panLang.Load One (QU.increment(strlit "msg")(n2w 96)))=Some(ValWord n)).
cbn [eval];rewrite(increment_eval st (strlit "msg") msg (n2w 96) eq_refl).
cbn [ValWord mem_load mem_load_f is_wf_shape];destruct(classical_dec _);[change(Some(Val(memory s (msg+n2w 96)%w))=Some(ValWord n));unfold gas_cell in Len;rewrite Len;reflexivity|contradiction].
- exact Fit.
- exists ev,gas;split;[exact Ev|split;[exact(frame_slot_read _ _ _ _ Ev DG Gas)|exact Cap]].
Qed.



Import QciO.
End QaMn.

Module QaM9.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QN QT QU Qaj QY Qag QQ QaLQ QbmG Qau QaL Qmj Qdk QhS QaU QJ Qpx.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Lemma loaded_address {F} (s:state 64 F) e addr v:
eval s e=Some(ValWord addr) ->eval s (panLang.Load One e)=Some v ->memaddrs s addr.
Proof.
intros A V;cbn [eval] in V;rewrite A in V;cbn [ValWord mem_load mem_load_f is_wf_shape] in V.
destruct(classical_dec _) as [D|];[exact D|discriminate].
Qed.

Lemma paid_meter_address {F} (s t:state 64 F) ev q rem:
code s=guest_table ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->
FLOOKUP(locals s)(strlit "qr")=Some(panSem.RStruct[ValWord q;ValWord rem]) ->
evaluate(pair_meter,s)=(None,t) ->memaddrs s (ev+n2w 64)%w.
Proof.
intros C Ev QR Run;destruct(ordinary_call_exit (strlit "charge_gas") [pairing_charge_expr] s t None Run Logic.I) as (vs & p & ls & sh & ret & mid & Args & Look & Call & _).
change(match eval s pairing_charge_expr with Some v=>Some[v]|None=>None end=Some vs) in Args.
rewrite(pair_fee_eval s q rem QR) in Args;injection Args as <-.
rewrite C,literal_charge_lookup in Look;injection Look as <- <- <-.
destruct(returned_decl _ _ _ _ _ _ _ Call) as (v & u & Loaded & _).
lazymatch type of Loaded with eval ?entry _=Some _ => exact(loaded_address entry (gas_addr(strlit "ev")64) _ v (gas_address_eval entry _ ev 64 Ev) Loaded) end.
Qed.

Import QaMn QjY Qc7 Qab.
Lemma decl_path_load {F} mark target (s caller:state 64 F) k sh e p:
mark(Dec k sh e p)=false -> caller_path mark target caller (Dec k sh e p) s ->
exists v,eval s e=Some v.
Proof. intros B P;inversion P;subst;try congruence;eauto. Qed.

Definition frame_values {F} (s:state 64 F):=exists ev msg n gas,
FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) /\gas_cell s ev 112=panSem.Word msg /\
gas_cell s msg 96=panSem.Word n /\gas_cell s ev 64=panSem.Word gas /\w2n n<=2^32 /\w2n gas<=200000000.

Theorem path_funds_wrapper {F} (s:state 64 F):mapped s ->frame_values s ->path_debits s.
Proof.
intros Map (ev & msg & n & gas & Ev & Msg & Len & Gas & Fit & Cap) caller Path.
pose proof Path as P;rewrite wrapper_reads in P.
destruct(decl_path_load _ _ _ _ _ _ _ _ eq_refl P) as (v & Read).
assert(DM:memaddrs s (ev+n2w 112)%w) by exact(loaded_address s (gas_addr(strlit "ev")112) _ v (gas_address_eval s _ ev _ Ev) Read).
pose proof(frame_slot_read s ev 112 msg Ev DM Msg) as M.
pose proof(word_path_decl _ _ _ _ _ _ _ _ _ eq_refl M P) as NPath.
destruct(decl_path_load _ _ _ _ _ _ _ _ eq_refl NPath) as (v' & ReadN).
set(st:=set_var(strlit "msg")(ValWord msg)s).
assert(DN:memaddrs s (msg+n2w 96)%w) by exact(loaded_address st (QU.increment(strlit "msg")(n2w 96)) _ v' (increment_eval st (strlit "msg") msg (n2w 96) eq_refl) ReadN).
assert(L:pairing_input_length s n).
{ exists msg;split;[exact M|];change(eval st (panLang.Load One(QU.increment(strlit "msg")(n2w 96)))=Some(ValWord n)).
cbn [eval];rewrite(increment_eval st (strlit "msg") msg (n2w 96) eq_refl).
cbn [ValWord mem_load mem_load_f is_wf_shape];destruct(classical_dec _);[change(Some(Val(memory s (msg+n2w 96)%w))=Some(ValWord n));unfold gas_cell in Len;rewrite Len;reflexivity|contradiction]. }
destruct(wrapper_division_frame _ _ _ (proj1 Map) L Path) as (charge & paid & Frame & C & QR & R & Fee & Guard).
unfold memory_globals in Frame;injection Frame as Mem Gl.
assert(EvC:FLOOKUP(globals charge)(strlit "ev")=Some(ValWord ev)) by (rewrite Gl;exact Ev).
pose proof(paid_meter_address charge paid ev _ _ C EvC QR Fee) as DG.
assert(MapC:=path_mapped _ _ _ _ Map R).
refine(frame_input_debit s Map _ caller Path);exists ev,msg,n,gas;repeat first [assumption|split].
rewrite(proj2 Map),<-(proj2 MapC);exact DG.
Qed.
End QaM9.

Module Ql1.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QU.
Open Scope N_scope.
Import QpT.
Import QaM.
Import QbR.
Import asm.
Import QlD Ql5 Qc2.
Import QDV QcC.
Import QDO QG.
Import QtL Qfn QY QaM9.


Lemma loaded_value_address {F} (s:state 64 F) e w:eval s(panLang.Load One e)=Some(ValWord w) ->
exists addr,eval s e=Some(ValWord addr) /\memaddrs s addr /\memory s addr=panSem.Word w.
Proof.
intro E;pose proof E as V;cbn [eval] in V;destruct(eval s e) as [[[addr]| |]|] eqn:A;try discriminate V.
exists addr;split;[reflexivity|split;[exact(loaded_address s e addr _ A E)|exact(read_cell_word s e addr w A E)]].
Qed.






Lemma release_lookup a:FLOOKUP guest_table(restore_name a)=Some([(strlit "m",One)],
(match a with ScratchMark=>function_body guestFn_scratch_release|FrameMark=>function_body guestFn_frame_mem_release end,One)).
Proof. destruct a;vm_compute;reflexivity. Qed.
Local Opaque guest_table evaluate.
End Ql1.

Module QrP.
Import Base Classical.
Import panLang.
Import panSem panProps.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import QbP QpE QaN QaF QU QN.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Definition release_stmt key:prog 64:=Seq(Assign Global key(Var Local(strlit "m")))(panLang.Return(Const(n2w 0))).
Definition release_call f (x:exp 64):=Call(Some(None,None))f[x].
Lemma release_body_effect {F} key (s t:state 64 F) mark value:
has_word s(strlit "m")mark ->evaluate(release_stmt key,s)=(Some(panSem.Return value),t) ->
globals t=globals s |+ (key,ValWord mark) /\ memory t=memory s.
Proof.
intros arg E;unfold release_stmt in E;rewrite (evaluate_eqn (Seq _ _)) in E;cbn [evaluate_body] in E;rewrite fix_clock_evaluate in E.
rewrite (evaluate_eqn (Assign _ _ _)) in E;cbn [evaluate_body eval] in E;rewrite arg in E.
destruct (is_valid_value _ _ _ _);[|discriminate E].
rewrite evaluate_eqn in E;cbn [evaluate_body eval] in E;destruct (_<=?_) in E;[injection E as _ <-;split;reflexivity|discriminate E].
Qed.
Theorem release_call_effect {F} f key x (s t:state 64 F):
FLOOKUP guest_table f=Some([(strlit "m",One)],(release_stmt key,One)) ->code s=guest_table ->
evaluate(release_call f x,s)=(None,t) ->
exists mark,eval s x=Some(ValWord mark) /\globals t=globals s |+ (key,ValWord mark) /\ memory t=memory s /\locals t=locals s.
Proof.
intros Decl C E;destruct(source_work_total statement_steps (release_call f x) s) as [j J].
destruct(discard_returned_grade _ _ _ _ _ E J) as (vs & b & ls & sh & rv & z & n & Args & L & Body & _ & -> & _).
rewrite C in L;destruct(unary_entry_value _ _ _ _ _ _ _ _ Decl L) as (m & -> & Arg & ->).
cbn [extra.OPT_MMAP] in Args;destruct(eval s x) as [v|] eqn:V;[injection Args as ->|discriminate Args].
destruct(release_body_effect _ (set_locals ls(dec_clock s)) z m rv Arg Body) as [G M];exists m;repeat split;auto.
Qed.
Definition release_entry f key:=FLOOKUP guest_table f=Some([(strlit "m",One)],(release_stmt key,One)).
Example scratch_release_decl:release_entry(strlit "scratch_release")(strlit "scratch_ptr").
Proof. vm_compute;reflexivity. Qed.
Example frame_release_decl:release_entry(strlit "frame_mem_release")(strlit "frame_mem_ptr").
Proof. vm_compute;reflexivity. Qed.
End QrP.

Module QET.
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
Import QT QN QU QaU Qaj Qat QgV Qau Qbp Qdf Qdk QhS Qcu QY QbO.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qoe.
Import QlI QaM Qc6.
Import QkE QaI QaC QhC QoY Qfn Qh0 Qaq Qa8.
Import QvM Qe5 Qxv.
Import MessageFields QgW QZ QaB.
Import alignment.
Import QGt Qi9.
Import QzT QqQ.
Import QQ.
Import Qay Qae.
Import Parameters.
Import Qc2.
Import QnW Qio QPG.

Import QrP.
Inductive mark_source:=local_mark (key:mlstring)|record_mark (key:mlstring)(offset:N).
Definition mark_arg a:exp 64:=match a with local_mark k=>Var Local k |record_mark k off=>panLang.Load One(increment k(n2w off)) end.
Definition saved_mark {F} (s:state 64 F) a (w:word 64):=match a with
|local_mark k=>has_word s k w
|record_mark k off=>exists base,has_word s k base /\memory s(base+n2w off)%w=panSem.Word w end.
End QET.

Module QjM.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QU.
Open Scope N_scope.
Import QpT.
Import QaM.
Import QbR.
Import asm.
Import QlD Ql5 Qc2.
Import QDV QcC.
Import QDO QG.
Import Ql1 QrP QET.
Inductive release_pair:=system_pair|transaction_pair|continuation_pair|child_pair.
Definition scratch_operand pair:=match pair with
|system_pair=>Var Local(strlit "system_mark")|transaction_pair=>Var Local(strlit "tx_frame_mark")
|continuation_pair=>Var Local(strlit "child_mark")
|child_pair=>panLang.Load One(Op Add[Var Local(strlit "child");panLang.Const(n2w 208)]) end:exp 64.
Definition frame_operand pair:=match pair with
|system_pair|transaction_pair=>panLang.Load One(Op Add[Var Local(strlit "out");panLang.Const(n2w 88)])
|continuation_pair=>Var Local(strlit "child_mem_mark")
|child_pair=>panLang.Load One(Op Add[Var Local(strlit "child");panLang.Const(n2w 224)]) end:exp 64.
Definition operand_eq (x y:exp 64):=match x,y with
|Var Local a,Var Local b=>bool_decide(a=b)
|panLang.Load One(Op Add[Var Local a;panLang.Const i]),panLang.Load One(Op Add[Var Local b;panLang.Const j])=>bool_decide(a=b) &&bool_decide(i=j)
|_,_=>false end.
Lemma operand_identical x y:operand_eq x y=true ->x=y.
Proof.
unfold operand_eq;repeat match goal with |- context[match ?z with _=>_ end]=>destruct z;try discriminate end;
intros Q;first[apply bool_decide_spec in Q;congruence|apply andb_true_iff in Q as [A B];apply bool_decide_spec in A,B;congruence].
Qed.
Definition release_pairs:=[system_pair;transaction_pair;continuation_pair;child_pair].
Definition preceding_pair (p:prog 64):=match p with
|panLang.Call(Some(None,None)) f [x]=>if bool_decide(f=strlit "scratch_release") then
List.find(fun pair=>operand_eq x(scratch_operand pair))release_pairs else None|_=>None end.
Lemma preceding_checked p pair:preceding_pair p=Some pair ->p=release_call(strlit "scratch_release")(scratch_operand pair).
Proof.
destruct p;cbn [preceding_pair];try discriminate;destruct o as [[dst handler]|];try discriminate;destruct dst,handler;try discriminate.
destruct l as [|e [|more tail]];try discriminate;destruct(bool_decide(m=strlit "scratch_release")) eqn:F;[|discriminate];apply bool_decide_spec in F;subst m.
intro Found;apply List.find_some in Found as [_ Same];apply operand_identical in Same;subst;reflexivity.
Qed.
Definition legal_pair_call prior f (args:list(exp 64)):=if bool_decide(f=strlit "frame_mem_release") then
match prior,args with Some pairing,[x]=>operand_eq x(frame_operand pairing)|_,_=>false end else true.
Fixpoint check_release_pair prior (p:prog 64):bool:=match p with
|Seq a b=>check_release_pair prior a && check_release_pair(preceding_pair a)b
|While _ b|Dec _ _ _ b=>check_release_pair None b
|If _ l r=>check_release_pair None l &&check_release_pair None r
|DecCall _ _ f _ b=>negb(bool_decide(f=strlit "frame_mem_release")) &&check_release_pair None b
|panLang.Call(Some(_,Some(_,(_,h)))) f args=>legal_pair_call prior f args && check_release_pair None h
|panLang.Call _ f args=>legal_pair_call prior f args
|_=>true end.
End QjM.

Module QcLJ.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QU.
Open Scope N_scope.
Import QpT.
Import QaM.
Import QbR.
Import asm.
Import Ql5 Qc2.
Import QDV QcC.
Import QDO QG.
Import Ql1 QrP QET.
Import QjM Qan QlD.
Local Opaque guestAst.


Local Opaque guest_table evaluate.
Section Pairs.
Context {F:Type} (start:state 64 F).
Let root:=QG.entry_call.






End Pairs.
End QcLJ.
