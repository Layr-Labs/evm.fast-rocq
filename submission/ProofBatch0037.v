From Candidate Require Import ProofBatch0000 ProofBatch0004 ProofBatch0005 ProofBatch0011 ProofBatch0016 ProofBatch0014 ProofBatch0012 ProofBatch0008 ProofBatch0007 ProofBatch0003 ProofBatch0023 ProofBatch0009 ProofBatch0010 ProofBatch0025 ProofBatch0036 ProofBatch0001 ProofBatch0006 ProofBatch0015 ProofBatch0018 ProofBatch0024 ProofBatch0022 ProofBatch0019 ProofBatch0027 ProofBatch0026 ProofBatch0020 ProofBatch0013 ProofBatch0030 ProofBatch0028 ProofBatch0034 ProofBatch0033.
From Galette Require Base Classical.
From Galette.HOL.src.n_bit Require words alignment byte.
From Galette.HOL.src.string Require string.
From Galette.HOL.src.finite_maps Require finite_map alist.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.cakeml.pancake Require panLang.
From Galette.cakeml.pancake.semantics Require panSem panProps.
From InitE.Guest Require Ast.
From Galette.HOL.src.list.src.list Require extra.
From Galette.HOL.src.n_bit.words Require lemmas.
From Galette.cakeml.compiler.encoders.asm Require asm.
From Galette.cakeml.semantics Require ast.
From InitE.InitE Require SourceSemantics Parameters.
From Stdlib Require Logic.Classical_Pred_Type.
From Galette.cakeml.compiler.backend.proofs Require stack_removeProof.
From Galette.cakeml.pancake.proofs Require pan_globalsProof.
From Galette.cakeml.semantics.ffi Require ffi.
From Galette.cakeml.compiler.backend Require wordLang.

Module QbJT.
Import Base.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QaB QbQ Qawd QxS QawC QaxM QawD QawE.
Open Scope N_scope.
Import Ast.
Import QW0 QJ Qau1 Qaya QaGJ QgF QyE.
Import QaLP QayC QcG QaO QaF QQ.
Import QaL QaB QaQB.
Import extra.
Import QaQC QaM Qhh QOy.
Import QaB1 QaQA Qau1 QayC Qaya QaA2 Q46 Qapk Qiv QaAD.
Import Qaw2 Qgt Qcc Qgu QaCC QaCD Qe5 QaC8 QgS Qaep Qa6 QaC9.
Import lemmas.
Import Qbbw Qbc3.
Import QaXw.
Import alignment.
Import QcJQ QbFj QblE.
Lemma full_clearing_preserves_lead {F} (s t:state 64 F) n:
full_before_lead s n ->
(forall a b qb,has_word s (strlit "r0") a ->has_word s (strlit "r1") b ->has_word s (strlit "q") qb ->
aligned 3 qb /\w2n qb+416<=dimword 64 /\w2n b+416<dimword 64 /\separated_ranges qb a /\separated_ranges qb b) ->
evaluate(clear_quotient,s)=(None,t) ->full_before_lead t n.
Proof.
intros (a & b & qb & x & y & tmp & lead & v & M & A & B & Q & D1 & D0 & Degree & N & Pos & Slot & Acc & AB & QA & QB & X & Y & Tmp & Tr & Ar & Sep) Layout E.
destruct(Layout a b qb A B Q) as (Align & Room & Br & Sa & Sb).
destruct(quotient_clear_cells _ _ qb (proj1 M) Q Align Room E) as (Loc & Cells).
pose proof(Cells a Ar Sa) as Ca;pose proof(Cells b Br Sb) as Cb.
exists a,b,qb,x,y,tmp,lead,v;split;[exact(mapped_preserved _ _ _ _ E M)|].
unfold has_word in *;rewrite Loc.
repeat first [assumption|exact(degree_stable s t a 13 v ltac:(lia) Ca Degree)|exact(slot_cells_transfer s t b n lead (fun k K=>Cb n k N K) Slot)|
solve[unfold accessible_coefficients;rewrite(proj1(evaluate_invariants _ _ _ _ E));exact Acc]|split].
Qed.
Lemma full_clear_and_bind {F} (s u:state 64 F) n:full_before_lead s n ->
(forall a b qb,has_word s (strlit "r0") a ->has_word s (strlit "r1") b ->has_word s (strlit "q") qb ->
aligned 3 qb /\w2n qb+416<=dimword 64 /\w2n b+416<dimword 64 /\separated_ranges qb a /\separated_ranges qb b) ->
caller_path reduction_site_mark reduce_then_rotate u clearing_lead s ->full_rotation_inputs u n.
Proof.
intros Data Layout Path;unfold clearing_lead in Path;inversion Path;subst.
eapply full_inverse_bind;[eapply full_clearing_preserves_lead;[exact Data|exact Layout|eassumption]|eassumption].
Qed.
Definition full_pass_arrays {F} (s:state 64 F):=exists a b qb x y tmp,
has_word s (strlit "r0") a /\has_word s (strlit "r1") b /\has_word s (strlit "q") qb /\
has_word s (strlit "s0") x /\has_word s (strlit "s1") y /\has_word s (strlit "tmp") tmp /\
accessible_coefficients s a /\accessible_coefficients s b /\
aligned 3 qb /\w2n qb+416<=dimword 64 /\w2n a+416<dimword 64 /\w2n b+416<dimword 64 /\
w2n tmp+416<dimword 64 /\separated_ranges qb a /\separated_ranges qb b /\separated_ranges a b /\separated_ranges tmp a.
Local Opaque euclid_pass reduce_then_rotate clearing_lead dividend_scan guest_table evaluate.
Theorem full_pass_rotation {F} (s u:state 64 F):
mapped s ->full_pass_arrays s ->caller_path reduction_site_mark reduce_then_rotate u euclid_pass s ->
exists n,full_rotation_inputs u n.
Proof.
intros M (a & b & qb & x & y & tmp & A & B & Q & X & Y & T & Aa & Ab & Align & Rq & Ar & Br & Tr & Qa & Qb & Apart & Sep) Path.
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
exists n;eapply full_clear_and_bind;[| |exact Rest].
- destruct(arbitrary_slot s b n) as (lead & Slot).
assert(Pos:0<lead) by (destruct(N.eq_dec lead 0);[exfalso;exact(NZ (proj2(numbered_slot_empty _ _ _ _ Slot) e))|lia]).
assert(Cells:forall base,same_coefficients s st base) by (intros base j k J K;unfold coefficient_cell;rewrite Data;reflexivity).
exists a,b,qb,x,y,tmp,lead,v;split;[exact Map|split;[exact Ast|split;[exact Bst|split;[exact Qst|]]]].
split;[unfold has_word;rewrite Loc,FLOOKUP_UPDATE;exact Have1|split;[rewrite Loc,FLOOKUP_UPDATE;reflexivity|]].
split;[exact(degree_stable s1 st a 13 v ltac:(lia) (fun j k J K=>ltac:(unfold coefficient_cell;rewrite Mem;reflexivity)) Degree)|].
assert(Access:accessible_coefficients st a) by (unfold accessible_coefficients;rewrite Dom,Dom1;exact Aa).
repeat first [assumption|exact(slot_memory s st b n lead Data Slot)|
solve[apply array_disjoint_ranges;unfold separated_ranges in *;lia]|solve[unfold has_word;rewrite Keys by discriminate;assumption]|split].
- intros a' b' qb' A' B' Q';unfold has_word in Ast,Bst,Qst,A',B',Q';rewrite Ast in A';rewrite Bst in B';rewrite Qst in Q';injection A' as <-;injection B' as <-;injection Q' as <-;auto.
Qed.
End QbJT.

Module QcJR.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Qapk QaEU QU Q6J.
Open Scope N_scope.
Local Opaque evaluate.

Import QaKo QaI6 QaHc QaFq QaHb QayR Qaep Qan0 Qe5 Qatn.
Import QaI7 QN QT QgS Q3b Qaxn.
Import SourceSemantics.
Local Opaque guest_table.
Import Ast.
Import Qe5 QaCB QaBy QaI5 QaEV QatH.
Import QaQy Qaep.
Import QaQz QaPE QaFp Qiv.
Import QaRs QaSu QaFo.
Import QaTw Qlc QaOH.
Import Qda QaUe QhH QaFr QUW.
Import Qa0 QaUf QxS Qgt Qag QaB QaRt Qgu Qcc.
Import Qa6 Qb7p QaCC QaCD QaAD Q9p QaC9.
Import QaA2 Qboj QblH QbiW.
Import Qcs2 QayB.
Import Logic.Classical_Pred_Type.
Import Qbur.
Theorem zero_submul_memory_return {F} (s t:state 64 F) dst src shift n ret :
division_args s dst src shift 0 -> has_word s (strlit "db") (n2w n) -> shift+n<13 ->
(forall i,i<=n ->exists a b,slot_number s src i a /\ slot_number s dst (shift+i) b) ->
evaluate(function_body guestFn_fq_poly_submul,s)=(Some(panSem.Return ret),t) -> memory t=memory s.
Proof.
intros Args Db Cap Slots Run.
set(P:=fun (_:N) (u:state 64 F)=>division_args u dst src shift 0 /\ memory u=memory s).
assert(Start:P 0 (set_var (strlit "i") (ValWord(n2w 0)) s)).
{ split;[|reflexivity];destruct Args as (C & A & B & Sh & v & V & Val).
unfold division_args,local_number,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;repeat split;auto;exists v;auto. }
assert(Step:forall i (u v:state 64 F),i<=n -> has_word u (strlit "i") (n2w i) -> P i u ->
evaluate(snd submul_loop,dec_clock u)=(None,v) -> P (i+1) v).
{ intros i u v Active I [Ar Mem] Body;split;[exact(submul_step_args _ _ _ _ _ _ Ar Body)|].
destruct(Slots i Active) as (a & b & Src & Dst).
transitivity(memory u);[|exact Mem].
exact(zero_submul_memory_step (dec_clock u) v dst src shift i a b Ar I
(slot_memory s (dec_clock u) src i a Mem Src) (slot_memory s (dec_clock u) dst (shift+i) b Mem Dst) ltac:(lia) Body). }
destruct (submul_routine_fold n P s t ret ltac:(lia) Db Start Step Run) as (last & [_ Preserved] & End).
exact(eq_trans End Preserved).
Qed.
End QcJR.

Module Qc7G.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Qapk QaEU QU Q6J.
Open Scope N_scope.
Local Opaque evaluate.

Import QaKo QaI6 QaHc QaFq QaHb QayR Qaep Qan0 Qe5 Qatn.
Import QaI7 QN QT QgS Q3b Qaxn.
Import SourceSemantics.
Local Opaque guest_table.
Import Ast.
Import Qe5 QaCB QaBy QaI5 QaEV QatH.
Import QaQy Qaep.
Import QaQz QaPE QaFp Qiv.
Import QaRs QaSu QaFo.
Import QaTw Qlc QaOH.
Import Qda QaUe QhH QaFr QUW.
Import Qa0 QaUf QxS Qgt Qag QaB QaRt Qgu Qcc.
Import QaCC Q46 QaC8.
Import QaCD Qa6 Qd0.
Import QaT Q9p QaM Qcs QfG.
Import QaC9 QZ.
Import Qzk QaAD Qa3Q Qbbt QaOG QaRr QaYN Qa3P.
Import byte alignment.
Import QaA2 QawC.
Import QaxM.

Import Qawd Qau.
Import QawD QaI.
Import QbBk Qbur QblH Qboj QbiW QayB.
Import QbFi.
Import QbJS QawE.
Import QaQA QbUf.
Import QbUg.
Import Qcg5 Qau1 QbJD QcG QaF QaO Qf4 QQ.
Import QbFj QcJR.
Lemma zero_division_tail {F} (s t:state 64 F) dst src d n:
code s=guest_table ->has_word s (strlit "r0") dst ->has_word s (strlit "r1") src ->
has_word s (strlit "d0") (n2w d) ->has_word s (strlit "d1") (n2w n) ->n<=d<13 ->
local_number s (strlit "cf") 0 -> accessible_coefficients s dst ->
~empty_slot s dst d -> zero_suffix s dst (d+1) ->evaluate(division_tail,s)=(None,t) ->
memory t=memory s /\locals t=locals s.
Proof.
intros C D S D0 D1 Bounds Q Access NZ High End.
destruct(seq_done _ _ _ _ End) as (u & Sub & Deg).
destruct(submul_call_entry s u dst src d n 0 C D S D0 D1 (proj1 Bounds) Q Sub) as (ent & fin & ret & Args & Db & Me & R & Mu & Loc).
assert(P:memory fin=memory ent).
{ apply(zero_submul_memory_return ent fin dst src (d-n) n ret Args Db ltac:(lia));[|exact R].
intros j J;destruct(arbitrary_slot ent src j) as [a A];destruct(arbitrary_slot ent dst (d-n+j)) as [b B];exists a,b;auto. }
assert(M:memory u=memory s) by (rewrite Mu,P,Me;reflexivity).
assert(Au:accessible_coefficients u dst).
{ destruct(evaluate_invariants _ _ _ _ Sub) as [Dom _];unfold accessible_coefficients in *;rewrite Dom;exact Access. }
assert(Du:has_word u (strlit "r0") dst) by(unfold has_word;rewrite Loc;exact D).
destruct(assigned_degree u t _ dst (eq_trans(evaluate_code_invariant _ _ _ _ Sub) C) Du Au Deg) as (v & Slots & Mt & Know).
rewrite Loc in Slots;split;[exact(eq_trans Mt M)|].
destruct(arbitrary_slot s dst d) as [x X];assert(Xu:slot_number u dst d x) by(apply(slot_memory s);assumption).
assert(HighU:zero_suffix u dst (d+1)) by(unfold zero_suffix,coefficient_cell in *;rewrite M;exact High).
destruct(scan_full_leading u t dst d v x (proj2 Bounds) Xu HighU Know Mt) as [[Z _]|[_ ->]].
- exfalso;apply NZ;exact(proj2(numbered_slot_empty s dst d x X) Z).
- rewrite Slots;apply fmap_eq_flookup;intros key;rewrite FLOOKUP_UPDATE;destruct(decide _) as [Same|Diff];[subst key;symmetry;exact D0|reflexivity].
Qed.
End Qc7G.

Module QcJS.
Import Base Classical.
Import string.
Import finite_map.
Import words.
Import mlstring.
Import panLang.
Import panSem panProps.
Import QN Qag Qcc.
Open Scope N_scope.
Import Qac.
Definition ambient {F} (s:state 64 F):=(globals s,ffi s,top_addr s).
Definition ambient_preserved {F} (p:prog 64):=forall(s t:state 64 F) r,code s=guest_table ->
evaluate(p,s)=(r,t) ->ambient t=ambient s.
Definition ambient_call {F} f:=forall (vs:list(v 64)) pc ls sh,lookup_code guest_table f vs=Some(pc,(ls,sh)) ->@ambient_preserved F pc.
Definition ambient_env {F} allow:=forall f,allow f=true ->@ambient_call F f.
Definition ambient_atom(p:prog 64):=match p with
|Skip|Assign Local _ _|Store _ _|Store32 _ _|StoreByte _ _|panLang.Break|panLang.Continue|panLang.Return _|Raise _ _=>true|_=>false end.
Local Opaque evaluate guest_table.
Lemma atomic_ambient {F} p:ambient_atom p=true ->@ambient_preserved F p.
Proof.
destruct p;intro H;cbn [ambient_atom] in H;try discriminate H;
try match type of H with (match ?k with Local=>_ | Global=>_ end)=_=>destruct k;try discriminate H end;
intros s t r C E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E;
repeat first [solve[injection E as <- <-;reflexivity]|match type of E with context[match ?x with _=>_ end]=>destruct x end].
Qed.
Fixpoint ambient_check (allow:mlstring->bool) (p:prog 64) :=
match p with
| panLang.Primitive _ _ _=>true
| panLang.Call (Some(None,None)) f _|panLang.Call None f _|panLang.Call (Some(Some(Local,_),None)) f _=>allow f
| Seq p q | If _ p q=>ambient_check allow p && ambient_check allow q
| Dec _ _ _ p|While _ p=>ambient_check allow p
| DecCall _ _ f _ p=>allow f && ambient_check allow p
| _=>ambient_atom p end.
Lemma ambient_check_sound {F} allow (env:@ambient_env F allow) p :
ambient_check allow p=true -> @ambient_preserved F p.
Proof.
induction p;try solve [apply atomic_ambient].
all:cbn [ambient_check];intros A st t r C E.
- rewrite evaluate_eqn in E;cbn [evaluate_body] in E;destruct (eval st e);[destruct (bool_decide _)|];try solve [injection E as <- <-;reflexivity].
destruct (evaluate(p,_)) as [o u] eqn:B;injection E as <- <-;exact (IHp A (set_locals _ st) _ _ C B).
- rewrite evaluate_eqn in E;cbn [evaluate_body] in E;destruct (extra.OPT_MMAP _ _);[destruct (pan_primop _ _);[destruct (is_valid_value _ _ _ _)|]|];injection E as <- <-;reflexivity.
- apply Bool.andb_true_iff in A as [P Q];rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite fix_clock_evaluate in E.
destruct (evaluate(p1,st)) as [o u] eqn:B;pose proof (IHp1 P _ _ _ C B) as D;destruct o;[injection E as <- <-;exact D|].
rewrite (IHp2 Q _ _ _ (eq_trans (evaluate_code_invariant _ _ _ _ B) C) E);exact D.
- apply Bool.andb_true_iff in A as [P Q];rewrite evaluate_eqn in E;cbn [evaluate_body] in E.
destruct (eval st e) as [[[w]| | ]|];try solve [injection E as <- <-;reflexivity].
destruct (negb _);[exact (IHp1 P _ _ _ C E)|exact (IHp2 Q _ _ _ C E)].
- exact (@while_preserves_observation F _ ambient _ _ (IHp A) _ _ _ C E).
- destruct o as [[[[kind key]|] [handler|]]|];try destruct kind;try discriminate A.
all:rewrite evaluate_eqn in E;cbn [evaluate_body] in E;destruct (extra.OPT_MMAP _ _) as [vs|];[|injection E as <- <-;reflexivity].
all:rewrite C in E;destruct (lookup_code _ _ _) as [[b [ls sh]]|] eqn:L;[|injection E as <- <-;reflexivity].
all:destruct (clock st=?0);[injection E as <- <-;reflexivity|];rewrite fix_clock_evaluate in E.
all:destruct (evaluate(b,_)) as [o u] eqn:B;pose proof (env _ A _ _ _ _ L (set_locals ls (dec_clock st)) _ _ C B) as D.
all:destruct o as [res|];[destruct res|];try solve [injection E as <- <-;exact D].
all:destruct (negb _);try destruct (is_valid_value _ _ _ _);injection E as <- <-;exact D.
- apply Bool.andb_true_iff in A as [P Q];rewrite evaluate_eqn in E;cbn [evaluate_body] in E.
destruct (extra.OPT_MMAP _ _) as [vs|];[|injection E as <- <-;reflexivity].
rewrite C in E;destruct (lookup_code _ _ _) as [[b [ls sh]]|] eqn:L;[|injection E as <- <-;reflexivity].
destruct (clock st=?0);[injection E as <- <-;reflexivity|];rewrite fix_clock_evaluate in E.
destruct (evaluate(b,_)) as [o u] eqn:B;pose proof (env _ P _ _ _ _ L (set_locals ls (dec_clock st)) _ _ C B) as D.
destruct o as [res|];[destruct res|];try solve [injection E as <- <-;exact D].
destruct (_ && _)%bool;[|injection E as <- <-;exact D];destruct (evaluate(p,_)) as [z y] eqn:Y;injection E as <- <-.
exact (eq_trans (IHp Q (set_var m v (set_locals (locals st) u)) _ _ (eq_trans (evaluate_code_invariant _ _ _ _ B) C) Y) D).
Qed.
Fixpoint ambient_routine (depth:nat) name :=
match depth with O=>false|S k=> match FLOOKUP guest_table name with
|Some(_,(p,_))=>ambient_check (ambient_routine k) p|None=>false end end.
Theorem ambient_routines_sound {F} k : @ambient_env F (ambient_routine k).
Proof.
induction k as [|k IH];intros f Safe;[discriminate Safe|];cbn [ambient_routine] in Safe.
destruct (FLOOKUP guest_table f) as [[args [p sh]]|] eqn:D;[|discriminate Safe].
intros vs q ls shape Look;unfold lookup_code in Look;rewrite D in Look;destruct (_ && _)%bool;[injection Look as <- <- <-|discriminate Look].
exact (ambient_check_sound _ IH _ Safe).
Qed.
Import QawE.
Lemma division_ambient {F}:@ambient_preserved F division_iteration.
Proof. apply(ambient_check_sound _ (ambient_routines_sound 10));vm_compute;reflexivity. Qed.
End QcJS.

Module Qc7H.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Qapk QaEU QU Q6J.
Open Scope N_scope.
Local Opaque evaluate.

Import QaKo QaI6 QaHc QaFq QaHb QayR Qaep Qan0 Qe5 Qatn.
Import QaI7 QN QT QgS Q3b Qaxn.
Import SourceSemantics.
Local Opaque guest_table.
Import Ast.
Import Qe5 QaCB QaBy QaI5 QaEV QatH.
Import QaQy Qaep.
Import QaQz QaPE QaFp Qiv.
Import QaRs QaSu QaFo.
Import QaTw Qlc QaOH.
Import Qda QaUe QhH QaFr QUW.
Import Qa0 QaUf QxS Qgt Qag QaB QaRt Qgu Qcc.
Import QaCC Q46 QaC8.
Import QaCD Qa6 Qd0.
Import QaT Q9p QaM Qcs QfG.
Import QaC9 QZ.
Import Qzk QaAD Qa3Q Qbbt QaOG QaRr QaYN Qa3P.
Import byte alignment.
Import QaA2 QawC.
Import QaxM.

Import Qawd Qau.
Import QawD QaI.
Import QbBk Qbur QblH Qboj QbiW QayB.
Import QbFi.
Import QbJS QawE.
Import QaQA QbUf.
Import QbUg.
Import Qcg5 Qau1 QbJD QcG QaF QaO Qf4 QQ.
Import QbFj QcJR.
Import QkD QcJS.
Lemma zero_quotient_store {F} (s t:state 64 F) qb d n cf:
has_word s(strlit "q") qb ->has_word s(strlit "d0")(n2w d) ->has_word s(strlit "d1")(n2w n) ->
n<=d<13 ->FLOOKUP(locals s)(strlit "cf")=Some cf ->number cf 0 ->
evaluate(panLang.Store quotient_address (Var Local(strlit "cf")),s)=(None,t) ->
slot_number t qb (d-n) 0 /\ (empty_slot s qb (d-n) -> memory t=memory s).
Proof.
intros Q D Nn Bound V Num Store.
assert(Sub:(n2w d-n2w n:word 64)%w=n2w(d-n)).
{ replace d with ((d-n)+n) at 1 by lia;rewrite <-word_add_n2w;stack_removeProof.wring. }
assert(At:eval s quotient_address=Some(ValWord(qb+n2w(32*(d-n)))%w)).
{ cbn [quotient_address difference_expr eval extra.OPT_MMAP];rewrite Q,D,Nn.
change (Some(ValWord(qb+(((n2w d-n2w n)*n2w 32)+n2w 0))%w)=Some(ValWord(qb+n2w(32*(d-n)))%w));rewrite Sub,(proj1 WORD_ADD_0),word_mul_n2w,N.mul_comm;reflexivity. }
split;[exact(stored_slot_number s t quotient_address (Var Local(strlit "cf")) qb (d-n) 0 cf ltac:(lia) At V Num Store)|intro Empty].
destruct Num as (a & b & c & e & -> & Val);pose proof(zero_quad_digits a b c e Val) as Zero;injection Zero as -> -> -> ->.
apply functional_extensionality;intro addr;rewrite(store_coefficient_effect s t quotient_address (Var Local(strlit "cf")) qb _ _ _ _ _ At V Store addr).
set(slot:=d-n) in *;cbn [limb_writes written_value];repeat rewrite <-N.add_assoc.
pose proof(Empty 0 ltac:(lia)) as A;pose proof(Empty 1 ltac:(lia)) as B;pose proof(Empty 2 ltac:(lia)) as C;pose proof(Empty 3 ltac:(lia)) as H.
unfold coefficient_cell in A,B,C,H;rewrite N.add_0_r in A;change(8*1) with 8 in B;change(8*2) with 16 in C;change(8*3) with 24 in H.
repeat match goal with |-context[if decide ?P then _ else _]=>destruct(decide P) end;subst;try congruence.
all:symmetry;assumption.
Qed.
Lemma ambient_recover {F} p (s t:state 64 F):@ambient_preserved F p ->code s=guest_table ->
evaluate(p,s)=(None,t) ->locals t=locals s ->memory t=memory s ->t=set_clock(clock t)s.
Proof.
intros A C Run Loc Mem;pose proof(A s t None C Run) as Ambient;destruct(evaluate_invariants _ _ _ _ Run) as (Dom & Sh & Be & E & Base & Struct & Code & _).
destruct s,t;unfold ambient in Ambient;cbn in *;injection Ambient;intros;subst;reflexivity.
Qed.
End Qc7H.

Module Qc7I.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Qapk QaEU QU Q6J.
Open Scope N_scope.
Local Opaque evaluate.

Import QaKo QaI6 QaHc QaFq QaHb QayR Qaep Qan0 Qe5 Qatn.
Import QaI7 QN QT QgS Q3b Qaxn.
Import SourceSemantics.
Local Opaque guest_table.
Import Ast.
Import Qe5 QaCB QaBy QaI5 QaEV QatH.
Import QaQy Qaep.
Import QaQz QaPE QaFp Qiv.
Import QaRs QaSu QaFo.
Import QaTw Qlc QaOH.
Import Qda QaUe QhH QaFr QUW.
Import Qa0 QaUf QxS Qgt Qag QaB QaRt Qgu Qcc.
Import QaCC Q46 QaC8.
Import QaCD Qa6 Qd0.
Import QaT Q9p QaM Qcs QfG.
Import QaC9 QZ.
Import Qzk QaAD Qa3Q Qbbt QaOG QaRr QaYN Qa3P.
Import byte alignment.
Import QaA2 QawC.
Import QaxM.

Import Qawd Qau.
Import QawD QaI.
Import QbBk Qbur QblH Qboj QbiW QayB.
Import QbFi.
Import QbJS QawE.
Import QbUg QbFj Qc7G Qc7H QkD QcJS.
Theorem stalled_iteration_effect {F} (s t:state 64 F) dst src qb d n lead top inverse:
stalled_context s dst src qb d n lead top inverse ->n<=d<13 ->fq_inv_result lead inverse ->
array_disjoint qb dst ->leading_remainder top=top ->top<>0 ->
evaluate(division_iteration,s)=(None,t) ->
empty_slot t qb (d-n) /\ (empty_slot s qb (d-n) ->t=set_clock(clock t)s).
Proof.
intros (C & D & S & Q & D0 & D1 & Linv & Lead & Top & Access & High) Bound Inv Qd Fixed NZ E;pose proof E as Original.
assert(L:lead<montgomery_radix) by(destruct Lead as (a & b & c & e & <- & _);exact(limbs_below_modulus [a;b;c;e])).
assert(T:top<montgomery_radix) by(destruct Top as (a & b & c & e & <- & _);exact(limbs_below_modulus [a;b;c;e])).
destruct(inverse_leading_residue lead top inverse Inv T L) as (x & X & Xb & Cancel & Stuck);rewrite Fixed in Stuck.
destruct (normal_decl _ _ _ _ _ _ E) as (tv & u & Read & Bind & ->).
assert (Tn:number tv top).
{ apply (loaded_slot s (indexed_address (strlit "r0") (strlit "d0") 32) dst d top tv);[rewrite (indexed_eval _ _ _ _ _ 32 D D0);unfold indexed_word;rewrite word_mul_n2w,N.mul_comm;reflexivity|exact Top|exact Read]. }
set (st:=set_var (strlit "top") tv s) in *.
destruct (normal_bind _ _ _ _ _ _ _ Bind) as (vs & p & ls & sh & cf & z & fin & Args & Look & Mul & Tail & ->).
cbn [extra.OPT_MMAP eval st set_var set_locals locals] in Args;rewrite !FLOOKUP_UPDATE,Linv in Args;injection Args as <-.
pose proof(multiply_mixed_arguments st z top x p ls sh cf tv inverse Tn X (or_intror Xb) C Look Mul) as Cf.
assert (Mz:memory z=memory s).
{ change (code st) with (code s) in Look;rewrite C in Look;exact (f_equal fst ((proj1 (@fq_arithmetic_frames F)) _ _ _ _ Look (set_locals ls (dec_clock st)) z _ C Mul)). }
set (sc:=set_var (strlit "cf") cf (set_locals (locals st) z)) in *.
destruct (seq_done _ _ _ _ Tail) as (mid & Store & End).
assert (Inputs:has_word sc (strlit "q") qb /\ has_word sc (strlit "d0") (n2w d) /\ has_word sc (strlit "d1") (n2w n) /\ FLOOKUP(locals sc)(strlit "cf")=Some cf).
{ unfold has_word,sc,st;cbn [locals set_var set_locals];rewrite !FLOOKUP_UPDATE;auto. }
destruct Inputs as (Qc & Dc & Nc & Fc).
assert (Saved:=zero_quotient_store sc mid qb d n cf Qc Dc Nc Bound Fc ltac:(rewrite <-Stuck;exact Cf) Store).
assert (Same:forall base,array_disjoint qb base -> same_coefficients s mid base).
{ intros base Ab j k J K;rewrite (quotient_store_frame sc mid qb d n cf (bn_mul top x) Qc Dc Nc Bound Fc Cf Store base Ab j k J K).
unfold coefficient_cell;cbn [sc memory set_var set_locals];rewrite Mz;reflexivity. }
destruct (QaI.store_keeps_bindings _ _ _ _ Store) as (Lm & Gm).
assert (Cm:code mid=guest_table) by exact (eq_trans(evaluate_code_invariant _ _ _ _ Store) (eq_trans(evaluate_code_invariant _ _ _ _ Mul) C)).
assert (Ac:accessible_coefficients mid dst).
{ destruct (evaluate_invariants _ _ _ _ Mul) as (Dm & _);destruct (evaluate_invariants _ _ _ _ Store) as (Ds & _).
unfold accessible_coefficients in *;rewrite Ds;change (memaddrs z=memaddrs s) in Dm;change (forall j k,j<13 -> k<4 -> let p:=(dst+n2w(32*j+8*k))%w in aligned 3 p=true /\ memaddrs z p);rewrite Dm;exact Access. }
assert (Slots:has_word mid (strlit "r0") dst /\ has_word mid (strlit "r1") src /\ has_word mid (strlit "d0") (n2w d) /\ has_word mid (strlit "d1") (n2w n) /\ local_number mid (strlit "cf") (bn_mul top x)).
{ unfold has_word,local_number;rewrite Lm;unfold sc,st;cbn [locals set_var set_locals];rewrite !FLOOKUP_UPDATE;repeat split;auto;exists cf;auto. }
destruct Slots as (Md & Ms & M0 & M1 & Mn).

assert(Mn0:local_number mid (strlit "cf") 0) by(rewrite <-Stuck;exact Mn).
assert(Tmid:slot_number mid dst d top) by(exact(slot_cells_transfer s mid dst d top (fun k K=>Same dst Qd d k (proj2 Bound) K) Top)).
destruct(zero_division_tail mid fin dst src d n Cm Md Ms M0 M1 Bound Mn0 Ac
ltac:(intro Z;apply NZ;apply(numbered_slot_empty mid dst d top Tmid);exact Z)
(zero_transfer s mid dst (d+1) (Same dst Qd) High) End) as [SameMem SameLoc].
destruct Saved as [Cleared Id];split.
- apply(proj2(numbered_slot_empty _ _ _ _ (slot_memory mid fin qb (d-n) 0 SameMem Cleared)));reflexivity.
- intro Empty;apply(ambient_recover division_iteration s _ division_ambient C Original).
+ apply(undo_binding (strlit "top") tv);apply(undo_binding (strlit "cf") cf);rewrite SameLoc,Lm;reflexivity.
+ change(memory fin=memory s);rewrite SameMem,Id;[exact Mz|].
unfold empty_slot,coefficient_cell in *;cbn [sc set_var set_locals memory];rewrite Mz;exact Empty.
Qed.
End Qc7I.

Module QcJT.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Qapk QaEU QU Q6J.
Open Scope N_scope.
Local Opaque evaluate.

Import QaKo QaI6 QaHc QaFq QaHb QayR Qaep Qan0 Qe5 Qatn.
Import QaI7 QN QT QgS Q3b Qaxn.
Import SourceSemantics.
Local Opaque guest_table.
Import Ast.
Import Qe5 QaCB QaBy QaI5 QaEV QatH.
Import QaQy Qaep.
Import QaQz QaPE QaFp Qiv.
Import QaRs QaSu QaFo.
Import QaTw Qlc QaOH.
Import Qda QaUe QhH QaFr QUW.
Import Qa0 QaUf QxS Qgt Qag QaB QaRt Qgu Qcc.
Import QaCC Q46 QaC8.
Import QaCD Qa6 Qd0.
Import QaT Q9p QaM Qcs QfG.
Import QaC9 QZ.
Import Qzk QaAD Qa3Q Qbbt QaOG QaRr QaYN Qa3P.
Import byte alignment.
Import QaA2 QawC.
Import QaxM.

Import Qawd Qau.
Import QawD QaI.
Import QbBk Qbur QblH Qboj QbiW QayB.
Import QbFi.
Import QbJS QawE.
Import QaQA QbUf.
Import QbFj QbUg Qc7I QcG QaF QaO Qf4 QQ Qhx QbJD Qau1.
Lemma division_reenter {F} (s u t:state 64 F) flag r:
eval s division_guard=Some(ValWord flag) ->flag<>n2w 0 ->0<clock s ->
evaluate(division_iteration,dec_clock s)=(None,u) ->evaluate(While division_guard division_iteration,s)=(r,t) ->
evaluate(While division_guard division_iteration,u)=(r,t).
Proof.
intros G NZ Clock Body Loop;rewrite evaluate_eqn in Loop;cbn [evaluate_body] in Loop;rewrite G in Loop;cbn [ValWord] in Loop.
destruct(bool_decide(flag=n2w 0)) eqn:Z;[apply bool_decide_spec in Z;contradiction|].
destruct(clock s=?0) eqn:L;[apply N.eqb_eq in L;lia|].
cbn [negb] in Loop;rewrite fix_clock_evaluate,Body in Loop;exact Loop.
Qed.
Lemma division_stay {F} (s u:state 64 F) dst src qb n lead inverse:
full_context s dst src qb n lead inverse ->evaluate(division_iteration,dec_clock s)=(None,u) ->
slot_number u src n lead ->full_context u dst src qb n lead inverse.
Proof.
intros (M & D & S & Q & D1 & Linv & L & Access) Run Lu;unfold full_context;split;[exact(mapped_preserved _ _ _ _ Run M)|].
repeat match goal with |- has_word _ ?key _ /\ _=>split;[unfold has_word;rewrite(framed_sound key division_iteration eq_refl _ _ _ Run Logic.I);assumption|] end.
split;[rewrite(framed_sound (strlit "linv") division_iteration eq_refl _ _ _ Run Logic.I);exact Linv|].
split;[exact Lu|];destruct(evaluate_invariants _ _ _ _ Run) as [Dom _];unfold accessible_coefficients in *;rewrite Dom;exact Access.
Qed.
Definition division_phase {F} (s:state 64 F) dst qb n fuel:=
(exists j,division_index s dst j /\fuel=j+2) \/
exists d top,n<=d<13 /\has_word s (strlit "d0")(n2w d) /\zero_suffix s dst (d+1) /\
slot_number s dst d top /\leading_remainder top=top /\top<>0 /\
(fuel=2 \/ (fuel=1 /\empty_slot s qb (d-n))).
Lemma full_division_budget {F} (s:state 64 F) dst src qb n lead inverse fuel body:
(forall st:state 64 F,mapped st -> has_word st (strlit "d1") (n2w n) -> Qf4.work_at st division_iteration body) ->
n<13 ->fq_inv_result lead inverse ->array_disjoint dst src ->array_disjoint qb dst ->array_disjoint qb src ->
full_context s dst src qb n lead inverse ->division_index s dst fuel ->
Qf4.work_at s (While division_guard division_iteration)
(let g:=statement_steps(While division_guard division_iteration) in g+(g+body)*15).
Proof.
intros Paid Ncap Inv Apart Qd Qs Start Index r t k E Ok W.
set(P:=fun (u:state 64 F) j=>full_context u dst src qb n lead inverse /\division_phase u dst qb n j /\evaluate(While division_guard division_iteration,u)=(r,t)).
assert(Max:fuel<=13) by(destruct Index as [[-> _]|(d & D & -> & _)];lia).
eapply N.le_trans with(m:=statement_steps(While division_guard division_iteration)+(statement_steps(While division_guard division_iteration)+body)*(fuel+2)).
2:{ set(g:=statement_steps(While division_guard division_iteration));change(g+(g+body)*(fuel+2)<=g+(g+body)*15);nia. }
eapply(ranked_fine_work statement_steps division_guard division_iteration P body);[|split;[exact Start|split;[left;exists fuel;auto|exact E]]|exact E|exact Ok|exact W].
intros st j flag res u (Ctx & Phase & Loop) G NZ Cl Run Nt.
destruct Ctx as (M & D & S & Q & D1 & Linv & L & Acc).
assert(Ctx:full_context st dst src qb n lead inverse) by (unfold full_context;repeat first [assumption|split]).
split;[intros h H;exact(Paid (dec_clock st) M D1 res u h Run Nt H)|].
assert(Pos:0<j) by(destruct Phase as [(i & _ & ->)|(d & a & _ & _ & _ & _ & _ & _ & [->|[-> _]])];lia).
destruct res as [res|];[destruct res;try exact Pos;exfalso;exact(falls_through_sound division_iteration eq_refl (dec_clock st) u _ Run)|].
pose proof(division_reenter st u t flag r G NZ Cl Run Loop) as Again.
destruct Phase as [(i & Index' & ->)|(d & top & Bound & D0 & High & Top & Fixed & Nonzero & Reserve)].
- destruct(division_guard_taken st dst i n flag Ncap Index' D1 G NZ) as (d & Bound & -> & D0 & High).
destruct(arbitrary_slot st dst d) as (top & Top).
destruct(full_division_iteration (dec_clock st) u dst src qb d n lead top inverse (proj1 M) D S Q D0 D1 Linv Inv Bound L Top Apart Qd Qs Acc High Run)
as (v & Value & Lu & Tu & Hu & Cases & _).
pose proof(division_stay st u dst src qb n lead inverse Ctx Run Lu) as Stay.
destruct Cases as [[Z Cert]|[Ne ->]].
+ destruct Cert as [(-> & _)|(nd & Less & -> & _ & Above)].
* exists 2;split;[lia|split;[exact Stay|split;[left;exists 0;split;[left;auto|reflexivity]|exact Again]]].
* exists(nd+1+2);split;[lia|split;[exact Stay|split;[left;exists(nd+1);split;[right;exists nd;repeat split;try assumption;lia|reflexivity]|exact Again]]].
+ exists 2;split;[lia|split;[exact Stay|split;[right;exists d,(leading_remainder top);repeat first [assumption|exact(leading_remainder_fixed top)|left;reflexivity|split]|exact Again]]].
- assert(Context:stalled_context (dec_clock st) dst src qb d n lead top inverse) by(unfold stalled_context;repeat first [assumption|exact(proj1 M)|split]).
destruct(stalled_iteration_effect (dec_clock st) u dst src qb d n lead top inverse Context Bound Inv Qd Fixed Nonzero Run) as [Cleared Same].
destruct Reserve as [->|[-> Empty]].
+ destruct(full_division_iteration (dec_clock st) u dst src qb d n lead top inverse (proj1 M) D S Q D0 D1 Linv Inv Bound L Top Apart Qd Qs Acc High Run)
as (v & Value & Lu & Tu & Hu & Cases & _).
rewrite Fixed in Tu,Cases;destruct Cases as [[Z _]|[_ ->]];[contradiction|].
exists 1;split;[lia|split;[exact(division_stay st u dst src qb n lead inverse Ctx Run Lu)|split;[right;exists d,top;repeat first [assumption|right;split;[reflexivity|assumption]|split]|exact Again]]].
+ exfalso;apply Ok;assert(U:u=set_clock(clock u) st) by(specialize(Same Empty);rewrite Same at 1;destruct st;reflexivity).
assert(Sm:clock u<clock st) by(pose proof(evaluate_clock _ _ _ _ Run) as H;cbn [dec_clock set_clock clock] in H;lia).
apply(clock_cycle (While division_guard division_iteration) st (clock u) r t Sm Loop);rewrite <-U;exact Again.
Qed.

Definition full_division_price:=option_map (fun b=>let g:=statement_steps(While division_guard division_iteration) in g+(g+b)*15) bounded_body_quote.
Theorem full_division_price_sound {F} (s:state 64 F) dst src qb n lead inverse fuel price:
full_division_price=Some price ->n<13 ->fq_inv_result lead inverse ->array_disjoint dst src ->array_disjoint qb dst ->array_disjoint qb src ->
full_context s dst src qb n lead inverse ->division_index s dst fuel ->
Qf4.work_at s (While division_guard division_iteration) price.
Proof.
unfold full_division_price;destruct bounded_body_quote as [b|] eqn:B;[|discriminate];intros [= <-] Cap.
apply full_division_budget;[intros st M D;exact(bounded_division_body st n b B Cap M D)|exact Cap].
Qed.
Example reflected_full_division:full_division_price=Some 913789.
Proof. vm_compute;reflexivity. Qed.
End QcJT.

Module Qcg6.
Import Base.
Import finite_map.
Import string.
Import words.
Import mlstring.
Import panSem.
Import Qaya QawE Qau1 QbJD QawD Qawd Q46 QaAD Qapk QaGJ QgF QyE QdG QaF QcG QL4 Qf4 QU.
Open Scope N_scope.
Import QbFj QcJT Qb7t QP5 QcgQ QayC.
Definition rotation_updates:=match rotate_after_division with panLang.Seq _ p=>p|_=>panLang.Skip end.
Definition full_rotation_price:=match literal_scan_site temporary_copy,counted_quote(normal_lookup scalar_table) 2 rotation_updates with
|Some a,Some b=>Some(1+(a+b))|_,_=>None end.
Example reflected_full_rotation:full_rotation_price=Some 42786813772655.
Proof. vm_compute;reflexivity. Qed.
Lemma full_rotation_work {F} price: full_rotation_price=Some price ->@fine_budget F statement_steps rotate_after_division price.
Proof.
unfold full_rotation_price;destruct(literal_scan_site temporary_copy) as [a|] eqn:A;[|discriminate].
destruct(counted_quote(normal_lookup scalar_table) 2 rotation_updates) as [b|] eqn:B;[|discriminate].
intros [= <-] s r t k M.
exact(sequence_work_at temporary_copy rotation_updates a b s M
(fun res u h=>literal_scan_site_sound temporary_copy a A s res u h M)
(@counted_quote_sound F (normal_lookup scalar_table) 2 scalar_table_sound rotation_updates b B) r t k).
Qed.
Theorem full_reduce_rotate_work {F} (s:state 64 F) a b qb n lead inv v:
n<13 ->fq_inv_result lead inv ->array_disjoint a b ->array_disjoint qb a ->array_disjoint qb b ->
full_context s a b qb n lead inv ->FLOOKUP(locals s)(strlit "d0")=Some v ->degree_certificate s a 13 v ->
work_at s reduce_then_rotate 42786814686445.
Proof.
intros N Inv AB QA QB Ctx Slot Cert;destruct(division_start_index s a v Slot Cert) as [fuel Index].
apply(sequence_work_at (panLang.While division_guard division_iteration) rotate_after_division 913789 42786813772655 s (proj1 Ctx)).
- exact(full_division_price_sound s a b qb n lead inv fuel 913789 reflected_full_division N Inv AB QA QB Ctx Index).
- exact(@full_rotation_work F _ reflected_full_rotation).
Qed.
End Qcg6.

Module QbOt.
Import Base.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QaB QbQ Qawd QxS QawC QaxM QawD QawE.
Open Scope N_scope.
Import Ast.
Import QW0 QJ Qau1 Qaya QaGJ QgF QyE.
Import QaLP QayC QcG QaO QaF QQ.
Import QaL QaB QaQB.
Import extra.
Import QaQC QaM Qhh QOy.
Import QaB1 QaQA Qau1 QayC Qaya QaA2 Q46 Qapk Qiv QaAD.
Import Qaw2 Qgt Qcc Qgu QaCC QaCD Qe5 QaC8 QgS Qaep Qa6 QaC9.
Import lemmas.
Import Qbbw Qbc3.
Import QaXw.
Import alignment.
Import QblE Qbu QdG.
Import QbJT QcJQ Qcg6 QcJP QbFj Qbq3.
Lemma full_rotation_degree {F} (s t:state 64 F) n:full_rotation_inputs s n ->
evaluate(reduce_then_rotate,s)=(None,t) ->divisor_rank t<=n.
Proof.
intros (a & b & qb & x & y & tmp & lead & inv & v & N & Inv & AB & QA & QB & C & D & V & X & Y & T & Rt & Ra & Sep) E.
destruct(Qa0.seq_done _ _ _ _ E) as (u & Div & Rot).
destruct(full_division_exit _ _ _ _ _ _ _ _ _ N Inv AB QA QB C D V Div)
as ((M & A & B & _) & val & _ & Rem).
assert(P:has_word u (strlit "s0") x /\has_word u (strlit "s1") y /\has_word u (strlit "tmp") tmp).
{ unfold has_word;repeat split;match goal with |-FLOOKUP _ ?key=_ =>rewrite(framed_sound key (While division_guard division_iteration) eq_refl _ _ _ Div Logic.I);assumption end. }
destruct P as (Xu & Yu & Tu).
destruct(euclid_rotation_result u t a b x y tmp (proj1 M) A B Xu Yu Tu Rt Rot)
as (_ & Next & _ & _ & _ & Cells).
unfold divisor_rank;rewrite Next;change(polynomial_rank t a<=n).
rewrite(rank_stable u t a (Cells a Ra Sep));exact(certified_remainder_rank _ _ _ _ Rem).
Qed.
Theorem full_array_pass_decreases {F} (s t:state 64 F) r:
mapped s ->full_pass_arrays s ->evaluate(euclid_pass,s)=(r,t) ->
(r=None \/ r=Some panSem.Continue) ->divisor_rank t<divisor_rank s.
Proof.
intros M Arrays E [->| ->];[|exfalso;exact(pass_cont_free _ _ _ E)].
destruct(pass_rotation_run _ _ _ _ (reached_root euclid_pass s) E) as (u & last & Path & _ & Rot & End).
destruct(full_pass_rotation _ _ M Arrays Path) as (n & Inputs).
pose proof(full_rotation_degree _ _ _ Inputs Rot) as Bound.
destruct Inputs as (a & b & qb & x & y & tmp & lead & inv & v & N & _ & _ & _ & _ & (_ & _ & _ & _ & D1 & _) & _).
destruct Arrays as (a0 & b0 & qb0 & x0 & y0 & tmp0 & _ & B & _ & _ & _ & _ & _ & Acc & _).
pose proof(scanned_pass_degree s u b0 n (proj1 M) B Acc N D1 Path);lia.
Qed.
Import Qbxz Qb7t.
Local Opaque euclid_pass reduce_then_rotate normal_lookup scalar_table source_work evaluate.
Lemma full_array_pass_work {F} (s t:state 64 F) r k:mapped s ->full_pass_arrays s ->
evaluate(euclid_pass,s)=(r,t) ->r<>Some TimeOut ->source_work statement_steps euclid_pass s=Some k ->k<=pass_cost.
Proof.
intros M Arrays E Good W.
pose proof(@normal_quote_sound F _ scalar_table_sound _ _ reflected_prefix) as Prefix.
destruct(cut_or_visit _ _ _ _ inverse_normal_tail s) as [[BE BW]|(u & Path)].
- pose proof(Prefix _ _ _ _ M (eq_trans BE E) Good (eq_trans BW W));unfold pass_cost,prefix_cost in *;lia.
- destruct(path_result _ _ _ _ _ Path _ _ E) as (last & Run).
destruct(source_work_total statement_steps reduce_then_rotate u) as (j & J).
destruct(prefix_work_split _ _ _ _ _ Path _ _ W J) as (z & i & PE & PW & Eq).
pose proof(Prefix _ _ _ _ M PE ltac:(discriminate) PW) as Paid.
destruct(full_pass_rotation _ _ M Arrays Path) as (n & Inputs).
destruct Inputs as (a & b & qb & x & y & tmp & lead & inv & v & Small & Inv & AB & QA & QB & C & D & Deg & _).
pose proof(full_reduce_rotate_work u a b qb n lead inv v Small Inv AB QA QB C D Deg r last j Run Good J) as Suffix.
unfold pass_cost,prefix_cost in *;lia.
Qed.
Import QaGK.
End QbOt.

Module QbUh.
Import Base.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QaB QbQ Qawd QxS QawC QaxM QawD QawE.
Open Scope N_scope.
Import Ast.
Import QW0 QJ Qau1 Qaya QaGJ QgF QyE.
Import QaLP QayC QcG QaO QaF QQ.
Import QaL QaB QaQB.
Import extra.
Import QaQC QaM Qhh QOy.
Import QaB1 QaQA Qau1 QayC Qaya QaA2 Q46 Qapk Qiv QaAD.
Import Qaw2 Qgt Qcc Qgu QaCC QaCD Qe5 QaC8 QgS Qaep Qa6 QaC9.
Import lemmas.
Import Qbbw Qbc3.
Import QaXw.
Import alignment.
Import QblE Qbq3 QaXw.
Import QbxA.
Import alignment.
Import Qab QbBh QbJT QbOt.
Record full_workspace {F} (s:state 64 F) (a b qb x y tmp:word 64):Prop:={
workspace_r0:has_word s (strlit "r0") a;workspace_r1:has_word s (strlit "r1") b;
workspace_q:has_word s (strlit "q") qb;workspace_s0:has_word s (strlit "s0") x;
workspace_s1:has_word s (strlit "s1") y;workspace_tmp:has_word s (strlit "tmp") tmp;
workspace_a_read:accessible_coefficients s a;workspace_b_read:accessible_coefficients s b;
workspace_q_aligned:aligned 3 qb;workspace_q_limit:w2n qb+416<=dimword 64;
workspace_a_limit:w2n a+416<dimword 64;workspace_b_limit:w2n b+416<dimword 64;
workspace_q_a:separated_ranges qb a;workspace_q_b:separated_ranges qb b;workspace_a_b:separated_ranges a b;
workspace_s0_layout:inverse_scratch a b x;workspace_s1_layout:inverse_scratch a b y;workspace_tmp_layout:inverse_scratch a b tmp}.
Definition installed_full_workspace {F} (s:state 64 F):=exists a b qb x y tmp,full_workspace s a b qb x y tmp.
Lemma full_workspace_arrays {F} (s:state 64 F):installed_full_workspace s -> full_pass_arrays s.
Proof.
intros (a & b & qb & x & y & tmp & [A B Q X Y T Aa Ab Al Rq Ar Br Qa Qb AB Sx Sy [Tr [Sa Sb]]]).
exists a,b,qb,x,y,tmp;repeat first[assumption|split].
Qed.
Local Opaque euclid_pass reduce_then_rotate evaluate guest_table.
Lemma full_rotated_operands {F} (s t:state 64 F) a b qb x y tmp:
mapped s ->has_word s (strlit "r0") a ->has_word s (strlit "r1") b ->
has_word s (strlit "q") qb ->has_word s (strlit "s0") x ->has_word s (strlit "s1") y ->has_word s (strlit "tmp") tmp ->
w2n tmp+416<dimword 64 -> evaluate(reduce_then_rotate,s)=(None,t) ->
has_word t (strlit "r0") b /\has_word t (strlit "r1") a /\has_word t (strlit "q") qb /\
has_word t (strlit "s0") y /\has_word t (strlit "s1") tmp /\has_word t (strlit "tmp") x.
Proof.
intros Map A B Q X Y T Tr Run;destruct(Qa0.seq_done _ _ _ _ Run) as (mid & Div & Rot).
assert(Keep:forall key,framed key (While division_guard division_iteration)=true ->FLOOKUP(locals mid)key=FLOOKUP(locals s)key)
by(intros;apply(framed_sound _ _ H _ _ _ Div Logic.I)).
assert(Keys:has_word mid (strlit "r0") a /\has_word mid(strlit "r1") b /\has_word mid(strlit "s0") x /\has_word mid(strlit "s1") y /\has_word mid(strlit "tmp") tmp)
by(unfold has_word;repeat split;rewrite Keep by reflexivity;assumption).
destruct Keys as (Am & Bm & Xm & Ym & Tm).
destruct(euclid_rotation_result mid t a b x y tmp (eq_trans(evaluate_code_invariant _ _ _ _ Div)(proj1 Map)) Am Bm Xm Ym Tm Tr Rot) as (At & Bt & Xt & Yt & Tt & _).
assert(Qt:has_word t (strlit "q") qb) by(unfold has_word;rewrite(framed_sound (strlit "q") reduce_then_rotate eq_refl _ _ _ Run Logic.I);exact Q).
auto 8.
Qed.
Theorem full_workspace_after_pass {F} (s t:state 64 F) a b qb x y tmp:
mapped s ->full_workspace s a b qb x y tmp ->evaluate(euclid_pass,s)=(None,t) ->
full_workspace t b a qb y tmp x.
Proof.
intros M Workspace Run.
destruct Workspace as [A B Q X Y T Aa Ab Al Rq Ar Br Qa Qb AB Sx Sy St].
destruct(pass_rotation_run _ _ _ _ (reached_root euclid_pass s) Run) as (u & last & Path & Here & Rot & _).
assert(Registers:forall key,In key workspace_keys ->
FLOOKUP(locals u)key=FLOOKUP(locals s)key /\FLOOKUP(locals t)key=FLOOKUP(locals last)key /\memory t=memory last)
by (intros key In;exact(pass_registers s t u last key In Path Run Rot)).
assert(Enter:forall key w,In key workspace_keys ->has_word s key w ->has_word u key w)
by (intros key w In;unfold has_word;rewrite(proj1(Registers key In));trivial).
assert(Exit:forall key w,In key workspace_keys ->has_word last key w ->has_word t key w)
by (intros key w In;unfold has_word;rewrite(proj1(proj2(Registers key In)));trivial).
Ltac workspace_key := cbn [workspace_keys List.map In];auto 7.
destruct(full_rotated_operands u last a b qb x y tmp (path_mapped _ _ _ _ M Here)
(Enter (strlit "r0") _ ltac:(workspace_key) A) (Enter (strlit "r1") _ ltac:(workspace_key) B) (Enter (strlit "q") _ ltac:(workspace_key) Q)
(Enter (strlit "s0") _ ltac:(workspace_key) X) (Enter (strlit "s1") _ ltac:(workspace_key) Y) (Enter (strlit "tmp") _ ltac:(workspace_key) T) (proj1 St) Rot)
as (At & Bt & Qt & Xt & Yt & Tt).
pose proof(proj2(proj2(Registers (strlit "r0") ltac:(workspace_key)))) as Mem.
assert(Cells:forall base,stable_coefficients last t base) by (intros base j k J K;unfold coefficient_cell;rewrite Mem;reflexivity).
pose proof(proj1(evaluate_invariants _ _ _ _ Run)) as Dom.
constructor;try assumption;try solve[eapply Exit;[workspace_key|assumption]].
- unfold accessible_coefficients;rewrite Dom;exact Ab.
- unfold accessible_coefficients;rewrite Dom;exact Aa.
- unfold separated_ranges in *;tauto.
- apply scratch_swapped;exact Sy.
- apply scratch_swapped;exact St.
- apply scratch_swapped;exact Sx.
Qed.
End QbUh.

Module Qcg7.
Import Base.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QaB QbQ Qawd QxS QawC QaxM QawD QawE.
Open Scope N_scope.
Import Ast.
Import QW0 QJ Qau1 Qaya QaGJ QgF QyE.
Import QaLP QayC QcG QaO QaF QQ.
Import QaL QaB QaQB.
Import extra.
Import QaQC QaM Qhh QOy.
Import QaB1 QaQA Qau1 QayC Qaya QaA2 Q46 Qapk Qiv QaAD.
Import Qaw2 Qgt Qcc Qgu QaCC QaCD Qe5 QaC8 QgS Qaep Qa6 QaC9.
Import lemmas.
Import QaA2 Qa9Q Qa6 QxS QayR Qan0 Qapk QaC.
Local Opaque evaluate.
Import QazK QbFa QuZ Qboh QJj QbgV QblF Qau QZ Qdj.
Import alignment.
Import Quu QlC Qa8.
Import Qboh Qbc3 QaI.
Local Opaque inverse_driver.
Lemma initialization_step {F} (target:prog 64) (s u:state 64 F) a b :inverse_driver_mark (Seq a b)=false ->
caller_path inverse_driver_mark target u (Seq a b) s ->
exists t,evaluate(a,s)=(None,t) /\ caller_path inverse_driver_mark target u b t.
Proof. intros Off P;inversion P;subst;try congruence;eauto. Qed.
End Qcg7.

Module Qt1.
Import Base.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QaB QbQ Qawd QxS QawC QaxM QawD QawE.
Open Scope N_scope.
Import Ast.
Import QW0 QJ Qau1 Qaya QaGJ QgF QyE.
Import QaLP QayC QcG QaO QaF QQ.
Import QaL QaB QaQB.
Import extra.
Import QaQC QaM Qhh QOy.
Import QaB1 QaQA Qau1 QayC Qaya QaA2 Q46 Qapk Qiv QaAD.
Import Qaw2 Qgt Qcc Qgu QaCC QaCD Qe5 QaC8 QgS Qaep Qa6 QaC9.
Import lemmas.
Import Qbbw Qbc3.
Import QaXw.
Import alignment.
Import QblE Qbq3 QaXw.
Import QbxA.
Import alignment.
Import QbBh Qbxz Qbu QaGK QdG QgT.
Import QbUh QbJT QbOt QbgV Qboh QblF Qa9Q QuZ Qax QRH.
Import Parameters SourceSemantics.

Import alignment.
Import QkT Qcg7 QbFa QxS QaI.
Lemma ordinary_aligned_cell hp:ordinaryDomain hp ->aligned 3 hp=true.
Proof.
intro Dom;apply pan_globalsProof.in_addresses in Dom as (i & E & B).
change (i<3888119741) in B;change(hp=(n2w sourceBase+n2w i*n2w 8)%w) in E.
apply aligned_iff;rewrite E,word_mul_n2w,word_add_n2w,w2n_n2w;change(((2701131776+i*8) mod 18446744073709551616) mod 8=0).
rewrite (N.mod_small (2701131776+i*8) 18446744073709551616) by lia;rewrite N.Div0.mod_add;reflexivity.
Qed.
Lemma first_modulus_access {F} (s t:state 64 F) hp a b c d:
mapped s ->has_word s (strlit "r0") hp ->evaluate(modulus_store 0 a b c d,s)=(None,t) ->ordinaryDomain hp.
Proof.
intros M Ptr Run;unfold modulus_store in Run;rewrite evaluate_eqn in Run;cbn [evaluate_body] in Run.
change(eval s (modulus_address 0)) with (FLOOKUP(locals s)(strlit "r0")) in Run;rewrite Ptr in Run.
change(eval s (modulus_rhs a b c d)) with (Some(quad(n2w a)(n2w b)(n2w c)(n2w d))) in Run.
cbn [ValWord] in Run;destruct(mem_stores hp _ _ _) as [m|] eqn:Stores in Run;[|discriminate Run].
change(mem_stores hp [panSem.Word(n2w a);panSem.Word(n2w b);panSem.Word(n2w c);panSem.Word(n2w d)] (memaddrs s)(memory s)=Some m) in Stores.
cbn [mem_stores] in Stores;unfold mem_store at 1 in Stores;destruct(classical_dec _) as [Dom|Miss];[rewrite <-(proj2 M);exact Dom|discriminate Stores].
Qed.
Theorem initialized_base_access {F} (s u:state 64 F) hp:
mapped s ->has_word s(strlit "r0")hp ->
caller_path inverse_driver_mark inverse_driver u initialized_body s ->ordinaryDomain hp.
Proof.
intros M Hp P;rewrite actual_modulus_setup in P.
destruct(initialization_step _ _ _ first_clear _ eq_refl P) as (st & Clear & Path).
destruct(initialization_step _ _ _ (modulus_store 0 5544790254283102953 13698472384431417117 4628036095437277618 2762764518496934255) _ eq_refl Path) as (mid & Store & _).
apply(first_modulus_access st mid hp 5544790254283102953 13698472384431417117 4628036095437277618 2762764518496934255 (mapped_preserved _ _ _ _ Clear M));[|exact Store].
unfold has_word;rewrite(framed_sound (strlit "r0") first_clear eq_refl _ _ _ Clear Logic.I);exact Hp.
Qed.
End Qt1.

Module Qca.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import SourceSemantics.
Import QT QU Qaq QaC QaI Qly Qat QaB QQ QaM QZ.
Open Scope N_scope.
Definition writes_slot key off (p:prog 64):=match p with
|Store a (Const _)=>bool_decide(fixed_offset key a=Some off)|_=>false end.
Fixpoint constructor_writes key off (p:prog 64):=match p with
|Seq a b=>frame_statement a && (writes_slot key off a || (framed key a && constructor_writes key off b))
|DecCall name _ _ _ b=>negb(bool_decide(name=key)) && constructor_writes key off b
|_=>false end.
Local Opaque evaluate.
Lemma constructor_writes_sound {F} key off p:constructor_writes key off p=true ->
forall(s t:state 64 F) base ret,mapped s ->has_word s key base ->
evaluate(p,s)=(Some(panSem.Return ret),t) ->ordinaryDomain(base+n2w off)%w.
Proof.
induction p;cbn [constructor_writes];try discriminate;intros H st t base ret M B Run.
- apply andb_true_iff in H as(A & H).
rewrite evaluate_eqn in Run;cbn [evaluate_body] in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(p1,st)) as[[r|]u] eqn:Left.
{ injection Run as -> ->;exfalso;exact(frame_statement_exit _ A _ _ _ Left). }
apply orb_true_iff in H as[Hit|Next].
+ destruct p1;try discriminate Hit;match type of Left with evaluate(Store _ ?v,_)=_=>destruct v;try discriminate Hit end.
apply bool_decide_spec in Hit;rewrite <-(proj2 M).
exact(proj1(stored_word st u e (Const w) _ w (fixed_address _ _ _ _ _ Hit B) eq_refl Left)).
+ apply andb_true_iff in Next as(Fr & Next);apply(IHp2 Next u t base ret (mapped_preserved _ _ _ _ Left M));[|exact Run].
unfold has_word;rewrite(framed_sound _ _ Fr _ _ _ Left Logic.I);exact B.
- apply andb_true_iff in H as(Diff & H);apply Bool.negb_true_iff in Diff .
destruct(returned_bind_state _ _ _ _ _ _ _ _ Run) as(vs & b & ls & rt & val & z & last & _ & _ & Call & Tail & _).
lazymatch type of Tail with evaluate(_,?en)=_=>apply(IHp H en last base ret (mapped_preserved _ _ _ _ Call M));[|exact Tail] end.
unfold has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _) as[Eq|];[subst;match type of Diff with context[bool_decide ?P]=>assert(Yes:bool_decide P=true) by(apply bool_decide_spec;reflexivity);congruence end|exact B].
Qed.
Example constructor_required_stores:constructor_writes (strlit "e") 40 frame_constructor_tail=true /\
constructor_writes (strlit "e") 216 frame_constructor_tail=true.
Proof. split;reflexivity. Qed.
Import lemmas.
Import alignment.

Import Parameters.
Import QkT Qt1 Qaq QY.
Definition handler_frame_cells (ev:word 64):=w2n ev+280<=dimword 64 /\
forall i,40<=i<=216 -> i mod 8=0 ->ordinaryDomain(ev+n2w i)%w.
Lemma constructor_cells ev:ordinaryDomain(ev+n2w 40)%w ->ordinaryDomain(ev+n2w 216)%w ->handler_frame_cells ev.
Proof.
intros First Last;destruct(ordinary_cell _ First) as(Low & _);destruct(ordinary_cell _ Last) as(_ & High).
assert(Room:w2n ev+280<=dimword 64).
{ destruct(ordinary_cell _ First) as(L & H);unfold word_add in L,H;rewrite !w2n_n2w in L,H.
change(sourceBase) with 2701131776 in L;change(heapEnd) with 33806089704 in H.
change(dimword 64) with 18446744073709551616 in *;change(40 mod 18446744073709551616) with 40 in L,H.
pose proof(w2n_lt ev) as Bound;change(dimword 64) with 18446744073709551616 in Bound.
destruct(N.lt_ge_cases(w2n ev+40)18446744073709551616);[rewrite N.mod_small in H by lia;lia|].
replace(w2n ev+40) with ((w2n ev+40-18446744073709551616)+1*18446744073709551616) in L by lia.
rewrite N.Div0.mod_add,N.mod_small in L by lia;lia. }
assert(A:forall i,i<=216 -> w2n(ev+n2w i)%w=w2n ev+i) by(intros;apply frame_slot_offset;lia).
pose proof(ordinary_aligned_cell _ First) as Al;apply aligned_iff in Al;change(w2n(ev+n2w 40)%w mod 8=0) in Al.
rewrite A in Al,Low,High by lia;change(2701131776<=w2n ev+40) in Low;change(w2n ev+216+8<=33806089704) in High.
split;[exact Room|intros i I M];unfold ordinaryDomain;apply pan_globalsProof.in_addresses;exists((w2n ev+i-sourceBase)/8);split.
- change((ev+n2w i)%w=(n2w sourceBase+n2w((w2n ev+i-sourceBase)/8)*n2w 8)%w).
rewrite word_mul_n2w,word_add_n2w;rewrite <-(n2w_w2n(ev+n2w i)%w) at 1;rewrite A by lia;f_equal;unfold sourceBase;lia.
- change((w2n ev+i-2701131776)/8<3888119741);lia.
Qed.
End Qca.

Module QOi.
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
Import QT QN QU QaT Qaj Qat QgS Qau Qbn Qda Qdj QhS Qcs QY QbO.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qn7.
Import QlF QaM QcY.
Import QkI QaI QaC Qhz QoE Qfn QhX Qaq Qa6.
Import Qvx Qe5 QxS.
Import MessageFields QgP QZ QaB.
Import alignment.
Import QF2 Qi4.
Import Qzo QqD.
Import Qa3R QJj.
Import QQ.
Import Qk1 QbJJ QbL.
Import QbUe Qca.
Lemma read_constructor_mark {F}(s t:state 64 F) name key pc ls sh ret:
FLOOKUP(code s)name=Some([],(panLang.Return(Var Global key),One)) ->
lookup_code(code s)name []=Some(pc,(ls,sh)) ->
evaluate(pc,set_locals ls(dec_clock s))=(Some(panSem.Return ret),t) ->
globals t=globals s /\code t=code s /\FLOOKUP(globals s)key=Some ret.
Proof.
intros Fn Lookup Run;unfold lookup_code in Lookup;rewrite Fn in Lookup;destruct(_ && _)%bool in Lookup;[injection Lookup as <- <- <-|discriminate Lookup].
rewrite evaluate_eqn in Run;cbn[evaluate_body eval set_locals globals dec_clock set_clock]in Run.
destruct(FLOOKUP(globals s)key)as[v|]eqn:Value in Run;[|discriminate Run].
destruct(_<=?_)in Run;[injection Run as <- <-;auto|discriminate Run].
Qed.
Theorem frame_new_stack_and_output {F} (s t:state 64 F) msg ret:
mapped s ->empty_word s ->has_word s(strlit "msg")msg ->
evaluate(function_body guestFn_frame_new,s)=(Some(panSem.Return ret),t) ->
exists fp sp child base,FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord fp) /\FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp) /\ret=ValWord child /\w2n child+280<=dimword 64 /\w2n fp<=w2n child /\(w2n fp<=w2n sp ->w2n child+280<=w2n sp) /\
w2n base+1024<=w2n child /\child_arena t base /\gas_cell t child 8=panSem.Word base /\gas_cell t child 16=panSem.Word(n2w 0) /\gas_cell t child 232=panSem.Word(n2w 32) /\gas_cell t child 128=panSem.Word(n2w 0).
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
destruct(initialized_operand_stack entry last'' e msg sp fp ret Ma Em A0 De Sr Stack Mark Al (proj1 Cells) Rest) as (base & Limit & FinalArena & Slot & Height & Cap & Output).
pose proof(proj1 Cells)as End;exists fp,sp,e,base;repeat split;assumption || reflexivity.
Qed.
End QOi.

Module Qcs3.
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
Import QT QN QU Qlk Qng QQ QBk QyT Qa0 Qa1 Qm1 Qmh QgB.
Import asm.
Import panLang.
Open Scope N_scope.

Import QD6 Qli Qhx QtE QqZ Qrz Qvi QbV.

Import QvQ QcG QrL QrO QgF QaF QaO QdG.
Import QaT Qat Qfn Qaj QaC.
Import QaI Qa6.
Import Qhz.
Local Opaque evaluate.
Import Qmy.


Import QhG.

Import QY QZ QgP Qax QgO QgS QaM QfG.
Import alignment.
Local Opaque guest_table.

Import Qaq.

Import QcY QP6 Qk1 QQ Qkc QJj Qzo.
Import Qdj Qg8 QnS.
Theorem frame_open_tail_below {F} (s t:state 64 F) child parent kind msg ceiling ret :
code s=guest_table -> child_arena s ceiling -> continuation_word s ->
has_word s (strlit "parent") parent -> has_word s (strlit "child") child ->
has_word s (strlit "kind") kind -> has_word s (strlit "msg") msg ->
evaluate(frame_open_tail,s)=(Some(panSem.Return ret),t) ->
(exists rec,FLOOKUP (globals t) (strlit "cur_cont")=Some(ValWord rec) /\ w2n rec+104<=w2n ceiling /\child_arena t rec) /\
(forall a,w2n ceiling<=w2n a -> memory t a=memory s a).
Proof.
intros C (fp & sp & Fp & Sp & Order & Below) Prev P Ch K M E.
destruct (returned_bind_state _ _ _ _ _ _ _ _ E) as (vs & pc & ls & sh & rec & u & z & Args & L & Alloc & Tail & ->).
injection Args as <-.
unfold lookup_code in L;rewrite C,scratch_lookup_sized in L;destruct (_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
pose proof (evaluate_code_invariant _ _ _ _ Alloc) as Cu.
apply (scratch_sized_return (n2w 104) _ _ _) in Alloc;[|exact C|reflexivity].
destruct Alloc as (p & lo & Hi & Low & OrderedRec & Room & -> & Mem & Gl).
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
split;[exists rec;split;[exact Cur|split;[lia|]]|intros a Above].
{ assert(Ce:code entry=guest_table) by(exact(eq_trans(evaluate_code_invariant _ _ _ _ Zero)(eq_trans Cu C))).
exists fp,rec;change(FLOOKUP(globals z)(strlit "frame_mem_ptr")=Some(ValWord fp) /\ FLOOKUP(globals z)(strlit "scratch_ptr")=Some(ValWord rec) /\ w2n fp<=w2n rec<=w2n rec).
rewrite(full_key_kept (strlit "frame_mem_ptr") install_continuation eq_refl entry z _ Ce Finish),(full_key_kept (strlit "scratch_ptr") install_continuation eq_refl entry z _ Ce Finish).
change(globals entry) with (globals w);rewrite Gw;change(globals v) with (globals u);rewrite Gl,!FLOOKUP_UPDATE;repeat split;try reflexivity;assumption || lia. }
change (memory z a=memory s a);rewrite Other.
- change (memory w a=memory s a);rewrite Clean by (right;lia);exact (f_equal (fun m=>m a) Mem).
- intros off Off Eq;subst a;assert (off<=40) by (cbn in Off;intuition lia).
rewrite frame_slot_offset in Above by (pose proof (w2n_lt sp);lia);lia.
Qed.
End Qcs3.

Module QI7.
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
Import QT QN QU QaT Qaj Qat QgS Qau Qbn Qda Qdj QhS Qcs QY QbO.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qn7.
Import QlF QaM QcY.
Import QkI QaI QaC Qhz QoE Qfn QhX Qaq Qa6.
Import Qvx Qe5 QxS.
Import MessageFields QgP QZ QaB.
Import alignment.
Import QF2 Qi4.
Import Qzo QqD.
Import Qa3R QJj.
Import QQ.
Import Qk1 QbJJ QbL.
Import Qkc Qg8 QP6 QaW.
Import QbJK QcY.
Import QOi Qcs3.
Theorem frame_open_stack_and_output {F} (s t:state 64 F) parent kind msg ret :
mapped s ->empty_word s -> FLOOKUP (globals s) (strlit "ev")=Some(ValWord parent) -> continuation_word s ->
has_word s (strlit "kind") kind -> has_word s (strlit "msg") msg ->
evaluate(function_body guestFn_frame_open,s)=(Some(panSem.Return ret),t) ->
exists fp sp child rec base,FLOOKUP(globals s)frame_key=Some(ValWord fp) /\FLOOKUP(globals s)scratch_key=Some(ValWord sp) /\ret=ValWord child /\ FLOOKUP(globals t)(strlit "ev")=Some(ValWord child) /\
FLOOKUP(globals t)(strlit "cur_cont")=Some(ValWord rec) /\child_arena t rec /\w2n rec+104<=w2n base /\w2n base+1024<=w2n child /\(w2n fp<=w2n sp ->w2n child+280<=w2n sp) /\
gas_cell t child 8=panSem.Word base /\gas_cell t child 16=panSem.Word(n2w 0) /\gas_cell t child 232=panSem.Word(n2w 32) /\gas_cell t child 128=panSem.Word(n2w 0).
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
destruct(frame_new_stack_and_output entry u msg val Map Empty eq_refl New) as (fp & sp & child & base & Fp & Sp & -> & Room & Low & Gap & Size & Arena & Base & Height & Cap & Output).
lazymatch type of Tail with evaluate(_,?st)=_=>set (v:=st) in Tail end.
assert (Ch:has_word v (strlit "child") child) by (unfold v,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
pose proof (returns_binding_sound _ _ checked_open_return v z child ret Ch Tail) as Result.
rewrite Result in Ret;injection Ret as <-.
assert (Cv:code v=guest_table) by exact (eq_trans (evaluate_code_invariant _ _ _ _ New) (proj1 Map)).
assert (Post:(exists ptr,FLOOKUP (globals z) (strlit "cur_cont")=Some(ValWord ptr) /\ w2n ptr+104<=w2n base /\child_arena z ptr) /\ (forall a,w2n base<=w2n a -> memory z a=memory u a)).
{ apply (frame_open_tail_below v z child parent kind msg base ret Cv Arena (continuation_word_preserved _ _ _ _ (Cont:continuation_word entry) New));try exact Ch;try exact Tail;
unfold v,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;assumption || reflexivity. }
destruct Post as ((ptr & Cur & Below & NewArena) & Keep).
exists fp,sp,child,ptr,base;split;[exact Fp|split;[exact Sp|]];repeat first[exact Result|exact Global|exact Cur|exact NewArena|exact Below|exact Size|exact Gap|split].
all:lazymatch goal with |-gas_cell _ ?c ?i = ?rhs=>change(memory z(c+n2w i)%w=rhs) end;rewrite Keep;try assumption;rewrite frame_slot_offset by lia;lia.
Qed.
Theorem frame_open_operand_stack {F} (s t:state 64 F) parent kind msg fp sp len ret :
mapped s ->empty_word s -> FLOOKUP (globals s) (strlit "ev")=Some(ValWord parent) -> continuation_word s ->
has_word s (strlit "kind") kind -> has_word s (strlit "msg") msg ->
FLOOKUP (globals s) frame_key=Some(ValWord fp) -> FLOOKUP (globals s) scratch_key=Some(ValWord sp) ->
w2n fp<=w2n sp -> (w2n msg+176<=w2n fp \/w2n sp<=w2n msg) -> w2n msg+176<=dimword 64 ->
gas_cell s msg 120=panSem.Word len -> w2n len+63<dimword 64 ->
evaluate(function_body guestFn_frame_open,s)=(Some(panSem.Return ret),t) ->
exists child rec base,ret=ValWord child /\ FLOOKUP(globals t)(strlit "ev")=Some(ValWord child) /\
FLOOKUP(globals t)(strlit "cur_cont")=Some(ValWord rec) /\child_arena t rec /\w2n rec+104<=w2n base /\w2n base+1024<=w2n child /\w2n child+280<=w2n sp /\
gas_cell t child 8=panSem.Word base /\gas_cell t child 16=panSem.Word(n2w 0) /\gas_cell t child 232=panSem.Word(n2w 32).
Proof.
intros M Empty Ev Cont K Msg Fp Sp Order Sep Room Len Fit Run.
destruct(frame_open_stack_and_output s t parent kind msg ret M Empty Ev Cont K Msg Run)
as(f & p & child & rec & base & F0 & S0 & R & Current & Active & Arena & Below & Bank & End & Ptr & Height & Cap & _).
rewrite Fp in F0;injection F0 as <-;rewrite Sp in S0;injection S0 as <-;specialize(End Order).
exists child,rec,base;repeat first[assumption|split].
Qed.
End QI7.

Module QcJU.
Import asm.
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
Import Qqz QvA Qb5 QeQ QrM.
Open Scope N_scope.
Import Qfg Qpo QsZ Qaj QY QN QT QU Qc5 QaU Qac QbO QaF QaB.
Import QB3 Qqz Qbf Qec QeQ.
Import QcY QpO Qc0.
Import Qa6 QbD QvV.
Import QvW.
Import QbM QzN QBl Qoc Qtz QJ QiW.
Import QaW ProtectedGlobal Qe6 QBe QAE QhV.
Import Qfd QfH Qku QjF.
Import Qdm QbA QQ QBM Qkc QZ.
Import QhI.
Import QOB QaI Qaq Qhz QbL.
Import QpP QaC Qag Qat.

Import QrS QcD.
Import Qej.
Lemma operand_region_below ev rec tail base count:
separated_records ev rec tail ->chain_footprint tail (fun a=>w2n ev<=w2n a) ->
w2n base+32*count<=w2n ev ->
(w2n base+32*count<=w2n rec \/w2n rec+104<=w2n base) ->
operand_region ev rec tail base count.
Proof.
intros Place Old Upper Gap;pose proof(proj1(placed_basic _ _ _ Place)) as Room;destruct Place as (_ & Pos & _).
split;[lia|intros f [<-|In]].
- split.
+ intros i I;cbn [fst];right;assert(i<280) by(cbn [gas_offsets List.In] in I;intuition lia);rewrite frame_slot_offset by lia;lia.
+ intros i I;cbn [snd];assert(i<=40) by(cbn [record_offsets List.In] in I;intuition lia);unfold outside_interval;rewrite frame_slot_offset by lia;lia.
- refine(footprint_implies _ _ _ _ Old f In);intros a A;right;lia.
Qed.
End QcJU.

Module Qb7F.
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
Import QT QN QU QaT Qaj Qat QgS Qau Qbn Qda Qdj QhS Qcs QY QbO.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qn7.
Import QlF QaM QcY.
Import QkI QaI QaC Qhz QoE Qfn QhX Qaq Qa6.
Import Qvx Qe5 QxS.
Import MessageFields QgP QZ QaB.
Import alignment.
Import QF2 Qi4.
Import Qag Qg8 QQ Qkc.
Import QbL Qhb QR0.
Import Qev Qe6 Qac QpP Qdm QbD.
Import QatI QN3 QOz Qee.
Import QaqL.
Import QaA6 QaAg Q09 QaA7 QjF.
Import QBY QeB QOB Qaq9 QbA QsZ Qayb Qo7 Qcc QhS Qc0.
Import Qej QaBz.
Import QAv.
Import Qfj QcP Qha QrS Qa0 Qa8 QaC QazN.
Import QaUk QgP QaB.
Import QJx QBf.
Import QHs Qcs.
Import Qa5o Qg0 QaVg.
Lemma push_lookup_width (vs:list(panSem.v 64)) b ls rt:
lookup_code guest_table (strlit "stack_push") vs=Some(b,(ls,rt)) ->
b=function_body guestFn_stack_push /\ forall v,FLOOKUP ls(strlit "v")=Some v ->N.of_nat(List.length(flatten v))<=4.
Proof.
assert(D:FLOOKUP guest_table(strlit "stack_push")=Some([(strlit "v",Comb[One;One;One;One])],(function_body guestFn_stack_push,One))) by(vm_compute;reflexivity).
unfold lookup_code;rewrite D;destruct(_ && _)%bool eqn:A;[|intros L;discriminate L].
apply Bool.andb_true_iff in A as [_ A];apply bool_decide_spec in A.
inversion A as [|x val xs vals Shape Rest];subst;inversion Rest;subst.
intros [= <- <- <-];split;[reflexivity|];intros z Z.
change(Some val=Some z) in Z;injection Z as <-.
change(Comb[One;One;One;One]=shape_of val) in Shape.
assert(Len:forall (xs:list(panSem.word_lab 64)),N.of_nat(List.length xs)=list.LENGTH xs). { induction xs;[reflexivity|cbn [List.length list.LENGTH];rewrite Nat2N.inj_succ,IHxs;reflexivity]. }
rewrite Len;rewrite length_flatten_eq_size_of_shape,<-Shape;[reflexivity|rewrite <-Shape;reflexivity].
Qed.
Theorem stack_push_call_effect {F} (s t:state 64 F) ev rec tail base sp cap fp top es r:
mapped s ->current_chain s ev rec tail ->separated_records ev rec tail ->
operand_region ev rec tail base (w2n cap) ->
gas_cell s ev 8=panSem.Word base ->gas_cell s ev 16=panSem.Word sp ->gas_cell s ev 232=panSem.Word cap ->
FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord top) ->FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord fp) ->
w2n fp<=w2n top ->w2n top<=w2n rec ->w2n sp<=w2n cap ->0<w2n cap<=1024 ->
evaluate(Call(Some(None,None))(strlit "stack_push")es,s)=(r,t) ->
match r with
|None=>current_chain t ev rec tail /\chain_weight t ((ev,rec)::tail)<=chain_weight s ((ev,rec)::tail)
|Some(Exception tag err)=>tag=strlit "EvmErr" ->w2n sp=1024 /\err=ValWord(n2w 3) /\memory_globals t=memory_globals s
|_=>True end.
Proof.
intros M Ch Place Bank Base Sp Cap Hi Lo Ordered Below Height Range E.
rewrite evaluate_eqn in E;cbn [evaluate_body] in E;destruct(extra.OPT_MMAP _ _) as [vs|];[|injection E as <- <-;exact I].
rewrite(proj1 M) in E;destruct(lookup_code _ _ _) as [[b [ls sh]]|] eqn:L;[|injection E as <- <-;exact I].
destruct(push_lookup_width _ _ _ _ L) as [-> Width].
destruct(clock s=?0);[injection E as <- <-;exact I|];rewrite fix_clock_evaluate in E.
set(x:=set_locals ls(dec_clock s)) in E.
destruct(same_memory_chain s x ev rec tail eq_refl Ch) as (Cx & Wx).
destruct(evaluate(_,x)) as [[res|] u] eqn:R;[destruct res|];try solve[injection E as <- <-;exact I].
- destruct(negb _) in E;[injection E as <- <-;exact I|injection E as <- <-].
destruct(returning_stack_push x u ev rec tail base sp cap fp top _ M Cx Place Bank Base Sp Cap Hi Lo Ordered Below Height Range Width R) as [Cu Le].
destruct(same_memory_chain u (set_locals(locals s)u) _ _ _ eq_refl Cu) as [Ct Eq];split;[exact Ct|lia].
- injection E as <- <-;intros ->;exact(caught_stack_push x u ev sp cap _ M (proj1 Place) (proj1 Ch) Sp Cap Height (proj2 Range) R).
Qed.
End Qb7F.

Module QuK.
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
Import QT QN QU QaT Qaj Qat QgS Qau Qbn Qda Qdj QhS Qcs QY QbO.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qn7.
Import QlF QaM QcY.
Import QkI QaI QaC Qhz QoE Qfn QhX Qaq Qa6.
Import Qvx Qe5 QxS.
Import MessageFields QgP QZ QaB.
Import alignment.
Import QF2 Qi4.
Import Qag Qg8 QQ Qkc.
Import QbL Qhb QR0.
Import Qev Qe6 Qac QpP Qdm QbD.
Import QatI QN3 QOz Qee.
Import QaqL.
Import QaA6 QaAg Q09 QaA7 QjF.
Import QBY QeB QOB Qaq9 QbA QsZ Qayb Qo7 Qcc QhS Qc0.
Import Qej QaBz.
Import QAv.
Import Qfj QcP Qha QrS Qa0 Qa8 QaC QazN.
Import QaUk QgP QaB.
Import QJx QBf.
Import QHs Qcs.
Import Qa5o Qg0 QaVg.
Import QI7 QcJU Qb7F Qk1.
Import Parameters.
Definition operand_layout {F} (s:state 64 F) ev rec tail:=
exists base sp cap,operand_region ev rec tail base (w2n cap) /\gas_cell s ev 8=panSem.Word base /\gas_cell s ev 16=panSem.Word sp /\gas_cell s ev 232=panSem.Word cap /\w2n sp<=w2n cap /\0<w2n cap<=1024 /\child_arena s rec.


Corollary placed_push_effect {F} (s t:state 64 F) ev rec tail es r:
mapped s ->current_chain s ev rec tail ->separated_records ev rec tail ->operand_layout s ev rec tail ->
evaluate(Call(Some(None,None))(strlit "stack_push")es,s)=(r,t) ->
match r with
|None=>current_chain t ev rec tail /\chain_weight t ((ev,rec)::tail)<=chain_weight s ((ev,rec)::tail)
|Some(Exception tag err)=>tag=strlit "EvmErr" ->memory_globals t=memory_globals s
|_=>True end.
Proof.
intros M C P (base & sp & cap & Bank & Base & Sp & Cap & Height & Range & fp & top & Lo & Hi & Ord & Below) Run.
pose proof(stack_push_call_effect s t ev rec tail base sp cap fp top es r M C P Bank Base Sp Cap Hi Lo Ord Below Height Range Run) as Bound.
destruct r as [[]|];try exact I;try exact Bound;intros T;exact(proj2(proj2(Bound T))).
Qed.
End QuK.

Module QuC.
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
Import QT QN QU QaT Qaj Qat QgS Qau Qbn Qda Qdj QhS Qcs QY QbO.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qn7.
Import QlF QaM QcY.
Import QkI QaI QaC Qhz QoE Qfn QhX Qaq Qa6.
Import Qvx Qe5 QxS.
Import MessageFields QgP QZ QaB.
Import alignment.
Import QF2 Qi4.
Import Qag Qg8 QQ Qkc.
Import QbL Qhb QR0.
Import Qev Qe6 Qac QpP Qdm QbD.
Import QatI QN3 QOz Qee.
Import QaqL.
Import QaA6 QaAg Q09 QaA7 QjF.
Import QBY QeB QOB Qaq9 QbA QsZ Qayb Qo7 Qcc QhS Qc0.
Import Qej QaBz.
Import QAv.
Import Qfj QcP Qha QrS Qa0 Qa8 QaC QazN.
Import QaUk QgP QaB.
Import QJx QBf.
Import QHs Qcs.
Import Qa5o Qg0 QaVg.
Import QuK Qk1 QhI.
Lemma operand_layout_transport {F} (s t:state 64 F) ev rec tail:
globals t=globals s ->(forall i,List.In i [8;16;232] ->gas_cell t ev i=gas_cell s ev i) ->
operand_layout s ev rec tail ->operand_layout t ev rec tail.
Proof.
intros G Cells (base & sp & cap & Region & B & S & C & Height & Range & Arena).
exists base,sp,cap;rewrite !Cells by(cbn;auto);split;[exact Region|];unfold child_arena in *;rewrite G;auto 8.
Qed.
Lemma same_memory_operands {F} (s t:state 64 F) ev rec tail:
memory_globals t=memory_globals s ->operand_layout s ev rec tail ->operand_layout t ev rec tail.
Proof.
intros Eq;injection Eq as Mem Gl;apply operand_layout_transport;[exact Gl|intros;unfold gas_cell;rewrite Mem;reflexivity].
Qed.
Theorem charge_preserves_operands {F} (s t:state 64 F) ev rec tail v:
FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->operand_layout s ev rec tail ->
evaluate(function_body guestFn_charge_gas,s)=(Some(panSem.Return v),t) ->operand_layout t ev rec tail.
Proof.
intros Ev Layout R;destruct(charge_gas_frame s t ev v Ev R) as (G & W).
apply(operand_layout_transport s t ev rec tail G);[|exact Layout].
intros i [<-|[<-|[<-|[]]]];unfold gas_cell;apply W;intro E;apply WORD_EQ_ADD_LCANCEL in E;discriminate E.
Qed.
End QuC.

Module QDn.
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
Import QT QN QU QaT Qaj Qat QgS Qau Qbn Qda Qdj QhS Qcs QY QbO.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qn7.
Import QlF QaM QcY.
Import QkI QaI QaC Qhz QoE Qfn QhX Qaq Qa6.
Import Qvx Qe5 QxS.
Import MessageFields QgP QZ QaB.
Import alignment.
Import QF2 Qi4.
Import Qag Qg8 QQ Qkc.
Import QbL Qhb QR0.
Import Qev Qe6 Qac QpP Qdm QbD.
Import QatI QN3 QOz Qee.
Import QaqL.
Import QaA6 QaAg Q09 QaA7 QjF.
Import QBY QeB QOB Qaq9 QbA QsZ Qayb Qo7 Qcc QhS Qc0.
Import Qej QaBz.
Import QAv.
Import Qfj QcP Qha QrS Qa0 Qa8 QaC QazN.
Import QaUk QgP QaB.
Import QJx QBf.
Import QHs Qcs.
Import Qa5o Qg0 QaVg.
Import Qk1 QhI.
Import QuC QuK.
Definition immediate_suffix:prog 64:=match function_body guestFn_op_push with Seq _ q=>q|_=>panLang.Skip end.
Definition immediate_price (n:word 64):word 64:=if bool_decide(n=n2w 0) then n2w 2 else n2w 3.
Theorem immediate_charge_selected {F} (s:state 64 F) n:
has_word s(strlit "nbytes")n ->
evaluate(function_body guestFn_op_push,s)=evaluate(charge_first(strlit "charge_gas")(immediate_price n)immediate_suffix,s).
Proof.
intros N;unfold charge_first;rewrite(evaluate_eqn(function_body guestFn_op_push)),(evaluate_eqn(Seq _ _));cbn [function_body guestFn_op_push body evaluate_body immediate_suffix].
rewrite(evaluate_eqn(If _ _ _));cbn [evaluate_body eval];rewrite N;cbn [ValWord word_cmp];unfold immediate_price.
destruct(bool_decide(n=n2w 0));reflexivity.
Qed.
End QDn.

Module QcJV.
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
Import QT QU QaI QaT QN QbQ Qa8 QoE Qng QdQ Qa0 QZ Qau.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import QlC.
Import Qbbx Qdj QcP Qha Qfj.
Import Qac.
Import Qba Qlq QaM Qag QaC.
Definition buffer_prefix:prog 64:=match function_body guestFn_buffer_read with Dec _ _ _ (Seq p _)=>p|_=>panLang.Skip end.
Definition clip_avail:prog 64:=If(Cmp Lower(Var Local(strlit "size"))(Var Local(strlit "avail")))
(Assign Local(strlit "avail")(Var Local(strlit "size"))) panLang.Skip.
Lemma clip_avail_result {F} (s t:state 64 F) size avail:
has_word s(strlit "size")size ->has_word s(strlit "avail")avail ->evaluate(clip_avail,s)=(None,t) ->
exists n,w2n n<=w2n size /\has_word t(strlit "avail")n /\memory_globals t=memory_globals s /\
(forall k,k<>strlit "avail" ->FLOOKUP(locals t)k=FLOOKUP(locals s)k).
Proof.
intros S A E;rewrite evaluate_eqn in E;cbn [clip_avail evaluate_body eval] in E;rewrite S,A in E;cbn [ValWord word_cmp] in E;rewrite word_lo_w2n in E.
destruct(N.ltb_spec(w2n size)(w2n avail)).
- change(negb(bool_decide(n2w 1=n2w 0:>word 64))) with true in E;cbn iota in E;rewrite(evaluate_eqn(Assign _ _ _)) in E;cbn [evaluate_body eval] in E;rewrite S in E;destruct(is_valid_value _ _ _ _) in E;[injection E as <-|discriminate E].
exists size;split;[lia|split;[apply bind_same|split;[reflexivity|]]];intros k Ne;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence.
- change(negb(bool_decide(n2w 0=n2w 0:>word 64))) with false in E;cbn iota in E;rewrite(evaluate_eqn panLang.Skip) in E;injection E as <-;exists avail;repeat split;auto;lia.
Qed.
Theorem buffer_prefix_range {F} (s t:state 64 F) base size len start:
code s=guest_table ->has_word s(strlit "out")base ->has_word s(strlit "size")size ->has_word s(strlit "avail")(n2w 0) ->
has_word s(strlit "buf_len")len ->has_word s(strlit "start")start ->
w2n size+32<dimword 64 ->w2n base+w2n size<=dimword 64 ->evaluate(buffer_prefix,s)=(None,t) ->
exists n,w2n n<=w2n size /\has_word t(strlit "avail")n /\has_word t(strlit "out")base /\has_word t(strlit "size")size /\globals t=globals s /\unchanged_around_bytes s t (w2n base)(w2n size).
Proof.
intros C Out S A Len Start Fit Room E.
destruct(if_or_skip _ _ _ _ E) as [(w & _ & _ & R)| ->].
2:{exists(n2w 0);repeat first[exact A|exact Out|exact S|reflexivity|split|intros a H;reflexivity|apply N.le_0_l]. }
destruct(seq_done _ _ _ _ R) as (x & Assign & Rest);destruct(seq_done _ _ _ _ Rest) as (y & Clip & Copy).
destruct(assignment_state _ _ _ _ Assign) as (v & Sub & ->).
cbn [eval extra.OPT_MMAP] in Sub;rewrite Len,Start in Sub;injection Sub as <-.
lazymatch type of Clip with evaluate(_,?st)=_=>set(u:=st) in * end.
assert(Su:has_word u(strlit "size")size) by(unfold u,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact S).
destruct(clip_avail_result u y size _ Su ltac:(apply bind_same) Clip) as (n & Bound & Av & Same & Keys).
assert(Oy:has_word y(strlit "out")base) by(unfold has_word;rewrite Keys by discriminate;unfold u;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Out).
assert(Sy:has_word y(strlit "size")size) by(unfold has_word;rewrite Keys by discriminate;exact Su).
injection Same as Mem G;assert(Cy:code y=guest_table) by(exact(eq_trans(evaluate_code_invariant _ _ _ _ Clip) C)).
lazymatch type of Copy with evaluate(Call _ _ [_;?src;_],y)=_=>destruct(copy_call_range y t (Var Local(strlit "out")) src (Var Local(strlit "avail")) base (w2n n) Cy Oy ltac:(rewrite n2w_w2n;exact Av) ltac:(lia) ltac:(lia) Copy) as (L & W) end.
lazymatch type of Copy with evaluate(?p,_)=_=>pose proof(globals_check_sound _ copy_globals_env p eq_refl y t _ Cy Copy) as Gt end.
exists n;split;[exact Bound|];unfold has_word;rewrite L;repeat split;try assumption.
- exact(eq_trans Gt G).
- intros a H;rewrite W by lia;exact(f_equal(fun m=>m a) Mem).
Qed.
End QcJV.

Module Qm9.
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
Import QT QU QaI QaT QN QbQ Qa8 QoE Qng QdQ Qa0 QZ Qau.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import QlC.
Import Qbbx Qdj QcP Qha Qfj.
Import Qac.
Import Qba Qlq QaM Qag QaC.
Import QcJV Qcs.
Definition buffer_end:prog 64:=match function_body guestFn_buffer_read with Dec _ _ _ (Seq _ q)=>q|_=>panLang.Skip end.
Theorem buffer_read_range {F} (s t:state 64 F) base size len start ret:
code s=guest_table ->has_word s(strlit "out")base ->has_word s(strlit "size")size ->
has_word s(strlit "buf_len")len ->has_word s(strlit "start")start ->
w2n size+32<dimword 64 ->w2n base+w2n size<dimword 64 ->
evaluate(function_body guestFn_buffer_read,s)=(Some(panSem.Return ret),t) ->
globals t=globals s /\unchanged_around_bytes s t (w2n base)(w2n size).
Proof.
intros C Out S Len Start Fit Room E;destruct(returned_decl _ _ _ _ _ _ _ E) as (z & last & [= <-] & Run & ->).
lazymatch type of Run with evaluate(_,?st)=_=>set(entry:=st) in Run end.
assert(Keys:forall k w,k<>strlit "avail" ->has_word s k w ->has_word entry k w).
{ intros k w Ne H;unfold entry,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence || exact H. }
destruct(seq_return_after buffer_prefix buffer_end entry last ret (fun a b v R=>falls_through_sound buffer_prefix eq_refl a b _ R) Run) as (u & Pref & End).
destruct(buffer_prefix_range entry u base size len start C (Keys (strlit "out") _ ltac:(discriminate) Out) (Keys (strlit "size") _ ltac:(discriminate) S) ltac:(apply bind_same)
(Keys (strlit "buf_len") _ ltac:(discriminate) Len)(Keys (strlit "start") _ ltac:(discriminate) Start) Fit ltac:(lia) Pref) as (n & Small & Av & Ou & Su & Gu & Prefix).
destruct(call_then_return _ _ _ _ _ _ End) as (vs & b & ls & sh & rv & mid & A & L & Clear & Return).
rewrite(return_zero_state _ _ _ Return).
assert(Cu:code u=guest_table) by(exact(eq_trans(evaluate_code_invariant _ _ _ _ Pref) C)).
cbn [extra.OPT_MMAP eval] in A;rewrite Ou,Av,Su in A;injection A as <-.
unfold lookup_code in L;rewrite Cu,memzero_lookup_region in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
set(dst:=(base+(n+n2w 0))%w).
assert(At:w2n dst=w2n base+w2n n).
{ unfold dst;rewrite(proj1 WORD_ADD_0);rewrite <-(n2w_w2n n) at 1;apply frame_slot_offset;lia. }
assert(Bytes:(size-n)%w=n2w(w2n size-w2n n)) by(rewrite <-(n2w_w2n(size-n)%w);rewrite word_sub_w2n by(apply WORD_LS;exact Small);reflexivity).
lazymatch type of Clear with evaluate(_,?st)=_=>set(inner:=st) in Clear end.
assert(N:has_word inner(strlit "n")(n2w(w2n size-w2n n))) by(rewrite <-Bytes;reflexivity).
pose proof(cleared_range inner mid dst (w2n size-w2n n) rv eq_refl N ltac:(lia) ltac:(lia) Clear) as Z.
split;[exact(eq_trans(memzero_keeps_globals inner mid _ Cu Clear) Gu)|].
intros a Outside;change(memory mid a=memory s a);rewrite Z by lia;exact(Prefix a Outside).
Qed.
End Qm9.

Module Qcg8.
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
Import QT QU QaI QaT QN QbQ Qa8 QoE Qng QdQ Qa0 QZ Qau.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import QlC.
Import Qbbx Qdj QcP Qha Qfj.
Import Qac.
Import Qba Qlq QaM Qag QaC.
Import QcJV Qcs.
Import Qm9.
Lemma five_scalar_args (a b c d e:mlstring) (vs:list(panSem.v 64)):
list.LIST_REL (fun p v=>snd p=shape_of v) [(a,One);(b,One);(c,One);(d,One);(e,One)] vs ->
exists wa wb wc wd we,vs=[ValWord wa;ValWord wb;ValWord wc;ValWord wd;ValWord we].
Proof.
intro H;repeat match goal with
|R:list.LIST_REL _ (_::_) _ |- _=>inversion R;subst;clear R
|R:list.LIST_REL _ [] _ |- _=>inversion R;subst;clear R end.
repeat match goal with H:snd (_,One)=shape_of ?v |- _=>change(One=shape_of v) in H;destruct v as [[?]| | ];try discriminate H end;repeat eexists.
Qed.
Lemma buffer_call_range {F} (s t:state 64 F) buf len start size out n dst:
code s=guest_table ->eval s size=Some(ValWord n) ->eval s out=Some(ValWord dst) ->
w2n n+32<dimword 64 ->w2n dst+w2n n<dimword 64 ->
evaluate(Call(Some(None,None))(strlit "buffer_read")[buf;len;start;size;out],s)=(None,t) ->
locals t=locals s /\globals t=globals s /\unchanged_around_bytes s t (w2n dst)(w2n n).
Proof.
intros C Sz Out Fit Room E;rewrite evaluate_eqn in E;cbn [evaluate_body extra.OPT_MMAP] in E;rewrite Sz,Out in E.
destruct(eval s buf) as [v0|],(eval s len) as [v1|],(eval s start) as [v2|];cbn [option.OPTION_BIND Basics.compose] in E;try discriminate E.
assert(Fn:FLOOKUP guest_table(strlit "buffer_read")=Some([(strlit "buf",One);(strlit "buf_len",One);(strlit "start",One);(strlit "size",One);(strlit "out",One)],(function_body guestFn_buffer_read,One))) by(vm_compute;reflexivity).
unfold lookup_code in E;rewrite C,Fn in E;destruct(_ && _)%bool eqn:A in E;[|discriminate E];apply Bool.andb_true_iff in A as [_ Shape];apply bool_decide_spec in Shape.
destruct(five_scalar_args _ _ _ _ _ _ Shape) as (a & b & c & d & e & Eq);injection Eq as -> -> -> <- <-.
destruct(clock s=?0) in E;[discriminate E|];rewrite fix_clock_evaluate in E;lazymatch type of E with context[evaluate(_,?st)]=>set(entry:=st) in E end.
destruct(evaluate(_,entry)) as [[r|] u] eqn:Call;[destruct r|];try discriminate E;destruct(negb _) in E;[discriminate E|injection E as <-].
split;[reflexivity|exact(buffer_read_range entry u dst n b c v C eq_refl eq_refl eq_refl eq_refl Fit Room Call)].
Qed.
End Qcg8.

Module QD1.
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
Import QT QN QU QaT Qaj Qat QgS Qau Qbn Qda Qdj QhS Qcs QY QbO.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qn7.
Import QlF QaM QcY.
Import QkI QaI QaC Qhz QoE Qfn QhX Qaq Qa6.
Import Qvx Qe5 QxS.
Import MessageFields QgP QZ QaB.
Import alignment.
Import QF2 Qi4.
Import Qag Qg8 QQ Qkc.
Import QbL Qhb QR0.
Import Qev Qe6 Qac QpP Qdm QbD.
Import QatI QN3 QOz Qee.
Import QaqL.
Import QaA6 QaAg Q09 QaA7 QjF.
Import QBY QeB QOB Qaq9 QbA QsZ Qayb Qo7 Qcc QhS Qc0.
Import Qej QaBz.
Import QAv.
Import Qfj QcP Qha QrS Qa0 Qa8 QaC QazN.
Import QaUk QgP QaB.
Import QJx QBf.
Import QHs Qcs.
Import Qa5o Qg0 QaVg.
Import QhI.
Import QuC QuK.
Import QDn QcX Qae Qk1.
Definition immediate_buffer:prog 64:=match immediate_suffix with DecCall _ _ _ _ (DecCall _ _ _ _ p)=>p|_=>panLang.Skip end.
Lemma immediate_buffer_allocated {F} (s t:state 64 F) hp n ret:
mapped s ->FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->w2n hp<=w2n heap_limit ->has_word s(strlit "nbytes")n ->
evaluate(immediate_suffix,s)=(Some(panSem.Return ret),t) ->
exists (x last:state 64 F),mapped x /\memory x=memory s /\globals x=globals s |+ (strlit "heap_ptr",ValWord(heap_next hp(n2w 32))) /\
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
assert(Map:mapped mid) by(exact(mapped_preserved _ _ _ _ Alloc (mapped_preserved _ _ _ _ Mark M):mapped mid)).
split;[exact Map|split;[exact(eq_trans Mm Mu)|split;[change(globals mid=globals s |+ (strlit "heap_ptr",ValWord(heap_next hp(n2w 32))));rewrite Gm;change(globals entry) with (globals u);rewrite Gu;reflexivity|]]].
repeat first[exact Tail|reflexivity|split|unfold has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact N|exact(N.le_trans _ _ _ (Fits Hcap) Top)].
Qed.
End QD1.

Module Qbp.
Import Base Classical.
Import string.
Import finite_map.
Import words.

Import mlstring.
Import panLang.
Import panSem panProps.
Import QN.
Open Scope N_scope.

Import Qag Qcc.
Fixpoint arithmetic_read_only allow (p:prog 64):=match p with
|Primitive _ _ _|panLang.Break|panLang.Continue=>true
|Call None f _|Call(Some(None,None))f _|Call(Some(Some(Local,_),None))f _=>allow f
|Call _ _ _=>false
|Seq p q|If _ p q=>arithmetic_read_only allow p && arithmetic_read_only allow q
|While _ p|Dec _ _ _ p=>arithmetic_read_only allow p
|DecCall _ _ f _ p=>allow f && arithmetic_read_only allow p
|_=>read_only allow p end.
Local Opaque guest_table evaluate.
Theorem arithmetic_read_only_sound {F} allow (env:@read_env F allow) p:
arithmetic_read_only allow p=true ->@preserves_data F p.
Proof.
induction p;cbn [arithmetic_read_only];try solve[apply(read_only_sound allow env)].
- intros Q st t r C E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E.
destruct(eval st e);[destruct(bool_decide _)|];try solve[injection E as <- <-;reflexivity].
destruct(evaluate(p,_)) as [o u] eqn:B;injection E as <- <-;exact(IHp Q (set_locals _ st) _ _ C B).
- intros _ st t r C E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E.
destruct(extra.OPT_MMAP _ _);[destruct(pan_primop _ _);[destruct(is_valid_value _ _ _ _)|]|];injection E as <- <-;reflexivity.
- intros Q st t r C E;apply Bool.andb_true_iff in Q as [A D];rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite fix_clock_evaluate in E.
destruct(evaluate(p1,st)) as [o u] eqn:B;pose proof(IHp1 A _ _ _ C B) as Mem.
destruct o;[injection E as <- <-;exact Mem|exact(eq_trans(IHp2 D _ _ _ (eq_trans(evaluate_code_invariant _ _ _ _ B) C) E) Mem)].
- intros Q st t r C E;apply Bool.andb_true_iff in Q as [A D];rewrite evaluate_eqn in E;cbn [evaluate_body] in E.
destruct(eval st e) as [[[w]| | ]|];try solve[injection E as <- <-;reflexivity].
destruct(negb _);[exact(IHp1 A _ _ _ C E)|exact(IHp2 D _ _ _ C E)].
- intro Q;apply while_preserves_data,IHp,Q.
- intros _ st t r C E;rewrite evaluate_eqn in E;injection E as <- <-;reflexivity.
- intros _ st t r C E;rewrite evaluate_eqn in E;injection E as <- <-;reflexivity.
- destruct o as [[[[kind key]|] [handler|]]|];try destruct kind;try solve[intros H;discriminate H].
all: intros A st t r C E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E;
destruct(extra.OPT_MMAP _ _) as [vs|];[|injection E as <- <-;reflexivity];
rewrite C in E;destruct(lookup_code _ _ _) as [[b [ls sh]]|] eqn:L;[|injection E as <- <-;reflexivity];
destruct(clock st=?0);[injection E as <- <-;reflexivity|];rewrite fix_clock_evaluate in E;
destruct(evaluate(b,_)) as [o u] eqn:B;pose proof(env _ A _ _ _ _ L (set_locals ls(dec_clock st)) _ _ C B) as Mem;
destruct o as [res|];[destruct res|];try solve[injection E as <- <-;exact Mem];
destruct(negb _) in E;try destruct(is_valid_value _ _ _ _) in E;injection E as <- <-;exact Mem.
- intros Q st t r C E;apply Bool.andb_true_iff in Q as [A D];rewrite evaluate_eqn in E;cbn [evaluate_body] in E.
destruct(extra.OPT_MMAP _ _) as [vs|];[|injection E as <- <-;reflexivity].
rewrite C in E;destruct(lookup_code _ _ _) as [[b [ls sh]]|] eqn:L;[|injection E as <- <-;reflexivity].
destruct(clock st=?0);[injection E as <- <-;reflexivity|];rewrite fix_clock_evaluate in E.
destruct(evaluate(b,_)) as [o u] eqn:B;pose proof(env _ A _ _ _ _ L (set_locals ls(dec_clock st)) _ _ C B) as Mem.
destruct o as [res|];[destruct res|];try solve[injection E as <- <-;exact Mem].
destruct(_ && _)%bool;[|injection E as <- <-;exact Mem];destruct(evaluate(p,_)) as [z y] eqn:Y;injection E as <- <-.
exact(eq_trans(IHp D (set_var m v(set_locals(locals st)u)) _ _ (eq_trans(evaluate_code_invariant _ _ _ _ B) C) Y) Mem).
Qed.
Fixpoint arithmetic_reader (fuel:nat) f:=match fuel with
|O=>false|S n=>match FLOOKUP guest_table f with Some(_, (p,_))=>arithmetic_read_only (arithmetic_reader n) p|None=>false end end.
Theorem arithmetic_reader_sound {F} fuel:@read_env F (arithmetic_reader fuel).
Proof.
induction fuel as [|n IH];intros f Q;[discriminate Q|];cbn [arithmetic_reader] in Q.
destruct(FLOOKUP guest_table f) as [[args [b rt]]|] eqn:D in Q;[|discriminate Q].
intros vs pc ls sh L;unfold lookup_code in L;rewrite D in L;destruct(_ && _)%bool in L;[injection L as <- _ _|discriminate L].
exact(arithmetic_read_only_sound _ IH b Q).
Qed.
End Qbp.

Module Qj7.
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
Import QT QN QU QaT Qaj Qat QgS Qau Qbn Qda Qdj QhS Qcs QY QbO.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qn7.
Import QlF QaM QcY.
Import QkI QaI QaC Qhz QoE Qfn QhX Qaq Qa6.
Import Qvx Qe5 QxS.
Import MessageFields QgP QZ QaB.
Import alignment.
Import QF2 Qi4.
Import Qag Qg8 QQ Qkc.
Import QbL Qhb QR0.
Import Qev Qe6 Qac QpP Qdm QbD.
Import QatI QN3 QOz Qee.
Import QaqL.
Import QaA6 QaAg Q09 QaA7 QjF.
Import QBY QeB QOB Qaq9 QbA QsZ Qayb Qo7 Qcc QhS Qc0.
Import Qej QaBz.
Import QAv.
Import Qfj QcP Qha QrS Qa0 QaC QazN.
Import QaUk QgP QaB.
Import QJx QBf.
Import QHs Qcs.
Import Qa5o Qg0 QaVg.
Import QhI.
Import QuC QuK.
Import QDn QcX Qae Qk1.
Import Qcg8 QD1 Qbp Qa8.
Definition immediate_push_end:prog 64:=match immediate_buffer with Seq _ (DecCall _ _ _ _ (Seq _ q))=>q|_=>panLang.Skip end.
Lemma release_mark_effect {F} (s t:state 64 F) mark:
code s=guest_table ->has_word s(strlit "mark")mark ->
evaluate(Call(Some(None,None))(strlit "heap_release")[Var Local(strlit "mark")],s)=(None,t) ->
locals t=locals s /\memory t=memory s /\globals t=globals s |+ (strlit "heap_ptr",ValWord mark).
Proof.
intros C Mk Run;rewrite evaluate_eqn in Run;cbn [evaluate_body extra.OPT_MMAP eval] in Run;rewrite Mk in Run;cbn [option.OPTION_BIND] in Run.
unfold lookup_code in Run;rewrite C,heap_release_entry in Run;destruct(_ && _)%bool in Run;[|discriminate Run].
destruct(clock s=?0) in Run;[discriminate Run|];rewrite fix_clock_evaluate,(evaluate_eqn(function_body guestFn_heap_release)) in Run.
cbn [function_body guestFn_heap_release body evaluate_body] in Run;rewrite fix_clock_evaluate,(evaluate_eqn(Assign _ _ _)) in Run;cbn [evaluate_body eval] in Run.
lazymatch type of Run with context[FLOOKUP ?ls (strlit "m")]=>change(FLOOKUP ls(strlit "m")) with (Some(ValWord mark)) in Run end.
cbn iota in Run;destruct(is_valid_value _ _ _ _) in Run;[|discriminate Run];rewrite(evaluate_eqn(panLang.Return _)) in Run;cbn [evaluate_body eval] in Run.
destruct(_<=?_) in Run;[|discriminate Run];destruct(negb _) in Run;[discriminate Run|injection Run as <-;auto].
Qed.
Lemma immediate_buffer_return {F} (s t:state 64 F) dst n mark ret:
mapped s ->has_word s(strlit "tmp")dst ->has_word s(strlit "nbytes")n ->has_word s(strlit "mark")mark ->w2n n<=32 ->
w2n dst+32<dimword 64 ->evaluate(immediate_buffer,s)=(Some(panSem.Return ret),t) ->
exists (x z:state 64 F),mapped x /\globals x=globals s |+ (strlit "heap_ptr",ValWord mark) /\unchanged_around_bytes s x (w2n dst)(w2n n) /\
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
exists x,z;split;[exact(mapped_preserved _ _ _ _ Release (mapped_preserved _ _ _ _ Decode (mapped_preserved _ _ _ _ Read M)):mapped x)|].
split;[rewrite Gx;change(globals entry) with (globals y);change(globals y=globals u) in Gy;rewrite Gy,Gu;reflexivity|split;[|auto]].
intros a H;rewrite Mx;change(memory y a=memory s a);rewrite Mem;exact(W a H).
Qed.
End Qj7.

Module QEB.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qay Qan QbX Qco QaS QeX QG Qao Qag.
Open Scope N_scope.
Import asm.
Import panLang.
Import Qck QgN Qaf QU.
Import QgH QaV QeQ Qcy QaL.
Import Qcv QkN Qcp Qa5.
Import QcU QaZ.
Import QaM QY QbD Qat Qa6 Qfe Qax Qae QgO Qag Qlq Qm3 Qaj QZ Qa8 QQ Qnb Qbh Qbn.
Import Parameters.
Import lemmas.
Import Qk7 Qdj Qda.
Import QaI Qh1 QcI QaC QcD QdX Qk0 Qjb QeZ.
Import QoL.
Import Qn3 Qbs.
Import Qj7 QcX Qes QhX Qem QaA QdS QaN QaW Qhn QbV.
Definition leaf_release_tail:=Seq(Call(Some(None,None))(strlit "heap_release")[loc "mark"])(panLang.Return(loc "r")).
Definition leads_to_release(p:prog 64):=match p with Seq(Call _ f _) (panLang.Return _)=>bool_decide(f=strlit "heap_release")|_=>false end.
Definition leaf_heap_body:=function_body guestFn_ws_account_leaf.
Definition leaf_mark_tail:=match leaf_heap_body with DecCall _ _ _ _ b=>b|_=>panLang.Skip end.
Example leaf_heap_mark_path:prefix_target leads_to_release [strlit "mark"] leaf_mark_tail=Some leaf_release_tail.
Proof. reflexivity. Qed.
Local Opaque guest_table guestAst evaluate leaf_mark_tail.
Definition heap_scope (tail:prog 64):=DecCall(strlit "mark") One(strlit "heap_mark")[]tail.
Definition heap_scope_exit (e:exp 64):=Seq(Call(Some(None,None))(strlit "heap_release")[loc "mark"])(panLang.Return e).
Lemma returned_empty_locals {F}(x v:state 64 F)e ret:evaluate(panLang.Return e,x)=(Some(panSem.Return ret),v) ->v=empty_locals x.
Proof. rewrite evaluate_eqn;cbn [evaluate_body];destruct(eval x e);[destruct(_<=?_)|];intro E;try discriminate E;injection E as _ <-;reflexivity. Qed.
Lemma scoped_heap_restored {F} tail result_expr(s t:state 64 F) hp ret:
prefix_target leads_to_release [strlit "mark"] tail=Some(heap_scope_exit result_expr) ->
code s=guest_table ->FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->evaluate(heap_scope tail,s)=(Some(panSem.Return ret),t) ->
FLOOKUP(globals t)(strlit "heap_ptr")=Some(ValWord hp).
Proof.
intros Capture C Hp E;unfold heap_scope in E.
destruct(returned_bind_state _ _ _ _ _ _ _ _ E) as(vs & p & ls & rt & mark & z & last & _ & L & B & Run & ->).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ C heap_mark_entry L) as ->.
destruct(encoding_return (set_locals ls(dec_clock s)) z (Var Global(strlit "heap_ptr")) hp mark Hp B) as(-> & ->).
lazymatch type of Run with evaluate(_,?st)=_=>set(en:=st) in * end.
assert(M:has_word en(strlit "mark")hp) by(unfold en,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(checked_prefix_path _ _ _ _ Capture _ _ _ _ _ (reached_root _ en) Run) as(u & v & Path & Site & Slots & End).
assert(Mu:has_word u(strlit "mark")hp) by(unfold has_word;rewrite(Slots _ (or_introl eq_refl));exact M).
destruct(caller_path_exit_memory _ _ _ _ _ Path _ _ End) as(last' & R & Data);rewrite Run in R;injection R as <-.
destruct(returning_sequence (Call(Some(None,None))(strlit "heap_release")[loc "mark"]) (panLang.Return result_expr) u v ret eq_refl End) as(x & Release & Exit).
destruct(release_mark_effect u x hp (path_code tail en C _ _ Site) Mu Release) as(_ & _ & G).
apply returned_empty_locals in Exit;subst v;pose proof(f_equal snd Data) as Gl;change(globals last=globals x) in Gl.
change(FLOOKUP(globals last)(strlit "heap_ptr")=Some(ValWord hp));rewrite Gl,G,FLOOKUP_UPDATE;reflexivity.
Qed.
Lemma account_leaf_restores_heap {F}(s t:state 64 F) hp ret:code s=guest_table ->
FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->evaluate(leaf_heap_body,s)=(Some(panSem.Return ret),t) ->
FLOOKUP(globals t)(strlit "heap_ptr")=Some(ValWord hp).
Proof. exact(scoped_heap_restored leaf_mark_tail (loc "r") s t hp ret leaf_heap_mark_path). Qed.
Definition address_heap_tail:=match function_body guestFn_compute_contract_address with DecCall _ _ _ _ q=>q|_=>panLang.Skip end.
Lemma address_heap_mark_path:prefix_target leads_to_release [strlit "mark"] address_heap_tail=Some(heap_scope_exit(Const(n2w 0))).
Proof. reflexivity. Qed.
End QEB.

Module Qw0.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qay Qan QbX Qco QaS QeX QG Qao Qag.
Open Scope N_scope.
Import asm.
Import panLang.
Import Qck QgN Qaf QU.
Import QgH QaV QeQ Qcy QaL.
Import Qcv QkN Qcp Qa5.
Import QcU QaZ.
Import QaM QY QbD Qat Qa6 Qfe Qax Qae QgO Qag Qlq Qm3 Qaj QZ Qa8 QQ Qnb Qbh Qbn.
Import Parameters.
Import lemmas.
Import Qk7 Qdj Qda.
Import QaI Qh1 QcI QaC QcD QdX Qk0 Qjb QeZ.
Import QoL.
Import Qn3 Qbs.
Import Qj7 QcX Qes QhX Qem QaA QdS QaN QaW Qhn QbV.
Import QaT QEB QgC Qy9 QiT QpF Qnt.
Definition floor_base f:=if decide(f=strlit "alloc") then true else if decide(f=strlit "ws_account_leaf") then true else enabled(checked_keys(strlit "heap_ptr"))f.
Lemma floor_base_sound {F} low:@credit_env(allocated_through low) F floor_base.
Proof.
intros f;unfold floor_base;destruct(decide _) as[->|_];[intro H;exact(allocator_heap_floor low (strlit "alloc") eq_refl)|].
destruct(decide _) as[->|_].
- intros _ vs p ls sh L s t val Map (hp & Hp & Range) E.
assert(Fn:FLOOKUP guest_table(strlit "ws_account_leaf")=Some([(strlit "addr",One)],(leaf_heap_body,Comb[One;One;One]))) by(vm_compute;reflexivity).
pose proof(mapped_body s _ _ _ _ _ _ _ _ (proj1 Map) Fn ltac:(rewrite(proj1 Map);exact L)) as ->.
exists hp;split;[exact(account_leaf_restores_heap (set_locals ls s) t hp val (proj1 Map) Hp E)|exact Range].
- intros Ok vs p ls sh L s t val Map (hp & Hp & Range) E;exists hp;split;[|exact Range].
rewrite(checked_keys_sound (strlit "heap_ptr") f Ok _ _ _ _ L (set_locals ls s) t _ (proj1 Map) E);exact Hp.
Qed.
Definition floor_read_names:=List.map strlit ["htab_new";"htab_find_leaf";"htab_first_diff";"memcpy";"htab_grow";"htab_new_node";"htab_new_internal";"htab_new_leaf";"memeq";"htab_set";"acct_new";"acct_empty";"htab_get";"record_pre_state_read";"memzero";"mpt_fail";"rlp_fail";"rlp_read_length";"rlp_item_header";"_rlp_validate_items_body";"scratch_mark";"rlp_validate_items";"rlp_item_total";"rlp_list_count";"rlp_item";"rlp_decode_fully";"rlp_item_total_unchecked";"rlp_list_to_slices"].
Definition floor_reads:=fold_left add_arena_routine floor_read_names floor_base.
Lemma floor_reads_sound {F} low:@credit_env(allocated_through low) F floor_reads.
Proof. exact(fold_property add_arena_routine (@credit_env(allocated_through low) F)
(@extend_credit_env(allocated_through low)(unrelated_heap_floor low)F) floor_read_names floor_base (floor_base_sound low)). Qed.
Example floor_decode_calls:floor_reads(strlit "rlp_decode_fully")=true /\arena_check floor_reads account_tail=true.
Proof. vm_compute;split;reflexivity. Qed.
Lemma floor_decode_account {F} low:@credit_call_effect(allocated_through low) F (strlit "decode_account_from_leaf").
Proof.
intros vs p ls sh L s t v M A E.
assert(D:FLOOKUP guest_table(strlit "decode_account_from_leaf")=Some([(strlit "p",One);(strlit "n",One);(strlit "acct_out",One)],(function_body guestFn_decode_account_from_leaf,One))) by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite D in L;destruct (_ && _)%bool;[injection L as <- <- <-|discriminate L].
destruct(returned_decl _ _ _ _ _ _ _ E) as(it & u & _ & R & ->).
destruct(returned_decl _ _ _ _ _ _ _ R) as(err & z & _ & T & ->).
lazymatch type of T with evaluate(_,?entry)=_ =>
destruct(after_caught_rlp_code 20 (strlit "it") (strlit "rlp_decode_fully") _ account_tail entry z v (proj1 M) T)
as(args & pc & lc & rt & item & out & _ & found & call & tail);
pose proof(floor_reads_sound low (strlit "rlp_decode_fully") (proj1 floor_decode_calls) _ _ _ _ found (dec_clock entry) out item M A call) as Kept end.
lazymatch type of tail with evaluate(_,?entry)=_=>exact(credit_check_sound _ (unrelated_heap_floor low) _ (floor_reads_sound low) account_tail (proj2 floor_decode_calls) entry z _ (mapped_preserved _ _ _ _ call M) Kept tail Logic.I) end.
Qed.
Definition with_floor_decoder f:=if decide(f=strlit "decode_account_from_leaf")then true else floor_reads f.
Lemma with_floor_decoder_sound {F} low:@credit_env(allocated_through low) F with_floor_decoder.
Proof. intros f;unfold with_floor_decoder;destruct(decide _) as[->|_];[intros _;apply floor_decode_account|apply floor_reads_sound]. Qed.
Definition tx_heap_names:=List.map strlit ["heap_mark";"keccak_f1600";"keccak_absorb_block";"keccak256";"key_to_nibbles";"trie_walk";"trie_lookup";"ws_get_account_optional";"get_pre_state_account_optional";"get_account_optional";"get_account";"rlp_be_len";"rlp_put_be";"rlp_write_header";"rlp_encode_bytes";"rlp_encode_list_header";"rlp_encode_word";"rlp_header_len";"rlp_list_header_len";"compute_contract_address"].
Definition other_tx_heap_env:=fold_left add_arena_routine tx_heap_names with_floor_decoder.
Lemma other_tx_heap_env_sound {F} low:@credit_env(allocated_through low) F other_tx_heap_env.
Proof. exact(fold_property add_arena_routine (@credit_env(allocated_through low) F)
(@extend_credit_env(allocated_through low)(unrelated_heap_floor low)F) tx_heap_names with_floor_decoder (with_floor_decoder_sound low)). Qed.

Definition tx_heap_env f:=if decide(f=strlit "compute_contract_address")then true else other_tx_heap_env f.
Lemma tx_heap_env_sound {F} low:@credit_env(allocated_through low) F tx_heap_env.
Proof.
intros f;unfold tx_heap_env;destruct(decide _) as[->|_];[|apply other_tx_heap_env_sound].
intros _ vs p ls sh L s t val Map(hp & Hp & Range) E.
assert(Fn:FLOOKUP guest_table(strlit "compute_contract_address")=Some([(strlit "addr",One);(strlit "nonce",One);(strlit "out",One)],(heap_scope address_heap_tail,One))) by(vm_compute;reflexivity).
pose proof(mapped_body s _ _ _ _ _ _ _ _ (proj1 Map) Fn ltac:(rewrite(proj1 Map);exact L)) as ->.
exists hp;split;[exact(scoped_heap_restored _ _ (set_locals ls s) t hp val address_heap_mark_path (proj1 Map) Hp E)|exact Range].
Qed.
End Qw0.

Module Qbq.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qay Qan QbX Qco QaS QeX QG Qao Qag.
Open Scope N_scope.
Import asm.
Import panLang.
Import Qck QgN Qaj Qaf QU.
Import QgH QaV QeQ Qbn Qcy QaL Qag.
Import Qbm.
Import QaZ QaM.
Fixpoint slot_route (key:mlstring) ds (p:prog 64):bool:=match ds,p with
|[],_=>true|seq_second::rest,Seq a b=>framed key a &&slot_route key rest b
|declaration_tail::rest,Dec k _ _ b|binding_tail::rest,DecCall k _ _ _ b=>negb(bool_decide(key=k)) &&slot_route key rest b
|_,_=>false end.
Lemma installed_binding_edge {F} rest mark key sh f args b target (s u:state 64 F):
unique_route(binding_tail::rest)mark(DecCall key sh f args b)target ->code s=guest_table ->
child_run(DecCall key sh f args b)s b u ->
exists body ls rt val z,QJ.entry_call s f args body ls rt /\evaluate(body,set_locals ls(dec_clock s))=(Some(panSem.Return val),z) /\
u=set_var key val(set_locals(locals s)z).
Proof.
intros (((Decl & _) & _) & Tail) C Edge;inversion Edge;subst.
- match goal with E:QJ.entry_call _ _ _ _ _ _ |- _=>
pose proof(marked_call_origin (path_mark rest mark) no_origin Decl _ _ _ _ _ _ C E (unique_mark _ _ _ _ Tail)) as Bad;discriminate Bad end.
- eauto 9.
Qed.
Lemma child_code {F} p(s:state 64 F)b u:code s=guest_table ->child_run p s b u ->code u=guest_table.
Proof. intros C Edge;exact(path_code p s C _ _ (reached_child p s p s b u(reached_root _ _)Edge)). Qed.
Local Opaque guest_table guestAst evaluate.
Lemma slot_update_unequal (key name:mlstring) (v0:panSem.v 64) tab:negb(bool_decide(key=name))=true ->FLOOKUP(tab |+ (name,v0))key=FLOOKUP tab key.
Proof. rewrite FLOOKUP_UPDATE;destruct(decide(name=key));[subst;rewrite bool_decide_eq_true_2 by reflexivity;discriminate|reflexivity]. Qed.
Theorem lexical_slot {F} ds mark p goal key(s t:state 64 F):unique_route ds mark p goal ->
slot_route key ds p=true ->code s=guest_table ->follows_route ds p s goal t ->
FLOOKUP(locals t) key=FLOOKUP(locals s)key.
Proof.
revert p s;induction ds as[|d rest IH];intros p s Unique Frame C Path.
- destruct Path as(_ & <-);reflexivity.
- destruct Path as(b & u & Child & Edge & Steps).
assert(Tail:unique_route rest mark b goal) by(cbn [unique_route] in Unique;rewrite Child in Unique;exact(proj2 Unique)).
assert(Cu:code u=guest_table) by(exact(child_code _ _ _ _ C Edge)).
destruct d,p;try discriminate Frame;injection Child as <-;apply andb_true_iff in Frame as(Safe & Next);
rewrite(IH _ _ Tail Next Cu Steps).
+ inversion Edge;subst;[reflexivity|];eapply(framed_sound _ _ Safe);[eassumption|exact Logic.I].
+ inversion Edge;subst;cbn [set_var set_locals locals];apply slot_update_unequal;exact Safe.
+ destruct(installed_binding_edge _ _ _ _ _ _ _ _ _ _ Unique C Edge) as(pc & ls & rt & val & z & _ & _ & ->).
cbn [set_var set_locals locals];apply slot_update_unequal;exact Safe.
Qed.
End Qbq.

Module Qdz.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qay Qan QbX Qco QaS QeX QG Qao Qag.
Open Scope N_scope.
Import asm.
Import panLang.
Import Qck QgN Qaj Qaf QU.
Import QgH QaV QeQ Qbn Qcy QaL Qag.
Import Qbm.
Import QaZ QaM.
Import Qbq Qb7.
Fixpoint spine_check ds (origin stop:prog 64->bool)(p:prog 64):bool:=match ds,p with
|[],_=>stop p
|seq_second::rest,Seq a b=>negb(stop p)&&negb(path_mark rest origin a)&&spine_check rest origin stop b
|declaration_tail::rest,Dec _ _ _ b|binding_tail::rest,DecCall _ _ _ _ b=>negb(stop p)&&spine_check rest origin stop b
|_,_=>false end.
Local Opaque guest_table guestAst evaluate.
Theorem lexical_prefix {F} ds origin stop p goal(s t:state 64 F):unique_route ds origin p goal ->
spine_check ds origin stop p=true ->code s=guest_table ->follows_route ds p s goal t ->caller_path stop goal t p s.
Proof.
revert p s;induction ds as[|d rest IH];intros p s U Check C Path.
- destruct Path as[<- <-];apply at_mark;exact Check.
- destruct Path as(b & u & D & Edge & Tail).
assert(Next:unique_route rest origin b goal) by(cbn [unique_route] in U;rewrite D in U;exact(proj2 U)).
assert(Cu:code u=guest_table) by exact(child_code _ _ _ _ C Edge).
destruct d,p;try discriminate Check;injection D as <-;cbn [spine_check] in Check;repeat rewrite andb_true_iff in Check.
+ destruct Check as((Off & Other) & Ok);apply negb_true_iff in Off,Other.
inversion Edge;subst;[pose proof(unique_mark _ _ _ _ Next);congruence|].
eapply after_seq;[exact Off|eassumption|eapply IH;eassumption].
+ destruct Check as(Off & Ok);apply negb_true_iff in Off;inversion Edge;subst.
eapply after_dec;[exact Off|eassumption|reflexivity|eapply IH;eassumption].
+ destruct Check as(Off & Ok);apply negb_true_iff in Off;destruct U as(((Decl & _) & _) & _);inversion Edge;subst.
* match goal with E:QJ.entry_call _ _ _ _ _ _ |- _=>pose proof(marked_call_origin (path_mark rest origin) no_origin Decl _ _ _ _ _ _ C E (unique_mark _ _ _ _ Next)) as Bad;discriminate Bad end.
* eapply after_bind;first [exact Off|eassumption|reflexivity|eapply IH;eassumption].
Qed.
End Qdz.

Module QFR.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qay Qan QbX Qco QaS QeX QG Qao Qag.
Open Scope N_scope.
Import asm.
Import panLang.
Import Qck QgN Qaf QU.
Import QgH QaV QeQ Qcy QaL.
Import Qcv QkN Qcp Qa5.
Import QcU QaZ.
Import QaM QY QbD Qat Qa6 Qfe Qax Qae QgO Qag Qlq Qm3 Qaj QZ Qa8 QQ Qnb Qbh Qbn.
Import Parameters.
Import lemmas.
Import Qk7 Qdj Qda.
Import QaI Qh1 QcI QaC QcD QdX Qk0 Qjb QeZ.
Import QoL.
Import Qn3.
Import Qj7 QcX Qes QhX Qem QaA QdS QaN QaW Qhn QbV.
Import QaT QEB QgC Qy9 QiT QpF Qnt.
Import Qbu Qb7 QGd Qbs Qw0 QDm QvY Qdz Qbq.
Definition tx_fields:=match transaction_constructor with DecCall _ _ _ _ q=>q|_=>panLang.Skip end.
Definition tx_fields_steps:=spine_route transaction_route_mark tx_fields.
Definition tx_before_message:=before_mark process_message_binding tx_fields.
Definition tx_setup_arenas:=add_marked_routine (fold_left add_arena_routine (floor_read_names++tx_heap_names) runtime_effects) (strlit "compute_contract_address").
Lemma tx_setup_arenas_sound {F}:@arena_env F tx_setup_arenas.
Proof. apply extend_marked_env;exact(fold_arena_env _ _ (@runtime_effects_sound F)). Qed.
Example priced_heap_prefix:
arena_check tx_setup_arenas tx_before_message=true /\arena_check tx_heap_env tx_before_message=true /\
spine_check tx_fields_steps transaction_route_mark process_message_binding tx_fields=true /\slot_route(strlit "m")tx_fields_steps tx_fields=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma tx_fields_unique:unique_route tx_fields_steps transaction_route_mark tx_fields invoke_message.
Proof. exact(proj2 transaction_constructor_route). Qed.
End QFR.

Module QFa.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qay Qan QbX Qco QaS QeX QG Qao Qag.
Open Scope N_scope.
Import asm.
Import panLang.
Import Qck QgN Qaf QU.
Import QgH QaV QeQ Qcy QaL.
Import Qcv QkN Qcp Qa5.
Import QcU QaZ.
Import QaM QY QbD Qat Qa6 Qfe Qax Qae QgO Qag Qlq Qm3 Qaj QZ Qa8 QQ Qnb Qbh Qbn.
Import Parameters.
Import lemmas.
Import Qk7 Qdj QhX Qda.
Import QaI Qh1 QcI QaC QcD QdX Qk0 Qjb QeZ.
Import QoL.
Import Qn3 Qbs QFR.






Lemma allocated_operand_frame {F}(s t:state 64 F) msg:memory_globals t=memory_globals s ->allocated_operand s msg ->allocated_operand t msg.
Proof.
intros E(hp & fp & sp & Ptr & Ord & End & Gas);unfold memory_globals in E;injection E as M G.
exists hp,fp,sp;split;[unfold arena_pointers;rewrite G;exact Ptr|split;[exact Ord|split;[exact End|unfold cell_nat,gas_cell in *;rewrite M;exact Gas]]].
Qed.
Local Opaque guest_table route_body process_body system_route invoke_message create_route.
End QFa.

Module QEt.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QU Qaj QaC QaI QaB QbQ QaT QfG Qci QgZ Qa6 QY.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qat Qau Qa5 Qcy.
Import Qkk Qih.
Import Qgb QSw QnC QaM.
Import QSF Qao Qag Qcc.
Import Qbh QuB Qem Qaa QaL QQ QaS QJ Qer.
Local Opaque message_wrapper route_site frame_results evaluate guest_table guestAst.
Import QwJ QbL Qcs.
Definition collision_guard:=match create_branch with DecCall _ _ _ _ (Seq(If g _ _) _)=>g|_=>Const(n2w 0) end.
Definition creation_call:prog 64:=Call(Some(Some(Local,strlit "frame"),None))(strlit "process_create_message")[Var Local(strlit "msg")].
Definition deploy_arguments:=[panLang.Load One(increment(strlit "msg")(n2w 32))].
Example creation_shape:create_branch=DecCall(strlit "dep")One(strlit "account_deployable") deploy_arguments
(Seq(If collision_guard collision_stores Skip)creation_call).
Proof. reflexivity. Qed.
Local Opaque collision_guard creation_call collision_stores.
End QEt.

Module QF3.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qay Qan QbX Qco QaS QeX QG Qao Qag.
Open Scope N_scope.
Import asm.
Import panLang.
Import Qck QgN Qaf QU.
Import QgH QaV QeQ Qcy QaL.
Import Qcv QkN Qcp Qa5.
Import QcU QaZ.
Import QaM QY QbD Qat Qa6 Qfe Qax Qae QgO Qag Qlq Qm3 Qaj QZ Qa8 QQ Qnb Qbh Qbn.
Import Parameters.
Import lemmas.
Import Qk7 Qdj Qda.
Import QaI Qh1 QcI QaC QcD QdX Qk0 Qjb QeZ.
Import QoL.
Import Qn3.
Import Qj7 QcX Qes QhX Qem QaA QdS QaN QaW Qhn QbV.
Import QaT QEB QgC Qy9 QiT QpF Qnt.
Import Qbu Qb7 QGd Qbs Qw0 QDm QvY Qdz Qbq.
Import QFR QFa Qfe QbH Qbo QEt QwJ Qkf Qcv.
Definition create_setup_names:=List.map strlit ["ws_storage_root_of";"ws_account_has_storage";"account_has_storage";"account_deployable";"htab_item";"trap_with";"alloc";"htab_del";"jdel";"sk_make";"destroy_storage";"mark_account_created";"acct_copy";"u256_is_zero";"acct_is_empty";"jset";"set_account";"destroy_account";"modify_state_commit";"increment_nonce";"state_snapshot"].
Definition create_arena_env:=fold_left add_arena_routine create_setup_names tx_setup_arenas.
Lemma create_arena_sound {F}:@arena_env F create_arena_env.
Proof. exact(fold_arena_env _ _ (@tx_setup_arenas_sound F)). Qed.
Definition before_child:=before_mark selects_child creation_body.
Example child_prefix_plan:spine_check to_child selects_child selects_child creation_body=true /\
slot_route(strlit "msg")to_child creation_body=true /\arena_check create_arena_env before_child=true /\checked_writes before_child=true /\
create_arena_env(strlit "account_deployable")=true.
Proof. vm_compute;repeat split;reflexivity. Qed.


Local Opaque guest_table guestAst evaluate before_child creation_body create_route.
End QF3.

Module QbI.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qay Qan QbX Qco QaS QeX QG Qao Qag.
Open Scope N_scope.
Import asm.
Import panLang.
Import Qck QgN Qaf QU.
Import QgH QaV QeQ Qcy QaL.
Import Qcv QkN Qcp Qa5.
Import QcU QaZ.
Import QaM QY QbD Qat Qa6 Qfe Qax Qae QgO Qag Qlq Qm3 Qaj QZ Qa8 QQ Qnb Qbh Qbn.
Import Parameters.
Import lemmas.
Import Qk7 Qdj Qda.
Import QaI Qh1 QcI QaC QcD QdX Qk0 Qjb QeZ.
Import QoL.
Import Qn3.
Import Qj7 QcX Qes QhX Qem QaA QdS QaN QaW Qhn QbV.
Import QaT QEB QgC Qy9 QiT QpF Qnt.
Import Qbu Qb7 QGd Qbs Qw0 QDm QvY Qdz Qbq.
Import QFR QFa Qfe QbH Qbo QEt QwJ Qkf Qcv.
Import QF3 Qaa.
Lemma route_reaches {F} ds p(s:state 64 F) q t:follows_route ds p s q t ->reached p s q t.
Proof.
revert p s;induction ds as[|d rest IH];intros p s R;[destruct R as[<- <-];apply reached_root|].
destruct R as(b & u & _ & Edge & Tail);eapply reached_trans;[eapply reached_child;[apply reached_root|exact Edge]|exact(IH _ _ Tail)].
Qed.
Lemma collision_fallthrough {F}(s t:state 64 F):evaluate(If collision_guard collision_stores panLang.Skip,s)=(None,t) ->t=s.
Proof.
rewrite evaluate_eqn;cbn [evaluate_body];destruct(eval s collision_guard) as[[[w]| | ]|];try discriminate.
destruct(negb _);[intro E;exact(False_rect _ (return_never_normal collision_stores eq_refl s t E))|rewrite evaluate_eqn;intro E;injection E;auto].
Qed.
Definition deploy_cont:=Seq(If collision_guard collision_stores panLang.Skip)creation_call.
Lemma deployable_edge_checked:unique_route[binding_tail;seq_second](selects_frame(strlit "process_create_message"))create_branch creation_call.
Proof. exact(proj2(proj2(proj2(proj2(proj2(proj2 create_route_checked)))))). Qed.


Local Opaque guest_table guestAst evaluate route_body creation_call route_site.
End QbI.

Module QGo.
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
Import QT QU QN Qat QaF QaO QqM Qj2 Qgy QQ QdG Qm4 Qft QY Qaj.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qad QfZ QZ Qae QaC QaI QaT Qau Qaj QaB QN QT Qfj Qkl Qa6 Qba Qa0 Qaq QcP Qha Qa8.
Import Qji QgZ Qj2 QcS Qi1.

Import QjP Qpu.
Import Qdw Qdt.
Import Qhf.
Lemma free_arm_result {F} (s t:state 64 F) tab free ret :
has_word s (strlit "t") tab -> has_word s (strlit "f") free ->
evaluate(free_arm,s)=(Some(panSem.Return ret),t) ->
ret=ValWord free /\ forall addr,addr<>(tab+n2w 72)%w -> memory t addr=memory s addr.
Proof.
intros T Fv E;destruct(returned_decl _ _ _ _ _ _ _ E) as (nodes & u & _ & Run & ->).
destruct(returned_decl _ _ _ _ _ _ _ Run) as (nf & v & Read & Writes & ->).
destruct(read_one_scalar _ _ _ Read) as (x & ->).
lazymatch type of Writes with evaluate(_,?st)=_=>set (entry:=st) in * end.
assert (Te:has_word entry (strlit "t") tab /\ has_word entry (strlit "f") free).
{ unfold entry,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto. }
destruct Te as (Te & Fe).
assert (N:eval entry (Var Local(strlit "nf"))=Some(Val x)) by (unfold entry;cbn [eval set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(return_after_store _ _ _ _ _ _ Writes) as (z & Put & End).
pose proof(store_scalar_other _ _ _ _ _ _ (increment_eval _ _ _ (n2w 72) Te) N Put) as Other.
destruct(store_keeps_bindings _ _ _ _ Put) as [L _].
rewrite evaluate_eqn in End;cbn [evaluate_body eval] in End;rewrite L,Fe in End;destruct(_<=?_) in End;[injection End as <- <-|discriminate End].
split;[reflexivity|exact Other].
Qed.
Lemma allocate_free_node_result {F} (s t:state 64 F) tab free ret :
has_word s (strlit "t") tab -> memaddrs s (tab+n2w 72)%w -> gas_cell s tab 72=panSem.Word free ->
free<>n2w 0 -> evaluate(function_body guestFn_htab_new_node,s)=(Some(panSem.Return ret),t) ->
ret=ValWord free /\ forall addr,addr<>(tab+n2w 72)%w -> memory t addr=memory s addr.
Proof.
intros T Dom Cell Nonzero Run;rewrite new_node_shape in Run.
destruct(returned_decl _ _ _ _ _ _ _ Run) as (w & last & Read & Body & ->).
rewrite (header_read_at _ _ _ _ T Dom Cell) in Read;injection Read as <-.
set (one:=set_var (strlit "f") (ValWord free) s) in *.
assert (Fv:has_word one (strlit "f") free) by apply bind_same.
assert (G:eval one free_node_test=Some(ValWord(n2w 1))).
{ cbn [free_node_test eval];rewrite Fv;cbn [ValWord word_cmp].
destruct(bool_decide (free=n2w 0)) eqn:Zero;[apply bool_decide_spec in Zero;contradiction|reflexivity]. }
rewrite evaluate_eqn in Body;cbn [evaluate_body] in Body;rewrite fix_clock_evaluate,(evaluate_eqn (If _ _ _)) in Body;cbn [evaluate_body] in Body;rewrite G in Body.
destruct(evaluate(free_arm,one)) as [[r|] endst] eqn:E;[injection Body as -> <-|exact(False_ind _ (free_arm_exits _ _ E))].
eapply (free_arm_result one endst tab free ret);[apply bind_other;[discriminate|exact T]|exact Fv|exact E].
Qed.
End QGo.

Module QCe.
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
Import QT QU QN Qat QaF QaO QqM Qj2 Qgy QQ QdG Qm4 Qft QY Qaj.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qad QfZ QZ Qae QaC QaI QaT Qau Qaj QaB QN QT Qfj Qkl Qa6 Qba Qa0 Qaq QcP Qha Qa8.
Import Qji QgZ Qj2 QcS Qi1.
Import Qhf.
Import QjP Qpu.
Import Qdw Qdt.
Import QaD QqK.
Import QlB Qsy.
Lemma grow_call_arrays {F} (s t:state 64 F) tab heap cap stride:
code s=guest_table -> has_word s (strlit "t") tab -> growth_header s tab heap cap stride ->
w2n tab+88<=w2n heap -> w2n heap<=w2n heap_limit -> growth_fits cap stride -> allocated_growth_fits cap stride ->
evaluate(grow_call,s)=(None,t) -> relocated_arrays t tab heap cap stride /\ gas_cell t tab 24=gas_cell s tab 24.
Proof.
intros C T (Hp & D & Cap & Ds & S) Low Lim Fit Large E;unfold grow_call in E.
rewrite evaluate_eqn in E;cbn [evaluate_body extra.OPT_MMAP eval] in E;rewrite T in E;cbn [option.OPTION_BIND Basics.compose] in E.
assert (Fn:FLOOKUP guest_table (strlit "htab_grow")=Some([(strlit "t",One)],(function_body guestFn_htab_grow,One))) by (vm_compute;reflexivity).
unfold lookup_code in E;rewrite C,Fn in E;destruct (_ && _)%bool in E;try discriminate E.
destruct (clock s=?0) in E;try discriminate E;rewrite fix_clock_evaluate in E.
lazymatch type of E with context[evaluate(_,?st)]=>set (entry:=st) in * end.
destruct (evaluate(function_body guestFn_htab_grow,entry)) as [[r|] u] eqn:R;[destruct r|];try discriminate E.
destruct (negb _) in E;try discriminate E;injection E as <-.
exact(grow_relocated_arrays entry u tab heap cap stride _ C ltac:(reflexivity) Hp Low Lim D Cap Ds S Fit Large R).
Qed.
Import QcE.
Import QGo.
End QCe.

Module QFy.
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
Import QT QaT QN Qaj QU QY Qdw QaD Qad QaB Qft.
Open Scope N_scope.
Local Opaque evaluate.


Fixpoint initialize_node (fields:list (N*bool)) : prog 64 :=
match fields with
| [] => panLang.Return (Var Local(strlit "n"))
| (off,use_bit)::rest =>
Seq (Store (node_field_address (strlit "n") (n2w off))
(if use_bit then Var Local(strlit "bit") else panLang.Const(n2w 0))) (initialize_node rest)
end.

Definition internal_fields : list (N*bool) := [(0,false);(8,false);(16,false);(24,true)].



Lemma initialize_node_header {F} fields (s t:state 64 F) tab nodes order cap idx bit ret :
forallb (fun f => fst f <? 32) fields=true ->
array_ranges tab nodes order cap -> w2n idx<=cap ->
has_word s (strlit "nodes") nodes -> has_word s (strlit "n") idx -> has_word s (strlit "bit") bit ->
evaluate(initialize_node fields,s)=(Some(panSem.Return ret),t) ->
ret=ValWord idx /\ memaddrs t=memaddrs s /\ forall off,off<88 -> gas_cell t tab off=gas_cell s tab off.
Proof.
revert s;induction fields as [|[off use_bit] rest IH];intros s Checked R Id Nodes Ix Bit Run.
- cbn [initialize_node] in Run;rewrite evaluate_eqn in Run;cbn [evaluate_body eval] in Run;
rewrite Ix in Run;destruct (_<=?_) in Run;[injection Run as <- <-;auto|discriminate Run].
- cbn [forallb fst] in Checked;apply andb_true_iff in Checked as [Small Checked];apply N.ltb_lt in Small.
cbn [initialize_node] in Run;destruct(return_after_store _ _ _ _ _ _ Run) as (u & Write & Tail).
assert (Off:w2n(n2w off:word 64)<32) by (rewrite w2n_n2w,N.mod_small;[exact Small|change (off<18446744073709551616);lia]).
assert (Fr:header_frame s u tab).
{ destruct use_bit.
- exact (leaf_node_header_store s u tab nodes order idx cap _ (Var Local(strlit "bit")) (panSem.Word bit) R Id Off Nodes Ix Bit Write).
- exact (leaf_node_header_store s u tab nodes order idx cap _ (panLang.Const(n2w 0)) (panSem.Word(n2w 0)) R Id Off Nodes Ix eq_refl Write). }
destruct Fr as (L & D & Header).
destruct (IH u Checked R Id ltac:(unfold has_word;rewrite L;exact Nodes)
ltac:(unfold has_word;rewrite L;exact Ix) ltac:(unfold has_word;rewrite L;exact Bit) Tail) as (Val & Dt & H).
split;[exact Val|split;[congruence|intros j B;rewrite H,Header by exact B;reflexivity]].
Qed.

Definition internal_after_alloc := match function_body guestFn_htab_new_internal with
| DecCall _ _ _ _ p => p | _ => panLang.Skip end.

Theorem internal_after_alloc_header {F} (s t:state 64 F) tab nodes order cap idx bit ret :
array_ranges tab nodes order cap -> w2n idx<=cap -> eval s (table_arg 40)=Some(ValWord nodes) ->
has_word s (strlit "n") idx -> has_word s (strlit "bit") bit ->
evaluate(internal_after_alloc,s)=(Some(panSem.Return ret),t) ->
ret=ValWord idx /\ memaddrs t=memaddrs s /\ forall off,off<88 -> gas_cell t tab off=gas_cell s tab off.
Proof.
intros R I Nodes Ix Bit Run.
change (evaluate(Dec (strlit "nodes") One (table_arg 40) (initialize_node internal_fields),s)=(Some(panSem.Return ret),t)) in Run.
destruct(returned_decl _ _ _ _ _ _ _ Run) as (v & u & Read & Body & ->).
rewrite Nodes in Read;injection Read as <-.
eapply (initialize_node_header internal_fields (set_var (strlit "nodes") (ValWord nodes) s) u tab nodes order cap idx bit ret eq_refl R I);[| | |exact Body].
all:unfold has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;auto.
Qed.
End QFy.

Module Q0J.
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
Import QT QU QN Qat QaF QaO QqM Qj2 Qgy QQ QdG Qm4 Qft QY Qaj.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qad QfZ QZ Qae QaC QaI QaT Qau Qaj QaB QN QT Qfj Qkl Qa6 Qba Qa0 Qaq QcP Qha Qa8.
Import Qji QgZ Qj2 QcS Qi1.
Import Qhf.
Import QjP Qpu.
Import Qdw Qdt.
Import QaD QqK.
Import QlB Qsy.
Import QcE QCe QFy.
Import Qa1 QgB.
Section ReturnsLocal.
Context {F:Type} (key:decname).
Definition returns_local p:=forall (s t:state 64 F) w ret,has_word s key w ->
evaluate(p,s)=(Some(panSem.Return ret),t) -> ret=ValWord w.
Lemma return_local : returns_local (panLang.Return (Var Local key)).
Proof.
intros s t w ret I Run;rewrite evaluate_eqn in Run;cbn [evaluate_body eval] in Run;rewrite I in Run;
destruct (_<=?_) in Run;[now injection Run|discriminate Run].
Qed.
Lemma declare_return_local k sh e p : k<>key -> returns_local p -> returns_local (Dec k sh e p).
Proof.
intros Other Tail s t w ret I Run;destruct(returned_decl _ _ _ _ _ _ _ Run) as (v & u & _ & E & _).
eapply (Tail (set_var k v s) u);[apply bind_other;[congruence|exact I]|exact E].
Qed.
Lemma store_return_local a e p : returns_local p -> returns_local (Seq (Store a e) p).
Proof.
intros Tail s t w ret I Run;destruct(return_after_store _ _ _ _ _ _ Run) as (u & Put & E).
eapply (Tail u t);[unfold has_word;rewrite (proj1(store_keeps_bindings _ _ _ _ Put));exact I|exact E].
Qed.
Lemma discard_return_local f args p : returns_local p -> returns_local (Seq (Call (Some(None,None)) f args) p).
Proof.
intros Tail s t w ret I Run.
destruct (seq_return_after _ _ _ _ _ (frame_statement_exit (Call (Some(None,None)) f args) eq_refl) Run) as (u & C & E).
eapply (Tail u t);[unfold has_word;rewrite (discard_call_locals _ _ _ _ C);exact I|exact E].
Qed.
End ReturnsLocal.
Lemma leaf_after_node_returns_index {F}: @returns_local F (strlit "n") leaf_after_node.
Proof.
let p:=eval cbv [leaf_after_node leaf_copy copy_call leaf_after_copy function_body guestFn_htab_new_leaf panLang.body] in leaf_after_node in change (@returns_local F (strlit "n") p).
repeat first [apply declare_return_local;[discriminate|] |apply store_return_local|apply discard_return_local|apply return_local].
Qed.
End Q0J.

Module Q2G.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qda QaB QT QN QU Qaj Qdj Qaq Qac QaT Qat Qhx Qft QaM.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Import QkD QgB QY QaC Qcs.
Import asm.
Import QGc QoE QaI Qhz.
Import QGF Qgu.
Import Qdw.
Import Qba.
Import QH6.
Import QDu QQ QcG QbB QaF QaO QfG.
Import QuX QJ QGX.
Import QFy.
Fixpoint initialized_word (fields:list(N*bool))(nodes idx bit cell:word 64)(old:word_lab 64):word_lab 64:=
match fields with []=>old |(off,use_bit)::tl=>
initialized_word tl nodes idx bit cell
(if decide(cell=node_field_word nodes idx(n2w off)) then Word(if use_bit then bit else n2w 0) else old) end.
Theorem initialize_node_contents {F} fields (s t:state 64 F) nodes idx bit ret:
has_word s(strlit "nodes")nodes ->has_word s(strlit "n")idx ->has_word s(strlit "bit")bit ->
evaluate(initialize_node fields,s)=(Some(panSem.Return ret),t) ->
ret=ValWord idx /\forall cell,memory t cell=initialized_word fields nodes idx bit cell(memory s cell).
Proof.
revert s;induction fields as [|[off use_bit] tl IH];intros s Nodes Id Bit Run.
- cbn [initialize_node] in Run;rewrite evaluate_eqn in Run;cbn [evaluate_body eval] in Run;rewrite Id in Run;destruct(_<=?_) in Run;[injection Run as <- <-;auto|discriminate Run].
- cbn [initialize_node] in Run;destruct(return_after_store _ _ _ _ _ _ Run) as (u & Put & Body).
pose proof(proj1(store_keeps_bindings _ _ _ _ Put)) as Lu.
assert(V:eval s(if use_bit then Var Local(strlit "bit") else panLang.Const(n2w 0))=Some(ValWord(if use_bit then bit else n2w 0))) by(destruct use_bit;[exact Bit|reflexivity]).
destruct(stored_word _ _ _ _ _ _ (node_field_eval s _ _ _ (n2w off) Nodes Id) V Put) as (_ & Written & Other).
destruct(IH u ltac:(unfold has_word;rewrite Lu;exact Nodes) ltac:(unfold has_word;rewrite Lu;exact Id) ltac:(unfold has_word;rewrite Lu;exact Bit) Body) as (Result & Mem).
split;[exact Result|intros cell;rewrite Mem;cbn [initialized_word];destruct(decide _) as [->|D];[rewrite Written|rewrite Other by exact D];reflexivity].
Qed.
Lemma node_offsets_diff nodes idx a b:a<32 ->b<32 ->a<>b ->
node_field_word nodes idx(n2w a)<>node_field_word nodes idx(n2w b).
Proof.
intros A B Diff Eq;unfold node_field_word in Eq;apply (proj1 (WORD_EQ_ADD_LCANCEL _ _ _)) in Eq;apply (proj1 (WORD_EQ_ADD_LCANCEL _ _ _)) in Eq.
apply(f_equal w2n) in Eq;rewrite !w2n_n2w in Eq;change(dimword 64) with 18446744073709551616 in Eq;rewrite !N.mod_small in Eq by lia;contradiction.
Qed.
Lemma checked_internal_field nodes idx bit old off:
off=0 \/off=8 \/off=16 \/off=24 ->
initialized_word internal_fields nodes idx bit (node_field_word nodes idx(n2w off)) old=Word(if off=?24 then bit else n2w 0).
Proof.
intros [O|[O|[O|O]]];subst off;cbn [initialized_word internal_fields];
repeat match goal with |-context[decide(?a = ?b)]=>let E:=fresh "Eq" in destruct(decide(a=b)) as [E|E];
first[reflexivity|contradiction|exfalso;eapply node_offsets_diff in E;[exact E|lia|lia|lia]|idtac] end;reflexivity.
Qed.
End Q2G.

Module Qrc.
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
Import QT QU QN Qat QaF QaO QqM Qj2 Qgy QQ QdG Qm4 Qft QY Qaj.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qad QfZ QZ Qae QaC QaI QaT Qau Qaj QaB QN QT Qfj Qkl Qa6 Qba Qa0 Qaq QcP Qha Qa8.
Import Qji QgZ Qj2 QcS Qi1.
Import Qhf.
Import QjP Qpu.
Import Qdw Qdt.
Import QaD QqK.
Import QlB Qsy.
Import QgB.

Definition link_indices := map strlit ["ni";"nl";"n";"p"].
Definition link_bindings {F} (s:state 64 F) tab nodes cap :=
has_word s (strlit "t") tab /\ has_word s (strlit "nodes") nodes /\
forall k,List.In k link_indices -> exists i,has_word s k i /\ w2n i<=cap.

Lemma header_outside_nodes tab nodes cap i off field :
nodes_separate tab nodes cap -> w2n i<=cap -> w2n off<32 -> field<88 ->
(tab+n2w field)%w<>node_field_word nodes i off.
Proof.
intros (T & N & D) I O Hfield Eq;apply (f_equal w2n) in Eq;rewrite (bounded_node_field _ _ _ _ N I O) in Eq.
unfold word_add in Eq;rewrite !w2n_n2w in Eq;change (dimword 64) with 18446744073709551616 in *;
repeat rewrite N.mod_small in Eq by lia;lia.
Qed.
Section LinkEffects.
Variable field:N.
Hypothesis inside:field<88.
Hypothesis keep:field<>56.
Context {F:Type} (tab nodes:word 64) (cap:N) (layout:nodes_separate tab nodes cap).
Definition link_effect (p:prog 64) := forall (s t:state 64 F) r,
link_bindings s tab nodes cap -> evaluate(p,s)=(r,t) ->
(r=None \/ exists v,r=Some(panSem.Return v)) ->
gas_cell t tab field=gas_cell s tab field /\ (r=None -> locals t=locals s).

Lemma link_seq p q : link_effect p -> link_effect q -> link_effect (Seq p q).
Proof.
intros P Q s t r B Run Ok;rewrite evaluate_eqn in Run;cbn [evaluate_body] in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(p,s)) as [[result|] u] eqn:E.
- injection Run as <- <-;exact (P _ _ _ B E Ok).
- destruct(P _ _ _ B E (or_introl eq_refl)) as [Cell L];specialize(L eq_refl).
assert (Bu:link_bindings u tab nodes cap) by (unfold link_bindings,has_word in *;rewrite L;exact B).
destruct(Q _ _ _ Bu Run Ok) as [Cell' L'];split;[congruence|intros H;rewrite (L' H);exact L].
Qed.
Lemma link_if g p q : link_effect p -> link_effect q -> link_effect (If g p q).
Proof.
intros P Q s t r B Run Ok;rewrite evaluate_eqn in Run;cbn [evaluate_body] in Run.
destruct (eval s g) as [[[w]| | ]|];try solve [injection Run as <- <-;split;[reflexivity|discriminate]].
destruct (negb _);[eapply P|eapply Q];eassumption.
Qed.
Lemma link_return e : link_effect (panLang.Return e).
Proof.
intros s t r B Run Ok;rewrite evaluate_eqn in Run;cbn [evaluate_body] in Run.
destruct (eval s e);[destruct (_<=?_)|];injection Run as <- <-;split;[reflexivity|discriminate|reflexivity|discriminate|reflexivity|discriminate].
Qed.
Lemma link_node_write key off val :
List.In key link_indices -> List.In val link_indices -> w2n off<32 ->
link_effect (Store (node_field_address key off) (Var Local val)).
Proof.
intros Key Val Off s t r [Tab [Base B]] Run Ok.
destruct(B _ Key) as (i & I & Bound);destruct(B _ Val) as (w & W & _).
destruct Ok as [->|(v & ->)].
- split;[|intros _;exact(proj1(store_keeps_bindings _ _ _ _ Run))].
unfold gas_cell;eapply (store_scalar_other s t _ (Var Local val) _ (panSem.Word w));[exact(node_field_eval s key nodes i off Base I)|exact W|exact Run|].
pose proof(header_outside_nodes _ _ _ _ _ _ layout Bound Off inside);congruence.
- rewrite evaluate_eqn in Run;cbn [evaluate_body] in Run;rewrite (node_field_eval _ _ _ _ _ Base I) in Run;cbn [eval] in Run;rewrite W in Run;
cbn [ValWord flatten mem_stores] in Run;unfold mem_store in Run;destruct(classical_dec _) in Run;discriminate Run.
Qed.
Lemma link_root_write : link_effect (Store (QU.increment (strlit "t") (n2w 56)) (Var Local(strlit "ni"))).
Proof.
intros s t r [T [Base B]] Run Ok;destruct(B (strlit "ni") ltac:(cbn;auto)) as (w & W & _).
destruct Ok as [->|(v & ->)].
- split;[|intros _;exact(proj1(store_keeps_bindings _ _ _ _ Run))].
unfold gas_cell;eapply (store_scalar_other s t _ (Var Local(strlit "ni")) _ (panSem.Word w));
[exact(increment_eval s _ tab (n2w 56) T)|exact W|exact Run|].
intro E;apply offset_equal in E;[congruence|change (dimword 64) with 18446744073709551616;lia|change (dimword 64) with 18446744073709551616;lia].
- rewrite evaluate_eqn in Run;cbn [evaluate_body] in Run;rewrite (increment_eval s _ tab (n2w 56) T) in Run;cbn [eval] in Run;rewrite W in Run;
cbn [ValWord flatten mem_stores] in Run;unfold mem_store in Run;destruct(classical_dec _) in Run;discriminate Run.
Qed.
Definition relink_fields := match insertion_relink with Seq _ p=>p|_=>panLang.Skip end.
Lemma relink_fields_checked : link_effect relink_fields.
Proof.
let p:=eval cbv [relink_fields insertion_relink insertion_internal insertion_allocations site function_body guestFn_htab_set panLang.body] in relink_fields in change (link_effect p).
repeat first [apply link_seq |apply link_if |apply link_return |exact link_root_write |
lazymatch goal with |- link_effect (Store (Op Add [ _ ;Panop Mul [Var Local ?k;_];panLang.Const ?o]) (Var Local ?v)) =>
exact(link_node_write k o v ltac:(cbn;intuition) ltac:(cbn;intuition) ltac:(reflexivity)) end].
Qed.
End LinkEffects.

Theorem relink_table_field {F} (s t:state 64 F) tab nodes order cap pos field ret :
field<88 -> field<>56 ->
array_ranges tab nodes order cap -> has_word s (strlit "t") tab ->
eval s (table_arg 40)=Some(ValWord nodes) -> leaf_table_slot s tab field pos ->
(forall k,List.In k link_indices -> exists i,has_word s k i /\ w2n i<=cap) ->
evaluate(insertion_relink,s)=(Some(panSem.Return ret),t) -> leaf_table_slot t tab field pos.
Proof.
intros Inside Keep [Low [Room Limit]] T Read [D P] Ind Run.
change (evaluate(Seq (Assign Local(strlit "nodes") (table_arg 40)) relink_fields,s)=(Some(panSem.Return ret),t)) in Run.
rewrite evaluate_eqn in Run;cbn [evaluate_body] in Run;rewrite fix_clock_evaluate,(evaluate_eqn (Assign _ _ _)) in Run;
cbn [evaluate_body] in Run;rewrite Read in Run;destruct (is_valid_value _ _ _ _) in Run;try discriminate Run.
lazymatch type of Run with evaluate(_,?u)=_=>set (mid:=u) in * end.
assert (B:link_bindings mid tab nodes cap).
{ split;[apply bind_other;[discriminate|exact T]|split;[apply bind_same|]].
intros k InK;destruct (Ind k InK) as (i & I & Bound);exists i;split;[|exact Bound].
apply bind_other;[intro Eq;subst k;cbn in InK;intuition discriminate|exact I]. }
assert (Sep:nodes_separate tab nodes cap) by (unfold nodes_separate;pose proof(w2n_lt order);split;[lia|split;[lia|auto]]).
destruct(relink_fields_checked field Inside Keep tab nodes cap Sep mid t _ B Run (or_intror (ex_intro _ ret eq_refl))) as [Same _].
split;[rewrite (proj1(evaluate_invariants _ _ _ _ Run));exact D|rewrite Same;exact P].
Qed.
End Qrc.

Module QbxD.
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
Import QT QU QN Qat QaF QaO QqM Qj2 Qgy QQ QdG Qm4 Qft QY Qaj.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qad QfZ QZ Qae QaC QaI QaT Qau Qaj QaB QN QT Qfj Qkl Qa6 Qba Qa0 Qaq QcP Qha Qa8.
Import Qji QgZ Qj2 QcS Qi1.
Import Qhf.
Import QjP Qpu.
Import Qdw Qdt.
Import QaD QqK.
Import QlB Qsy.
Import QcE QCe QFy.
Import Qa1 QgB.
Import Q0J QfX.
Import Q2G Qrc.
Theorem leaf_mark_footprint {F} (s t:state 64 F) tab nodes idx bytes pos order ret :
has_word s (strlit "t") tab -> has_word s (strlit "nodes") nodes -> has_word s (strlit "n") idx ->
has_word s (strlit "klen") bytes -> has_word s (strlit "pos") pos ->
memaddrs s (tab+n2w 48)%w -> gas_cell s tab 48=panSem.Word order ->
let tag:=node_field_word nodes idx (n2w 24) in let ordinal:=order_slot order pos in
(tab+n2w 48)%w<>tag -> tag<>ordinal -> tag<>(tab+n2w 24)%w -> ordinal<>(tab+n2w 24)%w ->
evaluate(leaf_mark_code,s)=(Some(panSem.Return ret),t) ->
forall q,q<>tag ->q<>ordinal ->q<>(tab+n2w 24)%w ->memory t q=memory s q.
Proof.
intros T B I K P Dom Old tag ordinal Sep0 Sep1 Sep2 Sep3 E;rewrite leaf_mark_shape in E.
destruct (return_after_store _ _ _ _ _ _ E) as (u & Mark & Tail).
assert (Bits:eval s key_bit_count=Some(ValWord(bytes*n2w 8)%w)) by (cbn [key_bit_count eval extra.OPT_MMAP];rewrite K;reflexivity).
destruct (stored_word _ _ _ _ _ _ (node_field_eval s _ _ _ (n2w 24) B I) Bits Mark) as (Mapped & Tag & Other).
destruct (store_keeps_bindings _ _ _ _ Mark) as (Lu & _).
pose proof (proj1(evaluate_invariants _ _ _ _ Mark)) as Du.
assert (Tab:has_word u (strlit "t") tab) by (unfold has_word;rewrite Lu;exact T).
assert (Ord:eval u (table_arg 48)=Some(ValWord order)).
{ apply (header_read_at _ _ _ _ Tab);[rewrite Du;exact Dom|unfold gas_cell;rewrite Other by exact Sep0;exact Old]. }
assert (Pu:has_word u (strlit "pos") pos) by (unfold has_word;rewrite Lu;exact P).
assert (Iu:has_word u (strlit "n") idx) by (unfold has_word;rewrite Lu;exact I).
destruct (return_after_store _ _ _ _ _ _ Tail) as (v & Index & Tail2).
destruct (stored_word _ _ _ (Var Local(strlit "n")) _ _ (order_address_eval _ _ _ Ord Pu) Iu Index) as (_ & At & NotAt).
destruct (store_keeps_bindings _ _ _ _ Index) as (Lv & _).
assert (Tv:has_word v (strlit "t") tab) by (unfold has_word;rewrite Lv;exact Tab).
assert (Pv:has_word v (strlit "pos") pos) by (unfold has_word;rewrite Lv;exact Pu).
destruct (return_after_store _ _ _ _ _ _ Tail2) as (z & Count & End).
destruct (stored_word _ _ _ _ _ _ (increment_eval v _ _ (n2w 24) Tv) (increment_eval v _ _ (n2w 1) Pv) Count) as (_ & New & NotCount).
destruct (store_keeps_bindings _ _ _ _ Count) as (Lz & _).
rewrite evaluate_eqn in End;cbn [evaluate_body eval] in End;rewrite Lz,Lv,Lu,I in End;destruct (_<=?_) in End;[injection End as <- <-|discriminate End].
intros q A B' C;change(memory z q=memory s q);rewrite NotCount,NotAt,Other by assumption;reflexivity.
Qed.
Lemma marked_position_survives {F} (s t:state 64 F) tab nodes idx bytes pos order cap ret:
array_ranges tab nodes order cap ->w2n idx<=cap ->w2n pos<=cap ->
has_word s(strlit "t")tab ->has_word s(strlit "nodes")nodes ->has_word s(strlit "n")idx ->
has_word s(strlit "klen")bytes ->has_word s(strlit "pos")pos ->leaf_table_slot s tab 48 order ->
node_link s nodes idx 16 pos -> evaluate(leaf_mark_code,s)=(Some(panSem.Return ret),t) ->
node_link t nodes idx 16 pos.
Proof.
intros R Ix P T B I K LP [D O] Pos Run.
destruct(leaf_allocation_separation _ _ _ _ _ _ R Ix P) as (A & B' & C & E & _).
pose proof(leaf_mark_footprint s t tab nodes idx bytes pos order ret T B I K LP D O A B' C E Run) as Mem.
unfold node_link;rewrite Mem;[exact Pos|apply node_offsets_diff;[reflexivity|reflexivity|discriminate]| |].
- destruct R as (Low & NR & OR);change(w2n heap_limit) with 2952790016 in OR.
intro Eq;apply(f_equal w2n) in Eq;rewrite (bounded_node_field nodes idx (n2w 16) cap ltac:(change(dimword 64) with 18446744073709551616;lia) Ix ltac:(reflexivity)) in Eq.
unfold order_slot,word_add,word_mul in Eq;rewrite !w2n_n2w in Eq;change(w2n(n2w 8:word 64)) with 8 in Eq;change(w2n(n2w 16:word 64)) with 16 in Eq;change(dimword 64) with 18446744073709551616 in *;repeat rewrite N.mod_small in Eq by lia;lia.
- intro Eq;apply (count_outside_nodes tab nodes cap idx (n2w 16));[destruct R as (Lo & NR & OR);unfold nodes_separate;pose proof(w2n_lt order);split;[lia|split;[lia|auto]]|exact Ix|reflexivity|symmetry;exact Eq].
Qed.
End QbxD.

Module QIQ.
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
Import QT QU QN Qat QaF QaO QqM Qj2 Qgy QQ QdG Qm4 Qft QY Qaj.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qad QfZ QZ Qae QaC QaI QaT Qau Qaj QaB QN QT Qfj Qkl Qa6 Qba Qa0 Qaq QcP Qha Qa8.
Import Qji QgZ Qj2 QcS Qi1.
Import Qhf.
Import QjP Qpu.
Import Qdw Qdt.
Import QaD QqK.
Import QlB Qsy.
Import QcE QCe QFy.
Import Qa1 QgB.
Import Q0J QfX QbxD.
Theorem leaf_copy_final_fields {F} (s t:state 64 F) tab nodes idx bytes value pos order cap ret:
array_ranges tab nodes order cap -> w2n idx<=cap -> w2n pos<=cap ->
has_word s (strlit "t") tab -> has_word s (strlit "n") idx -> has_word s (strlit "klen") bytes ->
FLOOKUP (locals s) (strlit "value")=Some(Val value) ->
leaf_table_slot s tab 40 nodes -> leaf_table_slot s tab 24 pos -> leaf_table_slot s tab 48 order ->
evaluate(leaf_after_copy,s)=(Some(panSem.Return ret),t) ->
valid_field t nodes idx 24 (bytes*n2w 8)%w /\ memory t (order_slot order pos)=panSem.Word idx /\ node_link t nodes idx 16 pos.
Proof.
intros Layout Ix Bound T I K V (Dn & Mn) Count Ord Run.
destruct (returned_decl _ _ _ _ _ _ _ Run) as (v & last & Read & Body & ->).
change (eval s (table_arg 40)=Some v) in Read;rewrite (header_read_at _ _ _ _ T Dn Mn) in Read;injection Read as <-.
set (one:=set_var (strlit "nodes") (ValWord nodes) s) in *.
assert (B:has_word one (strlit "nodes") nodes) by apply bind_same.
assert (I1:has_word one (strlit "n") idx) by (apply bind_other;[discriminate|exact I]).
destruct (return_after_store _ _ _ _ _ _ Body) as (u & S0 & Tail).
pose proof (leaf_node_header_store one u tab nodes order idx cap (n2w 0) (Const(n2w 0)) _ Layout Ix ltac:(reflexivity) B I1 eq_refl S0) as F0.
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
assert(Fields:ret=ValWord idx /\ valid_field fin nodes idx 24 (bytes*n2w 8)%w /\
memory fin (order_slot order pos)=panSem.Word idx /\ gas_cell fin tab 24=panSem.Word(pos+n2w 1)%w).
{ eapply (marked_leaf_in_arrays endst fin tab nodes idx bytes pos order cap ret Layout Ix Bound);try exact Mark;
try exact(proj1 OrdE);try exact(proj2 OrdE);unfold has_word;rewrite Le;
first [exact Bp|exact Ip|exact P|apply bind_other;[discriminate|first [exact Tz|unfold has_word;rewrite Lz,Lu;apply bind_other;[discriminate|exact K]]]]. }
split;[exact(proj1(proj2 Fields))|split;[exact(proj1(proj2(proj2 Fields)))|]].
change(node_link fin nodes idx 16 pos).
eapply(marked_position_survives endst fin tab nodes idx bytes pos order cap ret Layout Ix Bound);try exact Mark;try exact OrdE.
all:try (unfold has_word;rewrite Le;first [exact Bp|exact Ip|exact P|apply bind_other;[discriminate|first [exact Tz|unfold has_word;rewrite Lz,Lu;apply bind_other;[discriminate|exact K]]]]).
exact(proj1(proj2(stored_word pre endst _ (Var Local(strlit "pos")) _ _ (node_field_eval pre _ _ _ (n2w 16) Bp Ip) P S16))).
Qed.
Theorem constructed_leaf_fields {F} (s t:state 64 F) tab idx size stride keys nodes order pos cap value ret:
code s=guest_table -> has_word s (strlit "t") tab -> has_word s (strlit "n") idx ->
FLOOKUP (locals s) (strlit "value")=Some(Val value) ->
leaf_array_layout s tab idx size stride keys nodes order pos cap ->
evaluate(leaf_after_node,s)=(Some(panSem.Return ret),t) ->
valid_field t nodes idx 24 ((n2w size)*n2w 8)%w /\ memory t (order_slot order pos)=panSem.Word idx /\ node_link t nodes idx 16 pos.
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
exact (leaf_copy_final_fields u fin tab nodes idx (n2w size) value pos order cap ret Ranges Ix Bound
ltac:(unfold has_word;rewrite Lu;exact T2) ltac:(unfold has_word;rewrite Lu;exact I2) ltac:(unfold has_word;rewrite Lu;exact K2) Vu
(Slots 40 _ ltac:(lia) Nodes) (Slots 24 _ ltac:(lia) Count) (Slots 48 _ ltac:(lia) Ord) Stores).
Qed.
Import QGo QcS.
End QIQ.

Module Q1w.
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
Import QT QU QN Qat QaF QaO QqM Qj2 Qgy QQ QdG Qm4 Qft QY Qaj.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qad QfZ QZ Qae QaC QaI QaT Qau Qaj QaB QN QT Qfj Qkl Qa6 Qba Qa0 Qaq QcP Qha Qa8.
Import Qji QgZ Qj2 QcS Qi1.
Import Qhf.
Import QjP Qpu.
Import Qdw Qdt.
Import QaD QqK.
Import QlB Qsy.
Import QcE QCe QFy.

Definition heap_node_limit:N:=(w2n heap_limit-88)/40-1.
Example reflected_heap_node_limit:heap_node_limit=73819747.
Proof. vm_compute;reflexivity. Qed.
Lemma table_array_capacity tab nodes order cap:array_ranges tab nodes order cap ->cap<=heap_node_limit.
Proof.
intros (Header & Nodes & Order);change(w2n order+(cap+1)*8<=2952790016) in Order;rewrite reflected_heap_node_limit;lia.
Qed.
End Q1w.

Module QJo.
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
Import QT QU QN Qat QaF QaO QqM Qj2 Qgy QQ QdG Qm4 Qft QY Qaj.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qad QfZ QZ Qae QaC QaI QaT Qau Qaj QaB QN QT Qfj Qkl Qa6 Qba Qa0 Qaq QcP Qha Qa8.
Import Qji QgZ Qj2 QcS Qi1.
Import Qhf.
Import QjP Qpu.
Import Qdw Qdt.
Import QaD QqK.
Import QlB Qsy.
Import QcE QCe QFy.
Import Qa1 QgB.
Import Q0J QfX.
Import QIQ Q1w.
Definition singleton_table {F} (t:state 64 F) tab pos size cap (idx:word 64) :=
exists nodes order capacity,cap<=capacity /\ capacity<=heap_node_limit /\ w2n idx<=capacity /\
array_ranges tab nodes order capacity /\ leaf_table_slot t tab 24 (pos+n2w 1)%w /\
leaf_table_slot t tab 40 nodes /\ leaf_table_slot t tab 48 order /\ leaf_table_slot t tab 56 idx /\
memory t (order_slot order pos)=panSem.Word idx /\
ordered_nodes t nodes (n2w(size*8)) (fun i=>i=idx) (fun _=>n2w(size*8)).

Lemma publish_allocated_leaf {F} (s t:state 64 F) tab idx nodes order pos size cap capacity ret:
cap<=capacity -> array_ranges tab nodes order capacity -> w2n idx<=capacity -> w2n pos<=capacity ->
has_word s (strlit "t") tab -> has_word s (strlit "nl") idx ->
leaf_table_slot s tab 24 (pos+n2w 1)%w -> leaf_table_slot s tab 40 nodes -> leaf_table_slot s tab 48 order ->
valid_field s nodes idx 24 (n2w(size*8)) -> memory s (order_slot order pos)=panSem.Word idx ->
evaluate(publish_leaf,s)=(Some(panSem.Return ret),t) -> singleton_table t tab pos size cap idx.
Proof.
intros Mon R Bound P T I Count Nodes Ord Tag Entry Run.
pose proof (leaf_allocation_separation _ _ _ _ _ _ R Bound P) as (_ & _ & _ & _ & Apart).
pose proof (publish_singleton _ _ _ _ _ _ _ T I Tag Apart Run) as (_ & Root & Tree).
destruct(return_after_store _ _ _ _ _ _ Run) as (u & Put & End).
destruct(stored_word _ _ _ (Var Local(strlit "nl")) _ _ (increment_eval _ _ _ (n2w 56) T) I Put) as (Valid & _ & Other).
rewrite evaluate_eqn in End;cbn [evaluate_body eval] in End;destruct(_<=?_) in End;[injection End as _ <-|discriminate End].
pose proof(proj1(evaluate_invariants _ _ _ _ Put)) as Dom.
assert(Keep:forall off val,off<56 -> leaf_table_slot s tab off val ->leaf_table_slot u tab off val).
{ intros off val Small [D Cell];split;[rewrite Dom;exact D|unfold gas_cell;rewrite Other;[exact Cell|]].
intro Eq;apply offset_equal in Eq;[lia|change(dimword 64) with 18446744073709551616;lia|reflexivity]. }
exists nodes,order,capacity;split;[exact Mon|split;[exact(table_array_capacity _ _ _ _ R)|split;[exact Bound|split;[exact R|]]]].
split;[exact(Keep 24 _ ltac:(reflexivity) Count)|split;[exact(Keep 40 _ ltac:(reflexivity) Nodes)|split;[exact(Keep 48 _ ltac:(reflexivity) Ord)|]]].
split;[split;[change(memaddrs u (tab+n2w 56)%w);rewrite Dom;exact Valid|exact Root]|split;[|exact Tree]].
change(memory u (order_slot order pos)=panSem.Word idx);rewrite Other;[exact Entry|];intro Eq;apply (f_equal w2n) in Eq.
destruct R as (Lo & NodeRoom & OrderRoom);change(w2n heap_limit) with 2952790016 in OrderRoom.
unfold order_slot,word_add,word_mul in Eq;rewrite !w2n_n2w in Eq;
change(w2n(n2w 8:word 64)) with 8 in Eq;
change(dimword 64) with 18446744073709551616 in *;repeat rewrite N.mod_small in Eq by lia;lia.
Qed.
End QJo.

Module QbFk.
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
Import QT QU Qaj Qft Qdw Qba QfX Qkl QaC QaI QY.
Open Scope N_scope.
Import QfZ Qae Qat QaB QN Qa6 Qdt.
Local Opaque evaluate guest_table.
Import Qad.
Lemma heap_bind_exact_next {F} k e q (s t:state 64 F) p bytes ret:
code s=guest_table -> heap_ptr_at s p -> w2n p<=w2n heap_limit -> eval s e=Some(ValWord bytes) ->
evaluate(DecCall k One (strlit "alloc") [e] q,s)=(Some(panSem.Return ret),t) ->
exists (entry final:state 64 F) next,next=heap_next p bytes /\locals entry=locals s |+ (k,ValWord p) /\ memory entry=memory s /\
code entry=guest_table /\ heap_ptr_at entry next /\ w2n p+w2n bytes<=w2n next /\ w2n next<=w2n heap_limit /\
evaluate(q,entry)=(Some(panSem.Return ret),final) /\ memory final=memory t.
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
End QbFk.

Module Qb7G.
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
Import QT QU Qaj Qft Qdw Qba QfX Qkl QaC QaI QY.
Open Scope N_scope.
Import QfZ Qae Qat QaB QN Qa6 Qdt.
Local Opaque evaluate guest_table.
Import Qad.
Fixpoint header_stores (fs:list (N*exp 64)) (q:prog 64):=match fs with
| []=>q | (off,e)::tail=>Seq(write_field off e)(header_stores tail q) end.
Fixpoint header_values {F} (s:state 64 F) (fs:list (N*exp 64)) (ws:field_writes):Prop:=
match fs,ws with
| [],[]=>True
| (off,e)::tail,(j,w)::rest=>off=j /\ (forall u:state 64 F,locals u=locals s -> eval u e=Some(ValWord w)) /\ header_values s tail rest
| _,_=>False end.
Import Qp5 QbFk.
End Qb7G.

Module Qtm.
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
Import QT QU Qaj Qft Qdw Qba QfX Qkl QaC QaI QY.
Open Scope N_scope.
Import QfZ Qae Qat QaB QN Qa6 Qdt.
Local Opaque evaluate guest_table.
Import Qad.
Import Qp5 QgZ QaT.
Import Qb7G QbFk.
Definition table_stride (len:word 64):=word_and (len+(n2w 7+n2w 0))%w (n2w 0-n2w 8)%w.
Definition initial_node_array tab len (raw:word 64):=heap_next(heap_next tab (n2w 88))(n2w(N.max 2 (w2n raw)+1)*table_stride len)%w.
End Qtm.

Module QJB.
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
Import QT QU Qaj Qft Qdw Qba QfX Qkl QaC QaI QY.
Open Scope N_scope.
Import QfZ Qae Qat QaB QN Qa6 Qdt.
Local Opaque evaluate guest_table.
Import Qad.
Import Qp5 QgZ QaT.
Import Qb7G QbFk.
Import Qtm.
Theorem initialized_stride_field {F} (s t:state 64 F) tab keys len stride raw cap ret:
code s=guest_table -> heap_ptr_at s keys -> w2n tab+88<=w2n keys -> w2n keys<=w2n heap_limit ->
has_word s (strlit "t") tab -> has_word s (strlit "key_len") len -> has_word s (strlit "stride") stride ->
has_word s (strlit "cap") raw -> has_word s (strlit "ncap") (n2w cap) -> (cap+1)*32<dimword 64 ->
evaluate(init_table_fields,s)=(Some(panSem.Return ret),t) -> gas_cell t tab 8=panSem.Word stride.
Proof.
intros C Hp HFit Fit T L S R K Small Run.
assert (Values:Qp5.header_values s basic_fields (basic_words len stride raw)).
{ unfold basic_fields,basic_words;cbn [Qp5.header_values];repeat split;intros u Lu;cbn [eval];rewrite ?Lu;assumption || reflexivity. }
destruct (header_stores_run s tab _ _ _ Values s t ret eq_refl T Run) as (u & Lu & Gu & Cu & Init & KeyRun).
assert (bytes:eval u key_array_size=Some(ValWord((n2w(cap+1))*stride)%w)).
{ cbn [key_array_size eval extra.OPT_MMAP];rewrite Lu,K,S;change (Some(ValWord(((n2w cap:word 64)+(n2w 1+n2w 0))*stride)%w)=Some(ValWord(n2w(cap+1)*stride)%w));rewrite (proj1 WORD_ADD_0),word_add_n2w;reflexivity. }
assert (Hu:heap_ptr_at u keys) by (unfold heap_ptr_at;rewrite Gu;exact Hp).
destruct (heap_bind_range _ _ _ _ _ _ _ _ (eq_trans Cu C) Hu Fit bytes KeyRun)
as (v & last & nodes & Lv & Mv & Cv & Nv & KeyRoom & NodeFit & Stores & End).
assert (Tv:has_word v (strlit "t") tab /\ has_word v (strlit "keys") keys /\ has_word v (strlit "ncap") (n2w cap)).
{ unfold has_word;rewrite Lv,!FLOOKUP_UPDATE,Lu;auto. }
destruct Tv as (Tv & Key & Kv);destruct (return_after_store _ _ _ _ _ _ Stores) as (z & Put & Tail).
destruct (stored_word _ _ _ (Var Local(strlit "keys")) _ _ (increment_eval v _ _ (n2w 32) Tv) Key Put) as (_ & KeySlot & Old).
destruct (store_keeps_bindings _ _ _ _ Put) as (Lz & Gz).
assert (Tz:has_word z (strlit "t") tab) by (unfold has_word;rewrite Lz;exact Tv).
assert (Kz:has_word z (strlit "ncap") (n2w cap)) by (unfold has_word;rewrite Lz;exact Kv).
assert (Nz:heap_ptr_at z nodes) by (unfold heap_ptr_at;rewrite Gz;exact Nv).
destruct (allocate_arrays_result z last tab nodes cap ret (eq_trans (evaluate_code_invariant _ _ _ _ Put) Cv) Tz Kz Nz ltac:(lia) NodeFit Small Tail)
as (order & -> & Ranges & No & Or & Root & Next & Free & Capacity & Lower).
unfold gas_cell in *;rewrite <-End,Lower by reflexivity;rewrite Old,Mv,Init,read_written_offset;try reflexivity;try solve [repeat constructor];
intro Eq;apply offset_equal in Eq;try reflexivity;discriminate.
Qed.
Theorem constructor_stride_field {F} (s t:state 64 F) tab len raw ret :
code s=guest_table -> heap_ptr_at s tab -> w2n tab<=w2n heap_limit ->
has_word s (strlit "key_len") len -> has_word s (strlit "cap") raw ->
(N.max 2 (w2n raw)+1)*32<dimword 64 ->
evaluate(function_body guestFn_htab_new,s)=(Some(panSem.Return ret),t) ->
gas_cell t tab 8=Word(table_stride len).
Proof.
intros C Hp Fit Key Cap Small E.
destruct (heap_bind_exact_next _ (Const(n2w 88)) _ _ _ _ (n2w 88) _ C Hp Fit eq_refl E)
as (entry & final & keys & Exact & L & M & Cu & Hu & Room & Limit & Tail & End).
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
assert (Result:gas_cell z tab 8=Word(table_stride len)).
{ destruct (N.ltb_spec (w2n raw) 2) as [Low|High] in Guard.
- cbn [negb] in Guard.
rewrite (evaluate_eqn (Assign _ _ _)) in Guard;cbn [evaluate_body eval] in Guard.
lazymatch type of Guard with context [is_valid_value ?x ?y ?z ?w]=>destruct (is_valid_value x y z w) in Guard end;try discriminate Guard.
eapply (initialized_stride_field _ _ tab keys len (table_stride len) raw (N.max 2 (w2n raw)));try exact Guard;try exact Small;try exact Hu;try exact Cu;try assumption;
unfold before,has_word;cbn [set_kvar set_var set_locals locals];rewrite !FLOOKUP_UPDATE,?L,?FLOOKUP_UPDATE;
try reflexivity;try assumption;rewrite N.max_l by lia;reflexivity.
- rewrite (evaluate_eqn panLang.Skip) in Guard.
eapply (initialized_stride_field before _ tab keys len (table_stride len) raw (N.max 2 (w2n raw)));try exact Guard;try exact Small;try exact Hu;try exact Cu;try assumption;
unfold before,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE,?L,?FLOOKUP_UPDATE;
try reflexivity;try assumption;rewrite N.max_r by lia;rewrite n2w_w2n;reflexivity. }
unfold gas_cell in *;rewrite <-End;exact Result.
Qed.
End QJB.

Module Qfq.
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
Import QT QU QN Qat QaF QaO QqM Qj2 Qgy QQ QdG Qm4 Qft QY Qaj.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qad QfZ QZ Qae QaC QaI QaT Qau Qaj QaB QN QT Qfj Qkl Qa6 Qba Qa0 Qaq Qha Qa8.
Import Qji QgZ Qj2 QcS Qi1.
Import Qhf.
Import QjP Qpu.
Import Qdw Qdt.
Import QaD QqK.
Import QlB Qsy.
Import QcE.
Import QGo.
Import QCe QpA QcP Qcf QkD Qac.
Import QJo QIQ QJv Qp5 QJB Qtm QFe.
Import Parameters.
Theorem fresh_insert_layout {F} (s:state 64 F) tab size stride cap :
mapped s -> sourceBase<=w2n tab -> w2n tab mod 8=0 ->
fresh_heap_table s tab (n2w size) cap -> gas_cell s tab 8=panSem.Word(n2w stride) ->
size<=stride -> (cap+1)*stride<dimword 64 -> cap+1<dimword 64 ->
exists keys nodes order,insertion_table_layout s tab keys nodes order (n2w 0) size stride cap /\
node_header s tab (n2w 0) (n2w 1) cap stride /\root_known_empty s tab.
Proof.
intros [_ Dom] Low Al (ns & ord & R & Len & Count & Nodes & Ord & Root & Next & Free & Cap & ks & st & Str & Keys & KL & KR) S Width Fit Small.
rewrite S in Str;injection Str as <-.
assert (StrideSmall:stride<dimword 64) by nia.
unfold word_mul in KR;rewrite !w2n_n2w in KR;rewrite (N.mod_small _ _ Small),(N.mod_small _ _ StrideSmall),(N.mod_small _ _ Fit) in KR.
destruct R as (NL & NR & OR).
assert(D:forall off,off<88 -> off mod 8=0 -> memaddrs s (tab+n2w off)%w).
{ intros;rewrite Dom;apply heap_header_mapped;try assumption;lia. }
exists ks,ns,ord;split.
- unfold insertion_table_layout,leaf_table_slot,array_ranges;repeat first [assumption|solve[change(0<=cap);lia]|solve[apply D;reflexivity]|split].
- split;[|exact Root];intros off w [Eq|[Eq|[Eq|Eq]]];injection Eq as -> ->;split;try assumption;apply D;reflexivity.
Qed.
Theorem constructor_insert_layout {F} (s t:state 64 F) tab size stride cap ret :
mapped s ->heap_ptr_at s tab ->sourceBase<=w2n tab ->w2n tab<=w2n heap_limit -> w2n tab mod 8=0 ->
has_word s(strlit "key_len")(n2w size) ->has_word s(strlit "cap")(n2w cap) ->
2<=cap -> (cap+1)*32<dimword 64 -> table_stride(n2w size)=n2w stride ->
size<=stride -> (cap+1)*stride<dimword 64 ->
evaluate(function_body guestFn_htab_new,s)=(Some(panSem.Return ret),t) ->
ret=ValWord tab /\ exists keys nodes order,insertion_table_layout t tab keys nodes order (n2w 0) size stride cap /\
node_header t tab (n2w 0) (n2w 1) cap stride /\ root_known_empty t tab.
Proof.
intros M Hp Low Hi Al K C Min Fit Str Width Space Run.
assert (Cap:N.max 2 (w2n(n2w cap:word 64))=cap) by (rewrite w2n_n2w,N.mod_small,N.max_r by lia;reflexivity).
assert(Small:(N.max 2 (w2n(n2w cap:word 64))+1)*32<dimword 64) by (rewrite Cap;exact Fit).
destruct(fresh_heap_table_constructor s t tab (n2w size) (n2w cap) ret (proj1 M) Hp Hi K C Small Run) as [R Fresh].
rewrite Cap in Fresh;split;[exact R|].
pose proof(constructor_stride_field s t tab _ _ ret (proj1 M) Hp Hi K C Small Run) as S;rewrite Str in S.
exact(fresh_insert_layout t tab size stride cap (mapped_preserved _ _ _ _ Run M) Low Al Fresh S Width Space ltac:(lia)).
Qed.
End Qfq.

Module QsL.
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
Import QT QU QN Qat QaF QaO QqM Qj2 Qgy QQ QdG Qm4 Qft QY Qaj.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qad QfZ QZ Qae QaC QaI QaT Qau Qaj QaB QN QT Qfj Qkl Qa6 Qba Qa0 Qaq QcP Qha Qa8.
Import Qji QgZ Qj2 QcS Qi1.
Import Qhf.
Import QjP Qpu.
Import Qdw Qdt.
Import QaD QqK.
Import QlB Qsy.
Import QcE QCe QFy.
Import Qa1 QgB.
Import Q0J.
Lemma in_capacity_node_globals {F} (s t:state 64 F) tab next cap ret :
code s=guest_table -> has_word s (strlit "t") tab -> unused_node_header s tab next cap -> w2n next<=w2n cap ->
evaluate(function_body guestFn_htab_new_node,s)=(Some(panSem.Return ret),t) -> globals t=globals s.
Proof.
intros C T Fields Bound Run.
destruct (Fields _ _ (or_introl eq_refl)) as (Df & Mf).
destruct (Fields _ _ (or_intror(or_introl eq_refl))) as (Dn & Mn).
destruct (Fields _ _ (or_intror(or_intror eq_refl))) as (Dc & Mc).
destruct (returned_decl _ _ _ _ _ _ _ Run) as (f & last & Read & Body & ->).
change (eval s (table_arg 72)=Some f) in Read.
rewrite (header_read_at s tab 72 _ T Df Mf) in Read;injection Read as <-.
set (u:=set_var (strlit "f") (ValWord(n2w 0)) s) in *.
assert (Tu:has_word u (strlit "t") tab) by (apply bind_other;[discriminate|exact T]).
assert (Fz:eval u free_node_test=Some(ValWord(n2w 0))).
{ cbn [free_node_test eval];unfold u;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity. }
apply (skipped_guard _ _ _ _ _ _ Fz) in Body.
destruct (returned_decl _ _ _ _ _ _ _ Body) as (v & last2 & Read & Tail & ->).
change (eval u (table_arg 64)=Some v) in Read.
rewrite (header_read_at u tab 64 next Tu Dn Mn) in Read;injection Read as <-.
set (v:=set_var (strlit "next") (ValWord next) u) in *.
assert (Tv:has_word v (strlit "t") tab) by (apply bind_other;[discriminate|exact Tu]).
assert (NoGrow:eval v grow_node_test=Some(ValWord(n2w 0))).
{ unfold grow_node_test;cbn [eval];rewrite (header_read_at v tab 80 cap Tv Dc Mc);unfold v;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE.
destruct (decide (strlit "next"=strlit "next")) as [_|Bad];[|contradiction];cbn [ValWord word_cmp]. rewrite word_lo_w2n;destruct (N.ltb_spec (w2n cap) (w2n next));[lia|reflexivity]. }
apply (skipped_guard _ _ _ _ _ _ NoGrow) in Tail.
exact(globals_check_sound _ copy_globals_env node_finish eq_refl v _ _ C Tail).
Qed.
Lemma finish_leaf_layout {F} (s t:state 64 F) tab leaf free next size stride keys nodes order pos cap value ret :
code s=guest_table -> has_word s (strlit "t") tab -> has_word s (strlit "n") leaf ->
FLOOKUP(locals s)(strlit "value")=Some(Val value) -> node_header s tab free next cap stride ->
insertion_table_layout s tab keys nodes order pos size stride cap -> w2n leaf<=cap -> w2n pos<cap ->
evaluate(leaf_after_node,s)=(Some(panSem.Return ret),t) ->
ret=ValWord leaf /\ globals t=globals s /\ node_header t tab free next cap stride /\
insertion_table_layout t tab keys nodes order (pos+n2w 1)%w size stride cap.
Proof.
intros C T I V Head Layout Ix P Run.
pose proof Layout as (Ranges & Low & Room & _ & Width & Len & Str & K & N & Count & O).
pose proof Ranges as (_ & RoomN & RoomO);change (w2n heap_limit) with 2952790016 in RoomO.
assert(Small:cap+2<dimword 64 /\ size+32<dimword 64) by (change (dimword 64) with 18446744073709551616;nia).
assert(Lp:leaf_array_layout s tab leaf size stride keys nodes order pos cap).
{ assert(Times:w2n leaf*stride<=cap*stride) by (apply N.mul_le_mono_r;exact Ix).
unfold leaf_array_layout;repeat first[assumption|split|lia]. }
destruct(leaf_construction_header_result s t tab leaf size stride keys nodes order pos cap value ret C T I V Lp Run) as (New & Frame).
assert(Keep:forall off w,off+8<=88 -> off<>24 -> leaf_table_slot s tab off w -> leaf_table_slot t tab off w).
{ intros off w B Diff [Dom Old];split;[rewrite(proj1(evaluate_invariants _ _ _ _ Run))|rewrite Frame by assumption];assumption. }
split;[exact(leaf_after_node_returns_index s t leaf ret I Run)|split;[exact(globals_check_sound _ copy_globals_env leaf_after_node eq_refl s t _ C Run)|split]].
- intros off w Case;apply Keep;[destruct Case as [[= -> ->]|[[= -> ->]|[[= -> ->]|[= -> ->]]]];lia|destruct Case as [[= -> ->]|[[= -> ->]|[[= -> ->]|[= -> ->]]]];discriminate|apply Head;exact Case].
- assert(Succ:w2n(pos+n2w 1)%w=w2n pos+1) by (unfold word_add;rewrite w2n_n2w,N.mod_small;[reflexivity|change(w2n pos+1<dimword 64);lia]).
unfold insertion_table_layout;repeat first [assumption|solve[eapply Keep;[lia|discriminate|assumption]]|split|lia].
Qed.
Theorem in_capacity_leaf_layout {F} (s t:state 64 F) tab next size stride keys nodes order pos cap value ret :
mapped s -> has_word s (strlit "t") tab -> FLOOKUP(locals s)(strlit "value")=Some(Val value) ->
node_header s tab (n2w 0) next cap stride -> w2n next<=cap -> w2n pos<cap ->
insertion_table_layout s tab keys nodes order pos size stride cap ->
evaluate(function_body guestFn_htab_new_leaf,s)=(Some(panSem.Return ret),t) ->
ret=ValWord next /\ globals t=globals s /\ node_header t tab (n2w 0) (next+n2w 1)%w cap stride /\
insertion_table_layout t tab keys nodes order (pos+n2w 1)%w size stride cap.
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
destruct(finish_leaf_layout pre fin tab next (n2w 0) (next+n2w 1)%w size stride keys nodes order pos cap value ret
Cp Tp (bind_same _ _ _) Vp HeadP LayoutP Ix P Tail) as (Id & Gl & Hf & Lf).
split;[exact Id|split;[change(globals fin=globals s);rewrite Gl;exact Gz|split;assumption]].
Qed.
End QsL.

Module QbbA.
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
Import QT QU QN Qat QaF QaO QqM Qj2 Qgy QQ QdG Qm4 Qft QY Qaj.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qad QfZ QZ Qae QaC QaI QaT Qau Qaj QaB QN QT Qfj Qkl Qa6 Qba Qa0 Qaq QcP Qha Qa8.
Import Qji QgZ Qj2 QcS Qi1.
Import Qhf.
Import QjP Qpu.
Import Qdw Qdt.
Import QaD QqK.
Import QlB Qsy.
Import QcE QCe QFy.
Import Q2G QsL.
Theorem unused_internal_words {F} (s t:state 64 F) tab nodes next cap bit ret:
code s=guest_table ->has_word s(strlit "t")tab ->has_word s(strlit "bit")bit ->
unused_node_header s tab next cap ->w2n next<=w2n cap ->leaf_table_slot s tab 40 nodes ->
evaluate(function_body guestFn_htab_new_internal,s)=(Some(panSem.Return ret),t) ->
ret=ValWord next /\forall a,memory t a=initialized_word internal_fields nodes next bit a
(if decide(a=(tab+n2w 64)%w) then Word(next+n2w 1)%w else memory s a).
Proof.
intros C T Bit Head Bound Ns Run.
change(evaluate(DecCall(strlit "n")One(strlit "htab_new_node")[Var Local(strlit "t")] internal_after_alloc,s)=(Some(panSem.Return ret),t)) in Run.
destruct(returned_bind_state _ _ _ _ _ _ _ _ Run) as (vs & pc & ls & sh & id & z & fin & Args & Look & Call & Tail & ->).
cbn [extra.OPT_MMAP eval] in Args;rewrite T in Args;injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "htab_new_node")=Some([(strlit "t",One)],(function_body guestFn_htab_new_node,One))) by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite C,Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st) in * end.
destruct(allocate_unused_node entry z tab next cap id eq_refl Head Bound Call) as (-> & Count & Unchanged).
lazymatch type of Tail with evaluate(_,?st)=_=>set(pre:=st) in * end.
assert(Tp:has_word pre(strlit "t")tab) by(apply bind_other;[discriminate|exact T]).
assert(Read:eval pre(table_arg 40)=Some(ValWord nodes)).
{ apply(header_read_at _ _ _ _ Tp);[change(memaddrs z(tab+n2w 40)%w);rewrite(proj1(evaluate_invariants _ _ _ _ Call));exact(proj1 Ns)|].
assert(Ne:(tab+n2w 40)%w<>(tab+n2w 64)%w) by(intro Eq;pose proof(proj1(offset_equal tab 40 64 ltac:(reflexivity) ltac:(reflexivity)) Eq);discriminate).
exact(eq_trans(Unchanged _ Ne)(proj2 Ns)). }
destruct(returned_decl _ _ _ _ _ _ _ Tail) as (v & last & Get & Init & ->);change(eval pre(table_arg 40)=Some v) in Get;rewrite Read in Get;injection Get as <-.
lazymatch type of Init with evaluate(_,?st)=_=>set(stores:=st) in Init end.
assert(Bp:has_word pre(strlit "bit")bit) by(apply bind_other;[discriminate|exact Bit]).
assert(Np:has_word pre(strlit "n")next) by apply bind_same.
destruct(initialize_node_contents internal_fields stores last nodes next bit ret ltac:(apply bind_same)
ltac:(apply bind_other;[discriminate|exact Np]) ltac:(apply bind_other;[discriminate|exact Bp]) Init) as (-> & Mem).
split;[reflexivity|intros a];change(memory(last) a=initialized_word internal_fields nodes next bit a (if decide(a=(tab+n2w 64)%w) then Word(next+n2w 1)%w else memory s a));rewrite Mem;change(memory stores a) with (memory z a).
destruct(decide(a=(tab+n2w 64)%w)) as [->|Ne];[unfold gas_cell in Count;rewrite Count|rewrite Unchanged by exact Ne];reflexivity.
Qed.
End QbbA.

Module QbFl.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qda QaB QT QN QU Qaj Qdj Qaq Qac QaT Qat Qhx Qft QaM.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Import QkD QgB QY QaC Qcs.
Import asm.
Import QGc QoE QaI Qhz.
Import QGF Qgu.
Import Qdw.
Import Qba.
Import QH6.
Import QDu QQ QcG QbB QaF QaO QfG.
Import QuX QJ QGX.
Fixpoint scalar_writes (p:prog 64):option(list(exp 64*mlstring)) :=
match p with
|Seq a b|If _ a b=>match scalar_writes a,scalar_writes b with
|Some l,Some h=>Some(l++h)%list|_,_=>None end
|panLang.Store addr (Var Local k)=>Some[(addr,k)]
|panLang.Return _|panLang.Skip=>Some []|_=>None end.

Theorem scalar_writes_sound {F} p:
forall writes,scalar_writes p=Some writes ->forall(s t:state 64 F) r (P:word 64->word 64->Prop),
(forall (u:state 64 F) a k,locals u=locals s ->List.In(a,k) writes ->
exists dest w,eval u a=Some(ValWord dest) /\has_word u k w /\P dest w) ->
evaluate(p,s)=(r,t) ->
(forall cell,memory t cell=memory s cell \/exists w,memory t cell=Word w /\ P cell w) /\
(r=None ->locals t=locals s).
Proof.
induction p;cbn [scalar_writes];intros writes Q st fin out P Facts Run;try discriminate Q.
- rewrite evaluate_eqn in Run;injection Run as <- <-;split;[intro;left;reflexivity|auto].
- destruct e0;try discriminate Q;destruct v;try discriminate Q;injection Q as <-.
destruct(Facts st e _ eq_refl (or_introl eq_refl)) as (addr & w & A & W & Allowed).
rewrite evaluate_eqn in Run;cbn [evaluate_body eval] in Run;rewrite A,W in Run.
cbn [ValWord flatten mem_stores] in Run;unfold mem_store in Run;destruct(classical_dec _);injection Run as <- <-;split;try(intro;reflexivity).
+ intro cell;cbn [set_memory memory];rewrite combin.APPLY_UPDATE_THM;destruct(decide _) as [Eq|Diff];[subst;right;exists w;auto|left;reflexivity].
+ intro;left;reflexivity.
- destruct(scalar_writes p1) as [l|] eqn:A;[|discriminate Q];destruct(scalar_writes p2) as [h|] eqn:B;[|discriminate Q];injection Q as <-.
rewrite evaluate_eqn in Run;cbn [evaluate_body] in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(p1,st)) as [rr u] eqn:L.
destruct(IHp1 l eq_refl st u rr P ltac:(intros;apply Facts;[assumption|apply List.in_or_app;auto]) L) as (First & Loc).
destruct rr as [v|];[injection Run as <- <-;auto|specialize(Loc eq_refl)].
destruct(IHp2 h eq_refl u fin out P ltac:(intros;apply Facts;[congruence|apply List.in_or_app;auto]) Run) as (Last & More).
split;[intro cell;destruct(Last cell) as [E|W];[rewrite E;apply First|right;exact W]|intro E;rewrite(More E);exact Loc].
- destruct(scalar_writes p1) as [l|] eqn:A;[|discriminate Q];destruct(scalar_writes p2) as [h|] eqn:B;[|discriminate Q];injection Q as <-.
rewrite evaluate_eqn in Run;cbn [evaluate_body] in Run.
destruct(eval st e) as [[[w]| | ]|];try(injection Run as <- <-;split;[intro;left;reflexivity|auto]).
destruct(negb _);[apply(IHp1 l eq_refl st fin out P)|apply(IHp2 h eq_refl st fin out P)];try exact Run;
intros;apply Facts;[assumption|apply List.in_or_app;auto|assumption|apply List.in_or_app;auto].
- rewrite evaluate_eqn in Run;cbn [evaluate_body] in Run;destruct(eval st e);[destruct(_<=?_)|];injection Run as <- <-;split;[intro;left;reflexivity|auto|intro;left;reflexivity|auto|intro;left;reflexivity|auto].
all:discriminate.
Qed.
End QbFl.

Module QR1.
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
Import QT QU QN Qat QaF QaO QqM Qj2 Qgy QQ QdG Qm4 Qft QY Qaj.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qad QfZ QZ Qae QaC QaI QaT Qau Qaj QaB QN QT Qfj Qkl Qa6 Qba Qa0 Qaq QcP Qha Qa8.
Import Qji QgZ Qj2 QcS Qi1.
Import Qhf.
Import QjP Qpu.
Import Qdw Qdt.
Import QaD QqK.
Import QlB Qsy.
Import QgB.

Import QbFl Qrc.
Definition relink_write_terms:list(exp 64*mlstring):=[
(node_field_address (strlit "ni")(n2w 0),strlit "p");
(node_field_address (strlit "nl")(n2w 0),strlit "ni");
(node_field_address (strlit "n")(n2w 0),strlit "ni");
(node_field_address (strlit "ni")(n2w 8),strlit "nl");
(node_field_address (strlit "ni")(n2w 16),strlit "n");
(node_field_address (strlit "ni")(n2w 8),strlit "n");
(node_field_address (strlit "ni")(n2w 16),strlit "nl");
(QU.increment (strlit "t")(n2w 56),strlit "ni");
(node_field_address (strlit "p")(n2w 8),strlit "ni");
(node_field_address (strlit "p")(n2w 16),strlit "ni")].
Example checked_relink_terms:scalar_writes relink_fields=Some relink_write_terms.
Proof. vm_compute;reflexivity. Qed.

Definition relink_word_pairs (tab nodes ni nl n p:word 64):list(word 64*word 64):=[
(node_field_word nodes ni(n2w 0),p);
(node_field_word nodes nl(n2w 0),ni);
(node_field_word nodes n(n2w 0),ni);
(node_field_word nodes ni(n2w 8),nl);
(node_field_word nodes ni(n2w 16),n);
(node_field_word nodes ni(n2w 8),n);
(node_field_word nodes ni(n2w 16),nl);
((tab+n2w 56)%w,ni);
(node_field_word nodes p(n2w 8),ni);
(node_field_word nodes p(n2w 16),ni)].
Theorem relink_value_footprint {F} (s t:state 64 F) tab nodes ni nl n p r:
has_word s(strlit "t")tab ->has_word s(strlit "nodes")nodes ->
has_word s(strlit "ni")ni ->has_word s(strlit "nl")nl ->
has_word s(strlit "n")n ->has_word s(strlit "p")p ->
evaluate(relink_fields,s)=(r,t) ->forall cell,
memory t cell=memory s cell \/exists w,memory t cell=Word w /\ List.In(cell,w)(relink_word_pairs tab nodes ni nl n p).
Proof.
intros T Nodes I Leaf Sub Parent Run.
refine(proj1(scalar_writes_sound relink_fields _ checked_relink_terms s t r _ _ Run)).
intros u a k Loc In;unfold relink_write_terms in In;cbn [List.In] in In.
assert(B:forall key v,has_word s key v->has_word u key v) by(unfold has_word;intros;rewrite Loc;assumption).
repeat destruct In as [Eq|In];try contradiction;injection Eq as <- <-.
all:eexists;eexists;split;[first[eapply node_field_eval;apply B;eassumption|apply increment_eval;apply B;exact T]|split;[apply B;eassumption|unfold relink_word_pairs;cbn [List.In];tauto]].
Qed.
End QR1.

Module QZS.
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
Import QT QU QN Qat QaF QaO QqM Qj2 Qgy QQ QdG Qm4 Qft QY Qaj.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qad QfZ QZ Qae QaC QaI QaT Qau Qaj QaB QN QT Qfj Qkl Qa6 Qba Qa0 Qaq QcP Qha Qa8.
Import Qji QgZ Qj2 QcS Qi1.
Import Qhf.
Import QjP Qpu.
Import Qdw Qdt.
Import QaD QqK.
Import QlB Qsy.
Import QcE QCe QFy.
Import Qa1 QgB.
Import Q0J.
Import QIQ QsL QfX.
Theorem in_capacity_leaf_fields {F} (s t:state 64 F) tab next size stride keys nodes order pos cap value ret :
mapped s -> has_word s (strlit "t") tab -> FLOOKUP(locals s)(strlit "value")=Some(Val value) ->
node_header s tab (n2w 0) next cap stride -> w2n next<=cap -> w2n pos<cap ->
insertion_table_layout s tab keys nodes order pos size stride cap ->
evaluate(function_body guestFn_htab_new_leaf,s)=(Some(panSem.Return ret),t) ->
valid_field t nodes next 24 (n2w(size*8)) /\ memory t (order_slot order pos)=panSem.Word next /\ node_link t nodes next 16 pos.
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
pose proof(constructed_leaf_fields pre fin tab next size stride keys nodes order pos cap value ret Cp Tp (bind_same _ _ _) Vp Ready Tail) as Result.
rewrite word_mul_n2w in Result;exact Result.
Qed.
End QZS.

Module QoY.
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
Import QT QU QN Qat QaF QaO QqM Qj2 Qgy QQ QdG Qm4 Qft QY Qaj.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qad QfZ QZ Qae QaC QaI QaT Qau Qaj QaB QN QT Qfj Qkl Qa6 Qba Qa0 Qaq QcP Qha Qa8.
Import Qji QgZ Qj2 QcS Qi1.
Import Qhf.
Import QjP Qpu.
Import Qdw Qdt.
Import QaD QqK.
Import QlB Qsy.
Import QcE QCe QFy.
Import Qa1 QgB.
Import Q0J QfX.
Import QIQ Q1w.
Import QJo QZS QsL Qrc.
Definition ready_singleton {F} (t:state 64 F) tab keys nodes order pos idx size stride cap :=
insertion_table_layout t tab keys nodes order (pos+n2w 1)%w size stride cap /\
node_header t tab (n2w 0) (idx+n2w 1)%w cap stride /\ leaf_table_slot t tab 56 idx /\
ordered_nodes t nodes (n2w(size*8)) (fun i=>i=idx) (fun _=>n2w(size*8)) /\
memory t (order_slot order pos)=panSem.Word idx /\ node_link t nodes idx 16 pos.
Lemma publish_ready {F} (s t:state 64 F) tab keys nodes order pos idx size stride cap ret :
has_word s(strlit "t")tab -> has_word s(strlit "nl")idx -> w2n idx<=cap -> w2n pos<=cap ->
insertion_table_layout s tab keys nodes order (pos+n2w 1)%w size stride cap ->
node_header s tab (n2w 0) (idx+n2w 1)%w cap stride ->
valid_field s nodes idx 24 (n2w(size*8)) ->memory s(order_slot order pos)=panSem.Word idx -> node_link s nodes idx 16 pos ->
evaluate(publish_leaf,s)=(Some(panSem.Return ret),t) ->
globals t=globals s /\ ready_singleton t tab keys nodes order pos idx size stride cap.
Proof.
intros T I Ix P Layout Head Tag Entry Back Run.
destruct Layout as (R & KL & KR & PC & Width & L & S & K & N & C & O).
destruct(publish_allocated_leaf s t tab idx nodes order pos size cap cap ret ltac:(lia) R Ix P T I C N O Tag Entry Run)
as (ns & ord & capacity & _ & _ & _ & _ & _ & NewN & NewO & Root & Order & Tree).
destruct(return_after_store _ _ _ _ _ _ Run) as (u & Put & End).
destruct(stored_word _ _ _ (Var Local(strlit "nl")) _ _ (increment_eval _ _ _ (n2w 56) T) I Put) as (_ & _ & Other).
rewrite evaluate_eqn in End;cbn [evaluate_body eval] in End;destruct(_<=?_) in End;[injection End as _ <-|discriminate End].
assert(Keep:forall off w,off<88 ->off<>56 ->leaf_table_slot s tab off w ->leaf_table_slot u tab off w).
{ intros off w B D [Valid Old];split;[rewrite(proj1(evaluate_invariants _ _ _ _ Put));exact Valid|unfold gas_cell;rewrite Other;[exact Old|]].
intro Eq;apply offset_equal in Eq;[contradiction|change(dimword 64) with 18446744073709551616;lia|reflexivity]. }
pose proof(proj2(Keep 40 nodes ltac:(reflexivity) ltac:(discriminate) N)) as CN.
pose proof(proj2(Keep 48 order ltac:(reflexivity) ltac:(discriminate) O)) as CO.
change (leaf_table_slot u tab 40 ns) in NewN;change (leaf_table_slot u tab 48 ord) in NewO.
destruct NewN as [_ EN];destruct NewO as [_ EO];rewrite CN in EN;rewrite CO in EO;injection EN as <-;injection EO as <-.
split;[exact(proj2(store_keeps_bindings _ _ _ _ Put))|].
split;[unfold insertion_table_layout;repeat first[assumption|solve[eapply Keep;[reflexivity|discriminate|assumption]]|split]|].
assert(Apart:(tab+n2w 56)%w<>node_field_word nodes idx (n2w 16)).
{ apply(header_outside_nodes tab nodes cap idx (n2w 16) 56);[destruct R as (Lo & NR & OR);unfold nodes_separate;pose proof(w2n_lt order);split;[lia|split;[lia|auto]]|exact Ix|reflexivity|reflexivity]. }
assert(BackU:node_link u nodes idx 16 pos) by (unfold node_link;rewrite Other by congruence;exact Back).
split;[|exact(conj Root (conj Tree (conj Order BackU)))].
intros off w Case;apply Keep;[destruct Case as [[= -> ->]|[[= -> ->]|[[= -> ->]|[= -> ->]]]];reflexivity|
destruct Case as [[= -> ->]|[[= -> ->]|[[= -> ->]|[= -> ->]]]];discriminate|apply Head;exact Case].
Qed.
Lemma first_insert_ready {F} (s t:state 64 F) tab idx size stride keys nodes order pos cap value ret:
mapped s -> has_word s (strlit "t") tab -> FLOOKUP(locals s)(strlit "value")=Some(Val value) ->
node_header s tab (n2w 0) idx cap stride -> w2n idx<=cap -> w2n pos<cap ->
insertion_table_layout s tab keys nodes order pos size stride cap ->
evaluate(first_insert_arm,s)=(Some(panSem.Return ret),t) -> globals t=globals s /\ ready_singleton t tab keys nodes order pos idx size stride cap.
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
destruct(in_capacity_leaf_fields entry z tab idx size stride keys nodes order pos cap value val M eq_refl eq_refl Head Ix Bound Layout Call) as (Tag & Order & Back).
subst val;lazymatch type of Tail with evaluate(_,?st)=_=>set(pre:=st) in * end.
destruct(publish_ready pre u tab keys nodes order pos idx size stride cap ret ltac:(apply bind_other;[discriminate|exact T]) (bind_same _ _ _) Ix ltac:(lia) Lay H Tag Order Back Tail) as (Out & All).
split;[change(globals u=globals s);rewrite Out;exact G|exact All].
Qed.
End QoY.

Module Qeb.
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
Import QT QU QN Qat QaF QaO QqM Qj2 Qgy QQ QdG Qm4 Qft QY Qaj.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qad QfZ QZ Qae QaC QaI QaT Qau Qaj QaB QN QT Qfj Qkl Qa6 Qba Qa0 Qaq Qha Qa8.
Import Qji QgZ Qj2 QcS Qi1.
Import Qhf.
Import QjP Qpu.
Import Qdw Qdt.
Import QaD QqK.
Import QlB Qsy.
Import QcE.
Import QGo.
Import QCe QpA QcP Qcf QkD Qac.
Import QoY.
Theorem empty_table_set_ready {F} (s t:state 64 F) tab idx size stride keys nodes order pos cap value ret:
mapped s -> has_word s (strlit "t") tab -> FLOOKUP(locals s)(strlit "value")=Some(Val value) ->
root_known_empty s tab -> node_header s tab (n2w 0) idx cap stride -> w2n idx<=cap -> w2n pos<cap ->
insertion_table_layout s tab keys nodes order pos size stride cap ->
evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) -> globals t=globals s /\ ready_singleton t tab keys nodes order pos idx size stride cap.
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
destruct(first_insert_ready st0 fin tab idx size stride keys nodes order pos cap value ret
(mapped_preserved _ entry _ _ Call M) T0 V0 Head0 Ix Bound Layout0 R) as (Globals & Result).
split;[change(globals fin=globals s);rewrite Globals;exact Gl|exact Result].
Qed.
End Qeb.

Module Qak5.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qda QaB QT QN QU Qaj Qdj Qaq Qac QaT Qat Qhx Qft QaM.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Import QkD QgB QY QaC Qcs.
Import asm.
Import QGc QoE QaI Qhz.
Import QGF Qgu.
Import Qdw.
Import Qba.
Import QH6.
Import QDu QQ QcG QbB QaF QaO QfG.
Import QuX QJ QGX.
Definition skips_count (tab nodes i:word 64) off:=(tab+n2w 24)%w<>node_field_word nodes i(n2w off).
Lemma node_scalar_skips {F} (entry:state 64 F) tab nodes key i off src v:
skips_count tab nodes i off ->has_word entry(strlit "nodes")nodes ->has_word entry key i ->has_word entry src v ->
keeps_count entry tab (panLang.Store(node_field_address key(n2w off))(Var Local src)).
Proof.
intros Diff Nodes Index Value s t Loc Put;split;[exact(eq_trans(proj1(store_keeps_bindings _ _ _ _ Put))Loc)|].
assert(N:has_word s(strlit "nodes")nodes) by(unfold has_word;rewrite Loc;exact Nodes).
assert(K:has_word s key i) by(unfold has_word;rewrite Loc;exact Index).
assert(V:eval s(Var Local src)=Some(ValWord v)) by(cbn [eval];rewrite Loc;exact Value).
destruct(stored_word _ _ _ _ _ _ (node_field_eval s _ _ _ _ N K) V Put) as (_ & _ & Other).
apply Other;exact Diff.
Qed.
Lemma node_copy_skips {F} (entry:state 64 F) tab nodes key i off p:
skips_count tab nodes i off ->has_word entry(strlit "nodes")nodes ->has_word entry key i ->
keeps_count entry tab (panLang.Store(node_field_address key(n2w off))(panLang.Load One p)).
Proof.
intros Diff Nodes Index s t Loc Put;split;[exact(eq_trans(proj1(store_keeps_bindings _ _ _ _ Put))Loc)|].
unfold gas_cell;eapply copy_slot_other;[apply(node_field_eval s key nodes i);unfold has_word;rewrite Loc;assumption|exact Put|exact Diff].
Qed.
Definition skips_repair tab nodes p g sibling:=
skips_count tab nodes sibling 0 /\skips_count tab nodes g 8 /\skips_count tab nodes g 16 /\skips_count tab nodes p 0.
Lemma repair_writes_skip {F} (entry:state 64 F) tab nodes p g sibling:
skips_repair tab nodes p g sibling ->
has_word entry(strlit "nodes")nodes ->has_word entry(strlit "t")tab ->
has_word entry(strlit "p")p ->has_word entry(strlit "g")g ->has_word entry(strlit "s")sibling ->
keeps_count entry tab repair_writes.
Proof.
intros (S & G8 & G16 & P) Nodes T Parent Grand Sibling.
apply keep_seq;[eapply node_scalar_skips;[exact S|exact Nodes|exact Sibling|exact Grand]|].
apply keep_seq;[apply keep_if|].
- eapply keep_header;[frame_offsets|exact T|exact Sibling].
- apply keep_if;eapply node_scalar_skips;[exact G8|exact Nodes|exact Grand|exact Sibling|exact G16|exact Nodes|exact Grand|exact Sibling].
- apply keep_seq;[eapply node_copy_skips;[exact P|exact Nodes|exact Parent]|].
eapply keep_header;[frame_offsets|exact T|exact Parent].
Qed.
End Qak5.

Module QbxE.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qda QaB QT QN QU Qaj Qdj Qaq Qac QaT Qat Qhx Qft QaM.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Import QkD QgB QY QaC Qcs.
Import asm.
Import QGc QoE QaI Qhz.
Import QGF Qgu.
Import Qdw.
Import Qba.
Import QH6.
Import QDu QQ QcG QbB QaF QaO QfG.
Import QuX QJ QGX.
Import Qak5.
Theorem repair_skips_count {F} (s t:state 64 F) tab nodes leaf p g left right :
skips_repair tab nodes p g (if bool_decide(left=leaf) then right else left) ->
has_word s (strlit "t") tab -> has_word s (strlit "nodes") nodes -> has_word s (strlit "leaf") leaf ->
node_link s nodes leaf 0 p -> node_link s nodes p 0 g -> node_link s nodes p 8 left -> node_link s nodes p 16 right ->
evaluate(nonroot_repair,s)=(None,t) -> gas_cell t tab 24=gas_cell s tab 24.
Proof.
intros Safe T B L Mp Mg Ml Mr E.
destruct (repair_reads _ _ _ _ _ _ _ B L Mp Mg Ml E) as (z & R & Mz).
set (pre:=sibling_entry s p g left) in R.
rewrite evaluate_eqn in R;cbn [evaluate_body] in R;rewrite fix_clock_evaluate in R.
destruct (evaluate(choose_sibling,pre)) as [[r|] u] eqn:U in R;[discriminate R|].
assert (B0:has_word pre (strlit "nodes") nodes) by (unfold pre,sibling_entry;repeat (apply bind_other;[discriminate|]);exact B).
assert (T0:has_word pre (strlit "t") tab) by (unfold pre,sibling_entry;repeat (apply bind_other;[discriminate|]);exact T).
assert (L0:has_word pre (strlit "leaf") leaf) by (unfold pre,sibling_entry;repeat (apply bind_other;[discriminate|]);exact L).
assert (P0:has_word pre (strlit "p") p) by (unfold pre,sibling_entry;repeat (apply bind_other;[discriminate|]);apply bind_same).
assert (G0:has_word pre (strlit "g") g) by (unfold pre,sibling_entry;apply bind_other;[discriminate|apply bind_same]).
assert (S0:has_word pre (strlit "s") left) by apply bind_same.
pose proof (sibling_choice _ _ _ _ _ _ _ B0 P0 L0 S0 Mr U) as ->.
destruct (bool_decide(left=leaf)).
- set (new:=set_var (strlit "s") (ValWord right) pre) in R.
assert (C:keeps_count new tab repair_writes).
{ apply (repair_writes_skip _ _ _ _ _ _ Safe);try (apply bind_other;[discriminate|assumption]);apply bind_same. }
destruct (C _ _ eq_refl R) as [_ Z];unfold gas_cell in *;rewrite <-Mz;exact Z.
- destruct (repair_writes_skip _ _ _ _ _ _ Safe B0 T0 P0 G0 S0 _ _ eq_refl R) as [_ Z].
unfold gas_cell in *;rewrite <-Mz;exact Z.
Qed.
Theorem release_skips_count {F} (s t:state 64 F) tab nodes leaf p g left right test val :
skips_count tab nodes leaf 0 ->skips_repair tab nodes p g (if bool_decide(left=leaf) then right else left) ->
has_word s (strlit "t") tab -> has_word s (strlit "nodes") nodes -> has_word s (strlit "leaf") leaf ->
node_link s nodes leaf 0 p -> node_link s nodes p 0 g -> node_link s nodes p 8 left -> node_link s nodes p 16 right ->
eval s root_test=Some(ValWord test) -> negb(bool_decide(test=n2w 0))=false ->
evaluate(delete_links,s)=(Some(panSem.Return val),t) -> gas_cell t tab 24=gas_cell s tab 24.
Proof.
intros Leaf Safe T B L Mp Mg Ml Mr Guard No E.
change (evaluate(Seq (If root_test (panLang.Store (increment (strlit "t") (n2w 56)) (panLang.Const(n2w 0))) nonroot_repair) release_leaf,s)=(Some(panSem.Return val),t)) in E.
rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite fix_clock_evaluate,(evaluate_eqn (If _ _ _)) in E;cbn [evaluate_body] in E;rewrite Guard in E;cbn [ValWord] in E;rewrite No in E.
destruct (evaluate(nonroot_repair,s)) as [[r|] u] eqn:Rep in E.
{ injection E as -> ->;exact (False_ind _ (falls_through_sound nonroot_repair eq_refl _ _ _ Rep)). }
pose proof (repair_skips_count _ _ _ _ _ _ _ _ _ Safe T B L Mp Mg Ml Mr Rep) as Count.
assert (Tu:has_word u (strlit "t") tab) by (unfold has_word;rewrite (framed_sound (strlit "t") nonroot_repair eq_refl _ _ _ Rep Logic.I);exact T).
assert (Lu:has_word u (strlit "leaf") leaf) by (unfold has_word;rewrite (framed_sound (strlit "leaf") nonroot_repair eq_refl _ _ _ Rep Logic.I);exact L).
assert (Bu:has_word u (strlit "nodes") nodes) by (unfold has_word;rewrite (framed_sound (strlit "nodes") nonroot_repair eq_refl _ _ _ Rep Logic.I);exact B).
unfold gas_cell;rewrite (release_leaf_memory _ _ _ _ _ _ Tu Lu (node_field_eval u _ _ _ (n2w 0) Bu Lu) E).
- exact Count.
- exact Leaf.
- frame_offsets.
Qed.
End QbxE.

Module QbFm.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qda QaB QT QN QU Qaj Qdj Qaq Qac QaT Qat Qhx Qft QaM.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Import QkD QgB QY QaC Qcs.
Import asm.
Import QGc QoE QaI Qhz.
Import QGF Qgu.
Import Qdw.
Import Qba.
Import QH6.
Import QDu QQ QcG QbB QaF QaO QfG.
Import QuX QJ QGX.
Import Qak5 QbxE.
Import Qad QaD Qkl Qrc.
Lemma test_current_root {F} (s:state 64 F) tab idx:
has_word s(strlit "t")tab -> has_word s(strlit "leaf")idx ->leaf_table_slot s tab 56 idx ->
eval s root_test=Some(ValWord(n2w 1)).
Proof.
intros T I [D R];change(eval s (Cmp Equal (Var Local(strlit "leaf")) (table_arg 56))=Some(ValWord(n2w 1))).
cbn [eval];rewrite I,(header_read_at s tab 56 idx T D R);cbn [ValWord word_cmp].
assert(Same:bool_decide(idx=idx)=true) by (apply bool_decide_spec;reflexivity);rewrite Same;reflexivity.
Qed.

Theorem release_current_root {F} (s t:state 64 F) tab nodes idx free cap ret:
nodes_separate tab nodes cap ->w2n idx<=cap -> has_word s(strlit "t")tab ->
has_word s(strlit "nodes")nodes ->has_word s(strlit "leaf")idx ->
leaf_table_slot s tab 56 idx ->leaf_table_slot s tab 72 free ->
evaluate(delete_links,s)=(Some(panSem.Return ret),t) ->
leaf_table_slot t tab 56 (n2w 0) /\ leaf_table_slot t tab 72 idx /\
node_link t nodes idx 0 free /\
(forall addr, addr<>(tab+n2w 56)%w -> addr<>(tab+n2w 72)%w ->addr<>node_field_word nodes idx(n2w 0) ->
memory t addr=memory s addr).
Proof.
intros Sep Ix T B I Root Free Run.
pose proof(test_current_root s tab idx T I Root) as Test.
change (evaluate(Seq (If root_test (panLang.Store (increment (strlit "t") (n2w 56)) (panLang.Const(n2w 0))) nonroot_repair) release_leaf,s)=(Some(panSem.Return ret),t)) in Run.
rewrite evaluate_eqn in Run;cbn [evaluate_body] in Run;rewrite fix_clock_evaluate,(evaluate_eqn (If _ _ _)) in Run;cbn [evaluate_body] in Run;rewrite Test in Run.
cbn [ValWord] in Run;change(negb(bool_decide((n2w 1:word 64)=n2w 0))) with true in Run.
destruct(evaluate(panLang.Store (increment(strlit "t")(n2w 56))(panLang.Const(n2w 0)),s)) as [[r|] u] eqn:Clear in Run.
{ injection Run as -> ->;exfalso;exact(falls_through_sound (panLang.Store (increment(strlit "t")(n2w 56))(panLang.Const(n2w 0))) eq_refl _ _ _ Clear). }
destruct(stored_word s u _ (panLang.Const(n2w 0)) _ (n2w 0) (increment_eval s _ _ (n2w 56) T) eq_refl Clear) as (_ & RootU & OtherU).
destruct(return_after_store _ _ _ _ _ _ Run) as (v & Chain & Tail).
pose proof(proj1(store_keeps_bindings _ _ _ _ Clear)) as Lu.
assert(Tu:has_word u(strlit "t")tab) by(unfold has_word;rewrite Lu;exact T).
assert(Bu:has_word u(strlit "nodes")nodes) by(unfold has_word;rewrite Lu;exact B).
assert(Iu:has_word u(strlit "leaf")idx) by(unfold has_word;rewrite Lu;exact I).
assert(Du:memaddrs u=memaddrs s) by exact(proj1(evaluate_invariants _ _ _ _ Clear)).
assert(Fu:eval u (table_arg 72)=Some(ValWord free)).
{ apply(header_read_at u tab 72 free Tu);[rewrite Du;exact(proj1 Free)|unfold gas_cell;rewrite OtherU;[exact(proj2 Free)|frame_offsets]]. }
destruct(stored_word _ _ _ _ _ _ (node_field_eval u _ _ _ (n2w 0) Bu Iu) Fu Chain) as (_ & Link & OtherV).
pose proof(proj1(store_keeps_bindings _ _ _ _ Chain)) as Lv.
assert(Tv:has_word v(strlit "t")tab) by(unfold has_word;rewrite Lv;exact Tu).
assert(Iv:has_word v(strlit "leaf")idx) by(unfold has_word;rewrite Lv;exact Iu).
destruct(return_after_store _ _ _ _ _ _ Tail) as (z & Head & End).
destruct(stored_word v z _ (Var Local(strlit "leaf")) _ _ (increment_eval v _ _ (n2w 72) Tv) Iv Head) as (_ & New & OtherZ).
rewrite evaluate_eqn in End;cbn [evaluate_body eval] in End;destruct(_<=?_) in End;[injection End as _ <-|discriminate End].
assert(Dom:memaddrs z=memaddrs u) by (rewrite(proj1(evaluate_invariants _ _ _ _ Head)),(proj1(evaluate_invariants _ _ _ _ Chain));reflexivity).
assert(F56:(tab+n2w 56)%w<>node_field_word nodes idx(n2w 0)) by exact(header_outside_nodes tab nodes cap idx (n2w 0) 56 Sep Ix ltac:(reflexivity) ltac:(reflexivity)).
assert(F72:(tab+n2w 72)%w<>node_field_word nodes idx(n2w 0)) by exact(header_outside_nodes tab nodes cap idx (n2w 0) 72 Sep Ix ltac:(reflexivity) ltac:(reflexivity)).
split;[split;[change(memaddrs z (tab+n2w 56)%w);rewrite Dom,Du;exact(proj1 Root)|change(memory z (tab+n2w 56)%w=panSem.Word(n2w 0));rewrite OtherZ,OtherV;[exact RootU|exact F56|frame_offsets]]|].
split;[split;[change(memaddrs z (tab+n2w 72)%w);rewrite Dom,Du;exact(proj1 Free)|exact New]|].
split;[change(memory z (node_field_word nodes idx(n2w 0))=panSem.Word free);rewrite OtherZ by congruence;exact Link|].
intros addr A B' C;change(memory z addr=memory s addr);rewrite OtherZ,OtherV,OtherU by assumption;reflexivity.
Qed.
End QbFm.

Module Qapl.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qda QaB QT QN QU Qaj Qdj Qaq Qac QaT Qat Qhx Qft QaM.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Import QkD QgB QY QaC Qcs.
Import asm.
Import QGc QoE QaI Qhz.
Import QGF Qgu.
Import Qdw.
Import Qba.
Import QH6.
Import QDu QQ QcG QbB QaF QaO QfG.
Import QuX QJ QGX.
Import Qak5 QbxE.
Import Qad QaD Qkl Qrc.
Import QbFm.
Lemma last_position_skips_shuffle {F} (s:state 64 F) pos :
has_word s(strlit "pos")pos ->has_word s(strlit "count")pos ->
evaluate(count_shuffle,s)=(None,s).
Proof.
intros P C;rewrite evaluate_eqn;cbn [count_shuffle count_stage site function_body guestFn_htab_del panLang.body evaluate_body eval].
rewrite P,C;cbn [ValWord word_cmp].
assert(Same:bool_decide(pos=pos)=true) by (apply bool_decide_spec;reflexivity);rewrite Same.
change(evaluate(panLang.Skip,s)=(None,s));rewrite evaluate_eqn;reflexivity.
Qed.
Theorem remove_last_root {F} (s t:state 64 F) tab nodes idx free cap ret :
nodes_separate tab nodes cap -> w2n idx<=cap ->has_word s(strlit "t")tab ->
has_word s(strlit "nodes")nodes ->has_word s(strlit "leaf")idx ->has_word s(strlit "pos")(n2w 0) ->
leaf_table_slot s tab 24 (n2w 1) ->leaf_table_slot s tab 56 idx ->leaf_table_slot s tab 72 free ->
evaluate(count_stage,s)=(Some(panSem.Return ret),t) ->
leaf_table_slot t tab 24 (n2w 0) /\ leaf_table_slot t tab 56 (n2w 0) /\
leaf_table_slot t tab 72 idx /\ node_link t nodes idx 0 free /\
(forall a,a<>(tab+n2w 24)%w ->a<>(tab+n2w 56)%w ->a<>(tab+n2w 72)%w -> a<>node_field_word nodes idx(n2w 0) -> memory t a=memory s a).
Proof.
intros Sep Ix T B I P Count Root Free Run.
pose proof (header_read_at s tab 24 (n2w 1) T (proj1 Count) (proj2 Count)) as Read.
rewrite count_site_shape in Run;destruct(returned_decl _ _ _ _ _ _ _ Run) as (v & last & V & Rest & ->).
cbn [count_rhs eval extra.OPT_MMAP] in V;rewrite Read in V;change (Some(ValWord(n2w 0))=Some v) in V;injection V as <-.
set(start:=set_var(strlit "count")(ValWord(n2w 0))s) in *.
assert(C:has_word start(strlit "count")(n2w 0)) by apply bind_same.
assert(Ts:has_word start(strlit "t")tab) by (apply bind_other;[discriminate|exact T]).
rewrite evaluate_eqn in Rest;cbn [evaluate_body] in Rest;rewrite fix_clock_evaluate in Rest.
rewrite(last_position_skips_shuffle start (n2w 0) ltac:(apply bind_other;[discriminate|exact P]) C) in Rest.
destruct(return_after_store _ _ _ _ _ _ Rest) as (u & Put & Repair).
destruct(stored_word start u _ (Var Local(strlit "count")) _ _ (increment_eval _ _ _ (n2w 24) Ts) C Put) as (_ & New & Frame).
pose proof(proj1(store_keeps_bindings _ _ _ _ Put)) as L.
pose proof(proj1(evaluate_invariants _ _ _ _ Put)) as D.
assert(R:leaf_table_slot u tab 56 idx) by (split;[rewrite D;exact(proj1 Root)|unfold gas_cell;rewrite Frame by frame_offsets;exact(proj2 Root)]).
assert(F0:leaf_table_slot u tab 72 free) by (split;[rewrite D;exact(proj1 Free)|unfold gas_cell;rewrite Frame by frame_offsets;exact(proj2 Free)]).
destruct(release_current_root u last tab nodes idx free cap ret Sep Ix ltac:(unfold has_word;rewrite L;exact Ts)
ltac:(unfold has_word;rewrite L;apply bind_other;[discriminate|exact B])
ltac:(unfold has_word;rewrite L;apply bind_other;[discriminate|exact I]) R F0 Repair)
as (Zero & Head & Link & Other).
split;[split;[change(memaddrs last (tab+n2w 24)%w);rewrite(proj1(evaluate_invariants _ _ _ _ Repair)),D;exact(proj1 Count)|]|split;[exact Zero|split;[exact Head|split;[exact Link|]]]].
- change(memory last (tab+n2w 24)%w=panSem.Word(n2w 0));rewrite Other;[exact New|frame_offsets|frame_offsets|exact(count_outside_nodes tab nodes cap idx (n2w 0) Sep Ix ltac:(reflexivity))].
- intros a A B' C' N;change(memory last a=memory s a);rewrite Other,Frame by assumption;reflexivity.
Qed.
End Qapl.

Module QbJU.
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
Import Qa1 QR9 QcG QgF QQ Qhx QaF QaO QT QU QtU Qxo QaB QN QTs QaI Qf4.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import QgB QfX Qkl QMG Qdw Qba QUN QDu QbB Qm4 QdG Qjt.
Import QaA3 Qcs.

Lemma leaf_break_binding {F} (s t:state 64 F) key :
key<>strlit "b" -> evaluate(leaf_body,s)=(Some panSem.Break,t) ->
FLOOKUP(locals t) key=FLOOKUP(locals s) key.
Proof.
intros Diff E.
let p:=eval cbv [leaf_body function_body guestFn_htab_find_leaf panLang.body] in leaf_body in change leaf_body with p in E.
rewrite evaluate_eqn in E;cbn [evaluate_body] in E.
lazymatch type of E with context[eval s ?e]=>destruct(eval s e) as [v|] end;try discriminate E.
destruct (bool_decide _) in E;try discriminate E.
lazymatch type of E with context[evaluate(Seq ?p ?q,?st)]=>set(inner:=st) in *;destruct(evaluate(Seq p q,inner)) as [r u] eqn:R in E end.
injection E as -> <-;rewrite evaluate_eqn in R;cbn [evaluate_body] in R;rewrite fix_clock_evaluate,(evaluate_eqn (If _ _ _)) in R;cbn [evaluate_body] in R.
lazymatch type of R with context[eval inner ?g]=>destruct(eval inner g) as [[[w]| | ]|] in R end;try discriminate R.
destruct(negb _) in R.
- rewrite (evaluate_eqn panLang.Break) in R;injection R as <-.
change (FLOOKUP (res_var (locals inner) (strlit "b",FLOOKUP (locals s) (strlit "b"))) key=FLOOKUP (locals s) key).
rewrite FLOOKUP_pan_res_var_thm;unfold inner;cbn [set_locals locals];rewrite FLOOKUP_UPDATE;repeat destruct(decide _);congruence.
- rewrite (evaluate_eqn panLang.Skip) in R;cbn [evaluate_body] in R.
exfalso;lazymatch type of R with evaluate(?q,_)=_=>exact(falls_through_sound q eq_refl _ _ _ R) end.
Qed.

Lemma leaf_walk_live {F} (s t:state 64 F) nodes bits live tag i :
ordered_nodes s nodes bits live tag -> has_word s (strlit "nodes") nodes ->
has_word s (strlit "keybits") bits -> has_word s (strlit "n") i -> live i ->
evaluate(leaf_loop,s)=(None,t) -> exists leaf,has_word t (strlit "n") leaf /\ live leaf.
Proof.
remember(clock s) as fuel;revert s i Heqfuel;induction fuel as [fuel IH] using (well_founded_induction N.lt_wf_0).
intros s i -> O B K I Live Run.
change leaf_loop with (While (cursor_guard(strlit "n")) leaf_body) in Run.
rewrite evaluate_eqn in Run;cbn [evaluate_body] in Run;rewrite fix_clock_evaluate in Run.
destruct(eval s (cursor_guard(strlit "n"))) as [[[w]| | ]|] in Run;try discriminate Run.
destruct(negb _) in Run;[|injection Run as <-;exists i;auto].
destruct(clock s=?0) eqn:Z in Run;try discriminate Run;apply N.eqb_neq in Z.
destruct(evaluate(leaf_body,dec_clock s)) as [res u] eqn:E in Run.
assert (Repeat:repeats_loop res=true -> exists child,live child /\ has_word u (strlit "n") child /\
ordered_nodes u nodes bits live tag /\ has_word u (strlit "nodes") nodes /\ has_word u (strlit "keybits") bits).
{ intro Rep;destruct(O _ Live) as (Tag & _ & Edges).
destruct(decide(tag i=bits)) as [Eq|Ne].
- destruct(leaf_child_step (dec_clock s) u nodes i bits (tag i) i i res B I K Tag ltac:(contradiction) E Rep) as (Diff & _);contradiction.
- destruct(Edges Ne) as (l & h & L & H & VL & VH & _).
destruct(leaf_child_step (dec_clock s) u nodes i bits (tag i) l h res B I K Tag ltac:(auto) E Rep) as (_ & [->| ->]).
all:lazymatch goal with |-context[set_var _ (ValWord ?child) _]=>exists child end;
split;[assumption|split;[apply bind_same|split;[exact O|split;apply bind_other;[discriminate|assumption|discriminate|assumption]]]].
}
assert(Step:clock u<clock s) by (pose proof(evaluate_clock _ _ _ _ E) as Cl;cbn [dec_clock set_clock clock] in Cl;lia).
destruct res as [r|];[destruct r|];try discriminate Run.
all:try solve[destruct(Repeat eq_refl) as (child & Valid & J & O' & B' & K');exact(IH _ Step u child eq_refl O' B' K' J Valid Run)].
injection Run as <-;exists i;split;[unfold has_word;rewrite(leaf_break_binding _ _ (strlit "n") ltac:(discriminate) E);exact I|exact Live].
Qed.

Import Qft QRA Qcf Qau QaT QaD.
Theorem lookup_live_result {F} (s t:state 64 F) tab bytes nodes root live tag ret :
has_word s (strlit "t") tab -> leaf_table_slot s tab 0 bytes -> leaf_table_slot s tab 40 nodes ->
leaf_table_slot s tab 56 root -> ordered_nodes s nodes (bytes*n2w 8)%w live tag -> live root ->
evaluate(function_body guestFn_htab_find_leaf,s)=(Some(panSem.Return ret),t) ->
exists i,ret=ValWord i /\ live i.
Proof.
intros T [D0 H0] [D40 H40] [D56 H56] O Live E.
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
destruct(leaf_walk_live entry u nodes (bytes*n2w 8)%w live tag root O
ltac:(apply bind_other;[discriminate|apply bind_same]) ltac:(apply bind_other;[discriminate|apply bind_other;[discriminate|apply bind_same]])
(bind_same _ _ _) Live Loop) as (leaf & L & Valid).
rewrite evaluate_eqn in End;cbn [evaluate_body eval] in End;rewrite L in End;destruct(_<=?_) in End;[injection End as <- _;exists leaf;auto|discriminate End].
Qed.
End QbJU.

Module Qcs4.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qda QaB QT QN QU Qaj Qdj Qaq Qac QaT Qat Qhx Qft QaM.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Import QkD QgB QY QaC Qcs.
Import asm.
Import QGc QoE QaI Qhz.
Import QGF Qgu.
Import Qdw.
Import Qba.
Import QH6.
Import QDu QQ QcG QbB QaF QaO QfG.
Import QuX QJ QGX.
Import Qak5 QbxE.
Import Qad QaD Qkl Qrc.
Import QbFm.
Import Qapl QbJU QfX Qac.
Lemma passed_delete_guard {F} g p (s t:state 64 F):
evaluate(Seq(If g (panLang.Return(panLang.Const(n2w 0))) panLang.Skip)p,s)=(Some(panSem.Return(ValWord(n2w 1))),t) ->
evaluate(p,s)=(Some(panSem.Return(ValWord(n2w 1))),t).
Proof.
intro E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite fix_clock_evaluate,(evaluate_eqn (If _ _ _)) in E;
cbn [evaluate_body] in E;destruct (eval s g) as [[[v]| | ]|];try discriminate E;destruct(negb _) in E.
- rewrite(evaluate_eqn (panLang.Return _)) in E;cbn [evaluate_body eval] in E;destruct(_<=?_) in E;discriminate E.
- rewrite(evaluate_eqn panLang.Skip) in E;exact E.
Qed.

Theorem singleton_deletion_site {F} (s t:state 64 F) tab nodes root bytes pos:
code s=guest_table ->has_word s(strlit "t")tab ->leaf_table_slot s tab 0 bytes ->
leaf_table_slot s tab 40 nodes ->leaf_table_slot s tab 56 root ->
ordered_nodes s nodes (bytes*n2w 8)%w (fun i=>i=root) (fun _=>(bytes*n2w 8)%w) ->
node_link s nodes root 16 pos ->
evaluate(function_body guestFn_htab_del,s)=(Some(panSem.Return(ValWord(n2w 1))),t) ->
exists (entry fin:state 64 F),state_frame entry=state_frame s /\ state_frame fin=state_frame t /\
has_word entry(strlit "t")tab /\has_word entry(strlit "leaf")root /\has_word entry(strlit "nodes")nodes /\
has_word entry(strlit "pos")pos /\evaluate(count_stage,entry)=(Some(panSem.Return(ValWord(n2w 1))),fin).
Proof.
intros Code T Len Ns Root Tree Pos Run.
destruct(returned_decl _ _ _ _ _ _ _ Run) as (len & last1 & _ & R1 & ->).
destruct(returned_decl _ _ _ _ _ _ _ R1) as (stride & last2 & _ & R2 & ->).
lazymatch type of R2 with evaluate(_,?st)=_=>set(before:=st) in * end.
assert(Tb:has_word before(strlit "t")tab) by (unfold before,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact T).
destruct(returned_bind_state _ _ _ _ _ _ _ _ R2) as (vs & b & ls & rt & val & z & u & A & L & Call & Tail & ->).
cbn [extra.OPT_MMAP eval] in A;rewrite Tb in A;destruct(FLOOKUP(locals before)(strlit "key"));[injection A as <-|discriminate].
assert(Fn:FLOOKUP guest_table(strlit "htab_find_leaf")=Some([(strlit "t",One);(strlit "key",One)],(function_body guestFn_htab_find_leaf,One))) by (vm_compute;reflexivity).
unfold lookup_code in L;change(code before) with (code s) in L;rewrite Code,Fn in L;destruct(_ && _)%bool in L;[|discriminate L].
injection L as Bdy Env Shape;subst b ls rt.
lazymatch type of Call with evaluate(_,?st)=_=>set(findst:=st) in * end.
destruct(lookup_live_result findst z tab bytes nodes root (fun i=>i=root) (fun _=>(bytes*n2w 8)%w) val eq_refl Len Ns Root Tree eq_refl Call) as (i & -> & ->).
pose proof(leaf_preserves_frame findst z _ Code Call) as F1.
apply passed_delete_guard in Tail.
destruct(returned_decl _ _ _ _ _ _ _ Tail) as (keys & last3 & _ & K & ->).
lazymatch type of K with evaluate(_,?st)=_=>set(keyed:=st) in * end.
assert(Tk:has_word keyed(strlit "t")tab) by (unfold keyed,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Tb).
assert(Ik:has_word keyed(strlit "leaf")root) by (unfold keyed,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
destruct(returned_bind_state _ _ _ _ _ _ _ _ K) as (args & body & env & shape & result & cmp & out & _ & Look & Compare & Body & ->).
assert(Fn2:FLOOKUP guest_table(strlit "memeq")=Some([(strlit "a",One);(strlit "b",One);(strlit "n",One)],(function_body guestFn_memeq,One))) by(vm_compute;reflexivity).
assert(Ck:code keyed=guest_table) by (change(code z=guest_table);rewrite(evaluate_code_invariant _ _ _ _ Call);exact Code).
unfold lookup_code in Look;rewrite Ck,Fn2 in Look;destruct(_ && _)%bool in Look;[|discriminate Look].
injection Look as Bdy Env Shape;subst body env shape.
lazymatch type of Compare with evaluate(_,?st)=_=>set(cmpentry:=st) in * end.
pose proof(comparison_preserves_frame cmpentry cmp _ Ck Compare) as F2.
apply passed_delete_guard in Body.
lazymatch type of Body with evaluate(_,?st)=_=>set(compared:=st) in * end.
assert(Fr:state_frame compared=state_frame s) by (change(state_frame cmp=state_frame s);rewrite F2;exact F1).
assert(Mem:memory compared=memory s) by exact(f_equal (@memory 64 F) Fr).
assert(Dom:memaddrs compared=memaddrs s) by exact(f_equal (@memaddrs 64 F) Fr).
assert(Tc:has_word compared(strlit "t")tab) by (apply bind_other;[discriminate|exact Tk]).
assert(Ic:has_word compared(strlit "leaf")root) by (apply bind_other;[discriminate|exact Ik]).
destruct(returned_decl _ _ _ _ _ _ _ Body) as (ptr & last & Read & More & ->).
change(eval compared (table_arg 40)=Some ptr) in Read.
assert(Ptr:leaf_table_slot compared tab 40 nodes) by (unfold leaf_table_slot,gas_cell;rewrite Mem,Dom;exact Ns).
rewrite(header_read_at _ _ _ _ Tc (proj1 Ptr) (proj2 Ptr)) in Read;injection Read as <-.
set(pre:=set_var(strlit "nodes")(ValWord nodes)compared) in *.
destruct(returned_decl _ _ _ _ _ _ _ More) as (p & fin & ReadPosition & Final & ->).
assert(Ip:has_word pre(strlit "leaf")root) by (apply bind_other;[discriminate|exact Ic]).
assert(P:node_link pre nodes root 16 pos) by (unfold node_link;change(memory pre) with (memory compared);rewrite Mem;exact Pos).
destruct p as [[w]| | ];[| |];pose proof(loaded_link pre (strlit "leaf") nodes root 16 pos _ (bind_same _ _ _) Ip P ReadPosition) as Eq;try discriminate Eq.
injection Eq as ->.
exists(set_var(strlit "pos")(ValWord pos)pre),fin;split;[exact Fr|split;[reflexivity|]].
split;[apply bind_other;[discriminate|apply bind_other;[discriminate|exact Tc]]|split;[apply bind_other;[discriminate|exact Ip]|split;[apply bind_other;[discriminate|apply bind_same]|split;[apply bind_same|exact Final]]]].
Qed.
End Qcs4.

Module QJk.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qda QaB QT QN QU Qaj Qdj Qaq Qac QaT Qat Qhx Qft QaM.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Import QkD QgB QY QaC Qcs.
Import asm.
Import QGc QoE QaI Qhz.
Import QGF Qgu.
Import Qdw.
Import Qba.
Import QH6.
Import QDu QQ QcG QbB QaF QaO QfG.
Import QuX QJ QGX.
Import Qak5 QbxE.
Import Qad QaD Qkl Qrc.
Import QbFm.
Import Qapl QbJU QfX Qac.
Import Qcs4.
Theorem public_singleton_removed {F} (s t:state 64 F) tab nodes root bytes free cap:
code s=guest_table ->has_word s(strlit "t")tab ->nodes_separate tab nodes cap ->w2n root<=cap ->
leaf_table_slot s tab 0 bytes ->leaf_table_slot s tab 40 nodes ->leaf_table_slot s tab 56 root ->
leaf_table_slot s tab 24 (n2w 1) ->leaf_table_slot s tab 72 free ->
ordered_nodes s nodes (bytes*n2w 8)%w (fun i=>i=root) (fun _=>(bytes*n2w 8)%w) ->
node_link s nodes root 16 (n2w 0) ->
evaluate(function_body guestFn_htab_del,s)=(Some(panSem.Return(ValWord(n2w 1))),t) ->
leaf_table_slot t tab 24 (n2w 0) /\leaf_table_slot t tab 56 (n2w 0) /\leaf_table_slot t tab 72 root /\
node_link t nodes root 0 free /\
(forall a,a<>(tab+n2w 24)%w ->a<>(tab+n2w 56)%w ->a<>(tab+n2w 72)%w ->a<>node_field_word nodes root(n2w 0) ->memory t a=memory s a).
Proof.
intros Code T Sep Ix Len Ns Root Count Free O Pos Run.
destruct(singleton_deletion_site s t tab nodes root bytes (n2w 0) Code T Len Ns Root O Pos Run)
as (entry & fin & FE & FT & Te & Le & Ne & Pe & Stage).
pose proof(f_equal (@memory 64 F) FE:memory entry=memory s) as ME.
pose proof(f_equal (@memaddrs 64 F) FE:memaddrs entry=memaddrs s) as DE.
pose proof(f_equal (@memory 64 F) FT:memory fin=memory t) as MT.
pose proof(f_equal (@memaddrs 64 F) FT:memaddrs fin=memaddrs t) as DT.
assert(At:forall off w,leaf_table_slot s tab off w -> leaf_table_slot entry tab off w)
by(unfold leaf_table_slot,gas_cell;intros;rewrite ME,DE;assumption).
pose proof(remove_last_root entry fin tab nodes root free cap _ Sep Ix Te Ne Le Pe
(At _ _ Count) (At _ _ Root) (At _ _ Free) Stage) as Removed.
unfold leaf_table_slot,node_link,gas_cell in *;rewrite MT,DT,ME in Removed;exact Removed.
Qed.
End QJk.

Module QapV.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qda QaB QT QN QU Qaj Qdj Qaq Qac QaT Qat Qhx Qft QaM.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Import QkD QgB QY QaC Qcs.
Import asm.
Import QGc QoE QaI Qhz.
Import QGF Qgu.
Import Qdw.
Import Qba.
Import QH6.
Import QDu QQ QcG QbB QaF QaO QfG.
Import QuX QJ QGX.
Import Qak5 QbxE.
Import Qad QaD Qkl Qrc.
Import QbFm.
Import Qdt Qapl.
Definition order_index_expr key:exp 64:=Op Add [Var Local(strlit "order");Panop Mul [Var Local key;panLang.Const(n2w 8)]].
Lemma order_index_eval {F} (s:state 64 F) order key i:
has_word s(strlit "order")order ->has_word s key i ->
eval s(order_index_expr key)=Some(ValWord(order_slot order i)).
Proof.
intros O I;cbn [order_index_expr eval extra.OPT_MMAP];rewrite O,I;
change(Some(ValWord(order+((i*n2w 8)+n2w 0))%w)=Some(ValWord(order_slot order i)));rewrite (proj1 WORD_ADD_0);reflexivity.
Qed.
Definition shuffle_updates:=match count_shuffle with If _ (Dec _ _ _ (Dec _ _ _ p)) _=>p|_=>panLang.Skip end.
Definition shuffle_moved:=Dec (strlit "moved") One (panLang.Load One (order_index_expr (strlit "count"))) shuffle_updates.
Definition shuffle_arm:=Dec (strlit "order") One (table_arg 48) shuffle_moved.
Lemma shuffle_shape:count_shuffle=If (Cmp NotEqual (Var Local(strlit "pos"))(Var Local(strlit "count"))) shuffle_arm panLang.Skip.
Proof. reflexivity. Qed.

Lemma shuffle_table_words {F} (s t:state 64 F) tab nodes order pos last moved:
has_word s(strlit "t")tab -> has_word s(strlit "nodes")nodes -> has_word s(strlit "pos")pos ->
has_word s(strlit "count")last ->leaf_table_slot s tab 48 order ->
memory s(order_slot order last)=panSem.Word moved ->
evaluate(count_shuffle,s)=(None,t) ->
forall addr,(addr<>order_slot order pos ->addr<>node_field_word nodes moved(n2w 16) ->memory t addr=memory s addr) /\
(memory t addr=memory s addr \/memory t addr=panSem.Word pos \/memory t addr=panSem.Word moved).
Proof.
intros T B P C [D Ord] Old Run cell.
destruct(decide(pos=last)) as [->|Ne].
{ rewrite(last_position_skips_shuffle s last P C) in Run;injection Run as <-;auto. }
rewrite shuffle_shape,evaluate_eqn in Run;cbn [evaluate_body eval] in Run;rewrite P,C in Run;cbn [ValWord word_cmp] in Run.
destruct(bool_decide(pos=last)) eqn:E;[apply bool_decide_spec in E;contradiction|].
change(evaluate(shuffle_arm,s)=(None,t)) in Run.
destruct(normal_decl _ _ _ _ _ _ Run) as (ptr & fin & Read & Next & ->).
change(eval s(table_arg 48)=Some ptr) in Read;rewrite(header_read_at _ _ _ _ T D Ord) in Read;injection Read as <-.
set(one:=set_var(strlit "order")(ValWord order)s) in *.
destruct(normal_decl _ _ _ _ _ _ Next) as (v & out & Read & Stores & ->).
assert(Co:has_word one(strlit "count")last) by(apply bind_other;[discriminate|exact C]).
change(eval one (panLang.Load One(order_index_expr(strlit "count")))=Some v) in Read.
cbn [eval] in Read;rewrite(order_index_eval one order _ last (bind_same _ _ _) Co) in Read.
cbn [ValWord mem_load mem_load_f is_wf_shape] in Read;destruct(classical_dec _) in Read;try discriminate Read.
change(memory one) with (memory s) in Read;rewrite Old in Read;injection Read as <-.
set(two:=set_var(strlit "moved")(ValWord moved)one) in *.
assert(O:has_word two(strlit "order")order) by(apply bind_other;[discriminate|apply bind_same]).
assert(P2:has_word two(strlit "pos")pos) by(repeat (apply bind_other;[discriminate|]);exact P).
assert(B2:has_word two(strlit "nodes")nodes) by(repeat (apply bind_other;[discriminate|]);exact B).
rewrite evaluate_eqn in Stores;cbn [shuffle_updates count_shuffle count_stage site function_body guestFn_htab_del panLang.body evaluate_body] in Stores;rewrite fix_clock_evaluate in Stores.
change (set_var(strlit "moved")(Val(Word moved))one) with two in Stores.
lazymatch type of Stores with context[evaluate(?q,two)]=>destruct(evaluate(q,two)) as [[rr|] u] eqn:First in Stores end;try discriminate Stores.
destruct(stored_word two u _ (Var Local(strlit "moved")) _ _ (order_index_eval two order _ pos O P2) (bind_same _ _ _) First) as (_ & Written & Rest).
pose proof(proj1(store_keeps_bindings _ _ _ _ First)) as L.
assert(Bu:has_word u(strlit "nodes")nodes) by(unfold has_word;rewrite L;exact B2).
assert(Mu:has_word u(strlit "moved")moved) by(unfold has_word;rewrite L;exact(bind_same one _ _)).
assert(Pu:has_word u(strlit "pos")pos) by(unfold has_word;rewrite L;exact P2).
destruct(stored_word u out _ (Var Local(strlit "pos")) _ _ (node_field_eval u _ _ _ (n2w 16) Bu Mu) Pu Stores) as (_ & Second & Frame).
split;[intros A B';change(memory out cell=memory s cell);rewrite Frame,Rest by assumption;reflexivity|].
change(memory out cell=memory s cell \/memory out cell=Word pos \/memory out cell=Word moved).
destruct(decide(cell=node_field_word nodes moved(n2w 16))) as [->|Other];[auto|rewrite Frame by exact Other].
destruct(decide(cell=order_slot order pos)) as [->|Diff];[auto|rewrite Rest by exact Diff;left;reflexivity].
Qed.
End QapV.

Module QhM.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qda QaB QT QN QU Qaj Qdj Qaq Qac QaT Qat Qhx Qft QaM.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Import QkD QgB QY QaC Qcs.
Import asm.
Import QGc QoE QaI Qhz.
Import QGF Qgu.
Import Qdw.
Import Qba.
Import QH6.
Import QDu QQ QcG QbB QaF QaO QfG.
Import QuX QJ QGX.
Import Qak5 QbxE.
Definition node_word {F} (s:state 64 F) nodes i off:word 64:=
match memory s(node_field_word nodes i(n2w off)) with Word w=>w end.
Lemma node_word_link {F} (s:state 64 F) nodes i off:
node_link s nodes i off (node_word s nodes i off).
Proof. unfold node_link,node_word;destruct(memory s _);reflexivity. Qed.
Definition check_skips (tab nodes i:word 64) off:=bool_decide((tab+n2w 24)%w<>node_field_word nodes i(n2w off)).
Definition check_repair {F} (s:state 64 F) tab nodes leaf (test:word 64):bool:=
check_skips tab nodes leaf 0 &&
(negb(bool_decide(test=n2w 0)) ||
let p:=node_word s nodes leaf 0 in let g:=node_word s nodes p 0 in
let l:=node_word s nodes p 8 in let sib:=if bool_decide(l=leaf) then node_word s nodes p 16 else l in
check_skips tab nodes sib 0 && check_skips tab nodes g 8 && check_skips tab nodes g 16 && check_skips tab nodes p 0).
Lemma check_repair_sound {F} (s t:state 64 F) tab nodes leaf test v:
has_word s(strlit "t")tab ->has_word s(strlit "nodes")nodes ->has_word s(strlit "leaf")leaf ->
eval s root_test=Some(ValWord test) ->check_repair s tab nodes leaf test=true ->
evaluate(delete_links,s)=(Some(panSem.Return v),t) ->gas_cell t tab 24=gas_cell s tab 24.
Proof.
intros T B L G Safe Run;unfold check_repair in Safe;apply Bool.andb_true_iff in Safe as [Leaf Other].
unfold check_skips in Leaf;apply bool_decide_spec in Leaf.
destruct(negb(bool_decide(test=n2w 0))) eqn:D.
- exact(root_repair_count s t tab leaf _ test v T L (node_field_eval s _ _ _ (n2w 0) B L) Leaf G D Run).
- cbn [orb] in Other.
eapply release_skips_count;[exact Leaf| |exact T|exact B|exact L|apply node_word_link|apply node_word_link|apply node_word_link|apply node_word_link|exact G|exact D|exact Run].
repeat rewrite Bool.andb_true_iff in Other;unfold check_skips in Other;repeat rewrite bool_decide_spec in Other.
unfold skips_repair;tauto.
Qed.
End QhM.

Module QaQG.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qda QaB QT QN QU Qaj Qdj Qaq Qac QaT Qat Qhx Qft QaM.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Import QkD QgB QY QaC Qcs.
Import asm.
Import QGc QoE QaI Qhz.
Import QGF Qgu.
Import Qdw.
Import Qba.
Import QH6.
Import QDu QQ QcG QbB QaF QaO QfG.
Import QuX QJ QGX.
Import QhM Qak5.
Lemma bounded_skip_check tab nodes cap i off:nodes_separate tab nodes cap ->w2n i<=cap ->off<32 ->
check_skips tab nodes i off=true.
Proof.
intros Sep I O;apply bool_decide_spec;apply(count_outside_nodes tab nodes cap);[exact Sep|exact I|].
rewrite w2n_n2w,N.mod_small;[exact O|change(off<18446744073709551616);lia].
Qed.
Theorem bounded_links_check {F} (s:state 64 F) tab nodes leaf test cap:
nodes_separate tab nodes cap ->w2n leaf<=cap ->
(test=n2w 0 ->let p:=node_word s nodes leaf 0 in let g:=node_word s nodes p 0 in
let l:=node_word s nodes p 8 in let sib:=if bool_decide(l=leaf) then node_word s nodes p 16 else l in
w2n p<=cap /\w2n g<=cap /\w2n sib<=cap) ->check_repair s tab nodes leaf test=true.
Proof.
intros Sep Leaf Bounds;unfold check_repair;apply Bool.andb_true_iff;split;[apply(bounded_skip_check _ _ cap);[exact Sep|exact Leaf|lia]|].
destruct(bool_decide(test=n2w 0)) eqn:E;[apply bool_decide_spec in E|reflexivity].
cbn [negb orb];destruct(Bounds E) as (P & G & S).
repeat rewrite Bool.andb_true_iff;repeat split;apply(bounded_skip_check _ _ cap);assumption || lia.
Qed.
End QaQG.

Module Qah6.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qda QaB QT QN QU Qaj Qdj Qaq Qac QaT Qat Qhx Qft QaM.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Import QkD QgB QY QaC Qcs.
Import asm.
Import QGc QoE QaI Qhz.
Import QGF Qgu.
Import Qdw.
Import Qba.
Import QH6.
Import QDu QQ QcG QbB QaF QaO QfG.
Import QuX QJ QGX.
Import QhM.
Definition repair_choice:=match delete_links with Seq p _=>p|_=>panLang.Skip end.
Lemma successful_repair_inputs {F} (s t:state 64 F) v:evaluate(delete_links,s)=(Some(panSem.Return v),t) ->
exists nodes leaf test,has_word s(strlit "nodes")nodes /\has_word s(strlit "leaf")leaf /\eval s root_test=Some(ValWord test).
Proof.
intros Run;change(evaluate(Seq repair_choice release_leaf,s)=(Some(panSem.Return v),t)) in Run.
rewrite(evaluate_eqn(Seq _ _)) in Run;cbn [evaluate_body] in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(repair_choice,s)) as [[out|] u] eqn:C in Run.
{ injection Run as -> <-;exfalso;exact(falls_through_sound repair_choice eq_refl _ _ _ C). }
assert(G:exists w,eval s root_test=Some(ValWord w)).
{ change(evaluate(If root_test (panLang.Store(increment(strlit "t")(n2w 56))(panLang.Const(n2w 0)))nonroot_repair,s)=(None,u)) in C.
rewrite(evaluate_eqn(If _ _ _)) in C;cbn [evaluate_body] in C.
destruct(eval s root_test) as [[[w]| | ]|] eqn:G;try discriminate C;exists w;reflexivity. }
destruct G as [test G];destruct(return_after_store _ _ _ _ _ _ Run) as (x & Store & _).
assert(Inputs:exists nodes leaf,has_word u(strlit "nodes")nodes /\has_word u(strlit "leaf")leaf).
{ change(evaluate(panLang.Store(node_field_address (strlit "leaf")(n2w 0))(table_arg 72),u)=(None,x)) in Store.
rewrite evaluate_eqn in Store;cbn [evaluate_body node_field_address eval extra.OPT_MMAP] in Store.
destruct(FLOOKUP(locals u)(strlit "nodes")) as [[[nodes]| | ]|] eqn:N;
destruct(FLOOKUP(locals u)(strlit "leaf")) as [[[leaf]| | ]|] eqn:L;try discriminate Store.
exists nodes,leaf;auto. }
destruct Inputs as (nodes & leaf & N & L);exists nodes,leaf,test;split;[|split;[|exact G]];
unfold has_word in *;[rewrite <-(framed_sound(strlit "nodes") repair_choice eq_refl s u None C I)|rewrite <-(framed_sound(strlit "leaf") repair_choice eq_refl s u None C I)];assumption.
Qed.
End Qah6.

Module QiU.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qda QaB QT QN QU Qaj Qdj Qaq Qac QaT Qat Qhx Qft QaM.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Import QkD QgB QY QaC Qcs.
Import asm.
Import QGc QoE QaI Qhz.
Import QGF Qgu.
Import Qdw.
Import Qba.
Import QH6.
Import QDu QQ QcG QbB QaF QaO QfG.
Import QuX QJ QGX.
Import Qak5 QbxE.
Import Qad QaD Qkl Qrc.
Import QbFm.
Import Qdt Qapl.
Import Qae QapV QaQG QhM.
Lemma order_slot_unsigned (order pos:word 64) cap:
w2n order+(cap+1)*8<=w2n heap_limit ->w2n pos<=cap ->
w2n(order_slot order pos)=w2n order+w2n pos*8.
Proof.
intros Room Ix;change(w2n order+(cap+1)*8<=2952790016) in Room.
unfold order_slot,word_add,word_mul;rewrite !w2n_n2w;change(w2n(n2w 8:word 64)) with 8;
change(dimword 64) with 18446744073709551616;repeat rewrite N.mod_small by lia;reflexivity.
Qed.
Lemma compacted_node_separate tab nodes order cap i moved pos off:
array_ranges tab nodes order cap ->w2n i<=cap ->w2n moved<=cap ->w2n pos<=cap ->off<32 ->
node_field_word nodes i(n2w off)<>order_slot order pos /\
(off<>16 ->node_field_word nodes i(n2w off)<>node_field_word nodes moved(n2w 16)).
Proof.
intros (Lo & NR & OR) Ix M P O.
assert(Fit:w2n nodes+(cap+1)*32<=dimword 64) by(pose proof(w2n_lt order);lia).
assert(Of:w2n(n2w off:word 64)=off) by(rewrite w2n_n2w,N.mod_small;[reflexivity|change(dimword 64) with 18446744073709551616;lia]).
assert(A:w2n(node_field_word nodes i(n2w off))=w2n nodes+w2n i*32+off) by(rewrite(bounded_node_field nodes i(n2w off) cap Fit Ix ltac:(lia)),Of;reflexivity).
split.
- intro Eq;apply(f_equal w2n) in Eq;rewrite A,(order_slot_unsigned order pos cap OR P) in Eq;lia.
- intros Ne Eq;apply(f_equal w2n) in Eq;rewrite A,(bounded_node_field nodes moved(n2w 16) cap Fit M ltac:(reflexivity)) in Eq.
change(w2n(n2w 16:word 64)) with 16 in Eq;destruct(N.lt_trichotomy (w2n i) (w2n moved)) as [Less|[Same|More]];lia.
Qed.
Definition selected_links_fit {F} (s:state 64 F) nodes leaf cap :=
let p:=node_word s nodes leaf 0 in let g:=node_word s nodes p 0 in let l:=node_word s nodes p 8 in
let sib:=if bool_decide(l=leaf) then node_word s nodes p 16 else l in
w2n p<=cap /\ w2n g<=cap /\ w2n sib<=cap.
Theorem compacted_links_fit {F} (s t:state 64 F) tab nodes order pos last moved leaf cap:
array_ranges tab nodes order cap ->w2n pos<=cap ->w2n moved<=cap ->w2n leaf<=cap ->
has_word s(strlit "t")tab ->has_word s(strlit "nodes")nodes ->has_word s(strlit "pos")pos ->has_word s(strlit "count")last ->
leaf_table_slot s tab 48 order ->memory s(order_slot order last)=panSem.Word moved ->
selected_links_fit s nodes leaf cap -> evaluate(count_shuffle,s)=(None,t) ->
selected_links_fit t nodes leaf cap.
Proof.
intros R P M I T B L C Ord Last Old Run.
pose proof(shuffle_table_words s t tab nodes order pos last moved T B L C Ord Last Run) as Changed.
assert(Same:forall i off,w2n i<=cap ->off<32 ->off<>16 ->node_word t nodes i off=node_word s nodes i off).
{ intros i off Ix Small Ne;destruct(compacted_node_separate _ _ _ _ _ _ _ _ R Ix M P Small) as (A & D).
unfold node_word;rewrite(proj1(Changed _) A (D Ne));reflexivity. }
unfold selected_links_fit in *;cbv zeta in *.
rewrite(Same leaf 0 I ltac:(reflexivity) ltac:(discriminate)).
set(p:=node_word s nodes leaf 0) in *;destruct Old as (Parent & Grand & Sibling).
rewrite(Same p 0 Parent ltac:(reflexivity) ltac:(discriminate)),(Same p 8 Parent ltac:(reflexivity) ltac:(discriminate)).
split;[exact Parent|split;[exact Grand|]].
destruct(bool_decide(node_word s nodes p 8=leaf));[|exact Sibling].
destruct(proj2(Changed(node_field_word nodes p(n2w 16)))) as [Eq|[Eq|Eq]];unfold node_word in *;rewrite Eq;assumption.
Qed.
End QiU.

Module Qcg9.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qda QaB QT QN QU Qaj Qdj Qaq Qac QaT Qat Qhx Qft QaM.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Import QkD QgB QY QaC Qcs.
Import asm.
Import QGc QoE QaI Qhz.
Import QGF Qgu.
Import Qdw.
Import Qba.
Import QH6.
Import QDu QQ QcG QbB QaF QaO QfG.
Import QuX QJ QGX.




Fixpoint bounded_write_block (keys:list mlstring)(p:prog 64):bool:=
match p with Seq a b|If _ a b=>bounded_write_block keys a && bounded_write_block keys b
|panLang.Store _ (Var Local k)=>List.existsb(fun x=>bool_decide(k=x))keys
|panLang.Return _|panLang.Skip=>true|_=>false end.
End Qcg9.

Module Qcs5.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qda QaB QT QN QU Qaj Qdj Qaq Qac QaT Qat Qhx Qft QaM.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Import QkD QgB QY QaC Qcs.
Import asm.
Import QGc QoE QaI Qhz.
Import QGF Qgu.
Import Qdw.
Import Qba.
Import QH6.
Import QDu QQ QcG QbB QaF QaO QfG.
Import QuX QJ QGX.
Import QbxE.
Import Qad QaD Qkl Qrc.
Import QbFm.
Import Qdt Qapl.
Import Qae QapV QaQG QhM.
Import Qah6 QiU Qcg9 Qak5.
Theorem multi_entry_count_stage {F} (s t:state 64 F) tab nodes order pos current moved leaf root cap ret:
array_ranges tab nodes order cap ->w2n pos<=cap ->w2n moved<=cap ->w2n leaf<=cap ->
has_word s(strlit "t")tab ->has_word s(strlit "nodes")nodes ->has_word s(strlit "leaf")leaf ->has_word s(strlit "pos")pos ->
leaf_table_slot s tab 48 order ->leaf_table_slot s tab 56 root ->leaf_table_slot s tab 24 current ->
memory s(order_slot order (current-n2w 1)%w)=panSem.Word moved ->
(leaf<>root ->selected_links_fit s nodes leaf cap) ->
evaluate(count_stage,s)=(Some(panSem.Return ret),t) ->
leaf_table_slot t tab 24 (current-n2w 1)%w.
Proof.
intros R P M I T B L Pos Ord Root Count Last Bounds Run.
pose proof R as (Lo & NR & OR).
assert(Sep:nodes_separate tab nodes cap) by (unfold nodes_separate;pose proof(w2n_lt order);split;[lia|split;[lia|auto]]).
pose proof(header_read_at s tab 24 current T (proj1 Count) (proj2 Count)) as Read.
rewrite count_site_shape in Run;destruct(returned_decl _ _ _ _ _ _ _ Run) as (v & fin & V & Rest & ->).
cbn [count_rhs eval extra.OPT_MMAP] in V;rewrite Read in V;injection V as <-.
set(last:=(current-n2w 1)%w) in *;set(start:=set_var(strlit "count")(ValWord last)s) in *.
assert(Ts:has_word start(strlit "t")tab) by(apply bind_other;[discriminate|exact T]).
assert(Bs:has_word start(strlit "nodes")nodes) by(apply bind_other;[discriminate|exact B]).
assert(Ps:has_word start(strlit "pos")pos) by(apply bind_other;[discriminate|exact Pos]).
assert(Cs:has_word start(strlit "count")last) by apply bind_same.
rewrite evaluate_eqn in Rest;cbn [evaluate_body] in Rest;rewrite fix_clock_evaluate in Rest.
destruct(evaluate(count_shuffle,start)) as [[r|] u] eqn:Sh in Rest.
{ injection Rest as -> ->;exfalso;exact(falls_through_sound count_shuffle eq_refl _ _ _ Sh). }
assert(Kept:forall k w,has_word start k w -> framed k count_shuffle=true ->has_word u k w).
{ intros k w H Safe;unfold has_word;rewrite(framed_sound k count_shuffle Safe _ _ _ Sh Logic.I);exact H. }
assert(Tu:has_word u(strlit "t")tab) by exact(Kept _ _ Ts eq_refl).
destruct(return_after_store _ _ _ _ _ _ Rest) as (z & Put & Repair).
destruct(stored_word u z _ (Var Local(strlit "count")) _ _ (increment_eval u _ _ (n2w 24) Tu) (Kept _ _ Cs eq_refl) Put) as (_ & Written & Other).
pose proof(proj1(store_keeps_bindings _ _ _ _ Put)) as Loc.
assert(Tz:has_word z(strlit "t")tab) by (unfold has_word;rewrite Loc;exact Tu).
assert(Bz:has_word z(strlit "nodes")nodes) by (unfold has_word;rewrite Loc;exact(Kept _ _ Bs eq_refl)).
assert(Lz:has_word z(strlit "leaf")leaf) by (unfold has_word;rewrite Loc;exact(Kept (strlit "leaf") leaf ltac:(apply bind_other;[discriminate|exact L]) eq_refl)).
assert(Dz:memaddrs z=memaddrs s) by(rewrite(proj1(evaluate_invariants _ _ _ _ Put)),(proj1(evaluate_invariants _ _ _ _ Sh));reflexivity).
assert(Rz:leaf_table_slot z tab 56 root).
{ split;[rewrite Dz;exact(proj1 Root)|unfold gas_cell;rewrite Other by frame_offsets].
rewrite(proj1(shuffle_table_words start u tab nodes order pos last moved Ts Bs Ps Cs Ord Last Sh _)).
- exact(proj2 Root).
- intro Eq;apply(f_equal w2n) in Eq;rewrite (order_slot_unsigned order pos cap OR P) in Eq;
unfold word_add in Eq;rewrite w2n_n2w in Eq;change(w2n(n2w 56:word 64)) with 56 in Eq;
change(dimword 64) with 18446744073709551616 in *;pose proof(w2n_lt order);rewrite N.mod_small in Eq by lia;lia.
- exact(header_outside_nodes tab nodes cap moved(n2w 16) 56 Sep M ltac:(reflexivity) ltac:(reflexivity)). }
destruct(successful_repair_inputs z fin ret Repair) as (bn & id & test & BB & LL & G).
unfold has_word in BB,LL;rewrite Bz in BB;rewrite Lz in LL;injection BB as <-;injection LL as <-.
assert(Safe:check_repair z tab nodes leaf test=true).
{ apply(bounded_links_check z tab nodes leaf test cap Sep I);intro Zero.
assert(Ne:leaf<>root) by (intros <-;rewrite(test_current_root z tab leaf Tz Lz Rz) in G;rewrite Zero in G;discriminate).
pose proof(compacted_links_fit start u tab nodes order pos last moved leaf cap R P M I Ts Bs Ps Cs Ord Last (Bounds Ne) Sh) as Old.
assert(K:forall i off,w2n i<=cap ->off<32 ->node_word z nodes i off=node_word u nodes i off).
{ intros i off Ix Small;unfold node_word;rewrite Other;[reflexivity|intro Eq;pose proof(bounded_skip_check tab nodes cap i off Sep Ix Small) as H;unfold check_skips in H;apply bool_decide_spec in H;congruence]. }
change(selected_links_fit z nodes leaf cap);unfold selected_links_fit in *;cbv zeta in *.
rewrite(K leaf 0 I ltac:(reflexivity));set(p:=node_word u nodes leaf 0) in *.
destruct Old as (Bound & GBound & SBound);rewrite(K p 0 Bound ltac:(reflexivity)),(K p 8 Bound ltac:(reflexivity)),(K p 16 Bound ltac:(reflexivity));auto. }
split;[change(memaddrs fin (tab+n2w 24)%w);rewrite(proj1(evaluate_invariants _ _ _ _ Repair)),Dz;exact(proj1 Count)|].
change(gas_cell fin tab 24=Word last);rewrite(check_repair_sound z fin tab nodes leaf test ret Tz Bz Lz G Safe Repair);exact Written.
Qed.
End Qcs5.

Module QIk.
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
Import Qa1 QR9 QcG QgF QQ Qhx QaF QaO QT QU QtU Qxo QaB QN QTs QaI Qf4.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import QgB QfX Qkl QMG Qdw Qba QUN QDu QbB Qm4 QdG Qjt.
Import QaA3 Qcs.

Import QbJU.
Lemma break_at_leaf_tag {F} (s t:state 64 F) nodes i bits b :
has_word s (strlit "nodes") nodes -> has_word s (strlit "n") i -> has_word s (strlit "keybits") bits ->
valid_field s nodes i 24 b ->evaluate(leaf_body,s)=(Some panSem.Break,t) ->b=bits.
Proof.
intros B I Bits (Val & Dom) E.
pose proof (node_read s nodes i 24 _ b B I Val Dom) as Rb.
unfold leaf_body,function_body,guestFn_htab_find_leaf in E;cbn [panLang.body] in E.
rewrite evaluate_eqn in E;cbn [evaluate_body] in E;unfold node_field_address in Rb;rewrite Rb in E;cbn [shape_of ValWord] in E.
destruct (bool_decide _) in E;[|discriminate E].
set (u:=set_var (strlit "b") (ValWord b) s) in *.
lazymatch type of E with context [evaluate(Seq ?p ?q,?st)]=>destruct (evaluate(Seq p q,st)) as [res z] eqn:Body in E end.
injection E as -> <-;rewrite evaluate_eqn in Body;cbn [evaluate_body] in Body;rewrite fix_clock_evaluate,(evaluate_eqn (If _ _ _)) in Body;cbn [evaluate_body eval] in Body.
assert (Bu:has_word u (strlit "b") b) by apply bind_same.
assert (Ku:has_word u (strlit "keybits") bits) by (apply bind_other;[discriminate|exact Bits]).
change (set_locals (locals s |+ (strlit "b",ValWord b)) s) with u in Body;rewrite Bu,Ku in Body;cbn [ValWord word_cmp] in Body;destruct (bool_decide(b=bits)) eqn:Same.
- now apply bool_decide_spec in Same.
- change (negb(bool_decide((n2w 0:word 64)=n2w 0))) with false in Body.
rewrite (evaluate_eqn panLang.Skip) in Body;cbn [evaluate_body] in Body.
exfalso;lazymatch type of Body with evaluate(?q,_)=_=>exact(falls_through_sound q eq_refl _ _ _ Body) end.
Qed.
Lemma leaf_walk_terminal {F} (s t:state 64 F) nodes bits live tag i :
ordered_nodes s nodes bits live tag -> has_word s (strlit "nodes") nodes ->
has_word s (strlit "keybits") bits -> has_word s (strlit "n") i -> live i ->
evaluate(leaf_loop,s)=(None,t) -> exists leaf,has_word t (strlit "n") leaf /\ live leaf /\ (leaf=n2w 0 \/ tag leaf=bits).
Proof.
remember(clock s) as fuel;revert s i Heqfuel;induction fuel as [fuel IH] using (well_founded_induction N.lt_wf_0).
intros s i -> O B K I Live Run.
change leaf_loop with (While (cursor_guard(strlit "n")) leaf_body) in Run.
rewrite evaluate_eqn in Run;cbn [evaluate_body] in Run;rewrite fix_clock_evaluate in Run.
cbn [cursor_guard eval] in Run;rewrite I in Run;cbn [ValWord word_cmp] in Run.
destruct (bool_decide(i=n2w 0)) eqn:Zero.
{ apply bool_decide_spec in Zero;subst i;injection Run as <-;exists (n2w 0);auto. }
change (negb(bool_decide((n2w 1:word 64)=n2w 0))) with true in Run.
destruct(clock s=?0) eqn:Z in Run;try discriminate Run;apply N.eqb_neq in Z.
destruct(evaluate(leaf_body,dec_clock s)) as [res u] eqn:E in Run.
assert (Repeat:repeats_loop res=true -> exists child,live child /\ has_word u (strlit "n") child /\
ordered_nodes u nodes bits live tag /\ has_word u (strlit "nodes") nodes /\ has_word u (strlit "keybits") bits).
{ intro Rep;destruct(O _ Live) as (Tag & _ & Edges).
destruct(decide(tag i=bits)) as [Eq|Ne].
- destruct(leaf_child_step (dec_clock s) u nodes i bits (tag i) i i res B I K Tag ltac:(contradiction) E Rep) as (Diff & _);contradiction.
- destruct(Edges Ne) as (l & h & L & H & VL & VH & _).
destruct(leaf_child_step (dec_clock s) u nodes i bits (tag i) l h res B I K Tag ltac:(auto) E Rep) as (_ & [->| ->]).
all:lazymatch goal with |-context[set_var _ (ValWord ?child) _]=>exists child end;
split;[assumption|split;[apply bind_same|split;[exact O|split;apply bind_other;[discriminate|assumption|discriminate|assumption]]]].
}
assert(Step:clock u<clock s) by (pose proof(evaluate_clock _ _ _ _ E) as Cl;cbn [dec_clock set_clock clock] in Cl;lia).
destruct res as [r|];[destruct r|];try discriminate Run.
all:try solve[destruct(Repeat eq_refl) as (child & Valid & J & O' & B' & K');exact(IH _ Step u child eq_refl O' B' K' J Valid Run)].
injection Run as <-;exists i;split;[unfold has_word;rewrite(leaf_break_binding _ _ (strlit "n") ltac:(discriminate) E);exact I|split;[exact Live|right;exact(break_at_leaf_tag (dec_clock s) u nodes i bits (tag i) B I K (proj1(O _ Live)) E)]].
Qed.

Import Qft QRA Qcf Qau QaT QaD.
Theorem lookup_terminal_result {F} (s t:state 64 F) tab bytes nodes root live tag ret :
has_word s (strlit "t") tab -> leaf_table_slot s tab 0 bytes -> leaf_table_slot s tab 40 nodes ->
leaf_table_slot s tab 56 root -> ordered_nodes s nodes (bytes*n2w 8)%w live tag -> live root ->
evaluate(function_body guestFn_htab_find_leaf,s)=(Some(panSem.Return ret),t) ->
exists i,ret=ValWord i /\ live i /\ (i=n2w 0 \/ tag i=(bytes*n2w 8)%w).
Proof.
intros T [D0 H0] [D40 H40] [D56 H56] O Live E.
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
destruct(leaf_walk_terminal entry u nodes (bytes*n2w 8)%w live tag root O
ltac:(apply bind_other;[discriminate|apply bind_same]) ltac:(apply bind_other;[discriminate|apply bind_other;[discriminate|apply bind_same]])
(bind_same _ _ _) Live Loop) as (leaf & L & Valid & Terminal).
rewrite evaluate_eqn in End;cbn [evaluate_body eval] in End;rewrite L in End;destruct(_<=?_) in End;[injection End as <- _;exists leaf;auto|discriminate End].
Qed.
End QIk.

Module Qcs6.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qda QaB QT QN QU Qaj Qdj Qaq Qac QaT Qat Qhx Qft QaM.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Import QkD QgB QY QaC Qcs.
Import asm.
Import QGc QoE QaI Qhz.
Import QGF Qgu.
Import Qdw.
Import Qba.
Import QH6.
Import QDu QQ QcG QbB QaF QaO QfG.
Import QuX QJ QGX.
Import Qak5 QbxE.
Import Qad QaD Qkl Qrc.
Import QbFm.
Import Qapl QbJU QfX Qac.
Import Qcs4 QIk QhM.
Theorem ordered_deletion_site {F} (s t:state 64 F) tab nodes root bytes live tag:
code s=guest_table ->has_word s(strlit "t")tab ->leaf_table_slot s tab 0 bytes ->
leaf_table_slot s tab 40 nodes ->leaf_table_slot s tab 56 root ->
ordered_nodes s nodes (bytes*n2w 8)%w live tag -> live root ->
evaluate(function_body guestFn_htab_del,s)=(Some(panSem.Return(ValWord(n2w 1))),t) ->
exists leaf (entry fin:state 64 F),live leaf /\ leaf<>n2w 0 /\ tag leaf=(bytes*n2w 8)%w /\ state_frame entry=state_frame s /\ state_frame fin=state_frame t /\
has_word entry(strlit "t")tab /\has_word entry(strlit "leaf")leaf /\has_word entry(strlit "nodes")nodes /\
has_word entry(strlit "pos")(node_word s nodes leaf 16) /\evaluate(count_stage,entry)=(Some(panSem.Return(ValWord(n2w 1))),fin).
Proof.
intros Code T Len Ns Root Tree Live Run.
destruct(returned_decl _ _ _ _ _ _ _ Run) as (len & last1 & _ & R1 & ->).
destruct(returned_decl _ _ _ _ _ _ _ R1) as (stride & last2 & _ & R2 & ->).
lazymatch type of R2 with evaluate(_,?st)=_=>set(before:=st) in * end.
assert(Tb:has_word before(strlit "t")tab) by (unfold before,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact T).
destruct(returned_bind_state _ _ _ _ _ _ _ _ R2) as (vs & b & ls & rt & val & z & u & A & L & Call & Tail & ->).
cbn [extra.OPT_MMAP eval] in A;rewrite Tb in A;destruct(FLOOKUP(locals before)(strlit "key"));[injection A as <-|discriminate].
assert(Fn:FLOOKUP guest_table(strlit "htab_find_leaf")=Some([(strlit "t",One);(strlit "key",One)],(function_body guestFn_htab_find_leaf,One))) by (vm_compute;reflexivity).
unfold lookup_code in L;change(code before) with (code s) in L;rewrite Code,Fn in L;destruct(_ && _)%bool in L;[|discriminate L].
injection L as Bdy Env Shape;subst b ls rt.
lazymatch type of Call with evaluate(_,?st)=_=>set(findst:=st) in * end.
destruct(lookup_terminal_result findst z tab bytes nodes root live tag val eq_refl Len Ns Root Tree Live Call) as (i & -> & Valid & Terminal).
pose proof(leaf_preserves_frame findst z _ Code Call) as F1.
assert(Nonzero:i<>n2w 0).
{ intro Zero;subst i.
lazymatch type of Tail with evaluate(_,?st)=_=>set(checked:=st) in Tail end.
assert(ReadZero:has_word checked(strlit "leaf")(n2w 0)) by apply bind_same.
rewrite evaluate_eqn in Tail;cbn [evaluate_body] in Tail;rewrite fix_clock_evaluate,(evaluate_eqn (If _ _ _)) in Tail.
cbn [evaluate_body eval] in Tail;rewrite ReadZero in Tail;cbn [ValWord word_cmp] in Tail.
change (negb(bool_decide((n2w 1:word 64)=n2w 0))) with true in Tail.
rewrite (evaluate_eqn (panLang.Return _)) in Tail;cbn [evaluate_body eval] in Tail;destruct(_<=?_) in Tail;discriminate Tail. }
destruct Terminal as [Z|Terminal];[contradiction|].
apply passed_delete_guard in Tail.
destruct(returned_decl _ _ _ _ _ _ _ Tail) as (keys & last3 & _ & K & ->).
lazymatch type of K with evaluate(_,?st)=_=>set(keyed:=st) in * end.
assert(Tk:has_word keyed(strlit "t")tab) by (unfold keyed,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Tb).
assert(Ik:has_word keyed(strlit "leaf")i) by (unfold keyed,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
destruct(returned_bind_state _ _ _ _ _ _ _ _ K) as (args & body & env & shape & result & cmp & out & _ & Look & Compare & Body & ->).
assert(Fn2:FLOOKUP guest_table(strlit "memeq")=Some([(strlit "a",One);(strlit "b",One);(strlit "n",One)],(function_body guestFn_memeq,One))) by(vm_compute;reflexivity).
assert(Ck:code keyed=guest_table) by (change(code z=guest_table);rewrite(evaluate_code_invariant _ _ _ _ Call);exact Code).
unfold lookup_code in Look;rewrite Ck,Fn2 in Look;destruct(_ && _)%bool in Look;[|discriminate Look].
injection Look as Bdy Env Shape;subst body env shape.
lazymatch type of Compare with evaluate(_,?st)=_=>set(cmpentry:=st) in * end.
pose proof(comparison_preserves_frame cmpentry cmp _ Ck Compare) as F2.
apply passed_delete_guard in Body.
lazymatch type of Body with evaluate(_,?st)=_=>set(compared:=st) in * end.
assert(Fr:state_frame compared=state_frame s) by (change(state_frame cmp=state_frame s);rewrite F2;exact F1).
assert(Mem:memory compared=memory s) by exact(f_equal (@memory 64 F) Fr).
assert(Dom:memaddrs compared=memaddrs s) by exact(f_equal (@memaddrs 64 F) Fr).
assert(Tc:has_word compared(strlit "t")tab) by (apply bind_other;[discriminate|exact Tk]).
assert(Ic:has_word compared(strlit "leaf")i) by (apply bind_other;[discriminate|exact Ik]).
destruct(returned_decl _ _ _ _ _ _ _ Body) as (ptr & last & Read & More & ->).
change(eval compared (table_arg 40)=Some ptr) in Read.
assert(Ptr:leaf_table_slot compared tab 40 nodes) by (unfold leaf_table_slot,gas_cell;rewrite Mem,Dom;exact Ns).
rewrite(header_read_at _ _ _ _ Tc (proj1 Ptr) (proj2 Ptr)) in Read;injection Read as <-.
set(pre:=set_var(strlit "nodes")(ValWord nodes)compared) in *.
destruct(returned_decl _ _ _ _ _ _ _ More) as (p & fin & ReadPosition & Final & ->).
assert(Ip:has_word pre(strlit "leaf")i) by (apply bind_other;[discriminate|exact Ic]).
set(pos:=node_word s nodes i 16).
assert(P:node_link pre nodes i 16 pos) by (unfold node_link;change(memory pre) with (memory compared);rewrite Mem;apply node_word_link).
destruct p as [[w]| | ];[| |];pose proof(loaded_link pre (strlit "leaf") nodes i 16 pos _ (bind_same _ _ _) Ip P ReadPosition) as Eq;try discriminate Eq.
injection Eq as ->.
exists i,(set_var(strlit "pos")(ValWord pos)pre),fin;split;[exact Valid|split;[exact Nonzero|split;[exact Terminal|]]];split;[exact Fr|split;[reflexivity|]].
split;[apply bind_other;[discriminate|apply bind_other;[discriminate|exact Tc]]|split;[apply bind_other;[discriminate|exact Ip]|split;[apply bind_other;[discriminate|apply bind_same]|split;[apply bind_same|exact Final]]]].
Qed.
End Qcs6.

Module QbJV.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qda QaB QT QN QU Qaj Qdj Qaq Qac QaT Qat Qhx Qft QaM.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Import QkD QgB QY QaC Qcs.
Import asm.
Import QGc QoE QaI Qhz.
Import QGF Qgu.
Import Qdw.
Import Qba.
Import QH6.
Import QDu QQ QcG QbB QaF QaO QfG.
Import QuX QJ QGX.
Import QbxE.
Import Qad QaD Qkl Qrc.
Import QbFm.
Import Qdt Qapl.
Import Qae QapV QaQG QhM.
Import Qah6 QiU Qcg9 Qak5.
Import Qcs5 Qcs6 QfX.
Definition deletion_table_layout {F} (s:state 64 F) tab current:Prop:=
exists nodes order root bytes cap live tag moved,
array_ranges tab nodes order cap /\ leaf_table_slot s tab 0 bytes /\leaf_table_slot s tab 40 nodes /\
leaf_table_slot s tab 48 order /\leaf_table_slot s tab 56 root /\
memory s(order_slot order (current-n2w 1)%w)=panSem.Word moved /\w2n moved<=cap /\
live root /\ordered_nodes s nodes (bytes*n2w 8)%w live tag /\
forall leaf,live leaf ->leaf<>n2w 0 ->tag leaf=(bytes*n2w 8)%w ->
w2n leaf<=cap /\ w2n(node_word s nodes leaf 16)<=cap /\ (leaf<>root ->selected_links_fit s nodes leaf cap).

Lemma deletion_layout_frame {F} (s t:state 64 F) tab current :
memory t=memory s ->memaddrs t=memaddrs s ->deletion_table_layout s tab current ->deletion_table_layout t tab current.
Proof.
intros M D;unfold deletion_table_layout,leaf_table_slot,gas_cell,ordered_nodes,valid_field,node_link,selected_links_fit,node_word;rewrite M,D;auto.
Qed.
Theorem successful_table_count {F} (s t:state 64 F) tab current :
code s=guest_table ->has_word s(strlit "t")tab ->leaf_table_slot s tab 24 current ->
deletion_table_layout s tab current ->
evaluate(function_body guestFn_htab_del,s)=(Some(panSem.Return(ValWord(n2w 1))),t) ->
leaf_table_slot t tab 24 (current-n2w 1)%w.
Proof.
intros Code T Count (nodes & order & root & bytes & cap & live & tag & moved & R & Len & Ns & Ord & Root & Last & M & Live & O & Indices) Run.
destruct(ordered_deletion_site s t tab nodes root bytes live tag Code T Len Ns Root O Live Run)
as (leaf & entry & fin & Valid & NZ & Terminal & Fe & Ft & Te & Le & Ne & Pe & Stage).
destruct(Indices leaf Valid NZ Terminal) as (I & P & Links).
pose proof(f_equal (@memory 64 F) Fe:memory entry=memory s) as Mem.
pose proof(f_equal (@memaddrs 64 F) Fe:memaddrs entry=memaddrs s) as Dom.
assert(Slot:forall off value,leaf_table_slot s tab off value ->leaf_table_slot entry tab off value)
by (unfold leaf_table_slot,gas_cell;intros;rewrite Mem,Dom;assumption).
pose proof(multi_entry_count_stage entry fin tab nodes order (node_word s nodes leaf 16) current moved leaf root cap _
R P M I Te Ne Le Pe (Slot _ _ Ord) (Slot _ _ Root) (Slot _ _ Count) ltac:(rewrite Mem;exact Last)
ltac:(unfold selected_links_fit,node_word in *;rewrite Mem;exact Links) Stage) as Result.
unfold leaf_table_slot,gas_cell in Result;
rewrite(f_equal (@memory 64 F) Ft:memory fin=memory t),(f_equal (@memaddrs 64 F) Ft:memaddrs fin=memaddrs t) in Result;exact Result.
Qed.
End QbJV.

Module Qh7.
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
Import QT QU QN Qat QaF QaO QqM Qj2 Qgy QQ QdG Qm4 Qft QY Qaj.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qad QfZ QZ Qae QaC QaI QaT Qau Qaj QaB QN QT Qfj Qkl Qa6 Qba Qa0 Qaq Qha Qa8.
Import Qji QgZ Qj2 QcS Qi1.
Import Qhf.
Import QjP Qpu.
Import Qdw Qdt.
Import QaD QqK.
Import QlB Qsy.
Import QcE.
Import QGo.
Import QCe QpA QcP Qcf QkD Qac.
Import QJo QIQ QJv Qp5 QJB Qtm QFe.
Import Parameters.
Import Qfq Qeb QoY QHr.
Import QfX QJk Qrc.
Import QbJV QiU QhM Q1w.
Definition rollback_tree {F} (s:state 64 F) nodes root bits cap live tag :=
ordered_nodes s nodes bits live tag /\live root /\(forall i,live i ->w2n i<=cap) /\
forall i,live i ->tag i=bits ->w2n(node_word s nodes i 16)<=cap /\
(i<>root ->let p:=node_word s nodes i 0 in live p /\tag p<>bits /\w2n(node_word s nodes p 0)<=cap).

Lemma rollback_tree_links {F} (s:state 64 F) nodes root bits cap live tag leaf :
rollback_tree s nodes root bits cap live tag ->live leaf ->tag leaf=bits ->leaf<>root ->
selected_links_fit s nodes leaf cap.
Proof.
intros (O & _ & B & Parents) L Leaf Diff;destruct(Parents leaf L Leaf) as (_ & P).
destruct(P Diff) as (V & Internal & Grand).
set(p:=node_word s nodes leaf 0) in *;destruct(O p V) as (_ & _ & Edges).
destruct(Edges Internal) as (l & h & (Left & _) & (Right & _) & VL & VH & _).
unfold selected_links_fit;fold p;split;[exact(B _ V)|split;[exact Grand|]].
unfold node_word,node_link in *;rewrite Left;destruct(bool_decide(l=leaf));[rewrite Right;exact(B _ VH)|exact(B _ VL)].
Qed.

Definition indexed_rollback_table {F} (s:state 64 F) tab nodes order root bytes current cap live tag :=
array_ranges tab nodes order cap /\w2n current<=cap /\
leaf_table_slot s tab 0 bytes /\leaf_table_slot s tab 24 current /\leaf_table_slot s tab 40 nodes /\
leaf_table_slot s tab 48 order /\leaf_table_slot s tab 56 root /\
rollback_tree s nodes root (bytes*n2w 8)%w cap live tag /\
forall j,w2n j<w2n current ->exists i,memory s(order_slot order j)=Word i /\ live i.

Theorem indexed_table_deletion {F} (s:state 64 F) tab nodes order root bytes current cap live tag :
0<w2n current ->indexed_rollback_table s tab nodes order root bytes current cap live tag ->
deletion_table_layout s tab current.
Proof.
intros Pos (R & C & Len & Count & N & Ord & Root & Tree & Index).
pose proof Tree as (O & V & B & Leaf).
destruct(Index (current-n2w 1)%w ltac:(rewrite word_sub_w2n by (apply WORD_LS;change(1<=w2n current);lia);change(w2n current-1<w2n current);lia)) as (moved & Last & Valid).
exists nodes,order,root,bytes,cap,live,tag,moved.
split;[exact R|split;[exact Len|split;[exact N|split;[exact Ord|split;[exact Root|]]]]].
split;[exact Last|split;[exact(B _ Valid)|split;[exact V|split;[exact O|]]]].
intros i Li NZ Tag;split;[exact(B _ Li)|split;[exact(proj1(Leaf _ Li Tag))|apply(rollback_tree_links _ _ _ _ _ _ _ _ Tree Li Tag)]].
Qed.
End Qh7.

Module QT3.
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
Import QT QU QN Qat QaF QaO QqM Qj2 Qgy QQ QdG Qm4 Qft QY Qaj.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qad QfZ QZ Qae QaC QaI QaT Qau Qaj QaB QN QT Qfj Qkl Qa6 Qba Qa0 Qaq Qha Qa8.
Import Qji QgZ Qj2 QcS Qi1.
Import Qhf.
Import QjP Qpu.
Import Qdw Qdt.
Import QaD QqK.
Import QlB Qsy.
Import QcE.
Import QGo.
Import QCe QpA QcP Qcf QkD Qac.
Import QJo QIQ QJv Qp5 QJB Qtm QFe.
Import Parameters.
Import Qfq Qeb QoY QHr.
Import QfX QJk Qrc.
Import QbJV QiU QhM Q1w.
Import Qh7.
Inductive indexed_cell (tab nodes order:word 64) (cap:N):word 64->Prop :=
| indexed_header off: off<88 ->indexed_cell tab nodes order cap (tab+n2w off)%w
| indexed_node i off: w2n i<=cap ->off<32 ->indexed_cell tab nodes order cap (node_field_word nodes i(n2w off))
| indexed_order j: w2n j<=cap ->indexed_cell tab nodes order cap (order_slot order j).

Theorem indexed_table_frame {F} (s t:state 64 F) tab nodes order root bytes current cap live tag:
indexed_rollback_table s tab nodes order root bytes current cap live tag ->
(forall a,indexed_cell tab nodes order cap a ->
memory t a=memory s a /\ (memaddrs s a -> memaddrs t a)) ->
indexed_rollback_table t tab nodes order root bytes current cap live tag.
Proof.
intros (Ranges & Count & Len & C & N & Ord & Top & (Tree & Root & B & Parents) & Index) Frame.
assert(Header:forall off w,off<88 ->leaf_table_slot s tab off w ->leaf_table_slot t tab off w).
{ intros off w Small (D & V);destruct(Frame _ (indexed_header _ _ _ _ off Small)) as (E & Dom).
split;[auto|unfold gas_cell in *;rewrite E;exact V]. }
assert(Field:forall i off w,live i ->off<32 ->valid_field s nodes i off w ->valid_field t nodes i off w).
{ intros i off w L Small (V & D);destruct(Frame _ (indexed_node _ _ _ _ i off (B i L) Small)) as (E & Dom).
split;[unfold node_link in *;rewrite E;exact V|auto]. }
assert(Read:forall i off,live i ->off<32 ->node_word t nodes i off=node_word s nodes i off).
{ intros i off L Small;unfold node_word;rewrite(proj1(Frame _ (indexed_node _ _ _ _ i off (B i L) Small)));reflexivity. }
split;[exact Ranges|split;[exact Count|]].
split;[apply Header;[reflexivity|exact Len]|split;[apply Header;[reflexivity|exact C]|]].
split;[apply Header;[reflexivity|exact N]|split;[apply Header;[reflexivity|exact Ord]|]].
split;[apply Header;[reflexivity|exact Top]|split].
- split.
+ intros i L;destruct(Tree i L) as (Tag & Bound & Edges);split;[apply Field;[exact L|reflexivity|exact Tag]|].
split;[exact Bound|intros Diff];destruct(Edges Diff) as (l & h & Left & Right & Rest).
exists l,h;split;[apply Field;[exact L|reflexivity|exact Left]|split;[apply Field;[exact L|reflexivity|exact Right]|exact Rest]].
+ split;[exact Root|split;[exact B|]];intros i L Leaf;destruct(Parents _ L Leaf) as (Pos & Parent).
rewrite(Read i 16 L eq_refl),(Read i 0 L eq_refl);split;[exact Pos|intros Diff].
destruct(Parent Diff) as (P & Internal & Grand);cbv zeta;rewrite(Read _ 0 P eq_refl);auto.
- intros j Small;destruct(Index j Small) as (i & E & L);exists i;split;[|exact L].
rewrite(proj1(Frame _ (indexed_order _ _ _ _ j (N.le_trans _ _ _ (N.lt_le_incl _ _ Small) Count))));exact E.
Qed.
End QT3.

Module QbBl.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qda QaB QT QN QU Qaj Qdj Qaq Qac QaT Qat Qhx Qft QaM.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Import QkD QgB QY QaC Qcs.
Import asm.
Import QGc QoE QaI Qhz.
Import QGF Qgu.
Import Qdw.
Import Qba.
Import QH6.
Import QDu QQ QcG QbB QaF QaO QfG.
Import QuX QJ QGX.
Import QbFl QaC.
Definition store_term:Type:=(exp 64*mlstring)%type.
Definition write_path:Type:=(bool*list store_term)%type.
Definition join_paths (left right:list write_path):list write_path :=
flat_map (fun (row:write_path)=>let '(stops,terms):=row in if stops then [(true,terms)] else
map(fun tail=>(fst tail,(terms++snd tail)%list))right)left.
Fixpoint scalar_paths (p:prog 64):list write_path :=
match p with
|panLang.Return _=>[(true,[])]|panLang.Skip=>[(false,[])]
|panLang.Store addr (Var Local k)=>[(false,[(addr,k)])]
|Seq a b=>join_paths(scalar_paths a)(scalar_paths b)
|If _ a b=>(scalar_paths a++scalar_paths b)%list|_=>[] end.
Definition returned {A:Type} (r:option A):=match r with None=>false|Some _=>true end.
Definition apply_word (dst v:word 64) (m:word 64->word_lab 64) cell:=
if decide(cell=dst) then Word v else m cell.
Fixpoint replay_words (decode:store_term->word 64*word 64) (path:list store_term)
(m:word 64->word_lab 64):word 64->word_lab 64 :=
match path with []=>m|step::tl=>let '(addr,w):=decode step in replay_words decode tl (apply_word addr w m) end.
Lemma replay_words_app decode a b m:replay_words decode (a++b) m=replay_words decode b(replay_words decode a m).
Proof. revert m;induction a as [|step tl IH];intros m;cbn;[reflexivity|destruct(decode step);apply IH]. Qed.

Theorem returned_scalar_path {F} p terms:
scalar_writes p=Some terms ->forall (s t:state 64 F) r decode,
(forall (u:state 64 F) a k,locals u=locals s ->List.In(a,k)terms ->
eval u a=Some(ValWord(fst(decode(a,k)))) /\has_word u k (snd(decode(a,k)))) ->
evaluate(p,s)=(r,t) ->(r=None \/exists v,r=Some(panSem.Return v)) ->
exists path,List.In(returned r,path)(scalar_paths p) /\
memory t=replay_words decode path(memory s) /\(r=None ->locals t=locals s).
Proof.
revert terms;induction p;intros terms Q st fin out decode Read Run Ok;cbn [scalar_writes] in Q;try discriminate Q.
- rewrite evaluate_eqn in Run;injection Run as <- <-;exists [];cbn;auto.
- destruct e0;try discriminate Q;destruct v;try discriminate Q;injection Q as <-.
destruct(Read st e _ eq_refl (or_introl eq_refl)) as (Addr & V).
destruct(decode(e,_)) as [dst w] eqn:DE;cbn in Addr,V.
destruct Ok as [->|(v & ->)].
+ destruct(stored_word st fin e (Var Local m) dst w Addr V Run) as (_ & Hit & Miss).
eexists [(e,_)];split;[left;reflexivity|split;[|intros _;exact(proj1(store_keeps_bindings _ _ _ _ Run))]].
apply functional_extensionality;intros cell;cbn [replay_words];rewrite DE;unfold apply_word;destruct(decide _) as [->|D];auto.
+ rewrite evaluate_eqn in Run;cbn [evaluate_body eval] in Run;rewrite Addr,V in Run;cbn [ValWord flatten mem_stores] in Run;
unfold mem_store in Run;destruct(classical_dec _) in Run;discriminate Run.
- destruct(scalar_writes p1) as [l|] eqn:A;[|discriminate Q];destruct(scalar_writes p2) as [h|] eqn:B;[|discriminate Q];injection Q as <-.
rewrite evaluate_eqn in Run;cbn [evaluate_body] in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(p1,st)) as [[v|] u] eqn:L.
+ injection Run as <- <-;destruct(IHp1 l eq_refl st u _ decode ltac:(intros;apply Read;[assumption|apply List.in_or_app;auto]) L Ok) as (path & In & M & Loc).
exists path;split;[apply List.in_flat_map;exists(true,path);split;[exact In|left;reflexivity]|auto].
+ destruct(IHp1 l eq_refl st u _ decode ltac:(intros;apply Read;[assumption|apply List.in_or_app;auto]) L (or_introl eq_refl)) as (first & In & M & Loc).
specialize(Loc eq_refl);destruct(IHp2 h eq_refl u fin out decode ltac:(intros;apply Read;[congruence|apply List.in_or_app;auto]) Run Ok) as (last & In' & M' & Loc').
exists(first++last)%list;split;[apply List.in_flat_map;exists(false,first);split;[exact In|apply List.in_map_iff;exists(returned out,last);auto]|].
rewrite replay_words_app,<-M;split;[exact M'|intro E;rewrite(Loc' E);exact Loc].
- destruct(scalar_writes p1) as [l|] eqn:A;[|discriminate Q];destruct(scalar_writes p2) as [h|] eqn:B;[|discriminate Q];injection Q as <-.
rewrite evaluate_eqn in Run;cbn [evaluate_body] in Run;destruct(eval st e) as [[[w]| | ]|];try solve[injection Run as <- <-;destruct Ok as [Bad|(v & Bad)];discriminate Bad].
destruct(negb _);
[destruct(IHp1 l eq_refl st fin out decode ltac:(intros;apply Read;[assumption|apply List.in_or_app;auto]) Run Ok) as (path & In & Rest)
|destruct(IHp2 h eq_refl st fin out decode ltac:(intros;apply Read;[assumption|apply List.in_or_app;auto]) Run Ok) as (path & In & Rest)];
exists path;split;[apply List.in_or_app;auto|exact Rest|apply List.in_or_app;auto|exact Rest].
- rewrite evaluate_eqn in Run;cbn [evaluate_body] in Run;destruct(eval st e);[destruct(_<=?_)|];injection Run as <- <-;
try solve[destruct Ok as [Bad|(v & Bad)];discriminate Bad];exists [];cbn;auto.
all:try discriminate.
all:intuition discriminate.
Qed.
End QbBl.

Module QbUi.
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
Import QT QU QN Qat QaF QaO QqM Qj2 Qgy QQ QdG Qm4 Qft QY Qaj.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qad QfZ QZ Qae QaC QaI QaT Qau Qaj QaB QN QT Qfj Qkl Qa6 Qba Qa0 Qaq QcP Qha Qa8.
Import Qji QgZ Qj2 QcS Qi1.
Import Qhf.
Import QjP Qpu.
Import Qdw Qdt.
Import QaD QqK.
Import QlB Qsy.
Import QgB.

Import QbFl Qrc.
Import QbBl QR1.
Definition read_word {F} (s:state 64 F) e:word 64 :=
match eval s e with Some(Val(Word w))=>w|_=>n2w 0 end.
Definition read_term {F} (s:state 64 F) (step:store_term):word 64*word 64:=
(read_word s(fst step),read_word s(Var Local(snd step))).
Definition relink_variants {A} (a b c d e f g h i j:A):list(list A):=
[[a;b;c;d;e;h];[a;b;c;d;e;i];[a;b;c;d;e;j];
[a;b;c;f;g;h];[a;b;c;f;g;i];[a;b;c;f;g;j]].
Definition variants_from {A} (rows:list A):list(list A):=
match rows with
|[a;b;c;d;e;f;g;h;i;j]=>relink_variants a b c d e f g h i j|_=>[] end.
Definition relink_traces (tab nodes ni nl n p:word 64):=variants_from(relink_word_pairs tab nodes ni nl n p).
Lemma symbolic_relink_traces:map snd(scalar_paths relink_fields)=variants_from relink_write_terms.
Proof. vm_compute;reflexivity. Qed.
Lemma map_variants {A B} (f:A->B) rows:map(map f)(variants_from rows)=variants_from(map f rows).
Proof. do 10 (destruct rows as [|? rows];[reflexivity|]);destruct rows;reflexivity. Qed.
Fixpoint replay_links (path:list(word 64*word 64))(m:word 64->word_lab 64) :=
match path with []=>m|(dst,w)::tl=>replay_links tl(apply_word dst w m) end.
Lemma replay_read_terms decode path m:
replay_words decode path m=replay_links(map decode path)m.
Proof. revert m;induction path;intros m;cbn;[reflexivity|destruct(decode a);apply IHpath]. Qed.

Theorem relink_fields_path {F} (s t:state 64 F) tab nodes ni nl n p ret:
has_word s(strlit "t")tab ->has_word s(strlit "nodes")nodes ->
has_word s(strlit "ni")ni ->has_word s(strlit "nl")nl ->
has_word s(strlit "n")n ->has_word s(strlit "p")p ->
evaluate(relink_fields,s)=(Some(panSem.Return ret),t) ->
exists path,List.In path(relink_traces tab nodes ni nl n p) /\
memory t=replay_links path(memory s).
Proof.
intros T Ns I Leaf Sub Parent Run.
assert(Stable:forall(u:state 64 F) a k,locals u=locals s ->List.In(a,k)relink_write_terms ->
eval u a=Some(ValWord(fst(read_term s(a,k)))) /\has_word u k(snd(read_term s(a,k)))).
{ intros u a k Loc In;unfold relink_write_terms in In;cbn [List.In] in In.
assert(B:forall key v,has_word s key v->has_word u key v) by(unfold has_word;intros;rewrite Loc;assumption).
repeat destruct In as [Eq|In];try contradiction;injection Eq as <- <-.
all:unfold read_term,read_word;cbn [fst snd];rewrite ?(node_field_eval s _ _ _ _ Ns I),?(node_field_eval s _ _ _ _ Ns Leaf),?(node_field_eval s _ _ _ _ Ns Sub),?(node_field_eval s _ _ _ _ Ns Parent),?(increment_eval s _ _ _ T);
cbn [eval];rewrite ?I,?Leaf,?Sub,?Parent;split;[first[apply node_field_eval;apply B;eassumption|apply increment_eval;apply B;exact T]|apply B;eassumption]. }
destruct(returned_scalar_path _ _ checked_relink_terms s t _ (read_term s) Stable Run (or_intror(ex_intro _ ret eq_refl))) as (terms & In & Mem & _).
exists(map(read_term s)terms);split;[|rewrite <-replay_read_terms;exact Mem].
assert(Symbolic:List.In terms (variants_from relink_write_terms)).
{ rewrite <-symbolic_relink_traces;apply List.in_map_iff;exists(true,terms);auto. }
assert(Concrete:map(read_term s)relink_write_terms=relink_word_pairs tab nodes ni nl n p).
{ unfold relink_write_terms,relink_word_pairs,read_term,read_word;cbn [map fst snd].
rewrite !(node_field_eval s _ _ _ _ Ns I),!(node_field_eval s _ _ _ _ Ns Leaf),!(node_field_eval s _ _ _ _ Ns Sub),!(node_field_eval s _ _ _ _ Ns Parent),(increment_eval s _ _ _ T).
cbn [eval];rewrite I,Leaf,Sub,Parent;reflexivity. }
unfold relink_traces;rewrite <-Concrete,<-map_variants;apply List.in_map;exact Symbolic.
Qed.
End QbUi.

Module Qb0r.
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
Import QT QU QN Qat QaF QaO QqM Qj2 Qgy QQ QdG Qm4 Qft QY Qaj.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qad QfZ QZ Qae QaC QaI QaT Qau Qaj QaB QN QT Qfj Qkl Qa6 Qba Qa0 Qaq QcP Qha Qa8.
Import Qji QgZ Qj2 QcS Qi1.
Import Qhf.
Import QjP Qpu.
Import Qdw Qdt.
Import QaD QqK.
Import QlB Qsy.
Import QgB.

Import QR1 Qrc Qh7 QT3.
Import QbUi QbBl.
Theorem relink_result_shape {F} (s t:state 64 F) tab nodes ni nl n p ret:
has_word s(strlit "t")tab ->eval s(table_arg 40)=Some(ValWord nodes) ->
has_word s(strlit "ni")ni ->has_word s(strlit "nl")nl ->
has_word s(strlit "n")n ->has_word s(strlit "p")p ->
evaluate(insertion_relink,s)=(Some(panSem.Return ret),t) ->
exists left right addr,
((left=nl /\ right=n) \/ (left=n /\ right=nl)) /\
(addr=(tab+n2w 56)%w \/ addr=node_field_word nodes p(n2w 8) \/ addr=node_field_word nodes p(n2w 16)) /\
memory t=replay_links [(node_field_word nodes ni(n2w 0),p);(node_field_word nodes nl(n2w 0),ni);
(node_field_word nodes n(n2w 0),ni);(node_field_word nodes ni(n2w 8),left);
(node_field_word nodes ni(n2w 16),right);(addr,ni)](memory s).
Proof.
intros T Read I Leaf Sub Parent Run.
change(evaluate(Seq(Assign Local(strlit "nodes")(table_arg 40))relink_fields,s)=(Some(panSem.Return ret),t)) in Run.
rewrite evaluate_eqn in Run;cbn [evaluate_body] in Run;rewrite fix_clock_evaluate,(evaluate_eqn(Assign _ _ _)) in Run;
cbn [evaluate_body] in Run;rewrite Read in Run;destruct(is_valid_value _ _ _ _) in Run;[|discriminate Run].
lazymatch type of Run with evaluate(_,?u)=_=>set(mid:=u) in Run end.
destruct(relink_fields_path mid t tab nodes ni nl n p _ ltac:(apply bind_other;[discriminate|exact T])
ltac:(apply bind_same) ltac:(apply bind_other;[discriminate|exact I]) ltac:(apply bind_other;[discriminate|exact Leaf])
ltac:(apply bind_other;[discriminate|exact Sub]) ltac:(apply bind_other;[discriminate|exact Parent]) Run) as (path & In & Mem).
unfold relink_traces,variants_from,relink_variants,relink_word_pairs in In;cbn [List.In] in In.
repeat destruct In as [Eq|In];try contradiction;subst path.
all:do 3 eexists;split;[|split;[|exact Mem]];auto.
Qed.
End Qb0r.

Module QBq.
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
Import QT QU QN Qat QaF QaO QqM Qj2 Qgy QQ QdG Qm4 Qft QY Qaj.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qad QfZ QZ Qae QaC QaI QaT Qau Qaj QaB QN QT Qfj Qkl Qa6 Qba Qa0 Qaq QcP Qha Qa8.
Import Qji QgZ Qj2 QcS Qi1.
Import Qhf.
Import QjP Qpu.
Import Qdw Qdt.
Import QaD QqK.
Import QlB Qsy.
Import QgB.

Import QR1 Qrc Qh7 QT3.
Import Qb0r QbUi QbBl.
Lemma node_address_unique nodes (order:word 64) cap i j x y:
w2n nodes+(cap+1)*32<=w2n order ->w2n i<=cap ->w2n j<=cap ->x<32 ->y<32 ->
node_field_word nodes i(n2w x)=node_field_word nodes j(n2w y) ->i=j /\ x=y.
Proof.
intros Room I J X Y E;pose proof(w2n_lt order) as Lim;apply(f_equal w2n) in E.
assert(Small:forall off,off<32 ->w2n(n2w off:word 64)=off) by
(intros off Bound;rewrite w2n_n2w,N.mod_small;[reflexivity|change(off<18446744073709551616);lia]).
rewrite(bounded_node_field nodes i (n2w x) cap),(bounded_node_field nodes j (n2w y) cap) in E;
try rewrite Small by assumption;try lia.
rewrite !Small in E by assumption;assert(A:w2n i=w2n j) by lia;split;[rewrite <-(n2w_w2n i),<-(n2w_w2n j),A;reflexivity|lia].
Qed.

Theorem installed_split_links {F} (s t:state 64 F) tab nodes order cap ni nl n p ret :
array_ranges tab nodes order cap ->w2n ni<=cap ->w2n nl<=cap ->w2n n<=cap ->w2n p<=cap ->
ni<>nl ->ni<>n ->nl<>n ->ni<>p ->
has_word s(strlit "t")tab ->eval s(table_arg 40)=Some(ValWord nodes) ->
has_word s(strlit "ni")ni ->has_word s(strlit "nl")nl ->has_word s(strlit "n")n ->has_word s(strlit "p")p ->
evaluate(insertion_relink,s)=(Some(panSem.Return ret),t) ->
node_link t nodes ni 0 p /\node_link t nodes nl 0 ni /\node_link t nodes n 0 ni /\
((node_link t nodes ni 8 nl /\node_link t nodes ni 16 n) \/
(node_link t nodes ni 8 n /\node_link t nodes ni 16 nl)) /\
(gas_cell t tab 56=Word ni \/node_link t nodes p 8 ni \/node_link t nodes p 16 ni).
Proof.
intros (Low & Room & Limit) BI BL BN BP D1 D2 D3 D4 T R I L S P Run.
destruct(relink_result_shape _ _ _ _ _ _ _ _ _ T R I L S P Run) as (lo & hi & dst & Pair & Target & Mem).
assert(Sep:nodes_separate tab nodes cap) by(unfold nodes_separate;pose proof(w2n_lt order);split;[lia|split;[lia|auto]]).
assert(NoAlias:forall i j x y,w2n i<=cap ->w2n j<=cap ->x<32 ->y<32 ->(i<>j \/ x<>y) ->
node_field_word nodes i(n2w x)<>node_field_word nodes j(n2w y)).
{ intros i j x y Bi Bj Bx By Diff Eq;destruct(node_address_unique _ _ _ _ _ _ _ Room Bi Bj Bx By Eq);tauto. }
assert(Away:forall i x,w2n i<=cap ->x<32 ->(i<>p \/ (x<>8 /\ x<>16)) ->node_field_word nodes i(n2w x)<>dst).
{ intros i x B X D;destruct Target as [->|[->| ->]].
- intro Eq;apply (header_outside_nodes tab nodes cap i (n2w x) 56 Sep B);[rewrite w2n_n2w,N.mod_small;[exact X|change(x<18446744073709551616);lia]|reflexivity|symmetry;exact Eq].
- apply NoAlias;try assumption;try reflexivity;tauto.
- apply NoAlias;try assumption;try reflexivity;tauto. }
assert(Hit:memory t dst=Word ni) by(rewrite Mem;cbn [replay_links];unfold apply_word at 1;destruct(decide _);congruence).
assert(Fields:node_link t nodes ni 0 p /\node_link t nodes nl 0 ni /\node_link t nodes n 0 ni /\
node_link t nodes ni 8 lo /\node_link t nodes ni 16 hi).
{ unfold node_link;rewrite Mem;cbn [replay_links];unfold apply_word;repeat split;
repeat match goal with |-context[if decide(?a = ?b) then _ else _]=>
first[is_var b;let D:=fresh in assert(D:a<>b) by(apply Away;try assumption;try reflexivity;intuition discriminate);destruct(decide(a=b));[contradiction|clear D]
|constr_eq a b;destruct(decide(a=b));[|contradiction]
|let D:=fresh in assert(D:a<>b) by(apply NoAlias;try assumption;try reflexivity;intuition discriminate);destruct(decide(a=b));[contradiction|clear D]] end;reflexivity. }
destruct Fields as (F1 & F2 & F3 & F4 & F5);repeat split;try assumption.
- destruct Pair as [(-> & ->)|(-> & ->)];auto.
- unfold node_link,gas_cell;destruct Target as [->|[->| ->]];auto.
Qed.
End QBq.

Module Qsk.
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
Import QT QU QN Qat QaF QaO QqM Qj2 Qgy QQ QdG Qm4 Qft QY Qaj.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qad QfZ QZ Qae QaC QaI QaT Qau Qaj QaB QN QT Qfj Qkl Qa6 Qba Qa0 Qaq QcP Qha Qa8.
Import Qji QgZ Qj2 QcS Qi1.
Import Qhf.
Import QjP Qpu.
Import Qdw Qdt.
Import QaD QqK.
Import QlB Qsy.
Import QcE QCe QFy.
Import Q2G QsL.
Import QbbA QBq QiU Qrc.
Definition internal_cells (nodes idx cell:word 64):=exists off,List.In off [0;8;16;24] /\cell=node_field_word nodes idx(n2w off).
Lemma initialized_word_elsewhere nodes idx bit cell old:
~internal_cells nodes idx cell ->initialized_word internal_fields nodes idx bit cell old=old.
Proof.
intro Outside;assert(D:forall k,List.In k [0;8;16;24] ->cell<>node_field_word nodes idx(n2w k))
by(intros k In Eq;apply Outside;exists k;auto).
cbn [internal_fields initialized_word];
destruct(decide(cell=node_field_word nodes idx(n2w 24)));[exfalso;eapply D;[right;right;right;left;reflexivity|eassumption]|].
destruct(decide(cell=node_field_word nodes idx(n2w 16)));[exfalso;eapply D;[right;right;left;reflexivity|eassumption]|].
destruct(decide(cell=node_field_word nodes idx(n2w 8)));[exfalso;eapply D;[right;left;reflexivity|eassumption]|].
destruct(decide(cell=node_field_word nodes idx(n2w 0)));[exfalso;eapply D;[left;reflexivity|eassumption]|reflexivity].
Qed.
Theorem unused_internal_frame {F} (s t:state 64 F) tab nodes order next cap bit ret:
array_ranges tab nodes order cap ->w2n next<=cap ->
code s=guest_table ->has_word s(strlit "t")tab ->has_word s(strlit "bit")bit ->
unused_node_header s tab next(n2w cap) ->leaf_table_slot s tab 40 nodes ->
evaluate(function_body guestFn_htab_new_internal,s)=(Some(panSem.Return ret),t) ->
ret=ValWord next /\node_link t nodes next 24 bit /\
(forall off,off<64 ->gas_cell t tab off=gas_cell s tab off) /\
(forall i off,w2n i<=cap ->i<>next ->off<32 ->
memory t(node_field_word nodes i(n2w off))=memory s(node_field_word nodes i(n2w off))) /\
(forall j,w2n j<=cap ->memory t(order_slot order j)=memory s(order_slot order j)).
Proof.
intros Layout Next Code T Bit Head Ns Run;pose proof Layout as (Lo & NR & OR).
assert(Small:cap<dimword 64) by(change(w2n heap_limit) with 2952790016 in OR;change(dimword 64) with 18446744073709551616;lia).
assert(Bound:w2n next<=w2n(n2w cap:word 64)) by(rewrite w2n_n2w,N.mod_small by exact Small;exact Next).
destruct(unused_internal_words _ _ _ _ _ _ _ _ Code T Bit Head Bound Ns Run) as (Id & Mem).
assert(Sep:nodes_separate tab nodes cap) by(unfold nodes_separate;pose proof(w2n_lt order);split;[lia|split;[lia|auto]]).
assert(Keep:forall cell,cell<>(tab+n2w 64)%w ->~internal_cells nodes next cell ->memory t cell=memory s cell).
{ intros cell D Out;rewrite Mem,initialized_word_elsewhere by exact Out;destruct(decide _);congruence. }
split;[exact Id|split;[unfold node_link;rewrite Mem,checked_internal_field by auto;reflexivity|]].
split.
- intros off Less;apply Keep.
+ intro Eq;apply(proj1(offset_equal tab off 64 ltac:(change(off<18446744073709551616);lia) ltac:(reflexivity))) in Eq;lia.
+ intros(k & In & Eq);assert(K:k<32) by(cbn [List.In] in In;lia).
exact(header_outside_nodes tab nodes cap next (n2w k) off Sep Next ltac:(rewrite w2n_n2w,N.mod_small;[exact K|change(k<18446744073709551616);lia]) ltac:(lia) Eq).
- split.
+ intros i off I Diff O;apply Keep.
* intro Eq;apply (header_outside_nodes tab nodes cap i (n2w off) 64 Sep I ltac:(rewrite w2n_n2w,N.mod_small;[exact O|change(off<18446744073709551616);lia]) ltac:(reflexivity));symmetry;exact Eq.
* intros(k & In & Eq);apply Diff;apply(proj1(node_address_unique nodes order cap i next off k NR I Next O ltac:(cbn [List.In] in In;lia) Eq)).
+ intros j J;apply Keep.
* intro Eq;apply(f_equal w2n) in Eq;rewrite(order_slot_unsigned _ _ _ OR J) in Eq;unfold word_add in Eq;rewrite w2n_n2w in Eq;
change(w2n(n2w 64:word 64)) with 64 in Eq;change(dimword 64) with 18446744073709551616 in Eq;pose proof(w2n_lt nodes);rewrite N.mod_small in Eq by lia;lia.
* intros(k & In & Eq);apply(proj1(compacted_node_separate tab nodes order cap next next j k Layout Next Next J ltac:(cbn [List.In] in In;lia)));symmetry;exact Eq.
Qed.
End Qsk.

Module Qae9.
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
Import QT QU QN Qat QaF QaO QqM Qj2 Qgy QQ QdG Qm4 Qft QY Qaj.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qad QfZ QZ Qae QaC QaI QaT Qau Qaj QaB QN QT Qfj Qkl Qa6 Qba Qa0 Qaq QcP Qha Qa8.
Import Qji QgZ Qj2 QcS Qi1.
Import Qhf.
Import QjP Qpu.
Import Qdw Qdt.
Import QaD QqK.
Import QlB Qsy.
Import QcE QCe QFy.
Import Qa1 QgB.
Import Q0J QfX QbxD.
Import Qsk.
Lemma leaf_mark_other {F} (s t:state 64 F) tab nodes idx bytes pos order ret :
has_word s (strlit "t") tab -> has_word s (strlit "nodes") nodes -> has_word s (strlit "n") idx ->
has_word s (strlit "klen") bytes -> has_word s (strlit "pos") pos ->
memaddrs s (tab+n2w 48)%w -> gas_cell s tab 48=panSem.Word order ->
let tag:=node_field_word nodes idx (n2w 24) in let ordinal:=order_slot order pos in
(tab+n2w 48)%w<>tag -> tag<>ordinal -> tag<>(tab+n2w 24)%w -> ordinal<>(tab+n2w 24)%w ->
evaluate(leaf_mark_code,s)=(Some(panSem.Return ret),t) ->
forall a,a<>tag ->a<>ordinal ->a<>(tab+n2w 24)%w ->memory t a=memory s a.
Proof.
intros T B I K P Dom Old tag ordinal Sep0 Sep1 Sep2 Sep3 E;rewrite leaf_mark_shape in E.
destruct (return_after_store _ _ _ _ _ _ E) as (u & Mark & Tail).
assert (Bits:eval s key_bit_count=Some(ValWord(bytes*n2w 8)%w)) by (cbn [key_bit_count eval extra.OPT_MMAP];rewrite K;reflexivity).
destruct (stored_word _ _ _ _ _ _ (node_field_eval s _ _ _ (n2w 24) B I) Bits Mark) as (Mapped & Tag & Other).
destruct (store_keeps_bindings _ _ _ _ Mark) as (Lu & _).
pose proof (proj1(evaluate_invariants _ _ _ _ Mark)) as Du.
assert (Tab:has_word u (strlit "t") tab) by (unfold has_word;rewrite Lu;exact T).
assert (Ord:eval u (table_arg 48)=Some(ValWord order)).
{ apply (header_read_at _ _ _ _ Tab);[rewrite Du;exact Dom|unfold gas_cell;rewrite Other by exact Sep0;exact Old]. }
assert (Pu:has_word u (strlit "pos") pos) by (unfold has_word;rewrite Lu;exact P).
assert (Iu:has_word u (strlit "n") idx) by (unfold has_word;rewrite Lu;exact I).
destruct (return_after_store _ _ _ _ _ _ Tail) as (v & Index & Tail2).
destruct (stored_word _ _ _ (Var Local(strlit "n")) _ _ (order_address_eval _ _ _ Ord Pu) Iu Index) as (_ & At & NotAt).
destruct (store_keeps_bindings _ _ _ _ Index) as (Lv & _).
assert (Tv:has_word v (strlit "t") tab) by (unfold has_word;rewrite Lv;exact Tab).
assert (Pv:has_word v (strlit "pos") pos) by (unfold has_word;rewrite Lv;exact Pu).
destruct (return_after_store _ _ _ _ _ _ Tail2) as (z & Count & End).
destruct (stored_word _ _ _ _ _ _ (increment_eval v _ _ (n2w 24) Tv) (increment_eval v _ _ (n2w 1) Pv) Count) as (_ & New & NotCount).
destruct (store_keeps_bindings _ _ _ _ Count) as (Lz & _).
rewrite evaluate_eqn in End;cbn [evaluate_body eval] in End;rewrite Lz,Lv,Lu,I in End;destruct (_<=?_) in End;[injection End as <- <-|discriminate End].
intros a Dt Do Dc;change(memory z a=memory s a);rewrite NotCount,NotAt,Other by assumption;reflexivity.
Qed.

Lemma leaf_after_copy_other {F} (s t:state 64 F) tab nodes idx bytes value pos order cap ret:
array_ranges tab nodes order cap -> w2n idx<=cap -> w2n pos<=cap ->
has_word s (strlit "t") tab -> has_word s (strlit "n") idx -> has_word s (strlit "klen") bytes ->
FLOOKUP (locals s) (strlit "value")=Some(Val value) ->
leaf_table_slot s tab 40 nodes -> leaf_table_slot s tab 24 pos -> leaf_table_slot s tab 48 order ->
evaluate(leaf_after_copy,s)=(Some(panSem.Return ret),t) ->
forall a,~internal_cells nodes idx a ->a<>order_slot order pos ->a<>(tab+n2w 24)%w ->
memory t a=memory s a.
Proof.
intros Layout Ix Bound T I K V (Dn & Mn) Count Ord Run.
destruct (returned_decl _ _ _ _ _ _ _ Run) as (v & last & Read & Body & ->).
change (eval s (table_arg 40)=Some v) in Read;rewrite (header_read_at _ _ _ _ T Dn Mn) in Read;injection Read as <-.
set (one:=set_var (strlit "nodes") (ValWord nodes) s) in *.
assert (B:has_word one (strlit "nodes") nodes) by apply bind_same.
assert (I1:has_word one (strlit "n") idx) by (apply bind_other;[discriminate|exact I]).
destruct (return_after_store _ _ _ _ _ _ Body) as (u & S0 & Tail).
pose proof (leaf_node_header_store one u tab nodes order idx cap (n2w 0) (Const(n2w 0)) _ Layout Ix ltac:(reflexivity) B I1 eq_refl S0) as F0.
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
intros a Outside DOrd DCount;assert(D:forall k,List.In k [0;8;16;24] ->a<>node_field_word nodes idx(n2w k))
by(intros k In Eq;apply Outside;exists k;auto).
destruct(leaf_allocation_separation tab nodes order cap idx pos Layout Ix Bound) as (Sep & Sep1 & Sep2 & Sep3 & _).
assert(O:memory fin a=memory endst a).
{ apply(leaf_mark_other endst fin tab nodes idx bytes pos order ret);try assumption;try exact(proj1 OrdE);try exact(proj2 OrdE);
try solve[apply D;cbn;auto 6];unfold has_word;rewrite Le;
first[exact Bp|exact Ip|exact P|apply bind_other;[discriminate|first[exact Tz|unfold has_word;rewrite Lz,Lu;apply bind_other;[discriminate|exact K]]]]. }
change(memory fin a=memory s a);rewrite O;
rewrite(store_scalar_other pre endst _ (Var Local(strlit "pos")) _ (Word pos) (node_field_eval pre _ _ _ (n2w 16) Bp Ip) P S16 a (D 16 ltac:(cbn;auto))).
change(memory z a=memory s a);rewrite(store_scalar_other u z _ (Var Local(strlit "value")) _ value (node_field_eval u _ _ _ (n2w 8) Bu Iu) Vu S8 a (D 8 ltac:(cbn;auto))).
exact(store_scalar_other one u _ (panLang.Const(n2w 0)) _ (Word(n2w 0)) (node_field_eval one _ _ _ (n2w 0) B I1) eq_refl S0 a (D 0 ltac:(cbn;auto))).
Qed.
End Qae9.

Module QadS.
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
Import QT QU QN Qat QaF QaO QqM Qj2 Qgy QQ QdG Qm4 Qft QY Qaj.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qad QfZ QZ Qae QaC QaI QaT Qau Qaj QaB QN QT Qfj Qkl Qa6 Qba Qa0 Qaq QcP Qha Qa8.
Import Qji QgZ Qj2 QcS Qi1.
Import Qhf.
Import QjP Qpu.
Import Qdw Qdt.
Import QaD QqK.
Import QlB Qsy.
Import QcE QCe QFy.
Import Qa1 QgB.
Import Q0J QfX QbxD.
Import Qae9 Qsk.
Theorem constructed_leaf_other {F} (s t:state 64 F) tab idx size stride keys nodes order pos cap value ret:
code s=guest_table -> has_word s (strlit "t") tab -> has_word s (strlit "n") idx ->
FLOOKUP (locals s) (strlit "value")=Some(Val value) ->
leaf_array_layout s tab idx size stride keys nodes order pos cap ->
evaluate(leaf_after_node,s)=(Some(panSem.Return ret),t) ->
forall a,w2n nodes<=w2n a ->~internal_cells nodes idx a ->a<>order_slot order pos ->a<>(tab+n2w 24)%w ->memory t a=memory s a.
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
intros a Lo Out Dist CountDist;transitivity(memory u a);[|exact(Upper a Lo)].
exact (leaf_after_copy_other u fin tab nodes idx (n2w size) value pos order cap ret Ranges Ix Bound
ltac:(unfold has_word;rewrite Lu;exact T2) ltac:(unfold has_word;rewrite Lu;exact I2) ltac:(unfold has_word;rewrite Lu;exact K2) Vu
(Slots 40 _ ltac:(lia) Nodes) (Slots 24 _ ltac:(lia) Count) (Slots 48 _ ltac:(lia) Ord) Stores a Out Dist CountDist).
Qed.
End QadS.

Module QUv.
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
Import QT QU QN Qat QaF QaO QqM Qj2 Qgy QQ QdG Qm4 Qft QY Qaj.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qad QfZ QZ Qae QaC QaI QaT Qau Qaj QaB QN QT Qfj Qkl Qa6 Qba Qa0 Qaq QcP Qha Qa8.
Import Qji QgZ Qj2 QcS Qi1.
Import Qhf.
Import QjP Qpu.
Import Qdw Qdt.
Import QaD QqK.
Import QlB Qsy.
Import QcE QCe QFy.
Import Qa1 QgB.
Import Q0J.
Import QadS Qsk.
Lemma next_leaf_layout {F} (s:state 64 F) tab keys nodes order pos size stride cap idx:
insertion_table_layout s tab keys nodes order pos size stride cap ->w2n idx<=cap ->
leaf_array_layout s tab idx size stride keys nodes order pos cap.
Proof.
intros (Ranges & Low & Room & P & Width & Len & Str & Key & Ns & Count & Ord) I.
pose proof Ranges as (_ & NR & OR);change(w2n heap_limit) with 2952790016 in OR.
assert(Times:w2n idx*stride<=cap*stride) by(apply N.mul_le_mono_r;exact I).
unfold leaf_array_layout;repeat first [assumption|split|solve[change(dimword 64) with 18446744073709551616;nia]|lia].
Qed.
Theorem unused_leaf_other {F} (s t:state 64 F) tab next size stride keys nodes order pos cap value ret :
mapped s -> has_word s (strlit "t") tab -> FLOOKUP(locals s)(strlit "value")=Some(Val value) ->
node_header s tab (n2w 0) next cap stride -> w2n next<=cap -> w2n pos<cap ->
insertion_table_layout s tab keys nodes order pos size stride cap ->
evaluate(function_body guestFn_htab_new_leaf,s)=(Some(panSem.Return ret),t) ->
forall a,w2n nodes<=w2n a ->~internal_cells nodes next a ->a<>order_slot order pos ->
a<>(tab+n2w 24)%w ->a<>(tab+n2w 64)%w ->memory t a=memory s a.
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
intros a Above Out Entry CountDist AllocDist;transitivity(memory pre a);[|exact(Outside a AllocDist)].
exact(constructed_leaf_other pre fin tab next size stride keys nodes order pos cap value ret Cp Tp (bind_same _ _ _) Vp
(next_leaf_layout pre tab keys nodes order pos size stride cap next LayoutP Ix) Tail a Above Out Entry CountDist).
Qed.
End QUv.

Module QTL.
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
Import QT QU QN Qat QaF QaO QqM Qj2 Qgy QQ QdG Qm4 Qft QY Qaj.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qad QfZ QZ Qae QaC QaI QaT Qau Qaj QaB QN QT Qfj Qkl Qa6 Qba Qa0 Qaq QcP Qha Qa8.
Import Qji QgZ Qj2 QcS Qi1.
Import Qhf.
Import QjP Qpu.
Import Qdw Qdt.
Import QaD QqK.
Import QlB Qsy.
Import QgB.

Import QR1 Qrc Qh7 QT3.
Theorem insertion_relink_values {F} (s t:state 64 F) tab nodes ni nl n p ret:
has_word s(strlit "t")tab ->eval s(table_arg 40)=Some(ValWord nodes) ->
has_word s(strlit "ni")ni ->has_word s(strlit "nl")nl ->
has_word s(strlit "n")n ->has_word s(strlit "p")p ->
evaluate(insertion_relink,s)=(Some(panSem.Return ret),t) ->forall cell,
memory t cell=memory s cell \/exists w,memory t cell=Word w /\ List.In(cell,w)(relink_word_pairs tab nodes ni nl n p).
Proof.
intros T Read I Leaf Sub Parent Run.
change(evaluate(Seq(Assign Local(strlit "nodes")(table_arg 40))relink_fields,s)=(Some(panSem.Return ret),t)) in Run.
rewrite evaluate_eqn in Run;cbn [evaluate_body] in Run;rewrite fix_clock_evaluate,(evaluate_eqn(Assign _ _ _)) in Run;
cbn [evaluate_body] in Run;rewrite Read in Run;destruct(is_valid_value _ _ _ _) in Run;[|discriminate Run].
lazymatch type of Run with evaluate(_,?u)=_=>set(mid:=u) in Run end.
exact(relink_value_footprint mid t tab nodes ni nl n p _ ltac:(apply bind_other;[discriminate|exact T])
ltac:(apply bind_same) ltac:(apply bind_other;[discriminate|exact I]) ltac:(apply bind_other;[discriminate|exact Leaf])
ltac:(apply bind_other;[discriminate|exact Sub]) ltac:(apply bind_other;[discriminate|exact Parent]) Run).
Qed.
End QTL.

Module QaQH.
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
Import Qa1 QR9 QcG QgF QQ Qhx QaF QaO QT QU QtU Qxo QaB QN QTs QaI Qf4.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import QgB QBD Qyi QbB QaT QdQ.
Import Qas8.
Import asm.
Definition byte_bit_test (x j:exp 64):exp 64:=
Cmp NotEqual (Op And [panLang.Shift ast.Lsr x (Op Sub [panLang.Const(n2w 7);j]);panLang.Const(n2w 1)]) (panLang.Const(n2w 0)).
Definition byte_test_word (x j:N):word 64:=
let shift:=w2n((n2w 7:word 64)-n2w j)%w in
if bool_decide(word_and(word_lsr(n2w x:word 64)shift)(n2w 1)=n2w 0) then n2w 0 else n2w 1.
Lemma byte_test_eval {F} (s:state 64 F) x j:
j<8 ->has_word s(strlit "x")(n2w x) ->has_word s(strlit "j")(n2w j) ->
eval s(byte_bit_test (Var Local(strlit "x"))(Var Local(strlit "j")))=Some(ValWord(byte_test_word x j)).
Proof.
intros Bound X J;cbn [byte_bit_test eval extra.OPT_MMAP];rewrite X,J.
assert(Cases:j=0 \/j=1 \/j=2 \/j=3 \/j=4 \/j=5 \/j=6 \/j=7) by lia.
unfold byte_test_word;set(z:=bool_decide(word_and(word_lsr(n2w x:word 64)(w2n((n2w 7:word 64)-n2w j)%w))(n2w 1)=n2w 0)).
transitivity(Some(ValWord(if negb z then (n2w 1:word 64) else n2w 0)));[|destruct z;reflexivity].
unfold z;repeat destruct Cases as [->|Cases];try subst j;reflexivity.
Qed.

Definition byte_hit x j:=bool_decide(byte_test_word x j<>n2w 0).
Definition bit_positions:list N:=[0;1;2;3;4;5;6;7].
Example all_nonzero_bytes_hit:
forallb(fun k=>existsb(byte_hit(N.of_nat k))bit_positions)(seq 1 255)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma nonzero_byte_position x:0<x<256 ->exists j,j<8 /\byte_test_word x j<>n2w 0.
Proof.
intros Range;pose proof all_nonzero_bytes_hit as All;apply List.forallb_forall with (x:=N.to_nat x) in All.
- rewrite N2Nat.id in All;apply List.existsb_exists in All as (j & In & Hit).
exists j;split;[unfold bit_positions in In;cbn [List.In] in In;lia|unfold byte_hit in Hit;apply bool_decide_spec in Hit;exact Hit].
- apply List.in_seq;lia.
Qed.
End QaQH.

Module QaXz.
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
Import Qa1 QR9 QcG QgF QQ Qhx QaF QaO QT QU QtU Qxo QaB QN QTs QaI Qf4.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import QgB QBD Qyi QbB QaT QdQ.
Import QaQH Qas8.
Lemma bit_body_fallthrough {F} (s t:state 64 F) x j r:
j<8 ->has_word s(strlit "x")(n2w x) ->has_word s(strlit "j")(n2w j) ->
evaluate(bit_body,s)=(r,t) ->match r with None=>byte_test_word x j=n2w 0
|Some panSem.Break|Some panSem.Continue=>False|_=>True end.
Proof.
intros Bound X J Run.
let term:=eval cbv [bit_body first_loop diff_body scan_body guestFn_htab_first_diff panLang.body] in bit_body in change bit_body with term in Run.
rewrite evaluate_eqn in Run;cbn [evaluate_body] in Run;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _)) in Run;cbn [evaluate_body] in Run.
fold (byte_bit_test(Var Local(strlit "x"))(Var Local(strlit "j"))) in Run;rewrite(byte_test_eval s x j Bound X J) in Run.
cbn [ValWord] in Run;destruct(bool_decide(byte_test_word x j=n2w 0)) eqn:Zero.
- apply bool_decide_spec in Zero;cbn [negb] in Run;rewrite(evaluate_eqn panLang.Skip) in Run;cbn [evaluate_body] in Run;
rewrite evaluate_eqn in Run;cbn [evaluate_body] in Run;destruct(eval _ _);[destruct(is_valid_value _ _ _ _)|];injection Run as <- <-;auto.
- cbn [negb] in Run;rewrite(evaluate_eqn(panLang.Return _)) in Run;cbn [evaluate_body] in Run;
destruct(eval _ _);[destruct(_<=?_)|];injection Run as <- <-;exact Logic.I.
Qed.

Lemma bit_loop_reaches_hit {F} (s t:state 64 F) x j hit:
j<=hit ->hit<8 ->byte_test_word x hit<>n2w 0 ->
has_word s(strlit "x")(n2w x) ->has_word s(strlit "j")(n2w j) ->
evaluate(While bit_guard bit_body,s)<>(None,t).
Proof.
remember(clock s) as fuel;revert s Heqfuel j;induction fuel as [fuel IH] using(well_founded_induction N.lt_wf_0).
intros s -> j Before End Hit X J Run.
assert(Go:j<8) by lia.
assert(G:eval s bit_guard=Some(ValWord(n2w 1))).
{ cbn [bit_guard local_arg eval];rewrite J;cbn [ValWord word_cmp];rewrite word_lt_Zs;unfold Zs.
rewrite !w2n_n2w,!N.mod_small by(change(dimword 64) with 18446744073709551616;lia).
change(INT_MIN 64) with 9223372036854775808;destruct(N.leb_spec 9223372036854775808 j);[lia|].
change(9223372036854775808<=?8) with false;assert(K:(Z.of_N j <? Z.of_N 8)%Z=true) by(apply Z.ltb_lt;lia);change(Some(ValWord(if (Z.of_N j <? Z.of_N 8)%Z then (n2w 1:word 64) else n2w 0))=Some(ValWord(n2w 1)));rewrite K;reflexivity. }
rewrite evaluate_eqn in Run;cbn [evaluate_body] in Run;rewrite G in Run;cbn [ValWord] in Run;
change(negb(bool_decide((n2w 1:word 64)=n2w 0))) with true in Run.
destruct(clock s=?0) eqn:Zero;[discriminate Run|apply N.eqb_neq in Zero];rewrite fix_clock_evaluate in Run.
pose proof(counter_effect_sound (strlit "j") bit_body 1 eq_refl (dec_clock s) _ J) as Step.
pose proof(acts_keep (strlit "x") bit_body eq_refl (dec_clock s) _ X) as Keep.
destruct(evaluate(bit_body,dec_clock s)) as [rr u] eqn:B;pose proof(bit_body_fallthrough (dec_clock s) u x j rr Go X J B) as Fall.
destruct rr as [[]|];try discriminate Run;try contradiction.
cbn [effect_post] in Keep,Step;rewrite word_add_n2w in Step;pose proof(evaluate_clock _ _ _ _ B) as Cl;cbn [clock dec_clock set_clock] in Cl.
assert(j<>hit) by(intros ->;contradiction).
exact(IH (clock u) ltac:(lia) u eq_refl (j+1) ltac:(lia) End Hit Keep Step Run).
Qed.
Corollary nonzero_bit_search {F} (s t:state 64 F) x:
0<x<256 ->has_word s(strlit "x")(n2w x) ->has_word s(strlit "j")(n2w 0) ->
evaluate(While bit_guard bit_body,s)<>(None,t).
Proof. intros Range X J;destruct(nonzero_byte_position x Range) as (h & End & Hit);exact(bit_loop_reaches_hit s t x 0 h (N.le_0_l h) End Hit X J). Qed.
End QaXz.

Module Qa0g.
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
Import Qa1 QR9 QcG QgF QQ Qhx QaF QaO QT QU QtU Qxo QaB QN QTs QaI Qf4.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import QgB QBD Qyi QbB QaT QdQ.
Import QaQH Qas8.
Import QaXz Qac Qba QaM.
Lemma different_byte_exits {F} (s t:state 64 F) x:
0<x<256 ->eval s byte_diff=Some(ValWord(n2w x)) ->evaluate(diff_body,s)<>(None,t).
Proof.
intros Range Diff Run;rewrite diff_structure in Run;destruct(normal_decl _ _ _ _ _ _ Run) as (v & fin & V & SeqRun & _).
rewrite Diff in V;injection V as <-;set(mid:=set_var(strlit "x")(ValWord(n2w x))s) in *.
rewrite evaluate_eqn in SeqRun;cbn [evaluate_body] in SeqRun;rewrite fix_clock_evaluate in SeqRun.
destruct(evaluate(If branch_guard bit_search panLang.Skip,mid)) as [[rr|] u] eqn:IfRun;[discriminate SeqRun|].
assert(X:has_word mid(strlit "x")(n2w x)) by apply bind_same.
assert(Nz:(n2w x:word 64)<>n2w 0) by(intro Eq;apply(f_equal w2n) in Eq;rewrite w2n_n2w,N.mod_small in Eq;[change(x=0) in Eq;lia|change(x<18446744073709551616);lia]).
rewrite evaluate_eqn in IfRun;cbn [evaluate_body branch_guard local_arg eval] in IfRun;rewrite X in IfRun;cbn [ValWord word_cmp] in IfRun.
destruct(bool_decide((n2w x:word 64)=n2w 0)) eqn:Test;[apply bool_decide_spec in Test;contradiction|].
change(evaluate(bit_search,mid)=(None,u)) in IfRun.
destruct(normal_decl _ _ _ _ _ _ IfRun) as (z & last & [= <-] & Loop & _).
lazymatch type of Loop with evaluate(_,?st)=_=>exact(nonzero_bit_search st last x Range ltac:(apply bind_other;[discriminate|exact X]) (bind_same _ _ _) Loop) end.
Qed.

Definition byte_witness {F} (base:state 64 F) a b index :=
forall(u:state 64 F),state_frame u=state_frame base ->has_word u(strlit "a")a ->has_word u(strlit "b")b ->
has_word u(strlit "i")(n2w index) ->exists x,0<x<256 /\eval u byte_diff=Some(ValWord(n2w x)).
Lemma different_byte_loop {F} (base s t:state 64 F) a b i hit size:
code s=guest_table ->state_frame s=state_frame base ->
byte_witness base a b hit ->has_word s(strlit "a")a ->has_word s(strlit "b")b ->
i<=hit ->hit<size ->size<dimword 64 ->cursor s(strlit "i")(strlit "key_len") i size ->
evaluate(While diff_guard diff_body,s)<>(None,t).
Proof.
remember(clock s) as fuel;revert s Heqfuel i;induction fuel as [fuel IH] using(well_founded_induction N.lt_wf_0).
intros s -> i Code Frame Witness A B Before End Fit (I & L) Run.
assert(G:eval s diff_guard=Some(ValWord(n2w 1))).
{ cbn [diff_guard local_arg eval];rewrite I,L;cbn [ValWord word_cmp];rewrite word_lo_w2n,!w2n_n2w,!N.mod_small by lia;
destruct(N.ltb_spec i size);[reflexivity|lia]. }
rewrite evaluate_eqn in Run;cbn [evaluate_body] in Run;rewrite G in Run;cbn [ValWord] in Run;
change(negb(bool_decide((n2w 1:word 64)=n2w 0))) with true in Run.
destruct(clock s=?0) eqn:Z;[discriminate Run|apply N.eqb_neq in Z];rewrite fix_clock_evaluate in Run.
pose proof(diff_effect (F:=F) (strlit "i") (fun w=>(w+n2w 1)%w) ltac:(discriminate) ltac:(discriminate) eq_refl
(acts_checked (strlit "i") advance_byte 1 eq_refl) (dec_clock s) _ I) as Inc.
destruct(evaluate(diff_body,dec_clock s)) as [[rr|] u] eqn:Body;[destruct rr|];try discriminate Run;try contradiction;
try solve[exact(diff_body_no_break _ _ Body)].
assert(Dist:i<>hit).
{ intros ->;destruct(Witness (dec_clock s) Frame A B I) as (x & Range & Eval);exact(different_byte_exits _ _ _ Range Eval Body). }
pose proof(@read_only_observation F _ (fun y=>y) (fun _=>false) ltac:(intros f Bad;discriminate Bad) diff_body eq_refl (dec_clock s) u _ Code Body) as Fu.
pose proof(evaluate_clock _ _ _ _ Body) as Cl;cbn [clock dec_clock set_clock] in Cl;rewrite word_add_n2w in Inc.
apply(IH (clock u) ltac:(lia) u eq_refl (i+1) (eq_trans(evaluate_code_invariant _ _ _ _ Body) Code) (eq_trans Fu Frame) Witness);
try lia;try exact Run;unfold cursor,has_word in *;try split;try exact Inc;
first[rewrite(framed_sound (strlit "a") diff_body eq_refl _ _ _ Body Logic.I);exact A
|rewrite(framed_sound (strlit "b") diff_body eq_refl _ _ _ Body Logic.I);exact B
|rewrite(framed_sound (strlit "key_len") diff_body eq_refl _ _ _ Body Logic.I);exact L].
Qed.
End Qa0g.

Module Qh9.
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
Import Qa1 QR9 QcG QgF QQ Qhx QaF QaO QT QU QtU Qxo QaB QN QTs QaI Qf4.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import QgB QBD Qyi QbB QaT QdQ.
Import QaQH Qas8.
Import QaXz Qac Qba QaM.
Import Qa0g.
Definition loaded_byte {F} (s:state 64 F) a:=mem_load_byte(memory s)(memaddrs s)(be s)a.
Lemma byte_xor_range (x y:word 8):x<>y ->0<N.lxor(w2n x)(w2n y)<256.
Proof.
intro D;assert(Pos:N.lxor(w2n x)(w2n y)<>0) by
(intro Zero;apply (proj1(N.lxor_eq_0_iff _ _)) in Zero;apply D;rewrite <-(n2w_w2n x),<-(n2w_w2n y),Zero;reflexivity).
pose proof(w2n_lt x) as X;pose proof(w2n_lt y) as Y;change(dimword 8) with 256 in X,Y.
pose proof(N.log2_lxor(w2n x)(w2n y)) as Bound.
pose proof(N.log2_le_mono (w2n x) 255 ltac:(lia)) as LX;pose proof(N.log2_le_mono (w2n y) 255 ltac:(lia)) as LY.
change(N.log2 255) with 7 in LX,LY.
set(v:=N.lxor(w2n x)(w2n y)) in *;assert(G:0<v) by lia;pose proof(N.log2_spec v G) as Spec.
pose proof(N.pow_le_mono_r 2 (N.succ(N.log2 v)) 8 ltac:(lia) ltac:(lia));change(2^8) with 256 in H;lia.
Qed.
Lemma mismatching_loaded_bytes {F} (s:state 64 F) a b index x y:
loaded_byte s (a+n2w index)%w=Some x ->loaded_byte s (b+n2w index)%w=Some y ->x<>y ->
byte_witness s a b index.
Proof.
intros AX BY Dist u Fr A B I;exists(N.lxor(w2n x)(w2n y));split;[apply byte_xor_range,Dist|].
assert(M:memory u=memory s) by exact(f_equal (@memory 64 F) Fr).
assert(Dom:memaddrs u=memaddrs s) by exact(f_equal (@memaddrs 64 F) Fr).
assert(Endian:be u=be s) by exact(f_equal (@be 64 F) Fr).
assert(Probe:forall key addr w,has_word u key addr ->loaded_byte s(addr+n2w index)%w=Some w ->
eval u(LoadByte(Op Add[Var Local key;Var Local(strlit "i")]))=Some(ValWord(w2w w))).
{ intros key addr w V R;cbn [eval extra.OPT_MMAP];rewrite V,I.
change(match mem_load_byte(memory u)(memaddrs u)(be u)(addr+(n2w index+n2w 0))%w with
|Some z=>Some(ValWord(w2w z:word 64))|None=>None end=Some(ValWord(w2w w))).
rewrite (proj1 WORD_ADD_0),M,Dom,Endian;unfold loaded_byte in R;rewrite R;reflexivity. }
unfold byte_diff,probe,read_address,local_arg;cbn [eval extra.OPT_MMAP] in Probe |- *.
rewrite(Probe _ _ _ A AX),(Probe _ _ _ B BY).
change(Some(ValWord(word_xor(w2w x:word 64)(word_xor(w2w y)(n2w 0))))=Some(ValWord(n2w(N.lxor(w2n x)(w2n y)))):Prop).
unfold word_xor,w2w;rewrite !w2n_n2w;change(w2n(n2w 0:word 64)) with 0;rewrite N.lxor_0_r.
pose proof(w2n_lt x) as X;pose proof(w2n_lt y) as Y;change(dimword 8) with 256 in X,Y;change(dimword 64) with 18446744073709551616;repeat rewrite N.mod_small by lia;reflexivity.
Qed.
End Qh9.

Module Qaat.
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
Import QT QU QN Qat QaF QaO QqM Qj2 Qgy QQ QdG Qm4 Qft QY Qaj.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qad QfZ QZ Qae QaC QaI QaT Qau Qaj QaB QN QT Qfj Qkl Qa6 Qba Qa0 Qaq QcP Qha Qa8.
Import Qji QgZ Qj2 QcS Qi1.
Import Qhf.
Import QjP Qpu.
Import Qdw Qdt.
Import QaD QqK.
Import QlB Qsy.
Import QcE QCe QFy.
Import Q2G QsL.
Import QbbA QBq QiU Qrc.
Import alignment.
Import Qsk QR1 QTL Qh9.
Definition away_from_links tab nodes cap (cell:word 64):=
(forall off,off<=64 ->cell<>(tab+n2w off)%w) /\
(forall idx off,w2n idx<=cap ->off<32 ->cell<>node_field_word nodes idx(n2w off)).
Lemma key_byte_away tab nodes order cap a:array_ranges tab nodes order cap ->
w2n tab+88<=w2n a ->w2n a<w2n nodes ->away_from_links tab nodes cap(byte_align a).
Proof.
intros (_ & Room & _) Lo Hi;assert(Lane:w2n(byte_align a)=w2n a/8*8) by(unfold byte_align;rewrite w2n_align;reflexivity).
split.
- intros off Fit E;apply(f_equal w2n) in E;rewrite(frame_slot_offset tab off ltac:(pose proof(w2n_lt a);lia)) in E;lia.
- intros idx off B O E;apply(f_equal w2n) in E;
assert(Small:w2n(n2w off:word 64)=off) by(rewrite w2n_n2w,N.mod_small;[reflexivity|change(off<18446744073709551616);lia]).
rewrite(bounded_node_field nodes idx(n2w off)cap ltac:(pose proof(w2n_lt order);lia) B ltac:(lia)) in E;lia.
Qed.
Lemma frame_byte_from_cell {F} prog (s t:state 64 F) r a:evaluate(prog,s)=(r,t) ->
memory t(byte_align a)=memory s(byte_align a) ->loaded_byte t a=loaded_byte s a.
Proof. intros Run Keep;destruct(evaluate_invariants _ _ _ _ Run) as (D & _ & E & _);unfold loaded_byte,mem_load_byte;rewrite Keep,D,E;reflexivity. Qed.
Theorem unused_internal_bytes {F} (s t:state 64 F) tab nodes order next cap bit ret:
array_ranges tab nodes order cap ->w2n next<=cap ->
code s=guest_table ->has_word s(strlit "t")tab ->has_word s(strlit "bit")bit ->
unused_node_header s tab next(n2w cap) ->leaf_table_slot s tab 40 nodes ->
evaluate(function_body guestFn_htab_new_internal,s)=(Some(panSem.Return ret),t) ->
forall a,away_from_links tab nodes cap(byte_align a) ->loaded_byte t a=loaded_byte s a.
Proof.
intros (_ & _ & OR) Next Code T Bit Head Ns Run a (Header & Nodes).
assert(Small:cap<dimword 64) by(change(w2n heap_limit) with 2952790016 in OR;change(dimword 64) with 18446744073709551616;lia).
destruct(unused_internal_words _ _ _ _ _ _ _ _ Code T Bit Head ltac:(rewrite w2n_n2w,N.mod_small by exact Small;exact Next) Ns Run) as (_ & Mem).
apply(frame_byte_from_cell _ _ _ _ _ Run);rewrite Mem,initialized_word_elsewhere.
- destruct(decide _) as [Eq|];[exfalso;apply(Header 64 ltac:(lia));exact Eq|reflexivity].
- intros (off & In & Eq);apply(Nodes next off Next ltac:(cbn [List.In] in In;lia));exact Eq.
Qed.
Theorem relink_bytes {F} (s t:state 64 F) tab nodes cap ni nl n p ret:
w2n ni<=cap ->w2n nl<=cap ->w2n n<=cap ->w2n p<=cap ->
has_word s(strlit "t")tab ->eval s(table_arg 40)=Some(ValWord nodes) ->
has_word s(strlit "ni")ni ->has_word s(strlit "nl")nl ->has_word s(strlit "n")n ->has_word s(strlit "p")p ->
evaluate(insertion_relink,s)=(Some(panSem.Return ret),t) ->
forall a,away_from_links tab nodes cap(byte_align a) ->loaded_byte t a=loaded_byte s a.
Proof.
intros BI BL BN BP T B I L N P Run a (Header & Nodes);apply(frame_byte_from_cell _ _ _ _ _ Run).
destruct(insertion_relink_values _ _ _ _ _ _ _ _ _ T B I L N P Run(byte_align a)) as [Same|(w & V & In)];[exact Same|exfalso].
unfold relink_word_pairs in In;cbn [List.In] in In;repeat destruct In as [Eq|In];try contradiction;apply(f_equal fst) in Eq;cbn [fst] in Eq.
all:first[match type of Eq with node_field_word _ ?idx(n2w ?off)=_=>apply(Nodes idx off ltac:(assumption) ltac:(lia));symmetry;exact Eq end|apply(Header 56 ltac:(lia));symmetry;exact Eq].
Qed.
End Qaat.

Module QbBm.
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
Import Qa1 QR9 QcG QgF QQ Qhx QaF QaO QT QU QtU Qxo QaB QN QTs QaI Qf4.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import QgB QBD Qyi QbB QaT QdQ.
Import QaQH Qas8.
Import QaXz Qh9.
Definition matches_testbit (x j:N) :=
Bool.eqb (byte_hit x j) (N.testbit x (7-j)).
Example reflected_byte_bits:
forallb(fun x=>forallb(matches_testbit(N.of_nat x))bit_positions)(seq 0 256)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma byte_hit_testbit x j:x<256 -> j<8 ->
byte_hit x j=N.testbit x (7-j).
Proof.
intros X J;pose proof reflected_byte_bits as All.
apply List.forallb_forall with (x:=N.to_nat x) in All;[|apply List.in_seq;lia].
apply List.forallb_forall with (x:=j) in All.
- unfold matches_testbit in All;rewrite N2Nat.id in All;apply Bool.eqb_prop;exact All.
- unfold bit_positions;cbn [List.In];lia.
Qed.
Theorem xor_byte_discriminator (x y:word 8) j:
j<8 -> (byte_test_word (N.lxor(w2n x)(w2n y)) j<>n2w 0 <->
byte_hit(w2n x)j<>byte_hit(w2n y)j).
Proof.
intro J;pose proof(w2n_lt x) as X;pose proof(w2n_lt y) as Y;change(dimword 8) with 256 in X,Y.
assert(Small:N.lxor(w2n x)(w2n y)<256).
{ destruct(decide(x=y)) as [->|D];[rewrite N.lxor_nilpotent;reflexivity|exact(proj2(byte_xor_range x y D))]. }
rewrite <-(bool_decide_spec (byte_test_word (N.lxor(w2n x)(w2n y)) j<>n2w 0));fold(byte_hit(N.lxor(w2n x)(w2n y))j).
rewrite !byte_hit_testbit by assumption;rewrite N.lxor_spec.
destruct(N.testbit(w2n x)(7-j)),(N.testbit(w2n y)(7-j));cbn;intuition congruence.
Qed.
End QbBm.

Module QbBn.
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
Import Qa1 QR9 QcG QgF QQ Qhx QaF QaO QT QU QtU Qxo QaB QN QTs QaI Qf4.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import QgB QBD Qyi QbB QaT QdQ.
Import QaQH Qas8.
Import QaXz.
Lemma returning_bit_is_set {F} (s t:state 64 F) x j v:
j<8 ->has_word s(strlit "x")(n2w x) ->has_word s(strlit "j")(n2w j) ->
evaluate(bit_body,s)=(Some(panSem.Return v),t) ->byte_test_word x j<>n2w 0.
Proof.
intros Bound X J Run.
let term:=eval cbv [bit_body first_loop diff_body scan_body guestFn_htab_first_diff panLang.body] in bit_body in change bit_body with term in Run.
rewrite evaluate_eqn in Run;cbn [evaluate_body] in Run;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _)) in Run;cbn [evaluate_body] in Run.
fold (byte_bit_test(Var Local(strlit "x"))(Var Local(strlit "j"))) in Run;rewrite(byte_test_eval s x j Bound X J) in Run.
cbn [ValWord] in Run;destruct(bool_decide(byte_test_word x j=n2w 0)) eqn:Zero.
- apply bool_decide_spec in Zero;cbn [negb] in Run;rewrite(evaluate_eqn panLang.Skip) in Run;cbn [evaluate_body] in Run;
rewrite evaluate_eqn in Run;cbn [evaluate_body] in Run;destruct(eval _ _);[destruct(is_valid_value _ _ _ _)|];discriminate Run.
- intro Bad;rewrite Bad in Zero;discriminate Zero.
Qed.
Lemma first_set_bit_result {F} (s t:state 64 F) x i j v:
j<=8 ->has_word s(strlit "x")(n2w x) -> has_word s (strlit "i") (n2w i) -> has_word s (strlit "j") (n2w j) ->
evaluate(While bit_guard bit_body,s)=(Some(panSem.Return v),t) -> exists b,j<=b<8 /\ v=ValWord(n2w(i*8+b)) /\ byte_test_word x b<>n2w 0 /\ forall k,j<=k<b ->byte_test_word x k=n2w 0.
Proof.
remember (clock s) as fuel;revert s Heqfuel j;induction fuel as [fuel IH] using (well_founded_induction N.lt_wf_0).
intros s -> j Bound X I J E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite fix_clock_evaluate in E.
assert (G:eval s bit_guard=Some(ValWord(if j<?8 then n2w 1 else n2w 0))).
{ cbn [bit_guard local_arg eval];rewrite J;cbn [ValWord word_cmp];rewrite word_lt_Zs;unfold Zs.
rewrite !w2n_n2w,!N.mod_small by (change (dimword 64) with 18446744073709551616;lia).
change (INT_MIN 64) with 9223372036854775808;destruct (N.leb_spec 9223372036854775808 j);[lia|].
change (9223372036854775808<=?8) with false.
destruct (N.ltb_spec j 8), (Z.ltb_spec (Z.of_N j) (Z.of_N 8));try lia;reflexivity. }
rewrite G in E;destruct (N.ltb_spec j 8) as [Go|];[|discriminate E].
cbn [ValWord] in E;change (negb(bool_decide((n2w 1:word 64)=n2w 0))) with true in E.
destruct (clock s=?0) eqn:Z;[discriminate E|apply N.eqb_neq in Z].
pose proof (counter_effect_sound (strlit "i") bit_body 0 eq_refl (dec_clock s) _ I) as Keep.
pose proof (counter_effect_sound (strlit "j") bit_body 1 eq_refl (dec_clock s) _ J) as Step.
pose proof(acts_keep (strlit "x") bit_body eq_refl (dec_clock s) _ X) as Xnext.
destruct (evaluate(bit_body,dec_clock s)) as [[r|] u] eqn:B;[destruct r|];try discriminate E;cbn [effect_post] in Keep,Step,Xnext;try contradiction.
- assert (v0=v) by congruence;subst v0;exists j;split;[lia|split;[exact(bit_body_return (dec_clock s) u i j v I J B)|split;[exact(returning_bit_is_set (dec_clock s) u x j v Go X J B)|intros;lia]]].
- pose proof(evaluate_clock _ _ _ _ B) as Cl;cbn [clock dec_clock set_clock] in Cl;rewrite (proj1 WORD_ADD_0) in Keep;rewrite word_add_n2w in Step;
destruct(IH (clock u) ltac:(lia) u eq_refl (j+1) ltac:(lia) Xnext Keep Step E) as (b & Bounds & Ret & Hit & Before).
exists b;split;[lia|split;[exact Ret|split;[exact Hit|]]];intros k Range;destruct(N.eq_dec k j) as [->|Dif];[exact(bit_body_fallthrough (dec_clock s) u x j None Go X J B)|apply Before;lia].
Qed.
End QbBn.

Module QbFn.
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
Import Qa1 QR9 QcG QgF QQ Qhx QaF QaO QT QU QtU Qxo QaB QN QTs QaI Qf4.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import QgB QBD Qyi QbB QaT QdQ.
Import QaQH Qas8.
Import QaXz Qh9.
Import QbBm QbBn Qba QaM.
Lemma diff_loaded_pair {F} (s:state 64 F) a b i val:
has_word s(strlit "a")a ->has_word s(strlit "b")b ->has_word s(strlit "i")(n2w i) ->
eval s byte_diff=Some val ->exists x y,loaded_byte s(a+n2w i)%w=Some x /\loaded_byte s(b+n2w i)%w=Some y /\
val=ValWord(n2w(N.lxor(w2n x)(w2n y))).
Proof.
intros A B I V.
assert(Read:forall key addr,has_word s key addr ->
eval s(LoadByte(Op Add[Var Local key;Var Local(strlit "i")]))=
match loaded_byte s(addr+n2w i)%w with Some z=>Some(ValWord(w2w z:word 64))|None=>None end).
{ intros key addr K;cbn [eval extra.OPT_MMAP];rewrite K,I.
change(match loaded_byte s(addr+(n2w i+n2w 0))%w with Some z=>Some(ValWord(w2w z:word 64))|None=>None end=match loaded_byte s(addr+n2w i)%w with Some z=>Some(ValWord(w2w z:word 64))|None=>None end).
rewrite(proj1 WORD_ADD_0);reflexivity. }
unfold byte_diff,probe,read_address,local_arg in V;cbn [eval extra.OPT_MMAP] in Read,V.
rewrite(Read _ _ A),(Read _ _ B) in V.
destruct(loaded_byte s(a+n2w i)%w) as [x|] eqn:X;destruct(loaded_byte s(b+n2w i)%w) as [y|] eqn:Y;try discriminate V.
exists x,y;split;[reflexivity|split;[reflexivity|]].
change(Some(ValWord(word_xor(w2w x:word 64)(word_xor(w2w y)(n2w 0))))=Some val) in V;injection V as <-.
unfold word_xor,w2w;rewrite !w2n_n2w;change(w2n(n2w 0:word 64)) with 0;rewrite N.lxor_0_r.
pose proof(w2n_lt x) as U;pose proof(w2n_lt y) as W;change(dimword 8) with 256 in U,W;change(dimword 64) with 18446744073709551616;repeat rewrite N.mod_small by lia;reflexivity.
Qed.
Lemma returning_byte_split {F} (s t:state 64 F) a b i v :
has_word s(strlit "a")a ->has_word s(strlit "b")b ->has_word s (strlit "i") (n2w i) -> evaluate(diff_body,s)=(Some(panSem.Return v),t) ->
exists x y j,loaded_byte s(a+n2w i)%w=Some x /\loaded_byte s(b+n2w i)%w=Some y /\j<8 /\
v=ValWord(n2w(i*8+j)) /\byte_hit(w2n x)j<>byte_hit(w2n y)j /\
forall k,k<j ->byte_hit(w2n x)k=byte_hit(w2n y)k.
Proof.
intros A Base I E;rewrite diff_structure in E;destruct (returned_decl _ _ _ _ _ _ _ E) as (val & final & Read & Run & _).
destruct(diff_loaded_pair _ _ _ _ _ A Base I Read) as (x & y & X & Y & ->).
set (pre:=set_var (strlit "x") (ValWord(n2w(N.lxor(w2n x)(w2n y)))) s) in *.
rewrite evaluate_eqn in Run;cbn [evaluate_body] in Run;rewrite fix_clock_evaluate in Run.
destruct (evaluate(If branch_guard bit_search panLang.Skip,pre)) as [[r|] u] eqn:B;
[injection Run as -> _|unfold advance_byte in Run;rewrite evaluate_eqn in Run;cbn [evaluate_body] in Run;destruct (eval _ _) in Run;try discriminate Run;destruct (is_valid_value _ _ _ _) in Run;discriminate Run].
rewrite evaluate_eqn in B;cbn [evaluate_body] in B;destruct (eval pre branch_guard) as [[[w]| | ]|] in B;try discriminate B.
destruct (negb _) in B;[|rewrite evaluate_eqn in B;discriminate B].
destruct (returned_decl _ _ _ _ _ _ _ B) as (zero & z & [= <-] & Loop & _).
lazymatch type of Loop with evaluate(_,?st)=_=>destruct(first_set_bit_result st z (N.lxor(w2n x)(w2n y)) i 0 v ltac:(lia)
ltac:(apply bind_other;[discriminate|apply bind_same]) ltac:(apply bind_other;[discriminate|apply bind_other;[discriminate|exact I]])
(bind_same _ _ _) Loop) as (j & Bounds & Ret & Hit & Earlier) end.
exists x,y,j;repeat split;try assumption;try lia.
- apply(proj1(xor_byte_discriminator x y j ltac:(lia)));exact Hit.
- intros k Small;destruct(decide(byte_hit(w2n x)k=byte_hit(w2n y)k)) as [Same|Diff];[exact Same|].
exfalso;apply(proj2(xor_byte_discriminator x y k ltac:(lia)) Diff);apply Earlier;lia.
Qed.
End QbFn.

Module Qbc5.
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
Import Qa1 QR9 QcG QgF QQ Qhx QaF QaO QT QU QtU Qxo QaB QN QTs QaI Qf4.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import QgB QBD Qyi QbB QaT QdQ.
Import QaQH Qas8.
Import QaXz Qac Qba QaM.
Import Qa0g.
Import Qh9.
Theorem strictly_different_bit {F} (s t:state 64 F) a b hit size ret:
code s=guest_table ->has_word s(strlit "a")a ->has_word s(strlit "b")b ->hit<size ->byte_witness s a b hit ->
has_word s (strlit "key_len") (n2w size) -> size*8<dimword 64 ->
evaluate(function_body guestFn_htab_first_diff,s)=(Some(panSem.Return ret),t) ->
exists d,ret=ValWord d /\ w2n d<size*8.
Proof.
intros Code A B Hit Witness L Fit E;destruct (returned_decl _ _ _ _ _ _ _ E) as (zero & u & [= <-] & Body & _).
set (entry:=set_var (strlit "i") (ValWord(n2w 0)) s) in *.
assert (Cur:cursor entry (strlit "i") (strlit "key_len") 0 size) by
(unfold cursor,entry,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto).
change (evaluate(Seq(While diff_guard diff_body) (panLang.Return(Panop Mul[Var Local(strlit "key_len");Const(n2w 8)])),entry)=(Some(panSem.Return ret),u)) in Body.
rewrite evaluate_eqn in Body;cbn [evaluate_body] in Body;rewrite fix_clock_evaluate in Body.
destruct (evaluate(While diff_guard diff_body,entry)) as [[o|] v] eqn:Loop.
- injection Body as -> _;destruct (diff_loop_range entry v size 0 _ ltac:(lia) ltac:(lia) Cur Loop) as (index & Small & ->).
eexists;split;[reflexivity|rewrite w2n_n2w,N.mod_small by lia;lia].
- exfalso;eapply(different_byte_loop s entry v a b 0 hit size Code eq_refl Witness);[apply bind_other;[discriminate|exact A]|apply bind_other;[discriminate|exact B]|apply N.le_0_l|exact Hit|lia|exact Cur|exact Loop].
Qed.
Corollary first_diff_strict {F} (s t:state 64 F) a b hit size x y ret:
code s=guest_table ->has_word s(strlit "a")a ->has_word s(strlit "b")b ->has_word s(strlit "key_len")(n2w size) ->
hit<size ->size*8<dimword 64 ->loaded_byte s(a+n2w hit)%w=Some x ->loaded_byte s(b+n2w hit)%w=Some y ->x<>y ->
evaluate(function_body guestFn_htab_first_diff,s)=(Some(panSem.Return ret),t) ->
exists d,ret=ValWord d /\w2n d<size*8.
Proof. intros C A B L Hit Fit X Y Diff Run;exact(strictly_different_bit _ _ _ _ _ _ _ C A B Hit (mismatching_loaded_bytes _ _ _ _ _ _ X Y Diff) L Fit Run). Qed.
End Qbc5.

Module QbJW.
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
Import Qa1 QR9 QcG QgF QQ Qhx QaF QaO QT QU QtU Qxo QaB QN QTs QaI Qf4.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import QgB QBD Qyi QbB QaT QdQ.
Import QaQH Qas8.
Import QaXz Qh9.
Import QbBm QbBn Qba QaM.
Import QbFn Qac Qa0g Qbc5.
Import byte alignment.
Lemma distinct_lane (a b:word 64):a<>b ->byte_align a=byte_align b ->w2n a mod 8<>w2n b mod 8.
Proof.
intros Diff Eq Off;apply Diff;apply word_eq_w2n;apply(f_equal w2n) in Eq;unfold byte_align in Eq;rewrite !w2n_align in Eq.
change(w2n a/8*8=w2n b/8*8) in Eq;pose proof(N.div_mod(w2n a)8 ltac:(discriminate));pose proof(N.div_mod(w2n b)8 ltac:(discriminate));lia.
Qed.
Theorem byte_copy_effect {F} (s t:state 64 F) dst src a b:
eval s dst=Some(ValWord a) ->eval s src=Some(ValWord b) ->
evaluate(StoreByte dst (LoadByte src),s)=(None,t) ->
exists w,loaded_byte s b=Some w /\loaded_byte t a=Some w /\
forall other,other<>a ->loaded_byte t other=loaded_byte s other.
Proof.
intros D S Run;rewrite evaluate_eqn in Run;cbn [evaluate_body eval] in Run;rewrite D,S in Run;
cbn [ValWord] in Run;fold(loaded_byte s b) in Run;destruct(loaded_byte s b) as [w|] eqn:Read;[|discriminate Run].
unfold mem_store_byte in Run;destruct(memory s(byte_align a)) as [old] eqn:Old.
destruct(classical_dec(pred_set.IN (byte_align a)(memaddrs s))) as [Dom|];[|discriminate Run].
injection Run as <-;exists w;split;[reflexivity|].
assert(W:(w2w(w2w w:word 64):word 8)=w).
{ unfold w2w;rewrite w2n_n2w,N.mod_small;[apply n2w_w2n|pose proof(w2n_lt w) as W;change(dimword 8) with 256 in W;change(dimword 64) with 18446744073709551616;lia]. }
unfold loaded_byte,mem_load_byte;cbn [memory set_memory be memaddrs];rewrite W.
split.
- rewrite combin.APPLY_UPDATE_THM;destruct(decide _) as [|Bad];[|contradiction];destruct(classical_dec _) as [|Bad];[rewrite get_byte_set_byte by (change(8<=64);lia);reflexivity|contradiction].
- intros other Diff;rewrite combin.APPLY_UPDATE_THM;destruct(decide _) as [Same|];[|reflexivity];rewrite <-Same,Old.
destruct(classical_dec _);[rewrite get_byte_set_byte_irrelevant;[reflexivity|split;[change(16<=64);lia|apply distinct_lane;congruence]]|reflexivity].
Qed.
End QbJW.

Module QUF.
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
Import Qa1 QR9 QcG QgF QQ Qhx QaF QaO QT QU QtU Qxo QaB QN QTs QaI Qf4.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import QgB QBD Qyi QbB QaT QdQ.
Import QaQH Qas8.
Import QaXz Qh9.
Import QbBm QbBn Qba QaM.
Import QbFn Qac Qa0g Qbc5.
Import byte alignment.
Import QbJW.
Definition byte_offset (base:word 64)(j:N):=(base+n2w j)%w.
Definition copy_prefix {F} (initial now:state 64 F) dst src count:=
(forall j,j<count ->loaded_byte now(byte_offset dst j)=loaded_byte initial(byte_offset src j)) /\
(forall addr,(forall j,j<count ->addr<>byte_offset dst j) ->loaded_byte now addr=loaded_byte initial addr).
Lemma copy_prefix_empty {F} (s:state 64 F) dst src:copy_prefix s s dst src 0.
Proof. split;intros;[lia|reflexivity]. Qed.
Lemma byte_offset_value base j:w2n base+j<dimword 64 ->w2n(byte_offset base j)=w2n base+j.
Proof.
intro Fit;unfold byte_offset,word_add;rewrite !w2n_n2w;rewrite (N.mod_small j) by lia;apply N.mod_small;lia.
Qed.
Theorem advance_copy_prefix {F} (initial s t:state 64 F) dst src size i de se:
w2n dst+size<=dimword 64 ->w2n src+size<=dimword 64 ->
(w2n dst+size<=w2n src \/w2n src+size<=w2n dst) ->i<size ->copy_prefix initial s dst src i ->
eval s de=Some(ValWord(byte_offset dst i)) ->eval s se=Some(ValWord(byte_offset src i)) ->
evaluate(StoreByte de(LoadByte se),s)=(None,t) ->copy_prefix initial t dst src (i+1).
Proof.
intros D S Sep Small (Copied & Other) DE SE Run.
destruct(byte_copy_effect s t de se _ _ DE SE Run) as (w & Read & Write & Kept).
assert(Original:loaded_byte s(byte_offset src i)=loaded_byte initial(byte_offset src i)).
{ apply Other;intros j J E;apply(f_equal w2n) in E;rewrite !byte_offset_value in E by lia;lia. }
split.
- intros j J;destruct(N.eq_dec j i) as [->|Diff];[congruence|].
rewrite Kept;[apply Copied;lia|intro E;apply(f_equal w2n) in E;rewrite !byte_offset_value in E by lia;lia].
- intros addr Away;rewrite Kept;[apply Other;intros j J;apply Away;lia|apply Away;lia].
Qed.
End QUF.

Module QGj.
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
Import Qa1 QR9 QcG QgF QQ Qhx QaF QaO QT QU QtU Qxo QaB QN QTs QaI Qf4.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import QgB QfX Qkl QMG Qdw Qba QUN QDu QbB Qm4 QdG Qjt.
Import QaA3 Qcs.

Lemma insert_break_binding {F} (s t:state 64 F) key :
key<>strlit "b" -> evaluate(insert_body,s)=(Some panSem.Break,t) ->
FLOOKUP(locals t) key=FLOOKUP(locals s) key.
Proof.
intros Diff E.
let p:=eval cbv [insert_body insert_loop insert_path site function_body guestFn_htab_set panLang.body] in insert_body in change insert_body with p in E.
rewrite evaluate_eqn in E;cbn [evaluate_body] in E.
lazymatch type of E with context[eval s ?e]=>destruct(eval s e) as [v|] end;try discriminate E.
destruct (bool_decide _) in E;try discriminate E.
lazymatch type of E with context[evaluate(Seq ?p ?q,?st)]=>set(inner:=st) in *;destruct(evaluate(Seq p q,inner)) as [r u] eqn:R in E end.
injection E as -> <-;rewrite evaluate_eqn in R;cbn [evaluate_body] in R;rewrite fix_clock_evaluate,(evaluate_eqn (If _ _ _)) in R;cbn [evaluate_body] in R.
lazymatch type of R with context[eval inner ?g]=>destruct(eval inner g) as [[[w]| | ]|] in R end;try discriminate R.
destruct(negb _) in R.
- rewrite (evaluate_eqn panLang.Break) in R;injection R as <-.
change (FLOOKUP (res_var (locals inner) (strlit "b",FLOOKUP (locals s) (strlit "b"))) key=FLOOKUP (locals s) key).
rewrite FLOOKUP_pan_res_var_thm;unfold inner;cbn [set_locals locals];rewrite FLOOKUP_UPDATE;repeat destruct(decide _);congruence.
- rewrite (evaluate_eqn panLang.Skip) in R;cbn [evaluate_body] in R.
exfalso;lazymatch type of R with evaluate(?q,_)=_=>exact(falls_through_sound q eq_refl _ _ _ R) end.
Qed.

Definition walk_positions {F} (s:state 64 F) (live:word 64->Prop) := exists i p,
has_word s (strlit "n") i /\ live i /\ has_word s (strlit "p") p /\ (p=n2w 0 \/ live p).

Theorem insertion_walk_positions {F} (s t:state 64 F) nodes bits live tag d :
ordered_nodes s nodes bits live tag -> has_word s (strlit "nodes") nodes ->
has_word s (strlit "d") d -> w2n d<=w2n bits -> walk_positions s live ->
evaluate(insert_loop,s)=(None,t) -> walk_positions t live.
Proof.
remember(clock s) as fuel;revert s Heqfuel;induction fuel as [fuel IH] using (well_founded_induction N.lt_wf_0).
intros s -> O B D Cut (i & p & I & Live & P & Parent) Run;rewrite insert_shape,evaluate_eqn in Run;cbn [evaluate_body] in Run;rewrite fix_clock_evaluate in Run.
destruct(eval s (cursor_guard (strlit "n"))) as [[[w]| | ]|] in Run;try discriminate Run.
destruct(negb _) in Run;[|injection Run as <-;exists i,p;auto].
destruct(clock s=?0) eqn:Z in Run;try discriminate Run;apply N.eqb_neq in Z.
destruct(evaluate(insert_body,dec_clock s)) as [res u] eqn:E in Run.
assert (Repeat:repeats_loop res=true -> walk_positions u live /\ ordered_nodes u nodes bits live tag /\ has_word u (strlit "nodes") nodes /\ has_word u (strlit "d") d).
{ intro Rep;destruct(O _ Live) as (Tag & Width & Edges).
destruct(decide(tag i=bits)) as [Eq|Ne].
- exfalso;destruct(insertion_child_step (dec_clock s) u nodes i d (tag i) i i res B I D Tag ltac:(rewrite Eq;lia) E Rep) as (Lt & _);rewrite Eq in Lt;lia.
- destruct(Edges Ne) as (l & h & L & H & VL & VH & _).
destruct(insertion_child_step (dec_clock s) u nodes i d (tag i) l h res B I D Tag ltac:(auto) E Rep) as (_ & [->| ->]).
all:split;[lazymatch goal with |-walk_positions (set_var _ (ValWord ?child) _) _ =>exists child,i end;
split;[apply bind_same|split;[assumption|split;[apply bind_other;[discriminate|apply bind_same]|auto]]]|].
all:split;[exact O|split];repeat (apply bind_other;[discriminate|]);assumption. }
assert (Step:clock u<clock s) by (pose proof(evaluate_clock _ _ _ _ E) as Cl;cbn [dec_clock set_clock clock] in Cl;lia).
destruct res as [r|];[destruct r|];try discriminate Run.
all:try (destruct(Repeat eq_refl) as (Positions & Ou & Bu & Du);exact(IH _ Step u eq_refl Ou Bu Du Cut Positions Run)).
injection Run as <-;exists i,p;split;[|split;[exact Live|split;[|exact Parent]]].
- unfold has_word;rewrite (insert_break_binding _ _ (strlit "n") ltac:(discriminate) E);exact I.
- unfold has_word;rewrite (insert_break_binding _ _ (strlit "p") ltac:(discriminate) E);exact P.
Qed.

Import QRA QrC QaT Qau Qac.
End QGj.

Module QaNO.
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
Import QT QU QN Qat QaF QaO QqM Qj2 Qgy QQ QdG Qm4 Qft QY Qaj.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qad QfZ QZ Qae QaC QaI QaT Qau Qaj QaB QN QT Qfj Qkl Qa6 Qba Qa0 Qaq QcP Qha Qa8.
Import Qi1.
Import Qsy.
Lemma heap_bind_frames {F} k e q (s t:state 64 F) p bytes ret:
code s=guest_table -> heap_ptr_at s p -> w2n p<=w2n heap_limit -> eval s e=Some(ValWord bytes) ->
evaluate(DecCall k One (strlit "alloc") [e] q,s)=(Some(panSem.Return ret),t) ->
exists (entry final:state 64 F) next,locals entry=locals s |+ (k,ValWord p) /\ memory entry=memory s /\
code entry=guest_table /\ heap_ptr_at entry next /\ w2n p+w2n bytes<=w2n next /\ w2n next<=w2n heap_limit /\
evaluate(q,entry)=(Some(panSem.Return ret),final) /\ memory final=memory t /\ globals final=globals t.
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
Lemma relocation_frames {F} key off width q cap stride d (s t:state 64 F) tab heap ret:
key<>strlit "t" -> key<>strlit "stride" -> key<>strlit "ncap" -> key<>strlit "nodecap" ->
off<88 -> (forall s:state 64 F,growth_locals s cap stride -> eval s width=Some(ValWord(n2w d))) ->
(2*cap+1)*d<dimword 64 -> (cap+1)*d+32<dimword 64 ->
growth_stage_entry s tab heap cap stride ->
evaluate(grow_stage key off width q,s)=(Some(panSem.Return ret),t) ->
exists next (w fin:state 64 F), growth_stage_entry w tab next cap stride /\ w2n heap+(2*cap+1)*d<=w2n next /\
gas_cell w tab off=panSem.Word heap /\ (forall field,field+8<=88 -> field<>off -> gas_cell w tab field=gas_cell s tab field) /\
evaluate(q,w)=(Some(panSem.Return ret),fin) /\ memory fin=memory t /\ globals fin=globals t.
Proof.
intros Kt Ks Kn Kc Off Width Large Small (Code & T & Loc & N & Hp & Below & Limit) E.
destruct (heap_bind_frames key _ _ s t heap _ ret Code Hp Limit (growth_amount_named _ _ _ _ _ N (Width _ Loc)) E)
as (u & fin & next & Lu & Mu & Cu & Hu & Space & Lim & Run & Result).
assert (U:has_word u (strlit "t") tab /\ growth_locals u cap stride /\ has_word u (strlit "ncap") (n2w(2*cap)) /\ has_word u key heap).
{ destruct Loc as (Old & Str);unfold growth_locals,has_word in *;rewrite Lu,!FLOOKUP_UPDATE;repeat split;repeat match goal with |-context[if decide ?P then _ else _]=>destruct (decide P) end;congruence. }
destruct U as (Tu & Locu & Nu & Dest).
destruct (seq_return_after _ _ _ _ _ (frame_statement_exit (copy_call _ _ _) eq_refl) Run) as (v & Copy & Tail).
rewrite w2n_n2w,(N.mod_small _ _ Large) in Space.
assert (Room:w2n heap+(cap+1)*d<=dimword 64) by (pose proof(w2n_lt next);nia).
destruct (copy_call_range u v (Var Local key) (table_arg off) _ heap ((cap+1)*d) Cu Dest (grow_amount_eval _ _ _ _ (proj1 Locu) (Width _ Locu)) Small Room Copy) as (Lv & Outside).
assert (Gv:globals v=globals u) by exact(globals_check_sound _ copy_globals_env (copy_call _ _ _) eq_refl u v _ Cu Copy).
assert (Tv:has_word v (strlit "t") tab) by (unfold has_word;rewrite Lv;exact Tu).
assert (Dv:has_word v key heap) by (unfold has_word;rewrite Lv;exact Dest).
destruct (return_after_store _ _ _ _ _ _ Tail) as (w & Put & End).
destruct (stored_word _ _ _ (Var Local key) _ _ (increment_eval v _ _ (n2w off) Tv) Dv Put) as (_ & Slot & Other).
destruct (store_keeps_bindings _ _ _ _ Put) as (Lw & Gw).
assert (Tw:has_word w (strlit "t") tab) by (unfold has_word;rewrite Lw;exact Tv).
assert (Locw:growth_locals w cap stride) by (unfold growth_locals,has_word in *;rewrite Lw,Lv;exact Locu).
assert (Nw:has_word w (strlit "ncap") (n2w(2*cap))) by (unfold has_word;rewrite Lw,Lv;exact Nu).
assert (Hw:heap_ptr_at w next) by (unfold heap_ptr_at;rewrite Gw,Gv;exact Hu).
assert (Cw:code w=guest_table) by (rewrite (evaluate_code_invariant _ _ _ _ Put),(evaluate_code_invariant _ _ _ _ Copy);exact Cu).
exists next,w,fin;split;[unfold growth_stage_entry;repeat first [assumption|solve [lia]|split]|].
split;[exact Space|split;[exact Slot|split;[|auto]]].
intros field Range Different;unfold gas_cell;rewrite Other,Outside,Mu;[reflexivity|left;rewrite frame_slot_offset by (pose proof(w2n_lt heap);lia);lia|].
intro Eq;apply offset_equal in Eq;[lia|change (field<18446744073709551616);lia|change (off<18446744073709551616);lia].
Qed.
Lemma relocated_stages_heap {F} (s t:state 64 F) tab heap cap stride ret:
growth_stage_entry s tab heap cap stride -> growth_fits cap stride -> allocated_growth_fits cap stride ->
evaluate(grow_arrays,s)=(Some(panSem.Return ret),t) ->
(relocated_arrays t tab heap cap stride /\ gas_cell t tab 24=gas_cell s tab 24) /\
exists stop,heap_ptr_at t stop /\ w2n tab+88<=w2n stop /\ w2n stop<=w2n heap_limit.
Proof.
intros Entry Fit Large E;unfold grow_arrays in E.
pose proof Entry as (_ & _ & _ & _ & _ & Low & _).
destruct (relocation_frames (strlit "keys") 32 (Var Local(strlit "stride")) _ cap stride stride s t tab heap ret ltac:(discriminate) ltac:(discriminate) ltac:(discriminate) ltac:(discriminate) ltac:(lia)
(fun u Loc=>proj2 Loc) (Large stride ltac:(auto)) (Fit stride ltac:(auto)) Entry E)
as (nodes & w & fin & Ew & KeyRoom & Key & KeepK & Run & Result & G1).
destruct (relocation_frames (strlit "nodes") 40 (Const(n2w 32)) _ cap stride 32 w fin tab nodes ret ltac:(discriminate) ltac:(discriminate) ltac:(discriminate) ltac:(discriminate) ltac:(lia)
(fun u Loc=>eq_refl) (Large 32 ltac:(auto)) (Fit 32 ltac:(auto)) Ew Run)
as (order & x & z & Ex & NodeRoom & Node & KeepN & Run2 & Result2 & G2).
destruct (relocation_frames (strlit "order") 48 (Const(n2w 8)) _ cap stride 8 x z tab order ret ltac:(discriminate) ltac:(discriminate) ltac:(discriminate) ltac:(discriminate) ltac:(lia)
(fun u Loc=>eq_refl) (Large 8 ltac:(auto)) (Fit 8 ltac:(auto)) Ex Run2)
as (stop & y & last & (Cy & Ty & Loy & Ny & Hp & Ly & Limit) & OrderRoom & Ord & KeepO & Run3 & Result3 & G3).
assert (Last:forall f,f=24 \/ f=32 \/ f=40 \/ f=48 -> gas_cell t tab f=gas_cell y tab f).
{ intros f Cases;pose proof(growth_finish_header cap stride f ltac:(lia) ltac:(lia) y last tab stop ret Cy Ty Loy Ny Hp Ly Limit Run3) as H.
unfold growth_header_post,gas_cell in *;rewrite <-Result,<-Result2,<-Result3,H;destruct (N.eqb_spec f 80);[lia|reflexivity]. }
assert (Heap:exists stop,heap_ptr_at t stop /\ w2n tab+88<=w2n stop /\ w2n stop<=w2n heap_limit).
{ exists stop;split;[|auto]. unfold heap_ptr_at in *;rewrite <-G1,<-G2,<-G3.
rewrite (globals_check_sound _ copy_globals_env grow_finish eq_refl y last _ Cy Run3);exact Hp. }
split;[|exact Heap]. split;[exists nodes,order;split;[unfold array_ranges;lia|]|].
- split;[exact Low|split;[exact KeyRoom|]].
rewrite (Last 32 ltac:(auto)),KeepO,KeepN by lia;rewrite (Last 40 ltac:(auto)),KeepO by lia;rewrite (Last 48 ltac:(auto));auto.
- rewrite (Last 24 ltac:(auto)),KeepO,KeepN,KeepK by lia;reflexivity.
Qed.
Theorem grow_relocation_heap {F} (s t:state 64 F) tab heap cap stride ret:
code s=guest_table -> has_word s (strlit "t") tab -> heap_ptr_at s heap ->
w2n tab+88<=w2n heap -> w2n heap<=w2n heap_limit ->
memaddrs s (tab+n2w 80)%w -> gas_cell s tab 80=panSem.Word(n2w cap) ->
memaddrs s (tab+n2w 8)%w -> gas_cell s tab 8=panSem.Word(n2w stride) ->
growth_fits cap stride -> allocated_growth_fits cap stride ->
evaluate(function_body guestFn_htab_grow,s)=(Some(panSem.Return ret),t) -> (relocated_arrays t tab heap cap stride /\ gas_cell t tab 24=gas_cell s tab 24) /\
exists stop,heap_ptr_at t stop /\ w2n tab+88<=w2n stop /\ w2n stop<=w2n heap_limit.
Proof.
intros Code T Hp Low Lim D C Ds S Fits Large E.
rewrite grow_shape in E;destruct (returned_decl _ _ _ _ _ _ _ E) as (old & z & R & Body & ->).
rewrite (header_read_at _ _ _ _ T D C) in R;injection R as <-.
destruct (returned_decl _ _ _ _ _ _ _ Body) as (v & u & V & Tail & ->).
cbn [grow_double eval extra.OPT_MMAP set_var set_locals locals] in V;rewrite FLOOKUP_UPDATE in V.
change (Some(ValWord((n2w cap:word 64)*n2w 2)%w)=Some v) in V;rewrite word_mul_n2w,N.mul_comm in V;injection V as <-.
lazymatch type of Tail with evaluate(_,?st)=_=>set (pre:=st) in * end.
assert (Tp:has_word pre (strlit "t") tab) by (unfold pre,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact T).
destruct (returned_decl _ _ _ _ _ _ _ Tail) as (v & last & R & End & ->).
rewrite (header_read_at pre tab 8 _ Tp Ds S) in R;injection R as <-.
lazymatch type of End with evaluate(_,?st)=_=>apply (relocated_stages_heap st last tab heap cap stride ret);[|exact Fits|exact Large|exact End] end.
unfold growth_stage_entry;repeat first [assumption|exact Code|exact Hp|split];unfold has_word,pre;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto.
Qed.
End QaNO.

Module Qa3V.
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
Import QT QU QN Qat QaF QaO QqM Qj2 Qgy QQ QdG Qm4 Qft QY Qaj.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qad QfZ QZ Qae QaC QaI QaT Qau Qaj QaB QN QT Qfj Qkl Qa6 Qba Qa0 Qaq QcP Qha Qa8.
Import Qji QgZ Qj2 QcS Qi1.
Import Qhf.
Import QjP Qpu.
Import Qdw Qdt.
Import QaD QqK.
Import QlB Qsy.
Import QcE QaNO.
Lemma grow_call_heap {F} (s t:state 64 F) tab heap cap stride:
code s=guest_table -> has_word s (strlit "t") tab -> growth_header s tab heap cap stride ->
w2n tab+88<=w2n heap -> w2n heap<=w2n heap_limit -> growth_fits cap stride -> allocated_growth_fits cap stride ->
evaluate(grow_call,s)=(None,t) -> (relocated_arrays t tab heap cap stride /\ gas_cell t tab 24=gas_cell s tab 24) /\
exists stop,heap_ptr_at t stop /\ w2n tab+88<=w2n stop /\ w2n stop<=w2n heap_limit.
Proof.
intros C T (Hp & D & Cap & Ds & S) Low Lim Fit Large E;unfold grow_call in E.
rewrite evaluate_eqn in E;cbn [evaluate_body extra.OPT_MMAP eval] in E;rewrite T in E;cbn [option.OPTION_BIND Basics.compose] in E.
assert (Fn:FLOOKUP guest_table (strlit "htab_grow")=Some([(strlit "t",One)],(function_body guestFn_htab_grow,One))) by (vm_compute;reflexivity).
unfold lookup_code in E;rewrite C,Fn in E;destruct (_ && _)%bool in E;try discriminate E.
destruct (clock s=?0) in E;try discriminate E;rewrite fix_clock_evaluate in E.
lazymatch type of E with context[evaluate(_,?st)]=>set (entry:=st) in * end.
destruct (evaluate(function_body guestFn_htab_grow,entry)) as [[r|] u] eqn:R;[destruct r|];try discriminate E.
destruct (negb _) in E;try discriminate E;injection E as <-.
exact(grow_relocation_heap entry u tab heap cap stride _ C ltac:(reflexivity) Hp Low Lim D Cap Ds S Fit Large R).
Qed.
Lemma grow_call_layout_heap {F} (s t:state 64 F) tab heap size stride pos cap :
code s=guest_table -> has_word s (strlit "t") tab -> growth_header s tab heap cap stride ->
w2n tab+88<=w2n heap -> w2n heap<=w2n heap_limit -> growth_fits cap stride -> allocated_growth_fits cap stride ->
growth_leaf_slots s tab size pos -> w2n pos<=2*cap -> size<=stride ->
evaluate(grow_call,s)=(None,t) ->
exists nodes order stop,insertion_table_layout t tab heap nodes order pos size stride (2*cap) /\
heap_ptr_at t stop /\ w2n tab+88<=w2n stop /\ w2n stop<=w2n heap_limit.
Proof.
intros Code T Head Low Lim Fit Large ((Dl & Len) & (Dp & Pos) & Dom) P Width Run.
destruct(grow_call_heap s t tab heap cap stride Code T Head Low Lim Fit Large Run) as
(((nodes & order & Ranges & Start & Room & K & N & O) & Count) & stop & Hstop).
pose proof (grow_call_length _ _ _ _ _ _ Code T Head Low Lim Fit Large Run) as L.
pose proof (grow_call_header _ _ _ _ _ _ 8 ltac:(auto) Code T Head Low Lim Fit Large Run) as Str.
pose proof (proj1(evaluate_invariants _ _ _ _ Run)) as Dt.
destruct Head as (_ & _ & _ & Ds & S);change (gas_cell t tab 8=gas_cell s tab 8) in Str.
exists nodes,order,stop;split;[|exact Hstop].
unfold insertion_table_layout,leaf_table_slot;repeat first [assumption|solve [rewrite Dt;apply Dom;auto]|solve [rewrite Dt;assumption]|solve [congruence]|split].
Qed.
Theorem grown_node_table_layout {F} (s t:state 64 F) tab heap idx size stride pos cap ret:
code s=guest_table -> has_word s (strlit "t") tab -> node_header s tab (n2w 0) idx cap stride ->
heap_ptr_at s heap -> w2n tab+88<=w2n heap -> w2n heap<=w2n heap_limit -> cap<dimword 64 ->
growth_fits cap stride -> allocated_growth_fits cap stride -> growth_leaf_slots s tab size pos ->
cap<w2n idx<=2*cap -> w2n pos<=2*cap -> size<=stride -> size+32<dimword 64 ->
evaluate(function_body guestFn_htab_new_node,s)=(Some(panSem.Return ret),t) ->
exists nodes order stop,insertion_table_layout t tab heap nodes order pos size stride (2*cap) /\
heap_ptr_at t stop /\ w2n tab+88<=w2n stop /\ w2n stop<=w2n heap_limit.
Proof.
intros Code T Head Hp Low Lim Small Fit Large Slots (Grow & Ix) P Width Size Run.
destruct (Head _ _ (or_introl eq_refl)) as (Df & F0).
destruct (Head _ _ (or_intror(or_introl eq_refl))) as (Dn & Nv).
rewrite new_node_shape in Run;destruct (returned_decl _ _ _ _ _ _ _ Run) as (f & last & Read & Body & ->).
rewrite (header_read_at _ _ _ _ T Df F0) in Read;injection Read as <-.
set (one:=set_var (strlit "f") (ValWord(n2w 0)) s) in *.
assert (T1:has_word one (strlit "t") tab) by (apply bind_other;[discriminate|exact T]).
assert (G:eval one free_node_test=Some(ValWord(n2w 0))) by (unfold one;cbn [free_node_test eval set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
apply (skipped_guard _ _ _ _ _ _ G) in Body.
destruct (returned_decl _ _ _ _ _ _ _ Body) as (n & finish & Read & Tail & ->).
change (eval one (table_arg 64)=Some n) in Read;rewrite (header_read_at _ _ _ _ T1 Dn Nv) in Read;injection Read as <-.
set (two:=set_var (strlit "next") (ValWord idx) one) in *.
assert (T2:has_word two (strlit "t") tab) by (apply bind_other;[discriminate|exact T1]).
destruct (seq_return_after _ _ _ _ _ (fun a b r R=>Qcs.falls_through_sound (If grow_node_test grow_call panLang.Skip) eq_refl a b _ R) Tail) as (u & Guard & End).

destruct (Head 80 _ (or_intror(or_intror(or_introl eq_refl)))) as (Dc & C).
destruct (Head 8 _ (or_intror(or_intror(or_intror eq_refl)))) as (Ds & S).
assert (H:growth_header two tab heap cap stride) by (unfold growth_header;auto).
assert (Test:eval two grow_node_test=Some(ValWord(n2w 1))).
{ unfold grow_node_test;cbn [eval];rewrite (header_read_at two tab 80 _ T2 Dc C).
assert (I:has_word two (strlit "next") idx) by apply bind_same;rewrite I;cbn [ValWord word_cmp];rewrite word_lo_w2n,w2n_n2w,N.mod_small by exact Small.
destruct (N.ltb_spec cap (w2n idx));[reflexivity|lia]. }
rewrite evaluate_eqn in Guard;cbn [evaluate_body] in Guard;rewrite Test in Guard;change (evaluate(grow_call,two)=(None,u)) in Guard.
destruct(grow_call_layout_heap two u tab heap size stride pos cap Code T2 H Low Lim Fit Large Slots P Width Guard) as
(nodes & order & stop & Layout & Hstop & Lstop & Limit).
assert (Tu:has_word u (strlit "t") tab) by (unfold has_word;rewrite (proj1(discard_done _ _ _ _ Guard));exact T2).
assert(Cu:code u=guest_table) by exact(eq_trans (evaluate_code_invariant _ _ _ _ Guard) (Code:code two=guest_table)).
assert(Gl:globals finish=globals u) by exact(globals_check_sound _ copy_globals_env node_finish eq_refl u finish _ Cu End).
exists nodes,order,stop;split;[|split;[change(heap_ptr_at finish stop);unfold heap_ptr_at;rewrite Gl;exact Hstop|auto]].
pose proof Layout as (Ranges & Start & Room & Bound & W & Len & Str & K & N & Pos & O).
assert(Keep:forall f w,f<64 -> leaf_table_slot u tab f w -> leaf_table_slot finish tab f w).
{ intros f w B [Dom Old];split;[rewrite (proj1(evaluate_invariants _ _ _ _ End));exact Dom|rewrite(node_finish_keeps u finish tab ret f B Tu End);exact Old]. }
change(insertion_table_layout finish tab heap nodes order pos size stride (2*cap)).
unfold insertion_table_layout;repeat first [assumption|solve[eapply Keep;[lia|assumption]]|split].
Qed.
End Qa3V.

Module Qbok.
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
Import QT QU QN Qat QaF QaO QqM Qj2 Qgy QQ QdG Qm4 Qft QY Qaj.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qad QfZ QZ Qae QaC QaI QaT Qau Qaj QaB QN QT Qfj Qkl Qa6 Qba Qa0 Qaq QcP Qha Qa8.
Import Qji QgZ Qj2 QcS Qi1.
Import Qhf.
Import QjP Qpu.
Import Qdw Qdt.
Import QaD QqK.
Import QlB Qsy.
Import QcE QCe QFy.
Import Qa1 QgB.
Import Q0J.
Import QsL Qa3V.
Theorem growing_leaf_layout {F} (s t:state 64 F) tab heap next size stride keys nodes order pos cap value ret :
mapped s -> has_word s (strlit "t") tab -> FLOOKUP(locals s)(strlit "value")=Some(Val value) ->
node_header s tab (n2w 0) next cap stride -> heap_ptr_at s heap -> w2n tab+88<=w2n heap -> w2n heap<=w2n heap_limit ->
2<=cap -> cap<w2n next<=cap+1 -> insertion_table_layout s tab keys nodes order pos size stride cap ->
evaluate(function_body guestFn_htab_new_leaf,s)=(Some(panSem.Return ret),t) ->
exists ns ord stop,ret=ValWord next /\ heap_ptr_at t stop /\ w2n tab+88<=w2n stop /\ w2n stop<=w2n heap_limit /\
node_header t tab (n2w 0) (next+n2w 1)%w (2*cap) stride /\
insertion_table_layout t tab heap ns ord (pos+n2w 1)%w size stride (2*cap).
Proof.
intros M T V Head Hp Low Lim Min Grow Layout0 Run.
pose proof Layout0 as (Ranges & KeyLow & Room & P & Width & Len & Str & K & N & Count & O).
pose proof Ranges as (_ & RoomN & RoomO);change (w2n heap_limit) with 2952790016 in RoomO.
assert (Small:cap+2<dimword 64 /\ size+32<dimword 64) by (change (dimword 64) with 18446744073709551616;nia).
rewrite leaf_allocation_code in Run.
destruct (returned_bind_state _ _ _ _ _ _ _ _ Run) as (vs & pc & ls & sh & id & z & fin & A & L & Node & Tail & ->).
cbn [extra.OPT_MMAP eval] in A;rewrite T in A;injection A as <-.
assert (Fn:FLOOKUP guest_table (strlit "htab_new_node")=Some([(strlit "t",One)],(function_body guestFn_htab_new_node,One))) by (vm_compute;reflexivity).
unfold lookup_code in L;rewrite (proj1 M),Fn in L;destruct (_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Node with evaluate(_,?st)=_=>set (entry:=st) in * end.
lazymatch type of Tail with evaluate(_,?st)=_=>set (pre:=st) in * end.


assert (Fit:growth_fits cap stride /\ allocated_growth_fits cap stride).
{ unfold growth_fits,allocated_growth_fits;split;intros d [->|[->| ->]];change (dimword 64) with 18446744073709551616;nia. }
destruct Fit as [Fit Large].
assert(Slots:growth_leaf_slots entry tab size pos) by (split;[exact Len|split;[exact Count|intros f [->|[->| ->]];first [exact(proj1 K)|exact(proj1 N)|exact(proj1 O)]]]).
destruct(grown_node_table_layout entry z tab heap next size stride pos cap id (proj1 M) eq_refl Head Hp Low Lim ltac:(lia)
Fit Large Slots ltac:(lia) ltac:(lia) Width ltac:(lia) Node) as (ns & ord & stop & Lz & Hz & Bz & Limit).
destruct(unused_allocation_header entry z tab heap next cap stride id (proj1 M) eq_refl Head Hp Low Lim ltac:(lia) Fit Large Node) as (-> & Header).
unfold next_capacity in Header;destruct(N.ltb_spec cap (w2n next));[|lia].
assert (Cp:code pre=guest_table) by (change (code z=guest_table);rewrite (evaluate_code_invariant _ _ _ _ Node);exact(proj1 M)).
assert (Tp:has_word pre (strlit "t") tab) by (apply bind_other;[discriminate|exact T]).
assert (Vp:FLOOKUP(locals pre)(strlit "value")=Some(Val value)) by (unfold pre;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact V).

destruct(finish_leaf_layout pre fin tab next (n2w 0) (next+n2w 1)%w size stride heap ns ord pos (2*cap) value ret
Cp Tp (bind_same _ _ _) Vp Header Lz ltac:(lia) ltac:(lia) Tail) as (Id & Gl & Hf & Lf).
exists ns,ord,stop;split;[exact Id|split;[change(heap_ptr_at fin stop);unfold heap_ptr_at;rewrite Gl;exact Hz|auto]].
Qed.
End Qbok.

Module QaSy.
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
Import Qa1 QR9 QcG QgF QQ Qhx QaF QaO QT QU QtU Qxo QaB QN QTs QaI Qf4.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import QgB QBD Qyi QbB QaT QdQ.
Import QaQH Qas8.
Import QaXz Qac Qba QaM.
Import Qa0g.
Import Qh9.
Import alignment byte.
Definition different_keys {F} (s:state 64 F) (a b:word 64) size :=
exists i x y,i<size /\ loaded_byte s(a+n2w i)%w=Some x /\loaded_byte s(b+n2w i)%w=Some y /\x<>y.
Lemma aligned_byte_read {F} (s:state 64 F) p w j:
aligned 3 p ->memaddrs s p ->memory s p=Word w ->j<8 ->
loaded_byte s(p+n2w j)%w=Some(get_byte(n2w j)w(be s)).
Proof.
intros Align Dom Cell J.
assert(A:byte_align(p+n2w j)%w=p).
{ apply(align_add_aligned 3);split;[exact Align|rewrite w2n_n2w,N.mod_small;[exact J|change(j<18446744073709551616);lia]]. }
apply aligned_iff in Align;change(w2n p mod 8=0) in Align.
assert(L:w2n(p+n2w j)%w mod 8=j).
{ unfold word_add;rewrite !w2n_n2w;change(dimword 64) with 18446744073709551616.
pose proof(w2n_lt p) as Fit;change(w2n p<18446744073709551616) in Fit.
rewrite (N.mod_small j) by lia;rewrite(N.mod_small (w2n p+j)) by lia;rewrite N.Div0.add_mod,Align,N.add_0_l,!N.mod_small by lia;reflexivity. }
unfold loaded_byte,mem_load_byte;rewrite A,Cell;destruct(classical_dec _);[|contradiction].
f_equal;rewrite <-(get_byte_cycle (p+n2w j)%w _ _ ltac:(change(8<=64);lia));change(dimindex 64/8) with 8;rewrite L;reflexivity.
Qed.
Theorem different_aligned_words {F} (s:state 64 F) a b off size x y:
let p:=(a+n2w off)%w in let q:=(b+n2w off)%w in
off+8<=size ->aligned 3 p ->aligned 3 q ->memaddrs s p ->memaddrs s q ->
memory s p=Word x ->memory s q=Word y ->x<>y ->different_keys s a b size.
Proof.
intros p q Room AP AQ DP DQ X Y Diff.
assert(W:exists j,j<8 /\get_byte(n2w j)x(be s)<>get_byte(n2w j)y(be s)).
{ apply NNPP;intro None;apply Diff;apply(word_eq_of_get_byte _ _ (be s));[split;[change(8<=64);lia|exists 8;reflexivity]|].
intros j B;apply NNPP;intros Neq;apply None;exists j;auto. }
destruct W as (j & Small & Ne);exists(off+j),(get_byte(n2w j)x(be s)),(get_byte(n2w j)y(be s));rewrite <-word_add_n2w,!WORD_ADD_ASSOC;fold p q.
split;[lia|split;[exact(aligned_byte_read _ _ _ _ AP DP X Small)|split;[exact(aligned_byte_read _ _ _ _ AQ DQ Y Small)|exact Ne]]].
Qed.
End QaSy.

Module Qbc6.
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
Import Qa1 QR9 QcG QgF QQ Qhx QaF QaO QT QU QtU Qxo QaB QN QTs QaI Qf4.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import QgB QBD Qyi QbB QaT QdQ.
Import QaQH Qas8.
Import QaXz Qac Qba QaM.
Import Qa0g.
Import Qh9.
Import alignment byte.
Import QaSy.

Import SourceSemantics Parameters.
Lemma mapped_word_aligned w:ordinaryDomain w ->aligned 3 w.
Proof.
unfold ordinaryDomain;intros D;apply pan_globalsProof.in_addresses in D as (i & E & Bound).
change(i<3888119741) in Bound;change(w=(n2w sourceBase+n2w i*n2w 8)%w) in E.
apply aligned_iff;rewrite E,word_mul_n2w,word_add_n2w,w2n_n2w.
change(((2701131776+i*8) mod 18446744073709551616) mod 8=0).
rewrite (N.mod_small (2701131776+i*8)) by lia;lia.
Qed.

Definition comparison_load (single:bool)(a:exp 64):=if single then LoadByte a else panLang.Load One a.
Lemma compared_load_mismatch {F} (s:state 64 F) a b size off (single:bool) lhs rhs x y:
memaddrs s=ordinaryDomain ->off+(if single then 1 else 8)<=size ->
eval s lhs=Some(ValWord(a+n2w off)%w) ->eval s rhs=Some(ValWord(b+n2w off)%w) ->
eval s(comparison_load single lhs)=Some(ValWord x) ->eval s(comparison_load single rhs)=Some(ValWord y) ->
x<>y ->different_keys s a b size.
Proof.
intros Dom Room A B X Y Neq;destruct single;cbn [comparison_load eval] in X,Y;rewrite A in X;rewrite B in Y.
- cbn [ValWord] in X,Y;fold(loaded_byte s(a+n2w off)%w) in X;fold(loaded_byte s(b+n2w off)%w) in Y.
destruct(loaded_byte s(a+n2w off)%w) as [u|] eqn:U;[|discriminate X].
destruct(loaded_byte s(b+n2w off)%w) as [v|] eqn:V;[|discriminate Y].
exists off,u,v;split;[lia|split;[exact U|split;[exact V|]]];intros ->;apply Neq;injection X as <-;injection Y as <-;reflexivity.
- cbn [ValWord mem_load mem_load_f is_wf_shape] in X,Y.
destruct(classical_dec _) as [DA|] in X;[|discriminate X];destruct(classical_dec _) as [DB|] in Y;[|discriminate Y].
assert(C:memory s(a+n2w off)%w=Word x) by (destruct(memory s(a+n2w off)%w);injection X as <-;reflexivity);assert(D:memory s(b+n2w off)%w=Word y) by (destruct(memory s(b+n2w off)%w);injection Y as <-;reflexivity).
exact(different_aligned_words _ _ _ _ _ _ _ Room (mapped_word_aligned _ (eq_ind _ (fun f=>f (a+n2w off)%w) DA _ Dom))
(mapped_word_aligned _ (eq_ind _ (fun f=>f (b+n2w off)%w) DB _ Dom)) DA DB C D Neq).
Qed.
End Qbc6.

Module QbFo.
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
Import Qa1 QR9 QcG QgF QQ Qhx QaF QaO QT QU QtU Qxo QaB QN QTs QaI Qf4.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import QgB QBD Qyi QbB QaT QdQ.
Import QaQH Qas8.
Import QaXz Qac Qba QaM.
Import Qa0g.
Import Qh9.
Import alignment byte.
Import QaSy.

Import SourceSemantics Parameters.
Import Qbc6.
Definition reject_if_unequal (x y:exp 64):prog 64:=
If(Cmp NotEqual x y)(panLang.Return(panLang.Const(n2w 0)))panLang.Skip.
Lemma mismatch_or_tail {F} x y q (s t:state 64 F):
evaluate(Seq(reject_if_unequal x y)q,s)=(Some(panSem.Return(ValWord(n2w 0))),t) ->
(exists a b,eval s x=Some(ValWord a) /\eval s y=Some(ValWord b) /\a<>b) \/
evaluate(q,s)=(Some(panSem.Return(ValWord(n2w 0))),t).
Proof.
intros Run;rewrite evaluate_eqn in Run;cbn [evaluate_body] in Run;rewrite fix_clock_evaluate,(evaluate_eqn(reject_if_unequal _ _)) in Run;
cbn [reject_if_unequal evaluate_body eval] in Run.
destruct(eval s x) as [[[a]| | ]|] eqn:X, (eval s y) as [[[b]| | ]|] eqn:Y;try discriminate Run.
cbn [ValWord word_cmp] in Run;destruct(bool_decide(a=b)) eqn:Eq.
- right;change(evaluate(q,s)=(Some(panSem.Return(ValWord(n2w 0))),t)) in Run;exact Run.
- left;exists a,b;repeat split;intro Same;apply(proj2(bool_decide_spec _)) in Same;congruence.
Qed.
Definition fixed_key_address k off:=if off=?0 then Var Local k else QU.increment k(n2w off).
Lemma fixed_key_address_eval {F} (s:state 64 F) k a off:has_word s k a ->
eval s(fixed_key_address k off)=Some(ValWord(a+n2w off)%w).
Proof.
intros A;unfold fixed_key_address;destruct(N.eqb_spec off 0) as [->|D];[rewrite(proj1 WORD_ADD_0);exact A|apply increment_eval,A].
Qed.
Fixpoint fixed_comparisons (rows:list(bool*N)):prog 64:=
match rows with []=>panLang.Return(panLang.Const(n2w 1))|(single,off)::tl=>
Seq(reject_if_unequal(comparison_load single(fixed_key_address(strlit "a")off))
(comparison_load single(fixed_key_address(strlit "b")off)))(fixed_comparisons tl) end.
Definition rows_fit size rows:=forall (single:bool) off,List.In(single,off)rows ->off+(if single then 1 else 8)<=size.
Theorem fixed_comparisons_reject {F} rows (s t:state 64 F) a b size:
rows_fit size rows ->memaddrs s=ordinaryDomain ->has_word s(strlit "a")a ->has_word s(strlit "b")b ->
evaluate(fixed_comparisons rows,s)=(Some(panSem.Return(ValWord(n2w 0))),t) ->different_keys s a b size.
Proof.
induction rows as [|[single off] tl IH];intros Fit Dom A B Run.
- cbn [fixed_comparisons] in Run;rewrite evaluate_eqn in Run;cbn [evaluate_body eval] in Run;destruct(_<=?_) in Run;discriminate Run.
- destruct(mismatch_or_tail _ _ _ _ _ Run) as [(x & y & X & Y & Ne)|Next].
+ exact(compared_load_mismatch _ _ _ _ _ _ _ _ _ _ Dom (Fit _ _ (or_introl eq_refl))
(fixed_key_address_eval s _ a off A)(fixed_key_address_eval s _ b off B) X Y Ne).
+ apply IH;try assumption;intros k idx In;exact(Fit k idx (or_intror In)).
Qed.
End QbFo.

Module QaLR.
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
Import Qa1 QR9 QcG QgF QQ Qhx QaF QaO QT QU QtU Qxo QaB QN QTs QaI Qf4.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import QgB QBD Qyi QbB QaT QdQ.
Import QaQH Qas8.
Import QaXz Qac Qba QaM.
Import Qa0g.
Import Qh9.
Import alignment byte.
Import QaSy.

Import SourceSemantics Parameters.
Import Qbc6.
Import QbFo Qbun.
Definition account_checks:list(bool*N):=[(false,0);(false,8);(true,16);(true,17);(true,18);(true,19)].
Definition storage_checks:list(bool*N):=[(false,0);(false,8);(false,16);(false,24);(false,32);(false,40);(true,48);(true,49);(true,50);(true,51)].
Definition size_guard size:=Cmp Equal(Var Local(strlit "n"))(panLang.Const(n2w size)):exp 64.
Example account_comparison_shape:cmp20=If(size_guard 20)(fixed_comparisons account_checks)panLang.Skip.
Proof. reflexivity. Qed.
Example storage_comparison_shape:cmp52=If(size_guard 52)(fixed_comparisons storage_checks)panLang.Skip.
Proof. reflexivity. Qed.
Lemma fixed_comparisons_exit {F} rows(s t:state 64 F):evaluate(fixed_comparisons rows,s)<>(None,t).
Proof.
induction rows as [|[single off] tl IH];cbn [fixed_comparisons];intro Run.
- rewrite evaluate_eqn in Run;cbn [evaluate_body eval] in Run;destruct(_<=?_) in Run;discriminate Run.
- rewrite evaluate_eqn in Run;cbn [evaluate_body] in Run;rewrite fix_clock_evaluate,(evaluate_eqn(reject_if_unequal _ _)) in Run;cbn [evaluate_body reject_if_unequal] in Run.
destruct(eval s _) as [[[w]| | ]|];try discriminate Run;destruct(negb _).
+ rewrite(evaluate_eqn(panLang.Return _)) in Run;cbn [evaluate_body eval] in Run;destruct(_<=?_) in Run;discriminate Run.
+ exact(IH Run).
Qed.
Lemma exit_ignores_tail {F} p q(s:state 64 F):
(forall t,evaluate(p,s)<>(None,t)) ->evaluate(Seq p q,s)=evaluate(p,s).
Proof.
intros Done;rewrite(evaluate_eqn(Seq _ _));cbn [evaluate_body];rewrite fix_clock_evaluate;
destruct(evaluate(p,s)) as [[r|] u] eqn:E;[reflexivity|contradiction(Done u eq_refl)].
Qed.
Lemma if_one {F} g p q(s:state 64 F):eval s g=Some(ValWord(n2w 1)) ->evaluate(If g p q,s)=evaluate(p,s).
Proof. intro E;rewrite(evaluate_eqn(If _ _ _));cbn [evaluate_body];rewrite E;reflexivity. Qed.
Lemma if_zero {F} g p q(s:state 64 F):eval s g=Some(ValWord(n2w 0)) ->evaluate(If g p q,s)=evaluate(q,s).
Proof. intro E;rewrite(evaluate_eqn(If _ _ _));cbn [evaluate_body];rewrite E;reflexivity. Qed.
Lemma seq_from_left {F} p q (s:state 64 F) v:
evaluate(p,s)=v ->(forall t,v<>(None,t)) ->evaluate(Seq p q,s)=v.
Proof. intros E Exit;rewrite exit_ignores_tail;[exact E|rewrite E;exact Exit]. Qed.
Lemma seq_from_skip {F} p q(s:state 64 F):evaluate(p,s)=(None,s) ->evaluate(Seq p q,s)=evaluate(q,s).
Proof. intros E;rewrite(evaluate_eqn(Seq _ _));cbn [evaluate_body];rewrite fix_clock_evaluate,E;reflexivity. Qed.
Lemma size_check {F} (s:state 64 F) w k:has_word s(strlit "n")w ->
eval s(size_guard k)=Some(ValWord(if bool_decide(w=n2w k) then n2w 1 else n2w 0)).
Proof. intros N;cbn [size_guard eval];rewrite N;reflexivity. Qed.
Definition aligned_comparisons:=Seq cmp20(Seq cmp32(Seq cmp52
(Seq(chunk ci cn 32(wide_block cmp_parts))(chunk ci cn 8(word_block cmp_parts))))).
Lemma aligned_account_arm {F} (s:state 64 F):has_word s(strlit "n")(n2w 20) ->
evaluate(aligned_comparisons,s)=evaluate(fixed_comparisons account_checks,s).
Proof.
intro N;unfold aligned_comparisons;rewrite account_comparison_shape;apply seq_from_left;[apply if_one;rewrite(size_check _ _ _ N);reflexivity|apply fixed_comparisons_exit].
Qed.
Lemma aligned_storage_arm {F} (s:state 64 F):has_word s(strlit "n")(n2w 52) ->
evaluate(aligned_comparisons,s)=evaluate(fixed_comparisons storage_checks,s).
Proof.
intro N;unfold aligned_comparisons;rewrite account_comparison_shape;rewrite seq_from_skip by(rewrite if_zero;[rewrite (evaluate_eqn panLang.Skip);reflexivity|rewrite(size_check _ _ _ N);reflexivity]).
change cmp32 with (If(size_guard 32)(match cmp32 with If _ p _=>p|_=>panLang.Skip end)panLang.Skip).
rewrite seq_from_skip by(rewrite if_zero;[rewrite (evaluate_eqn panLang.Skip);reflexivity|rewrite(size_check _ _ _ N);reflexivity]).
rewrite storage_comparison_shape;apply seq_from_left;[apply if_one;rewrite(size_check _ _ _ N);reflexivity|apply fixed_comparisons_exit].
Qed.
End QaLR.

Module QbUj.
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
Import Qa1 QR9 QcG QgF QQ Qhx QaF QaO QT QU QtU Qxo QaB QN QTs QaI Qf4.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import QgB QBD Qyi QbB QaT QdQ.
Import QaQH Qas8.
Import QaXz Qac Qba QaM.
Import Qa0g.
Import Qh9.
Import alignment byte.
Import QaSy.

Import SourceSemantics Parameters.
Import Qbc6.
Import QbFo Qbun.
Import QaLR.
Definition indexed_key_address k off:exp 64:=Op Add
(if off=?0 then [Var Local k;Var Local ci] else [Var Local k;Var Local ci;panLang.Const(n2w off)]).
Lemma indexed_key_eval {F} (s:state 64 F) k a i off:has_word s k a ->has_word s ci(n2w i) ->
eval s(indexed_key_address k off)=Some(ValWord(a+n2w(i+off))%w).
Proof.
intros A I;unfold indexed_key_address;destruct(N.eqb_spec off 0) as [->|NZ];cbn [eval extra.OPT_MMAP];rewrite A,I.
- change(Some(ValWord(a+(n2w i+n2w 0))%w)=Some(ValWord(a+n2w(i+0))%w));rewrite(proj1 WORD_ADD_0),N.add_0_r;reflexivity.
- change(Some(ValWord(a+(n2w i+(n2w off+n2w 0)))%w)=Some(ValWord(a+n2w(i+off))%w));rewrite(proj1 WORD_ADD_0),word_add_n2w;reflexivity.
Qed.
Fixpoint streaming_checks (offs:list N) (d:N):prog 64:=
match offs with []=>Assign Local ci (QU.increment ci(n2w d))
|off::tl=>Seq(reject_if_unequal(LoadByte(indexed_key_address(strlit "a")off))
(LoadByte(indexed_key_address(strlit "b")off)))(streaming_checks tl d) end.
Definition byte_group:list N:=[0;1;2;3;4;5;6;7].




Lemma streaming_rejection {F} offs (s t:state 64 F) a b d i size:
(forall off,List.In off offs ->off<d) ->i+d<=size ->memaddrs s=ordinaryDomain ->
has_word s(strlit "a")a ->has_word s(strlit "b")b ->has_word s ci(n2w i) ->
evaluate(streaming_checks offs d,s)=(Some(panSem.Return(ValWord(n2w 0))),t) ->different_keys s a b size.
Proof.
induction offs as [|off tl IH];intros Fit Room Dom A B I Run.
- cbn [streaming_checks] in Run;rewrite evaluate_eqn in Run;cbn [evaluate_body] in Run;destruct(eval _ _) in Run;[destruct(is_valid_value _ _ _ _) in Run|];discriminate Run.
- destruct(mismatch_or_tail _ _ _ _ _ Run) as [(x & y & X & Y & Ne)|Next].
+ assert(O:off<d) by(apply Fit;left;reflexivity).
exact(compared_load_mismatch s a b size (i+off) true _ _ x y Dom ltac:(change(i+off+1<=size);lia)
(indexed_key_eval _ _ _ _ _ A I)(indexed_key_eval _ _ _ _ _ B I) X Y Ne).
+ apply IH;try assumption;intros j V;apply Fit;right;exact V.
Qed.
End QbUj.

Module Qa3W.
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
Import Qa1 QR9 QcG QgF QQ Qhx QaF QaO QT QU QtU Qxo QaB QN QTs QaI Qf4.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import QgB QBD Qyi QbB QaT QdQ.
Import QaQH Qas8.
Import QaXz Qac Qba QaM.
Import Qa0g.
Import Qh9.
Import alignment byte.
Import QaSy.

Import SourceSemantics Parameters.
Import Qbc6.
Import QbFo Qbun.
Import QaLR.
Import QbUj Qac QaM.
Lemma different_keys_frame {F} (s t:state 64 F) a b size:state_frame t=state_frame s ->
different_keys t a b size ->different_keys s a b size.
Proof.
intros Fr;unfold different_keys,loaded_byte;rewrite(f_equal (@memory 64 F) Fr:memory t=memory s),
(f_equal (@memaddrs 64 F) Fr:memaddrs t=memaddrs s),(f_equal (@be 64 F) Fr:be t=be s);auto.
Qed.
Lemma comparison_loop_rejection {F} (body:prog 64) offs d full(s t:state 64 F) a b i size:
body=streaming_checks offs d ->(forall off,List.In off offs ->off<d) ->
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
- injection Run as Rv End;subst;exact(streaming_rejection _ (dec_clock s) _ _ _ _ _ _ Fits Room (proj2 Map) A B I Step).
- pose proof(@read_only_observation F _ (fun y=>y) (fun _=>false) ltac:(intros f Bad;discriminate Bad) body RO (dec_clock s) u _ (proj1 Map) Step) as Frame.
apply(different_keys_frame s u _ _ _ Frame).
pose proof(evaluate_clock _ _ _ _ Step) as Cl;cbn [clock dec_clock set_clock] in Cl;rewrite word_add_n2w in Next;rewrite(proj1 WORD_ADD_0) in Same.
eapply(IH (clock u) ltac:(lia) u eq_refl (i+d) (mapped_preserved _ _ _ _ Step Map));try exact Room;try exact Run;try exact(conj Next Same).
+ unfold has_word;rewrite(framed_sound _ _ FA _ _ _ Step Logic.I);exact A.
+ unfold has_word;rewrite(framed_sound _ _ FB _ _ _ Step Logic.I);exact B.
Qed.
End Qa3W.

Module Qb7H.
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
Import Qa1 QR9 QcG QgF QQ Qhx QaF QaO QT QU QtU Qxo QaB QN QTs QaI Qf4.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import QgB QBD Qyi QbB QaT QdQ.
Import QaQH Qas8.
Import QaXz Qac Qba QaM.
Import Qa0g.
Import Qh9.
Import alignment byte.
Import QaSy.

Import SourceSemantics Parameters.
Import Qbc6.
Import QbFo Qbun.
Import QaLR.
Import QbUj Qac QaM.
Import Qa3W.
Theorem memeq_suffix_reject {F} (s t:state 64 F) a b i size:
mapped s ->has_word s(strlit "a")a ->has_word s(strlit "b")b ->i<=size ->
size+8<dimword 64 ->cursor s ci cn i size ->
evaluate(scan_suffix ci cn cmp_parts,s)=(Some(panSem.Return(ValWord(n2w 0))),t) ->different_keys s a b size.
Proof.
intros M A B Bound Fit Cur Run;destruct comparison_checks as (_ & _ & Group & Last).
set(g:=chunk ci cn 8(byte_block cmp_parts)).
pose proof(comparison_segment i size 8 true _ Bound ltac:(lia) Fit ltac:(discriminate) Group s Cur) as Post.
change(evaluate(Seq g (Seq (While(chunk_guard ci cn 1 false)(last_byte cmp_parts)) (panLang.Return(panLang.Const(n2w 1)))),s)=(Some(panSem.Return(ValWord(n2w 0))),t)) in Run.
rewrite evaluate_eqn in Run;cbn [evaluate_body] in Run;rewrite fix_clock_evaluate in Run;fold g in Post.
destruct(evaluate(g,s)) as [[r|] u] eqn:Loop.
- injection Run as R End;subst r u.
exact(comparison_loop_rejection (byte_block cmp_parts) byte_group 8 true s t a b i size eq_refl
ltac:(intros off In;cbn [byte_group List.In] in In;lia) eq_refl eq_refl eq_refl eq_refl eq_refl ltac:(discriminate) Fit M A B Bound Cur Loop).
- unfold g,chunk in Loop;rewrite Loop in Post;specialize(proj2 Post eq_refl) as Next.
rewrite evaluate_eqn in Run;cbn [evaluate_body] in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(While(chunk_guard ci cn 1 false)(last_byte cmp_parts),u)) as [[r|] z] eqn:Tail.
2:{ rewrite evaluate_eqn in Run;cbn [evaluate_body eval] in Run;destruct(_<=?_) in Run;discriminate Run. }
injection Run as R End;subst r z.
pose proof(@read_only_observation F _ (fun y=>y) (fun _=>false) ltac:(intros f Bad;discriminate Bad) g eq_refl s u _ (proj1 M) Loop) as Frame.
apply(different_keys_frame s u _ _ _ Frame).
refine(comparison_loop_rejection (last_byte cmp_parts) [0] 1 false u t a b (chunk_end i size 8) size eq_refl
ltac:(intros off [Eq|Bad];[subst;reflexivity|contradiction]) eq_refl eq_refl eq_refl eq_refl eq_refl ltac:(auto) ltac:(lia)
(mapped_preserved _ _ _ _ Loop M) _ _ (chunk_end_le _ _ _ Bound) Next Tail).
+ unfold has_word;rewrite(framed_sound (strlit "a") g eq_refl _ _ _ Loop Logic.I);exact A.
+ unfold has_word;rewrite(framed_sound (strlit "b") g eq_refl _ _ _ Loop Logic.I);exact B.
Qed.
End Qb7H.

Module Qbe2.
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
Import Qa1 QR9 QcG QgF QQ Qhx QaF QaO QT QU QtU Qxo QaB QN QTs QaI Qf4.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import QgB QBD Qyi QbB QaT QdQ.
Import QaQH Qas8.
Import QaXz Qac Qba QaM.
Import Qa0g.
Import Qh9.
Import alignment byte.
Import QaSy.

Import SourceSemantics Parameters.
Import Qbc6.
Import QbFo Qbun.
Import QaLR.
Import QbUj Qac QaM.
Import Qa3W.
Import Qb7H Qbc5.
Theorem rejected_access_key {F} (s t:state 64 F) a b size:
mapped s ->has_word s(strlit "a")a ->has_word s(strlit "b")b ->has_word s cn(n2w size) ->
(size=20 \/size=52) ->evaluate(function_body guestFn_memeq,s)=(Some(panSem.Return(ValWord(n2w 0))),t) ->
different_keys s a b size.
Proof.
intros M A B Len Width Run;rewrite <-cmp_program_shape in Run.
destruct(returned_decl _ _ _ _ _ _ _ Run) as (zero & fin & [= <-] & Body & _).
set(st:=set_var ci(ValWord(n2w 0))s) in *.
assert(AS:has_word st(strlit "a")a) by(apply bind_other;[discriminate|exact A]).
assert(BS:has_word st(strlit "b")b) by(apply bind_other;[discriminate|exact B]).
assert(LS:has_word st cn(n2w size)) by(apply bind_other;[discriminate|exact Len]).
change(evaluate(Seq(If(alignment_test cmp_parts)aligned_comparisons panLang.Skip)(scan_suffix ci cn cmp_parts),st)=(Some(panSem.Return(ValWord(n2w 0))),fin)) in Body.
apply(different_keys_frame s st _ _ _ eq_refl).
rewrite evaluate_eqn in Body;cbn [evaluate_body] in Body;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _)) in Body;cbn [evaluate_body] in Body.
destruct(eval st(alignment_test cmp_parts)) as [[[flag]| | ]|];try discriminate Body;destruct(negb _).
- destruct Width as [->| ->].
+ rewrite(aligned_account_arm st LS) in Body;destruct(evaluate(fixed_comparisons account_checks,st)) as [[rr|] u] eqn:E;
[injection Body as -> _|contradiction(fixed_comparisons_exit _ _ _ E)].
apply(fixed_comparisons_reject account_checks st u a b 20);[intros single off In;cbn [account_checks List.In] in In;repeat destruct In as [Eq|In];try contradiction;injection Eq as <- <-;vm_compute;discriminate || reflexivity|exact(proj2 M)|exact AS|exact BS|exact E].
+ rewrite(aligned_storage_arm st LS) in Body;destruct(evaluate(fixed_comparisons storage_checks,st)) as [[rr|] u] eqn:E;
[injection Body as -> _|contradiction(fixed_comparisons_exit _ _ _ E)].
apply(fixed_comparisons_reject storage_checks st u a b 52);[intros single off In;cbn [storage_checks List.In] in In;repeat destruct In as [Eq|In];try contradiction;injection Eq as <- <-;vm_compute;discriminate || reflexivity|exact(proj2 M)|exact AS|exact BS|exact E].
- rewrite(evaluate_eqn panLang.Skip) in Body;cbn [evaluate_body] in Body;
apply(memeq_suffix_reject st fin a b 0 size M AS BS (N.le_0_l _) ltac:(destruct Width as [->| ->];reflexivity) (conj(bind_same _ _ _) LS) Body).
Qed.
End Qbe2.

Module Qju.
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
Import QT QU QN Qat QaF QaO QqM Qj2 Qgy QQ QdG Qm4 Qft QY Qaj.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qad QfZ QZ Qae QaC QaI QaT Qau Qaj QaB QN QT Qfj Qkl Qa6 Qba Qa0 Qaq QcP Qha Qa8.
Import Qji QgZ Qj2 QcS Qi1.
Import Qhf.
Import QjP Qpu.
Import Qdw Qdt.
Import QaD QqK.
Import QlB Qsy.
Import QcE QCe QFy.
Import Qa1 QgB.
Import Q0J.
Import QsL.
Import QGj QRA QfX.

Import Qbok.
Import QaEW Qas8 QBD QrC QanP QkD QR9 Qac QaM.
Import Qbe2 QaSy Qbc5 Qa3W.
Import QaQH Qa0g Qh9.
Definition key_bit {F} (s:state 64 F) addr (d:word 64):=
option_map(fun byte=>byte_hit(w2n byte)(w2n d mod 8))(loaded_byte s(addr+n2w(w2n d / 8))%w).
End Qju.

Module QTt.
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
Import QT QU QN Qat QaF QaO QqM Qj2 Qgy QQ QdG Qm4 Qft QY Qaj.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qad QfZ QZ Qae QaC QaI QaT Qau Qaj QaB QN QT Qfj Qkl Qa6 Qba Qa0 Qaq QcP Qha Qa8.
Import Qji QgZ Qj2 QcS Qi1.
Import Qhf.
Import QjP Qpu.
Import Qdw Qdt.
Import QaD QqK.
Import QlB Qsy.
Import QcE QCe QFy.
Import Qa1 QgB.
Import Q0J.
Import QadS Qsk.
Import alignment.
Import QiU QUv Qaat QUF Qh9 Qju.
Definition key_above_table (order:word 64) cap key:=w2n order+(cap+1)*8<=w2n(key:word 64).
End QTt.

Module QeN.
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
Import QT QU QN Qat QaF QaO QqM Qj2 Qgy QQ QdG Qm4 Qft QY Qaj.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qad QfZ QZ Qae QaC QaI QaT Qau Qaj QaB QN QT Qfj Qkl Qa6 Qba Qa0 Qaq QcP Qha Qa8.
Import Qji QgZ Qj2 QcS Qi1.
Import Qhf.
Import QjP Qpu.
Import Qdw Qdt.
Import QaD QqK.
Import QlB Qsy.
Import QcE QCe QFy.
Import Qa1 QgB.
Import Q0J.
Import QadS Qsk.
Import alignment.
Import QiU QUv Qaat QUF Qh9 Qju.
Import QTt Qae9 QtQ Qf4 QlC QlB QCe.
Lemma leaf_copy_separated {F} (s t:state 64 F) tab keys (nodes:word 64) idx stride size :
code s=guest_table -> has_word s (strlit "t") tab ->
memaddrs s (tab+n2w 32)%w -> gas_cell s tab 32=panSem.Word keys ->
has_word s (strlit "n") (n2w idx) -> has_word s (strlit "stride") (n2w stride) -> has_word s (strlit "klen") (n2w size) ->
w2n tab+88<=w2n keys -> w2n keys+idx*stride+size<=w2n nodes ->
w2n keys+idx*stride<dimword 64 -> size+32<dimword 64 ->
evaluate(leaf_copy,s)=(None,t) ->
locals t=locals s /\ (forall off,off+8<=88 -> gas_cell t tab off=gas_cell s tab off) /\
(forall a,w2n nodes<=w2n a \/ w2n a+8<=w2n tab -> memory t a=memory s a) /\
Qf4.work_at s leaf_copy (49+96*(size/8+size mod 8)).
Proof.
intros C T Dom Key I Str Len Below Above Addr Fit Run.
assert (D:eval s leaf_copy_dest=Some(ValWord(keys+n2w(idx*stride))%w)).
{ unfold leaf_copy_dest;cbn [eval extra.OPT_MMAP];rewrite (header_read_at _ _ _ _ T Dom Key),I,Str.
change (Some(ValWord(keys+((n2w idx*n2w stride)+n2w 0))%w)=Some(ValWord(keys+n2w(idx*stride))%w)).
rewrite (proj1 WORD_ADD_0),word_mul_n2w;reflexivity. }
pose proof (frame_slot_offset keys (idx*stride) Addr) as Address.
destruct (copy_call_range s t leaf_copy_dest (Var Local(strlit "key")) (Var Local(strlit "klen")) _ size C D Len Fit ltac:(rewrite Address;pose proof (w2n_lt nodes);lia) Run) as (Loc & O).
split;[exact Loc|split;[intros off B;apply O;left;rewrite Address,frame_slot_offset by (pose proof(w2n_lt keys);lia);lia|split]].
- intros a B;apply O;rewrite Address;lia.
- pose proof (copy_call_fine s leaf_copy_dest (Var Local(strlit "key")) (Var Local(strlit "klen")) size C Len Fit) as Price.
replace (49+96*(size/8+size mod 8)) with (11+(38+96*(size/8+size mod 8))) by lia;exact Price.
Qed.
Lemma constructed_leaf_separated {F} (s t:state 64 F) tab idx size stride keys nodes order pos cap value ret:
code s=guest_table -> has_word s (strlit "t") tab -> has_word s (strlit "n") idx ->
FLOOKUP (locals s) (strlit "value")=Some(Val value) ->
leaf_array_layout s tab idx size stride keys nodes order pos cap ->
evaluate(leaf_after_node,s)=(Some(panSem.Return ret),t) ->
forall a,w2n nodes<=w2n a \/ w2n a+8<=w2n tab ->~internal_cells nodes idx a ->a<>order_slot order pos ->a<>(tab+n2w 24)%w ->memory t a=memory s a.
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
destruct (leaf_copy_separated two u tab keys nodes (w2n idx) stride size Code T2 (proj1 Key) (proj2 Key) Id (bind_same _ _ _) K2 Low Room ltac:(pose proof(w2n_lt nodes);lia) Small Copy) as (Lu & Hu & Upper & _).
pose proof (proj1(evaluate_invariants _ _ _ _ Copy)) as Du.
assert (Slots:forall f x,f+8<=88 -> leaf_table_slot s tab f x -> leaf_table_slot u tab f x).
{ intros f x B (D & C);split;[rewrite Du|rewrite Hu by exact B];assumption. }
assert (Vu:FLOOKUP (locals u) (strlit "value")=Some(Val value)) by (rewrite Lu;unfold two,one;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact V).
intros a Lo Out Dist CountDist;transitivity(memory u a);[|exact(Upper a Lo)].
exact (leaf_after_copy_other u fin tab nodes idx (n2w size) value pos order cap ret Ranges Ix Bound
ltac:(unfold has_word;rewrite Lu;exact T2) ltac:(unfold has_word;rewrite Lu;exact I2) ltac:(unfold has_word;rewrite Lu;exact K2) Vu
(Slots 40 _ ltac:(lia) Nodes) (Slots 24 _ ltac:(lia) Count) (Slots 48 _ ltac:(lia) Ord) Stores a Out Dist CountDist).
Qed.
Lemma unused_leaf_separated {F} (s t:state 64 F) tab next size stride keys nodes order pos cap value ret :
mapped s -> has_word s (strlit "t") tab -> FLOOKUP(locals s)(strlit "value")=Some(Val value) ->
node_header s tab (n2w 0) next cap stride -> w2n next<=cap -> w2n pos<cap ->
insertion_table_layout s tab keys nodes order pos size stride cap ->
evaluate(function_body guestFn_htab_new_leaf,s)=(Some(panSem.Return ret),t) ->
forall a,w2n nodes<=w2n a \/ w2n a+8<=w2n tab ->~internal_cells nodes next a ->a<>order_slot order pos ->
a<>(tab+n2w 24)%w ->a<>(tab+n2w 64)%w ->memory t a=memory s a.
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
intros a Above Out Entry CountDist AllocDist;transitivity(memory pre a);[|exact(Outside a AllocDist)].
exact(constructed_leaf_separated pre fin tab next size stride keys nodes order pos cap value ret Cp Tp (bind_same _ _ _) Vp
(next_leaf_layout pre tab keys nodes order pos size stride cap next LayoutP Ix) Tail a Above Out Entry CountDist).
Qed.

Definition separated_query (tab order:word 64) cap (key:word 64) size :=
key_above_table order cap key \/ w2n key+size+7<=w2n tab.
Lemma separated_byte_addresses tab nodes order cap key size:
array_ranges tab nodes order cap ->separated_query tab order cap key size ->w2n key+size<=dimword 64 ->
forall j,j<size ->let a:=byte_align(byte_offset key j) in (w2n nodes<=w2n a \/ w2n a+8<=w2n tab) /\away_from_links tab nodes cap a /\
forall pos,w2n pos<=cap ->a<>order_slot order pos.
Proof.
intros (Header & Room & Lim) Above Fit j J a;unfold separated_query,key_above_table in Above.
assert(Cell:w2n a=(w2n key+j)/8*8) by(unfold a,byte_align;rewrite w2n_align,byte_offset_value by lia;reflexivity).
split;[lia|split;[split|]].
- intros off O Eq;apply(f_equal w2n) in Eq;rewrite(frame_slot_offset tab off ltac:(pose proof(w2n_lt nodes);lia)) in Eq;lia.
- intros idx off B O Eq;apply(f_equal w2n) in Eq;assert(Small:w2n(n2w off:word 64)=off)
by(rewrite w2n_n2w,N.mod_small;[reflexivity|change(off<18446744073709551616);lia]).
rewrite(bounded_node_field nodes idx(n2w off)cap ltac:(pose proof(w2n_lt order);lia) B ltac:(lia)) in Eq;lia.
- intros pos Pos Eq;apply(f_equal w2n) in Eq;rewrite(order_slot_unsigned _ _ _ Lim Pos) in Eq;lia.
Qed.
Theorem unused_leaf_keeps_separated_query {F} (s t:state 64 F) tab next size stride keys nodes order pos cap value key ret:
mapped s ->has_word s(strlit "t")tab ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->
node_header s tab(n2w 0)next cap stride ->w2n next<=cap ->w2n pos<cap ->
insertion_table_layout s tab keys nodes order pos size stride cap ->
separated_query tab order cap key size ->w2n key+size<=dimword 64 ->
evaluate(function_body guestFn_htab_new_leaf,s)=(Some(panSem.Return ret),t) ->
forall d,w2n d<size*8 ->key_bit t key d=key_bit s key d.
Proof.
intros M T V Head Next Pos Layout Above Fit Run d Width.
set(j:=w2n d/8);assert(J:j<size) by(unfold j;apply N.Div0.div_lt_upper_bound;lia).
destruct(separated_byte_addresses _ _ _ _ _ _ (proj1 Layout) Above Fit j J) as (Lo & (Header & Nodes) & Ord).
pose proof(unused_leaf_separated _ _ _ _ _ _ _ _ _ _ _ _ _ M T V Head Next Pos Layout Run) as Frame.
unfold key_bit;fold j;f_equal;apply(frame_byte_from_cell _ _ _ _ _ Run);apply Frame;[exact Lo| |apply Ord;lia|apply Header;lia|apply Header;lia].
intros(off & In & Eq);apply(Nodes next off Next ltac:(cbn [List.In] in In;lia));exact Eq.
Qed.
End QeN.

Module QVe.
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
Import QT QU QN Qat QaF QaO QqM Qj2 Qgy QQ QdG Qm4 Qft QY Qaj.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qad QfZ QZ Qae QaC QaI QaT Qau Qaj QaB QN QT Qfj Qkl Qa6 Qba Qa0 Qaq QcP Qha Qa8.
Import Qji QgZ Qj2 QcS Qi1.
Import Qhf.
Import QjP Qpu.
Import Qdw Qdt.
Import QaD QqK.
Import QlB Qsy.
Import QgB.

Import QR1 Qrc Qh7 QT3.
Import QBq QTL.
Lemma split_field_preserved {F} (s t:state 64 F) tab nodes order cap ni nl n p ret j off:
array_ranges tab nodes order cap ->
w2n ni<=cap ->w2n nl<=cap ->w2n n<=cap ->w2n p<=cap ->w2n j<=cap ->off<32 ->
off<>0 ->(off<>8 /\off<>16 \/j<>ni /\j<>p) ->
has_word s(strlit "t")tab ->eval s(table_arg 40)=Some(ValWord nodes) ->
has_word s(strlit "ni")ni ->has_word s(strlit "nl")nl ->has_word s(strlit "n")n ->has_word s(strlit "p")p ->
evaluate(insertion_relink,s)=(Some(panSem.Return ret),t) ->
memory t(node_field_word nodes j(n2w off))=memory s(node_field_word nodes j(n2w off)).
Proof.
intros (Low & Room & Limit) BI BL BN BP BJ Small NZ Kind T Read I L N P Run.
destruct(insertion_relink_values _ _ _ _ _ _ _ _ _ T Read I L N P Run (node_field_word nodes j(n2w off))) as [Same|(w & Val & In)];[exact Same|exfalso].
assert(Sep:nodes_separate tab nodes cap) by(unfold nodes_separate;pose proof(w2n_lt order);split;[lia|split;[lia|auto]]).
assert(Hdr:(tab+n2w 56)%w<>node_field_word nodes j(n2w off)) by
(apply(header_outside_nodes tab nodes cap j (n2w off) 56 Sep BJ);[rewrite w2n_n2w,N.mod_small;[exact Small|change(off<18446744073709551616);lia]|reflexivity]).
unfold relink_word_pairs in In;cbn [List.In] in In;repeat destruct In as [Eq|In];try contradiction;apply (f_equal fst) in Eq;cbn [fst] in Eq.
all:try contradiction.
all:match type of Eq with node_field_word _ ?i (n2w ?k)=_=>pose proof(node_address_unique nodes order cap i j k off Room ltac:(assumption) BJ ltac:(reflexivity) Small Eq) as [EI EO];intuition congruence end.
Qed.
End QVe.

Module QCz.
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
Import QT QU QN Qat QaF QaO QqM Qj2 Qgy QQ QdG Qm4 Qft QY Qaj.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qad QfZ QZ Qae QaC QaI QaT Qau Qaj QaB QN QT Qfj Qkl Qa6 Qba Qa0 Qaq QcP Qha Qa8.
Import Qji QgZ Qj2 QcS Qi1.
Import Qhf.
Import QjP Qpu.
Import Qdw Qdt.
Import QaD QqK.
Import QlB Qsy.
Import QgB.

Import QR1 Qrc QT3.
Import QBq QTL.
Import Qh7 QfX QhM.




Lemma link_value {F} (s:state 64 F) nodes i off w:node_link s nodes i off w ->node_word s nodes i off=w.
Proof. unfold node_link,node_word;intros E;rewrite E;reflexivity. Qed.
End QCz.

Module QUY.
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
Import QT QU QN Qat QaF QaO QqM Qj2 Qgy QQ QdG Qm4 Qft QY Qaj.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qad QfZ QZ Qae QaC QaI QaT Qau Qaj QaB QN QT Qfj Qkl Qa6 Qba Qa0 Qaq QcP Qha Qa8.
Import Qji QgZ Qj2 QcS Qi1.
Import Qhf.
Import QjP Qpu.
Import Qdw Qdt.
Import QaD QqK.
Import QlB Qsy.
Import QgB.

Import QR1 Qrc Qh7 QT3.
Import Qgb QaM.
Definition root_bindings {F} (s:state 64 F) tab ni:=
has_word s(strlit "t")tab /\has_word s(strlit "ni")ni /\has_word s(strlit "p")(n2w 0).
Definition publishes_root {F} p tab ni:=forall(s t:state 64 F) ret,root_bindings s tab ni ->
evaluate(p,s)=(Some(panSem.Return ret),t) ->gas_cell t tab 56=Word ni.
Lemma root_seq_prefix {F} head tail tab ni:
all_returns(fun _=>false)head=true ->
framed(strlit "t")head=true ->framed(strlit "ni")head=true ->framed(strlit "p")head=true ->
@publishes_root F tail tab ni ->@publishes_root F (Seq head tail) tab ni.
Proof.
intros No FT FI FP Post s t ret (T & I & P) Run.
destruct(seq_return_after head tail s t ret (all_returns_sound (fun _=>false) (fun _=>False) ltac:(intros;discriminate) head No) Run)
as (u & H & E);apply(Post u t ret);[|exact E].
unfold root_bindings,has_word in *;rewrite(framed_sound _ _ FT s u None H Logic.I),
(framed_sound _ _ FI s u None H Logic.I),(framed_sound _ _ FP s u None H Logic.I);auto.
Qed.
Definition publish_choice:=site [right_seq;right_seq;right_seq;right_seq] relink_fields.
Lemma publish_choice_root {F} tab ni:@publishes_root F publish_choice tab ni.
Proof.
intros s t ret (T & I & P) Run.
change(evaluate(Seq (site [left_seq] publish_choice) (panLang.Return(panLang.Const(n2w 0))),s)=(Some(panSem.Return ret),t)) in Run.
destruct(seq_return_after _ _ _ _ _ (all_returns_sound (fun _=>false) (fun _=>False) ltac:(intros;discriminate) (site [left_seq] publish_choice) eq_refl) Run)
as (u & Write & Done).
rewrite evaluate_eqn in Done;cbn [evaluate_body eval] in Done;destruct(_<=?_) in Done;[injection Done as _ <-|discriminate Done].
change(evaluate(If (Cmp Equal (Var Local(strlit "p"))(panLang.Const(n2w 0))) (Store(QU.increment(strlit "t")(n2w 56))(Var Local(strlit "ni")))
(match site [left_seq] publish_choice with If _ _ q=>q|_=>panLang.Skip end),s)=(None,u)) in Write.
rewrite evaluate_eqn in Write;cbn [evaluate_body eval] in Write;rewrite P in Write.
change(evaluate(Store(QU.increment(strlit "t")(n2w 56))(Var Local(strlit "ni")),s)=(None,u)) in Write.
exact(proj1(proj2(stored_word s u _ (Var Local(strlit "ni")) _ _ (increment_eval _ _ _ (n2w 56) T) I Write))).
Qed.
Lemma returning_relink_fields_root {F} tab ni:@publishes_root F relink_fields tab ni.
Proof.
let p:=eval cbv [relink_fields insertion_relink insertion_internal insertion_allocations site function_body guestFn_htab_set panLang.body] in relink_fields in change(@publishes_root F p tab ni).
do 4 (apply root_seq_prefix;[reflexivity|reflexivity|reflexivity|reflexivity|]).
apply publish_choice_root.
Qed.
Theorem returning_root_relink {F} (s t:state 64 F) tab nodes ni ret:
root_bindings s tab ni ->eval s(table_arg 40)=Some(ValWord nodes) ->
evaluate(insertion_relink,s)=(Some(panSem.Return ret),t) ->gas_cell t tab 56=Word ni.
Proof.
intros (T & I & P) Read Run.
change(evaluate(Seq(Assign Local(strlit "nodes")(table_arg 40))relink_fields,s)=(Some(panSem.Return ret),t)) in Run.
rewrite evaluate_eqn in Run;cbn [evaluate_body] in Run;rewrite fix_clock_evaluate,(evaluate_eqn(Assign _ _ _)) in Run;
cbn [evaluate_body] in Run;rewrite Read in Run;destruct(is_valid_value _ _ _ _) in Run;[|discriminate Run].
eapply returning_relink_fields_root;[|exact Run];unfold root_bindings;repeat split;apply bind_other;[discriminate|exact T|discriminate|exact I|discriminate|exact P].
Qed.
End QUY.

Module QW8.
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
Import QT QU QN Qat QaF QaO QqM Qj2 Qgy QQ QdG Qm4 Qft QY Qaj.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qad QfZ QZ Qae QaC QaI QaT Qau Qaj QaB QN QT Qfj Qkl Qa6 Qba Qa0 Qaq QcP Qha Qa8.
Import Qji QgZ Qj2 QcS Qi1.
Import Qhf.
Import QjP Qpu.
Import Qdw Qdt.
Import QaD QqK.
Import QlB Qsy.
Import QgB.

Import QR1 Qrc QT3.
Import QBq.
Import Qh7 QfX QhM.
Import QVe QCz QUY.
Import QiU QTL.
Lemma relink_order_frame {F} (s t:state 64 F) tab nodes order cap ni nl n p ret j:
array_ranges tab nodes order cap ->w2n ni<=cap ->w2n nl<=cap ->w2n n<=cap ->w2n p<=cap ->w2n j<=cap ->
has_word s(strlit "t")tab ->eval s(table_arg 40)=Some(ValWord nodes) ->
has_word s(strlit "ni")ni ->has_word s(strlit "nl")nl ->has_word s(strlit "n")n ->has_word s(strlit "p")p ->
evaluate(insertion_relink,s)=(Some(panSem.Return ret),t) ->
memory t(order_slot order j)=memory s(order_slot order j).
Proof.
intros Layout BI BL BN BP BJ T Read I L N P Run.
destruct(insertion_relink_values _ _ _ _ _ _ _ _ _ T Read I L N P Run (order_slot order j)) as [Same|(w & Val & In)];[exact Same|exfalso].
pose proof Layout as (Low & Room & Limit).
assert(Hdr:(tab+n2w 56)%w<>order_slot order j).
{ intro Eq;apply(f_equal w2n) in Eq;rewrite(order_slot_unsigned _ _ _ Limit BJ) in Eq;
unfold word_add in Eq;rewrite w2n_n2w in Eq;change(w2n(n2w 56:word 64)) with 56 in Eq;change(dimword 64) with 18446744073709551616 in Eq;pose proof(w2n_lt nodes);rewrite N.mod_small in Eq by lia;lia. }
unfold relink_word_pairs in In;cbn [List.In] in In;repeat destruct In as [Eq|In];try contradiction;apply(f_equal fst) in Eq;cbn [fst] in Eq.
all:first[contradiction|match type of Eq with node_field_word _ ?i (n2w ?k)=_=>exact(proj1(compacted_node_separate tab nodes order cap i i j k Layout ltac:(assumption) ltac:(assumption) BJ ltac:(reflexivity)) Eq) end].
Qed.
End QW8.

Module QW9.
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
Import QT QU QN Qat QaF QaO QqM Qj2 Qgy QQ QdG Qm4 Qft QY Qaj.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qad QfZ QZ Qae QaC QaI QaT Qau Qaj QaB QN QT Qfj Qkl Qa6 Qba Qa0 Qaq QcP Qha Qa8.
Import Qji QgZ Qj2 QcS Qi1.
Import Qhf.
Import QjP Qpu.
Import Qdw Qdt.
Import QaD QqK.
Import QlB Qsy.
Import QcE QCe QFy.
Import Q2G QsL.
Lemma initialize_node_domains {F} fields (s t:state 64 F) nodes idx bit ret:
has_word s(strlit "nodes")nodes ->has_word s(strlit "n")idx ->has_word s(strlit "bit")bit ->
evaluate(initialize_node fields,s)=(Some(panSem.Return ret),t) ->
forall k,List.In k(map fst fields) ->memaddrs s(node_field_word nodes idx(n2w k)).
Proof.
revert s;induction fields as [|[off use_bit] tl IH];intros s Ns I Bit Run k In;[contradiction|].
destruct(return_after_store _ _ _ _ _ _ Run) as (u & Put & Body).
pose proof(proj1(store_keeps_bindings _ _ _ _ Put)) as Lu.
destruct In as [<-|In].
- assert(V:eval s(if use_bit then Var Local(strlit "bit") else panLang.Const(n2w 0))=Some(ValWord(if use_bit then bit else n2w 0))) by(destruct use_bit;[exact Bit|reflexivity]).
exact(proj1(stored_word _ _ _ _ _ _ (node_field_eval s _ _ _ (n2w off) Ns I) V Put)).
- rewrite <-(proj1(evaluate_invariants _ _ _ _ Put)).
apply(IH u ltac:(unfold has_word;rewrite Lu;exact Ns) ltac:(unfold has_word;rewrite Lu;exact I) ltac:(unfold has_word;rewrite Lu;exact Bit) Body k In).
Qed.
Theorem unused_internal_domains {F} (s t:state 64 F) tab nodes next cap bit ret:
code s=guest_table ->has_word s(strlit "t")tab ->has_word s(strlit "bit")bit ->
unused_node_header s tab next cap ->w2n next<=w2n cap ->leaf_table_slot s tab 40 nodes ->
evaluate(function_body guestFn_htab_new_internal,s)=(Some(panSem.Return ret),t) ->
forall k,List.In k [0;8;16;24] ->memaddrs s(node_field_word nodes next(n2w k)).
Proof.
intros C T Bit Head Bound Ns Run.
change(evaluate(DecCall(strlit "n")One(strlit "htab_new_node")[Var Local(strlit "t")] internal_after_alloc,s)=(Some(panSem.Return ret),t)) in Run.
destruct(returned_bind_state _ _ _ _ _ _ _ _ Run) as (vs & pc & ls & sh & id & z & fin & Args & Look & Call & Tail & ->).
cbn [extra.OPT_MMAP eval] in Args;rewrite T in Args;injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "htab_new_node")=Some([(strlit "t",One)],(function_body guestFn_htab_new_node,One))) by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite C,Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st) in * end.
destruct(allocate_unused_node entry z tab next cap id eq_refl Head Bound Call) as (-> & Count & Unchanged).
lazymatch type of Tail with evaluate(_,?st)=_=>set(pre:=st) in * end.
assert(Tp:has_word pre(strlit "t")tab) by(apply bind_other;[discriminate|exact T]).
assert(Read:eval pre(table_arg 40)=Some(ValWord nodes)).
{ apply(header_read_at _ _ _ _ Tp);[change(memaddrs z(tab+n2w 40)%w);rewrite(proj1(evaluate_invariants _ _ _ _ Call));exact(proj1 Ns)|].
assert(Ne:(tab+n2w 40)%w<>(tab+n2w 64)%w) by(intro Eq;pose proof(proj1(offset_equal tab 40 64 ltac:(reflexivity) ltac:(reflexivity)) Eq);discriminate).
exact(eq_trans(Unchanged _ Ne)(proj2 Ns)). }
destruct(returned_decl _ _ _ _ _ _ _ Tail) as (v & last & Get & Init & ->);change(eval pre(table_arg 40)=Some v) in Get;rewrite Read in Get;injection Get as <-.
lazymatch type of Init with evaluate(_,?st)=_=>set(stores:=st) in Init end.
assert(Bp:has_word pre(strlit "bit")bit) by(apply bind_other;[discriminate|exact Bit]).
assert(Np:has_word pre(strlit "n")next) by apply bind_same.
intros k In;change(memaddrs entry(node_field_word nodes next(n2w k)));rewrite <-(proj1(evaluate_invariants _ _ _ _ Call)).
change(memaddrs stores(node_field_word nodes next(n2w k))).
apply(initialize_node_domains internal_fields stores last nodes next bit ret ltac:(apply bind_same)
ltac:(apply bind_other;[discriminate|exact Np]) ltac:(apply bind_other;[discriminate|exact Bp]) Init k In).
Qed.
End QW9.

Module QZl.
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
Import QT QU QN Qat QaF QaO QqM Qj2 Qgy QQ QdG Qm4 Qft QY Qaj.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qad QfZ QZ Qae QaC QaI QaT Qau Qaj QaB QN QT Qfj Qkl Qa6 Qba Qa0 Qaq QcP Qha Qa8.
Import Qji QgZ Qj2 QcS Qi1.
Import Qhf.
Import QjP Qpu.
Import Qdw Qdt.
Import QaD QqK.
Import QlB Qsy.
Import QcE QCe QFy.
Import Qa1 QgB.
Import Q0J.
Import QadS Qsk.
Import QUv QBq QiU Qrc.
Theorem unused_leaf_old_records {F} (s t:state 64 F) tab next size stride keys nodes order pos cap value ret :
mapped s ->has_word s(strlit "t")tab ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->
node_header s tab(n2w 0)next cap stride ->w2n next<=cap ->w2n pos<cap ->
insertion_table_layout s tab keys nodes order pos size stride cap ->
evaluate(function_body guestFn_htab_new_leaf,s)=(Some(panSem.Return ret),t) ->
(forall i off,w2n i<=cap ->i<>next ->off<32 ->memory t(node_field_word nodes i(n2w off))=memory s(node_field_word nodes i(n2w off))) /\
(forall j,w2n j<w2n pos ->memory t(order_slot order j)=memory s(order_slot order j)).
Proof.
intros M T V H B P Lay Run;pose proof(unused_leaf_other _ _ _ _ _ _ _ _ _ _ _ _ _ M T V H B P Lay Run) as Keep.
pose proof(proj1 Lay) as R;pose proof R as (Lo & NR & OR).
assert(Fit:w2n nodes+(cap+1)*32<=dimword 64) by(pose proof(w2n_lt order);lia).
assert(O:forall off,off<32 ->w2n(n2w off:word 64)=off) by(intros off Small;rewrite w2n_n2w,N.mod_small;[reflexivity|change(off<18446744073709551616);lia]).
assert(Below:forall f,f<88 ->w2n(tab+n2w f)%w<w2n nodes).
{ intros f Small;unfold word_add;rewrite !w2n_n2w;change(dimword 64) with 18446744073709551616;pose proof(w2n_lt nodes);repeat rewrite N.mod_small by lia;lia. }
assert(Header:forall a,w2n nodes<=w2n a ->forall f,f<88 ->a<>(tab+n2w f)%w) by(intros a Above f Small ->;pose proof(Below f Small);lia).
split.
- intros i off I D Small;assert(A:w2n nodes<=w2n(node_field_word nodes i(n2w off))) by(rewrite(bounded_node_field nodes i(n2w off)cap Fit I ltac:(rewrite O by exact Small;exact Small));lia).
apply Keep;[exact A| |exact(proj1(compacted_node_separate tab nodes order cap i i pos off R I I ltac:(lia) Small))|apply Header;[exact A|reflexivity]|apply Header;[exact A|reflexivity]].
intros (k & In & Eq);apply D;exact(proj1(node_address_unique nodes order cap i next off k NR I B Small ltac:(cbn [List.In] in In;lia) Eq)).
- intros j Earlier;assert(J:w2n j<=cap) by lia.
assert(Adr:w2n(order_slot order j)=w2n order+w2n j*8) by exact(order_slot_unsigned _ _ _ OR J).
assert(A:w2n nodes<=w2n(order_slot order j)) by lia.
apply Keep;[exact A| | |apply Header;[exact A|reflexivity]|apply Header;[exact A|reflexivity]].
+ intros(k & In & Eq);apply(proj1(compacted_node_separate tab nodes order cap next next j k R B B J ltac:(cbn [List.In] in In;lia)));symmetry;exact Eq.
+ intro Eq;apply(f_equal w2n) in Eq;rewrite Adr,(order_slot_unsigned _ pos _ OR ltac:(lia)) in Eq;lia.
Qed.
End QZl.

Module Q2H.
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
Import QT QU QN Qat QaF QaO QqM Qj2 Qgy QQ QdG Qm4 Qft QY Qaj.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qad QfZ QZ Qae QaC QaI QaT Qau Qaj QaB QN QT Qfj Qkl Qa6 Qba Qa0 Qaq QcP Qha Qa8.
Import Qji QgZ Qj2 QcS Qi1.
Import Qhf.
Import QjP Qpu.
Import Qdw Qdt.
Import QaD QqK.
Import QlB Qsy.
Import QcE QCe QFy.
Import Qa1 QgB.
Import Q0J.
Import QsL QUv.
Theorem unused_leaf_header_slot {F} (s t:state 64 F) tab next size stride keys nodes order pos cap value ret :
mapped s -> has_word s (strlit "t") tab -> FLOOKUP(locals s)(strlit "value")=Some(Val value) ->
node_header s tab (n2w 0) next cap stride -> w2n next<=cap -> w2n pos<cap ->
insertion_table_layout s tab keys nodes order pos size stride cap ->
evaluate(function_body guestFn_htab_new_leaf,s)=(Some(panSem.Return ret),t) ->
forall off w,off+8<=88 ->off<>24 ->off<>64 ->leaf_table_slot s tab off w ->leaf_table_slot t tab off w.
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
intros off w Limit CountOff NextOff Slot.
pose proof(next_leaf_layout pre tab keys nodes order pos size stride cap next LayoutP Ix) as Lp.
destruct(leaf_construction_header_result pre fin tab next size stride keys nodes order pos cap value ret Cp Tp (bind_same _ _ _) Vp Lp Tail) as (_ & Frame).
destruct(Post off w Limit NextOff Slot) as (Domain & Cell).
split;[change(memaddrs fin (tab+n2w off)%w);rewrite(proj1(evaluate_invariants _ _ _ _ Tail));exact Domain|change(gas_cell fin tab off=Word w);rewrite Frame by assumption;exact Cell].
Qed.
End Q2H.

Module Qcs7.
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
Import QT QU QN Qat QaF QaO QqM Qj2 Qgy QQ QdG Qm4 Qft QY Qaj.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qad QfZ QZ Qae QaC QaI QaT Qau Qaj QaB QN QT Qfj Qkl Qa6 Qba Qa0 Qaq QcP Qha Qa8.
Import Qji QgZ Qj2 QcS Qi1.
Import Qhf.
Import QjP Qpu.
Import Qdw Qdt.
Import QaD QqK.
Import QlB Qsy.
Import QgB.

Import QR1 Qrc QT3.
Import QBq QTL.
Import Qh7 QfX QhM.
Import QVe QCz QUY.
Lemma old_splice_edge {F} (s t:state 64 F) tab nodes order cap ni nl n p ret i off child:
array_ranges tab nodes order cap ->w2n ni<=cap ->w2n nl<=cap ->w2n n<=cap ->w2n p<=cap ->w2n i<=cap ->
i<>ni ->(off=8 \/off=16) ->valid_field s nodes i off child ->
has_word s(strlit "t")tab ->eval s(table_arg 40)=Some(ValWord nodes) ->
has_word s(strlit "ni")ni ->has_word s(strlit "nl")nl ->has_word s(strlit "n")n ->has_word s(strlit "p")p ->
evaluate(insertion_relink,s)=(Some(panSem.Return ret),t) ->
valid_field t nodes i off child \/(i=p /\valid_field t nodes i off ni).
Proof.
intros (Hdr & Room & Lim) BI BL BN BP Index Fresh O (V & D) T Read I L N P Run.
assert(D':memaddrs t(node_field_word nodes i(n2w off))) by(rewrite(proj1(evaluate_invariants _ _ _ _ Run));exact D).
destruct(insertion_relink_values _ _ _ _ _ _ _ _ _ T Read I L N P Run(node_field_word nodes i(n2w off))) as [Same|(w & Hit & In)].
{ left;split;[unfold node_link;rewrite Same;exact V|exact D']. }
assert(Sep:nodes_separate tab nodes cap) by(unfold nodes_separate;pose proof(w2n_lt order);split;[lia|split;[lia|auto]]).
unfold relink_word_pairs in In;cbn [List.In] in In;repeat destruct In as [Eq|In];try contradiction;pose proof(f_equal snd Eq) as W;apply(f_equal fst) in Eq;cbn [snd] in W;cbn [fst] in Eq;subst w.
all:try match type of Eq with node_field_word _ ?idx(n2w ?k)=_ =>
destruct(node_address_unique nodes order cap idx i k off Room ltac:(assumption) Index ltac:(reflexivity) ltac:(lia) Eq) as (Same & Offset);
first[solve[exfalso;intuition congruence]|right;split;[symmetry;exact Same|split;assumption]] end.
exfalso;apply(header_outside_nodes tab nodes cap i(n2w off)56 Sep Index);[destruct O as [->| ->];reflexivity|reflexivity|exact Eq].
Qed.
End Qcs7.

Module QD7.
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
Import QT QU QN Qat QaF QaO QqM Qj2 Qgy QQ QdG Qm4 Qft QY Qaj.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qad QfZ QZ Qae QaC QaI QaT Qau Qaj QaB QN QT Qfj Qkl Qa6 Qba Qa0 Qaq QcP Qha Qa8.
Import Qji QgZ Qj2 QcS Qi1.
Import Qhf.
Import QjP Qpu.
Import Qdw Qdt.
Import QaD QqK.
Import QlB Qsy.
Import QgB.

Import QR1 Qrc QT3.
Import QBq QTL.
Import Qh7 QfX QhM.
Import QVe QCz QUY.
Import Qcs7.
Definition inserted_live (live:word 64->Prop) ni nl i:=live i \/i=ni \/i=nl.
Definition inserted_tag (tag:word 64->word 64) ni nl d bits i:=
if decide(i=ni) then d else if decide(i=nl) then bits else tag i.
Theorem general_splice_ordered {F} (s t:state 64 F) tab nodes order cap ni nl n p d bits live tag ret:
array_ranges tab nodes order cap ->w2n ni<=cap ->w2n nl<=cap ->w2n p<=cap ->
ni<>nl ->ni<>p ->~live ni ->~live nl ->live n ->(forall i,live i ->w2n i<=cap) ->
(live p ->w2n(tag p)<w2n d) ->w2n d<w2n(tag n) ->ordered_nodes s nodes bits live tag ->
valid_field s nodes ni 24 d ->valid_field s nodes nl 24 bits ->
memaddrs s(node_field_word nodes ni(n2w 8)) ->memaddrs s(node_field_word nodes ni(n2w 16)) ->
has_word s(strlit "t")tab ->eval s(table_arg 40)=Some(ValWord nodes) ->
has_word s(strlit "ni")ni ->has_word s(strlit "nl")nl ->has_word s(strlit "n")n ->has_word s(strlit "p")p ->
evaluate(insertion_relink,s)=(Some(panSem.Return ret),t) ->
ordered_nodes t nodes bits(inserted_live live ni nl)(inserted_tag tag ni nl d bits).
Proof.
intros Range BI BL BP Dist NP Fresh Free Sub Bound Parent Strict Tree NT LT D8 D16 T Read I L N P Run.
pose proof(Bound n Sub) as BN;pose proof(proj1(proj2(Tree n Sub))) as End.
pose proof(proj1(evaluate_invariants _ _ _ _ Run)) as Dom.
assert(Tags:forall i v,w2n i<=cap ->valid_field s nodes i 24 v ->valid_field t nodes i 24 v).
{ intros i v B (Val & M);split;[unfold node_link;rewrite(split_field_preserved s t tab nodes order cap ni nl n p ret i 24 Range BI BL BN BP B eq_refl ltac:(discriminate) ltac:(left;split;discriminate) T Read I L N P Run);exact Val|rewrite Dom;exact M]. }
set(live':=inserted_live live ni nl);set(tag':=inserted_tag tag ni nl d bits).
assert(Old:forall i,live i ->tag' i=tag i) by(intros i V;unfold tag',inserted_tag;repeat destruct(decide _);subst;intuition).
assert(New:tag' ni=d) by(unfold tag',inserted_tag;destruct(decide _);congruence).
assert(Leaf:tag' nl=bits) by(unfold tag',inserted_tag;repeat destruct(decide _);congruence).
assert(VI:live' ni) by(unfold live',inserted_live;auto).
assert(VL:live' nl) by(unfold live',inserted_live;auto).
assert(VN:live' n) by(unfold live',inserted_live;auto).
intros i [Live|[->| ->]].
- rewrite Old by exact Live;destruct(Tree i Live) as (Tag & Upper & Children).
split;[apply Tags;[apply Bound;exact Live|exact Tag]|split;[exact Upper|]].
intro Branch;destruct(Children Branch) as (l & h & EL & EH & LL & LH & LtL & LtH).
assert(Child:forall off c,off=8 \/off=16 ->valid_field s nodes i off c ->live c ->w2n(tag i)<w2n(tag c) ->
exists child,valid_field t nodes i off child /\ live' child /\w2n(tag i)<w2n(tag' child)).
{ intros off c Port Field LC Lt;destruct(old_splice_edge s t tab nodes order cap ni nl n p ret i off c Range BI BL BN BP (Bound i Live)
ltac:(intro Eq;apply Fresh;rewrite <-Eq;exact Live) Port Field T Read I L N P Run) as [Same|(-> & Replacement)].
- exists c;rewrite Old by exact LC;unfold live',inserted_live;auto.
- exists ni;rewrite New;auto. }
destruct(Child 8 l (or_introl eq_refl) EL LL LtL) as (l' & Left & LLive & Lrank).
destruct(Child 16 h (or_intror eq_refl) EH LH LtH) as (h' & Right & HLive & Hrank).
exists l',h';auto 8.
- rewrite New;split;[exact(Tags _ _ BI NT)|split;[lia|intros _]].
destruct(installed_split_links s t tab nodes order cap ni nl n p ret Range BI BL BN BP Dist
ltac:(intro Eq;apply Fresh;rewrite Eq;exact Sub) ltac:(intro Eq;apply Free;rewrite Eq;exact Sub) NP T Read I L N P Run) as (_ & _ & _ & Branches & _).
destruct Branches as [(A & B)|(A & B)];[exists nl,n|exists n,nl];rewrite Leaf,(Old n Sub);unfold valid_field;rewrite Dom;intuition lia.
- rewrite Leaf;split;[exact(Tags _ _ BL LT)|split;[reflexivity|contradiction]].
Qed.
End QD7.

Module QcJW.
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
Import QT QU QN Qat QaF QaO QqM Qj2 Qgy QQ QdG Qm4 Qft QY Qaj.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qad QfZ QZ Qae QaC QaI QaT Qau Qaj QaB QN QT Qfj Qkl Qa6 Qba Qa0 Qaq QcP Qha Qa8.
Import Qji QgZ Qj2 QcS Qi1.
Import Qhf.
Import QjP Qpu.
Import Qdw Qdt.
Import QaD QqK.
Import QlB Qsy.
Import QgB.

Import QR1 Qrc Qh7 QT3.
Import QBq QTL.
Lemma split_parent_preserved {F} (s t:state 64 F) tab nodes order cap ni nl n p ret j:
array_ranges tab nodes order cap ->
w2n ni<=cap ->w2n nl<=cap ->w2n n<=cap ->w2n p<=cap ->w2n j<=cap ->j<>ni ->j<>nl ->j<>n ->
has_word s(strlit "t")tab ->eval s(table_arg 40)=Some(ValWord nodes) ->
has_word s(strlit "ni")ni ->has_word s(strlit "nl")nl ->has_word s(strlit "n")n ->has_word s(strlit "p")p ->
evaluate(insertion_relink,s)=(Some(panSem.Return ret),t) ->
memory t(node_field_word nodes j(n2w 0))=memory s(node_field_word nodes j(n2w 0)).
Proof.
intros (Low & Room & Limit) BI BL BN BP BJ DI DL DN T Read I L N P Run.
destruct(insertion_relink_values _ _ _ _ _ _ _ _ _ T Read I L N P Run (node_field_word nodes j(n2w 0))) as [Same|(w & Val & In)];[exact Same|exfalso].
assert(Sep:nodes_separate tab nodes cap) by(unfold nodes_separate;pose proof(w2n_lt order);split;[lia|split;[lia|auto]]).
assert(Hdr:(tab+n2w 56)%w<>node_field_word nodes j(n2w 0)) by
(apply(header_outside_nodes tab nodes cap j (n2w 0) 56 Sep BJ);reflexivity).
unfold relink_word_pairs in In;cbn [List.In] in In;repeat destruct In as [Eq|In];try contradiction;apply (f_equal fst) in Eq;cbn [fst] in Eq.
all:try contradiction.
all:match type of Eq with node_field_word _ ?i (n2w ?k)=_=>pose proof(node_address_unique nodes order cap i j k 0 Room ltac:(assumption) BJ ltac:(reflexivity) ltac:(reflexivity) Eq) as [EI EO];intuition congruence end.
Qed.
End QcJW.

Module QTM.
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
Import QT QU QN Qat QaF QaO QqM Qj2 Qgy QQ QdG Qm4 Qft QY Qaj.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qad QfZ QZ Qae QaC QaI QaT Qau Qaj QaB QN QT Qfj Qkl Qa6 Qba Qa0 Qaq QcP Qha Qa8.
Import Qji QgZ Qj2 QcS Qi1.
Import Qhf.
Import QjP Qpu.
Import Qdw Qdt.
Import QaD QqK.
Import QlB Qsy.
Import QgB.

Import QR1 Qrc QT3.
Import QBq QTL.
Import Qh7 QfX QhM.
Import QVe QCz QUY.
Import Qcs7.
Import QD7 QcJW.
Definition splice_root (p ni root:word 64):=if decide(p=n2w 0) then ni else root.
Theorem general_splice_rollback {F} (s t:state 64 F) tab nodes order root cap ni nl n p d bits live tag ret:
array_ranges tab nodes order cap ->w2n ni<=cap ->w2n nl<=cap ->w2n p<=cap ->
ni<>nl ->ni<>p ->nl<>p ->~live ni ->~live nl ->live n ->
(p=n2w 0 ->n=root) ->(live p ->w2n(tag p)<w2n d) ->w2n d<w2n(tag n) ->
rollback_tree s nodes root bits cap live tag ->
valid_field s nodes ni 24 d ->valid_field s nodes nl 24 bits ->w2n(node_word s nodes nl 16)<=cap ->
memaddrs s(node_field_word nodes ni(n2w 8)) ->memaddrs s(node_field_word nodes ni(n2w 16)) ->
has_word s(strlit "t")tab ->eval s(table_arg 40)=Some(ValWord nodes) ->
has_word s(strlit "ni")ni ->has_word s(strlit "nl")nl ->has_word s(strlit "n")n ->has_word s(strlit "p")p ->
evaluate(insertion_relink,s)=(Some(panSem.Return ret),t) ->
rollback_tree t nodes(splice_root p ni root)bits cap(inserted_live live ni nl)(inserted_tag tag ni nl d bits).
Proof.
intros Range BI BL BP Dist NP LP Fresh Free Sub Top Parent Strict (Tree & Root & Bounds & Leaves) NT LT Ord D8 D16 T Read I L N P Run.
pose proof(Bounds n Sub) as BN;pose proof(proj1(proj2(Tree n Sub))) as Width.
assert(DN:ni<>n) by(intro Eq;apply Fresh;rewrite Eq;exact Sub).
assert(LN:nl<>n) by(intro Eq;apply Free;rewrite Eq;exact Sub).
pose proof(general_splice_ordered s t tab nodes order cap ni nl n p d bits live tag ret Range BI BL BP Dist NP Fresh Free Sub Bounds Parent Strict Tree NT LT D8 D16 T Read I L N P Run) as NewOrder.
destruct(installed_split_links s t tab nodes order cap ni nl n p ret Range BI BL BN BP Dist DN LN NP T Read I L N P Run) as (Pi & Pl & Pc & _).
set(tag':=inserted_tag tag ni nl d bits);set(live':=inserted_live live ni nl).
assert(Original:forall i,live i ->tag' i=tag i) by(intros i V;unfold tag',inserted_tag;repeat destruct(decide _);subst;intuition).
assert(New:tag' ni=d) by(unfold tag',inserted_tag;destruct(decide _);congruence).
assert(OldParent:forall i,live i ->i<>n ->node_word t nodes i 0=node_word s nodes i 0).
{ intros i V Diff;unfold node_word;rewrite(split_parent_preserved s t tab nodes order cap ni nl n p ret i Range BI BL BN BP (Bounds i V)
ltac:(intro E;apply Fresh;rewrite <-E;exact V) ltac:(intro E;apply Free;rewrite <-E;exact V) Diff T Read I L N P Run);reflexivity. }
assert(Position:forall i,w2n i<=cap ->i<>ni ->i<>p ->node_word t nodes i 16=node_word s nodes i 16).
{ intros i B Fst Snd;unfold node_word;rewrite(split_field_preserved s t tab nodes order cap ni nl n p ret i 16 Range BI BL BN BP B
eq_refl ltac:(discriminate) (or_intror(conj Fst Snd)) T Read I L N P Run);reflexivity. }
assert(NewParent:live' ni /\tag' ni<>bits /\w2n(node_word t nodes ni 0)<=cap).
{ rewrite New,(link_value _ _ _ _ _ Pi);split;[unfold live',inserted_live;auto|split;[intros Eq;rewrite Eq in Strict;lia|exact BP]]. }
split;[exact NewOrder|split].
- unfold live',splice_root,inserted_live;destruct(decide(p=n2w 0));auto.
- split;[intros i [V|[->| ->]];auto|].
intros i [V|[->| ->]] isLeaf.
+ rewrite(Original i V) in isLeaf;destruct(Leaves i V isLeaf) as (OrderI & Par).
assert(NotP:i<>p) by(intro Eq;subst i;specialize(Parent V);rewrite isLeaf in Parent;lia).
rewrite(Position i (Bounds i V) ltac:(intro Eq;apply Fresh;rewrite <-Eq;exact V) NotP);split;[exact OrderI|intro Different].
destruct(decide(i=n)) as [->|Other].
* rewrite(link_value _ _ _ _ _ Pc);exact NewParent.
* assert(NotRoot:i<>root).
{ unfold splice_root in Different;destruct(decide(p=n2w 0)) as [Zero|];[rewrite <-(Top Zero);exact Other|exact Different]. }
destruct(Par NotRoot) as (VP & Branch & Grand).
rewrite(OldParent i V Other);set(pa:=node_word s nodes i 0) in *.
split;[unfold live',inserted_live;auto|split;[rewrite(Original pa VP);exact Branch|]].
destruct(decide(pa=n)) as [->|Ne];[rewrite(link_value _ _ _ _ _ Pc);exact BI|rewrite(OldParent pa VP Ne);exact Grand].
+ rewrite New in isLeaf;rewrite isLeaf in Strict;lia.
+ rewrite(Position nl BL ltac:(congruence) LP);split;[exact Ord|intro Diff;rewrite(link_value _ _ _ _ _ Pl);exact NewParent].
Qed.
End QTM.

Module Qb7I.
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
Import Qa1 QR9 QcG QgF QQ Qhx QaF QaO QT QU QtU Qxo QaB QN QTs QaI Qf4.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import QgB QfX Qkl QMG Qdw Qba QUN QDu QbB Qm4 QdG Qjt.
Import QaA3 Qcs.

Import QGj.
Lemma break_at_split {F} (s t:state 64 F) nodes i d b:
has_word s(strlit "nodes")nodes ->has_word s(strlit "n")i ->has_word s(strlit "d")d ->valid_field s nodes i 24 b ->
evaluate(insert_body,s)=(Some panSem.Break,t) ->w2n d<=w2n b.
Proof.
intros B I D (V & Dom) E.
pose proof(node_read s nodes i 24 _ b B I V Dom) as Read.
let literal:=eval cbv [insert_body insert_loop insert_path site function_body guestFn_htab_set panLang.body] in insert_body in change insert_body with literal in E.
rewrite evaluate_eqn in E;cbn [evaluate_body] in E;unfold node_field_address in Read;rewrite Read in E.
destruct (bool_decide _) in E;[|discriminate E].
lazymatch type of E with context[evaluate(Seq ?p ?q,?st)]=>set (inner:=st) in *;destruct (evaluate(Seq p q,inner)) as [out z] eqn:Body in E end.
injection E as -> <-;rewrite evaluate_eqn in Body;cbn [evaluate_body] in Body;rewrite fix_clock_evaluate,(evaluate_eqn (If _ _ _)) in Body;cbn [evaluate_body] in Body.
assert (Bi:has_word inner (strlit "b") b) by apply bind_same.
assert (Di:has_word inner (strlit "d") d) by (apply bind_other;[discriminate|exact D]).
fold before_diff_test in Body;rewrite (before_diff_eval _ _ _ Bi Di) in Body.
destruct(N.ltb_spec(w2n b)(w2n d)) as [Lower|Stop];[|exact Stop].
change(negb(bool_decide((n2w 0:word 64)=n2w 0))) with false in Body;cbn [ValWord] in Body;
change(negb(bool_decide((n2w 0:word 64)=n2w 0))) with false in Body.
rewrite(evaluate_eqn panLang.Skip) in Body;cbn [evaluate_body] in Body.
exfalso;lazymatch type of Body with evaluate(?q,_)=_=>exact(falls_through_sound q eq_refl _ _ _ Body) end.
Qed.
End Qb7I.

Module QRB.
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
Import Qa1 QR9 QcG QgF QQ Qhx QaF QaO QT QU QtU Qxo QaB QN QTs QaI Qf4.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import QgB QfX Qkl QMG Qdw Qba QUN QDu QbB Qm4 QdG Qjt.
Import QaA3 Qcs.

Import QGj.
Import Qb7I.
Definition insertion_parent (live:word 64->Prop)(tag:word 64->word 64)(edge:word 64->word 64->Prop)(root d p i:word 64):=
(p=n2w 0 /\ i=root) \/ (live p /\ w2n(tag p)<w2n d /\edge p i).
Definition known_edges {F} (s:state 64 F) nodes (bits:word 64)(live:word 64->Prop)(tag:word 64->word 64) (edge:word 64->word 64->Prop):=
forall p i,live p ->tag p<>bits ->(node_link s nodes p 8 i \/node_link s nodes p 16 i) ->edge p i.
Theorem bracketed_insert_walk {F} (s t:state 64 F) nodes root d bits live tag edge:
(forall i,live i ->i<>n2w 0) ->ordered_nodes s nodes bits live tag ->known_edges s nodes bits live tag edge ->
has_word s(strlit "nodes")nodes ->has_word s(strlit "d")d ->w2n d<=w2n bits ->
(exists i p,has_word s(strlit "n")i /\live i /\has_word s(strlit "p")p /\insertion_parent live tag edge root d p i) ->
evaluate(insert_loop,s)=(None,t) ->exists i p,has_word t(strlit "n")i /\live i /\has_word t(strlit "p")p /\
insertion_parent live tag edge root d p i /\w2n d<=w2n(tag i).
Proof.
intros NZ;remember(clock s) as fuel;revert s Heqfuel;induction fuel as [fuel IH] using(well_founded_induction N.lt_wf_0).
intros s -> Tree Edges B D Cut (i & p & I & Live & P & Parent) Run.
rewrite insert_shape,evaluate_eqn in Run;cbn [evaluate_body] in Run;rewrite fix_clock_evaluate in Run.
cbn [cursor_guard eval] in Run;rewrite I in Run;cbn [ValWord word_cmp] in Run;destruct(bool_decide(i=n2w 0)) eqn:Zero;
[apply bool_decide_spec in Zero;contradiction(NZ i Live)|].
change(negb(bool_decide((n2w 1:word 64)=n2w 0))) with true in Run;destruct(clock s=?0) eqn:Z in Run;[discriminate Run|apply N.eqb_neq in Z].
destruct(evaluate(insert_body,dec_clock s)) as [rr u] eqn:E in Run.
destruct(Tree i Live) as (Tag & Width & Children).
assert(Repeat:repeats_loop rr=true ->exists j,live j /\edge i j /\w2n(tag i)<w2n d /\
u=set_var(strlit "n")(ValWord j)(set_var(strlit "p")(ValWord i)(dec_clock s))).
{ intros Rep;destruct(decide(tag i=bits)) as [Leaf|Branch].
- exfalso;destruct(insertion_child_step (dec_clock s) u nodes i d (tag i) i i rr B I D Tag ltac:(rewrite Leaf;lia) E Rep) as (Lt & _);rewrite Leaf in Lt;lia.
- destruct(Children Branch) as (l & h & L & H & VL & VH & _).
destruct(insertion_child_step (dec_clock s) u nodes i d (tag i) l h rr B I D Tag ltac:(auto) E Rep) as (Lt & [Left|Right]).
+ exists l;split;[exact VL|split;[apply Edges;[exact Live|exact Branch|left;exact(proj1 L)]|auto]].
+ exists h;split;[exact VH|split;[apply Edges;[exact Live|exact Branch|right;exact(proj1 H)]|auto]]. }
assert(Again:repeats_loop rr=true ->evaluate(insert_loop,u)=(None,t) ->exists i p,has_word t(strlit "n")i /\live i /\has_word t(strlit "p")p /\
insertion_parent live tag edge root d p i /\w2n d<=w2n(tag i)).
{ intros Rep Next;pose proof(evaluate_clock _ _ _ _ E) as Cl;cbn [clock dec_clock set_clock] in Cl.
assert(Decrease:clock u<clock s) by lia.
destruct(Repeat Rep) as (j & V & Link & Lt & ->).
eapply(IH _ Decrease _ eq_refl Tree Edges);[apply bind_other;[discriminate|apply bind_other;[discriminate|exact B]]|apply bind_other;[discriminate|apply bind_other;[discriminate|exact D]]|exact Cut| |exact Next].
exists j,i;split;[apply bind_same|split;[exact V|split;[apply bind_other;[discriminate|apply bind_same]|right;auto]]]. }
destruct rr as [[]|];try discriminate Run;try solve[apply Again;[reflexivity|exact Run]].
injection Run as <-;exists i,p;split;[|split;[exact Live|split;[|split;[exact Parent|exact(break_at_split (dec_clock s) u nodes i d (tag i) B I D Tag E)]]]].
- unfold has_word;rewrite(insert_break_binding _ _ (strlit "n") ltac:(discriminate) E);exact I.
- unfold has_word;rewrite(insert_break_binding _ _ (strlit "p") ltac:(discriminate) E);exact P.
Qed.
End QRB.

Module QRt.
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
Import Qa1 QR9 QcG QgF QQ Qhx QaF QaO QT QU QtU Qxo QaB QN QTs QaI Qf4.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import QgB QfX Qkl QMG Qdw Qba QUN QDu QbB Qm4 QdG Qjt.
Import QaA3 Qcs.

Import QRB QGj QRA QrC QaT Qau Qac.
Definition recorded_edge {F}(s:state 64 F) nodes (p i:word 64):=node_link s nodes p 8 i \/node_link s nodes p 16 i.
End QRt.

Module QbOu.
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
Import QT QU QN Qat QaF QaO QqM Qj2 Qgy QQ QdG Qm4 Qft QY Qaj.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qad QfZ QZ Qae QaC QaI QaT Qau Qaj QaB QN QT Qfj Qkl Qa6 Qba Qa0 Qaq QcP Qha Qa8.
Import Qji QgZ Qj2 QcS Qi1.
Import Qhf.
Import QjP Qpu.
Import Qdw Qdt.
Import QaD QqK.
Import QlB Qsy.
Import QgB.

Import Qrc Qh7 QT3.
Import Qgb QaM.
Import QUY QbFl QR1.
Fixpoint sequence_prefix (k:nat)(p:prog 64):prog 64:=
match k,p with S n,Seq h t=>Seq h(sequence_prefix n t)|_,_=>panLang.Skip end.
Fixpoint sequence_rest (k:nat)(p:prog 64):prog 64:=
match k,p with S n,Seq _ t=>sequence_rest n t|_,_=>p end.
Lemma cut_sequence {F} k p (s:state 64 F):
evaluate(Seq(sequence_prefix k p)(sequence_rest k p),s)=evaluate(p,s).
Proof.
revert p s;induction k as [|k IH];intros p s.
- cbn [sequence_prefix sequence_rest];rewrite(evaluate_eqn(Seq _ _));cbn [evaluate_body];rewrite fix_clock_evaluate,(evaluate_eqn panLang.Skip);reflexivity.
- destruct p;try solve[cbn [sequence_prefix sequence_rest];rewrite(evaluate_eqn(Seq _ _));cbn [evaluate_body];rewrite fix_clock_evaluate,(evaluate_eqn panLang.Skip);reflexivity].
cbn [sequence_prefix sequence_rest];rewrite(evaluate_eqn(Seq(Seq _ _) _));cbn [evaluate_body];rewrite fix_clock_evaluate,(evaluate_eqn(Seq p1 _)),(evaluate_eqn(Seq p1 p2));cbn [evaluate_body];rewrite !fix_clock_evaluate.
destruct(evaluate(p1,s)) as [[r|] u];[reflexivity|pose proof(IH p2 u) as K;rewrite(evaluate_eqn(Seq _ _)) in K;cbn [evaluate_body] in K;rewrite fix_clock_evaluate in K;exact K].
Qed.
Definition splice_prefix:=sequence_prefix 4 relink_fields.
Theorem before_publish_choice {F} (s t:state 64 F) ret:
evaluate(relink_fields,s)=(Some(panSem.Return ret),t) ->
exists u,evaluate(splice_prefix,s)=(None,u) /\evaluate(publish_choice,u)=(Some(panSem.Return ret),t).
Proof.
intro Run;rewrite <-(cut_sequence 4 relink_fields s) in Run.
apply(seq_return_after splice_prefix publish_choice s t ret (all_returns_sound(fun _=>false)(fun _=>False)ltac:(intros;discriminate)splice_prefix eq_refl) Run).
Qed.
Example reflected_prefix_writes:scalar_writes splice_prefix=Some(firstn 7 relink_write_terms).
Proof. vm_compute;reflexivity. Qed.
End QbOu.

Module Qcs8.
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
Import QT QU QN Qat QaF QaO QqM Qj2 Qgy QQ QdG Qm4 Qft QY Qaj.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qad QfZ QZ Qae QaC QaI QaT Qau Qaj QaB QN QT Qfj Qkl Qa6 Qba Qa0 Qaq QcP Qha Qa8.
Import Qji QgZ Qj2 QcS Qi1.
Import Qhf.
Import QjP Qpu.
Import Qdw Qdt.
Import QaD QqK.
Import QlB Qsy.
Import QgB.

Import QbFl Qrc.
Import QbOu QR1 QBq.
Theorem splice_prefix_footprint {F} (s t:state 64 F) tab nodes ni nl n p:
has_word s(strlit "t")tab ->has_word s(strlit "nodes")nodes ->
has_word s(strlit "ni")ni ->has_word s(strlit "nl")nl ->
has_word s(strlit "n")n ->has_word s(strlit "p")p ->
evaluate(splice_prefix,s)=(None,t) ->locals t=locals s /\ (forall cell,
memory t cell=memory s cell \/exists w,memory t cell=Word w /\ List.In(cell,w)(firstn 7(relink_word_pairs tab nodes ni nl n p))).
Proof.
intros T Nodes I Leaf Sub Parent Run.
assert(Facts:forall(u:state 64 F) a k,locals u=locals s ->List.In(a,k)(firstn 7 relink_write_terms) ->exists dest w,eval u a=Some(ValWord dest) /\has_word u k w /\List.In(dest,w)(firstn 7(relink_word_pairs tab nodes ni nl n p))).
{
intros u a k Loc In;unfold relink_write_terms in In;cbn [firstn List.In] in In.
assert(B:forall key v,has_word s key v->has_word u key v) by(unfold has_word;intros;rewrite Loc;assumption).
repeat destruct In as [Eq|In];try contradiction;injection Eq as <- <-.
all:eexists;eexists;split;[first[eapply node_field_eval;apply B;eassumption|apply increment_eval;apply B;exact T]|split;[apply B;eassumption|unfold relink_word_pairs;cbn [firstn List.In];tauto]].
}
destruct(scalar_writes_sound _ _ reflected_prefix_writes s t _ _ Facts Run) as (Mem & Loc);auto.
Qed.
Lemma splice_keeps_parent {F} (s u:state 64 F) tab nodes order cap ni nl n p:
array_ranges tab nodes order cap ->w2n ni<=cap ->w2n nl<=cap ->w2n n<=cap ->w2n p<=cap ->p<>ni ->
has_word s(strlit "t")tab ->has_word s(strlit "nodes")nodes ->has_word s(strlit "ni")ni ->has_word s(strlit "nl")nl ->
has_word s(strlit "n")n ->has_word s(strlit "p")p ->evaluate(splice_prefix,s)=(None,u) ->
locals u=locals s /\ (forall off,off=8 \/off=16 ->memory u(node_field_word nodes p(n2w off))=memory s(node_field_word nodes p(n2w off))) /\
gas_cell u tab 56=gas_cell s tab 56.
Proof.
intros (Hdr & Room & Lim) BI BL BN BP Diff T Ns I L N P Run;destruct(splice_prefix_footprint _ _ _ _ _ _ _ _ T Ns I L N P Run) as (Loc & Mem).
assert(Sep:nodes_separate tab nodes cap) by(unfold nodes_separate;pose proof(w2n_lt order);split;[lia|split;[lia|auto]]).
split;[exact Loc|split].
- intros off O;destruct(Mem(node_field_word nodes p(n2w off))) as [Same|(w & V & In)];[exact Same|exfalso].
unfold relink_word_pairs in In;cbn [firstn List.In] in In;repeat destruct In as [Eq|In];try contradiction;apply(f_equal fst) in Eq;cbn [fst] in Eq.
all:match type of Eq with node_field_word _ ?j(n2w ?k)=_=>destruct(node_address_unique nodes order cap j p k off Room ltac:(assumption) BP ltac:(reflexivity) ltac:(lia) Eq);intuition congruence end.
- destruct(Mem(tab+n2w 56)%w) as [Same|(w & V & In)];[exact Same|exfalso].
unfold relink_word_pairs in In;cbn [firstn List.In] in In;repeat destruct In as [Eq|In];try contradiction;apply(f_equal fst) in Eq;cbn [fst] in Eq.
all:match type of Eq with node_field_word _ ?j ?k=_=>apply(header_outside_nodes tab nodes cap j k 56 Sep ltac:(assumption) ltac:(reflexivity) ltac:(reflexivity));symmetry;exact Eq end.
Qed.
End Qcs8.
