From Candidate Require Import ProofBatch0000 ProofBatch0004 ProofBatch0005 ProofBatch0011 ProofBatch0016 ProofBatch0014 ProofBatch0012 ProofBatch0008 ProofBatch0007 ProofBatch0003 ProofBatch0023 ProofBatch0009 ProofBatch0010 ProofBatch0024 ProofBatch0018 ProofBatch0015 ProofBatch0006 ProofBatch0021 ProofBatch0001 ProofBatch0020 ProofBatch0019 ProofBatch0022 ProofBatch0017.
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

Module Qz320.
Import Base.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzd Qzf Qzb Qz8a Qzb1 Qz17d Qz162 Qz17b Qz17c Qz17e Qz17f.
Open Scope N_scope.
Import Ast.
Import Qz212 Qz1d0 Qz18c Qz218 Qz18b Qz116 Qz106.
Import Qz21a Qz213 Qzf6 Qzeb Qz6f Qz1e.
Import Qz1d1 Qz8a Qz2ea.
Import extra.
Import Qz2eb Qz8e Qz102 Qz105.
Import Qz2ec Qz217 Qz18c Qz213 Qz218 Qz17a Qz16e Qz13c Qz159 Qz173.
Import Qz2f1 Qz163 Qza2 Qz8b Qz16a Qz16f Qz133 Qz16d Qz135 Qz147 Qzb4 Qz172.
Import lemmas.
Import Qz31b Qz31c.
Import Qz31d.
Import alignment.
Import Qz31e Qz24e Qzfc.


Abbreviation before_pass_quote:=(normal_quote(normal_lookup scalar_table)(before_mark reduction_site_mark euclid_pass)).
Definition prefix_cost:=12250165209153784684497018429397116824927.
Example reflected_prefix:before_pass_quote=Some prefix_cost.
Proof. vm_compute;reflexivity. Qed.
Import Qz31f Qz219.
Local Opaque euclid_pass reduce_then_rotate normal_lookup scalar_table source_work evaluate.


Import Qz2f0.
End Qz320.

Module Qz321.
Import Base.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzd Qzf Qzb Qz8a Qzb1 Qz17d Qz162 Qz17b Qz17c Qz17e Qz17f.
Open Scope N_scope.
Import Ast.
Import Qz212 Qz1d0 Qz18c Qz218 Qz18b Qz116 Qz106.
Import Qz21a Qz213 Qzf6 Qzeb Qz6f Qz1e.
Import Qz1d1 Qz8a Qz2ea.
Import extra.
Import Qz2eb Qz8e Qz102 Qz105.
Import Qz2ec Qz217 Qz18c Qz213 Qz218 Qz17a Qz16e Qz13c Qz159 Qz173.
Import Qz2f1 Qz163 Qza2 Qz8b Qz16a Qz16f Qz133 Qz16d Qz135 Qz147 Qzb4 Qz172.
Import lemmas.
Import Qz31b Qz31c.
Import Qz31d.
Import alignment.
Import Qz31e Qz320 Qz31d.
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
End Qz321.

Module Qz322.
Import Base.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzd Qzf Qzb Qz8a Qzb1 Qz17d Qz162 Qz17b Qz17c Qz17e Qz17f.
Open Scope N_scope.
Import Ast.
Import Qz212 Qz1d0 Qz18c Qz218 Qz18b Qz116 Qz106.
Import Qz21a Qz213 Qzf6 Qzeb Qz6f Qz1e.
Import Qz1d1 Qz8a Qz2ea.
Import extra.
Import Qz2eb Qz8e Qz102 Qz105.
Import Qz2ec Qz217 Qz18c Qz213 Qz218 Qz17a Qz16e Qz13c Qz159 Qz173.
Import Qz2f1 Qz163 Qza2 Qz8b Qz16a Qz16f Qz133 Qz16d Qz135 Qz147 Qzb4 Qz172.
Import lemmas.
Import Qz31b Qz31c.
Import Qz31d.
Import alignment.
Import Qz31e Qz320 Qz31d.
Import Qz321.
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
destruct(Qz22.seq_done _ _ _ _ Run) as (mid & Div & Rot).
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
End Qz322.

Module Qz323.
Import Base.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzd Qzf Qzb Qz8a Qzb1 Qz17d Qz162 Qz17b Qz17c Qz17e Qz17f.
Open Scope N_scope.
Import Ast.
Import Qz212 Qz1d0 Qz18c Qz218 Qz18b Qz116 Qz106.
Import Qz21a Qz213 Qzf6 Qzeb Qz6f Qz1e.
Import Qz1d1 Qz8a Qz2ea.
Import extra.
Import Qz2eb Qz8e Qz102 Qz105.
Import Qz2ec Qz217 Qz18c Qz213 Qz218 Qz17a Qz16e Qz13c Qz159 Qz173.
Import Qz2f1 Qz163 Qza2 Qz8b Qz16a Qz16f Qz133 Qz16d Qz135 Qz147 Qzb4 Qz172.
Import lemmas.
Import Qz31b Qz31c.
Import Qz31d.
Import alignment.
Import Qz31e Qz320 Qz31d.
Import Qz321.
Import alignment.
Import Qz322 Qz319 Qz318.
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
End Qz323.

Module Qz324.
Import Base.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzd Qzf Qzb Qz8a Qzb1 Qz17d Qz162 Qz17b Qz17c Qz17e Qz17f.
Open Scope N_scope.
Import Ast.
Import Qz212 Qz1d0 Qz18c Qz218 Qz18b Qz116 Qz106.
Import Qz21a Qz213 Qzf6 Qzeb Qz6f Qz1e.
Import Qz1d1 Qz8a Qz2ea.
Import extra.
Import Qz2eb Qz24e Qzec.
Import Qz31f Qz2ef Qz1e Qzf6.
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
End Qz324.

Module Qz325.
Import Base.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzd Qzf Qzb Qz8a Qzb1 Qz17d Qz162 Qz17b Qz17c Qz17e Qz17f.
Open Scope N_scope.
Import Ast.
Import Qz212 Qz1d0 Qz18c Qz218 Qz18b Qz116 Qz106.
Import Qz21a Qz213 Qzf6 Qzeb Qz6f Qz1e.
Import Qz1d1 Qz8a Qz2ea.
Import extra.
Import Qz2eb Qz8e Qz102 Qz105.
Import Qz2ec Qz217 Qz18c Qz213 Qz218 Qz17a Qz16e Qz13c Qz159 Qz173.
Import Qz2f1 Qz163 Qza2 Qz8b Qz16a Qz16f Qz133 Qz16d Qz135 Qz147 Qzb4 Qz172.
Import lemmas.
Import Qz31b Qz31c.
Import Qz31d.
Import alignment.
Import Qz31e Qz320 Qz31d.
Import Qz321.
Import alignment.
Import Qz322 Qz31f Qz24e Qz2f0 Qzfc Qzec.




Definition inverse_driver_mark (p:prog 64):=match p with Seq (While (Const _) _) _=>true|_=>false end.
Definition inverse_driver:=match normal_tail inverse_driver_mark (strlit "unused") Qz2f0.inverse_body with Some p=>p|None=>panLang.Skip end.
Definition inverse_finish:=match inverse_driver with Seq _ q=>q|_=>panLang.Skip end.
Example driver_shape:inverse_driver=Seq euclid_outer inverse_finish.
Proof. reflexivity. Qed.
Example driver_path:normal_tail inverse_driver_mark (strlit "unused") Qz2f0.inverse_body=Some inverse_driver.
Proof. reflexivity. Qed.
Abbreviation init_quote:=(normal_quote(normal_lookup scalar_table)(before_mark inverse_driver_mark Qz2f0.inverse_body)).
Abbreviation finish_quote:=(counted_quote(normal_lookup scalar_table) 2 inverse_finish).
Definition init_cost:=14187748937359.
Definition finish_cost:=6125082604576892342248509215993836814691.
Example init_finish_prices:(init_quote,finish_quote)=(Some init_cost,Some finish_cost).
Proof. vm_compute;reflexivity. Qed.
Local Opaque euclid_outer inverse_finish source_work evaluate normal_lookup scalar_table.


Import Qz324.
End Qz325.

Module Qz326.
Import Base.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzd Qzf Qzb Qz8a Qzb1 Qz17d Qz162 Qz17b Qz17c Qz17e Qz17f.
Open Scope N_scope.
Import Ast.
Import Qz212 Qz1d0 Qz18c Qz218 Qz18b Qz116 Qz106.
Import Qz21a Qz213 Qzf6 Qzeb Qz6f Qz1e.
Import Qz1d1 Qz8a Qz2ea.
Import extra.
Import Qz2eb Qz8e Qz102 Qz105.
Import Qz2ec Qz217 Qz18c Qz213 Qz218 Qz17a Qz16e Qz13c Qz159 Qz173.
Import Qz2f1 Qz163 Qza2 Qz8b Qz16a Qz16f Qz133 Qz16d Qz135 Qz147 Qzb4 Qz172.
Import lemmas.
Import Qz31b Qz31c.
Import Qz31d.
Import alignment.
Import Qz31e Qz320 Qz31d.
Import Qz321.
Import alignment.
Import Qz322 Qz319 Qz318.
Import Parameters.
Import Qz325 Qzaf Qz1ee Qz323 Qz324.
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
End Qz326.

Module Qz327.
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
Import Qzd Qzf Qzb Qzd8 Qz2bb Qz9d Qz9c Qz22 Qzb1 Qz8a.
Open Scope N_scope.
Local Opaque evaluate.
Import Qz2bc Qz20 Qz13b Qzc4 Qz96 Qzc7.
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






Import Qz99 Qzb2 Qzd9.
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
End Qz327.

Module Qz328.
Import Base.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzd Qzf Qzb Qz8a Qzb1 Qz17d Qz162 Qz17b Qz17c Qz17e Qz17f.
Open Scope N_scope.
Import Ast.
Import Qz212 Qz1d0 Qz18c Qz218 Qz18b Qz116 Qz106.
Import Qz21a Qz213 Qzf6 Qzeb Qz6f Qz1e.
Import Qz1d1 Qz8a Qz2ea.
Import extra.
Import Qz2eb Qz8e Qz102 Qz105.
Import Qz2ec Qz217 Qz18c Qz213 Qz218 Qz17a Qz16e Qz13c Qz159 Qz173.
Import Qz2f1 Qz163 Qza2 Qz8b Qz16a Qz16f Qz133 Qz16d Qz135 Qz147 Qzb4 Qz172.
Import lemmas.
Import Qz17a Qz319 Qzb4 Qz162 Qz11b Qz12e Qz13c Qz9c.
Local Opaque evaluate.
Import Qz2bc Qz31a Qz318 Qz323 Qz2bb Qz325 Qz326 Qzc7 Qz96 Qzd9.
Import alignment.
Import Qz327 Qz13b Qzd5.
Import Qz298 Qz2f0 Qzfc Qz286 Qz76 Qzc Qz10 Qzf8 Qzc4 Qz27f Qzfa Qz180.








Definition paid_pair_limit:=5881.
End Qz328.

Module Qz329.
Import Base.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzd Qzf Qzb Qz8a Qzb1 Qz17d Qz162 Qz17b Qz17c Qz17e Qz17f.
Open Scope N_scope.
Import Ast.
Import Qz212 Qz1d0 Qz18c Qz218 Qz18b Qz116 Qz106.
Import Qz21a Qz213 Qzf6 Qzeb Qz6f Qz1e.
Import Qz1d1 Qz8a Qz2ea.
Import extra.
Import Qz2eb Qz8e Qz102 Qz105.
Import Qz2ec Qz217 Qz18c Qz213 Qz218 Qz17a Qz16e Qz13c Qz159 Qz173.
Import Qz2f1 Qz163 Qza2 Qz8b Qz16a Qz16f Qz133 Qz16d Qz135 Qz147 Qzb4 Qz172.
Import lemmas.
Import Qz17a Qz319 Qzb4 Qz162 Qz11b Qz12e Qz13c Qz9c.
Local Opaque evaluate.
Import Qz2bc Qz31a Qz318 Qz323 Qz2bb Qz325 Qz326 Qzc7 Qz96 Qzd9.
Import alignment.
Import Qz327 Qz13b Qzd5.
Import Qz298 Qz2f0 Qzfc Qz286 Qz76 Qzc Qz10 Qzf8 Qzc4 Qz27f Qzfa Qz180.
Import Qz328.
Definition pre_pair:=function_body guestFn_pre_alt_bn128_pairing_check.
Definition bind_result:=match pre_pair with Dec _ _ _ (Dec _ _ _ (DecCall _ _ _ _ (Seq _ (Seq _ p))))=>p|_=>panLang.Skip end.
Definition length_guard:=match pre_pair with Dec _ _ _ (Dec _ _ _ (DecCall _ _ _ _ (Seq _ (Seq p _))))=>p|_=>panLang.Skip end.
End Qz329.

Module Qz32a.
Import Base.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzd Qzf Qzb Qz8a Qzb1 Qz17d Qz162 Qz17b Qz17c Qz17e Qz17f.
Open Scope N_scope.
Import Ast.
Import Qz212 Qz1d0 Qz18c Qz218 Qz18b Qz116 Qz106.
Import Qz21a Qz213 Qzf6 Qzeb Qz6f Qz1e.
Import Qz1d1 Qz8a Qz2ea.
Import extra.
Import Qz2eb Qz8e Qz102 Qz105.
Import Qz2ec Qz217 Qz18c Qz213 Qz218 Qz17a Qz16e Qz13c Qz159 Qz173.
Import Qz2f1 Qz163 Qza2 Qz8b Qz16a Qz16f Qz133 Qz16d Qz135 Qz147 Qzb4 Qz172.
Import lemmas.
Import Qz17a Qz319 Qzb4 Qz162 Qz11b Qz12e Qz13c Qz9c.
Local Opaque evaluate.
Import Qz2bc Qz31a Qz318 Qz323 Qz2bb Qz325 Qz326 Qzc7 Qz96 Qzd9.
Import alignment.
Import Qz327 Qz13b Qzd5.
Import Qz298 Qz2f0 Qzfc Qz286 Qz76 Qzc Qz10 Qzf8 Qzc4 Qz27f Qzfa Qz180.
Import Qz328.
Definition pairing_check:=function_body guestFn_bn254_pairing_check.
Definition pair_body:=match first_while pairing_check with Some(While _ p)=>p|_=>panLang.Skip end.
Definition pair_guard:=Cmp asm.Lower (Var Local(strlit "i")) (Var Local(strlit "n_pairs")):exp 64.
Definition pair_loop:=While pair_guard pair_body.




Abbreviation iteration_quote:=(normal_quote(normal_lookup scalar_table) pair_body).
Import Qz24e Qz31f Qz324.
Definition pair_iteration_cost:=1309720288254072318578631282303176487215519498.
Definition pair_driver_mark (p:prog 64):=match p with Seq(While _ _) _=>true|_=>false end.
Definition pair_driver:=match normal_tail pair_driver_mark (strlit "n_pairs") pairing_check with Some p=>p|None=>panLang.Skip end.
Definition pair_finish:=match pair_driver with Seq _ q=>q|_=>panLang.Skip end.






Abbreviation prefix_quote:=(normal_quote(normal_lookup scalar_table)(before_mark pair_driver_mark pairing_check)).
Abbreviation finish_quote:=(normal_quote(normal_lookup(inverse_table Qz2f0.inverse_cost))pair_finish).
Import Qz104 Qzf7.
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
End Qz32a.

Module Qz32b.
Import Base.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzd Qzf Qzb Qz8a Qzb1 Qz17d Qz162 Qz17b Qz17c Qz17e Qz17f.
Open Scope N_scope.
Import Ast.
Import Qz212 Qz1d0 Qz18c Qz218 Qz18b Qz116 Qz106.
Import Qz21a Qz213 Qzf6 Qzeb Qz6f Qz1e.
Import Qz1d1 Qz8a Qz2ea.
Import extra.
Import Qz2eb Qz8e Qz102 Qz105.
Import Qz2ec Qz217 Qz18c Qz213 Qz218 Qz17a Qz16e Qz13c Qz159 Qz173.
Import Qz2f1 Qz163 Qza2 Qz8b Qz16a Qz16f Qz133 Qz16d Qz135 Qz147 Qzb4 Qz172.
Import lemmas.
Import Qz17a Qz319 Qzb4 Qz162 Qz11b Qz12e Qz13c Qz9c.
Local Opaque evaluate.
Import Qz2bc Qz31a Qz318 Qz323 Qz2bb Qz325 Qz326 Qzc7 Qz96 Qzd9.
Import alignment.
Import Qz327 Qz13b Qzd5.
Import Qz298 Qz2f0 Qzfc Qz286 Qz76 Qzc Qz10 Qzf8 Qzc4 Qz27f Qzfa Qz180.
Import Qz32a Qz328 Qz284 Qz297 Qz285.
Definition paid_pair_table:=(inverse_table Qz2f0.inverse_cost) |+ (strlit "bn254_pairing_check",paid_check_cost).
Definition paid_pre_table:=add_counted_call paid_pair_table (strlit "pre_alt_bn128_pairing_check").
Abbreviation paid_dispatch_quote:=(import_quote modexp_table paid_pre_table (strlit "pre_alt_bn128_pairing_check") pre_body).
Import Qz329 Qzaf.
Definition paid_dispatch_cost:=39809379277935734712148267198675288452418250709401114605982490.










Local Opaque normal_lookup guest_table paid_check_cost paid_pair_table paid_pre_table paid_dispatch_cost.


Import Qz2c3 Qz233 Qz2c2.
Import GasLimit.
End Qz32b.

Module Qz32c.
Import Base.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1d1 Qz1d0 Qz328 Qz329 Qz32b Qzc4 Qzf Qzb Qz1e Qz18b.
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

Import Qz1e3 Qzfa.
End Qz32c.

Module Qz32d.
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
Import string.
Import mlstring.
Import Qzf Qzd Qza.
Import Ast.

Import Qz17 Qz11 Qz12 Qz14 Qz13 Qz75 Qz16.
Import Qz8f Qz2ee Qzb1 Qz90 Qz22 Qz8a Qz99.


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

Import Qz137.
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

Import Qz6f Qzeb Qzf7 Qz1e0.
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

Import Qz10b Qz10a Qz119 Qz145 Qz104 Qzfc Qzf6.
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
End Qz32d.

Module Qz32e.
Import Base.
Import words.
Import lemmas.
Import Qz11b.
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
End Qz32e.

Module Qz32f.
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
Import Qz32d Qz32e Qzd Qzb Qz17 Qz12e Qzb1 Qzf Qz11b Qz2ee.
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
intros Q I Bits;cbn [q_update eval Qz2ee.local_arg Qz11.local_arg extra.OPT_MMAP];rewrite Q,I.
assert(Lt:(dimindex 64<=?w2n i)=false) by (apply N.leb_gt;exact Bits).
cbn [ValWord wordLang.word_sh];unfold wordLang.word_sh;rewrite Lt,Bool.andb_false_r.
change (Some(ValWord(word_or q (word_or (word_lsl(n2w 1)(w2n i))(n2w 0))))=Some(ValWord(n2w(N.lor(w2n q)(2^w2n i))))).
rewrite or_zero_64,word_lsl_n2w;change(dimindex 64-1) with 63;destruct(N.ltb_spec 63 (w2n i));[lia|].
unfold word_or;rewrite w2n_n2w,N.mul_1_l,N.mod_small;[reflexivity|change(2^w2n i<2^64);apply N.pow_lt_mono_r;lia].
Qed.
End Qz32f.

Module Qz330.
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
Import Qz32d Qz32e Qzd Qzb Qz17 Qz12e Qzb1 Qzf Qz11b Qz2ee.
Open Scope N_scope.

Import Qz32f Qz22 Qz8a.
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
rewrite evaluate_eqn in Branch;cbn [reduce_remainder evaluate_body eval Qz2ee.local_arg] in Branch;rewrite Zr,Zb in Branch.
cbn [ValWord word_cmp] in Branch.
rewrite word_lo_w2n in Branch;change(w2n(n2w 192:word 64)) with 192 in Branch.
rewrite w2n_n2w,N.mod_small in Branch by exact Fit.
destruct (v<?192) eqn:Less;try rewrite Less in Step.
- change(evaluate(panLang.Skip,z)=(None,t)) in Branch;rewrite evaluate_eqn in Branch;cbn [evaluate_body] in Branch;injection Branch as <-.
exists jw,q,(n2w v);repeat split;try (unfold z,u;slots);try exact J.
rewrite w2n_n2w,N.mod_small by exact Fit;exact Step.
- destruct(seq_done _ _ _ _ Branch) as (y & Sub & Write).
destruct(assignment_state _ _ _ _ Sub) as (rv & V & ->).
cbn [eval Qz2ee.local_arg extra.OPT_MMAP] in V;rewrite Zr,Zb in V;injection V as <-.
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
End Qz330.

Module Qz331.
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
Import Qz32d Qz32e Qzd Qzb Qz17 Qz12e Qzb1 Qzf Qz11b Qz2ee.
Open Scope N_scope.

Import Qz32f Qz22 Qz8a.
Import Qz330 Qz137 Qz99.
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
End Qz331.

Module Qz332.
Import Base.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1d1 Qz1d0 Qz328 Qz329 Qz32b Qzc4 Qzf Qzb Qz1e Qz18b.
Open Scope N_scope.

Import Qz331 Qz32e Qz32c Qzb Qzd Qz1e Qzfa Qz1e3.
Import extra.


Example udivmod_declaration:FLOOKUP guest_table(strlit "udivmod")=
Some([(strlit "a",One);(strlit "b",One)],(function_body guestFn_udivmod,Comb[One;One])).
Proof. vm_compute;reflexivity. Qed.
Local Opaque guest_table evaluate.
Import Qza1 Qza2.





















Lemma word_path_decl {F} mark target (u s:state 64 F) key sh e b w:
mark(Dec key sh e b)=false ->eval s e=Some(ValWord w) ->
caller_path mark target u (Dec key sh e b) s ->caller_path mark target u b (set_var key(ValWord w)s).
Proof. intros Off Val P;inversion P;subst;try congruence;match goal with H:eval s e=Some _ |- _=>rewrite Val in H;injection H as <- end;assumption. Qed.
Lemma path_binding_result {F} mark target (u s:state 64 F) key sh f args b:
mark(DecCall key sh f args b)=false ->caller_path mark target u (DecCall key sh f args b) s ->
exists pc ls rt v mid,entry_call s f args pc ls rt /\evaluate(pc,set_locals ls(dec_clock s))=(Some(panSem.Return v),mid) /\
caller_path mark target u b (set_var key v (set_locals(locals s)mid)).
Proof. intros Off P;inversion P;subst;try congruence;eauto 9. Qed.











Import Classical.
Import Qz2ef.
End Qz332.

Module Qz333.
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
Import Qz128 Qzc7.
Local Opaque evaluate.
Import Qza1 Qz15e Qz15c Qz15d Qzd9.
Import Qz167 Qz93.
Import Qz144 Qz125 Qz104.
Import Qz127.
Import Qzec Qz16 Qz169 Qz166 Qzfa Qz119.

Import Qz180.
Fixpoint selected_leaf idx p (plan:pre_plan p):option(mlstring*N):=
match plan with
|Last _=>None
|Arm i name tail rest=>if word_cmp Equal idx i then Some(name,5)
else option_map (fun '(f,n)=>(f,6+n)) (selected_leaf idx tail rest)
end.





Import Qz105 Qz18d.







Fixpoint route_max leaf fallback p (plan:pre_plan p):option N:=match plan with
|Last q=>fallback q
|Arm i name tail rest=>prefix_grade 5 (both_cost N.max (leaf name) (prefix_grade 1 (route_max leaf fallback tail rest)))
end.
End Qz333.

Module Qz334.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Qzeb Qzec Qz6f Qz16 Qzd Qzf Qz1e Qzf6 Qzf7.
Open Scope N_scope.

Import Qzaf Qz119 Qzfc.
Import Qz124.
Import Qz1d0.



Import Qz32c Qz329 Qz32b Qz2eb Qz24e Qz324 Qz32a Qz2f0 Qz18b Qz1d1 Qz116 Qz106.
Definition payment_prefix:=before_mark checker_binding pre_pair.


Import Qz328.
Definition payment_prefix_cost:=2360.
Definition post_check_cost:=2590459777903.
Example prefix_price:normal_quote(normal_lookup scalar_table) payment_prefix=Some payment_prefix_cost.
Proof. vm_compute;reflexivity. Qed.




Definition wrapper_cost:=payment_prefix_cost + statement_steps bind_result + paid_check_cost + post_check_cost - 1.









Import Qz298 Qz297 Qz285 Qz284 Qz325 Qz180.
Import Ast.








Local Opaque pre_body wrapper_cost modexp_table normal_lookup guest_table paid_dispatch_cost.






Import Qz2c3 Qzfa Qz27f Qzb Qz2c2.



Import Qz332.







Import Qz190 Qz136 Qz129 Qz1da Qz12c Qzc4 MessageFields.
Import Classical.







Import Qz333.
End Qz334.

Module Qz335.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qzf Qzd Qzb Qzc4 Qz12c Qza1 Qz1e Qz329 Qz328 Qzc7 Qz1d1 Qz32c Qzd9 Qz166 Qz99 Qz1d0 Qz165.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Lemma loaded_address {F} (s:state 64 F) e addr v:
eval s e=Some(ValWord addr) ->eval s (panLang.Load One e)=Some v ->memaddrs s addr.
Proof.
intros A V;cbn [eval] in V;rewrite A in V;cbn [ValWord mem_load mem_load_f is_wf_shape] in V.
destruct(classical_dec _) as [D|];[exact D|discriminate].
Qed.




Import Qz334 Qz332 Qz190 Qz2ef.



Definition frame_values {F} (s:state 64 F):=exists ev msg n gas,
FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) /\gas_cell s ev 112=panSem.Word msg /\
gas_cell s msg 96=panSem.Word n /\gas_cell s ev 64=panSem.Word gas /\w2n n<=2^32 /\w2n gas<=200000000.
End Qz335.

Module Qz336.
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
Import Qz313 Qz314 Qz1ee.
Import Qz315 Qz309.
Import Qz316 Qz15.
Import Qz317 Qza8 Qz12c Qz335.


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
End Qz336.

Module Qz337.
Import Base Classical.
Import panLang.
Import panSem panProps.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import Qz2e9 Qz1c4 Qzeb Qz6f Qzb Qzf.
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
End Qz337.

Module Qz338.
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
Import Qz25c Qz25d.
Import Qz1e.
Import Qzaf Qz9b.
Import Parameters.
Import Qz1ee.
Import Qz259 Qz25e Qz25f.

Import Qz337.
Inductive mark_source:=local_mark (key:mlstring)|record_mark (key:mlstring)(offset:N).
Definition mark_arg a:exp 64:=match a with local_mark k=>Var Local k |record_mark k off=>panLang.Load One(increment k(n2w off)) end.
Definition saved_mark {F} (s:state 64 F) a (w:word 64):=match a with
|local_mark k=>has_word s k w
|record_mark k off=>exists base,has_word s k base /\memory s(base+n2w off)%w=panSem.Word w end.
End Qz338.

Module Qz339.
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
Import Qz313 Qz314 Qz1ee.
Import Qz315 Qz309.
Import Qz316 Qz15.
Import Qz336 Qz337 Qz338.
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
End Qz339.

Module Qz33a.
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
Local Opaque guestAst.


Local Opaque guest_table evaluate.
Section Pairs.
Context {F:Type} (start:state 64 F).
Let root:=Qz15.entry_call.






End Pairs.
End Qz33a.

Module Qz33b.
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
Import Qz33a Qz25e Qz12c.
Lemma read_pair_before {F} tag (s t:state 64 F):locals t=locals s ->memory t=memory s ->memaddrs t=memaddrs s ->
structs t=structs s ->eval t(frame_operand tag)=eval s(frame_operand tag).
Proof. intros L M D S;destruct tag;cbn [frame_operand eval lookup_kvar OPT_MMAP];rewrite L,?M,?D,?S;reflexivity. Qed.
Definition pair_words {F} tag (s:state 64 F) scratch frame:Prop:=match tag with
|system_pair=>has_word s(strlit "system_mark")scratch /\exists p,has_word s(strlit "out")p /\gas_cell s p 88=panSem.Word frame
|transaction_pair=>has_word s(strlit "tx_frame_mark")scratch /\exists p,has_word s(strlit "out")p /\gas_cell s p 88=panSem.Word frame
|continuation_pair=>has_word s(strlit "child_mark")scratch /\has_word s(strlit "child_mem_mark")frame
|child_pair=>exists p,has_word s(strlit "child")p /\gas_cell s p 208=panSem.Word scratch /\gas_cell s p 224=panSem.Word frame end.
Lemma frame_operand_cell {F} (s:state 64 F) k off w:
eval s(panLang.Load One(Op Add[Var Local k;panLang.Const(n2w off)]))=Some(ValWord w) ->
exists p,has_word s k p /\gas_cell s p off=panSem.Word w.
Proof.
intro E;destruct(loaded_value_address _ _ _ E) as (addr & A & _ & Cell).
destruct(Qza8.addition_inputs s _ _ _ A) as (p & delta & P & D & Sum).
change(Some(ValWord(n2w off))=Some(ValWord delta)) in D;injection D as <-;injection Sum as ->.
exists p;exact(conj P Cell).
Qed.
Lemma pair_at_input {F} tag (s:state 64 F) scratch frame:
eval s(scratch_operand tag)=Some(ValWord scratch) ->eval s(frame_operand tag)=Some(ValWord frame) ->pair_words tag s scratch frame.
Proof.
destruct tag;intros S Fm.
- split;[exact S|exact(frame_operand_cell s _ _ _ Fm)].
- split;[exact S|exact(frame_operand_cell s _ _ _ Fm)].
- exact(conj S Fm).
- destruct(frame_operand_cell s _ _ _ S) as (p & P & S0);destruct(frame_operand_cell s _ _ _ Fm) as (q & Q & F0).
unfold has_word in P,Q;rewrite P in Q;injection Q as <-;exists p;auto.
Qed.
Local Opaque guest_table guestAst evaluate.
End Qz33b.

Module Qz33c.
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
Definition first_key:=strlit "child_mark".
Definition second_key:=strlit "child_mem_mark".
Definition rec_field i:=panLang.Load One(Op Add[Var Local(strlit "rec");panLang.Const(n2w i)]):exp 64.
Inductive phase:=unseen|first_read|pair_read.
Definition read_step (key:mlstring) sh e name offset:=match sh with One=>bool_decide(key=name) && operand_eq e(rec_field offset)|_=>false end.
Definition preserve_names k:=bool_decide(k<>first_key /\ k<>second_key).
Definition dec_phase phase k sh e:=if read_step k sh e first_key 48 then first_read else match phase with
|first_read=>if read_step k sh e second_key 56 then pair_read else unseen
|pair_read=>if preserve_names k then pair_read else unseen|unseen=>unseen end.
Definition seq_phase phase p:=match phase with pair_read=>if frame_slot first_key p && frame_slot second_key p then pair_read else unseen|_=>unseen end.
Definition legal phase f (args:list(exp 64)):=match args with [Var Local k]=>
if bool_decide(f=strlit "scratch_release" /\k=first_key) then match phase with pair_read=>true|_=>false end else true|_=>true end.
Fixpoint checked phase(p:prog 64):=match p with
|Dec k sh e q=>checked(dec_phase phase k sh e)q
|If _ a b=>checked unseen a &&checked unseen b
|Seq a b=>checked phase a &&checked(seq_phase phase a)b
|While _ q=>checked unseen q
|DecCall _ _ f args q=>legal phase f args &&checked unseen q
|panLang.Call(Some(_,Some(_,(_,q)))) f args=>legal phase f args &&checked unseen q
|panLang.Call _ f args=>legal phase f args
|_=>true end.
Definition check_entry (d:funname*(list(varname*shape)*(prog 64*shape))):=checked unseen(fst(snd(snd d))).
Example continuation_sources_checked:forallb check_entry(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Local Opaque guestAst.
Lemma check_callee {F} (s:state 64 F) f args b ls sh:code s=guest_table ->
Qz1d0.entry_call s f args b ls sh ->checked unseen b=true.
Proof.
intros C (vs & A & L & T);unfold lookup_code in L;rewrite C in L.
destruct(FLOOKUP guest_table f) as [[ps [q rt]]|] eqn:D;[|discriminate L];destruct(_ && _)%bool in L;[injection L as <- _ _|discriminate L].
change(FLOOKUP(FUPDATE_LIST FEMPTY(functions guestAst)) f=Some(ps,(q,rt))) in D.
rewrite FLOOKUP_FUPDATE_LIST in D;destruct(ALOOKUP _ _) as [value|] eqn:Found;[|discriminate D].
injection D as ->;apply ALOOKUP_In in Found;apply List.in_rev in Found;pose proof continuation_sources_checked as Check.
apply forallb_forall with(x:=(f,(ps,(q,rt)))) in Check;[exact Check|exact Found].
Qed.
Local Opaque guest_table evaluate.
Section Observed.
Context {F:Type} (start:state 64 F).
Let root:=Qz15.entry_call.
Definition observed phase(s:state 64 F):=match phase with
|unseen=>True
|first_read=>exists rec w,has_word s(strlit "rec")rec /\has_word s first_key w /\gas_cell s rec 48=panSem.Word w
|pair_read=>exists rec w v capture sh q,reached root start(Dec second_key sh(rec_field 56)q)capture /\
has_word capture(strlit "rec")rec /\gas_cell capture rec 48=panSem.Word w /\gas_cell capture rec 56=panSem.Word v /\clock s<=clock capture /\
has_word s first_key w /\has_word s second_key v end.
Lemma keep_pair (s u:state 64 F):clock u<=clock s ->
FLOOKUP(locals u)first_key=FLOOKUP(locals s)first_key ->FLOOKUP(locals u)second_key=FLOOKUP(locals s)second_key ->
observed pair_read s ->observed pair_read u.
Proof. intros Time A B (r & w & v & c & sh & q & R & K & X & Y & Earlier & W & V);exists r,w,v,c,sh,q;unfold has_word in *;rewrite A,B;repeat split;try assumption;lia. Qed.
Lemma read_step_ok k sh e name off:read_step k sh e name off=true ->k=name /\sh=One /\e=rec_field off.
Proof. destruct sh;try discriminate;intros H;apply andb_true_iff in H as (K & E);apply bool_decide_spec in K;apply operand_identical in E;auto. Qed.
Lemma on_decl mode k sh e q (s:state 64 F) v:reached root start(Dec k sh e q)s ->eval s e=Some v ->sh=shape_of v ->
observed mode s ->observed(dec_phase mode k sh e)(set_var k v s).
Proof.
intros R V Sh Old;unfold dec_phase;destruct(read_step k sh e first_key 48) eqn:A.
- destruct(read_step_ok _ _ _ _ _ A) as (-> & -> & ->);destruct(shaped_one v(eq_sym Sh)) as (w & ->).
destruct(frame_operand_cell _ _ _ _ V) as (rec & K & Cell);exists rec,w;unfold has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto.
- destruct mode;[exact I| |].
+ destruct(read_step k sh e second_key 56) eqn:B;[|exact I];destruct(read_step_ok _ _ _ _ _ B) as (-> & -> & ->).
destruct(shaped_one v(eq_sym Sh)) as (w & ->);destruct(frame_operand_cell _ _ _ _ V) as (rec & K & Cell).
destruct Old as (r & sm & K2 & M & S);unfold has_word in K2;rewrite K in K2;injection K2 as <-.
exists rec,sm,w,s,One,q;unfold has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;repeat split;try assumption;reflexivity.
+ destruct(preserve_names k) eqn:N;[unfold preserve_names in N;apply bool_decide_spec in N|exact I].
apply(keep_pair s _);try exact Old;try apply N.le_refl;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);intuition congruence.
Qed.
Theorem reached_phase p s:code start=guest_table ->reached root start p s ->exists phase,checked phase p=true /\observed phase s.
Proof.
intros C Site;induction Site.
- exists unseen;split;reflexivity.
- destruct IHSite as (mode & Q & Seen);pose proof(path_code _ _ C _ _ Site) as Code;destruct H;cbn [checked] in Q.
+ exists(dec_phase mode x sh e);split;[exact Q|eapply on_decl;eassumption].
+ exists mode;apply andb_true_iff in Q;tauto.
+ exists(seq_phase mode p);apply andb_true_iff in Q;split;[tauto|].
destruct mode;try exact I;unfold seq_phase;destruct(_ && _)%bool eqn:Keep;[apply andb_true_iff in Keep as (K & Fm)|exact I].
apply(keep_pair s u);[exact(evaluate_clock _ _ _ _ H)|exact(frame_slot_sound _ _ K _ _ _ H I)|exact(frame_slot_sound _ _ Fm _ _ _ H I)|exact Seen].
+ exists unseen;apply andb_true_iff in Q;destruct(negb _);split;try tauto;exact I.
+ exists unseen;exact(conj(check_callee s _ _ _ _ _ Code H)I).
+ exists unseen;exact(conj(check_callee s _ _ _ _ _ Code H)I).
+ exists unseen;exact(conj Q I).
+ exists unseen;exact(conj Q I).
+ exists unseen;apply andb_true_iff in Q;split;[tauto|exact I].
+ exists unseen;apply andb_true_iff in Q;split;[tauto|exact I].
Qed.
End Observed.
Theorem continuation_pair_timed_snapshot {F} (start s:state 64 F) scratch frame:code start=guest_table ->
reached Qz15.entry_call start(release_call(strlit "scratch_release")(scratch_operand continuation_pair))s ->
pair_words continuation_pair s scratch frame ->
exists rec capture sh q,reached Qz15.entry_call start(Dec second_key sh(rec_field 56)q)capture /\
clock s<=clock capture /\has_word capture(strlit "rec")rec /\gas_cell capture rec 48=panSem.Word scratch /\gas_cell capture rec 56=panSem.Word frame.
Proof.
intros C Site (M & Fm);destruct(reached_phase start _ s C Site) as (phase & Q & Ob);destruct phase;try discriminate Q.
destruct Ob as (rec & a & b & u & sh & q & At & K & X & Y & Time & Ma & Fb);unfold has_word in M,Fm,Ma,Fb.
change(FLOOKUP(locals s)first_key=Some(ValWord scratch)) in M;change(FLOOKUP(locals s)second_key=Some(ValWord frame)) in Fm.
rewrite M in Ma;injection Ma as <-;rewrite Fm in Fb;injection Fb as <-;exists rec,u,sh,q;auto 7.
Qed.
End Qz33c.

Module Qz33d.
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
Definition finish_body:=function_body guestFn_finish_child.
Inductive phase:=unseen|finish_entry|record_bound.
Definition initial_phase f:=if bool_decide(f=strlit "finish_child") then finish_entry else unseen.
Definition rec_decl k sh(e:exp 64):=match sh,e with One,Var Global g=>bool_decide(k=strlit "rec" /\g=strlit "cur_cont")|_,_=>false end.
Definition advance phase k sh e:=match phase with
|finish_entry=>if rec_decl k sh e then record_bound else unseen
|record_bound=>if bool_decide(k<>strlit "rec") then record_bound else unseen|unseen=>unseen end.
Definition inspected k (_:shape) e:=read_step k One e second_key 56.
Fixpoint checked_at phase(p:prog 64):=match p with
|Dec k sh e q=>(if inspected k sh e then match phase with record_bound=>true|_=>false end else true) &&checked_at(advance phase k sh e)q
|Seq a b|If _ a b=>checked_at unseen a &&checked_at unseen b
|While _ q|DecCall _ _ _ _ q|panLang.Call(Some(_,Some(_,(_,q)))) _ _=>checked_at unseen q
|_=>true end.
Definition checked_fn(d:funname*(list(varname*shape)*(prog 64*shape))):=checked_at(initial_phase(fst d))(fst(snd(snd d))).
Example finish_only_source:forallb checked_fn(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Example finish_decl:FLOOKUP guest_table(strlit "finish_child")=Some([],(finish_body,One)).
Proof. vm_compute;reflexivity. Qed.
Local Opaque guestAst guest_table evaluate finish_body.
Lemma checked_table_member rows f ps b rt:
FLOOKUP(FUPDATE_LIST FEMPTY rows) f=Some(ps,(b,rt)) ->
forallb checked_fn rows=true ->checked_at(initial_phase f)b=true.
Proof.
intros D Check;rewrite FLOOKUP_FUPDATE_LIST in D;destruct(ALOOKUP _ _) as [value|] eqn:Found;[|discriminate D].
injection D as ->;apply ALOOKUP_In in Found;apply List.in_rev in Found;exact((proj1(forallb_forall _ _)) Check _ Found).
Qed.
Local Transparent guest_table.
Lemma callee_checked {F} (s:state 64 F) f args b ls sh:code s=guest_table ->
Qz1d0.entry_call s f args b ls sh ->checked_at(initial_phase f)b=true.
Proof.
intros C (vs & A & L & T);unfold lookup_code in L;rewrite C in L;destruct(FLOOKUP guest_table f) as [[ps [q rt]]|] eqn:D;[|discriminate L].
destruct(_ && _)%bool in L;[injection L as <- _ _|discriminate L].
exact(checked_table_member (functions guestAst) f ps q rt D finish_only_source).
Qed.
Local Opaque guest_table.
Section Reach.
Context {F:Type} (start:state 64 F).
Let root:=Qz15.entry_call.
Definition observed phase(s:state 64 F):=match phase with
|unseen=>True
|finish_entry=>reached root start finish_body s
|record_bound=>exists entry rec,reached root start finish_body entry /\memory s=memory entry /\clock s=clock entry /\FLOOKUP(globals entry)(strlit "cur_cont")=Some(ValWord rec) /\has_word s(strlit "rec")rec end.
Lemma callee_observation (s:state 64 F) f args b ls sh:code s=guest_table ->Qz1d0.entry_call s f args b ls sh ->
reached root start b(set_locals ls(dec_clock s)) ->observed(initial_phase f)(set_locals ls(dec_clock s)).
Proof.
intros C (vs & _ & L & _) Site;unfold initial_phase;destruct(bool_decide _) eqn:Is;[apply bool_decide_spec in Is;subst f|exact I].
pose proof(mapped_body _ _ _ _ _ _ _ _ _ C finish_decl L) as ->;exact Site.
Qed.
Lemma rec_declaration k sh e:rec_decl k sh e=true ->k=strlit "rec" /\sh=One /\e=Var Global(strlit "cur_cont").
Proof. unfold rec_decl;repeat match goal with |- context[match ?x with _=>_ end]=>destruct x;try discriminate end;intro H;apply bool_decide_spec in H;intuition congruence. Qed.
Lemma advance_ok phase k sh e (s:state 64 F) v:eval s e=Some v ->sh=shape_of v ->observed phase s ->observed(advance phase k sh e)(set_var k v s).
Proof.
intros V Sh Old;destruct phase;[exact I| |].
- cbn [advance];destruct(rec_decl k sh e) eqn:R;[|exact I];destruct(rec_declaration _ _ _ R) as (-> & -> & ->);destruct(shaped_one v(eq_sym Sh)) as (w & ->).
exists s,w;split;[exact Old|split;[reflexivity|split;[reflexivity|split;[exact V|]]]];unfold has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
- cbn [advance];destruct(bool_decide _) eqn:K;[apply bool_decide_spec in K|exact I];destruct Old as (entry & rec & At & Mem & Time & Cur & W).
exists entry,rec;split;[exact At|split;[exact Mem|split;[exact Time|split;[exact Cur|]]]];unfold has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence || exact W.
Qed.
Theorem reached_phase p s:code start=guest_table ->reached root start p s ->exists phase,checked_at phase p=true /\observed phase s.
Proof.
intros C Site;induction Site.
- exists unseen;split;reflexivity.
- destruct IHSite as (mode & Q & Obs);pose proof(path_code _ _ C _ _ Site) as Code;pose proof(reached_child _ _ _ _ _ _ Site H) as At;destruct H;cbn [checked_at] in Q.
+ exists(advance mode x sh e);apply andb_true_iff in Q;split;[tauto|eapply advance_ok;eassumption].
+ exists unseen;apply andb_true_iff in Q;split;[tauto|exact I].
+ exists unseen;apply andb_true_iff in Q;split;[tauto|exact I].
+ exists unseen;apply andb_true_iff in Q;destruct(negb _);split;try tauto;exact I.
+ exists(initial_phase f);exact(conj(callee_checked _ _ _ _ _ _ Code H)(callee_observation _ _ _ _ _ _ Code H At)).
+ exists(initial_phase f);exact(conj(callee_checked _ _ _ _ _ _ Code H)(callee_observation _ _ _ _ _ _ Code H At)).
+ exists unseen;exact(conj Q I).
+ exists unseen;exact(conj Q I).
+ exists unseen;exact(conj Q I).
+ exists unseen;exact(conj Q I).
Qed.
End Reach.
Theorem finish_entry_at_read {F} (start capture:state 64 F) rec sh q:
code start=guest_table ->reached Qz15.entry_call start (Dec second_key sh(rec_field 56)q)capture ->
has_word capture(strlit "rec")rec ->exists entry,reached Qz15.entry_call start finish_body entry /\
clock capture=clock entry /\FLOOKUP(globals entry)(strlit "cur_cont")=Some(ValWord rec) /\memory capture=memory entry.
Proof.
intros C At K;destruct(reached_phase start _ _ C At) as (mode & Q & Obs);cbn [checked_at] in Q;apply andb_true_iff in Q as (OK & _).
destruct mode;try discriminate OK;destruct Obs as (entry & r & R & Mem & Time & Cur & W).
unfold has_word in W,K;rewrite K in W;injection W as <-;exists entry;auto.
Qed.
Theorem finish_entry_timed_pair {F} (start s:state 64 F) scratch frame:code start=guest_table ->
reached Qz15.entry_call start(release_call(strlit "scratch_release")(scratch_operand continuation_pair))s ->
pair_words continuation_pair s scratch frame ->
exists entry rec,reached Qz15.entry_call start finish_body entry /\clock s<=clock entry /\FLOOKUP(globals entry)(strlit "cur_cont")=Some(ValWord rec) /\
gas_cell entry rec 48=panSem.Word scratch /\gas_cell entry rec 56=panSem.Word frame.
Proof.
intros C Site Values;destruct(continuation_pair_timed_snapshot _ _ _ _ C Site Values) as (rec & cap & sh & q & At & Before & K & X & Y).
destruct(finish_entry_at_read _ _ _ _ _ C At K) as (entry & R & Time & Cur & Mem).
exists entry,rec;split;[exact R|split;[lia|split;[exact Cur|unfold gas_cell in *;rewrite <-Mem;auto]]].
Qed.
End Qz33d.

Module Qz33e.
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
Definition finish_header(p:prog 64):=match p with Dec k sh e _=>rec_decl k sh e|_=>false end.
Definition outside_finish f:=negb(bool_decide(f=strlit "finish_child")).
Definition outside_driver:=excludes_site finish_header outside_finish.
Definition driver_body:=function_body guestFn_run_frames.








Local Opaque guestAst.
End Qz33e.

Module Qz33f.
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
Definition frame_driver_header(p:prog 64):=match p with
|Dec k _ _ (Seq (While _ (Dec d _ _ _)) _)=>bool_decide(k=strlit "go") &&bool_decide(d=strlit "done")
|_=>false end.
Definition driver_named(f:funname):=bool_decide(f=strlit "run_frames").
Definition invokes_driver(p:prog 64):=match p with Call _ f _|DecCall _ _ f _ _=>driver_named f|_=>false end.
Definition discard_named(f:funname)(p:prog 64):=match p with Call (Some(None,None)) name []=>bool_decide(name=f)|_=>false end.
Definition returns_child(p:prog 64):=match p with panLang.Return(Var Local k)=>bool_decide(k=strlit "child")|_=>false end.
Definition at_driver_tail(p:prog 64):=match p with Seq a b=>discard_named(strlit "run_frames")a &&returns_child b|_=>false end.
Definition at_start_tail(p:prog 64):=match p with Seq a b=>discard_named(strlit "frame_start")a &&at_driver_tail b|_=>false end.
Definition no_origin {A:Type}(_:A):=false.
Definition origins_checked mark parent call:=
forallb(declaration_origin mark call)(functions guestAst)=true /\
forallb(excluded_entry(disallowed_parent mark parent)(fun _=>true))(functions guestAst)=true.
Example driver_origins_checked:origins_checked frame_driver_header no_origin driver_named /\
origins_checked invokes_driver at_driver_tail no_origin /\ origins_checked at_driver_tail at_start_tail no_origin.
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma discard_named_exact f p:discard_named f p=true ->p=Call(Some(None,None))f[].
Proof.
unfold discard_named;repeat match goal with |-context[match ?x with _=>_ end]=>destruct x;try discriminate end.
intro B;apply bool_decide_spec in B;subst;reflexivity.
Qed.
Lemma returns_child_exact p:returns_child p=true ->p=panLang.Return(Var Local(strlit "child")).
Proof.
unfold returns_child;repeat match goal with |-context[match ?x with _=>_ end]=>destruct x;try discriminate end.
intro B;apply bool_decide_spec in B;subst;reflexivity.
Qed.
Lemma driver_tail_exact p:at_driver_tail p=true ->p=driver_tail.
Proof. destruct p;try discriminate;cbn [at_driver_tail];rewrite andb_true_iff;intros(A & B);rewrite(discard_named_exact _ _ A),(returns_child_exact _ B);reflexivity. Qed.
Lemma start_tail_exact p:at_start_tail p=true ->p=process_launch_tail.
Proof. destruct p;try discriminate;cbn [at_start_tail];rewrite andb_true_iff;intros(A & B);rewrite(discard_named_exact _ _ A),(driver_tail_exact _ B);reflexivity. Qed.
Local Opaque guestAst guest_table evaluate.
End Qz33f.
