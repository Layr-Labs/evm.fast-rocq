From Candidate Require Import ProofBatch0000 ProofBatch0004 ProofBatch0005 ProofBatch0007 ProofBatch0001 ProofBatch0003 ProofBatch0006.
From Galette Require Base Classical.
From Galette.HOL.src.n_bit Require words alignment byte.
From Galette.HOL.src.n_bit.words Require lemmas.
From Galette.HOL.src.finite_maps Require finite_map.
From Galette.HOL.src.string Require string.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.cakeml.pancake Require panLang.
From Galette.cakeml.pancake.semantics Require panSem panProps.
From InitE.Guest Require Ast ByteCodec HostMemory GasLimit.
From Galette.cakeml.compiler.encoders.asm Require asm.
From Stdlib Require List.
From InitE.InitE Require SourceSemantics Parameters.
From Galette.HOL.src.list.src.list Require extra.
From Galette.cakeml.compiler.backend.proofs Require stack_removeProof.
From Galette.HOL.src.list.src Require list rich_list.
From Galette.cakeml.semantics.ffi Require ffi.
From Galette.HOL.src.coretypes Require option.
From Galette.cakeml.semantics Require ast.
From InitE.Baseline Require BitmapImageFacts SourceMemoryInstallation.

Module QjL.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import QN QU QgW.
Open Scope N_scope.
Import Qag Qce QT.
Import Ast.
Import Qhl.
Import Qk5 QaB QaM QaZ QT.
Definition inactive {F} key (s:state 64 F) := has_word s key (n2w 0).
Definition halt_or_spend {F} key (s t:state 64 F) := inactive key t \/ scratch_credit (globals t)<scratch_credit (globals s).
Definition progress_check {F} key p := forall (s t:state 64 F), code s=guest_table -> inactive key s ->
evaluate(p,s)=(None,t) -> halt_or_spend key s t.

Definition plain_step allow key p := globals_check allow p && QaM.framed key p.
Definition scratch_args (args:list (exp 64)) := match args with [Const w]=>8<=?w2n w|_=>false end.
Fixpoint progress_after_reset allow key (p:prog 64) := match p with
| Seq a b=>plain_step allow key a && progress_after_reset allow key b
| If _ a b=>progress_after_reset allow key a && progress_after_reset allow key b
| Dec name _ _ b=>bool_decide(name<>key) && progress_after_reset allow key b
| DecCall name _ f args b=>if bool_decide(f=strlit "scratch_alloc") then
scratch_args args && globals_check allow b
else bool_decide(name<>key) && allow f && progress_after_reset allow key b
| _=>QaM.framed key p end.

Lemma local_binding_inactive {F} key name v (s u:state 64 F) : name<>key -> inactive key s ->
inactive key (set_var name v (set_locals (locals s) u)).
Proof. intros D I;unfold inactive,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;
destruct (decide _);congruence || exact I. Qed.
Lemma leave_inactive {F} key name (s z:state 64 F) : name<>key -> inactive key z -> inactive key (leave_local s z name).
Proof. intros D I;unfold inactive,has_word,leave_local;cbn [set_locals locals];rewrite FLOOKUP_pan_res_var_thm;
destruct (decide _);congruence || exact I. Qed.
Lemma plain_step_normal {F} allow key p : @global_env F allow -> plain_step allow key p=true ->
forall (s t:state 64 F), code s=guest_table -> inactive key s -> evaluate(p,s)=(None,t) ->
inactive key t /\ globals t=globals s.
Proof.
intros Env C s t Code Old E;apply Bool.andb_true_iff in C as [G Fr];split;
[unfold inactive,has_word;rewrite (framed_sound key p Fr s t None E Logic.I);exact Old|
exact (globals_check_sound _ Env _ G s t _ Code E)].
Qed.
Lemma scratch_args_sound {F} args (s:state 64 F) vs : scratch_args args=true ->
extra.OPT_MMAP (eval s) args=Some vs -> exists bytes,vs=[ValWord bytes] /\ 8<=w2n bytes.
Proof.
destruct args as [|e [|e2 es]];try discriminate;destruct e;try discriminate;
cbn [scratch_args extra.OPT_MMAP eval];intros Size [= <-];exists w;split;[reflexivity|apply N.leb_le,Size].
Qed.
Local Opaque guest_table evaluate.
Theorem progress_after_reset_sound {F} allow key : @global_env F allow ->
forall p,progress_after_reset allow key p=true -> @progress_check F key p.
Proof.
intros Env p;induction p;cbn [progress_after_reset];
try solve [intros C s t Code I E;left;unfold inactive,has_word;rewrite (framed_sound key _ C s t None E Logic.I);exact I].
- intros C st t Code I E;apply Bool.andb_true_iff in C as [D C];apply bool_decide_spec in D.
destruct (normal_decl _ _ _ _ _ _ E) as (v & u & _ & B & ->).
destruct (IHp C (set_var m v st) u Code (local_binding_inactive _ _ _ st st D I) B) as [H|H];
[left;apply leave_inactive;assumption|right;exact H].
- intros C st t Code I E;apply Bool.andb_true_iff in C as [Ca Cb];destruct (seq_done _ _ _ _ E) as (u & A & B).
destruct (plain_step_normal _ _ _ Env Ca _ _ Code I A) as [Old G];destruct (IHp2 Cb u t (eq_trans (evaluate_code_invariant _ _ _ _ A) Code) Old B) as [H|H];
[left;exact H|right;rewrite <-G;exact H].
- intros C st t Code I E;apply Bool.andb_true_iff in C as [Ca Cb];rewrite evaluate_eqn in E;cbn [evaluate_body] in E;
destruct (eval st e) as [[[w]| | ]|];try discriminate E;destruct (negb _);[apply (IHp1 Ca st t Code I E)|apply (IHp2 Cb st t Code I E)].
- intros C st t Code I E;destruct (normal_bind _ _ _ _ _ _ _ E) as (vs & pc & ls & rt & v & u & z & Args & L & Run & B & ->);rewrite Code in L.
pose proof (eq_trans (evaluate_code_invariant _ _ _ _ Run) Code) as Cu.
destruct (bool_decide _) eqn:Alloc.
+ apply bool_decide_spec in Alloc;subst;apply Bool.andb_true_iff in C as [Size G];
destruct (scratch_args_sound _ _ _ Size Args) as (w & -> & W).
right;change (scratch_credit (globals z)<scratch_credit (globals st)).
rewrite (globals_check_sound _ Env _ G (set_var m v (set_locals (locals st) u)) _ _ Cu B).
exact (scratch_call_spends _ _ _ _ (dec_clock st) _ _ Code W L Run).
+ repeat rewrite Bool.andb_true_iff in C;destruct C as [[D Safe] Tail];apply bool_decide_spec in D.
pose proof (Env _ Safe _ _ _ _ L (set_locals ls (dec_clock st)) _ _ Code Run) as G.
match type of B with evaluate(_,?entry)=_=>destruct (IHp Tail entry z Cu (local_binding_inactive _ _ _ st u D I) B) as [H|H] end.
* left;apply leave_inactive;assumption.
* right;change (scratch_credit (globals z)<scratch_credit (globals st));change (scratch_credit (globals z)<scratch_credit (globals u)) in H;rewrite G in H;exact H.
Qed.
End QjL.

Module Qmc.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import QN QU QgW.
Open Scope N_scope.
Import Qag Qce QT.
Import Ast.
Import Qhl.
Definition read_grant allow f := match FLOOKUP guest_table f with
| Some (_,(p,_))=>if read_only allow p then grant f allow else allow | None=>allow end.
Lemma read_grant_sound {F} allow f : @read_env F allow -> @read_env F (read_grant allow f).
Proof.
intro Env;unfold read_grant;destruct (FLOOKUP guest_table f) as [[args [p sh]]|] eqn:D;[|exact Env].
destruct (read_only allow p) eqn:Check;[|exact Env];apply grant_sound;[exact Env|eapply read_only_entry;eassumption].
Qed.
Definition erase_read_env := fold_left read_grant (map strlit ["min";"mpt_fail";"memeq";"common_prefix_length"]) no_reads.
Import QbW.
Lemma erase_reads_sound {F} : @read_env F erase_read_env.
Proof. exact (fold_property read_grant (@read_env F) (@read_grant_sound F) _ _ (@no_reads_sound F)). Qed.
Definition erase_global_env := grant (strlit "node_invalidate") erase_read_env.
Lemma invalidate_entry : FLOOKUP guest_table (strlit "node_invalidate") =
Some ([(strlit "nd",One)],(function_body guestFn_node_invalidate,One)).
Proof. vm_compute;reflexivity. Qed.
Local Opaque guest_table evaluate.
Lemma erase_globals_sound {F} : @global_env F erase_global_env.
Proof.
intros f A;unfold erase_global_env,grant in A;destruct (decide _) as [Eq|D].
- subst f. intros vs pc ls sh L. unfold lookup_code in L. rewrite invalidate_entry in L.
destruct (_ && _)%bool;[injection L as <- <- <-|discriminate L].
assert (Empty:@global_env F (fun _=>false)) by (intros n Bad;discriminate Bad).
exact (globals_check_sound (fun _=>false) Empty (function_body guestFn_node_invalidate) eq_refl).
- intros vs pc ls sh L s t r C E;exact (f_equal snd
(erase_reads_sound f A _ _ _ _ L s t r C E)).
Qed.
End Qmc.

Module Qhi.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import QN QU QgW.
Open Scope N_scope.
Import Qag Qce QT.
Import Ast.
Import Qhl.
Import Qk5 QaB QaM QaZ QT.
Import QjL Qmc QgS Qjc QaFh.
Import asm.
Import panLang.
Definition erase_step := outer_step guestFn__mpt_delete_node_body.
Definition erase_tail := match erase_step with Seq _ p=>p | _=>panLang.Skip end.
Example erase_reset_site : erase_step=Seq (Assign Local (strlit "go") (Const(n2w 0))) erase_tail.
Proof. reflexivity. Qed.
Example erase_tail_progress : progress_after_reset erase_global_env (strlit "go") erase_tail=true.
Proof. vm_compute;reflexivity. Qed.
Lemma erase_step_effect {F} (s t:state 64 F) : code s=guest_table ->
evaluate(erase_step,s)=(None,t) -> halt_or_spend (strlit "go") s t.
Proof.
intros C E;rewrite erase_reset_site in E;destruct (seq_done _ _ _ _ E) as (u & Reset & Tail).
rewrite evaluate_eqn in Reset;cbn [evaluate_body eval] in Reset;destruct (is_valid_value _ _ _ _);[injection Reset as <-|discriminate Reset].
match type of Tail with evaluate(_,?st)=_=>refine (progress_after_reset_sound _ _ (@erase_globals_sound F)
erase_tail erase_tail_progress st t C _ Tail) end.
unfold inactive,has_word;cbn [set_kvar set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
Qed.
Definition erase_credit {F} (s:state 64 F) :=
if classical_dec (inactive (strlit "go") s) then 0 else scratch_credit (globals s).
Lemma unhandled_no_continue {F} dst f args (s t:state 64 F) : evaluate(panLang.Call (Some(dst,None)) f args,s)<>(Some panSem.Continue,t).
Proof.
intro E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E;destruct (extra.OPT_MMAP _ _);[|discriminate E];
destruct (lookup_code _ _ _) as [[pc [ls sh]]|];[|discriminate E];destruct (clock s=?0);[discriminate E|];
rewrite fix_clock_evaluate in E;destruct (evaluate(pc,_)) as [[exit|] u];[destruct exit|];try discriminate E;
destruct (negb _);[discriminate E|];destruct dst as [[k name]|];[destruct (is_valid_value _ _ _ _)|];discriminate E.
Qed.
Fixpoint no_continue_check (p:prog 64) := match p with
| Seq a b|If _ a b=>no_continue_check a && no_continue_check b
| Dec _ _ _ b|DecCall _ _ _ _ b=>no_continue_check b
| panLang.Call (Some(_,None)) _ _=>true
| _=>body_without_continue p end.
Lemma no_continue_checked {F} p : no_continue_check p=true -> forall (s t:state 64 F),evaluate(p,s)<>(Some panSem.Continue,t).
Proof.
induction p;cbn [no_continue_check];try apply without_continue_sound.
all:intros C st t E.
- rewrite evaluate_eqn in E;cbn [evaluate_body] in E;destruct (eval st e);[|discriminate];destruct (bool_decide _);[|discriminate];
destruct (evaluate(p,_)) as [r u] eqn:B;injection E as -> _;exact (IHp C _ _ B).
- apply Bool.andb_true_iff in C as [A B];rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite fix_clock_evaluate in E;
destruct (evaluate(p1,st)) as [[r|] u] eqn:L;[injection E as -> _;exact (IHp1 A _ _ L)|exact (IHp2 B _ _ E)].
- apply Bool.andb_true_iff in C as [A B];rewrite evaluate_eqn in E;cbn [evaluate_body] in E;destruct (eval st e) as [[[w]| | ]|];try discriminate E.
destruct (negb _);[exact (IHp1 A _ _ E)|exact (IHp2 B _ _ E)].
- destruct o as [[dst [h|]]|];try exact (without_continue_sound _ C _ _ E);exact (unhandled_no_continue _ _ _ _ _ E).
- rewrite evaluate_eqn in E;cbn [evaluate_body] in E;destruct (extra.OPT_MMAP _ _);[|discriminate];destruct (lookup_code _ _ _) as [[pc [ls sh]]|];[|discriminate].
destruct (clock st=?0);[discriminate|];rewrite fix_clock_evaluate in E.
destruct (evaluate(pc,_)) as [[exit|] u];[destruct exit|];try discriminate E.
destruct (_ && _)%bool;[|discriminate];destruct (evaluate(p,_)) as [o z] eqn:B;injection E as -> _;exact (IHp C _ _ B).
Qed.
Import QQ.
Lemma erase_credit_step {F} (s:state 64 F) v r t :
mapped s -> eval s descent_guard=Some(ValWord v) -> v<>n2w 0 -> 0<clock s ->
evaluate(erase_step,dec_clock s)=(r,t) -> r<>Some TimeOut ->
match r with None|Some panSem.Continue=>erase_credit t<erase_credit s | _=>0<erase_credit s end.
Proof.
intros M G NZ Pos Run Good.
assert (Active:~inactive (strlit "go") s).
{ intro Z;unfold inactive,has_word in Z;cbn [descent_guard run_guard eval] in G;rewrite Z in G;injection G as <-;apply NZ;reflexivity. }
assert (Credit:erase_credit s=scratch_credit(globals s)) by (unfold erase_credit;destruct (classical_dec _);[contradiction|reflexivity]).
pose proof (scratch_credit_range (globals s)) as Bound.
destruct r as [exit|];[destruct exit|];rewrite Credit;try lia.
+ exfalso;exact (no_continue_checked erase_step eq_refl _ _ Run).
+
destruct (erase_step_effect (dec_clock s) t (proj1 M) Run) as [Stop|Spent];
unfold erase_credit;destruct (classical_dec _);try contradiction;cbn [dec_clock set_clock globals] in Spent || idtac;lia.
Qed.
End Qhi.

Module QbKO.
Import Base.
Import panLang.
Import panSem.
Import Qa43 Qhv QaN.
Import List.
Import ListNotations.
Open Scope N_scope.

 
Section Walk.
Context {F:Type} (charge:prog 64->N) (p:prog 64) (frame:N->state 64 F)
(size terminal edge:N).
Local Definition at_index i fuel := set_clock fuel (frame i).
Variable advance : forall i fuel r t k, i<size ->
evaluate(p,at_index i fuel)=(r,t) -> r<>Some TimeOut ->
source_work charge p (at_index i fuel)=Some k ->
k<=terminal \/ exists j fuel' h, j<size /\ fuel'<fuel /\
evaluate(p,at_index j fuel')=(r,t) /\ source_work charge p (at_index j fuel')=Some h /\ k<=edge+h.

Theorem indexed_fine_work fuel i r t k : i<size ->
evaluate(p,at_index i fuel)=(r,t) -> r<>Some TimeOut ->
source_work charge p (at_index i fuel)=Some k -> k<=terminal+edge*size.
Proof.
intros small run good work.
assert (trace:forall f x h,x<size -> evaluate(p,at_index x f)=(r,t) ->
source_work charge p (at_index x f)=Some h -> exists path:list N,List.NoDup path /\
(forall y,List.In y path -> y<size /\ exists n,n<=f /\ evaluate(p,at_index y n)=(r,t)) /\
h<=terminal+edge*N.of_nat (List.length path)).
{ induction f as [f IH] using (well_founded_induction N.lt_wf_0).
intros x h fits E W. destruct (advance x f r t h fits E good W) as [stop|(y & f' & j & ys & lt & next & grade & spent)].
- exists [];split;[constructor|split;[intros a bad;inversion bad|cbn;lia]].
- destruct (IH f' lt y j ys next grade) as (path & unique & seen & cost).
exists (x::path);split.
+ constructor;[|exact unique]. intro twice. destruct (seen x twice) as [_ (n & nf & again)].
apply good. eapply (clock_cycle p (at_index x f) n r t);[cbn;lia|exact E|exact again].
+ split.
* intros a [<-|prev];[split;[exact fits|exists f;split;[lia|exact E]]|].
destruct (seen a prev) as [asize (n & nf & visit)];split;[exact asize|exists n;split;[lia|exact visit]].
* cbn [List.length];rewrite Nat2N.inj_succ;nia. }
destruct (trace fuel i k small run work) as (path & unique & seen & cost).
set (all:=List.map N.of_nat (List.seq 0 (N.to_nat size))).
assert (incl:List.incl path all).
{ intros j J;destruct (seen _ J) as [fit _];apply List.in_map_iff;exists (N.to_nat j);split;
[apply N2Nat.id|apply List.in_seq;lia]. }
pose proof (List.NoDup_incl_length unique incl) as limit.
unfold all in limit;rewrite List.length_map,List.length_seq in limit;nia.
Qed.
End Walk.

Import words.
Import panProps.
Import QbA QcE QQ QgH.
Theorem indexed_while_fine {F} charge g b (frame:N->state 64 F) size price :
@fine_budget F charge b price ->
(forall i,i<size -> mapped (frame i)) ->
(forall i f r u,i<size -> 0<f ->
evaluate(b,dec_clock (set_clock f (frame i)))=(r,u) -> repeats_loop r=true ->
(exists j,j<size /\ u=set_clock (clock u) (frame j)) \/ enters_loop g u=false) ->
forall i f r t k,i<size -> evaluate(While g b,set_clock f (frame i))=(r,t) ->
r<>Some TimeOut -> source_work charge (While g b) (set_clock f (frame i))=Some k ->
k<=charge (While g b)+(charge (While g b)+price)*(size+1).
Proof.
intros cost mapped_frame edge i f r t k fit run ok work.
set (guard:=charge (While g b)).
assert (bound:k<=guard+(guard+price)+(guard+price)*size).
{ eapply (indexed_fine_work charge (While g b) frame size (guard+(guard+price)) (guard+price));
[|exact fit|exact run|exact ok|exact work].
intros x fuel out st h small E good W;unfold at_index in *.
set (s:=set_clock fuel (frame x)) in *.
rewrite source_work_unfold in W;cbn [work_layer] in W;unfold enters_loop in W.
rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite fix_clock_evaluate in E.
destruct (eval s g) as [[[v]|xs|nm xs]|];try solve [left;injection W as <-;unfold guard;lia].
destruct (bool_decide (v=n2w 0));cbn [negb andb] in W,E;[left;injection W as <-;unfold guard;lia|].
destruct (clock s=?0) eqn:Z;[left;injection W as <-;unfold guard;lia|apply N.eqb_neq in Z].
cbn [andb negb] in W. destruct (evaluate(b,dec_clock s)) as [res u] eqn:B.
assert (nt:res<>Some TimeOut) by (intros ->;injection E as <- _;contradiction).
destruct (source_work_total charge b (dec_clock s)) as [j J].
pose proof (cost (dec_clock s) _ _ _ (mapped_frame x small) B nt J) as cap.
rewrite <-source_work_unfold,J in W.
destruct (repeats_loop res) eqn:R.
2:{ left;injection W as <-;unfold guard;lia. }
assert (tail:evaluate(While g b,u)=(out,st)) by (destruct res as [res|];[destruct res|];try discriminate R;exact E).
destruct (source_work_total charge (While g b) u) as [a A];rewrite A in W;injection W as <-.
destruct (edge x fuel res u small ltac:(change (clock s<>0) in Z;change (0<clock s);lia) B R)
as [(y & ys & U)|stop].
- right;exists y,(clock u),a;pose proof (evaluate_clock _ _ _ _ B) as less.
cbn [clock dec_clock set_clock] in less;change (clock s) with fuel in less,Z.
split;[exact ys|split;[lia|split;[rewrite <-U;exact tail|split;[rewrite <-U;exact A|unfold guard;lia]]]].
- rewrite source_work_unfold in A;cbn [work_layer] in A;rewrite stop in A;injection A as <-;left;unfold guard;lia. }
unfold guard in *;nia.
Qed.
End QbKO.

Module Qtv.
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
Import Qjj QZ QU QlI QT QN.
Open Scope N_scope.

Import QbCs.
Import QaI QaU QaB QsC QQ.
Import Qa6z QaYA QsP.
Import Qb1C Qbd5 Qce Qag.
Import Qb8Y Qlj.
Import QciA Qhv QtF QbPA.

Import QcE QaF QaN QgH QdD Qg3 QaQw QaJc.
Definition count_extra callee (_:exp 64) (_:prog 64) :=
option_map (fun price=>(statement_steps (While count_guard count_body)+price)*dimword 64)
(normal_quote callee count_body).
Lemma count_loop_work {F} price : @fine_budget F statement_steps count_body price ->
let p:=While count_guard count_body in
@fine_budget F statement_steps p (statement_steps p+(statement_steps p+price)*dimword 64).
Proof.
intros paid p s r t k M E ok W.
eapply N.le_trans with (m:=statement_steps p+(statement_steps p+price)*(dimword 64-count_offset s));[|nia].
eapply (ranked_fine_work statement_steps _ _ (fun st j=>mapped st /\ j=dimword 64-count_offset st) price);
[|exact (conj M eq_refl)|exact E|exact ok|exact W].
intros st j v res u [S ->] G nz clk run good;split.
- intros h H;exact (paid (dec_clock st) res u h S run good H).
- pose proof (count_offset_bounded st). destruct res as [res|];[destruct res|];try lia.
all:pose proof (guest_count_advances st u v _ S G nz run ltac:(auto));
exists (dimword 64-count_offset u);pose proof (count_offset_bounded u);split;[lia|split;[exact (mapped_preserved _ _ _ _ run S)|reflexivity]].
Qed.
Lemma count_loop_checked {F} callee : @normal_env F callee ->
@loop_obligations (count_extra callee) F (function_body guestFn_rlp_list_count).
Proof.
intros env;cbn [function_body guestFn_rlp_list_count body loop_obligations];repeat split.
intros extra P;unfold count_extra in P;destruct (normal_quote callee count_body) as [price|] eqn:Q in P;[|discriminate].
injection P as <-;exact (count_loop_work price (normal_quote_sound _ env _ _ Q)).
Qed.

Import Qfn.
Lemma parser_loop_fine {F} price base limit n (s t:state 64 F) r k :
@fine_budget F statement_steps (snd validator_loop) price ->
mapped s -> parser_invariant base limit s n -> evaluate(While (fst validator_loop) (snd validator_loop),s)=(r,t) ->
r<>Some TimeOut -> source_work statement_steps (While (fst validator_loop) (snd validator_loop)) s=Some k ->
let g:=statement_steps (While (fst validator_loop) (snd validator_loop)) in k<=g+(g+price)*n.
Proof.
intros paid M inv run good W;cbv zeta.
eapply (ranked_fine_work statement_steps _ _ (fun st j=>mapped st /\ parser_invariant base limit st j) price);
[|exact (conj M inv)|exact run|exact good|exact W].
intros st j v res u [Map I] G nz fuel B ok;split.
- intros h H;exact (paid (dec_clock st) res u h Map B ok H).
- destruct I as [[Go _]|(pos & finish & top & floor & ends & R & ->)].
+ rewrite validator_guard in G;cbn [eval local_word] in G;rewrite Go in G.
change (Some(ValWord(n2w 0:word 64))=Some(ValWord v)) in G;injection G as <-;contradiction.
+ destruct res as [res|];[destruct res|];try solve [unfold live_rank,parser_rank;lia].
* exfalso;exact (falls_without_continue_sound (snd validator_loop) eq_refl _ _ B).
* destruct (live_body_descends (dec_clock st) u base limit pos finish top floor ends Map R B) as (m & lt & post).
exists m;split;[exact lt|split;[exact (mapped_preserved _ _ _ _ B Map)|exact post]].
Qed.
Lemma fine_decl_at {F} key sh e p (s t:state 64 F) r k n :
(forall v,eval s e=Some v -> forall u o h,
evaluate(p,set_var key v s)=(o,u) -> o<>Some TimeOut -> source_work statement_steps p (set_var key v s)=Some h -> h<=n) ->
evaluate(Dec key sh e p,s)=(r,t) -> r<>Some TimeOut -> source_work statement_steps (Dec key sh e p) s=Some k ->
k<=(1+operand_steps e)+n.
Proof.
intros step E ok W;rewrite source_work_unfold in W;cbn [work_layer] in W.
rewrite evaluate_eqn in E;cbn [evaluate_body] in E.
destruct (eval s e) as [v|] eqn:V;[destruct (bool_decide _)|];try solve [injection W as <-;cbn [statement_steps];lia].
destruct (source_work_total statement_steps p (set_var key v s)) as [h H].
rewrite <-source_work_unfold in W;change (prefix_grade (statement_steps (Dec key sh e p)) (source_work statement_steps p (set_var key v s))=Some k) in W;rewrite H in W;destruct (evaluate(p,set_locals (locals s |+ (key,v)) s)) as [res u] eqn:B.
injection E as <- _;pose proof (step v eq_refl _ _ _ B ok H);injection W as <-;apply N.add_le_mono_l;assumption.
all: injection W as <-;change ((1+operand_steps e)+0<=(1+operand_steps e)+n);apply N.add_le_mono_l;lia.
Qed.

Definition parser_fine_cap price := 17+(4+price)*(1+2*loop_source_limit).
Lemma parser_entry_fine {F} price : @fine_budget F statement_steps (snd validator_loop) price ->
@fine_budget F statement_steps (function_body guestFn__rlp_validate_items_body) (parser_fine_cap price).
Proof.
intros paid s r t k M E nt W;rewrite validator_entry_shape in E,W.
unfold parser_fine_cap.
replace (17+(4+price)*(1+2*loop_source_limit)) with ((1+operand_steps (Const(n2w 0):exp 64))+((1+operand_steps (local_word "p"))+
((1+operand_steps (Op Add [local_word "p";local_word "len"]))+
((1+operand_steps (Const(n2w 1):exp 64))+(7+(4+price)*(1+2*loop_source_limit)))))) by (change (2+(2+(4+(2+(7+(4+price)*(1+2*loop_source_limit)))))=17+(4+price)*(1+2*loop_source_limit));lia).
eapply fine_decl_at;[|exact E|exact nt|exact W];intros top T u o h U good H;injection T as <-.
refine (fine_decl_at _ _ _ _ _ _ _ _ _ _ U good H);intros pos P v r' j V good' J.
refine (fine_decl_at _ _ _ _ _ _ _ _ _ _ V good' J);intros finish End y ry z Y gy Z.
destruct (addition_inputs _ _ _ _ End) as (base & len & Base & Len & ->).
cbn [local_word eval set_var set_locals locals] in P,Base;rewrite !FLOOKUP_UPDATE in P,Base.
change (FLOOKUP (locals s) (strlit "p")=Some pos) in P.
change (FLOOKUP (locals s) (strlit "p")=Some(ValWord base)) in Base;rewrite Base in P;injection P as <-.
refine (fine_decl_at _ _ _ _ _ _ _ _ _ _ Y gy Z);intros go Go endst out total Run ok Work;injection Go as <-.
match type of Run with evaluate(_,?st)=_ => set (entry:=st) in * end.
set (limit:=cursor_offset base (base+len)%w).
assert (off:cursor_offset base base=0) by (unfold cursor_offset;rewrite WORD_SUB_REFL;reflexivity).
assert (ranked:parser_invariant base limit entry (live_rank base limit base [])).
{ right;exists base,(base+len)%w,(n2w 0),0,([]:list (word 64));split;[|reflexivity].
unfold running_parser,has_word;cbn [entry set_locals set_var locals];rewrite !FLOOKUP_UPDATE.
split;[reflexivity|split;[reflexivity|split;[reflexivity|]]].
rewrite off;split;[lia|split;[split;[reflexivity|unfold limit;lia]|contradiction]]. }
rewrite evaluate_eqn in Run;cbn [evaluate_body] in Run;rewrite fix_clock_evaluate in Run.
rewrite source_work_unfold in Work;cbn [work_layer] in Work.
set (loop:=While (fst validator_loop) (snd validator_loop)) in *.
destruct (evaluate(loop,entry)) as [res mid] eqn:L.
assert (ng:res<>Some TimeOut) by (intros ->;injection Run as <- _;contradiction).
destruct (source_work_total statement_steps loop entry) as [q Q].
pose proof (parser_loop_fine price base limit _ entry mid res q paid M ranked L ng Q) as bound.
change (q<=4+(4+price)*live_rank base limit base []) in bound.
assert (upper:live_rank base limit base []<=1+2*loop_source_limit).
{ unfold live_rank,parser_rank;rewrite off;unfold limit,cursor_offset,loop_source_limit.
pose proof (w2n_lt ((base+len)-base)%w) as lt;change (w2n ((base+len)-base)%w<18446744073709551616) in lt;cbn [List.length];lia. }
rewrite source_work_unfold in Q;unfold loop at 1 in Q;cbn [work_layer] in Q;fold loop in Q;rewrite Q in Work;destruct res;injection Work as <-;
change (1+q<=7+(4+price)*(1+2*loop_source_limit)) || change (1+(q+2)<=7+(4+price)*(1+2*loop_source_limit));nia.
Qed.
End Qtv.

Module QOZ.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import SourceSemantics.
Import QbO Qt7 QHz QaF QaN Qg3 QN QQ QU.
Open Scope N_scope.
Import QT QdD Qq2 QVP Qhv QcE QbVm.


Import Qac QaM QaB Qfn QSE QaZ QSD QNA Qhi Qgz QbKO.

Import asm.
Import panProps.
Definition trie_loop := match function_body guestFn_trie_walk with
| Dec _ _ _ (Seq (While g b) _) =>(g,b)|_=>(panLang.Const (n2w 0),panLang.Skip) end.
Definition walk_body := snd trie_loop.
Definition walk_guard := fst trie_loop.
Definition walk_node:=strlit "node".
Definition walk_pos:=strlit "pos".
Definition walk_reads f:=bool_decide(f=strlit "memeq") || bool_decide(f=strlit "mpt_fail").
Local Opaque guest_table.
Lemma obs_decl {F} f args body ret :
FLOOKUP guest_table f=Some(args,(body,ret)) ->
@Qac.preserves_observation F _ (fun x=>x) body ->
@Qac.observed_call F _ (fun x=>x) f.
Proof.
intros D H vs p ls sh L. unfold lookup_code in L. rewrite D in L.
destruct (_ && _)%bool;[|discriminate L]. injection L as <- _ _. exact H.
Qed.
Lemma no_observed_calls {F} : @Qac.observed_env F _ (fun x=>x) (fun _=>false).
Proof. intros name bad;discriminate bad. Qed.
Lemma walk_read_env {F} : @Qac.observed_env F _ (fun s=>s) walk_reads.
Proof.
intros f allow;unfold walk_reads in allow;apply Bool.orb_true_iff in allow.
destruct allow as [M|M];apply bool_decide_spec in M;subst f.
- eapply obs_decl;[exact memeq_decl|]. exact (@Qac.read_only_observation F _ (fun x=>x) (fun _=>false) no_observed_calls memeq eq_refl).
- assert (D:FLOOKUP guest_table (strlit "mpt_fail")=Some ([(strlit "code",One)],(function_body guestFn_mpt_fail,One))) by (vm_compute;reflexivity).
eapply obs_decl;[exact D|]. exact (@Qac.read_only_observation F _ (fun x=>x) (fun _=>false) no_observed_calls (function_body guestFn_mpt_fail) eq_refl).
Qed.
Lemma walk_frame {F} (s t:state 64 F) r :
code s=guest_table -> evaluate(walk_body,s)=(r,t) -> state_frame t=state_frame s.
Proof. exact (Qac.read_only_observation (fun x=>x) walk_reads walk_read_env walk_body eq_refl s t r). Qed.
Lemma walk_other {F} name (s t:state 64 F) :
name<>walk_node -> name<>walk_pos -> evaluate(walk_body,s)=(None,t) ->
FLOOKUP (locals t) name=FLOOKUP (locals s) name.
Proof.
intros N P E. assert (checked:framed name walk_body=true).
{ cbn [walk_body snd trie_loop function_body guestFn_trie_walk body framed].
unfold walk_node in N;unfold walk_pos in P.
destruct (bool_decide (name=strlit "node")) eqn:A;[apply bool_decide_spec in A;contradiction|].
destruct (bool_decide (name=strlit "pos")) eqn:B;[apply bool_decide_spec in B;contradiction|reflexivity]. }
exact (framed_sound _ _ checked s t None E Logic.I).
Qed.

Definition word_local {F} key (st:state 64 F) := exists w,has_word st key w.
Fixpoint keeps_word key (p:prog 64) : bool := if framed key p then true else
match p with
| Assign Local dst (Op Add [_;_])=>bool_decide (dst=key)
| Dec dst _ _ b|DecCall dst _ _ _ b=>if bool_decide(dst=key) then true else keeps_word key b
| Seq a b|If _ a b=>keeps_word key a && keeps_word key b
| _=>false end.
Lemma word_res {F} key dst (s u:state 64 F) : word_local key s ->
(key<>dst -> word_local key u) -> word_local key (leave_local s u dst).
Proof.
intros [w W] U;destruct (decide(key=dst)) as [->|D].
- exists w;unfold has_word,leave_local;cbn [set_locals locals];rewrite FLOOKUP_pan_res_var_thm;destruct (decide _);congruence.
- destruct (U D) as [v V];exists v;unfold has_word,leave_local;cbn [set_locals locals];rewrite FLOOKUP_pan_res_var_thm;destruct (decide _);congruence.
Qed.
Lemma word_enter {F} key dst v (s:state 64 F) : key<>dst -> word_local key s -> word_local key (set_var dst v s).
Proof. intros D [w W];exists w;unfold has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct (decide _);congruence. Qed.
Lemma keeps_word_sound {F} key : forall p,keeps_word key p=true -> forall (s t:state 64 F),
word_local key s -> evaluate(p,s)=(None,t) -> word_local key t.
Proof.
induction p;intros C st u V E;cbn -[framed] in C;
match type of C with context [if framed key ?p then _ else _]=>destruct (framed key p) eqn:Fm in C end;
try solve [destruct V as [w W];exists w;unfold has_word;rewrite (framed_sound _ _ Fm st u None E Logic.I);exact W|discriminate C].
- destruct (normal_decl _ _ _ _ _ _ E) as (v & mid & val & run & ->).
apply word_res;[exact V|];intro D;destruct (bool_decide _) eqn:A in C;[apply bool_decide_spec in A;congruence|].
exact (IHp C _ _ (word_enter _ _ _ _ D V) run).
- destruct v;[|discriminate C];destruct e;try discriminate C;match goal with op:asm.binop |- _=>destruct op end;try discriminate C.
destruct l as [|a [|b [|c tl]]];try discriminate C.
apply bool_decide_spec in C;subst. destruct (local_assignment _ _ _ _ E) as (value & A & U).
destruct (addition_inputs _ _ _ _ A) as (x & y & _ & _ & ->).
exists (x+y)%w;unfold has_word;rewrite U,FLOOKUP_UPDATE;destruct (decide _);congruence.
- apply Bool.andb_true_iff in C as [A B];destruct (seq_done _ _ _ _ E) as (mid & left & right).
exact (IHp2 B _ _ (IHp1 A _ _ V left) right).
- apply Bool.andb_true_iff in C as [A B];rewrite evaluate_eqn in E;cbn [evaluate_body] in E.
destruct (eval st e) as [[[w]|fs|nm fs]|];try discriminate E;destruct (negb _);[exact (IHp1 A _ _ V E)|exact (IHp2 B _ _ V E)].
- destruct (normal_bind _ _ _ _ _ _ _ E) as (vs & pc & ls & sh & val & z & mid & args & L & call & run & ->).
apply word_res;[exact V|];intro D;destruct (bool_decide _) eqn:A in C;[apply bool_decide_spec in A;congruence|].
exact (IHp C _ _ (word_enter _ _ _ (set_locals (locals st) z) D V) run).
Qed.

Import QbA QgH.
Definition lookup_frame {F} (s:state 64 F) i :=
assign_pair walk_node walk_pos (ValWord(n2w (i/dimword 64))) (ValWord(n2w (i mod dimword 64))) s.
Lemma lookup_frame_pair {F} (s:state 64 F) pos node :
lookup_frame s (word_pair pos node)=assign_pair walk_node walk_pos (ValWord pos) (ValWord node) s.
Proof. unfold lookup_frame;rewrite pair_high,pair_low;reflexivity. Qed.
Lemma walk_frame_rebuild {F} (s u:state 64 F) pos node :
state_frame u=state_frame s ->
(forall x,x<>walk_node -> x<>walk_pos -> FLOOKUP (locals u) x=FLOOKUP (locals s) x) ->
has_word u walk_pos pos -> has_word u walk_node node ->
u=set_clock (clock u) (lookup_frame s (word_pair pos node)).
Proof.
intros frame other P N;rewrite lookup_frame_pair.
assert (loc:locals u=locals (assign_pair walk_node walk_pos (ValWord pos) (ValWord node) s)).
{ apply fmap_eq_flookup;intro x;cbn [assign_pair set_var set_locals locals];rewrite !FLOOKUP_UPDATE.
destruct (decide _) as [eq|D];[subst x;exact N|]. destruct (decide _) as [eq|D'];[subst x;exact P|apply other;congruence]. }
destruct s,u;cbn [state_frame set_clock set_locals] in frame;injection frame;intros;subst;cbn [panSem.locals assign_pair set_var set_locals] in loc;subst;reflexivity.
Qed.
Lemma lookup_pos {F} (s:state 64 F) i : has_word (lookup_frame s i) walk_pos (n2w (i/dimword 64)).
Proof. unfold has_word,lookup_frame,assign_pair;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity. Qed.
Lemma missing_node_guard {F} (s:state 64 F) :
(forall w,~has_word s walk_node w) -> enters_loop walk_guard s=false.
Proof.
intro bad;unfold enters_loop;change walk_guard with (Cmp NotEqual (Var Local walk_node) (panLang.Const(n2w 0)):exp 64).
cbn [eval];destruct (FLOOKUP (locals s) walk_node) as [[[w]|fs|nm fs]|] eqn:L;try reflexivity.
exfalso;exact (bad w L).
Qed.
Lemma while_catches_continue {F} g b (s t:state 64 F) : evaluate(While g b,s)<>(Some panSem.Continue,t).
Proof.
remember (clock s) as n eqn:C;revert s C;induction n as [n IH] using (well_founded_induction N.lt_wf_0).
intros s C E;subst n;rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite fix_clock_evaluate in E.
destruct (eval s g) as [[[w]|fs|nm fs]|];try discriminate E;destruct (negb _);[|discriminate E].
destruct (clock s=?0) eqn:Z;[discriminate E|apply N.eqb_neq in Z].
destruct (evaluate(b,dec_clock s)) as [[r|] u] eqn:B;[destruct r|];try discriminate E.
all:pose proof (evaluate_clock _ _ _ _ B) as less;cbn [clock dec_clock set_clock] in less;exact (IH (clock u) ltac:(lia) u eq_refl E).
Qed.
Lemma read_exit_control {F} allow p : Qac.read_only allow p=true -> forall (s t:state 64 F),evaluate(p,s)<>(Some panSem.Continue,t).
Proof.
induction p;cbn [Qac.read_only];intros C st u E;try discriminate C;
try solve [exact (no_continue_checked _ eq_refl st u E)].
all:pose proof E as orig;rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite ?fix_clock_evaluate in E.
- discriminate E.
- destruct (eval st e);[|discriminate E];destruct (bool_decide _);[|discriminate E];destruct (evaluate(p,_)) as [r t] eqn:B;injection E as -> _;exact (IHp C _ _ B).
- destruct v;[|discriminate C];destruct (eval st e);[destruct (is_valid_value _ _ _ _)|];discriminate E.
- apply Bool.andb_true_iff in C as [A B];destruct (evaluate(p1,st)) as [[r|] t] eqn:R;[injection E as -> _;exact (IHp1 A _ _ R)|exact (IHp2 B _ _ E)].
- apply Bool.andb_true_iff in C as [A B];destruct (eval st e) as [[[w]|fs|nm fs]|];try discriminate E;destruct (negb _);[exact (IHp1 A _ _ E)|exact (IHp2 B _ _ E)].
- exact (while_catches_continue _ _ _ _ orig).
- destruct o as [[[dst|] [h|]]|];try discriminate C;exact (unhandled_no_continue _ _ _ _ _ orig).
- destruct (extra.OPT_MMAP _ _);[|discriminate E];destruct (lookup_code _ _ _) as [[pc [ls sh]]|];[|discriminate E].
destruct (clock st=?0);[discriminate E|];rewrite ?fix_clock_evaluate in E;destruct (evaluate(pc,_)) as [[r|] t];[destruct r|];try discriminate E;
destruct (andb _ _) in E;[|discriminate E];destruct (evaluate(p,_)) as [r t'] eqn:R;injection E as -> _;apply Bool.andb_true_iff in C as [_ C];exact (IHp C _ _ R).
- destruct (FLOOKUP _ _),(eval st e);try discriminate E;destruct (andb _ _);discriminate E.
- destruct (eval st e);[destruct (_<=?_)|];discriminate E.
Qed.
Lemma lookup_loop_fine {F} price : @fine_budget F statement_steps walk_body price ->
forall (s t:state 64 F) r k, mapped s -> word_local walk_pos s ->
evaluate(While walk_guard walk_body,s)=(r,t) -> r<>Some TimeOut ->
source_work statement_steps (While walk_guard walk_body) s=Some k ->
k<=4+(4+price)*(pair_size+1).
Proof.
intros paid s t r k M [pos P] E ok W.
destruct (FLOOKUP (locals s) walk_node) as [[[node]|fs|nm fs]|] eqn:N.
2-4:assert (off:enters_loop walk_guard s=false) by (apply missing_node_guard;unfold has_word;intros w H;rewrite N in H;discriminate H);
rewrite source_work_unfold in W;cbn [work_layer] in W;rewrite off in W;injection W as <-;change (4+0<=4+(4+price)*(pair_size+1));nia.
assert (init:s=set_clock (clock s) (lookup_frame s (word_pair pos node))) by
(apply walk_frame_rebuild;[reflexivity|intros;reflexivity|exact P|exact N]).
change 4 with (statement_steps (While walk_guard walk_body)).
eapply (indexed_while_fine statement_steps walk_guard walk_body (lookup_frame s) pair_size price paid).
- intros;exact M.
- intros i fuel res u small positive run repeats.
set (st:=dec_clock (set_clock fuel (lookup_frame s i))) in *.
destruct res as [res|];[destruct res|];try discriminate repeats.
{ exfalso;exact (read_exit_control walk_reads walk_body eq_refl st u run). }
destruct (keeps_word_sound walk_pos walk_body eq_refl st u (ex_intro _ _ (lookup_pos s i)) run) as [nextpos NP].
destruct (FLOOKUP (locals u) walk_node) as [[[nextnode]|fs|nm fs]|] eqn:NN.
2-4:right;apply missing_node_guard;unfold has_word;intros w H;rewrite NN in H;discriminate H.
left;exists (word_pair nextpos nextnode);split;[apply pair_range|].
apply walk_frame_rebuild;[exact (walk_frame st u None (proj1 M) run)| |exact NP|exact NN].
intros x n p;rewrite (walk_other x st u n p run).
unfold st,lookup_frame,assign_pair;cbn [dec_clock set_clock set_var set_locals locals];rewrite !FLOOKUP_UPDATE;repeat destruct (decide _);congruence.
- exact (pair_range pos node).
- rewrite <-init;exact E.
- exact ok.
- rewrite <-init;exact W.
Qed.

Import Qtv.
Definition lookup_work_cap price := 12+(4+price)*(pair_size+1).
Definition lookup_result : exp 64 := panLang.RStruct [panLang.Const(n2w 0);panLang.Const(n2w 0);panLang.Const(n2w 0)].
Lemma fine_then_return {F} p e (s t:state 64 F) r k n :
(forall o u h,evaluate(p,s)=(o,u) -> o<>Some TimeOut -> source_work statement_steps p s=Some h -> h<=n) ->
evaluate(Seq p (panLang.Return e),s)=(r,t) -> r<>Some TimeOut ->
source_work statement_steps (Seq p (panLang.Return e)) s=Some k -> k<=1+n+(1+operand_steps e).
Proof.
intros bound E ok W;rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite fix_clock_evaluate in E.
rewrite source_work_unfold in W;cbn [work_layer] in W.
destruct (source_work_total statement_steps p s) as [h H];rewrite <-source_work_unfold,H in W.
destruct (evaluate(p,s)) as [[res|] u] eqn:B.
- injection E as <- _;pose proof (bound _ _ h eq_refl ok H);injection W as <-;change (1+h<=1+n+(1+operand_steps e));lia.
- pose proof (bound _ _ h eq_refl ltac:(discriminate) H);injection W as <-.
change (1+(h+(1+operand_steps e+0))<=1+n+(1+operand_steps e));lia.
Qed.
Theorem trie_lookup_fine {F} price : @fine_budget F statement_steps walk_body price ->
@fine_budget F statement_steps (function_body guestFn_trie_walk) (lookup_work_cap price).
Proof.
intros paid s r t k M E good W.
change (function_body guestFn_trie_walk) with (Dec walk_pos One (panLang.Const(n2w 0))
(Seq (While walk_guard walk_body) (panLang.Return lookup_result))) in E,W.
unfold lookup_work_cap;replace (12+(4+price)*(pair_size+1)) with
((1+operand_steps (panLang.Const(n2w 0):exp 64))+(1+(4+(4+price)*(pair_size+1))+(1+operand_steps lookup_result)))
by (change (2+(1+(4+(4+price)*(pair_size+1))+5)=12+(4+price)*(pair_size+1));lia).
eapply fine_decl_at;[|exact E|exact good|exact W];intros v V u o h B ok H;injection V as <-.
eapply fine_then_return;[|exact B|exact ok|exact H].
intros res mid j run nt J;eapply (lookup_loop_fine price paid (set_var walk_pos (ValWord(n2w 0)) s) mid res j);[exact M| |exact run|exact nt|exact J].
exists (n2w 0);unfold has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
Qed.
End QOZ.

Module Qxh.
Import Base.
Import words.
Import lemmas.
Import asm.
Import panLang.
Import panSem.
Import Qg3 QU QdQ QdV Qxz QaZW QaZX QcE QQ QdD QaN QaF Qq2.
Open Scope N_scope.

Lemma terminating_unit_work {F} project key guard body limit price
(next:forall w:word 64,project w<limit -> project (w+n2w 1)%w=project w+1)
(taken:forall (s:state 64 F) v,eval s guard=Some(ValWord v) -> v<>n2w 0 ->
exists w,has_word s key w /\ project w<limit)
(stride:nested_stride key body=Some 1)
(cost:@fine_budget F statement_steps body price) :
let p:=While guard body in @fine_budget F statement_steps p (statement_steps p+(statement_steps p+price)*limit).
Proof.
intros p s r t k M E good W.
set (rank:=fun st:state 64 F=>limit-ordered_index project st key).
eapply N.le_trans with (m:=statement_steps p+(statement_steps p+price)*rank s);[|unfold rank;nia].
eapply (ranked_fine_work statement_steps guard body (fun st j=>mapped st /\ j=rank st) price);
[|exact (conj M eq_refl)|exact E|exact good|exact W].
intros st j v res u [Map ->] G nz fuel run ok;split.
- intros h H;exact (cost (dec_clock st) res u h Map run ok H).
- destruct (taken _ _ G nz) as (w & word & lt).
pose proof (nested_stride_sound _ _ _ stride (dec_clock st) w word) as delta;rewrite run in delta.
unfold rank;rewrite (ordered_index_word _ _ _ _ word).
destruct res as [res|];[destruct res|];try solve [lia|contradiction].
exists (limit-project (w+n2w 1)%w);rewrite next by exact lt;split;[lia|].
split;[exact (mapped_preserved _ _ _ _ run Map)|rewrite (ordered_index_word _ _ _ _ delta),next by exact lt;reflexivity].
Qed.
Lemma terminating_iteration_price {F} g body b extra :
iteration_price statement_steps g body b=Some extra -> @fine_budget F statement_steps body b ->
@fine_budget F statement_steps (While g body) (statement_steps (While g body)+extra).
Proof.
intros Q B. destruct g;try discriminate Q;destruct c;try discriminate Q;destruct g1;try discriminate Q;destruct v;try discriminate Q.
all:cbn [iteration_price] in Q;match type of Q with context [?l <? ?u]=>destruct (N.ltb_spec l u) as [safe|] end;[|discriminate Q];
destruct (nested_stride _ _) as [[|[x|x|]]|] eqn:S;try discriminate Q;injection Q as <-.
- eapply (terminating_unit_work w2n);[| |exact S|exact B].
+ intros;unfold word_add;rewrite !w2n_n2w;change (1 mod dimword 64) with 1;rewrite N.mod_small;lia.
+ intros st v G nz;destruct (lower_true _ _ _ _ G nz) as (w & upper & word & U & L).
exists w;split;[exact word|pose proof (literal_limit_sound _ _ _ U);lia].
- eapply (terminating_unit_work signed_index);[| |exact S|exact B].
+ intros;apply (signed_index_step _ 1 (signed_limit g2));lia.
+ intros;eapply signed_guard_taken;eassumption.
Qed.

Fixpoint counted_loop_extra callee depth (g:exp 64) (b:prog 64) : option N :=
match depth with O=>loop_extra_price statement_steps g b
| S d=>match normal_quote_using (counted_loop_extra callee d) callee b with
|Some price=>iteration_price statement_steps g b price|None=>None end end.
Definition counted_quote callee depth := normal_quote_using (counted_loop_extra callee depth) callee.
Lemma counted_quote_sound {F} callee d : @normal_env F callee -> forall p n,
counted_quote callee d p=Some n -> @fine_budget F statement_steps p n.
Proof.
intros env;induction d as [|d IH].
- exact (normal_quote_sound _ env).
- intros p n;apply normal_quote_using_sound;[exact env|].
revert p;fix rec 1;intro p;destruct p;cbn [loop_obligations];try exact Logic.I;try solve [split;apply rec|apply rec].
+ intros extra E;cbn [counted_loop_extra] in E.
destruct (normal_quote_using _ _ p) as [price|] eqn:P in E;[|discriminate].
exact (terminating_iteration_price _ _ _ _ E (IH p price P)).
+ destruct o as [[dst [[tag [key h]]|]]|];try exact Logic.I;apply rec.
Qed.
End Qxh.

Module Qcuh.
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

Import QbA QdD Qhv.
Definition shallow_quote := normal_quote_using (fun _ _=>Some 0).
Definition affine_work {F} rate p base :=
forall (s:state 64 F) r t k,mapped s -> evaluate(p,s)=(r,t) -> r<>Some TimeOut ->
source_work statement_steps p s=Some k -> k<=base+rate*(clock s-clock t).

 
Lemma affine_while {F} rate g body base :
@affine_work F rate body base -> statement_steps (While g body)+base<=rate ->
@affine_work F rate (While g body) (statement_steps (While g body)).
Proof.
intros body_bound fits s. remember (clock s) as fuel eqn:C;revert s C.
induction fuel as [fuel IH] using (well_founded_induction N.lt_wf_0).
intros s C r t k M E good W;subst fuel. rewrite source_work_unfold in W;cbn [work_layer] in W;unfold enters_loop in W.
rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite fix_clock_evaluate in E.
destruct (eval s g) as [[[v]|fs|nm fs]|] eqn:G;try solve [injection W as <-;nia].
destruct (bool_decide (v=n2w 0));cbn [negb andb] in E,W;[injection W as <-;nia|].
destruct (clock s=?0) eqn:Z;[injection W as <-;nia|apply N.eqb_neq in Z].
cbn [negb andb] in W;destruct (evaluate(body,dec_clock s)) as [res u] eqn:B.
assert (nt:res<>Some TimeOut) by (intros ->;injection E as <- _;contradiction).
destruct (source_work_total statement_steps body (dec_clock s)) as [j J].
pose proof (body_bound (dec_clock s) res u j M B nt J) as bound.
pose proof (evaluate_clock _ _ _ _ B) as dec;cbn [clock set_clock dec_clock] in bound,dec.
rewrite <-source_work_unfold,J in W.
destruct res as [res|];[destruct res|];cbn [repeats_loop] in W;
try solve [injection E as _ <-;injection W as <-;nia].
all:destruct (source_work_total statement_steps (While g body) u) as [h H];
pose proof (IH (clock u) ltac:(lia) u eq_refl _ _ h (mapped_preserved _ _ _ _ B M) E good H);
pose proof (evaluate_clock _ _ _ _ E);rewrite H in W;injection W as <-;nia.
Qed.

Fixpoint rate_checks (rate:N) (callee:mlstring->option N) (p:prog 64) : bool :=
match p with
| Seq a b|If _ a b=> rate_checks rate callee a && rate_checks rate callee b
| Dec _ _ _ b|DecCall _ _ _ _ b|panLang.Call (Some(_,Some(_,(_,b)))) _ _=>rate_checks rate callee b
| While _ b=>match shallow_quote callee b with Some n=>(statement_steps p+n<=?rate) && rate_checks rate callee b|None=>false end
| _=>true end.
Local Opaque guest_table evaluate source_work.
Lemma shallow_quote_sound {F} rate callee : @normal_env F callee -> forall p n,
rate_checks rate callee p=true -> shallow_quote callee p=Some n -> @affine_work F rate p n.
Proof.
intros prices;fix IH 1;intros p n checked Q s r t k M E good W.
pose proof W as full. rewrite source_work_unfold in W. destruct p;cbn [shallow_quote normal_quote_using] in Q;cbn [rate_checks] in checked;cbn [work_layer] in W;
try solve [rewrite Q in W;injection W as <-;nia].
all:pose proof E as original;rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite ?fix_clock_evaluate in E.
- destruct (shallow_quote callee p) as [a|] eqn:A;[|discriminate Q]. injection Q as <-.
destruct (eval s e) as [v|];[destruct (bool_decide _)|];try solve [injection W as <-;nia].
rewrite <-source_work_unfold in W. match type of W with context [source_work _ _ ?entry] =>
destruct (source_work_total statement_steps p entry) as [j J];rewrite J in W;
destruct (evaluate(p,entry)) as [z u] eqn:B; injection E as <- <-;
pose proof (IH _ _ checked A entry _ _ j M B good J) end. injection W as <-;cbn [clock set_var set_locals upd_locals] in *;lia.
- apply Bool.andb_true_iff in checked as [left right]. destruct (shallow_quote callee p1) as [a|] eqn:A,(shallow_quote callee p2) as [b|] eqn:B;try discriminate Q.
injection Q as <-. destruct (evaluate (p1,s)) as [[z|] u] eqn:L;rewrite <-?source_work_unfold in W;
destruct (source_work_total statement_steps p1 s) as [j J];rewrite J in W.
+ injection E as <- <-;pose proof (IH _ _ left A s _ _ _ M L good J);injection W as <-;change (1+j<=1+(a+b)+rate*(clock s-clock u));lia.
+ destruct (source_work_total statement_steps p2 u) as [h H];rewrite H in W.
pose proof (IH _ _ left A s _ _ _ M L ltac:(discriminate) J).
pose proof (IH _ _ right B u _ _ _ (mapped_preserved _ _ _ _ L M) E good H).
injection W as <-;change (1+(j+h)<=1+(a+b)+rate*(clock s-clock t));pose proof (evaluate_clock _ _ _ _ L);pose proof (evaluate_clock _ _ _ _ E);nia.
- apply Bool.andb_true_iff in checked as [left right]. destruct (shallow_quote callee p1) as [a|] eqn:A,(shallow_quote callee p2) as [b|] eqn:B;try discriminate Q.
injection Q as <-. destruct (eval s e) as [[[v]|fs|nm fs]|];try solve [injection W as <-;nia].
destruct (negb _);rewrite <-source_work_unfold in W;
match type of E with evaluate(?q,_)=_ =>
destruct (source_work_total statement_steps q s) as [j J];rewrite J in W;
first [pose proof (IH _ _ left A s _ _ _ M E good J)|pose proof (IH _ _ right B s _ _ _ M E good J)] end;
injection W as <-;nia.
- injection Q as <-. destruct (shallow_quote callee p) as [b|] eqn:P in checked;[|discriminate].
apply Bool.andb_true_iff in checked as [fits nested];apply N.leb_le in fits.
rewrite N.add_0_r;exact (affine_while rate e p b (IH _ _ nested P) fits s r t k M original good full).
- unfold call_work in W. destruct (callee m) as [a|] eqn:A;
destruct o as [[dst [[tag [var h]]|]]|];try discriminate Q.
all:try (destruct (shallow_quote callee h) as [b|] eqn:B;[|discriminate Q]);injection Q as <-.
all:destruct (OPT_MMAP _ _) as [vs|];[|injection W as <-;nia];
unfold lookup_code in W,E;rewrite (proj1 M) in W,E;
destruct (FLOOKUP guest_table m) as [[ps [body ret]]|] eqn:L;[|injection W as <-;nia];
destruct (andb _ _);[|injection W as <-;nia];destruct (clock s=?0);[injection W as <-;nia|];
rewrite ?fix_clock_evaluate in E.
all:lazymatch type of W with context [evaluate (?callee_body,?entry)] =>
destruct (evaluate(callee_body,entry)) as [res u] eqn:R;
assert (ok:res<>Some TimeOut) by (intros ->;injection E as <- _;contradiction);
destruct (source_work_total statement_steps callee_body entry) as [j J];rewrite J in W;
pose proof (prices _ _ _ _ _ L A entry _ _ _ M R ok J) as body_bound;
pose proof (mapped_preserved _ _ _ _ R (M:mapped entry)) as mid;pose proof (evaluate_clock _ _ _ _ R) as spent;cbn [clock set_locals set_clock dec_clock] in spent end.
all:destruct res as [res|];[destruct res|];cbn beta iota in W;try solve [injection W as <-;nia].
destruct (bool_decide (m0=tag));[destruct (FLOOKUP (eshapes s) m0) as [sh|];[destruct (bool_decide (shape_of v=sh) && is_valid_value s Local var v)|]|];try solve [injection W as <-;nia].
match type of W with context [source_work _ h ?entry] =>
destruct (source_work_total statement_steps h entry) as [z H];rewrite H in W;
pose proof (IH _ _ checked B entry _ _ _ mid E good H) end. injection W as <-;cbn [clock set_locals set_var] in *;nia.
- destruct (callee m0) as [a|] eqn:A,(shallow_quote callee p) as [b|] eqn:B;try discriminate Q.
injection Q as <-. unfold call_work in W.
destruct (OPT_MMAP _ _) as [vs|];[|injection W as <-;nia];unfold lookup_code in W,E;rewrite (proj1 M) in W,E.
destruct (FLOOKUP guest_table m0) as [[ps [body ret]]|] eqn:L;[|injection W as <-;nia].
destruct (andb _ _);[|injection W as <-;nia];destruct (clock s=?0);[injection W as <-;nia|].
rewrite ?fix_clock_evaluate in E. lazymatch type of W with context [evaluate(?callee_body,?entry)] =>
destruct (evaluate(callee_body,entry)) as [res u] eqn:R;
assert (ok:res<>Some TimeOut) by (intros ->;injection E as <- _;contradiction);
destruct (source_work_total statement_steps callee_body entry) as [j J];rewrite J in W;
pose proof (prices _ _ _ _ _ L A entry _ _ _ M R ok J) as body_bound;
pose proof (mapped_preserved _ _ _ _ R (M:mapped entry)) as mid;pose proof (evaluate_clock _ _ _ _ R) as spent;cbn [clock set_locals set_clock dec_clock] in spent end.
destruct res as [res|];[destruct res|];cbn beta iota in W;try solve [injection W as <-;nia].
destruct (andb _ _);[|injection W as <-;nia].
match type of W with context [source_work _ p ?entry] =>
destruct (source_work_total statement_steps p entry) as [z H];rewrite H in W;
destruct (evaluate(p,entry)) as [end_r end_s] eqn:T;injection E as <- <-;
pose proof (IH _ _ checked B entry _ _ _ mid T good H) end. injection W as <-;cbn [clock set_locals set_var upd_locals] in *;nia.
Qed.


Fixpoint local_rate (callee:mlstring->option N) (p:prog 64) : N :=
match p with
| Seq a b|If _ a b=>N.max (local_rate callee a) (local_rate callee b)
| Dec _ _ _ b|DecCall _ _ _ _ b|panLang.Call (Some(_,Some(_,(_,b)))) _ _=>local_rate callee b
| While _ b=>match shallow_quote callee b with Some n=>N.max (statement_steps p+n) (local_rate callee b)|None=>0 end
| _=>0 end.
Definition affine_quote callee p ticks :=
let rate:=local_rate callee p in
if rate_checks rate callee p then option_map (fun base=>base+rate*ticks) (shallow_quote callee p) else None.
Theorem affine_quote_sound {F} callee p ticks n :
@normal_env F callee -> @terminating_budget F p ticks -> affine_quote callee p ticks=Some n ->
@fine_budget F statement_steps p n.
Proof.
intros env budget;unfold affine_quote;set (rate:=local_rate callee p).
destruct (rate_checks rate callee p) eqn:C;[|discriminate].
destruct (shallow_quote callee p) as [base|] eqn:B;[|discriminate].
intros [= <-] s r t k M E ok W.
pose proof (shallow_quote_sound rate callee env p base C B s r t k M E ok W).
pose proof (budget s r t M E ok);nia.
Qed.
End Qcuh.

Module Qbpg.
Import Base.
Import words.
Import panLang.
Import panSem panProps.
Import Qhv QcE QQ QaN.
Open Scope N_scope.

 
Theorem while_work_from_local_ticks {F} charge g body price ticks :
@fine_budget F charge body price -> @terminating_budget F (While g body) ticks ->
@fine_budget F charge (While g body)
(charge (While g body)+(charge (While g body)+price)*ticks).
Proof.
intros cost time s r t k M E ok W.
pose proof (time _ _ _ M E ok) as elapsed.
eapply N.le_trans with (m:=charge (While g body)+(charge (While g body)+price)*(clock s-clock t));[|nia].
eapply (ranked_fine_work charge g body
(fun st j=>mapped st /\ evaluate(While g body,st)=(r,t) /\ j=clock st-clock t) price);
[|exact (conj M (conj E eq_refl))|exact E|exact ok|exact W].
intros st j v res u [S [loop ->]] guard nz fuel run good;split.
- intros h H;exact (cost (dec_clock st) res u h S run good H).
- rewrite evaluate_eqn in loop;cbn [evaluate_body] in loop;rewrite fix_clock_evaluate,guard in loop.
assert (nonzero:bool_decide(v=n2w 0)=false) by (destruct (bool_decide _) eqn:H;[apply bool_decide_spec in H;contradiction|reflexivity]).
assert (positive:(clock st=?0)=false) by (apply N.eqb_neq;lia).
cbn [ValWord] in loop. rewrite nonzero,positive,run in loop.
pose proof (evaluate_clock _ _ _ _ run) as decrease;cbn [clock dec_clock set_clock] in decrease.
destruct res as [res|];[destruct res|];try solve [injection loop as _ <-;lia].
all:pose proof (evaluate_clock _ _ _ _ loop);
exists (clock u-clock t);split;[lia|split;[exact (mapped_preserved _ _ _ _ run S)|auto]].
Qed.
End Qbpg.

Module Qbvb.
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
Import Qkv QSD QaB.
Import Qgr Qrv.

Import string.
Import mlstring.
Import QN QT Qje.
Import Ast.

Import QsG Qa1 Qsx Qk2 QmS QSE Qg3.
Import QaM QuA Qgz.
Import Qu4 QaZ QaB.
Import QbQ QaZW.
Lemma countdown_store {F} key a e :
@terminating_budget F (While (positive_guard key) (Seq (Store a e) (subtract_one key))) (dimword 64-1).
Proof.
set (p:=Seq (Store a e) (subtract_one key)).
assert (delta:@acts F key p (fun w=>(w-n2w 1)%w)).
{ unfold p;apply (acts_seq _ _ _ (fun w=>w) (fun w=>(w-n2w 1)%w));[apply acts_keep;reflexivity|].
intros s w W;pose proof (subtract_state key s w W) as D;destruct (evaluate (subtract_one key,s)) as [[res|] t];[destruct res|];easy. }
intros s r t M E nt.
assert (B:clock s<=1*ordered_index w2n s key+clock t).
{ eapply (ranked_while _ _ (fun st k=>k=ordered_index w2n st key) 1);[|reflexivity|exact E|exact nt].
intros st k val res u -> G nz clk R good;destruct (positive_guard_word _ _ _ G nz) as (w & W & pos).
pose proof (source_cost_sound p 0 eq_refl (dec_clock st)) as spent;rewrite R in spent.
split;[cbn [snd clock set_clock dec_clock] in spent;lia|];rewrite (ordered_index_word _ _ _ _ W).
pose proof (delta (dec_clock st) w W) as D;rewrite R in D;destruct res as [res|];[destruct res|];try solve [exact pos|contradiction].
exists (ordered_index w2n u key);split;[|reflexivity];rewrite (ordered_index_word _ _ _ _ D),word_sub_w2n;
[change (w2n(n2w 1:word 64)) with 1;lia|apply WORD_LS;change (1<=w2n w);lia]. }
unfold ordered_index in B;destruct (FLOOKUP _ _) as [[[w]|fs|nm fs]|];try lia;pose proof (w2n_lt w);lia.
Qed.
Lemma correction_uniform {F} : @terminating_budget F divmnu_correction (dimword 64).
Proof.
intros s r t M E nt;pose proof (divmnu_correction_bound s t r M E nt) as B;unfold again_rank,ordered_index in B.
destruct (bool_decide (FLOOKUP (locals s) aga=Some(ValWord(n2w 1))));[|lia].
change (dimword 64) with 18446744073709551616 in *;destruct (FLOOKUP (locals s) qhat) as [[[w]|fs|nm fs]|];try lia;pose proof (w2n_lt w);change (dimword 64) with 18446744073709551616 in *;lia.
Qed.
Definition division_prices := single_digit_prices |+ (strlit "nlz32",0).
Lemma division_sound {F}: @term_sound F division_prices.
Proof.
apply put_term;[apply single_digit_sound|].
apply (term_checked_callee (strlit "nlz32") [(strlit "x",One)] (function_body guestFn_nlz32) One);
[vm_compute;reflexivity|apply (term_summarize single_digit_prices single_digit_sound);reflexivity].
Qed.

Ltac divide_quote :=
lazymatch goal with |- @terminating_budget ?F ?p _ =>
let ans := eval vm_compute in (nested_quote division_prices p) in
lazymatch ans with
| Some ?n => exact (@nested_quote_sound F division_prices division_sound p n eq_refl)
| None => lazymatch p with
| Seq _ _ => eapply term_seq;divide_quote
| If _ _ _ => eapply term_test;divide_quote
| Dec _ _ _ _ => apply term_decl;divide_quote
| DecCall _ _ ?f _ _ => eapply term_bind;[apply (division_sound f);reflexivity|divide_quote]
| While (Cmp Equal _ _) _ => exact (@correction_uniform F)
| While (Cmp Lower (Const _) (Var Local ?k)) (Seq (Store _ _) _) => apply countdown_store
| While (Cmp Lower (Const _) (Var Local ?k)) (Seq _ ?rest) => eapply (countdown_budget k rest);[reflexivity|divide_quote]
end end end.
Definition multi_division_price : { n:N | forall F,@terminating_budget F (function_body guestFn_divmnu) n }.
Proof.
eexists;intro F;cbv [function_body guestFn_divmnu body] ;divide_quote.
Defined.

Definition multi_division_ticks := proj1_sig multi_division_price.
End Qbvb.

Module Qbph.
Import Base.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import panLang.
Import panSem.
Import mlstring.
Import SourceSemantics.
Import Ast.
Import Qlj QdQ QU QN Qu4 QuA Qbpg QdD Qg3 QcE QaF QT QQ Qhv Qq2 QaN.
Open Scope N_scope.

Definition div_digit_work := match loop_prices statement_steps (function_body guestFn_div64by32) with
| Some(base,rate)=>Some(base+rate*32)|None=>None end.
Definition div_digit_seed f := if bool_decide (f=strlit "div64by32") then div_digit_work else None.
Local Opaque guest_table.
Lemma div_digit_seed_sound {F} : @normal_env F div_digit_seed.
Proof.
intros f args p ret n L Q;unfold div_digit_seed in Q;destruct (bool_decide _) eqn:A in Q;[|discriminate].
apply bool_decide_spec in A;subst.
assert (D:FLOOKUP guest_table (strlit "div64by32")=Some([(strlit "hi",One);(strlit "lo",One);(strlit "d",One)],(function_body guestFn_div64by32,Comb [One;One]))) by (vm_compute;reflexivity).
rewrite D in L;injection L as _ <- _. assert (P:loop_prices statement_steps (function_body guestFn_div64by32)=Some(15,35)) by (vm_compute;reflexivity).
unfold div_digit_work in Q;rewrite P in Q;injection Q as <-. intros s r t k M E ok W.
change (evaluate(function_body guestFn_div64by32,s)=(r,t)) in E.
pose proof (reflected_loop_work statement_steps (function_body guestFn_div64by32) 15 35 s k P W) as H.
pose proof (division32_price s (proj1 M)) as T;change (clock s<=32+clock(snd(evaluate(function_body guestFn_div64by32,s)))) in T.
rewrite E in H,T;cbn [snd] in H,T;nia.
Qed.
End Qbph.

Module Qbvc.
Import Base.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import panLang.
Import panSem.
Import mlstring.
Import SourceSemantics.
Import Ast.
Import Qlj QdQ QU QN Qu4 QuA Qbpg QdD Qg3 QcE QaF QT QQ Qhv Qq2 QaN.
Open Scope N_scope.

Import asm.
Import QsG Qbvb Qbph QaM QaZW QbQ.
Definition division_fine_seed f :=
if bool_decide (f=strlit "nlz32") then normal_quote div_digit_seed (function_body guestFn_nlz32)
else div_digit_seed f.
Lemma division_fine_seed_sound {F} : @normal_env F division_fine_seed.
Proof.
intros f args p ret n D P;unfold division_fine_seed in P;destruct (bool_decide _) eqn:A in P;
[|exact (div_digit_seed_sound _ _ _ _ _ D P)].
apply bool_decide_spec in A;subst f.
assert (L:FLOOKUP guest_table (strlit "nlz32")=Some([(strlit "x",One)],(function_body guestFn_nlz32,One))) by (vm_compute;reflexivity).
rewrite L in D;injection D as _ <- _. exact (normal_quote_sound _ div_digit_seed_sound _ _ P).
Qed.

Definition word_iterations := dimword 64.
Fixpoint division_loop_extra (depth:nat) (g:exp 64) (p:prog 64) : option N :=
match depth with O=>None | S d=>
option_map (fun b=>(statement_steps (While g p)+b)*word_iterations)
(normal_quote_using (division_loop_extra d) division_fine_seed p) end.
Definition division_work :=
normal_quote_using (division_loop_extra 2) division_fine_seed (function_body guestFn_divmnu).

Lemma countdown_work_cap {F} key rest price : framed key rest=true ->
@fine_budget F statement_steps (Seq (subtract_one key) rest) price ->
let p:=While (positive_guard key) (Seq (subtract_one key) rest) in
@fine_budget F statement_steps p (statement_steps p+(statement_steps p+price)*word_iterations).
Proof.
intros frame body p s r t k M E ok W.
assert (cap:ordered_index w2n s key<=word_iterations).
{ unfold ordered_index,word_iterations;destruct (FLOOKUP _ _) as [[[w]|fs|nm fs]|];try lia;pose proof (w2n_lt w);lia. }
eapply N.le_trans;[|apply N.add_le_mono_l;apply N.mul_le_mono_l;exact cap].
eapply (ranked_fine_work statement_steps _ _ (fun st j=>mapped st /\ j=ordered_index w2n st key) price);
[|exact (conj M eq_refl)|exact E|exact ok|exact W].
intros st j v res u [S ->] G nz fuel run good;split.
- intros h H;exact (body (dec_clock st) res u h S run good H).
- destruct (positive_guard_word _ _ _ G nz) as (w & input & pos).
rewrite (ordered_index_word _ _ _ _ input). destruct res as [res|];[destruct res|];try exact pos.
all:pose proof (countdown_running key rest (dec_clock st) u w _ frame input run ltac:(auto)) as after;
exists (ordered_index w2n u key);split;
[rewrite (ordered_index_word _ _ _ _ after),word_sub_w2n;
[change (w2n(n2w 1:word 64)) with 1;lia|apply WORD_LS;change (1<=w2n w);lia]
|split;[exact (mapped_preserved _ _ _ _ run S)|reflexivity]].
Qed.

Lemma division_loop_rule {F} d g p :
@loop_obligations (division_loop_extra d) F p ->
(forall price,@fine_budget F statement_steps p price ->
@fine_budget F statement_steps (While g p)
(statement_steps (While g p)+(statement_steps (While g p)+price)*word_iterations)) ->
forall extra,division_loop_extra (S d) g p=Some extra ->
@fine_budget F statement_steps (While g p) (statement_steps (While g p)+extra).
Proof.
intros loops count extra Q;cbn [division_loop_extra] in Q.
destruct (normal_quote_using _ _ _) as [b|] eqn:B in Q;[|discriminate].
injection Q as <-;apply count;exact (normal_quote_using_sound _ _ division_fine_seed_sound _ _ loops B).
Qed.
Lemma division_loop_ticks {F} g p b : @terminating_budget F (While g p) b ->
b<=word_iterations -> @terminating_budget F (While g p) word_iterations.
Proof. intros bound cap s r t M E ok;pose proof (bound s r t M E ok);lia. Qed.
Ltac division_iterations :=
lazymatch goal with |- forall _,_ => intros price cost end;
first [apply countdown_work_cap;[reflexivity|assumption]|
eapply while_work_from_local_ticks;[assumption|
eapply division_loop_ticks;[divide_quote|vm_compute;discriminate || reflexivity]]].
Ltac division_obligations :=
cbn [loop_obligations];repeat split;
match goal with
| |- forall _,division_loop_extra (S _) _ _ = _ -> _ =>
apply division_loop_rule;[division_obligations|division_iterations]
| |- True => exact Logic.I
end.
Lemma division_loops_checked {F} :
@loop_obligations (division_loop_extra 2) F (function_body guestFn_divmnu).
Proof. cbv [function_body guestFn_divmnu body];division_obligations. Qed.
Theorem division_work_sound {F} n : division_work=Some n ->
@fine_budget F statement_steps (function_body guestFn_divmnu) n.
Proof. apply normal_quote_using_sound;[apply division_fine_seed_sound|apply division_loops_checked]. Qed.
End Qbvc.

Module Qc9o.
Import Base.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import panLang.
Import panSem.
Import mlstring.
Import SourceSemantics.
Import Ast.
Import Qlj QdQ QU QN Qu4 QuA Qbpg QdD Qg3 QcE QaF QT QQ Qhv Qq2 QaN.
Open Scope N_scope.

Import QsG Qje Qk2 QmS Qmo QtF Qa1 Qsx QbVm QHz QgH.
Import panProps.

Definition scalar_tail := match div_body with Seq _ p=>p|_=>panLang.Skip end.
Lemma scalar_tail_ticks {F} : @guest_budget F scalar_tail 64.
Proof.
set (i:=strlit "i").
change scalar_tail with (Seq div_small_check
(Dec (strlit "q") One (Const (n2w 0)) (Dec (strlit "r") One (Const (n2w 0))
(Dec i One (Const (n2w 64)) (Seq (While (countdown_guard i)
(Seq (subtract_one i) div_step)) div_result))))).
change 64 with (0+64);apply sequence_budget;[exact (startup_tree_sound 32 div_small_check 0 eq_refl)|].
apply declaration_budget,declaration_budget. intros s C. apply dec_word_budget with (w:=n2w 64); [reflexivity|].
cbv zeta. set (entry := set_locals _ s). apply (seq_budget_at _ _ entry 64 0).
- exact (countdown_cost i div_step 0 eq_refl eq_refl entry (n2w 64)
ltac:(unfold has_word,entry; cbn [locals set_locals]; rewrite FLOOKUP_UPDATE; reflexivity)).
- intros t _;exact (source_cost_sound div_result 0 eq_refl t).
Qed.

Definition scalar_work :=
match normal_quote (cached_price (guest_prices 3)) div_zero_check,loop_prices statement_steps scalar_tail with
| Some a,Some(b,rate)=>Some(1+a+b+rate*64)|_,_=>None end.
Lemma scalar_work_sound {F} n : scalar_work=Some n -> @fine_budget F statement_steps div_body n.
Proof.
unfold scalar_work.
destruct (normal_quote _ div_zero_check) as [a|] eqn:A;[|discriminate].
destruct (loop_prices _ scalar_tail) as [[b rate]|] eqn:B;[|discriminate].
intros [= <-] s r t k M E ok W. change div_body with (Seq div_zero_check scalar_tail) in E,W.
rewrite source_work_unfold in W;cbn [work_layer] in W.
rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite fix_clock_evaluate in E.
destruct (source_work_total statement_steps div_zero_check s) as [j J].
rewrite <-source_work_unfold,J in W.
assert (env:@normal_env F (cached_price (guest_prices 3))) by
(intros f args p sh x L Q st out u h Map Run good Work;exact (guest_prices_sound 3 _ _ _ _ _ L Q st h Map Work)).
destruct (evaluate(div_zero_check,s)) as [[res|] u] eqn:R.
- injection E as <- <-;pose proof (normal_quote_sound _ env _ _ A s _ _ _ M R ok J).
injection W as <-;change (1+j<=1+a+b+rate*64);lia.
- pose proof (normal_quote_sound _ env _ _ A s _ _ _ M R ltac:(discriminate) J).
destruct (source_work_total statement_steps scalar_tail u) as [h Htail];rewrite <-source_work_unfold,Htail in W.
pose proof (reflected_loop_work statement_steps scalar_tail b rate u h B Htail) as bound.
pose proof (scalar_tail_ticks u (proj1 (mapped_preserved _ _ _ _ R M))) as fuel.
change (clock u<=64+clock(snd(evaluate(scalar_tail,u)))) in fuel;rewrite E in bound,fuel;cbn [snd] in bound,fuel.
injection W as <-;change (1+(j+h)<=1+a+b+rate*64);nia.
Qed.
Example scalar_work_checked : scalar_work=Some 2297.
Proof. vm_compute;reflexivity. Qed.
End Qc9o.

Module QbaL.
Import Base.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import QbVl Qbvb QuA Qrv Qhv QqU.
Open Scope N_scope.
Definition arithmetic_seed := tx_prices |+ (strlit "divmnu",multi_division_ticks) |+ (strlit "digits_len",dimword 64-1).
Definition arithmetic_names := List.map strlit ["u256_from_word";"mul64x64";"u256_mul";"u256_is_zero";"u256_add";"u256_mul_full";"trap_with";"u256_lt";"udivmod";"u256_to_digits";"digits_to_u256";"digits_divmod";"u256_divmod";"u256_div"].
Definition arithmetic_prices := fold_left add_nested arithmetic_names arithmetic_seed.



Import Ast.
Import QT Qgz Qg3.
Import panLang.
Definition taylor_body := function_body guestFn_taylor_exponential.
Definition taylor_step := match first_loop taylor_body with Some (_,p)=>p|None=>panLang.Skip end.
End QbaL.

Module QciC.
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
Import Qkv QSD QaB.
Import Qgr Qrv.

Import string.
Import mlstring.
Import QN QT Qje.
Import Ast.

Import QsG Qa1 Qsx Qk2 QmS QSE Qg3.
Import QaM QuA Qgz.
Import Qu4 QaZ QaB.
Import QbaL.
Definition until_zero (w:word 64) := if w2n w =? 0 then 1 else 1+(dimword 64-w2n w).
Lemma until_zero_positive w : 0<until_zero w.
Proof. unfold until_zero;destruct (_=?_);lia. Qed.
Lemma until_zero_next w : w2n w<>0 -> until_zero (w+n2w 1)%w < until_zero w.
Proof.
unfold until_zero;intros nz;destruct (N.eqb_spec (w2n w) 0);[contradiction|].
unfold word_add;rewrite w2n_n2w;change (w2n(n2w 1:word 64)) with 1.
pose proof (w2n_lt w);destruct (N.eq_dec (w2n w+1) (dimword 64)) as [->|diff].
- rewrite N.mod_same by discriminate;cbn [N.eqb];lia.
- rewrite N.mod_small by lia;destruct (N.eqb_spec (w2n w+1) 0);lia.
Qed.

 


Definition taylor_guard := Cmp Equal (Var Local (strlit "nz")) (Const(n2w 0)):exp 64.
End QciC.

Module QTz.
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
Import Qkv QSD QaB.
Import Qgr Qrv.

Import string.
Import mlstring.
Import QN QT Qje.
Import Ast.

Import QsG Qa1 Qsx Qk2 QmS QSE Qg3.
Import QaM QuA Qgz.
Import Qu4 QaZ QaB.
Import QbaL QciC.
Definition zw : panSem.v 64 := ValWord(n2w 0).
Definition zero256 : panSem.v 64 := panSem.RStruct [zw;zw;zw;zw].
Definition zero512 : panSem.v 64 := panSem.RStruct [zw;zw;zw;zw;zw;zw;zw;zw].
Lemma return_expr {F} e (s t:state 64 F) v :
evaluate(panLang.Return e,s)=(Some(panSem.Return v),t) -> eval s e=Some v.
Proof. rewrite evaluate_eqn;cbn [evaluate_body];destruct (eval s e);[|discriminate];destruct (_<=?_);[intros [= ->];reflexivity|discriminate]. Qed.
Lemma first_return {F} g e p (s t:state 64 F) v :
eval s g=Some(ValWord(n2w 1)) ->
evaluate(Seq (If g (panLang.Return e) panLang.Skip) p,s)=(Some(panSem.Return v),t) ->
eval s e=Some v.
Proof.
intros G;rewrite evaluate_eqn;cbn [evaluate_body];rewrite fix_clock_evaluate.
rewrite (evaluate_eqn (If _ _ _));cbn [evaluate_body];rewrite G.
change (negb (bool_decide ((n2w 1:word 64)=n2w 0))) with true.
rewrite (evaluate_eqn (panLang.Return e));cbn [evaluate_body];destruct (eval s e);[|discriminate].
destruct (_<=?_);[intros [= -> _];reflexivity|discriminate].
Qed.
Lemma from_word_zero {F} (s t:state 64 F) v : has_word s (strlit "w") (n2w 0) ->
evaluate(function_body guestFn_u256_from_word,s)=(Some(panSem.Return v),t) -> v=zero256.
Proof.
intros W E;apply return_expr in E;cbn [eval extra.OPT_MMAP] in E;rewrite W in E;injection E as <-;reflexivity.
Qed.
Lemma is_zero_zero {F} (s t:state 64 F) v : FLOOKUP (locals s) (strlit "a")=Some zero256 ->
evaluate(function_body guestFn_u256_is_zero,s)=(Some(panSem.Return v),t) -> v=ValWord(n2w 1).
Proof.
intros W E;eapply first_return in E;[injection E as <-;reflexivity|cbn [eval extra.OPT_MMAP];rewrite W;reflexivity].
Qed.
Lemma divmod_zero_divisor {F} (s t:state 64 F) v : FLOOKUP (locals s) (strlit "b")=Some zero256 ->
evaluate(function_body guestFn_u256_divmod,s)=(Some(panSem.Return v),t) -> v=zero512.
Proof.
intros W E;eapply first_return in E;[injection E as <-;reflexivity|cbn [eval extra.OPT_MMAP];rewrite W;reflexivity].
Qed.

Lemma returned_bind {F} name sh f es p (s t:state 64 F) out :
evaluate(DecCall name sh f es p,s)=(Some(panSem.Return out),t) ->
exists vs b ls rt val z u, extra.OPT_MMAP (eval s) es=Some vs /\
lookup_code (code s) f vs=Some(b,(ls,rt)) /\
evaluate(b,set_locals ls (dec_clock s))=(Some(panSem.Return val),z) /\
evaluate(p,set_var name val (set_locals (locals s) z))=(Some(panSem.Return out),u).
Proof.
rewrite evaluate_eqn;cbn [evaluate_body].
destruct (extra.OPT_MMAP _ _) as [vs|] eqn:Args;[|discriminate].
destruct (lookup_code _ _ _) as [[b [ls rt]]|] eqn:Look;[|discriminate].
destruct (clock s=?0);[discriminate|];rewrite fix_clock_evaluate.
destruct (evaluate(b,_)) as [[r|] z] eqn:B;[destruct r|];try discriminate.
destruct (_ && _)%bool;[|discriminate]. destruct (evaluate(p,_)) as [r u] eqn:U.
intros [= -> _];exists vs,b,ls,rt,v,z,u;repeat split;assumption || reflexivity.
Qed.
Lemma divmod_lookup : FLOOKUP guest_table (strlit "u256_divmod")=
Some ([(strlit "a",Comb [One;One;One;One]);(strlit "b",Comb [One;One;One;One])],
(function_body guestFn_u256_divmod,Comb [One;One;One;One;One;One;One;One])).
Proof. vm_compute;reflexivity. Qed.
Local Opaque guest_table.
Lemma divide_zero_divisor {F} (s t:state 64 F) v : code s=guest_table ->
FLOOKUP (locals s) (strlit "b")=Some zero256 ->
evaluate(function_body guestFn_u256_div,s)=(Some(panSem.Return v),t) -> v=zero256.
Proof.
intros C W E;destruct (returned_bind _ _ _ _ _ _ _ _ E) as (vs & b & ls & rt & val & z & u & args & L & calc & ret).
cbn [extra.OPT_MMAP eval] in args;rewrite W in args.
destruct (FLOOKUP (locals s) (strlit "a")) as [a|];[|discriminate];injection args as <-.
unfold lookup_code in L;rewrite C,divmod_lookup in L;destruct (_ && _)%bool;[injection L as <- <- <-|discriminate].
apply divmod_zero_divisor in calc;[subst val|change (FLOOKUP (FEMPTY |+ (strlit "a",a) |+ (strlit "b",zero256)) (strlit "b")=Some zero256);rewrite FLOOKUP_UPDATE;reflexivity].
apply return_expr in ret;cbn [eval extra.OPT_MMAP set_var set_locals locals] in ret;rewrite FLOOKUP_UPDATE in ret;injection ret as <-;reflexivity.
Qed.
End QTz.

Module Qazq.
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
Import Qkv QSD QaB.
Import Qgr Qrv.

Import string.
Import mlstring.
Import QN QT Qje.
Import Ast.

Import QsG Qa1 Qsx Qk2 QmS QSE Qg3.
Import QaM QuA Qgz.
Import Qu4 QaZ QaB.
Import QTz QaU.
Definition zero128 : panSem.v 64 := panSem.RStruct [zw;zw].
Lemma return_after_primitive {F} dst op es p (s t:state 64 F) out :
evaluate(Seq (Primitive dst op es) p,s)=(Some(panSem.Return out),t) ->
exists vs v,extra.OPT_MMAP (eval s) es=Some vs /\ pan_primop op vs=Some v /\ evaluate(p,set_var dst v s)=(Some(panSem.Return out),t).
Proof.
rewrite evaluate_eqn;cbn [evaluate_body];rewrite fix_clock_evaluate.
rewrite (evaluate_eqn (Primitive _ _ _));cbn [evaluate_body].
destruct (extra.OPT_MMAP _ _) as [vs|];[|discriminate];destruct (pan_primop _ _) as [v|] eqn:P;[|discriminate].
destruct (is_valid_value _ _ _ _);[intro E;exists vs,v;repeat split;assumption || reflexivity|discriminate].
Qed.
Lemma mul_zero_word (w:word 64) : (n2w 0*w)%w=n2w 0.
Proof. exact (proj1 (WORD_MULT_CLAUSES w w)). Qed.
Lemma mul_word_zero {F} (s t:state 64 F) b v :
has_word s (strlit "a") (n2w 0) -> has_word s (strlit "b") b ->
evaluate(function_body guestFn_mul64x64,s)=(Some(panSem.Return v),t) -> v=zero128.
Proof.
intros A B E;unfold function_body in E;cbn [guestFn_mul64x64 body] in E;unfold has_word in A,B.
Ltac mul_eval H A B :=
cbn [eval extra.OPT_MMAP set_var set_locals locals] in H;
repeat rewrite FLOOKUP_UPDATE in H;
repeat match type of H with context [if decide ?p then ?x else ?y] =>
let q:=constr:(if decide p then x else y) in first [change q with x in H|change q with y in H] end;
rewrite ?A,?B in H.
repeat lazymatch type of E with
| evaluate (Dec _ _ _ _,_)=_ =>
let D:=fresh "D" in let v':=fresh "v" in let u:=fresh "u" in
destruct (returned_decl _ _ _ _ _ _ _ E) as (v' & u & D & E' & _);clear E;rename E' into E;
mul_eval D A B;injection D as <-
| evaluate (Seq (Primitive _ _ _) _,_)=_ =>
let D:=fresh "D" in let vs:=fresh "vs" in let v':=fresh "v" in
destruct (return_after_primitive _ _ _ _ _ _ _ E) as (vs & v' & D & P & E');clear E;rename E' into E;
mul_eval D A B;injection D as <-;injection P as <-
end.
apply return_expr in E;mul_eval E A B;injection E as <-.
change ((n2w 0:word 64) >>> (32 mod dimword 64))%w with (n2w 0:word 64).
repeat rewrite mul_zero_word;reflexivity.
Qed.

Definition word256 (w:word 64) : panSem.v 64 := panSem.RStruct [ValWord w;zw;zw;zw].
Lemma mul64_lookup : FLOOKUP guest_table (strlit "mul64x64")=
Some ([(strlit "a",One);(strlit "b",One)],(function_body guestFn_mul64x64,Comb [One;One])).
Proof. vm_compute;reflexivity. Qed.
Local Opaque guest_table.
End Qazq.

Module QciD.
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
Import Qkv QSD QaB.
Import Qgr Qrv.

Import string.
Import mlstring.
Import QN QT Qje.
Import Ast.

Import QsG Qa1 Qsx Qk2 QmS QSE Qg3.
Import QaM QuA Qgz.
Import Qu4 QaZ QaB.
Import QTz Qazq QaU.
Local Opaque guest_table.
Lemma mul64_has_rhs {F} (s t:state 64 F) v :
evaluate(function_body guestFn_mul64x64,s)=(Some(panSem.Return v),t) -> exists w,has_word s (strlit "b") w.
Proof.
intros E;unfold function_body in E;cbn [guestFn_mul64x64 body] in E.
do 2 (destruct (returned_decl _ _ _ _ _ _ _ E) as (? & ? & L & E' & _);clear E;rename E' into E;try clear L).
destruct (returned_decl _ _ _ _ _ _ _ E) as (z & u & D & _).
cbn [eval extra.OPT_MMAP set_var set_locals locals] in D;rewrite !FLOOKUP_UPDATE in D.
destruct (FLOOKUP (locals s) (strlit "b")) as [[[w]|fs|nm fs]|] eqn:W;try discriminate;exists w;exact W.
Qed.
Lemma mul64_any_rhs {F} (s t:state 64 F) pc ls sh b v :
lookup_code guest_table (strlit "mul64x64") [zw;b]=Some(pc,(ls,sh)) ->
evaluate(pc,set_locals ls s)=(Some(panSem.Return v),t) -> v=zero128.
Proof.
intros L E;unfold lookup_code in L;rewrite mul64_lookup in L;destruct (_ && _)%bool;[injection L as <- <- <-|discriminate].
destruct (mul64_has_rhs _ _ _ E) as [w W];eapply mul_word_zero;[|exact W|exact E].
unfold has_word;change (FLOOKUP (FEMPTY |+ (strlit "a",zw) |+ (strlit "b",b)) (strlit "a")=Some zw);
rewrite !FLOOKUP_UPDATE;reflexivity.
Qed.

Lemma zero_mul_bind {F} dst sh a b p (s t:state 64 F) out :
code s=guest_table -> eval s a=Some zw ->
evaluate(DecCall dst sh (strlit "mul64x64") [a;b] p,s)=(Some(panSem.Return out),t) ->
exists z u:state 64 F,code z=guest_table /\ evaluate(p,set_var dst zero128 (set_locals (locals s) z))=(Some(panSem.Return out),u).
Proof.
intros C A E;destruct (returned_bind _ _ _ _ _ _ _ _ E) as (vs & pc & ls & rt & value & z & u & args & L & calc & R).
cbn [extra.OPT_MMAP] in args;rewrite A in args;destruct (eval s b);[injection args as <-|discriminate].
rewrite C in L;pose proof (mul64_any_rhs (dec_clock s) z _ _ _ _ _ L calc) as ->.
exists z,u;split;[rewrite (evaluate_code_invariant _ _ _ _ calc);exact C|exact R].
Qed.
Lemma after_assignment {F} dst e p (s t:state 64 F) out :
evaluate(Seq (Assign Local dst e) p,s)=(Some(panSem.Return out),t) ->
exists v,eval s e=Some v /\ evaluate(p,set_var dst v s)=(Some(panSem.Return out),t).
Proof.
rewrite evaluate_eqn;cbn [evaluate_body];rewrite fix_clock_evaluate.
rewrite (evaluate_eqn (Assign _ _ _));cbn [evaluate_body];destruct (eval s e);[|discriminate].
destruct (is_valid_value _ _ _ _);[eauto|discriminate].
Qed.
Definition mul_paths := match function_body guestFn_u256_mul with
|Seq (If _ fast _) slow=>(fast,slow)|_=>(panLang.Skip,panLang.Skip) end.
Definition only_zero {F} (s:state 64 F) e := forall v,eval s e=Some v -> v=zw.
Lemma mul_only_zero {F} (s:state 64 F) a b : eval s a=Some zw -> only_zero s (Panop Mul [a;b]).
Proof. unfold only_zero;intros A v;cbn [eval extra.OPT_MMAP];rewrite A;destruct (eval s b) as [[[w]|fs|nm fs]|];try discriminate.
change (Some(ValWord(n2w 0*w)%w)=Some v -> v=zw);rewrite mul_zero_word;intros [= <-];reflexivity.
Qed.
Lemma add8_only_zero {F} (s:state 64 F) a b c d e f g h :
only_zero s a -> only_zero s b -> only_zero s c -> only_zero s d -> only_zero s e -> only_zero s f -> only_zero s g -> only_zero s h -> only_zero s (Op Add [a;b;c;d;e;f;g;h]).
Proof.
intros A B C D E Fz G H v;cbn [eval extra.OPT_MMAP].
destruct (eval s a) as [x|] eqn:L;[pose proof (A x L) as ->;clear L|discriminate].
destruct (eval s b) as [x|] eqn:L;[pose proof (B x L) as ->;clear L|discriminate].
destruct (eval s c) as [x|] eqn:L;[pose proof (C x L) as ->;clear L|discriminate].
destruct (eval s d) as [x|] eqn:L;[pose proof (D x L) as ->;clear L|discriminate].
destruct (eval s e) as [x|] eqn:L;[pose proof (E x L) as ->;clear L|discriminate].
destruct (eval s f) as [x|] eqn:L;[pose proof (Fz x L) as ->;clear L|discriminate].
destruct (eval s g) as [x|] eqn:L;[pose proof (G x L) as ->;clear L|discriminate].
destruct (eval s h) as [x|] eqn:L;[pose proof (H x L) as ->;clear L|discriminate].
intros [= <-];reflexivity.
Qed.
Lemma mul_paths_zero {F} (s t:state 64 F) v (fast:bool) :
code s=guest_table -> FLOOKUP (locals s) (strlit "a")=Some zero256 ->
evaluate((if fast then fst mul_paths else snd mul_paths),s)=(Some(panSem.Return v),t) -> v=zero256.
Proof.
intros C A E;destruct fast;cbn [mul_paths function_body guestFn_u256_mul body fst snd] in E.
Ltac local_rhs H :=
cbn [eval extra.OPT_MMAP set_var set_locals locals] in H;
repeat rewrite FLOOKUP_UPDATE in H;
repeat match type of H with context [if decide ?p then ?x else ?y] =>
let q:=constr:(if decide p then x else y) in first [change q with x in H|change q with y in H] end.
Ltac known_zero A :=
cbn [eval set_var set_locals locals];repeat rewrite FLOOKUP_UPDATE;
repeat match goal with |- context [if decide ?p then ?x else ?y] =>
let q:=constr:(if decide p then x else y) in first [change q with x|change q with y] end;rewrite A;reflexivity.
all: repeat lazymatch type of E with
| evaluate(DecCall _ _ _ [?a;_] _,?st)=_ =>
let AZ:=fresh "AZ" in assert (AZ:eval st a=Some zw) by (known_zero A);
let z:=fresh "z" in let u:=fresh "u" in let Cz:=fresh "Cz" in
destruct (zero_mul_bind _ _ _ _ _ st _ _ ltac:(cbn [set_var set_locals code];assumption) AZ E) as (z & u & Cz & E');clear E AZ;rename E' into E
| evaluate(Dec _ _ (Op Add [_;_;_;_;_;_;_;_]) _ ,?st)=_ =>
destruct (returned_decl _ _ _ _ _ _ _ E) as (v' & ? & D & E' & _);clear E;rename E' into E;
assert (Z:v'=zw) by (eapply add8_only_zero;[| | | | | | | |exact D];
first [apply mul_only_zero;known_zero A|intros value H;local_rhs H;injection H as <-;reflexivity]);subst v'
| evaluate(Dec _ _ _ _,_)=_ =>
destruct (returned_decl _ _ _ _ _ _ _ E) as (? & ? & D & E' & _);clear E;rename E' into E;local_rhs D;try (change (Some zw=Some _) in D);injection D as <-
| evaluate(Seq (Assign _ _ _) _,_)=_ =>
destruct (after_assignment _ _ _ _ _ _ E) as (? & D & E');clear E;rename E' into E;local_rhs D;injection D as <-
| evaluate(Seq (Primitive _ _ _) _,_)=_ =>
destruct (return_after_primitive _ _ _ _ _ _ _ E) as (? & ? & D & P & E');clear E;rename E' into E;local_rhs D;injection D as <-;try (change (Some zero128=Some _) in P);injection P as <-
end.
all:apply return_expr in E;local_rhs E;injection E as <-;reflexivity.
Qed.

Lemma branch_paths {F} g a b (s t:state 64 F) v :
(forall u,evaluate(a,s)<>(None,u)) ->
evaluate(Seq (If g a panLang.Skip) b,s)=(Some(panSem.Return v),t) ->
evaluate(a,s)=(Some(panSem.Return v),t) \/ evaluate(b,s)=(Some(panSem.Return v),t).
Proof.
intros nofall;rewrite evaluate_eqn;cbn [evaluate_body];rewrite fix_clock_evaluate.
rewrite (evaluate_eqn (If _ _ _));cbn [evaluate_body].
destruct (eval s g) as [[[w]|fs|nm fs]|];try discriminate;destruct (negb _).
- destruct (evaluate(a,s)) as [[r|] u] eqn:R;[intros [= -> ->];auto|exfalso;exact (nofall _ eq_refl)].
- rewrite (evaluate_eqn panLang.Skip);auto.
Qed.
Lemma mul_zero_any {F} (s t:state 64 F) v :
code s=guest_table -> FLOOKUP (locals s) (strlit "a")=Some zero256 ->
evaluate(function_body guestFn_u256_mul,s)=(Some(panSem.Return v),t) -> v=zero256.
Proof.
intros C A E;eapply branch_paths in E;[destruct E as [U|U];[exact (mul_paths_zero s t v true C A U)|exact (mul_paths_zero s t v false C A U)]|].
intros u U;destruct (normal_bind _ _ _ _ _ _ _ U) as (vs & pc & ls & sh & value & z & q & args & L & calc & R & _).
rewrite evaluate_eqn in R;cbn [evaluate_body] in R;match type of R with context [eval ?st ?expr]=>destruct (eval st expr) end;[match type of R with context [if ?c then _ else _]=>destruct c end|];discriminate.
Qed.
End QciD.

Module Qeu.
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
Import Qkv QSD QaB.
Import Qgr Qrv.

Import string.
Import mlstring.
Import QN QT Qje.
Import Ast.

Import QsG Qa1 Qsx Qk2 QmS QSE Qg3.
Import QaM QuA Qgz.
Import Qu4 QaZ QaB.
Import Qazq QTz QciC QbaL QciD.
Definition returns_on {F} name args value := forall pc ls sh (s t:state 64 F) v,
code s=guest_table -> lookup_code guest_table name args=Some(pc,(ls,sh)) ->
evaluate(pc,set_locals ls s)=(Some(panSem.Return v),t) -> v=value.
Lemma from_lookup : FLOOKUP guest_table (strlit "u256_from_word")=
Some ([(strlit "w",One)],(function_body guestFn_u256_from_word,Comb [One;One;One;One])).
Proof. vm_compute;reflexivity. Qed.
Lemma iszero_lookup : FLOOKUP guest_table (strlit "u256_is_zero")=
Some ([(strlit "a",Comb [One;One;One;One])],(function_body guestFn_u256_is_zero,One)).
Proof. vm_compute;reflexivity. Qed.
Definition binary_args := [(strlit "a",Comb [One;One;One;One]);(strlit "b",Comb [One;One;One;One])].
Lemma product_lookup : FLOOKUP guest_table (strlit "u256_mul")=Some(binary_args,(function_body guestFn_u256_mul,Comb [One;One;One;One])).
Proof. vm_compute;reflexivity. Qed.
Lemma quotient_lookup : FLOOKUP guest_table (strlit "u256_div")=Some(binary_args,(function_body guestFn_u256_div,Comb [One;One;One;One])).
Proof. vm_compute;reflexivity. Qed.
Local Opaque guest_table.
Ltac guest_entry L tab :=
unfold lookup_code in L;rewrite tab in L;destruct (_ && _)%bool;[injection L as <- <- <-|discriminate].
Lemma from_zero_call {F} : @returns_on F (strlit "u256_from_word") [zw] zero256.
Proof.
intros pc ls sh s t v C L E;guest_entry L from_lookup;eapply from_word_zero;[|exact E]. unfold has_word;change (FLOOKUP (FEMPTY |+ (strlit "w",zw)) (strlit "w")=Some zw);rewrite FLOOKUP_UPDATE;reflexivity.
Qed.
Lemma iszero_call {F} : @returns_on F (strlit "u256_is_zero") [zero256] (ValWord(n2w 1)).
Proof.
intros pc ls sh s t v C L E;guest_entry L iszero_lookup;eapply is_zero_zero;[|exact E].
change (FLOOKUP (FEMPTY |+ (strlit "a",zero256)) (strlit "a")=Some zero256);rewrite FLOOKUP_UPDATE;reflexivity.
Qed.
Lemma product_zero_call {F} b : @returns_on F (strlit "u256_mul") [zero256;b] zero256.
Proof.
intros pc ls sh s t v C L E;guest_entry L product_lookup;eapply mul_zero_any;[| |exact E];[exact C|].
change (FLOOKUP (FEMPTY |+ (strlit "a",zero256) |+ (strlit "b",b)) (strlit "a")=Some zero256);rewrite !FLOOKUP_UPDATE;reflexivity.
Qed.
Lemma quotient_zero_call {F} a : @returns_on F (strlit "u256_div") [a;zero256] zero256.
Proof.
intros pc ls sh s t v C L E;guest_entry L quotient_lookup;eapply divide_zero_divisor;[| |exact E];[exact C|].
change (FLOOKUP (FEMPTY |+ (strlit "a",a) |+ (strlit "b",zero256)) (strlit "b")=Some zero256);rewrite FLOOKUP_UPDATE;reflexivity.
Qed.
Lemma assignment_call {F} dst f args (s t:state 64 F) :
evaluate(Call (Some(Some(Local,dst),None)) f args,s)=(None,t) ->
exists vs pc ls sh val u,extra.OPT_MMAP (eval s) args=Some vs /\ lookup_code (code s) f vs=Some(pc,(ls,sh)) /\
evaluate(pc,set_locals ls (dec_clock s))=(Some(panSem.Return val),u) /\ t=set_var dst val (set_locals (locals s) u).
Proof.
rewrite evaluate_eqn;cbn [evaluate_body];destruct (extra.OPT_MMAP _ _) as [vs|];[|discriminate].
destruct (lookup_code _ _ _) as [[pc [ls sh]]|] eqn:L;[|discriminate];destruct (clock s=?0);[discriminate|];rewrite fix_clock_evaluate.
destruct (evaluate(pc,_)) as [[res|] u] eqn:U;[destruct res|];try discriminate.
destruct (negb _);[discriminate|];destruct (is_valid_value _ _ _ _);[intros [= <-];exists vs,pc,ls,sh,v,u;repeat split;assumption || reflexivity|discriminate].
Qed.
End Qeu.

Module Qc9p.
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
Import Qkv QSD QaB.
Import Qgr Qrv.

Import string.
Import mlstring.
Import QN QT Qje.
Import Ast.

Import QsG Qa1 Qsx Qk2 QmS QSE Qg3.
Import QaM QuA Qgz.
Import Qu4 QaZ QaB.
Import Qeu QTz Qazq QciD QciC QbaL.
Local Opaque guest_table.
Ltac clean_slots H :=
cbn [extra.OPT_MMAP eval set_var set_locals locals leave_local] in H;
repeat rewrite FLOOKUP_UPDATE in H;
repeat match type of H with context [if decide ?p then ?x else ?y] =>
let q:=constr:(if decide p then x else y) in first [change q with x in H|change q with y in H] end.
Lemma frame_normal {F} p (s t:state 64 F) key : evaluate(p,s)=(None,t) -> framed key p=true -> FLOOKUP (locals t) key=FLOOKUP (locals s) key.
Proof. intros E H;exact (framed_sound _ _ H s t None E Logic.I). Qed.
Lemma taylor_clears {F} (s t:state 64 F) : mapped s -> has_word s (strlit "i") (n2w 0) ->
evaluate(taylor_step,s)=(None,t) -> eval t taylor_guard=Some zw.
Proof.
intros M I E;cbv [taylor_step taylor_body first_loop function_body guestFn_taylor_exponential body] in E.
destruct (seq_done _ _ _ _ E) as (s1 & call_out & tail).
assert (I1:has_word s1 (strlit "i") (n2w 0)) by
(unfold has_word;rewrite (frame_normal _ s s1 (strlit "i") call_out eq_refl);exact I).
destruct (normal_bind _ _ _ _ _ _ _ tail) as (vs & pc & ls & sh & val & z & u & args & L & calc & R & ->).
set (prod:=set_var _ _ _) in R.
assert (Ip:has_word prod (strlit "i") (n2w 0)) by
(unfold has_word,prod;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact I1).
assert (Cp:code prod=guest_table) by (unfold prod;cbn [set_var set_locals code];rewrite (evaluate_code_invariant _ _ _ _ calc);cbn [dec_clock set_locals set_clock code];rewrite (evaluate_code_invariant _ _ _ _ call_out);exact (proj1 M)).
destruct (seq_done _ _ _ _ R) as (s2 & guard & rest).
assert (I2:has_word s2 (strlit "i") (n2w 0)) by (unfold has_word;rewrite (frame_normal _ prod s2 (strlit "i") guard eq_refl);exact Ip).
assert (C2:code s2=guest_table) by (rewrite (evaluate_code_invariant _ _ _ _ guard);exact Cp).
destruct (normal_decl _ _ _ _ _ _ rest) as (pv & u2 & P & D & ->).
set (st:=set_var _ _ _) in D.
destruct (normal_bind _ _ _ _ _ _ _ D) as (va & pc2 & ls2 & sh2 & di & z2 & u3 & vaeq & L2 & calc2 & tail2 & ->).
unfold st in vaeq;clean_slots vaeq;rewrite I2 in vaeq;injection vaeq as <-.
assert (Cst:code st=guest_table) by exact C2;rewrite Cst in L2.
pose proof (@from_zero_call F _ _ _ (dec_clock st) z2 di Cst L2 calc2) as ->.
set (d:=set_var _ _ _) in tail2.
assert (Dcode:code d=guest_table) by (unfold d;cbn [set_var set_locals code];rewrite (evaluate_code_invariant _ _ _ _ calc2);exact Cst).
destruct (seq_done _ _ _ _ tail2) as (s3 & mul & tail3).
destruct (assignment_call _ _ _ _ _ mul) as (xs & pc3 & ls3 & sh3 & vd & z3 & xsE & L3 & calc3 & ->).
unfold d in xsE;clean_slots xsE;destruct (FLOOKUP (locals st) (strlit "den"));[injection xsE as <-|discriminate].
rewrite Dcode in L3;pose proof (@product_zero_call F _ _ _ _ (dec_clock d) z3 _ Dcode L3 calc3) as ->.
set (den:=set_var _ _ _) in tail3.
assert (Cden:code den=guest_table) by (unfold den;cbn [set_var set_locals code];rewrite (evaluate_code_invariant _ _ _ _ calc3);exact Dcode).
destruct (seq_done _ _ _ _ tail3) as (s4 & div & tail4).
destruct (assignment_call _ _ _ _ _ div) as (ys & pc4 & ls4 & sh4 & acc & z4 & ysE & L4 & calc4 & ->).
unfold den in ysE;clean_slots ysE;destruct (FLOOKUP (locals d) (strlit "p"));[injection ysE as <-|discriminate].
rewrite Cden in L4;pose proof (@quotient_zero_call F _ _ _ _ (dec_clock den) z4 _ Cden L4 calc4) as ->.
set (ac:=set_var _ _ _) in tail4.
assert (Cac:code ac=guest_table) by (unfold ac;cbn [set_var set_locals code];rewrite (evaluate_code_invariant _ _ _ _ calc4);exact Cden).
destruct (seq_done _ _ _ _ tail4) as (s5 & incremented & test).
assert (Acc:FLOOKUP (locals s5) (strlit "acc")=Some zero256).
{ rewrite (frame_normal _ ac s5 (strlit "acc") incremented eq_refl);unfold ac;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity. }
assert (C5:code s5=guest_table) by (rewrite (evaluate_code_invariant _ _ _ _ incremented);exact Cac).
destruct (assignment_call _ _ _ _ _ test) as (zs & pc5 & ls5 & sh5 & nz & z5 & zsE & L5 & calc5 & ->).
clean_slots zsE;rewrite Acc in zsE;injection zsE as <-;rewrite C5 in L5;pose proof (@iszero_call F _ _ _ (dec_clock s5) z5 _ C5 L5 calc5) as ->.
cbn [taylor_guard leave_local eval set_var set_locals locals];repeat rewrite FLOOKUP_pan_res_var_thm;rewrite FLOOKUP_UPDATE;reflexivity.
Qed.
End Qc9p.

Module QbjX.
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
Import Qkv QSD QaB.
Import Qgr Qrv.

Import string.
Import mlstring.
Import QN QT Qje.
Import Ast.

Import QsG Qa1 Qsx Qk2 QmS QSE Qg3.
Import QaM QuA Qgz.
Import Qu4 QaZ QaB.
Import Qeu QTz Qazq QciD QciC QbaL.

Import Qhi Qc9p QbQ QcE QaN QaF QdD.
Local Opaque guest_table.
Lemma taylor_next_word {F} (s t:state 64 F) :
evaluate(taylor_step,s)=(None,t) -> exists w,has_word t (strlit "i") w.
Proof.
intro E;cbv [taylor_step taylor_body first_loop function_body guestFn_taylor_exponential body] in E.
destruct (seq_done _ _ _ _ E) as (s1 & first & tail).
destruct (normal_bind _ _ _ _ _ _ _ tail) as (vs & pc & ls & sh & val & z & u & args & L & calc & R & ->).
destruct (seq_done _ _ _ _ R) as (s2 & guard & rest).
destruct (normal_decl _ _ _ _ _ _ rest) as (pv & u2 & P & D & ->).
destruct (normal_bind _ _ _ _ _ _ _ D) as (va & pc2 & ls2 & sh2 & di & z2 & u3 & vaeq & L2 & calc2 & tail2 & ->).
destruct (seq_done _ _ _ _ tail2) as (s3 & mul & tail3).
destruct (seq_done _ _ _ _ tail3) as (s4 & div & tail4).
destruct (seq_done _ _ _ _ tail4) as (s5 & inc & test).
destruct (assignment_state _ _ _ _ inc) as (v & valof & ->).
cbn [eval extra.OPT_MMAP] in valof.
destruct (FLOOKUP (locals s4) (strlit "i")) as [[[w]|fs|nm fs]|] eqn:I;try discriminate valof.
injection valof as <-.
unfold has_word;cbn [leave_local locals set_var set_locals];repeat rewrite FLOOKUP_pan_res_var_thm.
rewrite (frame_normal _ _ _ (strlit "i") test eq_refl);cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;eexists;reflexivity.
Qed.

Lemma until_zero_cap w : until_zero w<=dimword 64.
Proof. unfold until_zero;destruct (N.eqb_spec (w2n w) 0);change (dimword 64) with 18446744073709551616;lia. Qed.

Definition taylor_loop_extra callee (_:exp 64) (_:prog 64) :=
option_map (fun n=>(statement_steps (While taylor_guard taylor_step)+n)*(1+dimword 64))
(normal_quote callee taylor_step).
Lemma taylor_loop_fine {F} price : @fine_budget F statement_steps taylor_step price ->
let p:=While taylor_guard taylor_step in
@fine_budget F statement_steps p (statement_steps p+(statement_steps p+price)*(1+dimword 64)).
Proof.
intros paid p s r t k M E ok W.
set (inv:=fun (st:state 64 F) j=>mapped st /\
(j=1+dimword 64 \/ (j=0 /\ eval st taylor_guard=Some(ValWord(n2w 0))) \/
exists w,has_word st (strlit "i") w /\ j=until_zero w)).
eapply (ranked_fine_work statement_steps taylor_guard taylor_step inv price);
[|exact (conj M (or_introl eq_refl))|exact E|exact ok|exact W].
intros st j v res u [Map rank] G nz fuel run good;split.
- intros h H;exact (paid (dec_clock st) res u h Map run good H).
- destruct rank as [->|[[-> off]|[x [X ->]]]].
+ destruct res as [res|];[destruct res|];try solve [change (0<1+dimword 64);lia].
* exfalso;exact (no_continue_checked taylor_step eq_refl _ _ run).
* destruct (taylor_next_word _ _ run) as (w & V);exists (until_zero w);split;
[pose proof (until_zero_cap w);lia|split;[exact (mapped_preserved _ _ _ _ run Map)|right;right;eauto]].
+ rewrite off in G;injection G as <-;contradiction.
+ pose proof (nested_stride_sound (strlit "i") taylor_step 1 eq_refl (dec_clock st) x X) as step;rewrite run in step.
destruct res as [res|];[destruct res|];try solve [apply until_zero_positive|contradiction].
destruct (N.eqb_spec (w2n x) 0) as [z|pos].
* assert (x=n2w 0) by (apply word_eq_w2n;exact z);subst x.
exists 0;split;[apply until_zero_positive|split;[exact (mapped_preserved _ _ _ _ run Map)|right;left;split;[reflexivity|exact (taylor_clears (dec_clock st) u Map X run)]]].
* exists (until_zero (x+n2w 1)%w);split;[apply until_zero_next,pos|split;[exact (mapped_preserved _ _ _ _ run Map)|right;right;eauto]].
Qed.
Lemma taylor_loop_checked {F} callee : @normal_env F callee ->
@loop_obligations (taylor_loop_extra callee) F taylor_body.
Proof.
intros env;cbn [taylor_body function_body guestFn_taylor_exponential body loop_obligations];repeat split.
intros extra P;unfold taylor_loop_extra in P;destruct (normal_quote callee taylor_step) as [price|] eqn:Q in P;[|discriminate].
injection P as <-;exact (taylor_loop_fine price (normal_quote_sound _ env _ _ Q)).
Qed.
End QbjX.

Module Qc9q.
Import Base.
Import words.
Import panLang.
Import panSem.
Import Ast.
Import SourceSemantics Parameters.
Import QT Qa1 Qy9 Qkv QaZ QcE QaN QaF QQ QdD QbVm.
Open Scope N_scope.

Definition hash_iteration_work := 4754648284998636942772.
Example hash_iteration_checked :
normal_quote (cached_price (guest_prices 3)) hash_step = Some hash_iteration_work.
Proof. vm_compute;reflexivity. Qed.

Lemma hash_iteration_bound {F} : @fine_budget F statement_steps hash_step hash_iteration_work.
Proof.
eapply normal_quote_sound;[|exact hash_iteration_checked].
intros f args p sh n L Q s r t k M E ok W.
exact (guest_prices_sound 3 _ _ _ _ _ L Q s k M W).
Qed.

Definition hash_loop_extra (_:exp 64) (_:prog 64) :=
Some ((statement_steps full_block_loop+hash_iteration_work)*window_budget 136).
Lemma hash_loop_bound {F} :
@fine_budget F statement_steps full_block_loop
(statement_steps full_block_loop+(statement_steps full_block_loop+hash_iteration_work)*window_budget 136).
Proof.
intros s r t k M E ok W.
assert (cap:1+hash_rank s<=window_budget 136).
{ unfold window_budget;apply N.add_le_mono_l. unfold hash_rank.
destruct (eval s hash_ptr) as [[[w]|fs|nm fs]|];try lia;unfold arena_rank;apply N.Div0.div_le_mono;lia. }
eapply N.le_trans;[|apply N.add_le_mono_l;apply N.mul_le_mono_l;exact cap].
unfold full_block_loop;fold hash_step.
eapply (ranked_fine_work statement_steps _ hash_step (fun st j=>mapped st /\ j=1+hash_rank st) hash_iteration_work);
[|exact (conj M eq_refl)|exact E|exact ok|exact W].
intros st j v res u [S ->] G NZ Pos run good;split.
- intros h H. exact (hash_iteration_bound (dec_clock st) res u h S run good H).
- destruct res as [res|];[destruct res|];try lia.
+ exfalso;exact (no_continue hash_step eq_refl _ _ run).
+ exists (1+hash_rank u);split.
* pose proof (hash_step_progress (dec_clock st) u S run) as P.
change (hash_rank (dec_clock st)) with (hash_rank st) in P;lia.
* split;[exact (mapped_preserved _ _ _ _ run S)|reflexivity].
Qed.
Lemma hash_loop_checked {F} : @loop_obligations hash_loop_extra F hash_body.
Proof.
cbn [hash_body function_body guestFn_keccak256 body loop_obligations];repeat split;
intros extra H;injection H as <-;exact hash_loop_bound.
Qed.
End Qc9q.

Module Qgw.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import SourceSemantics.
Import QbO Qt7 QHz QaF QaN Qg3 QN QQ QU.
Open Scope N_scope.
Import QSD QT QdD Qq2 QVP QSE Qhv QcE QbVm.

Definition from_ticks p ticks := match loop_prices statement_steps p with
| Some(base,rate)=>Some(base+rate*ticks) | None=>None end.
Lemma from_ticks_sound {F} p ticks n : from_ticks p ticks=Some n ->
@terminating_budget F p ticks -> @fine_budget F statement_steps p n.
Proof.
unfold from_ticks;destruct (loop_prices _ p) as [[base rate]|] eqn:P;[|discriminate].
intros [= <-] bound s r t k M E ok W.
pose proof (reflected_loop_work _ _ _ _ s k P W) as K;rewrite E in K;cbn [snd] in K.
pose proof (bound _ _ _ M E ok);nia.
Qed.

Definition trie_seed f :=
if bool_decide (f=strlit "htab_find_leaf") then from_ticks (function_body guestFn_htab_find_leaf) leaf_ticks else
if bool_decide (f=strlit "htab_first_diff") then from_ticks (function_body guestFn_htab_first_diff) diff_ticks else
if bool_decide (f=strlit "memeq") then from_ticks memeq 39853227350 else memory_fine_price f.
Local Opaque guest_table guest_prices.
Lemma trie_seed_sound {F} : @normal_env F trie_seed.
Proof.
intros name args p ret n L Q;unfold trie_seed in Q. destruct (bool_decide _) eqn:A in Q.
- apply bool_decide_spec in A;subst.
assert (decl:FLOOKUP guest_table (strlit "htab_find_leaf")=Some([(strlit "t",One);(strlit "key",One)],(function_body guestFn_htab_find_leaf,One)))
by (vm_compute;reflexivity).
rewrite decl in L;injection L as _ <- _. exact (from_ticks_sound _ _ _ Q leaf_budget).
- destruct (bool_decide _) eqn:A' in Q.
+ apply bool_decide_spec in A';subst.
assert (decl:FLOOKUP guest_table (strlit "htab_first_diff")=Some([(strlit "a",One);(strlit "b",One);(strlit "key_len",One)],(function_body guestFn_htab_first_diff,One)))
by (vm_compute;reflexivity).
rewrite decl in L;injection L as _ <- _. apply (from_ticks_sound _ _ _ Q),terminating_of_mapped,first_diff_cost.
+ destruct (bool_decide _) eqn:Eq in Q.
* apply bool_decide_spec in Eq;subst;rewrite memeq_decl in L;injection L as _ <- _.
apply (from_ticks_sound _ _ _ Q),terminating_of_mapped;exact (compare_tree_sound _ _ memeq_checks memeq_price).
* intros s r t k M _ _ W;exact (memory_fine_sound _ _ _ _ _ L Q s k M W).
Qed.

Import Qbvc Qc9o QsG QuA.
Definition normal_seed f :=
if bool_decide(f=strlit "udivmod") then Some 2297 else
if bool_decide(f=strlit "divmnu") then division_work else
if bool_decide(f=strlit "digits_len") then from_ticks (function_body guestFn_digits_len) (dimword 64-1)
else trie_seed f.
Lemma normal_seed_sound {F} : @normal_env F normal_seed.
Proof.
intros f args p ret n D Q;unfold normal_seed in Q.
destruct (bool_decide (f=strlit "udivmod")) eqn:U in Q.
{ apply bool_decide_spec in U;subst f;rewrite div_decl in D;injection D as _ <- _;injection Q as <-.
exact (scalar_work_sound _ scalar_work_checked). }
destruct (bool_decide (f=strlit "divmnu")) eqn:A in Q.
- apply bool_decide_spec in A;subst f.
assert (L:FLOOKUP guest_table (strlit "divmnu")=Some
([(strlit "q",One);(strlit "r",One);(strlit "u",One);(strlit "m",One);(strlit "v",One);(strlit "n",One)],(function_body guestFn_divmnu,One))) by (vm_compute;reflexivity).
rewrite L in D;injection D as _ <- _. exact (division_work_sound _ Q).
- destruct (bool_decide (f=strlit "digits_len")) eqn:B in Q;[|exact (trie_seed_sound _ _ _ _ _ D Q)].
apply bool_decide_spec in B;subst f.
assert (L:FLOOKUP guest_table (strlit "digits_len")=Some ([(strlit "p",One);(strlit "n",One)],(function_body guestFn_digits_len,One))) by (vm_compute;reflexivity).
rewrite L in D;injection D as _ <- _. apply (from_ticks_sound _ _ _ Q).
eapply (digits_len_callee [ValWord(n2w 0);ValWord(n2w 0)]).
unfold lookup_code;rewrite L.
match goal with |- context [bool_decide ?P] => assert (B0:bool_decide P=true) by (apply bool_decide_spec;repeat constructor);rewrite B0 end.
reflexivity.
Qed.

Definition normal_lookup (m:summary_map) f :=
match FLOOKUP m f with Some n=>Some n|None=>normal_seed f end.
Import QNA Qai5.
Definition set_loop_extra (_:exp 64) (_:prog 64) := Some(46*insert_ticks).
Lemma set_loop_checked {F} : @loop_obligations set_loop_extra F (function_body guestFn_htab_set).
Proof.
cbn [function_body guestFn_htab_set body loop_obligations];repeat split;intros extra H;injection H as <-.
change (@fine_budget F statement_steps insert_loop (4+46*insert_ticks)).
intros s r t k M E ok W.
destruct (insert_loop_steps s r t M E ok) as (j & run & bound).
pose proof (source_work_loop _ _ _ _ _ run) as exact_work.
change (source_work statement_steps insert_loop s=Some j) in exact_work;congruence || (assert (k=j) by congruence;lia).
Qed.
Import QbjX QbaL Qc9q Qy9 Qa1.
Definition named_quote f callee p :=
if bool_decide (f=strlit "taylor_exponential") then normal_quote_using (taylor_loop_extra callee) callee p else
if bool_decide (f=strlit "htab_set") then normal_quote_using set_loop_extra callee p else
if bool_decide (f=strlit "keccak256") then normal_quote_using hash_loop_extra callee p else normal_quote callee p.
Lemma named_quote_sound {F} f args p ret callee n : @normal_env F callee ->
FLOOKUP guest_table f=Some(args,(p,ret)) -> named_quote f callee p=Some n ->
@fine_budget F statement_steps p n.
Proof.
intros S L;unfold named_quote;destruct (bool_decide (f=strlit "taylor_exponential")) eqn:T.
{ apply bool_decide_spec in T;subst f.
assert (D:FLOOKUP guest_table (strlit "taylor_exponential")=Some ([(strlit "factor",One);(strlit "numerator",One);(strlit "denominator",One)],(taylor_body,Comb [One;One;One;One]))) by (vm_compute;reflexivity).
rewrite D in L;injection L as _ <- _. apply normal_quote_using_sound;[exact S|apply taylor_loop_checked,S]. }
destruct (bool_decide (f=strlit "htab_set")) eqn:C.
2: { destruct (bool_decide (f=strlit "keccak256")) eqn:H;[|apply normal_quote_sound,S].
apply bool_decide_spec in H;subst;rewrite keccak_decl in L;injection L as _ <- _.
apply normal_quote_using_sound;[exact S|apply hash_loop_checked]. }
apply bool_decide_spec in C;subst;rewrite (proj1 (proj2 database_declarations)) in L;injection L as _ <- _.
apply normal_quote_using_sound;[exact S|apply set_loop_checked].
Qed.
Definition add_normal m f :=
match normal_lookup m f with Some _=>m |None=>
match FLOOKUP guest_table f with Some(_, (p,_))=>
match named_quote f (normal_lookup m) p with Some n=>m |+ (f,n)|None=>m end
|None=>m end end.
Definition normal_pass m (ds:list(decl 64)) := List.fold_left (fun a d=>match d with
| Function f=>add_normal a (name f)|_=>a end) ds m.
Fixpoint normal_prices (n:nat) :=match n with O=>guest_prices 3|S d=>normal_pass (normal_prices d) guestAst end.
Lemma add_normal_sound {F} m f :
@normal_env F (normal_lookup m) -> @normal_env F (normal_lookup (add_normal m f)).
Proof.
intro S. unfold add_normal;destruct (normal_lookup m f);[exact S|].
destruct (FLOOKUP guest_table f) as [[args [p ret]]|] eqn:L;[|exact S].
destruct (named_quote f (normal_lookup m) p) as [n|] eqn:Q;[|exact S].
intros name params q sh price found P;unfold normal_lookup in P;rewrite FLOOKUP_UPDATE in P.
destruct (decide _) as [same|diff];[subst name;rewrite L in found;injection found as _ <- _;injection P as <-;exact (named_quote_sound _ _ _ _ _ _ S L Q)|exact (S _ _ _ _ _ found P)].
Qed.
Lemma normal_table_sound {F} d : @normal_env F (normal_lookup (normal_prices d)).
Proof.
induction d.
- intros name args p ret n L Q;unfold normal_lookup in Q;cbn [normal_prices] in Q.
destruct (FLOOKUP (guest_prices 3) name) as [price|] eqn:A in Q;[|exact (normal_seed_sound _ _ _ _ _ L Q)].
injection Q as <-. intros s r t k M _ _ W.
apply (guest_prices_sound 3 _ _ _ _ _ L) with (s:=s);[unfold cached_price;rewrite A;reflexivity|exact M|exact W].
-
assert (pass:forall ds m,@normal_env F (normal_lookup m)->@normal_env F (normal_lookup (normal_pass m ds))).
{ induction ds as [|decl ds IH];intros m S;[exact S|apply IH;destruct decl;try exact S;apply add_normal_sound,S]. }
apply pass,IHd.
Qed.

Definition normal_dispatch_price m op :=
match dispatch_route (n2w op) dispatcher with Some(j,Some p)=>prefix_grade j (normal_quote (normal_lookup m) p)|_=>None end.





Definition pending_normal_bytes : list nat :=
[49;59;60;63;71;84;85;240;241;242;244;245;250;255]%nat.
Definition normal_opcode_cap := 130668428897640370113433071407011505053101.
Definition normal_byte_cap (op:N) :=
if op=?74 then 803469022129495138740445509528334983873955396634265171994966 else normal_opcode_cap.
End Qgw.

Module QrV.
Import Base.
Import words.
Import finite_map.
Import list.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QOZ QaF Qxh Qcuh Qgw QbVm Qg3 QN QdD QcE Qhv QqU QaEe Qau Qbd5 Qtv QaJc QlZ QbVk.
Import string.
Open Scope N_scope.

Fixpoint shape_argument (sh:shape) : panSem.v 64 :=
match sh with One=>ValWord(n2w 0) | Comb fields=>panSem.RStruct (List.map shape_argument fields)
| Named name=>panSem.NStruct name [] end.


Lemma shape_argument_ok sh : shape_of (shape_argument sh)=sh.
Proof.
revert sh;fix IH 1;intros [|fields|name];try reflexivity.
cbn [shape_of shape_argument];f_equal;induction fields as [|h tl tail];[reflexivity|].
cbn [List.map MAP];rewrite IH,tail;reflexivity.
Qed.
Definition source_tick_table : summary_map :=
FEMPTY |+ (strlit "key_to_nibbles",nibble_ticks) |+ (strlit "rlp_be_len",8)
|+ (strlit "rlp_put_be",dimword 64-1)
|+ (strlit "nibble_list_to_compact",compact_ticks).
Lemma certified_ticks_sound {F} : @term_sound F source_tick_table.
Proof.
unfold source_tick_table;repeat apply put_term.
- intros f n L;discriminate L.
- apply key_to_nibbles_budget.
- apply (@byte_seed_sound F (strlit "rlp_be_len") 8);reflexivity.
- apply (@byte_seed_sound F (strlit "rlp_put_be") (dimword 64-1));reflexivity.
- apply compact_price.
Qed.
Local Opaque affine_quote guest_table source_tick_table.
Definition quote_with_ticks f (args:list (mlstring*shape)) callee p :=
match FLOOKUP source_tick_table f with Some ticks=>
if ALL_DISTINCT (List.map fst args) then affine_quote callee p ticks else None |None=>None end.
Lemma quote_with_ticks_sound {F} f args p ret callee n :
@normal_env F callee -> FLOOKUP guest_table f=Some(args,(p,ret)) ->
quote_with_ticks f args callee p=Some n -> @fine_budget F statement_steps p n.
Proof.
intros env D;unfold quote_with_ticks.
destruct (FLOOKUP source_tick_table f) as [ticks|] eqn:T;[|discriminate].
destruct (ALL_DISTINCT _) eqn:distinct;[|discriminate].
set (vs:=List.map (fun arg:mlstring*shape=>shape_argument (snd arg)) args).
assert (L:lookup_code guest_table f vs=Some(p,(FEMPTY |++ ZIP (List.map fst args,vs),ret))).
{ unfold lookup_code;rewrite D,distinct.
match goal with |- context [bool_decide ?P]=> assert (ok:bool_decide P=true) by
(apply bool_decide_spec;unfold vs;clear;induction args;constructor;auto;symmetry;apply shape_argument_ok);rewrite ok end;reflexivity. }
intros Q;exact (affine_quote_sound callee p ticks n env (@certified_ticks_sound F f ticks T vs _ _ _ L) Q).
Qed.
Definition traversal_quote f args callee p :=
if bool_decide (f=strlit "trie_walk") then option_map lookup_work_cap (normal_quote callee walk_body) else
if bool_decide (f=strlit "_rlp_validate_items_body") then option_map parser_fine_cap (normal_quote callee (snd validator_loop)) else
if bool_decide (f=strlit "rlp_list_count") then normal_quote_using (count_extra callee) callee p else
match counted_quote callee 2 p with Some n=>Some n|None=>quote_with_ticks f args callee p end.
Lemma traversal_quote_sound {F} f args p ret callee n :
@normal_env F callee -> FLOOKUP guest_table f=Some(args,(p,ret)) ->
traversal_quote f args callee p=Some n -> @fine_budget F statement_steps p n.
Proof.
intros env D;unfold traversal_quote;destruct (bool_decide (f=strlit "trie_walk")) eqn:Tr.
{ apply bool_decide_spec in Tr;subst f.
assert (L:FLOOKUP guest_table (strlit "trie_walk")=Some ([(strlit "node",One);(strlit "nibs",One);(strlit "nlen",One)],(QT.function_body guestFn_trie_walk,Comb [One;One;One]))) by (vm_compute;reflexivity).
rewrite L in D;injection D as _ <- _. destruct (normal_quote callee walk_body) as [b|] eqn:B;[|discriminate].
intros [= <-];apply trie_lookup_fine;exact (normal_quote_sound _ env _ _ B). }
destruct (bool_decide (f=strlit "_rlp_validate_items_body")) eqn:A.
- apply bool_decide_spec in A;subst f;rewrite validate_lookup in D;injection D as _ <- _.
destruct (normal_quote callee (snd validator_loop)) as [b|] eqn:B;[|discriminate].
intros [= <-];apply parser_entry_fine;exact (normal_quote_sound _ env _ _ B).
- destruct (bool_decide (f=strlit "rlp_list_count")) eqn:C.
2:{ destruct (counted_quote callee 2 p) as [price|] eqn:R;[intros [= <-];exact (counted_quote_sound _ _ env p price R)|apply (quote_with_ticks_sound _ _ _ _ _ _ env D)]. }
apply bool_decide_spec in C;subst f.
assert (L:FLOOKUP guest_table (strlit "rlp_list_count")=Some ([(strlit "p",One);(strlit "len",One)],(QT.function_body guestFn_rlp_list_count,One))) by (vm_compute;reflexivity).
rewrite L in D;injection D as _ <- _. apply normal_quote_using_sound;[exact env|apply count_loop_checked,env].
Qed.
Local Opaque normal_lookup named_quote traversal_quote.
Definition add_with_ticks (m:summary_map) (f:mlstring) : summary_map :=
match normal_lookup m f return summary_map with Some _=>m|None=>
match FLOOKUP guest_table f return summary_map with Some(args,(p,_))=>
match named_quote f (normal_lookup m) p return summary_map with Some price=>m |+ (f,price)
|None=>match traversal_quote f args (normal_lookup m) p return summary_map with Some price=>m |+ (f,price)|None=>m end end
|None=>m end end.
Local Transparent normal_lookup.
Lemma add_with_ticks_sound {F} m f : @normal_env F (normal_lookup m) -> @normal_env F (normal_lookup (add_with_ticks m f)).
Proof.
intros S;unfold add_with_ticks;destruct (normal_lookup m f);[exact S|].
destruct (FLOOKUP guest_table f) as [[args [p ret]]|] eqn:D;[|exact S].
assert (put:forall n,@fine_budget F statement_steps p n -> @normal_env F (normal_lookup (m |+ (f,n)))).
{ intros n cost name params q sh price found P;unfold normal_lookup in P;rewrite FLOOKUP_UPDATE in P.
destruct (decide _) as [same|diff];[subst name;rewrite D in found;injection found as _ <- _;injection P as <-;exact cost|exact (S _ _ _ _ _ found P)]. }
destruct (named_quote f (normal_lookup m) p) as [n|] eqn:Q;[apply put;exact (named_quote_sound _ _ _ _ _ _ S D Q)|].
destruct (traversal_quote f args (normal_lookup m) p) as [n|] eqn:A;[apply put;exact (traversal_quote_sound _ _ _ _ _ _ S D A)|exact S].
Qed.

Definition affine_pass m (ds:list(decl 64)) := List.fold_left (fun a d=>match d with Function f=>add_with_ticks a (name f)|_=>a end) ds m.
Fixpoint affine_prices d := match d with O=>normal_prices 2|S k=>affine_pass (affine_prices k) guestAst end.
Lemma affine_prices_sound {F} d : @normal_env F (normal_lookup (affine_prices d)).
Proof.
induction d;[exact (@normal_table_sound F 2)|].
assert (pass:forall ds m,@normal_env F (normal_lookup m)->@normal_env F (normal_lookup (affine_pass m ds))).
{ induction ds as [|decl ds IH];intros m S;[exact S|apply IH;destruct decl;try exact S;apply add_with_ticks_sound,S]. }
apply pass,IHd.
Qed.


 
End QrV.

Module Qbvd.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import QN QU QQ Qay Qae Qat Qag5 Qnk Qau QG4 QpG QaKu QaBj.
Open Scope N_scope.
Local Opaque guest_table evaluate.

Import asm.
Import QT QaKZ Qaj QZ QaI QaC QZR QaA1 QZ3.
Import Ast.
Import Parameters.
Import QaU QakI QaCh Qazb.
Import QaDA QbQ QaJP Qbcu QaOK QaCQ Qe2 QayJ Q3s Qayv Qlj Qajj QaZ QfP.
Import QaFh QcE QaF QaN QrV QdD Qgw.
Definition witness_body_quote := normal_quote (normal_lookup (affine_prices 2)) (snd witness_loop).
Definition witness_body_cost := match witness_body_quote with Some n=>n|None=>0 end.
Example witness_body_priced : witness_body_quote=Some witness_body_cost.
Proof. vm_compute;reflexivity. Qed.
Local Opaque witness_body_cost affine_prices normal_quote.
Lemma witness_iteration_work {F} : @fine_budget F statement_steps (snd witness_loop) witness_body_cost.
Proof. exact (normal_quote_sound (normal_lookup (affine_prices 2)) (affine_prices_sound 2) (snd witness_loop) witness_body_cost witness_body_priced). Qed.
Local Opaque witness_body_cost.
Definition witness_scan_cost n := statement_steps witness_scan + (statement_steps witness_scan+witness_body_cost)*n.

Theorem witness_scan_rank_work {F} (s:state 64 F) rank :
witness_ranked s rank -> forall r t k,evaluate(witness_scan,s)=(r,t) -> r<>Some TimeOut ->
source_work statement_steps witness_scan s=Some k -> k<=witness_scan_cost rank.
Proof.
intros Start r t k E Nt W. refine (ranked_fine_work statement_steps _ _ witness_ranked witness_body_cost _ rank s r t Start E Nt k W).
intros z n v res u I Guard NZ Clock Body Good.
destruct I as [(-> & Stopped)|(hp & fp & sp & root & frames & mode & Config & ->)].
- change (eval z (Cmp NotEqual (Var Local go_key) (panLang.Const(n2w 0)))=Some(ValWord v)) in Guard.
cbn [eval] in Guard;rewrite Stopped in Guard;injection Guard as <-;contradiction.
- split.
+ intros j J. exact (witness_iteration_work (dec_clock z) res u j (proj1 Config) Body Good J).
+ destruct res as [exit|].
* destruct exit;try (unfold decoder_rank;lia);exfalso;exact (witness_no_continue _ _ Body).
* exact (witness_body_progress (dec_clock z) u hp fp sp root frames mode Config Body).
Qed.
Theorem ordered_witness_source_work {F} (s:state 64 F) hp fp sp :
mapped s -> arena_pointers s hp fp sp -> ordered_arenas hp fp sp ->
after_declarations s (function_body guestFn__decode_witness_node_body) (fun u=>forall r t k,evaluate(witness_scan,u)=(r,t) -> r<>Some TimeOut -> source_work statement_steps witness_scan u=Some k -> k<=witness_scan_cost (scratchEnd-scratchStart+2)).
Proof.
intros M P O;cbn [function_body guestFn__decode_witness_node_body body after_declarations].
intros top [= <-] result [= <-] curp Pval curn Nval mode [= <-] slot [= <-] go [= <-].
match goal with |- forall _ _ _,evaluate(_,?st)=_ -> _ => set (entry:=st) end.
assert (Rank:witness_ranked entry (decoder_rank (w2n sp-w2n fp) [] 1)).
{ right;exists hp,fp,sp,(n2w 0),[],1;split;[|reflexivity].
unfold witness_configuration;split;[exact M|split;[exact P|split;[exact O|]]].
assert (Keys:has_word entry top_key (n2w 0) /\ has_word entry empty_mode (n2w 1)).
{ unfold has_word,entry;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;split;reflexivity. }
split;[exact (proj1 Keys)|split;[exact (proj2 Keys)|split;[reflexivity|split;[exact I|right;right;reflexivity]]]]. }
intros r t k E Nt W;pose proof (witness_scan_rank_work entry _ Rank r t k E Nt W) as Price.
assert (Bound:decoder_rank (w2n sp-w2n fp) [] 1 <= scratchEnd-scratchStart+2).
{ unfold decoder_rank;cbn [chain_work];destruct O as (_ & _ & Low & Ord & High & _);lia. }
eapply N.le_trans;[exact Price|];unfold witness_scan_cost;apply N.add_le_mono_l,N.mul_le_mono_l,Bound.
Qed.
End Qbvd.

Module Qfz.
Import Base.
Import string.
Import panLang.
Import panSem.
Import mlstring.
Import Ast.
Import Parameters.
Import QT QQ Qay Qajj Qbvd QaF QaN Qtv QOZ.
Open Scope N_scope.

Definition work_at {F} (s:state 64 F) p n := forall r t k,
evaluate(p,s)=(r,t) -> r<>Some TimeOut -> source_work statement_steps p s=Some k -> k<=n.

Fixpoint declaration_work (p:prog 64) n :=
match p with Dec _ _ e q=>(1+operand_steps e)+declaration_work q n | _=>n end.

Lemma declaration_work_sound {F} p (s:state 64 F) n :
after_declarations s p (fun u=>work_at u (drop_declarations p) n) ->
work_at s p (declaration_work p n).
Proof.
revert p s;fix IH 1;intros p s;destruct p;try exact (fun H=>H).
cbn [after_declarations drop_declarations declaration_work];intros H r t k E ok W.
eapply fine_decl_at;[|exact E|exact ok|exact W].
intros v V u o h;exact (IH p _ (H v V) o u h).
Qed.

Definition decoder_work := declaration_work (function_body guestFn__decode_witness_node_body)
(1+witness_scan_cost (scratchEnd-scratchStart+2)+(1+operand_steps (Var Local (strlit "result")))).
Theorem ordered_decoder_work {F} (s:state 64 F) hp fp sp :
mapped s -> arena_pointers s hp fp sp -> ordered_arenas hp fp sp ->
work_at s (function_body guestFn__decode_witness_node_body) decoder_work.
Proof.
intros M P O. apply declaration_work_sound.
eapply after_declarations_mono;[|exact (ordered_witness_source_work s hp fp sp M P O)].
intros u bound r t k;exact (fine_then_return witness_scan (Var Local (strlit "result")) u t r k _ bound).
Qed.
End Qfz.

Module QbKP.
Import Base Classical.
Import words byte.
Import lemmas.
Import list rich_list.
Import ffi.
Import panLang.
Import panSem panProps.
Import ByteCodec HostMemory GasLimit.
Import Parameters SourceSemantics.

Open Scope N_scope.

Lemma host_le_bytes_word (w:word 64):leBytes w=word_to_bytes w false.
Proof.
change(word_to_bytes w false) with (List.map(fun i=>get_byte(n2w i)w false)[0;1;2;3;4;5;6;7]).
unfold leBytes;change(COUNT_LIST 8) with [0;1;2;3;4;5;6;7].
cbn [MAP List.map];unfold get_byte,w2w;rewrite !w2n_lsr.

assert(Z:forall x,(n2w (x mod 256):word8)=n2w x) by (intro x;exact(@n2w_mod 8 x)).
rewrite !Z;reflexivity.
Qed.
Lemma read_length_bytes input:
readHost (guestHostMemory input) (MAP(fun i=>(n2w(inputStart+8)+n2w i:word 64)%w)(COUNT_LIST 8))=
Some(leBytes(n2w(LENGTH input))).
Proof. reflexivity. Qed.
Lemma shared_length_read input:sharedOracle MappedRead (guestHostMemory input) [n2w 0]
(word_to_bytes (n2w(inputStart+8):word 64) false)=Oracle_return (guestHostMemory input)(leBytes(n2w(LENGTH input))).
Proof. unfold sharedOracle;change(wordOfLeBytes(word_to_bytes (n2w(inputStart+8):word 64) false)) with (n2w(inputStart+8):word 64);change(sharedWidth [n2w 0]) with 8;rewrite read_length_bytes;rewrite app_nil_r;reflexivity. Qed.
Theorem host_length_load input vk name (s:state 64 HostMemory):
ffi_state_oracle (panSem.ffi s)=sourceOracle ->
ffi_state_ffi_state (panSem.ffi s)=guestHostMemory input ->
sh_memaddrs s (n2w(inputStart+8)) ->
let addr:word 64:=n2w(inputStart+8) in let bytes:=leBytes(n2w(LENGTH input)) in
exists t,sh_mem_load vk name addr 0 s=(None,t) /\
t=set_ffi(mk_ffi_state sourceOracle (guestHostMemory input)
(io_events(panSem.ffi s)++[IO_event(SharedMem MappedRead)[n2w 0](ZIP(word_to_bytes addr false,bytes))]))
(set_kvar vk name (ValWord(n2w(LENGTH input))) s).
Proof.
intros O H Shared addr bytes;unfold sh_mem_load;cbn [N.eqb].
destruct(classical_dec _) as [|Bad];[|contradiction].
unfold call_FFI;rewrite O,H;cbn [sourceOracle];unfold addr;rewrite shared_length_read.
match goal with |-context[negb ?b]=>replace b with false by reflexivity end.
unfold bytes;eexists;split;[reflexivity|];rewrite !host_le_bytes_word;rewrite word_to_bytes_word_of_bytes_64;reflexivity.
Qed.
End QbKP.

Module Qax0.
Import Base.
Import words.
Import lemmas.
Open Scope N_scope.
Lemma pack_lanes lo hi bits : lo<2^bits ->
N.lor lo (hi*2^bits)=lo+hi*2^bits.
Proof.
intro Bound;assert (Clear:N.land lo (hi*2^bits)=0).
{ apply N.bits_inj;intro i;rewrite N.land_spec,N.bits_0.
destruct (N.lt_ge_cases i bits).
- rewrite <-N.shiftl_mul_pow2,N.shiftl_spec_low by lia;apply andb_false_r.
- assert (Z:N.testbit lo i=false) by (apply N.testbit_false;rewrite N.div_small by (eapply N.lt_le_trans;[exact Bound|apply N.pow_le_mono_r;lia]);reflexivity);rewrite Z;reflexivity. }
rewrite N.add_nocarry_lxor,N.lxor_lor by exact Clear;reflexivity.
Qed.
Lemma pack_words lo hi bits :
lo<2^bits -> bits<64 -> hi*2^bits<dimword 64 ->
word_or (n2w lo:word 64) (word_lsl (n2w hi) bits)=n2w(lo+hi*2^bits).
Proof.
intros Low Bits Fits;rewrite word_lsl_n2w;change (dimindex 64-1) with 63.
destruct (N.ltb_spec 63 bits);[lia|];unfold word_or;rewrite !w2n_n2w.
assert (L:lo<dimword 64) by (change (lo<2^64);eapply N.lt_le_trans;[exact Low|apply N.pow_le_mono_r;lia]).
rewrite (N.mod_small lo _ L),(N.mod_small _ _ Fits),pack_lanes by exact Low;reflexivity.
Qed.
End Qax0.

Module Qn5.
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
Import Qkv QSD QaB.
Import Qgr Qrv.

Import string.
Import mlstring.
Import QN QT Qje.
Import Ast.

Import QsG Qa1 Qsx Qk2 QmS QSE Qg3.
Import QaM QuA Qgz.
Import Qu4 QaZ QaB.
Import Q3s QZ3 QayJ QZ QaC QaI Qe2 QbQ.
Import QaQw Qa8.
Import option.
Import QqH Qag Qce.
Import Q3F QS4 QMd QbfZ QbmC.
Import QfP QaJc QlI QaYA.
Import SourceSemantics Parameters.
Import Qa6z QaI QaC QaU Qay QgW.
Import Qfn Qat.
Import GasLimit.

Import list.
Import Qaj.

Definition pack_lanes:=Qax0.pack_lanes.
Definition pack_words:=Qax0.pack_words.
Definition octet_at (offsets:list N) : exp 64 :=
LoadByte(Op Add (Var Local (strlit "p")::List.map (fun n=>Const(n2w n)) offsets)).
Definition shifted_byte offsets shift := panLang.Shift ast.Lsl (octet_at offsets) (Const(n2w shift)).
Definition four_lanes offsets : list(exp 64) := [octet_at offsets;shifted_byte (offsets++[1]) 8;
shifted_byte (offsets++[2]) 16;shifted_byte (offsets++[3]) 24].
Definition gas_expression : exp 64 := Op Or (four_lanes [412]++
[panLang.Shift ast.Lsl (Op Or (four_lanes [412;4])) (Const(n2w 32))]).
Fixpoint payload_field (p:prog 64) : option (exp 64) :=
match p with
| Store (Op Add [Var Local key;Const off]) e =>if bool_decide(key=strlit "pl" /\ off=n2w 88) then Some e else None
| Seq a b|If _ a b=>match payload_field a with Some x=>Some x|None=>payload_field b end
| Dec _ _ _ q|DecCall _ _ _ _ q=>payload_field q|_=>None end.



Fixpoint word_operands {F} (s:state 64 F) es ws :=
match es,ws with [],[]=>True | e::es',w::ws'=>eval s e=Some(ValWord w) /\ word_operands s es' ws'|_,_=>False end.
Lemma eval_word_op {F} (s:state 64 F) op es ws w :
word_operands s es ws -> wordLang.word_op op ws=Some w -> eval s (Op op es)=Some(ValWord w).
Proof.
intros H OpW;assert (Args:extra.OPT_MMAP (eval s) es=Some(List.map ValWord ws)).
{ clear OpW;revert ws H;induction es as [|e es IH];intros [|x xs] H;cbn [word_operands] in H;try contradiction;[reflexivity|].
cbn [extra.OPT_MMAP];rewrite (proj1 H),(IH _ (proj2 H));reflexivity. }
cbn [eval];rewrite Args.
assert (OK:EVERY (fun x:panSem.v 64=>match x with panSem.Val(panSem.Word _)=>true|_=>false end) (List.map ValWord ws)=true)
by (clear H OpW Args;induction ws;cbn;auto).
rewrite OK.
assert (Same:List.map (fun x:panSem.v 64=>match x with panSem.Val(panSem.Word n)=>n|_=>ARB end) (List.map ValWord ws)=ws)
by (clear H OpW Args OK;induction ws;cbn;congruence).
rewrite Same,OpW;reflexivity.
Qed.
Lemma eval_shift {F} (s:state 64 F) e w k : k<64 -> eval s e=Some(ValWord w) ->
eval s (panLang.Shift ast.Lsl e (Const(n2w k)))=Some(ValWord(word_lsl w k)).
Proof.
intros K E;cbn [eval];rewrite E;cbn [ValWord];unfold wordLang.word_sh;rewrite w2n_n2w,N.mod_small by (change (k<18446744073709551616);lia).
change (dimindex 64) with 64;destruct (N.leb_spec 64 k);[lia|];rewrite Bool.andb_false_r;reflexivity.
Qed.
Definition field_offset (offsets:list N) := fold_right N.add 0 offsets.
Lemma octet_at_eval {F} (s:state 64 F) p offsets raw :
has_word s (strlit "p") p ->
mem_load_byte (memory s) (memaddrs s) (be s) (p+n2w(field_offset offsets))%w=Some raw ->
eval s (octet_at offsets)=Some(ValWord(w2w raw)).
Proof.
intros P B;assert (A:eval s (Op Add (Var Local (strlit "p")::List.map (fun n=>Const(n2w n)) offsets))=Some(ValWord(p+n2w(field_offset offsets))%w)).
{ apply (eval_word_op _ _ _ (p::List.map (fun n=>n2w n) offsets)).
- split;[exact P|];clear B;induction offsets;cbn [List.map word_operands];[exact Logic.I|split;[reflexivity|assumption]].
- cbn [wordLang.word_op FOLDR];f_equal;f_equal;unfold field_offset;clear B;induction offsets;cbn [List.map FOLDR fold_right];[reflexivity|rewrite IHoffsets,word_add_n2w;reflexivity]. }
unfold octet_at;remember (Op Add (Var Local (strlit "p")::List.map (fun n=>Const(n2w n)) offsets):exp 64) as address.
cbn [eval];rewrite A;cbn [ValWord];rewrite B;reflexivity.
Qed.

Definition four_values (input:InputBlob) at0 : list(word 64) :=
[n2w(byte input at0);word_lsl(n2w(byte input (at0+1))) 8;
word_lsl(n2w(byte input (at0+2))) 16;word_lsl(n2w(byte input (at0+3))) 24].
Lemma byte_bound input i : byte input i<256.
Proof. exact (w2n_lt (nthN i input (n2w 0:word8))). Qed.
Lemma le32_bound input i : le32 input i<4294967296.
Proof. unfold le32;pose proof (byte_bound input i);pose proof (byte_bound input (i+1));pose proof (byte_bound input (i+2));pose proof (byte_bound input (i+3));lia. Qed.
Lemma four_pack input i : FOLDR word_or (n2w 0) (four_values input i)=n2w(le32 input i).
Proof.
pose proof (byte_bound input i);pose proof (byte_bound input (i+1));pose proof (byte_bound input (i+2));pose proof (byte_bound input (i+3)).
cbn [four_values FOLDR];rewrite (proj1 (proj2 (proj2 (proj2 (WORD_OR_CLAUSES _)))));repeat rewrite <-WORD_OR_ASSOC.
Ltac pack k := rewrite (pack_words _ _ k) by (change (dimword 64) with 18446744073709551616 in *;cbn [N.pow];lia).
pack 8;pack 16;pack 24;reflexivity.
Qed.
Definition field_bytes {F} (s:state 64 F) p (input:InputBlob) start :=
forall j,412<=j<420 -> mem_load_byte (memory s) (memaddrs s) (be s) (p+n2w j)%w=Some(nthN (start+j) input (n2w 0)).
Lemma four_observed {F} (s:state 64 F) p input start os :
has_word s (strlit "p") p -> field_bytes s p input start -> 412<=field_offset os<=416 ->
word_operands s (four_lanes os) (four_values input (start+field_offset os)).
Proof.
intros P Read Range.
assert (Here:eval s (octet_at os)=Some(ValWord(n2w(byte input (start+field_offset os))))) by
(exact (octet_at_eval s p os _ P (Read (field_offset os) ltac:(lia)))).
assert (Next:forall k,1<=k<=3 -> eval s (octet_at (os++[k]))=Some(ValWord(n2w(byte input (start+field_offset os+k))))).
{ intros k K;assert (Eq:field_offset(os++[k])=field_offset os+k).
{ unfold field_offset;clear -k;induction os;cbn;lia. }
replace (start+field_offset os+k) with (start+field_offset(os++[k])) by lia;
exact (octet_at_eval s p (os++[k]) _ P (Read (field_offset(os++[k])) ltac:(lia))). }
cbn [word_operands four_lanes four_values];repeat split;try exact Here;unfold shifted_byte;apply eval_shift;try lia;apply Next;lia.
Qed.

Definition payload_start (input:InputBlob) :=
let requestStart:=2+le32 input 2 in requestStart+le32 input requestStart.
Theorem decode_gas_expression {F} (s:state 64 F) p input :
has_word s (strlit "p") p -> field_bytes s p input (payload_start input) ->
eval s gas_expression=Some(ValWord(n2w(declaredGasLimit input))).
Proof.
intros P Read;set (start:=payload_start input) in *;set (i:=start+412).
assert (Low:word_operands s (four_lanes [412]) (four_values input i)) by
(apply (four_observed _ p _ start);[exact P|exact Read|cbn;lia]).
assert (High:word_operands s (four_lanes [412;4]) (four_values input (i+4))).
{ replace (i+4) with (start+field_offset [412;4]) by (unfold i;cbn;lia).
apply (four_observed _ p _ start);[exact P|exact Read|cbn;lia]. }
assert (Upper:eval s (Op Or (four_lanes [412;4]))=Some(ValWord(n2w(le32 input (i+4))))) by
(apply (eval_word_op _ _ _ _ _ High);cbn [wordLang.word_op];rewrite four_pack;reflexivity).
unfold gas_expression;apply (eval_word_op _ _ _ (four_values input i++[word_lsl(n2w(le32 input (i+4))) 32])).
- cbn [four_lanes four_values word_operands app] in Low|-*;repeat split;try tauto;apply eval_shift;[lia|exact Upper].
- change (Some(FOLDR word_or (n2w 0) (four_values input i++[word_lsl(n2w(le32 input (i+4))) 32]))=Some(n2w(le64 input i))).
replace (FOLDR word_or (n2w 0) (four_values input i++[word_lsl(n2w(le32 input (i+4))) 32])) with
(word_or (FOLDR word_or (n2w 0) (four_values input i)) (word_lsl(n2w(le32 input (i+4))) 32)).
+ rewrite four_pack,pack_words;[reflexivity|exact (le32_bound input i)|lia|].
pose proof (le32_bound input (i+4));change (le32 input (i+4)*4294967296<18446744073709551616);lia.
+ cbn [four_values FOLDR app];repeat rewrite (proj1 (proj2 (proj2 (proj2 (WORD_OR_CLAUSES _)))));repeat rewrite WORD_OR_ASSOC;reflexivity.
Qed.
End Qn5.

Module Qoc.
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
Import Qkv QSD QaB.
Import Qgr Qrv.

Import string.
Import mlstring.
Import QN QT Qje.
Import Ast.

Import QsG Qa1 Qsx Qk2 QmS QSE Qg3.
Import QaM QuA Qgz.
Import Qu4 QaZ QaB.
Import Q3s QZ3 QayJ QZ QaC QaI Qe2 QbQ.
Import QaQw Qa8.
Import option.
Import QqH Qag Qce.
Import Q3F QS4 QMd QbfZ QbmC.
Import QfP QaJc QlI QaYA.
Import SourceSemantics Parameters.
Import Qa6z QaI QaC QaU Qay QgW.
Import Qfn Qat.
Import GasLimit.

Import list.
Import Qaj.
Import Qn5.
Definition octet_from (key:decname) k : exp 64 :=
LoadByte(if k=?0 then Var Local key else Op Add [Var Local key;Const(n2w k)]).
Definition offset_expression key := Op Or [octet_from key 0;
panLang.Shift ast.Lsl (octet_from key 1) (Const(n2w 8));
panLang.Shift ast.Lsl (octet_from key 2) (Const(n2w 16));
panLang.Shift ast.Lsl (octet_from key 3) (Const(n2w 24))].
Fixpoint source_site (select:prog 64->option(exp 64)) p :=
match select p with Some e=>Some e|None=>
match p with Seq a b|If _ a b=>match source_site select a with Some x=>Some x|None=>source_site select b end
| Dec _ _ _ q|DecCall _ _ _ _ q=>source_site select q|_=>None end end.
Definition assigned_value (key:decname) (p:prog 64) :=
match p with Assign Local k e|Dec k _ e _=>if bool_decide (k=key) then Some e else None|_=>None end.












Definition input_window {F} (s:state 64 F) base input start count :=
forall k,k<count -> mem_load_byte (memory s) (memaddrs s) (be s) (base+n2w k)%w=
Some(nthN (start+k) input (n2w 0)).
Lemma eval_offset {F} (s:state 64 F) key base input start :
has_word s key base -> input_window s base input start 4 ->
eval s (offset_expression key)=Some(ValWord(n2w(le32 input start))).
Proof.
intros P Bytes;assert (Get:forall k,k<4 -> eval s (octet_from key k)=Some(ValWord(n2w(byte input (start+k))))).
{ intros k K;unfold octet_from;destruct (N.eqb_spec k 0) as [->|NZ].
- cbn [eval];rewrite P;cbn [ValWord];pose proof (Bytes 0 K) as B;rewrite (proj1 WORD_ADD_0) in B;rewrite B;reflexivity.
- remember (Op Add [Var Local key;Const(n2w k)]:exp 64) as a.
assert (A:eval s a=Some(ValWord(base+n2w k)%w)) by (subst a;apply increment_eval,P).
cbn [eval];rewrite A;cbn [ValWord];rewrite Bytes by exact K;reflexivity. }
unfold offset_expression;apply (eval_word_op _ _ _ (four_values input start));[|cbn [wordLang.word_op];rewrite four_pack;reflexivity].
cbn [four_values word_operands];repeat split.
all: try (pose proof (Get 0 ltac:(lia)) as Zero;rewrite N.add_0_r in Zero;exact Zero).
all: apply eval_shift;[lia|apply Get;lia].
Qed.

Lemma input_subwindow {F} (s:state 64 F) base input start count offset n :
input_window s base input start count -> offset+n<=count ->
input_window s (base+n2w offset)%w input (start+offset) n.
Proof. intros All Fit k K;rewrite <-WORD_ADD_ASSOC,word_add_n2w,<-N.add_assoc;apply All;lia. Qed.
Definition request_start input:=2+le32 input 2.
Lemma payload_start_eq input : payload_start input=request_start input+le32 input (request_start input).
Proof. reflexivity. Qed.
End Qoc.

Module Qb80.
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
Import Qkv QSD QaB.
Import Qgr Qrv.

Import string.
Import mlstring.
Import QN QT Qje.
Import Ast.

Import QsG Qa1 Qsx Qk2 QmS QSE Qg3.
Import QaM QuA Qgz.
Import Qu4 QaZ QaB.
Import Q3s QZ3 QayJ QZ QaC QaI Qe2 QbQ.
Import QaQw Qa8.
Import option.
Import QqH Qag Qce.
Import Q3F QS4 QMd QbfZ QbmC.
Import QfP QaJc QlI QaYA.
Import SourceSemantics Parameters.
Import Qa6z QaI QaC QaU Qay QgW.
Import Qfn Qat.
Import GasLimit.

Import list.
Import Qaj.
Import Qn5.
Import rich_list.
Import HostMemory ByteCodec.
Import BitmapImageFacts SourceMemoryInstallation.
Import Qoc.
Lemma zero_padding n k : nthN k (REPLICATE n (n2w 0:word8)) (n2w 0)=n2w 0.
Proof. rewrite nthN_eq_nth;generalize (N.to_nat k);induction n using N.peano_ind;intros [|j];rewrite ?(proj1 (REPLICATE_thm _ _)),?(proj2 (REPLICATE_thm _ _));cbn;auto.
Qed.
Lemma host_input_index input k : nthN (16+k) (hostInputBytes input) (n2w 0)=nthN k input (n2w 0).
Proof.
unfold hostInputBytes.
assert (Z:LENGTH (REPLICATE 8 (n2w 0:word8))=8) by reflexivity.
assert (L:LENGTH (leBytes(n2w(LENGTH input)))=8) by reflexivity.
rewrite nthN_append_right by (rewrite Z;lia);rewrite Z.
rewrite nthN_append_right by (rewrite L;lia);rewrite L.
replace (16+k-8-8) with k by lia.
destruct (N.lt_ge_cases k (LENGTH input)) as [Inside|Beyond].
- apply nthN_append_left,Inside.
- rewrite nthN_append_right by exact Beyond;rewrite zero_padding,nthN_eq_nth;symmetry;apply nth_overflow;rewrite LENGTH_length in Beyond;lia.
Qed.

Lemma host_input_byte_at input k : inputStart+16+k<inputEnd ->
guestHostMemory input (n2w(inputStart+16+k))=Some(nthN k input (n2w 0)).
Proof.
intro Bound;unfold guestHostMemory;rewrite w2n_n2w,N.mod_small by (unfold inputEnd,inputSize,inputStart in *;change (1073741824+16+k<18446744073709551616);lia).
assert (Inside:((inputStart<=?inputStart+16+k) && (inputStart+16+k<?inputEnd))%bool=true) by (apply Bool.andb_true_iff;split;[apply N.leb_le|apply N.ltb_lt];lia).
rewrite Inside;replace (inputStart+16+k-inputStart) with (16+k) by lia;rewrite host_input_index;reflexivity.
Qed.
Definition host_copy {F} (s:state 64 F) base input bytes :=
forall k,k<bytes -> mem_load_byte (memory s) (memaddrs s) (be s) (base+n2w k)%w=
guestHostMemory input (n2w(inputStart+16+k)).



Definition host_octets input k offsets := List.map (fun j=>nthN (k+j) input (n2w 0:word8)) offsets.
Lemma read_input_offsets input k offsets :
List.Forall (fun j=>inputStart+16+k+j<inputEnd) offsets ->
readHost (guestHostMemory input)
(List.map (fun j=>(n2w(inputStart+16+k)+n2w j:word 64)%w) offsets)=Some(host_octets input k offsets).
Proof.
intro In;induction In as [|j offsets Bound _ IH];[reflexivity|].
cbn [List.map readHost host_octets] in *;rewrite word_add_n2w.
replace (inputStart+16+k+j) with (inputStart+16+(k+j)) by lia.
rewrite host_input_byte_at by lia;rewrite IH;reflexivity.
Qed.
Theorem shared_input_word input k configuration bytes :
sharedWidth configuration=8 -> wordOfLeBytes bytes=n2w(inputStart+16+k) ->
LENGTH bytes=8 -> inputStart+16+k+8<=inputEnd ->
sharedOracle ffi.MappedRead (guestHostMemory input) configuration bytes=
ffi.Oracle_return (guestHostMemory input) (host_octets input k (COUNT_LIST 8)).
Proof.
intros Width Address Size Room;unfold sharedOracle;rewrite Width,Address,Size.
rewrite read_input_offsets.
- change (REPLICATE (8-8) (n2w 0:word8)) with ([]:list word8);rewrite app_nil_r;reflexivity.
- change (List.Forall (fun j=>inputStart+16+k+j<inputEnd) [0;1;2;3;4;5;6;7]);repeat constructor;lia.
Qed.
End Qb80.

Module QcLt.
Import Base.
Import words byte.
Import lemmas.
Import list rich_list.
Import ffi.
Import ByteCodec HostMemory.
Import Parameters SourceSemantics.
Import panLang.
Import panSem.
Import Classical.
Import Qb80.
Open Scope N_scope.

Lemma encoded_address_roundtrip (addr : word 64) :
wordOfLeBytes (word_to_bytes addr false) = addr.
Proof.
change (word_to_bytes addr false) with
(List.map (fun i=>get_byte (n2w i) addr false) [0;1;2;3;4;5;6;7]).
cbn [List.map].
unfold wordOfLeBytes; cbn [fold_right];unfold get_byte,w2w;
rewrite !w2n_n2w,!w2n_lsr.
change (dimword 8) with 256.
repeat match goal with
| |- context [2 ^ byte_index ?j false] =>
let d:=eval vm_compute in (2 ^ byte_index j false) in
change (2 ^ byte_index j false) with d
end.
transitivity (n2w (w2n addr):word 64);[f_equal|apply n2w_w2n].
set (x:=w2n addr).
assert (bound:x<18446744073709551616) by exact (w2n_lt addr).
assert (digits:forall i, x/(256^i) = 256*(x/(256^(i+1)))+(x/(256^i)) mod 256).
{ intro i;rewrite N.pow_add_r,N.pow_1_r, <- N.Div0.div_div.
apply N.div_mod;discriminate. }
assert (top:x/18446744073709551616=0) by (apply N.div_small;exact bound).
Ltac digit x digits top i :=
let D:=fresh "D" in pose proof (digits i) as D;
let lo:=eval vm_compute in (256^i) in
let hi:=eval vm_compute in (256^(i+1)) in
change (x/lo=256*(x/hi)+(x/lo) mod 256) in D;
rewrite (N.mul_comm 256) in D;try rewrite top in D;rewrite <-D.
let step i := digit x digits top i in
step 7;step 6;step 5;step 4;step 3;step 2;step 1;step 0.
now rewrite N.div_1_r.
Qed.

Corollary serialized_shared_input_word input k configuration :
sharedWidth configuration=8 -> inputStart+16+k+8<=inputEnd ->
sharedOracle ffi.MappedRead (guestHostMemory input) configuration
(word_to_bytes (n2w(inputStart+16+k):word 64) false)=
ffi.Oracle_return (guestHostMemory input) (host_octets input k (COUNT_LIST 8)).
Proof.
intros Width Room;apply shared_input_word;try assumption.
- apply encoded_address_roundtrip.
- reflexivity.
Qed.

 
Theorem input_word_load input k vk v (s : state 64 HostMemory) :
let addr := (n2w(inputStart+16+k):word 64) in
let bytes := host_octets input k (COUNT_LIST 8) in
ffi_state_oracle (panSem.ffi s)=sourceOracle ->
ffi_state_ffi_state (panSem.ffi s)=guestHostMemory input ->
sh_memaddrs s addr -> inputStart+16+k+8<=inputEnd ->
exists t, sh_mem_load vk v addr 0 s=(None,t) /\
t=set_ffi (mk_ffi_state sourceOracle (guestHostMemory input)
(io_events (panSem.ffi s)++[IO_event (SharedMem MappedRead) [n2w 0]
(ZIP(word_to_bytes addr false,bytes))]))
(set_kvar vk v (ValWord(word_of_bytes false (n2w 0) bytes)) s).
Proof.
intros addr bytes Oracle Host Mapped Room;unfold sh_mem_load;cbn [N.eqb].
destruct (classical_dec _) as [|Bad];[|contradiction].
unfold call_FFI;rewrite Oracle,Host;cbn [sourceOracle].
pose proof (serialized_shared_input_word input k [n2w 0] eq_refl Room) as Read.
fold addr in Read;rewrite Read.
match goal with |- context [negb ?b] => replace b with false by reflexivity end.
change (LENGTH (host_octets input k (COUNT_LIST 8))) with 8.
change (LENGTH (word_to_bytes addr false)) with 8.
eexists;split;reflexivity.
Qed.

Import finite_map.
Import string.
Import mlstring.
Import asm.
Import Q9A QaZ QU QaC.

Lemma input_copy_iteration input k base old (s t:state 64 HostMemory) :
has_word s (strlit "i") (n2w k) -> has_word s (strlit "p") base ->
has_word s (strlit "w") old ->
ffi_state_oracle (panSem.ffi s)=sourceOracle ->
ffi_state_ffi_state (panSem.ffi s)=guestHostMemory input ->
sh_memaddrs s (n2w(inputStart+16+k)) -> inputStart+16+k+8<=inputEnd ->
evaluate(copy_step,s)=(None,t) ->
let dst := (base+n2w k)%w in
memory t dst=Word (word_of_bytes false (n2w 0) (host_octets input k (COUNT_LIST 8))) /\
(forall other, other<>dst -> memory t other=memory s other) /\
memaddrs t dst /\ ffi_state_ffi_state (panSem.ffi t)=guestHostMemory input /\
locals t=(locals s |+ (strlit "w",ValWord(word_of_bytes false (n2w 0) (host_octets input k (COUNT_LIST 8)))) |+ (strlit "i",ValWord(n2w(k+8)))).
Proof.
intros Idx Base Old Oracle Host Mapped Room Run dst.
destruct (seq_done _ _ _ _ Run) as (s1 & SharedRead & Rest).
destruct (seq_done _ _ _ _ Rest) as (s2 & Store & Next).
destruct (input_word_load input k Local (strlit "w") s Oracle Host Mapped Room)
as (loaded & Read & Structure).
rewrite evaluate_eqn in SharedRead;cbn [evaluate_body eval extra.OPT_MMAP lookup_kvar] in SharedRead.
rewrite Idx,Old in SharedRead.
change (sh_mem_load Local (strlit "w") (n2w 1073741840+(n2w k+n2w 0))%w 0 s=(None,s1)) in SharedRead.
rewrite (proj1 WORD_ADD_0),word_add_n2w in SharedRead.
change (sh_mem_load Local (strlit "w") (n2w(inputStart+16+k)) 0 s=(None,s1)) in SharedRead.
rewrite Read in SharedRead;apply (f_equal snd) in SharedRead;cbn [snd] in SharedRead;subst s1.

assert (D:eval loaded (Op Add [Var Local (strlit "p");Var Local (strlit "i")])=Some(ValWord dst)).
{ rewrite Structure;cbn [eval extra.OPT_MMAP set_ffi set_kvar set_var set_locals locals];rewrite !FLOOKUP_UPDATE.
rewrite Base,Idx;unfold dst;change (Some(ValWord(base+(n2w k+n2w 0))%w)=Some(ValWord(base+n2w k)%w)).
rewrite (proj1 WORD_ADD_0);reflexivity. }
assert (V:eval loaded (Var Local (strlit "w"))=Some(ValWord(word_of_bytes false (n2w 0) (host_octets input k (COUNT_LIST 8))))).
{ rewrite Structure;cbn [eval set_ffi set_kvar set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity. }
destruct (stored_word _ _ _ _ _ _ D V Store) as (Dom & Written & Other).
assert (StoreState:exists m,s2=set_memory m loaded).
{ rewrite evaluate_eqn in Store;cbn [evaluate_body] in Store;rewrite D,V in Store;cbn [ValWord] in Store.
match type of Store with context [mem_stores ?a ?b ?c ?d]=>destruct (mem_stores a b c d) end;[injection Store as <-;eauto|discriminate Store]. }
destruct StoreState as (m & ->).
assert (Index:has_word (set_memory m loaded) (strlit "i") (n2w k)).
{ rewrite Structure;unfold has_word;cbn [set_memory set_ffi set_kvar set_var set_locals locals];
rewrite FLOOKUP_UPDATE;exact Idx. }
pose proof (increment_eval _ _ _ (n2w 8) Index) as Inc.
rewrite evaluate_eqn in Next;cbn [evaluate_body] in Next.
unfold increment in Inc;rewrite Inc,word_add_n2w in Next;destruct (is_valid_value _ _ _ _);[|discriminate Next].
injection Next as <-;split;[exact Written|]. split;[rewrite Structure in Other;exact Other|].
split;[exact Dom|]. rewrite Structure;split;reflexivity.
Qed.
End QcLt.
