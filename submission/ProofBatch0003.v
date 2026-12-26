From Candidate Require Import ProofBatch0000 ProofBatch0001 ProofBatch0002.
From Galette Require Base Classical.
From Galette.HOL.src.n_bit Require words alignment.
From Galette.HOL.src.n_bit.words Require lemmas.
From Galette.HOL.src.finite_maps Require finite_map.
From Galette.cakeml.compiler.encoders.asm Require asm.
From Galette.cakeml.pancake Require panLang.
From Galette.cakeml.pancake.semantics Require panSem panProps.
From InitE.InitE Require Parameters SourceSemantics.
From Galette.cakeml.compiler.backend.proofs Require stack_removeProof.
From Galette.HOL.src.string Require string.
From Galette.cakeml.basis.pure Require mlstring.
From InitE.Guest Require Ast GasLimit.
From Galette.HOL.src.coretypes Require option.
From Galette.cakeml.semantics Require ast.
From Galette.HOL.src.list.src Require list.
From Galette.HOL.src.list.src.list Require extra.

Module Qz60.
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
Definition aga := strlit "again".
Definition qhat := strlit "qhat".
Definition again_guard : exp 64 := Cmp Equal (Var Local aga) (Const(n2w 1)).
Definition again_body (outer lhs:exp 64) rhs change_r :=
Seq (Assign Local aga (Const(n2w 0)))
(If outer (If (Cmp Lower lhs (Panop Mul [Var Local qhat;Var Local rhs]))
(Seq (subtract_one qhat) (Seq (Assign Local (strlit "rhat") change_r) (Assign Local aga (Const(n2w 1))))) panLang.Skip) panLang.Skip).
Definition again_rank {F} (s:state 64 F) :=
if bool_decide (FLOOKUP (locals s) aga=Some(ValWord(n2w 1))) then 1+ordered_index w2n s qhat else 0.
Lemma assignment_state {F} dst e (s t:state 64 F) :
evaluate(Assign Local dst e,s)=(None,t) -> exists v,eval s e=Some v /\ t=set_var dst v s.
Proof. rewrite evaluate_eqn;cbn [evaluate_body];destruct (eval s e);[|discriminate];destruct (is_valid_value _ _ _ _);[intros [= <-];eauto|discriminate]. Qed.
Lemma if_or_skip {F} g p (s t:state 64 F) : evaluate(If g p panLang.Skip,s)=(None,t) ->
(exists w,eval s g=Some(ValWord w) /\ w<>n2w 0 /\ evaluate(p,s)=(None,t)) \/ t=s.
Proof. rewrite evaluate_eqn;cbn [evaluate_body];destruct (eval s g) as [[[w]|xs|nm xs]|];try discriminate.
destruct (bool_decide (w=n2w 0)) eqn:Z;cbn [negb];[rewrite evaluate_eqn;intros [= <-];auto|].
intro E;left;exists w;split;[reflexivity|split;[intros ->;pose proof (proj2 (bool_decide_spec _) (eq_refl (n2w 0:word 64)));congruence|exact E]].
Qed.
Lemma qhat_positive {F} lhs rhs (s:state 64 F) out :
eval s (Cmp Lower lhs (Panop Mul [Var Local qhat;Var Local rhs]))=Some(ValWord out) ->
out<>n2w 0 -> exists w,has_word s qhat w /\ 0<w2n w.
Proof.
cbn [eval extra.OPT_MMAP];destruct (eval s lhs) as [[[l]|xs|nm xs]|],
(FLOOKUP (locals s) qhat) as [[[q]|qs|nm' qs]|] eqn:Q,
(FLOOKUP (locals s) rhs) as [[[v]|vs|n vs]|];try discriminate.
intros H nz;change (Some(ValWord(if word_cmp Lower l (q*v)%w then n2w 1 else n2w 0))=Some(ValWord out)) in H.
cbn [word_cmp] in H;rewrite word_lo_w2n in H;destruct (N.ltb_spec (w2n l) (w2n(q*v)%w));[|injection H as <-;contradiction].
exists q;split;[exact Q|]. destruct (N.eqb_spec (w2n q) 0);[|lia].
assert (q=n2w 0) by (apply word_eq_w2n;assumption);subst q;rewrite (proj1 (WORD_MULT_CLAUSES v v)) in *;change (w2n(n2w 0:word 64)) with 0 in *;lia.
Qed.

Lemma again_guard_active {F} (s:state 64 F) v :
eval s again_guard=Some(ValWord v) -> v<>n2w 0 -> has_word s aga (n2w 1).
Proof.
cbn [again_guard eval];destruct (FLOOKUP (locals s) aga) as [[[w]|xs|nm xs]|] eqn:W;try discriminate.
change (Some(ValWord(if word_cmp Equal w (n2w 1) then n2w 1 else n2w 0))=Some(ValWord v) -> v<>n2w 0 -> has_word s aga (n2w 1)).
cbn [word_cmp];destruct (bool_decide (w=n2w 1)) eqn:E;[apply bool_decide_spec in E;subst w;auto|intros [= <-] H;contradiction].
Qed.
Lemma again_decreases {F} outer lhs rhs ch (s t:state 64 F):
has_word s aga (n2w 1) -> evaluate(again_body outer lhs rhs ch,s)=(None,t) ->
again_rank t<again_rank s.
Proof.
intros active B;unfold again_rank;rewrite (proj2 (bool_decide_spec _) active).
destruct (seq_done _ _ _ _ B) as (m & first & rest).
destruct (assignment_state _ _ _ _ first) as (v & [= <-] & ->).
set (u:=set_var aga (ValWord(n2w 0)) s) in *.
assert (off:bool_decide (FLOOKUP (locals u) aga=Some(ValWord(n2w 1)))=false).
{ apply Bool.not_true_is_false;rewrite bool_decide_spec;unfold u;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct (decide _) as [_|bad];[intros [= H];apply (f_equal (@w2n 64)) in H;discriminate|contradiction]. }
destruct (if_or_skip _ _ _ _ rest) as [(v & _ & _ & inner)| ->];[|rewrite off;lia].
destruct (if_or_skip _ _ _ _ inner) as [(v' & cmp & nz & sub)| ->];[|rewrite off;lia].
destruct (qhat_positive _ _ _ _ cmp nz) as (w & W & pos).
assert (W0:has_word s qhat w).
{ unfold has_word,u in W;cbn [set_var set_locals locals] in W;rewrite FLOOKUP_UPDATE in W;destruct (decide _) in W;[discriminate|exact W]. }
pose proof (countdown_running qhat (Seq (Assign Local (strlit "rhat") ch) (Assign Local aga (Const(n2w 1)))) u t w None eq_refl W sub (or_introl eq_refl)) as post.
rewrite (ordered_index_word _ _ _ _ post),(ordered_index_word _ _ _ _ W0),word_sub_w2n;
[change (w2n(n2w 1:word 64)) with 1;destruct (bool_decide (FLOOKUP (locals t) aga=Some(ValWord(n2w 1))));lia|apply WORD_LS;change (1<=w2n w);lia].
Qed.

Lemma correction_bound {F} outer lhs rhs ch (s t:state 64 F) r :
mapped s -> evaluate(While again_guard (again_body outer lhs rhs ch),s)=(r,t) -> r<>Some TimeOut ->
clock s<=1*again_rank s+clock t.
Proof.
intros M E good;eapply (ranked_while _ _ (fun st k=>mapped st /\ k=again_rank st) 1);
[|split;[exact M|reflexivity]|exact E|exact good].
intros st k v res u [Map ->] G nz clk B nt.
pose proof (again_guard_active _ _ G nz) as active.
assert (cost:@terminating_budget F (again_body outer lhs rhs ch) 0).
{ apply (term_summarize single_digit_prices single_digit_sound);reflexivity. }
pose proof (cost (dec_clock st) _ _ Map B nt) as spent.
split;[cbn [clock dec_clock set_clock] in spent;lia|].
assert (pos:0<again_rank st) by (unfold again_rank;rewrite (proj2 (bool_decide_spec _) active);lia).
destruct res as [res|];[destruct res|];try exact pos.
- exfalso;exact (no_continue (again_body outer lhs rhs ch) eq_refl _ _ B).
- exists (again_rank u);split;[exact (again_decreases _ _ _ _ (dec_clock st) _ active B)|split;[exact (mapped_preserved _ _ _ _ B Map)|reflexivity]].
Qed.

Fixpoint correction_site (p:prog 64) : option (prog 64) :=
match p with
| While (Cmp Equal (Var Local name) (Const w)) b =>
if bool_decide (name=aga) then Some p else correction_site b
| While _ b | Dec _ _ _ b | DecCall _ _ _ _ b => correction_site b
| Seq a b | If _ a b => match correction_site a with Some q=>Some q|None=>correction_site b end
| _ => None end.
Definition divmnu_correction := match correction_site (function_body guestFn_divmnu) with
|Some p=>p|None=>panLang.Skip end.
Lemma divmnu_correction_bound {F} (s t:state 64 F) r :
mapped s -> evaluate(divmnu_correction,s)=(r,t) -> r<>Some TimeOut ->
clock s<=1*again_rank s+clock t.
Proof.
apply (correction_bound
(Cmp Lower (Var Local (strlit "rhat")) (Const(n2w 4294967296)))
(Op Or [panLang.Shift ast.Lsl (Var Local (strlit "rhat")) (Const(n2w 32));Var Local (strlit "ujn2")])
(strlit "vsec") (Op Add [Var Local (strlit "rhat");Var Local (strlit "vtop")])).
Qed.
End Qz60.

Module Qz61.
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
Import Qz5e Qz5c Qz5d Qz60.
Definition empty_mode := strlit "mode".
Definition top_key := strlit "top".
Definition go_key := strlit "go".
Lemma branch_guard {F} (s:state 64 F) k w v :
has_word s k w -> eval s (Cmp Equal (Var Local k) (Const v)) =
Some(ValWord(if bool_decide (w=v) then n2w 1 else n2w 0)).
Proof. intros H;cbn [eval];rewrite H;reflexivity. Qed.
Lemma take_false {F} g p q (s:state 64 F) :
eval s g=Some(ValWord(n2w 0)) -> evaluate(If g p q,s)=evaluate(q,s).
Proof. intros G;rewrite (evaluate_eqn (If _ _ _));cbn [evaluate_body];rewrite G;reflexivity. Qed.
Lemma take_true {F} g p q (s:state 64 F) :
eval s g=Some(ValWord(n2w 1)) -> evaluate(If g p q,s)=evaluate(p,s).
Proof. intros G;rewrite (evaluate_eqn (If _ _ _));cbn [evaluate_body];rewrite G;reflexivity. Qed.
Lemma empty_witness_body {F} (s:state 64 F) :
has_word s empty_mode (n2w 0) -> has_word s top_key (n2w 0) ->
evaluate(snd witness_loop,s)=evaluate(Assign Local go_key (Const(n2w 0)),s).
Proof.
intros M T;cbv [witness_loop snd function_body guestFn__decode_witness_node_body body].
etransitivity;[apply take_false;rewrite (branch_guard _ _ _ _ M);reflexivity|].
etransitivity;[apply take_false;rewrite (branch_guard _ _ _ _ M);reflexivity|].
apply take_true;rewrite (branch_guard _ _ _ _ T);reflexivity.
Qed.
Lemma stopped_witness {F} (s:state 64 F) : has_word s go_key (n2w 0) ->
evaluate(witness_scan,s)=(None,s).
Proof.
intros H;unfold witness_scan;rewrite evaluate_eqn;cbn [evaluate_body].
change (eval s (fst witness_loop)) with (eval s (Cmp NotEqual (Var Local go_key) (Const(n2w 0)))).
cbn [eval];rewrite H;reflexivity.
Qed.
End Qz61.

Module Qz62.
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
Import Qz5c Qz5e Qz46 Qz4c Qz4d Qz61 Qz60.
Definition pushed_pointer : exp 64 := RField 1 (Var Local (strlit "d")).
Definition install_witness := match snd witness_loop with
| If _ (DecCall _ _ _ _ (If _ _ p)) _=>p|_=>panLang.Skip end.
Lemma link_witness {F} (s t:state 64 F) addr rhs q top lo hi fs f :
eval s addr=Some(ValWord q) -> eval s rhs=Some(ValWord top) -> q<>n2w 0 ->
w2n q+88<=lo -> lo<=hi -> hi<=dimword 64 ->
frame_fields (memory s) q f -> witness_chain (memory s) lo hi top fs ->
evaluate(Store addr rhs,s)=(None,t) -> witness_chain (memory t) (w2n q) hi q (f::fs).
Proof.
intros A V nz before valid bound fields chain E.
destruct (stored_word _ _ _ _ _ _ A V E) as (_ & link & other).
assert (sep:forall i,0<i<88 -> (q+n2w i)%w<>q).
{ intros i range eq;apply (f_equal w2n) in eq;rewrite frame_slot_offset in eq by lia;lia. }
cbn [witness_chain];split;[exact nz|split;[lia|split;[lia|split]]].
- destruct f;cbn [frame_fields] in *;rewrite other by (apply sep;lia);[exact fields|].
rewrite (other (q+n2w 32)%w) by (apply sep;lia);exact fields.
- exists top;split;[exact link|];apply (witness_chain_protected fs (memory s) (memory t) lo);try assumption.
intros a range;apply other;intros ->;lia.
Qed.
Definition first_slot f : word 64 := match f with ExtensionFrame=>n2w 1|BranchFrame _=>n2w 0 end.
Lemma select_slot {F} (s t:state 64 F) q f : has_word s top_key q -> frame_fields (memory s) q f ->
evaluate(If (Cmp Equal (panLang.Load One (increment top_key (n2w 8))) (Const(n2w 1)))
(Assign Local (strlit "slot") (Const(n2w 1))) (Assign Local (strlit "slot") (Const(n2w 0))),s)=(None,t) ->
t=set_var (strlit "slot") (ValWord(first_slot f)) s.
Proof.
intros W K E;rewrite evaluate_eqn in E;cbn [evaluate_body eval] in E.
change (eval s (increment top_key (n2w 8))) with (eval s (increment top_key (n2w 8))) in E.
rewrite (increment_eval _ _ _ _ W) in E;cbn [ValWord mem_load mem_load_f] in E.
destruct (classical_dec (pred_set.IN (q+n2w 8)%w (memaddrs s)));[|discriminate E].
destruct f;cbn [frame_fields] in K;[rewrite K in E|destruct K as (_ & kind & _);rewrite kind in E].
change (evaluate(Assign Local (strlit "slot") (Const(n2w 1)),s)=(None,t)) in E.
2:change (evaluate(Assign Local (strlit "slot") (Const(n2w 0)),s)=(None,t)) in E.
all:
destruct (assignment_state _ _ _ _ E) as (v & [= <-] & ->);reflexivity.
Qed.

Theorem install_witness_state {F} (s t:state 64 F) tag q top floor lo hi fs f :
FLOOKUP (locals s) (strlit "d")=Some(panSem.RStruct [tag;ValWord q]) ->
has_word s top_key top -> q<>n2w 0 -> floor<=w2n q -> w2n q+88<=lo -> lo<=hi -> hi<=dimword 64 ->
frame_fields (memory s) q f -> witness_chain (memory s) lo hi top fs ->
evaluate(install_witness,s)=(None,t) ->
witness_chain (memory t) (w2n q) hi q (f::fs) /\
has_word t top_key q /\ has_word t empty_mode (n2w 2) /\ has_word t (strlit "slot") (first_slot f) /\
globals t=globals s /\ decoder_rank (w2n q-floor) (f::fs) 2 < decoder_rank (lo-floor) fs 1.
Proof.
intros D T nz floor_le before valid limit fields chain E.
destruct (seq_done _ _ _ _ E) as (u & link & U);destruct (seq_done _ _ _ _ U) as (v & top_set & V);
destruct (seq_done _ _ _ _ V) as (z & choose & mode_set).
assert (A:eval s (Op Add [pushed_pointer;Const(n2w 0)])=Some(ValWord q)).
{ cbn [pushed_pointer eval extra.OPT_MMAP];rewrite D;change (Some(ValWord(q+n2w 0)%w)=Some(ValWord q));rewrite (proj1 WORD_ADD_0);reflexivity. }
pose proof (link_witness s u _ (Var Local top_key) q top lo hi fs f A T nz before valid limit fields chain link) as extended.
destruct (store_keeps_bindings _ _ _ _ link) as (L & G).
destruct (assignment_state _ _ _ _ top_set) as (p & P & ->).
cbn [eval] in P;rewrite L,D in P;injection P as <-.
set (entry:=set_var _ _ u) in choose.
assert (new_top:has_word entry top_key q) by (unfold has_word,entry;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert (new_fields:frame_fields (memory entry) q f) by exact (proj1 (proj2 (proj2 (proj2 extended)))).
pose proof (select_slot entry z q f new_top new_fields choose) as ->.
destruct (assignment_state _ _ _ _ mode_set) as (v & [= <-] & ->).
split;[exact extended|];unfold has_word,entry,empty_mode,top_key;cbn [set_var set_locals locals globals];rewrite !FLOOKUP_UPDATE;repeat split;try reflexivity;try exact G;apply decoder_push;assumption.
Qed.
End Qz62.

Module Qz63.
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
Import Qz4b Qz46.
Definition scalar_field (names:list decname) (e:exp 64) :=
match e with Const _=>true | Var Local x=>List.existsb (fun k=>bool_decide(k=x)) names | _=>false end.
Definition scalar_bindings {F} names (s:state 64 F) := forall k,List.In k names -> exists w,FLOOKUP (locals s) k=Some(Val w).
Lemma scalar_value {F} names e (s:state 64 F) :
scalar_field names e=true -> scalar_bindings names s -> exists w,eval s e=Some(Val w).
Proof.
destruct e;cbn [scalar_field];try discriminate.
- intros;exists (panSem.Word w);reflexivity.
- destruct v;[|discriminate];intros M V;apply List.existsb_exists in M as [k [inside eq]].
apply bool_decide_spec in eq;subst;eapply V;exact inside.
Qed.
Fixpoint init_fields key names size (p:prog 64) :=
match p with
| Seq (Store (Op Add [Var Local k;Const off]) e) tail=>
bool_decide(k=key) && (w2n off+8<=?size) && scalar_field names e && init_fields key names size tail
| panLang.Return (Var Local k)=>bool_decide(k=key)
| _=>false end.
Lemma single_store_tail {F} a e tail (s t:state 64 F) addr w value :
eval s a=Some(ValWord addr) -> eval s e=Some(Val w) ->
evaluate(Seq (Store a e) tail,s)=(Some(panSem.Return value),t) ->
exists u, locals u=locals s /\ globals u=globals s /\
(forall x,x<>addr -> memory u x=memory s x) /\ evaluate(tail,u)=(Some(panSem.Return value),t).
Proof.
intros A V E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite fix_clock_evaluate in E.
rewrite (evaluate_eqn (Store _ _)) in E;cbn [evaluate_body] in E;rewrite A,V in E.
cbn [ValWord flatten mem_stores] in E;unfold mem_store in E;destruct (classical_dec (pred_set.IN addr (memaddrs s))) eqn:B;[|discriminate].
exists (set_memory (combin.UPDATE addr w (memory s)) s);split;[reflexivity|split;[reflexivity|split;[|exact E]]];intros x X;cbn [memory set_memory];rewrite combin.APPLY_UPDATE_THM;destruct (decide _);congruence.
Qed.
Definition outside_allocation (base:word 64) size (addr:word 64) := w2n addr<w2n base \/ w2n base+size<=w2n addr.
Lemma init_fields_effect {F} key names size p :
init_fields key names size p=true -> forall (s t:state 64 F) base value,
has_word s key base -> scalar_bindings names s -> w2n base+size<=dimword 64 ->
evaluate(p,s)=(Some(panSem.Return value),t) ->
value=ValWord base /\ globals t=globals s /\ (forall x,outside_allocation base size x -> memory t x=memory s x).
Proof.
revert p;fix IH 1;intros p check s t base value W S room E;destruct p;cbn [init_fields] in check;try discriminate.
- destruct p1;try discriminate;destruct e;try discriminate;destruct b;try discriminate.
destruct l as [|ea [|eb [|ec rest]]];try discriminate;destruct ea;try discriminate;destruct v;try discriminate;destruct eb;try discriminate.
repeat rewrite Bool.andb_true_iff in check;destruct check as [[[name offset] scalar] more];apply bool_decide_spec in name;subst.
apply N.leb_le in offset;destruct (scalar_value _ _ _ scalar S) as (v & V).
assert (addr:eval s (Op Add [Var Local key;Const w])=Some(ValWord(base+w)%w)).
{ cbn [eval extra.OPT_MMAP];rewrite W;change (Some(ValWord(base+(w+n2w 0))%w)=Some(ValWord(base+w)%w));rewrite (proj1 WORD_ADD_0);reflexivity. }
destruct (single_store_tail _ _ _ _ _ _ _ _ addr V E) as (u & Lu & Gu & mem & R).
assert (Wu:has_word u key base) by (unfold has_word;rewrite Lu;exact W).
assert (Su:scalar_bindings names u) by (intros k K;rewrite Lu;apply S,K).
destruct (IH _ more u t base value Wu Su room R) as (-> & G & M);split;[reflexivity|split;[congruence|]].
intros x O;rewrite (M _ O);apply mem;intros ->;unfold outside_allocation in O.
assert (P:w2n(base+w)%w=w2n base+w2n w) by (unfold word_add;rewrite w2n_n2w,N.mod_small;lia);lia.
- destruct e;try discriminate;destruct v;try discriminate;apply bool_decide_spec in check;subst.
rewrite evaluate_eqn in E;cbn [evaluate_body eval] in E;rewrite W in E;destruct (_<=?_);[injection E as <- <-;repeat split|discriminate].
Qed.

Lemma returned_bind_state {F} name sh f es p (s t:state 64 F) out :
evaluate(DecCall name sh f es p,s)=(Some(panSem.Return out),t) ->
exists vs b ls rt val z u, extra.OPT_MMAP (eval s) es=Some vs /\
lookup_code (code s) f vs=Some(b,(ls,rt)) /\
evaluate(b,set_locals ls (dec_clock s))=(Some(panSem.Return val),z) /\
evaluate(p,set_var name val (set_locals (locals s) z))=(Some(panSem.Return out),u) /\ t=leave_local s u name.
Proof.
rewrite evaluate_eqn;cbn [evaluate_body].
destruct (extra.OPT_MMAP _ _) as [vs|] eqn:Args;[|discriminate].
destruct (lookup_code _ _ _) as [[b [ls rt]]|] eqn:Look;[|discriminate].
destruct (clock s=?0);[discriminate|];rewrite fix_clock_evaluate.
destruct (evaluate(b,_)) as [[r|] z] eqn:B;[destruct r|];try discriminate.
destruct (_ && _)%bool;[|discriminate]. destruct (evaluate(p,_)) as [r u] eqn:U.
intros [= -> <-];exists vs,b,ls,rt,v,z,u;repeat split;assumption || reflexivity.
Qed.

Lemma alloc_lookup_fields : FLOOKUP guest_table (strlit "alloc")=Some ([(strlit "n",One)],(function_body guestFn_alloc,One)).
Proof. vm_compute;reflexivity. Qed.
Local Opaque guest_table.
Definition fresh_node {F} (s t:state 64 F) base size value :=
value=ValWord base /\ w2n base+size<=w2n (heap_next base (n2w size)) /\
w2n (heap_next base (n2w size))<=w2n heap_limit /\
globals t=globals s |+ (strlit "heap_ptr",ValWord(heap_next base (n2w size))) /\
forall x,outside_allocation base size x -> memory t x=memory s x.
Lemma fresh_fields {F} key names size p :
~List.In key names -> size<dimword 64 -> init_fields key names size p=true ->
forall (s t:state 64 F) base value, code s=guest_table ->
FLOOKUP (globals s) (strlit "heap_ptr")=Some(ValWord base) -> w2n base<=w2n heap_limit ->
scalar_bindings names s ->
evaluate(DecCall key One (strlit "alloc") [Const(n2w size)] p,s)=(Some(panSem.Return value),t) ->
fresh_node s t base size value.
Proof.
intros new small checks s t base value C H safe S E.
destruct (returned_bind_state _ _ _ _ _ _ _ _ E) as (vs & pc & ls & sh & ptr & u & v & args & L & init & fields & ->).
cbn [extra.OPT_MMAP eval] in args;injection args as <-;unfold lookup_code in L;rewrite C,alloc_lookup_fields in L;destruct (_ && _)%bool;[injection L as <- <- <-|discriminate].
apply (heap_alloc_return _ _ (n2w size) _) in init;[|exact C|unfold has_word;change (FLOOKUP (FEMPTY |+ (strlit "n",ValWord(n2w size:word 64))) (strlit "n")=Some(ValWord(n2w size)));rewrite FLOOKUP_UPDATE;reflexivity].
destruct init as (p0 & start & room & ceiling & -> & mem & glob).
change (FLOOKUP (globals s) (strlit "heap_ptr")=Some(ValWord p0)) in start;rewrite H in start;injection start as <-.
specialize (room safe);rewrite w2n_n2w,N.mod_small in room by exact small.
set (entry:=set_var key (ValWord base) (set_locals (locals s) u)) in fields.
assert (W:has_word entry key base) by (unfold has_word,entry;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct (decide _);congruence).
assert (V:scalar_bindings names entry).
{ intros k K;unfold entry;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct (decide _) as [eq|];[subst;contradiction|exact (S _ K)]. }
pose proof (w2n_lt heap_limit) as cap.
destruct (init_fields_effect _ _ _ _ checks entry v base value W V ltac:(lia) fields) as (-> & G & M).
unfold fresh_node;repeat split;try assumption.
- change (globals v=globals s |+ (strlit "heap_ptr",ValWord(heap_next base (n2w size))));rewrite G;exact glob.
- intros x outside;change (memory v x=memory s x);rewrite (M x outside);change (memory u x=memory s x);rewrite mem;reflexivity.
Qed.
Definition node_tail (d:decl 64) := match function_body d with DecCall _ _ _ _ p=>p|_=>panLang.Skip end.
Lemma hashed_fresh {F} (s t:state 64 F) base value : code s=guest_table ->
FLOOKUP (globals s) (strlit "heap_ptr")=Some(ValWord base) -> w2n base<=w2n heap_limit ->
scalar_bindings [strlit "hash"] s -> evaluate(function_body guestFn_node_new_hashed,s)=(Some(panSem.Return value),t) ->
fresh_node s t base 32 value.
Proof. apply (fresh_fields (strlit "nd") [strlit "hash"] 32 (node_tail guestFn_node_new_hashed));[intros [bad|bad];discriminate || contradiction|vm_compute;reflexivity|reflexivity]. Qed.
Lemma leaf_fresh {F} (s t:state 64 F) base value : code s=guest_table ->
FLOOKUP (globals s) (strlit "heap_ptr")=Some(ValWord base) -> w2n base<=w2n heap_limit ->
scalar_bindings (List.map strlit ["nib";"nlen";"vptr";"vlen"]) s ->
evaluate(function_body guestFn_node_new_leaf,s)=(Some(panSem.Return value),t) -> fresh_node s t base 64 value.
Proof. apply (fresh_fields (strlit "nd") _ 64 (node_tail guestFn_node_new_leaf));[cbn;intuition discriminate|vm_compute;reflexivity|reflexivity]. Qed.
Lemma extension_fresh {F} (s t:state 64 F) base value : code s=guest_table ->
FLOOKUP (globals s) (strlit "heap_ptr")=Some(ValWord base) -> w2n base<=w2n heap_limit ->
scalar_bindings (List.map strlit ["nib";"nlen";"child"]) s ->
evaluate(function_body guestFn_node_new_ext,s)=(Some(panSem.Return value),t) -> fresh_node s t base 56 value.
Proof. apply (fresh_fields (strlit "nd") _ 56 (node_tail guestFn_node_new_ext));[cbn;intuition discriminate|vm_compute;reflexivity|reflexivity]. Qed.


Import Qz5e.
Theorem fresh_node_keeps_witness_chain {F} (s t:state 64 F) base size value lo hi top fs :
fresh_node s t base size value -> w2n heap_limit<=lo -> hi<=dimword 64 ->
witness_chain (memory s) lo hi top fs -> witness_chain (memory t) lo hi top fs.
Proof.
intros (_ & allocated & ceiling & _ & outside) floor limit chain.
apply (witness_chain_protected fs (memory s) (memory t) lo lo hi top);try assumption;try lia.
intros a range;apply outside;right;lia.
Qed.
End Qz63.

Module Qz64.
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
Import Qz5c Qz5e Qz4c Qz4d Qz63 Qz46.
Fixpoint allocation_tail (key:decname) (p:prog 64) : option (prog 64) :=
match p with
| DecCall dst _ fn _ tail=>if bool_decide(dst=key /\ fn=strlit "scratch_alloc") then Some tail else allocation_tail key tail
| Dec _ _ _ q=>allocation_tail key q
| Seq a b|If _ a b=>match allocation_tail key a with Some q=>Some q|None=>allocation_tail key b end
| _=>None end.
Definition frame_init key := match allocation_tail key (function_body guestFn__decode_step) with Some p=>p|None=>panLang.Skip end.
Definition field_writes := list (N*word 64).
Fixpoint store_trace {F} (s:state 64 F) base result (writes:field_writes) (p:prog 64) : Prop :=
match writes,p with
| [],panLang.Return e=>forall u:state 64 F,locals u=locals s -> eval u e=Some result
| (i,w)::rest,Seq (Store a e) tail=>
(forall u:state 64 F,locals u=locals s -> eval u a=Some(ValWord(base+n2w i)%w) /\ eval u e=Some(ValWord w)) /\
store_trace s base result rest tail
| _,_=>False end.
Fixpoint written_value base (writes:field_writes) (a:word 64) (old:word_lab 64) :=
match writes with
| []=>old
| (i,w)::rest=>written_value base rest a (if decide (a=(base+n2w i)%w) then panSem.Word w else old)
end.
Lemma store_trace_sound {F} (orig s t:state 64 F) base result writes p v :
locals s=locals orig -> store_trace orig base result writes p ->
evaluate(p,s)=(Some(panSem.Return v),t) ->
v=result /\ globals t=globals s /\ forall a,memory t a=written_value base writes a (memory s a).
Proof.
revert p s;induction writes as [|[i w] rest IH];intros p s L;destruct p;cbn [store_trace];try contradiction.
- intros V E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite (V _ L) in E;destruct (_<=?_) in E;[injection E as <- <-;auto|discriminate].
- destruct p1;try contradiction;intros [values trace] E;destruct (values _ L) as [addr value].
rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite fix_clock_evaluate in E.
rewrite (evaluate_eqn (Store _ _)) in E;cbn [evaluate_body] in E;rewrite addr,value in E.
cbn [ValWord flatten mem_stores] in E;unfold mem_store in E;destruct (classical_dec (pred_set.IN (base+n2w i)%w (memaddrs s)));[|discriminate].
destruct (IH p2 (set_memory (combin.UPDATE (base+n2w i)%w (panSem.Word w) (memory s)) s) L trace E) as (-> & G & M);split;[reflexivity|split;[exact G|]].
intro a;rewrite (M a);cbn [written_value set_memory memory];rewrite combin.APPLY_UPDATE_THM;destruct (decide _), (decide _);congruence.
Qed.
Lemma offset_equal (base:word 64) x y : x<dimword 64 -> y<dimword 64 ->
(base+n2w x)%w=(base+n2w y)%w <-> x=y.
Proof.
intros X Y;split;[intro E|intros ->;reflexivity].
assert (n2w x=n2w y:>word 64) by (replace (n2w x:word 64) with ((base+n2w x)-base)%w by stack_removeProof.wring;
rewrite E;stack_removeProof.wring).
apply (f_equal w2n) in H;rewrite !w2n_n2w,!N.mod_small in H by assumption;exact H.
Qed.
Fixpoint offset_value (writes:field_writes) i (old:word_lab 64) :=
match writes with []=>old | (j,w)::rest=>offset_value rest i (if i=?j then panSem.Word w else old) end.
Lemma read_written_offset writes base i old : i<dimword 64 -> List.Forall (fun x:N*word 64=>fst x<dimword 64) writes ->
written_value base writes (base+n2w i)%w old=offset_value writes i old.
Proof.
intros I H;revert old;induction H as [|[j w] rest J R IH];intros old;[reflexivity|].
cbn [written_value offset_value];rewrite IH;destruct (decide _) as [eq|ne],(N.eqb_spec i j);try reflexivity.
- apply offset_equal in eq;assumption || contradiction.
- subst;contradiction.
Qed.

Definition built_record (q:word 64) : panSem.v 64 := panSem.RStruct [ValWord(n2w 1);ValWord q].
Definition branch_writes br arr p n : field_writes := [(8,n2w 2);(16,br);(24,arr);(32,n2w 0);(40,n2w 0);(48,p);(56,n)].
Definition extension_writes arr p n np nl : field_writes := [(8,n2w 1);(24,arr);(48,p);(56,n);(64,np);(72,nl)].
Ltac trace_field :=
intros u L;cbn [eval extra.OPT_MMAP];rewrite L;
repeat match goal with H:FLOOKUP _ _=Some _ |- context [FLOOKUP ?ls ?k]=>progress rewrite H end;
try split;reflexivity.
Lemma branch_trace {F} (s:state 64 F) q br arr p n :
has_word s (strlit "rec2") q -> has_word s (strlit "br") br -> has_word s (strlit "arr") arr ->
has_word s (strlit "p") p -> has_word s (strlit "n") n ->
store_trace s q (built_record q) (branch_writes br arr p n) (frame_init (strlit "rec2")).
Proof.
unfold has_word;intros Q B A P Narg;
cbv [frame_init allocation_tail function_body guestFn__decode_step body branch_writes store_trace];
repeat (split;[trace_field|]);trace_field.
Qed.
Lemma extension_trace {F} (s:state 64 F) q arr p n np nl flag :
has_word s (strlit "rec") q -> has_word s (strlit "arr") arr -> has_word s (strlit "p") p ->
has_word s (strlit "n") n -> FLOOKUP (locals s) (strlit "cn")=Some(panSem.RStruct [ValWord np;ValWord nl;flag]) ->
store_trace s q (built_record q) (extension_writes arr p n np nl) (frame_init (strlit "rec")).
Proof.
unfold has_word;intros Q A P Narg CN;
cbv [frame_init allocation_tail function_body guestFn__decode_step body extension_writes store_trace];
repeat (split;[trace_field|]);trace_field.
Qed.

Lemma written_outside ws q a old :
List.Forall (fun x:N*word 64=>fst x<88) ws -> w2n q+88<=dimword 64 -> outside_allocation q 88 a ->
written_value q ws a old=old.
Proof.
intros fields room O;revert old;induction fields as [|[i w] rest bound next IH];intros old;[reflexivity|].
cbn [written_value];rewrite IH;destruct (decide _) as [->|];[|reflexivity].
unfold outside_allocation in O;cbn [fst] in bound;rewrite frame_slot_offset in O by lia;lia.
Qed.
Definition record_ready {F} (s t:state 64 F) q value f :=
value=built_record q /\ globals t=globals s /\ frame_fields (memory t) q f /\
forall a,outside_allocation q 88 a -> memory t a=memory s a.
Lemma traced_record_ready {F} (s t:state 64 F) q value f ws program :
store_trace s q (built_record q) ws program -> List.Forall (fun x:N*word 64=>fst x<88) ws ->
(forall old,offset_value ws 8 old=panSem.Word(match f with ExtensionFrame=>n2w 1|BranchFrame _=>n2w 2 end)) ->
(match f with ExtensionFrame=>True|BranchFrame i=>i<16 /\ forall old,offset_value ws 32 old=panSem.Word(n2w i) end) ->
w2n q+88<=dimword 64 -> evaluate(program,s)=(Some(panSem.Return value),t) -> record_ready s t q value f.
Proof.
intros trace small kind index room E;destruct (store_trace_sound _ _ _ _ _ _ _ _ eq_refl trace E) as (-> & G & M).
assert (fit:List.Forall (fun x:N*word 64=>fst x<dimword 64) ws).
{ eapply List.Forall_impl;[|exact small];intros x H;exact (N.lt_trans (fst x) 88 (dimword 64) H ltac:(vm_compute;reflexivity)). }
assert (K:memory t (q+n2w 8)%w=panSem.Word(match f with ExtensionFrame=>n2w 1|BranchFrame _=>n2w 2 end)).
{ rewrite M,read_written_offset;[apply kind|vm_compute;reflexivity|exact fit]. }
split;[reflexivity|split;[exact G|split]].
- destruct f;[exact K|];destruct index as [bound index];split;[exact bound|split;[exact K|]].
rewrite M,read_written_offset;[apply index|vm_compute;reflexivity|exact fit].
- intros a O;rewrite M;apply written_outside;assumption.
Qed.
Theorem initialized_branch_record {F} (s t:state 64 F) q br arr p n v :
has_word s (strlit "rec2") q -> has_word s (strlit "br") br -> has_word s (strlit "arr") arr ->
has_word s (strlit "p") p -> has_word s (strlit "n") n -> w2n q+88<=dimword 64 ->
evaluate(frame_init (strlit "rec2"),s)=(Some(panSem.Return v),t) -> record_ready s t q v (BranchFrame 0).
Proof.
intros Q B A P Narg;apply (traced_record_ready _ _ _ _ _ _ _ (branch_trace _ _ _ _ _ _ Q B A P Narg));
[repeat constructor|reflexivity|split;[vm_compute;reflexivity|reflexivity]].
Qed.
Theorem initialized_extension_record {F} (s t:state 64 F) q arr p n np nl flag v :
has_word s (strlit "rec") q -> has_word s (strlit "arr") arr -> has_word s (strlit "p") p ->
has_word s (strlit "n") n -> FLOOKUP (locals s) (strlit "cn")=Some(panSem.RStruct [ValWord np;ValWord nl;flag]) ->
w2n q+88<=dimword 64 -> evaluate(frame_init (strlit "rec"),s)=(Some(panSem.Return v),t) -> record_ready s t q v ExtensionFrame.
Proof.
intros Q A P Narg CN;apply (traced_record_ready _ _ _ _ _ _ _ (extension_trace _ _ _ _ _ _ _ _ Q A P Narg CN));
[repeat constructor|reflexivity|exact Logic.I].
Qed.
End Qz64.

Module Qz65.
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
Import Qz5c Qz5e Qz62 Qz46 Qz4c Qz4d Qz61 Qz60.
Import Qz42 Qz64.
Definition slice_write_body :=
match function_body guestFn_rlp_list_to_slices with
| DecCall _ _ _ _ (DecCall _ _ _ _ (Dec _ _ _ (Dec _ _ _ (Seq (While _ (DecCall _ _ _ _ p)) _))))=>p
| _=>panLang.Skip end.
Definition slice_address (arr i:word 64) := indexed_word arr i 16.
Definition descriptor {F} (s:state 64 F) arr i start len :=
memory s (slice_address arr i)=panSem.Word start /\ memory s (slice_address arr i+n2w 8)%w=panSem.Word len.
Lemma slice_write_body_effect {F} (s t:state 64 F) arr i p off len :
has_word s (strlit "arr") arr -> has_word s (strlit "i") i ->
has_word s (strlit "p") p -> has_word s (strlit "off") off -> has_word s (strlit "total") len ->
evaluate(slice_write_body,s)=(None,t) ->
descriptor t arr i (p+off)%w len /\
has_word t (strlit "off") (off+len)%w /\ has_word t (strlit "i") (i+n2w 1)%w /\ globals t=globals s /\
forall a,a<>slice_address arr i -> a<>(slice_address arr i+n2w 8)%w -> memory t a=memory s a.
Proof.
intros Arr I P O Len E.
destruct (seq_done _ _ _ _ E) as (u & W1 & Next).
destruct (seq_done _ _ _ _ Next) as (z & W2 & Tail).
destruct (seq_done _ _ _ _ Tail) as (v & Off & Inc).
destruct (store_keeps_bindings _ _ _ _ W1) as (Lu & Gu).
destruct (store_keeps_bindings _ _ _ _ W2) as (Lz & Gz).
pose proof (indexed_eval _ _ _ _ _ 16 Arr I) as Addr.
pose proof (plus_vars _ _ _ _ _ P O) as Src.
destruct (stored_word _ _ _ _ _ _ Addr Src W1) as (_ & First & Other1).
assert (Addr8:eval u (Op Add [Var Local (strlit "arr");Panop Mul [Var Local (strlit "i");Const(n2w 16)];Const(n2w 8)])=Some(ValWord(slice_address arr i+n2w 8)%w)).
{ cbn [eval extra.OPT_MMAP];rewrite Lu,Arr,I;unfold slice_address,indexed_word.
change (Some(ValWord(arr+(i*n2w 16+(n2w 8+n2w 0)))%w)=Some(ValWord((arr+i*n2w 16)+n2w 8)%w)).
rewrite (proj1 WORD_ADD_0),WORD_ADD_ASSOC;reflexivity. }
assert (T:has_word u (strlit "total") len) by (unfold has_word;rewrite Lu;exact Len).
destruct (stored_word _ _ _ (Var Local (strlit "total")) _ _ Addr8 T W2) as (_ & Second & Other2).
assert (Oz:has_word z (strlit "off") off) by (unfold has_word;rewrite Lz,Lu;exact O).
assert (Tz:has_word z (strlit "total") len) by (unfold has_word;rewrite Lz;exact T).
destruct (assignment_state _ _ _ _ Off) as (val & Eval & ->);rewrite (plus_vars _ _ _ _ _ Oz Tz) in Eval;injection Eval as <-.
assert (Iv:has_word (set_var (strlit "off") (ValWord(off+len)%w) z) (strlit "i") i).
{ unfold has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE,Lz,Lu;exact I. }
destruct (assignment_state _ _ _ _ Inc) as (val & Eval & ->);change (eval (set_var (strlit "off") (ValWord(off+len)%w) z) (increment (strlit "i") (n2w 1))=Some val) in Eval;rewrite (increment_eval _ _ _ (n2w 1) Iv) in Eval;injection Eval as <-.
assert (distinct:slice_address arr i<>(slice_address arr i+n2w 8)%w).
{ intro H;assert (bad:0=8) by (apply (proj1 (offset_equal (slice_address arr i) 0 8 ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity)));rewrite (proj1 WORD_ADD_0);exact H);discriminate. }
unfold descriptor,has_word;cbn [set_var set_locals locals memory globals];rewrite !FLOOKUP_UPDATE.
repeat split;try reflexivity;try exact Second;try congruence.
- rewrite Other2 by exact distinct;exact First.
- intros a D1 D2;rewrite Other2,Other1 by assumption;reflexivity.
Qed.

Definition bounded_descriptors {F} (s:state 64 F) arr (count lo hi:N) :=
forall j,j<count -> exists p n,descriptor s arr (n2w j) p n /\
lo<=w2n p /\ 0<w2n n /\ w2n p+w2n n<=hi.

Lemma descriptor_offset arr j k :
slice_address arr (n2w j)=(arr+n2w (j*16))%w /\
(slice_address arr (n2w j)+n2w k)%w=(arr+n2w (j*16+k))%w.
Proof.
unfold slice_address,indexed_word;rewrite word_mul_n2w;split;[reflexivity|].
rewrite <-WORD_ADD_ASSOC,word_add_n2w;reflexivity.
Qed.

Theorem extend_bounded_descriptors {F} (s t:state 64 F) arr i p off len lo hi :
bounded_descriptors s arr i lo hi ->
(i+1)*16<=dimword 64 -> hi<dimword 64 -> lo<=w2n p -> 0<w2n len ->
w2n p+w2n off+w2n len<=hi ->
has_word s (strlit "arr") arr -> has_word s (strlit "i") (n2w i) ->
has_word s (strlit "p") p -> has_word s (strlit "off") off -> has_word s (strlit "total") len ->
evaluate(slice_write_body,s)=(None,t) -> bounded_descriptors t arr (i+1) lo hi.
Proof.
intros prefix capacity cap low nz upper A I P O L E.
destruct (slice_write_body_effect _ _ _ _ _ _ _ A I P O L E) as (written & _ & _ & _ & untouched).
intros j lt;destruct (N.eq_dec j i) as [->|ne].
- exists (p+off)%w,len;split;[exact written|];unfold word_add;rewrite w2n_n2w,N.mod_small by lia;lia.
- destruct (prefix j ltac:(lia)) as (src & size & [addr length] & bounds).
exists src,size;split;[|exact bounds];unfold descriptor.
split;rewrite untouched;try assumption;
rewrite ?(proj2 (descriptor_offset arr j 8)),?(proj2 (descriptor_offset arr i 8)),
?(proj1 (descriptor_offset arr j 8)),?(proj1 (descriptor_offset arr i 8));
intro EQ;apply offset_equal in EQ;lia.
Qed.
End Qz65.

Module Qz66.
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
Import Qz5c Qz5e Qz62 Qz46 Qz4c Qz4d Qz61 Qz60.
Import Qz42 Qz64.
Import option.
Import Qz65 Qz51 Qz52.
Definition slice_iteration :=
match function_body guestFn_rlp_list_to_slices with
| DecCall _ _ _ _ (DecCall _ _ _ _ (Dec _ _ _ (Dec _ _ _ (Seq (While _ p) _))))=>p
| _=>panLang.Skip end.

Lemma unchecked_lookup : FLOOKUP guest_table (strlit "rlp_item_total_unchecked")=
Some ([(strlit "p",One)],(function_body guestFn_rlp_item_total_unchecked,One)).
Proof. vm_compute;reflexivity. Qed.
Local Opaque guest_table evaluate slice_write_body.
Lemma unchecked_preserves {F} : @preserves_call F (strlit "rlp_item_total_unchecked").
Proof. eapply (read_only_entry rlp_length_env);[exact unchecked_lookup|apply rlp_length_read_only|vm_compute;reflexivity]. Qed.

Definition reads_total {F} (s:state 64 F) addr len :=
forall pc ls rt v z,lookup_code guest_table (strlit "rlp_item_total_unchecked") [ValWord addr]=Some(pc,(ls,rt)) ->
evaluate(pc,set_locals ls (dec_clock s))=(Some(panSem.Return v),z) -> v=ValWord len.

Theorem slice_iteration_effect {F} (s t:state 64 F) arr i p off len lo hi :
code s=guest_table -> reads_total s (p+off)%w len ->
bounded_descriptors s arr i lo hi -> (i+1)*16<=dimword 64 ->
hi<dimword 64 -> lo<=w2n p -> 0<w2n len -> w2n p+w2n off+w2n len<=hi ->
has_word s (strlit "arr") arr -> has_word s (strlit "i") (n2w i) ->
has_word s (strlit "p") p -> has_word s (strlit "off") off ->
evaluate(slice_iteration,s)=(None,t) ->
bounded_descriptors t arr (i+1) lo hi /\ has_word t (strlit "off") (off+len)%w /\
has_word t (strlit "i") (n2w i+n2w 1)%w /\ globals t=globals s /\
(forall a,a<>slice_address arr (n2w i) -> a<>(slice_address arr (n2w i)+n2w 8)%w -> memory t a=memory s a).
Proof.
intros C Read Prefix Capacity Cap Base Positive End A I P O E.
change (evaluate(DecCall (strlit "total") One (strlit "rlp_item_total_unchecked")
[Op Add [Var Local (strlit "p");Var Local (strlit "off")]] slice_write_body,s)=(None,t)) in E.
rewrite evaluate_eqn in E;cbn [evaluate_body extra.OPT_MMAP] in E.
rewrite (plus_vars _ _ _ _ _ P O),C in E;cbn [OPTION_BIND] in E.
destruct (lookup_code _ _ _) as [[pc [ls rt]]|] eqn:L;[|discriminate].
destruct (clock s=?0);[discriminate|];rewrite fix_clock_evaluate in E.
destruct (evaluate(pc,_)) as [[res|] z] eqn:B;[destruct res|];try discriminate E.
match type of B with context [panSem.Return ?v]=>pose proof (unchecked_preserves _ _ _ _ L (set_locals ls (dec_clock s)) z _ C B) as MG;
rewrite (Read _ _ _ _ _ L B) in E end.
destruct (_ && _)%bool;[|discriminate].
match type of E with context [evaluate(slice_write_body,?u)]=>set (entry:=u) in * end.
destruct (evaluate(slice_write_body,entry)) as [r u] eqn:W;injection E as -> <-.
unfold memory_globals in MG;injection MG as Mem Glob.
assert (M:memory entry=memory s) by exact Mem.
assert (G:globals entry=globals s) by exact Glob.
assert (AE:has_word entry (strlit "arr") arr) by (unfold entry,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact A).
assert (IE:has_word entry (strlit "i") (n2w i)) by (unfold entry,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact I).
assert (PE:has_word entry (strlit "p") p) by (unfold entry,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact P).
assert (OE:has_word entry (strlit "off") off) by (unfold entry,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact O).
assert (TE:has_word entry (strlit "total") len) by (unfold entry,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert (Prev:bounded_descriptors entry arr i lo hi) by (unfold bounded_descriptors,descriptor in *;rewrite M;exact Prefix).
pose proof (extend_bounded_descriptors _ _ _ _ _ _ _ _ _ Prev Capacity Cap Base Positive End AE IE PE OE TE W) as Next.
destruct (slice_write_body_effect _ _ _ _ _ _ _ AE IE PE OE TE W) as (_ & Off & Index & Globals & Other).
split;[exact Next|];unfold has_word;cbn [set_locals locals globals];repeat split;try congruence.
3: { intros a D1 D2;change (memory u a=memory s a);rewrite Other by assumption;rewrite M;reflexivity. }
all: destruct (FLOOKUP (locals s) (strlit "total"));[rewrite FLOOKUP_UPDATE|rewrite DOMSUB_FLOOKUP_NEQ by discriminate];assumption.
Qed.
End Qz66.

Module Qz67.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import option.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz3 Qz5 Qz1 Qz35 Qz47 Qz42 Qz41 Qz44.
Open Scope N_scope.
Import Qz48.
Lemma checks_standalone {F} (s:state 64 F) f args (fall:state 64 F->Prop) ret :
(forall u:state 64 F,code u=code s -> fall (set_locals (locals s) u)) ->
checks s (Call (Some(None,None)) f args) fall ret.
Proof.
intros H r t E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E.
destruct (extra.OPT_MMAP _ _);[|injection E as <- <-;exact Logic.I].
destruct (lookup_code _ _ _) as [[b [ls sh]]|];[|injection E as <- <-;exact Logic.I].
destruct (clock s=?0);[injection E as <- <-;exact Logic.I|];rewrite fix_clock_evaluate in E.
destruct (evaluate(b,_)) as [[res|] z] eqn:B;[destruct res|];try (injection E as <- <-;exact Logic.I).
destruct (negb _);[injection E as <- <-;exact Logic.I|injection E as <- <-;apply H;exact (evaluate_code_invariant _ _ _ _ B)].
Qed.
Definition item_slice (start rem:word 64) (v:panSem.v 64) := exists h n flag,
v=panSem.RStruct [ValWord flag;ValWord(start+h)%w;ValWord n;ValWord(h+n)%w] /\ fits_item rem h n /\ (flag=n2w 0 \/ 0<w2n h).
Lemma item_slice_body {F} (s:state 64 F) start rem :
code s=guest_table -> has_word s (strlit "p") start -> has_word s (strlit "len") rem ->
checks s (function_body guestFn_rlp_item) (fun _=>False) (item_slice start rem).
Proof.
intros C Src Len;unfold function_body;cbn [guestFn_rlp_item body].
Ltac item_descend :=
cbv beta; lazymatch goal with
| |- checks _ (Seq _ _) _ _=>apply checks_seq;item_descend
| |- checks _ (If _ _ _) _ _=>apply checks_if;[intros ? ? ?|intro];item_descend
| |- checks _ (Dec _ _ _ _) _ _=>apply checks_dec;intros ? ?;item_descend
| |- checks _ (DecCall _ _ _ _ _) _ _=>apply checks_bind;intros ? ? ?;item_descend
| |- checks _ (Call _ _ _) _ _=>first [apply checks_fail;cbn [set_var set_locals code] in *;congruence|apply checks_standalone;intros ? ?;item_descend]
| |- checks _ panLang.Skip _ _=>apply checks_skip;item_descend
| |- checks _ (panLang.Return _) _ _=>apply checks_ret;intros result Val
end.
item_descend.
all: assert (Nonzero:rem<>n2w 0) by (exact (cmp_zero_false s (Var Local (strlit "len")) rem Len H)).
all: repeat match goal with
| G:eval _ (Cmp Lower (Op Sub _) (Var Local _))=Some(ValWord(n2w 0)) |- _ =>
let x:=fresh "available" in let y:=fresh "size" in let X:=fresh "Avail" in let Y:=fresh "Size" in let B:=fresh "Bound" in
destruct (cmp_lower_false _ _ _ G) as (x & y & X & Y & B);clear G
end.
all: unfold has_word in Len,Src.
Ltac item_evals Len Src E := cbn [eval extra.OPT_MMAP set_var set_locals locals] in E;repeat rewrite FLOOKUP_UPDATE in E;repeat match type of E with context [decide (?x = ?y)]=>destruct (decide (x=y)) in E;try congruence end;try rewrite Len in E;try rewrite Src in E;cbn [OPTION_BIND] in E.
all: repeat match goal with G:eval _ (Var Local _) = Some(ValWord _) |- _=>item_evals Len Src G end.
all: repeat match goal with G:Some ?v=Some (ValWord ?w) |- _=>is_var v;injection G as -> end.
all: repeat match goal with G:eval _ (Op Sub _) = Some(ValWord _) |- _=>item_evals Len Src G end.
all: item_evals Len Src Val.
all: repeat match goal with
| G:_=Some(ValWord ?available) |- _=>is_var available;
first [change (Some(ValWord(rem-n2w 1)%w)=Some(ValWord available)) in G;injection G as <-
|match goal with D:w2n ?width<=_ |- _=>change (Some(ValWord(rem-n2w 1-width)%w)=Some(ValWord available)) in G;injection G as <- end]
end.
all: cbn [OPTION_BIND ] in Val.
all: injection Val as <-.
all: unfold item_slice.
all: cbn [OPTION_BIND];repeat rewrite (proj1 WORD_ADD_0).
all: match goal with
| |- exists _ _ _, RStruct [_;ValWord ?ptr;_;_]=_ /\ _ =>
is_var ptr;exists (n2w 0),(n2w 1),(n2w 0);split;[rewrite (proj1 WORD_ADD_0);reflexivity|split;[apply single_byte_fits;assumption|left;reflexivity]]
| |- exists _ _ _, RStruct [ValWord ?flag;ValWord (?ptr + (n2w 1+?width))%w;ValWord ?size;_]=_ /\ _ =>
exists (n2w 1+width)%w,size,flag;split;[rewrite (WORD_ADD_ASSOC (n2w 1) width size);reflexivity|split;[apply long_item_fits;assumption|right;apply (length_prefix_positive rem width);assumption]]
| |- exists _ _ _, RStruct [ValWord ?flag;_;ValWord ?size;_]=_ /\ _ =>
exists (n2w 1),size,flag;split;[reflexivity|split;[apply short_item_fits;assumption|right;reflexivity]]
end.
Qed.

Lemma item_lookup : FLOOKUP guest_table (strlit "rlp_item")=
Some ([(strlit "p",One);(strlit "len",One)],(function_body guestFn_rlp_item,Comb [One;One;One;One])).
Proof. vm_compute;reflexivity. Qed.
Local Opaque guest_table.
Theorem guest_item_slice {F} start rem pc ls sh (s u:state 64 F) value :
Qz17.mapped s ->
lookup_code guest_table (strlit "rlp_item") [ValWord start;ValWord rem]=Some(pc,(ls,sh)) ->
evaluate(pc,set_locals ls s)=(Some(panSem.Return value),u) -> item_slice start rem value.
Proof.
intros M L E;unfold lookup_code in L;rewrite item_lookup in L.
destruct (_ && _)%bool;[injection L as <- <- <-|discriminate].
match type of E with evaluate (_,?t)=_=>set (entry:=t) in * end.
refine (item_slice_body entry start rem (proj1 M) _ _ _ _ E);
unfold entry;
unfold has_word;cbn [set_locals locals];repeat rewrite FLOOKUP_UPDATE;reflexivity.
Qed.

Theorem item_slice_contained start rem v ceiling :
item_slice start rem v -> w2n start+w2n rem<=ceiling -> ceiling<dimword 64 ->
exists flag addr size total,
v=RStruct [ValWord flag;ValWord addr;ValWord size;ValWord total] /\
w2n start<=w2n addr /\ w2n addr+w2n size=w2n start+w2n total /\
0<w2n total /\ w2n total<=w2n rem /\ w2n addr+w2n size<=ceiling.
Proof.
intros (h & n & flag & -> & [Pos Fits] & Tag) End Limit.
exists flag,(start+h)%w,n,(h+n)%w;split;[reflexivity|].
unfold word_add;repeat rewrite w2n_n2w;repeat rewrite N.mod_small by lia;lia.
Qed.
End Qz67.

Module Qz68.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import option.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz3 Qz5 Qz1 Qz35 Qz47 Qz42 Qz41 Qz44.
Open Scope N_scope.
Import Qz48.
Import Qz67 Qz17.
Local Opaque guest_table.

Lemma checks_bind_value {F} (s:state 64 F) name sh f args p (fall:state 64 F->Prop) ret :
(forall vs q ls rt v z, extra.OPT_MMAP (eval s) args=Some vs ->
lookup_code (code s) f vs=Some(q,(ls,rt)) ->
evaluate(q,set_locals ls (dec_clock s))=(Some(panSem.Return v),z) ->
checks (set_var name v (set_locals (locals s) z)) p
(fun t=>fall (set_locals (res_var (locals t) (name,FLOOKUP (locals s) name)) t)) ret) ->
checks s (DecCall name sh f args p) fall ret.
Proof.
intros P r t E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E.
destruct (extra.OPT_MMAP _ _) as [vs|] eqn:A;[|injection E as <- <-;exact Logic.I].
destruct (lookup_code _ _ _) as [[q [ls rt]]|] eqn:L;[|injection E as <- <-;exact Logic.I].
destruct (clock s=?0);[injection E as <- <-;exact Logic.I|]. rewrite fix_clock_evaluate in E.
destruct (evaluate(q,_)) as [[res|] z] eqn:B;[destruct res|];try solve [injection E as <- <-;exact Logic.I].
destruct (_ && _)%bool;[|injection E as <- <-;exact Logic.I].
destruct (evaluate(p,_)) as [o u] eqn:U;injection E as <- <-.
specialize (P _ _ _ _ _ _ eq_refl L B _ _ U);destruct o;exact P.
Qed.

Definition full_slice (start rem:word 64) (v:panSem.v 64) :=
exists h n flag, v=RStruct [ValWord flag;ValWord(start+h)%w;ValWord n;ValWord rem] /\
fits_item rem h n /\ (h+n)%w=rem /\ (flag=n2w 0 \/ 0<w2n h).

Lemma full_slice_body {F} (s:state 64 F) start rem :
mapped s -> has_word s (strlit "p") start -> has_word s (strlit "len") rem ->
checks s (function_body guestFn_rlp_decode_fully) (fun _=>False) (full_slice start rem).
Proof.
intros M P L. unfold function_body;cbn [guestFn_rlp_decode_fully body].
apply checks_bind_value;intros vs pc ls rt v z A K B.
cbn [extra.OPT_MMAP] in A;change (eval s (Var Local (strlit "p"))=Some(ValWord start)) in P;
change (eval s (Var Local (strlit "len"))=Some(ValWord rem)) in L.
rewrite P,L in A;injection A as <-.
rewrite (proj1 M) in K.
destruct (guest_item_slice start rem pc ls rt (dec_clock s) z v M K B) as (h & n & flag & -> & Fits & Tag).
apply checks_seq,checks_if.
- intros;apply checks_fail;exact (eq_trans (evaluate_code_invariant _ _ _ _ B) (proj1 M)).
- intro G;apply checks_skip,checks_ret;intros result R.
cbn [eval set_var set_locals locals] in R,G;repeat rewrite FLOOKUP_UPDATE in R,G.
cbn [OPTION_BIND] in R,G;injection R as <-.
unfold has_word in *;cbn [eval] in L;repeat match type of G with context [decide (?x = ?y)]=>destruct (decide (x=y)) in G;try congruence end;try rewrite L in G.
cbn [OPTION_BIND word_cmp] in G.
rewrite FLOOKUP_UPDATE in G;destruct (decide (strlit "it"=strlit "len"));[discriminate|].
rewrite L in G;change (Some (ValWord (if negb (bool_decide ((h+n)%w=rem)) then n2w 1 else n2w 0))=Some(ValWord(n2w 0:word 64))) in G.
destruct (bool_decide ((h+n)%w=rem)) eqn:D;[|discriminate].
apply bool_decide_spec in D;exists h,n,flag;rewrite D;auto.
Qed.
Lemma full_lookup : FLOOKUP guest_table (strlit "rlp_decode_fully")=
Some ([(strlit "p",One);(strlit "len",One)],(function_body guestFn_rlp_decode_fully,Comb [One;One;One;One])).
Proof. vm_compute;reflexivity. Qed.
Local Opaque guest_table.
Theorem guest_full_slice {F} start rem pc ls sh (s u:state 64 F) value :
Qz17.mapped s ->
lookup_code guest_table (strlit "rlp_decode_fully") [ValWord start;ValWord rem]=Some(pc,(ls,sh)) ->
evaluate(pc,set_locals ls s)=(Some(panSem.Return value),u) -> full_slice start rem value.
Proof.
intros M L E;unfold lookup_code in L;rewrite full_lookup in L.
destruct (_ && _)%bool;[injection L as <- <- <-|discriminate].
match type of E with evaluate (_,?t)=_=>set (entry:=t) in * end.
refine (full_slice_body entry start rem M _ _ _ _ E);
unfold entry;
unfold has_word;cbn [set_locals locals];repeat rewrite FLOOKUP_UPDATE;reflexivity.
Qed.

Theorem full_slice_endpoint start rem v :
full_slice start rem v -> w2n start+w2n rem<dimword 64 ->
exists flag addr size,
v=RStruct [ValWord flag;ValWord addr;ValWord size;ValWord rem] /\
w2n start<=w2n addr /\ w2n addr+w2n size=w2n start+w2n rem.
Proof.
intros (h & n & flag & -> & [Pos Fits] & Eq & Tag) End.
assert (Exact:w2n h+w2n n=w2n rem).
{ rewrite <-Eq;unfold word_add;rewrite w2n_n2w,N.mod_small by lia;reflexivity. }
exists flag,(start+h)%w,n;split;[reflexivity|].
unfold word_add;rewrite w2n_n2w,N.mod_small by lia;lia.
Qed.
End Qz68.

Module Qz69.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import option.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz3 Qz5 Qz1 Qz35 Qz47 Qz42 Qz41 Qz44.
Open Scope N_scope.
Import Qz48.
Import Qz66 Qz68 Qz67.


Definition short_total (b:word 64) : option (word 64) :=
if word_cmp Lower b (n2w 128) then Some(n2w 1)
else if word_cmp NotLower (n2w 183) b then Some(n2w 1+(b-n2w 128))%w
else if word_cmp NotLower (n2w 191) b then None
else if word_cmp NotLower (n2w 247) b then Some(n2w 1+(b-n2w 192))%w
else None.

Ltac walk_short :=
cbv beta;lazymatch goal with
| |- checks _ (Seq _ _) _ _=>apply checks_seq;walk_short
| |- checks _ (If _ _ _) _ _=>apply checks_if;[intros ? ? ?|intro];walk_short
| |- checks _ (Dec _ _ _ _) _ _=>apply checks_dec;intros ? ?;walk_short
| |- checks _ (DecCall _ _ _ _ _) _ _=>apply checks_bind;intros ? ? ?;walk_short
| |- checks _ (Call _ _ _) _ _=>apply checks_fail;cbn [set_var set_locals code] in *;congruence
| |- checks _ panLang.Skip _ _=>apply checks_skip;walk_short
| |- checks _ (panLang.Return _) _ _=>apply checks_ret;intros result Val
end.
Ltac short_guards B :=
repeat match goal with
| G:eval _ (LoadByte (Var Local (strlit "p")))=Some ?v |- _=>is_var v;rewrite B in G;injection G as <-
end;
repeat match goal with
| G:eval _ (Cmp _ (Var Local (strlit "b")) (Const _))=_ |- _=>cbn [eval set_var set_locals locals] in G;rewrite FLOOKUP_UPDATE in G;cbn [OPTION_BIND ValWord] in G;destruct (decide (strlit "b"=strlit "b")) in G;[|contradiction];cbn [ValWord] in G
| G:eval _ (Cmp _ (Const _) (Var Local (strlit "b"))) =_ |- _=>cbn [eval set_var set_locals locals] in G;rewrite FLOOKUP_UPDATE in G;cbn [OPTION_BIND ValWord] in G;destruct (decide (strlit "b"=strlit "b")) in G;[|contradiction];cbn [ValWord] in G
end.
Ltac classify_short S :=
unfold short_total in S;
repeat match type of S with context [if ?c then _ else _]=>destruct c eqn:? in *;cbn [OPTION_BIND] in *;try discriminate S end;
try congruence.
Lemma unchecked_short_body {F} (s:state 64 F) b len :
eval s (LoadByte (Var Local (strlit "p")))=Some(ValWord b) -> short_total b=Some len ->
checks s (function_body guestFn_rlp_item_total_unchecked) (fun _=>False) (fun v=>v=ValWord len).
Proof.
intros B S;unfold function_body;cbn [guestFn_rlp_item_total_unchecked body];walk_short.
all: short_guards B.
all: classify_short S.
all: injection S as <-;cbn [eval extra.OPT_MMAP set_var set_locals locals] in Val;try rewrite FLOOKUP_UPDATE in Val;try (destruct (decide (strlit "b"=strlit "b")) in Val;[|contradiction]);cbn [OPTION_BIND ValWord] in Val;try congruence.
all: repeat match goal with G:Some(ValWord ?x)=Some(ValWord ?y) |- _=>first [discriminate G|is_var y;injection G as <-;try contradiction|clear G] end.
all: try (injection Val as <-;do 2 f_equal;stack_removeProof.wring).
all: match goal with |- ?res=ValWord(n2w 1+(?byte-n2w ?k))%w =>
change (Some(ValWord((n2w 1+(byte+n2w 0))-n2w k)%w)=Some res) in Val;
injection Val as <-;f_equal;stack_removeProof.wring end.
Qed.

Definition header_total_is len (v:panSem.v 64) := exists h n tag,
v=header_value h n tag /\ (h+n)%w=len.
Lemma checked_short_body {F} (s:state 64 F) b len :
code s=guest_table -> eval s (LoadByte (Var Local (strlit "p")))=Some(ValWord b) ->
short_total b=Some len ->
checks s (function_body guestFn_rlp_item_header) (fun _=>False) (header_total_is len).
Proof.
intros C B S;unfold function_body;cbn [guestFn_rlp_item_header body];walk_short.
all: short_guards B;classify_short S.
all: repeat match goal with G:Some(ValWord ?x)=Some(ValWord ?y) |- _=>first [discriminate G|is_var y;injection G as <-;try contradiction|clear G] end.
all: injection S as <-.
all: repeat match goal with G:eval _ (Op Sub [Var Local (strlit "b");Const(n2w ?k)])=Some ?v |- _=>
cbn [eval extra.OPT_MMAP set_var set_locals locals] in G;rewrite FLOOKUP_UPDATE in G;
destruct (decide (strlit "b"=strlit "b")) in G;[|contradiction];
change (Some(ValWord(b-n2w k)%w)=Some v) in G;injection G as <- end.
all: cbn [eval extra.OPT_MMAP set_var set_locals locals] in Val;repeat rewrite FLOOKUP_UPDATE in Val;
repeat match type of Val with context [decide (?x = ?y)]=>destruct (decide (x=y)) in Val;try congruence end;
injection Val as <-;do 3 eexists;split;reflexivity.
Qed.

Definition prefix_byte {F} (s:state 64 F) addr (b:word 64) :=
exists byte,mem_load_byte (memory s) (memaddrs s) (be s) addr=Some byte /\ b=w2w byte.
Lemma prefix_load {F} (s:state 64 F) addr b : has_word s (strlit "p") addr ->
prefix_byte s addr b -> eval s (LoadByte (Var Local (strlit "p")))=Some(ValWord b).
Proof. intros P (x & H & ->);cbn [eval];rewrite P;cbn [ValWord];rewrite H;reflexivity. Qed.
Local Opaque guest_table.
Theorem reads_short_total {F} (s:state 64 F) addr b len :
prefix_byte s addr b -> short_total b=Some len -> reads_total s addr len.
Proof.
intros Byte Short pc ls rt v z L E;unfold lookup_code in L;rewrite unchecked_lookup in L.
destruct (_ && _)%bool;[injection L as <- <- <-|discriminate].
match type of E with evaluate (_,?st)=_=>set (entry:=st) in * end.
refine (unchecked_short_body entry b len (prefix_load entry addr b _ Byte) Short _ _ E).
change (FLOOKUP (FEMPTY |+ (strlit "p",ValWord addr)) (strlit "p")=Some(ValWord addr));rewrite FLOOKUP_UPDATE;reflexivity.
Qed.

Theorem header_short_total {F} (s z:state 64 F) addr rem b len pc ls rt v :
code s=guest_table -> prefix_byte s addr b -> short_total b=Some len ->
lookup_code guest_table (strlit "rlp_item_header") [ValWord addr;ValWord rem]=Some(pc,(ls,rt)) ->
evaluate(pc,set_locals ls s)=(Some(panSem.Return v),z) -> header_total_is len v.
Proof.
intros C Byte Short L E;unfold lookup_code in L;rewrite header_lookup in L.
destruct (_ && _)%bool;[injection L as <- <- <-|discriminate].
match type of E with evaluate (_,?st)=_=>set (entry:=st) in * end.
refine (checked_short_body entry b len C (prefix_load entry addr b _ Byte) Short _ _ E).
change (FLOOKUP (FEMPTY |+ (strlit "p",ValWord addr) |+ (strlit "len",ValWord rem)) (strlit "p")=Some(ValWord addr));repeat rewrite FLOOKUP_UPDATE;reflexivity.
Qed.

Local Abbreviation h := (strlit "h").
Theorem checked_item_short_total {F} (s u:state 64 F) addr rem b len pc ls sh value :
code s=guest_table -> prefix_byte s addr b -> short_total b=Some len ->
lookup_code guest_table (strlit "rlp_item_total") [ValWord addr;ValWord rem]=Some(pc,(ls,sh)) ->
evaluate(pc,set_locals ls s)=(Some(panSem.Return value),u) -> value=ValWord len.
Proof.
intros C Byte Short L E. unfold lookup_code in L;rewrite total_lookup in L.
destruct (_ && _)%bool;[injection L as <- <- <-|discriminate].
set (entry:=set_locals _ s) in E.
assert (args:extra.OPT_MMAP (eval entry) [Var Local (strlit "p");Var Local (strlit "len")]=Some[ValWord addr;ValWord rem]).
{ cbn [eval extra.OPT_MMAP]. unfold entry;cbn [set_locals locals].
change (extra.OPT_MMAP (eval (set_locals (FEMPTY |+ (strlit "p",ValWord addr) |+ (strlit "len",ValWord rem)) s)) [Var Local (strlit "p");Var Local (strlit "len")]=Some[ValWord addr;ValWord rem]).
cbn [eval extra.OPT_MMAP set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity. }
change (evaluate (DecCall h (Comb[One;One;One]) (strlit "rlp_item_header")
[Var Local (strlit "p");Var Local (strlit "len")] total_tail,entry)=(Some(panSem.Return value),u)) in E.
rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite args in E.
change (code entry) with (code s) in E;rewrite C in E.
destruct (lookup_code _ _ _) as [[q [lc rt]]|] eqn:L;[|discriminate].
destruct (clock entry=?0);[discriminate|]. rewrite fix_clock_evaluate in E.
destruct (evaluate(q,set_locals lc (dec_clock entry))) as [[res|] z] eqn:run;[destruct res|discriminate];[discriminate|discriminate|discriminate|discriminate| |discriminate|discriminate].
match type of run with context [panSem.Return ?v] =>
destruct (header_short_total (dec_clock entry) z addr rem b len q lc rt v C Byte Short L run) as (hsize & payload & flag & -> & price) end.
destruct (_ && _)%bool;[|discriminate].
match type of E with context [evaluate(total_tail,?t)]=>set (st:=t) in *;destruct (evaluate(total_tail,st)) as [r tail_end] eqn:tail end.
injection E as -> _. assert (H:FLOOKUP (locals st) h=Some(header_value hsize payload flag)).
{ unfold st;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity. }
rewrite <-price;exact (total_tail_returns _ _ _ _ _ _ H tail).
Qed.

Theorem checked_short_replay {F} (s finished replay:state 64 F) addr rem b len pc ls rt value :
Qz17.mapped s -> prefix_byte s addr b -> prefix_byte replay addr b ->
short_total b=Some len ->
lookup_code guest_table (strlit "rlp_item_total") [ValWord addr;ValWord rem]=Some(pc,(ls,rt)) ->
evaluate(pc,set_locals ls s)=(Some(panSem.Return value),finished) ->
value=ValWord len /\ reads_total replay addr len /\ 0<w2n len /\ w2n len<=w2n rem.
Proof.
intros M Byte Again Short L E.
pose proof (checked_item_short_total s finished addr rem b len pc ls rt value (proj1 M) Byte Short L E) as V.
destruct (total_from_header header_returns_fitting_item (ValWord addr) rem pc ls rt s finished value M L E) as (n & N & Bounds).
rewrite V in N;injection N as <-;split;[exact V|split;[apply (reads_short_total replay addr b len Again Short)|exact Bounds]].
Qed.
End Qz69.

Module Qz6a.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import option.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz3 Qz5 Qz1 Qz35 Qz47 Qz42 Qz41 Qz44.
Open Scope N_scope.
Import Qz48.
Import Qz66 Qz68 Qz67.



Import Qz69 Qz60 Qz2 Qz3e Qz52.
Definition length_loop := match function_body guestFn_rlp_read_length with
| Seq _ (Dec _ _ _ (Dec _ _ _ (Seq (While g body) _)))=>(g,body)
| _=>(Const(n2w 0),panLang.Skip) end.
Definition append_byte (acc byte:word 64) := word_or (word_lsl acc 8) byte.
Definition acc_key := strlit "v".
Definition idx_key := strlit "i".
Definition next_acc (sindex:word 64) := (sindex+n2w 1)%w.
Fixpoint length_bytes {F} (s:state 64 F) p i bs :=
match bs with nil=>True|b::rest=>prefix_byte s (p+i)%w b /\ length_bytes s p (next_acc i) rest end.
Lemma length_bytes_data {F} (s t:state 64 F) p i bs :
memory t=memory s -> memaddrs t=memaddrs s -> be t=be s ->
length_bytes s p i bs -> length_bytes t p i bs.
Proof.
intros M D B;revert i;induction bs as [|b bs IH];intros i;cbn [length_bytes];auto.
intros [(byte & Byte & ->) Rest];split;[exists byte;rewrite M,D,B;auto|apply IH,Rest].
Qed.
Definition byte_update (i acc byte:word 64) {F} (s:state 64 F) :=
set_var idx_key (ValWord(next_acc i)) (set_var acc_key (ValWord(append_byte acc byte)) s).
Lemma length_step {F} (s t:state 64 F) p i acc byte r :
has_word s (strlit "p") p -> has_word s idx_key i -> has_word s acc_key acc ->
prefix_byte s (p+i)%w byte ->
evaluate(snd length_loop,s)=(r,t) ->
(r=None /\ t=byte_update i acc byte s) \/ r=Some Error.
Proof.
intros P I V (raw & Byte & ->) E.
change (evaluate(Seq (Assign Local acc_key (Op Or [panLang.Shift ast.Lsl (Var Local acc_key) (Const(n2w 8));
LoadByte(Op Add [Var Local (strlit "p");Var Local idx_key])])) (Assign Local idx_key (Qz1.increment idx_key (n2w 1))),s)=(r,t)) in E.
rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite fix_clock_evaluate in E.
assert (A:eval s (LoadByte(Op Add [Var Local (strlit "p");Var Local idx_key]))=Some(ValWord(w2w raw))).
{ change (match eval s (Op Add [Var Local (strlit "p");Var Local idx_key]) with Some(panSem.Val (Word w))=>match mem_load_byte (memory s) (memaddrs s) (be s) w with Some x=>Some(ValWord(w2w x:word 64))|_=>None end|_=>None end=Some(ValWord(w2w raw)));rewrite (plus_vars _ _ _ _ _ P I);cbn [ValWord];rewrite Byte;reflexivity. }
assert (W:eval s (Op Or [panLang.Shift ast.Lsl (Var Local acc_key) (Const(n2w 8));
LoadByte(Op Add [Var Local (strlit "p");Var Local idx_key])])=Some(ValWord(append_byte acc (w2w raw)))).
{ assert (Shift:eval s (panLang.Shift ast.Lsl (Var Local acc_key) (Const(n2w 8)))=Some(ValWord(word_lsl acc 8))).
{ cbn [eval];rewrite V;reflexivity. }
remember (panLang.Shift ast.Lsl (Var Local acc_key) (Const(n2w 8))) as sh.
remember (LoadByte(Op Add [Var Local (strlit "p");Var Local idx_key])) as ld.
cbn [eval extra.OPT_MMAP];rewrite Shift,A.
change (Some(ValWord(word_or (word_lsl acc 8) (word_or (w2w raw) (n2w 0))))=Some(ValWord(append_byte acc (w2w raw)))).
rewrite (proj1 (proj2 (proj2 (proj2 (WORD_OR_CLAUSES _)))));reflexivity. }
rewrite (evaluate_eqn (Assign _ _ _)) in E;cbn [evaluate_body] in E;rewrite W in E.
destruct (is_valid_value _ _ _ _);[|injection E as <- <-;right;reflexivity].
set (u:=set_var acc_key (ValWord(append_byte acc (w2w raw))) s).
assert (Iu:has_word u idx_key i) by (unfold u,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact I).
rewrite evaluate_eqn in E;cbn [evaluate_body] in E.
change (eval _ (Qz1.increment idx_key (n2w 1))) with (eval u (Qz1.increment idx_key (n2w 1))) in E.
rewrite (Qz1.increment_eval _ _ _ _ Iu) in E.
destruct (is_valid_value _ _ _ _);injection E as <- <-;[left;auto|right;reflexivity].
Qed.

Lemma length_fold_loop {F} bs (s:state 64 F) p i acc limit :
has_word s (strlit "p") p -> has_word s idx_key i -> has_word s acc_key acc -> has_word s (strlit "n") limit ->
w2n i+N.of_nat(List.length bs)=w2n limit ->
length_bytes s p i bs ->
checks s (While (fst length_loop) (snd length_loop))
(fun t=>has_word t acc_key (fold_left append_byte bs acc)) (fun _=>False).
Proof.
revert s i acc;induction bs as [|b rest IH];intros s i acc P I V L Bound Bytes r t E;
change (fst length_loop) with (Cmp Lower (Var Local idx_key) (Var Local (strlit "n")):exp 64) in E;
rewrite evaluate_eqn in E;cbn [evaluate_body] in E;
assert (G: eval s (Cmp Lower (Var Local idx_key) (Var Local (strlit "n")))=Some(ValWord(if w2n i <? w2n limit then n2w 1 else n2w 0))) by
(cbn [eval];rewrite I,L;cbn [ValWord word_cmp];rewrite word_lo_w2n;reflexivity);
rewrite G in E.
- assert (D:(w2n i <? w2n limit)=false) by (apply N.ltb_ge;cbn in Bound;lia).
rewrite D in E;change ((None,s)=(r,t)) in E;injection E as <- <-;exact V.
- change (w2n i+N.of_nat(Datatypes.S(List.length rest))=w2n limit) in Bound.
rewrite Nat2N.inj_succ in Bound.
assert (D:(w2n i <? w2n limit)=true) by (apply N.ltb_lt;lia).
rewrite D in E;cbn [ValWord] in E.
destruct (clock s=?0);[injection E as <- <-;exact Logic.I|];rewrite fix_clock_evaluate in E.
destruct (evaluate(snd length_loop,dec_clock s)) as [out u] eqn:Step.
destruct Bytes as [Byte Rest].
destruct (length_step (dec_clock s) u p i acc b out P I V Byte Step) as [[-> ->]| ->];[|injection E as <- <-;exact Logic.I].
eapply (IH _ (next_acc i) (append_byte acc b));[| | | | | |exact E].
+ unfold has_word;cbn [byte_update set_var set_locals locals dec_clock set_clock];rewrite !FLOOKUP_UPDATE;exact P.
+ unfold has_word;cbn [byte_update set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
+ unfold has_word;cbn [byte_update set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity.
+ unfold has_word;cbn [byte_update set_var set_locals locals dec_clock set_clock];rewrite !FLOOKUP_UPDATE;exact L.
+ unfold next_acc,word_add;rewrite w2n_n2w;change (w2n (n2w 1:word 64)) with 1.
rewrite N.mod_small by (pose proof (w2n_lt limit);lia);lia.
+ eapply (length_bytes_data s);[reflexivity|reflexivity|reflexivity|exact Rest].
Qed.

Lemma read_length_fold_body {F} (s:state 64 F) p width bs :
code s=guest_table -> has_word s (strlit "p") p -> has_word s (strlit "n") width ->
N.of_nat(List.length bs)=w2n width -> length_bytes s p (n2w 0) bs ->
checks s (function_body guestFn_rlp_read_length) (fun _=>False)
(fun v=>v=ValWord(fold_left append_byte bs (n2w 0))).
Proof.
intros C P Narg Width Bytes;unfold function_body;cbn [guestFn_rlp_read_length body].
apply checks_seq,checks_if;[intros;apply checks_fail,C|intro;apply checks_skip].
apply checks_dec;intros acc [= <-];apply checks_dec;intros i [= <-];apply checks_seq.
set (entry:=set_var _ _ (set_var _ _ s)).
pose proof (length_fold_loop bs entry p (n2w 0) (n2w 0) width) as Loop.
assert (W:has_word entry (strlit "p") p /\ has_word entry idx_key (n2w 0) /\
has_word entry acc_key (n2w 0) /\ has_word entry (strlit "n") width).
{ unfold entry,has_word,idx_key,acc_key;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto. }
destruct W as (Pe & Ie & Ve & Ne).
specialize (Loop Pe Ie Ve Ne Width (length_bytes_data s entry _ _ _ eq_refl eq_refl eq_refl Bytes)).
intros r t E;specialize (Loop _ _ E);destruct r as [res|];[destruct res;try exact Logic.I;contradiction|].
apply checks_ret;intros v R;change (FLOOKUP (locals t) acc_key=Some v) in R;rewrite Loop in R;injection R as <-;reflexivity.
Qed.

Local Opaque guest_table.
Theorem read_length_fold {F} (s t:state 64 F) p width bs pc ls sh v :
code s=guest_table -> N.of_nat(List.length bs)=w2n width -> length_bytes s p (n2w 0) bs ->
lookup_code guest_table (strlit "rlp_read_length") [ValWord p;ValWord width]=Some(pc,(ls,sh)) ->
evaluate(pc,set_locals ls s)=(Some(panSem.Return v),t) -> v=ValWord(fold_left append_byte bs (n2w 0)).
Proof.
intros C Width Bytes L E;unfold lookup_code in L;rewrite read_length_lookup in L.
destruct (_ && _)%bool;[injection L as <- <- <-|discriminate].
match type of E with evaluate (_,?st)=_=>set (entry:=st) in * end.
refine (read_length_fold_body entry p width bs C _ _ Width (length_bytes_data s entry _ _ _ eq_refl eq_refl eq_refl Bytes) _ _ E).
- change (FLOOKUP (FEMPTY |+ (strlit "p",ValWord p) |+ (strlit "n",ValWord width)) (strlit "p")=Some(ValWord p));rewrite !FLOOKUP_UPDATE;reflexivity.
- change (FLOOKUP (FEMPTY |+ (strlit "p",ValWord p) |+ (strlit "n",ValWord width)) (strlit "n")=Some(ValWord width));rewrite FLOOKUP_UPDATE;reflexivity.
Qed.
End Qz6a.

Module Qz6b.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import option.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz3 Qz5 Qz1 Qz35 Qz47 Qz42 Qz41 Qz44.
Open Scope N_scope.
Import Qz48.
Import Qz66 Qz68 Qz67.


Import Qz69 Qz6a.
Definition long_width (b:word 64) :=
if word_cmp Lower b (n2w 128) then None
else if word_cmp NotLower (n2w 183) b then None
else if word_cmp NotLower (n2w 191) b then Some(b-n2w 183)%w
else if word_cmp NotLower (n2w 247) b then None
else Some(b-n2w 247)%w.
Definition long_total width bs := ((n2w 1+width)+fold_left append_byte bs (n2w 0))%w.
Ltac walk_long :=
cbv beta;lazymatch goal with
| |- checks _ (Seq _ _) _ _=>apply checks_seq;walk_long
| |- checks _ (If _ _ _) _ _=>apply checks_if;[intros ? ? ?|intro];walk_long
| |- checks _ (Dec _ _ _ _) _ _=>apply checks_dec;intros ? ?;walk_long
| |- checks _ (DecCall _ _ _ _ _) _ _=>apply checks_bind_value;intros vs pc ls rt vread z Args Look Run;pose proof (evaluate_code_invariant _ _ _ _ Run) as Code;walk_long
| |- checks _ (Call _ _ _) _ _=>apply checks_fail;cbn [set_var set_locals dec_clock set_clock code] in *;congruence
| |- checks _ panLang.Skip _ _=>apply checks_skip;walk_long
| |- checks _ (panLang.Return _) _ _=>apply checks_ret;intros result Val
end.
Ltac long_branch B Width :=
short_guards B;unfold long_width in Width;
repeat match type of Width with context [if ?c then _ else _]=>destruct c eqn:? in *;cbn [OPTION_BIND] in *;try discriminate Width end;
repeat match goal with G:Some(ValWord ?x)=Some(ValWord ?y) |- _=>first [discriminate G|is_var y;injection G as <-;try contradiction|clear G] end;
injection Width as <-.
Ltac simplify_width byte :=
repeat match goal with G:eval _ (Op Sub [Var Local (strlit "b");Const(n2w ?k)])=Some ?v |- _=>
cbn [eval extra.OPT_MMAP set_var set_locals locals] in G;rewrite FLOOKUP_UPDATE in G;
destruct (decide (strlit "b"=strlit "b")) in G;[|contradiction];
change (Some(ValWord(byte-n2w k)%w)=Some v) in G;injection G as <- end.
Ltac simplify_locals H :=
cbn [eval extra.OPT_MMAP set_var set_locals locals] in H;repeat rewrite FLOOKUP_UPDATE in H;
repeat match type of H with context [decide (?x = ?y)]=>destruct (decide (x=y)) in H;try congruence end.

Ltac read_long_call B Width b Args P Size p vs Run z bs pc ls rt vread C s Bytes Look :=
long_branch B Width;simplify_width b;simplify_locals Args;rewrite P in Args;
match type of Size with _=w2n ?w=>
change (Some[ValWord(p+(n2w 1+n2w 0))%w;ValWord w]=Some vs) in Args;
rewrite (proj1 WORD_ADD_0) in Args;injection Args as <-;
match type of Run with evaluate(_,set_locals _ ?entry)=_ =>
pose proof (read_length_fold entry z (p+n2w 1)%w w bs pc ls rt vread C Size
(length_bytes_data s entry _ _ _ eq_refl eq_refl eq_refl Bytes) ltac:(rewrite <-C;exact Look) Run) as V end end.

Lemma unchecked_long_body {F} (s:state 64 F) p b width bs :
code s=guest_table -> has_word s (strlit "p") p -> prefix_byte s p b -> long_width b=Some width ->
N.of_nat(List.length bs)=w2n width -> length_bytes s (p+n2w 1)%w (n2w 0) bs ->
checks s (function_body guestFn_rlp_item_total_unchecked) (fun _=>False) (fun v=>v=ValWord(long_total width bs)).
Proof.
intros C P Prefix Width Size Bytes;pose proof (prefix_load _ _ _ P Prefix) as B.
unfold function_body;cbn [guestFn_rlp_item_total_unchecked body];walk_long.
all: read_long_call B Width b Args P Size p vs Run z bs pc ls rt vread C s Bytes Look.
all: subst vread;simplify_locals Val;injection Val as <-;unfold long_total;f_equal;stack_removeProof.wring.
Qed.
Lemma checked_long_body {F} (s:state 64 F) p b width bs :
code s=guest_table -> has_word s (strlit "p") p -> prefix_byte s p b -> long_width b=Some width ->
N.of_nat(List.length bs)=w2n width -> length_bytes s (p+n2w 1)%w (n2w 0) bs ->
checks s (function_body guestFn_rlp_item_header) (fun _=>False) (header_total_is (long_total width bs)).
Proof.
intros C P Prefix Width Size Bytes;pose proof (prefix_load _ _ _ P Prefix) as B.
unfold function_body;cbn [guestFn_rlp_item_header body];walk_long.
all: read_long_call B Width b Args P Size p vs Run z bs pc ls rt vread C s Bytes Look.
all: subst vread;simplify_locals Val;injection Val as <-;do 3 eexists;split;[reflexivity|unfold long_total;stack_removeProof.wring].
Qed.

Local Opaque guest_table.
Theorem reads_long_total {F} (s:state 64 F) addr b width bs :
code s=guest_table -> prefix_byte s addr b -> long_width b=Some width ->
N.of_nat(List.length bs)=w2n width -> length_bytes s (addr+n2w 1)%w (n2w 0) bs ->
reads_total s addr (long_total width bs).
Proof.
intros C Byte Width Size Bytes pc ls rt v z L E;unfold lookup_code in L;rewrite unchecked_lookup in L.
destruct (_ && _)%bool;[injection L as <- <- <-|discriminate].
match type of E with evaluate (_,?st)=_=>set (entry:=st) in * end.
refine (unchecked_long_body entry addr b width bs C _ Byte Width Size (length_bytes_data s entry _ _ _ eq_refl eq_refl eq_refl Bytes) _ _ E).
change (FLOOKUP (FEMPTY |+ (strlit "p",ValWord addr)) (strlit "p")=Some(ValWord addr));rewrite FLOOKUP_UPDATE;reflexivity.
Qed.

Theorem header_long_total {F} (s z:state 64 F) addr rem b width bs pc ls rt v :
code s=guest_table -> prefix_byte s addr b -> long_width b=Some width ->
N.of_nat(List.length bs)=w2n width -> length_bytes s (addr+n2w 1)%w (n2w 0) bs ->
lookup_code guest_table (strlit "rlp_item_header") [ValWord addr;ValWord rem]=Some(pc,(ls,rt)) ->
evaluate(pc,set_locals ls s)=(Some(panSem.Return v),z) -> header_total_is (long_total width bs) v.
Proof.
intros C Byte Width Size Bytes L E;unfold lookup_code in L;rewrite header_lookup in L.
destruct (_ && _)%bool;[injection L as <- <- <-|discriminate].
match type of E with evaluate (_,?st)=_=>set (entry:=st) in * end.
refine (checked_long_body entry addr b width bs C _ Byte Width Size (length_bytes_data s entry _ _ _ eq_refl eq_refl eq_refl Bytes) _ _ E).
change (FLOOKUP (FEMPTY |+ (strlit "p",ValWord addr) |+ (strlit "len",ValWord rem)) (strlit "p")=Some(ValWord addr));repeat rewrite FLOOKUP_UPDATE;reflexivity.
Qed.
Local Abbreviation h := (strlit "h").
Theorem checked_item_long_total {F} (s u:state 64 F) addr rem b width bs pc ls sh value :
code s=guest_table -> prefix_byte s addr b -> long_width b=Some width -> N.of_nat(List.length bs)=w2n width -> length_bytes s (addr+n2w 1)%w (n2w 0) bs ->
lookup_code guest_table (strlit "rlp_item_total") [ValWord addr;ValWord rem]=Some(pc,(ls,sh)) ->
evaluate(pc,set_locals ls s)=(Some(panSem.Return value),u) -> value=ValWord(long_total width bs).
Proof.
intros C Byte Width Size Bytes L E. unfold lookup_code in L;rewrite total_lookup in L.
destruct (_ && _)%bool;[injection L as <- <- <-|discriminate].
set (entry:=set_locals _ s) in E.
assert (args:extra.OPT_MMAP (eval entry) [Var Local (strlit "p");Var Local (strlit "len")]=Some[ValWord addr;ValWord rem]).
{ cbn [eval extra.OPT_MMAP]. unfold entry;cbn [set_locals locals].
change (extra.OPT_MMAP (eval (set_locals (FEMPTY |+ (strlit "p",ValWord addr) |+ (strlit "len",ValWord rem)) s)) [Var Local (strlit "p");Var Local (strlit "len")]=Some[ValWord addr;ValWord rem]).
cbn [eval extra.OPT_MMAP set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity. }
change (evaluate (DecCall h (Comb[One;One;One]) (strlit "rlp_item_header")
[Var Local (strlit "p");Var Local (strlit "len")] total_tail,entry)=(Some(panSem.Return value),u)) in E.
rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite args in E.
change (code entry) with (code s) in E;rewrite C in E.
destruct (lookup_code _ _ _) as [[q [lc rt]]|] eqn:L;[|discriminate].
destruct (clock entry=?0);[discriminate|]. rewrite fix_clock_evaluate in E.
destruct (evaluate(q,set_locals lc (dec_clock entry))) as [[res|] z] eqn:run;[destruct res|discriminate];[discriminate|discriminate|discriminate|discriminate| |discriminate|discriminate].
match type of run with context [panSem.Return ?v] =>
destruct (header_long_total (dec_clock entry) z addr rem b width bs q lc rt v C Byte Width Size (length_bytes_data s (dec_clock entry) _ _ _ eq_refl eq_refl eq_refl Bytes) L run) as (hsize & payload & flag & -> & price) end.
destruct (_ && _)%bool;[|discriminate].
match type of E with context [evaluate(total_tail,?t)]=>set (st:=t) in *;destruct (evaluate(total_tail,st)) as [r tail_end] eqn:tail end.
injection E as -> _. assert (H:FLOOKUP (locals st) h=Some(header_value hsize payload flag)).
{ unfold st;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity. }
rewrite <-price;exact (total_tail_returns _ _ _ _ _ _ H tail).
Qed.


Inductive item_encoding := ShortItem (byte:word 64) | LongItem (byte width:word 64) (length_octets:list (word 64)).
Definition observes_encoding {F} (s:state 64 F) addr e len :=
match e with
| ShortItem b=>prefix_byte s addr b /\ short_total b=Some len
| LongItem b w bs=>prefix_byte s addr b /\ long_width b=Some w /\
N.of_nat(List.length bs)=w2n w /\ length_bytes s (addr+n2w 1)%w (n2w 0) bs /\ len=long_total w bs
end.
Theorem encoded_length_replay {F} (s finished replay:state 64 F) addr rem e len pc ls rt value :
Qz17.mapped s -> code replay=guest_table ->
observes_encoding s addr e len -> observes_encoding replay addr e len ->
lookup_code guest_table (strlit "rlp_item_total") [ValWord addr;ValWord rem]=Some(pc,(ls,rt)) ->
evaluate(pc,set_locals ls s)=(Some(panSem.Return value),finished) ->
value=ValWord len /\ reads_total replay addr len /\ 0<w2n len /\ w2n len<=w2n rem.
Proof.
intros M C;destruct e as [b|b w bs].
- intros [Byte Short] [Again _];apply (checked_short_replay s finished replay addr rem b len pc ls rt value M Byte Again Short).
- intros (Byte & Width & Size & Bytes & ->) (Again & _ & _ & More & _) L E.
pose proof (checked_item_long_total s finished addr rem b w bs pc ls rt value (proj1 M) Byte Width Size Bytes L E) as V.
destruct (total_from_header header_returns_fitting_item (ValWord addr) rem pc ls rt s finished value M L E) as (n & N & Bounds).
rewrite V in N;injection N as <-;split;[exact V|split;[apply (reads_long_total replay addr b w bs C Again Width Size More)|exact Bounds]].
Qed.
End Qz6b.

Module Qz6c.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import option.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz3 Qz5 Qz1 Qz35 Qz47 Qz42 Qz41 Qz44.
Open Scope N_scope.
Import Qz48.
Import Qz66 Qz68 Qz67.


Import Qz69 Qz6a.
Import alignment.
Import Qz6b Qz65.
Definition unchanged_below {F} (s t:state 64 F) hi :=
memaddrs t=memaddrs s /\ be t=be s /\ forall a,w2n a<hi -> memory t a=memory s a.
Definition header_bytes (e:item_encoding) :=
match e with ShortItem _=>1 | LongItem _ _ bytes=>1+N.of_nat(List.length bytes) end.
Lemma prefix_byte_below {F} (s t:state 64 F) hi addr b :
unchanged_below s t hi -> w2n addr<hi -> prefix_byte s addr b -> prefix_byte t addr b.
Proof.
intros (D & B & M) Inside (raw & Byte & ->);exists raw;split;[|reflexivity].
unfold mem_load_byte in *;rewrite M,D,B;[exact Byte|].
unfold byte_align;rewrite w2n_align;change ((w2n addr/8)*8<hi);lia.
Qed.
Lemma bytes_below {F} (s t:state 64 F) hi p i bs :
unchanged_below s t hi -> hi<dimword 64 ->
w2n p+w2n i+N.of_nat(List.length bs)<=hi ->
length_bytes s p i bs -> length_bytes t p i bs.
Proof.
intros Keep Cap;revert i;induction bs as [|b bs IH];intros i Bound Bytes;[exact Logic.I|].
change (w2n p+w2n i+N.of_nat(Datatypes.S(List.length bs))<=hi) in Bound.
rewrite Nat2N.inj_succ in Bound;destruct Bytes as [Byte Rest];split.
- apply (prefix_byte_below s t hi _ _ Keep);[unfold word_add;rewrite w2n_n2w,N.mod_small by lia;lia|exact Byte].
- apply IH;[|exact Rest];unfold next_acc,word_add;rewrite w2n_n2w;change (w2n (n2w 1:word 64)) with 1;rewrite N.mod_small by lia;lia.
Qed.
Lemma encoding_below {F} (s t:state 64 F) hi addr e len :
unchanged_below s t hi -> hi<dimword 64 -> w2n addr+header_bytes e<=hi ->
observes_encoding s addr e len -> observes_encoding t addr e len.
Proof.
intros Keep Cap;destruct e;cbn [header_bytes observes_encoding];intros Bound.
- intros [Byte S];split;[eapply prefix_byte_below;[exact Keep|lia|exact Byte]|exact S].
- intros (Byte & W & Size & Bytes & Eq);split;[eapply prefix_byte_below;[exact Keep|lia|exact Byte]|].
repeat split;try assumption;eapply (bytes_below s t hi);try assumption.
unfold word_add;rewrite w2n_n2w;change (w2n (n2w 1:word 64)) with 1;change (w2n (n2w 0:word 64)) with 0;rewrite N.mod_small by lia;lia.
Qed.
End Qz6c.

Module Qz6d.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import option.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz3 Qz5 Qz1 Qz35 Qz47 Qz42 Qz41 Qz44.
Open Scope N_scope.
Import Qz48.
Import Qz66 Qz68 Qz67.



Import Qz69 Qz60 Qz2 Qz3e Qz52.
Import Qz6a.
Fixpoint collect_length {F} (s:state 64 F) p i (n:nat) : option (list (word 64)) :=
match n with O=>Some [] | Datatypes.S k=>
match mem_load_byte (memory s) (memaddrs s) (be s) (p+i)%w,collect_length s p (next_acc i) k with
| Some b,Some bs=>Some(w2w b::bs)|_,_=>None end end.
Lemma collected_length {F} (s:state 64 F) p i n bs :
collect_length s p i n=Some bs -> length_bytes s p i bs /\ List.length bs=n.
Proof.
revert i bs;induction n as [|k IH];intros i bs;cbn [collect_length].
- intros [= <-];split;[exact Logic.I|reflexivity].
- destruct (mem_load_byte _ _ _ _) as [b|] eqn:B;[|discriminate].
destruct (collect_length _ _ _ _) as [xs|] eqn:Rest;[|discriminate].
intros [= <-];destruct (IH _ _ Rest) as (R & Size).
split;[split;[exists b;auto|exact R]|cbn;congruence].
Qed.
Lemma collect_data {F} (s t:state 64 F) p i n :
memory t=memory s -> memaddrs t=memaddrs s -> be t=be s ->
collect_length t p i n=collect_length s p i n.
Proof.
intros M D B;revert i;induction n as [|k IH];intros i;cbn [collect_length];[reflexivity|rewrite M,D,B,IH;reflexivity].
Qed.
Lemma missing_length_byte {F} (s:state 64 F) p i acc :
has_word s (strlit "p") p -> has_word s idx_key i -> has_word s acc_key acc ->
mem_load_byte (memory s) (memaddrs s) (be s) (p+i)%w=None ->
fst (evaluate(snd length_loop,s))=Some Error.
Proof.
intros P I V Missing.
change (snd length_loop) with (Seq (Assign Local acc_key (Op Or [panLang.Shift ast.Lsl (Var Local acc_key) (Const(n2w 8));LoadByte(Op Add [Var Local (strlit "p");Var Local idx_key])])) (Assign Local idx_key (Qz1.increment idx_key (n2w 1)))).
assert (A:eval s (LoadByte(Op Add [Var Local (strlit "p");Var Local idx_key]))=None).
{ change (match eval s (Op Add [Var Local (strlit "p");Var Local idx_key]) with Some(panSem.Val (Word w))=>match mem_load_byte (memory s) (memaddrs s) (be s) w with Some x=>Some(ValWord(w2w x:word 64))|_=>None end|_=>None end=None);rewrite (plus_vars _ _ _ _ _ P I);cbn [ValWord];rewrite Missing;reflexivity. }
rewrite evaluate_eqn;cbn [evaluate_body];rewrite fix_clock_evaluate,(evaluate_eqn (Assign _ _ _));cbn [evaluate_body].
remember (LoadByte(Op Add [Var Local (strlit "p");Var Local idx_key])) as ld.
cbn [eval extra.OPT_MMAP];rewrite A,V;reflexivity.
Qed.

Lemma unreadable_length_loop {F} k (s:state 64 F) p i acc limit :
has_word s (strlit "p") p -> has_word s idx_key i -> has_word s acc_key acc -> has_word s (strlit "n") limit ->
w2n i+N.of_nat k=w2n limit -> collect_length s p i k=None ->
checks s (While (fst length_loop) (snd length_loop)) (fun _=>False) (fun _=>False).
Proof.
revert s i acc;induction k as [|k IH];intros s i acc P I V L Bound Missing;[discriminate Missing|].
intros r t E;rewrite Nat2N.inj_succ in Bound.
rewrite evaluate_eqn in E;cbn [evaluate_body] in E.
assert (G:eval s (fst length_loop)=Some(ValWord(n2w 1))).
{ change (fst length_loop) with (Cmp Lower (Var Local idx_key) (Var Local (strlit "n")):exp 64).
cbn [eval];rewrite I,L;cbn [ValWord word_cmp];rewrite word_lo_w2n.
destruct (N.ltb_spec (w2n i) (w2n limit));[reflexivity|lia]. }
rewrite G in E;destruct (clock s=?0);[injection E as <- <-;exact Logic.I|];rewrite fix_clock_evaluate in E.
destruct (evaluate(snd length_loop,dec_clock s)) as [out u] eqn:Step.
cbn [collect_length] in Missing.
destruct (mem_load_byte _ _ _ _) as [b|] eqn:B.
- assert (Byte:prefix_byte (dec_clock s) (p+i)%w (w2w b)) by (exists b;auto).
destruct (length_step (dec_clock s) _ p i acc _ _ P I V Byte Step) as [[-> ->]| ->];[|injection E as <- <-;exact Logic.I].
destruct (collect_length s p (next_acc i) k) eqn:Tail;[discriminate|].
eapply (IH _ (next_acc i) (append_byte acc (w2w b)));[| | | | | |exact E].
+ unfold has_word;cbn [byte_update set_var set_locals locals dec_clock set_clock];rewrite !FLOOKUP_UPDATE;exact P.
+ unfold has_word;cbn [byte_update set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
+ unfold has_word;cbn [byte_update set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity.
+ unfold has_word;cbn [byte_update set_var set_locals locals dec_clock set_clock];rewrite !FLOOKUP_UPDATE;exact L.
+ unfold next_acc,word_add;rewrite w2n_n2w;change (w2n (n2w 1:word 64)) with 1.
rewrite N.mod_small by (pose proof (w2n_lt limit);lia);lia.
+ match goal with |- collect_length ?u _ _ _=_=>rewrite (collect_data s u p (next_acc i) k eq_refl eq_refl eq_refl);exact Tail end.
- pose proof (missing_length_byte (dec_clock s) p i acc P I V B) as Err.
rewrite Step in Err;cbn in Err;subst out;injection E as <- <-;exact Logic.I.
Qed.
Lemma unreadable_length_body {F} (s:state 64 F) p width k :
code s=guest_table -> has_word s (strlit "p") p -> has_word s (strlit "n") width ->
N.of_nat k=w2n width -> collect_length s p (n2w 0) k=None ->
checks s (function_body guestFn_rlp_read_length) (fun _=>False)
(fun _=>False).
Proof.
intros C P Narg Width Bytes;unfold function_body;cbn [guestFn_rlp_read_length body].
apply checks_seq,checks_if;[intros;apply checks_fail,C|intro;apply checks_skip].
apply checks_dec;intros acc [= <-];apply checks_dec;intros i [= <-];apply checks_seq.
set (entry:=set_var _ _ (set_var _ _ s)).
pose proof (unreadable_length_loop k entry p (n2w 0) (n2w 0) width) as Loop.
assert (W:has_word entry (strlit "p") p /\ has_word entry idx_key (n2w 0) /\
has_word entry acc_key (n2w 0) /\ has_word entry (strlit "n") width).
{ unfold entry,has_word,idx_key,acc_key;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto. }
destruct W as (Pe & Ie & Ve & Ne).
specialize (Loop Pe Ie Ve Ne Width ltac:(rewrite (collect_data s entry _ _ _ eq_refl eq_refl eq_refl);exact Bytes)).
intros r t E;specialize (Loop _ _ E);destruct r as [res|];[destruct res|];try exact Logic.I;contradiction.
Qed.


Local Opaque guest_table.
Theorem read_length_observation {F} (s t:state 64 F) p width pc ls sh v :
code s=guest_table ->
lookup_code guest_table (strlit "rlp_read_length") [ValWord p;ValWord width]=Some(pc,(ls,sh)) ->
evaluate(pc,set_locals ls s)=(Some(panSem.Return v),t) ->
exists bs, N.of_nat(List.length bs)=w2n width /\ length_bytes s p (n2w 0) bs /\ v=ValWord(fold_left append_byte bs (n2w 0)).
Proof.
intros C L E;destruct (collect_length s p (n2w 0) (N.to_nat(w2n width))) as [bs|] eqn:Collect.
- destruct (collected_length _ _ _ _ _ Collect) as (Bytes & Size).
assert (W:N.of_nat(List.length bs)=w2n width) by (rewrite Size,N2Nat.id;reflexivity).
exists bs;split;[exact W|split;[exact Bytes|exact (read_length_fold s t p width bs pc ls sh v C W Bytes L E)]].
- unfold lookup_code in L;rewrite read_length_lookup in L.
destruct (_ && _)%bool;[injection L as <- <- <-|discriminate].
match type of E with evaluate (_,?st)=_=>set (entry:=st) in * end.
exfalso;refine (unreadable_length_body entry p width (N.to_nat(w2n width)) C _ _ (N2Nat.id _) _ _ _ E).
+ change (FLOOKUP (FEMPTY |+ (strlit "p",ValWord p) |+ (strlit "n",ValWord width)) (strlit "p")=Some(ValWord p));rewrite !FLOOKUP_UPDATE;reflexivity.
+ change (FLOOKUP (FEMPTY |+ (strlit "p",ValWord p) |+ (strlit "n",ValWord width)) (strlit "n")=Some(ValWord width));rewrite FLOOKUP_UPDATE;reflexivity.
+ rewrite (collect_data s entry _ _ _ eq_refl eq_refl eq_refl);exact Collect.
Qed.
End Qz6d.

Module Qz6e.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import option.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz3 Qz5 Qz1 Qz35 Qz47 Qz42 Qz41 Qz44.
Open Scope N_scope.
Import Qz48.
Import Qz66 Qz68 Qz67.


Import Qz69 Qz6a.
Import Qz6b Qz6d Qz6c.
Local Opaque guest_table.
Definition observed_header {F} (s:state 64 F) p width v :=
exists bs, N.of_nat(List.length bs)=w2n width /\ length_bytes s (p+n2w 1)%w (n2w 0) bs /\
exists tag,v=header_value (n2w 1+width)%w (fold_left append_byte bs (n2w 0)) tag.
Lemma observe_long_header_body {F} (s:state 64 F) p b width :
code s=guest_table -> has_word s (strlit "p") p -> prefix_byte s p b -> long_width b=Some width ->
checks s (function_body guestFn_rlp_item_header) (fun _=>False) (observed_header s p width).
Proof.
intros C P Prefix Width;pose proof (prefix_load _ _ _ P Prefix) as B.
unfold function_body;cbn [guestFn_rlp_item_header body];walk_long.
all: long_branch B Width;simplify_width b;simplify_locals Args;rewrite P in Args.
all: match goal with |- observed_header _ _ ?w _=>
change (Some[ValWord(p+(n2w 1+n2w 0))%w;ValWord w]=Some vs) in Args;
rewrite (proj1 WORD_ADD_0) in Args;injection Args as <-;
match type of Run with evaluate(_,set_locals _ ?entry)=_ =>
destruct (read_length_observation entry z (p+n2w 1)%w w pc ls rt vread C ltac:(rewrite <-C;exact Look) Run)
as (bs & Size & Bytes & ->);
exists bs;split;[exact Size|split;[exact (length_bytes_data entry s _ _ _ eq_refl eq_refl eq_refl Bytes)|]] end end.
all: simplify_locals Val;injection Val as <-;rewrite (proj1 WORD_ADD_0);eexists;reflexivity.
Qed.
Lemma header_needs_prefix {F} (s:state 64 F) :
code s=guest_table -> eval s (LoadByte (Var Local (strlit "p")))=None ->
checks s (function_body guestFn_rlp_item_header) (fun _=>False) (fun _=>False).
Proof.
intros C Missing;unfold function_body;cbn [guestFn_rlp_item_header body].
apply checks_seq,checks_if;[intros;apply checks_fail,C|intro;apply checks_skip,checks_dec;intros v Read;congruence].
Qed.
Lemma prefix_classifies b : (exists len,short_total b=Some len) \/ (exists width,long_width b=Some width).
Proof. unfold short_total,long_width;repeat match goal with |- context [if ?c then _ else _]=>destruct c end;eauto. Qed.
Lemma long_header_size b width : long_width b=Some width ->
w2n (n2w 1+width)%w=1+w2n width.
Proof.
unfold long_width,word_cmp;repeat rewrite word_lo_w2n.
repeat match goal with |- context [if ?c then _ else _]=>destruct c eqn:? end;try discriminate.
all: intros [= <-];unfold word_add;rewrite w2n_n2w;change (w2n (n2w 1:word 64)) with 1.
all: repeat match goal with G:negb _=false |- _=>apply negb_false_iff in G end.
all: repeat match goal with G:(_ <? _)=true |- _=>apply N.ltb_lt in G end.
all: match goal with |- context [w2n (?x-n2w ?k)%w]=>rewrite word_sub_w2n by (apply WORD_LS;change (w2n (n2w k:word 64)) with k in *;lia);change (w2n(n2w k:word 64)) with k in * end.
all: rewrite N.mod_small by (pose proof (w2n_lt b);lia);reflexivity.
Qed.
Theorem header_observation {F} (s z:state 64 F) p rem pc ls rt v :
Qz17.mapped s ->
lookup_code guest_table (strlit "rlp_item_header") [ValWord p;ValWord rem]=Some(pc,(ls,rt)) ->
evaluate(pc,set_locals ls s)=(Some(panSem.Return v),z) ->
exists e len,observes_encoding s p e len /\ header_total_is len v /\ Qz6c.header_bytes e<=w2n rem.
Proof.
intros M L E;pose proof (proj1 M) as C;destruct (guest_header_result (ValWord p) rem pc ls rt s z v M L E) as (head & payload & flag & V & Fit & Tag);unfold lookup_code in L;rewrite header_lookup in L.
destruct (_ && _)%bool;[injection L as <- <- <-|discriminate L].
match type of E with evaluate (_,?st)=_=>set (entry:=st) in * end.
assert (P:has_word entry (strlit "p") p).
{ change (FLOOKUP (FEMPTY |+ (strlit "p",ValWord p) |+ (strlit "len",ValWord rem)) (strlit "p")=Some(ValWord p));rewrite !FLOOKUP_UPDATE;reflexivity. }
destruct (mem_load_byte (memory s) (memaddrs s) (be s) p) as [byte|] eqn:Read.
- assert (B:prefix_byte s p (w2w byte)) by (exists byte;auto).
destruct (prefix_classifies (w2w byte)) as [(len & Short)|(width & Long)].
+ exists (ShortItem (w2w byte)),len;split;[split;assumption|split;[exact (checked_short_body entry _ _ C (prefix_load entry p _ P B) Short _ _ E)|cbn [header_bytes];unfold fits_item in Fit;lia]].
+ destruct (observe_long_header_body entry p (w2w byte) width C P B Long _ _ E) as (bs & Size & Bytes & tag & H).
exists (LongItem (w2w byte) width bs),(long_total width bs);split.
* repeat split;try assumption;exact (length_bytes_data entry s _ _ _ eq_refl eq_refl eq_refl Bytes).
* split;[do 3 eexists;split;[exact H|reflexivity]|].
rewrite H in V;injection V as <- <- <-;unfold fits_item in Fit;cbn [header_bytes];rewrite Size;rewrite (long_header_size _ _ Long) in Fit;lia.
- exfalso;refine (header_needs_prefix entry C _ _ _ E).
cbn [eval];rewrite P;cbn [ValWord];change (mem_load_byte (memory s) (memaddrs s) (be s) p) with (mem_load_byte (memory entry) (memaddrs entry) (be entry) p) in Read;rewrite Read;reflexivity.
Qed.
Local Abbreviation h := (strlit "h").
Theorem observed_checked_item {F} (s u:state 64 F) addr rem pc ls sh value :
Qz17.mapped s ->
lookup_code guest_table (strlit "rlp_item_total") [ValWord addr;ValWord rem]=Some(pc,(ls,sh)) ->
evaluate(pc,set_locals ls s)=(Some(panSem.Return value),u) -> exists e len, observes_encoding s addr e len /\ header_bytes e<=w2n rem /\ value=ValWord len.
Proof.
intros M L E;pose proof (proj1 M) as C. unfold lookup_code in L;rewrite total_lookup in L.
destruct (_ && _)%bool;[injection L as <- <- <-|discriminate L].
set (entry:=set_locals _ s) in E.
assert (args:extra.OPT_MMAP (eval entry) [Var Local (strlit "p");Var Local (strlit "len")]=Some[ValWord addr;ValWord rem]).
{ cbn [eval extra.OPT_MMAP]. unfold entry;cbn [set_locals locals].
change (extra.OPT_MMAP (eval (set_locals (FEMPTY |+ (strlit "p",ValWord addr) |+ (strlit "len",ValWord rem)) s)) [Var Local (strlit "p");Var Local (strlit "len")]=Some[ValWord addr;ValWord rem]).
cbn [eval extra.OPT_MMAP set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity. }
change (evaluate (DecCall h (Comb[One;One;One]) (strlit "rlp_item_header")
[Var Local (strlit "p");Var Local (strlit "len")] total_tail,entry)=(Some(panSem.Return value),u)) in E.
rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite args in E.
change (code entry) with (code s) in E;rewrite C in E.
destruct (lookup_code _ _ _) as [[q [lc rt]]|] eqn:L;[|discriminate E].
destruct (clock entry=?0);[discriminate E|]. rewrite fix_clock_evaluate in E.
destruct (evaluate(q,set_locals lc (dec_clock entry))) as [[res|] z] eqn:run;[destruct res|discriminate E];[discriminate E|discriminate E|discriminate E|discriminate E| |discriminate E|discriminate E].
match type of run with context [panSem.Return ?v] =>
destruct (header_observation (dec_clock entry) z addr rem q lc rt v M L run) as (enc & len & Seen & (hsize & payload & flag & -> & price) & Bound) end.
destruct (_ && _)%bool;[|discriminate E].
match type of E with context [evaluate(total_tail,?t)]=>set (st:=t) in *;destruct (evaluate(total_tail,st)) as [r tail_end] eqn:tail end.
injection E as -> _. assert (H:FLOOKUP (locals st) h=Some(header_value hsize payload flag)).
{ unfold st;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity. }
exists enc,len;split;[|split;[exact Bound|rewrite <-price;exact (total_tail_returns _ _ _ _ _ _ H tail)]].
destruct enc as [b|b width bs];[exact Seen|].
destruct Seen as (Byte & Width & Size & Bytes & ->);repeat split;try assumption;exact (length_bytes_data (dec_clock entry) s _ _ _ eq_refl eq_refl eq_refl Bytes).
Qed.
End Qz6e.

Module Qz6f.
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
Import Qz5c Qz5e Qz62 Qz46 Qz4c Qz4d Qz61 Qz60.
Import Qz42 Qz64.
Import option.
Import Qz65 Qz51 Qz52.
Import Qz44 Qz66 Qz6c Qz6b Qz6e.
Definition ordinary_exit (r:option (result 64)) :=
match r with Some panSem.Break|Some panSem.Continue|Some(panSem.Return _)=>False|_=>True end.
Fixpoint ordinary_code (p:prog 64) :=
match p with Seq l r=>ordinary_code l && ordinary_code r
| DecCall _ _ _ _ body=>ordinary_code body
| Assign _ _ _ | Store _ _=>true | _=>false end.
Lemma ordinary_code_sound {F} p : ordinary_code p=true -> forall (s t:state 64 F) r,
evaluate(p,s)=(r,t) -> ordinary_exit r.
Proof.
induction p;cbn [ordinary_code];intros Q st t r E;try discriminate Q;
rewrite evaluate_eqn in E;cbn [evaluate_body] in E.
- destruct (eval st e);[destruct (is_valid_value _ _ _ _)|];injection E as <- <-;exact Logic.I.
- destruct (eval st e) as [[[w]|fs|nm fs]|],(eval st e0);try solve [injection E as <- <-;exact Logic.I].
destruct (mem_stores _ _ _ _);injection E as <- <-;exact Logic.I.
- apply Bool.andb_true_iff in Q as [A B];rewrite fix_clock_evaluate in E.
destruct (evaluate(p1,st)) as [o u] eqn:L;destruct o;[injection E as <- <-;exact (IHp1 A _ _ _ L)|exact (IHp2 B _ _ _ E)].
- destruct (extra.OPT_MMAP _ _);[|injection E as <- <-;exact Logic.I];destruct (lookup_code _ _ _) as [[pc [ls sh]]|];[|injection E as <- <-;exact Logic.I].
destruct (clock st=?0);[injection E as <- <-;exact Logic.I|];rewrite fix_clock_evaluate in E.
destruct (evaluate(pc,_)) as [[out|] u];[destruct out|];try solve [injection E as <- <-;exact Logic.I].
destruct (_ && _)%bool;[|injection E as <- <-;exact Logic.I];destruct (evaluate(p,_)) as [o z] eqn:B;injection E as <- <-;exact (IHp Q _ _ _ B).

Qed.
Definition slices_loop := While (Cmp Lower (Var Local (strlit "i")) (Var Local (strlit "count"))) slice_iteration.
Inductive item_layout {F} (original:state 64 F) (p:word 64) (size:N) : N -> nat -> Prop :=
| layout_end : item_layout original p size size O
| layout_item off len enc n :
observes_encoding original (p+n2w off)%w enc len -> off+header_bytes enc<=size ->
0<w2n len -> off+w2n len<=size ->
item_layout original p size (off+w2n len) n -> item_layout original p size off (Datatypes.S n).

Lemma reads_encoding {F} (s:state 64 F) addr enc len :
code s=guest_table -> observes_encoding s addr enc len -> reads_total s addr len.
Proof. intros C;destruct enc as [b|b width bs].
- intros [B Short];exact (Qz69.reads_short_total _ _ _ _ B Short).
- intros (B & Width & Size & Bytes & ->);exact (reads_long_total _ _ _ _ _ C B Width Size Bytes).
Qed.
Lemma descriptor_memory {F} (original s t:state 64 F) arr i hi :
unchanged_below original s hi -> hi<=w2n arr -> w2n arr+(i+1)*16<=dimword 64 ->
evaluate(slice_iteration,s)=(None,t) ->
(forall a,a<>slice_address arr (n2w i) -> a<>(slice_address arr (n2w i)+n2w 8)%w -> memory t a=memory s a) ->
unchanged_below original t hi.
Proof.
intros (D & B & Memory) Sep Space E Other;destruct (evaluate_invariants _ _ _ _ E) as (D' & _ & B' & _).
split;[congruence|split;[congruence|]];intros a Below.
assert (Slot:w2n (slice_address arr (n2w i))=w2n arr+i*16).
{ rewrite (proj1 (descriptor_offset arr i 8));unfold word_add;rewrite !w2n_n2w;rewrite (N.mod_small (i*16) (dimword 64)) by lia;rewrite N.mod_small by lia;reflexivity. }
assert (Size:w2n (slice_address arr (n2w i)+n2w 8)%w=w2n arr+i*16+8).
{ rewrite (proj2 (descriptor_offset arr i 8));unfold word_add;rewrite !w2n_n2w;rewrite (N.mod_small (i*16+8) (dimword 64)) by lia;rewrite N.mod_small by lia;lia. }
rewrite Other;[apply Memory,Below|intro Eq;subst a;lia|intro Eq;subst a;lia].
Qed.
Theorem descriptor_loop_layout {F} (original:state 64 F) p size off n :
item_layout original p size off n ->
forall (s:state 64 F) arr i count lo hi,
code s=guest_table -> unchanged_below original s hi -> bounded_descriptors s arr i lo hi ->
lo<=w2n p -> w2n p+size<=hi -> hi<dimword 64 -> hi<=w2n arr ->
w2n arr+count*16<=dimword 64 -> i+N.of_nat n=count ->
has_word s (strlit "arr") arr -> has_word s (strlit "p") p ->
has_word s (strlit "i") (n2w i) -> has_word s (strlit "off") (n2w off) -> has_word s (strlit "count") (n2w count) ->
checks s slices_loop (fun t=>bounded_descriptors t arr count lo hi /\ unchanged_below original t hi /\ globals t=globals s) (fun _=>False).
Proof.
intro Trace;induction Trace as [|off len enc n Seen Head Pos Fit Tail IH];intros s arr i count lo hi C Mem Prev Base End Cap Sep Space Count A P I O N r t E;
unfold slices_loop in E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E;
assert (G:eval s (Cmp Lower (Var Local (strlit "i")) (Var Local (strlit "count")))=Some(ValWord(if i <? count then n2w 1 else n2w 0))) by
(cbn [eval];rewrite I,N;cbn [ValWord word_cmp];rewrite word_lo_w2n,!w2n_n2w,!N.mod_small by (cbn in Count;lia);reflexivity);
rewrite G in E.
- cbn in Count;assert (Eq:i=count) by lia;rewrite <-Eq in E;rewrite <-Eq;rewrite N.ltb_irrefl in E;injection E as <- <-;auto.
- rewrite Nat2N.inj_succ in Count;assert (D:(i <? count)=true) by (apply N.ltb_lt;lia).
rewrite D in E;destruct (clock s=?0);[injection E as <- <-;exact Logic.I|];rewrite fix_clock_evaluate in E.
destruct (evaluate(slice_iteration,dec_clock s)) as [out u] eqn:Step.
pose proof (ordinary_code_sound slice_iteration eq_refl _ _ _ Step) as Ordinary.
destruct out as [res|];[destruct res;try contradiction;injection E as <- <-;exact Logic.I|].
assert (Off:w2n(n2w off:word 64)=off) by (rewrite w2n_n2w,N.mod_small;lia).
assert (Addr:w2n(p+n2w off)%w=w2n p+off) by (unfold word_add;rewrite w2n_n2w,Off,N.mod_small by lia;reflexivity).
assert (Ready:reads_total (dec_clock s) (p+n2w off)%w len) by
(apply (reads_encoding (dec_clock s) _ enc _ C);apply (encoding_below original (dec_clock s) hi (p+n2w off)%w enc len Mem Cap ltac:(lia) Seen)).
destruct (slice_iteration_effect (dec_clock s) u arr i p (n2w off) len lo hi C Ready Prev ltac:(lia) Cap Base Pos ltac:(lia) A I P O Step)
as (Next & O' & I' & Globals & Other).
assert (Keep:unchanged_below original u hi) by (apply (descriptor_memory original (dec_clock s) u arr i hi Mem Sep ltac:(lia) Step Other)).
rewrite word_add_n2w in I';replace len with (n2w(w2n len):word 64) in O' by apply n2w_w2n;rewrite word_add_n2w in O'.
assert (Stable:forall key,framed key slice_iteration=true -> FLOOKUP (locals u) key=FLOOKUP (locals s) key)
by (intros key Fm;exact (framed_sound key _ Fm _ _ _ Step Logic.I)).
assert (Au:has_word u (strlit "arr") arr) by (unfold has_word;rewrite Stable by reflexivity;exact A).
assert (Pu:has_word u (strlit "p") p) by (unfold has_word;rewrite Stable by reflexivity;exact P).
assert (Nu:has_word u (strlit "count") (n2w count)) by (unfold has_word;rewrite Stable by reflexivity;exact N).
pose proof (IH u arr (i+1) count lo hi (eq_trans (evaluate_code_invariant _ _ _ _ Step) C) Keep Next Base End Cap Sep Space ltac:(lia) Au Pu I' O' Nu _ _ E) as Done.
destruct r as [res|];[exact Done|];destruct Done as (Descriptors & Final & Gl);split;[exact Descriptors|split;[exact Final|exact (eq_trans Gl Globals)]].
Qed.
End Qz6f.

Module Qz70.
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
Import Qz5c Qz5e Qz62 Qz46 Qz4c Qz4d Qz61 Qz60.
Import Qz42 Qz64.
Import option.
Import Qz65 Qz51 Qz52.
Import Qz44 Qz66 Qz6c Qz6b Qz6e.
Import Qz6f Qz41 Qz48 Qz47.
Import SourceSemantics Parameters.
Import Qz4e Qz4d Qz4c Qz49 Qz5f Qz4a.
Lemma stores_above (ws:list (word_lab 64)) addr m m' floor :
floor<=w2n addr -> mem_stores addr ws ordinaryDomain m=Some m' ->
forall a,w2n a<floor -> m' a=m a.
Proof.
revert addr m;induction ws as [|v ws IH];intros addr m Low E a Below;cbn [mem_stores] in E.
- injection E as <-;reflexivity.
- unfold mem_store in E;destruct (classical_dec (pred_set.IN addr ordinaryDomain)) as [inside|];[|discriminate].
destruct (ordinary_cell _ inside) as [_ room];change (w2n addr+8<=33806089704) in room.
assert (Next:floor<=w2n(addr+byte.bytes_in_word)%w).
{ unfold word_add;rewrite w2n_n2w;change (w2n (byte.bytes_in_word:word 64)) with 8;rewrite N.mod_small;[lia|change (w2n addr+8<18446744073709551616);lia]. }
rewrite (IH _ _ Next E a Below),combin.APPLY_UPDATE_THM;destruct (decide _) as [->|];[lia|reflexivity].
Qed.
Lemma store_above {F} (s t:state 64 F) e value addr floor :
mapped s -> eval s e=Some(ValWord addr) -> floor<=w2n addr ->
evaluate(Store e value,s)=(None,t) -> forall a,w2n a<floor -> memory t a=memory s a.
Proof.
intros M A Low E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite A in E;destruct (eval s value);[|discriminate].
cbn [ValWord] in E;rewrite (proj2 M) in E.
destruct (mem_stores _ _ _ _) as [mem|] eqn:W;[injection E as <-|discriminate];exact (stores_above _ _ _ _ _ Low W).
Qed.
Lemma save_frame_above {F} (s t:state 64 F) q floor :
mapped s -> has_word s (strlit "rec") q -> floor<=w2n q -> w2n q+24<=dimword 64 ->
evaluate(save_frame,s)=(None,t) ->
globals t=globals s /\ forall a,w2n a<floor -> memory t a=memory s a.
Proof.
intros M Q Low Room B.
destruct (seq_done _ _ _ _ B) as (s1 & W0 & B1).
destruct (seq_done _ _ _ _ B1) as (s2 & W8 & B2).
destruct (seq_done _ _ _ _ B2) as (s3 & W16 & B3).
destruct (seq_done _ _ _ _ B3) as (s4 & Top & B4).
destruct (seq_done _ _ _ _ B4) as (s5 & Pos & End).
destruct (store_keeps_bindings _ _ _ _ W0) as [L1 G1];destruct (store_keeps_bindings _ _ _ _ W8) as [L2 G2];destruct (store_keeps_bindings _ _ _ _ W16) as [L3 G3].
assert (Q1:has_word s1 (strlit "rec") q) by (unfold has_word;rewrite L1;exact Q).
assert (Q2:has_word s2 (strlit "rec") q) by (unfold has_word;rewrite L2;exact Q1).
pose proof (store_above _ _ (Var Local (strlit "rec")) _ q floor M Q Low W0) as M0.
pose proof (mapped_preserved _ _ _ _ W0 M) as M1.
pose proof (store_above _ _ _ _ _ floor M1 (increment_eval _ _ _ (n2w 8) Q1) ltac:(rewrite frame_slot_offset by lia;lia) W8) as M8.
pose proof (store_above _ _ _ _ _ floor (mapped_preserved _ _ _ _ W8 M1) (increment_eval _ _ _ (n2w 16) Q2) ltac:(rewrite frame_slot_offset by lia;lia) W16) as M16.
destruct (assignment_state _ _ _ _ Top) as (? & _ & ->);destruct (assignment_state _ _ _ _ Pos) as (? & _ & ->);destruct (assignment_state _ _ _ _ End) as (? & _ & ->).
cbn [set_var set_locals globals memory];split;[congruence|intros a Below;rewrite M16,M8,M0 by assumption;reflexivity].
Qed.

Definition validator_arena {F} hp fp ceiling (s:state 64 F) :=
exists sp,arena_pointers s hp fp sp /\ ordered_arenas hp fp sp /\ w2n sp<=ceiling.
Local Opaque guest_table evaluate.
Theorem push_scratch_footprint {F} (s t:state 64 F) hp fp ceiling :
mapped s -> validator_arena hp fp ceiling s ->
evaluate(allocate_and_save,s)=(None,t) ->
validator_arena hp fp ceiling t /\ unchanged_below s t (w2n fp).
Proof.
intros M (sp & Ptrs & Order & Ceiling) E;destruct Ptrs as (H & Fp & Sp).
pose proof (evaluate_invariants _ _ _ _ E) as (Dom & _ & Be & _).
destruct (normal_bind _ _ _ _ _ _ _ E) as (vs & b & ls & sh & ret & z & u & Args & Look & B & U & ->).
change (Some [ValWord (n2w 24)]=Some vs) in Args;injection Args as <-.
rewrite (proj1 M) in Look;unfold lookup_code in Look;rewrite scratch_lookup in Look.
destruct (_ && _)%bool;[injection Look as <- <- <-|discriminate Look].
match type of B with evaluate(_,?st)=_=>set (entry:=st) in B end.
assert (Narg:has_word entry (strlit "n") (n2w 24)).
{ change (FLOOKUP (FEMPTY |+ (strlit "n",ValWord(n2w 24:word 64))) (strlit "n")=Some(ValWord(n2w 24:word 64)));rewrite FLOOKUP_UPDATE;reflexivity. }
destruct (scratch_sized_return _ entry z ret (proj1 M) Narg B) as (old & low & Old & Lower & Above & Room & -> & Mem & Globals).
change (globals entry) with (globals s) in *;rewrite Sp in Old;injection Old as <-;rewrite Fp in Lower;injection Lower as <-.
assert (Ord:w2n fp<=w2n sp) by (unfold ordered_arenas in Order;tauto).
specialize (Room Ord);change (w2n(n2w 24:word 64)) with 24 in Room.
set (q:=scratch_base (n2w 24) sp) in *.
match type of U with evaluate(_,?st)=_=>set (start:=st) in U end.
assert (Q:has_word start (strlit "rec") q) by (unfold start,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct (save_frame_above start u q (w2n fp) (mapped_preserved _ _ _ _ B M) Q Above ltac:(pose proof (w2n_lt sp);lia) U) as (G & NoWrite).
split.
- exists q;split.
+ unfold arena_pointers;change (globals (leave_local _ _ _)) with (globals u);rewrite G;change (globals start) with (globals z);rewrite Globals,!FLOOKUP_UPDATE;auto.
+ split;[|lia];unfold ordered_arenas in *;destruct Order as (lo & cap & floor & ord & endsp & Ah & Af & As0);repeat split;try assumption;try lia.
unfold q,scratch_base;change (n2w 0-n2w 8:word 64)%w with ((UINT_MAXw:word 64) << 3)%w;rewrite <-align_bitwise_and;apply aligned_align.
- split;[exact Dom|split;[exact Be|]];intros a Below;change (memory u a=memory s a);rewrite NoWrite by assumption;change (memory z a=memory s a);rewrite Mem;reflexivity.
Qed.
End Qz70.

Module Qz71.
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
Import Qz5c Qz5e Qz62 Qz46 Qz4c Qz4d Qz61 Qz60.
Import Qz42 Qz64.
Import option.
Import Qz65 Qz51 Qz52.
Import Qz44 Qz66 Qz6c Qz6b Qz6e.
Import Qz6f Qz41 Qz48 Qz47.
Import SourceSemantics Parameters.
Import Qz4e Qz4d Qz4c Qz49 Qz5f Qz4a.
Import Qz70 Qz52 Qz51 Qz39.
Definition region {F} (orig s:state 64 F) hp fp ceiling :=
mapped s /\ validator_arena hp fp ceiling s /\ unchanged_below orig s (w2n fp).
Definition successful (r:option(result 64)) :=
match r with None|Some panSem.Continue|Some panSem.Break|Some(panSem.Return _)=>True|_=>False end.
Definition within_region {F} (p:prog 64) := forall (orig s t:state 64 F) hp fp ceiling r,
region orig s hp fp ceiling -> evaluate(p,s)=(r,t) -> successful r -> region orig t hp fp ceiling.
Lemma region_same {F} (orig s t:state 64 F) hp fp ceiling :
region orig s hp fp ceiling -> memaddrs t=memaddrs s -> be t=be s -> code t=code s ->
memory t=memory s -> globals t=globals s -> region orig t hp fp ceiling.
Proof.
intros ([C D] & (sp & Ptr & Ord & Cap) & Dom & Be & Mem) D' Be' C' M G.
unfold region,validator_arena,unchanged_below,mapped;split;[split;congruence|split].
- exists sp;unfold arena_pointers in *;rewrite G;auto.
- repeat split;try congruence;intros a A;rewrite M;apply Mem,A.
Qed.
Lemma region_chain {F} (s u t:state 64 F) floor :
unchanged_below s u floor -> unchanged_below u t floor -> unchanged_below s t floor.
Proof. intros (D & B & M) (D' & B' & M');split;[congruence|split;[congruence|intros a A;rewrite M',M by assumption;reflexivity]]. Qed.
Lemma region_read {F} p : @preserves_data F p -> @within_region F p.
Proof.
intros Read orig s t hp fp cap r Pre E _;pose proof (Read _ _ _ (proj1 (proj1 Pre)) E) as MG;unfold memory_globals in MG;injection MG as M G.
destruct (evaluate_invariants _ _ _ _ E) as (D & _ & B & _);eapply region_same;[exact Pre|exact D|exact B|exact (evaluate_code_invariant _ _ _ _ E)|exact M|exact G].
Qed.
Lemma region_push {F} : @within_region F allocate_and_save.
Proof.
intros orig s t hp fp cap r (M & Arena & Keep) E ok;destruct r as [res|].
- destruct res;try contradiction;pose proof (ordinary_code_sound allocate_and_save eq_refl _ _ _ E);contradiction.
- destruct (push_scratch_footprint _ _ _ _ _ M Arena E) as (A & W);split;[exact (mapped_preserved _ _ _ _ E M)|split;[exact A|exact (region_chain _ _ _ _ Keep W)]].
Qed.
Lemma region_seq {F} p q : @within_region F p -> @within_region F q -> @within_region F (Seq p q).
Proof.
intros P Q orig s t hp fp cap r Pre E ok;rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite fix_clock_evaluate in E.
destruct (evaluate(p,s)) as [o u] eqn:A;destruct o;[injection E as <- <-;exact (P _ _ _ _ _ _ _ Pre A ok)|exact (Q _ _ _ _ _ _ _ (P _ _ _ _ _ _ _ Pre A Logic.I) E ok)].
Qed.
Lemma region_if {F} g p q : @within_region F p -> @within_region F q -> @within_region F (If g p q).
Proof.
intros P Q orig s t hp fp cap r Pre E ok;rewrite evaluate_eqn in E;cbn [evaluate_body] in E.
destruct (eval s g) as [[[w]|fs|n fs]|];try solve [injection E as <- <-;contradiction];destruct (negb _);[eapply P|eapply Q];eassumption.
Qed.
Lemma region_dec {F} key shape e p : @within_region F p -> @within_region F (Dec key shape e p).
Proof.
intros P orig s t hp fp cap r Pre E ok;rewrite evaluate_eqn in E;cbn [evaluate_body] in E.
destruct (eval s e) as [v|];[|injection E as <- <-;contradiction];destruct (bool_decide _);[|injection E as <- <-;contradiction].
destruct (evaluate(p,_)) as [o u] eqn:A;injection E as <- <-.
match type of A with evaluate(_,?st)=_=>exact (P orig st u hp fp cap o Pre A ok) end.
Qed.
Lemma region_bind_read {F} key shape fn args p :
@preserves_call F fn -> @within_region F p -> @within_region F (DecCall key shape fn args p).
Proof.
intros Read P orig s t hp fp cap r Pre E ok;rewrite evaluate_eqn in E;cbn [evaluate_body] in E.
destruct (extra.OPT_MMAP _ _) as [vs|];[|injection E as <- <-;contradiction].
rewrite (proj1 (proj1 Pre)) in E;destruct (lookup_code _ _ _) as [[pc [ls rt]]|] eqn:L;[|injection E as <- <-;contradiction].
destruct (clock s=?0);[injection E as <- <-;contradiction|];rewrite fix_clock_evaluate in E.
destruct (evaluate(pc,_)) as [[res|] z] eqn:B;[destruct res|];try solve [injection E as <- <-;contradiction].
destruct (_ && _)%bool;[|injection E as <- <-;contradiction];destruct (evaluate(p,_)) as [o u] eqn:A;injection E as <- <-.
pose proof (region_read pc (Read _ _ _ _ L) orig (set_locals ls (dec_clock s)) z hp fp cap _ Pre B Logic.I) as Post.
match type of A with evaluate(_,?st)=_=>exact (P orig st u hp fp cap o Post A ok) end.
Qed.
Lemma region_while {F} g p : @within_region F p -> @within_region F (While g p).
Proof.
intros P orig s;remember (clock s) as fuel;revert s Heqfuel;induction fuel as [fuel IH] using (well_founded_induction N.lt_wf_0).
intros s -> t hp fp cap r Pre E ok;rewrite evaluate_eqn in E;cbn [evaluate_body] in E.
destruct (eval s g) as [[[w]|fs|n fs]|];try solve [injection E as <- <-;contradiction].
destruct (negb _);[|injection E as <- <-;exact Pre].
destruct (clock s=?0) eqn:Z;[injection E as <- <-;contradiction|apply N.eqb_neq in Z];rewrite fix_clock_evaluate in E.
destruct (evaluate(p,dec_clock s)) as [o u] eqn:A;pose proof (evaluate_clock _ _ _ _ A) as spent;cbn [clock dec_clock set_clock] in spent.
destruct o as [res|];[destruct res|];try solve [injection E as <- <-;contradiction].
all: first [injection E as <- <-;exact (P orig (dec_clock s) u hp fp cap _ Pre A Logic.I)|apply (IH (clock u) ltac:(lia) u eq_refl t hp fp cap r (P orig (dec_clock s) u hp fp cap _ Pre A Logic.I) E ok)].
Qed.
Ltac validator_effect :=
first [exact region_push|apply region_read;apply (read_only_sound _ no_reads_sound);reflexivity|
apply region_dec;validator_effect|apply region_seq;validator_effect|apply region_if;validator_effect|
apply region_bind_read;[exact rlp_header_preserves_memory_and_globals|validator_effect]|
apply region_while;validator_effect].
Theorem validator_body_region {F} : @within_region F (function_body guestFn__rlp_validate_items_body).
Proof. unfold function_body;cbn [guestFn__rlp_validate_items_body body];validator_effect. Qed.
End Qz71.

Module Qz72.
Import Base Classical.
Import words.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Qz5 Qz17 Qz5f Qz71.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Definition arena_effect {F} p := forall (s t:state 64 F) r,mapped s -> guest_arenas s ->
evaluate(p,s)=(r,t) -> successful r -> guest_arenas t.
Definition arena_call_effect {F} f := forall (vs:list (panSem.v 64)) p ls sh,lookup_code guest_table f vs=Some(p,(ls,sh)) ->
forall (s t:state 64 F) v,mapped s -> guest_arenas s -> evaluate(p,set_locals ls s)=(Some(panSem.Return v),t) -> guest_arenas t.
Definition arena_env {F} allow := forall f,allow f=true -> @arena_call_effect F f.
Import finite_map.
Import string.

Definition safe_destination (k:varkind) (key:varname) :=
match k with Local=>true | Global=>bool_decide
(key<>strlit "heap_ptr" /\ key<>strlit "frame_mem_ptr" /\ key<>strlit "scratch_ptr") end.

Lemma write_safe_destination {F} k key v (s:state 64 F) :
safe_destination k key=true -> guest_arenas s -> guest_arenas (set_kvar k key v s).
Proof.
destruct k;[intros _ A;exact A|].
intros H (hp & fp & sp & (Hp & Fp & Sp) & O);apply bool_decide_spec in H.
exists hp,fp,sp;split;[|exact O];unfold arena_pointers;
cbn [set_kvar set_global set_globals globals];rewrite !FLOOKUP_UPDATE;
repeat split;repeat destruct (decide _);intuition congruence.
Qed.

Definition inert_primitive (p:prog 64) := match p with Assign k key _|ShMemLoad _ k key _=>safe_destination k key
|panLang.Skip|panLang.Primitive _ _ _|panLang.Store _ _|panLang.Store32 _ _|panLang.StoreByte _ _|
panLang.Return _|Raise _ _|panLang.Break|panLang.Continue|panLang.ExtCall _ _ _ _ _=>true|_=>false end.
Fixpoint arena_check (allow:mlstring->bool) (p:prog 64) := match p with
| Seq a b|If _ a b=>arena_check allow a && arena_check allow b
| Dec _ _ _ b|While _ b=>arena_check allow b
| DecCall _ _ f _ b=>allow f && arena_check allow b
| panLang.Call (Some(None,None)) f _|panLang.Call None f _=>allow f
| panLang.Call (Some(Some(k,key),None)) f _=>allow f && safe_destination k key
| _=>inert_primitive p end.
Lemma inert_arenas {F} p : inert_primitive p=true -> @arena_effect F p.
Proof.
destruct p;cbn [inert_primitive];try discriminate;
intros H s t r M A E Ok;rewrite evaluate_eqn in E;cbn [evaluate_body] in E;
unfold sh_mem_load in E;
repeat first [solve [injection E as <- <-;exact A]|
solve [injection E as <- <-;exact (write_safe_destination _ _ _ s H A)]|
match type of E with context [match ?x with _=>_ end]=>destruct x end].
Qed.

Lemma while_arenas {F} g b : @arena_effect F b -> @arena_effect F (While g b).
Proof.
intros P s;remember (clock s) as fuel eqn:K;revert s K;induction fuel as [fuel IH] using (well_founded_induction N.lt_wf_0).
intros s -> t r M A E Ok;rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite fix_clock_evaluate in E.
destruct (eval s g) as [[[w]| | ]|];try solve [injection E as <- <-;exact A].
destruct (bool_decide _);[injection E as <- <-;exact A|].
destruct (clock s=?0) eqn:Z;[injection E as <- <-;exact A|apply N.eqb_neq in Z].
destruct (evaluate(b,dec_clock s)) as [o u] eqn:B;pose proof (evaluate_clock _ _ _ _ B) as Le;cbn [dec_clock clock set_clock] in Le.
destruct o as [exit|];[destruct exit|];try solve [injection E as <- <-;eapply (P (dec_clock s) _ _ M A B);exact Ok || exact I];try solve [injection E as <- <-;contradiction].
all: exact (IH (clock u) ltac:(lia) u eq_refl t r (mapped_preserved _ _ _ _ B M) (P (dec_clock s) _ _ M A B I) E Ok).
Qed.

Lemma arena_check_sound {F} allow : @arena_env F allow -> forall p,arena_check allow p=true -> @arena_effect F p.
Proof.
intros Env p;induction p;cbn [arena_check];try apply inert_arenas;try apply IHp;try (intros Check;apply while_arenas,IHp,Check).
all: intros Check st t r M A E Ok;rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite ?fix_clock_evaluate in E.
- destruct (eval st e);[|injection E as <- <-;exact A];destruct (bool_decide _);[|injection E as <- <-;exact A].
destruct (evaluate(p,_)) as [o u] eqn:B;injection E as <- <-;match type of B with evaluate(_,?u0)=_=>exact (IHp Check u0 _ _ M A B Ok) end.
- apply Bool.andb_true_iff in Check as [CL CR];destruct (evaluate(p1,st)) as [[r1|] u] eqn:B;[injection E as <- <-;exact (IHp1 CL _ _ _ M A B Ok)|].
exact (IHp2 CR _ _ _ (mapped_preserved _ _ _ _ B M) (IHp1 CL _ _ _ M A B I) E Ok).
- apply Bool.andb_true_iff in Check as [CL CR];destruct (eval st e) as [[[w]| | ]|];try solve [injection E as <- <-;exact A].
destruct (negb _);[exact (IHp1 CL _ _ _ M A E Ok)|exact (IHp2 CR _ _ _ M A E Ok)].
- destruct (extra.OPT_MMAP _ _);[|injection E as <- <-;exact A];rewrite (proj1 M) in E;destruct (lookup_code _ _ _) as [[pc [ls sh]]|] eqn:L;[|injection E as <- <-;exact A].
destruct (clock st=?0);[injection E as <- <-;exact A|];rewrite fix_clock_evaluate in E.
destruct o as [[[[kind key]|] [handler|]]|];try destruct handler as [tag [slot handler]];cbn [inert_primitive] in Check;try discriminate Check.
all: try apply Bool.andb_true_iff in Check as [Check Safe].
all: destruct (evaluate(pc,_)) as [[exit|] u] eqn:B;[destruct exit|];try solve [injection E as <- <-;contradiction].
all: pose proof (Env _ Check _ _ _ _ L (dec_clock st) u _ M A B) as Post;destruct (negb _);try destruct (is_valid_value _ _ _ _);injection E as <- <-;first [exact Post|exact (write_safe_destination _ _ _ (set_locals (locals st) u) Safe Post)].
- apply Bool.andb_true_iff in Check as [C1 C2];destruct (extra.OPT_MMAP _ _);[|injection E as <- <-;exact A].
rewrite (proj1 M) in E;destruct (lookup_code _ _ _) as [[pc [ls sh]]|] eqn:L;[|injection E as <- <-;exact A].
destruct (clock st=?0);[injection E as <- <-;exact A|];rewrite fix_clock_evaluate in E.
destruct (evaluate(pc,_)) as [[exit|] u] eqn:B;[destruct exit|];try solve [injection E as <- <-;contradiction].
destruct (_ && _)%bool;[|injection E as <- <-;contradiction];destruct (evaluate(p,_)) as [o z] eqn:Tail;injection E as <- <-.
match type of Tail with evaluate(_,?tail_state)=_=>exact (IHp C2 tail_state _ _ (mapped_preserved _ _ _ _ B M) (Env _ C1 _ _ _ _ L (dec_clock st) _ _ M A B) Tail Ok) end.
Qed.

Import finite_map.
Import string.
Definition add_arena_routine (allow:mlstring->bool) f :=
match FLOOKUP guest_table f with
| Some (_,(p,_))=>if arena_check allow p then fun name=>if decide (name=f) then true else allow name else allow
| None=>allow end.
Lemma extend_arena_env {F} allow f : @arena_env F allow -> @arena_env F (add_arena_routine allow f).
Proof.
intros Env;unfold add_arena_routine;destruct (FLOOKUP guest_table f) as [[args [body sh]]|] eqn:Decl;[|exact Env].
destruct (arena_check allow body) eqn:Check;[|exact Env].
intros name;destruct (decide (name=f)) as [->|];[|apply Env].
intros _ vs p ls rt L s t v M A Run;unfold lookup_code in L;rewrite Decl in L;destruct (_ && _)%bool;[injection L as <- <- <-|discriminate L].
match type of Run with evaluate(_,?st)=_=>exact (arena_check_sound allow Env body Check st t _ M A Run I) end.
Qed.
Lemma fold_property {A B:Type} (step:A->B->A) (P:A->Prop) (keep:forall a b,P a -> P (step a b)) xs :
forall a,P a -> P (fold_left step xs a).
Proof. induction xs as [|x xs IH];intros a H;[exact H|exact (IH (step a x) (keep a x H))]. Qed.
Definition fold_arena_env {F} := fold_property add_arena_routine (@arena_env F) (@extend_arena_env F).
End Qz72.

Module Qz73.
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
Import Qz3 Qz5 Qz1 Qza Qz19 Qz17 Qz25 Qz26 Qz1b Qz7 Qz9 Qz4 Qz18.
Import asm.
Import panLang.
Open Scope N_scope.

Definition sha_block := function_body guestFn_sha256_block.
Lemma sha_block_entry : FLOOKUP guest_table (strlit "sha256_block") =
Some ([(strlit "stp",One);(strlit "blk",One)],(sha_block,One)).
Proof. vm_compute;reflexivity. Qed.
Local Opaque guest_table evaluate.
Definition first_address := Op Add [Var Local (strlit "blk");panLang.Const (n2w 0)] : exp 64.
Lemma missing_shift {F} (s:state 64 F) k a b : eval s a=None -> eval s (panLang.Shift k a b)=None.
Proof. intro E;cbn [eval];rewrite E;reflexivity. Qed.
Lemma sha_block_reads {F} (s t:state 64 F) w value :
memaddrs s=ordinaryDomain -> has_word s (strlit "blk") w ->
evaluate(sha_block,s)=(Some(panSem.Return value),t) -> writable_base w.
Proof.
intros D W E;destruct (Classical_Prop.classic (writable_base w)) as [H|bad];[exact H|exfalso].
assert (Addr:eval s first_address=Some(ValWord w)).
{ cbn [first_address eval extra.OPT_MMAP];rewrite W;
change (Some(ValWord(w+(n2w 0+n2w 0))%w)=Some(ValWord w));rewrite !(proj1 WORD_ADD_0);reflexivity. }
pose proof (out_of_range_load true s first_address w D Addr bad) as No.
change (eval s (LoadByte first_address)=None) in No.
assert (ShiftFail:eval s (panLang.Shift ast.Lsl (LoadByte first_address) (panLang.Const (n2w 24)))=None)
by (apply missing_shift,No).
unfold sha_block,function_body in E;cbn [guestFn_sha256_block body] in E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E.
match type of E with context [eval s (Op ?op ?args)] =>
assert (Failed:eval s (Op op args)=None) by
(eapply failed_operand;[left;reflexivity|exact ShiftFail]);rewrite Failed in E;discriminate E end.
Qed.

Lemma sha_call_reads {F} (s t:state 64 F) stp addr w : mapped s -> eval s addr=Some(ValWord w) ->
evaluate(discard "sha256_block" [stp;addr],s)=(None,t) -> writable_base w.
Proof.
intros M V E;unfold discard in E;rewrite evaluate_eqn in E;cbn [evaluate_body extra.OPT_MMAP] in E.
rewrite V in E;destruct (eval s stp);try discriminate E;cbn [option.OPTION_BIND] in E.
unfold lookup_code in E;rewrite (proj1 M),sha_block_entry in E;destruct (_ && _)%bool;[|discriminate E].
destruct (clock s=?0);[discriminate|];rewrite fix_clock_evaluate in E.
match type of E with context [evaluate(sha_block,?entry)] =>
destruct (evaluate(sha_block,entry)) as [[exit|] u] eqn:B;[destruct exit|];try discriminate E;
exact (sha_block_reads entry u w _ (proj2 M) eq_refl B) end.
Qed.
End Qz73.

Module Qz74.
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
Import Qz3 Qz5 Qz1 Qza Qz19 Qz17 Qz25 Qz26 Qz1b Qz7 Qz9 Qz4 Qz18.
Import asm.
Import panLang.
Open Scope N_scope.

Import Qz73 Qz32 Qz1f Qz20 Qz23 Qz34 Qz30 Qz72.

Import Qz3c Qz0 Qz22 Qz14.

Definition indexed_byte_address name := Op Add [local_arg name;local_arg "i"].
Definition byte_rank {F} name (s:state 64 F) := match eval s (indexed_byte_address name) with
| Some(Val(Word w))=>heapEnd-w2n w | _=>0 end.
Definition reads_indexed_byte {F} name p := forall (s t:state 64 F) r, evaluate(p,s)=(r,t) ->
(r=None \/ r=Some panSem.Continue) -> exists v,eval s (LoadByte (indexed_byte_address name))=Some v.


Lemma key_step_progress {F} name p stride (s t:state 64 F) r :
@reads_indexed_byte F name p -> counter_effect (strlit "i") p=Some stride ->
counter_effect (strlit name) p=Some 0 -> 0<stride<=4 ->
mapped s -> evaluate(p,s)=(r,t) -> (r=None \/ r=Some panSem.Continue) -> r=None /\ byte_rank name t<byte_rank name s.
Proof.
intros Start Inc Keep Small M Run Active.
destruct (Start s t r Run Active) as [v V].
unfold indexed_byte_address,local_arg in V;cbn [eval extra.OPT_MMAP] in V.
destruct (FLOOKUP (locals s) (strlit name)) as [[[base]|xs|nm xs]|] eqn:B,
(FLOOKUP (locals s) (strlit "i")) as [[[idx]|ys|nm' ys]|] eqn:I;try discriminate V.
pose proof (indexed_pointer s name base idx B I) as A.
assert (Valid:writable_base(base+idx)%w).
{ destruct (Classical_Prop.classic (writable_base(base+idx)%w)) as [ok|bad];[exact ok|].
pose proof (out_of_range_load true s (indexed_byte_address name) _ (proj2 M) A bad) as Fail.
cbn [load_kind indexed_byte_address local_arg eval extra.OPT_MMAP] in Fail;rewrite B,I in Fail;congruence. }
pose proof (counter_effect_sound _ _ _ Keep s base B) as K.
pose proof (counter_effect_sound _ _ _ Inc s idx I) as J.
rewrite Run in K,J;destruct Active as [->| ->];[split;[reflexivity|]|contradiction].
rewrite (proj1 WORD_ADD_0) in K.
unfold byte_rank,indexed_byte_address;rewrite A,(indexed_pointer _ _ _ _ K J),WORD_ADD_ASSOC;cbn [ValWord].
unfold writable_base in Valid;change heapEnd with 33806089704 in *.
assert (Stride:w2n(n2w stride:word 64)=stride) by (rewrite w2n_n2w,N.mod_small;[reflexivity|change (stride<18446744073709551616);lia]).
unfold word_add at 1;rewrite w2n_n2w,Stride,N.mod_small;[lia|change (w2n(base+idx)%w+stride<18446744073709551616);lia].
Qed.

Lemma key_byte_loop {F} name g p stride : @reads_indexed_byte F name p ->
counter_effect (strlit "i") p=Some stride -> counter_effect (strlit name) p=Some 0 ->
0<stride<=4 -> source_cost p=Some 0 ->
@terminating_budget F (While g p) (1+heapEnd).
Proof.
intros Head Inc Keep Small Cost s r t M E Ok.
set (inv:=fun (st:state 64 F) n=>mapped st /\ n=1+byte_rank name st).
assert (Bound:clock s<=1*(1+byte_rank name s)+clock t).
{ eapply (ranked_while g p inv 1);[|split;auto|exact E|exact Ok].
intros st n v ret u [T ->] guard nz pos Run Good;split.
- pose proof (source_cost_sound p 0 Cost (dec_clock st)) as Price;rewrite Run in Price;cbn [snd dec_clock clock set_clock] in Price;lia.
- destruct ret as [exit|];[destruct exit|];try lia.
+ destruct (key_step_progress name _ _ (dec_clock st) u _ Head Inc Keep Small T Run (or_intror eq_refl)) as [FalseEq _];discriminate FalseEq.
+ exists (1+byte_rank name u);split;[|split;[exact (mapped_preserved _ _ _ _ Run T)|reflexivity]].
pose proof (key_step_progress name _ _ (dec_clock st) u _ Head Inc Keep Small T Run (or_introl eq_refl)) as [_ Less];
change (byte_rank name (dec_clock st)) with (byte_rank name st) in Less;lia. }
assert (byte_rank name s<=heapEnd) by (unfold byte_rank;destruct (eval s (indexed_byte_address name)) as [[[w]| | ]|];lia);lia.
Qed.

Definition key_ticks := (1+heapEnd)+((1+heapEnd)+0).
End Qz74.

Module Qz75.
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
Import Qz3 Qz5 Qz1 Qza Qz19 Qz17 Qz25 Qz26 Qz1b Qz7 Qz9 Qz4 Qz18.
Import asm.
Import panLang.
Open Scope N_scope.

Import Qz73 Qz32 Qz1f Qz20 Qz23 Qz34 Qz30 Qz72.

Import Qz3c Qz0 Qz22 Qz14.

Import Qz74.
Definition compact_body := function_body guestFn_nibble_list_to_compact.
Definition compact_step := match compact_body with
| Dec _ _ _ (Dec _ _ _ (Seq _ (Dec _ _ _ (Seq (While _ p) _))))=>p | _=>panLang.Skip end.
Lemma compact_reads {F} : @reads_indexed_byte F "nibs" compact_step.
Proof.
intros s t r E Active;destruct (eval s (LoadByte (indexed_byte_address "nibs"))) as [v|] eqn:V;[eauto|].
unfold compact_step,compact_body,function_body in E;cbn [guestFn_nibble_list_to_compact body] in E.
rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite fix_clock_evaluate in E;
rewrite (evaluate_eqn (StoreByte _ _)) in E;cbn [evaluate_body] in E.
pose proof (missing_shift s ast.Lsl _ (Const(n2w 4)) V) as ShiftFail.
match type of E with context [eval s (Op Or ?args)] =>
assert (No:eval s (Op Or args)=None) by (eapply failed_operand;[left;reflexivity|exact ShiftFail]);rewrite No in E end.
match type of E with context [eval s ?dst]=>destruct (eval s dst) as [[[w]| | ]|] end;
destruct Active as [->| ->];discriminate E.
Qed.
Definition compact_ticks := 0+((1+heapEnd)+0).
Theorem compact_price {F} : @terminating_callee F (strlit "nibble_list_to_compact") compact_ticks.
Proof.
apply (term_checked_callee _ [(strlit "nibs",One);(strlit "n",One);(strlit "is_leaf",One);(strlit "dst",One)] compact_body One);
[vm_compute;reflexivity|].
unfold compact_body,function_body;cbn [guestFn_nibble_list_to_compact body].
apply term_decl,term_decl,term_seq;[apply terminating_of_mapped,mapped_from_guest,free_body;reflexivity|].
apply term_decl,term_seq;[apply (key_byte_loop "nibs" _ _ 2);[exact compact_reads|..];vm_compute;repeat split;discriminate || reflexivity|].
apply terminating_of_mapped,mapped_from_guest,free_body;reflexivity.
Qed.
End Qz75.

Module Qz76.
Import Base Classical.
Import string.
Import finite_map.
Import mlstring.
Open Scope N_scope.
Import panLang.
Import Qzb Qz20 Qz1f Qz23.
Fixpoint quote_with_loops m (cost:exp 64->prog 64->N) (p:prog 64) :=
match p with
| While g b=>Some(cost g b)
| Dec _ _ _ b=>quote_with_loops m cost b
| Seq a b=>both_cost N.add (quote_with_loops m cost a) (quote_with_loops m cost b)
| If _ a b=>both_cost N.max (quote_with_loops m cost a) (quote_with_loops m cost b)
| DecCall _ _ f _ b|panLang.Call (Some(_,Some(_,(_,b)))) f _=>
both_cost (fun c n=>1+c+n) (FLOOKUP m f) (quote_with_loops m cost b)
| _=>summarize m p end.
Fixpoint loop_certificates {F} (cost:exp 64->prog 64->N) (p:prog 64) : Prop :=
match p with
| While g b=>@terminating_budget F p (cost g b)
| Dec _ _ _ b|DecCall _ _ _ _ b|panLang.Call (Some(_,Some(_,(_,b)))) _ _=>@loop_certificates F cost b
| Seq a b|If _ a b=>@loop_certificates F cost a /\ @loop_certificates F cost b
| _=>True end.
Local Opaque summarize.
Lemma quote_with_loops_sound {F} m (Env:@term_sound F m) cost p n :
@loop_certificates F cost p -> quote_with_loops m cost p=Some n -> @terminating_budget F p n.
Proof.
revert p n;fix IH 1;intros p n H Q;destruct p;try exact (term_summarize m Env _ _ Q).
all:cbn [quote_with_loops loop_certificates] in H,Q.
- apply term_decl,IH;assumption.
- destruct (quote_with_loops m cost p1) eqn:A,(quote_with_loops m cost p2) eqn:B;try discriminate Q.
injection Q as <-;apply term_seq;[apply IH;[tauto|exact A]|apply IH;[tauto|exact B]].
- destruct (quote_with_loops m cost p1) eqn:A,(quote_with_loops m cost p2) eqn:B;try discriminate Q.
injection Q as <-;apply term_test;[apply IH;[tauto|exact A]|apply IH;[tauto|exact B]].
- injection Q as <-;exact H.
- destruct o as [[dst [[tag [slot tail]]|]]|];try exact (term_summarize m Env _ _ Q).
destruct (FLOOKUP m m0) eqn:A,(quote_with_loops m cost tail) eqn:B;try discriminate Q.
injection Q as <-;apply term_caught;[exact (Env _ _ A)|].
apply IH;assumption.
- match type of Q with context [FLOOKUP m ?f]=>destruct (FLOOKUP m f) eqn:A end;destruct (quote_with_loops m cost p) eqn:B;try discriminate Q.
injection Q as <-;apply term_bind;[exact (Env _ _ A)|apply IH;assumption].
Qed.
End Qz76.

Module Qz77.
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
Import Qz3 Qz5 Qz1 Qza Qz19 Qz17 Qz25 Qz26 Qz1b Qz7 Qz9 Qz4 Qz18.
Import asm.
Import panLang.
Open Scope N_scope.

Import Qz73 Qz32 Qz1f Qz20 Qz23 Qz34 Qz30 Qz72.

Import Qz3c Qz0 Qz22 Qz14.

Import Qz33 Qz2 Qz31.
Definition child_limit := Cmp Less (local_arg "i") (Const (n2w 16)) : exp 64.
Definition needs_child := Cmp Equal (local_arg "found") (Const (n2w 0)) : exp 64.
Definition truth_word (x:exp 64) := Cmp NotEqual (Const(n2w 0)) x.
Definition child_guard := Op And [truth_word child_limit;truth_word needs_child].

Lemma active_child_limit {F} (s:state 64 F) v :
eval s child_guard=Some(ValWord v) -> v<>n2w 0 ->
exists idx,has_word s (strlit "i") idx /\ signed_index idx<signed_limit (Const(n2w 16)).
Proof.
intros E NZ;unfold child_guard,truth_word in E.
remember (eval s child_limit) as l eqn:L;remember (eval s needs_child) as f eqn:Found.
cbn [eval extra.OPT_MMAP] in E.
fold (eval s child_limit) (eval s needs_child) in E.
rewrite <-L,<-Found in E.
destruct l as [[[w]| | ]|],f as [[[fval]| | ]|];try discriminate E.
apply (signed_guard_taken s (strlit "i") (Const(n2w 16)) w);[exact (eq_sym L)|].
intro Z;subst w;cbn [word_cmp ValWord] in E;change (bool_decide ((n2w 0:word 64)=n2w 0)) with true in E;destruct (bool_decide ((n2w 0:word 64)=fval)) in E;injection E as <-;apply NZ;reflexivity.
Qed.

Definition rlp_walk := match first_loop (function_body guestFn__node_rlp_fill) with
| Some(_,b)=>b | None=>panLang.Skip end.
Definition child_step := match first_loop rlp_walk with Some(_,b)=>b | None=>panLang.Skip end.


Definition child_prices := add_nested FEMPTY (strlit "_node_needs_rlp").
Lemma child_step_budget {F} : @terminating_budget F child_step 1.
Proof.
apply (nested_quote_sound child_prices);[apply add_nested_sound;intros f n L;discriminate L|vm_compute;reflexivity].
Qed.
Definition child_scan_ticks := 2*signed_limit (Const(n2w 16)).
Theorem child_scan_budget {F} : @terminating_budget F (While child_guard child_step) child_scan_ticks.
Proof.
apply (unit_loop_cost signed_index (strlit "i") child_guard child_step (signed_limit (Const(n2w 16))) 1).
- intros w L;apply (signed_index_step w 1 (signed_limit (Const(n2w 16))) L);vm_compute;discriminate || reflexivity.
- apply active_child_limit.
- reflexivity.
- exact child_step_budget.
Qed.
End Qz77.

Module Qz78.
Import Base Classical.
Import string.
Import finite_map.
Import mlstring.
Import Qz30 Qz23 Qz34 Qz72.
Open Scope N_scope.
Import Qz1f.
Import Qz74.
Import Ast.
Import panLang.
Import Qz75 Qz18 Qz3.
Definition walk_helpers := map strlit ["trap_with";"alloc";"node_new_leaf";"mpt_fail";
"node_invalidate";"memeq";"min";"common_prefix_length";
"memzero";"node_new_branch";"_create_branch_from_two_leaves";"node_new_ext";
"_insert_into_leaf";"_split_extension";"scratch_alloc";"memcpy";
"nibbles_concat";"_collapse_branch";"_delete_ext_finish";"scratch_mark";
"nibble_list_to_compact";"rlp_be_len";"rlp_header_len";"rlp_bytes_encoded_len";
"rlp_value_encoded_len";"_node_rlp_begin";"_node_needs_rlp";"node_ref_len";
"rlp_list_header_len";"rlp_put_be";"rlp_write_header";"rlp_encode_list_header";
"rlp_encode_bytes";"keccak_f1600";"keccak_absorb_block";"keccak256";
"node_hash_cached";"node_write_ref";"_node_rlp_finish";"scratch_release"].
Definition walk_prices := fold_left add_nested walk_helpers (header_costs |+ (strlit "nibble_list_to_compact",compact_ticks)).
Lemma walk_prices_sound {F} : @term_sound F walk_prices.
Proof. apply (fold_property add_nested (@term_sound F) (@add_nested_sound F)),put_term;
[apply header_costs_sound|apply compact_price]. Qed.
Definition outer_step decl := match first_loop (function_body decl) with Some(_,b)=>b|None=>panLang.Skip end.
Import Qz76 Qz77.
Fixpoint outer_loops (p:prog 64) : list (exp 64 * prog 64) :=
match p with While g b=>[(g,b)]
| Seq a b|If _ a b=>outer_loops a++outer_loops b
| Dec _ _ _ b|DecCall _ _ _ _ b|panLang.Call (Some(_,Some(_,(_,b)))) _ _=>outer_loops b
| _=>[] end.
Definition erase_unwind := snd (nth 1 (outer_loops (function_body guestFn__mpt_delete_node_body)) (Const (words.n2w 0),panLang.Skip)).
Definition child_cost (_:exp 64) (_:prog 64) := child_scan_ticks.

Definition insert_step_ticks := 18446744113562779011.
Definition erase_step_ticks := 18446744073709551622.
Definition unwind_step_ticks := 9223372116561230552.
Definition fill_step_ticks := 827980480837859644946425631978.
Lemma traversal_step_quotes :
nested_quote walk_prices (outer_step guestFn__mpt_insert_node)=Some insert_step_ticks /\
nested_quote walk_prices (outer_step guestFn__mpt_delete_node_body)=Some erase_step_ticks /\
nested_quote walk_prices erase_unwind=Some unwind_step_ticks /\
quote_with_loops walk_prices child_cost rlp_walk=Some fill_step_ticks.
Proof. vm_compute;repeat split;reflexivity. Qed.
Local Opaque walk_prices.
Theorem traversal_step_budgets {F} :
@terminating_budget F (outer_step guestFn__mpt_insert_node) insert_step_ticks /\
@terminating_budget F (outer_step guestFn__mpt_delete_node_body) erase_step_ticks /\
@terminating_budget F erase_unwind unwind_step_ticks /\
@terminating_budget F rlp_walk fill_step_ticks.
Proof.
destruct traversal_step_quotes as (I & D & U & R);split;[exact (nested_quote_sound walk_prices walk_prices_sound _ _ I)|].
split;[exact (nested_quote_sound walk_prices walk_prices_sound _ _ D)|].
split;[exact (nested_quote_sound walk_prices walk_prices_sound _ _ U)|].
apply (quote_with_loops_sound walk_prices walk_prices_sound child_cost rlp_walk _);[|exact R].
cbn [rlp_walk first_loop function_body guestFn__node_rlp_fill body loop_certificates child_cost];
repeat split;exact child_scan_budget.
Qed.
End Qz78.

Module Qz79.
Import Base Classical.
Import string.
Import finite_map.
Import mlstring.
Import Qz30 Qz23 Qz34 Qz72.
Open Scope N_scope.
Import Qz1f.
Import Qz74.
Definition nibble_prices := add_nested (header_costs |+ (strlit "key_to_nibbles",key_ticks)) (strlit "mpt_nibble_key").



Definition traversal_prices del ins fill := fold_left add_nested
(map strlit ["scratch_mark";"scratch_release";"_mpt_delete_node";"mpt_set";
"mpt_fail";"node_rlp";"node_hash";"mpt_root"])
(nibble_prices |+ (strlit "_mpt_delete_node_body",del) |+ (strlit "_mpt_insert_node",ins)
|+ (strlit "_node_rlp_fill",fill)).













Local Opaque traversal_prices.
End Qz79.

Module Qz7a.
Import Base Classical.
Import string.
Import finite_map.
Import mlstring.
Import Qz30 Qz23 Qz34 Qz72.
Open Scope N_scope.
Import Qz1f.
Import Qz74.
Import Ast.
Import panLang.
Import Qz75 Qz18 Qz3.
Import panSem panProps.
Import words.
Import Qz76 Qz77 Qz78 Qz79 Qz32 Qz17.









(** The witness can include logical stack state. It only needs to exist
    on entry and after continuing iterations. *)





Definition traversal_quote p n := quote_with_loops walk_prices (fun _ _=>n) (function_body p).

Import Qz20.
Definition run_guard key := Cmp asm.NotEqual (Var Local (strlit key)) (Const(n2w 0)):exp 64.
Definition descent_guard := run_guard "go".
Definition stack_guard := run_guard "top".








Local Opaque walk_prices.
End Qz7a.

Module Qz7b.
Import Base.
Import words.
Import panLang.
Import panSem panProps.
Import Qz10 Qz11 Qzf Qzc.
Open Scope N_scope.

(** The rank only has to decrease along an executed back edge. The final
    guard is charged even when the body is never entered. *)
Theorem ranked_fine_work {F} charge g body (inv:state 64 F -> N -> Prop) price
(step:forall s n v r u, inv s n -> eval s g=Some(ValWord v) -> v<>n2w 0 -> 0<clock s ->
evaluate (body,dec_clock s)=(r,u) -> r<>Some TimeOut ->
(forall k, source_work charge body (dec_clock s)=Some k -> k<=price) /\
match r with
| None | Some panSem.Continue => exists m,m<n /\ inv u m
| _ => 0<n end) :
forall n s r t, inv s n -> evaluate (While g body,s)=(r,t) -> r<>Some TimeOut ->
forall k, source_work charge (While g body) s=Some k ->
k<=charge (While g body) + (charge (While g body)+price)*n.
Proof.
induction n as [n IH] using (well_founded_induction N.lt_wf_0).
intros s r t I E good k W.
rewrite source_work_unfold in W; cbn [work_layer] in W; unfold enters_loop in W.
rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite fix_clock_evaluate in E.
destruct (eval s g) as [[[v]|fs|nm fs]|] eqn:G;try solve [injection W as <-;lia].
destruct (bool_decide (v=n2w 0)) eqn:Z;cbn [negb andb] in E,W;[injection W as <-;lia|].
destruct (clock s=?0) eqn:C;[injection W as <-;lia|apply N.eqb_neq in C].
cbn [negb andb] in W. destruct (evaluate(body,dec_clock s)) as [res u] eqn:B.
assert (nt:res<>Some TimeOut) by (intros ->;injection E as <- _;contradiction).
destruct (step _ _ _ _ _ I G ltac:(intro e;apply (proj2 (bool_decide_spec _)) in e;congruence) ltac:(lia) B nt)
as [bound next].
destruct (source_work_total charge body (dec_clock s)) as [j J]. specialize (bound _ J).
rewrite <- source_work_unfold,J in W.
destruct res as [res|];[destruct res|]; cbn [repeats_loop] in W;
try solve [injection W as <-;nia].
all: destruct next as (m & smaller & next);
destruct (source_work_total charge (While g body) u) as [h H];
pose proof (IH _ smaller u _ _ next E good _ H);rewrite H in W;injection W as <-;nia.
Qed.

Import Qz7a Qz17.
Definition fine_budget {F} charge p budget :=
forall (s:state 64 F) r t k, mapped s ->
evaluate(p,s)=(r,t) -> r<>Some TimeOut -> source_work charge p s=Some k -> k<=budget.
End Qz7b.

Module Qz7c.
Import Base.
Import words.
Import list.
Import finite_map.
Import panLang.
Import panSem panProps.
Import Qzc Qzf.
Open Scope N_scope.

Import option.
Import extra.
Import Qz10 Qzb Qz0.
Section Loops.
Variable charge : prog 64 -> N.

(** The first component pays for entering a statement. The second pays
    for a taken loop iteration, including any nested loop costs. *)
Fixpoint loop_prices (p:prog 64) : option (N*N) :=
let pair a b combine := match loop_prices a,loop_prices b with
| Some(x,i),Some(y,j)=>Some(charge p+combine x y,N.max i j)
| _,_=>None end in
match p with
| Dec _ _ _ q=>option_map (fun '(x,i)=>(charge p+x,i)) (loop_prices q)
| Seq a b=>pair a b N.add
| If _ a b=>pair a b N.max
| While _ b=>option_map (fun '(x,i)=>(charge p,N.max (charge p+x) i)) (loop_prices b)
| Call _ _ _|DecCall _ _ _ _ _=>None
| _=>Some(charge p,0) end.

Context {F:Type}.
Definition loop_price_sound (f:@subrun F) p :=
forall base rate s k,loop_prices p=Some(base,rate) -> f p s=Some k ->
k<=base+rate*(clock s-clock (snd (evaluate(p,s)))).

Lemma loop_price_layer lower :
(forall p,loop_price_sound lower p) -> forall p,loop_price_sound (work_layer charge lower) p.
Proof.
intros rec p;induction p;intros base rate st k Q W;cbn [loop_prices] in Q;cbn [work_layer] in W;
try discriminate Q;try solve [injection Q as <- <-;injection W as <-;lia].
- destruct (loop_prices p) as [[b i]|] eqn:B;[|discriminate Q];injection Q as <- <-.
rewrite evaluate_eqn;cbn [evaluate_body].
destruct (eval st e) as [v|];[destruct (bool_decide _)|];try solve [injection W as <-;cbn [snd];nia].
destruct (work_layer charge lower p _) as [n|] eqn:N;[|discriminate W].
pose proof (IHp _ _ _ _ B N) as H. destruct (evaluate (p,_));injection W as <-.
cbn [snd clock set_locals] in *;lia.
- destruct (loop_prices p1) as [[b i]|] eqn:A,(loop_prices p2) as [[c j]|] eqn:B;try discriminate Q.
injection Q as <- <-. rewrite evaluate_eqn;cbn [evaluate_body];rewrite fix_clock_evaluate.
destruct (work_layer charge lower p1 st) as [x|] eqn:X;try pose proof (IHp1 _ _ st x A X) as L;
destruct (evaluate (p1,st)) as [[r|] t] eqn:E;try discriminate W;rewrite ?E in L;cbn [snd] in L.
+ injection W as <-;cbn [snd];nia.
+ destruct (work_layer charge lower p2 t) as [y|] eqn:Y;[|discriminate W].
pose proof (IHp2 _ _ t y B Y) as R. destruct (evaluate(p2,t)) as [res u] eqn:D.
pose proof (evaluate_clock _ _ _ _ E);pose proof (evaluate_clock _ _ _ _ D).
injection W as <-;cbn [snd] in *;nia.
- destruct (loop_prices p1) as [[b i]|] eqn:A,(loop_prices p2) as [[c j]|] eqn:B;try discriminate Q.
injection Q as <- <-. rewrite evaluate_eqn;cbn [evaluate_body].
destruct (eval st e) as [[[w]|fs|nm fs]|];try solve [injection W as <-;cbn [snd];nia].
destruct (negb _);match type of W with context [work_layer _ _ ?q ?t] =>
destruct (work_layer charge lower q t) as [n|] eqn:X;[|discriminate W];
match goal with IH:loop_price_sound _ q, P:loop_prices q=Some(_,_) |- _ =>
pose proof (IH _ _ _ _ P X) end end;
injection W as <-;nia.
- destruct (loop_prices p) as [[b i]|] eqn:B;[|discriminate Q];injection Q as <- <-.
rewrite evaluate_eqn;cbn [evaluate_body];rewrite fix_clock_evaluate.
unfold enters_loop in W. destruct (eval st e) as [[[w]|fs|nm fs]|];try solve [injection W as <-;cbn [snd];nia].
destruct (negb (bool_decide _));[|injection W as <-;cbn [snd];nia].
destruct (clock st=?0) eqn:Z;[injection W as <-;cbn [snd];nia|apply N.eqb_neq in Z];cbn [andb negb] in W.
destruct (work_layer charge lower p (dec_clock st)) as [n|] eqn:X;
destruct (evaluate(p,dec_clock st)) as [r t] eqn:E;try discriminate W.
pose proof (IHp _ _ _ _ B X) as L;rewrite E in L.
pose proof (evaluate_clock _ _ _ _ E) as T;cbn [clock dec_clock set_clock snd] in L,T.
destruct r as [res|];[destruct res|];cbn [repeats_loop] in W;
try solve [injection W as <-;cbn [snd];nia].
all:destruct (lower (While e p) t) as [y|] eqn:Y;[|discriminate W].
all:assert (P:loop_prices (While e p)=Some(charge (While e p),N.max (charge (While e p)+b) i))
by (cbn [loop_prices];now rewrite B);
pose proof (rec _ _ _ _ _ P Y) as R;
destruct (evaluate(While e p,t)) as [out u] eqn:D;
pose proof (evaluate_clock _ _ _ _ D);
injection W as <-;cbn [snd] in *;nia.
Qed.

Theorem reflected_loop_work p : loop_price_sound (source_work charge) p.
Proof.
intros b i st k Q W.
assert (all_depth:forall d p,loop_price_sound (work_at charge d) p).
{ induction d;apply loop_price_layer;[intros q x j t n _ H;discriminate H|exact IHd]. }
exact (all_depth _ _ _ _ _ _ Q W).
Qed.
End Loops.

Definition loop_extra_price charge g b :=
let p:=While g b in match loop_prices charge p, summarize FEMPTY p with
| Some(_,rate),Some ticks=>Some(rate*ticks)
| _,_=>None end.
Import Qz5.
Lemma checked_loop_price {F} charge g b extra (s:state 64 F) k :
loop_extra_price charge g b=Some extra -> code s=guest_table ->
source_work charge (While g b) s=Some k -> k<=charge (While g b)+extra.
Proof.
intros Q C W. unfold loop_extra_price in Q.
destruct (loop_prices charge (While g b)) as [[base rate]|] eqn:P,
(summarize FEMPTY (While g b)) as [ticks|] eqn:T in Q;try discriminate Q.
injection Q as <-. pose proof (reflected_loop_work charge _ _ _ s k P W) as bound.
pose proof (summarize_sound FEMPTY ltac:(intros f n bad;discriminate bad) _ _ T s C) as clock_bound.
cbn [loop_prices] in P;destruct (loop_prices charge b) as [[x y]|];[injection P as <- _|discriminate P].
nia.
Qed.
End Qz7c.

Module Qz7d.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Qz10 Qz11 Qzc Qzb Qz3 Qz5 Qz17 Qz7b Qz7c.
Open Scope N_scope.

(** A terminating path pays only for callees actually entered. A divergent
    callee can time out on every fuel and need not have a uniform price. *)
Section LoopPolicy.
Variable loop : exp 64 -> prog 64 -> option N.
Fixpoint normal_quote_using (callee:mlstring->option N) (p:prog 64) :=
prefix_grade (statement_steps p) (match p with
| Dec _ _ _ b=>normal_quote_using callee b
| Seq a b=>sum_grades (normal_quote_using callee a) (normal_quote_using callee b)
| If _ a b=>both_cost N.max (normal_quote_using callee a) (normal_quote_using callee b)
| DecCall _ _ f _ b|panLang.Call (Some(_,Some(_,(_,b)))) f _=>
sum_grades (callee f) (normal_quote_using callee b)
| panLang.Call _ f _=>callee f
| While g b=>loop g b
| _=>Some 0 end).

Fixpoint loop_obligations {F} (p:prog 64) : Prop := match p with
| Seq a b|If _ a b=>@loop_obligations F a /\ @loop_obligations F b
| Dec _ _ _ b|DecCall _ _ _ _ b|panLang.Call (Some(_,Some(_,(_,b)))) _ _=>@loop_obligations F b
| While g b=>forall extra,loop g b=Some extra -> @fine_budget F statement_steps p (statement_steps p+extra)
| _=>True end.
End LoopPolicy.

Definition normal_env {F} (callee:mlstring->option N) := forall name args p sh n,
FLOOKUP guest_table name=Some(args,(p,sh)) -> callee name=Some n -> @fine_budget F statement_steps p n.
Local Opaque guest_table evaluate source_work loop_extra_price.
Lemma normal_quote_using_sound {F} loop callee : @normal_env F callee -> forall p n,
@loop_obligations loop F p -> normal_quote_using loop callee p=Some n -> @fine_budget F statement_steps p n.
Proof.
intros prices;fix IH 1;intros p n checked Q s r t k M E good W.
pose proof W as full. rewrite source_work_unfold in W. destruct p;cbn [normal_quote_using] in Q;cbn [loop_obligations] in checked;cbn [work_layer] in W;
try solve [rewrite Q in W;injection W as <-;lia].
all:pose proof E as original;rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite ?fix_clock_evaluate in E.
- destruct (normal_quote_using loop callee p) as [a|] eqn:A;[|discriminate Q]. injection Q as <-.
destruct (eval s e) as [v|];[destruct (bool_decide _)|];try solve [injection W as <-;lia].
rewrite <-source_work_unfold in W. match type of W with context [source_work _ _ ?entry] =>
destruct (source_work_total statement_steps p entry) as [j J];rewrite J in W;
destruct (evaluate(p,entry)) as [z u] eqn:B; injection E as <- _;
pose proof (IH _ _ checked A entry _ _ j M B good J) end. injection W as <-;lia.
- destruct checked as [left right]. destruct (normal_quote_using loop callee p1) as [a|] eqn:A,(normal_quote_using loop callee p2) as [b|] eqn:B;try discriminate Q.
injection Q as <-. destruct (evaluate (p1,s)) as [[z|] u] eqn:L;rewrite <-?source_work_unfold in W;
destruct (source_work_total statement_steps p1 s) as [j J];rewrite J in W.
+ injection E as <- <-;pose proof (IH _ _ left A s _ _ _ M L good J);injection W as <-;change (1+j<=1+(a+b));lia.
+ destruct (source_work_total statement_steps p2 u) as [h H];rewrite H in W.
pose proof (IH _ _ left A s _ _ _ M L ltac:(discriminate) J).
pose proof (IH _ _ right B u _ _ _ (mapped_preserved _ _ _ _ L M) E good H).
injection W as <-;change (1+(j+h)<=1+(a+b));lia.
- destruct checked as [left right]. destruct (normal_quote_using loop callee p1) as [a|] eqn:A,(normal_quote_using loop callee p2) as [b|] eqn:B;try discriminate Q.
injection Q as <-. destruct (eval s e) as [[[v]|fs|nm fs]|];try solve [injection W as <-;lia].
destruct (negb _);rewrite <-source_work_unfold in W;
match type of E with evaluate(?q,_)=_ =>
destruct (source_work_total statement_steps q s) as [j J];rewrite J in W;
first [pose proof (IH _ _ left A s _ _ _ M E good J)|pose proof (IH _ _ right B s _ _ _ M E good J)] end;
injection W as <-;lia.
- destruct (loop e p) as [a|] eqn:P;[|discriminate Q].
injection Q as <-;exact (checked _ eq_refl s _ _ k M original good full).
- unfold call_work in W. destruct (callee m) as [a|] eqn:A;
destruct o as [[dst [[tag [var h]]|]]|];try discriminate Q.
all:try (destruct (normal_quote_using loop callee h) as [b|] eqn:B;[|discriminate Q]);injection Q as <-.
all:destruct (OPT_MMAP _ _) as [vs|];[|injection W as <-;lia];
unfold lookup_code in W,E;rewrite (proj1 M) in W,E;
destruct (FLOOKUP guest_table m) as [[ps [body ret]]|] eqn:L;[|injection W as <-;lia];
destruct (andb _ _);[|injection W as <-;lia];destruct (clock s=?0);[injection W as <-;lia|];
rewrite ?fix_clock_evaluate in E.
all:lazymatch type of W with context [evaluate (?callee_body,?entry)] =>
destruct (evaluate(callee_body,entry)) as [res u] eqn:R;
assert (ok:res<>Some TimeOut) by (intros ->;injection E as <- _;contradiction);
destruct (source_work_total statement_steps callee_body entry) as [j J];rewrite J in W;
pose proof (prices _ _ _ _ _ L A entry _ _ _ M R ok J) as body_bound;
pose proof (mapped_preserved _ _ _ _ R (M:mapped entry)) as mid end.
all:destruct res as [res|];[destruct res|];cbn beta iota in W;try solve [injection W as <-;lia].
destruct (bool_decide (m0=tag));[destruct (FLOOKUP (eshapes s) m0) as [sh|];[destruct (bool_decide (shape_of v=sh) && is_valid_value s Local var v)|]|];try solve [injection W as <-;lia].
match type of W with context [source_work _ h ?entry] =>
destruct (source_work_total statement_steps h entry) as [z H];rewrite H in W;
pose proof (IH _ _ checked B entry _ _ _ mid E good H) end. injection W as <-;lia.
- destruct (callee m0) as [a|] eqn:A,(normal_quote_using loop callee p) as [b|] eqn:B;try discriminate Q.
injection Q as <-. unfold call_work in W.
destruct (OPT_MMAP _ _) as [vs|];[|injection W as <-;lia];unfold lookup_code in W,E;rewrite (proj1 M) in W,E.
destruct (FLOOKUP guest_table m0) as [[ps [body ret]]|] eqn:L;[|injection W as <-;lia].
destruct (andb _ _);[|injection W as <-;lia];destruct (clock s=?0);[injection W as <-;lia|].
rewrite ?fix_clock_evaluate in E. lazymatch type of W with context [evaluate(?callee_body,?entry)] =>
destruct (evaluate(callee_body,entry)) as [res u] eqn:R;
assert (ok:res<>Some TimeOut) by (intros ->;injection E as <- _;contradiction);
destruct (source_work_total statement_steps callee_body entry) as [j J];rewrite J in W;
pose proof (prices _ _ _ _ _ L A entry _ _ _ M R ok J) as body_bound;
pose proof (mapped_preserved _ _ _ _ R (M:mapped entry)) as mid end.
destruct res as [res|];[destruct res|];cbn beta iota in W;try solve [injection W as <-;lia].
destruct (andb _ _);[|injection W as <-;lia].
match type of W with context [source_work _ p ?entry] =>
destruct (source_work_total statement_steps p entry) as [z H];rewrite H in W;
destruct (evaluate(p,entry)) as [end_r end_s] eqn:T;injection E as <- _;
pose proof (IH _ _ checked B entry _ _ _ mid T good H) end. injection W as <-;lia.
Qed.

Definition normal_quote := normal_quote_using (loop_extra_price statement_steps).
Lemma default_loops {F} p : @loop_obligations (loop_extra_price statement_steps) F p.
Proof.
revert p;fix IH 1;intros p;destruct p;cbn [loop_obligations];try exact Logic.I;
try solve [split;apply IH|apply IH].
- intros n P s r t k M E good W;exact (checked_loop_price _ _ _ _ s k P (proj1 M) W).
- destruct o as [[dst [[tag [key h]]|]]|];try exact Logic.I;apply IH.
Qed.
Lemma normal_quote_sound {F} callee : @normal_env F callee -> forall p n,
normal_quote callee p=Some n -> @fine_budget F statement_steps p n.
Proof. intros S p n;apply normal_quote_using_sound;[exact S|apply default_loops]. Qed.
End Qz7d.

Module Qz7e.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Qz10 Qz11 Qzc Qzb Qz3 Qz5 Qz17 Qz7b Qz7c.
Open Scope N_scope.

Import Qz7d.
Section Reached.
Context {F:Type}.
Definition entry_call (s:state 64 F) name args body ls rt :=
exists vs,extra.OPT_MMAP (eval s) args=Some vs /\ lookup_code (code s) name vs=Some(body,(ls,rt)) /\ clock s<>0.
Inductive child_run:prog 64 -> state 64 F -> prog 64 -> state 64 F -> Prop:=
| dec_run x sh e p s val:eval s e=Some val -> sh=shape_of val ->
child_run (Dec x sh e p) s p (set_var x val s)
| seq_left_run p q s:child_run (Seq p q) s p s
| seq_right_run p q s u:evaluate(p,s)=(None,u) -> child_run (Seq p q) s q u
| branch_run g p q s w:eval s g=Some(ValWord w) ->
child_run (If g p q) s (if negb(bool_decide(w=n2w 0)) then p else q) s
| called_run kind f args s body ls rt:entry_call s f args body ls rt ->
child_run (Call kind f args) s body (set_locals ls (dec_clock s))
| bound_run key sh f args q s body ls rt:entry_call s f args body ls rt ->
child_run (DecCall key sh f args q) s body (set_locals ls (dec_clock s))
| while_body_run g p s w:eval s g=Some(ValWord w) -> w<>n2w 0 -> clock s<>0 ->
child_run (While g p) s p (dec_clock s)
| while_next_run g p s w r u:eval s g=Some(ValWord w) -> w<>n2w 0 -> clock s<>0 ->
evaluate(p,dec_clock s)=(r,u) -> (r=None \/ r=Some Continue) -> child_run (While g p) s (While g p) u
| handler_run dst tag key h f args s body ls rt exn u sh:
entry_call s f args body ls rt -> evaluate(body,set_locals ls (dec_clock s))=(Some(Exception tag exn),u) ->
FLOOKUP(eshapes s)tag=Some sh -> shape_of exn=sh -> is_valid_value s Local key exn=true ->
child_run (Call(Some(dst,Some(tag,(key,h))))f args) s h (set_var key exn (set_locals(locals s)u))
| continuation_run key sh f args q s body ls rt val u:
entry_call s f args body ls rt -> evaluate(body,set_locals ls (dec_clock s))=(Some(panSem.Return val),u) ->
shape_of val=sh -> shape_of val=rt ->
child_run (DecCall key sh f args q) s q (set_var key val (set_locals(locals s)u)).
Inductive reached (root:prog 64) (start:state 64 F):prog 64->state 64 F->Prop:=
| reached_root:reached root start root start
| reached_child p s q u:reached root start p s -> child_run p s q u -> reached root start q u.
Definition reached_budget root start p n:=forall (s:state 64 F) r t k,reached root start p s -> mapped s ->
evaluate(p,s)=(r,t) -> r<>Some TimeOut -> source_work statement_steps p s=Some k -> k<=n.
Definition reached_env root start prices:=forall f ps p sh n,FLOOKUP guest_table f=Some(ps,(p,sh)) -> prices f=Some n ->
reached_budget root start p n.
Lemma everywhere_reached root start p n:@fine_budget F statement_steps p n -> reached_budget root start p n.
Proof. intros B s r t k _;apply B. Qed.
Local Opaque evaluate guest_table source_work.
Fixpoint reached_loops root start (loop:exp 64 -> prog 64 -> option N) (p:prog 64) : Prop :=
match p with
| Seq a b|If _ a b=>reached_loops root start loop a /\ reached_loops root start loop b
| Dec _ _ _ b|DecCall _ _ _ _ b|panLang.Call (Some(_,Some(_,(_,b)))) _ _=>reached_loops root start loop b
| While g b=>forall extra,loop g b=Some extra -> reached_budget root start p (statement_steps p+extra)
| _=>True end.
Section ContextPrice.
Variable valid : prog 64 -> state 64 F -> Prop.
Variable safe : prog 64 -> bool.
Variable descend : forall p s q u,safe p=true -> mapped s -> valid p s -> child_run p s q u -> valid q u.
Definition contextual_budget p n:=forall (s:state 64 F) r t k,valid p s -> mapped s ->
evaluate(p,s)=(r,t) -> r<>Some TimeOut -> source_work statement_steps p s=Some k -> k<=n.
Definition contextual_env prices:=forall f ps p sh n,FLOOKUP guest_table f=Some(ps,(p,sh)) -> prices f=Some n ->
contextual_budget p n.
Fixpoint context_checks (loop:exp 64 -> prog 64 -> option N) (p:prog 64) : Prop :=
safe p=true /\ match p with
| Seq a b|If _ a b=>context_checks loop a /\ context_checks loop b
| Dec _ _ _ b|DecCall _ _ _ _ b|panLang.Call (Some(_,Some(_,(_,b)))) _ _=>context_checks loop b
| While g b=>forall extra,loop g b=Some extra -> contextual_budget p (statement_steps p+extra)
| _=>True end.
Definition quote_node (loop:exp 64 -> prog 64 -> option N) (callee:mlstring -> option N)
(subprice:prog 64 -> option N) (p:prog 64) :=
prefix_grade (statement_steps p) (match p with
| Dec _ _ _ b=>subprice b
| Seq a b=>sum_grades (subprice a) (subprice b)
| If _ a b=>both_cost N.max (subprice a) (subprice b)
| DecCall _ _ f _ b|panLang.Call (Some(_,Some(_,(_,b)))) f _=>
sum_grades (callee f) (subprice b)
| panLang.Call _ f _=>callee f
| While g b=>loop g b
| _=>Some 0 end).
Fixpoint region_checks (marks:prog 64 -> option N) (p:prog 64) : Prop :=
match marks p with Some n=>contextual_budget p n|None=>match p with
| Seq a b|If _ a b=>region_checks marks a /\ region_checks marks b
| Dec _ _ _ b|DecCall _ _ _ _ b|panLang.Call (Some(_,Some(_,(_,b)))) _ _=>region_checks marks b
| _=>True end end.
Lemma contextual_quote_core marks loop callee quote :
(forall p,quote p=match marks p with Some n=>Some n|None=>quote_node loop callee quote p end) ->
contextual_env callee -> forall p n,region_checks marks p ->
context_checks loop p -> quote p=Some n -> contextual_budget p n.
Proof.
intros Unfold prices;fix IH 1;intros p n Regions checked Q s r t k Reach M E good W.
rewrite Unfold in Q;destruct (marks p) as [v|] eqn:IsMark.
{ injection Q as <-;assert (Known:contextual_budget p v) by (destruct p;cbn [region_checks] in Regions;rewrite IsMark in Regions;exact Regions);exact (Known s r t k Reach M E good W). }
assert (Safe:safe p=true) by (destruct p;exact (proj1 checked)).
assert (step:forall q u,child_run p s q u -> valid q u) by (intros; eapply descend;eassumption).
pose proof W as full. rewrite source_work_unfold in W. destruct p;cbn [region_checks] in Regions;rewrite IsMark in Regions;unfold quote_node in Q;cbn beta iota in Q;cbn [context_checks] in checked;destruct checked as [_ checked];cbn [work_layer] in W;
try solve [rewrite Q in W;injection W as <-;lia].
all:pose proof E as original;rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite ?fix_clock_evaluate in E.
- destruct (quote p) as [a|] eqn:A;[|discriminate Q]. injection Q as <-.
destruct (eval s e) as [v|] eqn:Val;[destruct (bool_decide _) eqn:Sh|];try solve [injection W as <-;lia].
rewrite <-source_work_unfold in W. match type of W with context [source_work _ _ ?entry] =>
destruct (source_work_total statement_steps p entry) as [j J];rewrite J in W;
destruct (evaluate(p,entry)) as [z u] eqn:B; injection E as <- _;
pose proof (IH _ _ Regions checked A entry _ _ j (step _ _ (dec_run _ _ _ _ _ _ Val (proj1(bool_decide_spec _) Sh))) M B good J) end. injection W as <-;lia.
- destruct Regions as [RegL RegR];destruct checked as [left right]. destruct (quote p1) as [a|] eqn:A,(quote p2) as [b|] eqn:B;try discriminate Q.
injection Q as <-. destruct (evaluate (p1,s)) as [[z|] u] eqn:L;rewrite <-?source_work_unfold in W;
destruct (source_work_total statement_steps p1 s) as [j J];rewrite J in W.
+ injection E as <- <-;pose proof (IH _ _ RegL left A s _ _ _ (step _ _ (seq_left_run _ _ _)) M L good J);injection W as <-;change (1+j<=1+(a+b));lia.
+ destruct (source_work_total statement_steps p2 u) as [h H];rewrite H in W.
pose proof (IH _ _ RegL left A s _ _ _ (step _ _ (seq_left_run _ _ _)) M L ltac:(discriminate) J).
pose proof (IH _ _ RegR right B u _ _ _ (step _ _ (seq_right_run _ _ _ _ L)) (mapped_preserved _ _ _ _ L M) E good H).
injection W as <-;change (1+(j+h)<=1+(a+b));lia.
- destruct Regions as [RegL RegR];destruct checked as [left right]. destruct (quote p1) as [a|] eqn:A,(quote p2) as [b|] eqn:B;try discriminate Q.
injection Q as <-. destruct (eval s e) as [[[v]|fs|nm fs]|] eqn:V;try solve [injection W as <-;lia].
pose proof(step _ _ (branch_run _ p1 p2 s v V)) as Branch;
destruct (negb _);rewrite <-source_work_unfold in W;
match type of E with evaluate(?q,_)=_ =>
destruct (source_work_total statement_steps q s) as [j J];rewrite J in W;
first [pose proof (IH _ _ RegL left A s _ _ _ Branch M E good J)|pose proof (IH _ _ RegR right B s _ _ _ Branch M E good J)] end;
injection W as <-;lia.
- destruct (loop e p) as [a|] eqn:P;[|discriminate Q].
injection Q as <-;exact (checked _ eq_refl s _ _ k Reach M original good full).
- unfold call_work in W. destruct (callee m) as [a|] eqn:A;
destruct o as [[dst [[tag [var h]]|]]|];try discriminate Q.
all:try (destruct (quote h) as [b|] eqn:B;[|discriminate Q]);injection Q as <-.
all:destruct (OPT_MMAP _ _) as [vs|] eqn:Args;[|injection W as <-;lia];
unfold lookup_code in W,E;rewrite (proj1 M) in W,E;
destruct (FLOOKUP guest_table m) as [[ps [body ret]]|] eqn:L;[|injection W as <-;lia];
destruct (andb _ _) eqn:OK;[|injection W as <-;lia];destruct (clock s=?0) eqn:Clock;[injection W as <-;lia|];
rewrite ?fix_clock_evaluate in E.
all:lazymatch type of W with context [evaluate (?callee_body,?entry)] =>
destruct (evaluate(callee_body,entry)) as [res u] eqn:R;
assert (ok:res<>Some TimeOut) by (intros ->;injection E as <- _;contradiction);
destruct (source_work_total statement_steps callee_body entry) as [j J];rewrite J in W;
lazymatch type of Args with extra.OPT_MMAP _ ?args=Some _ =>
lazymatch type of L with FLOOKUP _ ?name=_ =>
assert (Enter:entry_call s name args callee_body (FEMPTY |++ list.ZIP(map fst ps,vs)) ret)
by (exists vs;split;[exact Args|split;[unfold lookup_code;rewrite (proj1 M),L,OK;reflexivity|apply N.eqb_neq;exact Clock]]) end end;
assert (BodyReached:valid callee_body entry) by (eapply step;first [eapply called_run;exact Enter|eapply bound_run;exact Enter]);
pose proof (prices _ _ _ _ _ L A entry _ _ _ BodyReached M R ok J) as body_bound;
pose proof (mapped_preserved _ _ _ _ R (M:mapped entry)) as mid end.
all:destruct res as [res|];[destruct res|];cbn beta iota in W;try solve [injection W as <-;lia].
destruct (bool_decide (m0=tag)) eqn:Tag;[destruct (FLOOKUP (eshapes s) m0) as [sh|] eqn:Shape;[destruct (bool_decide (shape_of v=sh) && is_valid_value s Local var v) eqn:Valid|]|];try solve [injection W as <-;lia].
apply bool_decide_spec in Tag;subst m0;apply Bool.andb_true_iff in Valid as (Sh & Valid);apply bool_decide_spec in Sh.
match type of W with context [source_work _ h ?entry] =>
destruct (source_work_total statement_steps h entry) as [z H];rewrite H in W;
assert (RH:valid h entry) by (eapply step;eapply handler_run;eassumption);
pose proof (IH _ _ Regions checked B entry _ _ _ RH mid E good H) end. injection W as <-;lia.
- destruct (callee m0) as [a|] eqn:A,(quote p) as [b|] eqn:B;try discriminate Q.
injection Q as <-. unfold call_work in W.
destruct (OPT_MMAP _ _) as [vs|] eqn:Args;[|injection W as <-;lia];unfold lookup_code in W,E;rewrite (proj1 M) in W,E.
destruct (FLOOKUP guest_table m0) as [[ps [body ret]]|] eqn:L;[|injection W as <-;lia].
destruct (andb _ _) eqn:OK;[|injection W as <-;lia];destruct (clock s=?0) eqn:Clock;[injection W as <-;lia|].
rewrite ?fix_clock_evaluate in E. lazymatch type of W with context [evaluate(?callee_body,?entry)] =>
destruct (evaluate(callee_body,entry)) as [res u] eqn:R;
assert (ok:res<>Some TimeOut) by (intros ->;injection E as <- _;contradiction);
destruct (source_work_total statement_steps callee_body entry) as [j J];rewrite J in W;
lazymatch type of Args with extra.OPT_MMAP _ ?args=Some _ =>
lazymatch type of L with FLOOKUP _ ?name=_ =>
assert (Enter:entry_call s name args callee_body (FEMPTY |++ list.ZIP(map fst ps,vs)) ret)
by (exists vs;split;[exact Args|split;[unfold lookup_code;rewrite (proj1 M),L,OK;reflexivity|apply N.eqb_neq;exact Clock]]) end end;
assert (BodyReached:valid callee_body entry) by (eapply step;first [eapply called_run;exact Enter|eapply bound_run;exact Enter]);
pose proof (prices _ _ _ _ _ L A entry _ _ _ BodyReached M R ok J) as body_bound;
pose proof (mapped_preserved _ _ _ _ R (M:mapped entry)) as mid end.
destruct res as [res|];[destruct res|];cbn beta iota in W;try solve [injection W as <-;lia].
lazymatch type of W with context [if ?test then _ else _]=>destruct test eqn:Shapes in E,W end;[|injection W as <-;lia].
apply Bool.andb_true_iff in Shapes as (S1 & S2);apply bool_decide_spec in S1,S2.
match type of W with context [source_work _ p ?entry] =>
destruct (source_work_total statement_steps p entry) as [z H];rewrite H in W;
destruct (evaluate(p,entry)) as [end_r end_s] eqn:T;injection E as <- _;
assert (RC:valid p entry) by (eapply step;eapply continuation_run;eassumption);
pose proof (IH _ _ Regions checked B entry _ _ _ RC mid T good H) end. injection W as <-;lia.
Qed.
Lemma contextual_quote loop callee:contextual_env callee -> forall p n,
context_checks loop p -> normal_quote_using loop callee p=Some n -> contextual_budget p n.
Proof.
intros env p n C Q;apply (contextual_quote_core (fun _=>None) loop callee (normal_quote_using loop callee));[intros [];reflexivity|exact env| |exact C|exact Q].
clear Q C;revert p;fix IH 1;intro p;destruct p;cbn [region_checks];try exact I;try solve [apply IH|split;apply IH].
destruct o as [[dst [[tag [var h]]|]]|];try exact I;apply IH.
Qed.

End ContextPrice.
Lemma reached_quote_with_loops root start loop callee:reached_env root start callee -> forall p n,
reached_loops root start loop p -> normal_quote_using loop callee p=Some n -> reached_budget root start p n.
Proof.
intros env p n H;apply (contextual_quote (reached root start) (fun _=>true));[intros; eapply reached_child;eassumption|exact env|].
revert p H;fix IH 1;intros p;destruct p;cbn [reached_loops context_checks];intro H;split;try reflexivity;
try solve [exact H|apply IH,H|destruct H as [L R];split;apply IH;assumption].
destruct o as [[dst [[tag [var h]]|]]|];try exact I;apply IH,H.
Qed.
Lemma reached_quote_sound root start loop callee:reached_env root start callee -> forall p n,
@loop_obligations loop F p -> normal_quote_using loop callee p=Some n -> reached_budget root start p n.
Proof.
intros env p n checked;apply reached_quote_with_loops;[exact env|].
revert p checked;fix IH 1;intros p;destruct p;cbn [reached_loops loop_obligations];
try solve [trivial|apply IH|intros [A B];split;apply IH;assumption].
- intros checked j Q;apply everywhere_reached,checked,Q.
- destruct o as [[dst [[tag [key h]]|]]|];try trivial;apply IH.
Qed.
End Reached.
End Qz7e.

Module Qz7f.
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
Import Qz5c Qz5e Qz62 Qz46 Qz4c Qz4d Qz61 Qz60.
Import Qz42 Qz64.
Import option.
Import Qz65 Qz51 Qz52.
Import Qz44 Qz66 Qz6c Qz6b Qz6e.
Import Qz6f Qz41 Qz48 Qz47.
Import SourceSemantics Parameters.
Import Qz4e Qz4d Qz4c Qz49 Qz5f Qz4a.
Import Qz58 Qz63.
Import GasLimit.
Definition gas_addr key (offset:N) : exp 64 := Op Add [Var Global key;Const(n2w offset)].
Definition gas_load key offset := panLang.Load One (gas_addr key offset).
Lemma gas_address_eval {F} (s:state 64 F) key p offset :
FLOOKUP (globals s) key=Some(ValWord p) -> eval s (gas_addr key offset)=Some(ValWord(p+n2w offset)%w).
Proof. intro P;unfold gas_addr;cbn [eval extra.OPT_MMAP];rewrite P.
change (Some(ValWord(p+(n2w offset+n2w 0))%w)=Some(ValWord(p+n2w offset)%w));rewrite (proj1 WORD_ADD_0);reflexivity.
Qed.
Lemma after_raise_guard {F} g eid arg tail (s t:state 64 F) value :
evaluate(Seq (If g (Raise eid arg) panLang.Skip) tail,s)=(Some(panSem.Return value),t) ->
eval s g=Some(ValWord(n2w 0)) /\ evaluate(tail,s)=(Some(panSem.Return value),t).
Proof.
intro E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite fix_clock_evaluate,(evaluate_eqn (If _ _ _)) in E;cbn [evaluate_body] in E.
destruct (eval s g) as [[[w]|fs|nm fs]|] eqn:G;try discriminate E.
destruct (bool_decide (w=n2w 0)) eqn:Z;cbn [negb] in E.
- apply bool_decide_spec in Z;subst w;rewrite (evaluate_eqn panLang.Skip) in E;auto.
- rewrite (evaluate_eqn (Raise _ _)) in E;cbn [evaluate_body] in E.
destruct (FLOOKUP _ _),(eval s arg);try discriminate E;destruct (_ && _)%bool;discriminate E.
Qed.
Lemma return_after_store {F} a e q (s t:state 64 F) v :
evaluate(Seq (Store a e) q,s)=(Some(panSem.Return v),t) ->
exists u,evaluate(Store a e,s)=(None,u) /\ evaluate(q,u)=(Some(panSem.Return v),t).
Proof.
intro E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite fix_clock_evaluate in E.
destruct (evaluate(Store a e,s)) as [[r|] u] eqn:W;[injection E as -> ->;pose proof (Qz6f.ordinary_code_sound (Store a e) eq_refl _ _ _ W);contradiction|eauto].
Qed.
Lemma stored_value {F} (s t:state 64 F) a e : evaluate(Store a e,s)=(None,t) -> exists v,eval s e=Some v.
Proof. rewrite evaluate_eqn;cbn [evaluate_body];destruct (eval s a) as [[[x]|xs|n xs]|],(eval s e);try discriminate;eauto. Qed.

Theorem charge_gas_debit {F} (s t:state 64 F) ev before amount ret :
FLOOKUP (globals s) (strlit "ev")=Some(ValWord ev) -> has_word s (strlit "amount") amount ->
eval s (gas_load (strlit "ev") 64)=Some(ValWord before) ->
evaluate(function_body guestFn_charge_gas,s)=(Some(panSem.Return ret),t) ->
exists after,memory t (ev+n2w 64)%w=panSem.Word after /\ w2n after+w2n amount=w2n before.
Proof.
intros Ev Amt Gas E;unfold function_body in E;cbn [guestFn_charge_gas body] in E.
destruct (returned_decl _ _ _ _ _ _ _ E) as (gl & u & Loaded & Body & ->).
change (eval s (gas_load (strlit "ev") 64)=Some gl) in Loaded;rewrite Gas in Loaded;injection Loaded as <-.
set (entry:=set_var (strlit "gl") (ValWord before) s) in *.
destruct (after_raise_guard _ _ _ _ _ _ _ Body) as (Guard & Stores).
assert (G:has_word entry (strlit "gl") before /\ has_word entry (strlit "amount") amount).
{ unfold entry,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto. }
destruct G as [Bal Cost].
assert (Fits:w2n amount<=w2n before).
{ cbn [eval] in Guard;rewrite Bal,Cost in Guard;cbn [ValWord word_cmp] in Guard;rewrite word_lo_w2n in Guard.
destruct (N.ltb_spec (w2n before) (w2n amount));[discriminate|assumption]. }
destruct (return_after_store _ _ _ _ _ _ Stores) as (x & Debit & Next).
assert (Diff:eval entry (Op Sub [Var Local (strlit "gl");Var Local (strlit "amount")])=Some(ValWord(before-amount)%w))
by (cbn [eval extra.OPT_MMAP];rewrite Bal,Cost;reflexivity).
pose proof (gas_address_eval entry _ ev 64 Ev) as Slot.
destruct (stored_word _ _ _ _ _ _ Slot Diff Debit) as (_ & Balance & _).
destruct (store_keeps_bindings _ _ _ _ Debit) as (Loc & Globals).
destruct (return_after_store _ _ _ _ _ _ Next) as (y & Charge & Run).
destruct (stored_value _ _ _ _ Charge) as (val & Sum).
destruct (addition_inputs _ _ _ _ Sum) as (left & right & _ & _ & ->).
assert (EvX:FLOOKUP (globals x) (strlit "ev")=Some(ValWord ev)) by (rewrite Globals;exact Ev).
destruct (stored_word _ _ _ _ _ _ (gas_address_eval x _ ev 184 EvX) Sum Charge) as (_ & _ & Other).
rewrite evaluate_eqn in Run;cbn [evaluate_body eval] in Run;destruct (_<=?_);[injection Run as <- <-|discriminate Run].
exists (before-amount)%w;split.
- change (memory y (ev+n2w 64)%w=panSem.Word(before-amount)%w).
rewrite Other;[exact Balance|intro Eq;pose proof (proj1 (Qz64.offset_equal ev 64 184 ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity)) Eq) as Bad;discriminate Bad].
- rewrite word_sub_w2n by (apply WORD_LS;exact Fits);lia.
Qed.
End Qz7f.
