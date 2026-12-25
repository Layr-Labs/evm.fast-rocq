From Candidate Require Import ProofBatch0000 ProofBatch0005 ProofBatch0013 ProofBatch0002 ProofBatch0003 ProofBatch0007 ProofBatch0011 ProofBatch0004 ProofBatch0006 ProofBatch0001 ProofBatch0008 ProofBatch0009 ProofBatch0010 ProofBatch0012.
From Galette Require Base Classical.
From Galette.HOL.src.n_bit Require words alignment.
From Galette.HOL.src.n_bit.words Require lemmas.
From Galette.HOL.src.finite_maps Require finite_map.
From Galette.HOL.src.string Require string.
From Galette.HOL.src.list.src.list Require extra.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.cakeml.compiler.encoders.asm Require asm.
From Galette.cakeml.pancake Require panLang.
From Galette.cakeml.pancake.semantics Require panSem panProps.
From InitE.Guest Require Ast GasLimit.
From Galette.HOL.src.coretypes Require option.
From InitE.InitE Require Parameters SourceSemantics.
From Galette.cakeml.compiler.backend Require backend_common.

Module Qz1c0.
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
Import Qz3 Qz5 Qz1 Qza0 Qz1bf Qz51 Qz50 Qz1c Qz64 Qz40.
Open Scope N_scope.
Local Opaque evaluate.
Definition zero_words_before {F} (s:state 64 F) (base:word 64) count:=
forall j,j<count ->memory s (base+n2w(8*j))%w=panSem.Word(n2w 0).
Definition zero_address offset :exp 64:=Op Add
([Var Local(strlit "dst");Var Local(strlit "i")]++if offset=?0 then [] else [Const(n2w offset)]).
Definition zero_write offset:prog 64:=Store(zero_address offset)(Const(n2w 0)).
Lemma zero_address_result {F} (s:state 64 F) base x off:
has_word s (strlit "dst") base ->has_word s (strlit "i")(n2w x) ->
eval s (zero_address off)=Some(ValWord(base+n2w(x+off))%w).
Proof.
intros D I;unfold zero_address;destruct(N.eqb_spec off 0) as [->|NZ];cbn [app eval extra.OPT_MMAP];rewrite D,I.
- rewrite N.add_0_r;change(Some(ValWord(base+(n2w x+n2w 0))%w)=Some(ValWord(base+n2w x)%w));rewrite(proj1 WORD_ADD_0);reflexivity.
- change(Some(ValWord(base+(n2w x+(n2w off+n2w 0)))%w)=Some(ValWord(base+n2w(x+off))%w));rewrite(proj1 WORD_ADD_0),word_add_n2w;reflexivity.
Qed.
Lemma zero_one_word {F} (s t:state 64 F) base j off:
has_word s (strlit "dst") base ->has_word s (strlit "i")(n2w(8*j)) ->
zero_words_before s base (j+off) ->evaluate(zero_write(8*off),s)=(None,t) ->
has_word t (strlit "dst") base /\has_word t (strlit "i")(n2w(8*j)) /\ zero_words_before t base (j+off+1).
Proof.
intros D I Z E;pose proof(zero_address_result s base (8*j)(8*off) D I) as Addr.
rewrite <-N.mul_add_distr_l in Addr.
destruct(stored_word s t _ (Const(n2w 0)) _ (n2w 0) Addr eq_refl E) as (_ & New & Old).
pose proof(proj1(store_keeps_bindings _ _ _ _ E)) as L;split;[unfold has_word;rewrite L;exact D|split;[unfold has_word;rewrite L;exact I|]].
intros k K;destruct(decide((base+n2w(8*k))%w=(base+n2w(8*(j+off)))%w)) as [Eq|Diff];[rewrite Eq;exact New|].
rewrite Old by exact Diff;apply Z;destruct(N.eq_dec k (j+off));[subst;contradiction|lia].
Qed.
Definition wide_zero_body:prog 64:=Seq(zero_write 0)(Seq(zero_write 8)(Seq(zero_write 16)(Seq(zero_write 24)
(Assign Local(strlit "i")(increment(strlit "i")(n2w 32)))))).
Example reflected_wide_zero:wide_block Qza0.zero_parts=wide_zero_body.
Proof. reflexivity. Qed.
Lemma wide_zero_values {F} (s t:state 64 F) base j:
has_word s (strlit "dst") base ->has_word s (strlit "i")(n2w(8*j)) ->zero_words_before s base j ->
evaluate(wide_zero_body,s)=(None,t) ->zero_words_before t base (j+4).
Proof.
intros D I Z E;unfold wide_zero_body in E.
replace j with (j+0) in Z at 1 by lia.
let rec stores n := lazymatch type of E with evaluate(Seq(zero_write ?offset) _,?st)=(None,t)=>
let mid:=fresh "mid" in let Step:=fresh "Step" in let More:=fresh "More" in destruct(seq_done _ _ _ _ E) as (mid & Step & More);clear E;rename More into E;
let Next:=fresh "Next" in assert(Next:zero_words_before st base (j+n)) by (replace(j+n) with ltac:(lazymatch type of Z with zero_words_before _ _ ?k=>exact k end) by lia;exact Z);
pose proof(zero_one_word st mid base j n D I Next Step) as [D' [I' Z']];clear D I Z Next Step;rename D' into D,I' into I,Z' into Z;
let m:=eval vm_compute in (n+1) in stores m | _=>idtac end in stores 0.
destruct(assignment_state _ _ _ _ E) as (v & _ & ->);replace(j+4) with (j+3+1) by lia;exact Z.
Qed.

Import Qz7 Qz8 Qz4d Qza1 Qz4a Qz65.
End Qz1c0.

Module Qz1c1.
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
Import Qz3 Qz5 Qz1 Qza0 Qz1bf Qz51 Qz50 Qz1c Qz64 Qz40.
Open Scope N_scope.
Local Opaque evaluate.
Import Qz1c0 Qz7 Qz8 Qz4d Qza1 Qz4a Qz65.
Definition clear_progress {F} origin base size (s:state 64 F):=
zero_region origin base size s /\ exists j,8*j<=size /\has_word s (strlit "i")(n2w(8*j)) /\zero_words_before s base j.
Lemma clear_step_words {F} origin base size x width (s:state 64 F) body:
0<width ->size+32<dimword 64 ->x+8*width<=size ->cursor s (strlit "i")(strlit "n") x size ->
clear_progress origin base size s ->
clean_post body s (fun u=>cursor u (strlit "i")(strlit "n")(x+8*width) size /\zero_region origin base size u) ->
(forall j u,has_word s (strlit "dst") base ->has_word s (strlit "i")(n2w(8*j)) ->zero_words_before s base j ->
evaluate(body,s)=(None,u) ->zero_words_before u base (j+width)) ->
clean_post body s (fun u=>cursor u (strlit "i")(strlit "n")(x+8*width) size /\clear_progress origin base size u).
Proof.
intros Width Fits More Cur (Region & j & Small & Index & Z) Step Values.
assert(Eq:x=8*j).
{ pose proof(proj1 Cur) as I;unfold has_word in Index,I;rewrite Index in I;injection I as G.
change ((8*j) mod dimword 64=x mod dimword 64) in G;rewrite !N.mod_small in G by lia;lia. }
unfold clean_post in *;destruct(evaluate(body,s)) as [[res|] u] eqn:E;[destruct res;exact Step|].
destruct Step as (C & R);split;[exact C|split;[exact R|exists(j+width);split;[lia|split]]].
- replace(8*(j+width)) with (x+8*width) by lia;exact(proj1 C).
- exact(Values j u (proj1 Region) Index Z eq_refl).
Qed.
Lemma narrow_zero_values {F} (s t:state 64 F) base j:
has_word s (strlit "dst") base ->has_word s (strlit "i")(n2w(8*j)) ->zero_words_before s base j ->
evaluate(word_block zero_parts,s)=(None,t) ->zero_words_before t base (j+1).
Proof.
intros D I Z E;change(evaluate(Seq(zero_write 0)(Assign Local (strlit "i") (increment (strlit "i")(n2w 8))),s)=(None,t)) in E.
destruct(seq_done _ _ _ _ E) as (u & Store & Assign).
replace j with (j+0) in Z at 1 by lia.
destruct(zero_one_word s u base j 0 D I Z Store) as (_ & _ & More).
destruct(assignment_state _ _ _ _ Assign) as (v & _ & ->);rewrite N.add_0_r in More;exact More.
Qed.
Lemma cleared_word_passes {F} origin base size (s:state 64 F):
size+32<dimword 64 ->chunk_end (chunk_end 0 size 32) size 8=size ->
cursor s (strlit "i")(strlit "n") 0 size ->clear_progress origin base size s ->w2n base+size<=dimword 64 ->
clean_post(Seq(chunk(strlit "i")(strlit "n")32(wide_block zero_parts))(chunk(strlit "i")(strlit "n")8(word_block zero_parts))) s
(fun u=>cursor u (strlit "i")(strlit "n") size size /\clear_progress origin base size u).
Proof.
intros Fit End C Before Room;apply clean_sequence;eapply clean_mono.
- refine (chunk_footprint _ _ 32 _ size (clear_progress origin base size) (fun st H=>H) ltac:(lia) Fit _ 0 s ltac:(lia) C Before).
intros x st Cap Cur Z;eapply (clear_step_words _ _ _ _ 4);[lia|exact Fit|exact Cap|exact Cur|exact Z| |].
+ exact(zero_wide_chunk origin base size st x Cur (proj1 Z) Cap Room).
+ intros;rewrite reflected_wide_zero in *;eapply wide_zero_values;eassumption.
- intros u [Cur Z];pose proof(chunk_footprint _ _ 8 (word_block zero_parts) size (clear_progress origin base size) (fun st H=>H)
ltac:(lia) ltac:(lia) ltac:(intros x st Cap Cx Out;eapply(clear_step_words _ _ _ _ 1);
[lia|exact Fit|exact Cap|exact Cx|exact Out|exact(zero_word_chunk origin base size st x Cx (proj1 Out) Cap Room)|exact(fun j u=>narrow_zero_values st u base j)])
(chunk_end 0 size 32) u ltac:(apply chunk_end_le;lia) Cur Z) as Done;rewrite End in Done;exact Done.
Qed.

Theorem zeroed_word_range {F} size (s t:state 64 F) base v:
size+32<dimword 64 ->chunk_end (chunk_end 0 size 32) size 8=size ->
has_word s (strlit "dst") base ->has_word s (strlit "n")(n2w size) ->
aligned 3 base ->w2n base+size<=dimword 64 ->
evaluate(function_body guestFn_memzero,s)=(Some(panSem.Return v),t) ->zero_words_before t base (size/8).
Proof.
intros Fit End D N A Room E;change(function_body guestFn_memzero) with (scan_program(strlit "i")(strlit "n") Qza0.zero_parts) in E.
destruct(returned_decl _ _ _ _ _ _ _ E) as (v0 & u & [= <-] & Body & ->).
set(entry:=set_var(strlit "i")(ValWord(n2w 0))s) in Body.
assert(C:cursor entry (strlit "i")(strlit "n") 0 size) by (unfold cursor,entry,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto).
assert(Dst:has_word entry (strlit "dst") base) by (unfold entry,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact D).
assert(Zero:clear_progress s base size entry).
{ split;[split;[exact Dst|split;reflexivity]|exists 0;split;[lia|split;[exact(proj1 C)|intros j J;lia]]]. }
pose proof(cleared_word_passes s base size entry Fit End C Zero Room) as Pass.
destruct(after_clean (If (alignment_test Qza0.zero_parts)(Seq(chunk(strlit "i")(strlit "n")32(wide_block Qza0.zero_parts))(chunk(strlit "i")(strlit "n")8(word_block Qza0.zero_parts))) panLang.Skip)
_ entry _ _ (fun u=>cursor u (strlit "i")(strlit "n") size size /\clear_progress s base size u)
ltac:(unfold clean_post;rewrite take_true;[exact Pass|apply aligned_test with (base:=base);assumption]) Body) as (mid & [Cur Data] & Tail).
unfold scan_suffix in Tail;do 2(rewrite (evaluate_eqn (Seq _ _)) in Tail;cbn [evaluate_body] in Tail;rewrite fix_clock_evaluate in Tail;
match type of Tail with context[evaluate(?lp,mid)]=>let Sk:=fresh in assert(Sk:evaluate(lp,mid)=(None,mid)) by
(apply skipped_loop;first[rewrite(chunk_guard_eval mid _ _ 8 true size size Cur ltac:(lia) ltac:(lia) ltac:(discriminate))|
rewrite(chunk_guard_eval mid _ _ 1 false size size Cur ltac:(lia) ltac:(lia) ltac:(reflexivity))];match goal with |-context[?a <=? ?b]=>destruct(N.leb_spec a b);[lia|reflexivity] end);rewrite Sk in Tail end).
rewrite evaluate_eqn in Tail;cbn [result_expr Qza0.zero_parts recover_scan guestFn_memzero body evaluate_body eval] in Tail.
destruct (_<=?_) in Tail;[injection Tail as <- <-|discriminate Tail].
destruct Data as (_ & j & Small & Index & Z);pose proof(proj1 Cur) as I.
unfold has_word in I;rewrite Index in I;injection I as Eq;change ((8*j) mod dimword 64=size mod dimword 64) in Eq.
rewrite !N.mod_small in Eq by lia;replace (size/8) with j by lia;exact Z.
Qed.
End Qz1c1.

Module Qz1c2.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qze0 Qze7 Qz173 Qzc Qz10 Qz55 Qz11 Qz5 Qz1 Qz3 Qz81 Qze3 Qzf.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Definition block_body:=function_body guestFn_execute_block.
Definition tx_guard:exp 64:=Cmp Less (loc "i") (loc "ntx").
Definition tx_call:prog 64:=Call(Some(None,None))(strlit "process_transaction")[loc "tx";loc "i"].
Definition tx_advance:prog 64:=Assign Local (strlit "i") (increment (strlit "i")(n2w 1)).
Definition scaled_index:exp 64:=Panop Mul [loc "i";Const(n2w 16)].
Definition decode_args:list(exp 64):=[panLang.Load One(Op Add [loc "ptxs";scaled_index]);
panLang.Load One(Op Add [loc "ptxs";scaled_index;Const(n2w 8)])].
Definition tx_cont:=Seq Skip (Seq tx_call (Seq Skip tx_advance)).
Definition tx_iteration:=DecCall(strlit "tx") One (strlit "decode_transaction") decode_args tx_cont.
Definition tx_loop:=While tx_guard tx_iteration.
Definition tx_loop_tail:=match declaration_named (strlit "ptxs") block_body with
| Some(Dec _ _ _ (Dec _ _ _ (Seq _ q)))=>q | _=>Skip end.
Definition tx_loop_mark (p:prog 64):=match p with
| Seq (While _ (DecCall _ _ f _ _)) _=>bool_decide(f=strlit "decode_transaction") | _=>false end.



Lemma completed_tx_call {F} (s t:state 64 F) k :
code s=guest_table -> evaluate(tx_call,s)=(None,t) ->
source_work statement_steps tx_call s=Some k ->
exists (entry z:state 64 F) ret j, evaluate(tx_body,entry)=(Some(panSem.Return ret),z) /\
memaddrs entry=memaddrs s /\ memory_globals entry=memory_globals s /\ memory_globals t=memory_globals z /\
code entry=guest_table /\ source_work statement_steps tx_body entry=Some j /\ reached tx_call s tx_body entry /\ k=3+j.
Proof.
intros C E W;unfold tx_call in E,W;rewrite evaluate_eqn in E;cbn [evaluate_body] in E.
rewrite source_work_unfold in W;cbn [work_layer] in W;unfold call_work in W.
destruct (extra.OPT_MMAP _ _) as [vs|] eqn:Args;[|discriminate E].
destruct (lookup_code _ _ _) as [[pc [ls rt]]|] eqn:L;[|discriminate E].
assert (Fn:FLOOKUP guest_table(strlit "process_transaction")=Some([(strlit "tx",One);(strlit "index",One)],(tx_body,One))) by (vm_compute;reflexivity).
pose proof(mapped_body s _ _ _ _ _ _ _ _ C Fn L) as ->.
destruct (clock s=?0) eqn:Clock;[discriminate E|];rewrite fix_clock_evaluate in E.
set(entry:=set_locals ls (dec_clock s)) in *.
destruct(evaluate(tx_body,entry)) as [[r|] z] eqn:B;[destruct r|];try discriminate E.
destruct(source_work_total statement_steps tx_body entry) as (j & J);rewrite J in W.
destruct(negb _) in E;[discriminate E|];injection E as <-.
assert (Enter:entry_call s (strlit "process_transaction") [loc "tx";loc "i"] tx_body ls rt) by (exists vs;split;[exact Args|split;[exact L|apply N.eqb_neq,Clock]]).
assert (R:reached tx_call s tx_body entry) by (eapply reached_child;[apply reached_root|exact (called_run _ _ _ _ _ _ _ Enter)]).
exists entry,z,v,j;split;[exact B|];split;[reflexivity|];split;[reflexivity|];split;[reflexivity|];split;[exact C|];split;[exact J|];split;[exact R|];injection W as <-;change (3+(j+0)=3+j);lia.
Qed.

Lemma completed_tx_cont {F} (s t:state 64 F) k :
code s=guest_table -> evaluate(tx_cont,s)=(None,t) ->
source_work statement_steps tx_cont s=Some k ->
exists (entry z:state 64 F) ret j, evaluate(tx_body,entry)=(Some(panSem.Return ret),z) /\
memaddrs entry=memaddrs s /\ memory_globals entry=memory_globals s /\ memory_globals t=memory_globals z /\
code entry=guest_table /\ source_work statement_steps tx_body entry=Some j /\ reached tx_cont s tx_body entry /\ k=12+j.
Proof.
intros C E W;unfold tx_cont in E,W.
assert (Sk:forall u:state 64 F,evaluate(Skip,u)=(None,u)) by (intro u;rewrite evaluate_eqn;reflexivity).
rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite fix_clock_evaluate,Sk,evaluate_eqn in E.
cbn [evaluate_body] in E;rewrite fix_clock_evaluate in E.
rewrite source_work_unfold in W;cbn [work_layer] in W;rewrite Sk in W.
destruct(evaluate(tx_call,s)) as [[r|] u] eqn:Call;[discriminate E|].
rewrite Sk in W;rewrite <-source_work_unfold in W.
destruct(source_work_total statement_steps tx_call s) as (j & J);rewrite J in W.
destruct(completed_tx_call _ _ _ C Call J) as (entry & z & ret & h & B & EntryDom & InMem & OutMem & Code & H & Rc & ->).
rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite fix_clock_evaluate,Sk,evaluate_eqn in E;cbn [tx_advance evaluate_body] in E.
destruct(eval u _) as [v|];[|discriminate E];destruct(is_valid_value _ _ _ _);[|discriminate E];injection E as <-.
assert (CallReached:reached tx_cont s tx_call s).
{ eapply reached_child;[eapply reached_child;[apply reached_root|exact (seq_right_run _ _ _ _ (Sk s))]|apply seq_left_run]. }
pose proof (reached_trans _ _ _ _ _ _ CallReached Rc) as EntryReached.
exists entry,z,ret,h;repeat (split;[assumption|]);injection W as <-;change (1+(1+(1+((3+h)+(1+(1+4)))))=12+h);lia.
Qed.

Definition iteration_overhead:=statement_steps tx_iteration+12.
Theorem completed_tx_iteration {F} (s t:state 64 F) k :
code s=guest_table -> evaluate(tx_iteration,s)=(None,t) ->
source_work statement_steps tx_iteration s=Some k ->
exists (decode decode_end entry z:state 64 F) tx ret d j,
evaluate(function_body guestFn_decode_transaction,decode)=(Some(panSem.Return tx),decode_end) /\
source_work statement_steps (function_body guestFn_decode_transaction) decode=Some d /\
memaddrs entry=memaddrs s /\ memaddrs decode=memaddrs s /\ code decode=code s /\ memory_globals decode=memory_globals s /\ memory_globals entry=memory_globals decode_end /\
memory_globals t=memory_globals z /\ evaluate(tx_body,entry)=(Some(panSem.Return ret),z) /\ code entry=guest_table /\
source_work statement_steps tx_body entry=Some j /\ reached tx_iteration s tx_body entry /\ k=iteration_overhead+d+j.
Proof.
intros C E W;unfold tx_iteration in E,W;rewrite evaluate_eqn in E;cbn [evaluate_body] in E.
rewrite source_work_unfold in W;cbn [work_layer] in W;unfold call_work in W.
destruct(extra.OPT_MMAP _ _) as [vs|] eqn:Args;[|discriminate E].
destruct(lookup_code _ _ _) as [[pc [ls rt]]|] eqn:L;[|discriminate E].
assert (Fn:FLOOKUP guest_table(strlit "decode_transaction")=Some([(strlit "p",One);(strlit "len",One)],(function_body guestFn_decode_transaction,One))) by (vm_compute;reflexivity).
pose proof(mapped_body s _ _ _ _ _ _ _ _ C Fn L) as ->.
destruct(clock s=?0) eqn:Clock;[discriminate E|];rewrite fix_clock_evaluate in E.
set(decode:=set_locals ls (dec_clock s)) in *.
destruct(evaluate(function_body guestFn_decode_transaction,decode)) as [[r|] z] eqn:B;[destruct r|];try discriminate E.
destruct (_ && _)%bool eqn:Shapes;[|discriminate E].
lazymatch type of E with context[evaluate(tx_cont,?st)]=>set(cont:=st) in * end.
destruct(evaluate(tx_cont,cont)) as [o u] eqn:T;injection E as -> <-.
destruct(source_work_total statement_steps (function_body guestFn_decode_transaction) decode) as (d & D);rewrite D in W.
destruct(source_work_total statement_steps tx_cont cont) as (h & H);rewrite H in W.
assert (Cc:code cont=guest_table) by (change(code z=guest_table);rewrite (evaluate_code_invariant _ _ _ _ B);exact C).
destruct(completed_tx_cont _ _ _ Cc T H) as (entry & last & ret & j & Run & EntryDom & InMem & OutMem & Code & J & Rc & ->).
assert (Me:memaddrs entry=memaddrs s) by (rewrite EntryDom;exact(proj1(evaluate_invariants _ _ _ _ B))).
assert (Enter:entry_call s (strlit "decode_transaction") decode_args (function_body guestFn_decode_transaction) ls rt)
by (exists vs;split;[exact Args|split;[exact L|apply N.eqb_neq,Clock]]).
apply Bool.andb_true_iff in Shapes as [Sh Rt];apply bool_decide_spec in Sh,Rt.
assert (Cont:reached tx_iteration s tx_cont cont) by
(eapply reached_child;[apply reached_root|eapply continuation_run;[exact Enter|exact B|exact Sh|exact Rt]]).
pose proof (reached_trans _ _ _ _ _ _ Cont Rc) as EntryReached.
exists decode,z,entry,last,v,ret,d,j;repeat (split;[assumption || reflexivity|]);injection W as <-;change (statement_steps tx_iteration+(d+(12+j))=iteration_overhead+d+j);unfold iteration_overhead;lia.
Qed.

Import Qz1b4 Qz73.
Lemma tx_iteration_flow {F}:@ordinary_run F tx_iteration.
Proof. apply (handler_flow_sound 16);vm_compute;reflexivity. Qed.

(** The two lists align each transaction's evaluation with the cost of decoding it. *)
Inductive block_transactions {F}:state 64 F -> state 64 F -> list N -> list N -> Prop:=
| transactions_finished s:eval s tx_guard=Some(ValWord(n2w 0)) -> block_transactions s s [] []
| transactions_stepped (s u t decode dz entry z:state 64 F) tx ret d j decoded processed :
enters_loop tx_guard s=true -> evaluate(tx_iteration,dec_clock s)=(None,u) ->
evaluate(function_body guestFn_decode_transaction,decode)=(Some(panSem.Return tx),dz) ->
source_work statement_steps (function_body guestFn_decode_transaction) decode=Some d ->
memaddrs entry=memaddrs s -> memaddrs decode=memaddrs s -> code decode=code s -> memory_globals decode=memory_globals s -> memory_globals entry=memory_globals dz -> memory_globals u=memory_globals z ->
evaluate(tx_body,entry)=(Some(panSem.Return ret),z) -> code entry=guest_table ->
source_work statement_steps tx_body entry=Some j ->
reached tx_iteration (dec_clock s) tx_body entry ->
block_transactions u t decoded processed -> block_transactions s t (d::decoded) (j::processed).

Definition loop_total decoded processed:=
4+(4+iteration_overhead)*N.of_nat(List.length decoded)+fold_right N.add 0 decoded+fold_right N.add 0 processed.
Lemma tx_loop_run {F} (s t:state 64 F) r k :
code s=guest_table -> evaluate(tx_loop,s)=(r,t) -> source_work statement_steps tx_loop s=Some k ->
ordinary_exit r /\ (r=None -> exists decoded processed,block_transactions s t decoded processed /\ k=loop_total decoded processed).
Proof.
remember (clock s) as fuel eqn:Rank;revert s t r k Rank.
induction fuel as [fuel IH] using (well_founded_induction N.lt_wf_0);intros s t r k -> C E W.
unfold tx_loop in E,W;rewrite evaluate_eqn in E;cbn [evaluate_body] in E.
rewrite source_work_unfold in W;cbn [work_layer] in W;unfold enters_loop in W.
destruct(eval s tx_guard) as [[[w]| | ]|] eqn:Guard;try solve [injection E as <- <-;split;[exact I|discriminate]].
destruct (bool_decide(w=n2w 0)) eqn:Z;cbn [negb] in E,W.
- apply bool_decide_spec in Z;subst w;injection E as <- <-;injection W as <-;split;[exact I|intros _;exists [],[];split;[constructor;exact Guard|reflexivity]].
- destruct (clock s=?0) eqn:Clock;[injection E as <- <-;split;[exact I|discriminate]|].
rewrite fix_clock_evaluate in E;destruct (evaluate(tx_iteration,dec_clock s)) as [[v|] u] eqn:Run.
{ pose proof(tx_iteration_flow _ _ _ Run) as Exit;destruct v;try contradiction;injection E as <- <-;split;try exact I;discriminate. }
cbn [negb andb repeats_loop] in W;rewrite <-source_work_unfold in W.
destruct (source_work_total statement_steps tx_iteration (dec_clock s)) as (j & J).
destruct (source_work_total statement_steps tx_loop u) as (rest & H).
fold tx_loop in W;rewrite J,H in W;injection W as <-.
pose proof(evaluate_clock _ _ _ _ Run) as Less;cbn [clock dec_clock set_clock] in Less;apply N.eqb_neq in Clock.
destruct (IH (clock u) ltac:(lia) u t r rest eq_refl (eq_trans (evaluate_code_invariant _ _ _ _ Run) C) E H) as (Exit & Rec);split;[exact Exit|intro NoneR].
destruct (completed_tx_iteration (dec_clock s) u j C Run J) as
(decode & dz & entry & z & tx & ret & d & h & D & DW & EntryDom & Dom & DecCode & Begin & Middle & End & Tx & Code & TW & EntryReached & ->).
destruct (Rec NoneR) as (decoded & processed & Tail & Cost).
exists (d::decoded),(h::processed);split.
+ econstructor;[unfold enters_loop;rewrite Guard,Z;apply N.eqb_neq in Clock;rewrite Clock;reflexivity|exact Run|exact D|exact DW|exact EntryDom|exact Dom|exact DecCode|exact Begin|exact Middle|exact End|exact Tx|exact Code|exact TW|exact EntryReached|exact Tail].
+ change (4+((iteration_overhead+d+h)+rest)=loop_total (d::decoded) (h::processed));rewrite Cost;unfold loop_total;cbn [List.length fold_right];rewrite Nat2N.inj_succ;nia.
Qed.


Import Qzf7 Qz167.
End Qz1c2.

Module Qz1c3.
Import Base Classical.
Import words alignment.
Import finite_map.
Import extra.
Import option.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1c1 Qz1c0 Qz9f Qz63 Qz3 Qz5 Qz18 Qz8f Qza1 Qz1bf Qz1 Qzd4 Qz81 Qze0 Qz173 Qz1c2 Qzf0 Qzf7.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Definition allocate_output:prog 64:=Call(Some(Some(Global,strlit "bo"),None))(strlit "alloc")[Const(n2w 88)].
Definition clear_output:prog 64:=Call(Some(None,None))(strlit "memzero")[Var Global(strlit "bo");Const(n2w 88)].
Definition output_tail:=match block_body with Dec _ _ _ (Dec _ _ _ (Seq _ (Seq _ q)))=>q|_=>Skip end.
Definition output_init:=Seq allocate_output (Seq clear_output output_tail).
Definition alloc_output_mark(p:prog 64):=match p with Seq(Call(Some(Some(Global,k),None)) f _) _=>
bool_decide(k=strlit "bo" /\ f=strlit "alloc")|_=>false end.
End Qz1c3.

Module Qz1c4.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem.
Import Ast GasLimit.
Import Qz1 Qze4 Qz8c Qz4c Qzd4 Qz67 Qz3 Qz5 Qze6 Qz55 Qze5.
Open Scope N_scope.

Definition header_load key off : exp 64 := panLang.Load One (increment key (n2w off)).









Lemma unequal_guard_false {F} (s:state 64 F) a b left :
eval s a=Some(ValWord left) -> eval s (Cmp NotEqual a b)=Some(ValWord(n2w 0)) ->
eval s b=Some(ValWord left).
Proof.
intros A;cbn [eval];rewrite A;destruct (eval s b) as [[[right]| | ]|];try discriminate.
cbn [word_cmp];destruct (decide (left=right)) as [->|D];[reflexivity|].
cbn [ValWord];destruct (bool_decide (left=right)) eqn:Eq;[apply bool_decide_spec in Eq;contradiction|discriminate].
Qed.



(** The same header cell must survive from validation to the final check;
    the natural totals must still fit their 64-bit counter slots. *)
End Qz1c4.

Module Qz1c5.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast GasLimit.
Import Qz8f Qzf0 Qz1c3 Qzf7 Qz1c4 Qz1c2 Qze0 Qz173 Qzd4 Qz81 Qz1 Qz3 Qze4 Qz8c Qz5 Qz67 Qzdf Qz5c Qze3 Qz4c.
Open Scope N_scope.
Local Opaque guest_table evaluate.



Lemma output_read_pointer {F} (s:state 64 F) off v:
eval s (gas_load (strlit "bo") off)=Some(ValWord v) ->
exists bo,FLOOKUP(globals s)(strlit "bo")=Some(ValWord bo) /\gas_cell s bo off=panSem.Word v.
Proof.
intro L;pose proof L as E;unfold gas_load in E;cbn [eval] in E.
destruct(eval s (gas_addr (strlit "bo") off)) as [[[ptr]| |]|] eqn:A;try discriminate E.
destruct(addition_inputs _ _ _ _ A) as (bo & k & B & K & _).
exists bo;split;[exact B|eapply read_cell_word;[apply gas_address_eval;exact B|exact L]].
Qed.
Lemma scalar_load_word {F} (s:state 64 F) e v:eval s (panLang.Load One e)=Some v ->exists w,v=ValWord w.
Proof.
cbn [eval];destruct(eval s e) as [[[p]| |]|];try discriminate.
cbn [ValWord mem_load mem_load_f];destruct(is_wf_shape _ _);try discriminate;
destruct(classical_dec _);try discriminate;destruct(memory s p) as [w];intros [= <-];exists w;reflexivity.
Qed.








Lemma global_call_locals {F} k f es (s t:state 64 F):
evaluate(Call(Some(Some(Global,k),None)) f es,s)=(None,t) ->locals t=locals s.
Proof.
rewrite evaluate_eqn;cbn [evaluate_body];destruct(extra.OPT_MMAP _ _);try discriminate;
destruct(lookup_code _ _ _) as [[pc [ls sh]]|];try discriminate;
destruct(clock s=?0);try discriminate;rewrite fix_clock_evaluate;
destruct(evaluate(pc,_)) as [[r|] z];[destruct r|];try discriminate;
destruct(negb _);try discriminate;destruct(is_valid_value _ _ _ _);[intros [= <-];reflexivity|discriminate].
Qed.
End Qz1c5.

Module Qz1c6.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qze3 Qze7 Qz1c5 Qz1c4 Qz1c2 Qz173 Qze0 Qz81 Qzf7 Qz5 Qz1 Qzf0 Qz8f Qz3.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Definition attempt_body:=function_body guestFn_run_attempt.
Definition before_call name (p:prog 64):=match p with
|Seq (panLang.Call (Some(None,None)) f _) _=>bool_decide(f=strlit name)|_=>false end.
Definition checked_suffix name p:=match prefix_target (before_call name) [] p with Some q=>q|_=>panLang.Skip end.
Definition validation_site:=checked_suffix "validate_header" attempt_body.
Definition environment_setup:=match validation_site with Seq _ q=>q|_=>panLang.Skip end.
Definition validation_call:prog 64:=panLang.Call(Some(None,None))(strlit "validate_header")[loc "parent";loc "hdr"].
Example attempt_validation:prefix_target(before_call "validate_header") [] attempt_body=Some(Seq validation_call environment_setup).
Proof. reflexivity. Qed.
Definition setup_after_alloc:=match environment_setup with Seq _ (Seq _ q)=>q|_=>panLang.Skip end.
Definition env_alloc:prog 64:=panLang.Call(Some(Some(Global,strlit "be"),None))(strlit "alloc")[Const(n2w 120)].
Example setup_shape:environment_setup=Seq panLang.Skip (Seq env_alloc setup_after_alloc).
Proof. reflexivity. Qed.
Definition exec_call:prog 64:=panLang.Call(Some(None,None))(strlit "execute_block")[loc "si";loc "hdr"].
Definition exec_tail:=match checked_suffix "execute_block" setup_after_alloc with Seq _ q=>q|_=>panLang.Skip end.



Import asm.
Import Qz4c Qz8c Qzd4.


Definition header_body:=function_body guestFn_validate_header.








Lemma returning_sequence {F} p q (s t:state 64 F) ret:
falls_through p=true ->evaluate(Seq p q,s)=(Some(panSem.Return ret),t) ->
exists u,evaluate(p,s)=(None,u) /\evaluate(q,u)=(Some(panSem.Return ret),t).
Proof.
intros Fall E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite fix_clock_evaluate in E.
destruct(evaluate(p,s)) as [[out|] u] eqn:B;[injection E as -> _;exact(False_rect _ (falls_through_sound p Fall _ _ _ B))|eauto].
Qed.




Import Qze4 Qzd4.









Import GasLimit.
End Qz1c6.

Module Qz1c7.
Import Base Classical.
Import words.
Import lemmas.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters SourceSemantics.
Import Qz1c2 Qz1 Qz26 Qz41 Qz5e Qz16 Qz18 Qz81 Qzf7 Qzc Qz10.
Open Scope N_scope.
Definition transaction_rank {F}:state 64 F -> N:=index_rank (strlit "ptxs") (strlit "i") 16 1.

Lemma transaction_rank_step {F} (s u:state 64 F) :
memaddrs s=ordinaryDomain -> evaluate(tx_iteration,dec_clock s)=(None,u) ->
transaction_rank u<transaction_rank s.
Proof.
intros Dom Run.
set (base:=strlit "ptxs");set (key:=strlit "i").
assert (Read:head_read tx_iteration=Some(false,indexed_address base key 16)) by reflexivity.
destruct(head_read_active _ _ _ _ _ _ Read Run (or_introl eq_refl)) as (v & V).
destruct(loaded_inside _ _ (dec_clock s) _ Dom V) as (w & A & Inside).
destruct(indexed_inputs _ _ _ _ _ A) as (p & i & P & I & Eq);injection Eq as ->.
pose proof(nested_stride_sound base tx_iteration 0 eq_refl (dec_clock s) p P) as B.
pose proof(nested_stride_sound key tx_iteration 1 eq_refl (dec_clock s) i I) as J.
rewrite Run,(proj1 WORD_ADD_0) in B;rewrite Run in J.
unfold transaction_rank,index_rank;fold base key.
rewrite (indexed_eval _ _ _ _ _ 16 B J),indexed_addr_advance.
unfold dec_clock in A;rewrite eval_set_clock in A;rewrite A.
apply arena_rank_decreases;[split;reflexivity || discriminate|exact Inside].
Qed.




Lemma reached_domain {F} root (s:state 64 F) p t :
reached root s p t -> memaddrs t=memaddrs s.
Proof.
intro R;induction R;[reflexivity|];rewrite <-IHR;destruct H;try reflexivity;
match goal with E:evaluate(_,?st)=(_,?z) |- _=>exact (proj1(evaluate_invariants _ _ _ _ E)) end.
Qed.

Definition transaction_capacity:=(heapEnd-sourceBase+15)/16.
Lemma transaction_rank_cap {F} (s:state 64 F):transaction_rank s<=transaction_capacity.
Proof.
unfold transaction_rank,index_rank,transaction_capacity.
destruct (eval s _) as [[[w]| | ]|];try lia.
unfold arena_rank;apply N.Div0.div_le_mono;lia.
Qed.
Example transaction_capacity_value:transaction_capacity=1944059871.
Proof. vm_compute;reflexivity. Qed.
End Qz1c7.

Module Qz1c8.
Import Base.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qz2c Qzec Qzed Qzc Qz10 Qz11 Qz1 Qz3 Qz5 Qz8f Qzde.
Open Scope N_scope.
Import finite_map.
Import extra.
Import panProps.
Import Qz178 Qzfb Qz176 Qz177 Qze0 Qzfc Qz18.





Definition call_event_rate:=(access_prefix_cap-1+83+4+48+99)/100.



(** The event includes instruction selection, the dispatch route and the
    nullary wrapper. The residual is exactly the work of the opcode suffix
    following its access charge. *)
End Qz1c8.

Module Qz1c9.
Import Base.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panSem.
Import Ast GasLimit.
Import Qz1c8 Qz176 Qz178 Qz177 Qz1bd Qz1b3 Qz1b0 Qz1a9 Qz1b9 Qz1b4 Qz18 Qzc Qz10 Qz3 Qz8c Qz2c Qzec Qz1 Qz54 Qzfc Qze0.
Open Scope N_scope.

Definition access_opcode (b:word 8):=(w2n b=?244) || (w2n b=?250).
Definition priced_event e:=match e with opcode_returned b _=>access_opcode b | _=>false end.





(** Each billed row identifies the dispatched function and its charge_gas
    evaluation in the opcode's entry state. Other events keep their entire
    measured work in the residual. *)
Inductive access_row {F} (s t:state 64 F) : frame_event -> N -> N -> N -> Prop :=
| other_access_row e : priced_event e=false -> event_step s t e -> access_row s t e 0 0 (event_work e)
| paid_access_row b j pc z rv f paid next inner before after fee prefix remainder (suffix:state 64 F) :
access_opcode b=true ->
let at_call:=frame_call_state (before_selection s) pc in let entry:=dispatch_entry at_call (w2w b) in
eval s (gas_load(strlit "ev")0)=Some pc -> eval at_call frame_opcode_fetch=Some(ValWord(w2w b)) ->
evaluate(dispatcher,entry)=(Some(panSem.Return rv),z) -> state_frame t=state_frame z ->
source_work statement_steps dispatcher entry=Some j ->
(f=guestFn_op_staticcall \/ f=guestFn_op_delegatecall) ->
access_debit (function_body f) (set_locals FEMPTY (dec_clock entry)) paid next inner before after fee ->
caller_path after_fee_mark (after_access(function_body f)) suffix (function_body f) (set_locals FEMPTY (dec_clock entry)) ->
source_work statement_steps (after_access(function_body f)) suffix=Some remainder ->
48+j=prefix+remainder -> prefix<=call_event_rate*w2n fee ->
access_row s t (opcode_returned b j) (w2n fee) prefix remainder.



Inductive access_trace {F}:state 64 F -> state 64 F -> list frame_event -> list N -> list N -> list N -> Prop :=
| access_end s:access_trace s s [] [] [] []
| access_next s u t e es fee prefix rest fees prefixes rests:
access_row (dec_clock s) u e fee prefix rest -> evaluate(frame_iteration,dec_clock s)=(None,u) ->
access_trace u t es fees prefixes rests -> access_trace s t (e::es) (fee::fees) (prefix::prefixes) (rest::rests).
End Qz1c9.

Module Qz1ca.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import asm.
Import Qze0 Qz81 Qzdf Qz8c Qzd4 Qz50 Qzd1 Qz51 Qz68 Qz5c Qz3 Qz1.
Open Scope N_scope.
Local Opaque evaluate.
Definition depth_cut (p:prog 64):=match p with Seq (If _ _ _) _=>true|_=>false end.
Definition depth_keys:=List.map strlit ["gas";"reservoir"].
Definition depth_target:=match prefix_target depth_cut depth_keys (function_body guestFn_generic_call) with
| Some p=>p | None=>panLang.Skip end.
Definition refund_slot off key:=panLang.Store (gas_addr(strlit "ev")off)
(Op Add [gas_load(strlit "ev")off; Var Local(strlit key)]).
Definition depth_parts:=match depth_target with Seq (If g (Seq _ (Seq _ tail)) panLang.Skip) q=>(g,tail,q)
| _=>(panLang.Const(n2w 0),panLang.Skip,panLang.Skip) end.
Definition depth_refund tail:=Seq (refund_slot 64 "gas") (Seq (refund_slot 72 "reservoir") tail).



Definition literal_one (e:exp 64):=match e with panLang.Const w=>bool_decide(w=n2w 1)|_=>false end.
Lemma launch_returns_one {F} (s t:state 64 F) v :
evaluate(snd depth_parts,s)=(Some(panSem.Return v),t) -> v=ValWord(n2w 1).
Proof.
apply (all_returns_sound literal_one (fun v=>v=ValWord(n2w 1))).
- intros e T st x E;destruct e;try discriminate T;apply bool_decide_spec in T;subst;injection E;auto.
- reflexivity.
Qed.




Lemma refund_effect {F} (s t:state 64 F) off key :
evaluate(refund_slot off key,s)=(None,t) ->
exists ev a b,FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) /\ has_word s (strlit key) b /\
gas_cell s ev off=panSem.Word a /\ gas_cell t ev off=panSem.Word(a+b)%w /\
(forall x,x<>(ev+n2w off)%w -> memory t x=memory s x).
Proof.
intro E;destruct(stored_value _ _ _ _ E) as (v & V).
destruct(addition_inputs _ _ _ _ V) as (a & b & A & B & ->).
destruct(FLOOKUP(globals s)(strlit "ev")) as [[[ev]|fs|tag fs]|] eqn:P;
try solve [unfold gas_load,gas_addr in A;cbn [eval extra.OPT_MMAP] in A;rewrite P in A;discriminate].
exists ev,a,b;split;[reflexivity|split;[exact B|]].
pose proof(gas_address_eval s _ ev off P) as Addr.
split;[exact(read_cell_word _ _ _ _ Addr A)|exact(proj2(stored_word _ _ _ _ _ _ Addr V E))].
Qed.

(** A zero result from generic_call executes both repayment stores. The
    resulting state is the entry to the remaining refund and stack updates. *)
End Qz1ca.

Module Qz1cb.
Import Base.
Import words.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1ca Qzfc Qze0 Qzc Qz10 Qz11 Qz3 Qz81 Qz18 Qzc7 Qz80 Qzcf Qz106.
Open Scope N_scope.


Definition reject_branch:=depth_refund(snd(fst depth_parts)).


Import Qzf7 Qz1c7.


Local Opaque statement_steps evaluate source_work function_body.
End Qz1cb.

Module Qz1cc.
Import Base.
Import string.
Import words.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1cb Qz178 Qzf9 Qz177 Qz176 Qzfc Qz3 Qze0 Qzc Qz10 Qz11 Qz18 Qzc7 Qz80 Qzcf Qz106.
Open Scope N_scope.
Definition started_mark (p:prog 64):=match p with DecCall _ _ f _ _=>bool_decide(f=strlit "generic_call")|_=>false end.
Definition started_prefix p:=before_mark started_mark p.
Definition started_parts p:=match prefix_target started_mark [] p with Some(DecCall _ _ _ args q)=>(args,q)|_=>([],Skip) end.
Import extra.
Import finite_map.
Import Qz81 Qzf7 Qz1c7.
Definition started_site p:=let '(args,q):=started_parts p in DecCall(strlit "started") One (strlit "generic_call") args q.




Definition before_generic_cap:=9942929155795913808849599892253760723394554302685421378526551.





Local Opaque evaluate source_work.
End Qz1cc.

Module Qz1cd.
Import Base.
Import string.
Import words.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1cb Qz178 Qzf9 Qz177 Qz176 Qzfc Qz3 Qze0 Qzc Qz10 Qz11 Qz18 Qzc7 Qz80 Qzcf Qz106.
Open Scope N_scope.
Import finite_map.
Import Qz5 Qz1cc Qz81 Qzf7 Qz1c7.
Local Opaque evaluate source_work guest_table function_body.
Lemma generic_body_lookup (vs:list(panSem.v 64)) b ls rt :
lookup_code guest_table (strlit "generic_call") vs=Some(b,(ls,rt)) -> b=function_body guestFn_generic_call.
Proof.
unfold lookup_code.
assert(D:exists ps,FLOOKUP guest_table (strlit "generic_call")=Some(ps,(function_body guestFn_generic_call,One))).
{ eexists;vm_compute;reflexivity. }
destruct D as (ps & D);rewrite D;destruct (_ && _)%bool;[congruence|discriminate].
Qed.

Definition launch_overhead:=before_generic_cap+51.
End Qz1cd.

Module MessageFields.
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
Definition local_arg name : exp 64:=Var Local(strlit name).
Definition parent_load off:exp 64:=panLang.Load One (Qz1.increment (strlit "pm") (n2w off)).
Definition first_fields:list (N*exp 64):=[(0,parent_load 0);(8,parent_load 8);(16,local_arg "caller");(24,local_arg "target");(32,local_arg "current_target")].
Definition payload_fields:list (N*exp 64):=[(88,local_arg "data");(96,local_arg "data_n");(104,local_arg "code_address");(112,local_arg "code");(120,local_arg "code_n")].
Fixpoint write_fields (fields:list(N*exp 64)) (tail:prog 64):=
match fields with []=>tail|(k,e)::rest=>Seq (Store (message_slot k) e) (write_fields rest tail) end.
Definition scalar_args:=List.map strlit ["caller";"target";"current_target";"data";"data_n";"code_address";"code";"code_n"].
Definition scalar_inputs {F} (s:state 64 F):=forall key,List.In key scalar_args -> exists w,has_word s key w.
Definition narrow_arg (e:exp 64):Prop:=match e with
|panLang.Load One _=>True |Var Local key=>List.In key scalar_args|_=>False end.
Lemma narrow_store_frame {F} (s t:state 64 F) m off rhs :
has_word s (strlit "m") m -> scalar_inputs s -> narrow_arg rhs ->
evaluate(Store (message_slot off) rhs,s)=(None,t) ->
forall a,a<>(m+n2w off)%w -> memory t a=memory s a.
Proof.
intros M Scalar Narrow E;destruct rhs;cbn [narrow_arg] in Narrow;try contradiction.
- destruct v;try contradiction;destruct (Scalar _ Narrow) as (val & V);exact (proj2(proj2(local_store_frame s t m _ val off M V E))).
- destruct s0;try contradiction;exact (copy_slot_other _ _ _ _ _ (increment_eval s _ _ _ M) E).
Qed.
Lemma written_fields_return {F} fields tail (s t:state 64 F) m ret :
has_word s (strlit "m") m -> scalar_inputs s -> List.Forall (fun f=>narrow_arg (snd f)) fields ->
evaluate(write_fields fields tail,s)=(Some(panSem.Return ret),t) ->
exists u,locals u=locals s /\
(forall a,protected_field m a (List.map fst fields) -> memory u a=memory s a) /\
evaluate(tail,u)=(Some(panSem.Return ret),t).
Proof.
revert s;induction fields as [|[off rhs] rest IH];intros s M Scalar Types Run.
- exists s;auto.
- inversion Types as [|? ? Head Tail];subst.
destruct (return_after_store _ _ _ _ _ _ Run) as (v & Step & Next).
destruct (store_keeps_bindings _ _ _ _ Step) as (Loc & _).
assert (Mv:has_word v (strlit "m") m) by (unfold has_word;rewrite Loc;exact M).
assert (Sv:scalar_inputs v) by (intros key K;destruct (Scalar key K) as (w & Val);exists w;unfold has_word;rewrite Loc;exact Val).
destruct (IH v Mv Sv Tail Next) as (u & Lu & Frame & End).
exists u;split;[congruence|split;[|exact End]];intros a Out;rewrite Frame.
+ exact (narrow_store_frame _ _ _ _ _ M Scalar Head Step a (Out off (or_introl eq_refl))).
+ intros k In;apply Out;right;exact In.
Qed.
Definition message_middle tail:prog 64:=
Seq (Store (message_slot 40) (local_arg "gas")) (Seq (Store (message_slot 48) (local_arg "reservoir"))
(Seq (Store (message_slot 56) (local_arg "value")) (write_fields payload_fields tail))).
Example checked_message_program : message_program=write_fields first_fields (message_middle depth_program).
Proof. reflexivity. Qed.
Lemma payload_types : List.Forall (fun f=>narrow_arg (snd f)) payload_fields.
Proof. repeat apply List.Forall_cons;try apply List.Forall_nil;cbn;auto 12. Qed.
Lemma first_types : List.Forall (fun f=>narrow_arg (snd f)) first_fields.
Proof. repeat apply List.Forall_cons;try apply List.Forall_nil;cbn;auto 12. Qed.
Lemma message_quad_frame {F} (s t:state 64 F) m a b c d :
has_word s (strlit "m") m -> FLOOKUP(locals s)(strlit "value")=Some(quad a b c d) ->
evaluate(Store (message_slot 56) (local_arg "value"),s)=(None,t) ->
forall x,protected_field m x [56;64;72;80] -> memory t x=memory s x.
Proof.
intros M V E x Out;rewrite (store_coefficient_effect s t (message_slot 56) (local_arg "value") m 56 a b c d (increment_eval s _ _ _ M) V E x).
assert (D0:=Out 56 ltac:(cbn;auto));assert (D1:=Out 64 ltac:(cbn;auto));assert (D2:=Out 72 ltac:(cbn;auto));assert (D3:=Out 80 ltac:(cbn;auto)).
cbn [limb_writes written_value];repeat match goal with |- context [if decide ?P then _ else _]=>destruct (decide P) ;[contradiction|] end;reflexivity.
Qed.

Definition message_arguments {F} (s:state 64 F) gas bank :=
scalar_inputs s /\ has_word s (strlit "gas") gas /\ has_word s (strlit "reservoir") bank /\
(exists a b c d,FLOOKUP (locals s) (strlit "value")=Some(quad a b c d)) /\
exists transfer static disable,has_word s (strlit "transfer") transfer /\
has_word s (strlit "is_static") static /\ has_word s (strlit "disable_pre") disable.
End MessageFields.

Module Qz1cf.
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
Lemma new_message_block {F} (s t:state 64 F) fp sp ret :
code s=guest_table -> FLOOKUP (globals s) (strlit "scratch_ptr")=Some(ValWord sp) ->
FLOOKUP (globals s) (strlit "frame_mem_ptr")=Some(ValWord fp) -> w2n fp<=w2n sp ->
evaluate(function_body guestFn_msg_new_scratch,s)=(Some(panSem.Return ret),t) ->
exists m,ret=ValWord m /\ w2n fp<=w2n m /\ w2n m+176<=w2n sp /\
forall a,outside_allocation m 176 a -> memory t a=memory s a.
Proof.
intros C Sp Fp Ordered E.
destruct (returned_bind_state _ _ _ _ _ _ _ _ E) as (args & pc & ls & sh & value & u & v & A & L & Alloc & Body & ->).
injection A as <-;unfold lookup_code in L;rewrite C,scratch_lookup_sized in L;destruct (_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
pose proof (evaluate_code_invariant _ _ _ _ Alloc) as Cu.
apply (scratch_sized_return (n2w 176) _ _ _) in Alloc;[|exact C|reflexivity].
destruct Alloc as (p & low & S & F0 & Above & Room & -> & Mem & _).
change (FLOOKUP (globals s) (strlit "scratch_ptr")=Some(ValWord p)) in S;rewrite Sp in S;injection S as <-.
change (FLOOKUP (globals s) (strlit "frame_mem_ptr")=Some(ValWord low)) in F0;rewrite Fp in F0;injection F0 as <-.
set (m:=scratch_base (n2w 176) sp) in *;specialize (Room Ordered);change (w2n m+176<=w2n sp) in Room.
assert (Al:aligned 3 m=true) by (unfold m,scratch_base;change (n2w 0-n2w 8:word 64)%w with ((UINT_MAXw:word 64)<<3)%w;rewrite <-align_bitwise_and;apply aligned_align).
lazymatch type of Body with evaluate(_,?st)=_=>set (entry:=st) in Body end.
assert (M:has_word entry (strlit "m") m) by (unfold entry,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct (call_then_return _ _ _ _ _ _ Body) as (vs & p & lc & rt & rv & z & Args & Look & Clear & End).
cbn [extra.OPT_MMAP eval] in Args;rewrite M in Args;injection Args as <-.
destruct (clear_branch_call entry z m _ _ _ _ (eq_trans Cu C) Look Al ltac:(pose proof (w2n_lt sp);lia) Clear) as (_ & Clean).
pose proof (returned_expression _ _ _ _ End) as V;change (FLOOKUP (locals entry) (strlit "m")=Some ret) in V;rewrite M in V;injection V as <-.
apply return_local_state in End;subst v;exists m;repeat split;try assumption;try reflexivity.
intros a Out;change (memory z a=memory s a);rewrite Clean by exact Out;change (memory u a=memory s a);rewrite Mem;reflexivity.
Qed.
Lemma constructor_arguments {F} (s z:state 64 F) parent m gas bank :
message_arguments s gas bank ->
let next:=set_var (strlit "m") (ValWord m) (set_locals (locals (set_var (strlit "pm") (ValWord parent) s)) z) in
message_arguments next gas bank.
Proof.
intros (Sc & G & B & Q & tr & static & dis & T & S & D) next.
split.
- intros key In;destruct (Sc key In) as (w & Val);exists w.
unfold next,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE.
cbn [scalar_args List.map List.In] in In;repeat destruct In as [<-|In];try contradiction;exact Val.
- destruct Q as (a & b & c & d & V);split;[|split;[|split;[exists a,b,c,d|exists tr,static,dis;repeat split]]];
unfold next,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;assumption.
Qed.
End Qz1cf.

Module Qz1d0.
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
Import Qz3 Qz5 Qz1 Qza Qz1a Qz18 Qz2e Qz2f Qz1c Qz7 Qz9 Qz4 Qz19.
Import asm.
Import panLang.
Open Scope N_scope.

Import Qz77 Qz28 Qz20 Qz21 Qz27 Qz38 Qz37 Qz76.

Import Qz83 Qz7f Qzcf Qzc8 Qzc7 Qzc Qz10 Qz80.
Import Qz4d Qz67 Qz5c Qz8c Qz50.
Import Qz51 Qz68.
Import Qzd1.
Local Opaque evaluate.
Import Qzd2.


Import Qzd3.

Import Qzd4 Qz4a Qz4e Qz63 Qz9f Qzdd Qz42 Qz73.
Import alignment.
Local Opaque guest_table.

Import Qzde.

Import Qzf2.
Import Qz148 Qz149.
Import Qz106 Qz105 Qz26 Qz6 Qz7f Qzf0 Qzcb Qzb5.
Definition log_parts_after_repayment :=
match after_repayment with Dec _ _ _ (Dec _ _ _ (Dec _ _ _ (Dec _ _ _ (Seq (While g b) tail))))=>(g,b,tail)
| _=>(Const(n2w 0),panLang.Skip,panLang.Skip) end.
Definition log_loop_guard:=fst(fst log_parts_after_repayment).
Definition log_loop_body:=snd(fst log_parts_after_repayment).
Definition log_loop_tail:=snd log_parts_after_repayment.


Import Qz120 Qz2 Qz2a Qzcd.
Definition log_while:=While log_loop_guard log_loop_body.
Definition log_visits (n:word 64):=signed_index n-signed_index(n2w 0).
Lemma signed_variable_loop {F} (s:state 64 F) index_key bound body count price :
nested_stride index_key body=Some 1 -> framed bound body=true -> falls_through body=true ->
@fine_budget F statement_steps body price -> mapped s -> has_word s bound count ->
has_word s index_key (n2w 0) ->
let loop:=While (Cmp Less (Var Local index_key) (Var Local bound)) body in
Qzcb.work_at s loop (statement_steps loop+(statement_steps loop+price)*log_visits count).
Proof.
intros Stride Keeps Falls Paid M Count Start loop r t k E Nt W.
set (P:=fun (st:state 64 F) fuel=>mapped st /\ has_word st bound count /\
exists i,has_word st index_key i /\ fuel=signed_index count-signed_index i).
eapply (ranked_fine_work statement_steps (Cmp Less (Var Local index_key) (Var Local bound)) body P price);
[|split;[exact M|split;[exact Count|exists (n2w 0);auto]]|exact E|exact Nt|exact W].
intros st fuel flag res u (Ms & Nval & i & Ival & ->) G NZ Live B Good.
change (eval st (Cmp Less (Var Local index_key) (Var Local bound))=Some(ValWord flag)) in G.
cbn [eval] in G;rewrite Ival,Nval in G;cbn [word_cmp ValWord] in G;rewrite word_lt_Zs in G.
destruct (Z.ltb_spec (Zs i) (Zs count));[|injection G as <-;contradiction].
assert (Lt:signed_index i<signed_index count) by (pose proof (signed_index_Z i);pose proof (signed_index_Z count);lia).
split;[intros h Work;exact (Paid (dec_clock st) res u h Ms B Good Work)|].
destruct res as [res|];[destruct res;try lia;exfalso;exact (falls_through_sound body Falls _ _ _ B)|].
pose proof (nested_stride_sound index_key body 1 Stride (dec_clock st) i Ival) as Next;rewrite B in Next.
pose proof (signed_index_step i 1 (signed_index count) Lt ltac:(rewrite N.add_0_r;unfold signed_index;apply N.mod_lt;discriminate)) as Step.
exists (signed_index count-signed_index(i+n2w 1)%w);split;[lia|split;[exact (mapped_preserved _ _ _ _ B Ms)|]].
split;[unfold has_word;rewrite (framed_sound bound body Keeps _ _ _ B Logic.I);exact Nval|].
exists (i+n2w 1)%w;auto.
Qed.







Lemma list_field_value {F} (s:state 64 F) key p i w v :
has_word s key p -> gas_cell s p i=panSem.Word w ->
eval s (panLang.Load One (Qz1.increment key (n2w i)))=Some v -> v=ValWord w.
Proof.
intros Ptr M E;cbn [eval] in E;rewrite (Qz1.increment_eval s _ _ _ Ptr) in E.
cbn [ValWord mem_load mem_load_f is_wf_shape] in E;destruct (classical_dec _) in E;try discriminate E.
unfold gas_cell in M;rewrite M in E;injection E as <-;reflexivity.
Qed.
End Qz1d0.

Module Qz1d1.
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

Fixpoint ordinary_launch (p:prog 64):prog 64 :=
match p with
| Seq (Call _ f _) q => if bool_decide (f=strlit "start_child") then p else ordinary_launch q
| Seq _ q | Dec _ _ _ q | DecCall _ _ _ _ q => ordinary_launch q
| _ => Skip end.
Definition launch_tail:prog 64:=Seq (Call (Some(None,None)) (strlit "start_child")
[local_arg "cm";panLang.Const(n2w 1);local_arg "child_mark";local_arg "child_mem_mark";
local_arg "new_account_charged";local_arg "out_start";local_arg "out_size";panLang.Const(n2w 0)])
(panLang.Return (panLang.Const(n2w 1))).





Fixpoint child_binding (p:prog 64):prog 64 :=
match p with
| DecCall _ _ f _ q => if bool_decide(f=strlit "child_message") then p else child_binding q
| Seq _ q | Dec _ _ _ q => child_binding q
| _ => Skip end.
Definition binding_actuals:=List.map local_arg ["caller";"to";"to";"gas";"reservoir";"value";"call_data";"in_size";"code_address";"code";"code_n";"transfer";"is_static";"disable_pre"].
Lemma actual_child_binding : child_binding (function_body guestFn_generic_call)=
DecCall (strlit "cm") One (strlit "child_message") binding_actuals launch_tail.
Proof. reflexivity. Qed.
End Qz1d1.

Module Qz1d2.
Import Base.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panSem.
Import Ast GasLimit.
Import Qz1c8 Qz176 Qz178 Qz177 Qz1bd Qz1b3 Qz1b0 Qz1a9 Qz1b9 Qz1b4 Qz18 Qzc Qz10 Qz3 Qz8c Qz2c Qzec Qz1 Qz54 Qzfc Qze0.
Open Scope N_scope.

Import Qz1c9 Qz1cd Qzed Qz5 Qz81 Qzdf Qz1cb Qz1cc.
Import Qz1ca Qz1d1 Qzfc Qz80 Qz106 Qzcf Qzc7 Qz11.




Definition depth_test:=panLang.If (fst(fst depth_parts)) reject_branch panLang.Skip.


Import panLang.
Import panProps.
Import extra.
Import Qza1 Qz8f Qzde Qzf7 Qz1c7.
Definition launch_args:=match launch_tail with Seq (Call _ _ args) _=>args|_=>[] end.
Local Opaque evaluate source_work guest_table.






(** Sequences ending in a return cannot fall through, even when an earlier
    statement throws or returns first. *)
Fixpoint ends_in_return (p:prog 64):bool:=match p with
| Seq _ q=>ends_in_return q|panLang.Return _=>true|_=>false end.
Lemma no_fallthrough {F} p:ends_in_return p=true -> forall (s t:state 64 F),evaluate(p,s)<>(None,t).
Proof.
induction p;try discriminate.
- intros Q s t E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite fix_clock_evaluate in E.
destruct(evaluate(p1,s)) as [[r|] mid];[discriminate|exact (IHp2 Q mid t E)].
- intros _ s t E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E.
destruct(eval s e);[destruct (_<=?_)|];discriminate.
Qed.
Lemma success_depth_test {F} (s u:state 64 F) :
evaluate(depth_test,s)=(None,u) -> u=s /\ source_work statement_steps depth_test s=Some 10.
Proof.
unfold depth_test;intro E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E.
destruct(eval s (fst(fst depth_parts))) as [[[w]| | ]|] eqn:G;try discriminate.
destruct(negb(bool_decide(w=n2w 0))) eqn:Taken.
- exfalso;exact(no_fallthrough reject_branch eq_refl _ _ E).
- rewrite evaluate_eqn in E;injection E as <-;split;[reflexivity|].
rewrite source_work_unfold;cbn [work_layer];rewrite G,Taken;reflexivity.
Qed.
Lemma depth_test_returns_zero {F} (s t:state 64 F) rv :
evaluate(depth_test,s)=(Some(panSem.Return rv),t) -> rv=ValWord(n2w 0).
Proof.
apply(all_returns_sound (fun e=>match e with panLang.Const w=>bool_decide(w=n2w 0)|_=>false end) (fun rv=>rv=ValWord(n2w 0))).
- intros e Test st v E;destruct e;try discriminate Test;apply bool_decide_spec in Test;subst;injection E;auto.
- reflexivity.
Qed.



Import Qze3.
End Qz1d2.

Module Qz1d3.
Import Base.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panSem.
Import Ast GasLimit.
Import Qz1c8 Qz176 Qz178 Qz177 Qz1bd Qz1b3 Qz1b0 Qz1a9 Qz1b9 Qz1b4 Qz18 Qzc Qz10 Qz3 Qz8c Qz2c Qzec Qz1 Qz54 Qzfc Qze0.
Open Scope N_scope.

Import Qz1c9 Qz1cd Qzed Qz5 Qz81 Qzdf Qz1cb Qz1cc.
Import Qz1ca Qz1d1 Qzfc Qz80 Qz106 Qzcf Qzc7 Qz11.
Definition frame_start_mark (p:panLang.prog 64):=match p with panLang.Seq(panLang.Call _ f _) _=>bool_decide(f=strlit "frame_start")|_=>false end.




Import Qz1a5.


Import Qz4d Qzf3 Qzf7 Qz1c7 Qzed.
Import panLang.
Import panProps.
Import extra.

Definition frame_start_leaf:=nullary_leaf(strlit "frame_start").


Definition ordinary_entry {F} (s:state 64 F):=set_var (strlit "csnap")(ValWord(n2w 0))s.
Local Opaque evaluate source_work guest_table function_body.
Lemma skip_create_prelude {F} (s:state 64 F):has_word s (strlit "kind") (n2w 1) ->
evaluate(child_prelude,ordinary_entry s)=(None,ordinary_entry s) /\
source_work statement_steps child_prelude (ordinary_entry s)=Some 5.
Proof.
intro K;assert(V:eval (ordinary_entry s)(Var Local(strlit "kind"))=Some(ValWord(n2w 1))) by
(change (FLOOKUP((locals s) |+ (strlit "csnap",ValWord(n2w 0)))(strlit "kind")=Some(ValWord(n2w 1)));rewrite FLOOKUP_UPDATE;exact K).
set(g:=match child_prelude with If g _ _=>g|_=>Const(n2w 0) end).
assert(G:eval (ordinary_entry s) g=Some(ValWord(n2w 0))).
{ change (eval (ordinary_entry s)(Cmp asm.Equal (Var Local(strlit "kind"))(Const(n2w 2)))=Some(ValWord(n2w 0))).
cbn [eval];change (FLOOKUP(locals(ordinary_entry s))(strlit "kind")=Some(ValWord(n2w 1))) in V;rewrite V;reflexivity. }
set(b:=match child_prelude with If _ b _=>b|_=>Skip end).
change (evaluate(If g b Skip,ordinary_entry s)=(None,ordinary_entry s) /\ source_work statement_steps (If g b Skip)(ordinary_entry s)=Some 5).
split;[rewrite evaluate_eqn;cbn [evaluate_body];rewrite G;rewrite evaluate_eqn;reflexivity|
rewrite source_work_unfold;cbn [work_layer];rewrite G;reflexivity].
Qed.




Import Qza1 Qz1d2 Qze3.
Lemma frame_start_lookup:lookup_code guest_table (strlit "frame_start") (@nil(panSem.v 64))=
Some(function_body guestFn_frame_start,(FEMPTY,One)).
Proof. unfold lookup_code;assert(D:FLOOKUP guest_table (strlit "frame_start")=Some([],(function_body guestFn_frame_start,One))) by (vm_compute;reflexivity).
rewrite D;match goal with |- context[bool_decide ?P]=>assert(B:bool_decide P=true) by (apply bool_decide_spec;repeat constructor);rewrite B end;reflexivity.
Qed.
End Qz1d3.

Module Qz1d4.
Import Base.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panSem.
Import Ast GasLimit.
Import Qz1c8 Qz176 Qz178 Qz177 Qz1bd Qz1b3 Qz1b0 Qz1a9 Qz1b9 Qz1b4 Qz18 Qzc Qz10 Qz3 Qz8c Qz2c Qzec Qz1 Qz54 Qzfc Qze0.
Open Scope N_scope.

Import Qz1c9 Qz1cd Qzed Qz5 Qz81 Qzdf Qz1cb Qz1cc.
Definition launch_event_cap:=launch_overhead+7651819651708+135.



Definition remaining_launch (flag:panSem.v 64) j:=if bool_decide(flag=ValWord(n2w 1)) then j else 0.
Definition launch_receipt {F} (s:state 64 F) op j residual:=
exists f (entry mid:state 64 F) flag work,
(op=244 /\ f=guestFn_op_delegatecall \/ op=250 /\ f=guestFn_op_staticcall) /\
reached (function_body f) (set_locals FEMPTY(dec_clock s)) (function_body guestFn_generic_call) entry /\
evaluate(function_body guestFn_generic_call,entry)=(Some(panSem.Return flag),mid) /\
source_work statement_steps (function_body guestFn_generic_call) entry=Some work /\
residual=remaining_launch flag work /\ 48+j<=launch_event_cap+residual.




Definition launch_row {F} (s t:state 64 F) e residual :=
match e with opcode_returned b j=>if access_opcode b then
exists pc z rv,let at_call:=frame_call_state(before_selection s)pc in let entry:=dispatch_entry at_call (w2w b) in
eval s (gas_load(strlit "ev")0)=Some pc /\ eval at_call frame_opcode_fetch=Some(ValWord(w2w b)) /\
evaluate(dispatcher,entry)=(Some(panSem.Return rv),z) /\ state_frame t=state_frame z /\
launch_receipt entry (w2n b) j residual else residual=event_work e
| _=>residual=event_work e end.
Inductive launch_trace {F}:state 64 F->state 64 F->list frame_event->list N->Prop:=
| launch_end s:launch_trace s s [] []
| launch_next s u t e es r rs:launch_row (dec_clock s) u e r ->
evaluate(frame_iteration,dec_clock s)=(None,u) -> launch_trace u t es rs ->
launch_trace s t (e::es) (r::rs).
End Qz1d4.

Module Qz1d5.
Import Base.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panSem.
Import Ast GasLimit.
Import Qz1c8 Qz176 Qz178 Qz177 Qz1bd Qz1b3 Qz1b0 Qz1a9 Qz1b9 Qz1b4 Qz18 Qzc Qz10 Qz3 Qz8c Qz2c Qzec Qz1 Qz54 Qzfc Qze0.
Open Scope N_scope.

Import Qz1c9 Qz1cd Qzed Qz5 Qz81 Qzdf Qz1cb Qz1cc.
Import Qz1ca Qz1d1 Qzfc Qz80 Qz106 Qzcf Qzc7 Qz11.
Import Qz1d3 Qz1d2 Qz1d4 Qze3 Qzf7 Qz1c7.
Definition child_setup_cap:=6416369603881+5856480364930.
Definition measured_start {F} f (s:state 64 F) k:=exists entry mid out,
reached (function_body f) s (function_body guestFn_frame_start) entry /\
evaluate(function_body guestFn_frame_start,entry)=(Some(panSem.Return out),mid) /\
source_work statement_steps (function_body guestFn_frame_start) entry=Some k.


Definition start_residual {F} (s:state 64 F) e r :=
match e with opcode_returned b _=>if access_opcode b then
r=0 \/ exists pc f, eval s (gas_load(strlit "ev")0)=Some pc /\
(w2n b=244 /\ f=guestFn_op_delegatecall \/ w2n b=250 /\ f=guestFn_op_staticcall) /\
let at_call:=frame_call_state(before_selection s)pc in
eval at_call frame_opcode_fetch=Some(ValWord(w2w b)) /\
measured_start f (set_locals FEMPTY(dec_clock(dispatch_entry at_call (w2w b)))) r
else r=event_work e | _=>r=event_work e end.
Inductive start_trace {F}:state 64 F->state 64 F->list frame_event->list N->Prop:=
| start_end s:start_trace s s [] []
| start_next s u t e es r rs:start_residual (dec_clock s) e r ->evaluate(frame_iteration,dec_clock s)=(None,u) ->
start_trace u t es rs ->start_trace s t (e::es) (r::rs).
End Qz1d5.

Module Qz1d6.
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
Import Qz9d Qz9c Qz3 Qz67 Qz1 Qz4a Qz8f Qzde Qz40 Qz5 Qz18 Qza1 Qz8c Qz50 Qz51 Qz150.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qzc Qz10 Qz17d Qz4d Qz184 Qzd4 Qz68 Qz185 Qz190 Qz191 Qz1a7 Qz18f Qz149.
Import Qz1a8 Qz2c Qz167 Qz18d Qz11.

Import Qz1a9 Qz1ae Qzf0.
Import Qz54 Qz64.
Import Qz1b0 Qz1b2 Qz1c.
Import Qz1b3 Qz73 Qzf.
Import Qz1b4 Qz1af Qz1b1.

Import Qz1b9 Qz80 Qz2b.
Import ProtectedGlobal Qz1a6 Qz14f Qzc7 Qz7f Qz18.
Import Qz1bc Qz1ba Qzc8 Qz76.
Import Qz1be Qz81 Qzcf Qz162 Qz1bd Qzb.
Local Opaque cleanup_table normal_quote guest_table function_body.
Lemma reached_put {F} root (start:state 64 F) m f ps p sh n:
reached_env root start (normal_lookup m) -> FLOOKUP guest_table f=Some(ps,(p,sh)) ->
reached_budget root start p n -> reached_env root start (normal_lookup(m |+ (f,n))).
Proof.
intros Env Fn Budget name args body ret price D Q;unfold normal_lookup in Q;rewrite FLOOKUP_UPDATE in Q;
destruct (decide _) as [->|Dif];[rewrite Fn in D;injection D as _ <- _;injection Q as <-;exact Budget|exact(Env _ _ _ _ _ D Q)].
Qed.
Local Opaque normal_lookup.
End Qz1d6.

Module Qz1d7.
Import Base.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panSem.
Import Ast GasLimit.
Import Qz3 Qz5 Qzc Qzc7 Qz80 Qzcf Qz1d5 Qz81 Qz1d6 Qz1a5 Qz18 Qzf7 Qz1c7.
Open Scope N_scope.
Import panLang.
Definition chained_price base first p second q n:=
let m:=base |+ (first,n) in
match normal_quote(normal_lookup m)p with
|Some j=>normal_quote(normal_lookup(m |+ (second,j)))q|None=>None end.
Lemma chained_price_sound {F} root (s:state 64 F) base pre_name params body ret name ps p rt q n cap :
reached_env root s (normal_lookup base) ->
FLOOKUP guest_table pre_name=Some(params,(body,ret)) -> reached_budget root s body n ->
FLOOKUP guest_table name=Some(ps,(p,rt)) ->
chained_price base pre_name p name q n=Some cap -> reached_budget root s q cap.
Proof.
intros Base D Paid L;unfold chained_price;set(m:=base |+ (pre_name,n)).
assert (M:reached_env root s (normal_lookup m)) by exact(reached_put root s base pre_name params body ret n Base D Paid).
destruct(normal_quote(normal_lookup m)p) as [j|] eqn:P;[|discriminate].
intro Q;pose proof(reached_quote_sound root s _ _ M p j (default_loops p) P) as Pj.
pose proof(reached_put root s m name ps p rt j M L Pj) as Env.
exact(reached_quote_sound root s _ _ Env q cap (default_loops q) Q).
Qed.

Abbreviation entry_quote := (chained_price constructor_prices (strlit "run_precompile")
(function_body guestFn_frame_prologue) (strlit "frame_prologue") (function_body guestFn_frame_start)).
Example startup_lookups :
FLOOKUP guest_table(strlit "run_precompile")=Some([(strlit "idx",One)],(function_body guestFn_run_precompile,One)) /\
FLOOKUP guest_table(strlit "frame_prologue")=Some([],(function_body guestFn_frame_prologue,One)).
Proof. split;vm_compute;reflexivity. Qed.

Lemma reached_constructors {F} root (s:state 64 F):reached_env root s (normal_lookup constructor_prices).
Proof. intros f ps p sh price Fn Price;apply everywhere_reached;exact(@constructor_env F _ _ _ _ _ Fn Price). Qed.
Definition entry_quote_sound {F} root (s:state 64 F) pre cap
(paid:reached_budget root s (function_body guestFn_run_precompile) pre):
entry_quote pre=Some cap -> reached_budget root s (function_body guestFn_frame_start) cap :=
chained_price_sound root s constructor_prices (strlit "run_precompile") [(strlit "idx",One)]
(function_body guestFn_run_precompile) One (strlit "frame_prologue") [] (function_body guestFn_frame_prologue) One
(function_body guestFn_frame_start) pre cap (reached_constructors root s) (proj1 startup_lookups) paid (proj2 startup_lookups).





Local Opaque chained_price guest_table constructor_prices function_body.
End Qz1d7.

Module Qz1d8.
Import Base.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panSem.
Import Ast GasLimit.
Import Qz1c8 Qz176 Qz178 Qz177 Qz1bd Qz1b3 Qz1b0 Qz1a9 Qz1b9 Qz1b4 Qz18 Qzc Qz10 Qz3 Qz8c Qz2c Qzec Qz1 Qz54 Qzfc Qze0.
Open Scope N_scope.

Import Qz1c9 Qz1cd Qzed Qz5 Qz81 Qzdf Qz1cb Qz1cc.
Import Qz1ca Qz1d1 Qzfc Qz80 Qz106 Qzcf Qzc7 Qz11.
Import Qz1d3 Qz1d2 Qz1d4 Qze3 Qzf7 Qz1c7.
Import Qz1d5 Qz1d7.
Definition is_call_kind op f:=(op=244 /\ f=guestFn_op_delegatecall \/ op=250 /\ f=guestFn_op_staticcall).
Definition call_price cap:=launch_event_cap+child_setup_cap+cap.
Local Opaque chained_price function_body.







(** The precompile allowance is required only at the observed program counter
    of a returning call that selects its corresponding opcode body. *)
Definition funded_call_site {F} pre (s:state 64 F) e:=match e with
|opcode_returned b _=>forall pc f,eval s (gas_load(strlit "ev")0)=Some pc ->
let at_call:=frame_call_state(before_selection s)pc in eval at_call frame_opcode_fetch=Some(ValWord(w2w b)) ->
is_call_kind (w2n b) f ->
reached_budget (function_body f)(set_locals FEMPTY(dec_clock(dispatch_entry at_call (w2w b))))(function_body guestFn_run_precompile)pre
| _=>True end.
Inductive funded_sites {F} pre:state 64 F->state 64 F->list frame_event->Prop:=
| funded_end s:funded_sites pre s s []
| funded_next s u t e es:funded_call_site pre (dec_clock s)e -> event_step (dec_clock s) u e ->
evaluate(frame_iteration,dec_clock s)=(None,u) -> funded_sites pre u t es -> funded_sites pre s t (e::es).
End Qz1d8.

Module Qz1d9.
Import Base.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panSem.
Import Ast GasLimit.
Import Qz1c8 Qz176 Qz178 Qz177 Qz1bd Qz1b3 Qz1b0 Qz1a9 Qz1b9 Qz1b4 Qz18 Qzc Qz10 Qz3 Qz8c Qz2c Qzec Qz1 Qz54 Qzfc Qze0.
Open Scope N_scope.

Import Qz1c9 Qz1cd Qzed Qz5 Qz81 Qzdf Qz1cb Qz1cc.
Import Qz1ca Qz1d1 Qzfc Qz80 Qz106 Qzcf Qzc7 Qz11.
Import Qz1d3 Qz1d2 Qz1d4 Qze3 Qzf7 Qz1c7.
Import Qz1d5 Qz1d7.
Import Qz1d8.
Record frame_cost_row := { row_work:N; row_fees:N; row_uncounted:N; row_calls:N }.


Local Opaque chained_price call_price.
End Qz1d9.

Module Qz1da.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import option.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1c6 Qz1c5 Qze0 Qz81 Qzf7 Qz3 Qz5 Qze7 Qzc Qz10 Qz11 Qzfc Qz1c7 Qz18 Qz1d9 Qz1b4 Qz1d8 Qze3 Qz8f Qz173.
Open Scope N_scope.
Local Opaque evaluate guest_table source_work.
Definition process_body:=function_body guestFn_process_message.
Definition prepare_mark(p:prog 64):=match p with Seq(If _ (DecCall k _ _ _ _) _) _=>bool_decide(k=strlit "prep_snapshot")|_=>false end.
Definition prep_site:=match prefix_target prepare_mark [] process_body with Some p=>p|_=>Skip end.
Definition preparation:=match prep_site with Seq p _=>p|_=>Skip end.
Definition prepared:=match prep_site with Seq _ q=>q|_=>Skip end.


Definition drive:prog 64:=Call(Some(None,None))(strlit "run_frames")[].
Definition driver_tail:=Seq drive (panLang.Return(loc "child")).


Definition driver:=function_body guestFn_run_frames.
Theorem driver_tail_exit_work {F} (s t:state 64 F) ret k:
mapped s ->evaluate(driver_tail,s)=(Some(panSem.Return ret),t) ->source_work statement_steps driver_tail s=Some k ->
exists entry mid rv j,reached driver_tail s driver entry /\mapped entry /\evaluate(driver,entry)=(Some(panSem.Return rv),mid) /\
source_work statement_steps driver entry=Some j /\k=4+j /\memory mid=memory t /\
FLOOKUP(locals s)(strlit "child")=Some ret /\memory entry=memory s /\globals entry=globals s.
Proof.
intros M E W;destruct(returning_sequence drive _ _ _ _ eq_refl E) as (u & Call & End).
destruct(ordinary_call_exit _ _ _ _ _ Call Logic.I) as (vs & pc & ls & sh & rv & mid & A & L & Run & _ & ->).
injection A as <-;assert(D:FLOOKUP guest_table(strlit "run_frames")=Some([], (driver,One))) by (vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ (proj1 M) D L) as ->.
assert(Clock:clock s<>0) by (intro Z;pose proof Call as X;unfold drive in X;rewrite evaluate_eqn in X;cbn [evaluate_body extra.OPT_MMAP option.OPTION_BIND] in X;rewrite L,Z in X;discriminate X).
assert(Ent:entry_call s (strlit "run_frames") [] driver ls sh) by (exists [];auto).
set(entry:=set_locals ls (dec_clock s)) in *.
assert(R:reached driver_tail s driver entry) by (eapply reached_child;[eapply reached_child;[apply reached_root|apply seq_left_run]|eapply called_run;exact Ent]).
destruct(source_work_total statement_steps driver entry) as (j & J).
unfold driver_tail in W;rewrite source_work_unfold in W;cbn [work_layer] in W;rewrite Call in W;unfold drive in W;cbn [work_layer] in W.
unfold call_work in W;change(extra.OPT_MMAP (eval s) []) with (@Some (list(panSem.v 64)) []) in W;cbn [option.OPTION_BIND] in W;rewrite L in W.
destruct(clock s=?0) eqn:Z;[apply N.eqb_eq in Z;contradiction|];fold entry in W;rewrite Run,J in W.
rewrite evaluate_eqn in End;cbn [evaluate_body eval loc set_locals locals] in End.
destruct(FLOOKUP(locals s)(strlit "child")) as [child|] eqn:Child;[|discriminate End].
destruct(_<=?_) in End;[injection End as <- <-|discriminate End].
exists entry,mid,rv,j;split;[exact R|];split;[exact M|];split;[exact Run|];split;[exact J|split;[injection W as <-;change(1+((1+(j+0))+2)=4+j);lia|auto]].
Qed.




Definition process_prefix:=before_mark prepare_mark process_body.
Definition driver_prefix:=before_mark(before_call "run_frames") prepared.
Inductive process_driver_split {F} (s:state 64 F) (k:N):option (state 64 F*N)->N->Prop:=
| prepared_return pre prep paid x last ret:
source_work statement_steps process_prefix s=Some pre ->reached process_body s preparation x ->
evaluate(preparation,x)=(Some(panSem.Return ret),last) ->source_work statement_steps preparation x=Some prep ->
paid=pre+prep ->k=paid ->process_driver_split s k None paid
| executed_driver pre prep setup x y entry mid out j paid:
source_work statement_steps process_prefix s=Some pre ->reached process_body s preparation x ->
evaluate(preparation,x)=(None,y) ->source_work statement_steps preparation x=Some prep ->
source_work statement_steps driver_prefix y=Some setup ->reached process_body s driver entry ->mapped entry ->
evaluate(driver,entry)=(Some(panSem.Return out),mid) ->source_work statement_steps driver entry=Some j ->
paid=pre+prep+setup+3 ->k=paid+j ->process_driver_split s k (Some(entry,j)) paid.
End Qz1da.

Module Qz1db.
Import Base.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import Ast.
Import Qz1aa Qz1b8 Qz1bb Qz1be Qz3 Qz5 Qzc Qz10 Qz7f Qzc7 Qz80 Qzcf Qzb Qz76 Qzc8 Qz1da.
Open Scope N_scope.
Definition depth_seed:=auth_table |+ (strlit "set_delegation",delegation_price) |+ (strlit "prepare_dispatch",dispatch_prep_price) |+ (strlit "state_restore",mapped_restore_price).
Definition depth_helpers:=List.map strlit ["frame_state_gas_used";"depth0_prepare";"state_snapshot";"scratch_release";"frame_mem_release";"refill_frame_state_gas";"frame_halt"].
Definition depth_table:=List.fold_left add_with_ticks depth_helpers depth_seed.







Local Opaque normal_lookup auth_table ready_table add_with_ticks.
Lemma depth_env {F}:@normal_env F (normal_lookup depth_table).
Proof.
assert(D:FLOOKUP guest_table(strlit "set_delegation")=Some([],(function_body guestFn_set_delegation,One))) by (vm_compute;reflexivity).
assert(P:FLOOKUP guest_table(strlit "prepare_dispatch")=Some([],(function_body guestFn_prepare_dispatch,One))) by (vm_compute;reflexivity).
assert(R:FLOOKUP guest_table(strlit "state_restore")=Some([(strlit "snap",One)],(function_body guestFn_state_restore,One))) by (vm_compute;reflexivity).
pose proof(@put_body_bound F _ _ _ _ _ _ auth_env D delegation_budget) as Sd.
pose proof(@put_body_bound F _ _ _ _ _ _ Sd P dispatch_prep_bound) as Sp.
pose proof(@put_body_bound F _ _ _ _ _ _ Sp R mapped_restore_budget) as Sr.
exact(fold_property add_with_ticks (fun t=>@normal_env F (normal_lookup t)) (@add_with_ticks_sound F) depth_helpers depth_seed Sr).
Qed.
End Qz1db.

Module Qz1dc.
Import Base.
Import words.
Import lemmas.
Import asm.
Import panLang.
Import panSem.
Import Qzb Qz1 Qz2 Qz26 Qz6 Qz29 Qz2a Qz7f Qz18 Qz80 Qz10 Qzc Qz12.
Open Scope N_scope.

Import Qz81 Qzb7.
Lemma context_unit_work {F} (valid:prog 64 -> state 64 F -> Prop) project key guard body limit price
(step:forall s q u,mapped s -> valid (While guard body) s -> child_run (While guard body) s q u -> valid q u)
(next:forall w:word 64,project w<limit -> project (w+n2w 1)%w=project w+1)
(taken:forall (s:state 64 F) v,mapped s -> valid (While guard body) s -> eval s guard=Some(ValWord v) -> v<>n2w 0 ->
exists w,has_word s key w /\ project w<limit)
(stride:nested_stride key body=Some 1)
(cost:contextual_budget valid body price) :
let p:=While guard body in contextual_budget valid p (statement_steps p+(statement_steps p+price)*limit).
Proof.
intros p s r t k Reach M E good W.
set (rank:=fun st:state 64 F=>limit-ordered_index project st key).
eapply N.le_trans with (m:=statement_steps p+(statement_steps p+price)*rank s);[|unfold rank;nia].
eapply (ranked_fine_work statement_steps guard body (fun st j=>valid p st /\ mapped st /\ j=rank st) price);
[|exact (conj Reach (conj M eq_refl))|exact E|exact good|exact W].
intros st j v res u [Here [Map ->]] G nz fuel run ok;split.
- intros h H;exact (cost (dec_clock st) res u h (step _ _ _ Map Here (while_body_run _ _ _ _ G nz ltac:(lia))) Map run ok H).
- destruct (taken _ _ Map Here G nz) as (w & word & lt).
pose proof (nested_stride_sound _ _ _ stride (dec_clock st) w word) as delta;rewrite run in delta.
unfold rank;rewrite (ordered_index_word _ _ _ _ word).
destruct res as [res|];[destruct res|];try solve [lia|contradiction].
exists (limit-project (w+n2w 1)%w);rewrite next by exact lt;split;[lia|].
split;[eapply step;[exact Map|exact Here|eapply while_next_run;[exact G|exact nz|lia|exact run|auto]]|].
split;[exact (mapped_preserved _ _ _ _ run Map)|rewrite (ordered_index_word _ _ _ _ delta),next by exact lt;reflexivity].
Qed.
Lemma context_iteration_price {F} (valid:prog 64 -> state 64 F -> Prop) g body b extra
(step:forall s q u,mapped s -> valid (While g body) s -> child_run (While g body) s q u -> valid q u) :
iteration_price statement_steps g body b=Some extra -> contextual_budget valid body b ->
contextual_budget valid (While g body) (statement_steps (While g body)+extra).
Proof.
intros Q B. destruct g;try discriminate Q;destruct c;try discriminate Q;destruct g1;try discriminate Q;destruct v;try discriminate Q.
all:cbn [iteration_price] in Q;match type of Q with context [?l <? ?u]=>destruct (N.ltb_spec l u) as [safe|] end;[|discriminate Q];
destruct (nested_stride _ _) as [[|[x|x|]]|] eqn:S;try discriminate Q;injection Q as <-.
- eapply (context_unit_work valid w2n);[exact step| | |exact S|exact B].
+ intros;unfold word_add;rewrite !w2n_n2w;change (1 mod dimword 64) with 1;rewrite N.mod_small;lia.
+ intros st v _ _ G nz;destruct (lower_true _ _ _ _ G nz) as (w & upper & word & U & L).
exists w;split;[exact word|pose proof (literal_limit_sound _ _ _ U);lia].
- eapply (context_unit_work valid signed_index);[exact step| | |exact S|exact B].
+ intros;apply (signed_index_step _ 1 (signed_limit g2));lia.
+ intros;eapply signed_guard_taken;eassumption.
Qed.

Lemma reached_counted_quote {F} root (start:state 64 F) callee d :
reached_env root start callee -> forall p n,counted_quote callee d p=Some n -> reached_budget root start p n.
Proof.
intros env;induction d as [|d IH].
- intros p n;apply reached_quote_sound;[exact env|apply default_loops].
- intros p n;apply reached_quote_with_loops;[exact env|].
revert p;fix rec 1;intro p;destruct p;cbn [reached_loops];try exact Logic.I;try solve [split;apply rec|apply rec].
+ intros extra E;cbn [counted_loop_extra] in E.
destruct (normal_quote_using _ _ p) as [price|] eqn:P in E;[|discriminate].
eapply (context_iteration_price (reached root start));[intros;eapply reached_child;eassumption|exact E|exact (IH p price P)].
+ destruct o as [[dst [[tag [key h]]|]]|];try exact Logic.I;apply rec.
Qed.
End Qz1dc.

Module Qz1dd.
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
Import Qz28 Qz2 Qz1 Qz5 Qz44 Qz43 Qzb9 Qz80 Qzb Qz7f Qzc Qz3 Qz18 Qz20 Qz12 Qz10.
Open Scope N_scope.

Import asm.
Import Qz13 Qzba Qzbb Qz42 Qz29 Qz64.
Import Qzbc.
Definition bn_division_work:=normal_quote_using (division_loop_extra 2) division_fine_seed (function_body guestFn_bn_divmnu).
Lemma bn_division_loops {F}:@loop_obligations (division_loop_extra 2) F (function_body guestFn_bn_divmnu).
Proof. cbv [function_body guestFn_bn_divmnu body];division_obligations. Qed.
Theorem bn_division_work_sound {F} n:bn_division_work=Some n -> @fine_budget F statement_steps (function_body guestFn_bn_divmnu) n.
Proof. apply normal_quote_using_sound;[apply division_fine_seed_sound|apply bn_division_loops]. Qed.
Definition division_price:=43556142965880123370332700395151978135777.
Example checked_bn_division:bn_division_work=Some division_price.
Proof. vm_compute;reflexivity. Qed.
Import Qzcf Qzc7.
Definition register_bn_division (m:summary_map):=m |+ (strlit "bn_divmnu",division_price).
Lemma register_bn_division_sound {F} m:@normal_env F (normal_lookup m) -> @normal_env F (normal_lookup (register_bn_division m)).
Proof.
intro Env;assert (D:FLOOKUP guest_table (strlit "bn_divmnu")=Some(List.map (fun k=>(strlit k,One)) ["q";"r";"u";"m";"v";"n";"un";"vn"],(function_body guestFn_bn_divmnu,One))) by (vm_compute;reflexivity).
exact (@put_body_bound F m _ _ _ _ _ Env D (@bn_division_work_sound F _ checked_bn_division)).
Qed.
End Qz1dd.

Module Qz1de.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import backend_common.
Import Ast.
Import Qz3 Qzd6 Qzd7.
Open Scope N_scope.

Import Qzd8 Qzd9.
Import Qzda.
Local Opaque evaluate.
Import Qzdb Qz5 Qz13f.
Import Qz140.
Local Opaque guest_table evaluate.
Import Qz141 Qzdd.
Import Qz142 Qz101 Qzd5 Qz102.
Definition six_number {F} (s:state 64 F) k n:=exists a b c d e f,holds_limbs s k [a;b;c;d;e;f] /\ limbs_value [a;b;c;d;e;f]=n.
Definition limb_args k j:=[Var Local k;Var Local j]:list(exp 64).
Definition six_contract {F} fn (pred:N->N->v 64->Prop):=forall (s:state 64 F) k j a b args p ls sh ret t,
code s=guest_table -> six_number s k a -> six_number s j b ->
extra.OPT_MMAP(eval s)(limb_args k j)=Some args ->lookup_code (code s) fn args=Some(p,(ls,sh)) ->
evaluate(p,set_locals ls (dec_clock s))=(Some(panSem.Return ret),t) -> pred a b ret.
Lemma verify_six_pair {F} fn p sh (pred:N->N->v 64->Prop):
FLOOKUP guest_table fn=Some([(strlit "a",six_shape);(strlit "b",six_shape)],(p,sh)) ->
(forall (entry t:state 64 F) a b c d e f i j k l m n ret,holds_limbs entry (strlit "a") [a;b;c;d;e;f] ->
holds_limbs entry (strlit "b") [i;j;k;l;m;n] -> evaluate(p,entry)=(Some(panSem.Return ret),t) ->
pred (limbs_value [a;b;c;d;e;f]) (limbs_value [i;j;k;l;m;n]) ret) -> @six_contract F fn pred.
Proof.
intros D spec s k j x y args q ls shape ret t Code (a & b & c & d & e & f & X & <-) (i & h & z & l & m & n & Y & <-) A L E.
unfold holds_limbs in X,Y;cbn [limb_args extra.OPT_MMAP eval] in A;rewrite X,Y in A;injection A as <-.
change (lookup_code (code s) fn [six a b c d e f;six i h z l m n]=Some(q,(ls,shape))) in L.
rewrite Code,(lookup_sixes _ _ _ a b c d e f i h z l m n D) in L;injection L as <- <- <-.
eapply spec;[| |exact E];unfold holds_limbs,pair_args;cbn [locals set_locals];rewrite !FLOOKUP_UPDATE;reflexivity.
Qed.
Lemma bls_compare_contract {F}:@six_contract F (strlit "bls_fp_lt_raw") (fun a b v=>v=ValWord(cmp_bit(a<?b))).
Proof.
eapply verify_six_pair with (p:=function_body guestFn_bls_fp_lt_raw)(sh:=One);[vm_compute;reflexivity|].
intros entry t a b c d e f i j k l m n ret X Y E;rewrite (bls_fp_lt_raw_value _ _ _ _ _ _ _ _ _ _ _ _ _ X Y) in E;now injection E.
Qed.
Lemma sub_chain_length xs ys c rs k:subtraction_chain xs ys c rs k -> List.length rs=List.length xs.
Proof. intro C;induction C;cbn;congruence. Qed.
Lemma bls_difference_contract {F}:@six_contract F (strlit "bls_fp_sub_raw") (fun x y v=>y<=x ->
exists a b c d e f k,v=packed[a;b;c;d;e;f;k] /\ limbs_value[a;b;c;d;e;f]=x-y).
Proof.
eapply verify_six_pair with (p:=function_body guestFn_bls_fp_sub_raw)(sh:=seven_shape);[vm_compute;reflexivity|].
intros entry t a b c d e f i j k l m n ret X Y E Order.
destruct (bls_fp_sub_raw_chain _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ X Y E) as (rs & carry & chain & ->).
destruct (ordered_subtraction _ _ _ _ chain Order) as [V _];pose proof (sub_chain_length _ _ _ _ _ chain) as Len.
do 6 (destruct rs as [|? rs];[discriminate Len|]);destruct rs;[|discriminate Len].
do 7 eexists;split;[reflexivity|exact V].
Qed.
End Qz1de.

Module Qz1df.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import backend_common.
Import Ast.
Import Qz3 Qzd6 Qzd7.
Open Scope N_scope.

Import Qzd8 Qzd9.
Import Qz100 Qzda.
Local Opaque evaluate.
Import lemmas.
Import Qz109 Qz101 Qz10a Qz100 Qz10b Qzdd Qzdb Qz1.
Import SourceSemantics.
Import Qz5.
Local Opaque guest_table.
Definition r_key:=strlit "r".
Definition c_key:=strlit "c".
Definition prime_arg:exp 64:=panLang.RStruct(List.map (fun w=>panLang.Const w) p256_limbs).
Definition prime_args:=[Var Local r_key;prime_arg].
Lemma prime_call_entry {F} (s:state 64 F) a b c d fn body shape args p ls sh :
code s=guest_table -> holds_limbs s r_key [a;b;c;d] ->
FLOOKUP guest_table fn=Some(quad_params,(body,shape)) ->
extra.OPT_MMAP (eval s) prime_args=Some args ->
lookup_code (code s) fn args=Some(p,(ls,sh)) ->
let entry:=set_locals ls (dec_clock s) in p=body /\ holds_limbs entry (strlit "a") [a;b;c;d] /\ holds_limbs entry (strlit "b") p256_limbs.
Proof.
intros Code R D A L entry;unfold holds_limbs in R;cbn [prime_args extra.OPT_MMAP eval] in A;rewrite R in A;injection A as <-.
rewrite Code in L;change (lookup_code guest_table fn [quad a b c d;quad (n2w 18446744073709551615) (n2w 4294967295) (n2w 0) (n2w 18446744069414584321)]=Some(p,(ls,sh))) in L.
rewrite (lookup_quads fn (strlit "a") (strlit "b") body shape _ _ _ _ _ _ _ _ ltac:(discriminate) D) in L.
injection L as <- <- <-;split;[reflexivity|];split;unfold entry,holds_limbs,pair_args;cbn [locals set_locals];rewrite !FLOOKUP_UPDATE;reflexivity.
Qed.
Import asm.
Definition sa:=strlit "sa".
Definition add_tail : prog 64 :=Seq (Assign Local r_key (panLang.RStruct [digit_expr sa 0;digit_expr sa 1;digit_expr sa 2;digit_expr sa 3]))
(Assign Local c_key (Op Add [Var Local c_key;digit_expr sa 4])).
Definition add_correction:=DecCall sa (Comb [One;One;One;One;One]) (strlit "u256_add_carry") prime_args add_tail.
Lemma add_tail_effect {F} (s t:state 64 F) w a b c d k :
holds_limbs s sa [a;b;c;d;k] -> has_word s c_key w ->
evaluate(add_tail,s)=(None,t) ->
holds_limbs t r_key [a;b;c;d] /\ has_word t c_key (w+k)%w.
Proof.
intros A W E;unfold holds_limbs in A;unfold add_tail in E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite fix_clock_evaluate in E.
rewrite (evaluate_eqn (Assign _ _ _)) in E;cbn [evaluate_body eval extra.OPT_MMAP digit_expr] in E;rewrite A in E;cbn in E.
destruct (is_valid_value _ _ _ _) eqn:V;[|discriminate E].
rewrite evaluate_eqn in E;cbn [evaluate_body eval extra.OPT_MMAP digit_expr set_kvar set_var set_locals locals] in E;rewrite !FLOOKUP_UPDATE in E.
change (FLOOKUP(locals s)c_key=Some(ValWord w)) in W.
rewrite W,A in E;cbn in E;match type of E with context[if ?z then _ else _]=>destruct z end;[|discriminate E].
injection E as <-;unfold holds_limbs,has_word;cbn [set_kvar set_var set_locals locals];rewrite !FLOOKUP_UPDATE;split;[reflexivity|].
change (Some(ValWord(w+(k+n2w 0))%w)=Some(ValWord(w+k)%w));rewrite (proj1 WORD_ADD_0);reflexivity.
Qed.
Definition debt (w:word 64):=if w2n w=?0 then 0 else radix-w2n w.
Lemma carry_reduces_debt w k : 0<w2n w -> w2n k<=1 -> debt (w+k)%w=debt w-w2n k.
Proof.
intros NZ C;unfold debt,word_add;rewrite w2n_n2w;change (dimword 64) with radix.
pose proof (w2n_lt w) as B;change (w2n w<radix) in B.
assert (L:(w2n w=?0)=false) by (apply N.eqb_neq;lia);rewrite L.
destruct (N.eq_dec (w2n w+w2n k) radix) as [Eq|Ne].
- rewrite Eq,N.Div0.mod_same;change (0=radix-w2n w-w2n k);lia.
- rewrite N.mod_small by lia;assert (P:(w2n w+w2n k=?0)=false) by (apply N.eqb_neq;lia);rewrite P;lia.
Qed.
Lemma add_iteration {F} (s t:state 64 F) a b c d w :
code s=guest_table -> holds_limbs s r_key [a;b;c;d] -> has_word s c_key w -> 0<w2n w ->
evaluate(add_correction,s)=(None,t) ->
exists i j k l w',holds_limbs t r_key [i;j;k;l] /\ has_word t c_key w' /\
2*debt w'+add_phase quad_modulus p256_modulus (limbs_value [i;j;k;l]) <
2*debt w+add_phase quad_modulus p256_modulus (limbs_value [a;b;c;d]).
Proof.
intros Code R C NZ E.
destruct (scoped_call _ _ _ _ _ _ _ _ (or_introl eq_refl) E) as (args & p & ls & sh & ret & u & v & A & L & Run & Tail & End).
assert (D:FLOOKUP guest_table (strlit "u256_add_carry")=Some(quad_params,(function_body guestFn_u256_add_carry,Comb [One;One;One;One;One]))) by (vm_compute;reflexivity).
destruct (prime_call_entry _ _ _ _ _ _ _ _ _ _ _ _ Code R D A L) as (-> & X & Y).
destruct (add_carry_balance _ a b c d _ _ _ _ X Y) as (i & j & k & l & carry & Result & Small & Balance).
rewrite Run in Result;injection Result as ->.
set (entry:=set_var sa (packed [i;j;k;l;carry]) (set_locals (locals s) u)) in *.
assert (V:holds_limbs entry sa [i;j;k;l;carry]) by (unfold entry,holds_limbs;cbn [locals set_var set_locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert (W:has_word entry c_key w) by (unfold entry,has_word;cbn [locals set_var set_locals];rewrite FLOOKUP_UPDATE;exact C).
destruct (add_tail_effect entry v w _ _ _ _ _ V W Tail) as [R' C'].
exists i,j,k,l,(w+carry)%w;split;[unfold holds_limbs;rewrite End,FLOOKUP_pan_res_var_thm;exact R'|].
split;[unfold has_word;rewrite End,FLOOKUP_pan_res_var_thm;exact C'|].
rewrite (carry_reduces_debt w carry NZ Small);destruct p256_range as (P & M & Half).
eapply add_correction_decreases;try eassumption.
- exact (limbs_below_modulus [a;b;c;d]).
- exact (limbs_below_modulus [i;j;k;l]).
- unfold debt;destruct (N.eqb_spec (w2n w) 0);[lia|];pose proof (w2n_lt w) as B;change (w2n w<radix) in B;lia.
- rewrite N.mul_comm;exact Balance.
Qed.
End Qz1df.
