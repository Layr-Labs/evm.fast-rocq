From Candidate Require Import ProofBatch0000 ProofBatch0014 ProofBatch0024 ProofBatch0004 ProofBatch0015 ProofBatch0025 ProofBatch0009 ProofBatch0027 ProofBatch0022 ProofBatch0005 ProofBatch0006 ProofBatch0007 ProofBatch0023 ProofBatch0008 ProofBatch0010 ProofBatch0001 ProofBatch0012 ProofBatch0011 ProofBatch0013 ProofBatch0003.
From Galette Require Base Classical.
From Galette.HOL.src.n_bit Require words alignment.
From Galette.HOL.src.finite_maps Require finite_map alist.
From Galette.HOL.src.list.src.list Require extra.
From Galette.HOL.src.string Require string.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.cakeml.pancake Require panLang.
From Galette.cakeml.pancake.semantics Require panSem panProps.
From InitE.Guest Require Ast.
From Galette.cakeml.compiler.encoders.asm Require asm.
From Galette.HOL.src.list.src Require list.
From Galette.HOL.src.n_bit.words Require lemmas.
From InitE.InitE Require Parameters SourceSemantics.

Module Qz380.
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
Lemma launch_arguments phase args:admissible phase(strlit "start_child")args=true ->
phase=both_read /\exists a b c d e z,args=[a;b;Var Local sk;Var Local fk;c;d;e;z].
Proof.
unfold admissible;rewrite(proj2(bool_decide_spec _) eq_refl);destruct phase;try discriminate.
destruct args as [|a[|b[|x rest]]];try discriminate;destruct x;try discriminate;destruct v;try discriminate.
destruct rest as [|y rest];try discriminate;destruct y;try discriminate;destruct v;try discriminate.
destruct rest as [|c[|d[|e[|z[|more rem]]]]];try discriminate.
intros H;apply bool_decide_spec in H as (-> & ->);split;[reflexivity|exists a,b,c,d,e,z;reflexivity].
Qed.
Lemma bind_launch_pair {F} (s:state 64 F) a b c d e z args pc ls sh scratch frame:
code s=guest_table ->has_word s sk scratch ->has_word s fk frame ->
OPT_MMAP(eval s)[a;b;Var Local sk;Var Local fk;c;d;e;z]=Some args ->
lookup_code(code s)(strlit "start_child")args=Some(pc,(ls,sh)) ->
has_word(set_locals ls(dec_clock s))sk scratch /\has_word(set_locals ls(dec_clock s))fk frame.
Proof.
intros C S Fm A L;cbn [OPT_MMAP eval] in A;rewrite S,Fm in A.
repeat match type of A with context[eval s ?x]=>destruct(eval s x) eqn:? in A;[|discriminate A] end;injection A as <-.
unfold lookup_code in L;rewrite C,start_decl in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate].
split;reflexivity.
Qed.
End Qz380.

Module Qz381.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qz9b Qzb0 Qzf Qzb.
Open Scope N_scope.
Definition heap_credit (gs:fmap mlstring (panSem.v 64)) :=
match FLOOKUP gs (strlit "heap_ptr") with
|Some(Val(Word p))=>if w2n p<=?w2n heap_limit then w2n heap_limit-w2n p else 1+w2n heap_limit
|_=>1+w2n heap_limit end.
Lemma heap_credit_cap gs:heap_credit gs<=2952790017.
Proof.
unfold heap_credit;change(w2n heap_limit) with 2952790016;
destruct(FLOOKUP gs _) as [[[p]| |]|];try reflexivity;destruct(_<=?_);lia.
Qed.
Lemma heap_call_credit {F} bytes pc ls rt (s t:state 64 F) val:
code s=guest_table ->lookup_code guest_table (strlit "alloc")[ValWord bytes]=Some(pc,(ls,rt)) ->
evaluate(pc,set_locals ls s)=(Some(panSem.Return val),t) ->
heap_credit(globals t)<=heap_credit(globals s) /\
(w2n bytes<>0 ->heap_credit(globals t)<heap_credit(globals s)).
Proof.
intros C L E;unfold lookup_code in L;rewrite alloc_lookup_fields in L;
destruct(_ && _)%bool;[injection L as <- <- <-|discriminate L].
apply(heap_alloc_return _ _ bytes val) in E;[|exact C|reflexivity].
destruct E as (p & Old & Room & Cap & _ & _ & Writes).
unfold heap_credit;cbn [globals set_locals] in Old,Writes;rewrite Writes,FLOOKUP_UPDATE,Old.
destruct(decide(strlit "heap_ptr"=strlit "heap_ptr"));[|congruence]. cbn [ValWord].
destruct(N.leb_spec (w2n(heap_next p bytes))(w2n heap_limit));[|lia].
destruct(N.leb_spec (w2n p)(w2n heap_limit)) as [Within|Outside];[specialize(Room Within)|];split;intros;lia.
Qed.
End Qz381.

Module Qz382.
Import Base Classical.
Import words.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Qzf Qz1e Qzaf Qzc1.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Import Qzed.
Import finite_map.
Import string.
Section Invariant.
Variable holds:fmap mlstring (panSem.v 64)->Prop.
Hypothesis unrelated:forall gs key v,safe_destination Global key=true ->holds gs ->holds(gs |+ (key,v)).
Definition credit_effect {F} p := forall (s t:state 64 F) r,mapped s -> holds(globals s) ->
evaluate(p,s)=(r,t) -> successful r -> holds(globals t).
Definition credit_call_effect {F} f := forall (vs:list (panSem.v 64)) p ls sh,lookup_code guest_table f vs=Some(p,(ls,sh)) ->
forall (s t:state 64 F) v,mapped s -> holds(globals s) -> evaluate(p,set_locals ls s)=(Some(panSem.Return v),t) -> holds(globals t).
Definition credit_env {F} allow := forall f,allow f=true -> @credit_call_effect F f.
Lemma write_safe_credit {F} k key v (s:state 64 F) :
safe_destination k key=true -> holds(globals s) -> holds(globals(set_kvar k key v s)).
Proof. destruct k;[auto|apply unrelated]. Qed.
Lemma inert_credit {F} p : inert_primitive p=true -> @credit_effect F p.
Proof.
destruct p;cbn [inert_primitive];try discriminate;
intros H s t r M A E Ok;rewrite evaluate_eqn in E;cbn [evaluate_body] in E;
unfold sh_mem_load in E;
repeat first [solve [injection E as <- <-;exact A]|
solve [injection E as <- <-;exact (write_safe_credit _ _ _ s H A)]|
match type of E with context [match ?x with _=>_ end]=>destruct x end].
Qed.

Lemma while_credit {F} g b : @credit_effect F b -> @credit_effect F (While g b).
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

Lemma credit_check_sound {F} allow : @credit_env F allow -> forall p,arena_check allow p=true -> @credit_effect F p.
Proof.
intros Env p;induction p;cbn [arena_check];try apply inert_credit;try apply IHp;try (intros Check;apply while_credit,IHp,Check).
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
all: pose proof (Env _ Check _ _ _ _ L (dec_clock st) u _ M A B) as Post;destruct (negb _);try destruct (is_valid_value _ _ _ _);injection E as <- <-;first [exact Post|exact (write_safe_credit _ _ _ (set_locals (locals st) u) Safe Post)].
- apply Bool.andb_true_iff in Check as [C1 C2];destruct (extra.OPT_MMAP _ _);[|injection E as <- <-;exact A].
rewrite (proj1 M) in E;destruct (lookup_code _ _ _) as [[pc [ls sh]]|] eqn:L;[|injection E as <- <-;exact A].
destruct (clock st=?0);[injection E as <- <-;exact A|];rewrite fix_clock_evaluate in E.
destruct (evaluate(pc,_)) as [[exit|] u] eqn:B;[destruct exit|];try solve [injection E as <- <-;contradiction].
destruct (_ && _)%bool;[|injection E as <- <-;contradiction];destruct (evaluate(p,_)) as [o z] eqn:Tail;injection E as <- <-.
match type of Tail with evaluate(_,?tail_state)=_=>exact (IHp C2 tail_state _ _ (mapped_preserved _ _ _ _ B M) (Env _ C1 _ _ _ _ L (dec_clock st) _ _ M A B) Tail Ok) end.
Qed.

Lemma extend_credit_env {F} allow f : @credit_env F allow -> @credit_env F (add_arena_routine allow f).
Proof.
intros Env;unfold add_arena_routine;destruct (FLOOKUP guest_table f) as [[args [body sh]]|] eqn:Decl;[|exact Env].
destruct (arena_check allow body) eqn:Check;[|exact Env].
intros name;destruct (decide (name=f)) as [->|];[|apply Env].
intros _ vs p ls rt L s t v M A Run;unfold lookup_code in L;rewrite Decl in L;destruct (_ && _)%bool;[injection L as <- <- <-|discriminate L].
match type of Run with evaluate(_,?st)=_=>exact (credit_check_sound allow Env body Check st t _ M A Run I) end.
Qed.
End Invariant.
End Qz382.

Module Qz383.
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
Definition allocator_only f:=bool_decide(f=strlit "alloc").
Definition fill_helpers:=map strlit ["_node_needs_rlp";"nibble_list_to_compact";"rlp_be_len";"rlp_header_len";
"rlp_bytes_encoded_len";"rlp_value_encoded_len";"_node_rlp_begin";"mpt_fail";"node_ref_len";"rlp_list_header_len";
"rlp_put_be";"rlp_write_header";"rlp_encode_list_header";"memcpy";"rlp_encode_bytes";"memzero";"keccak_f1600";
"keccak_absorb_block";"keccak256";"node_hash_cached";"node_write_ref";"_node_rlp_finish"].
Definition fill_credit_table:=fold_left add_arena_routine fill_helpers allocator_only.
End Qz383.

Module Qz384.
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




Definition fill_push_arm:=match rlp_walk with Dec _ _ _ (Dec _ _ _ (Dec _ _ _ (Dec _ _ _
(Seq _ (If _ p _)))))=>p|_=>panLang.Skip end.
Definition fill_pop_arm:=match rlp_walk with Dec _ _ _ (Dec _ _ _ (Dec _ _ _ (Dec _ _ _
(Seq _ (If _ _ p)))))=>p|_=>panLang.Skip end.
Definition fill_decision:=match rlp_walk with Dec _ _ _ (Dec _ _ _ (Dec _ _ _ (Dec _ _ _
(Seq _ (If e _ _)))))=>e|_=>Const(n2w 0) end.
Definition fill_push_tail:=match fill_push_arm with DecCall _ _ _ _ p=>p|_=>panLang.Skip end.
Example fill_push_code:fill_push_arm=DecCall(strlit "cf")One(strlit "scratch_alloc")[Const(n2w 48)]fill_push_tail.
Proof. reflexivity. Qed.
End Qz384.

Module Qz385.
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
Open Scope N_scope.
Local Opaque guest_table evaluate.
Import Qz192 Qz1f Qz12c Qz9c Qz171.
Import asm.
Import Qz193 Qz13a Qz9d Qz129.
Import Qz194 Qz8b.
Import Qz195.
Import Qz197.
Import Qz1a7.
Import Qz196 Qz1e Qzf6 Qz70 Qz6f Qzeb Qzbf.
Import Qz1a8 Qz1d0 Qz1a9.
Lemma normal_reached_decl {F} root (start:state 64 F) k sh e p (s t:state 64 F):
reached root start (Dec k sh e p) s -> evaluate(Dec k sh e p,s)=(None,t) ->
exists v last,eval s e=Some v /\reached root start p(set_var k v s) /\evaluate(p,set_var k v s)=(None,last) /\t=leave_local s last k.
Proof.
intros Site E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E;destruct(eval s e) as [v|] eqn:V in E;[|discriminate E].
destruct(bool_decide _) eqn:Sh in E;[apply bool_decide_spec in Sh|discriminate E].
destruct(evaluate(p,_)) as [r last] eqn:R in E;injection E as -> <-.
exists v,last;split;[exact V|split;[eapply reached_child;[exact Site|apply dec_run;assumption]|auto]].
Qed.
Definition reached_delete_call {F} root (start s t:state 64 F) rv:=exists (args:list (panSem.v 64)) ls sh (entry last:state 64 F),
reached root start (function_body guestFn_htab_del) entry /\ lookup_code (code s) (strlit "htab_del") args=Some(function_body guestFn_htab_del,(ls,sh)) /\
state_frame entry=state_frame s /\ locals entry=ls /\
evaluate(function_body guestFn_htab_del,entry)=(Some(panSem.Return rv),last) /\ state_frame t=state_frame last /\ (forall tab,has_word s (strlit "t") tab -> has_word entry (strlit "t") tab).
Lemma actual_reached_deletion {F} root (start s t:state 64 F):reached root start truncate_body s ->code s=guest_table ->
evaluate(truncate_body,s)=(None,t) ->
locals t=locals s /\ exists rv,reached_delete_call root start s t rv /\ (rv<>ValWord(n2w 1) -> t=set_clock (clock t) s).
Proof.
intros Site C E;destruct(normal_reached_decl _ _ _ _ _ _ _ _ Site E) as (pos & u & _ & R1 & Tail & ->).
destruct(normal_reached_decl _ _ _ _ _ _ _ _ R1 Tail) as (leaf & z & _ & R2 & Call & ->).
lazymatch type of Call with evaluate(_,?q)=_=>set (arg_state:=q) in * end.
rewrite evaluate_eqn in Call;cbn [evaluate_body] in Call.
destruct (extra.OPT_MMAP _ _) as [args|] eqn:A in Call;try discriminate Call.
destruct (lookup_code _ _ _) as [[pc [ls sh]]|] eqn:L in Call;try discriminate Call.
assert (Fn:FLOOKUP guest_table (strlit "htab_del")=Some([(strlit "t",One);(strlit "key",One)],(function_body guestFn_htab_del,One))) by (vm_compute;reflexivity).
assert (Code:code arg_state=guest_table) by exact C.
pose proof L as Lookup;unfold lookup_code in Lookup;rewrite Code,Fn in Lookup;destruct (_ && _)%bool in Lookup;[injection Lookup as <- <- <-|discriminate Lookup].
destruct (clock arg_state=?0) eqn:Clock in Call;try discriminate Call;rewrite fix_clock_evaluate in Call.
lazymatch type of Call with context [evaluate(?p,?st)]=>set (entry:=st) in *;destruct (evaluate(p,entry)) as [[r|] last] eqn:B in Call end;try discriminate Call.
destruct r;try discriminate Call;destruct (negb _) in Call;try discriminate Call;injection Call as <-.
lazymatch goal with |- locals ?t=locals s /\ _=>set (finish:=t) end.
assert (Loc:locals finish=locals s).
{ unfold finish;apply undo_binding with (v:=pos);apply undo_binding with (v:=leaf);reflexivity. }
split;[exact Loc|exists v;split].
- exists args,(locals entry),One,entry,last;split;[eapply reached_child;[exact R2|eapply called_run with (rt:=One);exists args;split;[exact A|split;[exact L|apply N.eqb_neq;exact Clock]]]|];repeat split;try exact B;try reflexivity;try exact L.
intros tab H;cbn [extra.OPT_MMAP] in A.
assert (Ta:FLOOKUP (locals arg_state) (strlit "t")=Some(ValWord tab)).
{ unfold arg_state;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact H. }
change (FLOOKUP (locals arg_state) (strlit "t")) with (eval arg_state (Var Local (strlit "t"))) in Ta.
rewrite Ta in A;cbn [option.OPTION_BIND Basics.compose] in A.
lazymatch type of A with context [eval arg_state ?k]=>destruct (eval arg_state k) eqn:Key in A end;[|discriminate A].
cbn [option.OPTION_BIND Basics.compose] in A;injection A as <-;reflexivity.
- intro Miss;apply recover_clock;[exact Loc|exact (unsuccessful_deletion_preserves_frame entry last v C B Miss)].
Qed.
End Qz385.

Module Qz386.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Qz2f6 Qz2f4 Qz2f3 Qz1d1 Qz8e Qz8a Qz1d0 Qz159 Qz2f5 Qzc Qzb Qz100 Qzf5 Qzf.
Open Scope N_scope.
Import Qzb4 Qzd2 Qzd1 Qzdd Qzb0 Qzde Qze1 Qzaf Qz9a Qz9b Qzdb Qzd.
Local Opaque guest_table evaluate.
Lemma returning_mpt_guard_false {F} g args tail (s t:state 64 F) out:
code s=guest_table ->
evaluate(Seq (If g (panLang.Call (Some(None,None)) (strlit "mpt_fail") args) panLang.Skip) tail,s)=(Some(panSem.Return out),t) ->
eval s g=Some(ValWord(n2w 0)).
Proof.
intros C E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite fix_clock_evaluate,(evaluate_eqn (If _ _ _)) in E;cbn [evaluate_body] in E.
destruct(eval s g) as [[[w]| | ]|];try discriminate E;destruct(bool_decide(w=n2w 0)) eqn:Zero.
- apply bool_decide_spec in Zero;subst w;reflexivity.
- cbn [negb] in E;destruct(evaluate(panLang.Call _ _ _,s)) as [[r|] u] eqn:R;[injection E as -> ->|];exfalso;exact(mpt_fail_cannot_finish _ _ _ _ C R I).
Qed.
Theorem extension_record_slice {F} (s t:state 64 F) hp fp sp arr p n np nl flag out:
code s=guest_table ->arena_pointers s hp fp sp ->ordered_arenas hp fp sp ->
has_word s(strlit "arr")arr ->has_word s(strlit "p")p ->has_word s(strlit "n")n ->
FLOOKUP(locals s)(strlit "cn")=Some(panSem.RStruct[ValWord np;ValWord nl;flag]) ->
evaluate(extension_arm,s)=(Some(panSem.Return out),t) ->
exists q,out=built_record q /\memory t(q+n2w 64)%w=panSem.Word np /\memory t(q+n2w 72)%w=panSem.Word nl /\0<w2n nl.
Proof.
intros C Ptr Ord A P Narg Cn E.
pose proof(returning_mpt_guard_false _ _ _ s t out C E) as Guard.
cbn [eval] in Guard;rewrite Cn in Guard;cbn [ValWord word_cmp] in Guard.
assert(Pos:0<w2n nl).
{ destruct(N.eq_dec (w2n nl) 0) as [Zero|Pos];[|lia].
assert(Z:nl=n2w 0) by(rewrite <-Zero;apply eq_sym,n2w_w2n).
subst nl;cbn in Guard;discriminate. }
apply after_mpt_guard in E;[|exact C].
assert(Ready:forall (z u:state 64 F) q,let entry:=set_var(strlit "rec")(ValWord q)(set_locals(locals s)z) in
w2n q+88<=dimword 64 ->evaluate(frame_init(strlit "rec"),entry)=(Some(panSem.Return out),u) ->
out=built_record q /\(memory u(q+n2w 64)%w=panSem.Word np /\memory u(q+n2w 72)%w=panSem.Word nl) /\
(forall a,outside_allocation q 88 a ->memory u a=memory entry a)).
{ intros z u q entry Fit Run.
assert(Trace:store_trace entry q (built_record q) (extension_writes arr p n np nl) (frame_init(strlit "rec"))).
{ apply(extension_trace entry q arr p n np nl flag);unfold entry,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;assumption || reflexivity. }
destruct(store_trace_sound _ _ _ _ _ _ _ _ eq_refl Trace Run) as (Val & _ & Mem).
split;[exact Val|split].
- split;[rewrite Mem,read_written_offset;[reflexivity|vm_compute;reflexivity|repeat constructor]|rewrite Mem,read_written_offset;[reflexivity|vm_compute;reflexivity|repeat constructor]].
- intros a Away;rewrite Mem;apply written_outside;[repeat constructor|exact Fit|exact Away]. }
destruct(scratch_record_footprint (strlit "rec") s t hp fp sp out (fun u q=>memory u(q+n2w 64)%w=panSem.Word np /\ memory u(q+n2w 72)%w=panSem.Word nl)
C Ptr Ord Ready E) as (q & u & Val & Mem & Cell & _);exists q;rewrite Mem;tauto.
Qed.
End Qz386.

Module Qz387.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzf Qzd Qz1e Qzaf Qzc0 Qzbc Qzc1 Qzc6 Qz99 Qzb0 Qzb.
Open Scope N_scope.
Import Qzc7 Qza1 Qza2 Qzae.
Local Opaque guest_table evaluate.

Import Qzc8 Qzb7 Qz93 Qzcc Qzc3 Qzac Qzb2 Qz96 Qz88 Qz8a Qz94.

Import Qzcd Qzce Qz9b Qzd1.
Import Qzb6 Qzb5 Qzbf Qzd2 Qzd3 Qz8e Qza8 Qz22 Qz8b.
Import asm.
Import lemmas.
Import Qzd6 Qz9b Qzd1.
Import Parameters.
Import Qzd7 Qzd2.
Import Qzdb Qzd9 Qzdd Qz9a Qzb4 Qze0 Qzcb.
Import Qze1 Qze2 Qzdc Qzde Qz386.
Definition record_slice {F} (t:state 64 F) out :=
forall q,out=built_record q -> memory t(q+n2w 8)%w=Word(n2w 1) ->
exists nib len,memory t(q+n2w 64)%w=Word nib /\ memory t(q+n2w 72)%w=Word len /\ 0<w2n len.
Lemma branch_record_frame {F} (s t:state 64 F) hp fp sp br arr p n out :
code s=guest_table -> arena_pointers s hp fp sp -> ordered_arenas hp fp sp ->
w2n br+176<=w2n hp -> has_word s (strlit "br") br -> has_word s (strlit "arr") arr ->
has_word s (strlit "p") p -> has_word s (strlit "n") n ->
evaluate(scratch_site (strlit "rec2"),s)=(Some(panSem.Return out),t) ->
unchanged_above s t (w2n sp) /\ record_slice t out.
Proof.
intros C Ptr O Room B A P Narg E.
assert (Ready:forall (z u:state 64 F) q,let entry:=set_var (strlit "rec2") (ValWord q) (set_locals (locals s) z) in
w2n q+88<=dimword 64 -> evaluate(frame_init (strlit "rec2"),entry)=(Some(panSem.Return out),u) ->
out=built_record q /\ memory u (q+n2w 8)%w=Word(n2w 2) /\ (forall a,outside_allocation q 88 a -> memory u a=memory entry a)).
{ intros z u q entry Fit Run.
assert (Args:has_word entry (strlit "rec2") q /\ has_word entry (strlit "br") br /\ has_word entry (strlit "arr") arr /\ has_word entry (strlit "p") p /\ has_word entry (strlit "n") n).
{ unfold has_word,entry;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;repeat split;assumption || reflexivity. }
destruct Args as (Q & Br & Arr & Src & Len).
destruct (initialized_branch_record entry u q br arr p n out Q Br Arr Src Len Fit Run) as (Val & _ & Fields & High).
split;[exact Val|split;[exact (proj1(proj2 Fields))|exact High]]. }
destruct (scratch_record_footprint (strlit "rec2") s t hp fp sp out (fun u q=>memory u (q+n2w 8)%w=Word(n2w 2)) C Ptr O Ready E) as (q & u & Val & Mem & Node & High).
split;[exact High|intros r R Kind];rewrite Val in R;injection R as <-;rewrite Mem,Node in Kind;discriminate.
Qed.

Theorem branch_node_frame {F} (s t:state 64 F) hp fp sp arr p n out :
mapped s -> arena_pointers s hp fp sp -> ordered_arenas hp fp sp ->
has_word s (strlit "arr") arr -> has_word s (strlit "p") p -> has_word s (strlit "n") n ->
evaluate(snd alternatives,s)=(Some(panSem.Return out),t) ->
unchanged_above s t (w2n sp) /\ record_slice t out.
Proof.
intros M Ptr O A P Narg E.
destruct (returned_bind_state _ _ _ _ _ _ _ _ E) as (vs & pc & ls & rt & br & z & u & [= <-] & L & Run & Frame & ->).
assert (D:FLOOKUP guest_table (strlit "node_new_branch")=Some([],(function_body guestFn_node_new_branch,One))) by (vm_compute;reflexivity).
unfold lookup_code in L;rewrite (proj1 M),D in L;destruct (_ && _)%bool;[injection L as <- <- <-|discriminate L].
match type of Run with evaluate(_,?st)=_=>set (input:=st) in * end.
assert (Al:alignment.aligned 3 hp) by exact (proj1 (proj2 (proj2 (proj2 (proj2 (proj2 O)))))).
pose proof (branch_fresh input z hp _ (proj1 M) (proj1 Ptr) (proj1 (proj2 O)) Al Run) as Fresh.
destruct (fresh_node_arenas input z hp fp sp 176 _ Ptr O Fresh) as (Pt & Ot).
assert (Floor:w2n heap_limit<=w2n sp) by (change (w2n heap_limit) with scratchStart;destruct O as (_ & _ & Low & Order & _);lia).
destruct Fresh as (-> & Room & Limit & _ & Other).
match type of Frame with evaluate(_,?st)=_=>set (entry:=st) in * end.
assert (Fields:has_word entry (strlit "br") hp /\ has_word entry (strlit "arr") arr /\ has_word entry (strlit "p") p /\ has_word entry (strlit "n") n).
{ unfold entry,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;repeat split;assumption || reflexivity. }
destruct Fields as (B & Arr & Src & Len).
assert (C:code entry=guest_table) by exact (eq_trans (evaluate_code_invariant _ _ _ _ Run) (proj1 M)).
destruct(branch_record_frame entry u _ fp sp hp arr p n out C Pt Ot Room B Arr Src Len Frame) as (High & Slice).
split;[|exact Slice];intros a Above;change(memory u a=memory s a);rewrite High by exact Above;apply Other;right;clear -Above Room Limit Floor;lia.
Qed.

Lemma extension_record_frame {F} (s t:state 64 F) hp fp sp arr p n np nl flag out :
code s=guest_table -> arena_pointers s hp fp sp -> ordered_arenas hp fp sp ->
has_word s (strlit "arr") arr -> has_word s (strlit "p") p -> has_word s (strlit "n") n ->
FLOOKUP (locals s) (strlit "cn")=Some(panSem.RStruct [ValWord np;ValWord nl;flag]) ->
evaluate(extension_arm,s)=(Some(panSem.Return out),t) -> unchanged_above s t (w2n sp) /\ record_slice t out.
Proof.
intros C Ptr O A P Narg Cn E.
destruct(extension_record_slice s t hp fp sp arr p n np nl flag out C Ptr O A P Narg Cn E) as (r & V & Nib & Len & Pos).
split;[|intros x X Kind;rewrite V in X;injection X as <-;exists np,nl;auto].
apply after_mpt_guard in E;[|exact C].
assert (Ready:forall (z u:state 64 F) q,let entry:=set_var (strlit "rec") (ValWord q) (set_locals (locals s) z) in
w2n q+88<=dimword 64 -> evaluate(frame_init (strlit "rec"),entry)=(Some(panSem.Return out),u) ->
out=built_record q /\ True /\ (forall a,outside_allocation q 88 a -> memory u a=memory entry a)).
{ intros z u q entry Fit Run.
assert (R:record_ready entry u q out ExtensionFrame).
{ apply (initialized_extension_record entry u q arr p n np nl flag out);try assumption;
unfold entry,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;assumption || reflexivity. }
destruct R as (Val & _ & _ & High);auto. }
destruct (scratch_record_footprint _ s t hp fp sp out (fun _ _=>True) C Ptr O Ready E) as (q & u & Val & Mem & _ & High).
exact High.
Qed.


Theorem pair_node_frame {F} (s t:state 64 F) hp fp sp arr p n out :
mapped s -> arena_pointers s hp fp sp -> ordered_arenas hp fp sp ->
has_word s (strlit "arr") arr -> has_word s (strlit "p") p -> has_word s (strlit "n") n ->
evaluate(fst alternatives,s)=(Some(panSem.Return out),t) ->
unchanged_above s t (w2n sp) /\ record_slice t out.
Proof.
intros M Ptr O A P Narg E.
destruct (decode_pair_prefix s t hp fp sp arr p n out M Ptr O A P Narg E)
as (u & final & next & path & len & flag & Mu & Pu & Ou & Rise & High & Au & Src & Size & Cn & G & Mem & Finish).
assert(After:unchanged_above u final (w2n sp) -> record_slice final out ->
unchanged_above s t (w2n sp) /\ record_slice t out).
{ intros H Slice;split;[intros a Lo;rewrite Mem,H,High by exact Lo;reflexivity|unfold record_slice in *;rewrite Mem;exact Slice]. }
destruct (pair_arms u final out Finish) as [Leaf|Ext].
- destruct (decode_leaf_node u final next fp sp path len flag p n out Mu Pu Ou Cn Src Size Leaf) as (Val & Room & Pt & Ot & Kept).
apply After;[exact Kept|intros q Eq;rewrite Val in Eq;discriminate].
- destruct(extension_record_frame u final next fp sp arr p n path len (ValWord flag) out (proj1 Mu) Pu Ou Au Src Size Cn Ext) as [H S];auto.
Qed.


Theorem list_node_frame {F} (s t:state 64 F) hp fp sp p n out :
mapped s -> arena_pointers s hp fp sp -> ordered_arenas hp fp sp ->
has_word s (strlit "p") p -> has_word s (strlit "n") n ->
evaluate(list_site,s)=(Some(panSem.Return out),t) ->
unchanged_above s t (w2n sp) /\ record_slice t out.
Proof.
intros M Ptr O P Narg E.
destruct (decode_list_dispatch s t hp fp sp out M Ptr O E) as (count & entry & final & Frame & Me & Arr & Local & G & Mem & Paths).
assert (Pe:has_word entry (strlit "p") p) by (unfold has_word;rewrite Local by discriminate;exact P).
assert (Ne:has_word entry (strlit "n") n) by (unfold has_word;rewrite Local by discriminate;exact Narg).
destruct Paths as [(-> & Pair)|(-> & Branch)];destruct Frame as (_ & Alloc & Ord & _ & High).
- destruct(pair_node_frame entry final _ fp sp hp p n out Me Alloc Ord Arr Pe Ne Pair) as [Kept Slice].
split;[intros a Lo;rewrite Mem,Kept,High by exact Lo;reflexivity|unfold record_slice in *;rewrite Mem;exact Slice].
- destruct(branch_node_frame entry final _ fp sp hp p n out Me Alloc Ord Arr Pe Ne Branch) as [Kept Slice].
split;[intros a Lo;rewrite Mem,Kept,High by exact Lo;reflexivity|unfold record_slice in *;rewrite Mem;exact Slice].
Qed.
End Qz387.

Module Qz388.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Qzf Qzb Qz1e Qzaf Qz9b Qzb0 Qzcd Qzd2 Qzc7 Qzc6 Qzc8 Qzda Qzdb.
Open Scope N_scope.
Local Opaque guest_table evaluate.

Import asm.
Import Qzd Qzdc Qzc4 Qz96 Qz9d Qz9c Qzd1 Qzdd Qzae.
Import Ast.
Import Parameters.
Import Qz99 Qze2 Qze1 Qzb8 Qze0.
Import Qz387 Qze3.
Theorem decode_step_slice {F} (s t:state 64 F) hp fp sp p n out :
mapped s -> arena_pointers s hp fp sp -> ordered_arenas hp fp sp ->
has_word s (strlit "p") p -> has_word s (strlit "n") n ->
evaluate(function_body guestFn__decode_step,s)=(Some(panSem.Return out),t) ->
unchanged_above s t (w2n sp) /\ record_slice t out.
Proof.
intros M Ptr O P Narg E;unfold function_body in E;cbn [guestFn__decode_step body] in E.
destruct (returned_decl _ _ _ _ _ _ _ E) as (it0 & u & It & R1 & ->).
destruct (returned_decl _ _ _ _ _ _ _ R1) as (e0 & v & Ev & R2 & ->).
match type of R2 with evaluate(_,?st)=_=>set (entry:=st) in * end.
destruct (after_caught_rlp _ _ _ _ entry v _ (proj1 M) R2) as (args & block & ls & rt & val & z & Args & L & Run & Tail).
assert (Fr:framed s (set_locals ls (dec_clock entry)) hp fp sp) by
(split;[exact M|split;[exact O|split;[exact Ptr|split;repeat split;intros;reflexivity]]]).
destruct (full_framed _ _ _ _ L _ _ _ _ _ _ _ Fr Run) as (Mz & Oz & Pz & Low & High).
match type of Tail with evaluate(_,?st)=_=>set (body_entry:=st) in * end.
destruct (before_list _ _ body_entry v out (proj1 Mz) Tail) as [(Val & ->)|List].
- split;[exact High|intros q Eq;rewrite Val in Eq;discriminate].
- assert (Src:has_word body_entry (strlit "p") p /\ has_word body_entry (strlit "n") n).
{ unfold body_entry,entry,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto. }
destruct(list_node_frame body_entry v hp fp sp p n out Mz Pz Oz (proj1 Src) (proj2 Src) List) as (Kept & Slice).
split;[intros a Lo;change(memory v a=memory s a);rewrite Kept by exact Lo;apply High,Lo|exact Slice].
Qed.

Corollary decode_call_slice {F} args pc ls rt (s t:state 64 F) hp fp sp out :
lookup_code guest_table (strlit "_decode_step") args=Some(pc,(ls,rt)) ->
mapped s -> arena_pointers s hp fp sp -> ordered_arenas hp fp sp ->
evaluate(pc,set_locals ls s)=(Some(panSem.Return out),t) ->
unchanged_above s t (w2n sp) /\ record_slice t out.
Proof.
assert (D:FLOOKUP guest_table (strlit "_decode_step")=Some ([(strlit "db",One);(strlit "p",One);(strlit "n",One)],(function_body guestFn__decode_step,Comb [One;One]))) by (vm_compute;reflexivity).
intros L M P O E;unfold lookup_code in L;rewrite D in L;destruct (_ && _)%bool eqn:B;[injection L as <- <- <-|discriminate L].
apply Bool.andb_true_iff in B as [_ R];apply bool_decide_spec in R.
inversion R as [|? db ? rest DB R1];subst;clear R.
inversion R1 as [|? p ? rem Pshape R2];subst;clear R1.
inversion R2 as [|? n ? tail Nshape R3];subst;clear R2.
inversion R3;subst;clear R3.
destruct p as [[p]| | ],n as [[n]| | ];try discriminate Pshape;try discriminate Nshape.
eapply (decode_step_slice _ _ hp fp sp p n out) in E;[exact E|exact M|exact P|exact O| |].
all: match goal with |- has_word _ ?key ?w => change (FLOOKUP (FEMPTY |+ (strlit "db",db) |+ (strlit "p",ValWord p) |+ (strlit "n",ValWord n)) key=Some(ValWord w)) end;rewrite !FLOOKUP_UPDATE;reflexivity.
Qed.
End Qz388.

Module Qz389.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzf Qzd Qz1e Qzaf Qzc0 Qzbc Qzc1 Qzc6 Qz99 Qzb0 Qzb.
Open Scope N_scope.
Import Qzc7 Qza1 Qza2 Qzae.
Local Opaque guest_table evaluate.

Import Qzc8 Qzb7 Qz93 Qzcc Qzc3 Qzac Qzb2 Qz96 Qz88 Qz8a Qz94.

Import Qz22 Qz9d Qz9c Qzcb Qzcd Qzb1 Qzb4.
Import asm.
Import lemmas.
Local Opaque guest_table evaluate.
Import list.
Import alignment.
Import Parameters SourceSemantics.
Import Qz9b Qzca Qzd0.
Import Qze0 Qzd1 Qzc9.

Import Qzb3 Qzdf.
Definition saved_slice (mem:word64->word_lab 64) (rec nib len:word64) :=
mem(rec+n2w 64)%w=Word nib /\ mem(rec+n2w 72)%w=Word len.
End Qz389.

Module Qz38a.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzf Qzd Qz1e Qzaf Qzc0 Qzbc Qzc1 Qzc6 Qz99 Qzb0 Qzb.
Open Scope N_scope.
Import Qzc7 Qza1 Qza2 Qzae.
Local Opaque guest_table evaluate.

Import Qzc8 Qzb7 Qz93 Qzcc Qzc3 Qzac Qzb2 Qz96 Qz88 Qz8a Qz94.

Import Qz22 Qz9d Qz9c Qzcb Qzcd Qzb1 Qzb4.
Import asm.
Import lemmas.
Local Opaque guest_table evaluate.
Import list.
Import alignment.
Import Parameters SourceSemantics.
Import Qz9b Qzca Qzd0.
Import Qze0 Qzd1 Qzc9.

Import Qze5.
Import Qzc4 Qza8 Qze6 Qzc3 Qzcf Qze7.
Lemma occupancy_frame {F} (s t:state 64 F) root lo hi f fs guard :
has_word s top_key root -> hi<=dimword 64 -> witness_chain (memory s) lo hi root (f::fs) ->
evaluate(If guard (panLang.Store (increment top_key (n2w 40))
(Op Add [panLang.Load One (increment top_key (n2w 40));panLang.Const(n2w 1)])) panLang.Skip,s)=(None,t) ->
unchanged_above s t (w2n root+88).
Proof.
intros Top Bound Chain Run;rewrite evaluate_eqn in Run;cbn [evaluate_body] in Run.
destruct (eval s guard) as [[[b]| | ]|];try discriminate Run.
destruct (negb _).
- destruct (stored_value _ _ _ _ Run) as (v & Val).
destruct (addition_inputs _ _ _ _ Val) as (x & y & _ & _ & ->).
destruct (stored_word _ _ _ _ _ _ (increment_eval _ _ _ _ Top) Val Run) as (_ & _ & Other).
intros a Above;apply Other;intros ->;destruct Chain as (_ & _ & High & _);rewrite frame_slot_offset in Above by lia;lia.
- rewrite evaluate_eqn in Run;injection Run as <-;intros a Above;reflexivity.
Qed.

Lemma advance_cursor_frame {F} (s t:state 64 F) root lo hi slot fs :
slot<15 -> has_word s top_key root -> has_word s (strlit "i") (n2w slot) ->
hi<=dimword 64 -> witness_chain (memory s) lo hi root (BranchFrame slot::fs) ->
evaluate(advance_branch,s)=(None,t) -> unchanged_above s t (w2n root+88).
Proof.
intros Small Top Index Cap Chain Run.
destruct (seq_done _ _ _ _ Run) as (u & Inc & Test).
destruct (assignment_state _ _ _ _ Inc) as (i & I & ->).
pose proof (increment_eval s _ _ (n2w 1) Index) as Add;unfold increment in Add.
rewrite Add,word_add_n2w in I;injection I as <-.
set (u:=set_var (strlit "i") (ValWord(n2w(slot+1))) s) in *.
rewrite evaluate_eqn in Test;cbn [evaluate_body eval] in Test.
assert (IU:has_word u (strlit "i") (n2w(slot+1))).
{ unfold u,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity. }
rewrite IU in Test;cbn [ValWord word_cmp] in Test.
assert (Cmp:word_lt (n2w(slot+1):word 64) (n2w 16)=true).
{ apply WORD_LT;left;rewrite !word_msb_w2n,!w2n_n2w.
change ((9223372036854775808<=?(slot+1) mod 18446744073709551616)=false /\
(slot+1) mod 18446744073709551616<16).
rewrite N.mod_small by lia;split;[apply N.leb_gt|];lia. }
rewrite Cmp in Test.
destruct (seq_done _ _ _ _ Test) as (v & Store & Assigns).
assert (TU:has_word u top_key root).
{ unfold u,has_word,top_key;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Top. }
pose proof (increment_eval u _ _ (n2w 32) TU) as Addr;unfold increment,top_key in Addr.
destruct (stored_word u v _ (Var Local (strlit "i")) _ _ Addr IU Store) as (_ & W & Other).
pose proof (updated_branch_cursor (memory u) (memory v) root lo hi slot fs Cap Small Chain W Other) as New.
destruct (store_keeps_bindings _ _ _ _ Store) as (L & G).
destruct (seq_done _ _ _ _ Assigns) as (z & S & M).
assert (IV:has_word v (strlit "i") (n2w(slot+1))) by (unfold has_word;rewrite L;exact IU).
pose proof (assign_from_word _ _ _ _ _ IV S) as ->.
destruct (assignment_state _ _ _ _ M) as (m & [= <-] & ->).
intros a Above;change (memory v a=memory s a);apply Other;intros ->;destruct Chain as (_ & _ & High & _);rewrite frame_slot_offset in Above by lia;lia.
Qed.

Lemma last_cursor_frame {F} (s t:state 64 F) hp fp sp hi br root fs :
mapped s -> arena_pointers s hp fp sp -> ordered_arenas hp fp sp ->
has_word s top_key root -> has_word s (strlit "i") (n2w 15) ->
has_word s branch_node_key br -> has_word s empty_mode (n2w 0) ->
w2n br+176<=w2n sp -> hi<=dimword 64 -> witness_chain (memory s) (w2n sp) hi root (BranchFrame 15::fs) ->
evaluate(advance_branch,s)=(None,t) -> unchanged_above s t (w2n root+88).
Proof.
intros M P O Top Idx Br Mode Room Cap Chain E.
destruct (seq_done _ _ _ _ E) as (u & Inc & Test).
destruct (assignment_state _ _ _ _ Inc) as (i & I & ->).
pose proof (increment_eval s _ _ (n2w 1) Idx) as Add;unfold increment in Add.
rewrite Add,word_add_n2w in I;injection I as <-.
set (start:=set_var (strlit "i") (ValWord(n2w 16)) s) in *.
rewrite evaluate_eqn in Test;cbn [evaluate_body eval] in Test.
assert (IU:has_word start (strlit "i") (n2w 16)) by (unfold start,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
change (15+1) with 16 in Test;fold start in Test;rewrite IU in Test.
change (evaluate(last_slot,start)=(None,t)) in Test.
assert (Words:has_word start top_key root /\ has_word start branch_node_key br /\ has_word start empty_mode (n2w 0)).
{ unfold start,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;repeat split;assumption. }
destruct Words as [T [B Md]].

pose proof Chain as Live;destruct Chain as (_ & Low & Hi & Fields & prev & Link & Ch).
destruct (last_slot_footprint start t hp fp sp hi br root prev fs M P O B T Link Room Cap Live Test) as (_ & High).
intros a Above;apply High;lia.
Qed.
End Qz38a.

Module Qz38b.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzf Qzd Qz1e Qzaf Qzc0 Qzbc Qzc1 Qzc6 Qz99 Qzb0 Qzb.
Open Scope N_scope.
Import Qzc7 Qza1 Qza2 Qzae.
Local Opaque guest_table evaluate.

Import Qzc8 Qzb7 Qz93 Qzcc Qzc3 Qzac Qzb2 Qz96 Qz88 Qz8a Qz94.

Import Qz22 Qz9d Qz9c Qzcb Qzcd Qzb1 Qzb4.
Import asm.
Import lemmas.
Local Opaque guest_table evaluate.
Import list.
Import alignment.
Import Parameters SourceSemantics.
Import Qz9b Qzca Qzd0.
Import Qze0 Qzd1 Qzc9.

Import Qze5.
Import Qzc4 Qza8 Qze6 Qzc3 Qzcf Qze7.
Import Qze8.
Import Qz38a Qz389.
Lemma branch_updates_frame {F} (s t:state 64 F) hp fp sp hi br root rv slot fs :
mapped s -> arena_pointers s hp fp sp -> ordered_arenas hp fp sp ->
has_word s top_key root -> has_word s (strlit "i") (n2w slot) -> has_word s branch_node_key br ->
has_word s (strlit "result") rv -> has_word s empty_mode (n2w 0) ->
w2n br+176<=w2n sp -> hi<=dimword 64 -> witness_chain (memory s) (w2n sp) hi root (BranchFrame slot::fs) ->
evaluate(branch_updates,s)=(None,t) -> unchanged_above s t (w2n root+88).
Proof.
intros M P O Top Idx Br Rv Md Room Cap Chain E.
assert (Valid:slot<16) by exact (proj1 (proj1 (proj2 (proj2 (proj2 Chain))))).
destruct (seq_done _ _ _ _ E) as (u & Child & Tail);destruct (seq_done _ _ _ _ Tail) as (v & Occ & Cursor).
destruct (stored_word s u child_address (Var Local (strlit "result")) _ _ (child_address_eval s br slot Br Idx) Rv Child) as (_ & _ & Other).
destruct (store_keeps_bindings _ _ _ _ Child) as (L & G).
assert (High:unchanged_above s u (w2n sp)).
{ intros a Bound;apply Other;intros ->;rewrite frame_slot_offset in Bound by (pose proof (w2n_lt sp);lia);lia. }
assert (Cu:witness_chain (memory u) (w2n sp) hi root (BranchFrame slot::fs)).
{ apply (witness_chain_protected _ (memory s) _ (w2n sp));try assumption;try lia;intros a [B _];apply High,B. }
assert (Tu:has_word u top_key root) by (unfold has_word;rewrite L;exact Top).
pose proof (occupancy_frame u v root (w2n sp) hi _ fs _ Tu Cap Cu Occ) as Middle.
destruct (update_occupancy u v root (w2n sp) hi _ fs _ Tu Cap Cu Occ) as (Lv & Gv & Cv).
assert (Keep:forall key w,has_word s key w -> has_word v key w) by (intros key w V;unfold has_word;rewrite Lv,L;exact V).
assert(End:unchanged_above v t (w2n root+88)).
{ destruct(N.ltb_spec slot 15) as [Small|Last].
- exact(advance_cursor_frame v t root (w2n sp) hi slot fs Small (Keep _ _ Top) (Keep _ _ Idx) Cap Cv Cursor).
- assert(slot=15) by lia;subst slot;apply(last_cursor_frame v t hp fp sp hi br root fs);try assumption;try(apply Keep;assumption).
+ eapply mapped_preserved;[exact Occ|eapply mapped_preserved;[exact Child|exact M]].
+ unfold arena_pointers;rewrite Gv,G;exact P. }
intros a Above;rewrite End,Middle by exact Above;apply High;destruct Chain as (_ & Low & _);lia.
Qed.
Lemma resume_branch_frame {F} (s t:state 64 F) hp fp sp hi br root rv slot fs :
mapped s -> arena_pointers s hp fp sp -> ordered_arenas hp fp sp ->
has_word s top_key root -> has_word s (strlit "result") rv -> has_word s empty_mode (n2w 0) ->
memory s (root+n2w 16)%w=Word br -> w2n br+176<=w2n sp -> hi<=dimword 64 ->
witness_chain (memory s) (w2n sp) hi root (BranchFrame slot::fs) ->
evaluate(resume_branch,s)=(None,t) -> unchanged_above s t (w2n root+88).
Proof.
intros M P O Top Rv Mode Payload Room Cap Chain E.
destruct (normal_decl _ _ _ _ _ _ E) as (b & u & Loaded & B & ->).
rewrite (frame_load_value _ _ _ _ _ Top Payload Loaded) in B.
set (start:=set_var (strlit "br") (ValWord br) s) in B.
destruct (normal_decl _ _ _ _ _ _ B) as (i & v & Read & Updates & ->).
assert (T:has_word start top_key root) by (unfold start,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Top).
pose proof (proj2 (proj2 (proj1 (proj2 (proj2 (proj2 Chain)))))) as Cursor.
rewrite (frame_load_value start root 32 _ _ T Cursor Read) in Updates.
set (entry:=set_var (strlit "i") (ValWord(n2w slot)) start) in Updates.
assert (Words:has_word entry top_key root /\ has_word entry (strlit "i") (n2w slot) /\
has_word entry branch_node_key br /\ has_word entry (strlit "result") rv /\ has_word entry empty_mode (n2w 0)).
{ unfold entry,start,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;repeat split;assumption || reflexivity. }
destruct Words as (T' & I & Br & R & Md).

exact(branch_updates_frame entry v hp fp sp hi br root rv slot fs M P O T' I Br R Md Room Cap Chain Updates).
Qed.

Theorem branch_iteration_frame {F} (s t:state 64 F) hp fp sp hi br root rv slot fs :
mapped s -> arena_pointers s hp fp sp -> ordered_arenas hp fp sp ->
has_word s top_key root -> has_word s (strlit "result") rv -> has_word s empty_mode (n2w 0) ->
memory s (root+n2w 16)%w=Word br -> w2n br+176<=w2n sp -> w2n rv+32<=w2n sp -> hi<=dimword 64 ->
witness_chain (memory s) (w2n sp) hi root (BranchFrame slot::fs) ->
evaluate(snd witness_loop,s)=(None,t) -> unchanged_above s t (w2n root+88).
Proof.
intros M Ptr O Top R Md Br Room Safe Cap Chain E.
rewrite (enter_resume s root Md Top (proj1 Chain)) in E.
destruct (normal_decl _ _ _ _ _ _ E) as (hash & u & Read & Body & ->).
set (start:=set_var (strlit "hash") hash s) in Body.
destruct (seq_done _ _ _ _ Body) as (z & Update & Dispatch).
assert (Local:forall key w,key<>strlit "hash" -> has_word s key w -> has_word start key w).
{ intros key w D V;unfold start,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct (decide _);congruence. }
destruct (hash_store_effect start z rv sp (Local (strlit "result") rv ltac:(discriminate) R) Safe Update) as (G & L & Above).
assert (Copy:forall i,i<88 -> memory z (root+n2w i)%w=memory s (root+n2w i)%w).
{ intros i I;apply Above;destruct Chain as (_ & Low & High & _);rewrite frame_slot_offset by lia;lia. }
assert (Words:forall key w,key<>strlit "hash" -> has_word s key w -> has_word z key w)
by (intros key w D V;unfold has_word;rewrite L;apply Local;assumption).
assert (Tz:has_word z top_key root) by (apply Words;[discriminate|exact Top]).
assert (K:memory z (root+n2w 8)%w=Word(n2w 2)).
{ rewrite Copy by lia;exact (proj1 (proj2 (proj1 (proj2 (proj2 (proj2 Chain)))))). }
pose proof (branch_kind_dispatch z u root _ _ Tz K Dispatch) as Run.
assert (Cz:witness_chain (memory z) (w2n sp) hi root (BranchFrame slot::fs)).
{ apply (witness_chain_protected _ (memory s) _ (w2n sp));try assumption;try lia.
intros a [Low _];exact (Above a Low). }
assert (Pz:arena_pointers z hp fp sp) by (unfold arena_pointers;rewrite G;exact Ptr).

pose proof (resume_branch_frame z u hp fp sp hi br root rv slot fs (mapped_preserved _ _ _ _ Update M)
Pz O Tz (Words (strlit "result") rv ltac:(discriminate) R) (Words empty_mode (n2w 0) ltac:(discriminate) Md)
ltac:(rewrite Copy by lia;exact Br) Room Cap Cz Run) as Resume.
intros a At;change(memory u a=memory s a);rewrite Resume by exact At;apply Above;destruct Chain as (_ & Low & _);lia.
Qed.
End Qz38b.

Module Qz38c.
Import lemmas.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Qzf Qzb Qz1e Qzaf Qz9b Qzb0 Qzcd Qzd2 Qzc7 Qzc6 Qzc8 Qzda Qzdb.
Open Scope N_scope.
Local Opaque guest_table evaluate.

Import asm.
Import Qzd Qzdc Qzc4 Qz96 Qz9d Qz9c Qzd1 Qzdd Qzae.
Import Ast.
Import Parameters.
Import Qz99 Qze2 Qze1 Qzb8 Qze0.
Import Qze3 Qzb3 Qzb2 Qzac Qz8a Qz22 Qzb1 Qzdf Qzc2 Qz8e Qzb4.
Import Qz387 Qz388 Qze4 Qz389.
Lemma install_write_address {F} (s t:state 64 F) tag q top :
FLOOKUP(locals s)(strlit "d")=Some(panSem.RStruct[tag;ValWord q]) ->
has_word s top_key top ->
evaluate(install_witness,s)=(None,t) -> memory t q=Word top /\ forall a,a<>q -> memory t a=memory s a.
Proof.
intros D Top E.
destruct(seq_done _ _ _ _ E) as (u & Link & Tail).
assert(Addr:eval s (Op Add [pushed_pointer;panLang.Const(n2w 0)])=Some(ValWord q)).
{ cbn [pushed_pointer eval extra.OPT_MMAP];rewrite D;change(Some(ValWord(q+n2w 0)%w)=Some(ValWord q));rewrite(proj1 WORD_ADD_0);reflexivity. }
destruct(stored_word s u _ (Var Local top_key) q top Addr Top Link) as (_ & Stored & Other).
destruct(seq_done _ _ _ _ Tail) as (v & AssignTop & Rest).
destruct(seq_done _ _ _ _ Rest) as (z & Choose & Mode).
destruct(assignment_state _ _ _ _ AssignTop) as (p & _ & ->).
destruct(assignment_state _ _ _ _ Mode) as (m & _ & ->).
assert(Keep:memory z=memory u).
{ rewrite evaluate_eqn in Choose;cbn [evaluate_body] in Choose.
destruct(eval _ _) as [[[w]| | ]|] in Choose;try discriminate Choose.
destruct(negb _) in Choose;destruct(assignment_state _ _ _ _ Choose) as (v & _ & ->);reflexivity. }
cbn [set_var set_locals memory];rewrite Keep;split;[exact Stored|exact Other].
Qed.

Theorem decode_iteration_slice {F} (s t:state 64 F) hp fp sp root fs :
mapped s -> arena_pointers s hp fp sp -> ordered_arenas hp fp sp ->
has_word s top_key root -> has_word s empty_mode (n2w 1) ->
witness_chain (memory s) (w2n sp) scratchEnd root fs -> branch_owners (memory s) root fs (w2n hp) ->
evaluate(snd witness_loop,s)=(None,t) ->
unchanged_above s t (w2n sp) /\
((has_word t empty_mode (n2w 0) /\ has_word t top_key root) \/ exists q,has_word t top_key q /\ has_word t empty_mode (n2w 2) /\ memory t q=Word root /\ w2n q+88<=w2n sp /\
(memory t(q+n2w 8)%w=Word(n2w 1) -> exists nib len,saved_slice (memory t) q nib len /\ 0<w2n len)).
Proof.
intros M Ptr O Top Mode Chain Owners E;rewrite (enter_decode s Mode) in E.
destruct (normal_bind _ _ _ _ _ _ _ E) as (args & pc & ls & rt & val & z & u & Args & L & Run & Tail & ->).
rewrite (proj1 M) in L.
destruct (decode_step_call _ _ _ _ (dec_clock s) z hp fp sp root fs val L M Ptr O Chain Owners Run) as (next & Rise & Post).
destruct(decode_call_slice _ _ _ _ (dec_clock s) z hp fp sp val L M Ptr O Run) as [High Slice].
set (entry:=set_var (strlit "d") val (set_locals (locals s) z)) in *.
assert (D:FLOOKUP (locals entry) (strlit "d")=Some val) by (unfold entry;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert (T:has_word entry top_key root) by (unfold entry,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Top).
assert(Child:forall child,val=panSem.RStruct [ValWord(n2w 0);ValWord child] ->
unchanged_above s (leave_local s u (strlit "d")) (w2n sp) /\ (has_word (leave_local s u (strlit "d")) empty_mode (n2w 0) /\ has_word (leave_local s u (strlit "d")) top_key root)).
{ intros child V;rewrite V in D;rewrite(child_decode_tail entry u child D Tail).
split;[exact High|split];apply leave_word;[discriminate|unfold has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity|discriminate|unfold has_word,top_key;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Top]. }
destruct Post as [(V & _)|[(child & V & _)|(f & (q & V & NZ & Floor & Room & Pt & Ot & Fields & Ch) & Own)]].
- destruct(Child (n2w 0) V);auto.
- destruct(Child child V);auto.
- rewrite V in D;pose proof(record_decode_tail entry u q D Tail) as Install.
pose proof(install_write_address entry u (ValWord(n2w 1)) q root D T Install) as [Stored Keep].
assert(Lim:w2n sp<=scratchEnd) by (destruct O as (_ & _ & _ & _ & B & _);exact B).
destruct(install_witness_state entry u (ValWord(n2w 1)) q root (w2n fp) (w2n sp) scratchEnd fs f D T NZ Floor Room Lim ltac:(vm_compute;discriminate) Fields Ch Install)
as (_ & Top' & Mode' & _).
split.
+ intros a Lo;change(memory u a=memory s a);rewrite Keep by(intro Eq;subst;lia);apply High,Lo.
+ right;exists q;split;[apply leave_word;[discriminate|exact Top']|split;[apply leave_word;[discriminate|exact Mode']|]].
split;[exact Stored|split;[exact Room|]].
assert(Away:forall i,0<i<88 -> (q+n2w i)%w<>q).
{ intros i B Eq;apply(f_equal w2n) in Eq;rewrite frame_slot_offset in Eq by(pose proof(w2n_lt sp);lia);lia. }
intros K;change(memory u(q+n2w 8)%w=Word(n2w 1)) in K;rewrite Keep in K by(apply Away;lia).
destruct(Slice q V K) as (nib & len & Nib & Len & Pos).
exists nib,len;split;[|exact Pos];change(saved_slice (memory u) q nib len);unfold saved_slice;rewrite !Keep by(apply Away;lia);auto.
Qed.
End Qz38c.

Module Qz38d.
Import lemmas.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Qzf Qzb Qz1e Qzaf Qz9b Qzb0 Qzcd Qzd2 Qzc7 Qzc6 Qzc8 Qzda Qzdb.
Open Scope N_scope.
Local Opaque guest_table evaluate.

Import asm.
Import Qzd Qzdc Qzc4 Qz96 Qz9d Qz9c Qzd1 Qzdd Qzae.
Import Ast.
Import Parameters.
Import Qz99 Qze2 Qze1 Qzb8 Qze0.
Import Qze3 Qzb3 Qzb2 Qzac Qz8a Qz22 Qzb1 Qzdf Qzc2 Qz8e Qzb4.
Import Qz387 Qz388 Qze4 Qz389.
Import Qz38b Qzea Qz38c.
Definition positive_slice (mem:word64->word_lab 64) root :=
mem(root+n2w 8)%w=Word(n2w 1) -> exists nib len,saved_slice mem root nib len /\ 0<w2n len.
Inductive sliced_stack (mem:word64->word_lab 64) : word64 -> Prop :=
| sliced_empty : sliced_stack mem (n2w 0)
| sliced_push root prev : root<>n2w 0 -> mem root=Word prev -> positive_slice mem root ->
sliced_stack mem prev -> sliced_stack mem root.
End Qz38d.

Module Qz38e.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzf Qzd Qz1e Qzaf Qzc0 Qzbc Qzc1 Qzc6 Qz99 Qzb0 Qzb.
Open Scope N_scope.
Import Qzc7 Qza1 Qza2 Qzae.
Local Opaque guest_table evaluate.

Import Qzc8 Qzb7 Qz93 Qzcc Qzc3 Qzac Qzb2 Qz96 Qz88 Qz8a Qz94.

Import Qz22 Qz9d Qz9c Qzcb Qzcd Qzb1 Qzb4.
Import asm.
Import lemmas.
Local Opaque guest_table evaluate.
Import list.
Import alignment.
Import Parameters SourceSemantics.
Import Qz9b Qzca Qzd0.
Import Qze0 Qzd1 Qzc9.

Import Qze5.
Import Qzc4 Qza8 Qze6 Qzc3 Qzcf Qze7.
Lemma occupancy_link {F} (s t:state 64 F) root lo hi f fs guard :
has_word s top_key root -> hi<=dimword 64 -> witness_chain (memory s) lo hi root (f::fs) ->
evaluate(If guard (panLang.Store (increment top_key (n2w 40))
(Op Add [panLang.Load One (increment top_key (n2w 40));panLang.Const(n2w 1)])) panLang.Skip,s)=(None,t) ->
memory t root=memory s root.
Proof.
intros Top Bound Chain Run;rewrite evaluate_eqn in Run;cbn [evaluate_body] in Run.
destruct (eval s guard) as [[[b]| | ]|];try discriminate Run.
destruct (negb _).
- destruct (stored_value _ _ _ _ Run) as (v & Val).
destruct (addition_inputs _ _ _ _ Val) as (x & y & _ & _ & ->).
destruct (stored_word _ _ _ _ _ _ (increment_eval _ _ _ _ Top) Val Run) as (_ & _ & Other).
apply Other;intro Eq;apply(f_equal w2n) in Eq;destruct Chain as (_ & _ & High & _);rewrite frame_slot_offset in Eq by lia;lia.
- rewrite evaluate_eqn in Run;injection Run as <-;reflexivity.
Qed.

Lemma advance_cursor_link {F} (s t:state 64 F) root lo hi slot fs :
slot<15 -> has_word s top_key root -> has_word s (strlit "i") (n2w slot) ->
hi<=dimword 64 -> witness_chain (memory s) lo hi root (BranchFrame slot::fs) ->
evaluate(advance_branch,s)=(None,t) -> memory t root=memory s root.
Proof.
intros Small Top Index Cap Chain Run.
destruct (seq_done _ _ _ _ Run) as (u & Inc & Test).
destruct (assignment_state _ _ _ _ Inc) as (i & I & ->).
pose proof (increment_eval s _ _ (n2w 1) Index) as Add;unfold increment in Add.
rewrite Add,word_add_n2w in I;injection I as <-.
set (u:=set_var (strlit "i") (ValWord(n2w(slot+1))) s) in *.
rewrite evaluate_eqn in Test;cbn [evaluate_body eval] in Test.
assert (IU:has_word u (strlit "i") (n2w(slot+1))).
{ unfold u,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity. }
rewrite IU in Test;cbn [ValWord word_cmp] in Test.
assert (Cmp:word_lt (n2w(slot+1):word 64) (n2w 16)=true).
{ apply WORD_LT;left;rewrite !word_msb_w2n,!w2n_n2w.
change ((9223372036854775808<=?(slot+1) mod 18446744073709551616)=false /\
(slot+1) mod 18446744073709551616<16).
rewrite N.mod_small by lia;split;[apply N.leb_gt|];lia. }
rewrite Cmp in Test.
destruct (seq_done _ _ _ _ Test) as (v & Store & Assigns).
assert (TU:has_word u top_key root).
{ unfold u,has_word,top_key;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Top. }
pose proof (increment_eval u _ _ (n2w 32) TU) as Addr;unfold increment,top_key in Addr.
destruct (stored_word u v _ (Var Local (strlit "i")) _ _ Addr IU Store) as (_ & W & Other).
pose proof (updated_branch_cursor (memory u) (memory v) root lo hi slot fs Cap Small Chain W Other) as New.
destruct (store_keeps_bindings _ _ _ _ Store) as (L & G).
destruct (seq_done _ _ _ _ Assigns) as (z & S & M).
assert (IV:has_word v (strlit "i") (n2w(slot+1))) by (unfold has_word;rewrite L;exact IU).
pose proof (assign_from_word _ _ _ _ _ IV S) as ->.
destruct (assignment_state _ _ _ _ M) as (m & [= <-] & ->).
apply Other;intro Eq;apply(f_equal w2n) in Eq;destruct Chain as (_ & _ & High & _);rewrite frame_slot_offset in Eq by lia;lia.
Qed.

Lemma last_cursor_link {F} (s t:state 64 F) hp fp sp hi br root fs :
mapped s -> arena_pointers s hp fp sp -> ordered_arenas hp fp sp ->
has_word s top_key root -> has_word s (strlit "i") (n2w 15) ->
has_word s branch_node_key br -> has_word s empty_mode (n2w 0) ->
w2n br+176<=w2n sp -> hi<=dimword 64 -> witness_chain (memory s) (w2n sp) hi root (BranchFrame 15::fs) ->
evaluate(advance_branch,s)=(None,t) -> exists prev,memory s root=Word prev /\ has_word t top_key prev.
Proof.
intros M P O Top Idx Br Mode Room Cap Chain E.
destruct (seq_done _ _ _ _ E) as (u & Inc & Test).
destruct (assignment_state _ _ _ _ Inc) as (i & I & ->).
pose proof (increment_eval s _ _ (n2w 1) Idx) as Add;unfold increment in Add.
rewrite Add,word_add_n2w in I;injection I as <-.
set (start:=set_var (strlit "i") (ValWord(n2w 16)) s) in *.
rewrite evaluate_eqn in Test;cbn [evaluate_body eval] in Test.
assert (IU:has_word start (strlit "i") (n2w 16)) by (unfold start,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
change (15+1) with 16 in Test;fold start in Test;rewrite IU in Test.
change (evaluate(last_slot,start)=(None,t)) in Test.
assert (Words:has_word start top_key root /\ has_word start branch_node_key br /\ has_word start empty_mode (n2w 0)).
{ unfold start,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;repeat split;assumption. }
destruct Words as [T [B Md]].

pose proof Chain as Live;destruct Chain as (_ & Low & Hi & Fields & prev & Link & Ch).
destruct (last_slot_footprint start t hp fp sp hi br root prev fs M P O B T Link Room Cap Live Test) as (Prev & _).
exists prev;auto.
Qed.
End Qz38e.

Module Qz38f.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzf Qzd Qz1e Qzaf Qzc0 Qzbc Qzc1 Qzc6 Qz99 Qzb0 Qzb.
Open Scope N_scope.
Import Qzc7 Qza1 Qza2 Qzae.
Local Opaque guest_table evaluate.

Import Qzc8 Qzb7 Qz93 Qzcc Qzc3 Qzac Qzb2 Qz96 Qz88 Qz8a Qz94.

Import Qz22 Qz9d Qz9c Qzcb Qzcd Qzb1 Qzb4.
Import asm.
Import lemmas.
Local Opaque guest_table evaluate.
Import list.
Import alignment.
Import Parameters SourceSemantics.
Import Qz9b Qzca Qzd0.
Import Qze0 Qzd1 Qzc9.

Import Qze5.
Import Qzc4 Qza8 Qze6 Qzc3 Qzcf Qze7.
Import Qze8.
Import Qz38a Qz389.
Import Qz38e Qz38d Qzea Qz38b.
Definition cursor_link {F} (s t:state 64 F) root slot :=
if slot <? 15 then has_word t top_key root /\ memory t root=memory s root
else exists prev,memory s root=Word prev /\ has_word t top_key prev.
Lemma branch_updates_link {F} (s t:state 64 F) hp fp sp hi br root rv slot fs :
mapped s -> arena_pointers s hp fp sp -> ordered_arenas hp fp sp ->
has_word s top_key root -> has_word s (strlit "i") (n2w slot) -> has_word s branch_node_key br ->
has_word s (strlit "result") rv -> has_word s empty_mode (n2w 0) ->
w2n br+176<=w2n sp -> hi<=dimword 64 -> witness_chain (memory s) (w2n sp) hi root (BranchFrame slot::fs) ->
evaluate(branch_updates,s)=(None,t) -> cursor_link s t root slot.
Proof.
intros M P O Top Idx Br Rv Md Room Cap Chain E.
assert (Valid:slot<16) by exact (proj1 (proj1 (proj2 (proj2 (proj2 Chain))))).
destruct (seq_done _ _ _ _ E) as (u & Child & Tail);destruct (seq_done _ _ _ _ Tail) as (v & Occ & Cursor).
destruct (stored_word s u child_address (Var Local (strlit "result")) _ _ (child_address_eval s br slot Br Idx) Rv Child) as (_ & _ & Other).
destruct (store_keeps_bindings _ _ _ _ Child) as (L & G).
assert (High:unchanged_above s u (w2n sp)).
{ intros a Bound;apply Other;intros ->;rewrite frame_slot_offset in Bound by (pose proof (w2n_lt sp);lia);lia. }
assert (Cu:witness_chain (memory u) (w2n sp) hi root (BranchFrame slot::fs)).
{ apply (witness_chain_protected _ (memory s) _ (w2n sp));try assumption;try lia;intros a [B _];apply High,B. }
assert (Tu:has_word u top_key root) by (unfold has_word;rewrite L;exact Top).
pose proof (occupancy_link u v root (w2n sp) hi _ fs _ Tu Cap Cu Occ) as Middle.
destruct (update_occupancy u v root (w2n sp) hi _ fs _ Tu Cap Cu Occ) as (Lv & Gv & Cv).
assert (Keep:forall key w,has_word s key w -> has_word v key w) by (intros key w V;unfold has_word;rewrite Lv,L;exact V).
assert(Base:memory v root=memory s root) by(rewrite Middle;apply High;exact(proj1(proj2 Chain))).
unfold cursor_link;destruct(N.ltb_spec slot 15) as [Small|Last].
- split;[exact(proj1(advance_witness_state v t root (w2n sp) hi slot fs 0 Small (Keep _ _ Top) (Keep _ _ Idx) Cap Cv Cursor))|].
rewrite <-Base;exact(advance_cursor_link v t root (w2n sp) hi slot fs Small (Keep _ _ Top) (Keep _ _ Idx) Cap Cv Cursor).
- assert(slot=15) by lia;subst slot.
destruct(last_cursor_link v t hp fp sp hi br root fs ltac:(eapply mapped_preserved;[exact Occ|eapply mapped_preserved;[exact Child|exact M]])
ltac:(unfold arena_pointers;rewrite Gv,G;exact P) O (Keep _ _ Top) (Keep _ _ Idx) (Keep _ _ Br) (Keep _ _ Md) Room Cap Cv Cursor) as (prev & Link & Top').
exists prev;rewrite <-Base;auto.
Qed.
Lemma resume_branch_link {F} (s t:state 64 F) hp fp sp hi br root rv slot fs :
mapped s -> arena_pointers s hp fp sp -> ordered_arenas hp fp sp ->
has_word s top_key root -> has_word s (strlit "result") rv -> has_word s empty_mode (n2w 0) ->
memory s (root+n2w 16)%w=Word br -> w2n br+176<=w2n sp -> hi<=dimword 64 ->
witness_chain (memory s) (w2n sp) hi root (BranchFrame slot::fs) ->
evaluate(resume_branch,s)=(None,t) -> cursor_link s t root slot.
Proof.
intros M P O Top Rv Mode Payload Room Cap Chain E.
destruct (normal_decl _ _ _ _ _ _ E) as (b & u & Loaded & B & ->).
rewrite (frame_load_value _ _ _ _ _ Top Payload Loaded) in B.
set (start:=set_var (strlit "br") (ValWord br) s) in B.
destruct (normal_decl _ _ _ _ _ _ B) as (i & v & Read & Updates & ->).
assert (T:has_word start top_key root) by (unfold start,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Top).
pose proof (proj2 (proj2 (proj1 (proj2 (proj2 (proj2 Chain)))))) as Cursor.
rewrite (frame_load_value start root 32 _ _ T Cursor Read) in Updates.
set (entry:=set_var (strlit "i") (ValWord(n2w slot)) start) in Updates.
assert (Words:has_word entry top_key root /\ has_word entry (strlit "i") (n2w slot) /\
has_word entry branch_node_key br /\ has_word entry (strlit "result") rv /\ has_word entry empty_mode (n2w 0)).
{ unfold entry,start,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;repeat split;assumption || reflexivity. }
destruct Words as (T' & I & Br & R & Md).

pose proof(branch_updates_link entry v hp fp sp hi br root rv slot fs M P O T' I Br R Md Room Cap Chain Updates) as End.
unfold cursor_link in *;destruct(slot <? 15).
- destruct End as [Top' Same];split;[apply leave_word;[discriminate|apply leave_word;[discriminate|exact Top']]|exact Same].
- destruct End as (prev & Link & Top');exists prev;split;[exact Link|apply leave_word;[discriminate|apply leave_word;[discriminate|exact Top']]].

Qed.

Theorem branch_iteration_link {F} (s t:state 64 F) hp fp sp hi br root rv slot fs :
mapped s -> arena_pointers s hp fp sp -> ordered_arenas hp fp sp ->
has_word s top_key root -> has_word s (strlit "result") rv -> has_word s empty_mode (n2w 0) ->
memory s (root+n2w 16)%w=Word br -> w2n br+176<=w2n sp -> w2n rv+32<=w2n sp -> hi<=dimword 64 ->
witness_chain (memory s) (w2n sp) hi root (BranchFrame slot::fs) ->
evaluate(snd witness_loop,s)=(None,t) -> cursor_link s t root slot.
Proof.
intros M Ptr O Top R Md Br Room Safe Cap Chain E.
rewrite (enter_resume s root Md Top (proj1 Chain)) in E.
destruct (normal_decl _ _ _ _ _ _ E) as (hash & u & Read & Body & ->).
set (start:=set_var (strlit "hash") hash s) in Body.
destruct (seq_done _ _ _ _ Body) as (z & Update & Dispatch).
assert (Local:forall key w,key<>strlit "hash" -> has_word s key w -> has_word start key w).
{ intros key w D V;unfold start,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct (decide _);congruence. }
destruct (hash_store_effect start z rv sp (Local (strlit "result") rv ltac:(discriminate) R) Safe Update) as (G & L & Above).
assert (Copy:forall i,i<88 -> memory z (root+n2w i)%w=memory s (root+n2w i)%w).
{ intros i I;apply Above;destruct Chain as (_ & Low & High & _);rewrite frame_slot_offset by lia;lia. }
assert (Words:forall key w,key<>strlit "hash" -> has_word s key w -> has_word z key w)
by (intros key w D V;unfold has_word;rewrite L;apply Local;assumption).
assert (Tz:has_word z top_key root) by (apply Words;[discriminate|exact Top]).
assert (K:memory z (root+n2w 8)%w=Word(n2w 2)).
{ rewrite Copy by lia;exact (proj1 (proj2 (proj1 (proj2 (proj2 (proj2 Chain)))))). }
pose proof (branch_kind_dispatch z u root _ _ Tz K Dispatch) as Run.
assert (Cz:witness_chain (memory z) (w2n sp) hi root (BranchFrame slot::fs)).
{ apply (witness_chain_protected _ (memory s) _ (w2n sp));try assumption;try lia.
intros a [Low _];exact (Above a Low). }
assert (Pz:arena_pointers z hp fp sp) by (unfold arena_pointers;rewrite G;exact Ptr).

pose proof (resume_branch_link z u hp fp sp hi br root rv slot fs (mapped_preserved _ _ _ _ Update M)
Pz O Tz (Words (strlit "result") rv ltac:(discriminate) R) (Words empty_mode (n2w 0) ltac:(discriminate) Md)
ltac:(rewrite Copy by lia;exact Br) Room Cap Cz Run) as Resume.
assert(Base:memory z root=memory s root) by(apply Above;exact(proj1(proj2 Chain))).
unfold cursor_link in *;destruct(slot <? 15).
- destruct Resume as [Top' Same];split;[apply leave_word;[discriminate|exact Top']|change(memory u root=memory s root);rewrite Same;exact Base].
- destruct Resume as (prev & Link & Top');exists prev;split;[rewrite <-Base;exact Link|apply leave_word;[discriminate|exact Top']].
Qed.
End Qz38f.

Module Qz390.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzf Qzd Qz1e Qzaf Qzc0 Qzbc Qzc1 Qzc6 Qz99 Qzb0 Qzb.
Open Scope N_scope.
Import Qzc7 Qza1 Qza2 Qzae.
Local Opaque guest_table evaluate.

Import Qzc8 Qzb7 Qz93 Qzcc Qzc3 Qzac Qzb2 Qz96 Qz88 Qz8a Qz94.

Import Qz22 Qz9d Qz9c Qzcb Qzcd Qzb1 Qzb4.
Import asm.
Import lemmas.
Local Opaque guest_table evaluate.
Import list.
Import alignment.
Import Parameters SourceSemantics.
Import Qz9b Qzca Qzd0.
Import Qze0 Qzd1 Qzc9.

Import Qze5.
Import Qzc4 Qza8 Qze6 Qzc3 Qzcf Qze7.
Import Qze8.
Import Qz38a Qz389.
Import Qz38f Qz38d Qzea.
Theorem extension_iteration_link {F} (s t:state 64 F) hp fp sp hi root rv fs :
mapped s -> arena_pointers s hp fp sp -> ordered_arenas hp fp sp ->
has_word s top_key root -> has_word s (strlit "result") rv -> has_word s empty_mode (n2w 0) ->
w2n rv+32<=w2n sp -> hi<=dimword 64 ->
witness_chain (memory s) (w2n sp) hi root (ExtensionFrame::fs) ->
evaluate(snd witness_loop,s)=(None,t) ->
exists prev,memory s root=Word prev /\ has_word t top_key prev /\ unchanged_above s t (w2n sp).
Proof.
intros M Ptr O Top R Md Safe Cap Chain E.
rewrite (enter_resume s root Md Top (proj1 Chain)) in E.
destruct (normal_decl _ _ _ _ _ _ E) as (hash & u & Read & Body & ->).
set (start:=set_var (strlit "hash") hash s) in Body.
destruct (seq_done _ _ _ _ Body) as (z & Update & Dispatch).
assert (Local:forall key w,key<>strlit "hash" -> has_word s key w -> has_word start key w).
{ intros key w D V;unfold start,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct (decide _);congruence. }
destruct (hash_store_effect start z rv sp (Local (strlit "result") rv ltac:(discriminate) R) Safe Update) as (G & L & Above).
assert (Copy:forall i,i<88 -> memory z (root+n2w i)%w=memory s (root+n2w i)%w).
{ intros i I;apply Above;destruct Chain as (_ & Low & High & _);rewrite frame_slot_offset by lia;lia. }
assert (Words:forall key w,key<>strlit "hash" -> has_word s key w -> has_word z key w)
by (intros key w D V;unfold has_word;rewrite L;apply Local;assumption).
assert (Tz:has_word z top_key root) by (apply Words;[discriminate|exact Top]).
assert (K:memory z (root+n2w 8)%w=Word(n2w 1)).
{ rewrite Copy by lia;exact (proj1 (proj2 (proj2 (proj2 Chain)))). }
pose proof (extension_kind_dispatch z u root _ _ Tz K Dispatch) as Run.
assert (Cz:witness_chain (memory z) (w2n sp) hi root (ExtensionFrame::fs)).
{ apply (witness_chain_protected _ (memory s) _ (w2n sp));try assumption;try lia.
intros a [Low _];exact (Above a Low). }
assert (Pz:arena_pointers z hp fp sp) by (unfold arena_pointers;rewrite G;exact Ptr).

destruct Chain as (_ & Low & Hi & _ & old & Link & Ch).
assert (Saved:memory z root=Word old) by (rewrite Above by exact Low;exact Link).
destruct (extension_resume_footprint z u hp fp sp root old (mapped_preserved _ _ _ _ Update M) Pz O Tz Saved Low Run) as (Tu & H).
exists old;split;[exact Link|split;[apply leave_word;[discriminate|exact Tu]|]].
intros a At;change(memory u a=memory s a);rewrite H by exact At;apply Above,At.
Qed.
End Qz390.

Module Qz391.
Import lemmas.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Qzf Qzb Qz1e Qzaf Qz9b Qzb0 Qzcd Qzd2 Qzc7 Qzc6 Qzc8 Qzda Qzdb.
Open Scope N_scope.
Local Opaque guest_table evaluate.

Import asm.
Import Qzd Qzdc Qzc4 Qz96 Qz9d Qz9c Qzd1 Qzdd Qzae.
Import Ast.
Import Parameters.
Import Qz99 Qze2 Qze1 Qzb8 Qze0.
Import Qze3 Qzb3 Qzb2 Qzac Qz8a Qz22 Qzb1 Qzdf Qzc2 Qz8e Qzb4.
Import Qz387 Qz388 Qze4 Qz389.
Import Qz38b Qzea Qz38c.
Import Qz38d Qz38f Qz390.






(** Prefixes stop at the next guard and include only completed loop bodies. *)
Inductive witness_prefix {F} (start:state 64 F) : state 64 F -> Prop :=
| prefix_start : witness_prefix start start
| prefix_iteration s t v : witness_prefix start s -> eval s (fst witness_loop)=Some(ValWord v) ->
v<>n2w 0 -> clock s<>0 -> evaluate(snd witness_loop,dec_clock s)=(None,t) -> witness_prefix start t.










Import Qzad.
End Qz391.

Module Qz392.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzf Qzd Qz1e Qzaf Qzc0 Qzbc Qzc1 Qzc6 Qz99 Qzb0 Qzb.
Open Scope N_scope.
Import Qzc7 Qza1 Qza2 Qzae.
Local Opaque guest_table evaluate.

Import Qzc8 Qzb7 Qz93 Qzcc Qzc3 Qzac Qzb2 Qz96 Qz88 Qz8a Qz94.

Import Qzcd Qzce Qz9b Qzd1.
Import Qzb6 Qzb5 Qzbf Qzd2 Qzd3 Qz8e Qza8 Qz22 Qz8b.
Import asm.
Import lemmas.
Import Qzaa Qz76 Qzc Qzab Qz1c Qz25.
Import SourceSemantics.
Import alignment.
Import Qzd4 Qzb1.
Import Qzd5 Qzd7 Qzd9 Qzd6.
Import Parameters.
Import Qzda.
Definition old_heap_words {F} (s t:state 64 F) (hp:word 64):=
forall a,w2n a+8<=w2n hp -> memory t a=memory s a.
Theorem compact_old_heap {F} (s t:state 64 F) hp fp sp p n val :
mapped s -> arena_pointers s hp fp sp -> ordered_arenas hp fp sp ->
has_word s (strlit "p") p -> has_word s (strlit "n") n ->
evaluate(function_body guestFn_compact_to_nibbles,s)=(Some(panSem.Return val),t) ->
old_heap_words s t hp.
Proof.
intros M Ptr O P Narg E;unfold function_body in E;cbn [guestFn_compact_to_nibbles body] in E.
apply after_mpt_guard in E;[|exact (proj1 M)].
Ltac heap_decl E name V := let u:=fresh "decl_state" in let B:=fresh "B" in
destruct (returned_decl _ _ _ _ _ _ _ E) as (name & u & V & B & ->);clear E;rename B into E.
heap_decl E byte0 Byte;heap_decl E first_nibble First;heap_decl E leaf Leaf.
destruct (op_returns_word _ _ _ _ Leaf) as (flag & ->).
heap_decl E odd Odd;match type of E with evaluate(_,?st)=_=>set (start:=st) in * end.
assert (Words:has_word start (strlit "p") p /\ has_word start (strlit "n") n /\ has_word start (strlit "is_leaf") flag).
{ unfold start,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;repeat split;assumption || reflexivity. }
destruct Words as (Ps & Ns & Fl).
destruct (returned_bind_state _ _ _ _ _ _ _ _ E) as (args & b & ls & rt & base & allocated & z & Size & L & Run & Init & ->).
cbn [extra.OPT_MMAP eval] in Size;rewrite Ns in Size;injection Size as <-.
assert (C:code start=guest_table) by exact (proj1 M);rewrite C in L.
destruct (alloc_array_call (n2w 2*n)%w b ls rt (dec_clock start) allocated hp fp sp base C Ptr O L Run) as (-> & Room & Pt & Ot & Mem).
heap_decl Init k0 K0;injection K0 as <-.
match type of Init with evaluate(_,?st)=_=>set (entry:=st) in * end.
assert (Keys:has_word entry (strlit "out") hp /\ has_word entry (strlit "k") (n2w 0) /\
has_word entry (strlit "p") p /\ has_word entry (strlit "n") n /\ has_word entry (strlit "is_leaf") flag).
{ unfold entry,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;repeat split;assumption || reflexivity. }
destruct Keys as (D & K & Pe & Ne & Fe).
destruct (seq_return_after _ _ _ _ _ (compact_prefix_no_return _ _) Init) as (u & Write & Tail).
destruct (compact_first_byte _ _ entry u hp D K Write) as (k & Max & Ku & Loc & G & High).
assert (Kept:forall key w,key<>strlit "k" -> has_word entry key w -> has_word u key w)
by (intros key w Dif V;unfold has_word;rewrite Loc by exact Dif;exact V).
pose proof (Kept (strlit "p") p ltac:(discriminate) Pe) as Pu.
pose proof (Kept (strlit "n") n ltac:(discriminate) Ne) as Nu.
pose proof (Kept (strlit "out") hp ltac:(discriminate) D) as Du.
pose proof (Kept (strlit "is_leaf") flag ltac:(discriminate) Fe) as Fu.
destruct (call_then_return _ _ _ u _ _ Tail) as (vs & pc & ls2 & sh & result0 & done0 & Args & Look & Convert & Ret).
cbn [extra.OPT_MMAP eval] in Args;rewrite Pu,Nu,Du,Ku in Args;injection Args as <-.
repeat rewrite (proj1 WORD_ADD_0) in Look.
assert (Mu:mapped u) by (eapply mapped_preserved;[exact Write|exact (mapped_preserved _ _ _ _ Run M)]).
rewrite (proj1 Mu) in Look.
pose proof (compact_allocation_nonwrapping (ValWord(p+n2w 1)%w) n (ValWord(hp+n2w k)%w) pc ls2 sh (dec_clock u) done0 result0 Mu Look Convert) as (NZ & Fits & Width).
rewrite Width in Room.
assert (Sub:w2n(n-n2w 1)%w=w2n n-1) by (rewrite word_sub_w2n by (apply WORD_LS;change (1<=w2n n);lia);reflexivity).
assert (Plus:w2n(hp+n2w k)%w=w2n hp+k) by (apply frame_slot_offset;pose proof (w2n_lt (heap_next hp (n2w 2*n)%w));clear -NZ Room H Max;lia).
destruct (expand_range _ _ _ _ _ _ (dec_clock u) done0 result0 Look ltac:(rewrite Sub;lia)
ltac:(rewrite Plus,Sub;pose proof (w2n_lt (heap_next hp (n2w 2*n)%w));clear -NZ Room H Max;lia) Convert) as (Gt & Mt).
rewrite evaluate_eqn in Ret;cbn [evaluate_body eval extra.OPT_MMAP set_locals locals] in Ret;rewrite Du,Ku,Nu,Fu in Ret.
cbn [option.OPTION_BIND] in Ret;repeat rewrite (proj1 WORD_ADD_0) in Ret.
match type of Ret with context [if ?cond then _ else _]=>destruct cond end;[injection Ret as <- <-|discriminate].
intros a Before;change(memory done0 a=memory s a).
rewrite Mt by(left;rewrite Plus;lia).
change(memory u a=memory s a);rewrite High by(left;exact Before).
change(memory allocated a=memory s a);rewrite Mem;reflexivity.
Qed.

Corollary compact_call_old_heap {F} p n pc ls sh (s t:state 64 F) hp fp sp val :
mapped s -> arena_pointers s hp fp sp -> ordered_arenas hp fp sp ->
lookup_code guest_table (strlit "compact_to_nibbles") [ValWord p;ValWord n]=Some(pc,(ls,sh)) ->
evaluate(pc,set_locals ls s)=(Some(panSem.Return val),t) -> old_heap_words s t hp.
Proof.
assert (D:FLOOKUP guest_table (strlit "compact_to_nibbles")=
Some ([(strlit "p",One);(strlit "n",One)],(function_body guestFn_compact_to_nibbles,Comb [One;One;One])))
by (vm_compute;reflexivity).
intros M P O L E;unfold lookup_code in L;rewrite D in L;destruct (_ && _)%bool;[injection L as <- <- <-|discriminate L].
eapply compact_old_heap in E;[exact E|exact M|exact P|exact O| |];
match goal with |- has_word _ ?key ?word => change (FLOOKUP (FEMPTY |+ (strlit "p",ValWord p) |+ (strlit "n",ValWord n)) key=Some(ValWord word)) end;rewrite !FLOOKUP_UPDATE;reflexivity.
Qed.
End Qz392.

Module Qz393.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzf Qzd Qz1e Qzaf Qzc0 Qzbc Qzc1 Qzc6 Qz99 Qzb0 Qzb.
Open Scope N_scope.
Import Qzc7 Qza1 Qza2 Qzae.
Local Opaque guest_table evaluate.

Import Qzc8 Qzb7 Qz93 Qzcc Qzc3 Qzac Qzb2 Qz96 Qz88 Qz8a Qz94.

Import Qzcd Qzce Qz9b Qzd1.
Import Qzb6 Qzb5 Qzbf Qzd2 Qzd3 Qz8e Qza8 Qz22 Qz8b.
Import asm.
Import lemmas.
Import Qzd6 Qz9b Qzd1.
Import Parameters.
Import Qzd7 Qzd2.
Import Qzdb Qzd9 Qzdd Qz9a Qzb4 Qze0 Qzcb.
Import Qzdc Qzde Qz392 Qzc4 Qzda Qz96 Qz9d Qz9c.
Lemma scratch_record_heap {F} key (s t:state 64 F) hp fp sp out (property:state 64 F->word 64->Prop) :
code s=guest_table -> arena_pointers s hp fp sp -> ordered_arenas hp fp sp ->
(forall (z u:state 64 F) q,let entry:=set_var key (ValWord q) (set_locals (locals s) z) in
w2n q+88<=dimword 64 -> evaluate(frame_init key,entry)=(Some(panSem.Return out),u) ->
out=built_record q /\ property u q /\ (forall a,outside_allocation q 88 a -> memory u a=memory entry a)) ->
evaluate(scratch_site key,s)=(Some(panSem.Return out),t) ->
old_heap_words s t hp.
Proof.
intros C Ptr Ord Ready E.
destruct (returned_bind_state _ _ _ _ _ _ _ _ E) as (args & b & ls & rt & v & z & u & [= <-] & L & Run & Tail & ->).
rewrite C in L;destruct (guest_witness_allocation _ _ _ (dec_clock s) z v C L Run) as (sp0 & fp0 & q & S & Fp & Floor & Room & -> & Mem & G).
change (FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp0)) in S;rewrite (proj2 (proj2 Ptr)) in S;injection S as <-.
change (FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord fp0)) in Fp;rewrite (proj1 (proj2 Ptr)) in Fp;injection Fp as <-.
destruct Ord as (_ & Hp & Fmin & Order & _);specialize (Room Order).
destruct (Ready z u q ltac:(pose proof (w2n_lt sp);lia) Tail) as (Val & Field & Other).
intros a Before;change(memory u a=memory s a);rewrite Other by(left;lia);change(memory z a=memory s a);rewrite Mem;reflexivity.
Qed.

Theorem leaf_old_heap {F} (s t:state 64 F) hp fp sp path len flag p n out :
mapped s -> arena_pointers s hp fp sp -> ordered_arenas hp fp sp ->
FLOOKUP (locals s) (strlit "cn")=Some(panSem.RStruct [ValWord path;ValWord len;ValWord flag]) ->
has_word s (strlit "p") p -> has_word s (strlit "n") n ->
evaluate(leaf_arm,s)=(Some(panSem.Return out),t) ->
old_heap_words s t hp.
Proof.
intros M Ptr O Cn P Narg E.
destruct (returned_bind_state _ _ _ _ _ _ _ _ E) as (vs & pc & ls & rt & vi0 & z & u & Args & L & Run & Tail & ->).
rewrite (proj1 M) in L.
destruct (returned_item_words _ _ _ _ (set_locals ls (dec_clock s)) _ _ L (proj1 M) Run) as (tag & vp & vn & total & ->).
assert (Fr:Qzc8.framed s (set_locals ls (dec_clock s)) hp fp sp) by
(split;[exact M|split;[exact O|split;[exact Ptr|split;repeat split;intros;reflexivity]]]).
destruct (item_framed _ _ _ _ L _ _ _ _ _ _ _ Fr Run) as (Mz & Oz & Pz & Low & High).
apply after_mpt_guard in Tail;[|exact (proj1 Mz)].
destruct (returned_bind_state _ _ _ _ _ _ _ _ Tail) as (args & block & ls2 & rt2 & val & allocated & final & Values & Look & Call & Finish & ->).
cbn [extra.OPT_MMAP eval set_var set_locals locals] in Values;repeat rewrite FLOOKUP_UPDATE in Values;rewrite Cn in Values;injection Values as <-.
cbn [set_var set_locals code] in Look;rewrite (proj1 Mz) in Look.
match type of Call with evaluate(_,set_locals _ ?st)=_=>pose proof (four_word_leaf _ _ _ _ _ _ _ st allocated hp fp sp _ Look Mz Pz Oz Call) as Fresh end.
destruct (fresh_node_arenas _ _ _ _ _ _ _ Pz Oz Fresh) as (Pt & Ot).
destruct Fresh as (-> & Room & Ceil & G & Other).
match type of Finish with evaluate(_,?st)=_=>set (entry:=st) in * end.
assert (Keys:has_word entry (strlit "lf") hp /\ has_word entry (strlit "p") p /\ has_word entry (strlit "n") n).
{ unfold entry,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto. }
destruct Keys as (Lf & Pe & Ne).
destruct (return_after_store _ _ _ _ _ _ Finish) as (a & W1 & Next).
destruct (return_after_store _ _ _ _ _ _ Next) as (b & W2 & Ret).
destruct (store_keeps_bindings _ _ _ _ W1) as (L1 & G1).
destruct (store_keeps_bindings _ _ _ _ W2) as (L2 & G2).
assert (La:has_word a (strlit "lf") hp) by (unfold has_word;rewrite L1;exact Lf).
assert (Na:has_word a (strlit "n") n) by (unfold has_word;rewrite L1;exact Ne).
destruct (stored_word _ _ _ (Var Local (strlit "p")) _ _ (increment_eval entry _ _ (n2w 8) Lf) Pe W1) as (_ & _ & First).
destruct (stored_word _ _ _ (Var Local (strlit "n")) _ _ (increment_eval a _ _ (n2w 16) La) Na W2) as (_ & _ & Second).
rewrite evaluate_eqn in Ret;cbn [evaluate_body eval extra.OPT_MMAP] in Ret;rewrite L2,L1,Lf in Ret.
cbn [option.OPTION_BIND] in Ret;match type of Ret with context [if ?cond then _ else _] => destruct cond end;[injection Ret as <- <-|discriminate Ret].
intros a0 Before;change(memory b a0=memory s a0).
rewrite Second,First;try (intros ->;rewrite frame_slot_offset in Before by(pose proof(w2n_lt(heap_next hp(n2w 64)));lia);lia).
change(memory allocated a0=memory s a0);rewrite Other by(left;lia);apply(proj2(proj2 Low));destruct O as (_ & Hp & Fp & _);lia.
Qed.
End Qz393.

Module Qz394.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzf Qzd Qz1e Qzaf Qzc0 Qzbc Qzc1 Qzc6 Qz99 Qzb0 Qzb.
Open Scope N_scope.
Import Qzc7 Qza1 Qza2 Qzae.
Local Opaque guest_table evaluate.

Import Qzc8 Qzb7 Qz93 Qzcc Qzc3 Qzac Qzb2 Qz96 Qz88 Qz8a Qz94.

Import Qzcd Qzce Qz9b Qzd1.
Import Qzb6 Qzb5 Qzbf Qzd2 Qzd3 Qz8e Qza8 Qz22 Qz8b.
Import asm.
Import lemmas.
Import Qzd6 Qz9b Qzd1.
Import Parameters.
Import Qzd7 Qzd2.
Import Qzdb Qzd9 Qzdd Qz9a Qzb4 Qze0 Qzcb.
Import Qze1 Qze2 Qzdc Qzde Qz386.
Import Qz392 Qz393.
Lemma branch_record_heap {F} (s t:state 64 F) hp fp sp br arr p n out :
code s=guest_table -> arena_pointers s hp fp sp -> ordered_arenas hp fp sp ->
w2n br+176<=w2n hp -> has_word s (strlit "br") br -> has_word s (strlit "arr") arr ->
has_word s (strlit "p") p -> has_word s (strlit "n") n ->
evaluate(scratch_site (strlit "rec2"),s)=(Some(panSem.Return out),t) ->
old_heap_words s t hp.
Proof.
intros C Ptr O Room B A P Narg E.
assert (Ready:forall (z u:state 64 F) q,let entry:=set_var (strlit "rec2") (ValWord q) (set_locals (locals s) z) in
w2n q+88<=dimword 64 -> evaluate(frame_init (strlit "rec2"),entry)=(Some(panSem.Return out),u) ->
out=built_record q /\ memory u (q+n2w 8)%w=Word(n2w 2) /\ (forall a,outside_allocation q 88 a -> memory u a=memory entry a)).
{ intros z u q entry Fit Run.
assert (Args:has_word entry (strlit "rec2") q /\ has_word entry (strlit "br") br /\ has_word entry (strlit "arr") arr /\ has_word entry (strlit "p") p /\ has_word entry (strlit "n") n).
{ unfold has_word,entry;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;repeat split;assumption || reflexivity. }
destruct Args as (Q & Br & Arr & Src & Len).
destruct (initialized_branch_record entry u q br arr p n out Q Br Arr Src Len Fit Run) as (Val & _ & Fields & High).
split;[exact Val|split;[exact (proj1(proj2 Fields))|exact High]]. }
exact(scratch_record_heap (strlit "rec2") s t hp fp sp out (fun u q=>memory u(q+n2w 8)%w=Word(n2w 2)) C Ptr O Ready E).
Qed.

Theorem branch_node_heap {F} (s t:state 64 F) hp fp sp arr p n out :
mapped s -> arena_pointers s hp fp sp -> ordered_arenas hp fp sp ->
has_word s (strlit "arr") arr -> has_word s (strlit "p") p -> has_word s (strlit "n") n ->
evaluate(snd alternatives,s)=(Some(panSem.Return out),t) ->
old_heap_words s t hp.
Proof.
intros M Ptr O A P Narg E.
destruct (returned_bind_state _ _ _ _ _ _ _ _ E) as (vs & pc & ls & rt & br & z & u & [= <-] & L & Run & Frame & ->).
assert (D:FLOOKUP guest_table (strlit "node_new_branch")=Some([],(function_body guestFn_node_new_branch,One))) by (vm_compute;reflexivity).
unfold lookup_code in L;rewrite (proj1 M),D in L;destruct (_ && _)%bool;[injection L as <- <- <-|discriminate L].
match type of Run with evaluate(_,?st)=_=>set (input:=st) in * end.
assert (Al:alignment.aligned 3 hp) by exact (proj1 (proj2 (proj2 (proj2 (proj2 (proj2 O)))))).
pose proof (branch_fresh input z hp _ (proj1 M) (proj1 Ptr) (proj1 (proj2 O)) Al Run) as Fresh.
destruct (fresh_node_arenas input z hp fp sp 176 _ Ptr O Fresh) as (Pt & Ot).
assert (Floor:w2n heap_limit<=w2n sp) by (change (w2n heap_limit) with scratchStart;destruct O as (_ & _ & Low & Order & _);lia).
destruct Fresh as (-> & Room & Limit & _ & Other).
match type of Frame with evaluate(_,?st)=_=>set (entry:=st) in * end.
assert (Fields:has_word entry (strlit "br") hp /\ has_word entry (strlit "arr") arr /\ has_word entry (strlit "p") p /\ has_word entry (strlit "n") n).
{ unfold entry,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;repeat split;assumption || reflexivity. }
destruct Fields as (B & Arr & Src & Len).
assert (C:code entry=guest_table) by exact (eq_trans (evaluate_code_invariant _ _ _ _ Run) (proj1 M)).
pose proof(branch_record_heap entry u _ fp sp hp arr p n out C Pt Ot Room B Arr Src Len Frame) as Keep.
intros a Before;change(memory u a=memory s a);rewrite Keep by lia;apply Other;left;lia.
Qed.

Lemma extension_record_heap {F} (s t:state 64 F) hp fp sp arr p n np nl flag out :
code s=guest_table -> arena_pointers s hp fp sp -> ordered_arenas hp fp sp ->
has_word s (strlit "arr") arr -> has_word s (strlit "p") p -> has_word s (strlit "n") n ->
FLOOKUP (locals s) (strlit "cn")=Some(panSem.RStruct [ValWord np;ValWord nl;flag]) ->
evaluate(extension_arm,s)=(Some(panSem.Return out),t) -> old_heap_words s t hp.
Proof.
intros C Ptr O A P Narg Cn E.
apply after_mpt_guard in E;[|exact C].
assert (Ready:forall (z u:state 64 F) q,let entry:=set_var (strlit "rec") (ValWord q) (set_locals (locals s) z) in
w2n q+88<=dimword 64 -> evaluate(frame_init (strlit "rec"),entry)=(Some(panSem.Return out),u) ->
out=built_record q /\ True /\ (forall a,outside_allocation q 88 a -> memory u a=memory entry a)).
{ intros z u q entry Fit Run.
assert (R:record_ready entry u q out ExtensionFrame).
{ apply (initialized_extension_record entry u q arr p n np nl flag out);try assumption;
unfold entry,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;assumption || reflexivity. }
destruct R as (Val & _ & _ & High);auto. }
exact(scratch_record_heap _ s t hp fp sp out (fun _ _=>True) C Ptr O Ready E).
Qed.
End Qz394.

Module Qz395.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Qzf Qzb Qz1e Qzaf Qz9b Qzb0 Qzcd Qzd2 Qzc7 Qzc6 Qzc8 Qzda Qzdb.
Open Scope N_scope.
Local Opaque guest_table evaluate.

Import Qzdc Qzde Qz392 Qz393 Qz394 Qzd7.
Theorem pair_prefix_old_heap {F} (s t:state 64 F) hp fp sp arr p n out :
mapped s -> arena_pointers s hp fp sp -> ordered_arenas hp fp sp ->
has_word s (strlit "arr") arr -> has_word s (strlit "p") p -> has_word s (strlit "n") n ->
evaluate(fst alternatives,s)=(Some(panSem.Return out),t) ->
exists entry final hp' path len flag,
mapped entry /\ arena_pointers entry hp' fp sp /\ ordered_arenas hp' fp sp /\ w2n hp<=w2n hp' /\
old_heap_words s entry hp /\ has_word entry (strlit "arr") arr /\
has_word entry (strlit "p") p /\ has_word entry (strlit "n") n /\
FLOOKUP (locals entry) (strlit "cn")=Some(panSem.RStruct [ValWord path;ValWord len;ValWord flag]) /\
globals t=globals final /\ memory t=memory final /\ evaluate(compact_continuation,entry)=(Some(panSem.Return out),final).
Proof.
intros M Ptr O A P Narg E.
destruct (returned_bind_state _ _ _ _ _ _ _ _ E) as (vs & pc & ls & rt & pi0 & z & u & Args & L & Run & Tail & ->).
rewrite (proj1 M) in L.
pose proof (returned_item_words _ _ _ _ (set_locals ls (dec_clock s)) _ _ L (proj1 M) Run) as (tag & key & size & total & ->).
assert (Fr:framed s (set_locals ls (dec_clock s)) hp fp sp) by (split;[exact M|split;[exact O|split;[exact Ptr|split;repeat split;intros;reflexivity]]]).
destruct (item_framed _ _ _ _ L _ _ _ _ _ _ _ Fr Run) as (Mz & Oz & Pz & Low & High).
apply after_mpt_guard in Tail;[|exact (proj1 Mz)].
destruct (returned_bind_state _ _ _ _ _ _ _ _ Tail) as (args & block & ls2 & rt2 & cn0 & done0 & final & Values & Look & Call & Finish & ->).
cbn [extra.OPT_MMAP eval set_var set_locals locals] in Values;rewrite FLOOKUP_UPDATE in Values;injection Values as <-.
cbn [set_var set_locals code] in Look;rewrite (proj1 Mz) in Look.
match type of Call with evaluate(_,set_locals _ ?st)=_=>pose proof(compact_call_old_heap _ _ _ _ _ st done0 hp fp sp _ Mz Pz Oz Look Call) as Old;destruct (compact_call_range _ _ _ _ _ st done0 hp fp sp _ Mz Pz Oz Look Call) as (len & flag & -> & Fit & Room & Pt & Ot & High2) end.
match type of Finish with evaluate(_,?st)=_=>exists st end.
exists final,(heap_next hp (n2w 2*size)%w),hp,len,flag.
split;[exact (mapped_preserved _ _ _ _ Call Mz)|split;[exact Pt|split;[exact Ot|split;[clear -Room;lia|split]]]].
- intros a Bound;change (memory done0 a=memory s a);rewrite Old by exact Bound;apply(proj2(proj2 Low));destruct O as (_ & H & Fp & _);lia.
- repeat split;try reflexivity;try exact Finish;
unfold has_word;cbn [set_var set_locals locals];repeat rewrite FLOOKUP_UPDATE;assumption || reflexivity.
Qed.

Theorem pair_old_heap {F} (s t:state 64 F) hp fp sp arr p n out:
mapped s ->arena_pointers s hp fp sp ->ordered_arenas hp fp sp ->
has_word s(strlit "arr")arr ->has_word s(strlit "p")p ->has_word s(strlit "n")n ->
evaluate(fst alternatives,s)=(Some(panSem.Return out),t) ->old_heap_words s t hp.
Proof.
intros M P O A N Size E.
destruct(pair_prefix_old_heap s t hp fp sp arr p n out M P O A N Size E)
as (u & final & next & path & len & flag & Mu & Pu & Ou & Rise & Old & Au & Src & Sz & Cn & G & Mem & Finish).
assert(After:old_heap_words u final next ->old_heap_words s t hp)
by(intros End a Fit;rewrite Mem,End by lia;apply Old,Fit).
destruct(pair_arms u final out Finish) as [Leaf|Ext];apply After.
- exact(leaf_old_heap u final next fp sp path len flag p n out Mu Pu Ou Cn Src Sz Leaf).
- exact(extension_record_heap u final next fp sp arr p n path len (ValWord flag) out (proj1 Mu) Pu Ou Au Src Sz Cn Ext).
Qed.
Theorem list_old_heap {F} (s t:state 64 F) hp fp sp p n out:
mapped s ->arena_pointers s hp fp sp ->ordered_arenas hp fp sp ->
has_word s(strlit "p")p ->has_word s(strlit "n")n ->
evaluate(list_site,s)=(Some(panSem.Return out),t) ->old_heap_words s t hp.
Proof.
intros M Ptr O P Narg E.
destruct(decode_list_dispatch s t hp fp sp out M Ptr O E) as (count & entry & final & Frame & Me & Arr & Local & G & Mem & Paths).
assert(Pe:has_word entry(strlit "p")p) by(unfold has_word;rewrite Local by discriminate;exact P).
assert(Ne:has_word entry(strlit "n")n) by(unfold has_word;rewrite Local by discriminate;exact Narg).
destruct Paths as [(-> & Pair)|(-> & Branch)];destruct Frame as (Room & Alloc & Ord & Low & High).
- change(w2n hp+32<=w2n(heap_next hp(n2w 32))) in Room.
pose proof(pair_old_heap entry final (heap_next hp(n2w 32)) fp sp hp p n out Me Alloc Ord Arr Pe Ne Pair) as Keep.
intros a Fit;rewrite Mem,Keep by lia;apply(proj2(proj2 Low));lia.
- change(w2n hp+272<=w2n(heap_next hp(n2w 272))) in Room.
pose proof(branch_node_heap entry final (heap_next hp(n2w 272)) fp sp hp p n out Me Alloc Ord Arr Pe Ne Branch) as Keep.
intros a Fit;rewrite Mem,Keep by lia;apply(proj2(proj2 Low));lia.
Qed.
End Qz395.

Module Qz396.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Qzf Qzb Qz1e Qzaf Qz9b Qzb0 Qzcd Qzd2 Qzc7 Qzc6 Qzc8 Qzda Qzdb.
Open Scope N_scope.
Local Opaque guest_table evaluate.

Import asm.
Import Qzd Qzdc Qzc4 Qz96 Qz9d Qz9c Qzd1 Qzdd Qzae.
Import Ast.
Import Parameters.
Import Qz99 Qze2 Qze1 Qzb8 Qze0.
Import Qz387 Qze3 Qz392 Qz395.
Theorem decode_step_old_heap {F} (s t:state 64 F) hp fp sp p n out :
mapped s -> arena_pointers s hp fp sp -> ordered_arenas hp fp sp ->
has_word s (strlit "p") p -> has_word s (strlit "n") n ->
evaluate(function_body guestFn__decode_step,s)=(Some(panSem.Return out),t) ->
old_heap_words s t hp.
Proof.
intros M Ptr O P Narg E;unfold function_body in E;cbn [guestFn__decode_step body] in E.
destruct (returned_decl _ _ _ _ _ _ _ E) as (it0 & u & It & R1 & ->).
destruct (returned_decl _ _ _ _ _ _ _ R1) as (e0 & v & Ev & R2 & ->).
match type of R2 with evaluate(_,?st)=_=>set (entry:=st) in * end.
destruct (after_caught_rlp _ _ _ _ entry v _ (proj1 M) R2) as (args & block & ls & rt & val & z & Args & L & Run & Tail).
assert (Fr:framed s (set_locals ls (dec_clock entry)) hp fp sp) by
(split;[exact M|split;[exact O|split;[exact Ptr|split;repeat split;intros;reflexivity]]]).
destruct (full_framed _ _ _ _ L _ _ _ _ _ _ _ Fr Run) as (Mz & Oz & Pz & Low & High).
match type of Tail with evaluate(_,?st)=_=>set (body_entry:=st) in * end.
destruct (before_list _ _ body_entry v out (proj1 Mz) Tail) as [(Val & ->)|List].
- intros a Fit;apply(proj2(proj2 Low));destruct O as (_ & Hp & Fp & _);lia.
- assert (Src:has_word body_entry (strlit "p") p /\ has_word body_entry (strlit "n") n).
{ unfold body_entry,entry,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto. }
pose proof(list_old_heap body_entry v hp fp sp p n out Mz Pz Oz (proj1 Src) (proj2 Src) List) as Keep.
intros a Fit;change(memory v a=memory s a);rewrite Keep by exact Fit;apply(proj2(proj2 Low));destruct O as (_ & Hp & Fp & _);lia.
Qed.

Corollary decode_call_old_heap {F} args pc ls rt (s t:state 64 F) hp fp sp out :
lookup_code guest_table (strlit "_decode_step") args=Some(pc,(ls,rt)) ->
mapped s -> arena_pointers s hp fp sp -> ordered_arenas hp fp sp ->
evaluate(pc,set_locals ls s)=(Some(panSem.Return out),t) ->
old_heap_words s t hp.
Proof.
assert (D:FLOOKUP guest_table (strlit "_decode_step")=Some ([(strlit "db",One);(strlit "p",One);(strlit "n",One)],(function_body guestFn__decode_step,Comb [One;One]))) by (vm_compute;reflexivity).
intros L M P O E;unfold lookup_code in L;rewrite D in L;destruct (_ && _)%bool eqn:B;[injection L as <- <- <-|discriminate L].
apply Bool.andb_true_iff in B as [_ R];apply bool_decide_spec in R.
inversion R as [|? db ? rest DB R1];subst;clear R.
inversion R1 as [|? p ? rem Pshape R2];subst;clear R1.
inversion R2 as [|? n ? tail Nshape R3];subst;clear R2.
inversion R3;subst;clear R3.
destruct p as [[p]| | ],n as [[n]| | ];try discriminate Pshape;try discriminate Nshape.
eapply (decode_step_old_heap _ _ hp fp sp p n out) in E;[exact E|exact M|exact P|exact O| |].
all: match goal with |- has_word _ ?key ?w => change (FLOOKUP (FEMPTY |+ (strlit "db",db) |+ (strlit "p",ValWord p) |+ (strlit "n",ValWord n)) key=Some(ValWord w)) end;rewrite !FLOOKUP_UPDATE;reflexivity.
Qed.

Import Qze4 Qz38c Qzb2 Qzac Qzea Qz8a Qzb3.
Theorem push_iteration_old_heap {F} (s t:state 64 F) hp fp sp root fs :
witness_configuration s hp fp sp root fs 1 ->evaluate(snd witness_loop,s)=(None,t) ->old_heap_words s t hp.
Proof.
intros (M & Ptr & O & Top & Mode & Chain & Owners & _) E;rewrite(enter_decode s Mode) in E.
destruct (normal_bind _ _ _ _ _ _ _ E) as (args & pc & ls & rt & val & z & u & Args & L & Run & Tail & ->).
rewrite (proj1 M) in L.
destruct (decode_step_call _ _ _ _ (dec_clock s) z hp fp sp root fs val L M Ptr O Chain Owners Run) as (next & Rise & Post).
pose proof(decode_call_old_heap _ _ _ _ (dec_clock s) z hp fp sp val L M Ptr O Run) as Keep.
set (entry:=set_var (strlit "d") val (set_locals (locals s) z)) in *.
assert (D:FLOOKUP (locals entry) (strlit "d")=Some val) by (unfold entry;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert (T:has_word entry top_key root) by (unfold entry,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Top).
destruct Post as [(V & _)|[(child & V & _)|(f & (q & V & NZ & Floor & Room & Pt & Ot & Fields & Ch) & Own)]];rewrite V in D.
- rewrite(child_decode_tail entry u (n2w 0) D Tail);exact Keep.
- rewrite(child_decode_tail entry u child D Tail);exact Keep.
- pose proof(record_decode_tail entry u q D Tail) as Install.
destruct(install_write_address entry u (ValWord(n2w 1)) q root D T Install) as (_ & Other).
intros a Fit;change(memory u a=memory s a);rewrite Other;[apply Keep,Fit|intros ->;destruct O as (_ & Hp & Fp & _);lia].
Qed.
End Qz396.

Module Qz397.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzf Qzd Qz1e Qzaf Qzc0 Qzbc Qzc1 Qzc6 Qz99 Qzb0 Qzb.
Open Scope N_scope.
Import Qzc7 Qza1 Qza2 Qzae.
Local Opaque guest_table evaluate.

Import Qzc8 Qzb7 Qz93 Qzcc Qzc3 Qzac Qzb2 Qz96 Qz88 Qz8a Qz94.

Import Qzcd Qzce Qz9b Qzd1.
Import Qzd2.
Import Parameters.
Import Qz392 Qzd3.
Definition resolved_at (v:panSem.v 64) (hp:word 64) := forall ptr,
v=panSem.RStruct [ValWord(n2w 0);ValWord ptr;ValWord(n2w 0);ValWord(n2w 0)] ->ptr=n2w 0 \/ ptr=hp.
Theorem resolve_step_heap {F} (s t:state 64 F) hp fp sp out :
mapped s -> arena_pointers s hp fp sp -> ordered_arenas hp fp sp ->
evaluate(function_body guestFn__resolve_step,s)=(Some(panSem.Return out),t) ->
old_heap_words s t hp /\ resolved_at out hp.
Proof.
intros M Ptr O E;assert(Fp:w2n hp<=w2n fp) by(destruct O as (_ & A & B & _);lia);unfold function_body in E;cbn [guestFn__resolve_step body] in E.
destruct (returned_decl _ _ _ _ _ _ _ E) as (it & u & _ & A & ->).
destruct (returned_decl _ _ _ _ _ _ _ A) as (err & y & _ & B & ->).
match type of B with evaluate(_,?entry)=_=>set (start:=entry) in * end.
destruct (after_caught_rlp _ _ _ _ start y out (proj1 M) B) as (args & pc & ls & rt & v & z & _ & L & Run & Rest).
set (input:=set_locals ls (dec_clock start)) in *.
assert (Pre:framed s input hp fp sp) by (split;[exact M|split;[exact O|split;[exact Ptr|split;repeat split;reflexivity]]]).
pose proof (item_framed _ _ _ _ L s input z hp fp sp v Pre Run) as Post.
destruct (returned_item_words _ _ _ _ input z v L (proj1 M) Run) as (tag & hash & len & total & ->).
match type of Rest with evaluate(_,?st)=_=>set (parsed:=st) in * end.
assert (It:FLOOKUP (locals parsed) (strlit "it")=Some(panSem.RStruct [ValWord tag;ValWord hash;ValWord len;ValWord total]))
by (unfold parsed;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
apply return_path_split in Rest;[|reflexivity];destruct Rest as [Bytes|Inline].
2:{ destruct (return_four _ _ _ _ _ _ _ Inline) as (w & x & sz & h & [= <-] & _ & _ & [= <-] & -> & ->).
destruct Post as (_ & _ & _ & Low & _);split;[intros a Fit;apply(proj2(proj2 Low));lia|intros ptr H;discriminate]. }
apply return_path_split in Bytes;[|reflexivity];destruct Bytes as [Empty|Lookup].
{ destruct (return_four _ _ _ _ _ _ _ Empty) as (w & x & sz & h & [= <-] & [= <-] & [= <-] & [= <-] & -> & ->).
destruct Post as (_ & _ & _ & Low & _);split;[intros a Fit;apply(proj2(proj2 Low));lia|intros ptr H;injection H as <-;auto]. }
assert (C:code parsed=guest_table) by exact (proj1 (proj1 Post)).
pose proof (after_mpt_guard _ _ _ parsed y out C Lookup) as DB.
destruct (returned_bind_state _ _ _ _ _ _ _ _ DB) as (vs & b & locals0 & sh & val0 & looked & a & _ & DBL & DBR & Cont & ->).
rewrite C in DBL;pose proof (database_lookup_frame _ _ _ _ DBL s (set_locals locals0 (dec_clock parsed)) looked hp fp sp val0 Post DBR) as PostDB.
match type of Cont with evaluate(_,?st)=_=>set (found:=st) in * end.
assert (IF:FLOOKUP (locals found) (strlit "it")=Some(panSem.RStruct [ValWord tag;ValWord hash;ValWord len;ValWord total])).
{ unfold found;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact It. }
apply return_path_split in Cont;[|reflexivity];destruct Cont as [Miss|Hit].
2:{ destruct (return_four _ _ _ _ _ _ _ Hit) as (w & x & sz & h & [= <-] & _ & _ & H & -> & ->).
cbn [eval] in H;rewrite IF in H;injection H as <-.
destruct PostDB as (_ & _ & _ & Low & _);split;[intros addr Fit;apply(proj2(proj2 Low));lia|intros ptr Eq;discriminate]. }
destruct (returned_bind_state _ _ _ _ _ _ _ _ Miss) as (argsH & pcH & lsH & rtH & node & alloc & final & Hargs & LH & Alloc & Ret & ->).
cbn [extra.OPT_MMAP eval] in Hargs;rewrite IF in Hargs;injection Hargs as <-.
destruct PostDB as (Map & _ & P & Low & High).
assert (Code:code found=guest_table) by exact (proj1 Map);rewrite Code in LH.
pose proof (hashed_call_fresh hash pcH lsH rtH (dec_clock found) alloc hp fp sp node LH Code P O Alloc) as Fresh.
destruct (fresh_node_arenas _ _ _ _ _ _ _ P O Fresh) as [NewP NewO].
destruct Fresh as (-> & Room & Limit & _ & Outside).
destruct (return_four _ _ _ _ _ _ _ Ret) as (w & x & sz & h & [= <-] & X & [= <-] & [= <-] & -> & ->).
cbn [eval set_var set_locals locals] in X;rewrite FLOOKUP_UPDATE in X;injection X as <-.
split;[|intros ptr Eq;injection Eq as <-;auto].
intros addr Fit;change(memory alloc addr=memory s addr);rewrite Outside by(left;lia);apply(proj2(proj2 Low));lia.
Qed.

Import Qzdf Qzea Qzc2.
Theorem resolve_iteration_heap {F} (s t:state 64 F) hp fp sp root f fs :
witness_configuration s hp fp sp root (f::fs) 2 ->evaluate(snd witness_loop,s)=(None,t) ->
old_heap_words s t hp /\ (has_word t empty_mode (n2w 0) -> exists child,
has_word t(strlit "result")child /\ (child=n2w 0 \/ child=hp)).
Proof.
intros (M & Ptr & O & T & Mode & Chain & _ & _) E.
rewrite(enter_resolution s Mode) in E.
destruct (normal_decl _ _ _ _ _ _ E) as (arr & u & Read & Body & ->).
set (start:=set_var (strlit "arr") arr s) in Body.
destruct (normal_bind _ _ _ _ _ _ _ Body) as (args & pc & ls & rt & v & done0 & z & _ & L & Run & Tail & ->).
assert (D:FLOOKUP guest_table (strlit "_resolve_step")=
Some ([(strlit "db",One);(strlit "p",One);(strlit "n",One)],(function_body guestFn__resolve_step,Comb [One;One;One;One]))) by (vm_compute;reflexivity).
assert (C:code start=guest_table) by exact (proj1 M);change (lookup_code (code start) (strlit "_resolve_step") args=Some(pc,(ls,rt))) in L.
unfold lookup_code in L;rewrite C,D in L;destruct (_ && _)%bool;[injection L as <- <- <-|discriminate L].
match type of Run with evaluate(_,?entry)=_=>set (input:=entry) in * end.
destruct(resolve_step_heap input done0 hp fp sp v M Ptr O Run) as (Low & Fresh).
destruct (resolve_step_post input done0 hp fp sp v M Ptr O Run) as (hp' & Mono & O' & P & High & Output).
set (after:=set_var (strlit "r") v (set_locals (locals start) done0)) in Tail.
change (evaluate(resolve_tail,after)=(None,z)) in Tail.
assert (Top:has_word after top_key root).
{ unfold after,start,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact T. }
assert (Saved:FLOOKUP (locals after) (strlit "r")=Some v).
{ unfold after;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity. }

assert(Post:old_heap_words s z hp).
{ intros a Fit;rewrite(resolve_tail_footprint after z root v hp' Top Saved Output Tail a);[apply Low,Fit|].
intros ->;destruct Chain as (_ & Lo & Upper & _);destruct O as (_ & H & Lw & Order & _).
rewrite frame_slot_offset in Fit by(assert(Cap:scratchEnd<=dimword 64) by(vm_compute;discriminate);lia);lia. }
split;[exact Post|];intros Returned;destruct Output as [(child & V & Bound)|(data & size & hash & V)];rewrite V in Saved.
- destruct(resolved_witness_state false after z root child (n2w 0) (n2w 0) (w2n sp) scratchEnd f fs 0
Top Saved ltac:(vm_compute;discriminate) ltac:(eapply (witness_chain_protected _ (memory s) _ (w2n sp));[lia|vm_compute;discriminate|intros a [B _];exact(High a B)|exact Chain]) Tail)
as (_ & _ & Res & _);exists child;split;[apply leave_word;[discriminate|apply leave_word;[discriminate|exact Res]]|exact(Fresh child V)].
- destruct(descending_result after z root data size hash (w2n sp) scratchEnd f fs Top Saved ltac:(vm_compute;discriminate)
ltac:(eapply (witness_chain_protected _ (memory s) _ (w2n sp));[lia|vm_compute;discriminate|intros a [B _];exact(High a B)|exact Chain]) Tail) as (_ & Md & _).
assert(Bad:has_word (leave_local s (leave_local start z (strlit "r")) (strlit "arr")) empty_mode (n2w 1)) by (apply leave_word;[discriminate|apply leave_word;[discriminate|exact Md]]).
unfold has_word in Returned;rewrite Bad in Returned;discriminate.
Qed.
End Qz397.

Module Qz398.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Qz2f6 Qz2f4 Qz2f3 Qz1d1 Qz8e Qz8a Qz1d0 Qz159 Qz2f5 Qzc Qzb Qz100 Qzf5 Qzf.
Open Scope N_scope.
Import Qzb4 Qzd2 Qzd1 Qzdd Qzde Qze1 Qzaf Qz9a Qz9b Qzdb Qzd.
Import Qz386 Qz99 Qzb0 Qz9d Qzc4.
Import Ast.
Definition extension_node_writes nib len child:field_writes:=
[(0,n2w 2);(8,n2w 0);(16,n2w 0);(24,n2w 0);(32,nib);(40,len);(48,child)].
Lemma extension_node_trace {F} (s:state 64 F) q nib len child:
has_word s(strlit "nd") q ->has_word s(strlit "nib")nib ->has_word s(strlit "nlen")len ->
has_word s(strlit "child")child ->
store_trace s q (ValWord q) (extension_node_writes nib len child) (node_tail guestFn_node_new_ext).
Proof.
unfold has_word;intros Nd Nib Len Child;cbv [node_tail function_body guestFn_node_new_ext body extension_node_writes store_trace];
repeat(split;[trace_field|]);trace_field.
Qed.
Local Opaque evaluate guest_table.
Theorem new_extension_fields {F} (s t:state 64 F) nib len child out:
code s=guest_table ->has_word s(strlit "nib")nib ->has_word s(strlit "nlen")len ->has_word s(strlit "child")child ->
evaluate(function_body guestFn_node_new_ext,s)=(Some(panSem.Return out),t) ->
exists q,out=ValWord q /\ memory t(q+n2w 0)%w=panSem.Word(n2w 2) /\memory t(q+n2w 32)%w=panSem.Word nib /\
memory t(q+n2w 40)%w=panSem.Word len /\memory t(q+n2w 48)%w=panSem.Word child.
Proof.
intros Code Nib Len Child Run;destruct(returned_bind_state _ _ _ _ _ _ _ _ Run) as (vs & pc & ls & sh & ptr & u & v & [= <-] & L & Init & Fields & ->).
unfold lookup_code in L;rewrite Code,alloc_lookup_fields in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate].
lazymatch type of Init with evaluate(_,?st)=_=>set(callee:=st) in Init end.
destruct(heap_alloc_return callee u (n2w 56) ptr Code ltac:(unfold has_word;change(FLOOKUP (FEMPTY |+ (strlit "n",ValWord(n2w 56:word 64)))(strlit "n")=Some(ValWord(n2w 56)));rewrite FLOOKUP_UPDATE;reflexivity) Init) as (q & _ & _ & _ & -> & _).
set(entry:=set_var(strlit "nd")(ValWord q)(set_locals(locals s)u)) in Fields.
assert(T:store_trace entry q (ValWord q) (extension_node_writes nib len child) (node_tail guestFn_node_new_ext)).
{ apply extension_node_trace;unfold entry,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;assumption || reflexivity. }
destruct(store_trace_sound _ _ _ _ _ _ _ _ eq_refl T Fields) as (Val & _ & Mem).
exists q;split;[exact Val|];cbn [leave_local set_locals memory].
assert(Fit:List.Forall (fun x:N*word 64=>fst x<dimword 64) (extension_node_writes nib len child)) by repeat constructor.
repeat split.
all: rewrite (Mem _),read_written_offset;[reflexivity|reflexivity|exact Fit].
Qed.
End Qz398.

Module Qz399.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Qz2f6 Qz2f4 Qz2f3 Qz1d1 Qz8e Qz8a Qz1d0 Qz159 Qz2f5 Qzc Qzb Qz100 Qzf5 Qzf.
Open Scope N_scope.
Import Qzb4 Qzd2 Qzd1 Qzdd Qzde Qze1 Qzaf Qz9a Qz9b Qzdb Qzd.
Import Qz386 Qz99 Qzb0 Qz9d Qzc4.
Import Ast.
Import Qz398 Qzb2 Qzca Qzcb Qzcc Qzc9 Qzac Qz96 Qz9d Qz22 Qza1 Qza2 Qzc1 Qz88.
Import alist.
Import list.
Local Opaque guest_table evaluate.
Import Qz1e Qz9c Qzb1 Qz392 Qz38b Qzd0 Qze5.
Lemma finish_cached_fields_only {F} key (s t:state 64 F) q rec:
has_word s key q ->has_word s top_key rec ->evaluate(finish_node_fields key,s)=(None,t) ->
forall a,a<>(q+n2w 8)%w -> a<>(q+n2w 16)%w -> memory t a=memory s a.
Proof.
intros Q R E;destruct(seq_done _ _ _ _ E) as (u & A & Tail);destruct(seq_done _ _ _ _ Tail) as (v & B & Pop).
destruct(copy_frame_field_effect key 8 48 s u q rec Q R A) as (Lu & _ & _ & M1).
assert(Qu:has_word u key q) by(unfold has_word;rewrite Lu;exact Q).
assert(Ru:has_word u top_key rec) by(unfold has_word;rewrite Lu;exact R).
destruct(copy_frame_field_effect key 16 56 u v q rec Qu Ru B) as (_ & _ & _ & M2).
destruct(seq_done _ _ _ _ Pop) as (z & First & Last).
assert(Keep: memory t=memory v).
{ unfold restore_slot in First;rewrite evaluate_eqn in First,Last;cbn [evaluate_body] in First,Last.
destruct(eval _ _) in First;[|discriminate];destruct(is_valid_value _ _ _ _) in First;[injection First as <-|discriminate].
destruct(eval _ _) in Last;[|discriminate];destruct(is_valid_value _ _ _ _) in Last;[injection Last as <-|discriminate];reflexivity. }
intros a D8 D16;rewrite Keep,M2,M1 by assumption;reflexivity.
Qed.
Lemma hash_store_only {F} (s t:state 64 F) rv :
has_word s (strlit "result") rv ->
evaluate(write_hash,s)=(None,t) ->
forall a,a<>(rv+n2w 24)%w ->memory t a=memory s a.
Proof.
intros R E;cbv [write_hash resume_nonempty witness_loop snd function_body guestFn__decode_witness_node_body body] in E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E.
match type of E with context [eval s ?g]=>destruct (eval s g) as [[[w]| | ]|] eqn:G end;try discriminate E.
destruct (negb _).
- cbn [eval extra.OPT_MMAP] in G;destruct (FLOOKUP (locals s) (strlit "hash")) as [[[h]| | ]|] eqn:H;try discriminate G.
destruct (stored_word s t (increment (strlit "result") (n2w 24)) (Var Local (strlit "hash")) _ h (increment_eval s _ rv (n2w 24) R) H E) as (_ & _ & Other).
exact Other.
- rewrite evaluate_eqn in E;injection E as <-;intros;reflexivity.
Qed.

Lemma resume_extension_heap {F} (s t:state 64 F) hp fp sp root :
mapped s -> arena_pointers s hp fp sp -> ordered_arenas hp fp sp ->
has_word s top_key root ->
evaluate(resume_extension,s)=(None,t) ->
old_heap_words s t hp.
Proof.
intros M Ptr O Top E.
destruct (seq_done _ _ _ _ E) as (u & Guard & Rest).
pose proof (mpt_fail_guard _ _ s u (proj1 M) Guard) as ->.
destruct (normal_decl _ _ _ _ _ _ Rest) as (ck & z & Read & B & ->).
set (start:=set_var (strlit "ck") ck s) in B.
destruct (seq_done _ _ _ _ B) as (v & Guard2 & Build).
pose proof (mpt_fail_guard _ _ start v (proj1 M) Guard2) as ->.
destruct (normal_bind _ _ _ _ _ _ _ Build) as (args & pc & ls & rt & value & alloc & y & A & L & Run & Tail & ->).
assert (C:code start=guest_table) by exact (proj1 M);change (lookup_code (code start) (strlit "node_new_ext") args=Some(pc,(ls,rt))) in L;rewrite C in L.
pose proof (extension_call_fresh _ _ _ _ (dec_clock start) alloc hp fp sp value L C Ptr O Run) as Fresh.
destruct (fresh_node_arenas _ _ _ _ _ _ _ Ptr O Fresh) as (NewPtr & NewOrder).

destruct Fresh as (-> & Room & Ceiling & _ & Outside).
set (entry:=set_var (strlit "ex") (ValWord hp) (set_locals (locals start) alloc)) in Tail.
assert (Keys:has_word entry (strlit "ex") hp /\ has_word entry top_key root).
{ unfold has_word,entry,start;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto. }
intros a Before;change(memory y a=memory s a).
rewrite(finish_cached_fields_only (strlit "ex") entry y hp root (proj1 Keys)(proj2 Keys) Tail a);
try(intros ->;rewrite frame_slot_offset in Before by(pose proof(w2n_lt(heap_next hp(n2w 56)));lia);lia).
change(memory alloc a=memory s a);apply Outside;left;lia.
Qed.


Import Qzae Qzd0.
Theorem extension_iteration_heap {F} (s t:state 64 F) hp fp sp hi root rv fs :
mapped s -> arena_pointers s hp fp sp -> ordered_arenas hp fp sp ->
has_word s top_key root -> has_word s (strlit "result") rv -> has_word s empty_mode (n2w 0) ->
w2n rv+32<=w2n sp -> hi<=dimword 64 ->
witness_chain (memory s) (w2n sp) hi root (ExtensionFrame::fs) ->
evaluate(snd witness_loop,s)=(None,t) ->
forall a,w2n a+8<=w2n hp ->a<>(rv+n2w 24)%w ->memory t a=memory s a.
Proof.
intros M Ptr O Top R Md Safe Cap Chain E.
rewrite (enter_resume s root Md Top (proj1 Chain)) in E.
destruct (normal_decl _ _ _ _ _ _ E) as (hash & u & Read & Body & ->).
set (start:=set_var (strlit "hash") hash s) in Body.
destruct (seq_done _ _ _ _ Body) as (z & Update & Dispatch).
assert (Local:forall key w,key<>strlit "hash" -> has_word s key w -> has_word start key w).
{ intros key w D V;unfold start,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct (decide _);congruence. }
destruct (hash_store_effect start z rv sp (Local (strlit "result") rv ltac:(discriminate) R) Safe Update) as (G & L & Above).
assert (Copy:forall i,i<88 -> memory z (root+n2w i)%w=memory s (root+n2w i)%w).
{ intros i I;apply Above;destruct Chain as (_ & Low & High & _);rewrite frame_slot_offset by lia;lia. }
assert (Words:forall key w,key<>strlit "hash" -> has_word s key w -> has_word z key w)
by (intros key w D V;unfold has_word;rewrite L;apply Local;assumption).
assert (Tz:has_word z top_key root) by (apply Words;[discriminate|exact Top]).
assert (K:memory z (root+n2w 8)%w=Word(n2w 1)).
{ rewrite Copy by lia;exact (proj1 (proj2 (proj2 (proj2 Chain)))). }
pose proof (extension_kind_dispatch z u root _ _ Tz K Dispatch) as Run.
assert (Cz:witness_chain (memory z) (w2n sp) hi root (ExtensionFrame::fs)).
{ apply (witness_chain_protected _ (memory s) _ (w2n sp));try assumption;try lia.
intros a [Low _];exact (Above a Low). }
assert (Pz:arena_pointers z hp fp sp) by (unfold arena_pointers;rewrite G;exact Ptr).

pose proof(resume_extension_heap z u hp fp sp root (mapped_preserved _ _ _ _ Update M) Pz O Tz Run) as Kept.
pose proof(hash_store_only start z rv (Local (strlit "result") rv ltac:(discriminate) R) Update) as Hash.
intros a Fit Away;change(memory u a=memory s a);rewrite Kept by exact Fit;apply Hash,Away.
Qed.
End Qz399.

Module Qz39a.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzf Qzd Qz1e Qzaf Qzc0 Qzbc Qzc1 Qzc6 Qz99 Qzb0 Qzb.
Open Scope N_scope.
Import Qzc7 Qza1 Qza2 Qzae.
Local Opaque guest_table evaluate.

Import Qzc8 Qzb7 Qz93 Qzcc Qzc3 Qzac Qzb2 Qz96 Qz88 Qz8a Qz94.

Import Qz22 Qz9d Qz9c Qzcb Qzcd Qzb1 Qzb4.
Import asm.
Import lemmas.
Local Opaque guest_table evaluate.
Import list.
Import alignment.
Import Parameters SourceSemantics.
Import Qz9b Qzca Qzd0.
Import Qze0 Qzd1 Qzc9.

Import Qze5.
Import Qz399 Qz392.
Lemma value_prefix_outside {F} p (shape:value_prefix p) : forall (s t:state 64 F) node ptr len tag total,
w2n node+176<=dimword 64 -> bv_bindings s node ptr len tag total ->
evaluate(p,s)=(None,t) -> forall a,outside_allocation node 176 a ->memory t a=memory s a.
Proof.
induction shape;intros s t node ptr len tag total fit bind E.
- rewrite evaluate_eqn in E;injection E as <-;intros;reflexivity.
- destruct (assignment_state _ _ _ _ E) as (v & _ & ->);intros;reflexivity.
- destruct bind as (B & V).
assert (W:exists w,eval s (RField field (Var Local branch_value_key))=Some(ValWord w)).
{ destruct H0 as [->| ->];cbn [eval];rewrite V;[exists ptr|exists len];reflexivity. }
destruct W as [w W];destruct (stored_word _ _ _ _ _ _ (increment_eval _ _ _ _ B) W E) as (_ & _ & Same).
intros x [Lo|Hi];apply Same;intros ->;rewrite frame_slot_offset in * by lia;lia.
- destruct(seq_done _ _ _ _ E) as (u & A & B).
pose proof(value_prefix_sound a shape1 s u node ptr len tag total fit bind A) as First.
intros x Outside;rewrite(IHshape2 u t node ptr len tag total fit (value_bindings_preserved _ _ _ _ _ _ _ First bind) B x Outside).
exact(IHshape1 s u node ptr len tag total fit bind A x Outside).
- rewrite evaluate_eqn in E;cbn [evaluate_body] in E;destruct (eval s g) as [[[v]| | ]|];try discriminate E.
destruct (negb _);[eapply IHshape1|eapply IHshape2];eassumption.
Qed.

Lemma last_value_heap {F} (s t:state 64 F) br root prev lo ptr len tag total :
code s=guest_table -> has_word s top_key root -> memory s root=Word prev -> lo<=w2n root ->
bv_bindings s br ptr len tag total -> w2n br+176<=lo ->
evaluate(last_branch_tail,s)=(None,t) -> forall a,outside_allocation br 176 a ->memory t a=memory s a.
Proof.
intros Code Top Link Low Bind Room E.
destruct (Qz8a.normal_decl _ _ _ _ _ _ E) as (occ & z & Read & Body & ->).
set (start:=set_var occupancy_key occ s) in *.
destruct (seq_done _ _ _ _ Body) as (u & Update & Rest).
destruct (seq_done _ _ _ _ Rest) as (v & Guard & Save).
assert (Tmp:branch_value_effect s start br).
{ constructor;try reflexivity;intros k Ne;unfold start;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct (decide _);congruence. }
assert (B':bv_bindings start br ptr len tag total) by (apply (value_bindings_preserved s start);assumption).
pose proof (value_prefix_sound last_value_updates guest_last_value_updates start u br ptr len tag total ltac:(pose proof (w2n_lt root);lia) B' Update) as Effect.
pose proof (value_effect_trans s start u br Tmp Effect) as [L G Other].
assert (CodeU:code u=guest_table) by (rewrite (evaluate_code_invariant _ _ _ _ Update);exact Code).
pose proof (mpt_fail_guard _ _ u v CodeU Guard) as ->.

assert (T:has_word u top_key root) by (unfold has_word;rewrite L by discriminate;exact Top).
assert (Br:has_word u branch_node_key br) by (unfold has_word;rewrite L by discriminate;exact (proj1 Bind)).
pose proof(value_prefix_outside _ guest_last_value_updates start u br ptr len tag total ltac:(pose proof(w2n_lt root);lia) B' Update) as Keep.
intros a Out;change(memory z a=memory s a).
rewrite(finish_cached_fields_only branch_node_key u z br root Br T Save a);[apply Keep,Out| |].
all:intros ->;destruct Out as [Lo|Hi];rewrite frame_slot_offset in * by(pose proof(w2n_lt root);lia);lia.
Qed.

Lemma last_slot_heap {F} (s t:state 64 F) hp fp sp hi br root prev fs :
mapped s -> arena_pointers s hp fp sp -> ordered_arenas hp fp sp ->
has_word s branch_node_key br -> has_word s top_key root -> memory s root=Word prev ->
w2n br+176<=w2n sp -> hi<=dimword 64 -> witness_chain (memory s) (w2n sp) hi root (BranchFrame 15::fs) ->
evaluate(last_slot,s)=(None,t) -> forall a,w2n a+8<=w2n hp ->outside_allocation br 176 a -> memory t a=memory s a.
Proof.
intros M P O Br T Link Room Bound Chain E.
destruct (normal_decl _ _ _ _ _ _ E) as (arr & u & Read & B & ->).
set (start:=set_var (strlit "arr2") arr s) in *.
destruct (normal_bind _ _ _ _ _ _ _ B) as (args & pc & ls & rt & value & z & y & A & L & Run & Rest & ->).
assert (C:code start=guest_table) by exact (proj1 M);change (lookup_code (code start) (strlit "rlp_item") args=Some(pc,(ls,rt))) in L;rewrite C in L.
set (entry:=set_locals ls (dec_clock start)) in *.
destruct (returned_item_words _ _ _ _ entry z _ L C Run) as (tag & ptr & len & total & ->).
destruct (item_keeps_witness _ _ _ _ entry z hp fp sp hi root _ _ L M P O Bound Chain Run) as ((Ptrs & Heap & High) & Frames).
set (after:=set_var branch_value_key (panSem.RStruct [ValWord tag;ValWord ptr;ValWord len;ValWord total]) (set_locals (locals start) z)) in *.
assert (Local:forall key w,key<>branch_value_key -> key<>strlit "arr2" -> has_word s key w -> has_word after key w).
{ intros key w D D' H;unfold after,start,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;repeat destruct (decide _);congruence. }
assert (Bind:bv_bindings after br ptr len (ValWord tag) (ValWord total)).
{ split;[exact (Local branch_node_key br ltac:(discriminate) ltac:(discriminate) Br)|unfold after;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity]. }
assert (Cz:code after=guest_table) by (exact (eq_trans (evaluate_code_invariant _ _ _ _ Run) C)).
change (evaluate(last_branch_tail,after)=(None,y)) in Rest.

assert (Low:w2n sp<=w2n root) by exact (proj1 (proj2 Chain)).
assert (LinkZ:memory after root=Word prev) by (change (memory z root=Word prev);rewrite High by exact Low;exact Link).
pose proof(last_value_heap after y br root prev (w2n sp) ptr len _ _ Cz (Local top_key root ltac:(discriminate) ltac:(discriminate) T) LinkZ Low Bind Room Rest) as Keep.
intros a Fit Out;change(memory y a=memory s a);rewrite Keep by exact Out;apply(proj2(proj2 Heap));destruct O as (_ & H & Fp & _);lia.
Qed.
End Qz39a.

Module Qz39b.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzf Qzd Qz1e Qzaf Qzc0 Qzbc Qzc1 Qzc6 Qz99 Qzb0 Qzb.
Open Scope N_scope.
Import Qzc7 Qza1 Qza2 Qzae.
Local Opaque guest_table evaluate.

Import Qzc8 Qzb7 Qz93 Qzcc Qzc3 Qzac Qzb2 Qz96 Qz88 Qz8a Qz94.

Import Qz22 Qz9d Qz9c Qzcb Qzcd Qzb1 Qzb4.
Import asm.
Import lemmas.
Local Opaque guest_table evaluate.
Import list.
Import alignment.
Import Parameters SourceSemantics.
Import Qz9b Qzca Qzd0.
Import Qze0 Qzd1 Qzc9.

Import Qze5.
Import Qzc4 Qza8 Qze6 Qzc3 Qzcf Qze7.
Import Qz39a Qz392.
Lemma occupancy_old_heap {F} (s t:state 64 F) root lo hi f fs guard :
has_word s top_key root -> hi<=dimword 64 -> witness_chain (memory s) lo hi root (f::fs) ->
evaluate(If guard (panLang.Store (increment top_key (n2w 40))
(Op Add [panLang.Load One (increment top_key (n2w 40));panLang.Const(n2w 1)])) panLang.Skip,s)=(None,t) ->
forall a,w2n a<lo ->memory t a=memory s a.
Proof.
intros Top Bound Chain Run;rewrite evaluate_eqn in Run;cbn [evaluate_body] in Run.
destruct (eval s guard) as [[[b]| | ]|];try discriminate Run.
destruct (negb _).
- destruct (stored_value _ _ _ _ Run) as (v & Val).
destruct (addition_inputs _ _ _ _ Val) as (x & y & _ & _ & ->).
destruct (stored_word _ _ _ _ _ _ (increment_eval _ _ _ _ Top) Val Run) as (_ & _ & Other).
intros a Above;apply Other;intros ->;destruct Chain as (_ & Low & High & _);rewrite frame_slot_offset in Above by lia;lia.
- rewrite evaluate_eqn in Run;injection Run as <-;intros a Above;reflexivity.
Qed.

Lemma advance_cursor_heap {F} (s t:state 64 F) root lo hi slot fs :
slot<15 -> has_word s top_key root -> has_word s (strlit "i") (n2w slot) ->
hi<=dimword 64 -> witness_chain (memory s) lo hi root (BranchFrame slot::fs) ->
evaluate(advance_branch,s)=(None,t) -> forall a,w2n a<lo ->memory t a=memory s a.
Proof.
intros Small Top Index Cap Chain Run.
destruct (seq_done _ _ _ _ Run) as (u & Inc & Test).
destruct (assignment_state _ _ _ _ Inc) as (i & I & ->).
pose proof (increment_eval s _ _ (n2w 1) Index) as Add;unfold increment in Add.
rewrite Add,word_add_n2w in I;injection I as <-.
set (u:=set_var (strlit "i") (ValWord(n2w(slot+1))) s) in *.
rewrite evaluate_eqn in Test;cbn [evaluate_body eval] in Test.
assert (IU:has_word u (strlit "i") (n2w(slot+1))).
{ unfold u,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity. }
rewrite IU in Test;cbn [ValWord word_cmp] in Test.
assert (Cmp:word_lt (n2w(slot+1):word 64) (n2w 16)=true).
{ apply WORD_LT;left;rewrite !word_msb_w2n,!w2n_n2w.
change ((9223372036854775808<=?(slot+1) mod 18446744073709551616)=false /\
(slot+1) mod 18446744073709551616<16).
rewrite N.mod_small by lia;split;[apply N.leb_gt|];lia. }
rewrite Cmp in Test.
destruct (seq_done _ _ _ _ Test) as (v & Store & Assigns).
assert (TU:has_word u top_key root).
{ unfold u,has_word,top_key;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Top. }
pose proof (increment_eval u _ _ (n2w 32) TU) as Addr;unfold increment,top_key in Addr.
destruct (stored_word u v _ (Var Local (strlit "i")) _ _ Addr IU Store) as (_ & W & Other).
pose proof (updated_branch_cursor (memory u) (memory v) root lo hi slot fs Cap Small Chain W Other) as New.
destruct (store_keeps_bindings _ _ _ _ Store) as (L & G).
destruct (seq_done _ _ _ _ Assigns) as (z & S & M).
assert (IV:has_word v (strlit "i") (n2w(slot+1))) by (unfold has_word;rewrite L;exact IU).
pose proof (assign_from_word _ _ _ _ _ IV S) as ->.
destruct (assignment_state _ _ _ _ M) as (m & [= <-] & ->).
intros a Above;change (memory v a=memory s a);apply Other;intros ->;destruct Chain as (_ & Low & High & _);rewrite frame_slot_offset in Above by lia;lia.
Qed.

Lemma last_cursor_heap {F} (s t:state 64 F) hp fp sp hi br root fs :
mapped s -> arena_pointers s hp fp sp -> ordered_arenas hp fp sp ->
has_word s top_key root -> has_word s (strlit "i") (n2w 15) ->
has_word s branch_node_key br -> has_word s empty_mode (n2w 0) ->
w2n br+176<=w2n sp -> hi<=dimword 64 -> witness_chain (memory s) (w2n sp) hi root (BranchFrame 15::fs) ->
evaluate(advance_branch,s)=(None,t) -> forall a,w2n a+8<=w2n hp ->outside_allocation br 176 a -> memory t a=memory s a.
Proof.
intros M P O Top Idx Br Mode Room Cap Chain E.
destruct (seq_done _ _ _ _ E) as (u & Inc & Test).
destruct (assignment_state _ _ _ _ Inc) as (i & I & ->).
pose proof (increment_eval s _ _ (n2w 1) Idx) as Add;unfold increment in Add.
rewrite Add,word_add_n2w in I;injection I as <-.
set (start:=set_var (strlit "i") (ValWord(n2w 16)) s) in *.
rewrite evaluate_eqn in Test;cbn [evaluate_body eval] in Test.
assert (IU:has_word start (strlit "i") (n2w 16)) by (unfold start,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
change (15+1) with 16 in Test;fold start in Test;rewrite IU in Test.
change (evaluate(last_slot,start)=(None,t)) in Test.
assert (Words:has_word start top_key root /\ has_word start branch_node_key br /\ has_word start empty_mode (n2w 0)).
{ unfold start,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;repeat split;assumption. }
destruct Words as [T [B Md]].

pose proof Chain as Live;destruct Chain as (_ & Low & Hi & Fields & prev & Link & Ch).
exact(last_slot_heap start t hp fp sp hi br root prev fs M P O B T Link Room Cap Live Test).
Qed.
End Qz39b.

Module Qz39c.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzf Qzd Qz1e Qzaf Qzc0 Qzbc Qzc1 Qzc6 Qz99 Qzb0 Qzb.
Open Scope N_scope.
Import Qzc7 Qza1 Qza2 Qzae.
Local Opaque guest_table evaluate.

Import Qzc8 Qzb7 Qz93 Qzcc Qzc3 Qzac Qzb2 Qz96 Qz88 Qz8a Qz94.

Import Qz22 Qz9d Qz9c Qzcb Qzcd Qzb1 Qzb4.
Import asm.
Import lemmas.
Local Opaque guest_table evaluate.
Import list.
Import alignment.
Import Parameters SourceSemantics.
Import Qz9b Qzca Qzd0.
Import Qze0 Qzd1 Qzc9.

Import Qze5.
Import Qzc4 Qza8 Qze6 Qzc3 Qzcf Qze7.
Import Qze8.
Import Qz38a Qz389.
Import Qz39b Qz399.
Lemma branch_updates_heap {F} (s t:state 64 F) hp fp sp hi br root rv slot fs :
mapped s -> arena_pointers s hp fp sp -> ordered_arenas hp fp sp ->
has_word s top_key root -> has_word s (strlit "i") (n2w slot) -> has_word s branch_node_key br ->
has_word s (strlit "result") rv -> has_word s empty_mode (n2w 0) ->
w2n br+176<=w2n sp -> hi<=dimword 64 -> witness_chain (memory s) (w2n sp) hi root (BranchFrame slot::fs) ->
evaluate(branch_updates,s)=(None,t) -> forall a,w2n a+8<=w2n hp ->outside_allocation br 176 a ->memory t a=memory s a.
Proof.
intros M P O Top Idx Br Rv Md Room Cap Chain E.
assert (Valid:slot<16) by exact (proj1 (proj1 (proj2 (proj2 (proj2 Chain))))).
destruct (seq_done _ _ _ _ E) as (u & Child & Tail);destruct (seq_done _ _ _ _ Tail) as (v & Occ & Cursor).
destruct (stored_word s u child_address (Var Local (strlit "result")) _ _ (child_address_eval s br slot Br Idx) Rv Child) as (_ & _ & Other).
destruct (store_keeps_bindings _ _ _ _ Child) as (L & G).
assert (High:unchanged_above s u (w2n sp)).
{ intros a Bound;apply Other;intros ->;rewrite frame_slot_offset in Bound by (pose proof (w2n_lt sp);lia);lia. }
assert (Cu:witness_chain (memory u) (w2n sp) hi root (BranchFrame slot::fs)).
{ apply (witness_chain_protected _ (memory s) _ (w2n sp));try assumption;try lia;intros a [B _];apply High,B. }
assert (Tu:has_word u top_key root) by (unfold has_word;rewrite L;exact Top).
pose proof (occupancy_old_heap u v root (w2n sp) hi _ fs _ Tu Cap Cu Occ) as Middle.
destruct (update_occupancy u v root (w2n sp) hi _ fs _ Tu Cap Cu Occ) as (Lv & Gv & Cv).
assert (Keep:forall key w,has_word s key w -> has_word v key w) by (intros key w V;unfold has_word;rewrite Lv,L;exact V).
assert(Space:w2n hp<=w2n sp) by(destruct O as (_ & H & Fp & SP & _);lia).
assert(End:forall a,w2n a+8<=w2n hp ->outside_allocation br 176 a ->memory t a=memory v a).
{ destruct(N.ltb_spec slot 15) as [Small|Last].
- intros a Fit _;apply(advance_cursor_heap v t root (w2n sp) hi slot fs Small (Keep _ _ Top) (Keep _ _ Idx) Cap Cv Cursor);lia.
- assert(slot=15) by lia;subst slot;apply(last_cursor_heap v t hp fp sp hi br root fs);try assumption;try(apply Keep;assumption).
+ eapply mapped_preserved;[exact Occ|eapply mapped_preserved;[exact Child|exact M]].
+ unfold arena_pointers;rewrite Gv,G;exact P. }
intros a Fit Out;rewrite End by assumption;rewrite Middle by lia;apply Other;intros ->;destruct Out as [Lo|Hi];rewrite frame_slot_offset in * by(pose proof(w2n_lt sp);lia);lia.
Qed.
Lemma resume_branch_heap {F} (s t:state 64 F) hp fp sp hi br root rv slot fs :
mapped s -> arena_pointers s hp fp sp -> ordered_arenas hp fp sp ->
has_word s top_key root -> has_word s (strlit "result") rv -> has_word s empty_mode (n2w 0) ->
memory s (root+n2w 16)%w=Word br -> w2n br+176<=w2n sp -> hi<=dimword 64 ->
witness_chain (memory s) (w2n sp) hi root (BranchFrame slot::fs) ->
evaluate(resume_branch,s)=(None,t) -> forall a,w2n a+8<=w2n hp ->outside_allocation br 176 a ->memory t a=memory s a.
Proof.
intros M P O Top Rv Mode Payload Room Cap Chain E.
destruct (normal_decl _ _ _ _ _ _ E) as (b & u & Loaded & B & ->).
rewrite (frame_load_value _ _ _ _ _ Top Payload Loaded) in B.
set (start:=set_var (strlit "br") (ValWord br) s) in B.
destruct (normal_decl _ _ _ _ _ _ B) as (i & v & Read & Updates & ->).
assert (T:has_word start top_key root) by (unfold start,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Top).
pose proof (proj2 (proj2 (proj1 (proj2 (proj2 (proj2 Chain)))))) as Cursor.
rewrite (frame_load_value start root 32 _ _ T Cursor Read) in Updates.
set (entry:=set_var (strlit "i") (ValWord(n2w slot)) start) in Updates.
assert (Words:has_word entry top_key root /\ has_word entry (strlit "i") (n2w slot) /\
has_word entry branch_node_key br /\ has_word entry (strlit "result") rv /\ has_word entry empty_mode (n2w 0)).
{ unfold entry,start,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;repeat split;assumption || reflexivity. }
destruct Words as (T' & I & Br & R & Md).

exact(branch_updates_heap entry v hp fp sp hi br root rv slot fs M P O T' I Br R Md Room Cap Chain Updates).
Qed.

Theorem branch_iteration_heap {F} (s t:state 64 F) hp fp sp hi br root rv slot fs :
mapped s -> arena_pointers s hp fp sp -> ordered_arenas hp fp sp ->
has_word s top_key root -> has_word s (strlit "result") rv -> has_word s empty_mode (n2w 0) ->
memory s (root+n2w 16)%w=Word br -> w2n br+176<=w2n sp -> w2n rv+32<=w2n sp -> hi<=dimword 64 ->
witness_chain (memory s) (w2n sp) hi root (BranchFrame slot::fs) ->
evaluate(snd witness_loop,s)=(None,t) -> forall a,w2n a+8<=w2n hp ->a<>(rv+n2w 24)%w ->outside_allocation br 176 a ->memory t a=memory s a.
Proof.
intros M Ptr O Top R Md Br Room Safe Cap Chain E.
rewrite (enter_resume s root Md Top (proj1 Chain)) in E.
destruct (normal_decl _ _ _ _ _ _ E) as (hash & u & Read & Body & ->).
set (start:=set_var (strlit "hash") hash s) in Body.
destruct (seq_done _ _ _ _ Body) as (z & Update & Dispatch).
assert (Local:forall key w,key<>strlit "hash" -> has_word s key w -> has_word start key w).
{ intros key w D V;unfold start,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct (decide _);congruence. }
destruct (hash_store_effect start z rv sp (Local (strlit "result") rv ltac:(discriminate) R) Safe Update) as (G & L & Above).
assert (Copy:forall i,i<88 -> memory z (root+n2w i)%w=memory s (root+n2w i)%w).
{ intros i I;apply Above;destruct Chain as (_ & Low & High & _);rewrite frame_slot_offset by lia;lia. }
assert (Words:forall key w,key<>strlit "hash" -> has_word s key w -> has_word z key w)
by (intros key w D V;unfold has_word;rewrite L;apply Local;assumption).
assert (Tz:has_word z top_key root) by (apply Words;[discriminate|exact Top]).
assert (K:memory z (root+n2w 8)%w=Word(n2w 2)).
{ rewrite Copy by lia;exact (proj1 (proj2 (proj1 (proj2 (proj2 (proj2 Chain)))))). }
pose proof (branch_kind_dispatch z u root _ _ Tz K Dispatch) as Run.
assert (Cz:witness_chain (memory z) (w2n sp) hi root (BranchFrame slot::fs)).
{ apply (witness_chain_protected _ (memory s) _ (w2n sp));try assumption;try lia.
intros a [Low _];exact (Above a Low). }
assert (Pz:arena_pointers z hp fp sp) by (unfold arena_pointers;rewrite G;exact Ptr).

pose proof (resume_branch_heap z u hp fp sp hi br root rv slot fs (mapped_preserved _ _ _ _ Update M)
Pz O Tz (Words (strlit "result") rv ltac:(discriminate) R) (Words empty_mode (n2w 0) ltac:(discriminate) Md)
ltac:(rewrite Copy by lia;exact Br) Room Cap Cz Run) as Resume.
intros a Fit Away Out;change(memory u a=memory s a);rewrite Resume by assumption;exact(hash_store_only start z rv (Local (strlit "result") rv ltac:(discriminate) R) Update a Away).
Qed.
End Qz39c.

Module Qz39d.
Import lemmas.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Qzf Qzb Qz1e Qzaf Qz9b Qzb0 Qzcd Qzd2 Qzc7 Qzc6 Qzc8 Qzda Qzdb.
Open Scope N_scope.
Local Opaque guest_table evaluate.

Import asm.
Import Qzd Qzdc Qzc4 Qz96 Qz9d Qz9c Qzd1 Qzdd Qzae.
Import Ast.
Import Parameters.
Import Qz99 Qze2 Qze1 Qzb8 Qze0.
Import Qze3 Qzb3 Qzb2 Qzac Qz8a Qz22 Qzb1 Qzdf Qzc2 Qz8e Qzb4.
Import Qz387 Qz388 Qze4 Qz389.
Import Qz38b Qzea Qz38c.
Import Qz38d Qz38f Qz390.
Import Qz391 Qz392 Qz396 Qz397 Qz399 Qz39c Qzd0.
Definition return_alias {F} (s:state 64 F) a :=
has_word s empty_mode (n2w 0) /\ exists root child,has_word s top_key root /\ root<>n2w 0 /\
has_word s(strlit "result")child /\ (a=(child+n2w 24)%w \/
(exists br,memory s(root+n2w 8)%w=Word(n2w 2) /\ memory s(root+n2w 16)%w=Word br /\
w2n br<=w2n a<w2n br+176)).
Definition heap_mark {F} (s:state 64 F) hp:=FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp).
Lemma body_heap_frame {F} (s t:state 64 F) hp fp sp root fs mode :
witness_configuration s hp fp sp root fs mode ->evaluate(snd witness_loop,s)=(None,t) ->
(exists next,heap_mark t next /\ w2n hp<=w2n next) /\
forall a,w2n a+8<=w2n hp -> ~return_alias s a -> memory t a=memory s a.
Proof.
intros C Run;pose proof C as (M & P & O & Top & Md & Ch & Own & Mode).
assert(Cap:scratchEnd<=dimword 64) by(vm_compute;discriminate).
assert(Space:w2n hp<=w2n sp) by(destruct O as (_ & A & B & D & _);lia).
destruct Mode as [(-> & Nonempty)|[(-> & child & Res & Room)| ->]].
- destruct fs as [|f fs];[contradiction|].
destruct(resolve_iteration_decreases s t hp fp sp scratchEnd root f fs 0 M P O Top Md Cap Ch Run)
as (next & m & Rise & Pt & _).
split;[exists next;exact(conj(proj1 Pt)Rise)|intros a Fit _;apply(proj1(resolve_iteration_heap s t hp fp sp root f fs C Run)),Fit].
- destruct fs as [|f fs].
+ change(root=n2w 0) in Ch;subst root;rewrite(empty_witness_body s Md Top) in Run.
destruct(assignment_state _ _ _ _ Run) as (w & _ & ->);split;[exists hp;split;[exact(proj1 P)|lia]|intros;reflexivity].
+ assert(NZ:=proj1 Ch).
assert(Away:forall a,~return_alias s a ->a<>(child+n2w 24)%w).
{ intros a Clean Eq;apply Clean;split;[exact Md|exists root,child;auto]. }
destruct f as [|slot].
* destruct(extension_iteration_decreases s t hp fp sp scratchEnd root child fs 0 M P O Top Res Md ltac:(lia) Cap Ch Run)
as (prev & _ & _ & _ & Pt & _ & Size & _).
split;[eexists;split;[exact(proj1 Pt)|lia]|intros a Fit Clean].
exact(extension_iteration_heap s t hp fp sp scratchEnd root child fs M P O Top Res Md ltac:(lia) Cap Ch Run a Fit (Away a Clean)).
* destruct(proj1 Own) as (br & Field & Limit).
destruct(branch_iteration_decreases s t hp fp sp scratchEnd br root child slot fs 0 M P O Top Res Md Field ltac:(lia) ltac:(lia) Cap Ch Run)
as (next & frames & m & _ & _ & Pt & _).
split;[exists hp;split;[exact(proj1 Pt)|lia]|intros a Fit Clean].
apply(branch_iteration_heap s t hp fp sp scratchEnd br root child slot fs M P O Top Res Md Field ltac:(lia) ltac:(lia) Cap Ch Run a Fit (Away a Clean)).
destruct(N.lt_ge_cases (w2n a)(w2n br)) as [L|L];[left;exact L|right].
destruct(N.le_gt_cases (w2n br+176)(w2n a)) as [G|G];[exact G|exfalso;apply Clean].
split;[exact Md|exists root,child;repeat split;try assumption;right;exists br].
destruct Ch as (_ & _ & _ & (_ & K & _) & _);repeat split;assumption || lia.
- destruct(decode_iteration_decreases s t hp fp sp root fs M P O Top Md Ch Own Run) as (next & sp' & top & frames & m & Rise & Pt & _).
split;[exists next;exact(conj(proj1 Pt)Rise)|intros a Fit _;apply(push_iteration_old_heap s t hp fp sp root fs C Run),Fit].
Qed.
End Qz39d.

Module Qz39e.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzf Qzd Qz1e Qzaf Qzc0 Qzbc Qzc1 Qzc6 Qz99 Qzb0 Qzb.
Open Scope N_scope.
Import Qzc7 Qza1 Qza2 Qzae.
Local Opaque guest_table evaluate.

Import Qzc8 Qzb7 Qz93 Qzcc Qzc3 Qzac Qzb2 Qz96 Qz88 Qz8a Qz94.

Import Qzcd Qzce Qz9b Qzd1.
Import Qzb6 Qzb5 Qzbf Qzd2 Qzd3 Qz8e Qza8 Qz22 Qz8b.
Import asm.
Import lemmas.
Import Qzd6 Qz9b Qzd1.
Import Parameters.
Import Qzd7 Qzd2.
Import Qzdb Qzd9 Qzdd Qz9a Qzb4 Qze0 Qzcb.
Import Qze1 Qze2 Qzdc Qzde.
Definition fresh_decode {F} (t:state 64 F) out (floor:word 64) :=
(forall child,out=panSem.RStruct[ValWord(n2w 0);ValWord child] -> child=n2w 0 \/ w2n floor<=w2n child) /\
(forall q,out=built_record q ->memory t(q+n2w 8)%w=Word(n2w 2) ->
exists br,memory t(q+n2w 16)%w=Word br /\ w2n floor<=w2n br).
Lemma fresh_decode_transport {F} (s t:state 64 F) out lo hi:
memory t=memory s ->w2n lo<=w2n hi ->fresh_decode s out hi ->fresh_decode t out lo.
Proof.
intros Mem Le [Child Br];split.
- intros ptr V;destruct(Child ptr V);auto;right;lia.
- intros q V Tag;rewrite Mem in Tag;destruct(Br q V Tag) as (b & P & H);exists b;rewrite Mem;split;[exact P|lia].
Qed.
Lemma branch_record_payload {F} (s t:state 64 F) hp fp sp br arr p n out :
code s=guest_table -> arena_pointers s hp fp sp -> ordered_arenas hp fp sp ->
w2n br+176<=w2n hp -> has_word s (strlit "br") br -> has_word s (strlit "arr") arr ->
has_word s (strlit "p") p -> has_word s (strlit "n") n ->
evaluate(scratch_site (strlit "rec2"),s)=(Some(panSem.Return out),t) ->
fresh_decode t out br.
Proof.
intros C Ptr O Room B A P Narg E.
assert (Ready:forall (z u:state 64 F) q,let entry:=set_var (strlit "rec2") (ValWord q) (set_locals (locals s) z) in
w2n q+88<=dimword 64 -> evaluate(frame_init (strlit "rec2"),entry)=(Some(panSem.Return out),u) ->
out=built_record q /\ memory u (q+n2w 16)%w=Word br /\ (forall a,outside_allocation q 88 a -> memory u a=memory entry a)).
{ intros z u q entry Fit Run.
assert (Args:has_word entry (strlit "rec2") q /\ has_word entry (strlit "br") br /\ has_word entry (strlit "arr") arr /\ has_word entry (strlit "p") p /\ has_word entry (strlit "n") n).
{ unfold has_word,entry;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;repeat split;assumption || reflexivity. }
destruct Args as (Q & Br & Arr & Src & Len).
destruct (initialized_branch_record entry u q br arr p n out Q Br Arr Src Len Fit Run) as (Val & _ & _ & High).
split;[exact Val|split;[exact (initialized_branch_pointer entry u q br arr p n out Q Br Arr Src Len Run)|exact High]]. }
destruct (scratch_record_footprint (strlit "rec2") s t hp fp sp out (fun u q=>memory u (q+n2w 16)%w=Word br) C Ptr O Ready E) as (q & u & Val & Mem & Node & High).
split;[intros child V;rewrite Val in V;discriminate|intros r V Kind;rewrite Val in V;injection V as <-;exists br;rewrite Mem;split;[exact Node|lia]].
Qed.

Theorem branch_decode_fresh {F} (s t:state 64 F) hp fp sp arr p n out :
mapped s -> arena_pointers s hp fp sp -> ordered_arenas hp fp sp ->
has_word s (strlit "arr") arr -> has_word s (strlit "p") p -> has_word s (strlit "n") n ->
evaluate(snd alternatives,s)=(Some(panSem.Return out),t) ->
fresh_decode t out hp.
Proof.
intros M Ptr O A P Narg E.
destruct (returned_bind_state _ _ _ _ _ _ _ _ E) as (vs & pc & ls & rt & br & z & u & [= <-] & L & Run & Frame & ->).
assert (D:FLOOKUP guest_table (strlit "node_new_branch")=Some([],(function_body guestFn_node_new_branch,One))) by (vm_compute;reflexivity).
unfold lookup_code in L;rewrite (proj1 M),D in L;destruct (_ && _)%bool;[injection L as <- <- <-|discriminate L].
match type of Run with evaluate(_,?st)=_=>set (input:=st) in * end.
assert (Al:alignment.aligned 3 hp) by exact (proj1 (proj2 (proj2 (proj2 (proj2 (proj2 O)))))).
pose proof (branch_fresh input z hp _ (proj1 M) (proj1 Ptr) (proj1 (proj2 O)) Al Run) as Fresh.
destruct (fresh_node_arenas input z hp fp sp 176 _ Ptr O Fresh) as (Pt & Ot).
assert (Floor:w2n heap_limit<=w2n sp) by (change (w2n heap_limit) with scratchStart;destruct O as (_ & _ & Low & Order & _);lia).
destruct Fresh as (-> & Room & Limit & _ & Other).
match type of Frame with evaluate(_,?st)=_=>set (entry:=st) in * end.
assert (Fields:has_word entry (strlit "br") hp /\ has_word entry (strlit "arr") arr /\ has_word entry (strlit "p") p /\ has_word entry (strlit "n") n).
{ unfold entry,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;repeat split;assumption || reflexivity. }
destruct Fields as (B & Arr & Src & Len).
assert (C:code entry=guest_table) by exact (eq_trans (evaluate_code_invariant _ _ _ _ Run) (proj1 M)).
exact(branch_record_payload entry u _ fp sp hp arr p n out C Pt Ot Room B Arr Src Len Frame).
Qed.


Theorem pair_decode_fresh {F} (s t:state 64 F) hp fp sp arr p n out:
mapped s ->arena_pointers s hp fp sp ->ordered_arenas hp fp sp ->
has_word s(strlit "arr")arr ->has_word s(strlit "p")p ->has_word s(strlit "n")n ->
evaluate(fst alternatives,s)=(Some(panSem.Return out),t) -> fresh_decode t out hp.
Proof.
intros M P O Arr Src Narg Run.
destruct(decode_pair_prefix s t hp fp sp arr p n out M P O Arr Src Narg Run)
as (u & final & next & path & len & flag & Mu & Pu & Ou & Rise & High & Au & Nu & Size & Cn & G & Mem & Finish).
apply(fresh_decode_transport final t out hp next Mem Rise).
destruct(pair_arms u final out Finish) as [Leaf|Ext].
- destruct(decode_leaf_node u final next fp sp path len flag p n out Mu Pu Ou Cn Nu Size Leaf) as (Val & _).
split;[intros c Eq;rewrite Val in Eq;injection Eq as <-;right;lia|intros q Eq;rewrite Val in Eq;discriminate].
- destruct(extension_record_owner u final next fp sp (n2w 0) [] arr p n path len (ValWord flag) out (proj1 Mu) Pu Ou eq_refl I Au Nu Size Cn Ext)
as ((q & Val & _ & _ & _ & _ & _ & Fields & _) & _).
split;[intros c Eq;rewrite Val in Eq;discriminate|intros r Eq Tag;rewrite Val in Eq;injection Eq as <-].
change(memory final(q+n2w 8)%w=Word(n2w 1)) in Fields;rewrite Fields in Tag;discriminate.
Qed.
Theorem list_decode_fresh {F} (s t:state 64 F) hp fp sp p n out:
mapped s ->arena_pointers s hp fp sp ->ordered_arenas hp fp sp ->
has_word s(strlit "p")p ->has_word s(strlit "n")n ->
evaluate(list_site,s)=(Some(panSem.Return out),t) ->fresh_decode t out hp.
Proof.
intros M P O Src Narg Run.
destruct(decode_list_dispatch s t hp fp sp out M P O Run) as (count & entry & final & Frame & Me & Arr & Local & G & Mem & Paths).
assert(Pe:has_word entry(strlit "p")p) by(unfold has_word;rewrite Local by discriminate;exact Src).
assert(Ne:has_word entry(strlit "n")n) by(unfold has_word;rewrite Local by discriminate;exact Narg).
destruct Paths as [(-> & Pair)|(-> & Branch)];destruct Frame as (Size & Alloc & Ord & _).
- change(w2n hp+32<=w2n(heap_next hp(n2w 32))) in Size.
apply(fresh_decode_transport final t out hp (heap_next hp(n2w 32)) Mem ltac:(lia));exact(pair_decode_fresh entry final _ fp sp hp p n out Me Alloc Ord Arr Pe Ne Pair).
- change(w2n hp+272<=w2n(heap_next hp(n2w 272))) in Size.
apply(fresh_decode_transport final t out hp (heap_next hp(n2w 272)) Mem ltac:(lia));exact(branch_decode_fresh entry final _ fp sp hp p n out Me Alloc Ord Arr Pe Ne Branch).
Qed.
End Qz39e.

Module Qz39f.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Qzf Qzb Qz1e Qzaf Qz9b Qzb0 Qzcd Qzd2 Qzc7 Qzc6 Qzc8 Qzda Qzdb.
Open Scope N_scope.
Local Opaque guest_table evaluate.

Import asm.
Import Qzd Qzdc Qzc4 Qz96 Qz9d Qz9c Qzd1 Qzdd Qzae.
Import Ast.
Import Parameters.
Import Qz99 Qze2 Qze1 Qzb8 Qze0.
Import Qz39e Qze3.
Theorem decode_step_fresh {F} (s t:state 64 F) hp fp sp p n out :
mapped s -> arena_pointers s hp fp sp -> ordered_arenas hp fp sp ->
has_word s (strlit "p") p -> has_word s (strlit "n") n ->
evaluate(function_body guestFn__decode_step,s)=(Some(panSem.Return out),t) ->
fresh_decode t out hp.
Proof.
intros M Ptr O P Narg E;unfold function_body in E;cbn [guestFn__decode_step body] in E.
destruct (returned_decl _ _ _ _ _ _ _ E) as (it0 & u & It & R1 & ->).
destruct (returned_decl _ _ _ _ _ _ _ R1) as (e0 & v & Ev & R2 & ->).
match type of R2 with evaluate(_,?st)=_=>set (entry:=st) in * end.
destruct (after_caught_rlp _ _ _ _ entry v _ (proj1 M) R2) as (args & block & ls & rt & val & z & Args & L & Run & Tail).
assert (Fr:framed s (set_locals ls (dec_clock entry)) hp fp sp) by
(split;[exact M|split;[exact O|split;[exact Ptr|split;repeat split;intros;reflexivity]]]).
destruct (full_framed _ _ _ _ L _ _ _ _ _ _ _ Fr Run) as (Mz & Oz & Pz & Low & High).
match type of Tail with evaluate(_,?st)=_=>set (body_entry:=st) in * end.
destruct (before_list _ _ body_entry v out (proj1 Mz) Tail) as [(Val & ->)|List].
- split;[intros c Eq;rewrite Val in Eq;injection Eq as <-;auto|intros q Eq;rewrite Val in Eq;discriminate].
- assert (Src:has_word body_entry (strlit "p") p /\ has_word body_entry (strlit "n") n).
{ unfold body_entry,entry,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto. }
exact(list_decode_fresh body_entry v hp fp sp p n out Mz Pz Oz (proj1 Src) (proj2 Src) List).
Qed.

Corollary decode_call_fresh {F} args pc ls rt (s t:state 64 F) hp fp sp out :
lookup_code guest_table (strlit "_decode_step") args=Some(pc,(ls,rt)) ->
mapped s -> arena_pointers s hp fp sp -> ordered_arenas hp fp sp ->
evaluate(pc,set_locals ls s)=(Some(panSem.Return out),t) ->
fresh_decode t out hp.
Proof.
assert (D:FLOOKUP guest_table (strlit "_decode_step")=Some ([(strlit "db",One);(strlit "p",One);(strlit "n",One)],(function_body guestFn__decode_step,Comb [One;One]))) by (vm_compute;reflexivity).
intros L M P O E;unfold lookup_code in L;rewrite D in L;destruct (_ && _)%bool eqn:B;[injection L as <- <- <-|discriminate L].
apply Bool.andb_true_iff in B as [_ R];apply bool_decide_spec in R.
inversion R as [|? db ? rest DB R1];subst;clear R.
inversion R1 as [|? p ? rem Pshape R2];subst;clear R1.
inversion R2 as [|? n ? tail Nshape R3];subst;clear R2.
inversion R3;subst;clear R3.
destruct p as [[p]| | ],n as [[n]| | ];try discriminate Pshape;try discriminate Nshape.
eapply (decode_step_fresh _ _ hp fp sp p n out) in E;[exact E|exact M|exact P|exact O| |].
all: match goal with |- has_word _ ?key ?w => change (FLOOKUP (FEMPTY |+ (strlit "db",db) |+ (strlit "p",ValWord p) |+ (strlit "n",ValWord n)) key=Some(ValWord w)) end;rewrite !FLOOKUP_UPDATE;reflexivity.
Qed.

Import Qze4 Qz38c Qzb2 Qzac Qzea Qz8a Qzb3 Qzb1.
Theorem decode_iteration_origin {F} (s t:state 64 F) hp fp sp root fs:
witness_configuration s hp fp sp root fs 1 ->evaluate(snd witness_loop,s)=(None,t) ->
(has_word t empty_mode (n2w 0) /\ has_word t top_key root /\
exists child,has_word t(strlit "result")child /\ (child=n2w 0 \/ w2n hp<=w2n child)) \/
(exists q,has_word t top_key q /\ has_word t empty_mode (n2w 2) /\ memory t q=Word root /\
w2n q+88<=w2n sp /\ (memory t(q+n2w 8)%w=Word(n2w 2) ->
exists br,memory t(q+n2w 16)%w=Word br /\ w2n hp<=w2n br)).
Proof.
intros (M & Ptr & O & Top & Mode & Chain & Owners & _) E;rewrite(enter_decode s Mode) in E.
destruct (normal_bind _ _ _ _ _ _ _ E) as (args & pc & ls & rt & val & z & u & Args & L & Run & Tail & ->).
rewrite (proj1 M) in L.
destruct (decode_step_call _ _ _ _ (dec_clock s) z hp fp sp root fs val L M Ptr O Chain Owners Run) as (next & Rise & Post).
destruct(decode_call_fresh _ _ _ _ (dec_clock s) z hp fp sp val L M Ptr O Run) as [ChildOrigin BranchOrigin].
set (entry:=set_var (strlit "d") val (set_locals (locals s) z)) in *.
assert (D:FLOOKUP (locals entry) (strlit "d")=Some val) by (unfold entry;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert (T:has_word entry top_key root) by (unfold entry,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Top).

assert(Child:forall child,val=panSem.RStruct[ValWord(n2w 0);ValWord child] ->
has_word (leave_local s u (strlit "d")) empty_mode(n2w 0) /\ has_word (leave_local s u (strlit "d")) top_key root /\
exists c,has_word (leave_local s u (strlit "d"))(strlit "result")c /\ (c=n2w 0 \/ w2n hp<=w2n c)).
{ intros child V;rewrite V in D;rewrite(child_decode_tail entry u child D Tail).
split;[apply leave_word;[discriminate|unfold has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity]|].
split;[apply leave_word;[discriminate|unfold has_word,top_key;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact T]|].
exists child;split;[apply leave_word;[discriminate|unfold has_word,empty_mode;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity]|exact(ChildOrigin child V)]. }
destruct Post as [(V & _)|[(child & V & _)|(f & (q & V & NZ & Floor & Room & Pt & Ot & Fields & Ch) & Own)]].
- left;exact(Child _ V).
- left;exact(Child _ V).
- rewrite V in D;pose proof(record_decode_tail entry u q D Tail) as Install.
destruct(install_write_address entry u (ValWord(n2w 1)) q root D T Install) as (Stored & Keep).
assert(Lim:w2n sp<=scratchEnd) by(destruct O as (_ & _ & _ & _ & B & _);exact B).
destruct(install_witness_state entry u (ValWord(n2w 1)) q root (w2n fp) (w2n sp) scratchEnd fs f D T NZ Floor Room Lim ltac:(vm_compute;discriminate) Fields Ch Install) as (_ & Top' & Mode' & _).
right;exists q;split;[apply leave_word;[discriminate|exact Top']|split;[apply leave_word;[discriminate|exact Mode']|split;[exact Stored|split;[exact Room|]]]].
assert(Away:forall i,0<i<88 ->(q+n2w i)%w<>q) by(intros i B Eq;apply(f_equal w2n) in Eq;rewrite frame_slot_offset in Eq by(pose proof(w2n_lt sp);lia);lia).
intros K;change(memory u(q+n2w 8)%w=Word(n2w 2)) in K;rewrite Keep in K by(apply Away;lia).
destruct(BranchOrigin q V K) as (br & Loc & Lo);exists br;split;[change(memory u(q+n2w 16)%w=Word br);rewrite Keep by(apply Away;lia);exact Loc|exact Lo].
Qed.
End Qz39f.
