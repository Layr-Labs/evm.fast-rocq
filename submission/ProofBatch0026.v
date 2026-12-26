From Candidate Require Import ProofBatch0025 ProofBatch0000 ProofBatch0006 ProofBatch0003 ProofBatch0004 ProofBatch0023 ProofBatch0001 ProofBatch0007 ProofBatch0002 ProofBatch0012 ProofBatch0010 ProofBatch0013 ProofBatch0008 ProofBatch0005 ProofBatch0009 ProofBatch0018 ProofBatch0024 ProofBatch0019 ProofBatch0021 ProofBatch0011 ProofBatch0022 ProofBatch0014.
From Galette Require Base Classical.
From Galette.HOL.src.n_bit Require words alignment.
From Galette.HOL.src.n_bit.words Require lemmas.
From Galette.HOL.src.finite_maps Require finite_map alist.
From Galette.HOL.src.string Require string.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.cakeml.pancake Require panLang.
From Galette.cakeml.pancake.semantics Require panSem panProps.
From Galette.cakeml.compiler.encoders.asm Require asm.
From Galette.cakeml.compiler.backend Require wordLang.
From Galette.cakeml.semantics Require ast.
From InitE.Guest Require Ast.
From Galette.HOL.src.list.src.list Require extra.
From InitE.InitE Require SourceSemantics Parameters.
From Galette.cakeml.semantics.ffi Require ffi.
From Galette.HOL.src.list.src Require list.

Module Qz340.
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
Import Qz33d Qz33e Qz3 Qz1 Qz13 Qzdd Qz60 Qz5 Qz80 Qz2fe.
Open Scope N_scope.

Import Qz33f Qz1b Qz3c.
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
rewrite evaluate_eqn in Branch;cbn [reduce_remainder evaluate_body eval Qz2fe.local_arg] in Branch;rewrite Zr,Zb in Branch.
cbn [ValWord word_cmp] in Branch.
rewrite word_lo_w2n in Branch;change(w2n(n2w 192:word 64)) with 192 in Branch.
rewrite w2n_n2w,N.mod_small in Branch by exact Fit.
destruct (v<?192) eqn:Less;try rewrite Less in Step.
- change(evaluate(panLang.Skip,z)=(None,t)) in Branch;rewrite evaluate_eqn in Branch;cbn [evaluate_body] in Branch;injection Branch as <-.
exists jw,q,(n2w v);repeat split;try (unfold z,u;slots);try exact J.
rewrite w2n_n2w,N.mod_small by exact Fit;exact Step.
- destruct(seq_done _ _ _ _ Branch) as (y & Sub & Write).
destruct(assignment_state _ _ _ _ Sub) as (rv & V & ->).
cbn [eval Qz2fe.local_arg extra.OPT_MMAP] in V;rewrite Zr,Zb in V;injection V as <-.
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
End Qz340.

Module Qz341.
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
Import Qz33d Qz33e Qz3 Qz1 Qz13 Qzdd Qz60 Qz5 Qz80 Qz2fe.
Open Scope N_scope.

Import Qz33f Qz1b Qz3c.
Import Qz340 Qze6 Qz49.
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
End Qz341.

Module Qz342.
Import Base.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz191 Qz7e Qz338 Qz339 Qz33b Qz7f Qz5 Qz1 Qz17 Qz149.
Open Scope N_scope.

Import Qz341 Qz33e Qz33c Qz1 Qz3 Qz17 Qz90 Qz1a3.
Import extra.


Example udivmod_declaration:FLOOKUP guest_table(strlit "udivmod")=
Some([(strlit "a",One);(strlit "b",One)],(function_body guestFn_udivmod,Comb[One;One])).
Proof. vm_compute;reflexivity. Qed.
Local Opaque guest_table evaluate.
Import Qz51 Qz52.





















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
Import Qz2ff.
End Qz342.

Module Qz343.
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

Import Qz8d Qz7b Qzd6 Qzcf Qzce Qzc Qz10 Qz7d.
Import Qz49 Qz63 Qz58 Qz7f Qz4c.
Import Qz4d Qz64.
Import Qzd7 Qz8c.
Local Opaque evaluate.
Import Qz51 Qz11f Qz11d Qz11e Qza8.
Import Qz127 Qz43.
Import Qzfd Qzd4 Qzbc.
Import Qzd6.
Import Qz11 Qzb Qz129 Qz126 Qz90 Qzd2.

Import Qz13e.
Fixpoint selected_leaf idx p (plan:pre_plan p):option(mlstring*N):=
match plan with
|Last _=>None
|Arm i name tail rest=>if word_cmp Equal idx i then Some(name,5)
else option_map (fun '(f,n)=>(f,6+n)) (selected_leaf idx tail rest)
end.





Import Qzbd Qz14b.







Fixpoint route_max leaf fallback p (plan:pre_plan p):option N:=match plan with
|Last q=>fallback q
|Arm i name tail rest=>prefix_grade 5 (both_cost N.max (leaf name) (prefix_grade 1 (route_max leaf fallback tail rest)))
end.
End Qz343.

Module Qz344.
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

Import Qz5f Qzd2 Qz7d.
Import Qzd3.
Import Qz7e.



Import Qz33c Qz339 Qz33b Qz2fb Qz248 Qz334 Qz33a Qz300 Qz149 Qz191 Qzce Qzbe.
Definition payment_prefix:=before_mark checker_binding pre_pair.


Import Qz338.
Definition payment_prefix_cost:=2360.
Definition post_check_cost:=2590459777903.
Example prefix_price:normal_quote(normal_lookup scalar_table) payment_prefix=Some payment_prefix_cost.
Proof. vm_compute;reflexivity. Qed.




Definition wrapper_cost:=payment_prefix_cost + statement_steps bind_result + paid_check_cost + post_check_cost - 1.









Import Qz277 Qz276 Qz264 Qz263 Qz335 Qz13e.
Import Ast.








Local Opaque pre_body wrapper_cost modexp_table normal_lookup guest_table paid_dispatch_cost.






Import Qz2a2 Qz90 Qz25d Qz1 Qz2a1.



Import Qz342.







Import Qz152 Qze5 Qzd8 Qz19a Qzdb Qz7f MessageFields.
Import Classical.







Import Qz343.
End Qz344.

Module Qz345.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qz5 Qz3 Qz1 Qz7f Qzdb Qz51 Qz17 Qz339 Qz338 Qz8c Qz191 Qz33c Qza8 Qz126 Qz49 Qz7e Qz125.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Lemma loaded_address {F} (s:state 64 F) e addr v:
eval s e=Some(ValWord addr) ->eval s (panLang.Load One e)=Some v ->memaddrs s addr.
Proof.
intros A V;cbn [eval] in V;rewrite A in V;cbn [ValWord mem_load mem_load_f is_wf_shape] in V.
destruct(classical_dec _) as [D|];[exact D|discriminate].
Qed.




Import Qz344 Qz342 Qz152 Qz2ff.
End Qz345.

Module Qz346.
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
Import Qz323 Qz324 Qz1ad.
Import Qz325 Qz319.
Import Qz326 Qz1d.
Import Qz327 Qz58 Qzdb Qz345.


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
End Qz346.

Module Qz347.
Import Base Classical.
Import panLang.
Import panSem panProps.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import Qz2f9 Qz18a Qz10 Qzc Qz1 Qz5.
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
End Qz347.

Module Qz348.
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
Import Qz3 Qz5 Qz1 Qz49 Qz7f Qz63 Qze4 Qz8c Qz196 Qzd7 Qza8 Qz126 Qz131 Qzdb Qz90.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz197.
Import Qz48 Qz3e Qz150.
Import Qz198 Qz4d Qz4c Qzd8 Qz14e Qz58 Qz199 Qze5 Qz64.
Import Qz19a Qze2 Qz122.
Import MessageFields Qz4a Qz46 Qz3c.
Import alignment.
Import Qz258 Qz172.
Import Qz2a7 Qz2a8.
Import Qz17.
Import Qz5f Qz4b.
Import Parameters.
Import Qz1ad.
Import Qz2f6 Qz2f7 Qz2f8.

Import Qz347.
Inductive mark_source:=local_mark (key:mlstring)|record_mark (key:mlstring)(offset:N).
Definition mark_arg a:exp 64:=match a with local_mark k=>Var Local k |record_mark k off=>panLang.Load One(increment k(n2w off)) end.
Definition saved_mark {F} (s:state 64 F) a (w:word 64):=match a with
|local_mark k=>has_word s k w
|record_mark k off=>exists base,has_word s k base /\memory s(base+n2w off)%w=panSem.Word w end.
End Qz348.

Module Qz349.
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
Import Qz323 Qz324 Qz1ad.
Import Qz325 Qz319.
Import Qz326 Qz1d.
Import Qz346 Qz347 Qz348.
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
End Qz349.

Module Qz34a.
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
Import Qz326 Qz1d.
Import Qz346 Qz347 Qz348.
Import Qz349 Qz31f Qz323.
Local Opaque guestAst.


Local Opaque guest_table evaluate.
Section Pairs.
Context {F:Type} (start:state 64 F).
Let root:=Qz1d.entry_call.






End Pairs.
End Qz34a.

Module Qz34b.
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
Import Qz326 Qz1d.
Import Qz346 Qz347 Qz348.
Import Qz349 Qz31f Qz323.
Import Qz34a Qz2f7 Qzdb.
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
destruct(Qz58.addition_inputs s _ _ _ A) as (p & delta & P & D & Sum).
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
End Qz34b.

Module Qz34c.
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
Import Qz326 Qz1d.
Import Qz346 Qz347 Qz348.
Import Qz349 Qz31f Qz323.
Import Qz34b Qz196 Qz2e Qz3c Qzdb.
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
Qz7e.entry_call s f args b ls sh ->checked unseen b=true.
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
Let root:=Qz1d.entry_call.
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
reached Qz1d.entry_call start(release_call(strlit "scratch_release")(scratch_operand continuation_pair))s ->
pair_words continuation_pair s scratch frame ->
exists rec capture sh q,reached Qz1d.entry_call start(Dec second_key sh(rec_field 56)q)capture /\
clock s<=clock capture /\has_word capture(strlit "rec")rec /\gas_cell capture rec 48=panSem.Word scratch /\gas_cell capture rec 56=panSem.Word frame.
Proof.
intros C Site (M & Fm);destruct(reached_phase start _ s C Site) as (phase & Q & Ob);destruct phase;try discriminate Q.
destruct Ob as (rec & a & b & u & sh & q & At & K & X & Y & Time & Ma & Fb);unfold has_word in M,Fm,Ma,Fb.
change(FLOOKUP(locals s)first_key=Some(ValWord scratch)) in M;change(FLOOKUP(locals s)second_key=Some(ValWord frame)) in Fm.
rewrite M in Ma;injection Ma as <-;rewrite Fm in Fb;injection Fb as <-;exists rec,u,sh,q;auto 7.
Qed.
End Qz34c.

Module Qz34d.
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
Import Qz326 Qz1d.
Import Qz346 Qz347 Qz348.
Import Qz349 Qz31f Qz323.
Import Qz34b Qz2e Qz3c Qzdb.
Import Qz34c Qz196 Qz1a2.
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
Qz7e.entry_call s f args b ls sh ->checked_at(initial_phase f)b=true.
Proof.
intros C (vs & A & L & T);unfold lookup_code in L;rewrite C in L;destruct(FLOOKUP guest_table f) as [[ps [q rt]]|] eqn:D;[|discriminate L].
destruct(_ && _)%bool in L;[injection L as <- _ _|discriminate L].
exact(checked_table_member (functions guestAst) f ps q rt D finish_only_source).
Qed.
Local Opaque guest_table.
Section Reach.
Context {F:Type} (start:state 64 F).
Let root:=Qz1d.entry_call.
Definition observed phase(s:state 64 F):=match phase with
|unseen=>True
|finish_entry=>reached root start finish_body s
|record_bound=>exists entry rec,reached root start finish_body entry /\memory s=memory entry /\clock s=clock entry /\FLOOKUP(globals entry)(strlit "cur_cont")=Some(ValWord rec) /\has_word s(strlit "rec")rec end.
Lemma callee_observation (s:state 64 F) f args b ls sh:code s=guest_table ->Qz7e.entry_call s f args b ls sh ->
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
code start=guest_table ->reached Qz1d.entry_call start (Dec second_key sh(rec_field 56)q)capture ->
has_word capture(strlit "rec")rec ->exists entry,reached Qz1d.entry_call start finish_body entry /\
clock capture=clock entry /\FLOOKUP(globals entry)(strlit "cur_cont")=Some(ValWord rec) /\memory capture=memory entry.
Proof.
intros C At K;destruct(reached_phase start _ _ C At) as (mode & Q & Obs);cbn [checked_at] in Q;apply andb_true_iff in Q as (OK & _).
destruct mode;try discriminate OK;destruct Obs as (entry & r & R & Mem & Time & Cur & W).
unfold has_word in W,K;rewrite K in W;injection W as <-;exists entry;auto.
Qed.
Theorem finish_entry_timed_pair {F} (start s:state 64 F) scratch frame:code start=guest_table ->
reached Qz1d.entry_call start(release_call(strlit "scratch_release")(scratch_operand continuation_pair))s ->
pair_words continuation_pair s scratch frame ->
exists entry rec,reached Qz1d.entry_call start finish_body entry /\clock s<=clock entry /\FLOOKUP(globals entry)(strlit "cur_cont")=Some(ValWord rec) /\
gas_cell entry rec 48=panSem.Word scratch /\gas_cell entry rec 56=panSem.Word frame.
Proof.
intros C Site Values;destruct(continuation_pair_timed_snapshot _ _ _ _ C Site Values) as (rec & cap & sh & q & At & Before & K & X & Y).
destruct(finish_entry_at_read _ _ _ _ _ C At K) as (entry & R & Time & Cur & Mem).
exists entry,rec;split;[exact R|split;[lia|split;[exact Cur|unfold gas_cell in *;rewrite <-Mem;auto]]].
Qed.
End Qz34d.

Module Qz34e.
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
Import Qz326 Qz1d.
Import Qz346 Qz347 Qz348.
Import Qz349 Qz31f Qz323.
Import Qz34b Qz2e Qz3c Qzdb.
Import Qz34c Qz196 Qz1a2.
Import Qz34d Qz7f.
Import Qz2f4.
Definition finish_header(p:prog 64):=match p with Dec k sh e _=>rec_decl k sh e|_=>false end.
Definition outside_finish f:=negb(bool_decide(f=strlit "finish_child")).
Definition outside_driver:=excludes_site finish_header outside_finish.
Definition driver_body:=function_body guestFn_run_frames.








Local Opaque guestAst.
End Qz34e.

Module Qz34f.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz7e Qz19d Qz2f4 Qz31f Qz320 Qz322 Qz2a3 Qz34e Qz1d Qz1a2 Qz51.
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
End Qz34f.

Module Qz350.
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
Import Qz2cb Qz125 Qz124 Qz7f Qzdb Qz5 Qz3 Qz1 Qz1c2 Qz90 Qzc Qz3c.
Import Qz2cc Qz2ca Qz1c5 Qz251 Qz2c9.
Import Qz150 Qz2b5 Qz152.
Import Qz64 Qz2cd Qz2cf.
Import Qz2d0.
Import Qz1c6 Qz2d1 Qz2d2 Qz2d3 Qz2c0 Qz7e Qz2c1.
Import Qz2a5 ProtectedGlobal Qz1c1 Qz2d5 Qz2d8 Qz2d4.
Import Qz2d9 Qz2da Qz2db Qz2ce.
Import Qz2e3 Qz2e4 Qz17 Qz2de Qz2a6 Qz2b2 Qz46.
Import Qz2e5 Qz2ef Qz2ed Qz2ee Qz2df Qz1bf Qz51 Qz50 Qz2f0.
Import Qz2f1 Qz2f3.
Local Opaque evaluate guest_table.
Definition root_credit {F}(s:state 64 F) ev rec bound:=current_chain s ev rec [] /\spendable s ev<=bound.
Lemma root_credit_frame {F}(s t:state 64 F) ev rec bound:
memory_globals t=memory_globals s ->root_credit s ev rec bound ->root_credit t ev rec bound.
Proof.
intros Eq (Ch & Gas);split;[exact(proj1(same_memory_chain _ _ _ _ _ Eq Ch))|].
pose proof(f_equal fst Eq) as Mem;change(memory t=memory s) in Mem;unfold spendable,cell_nat,gas_cell in *;rewrite Mem;exact Gas.
Qed.


Lemma root_handler_credit {F}(s t:state 64 F) ev rec err rv bound:
mapped s ->empty_word s ->root_credit s ev rec bound ->separated_records ev rec [] ->has_word s(strlit "err")err ->
evaluate(exception_fn,s)=(Some(panSem.Return rv),t) ->root_credit t ev rec bound.
Proof.
intros M Em (Ch & Gas) Place Err E.
destruct(handler_preserves_placed_chain s t ev rec [] err rv M Em Ch Place Err E) as(Ct & Paid).
split;[exact Ct|];change(spendable t ev+1+runnable_bit t ev rec+0+runnable_bit s ev rec<=spendable s ev+1+runnable_bit s ev rec+0) in Paid;lia.
Qed.
Lemma root_tail_credit {F}(s t:state 64 F) ev rec rv bound:
root_credit s ev rec bound ->separated_records ev rec [] ->
evaluate(startup_tail,s)=(Some(panSem.Return rv),t) ->root_credit t ev rec bound.
Proof.
intros(Ch & Gas) Place Run;split;[exact(proj1(startup_tail_preserves_chain _ _ _ _ _ _ Ch Place Run))|].
destruct(startup_tail_writes _ _ _ _ (proj1(proj2 Ch)) Run) as(_ & [Mem|(_ & Keep)]).
- unfold spendable,cell_nat,gas_cell;rewrite Mem;exact Gas.
- pose proof(proj1(placed_basic _ _ _ Place)) as Room;pose proof(proj1(proj2 Place)) as Gap.
unfold spendable,cell_nat,gas_cell;rewrite !Keep;[exact Gas| |];intros Eq;apply(f_equal w2n) in Eq;rewrite !frame_address in Eq by lia;lia.
Qed.
Definition prologue_exit(r:option(panSem.result 64)):=match r with Some(panSem.Return _)=>True|Some(Exception tag _)=>tag=strlit "EvmErr"|_=>False end.
Theorem frame_start_root_credit {F}(s t:state 64 F) ev rec ret bound:
mapped s ->empty_word s ->separated_records ev rec [] ->
(forall entry z r,state_frame entry=state_frame s ->prologue_exit r ->evaluate(prologue,entry)=(r,z) ->root_credit z ev rec bound) ->
evaluate(function_body guestFn_frame_start,s)=(Some(panSem.Return ret),t) ->root_credit t ev rec bound.
Proof.
intros M Em Geo Pro Run;destruct(frame_start_path _ _ _ (proj1 M) Run) as(en & z & before & last & Entry & C & Path & Tail & End).
apply(root_credit_frame last t _ _ _ End), (root_tail_credit before last _ _ ret _);try assumption.
destruct Path as[(value & Body & Eq)|(exn & handler & Body & Err & Eq & Hcode & Catch)].
- exact(root_credit_frame z before _ _ _ Eq (Pro en z (Some(panSem.Return value)) Entry Logic.I Body)).
- pose proof(Pro en z (Some(Exception(strlit "EvmErr")exn)) Entry eq_refl Body) as Credit.
destruct(caught_handler_body handler before exn Hcode Err Catch) as(err & ls & u & rv & _ & Local & Hand & Res).
set(st:=set_locals ls(dec_clock handler)) in Hand;assert(Hst:state_frame st=state_frame z) by exact Eq.
assert(Men:mapped en) by(split;[exact C|change(memaddrs(state_frame en)=InitE.InitE.SourceSemantics.ordinaryDomain);rewrite Entry;exact(proj2 M)]).
assert(Mz:mapped z) by exact(mapped_preserved _ _ _ _ Body Men).
assert(Mst:mapped st) by(split;[exact Hcode|change(memaddrs(state_frame st)=InitE.InitE.SourceSemantics.ordinaryDomain);rewrite Hst;exact(proj2 Mz)]).
assert(Een:empty_word en) by(change(empty_word(state_frame en));rewrite Entry;exact Em).
assert(Ez:empty_word z) by exact(global_word_after _ _ _ _ (strlit "evm_empty") Een Body).
assert(Est:empty_word st) by(change(empty_word(state_frame st));rewrite Hst;exact Ez).
apply(root_credit_frame u before _ _ _ (f_equal (@memory_globals F) Res)).
exact(root_handler_credit st u ev rec err rv bound Mst Est (root_credit_frame z st _ _ _ (f_equal (@memory_globals F) Hst) Credit) Geo Local Hand).
Qed.
End Qz350.

Module Qz351.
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
Import Qz323 Qz324 Qz1ad.
Import Qz325 Qz319.
Import Qz326 Qz1d.
Import Qz2f5.
Definition frame_ptr_key:=strlit "frame_mem_ptr".
Definition frame_changing_names:=map strlit ["attempt_l1";"attempt_l2";"attempt_l3";"attempt_l4";"attempt_l5";"attempt_l6";"attempt_l7";"charge_with_memory";"copy_from_buffer";"execute_block";"extend_memory";"finish_child";"frame_mem_alloc";"frame_mem_release";"frame_new";"frame_open";"generic_call";"generic_create";"main";"mem_init";"op_call";"op_callcode";"op_calldatacopy";"op_codecopy";"op_create";"op_create2";"op_delegatecall";"op_dispatch";"op_extcodecopy";"op_keccak";"op_log";"op_mcopy";"op_mload";"op_mstore";"op_mstore8";"op_return";"op_returndatacopy";"op_revert";"op_staticcall";"process_checked_system_transaction";"process_create_message";"process_general_purpose_requests";"process_message";"process_message_call";"process_transaction";"process_unchecked_system_transaction";"run_attempt";"run_frames";"start_child";"verify_stateless_new_payload"].
Definition leaves_frame_ptr f:=negb(existsb(fun k=>bool_decide(f=k))frame_changing_names).
Example closed_frame_ptr:forallb(entry_ok frame_ptr_key leaves_frame_ptr)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma unchanged_frame_pointer {F} p (s t:state 64 F) r:code s=guest_table ->
keeps_key frame_ptr_key leaves_frame_ptr p=true ->evaluate(p,s)=(r,t) ->
FLOOKUP(globals t)frame_ptr_key=FLOOKUP(globals s)frame_ptr_key.
Proof. intros C Q E;exact(run_keeps_key _ _ closed_frame_ptr (p,s) C Q r t E). Qed.
End Qz351.

Module Qz352.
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
Import Qz323 Qz324 Qz1ad.
Import Qz325 Qz319.
Import Qz326 Qz1d.
Import Qz2f5.
Import Qz351 Qz2ee.
Import Qz151.
Definition active_writers:=map strlit ["attempt_l1";"attempt_l2";"attempt_l3";"attempt_l4";"attempt_l5";"attempt_l6";"attempt_l7";"execute_block";"finish_child";"frame_open";"generic_call";"generic_create";"main";"op_call";"op_callcode";"op_create";"op_create2";"op_delegatecall";"op_dispatch";"op_staticcall";"process_checked_system_transaction";"process_create_message";"process_general_purpose_requests";"process_message";"process_message_call";"process_transaction";"process_unchecked_system_transaction";"run_attempt";"run_frames";"start_child";"verify_stateless_new_payload"].
Definition leaves_active f:=negb(existsb(fun k=>bool_decide(f=k))active_writers).
Example active_writer_table:forallb(entry_ok(strlit "ev")leaves_active)(functions guestAst)=true /\forallb(entry_ok(strlit "cur_cont")leaves_active)(functions guestAst)=true.
Proof. vm_compute;split;reflexivity. Qed.
Example finish_dispatch_check: keeps_key(strlit "ev")leaves_active finish_dispatch=true /\keeps_key(strlit "cur_cont")leaves_active finish_dispatch=true.
Proof. vm_compute;split;reflexivity. Qed.
Theorem finish_dispatch_globals {F} (s t:state 64 F) r:code s=guest_table ->evaluate(finish_dispatch,s)=(r,t) ->
FLOOKUP(globals t)(strlit "ev")=FLOOKUP(globals s)(strlit "ev") /\FLOOKUP(globals t)(strlit "cur_cont")=FLOOKUP(globals s)(strlit "cur_cont").
Proof.
intros C E;split;[exact(run_keeps_key _ _ (proj1 active_writer_table)(finish_dispatch,s) C (proj1 finish_dispatch_check) r t E)|exact(run_keeps_key _ _ (proj2 active_writer_table)(finish_dispatch,s) C (proj2 finish_dispatch_check) r t E)].
Qed.
End Qz352.

Module Qz353.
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
Import Qz3 Qz5 Qz1 Qz49 Qz7f Qz63 Qze4 Qz8c Qz196 Qzd7 Qza8 Qz126 Qz131 Qzdb Qz90.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz197.
Import Qz48 Qz3e Qz150.
Import Qz198 Qz4d Qz4c Qzd8 Qz14e Qz58 Qz199 Qze5 Qz64.
Import Qz19a Qze2 Qz122.
Import MessageFields Qz4a Qz46 Qz3c.
Import alignment.
Import Qz258 Qz172.
Import Qz2b4 Qz2a6.

Import Qz2b9 Qz51 Qz2b2 Qz17.
Import list.
Import Qz2ba Qz19b Qz191 Qz321 Qz1a3 Qz2f0 Qz7e.






Definition start_params:=List.map(fun k=>(strlit k,One))["cm";"kind";"child_mark";"child_mem_mark";"new_account_charged";"out_start";"out_size";"contract_address"].
Example start_decl:FLOOKUP guest_table(strlit "start_child")=Some(start_params,(function_body guestFn_start_child,One)).
Proof. vm_compute;reflexivity. Qed.
Lemma start_scalar_inputs {F} (s:state 64 F) vals pc ls rt:
code s=guest_table ->lookup_code(code s)(strlit "start_child")vals=Some(pc,(ls,rt)) ->
scalar_locals(set_locals ls(dec_clock s))resume_args.
Proof.
intros C L;unfold lookup_code in L;rewrite C,start_decl in L;destruct(_ && _)%bool eqn:Good in L;[injection L as <- <- <-|discriminate].
apply Bool.andb_true_iff in Good as (_ & Shapes);apply bool_decide_spec in Shapes.
cbv [start_params List.map] in Shapes.
repeat match goal with H:list.LIST_REL _ (_::_) _ |- _=>inversion H;clear H;subst end.
match goal with H:list.LIST_REL _ [] _ |- _=>inversion H;clear H;subst end.
repeat match goal with H: snd (_,One)=shape_of ?v |- _=>destruct(shaped_one v(eq_sym H)) as (? & ->);clear H end.
intros key Inside;cbn [resume_args List.map List.In] in Inside;repeat destruct Inside as [<-|Inside];try contradiction;eexists;reflexivity.
Qed.
End Qz353.

Module Qz354.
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
Import Qz326 Qz1d.
Import Qz346 Qz347 Qz348.
Import Qz349 Qz31f Qz323.
Import Qz34b Qz196 Qz2e Qz3c Qzdb.
Import Qzd7 Qze5 Qz353 Qz1a2.
Definition sk:=strlit "child_mark".
Definition fk:=strlit "child_mem_mark".
Inductive phase:=unseen|scratch_read|both_read.
Definition is_mark (k:mlstring) sh (f:mlstring) (args:list(exp 64)) key name:=match sh,args with One,[]=>bool_decide(k=key /\ f=name)|_,_=>false end.
Definition bind_phase phase k sh f args:=
if is_mark k sh f args sk(strlit "scratch_mark") then scratch_read else match phase with
|scratch_read=>if is_mark k sh f args fk(strlit "frame_mem_mark") then both_read else unseen
|both_read=>if bool_decide(k<>sk /\k<>fk) then both_read else unseen|unseen=>unseen end.
Definition admissible phase f (args:list(exp 64)):=if bool_decide(f=strlit "start_child") then match phase,args with
|both_read,[a;b;Var Local x;Var Local y;c;d;e;z]=>bool_decide(x=sk /\y=fk)|_,_=>false end else true.
Fixpoint checked phase(p:prog 64):=match p with
|Dec _ _ _ q|While _ q=>checked unseen q
|If _ a b=>checked unseen a &&checked unseen b
|Seq a b=>checked phase a &&checked unseen b
|DecCall k sh f args q=>admissible phase f args &&checked(bind_phase phase k sh f args)q
|panLang.Call(Some(_,Some(_,(_,q)))) f args=>admissible phase f args &&checked unseen q
|panLang.Call _ f args=>admissible phase f args
|_=>true end.
Definition check_entry(d:funname*(list(varname*shape)*(prog 64*shape))):=checked unseen(fst(snd(snd d))).
Example guest_start_pairs:forallb check_entry(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Local Opaque guestAst.
Lemma check_callee {F} (s:state 64 F) f args b ls sh:code s=guest_table ->
Qz7e.entry_call s f args b ls sh ->checked unseen b=true.
Proof.
intros C (vs & A & L & T);unfold lookup_code in L;rewrite C in L.
destruct(FLOOKUP guest_table f) as [[ps [q rt]]|] eqn:D;[|discriminate L];destruct(_ && _)%bool in L;[injection L as <- _ _|discriminate L].
change(FLOOKUP(FUPDATE_LIST FEMPTY(functions guestAst)) f=Some(ps,(q,rt))) in D.
rewrite FLOOKUP_FUPDATE_LIST in D;destruct(ALOOKUP _ _) as [value|] eqn:Found;[|discriminate D].
injection D as ->;apply ALOOKUP_In in Found;apply List.in_rev in Found;pose proof guest_start_pairs as Check.
apply forallb_forall with(x:=(f,(ps,(q,rt)))) in Check;[exact Check|exact Found].
Qed.
Local Opaque guest_table evaluate.
Definition mark_read_global name key:=FLOOKUP guest_table name=Some([],(panLang.Return(Var Global key),One)) .
Example scratch_decl:mark_read_global(strlit "scratch_mark")(strlit "scratch_ptr").
Proof. vm_compute;reflexivity. Qed.
Example frame_decl:mark_read_global(strlit "frame_mem_mark")(strlit "frame_mem_ptr").
Proof. vm_compute;reflexivity. Qed.
Lemma nullary_mark_read {F} (s t:state 64 F) name key pc ls sh ret:
code s=guest_table ->mark_read_global name key ->Qz7e.entry_call s name [] pc ls sh ->
evaluate(pc,set_locals ls(dec_clock s))=(Some(panSem.Return ret),t) ->
globals t=globals s /\FLOOKUP(globals s)key=Some ret.
Proof.
intros C D (vs & A & L & _) B;injection A as <-;unfold lookup_code in L;rewrite C,D in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate].
rewrite evaluate_eqn in B;cbn [evaluate_body eval lookup_kvar set_locals globals dec_clock set_clock] in B.
destruct(FLOOKUP(globals s)key) eqn:Ptr;[|discriminate];destruct(_<=?_) in B;[injection B as -> <-;auto|discriminate].
Qed.
Lemma mark_test k sh f args key name:is_mark k sh f args key name=true ->k=key /\sh=One /\f=name /\ args=[].
Proof. destruct sh,args;try discriminate;cbn [is_mark];intro H;apply bool_decide_spec in H;intuition. Qed.
Section Reach.
Context {F:Type} (start:state 64 F).
Let root:=Qz1d.entry_call.
Definition capture_point (s:state 64 F):=exists tail,reached root start(DecCall sk One(strlit "scratch_mark")[]tail)s.
Lemma mark_call_earlier (s t:state 64 F) f args b ls rt r:Qz7e.entry_call s f args b ls rt ->evaluate(b,set_locals ls(dec_clock s))=(r,t) ->clock t<clock s.
Proof. intros (_ & _ & _ & T) E;pose proof(evaluate_clock _ _ _ _ E) as L;change(clock t<=clock s-1) in L;lia. Qed.
Definition observed phase(s:state 64 F):=match phase with
|unseen=>True
|scratch_read=>exists old w,capture_point old /\clock s<clock old /\globals s=globals old /\FLOOKUP(globals old)(strlit "scratch_ptr")=Some(ValWord w) /\has_word s sk w
|both_read=>exists old w v,capture_point old /\clock s<clock old /\FLOOKUP(globals old)(strlit "scratch_ptr")=Some(ValWord w) /\FLOOKUP(globals old)(strlit "frame_mem_ptr")=Some(ValWord v) /\has_word s sk w /\has_word s fk v end.
Lemma binding_preserves mode k sh f args q (s mid:state 64 F) body ls rt val:
code s=guest_table ->reached root start(DecCall k sh f args q)s ->Qz7e.entry_call s f args body ls rt ->
evaluate(body,set_locals ls(dec_clock s))=(Some(panSem.Return val),mid) ->shape_of val=sh ->
observed mode s ->observed(bind_phase mode k sh f args)(set_var k val(set_locals(locals s)mid)).
Proof.
intros C Site Call B Shape Old;pose proof(mark_call_earlier _ _ _ _ _ _ _ _ Call B) as Time;unfold bind_phase;destruct(is_mark k sh f args sk(strlit "scratch_mark")) eqn:A.
- destruct(mark_test _ _ _ _ _ _ A) as (-> & -> & -> & ->);destruct(shaped_one val Shape) as (w & ->).
destruct(nullary_mark_read _ _ _ _ _ _ _ _ C scratch_decl Call B) as (G & V).
exists s,w;split;[exists q;exact Site|split;[exact Time|split;[exact G|split;[exact V|]]]]. unfold has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
- destruct mode;[exact I| |].
+ destruct(is_mark k sh f args fk(strlit "frame_mem_mark")) eqn:A2;[|exact I].
destruct(mark_test _ _ _ _ _ _ A2) as (-> & -> & -> & ->);destruct(shaped_one val Shape) as (v & ->).
destruct(nullary_mark_read _ _ _ _ _ _ _ _ C frame_decl Call B) as (_ & V).
destruct Old as (prev & w & P & Earlier & G & S & W);rewrite G in V;exists prev,w,v;unfold has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;split;[exact P|split;[exact(N.lt_trans _ _ _ Time Earlier)|auto 7]].
+ destruct(bool_decide _) eqn:K;[apply bool_decide_spec in K|exact I].
destruct Old as (prev & w & v & R & Earlier & S & V & W & Vm);exists prev,w,v;unfold has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;repeat destruct(decide _);try solve[exfalso;intuition congruence];split;[exact R|split;[exact(N.lt_trans _ _ _ Time Earlier)|auto 7]].
Qed.
Theorem reached_start_phase p s:code start=guest_table ->reached root start p s ->exists phase,checked phase p=true /\observed phase s.
Proof.
intros C Path;induction Path.
- exists unseen;split;reflexivity.
- destruct IHPath as (mode & Q & Ob);pose proof(path_code _ _ C _ _ Path) as Code;destruct H;cbn [checked] in Q.
+ exists unseen;exact(conj Q I).
+ exists mode;apply andb_true_iff in Q;tauto.
+ exists unseen;apply andb_true_iff in Q;split;[tauto|exact I].
+ exists unseen;apply andb_true_iff in Q;destruct(negb _);split;try tauto;exact I.
+ exists unseen;exact(conj(check_callee s _ _ _ _ _ Code H)I).
+ exists unseen;exact(conj(check_callee s _ _ _ _ _ Code H)I).
+ exists unseen;exact(conj Q I).
+ exists unseen;exact(conj Q I).
+ exists unseen;apply andb_true_iff in Q;split;[tauto|exact I].
+ exists(bind_phase mode key sh f args);apply andb_true_iff in Q;split;[tauto|eapply binding_preserves;eassumption].
Qed.
End Reach.
End Qz354.

Module Qz355.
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
Import Qz326 Qz1d.
Import Qz346 Qz347 Qz348.
Import Qz349 Qz31f Qz323.
Import Qz34b Qz196 Qz2e Qz3c Qzdb.
Import Qzd7 Qze5 Qz353 Qz1a2.
Import Qz354 Qz2b9 Qz51 Qz2f0.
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
End Qz355.

Module Qz356.
Import Base Classical.
Import words.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Qz5 Qz17 Qz5f Qz71.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Import Qz72.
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
End Qz356.

Module Qz357.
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
Definition allocator_only f:=bool_decide(f=strlit "alloc").
Definition fill_helpers:=map strlit ["_node_needs_rlp";"nibble_list_to_compact";"rlp_be_len";"rlp_header_len";
"rlp_bytes_encoded_len";"rlp_value_encoded_len";"_node_rlp_begin";"mpt_fail";"node_ref_len";"rlp_list_header_len";
"rlp_put_be";"rlp_write_header";"rlp_encode_list_header";"memcpy";"rlp_encode_bytes";"memzero";"keccak_f1600";
"keccak_absorb_block";"keccak256";"node_hash_cached";"node_write_ref";"_node_rlp_finish"].
Definition fill_credit_table:=fold_left add_arena_routine fill_helpers allocator_only.
End Qz357.

Module Qz358.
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




Definition fill_push_arm:=match rlp_walk with Dec _ _ _ (Dec _ _ _ (Dec _ _ _ (Dec _ _ _
(Seq _ (If _ p _)))))=>p|_=>panLang.Skip end.
Definition fill_pop_arm:=match rlp_walk with Dec _ _ _ (Dec _ _ _ (Dec _ _ _ (Dec _ _ _
(Seq _ (If _ _ p)))))=>p|_=>panLang.Skip end.
Definition fill_decision:=match rlp_walk with Dec _ _ _ (Dec _ _ _ (Dec _ _ _ (Dec _ _ _
(Seq _ (If e _ _)))))=>e|_=>Const(n2w 0) end.
Definition fill_push_tail:=match fill_push_arm with DecCall _ _ _ _ p=>p|_=>panLang.Skip end.
Example fill_push_code:fill_push_arm=DecCall(strlit "cf")One(strlit "scratch_alloc")[Const(n2w 48)]fill_push_tail.
Proof. reflexivity. Qed.
End Qz358.

Module Qz359.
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
Open Scope N_scope.
Local Opaque guest_table evaluate.
Import Qz154 Qz18 Qzdb Qz4c Qz131.
Import asm.
Import Qz155 Qz14e Qz4d Qzd8.
Import Qz156 Qz3d.
Import Qz157.
Import Qz159.
Import Qz169.
Import Qz158 Qz17 Qz7b Qzf Qzc Qz10 Qz6f.
Import Qz16a Qz7e Qz16b.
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
End Qz359.

Module Qz35a.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Qz306 Qz304 Qz303 Qz191 Qz3e Qz3c Qz7e Qz105 Qz305 Qz2 Qz1 Qz95 Qz7a Qz5.
Open Scope N_scope.
Import Qz64 Qza1 Qza0 Qzac Qz63 Qzad Qzb0 Qz5f Qz4a Qz4b Qzaa Qz3.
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
End Qz35a.

Module Qz35b.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz17 Qz5f Qz70 Qz6c Qz71 Qz8b Qz49 Qz63 Qz1.
Open Scope N_scope.
Import Qz8c Qz51 Qz52 Qz5e.
Local Opaque guest_table evaluate.

Import Qz97 Qz67 Qz43 Qz9b Qz89 Qz5c Qz61 Qz46 Qz3a Qz3c Qz44.

Import Qz9c Qz9d Qz4b Qza0.
Import Qz66 Qz65 Qz6f Qza1 Qza2 Qz3e Qz58 Qz1b Qz3d.
Import asm.
Import lemmas.
Import Qza5 Qz4b Qza0.
Import Parameters.
Import Qza6 Qza1.
Import Qzaa Qza8 Qzac Qz4a Qz64 Qzaf Qz9a.
Import Qzb0 Qzb1 Qzab Qzad Qz35a.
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
End Qz35b.

Module Qz35c.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Qz5 Qz1 Qz17 Qz5f Qz4b Qz63 Qz9c Qza1 Qz8c Qz8b Qz97 Qza9 Qzaa.
Open Scope N_scope.
Local Opaque guest_table evaluate.

Import asm.
Import Qz3 Qzab Qz7f Qz46 Qz4d Qz4c Qza0 Qzac Qz5e.
Import Ast.
Import Parameters.
Import Qz49 Qzb1 Qzb0 Qz68 Qzaf.
Import Qz35b Qzb2.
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
End Qz35c.

Module Qz35d.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz17 Qz5f Qz70 Qz6c Qz71 Qz8b Qz49 Qz63 Qz1.
Open Scope N_scope.
Import Qz8c Qz51 Qz52 Qz5e.
Local Opaque guest_table evaluate.

Import Qz97 Qz67 Qz43 Qz9b Qz89 Qz5c Qz61 Qz46 Qz3a Qz3c Qz44.

Import Qz1b Qz4d Qz4c Qz9a Qz9c Qz60 Qz64.
Import asm.
Import lemmas.
Local Opaque guest_table evaluate.
Import list.
Import alignment.
Import Parameters SourceSemantics.
Import Qz4b Qz99 Qz9f.
Import Qzaf Qza0 Qz98.

Import Qz62 Qzae.
Definition saved_slice (mem:word64->word_lab 64) (rec nib len:word64) :=
mem(rec+n2w 64)%w=Word nib /\ mem(rec+n2w 72)%w=Word len.
End Qz35d.

Module Qz35e.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz17 Qz5f Qz70 Qz6c Qz71 Qz8b Qz49 Qz63 Qz1.
Open Scope N_scope.
Import Qz8c Qz51 Qz52 Qz5e.
Local Opaque guest_table evaluate.

Import Qz97 Qz67 Qz43 Qz9b Qz89 Qz5c Qz61 Qz46 Qz3a Qz3c Qz44.

Import Qz1b Qz4d Qz4c Qz9a Qz9c Qz60 Qz64.
Import asm.
Import lemmas.
Local Opaque guest_table evaluate.
Import list.
Import alignment.
Import Parameters SourceSemantics.
Import Qz4b Qz99 Qz9f.
Import Qzaf Qza0 Qz98.

Import Qzb4.
Import Qz7f Qz58 Qzb5 Qz89 Qz9e Qzb6.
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
End Qz35e.

Module Qz35f.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz17 Qz5f Qz70 Qz6c Qz71 Qz8b Qz49 Qz63 Qz1.
Open Scope N_scope.
Import Qz8c Qz51 Qz52 Qz5e.
Local Opaque guest_table evaluate.

Import Qz97 Qz67 Qz43 Qz9b Qz89 Qz5c Qz61 Qz46 Qz3a Qz3c Qz44.

Import Qz1b Qz4d Qz4c Qz9a Qz9c Qz60 Qz64.
Import asm.
Import lemmas.
Local Opaque guest_table evaluate.
Import list.
Import alignment.
Import Parameters SourceSemantics.
Import Qz4b Qz99 Qz9f.
Import Qzaf Qza0 Qz98.

Import Qzb4.
Import Qz7f Qz58 Qzb5 Qz89 Qz9e Qzb6.
Import Qzb7.
Import Qz35e Qz35d.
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
End Qz35f.
