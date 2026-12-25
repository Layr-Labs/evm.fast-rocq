From Candidate Require Import ProofBatch0086 ProofBatch0078 ProofBatch0029 ProofBatch0002 ProofBatch0071 ProofBatch0085 ProofBatch0006 ProofBatch0007 ProofBatch0004 ProofBatch0000 ProofBatch0001 ProofBatch0010 ProofBatch0024 ProofBatch0014 ProofBatch0036 ProofBatch0041 ProofBatch0051 ProofBatch0034 ProofBatch0039 ProofBatch0032 ProofBatch0063 ProofBatch0059 ProofBatch0003 ProofBatch0023 ProofBatch0021 ProofBatch0045 ProofBatch0058 ProofBatch0042 ProofBatch0022 ProofBatch0011 ProofBatch0028 ProofBatch0070 ProofBatch0066 ProofBatch0055 ProofBatch0073 ProofBatch0038 ProofBatch0048 ProofBatch0049 ProofBatch0040 ProofBatch0068 ProofBatch0061 ProofBatch0062 ProofBatch0044 ProofBatch0072 ProofBatch0074 ProofBatch0056 ProofBatch0053 ProofBatch0057 ProofBatch0054 ProofBatch0067 ProofBatch0030 ProofBatch0027 ProofBatch0025 ProofBatch0052 ProofBatch0060 ProofBatch0012 ProofBatch0043 ProofBatch0050 ProofBatch0065 ProofBatch0069 ProofBatch0035 ProofBatch0083 ProofBatch0046 ProofBatch0031 ProofBatch0081 ProofBatch0013 ProofBatch0005 ProofBatch0075 ProofBatch0037 ProofBatch0009 ProofBatch0008 ProofBatch0016 ProofBatch0026 ProofBatch0082 ProofBatch0080 ProofBatch0064 ProofBatch0084.
From Galette Require Base Classical.
From Galette.HOL.src.n_bit Require words alignment.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.HOL.src.string Require string.
From Galette.cakeml.pancake Require panLang.
From Galette.cakeml.pancake.semantics Require panSem panProps pan_commonProps.
From Galette.HOL.src.n_bit.words Require lemmas.
From Galette.HOL.src.finite_maps Require finite_map alist.
From Galette.HOL.src.list.src.list Require extra.
From InitE.Guest Require Ast.
From Galette.cakeml.compiler.encoders.asm Require asm.
From InitE.InitE Require Parameters SourceSemantics.
From Galette.cakeml.semantics.ffi Require ffi.
From Galette.HOL.src.list.src Require list.
From Galette.HOL.src.coretypes Require option.
From Stdlib Require ZArith.
From Stdlib.Sorting Require Permutation.

Module Qz1e00.
Import Base Classical.
Import words.
Import mlstring.
Import string.
Import panLang.
Import panSem panProps.
Import Qz1dff Qz19d2 Qz3b8 Qz51 Qz1628 Qz1d7a Qzd4 Qz4a Qze1 Qz81 Qz18 Qz23 Qzf7 Qz159 Qz31e Qz1 Qz1c5 Qz19ce.
Open Scope N_scope.

Import lemmas.
Local Definition after_environment:=seq_stores(List.skipn 2 msg_store_list)aa_node.
Local Example environment_fields:msg_cont=
Seq(m_store 0(Var Global(strlit "be")))(Seq(m_store 8(Var Local(strlit "te")))after_environment).
Proof. reflexivity. Qed.

Theorem ordinary_environment_store {F}(s sn:state 64 F) mv te:
mapped s ->has_word s(strlit "m")mv ->has_word s(strlit "te")te ->
w2n mv+176<dimword 64 ->follows_route(List.repeat seq_second 7)msg_cont s aa_node sn ->
gas_cell sn mv 8=Word te.
Proof.
intros M Msg Te Room Route;rewrite environment_fields in Route.
destruct(route_after_seq _ _ _ _ _ _ Route ltac:(discriminate))as(b & First & Next).
destruct(route_after_seq _ _ _ _ _ _ Next ltac:(discriminate))as(c & Put & Rest).
pose proof(proj1(store_keeps_bindings _ _ _ _ First))as L.
assert(Mb:mapped b)by exact(mapped_preserved _ _ _ _ First M).
assert(Bm:has_word b(strlit "m")mv)by(unfold has_word;rewrite L;exact Msg).
assert(Bt:has_word b(strlit "te")te)by(unfold has_word;rewrite L;exact Te).
destruct(m_store_frame b c 8(Var Local(strlit "te"))mv Put Bm
ltac:(intros v Eval;cbn[eval]in Eval;rewrite Bt in Eval;injection Eval as <-;eauto))
as(w & Val & _ & Field & _ & Lc & _).
cbn[eval]in Val;rewrite Bt in Val;injection Val as <-.
assert(Off:w2n(mv+n2w 8)%w=w2n mv+8)by(apply off_word;lia).
destruct(ProofBatch0086.Qz1dff.initial_store_frame (List.skipn 2 msg_store_list) aa_node [] c sn aa_node mv (mv+n2w 8)%w eq_refl
(mapped_preserved _ _ _ _ Put Mb) ltac:(unfold has_word;rewrite Lc;exact Bm)
ltac:(intros o e In;cbn[msg_store_list List.skipn List.In]in In;
destruct In as[Eq|[Eq|[Eq|[Eq|[Eq|[]]]]]];injection Eq as <- <-;lia) Rest)
as(last & _ & _ & Same & _ & ->).
unfold gas_cell;rewrite Same;exact Field.
Qed.
End Qz1e00.

Module Qz1e01.
Import Base Classical.
Import words.
Import mlstring.
Import string.
Import panLang.
Import panSem panProps.
Import Qz1dff Qz19d2 Qz3b8 Qz51 Qz1628 Qz1d7a Qzd4 Qz4a Qze1 Qz81 Qz18 Qz23 Qzf7 Qz159 Qz31e Qz1 Qz1c5 Qz19ce.
Open Scope N_scope.

Import lemmas.
Local Definition after_sender:=seq_stores(List.skipn 3 msg_store_list)aa_node.
Local Example sender_fields:msg_cont=
Seq(m_store 0(Var Global(strlit "be")))(Seq(m_store 8(Var Local(strlit "te")))
(Seq(m_store 16(Var Local(strlit "sender")))after_sender)).
Proof. reflexivity. Qed.

Theorem ordinary_sender_store {F}(s sn:state 64 F) mv sender:
mapped s ->has_word s(strlit "m")mv ->has_word s(strlit "sender")sender ->
w2n mv+176<dimword 64 ->follows_route(List.repeat seq_second 7)msg_cont s aa_node sn ->
gas_cell sn mv 16=Word sender.
Proof.
intros M Msg Sender Room Route;rewrite sender_fields in Route.
destruct(route_after_seq _ _ _ _ _ _ Route ltac:(discriminate))as(b & First & Next).
destruct(route_after_seq _ _ _ _ _ _ Next ltac:(discriminate))as(c & Second & Tail).
destruct(route_after_seq _ _ _ _ _ _ Tail ltac:(discriminate))as(d & Put & Rest).
pose proof(proj1(store_keeps_bindings _ _ _ _ First))as Lb.
pose proof(proj1(store_keeps_bindings _ _ _ _ Second))as Lc.
assert(Mc:mapped c)by exact(mapped_preserved _ _ _ _ Second(mapped_preserved _ _ _ _ First M)).
assert(Cm:has_word c(strlit "m")mv)by(unfold has_word;rewrite Lc,Lb;exact Msg).
assert(Cs:has_word c(strlit "sender")sender)by(unfold has_word;rewrite Lc,Lb;exact Sender).
destruct(m_store_frame c d 16(Var Local(strlit "sender"))mv Put Cm
ltac:(intros v Eval;cbn[eval]in Eval;rewrite Cs in Eval;injection Eval as <-;eauto))
as(w & Val & _ & Field & _ & Ld & _).
cbn[eval]in Val;rewrite Cs in Val;injection Val as <-.
assert(Off:w2n(mv+n2w 16)%w=w2n mv+16)by(apply off_word;lia).
destruct(ProofBatch0086.Qz1dff.initial_store_frame (List.skipn 3 msg_store_list) aa_node [] d sn aa_node mv (mv+n2w 16)%w eq_refl
(mapped_preserved _ _ _ _ Put Mc) ltac:(unfold has_word;rewrite Ld;exact Cm)
ltac:(intros o e In;cbn[msg_store_list List.skipn List.In]in In;
destruct In as[Eq|[Eq|[Eq|[Eq|[]]]]];injection Eq as <- <-;lia) Rest)
as(last & _ & _ & Same & _ & ->).
unfold gas_cell;rewrite Same;exact Field.
Qed.
End Qz1e01.

Module Qz1e02.
Import Base.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Qze7 Qz4a6 Qz772 Qzf7 Qzf6 Qz3b8 Qz1628 Qz51 Qz18 Qz1d7a Qze1 Qz1 Qz4a Qzd4 Qz23 Qz8c Qz3.
Open Scope N_scope.

Local Definition message_fields:=match transaction_constructor with DecCall _ _ _ _ q=>q|_=>Skip end.
Local Definition after_value:=match root_after_stores with Seq _ q=>q|_=>Skip end.
Local Definition field_put offset rhs:prog 64:=Store(message_slot offset)rhs.
Local Example fields_to_gas:message_fields=
Seq(field_put 0(Var Global(strlit "be")))(Seq(field_put 8(loc "te"))
(Seq(field_put 16(loc "sender"))(Seq(field_put 24(panLang.Load One(increment(strlit "tx")(n2w 152))))gas_store_site))).
Proof. reflexivity. Qed.
Local Example gas_to_address:gas_store_site=
Seq(field_put 40(loc "mgas"))(Seq(field_put 48(loc "reservoir"))
(Seq(field_put 56(panLang.Load(Comb[One;One;One;One])(increment(strlit "tx")(n2w 160))))after_value)).
Proof. reflexivity. Qed.
Local Opaque gas_store_site message_fields evaluate.

Theorem ordinary_funding_stores {F}(s sn:state 64 F) mv gas:
mapped s ->has_word s(strlit "m")mv ->has_word s(strlit "mgas")gas ->
w2n mv+176<dimword 64 ->follows_route(List.repeat seq_second 7)message_fields s after_value sn ->
gas_cell sn mv 40=Word gas /\
forall bank,has_word s(strlit "reservoir")bank ->gas_cell sn mv 48=Word bank.
Proof.
intros M Msg Gas Room Route;rewrite fields_to_gas in Route.
do 4 (let u:=fresh "after" in let put:=fresh "put" in let rest:=fresh "rest" in
destruct(route_after_seq _ _ _ _ _ _ Route ltac:(first[discriminate|rewrite gas_to_address;discriminate]))as(u & put & rest);
let L:=fresh "same_locals" in pose proof(proj1(store_keeps_bindings _ _ _ _ put))as L;
let Mt:=fresh "mapped_next" in pose proof(mapped_preserved _ _ _ _ put M)as Mt;
clear M Route;rename Mt into M;rename rest into Route).
rewrite gas_to_address in Route.
destruct(route_after_seq _ _ _ _ _ _ Route ltac:(discriminate))as(v & Put40 & Tail).
destruct(route_after_seq _ _ _ _ _ _ Tail ltac:(discriminate))as(w & Put48 & Last).
assert(Diff:forall e,field_put 56 e<>after_value)by(intros e;unfold after_value,root_after_stores;discriminate).
destruct(route_after_seq _ _ _ _ _ _ Last (Diff _))as(z & Put56 & Done).
change(after_value=after_value /\ z=sn)in Done;destruct Done as[_ End];subst sn.
lazymatch type of M with mapped ?u=>assert(Ptr:has_word u(strlit "m")mv)by(unfold has_word in *;congruence);
assert(G:has_word u(strlit "mgas")gas)by(unfold has_word in *;congruence) end.
destruct(local_store_frame _ _ _ _ _ 40 Ptr G Put40)as(Lv & Field40 & _).
assert(V:has_word v(strlit "m")mv)by(unfold has_word;now rewrite Lv).
pose proof(mapped_preserved _ _ _ _ Put40 M)as Mv.
assert(Eq:forall i,i<=56 ->w2n(mv+n2w i)%w=w2n mv+i)by(intros;apply frame_slot_offset;lia).
destruct(mapped_store_effect_before _ _ _ _ _ (mv+n2w 40)%w None Mv
(increment_eval v _ _ (n2w 48) V) ltac:(rewrite !Eq by lia;lia) Put48)as(Lw & _ & Keep40).
assert(W:has_word w(strlit "m")mv)by(unfold has_word;now rewrite Lw).
assert(Keep:forall i,i<56 -> gas_cell z mv i=gas_cell w mv i).
{ intros i Bound;exact(proj2(proj2(mapped_store_effect_before w z _ _ (mv+n2w 56)%w (mv+n2w i)%w None
(mapped_preserved _ _ _ _ Put48 Mv) (increment_eval w _ _ (n2w 56) W)
ltac:(change(w2n(mv+n2w i)%w<w2n(mv+n2w 56)%w);rewrite !Eq by lia;lia) Put56))). }
split;[rewrite Keep by lia;unfold gas_cell;rewrite Keep40;exact Field40|].
intros bank B;rewrite Keep by lia.
assert(Bv:has_word v(strlit "reservoir")bank)by(unfold has_word in *;congruence).
exact(proj1(proj2(local_store_frame _ _ _ _ _ 48 V Bv Put48))).
Qed.
End Qz1e02.

Module Qz1e03.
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
Import Qze7 Qze4 Qz774 Qz772 Qzf7 Qze6 Qz4a6 Qz4f9 Qz3b8 Qz81 Qz1 Qz5 Qz3 Qz1e Qze3 Qze1 Qzef Qzc14.
Open Scope N_scope.
Local Opaque evaluate guest_table.
(* Identify the ordinary msg_new by the same four-store prefix as the later gas binding. *)
Definition ordinary_gas_constructor:=path_mark (binding_tail::List.repeat seq_second 4) starts_message_gas.
Definition before_message:=spine_route ordinary_gas_constructor after_min_binding.
Example budget_to_constructor:
unique_route(declaration_tail::binding_tail::before_message)ordinary_gas_constructor budget_node transaction_constructor /\
slot_route(strlit "mgas")before_message after_min_binding=true.
Proof. vm_compute;repeat split;reflexivity. Qed.

Definition to_message:=spine_route ordinary_gas_constructor launch_tail.
Example tail_slots:
before_message=declaration_tail::to_message /\
slot_route(strlit "execution_gas")to_message launch_tail=true /\
slot_route(strlit "mgas")to_message launch_tail=true /\
slot_route(strlit "reservoir")to_message launch_tail=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
End Qz1e03.

Module Qz1e04.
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
Import Qze7 Qze4 Qz774 Qz772 Qzf7 Qze6 Qz4a6 Qz4f9 Qz3b8 Qz81 Qz1 Qz5 Qz3 Qz1e Qze3 Qze1 Qzef Qzc14.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz1e03.

Theorem ordinary_constructor_reservoir {F}(start s:state 64 F):
code start=guest_table ->reached Qz1e.entry_call start transaction_constructor s ->
exists reg bank available,has_word s(strlit "mgas")reg /\has_word s(strlit "reservoir")bank /\
has_word s(strlit "execution_gas")available /\w2n reg+w2n bank=w2n available /\w2n reg<=16777216.
Proof.
intros C At.
pose proof(proj1 budget_to_constructor)as Whole.
destruct(recover_route _ _ _ _ _ _ Whole C At)as(en & Ren & Path).
destruct(budget_origin start en C Ren)as(intrinsic & minimum & Intrinsic & Max).
change(follows_route(declaration_tail::binding_tail::before_message)budget_node en transaction_constructor s)in Path.
destruct Path as(q & b & [= <-] & BindBudget & Steps).
change(child_run(Dec(strlit "regular_budget")One(sub(Const(n2w 16777216))(RField 0(loc "intrinsic")))after_regular_budget) en after_regular_budget b)in BindBudget.
assert(BoundBudget:forall w,has_word b(strlit "regular_budget")w ->w2n w<=16777216).
{ intros w Named;inversion BindBudget;subst.
match goal with E:eval en _=Some _ |- _=>cbn[sub loc eval extra.OPT_MMAP]in E;rewrite Intrinsic in E;
change(Some(ValWord(n2w 16777216-intrinsic)%w)=Some val)in E;injection E as <- end.
unfold has_word in Named;cbn[set_var set_locals locals]in Named;rewrite FLOOKUP_UPDATE in Named;injection Named as <-.
rewrite word_sub_w2n by(apply WORD_LS;exact Max);change(16777216-w2n intrinsic<=16777216);lia. }
pose proof(proj2 Whole)as Plan.
change(unique_route(binding_tail::before_message)ordinary_gas_constructor after_regular_budget transaction_constructor)in Plan.
rewrite(proj1 tail_slots)in Plan,Steps.
assert(R:reached Qz1e.entry_call start after_regular_budget b)by(eapply reached_child;eassumption).
destruct Steps as(q & u & [= <-] & Min & p & v & [= <-] & Bank & Next).
pose proof(path_code _ _ C _ _ R)as Cb.
destruct(installed_binding_edge _ _ _ _ _ _ _ _ _ _ Plan Cb Min)
as(pc & ls & rt & val & z & (vs & Args & Lookup & _) & Run & ->).
cbn[extra.OPT_MMAP loc eval]in Args.
destruct(FLOOKUP(locals b)(strlit "regular_budget"))as[budget|]eqn:Budget;[|discriminate].
destruct(FLOOKUP(locals b)(strlit "execution_gas"))as[free|]eqn:Free;[injection Args as <-|discriminate].
rewrite Cb in Lookup;change(strlit "min")with(select_name true)in Lookup.
pose proof Lookup as Shapes;unfold lookup_code in Shapes;rewrite select_lookup in Shapes.
destruct(_ && _)%bool eqn:S in Shapes;[|discriminate].
apply andb_true_iff in S as(_ & Sh);apply bool_decide_spec in Sh.
inversion Sh as[|a x aa xx Sh0 More];subst;inversion More as[|a y aa yy Sh1 End];subst.
destruct(shaped_one budget(eq_sym Sh0))as[cap ->];destruct(shaped_one free(eq_sym Sh1))as[available ->].
set(reg:=select_word true cap available)in *.
pose proof(guest_select true cap available _ _ _ (dec_clock b) z val Lookup Run)as ->.
set(u:=set_var(strlit "mgas")(ValWord reg)(set_locals(locals b)z))in *.
assert(G:has_word u(strlit "mgas")reg)by(unfold u,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(A:has_word u(strlit "execution_gas")available)by(unfold u,has_word;rewrite set_var_key by discriminate;exact Free).
change(child_run(Dec(strlit "reservoir")One(sub(loc "execution_gas")(loc "mgas"))launch_tail)u launch_tail v)in Bank.
inversion Bank;subst.
assert(Bv:eval u(sub(loc "execution_gas")(loc "mgas"))=Some(ValWord(available-reg)%w)).
{ cbn[sub loc eval extra.OPT_MMAP];rewrite A,G;reflexivity. }
match goal with E:eval u _=Some val |- _=>rewrite Bv in E;injection E as <- end.
set(v:=set_var(strlit "reservoir")(ValWord(available-reg)%w)u)in *.
assert(Cv:code v=guest_table)by(unfold v,u;exact(eq_trans(evaluate_code_invariant _ _ _ _ Run)Cb)).
destruct(proj2 tail_slots)as(Sa & Sg & Sb).
assert(Read:forall key,slot_route key to_message launch_tail=true ->FLOOKUP(locals s)key=FLOOKUP(locals v)key)
by(intros key Kept;exact(lexical_slot to_message ordinary_gas_constructor launch_tail transaction_constructor key v s (proj2(proj2 Plan)) Kept Cv Next)).
assert(Reg:has_word s(strlit "mgas")reg)by(unfold has_word;rewrite(Read _ Sg);unfold v;rewrite set_var_key by discriminate;exact G).
assert(Limit:w2n reg<=16777216).
{ refine(N.le_trans _ _ _ _ (BoundBudget cap Budget));unfold reg;rewrite selected_nat;apply N.le_min_l. }
assert(Le:w2n reg<=w2n available)by(unfold reg;rewrite selected_nat;apply N.le_min_r).
exists reg,(available-reg)%w,available;split;[exact Reg|split].
- unfold has_word;rewrite(Read _ Sb);unfold v;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
- split;[unfold has_word;rewrite(Read _ Sa);unfold v;rewrite set_var_key by discriminate;exact A|].
rewrite word_sub_w2n by(apply WORD_LS;exact Le);lia.
Qed.
End Qz1e04.

Module Qz1e05.
Import alignment.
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
Import Qz1e Qz81 Qz318 Qz44a Qz18 Qz608 Qz44f Qz44e Qz41a Qz453 Qz44d Qz44b Qz1253 Qz1014 Qz1254 Qz3b8 Qz4f9 Qz1 Qz5 Qz3 Qz67 Qz4f Qz2ef Qz8f Qz2ac.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Qz7 Qz624 Qz625 Qz927 Qz1c3 Qzfdf Qz3ab Qz7c1 Qz31e Qz3ae Qz3ac Qz2db Qz23 Qz450 Qze1 Qze3 Qz55 Qz382 Qz31b.
Import Qz13a3 Qz1256 Qz44f Qz41a Qz44e.
Import Qz784 Qz1dd0 Qz1dd7 Qz1dd6 Qz19d2 Qz1dcf Qz159 Qz670 Qz1dd9 Qz15e7 Qz1615 Qze50 Qzf7 Qz19ce Qz161e Qz161d Qze0 Qzfc Qz150 Qz1744 Qz63 Qz5d5.
Import Qz15c7 Qz15e6 Qz1df1 Qz1df2 Qz1def Qz1ddb Qzad2 Qzb04 Qz1dec Qz1df9 Qz17c Qz1623.
Import Qzc14 Qz173 Qz1dfb Qz1dfe Qz6fb Qz1dfc Qz19be Qz19bf Qz5a4 Qz6a4 Qz148f Qz4a.
Example message_stores_checked:
Qz1dfc.record_store_prefix 7(strlit "m")176(fun _=>false)msg_cont=Some aa_node.
Proof. vm_compute;reflexivity. Qed.

Lemma constructor_tail_effect {F}(s t:state 64 F)k f args tail hp:
mapped s ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->allocator_site f=true ->
(forall ls rt,~Qz81.entry_call s f args tail ls rt) ->
child_run(DecCall k One f args tail)s tail t ->
exists pc ls rt ret z,Qz81.entry_call s f args pc ls rt /\
evaluate(pc,set_locals ls(dec_clock s))=(Some(panSem.Return ret),z) /\t=set_var k ret(set_locals(locals s)z) /\
(forall x,w2n x+8<=w2n hp ->memory t x=memory s x) /\
exists top,heap_ptr_at t top /\w2n hp<=w2n top<=w2n heap_limit.
Proof.
intros M H L Af Different Edge;destruct(binding_child_cases _ _ _ _ _ _ _ _ Edge)as[(ls & rt & Bad & _)|(pc & ls & rt & ret & z & E & Run & _ & ->)].
{ exfalso;exact(Different _ _ Bad). }
destruct(allocator_effect s z f args pc ls rt ret hp Af M E Run H L)as(Grow & Low & _).
exists pc,ls,rt,ret,z;exact(conj E(conj Run(conj eq_refl(conj Low Grow)))).
Qed.

Import Qz1dff Qzd4.
Import Qz1e00.
Import Qz1e01.
Import Qz1e02 Qz1e04 Qz774.
Lemma warm_binding_funding_fields {F}(a sn s1:state 64 F) mv tab:
mapped a ->heap_ptr_at a mv ->w2n mv<=w2n heap_limit ->reached msg_node a aa_node sn ->
child_run aa_node sn aa_cont s1 ->heap_ptr_at sn tab ->
((forall gas,has_word a(strlit "mgas")gas ->gas_cell s1 mv 40=Word gas) /\
(forall gas reservoir,has_word a(strlit "mgas")gas ->has_word a(strlit "reservoir")reservoir ->
gas_cell s1 mv 40=Word gas /\gas_cell s1 mv 48=Word reservoir)) /\
(forall sender,has_word a(strlit "sender")sender ->gas_cell s1 mv 16=Word sender) /\
(forall te,has_word a(strlit "te")te ->gas_cell s1 mv 8=Word te) /\
(forall tx r,has_word a(strlit "tx")tx ->w2n tx+160<=w2n mv ->gas_cell a tx 152=Word r ->gas_cell s1 mv 24=Word r) /\
FLOOKUP(locals s1)(strlit "tx")=FLOOKUP(locals a)(strlit "tx") /\w2n mv+176<=w2n tab<=w2n heap_limit /\
forall x,w2n x+8<=w2n mv ->memory s1 x=memory a x.
Proof.
intros M H Lim At Edge Htab.
destruct(reached_address_table a sn(proj1 M)At)as(cont & bound & [= <-] & Binds & Tail).
change(follows_route (List.repeat seq_second 7)msg_cont bound aa_node sn)in Tail.
change(child_run(DecCall(strlit "m")One(strlit "msg_new")[]msg_cont)a msg_cont bound)in Binds.
assert(Fn:FLOOKUP guest_table(strlit "msg_new")=Some([],(function_body guestFn_msg_new,One)))by(vm_compute;reflexivity).
assert(Diff:forall ls rt,~Qz81.entry_call a(strlit "msg_new")[]msg_cont ls rt).
{ intros ls rt(vs & _ & Look & _);pose proof(mapped_body _ _ _ _ _ _ _ _ _(proj1 M)Fn Look)as E;vm_compute in E;discriminate. }
destruct(constructor_tail_effect a bound (strlit "m")(strlit "msg_new")[]msg_cont mv M H Lim eq_refl Diff Binds)
as(pc & ls & rt & ret & z & (vs & Args & Look & Tick) & Run & -> & Older & top & Top & Grow & Max).
pose proof(mapped_body _ _ _ _ _ _ _ _ _(proj1 M)Fn Look)as ->.
destruct(msg_new_heap(set_locals ls(dec_clock a))z ret mv(proj1 M)H Run)as(Nxt & ->).
set(b:=set_var(strlit "m")(ValWord mv)(set_locals(locals a)z))in *.
assert(Mb:mapped b)by(exact(mapped_preserved _ _ _ _ Run M)).
destruct(record_stores_keep_older_cells 7 (strlit "m")176(fun _=>false) msg_cont aa_node message_stores_checked b sn mv Tail Mb
ltac:(apply bind_same) ltac:(change(w2n heap_limit)with 2952790016 in Lim;change(dimword 64)with 18446744073709551616;lia))
as(Lsn & Gsn & _ & _ & Low).
unfold heap_ptr_at in Htab;rewrite Gsn in Htab;change(heap_ptr_at z tab)in Htab.
unfold heap_ptr_at in Nxt,Htab;rewrite Htab in Nxt;injection Nxt as Eq.
assert(Room:w2n mv+176<=w2n tab).
{ rewrite Eq;apply(heap_next_ge mv (n2w 176));change(w2n(n2w 176:word 64))with 176;
change(w2n heap_limit)with 2952790016 in Lim;change(dimword 64)with 18446744073709551616;lia. }
change(heap_ptr_at z top)in Top;unfold heap_ptr_at in Top;rewrite Htab in Top;injection Top as <-.
pose proof(path_mapped _ _ _ _ M At)as Ms.
assert(Faa:FLOOKUP guest_table(strlit "htab_new")=Some([(strlit "key_len",One);(strlit "cap",One)],(function_body guestFn_htab_new,One)))by(vm_compute;reflexivity).
assert(Daa:forall ls rt,~Qz81.entry_call sn(strlit "htab_new")(constructor_operands 20 32)aa_cont ls rt).
{ intros ll rr(vv & _ & L & _);pose proof(mapped_body _ _ _ _ _ _ _ _ _(proj1 Ms)Faa L)as E;vm_compute in E;discriminate. }
rewrite aa_node_shape in Edge.
destruct(constructor_tail_effect sn s1 (strlit "aa")(strlit "htab_new")(constructor_operands 20 32)aa_cont tab Ms ltac:(unfold heap_ptr_at;rewrite Gsn;exact Htab) Max eq_refl Daa Edge)
as(pc2 & ls2 & rt2 & ret2 & z2 & _ & _ & E2 & Old2 & _).
split.
{ assert(Stored:forall gas,has_word a(strlit "mgas")gas ->gas_cell sn mv 40=Word gas /\
forall bank,has_word a(strlit "reservoir")bank ->gas_cell sn mv 48=Word bank).
{ intros gas Gas.
assert(G:has_word b(strlit "mgas")gas)by(unfold has_word,b;rewrite set_var_key by discriminate;exact Gas).
destruct(ordinary_funding_stores b sn mv gas Mb ltac:(apply bind_same) G
ltac:(change(w2n heap_limit)with 2952790016 in Lim;change(dimword 64)with 18446744073709551616;lia) Tail)
as(Regular & Bank).
split;[exact Regular|intros bank Reserve;apply Bank;unfold has_word,b;rewrite set_var_key by discriminate;exact Reserve]. }
assert(Keep:forall field,field<=48 ->gas_cell s1 mv field=gas_cell sn mv field).
{ intros field Fld;unfold gas_cell;apply Old2;rewrite frame_slot_offset by(pose proof(w2n_lt tab);lia);lia. }
split;[intros gas G;rewrite Keep by lia;exact(proj1(Stored gas G))|].
intros gas bank G B;rewrite !Keep by lia;exact(conj(proj1(Stored gas G))(proj2(Stored gas G)bank B)). }
split.
{ intros sender Sender;unfold gas_cell;rewrite(Old2 (mv+n2w 16)%w ltac:(rewrite frame_slot_offset by(pose proof(w2n_lt tab);lia);lia)).
refine(ordinary_sender_store b sn mv sender Mb ltac:(apply bind_same) _ _ Tail).
- unfold has_word,b;rewrite set_var_key by discriminate;exact Sender.
- change(w2n heap_limit)with 2952790016 in Lim;change(dimword 64)with 18446744073709551616;lia. }
split.
{ intros te Te;unfold gas_cell;rewrite(Old2 (mv+n2w 8)%w ltac:(rewrite frame_slot_offset by(pose proof(w2n_lt tab);lia);lia)).
refine(ordinary_environment_store b sn mv te Mb ltac:(apply bind_same) _ _ Tail).
- unfold has_word,b;rewrite set_var_key by discriminate;exact Te.
- change(w2n heap_limit)with 2952790016 in Lim;change(dimword 64)with 18446744073709551616;lia. }
split.
{ intros tx r Tx Fit Cell;unfold gas_cell;rewrite(Old2 (mv+n2w 24)%w ltac:(rewrite frame_slot_offset by(pose proof(w2n_lt tab);lia);lia)).
refine(ordinary_target_store b sn mv tx r Mb ltac:(apply bind_same) _ Fit _ _ Tail).
- unfold has_word,b;rewrite set_var_key by discriminate;exact Tx.
- change(w2n heap_limit)with 2952790016 in Lim;change(dimword 64)with 18446744073709551616;lia.
- unfold gas_cell;rewrite(Older (tx+n2w 152)%w ltac:(rewrite frame_slot_offset by(pose proof(w2n_lt mv);lia);lia));exact Cell. }
split;[rewrite E2,set_var_key by discriminate;change(FLOOKUP(locals sn)(strlit "tx")=FLOOKUP(locals a)(strlit "tx"));rewrite Lsn;unfold b;rewrite set_var_key by discriminate;reflexivity|].
split;[lia|intros x X;rewrite(Old2 x ltac:(lia)),(Low x ltac:(lia));exact(Older x X)].
Qed.
Lemma warm_binding_sender_fields {F}(a sn s1:state 64 F) mv tab:
mapped a ->heap_ptr_at a mv ->w2n mv<=w2n heap_limit ->reached msg_node a aa_node sn ->
child_run aa_node sn aa_cont s1 ->heap_ptr_at sn tab ->
(forall sender,has_word a(strlit "sender")sender ->gas_cell s1 mv 16=Word sender) /\
(forall te,has_word a(strlit "te")te ->gas_cell s1 mv 8=Word te) /\
(forall tx r,has_word a(strlit "tx")tx ->w2n tx+160<=w2n mv ->gas_cell a tx 152=Word r ->gas_cell s1 mv 24=Word r) /\
FLOOKUP(locals s1)(strlit "tx")=FLOOKUP(locals a)(strlit "tx") /\w2n mv+176<=w2n tab<=w2n heap_limit /\
forall x,w2n x+8<=w2n mv ->memory s1 x=memory a x.
Proof. intros M Hp Max At Edge Tab;exact(proj2(warm_binding_funding_fields a sn s1 mv tab M Hp Max At Edge Tab)). Qed.

Theorem warmed_funding_words {F}(a site:state 64 F) mv gas reservoir:
mapped a ->heap_ptr_at a mv ->w2n mv<=w2n heap_limit ->
has_word a(strlit "mgas")gas ->has_word a(strlit "reservoir")reservoir ->
warming_header_transfer a site mv ->
gas_cell site mv 40=Word gas /\gas_cell site mv 48=Word reservoir.
Proof.
intros M H L Gas Reserve Header.
split;[apply(Header 40 (Word gas) ltac:(lia))|apply(Header 48 (Word reservoir) ltac:(lia))];
intros sn s1 tab At Edge Tab;
destruct(proj2(proj1(warm_binding_funding_fields a sn s1 mv tab M H L At Edge Tab)) gas reservoir Gas Reserve);assumption.
Qed.
Theorem warmed_funding_split {F}(start a site:state 64 F) mv:
code start=guest_table ->mapped a ->heap_ptr_at a mv ->w2n mv<=w2n heap_limit ->
reached Qz1e.entry_call start msg_node a ->warming_header_transfer a site mv ->
exists reg bank available,gas_cell site mv 40=Word reg /\gas_cell site mv 48=Word bank /\
has_word a(strlit "execution_gas")available /\w2n reg+w2n bank=w2n available /\w2n reg<=16777216.
Proof.
intros C M H L Origin Header.
destruct(ordinary_constructor_reservoir start a C Origin)as(reg & bank & available & G & B & A & Sum & Cap).
destruct(warmed_funding_words a site mv reg bank M H L G B Header)as(Reg & Bank).
exists reg,bank,available;exact(conj Reg(conj Bank(conj A(conj Sum Cap)))).
Qed.
Lemma warm_binding_message_fields {F}(a sn s1:state 64 F) mv tab:
mapped a ->heap_ptr_at a mv ->w2n mv<=w2n heap_limit ->reached msg_node a aa_node sn ->
child_run aa_node sn aa_cont s1 ->heap_ptr_at sn tab ->
(forall te,has_word a(strlit "te")te ->gas_cell s1 mv 8=Word te) /\
(forall tx r,has_word a(strlit "tx")tx ->w2n tx+160<=w2n mv ->gas_cell a tx 152=Word r ->gas_cell s1 mv 24=Word r) /\
FLOOKUP(locals s1)(strlit "tx")=FLOOKUP(locals a)(strlit "tx") /\w2n mv+176<=w2n tab<=w2n heap_limit /\
forall x,w2n x+8<=w2n mv ->memory s1 x=memory a x.
Proof. intros M H L At Edge Tab;exact(proj2(warm_binding_sender_fields a sn s1 mv tab M H L At Edge Tab)). Qed.
Lemma warmed_sender_word {F}(a site:state 64 F) mv sender:
mapped a ->heap_ptr_at a mv ->w2n mv<=w2n heap_limit ->has_word a(strlit "sender")sender ->
warming_header_transfer a site mv ->gas_cell site mv 16=Word sender.
Proof.
intros M Hp Max Sender Header;apply(Header 16 (Word sender) ltac:(lia));intros sn s1 tab At Edge Htab.
exact(proj1(warm_binding_sender_fields a sn s1 mv tab M Hp Max At Edge Htab)sender Sender).
Qed.
Lemma warm_binding_target_words {F}(a sn s1:state 64 F) mv tab:
mapped a ->heap_ptr_at a mv ->w2n mv<=w2n heap_limit ->reached msg_node a aa_node sn ->
child_run aa_node sn aa_cont s1 ->heap_ptr_at sn tab ->
(forall tx r,has_word a(strlit "tx")tx ->w2n tx+160<=w2n mv ->gas_cell a tx 152=Word r ->gas_cell s1 mv 24=Word r) /\
FLOOKUP(locals s1)(strlit "tx")=FLOOKUP(locals a)(strlit "tx") /\w2n mv+176<=w2n tab<=w2n heap_limit /\
forall x,w2n x+8<=w2n mv ->memory s1 x=memory a x.
Proof. intros M H L At Edge Tab;exact(proj2(warm_binding_message_fields a sn s1 mv tab M H L At Edge Tab)). Qed.
Lemma warm_binding_older_words {F}(a sn s1:state 64 F) mv tab:
mapped a ->heap_ptr_at a mv ->w2n mv<=w2n heap_limit ->reached msg_node a aa_node sn ->
child_run aa_node sn aa_cont s1 ->heap_ptr_at sn tab ->
FLOOKUP(locals s1)(strlit "tx")=FLOOKUP(locals a)(strlit "tx") /\w2n mv+176<=w2n tab<=w2n heap_limit /\
forall x,w2n x+8<=w2n mv ->memory s1 x=memory a x.
Proof. intros M H L At Edge Tab;exact(proj2(warm_binding_target_words a sn s1 mv tab M H L At Edge Tab)). Qed.
End Qz1e05.

Module Qz1e06.
Import alignment.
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
Import Qz1e Qz81 Qz318 Qz44a Qz18 Qz608 Qz44f Qz44e Qz41a Qz453 Qz44d Qz44b Qz1253 Qz1014 Qz1254 Qz3b8 Qz4f9 Qz1 Qz5 Qz3 Qz67 Qz4f Qz2ef Qz8f Qz2ac.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Qz7 Qz624 Qz625 Qz927 Qz1c3 Qzfdf Qz3ab Qz7c1 Qz31e Qz3ae Qz3ac Qz2db Qz23 Qz450 Qze1 Qze3 Qz55 Qz382 Qz31b.
Import Qz13a3 Qz1256 Qz44f Qz41a Qz44e.
Import Qz784 Qz1dd0 Qz1dd7 Qz1dd6 Qz19d2 Qz1dcf Qz159 Qz670 Qz1dd9 Qz15e7 Qz1615 Qze50 Qzf7 Qz19ce Qz161e Qz161d Qze0 Qzfc Qz150 Qz1744 Qz63 Qz5d5.
Import Qz15c7 Qz15e6 Qz1df1 Qz1df2 Qz1def Qz1ddb Qzad2 Qzb04 Qz1dec Qz1df9 Qz17c Qz1623.
Import Qz1dfb Qz1dfe Qz6fb Qz1dfc Qz19be Qz19bf Qz5a4 Qz6a4 Qz148f Qz4a.
Import Qzd4 Qz1e05.
Import extra.
Definition warming_recipient_value {F}(s:state 64 F)(tab r:word 64):=
(forall u:state 64 F,FLOOKUP(locals u)(strlit "tx")=FLOOKUP(locals s)(strlit "tx") ->memaddrs u=memaddrs s ->
(forall x,88<=w2n x ->w2n x+8<=w2n tab ->memory u x=memory s x) ->eval u(tx_load 152)=Some(ValWord r)) /\
(r<>n2w 0 ->88<=w2n r /\w2n r+20<=w2n tab).

Definition warming_recipient {F}(s:state 64 F)(tab:word 64):=exists r,warming_recipient_value s tab r.

Theorem warming_recipient_from_message_key {F}(a sn s1:state 64 F)mv tab tx key:
mapped a ->heap_ptr_at a mv ->w2n mv<=w2n heap_limit ->reached msg_node a aa_node sn ->
child_run aa_node sn aa_cont s1 ->heap_ptr_at sn tab ->
has_word a(strlit "tx")tx ->aligned 3 tx ->w2n sponge_frontier<=w2n tx ->w2n tx+160<=w2n mv ->
gas_cell a tx 152=panSem.Word key ->(key=n2w 0 \/w2n sponge_frontier<=w2n key /\w2n key+20<=w2n tx) ->
warming_recipient_value s1 tab key.
Proof.
intros M H L At Edge Tab Tx Al Floor Fit Old Bounds.
destruct(warm_binding_older_words a sn s1 mv tab M H L At Edge Tab)as(Names & Room & Keep).
assert(Off:w2n(tx+n2w 152)%w=w2n tx+152)by(apply frame_slot_offset;pose proof(w2n_lt mv);lia).
change(w2n sponge_frontier)with 2701132496 in Floor,Bounds.
split;[|intros Nz;destruct Bounds as[Z|[Lo Hi]];[contradiction|lia]].
intros u Name Dom Words.
assert(D:memaddrs u(tx+n2w 152)%w).
{ rewrite Dom,(proj2(path_mapped _ _ _ _ M(reached_child _ _ _ _ _ _ At Edge))).
apply(fresh_word_domain tx 152);[unfold sourceBase;lia|reflexivity|change scratchStart with 2952790016;change(w2n heap_limit)with 2952790016 in L;lia|exact Al]. }
cbn[tx_load eval extra.OPT_MMAP];rewrite Name,Names,Tx.
change(mem_load One (tx+(n2w 152+n2w 0))%w (memaddrs u)(memory u)(structs u)=Some(ValWord key)).
rewrite(proj1 WORD_ADD_0);cbn[mem_load mem_load_f];destruct(classical_dec _)as[Yes|No];[|contradiction].
rewrite(Words (tx+n2w 152)%w ltac:(lia) ltac:(lia)),(Keep (tx+n2w 152)%w ltac:(lia));unfold gas_cell in Old;rewrite Old;reflexivity.
Qed.




Definition environment_recipient_seed {F}(e:state 64 F):=exists tx key h,
has_word e(strlit "tx")tx /\aligned 3 tx /\w2n sponge_frontier<=w2n tx /\heap_ptr_at e h /\
w2n tx+160<=w2n h /\gas_cell e tx 152=panSem.Word key /\
(key=n2w 0 \/w2n sponge_frontier<=w2n key /\w2n key+20<=w2n tx).
Example environment_tx_slot:spine_slot mark_msg(strlit "tx")environment_allocation=true.
Proof. vm_compute;reflexivity. Qed.

Definition environment_recipient_value {F}(e:state 64 F)(key:word 64):=
(key=n2w 0 \/sourceBase<=w2n key) /\
forall tx,has_word e(strlit "tx")tx ->gas_cell e tx 152=panSem.Word key.

Theorem warming_target_from_environment {F}(start e a sn s1:state 64 F)mv tab:
mapped start ->base_addr start=n2w sourceBase ->reached Qz1e.entry_call start environment_allocation e ->
caller_path mark_msg msg_node a environment_allocation e ->heap_ptr_at a mv ->w2n mv<=w2n heap_limit ->
(forall h,heap_ptr_at e h ->w2n h<=w2n mv) ->environment_recipient_seed e ->
reached msg_node a aa_node sn ->child_run aa_node sn aa_cont s1 ->heap_ptr_at sn tab ->warming_recipient s1 tab /\
seeded_recipient s1 mv(environment_recipient_value e).
Proof.
intros M B At Path H Lim Bound (tx & key & h & Tx & Al & Floor & Old & Room & Cell & K) Sn Edge Tab.
pose proof(path_mapped _ _ _ _ M At)as Me;pose proof(cut_path_reaches _ _ _ _ _ Path)as R.
pose proof(Bound h Old)as Grow.
assert(Named:has_word a(strlit "tx")tx).
{ unfold has_word;rewrite(spine_slot_sound _ _ _ _ _ _ Path environment_tx_slot);exact Tx. }
assert(Value:gas_cell a tx 152=panSem.Word key).
{ unfold gas_cell in *;rewrite(environment_message_word e a h _ _ _ Me Old ltac:(lia)
(initialized_environment_sponge start e M B At) Path);[exact Cell| |];
rewrite frame_slot_offset by(pose proof(w2n_lt h);lia);lia. }
pose proof(path_mapped _ _ _ _ Me R)as Ma.
pose proof(warming_recipient_from_message_key a sn s1 mv tab tx key Ma H Lim Sn Edge Tab Named Al Floor ltac:(lia) Value K)as W.
split;[exists key;exact W|].
exists key;split;[exact(proj1(warm_binding_target_words a sn s1 mv tab Ma H Lim Sn Edge Tab)tx key Named ltac:(lia) Value)|].
split;[exact(proj1 W s1 eq_refl eq_refl (fun x _ _=>eq_refl))|].
split;[|intros other No;unfold has_word in Tx,No;rewrite Tx in No;injection No as <-;exact Cell].
destruct K as[Z|[Above _]];[now left|right;change(w2n sponge_frontier)with 2701132496 in Above;unfold sourceBase;lia].
Qed.
Theorem warming_recipient_from_environment {F}(start e a sn s1:state 64 F)mv tab:
mapped start ->base_addr start=n2w sourceBase ->reached Qz1e.entry_call start environment_allocation e ->
caller_path mark_msg msg_node a environment_allocation e ->heap_ptr_at a mv ->w2n mv<=w2n heap_limit ->
(forall h,heap_ptr_at e h ->w2n h<=w2n mv) ->environment_recipient_seed e ->
reached msg_node a aa_node sn ->child_run aa_node sn aa_cont s1 ->heap_ptr_at sn tab ->warming_recipient s1 tab.
Proof.
intros M B At Path H Lim Bound Seed Sn Edge Tab.
exact(proj1(warming_target_from_environment start e a sn s1 mv tab M B At Path H Lim Bound Seed Sn Edge Tab)).
Qed.
End Qz1e06.

Module Qz1e07.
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
Import Qz1e Qz81 Qz318 Qz44a Qz18 Qz608 Qz44f Qz44e Qz41a Qz453 Qz44d Qz44b Qz1253 Qz1014 Qz1254 Qz3b8 Qz4f9 Qz1 Qz5 Qz3 Qz67 Qz4f Qz2ef Qz8f Qz2ac.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Qz7 Qz624 Qz625 Qz927 Qz1c3 Qzfdf Qz3ab Qz7c1 Qz31e Qz3ae Qz3ac Qz2db Qz23 Qz450 Qz17c Qze1 Qze3 Qz55 Qz382 Qz31b.
Import Qz13a3 Qz1256 Qz44f Qz41a Qz44e.
Import Qz784 Qz1dd0 Qz1dd7 Qz1dd6 Qz19d2 Qz1dcf Qz159 Qz670 Qz1dd9 Qz15e7 Qz19bf Qz1623 Qz1615 Qze50 Qzf7 Qz19ce Qz161e Qz161d Qze0 Qzfc Qz150 Qz1744 Qz63 Qz5d5.
Definition warming_listed_rows {F}(a:state 64 F):=forall sn s1 tab,reached msg_node a aa_node sn ->child_run aa_node sn aa_cont s1 ->heap_ptr_at sn tab ->
(exists nalv,FLOOKUP(locals s1)(strlit "nal")=Some(ValWord nalv) /\w2n nalv+1<9223372036854775808 /\
forall(s:state 64 F)j,(forall y,y<>strlit "i" ->FLOOKUP(locals s)y=FLOOKUP(locals s1)y) ->
(forall x,contained_word(n2w 88)(w2n tab-w2n(n2w 88:word 64))x ->memory s x=memory s1 x) ->memaddrs s=memaddrs s1 ->
has_word s(strlit "i")(n2w j) ->j<w2n nalv+1 ->
exists kv,eval s address_key=Some(ValWord kv) /\w2n(n2w 88:word 64)<=w2n kv /\w2n kv+20<=w2n tab).

Definition warming_key_count {F}(a:state 64 F):=exists k,has_word a(strlit "nkeys")(n2w k) /\k<=92274688.
Definition warming_anchor_inputs {F}(a:state 64 F):=warming_key_count a /\warming_listed_rows a.

Definition warming_row_inputs {F}(a:state 64 F):=forall sn s1 tab,reached msg_node a aa_node sn ->child_run aa_node sn aa_cont s1 ->heap_ptr_at sn tab ->
(exists nalv,FLOOKUP(locals s1)(strlit "nal")=Some(ValWord nalv) /\w2n nalv+1<9223372036854775808 /\
forall(s:state 64 F)j,(forall y,y<>strlit "i" ->FLOOKUP(locals s)y=FLOOKUP(locals s1)y) ->
(forall x,contained_word(n2w 88)(w2n tab-w2n(n2w 88:word 64))x ->memory s x=memory s1 x) ->memaddrs s=memaddrs s1 ->
has_word s(strlit "i")(n2w j) ->j<w2n nalv+1 ->
exists kv,eval s address_key=Some(ValWord kv) /\w2n(n2w 88:word 64)<=w2n kv /\w2n kv+20<=w2n tab) /\
(exists r,(forall u:state 64 F,FLOOKUP(locals u)(strlit "tx")=FLOOKUP(locals s1)(strlit "tx") ->memaddrs u=memaddrs s1 ->
(forall x,88<=w2n x ->w2n x+8<=w2n tab ->memory u x=memory s1 x) ->eval u(tx_load 152)=Some(ValWord r)) /\
(r<>n2w 0 ->88<=w2n r /\w2n r+20<=w2n tab)).

Example ordinary_message_cuts:
first_before mark_msg process_message_binding(transaction_after_fresh false)=Some msg_node /\
first_before environment_mark mark_msg(transaction_after_fresh false)=Some environment_allocation.
Proof. vm_compute;split;reflexivity. Qed.
Import Qz1dda Qz1656 Qz1643 Qz785 Qz1ddb.
Import Qz1dfa Qzad2 Qz17c Qz1393.
Import Qz19d1 Qz1e06.
Import Qz1e05 Qzd4.

Definition warming_origin {F}(e site:state 64 F)(msg:word 64):=
exists a,caller_path mark_msg msg_node a environment_allocation e /\
reached msg_node a invoke_message site /\ mapped a /\ heap_ptr_at a msg /\
w2n msg<=w2n heap_limit /\ (forall h,heap_ptr_at e h ->w2n h<=w2n msg) /\
warming_header_transfer a site msg /\ warming_word_transfer a site msg /\
exists reg bank available,gas_cell site msg 40=Word reg /\gas_cell site msg 48=Word bank /\
has_word a(strlit "execution_gas")available /\w2n reg+w2n bank=w2n available /\w2n reg<=16777216.

Definition warmed_message_at_environment {F}(e site:state 64 F):=
forall fence,heap_ptr_at e fence ->environment_recipient_seed e ->exists msg first,
has_word site(strlit "m")msg /\warmed_message_tables site msg fence first /\warmed_recipient site msg(environment_recipient_value e) /\warming_origin e site msg.

Definition warming_state_frame {F}(e site:state 64 F):=
(exists eh top,heap_ptr_at e eh /\heap_ptr_at site top /\w2n eh<=w2n top<=w2n heap_limit) /\
reached environment_allocation e invoke_message site /\memaddrs site=memaddrs e /\be site=be e /\
forall key,key=strlit "ts" \/List.In key decoder_catalog_globals ->FLOOKUP(globals site)key=FLOOKUP(globals e)key.
End Qz1e07.

Module Qz1e08.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Parameters.
Import Qz15e4 Qz114a Qz118d Qz1180 Qz118b Qz111f Qz8b7 Qz116d Qz16ac Qz114d Qz1136 Qz16af Qz17fd Qz170a Qz1709 Qz15b3 Qz1395 Qze97 Qzd65 Qzf0d Qzc08 Qze99 Qz15bc Qzd60 Qz159 Qz81 Qz1 Qz18 Qz2ac Qz114e Qzd5a Qzc06 Qz107e Qz8f2 Qzd64 Qz118e Qz4f Qz670 Qzd4 Qzc0c Qz1147 Qze98 Qz19d1 Qzc09 Qz6f5 Qz15b5.
Open Scope N_scope.

Definition warm_row_floor {F}(s:state 64 F)msg (fence:word 64):=
forall i,i=152 \/i=160 ->w2n fence<=w2n(load_table(memory s)msg i).

Lemma warmed_rows_above_fence {F}(s:state 64 F)msg fence first:
warmed_message_tables s msg fence first ->warm_row_floor s msg fence.
Proof.
intros(top & rows & Ptr & A & High & Low & M & End & Warm & Gr & ND & Bound) i I.
inversion Warm as[|a r aa rs R Tail];subst;inversion Tail as[|b q bb qs Q Nil];subst;inversion Nil;subst.
destruct R as((_ & R) & _);destruct Q as((_ & Q) & _).
change(gas_cell s msg 152=Word(table_address r))in R;change(gas_cell s msg 160=Word(table_address q))in Q.
unfold load_table,gas_cell in *;destruct I as[->| ->];[rewrite R;cbn;specialize(Bound r (or_introl eq_refl))|
rewrite Q;cbn;specialize(Bound q (or_intror(or_introl eq_refl)))];lia.
Qed.

Lemma warm_row_addresses_above {F}(s:state 64 F)msg fence ws:
warm_row_floor s msg fence ->List.Forall2(represents_block_row s msg)message_access_rows ws ->
forall r,List.In r ws ->w2n fence<=w2n(table_address r).
Proof.
intros Floor Warm.
inversion Warm as[|a r aa rs R Tail];subst;inversion Tail as[|b q bb qs Q Nil];subst;inversion Nil;subst.
destruct R as((_ & R) & _);destruct Q as((_ & Q) & _).
change(gas_cell s msg 152=Word(table_address r))in R;change(gas_cell s msg 160=Word(table_address q))in Q.
intros item [<-|[<-|[]]];[specialize(Floor 152(or_introl eq_refl))|specialize(Floor 160(or_intror eq_refl))];
unfold load_table,gas_cell in *;[now rewrite R in Floor|now rewrite Q in Floor].
Qed.

Lemma runtime_warm_catalog_above_fence {F}(s:state 64 F)hp parts records zones msg fence first bs tx owns:
runtime_tables_owning s bs tx msg fence first owns ->heap_ptr_at s hp ->
catalog_protected_region parts records zones fence (w2n hp-w2n fence) ->warm_row_floor s msg fence ->
catalog_warm_rows s hp parts records zones msg.
Proof.
intros(h & os & fs & ws & H & Al & High & Bs & Tx & Low & M & End & Bg & Tg & Rows & Tr & Warm & Gr & _) Ptr Slab Floor.
unfold heap_ptr_at in H,Ptr;rewrite Ptr in H;injection H as <-.
split;[apply(protected_inside_region _ _ _ _ _ _ _ Slab);lia|exists ws;split;[exact Warm|]].
pose proof(warm_row_addresses_above s msg fence ws Floor Warm)as Bound.
intros r I;pose proof(proj1(proj1 Gr r(in_or_app _ _ _ (or_intror I))))as Ready;split;[exact Ready|].
intros p n Seg;apply(protected_inside_region _ _ _ _ _ _ _ Slab).
- pose proof(Bound r I);pose proof(reusable_table_start s hp r p n Ready Seg);lia.
- destruct Ready as(Base & Width & Wide & Live);pose proof(reusable_table_contents_segments s hp _ _ _ _ Live Base Wide p n Seg);lia.
Qed.

Theorem register_ordinary_scan {F}(s:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns:
runtime_tables_owning s bs tx msg fence first owns ->owns packet bytes ->w2n fence<=w2n packet ->
bounded_scan_catalog s bs pl rows n bo arr tx log buf cell dir floor fence packet bytes ->
warm_row_floor s msg fence ->
registered_scan_tables s bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns.
Proof.
intros Tables Own Gap (hp & parts & records & zones & old & fresh & index & H & Dir & B & T & Group & Strong & Sep & Name & Width & Start & Ready & Apart & Scratch & Safe & Floor & Bound & Regions & (Reads & Zones) & IX) Heat.
pose proof Tables as(h & os & fs & ws & Ptr & Al & Max & Bl & Tx & Fence & After & Top & _ & _ & _ & _ & _ & _ & _ & Fits).
unfold heap_ptr_at in Ptr,H;rewrite H in Ptr;injection Ptr as <-.
set(more:=protect_early_region parts fence (w2n hp-w2n fence)).
destruct(protect_catalog_later_region s hp dir parts records zones fence (w2n hp-w2n fence) Dir (proj1 Reads) Zones ltac:(lia) ltac:(lia) ltac:(lia))as(D & Slab).
assert(Ret:forall p len,catalog_protected_region parts records zones p len ->catalog_protected_region more records zones p len)
by(intros p len R;exact(retain_catalog_region _ _ _ _ _ _ _ R)).
split;[exact Tables|exists hp,more,records,zones,old,fresh,index].
do 18(split;[shelve|]). Unshelve. all:try assumption.
- intros r I p len S;apply Ret;exact(Sep r I p len S).
- intros p len S;apply Ret;exact(Safe p len S).
- destruct Regions as(Bs & TxR & Ce & Bu & Ky);exact(conj(Ret _ _ Bs)(conj(Ret _ _ TxR)(conj(Ret _ _ Ce)(conj(Ret _ _ Bu)(Ret _ _ Ky))))).
- split;[apply(protected_inside_region _ _ _ _ _ _ _ Slab);specialize(Fits packet bytes Own);lia|].
exact(runtime_warm_catalog_above_fence s hp more records zones msg fence first bs tx owns Tables H Slab Heat).
Qed.

Import Qz118d Qz1156 Qz1394.
Theorem ordinary_catalog_from_allocation {F}(e s:state 64 F)bs pl rows n bo arr tx log buf cell dir floor fence top packet bytes:
mapped e ->active_block_transaction_tables e bs pl rows n bo arr tx log(BuilderKeyBuffer buf) ->
withdrawal_scan_catalog e bs pl rows n bo arr tx log buf cell dir floor ->
w2n bs<=w2n arr+128 ->w2n bs<=floor ->heap_ptr_at e fence ->heap_ptr_at s top ->aligned 3 top ->
w2n fence<=w2n top<=w2n heap_limit ->memaddrs s=memaddrs e ->be s=be e ->
(forall x,w2n bs<=w2n x ->w2n x+8<=w2n fence ->memory s x=memory e x) ->
(forall k,List.In k [strlit "bs";strlit "ts";strlit "bal_accounts";builder_index_name false] ->
FLOOKUP(globals s)k=FLOOKUP(globals e)k) ->w2n fence<=w2n packet ->
bounded_scan_catalog s bs pl rows n bo arr tx log buf cell dir floor fence packet bytes.
Proof.
intros M Group (h & seg & rec & zones & Dir & Snap & Ix & Floor & Bound & Regions)
Order Below H T A Span Dom Byte Keep Names Gap.
pose proof(eq_trans(eq_sym(proj1 Dir))H)as E;injection E as <-.
destruct(scan_catalog_above_block_parts e s bs pl rows n bo arr tx log buf dir floor h top seg rec zones
M Group Dir Snap Ix Floor Below (proj1 Dir) T A Span Dom Byte Keep Names)as(D & S & I & Pieces).
assert(Reads:catalog_reads_before s top dir seg rec zones(w2n h)).
{ destruct Snap as(os & fs & Block & Tx & Full & _).
destruct(Ix h os fs (proj1 Dir) Block Tx Full)as(index & Global & _ & Low & Ready & _).
apply(catalog_reads_before_frame e s h top dir seg seg rec zones (w2n h) index
Dir (catalog_reads_before_frontier e h dir seg rec zones (w2n h) Dir (N.le_refl _)) Pieces Global
(Names _ (or_intror(or_intror(or_intror(or_introl eq_refl))))) Ready).
destruct Ready as(Base & Width & Wide & Content);split;[exact Base|split;[exact Width|split;[exact Wide|]]].
apply(table_contents_frame e s h top _ _ _ (table_lanes index) _ Content (proj1 Span) Width eq_refl Dom Byte).
intros b len a Seg [Lo End];pose proof(instance_span e h index b len (conj Base(conj Width(conj Wide Content))) Seg).
apply Keep;lia. }
destruct S as(old & fresh & B & Tr & Full & Sep).
destruct(I top old fresh T B Tr Full)as(index & Name & Width & Low & Ready & Apart & Scratch & Safe).
exists top,seg,rec,zones,old,fresh,index.
split;[exact T|split;[exact D|split;[exact B|split;[exact Tr|split;[exact(seed_runtime_group s top _ _ Full)|]]]]].
split;[intros r In _;exact(proj1(proj1 Full r In))|].
split;[exact Sep|split;[exact Name|split;[exact Width|split;[exact Low|split;[exact Ready|split;[exact Apart|split;[exact Scratch|split;[exact Safe|split;[exact Floor|split;[lia|split;[exact Regions|]]]]]]]]]]].
split.
- split;[exact Reads|exact(catalog_limit _ _ _ _ _ (proj2(proj2(proj2(proj2(proj2 Dir))))))].
- intros b len Seg;left;pose proof(proj2 Reads index Name Ready b len Seg);lia.
Qed.

Import Qz1e07 Qz1393 Qz44f Qzddd Qz4a.
Import Qz170b.

Lemma bounded_scan_index_separation {F}(s:state 64 F)bs pl rows n bo arr tx log buf ws dir floor fence packet bytes msg first owns:
bounded_scan_catalog s bs pl rows n bo arr tx log buf ws dir floor fence packet bytes ->
runtime_tables_owning s bs tx msg fence first owns ->warm_row_floor s msg fence ->index_message_separation s msg.
Proof.
intros(h & parts & records & zones & old & fresh & ix & H & Dir & Bl & Tr & G & Strong & Sep & Name & Width & Order & Ready & Apart & Scratch & Safe & Floor & Bound & Regions & (Reads & Zones) & IX)
(_ & _ & _ & _ & _ & _ & _ & _ & _ & Fence & _) Heat hp index Ptr Nm Ri b len Seg.
unfold heap_ptr_at in Ptr,H;rewrite H in Ptr;injection Ptr as <-.
pose proof(proj2 Reads index Nm Ri b len Seg)as End;split;[left;lia|].
intros warm r p k Warm In R Piece;left.
pose proof(warm_row_addresses_above s msg fence warm Heat Warm r In).
pose proof(reusable_table_start s _ r p k R Piece);lia.
Qed.

Definition wrapper_scan_seed {F}(site:state 64 F)bs pl rows n bo arr tx log buf ws dir floor fence:=
forall en packet stop msg first owns,
warmed_message_tables site msg fence first ->table_heap_frame site en packet stop ->
(forall k,List.In k [strlit "bal_accounts";builder_index_name false] ->FLOOKUP(globals en)k=FLOOKUP(globals site)k) ->
runtime_tables_owning en bs tx msg fence first owns ->owns packet(w2n stop-w2n packet) ->
registered_scan_tables en bs pl rows n bo arr tx log buf ws dir floor packet(w2n stop-w2n packet)msg fence first owns /\
index_message_separation en msg /\
bounded_scan_catalog en bs pl rows n bo arr tx log buf ws dir floor fence packet(w2n stop-w2n packet) /\
w2n pl+64<=w2n msg /\w2n bo+72<=w2n msg.

Theorem warmed_wrapper_scan_seed {F}(e site:state 64 F)bs pl rows n bo arr tx log buf ws dir floor fence:
mapped e ->warming_state_frame e site ->
(forall h x,heap_ptr_at e h ->w2n sponge_frontier<=w2n x ->w2n x+8<=w2n h ->memory site x=memory e x) ->
active_block_transaction_tables e bs pl rows n bo arr tx log(BuilderKeyBuffer buf) ->
withdrawal_scan_catalog e bs pl rows n bo arr tx log buf ws dir floor ->heap_ptr_at e fence ->
w2n sponge_frontier<=w2n bs ->w2n bs<=w2n arr+128 ->w2n arr+128<=floor ->
wrapper_scan_seed site bs pl rows n bo arr tx log buf ws dir floor fence.
Proof.
intros M ((f & h & Fp & Hp & Span) & Path & Dom & Byte & Globals) Words Group Scan Fence Sponge Ord Floor
en packet stop msg first owns Warm Frame Keys Runtime Owned.
destruct Frame as[Heap Top Al Size BG TG DomEn ByteEn Older].
pose proof(eq_trans(eq_sym Fp)Fence)as E;injection E as <-.
pose proof(eq_trans(eq_sym Hp)Heap)as E;injection E as ->.
assert(C:bounded_scan_catalog en bs pl rows n bo arr tx log buf ws dir floor f packet(w2n stop-w2n packet)).
{ refine(ordinary_catalog_from_allocation e en _ _ _ _ _ _ _ _ _ _ _ _ f stop packet _ M Group Scan Ord
ltac:(lia) Fp Top Al ltac:(lia) (eq_trans DomEn Dom)(eq_trans ByteEn Byte) _ _ ltac:(lia)).
- intros x B End;rewrite Older by lia;apply(Words f x Fp);lia.
- intros k [<-|[<-|[<-|[<-|[]]]]];[rewrite BG|rewrite TG|rewrite(Keys _ (or_introl eq_refl))|
rewrite(Keys _ (or_intror(or_introl eq_refl)))];apply Globals;cbn[List.In decoder_catalog_globals];tauto. }
assert(Heat:warm_row_floor en msg f).
{ intros i Off;pose proof(warmed_rows_above_fence site msg f first Warm i Off)as K.
destruct Warm as(top & warm & Ptr & A & High & Low & Before & Bound & _).
pose proof(eq_trans(eq_sym Ptr)Heap)as E;injection E as <-.
unfold load_table in *;rewrite Older;[exact K|destruct Off as[->| ->];rewrite frame_slot_offset by(pose proof(w2n_lt top);lia);lia]. }
split;[exact(register_ordinary_scan en _ _ _ _ _ _ _ _ _ _ _ _ packet _ msg f first owns Runtime Owned ltac:(lia) C Heat)|].
split;[exact(bounded_scan_index_separation en _ _ _ _ _ _ _ _ _ _ _ _ f packet _ msg first owns C Runtime Heat)|split;[exact C|]].
destruct Group as(h & old & fresh & Ptr & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Fits).
pose proof(eq_trans(eq_sym Ptr)Fp)as E;injection E as <-.
destruct Runtime as(_ & _ & _ & _ & _ & _ & _ & _ & _ & Limit & _).
assert(Pl:w2n pl+64<=w2n h)by(apply(proj2(proj2(Fits pl 64 ltac:(left;right;left;auto))))).
assert(Bo:w2n bo+72<=w2n h)by(apply(proj2(proj2(Fits bo 72 ltac:(left;right;right;right;left;left;right;left;auto))))).
split;lia.
Qed.

Lemma wrapper_scan_after_open {F}(site en after:state 64 F)bs pl rows n bo arr tx log buf ws dir floor fence msg first packet stop hp owns:
wrapper_scan_seed site bs pl rows n bo arr tx log buf ws dir floor fence ->
warmed_message_tables site msg fence first ->table_heap_frame site en packet stop ->table_heap_frame en after hp hp ->
(forall k,List.In k [strlit "bal_accounts";builder_index_name false] ->FLOOKUP(globals en)k=FLOOKUP(globals site)k) ->
(forall k,List.In k [strlit "bal_accounts";builder_index_name false] ->FLOOKUP(globals after)k=FLOOKUP(globals en)k) ->
runtime_tables_owning after bs tx msg fence first owns ->owns packet(w2n stop-w2n packet) ->
(registered_scan_tables after bs pl rows n bo arr tx log buf ws dir floor packet(w2n stop-w2n packet)msg fence first owns /\
index_message_separation after msg) /\w2n pl+64<=w2n msg /\w2n bo+72<=w2n msg.
Proof.
intros Seed Warm [P End Al Span B T D Byte Old] [Start Top Al2 Span2 B2 T2 D2 Byte2 Old2] K J Gr Owned.
pose proof(eq_trans(eq_sym Start)End)as E;injection E as <-.
assert(Frame:table_heap_frame site after packet hp).
{ constructor;try assumption;try congruence;intros a Small;rewrite Old2 by lia;exact(Old a Small). }
destruct(Seed after packet hp msg first owns Warm Frame (fun k I=>eq_trans(J k I)(K k I)) Gr Owned)
as(Scan & Ix & Bounded & Pl & Bo).
exact(conj(conj Scan Ix)(conj Pl Bo)).
Qed.
End Qz1e08.

Module Qz1e09.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qzddd Qzd4 Qz4a.
Open Scope N_scope.

Import Qz19d1 Qze97 Qzc08 Qze96 Qzc06 Qz670 Qz159 Qzd65 Qzd60 Qz6a4 Qz4f.
Definition ordinary_warm_target {F}(en:state 64 F)msg tab:=
gas_cell en msg 152=Word tab /\gas_cell en tab 72=Word(n2w 0).

Definition bounded_warm_target {F}(s:state 64 F)msg (hp:word 64):=
exists tab,ordinary_warm_target s msg tab /\w2n msg+176<=w2n tab /\w2n msg+176<=w2n hp /\w2n tab+88<=w2n hp.
Theorem warmed_free_head {F}(s:state 64 F)msg fence first hp:
warmed_message_tables s msg fence first ->heap_ptr_at s hp ->bounded_warm_target s msg hp.
Proof.
intros(top & rows & Ptr & A & Max & Floor & Msg & Bound & Bind & Group & Unique & Older) H.
unfold heap_ptr_at in Ptr,H;rewrite H in Ptr;injection Ptr as <-.
inversion Bind as[|spec item tail rest Fields Rest];subst.
destruct Fields as((_ & Slot) & _);change(gas_cell s msg 152=Word(table_address item))in Slot.
destruct(proj1(proj1 Group item (or_introl eq_refl)))as(L & Width & Wide & Live).
pose proof(table_contents_segments _ _ _ _ _ _ Live L Wide (table_address item)88 (or_introl(conj eq_refl eq_refl)))as Size.
pose proof(Older item (or_introl eq_refl))as FloorTab.
exists(table_address item);split;[exact(conj Slot (table_contents_free_head _ _ _ _ _ _ Live))|lia].
Qed.
Theorem bounded_warm_target_frame {F}(s t:state 64 F)msg hp stop:
bounded_warm_target s msg hp ->table_heap_frame s t hp stop ->bounded_warm_target t msg stop.
Proof.
intros(tab & (Slot & Head) & FloorTab & Msg & Tab) Frame;pose proof(table_heap_span _ _ _ _ Frame)as Range.
exists tab;split;[|lia];unfold ordinary_warm_target,gas_cell in *;split;rewrite(table_older_words _ _ _ _ Frame);
try assumption;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
Qed.
End Qz1e09.

Module Qz1e0a.
Import Qz4a.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz1e Qze1 Qz81 Qz54 Qze3 Qz18 Qz3b4 Qz899 Qz8af Qzf7 Qz1da Qz13b3 Qz1d2a Qz15c3 Qzf0d Qz15bc Qz1394 Qzd65 Qzd62 Qz8b7 Qz1620 Qz159 Qz15b0 Qz15be Qzd4 Qz2ac Qz4a Qzddd Qz140e Qz4f Qz5d5 Qz1dc1 Qz23 Qz3 Qz5 Qz1.
Import Qz1e08 Qz16af Qz170b Qz19d1 Qz1dc2 Qz107e Qz63 Qz6a5 Qzc08 Qzd60 Qze97 Qze99 Qze11 Qz15bf.
Import Qz1d30.
Import Qz1e09.
Open Scope N_scope.

Section RegisteredTail.
Context {F:Type}.
Variables (start:state 64 F) (lower:N) (bo arr pl rows n bs ws:word 64).
Local Abbreviation regions tx log buf fence first:=
(fun b len=>message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len \/
(b=bo /\ len=receipt_region_size bo arr)).

Definition scan_child_tail_for msg tx log buf dir floor fence first (base:word 64->N->Prop)(watch:word 64->Prop):=forall after last frame packet stop,
let owns:=add_interval base packet stop in
let registered:=fun s=>runtime_tables_owning s bs tx msg fence first owns /\
runtime_registered_packet s bs pl rows n bo arr tx log buf ws dir floor packet(w2n stop-w2n packet) in
wrapper_packet_origin start lower process_child_tail after msg packet ->
reached Qz1e.entry_call start process_child_tail after ->
evaluate(process_child_tail,after)=(Some(panSem.Return(ValWord frame)),last) ->lower<=clock last ->
(exists rec,FLOOKUP(globals after)(strlit "cur_cont")=Some(ValWord rec) /\scratchStart<=w2n rec /\w2n rec+24<dimword 64) ->
has_word after(strlit "child")frame ->has_word after(strlit "msg")msg ->
opened_child_layout after frame ->captured_frame_packet after frame ->gas_cell after frame 112=panSem.Word msg ->
message_warm_handle after frame msg ->w2n msg+176<=w2n packet ->w2n packet+96<=w2n stop ->
(registered_scan_tables after bs pl rows n bo arr tx log buf ws dir floor packet(w2n stop-w2n packet)msg fence first owns /\index_message_separation after msg) ->
w2n pl+64<=w2n msg ->w2n bo+72<=w2n msg ->(w2n arr+128<=w2n buf /\w2n buf+64<=w2n tx /\w2n arr+128<=floor) ->ordinary_recipient_cells after msg bs ->bounded_warm_target after msg stop ->registered after ->
registered last /\forall a,watch a ->memory last a=memory after a.


End RegisteredTail.

Theorem ordinary_registered_process_for input ctxt s0 k lower bo arr pl rows n bs ws:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
forall site ls msg tx log buf dir floor fence first (base:word 64->N->Prop)(watch:word 64->Prop),
scan_child_tail_for start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first base watch ->
(forall a,w2n pl+64<=w2n msg ->w2n bo+72<=w2n msg ->watch a ->w2n a+8<=w2n msg) ->
(w2n arr+128<=w2n buf /\w2n buf+64<=w2n tx /\w2n arr+128<=floor) ->wrapper_scan_seed site bs pl rows n bo arr tx log buf ws dir floor fence ->warmed_message_tables site msg fence first ->ordinary_recipient_cells site msg bs ->
registered_process_returns_at_for start lower bo arr pl rows n bs ws (set_locals ls(dec_clock site)) msg tx log buf dir floor fence first base watch.
Proof.
intros D start U P site ls msg tx log buf dir floor fence first base watch Tail Earlier ArrTx Seed Warm Recipient
en mid frame packet stop owns registered Origin Root Run Cut Named Room Span Prefix Keys Init.
assert(SiteFrame:table_heap_frame site en packet stop).
{ destruct Prefix as[Ptr Top Al End BG TG Dom Byte Older];constructor;assumption. }
assert(Owned:owns packet(w2n stop-w2n packet))by(right;auto).
refine(registered_process_return_for input ctxt s0 k lower bo arr pl rows n bs ws D U P en mid frame msg tx log buf dir floor fence first packet stop base watch
Origin Root Run Cut Named Room Span _ Init _).
{ intros hp Ptr a A;destruct(Seed en packet stop msg first owns Warm SiteFrame
(fun key I=>Keys key (or_intror(or_intror I))) (proj1 Init) Owned)as(_ & _ & _ & Pl & Bo).
pose proof(table_heap_after _ _ _ _ SiteFrame)as End;unfold heap_ptr_at in Ptr,End;rewrite Ptr in End;injection End as <-.
pose proof(Earlier a Pl Bo A);lia. }
intros after last hp Frame Names After Visit Exec Time Cur Child Msg Layout Saved Link Handle Low Fit Reg.
assert(Names2:forall key,List.In key [strlit "bal_accounts";builder_index_name false] ->FLOOKUP(globals after)key=FLOOKUP(globals en)key).
{ intros key [<-|[<-|[]]];apply Names;cbn;tauto. }
destruct(wrapper_scan_after_open site en after bs pl rows n bo arr tx log buf ws dir floor fence msg first packet stop hp owns
Seed Warm SiteFrame Frame (fun key I=>Keys key (or_intror(or_intror I))) Names2 (proj1 Reg) Owned)as(Scan & Pl & Bo).
pose proof(ordinary_recipient_cells_frame site en msg bs packet stop Recipient SiteFrame Room)as InEn.
pose proof(table_heap_after _ _ _ _ SiteFrame)as Stop;pose proof(table_heap_before _ _ _ _ Frame)as Before.
unfold heap_ptr_at in Stop,Before;rewrite Stop in Before;injection Before as <-.
pose proof(ordinary_recipient_cells_frame en after msg bs stop stop InEn Frame ltac:(pose proof(table_heap_span _ _ _ _ SiteFrame);lia))as InAfter.
pose proof(warmed_free_head site msg fence first packet Warm (table_heap_before _ _ _ _ SiteFrame))as SeedHead.
pose proof(bounded_warm_target_frame site en msg packet stop SeedHead SiteFrame)as EntryHead.
pose proof(bounded_warm_target_frame en after msg stop stop EntryHead Frame)as AfterHead.
exact(Tail after last frame packet stop After Visit Exec Time Cur Child Msg Layout Saved Link Handle Low Fit Scan Pl Bo ArrTx InAfter AfterHead Reg).
Qed.
End Qz1e0a.

Module Qz1e0b.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz1dc7 Qz1e0a Qze48 Qz4e8 Qz3d2 Qz450 Qz170f Qz170e Qz16af Qz170b Qze45 Qze97 Qz15bc Qz15bf Qz15c3 Qzf0d Qz1dc0 Qz1dc2 Qz1d2a Qzd65 Qzd62 Qz8b7 Qz1620 Qz140e Qz670 Qz8af Qz899 Qze11 Qzddd Qz159 Qzd4 Qz4a Qz4f Qze04 Qze47 Qz36e Qze01 Qze03 Qzd78 Qz8b1 Qz321 Qze0 Qz36d Qze3 Qz54 Qz55 Qz8b8 Qz81 Qze1 Qz1e Qz18 Qz5 Qz3 Qz2ac Qz1da Qz3b4 Qz1 Qz23 Qz5d5 Qze50 Qz1c7 Qz1dc1 ProtectedGlobal Qz17c Qz2b5.
Import Qz1d30.
Import Qz1e09.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Section RegisteredTail.
Context {F:Type}.
Variables (start:state 64 F) (lower:N) (bo arr pl rows n bs ws:word 64).
Local Abbreviation regions tx log buf fence first:=
(fun b len=>message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len \/
(b=bo /\ len=receipt_region_size bo arr)).

Definition ordinary_child_writer_at msg tx log buf dir floor fence first (base:word 64->N->Prop)(watch:word 64->Prop) (after last:state 64 F)(frame packet stop:word 64):=
let owns:=add_interval base packet stop in
let registered:=fun s=>runtime_tables_owning s bs tx msg fence first owns /\
runtime_registered_packet s bs pl rows n bo arr tx log buf ws dir floor packet(w2n stop-w2n packet) in
let scan:=fun s=>registered_scan_tables s bs pl rows n bo arr tx log buf ws dir floor packet(w2n stop-w2n packet)msg fence first owns /\index_message_separation s msg in
wrapper_packet_origin start lower process_child_tail after msg packet ->
reached Qz1e.entry_call start process_child_tail after ->
evaluate(process_child_tail,after)=(Some(panSem.Return(ValWord frame)),last) ->lower<=clock last ->
(exists rec,FLOOKUP(globals after)(strlit "cur_cont")=Some(ValWord rec) /\scratchStart<=w2n rec /\w2n rec+24<dimword 64) ->
has_word after(strlit "child")frame ->has_word after(strlit "msg")msg ->
opened_child_layout after frame ->captured_frame_packet after frame ->gas_cell after frame 112=panSem.Word msg ->
message_warm_handle after frame msg ->w2n msg+176<=w2n packet ->w2n packet+96<=w2n stop ->
scan after ->w2n pl+64<=w2n msg ->w2n bo+72<=w2n msg ->(w2n arr+128<=w2n buf /\w2n buf+64<=w2n tx /\w2n arr+128<=floor) ->ordinary_recipient_cells after msg bs ->bounded_warm_target after msg stop ->registered after ->
forall p en r z,
(preparation_or_driver_writer after p en frame r \/p=prep_handler /\~snapshot_matches en /\active_child en frame /\has_word en(strlit "msg")msg /\scan en /\
~(exists te,gas_cell after msg 8=Word te /\gas_cell after te 152=Word(n2w 0)) /\r=Some(panSem.Return(ValWord frame))) ->
reached process_child_tail after p en ->evaluate(p,en)=(r,z) ->lower<=clock z ->registered en ->
(registered z /\forall a,watch a ->memory z a=memory en a) /\
(p=depth_prepare ->(exists v,r=preparation_outcome true v) ->scan en ->scan z).
Definition ordinary_child_writers_for msg tx log buf dir floor fence first base watch:=forall after last frame packet stop,
ordinary_child_writer_at msg tx log buf dir floor fence first base watch after last frame packet stop.



End RegisteredTail.

Theorem ordinary_child_writers_sound input ctxt s0 k lower bo arr pl rows n bs ws:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
forall msg tx log buf dir floor fence first (base:word 64->N->Prop)(watch:word 64->Prop),
base fence(w2n first-w2n fence) ->
(forall a,w2n pl+64<=w2n msg ->w2n bo+72<=w2n msg ->watch a ->
w2n a+8<=w2n msg /\exists b len,base b len /\contained_word b len a) ->
ordinary_child_writers_for start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first base watch ->
scan_child_tail_for start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first base watch.
Proof.
intros D start U P msg tx log buf dir floor fence first base watch SlabBase Watch Writers after last frame packet stop owns registered
Origin Root Run Cut Cur Child Named Layout Saved Link Handle Room Span Scan Pl Bo ArrTx Recipient FreeHead Init.
pose proof(Writers after last frame packet stop Origin Root Run Cut Cur Child Named Layout Saved Link Handle Room Span Scan Pl Bo ArrTx Recipient FreeHead Init)as Sites.
refine(registered_child_return_for input ctxt s0 k lower bo arr pl rows n bs ws D U P after last frame msg tx log buf dir floor fence first packet stop base watch Origin Root Run Cut Cur Child Named Layout Saved Link Handle Room Span Init _ _ _).
- intros a A;destruct(proj2(Watch a Pl Bo A))as(b & len & R & Within);exists b,len;split;[left;exact R|exact Within].
- intros p en r z Kind To Ev Time Reg;exact(proj1(Sites p en r z (or_introl Kind) To Ev Time Reg)).
- intros depth finish v handler done Depth Eq Body Entry Same Msg Snap Handler RegH.
pose proof(reached_return_time _ _ _ _ Entry)as T;rewrite Run,Handler in T;cbn[snd]in T.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M Root)as Ma.
assert(Slab:owns fence(w2n first-w2n fence))by(left;exact SlabBase).
pose proof(registered_scan_same_data after depth _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Ma
(f_equal fst Eq)(f_equal snd Eq)(reached_domain _ _ _ _ Depth)(Qze50.reached_byte_order _ _ _ _ Depth) Slab Scan)as Sd.
assert(ToHeap:forall s,registered_scan_tables s bs pl rows n bo arr tx log buf ws dir floor packet(w2n stop-w2n packet)msg fence first owns ->registered s).
{ intros s (Gr & hp & parts & records & zones & old & fresh & index & H & Dir & B & Tr & G & Strong & Sep & Name & Width & Start & Ready & Apart & Scratch & Safe & Floor & Bound & Regions & (Packet & Heat) & IX).
split;[exact Gr|exists hp,parts,records,zones,old,fresh,index;do 18(split;[assumption|]);exact IX]. }
pose proof(reached_return_time _ _ _ _ Depth)as A;rewrite Run,Body in A;cbn[snd]in A.
assert(Kind:preparation_or_driver_writer after depth_prepare depth frame (preparation_outcome true v))by(left;split;[reflexivity|split;[exact Eq|exists true,v;reflexivity]]).
pose proof(proj2(Sites depth_prepare depth _ finish (or_introl Kind) Depth Body ltac:(lia)(ToHeap depth (proj1 Sd)))
eq_refl (ex_intro _ v eq_refl) Sd)as Sf.
pose proof(path_mapped _ _ _ _ Ma Depth)as Md.
assert(Sh:registered_scan_tables handler bs pl rows n bo arr tx log buf ws dir floor packet(w2n stop-w2n packet)msg fence first owns /\index_message_separation handler msg).
{ refine(registered_scan_same_data finish handler _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (mapped_preserved _ _ _ _ Body Md) _ _ _ _ Slab Sf);
[exact(f_equal (@memory _ _) Same)|exact(f_equal (@globals _ _) Same)|exact(f_equal (@memaddrs _ _) Same)|exact(f_equal (@be _ _) Same)]. }
assert(Active:active_child handler frame).
{ unfold active_child;rewrite(f_equal (@globals _ _) Same:globals handler=globals finish).
rewrite(full_globals_sound _ _ (@checked_keys_sound _ _) _ (proj1 depth_frame_keys) depth finish _ (proj1 Md) Body).
rewrite(f_equal snd Eq:globals depth=globals after);exact(proj1(proj2 Layout)). }
assert(Hmsg:has_word handler(strlit "msg")msg)by(unfold has_word;now rewrite Msg).
destruct(classic(snapshot_matches handler))as[Match|No].
2:{ assert(Auth:~(exists te,gas_cell after msg 8=Word te /\gas_cell after te 152=Word(n2w 0))).
{ intros(te & Env & Zero);apply No,Snap.
pose proof(f_equal fst Eq:memory depth=memory after)as Mem.
pose proof(f_equal snd Eq:globals depth=globals after)as Gl.
pose proof(proj1 Layout)as Rec.
assert(Cells:handler_frame_cells frame)by(apply constructor_cells;rewrite <-(proj2 Md);apply(scalar_frame_access depth frame _ Md Rec);[lia|reflexivity|lia|reflexivity]).
pose proof(proj1 Init)as(h & os & fs & ws0 & Ptr & Al & Max & _ & _ & _ & Fit & End & _).
change(w2n h<=scratchStart)in Max.
rewrite <-Gl;refine(empty_depth_keeps_journal depth finish frame msg te _ Md _ Rec Cells _ ltac:(lia) _ _ Body _);
[rewrite Gl;exact(proj1(proj2 Layout))|unfold gas_cell;now rewrite Mem|unfold gas_cell;now rewrite Mem|unfold gas_cell;now rewrite Mem|reflexivity]. }
exact(proj1(Sites prep_handler handler _ done (or_intror(conj eq_refl(conj No(conj Active(conj Hmsg(conj Sh(conj Auth eq_refl))))))) Entry Handler ltac:(lia) RegH)). }
destruct(raised_transaction_cut _ _ _ U P)as(U' & P').
destruct(matched_handler_registered_scan start handler done lower frame msg (ValWord frame) bs pl rows n bo arr tx log buf ws dir floor packet _ fence first owns
M (declaration_base _ _ _ D) U' P' (reached_trans _ _ _ _ _ _ Root Entry) ltac:(pose proof(evaluate_clock _ _ _ _ Handler);lia)
(proj1 Layout) Active Hmsg Match Handler Slab (proj1 Sh)(proj2 Sh))as((Result & _) & Words).
split;[exact(ToHeap done Result)|].
intros a Seen;apply Words;exact(proj1(Watch a Pl Bo Seen)).
Qed.
End Qz1e0b.

Module Qz1e0c.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz1789 Qz16af Qz177c Qz15b8 Qzf0d Qz18 Qz1e Qze3 Qz54 Qz2ac Qz5 Qz3 Qze1 Qz81 Qz11e5 Qz1c3 Qz8f2 Qzce7 Qz10bc Qz64f Qz629 Qzd51 Qz6fe Qz8c Qzdf7 Qz23.
Open Scope N_scope.
Local Abbreviation body := (function_body guestFn_get_code).
Import Qz184 Qzdf6 Qz8b7 Qzd65 Qze97 Qze99 Qz1083 Qz874 Qz873 Qz178a Qzefe Qz670 Qzc08 Qz8c5 Qzc0c Qzc09 Qzed2 Qz159 Qzd4 Qzc06 Qz4a Qz6a5 Qz1 Qzd62 Qze9f Qzd60 Qz6a4 Qz378.
Import lemmas.
Import Qz1395 Qze99 Qzefe Qzd5f Qz6aa Qz143c Qz102c Qzd5d.
Theorem transaction_set_keeps_warm_rows {F}(s t:state 64 F)bs tx msg fence first owns spec dst key value ret:
runtime_tables_owning s bs tx msg fence first owns ->List.In spec tx_rows ->
gas_cell s tx(record_offset spec)=Word dst ->
mapped s ->has_word s(strlit "t")dst ->has_word s(strlit "key")key ->has_word s(strlit "value")value ->
evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
forall h ws,List.Forall2(represents_block_row s msg)message_access_rows ws ->(forall r,List.In r ws ->reusable_instance_ready s h r) ->
forall r,List.In r ws ->forall b len a,instance_segments r b len ->contained_word b len a ->memory t a=memory s a.
Proof.
intros(hp & old & fresh & warm & Ptr & A & Max & BL & TL & MF & Fst & Limit & Bs & Ts & Block & Tx & Warm & Gr & ND & Bounds) Member Slot M T K V Run h ws Binding Live r InR b len a Seg Cell.
destruct(row_binding_member s tx _ _ spec Tx Member)as(pre & target & post & Fresh & ((_ & Dptr) & _)).
rewrite Slot in Dptr;injection Dptr as Addr;subst dst.
set(front:=old++pre);set(tail:=post++warm).
assert(Eq:(old++fresh)++warm=front++target::tail)by(unfold front,tail;rewrite Fresh;repeat rewrite <-app_assoc;reflexivity).
rewrite Eq in Gr,ND.
assert(Inside:forall q,List.In q warm ->List.In q(front++tail)).
{ intros q I;unfold tail;repeat rewrite in_app_iff;tauto. }
assert(Placed:forall q,List.In q warm ->List.In q(front++target::tail)).
{ intros q I;exact(proj2(middle_members front tail target q)(or_intror(Inside q I))). }
assert(Same:ws=warm)by(exact(reusable_bound_rows_agree s h hp msg _ _ _ Binding Warm Live (fun q I=>proj1(proj1 Gr q(Placed q I))))).
subst ws;pose proof(Placed r InR)as R;assert(U:List.In target(front++target::tail))by apply in_elt.
assert(Ne:table_address target<>table_address r).
{ intro E;rewrite map_app in ND;cbn[map]in ND;apply(List.NoDup_remove_2 (map table_address front)(map table_address tail)(table_address target)ND);rewrite <-map_app,E;apply in_map;exact(Inside r InR). }
destruct(proj1(proj1 Gr r R))as(Base & Width & Wide & Contents).
destruct(reusable_table_contents_segments s hp _ _ _ _ Contents Base Wide b len Seg)as(L & Size & Hi).
exact(reusable_set_segment s t hp target key value ret (proj1(proj1 Gr target U)) Ptr Max M T K V Run b len a L Size Hi
(proj1(apart_as_segments _ _)(proj2 Gr target r U R Ne) b len Seg) Cell).
Qed.
End Qz1e0c.

Module Qz1e0d.
Import Qz8b7.
Import Qz8b8.
Import Qz957.
Import Qz5d5 Qzaff Qz4a Qzb00 Qzaea.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz81 Qze1 Qze0 Qz5bf Qz17c Qz3ad Qz5c0 Qz317 Qz600 Qz5fa Qz5ff Qz382 Qz3b3 Qz1 Qz3ab Qz333 Qz3ac ProtectedGlobal Qz6ac Qz628 Qz318.
Open Scope N_scope.

Import Parameters.
Import Qz6ad Qz876 Qz877 Qz32b Qz330 Qz88f Qz8f Qz173 Qz7 Qz55 Qz8c Qz18.
Import Qze3 Qz4ff Qz32a Qz890 Qz8b9 Qz8d0 Qz4a6 Qz4a5 Qz4f9 Qz3b8 Qz1e Qzf7 Qz159 Qz4f Qz31e Qz2db.
Import SourceSemantics.
Import Qz2ac Qz23 Qz453 Qz8d4 Qz6aa Qz6a4 Qz6a6 Qz6a5 Qz184 Qz64a Qz4a Qz44a Qz1e Qz874.
Import Qz8cb Qz8dd Qz676.
Local Opaque guestAst guest_table.
Import Qz8de.
Import lemmas.
Import Qz450 Qzd4 Qz1 Qz67 Qz8c Qz4a Qz8ec Qz8eb.
Import Qz8f3 Qz8ea Qz32a Qz876 Qz8e6 Qz32b Qz7c5 Qz8f4 Qz362 Qz883 Qz44a Qz2ac Qz173 Qze6 Qz55.
Import Qz8fd Qz8fe Qz8ff Qz8f6.
Import Qzae4 Qzae5.
Import Qzb01 Qzae6.
Import Qzb02 Qzb03 Qzb1d Qzb5f Qzb9c Qzb1e Qzb5c Qzb5b Qz82c Qz908 Qz44f.
Import Qzb9d Qzba0.
Import Qz31b Qzc4a Qzc53 Qzc54.
Import Qzc55 Qzc7f Qzc80 Qzc75 Qz1c6.
Import Qzc81 Qzc87 Qzc85 Qzc88 Qz624 Qz8f.
Import Qzcab Qzcac Qzc77 Qzc63 Qzc60 Qzfc Qz2e9 Qz4fa Qz4ff Qzc49 Qz63 Qz17c.
Import Qzcad Qz1c2 Qz8f5.
Import Qzcb0 Qzcaf Qz1c3 Qzcb3 Qzcb8.
Import Qzcb9 Qzd1f Qzd20 Qzd21 Qzd22 Qzd23.
Import Qzd45 Qzd43 Qzd41 Qzd46.
Import Qzd57 Qzd58 Qzcc1 Qzcc3 Qzcc2 Qz54.
Import Qz8f2 Qzc0b.
Import Qzd59 Qzc0c Qzc08 Qzcca Qzcb7 Qzd5a Qzd4f Qzd52.
Import Qzc09 Qz8c5 Qzd5b Qz5ad.
Import Qzc06 Qz663 Qzc07 Qz662 Qz670.
Import alignment.
Import Qzd5e Qzd5d Qzd5f Qz8c3.
Import Qzd60 Qzd64 Qzd6f Qz6a8.
Import Qzd71.
Import Qzdda Qz455 Qz31e Qz319 Qz2f2 Qz197 Qzc54 Qzcee Qzd14 Qz8e9 Qz8d7 Qzd13.
Import alignment.
Import Qz10e9 Qz10e4 Qz107e Qz10e1.
Import Qz1157 Qz1181.
Import Qz177f Qz16af Qzf0d Qzd65 Qze97 Qz8b7 Qzd62 Qz1182 Qz117f Qz16ac.
Import Qze99 Qzd60 Qz1155 Qz1052 Qz1e Qz15b8 Qz4a Qz54 Qz2ac.
Import Qz1321 Qz1395 Qz170b Qz17c Qz15c5.
Local Abbreviation allocation:=(index_record_alloc false).
Import Qz170d Qz170c Qze98.
Import Qz1780 Qz1e0c Qz1787 Qzefe.
Theorem registered_transaction_set_separation {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first spec dst key value ret:
let owns:=add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
registered_scan_tables s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns ->
index_message_separation s msg ->List.In spec tx_rows ->gas_cell s tx(record_offset spec)=Word dst ->
mapped s ->has_word s(strlit "t")dst ->has_word s(strlit "key")key ->has_word s(strlit "value")value ->
evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->index_message_separation t msg.
Proof.
intros owns (Rt & hp & parts & records & zones & old & fresh & index & H & Dir & Bl & Tr & G & Strong & Sep & Name & Width & Order & Ready & Apart & Scratch & Rest) Stable Member Slot M T K V Run.
pose proof Rt as(h & os & fs & ws & Ph & Al & Max & BTx & Tx & Fence & After & Top & Bg & Tg & Br & Trow & Warm & Gr & Unique & Bounds).
unfold heap_ptr_at in Ph,H;rewrite H in Ph;injection Ph as <-.
destruct(row_binding_member s tx _ _ spec Tr Member)as(xs & q & ys & Eq & (_ & Field) & Fmt & Str).
rewrite Slot in Field;injection Field as ->.
assert(Q:List.In q(old++fresh))by(apply in_or_app;right;rewrite Eq;apply in_elt).
assert(Qr:reusable_instance_ready s hp q)by(exact(proj1(proj1 G q Q))).
pose proof(reusable_set_segment s t hp q key value ret Qr H Max M T K V Run)as Keep.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
refine(index_separation_memory_frame s t msg hp hp index ws Stable H ltac:(lia)(N.le_refl _) Name (block_set_names s t ret M Run (builder_index_name false) ltac:(cbn;tauto)) Ready Warm (fun r I=>proj1(proj1 Gr r(in_or_app _ _ _ (or_intror I)))) Dom Byte _ _ _).
- intros a Cell;assert(Interval:owns fence(w2n first-w2n fence))by(left;right;auto).
destruct(Bounds _ _ Interval)as(L & Size & End).
assert(BoundQ:List.In q((os++fs)++ws)).
{ assert(O:fresh=fs)by(apply(reusable_bound_rows_agree s hp hp tx _ _ _ Tr Trow);intros r I;[exact(proj1(proj1 G r(in_or_app _ _ _ (or_intror I))))|exact(proj1(proj1 Gr r(in_or_app _ _ _ (or_introl(in_or_app _ _ _ (or_intror I))))))]).
apply in_or_app;left;apply in_or_app;right;rewrite <-O,Eq;apply in_elt. }
apply(Keep _ _ a L Size End (proj1(apart_as_segments owns q)(proj2(proj1 Gr q BoundQ)) _ _ Interval));unfold contained_word in *;lia.
- intros b k a Seg Cell;destruct Ready as(L & W & Wide & Live).
destruct(table_contents_segments s hp _ _ _ _ Live L Wide b k Seg)as(Lb & Min & End).
apply(Keep b k a Lb Min End);[|exact Cell].
apply(proj1(apart_as_segments(instance_segments index)q));[|exact Seg].
intros p len c m Is Qs;destruct(Apart c m p len(or_intror(or_intror(ex_intro _ q(conj Q Qs)))) Is);[right|left];assumption.
- exact(transaction_set_keeps_warm_rows s t bs tx msg fence first owns spec _ key value ret Rt Member Slot M T K V Run hp ws Warm (fun r I=>proj1(proj1 Gr r(in_or_app _ _ _ (or_intror I))))).
Qed.
End Qz1e0d.

Module Qz1e0e.
Import Qz8b7.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import Qz102c Qzd5f Qzc08 Qzc09 Qzc06 Qz670 Qz184 Qz159 Qz4a Qzd5e Qzd5d Qz8c5 Qzc0c Qz6a8 Qzd60 Qz6a5 Qz6aa Qzd70 Qzd64 Qzd4 Qz18 Qz1e Qz81 Qze1 Qze3 Qz54 Qz2ac Qz1 Qz4f Qz3 Qz5 Qz17c Qze78 Qz8c2.
Open Scope N_scope.
Import Qz1438 Qz1157 Qz114d Qz1136 Qz114f Qz114e Qz111f Qz10e1 Qz107e Qz10e4 Qz1437.
Import alignment.
Local Abbreviation union_body := (function_body guestFn_htab_union_into).

Import Qz143e Qz143c Qzf0d Qze97 Qzd65 Qz1396 Qz1433 Qzed2 Qz10e4 Qzd62 Qz143f Qz118c Qz1395 Qz116d Qz118b.
Import Qz1458 Qz1787 Qz1573.
Local Abbreviation setter := (function_body guestFn_htab_set).
Import Qz662 Qz17c9 Qz16af Qz1788 Qz16ac.
Import Qz17ca Qz1e0d Qz1659 Qz1d2a Qz140e Qz170b.

Theorem registered_transaction_set_frame {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet (stop:word 64) spec dst key value ret (owns:word 64->N->Prop):
let regular:=plus_tx_record(withdrawal_block_regions bs pl rows n log bo arr(BuilderKeyBuffer buf)tx)tx in
let base:=add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
(forall b len,base b len ->owns b len) ->
mapped s ->registered_scan_tables s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns ->
index_message_separation s msg ->List.In spec tx_rows ->List.In(record_offset spec)[8;24;40;56] ->gas_cell s tx(record_offset spec)=Word dst ->
w2n key+record_key_size spec<=dimword 64 ->
(forall x,query_words key(record_key_size spec)x ->exists b len,owns b len /\contained_word b len x) ->
has_word s(strlit "t")dst ->has_word s(strlit "key")key ->has_word s(strlit "value")value ->evaluate(setter,s)=(Some(panSem.Return ret),t) ->
(registered_scan_tables t bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns /\index_message_separation t msg) /\
forall a,wrapper_saved_word pl bo a ->memory t a=memory s a.
Proof.
intros regular base Sub M Inv Ix Tin Mark Slot Fit Q D K V Run.
assert(Init:registered_scan_tables s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first base)
by(exact(conj(runtime_table_restriction s bs tx msg fence first owns base Sub(proj1 Inv))(proj2 Inv))).
assert(Regular:forall b len,regular b len ->owns b len)by(intros;apply Sub;left;now left).
destruct(registered_transaction_owned_set s t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop spec dst key value ret owns Sub M Inv Tin Mark Slot Fit Q D K V Run)as(Full & Keep).
split;[split;[exact Full|]|].
- exact(registered_transaction_set_separation s t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first spec dst key value ret Init Ix Tin Slot M D K V Run).
- assert(Pl:owns pl 64)by(apply Regular;left;right;left;auto).
assert(Bo:owns bo 72)by(apply Regular;left;right;right;right;left;left;right;left;auto).
pose proof(proj1 Inv)as(h & os & fs & ws & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bounds).
intros a [Early|Span];[|exact(Keep bo 72 a Bo Span)].
destruct(early_catalog_field_owned bs pl rows n log bo arr (BuilderKeyBuffer buf)tx a ltac:(pose proof(Bounds pl 64 Pl);pose proof(w2n_lt h);lia) ltac:(pose proof(Bounds bo 72 Bo);pose proof(w2n_lt h);lia) Early)as(b & len & O & C).
exact(Keep b len a(Regular b len(or_introl O))C).
Qed.
End Qz1e0e.

Module Qz1e0f.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz1e Qz81 Qz18 Qz1 Qz2ac Qz3 Qz5 Qz1d2a Qz1659 Qz16af Qz170b Qzf0d Qzd65 Qz670 Qz159 Qzd62 Qz8b7 Qz4a Qzd4 Qz1620 Qz123e Qz150a Qz473 Qz4f.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import extra.
Import Qz874 Qz6a5 Qzc08 Qz1e0e Qz873 Qz662 Qzd5e Qz8c5 Qz6aa Qz6a8 Qzd60 Qz184 Qz8c2 Qz8c Qz6ac Qz17c.
Import Qz178c Qz17ed Qz673 Qz1787 Qzd5d Qz140e.
Definition dispatch_low_address {F}(x:state 64 F)(bs:word 64):=exists key,has_word x(strlit "addr")key /\88<=w2n key /\w2n key+20<=w2n bs.
Lemma low_address_query (bs key:word 64)(owns:word 64->N->Prop):
owns(n2w 88)(w2n bs+80-88) ->88<=w2n key ->w2n key+20<=w2n bs ->owned_query 20 owns key.
Proof.
intros O L U;split;[pose proof(w2n_lt bs);lia|].
intros a(j & J & ->);exists(n2w 88),(w2n bs+80-88);split;[exact O|].
unfold contained_word;rewrite(query_cell_address key 20 j ltac:(pose proof(w2n_lt bs);lia) J).
change(w2n(n2w 88:word 64))with 88;pose proof(N.div_mod(w2n key+j)8 ltac:(discriminate));pose proof(N.mod_lt(w2n key+j)8 ltac:(discriminate));lia.
Qed.
Theorem owned_dispatch_address_set {F}(x z:state 64 F) field body ls rt r bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first (owns:word 64->N->Prop):
let base:=message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first in
let call:=set_locals ls(dec_clock x)in
let scan:=fun s=>registered_scan_tables s bs pl rows n bo arr tx log buf ws dir floor packet(w2n stop-w2n packet)msg fence first owns /\index_message_separation s msg in
(forall b len,add_interval base packet stop b len ->owns b len) ->mapped x ->(field=transaction_reads \/field=block_reads) ->(exists key,has_word x(strlit "addr")key /\owned_query 20 owns key) ->
Qz81.entry_call x(strlit "htab_set")(table_arguments field)body ls rt ->
evaluate(body,call)=(r,z) ->finish_or_error r ->scan call ->
scan z /\forall a,wrapper_saved_word pl bo a ->memory z a=memory call a.
Proof.
intros base call scan Sub M Cases (key & Named & Query) En Eval Flow (Gr & Ix).
destruct(quiet_call_finishes_as_return x z (strlit "htab_set") (table_arguments field) body ls rt r (proj1 M) ltac:(vm_compute;reflexivity) En Eval Flow)as[v ->].
destruct(account_setter_entry x field body ls rt(proj1 M)En)as(-> & holder & dst & actual & Fields & Actual).
pose proof(proj1 Gr)as(h & os & fs & ws0 & Ptr & Al & Max & Bl & Tr & Fence & Fit & End & Bs & Ts & Block & Tx & Warm & Group & Unique & Bounds).
destruct Cases as[->| ->];destruct Fields as(Hg & Dom & Slot & D & K & V);change(has_word x(strlit "addr")actual)in Actual;
unfold has_word in Actual,Named;rewrite Named in Actual;injection Actual as <-.
- change(FLOOKUP(globals call)(strlit "ts")=Some(ValWord holder))in Hg;rewrite Ts in Hg;injection Hg as <-.
exact(registered_transaction_set_frame call z bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop (Build_record_table 8 20 24 32) dst key (n2w 1) v owns Sub M Gr Ix ltac:(left;reflexivity) ltac:(left;reflexivity) Slot(proj1 Query)(proj2 Query) D K V Eval).
- change(FLOOKUP(globals call)(strlit "bs")=Some(ValWord holder))in Hg;rewrite Bs in Hg;injection Hg as <-.
assert(Member:List.In account_index_table(block_rows++[account_index_table]))by(apply in_or_app;right;now left).
destruct(registered_block_query_set call z bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop account_index_table dst key (n2w 1) v owns Sub M Gr Member Slot (or_introl Query) D K V Eval)as(Full & Keep).
split;[split;[exact Full|]|].
+ refine(registered_block_set_separation call z bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first account_index_table dst key (n2w 1) v _ Ix Member Slot M D K V Eval).
exact(conj(runtime_table_restriction call bs tx msg fence first owns _ Sub(proj1 Gr))(proj2 Gr)).
+ assert(Pl:owns pl 64)by(apply Sub;left;left;left;right;left;auto).
assert(Bo:owns bo 72)by(apply Sub;left;left;left;right;right;right;left;left;right;left;auto).
intros a [Early|Span];[|exact(Keep bo 72 a Bo Span)].
destruct(early_catalog_field_owned bs pl rows n log bo arr (BuilderKeyBuffer buf)tx a ltac:(pose proof(Bounds pl 64 Pl);pose proof(w2n_lt h);lia) ltac:(pose proof(Bounds bo 72 Bo);pose proof(w2n_lt h);lia) Early)as(b & len & O & C).
exact(Keep b len a(Sub b len(or_introl(or_introl(or_introl O))))C).
Qed.

Theorem ordinary_dispatch_address_set {F}(x z:state 64 F) field body ls rt r bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first:
let base:=message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first in
let owns:=add_interval(fun b len=>base b len \/(b=bo /\len=receipt_region_size bo arr))packet stop in
let call:=set_locals ls(dec_clock x)in
let scan:=fun s=>registered_scan_tables s bs pl rows n bo arr tx log buf ws dir floor packet(w2n stop-w2n packet)msg fence first owns /\index_message_separation s msg in
mapped x ->(field=transaction_reads \/field=block_reads) ->dispatch_low_address x bs ->
Qz81.entry_call x(strlit "htab_set")(table_arguments field)body ls rt ->
evaluate(body,call)=(r,z) ->finish_or_error r ->scan call ->
scan z /\forall a,wrapper_saved_word pl bo a ->memory z a=memory call a.
Proof.
intros base owns call scan M Cases (key & Named & Lo & Hi) En Eval Flow Gr.
refine(owned_dispatch_address_set x z field body ls rt r bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns _ M Cases _ En Eval Flow Gr).
- intros b len [I|I];[left;now left|now right].
- exists key;split;[exact Named|apply(low_address_query bs key owns);try assumption].
left;left;left;left;unfold withdrawal_block_regions;right;right;right;right;right;auto.
Qed.
End Qz1e0f.

Module Qz1e10.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import asm.
Import Qz1e Qz81 Qze1 Qz18 Qz31e Qz8c Qz2ac Qz3 Qz5 Qz8f Qze89 Qz473 Qz477 Qz890.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz873 Qz1d2f Qzcde Qzcdf Qz8c3 Qz32b Qz330 Qz6fb Qzdee Qze3 Qz1 Qz173 Qz17c ProtectedGlobal Qz2b5 Qz150.
Import Qz44a Qz323 Qzef Qzd77 Qz382 Qz149 Qz1d30 Qz621 Qzdc8 Qzdc7 Qz8da Qzcc6 Qz61b Qz318 Qz620 Qz42 Qz4f9 Qz4a Qz51 Qzd4 Qz60e Qzdc6 Qz8b1.
Import Qz1d31 Qz1d32 Qz1e0f.
Lemma recipient_call_shape q f args:
recipient_call_mark q=true ->calls_here q f args ->read_helper f=true /\args=[Var Local(strlit "recipient")].
Proof.
destruct q;cbn[recipient_call_mark];try discriminate;intros Test Here.
destruct Here as[<- <-];repeat match type of Test with context[match ?v with _=>_ end]=>destruct v;try discriminate Test end.
apply andb_true_iff in Test as[K F];apply bool_decide_spec in K;subst.
apply orb_true_iff in F as[A|A];apply bool_decide_spec in A;subst;vm_compute;split;reflexivity.
Qed.
Theorem primary_dispatch_read_key {F}(en u a:state 64 F) ev msg bs q f args body ls rt tab:
code en=guest_table ->FLOOKUP(globals en)(strlit "ev")=Some(ValWord ev) ->
memaddrs en(ev+n2w 112)%w ->gas_cell en ev 112=panSem.Word msg ->ordinary_recipient_cells en msg bs ->
reached dispatch_body en q u ->calls_here q f args ->recipient_call_mark q=true ->
Qz81.entry_call u f args body ls rt ->
reached body (set_locals ls(dec_clock u))(dispatch_set_call tab)a ->
(tab=Qz873.transaction_reads \/tab=block_reads) ->dispatch_low_address a bs.
Proof.
intros C Ev D Link Cells Visit Here Primary En It Cases.
destruct(dispatch_recipient_call_key en u ev msg bs q f args C Ev D Link Cells Visit Here Primary)as(ptr & Named & Lo & Hi).
destruct(recipient_call_shape q f args Primary Here)as(Name & ->).
pose proof(path_code _ _ C _ _ Visit)as Cu.
destruct(passed_read_key u f body ls rt ptr (strlit "recipient")Cu Named Name En)as(Check & Bind).
exists ptr;split;[|unfold sourceBase in Lo;lia].
apply(read_key_at_site body (set_locals ls(dec_clock u))ptr Cu Check Bind _ a It);destruct Cases as[->| ->];reflexivity.
Qed.
End Qz1e10.

Module Qz1e11.
Import Qz8b7.
Import Qz8b8.
Import Qz957.
Import Qz5d5 Qzaff Qz4a Qzb00 Qzaea.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz81 Qze1 Qze0 Qz5bf Qz17c Qz3ad Qz5c0 Qz317 Qz600 Qz5fa Qz5ff Qz382 Qz3b3 Qz1 Qz3ab Qz333 Qz3ac ProtectedGlobal Qz6ac Qz628 Qz318.
Open Scope N_scope.

Import Parameters.
Import Qz6ad Qz876 Qz877 Qz32b Qz330 Qz88f Qz8f Qz173 Qz7 Qz55 Qz8c Qz18.
Import Qze3 Qz4ff Qz32a Qz890 Qz8b9 Qz8d0 Qz4a6 Qz4a5 Qz4f9 Qz3b8 Qz1e Qzf7 Qz159 Qz4f Qz31e Qz2db.
Import SourceSemantics.
Import Qz2ac Qz23 Qz453 Qz8d4 Qz6aa Qz6a4 Qz6a6 Qz6a5 Qz184 Qz64a Qz4a Qz44a Qz1e Qz874.
Import Qz8cb Qz8dd Qz676.
Local Opaque guestAst guest_table.
Import Qz8de.
Import lemmas.
Import Qz450 Qzd4 Qz1 Qz67 Qz8c Qz4a Qz8ec Qz8eb.
Import Qz8f3 Qz8ea Qz32a Qz876 Qz8e6 Qz32b Qz7c5 Qz8f4 Qz362 Qz883 Qz44a Qz2ac Qz173 Qze6 Qz55.
Import Qz8fd Qz8fe Qz8ff Qz8f6.
Import Qzae4 Qzae5.
Import Qzb01 Qzae6.
Import Qzb02 Qzb03 Qzb1d Qzb5f Qzb9c Qzb1e Qzb5c Qzb5b Qz82c Qz908 Qz44f.
Import Qzb9d Qzba0.
Import Qz31b Qzc4a Qzc53 Qzc54.
Import Qzc55 Qzc7f Qzc80 Qzc75 Qz1c6.
Import Qzc81 Qzc87 Qzc85 Qzc88 Qz624 Qz8f.
Import Qzcab Qzcac Qzc77 Qzc63 Qzc60 Qzfc Qz2e9 Qz4fa Qz4ff Qzc49 Qz63 Qz17c.
Import Qzcad Qz1c2 Qz8f5.
Import Qzcb0 Qzcaf Qz1c3 Qzcb3 Qzcb8.
Import Qzcb9 Qzd1f Qzd20 Qzd21 Qzd22 Qzd23.
Import Qzd45 Qzd43 Qzd41 Qzd46.
Import Qzd57 Qzd58 Qzcc1 Qzcc3 Qzcc2 Qz54.
Import Qz8f2 Qzc0b.
Import Qzd59 Qzc0c Qzc08 Qzcca Qzcb7 Qzd5a Qzd4f Qzd52.
Import Qzc09 Qz8c5 Qzd5b Qz5ad.
Import Qzc06 Qz663 Qzc07 Qz662 Qz670.
Import alignment.
Import Qzd5e Qzd5d Qzd5f Qz8c3.
Import Qzd60 Qzd64 Qzd6f Qz6a8.
Import Qzd71.
Import Qzdda Qz455 Qz31e Qz319 Qz2f2 Qz197 Qzc54 Qzcee Qzd14 Qz8e9 Qz8d7 Qzd13.
Import alignment.
Import Qz10e9 Qz10e4 Qz107e Qz10e1.
Import Qz1157 Qz1181.
Import Qz177f Qz16af Qzf0d Qzd65 Qze97 Qz8b7 Qzd62 Qz1182 Qz117f Qz16ac.
Import Qze99 Qzd60 Qz1155 Qz1052 Qz1e Qz15b8 Qz4a Qz54 Qz2ac.
Import Qz1321 Qz1395 Qz170b Qz17c Qz15c5.
Local Abbreviation allocation:=(index_record_alloc false).
Import Qz170d Qz170c Qze98.
Import Qz1780 Qzdf7 Qzdef.
Theorem storage_key_index_separation {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first:
let owns:=add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
let key:=block_key_address bs in
registered_scan_tables s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns ->
index_message_separation s msg ->storage_key_order bs tx ->w2n key+52<=w2n arr+128 ->
globals t=globals s ->memaddrs t=memaddrs s ->be t=be s ->
(forall a,w2n a+8<=w2n key \/w2n key+52<=w2n a ->memory t a=memory s a) ->index_message_separation t msg.
Proof.
intros owns key ((h & os & fs & ws & Ph & Al & Max & BL & TL & MF & Fst & Limit & Bs & Ts & Block & Tx & Warm & Gr & More) &
hp & parts & records & zones & old & fresh & index & H & Dir & Bl & Tr & G & Strong & Sep & Name & Width & Order & Ready & Apart & Scratch & Rest) Stable (Before & After) Early Names Dom Byte W.
unfold heap_ptr_at in H,Ph;rewrite H in Ph;injection Ph as <-.
change(w2n key+64<=w2n tx)in After.
assert(Own:owns key 64)by(left;left;apply active_key_region).
refine(index_separation_memory_frame s t msg hp hp index ws Stable H ltac:(lia)(N.le_refl _) Name ltac:(now rewrite Names) Ready Warm (fun r I=>proj1(proj1 Gr r(in_or_app _ _ _ (or_intror I)))) Dom Byte _ _ _).
- intros a [L E];apply W;right;lia.
- intros b k a Seg [L E];pose proof(instance_span s hp index b k Ready Seg);apply W;right;lia.
- intros r I b k a Seg [L E];apply W;destruct(proj2(proj1 Gr r(in_or_app _ _ _ (or_intror I))) key 64 b k Own Seg);[right|left];lia.
Qed.
End Qz1e11.

Module Qz1e12.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import asm.
Import Qz1e Qz81 Qze1 Qz18 Qz31e Qz8c Qz2ac Qz3 Qz5 Qz8f Qze89 Qz473 Qz477 Qz890.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz873 Qz1d2f Qzcde Qzcdf Qz8c3 Qz32b Qz330 Qz6fb Qzdee Qze3 Qz1 Qz173 Qz17c ProtectedGlobal Qz2b5 Qz150.
Definition code_mark_sequence p:=match p with Seq a _=>matches_dispatch_set transaction_code a|_=>false end.
Local Abbreviation mark:=(dispatch_set_call transaction_code).
Local Abbreviation seqmark:=(Seq mark after_code_insert).
Example code_mark_parents:sole_parent(matches_dispatch_set transaction_code)seqmark /\sole_parent code_mark_sequence code_key_prefix.
Proof. vm_compute;repeat split;reflexivity. Qed.
Example make_preserves_buffer:call_global_check(strlit "sk_buf")(preserves_key(strlit "sk_buf")4)(function_body guestFn_sk_make)=true.
Proof. vm_compute;reflexivity. Qed.
Example code_tail_distinct:mark<>after_code_insert /\seqmark<>function_body guestFn_sk_make.
Proof. vm_compute;split;discriminate. Qed.
Lemma reached_code_mark_key {F}(start s:state 64 F) buf:
code start=guest_table ->reached Qz1e.entry_call start mark s ->
FLOOKUP(globals s)(strlit "sk_buf")=Some(ValWord buf) ->w2n buf+52<=dimword 64 ->has_word s(strlit "k")buf.
Proof.
intros C At Buf Fit.
destruct(recover_sole_parent _ _ _ _ _ (proj1 code_mark_parents) C At eq_refl)as(mid & Seen & Edge).
destruct(seq_child_cases _ _ _ _ _ Edge)as[[_ ->]|[Bad _]];[|exfalso;exact(proj1 code_tail_distinct Bad)].
destruct(recover_sole_parent _ _ _ _ _ (proj2 code_mark_parents) C Seen eq_refl)as(x & Root & Bind).
rewrite(proj1 code_insert_suffix)in Bind.
assert(Cx:code x=guest_table)by exact(path_code _ _ C _ _ Root).
assert(Fn:FLOOKUP guest_table(strlit "sk_make")=Some([(strlit "addr",One);(strlit "key",One)],(function_body guestFn_sk_make,One)))by(vm_compute;reflexivity).
destruct(binding_child_cases _ _ _ _ _ _ _ _ Bind)as[(ls & sh & (vs & A & L & T) & _)|
(b & ls & sh & v & fin & (vs & A & L & T) & Make & _ & ->)].
- pose proof(mapped_body _ _ _ _ _ _ _ _ _ Cx Fn L)as Bad;exfalso;apply(proj2 code_tail_distinct);congruence.
- pose proof(mapped_body _ _ _ _ _ _ _ _ _ Cx Fn L)as ->.
change(FLOOKUP(globals fin)(strlit "sk_buf")=Some(ValWord buf))in Buf.
pose proof(full_globals_sound (strlit "sk_buf") _ (preserves_key_sound _ 4) _ make_preserves_buffer (set_locals ls(dec_clock x)) fin _ Cx Make)as Stable.
rewrite Stable in Buf;rewrite(storage_key_result (set_locals ls(dec_clock x)) fin buf v Cx Buf Fit Make);apply bind_same.
Qed.
End Qz1e12.

Module Qz1e13.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz1d34 Qz1e Qz3 Qz5 Qz1 Qz18 Qz81 Qze1 Qze3 Qz23 Qz450 Qz11e5 Qzcca Qz6ad Qz6ac Qzfda Qz876 Qz1197 Qz32a Qz1c3 Qz31e Qz382 Qzdef Qz1da Qz3b4 Qz1d2a Qz150a Qz16b0 Qz1e11 Qz1659 Qz10d5 Qzdf7 Qz16a Qz173 Qz123e Qzf0d Qz16af Qz170b Qzd65 Qz670 Qz159 Qz140e Qzd62 Qz8b7 Qz4a Qzd4 Qz2ac Qzd64 Qzd5d Qz8f2 Qz1620 Qz15bf Qz473 Qz4f.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import extra.
Import Qz874 Qz6a5 Qzc08 Qz1e0e Qz1e12 Qz873 Qz1d2f Qz662 Qzd5e Qz8c5 Qz6aa Qz6a8 Qzd60 Qz184 Qz8c2 Qz8c Qz6ac Qz17c.
Local Abbreviation row:=(Build_record_table 40 52 56 8).

Theorem owned_dispatch_code_set {F}(start x z:state 64 F) body ls rt r bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first (owns:word 64->N->Prop):
let base:=message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first in
let call:=set_locals ls(dec_clock x)in
let scan:=fun s=>registered_scan_tables s bs pl rows n bo arr tx log buf ws dir floor packet(w2n stop-w2n packet)msg fence first owns /\index_message_separation s msg in
(forall b len,add_interval base packet stop b len ->owns b len) ->
mapped start ->reached Qz1e.entry_call start(dispatch_set_call transaction_code)x ->installed_key_address x ->
Qz81.entry_call x(strlit "htab_set")(table_arguments transaction_code)body ls rt ->
evaluate(body,call)=(r,z) ->finish_or_error r ->scan call ->
scan z /\forall a,wrapper_saved_word pl bo a ->memory z a=memory call a.
Proof.
intros base call scan Sub M At (bs0 & Bs0 & Sk) En Eval Flow (Gr & Ix).
pose proof(path_mapped _ _ _ _ M At)as Mx.
destruct(quiet_call_finishes_as_return x z (strlit "htab_set") (table_arguments transaction_code) body ls rt r (proj1 Mx) ltac:(vm_compute;reflexivity) En Eval Flow)as[v ->].
set(key:=block_key_address bs).
pose proof(proj1 Gr)as(h & os & fs & ws0 & Ptr & Al & Max & Bl & Tr & FenceStart & Fit & End & Bs & Ts & Block & Tx & Warm & Group & Unique & Bounds).
change(FLOOKUP(globals x)(strlit "bs")=Some(ValWord bs))in Bs;rewrite Bs in Bs0;injection Bs0 as <-.
assert(OwnKey:owns key 64)by(apply Sub;left;left;apply active_key_region).
assert(Size:w2n key+64<=dimword 64)by(pose proof(Bounds key 64 OwnKey);pose proof(w2n_lt h);lia).
pose proof(reached_code_mark_key start x key(proj1 M)At Sk ltac:(lia))as K.
assert(Tin:List.In row tx_rows)by(unfold tx_rows;cbn[List.In];tauto).
destruct(account_setter_entry x transaction_code body ls rt (proj1 Mx) En)as(-> & holder & dst & actual & (Hg & Dom & Slot & Dst & Key & Val) & Actual).
change(FLOOKUP(globals call)(strlit "ts")=Some(ValWord holder))in Hg;rewrite Ts in Hg;injection Hg as <-.
change(has_word x(strlit "k")actual)in Actual;unfold has_word in Actual,K;rewrite K in Actual;injection Actual as <-.
refine(registered_transaction_set_frame call z bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop row dst key (n2w 1) v owns Sub Mx Gr Ix Tin ltac:(cbn;tauto) Slot ltac:(change(w2n key+52<=dimword 64);lia) _ Dst Key Val Eval).
- intros a(j & J & ->);exists key,64;split;[exact OwnKey|].
change(j<52)in J;unfold contained_word;rewrite(query_cell_address key 52 j ltac:(lia) J).
assert(A:aligned 3 key)by(apply aligned_align);apply aligned_w2n in A;change(w2n key mod 8=0)in A.
pose proof(N.div_mod(w2n key)8 ltac:(discriminate));lia.
Qed.


Theorem ordinary_dispatch_code_set {F}(start x z:state 64 F) body ls rt r bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first:
let base:=message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first in
let owns:=add_interval(fun b len=>base b len \/(b=bo /\len=receipt_region_size bo arr))packet stop in
let call:=set_locals ls(dec_clock x)in
let scan:=fun s=>registered_scan_tables s bs pl rows n bo arr tx log buf ws dir floor packet(w2n stop-w2n packet)msg fence first owns /\index_message_separation s msg in
mapped start ->reached Qz1e.entry_call start(dispatch_set_call transaction_code)x ->installed_key_address x ->
Qz81.entry_call x(strlit "htab_set")(table_arguments transaction_code)body ls rt ->
evaluate(body,call)=(r,z) ->finish_or_error r ->scan call ->
scan z /\forall a,wrapper_saved_word pl bo a ->memory z a=memory call a.
Proof.
intros base owns call scan.
apply(owned_dispatch_code_set start x z body ls rt r bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns).
intros b len [I|I];[left;now left|now right].
Qed.
End Qz1e13.

Module Qz1e14.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz1d34 Qz1e Qz3 Qz5 Qz1 Qz18 Qz81 Qze1 Qze3 Qz23 Qz450 Qz11e5 Qzcca Qz6ad Qz6ac Qzfda Qz876 Qz1197 Qz32a Qz1c3 Qz31e Qz382 Qzdef Qz1da Qz3b4 Qz1d2a Qz150a Qz16b0 Qz1e11 Qz1659 Qz10d5 Qzdf7 Qz16a Qz173 Qz123e Qzf0d Qz16af Qz170b Qzd65 Qz670 Qz159 Qz140e Qzd62 Qz8b7 Qz4a Qzd4 Qz2ac Qzd64 Qzd5d Qz8f2 Qz1620 Qz15bf Qz473 Qz4f.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import Qz17ef Qz17ea Qz8d7 Qz117f Qz5d5 Qzcee Qzd14 Qz1c50 Qz8e9 Qz44f Qz927 Qz17ec Qz1099 Qzcc9 Qz1631 Qz11ad Qze89 Qz48e Qz491 Qz9a6 Qz477.

Lemma wrapper_path_nibble input ctxt s0 k lower root after msg packet p en pl:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
wrapper_packet_origin start lower root after msg packet ->reached root after p en ->input_nibble_order start pl ->
exists nib,FLOOKUP(globals en)nibble_key=Some(ValWord nib) /\w2n nib+64<=w2n pl.
Proof.
intros D start (site & ls & ret & At & Enter & Run & Time & Named & Heap & Path) To Bound.
pose proof(evaluate_decls_functions _ guestAst s0 D:code start=guest_table)as C.
assert(Wrapper:reached Qz1e.entry_call start message_wrapper(set_locals ls(dec_clock site))).
{ eapply reached_child;[exact At|eapply bound_run;exact Enter]. }
destruct block_output_dominates_messages as(Closed & Base & Bad & Only & _).
destruct(reached_cut _ _ _ Closed _ _ _ _ C Base Bad Wrapper)as(q & out & Mark & R & Sub).
pose proof(reached_selected _ _ _ _ _ C R Mark)as Member;rewrite Only in Member;destruct Member as[<-|[]].
pose proof(reached_trans _ _ _ _ _ _ Sub(reached_trans _ _ _ _ _ _ Path To))as Later.
destruct(output_nibble_order input ctxt s0 k out p en D R Later)as(bs & nib & B & N & Fit).
exists nib;split;[exact N|apply (Bound nib);rewrite (output_descendant_nibble_origin input ctxt s0 k out en p D R Later) in N;exact N].
Qed.
Lemma witness_flow_return {F}(en z:state 64 F) r:
code en=guest_table ->evaluate(after_block_read,en)=(r,z) ->launch_flow r ->exists v,r=Some(panSem.Return v).
Proof.
intros C E Flow;destruct r as[[| | | |v|tag v|]|];try contradiction.
- now exists v.
- change(tag=strlit "EvmErr")in Flow;subst tag.
exfalso;exact(evm_free_sound (after_block_read,en) C ltac:(vm_compute;reflexivity) _ _ E v eq_refl).
- change(evaluate(DecCall(strlit "a")One(strlit "ws_get_account_optional")[Var Local(strlit "addr")](panLang.Return(Var Local(strlit "a"))),en)=(None,z))in E.
destruct(binding_exit_view _ _ _ _ _ _ _ _ _ (reached_root _ _) E)as(vs & b & ls & rt & val & mid & last & _ & _ & _ & _ & _ & _ & Tail & _).
exfalso;exact(return_not_none _ _ _ Tail).
Qed.

Theorem owned_witness_scan input ctxt s0 k en z lower bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first nib r (owns:word 64->N->Prop):
let base:=message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first in
let scan:=fun s=>registered_scan_tables s bs pl rows n bo arr tx log buf ws dir floor packet(w2n stop-w2n packet)msg fence first owns /\index_message_separation s msg in
(forall b len,add_interval base packet stop b len ->owns b len) ->
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start after_block_read en ->FLOOKUP(globals en)nibble_key=Some(ValWord nib) ->
w2n nib+64<=w2n pl ->w2n sponge_frontier<=w2n pl ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n bo ->
w2n bo<=w2n arr ->w2n arr+128<=floor ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->
w2n pl+64<=w2n msg ->w2n bo+72<=w2n msg ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
evaluate(after_block_read,en)=(r,z) ->launch_flow r ->lower<=clock z ->scan en ->
scan z /\forall a,wrapper_saved_word pl bo a ->memory z a=memory en a.
Proof.
intros base scan Sub D start At Nib NB SB Pbs Bbo Bar Floor Before Buf Pl Bo U P Run Flow Cut (Gr & Ix).
pose proof(path_code _ _ (evaluate_decls_functions _ guestAst s0 D:code start=guest_table) _ _ At)as C.
destruct(witness_flow_return en z r C Run Flow)as[v ->].
split;[split|].
- refine(account_witness_registered_owned input ctxt s0 k en z lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop nib v owns _ D At Nib ltac:(lia) ltac:(lia) ltac:(lia) U P Gr Run Cut).
apply Sub;left;left;left;unfold withdrawal_block_regions;right;right;right;right;right;auto.
- refine(account_witness_index_separation input ctxt s0 k en z lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop nib v D At Nib ltac:(lia) ltac:(lia) ltac:(lia) U P _ Before Buf Ix Run Cut).
exact(conj(runtime_table_restriction en bs tx msg fence first owns _ Sub(proj1 Gr))(proj2 Gr)).
- destruct(proj1 Gr)as(h & os & fs & ws0 & Ptr & Al & Max & Bl & Tr & Fence & End & Top & _).
intros a A;assert(Bounds:w2n pl<=w2n a /\w2n a+8<=w2n h).
{ destruct A as[L|[Lo Hi]];[|lia];destruct L as[<-|[<-|[<-|[<-|[]]]]];rewrite frame_slot_offset by(pose proof(w2n_lt h);lia);lia. }
apply(witness_word_kept en z a v C);[|exact Run].
apply(initialized_witness_word input ctxt s0 k en z h nib a lower v D At Ptr Max ltac:(lia) Nib);try assumption;lia.
Qed.


Theorem ordinary_witness_scan input ctxt s0 k en z lower bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first nib r:
let base:=message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first in
let owns:=add_interval(fun b len=>base b len \/(b=bo /\len=receipt_region_size bo arr))packet stop in
let scan:=fun s=>registered_scan_tables s bs pl rows n bo arr tx log buf ws dir floor packet(w2n stop-w2n packet)msg fence first owns /\index_message_separation s msg in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start after_block_read en ->FLOOKUP(globals en)nibble_key=Some(ValWord nib) ->
w2n nib+64<=w2n pl ->w2n sponge_frontier<=w2n pl ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n bo ->
w2n bo<=w2n arr ->w2n arr+128<=floor ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->
w2n pl+64<=w2n msg ->w2n bo+72<=w2n msg ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
evaluate(after_block_read,en)=(r,z) ->launch_flow r ->lower<=clock z ->scan en ->
scan z /\forall a,wrapper_saved_word pl bo a ->memory z a=memory en a.
Proof.
intros base owns scan.
apply(owned_witness_scan input ctxt s0 k en z lower bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first nib r owns).
intros b len [I|I];[left;now left|now right].
Qed.
End Qz1e14.

Module Qz1e15.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz1d34 Qz1e Qz3 Qz5 Qz1 Qz18 Qz81 Qze1 Qze3 Qz23 Qz450 Qz11e5 Qzcca Qz6ad Qz6ac Qzfda Qz876 Qz1197 Qz32a Qz1c3 Qz31e Qz382 Qzdef Qz1da Qz3b4 Qz1d2a Qz150a Qz16b0 Qz1e11 Qz1659 Qz10d5 Qzdf7 Qz16a Qz173 Qz123e Qzf0d Qz16af Qz170b Qzd65 Qz670 Qz159 Qz140e Qzd62 Qz8b7 Qz4a Qzd4 Qz2ac Qzd64 Qzd5d Qz8f2 Qz1620 Qz15bf Qz473 Qz4f.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Lemma wrapper_path_key input ctxt s0 k lower root after msg packet p en:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
wrapper_packet_origin start lower root after msg packet ->reached root after p en ->installed_key_address en.
Proof.
intros D start (site & ls & ret & At & Enter & Run & Time & Named & Heap & Path) To.
pose proof(evaluate_decls_functions _ guestAst s0 D:code start=guest_table)as C.
assert(Wrapper:reached Qz1e.entry_call start message_wrapper(set_locals ls(dec_clock site))).
{ eapply reached_child;[exact At|eapply bound_run;exact Enter]. }
destruct block_output_dominates_messages as(Closed & Base & Bad & Only & _).
destruct(reached_cut _ _ _ Closed _ _ _ _ C Base Bad Wrapper)as(q & out & Mark & R & Sub).
pose proof(reached_selected _ _ _ _ _ C R Mark)as Member;rewrite Only in Member;destruct Member as[<-|[]].
exact(output_storage_key_binding input ctxt s0 k out p en D R
(reached_trans _ _ _ _ _ _ Sub(reached_trans _ _ _ _ _ _ Path To))).
Qed.

Theorem owned_storage_key_scan {F}(x z:state 64 F) args body ls rt r bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first (owns:word 64->N->Prop):
let base:=message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first in
let scan:=fun s=>registered_scan_tables s bs pl rows n bo arr tx log buf ws dir floor packet(w2n stop-w2n packet)msg fence first owns /\index_message_separation s msg in
(forall b len,add_interval base packet stop b len ->owns b len) ->
mapped x ->installed_key_address x ->w2n pl+64<=w2n bs ->w2n(block_key_address bs)+52<=w2n bo ->
w2n(block_key_address bs)+64<=w2n arr+128 ->w2n arr+128<=w2n tx ->
Qz81.entry_call x(strlit "sk_make")args body ls rt ->let call:=set_locals ls(dec_clock x)in
evaluate(body,call)=(r,z) ->finish_or_error r ->scan call ->
scan z /\forall a,wrapper_saved_word pl bo a ->memory z a=memory call a.
Proof.
intros base scan Sub M (bs0 & Name & Key) Pl Bound Early Tx Enter call Eval Flow (Gr & Ix).
pose proof(proj1 Gr)as(h & old & fresh & warm & Ptr & A & Max & BsEnd & TxEnd & Fence & After & Fit & Bs & _).
change(FLOOKUP(globals x)(strlit "bs")=Some(ValWord bs))in Bs;rewrite Bs in Name;injection Name as <-.
set(key:=block_key_address bs)in *;assert(Low:w2n bs+80<=w2n key)by(apply block_key_above_record;lia).
destruct(quiet_call_finishes_as_return x z (strlit "sk_make") args body ls rt r (proj1 M) ltac:(vm_compute;reflexivity) Enter Eval Flow)as[v ->].
assert(Fn:FLOOKUP guest_table(strlit "sk_make")=Some([(strlit "addr",One);(strlit "key",One)],(function_body guestFn_sk_make,One)))by(vm_compute;reflexivity).
destruct Enter as(vs & Args & Look & Tick);pose proof(mapped_body _ _ _ _ _ _ _ _ _ (proj1 M) Fn Look)as ->.
destruct(storage_key_range call z key v (proj1 M) Key ltac:(pose proof(w2n_lt tx);lia) Eval)as(G & W).
destruct(evaluate_invariants _ _ _ _ Eval)as(D & _ & B & _).
assert(Own:owns key 64)by(apply Sub;left;left;apply active_key_region).
assert(Bo72:owns bo 72)by(apply Sub;left;left;left;right;right;right;left;left;right;left;auto).
pose proof(proj1 Gr)as(h0 & os & fs & ws0 & Ptr0 & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Fits).
pose proof(Fits bo 72 Bo72)as(_ & _ & BoRoom).
assert(Size:w2n key+52<=w2n arr+128)by lia.
assert(Before:w2n key+52<=w2n tx)by lia.
assert(Order:storage_key_order bs tx)by(split;[exact Low|change(w2n key+64<=w2n tx);lia]).
split;[split|].
- exact(registered_scan_scratch_frame call z bs pl rows n bo arr tx log buf ws dir floor packet _ msg fence first owns key 52 M Gr
(or_intror(conj eq_refl(conj eq_refl Size))) Low Before Own G D B W).
- refine(storage_key_index_separation call z bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first _ Ix Order Size G D B W).
exact(conj(runtime_table_restriction call bs tx msg fence first owns _ Sub(proj1 Gr))(proj2 Gr)).
- intros a [L|[Lo Hi]];apply W;[|right;lia].
destruct L as[<-|[<-|[<-|[<-|[]]]]];rewrite frame_slot_offset by(pose proof(w2n_lt tx);pose proof(w2n_lt h0);lia);[left|left|right|right];lia.
Qed.


Theorem ordinary_storage_key_scan {F}(x z:state 64 F) args body ls rt r bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first:
let base:=message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first in
let owns:=add_interval(fun b len=>base b len \/(b=bo /\len=receipt_region_size bo arr))packet stop in
let scan:=fun s=>registered_scan_tables s bs pl rows n bo arr tx log buf ws dir floor packet(w2n stop-w2n packet)msg fence first owns /\index_message_separation s msg in
mapped x ->installed_key_address x ->w2n pl+64<=w2n bs ->w2n(block_key_address bs)+52<=w2n bo ->
w2n(block_key_address bs)+64<=w2n arr+128 ->w2n arr+128<=w2n tx ->
Qz81.entry_call x(strlit "sk_make")args body ls rt ->let call:=set_locals ls(dec_clock x)in
evaluate(body,call)=(r,z) ->finish_or_error r ->scan call ->
scan z /\forall a,wrapper_saved_word pl bo a ->memory z a=memory call a.
Proof.
intros base owns scan.
apply(owned_storage_key_scan x z args body ls rt r bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns).
intros b len [I|I];[left;now left|now right].
Qed.
End Qz1e15.

Module Qz1e16.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz1d34 Qz473 Qz63 Qz2bc Qz4cb Qzd06 Qz491 Qz48f Qz48e Qz67 Qz81 Qz18 Qz60c Qzf0d Qz1d2a Qz140e Qz670 Qz170e Qz16af Qz170b Qz4f Qz159 Qzc09 Qzc0c Qz4a Qz1 Qz17a Qz2ac Qz23 Qz5 Qz3 Qzab4.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Lemma bitmap_registered_frame {F}(x z:state 64 F) args body ls rt r:
mapped x ->guest_arenas x ->Qz81.entry_call x(strlit "compute_jumpdests")args body ls rt ->
let call:=set_locals ls(dec_clock x)in evaluate(body,call)=(r,z) ->finish_or_error r ->
(forall k,List.In k(strlit "heap_ptr"::dispatch_names) ->FLOOKUP(globals z)k=FLOOKUP(globals call)k) /\
forall a,w2n a+8<=scratchStart ->memory z a=memory call a.
Proof.
intros M (h & fp & sp & (_ & Fp & Sp) & _ & _ & Floor & Range & _) Enter call Eval Flow.
destruct r as[[| | | |v|tag ex|evt]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Flow;subst tag.
destruct Enter as(vs & Args & Look & Tick);rewrite(proj1 M)in Look.
exfalso;exact(evm_safe_callee_sound 6 _ bitmap_no_error _ _ _ _ Look call z ex (proj1 M) Eval). }
destruct(bitmap_call_length x z args body ls rt v M Enter Eval)as(len & -> & N & Fit).
destruct(compute_jumpdest_footprint call z len fp sp v (proj1 M) N Fit Fp Sp Range Eval)as(bm & _ & Base & End & G & Keep).
split;[|intros a Bound;apply Keep;left;lia].
intros k [<-|[<-|[<-|[<-|[<-|[]]]]]];rewrite G,FLOOKUP_UPDATE;reflexivity.
Qed.
Theorem bitmap_registered_scan {F}(x z:state 64 F) args body ls rt r bs pl rows n bo arr tx log buf ws dir floor packet bytes msg fence first owns:
mapped x ->guest_arenas x ->Qz81.entry_call x(strlit "compute_jumpdests")args body ls rt ->
let call:=set_locals ls(dec_clock x)in evaluate(body,call)=(r,z) ->finish_or_error r ->
let scan:=fun s=>registered_scan_tables s bs pl rows n bo arr tx log buf ws dir floor packet bytes msg fence first owns /\index_message_separation s msg in
scan call ->owns fence(w2n first-w2n fence) ->w2n pl+64<=w2n msg ->w2n bo+72<=w2n msg ->
scan z /\forall a,wrapper_saved_word pl bo a ->memory z a=memory call a.
Proof.
intros M A Enter call Eval Flow scan (Gr & Ix) Region Pl Bo.
destruct(bitmap_registered_frame x z args body ls rt r M A Enter Eval Flow)as(Keys & Words).
pose proof(proj1 Gr)as(h & old & fresh & warm & Ptr & Al & Max & _ & _ & _ & Fit & End & _).
assert(Top:heap_ptr_at z h)by(unfold heap_ptr_at;rewrite Keys by(now left);exact Ptr).
destruct(evaluate_invariants _ _ _ _ Eval)as(Dom & _ & Byte & _).
split.
- refine(registered_scan_message_field call z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ owns h h 48 ltac:(lia) ltac:(lia) ltac:(lia)
M Gr Ix Region Ptr Top Al (conj(N.le_refl _)Max) (fun k I=>Keys k(or_intror I)) Dom Byte _).
change(w2n h<=scratchStart)in Max;intros;apply Words;lia.
- intros a [L|[_ Bound]];apply Words;change(w2n h<=scratchStart)in Max;[|lia].
destruct L as[<-|[<-|[<-|[<-|[]]]]];rewrite frame_slot_offset by(pose proof(w2n_lt h);lia);lia.
Qed.
End Qz1e16.

Module Qz1e17.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz473 Qz1d2b Qz1e0b Qz618 Qzdc0 Qzaaf Qz61a Qz31e Qz150a Qz3e4 Qz17a Qz1dc7 Qz1e0a Qze48 Qz4e8 Qz3d2 Qz450 Qz170f Qz170e Qz16af Qz170b Qze45 Qze97 Qz15bc Qz15bf Qz15c3 Qzf0d Qz1dc0 Qz1dc2 Qz1d2a Qzd65 Qzd62 Qz8b7 Qz1620 Qz140e Qz670 Qz8af Qz899 Qze11 Qzddd Qz159 Qzd4 Qz4a Qz4f Qze04 Qze47 Qz36e Qze01 Qze03 Qzd78 Qz8b1 Qz321 Qze0 Qz36d Qze3 Qz54 Qz55 Qz8b8 Qz81 Qze1 Qz1e Qz18 Qz5 Qz3 Qz2ac Qz1da Qz3b4 Qz1 Qz23 Qz5d5 Qze50 Qz1c7 Qz1dc1 ProtectedGlobal Qz17c Qz2b5.
Import Qz1d30.
Import Qz1e09.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Section RegisteredTail.
Context {F:Type}.
Variables (start:state 64 F) (lower:N) (bo arr pl rows n bs ws:word 64).
Local Abbreviation regions tx log buf fence first:=
(fun b len=>message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len \/
(b=bo /\ len=receipt_region_size bo arr)).









End RegisteredTail.
End Qz1e17.

Module Qz1e18.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz473 Qz618 Qzaaf Qz31e Qz3e4 Qz17a Qz4e8 Qz3d2 Qz450 Qz8af Qz4a Qzd4 Qz36d Qz321 Qze0 Qze3 Qz81 Qze1 Qz1e Qz18 Qz5 Qz3 Qz2ac Qz3b4 Qz1 Qz23 Qz5d5 Qz1c7 Qz2b5.
Import Qz55 Qz54 Qz1da Qz1b74 Qz611 Qzd0e Qzd04 Qzaae Qzd08 Qz6b4 Qz60e.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import Qzdc0 Qze38 Qzaad Qz616 Qz4f5 Qz56.
Example delegation_prefix_check:
reached_prefix_check delegation_site nested_prepare pure_statement (fun _=>false) depth_prepare=true.
Proof. vm_compute;reflexivity. Qed.

Theorem delegation_entry_memory {F}(en u:state 64 F) q args:
code en=guest_table ->reached depth_prepare en q u ->calls_here q(strlit "set_delegation")args ->
memory_globals u=memory_globals en.
Proof.
intros C At Here.
refine(reached_prefix_sound delegation_site nested_prepare pure_statement (fun _=>false) depth_prepare en
(fun s=>memory_globals s=memory_globals en) _ _ _ nested_delegation_excluded _ delegation_prefix_check
en q u C (reached_root _ _) eq_refl At _).
- intros s t E H;exact(eq_trans E H).
- intros p Pure x o y Visit E Run _;exact(eq_trans(arithmetic_read_only_sound _ (@no_reads_sound _) p Pure x y o (path_code _ _ C _ _ Visit)Run)E).
- discriminate.
- destruct q;cbn[calls_here]in Here;try contradiction;destruct Here as[-> _];reflexivity.
Qed.
End Qz1e18.

Module Qz1e19.
Import Base Classical.
Import words alignment.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import lemmas.
Import Qz5 Qz3 Qz159 Qz4f Qz18 Qz55 Qz54 Qz81 Qz16b8 Qz19a8 Qzefe Qzebc Qzc08 Qz670 Qz123d Qz1c6 Qzfbb Qzd4 Qz1 Qz4a Qz16fc.
Local Opaque guest_table guestAst evaluate.
Import Qz1d34 Qz61b Qz318 Qzaa3 Qz621 Qz19a9 Qz473 Qze89 Qze1 Qze3.
Open Scope N_scope.

Import Qz42 Qz4f9 Qz44a.
Import alist.
Fixpoint scoped_discard key (mark:prog 64->bool) allow (p:prog 64):bool:=match p with
|Seq a b=>framed key a &&scoped_discard key mark allow a &&scoped_discard key mark allow b
|If _ a b=>scoped_discard key mark allow a &&scoped_discard key mark allow b
|Dec k _ _ b=>negb(bool_decide(key=k)) &&scoped_discard key mark allow b
|DecCall k _ f _ b=>allow f &&negb(bool_decide(key=k)) &&scoped_discard key mark allow b
|Call(Some(None,None))f _=>allow f
|Store _ _=>true
|_=>excludes_site mark allow p end.
Lemma scoped_discard_sound {F} key mark allow
(closed:forallb(excluded_entry mark allow)(functions guestAst)=true) p:
scoped_discard key mark allow p=true ->forall(s t:state 64 F) q,
code s=guest_table ->reached p s q t ->mark q=true ->FLOOKUP(locals t)key=FLOOKUP(locals s)key.
Proof.
induction p;intro Check;intros st t q C At Q;
try solve[exfalso;pose proof(excluded_reach mark allow closed _ _ _ _ C Check At);congruence];
destruct(reach_first _ _ _ _ At)as[(_ & ->)|(a & u & Step & More)];try reflexivity;
pose proof(child_code _ _ _ _ C Step)as Cu;cbn[scoped_discard]in Check;repeat rewrite andb_true_iff in Check.
- destruct Check as(D & Ok);inversion Step;subst;rewrite(IHp Ok _ _ _ Cu More Q);apply slot_update_unequal,D.
- inversion Step.
- destruct Check as((Fr & L) & R);inversion Step;subst.
+ exact(IHp1 L _ _ _ Cu More Q).
+ rewrite(IHp2 R _ _ _ Cu More Q);eapply framed_sound;[exact Fr|eassumption|exact Logic.I].
- destruct Check as(L & R);inversion Step;subst.
match type of More with reached(if ?g then _ else _)_ _ _=>destruct g end;[eapply IHp1|eapply IHp2];eassumption.
- destruct o as[[dst handler]|];try destruct dst;try destruct handler;
try solve[exfalso;pose proof(excluded_reach mark allow closed _ _ _ _ C Check At);congruence].
inversion Step;subst;match goal with H:Qz81.entry_call _ _ _ _ _ _ |- _=>
pose proof(excluded_body mark allow closed _ _ _ _ _ _ C H Check)as Safe end.
exfalso;pose proof(excluded_reach mark allow closed _ _ _ _ Cu Safe More);congruence.
- destruct Check as((Allowed & D) & Ok);inversion Step;subst.
+ match goal with H:Qz81.entry_call _ _ _ _ _ _ |- _=>
pose proof(excluded_body mark allow closed _ _ _ _ _ _ C H Allowed)as Safe end.
exfalso;pose proof(excluded_reach mark allow closed _ _ _ _ Cu Safe More);congruence.
+ rewrite(IHp Ok _ _ _ Cu More Q);apply slot_update_unequal,D.
Qed.
Example copied_warm_key_scope:
forallb(excluded_entry copied_warm_call dispatch_member)(functions guestAst)=true /\
scoped_discard(strlit "daddr")copied_warm_call dispatch_member dispatch_copy_rest=true.
Proof. vm_compute;split;reflexivity. Qed.

Theorem copied_warm_execution {F}(mid u y:state 64 F) q key frame p ls rt o:
code mid=guest_table ->has_word mid(strlit "daddr")key ->reached dispatch_copy_rest mid q u ->copied_warm_call q=true ->
Qz81.entry_call u(strlit "warm_address")[Var Local(strlit "daddr")]p ls rt ->
let call:=set_locals ls(dec_clock u)in FLOOKUP(globals call)(strlit "ev")=Some(ValWord frame) ->
evaluate(p,call)=(o,y) ->finish_or_error o ->
exists en fin tab ret,gas_cell call frame 168=Word tab /\
reached p call (function_body guestFn_htab_set) en /\state_frame en=state_frame call /\has_word en(strlit "t")tab /\has_word en(strlit "key")key /\
has_word en(strlit "value")(n2w 1) /\evaluate(function_body guestFn_htab_set,en)=(Some(panSem.Return ret),fin) /\
state_frame y=state_frame fin /\clock y=clock fin.
Proof.
intros C Word At Mark Enter call Ev Run Flow.
pose proof(path_code _ _ C _ _ At)as Cu.
assert(K:has_word u(strlit "daddr")key).
{ unfold has_word;rewrite(scoped_discard_sound(strlit "daddr")copied_warm_call dispatch_member(proj1 copied_warm_key_scope)
dispatch_copy_rest(proj2 copied_warm_key_scope)mid u q C At Mark);exact Word. }
destruct(checked_scalar_call_argument u _ _ p ls rt _ _ _ 0%nat(strlit "addr")(Var Local(strlit "daddr"))Cu Enter warm_address_lookup eq_refl eq_refl)
as(w & -> & Arg & Bound).
change(has_word u(strlit "daddr")w)in Arg;unfold has_word in Arg,K;rewrite K in Arg;injection Arg as <-.
destruct o as[[| | | |v|tag v|]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Flow;subst tag.
exfalso;exact(evm_free_sound (function_body guestFn_warm_address,call)Cu ltac:(vm_compute;reflexivity) _ _ Run v eq_refl). }
destruct warm_address_facts as[Bd Lookup];rewrite Bd in Run.
pose proof(fun Fall=>returning_sequence _ _ call y v Fall Run)as Steps;destruct(Steps eq_refl)as(st & Ins & Exit).
destruct(call_none _ _ call st Ins)as(b & ll & sh & ret & fin & En & Body & ->).
destruct(checked_scalar_call_argument call _ _ b ll sh _ _ _ 0%nat(strlit "t")
(panLang.Load One(Op asm.Add[Var Global(strlit "ev");Const(n2w 168)]))Cu En Lookup eq_refl eq_refl)as(tab & -> & ReadSlot & T).
destruct(checked_scalar_call_argument call _ _ _ ll sh _ _ _ 1%nat(strlit "key")(Var Local(strlit "addr"))Cu En Lookup eq_refl eq_refl)
as(kw & _ & Kw & Key).
change(has_word call(strlit "addr")kw)in Kw;unfold has_word in Kw,Bound;change(FLOOKUP(locals call)(strlit "addr")=Some(ValWord key))in Bound;rewrite Bound in Kw;injection Kw as <-.
destruct(checked_scalar_call_argument call _ _ _ ll sh _ _ _ 2%nat(strlit "value")(Const(n2w 1))Cu En Lookup eq_refl eq_refl)
as(vw & _ & Val & V);cbn[eval]in Val;injection Val as <-.
assert(EndFrame:state_frame y=state_frame fin /\clock y=clock fin).
{ rewrite evaluate_eqn in Exit;cbn[evaluate_body eval]in Exit;destruct(_<=?_)in Exit;injection Exit as _ <-;split;reflexivity. }
assert(Reached:reached(function_body guestFn_warm_address)call(function_body guestFn_htab_set)(set_locals ll(dec_clock call))).
{ rewrite Bd;eapply reached_child;[eapply reached_child;[apply reached_root|apply seq_left_run]|eapply called_run;exact En]. }
exists(set_locals ll(dec_clock call)),fin,tab,ret.
exact(conj(load_glob_w call _ frame 168 tab Ev ReadSlot)(conj Reached(conj eq_refl(conj T(conj Key(conj V(conj Body EndFrame))))))).
Qed.

Import Qz2ac.
Theorem copied_warm_preserves {F}(mid u y:state 64 F) q key frame p ls rt o lower
(P:state 64 F->Prop)(saved:word 64->Prop):
code mid=guest_table ->has_word mid(strlit "daddr")key ->reached dispatch_copy_rest mid q u ->copied_warm_call q=true ->
Qz81.entry_call u(strlit "warm_address")[Var Local(strlit "daddr")]p ls rt ->
let call:=set_locals ls(dec_clock u)in FLOOKUP(globals call)(strlit "ev")=Some(ValWord frame) ->
evaluate(p,call)=(o,y) ->finish_or_error o ->lower<=clock y ->P call ->
(forall s t,mapped s ->state_frame t=state_frame s ->P s ->P t) ->mapped call ->
(forall en fin tab ret,reached p call (function_body guestFn_htab_set)en ->state_frame en=state_frame call ->
gas_cell en frame 168=Word tab ->has_word en(strlit "t")tab ->has_word en(strlit "key")key ->
has_word en(strlit "value")(n2w 1) ->evaluate(function_body guestFn_htab_set,en)=(Some(panSem.Return ret),fin) ->
lower<=clock fin ->P en ->P fin /\forall a,saved a ->memory fin a=memory en a) ->
P y /\forall a,saved a ->memory y a=memory call a.
Proof.
intros C Key At Mark Enter call Ev Run Good Cut Init Move Mc Insert.
destruct(copied_warm_execution mid u y q key frame p ls rt o C Key At Mark Enter Ev Run Good)
as(en & fin & tab & ret & Slot & Reach & Before & T & K & V & Exec & After & Time).
assert(SlotE:gas_cell en frame 168=Word tab).
{ unfold gas_cell in *;rewrite(f_equal (@memory _ _)Before:memory en=memory call);exact Slot. }
destruct(Insert en fin tab ret Reach Before SlotE T K V Exec ltac:(lia)(Move call en Mc Before Init))as(Post & Keep).
split;[apply(Move fin y (mapped_preserved _ _ _ _ Exec (path_mapped _ _ _ _ Mc Reach)) After Post)|].
intros a S;rewrite(f_equal (@memory _ _)After:memory y=memory fin), (Keep a S),(f_equal (@memory _ _)Before:memory en=memory call);reflexivity.
Qed.
End Qz1e19.

Module Qz1e1a.
Import Base Classical.
Import words alignment.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qz1e Qz3 Qz5 Qz81 Qz18 Qz5ff Qz382 Qze1 Qz1 Qz5d5 Qz330 Qz316 Qz323 Qz6ce Qzd4 Qz378 Qz62d Qz2e0 Qz6f8 Qz6f9 Qz631 Qz629 Qz6fd Qz628.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import finite_map.
Import panLang.
Import Qz6fe Qz873 Qz874 Qz64a Qz648 Qz4f Qz4a Qz159 Qz875 Qze3 Qz890.
Import SourceSemantics.
Import Qz895 Qz897 Qz898 Qz381 Qz1da Qz3b5 Qz3b1 Qz64e Qz54 Qz23 Qz450 Qzde.
Import Qzd74 Qzd75 Qzd77 Qz8b2 Qz4a2 Qz899 Qz3b4.
Local Opaque guestAst.
Import Qz2ac Qz899 Qzcf0.
Import Qzd78 Qzdbd Qzdbe Qzdbf Qzdc0 Qz3d2 Qz4e8 Qz618 Qz17a Qz31e Qz8b1 Qzdc1 Qz321 Qz55 Qzdc2 Qz8b5 Qz8b4 Qz1b3 Qz3dc Qz8af Qz36d Qz54 Qz3de Qzaa2 Qz621.
Import Qzac9 Qz8e5.
Import Qzace Qz6a5 Qz6a4 Qz184 Qz159 Qz63 Qz8c9 Qzdc3 Qz4a.
Import alignment.
Import Qzdc4.
Import Qzdc5 Qzdc6 Qz621 Qzd77 Qzc0 Qzc3.
Import lemmas.
Import asm.
Import panLang.
Import Qzdc7 Qz323 Qzef Qz173 Qz44a Qz318 Qz31e Qz149.
Import Qz4d Qz67 Qzdc8 Qz8c4 Qz8cc.
Local Opaque guestAst guest_table evaluate.
Import Qz906.
Import Qze0 Qzb6 Qz54.
Import Qze09 Qzaa3 Qz9a6 Qz679 Qz1c Qz4f Qz159 Qzfd Qz9d Qz16a.
Import Qze0a Qz184 Qz158 Qz18e Qz4f5 Qz8c Qz55.

Import Qz1d34 Qz1e19 Qz621 Qz44a Qz318 Qz61b Qz4f9 Qz173 Qze0a Qz18e Qz54 Qz31e.
Import Qze0b.
Local Opaque guest_table evaluate.
Example warm_prefix_plan:
excludes_site copied_warm_call dispatch_member (fee_for 100)=true /\
excludes_site copied_warm_call dispatch_member (fee_for 3000)=true /\
excludes_site copied_warm_call dispatch_member after_warming=true /\
dispatch_member(strlit "warm_address")=true /\dispatch_member(strlit "is_warm_address")=true.
Proof. vm_compute;repeat split;reflexivity. Qed.

Theorem copied_warm_prefix {F}(copied paid:state 64 F) q frame:
code copied=guest_table ->FLOOKUP(globals copied)(strlit "ev")=Some(ValWord frame) ->
reached dispatch_copy_rest copied q paid ->copied_warm_call q=true ->
globals paid=globals copied /\forall a,a<>(frame+n2w 64)%w ->a<>(frame+n2w 184)%w ->memory paid a=memory copied a.
Proof.
intros C Ev At Mark.
destruct warm_prefix_plan as(Hot & Cold & Later & WarmFn & TestFn).
pose proof(proj1 copied_warm_key_scope)as Closed.
assert(Avoid:forall p (s:state 64 F),code s=guest_table ->excludes_site copied_warm_call dispatch_member p=true ->
reached p s q paid ->False).
{ intros p s Cs Check R;pose proof(excluded_reach _ _ Closed _ _ _ _ Cs Check R);congruence. }
rewrite(proj1 cold_access_shape)in At.
destruct(reach_first _ _ _ _ At)as[(<- & _)|(p & st & Step & R)];[discriminate Mark|].
inversion Step;subst.
- exfalso;eapply Avoid;[| |exact R];[exact C|eapply excluded_body;[exact Closed|exact C|eassumption|exact TestFn]].
- match goal with En:Qz81.entry_call _ _ _ _ _ _ |- _=>destruct En as(vs & Args & Look & _)end.
assert(Fn:FLOOKUP guest_table(strlit "is_warm_address")=Some([(strlit "addr",One)],(function_body guestFn_is_warm_address,One)))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ C Fn Look)as BodyEq;rewrite BodyEq in *.
match goal with E:evaluate(function_body guestFn_is_warm_address,?x)=(_,?z) |- _=>
pose proof(warm_lookup_data_frame x z _ C E)as Data end.
lazymatch type of R with reached _ ?x _ _=>set(mid:=x)in * end.
assert(Mem:memory mid=memory copied)by exact(f_equal fst Data).
assert(Glob:globals mid=globals copied)by exact(f_equal snd Data).
assert(Cm:code mid=guest_table)by exact(child_code _ _ _ _ C Step).
rewrite(proj2 cold_access_shape)in R.
destruct(reach_first _ _ _ _ R)as[(<- & _)|(p1 & s1 & SeqEdge & R1)];[discriminate Mark|].
inversion SeqEdge;subst.
2:{ exfalso;eapply Avoid;[exact(child_code _ _ _ _ Cm SeqEdge)|exact Later|exact R1]. }
destruct(reach_first _ _ _ _ R1)as[(<- & _)|(p2 & s2 & Choice & R2)];[discriminate Mark|].
inversion Choice;subst;match type of R2 with reached(if ?b then _ else _)_ _ _=>destruct b end.
{ exfalso;exact(Avoid _ _ Cm Hot R2). }
destruct(reach_first _ _ _ _ R2)as[(<- & _)|(p3 & s3 & Pay & R3)];[discriminate Mark|].
inversion Pay;subst.
{ exfalso;exact(Avoid _ _ Cm Cold R3). }
destruct(reach_first _ _ _ _ R3)as[(_ & <-)|(p4 & s4 & Warm & R4)].
2:{ inversion Warm;subst;exfalso;eapply Avoid;[exact(child_code _ _ _ _ (child_code _ _ _ _ Cm Pay) Warm)|eapply excluded_body;[exact Closed|exact(child_code _ _ _ _ Cm Pay)|eassumption|exact WarmFn]|exact R4]. }
match goal with E:evaluate(fee_for 3000,_)=(None,?z) |- _=>
destruct(returning_local_call mid z None _ _ E)as(pc & l & sh & rv & done_ & (vals & _ & L & _) & Call & Fr & Names)end.
assert(Fee:FLOOKUP guest_table(strlit "charge_gas")=Some([(strlit "amount",One)],(function_body guestFn_charge_gas,One)))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ Cm Fee L)as BodyEq2;rewrite BodyEq2 in Call.
assert(Evm:FLOOKUP(globals mid)(strlit "ev")=Some(ValWord frame))by(now rewrite Glob).
destruct(charge_gas_frame (set_locals l(dec_clock mid))done_ frame rv Evm Call)as(G & Word).
split;[change(globals(state_frame s3)=globals copied);rewrite Fr;exact(eq_trans G Glob)|].
intros a A B;change(memory(state_frame s3)a=memory copied a);rewrite Fr;exact(eq_trans(Word a A B)(f_equal(fun m=>m a)Mem)).
Qed.

Import Qz1e09 Qzde Qz4a Qzd4.
Import Parameters.
Definition copied_warm_header {F}(s:state 64 F)frame msg:=
exists tab,gas_cell s frame 168=Word tab /\ordinary_warm_target s msg tab /\
w2n msg+176<=scratchStart /\w2n tab+88<=scratchStart.

Theorem copied_warm_target_before_set {F}(mid u en:state 64 F) q frame msg tab:
code mid=guest_table ->FLOOKUP(globals mid)(strlit "ev")=Some(ValWord frame) ->frame_record frame ->
reached dispatch_copy_rest mid q u ->copied_warm_call q=true ->state_frame en=state_frame u ->
copied_warm_header mid frame msg ->gas_cell en frame 168=Word tab ->ordinary_warm_target en msg tab.
Proof.
intros C Ev (Lo & Hi & Al) At Mark Same (w & Handle & (Slot & Head) & Msg & Tab) Seen.
pose proof(proj2(copied_warm_prefix mid u q frame C Ev At Mark))as Keep.
assert(Dim:w2n frame+280<=dimword 64)by(unfold scratchEnd in Hi;change(dimword 64)with 18446744073709551616;lia).
assert(WordFrame:forall base off,w2n base+off+8<=dimword 64 ->
w2n base+off<>w2n frame+64 ->w2n base+off<>w2n frame+184 ->
gas_cell en base off=gas_cell mid base off).
{ intros base off Limit A B;unfold gas_cell;rewrite(f_equal (@memory _ _)Same:memory en=memory u);apply Keep;
intro E;apply(f_equal w2n)in E;rewrite !frame_slot_offset in E by lia;lia. }
rewrite(WordFrame frame 168 ltac:(lia) ltac:(lia) ltac:(lia)),Handle in Seen;injection Seen as <-.
split;[rewrite(WordFrame msg 152 ltac:(lia) ltac:(lia) ltac:(lia));exact Slot|
rewrite(WordFrame w 72 ltac:(lia) ltac:(lia) ltac:(lia));exact Head].
Qed.
End Qz1e1a.

Module Qz1e1b.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qzddd Qzd4 Qz4a.
Open Scope N_scope.

Import Qz19d1 Qze97 Qzc08 Qze96 Qzc06 Qz670 Qz159 Qzd65 Qzd60 Qz6a4 Qz4f.
Import Qzf0d Qze99 Qz1e09 Qz1e1a Qz9d.
Import Qzde.
Definition dispatch_warm_header {F}(s:state 64 F)frame msg:=
exists tab,gas_cell s frame 168=Word tab /\ordinary_warm_target s msg tab.
Theorem allocated_warm_header {F}(gate mid:state 64 F)frame msg bs tx fence first key owns:
runtime_tables_owning gate bs tx msg fence first owns ->heap_ptr_at gate key ->
frame_record frame ->unchanged_around_bytes gate mid (w2n key)20 ->w2n key+24<=scratchStart ->
dispatch_warm_header gate frame msg ->copied_warm_header mid frame msg.
Proof.
intros(h & os & fs & ws & H & A & Max & BL & TL & MF & Fst & Limit & Bs & Ts & Block & Tx & Warm & Gr & ND & Bounds)
Ptr (Lo & Hi & Al) Keep Room (tab & Slot & (Field & Head)).
unfold heap_ptr_at in Ptr,H;rewrite Ptr in H;injection H as <-.
inversion Warm as[|spec item tail rest Fields Rest];subst.
destruct Fields as((_ & S) & Bytes & _);change(gas_cell gate msg 152=Word(table_address item))in S.
rewrite Field in S;injection S as ->.
destruct(proj1(proj1 Gr item(in_or_app (os++fs) (item::rest) item (or_intror(or_introl eq_refl)))))as(L & Width & Wide & Live).
pose proof(reusable_table_contents_segments _ _ _ _ _ _ Live L Wide (table_address item)88 (or_introl(conj eq_refl eq_refl)))as Size.
assert(FrameEnd:w2n frame+280<=dimword 64)by(unfold scratchEnd in Hi;change(dimword 64)with 18446744073709551616;lia).
exists(table_address item);unfold ordinary_warm_target,gas_cell in *;split.
- rewrite Keep;[exact Slot|right;rewrite frame_slot_offset by lia;lia].
- split;[split|lia];rewrite Keep;try assumption;left;rewrite frame_slot_offset by(pose proof(w2n_lt key);lia);lia.
Qed.
End Qz1e1b.

Module Qz1e1c.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qz5 Qz81 Qze1 Qz42 Qz318 Qz44a Qz4f9.
Import Qz5f3 Qz479 Qze37 Qz60c Qz55 Qz31e Qzf7.
Import Qz1d2e.
Section Prefix.
Variables (mark:prog 64->bool)(allow:funname->bool)(leaf:prog 64->bool)(callee:prog 64->funname->bool).
Fixpoint site_prefix_check(p:prog 64):bool:=
if excludes_site mark allow p then true else match p with
|Dec _ _ _ b=>site_prefix_check b
|Seq a b=>site_prefix_check a &&site_prefix_check b &&(excludes_site mark allow b ||site_invariant_check leaf callee a)
|If _ a b=>site_prefix_check a &&site_prefix_check b
|While _ b=>site_prefix_check b &&ordinary_with_bytes b &&site_invariant_check leaf callee b
|DecCall _ _ f _ b=>allow f &&(excludes_site mark allow b ||callee p f) &&site_prefix_check b
|Call(Some(_,None))f _=>allow f
|_=>false end.
Context {F:Type}(root:prog 64)(start:state 64 F)(P:state 64 F->Prop).
Hypothesis same:forall s t,memory_globals t=memory_globals s ->P s ->P t.
Hypothesis leaves:forall p,leaf p=true ->preserves_phrase root start P p.
Hypothesis calls:forall p f args,callee p f=true ->calls_here p f args ->preserves_invocation root start P p f args.
Hypothesis closed:forallb(excluded_entry mark allow)(functions guestAst)=true.
Theorem site_prefix_sound p:site_prefix_check p=true ->forall s q t,code s=guest_table ->
reached root start p s ->P s ->reached p s q t ->mark q=true ->P t.
Proof.
induction p;intros Check st site fin C Root Init At Mark;cbn[site_prefix_check]in Check;
match type of Check with context[if ?test then _ else _]=>destruct test eqn:Safe end;
try solve[pose proof(excluded_reach mark allow closed _ _ _ _ C Safe At);congruence];try discriminate Check;
destruct(reach_first _ _ _ _ At)as[(_ & ->)|(x & u & Edge & Tail)];try exact Init;
pose proof(child_code _ _ _ _ C Edge)as Cu;pose proof(reached_child _ _ _ _ _ _ Root Edge)as Next;
repeat rewrite andb_true_iff in Check.
- inversion Edge;subst;eapply IHp;[exact Check|exact Cu|exact Next|exact(same st (set_var m val st) eq_refl Init)|exact Tail|exact Mark].
- destruct Check as((L & R) & Prefix);inversion Edge;subst.
+ eapply IHp1;eassumption.
+ eapply IHp2;[exact R|exact Cu|exact Next| |exact Tail|exact Mark].
apply orb_true_iff in Prefix as[Bad|Good];[pose proof(excluded_reach mark allow closed _ _ _ _ Cu Bad Tail);congruence|].
eapply(site_invariant_check_sound root start P same leaf callee leaves calls _ Good);[eapply reached_child;[exact Root|apply seq_left_run]|exact Init|eassumption|exact Logic.I].
- destruct Check as(L & R);inversion Edge;subst;match type of Tail with reached(if ?g then _ else _)_ _ _=>destruct g end;[eapply IHp1|eapply IHp2];eassumption.
- destruct Check as((Prefix & Ordinary) & Body).
destruct(reached_ordinary_while_entries root start P e p same Ordinary
(site_invariant_check_sound root start P same leaf callee leaves calls _ Body) st site fin Root Init At)
as(head & AtHead & Live & [(_ & ->)|(BodyAt & BodyLive & InBody)]).
+ exact Live.
+ assert(StartCode:code start=guest_table)by(rewrite <-(reached_code _ _ _ _ Root);exact C).
exact(IHp Prefix _ _ _ (path_code _ _ StartCode _ _ BodyAt)BodyAt BodyLive InBody Mark).
- destruct o as[[dst [handler|]]|];try discriminate Check;inversion Edge;subst.
match goal with E:Qz81.entry_call _ _ _ _ _ _ |- _=>pose proof(excluded_body mark allow closed _ _ _ _ _ _ C E Check)as Off end.
pose proof(excluded_reach mark allow closed _ _ _ _ Cu Off Tail);congruence.
- destruct Check as((Allowed & Effect) & Rest);inversion Edge;subst.
+ match goal with E:Qz81.entry_call _ _ _ _ _ _ |- _=>pose proof(excluded_body mark allow closed _ _ _ _ _ _ C E Allowed)as Off end.
pose proof(excluded_reach mark allow closed _ _ _ _ Cu Off Tail);congruence.
+ apply orb_true_iff in Effect as[Excluded|Paid].
{ pose proof(excluded_reach mark allow closed _ _ _ _ Cu Excluded Tail);congruence. }
eapply IHp;[exact Rest|exact Cu|exact Next| |exact Tail|exact Mark].
lazymatch goal with E:Qz81.entry_call _ _ _ _ _ _,B:evaluate(_,_)=(Some(panSem.Return _),?z) |- _=>
lazymatch goal with |-P ?endp=>apply(same z endp eq_refl)end;eapply(calls (DecCall m (shape_of val) m0 l x) m0 l Paid (conj eq_refl eq_refl));[exact Root|exact Init|exact E|exact B|exact Logic.I]end.
Qed.
End Prefix.
End Qz1e1c.

Module Qz1e1d.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import asm.
Import Qz1e Qz81 Qze1 Qz18 Qz31e Qz8c Qz2ac Qz3 Qz5 Qz8f Qze89 Qz473 Qz477 Qz890.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz873 Qz1d2f Qzcde Qzcdf Qz8c3 Qz32b Qz330 Qz6fb Qzdee Qze3 Qz1 Qz173 Qz17c ProtectedGlobal Qz2b5 Qz150.
Import Qz44a Qz323 Qzef Qzd77 Qz382 Qz149 Qz1d30 Qz621 Qzdc8 Qzdc7 Qz8da Qzcc6 Qz61b Qz318 Qz620 Qz42 Qz4f9 Qz4a Qz51 Qzd4 Qz60e Qzdc6 Qz8b1.
Import Qz1d31.
Definition creation_read_site(q:prog 64):=match q with
|DecCall _ _ name _ _=>bool_decide(name=strlit "get_pre_state_account")
|_=>false end.
Definition noncreation_dispatch_tail:=Dec(strlit "recipient")One recipient_load recipient_reads.
Example noncreation_read_exclusion:
forallb(excluded_entry creation_read_site dispatch_member)(functions guestAst)=true /\
excludes_site creation_read_site dispatch_member noncreation_dispatch_tail=true.
Proof. vm_compute;split;reflexivity. Qed.

Theorem ordinary_creation_read_excluded {F}(en u:state 64 F) ev msg bs q f args:
code en=guest_table ->FLOOKUP(globals en)(strlit "ev")=Some(ValWord ev) ->
memaddrs en(ev+n2w 112)%w ->gas_cell en ev 112=panSem.Word msg ->ordinary_recipient_cells en msg bs ->
reached dispatch_body en q u ->calls_here q f args ->creation_read_site q=false.
Proof.
intros C Ev D Link (ptr & Low & High & Target & Dest) Visit Here.
rewrite dispatch_reads_message in Visit;destruct(reach_first _ _ _ _ Visit)as[(<- & _)|(p & t & First & Tail)];[contradiction|].
inversion First;subst;pose proof(frame_slot_read en ev 112 msg Ev D Link)as Read.
match goal with E:eval en _=Some _ |- _=>rewrite Read in E;injection E as <- end.
set(s:=set_var(strlit "msg")(ValWord msg)en)in *.
assert(M:has_word s(strlit "msg")msg)by(unfold s;apply bind_same).
assert(Zero:forall w,eval s route_guard=Some(ValWord w) ->w=n2w 0).
{ intros w G;change(eval s(Cmp Equal message_target_load(panLang.Const(n2w 0)))=Some(ValWord w))in G;cbn[eval]in G.
destruct(eval s message_target_load)as[[[v]| |]|]eqn:V;try discriminate G.
destruct(frame_operand_cell s _ 24 v V)as(m & Ptr & T);unfold has_word in Ptr,M;rewrite M in Ptr;injection Ptr as <-.
change(gas_cell en msg 24=Word v)in T;rewrite Target in T;injection T as <-.
change(Some(ValWord(if bool_decide(ptr=n2w 0)then n2w 1 else n2w 0))=Some(ValWord w))in G.
destruct(bool_decide(ptr=n2w 0))eqn:Z;[apply bool_decide_spec in Z;subst ptr;change(sourceBase<=0)in Low;unfold sourceBase in Low;lia|now injection G]. }
rewrite recipient_prefix in Tail.
destruct(ProofBatch0054.Qzdc8.past_skipped_branch _ _ _ _ _ _ _ _ Zero Here Tail)as(R1 & _).
exact(excluded_reach creation_read_site dispatch_member (proj1 noncreation_read_exclusion)
noncreation_dispatch_tail s q u C (proj2 noncreation_read_exclusion) R1).
Qed.
End Qz1e1d.

Module Qz1e1e.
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
Import Qze39 Qze3c Qzaa3 Qz870 Qzaa2 Qz621 Qze38 Qz31e Qz60c Qz479 Qz81 Qze1 Qz318 Qzab4 Qz616 Qz4f5 Qz56 Qz17a Qz4e8 Qz17b Qz17c Qz3e4.
Open Scope N_scope.
Import Qz5 Qzd4 Qz4a Qzde Qz1e1b Qz1e1a Qz1e09 Qze11.
Import Parameters.
Local Opaque evaluate guest_table guestAst.
Import Qz1e1c Qz1d31 Qz1e1d.
Definition allocation_query_site q:=creation_read_site q ||recipient_call_mark q.
Definition allocation_prefix_call q f:=dispatch_reader f ||fee_entry f ||allocation_query_site q.
Example allocation_prefix_check:
forallb(excluded_entry dispatch_alloc_mark dispatch_member)(functions guestAst)=true /\
site_prefix_check dispatch_alloc_mark dispatch_member pure_statement allocation_prefix_call dispatch_body=true.
Proof. vm_compute;split;reflexivity. Qed.




Definition warm_header_address (frame msg tab addr:word 64):=
addr=(frame+n2w 168)%w \/addr=(msg+n2w 152)%w \/addr=(tab+n2w 72)%w.
End Qz1e1e.

Module Qz1e1f.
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
Import Qz2eb Qz2e3 Qz2c8 Qz2ea Qz2c7.
Open Scope N_scope.
Import Qz2ec Qzec Qzeb Qz8c Qzd4 Qz5 Qz3 Qz1 Qz1b0 Qz2c Qzc Qz40.
Import Qz3bd Qz2eb Qz1b3 Qz1bd Qz2ea.
Import Qzf2 Qz2c9 Qz149.
Import Qz68 Qz3b9 Qz3bf.
Import Qz3c0.
Import Qz1b4 Qz2ed Qz3c1 Qz3c2 Qz2ca Qz81 Qz2e2.
Import Qz2b5 ProtectedGlobal Qz1af Qz3c4 Qz3c7 Qz3c3.
Import Qz3c8 Qz3c9 Qz3ca Qz3be.
Import Qz3d1 Qz3d2 Qz18 Qz3cd Qz2b6 Qz2c2 Qz4a.
Import Qz3d3 Qz3dd Qz3db Qz3dc Qz2ee Qz1a9 Qz55 Qz54 Qz3de.
Import Qz3df Qz3e1.
Local Opaque evaluate.
Import Qz327 Qz3e2 Qz1da Qz321 Qz8f Qz326 Qz1c7 Qze1 Qz1e.
Import SourceSemantics.
Import Qz23 Qz173.
Import Qz17c Qz3e4 Qz17b Qz17a Qz479 Qz31e Qz473.
Import Qz60b Qz60d Qz3e2 Qz3de Qz327 Qz60a Qz469.
Import Qz60e Qz32b Qz329 Qz49f Qzf2 Qz2ac.
Import Qz611.
Import Qz47a Qz74 Qz614 Qz616 Qz617 Qz60c Qz615 Qz4f5 Qz56 Qz612 Qz477 Qzde Qz50 Qz51 Qz618 Qz36d Qz4e8.
Import Qzd3 Qz61a Qz61b Qz61c Qz318 Qz44a Qz42 Qz4f9.
Import Qz4a Qz610 Qz61d.
Import asm.
Import panLang.
Import Qz621 Qz86f Qz620.
Import Parameters.
Import Qz170.
Import Qz870 Qzaa2 Qzaa3 Qze3.
Import Qzaa4 Qzaa5.
Import Qzaa6 Qz6ac Qzaa7 Qzaa9 Qz3de Qz625 Qz23 Qz450.
Import SourceSemantics Parameters.
Import Qzaaa.
Import Qzaac.
Import Qzaae Qzaad.
Import Qzaaf Qz1e1e Qzdc6 Qz31f Qz32a Qz8aa Qz54.
Lemma authorization_saved_word {F}(en:state 64 F) ev msg addr:
mapped en ->FLOOKUP(globals en)(strlit "ev")=Some(ValWord ev) ->handler_frame_cells ev ->
gas_cell en ev 112=panSem.Word msg ->w2n addr+8<=w2n ev+192 ->addr<>(msg+n2w 48)%w ->
(forall p s args b ls rt r t,reached depth_prepare en p s ->calls_here p(strlit "set_delegation")args ->
Qz81.entry_call s(strlit "set_delegation")args b ls rt ->
evaluate(b,set_locals ls(dec_clock s))=(r,t) ->finish_or_error r ->memory t addr=memory s addr) ->
dispatch_prefix_frame en addr depth_authorizations.
Proof.
intros M Ev Cells Value Below Apart Delegate initial final At Run.
set(P:=fun s:state 64 F=>memory s addr=memory initial addr).
assert(Same:forall s t:state 64 F,memory_globals t=memory_globals s ->P s ->P t).
{ intros s t Eq;unfold P;rewrite(f_equal fst Eq:memory t=memory s);auto. }
assert(Dom:memaddrs en (ev+n2w 112)%w) by(rewrite(proj2 M);apply(proj2 Cells);try lia;reflexivity).
assert(Act:preserves_phrase depth_prepare en P depth_authorizations).
{ refine(invariant_check_sound depth_prepare en P Same direct_prepare authorization_call _ _ _ authorization_plan).
- intros p Q s r t Visit Prior E Flow;unfold direct_prepare in Q;apply orb_true_iff in Q as[Pure|Q].
+ exact(Same _ _ (arithmetic_read_only_sound _ (@no_reads_sound F) p Pure s t r (path_code _ _ (proj1 M) _ _ Visit) E) Prior).
+ pose proof(path_mapped _ _ _ _ M Visit) as Ms.
pose proof(proj2(reached_keeps_key _ _ (proj1 active_writer_table) _ _ _ _ (proj1 M) depth_keeps_active Visit)) as Global.
assert(Active:FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev)) by exact(eq_trans Global Ev).
destruct(prepare_store_exact p Q) as[Eq|[Eq|Eq]];subst p;pose proof(normal_store_flow _ _ _ _ _ E Flow) as ->;unfold P in *.
* rewrite(store_above _ _ _ _ _ (w2n ev+200) Ms (gas_address_eval s _ ev 200 Active) ltac:(rewrite frame_slot_offset by(pose proof(proj1 Cells);lia);lia) E);
[exact Prior|lia].
* rewrite(store_above _ _ _ _ _ (w2n ev+192) Ms (gas_address_eval s _ ev 192 Active) ltac:(rewrite frame_slot_offset by(pose proof(proj1 Cells);lia);lia) E);
[exact Prior|lia].
* pose proof(reservoir_message_read en s ev msg (proj1 M) Ev Dom Value Visit)as Local.
destruct(gas_cell s ev 72)as[w]eqn:W.
assert(D:memaddrs s(ev+n2w 72)%w) by(rewrite(proj2 Ms);apply(proj2 Cells);try lia;reflexivity).
destruct(stored_word s t _ _ _ _ (increment_eval s _ msg (n2w 48) Local) (frame_slot_read s ev 72 w Active D W) E)as(_ & _ & Keep).
rewrite Keep;[exact Prior|exact Apart].
- intros p f args Q Here s b ls rt r t Visit Prior Enter E Flow;unfold authorization_call in Q;apply orb_true_iff in Q as[H|H];apply bool_decide_spec in H;subst f;
pose proof(path_code _ _ (proj1 M) _ _ Visit) as C;pose proof Enter as(vs & _ & L & _).
+ unfold P in *;rewrite(Delegate p s args b ls rt r t Visit Here Enter E Flow);exact Prior.
+ assert(Fn:FLOOKUP guest_table(strlit "frame_state_gas_used")=Some([(strlit "e",One)],(function_body guestFn_frame_state_gas_used,One))) by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ C Fn L) as ->.
exact(Same _ _ (arithmetic_read_only_sound _ (@no_reads_sound F) (function_body guestFn_frame_state_gas_used) eq_refl (set_locals ls(dec_clock s)) t r C E) Prior). }
exact(Act initial None final At eq_refl Run Logic.I).
Qed.

Theorem authorization_dispatch_word {F}(en call:state 64 F) ev msg addr:
mapped en ->FLOOKUP(globals en)(strlit "ev")=Some(ValWord ev) ->handler_frame_cells ev ->
gas_cell en ev 112=panSem.Word msg ->w2n addr+8<=w2n ev+192 ->addr<>(msg+n2w 48)%w ->
(forall p s args b ls rt r t,reached depth_prepare en p s ->calls_here p(strlit "set_delegation")args ->
Qz81.entry_call s(strlit "set_delegation")args b ls rt ->
evaluate(b,set_locals ls(dec_clock s))=(r,t) ->finish_or_error r ->memory t addr=memory s addr) ->
reached depth_prepare en dispatch_body call ->memory call addr=memory en addr.
Proof.
intros M Ev Cells Link Lo Apart Del At.
destruct dispatch_call_origin as(D & Parents).
destruct(reached_incoming _ _ _ D Parents depth_prepare en call dispatch_body (proj1 M) eq_refl eq_refl At dispatch_body_marked)
as(site & s & R & _ & [Bad|(f & args & ls & rt & Name & Here & Enter & ->)]);[discriminate Bad|].
unfold dispatch_named in Name;apply bool_decide_spec in Name;subst f.
apply(dispatch_path_sound en addr depth_prepare (installed_dispatch_path en addr
(authorization_saved_word en ev msg addr M Ev Cells Link Lo Apart Del)) en site s (proj1 M)(reached_root _ _)R).
destruct site;cbn[calls_here]in Here;try contradiction;destruct Here as[-> _];reflexivity.
Qed.
End Qz1e1f.

Module Qz1e20.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz473 Qz618 Qzaaf Qz31e Qz3e4 Qz17a Qz4e8 Qz3d2 Qz450 Qz8af Qz4a Qzd4 Qz36d Qz321 Qze0 Qze3 Qz81 Qze1 Qz1e Qz18 Qz5 Qz3 Qz2ac Qz3b4 Qz1 Qz23 Qz5d5 Qz1c7 Qz2b5.
Import Qz55 Qz54 Qz1da Qz1b74 Qz611 Qzd0e Qzd04 Qzaae Qzd08 Qz6b4 Qz60e.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import Qz8b1 Qz621 Qz1d30 Qz1e1f Qz1e09 Qz1e1a Qz1e1e Qzde.
Definition authorization_header_address ev msg tab a:=
warm_header_address ev msg tab a \/a=(msg+n2w 24)%w \/a=(msg+n2w 32)%w.

Theorem dispatch_seed_from_delegation {F}(en call:state 64 F) ev msg bs tab:
mapped en ->active_child en ev ->handler_frame_cells ev ->frame_record ev ->
gas_cell en ev 112=Word msg ->ordinary_recipient_cells en msg bs ->
gas_cell en ev 168=Word tab ->ordinary_warm_target en msg tab ->
w2n msg+176<=w2n tab ->w2n tab+88<=scratchStart ->
(forall p s args b ls rt r t,reached depth_prepare en p s ->calls_here p(strlit "set_delegation")args ->
Qz81.entry_call s(strlit "set_delegation")args b ls rt ->
evaluate(b,set_locals ls(dec_clock s))=(r,t) ->finish_or_error r ->
forall a,authorization_header_address ev msg tab a ->memory t a=memory s a) ->
reached depth_prepare en dispatch_body call ->
ordinary_recipient_cells call msg bs /\gas_cell call ev 168=Word tab /\ordinary_warm_target call msg tab.
Proof.
intros M Ev Cells (Lo & Hi & Al) Link (ptr & Low & High & Src & Dest) Handle (Slot & Head) Floor Bound Del To.
assert(Dim:w2n ev+280<=dimword 64)by exact(proj1 Cells).
assert(Frame:forall a,authorization_header_address ev msg tab a ->memory call a=memory en a).
{ intros a Member;refine(authorization_dispatch_word en call ev msg a M Ev Cells Link _ _ _ To).
- destruct Member as[[Eq|[Eq|Eq]]|[Eq|Eq]];subst a;rewrite frame_slot_offset by lia;lia.
- intros E;apply(f_equal w2n)in E;destruct Member as[[Eq|[Eq|Eq]]|[Eq|Eq]];subst a;rewrite !frame_slot_offset in E by lia;lia.
- intros p s args b ls rt r t At H Enter Run Flow;exact(Del p s args b ls rt r t At H Enter Run Flow a Member). }
unfold ordinary_warm_target,ordinary_recipient_cells,gas_cell in *.
split;[exists ptr;split;[exact Low|split;[exact High|split]]|split;[|split]];
rewrite Frame by(unfold authorization_header_address,warm_header_address;tauto);assumption.
Qed.
End Qz1e20.

Module Qz1e21.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import asm.
Import Qz1e Qz81 Qze1 Qz18 Qz31e Qz8c Qz2ac Qz3 Qz5 Qz8f Qze89 Qz473 Qz477 Qz890.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz873 Qz1d2f Qzcde Qzcdf Qz8c3 Qz32b Qz330 Qz6fb Qzdee Qze3 Qz1 Qz173 Qz17c ProtectedGlobal Qz2b5 Qz150.
Import Qz44a Qz323 Qzef Qzd77 Qz382 Qz149 Qz1d30 Qz621 Qzdc8 Qzdc7 Qz8da Qzcc6 Qz61b Qz318 Qz620 Qz42 Qz4f9 Qz4a Qz51 Qzd4 Qz60e Qzdc6 Qz8b1.
Import Qz1d31 Qz1d32 Qz1e0f.
Import Qz1d34 Qz870 Qzaa2.
Lemma recipient_writer_site q f args:
recipient_call_mark q=true ->calls_here q f args ->
dispatch_data_writer f=true /\f<>strlit "memcpy" /\dispatch_outer_site q f=true.
Proof.
intros Primary Here.
assert(Outer:dispatch_outer_site q f=true).
{ unfold dispatch_outer_site;rewrite Primary;destruct(negb _),(bool_decide _);reflexivity. }
split;[|split;[|exact Outer]];clear Outer;
destruct q;cbn[recipient_call_mark]in Primary;try discriminate;destruct Here as[<- <-];
repeat match type of Primary with context[match ?v with _=>_ end]=>destruct v;try discriminate Primary end;
apply andb_true_iff in Primary as[_ FQ];apply orb_true_iff in FQ as[FQ|FQ];apply bool_decide_spec in FQ;subst;
first[reflexivity|discriminate].
Qed.
End Qz1e21.

Module Qz1e22.
Import Base Classical.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz479 Qz478 Qz55 Qz81 Qze1 Qz31e Qz5 Qz3.
Import Qz5f3 Qz365.
Import Qz18 Qz1e Qze3 Qz54 Qz2ac Qz7ca.
Import Qz1e1c Qz318.
Theorem mapped_site_prefix_check {F} root(start:state 64 F)(P:state 64 F->Prop) mark allowed leaf allow p:
mapped start ->
(forall x y,mapped x ->memory_globals y=memory_globals x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y) ->
(forall q,leaf q=true ->preserves_phrase root start P q) ->
(forall site f args,allow site f=true ->calls_here site f args ->preserves_invocation root start P site f args) ->
forallb(excluded_entry mark allowed)(functions guestAst)=true ->
site_prefix_check mark allowed leaf allow p=true ->forall st site fin,
reached root start p st ->P st ->reached p st site fin ->mark site=true ->P fin.
Proof.
intros M Move Leaves Calls Closed Check.
set(Live:=fun x:state 64 F=>exists u,mapped u /\P u /\memaddrs u=memaddrs start /\be u=be start /\memory_globals x=memory_globals u).
assert(Same:forall x y:state 64 F,memory_globals y=memory_globals x ->Live x ->Live y).
{ intros x y G (u & Mu & Pu & Du & Bu & Gu);exists u;exact(conj Mu(conj Pu(conj Du(conj Bu(eq_trans G Gu))))). }
assert(Get:forall q x,reached root start q x ->Live x ->P x).
{ intros q x At (u & Mu & Pu & Du & Bu & Eq).
refine(Move u x Mu Eq _ _ Pu);[rewrite Du,(proj2 M),(proj2(path_mapped _ _ _ _ M At));reflexivity|rewrite Bu;exact(reached_byte_order _ _ _ _ At)]. }
assert(Pack:forall x,mapped x ->be x=be start ->P x ->Live x).
{ intros x Mx B Px;exists x;split;[exact Mx|split;[exact Px|split;[rewrite(proj2 Mx),(proj2 M);reflexivity|auto]]]. }
assert(Run:forall st site fin,code st=guest_table ->reached root start p st ->Live st ->
reached p st site fin ->mark site=true ->Live fin).
{ refine(site_prefix_sound mark allowed leaf allow root start Live Same _ _ Closed p Check).
- intros q Leaf x r t At Prior E Flow;pose proof(path_mapped _ _ _ _ M At)as Mx.
apply(Pack t (mapped_preserved _ _ _ _ E Mx)).
+ exact(eq_trans(proj1(proj2(proj2(evaluate_invariants _ _ _ _ E))))(reached_byte_order _ _ _ _ At)).
+ exact(Leaves q Leaf x r t At (Get q x At Prior) E Flow).
- intros q f args Test Here x b ls rt r t At Prior Enter E Flow;pose proof(path_mapped _ _ _ _ M At)as Mx.
apply(Pack t (mapped_preserved _ _ _ _ E (Mx:mapped(set_locals ls(dec_clock x))))).
+ exact(eq_trans(proj1(proj2(proj2(evaluate_invariants _ _ _ _ E))))(reached_byte_order _ _ _ _ At)).
+ exact(Calls q f args Test Here x b ls rt r t At (Get q x At Prior) Enter E Flow). }
intros st site fin At Prior To Mark.
pose proof(path_mapped _ _ _ _ M At)as Ms.
apply(Get site fin (reached_trans _ _ _ _ _ _ At To)).
exact(Run st site fin (proj1 Ms) At (Pack st Ms (reached_byte_order _ _ _ _ At) Prior) To Mark).
Qed.
End Qz1e22.

Module Qz1e23.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qzf31 Qze50 Qz4a Qz8b1 Qz54 Qze3 Qz4f Qz61a Qz473 Qzaad Qzaaf Qz616 Qz4f5 Qz55 Qz56 Qz36d Qz618 Qz60c Qz479 Qzab4 Qz477 Qz4e8 Qzde Qz2ec Qz50 Qz51 Qz8c Qzd4 Qz1 Qz3e4 Qz17c Qz81 Qz31e Qze1 Qz2ac Qz18 Qz17b Qz1e Qz5 Qz3 Qz17a Qz74 Qz149 Qz173.

Open Scope N_scope.
Local Opaque evaluate.

Import Qz1d2b Qz1c6c Qz170e Qz16af Qz170b Qzf0d Qz1d2a Qz140e Qz670 Qz621 Qz870 Qzaa2 Qz620 Qz1d2c Qz150a Qz123e Qz16f7 Qz19d2 Qz107e Qz36e Qz2b5 Qz159 Qzc09 Qzc0c Qzaa4 Qzaa5.
Import Qzaa3 Qz1d2d.
Import Qz1d34 Qz1e22 Qz1e1c Qz1e1e Qz1d31 Qz1e1d Qze3c.
Definition allocation_scan_call q f:=
if allocation_query_site q then true else if fee_entry f then true else arithmetic_reader 8 f.
Example allocation_scan_checked:site_prefix_check dispatch_alloc_mark dispatch_member pure_statement allocation_scan_call dispatch_body=true.
Proof. vm_compute;reflexivity. Qed.

Theorem allocation_scan_prefix {F}(en gate:state 64 F) ev msg tab bs pl rows n bo arr tx log buf ws dir floor packet bytes fence first owns:
let scan:=fun s=>registered_scan_tables s bs pl rows n bo arr tx log buf ws dir floor packet bytes msg fence first owns /\index_message_separation s msg in
let words:=fun s:state 64 F=>forall a,warm_header_address ev msg tab a ->memory s a=memory en a in
mapped en ->active_child en ev ->frame_record ev ->handler_frame_cells ev ->
w2n msg+176<=scratchStart ->w2n tab+88<=scratchStart ->
owns fence(w2n first-w2n fence) ->scan en ->
(forall q f args,allocation_query_site q=true ->calls_here q f args ->
preserves_invocation dispatch_body en (fun s=>scan s /\ words s) q f args) ->
reached dispatch_body en dispatch_alloc gate ->scan gate /\words gate.
Proof.
intros scan words M Ev Rec Cells Msg Tab Region Seed Data AtGate.
assert(Same:forall s t,mapped s ->memory_globals t=memory_globals s ->memaddrs t=memaddrs s ->be t=be s ->
scan s /\words s ->scan t /\words t).
{ intros s t Ms Eq D B (Gr & Keep);split.
- exact(registered_scan_same_data s t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Ms(f_equal fst Eq)(f_equal snd Eq)D B Region Gr).
- intros a Member;rewrite(f_equal fst Eq:memory t=memory s);now apply Keep. }
refine(mapped_site_prefix_check dispatch_body en (fun s=>scan s /\words s) dispatch_alloc_mark dispatch_member
pure_statement allocation_scan_call dispatch_body M Same _ _ (proj1 allocation_prefix_check) allocation_scan_checked
en dispatch_alloc gate (reached_root _ _) (conj Seed(fun a _=>eq_refl)) AtGate eq_refl).
- intros q Pure x o y At Prior Run Flow;destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _).
pose proof(path_mapped _ _ _ _ M At)as Mx.
exact(Same x y Mx (arithmetic_read_only_sound no_reads no_reads_sound q Pure x y o (proj1 Mx)Run) D B Prior).
- intros q f args Test Here;unfold allocation_scan_call in Test.
destruct(allocation_query_site q)eqn:Query;[exact(Data q f args Query Here)|].
destruct(fee_entry f)eqn:Fee.
+ intros x p ls rt o y At (Gr & Keep) Enter Run Good;pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof(proj1(proj1 Gr))as(hp & os & fs & warm & Ptr & Al & Max & _).
pose proof(dispatch_fee_names x y _ _ _ _ _ _ (proj1 Mx) Fee Enter Run)as G.
assert(Top:heap_ptr_at y hp)by(unfold heap_ptr_at;rewrite G by(now left);exact Ptr).
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _).
assert(Cur:active_child x ev)by(unfold active_child;rewrite(proj2(reached_keeps_key _ _ (proj1 active_writer_table) _ _ _ _ (proj1 M) dispatch_keeps_ev At));exact Ev).
assert(Outside:forall a,(forall i,List.In i [64;72;184;192] ->a<>(ev+n2w i)%w) ->memory y a=memory x a).
{ intros a Sep;exact(run_memory_cell p(set_locals ls(dec_clock x))a (proj1 Mx)
(fee_outside_offsets x f args p ls rt ev a (proj1 Mx)Cur Cells Sep Fee Enter)
(_,_) (reached_root _ _)(Qz17b.checked_callee _ _ _ _ _ _ (proj1 Mx)Enter)o y Run). }
pose proof(proj1 Rec)as Lo;pose proof(proj1 Cells)as Hi;change(w2n hp<=scratchStart)in Max.
split.
* refine(registered_scan_message_field x y _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ owns hp hp 48
ltac:(lia) ltac:(lia) ltac:(lia) Mx (proj1 Gr)(proj2 Gr) Region Ptr Top Al(conj(N.le_refl _)Max)
(fun k I=>G k(or_intror I)) D B _).
intros a Fit _;apply Outside;intros i I E;apply(f_equal w2n)in E;destruct I as[<-|[<-|[<-|[<-|[]]]]];
rewrite frame_slot_offset in E by lia;lia.
* intros a Member;rewrite Outside;[now apply Keep|].
intros i I E;apply(f_equal w2n)in E;destruct Member as[Eq|[Eq|Eq]];subst a;
destruct I as[<-|[<-|[<-|[<-|[]]]]];rewrite !frame_slot_offset in E by lia;lia.
+ intros x p ls rt o y At Prior (vs & Args & Look & Tick) Run Good;pose proof(path_mapped _ _ _ _ M At)as Mx.
rewrite(proj1 Mx)in Look;destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _).
exact(Same x y Mx (arithmetic_reader_sound 8 f Test vs p ls rt Look (set_locals ls(dec_clock x)) y o (proj1 Mx)Run) D B Prior).
Qed.
End Qz1e23.

Module Qz1e24.
Import Base Classical.
Import words alignment.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qz1 Qz173 Qzaa3 Qz1d32 Qz81 Qze1 Qz1d2f Qz873 Qz61b Qz318 Qz5 Qz3 Qzd62 Qz673 Qze2a Qz621 Qze3.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz31e Qz1d31 Qz1d34 Qzaa2 Qz1d33.
Definition outside_warm_set f:=dispatch_member f &&negb(bool_decide(f=strlit "warm_address")).
Example warm_set_exclusion:forallb(excluded_entry(matches_dispatch_set warm_addresses)outside_warm_set)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.

Theorem dispatch_warm_set_caller {F}(x a:state 64 F) f args body ls rt:
code x=guest_table ->dispatch_data_writer f=true ->Qz81.entry_call x f args body ls rt ->
reached body (set_locals ls(dec_clock x))(dispatch_set_call warm_addresses)a ->f=strlit "warm_address".
Proof.
intros C W En At;destruct(decide(f=strlit "warm_address"))as[E|N];[exact E|].
assert(Out:outside_warm_set f=true).
{ unfold dispatch_data_writer in W;apply existsb_exists in W as(g & In & Eq);apply bool_decide_spec in Eq;subst g.
cbn[map List.In]in In;repeat destruct In as[<-|In];try contradiction;reflexivity. }
pose proof(excluded_body _ _ warm_set_exclusion _ _ _ _ _ _ C En Out)as Safe.
pose proof(excluded_reach _ _ warm_set_exclusion body (set_locals ls(dec_clock x)) _ _ C Safe At)as Bad;discriminate Bad.
Qed.

Lemma copied_warm_shape q f args:
copied_warm_call q=true ->calls_here q f args ->f=strlit "warm_address" /\ args=[Var Local(strlit "daddr")].
Proof.
destruct q;cbn[copied_warm_call];try discriminate;intros Test [<- <-].
repeat match type of Test with context[match ?v with _=>_ end]=>destruct v;try discriminate Test end.
apply andb_true_iff in Test as[A B];apply bool_decide_spec in A,B;subst;auto.
Qed.
Lemma delegated_read_shape q f args:
delegated_key_call q=true ->calls_here q f args ->f=strlit "ext_code_of" /\ args=[Var Local(strlit "daddr")].
Proof.
destruct q;cbn[delegated_key_call];try discriminate;intros Test [<- <-].
repeat match type of Test with context[match ?v with _=>_ end]=>destruct v;try discriminate Test end.
apply andb_true_iff in Test as[A B];apply bool_decide_spec in A,B;subst;auto.
Qed.
Theorem copied_account_set_query {F}(mid u a:state 64 F)q f args p ls rt key top owns tab:
code mid=guest_table ->aligned 3 key ->w2n key+24<=w2n top ->has_word mid(strlit "daddr")key ->
reached dispatch_copy_rest mid q u ->dispatch_data_writer f=true ->dispatch_buffer_site q f=true ->
calls_here q f args ->Qz81.entry_call u f args p ls rt ->reached p(set_locals ls(dec_clock u))(dispatch_set_call tab)a ->
(tab=transaction_reads \/tab=block_reads) ->has_word a(strlit "addr")key /\owned_query 20(add_interval owns key top)key.
Proof.
intros C Al Size Word At W Mark Here En Inside Read.
unfold dispatch_buffer_site in Mark;rewrite W in Mark;cbn in Mark.
apply orb_true_iff in Mark as[Delegated|Warm].
- destruct(delegated_read_shape q f args Delegated Here)as[-> ->].
exact(delegated_read_query mid u a q p ls rt tab key top owns C Word Al Size At Delegated En Inside Read).
- destruct(copied_warm_shape q f args Warm Here)as[-> ->].
pose proof(path_code _ _ C _ _ At)as Cu.
pose proof(excluded_body _ _ read_helpers_closed _ _ _ _ _ _ Cu En eq_refl)as Safe.
pose proof(excluded_reach _ _ read_helpers_closed p (set_locals ls(dec_clock u)) _ _ Cu Safe Inside)as Bad.
destruct Read as[->| ->];discriminate Bad.
Qed.

Lemma outer_dispatch_cold q f args:
dispatch_data_writer f=true ->dispatch_outer_site q f=true ->calls_here q f args ->f<>strlit "warm_address".
Proof.
intros W Test H ->.
unfold dispatch_outer_site in Test;rewrite W in Test.
change((recipient_call_mark q ||plain_dispatch_read q)=true)in Test.
apply orb_true_iff in Test as[T|T].
- destruct q;cbn[recipient_call_mark]in T;try discriminate T.
destruct H as[-> _];repeat match type of T with context[match ?v with _=>_ end]=>destruct v;try discriminate T end.
apply andb_true_iff in T as[_ Bad];discriminate Bad.
- destruct q;cbn[plain_dispatch_read]in T;try discriminate T;destruct H as[-> _];discriminate T.
Qed.
End Qz1e24.

Module Qz1e25.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz1789 Qz16af Qz177c Qz15b8 Qzf0d Qz18 Qz1e Qze3 Qz54 Qz2ac Qz5 Qz3 Qze1 Qz81 Qz11e5 Qz1c3 Qz8f2 Qzce7 Qz10bc Qz64f Qz629 Qzd51 Qz6fe Qz8c Qzdf7 Qz23.
Open Scope N_scope.
Local Abbreviation body := (function_body guestFn_get_code).
Import Qz184 Qzdf6 Qz8b7 Qzd65 Qze97 Qze99 Qz1083 Qz874 Qz873 Qz178a Qzefe Qz670 Qzc08 Qz8c5 Qzc0c Qzc09 Qzed2 Qz159 Qzd4 Qzc06 Qz4a Qz6a5 Qz1 Qzd62 Qze9f Qzd60 Qz6a4 Qz378.
Import lemmas.
Import Qz1395 Qze99 Qzefe Qzd5f Qz6aa Qz143c Qz102c Qzd5d.
Import Qz1e1e Qzde Qz4f.
Lemma warm_header_ranges {F}(s:state 64 F)bs tx msg fence first owns frame tab:
runtime_tables_owning s bs tx msg fence first owns ->gas_cell s msg 152=Word tab ->
frame_record frame ->w2n msg<=w2n tab ->
exists hp,heap_ptr_at s hp /\w2n hp<=w2n heap_limit /\forall a,warm_header_address frame msg tab a ->
(a=(frame+n2w 168)%w /\w2n a=w2n frame+168 /\scratchStart<=w2n a) \/
(w2n msg<=w2n a /\w2n a+8<=w2n hp).
Proof.
intros(hp & os & fs & ws & H & A & Max & BL & TL & MF & Fst & Limit & Bs & Ts & Block & Tx & Warm & Gr & ND & Bounds)
Slot (Lo & Hi & Al) Floor.
inversion Warm as[|spec item tail rest Fields Rest];subst.
destruct Fields as((_ & S) & Bytes & Stride);change(gas_cell s msg 152=Word(table_address item))in S.
rewrite Slot in S;injection S as ->.
destruct(proj1(proj1 Gr item(in_or_app (os++fs) (item::rest) item (or_intror(or_introl eq_refl)))))as(L & Width & Wide & Live).
pose proof(reusable_table_contents_segments _ _ _ _ _ _ Live L Wide (table_address item)88 (or_introl(conj eq_refl eq_refl)))as Size.
exists hp;split;[exact H|split;[exact Max|]].
intros a [E|[E|E]];subst a.
- left;split;[reflexivity|];rewrite frame_slot_offset by(unfold scratchEnd in Hi;change(dimword 64)with 18446744073709551616;lia);lia.
- right;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
- right;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
Qed.
End Qz1e25.

Module Qz1e26.
Import Base.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qzaa9 Qz3de Qz450 Qz64f Qz906 Qzbfc Qz17b Qz2ac Qz18 Qz23 Qze1 Qz81 Qz31e Qz1e Qze3 Qz54 Qz175 Qz5 Qz3.

Open Scope N_scope.
Local Opaque evaluate.

Local Example optional_decl:
FLOOKUP guest_table(strlit "get_account_optional")=
Some([(strlit "addr",One)],(function_body guestFn_get_account_optional,One)).
Proof. vm_compute;reflexivity. Qed.

Local Example empty_decl:
FLOOKUP guest_table(strlit "acct_empty")=
Some([],(function_body guestFn_acct_empty,One)).
Proof. vm_compute;reflexivity. Qed.

Local Definition read_account_helpers f:=
bool_decide(f=strlit "get_account_optional")||bool_decide(f=strlit "acct_empty").

Local Example read_account_checked:
checked_frame_control (fun _=>false) read_account_helpers (function_body guestFn_get_account)=true.
Proof. vm_compute;reflexivity. Qed.

Theorem initialized_empty_account_keeps_high input ctxt initial k s t ret a:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
reached Qz1e.entry_call (set_clock k initial)(function_body guestFn_acct_empty)s ->
scratchStart<=w2n a ->
evaluate(function_body guestFn_acct_empty,s)=(Some(panSem.Return ret),t) ->
memory t a=memory s a.
Proof.
intros Decls Visit Above Run.
set(start:=set_clock k initial)in *.
assert(Map:mapped start).
{ split.
- change(code initial=guest_table);exact(evaluate_decls_functions _ guestAst initial Decls).
- change(memaddrs initial=ordinaryDomain);exact(declaration_domain guestAst _ initial Decls). }
pose proof(path_code _ _ (proj1 Map) _ _ Visit)as Code.
destruct(binding_returns_with_clock _ _ _ _ _ _ _ _ _ _ Visit Run)
as(vs & body & ls & rt & value & mid & last & Args & Lookup & Read & Make & Rest & Tail & Frame & Tick).
lazymatch type of Args with extra.OPT_MMAP _ ?es = _=>set(operands:=es)in * end.
assert(Here:calls_here (function_body guestFn_acct_empty)(strlit "acct_new")operands)
by(split;reflexivity).
assert(Entry:Qz81.entry_call s(strlit "acct_new")operands body ls rt).
{ exists vs;split;[exact Args|split;[exact Lookup|eapply returned_bind_has_clock;exact Run]]. }
assert(Root:global_word start(strlit "empty_trie_root")).
{ change(global_word initial(strlit "empty_trie_root")).
eapply(install_word _ guestAst _ initial false);[discriminate|exact Decls|vm_compute;reflexivity]. }
pose proof(account_constructor_writes start s _ _ body ls rt a Map
(Qz450.declaration_base _ _ _ Decls)Root Visit Here Entry Above)as Writes.
pose proof(run_memory_cell body (set_locals ls(dec_clock s))a Code Writes
(body,set_locals ls(dec_clock s))(reached_root _ _)
(Qz17b.checked_callee _ _ _ _ _ _ Code Entry)_ _ Make)as Keep.
change(memory(state_frame t)a=memory s a).
rewrite Frame,(direct_return_frame _ _ _ _ Tail);exact Keep.
Qed.

Definition returning_optional_account_cell_from {F} root(start:state 64 F)a:Prop:=
forall s t value,
reached root start(function_body guestFn_get_account_optional)s ->
evaluate(function_body guestFn_get_account_optional,s)=(Some(panSem.Return value),t) ->
memory t a=memory s a.




Theorem initialized_scoped_get_account_keeps_high input ctxt initial k root scope s t ret a:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let start:=set_clock k initial in
reached Qz1e.entry_call start root scope ->
returning_optional_account_cell_from root scope a ->
reached root scope(function_body guestFn_get_account)s ->
scratchStart<=w2n a ->
evaluate(function_body guestFn_get_account,s)=(Some(panSem.Return ret),t) ->
memory t a=memory s a.
Proof.
intros Decls start Root Optional Visit Above Run.
assert(Code:code start=guest_table).
{ change(code initial=guest_table);exact(evaluate_decls_functions _ guestAst initial Decls). }
pose proof(path_code Qz1e.entry_call start Code _ _ Root)as ScopeCode.
set(P:=fun u:state 64 HostMemory.HostMemory=>memory u a=memory s a).
assert(Calls:returning_frame_calls root scope P read_account_helpers).
{ intros f vs body ls rt Allowed Lookup u v value At Eval Before.
unfold read_account_helpers in Allowed;apply orb_true_iff in Allowed as[Name|Name];
apply bool_decide_spec in Name;subst f.
- unfold lookup_code in Lookup;rewrite optional_decl in Lookup.
destruct(_&&_)%bool in Lookup;[injection Lookup as <- _ _|discriminate Lookup].
unfold P in *;change(memory v a=memory s a).
rewrite(Optional u v value At Eval);exact Before.
- unfold lookup_code in Lookup;rewrite empty_decl in Lookup.
destruct(_&&_)%bool in Lookup;[injection Lookup as <- _ _|discriminate Lookup].
unfold P in *;change(memory v a=memory s a).
rewrite(initialized_empty_account_keeps_high input ctxt initial k u v value a Decls (reached_trans _ _ _ _ _ _ Root At) Above Eval);
exact Before. }
exact(checked_normal_frame_control root scope P ScopeCode(fun _=>false)read_account_helpers
Calls ltac:(intros p No;discriminate No) _ read_account_checked s t _ Visit Run Logic.I eq_refl).
Qed.
End Qz1e26.

Module Qz1e27.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import SourceSemantics.
Import Qzbcc Qz8d7 Qz17c Qzbcf Qzab1 Qz450 Qz23 Qz378 Qzd01 Qzcfc Qz18 Qzab4 Qz8e9 Qz5d5 Qz1879 Qze1 Qz630 Qz31e Qz81 Qze3 Qz5 Qz159 Qz473 Qzcf5 Qz1e Qz173 Qzcee Qzd12 Qz187a Qz4f Qzd14.

Open Scope N_scope.
Local Opaque guestAst guest_table evaluate.

Import Qz3 Qz1e1e Qz1e25 Qzf0d Qzde Qz4a Qzd4 Qz709 Qz1e26 Qz16a Qz187b Qz44f.

Theorem primary_witness_header input ctxt s0 k en last rv nib frame msg tab bs tx fence first owns sp lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start after_block_read en ->
runtime_tables_owning en bs tx msg fence first owns ->gas_cell en msg 152=Word tab ->
frame_record frame ->w2n msg<=w2n tab ->w2n msg+176<=scratchStart ->
FLOOKUP(globals en)(strlit "scratch_ptr")=Some(ValWord sp) ->w2n sp<=w2n frame+168 ->
FLOOKUP(globals en)nibble_key=Some(ValWord nib) ->w2n nib+64<=w2n msg ->w2n sponge_frontier<=w2n msg ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
evaluate(after_block_read,en)=(Some(panSem.Return rv),last) ->lower<=clock last ->
forall a,warm_header_address frame msg tab a ->memory last a=memory en a.
Proof.
intros D start At Gr Slot Rec Order Room Sp Cap Nib NBound Sponge U P Run Time a Member.
destruct(warm_header_ranges en bs tx msg fence first owns frame tab Gr Slot Rec Order)as(hp & H & Max & Bounds).
destruct(Bounds a Member)as[(_ & Off & High)|(Lo & End)].
- exact(reached_witness_high_cell input ctxt s0 k en last rv nib a hp sp lower D At High H Max Sp ltac:(lia) U P Time Nib ltac:(lia) Run).
- refine(witness_word_kept en last a rv (path_code _ _ (evaluate_decls_functions _ guestAst s0 D:code start=guest_table) _ _ At) _ Run).
exact(initialized_witness_word input ctxt s0 k en last hp nib a lower rv D At H Max End Nib ltac:(lia) ltac:(lia) U P Run Time).
Qed.

Theorem primary_empty_header input ctxt s0 k en last rv frame msg tab bs tx fence first owns:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start(function_body guestFn_acct_empty)en ->
mapped en ->runtime_tables_owning en bs tx msg fence first owns ->gas_cell en msg 152=Word tab ->
frame_record frame ->w2n msg<=w2n tab ->
evaluate(function_body guestFn_acct_empty,en)=(Some(panSem.Return rv),last) ->
forall a,warm_header_address frame msg tab a ->memory last a=memory en a.
Proof.
intros D start At M Gr Slot Rec Order Run a Member.
destruct(warm_header_ranges en bs tx msg fence first owns frame tab Gr Slot Rec Order)as(hp & H & Max & Bounds).
destruct(Bounds a Member)as[(_ & _ & High)|(Lo & End)].
- exact(initialized_empty_account_keeps_high input ctxt s0 k en last rv a D At High Run).
- exact(empty_account_preserves_older en last hp rv M H Max Run a ltac:(lia)).
Qed.

Theorem primary_key_header {F}(en last:state 64 F)rv buf frame msg tab bs tx fence first owns:
code en=guest_table ->runtime_tables_owning en bs tx msg fence first owns ->gas_cell en msg 152=Word tab ->
frame_record frame ->w2n msg<=w2n tab ->w2n msg+176<=scratchStart ->
FLOOKUP(globals en)(strlit "sk_buf")=Some(ValWord buf) ->w2n buf+52<=w2n msg ->
evaluate(function_body guestFn_sk_make,en)=(Some(panSem.Return rv),last) ->
forall a,warm_header_address frame msg tab a ->memory last a=memory en a.
Proof.
intros C Gr Slot Rec Order Room Buf Before Run a Member.
destruct(warm_header_ranges en bs tx msg fence first owns frame tab Gr Slot Rec Order)as(hp & H & Max & Bounds).
apply(proj2(storage_key_range en last buf rv C Buf ltac:(pose proof(w2n_lt msg);lia) Run));right.
destruct(Bounds a Member)as[(_ & _ & High)|(Lo & End)];lia.
Qed.
End Qz1e27.

Module Qz1e28.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz1789 Qz16af Qz177c Qz15b8 Qzf0d Qz18 Qz1e Qze3 Qz54 Qz2ac Qz5 Qz3 Qze1 Qz81 Qz11e5 Qz1c3 Qz8f2 Qzce7 Qz10bc Qz64f Qz629 Qzd51 Qz6fe Qz8c Qzdf7 Qz23.
Open Scope N_scope.
Local Abbreviation body := (function_body guestFn_get_code).
Import Qz184 Qzdf6 Qz8b7 Qzd65 Qze97 Qze99 Qz1083 Qz874 Qz873 Qz178a Qzefe Qz670 Qzc08 Qz8c5 Qzc0c Qzc09 Qzed2 Qz159 Qzd4 Qzc06 Qz4a Qz6a5 Qz1 Qzd62 Qze9f Qzd60 Qz6a4 Qz378.
Import lemmas.
Import Qz1395 Qze99 Qzefe Qzd5f Qz6aa Qz143c Qz102c Qzd5d.
Definition warm_peer_frame {F}(s t:state 64 F)msg:=forall h ws,
List.Forall2(represents_block_row s msg)message_access_rows ws ->
(forall r,List.In r ws ->reusable_instance_ready s h r) ->
forall r,List.In r ws ->forall b len a,instance_segments r b len ->
contained_word b len a ->memory t a=memory s a.

Theorem warm_peer_header_cells {F}(s t:state 64 F)bs tx msg fence first owns tab:
runtime_tables_owning s bs tx msg fence first owns ->
gas_cell s msg 152=Word tab ->
(forall a,contained_word fence(w2n first-w2n fence)a ->memory t a=memory s a) ->
warm_peer_frame s t msg ->
gas_cell t msg 152=gas_cell s msg 152 /\gas_cell t tab 72=gas_cell s tab 72.
Proof.
intros(hp & os & fs & ws & H & A & Max & BL & TL & MF & Fst & Limit & Bs & Ts & Block & Tx & Warm & Gr & ND & Bounds)
Slot Words Peers.
inversion Warm as[|spec item tail rest Fields Rest];subst.
destruct Fields as((_ & S) & Bytes & Stride);change(gas_cell s msg 152=Word(table_address item))in S.
rewrite Slot in S;injection S as ->.
assert(Ready:forall r,List.In r(item::rest) ->reusable_instance_ready s hp r).
{ intros r InR;exact(proj1(proj1 Gr r(in_or_app (os++fs) (item::rest) r (or_intror InR)))). }
destruct(Ready item(or_introl eq_refl))as(L & Width & Wide & Live).
pose proof(reusable_table_contents_segments _ _ _ _ _ _ Live L Wide (table_address item)88 (or_introl(conj eq_refl eq_refl)))as Size.
unfold gas_cell;split.
- apply Words;unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
- refine(Peers hp (item::rest) Warm Ready item (or_introl eq_refl) (table_address item) 88 _ (or_introl(conj eq_refl eq_refl)) _).
unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
Qed.

Import Qzeff Qzde Qz4f.
Theorem account_row_set_high {F}(s t:state 64 F)bs tx msg fence first owns spec dst key value ret:
runtime_tables_owning s bs tx msg fence first owns ->
((List.In spec(block_rows++[account_index_table]) /\gas_cell s bs(record_offset spec)=Word dst) \/
(List.In spec tx_rows /\gas_cell s tx(record_offset spec)=Word dst)) ->
mapped s ->has_word s(strlit "t")dst ->has_word s(strlit "key")key ->has_word s(strlit "value")value ->
evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
forall a,w2n heap_limit<=w2n a ->memory t a=memory s a.
Proof.
intros(hp & os & fs & ws & H & A & Max & BL & TL & MF & Fst & Limit & Bs & Ts & Block & Tx & Warm & Gr & ND & Bounds)
Choice M D K V Run a Hi.
assert(Bound:exists r,List.In r((os++fs)++ws) /\table_address r=dst).
{ destruct Choice as[(InS & Slot)|(InS & Slot)].
- destruct(row_binding_member s bs _ _ spec Block InS)as(pre & r & post & -> & ((_ & S) & _)).
exists r;split;[apply in_or_app;left;apply in_or_app;left;apply in_or_app;right;now left|rewrite Slot in S;congruence].
- destruct(row_binding_member s tx _ _ spec Tx InS)as(pre & r & post & -> & ((_ & S) & _)).
exists r;split;[apply in_or_app;left;apply in_or_app;right;apply in_or_app;right;now left|rewrite Slot in S;congruence]. }
destruct Bound as(r & InR & <-).
exact(reusable_set_high s t hp r key value ret (proj1(proj1 Gr r InR)) H Max M D K V Run a Hi).
Qed.
End Qz1e28.

Module Qz1e29.
Import Qz8b7.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import Qz102c Qzd5f Qzc08 Qzc09 Qzc06 Qz670 Qz184 Qz159 Qz4a Qzd5e Qzd5d Qz8c5 Qzc0c Qz6a8 Qzd60 Qz6a5 Qz6aa Qzd70 Qzd64 Qzd4 Qz18 Qz1e Qz81 Qze1 Qze3 Qz54 Qz2ac Qz1 Qz4f Qz3 Qz5 Qz17c Qze78 Qz8c2.
Open Scope N_scope.
Import Qz1438 Qz1157 Qz114d Qz1136 Qz114f Qz114e Qz111f Qz10e1 Qz107e Qz10e4 Qz1437.
Import alignment.
Local Abbreviation union_body := (function_body guestFn_htab_union_into).

Import Qz143e Qz143c Qzf0d Qze97 Qzd65 Qz1396 Qz1433 Qzed2 Qz10e4 Qzd62 Qz143f Qz118c Qz1395 Qz116d Qz118b.
Import Qz1458 Qz1787 Qz1573.
Local Abbreviation setter := (function_body guestFn_htab_set).
Import Qz16af Qz1788 Qz16ac Qz178b.
Import Qz662 Qz1e28 Qz17c9 Qz1787 Qz1e1e Qzde.
Import Parameters.
Theorem account_set_header_frame {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet (stop:word 64) owns frame tab spec dst key value ret:
owns bs 80 ->owns tx 72 ->owns fence(w2n first-w2n fence) ->
mapped s ->frame_record frame ->gas_cell s msg 152=Word tab ->
registered_scan_tables s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns ->
((List.In spec(block_rows++[account_index_table]) /\gas_cell s bs(record_offset spec)=Word dst /\block_set_query s tx spec owns key) \/
(List.In spec tx_rows /\gas_cell s tx(record_offset spec)=Word dst /\List.In(record_offset spec)[8;24;40;56] /\
w2n key+record_key_size spec<=dimword 64 /\
(forall x,query_words key(record_key_size spec)x ->exists b len,owns b len /\contained_word b len x))) ->
has_word s(strlit "t")dst ->has_word s(strlit "key")key ->has_word s(strlit "value")value ->
evaluate(setter,s)=(Some(panSem.Return ret),t) ->
forall a,warm_header_address frame msg tab a ->memory t a=memory s a.
Proof.
intros Bs Tx Fence M Rec Tab Scan Choice D K V Run a Member.
destruct(registered_scan_packet_view s _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Scan)as(Runtime & Cat).
destruct Member as[->|Low].
- refine(account_row_set_high s t bs tx msg fence first owns spec dst key value ret Runtime _ M D K V Run _ _).
+ tauto.
+ destruct Rec as(Lo & Hi & _);change(w2n heap_limit)with scratchStart;
rewrite frame_slot_offset by(unfold scratchEnd in Hi;change(dimword 64)with 18446744073709551616;lia);lia.
- assert(Frame:(forall x,contained_word fence(w2n first-w2n fence)x ->memory t x=memory s x) /\warm_peer_frame s t msg).
{ destruct Choice as[(Bin & BSlot & Query)|(Tin & TSlot & Mark & Fit & Query)].
- destruct(bound_block_query_set s t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop spec dst key value ret owns Bs Tx Fence M Runtime Cat Bin BSlot Query D K V Run)as(_ & Words).
split;[exact(fun x=>Words fence _ x Fence)|exact(block_set_keeps_warm_rows s t bs tx msg fence first owns spec dst key value ret Runtime Bin BSlot M D K V Run)].
- destruct(bound_transaction_owned_set s t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop spec dst key value ret owns Bs Tx Fence M Runtime Cat Tin Mark TSlot Fit Query D K V Run)as(_ & Words & Peers).
exact(conj(fun x=>Words fence _ x Fence)Peers). }
destruct(warm_peer_header_cells s t bs tx msg fence first owns tab Runtime Tab (proj1 Frame)(proj2 Frame))as(MsgWord & TabWord).
destruct Low as[->| ->];assumption.
Qed.
End Qz1e29.

Module Qz1e2a.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz1d34 Qz1e Qz3 Qz5 Qz1 Qz18 Qz81 Qze1 Qze3 Qz23 Qz450 Qz11e5 Qzcca Qz6ad Qz6ac Qzfda Qz876 Qz1197 Qz32a Qz1c3 Qz31e Qz382 Qzdef Qz1da Qz3b4 Qz1d2a Qz150a Qz16b0 Qz1e11 Qz1659 Qz10d5 Qzdf7 Qz16a Qz173 Qz123e Qzf0d Qz16af Qz170b Qzd65 Qz670 Qz159 Qz140e Qzd62 Qz8b7 Qz4a Qzd4 Qz2ac Qzd64 Qzd5d Qz8f2 Qz1620 Qz15bf Qz473 Qz4f.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import extra.
Import Qz874 Qz6a5 Qzc08 Qz1e0e Qz1e12 Qz873 Qz1d2f Qz662 Qzd5e Qz8c5 Qz6aa Qz6a8 Qzd60 Qz184 Qz8c2 Qz8c Qz6ac Qz17c.
Local Abbreviation row:=(Build_record_table 40 52 56 8).

Import Qz673 Qz1e0f Qz1e13 Qz1e28 Qz1e29 Qz1e1e Qzde.
Theorem code_set_headers {F}(start x z:state 64 F) body ls rt r bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first frame tab (owns:word 64->N->Prop):
let base:=message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first in
let call:=set_locals ls(dec_clock x)in
let scan:=fun s=>registered_scan_tables s bs pl rows n bo arr tx log buf ws dir floor packet(w2n stop-w2n packet)msg fence first owns /\index_message_separation s msg in
(forall b len,add_interval base packet stop b len ->owns b len) ->
mapped start ->reached Qz1e.entry_call start(dispatch_set_call transaction_code)x ->installed_key_address x ->
Qz81.entry_call x(strlit "htab_set")(table_arguments transaction_code)body ls rt ->
evaluate(body,call)=(r,z) ->finish_or_error r ->scan call ->
frame_record frame ->gas_cell call msg 152=Word tab ->forall a,warm_header_address frame msg tab a ->memory z a=memory call a.
Proof.
intros base call scan Sub M At (bs0 & Bs0 & Sk) En Eval Flow (Gr & Ix) Rec Handle.
pose proof(path_mapped _ _ _ _ M At)as Mx.
destruct(quiet_call_finishes_as_return x z (strlit "htab_set") (table_arguments transaction_code) body ls rt r (proj1 Mx) ltac:(vm_compute;reflexivity) En Eval Flow)as[v ->].
set(key:=block_key_address bs).
pose proof(proj1 Gr)as(h & os & fs & ws0 & Ptr & Al & Max & Bl & Tr & FenceStart & Fit & End & Bs & Ts & Block & Tx & Warm & Group & Unique & Bounds).
change(FLOOKUP(globals x)(strlit "bs")=Some(ValWord bs))in Bs;rewrite Bs in Bs0;injection Bs0 as <-.
assert(OwnKey:owns key 64)by(apply Sub;left;left;apply active_key_region).
assert(Size:w2n key+64<=dimword 64)by(pose proof(Bounds key 64 OwnKey);pose proof(w2n_lt h);lia).
pose proof(reached_code_mark_key start x key(proj1 M)At Sk ltac:(lia))as K.
assert(Tin:List.In row tx_rows)by(unfold tx_rows;cbn[List.In];tauto).
destruct(account_setter_entry x transaction_code body ls rt (proj1 Mx) En)as(-> & holder & dst & actual & (Hg & Dom & Slot & Dst & Key & Val) & Actual).
change(FLOOKUP(globals call)(strlit "ts")=Some(ValWord holder))in Hg;rewrite Ts in Hg;injection Hg as <-.
change(has_word x(strlit "k")actual)in Actual;unfold has_word in Actual,K;rewrite K in Actual;injection Actual as <-.
assert(BsO:owns bs 80)by(apply Sub;left;left;left;left;auto).
assert(TxO:owns tx 72)by(apply Sub;left;left;right;auto).
assert(FenceO:owns fence(w2n first-w2n fence))by(apply Sub;left;right;auto).
refine(account_set_header_frame call z bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns frame tab row dst key (n2w 1) v BsO TxO FenceO Mx Rec Handle Gr _ Dst Key Val Eval).
right;split;[exact Tin|split;[exact Slot|split;[cbn;tauto|split;[change(w2n key+52<=dimword 64);lia|]]]].
intros a(j & J & ->);exists key,64;split;[exact OwnKey|].
change(j<52)in J;unfold contained_word;rewrite(query_cell_address key 52 j ltac:(lia) J).
assert(A:aligned 3 key)by(apply aligned_align);apply aligned_w2n in A;change(w2n key mod 8=0)in A.
pose proof(N.div_mod(w2n key)8 ltac:(discriminate));lia.
Qed.

Theorem address_set_headers {F}(x z:state 64 F) field body ls rt r bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first frame tab (owns:word 64->N->Prop):
let base:=message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first in
let call:=set_locals ls(dec_clock x)in
let scan:=fun s=>registered_scan_tables s bs pl rows n bo arr tx log buf ws dir floor packet(w2n stop-w2n packet)msg fence first owns /\index_message_separation s msg in
(forall b len,add_interval base packet stop b len ->owns b len) ->mapped x ->(field=transaction_reads \/field=block_reads) ->(exists key,has_word x(strlit "addr")key /\owned_query 20 owns key) ->
Qz81.entry_call x(strlit "htab_set")(table_arguments field)body ls rt ->
evaluate(body,call)=(r,z) ->finish_or_error r ->scan call ->
frame_record frame ->gas_cell call msg 152=Word tab ->forall a,warm_header_address frame msg tab a ->memory z a=memory call a.
Proof.
intros base call scan Sub M Cases (key & Named & Query) En Eval Flow (Gr & Ix) Rec Handle.
destruct(quiet_call_finishes_as_return x z (strlit "htab_set") (table_arguments field) body ls rt r (proj1 M) ltac:(vm_compute;reflexivity) En Eval Flow)as[v ->].
destruct(account_setter_entry x field body ls rt(proj1 M)En)as(-> & holder & dst & actual & Fields & Actual).
pose proof(proj1 Gr)as(h & os & fs & ws0 & Ptr & Al & Max & Bl & Tr & Fence & Fit & End & Bs & Ts & Block & Tx & Warm & Group & Unique & Bounds).
assert(BsO:owns bs 80)by(apply Sub;left;left;left;left;auto).
assert(TxO:owns tx 72)by(apply Sub;left;left;right;auto).
assert(FenceO:owns fence(w2n first-w2n fence))by(apply Sub;left;right;auto).
destruct Cases as[->| ->];destruct Fields as(Hg & Dom & Slot & D & K & V);change(has_word x(strlit "addr")actual)in Actual;
unfold has_word in Actual,Named;rewrite Named in Actual;injection Actual as <-.
- change(FLOOKUP(globals call)(strlit "ts")=Some(ValWord holder))in Hg;rewrite Ts in Hg;injection Hg as <-.
refine(account_set_header_frame call z bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns frame tab (Build_record_table 8 20 24 32) dst key (n2w 1) v BsO TxO FenceO M Rec Handle Gr _ D K V Eval).
right;split;[left;reflexivity|split;[exact Slot|split;[left;reflexivity|exact Query]]].
- change(FLOOKUP(globals call)(strlit "bs")=Some(ValWord holder))in Hg;rewrite Bs in Hg;injection Hg as <-.
refine(account_set_header_frame call z bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns frame tab account_index_table dst key (n2w 1) v BsO TxO FenceO M Rec Handle Gr _ D K V Eval).
left;split;[apply in_or_app;right;now left|exact(conj Slot(or_introl Query))].
Qed.
End Qz1e2a.

Module Qz1e2b.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz473 Qz1d2b Qz1e0b Qz618 Qzdc0 Qzaaf Qz61a Qz31e Qz150a Qz3e4 Qz17a Qz1dc7 Qz1e0a Qze48 Qz4e8 Qz3d2 Qz450 Qz170f Qz170e Qz16af Qz170b Qze45 Qze97 Qz15bc Qz15bf Qz15c3 Qzf0d Qz1dc0 Qz1dc2 Qz1d2a Qzd65 Qzd62 Qz8b7 Qz1620 Qz140e Qz670 Qz8af Qz899 Qze11 Qzddd Qz159 Qzd4 Qz4a Qz4f Qze04 Qze47 Qz36e Qze01 Qze03 Qzd78 Qz8b1 Qz321 Qze0 Qz36d Qze3 Qz54 Qz55 Qz8b8 Qz81 Qze1 Qz1e Qz18 Qz5 Qz3 Qz2ac Qz1da Qz3b4 Qz1 Qz23 Qz5d5 Qze50 Qz1c7 Qz1dc1 ProtectedGlobal Qz17c Qz2b5.
Import Qz1d30 Qz1d31 Qz1e10 Qzdc6.
Import Qz1e09.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import Qz1e0f Qz1e13 Qz873 Qz1d2f Qz1e14 Qz1631 Qz44f Qz10d5 Qz8d7 Qz1e15 Qz8f2 Qz8b1 Qz1e16 Qze28 Qz1e17 Qz1d34 Qzd0e Qz173 Qz621 Qzaa2 Qz870 Qzaa4 Qzaa5.
Import Qz1e21 Qz1e23 Qz1e1e Qze39 Qzab4 Qz479 Qz1e1b Qz1e1a Qz1e19 Qz1e1d Qz1e24 Qzaa3 Qz1d32 Qzd62.
Import Qz123e Qzd5d Qz477 Qz8e9 Qzcca Qzde Qz1e27 Qz1e2a Qz1d46 Qz1d35 Qz1d47 Qz874 Qz8d6 Qz673 Qzd77.

Theorem primary_query_headers input ctxt s0 k x z lower site fn argv body ls rt r frame tab bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first key:
let start:=set_clock k s0 in let en:=set_locals ls(dec_clock x)in
let base:=message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first in
let owns:=add_interval(fun b len=>base b len \/(b=bo /\len=receipt_region_size bo arr))packet stop in
let scan:=fun s=>registered_scan_tables s bs pl rows n bo arr tx log buf ws dir floor packet(w2n stop-w2n packet)msg fence first owns /\index_message_separation s msg in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->mapped start ->
reached Qz1e.entry_call start body en ->mapped x ->recipient_call_mark site=true ->calls_here site fn argv ->
Qz81.entry_call x fn argv body ls rt ->has_word en(strlit "addr")key ->sourceBase<=w2n key ->w2n key+20<=w2n bs ->
frame_record frame ->gas_cell en msg 152=Word tab ->w2n msg<=w2n tab ->w2n msg+176<=scratchStart ->
w2n sponge_frontier<=w2n pl ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n bo ->w2n bo<=w2n arr ->
w2n arr+128<=floor ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->
w2n pl+64<=w2n msg ->w2n bo+72<=w2n msg ->w2n(block_key_address bs)+52<=w2n bo ->
w2n(block_key_address bs)+64<=w2n arr+128 ->w2n arr+128<=w2n tx ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
(forall q u,reached body en q u ->installed_key_address u) ->
(forall u,reached body en after_block_read u ->exists nib,FLOOKUP(globals u)nibble_key=Some(ValWord nib) /\w2n nib+64<=w2n pl) ->
(forall u o t,reached body en after_block_read u ->evaluate(after_block_read,u)=(o,t) ->launch_flow o ->lower<=clock t ->
exists sp,FLOOKUP(globals u)(strlit "scratch_ptr")=Some(ValWord sp) /\w2n sp<=w2n frame+168) ->
evaluate(body,en)=(r,z) ->finish_or_error r ->lower<=clock z ->scan en ->
forall a,warm_header_address frame msg tab a ->memory z a=memory en a.
Proof.
intros start en base owns scan D M Global Mx Primary Here Enter Key Low High Rec Slot Order Room
Sponge PlBs BsBo BoArr Floor Before Buf Pl Bo KeyBo KeyArr ArrTx U P KeyAt NibAt SpAt Eval Flow Cut Init.
pose proof(recipient_writer_site site fn argv Primary Here)as(Writer & NC & _).
assert(Names:fn=strlit "is_account_alive" \/fn=strlit "ext_code_of").
{ destruct site;cbn[recipient_call_mark]in Primary;try discriminate;destruct Here as[<- <-].
repeat match type of Primary with context[match ?v with _=>_ end]=>destruct v;try discriminate Primary end.
apply andb_true_iff in Primary as[_ Pass];apply orb_true_iff in Pass as[Eq|Eq];apply bool_decide_spec in Eq;auto. }
assert(Non:account_leaf fn=false)by(destruct Names as[->| ->];reflexivity).
assert(NB:fn<>strlit "compute_jumpdests")by(destruct Names as[->| ->];discriminate).
assert(Reg:owns fence(w2n first-w2n fence))by(left;left;right;auto).
assert(Sub:forall b len,add_interval base packet stop b len ->owns b len)by(intros b len [I|I];[left;now left|now right]).
set(W:=fun u:state 64 HostMemory.HostMemory=>forall a,warm_header_address frame msg tab a ->memory u a=memory en a).
assert(HSlot:forall u,W u ->gas_cell u msg 152=Word tab).
{ intros u Keep;unfold gas_cell;rewrite Keep;[exact Slot|right;now left]. }
assert(Move:forall u t,mapped u ->memory_globals t=memory_globals u ->memaddrs t=memaddrs u ->be t=be u ->
scan u /\W u ->scan t /\W t).
{ intros u t Mu E Dom B (Gr & Old);split.
- exact(registered_scan_same_data u t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Mu(f_equal fst E)(f_equal snd E)Dom B Reg Gr).
- intros a Member;rewrite(f_equal fst E:memory t=memory u);exact(Old a Member). }
assert(Tree:scan z /\W z).
{ refine(checked_callee_tree x z fn argv body ls rt r (fun s=>scan s /\W s) lower account_atom account_leaf 5
Mx Move _ _ Non (account_writer_checked fn Writer NC NB) Enter Eval Flow Cut (conj Init(fun a _=>eq_refl))).
- intros q u o t Mark At Run Out Time (Gr & Old).
pose proof(path_mapped _ _ _ _ (Mx:mapped en) At)as Mu.
apply orb_true_iff in Mark as[Witness|SetterMark].
+ apply account_witness_site_exact in Witness;subst q.
destruct(NibAt u At)as(nib & Nw & Below).
destruct(SpAt u o t At Run Out Time)as(sp & SPtr & Cap).
pose proof(reached_trans _ _ _ _ _ _ Global At)as All.
split;[exact(proj1(ordinary_witness_scan input ctxt s0 k u t lower bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first nib o D All Nw Below Sponge PlBs BsBo BoArr Floor Before Buf Pl Bo U P Run Out Time Gr))|].
destruct(witness_flow_return u t o(proj1 Mu) Run Out)as[v ->].
intros a InA;rewrite(primary_witness_header input ctxt s0 k u t v nib frame msg tab bs tx fence first owns sp lower D All (proj1(proj1 Gr)) (HSlot u Old) Rec Order Room SPtr Cap Nw ltac:(lia) ltac:(lia) U P Run Time a InA);exact(Old a InA).
+ destruct(dispatch_set_site_exact q SetterMark)as[field ->].
destruct(dispatch_set_exit field u t o (proj1 Mu) Run Out)as(pc & l & sh & v & fin & En & SetRun & ->).
set(sub:=set_locals l(dec_clock u))in *.
destruct(Move u sub Mu eq_refl eq_refl eq_refl(conj Gr Old))as(SG & WO).
assert(Post:scan fin /\W fin).
{ assert(Keep: (scan fin /\forall a,wrapper_saved_word pl bo a ->memory fin a=memory sub a) /\
(forall a,warm_header_address frame msg tab a ->memory fin a=memory sub a)).
{ destruct(decide(field=transaction_code))as[->|Other].
- pose proof(reached_trans _ _ _ _ _ _ Global At)as All;pose proof(KeyAt _ _ At)as Addr.
split;[exact(ordinary_dispatch_code_set start u fin pc l sh _ bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first M All Addr En SetRun I SG)|].
exact(code_set_headers start u fin pc l sh _ bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first frame tab owns Sub M All Addr En SetRun I SG Rec (HSlot sub WO)).
- assert(Cases:field=Qz873.transaction_reads \/field=block_reads).
{ destruct field;try tauto;exfalso;pose proof(dispatch_warm_set_caller x u fn argv body ls rt (proj1 Mx)Writer Enter At);destruct Names as[->| ->];congruence. }
destruct(recipient_call_shape site fn argv Primary Here)as(Read & Args).
destruct(read_helper_lookup fn Read)as(p0 & sh0 & Look & Check).
pose proof Enter as(vs & _ & Found & _);pose proof(mapped_body _ _ _ _ _ _ _ _ _ (proj1 Mx) Look Found)as ->.
assert(Local:has_word u(strlit "addr")key).
{ apply(read_key_at_site p0 en key (proj1 Mx)Check Key _ u At);destruct Cases as[->| ->];reflexivity. }
assert(Lo:88<=w2n key)by(unfold sourceBase in Low;lia).
split;[exact(ordinary_dispatch_address_set u fin field pc l sh _ bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first Mu Cases (ex_intro _ key(conj Local(conj Lo High))) En SetRun I SG)|].
refine(address_set_headers u fin field pc l sh _ bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first frame tab owns Sub Mu Cases _ En SetRun I SG Rec (HSlot sub WO)).
exists key;split;[exact Local|apply(low_address_query bs key owns);try assumption].
left;left;left;left;unfold withdrawal_block_regions;right;right;right;right;right;auto. }
split;[exact(proj1(proj1 Keep))|intros a InA;exact(eq_trans(proj2 Keep a InA)(WO a InA))]. }
exact(Move fin (set_locals(locals u)fin) (mapped_preserved _ _ _ _ SetRun Mu) eq_refl eq_refl eq_refl Post).
- intros q g xs u pc l sh o t Leaf At H En sub Run Out Time (Gr & Old).
pose proof(path_mapped _ _ _ _ (Mx:mapped en) At)as Mu.
pose proof(entry_reached body en q u g xs pc l sh At H En)as Into;fold sub in Into.
unfold account_leaf in Leaf;apply existsb_exists in Leaf as(g0 & Member & Eq);apply bool_decide_spec in Eq;subst g0.
cbn[List.map List.In]in Member;destruct Member as[<-|[<-|[]]].
+ pose proof(KeyAt _ _ At)as Addr.
split;[exact(proj1(ordinary_storage_key_scan u t xs pc l sh o bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first Mu Addr PlBs KeyBo KeyArr ArrTx En Run Out Gr))|].
destruct(quiet_call_finishes_as_return u t (strlit "sk_make") xs pc l sh o(proj1 Mu) ltac:(vm_compute;reflexivity) En Run Out)as[v ->].
destruct En as(vs & _ & Look & _).
assert(Fn:FLOOKUP guest_table(strlit "sk_make")=Some([(strlit "addr",One);(strlit "key",One)],(function_body guestFn_sk_make,One)))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ (proj1 Mu) Fn Look)as ->;destruct Addr as(bs0 & Bs0 & Sk).
pose proof(proj1(proj1 Gr))as(hp & os & fs & ws0 & Ptr & A & Max & BL & TL & MF & Fst & Limit & Bs & _).
change(FLOOKUP(globals u)(strlit "bs")=Some(ValWord bs))in Bs;rewrite Bs in Bs0;injection Bs0 as <-.
intros a InA;rewrite(primary_key_header sub t v (block_key_address bs)frame msg tab bs tx fence first owns (proj1 Mu)(proj1(proj1 Gr))(HSlot sub Old)Rec Order Room Sk ltac:(lia) Run a InA);exact(Old a InA).
+ split;[exact(proj1(empty_registered_scan u t xs pc l sh o _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ owns Mu En Run Out Gr Reg Pl Bo))|].
destruct(quiet_call_finishes_as_return u t (strlit "acct_empty") xs pc l sh o(proj1 Mu) ltac:(vm_compute;reflexivity) En Run Out)as[v ->].
destruct En as(vs & _ & Look & _).
assert(Fn:FLOOKUP guest_table(strlit "acct_empty")=Some([],(function_body guestFn_acct_empty,One)))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ (proj1 Mu) Fn Look)as ->.
intros a InA;rewrite(primary_empty_header input ctxt s0 k sub t v frame msg tab bs tx fence first owns D
(reached_trans _ _ _ _ _ _ Global Into) Mu (proj1(proj1 Gr))(HSlot sub Old)Rec Order Run a InA);exact(Old a InA). }
exact(proj2 Tree).
Qed.
End Qz1e2b.

Module Qz1e2c.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz473 Qz1d2b Qz1e0b Qz618 Qzdc0 Qzaaf Qz61a Qz31e Qz150a Qz3e4 Qz17a Qz1dc7 Qz1e0a Qze48 Qz4e8 Qz3d2 Qz450 Qz170f Qz170e Qz16af Qz170b Qze45 Qze97 Qz15bc Qz15bf Qz15c3 Qzf0d Qz1dc0 Qz1dc2 Qz1d2a Qzd65 Qzd62 Qz8b7 Qz1620 Qz140e Qz670 Qz8af Qz899 Qze11 Qzddd Qz159 Qzd4 Qz4a Qz4f Qze04 Qze47 Qz36e Qze01 Qze03 Qzd78 Qz8b1 Qz321 Qze0 Qz36d Qze3 Qz54 Qz55 Qz8b8 Qz81 Qze1 Qz1e Qz18 Qz5 Qz3 Qz2ac Qz1da Qz3b4 Qz1 Qz23 Qz5d5 Qze50 Qz1c7 Qz1dc1 ProtectedGlobal Qz17c Qz2b5.
Import Qz1d30 Qz1d31 Qz1e10 Qzdc6.
Import Qz1e09.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import Qz1e0f Qz1e13 Qz873 Qz1d2f Qz1e14 Qz1631 Qz44f Qz10d5 Qz8d7 Qz1e15 Qz8f2 Qz1d47 Qz8b1 Qz1e16 Qze28 Qz1e17 Qz1d34 Qzd0e Qz173 Qz621 Qzaa2 Qz870 Qzaa4 Qzaa5.
Import Qz1e18 Qz1e20 Qz1e2b Qz1d48 Qz1e21 Qz1e23 Qz1e1e Qze39 Qzab4 Qz479 Qz1e1b Qz1e1a Qz1e19 Qz1e1d Qz1e24 Qzaa3 Qz1d32 Qzd62.
Import Qzde Qz1d6e Qz1d1c Qz1d4f Qz1d4c Qzab0 Qz6a4 Qz19d2 Qze01 Qz477 Qz149.




Lemma authorization_words_outside (frame msg tab written pl bo a:word 64):
frame_record frame ->w2n msg+176<=w2n written ->w2n tab+88<=w2n written ->
w2n pl+64<=w2n msg ->w2n bo+72<=w2n msg ->
wrapper_saved_word pl bo a \/authorization_header_address frame msg tab a ->
w2n a+8<=w2n written \/w2n heap_limit<=w2n a.
Proof.
intros(Lo & Hi & Al) Msg Tab Pl Bo WordAt;pose proof(w2n_lt written)as Wd;change(w2n heap_limit)with scratchStart.
destruct WordAt as[[Early|Inside]|[[Eq|[Eq|Eq]]|[Eq|Eq]]].
- destruct Early as[<-|[<-|[<-|[<-|[]]]]];left;rewrite frame_slot_offset by lia;lia.
- destruct Inside;left;lia.
- subst a;right;rewrite frame_slot_offset by(pose proof(w2n_lt frame);unfold scratchEnd,scratchStart in Hi;change(dimword 64)with 18446744073709551616;lia);lia.
- subst a;left;rewrite frame_slot_offset by lia;lia.
- subst a;left;rewrite frame_slot_offset by lia;lia.
- subst a;left;rewrite frame_slot_offset by lia;lia.
- subst a;left;rewrite frame_slot_offset by lia;lia.
Qed.
End Qz1e2c.

Module Qz1e2d.
Import list.
Import pan_commonProps.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz8f2 Qz1393 Qzd57 Qzd41 Qzd4 Qz44f.
Open Scope N_scope.

Import alignment.
Import Qz118b Qzd64 Qz114e Qz1157 Qz10e4 Qzed2 Qzc08 Qzc09 Qzc0c Qz1390 Qz10e3 Qzd5d Qz8c5 Qz116d Qz1144 Qzd5a Qzd5e Qz10e0 Qz10e1 Qz670 Qzcb7 Qz159.
Import Qze97 Qz1394 Qzd65.
Import Qz6a5 Qze9a Qze9b Qze9f Qz10c2 Qzc06 Qz1 Qze3 Qz18 Qz5 Qz3 Qze1 Qz81 Qz184 Qzd4 Qz378 Qz6a4.
Import Qz107e Qz114b Qz114a Qze99 Qzf0d Qzd52 Qzdcd Qz111f Qz6aa Qzd60 Qz6a8 Qzd5b Qz118d Qz1180.
Import Qz8b7.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Qzd65 Qzd4 Qz3 Qz1 Qzd57 Qz4a Qzd52 Qzdcd Qz1321 Qz18 Qz2ac Qzd5d Qzf19 Qz54 Qz81 Qzdd3 Qze97 Qz5 Qz670 Qz159 Qz4f.

Open Scope N_scope.

Import Qze99 Qzc0c Qz6aa Qzd60 Qz6a8 Qzd5b Qz8c5 Qzc06 Qzf0d.
Import Qz1395 Qz114d Qz118c.
Import Qz1396 Qz15bb Qz1136 Qz1105.
Import Qz16af Qz16ac Qz15c5 Qz1321 Qze98.
Import Qzd62.
Import Qz171c.
Import Qz171d Qz1785 Qz170b Qz1780.
Definition named_builder_index_covered {F}(s:state 64 F) hp (X:word 64->N->Prop):=
forall ix,FLOOKUP(globals s)(builder_index_name false)=Some(ValWord(table_address ix)) ->
instance_ready s hp ix ->forall b len,instance_segments ix b len ->X b len.
Theorem registered_scan_index_owned_frame {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet (stop:word 64) msg fence first hp top (owns X:word 64->N->Prop):
mapped s ->read_covered_scan s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X ->
index_message_separation s msg ->heap_ptr_at s hp ->heap_ptr_at t top ->aligned 3 top ->w2n hp<=w2n top<=w2n heap_limit ->
covers_runtime_lookup s bs tx msg owns X ->
(forall ix,FLOOKUP(globals s)(builder_index_name false)=Some(ValWord(table_address ix)) ->
instance_ready s hp ix ->forall b n,instance_segments ix b n ->X b n) ->
(forall k,List.In k [strlit "bs";strlit "ts";strlit "bal_accounts";builder_index_name false] ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->
memaddrs t=memaddrs s ->be t=be s ->(forall b n a,X b n ->contained_word b n a ->memory t a=memory s a) ->
read_covered_scan t bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X /\index_message_separation t msg /\
covers_runtime_lookup t bs tx msg owns X /\named_builder_index_covered t top X.
Proof.
intros M Scan IxSep H Stop Al Span Cover IxCover G Dom Byte Keep.
split;[exact(registered_scan_keeps_read_cover s t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first hp top owns X M Scan H Stop Al Span Cover IxCover G Dom Byte Keep)|].
destruct Scan as(Tables & h & parts & records & zones & old & fresh & index & H0 & Dir & B & T & Group & Strong & Sep & Name & Width & Start & Ready & Rest).
unfold heap_ptr_at in H0,H;rewrite H in H0;injection H0 as <-.
pose proof Tables as(h & os & fs & ws & Ptr & _ & Max & Bl & Tr & Fence & Msg & Bound & _).
unfold heap_ptr_at in Ptr;rewrite H in Ptr;injection Ptr as <-.
destruct(runtime_group_snapshot s bs tx msg fence first hp owns Tables H)as(os0 & fs0 & ws0 & Block & Tx & Warm & Gr & Recover).
assert(Read:forall a,lookup_layout_cell bs tx msg((os0++fs0)++ws0)a ->memory t a=memory s a).
{ intros a C;destruct(Cover hp os0 fs0 ws0 H Block Tx Warm Gr a C)as(b & k & Owned & Inside);exact(Keep b k a Owned Inside). }
assert(NewName:FLOOKUP(globals t)(builder_index_name false)=Some(ValWord(table_address index)))by(rewrite G by(cbn;tauto);exact Name).
assert(NewReady:instance_ready t top index).
{ destruct Ready as(L & W & S0 & Ct);split;[exact L|split;[exact W|split;[exact S0|]]].
apply(table_contents_frame s t hp top _ _ _ (table_lanes index) _ Ct (proj1 Span) W eq_refl Dom Byte).
intros b k a Seg C;exact(Keep b k a(IxCover index Name (conj L(conj W(conj S0 Ct))) b k Seg) C). }
assert(NewIndex:named_builder_index_covered t top X).
{ intros ix Ni Ri;rewrite NewName in Ni;injection Ni as Addr.
pose proof(reusable_address_unique t top top index ix (fresh_instance_is_reusable _ _ _ NewReady)
(fresh_instance_is_reusable _ _ _ Ri) Addr)as ->;exact(IxCover ix Name Ready). }
split;[|split;[|exact NewIndex]].
2:{ apply(lookup_coverage_return s t bs tx msg fence first hp top owns X Tables H (proj1 Span) Dom Byte Cover).
intros os1 fs1 ws1 B0 T0 W0 G0 a C;destruct(Cover hp os1 fs1 ws1 H B0 T0 W0 G0 a C)as(b & k & Owned & Inside);exact(Keep b k a Owned Inside). }
refine(index_separation_memory_frame s t msg hp top index ws0 IxSep H ltac:(lia) (proj1 Span)
Name (G (builder_index_name false) ltac:(cbn;tauto)) Ready Warm _ Dom Byte _ _ _).
- intros r I;exact(proj1(proj1 Gr r(in_or_app _ _ _ (or_intror I)))).
- intros a C;apply Read;right;right;left;exact C.
- intros b k a Seg C;exact(Keep b k a (IxCover index Name Ready b k Seg) C).
- intros r I b k a Seg C;apply Read;right;right;right;exists r,b,k;split;[apply in_or_app;right;exact I|auto].
Qed.
End Qz1e2d.

Module Qz1e2e.
Import list.
Import pan_commonProps.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz8f2 Qz1393 Qzd57 Qzd41 Qzd4 Qz44f.
Open Scope N_scope.

Import alignment.
Import Qz118b Qzd64 Qz114e Qz1157 Qz10e4 Qzed2 Qzc08 Qzc09 Qzc0c Qz1390 Qz10e3 Qzd5d Qz8c5 Qz116d Qz1144 Qzd5a Qzd5e Qz10e0 Qz10e1 Qz670 Qzcb7 Qz159.
Import Qze97 Qz1394 Qzd65.
Import Qz6a5 Qze9a Qze9b Qze9f Qz10c2 Qzc06 Qz1 Qze3 Qz18 Qz5 Qz3 Qze1 Qz81 Qz184 Qzd4 Qz378 Qz6a4.
Import Qz107e Qz114b Qz114a Qze99 Qzf0d Qzd52 Qzdcd Qz111f Qz6aa Qzd60 Qz6a8 Qzd5b Qz118d Qz1180.
Import Qz8b7.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Qzd65 Qzd4 Qz3 Qz1 Qzd57 Qz4a Qzd52 Qzdcd Qz1321 Qz18 Qz2ac Qzd5d Qzf19 Qz54 Qz81 Qzdd3 Qze97 Qz5 Qz670 Qz159 Qz4f.

Open Scope N_scope.

Import Qze99 Qzc0c Qz6aa Qzd60 Qz6a8 Qzd5b Qz8c5 Qzc06 Qzf0d.
Import Qz1395 Qz114d Qz118c.
Import Qz1396 Qz15bb Qz1136 Qz1105.
Import Qz16af Qz16ac Qz15c5 Qz1321 Qze98.
Import Qzd62.
Import Qz171c.
Import Qz1785 Qz170b Qz1780.
Import Qz1e2d Qz1d1d Qz1d1c Qz19d2 Qz171d Qze96 Qz1d4f Qz1d1b.
Definition before_authorization_tables (written base:word 64)(len:N):=
88<=w2n base /\24<=len /\w2n base+len<=w2n written.

Lemma lookup_before_authorization {F}(s:state 64 F)bs tx msg fence first written owns:
runtime_tables_owning s bs tx msg fence first owns ->heap_ptr_at s written ->88<=w2n bs ->
covers_runtime_lookup s bs tx msg owns (before_authorization_tables written).
Proof.
intros (h & old & fresh & warm & Ptr & A & Max & BL & TL & MF & Fst & Limit & Rest) H Bs.
unfold heap_ptr_at in Ptr,H;rewrite H in Ptr;injection Ptr as <-.
intros hp os fs ws Ptr B T W Gr a Cell.
unfold heap_ptr_at in Ptr;rewrite H in Ptr;injection Ptr as <-.
destruct Cell as[C|[C|[C|(r & b & len & I & Seg & C)]]].
- exists bs,80;split;[unfold before_authorization_tables;lia|exact C].
- exists tx,72;split;[unfold before_authorization_tables;lia|exact C].
- exists msg,176;split;[unfold before_authorization_tables;lia|exact C].
- destruct(proj1(proj1 Gr r I))as(Base & Width & Stride & Live).
exists b,len;split;[exact(reusable_table_contents_segments s written _ _ _ _ Live Base Stride b len Seg)|exact C].
Qed.

Lemma authorization_group_with_initial_cover {F}(s:state 64 F) written second:
authorization_tables s written second ->
exists hp a b,heap_ptr_at s hp /\aligned 3 hp /\w2n hp<=w2n heap_limit /\
instance_group s hp (before_authorization_tables written)[auth_row written a;auth_row second b].
Proof.
intros(hp & a & b & H & A & Cap & Rows & Peers);exists hp,a,b;split;[exact H|split;[exact A|split;[exact Cap|]]].
split;[|exact Peers];intros row I;destruct(Rows row I)as(Ready & Sep);split;[exact Ready|].
intros base len ptr k (Low & Size & End) Seg.
pose proof(Sep prefix_base(w2n written-w2n prefix_base) ptr k (conj eq_refl eq_refl) Seg)as Apart.
unfold segment_apart in *;change(w2n prefix_base)with 88 in Apart;lia.
Qed.

Theorem authorization_catalog_at_loop_head {F}(s head:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet (stop:word 64) msg fence first written top owns:
mapped s ->registered_scan_tables s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns ->
index_message_separation s msg ->88<=w2n bs ->heap_ptr_at s written ->written_frame s head written ->
heap_ptr_at head top ->aligned 3 top ->w2n top<=w2n heap_limit ->
let X:=before_authorization_tables written in
read_covered_scan head bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X /\
index_message_separation head msg /\covers_runtime_lookup head bs tx msg owns X /\named_builder_index_covered head top X.
Proof.
intros M Scan Sep Bs H (Names & Dom & Byte & (old & new & Old & New & Span) & Frame) Top Al Cap X.
unfold heap_ptr_at in Old,New,H,Top;rewrite H in Old;injection Old as <-;rewrite Top in New;injection New as <-.
pose proof(lookup_before_authorization s bs tx msg fence first written owns (proj1 Scan) H Bs)as Cover.
assert(Keep:forall b len a,X b len ->contained_word b len a ->memory head a=memory s a).
{ intros b k a (_ & _ & Bound) In;apply Frame;left;unfold contained_word in In;lia. }
assert(IndexCover:forall ix,FLOOKUP(globals s)(builder_index_name false)=Some(ValWord(table_address ix)) ->
instance_ready s written ix ->forall b k,instance_segments ix b k -> X b k).
{ intros ix Name (Base & Width & Stride & Live) b k Seg.
exact(table_contents_segments s written _ _ _ _ Live Base Stride b k Seg). }
exact(registered_scan_index_owned_frame s head bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first written top owns X M
(cover_current_directory s bs pl rows n bo arr tx log buf cell dir floor packet (w2n stop-w2n packet) msg fence first owns X written Scan H
(fun p r z D=>directory_piece_bounds s written dir p r z D)) Sep H Top Al (conj Span Cap) Cover IndexCover Names Dom Byte Keep).
Qed.
End Qz1e2e.

Module Qz1e2f.
Import list.
Import pan_commonProps.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz8f2 Qz1393 Qzd57 Qzd41 Qzd4 Qz44f.
Open Scope N_scope.

Import alignment.
Import Qz118b Qzd64 Qz114e Qz1157 Qz10e4 Qzed2 Qzc08 Qzc09 Qzc0c Qz1390 Qz10e3 Qzd5d Qz8c5 Qz116d Qz1144 Qzd5a Qzd5e Qz10e0 Qz10e1 Qz670 Qzcb7 Qz159.
Import Qze97 Qz1394 Qzd65.
Import Qz6a5 Qze9a Qze9b Qze9f Qz10c2 Qzc06 Qz1 Qze3 Qz18 Qz5 Qz3 Qze1 Qz81 Qz184 Qzd4 Qz378 Qz6a4.
Import Qz107e Qz114b Qz114a Qze99 Qzf0d Qzd52 Qzdcd Qz111f Qz6aa Qzd60 Qz6a8 Qzd5b Qz118d Qz1180.
Import Qz8b7.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Qzd65 Qzd4 Qz3 Qz1 Qzd57 Qz4a Qzd52 Qzdcd Qz1321 Qz18 Qz2ac Qzd5d Qzf19 Qz54 Qz81 Qzdd3 Qze97 Qz5 Qz670 Qz159 Qz4f.

Open Scope N_scope.

Import Qze99 Qzc0c Qz6aa Qzd60 Qz6a8 Qzd5b Qz8c5 Qzf0d.
Import Qz1395 Qz114d Qz118c.
Import Qz1396 Qz15bb Qz1136 Qz1105.
Import Qz16af Qz16ac Qz15c5 Qz1321 Qze98.
Import Qzd62.
Import Qz171c.
Import Qz1783 Qz1785 Qz170b Qz1780.

Import Qz1d77 Qz1d75 Qz1e2e Qz1d1b Qz1d8f Qz1d76 Qz1d1d Qz1d74 Qz1d1c Qz31e Qz1010 Qz1d6e Qz8d6 Qz473 Qz2b5 Qz5b2 Qz5b0 Qz16 Qz17b Qz662 Qz1840 Qz1e Qz17c ProtectedGlobal Qz382 Qz173 Qz649 Qz19d2 Qzcd5 Qz158 Qz81 Qzc06 Qz67 Qzc08 Qz1e2d.
Import panLang.
Local Opaque evaluate guest_table guestAst.

Definition setter_scan_names:=[strlit "bs";strlit "ts";strlit "bal_accounts";builder_index_name false].
Example setter_scan_names_checked:forallb(fun k=>call_global_check k(preserves_key k 8)(function_body guestFn_htab_set))setter_scan_names=true.
Proof. vm_compute;reflexivity. Qed.

Theorem authorization_row_high {F}(s t:state 64 F)hp tab ar key rv:
instance_ready s hp(auth_row tab ar) ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->mapped s ->
has_word s(strlit "t")tab ->has_word s(strlit "key")key ->has_word s(strlit "value")(n2w 1) ->
evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return rv),t) ->
forall a,w2n heap_limit<=w2n a ->memory t a=memory s a.
Proof.
intros(_ & Width & _ & Ct) H Cap M T K V Body a High.
change(table_contents s hp tab 20 24 ar)in Ct.
destruct Ct as(Min & Ak & An & Ao & End & [(Lay & Head & Empty)|(pos & next & Ready & Range & Count)]).
- apply(empty_setter_outside s t tab (n2w 1) 20 24 (array_keys ar) (array_nodes ar) (array_order ar) (n2w 0) (array_capacity ar) (Word(n2w 1)) rv M T V Empty Head ltac:(change(1<=2*array_half ar);lia) ltac:(change(0<2*array_half ar);lia) Lay Body);unfold outside_table;lia.
- pose proof Ready as(((Ranges & _) & _) & _);destruct Ranges as(Lo & Mid & Hi).
exact(public_set_high_cell s t tab hp _ _ _ pos 20 24 _ next (Word(n2w 1)) key rv Ready (proj1 Range)(proj2 Range)
ltac:(lia) ltac:(change(2<=2*array_half ar);lia) H ltac:(lia) Cap M T V K Width Body a High).
Qed.

Section Insert.
Context {F:Type}(head u t:state 64 F) (ls:fmap mlstring(panSem.v 64)) (written second:word 64).
Context (bs pl rows n bo arr tx log buf cell dir:word 64)(floor:N)(packet stop msg fence first:word 64)
(owns:word 64->N->Prop).
Local Definition scan (s:state 64 F):=registered_scan_tables s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns /\index_message_separation s msg.
Local Definition entry:=set_locals ls(dec_clock u).
Definition authorization_layout (s:state 64 F)(extra:word 64->N->Prop):=
exists hp a b (X:word 64->N->Prop),heap_ptr_at s hp /\aligned 3 hp /\w2n hp<=w2n heap_limit /\
instance_group s hp (fun b len=>X b len \/extra b len)[auth_row written a;auth_row second b] /\
(forall base len,X base len ->88<=w2n base /\24<=len /\w2n base+len<=w2n hp) /\
X prefix_base(w2n written-w2n prefix_base) /\
covers_runtime_lookup s bs tx msg owns X /\
read_covered_scan s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X /\
(forall ix,FLOOKUP(globals s)(builder_index_name false)=Some(ValWord(table_address ix)) ->
instance_ready s hp ix ->forall b k,instance_segments ix b k ->X b k).
Definition authorization_regions_at (s:state 64 F) key:=authorization_layout s (fun b len=>b=key /\ len=24).
Lemma authorization_layout_forget (s:state 64 F) extra:
authorization_layout s extra ->authorization_layout s (fun _ _=>False).
Proof.
intros(hp & a & b & X & H & A & Cap & Group & Rest);exists hp,a,b,X.
split;[exact H|split;[exact A|split;[exact Cap|split;[|exact Rest]]]].
split;[|exact(proj2 Group)];intros row I;destruct(proj1 Group row I)as(R & Sep);split;[exact R|].
intros p k c m [O|[]] S;exact(Sep p k c m (or_introl O) S).
Qed.
Lemma authorization_layout_initial (s:state 64 F) top:
sourceBase<=w2n written ->authorization_tables s written second ->heap_ptr_at s top ->
let X:=before_authorization_tables written in
read_covered_scan s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X ->
covers_runtime_lookup s bs tx msg owns X ->named_builder_index_covered s top X ->
authorization_layout s (fun _ _=>False).
Proof.
intros Low Pair H X Dir Lookup Index.
destruct(authorization_group_with_initial_cover s written second Pair)as(hp & a & b & Ptr & A & Cap & Group & Peers).
unfold heap_ptr_at in H,Ptr;rewrite H in Ptr;injection Ptr as <-.
exists top,a,b,X;split;[exact H|split;[exact A|split;[exact Cap|]]].
split.
- split;[|exact Peers];intros row I;destruct(Group row I)as(R & Apart);split;[exact R|].
intros q k p m [O|[]] S;exact(Apart q k p m O S).
- pose proof(authorization_tables_floor s written second top Pair H)as Floor.
split;[intros q k (L & Size & End);split;[exact L|split;[exact Size|lia]]|].
assert(P:X prefix_base(w2n written-w2n prefix_base))by(unfold X,before_authorization_tables;change(w2n prefix_base)with 88;unfold sourceBase in Low;lia).
exact(conj P(conj Lookup(conj Dir Index))).
Qed.

Lemma authorization_layout_heap_frame (s z:state 64 F) hp top extra:
authorization_layout s extra ->index_message_separation s msg ->mapped s ->
heap_ptr_at s hp ->heap_ptr_at z top ->aligned 3 top ->w2n hp<=w2n top<=w2n heap_limit ->
authorization_catalog_names s z ->memaddrs z=memaddrs s ->be z=be s ->
(forall c,w2n c+8<=w2n hp ->memory z c=memory s c) ->authorization_layout z extra.
Proof.
intros(h & a & b & X & H & A & Cap & Gr & Bound & Prefix & Cover & Dir & Index) Sep M Ptr Top Al Span Names Dom Byte Mem.
unfold heap_ptr_at in H,Ptr;rewrite Ptr in H;injection H as <-.
assert(Keep:forall p k c,X p k ->contained_word p k c ->memory z c=memory s c)by(intros p k c O C;apply Mem;destruct(Bound p k O)as(_ & _ & End);unfold contained_word in C;lia).
destruct(registered_scan_index_owned_frame s z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first hp top owns X M Dir Sep Ptr Top Al Span Cover Index Names Dom Byte Keep)as(Dz & _ & Cz & Iz).
exists top,a,b,X;split;[exact Top|split;[exact Al|split;[exact(proj2 Span)|]]].
split.
- refine(group_older_frame s z hp top _ _ Gr (proj1 Span) Dom Byte _);intros c Fit _;exact(Mem c Fit).
- split;[intros p k O;destruct(Bound p k O)as(L & Size & End);split;[exact L|split;[exact Size|lia]]|].
exact(conj Prefix(conj Cz(conj Dz Iz))).
Qed.



Definition authorization_query_apart (s:state 64 F) key:=
forall hp row,heap_ptr_at s hp ->instance_ready s hp row ->
(table_address row=written \/table_address row=second) ->forall b len,instance_segments row b len ->segment_apart key 24 b len.
Lemma authorization_layout_with_query (s:state 64 F) key:
authorization_layout s (fun _ _=>False) ->authorization_query_apart s key ->authorization_regions_at s key.
Proof.
intros(hp & a & b & X & H & A & Cap & Group & Rest) Query.
exists hp,a,b,X;split;[exact H|split;[exact A|split;[exact Cap|split;[|exact Rest]]]].
split;[|exact(proj2 Group)];intros row I;destruct(proj1 Group row I)as(R & Sep);split;[exact R|].
intros p k c m [O|(-> & ->)] S;[exact(Sep p k c m (or_introl O) S)|].
apply(Query hp row H R);[destruct I as[<-|[<-|[]]];cbn;auto|exact S].
Qed.


End Insert.
End Qz1e2f.

Module Qz1e30.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzf31 Qz479 Qz60c Qz55 Qz2ac Qz18 Qz1e Qze1 Qz81 Qz31e Qze3.
Open Scope N_scope.

Import Qz1c6c Qz616 Qz4f5 Qz56 Qz5 Qz3 Qz8b8 Qz477 Qz473 Qz150a Qze50 Qz173.
Local Opaque evaluate guest_table guestAst.


Import Qzab0 Qz1d6e.

Import SourceSemantics Parameters.
Import Qz1d1d Qz1d6f Qz1d70 Qz1d6d Qz16af Qz170e Qz170b Qz19d2 Qz1d1c Qz6a4 Qz4a Qz159 Qz4f Qze50.

Import Qz1715 Qz1010 Qz1e2f Qz1d1b.
Section loop.
Context {F:Type}(start head:state 64 F) (lower:N)(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)(packet packet_end:word 64)(msg fence first:word 64)(owns:word 64->N->Prop)
(written second:word 64)(watch:word 64->Prop).
Local Abbreviation bytes:=(w2n packet_end-w2n packet).
Local Definition layout (s:state 64 F):=authorization_layout written second bs pl rows n bo arr tx log buf ws dir floor packet packet_end msg fence first owns s (fun _ _=>False).
Local Definition scan (u:state 64 F):=registered_scan_tables u bs pl rows n bo arr tx log buf ws dir floor packet bytes msg fence first owns /\index_message_separation u msg.
Definition authorization_invariant u:=layout u /\scan u /\authorization_tables u written second /\forall a,watch a ->memory u a=memory head a.
Hypothesis owned:owns fence(w2n first-w2n fence).
Hypothesis ordered:w2n written+88<=w2n second.
Hypothesis outside:forall a,watch a ->w2n a+8<=w2n written \/w2n heap_limit<=w2n a.
Lemma authorization_same_data s t:mapped s ->memory_globals t=memory_globals s ->memaddrs t=memaddrs s ->be t=be s ->
authorization_invariant s ->authorization_invariant t.
Proof.
intros M E D B (Layout & Gr & Pair & Words);pose proof(f_equal fst E:memory t=memory s)as Mem;pose proof(f_equal snd E:globals t=globals s)as Gl.
pose proof Pair as(h0 & a0 & b0 & Ptr & Al & Max & _).
assert(Top:heap_ptr_at t h0)by(unfold heap_ptr_at;rewrite Gl;exact Ptr).
split;[|split;[exact(registered_scan_same_data s t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ owns M Mem Gl D B owned Gr)|split]].
- refine(authorization_layout_heap_frame written second bs pl rows n bo arr tx log buf ws dir floor packet packet_end msg fence first owns s t h0 h0 _ Layout (proj2 Gr) M Ptr Top Al (conj (N.le_refl _) Max) _ D B _);[intros k _;rewrite Gl;reflexivity|intros c _;rewrite Mem;reflexivity].
- pose proof Pair as(hp & a & b & H & A & Cap & _);assert(T:heap_ptr_at t hp)by(unfold heap_ptr_at;rewrite Gl;exact H).
exact(authorization_tables_frame s t written second hp hp Pair H T A ltac:(lia) D B (fun c _ _=>f_equal(fun m=>m c)Mem) ltac:(lia)).
- intros;rewrite Mem;auto.
Qed.



End loop.
End Qz1e30.

Module Qz1e31.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import SourceSemantics Parameters.
Import Qz1d1d Qz19a9 Qzd5b Qzc08 Qzc09 Qzc06 Qz670 Qz19d2 Qz1 Qz1c6 Qz4f Qz159 Qz1d1c Qzd4 Qz18 Qz81 Qz16b8 Qzebc Qz6a4 Qz473 Qze05 Qz8a9 Qz318 Qz5 Qz3.
Import extra.
Import panLang.
Import panSem panProps.
Import lemmas.
Import Qz5 Qz3 Qz159 Qz4f Qz18 Qz55 Qz54 Qz81 Qz16b8 Qz19a8 Qzefe Qzebc Qzc08 Qz670 Qz123d Qz1c6 Qzfbb Qzd4 Qz1 Qz4a Qz16fc.
Import Qz11ab Qzef0 Qzeed.
Import Qz6a8 Qz6aa.
Import alignment.
Import Qz6a4 Qz8f2.
Import Qzd5d.
Import Qz8b8.
Import Qz957.
Import Qz5d5 Qzaff Qz4a Qzb00 Qzaea.
Import words.
Import Qz5 Qz3 Qz81 Qze1 Qze0 Qz5bf Qz17c Qz3ad Qz5c0 Qz317 Qz600 Qz5fa Qz5ff Qz382 Qz3b3 Qz1 Qz3ab Qz333 Qz3ac ProtectedGlobal Qz6ac Qz628 Qz318.
Import Parameters.
Import Qz6ad Qz876 Qz877 Qz32b Qz330 Qz88f Qz8f Qz173 Qz7 Qz55 Qz8c Qz18.
Import Qze3 Qz4ff Qz32a Qz890 Qz8b9 Qz8d0 Qz4a6 Qz4a5 Qz4f9 Qz3b8 Qz1e Qzf7 Qz159 Qz4f Qz31e Qz2db.
Import SourceSemantics.
Import Qz23 Qz453 Qz8d4 Qz6aa Qz6a4 Qz6a6 Qz6a5 Qz184 Qz64a Qz1e Qz874.
Import Qz8cb Qz8dd Qz676.
Import Qz8de.
Import Qz450 Qzd4 Qz1 Qz67 Qz8c Qz8ec Qz8eb.
Import Qz8f3 Qz8ea Qz32a Qz876 Qz8e6 Qz32b Qz7c5 Qz8f4 Qz362 Qz883 Qz44a Qz2ac Qz173 Qze6 Qz55.
Import Qz8fd Qz8fe Qz8ff Qz8f6.
Import Qzae4 Qzae5.
Import Qzb01 Qzae6.
Import Qzb02 Qzb03 Qzb1d Qzb5f Qzb9c Qzb1e Qzb5c Qzb5b Qz82c Qz908 Qz44f.
Import Qzb9d Qzba0.
Import Qz31b Qzc4a Qzc53 Qzc54.
Import Qzc55 Qzc7f Qzc80 Qzc75 Qz1c6.
Import Qzc81 Qzc87 Qzc85 Qzc88 Qz624 Qz8f.
Import Qzcab Qzcac Qzc77 Qzc63 Qzc60 Qzfc Qz2e9 Qz4fa Qz4ff Qzc49 Qz63 Qz17c.
Import Qzcad Qz1c2 Qz8f5.
Import Qzcb0 Qzcaf Qz1c3 Qzcb3 Qzcb8.
Import Qzcb9 Qzd1f Qzd20 Qzd21 Qzd22 Qzd23.
Import Qzd45 Qzd43 Qzd41 Qzd46.
Import Qzd57 Qzd58 Qzcc1 Qzcc3 Qzcc2 Qz54.
Import Qz8f2 Qzc0b.
Import Qzd59 Qzc08 Qzcca Qzcb7 Qzd5a Qzd4f Qzd52.
Import Qzc09 Qz8c5 Qzd5b Qz5ad Qzc06.
Import Qzd5c Qzd5e Qzd60.
Import Qzd61 Qzd62 Qzd64.
Import Qze96.
Import Qz6f5 Qzeb3 Qzebc Qzeb2 Qzc0c Qzd65 Qze97 Qz159 Qz4a Qz508.
Import Qzed3 Qzef0 Qzeef Qzef5 Qze99 Qz670.
Import Qzef6 Qzde.
Import Qz1344 Qzed2 Qzf0c Qzf21 Qzf45.
Import Qz1d96 Qz19a9 Qz1345.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.

(* warm_address on the message account warm row: one coherent moved row that keeps the authorization pair apart,
   stays truncatable (linked), keeps its address/width/stride, and leaves other owned memory unchanged. *)
Theorem warm_address_pair_linked {F}(s t:state 64 F) child warm hp key written second a b ret:
let pair:=[auth_row written a;auth_row second b] in
mapped s ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord child) ->
gas_cell s child 168=Word(table_address warm) ->has_word s(strlit "addr")key ->
truncate_row s hp warm ->heap_ptr_at s hp ->aligned 3 hp ->w2n hp<=w2n heap_limit ->
table_bytes warm<=24 ->aligned 3 key ->w2n key+24<=w2n hp ->
apart_from(fun c k=>c=key /\k=24)warm ->
instance_group s hp(below_owns prefix_base written)pair ->
(forall row,List.In row pair ->apart_from(instance_segments row)warm) ->
evaluate(function_body guestFn_warm_address,s)=(Some(panSem.Return ret),t) ->
exists stop moved,heap_ptr_at t stop /\aligned 3 stop /\w2n hp<=w2n stop<=w2n heap_limit /\
table_address moved=table_address warm /\table_bytes moved=table_bytes warm /\table_stride moved=table_stride warm /\
truncate_row t stop moved /\instance_group t stop(below_owns prefix_base written)pair /\
(forall row,List.In row pair ->apart_from(instance_segments row)moved) /\
(forall X,apart_from X warm ->(forall b n0,X b n0 ->w2n b+n0<=w2n hp) ->apart_from X moved) /\
(forall base bytes cell,88<=w2n base ->24<=bytes ->w2n base+bytes<=w2n hp ->apart_from(fun c k=>c=base /\k=bytes)warm ->
contained_word base bytes cell ->memory t cell=memory s cell) /\
memaddrs t=memaddrs s /\be t=be s.
Proof.
intros pair M Ev Slot Key T H Al Lim W Ak Kh Ap G Apart Run.
destruct(warm_authorization_pair s t child warm hp key written second a b(Some(panSem.Return ret))M Ev Slot Key T H Al Lim W Ak Kh Ap G Apart Run Logic.I)
as(stop1 & m1 & H1 & A1 & S1 & Ad1 & T1 & G1 & P1).
destruct(warm_address_linked s t child warm hp key ret M Ev Slot Key T H Al Lim W Ak Kh Ap Run)
as(stop2 & m2 & H2 & A2 & S2 & Ad2 & By2 & St2 & T2 & Tr2 & Keep2 & D2 & B2).
assert(E:stop1=stop2)by(unfold heap_ptr_at in H1,H2;rewrite H1 in H2;injection H2 as ->;reflexivity);subst stop2.
assert(Em:m1=m2)by exact(reusable_address_unique t stop1 stop1 m1 m2(proj1 T1)(proj1 T2)(eq_trans Ad1(eq_sym Ad2))).
subst m2.
exists stop1,m1;split;[exact H1|split;[exact A1|split;[exact S1|split;[exact Ad1|split;[exact By2|split;[exact St2|split;[exact T1|split;[exact G1|split;[exact P1|split;[exact Tr2|split;[exact Keep2|split;[exact D2|exact B2]]]]]]]]]]]].
Qed.
End Qz1e31.

Module Qz1e32.
Import Qz6a8 Qz6aa.
Import alignment.
Import Qzd5d Qz6a4 Qz8f2.
Import Qz8b8.
Import Qz957.
Import Qz5d5 Qzaff Qz4a Qzb00 Qzaea.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz81 Qze1 Qze0 Qz5bf Qz17c Qz3ad Qz5c0 Qz317 Qz600 Qz5fa Qz5ff Qz382 Qz3b3 Qz1 Qz3ab Qz333 Qz3ac ProtectedGlobal Qz6ac Qz628 Qz318.
Import Parameters.
Import Qz6ad Qz876 Qz877 Qz32b Qz330 Qz88f Qz8f Qz173 Qz7 Qz55 Qz8c Qz18.
Import Qze3 Qz4ff Qz32a Qz890 Qz8b9 Qz8d0 Qz4a6 Qz4a5 Qz4f9 Qz3b8 Qz1e Qzf7 Qz159 Qz4f Qz31e Qz2db.
Import SourceSemantics.
Import Qz2ac Qz23 Qz453 Qz8d4 Qz6aa Qz6a4 Qz6a6 Qz6a5 Qz184 Qz64a Qz4a Qz44a Qz1e Qz874.
Import Qz8cb Qz8dd Qz676.
Import Qz8de.
Import lemmas.
Import Qz450 Qz1 Qz67 Qz8c Qz8ec Qz8eb.
Import Qz8f3 Qz8ea Qz32a Qz876 Qz8e6 Qz32b Qz7c5 Qz8f4 Qz362 Qz883 Qz44a Qz2ac Qz173 Qze6 Qz55.
Import Qz8fd Qz8fe Qz8ff Qz8f6.
Import Qzae4 Qzae5.
Import Qzb01 Qzae6.
Import Qzb02 Qzb03 Qzb1d Qzb5f Qzb9c Qzb1e Qzb5c Qzb5b Qz82c Qz908 Qz44f.
Import Qzb9d Qzba0.
Import Qz31b Qzc4a Qzc53 Qzc54.
Import Qzc55 Qzc7f Qzc80 Qzc75 Qz1c6.
Import Qzc81 Qzc87 Qzc85 Qzc88 Qz624 Qz8f.
Import Qzcab Qzcac Qzc77 Qzc63 Qzc60 Qzfc Qz2e9 Qz4fa Qz4ff Qzc49 Qz63 Qz17c.
Import Qzcad Qz1c2 Qz8f5.
Import Qzcb0 Qzcaf Qz1c3 Qzcb3 Qzcb8.
Import Qzcb9 Qzd1f Qzd20 Qzd21 Qzd22 Qzd23.
Import Qzd45 Qzd43 Qzd41 Qzd46.
Import Qzd57 Qzd58 Qzcc1 Qzcc3 Qzcc2 Qz54.
Import Qz8f2 Qzc0b.
Import Qzd59 Qzc08 Qzcca Qzcb7 Qzd5a Qzd4f Qzd52.
Import Qzc09 Qz8c5 Qzd5b Qz5ad Qzc06.
Import Qzd5c Qzd5e.
Import Qzd61 Qzc0c Qzd64.

Import Qzd66.
Import Qz670 Qze97 Qze96 Qze98.
Import Qzddd.
Import Qze99 Qzd60 Qz184 Qzd62 Qzd65 Qzd4 Qz4a.
Open Scope N_scope.

Lemma off_w48(m:word 64)o:w2n m+o<dimword 64 ->w2n(m+n2w o)%w=w2n m+o.
Proof. intro B;exact(frame_slot_offset m o B). Qed.
(* The two message access slots carry over when their cells are kept. *)
Lemma msg_rows_frame {F}(s t:state 64 F)msg items:
List.Forall2(represents_block_row s msg)message_access_rows items ->memaddrs t=memaddrs s ->
memory t(msg+n2w 152)%w=memory s(msg+n2w 152)%w ->memory t(msg+n2w 160)%w=memory s(msg+n2w 160)%w ->
List.Forall2(represents_block_row t msg)message_access_rows items.
Proof.
intros W D G1 G2.
inversion W as[|? a ? tl RA Rest];subst;inversion Rest as[|? b ? e RB End];subst;inversion End;subst.
destruct RA as((Da & Sa) & Wa & Ta),RB as((Db & Sb) & Wb & Tb).
change(gas_cell s msg 152=Word(table_address a))in Sa;change(gas_cell s msg 160=Word(table_address b))in Sb.
constructor;[|constructor;[|constructor]].
- split;[split;[rewrite D;exact Da|change(gas_cell t msg 152=Word(table_address a));unfold gas_cell in *;rewrite G1;exact Sa]|exact(conj Wa Ta)].
- split;[split;[rewrite D;exact Db|change(gas_cell t msg 160=Word(table_address b));unfold gas_cell in *;rewrite G2;exact Sb]|exact(conj Wb Tb)].
Qed.

(* runtime_message_frame tolerating a change at msg+48 (the reservoir slot written by depth_prepare). *)
Lemma runtime_message_frame_x {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp stop:
runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->heap_ptr_at s hp ->heap_ptr_at t stop ->
aligned 3 stop ->w2n hp<=w2n stop<=w2n heap_limit ->
FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") ->FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts") ->
memaddrs t=memaddrs s ->be t=be s ->(forall a,w2n a+8<=w2n hp ->a<>(msg+n2w 48)%w ->memory t a=memory s a) ->
runtime_message_tables t bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros (h & old & fresh & warm & H & Ah & Hi & BsFit & TxFit & Floor & Top & First & Bs & Ts & Block & Tx & Warm & Gr & Unique & Bounds) Ptr Stop Al Span BG TG Dom Byte Keep.
unfold heap_ptr_at in H;rewrite Ptr in H;injection H as <-.
assert(M48:w2n(msg+n2w 48)%w=w2n msg+48)by(rewrite off_w48 by(pose proof(w2n_lt hp);lia);reflexivity).
exists stop,old,fresh,warm;split;[exact Stop|split;[exact Al|split;[lia|split;[exact BsFit|split;[exact TxFit|split;[exact Floor|split;[exact Top|split;[lia|]]]]]]]].
split;[rewrite BG;exact Bs|split;[rewrite TG;exact Ts|]].
split.
- apply(transfer_table_bindings s t bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x [L E];apply Keep;[lia|intros Ex;subst x;lia]]|exact Block].
intros row I;apply in_app_or in I as[I|[<-|[]]];[exact(planned_offsets _ _ block_rows_checked _ I)|reflexivity].
- split.
+ apply(transfer_table_bindings s t tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x [L E];apply Keep;[lia|intros Ex;subst x;lia]]|exact Tx].
intros row I;unfold tx_rows in I;cbn[List.In]in I;repeat destruct I as[<-|I];try contradiction;reflexivity || (vm_compute;discriminate).
+ split.
* apply(msg_rows_frame s t msg warm Warm Dom);unfold gas_cell;apply Keep;
(rewrite off_w48 by(pose proof(w2n_lt hp);lia);lia)||(intros Ex;apply(f_equal(@w2n 64))in Ex;rewrite !off_w48 in Ex by(pose proof(w2n_lt hp);lia);lia).
* split;[|split;[exact Unique|intros b len O;specialize(Bounds b len O);lia]].
apply(runtime_group_data_frame s t hp stop _ _ Gr (proj1 Span) Dom Byte);intros r b len a I Seg [Low End].
destruct(proj1(proj1 Gr r I))as(Base & Width & Wide & Rep).
destruct(reusable_table_contents_segments s hp _ _ _ _ Rep Base Wide b len Seg)as(_ & _ & Limit);apply Keep;[lia|].
pose proof(proj2(proj1 Gr r I)(fence)(w2n first-w2n fence)b len(or_intror(conj eq_refl eq_refl))Seg)as Ap.
intros Ex;subst a;unfold segment_apart in Ap;lia.
Qed.

Import Qz1345 Qzeed Qzebc Qz11ab Qzf0c Qz6f5 Qzde.
(* The access-row links of the message survive a change at msg+48: each link is re-anchored on the runtime warm row,
   which lies apart from the owned message block [fence,first). *)
Lemma warm_links_frame_x {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp:
runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->heap_ptr_at s hp ->
warm_link_at s msg 152 ->warm_link_at s msg 160 ->memaddrs t=memaddrs s ->be t=be s ->
(forall a,w2n a+8<=w2n hp ->a<>(msg+n2w 48)%w ->memory t a=memory s a) ->
warm_link_at t msg 152 /\warm_link_at t msg 160.
Proof.
intros(h & old & fresh & warm & H & Ah & Hi & BsFit & TxFit & Floor & Top & First & Bs & Ts & Block & Tx & W & G & Unique & Bounds)Ptr L1 L2 Dom Byte Keep.
unfold heap_ptr_at in H;rewrite Ptr in H;injection H as <-.
assert(M48:w2n(msg+n2w 48)%w=w2n msg+48)by(apply frame_slot_offset;pose proof(w2n_lt hp);lia).
inversion W as[|? a ? tl RA Rest];subst;inversion Rest as[|? b ? e RB End];subst;inversion End;subst.
destruct RA as((Da & Sa) & Wa & Ta),RB as((Db & Sb) & Wb & Tb).
change(gas_cell s msg 152=Word(table_address a))in Sa;change(gas_cell s msg 160=Word(table_address b))in Sb.
assert(Ia:List.In a((old++fresh)++[a;b]))by(apply in_or_app;right;cbn;tauto).
assert(Ib:List.In b((old++fresh)++[a;b]))by(apply in_or_app;right;cbn;tauto).
assert(Move:forall r,List.In r((old++fresh)++[a;b]) ->forall off,gas_cell s msg off=Word(table_address r) ->(off=152 \/off=160) ->
warm_link_at s msg off ->warm_link_at t msg off).
{ intros r I off Sr Off Lr.
destruct(proj1 G r I)as(Ready & Ap).
pose proof(conj Ready(warm_link_instance s msg off hp r Lr Sr Ready))as T.
exists hp,r;split.
- unfold gas_cell in *;rewrite Keep;[exact Sr|rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);destruct Off as[-> | ->];lia|].
intros Ex;apply(f_equal(@w2n 64))in Ex;rewrite frame_slot_offset in Ex by(pose proof(w2n_lt hp);destruct Off as[-> | ->];lia);rewrite M48 in Ex;destruct Off as[-> | ->];lia.
- apply(truncate_row_segments s t hp r T Dom Byte).
intros b0 len cell Seg(C1 & C2);pose proof(row_segments_below s hp r b0 len T Seg)as Hb.
pose proof(Ap fence(w2n first-w2n fence)b0 len(or_intror(conj eq_refl eq_refl))Seg)as Sep.
apply Keep;[lia|intros Ex;subst cell;unfold segment_apart in Sep;lia]. }
exact(conj(Move a Ia 152 Sa(or_introl eq_refl)L1)(Move b Ib 160 Sb(or_intror eq_refl)L2)).
Qed.

(* The invariant carried through depth_prepare for an opened child ev of message msg. *)
Definition prep_links {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first ev:=
runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first /\child_message_links s ev msg /\
warm_link_at s msg 152 /\warm_link_at s msg 160.

Lemma prep_links_move {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first ev:
frame_record ev ->globals t=globals s ->memaddrs t=memaddrs s ->be t=be s ->
(forall a,a<>(msg+n2w 48)%w ->w2n a<w2n ev+192 ->memory t a=memory s a) ->
prep_links s bs pl rows n bo arr tx log builder msg fence first ev ->prep_links t bs pl rows n bo arr tx log builder msg fence first ev.
Proof.
intros Fr Gl Dom Byte Keep(G & (C1 & C2) & L1 & L2).
pose proof G as(hp & old & fresh & warm & H & Al & Lim & _ & _ & _ & Msg & Top & _).
pose proof(proj1 Fr)as Low;change(w2n heap_limit<=w2n ev)in Low.
pose proof(proj1(proj2 Fr))as Upr;change(w2n ev+280<=2965299200)in Upr.
assert(M48:w2n(msg+n2w 48)%w=w2n msg+48)by(apply frame_slot_offset;pose proof(w2n_lt hp);lia).
assert(Kh:forall a,w2n a+8<=w2n hp ->a<>(msg+n2w 48)%w ->memory t a=memory s a)
by(intros a A N;apply Keep;[exact N|change(w2n heap_limit)with 2952790016 in Lim,Low;lia]).
assert(Ht:heap_ptr_at t hp)by(unfold heap_ptr_at;rewrite Gl;exact H).
split;[apply(runtime_message_frame_x s t bs pl rows n bo arr tx log builder msg fence first hp hp G H Ht Al(conj(N.le_refl _)Lim));
[rewrite Gl;reflexivity|rewrite Gl;reflexivity|exact Dom|exact Byte|exact Kh]|].
assert(Cell:forall off,(off=168 \/off=176) ->memory t(ev+n2w off)%w=memory s(ev+n2w off)%w).
{ intros off Off;apply Keep.
- intros Ex;apply(f_equal(@w2n 64))in Ex;rewrite M48,frame_slot_offset in Ex by(destruct Off as[-> | ->];change(dimword 64)with 18446744073709551616;lia);
change(w2n heap_limit)with 2952790016 in Lim,Low;lia.
- rewrite frame_slot_offset by(destruct Off as[-> | ->];change(dimword 64)with 18446744073709551616;lia);destruct Off as[-> | ->];lia. }
assert(MsgCell:forall off,(off=152 \/off=160) ->memory t(msg+n2w off)%w=memory s(msg+n2w off)%w).
{ intros off Off;apply Kh.
- rewrite frame_slot_offset by(pose proof(w2n_lt hp);destruct Off as[-> | ->];lia);destruct Off as[-> | ->];lia.
- intros Ex;apply(f_equal(@w2n 64))in Ex;rewrite M48,frame_slot_offset in Ex by(pose proof(w2n_lt hp);destruct Off as[-> | ->];lia);destruct Off as[-> | ->];lia. }
split;[unfold child_message_links,load_table in *;split;[rewrite(Cell 168),(MsgCell 152) by auto;exact C1|rewrite(Cell 176),(MsgCell 160)by auto;exact C2]|].
exact(warm_links_frame_x s t bs pl rows n bo arr tx log builder msg fence first hp G H L1 L2 Dom Byte Kh).
Qed.
End Qz1e32.

Module Qz1e33.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import extra.
Import lemmas.
Import option.
Import asm.
Import list.
Import alist.
Import ffi.
Import Qzd65 Qzc09 Qz662 Qz2ef Qz1c5 Qza1 Qz1623 Qz1643 Qzd4 Qz3 Qz17c Qz1 Qz1393 Qz150 Qz676 Qz318 Qz19be Qz19c0 Qz19bf Qz19ce Qz19cc Qz44f Qz4a Qzc14 Qzd0 Qz3ac Qz333 Qz3ad Qz31b Qzc07 Qz5f3 Qz41a Qz184 Qze0 Qz18 Qz67 Qz14d3 Qzc0c Qz5bf Qz2ac Qz40 Qz673 Qz601 Qz13a3 Qz1c Qz64 Qz81 Qz6a4 Qz66f Qzf7 Qze3 Qz5 Qz74 Qz672 Qz600 Qz159 Qz173 Qz1615 Qz5bc Qz19cf Qz19d1 Qzf5 Qz14fd Qz4f.
Import Qz19d2 Qz1830 Qzebc Qzeed Qz8f Qze97 Qzc08 Qz54 Qze96 Qzc06 Qz675 Qz158 Qzeb3 Qz670 Qz5ad Qze98 Qze99 Qz1035 Qz1345.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.

(* Linked companion of table_state: the table's row (address tab, given width and lanes) is truncatable
   (reusable-ready and linked or empty) and apart from the owned prefix [lo,tab). *)
Definition linked_companion {F}(s:state 64 F)(lo tab:word 64)size lanes:=
exists hp r,heap_ptr_at s hp /\table_address r=tab /\table_bytes r=size /\table_lanes r=lanes /\
truncate_row s hp r /\apart_from(below_owns lo tab)r.

Section InsertLinked.
Context {F:Type}(u t:state 64 F)(x:varname)(key:exp 64)(lo tab kv:word 64)(size stride lanes:N).
Hypothesis Mu:mapped u.
Hypothesis Run:evaluate(panLang.Call(Some(None,None))(strlit "htab_set")[Var Local x;key;panLang.Const(n2w 1)],u)=(None,t).
Hypothesis Lx:FLOOKUP(locals u)x=Some(ValWord tab).
Hypothesis Ek:eval u key=Some(ValWord kv).
Hypothesis Base:sourceBase<=w2n tab.
Hypothesis Str8:8<=stride.
Hypothesis Lo88:88<=w2n lo.
Hypothesis Gap:w2n lo+24<=w2n tab.
Hypothesis Fit:w2n kv+size<=dimword 64.
Hypothesis Cover:forall a,query_words kv size a ->contained_word lo(w2n tab-w2n lo)a.
Hypothesis State:table_state u lo tab size stride.
Hypothesis Comp:linked_companion u lo tab size lanes.

Theorem table_insert_linked:linked_companion t lo tab size lanes.
Proof.
destruct(ordinary_call_exit _ _ _ _ _ Run Logic.I)as(vs & p & ls & rt & v & z & Args & L & Body & _ & ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite Lx,Ek in Args;injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "htab_set")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(function_body guestFn_htab_set,One)))
by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Mu),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Body with evaluate(_,?en)=_=>set(e:=en)in Body end.
assert(Me:mapped e)by exact Mu.
assert(Ht:has_word e(strlit "t")tab)by(unfold has_word,e;cbn[set_locals locals list.ZIP list.MAP List.map fst];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(Hk:has_word e(strlit "key")kv)by(unfold has_word,e;cbn[set_locals locals list.ZIP list.MAP List.map fst];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(Hv:has_word e(strlit "value")(n2w 1))by(unfold has_word,e;cbn[set_locals locals list.ZIP list.MAP List.map fst];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
destruct Comp as(hp & r & H & At & Bt & Lt & Tr & Ap).
destruct State as(hp' & a & H' & Al & Lim & Contents & _).
assert(Eh:hp'=hp)by(unfold heap_ptr_at in H,H';rewrite H in H';injection H' as ->;reflexivity);subst hp'.
assert(Owns:forall b len,below_owns lo tab b len ->88<=w2n b /\24<=len /\w2n b+len<=w2n hp).
{ intros b len(-> & ->).
pose proof(table_contents_segments u hp tab size stride a Contents Base Str8)as Segs.
pose proof(Segs tab 88 ltac:(left;split;reflexivity));lia. }
assert(Te:truncate_row e hp r)by(apply(truncate_row_frame u e hp r);[reflexivity|exact Tr]).
assert(He:heap_ptr_at e hp)by exact H.
assert(G:reusable_instance_group e hp(below_owns lo tab)[r]).
{ split;[intros r0[<-|[]];exact(conj(proj1 Te)Ap)|intros r0 q[<-|[]][<-|[]]N;contradiction]. }
assert(Cv:forall cell,query_words kv(table_bytes r)cell ->exists b n,other_segments(below_owns lo tab)[]b n /\contained_word b n cell).
{ intros cell Q;rewrite Bt in Q;exists lo,(w2n tab-w2n lo);split;[left;split;reflexivity|exact(Cover cell Q)]. }
assert(Ft:w2n kv+table_bytes r<=dimword 64)by(rewrite Bt;exact Fit).
assert(Tt:has_word e(strlit "t")(table_address r))by(rewrite At;exact Ht).
destruct(insert_linked_row_with_reusable_peers e z hp(below_owns lo tab)r[]kv(n2w 1)v Te G(fun q I=>match I with end)Owns Cv Ft He Al Lim Me Tt Hk Hv Body)
as(stop & new & Hz & Alz & Span & _ & Tz & Gz & _).
exists stop,(replace_arrays r new);split;[exact Hz|split;[exact At|split;[exact Bt|split;[exact Lt|split]]]].
- apply(truncate_row_frame z _ stop _);[reflexivity|exact Tz].
- exact(proj2(proj1 Gz _(or_introl eq_refl))).
Qed.
End InsertLinked.

Lemma companion_frame {F}(s t:state 64 F)lo tab size lanes:
state_frame t=state_frame s ->linked_companion s lo tab size lanes ->linked_companion t lo tab size lanes.
Proof.
intros E(hp & r & H & A & B & L & T & Ap);exists hp,r.
assert(G:globals t=globals s)by exact(f_equal(@globals 64 F)E).
split;[unfold heap_ptr_at;rewrite G;exact H|split;[exact A|split;[exact B|split;[exact L|split;[exact(truncate_row_frame s t hp r E T)|exact Ap]]]]].
Qed.

(* The warming loops with the linked companion carried through every insertion. *)
Section PrecompilesL.
Context {F:Type}(lo tab base:word 64).
Hypothesis Base:sourceBase<=w2n tab.
Hypothesis Lo88:88<=w2n lo.
Hypothesis Gap:w2n lo+24<=w2n tab.
Hypothesis Cover:forall j a,j<18 ->query_words(base+n2w(j*20))%w 20 a ->contained_word lo(w2n tab-w2n lo)a.
Hypothesis Room:w2n base+360<=w2n tab.





End PrecompilesL.

Section WarmLoopL.
Context {F:Type}(x i:varname)(key g:exp 64)(lo tab:word 64)(size stride lanes bound:N)(s0:state 64 F).
Hypothesis Xi:x<>i.
Hypothesis Base:sourceBase<=w2n tab.
Hypothesis Width:table_key_width size.
Hypothesis Str:stride=8*lanes.
Hypothesis Str8:8<=stride.
Hypothesis Lo88:88<=w2n lo.
Hypothesis Gap:w2n lo+24<=w2n tab.
Hypothesis Bytes:ordinary_with_bytes(warm_body x i key)=true.
Hypothesis Bound:bound<dimword 64.
(* the counter is the only local the loop changes, and the owned segment stays as at s0 *)
Definition warm_frameL(s:state 64 F):=
(forall y,y<>i ->FLOOKUP(locals s)y=FLOOKUP(locals s0)y) /\
(forall a,contained_word lo(w2n tab-w2n lo)a ->memory s a=memory s0 a) /\memaddrs s=memaddrs s0 /\
FLOOKUP(globals s)precompile_global=FLOOKUP(globals s0)precompile_global.
Hypothesis Guard:forall(s:state 64 F)j w,warm_frameL s ->has_word s i(n2w j) ->j<=bound ->eval s g=Some(ValWord w) ->w<>n2w 0 ->j<bound.
Hypothesis Key:forall(s:state 64 F)j,warm_frameL s ->has_word s i(n2w j) ->j<bound ->
exists kv,eval s key=Some(ValWord kv) /\w2n kv+size<=dimword 64 /\
forall a,query_words kv size a ->contained_word lo(w2n tab-w2n lo)a.

Lemma warm_body_stepL(s t:state 64 F)j:
mapped s ->has_word s x tab ->j<bound ->warm_frameL s ->table_state s lo tab size stride ->linked_companion s lo tab size lanes ->has_word s i(n2w j) ->
evaluate(warm_body x i key,s)=(None,t) ->
has_word t i(n2w(j+1)) /\warm_frameL t /\table_state t lo tab size stride /\linked_companion t lo tab size lanes /\warm_effect lo tab s t.
Proof.
intros M Ax J Fr Ts Lc I Run;rewrite evaluate_eqn in Run;cbn [warm_body evaluate_body] in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(panLang.Call(Some(None,None))(strlit "htab_set")[Var Local x;key;panLang.Const(n2w 1)],s)) as[[r|] u] eqn:Insert in Run;[discriminate|].
destruct(Key s j Fr I J)as(kv & Ek & Fit & Cov).
destruct(table_insert_step s u x key lo tab kv size stride lanes M Insert Ax Ek Base Width Str Str8 Lo88 Gap Fit Cov Ts)
as(Tu & Keep & Grow & Loc & Dom & Byte & Code & Keys).
pose proof(table_insert_linked s u x key lo tab kv size stride lanes M Insert Ax Ek Base Str8 Lo88 Gap Fit Cov Ts Lc)as Lu.
assert(Iu:has_word u i(n2w j))by(unfold has_word;rewrite Loc;exact I).
pose proof(run_keeps_key _ _ protected_precompiles(panLang.Call(Some(None,None))(strlit "htab_set")[Var Local x;key;panLang.Const(n2w 1)],s)(proj1 M)eq_refl _ _ Insert)as Pk.
rewrite evaluate_eqn in Run;cbn [evaluate_body] in Run;rewrite(increment_eval u i _ (n2w 1) Iu) in Run;destruct(is_valid_value _ _ _ _) in Run;[injection Run as <-|discriminate Run].
rewrite word_add_n2w;split;[apply bind_same|split;[split;[|split;[|split]]|split;[exact Tu|split;[(apply(companion_frame u);[reflexivity|exact Lu])|]]]].
- intros y Ny;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[E|_];[congruence|rewrite Loc;exact(proj1 Fr y Ny)].
- intros a C;cbn[set_var set_locals memory];rewrite(Keep a C);exact(proj1(proj2 Fr)a C).
- cbn[set_var set_locals memaddrs];rewrite Dom;exact(proj1(proj2(proj2 Fr))).
- cbn[set_var set_locals globals];rewrite Pk;exact(proj2(proj2(proj2 Fr))).
- split;[exact Keep|split;[exact Grow|split;[exact Dom|split;[exact Byte|split;[exact Code|exact Keys]]]]].
Qed.

Theorem warm_loop_stateL(s t:state 64 F)j:
mapped s ->has_word s x tab ->j<=bound ->warm_frameL s ->table_state s lo tab size stride ->linked_companion s lo tab size lanes ->has_word s i(n2w j) ->
evaluate(While g(warm_body x i key),s)=(None,t) ->
has_word t x tab /\warm_frameL t /\table_state t lo tab size stride /\linked_companion t lo tab size lanes /\warm_effect lo tab s t.
Proof.
remember(bound-j) as left;revert j s Heqleft;induction left as[left IH] using(well_founded_induction N.lt_wf_0).
intros j s -> M Ax Range Fr Ts Lc I Run.
rewrite evaluate_eqn in Run;cbn [evaluate_body] in Run;rewrite fix_clock_evaluate in Run.
destruct(eval s g) as[[[w]| | ]|] eqn:Gd in Run;try discriminate.
destruct(negb _) eqn:On in Run.
2:{ injection Run as <-;split;[exact Ax|split;[exact Fr|split;[exact Ts|split;[exact Lc|]]]].
split;[intros;reflexivity|split;[pose proof Ts as(hp & _ & H & _);exists hp,hp;split;[exact H|split;[exact H|lia]]|split;[reflexivity|split;[reflexivity|split;[reflexivity|intros;reflexivity]]]]]. }
assert(J:j<bound).
{ apply(Guard s j w Fr I Range Gd);intros ->;rewrite(proj2(bool_decide_spec _)eq_refl)in On;discriminate On. }
destruct(clock s=?0) eqn:Tick in Run;[discriminate|].
destruct(evaluate(warm_body x i key,dec_clock s)) as[[r|] u] eqn:Step in Run.
{ pose proof(byte_flow_sound _ Bytes(dec_clock s) u _ Step) as Ex;destruct r;try discriminate;contradiction. }
destruct(warm_body_stepL(dec_clock s)u j M Ax J Fr Ts(companion_frame s(dec_clock s)_ _ _ _ eq_refl Lc)I Step)as(Iu & Fu & Tu & Lu & Eff).
assert(Au:has_word u x tab)by(unfold has_word;rewrite(proj1 Fu x Xi);rewrite<-(proj1 Fr x Xi);exact Ax).
destruct(IH(bound-(j+1))ltac:(lia)(j+1)u eq_refl(mapped_preserved _ _ _ _ Step M)Au ltac:(lia)Fu Tu Lu Iu Run)as(At & Ft & Tt & Lt & Eff2).
split;[exact At|split;[exact Ft|split;[exact Tt|split;[exact Lt|exact(warm_effect_trans lo tab s u t Eff Eff2)]]]].
Qed.
End WarmLoopL.

(* Seed: a table in its empty state (root known empty) carries the linked companion. *)
Lemma companion_of_empty {F}(s:state 64 F)lo tab size lanes:
sourceBase<=w2n tab ->table_key_width size ->8<=8*lanes ->
table_state s lo tab size(8*lanes) ->root_known_empty s tab ->linked_companion s lo tab size lanes.
Proof.
intros Base Wid Str8(hp & a & H & Al & Lim & Contents & Out)Root.
exists hp,(Build_table_instance tab size lanes a);split;[exact H|split;[reflexivity|split;[reflexivity|split;[reflexivity|split]]]].
- split;[split;[exact Base|split;[exact Wid|split;[exact Str8|exact(fresh_contents_reusable s hp tab size(8*lanes)a Contents)]]]|left;exact Root].
- intros b n c k(-> & ->)Seg.
unfold instance_segments,array_segments,table_segment in Seg;cbn[table_address table_stride table_arrays_at table_lanes]in Seg.
destruct Out as(O1 & O2 & O3 & O4).
destruct Seg as[(-> & ->)|[(-> & ->)|[(-> & ->)|(-> & ->)]]];assumption.
Qed.

(* The level-2 walk with the linked companion: seeded at the aa constructor (empty root), carried through the sender insert and both loops. *)
Local Abbreviation lo:=(n2w 88:word 64).
Theorem level2_walkL {F}(m:state 64 F)h0 bo arr pl rows n bs cells s1 tab stop site(root:prog 64)(st0:state 64 F){result:Prop}:
mapped m ->heap_ptr_at m h0 ->w2n h0<=w2n heap_limit ->transaction_request_invariant bo arr pl rows n bs cells m ->(exists c,cells c) ->
(forall c a,cells c ->catalog_read_word m h0 bs pl rows n bo arr c a ->w2n sponge_frontier<=w2n a) ->
FLOOKUP(locals s1)(strlit "aa")=Some(ValWord tab) ->created_table s1 tab stop 20 24 ->w2n h0<=w2n tab ->aligned 3 tab=true ->
mapped s1 ->be s1=be m ->frozen bo arr pl rows n bs cells m h0 s1 ->
(exists kv,FLOOKUP(locals s1)(strlit "sender")=Some(ValWord kv) /\w2n lo<=w2n kv /\w2n kv+20<=w2n tab) ->
(exists base,FLOOKUP(globals s1)precompile_global=Some(ValWord base) /\w2n lo<=w2n base /\w2n base+360<=w2n tab) ->
(exists nalv,FLOOKUP(locals s1)(strlit "nal")=Some(ValWord nalv) /\w2n nalv+1<9223372036854775808 /\
forall(s:state 64 F)j,(forall y,y<>strlit "i" ->FLOOKUP(locals s)y=FLOOKUP(locals s1)y) ->
(forall a,contained_word lo(w2n tab-w2n lo)a ->memory s a=memory s1 a) ->memaddrs s=memaddrs s1 ->
has_word s(strlit "i")(n2w j) ->j<w2n nalv+1 ->
exists kv,eval s address_key=Some(ValWord kv) /\w2n lo<=w2n kv /\w2n kv+20<=w2n tab) ->
(forall s3,table_state s3 lo tab 20 24 ->linked_companion s3 lo tab 20 3 ->mapped s3 ->be s3=be m ->frozen bo arr pl rows n bs cells m h0 s3 ->
(forall y,y<>strlit "i" ->FLOOKUP(locals s3)y=FLOOKUP(locals s1)y) ->
(forall a,contained_word lo(w2n tab-w2n lo)a ->memory s3 a=memory s1 a) ->memaddrs s3=memaddrs s1 ->
reached root st0 ak_node s3 ->caller_path process_message_binding invoke_message site ak_node s3 ->result) ->
reached root st0 aa_cont s1 ->caller_path process_message_binding invoke_message site aa_cont s1 ->result.
Proof.
intros Mm H0 Lh Im Cells Sp La Created Tlo At M1 B1 P1(kv & Ls & Kl & Kh)(base & Bp & Bl & Bh)(nalv & Ln & Nb & KA)L3 Q R.
pose proof(frontier_gap m h0 bo arr pl rows n bs cells H0 Lh Im Cells Sp)as G80.
assert(Lo88:88<=w2n lo)by(vm_compute;discriminate).
assert(Wlo:w2n lo=88)by reflexivity.
assert(Gap:w2n lo+24<=w2n tab)by(rewrite Wlo;change(w2n sponge_frontier)with 2701132496 in G80;lia).
assert(Sp88:forall c a,cells c ->catalog_read_word m h0 bs pl rows n bo arr c a ->w2n lo<=w2n a)
by(intros c a Hc Rd;rewrite Wlo;pose proof(Sp c a Hc Rd);change(w2n sponge_frontier)with 2701132496 in *;lia).
assert(Base:sourceBase<=w2n tab)by(change(w2n sponge_frontier)with 2701132496 in G80;unfold sourceBase;lia).
assert(Xi:strlit "aa"<>strlit "i")by discriminate.
pose proof(w2n_lt tab)as Tt.
rewrite aa_cont_shape in R,Q.
(* Skip *)
destruct(path_seq_r _ _ _ _ _ _ _ _ Q R eq_refl)as(x0 & E0 & R0 & Q0);apply skip_run in E0;subst x0.
(* htab_set(aa, sender, 1) *)
destruct(path_seq_r _ _ _ _ _ _ _ _ Q0 R0 eq_refl)as(x1 & E1 & R1 & Q1).
destruct(table_insert_step s1 x1(strlit "aa")(Var Local(strlit "sender"))lo tab kv 20 24 3 M1 E1 La ltac:(cbn[eval];exact Ls)Base
ltac:(left;left;reflexivity)eq_refl ltac:(lia)Lo88 Gap ltac:(lia)(query_in_segment lo tab kv 20 aligned_88 At Kl Kh)
(created_state s1 lo tab stop 20 24 Created Gap))as(T1 & Keep1 & Grow1 & Loc1 & Dom1 & Byte1 & Code1 & Keys1).
assert(Cm0:linked_companion s1 lo tab 20 3).
{ apply(companion_of_empty s1 lo tab 20 3 Base ltac:(left;left;reflexivity)ltac:(lia)(created_state s1 lo tab stop 20 24 Created Gap)).
destruct Created as(_ & _ & _ & ks & ns & od & hf & _ & _ & Rt & _);exact Rt. }
pose proof(table_insert_linked s1 x1(strlit "aa")(Var Local(strlit "sender"))lo tab kv 20 24 3 M1 E1 La ltac:(cbn[eval];exact Ls)Base
ltac:(lia)Lo88 Gap ltac:(lia)(query_in_segment lo tab kv 20 aligned_88 At Kl Kh)(created_state s1 lo tab stop 20 24 Created Gap)Cm0)as Cm1.
pose proof(mapped_preserved _ _ _ _ E1 M1)as Mx1.
assert(Eff1:warm_effect lo tab s1 x1)by exact(conj Keep1(conj Grow1(conj Dom1(conj Byte1(conj Code1 Keys1))))).
pose proof(frozen_warm_gen m h0 bo arr pl rows n bs cells lo tab s1 x1 H0 Im Sp88 Tlo P1 M1 B1 Eff1 Mx1
ltac:(destruct T1 as(hq & _ & Hq & _ & Lq & _);exists hq;split;[exact Hq|exact Lq]))as Px1.
assert(Bx1:be x1=be m)by(rewrite Byte1;exact B1).
pose proof(run_keeps_key _ _ protected_precompiles(sender_insert,s1)(proj1 M1)eq_refl _ _ E1)as Pk1.
(* Skip *)
destruct(path_seq_r _ _ _ _ _ _ _ _ Q1 R1 eq_refl)as(x2 & E2 & R2 & Q2);apply skip_run in E2;subst x2.
(* i = 0 *)
destruct(path_seq_r _ _ _ _ _ _ _ _ Q2 R2 eq_refl)as(x3 & E3 & R3 & Q3).
destruct(assignment_state _ _ _ _ E3)as(v3 & Ev3 & ->);cbn[eval]in Ev3;injection Ev3 as <-.
set(x3:=set_var(strlit "i")(ValWord(n2w 0))x1)in *.
assert(L3a:FLOOKUP(locals x3)(strlit "aa")=Some(ValWord tab))by(unfold x3;rewrite set_var_key by discriminate;rewrite Loc1;exact La).
(* precompile loop *)
destruct(path_seq_r _ _ _ _ _ _ _ _ Q3 R3 eq_refl)as(x4 & E4 & R4 & Q4).
rewrite warm_loop_body in E4.
assert(Ptr3:FLOOKUP(globals x3)precompile_global=Some(ValWord base))by(unfold x3;cbn[set_var set_locals globals];rewrite Pk1;exact Bp).
assert(Mx3:mapped x3)by exact Mx1.
assert(Px3:frozen bo arr pl rows n bs cells m h0 x3)by(apply(frozen_same bo arr pl rows n bs cells m h0 x1 x3);[reflexivity|exact Px1]).
assert(I3:has_word x3(strlit "i")(n2w 0))by(apply bind_same).
assert(Cm3:linked_companion x3 lo tab 20 3)by(apply(companion_frame x1);[reflexivity|exact Cm1]).
destruct(warm_loop_stateL(strlit "aa")(strlit "i")precompile_key warm_guard lo tab 20 24 3 18 x3 Xi Base ltac:(left;left;reflexivity)
eq_refl ltac:(lia)Lo88 Gap(proj1 warm_bodies_bytes)ltac:(change(dimword 64)with 18446744073709551616;lia))
with(s:=x3)(t:=x4)(j:=0) as(L4a & Fr4 & T4 & Cm4 & Eff4).
- intros s j w _ I J Gd Nz;cbn[warm_guard eval]in Gd;unfold warm_index in Gd;unfold has_word in I;rewrite I in Gd;cbn[asm.word_cmp ValWord]in Gd;
rewrite small_lt_warm in Gd by lia;destruct(N.ltb_spec j 18);[lia|injection Gd as <-;contradiction].
- intros s j(_ & _ & _ & Ps)I J;exists(base+n2w(j*20))%w.
assert(W:w2n(base+n2w(j*20))%w=w2n base+j*20)by(rewrite frame_slot_offset by lia;reflexivity).
split;[cbn[precompile_key eval extra.OPT_MMAP];unfold warm_index;rewrite Ps,Ptr3;unfold has_word in I;rewrite I;
change(Some(ValWord(base+(n2w j*n2w 20+n2w 0))%w)=Some(ValWord(base+n2w(j*20))%w));rewrite(proj1 WORD_ADD_0),word_mul_n2w;reflexivity|].
split;[lia|apply query_in_segment;[exact aligned_88|exact At|lia|lia]].
- exact Mx3.
- exact L3a.
- lia.
- split;[intros;reflexivity|split;[intros;reflexivity|split;reflexivity]].
- exact T1.
- exact Cm3.
- exact I3.
- exact E4.
- pose proof(mapped_preserved _ _ _ _ E4 Mx3)as Mx4.
pose proof(frozen_warm_gen m h0 bo arr pl rows n bs cells lo tab x3 x4 H0 Im Sp88 Tlo Px3 Mx3 Bx1 Eff4 Mx4
ltac:(destruct T4 as(hq & _ & Hq & _ & Lq & _);exists hq;split;[exact Hq|exact Lq]))as Px4.
destruct Eff4 as(Keep4 & Grow4 & Dom4 & Byte4 & Code4 & Keys4).
destruct Fr4 as(Loc4 & Mem4 & Adr4 & _).
(* i = 0 *)
destruct(path_seq_r _ _ _ _ _ _ _ _ Q4 R4 eq_refl)as(x5 & E5 & R5 & Q5).
destruct(assignment_state _ _ _ _ E5)as(v5 & Ev5 & ->);cbn[eval]in Ev5;injection Ev5 as <-.
set(x5:=set_var(strlit "i")(ValWord(n2w 0))x4)in *.
assert(Mx5:mapped x5)by exact Mx4.
assert(Px5:frozen bo arr pl rows n bs cells m h0 x5)by(apply(frozen_same bo arr pl rows n bs cells m h0 x4 x5);[reflexivity|exact Px4]).
assert(Bx5:be x5=be m)by(unfold x5;cbn[set_var set_locals be];rewrite Byte4;exact Bx1).
(* locals, segment words and domain of x5 against s1 *)
assert(Lc5:forall y,y<>strlit "i" ->FLOOKUP(locals x5)y=FLOOKUP(locals s1)y).
{ intros y Ny;unfold x5;rewrite set_var_key by(intros E;exact(Ny(eq_sym E)));rewrite(Loc4 y Ny);unfold x3;
rewrite set_var_key by(intros E;exact(Ny(eq_sym E)));rewrite Loc1;reflexivity. }
assert(Mc5:forall a,contained_word lo(w2n tab-w2n lo)a ->memory x5 a=memory s1 a).
{ intros a C;unfold x5;cbn[set_var set_locals memory];rewrite(Mem4 a C);unfold x3;cbn[set_var set_locals memory];exact(Keep1 a C). }
assert(Ad5:memaddrs x5=memaddrs s1)by(unfold x5;cbn[set_var set_locals memaddrs];rewrite Adr4;unfold x3;cbn[set_var set_locals memaddrs];exact Dom1).
assert(Lna:FLOOKUP(locals x5)(strlit "nal")=Some(ValWord nalv))by(rewrite Lc5 by discriminate;exact Ln).
assert(L5a:FLOOKUP(locals x5)(strlit "aa")=Some(ValWord tab))by(rewrite Lc5 by discriminate;exact La).
(* address loop *)
destruct(path_seq_r _ _ _ _ _ _ _ _ Q5 R5 eq_refl)as(x6 & E6 & R6 & Q6).
unfold address_loop in E6.
assert(Cm5:linked_companion x5 lo tab 20 3)by(apply(companion_frame x4);[reflexivity|exact Cm4]).
destruct(warm_loop_stateL(strlit "aa")(strlit "i")address_key address_guard lo tab 20 24 3(w2n nalv+1)x5 Xi Base ltac:(left;left;reflexivity)
eq_refl ltac:(lia)Lo88 Gap(proj2 warm_bodies_bytes)ltac:(change(dimword 64)with 18446744073709551616;lia))
with(s:=x5)(t:=x6)(j:=0) as(L6a & Fr6 & T6 & Cm6 & Eff6).
+ intros s j w(Fl & _ & _ & _)I J Gd Nz.
assert(Ns:has_word s(strlit "nal")nalv)by(unfold has_word;rewrite Fl by discriminate;exact Lna).
assert(Ge:eval s address_guard=Some(ValWord(if word_lt(n2w j)(nalv+n2w 1)%w then n2w 1 else n2w 0))).
{ apply eval_cmp_less;[cbn[eval];exact I|exact(increment_eval s(strlit "nal")nalv(n2w 1)Ns)]. }
rewrite Gd in Ge;injection Ge as Ge.
rewrite<-(n2w_w2n nalv)in Ge;rewrite word_add_n2w,small_lt_warm in Ge by lia.
destruct(N.ltb_spec j(w2n nalv+1));[exact H|contradiction].
+ intros s j(Fl & Fm & Fa & _)I J.
destruct(KA s j ltac:(intros y Ny;rewrite(Fl y Ny);exact(Lc5 y Ny))ltac:(intros a C;rewrite(Fm a C);exact(Mc5 a C))
ltac:(rewrite Fa;exact Ad5)I J)as(kv' & Ek & K1 & K2).
exists kv';split;[exact Ek|split;[lia|apply query_in_segment;[exact aligned_88|exact At|lia|lia]]].
+ exact Mx5.
+ exact L5a.
+ lia.
+ split;[intros;reflexivity|split;[intros;reflexivity|split;reflexivity]].
+ exact T4.
+ exact Cm5.
+ apply bind_same.
+ exact E6.
+ pose proof(mapped_preserved _ _ _ _ E6 Mx5)as Mx6.
pose proof(frozen_warm_gen m h0 bo arr pl rows n bs cells lo tab x5 x6 H0 Im Sp88 Tlo Px5 Mx5 Bx5 Eff6 Mx6
ltac:(destruct T6 as(hq & _ & Hq & _ & Lq & _);exists hq;split;[exact Hq|exact Lq]))as Px6.
destruct Eff6 as(Keep6 & Grow6 & Dom6 & Byte6 & Code6 & Keys6).
destruct Fr6 as(Loc6 & Mem6 & Adr6 & _).
destruct(path_seq_r _ _ _ _ _ _ _ _ Q6 R6 eq_refl)as(x7 & E7 & R7 & Q7);apply skip_run in E7;subst x7.
apply(L3 x6 T6 Cm6 Mx6 ltac:(rewrite Byte6;exact Bx5)Px6);[| |exact(eq_trans Adr6 Ad5)|exact Q7|exact R7].
* intros y Ny;rewrite(Loc6 y Ny);exact(Lc5 y Ny).
* intros a C;rewrite(Mem6 a C);exact(Mc5 a C).
Qed.

(* Frame for the companion: heap grown, memory below the old heap pointer B kept. *)
Lemma truncate_row_mono {F}(s:state 64 F)hp hq r:truncate_row s hp r ->w2n hp<=w2n hq ->truncate_row s hq r.
Proof.
intros((Base & Width & Wide & Rep) & Shape)Le;split;[|exact Shape].
split;[exact Base|split;[exact Width|split;[exact Wide|]]].
exact(reusable_contents_frame s s hp hq _ _ _(table_lanes r)_ Rep Le Width eq_refl eq_refl eq_refl(fun _ _ _ _ _=>eq_refl)).
Qed.
Lemma companion_grow {F}(s t:state 64 F)lo tab size lanes(hs B ht:word 64):
linked_companion s lo tab size lanes ->heap_ptr_at s hs ->w2n hs<=w2n B ->heap_ptr_at t ht ->w2n hs<=w2n ht ->
memaddrs t=memaddrs s ->be t=be s ->(forall c:word 64,88<=w2n c ->w2n c+8<=w2n B ->memory t c=memory s c) ->
linked_companion t lo tab size lanes.
Proof.
intros(hp & r & H & A & Bt & L & T & Ap)Hs HB Ht Le Dom Byte Keep.
assert(E:hp=hs)by(unfold heap_ptr_at in H,Hs;rewrite H in Hs;injection Hs as ->;reflexivity);subst hp.
exists ht,r;split;[exact Ht|split;[exact A|split;[exact Bt|split;[exact L|split;[|exact Ap]]]]].
apply(truncate_row_mono t hs ht r);[|exact Le].
apply(truncate_row_segments s t hs r T Dom Byte).
intros b len cell Seg(C1 & C2).
destruct T as((Base & _ & Wide & Rep) & _).
destruct(reusable_table_contents_segments s hs _ _ _ _ Rep Base Wide b len Seg)as(B88 & _ & Hi).
apply Keep;lia.
Qed.

(* The level-3 walk: ak table companion seeded empty and carried through the key loop; aa companion framed below the ak table. *)
Theorem level3_table_keysL {F}(m:state 64 F)h0 bo arr pl rows n bs cells s3 tab site(root:prog 64)(st0:state 64 F){result:Prop}:
mapped m ->heap_ptr_at m h0 ->w2n h0<=w2n heap_limit ->transaction_request_invariant bo arr pl rows n bs cells m ->(exists c,cells c) ->
(forall c a,cells c ->catalog_read_word m h0 bs pl rows n bo arr c a ->w2n sponge_frontier<=w2n a) ->w2n h0<=w2n tab ->
table_state s3 lo tab 20 24 ->linked_companion s3 lo tab 20 3 ->mapped s3 ->be s3=be m ->frozen bo arr pl rows n bs cells m h0 s3 ->
(exists akv nk,FLOOKUP(locals s3)(strlit "al_keys")=Some(ValWord akv) /\FLOOKUP(locals s3)(strlit "nkeys")=Some(ValWord nk) /\
w2n nk<9223372036854775808 /\88<=w2n akv /\w2n akv+52*w2n nk<=w2n tab) ->
(forall s5 tab_ak,linked_companion s5 lo tab 20 3 ->linked_companion s5(n2w 88)tab_ak 52 7 ->table_state s5(n2w 88)tab_ak 52 56 ->table_state_in s5 lo tab 20 24 tab_ak ->w2n tab+88<=w2n tab_ak ->aligned 3 tab_ak=true ->
(exists hp,heap_ptr_at s5 hp /\aligned 3 hp=true /\w2n tab_ak+88<=w2n hp<=w2n heap_limit) ->
mapped s5 ->be s5=be m ->frozen bo arr pl rows n bs cells m h0 s5 ->
FLOOKUP(locals s5)(strlit "ak")=Some(ValWord tab_ak) ->
(forall y,y<>strlit "i" ->y<>strlit "ak" ->FLOOKUP(locals s5)y=FLOOKUP(locals s3)y) ->
(forall c,88<=w2n c ->w2n c+8<=w2n tab_ak ->memory s5 c=memory s3 c) ->memaddrs s5=memaddrs s3 ->
reached root st0 empty_node s5 ->caller_path process_message_binding invoke_message site empty_node s5 ->result) ->
reached root st0 ak_node s3 ->caller_path process_message_binding invoke_message site ak_node s3 ->result.
Proof.
intros Mm H0 Lh Im Cells Sp Tlo T3 CmA3 M3 B3 P3(akv & nk & Lak & Lnk & Nb & A88 & Aend)L4 Q R.
pose proof(frontier_gap m h0 bo arr pl rows n bs cells H0 Lh Im Cells Sp)as G80.
assert(Base:sourceBase<=w2n tab)by(change(w2n sponge_frontier)with 2701132496 in G80;unfold sourceBase;lia).
pose proof T3 as(hk & a3 & Hk & Alk & Limk & Ct3 & _).
pose proof(table_contents_segments s3 hk tab 20 24 a3 Ct3 Base ltac:(lia)tab 88 ltac:(left;split;reflexivity))as(_ & _ & Tk).
assert(Basek:sourceBase<=w2n hk)by lia.
pose proof(state_in_of s3 lo tab 20 24 hk T3 Base ltac:(lia)Hk)as Ti3.
pose proof(frozen_core_at bo arr pl rows n bs cells m h0 s3 M3 B3 P3)as Cs.
rewrite ak_node_shape in R,Q.
inversion R as[Mk|? ? ? ? ? ? Mk|? ? ? ? Mk|k sh f args q s pc ls rt v mid Mk Enter Ev S1 S2 Path];subst;
try(vm_compute in Mk;discriminate Mk).
assert(Fn:FLOOKUP guest_table(strlit "htab_new")=Some([(strlit "key_len",One);(strlit "cap",One)],(function_body guestFn_htab_new,One)))
by(vm_compute;reflexivity).
pose proof Enter as(vs & Args & Look & _);cbn[constructor_operands extra.OPT_MMAP eval]in Args;injection Args as <-.
pose proof Look as Look';unfold lookup_code in Look';rewrite(proj1 M3),Fn in Look';destruct(_ && _)%bool in Look';[injection Look' as Body Loc Shape;subst|discriminate Look'].
lazymatch type of Ev with evaluate(_,?ent)=_=>
destruct(returned_record_constructor ent mid hk 52 56 8 _ M3 Hk Basek Limk Alk ltac:(vm_compute;reflexivity)
ltac:(unfold has_word;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity)
ltac:(unfold has_word;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity)Ev)as(-> & stop & Created) end.
assert(Af:allocator_site(strlit "htab_new")=true)by(vm_compute;reflexivity).
destruct(allocator_effect s3 mid _ _ _ _ _ _ hk Af M3 Enter Ev Hk Limk)as(Grow & Low & Keys).
destruct(evaluate_invariants _ _ _ _ Ev)as(Dom & _ & Byte & _).
pose proof(mapped_preserved _ _ _ _ Ev(M3:mapped(set_locals _(dec_clock s3))))as Mmid.
assert(Pmid:frozen bo arr pl rows n bs cells m h0 mid).
{ apply frozen_of_core;apply(frozen_step bo arr pl rows n bs cells m h0 Im H0 s3 mid hk Cs Hk);[exact Mmid|rewrite Byte;exact B3|exact Grow|exact Low|exact Keys]. }
pose proof Created as(Hs & Als & (Rg1 & Rg2) & _).
assert(Timid:table_state_in mid lo tab 20 24 hk).
{ apply(state_in_frame s3 mid lo tab 20 24 3 hk Ti3 Base ltac:(lia)ltac:(left;left;reflexivity)eq_refl Dom Byte).
- intros hs Hs';unfold heap_ptr_at in Hs',Hk;rewrite Hk in Hs';injection Hs' as <-;exists stop;split;[exact Hs|split;[exact Als|lia]].
- intros c _ C;exact(Low c C). }
assert(Qc:reached root st0 ak_cont(set_var(strlit "ak")(ValWord hk)(set_locals(locals s3)mid)))
by(eapply reached_child;[exact Q|eapply continuation_run;eassumption]).
set(s4:=set_var(strlit "ak")(ValWord hk)(set_locals(locals s3)mid))in *.
rewrite ak_cont_shape in Path,Qc.
(* i = 0 *)
destruct(path_seq_r _ _ _ _ _ _ _ _ Qc Path eq_refl)as(x5 & E5 & R5 & Q5).
destruct(assignment_state _ _ _ _ E5)as(v5 & Ev5 & ->);cbn[eval]in Ev5;injection Ev5 as <-.
set(x5:=set_var(strlit "i")(ValWord(n2w 0))s4)in *.
assert(Mx5:mapped x5)by exact Mmid.
assert(Bx5:be x5=be m)by(unfold x5,s4;cbn[set_var set_locals be];rewrite Byte;exact B3).
assert(Px5:frozen bo arr pl rows n bs cells m h0 x5)by(apply(frozen_same bo arr pl rows n bs cells m h0 mid x5);[reflexivity|exact Pmid]).
assert(Lk5:FLOOKUP(locals x5)(strlit "ak")=Some(ValWord hk)).
{ unfold x5;rewrite set_var_key by discriminate;unfold s4;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;
destruct(decide _)as[_|N0];[reflexivity|contradiction N0;reflexivity]. }
assert(Lc5:forall y,y<>strlit "i" ->y<>strlit "ak" ->FLOOKUP(locals x5)y=FLOOKUP(locals s3)y).
{ intros y Ni Na;unfold x5;rewrite set_var_key by(intros E;exact(Ni(eq_sym E)));unfold s4;
rewrite set_var_key by(intros E;exact(Na(eq_sym E)));reflexivity. }
assert(Ti5:table_state_in x5 lo tab 20 24 hk)by exact Timid.
assert(Ck5:created_table x5 hk stop 52 56)by exact Created.
assert(Lakx:FLOOKUP(locals x5)(strlit "al_keys")=Some(ValWord akv))by(rewrite Lc5 by discriminate;exact Lak).
assert(Lnkx:FLOOKUP(locals x5)(strlit "nkeys")=Some(ValWord nk))by(rewrite Lc5 by discriminate;exact Lnk).
assert(W88:w2n(n2w 88:word 64)=88)by reflexivity.
(* key loop *)
destruct(path_seq_r _ _ _ _ _ _ _ _ Q5 R5 eq_refl)as(x6 & E6 & R6 & Q6).
unfold key_loop in E6.
destruct(warm_loop_stateL(strlit "ak")(strlit "i")key_entry key_guard(n2w 88)hk 52 56 7(w2n nk)x5 ltac:(discriminate)Basek
ltac:(left;right;left;reflexivity)eq_refl ltac:(lia)ltac:(rewrite W88;lia)ltac:(rewrite W88;lia)key_body_bytes
ltac:(change(dimword 64)with 18446744073709551616;lia))
with(s:=x5)(t:=x6)(j:=0)as(Lk6 & Fr6 & T6 & CmK6 & Eff6).
- intros s j w(Fl & _ & _ & _)I J Gd Nz.
assert(Ns:eval s(Var Local(strlit "nkeys"))=Some(ValWord nk))by(cbn[eval];rewrite Fl by discriminate;exact Lnkx).
pose proof(eval_cmp_less s(Var Local(strlit "i"))(Var Local(strlit "nkeys"))(n2w j)nk I Ns)as Ge.
change(eval s key_guard=Some(ValWord(if word_lt(n2w j)nk then n2w 1 else n2w 0)))in Ge.
rewrite Gd in Ge;injection Ge as Ge.
rewrite<-(n2w_w2n nk)in Ge;rewrite small_lt_warm in Ge by lia.
destruct(N.ltb_spec j(w2n nk));[exact H|contradiction].
- intros s j(Fl & _ & _ & _)I J;exists(akv+n2w(j*52))%w.
assert(As:FLOOKUP(locals s)(strlit "al_keys")=Some(ValWord akv))by(rewrite Fl by discriminate;exact Lakx).
assert(W:w2n(akv+n2w(j*52))%w=w2n akv+j*52)by(rewrite frame_slot_offset by(pose proof(w2n_lt tab);lia);reflexivity).
split;[cbn[key_entry eval extra.OPT_MMAP];rewrite As;unfold has_word in I;rewrite I;
change(Some(ValWord(akv+(n2w j*n2w 52+n2w 0))%w)=Some(ValWord(akv+n2w(j*52))%w));rewrite(proj1 WORD_ADD_0),word_mul_n2w;reflexivity|].
split;[pose proof(w2n_lt tab);lia|apply query_in_segment;[exact aligned_88|exact Alk|rewrite W88;lia|lia]].
- exact Mx5.
- exact Lk5.
- lia.
- split;[intros;reflexivity|split;[intros;reflexivity|split;reflexivity]].
- exact(created_state x5(n2w 88)hk stop 52 56 Ck5 ltac:(rewrite W88;lia)).
- apply(companion_of_empty x5(n2w 88)hk 52 7 Basek ltac:(left;right;left;reflexivity)ltac:(lia)(created_state x5(n2w 88)hk stop 52 56 Ck5 ltac:(rewrite W88;lia))).
destruct Ck5 as(_ & _ & _ & ks & ns & od & hf & _ & _ & Rt & _);exact Rt.
- apply bind_same.
- exact E6.
- pose proof(mapped_preserved _ _ _ _ E6 Mx5)as Mx6.
pose proof T6 as(h6 & a6 & H6 & Al6 & Lim6 & Ct6 & _).
pose proof(table_contents_segments x6 h6 hk 52 56 a6 Ct6 Basek ltac:(lia)hk 88 ltac:(left;split;reflexivity))as(_ & _ & Hk6).
assert(Sp88:forall c a,cells c ->catalog_read_word m h0 bs pl rows n bo arr c a ->w2n(n2w 88:word 64)<=w2n a)
by(intros c a Hc Rd;rewrite W88;pose proof(Sp c a Hc Rd);change(w2n sponge_frontier)with 2701132496 in *;lia).
pose proof(frozen_warm_gen m h0 bo arr pl rows n bs cells(n2w 88)hk x5 x6 H0 Im Sp88 ltac:(lia)Px5 Mx5 Bx5 Eff6 Mx6
ltac:(exists h6;split;[exact H6|exact Lim6]))as Px6.
destruct Eff6 as(Keep6 & (g5 & g6 & G5 & G6 & Gle) & Dom6 & Byte6 & Code6 & Keys6).
destruct Fr6 as(Loc6 & Mem6 & Adr6 & _).
assert(Ti6:table_state_in x6 lo tab 20 24 hk).
{ apply(state_in_frame x5 x6 lo tab 20 24 3 hk Ti5 Base ltac:(lia)ltac:(left;left;reflexivity)eq_refl Dom6 Byte6).
- intros hs Hs';unfold heap_ptr_at in Hs',G5,G6,H6;rewrite G5 in Hs';injection Hs' as <-;rewrite G6 in H6;injection H6 as <-.
exists g6;split;[exact G6|split;[exact Al6|lia]].
- intros c C1 C2;apply Keep6;unfold contained_word;rewrite W88;lia. }
destruct(path_seq_r _ _ _ _ _ _ _ _ Q6 R6 eq_refl)as(x7 & E7 & R7 & Q7);apply skip_run in E7;subst x7.
assert(MemA:forall c,88<=w2n c ->w2n c+8<=w2n hk ->memory x6 c=memory s3 c).
{ intros c C1 C2;rewrite(Mem6 c ltac:(unfold contained_word;rewrite W88;lia));unfold x5,s4;cbn[set_var set_locals memory];exact(Low c C2). }
assert(CmA6:linked_companion x6 lo tab 20 3).
{ apply(companion_grow s3 x6 lo tab 20 3 hk hk h6 CmA3 Hk(N.le_refl _)H6 ltac:(lia));
[rewrite Adr6;unfold x5,s4;cbn[set_var set_locals memaddrs];exact Dom|rewrite Byte6;unfold x5,s4;cbn[set_var set_locals be];exact Byte|exact MemA]. }
apply(L4 x6 hk CmA6 CmK6 T6 Ti6 ltac:(lia)Alk ltac:(exists h6;split;[exact H6|split;[exact Al6|lia]])Mx6 ltac:(rewrite Byte6;exact Bx5)Px6 Lk6);
[| |rewrite Adr6;unfold x5,s4;cbn[set_var set_locals memaddrs];exact Dom|exact Q7|exact R7].
+ intros y Ni Na;rewrite(Loc6 y Ni);exact(Lc5 y Ni Na).
+ intros c C1 C2;rewrite(Mem6 c ltac:(unfold contained_word;rewrite W88;lia));unfold x5,s4;cbn[set_var set_locals memory];exact(Low c C2).
Qed.

(* Frame for a companion above 88: segments of the row start at or above tab, so only memory in [tab,hs) matters. *)
Lemma companion_keep_above {F}(s t:state 64 F)tab size lanes(hs ht:word 64):
linked_companion s(n2w 88)tab size lanes ->heap_ptr_at s hs ->heap_ptr_at t ht ->w2n hs<=w2n ht ->memaddrs t=memaddrs s ->be t=be s ->
(forall c:word 64,w2n tab<=w2n c ->w2n c+8<=w2n hs ->memory t c=memory s c) ->linked_companion t(n2w 88)tab size lanes.
Proof.
intros(hp & r & H & A & Bt & L & T & Ap)Hs Ht Le Dom Byte Keep.
assert(E:hp=hs)by(unfold heap_ptr_at in H,Hs;rewrite H in Hs;injection Hs as ->;reflexivity);subst hp.
exists ht,r;split;[exact Ht|split;[exact A|split;[exact Bt|split;[exact L|split;[|exact Ap]]]]].
apply(truncate_row_mono t hs ht r);[|exact Le].
apply(truncate_row_segments s t hs r T Dom Byte).
intros b len cell Seg(C1 & C2).
pose proof T as((Base & _ & Wide & Rep) & _).
destruct(reusable_table_contents_segments s hs _ _ _ _ Rep Base Wide b len Seg)as(B88 & L24 & Hi).
pose proof(Ap(n2w 88)(w2n tab-w2n(n2w 88:word 64))b len(conj eq_refl eq_refl)Seg)as Sa.
unfold segment_apart in Sa;change(w2n(n2w 88:word 64))with 88 in Sa.
pose proof Base as Bs;rewrite A in Bs;change(2701131776<=w2n tab)in Bs.
apply Keep;lia.
Qed.

(* One htab_set on a truncatable row apart from an owned family: the row stays truncatable and apart, owned memory kept. *)
Lemma insert_call_linked {F}(u t:state 64 F)x key tab kv hp r(owns:word 64->N->Prop):
mapped u ->evaluate(panLang.Call(Some(None,None))(strlit "htab_set")[Var Local x;key;panLang.Const(n2w 1)],u)=(None,t) ->
FLOOKUP(locals u)x=Some(ValWord tab) ->eval u key=Some(ValWord kv) ->
heap_ptr_at u hp ->aligned 3 hp=true ->w2n hp<=w2n heap_limit ->truncate_row u hp r ->table_address r=tab ->apart_from owns r ->
(forall b n,owns b n ->88<=w2n b /\24<=n /\w2n b+n<=w2n hp) ->
(forall cell,query_words kv(table_bytes r)cell ->exists b n,owns b n /\contained_word b n cell) ->w2n kv+table_bytes r<=dimword 64 ->
exists stop new,heap_ptr_at t stop /\w2n hp<=w2n stop /\truncate_row t stop(replace_arrays r new) /\apart_from owns(replace_arrays r new) /\
forall b n a,owns b n ->contained_word b n a ->memory t a=memory u a.
Proof.
intros Mu Run Lx Ek H Al Lim Tr At Ap Owns Cover Fit.
destruct(ordinary_call_exit _ _ _ _ _ Run Logic.I)as(vs & p & ls & rt & v & z & Args & L & Body & _ & ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite Lx,Ek in Args;injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "htab_set")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(function_body guestFn_htab_set,One)))
by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Mu),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Body with evaluate(_,?en)=_=>set(e:=en)in Body end.
assert(Me:mapped e)by exact Mu.
assert(Ht:has_word e(strlit "t")(table_address r))by(rewrite At;unfold has_word,e;cbn[set_locals locals list.ZIP list.MAP List.map fst];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(Hk:has_word e(strlit "key")kv)by(unfold has_word,e;cbn[set_locals locals list.ZIP list.MAP List.map fst];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(Hv:has_word e(strlit "value")(n2w 1))by(unfold has_word,e;cbn[set_locals locals list.ZIP list.MAP List.map fst];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(Te:truncate_row e hp r)by(apply(truncate_row_frame u e hp r);[reflexivity|exact Tr]).
assert(He:heap_ptr_at e hp)by exact H.
assert(G:reusable_instance_group e hp owns[r]).
{ split;[intros r0[<-|[]];exact(conj(proj1 Te)Ap)|intros r0 q[<-|[]][<-|[]]N;contradiction]. }
assert(Cv:forall cell,query_words kv(table_bytes r)cell ->exists b n,other_segments owns[]b n /\contained_word b n cell).
{ intros cell Q;destruct(Cover cell Q)as(b & n & O & C);exists b,n;split;[left;exact O|exact C]. }
destruct(insert_linked_row_with_reusable_peers e z hp owns r[]kv(n2w 1)v Te G(fun q I=>match I with end)Owns Cv Fit He Al Lim Me Ht Hk Hv Body)
as(stop & new & Hz & Alz & Span & _ & Tz & Gz & Keep).
exists stop,new;split;[exact Hz|split;[exact(proj1 Span)|split;[apply(truncate_row_frame z _ stop _);[reflexivity|exact Tz]|split]]].
- exact(proj2(proj1 Gz _(or_introl eq_refl))).
- intros b n a O C;exact(Keep b n a(or_introl O)C).
Qed.

(* The level-4 walk with both message access rows linked at the warming site. *)
Theorem level4_reached_tablesL {F}(m:state 64 F)h0 bo arr pl rows n bs cells s5 tab tab_ak site mv:
heap_ptr_at m h0 ->w2n h0<=w2n heap_limit ->transaction_request_invariant bo arr pl rows n bs cells m ->(exists c,cells c) ->
(forall c a,cells c ->catalog_read_word m h0 bs pl rows n bo arr c a ->w2n sponge_frontier<=w2n a) ->
w2n h0<=w2n tab ->aligned 3 tab=true ->aligned 3 tab_ak=true ->
table_state_in s5(n2w 88)tab 20 24 tab_ak ->w2n tab+88<=w2n tab_ak ->linked_companion s5(n2w 88)tab 20 3 ->linked_companion s5(n2w 88)tab_ak 52 7 ->
(exists hp,heap_ptr_at s5 hp /\aligned 3 hp=true /\w2n tab_ak+88<=w2n hp<=w2n heap_limit) ->
mapped s5 ->be s5=be m ->frozen bo arr pl rows n bs cells m h0 s5 ->
FLOOKUP(locals s5)(strlit "aa")=Some(ValWord tab) ->FLOOKUP(locals s5)(strlit "ak")=Some(ValWord tab_ak) ->
FLOOKUP(locals s5)(strlit "m")=Some(ValWord mv) ->w2n h0<=w2n mv ->w2n mv+176<=w2n tab ->
(exists r,(forall u:state 64 F,FLOOKUP(locals u)(strlit "tx")=FLOOKUP(locals s5)(strlit "tx") ->memaddrs u=memaddrs s5 ->memory u=memory s5 ->
eval u(tx_load 152)=Some(ValWord r)) /\(r<>n2w 0 ->88<=w2n r /\w2n r+20<=w2n tab)) ->
(forall u,reached empty_node s5 creation_branch u ->memory u=memory s5 ->
FLOOKUP(locals u)(strlit "sender")=FLOOKUP(locals s5)(strlit "sender") ->creation_call_at m h0 bo arr pl rows n bs cells u (clock site)) ->
(exists st pad,keccak_scratch_layout s5 st pad sponge_frontier) ->
caller_path process_message_binding invoke_message site empty_node s5 ->(table_state s5(n2w 88)tab_ak 52 56 ->
(warm_link_at site mv 152 /\warm_link_at site mv 160) /\has_word site(strlit "m")mv /\(warmed_message_tables site mv h0 tab /\(eval s5(tx_load 152)=Some(ValWord(n2w 0)) ->created_warm_key_range site mv h0)) /\(forall field,(field<=24 \/ field=40 \/ field=48) ->gas_cell site mv field=gas_cell s5 mv field) /\(forall recipient,eval s5(tx_load 152)=Some(ValWord recipient) ->recipient<>n2w 0 ->gas_cell site mv 32=panSem.Word recipient)) /\frozen bo arr pl rows n bs cells m h0 site /\
forall x,w2n sponge_frontier<=w2n x ->w2n x+8<=w2n h0 ->
(forall u,reached empty_node s5 creation_branch u ->memory u=memory s5 ->
FLOOKUP(locals u)(strlit "sender")=FLOOKUP(locals s5)(strlit "sender") ->creation_lookup_word u (clock site) x) ->memory site x=memory s5 x.
Proof.
intros H0 Lh Im Cells Sp Tlo At Atk Ti5 Gk CmA5 CmK5(hp5 & Hp5 & Al5 & Lo5 & Hi5)M5 B5 P5 La5 Lk5 Lm5 Hm Mt(r & Er & Rr)GA(st & pad & Lay5)R.
pose proof(frontier_gap m h0 bo arr pl rows n bs cells H0 Lh Im Cells Sp)as G80.
assert(Fh:w2n sponge_frontier<=w2n h0)by lia.
assert(Base:sourceBase<=w2n tab)by(change(w2n sponge_frontier)with 2701132496 in G80;unfold sourceBase;lia).
assert(W88:w2n(n2w 88:word 64)=88)by reflexivity.
pose proof(w2n_lt tab)as Tt.
rewrite empty_node_shape in R.
inversion R as[Mk|? ? ? ? ? ? Mk|? ? ? ? Mk|k sh f args q s pc ls rt v mid Mk Enter Ev S1 S2 Path];subst;
try(vm_compute in Mk;discriminate Mk).
destruct(alloc_call_frame s5 mid _ _ _ _ _(proj1 M5)Enter Ev)as(p & nb & Hp & Av & -> & Mm6 & Dm6 & Bm6 & Cm6 & Gm6 & Hn6 & Room6 & Lim6).
cbn[extra.OPT_MMAP eval]in Av;injection Av as Enb;subst nb.
unfold heap_ptr_at in Hp,Hp5;rewrite Hp5 in Hp;injection Hp as <-.
set(s6:=set_var(strlit "empty")(ValWord hp5)(set_locals(locals s5)mid))in *.
set(H6:=heap_next hp5(n2w 8))in *.
assert(M6:mapped s6)by(split;[exact(eq_trans Cm6(proj1 M5))|exact(eq_trans Dm6(proj2 M5))]).
assert(B6:be s6=be m)by(unfold s6;cbn[set_var set_locals be];rewrite Bm6;exact B5).
assert(Hs6:heap_ptr_at s6 H6)by exact Hn6.
assert(Room:w2n hp5+8<=w2n H6)by(pose proof(Room6 Hi5);change(w2n(n2w 8:word 64))with 8 in *;lia).
assert(Mem6:memory s6=memory s5)by exact Mm6.
assert(D6:memaddrs s6=memaddrs s5)by exact Dm6.
assert(Lc6:forall y,y<>strlit "empty" ->FLOOKUP(locals s6)y=FLOOKUP(locals s5)y)
by(intros y Ny;unfold s6;rewrite set_var_key by(intros E;exact(Ny(eq_sym E)));reflexivity).
assert(P6:frozen bo arr pl rows n bs cells m h0 s6).
{ pose proof(frozen_core_at bo arr pl rows n bs cells m h0 s5 M5 B5 P5)as C5.
apply frozen_of_core;apply(frozen_step bo arr pl rows n bs cells m h0 Im H0 s5 s6 hp5 C5 Hp5 M6 B6).
- exists H6;split;[exact Hs6|pose proof C5 as(_ & _ & (q & Q & Ql & _) & _);unfold heap_ptr_at in Q;rewrite Hp5 in Q;injection Q as <-;split;[lia|exact Lim6]].
- intros a _;rewrite Mem6;reflexivity.
- intros k In;exact(Gm6 k(catalog_not_heap k In)). }
assert(Ti6:table_state_in s6(n2w 88)tab 20 24 tab_ak).
{ apply(state_in_frame_above s5 s6 tab 20 24 3 tab_ak Ti5 Base ltac:(lia)ltac:(left;left;reflexivity)eq_refl D6 ltac:(rewrite B6;exact(eq_sym B5))).
- intros hs Hs';unfold heap_ptr_at in Hs';rewrite Hp5 in Hs';injection Hs' as <-;exists H6;split;[exact Hs6|split;[exact(aligned_heap_next _ _)|lia]].
- intros c _ _;rewrite Mem6;reflexivity. }
assert(La6:FLOOKUP(locals s6)(strlit "aa")=Some(ValWord tab))by(rewrite Lc6 by discriminate;exact La5).
assert(Lk6:FLOOKUP(locals s6)(strlit "ak")=Some(ValWord tab_ak))by(rewrite Lc6 by discriminate;exact Lk5).
assert(Lm6:FLOOKUP(locals s6)(strlit "m")=Some(ValWord mv))by(rewrite Lc6 by discriminate;exact Lm5).
assert(Le6:FLOOKUP(locals s6)(strlit "empty")=Some(ValWord hp5))
by(unfold s6;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|N0];[reflexivity|contradiction N0;reflexivity]).
assert(Er6:eval s6(tx_load 152)=Some(ValWord r))by(apply Er;[rewrite Lc6 by discriminate;reflexivity|exact D6|exact Mem6]).
assert(Lay6:keccak_scratch_layout s6 st pad sponge_frontier).
{ destruct Lay5 as(Ks & Kp & Rest);split;[|split;[|exact Rest]].
- change(FLOOKUP(globals mid)(strlit "keccak_st")=Some(ValWord st));rewrite(Gm6(strlit "keccak_st")ltac:(discriminate));exact Ks.
- change(FLOOKUP(globals mid)(strlit "keccak_pad")=Some(ValWord pad));rewrite(Gm6(strlit "keccak_pad")ltac:(discriminate));exact Kp. }
rewrite empty_cont_shape in Path.
(* the If *)
destruct(path_seq _ _ _ _ _ _ Path eq_refl)as(s7 & E7 & R7).
rewrite if_piece_shape in E7;rewrite evaluate_eqn in E7;cbn[evaluate_body]in E7.
assert(Gd:eval s6 recipient_guard=Some(ValWord(if bool_decide(r=n2w 0)then n2w 1 else n2w 0)))
by exact(eval_cmp_eq s6(tx_load 152)(panLang.Const(n2w 0))r(n2w 0)Er6 eq_refl).
rewrite Gd in E7.
assert(Post:(r=n2w 0 ->gas_cell s7 mv 104=panSem.Word(n2w 0)) /\(forall field,(field<=24 \/ field=40 \/ field=48) ->gas_cell s7 mv field=gas_cell s6 mv field) /\(forall x,w2n sponge_frontier<=w2n x ->w2n x+8<=w2n h0 ->
(forall u,reached empty_node s5 creation_branch u ->memory u=memory s5 ->
FLOOKUP(locals u)(strlit "sender")=FLOOKUP(locals s5)(strlit "sender") ->creation_lookup_word u (clock site) x) ->memory s7 x=memory s6 x) /\frozen bo arr pl rows n bs cells m h0 s7 /\mapped s7 /\be s7=be m /\
FLOOKUP(locals s7)(strlit "aa")=Some(ValWord tab) /\FLOOKUP(locals s7)(strlit "ak")=Some(ValWord tab_ak) /\
FLOOKUP(locals s7)(strlit "m")=Some(ValWord mv) /\memaddrs s7=memaddrs s6 /\
(forall c:word 64,w2n tab<=w2n c ->w2n c+8<=w2n H6 ->memory s7 c=memory s6 c) /\
exists H7 kv,heap_ptr_at s7 H7 /\aligned 3 H7=true /\w2n H6<=w2n H7<=w2n heap_limit /\
memory s7(mv+n2w 32)%w=panSem.Word kv /\pred_set.IN(mv+n2w 32)%w(memaddrs s6) /\
(r=n2w 0 ->aligned 3 kv=true /\w2n H6<=w2n kv /\w2n kv+24<=w2n H7) /\(r<>n2w 0 ->kv=r) /\((88<=w2n kv /\w2n kv+20<=w2n tab) \/(w2n tab_ak<=w2n kv /\w2n kv+20<=w2n H7))).
{ destruct(bool_decide(r=n2w 0))eqn:Rz;cbn[negb]in E7.
- apply bool_decide_spec in Rz;subst r.
change(evaluate(creation_branch,s6)=(None,s7))in E7.
assert(A6:reached empty_node s5 empty_cont s6).
{ rewrite empty_node_shape;unfold s6;eapply reached_child;[apply reached_root|eapply continuation_run;eassumption]. }
assert(Qif:reached empty_node s5 if_piece s6)by(eapply reached_child;[exact A6|rewrite empty_cont_shape;apply seq_left_run]).
assert(Qc:reached empty_node s5 creation_branch s6).
{ eapply reached_child;[exact Qif|rewrite if_piece_shape;exact(branch_run _ _ _ _ _ Gd)]. }
pose proof(path_clock_bound _ _ _ _ (cut_path_reaches _ _ _ _ _ R7))as T7.
destruct(creation_branch_words m s6 s7 h0 bo arr pl rows n bs cells mv tab hp5 H6 st pad (clock site) H0 Im Sp (GA s6 Qc Mem6 (Lc6 (strlit "sender") ltac:(discriminate))) T7 M6 B6 P6 Lm6 Le6 Hm Mt Fh
Hs6 ltac:(exact(aligned_heap_next _ _))Lim6 Lay6 E7)as(Code7 & Field7 & W7 & P7 & M7 & B7 & Lc7 & D7 & K7 & (H7 & ctv & Hh7 & Ah7 & Act & Lc & Rc & Li7 & Mw) & Dw).
split;[intros;exact Code7|].
split;[intros field Small;apply Field7;lia|].
split;[intros x A Z GAword;exact(W7 x A Z (GAword s6 Qc Mem6 (Lc6 (strlit "sender") ltac:(discriminate))))|].
split;[exact P7|split;[exact M7|split;[exact B7|split;[rewrite Lc7 by discriminate;exact La6|split;[rewrite Lc7 by discriminate;exact Lk6|]]]]].
split;[rewrite Lc7 by discriminate;exact Lm6|split;[exact D7|split;[intros c C1 C2;apply K7;lia|]]].
exists H7,ctv;split;[exact Hh7|split;[exact Ah7|split;[lia|split;[exact Mw|split;[exact Dw|split;[intros _;split;[exact Act|lia]|split;[congruence|right;lia]]]]]]].
- assert(Rnz:r<>n2w 0)by(intros E;subst r;rewrite(proj2(bool_decide_spec _)eq_refl)in Rz;discriminate Rz).
change(evaluate(call_branch,s6)=(None,s7))in E7.
destruct(call_branch_run m s6 s7 h0 bo arr pl rows n bs cells mv tab r hp5 H0 Im M6 B6 P6 Lm6 Le6 Hm Mt Er6 E7)
as(Field7 & W7 & P7 & M7 & B7 & L7 & G7 & D7 & K7 & Mw & Dw).
split;[contradiction|].
split;[exact Field7|].
split;[intros x A Z _;apply W7;lia|].
split;[exact P7|split;[exact M7|split;[exact B7|split;[rewrite L7;exact La6|split;[rewrite L7;exact Lk6|]]]]].
split;[rewrite L7;exact Lm6|split;[exact D7|split;[intros c C1 _;exact(K7 c C1)|]]].
exists H6,r;split;[unfold heap_ptr_at;rewrite G7;exact Hs6|split;[exact(aligned_heap_next _ _)|split;[lia|split;[exact Mw|split;[exact Dw|split;[contradiction|split;[auto|left;exact(Rr Rnz)]]]]]]]. }
destruct Post as(Code7 & Field7 & W7 & P7 & M7 & B7 & La7 & Lk7 & Lm7 & D7 & K7 & H7 & kv & Hh7 & Ah7 & (Lo7 & Hi7) & Mw7 & Dw & IfCreate & IfCall & Cov).
assert(Ti7:table_state_in s7(n2w 88)tab 20 24 tab_ak).
{ apply(state_in_frame_above s6 s7 tab 20 24 3 tab_ak Ti6 Base ltac:(lia)ltac:(left;left;reflexivity)eq_refl D7 ltac:(rewrite B7;exact(eq_sym B6))).
- intros hs Hs';unfold heap_ptr_at in Hs',Hs6;rewrite Hs6 in Hs';injection Hs' as <-;exists H7;split;[exact Hh7|split;[exact Ah7|lia]].
- intros c Lo Hi;apply K7;lia. }
(* Skip; st m+136 *)
destruct(path_seq _ _ _ _ _ _ R7 eq_refl)as(x7 & E8 & R8);apply skip_run in E8;subst x7.
destruct(path_seq _ _ _ _ _ _ R8 eq_refl)as(s8 & E9 & R9).
destruct(m_store_frame s7 s8 136(panLang.Const(n2w 1))mv E9 Lm7 ltac:(intros v E;cbn[eval]in E;injection E as <-;eauto))
as(w136 & _ & K8 & _ & _ & L8 & G8 & D8 & B8 & C8).
assert(Ne136:forall c:word 64,(w2n c<w2n mv \/w2n mv+144<=w2n c \/(w2n mv<=w2n c /\w2n c+8<=w2n mv+136)) ->c<>(mv+n2w 136)%w)
by(intros c Oc E;subst c;rewrite off_word in Oc by lia;lia).
assert(M8:mapped s8)by(split;[rewrite C8;exact(proj1 M7)|rewrite D8;exact(proj2 M7)]).
assert(B8':be s8=be m)by(rewrite B8;exact B7).
assert(P8:frozen bo arr pl rows n bs cells m h0 s8).
{ pose proof(frozen_core_at bo arr pl rows n bs cells m h0 s7 M7 B7 P7)as C7.
apply frozen_of_core;apply(frozen_step_low bo arr pl rows n bs cells m h0 Im H0 s7 s8 C7 M8 B8' G8);intros a A;apply K8,Ne136;left;lia. }
assert(Ti8:table_state_in s8(n2w 88)tab 20 24 tab_ak).
{ apply(state_in_frame_above s7 s8 tab 20 24 3 tab_ak Ti7 Base ltac:(lia)ltac:(left;left;reflexivity)eq_refl D8 ltac:(rewrite B8;reflexivity)).
- intros hs Hs';exists hs;split;[unfold heap_ptr_at in *;rewrite G8;exact Hs'|unfold heap_ptr_at in Hs',Hh7;rewrite Hh7 in Hs';injection Hs' as <-;split;[exact Ah7|lia]].
- intros c C1 _;apply K8,Ne136;right;left;lia. }
assert(Mw8:memory s8(mv+n2w 32)%w=panSem.Word kv)by(rewrite K8;[exact Mw7|apply Ne136;right;right;rewrite off_word by lia;lia]).
assert(Hh8:heap_ptr_at s8 H7)by(unfold heap_ptr_at;rewrite G8;exact Hh7).
assert(CmA8:linked_companion s8(n2w 88)tab 20 3).
{ apply(companion_keep_above s5 s8 tab 20 3 hp5 H7 CmA5 Hp5 Hh8 ltac:(lia));[rewrite D8,D7;exact D6|exact(eq_trans B8'(eq_sym B5))|].
intros c C1 C2;rewrite(K8 c(Ne136 c ltac:(right;left;lia))),(K7 c ltac:(lia)ltac:(lia)),Mem6;reflexivity. }
assert(CmK8:linked_companion s8(n2w 88)tab_ak 52 7).
{ apply(companion_keep_above s5 s8 tab_ak 52 7 hp5 H7 CmK5 Hp5 Hh8 ltac:(lia));[rewrite D8,D7;exact D6|exact(eq_trans B8'(eq_sym B5))|].
intros c C1 C2;rewrite(K8 c(Ne136 c ltac:(right;left;lia))),(K7 c ltac:(lia)ltac:(lia)),Mem6;reflexivity. }
(* the final insertion htab_set(aa, lds(m+32), 1) *)
destruct(path_seq _ _ _ _ _ _ R9 eq_refl)as(s9 & E10 & R10).
pose proof Ti8 as(hq & a & Hq & Alq & Limq & Ctq & Outq & Endq).
unfold heap_ptr_at in Hq,Hh8;rewrite Hh8 in Hq;injection Hq as <-.
pose proof(table_contents_segments s8 H7 tab 20 24 a Ctq Base ltac:(lia))as Segs.
assert(Tq:w2n tab+88<=w2n H7)by(pose proof(Segs tab 88 ltac:(left;split;reflexivity));lia).
set(owns:=fun(b:word 64)(len:N)=>(b=n2w 88 /\len=w2n tab-88) \/(b=tab_ak /\len=w2n H7-w2n tab_ak)).
assert(Ek:eval s8(panLang.Load One(Op asm.Add[Var Local(strlit "m");panLang.Const(n2w 32)]))=Some(ValWord kv)).
{ apply(load_value s8 _(mv+n2w 32)%w kv);[exact(increment_eval s8(strlit "m")mv(n2w 32)ltac:(unfold has_word;rewrite L8;exact Lm7))|rewrite D8,D7;exact Dw|exact Mw8]. }
assert(State:exists hp a,heap_ptr_at s8 hp /\aligned 3 hp=true /\w2n hp<=w2n heap_limit /\table_contents s8 hp tab 20 24 a /\
forall b len,owns b len ->table_outside_segment b len tab(array_keys a)(array_nodes a)(array_order a)(array_capacity a)24 /\
88<=w2n b /\24<=len /\w2n b+len<=w2n hp).
{ exists H7,a;split;[exact Hh8|split;[exact Ah7|split;[exact Hi7|split;[exact Ctq|]]]].
intros b len[(-> & ->)|(-> & ->)].
- split;[rewrite W88 in Outq;exact Outq|rewrite W88;lia].
- split;[|lia].
unfold table_outside_segment,segment_apart.
pose proof(Endq tab 88 ltac:(left;split;reflexivity))as E1;pose proof(Endq _ _ ltac:(right;left;split;reflexivity))as E2;
pose proof(Endq _ _ ltac:(right;right;left;split;reflexivity))as E3;pose proof(Endq _ _ ltac:(right;right;right;split;reflexivity))as E4.
lia. }
assert(Cover:forall c,query_words kv 20 c ->exists b len,owns b len /\contained_word b len c).
{ intros c Q;destruct Cov as[(C1 & C2)|(C1 & C2)].
- exists(n2w 88),(w2n tab-88);split;[left;split;reflexivity|].
pose proof(query_in_segment(n2w 88)tab kv 20 aligned_88 At ltac:(rewrite W88;lia)C2 c Q)as Qc;rewrite W88 in Qc;exact Qc.
- exists tab_ak,(w2n H7-w2n tab_ak);split;[right;split;reflexivity|].
exact(query_in_segment tab_ak H7 kv 20 Atk Ah7 C1 C2 c Q). }
assert(Fitk:w2n kv+20<=dimword 64).
{ pose proof Tt as Tt';change(dimword 64)with 18446744073709551616 in *;change(w2n heap_limit)with 2952790016 in Hi7;
destruct Cov as[(_ & C2)|(_ & C2)];lia. }
destruct(table_insert_owns_contents s8 s9(strlit "aa")(panLang.Load One(Op asm.Add[Var Local(strlit "m");panLang.Const(n2w 32)]))tab kv 20 24 3 owns
M8 E10 ltac:(rewrite L8;exact La7)Ek Base ltac:(left;left;reflexivity)eq_refl Fitk State Cover)
as((stop & anew & Stop & Contents & Apart) & Kept9 & (hu9 & ht9 & Hu9 & Ht9 & At9 & Lo9 & Hi9) & L9 & D9 & B9 & C9 & Keys9).
unfold heap_ptr_at in Hu9,Hh8;rewrite Hh8 in Hu9;injection Hu9 as <-.
destruct CmA8 as(ha & ra & Ha & Ara & Bra & Lra & Tra & Apa).
assert(Eh:ha=H7)by(unfold heap_ptr_at in Ha;rewrite Hh8 in Ha;injection Ha as ->;reflexivity);subst ha.
pose proof Tra as((_ & _ & _ & RepA) & _);rewrite Ara in RepA.
pose proof(contents_identify_arrays s8 H7 H7 tab _ _ _ _ _ _ RepA(fresh_contents_reusable s8 H7 tab 20 24 a Ctq))as Ea.
assert(ApO:apart_from owns ra).
{ intros b len c k[(-> & ->)|(-> & ->)]Seg.
- pose proof(Apa(n2w 88)(w2n tab-w2n(n2w 88:word 64))c k(conj eq_refl eq_refl)Seg)as Sa.
unfold segment_apart in *;rewrite W88 in *;lia.
- unfold instance_segments in Seg;rewrite Ara,Ea in Seg;unfold table_stride in Seg;rewrite Lra in Seg.
pose proof(Endq c k Seg);unfold segment_apart;lia. }
destruct(insert_call_linked s8 s9(strlit "aa")(panLang.Load One(Op asm.Add[Var Local(strlit "m");panLang.Const(n2w 32)]))tab kv H7 ra owns
M8 E10 ltac:(rewrite L8;exact La7)Ek Hh8 Ah7 Hi7 Tra Ara ApO
ltac:(intros b0 n0[(-> & ->)|(-> & ->)];rewrite ?W88;lia)
ltac:(rewrite Bra;intros cell Q;destruct(Cover cell Q)as(b0 & n0 & O & C);exists b0,n0;exact(conj O C))
ltac:(rewrite Bra;exact Fitk))as(stopA & newA & HA & LeA & TA & ApA & KeepA).
assert(CmA9:linked_companion s9(n2w 88)tab 20 3).
{ exists stopA,(replace_arrays ra newA);split;[exact HA|split;[exact Ara|split;[exact Bra|split;[exact Lra|split;[exact TA|]]]]].
intros b0 n0 c k(-> & ->)Seg;rewrite W88.
exact(ApA(n2w 88)(w2n tab-88)c k(or_introl(conj eq_refl eq_refl))Seg). }
assert(CmK9:linked_companion s9(n2w 88)tab_ak 52 7).
{ apply(companion_keep_above s8 s9 tab_ak 52 7 H7 stopA CmK8 Hh8 HA LeA D9 B9).
intros c C1 C2;exact(Kept9 tab_ak(w2n H7-w2n tab_ak)c(or_intror(conj eq_refl eq_refl))ltac:(unfold contained_word;lia)). }
pose proof(mapped_preserved _ _ _ _ E10 M8)as M9.
assert(B9':be s9=be m)by(rewrite B9;exact B8').
assert(P9:frozen bo arr pl rows n bs cells m h0 s9).
{ pose proof(frozen_core_at bo arr pl rows n bs cells m h0 s8 M8 B8' P8)as Cq.
pose proof Cq as(_ & _ & (q & Q & Ql & _) & _);unfold heap_ptr_at in Q;rewrite Hh8 in Q;injection Q as <-.
apply frozen_of_core;apply(frozen_step_reads m h0 bo arr pl rows n bs cells s8 s9 Cq M9 B9').
- exists ht9;split;[exact Ht9|lia].
- intros c(cc & Hc & Rd);apply(Kept9(n2w 88)(w2n tab-88)c(or_introl(conj eq_refl eq_refl))).
unfold contained_word;rewrite W88;pose proof(Sp cc c Hc Rd);pose proof(frozen_below bo arr pl rows n bs cells m h0 Im H0 cc c Hc Rd).
change(w2n sponge_frontier)with 2701132496 in *;lia.
- exact Keys9. }
assert(Lm9:FLOOKUP(locals s9)(strlit "m")=Some(ValWord mv))by(rewrite L9,L8;exact Lm7).
(* Skip; st m+152 := aa; st m+160 := ak *)
destruct(path_seq _ _ _ _ _ _ R10 eq_refl)as(x9 & E11 & R11);apply skip_run in E11;subst x9.
destruct(path_seq _ _ _ _ _ _ R11 eq_refl)as(s10 & E12 & R12).
destruct(m_store_frame s9 s10 152(Var Local(strlit "aa"))mv E12 Lm9
ltac:(intros v E;cbn[eval]in E;rewrite L9,L8,La7 in E;injection E as <-;eauto))as(w152 & E152 & K10 & W152 & A152 & L10 & G10 & D10 & B10 & C10).
assert(M10:mapped s10)by(split;[rewrite C10;exact(proj1 M9)|rewrite D10;exact(proj2 M9)]).
assert(B10':be s10=be m)by(rewrite B10;exact B9').
assert(P10:frozen bo arr pl rows n bs cells m h0 s10).
{ pose proof(frozen_core_at bo arr pl rows n bs cells m h0 s9 M9 B9' P9)as Cq.
apply frozen_of_core;apply(frozen_step_low bo arr pl rows n bs cells m h0 Im H0 s9 s10 Cq M10 B10' G10).
intros c A;apply K10;intros E;subst c;rewrite off_word in A by lia;lia. }
destruct(path_seq _ _ _ _ _ _ R12 eq_refl)as(s11 & E13 & R13).
destruct(m_store_frame s10 s11 160(Var Local(strlit "ak"))mv E13 ltac:(rewrite L10;exact Lm9)
ltac:(intros v E;cbn[eval]in E;rewrite L10,L9,L8,Lk7 in E;injection E as <-;eauto))as(w160 & E160 & K11 & W160 & A160 & L11 & G11 & D11 & B11 & C11).
assert(M11:mapped s11)by(split;[rewrite C11;exact(proj1 M10)|rewrite D11;exact(proj2 M10)]).
assert(B11':be s11=be m)by(rewrite B11;exact B10').
assert(P11:frozen bo arr pl rows n bs cells m h0 s11).
{ pose proof(frozen_core_at bo arr pl rows n bs cells m h0 s10 M10 B10' P10)as Cq.
apply frozen_of_core;apply(frozen_step_low bo arr pl rows n bs cells m h0 Im H0 s10 s11 Cq M11 B11' G11).
intros c A;apply K11;intros E;subst c;rewrite off_word in A by lia;lia. }
pose proof(caller_path_marked _ _ _ _ _ R13 invoke_tail_marked)as SiteEq;subst site.
assert(HA11:heap_ptr_at s11 stopA)by(unfold heap_ptr_at in *;rewrite G11,G10;exact HA).
assert(Far:forall c:word 64,w2n tab<=w2n c ->memory s11 c=memory s9 c).
{ intros c C;rewrite K11,K10;[reflexivity| |];intros E;subst c;rewrite off_word in C by lia;lia. }
assert(CmA11:linked_companion s11(n2w 88)tab 20 3).
{ apply(companion_keep_above s9 s11 tab 20 3 stopA stopA CmA9 HA HA11(N.le_refl _));[rewrite D11,D10;reflexivity|rewrite B11,B10;reflexivity|].
intros c C1 _;exact(Far c C1). }
assert(CmK11:linked_companion s11(n2w 88)tab_ak 52 7).
{ apply(companion_keep_above s9 s11 tab_ak 52 7 stopA stopA CmK9 HA HA11(N.le_refl _));[rewrite D11,D10;reflexivity|rewrite B11,B10;reflexivity|].
intros c C1 _;apply Far;lia. }
assert(Links:warm_link_at s11 mv 152 /\warm_link_at s11 mv 160).
{ split.
- destruct CmA11 as(h & r0 & _ & Ar0 & _ & _ & Tr0 & _);exists h,r0;split;[rewrite Ar0|exact Tr0].
unfold gas_cell;rewrite K11;[pose proof E152 as Q;cbn[eval]in Q;rewrite L9,L8,La7 in Q;injection Q as <-;exact W152|].
intros E;apply(f_equal w2n)in E;rewrite !off_word in E by lia;lia.
- destruct CmK11 as(h & r0 & _ & Ar0 & _ & _ & Tr0 & _);exists h,r0;split;[rewrite Ar0|exact Tr0].
unfold gas_cell;pose proof E160 as Q;cbn[eval]in Q;rewrite L10,L9,L8,Lk7 in Q;injection Q as <-;exact W160. }
split.
{ intros Tk5;split;[exact Links|];split;[unfold has_word;rewrite L11,L10;exact Lm9|].
split.
2:{ split.
2:{ intros recipient Eval Nz;pose proof(Er s5 eq_refl eq_refl eq_refl)as Read.
rewrite Read in Eval;injection Eval as <-;rewrite<-(IfCall Nz).
unfold gas_cell;rewrite K11,K10 by(intros E;apply(f_equal(@w2n 64))in E;rewrite !off_word in E by lia;lia).
rewrite(Kept9(n2w 88)(w2n tab-88)(mv+n2w 32)%w(or_introl(conj eq_refl eq_refl)))by
(unfold contained_word;rewrite W88,off_word by lia;change(w2n sponge_frontier)with 2701132496 in Fh;lia).
exact Mw8. }
intros field Small;unfold gas_cell in *;assert(Off:w2n(mv+n2w field)%w=w2n mv+field)by(apply off_word;lia).
rewrite K11,K10 by(intros E;apply(f_equal(@w2n 64))in E;rewrite !off_word in E by lia;lia).
rewrite(Kept9(n2w 88)(w2n tab-88)(mv+n2w field)%w(or_introl(conj eq_refl eq_refl)))by
(unfold contained_word;rewrite W88;change(w2n sponge_frontier)with 2701132496 in Fh;lia).
rewrite K8 by(apply Ne136;right;right;lia);rewrite (Field7 field Small),Mem6;reflexivity. }
pose proof(eq_trans(eq_sym Stop)Ht9)as Eq;injection Eq as <-.
assert(H11:heap_ptr_at s11 stop)by(unfold heap_ptr_at;rewrite G11,G10;exact Stop).
assert(Bak:sourceBase<=w2n tab_ak)by lia.
pose proof(state_in_of s5(n2w 88)tab_ak 52 56 hp5 Tk5 Bak ltac:(lia) Hp5)as Tk.
assert(Tk11:table_state_in s11(n2w 88)tab_ak 52 56 hp5).
{ apply(state_in_frame_above s5 s11 tab_ak 52 56 7 hp5 Tk Bak ltac:(lia)ltac:(left;right;left;reflexivity)eq_refl).
- rewrite D11,D10,D9,D8,D7;exact D6.
- rewrite B11';exact(eq_sym B5).
- intros h H;pose proof(eq_trans(eq_sym H)Hp5)as E;injection E as <-;exists stop;split;[exact H11|split;[exact At9|lia]].
- intros x X Y;rewrite K11,K10 by(intros E;subst x;rewrite off_word in X by lia;lia).
rewrite(Kept9 tab_ak(w2n H7-w2n tab_ak)x(or_intror(conj eq_refl eq_refl)))by(unfold contained_word;lia).
rewrite(K8 x(Ne136 x ltac:(right;left;lia))),(K7 x ltac:(lia) ltac:(lia)),Mem6;reflexivity. }
destruct Tk11 as(hk & knew & Hk & _ & _ & Ck & _ & KEnd).
pose proof(eq_trans(eq_sym Hk)H11)as Eq;injection Eq as <-.
set(aa:=Build_table_instance tab 20 3 anew).
set(ak:=Build_table_instance tab_ak 52 7 knew).
assert(Ar:instance_ready s9 hk aa).
{ split;[exact Base|split;[left;left;reflexivity|split;[change(8<=24);lia|exact Contents]]]. }
assert(A11:instance_ready s11 hk aa).
{ split;[exact Base|split;[left;left;reflexivity|split;[exact(proj1(proj2(proj2 Ar)))|]]].
apply(table_contents_frame s9 s11 hk hk tab 20 24 3 anew Contents (N.le_refl _) (or_introl(or_introl eq_refl)) eq_refl).
- rewrite D11,D10;reflexivity.
- rewrite B11,B10;reflexivity.
- intros b len x Seg [X Y];pose proof(proj1(instance_span s9 hk aa b len Ar Seg))as Begin.
change(w2n tab<=w2n b)in Begin;rewrite K11,K10 by(intros E;subst x;rewrite off_word in X by lia;lia);reflexivity. }
assert(K11r:instance_ready s11 hk ak).
{ split;[exact Bak|split;[left;right;left;reflexivity|split;[change(8<=56);lia|exact Ck]]]. }
assert(S152:leaf_table_slot s11 mv 152 tab).
{ split;[rewrite D11,D10;exact A152|];unfold gas_cell;rewrite K11.
- cbn[eval]in E152;rewrite L9,L8,La7 in E152;injection E152 as <-;exact W152.
- intros E;apply(f_equal w2n)in E;rewrite !off_word in E by lia;lia. }
assert(S160:leaf_table_slot s11 mv 160 tab_ak).
{ split;[rewrite D11;exact A160|];cbn[eval]in E160;rewrite L10,L9,L8,Lk7 in E160;injection E160 as <-;exact W160. }
destruct(warm_pair_from_coverage s11 hk mv tab tab_ak H7 aa ak eq_refl eq_refl Gk eq_refl eq_refl eq_refl eq_refl
S152 S160 A11 K11r ltac:(apply(proj2(apart_as_segments _ _));intros b l I;exact(Apart b l(or_intror I)))
ltac:(intros b l Sg;pose proof(KEnd b l Sg);lia))as(Rows & Both & Unique & Floor).
split.
2:{ intros Rzero;pose proof(Er s5 eq_refl eq_refl eq_refl)as Er5;rewrite Rzero in Er5;injection Er5 as EqR.
destruct(IfCreate ltac:(congruence))as(AlKey & KeyLow & KeyEnd).
split.
{ unfold gas_cell;rewrite K11,K10 by(intros E;apply(f_equal(@w2n 64))in E;rewrite !off_word in E by lia;lia).
rewrite(Kept9(n2w 88)(w2n tab-88)(mv+n2w 104)%w(or_introl(conj eq_refl eq_refl)))by
(unfold contained_word;rewrite W88,off_word by lia;change(w2n sponge_frontier)with 2701132496 in Fh;lia).
rewrite K8 by(apply Ne136;right;right;rewrite off_word by lia;lia).
apply Code7;congruence. }
exists kv,hp5,H7,hk,[aa;ak].
split.
- unfold gas_cell;rewrite K11,K10 by(intros E;apply(f_equal(@w2n 64))in E;rewrite !off_word in E by lia;lia).
rewrite(Kept9(n2w 88)(w2n tab-88)(mv+n2w 32)%w(or_introl(conj eq_refl eq_refl)))by
(unfold contained_word;rewrite W88,off_word by lia;change(w2n sponge_frontier)with 2701132496 in Fh;lia).
exact Mw8.
- split;[exact H11|split;[exact AlKey|split;[lia|split;[lia|split;[lia|split;[lia|split]]]]]].
+ split;[exact Fitk|intros x Q;exists hp5,(w2n H7-w2n hp5);split;[auto|]].
exact(query_in_segment hp5 H7 kv 20 Al5 Ah7 ltac:(lia) ltac:(lia) x Q).
+ split;[exact Rows|intros q [<-|[<-|[]]];split;[exact A11| |exact K11r|]].
* intros b len Seg.
assert(Away:segment_apart tab_ak(w2n H7-w2n tab_ak)b len).
{ apply(proj2(apart_as_segments owns aa) Apart tab_ak _ b len (or_intror(conj eq_refl eq_refl)) Seg). }
unfold segment_apart in *;lia.
* intros b len Seg;pose proof(KEnd b len Seg);unfold segment_apart;lia. }
exists hk,[aa;ak];split;[exact H11|split;[exact At9|split;[exact Hi9|split;[exact Hm|split;[exact Mt|split;[lia|]]]]]].
exact(conj Rows(conj Both(conj Unique Floor))). }
split;[exact P11|].
intros x A Z Lookup;rewrite K11,K10 by(intros E;subst x;rewrite off_word in Z by lia;lia).
rewrite(Kept9(n2w 88)(w2n tab-88)x(or_introl(conj eq_refl eq_refl))) by
(unfold contained_word;rewrite W88;change(w2n sponge_frontier)with 2701132496 in A;lia).
rewrite(K8 x (Ne136 x ltac:(left;lia))),(W7 x A Z Lookup),Mem6;reflexivity.
Qed.

(* Warming from a framed msg_new: the warmed message tables at the site, with both access rows linked. *)
Theorem warming_from_framed_msg_tablesL {F}(a:state 64 F)mv bo arr pl rows n bs cells site (watch:word 64->Prop):
(forall x,watch x ->w2n sponge_frontier<=w2n x /\w2n x+8<=w2n mv) ->
mapped a ->heap_ptr_at a mv ->w2n mv<=w2n heap_limit ->transaction_request_invariant bo arr pl rows n bs cells a ->(exists c,cells c) ->
(forall c x,cells c ->catalog_read_word a mv bs pl rows n bo arr c x ->w2n sponge_frontier<=w2n x) ->
(exists st pad,keccak_scratch_layout a st pad sponge_frontier) ->
(exists kv,FLOOKUP(locals a)(strlit "sender")=Some(ValWord kv) /\88<=w2n kv /\w2n kv+20<=w2n mv) ->
(exists akv nk,FLOOKUP(locals a)(strlit "al_keys")=Some(ValWord akv) /\FLOOKUP(locals a)(strlit "nkeys")=Some(ValWord nk) /\
w2n nk<9223372036854775808 /\88<=w2n akv /\w2n akv+52*w2n nk<=w2n mv) ->
(forall sn s1 tab,reached msg_node a aa_node sn ->child_run aa_node sn aa_cont s1 ->heap_ptr_at sn tab ->
(exists base,FLOOKUP(globals s1)precompile_global=Some(ValWord base) /\w2n lo<=w2n base /\w2n base+360<=w2n tab) /\
(exists nalv,FLOOKUP(locals s1)(strlit "nal")=Some(ValWord nalv) /\w2n nalv+1<9223372036854775808 /\
forall(s:state 64 F)j,(forall y,y<>strlit "i" ->FLOOKUP(locals s)y=FLOOKUP(locals s1)y) ->
(forall x,contained_word lo(w2n tab-w2n lo)x ->memory s x=memory s1 x) ->memaddrs s=memaddrs s1 ->
has_word s(strlit "i")(n2w j) ->j<w2n nalv+1 ->
exists kv,eval s address_key=Some(ValWord kv) /\w2n lo<=w2n kv /\w2n kv+20<=w2n tab) /\
(exists r,(forall u:state 64 F,FLOOKUP(locals u)(strlit "tx")=FLOOKUP(locals s1)(strlit "tx") ->memaddrs u=memaddrs s1 ->
(forall x,88<=w2n x ->w2n x+8<=w2n tab ->memory u x=memory s1 x) ->eval u(tx_load 152)=Some(ValWord r)) /\
(r<>n2w 0 ->88<=w2n r /\w2n r+20<=w2n tab))) ->
(forall u,reached msg_node a creation_branch u ->
FLOOKUP(locals u)(strlit "sender")=FLOOKUP(locals a)(strlit "sender") ->
(forall x,88<=w2n x ->w2n x+8<=w2n mv ->memory u x=memory a x) ->creation_call_at a mv bo arr pl rows n bs cells u (clock site) /\forall x,watch x ->creation_lookup_word u (clock site) x) ->
caller_path process_message_binding invoke_message site msg_node a ->(exists first,(warm_link_at site mv 152 /\warm_link_at site mv 160) /\has_word site(strlit "m")mv /\warmed_message_tables site mv mv first /\
(forall valid,(forall sn s1 tab,reached msg_node a aa_node sn ->child_run aa_node sn aa_cont s1 ->heap_ptr_at sn tab ->seeded_recipient s1 mv valid) ->warmed_recipient site mv valid) /\warming_header_transfer a site mv /\warming_word_transfer a site mv) /\frozen bo arr pl rows n bs cells a mv site /\forall x,watch x ->memory site x=memory a x.
Proof.
intros Bounds Ma Ha Lh Ia Cells Sp(st & pad & Lay)(kv & Lsa & Ks1 & Ks2)(akv & nk & Laka & Lnka & Nb & A88 & Aend)Keys GA R.
pose proof(frontier_gap a mv bo arr pl rows n bs cells Ha Lh Ia Cells Sp)as G80.
assert(Pa:frozen bo arr pl rows n bs cells a mv a).
{ apply frozen_of_core;split;[exact Ma|split;[reflexivity|split;[exists mv;split;[exact Ha|split;[lia|exact Lh]]|split]]];intros;reflexivity. }
assert(Q0:reached msg_node a(DecCall(strlit "m")One(strlit "msg_new")[]msg_cont)a)by(rewrite<-msg_node_shape;apply reached_root).
rewrite msg_node_shape in R.
inversion R as[Mk|? ? ? ? ? ? Mk|? ? ? ? Mk|k sh f args q s pc ls rt v mid Mk Enter Ev S1 S2 Path];subst;
try(vm_compute in Mk;discriminate Mk).
assert(Qm:reached msg_node a msg_cont(set_var(strlit "m")v(set_locals(locals a)mid)))
by(eapply reached_child;[exact Q0|eapply continuation_run;[eassumption|exact Ev|first[eassumption|reflexivity]..]]).
assert(Af:allocator_site(strlit "msg_new")=true)by(vm_compute;reflexivity).
destruct(allocator_effect a mid _ _ _ _ _ _ mv Af Ma Enter Ev Ha Lh)as(Grow & Low & Keys0).
assert(Fn:FLOOKUP guest_table(strlit "msg_new")=Some([],(function_body guestFn_msg_new,One)))by(vm_compute;reflexivity).
pose proof Enter as(vs & _ & Look & _).
pose proof Ev as Ev';rewrite(mapped_body _ _ _ _ _ _ _ _ _(proj1 Ma)Fn Look)in Ev'.
destruct(msg_new_heap(set_locals ls(dec_clock a))mid v mv(proj1 Ma)Ha Ev')as(Hmid & ->).
destruct(evaluate_invariants _ _ _ _ Ev)as(Dmid & _ & Bmid & _).
pose proof(mapped_preserved _ _ _ _ Ev(Ma:mapped(set_locals _(dec_clock a))))as Mmid.
assert(Ttab:w2n mv+176<=w2n(heap_next mv(n2w 176))).
{ pose proof(heap_next_ge mv(n2w 176)ltac:(change(w2n(n2w 176:word 64))with 176;change(w2n heap_limit)with 2952790016 in Lh;change(dimword 64)with 18446744073709551616;lia))as Hg.
change(w2n(n2w 176:word 64))with 176 in Hg;exact Hg. }
set(tab:=heap_next mv(n2w 176))in *.
pose proof(frozen_core_at bo arr pl rows n bs cells a mv a Ma eq_refl Pa)as Ca.
assert(Pmid:frozen bo arr pl rows n bs cells a mv mid).
{ apply frozen_of_core;apply(frozen_step bo arr pl rows n bs cells a mv Ia Ha a mid mv Ca Ha Mmid ltac:(rewrite Bmid;reflexivity)Grow Low Keys0). }
set(sm:=set_var(strlit "m")(ValWord mv)(set_locals(locals a)mid))in *.
assert(Msm:mapped sm)by exact Mmid.
assert(Bsm:be sm=be a)by(unfold sm;cbn[set_var set_locals be];exact Bmid).
assert(Psm:frozen bo arr pl rows n bs cells a mv sm)by(apply(frozen_frame bo arr pl rows n bs cells a mv mid);[reflexivity|exact Pmid]).
assert(Lmm:FLOOKUP(locals sm)(strlit "m")=Some(ValWord mv))
by(unfold sm;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|N0];[reflexivity|contradiction N0;reflexivity]).
rewrite msg_cont_shape in Path,Qm.
destruct(seq_stores_walk msg_store_list aa_node msg_node a sm site mv Path Qm Msm Lmm
ltac:(intros o e In;pose proof msg_store_offsets as O;rewrite List.forallb_forall in O;specialize(O _ In);cbn[fst]in O;apply N.ltb_lt in O;
change(w2n heap_limit)with 2952790016 in Lh;change(dimword 64)with 18446744073709551616;lia))
as(sn & Psn & Qsn & Ksn & Lsn & Gsn & Dsn & Bsn & Csn).
assert(Msn:mapped sn)by(split;[rewrite Csn;exact(proj1 Msm)|rewrite Dsn;exact(proj2 Msm)]).
assert(Bsn':be sn=be a)by(rewrite Bsn;exact Bsm).
assert(Pfsn:frozen bo arr pl rows n bs cells a mv sn).
{ pose proof(frozen_core_at bo arr pl rows n bs cells a mv sm Msm Bsm Psm)as Cq.
apply frozen_of_core;apply(frozen_step_low bo arr pl rows n bs cells a mv Ia Ha sm sn Cq Msn Bsn' Gsn Ksn). }
assert(Hsn:heap_ptr_at sn tab)by(unfold heap_ptr_at;rewrite Gsn;exact Hmid).
pose proof(frozen_core_at bo arr pl rows n bs cells a mv sn Msn Bsn' Pfsn)as(_ & _ & (q & Q & Ql & Qh) & _).
unfold heap_ptr_at in Q,Hsn;rewrite Hsn in Q;injection Q as <-.
destruct(aa_constructor_at a sn mv bo arr pl rows n bs cells site Ha Ia Msn Bsn' Pfsn
ltac:(intros hp Hp;unfold heap_ptr_at in Hp;rewrite Hsn in Hp;injection Hp as <-;exact(aligned_heap_next _ _))
ltac:(intros hp Hp;unfold heap_ptr_at in Hp;rewrite Hsn in Hp;injection Hp as <-;change(w2n sponge_frontier)with 2701132496 in G80;unfold sourceBase;lia)
Psn)as(s1 & tab' & stop & P1 & Cr1 & La1 & Created & Tab1 & Pf1 & M1 & B1 & Lc1 & Low1).
unfold heap_ptr_at in Tab1;rewrite Hsn in Tab1;injection Tab1 as <-.
destruct(Keys sn s1 tab Qsn Cr1 Hsn)as(KP & KA & (r & Er & Rr)).
assert(La_s1:forall y,y<>strlit "aa" ->y<>strlit "m" ->FLOOKUP(locals s1)y=FLOOKUP(locals a)y).
{ intros y Na Nm;rewrite Lc1 by exact Na;rewrite Lsn;unfold sm;rewrite set_var_key by(intros E;exact(Nm(eq_sym E)));reflexivity. }
assert(KS:exists kv',FLOOKUP(locals s1)(strlit "sender")=Some(ValWord kv') /\w2n lo<=w2n kv' /\w2n kv'+20<=w2n tab)
by(exists kv;split;[rewrite La_s1 by discriminate;exact Lsa|split;[change(w2n lo)with 88;exact Ks1|lia]]).
assert(Lak:FLOOKUP(locals s1)(strlit "al_keys")=Some(ValWord akv))by(rewrite La_s1 by discriminate;exact Laka).
assert(Lnk:FLOOKUP(locals s1)(strlit "nkeys")=Some(ValWord nk))by(rewrite La_s1 by discriminate;exact Lnka).
assert(Q1:reached msg_node a aa_cont s1)by exact(reached_child _ _ _ _ _ _ Qsn Cr1).
assert(Lm1:FLOOKUP(locals s1)(strlit "m")=Some(ValWord mv))by(rewrite Lc1 by discriminate;rewrite Lsn;exact Lmm).
apply(level2_walkL a mv bo arr pl rows n bs cells s1 tab stop site msg_node a Ma Ha Lh Ia Cells Sp La1 Created ltac:(lia)
(aligned_heap_next _ _)M1 B1 Pf1 KS KP KA);[|exact Q1|exact P1].
intros s3 T3 CmA3 M3 B3 P3 Lc3 Mc3 Ad3 Q3 R3.
apply(level3_table_keysL a mv bo arr pl rows n bs cells s3 tab site msg_node a Ma Ha Lh Ia Cells Sp ltac:(lia)T3 CmA3 M3 B3 P3);[| |exact Q3|exact R3].
- exists akv,nk;split;[rewrite Lc3 by discriminate;exact Lak|split;[rewrite Lc3 by discriminate;exact Lnk|split;[exact Nb|split;[exact A88|lia]]]].
- intros s5 tab_ak CmA5 CmK5 Tk5 Ti5 Gk Atk Hp5 M5 B5 P5 Lk5 Lc5 Mc5 Ad5 Q5 R5.
assert(La5:FLOOKUP(locals s5)(strlit "aa")=Some(ValWord tab))
by(rewrite Lc5 by discriminate;rewrite Lc3 by discriminate;exact La1).
assert(Lm5:FLOOKUP(locals s5)(strlit "m")=Some(ValWord mv))
by(rewrite Lc5 by discriminate;rewrite Lc3 by discriminate;exact Lm1).
assert(Origin:forall u,reached empty_node s5 creation_branch u ->memory u=memory s5 ->
FLOOKUP(locals u)(strlit "sender")=FLOOKUP(locals s5)(strlit "sender") ->
creation_call_at a mv bo arr pl rows n bs cells u (clock site) /\forall x,watch x ->creation_lookup_word u (clock site)x).
{ intros u Rcre Mem Send;apply(GA u (reached_trans _ _ _ _ _ _ Q5 Rcre)).
- rewrite Send,Lc5 by discriminate;rewrite Lc3 by discriminate;apply La_s1;discriminate.
- intros x X1 X2;rewrite Mem,(Mc5 x X1 ltac:(lia)),(Mc3 x ltac:(unfold contained_word;change(w2n lo)with 88;lia)),
(Low1 x ltac:(lia)),(Ksn x ltac:(lia));exact(Low x X2). }
enough(Result:(table_state s5(n2w 88)tab_ak 52 56 ->(warm_link_at site mv 152 /\warm_link_at site mv 160) /\has_word site(strlit "m")mv /\(warmed_message_tables site mv mv tab /\(eval s5(tx_load 152)=Some(ValWord(n2w 0)) ->created_warm_key_range site mv mv)) /\(forall field,(field<=24 \/ field=40 \/ field=48) ->gas_cell site mv field=gas_cell s5 mv field) /\(forall recipient,eval s5(tx_load 152)=Some(ValWord recipient) ->recipient<>n2w 0 ->gas_cell site mv 32=panSem.Word recipient)) /\frozen bo arr pl rows n bs cells a mv site /\forall x,w2n sponge_frontier<=w2n x ->w2n x+8<=w2n mv ->
(forall u,reached empty_node s5 creation_branch u ->memory u=memory s5 ->
FLOOKUP(locals u)(strlit "sender")=FLOOKUP(locals s5)(strlit "sender") ->creation_lookup_word u (clock site)x) ->
memory site x=memory s5 x).
{ destruct Result as(Tables & Fr & Kept);destruct(Tables Tk5)as(Links & Bind & (Pair & CreatedKey) & Field & Dest).
assert(Header:warming_header_transfer a site mv).
{ intros field value Size Init;rewrite(Field field Size);unfold gas_cell.
assert(Off:w2n(mv+n2w field)%w=w2n mv+field)by(apply off_word;pose proof(w2n_lt tab);lia).
change(w2n sponge_frontier)with 2701132496 in G80.
rewrite(Mc5 (mv+n2w field)%w ltac:(lia) ltac:(lia)),(Mc3 (mv+n2w field)%w ltac:(unfold contained_word;change(w2n lo)with 88;lia));exact(Init sn s1 tab Qsn Cr1 Hsn). }
assert(Older:warming_word_transfer a site mv).
{ intros x Floor Below Lookup;rewrite(Kept x Floor Below).
- change(w2n sponge_frontier)with 2701132496 in Floor.
rewrite(Mc5 x ltac:(lia) ltac:(lia)),(Mc3 x ltac:(unfold contained_word;change(w2n lo)with 88;lia)),
(Low1 x ltac:(lia)),(Ksn x ltac:(lia));exact(Low x Below).
- intros u AtU Mem Send;apply(Lookup u(reached_trans _ _ _ _ _ _ Q5 AtU)).
+ rewrite Send,Lc5 by discriminate;rewrite Lc3 by discriminate;apply La_s1;discriminate.
+ intros y Y1 Y2;rewrite Mem,(Mc5 y Y1 ltac:(lia)),(Mc3 y ltac:(unfold contained_word;change(w2n lo)with 88;lia)),
(Low1 y ltac:(lia)),(Ksn y ltac:(lia));exact(Low y Y2). }
split;[|split;[exact Fr|]].
- exists tab;split;[exact Links|split;[exact Bind|split;[exact Pair|split;[|exact(conj Header Older)]]]];intros valid Seed.
destruct(Seed sn s1 tab Qsn Cr1 Hsn)as(key & Target & Read & Safe);exists key;split.
2:{ split;[|exact Safe].
assert(Read5:eval s5(tx_load 152)=Some(ValWord key)).
{ pose proof(Er s1 eq_refl eq_refl (fun x _ _=>eq_refl))as E1.
rewrite Read in E1;injection E1 as <-.
apply Er;[rewrite Lc5,Lc3 by discriminate;reflexivity|rewrite Ad5;exact Ad3|].
intros x Lo Hi;rewrite(Mc5 x Lo ltac:(lia));apply Mc3;unfold contained_word;change(w2n lo)with 88;lia. }
split;[exact(Dest key Read5)|intros ->;exact(CreatedKey Read5)]. }
rewrite(Field 24 ltac:(lia));unfold gas_cell in *.
assert(Off:w2n(mv+n2w 24)%w=w2n mv+24)by(apply off_word;pose proof(w2n_lt tab);lia).
change(w2n sponge_frontier)with 2701132496 in G80.
rewrite(Mc5 (mv+n2w 24)%w ltac:(lia) ltac:(lia)),(Mc3 (mv+n2w 24)%w ltac:(unfold contained_word;change(w2n lo)with 88;lia));exact Target.
- intros x W;destruct(Bounds x W)as(Floor & Below).
exact(Older x Floor Below (fun u AtU Send Keep=>proj2(GA u AtU Send Keep)x W)). }
apply(level4_reached_tablesL a mv bo arr pl rows n bs cells s5 tab tab_ak site mv Ha Lh Ia Cells Sp ltac:(lia)(aligned_heap_next _ _)Atk Ti5 Gk CmA5 CmK5 Hp5
M5 B5 P5 La5 Lk5 Lm5 ltac:(lia)Ttab);[|intros u Rcre Mem Send;exact(proj1(Origin u Rcre Mem Send))| |exact R5].
+ exists r;split;[|exact Rr].
intros u Tu Du Mu;apply Er.
* rewrite Tu;rewrite Lc5 by discriminate;rewrite Lc3 by discriminate;reflexivity.
* rewrite Du,Ad5;exact Ad3.
* intros x X1 X2;rewrite Mu,(Mc5 x X1 ltac:(lia));apply Mc3;unfold contained_word;change(w2n lo)with 88;lia.
+ destruct Lay as(Ks & Kp & Rest).
pose proof sponge_keys_kept as K;cbn[map forallb]in K;repeat rewrite Bool.andb_true_iff in K.
destruct K as((Cs & _) & (Cp & _) & _).
pose proof msg_sponge_keys as Km;cbn[map forallb]in Km;repeat rewrite Bool.andb_true_iff in Km.
destruct Km as(Bs & Bp & _).
destruct(reached_keeps_key _ _ Cs msg_node a empty_node s5(proj1 Ma)Bs Q5)as(_ & Gs).
destruct(reached_keeps_key _ _ Cp msg_node a empty_node s5(proj1 Ma)Bp Q5)as(_ & Gp).
exists st,pad;split;[rewrite Gs;exact Ks|split;[rewrite Gp;exact Kp|exact Rest]].
Qed.
End Qz1e33.

Module Qz1e34.
Import list.
Import pan_commonProps.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz8f2 Qz1393 Qzd57 Qzd41 Qzd4 Qz44f.
Open Scope N_scope.

Import alignment.
Import Qz118b Qzd64 Qz114e Qz1157 Qz10e4 Qzed2 Qzc08 Qzc09 Qzc0c Qz1390 Qz10e3 Qzd5d Qz8c5 Qz116d Qz1144 Qzd5a Qzd5e Qz10e0 Qz10e1 Qz670 Qzcb7 Qz159.
Import Qze97 Qz1394 Qzd65.
Import Qz6a5 Qze9a Qze9b Qze9f Qz10c2 Qzc06 Qz1 Qze3 Qz18 Qz5 Qz3 Qze1 Qz81 Qz184 Qzd4 Qz378 Qz6a4.
Import Qz107e Qz114b Qz114a Qze99 Qzf0d Qzd52 Qzdcd Qz111f Qz6aa Qzd60 Qz6a8 Qzd5b Qz118d Qz1180.
Import Qz8b7.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Qzd65 Qzd4 Qz3 Qz1 Qzd57 Qz4a Qzd52 Qzdcd Qz1321 Qz18 Qz2ac Qzd5d Qzf19 Qz54 Qz81 Qzdd3 Qze97 Qz5 Qz670 Qz159 Qz4f.

Open Scope N_scope.

Import Qze99 Qzc0c Qz6aa Qzd60 Qz6a8 Qzd5b Qz8c5 Qzc06 Qzf0d.
Import Qz1395 Qz114d Qz118c.
Import Qz1396 Qz15bb Qz1136 Qz1105.
Import Qz15bc.
Definition packet_catalog_field (bs tx:word 64)(old fresh:list table_instance)index b len:=
(b=bs /\len=80) \/(b=tx /\len=72) \/exists r,(r=index \/List.In r(old++fresh)) /\instance_segments r b len.
Theorem transport_packet_catalog_fields {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet bytes (extra ending:word 64 -> (word 64->N->Prop) -> (word 64->Prop) -> list_zones -> Prop):
packet_catalog_with s bs pl rows n bo arr tx log buf cell dir floor packet bytes extra ->
memaddrs t=memaddrs s ->be t=be s ->
FLOOKUP(globals t)(builder_index_name false)=FLOOKUP(globals s)(builder_index_name false) ->
(forall hp parts records zones old fresh index,heap_ptr_at s hp ->
FLOOKUP(globals s)(builder_index_name false)=Some(ValWord(table_address index)) ->instance_ready s hp index ->
catalog_separates_table parts records zones index ->apart_from(builder_protected_segments bs tx(old++fresh))index ->
List.Forall2(represents_block_row s bs)(block_rows++[account_index_table])old ->catalog_directory s hp dir parts records zones ->
withdrawal_scan_regions parts records zones bs tx buf cell ->
List.Forall2(represents_block_row s tx)tx_rows fresh ->
reusable_instance_group s hp (plus_tx_record(withdrawal_block_regions bs pl rows n log bo arr(BuilderKeyBuffer buf)tx)tx)(old++fresh) ->
(forall r,List.In r(old++fresh) ->catalog_separates_table parts records zones r) ->
extra hp parts records zones ->
exists top more rs zs,w2n hp<=w2n top /\ directory_growth hp parts records zones more rs zs /\
catalog_directory t top dir more rs zs /\
(forall base len a,packet_catalog_field bs tx old fresh index base len ->contained_word base len a ->memory t a=memory s a) /\
ending top more rs zs) ->
packet_catalog_with t bs pl rows n bo arr tx log buf cell dir floor packet bytes ending.
Proof.
intros(hp & parts & records & zones & old & fresh & index & H & Dir & B & T & Group & Strong & Sep & Name & Width & Start & Ready & Apart & Scratch & Safe & Floor & Bound & Regions & Reads & IX) Dom Byte Global Advance.
destruct(Advance hp parts records zones old fresh index H Name Ready Safe Apart B Dir Regions T Group Sep Reads)as(top & more & rs & zs & Grow & Step & End & Keep & Next).
assert(Below:forall b len,catalog_protected_region parts records zones b len ->w2n b+len<=w2n hp).
{ intros b len ((q & cap & Known & Lower & Upper) & _);pose proof(proj1(proj2(proj2(proj2 Dir))) q cap Known);lia. }
assert(Protect:forall b len,catalog_protected_region parts records zones b len ->catalog_protected_region more rs zs b len).
{ intros b len R;exact(catalog_protected_region_after_growth hp _ _ _ _ _ _ _ _ R (Below b len R) Step). }
assert(Move:forall r,instance_ready s hp r ->(r=index \/List.In r(old++fresh)) ->instance_ready t top r).
{ intros r (Base & W & Wide & Live) S;split;[exact Base|split;[exact W|split;[exact Wide|]]].
apply(table_contents_frame s t hp top _ _ _ (table_lanes r)_ Live Grow W eq_refl Dom Byte).
intros b len a Seg Inside;exact(Keep b len a (or_intror(or_intror(ex_intro _ r(conj S Seg)))) Inside). }
pose proof Regions as(Bs & Tx & Cell & Buf & Key).
pose proof(Below _ _ Bs)as BsEnd;pose proof(Below _ _ Tx)as TxEnd.
exists top,more,rs,zs,old,fresh,index;split;[exact(proj1 End)|split;[exact End|]].
split.
- apply(transfer_table_bindings s t bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|exact(conj Dom (fun a=>Keep bs 80 a (or_introl(conj eq_refl eq_refl))))|exact B].
intros spec I;apply in_app_or in I as[I|[<-|[]]];[exact(planned_offsets _ _ block_rows_checked _ I)|reflexivity].
- split.
+ apply(transfer_table_bindings s t tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|exact(conj Dom (fun a=>Keep tx 72 a (or_intror(or_introl(conj eq_refl eq_refl)))))|exact T].
intros spec I;unfold tx_rows in I;cbn[List.In]in I;repeat destruct I as[<-|I];try contradiction;reflexivity || (vm_compute;discriminate).
+ split.
* eapply runtime_group_data_frame;[exact Group|exact Grow|exact Dom|exact Byte|].
intros r b len a I Seg;exact(Keep b len a (or_intror(or_intror(ex_intro _ r(conj(or_intror I)Seg))))).
* split.
-- intros r I Case;apply(Move r);[apply(Strong r I)|now right].
destruct Case as[Old|(i & Off & Slot)];[now left|right;exists i;split;[exact Off|]].
unfold gas_cell in *;rewrite <-Slot;symmetry;apply(Keep tx 72 _ (or_intror(or_introl(conj eq_refl eq_refl)))).
unfold contained_word;assert(i+8<=72)by(cbn in Off;lia).
rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
-- split;[intros r I b len Seg;apply Protect;exact(Sep r I b len Seg)|].
split;[now rewrite Global|split;[exact Width|split;[exact Start|split;[exact(Move index Ready (or_introl eq_refl))|split;[exact Apart|split;[exact Scratch|]]]]]].
split;[intros b len Seg;apply Protect;exact(Safe b len Seg)|].
split;[exact(catalog_address_floor_after_growth hp dir _ _ _ _ _ _ floor Floor Bound Step)|split;[lia|]].
exact(conj(conj(Protect _ _ Bs)(conj(Protect _ _ Tx)(conj(Protect _ _ Cell)(conj(Protect _ _ Buf)(Protect _ _ Key)))))(conj Next IX)).
Qed.
End Qz1e34.

Module Qz1e35.
Import Qz8b7.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import Qz102c Qzd5f Qzc08 Qzc09 Qzc06 Qz670 Qz184 Qz159 Qz4a Qzd5e Qzd5d Qz8c5 Qzc0c Qz6a8 Qzd60 Qz6a5 Qz6aa Qzd70 Qzd64 Qzd4 Qz18 Qz1e Qz81 Qze1 Qze3 Qz54 Qz2ac Qz1 Qz4f Qz3 Qz5 Qz17c Qze78 Qz8c2.
Open Scope N_scope.
Import Qz1438 Qz1157 Qz114d Qz1136 Qz114f Qz114e Qz111f Qz10e1 Qz107e Qz10e4 Qz1437.
Import alignment.
Local Abbreviation union_body := (function_body guestFn_htab_union_into).

Import Qz143c Qzf0d Qze97 Qzd65 Qz1396 Qz1433 Qzed2 Qz10e4 Qzd62.
Import Qz1458 Qz145d Qz662 Qz673.
Local Abbreviation setter := (function_body guestFn_htab_set).
Import Qz1787 Qz1395.
Theorem runtime_warm_insertion {F}(s t:state 64 F)bs tx msg fence first dst key value ret (owns:word 64->N->Prop):
owns bs 80 ->owns tx 72 ->owns fence(w2n first-w2n fence) ->
mapped s ->runtime_tables_owning s bs tx msg fence first owns ->
gas_cell s msg 152=Word dst ->
(forall h target,heap_ptr_at s h ->reusable_instance_ready s h target ->table_address target=dst ->instance_ready s h target) ->
owned_query 20 owns key ->has_word s(strlit "t")dst ->has_word s(strlit "key")key ->has_word s(strlit "value")value ->
evaluate(setter,s)=(Some(panSem.Return ret),t) ->
runtime_tables_owning t bs tx msg fence first owns /\
forall b len a,owns b len ->contained_word b len a ->memory t a=memory s a.
Proof.
intros BsOwn TxOwn FenceOwn M (hp & old & fresh & warm & Ptr & A & Max & BL & TL & MF & Fst & Limit & Bs & Ts & Block & Tx & Warm & Gr & ND & Bounds)
Slot Strong (Fit & Query) ArgD Key Val Run.
set(spec:=Build_record_table 152 20 24 4).
assert(Member:List.In spec message_access_rows)by(left;reflexivity).
destruct(row_binding_member s msg _ _ spec Warm Member)as(pre & target & post & WarmEq & ((_ & Dptr) & Dw & _)).
change(gas_cell s msg 152=Word(table_address target))in Dptr;change(table_bytes target=20)in Dw.
rewrite Slot in Dptr;injection Dptr as Di.
set(front:=(old++fresh)++pre).
assert(Eq:(old++fresh)++warm=front++target::post)by(unfold front;rewrite WarmEq;repeat rewrite <-app_assoc;reflexivity).
rewrite Eq in Gr,ND.
pose proof(Strong hp target Ptr (proj1(proj1 Gr target ltac:(apply in_elt))) (eq_sym Di))as Ready0.
assert(Q:forall x,query_words key(table_bytes target)x ->exists b len,other_segments owns(front++post)b len /\contained_word b len x).
{ rewrite Dw;intros x W;destruct(Query x W)as(b & len & O & Cell);exists b,len;exact(conj(or_introl O)Cell). }
destruct(mixed_ordered_insertion s t hp owns front target post key value ret M ltac:(congruence) Key Val ND Bounds Q ltac:(congruence) Ptr A Max Ready0 Gr Run)as(top & arrays & P & Al & Span & Origin & Ready & Group & Keep).
assert(W:forall b len a,owns b len ->contained_word b len a ->memory t a=memory s a)
by(intros b len a O Cell;exact(Keep b len a(or_introl O)Cell)).
split;[|exact W].
pose proof(proj1(evaluate_invariants _ _ _ _ Run))as Dom.
pose proof(block_set_names s t ret M Run)as Gl.
exists top,old,fresh,(pre++replace_arrays target arrays::post).
split;[exact P|split;[exact Al|split;[lia|split;[exact BL|split;[exact TL|split;[exact MF|split;[exact Fst|split;[lia|]]]]]]]].
split;[rewrite Gl by(cbn;tauto);exact Bs|split;[rewrite Gl by(cbn;tauto);exact Ts|]].
split.
- apply(transfer_table_bindings s t bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x C;apply(W bs 80 x);[exact BsOwn|exact C]]|exact Block].
intros row I;apply in_app_or in I as[I|[<-|[]]];[exact(planned_offsets _ _ block_rows_checked _ I)|reflexivity].
- split.
+apply(transfer_table_bindings s t tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x C;apply(W tx 72 x);[exact TxOwn|exact C]]|exact Tx].
intros row I;unfold tx_rows in I;cbn[List.In]in I;repeat destruct I as[<-|I];try contradiction;reflexivity || (vm_compute;discriminate).
+ split.
* apply(updated_row_bindings t msg _ pre target post arrays);rewrite <-WarmEq.
apply(transfer_table_bindings s t msg _ _ 176 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x [L U];apply(W fence(w2n first-w2n fence)x);[exact FenceOwn|unfold contained_word;lia]]|exact Warm].
intros row [<-|[<-|[]]];vm_compute;discriminate.
*
replace ((old++fresh)++(pre++replace_arrays target arrays::post))with(front++replace_arrays target arrays::post)by(unfold front;repeat rewrite <-app_assoc;reflexivity).
split;[exact Group|split;[rewrite map_app in ND|-*;exact ND|intros b len O;specialize(Bounds b len O);lia]].
Qed.
End Qz1e35.

Module Qz1e36.
Import Qz8b7.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import Qz102c Qzd5f Qzc08 Qzc09 Qzc06 Qz670 Qz184 Qz159 Qz4a Qzd5e Qzd5d Qz8c5 Qzc0c Qz6a8 Qzd60 Qz6a5 Qz6aa Qzd70 Qzd64 Qzd4 Qz18 Qz1e Qz81 Qze1 Qze3 Qz54 Qz2ac Qz1 Qz4f Qz3 Qz5 Qz17c Qze78 Qz8c2.
Open Scope N_scope.
Import Qz1438 Qz1157 Qz114d Qz1136 Qz114f Qz114e Qz111f Qz10e1 Qz107e Qz10e4 Qz1437.
Import alignment.
Local Abbreviation union_body := (function_body guestFn_htab_union_into).

Import Qz143e Qz143c Qzf0d Qze97 Qzd65 Qz1396 Qz1433 Qzed2 Qz10e4 Qzd62 Qz143f Qz118c Qz1395 Qz116d Qz118b.
Import Qz1458 Qz1787 Qz1573.
Local Abbreviation setter := (function_body guestFn_htab_set).
Import Qz662 Qz17c9 Qz16af Qz1788 Qz16ac.
Import Qz673 Qz116d Qz1573 Qz15bb Qz170b Qz170c Qz1e34 Qz15bc.
Theorem warm_directory_insertion {F}(s t:state 64 F)hp dir parts records zones msg warm dst key value ret owns:
catalog_directory s hp dir parts records zones ->aligned 3 hp ->w2n hp<=w2n heap_limit ->
List.Forall2(represents_block_row s msg)message_access_rows warm ->
reusable_instance_group s hp owns warm ->List.NoDup(map table_address warm) ->
catalog_warm_rows s hp parts records zones msg ->owns msg 176 ->
(forall b len,owns b len ->88<=w2n b /\24<=len /\w2n b+len<=w2n hp) ->
gas_cell s msg 152=Word dst ->
(forall row,List.In row warm ->table_address row=dst ->instance_ready s hp row) ->
owned_query 20 owns key ->mapped s ->has_word s(strlit "t")dst ->has_word s(strlit "key")key ->has_word s(strlit "value")value ->
evaluate(setter,s)=(Some(panSem.Return ret),t) ->
exists top later,let more:=external_regions parts hp top in
w2n hp<=w2n top /\directory_growth hp parts records zones more records zones /\catalog_directory t top dir more records zones /\
catalog_warm_rows t top more records zones msg /\List.Forall2(represents_block_row t msg)message_access_rows later /\
reusable_instance_group t top owns later /\forall b len a,owns b len ->contained_word b len a ->memory t a=memory s a.
Proof.
intros Dir A Max Bind Gr Unique Heat Msg Bounds Slot Strong (Fit & Query) M T K V Run.
pose proof(catalog_bound_warm_rows s hp parts records zones msg Heat warm Bind (fun r I=>proj1(proj1 Gr r I)))as Sep.
inversion Bind as[|spec item tail rest Fields Rest];subst.
destruct Fields as((_ & S) & Bytes & _);change(gas_cell s msg 152=Word(table_address item))in S;
change(table_bytes item=20)in Bytes;rewrite Slot in S;injection S as Addr.
assert(Ne:forall r,List.In r rest ->table_address item<>table_address r).
{ cbn[map]in Unique;apply List.NoDup_cons_iff in Unique as[NoDup RestUnique];intros r I E;apply NoDup;rewrite E;apply in_map;exact I. }
assert(Q:forall x,query_words key(table_bytes item)x ->exists b len,other_segments owns rest b len /\contained_word b len x).
{ rewrite Bytes;intros x W;destruct(Query x W)as(b & len & O & Cell);exists b,len;exact(conj(or_introl O)Cell). }
destruct(mixed_insert_preserves_directory s t hp owns item rest key value dir parts records zones ret M ltac:(congruence) K V Q ltac:(congruence)
Ne Bounds Dir A Max (Strong item(or_introl eq_refl)(eq_sym Addr)) Gr Sep Run)
as(top & arrays & Ptr & Al & Span & Final & Growth & New & Group & SepNew & ReadCells & Keep).
assert(WordFrame:forall b len a,owns b len ->contained_word b len a ->memory t a=memory s a)
by(intros b len a O Cell;exact(Keep b len a(or_introl O)Cell)).
pose proof(proj1(evaluate_invariants _ _ _ _ Run))as Dom.
assert(B:List.Forall2(represents_block_row t msg)message_access_rows(replace_arrays item arrays::rest)).
{ apply(updated_row_bindings t msg _ [] item rest arrays).
apply(transfer_table_bindings s t msg _ _ 176 ltac:(pose proof(Bounds _ _ Msg);pose proof(w2n_lt hp);lia));[|exact(conj Dom(fun a=>WordFrame msg 176 a Msg))|exact Bind].
intros row [<-|[<-|[]]];vm_compute;discriminate. }
exists top,(replace_arrays item arrays::rest);cbv zeta.
split;[lia|split;[exact Growth|split;[exact Final|split;[|exact(conj B(conj Group WordFrame))]]]].
split;[exact(catalog_protected_region_after_growth hp _ _ _ _ _ _ _ _ (proj1 Heat) (proj2(proj2(Bounds _ _ Msg))) Growth)|].
exists(replace_arrays item arrays::rest);split;[exact B|intros r I;exact(conj(proj1(proj1 Group r I))(SepNew r I))].
Qed.
End Qz1e36.

Module Qz1e37.
Import list.
Import pan_commonProps.
Import Qz8b7.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import Qz102c Qzd5f Qzc08 Qzc09 Qzc06 Qz670 Qz184 Qz159 Qz4a Qzd5e Qzd5d Qz8c5 Qzc0c Qz6a8 Qzd60 Qz6a5 Qz6aa Qzd70 Qzd64 Qzd4 Qz18 Qz1e Qz81 Qze1 Qze3 Qz54 Qz2ac Qz1 Qz4f Qz3 Qz5 Qz17c Qze78 Qz8c2.
Open Scope N_scope.
Import Qz1438 Qz1157 Qz114d Qz1136 Qz114f Qz114e Qz111f Qz10e1 Qz107e Qz10e4 Qz1437.
Import alignment.
Local Abbreviation union_body := (function_body guestFn_htab_union_into).

Import Qz143e Qz143c Qzf0d Qze97 Qzd65 Qz1396 Qz1433 Qzed2 Qz10e4 Qzd62 Qz143f Qz118c Qz1395 Qz116d Qz118b.
Import Qz1458 Qz1787 Qz1573.
Local Abbreviation setter := (function_body guestFn_htab_set).
Import Qz662 Qz17c9 Qz16af Qz1788 Qz16ac.
Import Qz673 Qz116d Qz1573 Qz15bb Qz170b Qz170c Qz1e34 Qz15bc.
Import Qze99 Qz378.
Definition warm_insertion_regions (owns:word 64->N->Prop)msg old fresh index b n:=
owns b n \/(b=msg /\n=176) \/instance_segments index b n \/exists r,List.In r(old++fresh) /\instance_segments r b n.

Theorem warm_insertion_regions_ready {F}(s:state 64 F)hp bs tx msg fence first old fresh index owns:
runtime_tables_owning s bs tx msg fence first owns ->heap_ptr_at s hp ->
owns fence(w2n first-w2n fence) ->index_message_separation s msg ->
FLOOKUP(globals s)(builder_index_name false)=Some(ValWord(table_address index)) ->instance_ready s hp index ->
List.Forall2(represents_block_row s bs)(block_rows++[account_index_table])old ->
List.Forall2(represents_block_row s tx)tx_rows fresh ->
(forall r,List.In r(old++fresh) ->reusable_instance_ready s hp r) ->
let extended:=warm_insertion_regions owns msg old fresh index in
(forall b n,extended b n ->88<=w2n b /\24<=n /\w2n b+n<=w2n hp) /\
exists warm,List.Forall2(represents_block_row s msg)message_access_rows warm /\
List.NoDup(map table_address warm) /\reusable_instance_group s hp extended warm.
Proof.
intros(h & os & fs & warm & Ptr & A & Max & BL & TL & MF & Fst & Limit & Bs & Ts & Block & Tx & Warm & Gr & ND & Bounds)
Hp Fence IX Name Ready B T Checked extended.
unfold heap_ptr_at in Ptr,Hp;rewrite Hp in Ptr;injection Ptr as <-.
assert(OS:old=os).
{ apply(reusable_bound_rows_agree s hp hp bs _ _ _ B Block);intros r I;
[apply Checked;apply in_or_app;auto|apply(proj1(proj1 Gr r(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_introl I))))))]. }
assert(FS:fresh=fs).
{ apply(reusable_bound_rows_agree s hp hp tx _ _ _ T Tx);intros r I;
[apply Checked;apply in_or_app;auto|apply(proj1(proj1 Gr r(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_intror I))))))]. }
subst os fs;rewrite map_app in ND.
pose proof(Bounds _ _ Fence)as(F0 & F1 & F2).
split.
- intros b len [O|[(-> & ->)|[Ix|(q & Q & Seg)]]].
+ exact(Bounds b len O).
+ lia.
+ destruct Ready as(Base & Width & Wide & Live);exact(table_contents_segments _ _ _ _ _ _ Live Base Wide b len Ix).
+ destruct(Checked q Q)as(Base & Width & Wide & Live);exact(reusable_table_contents_segments _ _ _ _ _ _ Live Base Wide b len Seg).
- exists warm;split;[exact Warm|split;[exact(NoDup_app_remove_l _ _ ND)|]].
assert(Inside:forall q,List.In q warm ->List.In q((old++fresh)++warm))by(intros;apply in_or_app;auto).
split;[|intros r q I J Ne;exact(proj2 Gr r q(Inside r I)(Inside q J)Ne)].
intros r I;destruct(proj1 Gr r(Inside r I))as(Rdy & Away).
split;[exact Rdy|intros b len p bytes [O|[(-> & ->)|[Ix|(q & Q & Seg)]]] Part].
+ exact(Away b len p bytes O Part).
+ pose proof(Away fence(w2n first-w2n fence)p bytes Fence Part);unfold segment_apart in *;lia.
+ exact(proj2(IX hp index Hp Name Ready b len Ix) warm r p bytes Warm I Rdy Part).
+ assert(Ne:table_address r<>table_address q).
{ intro E;apply(NoDup_app_disj (map table_address(old++fresh))(map table_address warm) ND (table_address q));
[apply in_map;exact Q|rewrite <-E;apply in_map;exact I]. }
apply(proj2 Gr r q(Inside r I)(in_or_app _ _ _(or_introl Q))Ne b len p bytes Seg Part).
Qed.
End Qz1e37.

Module Qz1e38.
Import Base.
Import words alignment.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import Qz102b Qzc08 Qzd5f Qz673 Qz65a Qz653 Qzc06 Qz670 Qz18 Qz1e Qz81 Qze1 Qze3 Qz54 Qz2ac Qz1 Qz4f Qz159 Qz3 Qz5.
Open Scope N_scope.
Local Abbreviation union_body := (function_body guestFn_htab_union_into).
Local Abbreviation setter := (function_body guestFn_htab_set).
Import Qz1439 Qz143a Qze97 Qz1431.
Import Qz143b.
Import Qz143c Qz662.
Import Qz1832 Qzebc Qz66e Qzeb3.

(* mixed_ordered_insertion through the linked resident insertion: truncate_row in and out, resident query instead of owned query. *)
Theorem mixed_ordered_insertion_linked {F}(s t:state 64 F)hp owns pre dst post key value rv:
mapped s ->has_word s(strlit "t")(table_address dst) ->has_word s(strlit "key")key ->has_word s(strlit "value")value ->
List.NoDup(map table_address(pre++dst::post)) ->
(forall b n,owns b n ->88<=w2n b /\24<=n /\w2n b+n<=w2n hp) ->
resident_table_query(table_address dst)hp(array_keys(table_arrays_at dst))(array_nodes(table_arrays_at dst))(array_order(table_arrays_at dst))
(array_capacity(table_arrays_at dst))(table_stride dst)key(table_bytes dst) ->
heap_ptr_at s hp ->aligned 3 hp ->w2n hp<=w2n heap_limit ->truncate_row s hp dst ->
reusable_instance_group s hp owns(pre++dst::post) ->evaluate(setter,s)=(Some(panSem.Return rv),t) ->
exists top arrays,heap_ptr_at t top /\aligned 3 top /\w2n hp<=w2n top<=w2n heap_limit /\
(replace_arrays dst arrays=dst \/w2n hp<=w2n(array_keys arrays)) /\
truncate_row t top(replace_arrays dst arrays) /\reusable_instance_group t top owns(pre++replace_arrays dst arrays::post) /\
forall b len x,other_segments owns(pre++post)b len ->contained_word b len x ->memory t x=memory s x.
Proof.
intros M T K V ND Bounds Rq H Al Max Row G Run.
assert(Ne:forall q,List.In q(pre++post) ->table_address dst<>table_address q).
{ intros q I E;rewrite map_app in ND;cbn[map]in ND.
apply(List.NoDup_remove_2 (map table_address pre)(map table_address post)(table_address dst) ND);rewrite <-map_app,E;apply in_map;exact I. }
pose proof(reusable_rows_by_membership s hp owns _ (dst::pre++post)
(fun r=>proj2(middle_members pre post dst r)) G)as Group.
destruct(insert_linked_row_resident s t hp owns dst(pre++post)key value rv Row Group Ne Bounds Rq H Al Max M T K V Run)
as(top & arrays & P & A & Span & Origin & New & Rows & Frame).
exists top,arrays;refine(conj P(conj A(conj Span(conj Origin(conj New(conj _ Frame)))))).
exact(reusable_rows_by_membership t top owns _ _ (fun r=>proj1(middle_members pre post (replace_arrays dst arrays)r)) Rows).
Qed.
End Qz1e38.

Module Qz1e39.
Import Qz8b7.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import Qz102c Qzd5f Qzc08 Qzc09 Qzc06 Qz670 Qz184 Qz159 Qz4a Qzd5e Qzd5d Qz8c5 Qzc0c Qz6a8 Qzd60 Qz6a5 Qz6aa Qzd70 Qzd64 Qzd4 Qz18 Qz1e Qz81 Qze1 Qze3 Qz54 Qz2ac Qz1 Qz4f Qz3 Qz5 Qz17c Qze78 Qz8c2.
Open Scope N_scope.
Import Qz1438 Qz1157 Qz114d Qz1136 Qz114f Qz114e Qz111f Qz10e1 Qz107e Qz10e4 Qz1437.
Import alignment.
Local Abbreviation union_body := (function_body guestFn_htab_union_into).

Import Qz143e Qz143c Qzf0d Qze97 Qzd65 Qz1396 Qz1433 Qzed2 Qz10e4 Qzd62 Qz143f Qz118c Qz1395 Qz116d Qz118b.
Import Qz1458 Qz1787 Qz1573.
Local Abbreviation setter := (function_body guestFn_htab_set).
Import Qz662 Qz17c9 Qz16af Qz1788 Qz16ac.
Import Qz673 Qz116d Qz1573 Qz15bb Qz170b Qz170c Qz1e34 Qz15bc.
Import words alignment.
Import Qz1436 Qzd5f Qzc08 Qzc06 Qz670 Qz114b Qz114a Qz114d Qz111f Qz1147 Qz114f Qz1136 Qz1104 Qz1103 Qz1437 Qz17c Qz18 Qz1e Qz5 Qz3 Qz81 Qze1 Qz1 Qz159 Qz4f Qz2ac Qze3.
Import Qz1438 Qz143b Qze97.
Import Qz1439 Qz662 Qz1101.
Import Qz1571 Qz1830 Qzebc.
Import Parameters.
Import Qzc08 Qze97 Qze98 Qzc06 Qz10ed Qzc07 Qz10e4 Qze99 Qz662 Qz663 Qz670 Qz159 Qz81 Qzd4 Qz4f Qz184 Qze3 Qz54 Qz18 Qz1e Qz5 Qz3 Qz1 Qz378.
Import Qz1378 Qzed5 Qzefe Qz11a9 Qz1570 Qz671 Qz672 Qz5ad Qze96 Qzf79.
Import Qz1830.
Import Qz1831.
Import Qz1832 Qzebc Qz66e Qzeb3.

(* warm_directory_insertion through the linked resident insertion: no owned-query premise; exports read-piece frame and relocation origin. *)
Theorem warm_directory_insertion_linked {F}(s t:state 64 F)hp dir parts records zones msg warm dst key value ret owns:
catalog_directory s hp dir parts records zones ->aligned 3 hp ->w2n hp<=w2n heap_limit ->
List.Forall2(represents_block_row s msg)message_access_rows warm ->
reusable_instance_group s hp owns warm ->List.NoDup(map table_address warm) ->
catalog_warm_rows s hp parts records zones msg ->owns msg 176 ->
(forall b len,owns b len ->88<=w2n b /\24<=len /\w2n b+len<=w2n hp) ->
gas_cell s msg 152=Word dst ->
(forall row,List.In row warm ->table_address row=dst ->truncate_row s hp row /\
resident_table_query(table_address row)hp(array_keys(table_arrays_at row))(array_nodes(table_arrays_at row))(array_order(table_arrays_at row))
(array_capacity(table_arrays_at row))(table_stride row)key(table_bytes row)) ->mapped s ->has_word s(strlit "t")dst ->has_word s(strlit "key")key ->has_word s(strlit "value")value ->
evaluate(setter,s)=(Some(panSem.Return ret),t) ->
exists top later,let more:=external_regions parts hp top in
w2n hp<=w2n top /\directory_growth hp parts records zones more records zones /\catalog_directory t top dir more records zones /\
catalog_warm_rows t top more records zones msg /\List.Forall2(represents_block_row t msg)message_access_rows later /\
reusable_instance_group t top owns later /\(forall b len a,owns b len ->contained_word b len a ->memory t a=memory s a) /\
(forall b len a,directory_read_piece s hp dir parts records zones b len ->contained_word b len a ->memory t a=memory s a) /\
(exists item arrays rest,warm=item::rest /\later=replace_arrays item arrays::rest /\table_address item=dst /\
(replace_arrays item arrays=item \/w2n hp<=w2n(array_keys arrays))).
Proof.
intros Dir A Max Bind Gr Unique Heat Msg Bounds Slot Strong M T K V Run.
pose proof(catalog_bound_warm_rows s hp parts records zones msg Heat warm Bind (fun r I=>proj1(proj1 Gr r I)))as Sep.
inversion Bind as[|spec item tail rest Fields Rest];subst.
destruct Fields as((_ & S) & Bytes & _);change(gas_cell s msg 152=Word(table_address item))in S;
change(table_bytes item=20)in Bytes;rewrite Slot in S;injection S as Addr.
assert(Ne:forall r,List.In r rest ->table_address item<>table_address r).
{ cbn[map]in Unique;apply List.NoDup_cons_iff in Unique as[NoDup RestUnique];intros r I E;apply NoDup;rewrite E;apply in_map;exact I. }
destruct(Strong item(or_introl eq_refl)(eq_sym Addr))as(TrI & Rq).
destruct(linked_insert_preserves_directory_resident s t hp owns item rest key value dir parts records zones ret M ltac:(congruence) K V Rq
Ne Bounds Dir A Max TrI Gr Sep Run)
as(top & arrays & Ptr & Al & Span & Origin & Final & Growth & New & Group & SepNew & ReadCells & Keep).
assert(WordFrame:forall b len a,owns b len ->contained_word b len a ->memory t a=memory s a)
by(intros b len a O Cell;exact(Keep b len a(or_introl O)Cell)).
pose proof(proj1(evaluate_invariants _ _ _ _ Run))as Dom.
assert(B:List.Forall2(represents_block_row t msg)message_access_rows(replace_arrays item arrays::rest)).
{ apply(updated_row_bindings t msg _ [] item rest arrays).
apply(transfer_table_bindings s t msg _ _ 176 ltac:(pose proof(Bounds _ _ Msg);pose proof(w2n_lt hp);lia));[|exact(conj Dom(fun a=>WordFrame msg 176 a Msg))|exact Bind].
intros row [<-|[<-|[]]];vm_compute;discriminate. }
exists top,(replace_arrays item arrays::rest);cbv zeta.
split;[lia|split;[exact Growth|split;[exact Final|split;[|exact(conj B(conj Group(conj WordFrame(conj ReadCells(ex_intro _ item(ex_intro _ arrays(ex_intro _ rest(conj eq_refl(conj eq_refl(conj(eq_sym Addr)Origin))))))))))]]]].
split;[exact(catalog_protected_region_after_growth hp _ _ _ _ _ _ _ _ (proj1 Heat) (proj2(proj2(Bounds _ _ Msg))) Growth)|].
exists(replace_arrays item arrays::rest);split;[exact B|intros r I;exact(conj(proj1(proj1 Group r I))(SepNew r I))].
Qed.
End Qz1e39.

Module Qz1e3a.
Import Qz8b7.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import Qz102c Qzd5f Qzc08 Qzc09 Qzc06 Qz670 Qz184 Qz159 Qz4a Qzd5e Qzd5d Qz8c5 Qzc0c Qz6a8 Qzd60 Qz6a5 Qz6aa Qzd70 Qzd64 Qzd4 Qz18 Qz1e Qz81 Qze1 Qze3 Qz54 Qz2ac Qz1 Qz4f Qz3 Qz5 Qz17c Qze78 Qz8c2.
Open Scope N_scope.
Import Qz1438 Qz1157 Qz114d Qz1136 Qz114f Qz114e Qz111f Qz10e1 Qz107e Qz10e4 Qz1437.
Import alignment.
Local Abbreviation union_body := (function_body guestFn_htab_union_into).

Import Qz143c Qzf0d Qze97 Qzd65 Qz1396 Qz1433 Qzed2 Qz10e4 Qzd62.
Import Qz1458 Qz145d Qz662 Qz673.
Local Abbreviation setter := (function_body guestFn_htab_set).
Import Qz1787 Qz1395.
Import Qz1e38 Qz1832 Qzebc Qz66e Qzeb3.

(* runtime_warm_insertion through the linked resident insertion: no owned-query premise; exports the moved target row and its origin. *)
Theorem runtime_warm_insertion_linked {F}(s t:state 64 F)bs tx msg fence first dst key value ret (owns:word 64->N->Prop):
owns bs 80 ->owns tx 72 ->owns fence(w2n first-w2n fence) ->
mapped s ->runtime_tables_owning s bs tx msg fence first owns ->
gas_cell s msg 152=Word dst ->
(forall h target,heap_ptr_at s h ->reusable_instance_ready s h target ->table_address target=dst ->truncate_row s h target /\
resident_table_query(table_address target)h(array_keys(table_arrays_at target))(array_nodes(table_arrays_at target))(array_order(table_arrays_at target))
(array_capacity(table_arrays_at target))(table_stride target)key(table_bytes target)) ->has_word s(strlit "t")dst ->has_word s(strlit "key")key ->has_word s(strlit "value")value ->
evaluate(setter,s)=(Some(panSem.Return ret),t) ->
runtime_tables_owning t bs tx msg fence first owns /\
(forall b len a,owns b len ->contained_word b len a ->memory t a=memory s a) /\
(exists hp top target arrays,heap_ptr_at s hp /\reusable_instance_ready s hp target /\heap_ptr_at t top /\table_address target=dst /\
truncate_row t top(replace_arrays target arrays) /\(replace_arrays target arrays=target \/w2n hp<=w2n(array_keys arrays))).
Proof.
intros BsOwn TxOwn FenceOwn M (hp & old & fresh & warm & Ptr & A & Max & BL & TL & MF & Fst & Limit & Bs & Ts & Block & Tx & Warm & Gr & ND & Bounds)
Slot Strong ArgD Key Val Run.
set(spec:=Build_record_table 152 20 24 4).
assert(Member:List.In spec message_access_rows)by(left;reflexivity).
destruct(row_binding_member s msg _ _ spec Warm Member)as(pre & target & post & WarmEq & ((_ & Dptr) & Dw & _)).
change(gas_cell s msg 152=Word(table_address target))in Dptr;change(table_bytes target=20)in Dw.
rewrite Slot in Dptr;injection Dptr as Di.
set(front:=(old++fresh)++pre).
assert(Eq:(old++fresh)++warm=front++target::post)by(unfold front;rewrite WarmEq;repeat rewrite <-app_assoc;reflexivity).
rewrite Eq in Gr,ND.
pose proof(proj1(proj1 Gr target ltac:(apply in_elt)))as RdT.
destruct(Strong hp target Ptr RdT(eq_sym Di))as(Row0 & Rq).
destruct(mixed_ordered_insertion_linked s t hp owns front target post key value ret M ltac:(congruence) Key Val ND Bounds Rq Ptr A Max Row0 Gr Run)as(top & arrays & P & Al & Span & Origin & Ready & Group & Keep).
assert(W:forall b len a,owns b len ->contained_word b len a ->memory t a=memory s a)
by(intros b len a O Cell;exact(Keep b len a(or_introl O)Cell)).
split;[|split;[exact W|exists hp,top,target,arrays;exact(conj Ptr(conj RdT(conj P(conj(eq_sym Di)(conj Ready Origin)))))]].
pose proof(proj1(evaluate_invariants _ _ _ _ Run))as Dom.
pose proof(block_set_names s t ret M Run)as Gl.
exists top,old,fresh,(pre++replace_arrays target arrays::post).
split;[exact P|split;[exact Al|split;[lia|split;[exact BL|split;[exact TL|split;[exact MF|split;[exact Fst|split;[lia|]]]]]]]].
split;[rewrite Gl by(cbn;tauto);exact Bs|split;[rewrite Gl by(cbn;tauto);exact Ts|]].
split.
- apply(transfer_table_bindings s t bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x C;apply(W bs 80 x);[exact BsOwn|exact C]]|exact Block].
intros row I;apply in_app_or in I as[I|[<-|[]]];[exact(planned_offsets _ _ block_rows_checked _ I)|reflexivity].
- split.
+apply(transfer_table_bindings s t tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x C;apply(W tx 72 x);[exact TxOwn|exact C]]|exact Tx].
intros row I;unfold tx_rows in I;cbn[List.In]in I;repeat destruct I as[<-|I];try contradiction;reflexivity || (vm_compute;discriminate).
+ split.
* apply(updated_row_bindings t msg _ pre target post arrays);rewrite <-WarmEq.
apply(transfer_table_bindings s t msg _ _ 176 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x [L U];apply(W fence(w2n first-w2n fence)x);[exact FenceOwn|unfold contained_word;lia]]|exact Warm].
intros row [<-|[<-|[]]];vm_compute;discriminate.
*
replace ((old++fresh)++(pre++replace_arrays target arrays::post))with(front++replace_arrays target arrays::post)by(unfold front;repeat rewrite <-app_assoc;reflexivity).
split;[exact Group|split;[rewrite map_app in ND|-*;exact ND|intros b len O;specialize(Bounds b len O);lia]].
Qed.
End Qz1e3a.

Module Qz1e3b.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import SourceSemantics Parameters.
Import Qz1d1d Qz19a9 Qzd5b Qzc08 Qzc09 Qzc06 Qz670 Qz19d2 Qz1 Qz1c6 Qz4f Qz159 Qz1d1c Qzd4 Qz18 Qz81 Qz16b8 Qzebc Qz6a4 Qz473 Qze05 Qz8a9 Qz318 Qz5 Qz3.
Import extra.
Import panLang.
Import panSem panProps.
Import lemmas.
Import Qz5 Qz3 Qz159 Qz4f Qz18 Qz55 Qz54 Qz81 Qz16b8 Qz19a8 Qzefe Qzebc Qzc08 Qz670 Qz123d Qz1c6 Qzfbb Qzd4 Qz1 Qz4a Qz16fc.
Import Qz11ab Qzef0 Qzeed.
Import Qz6a8 Qz6aa.
Import alignment.
Import Qz6a4 Qz8f2.
Import Qzd5d.
Import Qz8b8.
Import Qz957.
Import Qz5d5 Qzaff Qz4a Qzb00 Qzaea.
Import words.
Import Qz5 Qz3 Qz81 Qze1 Qze0 Qz5bf Qz17c Qz3ad Qz5c0 Qz317 Qz600 Qz5fa Qz5ff Qz382 Qz3b3 Qz1 Qz3ab Qz333 Qz3ac ProtectedGlobal Qz6ac Qz628 Qz318.
Import Parameters.
Import Qz6ad Qz876 Qz877 Qz32b Qz330 Qz88f Qz8f Qz173 Qz7 Qz55 Qz8c Qz18.
Import Qze3 Qz4ff Qz32a Qz890 Qz8b9 Qz8d0 Qz4a6 Qz4a5 Qz4f9 Qz3b8 Qz1e Qzf7 Qz159 Qz4f Qz31e Qz2db.
Import SourceSemantics.
Import Qz23 Qz453 Qz8d4 Qz6aa Qz6a4 Qz6a6 Qz6a5 Qz184 Qz64a Qz1e Qz874.
Import Qz8cb Qz8dd Qz676.
Import Qz8de.
Import Qz450 Qzd4 Qz1 Qz67 Qz8c Qz8ec Qz8eb.
Import Qz8f3 Qz8ea Qz32a Qz876 Qz8e6 Qz32b Qz7c5 Qz8f4 Qz362 Qz883 Qz44a Qz2ac Qz173 Qze6 Qz55.
Import Qz8fd Qz8fe Qz8ff Qz8f6.
Import Qzae4 Qzae5.
Import Qzb01 Qzae6.
Import Qzb02 Qzb03 Qzb1d Qzb5f Qzb9c Qzb1e Qzb5c Qzb5b Qz82c Qz908 Qz44f.
Import Qzb9d Qzba0.
Import Qz31b Qzc4a Qzc53 Qzc54.
Import Qzc55 Qzc7f Qzc80 Qzc75 Qz1c6.
Import Qzc81 Qzc87 Qzc85 Qzc88 Qz624 Qz8f.
Import Qzcab Qzcac Qzc77 Qzc63 Qzc60 Qzfc Qz2e9 Qz4fa Qz4ff Qzc49 Qz63 Qz17c.
Import Qzcad Qz1c2 Qz8f5.
Import Qzcb0 Qzcaf Qz1c3 Qzcb3 Qzcb8.
Import Qzcb9 Qzd1f Qzd20 Qzd21 Qzd22 Qzd23.
Import Qzd45 Qzd43 Qzd41 Qzd46.
Import Qzd57 Qzd58 Qzcc1 Qzcc3 Qzcc2 Qz54.
Import Qz8f2 Qzc0b.
Import Qzd59 Qzc08 Qzcca Qzcb7 Qzd5a Qzd4f Qzd52.
Import Qzc09 Qz8c5 Qzd5b Qz5ad Qzc06.
Import Qzd5c Qzd5e Qzd60.
Import Qzd61 Qzd62 Qzd64.
Import Qze96.
Import Qz6f5 Qzeb3 Qzebc Qzeb2 Qzc0c Qzd65 Qze97 Qz159 Qz4a Qz508.
Import Qzed3 Qzef0 Qzeef Qzef5 Qze99 Qz670.
Import Qzef6 Qzde.
Import Qz1344 Qzed2 Qzf0c Qzf21 Qzf45.
Import Qz1d96 Qz19a9 Qz1345.
Import asm.
Import Qz1024 Qz102a Qz3ae Qz332 Qz318 Qz7c1 Qzc54 Qz3ab Qz11ed Qz382 Qz17a.
Import list.
Import alist.
Import Base.
Import Qz3 Qz5 Qz1 Qz2c8 Qz2b5 Qz17b Qz2c Qz899 Qz8b0 Qz378 Qz101d Qzde.
Import Qz4a Qzd4 Qz8b1 Qz8b5 Qz1bd Qz1da Qz1a9 Qz1b3 Qz81 Qz54 Qz8b6 Qzd65.
Import Qzd66 Qzddd Qz18 Qz17c ProtectedGlobal Qz159 Qz4f Qze3 Qzdde Qze65 Qz2ee Qz2c2.
Import Qz3c8 Qzc Qz10 Qz8c Qz190 Qz4c6 Qz473 Qze66 Qz4c0 Qz4b7.
Import Qze67 Qze6a Qze68 Qz173 Qz479 Qz31e Qze50 Qzdf7 Qz2ac Qz120 Qzdb Qze1.
Import Qze6b Qze6c Qz477 Qz55 Qze72 Qze73 Qze6f Qze71 Qz4f5 Qze8f Qze8e PlacedSites.
Import Qzfc7 Qzfc8 Qzfc9 Qz4c4 Qzf24 Qz60f Qz68 Qz149 Qz3d2 Qzfd3 RunInvCont Qzfca.
Import Qze89 Qzfcc SiteEm Qzfbe Qzfbd Qzfa9 Qzfaf Qzf98 Qzfbb.
Import Qzfbc Qzfa1 Qzfcf Qzfd4 Qzfd5 Qzfd1 Qz459 Qz458 Qz45c Qze82 Qze78 Qzfd6.
Import Qze79 HandlerFam3 Qzfd7 CoreSites2 Qzfa3 Qzfc3 Qze7a Qze7e Qze7d Qze77 CoreSites3.
Import Qz100d Qz17d Qz9d Qz1a8 Qz100e Qz63 Qz67 Qz2ef Qz100f Qzc14 Qz4f9 Qz1010.
Import Qzfb5 Qzfb4 Qzea Qzfab Qz18e Qzf9f Qzdd Qzf9e Qz1011 Qz1018 Qz1019 Qz101a.
Import Qz101c Qz418 Qz416 Qz414 Qz7 Qzfbf Qz1017 Qz4d Qz1c6 Qz101e Qz97d Qz101f.
Import Qz1020 Qz1021 Qz1022 Qz1023 Qz1029 Qz5ff Qz1114 Qz333 Qz3ad Qz2db Qz1e Qz3ac.
Import Qz319 Qz5be Qz11e9 Qz11df Qz11e0 Qz11e7 Qzdfc Qz3b7 Qz1009 Qz11ea Qzaa9.
Import Qzbcc Qzab2 Qz873 Qz874 Qz708 Qz82 Qzfda Qz1c3 Qz6fe Qzfdb.
Import Qzcef Qzfdd Qzfde Qzbce Qzab1 Qz150 Qz898 Qzcf0 Qz5c0 Qz44f.
Import Qz32a Qz23 Qz31b Qz31f Qz6ad Qzcfc Qz44a Qz45a Qzaac Qz3de Qz41a Qz64a.
Import Qz649 Qz629 Qz627 Qz3b3 Qz5f9 Qz317 Qz5fb Qz381 Qz8e9 Qzd03 Qz5bf.
Import Qzfe0 Qz5d5 Qz5bd Qz61c Qz630 Qz5fa Qz88f Qz5fc Qz316 Qz330.
Import Qz5fd Qz64e Qz389 Qz32b Qz329 Qze97 Qz62d Qz709 Qzaa7 Qz331 Qz600 Qz647.
Import Qzff0 Qzfef Qzff1 Qz16f Qz8f Qz5bb Qz697 Qzcf1 Qzab6 Qzfdc.
Import Qzfee Qzfe1 Qzef Qzd0 Qza1 Qzed Qzf0 Qzf1 Qz4c Qz42 Qzf2 Qz3a0.
Import Qzf3 Qz2c5 Qz4e8 Qz610 Qz2ec Qz3e4 Qze74 Qz88c Qze75 Qze76 Qze7f.
Import Qze80 Qz6b4 Qz456 Qz2df Qze83 Qze84 Qze87 Qze88 Qz2c4 Qzfa6 Qzd7b Qz2b8.
Import Qz304 Qzfa7 Qzfd0 Qzff2 Qzff8 Qzff9 LowCells Qzffa Qzffb Qzffe Qzfff Qzdbc.
Import Qz6f5 Qz1000 Qz1001 Qz1002 Qz4a2 Qz1003 Qz1007 Qz450 Qz4a6.
Import Qz4a5 Qz11eb Qz11ec Qz1004 Qz1006 Qzd75 Qz4a1 Qz1005 Qz11e8 Qz11e2 Qz8c7.
Import Qzcb7 Qzd5d Qzd64 Qzd5e Qz8b7 Qz8f2 Qz10d5 Qz679 Qzbfc Qz1197 Qz8b8 Qz906.
Import Qz1195 Qz1196 Qz8d7 Qz115c Qz116d Qz1136 Qzcca Qz876 Qz6ac Qzccc Qz10aa Qzd51.
Import Qz1191 Qz1194 Qzab5 Qz109b Qz1190 Qz118b Qz117f Qz1182 Qz1180 Qz114a Qz111f Qz1157.
Import Qz114e Qzdd7 Qz8c3 Qzdd9 Qzcdb Qz1099 Qz1181 Qzde2 Qzd60 Qz670 Qzd71 Qz8c5.
Import Qz6aa Qz6a5 Qzc0c Qze30 Qzf34 Qz118f Qzc08 Qz184 Qz662 Qz11e3 Qz957 Qzaff.
Import Qzb00 Qzaea Qze0 Qz628 Qz877 Qz4ff Qz890 Qz8b9 Qz8d0 Qz3b8 Qzf7 Qz453.
Import Qz8d4 Qz6a4 Qz6a6 Qz8cb Qz8dd Qz676 Qz8de Qz8ec Qz8eb Qz8f3 Qz8ea.
Import Qz8e6 Qz7c5 Qz8f4 Qz362 Qz883 Qze6 Qz8f5 Qz8fd Qz8fe Qz8ff Qz908 Qz8f6.
Import Qzae4 Qzae5 Qzb01 Qzae6 Qzb02 Qzb03 Qzb1d Qzb5f Qzb9c Qzb1e Qzb5c Qzb5b.
Import Qz82c Qzb9d Qzba0 Qzc4a Qzc53 Qzc55 Qzc7f Qzc80 Qzc75 Qzc49 Qzc81 Qzc87.
Import Qzc85 Qzc88 Qz624 Qzcab Qzcac Qzc77 Qzc63 Qzc60 Qzfc Qz2e9 Qz4fa Qzcad.
Import Qz1c2 Qzcb0 Qzcaf Qzcb3 Qzcb8 Qzcb9 Qzd1f Qzd20 Qzd21 Qzd22 Qzd23 Qzd45.
Import Qzd43 Qzd41 Qzd46 Qzd57 Qzd58 Qzcc1 Qzcc3 Qzcc2 Qzc0b Qzd59 Qzd5a Qzd4f.
Import Qzd52 Qzc09 Qzd5b Qz5ad Qzc06 Qz663 Qzc07 Qzd5f Qzd6f Qz6a8 Qzdda Qz455.
Import Qz2f2 Qz197 Qzcee Qzd14 Qzd13 Qzddb Qze2e Qz927 Qze2f Qz64 Qz11e4 Qz11e5.
Import Qz11e6 Qzde0.
Import Qz11ff.
Import panProps.
Import finite_map alist.
Import Qzff4 Qz11f2 Qz11f5 Qz11f4 Qz1200 Qz1201.
Import Qz1202 Qz11f6 Qz11f1 Qz1204 Qz1207 Qz1205 Qz1208.
Import Qzc74 Qz120b Qz11f7 Qz11f8 Qz11f9 Qz11fa.
Import Qze86 Qz11ef Qz11ee Qz11f0 Qz49e Qz11fb Qz75 Qz76 Qze43 Qz5f7 Qz11f3.
Import Qz87 Qz4e Qz334 Qz335 Qz40 Qz88 Qz11c Qz7b Qz336 Qz337.
Import Qz369 Qz7e Qz2d7 Qz2b0 Qz7c Qz2b1 Qz207 Qz7f Qz365 Qz175 Qzdf.
Import Qz393 Qz35d Qz364 Qz51 Qz65 Qz2 Qz394 Qz50 Qz395 Qz396.
Import Qz1c Qz26 Qz1c5 Qz398 Qz38b Qz30a Qzc3 Qz399 Qz79 Qz39a Qz39c.
Import Qz39b Qz39d Qz39e Qz39f Qz3a1 Qz3a2 Qz3a3 Qz3a4 Qz3a5 Qz35c Qz3a6 Qz3a9.
Import Qz93 Qz3e9 Qz3e8 Qz3ea Qz3eb Qz30f Qz309 Qz3ec Qz443 Qz446 Qz447.
Import Qz448 Qz449 Qz411 Qz440 Qz44e Qz44d Qz44b Qz2f0 Qz2f1 Qz313 Qz2f4 Qz2dc.
Import Qz2e0 Qz45b Qz45f Qz454 Qz1b4 Qz5d7 Qz32d Qz5d8 Qz5f6 Qz460.
Import Qze8b Qz481 Qz3e6 Qzff3 Qze4b Qzff6 Qzff7 Qz11fc Qz11fd Qz895 Qz1008 Qz11fe.
Import Qz466 Qz321 Qz326 Qz327 Qz328 Qz2ea Qze7 Qz3b5 Qz3b6 Qz3b9 Qz3ba.
Import Qz9f Qz3bc Qz4a0 Qz2e8 Qzf5 Qz74 Qz376 Qz385 Qz384 Qz4a7 Qz4a8 Qz8da.
Import Qz8be Qz8db Qz8bc Qz8cc Qz8ae Qz776 Qz2da Qz64f Qz320 Qzd76 Qzdc3.
Import Qz120c Qz1215.
Import Qz1206 Qzafc Qzaf9 Qz1209 Qz120a Qz1210 Qz1214 Qz1213 Qz4 Qz120f Qz120d.
Import Qz625 Qz204 Qz8 Qz38c Qz41b.
Import Qz121b Qz121a.
Import Parameters SourceSemantics.
Import option.
Import Qz1219 Qz1216 Qz1217 Qz1218 Qzc91 Qzc8f Qz2aa Qzc92 Qzc8d Qzc8e Qz171 Qz170.
Import Qz1c7 Qz38f Qz44 Qz43 Qzc8a Qz56 Qz13 Qzc90 Qz0 Qz28 Qz84 Qz12.
Import Qz2ab Qz4b4 Qzc8b Qzc8c Qz39 Qz3a.
Import Qz11c7 Qz96b Qz96c Qz8d4 Qz624 Qz120d Qz6ad Qz625 Qz121a Qz121c.
Import Qz8e8 Qz154 Qz62f Qz631 Qz632 Qz645 Qz646 Qz640 Qz5ae Qz158.
Import Qz189 Qz16b Qz648 Qz50e Qz607 Qz5af Qz54b Qz64b Qz64c Qz5b9 Qz64d Qz515.
Import Qz5b7 Qz653 Qz652 Qz654 Qz659 Qz65a Qz672 Qz66f Qz673.
Import Qz153 Qz674 Qz14e Qz521 Qz151 Qz527 Qz560 Qz585 Qz549 Qz535 Qz581 Qz51e.
Import Qz675 Qz691 Qz68f Qz683 Qz68b Qz692 Qz5ba Qz67a Qz693 Qz677 Qz6a3.
Import Qz6a2 Qz6a7 Qz6a9 Qz8d1 Qz8d2 Qz8d3 Qz88e Qz8df Qz96a.
Import Qz121d Qz121f Qzc85.
Import Qzc84 Qzcc7 Qzcc6 Qz121e.
Import Qz122a Qz1229.
Import Qz1228 Qz31a Qz31c Qz31d Qz49 Qz1226 LinRel Qz1225 Qz1220 Qz1221 Qz1222 LinDom.
Import Qz363 Qzc9 Qz1227.
Import Qz122b Qz1230 Qz124a Qz1249 Qz1210.
Import ZArith.
Import Qz1211 Qz1212 Qz122d Qz122e Qz122f Qz1239 Qz1233 Qz123f Qz1241 Qz123d Qz1232 Qz123b.
Import Qz123e Qz4f2 Qz623 Qzbcd Qz1245 Qz1244 RmdEffect ShaEffect.
Import Qz124b.
Import Qz1260 Qzca8 Qz121a Qz121d Qz121f Qzc85 Qz11f7.
Import Qz419 Qz124c Qz124f Qzbb3 Qzc82 Qz1251 Qz608 Qz1253 Qz1014 Qz1254 Qzfdf.
Import Qz1255 Qz1256 Qz1257 Qz125a Qzc94 Qzca9 Qz125b Qz125c Qzca7 Qz125d Qz125e.
Import Qz125f Qzc93 Qz1238 Qz1236 Qz1237 Qz122c Qz1235 Qzc9b Qz1261.
Import Qz1262 Qz1263 Qz1264 Qz1265 Qz1266 Qz1267 Qz126b Qz126d Qz126e Qz126f.
Import Qz1216 Qz1024 Qz1022 Qz101a Qzc14 Qz1010 Qz101e Qzff8.
Import Qz189 Qz187 Qze94 Qz155 Qz17e Qz16b Qz159 Qz184 Qz16c Qz167 Qz14e Qz153 Qzd4.
Import Qz629 Qz627 Qz2b5 Qz318 Qz17b Qze78.
Import Classical.

Import Qz81 Qz31e Qz1 Qzdca Qz4f Qz67 Qz7 Qz86 Qz16a Qzef Qz11fd Qz1011 Qz1262 Qz101e Qzc14 Qz49.

Import Qz41a Qz41b Qz416 Qz414 Qz44f.
Import Qz190 Qz18e Qz1018 Qz1017 Qz8c Qz17d Qz4f5.
Import Qz1381 Qz1380 Qz6aa.
Import Qz152d Qz1528 Qz1387 Qze77 Qz318 Qz382 Qz1384 Qz5 Qzdf7 Qz6ac.
Import Qz152e Qz1343 Qzf20 Qz152f Qz1530 Qz1385 Qz8f Qzef6 Qzf83 Qzf13 Qz9d Qz137b Qzf18.
Import Qz1531 Qz138a Qz1389 Qz1388 Qz126e Qz1218 Qz1270 Qz8b7 Qzdf2.
Import Qz1567 Qz1537 Qz1536 Qz1010 Qz40 Qz1560 Qz5f3 Qz155a Qz1558 Qz155c Qz2ac Qz1540.
Import Qz1382 Qz54.
Import Qzd5e Qzd5d.
Import Qzf0d Qzed2.
Import Qz156a.
Import Qz145e Qz679 Qz6a3.
Import Qzdd3 Qz1468 Qz1469 Qz146c Qzd54 Qz6ad Qz17c Qz1431 Qz146b Qz143c Qz18 Qz1c6 Qz1465.
Import Qz156d.
Import Qzf7b Qzf7d Qz10bf Qzf79.
Import Qz156f Qz154a.
Import Qz1663.
Import Qzc0c Qzef0.
Import Qz1665.
Import Qz156e Qz1378 Qz153e Qzed5.


Import Qz1669 Qz1667.

Import Qz166b Qz1664 Qz1550.
Import Qz1532 Qz155d.
Import Qz1671 Qz1672.
Import Qz1570 Qz1666 Qz66e.
Import Qz1674 Qzdcd Qz11b8.
Import Qz1675 Qz1677 Qz1533 Qzdcb Qz55.
Import Qz1668 Qze9f Qzeb3 Qze9a Qz378.
Import Qz1678 Qz1673 Qz166d Qz166c Qz1466.
Import Qz6a6 Qz6a5 Qz676 Qz8c5 Qz6a7.
Import Qz167a Qz156c Qz1569.
Import Qz1679 Qz1566 Qz1551 Qz1556 Qz167b Qz11fb Qz1383 Qz1568.
Import Qz166a Qz156b.
Import Qz167d Qz16b6 Qz16b5 Qzc08 Qz159 Qz1321 Qz1524 Qz1522 Qz1386 Qz1ba Qzd52.

Import Qzd66.
Import Qz670 Qze97 Qze96 Qze98.
Import Qzddd.
Import Qze99 Qzd60 Qz184 Qzd62 Qzd65 Qzd4 Qz4a.
Import Qz1345 Qzeed Qzebc Qz11ab Qzf0c Qz6f5 Qzde.
Import ffi.
Import Qzd65 Qzc09 Qz662 Qz2ef Qz1c5 Qza1 Qz1623 Qz1643 Qzd4 Qz3 Qz17c Qz1 Qz1393 Qz150 Qz676 Qz318 Qz19be Qz19c0 Qz19bf Qz19ce Qz19cc Qz44f Qz4a Qzc14 Qzd0 Qz3ac Qz333 Qz3ad Qz31b Qzc07 Qz5f3 Qz41a Qz184 Qze0 Qz18 Qz67 Qz14d3 Qzc0c Qz5bf Qz2ac Qz40 Qz673 Qz601 Qz13a3 Qz1c Qz64 Qz81 Qz6a4 Qz66f Qzf7 Qze3 Qz5 Qz74 Qz672 Qz600 Qz159 Qz173 Qz1615 Qz5bc Qz19cf Qz19d1 Qzf5 Qz14fd Qz4f.
Import Qz19d2 Qz1830 Qzebc Qz8f Qze97 Qzc08 Qz54 Qze96 Qzc06 Qz675 Qz158 Qzeb3 Qz670 Qz5ad Qze98 Qz1035 Qz1345.
Import Qz1e31 Qz16b9 Qz1e32 Qz1e33 Qz1321 Qzeed Qze99.

Import Qz19a9 Qzeff Qz1787 Qz107e.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.

(* The warm_address run keeps every high cell (>= heap_limit) and the bs/ts/builder index globals. *)
Theorem warm_address_frames {F}(s t:state 64 F) child r hp a ret:
mapped s ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord child) ->gas_cell s child 168=Word(table_address r) ->
has_word s(strlit "addr")a ->truncate_row s hp r ->heap_ptr_at s hp ->aligned 3 hp ->w2n hp<=w2n heap_limit ->
table_bytes r<=24 ->aligned 3 a ->w2n a+24<=w2n hp ->apart_from(fun b len=>b=a /\len=24)r ->
evaluate(function_body guestFn_warm_address,s)=(Some(panSem.Return ret),t) ->
(forall cell,w2n heap_limit<=w2n cell ->memory t cell=memory s cell) /\
(forall key,List.In key[strlit "bs";strlit "ts";builder_index_name false] ->FLOOKUP(globals t)key=FLOOKUP(globals s)key).
Proof.
intros M Ev Slot Ha Tr H Al Lim Bytes Aa Ka Ap Run.
destruct warm_address_facts as(Bd & Tset).
rewrite Bd in Run.
pose proof(fun Hf=>returning_sequence _ _ s t ret Hf Run)as RS;destruct(RS eq_refl)as(u & Call & Rt).
destruct(call_none _ _ s u Call)as(b & ls & rt & v & z & En & Body & Eu).
destruct(checked_scalar_call_argument s(strlit "htab_set")_ b ls rt _ _ _ 0%nat(strlit "t")
(panLang.Load One(Op asm.Add[Var Global(strlit "ev");panLang.Const(n2w 168)]))(proj1 M)En Tset eq_refl eq_refl)as(tab & -> & Etab & Ht).
destruct(checked_scalar_call_argument s(strlit "htab_set")_ _ ls rt _ _ _ 1%nat(strlit "key")(Var Local(strlit "addr"))(proj1 M)En Tset eq_refl eq_refl)
as(kw & _ & Ek & Hk).
destruct(checked_scalar_call_argument s(strlit "htab_set")_ _ ls rt _ _ _ 2%nat(strlit "value")(panLang.Const(n2w 1))(proj1 M)En Tset eq_refl eq_refl)
as(vw & _ & _ & Hv).
cbn[eval lookup_kvar]in Ek;unfold has_word in Ha;rewrite Ha in Ek;injection Ek as <-.
assert(Etr:tab=table_address r).
{ pose proof(load_glob_w s _ child 168 tab Ev Etab)as Sl;rewrite Slot in Sl;injection Sl as E0;exact(eq_sym E0). }
subst tab.
set(e2:=set_locals ls(dec_clock s))in *.
assert(Me2:mapped e2)by exact M.
assert(Tr2:truncate_row e2 hp r)by exact(truncate_row_data s e2 hp r eq_refl eq_refl eq_refl Tr).
assert(H2:heap_ptr_at e2 hp)by exact H.
pose proof(read_only_sound(fun _=>false)ltac:(intros f Bad;discriminate Bad)(panLang.Return(panLang.Const(n2w 0)))eq_refl u t _
ltac:(rewrite Eu;exact(eq_trans(evaluate_code_invariant _ _ _ _ Body)(proj1 M)))Rt)as Dt.
destruct(evaluate_invariants _ _ _ _ Body)as(Dz & _ & Bz & _).
destruct(evaluate_invariants _ _ _ _ Rt)as(Dt' & _ & Bt' & _).
assert(Mt:memory t=memory z)by(pose proof(f_equal fst Dt)as E0;cbn in E0;rewrite E0,Eu;reflexivity).
assert(Gt:globals t=globals z)by(pose proof(f_equal snd Dt)as E0;cbn in E0;rewrite E0,Eu;reflexivity).
assert(Dmt:memaddrs t=memaddrs s)by(rewrite Dt',Eu;exact Dz).
assert(Bmt:be t=be s)by(rewrite Bt',Eu;exact Bz).
split.
- intros cell Hc;rewrite Mt;exact(reusable_set_high e2 z hp r a vw v(proj1 Tr2)H2 Lim Me2 Ht Hk Hv Body cell Hc).
- intros key In;rewrite Gt;exact(block_set_names e2 z v Me2 Body key In).
Qed.

(* warm_address in the authorization loop keeps prep_links: the message warm row is replaced by the moved row in the runtime tables,
   +152 re-anchors on the moved row, +160 keeps its untouched peer row; the moved-row facts are exported. *)
Theorem warm_address_prep_links {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first child key written second pa pb ret:
let pair:=[auth_row written pa;auth_row second pb] in
mapped s ->frame_record child ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord child) ->
prep_links s bs pl rows n bo arr tx log builder msg fence first child ->(exists v,gas_cell s child 168=Word v) ->
has_word s(strlit "addr")key ->aligned 3 key ->
(forall hp r,heap_ptr_at s hp ->gas_cell s msg 152=Word(table_address r) ->reusable_instance_ready s hp r ->
w2n key+24<=w2n hp /\apart_from(fun c k=>c=key /\k=24)r /\instance_group s hp(below_owns prefix_base written)pair /\
(forall row,List.In row pair ->apart_from(instance_segments row)r)) ->
evaluate(function_body guestFn_warm_address,s)=(Some(panSem.Return ret),t) ->
exists hp stop moved,heap_ptr_at s hp /\heap_ptr_at t stop /\aligned 3 stop /\w2n hp<=w2n stop<=w2n heap_limit /\
gas_cell s msg 152=Word(table_address moved) /\truncate_row t stop moved /\instance_group t stop(below_owns prefix_base written)pair /\
(forall row,List.In row pair ->apart_from(instance_segments row)moved) /\
prep_links t bs pl rows n bo arr tx log builder msg fence first child.
Proof.
intros pair M Fr Ev(G & (C1 & C2) & L1 & L2)(v & V168)Key Ak KeyFacts Run.
destruct G as(hp & old & fresh & warm & Lay).
pose proof Lay as(H & Al & Lim & BsTx & TxF & FM & MF & FH & Bsg & Tsg & Bl & Tr & W & Gr & ND & Bnd).
inversion W as[|? a ? tl RA Rest];subst;inversion Rest as[|? b ? e RB End];subst;inversion End;subst.
destruct RA as((Da & Sa) & Wa & Ta),RB as((Db & Sb) & Wb & Tb).
change(gas_cell s msg 152=Word(table_address a))in Sa;change(gas_cell s msg 160=Word(table_address b))in Sb.
assert(Ia:List.In a((old++fresh)++[a;b]))by(apply in_or_app;right;cbn;tauto).
assert(Ib:List.In b((old++fresh)++[a;b]))by(apply in_or_app;right;cbn;tauto).
assert(Nab:table_address a<>table_address b).
{ rewrite map_app in ND;apply NoDup_app_remove_l in ND;cbn in ND;inversion ND as[|? ? Na _];intros E;apply Na;left;exact(eq_sym E). }
destruct(proj1 Gr a Ia)as(Ra & ApO).
pose proof(conj Ra(warm_link_instance s msg 152 hp a L1 Sa Ra))as TrA.
destruct(proj1 Gr b Ib)as(Rb & _).
pose proof(conj Rb(warm_link_instance s msg 160 hp b L2 Sb Rb))as TrB.
assert(Slot:gas_cell s child 168=Word(table_address a)).
{ unfold child_message_links,load_table in C1;unfold gas_cell in *;rewrite V168,Sa in C1;cbn in C1;subst v;exact V168. }
assert(Wb24:table_bytes a<=24)by(rewrite Wa;vm_compute;discriminate).
destruct(KeyFacts hp a H Sa Ra)as(Kh & ApK & Gp & PAp).
destruct(warm_address_pair_linked s t child a hp key written second pa pb ret M Ev Slot Key TrA H Al Lim Wb24 Ak Kh ApK Gp PAp Run)
as(stop & moved & Hs & Als & Sp & Ad & By & St & Tm & Gm & Pm & Xm & Keep & D & B).
destruct(warm_address_frames s t child a hp key ret M Ev Slot Key TrA H Al Lim Wb24 Ak Kh ApK Run)as(Hi & Gn).
assert(High:forall off,off=168 \/off=176 ->memory t(child+n2w off)%w=memory s(child+n2w off)%w).
{ intros off Off;apply Hi;pose proof(proj1 Fr)as Lw;change(w2n heap_limit<=w2n child)in Lw;pose proof(proj1(proj2 Fr))as Up;change(w2n child+280<=2965299200)in Up.
rewrite frame_slot_offset by(destruct Off as[-> | ->];change(dimword 64)with 18446744073709551616;lia);lia. }
set(owns:=message_table_regions bs pl rows n bo arr tx log builder fence first)in *.
assert(KeepB:forall b0 len x,88<=w2n b0 ->24<=len ->w2n b0+len<=w2n hp ->(forall c k,instance_segments a c k ->segment_apart b0 len c k) ->
contained_word b0 len x ->memory t x=memory s x).
{ intros b0 len x L0 L24 Lh Sep C;apply(Keep b0 len x L0 L24 Lh);[|exact C].
intros b' n0 c k(-> & ->)Sg;exact(Sep c k Sg). }
destruct(rt_member_replace s t bs pl rows n bo arr tx log builder msg fence first hp old fresh[a;b][]a moved stop Lay Gr(fun q m Q=>match Q with end)Ia
Hs Als Sp(Gn _(or_introl eq_refl))(Gn _(or_intror(or_introl eq_refl)))D B KeepB Ad By St(proj1 Tm)Xm)as(RMt & _).
destruct(Bnd fence(w2n first-w2n fence)(or_intror(conj eq_refl eq_refl)))as(F88 & F24 & Fh).
assert(MsgKeep:forall off,(off=152 \/off=160) ->memory t(msg+n2w off)%w=memory s(msg+n2w off)%w).
{ intros off Off;apply(KeepB fence(w2n first-w2n fence));[exact F88|exact F24|exact Fh| |].
- intros c k Sg;exact(ApO fence(w2n first-w2n fence)c k(or_intror(conj eq_refl eq_refl))Sg).
- unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt hp);destruct Off as[-> | ->];lia);destruct Off as[-> | ->];lia. }
assert(TrBt:truncate_row t stop b).
{ apply(truncate_row_mono t hp stop b);[|exact(proj1 Sp)].
apply(truncate_row_segments s t hp b TrB D B).
intros c k x Sg Cx.
destruct(reusable_table_contents_segments s hp _ _ _ _(proj2(proj2(proj2 Rb)))(proj1 Rb)(proj1(proj2(proj2 Rb)))c k Sg)as(C88 & C24 & Ch).
apply(KeepB c k x C88 C24 Ch);[|exact Cx].
intros c' k' Sa';exact(proj2 Gr a b Ia Ib Nab c k c' k' Sg Sa'). }
exists hp,stop,moved;split;[exact H|split;[exact Hs|split;[exact Als|split;[exact Sp|split;[rewrite Ad;exact Sa|split;[exact Tm|split;[exact Gm|split;[exact Pm|]]]]]]]].
split;[exact RMt|split].
- unfold child_message_links,load_table in *;rewrite(High 168),(High 176),(MsgKeep 152),(MsgKeep 160)by auto;exact(conj C1 C2).
- split.
+ exists stop,moved;split;[unfold gas_cell;rewrite(MsgKeep 152)by auto;rewrite Ad;exact Sa|exact Tm].
+ exists stop,b;split;[unfold gas_cell;rewrite(MsgKeep 160)by auto;exact Sb|exact TrBt].
Qed.
End Qz1e3b.

Module Qz1e3c.
Import Qz8b7.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import Qz102c Qzd5f Qzc08 Qzc09 Qzc06 Qz670 Qz184 Qz159 Qz4a Qzd5e Qzd5d Qz8c5 Qzc0c Qz6a8 Qzd60 Qz6a5 Qz6aa Qzd70 Qzd64 Qzd4 Qz18 Qz1e Qz81 Qze1 Qze3 Qz54 Qz2ac Qz1 Qz4f Qz3 Qz5 Qz17c Qze78 Qz8c2.
Import Qz1438 Qz1157 Qz114d Qz1136 Qz114f Qz114e Qz111f Qz10e1 Qz107e Qz10e4 Qz1437.
Import alignment.
Import Qz143e Qz143c Qzf0d Qze97 Qzd65 Qz1396 Qz1433 Qzed2 Qz10e4 Qzd62 Qz143f Qz118c Qz1395 Qz118b.
Import Qz1458 Qz1787.
Import Qz662 Qz17c9 Qz16af Qz1788 Qz16ac.
Import Qz673 Qz116d Qz1573 Qz15bb Qz170b Qz170c Qz1e34 Qz15bc.
Import Qz1e35 Qz1e36 Qz1e37.
Import words alignment.
Import Qz1436 Qzd5f Qzc08 Qzc06 Qz670 Qz114b Qz114a Qz114d Qz111f Qz1147 Qz114f Qz1136 Qz1104 Qz1103 Qz1437 Qz17c Qz18 Qz1e Qz5 Qz3 Qz81 Qze1 Qz1 Qz159 Qz4f Qz2ac Qze3.
Import Qz1438 Qz143b Qze97.
Import Qz1439 Qz662 Qz1101.
Import Qz1571 Qz1830 Qzebc.
Import Parameters.
Import Qzc08 Qze98 Qzc06 Qz10ed Qzc07 Qze99 Qz663 Qz670 Qz159 Qz81 Qzd4 Qz4f Qz184 Qze3 Qz54 Qz18 Qz1e Qz5 Qz3 Qz1 Qz378.
Import Qz1378 Qzed5 Qzefe Qz11a9 Qz1570 Qz671 Qz672 Qz5ad Qze96 Qzf79.
Import Qz1830.
Import Qz1831.

Import Qz143c Qzf0d Qze97 Qzd65 Qz1396 Qz1433 Qzed2 Qz10e4 Qzd62.
Import Qz1458 Qz145d Qz662 Qz673.
Import Qz1787 Qz1395.
Import Qz1e38 Qz1832 Qzebc Qz66e Qzeb3.
Import Qz1e39 Qz1e3a.
Import Qz1785 Qz1783 Qz118c.
Open Scope N_scope.
Local Abbreviation union_body := (function_body guestFn_htab_union_into).
Local Abbreviation setter := (function_body guestFn_htab_set).

(* registered_warm_insertion_linked threading the directory read cover X. *)
Theorem registered_warm_insertion_cover {F}(s t:state 64 F)(X:word 64->N->Prop)bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first dst key value ret owns:
read_covered_scan s bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns X ->
index_message_separation s msg ->owns bs 80 ->owns tx 72 ->owns fence(w2n first-w2n fence) ->
gas_cell s msg 152=Word dst ->
(forall h target,heap_ptr_at s h ->reusable_instance_ready s h target ->table_address target=dst ->truncate_row s h target /\
resident_table_query(table_address target)h(array_keys(table_arrays_at target))(array_nodes(table_arrays_at target))(array_order(table_arrays_at target))
(array_capacity(table_arrays_at target))(table_stride target)key(table_bytes target)) ->mapped s ->has_word s(strlit "t")dst ->has_word s(strlit "key")key ->has_word s(strlit "value")value ->
evaluate(setter,s)=(Some(panSem.Return ret),t) ->
(read_covered_scan t bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns X /\index_message_separation t msg) /\
(forall b len a,owns b len ->contained_word b len a ->memory t a=memory s a) /\
(exists hp top target arrays,heap_ptr_at s hp /\reusable_instance_ready s hp target /\heap_ptr_at t top /\table_address target=dst /\
truncate_row t top(replace_arrays target arrays) /\(replace_arrays target arrays=target \/w2n hp<=w2n(array_keys arrays))).
Proof.
intros(RunTables & Catalog) Index Bo To Fence Slot Strong M T K V Run.
destruct(runtime_warm_insertion_linked s t bs tx msg fence first dst key value ret owns Bo To Fence M RunTables Slot Strong T K V Run)as(Final & Frame & Moved).
split;[|exact(conj Frame Moved)].
set(extra:=fun (top:word 64) parts records zones=>(catalog_protected_region parts records zones packet bytes /\catalog_warm_rows t top parts records zones msg) /\
(forall b len,directory_read_piece t top dir parts records zones b len ->X b len)).
assert(After:packet_catalog_with t bs pl rows n bo arr tx log buf cell dir floor packet bytes
(fun h ps rs zs=>extra h ps rs zs /\index_message_separation t msg)).
{ destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
pose proof(block_set_names s t ret M Run (builder_index_name false) ltac:(cbn;tauto))as Global.
refine(transport_packet_catalog_fields s t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Catalog Dom Byte Global _).
intros hp parts records zones old fresh index Hp Name Ready Safe Apart Block Dir Regions Tx Group Sep ((Packet & Heat) & Cov).
destruct(warm_insertion_regions_ready s hp bs tx msg fence first old fresh index owns RunTables Hp Fence Index Name Ready Block Tx
(fun r I=>proj1(proj1 Group r I)))as(Bounds & warm & Bind & Unique & Gr).
set(ext:=warm_insertion_regions owns msg old fresh index)in *.
destruct RunTables as(h & os & fs & ws & H & A & Max & _);unfold heap_ptr_at in H,Hp;rewrite Hp in H;injection H as <-.
destruct(warm_directory_insertion_linked s t hp dir parts records zones msg warm dst key value ret ext Dir A Max Bind Gr Unique Heat
(or_intror(or_introl(conj eq_refl eq_refl))) Bounds Slot (fun row I=>Strong hp row Hp(proj1(proj1 Gr row I))) M T K V Run)
as(top & later & Grow & Step & EndDir & Heated & BoundRows & NewGroup & Keep & ReadCells & ExD).
exists top,(external_regions parts hp top),records,zones;split;[exact Grow|split;[exact Step|split;[exact EndDir|split]]].
- intros b len a Fields C;apply(Keep b len a);[|exact C].
destruct Fields as[(-> & ->)|[(-> & ->)|(r & [->|I] & Piece)]].
+ now left.
+ now left.
+ right;right;now left.
+ right;right;right;exists r;auto.
- split;[split;[exact(conj(proj1(registered_packet_after_growth s t hp top dir parts records zones _ _ _ packet bytes Dir Packet Step EndDir))Heated)|]|].
{ intros b0 l0 Piece;apply Cov;exact(directory_read_piece_origin s t hp top dir parts(external_regions parts hp top)records zones Dir
(fun b1 l1 P1 a1 C1=>ReadCells b1 l1 a1 P1 C1)b0 l0 Piece). }
refine(index_message_separation_from_rows t msg top index later _ _ BoundRows (fun r I=>proj1(proj1 NewGroup r I)) _).
+ now rewrite Global.
+ destruct Ready as(L & W & Wide & Live);split;[exact L|split;[exact W|split;[exact Wide|]]].
apply(table_contents_frame s t hp top _ _ _ (table_lanes index) _ Live Grow W eq_refl Dom Byte).
intros b len a Seg;apply(Keep b len a);right;right;now left.
+ intros b len Ix;split;[exact(proj1(Index hp index Hp Name Ready b len Ix))|].
intros r p bytes0 I Seg;exact(proj2(proj1 NewGroup r I)b len p bytes0(or_intror(or_intror(or_introl Ix)))Seg). }
destruct After as(h & ps & rs & zs & old & fresh & index & H & D & B & Tx & Group & Rdy & Sep & Name & Width & Start & Ready & Apart & Scratch & Safe & Floor & Bound & Regions & (Heated & IX) & Gap).
split;[split;[exact Final|]|exact IX].
exists h,ps,rs,zs,old,fresh,index;do 17(split;[assumption|]);exact(conj Heated Gap).
Qed.
End Qz1e3c.

Module Qz1e3d.
Import Qz8b7.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import Qz102c Qzd5f Qzc08 Qzc09 Qzc06 Qz670 Qz184 Qz159 Qz4a Qzd5e Qzd5d Qz8c5 Qzc0c Qz6a8 Qzd60 Qz6a5 Qz6aa Qzd70 Qzd64 Qzd4 Qz18 Qz1e Qz81 Qze1 Qze3 Qz54 Qz2ac Qz1 Qz4f Qz3 Qz5 Qz17c Qze78 Qz8c2.
Open Scope N_scope.
Import Qz1438 Qz1157 Qz114d Qz1136 Qz114f Qz114e Qz111f Qz10e1 Qz107e Qz10e4 Qz1437.
Import alignment.
Local Abbreviation union_body := (function_body guestFn_htab_union_into).

Import Qz143e Qz143c Qzf0d Qze97 Qzd65 Qz1396 Qz1433 Qzed2 Qz10e4 Qzd62 Qz143f Qz118c Qz1395 Qz116d Qz118b.
Import Qz1458 Qz1787 Qz1573.
Local Abbreviation setter := (function_body guestFn_htab_set).
Import Qz16af Qz1788 Qz16ac Qz178b.
Import Qz178c Qz177c Qz8d5 Qzde4 Qz1458 Qz6fe Qz54 Qz6a5 Qz1.
Import Qz17e8 Qzcdb Qz8d7.
Import SourceSemantics Parameters.
Import Qz17ea Qz17eb Qz17ec Qz927 Qz1c3 Qz8e9 Qz44f Qz23 Qz5d5 Qz8b8.
Theorem initialized_registered_prior_account input ctxt s0 k out s t lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop addr aw nib ret:
let owns:=add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start output_init out ->reached output_init out block_lookup_tail s ->
FLOOKUP(globals s)nibble_key=Some(ValWord nib) ->let lo:=N.max(w2n nib+64)(w2n sponge_frontier) in
lo<=w2n bs ->lo<=floor ->lo<=w2n arr+128 ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
registered_scan_tables s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns ->
has_word s(strlit "addr")addr ->gas_cell s tx 16=Word aw ->indexed_row_key s aw addr ->
evaluate(block_lookup_tail,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->
registered_scan_tables t bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns.
Proof.
intros owns D start Root At Nib lo L F I U P Init Arg Slot Row Run Cut.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
pose proof(reached_trans _ _ _ _ _ _ Root At)as Full.
apply(registered_prior_account block_lookup_tail s s t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop addr aw ret
(path_mapped _ _ _ _ M Full)(reached_root _ _)Init Arg Slot Row);[|exact Run].
intros u v r W Inv E.
assert(K:FLOOKUP(globals u)nibble_key=Some(ValWord nib)).
{ rewrite(output_descendant_nibble_origin input ctxt s0 k out u _ D Root(reached_trans _ _ _ _ _ _ At W)),
<-(output_descendant_nibble_origin input ctxt s0 k out s _ D Root At);exact Nib. }
pose proof(reached_return_time _ _ _ _ W)as Time;rewrite Run,E in Time;cbn[snd]in Time.
exact(account_witness_registered_tables input ctxt s0 k u v lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop nib r
D (reached_trans _ _ _ _ _ _ Full W) K L F I U P Inv E ltac:(lia)).
Qed.
End Qz1e3d.

Module Qz1e3e.
Import Qz8b7.
Import Qz8b8.
Import Qz957.
Import Qz5d5 Qzaff Qz4a Qzb00 Qzaea.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz81 Qze1 Qze0 Qz5bf Qz17c Qz3ad Qz5c0 Qz317 Qz600 Qz5fa Qz5ff Qz382 Qz3b3 Qz1 Qz3ab Qz333 Qz3ac ProtectedGlobal Qz6ac Qz628 Qz318.
Open Scope N_scope.

Import Parameters.
Import Qz6ad Qz876 Qz877 Qz32b Qz330 Qz88f Qz8f Qz173 Qz7 Qz55 Qz8c Qz18.
Import Qze3 Qz4ff Qz32a Qz890 Qz8b9 Qz8d0 Qz4a6 Qz4a5 Qz4f9 Qz3b8 Qz1e Qzf7 Qz159 Qz4f Qz31e Qz2db.
Import SourceSemantics.
Import Qz2ac Qz23 Qz453 Qz8d4 Qz6aa Qz6a4 Qz6a6 Qz6a5 Qz184 Qz64a Qz4a Qz44a Qz1e Qz874.
Import Qz8cb Qz8dd Qz676.
Local Opaque guestAst guest_table.
Import Qz8de.
Import lemmas.
Import Qz450 Qzd4 Qz1 Qz67 Qz8c Qz4a Qz8ec Qz8eb.
Import Qz8f3 Qz8ea Qz32a Qz876 Qz8e6 Qz32b Qz7c5 Qz8f4 Qz362 Qz883 Qz44a Qz2ac Qz173 Qze6 Qz55.
Import Qz8fd Qz8fe Qz8ff Qz8f6.
Import Qzae4 Qzae5.
Import Qzb01 Qzae6.
Import Qzb02 Qzb03 Qzb1d Qzb5f Qzb9c Qzb1e Qzb5c Qzb5b Qz82c Qz908 Qz44f.
Import Qzb9d Qzba0.
Import Qz31b Qzc4a Qzc53 Qzc54.
Import Qzc55 Qzc7f Qzc80 Qzc75 Qz1c6.
Import Qzc81 Qzc87 Qzc85 Qzc88 Qz624 Qz8f.
Import Qzcab Qzcac Qzc77 Qzc63 Qzc60 Qzfc Qz2e9 Qz4fa Qz4ff Qzc49 Qz63 Qz17c.
Import Qzcad Qz1c2 Qz8f5.
Import Qzcb0 Qzcaf Qz1c3 Qzcb3 Qzcb8.
Import Qzcb9 Qzd1f Qzd20 Qzd21 Qzd22 Qzd23.
Import Qzd45 Qzd43 Qzd41 Qzd46.
Import Qzd57 Qzd58 Qzcc1 Qzcc3 Qzcc2 Qz54.
Import Qz8f2 Qzc0b.
Import Qzd59 Qzc0c Qzc08 Qzcca Qzcb7 Qzd5a Qzd4f Qzd52.
Import Qzc09 Qz8c5 Qzd5b Qz5ad.
Import Qzc06 Qz663 Qzc07 Qz662 Qz670.
Import alignment.
Import Qzd5e Qzd5d Qzd5f Qz8c3.
Import Qzd60 Qzd64 Qzd6f Qz6a8.
Import Qzd71.
Import Qzdda Qz455 Qz31e Qz319 Qz2f2 Qz197 Qzc54 Qzcee Qzd14 Qz8e9 Qz8d7 Qzd13.
Import alignment.
Import Qz10e9 Qz10e4 Qz107e Qz10e1.
Import Qz1157 Qz1181.
Import Qz177f Qz16af Qzf0d Qzd65 Qze97 Qz8b7 Qzd62 Qz1182 Qz117f Qz16ac.
Import Qze99 Qzd60 Qz1155 Qz1052 Qz1e Qz15b8 Qz4a Qz54 Qz2ac.
Import Qz1321 Qz1395 Qz170b Qz17c Qz15c5.
Local Abbreviation allocation:=(index_record_alloc false).
Import Qz170c Qze98.
Import Qz17da Qz170d Qz10e8.
Theorem account_allocation_separation {F}(initial s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first rv:
let owns:=add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
mapped initial ->base_addr initial=n2w sourceBase ->reached Qz1e.entry_call initial allocation s ->
sourceBase<=w2n bs ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->aligned 3 buf ->has_word s(strlit "kb")buf ->
registered_scan_tables s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns ->
index_message_separation s msg ->evaluate(allocation,s)=(Some(panSem.Return rv),t) ->index_message_separation t msg.
Proof.
intros owns M Base Root Low Before Hi Align KB Init Stable Run.
destruct(registered_allocation_runtime initial s t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first rv M Base Root Low Before Hi Align KB Init Stable Run)as(Final & MsgWords & WarmWords).
destruct Init as((h & os & fs & ws & Ph & Al & Max & BL & TL & MF & Fst & Limit & Bs & Ts & Block & Tx & Warm & Gr & More) &
hp & parts & records & zones & old & fresh & index & H & Dir & Bl & Tr & G & Strong & Sep & Name & Width & Order & Ready & Apart & Scratch & Rest).
unfold heap_ptr_at in Ph,H;rewrite H in Ph;injection Ph as <-.
set(none:=fun (_:word 64)(_:N)=>False).
assert(Away:apart_from(with_builder_buffer none buf)index)by(intros b k q n0 [[]|B];apply Scratch;exact B).
assert(Range:forall b k,with_builder_buffer none buf b k ->88<=w2n b /\24<=k /\w2n b+k<=w2n hp)
by(intros b k [[]|(-> & ->)];unfold sourceBase in Low;lia).
destruct(index_allocation_updates_row_origin initial s t hp index buf rv none M Base Root H Al ltac:(lia) Max Width Ready Away Range Align ltac:(pose proof(w2n_lt tx);lia) KB Name Run)
as(top & arrays & Ptr & A & Span & New & Kept & Origin & _).
assert(R:forall r,List.In r ws ->reusable_instance_ready s hp r)by(intros r I;exact(proj1(proj1 Gr r(in_or_app _ _ _ (or_intror I))))).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
refine(index_separation_after_relocation s t msg hp top index (replace_arrays index arrays) ws Stable H ltac:(lia) Name Ready _ New eq_refl Origin Warm _ R _).
- rewrite(run_keeps_key _ _ (proj1 fill_preserves_builder_index)(allocation,s)(path_code _ _ (proj1 M) _ _ Root)(proj2 fill_preserves_builder_index) _ _ Run);exact Name.
- apply(transfer_table_bindings s t msg _ _ 176 ltac:(pose proof(w2n_lt hp);lia));[|exact(conj Dom MsgWords)|exact Warm].
intros row [<-|[<-|[]]];vm_compute;discriminate.
- intros r I;destruct(R r I)as(L & W & Wide & Live);split;[exact L|split;[exact W|split;[exact Wide|]]].
exact(reusable_contents_frame s t hp top _ _ _ (table_lanes r)_ Live (proj1 Span) W eq_refl Dom Byte (fun b k a=>WarmWords hp ws H Warm R r b k a I)).
Qed.
End Qz1e3e.

Module Qz1e3f.
Import Qz8b7.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import Qz102c Qzd5f Qzc08 Qzc09 Qzc06 Qz670 Qz184 Qz159 Qz4a Qzd5e Qzd5d Qz8c5 Qzc0c Qz6a8 Qzd60 Qz6a5 Qz6aa Qzd70 Qzd64 Qzd4 Qz18 Qz1e Qz81 Qze1 Qze3 Qz54 Qz2ac Qz1 Qz4f Qz3 Qz5 Qz17c Qze78 Qz8c2.
Open Scope N_scope.
Import Qz1438 Qz1157 Qz114d Qz1136 Qz114f Qz114e Qz111f Qz10e1 Qz107e Qz10e4 Qz1437.
Import alignment.
Local Abbreviation union_body := (function_body guestFn_htab_union_into).

Import Qz143e Qz143c Qzf0d Qze97 Qzd65 Qz1396 Qz1433 Qzed2 Qz10e4 Qzd62 Qz143f Qz118c Qz1395 Qz116d Qz118b.
Import Qz1458 Qz1787 Qz1573.
Local Abbreviation setter := (function_body guestFn_htab_set).
Import Qz16af Qz1788 Qz16ac Qz178b.
Import Qz178c Qz177c Qz8d5 Qzde4 Qz1458 Qz6fe Qz54 Qz6a5 Qz1.
Import Qz17e8 Qzcdb Qz8d7.
Import SourceSemantics Parameters.
Import Qz17ea Qz17eb Qz17ec Qz927 Qz1c3 Qz8e9 Qz44f Qz23 Qz5d5 Qz8b8.
Import Qz170b Qz1782 Qz17ee Qz17e8 Qz17ef Qz177c Qzcdb.
Theorem initialized_prior_account_separation input ctxt s0 k out s t lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop addr aw nib ret:
let owns:=add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start output_init out ->reached output_init out block_lookup_tail s ->
FLOOKUP(globals s)nibble_key=Some(ValWord nib) ->let lo:=N.max(w2n nib+64)(w2n sponge_frontier) in
lo<=w2n bs ->lo<=floor ->lo<=w2n arr+128 ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
registered_scan_tables s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns ->
index_message_separation s msg ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->
has_word s(strlit "addr")addr ->gas_cell s tx 16=Word aw ->indexed_row_key s aw addr ->
evaluate(block_lookup_tail,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->
index_message_separation t msg.
Proof.
intros owns D start Root At Nib lo L F I U P Init Stable Low Hi Arg Slot Row Run Cut.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
pose proof(reached_trans _ _ _ _ _ _ Root At)as Full.
pose proof(path_mapped _ _ _ _ M Full)as Ms.
destruct(block_lookup_frame_reached_read block_lookup_tail s s t addr ret (reached_root _ _) (proj1 Ms) Arg Run)as[Eq|(en & fin & before & last & rv & Mark & Entry & In & Exec & Next & _ & Visit & RunW & Exit)].
- exact(index_separation_same_frame s t msg Eq Stable).
- assert(Me:mapped en)by(change(mapped(state_frame en));rewrite Entry;exact Ms).
pose proof(registered_scan_tables_frame s en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Entry Init)as Te.
pose proof(registered_read_mark_separation en fin bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop addr rv Me Te (index_separation_same_frame s en msg Entry Stable) In Exec)as Se.
assert(SlotE:gas_cell en tx 16=Word aw)by(change(gas_cell(state_frame en)tx 16=Word aw);now rewrite Entry).
assert(RowE:indexed_row_key en aw addr)by(change(indexed_row_key(state_frame en)aw addr);rewrite Entry;exact Row).
destruct(registered_account_read_mark en fin bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop addr aw rv Me Te In SlotE RowE Exec)as(Tf & _).
pose proof(reached_trans _ _ _ _ _ _ At Visit)as To.
assert(Nb:FLOOKUP(globals before)nibble_key=Some(ValWord nib)).
{ rewrite(output_descendant_nibble_origin input ctxt s0 k out before _ D Root To),<-(output_descendant_nibble_origin input ctxt s0 k out s _ D Root At);exact Nib. }
pose proof(reached_return_time _ _ _ _ Visit)as Time;rewrite Run,RunW in Time;cbn[snd]in Time.
exact(index_separation_same_frame last t msg Exit(account_witness_index_separation input ctxt s0 k before last lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop nib ret D (reached_trans _ _ _ _ _ _ Root To) Nb L F I U P
(registered_scan_tables_frame fin before _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Next Tf) Low Hi (index_separation_same_frame fin before msg Next Se) RunW ltac:(lia))).
Qed.
End Qz1e3f.

Module Qz1e40.
Import Qz8b7.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import Qz102c Qzd5f Qzc08 Qzc09 Qzc06 Qz670 Qz184 Qz159 Qz4a Qzd5e Qzd5d Qz8c5 Qzc0c Qz6a8 Qzd60 Qz6a5 Qz6aa Qzd70 Qzd64 Qzd4 Qz18 Qz1e Qz81 Qze1 Qze3 Qz54 Qz2ac Qz1 Qz4f Qz3 Qz5 Qz17c Qze78 Qz8c2.
Open Scope N_scope.
Import Qz1438 Qz1157 Qz114d Qz1136 Qz114f Qz114e Qz111f Qz10e1 Qz107e Qz10e4 Qz1437.
Import alignment.
Local Abbreviation union_body := (function_body guestFn_htab_union_into).

Import Qz143e Qz143c Qzf0d Qze97 Qzd65 Qz1396 Qz1433 Qzed2 Qz10e4 Qzd62 Qz143f Qz118c Qz1395 Qz116d Qz118b.
Import Qz1458 Qz1787 Qz1573.
Local Abbreviation setter := (function_body guestFn_htab_set).
Import Qz16af Qz1788 Qz16ac Qz178b.
Import Qz178c Qz177c Qz8d5 Qzde4 Qz1458 Qz6fe Qz54 Qz6a5 Qz1.
Import Qz17e8 Qzcdb Qz8d7.
Import SourceSemantics Parameters.
Import Qz17ea Qz17eb Qz17ec Qz927 Qz1c3 Qz8e9 Qz44f Qz23 Qz5d5 Qz8b8.
Import Qz170b Qz1782 Qz17ee Qz17e8 Qz17ef Qz177c Qzcdb.
Import Qz17f0 Qz17f1 Qz15b8.
Theorem initialized_prior_account_fields input ctxt s0 k out s t lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop addr aw nib ret:
let owns:=add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start output_init out ->reached output_init out block_lookup_tail s ->
FLOOKUP(globals s)nibble_key=Some(ValWord nib) ->let lo:=N.max(w2n nib+64)(w2n sponge_frontier) in
lo<=w2n bs ->lo<=floor ->lo<=w2n arr+128 ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
registered_scan_tables s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns ->
has_word s(strlit "addr")addr ->gas_cell s tx 16=Word aw ->indexed_row_key s aw addr ->
evaluate(block_lookup_tail,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->
scan_table_descriptor_words s t tx /\forall b len a,owns b len ->contained_word b len a ->lo<=w2n a ->memory t a=memory s a.
Proof.
intros owns D start Root At Nib lo L F I U P Init Arg Slot Row Run Cut.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
pose proof(reached_trans _ _ _ _ _ _ Root At)as Full.
pose proof(path_mapped _ _ _ _ M Full)as Ms.
destruct(block_lookup_frame_reached_read block_lookup_tail s s t addr ret (reached_root _ _) (proj1 Ms) Arg Run)as[Eq|(en & fin & before & last & rv & Mark & Entry & In & Exec & Next & _ & Visit & RunW & Exit)].
- split;[split|].
+ exact(f_equal(fun z=>gas_cell z tx 16)Eq).
+ intros q Sq off O;exact(f_equal(fun z=>gas_cell z q off)Eq).
+ intros b len a Own Cell Lo;exact(f_equal(fun z=>memory z a)Eq).
- assert(Me:mapped en)by(change(mapped(state_frame en));rewrite Entry;exact Ms).
pose proof(registered_scan_tables_frame s en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Entry Init)as Te.
destruct(registered_read_mark_fields en fin bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop addr rv Me Te In Exec)as((Aw & Fields) & MarkW).
assert(SlotE:gas_cell en tx 16=Word aw)by(change(gas_cell(state_frame en)tx 16=Word aw);now rewrite Entry).
assert(RowE:indexed_row_key en aw addr)by(change(indexed_row_key(state_frame en)aw addr);rewrite Entry;exact Row).
destruct(registered_account_read_mark en fin bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop addr aw rv Me Te In SlotE RowE Exec)as(Tf & _).
pose proof(reached_trans _ _ _ _ _ _ At Visit)as To.
assert(Nb:FLOOKUP(globals before)nibble_key=Some(ValWord nib)).
{ rewrite(output_descendant_nibble_origin input ctxt s0 k out before _ D Root To),<-(output_descendant_nibble_origin input ctxt s0 k out s _ D Root At);exact Nib. }
pose proof(reached_return_time _ _ _ _ Visit)as Time;rewrite Run,RunW in Time;cbn[snd]in Time.
destruct(account_witness_scan_fields input ctxt s0 k before last lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop nib ret D (reached_trans _ _ _ _ _ _ Root To) Nb L F I U P
(registered_scan_tables_frame fin before _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Next Tf) RunW ltac:(lia))as((Bw & Later) & WitW).
assert(Bf:gas_cell before tx 16=gas_cell fin tx 16)by(exact(f_equal(fun z=>gas_cell z tx 16)Next)).
split;[split|].
+ change(gas_cell(state_frame t)tx 16=gas_cell(state_frame s)tx 16);rewrite Exit,<-Entry;exact(eq_trans Bw(eq_trans Bf Aw)).
+ intros q Sq off O;change(gas_cell(state_frame t)q off=gas_cell(state_frame s)q off);rewrite Exit,<-Entry.
assert(Se:gas_cell en tx 16=Word q)by(change(gas_cell(state_frame en)tx 16=Word q);rewrite Entry;exact Sq).
exact(eq_trans(Later q(eq_trans Bf(eq_trans Aw Se))off O)(eq_trans(f_equal(fun z=>gas_cell z q off)Next)(Fields q Se off O))).
+ intros b len a Own Cell Lo;change(memory(state_frame t)a=memory(state_frame s)a);rewrite Exit,<-Entry.
exact(eq_trans(WitW b len a Own Cell Lo)(eq_trans(f_equal(fun z=>memory z a)Next)(MarkW b len a Own Cell))).
Qed.
End Qz1e40.

Module Qz1e41.
Import Qz8b7.
Import Qz8b8.
Import Qz957.
Import Qz5d5 Qzaff Qz4a Qzb00 Qzaea.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz81 Qze1 Qze0 Qz5bf Qz17c Qz3ad Qz5c0 Qz317 Qz600 Qz5fa Qz5ff Qz382 Qz3b3 Qz1 Qz3ab Qz333 Qz3ac ProtectedGlobal Qz6ac Qz628 Qz318.
Open Scope N_scope.

Import Parameters.
Import Qz6ad Qz876 Qz877 Qz32b Qz330 Qz88f Qz8f Qz173 Qz7 Qz55 Qz8c Qz18.
Import Qze3 Qz4ff Qz32a Qz890 Qz8b9 Qz8d0 Qz4a6 Qz4a5 Qz4f9 Qz3b8 Qz1e Qzf7 Qz159 Qz4f Qz31e Qz2db.
Import SourceSemantics.
Import Qz2ac Qz23 Qz453 Qz8d4 Qz6aa Qz6a4 Qz6a6 Qz6a5 Qz184 Qz64a Qz4a Qz44a Qz1e Qz874.
Import Qz8cb Qz8dd Qz676.
Local Opaque guestAst guest_table.
Import Qz8de.
Import lemmas.
Import Qz450 Qzd4 Qz1 Qz67 Qz8c Qz4a Qz8ec Qz8eb.
Import Qz8f3 Qz8ea Qz32a Qz876 Qz8e6 Qz32b Qz7c5 Qz8f4 Qz362 Qz883 Qz44a Qz2ac Qz173 Qze6 Qz55.
Import Qz8fd Qz8fe Qz8ff Qz8f6.
Import Qzae4 Qzae5.
Import Qzb01 Qzae6.
Import Qzb02 Qzb03 Qzb1d Qzb5f Qzb9c Qzb1e Qzb5c Qzb5b Qz82c Qz908 Qz44f.
Import Qzb9d Qzba0.
Import Qz31b Qzc4a Qzc53 Qzc54.
Import Qzc55 Qzc7f Qzc80 Qzc75 Qz1c6.
Import Qzc81 Qzc87 Qzc85 Qzc88 Qz624 Qz8f.
Import Qzcab Qzcac Qzc77 Qzc63 Qzc60 Qzfc Qz2e9 Qz4fa Qz4ff Qzc49 Qz63 Qz17c.
Import Qzcad Qz1c2 Qz8f5.
Import Qzcb0 Qzcaf Qz1c3 Qzcb3 Qzcb8.
Import Qzcb9 Qzd1f Qzd20 Qzd21 Qzd22 Qzd23.
Import Qzd45 Qzd43 Qzd41 Qzd46.
Import Qzd57 Qzd58 Qzcc1 Qzcc3 Qzcc2 Qz54.
Import Qz8f2 Qzc0b.
Import Qzd59 Qzc0c Qzc08 Qzcca Qzcb7 Qzd5a Qzd4f Qzd52.
Import Qzc09 Qz8c5 Qzd5b Qz5ad.
Import Qzc06 Qz663 Qzc07 Qz662 Qz670.
Import alignment.
Import Qzd5e Qzd5d Qzd5f Qz8c3.
Import Qzd60 Qzd64 Qzd6f Qz6a8.
Import Qzd71.
Import Qzdda Qz455 Qz31e Qz319 Qz2f2 Qz197 Qzc54 Qzcee Qzd14 Qz8e9 Qz8d7 Qzd13.
Import alignment.
Import Qz10e9 Qz107e Qz10e1.
Import Qz1157 Qz1181.
Import Qz177f Qz16af Qzf0d Qzd65 Qze97 Qz8b7 Qzd62 Qz1182 Qz117f Qz16ac.
Import Qze99 Qzd60 Qz1155 Qz1052 Qz1e Qz15b8 Qz4a Qz54 Qz2ac.
Import Qz16b1 Qz6a5 Qz8c5.
Import Qzed2 Qz10e4.
Theorem account_allocation_keeps_block_index {F}(initial s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns rv:

mapped initial ->base_addr initial=n2w sourceBase ->reached Qz1e.entry_call initial(index_record_alloc false)s ->
sourceBase<=w2n bs ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->aligned 3 buf ->has_word s(strlit "kb")buf ->
registered_scan_tables s bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns ->
evaluate(index_record_alloc false,s)=(Some(panSem.Return rv),t) ->
forall h r,heap_ptr_at t h ->instance_ready t h r ->gas_cell t bs 72=Word(table_address r) ->exists hp,heap_ptr_at s hp /\instance_ready s hp r /\gas_cell s bs 72=Word(table_address r).
Proof.
intros M Base Root Low Before Hi Align KB (Rt & hp & parts & records & zones & old & fresh & index & H & Dir & Bl & Tr & G & Strong & Sep & Name & Width & Order & Ready & Apart & Scratch & Rest) Run.
destruct Rt as(h & os & fs & ws & Ph & Al & Max & BTx & Tx & Fence & After & Top & _).
unfold heap_ptr_at in Ph,H;rewrite H in Ph;injection Ph as <-.
set(prefix:=w2n arr+128-88).
set(pinned:=fun b k=>builder_protected_segments bs tx(old++fresh)b k \/(b=n2w 88 /\k=prefix)).
assert(IdxEnd:w2n(table_address index)+88<=w2n hp)by(exact(proj2(instance_span s hp index _ _ Ready (or_introl(conj eq_refl eq_refl))))).
assert(Range:forall b k,with_builder_buffer pinned buf b k ->88<=w2n b /\24<=k /\w2n b+k<=w2n hp).
{ intros b k [[[(-> & ->)|[(-> & ->)|(q & In & Seg)]]|(-> & ->)]|(-> & ->)].
- change(w2n(n2w 88:word 64))with 88;unfold sourceBase in Low;lia.
- unfold sourceBase in Low;lia.
- destruct(proj1(proj1 G q In))as(L & W & Wide & Live);exact(reusable_table_contents_segments s hp _ _ _ _ Live L Wide b k Seg).
- unfold prefix;change(w2n(n2w 88:word 64))with 88;lia.
- unfold sourceBase in Low;lia. }
assert(Away:apart_from(with_builder_buffer pinned buf)index)by(intros b k q m [[A|(-> & ->)]|A] Seg;[exact(Apart _ _ _ _ A Seg)|left;unfold prefix;change(w2n(n2w 88:word 64))with 88;pose proof(instance_span s hp index q m Ready Seg);lia|exact(Scratch _ _ _ _ A Seg)]).
destruct(index_allocation_updates_row_origin initial s t hp index buf rv pinned M Base Root H Al ltac:(lia) Max Width Ready Away Range Align ltac:(pose proof(w2n_lt tx);lia) KB Name Run)
as(top & arrays & _ & _ & _ & _ & _ & _ & Words).
intros h r P R Slot.
assert(Member:List.In account_index_table(block_rows++[account_index_table]))by(apply in_or_app;right;left;reflexivity).
destruct(row_binding_member s bs _ _ account_index_table Bl Member)as(xs & q & ys & Eq & Bind & _).
assert(Q:List.In q old)by(rewrite Eq;apply in_elt);assert(InQ:List.In q(old++fresh))by(apply in_or_app;now left).
pose proof(Strong q InQ(or_introl Q))as Rq;pose proof(proj2 Bind)as S;change(gas_cell s bs 72=Word(table_address q))in S.
assert(Cell:gas_cell t bs 72=gas_cell s bs 72).
{ unfold gas_cell;apply(Words(n2w 88)(w2n bs+80-88));[left;left;auto|unfold contained_word;change(w2n(n2w 88:word 64))with 88;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);unfold sourceBase in Low;lia|rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);left;lia]. }
assert(Id:table_address r=table_address q)by congruence.
assert(Seg:instance_segments q(table_address q)88)by(left;auto).
assert(Pin:pinned(table_address q)88)by(left;right;right;exists q;auto).
destruct(Range _ _ (or_introl Pin))as(_ & _ & End).
assert(Own:plus_tx_record(withdrawal_block_regions bs pl rows n log bo arr (BuilderKeyBuffer buf) tx)tx buf 64).
{ left;unfold withdrawal_block_regions;cbn[builder_base builder_end];right;right;right;right;left;split;[reflexivity|rewrite frame_slot_offset by(pose proof(w2n_lt tx);lia);lia]. }
assert(Kp:forall off,List.In off [0;8;32;40;48;80] ->gas_cell t(table_address q)off=gas_cell s(table_address q)off).
{ intros off O;unfold gas_cell;apply(Words _ _ _ Pin);assert(off+8<=88)by(cbn in O;lia).
- unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
- rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);destruct(proj2(proj1 G q InQ) _ _ _ _ Own Seg);[right|left];lia. }
assert(D:read_table_instance t(table_address q)=read_table_instance s(table_address q))by(unfold read_table_instance,read_table_word;repeat rewrite Kp by(cbn;tauto);reflexivity).
assert(E:r=q)by(rewrite <-(read_reusable_instance t h r(fresh_instance_is_reusable t h r R)),Id,D;exact(read_reusable_instance s hp q(fresh_instance_is_reusable s hp q Rq))).
subst r;exists hp;auto.
Qed.
End Qz1e41.

Module Qz1e42.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz1789 Qz16af Qz177c Qz15b8 Qzf0d Qz18 Qz1e Qze3 Qz54 Qz2ac Qz5 Qz3 Qze1 Qz81 Qz11e5 Qz1c3 Qz8f2 Qzce7 Qz10bc Qz64f Qz629 Qzd51 Qz6fe Qz8c Qzdf7 Qz23.
Open Scope N_scope.
Local Abbreviation body := (function_body guestFn_get_code).
Import Qz184 Qzdf6 Qz8b7 Qzd65 Qze97 Qze99 Qz1083 Qz874 Qz873 Qz178a Qzefe Qz670 Qzc08 Qz8c5 Qzc0c Qzc09 Qzed2 Qz159 Qzd4 Qzc06 Qz4a Qz6a5 Qz1 Qzd62 Qze9f Qzd60 Qz6a4 Qz378.
Import lemmas.
Import Qz17c8 Qz1148 Qz1147 Qzaa7 Qz16b0 Qz1030.
Import Qz17ca Qz1151 Qzdef Qzd5d Qzd5e Qz662 Qzd64 Qz8b7 Qz4a Qz8c3.
Import alignment.
Import Qzefe Qze98 Qz64c Qz672 Qz1045 Qz1148.
Import SourceSemantics Parameters.
Import Qz184 Qz4f Qz16b Qz17c Qz1101.
Import Qz17cb Qz17cc Qz17ce Qz17cd Qz11b8 Qz11b7 Qz11b3 Qz116d.

Import Qz17d3 Qz1155 Qz17db Qz17dc Qz1052 Qz170b Qzd5a Qz10e8 Qz378 Qz17dd Qz1102 Qz8b7 Qz4a Qz10e4 Qz111f Qz17cf Qz17a4 Qz107e Qz17d0 Qz1783 Qz17b5.
Local Abbreviation allocation:=(index_record_alloc false).
Theorem account_index_allocation_storage {F}(initial s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first rv (X:word 64->N->Prop) out:
let owns:=add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
let Y:=read_mark_regions s t X in
mapped initial ->base_addr initial=n2w sourceBase ->reached Qz1e.entry_call initial allocation s ->
sourceBase<=w2n bs ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->aligned 3 buf ->has_word s(strlit "kb")buf ->
X buf 64 ->(forall hp ix,heap_ptr_at s hp ->FLOOKUP(globals s)(builder_index_name false)=Some(ValWord(table_address ix)) ->instance_ready s hp ix ->forall b len,instance_segments ix b len ->X b len) ->
registered_scan_with s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns(storage_scan_ownership X s dir out) ->
index_message_separation s msg ->evaluate(allocation,s)=(Some(panSem.Return rv),t) ->
registered_scan_with t bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns(storage_scan_ownership Y t dir out) /\
exists top ix,heap_ptr_at t top /\instance_ready t top ix /\(forall b len,instance_segments ix b len ->Y b len) /\FLOOKUP(globals t)(builder_index_name false)=Some(ValWord(table_address ix)).
Proof.
intros owns Y M Base Root Low Before Hi Align KB Xb Cov Init Stable Run.
pose proof(registered_account_index_allocation initial s t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first rv M Base Root Low Before Hi Align KB (registered_scan_with_tables s _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Init) Stable Run)as Final.
destruct Init as(Runtime & hp & parts & records & zones & old & fresh & ix & H & Dir & B & T & G & Strong & Sep & Name & Width & Start & Ready & IXapart & Scratch & SI & Floor & Limit & Regions & (Heat & origin & registry & R & Group & Accounts & Private) & IX).
destruct Accounts as(_ & Addr & AC);destruct(accounts_at_intro s hp dir _ _ AC)as(ks & ns & ord & half & AT).
set(keep:=storage_index_private_reads s hp dir registry R ks ns ord half parts records zones).
pose proof(proj2 Group)as(_ & _ & _ & _ & _ & Hp & Al & Max).
pose proof(path_mapped _ _ _ _ M Root)as Ms.
pose proof Runtime as(heap & os & fs & ws & P & _ & _ & BL & TL & MF & Fst & Limit0 & _).
assert(heap=hp)by(unfold heap_ptr_at in H,P;rewrite H in P;now injection P);subst heap.
destruct Regions as(Bs & Tx & Cell & Buf & Key).
assert(Bounds:forall b n0,with_builder_buffer keep buf b n0 ->88<=w2n b /\24<=n0 /\w2n b+n0<=w2n hp).
{ intros b n0 [Phys|(-> & ->)];[exact(storage_private_reads_bounds X origin s hp dir registry R ks ns ord half parts records zones out Group AT Dir b n0 Phys)|unfold sourceBase in Low;lia]. }
assert(Apart:apart_from(with_builder_buffer keep buf)ix).
{ intros b n0 c k [Phys|BufReg] Piece;[|exact(Scratch _ _ _ _ BufReg Piece)].
exact(storage_private_reads_apart X origin s hp dir registry R ks ns ord half parts records zones out c k Group AT Dir (Cov hp ix H Name Ready c k Piece)(SI c k Piece) b n0 Phys). }
destruct(index_allocation_updates_row_origin initial s t hp ix buf rv keep M Base Root H Al ltac:(lia) Max Width Ready Apart Bounds Align ltac:(pose proof(w2n_lt tx);lia) KB Name Run)
as(top & arrays & Hit & A & Grow & New & Kept & Origin & Words).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
assert(Names:FLOOKUP(globals t)(strlit "bal_accounts")=FLOOKUP(globals s)(strlit "bal_accounts"))by(exact(run_keeps_key _ _ (proj1 accounts_key_preserved)(allocation,s)(proj1 Ms) ltac:(vm_compute;reflexivity) _ _ Run)).
split.
- refine(register_storage_after_physical_growth X Y origin s t hp registry R out dir ks ns ord half parts records zones bs pl rows n bo arr tx log buf cell floor packet _ msg fence first owns Group Private Dir Addr Ms AT (ex_intro _ top(conj Hit(conj A Grow))) _ Dom Byte Names Final (fun top T=>read_mark_regions_extend s t hp top X H T)).
intros b len a Phys Cell0;apply(Words b len a Phys Cell0).
pose proof(storage_private_reads_apart X origin s hp dir registry R ks ns ord half parts records zones out buf 64 Group AT Dir Xb Buf b len Phys)as Away.
unfold contained_word,segment_apart in *;lia.
- exists top,(replace_arrays ix arrays);refine(conj Hit(conj New(conj _ _)));[|rewrite(run_keeps_key _ _ (proj1 fill_preserves_builder_index)(allocation,s)(proj1 Ms)(proj2 fill_preserves_builder_index) _ _ Run);exact Name].
exact(read_mark_relocated_segments s t hp top X ix (replace_arrays ix arrays) H Hit New eq_refl Origin(Cov hp ix H Name Ready)).
Qed.
End Qz1e42.

Module Qz1e43.
Import Qz8b7.
Import Qz8b8.
Import Qz957.
Import Qz5d5 Qzaff Qz4a Qzb00 Qzaea.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz81 Qze1 Qze0 Qz5bf Qz17c Qz3ad Qz5c0 Qz317 Qz600 Qz5fa Qz5ff Qz382 Qz3b3 Qz1 Qz3ab Qz333 Qz3ac ProtectedGlobal Qz6ac Qz628 Qz318.
Open Scope N_scope.

Import Parameters.
Import Qz6ad Qz876 Qz877 Qz32b Qz330 Qz88f Qz8f Qz173 Qz7 Qz55 Qz8c Qz18.
Import Qze3 Qz4ff Qz32a Qz890 Qz8b9 Qz8d0 Qz4a6 Qz4a5 Qz4f9 Qz3b8 Qz1e Qzf7 Qz159 Qz4f Qz31e Qz2db.
Import SourceSemantics.
Import Qz2ac Qz23 Qz453 Qz8d4 Qz6aa Qz6a4 Qz6a6 Qz6a5 Qz184 Qz64a Qz4a Qz44a Qz1e Qz874.
Import Qz8cb Qz8dd Qz676.
Local Opaque guestAst guest_table.
Import Qz8de.
Import lemmas.
Import Qz450 Qzd4 Qz1 Qz67 Qz8c Qz4a Qz8ec Qz8eb.
Import Qz8f3 Qz8ea Qz32a Qz876 Qz8e6 Qz32b Qz7c5 Qz8f4 Qz362 Qz883 Qz44a Qz2ac Qz173 Qze6 Qz55.
Import Qz8fd Qz8fe Qz8ff Qz8f6.
Import Qzae4 Qzae5.
Import Qzb01 Qzae6.
Import Qzb02 Qzb03 Qzb1d Qzb5f Qzb9c Qzb1e Qzb5c Qzb5b Qz82c Qz908 Qz44f.
Import Qzb9d Qzba0.
Import Qz31b Qzc4a Qzc53 Qzc54.
Import Qzc55 Qzc7f Qzc80 Qzc75 Qz1c6.
Import Qzc81 Qzc87 Qzc85 Qzc88 Qz624 Qz8f.
Import Qzcab Qzcac Qzc77 Qzc63 Qzc60 Qzfc Qz2e9 Qz4fa Qz4ff Qzc49 Qz63 Qz17c.
Import Qzcad Qz1c2 Qz8f5.
Import Qzcb0 Qzcaf Qz1c3 Qzcb3 Qzcb8.
Import Qzcb9 Qzd1f Qzd20 Qzd21 Qzd22 Qzd23.
Import Qzd45 Qzd43 Qzd41 Qzd46.
Import Qzd57 Qzd58 Qzcc1 Qzcc3 Qzcc2 Qz54.
Import Qz8f2 Qzc0b.
Import Qzd59 Qzc0c Qzc08 Qzcca Qzcb7 Qzd5a Qzd4f Qzd52.
Import Qzc09 Qz8c5 Qzd5b Qz5ad.
Import Qzc06 Qz663 Qzc07 Qz662 Qz670.
Import alignment.
Import Qzd5e Qzd5d Qzd5f Qz8c3.
Import Qzd60 Qzd64 Qzd6f Qz6a8.
Import Qzd71.
Import Qzdda Qz455 Qz31e Qz319 Qz2f2 Qz197 Qzc54 Qzcee Qzd14 Qz8e9 Qz8d7 Qzd13.
Import alignment.
Import Qz10e9 Qz10e4 Qz107e Qz10e1.
Import Qz1157 Qz1181.
Import Qz177f Qz16af Qzf0d Qzd65 Qze97 Qz8b7 Qzd62 Qz1182 Qz117f Qz16ac.
Import Qze99 Qzd60 Qz1155 Qz1052 Qz1e Qz15b8 Qz4a Qz54 Qz2ac.
Import Qz1321 Qz1395 Qz170b Qz17c Qz15c5.
Local Abbreviation allocation:=(index_record_alloc false).
Example allocation_record_names:
(forallb(Qz17c.entry_ok(strlit "bs")builder_fill_member)(functions guestAst)=true /\keeps_key(strlit "bs")builder_fill_member allocation=true) /\
(forallb(Qz17c.entry_ok(strlit "ts")builder_fill_member)(functions guestAst)=true /\keeps_key(strlit "ts")builder_fill_member allocation=true).
Proof. vm_compute;repeat split;reflexivity. Qed.
Import Qz17d9.
Import Qz171c Qz171d.
Theorem account_allocation_lookup_coverage {F}(initial s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first rv:
let owns:=add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
mapped initial ->base_addr initial=n2w sourceBase ->reached Qz1e.entry_call initial allocation s ->
sourceBase<=w2n bs ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->aligned 3 buf ->has_word s(strlit "kb")buf ->
registered_scan_tables s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns ->
index_message_separation s msg ->evaluate(allocation,s)=(Some(panSem.Return rv),t) ->
forall X,covers_runtime_lookup s bs tx msg owns X ->covers_runtime_lookup t bs tx msg owns X.
Proof.
intros owns M Base Root Low Before Hi Align KB Tables Sep Run X Cov.
destruct(registered_allocation_runtime_with_words initial s t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first rv M Base Root Low Before Hi Align KB Tables Sep Run)as(Words & _).
pose proof(proj1 Tables)as R;pose proof R as(hp & os & fs & ws & H & Rest).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
apply(lookup_coverage_return s t bs tx msg fence first hp hp owns X R H(N.le_refl _)Dom Byte Cov).
intros os0 fs0 ws0;exact(Words hp os0 fs0 ws0 H).
Qed.
End Qz1e43.

Module Qz1e44.
Import Qz1803.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz1789 Qz16af Qz177c Qz15b8 Qzf0d Qz18 Qz1e Qze3 Qz54 Qz2ac Qz5 Qz3 Qze1 Qz81 Qz11e5 Qz1c3 Qz8f2 Qzce7 Qz10bc Qz64f Qz629 Qzd51 Qz6fe Qz8c Qzdf7 Qz23.
Open Scope N_scope.
Local Abbreviation body := (function_body guestFn_get_code).
Import Qz184 Qzdf6 Qz8b7 Qzd65 Qze97 Qze99 Qz1083 Qz874 Qz873 Qz178a Qzefe Qz670 Qzc08 Qz8c5 Qzc0c Qzc09 Qzed2 Qz159 Qzd4 Qzc06 Qz4a Qz6a5 Qz1 Qzd62 Qze9f Qzd60 Qz6a4 Qz378.
Import lemmas.
Import Qz17c8 Qz1148 Qz1147 Qzaa7 Qz16b0 Qz1030.
Import Qz17ca Qz1151 Qzdef Qzd5d Qzd5e Qz662 Qzd64 Qz8b7 Qz4a Qz8c3.
Import alignment.
Import Qzefe Qze98 Qz64c Qz672 Qz1045 Qz1148.
Import SourceSemantics Parameters.
Import Qz184 Qz4f Qz16b Qz17c Qz1101.
Import Qz17cb Qz17cc Qz17ce Qz17cd Qz11b8 Qz11b7 Qz11b3 Qz116d.

Import Qz17d3 Qz1155 Qz17db Qz17dc Qz1052 Qz170b Qzd5a Qz10e8 Qz378 Qz17dd Qz1102 Qz8b7 Qz4a Qz10e4 Qz111f Qz17cf Qz17a4 Qz107e Qz17d0 Qz1783 Qz17b5.
Local Abbreviation allocation:=(index_record_alloc false).
Import Qz1e42 Qz17fc Qz1801 Qz1805 Qz1806 Qz6f5 Qz11be Qz114b.
Import Qz180d.
Theorem account_allocation_indexed_scan {F}(initial s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first rv (X:word 64->N->Prop):
let owns:=add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
let Y:=read_mark_regions s t X in
mapped initial ->base_addr initial=n2w sourceBase ->reached Qz1e.entry_call initial allocation s ->
sourceBase<=w2n bs ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->aligned 3 buf ->has_word s(strlit "kb")buf ->
X buf 64 ->(forall hp ix,heap_ptr_at s hp ->FLOOKUP(globals s)(builder_index_name false)=Some(ValWord(table_address ix)) ->instance_ready s hp ix ->forall b len,instance_segments ix b len ->X b len) ->
registered_scan_with s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns(indexed_storage_scan_ownership X s dir packet) ->
index_message_separation s msg ->named_storage_index_span s dir buf ->named_builder_indices_apart s ->evaluate(allocation,s)=(Some(panSem.Return rv),t) ->
registered_scan_with t bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns(indexed_storage_scan_ownership Y t dir packet) /\
storage_index_origin s t /\ named_storage_index_span t dir buf /\named_builder_indices_apart t /\load_table(memory t)tx 40=load_table(memory s)tx 40.
Proof.
intros owns Y M Base Root Low Before Hi Align KB Xb Cov Init Stable Span Pairs Run.
pose proof(forget_registered_storage_index _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Init)as PlainStorage.
pose proof(proj1(account_index_allocation_storage initial s t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first rv X packet M Base Root Low Before Hi Align KB Xb Cov PlainStorage Stable Run))as Next.
pose proof(registered_account_index_allocation initial s t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first rv M Base Root Low Before Hi Align KB (registered_scan_with_tables s _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Init) Stable Run)as Final.
destruct Init as(Runtime & hp & parts & records & zones & old & fresh & ix & H & Dir & B & T & G & Strong & Sep & Name & Width & Start & Ready & IXapart & Scratch & SI & Floor & Limit & Regions & (Heat & (origin & registry & R & Group & Accounts & Private) & item & Named & Width60 & Ready60 & Guard) & IX).
destruct Accounts as(_ & Addr & AC);destruct(accounts_at_intro s hp dir _ _ AC)as(ks & ns & ord & half & AT).
set(keep:=fun b len=>storage_index_private_reads s hp dir registry R ks ns ord half parts records zones b len \/ instance_segments item b len \/ (b=tx /\len=72)).
pose proof(proj2 Group)as(_ & _ & _ & _ & _ & Hp & Al & Max).
pose proof(path_mapped _ _ _ _ M Root)as Ms.
pose proof Runtime as(heap & os & fs & ws & P & _ & _ & BL & TL & MF & Fst & Limit0 & _).
assert(heap=hp)by(unfold heap_ptr_at in H,P;rewrite H in P;now injection P);subst heap.
destruct Regions as(Bs & Tx & Cell & Buf & Key).
assert(Bounds:forall b n0,with_builder_buffer keep buf b n0 ->88<=w2n b /\24<=n0 /\w2n b+n0<=w2n hp).
{ intros b n0 [[Phys|[Seg|(-> & ->)]]|(-> & ->)];try(unfold sourceBase in Low;lia).
- exact(storage_private_reads_bounds X origin s hp dir registry R ks ns ord half parts records zones packet Group AT Dir b n0 Phys).
- destruct Ready60 as(B0 & W & Wide & Live);exact(table_contents_segments _ _ _ _ _ _ Live B0 Wide b n0 Seg). }
assert(Apart:apart_from(with_builder_buffer keep buf)ix).
{ intros b n0 c k [[Phys|[Seg|TxSeg]]|BufReg] Piece;[|exact(builder_indices_apart_sym _ _ (Pairs hp ix item H Name Named Ready Ready60) b n0 c k Seg Piece)|exact(IXapart _ _ _ _ (or_intror(or_introl TxSeg)) Piece)|exact(Scratch _ _ _ _ BufReg Piece)].
exact(storage_private_reads_apart X origin s hp dir registry R ks ns ord half parts records zones packet c k Group AT Dir (Cov hp ix H Name Ready c k Piece)(SI c k Piece) b n0 Phys). }
destruct(index_allocation_updates_row_origin initial s t hp ix buf rv keep M Base Root H Al ltac:(lia) Max Width Ready Apart Bounds Align ltac:(pose proof(w2n_lt tx);lia) KB Name Run)
as(top & arrays & Hit & A & Grow & New & Kept & Origin & Words).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
assert(Names:FLOOKUP(globals t)(strlit "bal_accounts")=FLOOKUP(globals s)(strlit "bal_accounts"))by(exact(run_keeps_key _ _ (proj1 accounts_key_preserved)(allocation,s)(proj1 Ms) ltac:(vm_compute;reflexivity) _ _ Run)).
assert(NamedT:FLOOKUP(globals t)(builder_index_name true)=Some(ValWord(table_address item))).
{ rewrite(run_keeps_key _ _ (proj1 storage_index_global_closed)(allocation,s)(proj1 Ms) ltac:(vm_compute;reflexivity) _ _ Run);exact Named. }
assert(Ret:instance_ready t top item).
{ pose proof(Span hp item H Named Ready60)as Slab;destruct Ready60 as(Base0 & Wi & Wide & Live);split;[exact Base0|split;[exact Wi|split;[exact Wide|]]].
apply(table_contents_frame s t hp top _ _ _ (table_lanes item)_ Live (proj1 Grow) Wi eq_refl Dom Byte).
intros b len a Seg C;apply(Words b len a(or_intror(or_introl Seg)) C);specialize(Slab b len Seg);unfold contained_word in C;lia. }
split;[|split;[exact(storage_index_origin_from_row s t hp top item H Named Ready60 NamedT Ret)|split;[exact(named_storage_index_span_from_instance t dir buf top item NamedT Ret (Span hp item H Named Ready60))|split]]].
- refine(register_independent_storage_index t bs pl rows n bo arr tx log buf cell dir floor packet _ msg fence first owns Y top parts records zones item Next _ NamedT Width60 (conj Ret Guard)).
refine(catalog_directory_piece_frame s t hp top dir parts parts records zones Dir Ms Dom Byte Hit (proj1 Grow)(or_introl eq_refl)Names _).
intros b len Piece a C;assert(Phys:storage_index_private_reads s hp dir registry R ks ns ord half parts records zones b len)by(now right).
apply(Words b len a (or_introl Phys) C).
pose proof(storage_private_reads_apart X origin s hp dir registry R ks ns ord half parts records zones packet buf 64 Group AT Dir Xb Buf b len Phys);unfold contained_word,segment_apart in *;lia.
- intros h ac st P0 Na Ns Ra Rs.
assert(st=item)by(apply(reusable_address_unique t h top st item(fresh_instance_is_reusable t h st Rs)(fresh_instance_is_reusable t top item Ret));rewrite NamedT in Ns;now injection Ns).
assert(ac=replace_arrays ix arrays).
{ apply(reusable_address_unique t h top ac _ (fresh_instance_is_reusable t h ac Ra)(fresh_instance_is_reusable t top _ New)).
assert(NamedA:FLOOKUP(globals t)(builder_index_name false)=Some(ValWord(table_address ix)))by(rewrite(run_keeps_key _ _ (proj1 fill_preserves_builder_index)(allocation,s)(proj1 Ms)(proj2 fill_preserves_builder_index) _ _ Run);exact Name).
rewrite NamedA in Na;now injection Na. }
subst st ac;exact(builder_indices_apart_relocate s t hp top ix item _ Ready60 New eq_refl Origin (Pairs hp ix item H Name Named Ready Ready60)).
- unfold load_table;rewrite(Words tx 72 _ (or_intror(or_intror(conj eq_refl eq_refl))));[reflexivity| |].
all:try unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt fence);lia);lia.
Qed.
End Qz1e44.

Module Qz1e45.
Import Qz8b7.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import Qz102c Qzd5f Qzc08 Qzc09 Qzc06 Qz670 Qz184 Qz159 Qz4a Qzd5e Qzd5d Qz8c5 Qzc0c Qz6a8 Qzd60 Qz6a5 Qz6aa Qzd70 Qzd64 Qzd4 Qz18 Qz1e Qz81 Qze1 Qze3 Qz54 Qz2ac Qz1 Qz4f Qz3 Qz5 Qz17c Qze78 Qz8c2.
Open Scope N_scope.
Import Qz1438 Qz1157 Qz114d Qz1136 Qz114f Qz114e Qz111f Qz10e1 Qz107e Qz10e4 Qz1437.
Import alignment.
Local Abbreviation union_body := (function_body guestFn_htab_union_into).

Import Qz143e Qz143c Qzf0d Qze97 Qzd65 Qz1396 Qz1433 Qzed2 Qz10e4 Qzd62 Qz143f Qz118c Qz1395 Qz116d Qz118b.
Import Qz1458 Qz1787 Qz1573.
Local Abbreviation setter := (function_body guestFn_htab_set).
Import Qz16af Qz1788 Qz16ac Qz178b.
Import Qz178c Qz177c Qz8d5 Qzde4 Qz1458 Qz6fe Qz54 Qz6a5 Qz1.
Import Qz17e8 Qzcdb Qz8d7.
Import SourceSemantics Parameters.
Import Qz17ea Qz17eb Qz17ec Qz927 Qz1c3 Qz8e9 Qz44f Qz23 Qz5d5 Qz8b8.
Import Qz1e3d Qz107b Qz1052.
Import alignment.
Import Qz17db Qz1e3e Qz450.
Import Qz178e Qz17dc Qz1e40.
Import Qz17e1 Qz1e41 Qz10e4 Qzed2 Qz17fa Qz1e42 Qz1783 Qz17b5 Qz17d3 Qz1e3f Qz170b Qz1782.
Import Qz17e5 Qz1e43 Qz171c.
Import Qz180f Qz17fc Qz1801 Qz1802 Qz1808 Qz180e Qz1803 Qz6f5 Qz1e44.
Theorem initialized_account_miss_indexed_scan input ctxt s0 k out s t lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop addr aw nib ret (X:word 64->N->Prop) prefix:
let owns:=add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start output_init out ->reached output_init out (builder_read_bind false) s ->
FLOOKUP(globals s)nibble_key=Some(ValWord nib) ->let lo:=N.max(w2n nib+64)(w2n sponge_frontier) in
lo<=w2n bs ->lo<=floor ->lo<=w2n arr+128 ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
X buf 64 ->X(n2w 88)prefix ->lo<=88+prefix ->
(forall h r,heap_ptr_at s h ->instance_ready s h r ->gas_cell s bs 72=Word(table_address r) ->forall b len,instance_segments r b len ->X b len) ->
(forall h r,heap_ptr_at s h ->instance_ready s h r ->FLOOKUP(globals s)(builder_index_name false)=Some(ValWord(table_address r)) ->forall b len,instance_segments r b len ->X b len) ->
registered_scan_with s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns(indexed_storage_scan_ownership X s dir packet) ->index_message_separation s msg ->has_word s(strlit "addr")addr ->gas_cell s tx 16=Word aw ->indexed_row_key s aw addr ->has_word s(strlit "kb")buf ->
w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->aligned 3 buf ->
named_storage_index_span s dir buf ->scan_index_separation s bs ->evaluate(builder_read_bind false,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->storage_index_origin s t /\named_storage_index_span t dir buf /\scan_index_separation t bs /\load_table(memory t)tx 40=load_table(memory s)tx 40 /\exists Y:word 64->N->Prop,(forall b len,X b len ->Y b len) /\(covers_runtime_lookup s bs tx msg owns X ->covers_runtime_lookup t bs tx msg owns Y) /\account_index_tables_covered t bs Y /\registered_scan_with t bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns(indexed_storage_scan_ownership Y t dir packet).
Proof.
intros owns D start Root At Nib lo L F I U P Buf Old EndPrefix Block Index Init Stable Arg Slot Row KB Low Hi Align Span InitialSep Run Cut.
pose proof(reached_trans _ _ _ _ _ _ Root At)as Full.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
assert(C:code s=guest_table)by exact(path_code _ _ (proj1 M) _ _ Full).
destruct(builder_after_getter false _ s s t addr buf ret C (reached_root _ _) Arg KB Run)
as(g & m & a & z & v & G & En & Ga & Read & A & After & Key & Alloc & Exit & Cl & Time).
assert(Sg:gas_cell g tx 16=Word aw)by(change(gas_cell(state_frame g)tx 16=Word aw);now rewrite En).
assert(Rg:indexed_row_key g aw addr)by(change(indexed_row_key(state_frame g)aw addr);rewrite En;exact Row).
assert(Ng:FLOOKUP(globals g)nibble_key=Some(ValWord nib))by(change(FLOOKUP(globals(state_frame g))nibble_key=Some(ValWord nib));now rewrite En).
assert(SgT:=indexed_storage_ownership_frame s g _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ X En Init).
assert(BlockG:forall h r,heap_ptr_at g h ->instance_ready g h r ->gas_cell g bs 72=Word(table_address r) ->forall b len,instance_segments r b len ->X b len).
{ intros hp r Hp R S;apply(Block hp r);[change(heap_ptr_at(state_frame g)hp)in Hp;now rewrite En in Hp|change(instance_ready(state_frame g)hp r)in R;now rewrite En in R|change(gas_cell(state_frame g)bs 72=Word(table_address r))in S;now rewrite En in S]. }
destruct(initialized_prior_account_indexed_scan input ctxt s0 k out g m lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop addr aw nib v X prefix D Root (reached_trans _ _ _ _ _ _ At G) Ng L F I U P Old EndPrefix BlockG SgT Ga Sg Rg (named_storage_span_frame s g dir buf En Span)(scan_index_separation_frame s g bs En InitialSep) Read ltac:(lia))as(OriginM & SpanM & SepM & WM & Y & Ext & Track & Origin & BlockM & Reg).
assert(IndexA:forall h r,heap_ptr_at a h ->FLOOKUP(globals a)(builder_index_name false)=Some(ValWord(table_address r)) ->instance_ready a h r ->forall b len,instance_segments r b len ->Y b len).
{ intros h r P0 N0 R0 q len Piece;destruct(builder_index_origin_trans s g a (builder_index_origin_frame s g En)(builder_index_origin_trans g m a Origin(builder_index_origin_frame m a After)) h r P0 R0 N0)as(h0 & H0 & Ready0 & Name0).
apply Ext;exact(Index h0 r H0 Ready0 Name0 q len Piece). }
assert(B:sourceBase<=w2n bs)by(unfold lo in L;change(w2n sponge_frontier)with 2701132496 in L;unfold sourceBase;lia).
pose proof(initialized_prior_account_separation input ctxt s0 k out g m lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop addr aw nib v D Root (reached_trans _ _ _ _ _ _ At G) Ng L F I U P (registered_scan_with_tables g _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ SgT) (index_separation_same_frame s g msg En Stable) Low Hi Ga Sg Rg Read ltac:(lia))as Sep.
pose proof(indexed_storage_ownership_frame m a _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Y After Reg)as RegA.
pose proof(scan_index_separation_frame m a bs After SepM)as SepA.
destruct(account_allocation_indexed_scan start a z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first ret Y M (declaration_base _ _ _ D)(reached_trans _ _ _ _ _ _ Full A) B Low Hi Align Key (Ext _ _ Buf) IndexA RegA (index_separation_same_frame m a msg After Sep)(named_storage_span_frame m a dir buf After SpanM)(proj1 SepA) Alloc)as(DoneI & OriginS & SpanZ & PairZ & WZ).
destruct(account_index_allocation_storage start a z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first ret Y packet M (declaration_base _ _ _ D)(reached_trans _ _ _ _ _ _ Full A) B Low Hi Align Key (Ext _ _ Buf) IndexA (forget_registered_storage_index _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ RegA) (index_separation_same_frame m a msg After Sep) Alloc)as(Done & top & ix & Ptr & IxR & NewCover & IxName).
assert(SepZ:scan_index_separation z bs).
{ split;[exact PairZ|];intros h st r P0 N0 Rs Rr Eq.
destruct(block_pointer_from_runtime z bs tx msg fence first owns (proj1 DoneI))as(tab & Cell).
change(table_address r=theWord(gas_cell z bs 72))in Eq;rewrite Cell in Eq;cbn in Eq.
destruct(account_allocation_keeps_block_index start a z bs pl rows n bo arr tx log buf cell dir floor packet _ msg fence first owns ret M (declaration_base _ _ _ D)(reached_trans _ _ _ _ _ _ Full A) B Low Hi Align Key (registered_scan_with_tables a _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ RegA) Alloc h r P0 Rr ltac:(rewrite Eq;exact Cell))as(h0 & H0 & Ready0 & B0).
destruct(OriginS h st P0 N0 Rs)as(h1 & H1 & St & SR).
unfold heap_ptr_at in H0,H1;rewrite H0 in H1;injection H1 as <-.
apply(proj2 SepA h0 st r H0 St SR Ready0);change(table_address r=theWord(gas_cell a bs 72));now rewrite B0. }
split;[exact(storage_index_origin_trans s g _ (storage_index_origin_frame s g En) (storage_index_origin_trans g m _ OriginM (storage_index_origin_trans m a _ (storage_index_origin_frame m a After) (storage_index_origin_trans a z _ OriginS (storage_index_origin_frame z t Exit)))))|].
split;[exact(named_storage_span_frame z t dir buf Exit SpanZ)|split;[exact(scan_index_separation_frame z t bs Exit SepZ)|split]].
{ change(load_table(memory(state_frame t))tx 40=load_table(memory(state_frame s))tx 40);rewrite Exit,<-En;change(load_table(memory z)tx 40=load_table(memory g)tx 40);rewrite WZ,<-WM;exact(f_equal(fun z=>load_table(memory z)tx 40) After). }
exists(read_mark_regions a z Y);split;[intros b len H;left;now apply Ext|]. split.
{ intros Cs;pose proof(lookup_coverage_same_frame m a bs tx msg owns Y After (Track(lookup_coverage_same_frame s g bs tx msg owns X En Cs)))as Ca.
pose proof(account_allocation_lookup_coverage start a z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first ret M (declaration_base _ _ _ D)(reached_trans _ _ _ _ _ _ Full A) B Low Hi Align Key (registered_scan_tables_frame m a _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ After (registered_scan_with_tables m _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Reg)) (index_separation_same_frame m a msg After Sep) Alloc Y Ca)as Cz.
apply(lookup_coverage_same_frame z t bs tx msg owns _ Exit).
exact(lookup_coverage_ext z bs tx msg owns Y(read_mark_regions a z Y)(fun b len Own=>or_introl Own)Cz). }
split;[|exact(indexed_storage_ownership_frame z t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Exit DoneI)].
apply(account_index_covered_frame z t bs _ Exit);intros hp r H R [Field|Name] b0 len Piece.
- destruct(account_allocation_keeps_block_index start a z bs pl rows n bo arr tx log buf cell dir floor packet (w2n stop-w2n packet)msg fence first owns ret M (declaration_base _ _ _ D)(reached_trans _ _ _ _ _ _ Full A) B Low Hi Align Key (registered_scan_tables_frame m a _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ After (registered_scan_with_tables m _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Reg)) Alloc hp r H R Field)as(h0 & P0 & R0 & Field0).
left;exact(block_index_covered_frame m a bs Y After BlockM h0 r P0 R0 Field0 b0 len Piece).
- assert(E:r=ix)by(apply(reusable_address_unique z hp top r ix(fresh_instance_is_reusable z hp r R)(fresh_instance_is_reusable z top ix IxR));rewrite IxName in Name;now injection Name).
subst r;exact(NewCover b0 len Piece).
Qed.
End Qz1e45.

Module Qz1e46.
Import Qz8b7.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import Qz102c Qzd5f Qzc08 Qzc09 Qzc06 Qz670 Qz184 Qz159 Qz4a Qzd5e Qzd5d Qz8c5 Qzc0c Qz6a8 Qzd60 Qz6a5 Qz6aa Qzd70 Qzd64 Qzd4 Qz18 Qz1e Qz81 Qze1 Qze3 Qz54 Qz2ac Qz1 Qz4f Qz3 Qz5 Qz17c Qze78 Qz8c2.
Open Scope N_scope.
Import Qz1438 Qz1157 Qz114d Qz1136 Qz114f Qz114e Qz111f Qz10e1 Qz107e Qz10e4 Qz1437.
Import alignment.
Local Abbreviation union_body := (function_body guestFn_htab_union_into).

Import Qz143e Qz143c Qzf0d Qze97 Qzd65 Qz1396 Qz1433 Qzed2 Qz10e4 Qzd62 Qz143f Qz118c Qz1395 Qz116d Qz118b.
Import Qz1458 Qz1787 Qz1573.
Local Abbreviation setter := (function_body guestFn_htab_set).
Import Qz16af Qz1788 Qz16ac Qz178b.
Import Qz178c Qz177c Qz8d5 Qzde4 Qz1458 Qz6fe Qz54 Qz6a5 Qz1.
Import Qz17e8 Qzcdb Qz8d7.
Import SourceSemantics Parameters.
Import Qz17ea Qz17eb Qz17ec Qz927 Qz1c3 Qz8e9 Qz44f Qz23 Qz5d5 Qz8b8.
Import Qz1e3d Qz107b Qz1052.
Import alignment.
Import Qz17db Qz1e3e Qz450.
Import Qz178e Qz17dc Qz1e40.
Import Qz17e1 Qz1e41 Qz10e4 Qzed2 Qz17fa Qz1e42 Qz1783 Qz17b5 Qz17d3 Qz1e3f Qz170b Qz1782.
Import Qz17e5 Qz1e43 Qz171c.
Import Qz180f Qz17fc Qz1801 Qz1802 Qz1808 Qz180e Qz1803 Qz6f5 Qz1e44.
Import Qze98 Qz1e45 Qz11bd Qzc54 Qz2db Qz319 Qz318 Qz5be Qz7c1 Qzcdb Qzefe Qzcee Qzd14 Qz1155 Qzd5a.

(* Memory kept by the account-index miss path (getter, row72 mark, witness, account allocation) on
   any region set K that is apart from the key buffer, the bs+72 row and the account index. *)
Lemma reusable_ready_frame {F}(s t:state 64 F)hp r:state_frame t=state_frame s ->reusable_instance_ready s hp r ->reusable_instance_ready t hp r.
Proof.
intros E(L & W & Wide & Content).
assert(Dom:memaddrs t=memaddrs s)by(change(memaddrs(state_frame t)=memaddrs(state_frame s));now rewrite E).
assert(Be:be t=be s)by(change(be(state_frame t)=be(state_frame s));now rewrite E).
assert(Mem:memory t=memory s)by(change(memory(state_frame t)=memory(state_frame s));now rewrite E).
split;[exact L|split;[exact W|split;[exact Wide|]]].
exact(reusable_contents_frame s t hp hp _ _ _(table_lanes r)_ Content(N.le_refl _)W eq_refl Dom Be(fun _ _ c _ _=>f_equal(fun m=>m c)Mem)).
Qed.

Theorem account_miss_keeps input ctxt s0 k out s t lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop addr aw nib ret (X:word 64->N->Prop) prefix (K:word 64->N->Prop):
let owns:=add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start output_init out ->reached output_init out (builder_read_bind false) s ->
FLOOKUP(globals s)nibble_key=Some(ValWord nib) ->let lo:=N.max(w2n nib+64)(w2n sponge_frontier) in
lo<=w2n bs ->lo<=floor ->lo<=w2n arr+128 ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
X buf 64 ->X(n2w 88)prefix ->lo<=88+prefix ->
(forall h r,heap_ptr_at s h ->instance_ready s h r ->gas_cell s bs 72=Word(table_address r) ->forall b len,instance_segments r b len ->X b len) ->
(forall h r,heap_ptr_at s h ->instance_ready s h r ->FLOOKUP(globals s)(builder_index_name false)=Some(ValWord(table_address r)) ->forall b len,instance_segments r b len ->X b len) ->
registered_scan_with s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns(indexed_storage_scan_ownership X s dir packet) ->index_message_separation s msg ->has_word s(strlit "addr")addr ->gas_cell s tx 16=Word aw ->indexed_row_key s aw addr ->has_word s(strlit "kb")buf ->
w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->aligned 3 buf ->
named_storage_index_span s dir buf ->scan_index_separation s bs ->(forall h b len,heap_ptr_at s h ->K b len ->88<=w2n b /\24<=len /\w2n b+len<=w2n h /\lo<=w2n b) ->
(forall b len,K b len ->segment_apart b len buf 64) ->
(forall h r,heap_ptr_at s h ->reusable_instance_ready s h r ->gas_cell s bs 72=Word(table_address r) ->apart_from K r) ->
(forall h r,heap_ptr_at s h ->instance_ready s h r ->FLOOKUP(globals s)(builder_index_name false)=Some(ValWord(table_address r)) ->apart_from(with_builder_buffer K buf)r) ->
evaluate(builder_read_bind false,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->owns_kept K s t.
Proof.
intros owns D start Root At Nib lo L F I U P Buf Old EndPrefix Block Index Init Stable Arg Slot Row KB Low Hi Align Span InitialSep KBd KBf K72 KAI Run Cut.
pose proof(reached_trans _ _ _ _ _ _ Root At)as Full.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
assert(C:code s=guest_table)by exact(path_code _ _ (proj1 M) _ _ Full).
destruct(builder_after_getter false _ s s t addr buf ret C (reached_root _ _) Arg KB Run)
as(g & m & a & z & v & G & En & Ga & Read & A & After & Key & Alloc & Exit & Cl & Time).
assert(Sg:gas_cell g tx 16=Word aw)by(change(gas_cell(state_frame g)tx 16=Word aw);now rewrite En).
assert(Rg:indexed_row_key g aw addr)by(change(indexed_row_key(state_frame g)aw addr);rewrite En;exact Row).
assert(Ng:FLOOKUP(globals g)nibble_key=Some(ValWord nib))by(change(FLOOKUP(globals(state_frame g))nibble_key=Some(ValWord nib));now rewrite En).
assert(SgT:=indexed_storage_ownership_frame s g _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ X En Init).
assert(BlockG:forall h r,heap_ptr_at g h ->instance_ready g h r ->gas_cell g bs 72=Word(table_address r) ->forall b len,instance_segments r b len ->X b len).
{ intros hp r Hp R S;apply(Block hp r);[change(heap_ptr_at(state_frame g)hp)in Hp;now rewrite En in Hp|change(instance_ready(state_frame g)hp r)in R;now rewrite En in R|change(gas_cell(state_frame g)bs 72=Word(table_address r))in S;now rewrite En in S]. }
destruct(initialized_prior_account_indexed_scan input ctxt s0 k out g m lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop addr aw nib v X prefix D Root (reached_trans _ _ _ _ _ _ At G) Ng L F I U P Old EndPrefix BlockG SgT Ga Sg Rg (named_storage_span_frame s g dir buf En Span)(scan_index_separation_frame s g bs En InitialSep) Read ltac:(lia))as(OriginM & SpanM & SepM & WM & Y & Ext & Track & Origin & BlockM & Reg).

pose proof(proj1 Init)as(hs & os & fs & ws & Hs & Als & Ms & BsTx & TxF & FM & MF & FH & Bsg & Tsg & Bl & Tl & Wl & Gr & ND & OB).
destruct(row_binding_member s bs _ _ account_index_table Bl ltac:(apply List.in_or_app;right;now left))as(xs & q & ys & Eq & (Slot72 & _ & _)).
assert(Iq:List.In q((os++fs)++ws))by(apply List.in_or_app;left;apply List.in_or_app;left;rewrite Eq;apply List.in_elt).
pose proof(proj1(proj1 Gr q Iq))as Rq.
assert(G72:gas_cell s bs 72=Word(table_address q))by(exact(proj2 Slot72)).
pose proof(K72 hs q Hs Rq G72)as Kq.
assert(Lm:lower<=clock m)by lia.
assert(Hg:heap_ptr_at g hs)by(change(heap_ptr_at(state_frame g)hs);rewrite En;exact Hs).
assert(Cg:code g=guest_table)by(change(code(state_frame g)=guest_table);rewrite En;exact C).
destruct(returning_marked_heap_floor(builder_read_body false)g m(w2n hs)v Cg eq_refl eq_refl eq_refl(ex_intro _ hs(conj Hg(conj(N.le_refl _)Ms)))Read)as(hm & Hm & HmB).
assert(KeepM:owns_kept K s m).
{ destruct(block_lookup_frame_reached_read block_lookup_tail g g m addr v(reached_root _ _)Cg Ga Read)as[Fm|(en2 & fin2 & before & last2 & rv2 & Mk & Entry2 & In2 & Exec2 & Next2 & _ & Visit2 & RunW & Exit2)].
- intros b len c Kb Cc;change(memory(state_frame m)c=memory s c);rewrite Fm;change(memory(state_frame g)c=memory s c);rewrite En;reflexivity.
- assert(Ce2:code en2=guest_table)by(change(code(state_frame en2)=guest_table);rewrite Entry2;exact Cg).
assert(Bs2:FLOOKUP(globals en2)(strlit "bs")=Some(ValWord bs))by(change(FLOOKUP(globals(state_frame en2))(strlit "bs")=Some(ValWord bs));rewrite Entry2;change(FLOOKUP(globals(state_frame g))(strlit "bs")=Some(ValWord bs));rewrite En;exact Bsg).
assert(Sl2:leaf_table_slot en2 bs 72(table_address q))by(change(leaf_table_slot(state_frame en2)bs 72(table_address q));rewrite Entry2;change(leaf_table_slot(state_frame g)bs 72(table_address q));rewrite En;exact Slot72).
destruct(returning_block_mark en2 fin2 bs(table_address q)rv2 Ce2 Bs2 Sl2 Exec2)as(en3 & fin3 & v3 & key3 & Entry3 & Exit3 & _ & T3 & K3 & V3 & Body3).
assert(R3:reusable_instance_ready en3 hs q)by(exact(reusable_ready_frame en2 en3 hs q Entry3(reusable_ready_frame g en2 hs q Entry2(reusable_ready_frame s g hs q En Rq)))).
assert(H3:heap_ptr_at en3 hs)by(change(heap_ptr_at(state_frame en3)hs);rewrite Entry3;change(heap_ptr_at(state_frame en2)hs);rewrite Entry2;exact Hg).
assert(M3:mapped en3)by(change(mapped(state_frame en3));rewrite Entry3;change(mapped(state_frame en2));rewrite Entry2;change(mapped(state_frame g));rewrite En;exact(path_mapped _ _ _ _ M Full)).
assert(Keep3:forall b len c,K b len ->contained_word b len c ->memory fin3 c=memory en3 c).
{ intros b len c Kb Cc;destruct(KBd hs b len Hs Kb)as(B1 & B2 & B3 & _).
exact(reusable_set_segment en3 fin3 hs q key3(n2w 1)v3 R3 H3 Ms M3 T3 K3 V3 Body3 b len c B1 B2 B3(proj1(apart_as_segments K q)Kq b len Kb)Cc). }
assert(He2:heap_ptr_at en2 hs)by(change(heap_ptr_at(state_frame en2)hs);rewrite Entry2;exact Hg).
destruct(returning_marked_heap_floor(function_body guestFn_record_pre_state_read)en2 fin2(w2n hs)rv2 Ce2 eq_refl eq_refl eq_refl(ex_intro _ hs(conj He2(conj(N.le_refl _)Ms)))Exec2)as(hb & Hf2 & HbB).
assert(Hb:heap_ptr_at before hb)by(change(heap_ptr_at(state_frame before)hb);rewrite Next2;exact Hf2).
assert(Cb:code before=guest_table)by(exact(path_code _ _ (proj1 M) _ _ (reached_trans _ _ _ _ _ _ Full(reached_trans _ _ _ _ _ _ G Visit2)))).
assert(ToB:reached Qz1e.entry_call start after_block_read before)by(exact(reached_trans _ _ _ _ _ _ Full(reached_trans _ _ _ _ _ _ G Visit2))).
assert(NibB:FLOOKUP(globals before)nibble_key=Some(ValWord nib)).
{ rewrite(output_descendant_nibble_origin input ctxt s0 k out before _ D Root(reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ G Visit2))),<-(output_descendant_nibble_origin input ctxt s0 k out s _ D Root At);exact Nib. }
pose proof(reached_return_time _ _ _ _ Visit2)as TimeW;change(evaluate(builder_read_body false,g))with(evaluate(block_lookup_tail,g))in Read;rewrite Read,RunW in TimeW;cbn[snd]in TimeW.
assert(KeepW:forall b len c,K b len ->contained_word b len c ->memory last2 c=memory before c).
{ intros b len c Kb (C1 & C2);destruct(KBd hs b len Hs Kb)as(B1 & B2 & B3 & B4).
assert(Lo1:w2n nib+64<=w2n c /\w2n sponge_frontier<=w2n c)by(unfold lo in B4;lia).
apply(witness_word_kept before last2 c v Cb);[|exact RunW].
exact(initialized_witness_word input ctxt s0 k before last2 hb nib c lower v D ToB Hb(proj2 HbB)ltac:(lia)NibB(proj1 Lo1)(proj2 Lo1)U P RunW ltac:(lia)). }
intros b len c Kb Cc.
change(memory(state_frame m)c=memory s c);rewrite Exit2;change(memory last2 c=memory s c);rewrite(KeepW b len c Kb Cc).
change(memory(state_frame before)c=memory s c);rewrite Next2;change(memory(state_frame fin2)c=memory s c);rewrite Exit3;change(memory fin3 c=memory s c);rewrite(Keep3 b len c Kb Cc).
change(memory(state_frame en3)c=memory s c);rewrite Entry3;change(memory(state_frame en2)c=memory s c);rewrite Entry2;change(memory(state_frame g)c=memory s c);rewrite En;reflexivity. }
destruct Reg as(RtM & hp2 & parts & records & zones & old & fresh & ai & Ptr & Dir & B & T & G2 & Strong & Sep & NameAI & WidthAI & StartAI & ReadyAI & _).
assert(hp2=hm)by(unfold heap_ptr_at in Ptr,Hm;rewrite Hm in Ptr;now injection Ptr);subst hp2.
pose proof RtM as(hm' & _ & _ & _ & Hm' & AlM & _).
assert(hm'=hm)by(unfold heap_ptr_at in Hm',Hm;rewrite Hm in Hm';now injection Hm');subst hm'.
assert(OriginB:builder_index_origin s m)by(exact(builder_index_origin_trans s g m(builder_index_origin_frame s g En)Origin)).
destruct(OriginB hm ai Hm ReadyAI NameAI)as(h0 & H0 & R0 & N0).
assert(h0=hs)by(unfold heap_ptr_at in H0,Hs;rewrite Hs in H0;now injection H0);subst h0.
pose proof(KAI hs ai Hs R0 N0)as ApartAI.
assert(Ha:heap_ptr_at a hm)by(change(heap_ptr_at(state_frame a)hm);rewrite After;exact Hm).
assert(RA:instance_ready a hm ai)by(change(instance_ready(state_frame a)hm ai);rewrite After;exact ReadyAI).
assert(NA:FLOOKUP(globals a)(builder_index_name false)=Some(ValWord(table_address ai)))by(change(FLOOKUP(globals(state_frame a))(builder_index_name false)=Some(ValWord(table_address ai)));rewrite After;exact NameAI).
assert(AlA:aligned 3 hm)by exact AlM.
assert(SB:sourceBase<=w2n hm)by(unfold lo in L;change(w2n sponge_frontier)with 2701132496 in L;unfold sourceBase;lia).
assert(Bounds:forall b len,with_builder_buffer K buf b len ->88<=w2n b /\24<=len /\w2n b+len<=w2n hm).
{ intros b len [Kb|(-> & ->)];[destruct(KBd hs b len Hs Kb)as(B1 & B2 & B3 & _);lia|unfold lo in L;change(w2n sponge_frontier)with 2701132496 in L;lia]. }
destruct(index_allocation_updates_row_origin start a z hm ai buf ret K M(declaration_base _ _ _ D)(reached_trans _ _ _ _ _ _ Full A)Ha AlA SB(proj2 HmB)WidthAI RA ApartAI Bounds Align ltac:(pose proof(w2n_lt tx);lia)Key NA Alloc)as(top & arrays & _ & _ & _ & _ & _ & _ & KeepZ).
intros b len c Kb Cc.
change(memory(state_frame t)c=memory s c);rewrite Exit;change(memory z c=memory s c).
rewrite(KeepZ b len c Kb Cc);[|pose proof(KBf b len Kb)as Sa;destruct Cc;unfold segment_apart in Sa;lia].
change(memory(state_frame a)c=memory s c);rewrite After;change(memory m c=memory s c);exact(KeepM b len c Kb Cc).
Qed.
End Qz1e46.

Module Qz1e47.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import SourceSemantics Parameters.
Import Qz1d1d Qz19a9 Qzd5b Qzc08 Qzc09 Qzc06 Qz670 Qz19d2 Qz1 Qz1c6 Qz4f Qz159 Qz1d1c Qzd4 Qz18 Qz81 Qz16b8 Qzebc Qz6a4 Qz473 Qze05 Qz8a9 Qz318 Qz5 Qz3.
Import extra.
Import panLang.
Import panSem panProps.
Import lemmas.
Import Qz5 Qz3 Qz159 Qz4f Qz18 Qz55 Qz54 Qz81 Qz16b8 Qz19a8 Qzefe Qzebc Qzc08 Qz670 Qz123d Qz1c6 Qzfbb Qzd4 Qz1 Qz4a Qz16fc.
Import Qz11ab Qzef0 Qzeed.
Import Qz6a8 Qz6aa.
Import alignment.
Import Qz6a4 Qz8f2.
Import Qzd5d.
Import Qz8b8.
Import Qz957.
Import Qz5d5 Qzaff Qz4a Qzb00 Qzaea.
Import words.
Import Qz5 Qz3 Qz81 Qze1 Qze0 Qz5bf Qz17c Qz3ad Qz5c0 Qz317 Qz600 Qz5fa Qz5ff Qz382 Qz3b3 Qz1 Qz3ab Qz333 Qz3ac ProtectedGlobal Qz6ac Qz628 Qz318.
Import Parameters.
Import Qz6ad Qz876 Qz877 Qz32b Qz330 Qz88f Qz8f Qz173 Qz7 Qz55 Qz8c Qz18.
Import Qze3 Qz4ff Qz32a Qz890 Qz8b9 Qz8d0 Qz4a6 Qz4a5 Qz4f9 Qz3b8 Qz1e Qzf7 Qz159 Qz4f Qz31e Qz2db.
Import SourceSemantics.
Import Qz23 Qz453 Qz8d4 Qz6aa Qz6a4 Qz6a6 Qz6a5 Qz184 Qz64a Qz1e Qz874.
Import Qz8cb Qz8dd Qz676.
Import Qz8de.
Import Qz450 Qzd4 Qz1 Qz67 Qz8c Qz8ec Qz8eb.
Import Qz8f3 Qz8ea Qz32a Qz876 Qz8e6 Qz32b Qz7c5 Qz8f4 Qz362 Qz883 Qz44a Qz2ac Qz173 Qze6 Qz55.
Import Qz8fd Qz8fe Qz8ff Qz8f6.
Import Qzae4 Qzae5.
Import Qzb01 Qzae6.
Import Qzb02 Qzb03 Qzb1d Qzb5f Qzb9c Qzb1e Qzb5c Qzb5b Qz82c Qz908 Qz44f.
Import Qzb9d Qzba0.
Import Qz31b Qzc4a Qzc53 Qzc54.
Import Qzc55 Qzc7f Qzc80 Qzc75 Qz1c6.
Import Qzc81 Qzc87 Qzc85 Qzc88 Qz624 Qz8f.
Import Qzcab Qzcac Qzc77 Qzc63 Qzc60 Qzfc Qz2e9 Qz4fa Qz4ff Qzc49 Qz63 Qz17c.
Import Qzcad Qz1c2 Qz8f5.
Import Qzcb0 Qzcaf Qz1c3 Qzcb3 Qzcb8.
Import Qzcb9 Qzd1f Qzd20 Qzd21 Qzd22 Qzd23.
Import Qzd45 Qzd43 Qzd41 Qzd46.
Import Qzd57 Qzd58 Qzcc1 Qzcc3 Qzcc2 Qz54.
Import Qz8f2 Qzc0b.
Import Qzd59 Qzc08 Qzcca Qzcb7 Qzd5a Qzd4f Qzd52.
Import Qzc09 Qz8c5 Qzd5b Qz5ad Qzc06.
Import Qzd5c Qzd5e Qzd60.
Import Qzd61 Qzd62 Qzd64.
Import Qze96.
Import Qz6f5 Qzeb3 Qzebc Qzeb2 Qzc0c Qzd65 Qze97 Qz159 Qz4a Qz508.
Import Qzed3 Qzef0 Qzeef Qzef5 Qze99 Qz670.
Import Qzef6 Qzde.
Import Qz1344 Qzed2 Qzf0c Qzf21 Qzf45.
Import Qz1d96 Qz19a9 Qz1345.
Import asm.
Import Qz1024 Qz102a Qz3ae Qz332 Qz318 Qz7c1 Qzc54 Qz3ab Qz11ed Qz382 Qz17a.
Import list.
Import alist.
Import Base.
Import Qz3 Qz5 Qz1 Qz2c8 Qz2b5 Qz17b Qz2c Qz899 Qz8b0 Qz378 Qz101d Qzde.
Import Qz4a Qzd4 Qz8b1 Qz8b5 Qz1bd Qz1da Qz1a9 Qz1b3 Qz81 Qz54 Qz8b6 Qzd65.
Import Qzd66 Qzddd Qz18 Qz17c ProtectedGlobal Qz159 Qz4f Qze3 Qzdde Qze65 Qz2ee Qz2c2.
Import Qz3c8 Qzc Qz10 Qz8c Qz190 Qz4c6 Qz473 Qze66 Qz4c0 Qz4b7.
Import Qze67 Qze6a Qze68 Qz173 Qz479 Qz31e Qze50 Qzdf7 Qz2ac Qz120 Qzdb Qze1.
Import Qze6b Qze6c Qz477 Qz55 Qze72 Qze73 Qze6f Qze71 Qz4f5 Qze8f Qze8e PlacedSites.
Import Qzfc7 Qzfc8 Qzfc9 Qz4c4 Qzf24 Qz60f Qz68 Qz149 Qz3d2 Qzfd3 RunInvCont Qzfca.
Import Qze89 Qzfcc SiteEm Qzfbe Qzfbd Qzfa9 Qzfaf Qzf98 Qzfbb.
Import Qzfbc Qzfa1 Qzfcf Qzfd4 Qzfd5 Qzfd1 Qz459 Qz458 Qz45c Qze82 Qze78 Qzfd6.
Import Qze79 HandlerFam3 Qzfd7 CoreSites2 Qzfa3 Qzfc3 Qze7a Qze7e Qze7d Qze77 CoreSites3.
Import Qz100d Qz17d Qz9d Qz1a8 Qz100e Qz63 Qz67 Qz2ef Qz100f Qzc14 Qz4f9 Qz1010.
Import Qzfb5 Qzfb4 Qzea Qzfab Qz18e Qzf9f Qzdd Qzf9e Qz1011 Qz1018 Qz1019 Qz101a.
Import Qz101c Qz418 Qz416 Qz414 Qz7 Qzfbf Qz1017 Qz4d Qz1c6 Qz101e Qz97d Qz101f.
Import Qz1020 Qz1021 Qz1022 Qz1023 Qz1029 Qz5ff Qz1114 Qz333 Qz3ad Qz2db Qz1e Qz3ac.
Import Qz319 Qz5be Qz11e9 Qz11df Qz11e0 Qz11e7 Qzdfc Qz3b7 Qz1009 Qz11ea Qzaa9.
Import Qzbcc Qzab2 Qz873 Qz874 Qz708 Qz82 Qzfda Qz1c3 Qz6fe Qzfdb.
Import Qzcef Qzfdd Qzfde Qzbce Qzab1 Qz150 Qz898 Qzcf0 Qz5c0 Qz44f.
Import Qz32a Qz23 Qz31b Qz31f Qz6ad Qzcfc Qz44a Qz45a Qzaac Qz3de Qz41a Qz64a.
Import Qz649 Qz629 Qz627 Qz3b3 Qz5f9 Qz317 Qz5fb Qz381 Qz8e9 Qzd03 Qz5bf.
Import Qzfe0 Qz5d5 Qz5bd Qz61c Qz630 Qz5fa Qz88f Qz5fc Qz316 Qz330.
Import Qz5fd Qz64e Qz389 Qz32b Qz329 Qze97 Qz62d Qz709 Qzaa7 Qz331 Qz600 Qz647.
Import Qzff0 Qzfef Qzff1 Qz16f Qz8f Qz5bb Qz697 Qzcf1 Qzab6 Qzfdc.
Import Qzfee Qzfe1 Qzef Qzd0 Qza1 Qzed Qzf0 Qzf1 Qz4c Qz42 Qzf2 Qz3a0.
Import Qzf3 Qz2c5 Qz4e8 Qz610 Qz2ec Qz3e4 Qze74 Qz88c Qze75 Qze76 Qze7f.
Import Qze80 Qz6b4 Qz456 Qz2df Qze83 Qze84 Qze87 Qze88 Qz2c4 Qzfa6 Qzd7b Qz2b8.
Import Qz304 Qzfa7 Qzfd0 Qzff2 Qzff8 Qzff9 LowCells Qzffa Qzffb Qzffe Qzfff Qzdbc.
Import Qz6f5 Qz1000 Qz1001 Qz1002 Qz4a2 Qz1003 Qz1007 Qz450 Qz4a6.
Import Qz4a5 Qz11eb Qz11ec Qz1004 Qz1006 Qzd75 Qz4a1 Qz1005 Qz11e8 Qz11e2 Qz8c7.
Import Qzcb7 Qzd5d Qzd64 Qzd5e Qz8b7 Qz8f2 Qz10d5 Qz679 Qzbfc Qz1197 Qz8b8 Qz906.
Import Qz1195 Qz1196 Qz8d7 Qz115c Qz116d Qz1136 Qzcca Qz876 Qz6ac Qzccc Qz10aa Qzd51.
Import Qz1191 Qz1194 Qzab5 Qz109b Qz1190 Qz118b Qz117f Qz1182 Qz1180 Qz114a Qz111f Qz1157.
Import Qz114e Qzdd7 Qz8c3 Qzdd9 Qzcdb Qz1099 Qz1181 Qzde2 Qzd60 Qz670 Qzd71 Qz8c5.
Import Qz6aa Qz6a5 Qzc0c Qze30 Qzf34 Qz118f Qzc08 Qz184 Qz662 Qz11e3 Qz957 Qzaff.
Import Qzb00 Qzaea Qze0 Qz628 Qz877 Qz4ff Qz890 Qz8b9 Qz8d0 Qz3b8 Qzf7 Qz453.
Import Qz8d4 Qz6a4 Qz6a6 Qz8cb Qz8dd Qz676 Qz8de Qz8ec Qz8eb Qz8f3 Qz8ea.
Import Qz8e6 Qz7c5 Qz8f4 Qz362 Qz883 Qze6 Qz8f5 Qz8fd Qz8fe Qz8ff Qz908 Qz8f6.
Import Qzae4 Qzae5 Qzb01 Qzae6 Qzb02 Qzb03 Qzb1d Qzb5f Qzb9c Qzb1e Qzb5c Qzb5b.
Import Qz82c Qzb9d Qzba0 Qzc4a Qzc53 Qzc55 Qzc7f Qzc80 Qzc75 Qzc49 Qzc81 Qzc87.
Import Qzc85 Qzc88 Qz624 Qzcab Qzcac Qzc77 Qzc63 Qzc60 Qzfc Qz2e9 Qz4fa Qzcad.
Import Qz1c2 Qzcb0 Qzcaf Qzcb3 Qzcb8 Qzcb9 Qzd1f Qzd20 Qzd21 Qzd22 Qzd23 Qzd45.
Import Qzd43 Qzd41 Qzd46 Qzd57 Qzd58 Qzcc1 Qzcc3 Qzcc2 Qzc0b Qzd59 Qzd5a Qzd4f.
Import Qzd52 Qzc09 Qzd5b Qz5ad Qzc06 Qz663 Qzc07 Qzd5f Qzd6f Qz6a8 Qzdda Qz455.
Import Qz2f2 Qz197 Qzcee Qzd14 Qzd13 Qzddb Qze2e Qz927 Qze2f Qz64 Qz11e4 Qz11e5.
Import Qz11e6 Qzde0.
Import Qz11ff.
Import panProps.
Import finite_map alist.
Import Qzff4 Qz11f2 Qz11f5 Qz11f4 Qz1200 Qz1201.
Import Qz1202 Qz11f6 Qz11f1 Qz1204 Qz1207 Qz1205 Qz1208.
Import Qzc74 Qz120b Qz11f7 Qz11f8 Qz11f9 Qz11fa.
Import Qze86 Qz11ef Qz11ee Qz11f0 Qz49e Qz11fb Qz75 Qz76 Qze43 Qz5f7 Qz11f3.
Import Qz87 Qz4e Qz334 Qz335 Qz40 Qz88 Qz11c Qz7b Qz336 Qz337.
Import Qz369 Qz7e Qz2d7 Qz2b0 Qz7c Qz2b1 Qz207 Qz7f Qz365 Qz175 Qzdf.
Import Qz393 Qz35d Qz364 Qz51 Qz65 Qz2 Qz394 Qz50 Qz395 Qz396.
Import Qz1c Qz26 Qz1c5 Qz398 Qz38b Qz30a Qzc3 Qz399 Qz79 Qz39a Qz39c.
Import Qz39b Qz39d Qz39e Qz39f Qz3a1 Qz3a2 Qz3a3 Qz3a4 Qz3a5 Qz35c Qz3a6 Qz3a9.
Import Qz93 Qz3e9 Qz3e8 Qz3ea Qz3eb Qz30f Qz309 Qz3ec Qz443 Qz446 Qz447.
Import Qz448 Qz449 Qz411 Qz440 Qz44e Qz44d Qz44b Qz2f0 Qz2f1 Qz313 Qz2f4 Qz2dc.
Import Qz2e0 Qz45b Qz45f Qz454 Qz1b4 Qz5d7 Qz32d Qz5d8 Qz5f6 Qz460.
Import Qze8b Qz481 Qz3e6 Qzff3 Qze4b Qzff6 Qzff7 Qz11fc Qz11fd Qz895 Qz1008 Qz11fe.
Import Qz466 Qz321 Qz326 Qz327 Qz328 Qz2ea Qze7 Qz3b5 Qz3b6 Qz3b9 Qz3ba.
Import Qz9f Qz3bc Qz4a0 Qz2e8 Qzf5 Qz74 Qz376 Qz385 Qz384 Qz4a7 Qz4a8 Qz8da.
Import Qz8be Qz8db Qz8bc Qz8cc Qz8ae Qz776 Qz2da Qz64f Qz320 Qzd76 Qzdc3.
Import Qz120c Qz1215.
Import Qz1206 Qzafc Qzaf9 Qz1209 Qz120a Qz1210 Qz1214 Qz1213 Qz4 Qz120f Qz120d.
Import Qz625 Qz204 Qz8 Qz38c Qz41b.
Import Qz121b Qz121a.
Import Parameters SourceSemantics.
Import option.
Import Qz1219 Qz1216 Qz1217 Qz1218 Qzc91 Qzc8f Qz2aa Qzc92 Qzc8d Qzc8e Qz171 Qz170.
Import Qz1c7 Qz38f Qz44 Qz43 Qzc8a Qz56 Qz13 Qzc90 Qz0 Qz28 Qz84 Qz12.
Import Qz2ab Qz4b4 Qzc8b Qzc8c Qz39 Qz3a.
Import Qz11c7 Qz96b Qz96c Qz8d4 Qz624 Qz120d Qz6ad Qz625 Qz121a Qz121c.
Import Qz8e8 Qz154 Qz62f Qz631 Qz632 Qz645 Qz646 Qz640 Qz5ae Qz158.
Import Qz189 Qz16b Qz648 Qz50e Qz607 Qz5af Qz54b Qz64b Qz64c Qz5b9 Qz64d Qz515.
Import Qz5b7 Qz653 Qz652 Qz654 Qz659 Qz65a Qz672 Qz66f Qz673.
Import Qz153 Qz674 Qz14e Qz521 Qz151 Qz527 Qz560 Qz585 Qz549 Qz535 Qz581 Qz51e.
Import Qz675 Qz691 Qz68f Qz683 Qz68b Qz692 Qz5ba Qz67a Qz693 Qz677 Qz6a3.
Import Qz6a2 Qz6a7 Qz6a9 Qz8d1 Qz8d2 Qz8d3 Qz88e Qz8df Qz96a.
Import Qz121d Qz121f Qzc85.
Import Qzc84 Qzcc7 Qzcc6 Qz121e.
Import Qz122a Qz1229.
Import Qz1228 Qz31a Qz31c Qz31d Qz49 Qz1226 LinRel Qz1225 Qz1220 Qz1221 Qz1222 LinDom.
Import Qz363 Qzc9 Qz1227.
Import Qz122b Qz1230 Qz124a Qz1249 Qz1210.
Import ZArith.
Import Qz1211 Qz1212 Qz122d Qz122e Qz122f Qz1239 Qz1233 Qz123f Qz1241 Qz123d Qz1232 Qz123b.
Import Qz123e Qz4f2 Qz623 Qzbcd Qz1245 Qz1244 RmdEffect ShaEffect.
Import Qz124b.
Import Qz1260 Qzca8 Qz121a Qz121d Qz121f Qzc85 Qz11f7.
Import Qz419 Qz124c Qz124f Qzbb3 Qzc82 Qz1251 Qz608 Qz1253 Qz1014 Qz1254 Qzfdf.
Import Qz1255 Qz1256 Qz1257 Qz125a Qzc94 Qzca9 Qz125b Qz125c Qzca7 Qz125d Qz125e.
Import Qz125f Qzc93 Qz1238 Qz1236 Qz1237 Qz122c Qz1235 Qzc9b Qz1261.
Import Qz1262 Qz1263 Qz1264 Qz1265 Qz1266 Qz1267 Qz126b Qz126d Qz126e Qz126f.
Import Qz1216 Qz1024 Qz1022 Qz101a Qzc14 Qz1010 Qz101e Qzff8.
Import Qz189 Qz187 Qze94 Qz155 Qz17e Qz16b Qz159 Qz184 Qz16c Qz167 Qz14e Qz153 Qzd4.
Import Qz629 Qz627 Qz2b5 Qz318 Qz17b Qze78.
Import Classical.

Import Qz81 Qz31e Qz1 Qzdca Qz4f Qz67 Qz7 Qz86 Qz16a Qzef Qz11fd Qz1011 Qz1262 Qz101e Qzc14 Qz49.

Import Qz41a Qz41b Qz416 Qz414 Qz44f.
Import Qz190 Qz18e Qz1018 Qz1017 Qz8c Qz17d Qz4f5.
Import Qz1381 Qz1380 Qz6aa.
Import Qz152d Qz1528 Qz1387 Qze77 Qz318 Qz382 Qz1384 Qz5 Qzdf7 Qz6ac.
Import Qz152e Qz1343 Qzf20 Qz152f Qz1530 Qz1385 Qz8f Qzef6 Qzf83 Qzf13 Qz9d Qz137b Qzf18.
Import Qz1531 Qz138a Qz1389 Qz1388 Qz126e Qz1218 Qz1270 Qz8b7 Qzdf2.
Import Qz1567 Qz1537 Qz1536 Qz1010 Qz40 Qz1560 Qz5f3 Qz155a Qz1558 Qz155c Qz2ac Qz1540.
Import Qz1382 Qz54.
Import Qzd5e Qzd5d.
Import Qzf0d Qzed2.
Import Qz156a.
Import Qz145e Qz679 Qz6a3.
Import Qzdd3 Qz1468 Qz1469 Qz146c Qzd54 Qz6ad Qz17c Qz1431 Qz146b Qz143c Qz18 Qz1c6 Qz1465.
Import Qz156d.
Import Qzf7b Qzf7d Qz10bf Qzf79.
Import Qz156f Qz154a.
Import Qz1663.
Import Qzc0c Qzef0.
Import Qz1665.
Import Qz156e Qz1378 Qz153e Qzed5.


Import Qz1669 Qz1667.

Import Qz166b Qz1664 Qz1550.
Import Qz1532 Qz155d.
Import Qz1671 Qz1672.
Import Qz1570 Qz1666 Qz66e.
Import Qz1674 Qzdcd Qz11b8.
Import Qz1675 Qz1677 Qz1533 Qzdcb Qz55.
Import Qz1668 Qze9f Qzeb3 Qze9a Qz378.
Import Qz1678 Qz1673 Qz166d Qz166c Qz1466.
Import Qz6a6 Qz6a5 Qz676 Qz8c5 Qz6a7.
Import Qz167a Qz156c Qz1569.
Import Qz1679 Qz1566 Qz1551 Qz1556 Qz167b Qz11fb Qz1383 Qz1568.
Import Qz166a Qz156b.
Import Qz167d Qz16b6 Qz16b5 Qzc08 Qz159 Qz1321 Qz1524 Qz1522 Qz1386 Qz1ba Qzd52.

Import Qzd66.
Import Qz670 Qze97 Qze96 Qze98.
Import Qzddd.
Import Qze99 Qzd60 Qz184 Qzd62 Qzd65 Qzd4 Qz4a.
Import Qz1345 Qzeed Qzebc Qz11ab Qzf0c Qz6f5 Qzde.
Import ffi.
Import Qz2ef Qz1c5 Qza1 Qz1623 Qz1643 Qz1393 Qz150 Qz676 Qz318 Qz19be Qz19c0 Qz19bf Qz19ce Qz19cc Qz44f Qzc14 Qzd0 Qz3ac Qz333 Qz3ad Qz31b Qz5f3 Qz41a Qze0 Qz67 Qz14d3 Qz5bf Qz40 Qz601 Qz13a3 Qz1c Qz64 Qz6a4 Qz66f Qzf7 Qz74 Qz600 Qz173 Qz1615 Qz5bc Qz19cf Qz19d1 Qzf5 Qz14fd.
Import Qz19d2 Qz8f Qz675 Qz158 Qz1035 Qz1345.
Import Qz1e31 Qz16b9 Qz1e32 Qz1e33 Qz1321 Qzeed.
Import Qz19a9 Qzeff.
Import Qz8b7.
Import Qz102c Qzc09 Qz4a Qzd5e Qzd5d Qz8c5 Qzc0c Qz6a8 Qzd60 Qz6a5 Qz6aa Qzd70 Qzd64 Qze78 Qz8c2.
Import Qz1157 Qz114e Qz10e1 Qz107e.
Import Qz143e Qz143f Qz118b.

Import Qz17c9 Qz16af Qz1788 Qz16ac.
Import Qz116d Qz1573 Qz15bb Qz170b Qz170c Qz1e34 Qz15bc.
Import Qz1e35 Qz1e36 Qz1e37.
Import Qz1436 Qzd5f Qz114b Qz114a Qz114d Qz111f Qz1147 Qz114f Qz1136 Qz1104 Qz1103 Qz1437 Qz17c Qze1 Qz2ac.
Import Qz1438 Qz143b.
Import Qz1439 Qz1101.
Import Qz1571.
Import Qzc08 Qze98 Qzc06 Qz10ed Qzc07 Qze99 Qz663 Qz670 Qz159 Qz81 Qzd4 Qz4f Qz184 Qze3 Qz54 Qz18 Qz1e Qz5 Qz3 Qz1 Qz378.
Import Qz1378 Qzed5 Qzefe Qz11a9 Qz1570 Qz671 Qz672 Qz5ad Qze96 Qzf79.
Import Qz1830.
Import Qz1831.

Import Qz143c Qzf0d Qze97 Qzd65 Qz1396 Qz1433 Qz10e4 Qzd62.
Import Qz1458 Qz145d Qz662 Qz673.
Import Qz1787 Qz1395.
Import Qz1e38 Qz1832 Qzebc Qz66e Qzeb3.
Import Qz1e39 Qz1e3a.
Import Qz1785 Qz1783 Qz118c.
Import Qz1e3b Qz1e3c Qz19a8 Qzed2.
Import Qz170e Qz1e46.
Import pan_commonProps.
Import Qz8f2 Qz1393 Qzd41 Qz44f.
Import Qz118b Qzd64 Qz8b7 Qz114e Qz1157 Qz10e4 Qzed2 Qzc08 Qzc09 Qz1390 Qz10e3 Qz116d Qz1144 Qzd5a Qzd5e Qz10e0 Qz10e1 Qzcb7.
Import Qz1394.
Import Qz6a5 Qze9a Qze9b Qze9f Qz10c2 Qze3 Qze1 Qz184 Qz378 Qz6a4.
Import Qz107e Qz114b Qz114a Qz111f Qz118d Qz1180.
Import Qzd65 Qzd4 Qz3 Qz1 Qzd57 Qz4a Qzd52 Qzdcd Qz18 Qz2ac Qzd5d Qzf19 Qz54 Qz81 Qzdd3 Qze97 Qz5 Qz670 Qz159 Qz4f.
Import Qze99 Qzc0c Qz6aa Qzd60 Qz6a8 Qzd5b Qz8c5 Qzc06 Qzf0d.
Import Qz1395 Qz114d Qz118c.
Import Qz1396 Qz15bb Qz1136 Qz1105.
Import Qz16af Qz16ac Qz15c5 Qz1321 Qze98.
Import Qzd62.
Import Qz171c.

Import Qz1785 Qz1783.
Open Scope N_scope.
Local Abbreviation union_body := (function_body guestFn_htab_union_into).
Local Abbreviation setter := (function_body guestFn_htab_set).

(* The registered scan across a warm_address call, stated at the inner setter exit z (memory/globals of z = of t). *)



(* Same across warm_address with the directory read cover X: kept into the callee by registered_scan_keeps_read_cover (no writes yet), then across the setter. *)
Theorem warm_address_scan_cover {F}(s t:state 64 F)(X:word 64->N->Prop) child r hp a ret bs pl rows n bo arr tx log buf cell dir floor packet(endp:word 64)msg fence first owns:
mapped s ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord child) ->gas_cell s child 168=Word(table_address r) ->
has_word s(strlit "addr")a ->truncate_row s hp r ->heap_ptr_at s hp ->aligned 3 hp ->w2n hp<=w2n heap_limit ->
table_bytes r<=24 ->aligned 3 a ->w2n a+24<=w2n hp ->apart_from(fun b len=>b=a /\len=24)r ->
evaluate(function_body guestFn_warm_address,s)=(Some(panSem.Return ret),t) ->
gas_cell s msg 152=Word(table_address r) ->
read_covered_scan s bs pl rows n bo arr tx log buf cell dir floor packet(w2n endp-w2n packet)msg fence first owns X ->index_message_separation s msg ->
covers_runtime_lookup s bs tx msg owns X ->
(forall ix,FLOOKUP(globals s)(builder_index_name false)=Some(ValWord(table_address ix)) ->instance_ready s hp ix ->forall b n0,instance_segments ix b n0 ->X b n0) ->
owns bs 80 ->owns tx 72 ->owns fence(w2n first-w2n fence) ->
exists z:state 64 F,mapped z /\memory_globals t=memory_globals z /\memaddrs t=memaddrs z /\be t=be z /\
(read_covered_scan z bs pl rows n bo arr tx log buf cell dir floor packet(w2n endp-w2n packet)msg fence first owns X /\index_message_separation z msg) /\
(forall b len a0,owns b len ->contained_word b len a0 ->memory z a0=memory s a0) /\
(exists h0 top target arrays,heap_ptr_at s h0 /\reusable_instance_ready s h0 target /\heap_ptr_at z top /\table_address target=table_address r /\
truncate_row z top(replace_arrays target arrays) /\(replace_arrays target arrays=target \/w2n h0<=w2n(array_keys arrays))).
Proof.
intros M Ev Slot Ha Tr H Al Lim Bytes Aa Ka Ap Run S152 Scan Ix Cov IxCov Bo To Fo.
destruct warm_address_facts as(Bd & Tset).
rewrite Bd in Run.
pose proof(fun Hf=>returning_sequence _ _ s t ret Hf Run)as RS;destruct(RS eq_refl)as(u & Call & Rt).
destruct(call_none _ _ s u Call)as(b & ls & rt & v & z & En & Body & Eu).
destruct(checked_scalar_call_argument s(strlit "htab_set")_ b ls rt _ _ _ 0%nat(strlit "t")
(panLang.Load One(Op asm.Add[Var Global(strlit "ev");panLang.Const(n2w 168)]))(proj1 M)En Tset eq_refl eq_refl)as(tab & -> & Etab & Ht).
destruct(checked_scalar_call_argument s(strlit "htab_set")_ _ ls rt _ _ _ 1%nat(strlit "key")(Var Local(strlit "addr"))(proj1 M)En Tset eq_refl eq_refl)
as(kw & _ & Ek & Hk).
destruct(checked_scalar_call_argument s(strlit "htab_set")_ _ ls rt _ _ _ 2%nat(strlit "value")(panLang.Const(n2w 1))(proj1 M)En Tset eq_refl eq_refl)
as(vw & _ & _ & Hv).
cbn[eval lookup_kvar]in Ek;unfold has_word in Ha;rewrite Ha in Ek;injection Ek as <-.
assert(Etr:tab=table_address r).
{ pose proof(load_glob_w s _ child 168 tab Ev Etab)as Sl;rewrite Slot in Sl;injection Sl as E0;exact(eq_sym E0). }
subst tab.
set(e2:=set_locals ls(dec_clock s))in *.
assert(Me2:mapped e2)by exact M.
assert(Tr2:truncate_row e2 hp r)by exact(truncate_row_data s e2 hp r eq_refl eq_refl eq_refl Tr).
assert(H2:heap_ptr_at e2 hp)by exact H.
pose proof(read_only_sound(fun _=>false)ltac:(intros f Bad;discriminate Bad)(panLang.Return(panLang.Const(n2w 0)))eq_refl u t _
ltac:(rewrite Eu;exact(eq_trans(evaluate_code_invariant _ _ _ _ Body)(proj1 M)))Rt)as Dt.
destruct(evaluate_invariants _ _ _ _ Body)as(Dz & _ & Bz & _).
destruct(evaluate_invariants _ _ _ _ Rt)as(Dt' & _ & Bt' & _).
assert(Mt:memory t=memory z)by(pose proof(f_equal fst Dt)as E0;cbn in E0;rewrite E0,Eu;reflexivity).
assert(Gt:globals t=globals z)by(pose proof(f_equal snd Dt)as E0;cbn in E0;rewrite E0,Eu;reflexivity).
assert(Dmt:memaddrs t=memaddrs s)by(rewrite Dt',Eu;exact Dz).
assert(Bmt:be t=be s)by(rewrite Bt',Eu;exact Bz).
assert(Strong:forall h target,heap_ptr_at e2 h ->reusable_instance_ready e2 h target ->table_address target=table_address r ->
truncate_row e2 h target /\resident_table_query(table_address target)h(array_keys(table_arrays_at target))(array_nodes(table_arrays_at target))
(array_order(table_arrays_at target))(array_capacity(table_arrays_at target))(table_stride target)a(table_bytes target)).
{ intros h target Hh Rt0 Ad.
assert(Eh:h=hp)by(unfold heap_ptr_at in Hh,H2;rewrite H2 in Hh;injection Hh as ->;reflexivity);subst h.
assert(Et:target=r)by exact(eq_sym(reusable_address_unique e2 hp hp r target(proj1 Tr2)Rt0(eq_sym Ad)));subst target.
split;[exact Tr2|exact(allocated_region_supplies_resident_query hp r a 3 Aa ltac:(cbn;lia)ltac:(cbn;lia)Ap)]. }
destruct(registered_scan_same_data s e2 bs pl rows n bo arr tx log buf cell dir floor packet(w2n endp-w2n packet)msg fence first owns M eq_refl eq_refl eq_refl eq_refl Fo
(conj(registered_scan_with_tables s bs pl rows n bo arr tx log buf cell dir floor packet(w2n endp-w2n packet)msg fence first owns _ Scan)Ix))as(_ & Ix2).
pose proof(registered_scan_keeps_read_cover s e2 bs pl rows n bo arr tx log buf cell dir floor packet endp msg fence first hp hp owns X M Scan H H2 Al(conj(N.le_refl _)Lim)Cov IxCov
(fun k _=>eq_refl)eq_refl eq_refl(fun b0 n0 a0 _ _=>eq_refl))as Scan2.
destruct(registered_warm_insertion_cover e2 z X bs pl rows n bo arr tx log buf cell dir floor packet(w2n endp-w2n packet)msg fence first(table_address r)a vw v owns
Scan2 Ix2 Bo To Fo S152 Strong Me2 Ht Hk Hv Body)as(ScIx & Frame & Moved).
exists z;split;[exact(conj(eq_trans(evaluate_code_invariant _ _ _ _ Body)(proj1 M))(eq_trans Dz(proj2 M)))|].
split;[unfold memory_globals;rewrite Mt,Gt;reflexivity|split;[exact(eq_trans Dmt(eq_sym Dz))|split;[exact(eq_trans Bmt(eq_sym Bz))|]]].
split;[exact ScIx|split;[exact Frame|]].
destruct Moved as(h0 & top & target & arrays & Hh0 & Rd0 & Ht0 & At0 & Tt0 & Or0).
exists h0,top,target,arrays;split;[exact Hh0|split;[exact(reusable_ready_frame e2 s h0 target eq_refl Rd0)|split;[exact Ht0|split;[exact At0|split;[exact Tt0|exact Or0]]]]].
Qed.
End Qz1e47.

Module Qz1e48.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import SourceSemantics Parameters.
Import Qz1d1d Qz19a9 Qzd5b Qzc08 Qzc09 Qzc06 Qz670 Qz19d2 Qz1 Qz1c6 Qz4f Qz159 Qz1d1c Qzd4 Qz18 Qz81 Qz16b8 Qzebc Qz6a4 Qz473 Qze05 Qz8a9 Qz318 Qz5 Qz3.
Import extra.
Import panLang.
Import panSem panProps.
Import lemmas.
Import Qz5 Qz3 Qz159 Qz4f Qz18 Qz55 Qz54 Qz81 Qz16b8 Qz19a8 Qzefe Qzebc Qzc08 Qz670 Qz123d Qz1c6 Qzfbb Qzd4 Qz1 Qz4a Qz16fc.
Import Qz11ab Qzef0 Qzeed.
Import Qz6a8 Qz6aa.
Import alignment.
Import Qz6a4 Qz8f2.
Import Qzd5d.
Import Qz8b8.
Import Qz957.
Import Qz5d5 Qzaff Qz4a Qzb00 Qzaea.
Import words.
Import Qz5 Qz3 Qz81 Qze1 Qze0 Qz5bf Qz17c Qz3ad Qz5c0 Qz317 Qz600 Qz5fa Qz5ff Qz382 Qz3b3 Qz1 Qz3ab Qz333 Qz3ac ProtectedGlobal Qz6ac Qz628 Qz318.
Import Parameters.
Import Qz6ad Qz876 Qz877 Qz32b Qz330 Qz88f Qz8f Qz173 Qz7 Qz55 Qz8c Qz18.
Import Qze3 Qz4ff Qz32a Qz890 Qz8b9 Qz8d0 Qz4a6 Qz4a5 Qz4f9 Qz3b8 Qz1e Qzf7 Qz159 Qz4f Qz31e Qz2db.
Import SourceSemantics.
Import Qz23 Qz453 Qz8d4 Qz6aa Qz6a4 Qz6a6 Qz6a5 Qz184 Qz64a Qz1e Qz874.
Import Qz8cb Qz8dd Qz676.
Import Qz8de.
Import Qz450 Qzd4 Qz1 Qz67 Qz8c Qz8ec Qz8eb.
Import Qz8f3 Qz8ea Qz32a Qz876 Qz8e6 Qz32b Qz7c5 Qz8f4 Qz362 Qz883 Qz44a Qz2ac Qz173 Qze6 Qz55.
Import Qz8fd Qz8fe Qz8ff Qz8f6.
Import Qzae4 Qzae5.
Import Qzb01 Qzae6.
Import Qzb02 Qzb03 Qzb1d Qzb5f Qzb9c Qzb1e Qzb5c Qzb5b Qz82c Qz908 Qz44f.
Import Qzb9d Qzba0.
Import Qz31b Qzc4a Qzc53 Qzc54.
Import Qzc55 Qzc7f Qzc80 Qzc75 Qz1c6.
Import Qzc81 Qzc87 Qzc85 Qzc88 Qz624 Qz8f.
Import Qzcab Qzcac Qzc77 Qzc63 Qzc60 Qzfc Qz2e9 Qz4fa Qz4ff Qzc49 Qz63 Qz17c.
Import Qzcad Qz1c2 Qz8f5.
Import Qzcb0 Qzcaf Qz1c3 Qzcb3 Qzcb8.
Import Qzcb9 Qzd1f Qzd20 Qzd21 Qzd22 Qzd23.
Import Qzd45 Qzd43 Qzd41 Qzd46.
Import Qzd57 Qzd58 Qzcc1 Qzcc3 Qzcc2 Qz54.
Import Qz8f2 Qzc0b.
Import Qzd59 Qzc08 Qzcca Qzcb7 Qzd5a Qzd4f Qzd52.
Import Qzc09 Qz8c5 Qzd5b Qz5ad Qzc06.
Import Qzd5c Qzd5e Qzd60.
Import Qzd61 Qzd62 Qzd64.
Import Qze96.
Import Qz6f5 Qzeb3 Qzebc Qzeb2 Qzc0c Qzd65 Qze97 Qz159 Qz4a Qz508.
Import Qzed3 Qzef0 Qzeef Qzef5 Qze99 Qz670.
Import Qzef6 Qzde.
Import Qz1344 Qzed2 Qzf0c Qzf21 Qzf45.
Import Qz1d96 Qz19a9 Qz1345.
Import asm.
Import Qz1024 Qz102a Qz3ae Qz332 Qz318 Qz7c1 Qzc54 Qz3ab Qz11ed Qz382 Qz17a.
Import list.
Import alist.
Import Base.
Import Qz3 Qz5 Qz1 Qz2c8 Qz2b5 Qz17b Qz2c Qz899 Qz8b0 Qz378 Qz101d Qzde.
Import Qz4a Qzd4 Qz8b1 Qz8b5 Qz1bd Qz1da Qz1a9 Qz1b3 Qz81 Qz54 Qz8b6 Qzd65.
Import Qzd66 Qzddd Qz18 Qz17c ProtectedGlobal Qz159 Qz4f Qze3 Qzdde Qze65 Qz2ee Qz2c2.
Import Qz3c8 Qzc Qz10 Qz8c Qz190 Qz4c6 Qz473 Qze66 Qz4c0 Qz4b7.
Import Qze67 Qze6a Qze68 Qz173 Qz479 Qz31e Qze50 Qzdf7 Qz2ac Qz120 Qzdb Qze1.
Import Qze6b Qze6c Qz477 Qz55 Qze72 Qze73 Qze6f Qze71 Qz4f5 Qze8f Qze8e PlacedSites.
Import Qzfc7 Qzfc8 Qzfc9 Qz4c4 Qzf24 Qz60f Qz68 Qz149 Qz3d2 Qzfd3 RunInvCont Qzfca.
Import Qze89 Qzfcc SiteEm Qzfbe Qzfbd Qzfa9 Qzfaf Qzf98 Qzfbb.
Import Qzfbc Qzfa1 Qzfcf Qzfd4 Qzfd5 Qzfd1 Qz459 Qz458 Qz45c Qze82 Qze78 Qzfd6.
Import Qze79 HandlerFam3 Qzfd7 CoreSites2 Qzfa3 Qzfc3 Qze7a Qze7e Qze7d Qze77 CoreSites3.
Import Qz100d Qz17d Qz9d Qz1a8 Qz100e Qz63 Qz67 Qz2ef Qz100f Qzc14 Qz4f9 Qz1010.
Import Qzfb5 Qzfb4 Qzea Qzfab Qz18e Qzf9f Qzdd Qzf9e Qz1011 Qz1018 Qz1019 Qz101a.
Import Qz101c Qz418 Qz416 Qz414 Qz7 Qzfbf Qz1017 Qz4d Qz1c6 Qz101e Qz97d Qz101f.
Import Qz1020 Qz1021 Qz1022 Qz1023 Qz1029 Qz5ff Qz1114 Qz333 Qz3ad Qz2db Qz1e Qz3ac.
Import Qz319 Qz5be Qz11e9 Qz11df Qz11e0 Qz11e7 Qzdfc Qz3b7 Qz1009 Qz11ea Qzaa9.
Import Qzbcc Qzab2 Qz873 Qz874 Qz708 Qz82 Qzfda Qz1c3 Qz6fe Qzfdb.
Import Qzcef Qzfdd Qzfde Qzbce Qzab1 Qz150 Qz898 Qzcf0 Qz5c0 Qz44f.
Import Qz32a Qz23 Qz31b Qz31f Qz6ad Qzcfc Qz44a Qz45a Qzaac Qz3de Qz41a Qz64a.
Import Qz649 Qz629 Qz627 Qz3b3 Qz5f9 Qz317 Qz5fb Qz381 Qz8e9 Qzd03 Qz5bf.
Import Qzfe0 Qz5d5 Qz5bd Qz61c Qz630 Qz5fa Qz88f Qz5fc Qz316 Qz330.
Import Qz5fd Qz64e Qz389 Qz32b Qz329 Qze97 Qz62d Qz709 Qzaa7 Qz331 Qz600 Qz647.
Import Qzff0 Qzfef Qzff1 Qz16f Qz8f Qz5bb Qz697 Qzcf1 Qzab6 Qzfdc.
Import Qzfee Qzfe1 Qzef Qzd0 Qza1 Qzed Qzf0 Qzf1 Qz4c Qz42 Qzf2 Qz3a0.
Import Qzf3 Qz2c5 Qz4e8 Qz610 Qz2ec Qz3e4 Qze74 Qz88c Qze75 Qze76 Qze7f.
Import Qze80 Qz6b4 Qz456 Qz2df Qze83 Qze84 Qze87 Qze88 Qz2c4 Qzfa6 Qzd7b Qz2b8.
Import Qz304 Qzfa7 Qzfd0 Qzff2 Qzff8 Qzff9 LowCells Qzffa Qzffb Qzffe Qzfff Qzdbc.
Import Qz6f5 Qz1000 Qz1001 Qz1002 Qz4a2 Qz1003 Qz1007 Qz450 Qz4a6.
Import Qz4a5 Qz11eb Qz11ec Qz1004 Qz1006 Qzd75 Qz4a1 Qz1005 Qz11e8 Qz11e2 Qz8c7.
Import Qzcb7 Qzd5d Qzd64 Qzd5e Qz8b7 Qz8f2 Qz10d5 Qz679 Qzbfc Qz1197 Qz8b8 Qz906.
Import Qz1195 Qz1196 Qz8d7 Qz115c Qz116d Qz1136 Qzcca Qz876 Qz6ac Qzccc Qz10aa Qzd51.
Import Qz1191 Qz1194 Qzab5 Qz109b Qz1190 Qz118b Qz117f Qz1182 Qz1180 Qz114a Qz111f Qz1157.
Import Qz114e Qzdd7 Qz8c3 Qzdd9 Qzcdb Qz1099 Qz1181 Qzde2 Qzd60 Qz670 Qzd71 Qz8c5.
Import Qz6aa Qz6a5 Qzc0c Qze30 Qzf34 Qz118f Qzc08 Qz184 Qz662 Qz11e3 Qz957 Qzaff.
Import Qzb00 Qzaea Qze0 Qz628 Qz877 Qz4ff Qz890 Qz8b9 Qz8d0 Qz3b8 Qzf7 Qz453.
Import Qz8d4 Qz6a4 Qz6a6 Qz8cb Qz8dd Qz676 Qz8de Qz8ec Qz8eb Qz8f3 Qz8ea.
Import Qz8e6 Qz7c5 Qz8f4 Qz362 Qz883 Qze6 Qz8f5 Qz8fd Qz8fe Qz8ff Qz908 Qz8f6.
Import Qzae4 Qzae5 Qzb01 Qzae6 Qzb02 Qzb03 Qzb1d Qzb5f Qzb9c Qzb1e Qzb5c Qzb5b.
Import Qz82c Qzb9d Qzba0 Qzc4a Qzc53 Qzc55 Qzc7f Qzc80 Qzc75 Qzc49 Qzc81 Qzc87.
Import Qzc85 Qzc88 Qz624 Qzcab Qzcac Qzc77 Qzc63 Qzc60 Qzfc Qz2e9 Qz4fa Qzcad.
Import Qz1c2 Qzcb0 Qzcaf Qzcb3 Qzcb8 Qzcb9 Qzd1f Qzd20 Qzd21 Qzd22 Qzd23 Qzd45.
Import Qzd43 Qzd41 Qzd46 Qzd57 Qzd58 Qzcc1 Qzcc3 Qzcc2 Qzc0b Qzd59 Qzd5a Qzd4f.
Import Qzd52 Qzc09 Qzd5b Qz5ad Qzc06 Qz663 Qzc07 Qzd5f Qzd6f Qz6a8 Qzdda Qz455.
Import Qz2f2 Qz197 Qzcee Qzd14 Qzd13 Qzddb Qze2e Qz927 Qze2f Qz64 Qz11e4 Qz11e5.
Import Qz11e6 Qzde0.
Import Qz11ff.
Import panProps.
Import finite_map alist.
Import Qzff4 Qz11f2 Qz11f5 Qz11f4 Qz1200 Qz1201.
Import Qz1202 Qz11f6 Qz11f1 Qz1204 Qz1207 Qz1205 Qz1208.
Import Qzc74 Qz120b Qz11f7 Qz11f8 Qz11f9 Qz11fa.
Import Qze86 Qz11ef Qz11ee Qz11f0 Qz49e Qz11fb Qz75 Qz76 Qze43 Qz5f7 Qz11f3.
Import Qz87 Qz4e Qz334 Qz335 Qz40 Qz88 Qz11c Qz7b Qz336 Qz337.
Import Qz369 Qz7e Qz2d7 Qz2b0 Qz7c Qz2b1 Qz207 Qz7f Qz365 Qz175 Qzdf.
Import Qz393 Qz35d Qz364 Qz51 Qz65 Qz2 Qz394 Qz50 Qz395 Qz396.
Import Qz1c Qz26 Qz1c5 Qz398 Qz38b Qz30a Qzc3 Qz399 Qz79 Qz39a Qz39c.
Import Qz39b Qz39d Qz39e Qz39f Qz3a1 Qz3a2 Qz3a3 Qz3a4 Qz3a5 Qz35c Qz3a6 Qz3a9.
Import Qz93 Qz3e9 Qz3e8 Qz3ea Qz3eb Qz30f Qz309 Qz3ec Qz443 Qz446 Qz447.
Import Qz448 Qz449 Qz411 Qz440 Qz44e Qz44d Qz44b Qz2f0 Qz2f1 Qz313 Qz2f4 Qz2dc.
Import Qz2e0 Qz45b Qz45f Qz454 Qz1b4 Qz5d7 Qz32d Qz5d8 Qz5f6 Qz460.
Import Qze8b Qz481 Qz3e6 Qzff3 Qze4b Qzff6 Qzff7 Qz11fc Qz11fd Qz895 Qz1008 Qz11fe.
Import Qz466 Qz321 Qz326 Qz327 Qz328 Qz2ea Qze7 Qz3b5 Qz3b6 Qz3b9 Qz3ba.
Import Qz9f Qz3bc Qz4a0 Qz2e8 Qzf5 Qz74 Qz376 Qz385 Qz384 Qz4a7 Qz4a8 Qz8da.
Import Qz8be Qz8db Qz8bc Qz8cc Qz8ae Qz776 Qz2da Qz64f Qz320 Qzd76 Qzdc3.
Import Qz120c Qz1215.
Import Qz1206 Qzafc Qzaf9 Qz1209 Qz120a Qz1210 Qz1214 Qz1213 Qz4 Qz120f Qz120d.
Import Qz625 Qz204 Qz8 Qz38c Qz41b.
Import Qz121b Qz121a.
Import Parameters SourceSemantics.
Import option.
Import Qz1219 Qz1216 Qz1217 Qz1218 Qzc91 Qzc8f Qz2aa Qzc92 Qzc8d Qzc8e Qz171 Qz170.
Import Qz1c7 Qz38f Qz44 Qz43 Qzc8a Qz56 Qz13 Qzc90 Qz0 Qz28 Qz84 Qz12.
Import Qz2ab Qz4b4 Qzc8b Qzc8c Qz39 Qz3a.
Import Qz11c7 Qz96b Qz96c Qz8d4 Qz624 Qz120d Qz6ad Qz625 Qz121a Qz121c.
Import Qz8e8 Qz154 Qz62f Qz631 Qz632 Qz645 Qz646 Qz640 Qz5ae Qz158.
Import Qz189 Qz16b Qz648 Qz50e Qz607 Qz5af Qz54b Qz64b Qz64c Qz5b9 Qz64d Qz515.
Import Qz5b7 Qz653 Qz652 Qz654 Qz659 Qz65a Qz672 Qz66f Qz673.
Import Qz153 Qz674 Qz14e Qz521 Qz151 Qz527 Qz560 Qz585 Qz549 Qz535 Qz581 Qz51e.
Import Qz675 Qz691 Qz68f Qz683 Qz68b Qz692 Qz5ba Qz67a Qz693 Qz677 Qz6a3.
Import Qz6a2 Qz6a7 Qz6a9 Qz8d1 Qz8d2 Qz8d3 Qz88e Qz8df Qz96a.
Import Qz121d Qz121f Qzc85.
Import Qzc84 Qzcc7 Qzcc6 Qz121e.
Import Qz122a Qz1229.
Import Qz1228 Qz31a Qz31c Qz31d Qz49 Qz1226 LinRel Qz1225 Qz1220 Qz1221 Qz1222 LinDom.
Import Qz363 Qzc9 Qz1227.
Import Qz122b Qz1230 Qz124a Qz1249 Qz1210.
Import ZArith.
Import Qz1211 Qz1212 Qz122d Qz122e Qz122f Qz1239 Qz1233 Qz123f Qz1241 Qz123d Qz1232 Qz123b.
Import Qz123e Qz4f2 Qz623 Qzbcd Qz1245 Qz1244 RmdEffect ShaEffect.
Import Qz124b.
Import Qz1260 Qzca8 Qz121a Qz121d Qz121f Qzc85 Qz11f7.
Import Qz419 Qz124c Qz124f Qzbb3 Qzc82 Qz1251 Qz608 Qz1253 Qz1014 Qz1254 Qzfdf.
Import Qz1255 Qz1256 Qz1257 Qz125a Qzc94 Qzca9 Qz125b Qz125c Qzca7 Qz125d Qz125e.
Import Qz125f Qzc93 Qz1238 Qz1236 Qz1237 Qz122c Qz1235 Qzc9b Qz1261.
Import Qz1262 Qz1263 Qz1264 Qz1265 Qz1266 Qz1267 Qz126b Qz126d Qz126e Qz126f.
Import Qz1216 Qz1024 Qz1022 Qz101a Qzc14 Qz1010 Qz101e Qzff8.
Import Qz189 Qz187 Qze94 Qz155 Qz17e Qz16b Qz159 Qz184 Qz16c Qz167 Qz14e Qz153 Qzd4.
Import Qz629 Qz627 Qz2b5 Qz318 Qz17b Qze78.
Import Classical.

Import Qz81 Qz31e Qz1 Qzdca Qz4f Qz67 Qz7 Qz86 Qz16a Qzef Qz11fd Qz1011 Qz1262 Qz101e Qzc14 Qz49.

Import Qz41a Qz41b Qz416 Qz414 Qz44f.
Import Qz190 Qz18e Qz1018 Qz1017 Qz8c Qz17d Qz4f5.
Import Qz1381 Qz1380 Qz6aa.
Import Qz152d Qz1528 Qz1387 Qze77 Qz318 Qz382 Qz1384 Qz5 Qzdf7 Qz6ac.
Import Qz152e Qz1343 Qzf20 Qz152f Qz1530 Qz1385 Qz8f Qzef6 Qzf83 Qzf13 Qz9d Qz137b Qzf18.
Import Qz1531 Qz138a Qz1389 Qz1388 Qz126e Qz1218 Qz1270 Qz8b7 Qzdf2.
Import Qz1567 Qz1537 Qz1536 Qz1010 Qz40 Qz1560 Qz5f3 Qz155a Qz1558 Qz155c Qz2ac Qz1540.
Import Qz1382 Qz54.
Import Qzd5e Qzd5d.
Import Qzf0d Qzed2.
Import Qz156a.
Import Qz145e Qz679 Qz6a3.
Import Qzdd3 Qz1468 Qz1469 Qz146c Qzd54 Qz6ad Qz17c Qz1431 Qz146b Qz143c Qz18 Qz1c6 Qz1465.
Import Qz156d.
Import Qzf7b Qzf7d Qz10bf Qzf79.
Import Qz156f Qz154a.
Import Qz1663.
Import Qzc0c Qzef0.
Import Qz1665.
Import Qz156e Qz1378 Qz153e Qzed5.


Import Qz1669 Qz1667.

Import Qz166b Qz1664 Qz1550.
Import Qz1532 Qz155d.
Import Qz1671 Qz1672.
Import Qz1570 Qz1666 Qz66e.
Import Qz1674 Qzdcd Qz11b8.
Import Qz1675 Qz1677 Qz1533 Qzdcb Qz55.
Import Qz1668 Qze9f Qzeb3 Qze9a Qz378.
Import Qz1678 Qz1673 Qz166d Qz166c Qz1466.
Import Qz6a6 Qz6a5 Qz676 Qz8c5 Qz6a7.
Import Qz167a Qz156c Qz1569.
Import Qz1679 Qz1566 Qz1551 Qz1556 Qz167b Qz11fb Qz1383 Qz1568.
Import Qz166a Qz156b.
Import Qz167d Qz16b6 Qz16b5 Qzc08 Qz159 Qz1321 Qz1524 Qz1522 Qz1386 Qz1ba Qzd52.

Import Qzd66.
Import Qz670 Qze97 Qze96 Qze98.
Import Qzddd.
Import Qze99 Qzd60 Qz184 Qzd62 Qzd65 Qzd4 Qz4a.
Import Qz1345 Qzeed Qzebc Qz11ab Qzf0c Qz6f5 Qzde.
Import ffi.
Import Qz2ef Qz1c5 Qza1 Qz1623 Qz1643 Qz1393 Qz150 Qz676 Qz318 Qz19be Qz19c0 Qz19bf Qz19ce Qz19cc Qz44f Qzc14 Qzd0 Qz3ac Qz333 Qz3ad Qz31b Qz5f3 Qz41a Qze0 Qz67 Qz14d3 Qz5bf Qz40 Qz601 Qz13a3 Qz1c Qz64 Qz6a4 Qz66f Qzf7 Qz74 Qz600 Qz173 Qz1615 Qz5bc Qz19cf Qz19d1 Qzf5 Qz14fd.
Import Qz19d2 Qz8f Qz675 Qz158 Qz1035 Qz1345.
Import Qz1e31 Qz16b9 Qz1e32 Qz1e33 Qz1321 Qzeed.
Import Qz19a9 Qzeff.
Import Qz8b7.
Import Qz102c Qzc09 Qz4a Qzd5e Qzd5d Qz8c5 Qzc0c Qz6a8 Qzd60 Qz6a5 Qz6aa Qzd70 Qzd64 Qze78 Qz8c2.
Import Qz1157 Qz114e Qz10e1 Qz107e.
Import Qz143e Qz143f Qz118b.

Import Qz17c9 Qz16af Qz1788 Qz16ac.
Import Qz116d Qz1573 Qz15bb Qz170b Qz170c Qz1e34 Qz15bc.
Import Qz1e35 Qz1e36 Qz1e37.
Import Qz1436 Qzd5f Qz114b Qz114a Qz114d Qz111f Qz1147 Qz114f Qz1136 Qz1104 Qz1103 Qz1437 Qz17c Qze1 Qz2ac.
Import Qz1438 Qz143b.
Import Qz1439 Qz1101.
Import Qz1571.
Import Qzc08 Qze98 Qzc06 Qz10ed Qzc07 Qze99 Qz663 Qz670 Qz159 Qz81 Qzd4 Qz4f Qz184 Qze3 Qz54 Qz18 Qz1e Qz5 Qz3 Qz1 Qz378.
Import Qz1378 Qzed5 Qzefe Qz11a9 Qz1570 Qz671 Qz672 Qz5ad Qze96 Qzf79.
Import Qz1830.
Import Qz1831.

Import Qz143c Qzf0d Qze97 Qzd65 Qz1396 Qz1433 Qz10e4 Qzd62.
Import Qz1458 Qz145d Qz662 Qz673.
Import Qz1787 Qz1395.
Import Qz1e38 Qz1832 Qzebc Qz66e Qzeb3.
Import Qz1e39 Qz1e3a.
Import Qz1785 Qz1783 Qz118c.
Import Qz1e3b Qz1e3c Qz19a8 Qzed2.
Import Qz170e Qz1e46.
Import pan_commonProps.
Import Qz8f2 Qz1393 Qzd41 Qz44f.
Import Qzd64 Qz8b7 Qz114e Qz1157 Qz1390 Qz10e3 Qz1144 Qzd5a Qzd5e Qz10e0 Qz10e1 Qzcb7.
Import Qz1394.
Import Qze9a Qze9b Qze9f Qz10c2 Qze3 Qze1.
Import Qz107e Qz114b Qz114a Qz118d Qz1180.
Import Qzd65 Qz3 Qzd57 Qzd52 Qzdcd Qz18 Qz2ac Qzf19 Qz54 Qzdd3 Qz5.

Import Qz118c.
Import Qz1396 Qz15bb Qz1136 Qz1105.
Import Qze98.
Import Qzd62.



Import Qz1395.
Import Qz17d5 Qz17d4 Qz11de Qz16af Qz17b5 Qz111f Qze97 Qze99 Qz6a5 Qzf0d Qz6a4 Qz8c5 Qzc0c Qzd60 Qzed2 Qz159 Qz378 Qz670 Qze96 Qz184 Qz153 Qzd4 Qz1 Qz4f Qz1102 Qz1104 Qz17a3.
Import Qz17d6 Qz16ac Qz118b Qz114d Qz116d Qz10e4 Qzd5d Qz171c Qz1321.
Import Qz15c5 Qzd5b Qz6a8 Qz6aa Qz6a6.
Import Qz8c Qz17e2 Qz4a Qzc09.
Import Qz1783 Qz170b Qz1780.
Import Qz1d77 Qz1d75 Qz1e2e Qz1d1b Qz1d8f Qz1d76 Qz1d1d Qz1d74 Qz1d1c Qz31e Qz1010 Qz1d6e Qz8d6 Qz473 Qz2b5 Qz5b2 Qz5b0 Qz16 Qz17b Qz662 Qz1840 Qz1e Qz17c ProtectedGlobal Qz382 Qz173 Qz649 Qz19d2 Qzcd5 Qz158 Qz81 Qzc06 Qz67 Qzc08 Qz1e2d.
Import Qz1e47 Qz17e4 Qz1785.
Open Scope N_scope.

(* The read cover is monotone in the covering region. *)
Lemma read_covered_scan_mono {F}(s:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns(X Y:word 64->N->Prop):
read_covered_scan s bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns X ->(forall b len,X b len ->Y b len) ->
read_covered_scan s bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns Y.
Proof.
intros(Tables & h0 & parts & records & zones & old & fresh & index & H0 & Dir & B & T & Group & Strong & Sep & Name & Width & Start & Ready & Apart & Scratch & Safe & Floor & Bound & Regions & (Heat0 & DirCover) & IX)Sub.
split;[exact Tables|exists h0,parts,records,zones,old,fresh,index].
do 17(split;[assumption|]);split;[split;[exact Heat0|intros b len P;exact(Sub b len(DirCover b len P))]|exact IX].
Qed.

Import Qz6a8 Qz6aa Qzed2 Qze99 Qz17e2.
(* Lookup coverage after the warm insert: covered by X plus the moved row's segments. *)
Lemma lookup_cover_after_warm {F}(s z:state 64 F)(bs tx msg fence first:word 64)(owns X:word 64->N->Prop)(hp:word 64)old fresh warm target moved(top:word 64):
heap_ptr_at s hp ->
List.Forall2(represents_block_row s bs)(block_rows++[account_index_table])old ->
List.Forall2(represents_block_row s tx)tx_rows fresh ->List.Forall2(represents_block_row s msg)message_access_rows warm ->
reusable_instance_group s hp owns((old++fresh)++warm) ->covers_runtime_lookup s bs tx msg owns X ->
w2n bs+80<=w2n hp ->w2n tx+72<=w2n hp ->w2n fence<=w2n msg ->w2n msg+176<=w2n first ->w2n first<=w2n hp ->
owns bs 80 ->owns tx 72 ->owns fence(w2n first-w2n fence) ->
(forall b len a,owns b len ->contained_word b len a ->memory z a=memory s a) ->
List.In target((old++fresh)++warm) ->heap_ptr_at z top ->reusable_instance_ready z top moved ->table_address moved=table_address target ->
(forall base bytes cell,88<=w2n base ->24<=bytes ->w2n base+bytes<=w2n hp ->apart_from(fun c k=>c=base /\k=bytes)target ->
contained_word base bytes cell ->memory z cell=memory s cell) ->
covers_runtime_lookup z bs tx msg owns(fun b len=>X b len \/instance_segments moved b len).
Proof.
intros Hp B T W G Cover Bsh Txh FM MF Fh Ob Ot Of Frame It Ht Rm Am Keep.
pose proof(w2n_lt hp)as HL.
apply(lookup_coverage_row_changes s z bs tx msg owns hp old fresh warm X _ Hp B T W G Cover(fun b len P=>or_introl P)).
- intros spec I.
assert(Off:record_offset spec+8<=80)by(apply in_app_or in I as[I|[<-|[]]];[exact(planned_offsets _ _ block_rows_checked _ I)|reflexivity]).
unfold gas_cell;apply(Frame bs 80 _ Ob);unfold contained_word;rewrite frame_slot_offset by lia;lia.
- intros spec I.
assert(Off:record_offset spec+8<=72)by(unfold tx_rows in I;cbn[List.In]in I;repeat destruct I as[<-|I];try contradiction;reflexivity ||(vm_compute;discriminate)).
unfold gas_cell;apply(Frame tx 72 _ Ot);unfold contained_word;rewrite frame_slot_offset by lia;lia.
- intros spec[<-|[<-|[]]];unfold gas_cell;apply(Frame fence(w2n first-w2n fence)_ Of);unfold contained_word;
change(record_offset _)with 152 || change(record_offset _)with 160;rewrite frame_slot_offset by lia;lia.
- intros r q top' Ir Ht' Rq Aq.
destruct(classic(table_address r=table_address target))as[E|NE].
+ right;assert(Eq:q=moved).
{ unfold heap_ptr_at in Ht,Ht';rewrite Ht in Ht';injection Ht' as <-.
exact(reusable_address_unique z top top q moved Rq Rm(eq_trans Aq(eq_trans E(eq_sym Am)))). }
subst q;intros b len S;right;exact S.
+ left;destruct(proj1 G r Ir)as((Base & Wd & Wide & Rep) & _).
apply(unchanged_row_header_identity s z hp top' r q(conj Base(conj Wd(conj Wide Rep)))Rq Aq).
intros a C;destruct(reusable_table_contents_segments s hp _ _ _ _ Rep Base Wide(table_address r)88(or_introl(conj eq_refl eq_refl)))as(H88 & _ & Hh).
apply(Keep(table_address r)88 a H88 ltac:(lia)Hh);[|exact C].
intros b' n' c k(-> & ->)Sg.
exact(proj2 G target r It Ir(fun E=>NE(eq_sym E))(table_address r)88 c k(or_introl(conj eq_refl eq_refl))Sg).
Qed.

Import Qz10e4.
(* Builder index cover after the warm insert: the builder global and the index header are unchanged, so the index row is the pre-call one. *)
Lemma builder_cover_after_warm {F}(s z:state 64 F)(hp top:word 64)ix0 moved(X:word 64->N->Prop):
heap_ptr_at s hp ->FLOOKUP(globals s)(builder_index_name false)=Some(ValWord(table_address ix0)) ->instance_ready s hp ix0 ->
(forall ix,FLOOKUP(globals s)(builder_index_name false)=Some(ValWord(table_address ix)) ->instance_ready s hp ix ->forall b n,instance_segments ix b n ->X b n) ->
FLOOKUP(globals z)(builder_index_name false)=FLOOKUP(globals s)(builder_index_name false) ->
unchanged_index_header s z(table_address ix0) ->heap_ptr_at z top ->
forall ix,FLOOKUP(globals z)(builder_index_name false)=Some(ValWord(table_address ix)) ->instance_ready z top ix ->
forall b n,instance_segments ix b n ->X b n \/instance_segments moved b n.
Proof.
intros H G0 R0 IxCov Gz Hd Ht ix Gix Rix b n Sg.
rewrite Gz,G0 in Gix;injection Gix as Ea.
assert(E:ix=ix0)by exact(unchanged_row_header_identity s z hp top ix0 ix(fresh_instance_is_reusable s hp ix0 R0)(fresh_instance_is_reusable z top ix Rix)(eq_sym Ea)Hd).
subst ix;left;exact(IxCov ix0 G0 R0 b n Sg).
Qed.

Import Qzd5b Qzc08.
(* The authorization pair group at z relative to X plus the moved row: readiness from the post-call group, apartness from the pre-call group and the moved row. *)
End Qz1e48.

Module Qz1e49.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.

Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz1d1d Qz19a9 Qzd5b Qzc08 Qzc09 Qzc06 Qz670 Qz19d2 Qz1 Qz1c6 Qz4f Qz159 Qz1d1c Qzd4 Qz18 Qz81 Qz16b8 Qzfbb Qzebc Qz6a4 Qz473 Qze05 Qz8a9 Qz318 Qz5 Qz3.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qzefe Qz64c Qze97 Qz16fc Qz55 Qz54 Qz123d Qz5 Qz81 Qze98 Qze96 Qze1.
Import Qz8d6 Qz1bc7 Qz1d71.
Import alist.
Definition query_setter_layout {F}(en:state 64 F) written second:=
forall hp a b,heap_ptr_at en hp ->instance_group en hp (below_owns prefix_base written)
[auth_row written a;auth_row second b] ->
exists dest,has_word en(strlit "t")(table_address dest) /\ reusable_instance_ready en hp dest /\
forall row,List.In row [auth_row written a;auth_row second b] ->apart_from(instance_segments row)dest.

Theorem setter_fixed_peers {F}(s t:state 64 F) xs body ls rt out written second hp a b:
mapped s ->w2n written<=w2n second ->heap_ptr_at s hp ->aligned 3 hp ->w2n hp<=w2n heap_limit ->
instance_group s hp (below_owns prefix_base written)[auth_row written a;auth_row second b] ->
Qz81.entry_call s(strlit "htab_set")xs body ls rt ->
query_setter_layout(set_locals ls(dec_clock s))written second ->
evaluate(body,set_locals ls(dec_clock s))=(out,t) ->finish_or_error out ->
exists top,heap_ptr_at t top /\aligned 3 top /\w2n top<=w2n heap_limit /\
instance_group t top (below_owns prefix_base written)[auth_row written a;auth_row second b].
Proof.
intros M Order H A Cap Group Enter Layout Run Good.
pose proof Enter as(vs & Av & _).
destruct warm_address_facts as(_ & Fn).
destruct(Qz1bc7.entry3 s _ _ _ _ _ _ vs body ls rt(proj1 M) Fn Av Enter)as(tab & key & val & -> & -> & Loc).
set(e:=set_locals ls(dec_clock s))in *.
destruct(setter_completed_return e t out(proj1 M)Run Good)as(rv & ->).
assert(Gr:instance_group e hp (below_owns prefix_base written)[auth_row written a;auth_row second b]).
{ apply(group_data_frame s e hp hp _ _ Group ltac:(lia) eq_refl eq_refl);reflexivity. }
destruct(Layout hp a b H Gr)as(dest & T & Ready & Peers).
assert(K:has_word e(strlit "key")key)by(unfold e,has_word;rewrite Loc;reflexivity).
assert(V:has_word e(strlit "value")val)by(unfold e,has_word;rewrite Loc;reflexivity).
destruct(setter_keeps_frontier (w2n hp)e t _ M (ex_intro _ hp(conj H(conj(N.le_refl _)Cap)))Run Logic.I)as(top & Pt & Size).
destruct(setter_keeps_heap_alignment e t _ M (ex_intro _ hp(conj H A))Run Logic.I)as(h & P & Al);rewrite Pt in P;injection P as <-.
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _).
exists top;split;[exact Pt|split;[exact Al|split;[exact(proj2 Size)|]]].
apply(group_data_frame e t hp top _ _ Gr (proj1 Size) D B).
intros row base n cell I Seg Inside;destruct(proj1(proj1 Gr row I))as(Base & Width & Wide & Contents).
destruct(table_contents_segments e hp _ _ _ _ Contents Base Wide base n Seg)as(L & Len & Hi).
assert(Apart:apart_from(fun c k=>c=base /\k=n)dest)by(intros c k x m (-> & ->) Part;exact(Peers row I _ _ _ _ Seg Part)).
exact(reusable_set_segment e t hp dest key val rv Ready H Cap M T K V Run base n cell L Len Hi
(proj1(apart_as_segments _ _)Apart base n(conj eq_refl eq_refl))Inside).
Qed.

Theorem query_setter_pair {F}(s t:state 64 F) xs body ls rt out written second:
mapped s ->w2n written<=w2n second ->authorization_tables s written second ->
Qz81.entry_call s(strlit "htab_set")xs body ls rt ->
query_setter_layout(set_locals ls(dec_clock s))written second ->
evaluate(body,set_locals ls(dec_clock s))=(out,t) ->finish_or_error out ->authorization_tables t written second.
Proof.
intros M Order(hp & a & b & H & A & Cap & Gr) Ent Layout E Good.
destruct(setter_fixed_peers s t xs body ls rt out written second hp a b M Order H A Cap Gr Ent Layout E Good)
as(top & Pt & Al & Size & Rows);exists top,a,b;auto.
Qed.
End Qz1e49.

Module Qz1e4a.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz1d4b Qz1d1a Qz1d4c Qz1d4d Qz1d19 Qzab0 Qz6a4 Qz1d4e Qz1d4f Qz1d1c Qz4f5 Qz159 Qz4f Qz1270 Qz101e Qz1e Qze3 Qze1 Qz81 Qz31e Qz1010 Qz1bd1 Qz1011 Qz1 Qz318 Qz44a Qz1218 Qz1bcd Qz1bcc Qz19cc Qz18 Qz5 Qz3 Qz2ac Qz450 Qz23.
Open Scope N_scope.
Local Opaque evaluate.


Import extra.
Import Qz8f Qz1d50 Qz1d53 Qz1d1d Qz1d52.
Import Qzc14 Qz1d54 Qz1d69 Qz19d2 Qzc09 Qzc08 Qz670 Qz675 Qzc06.

Import Qz1d6b Qz1d6c Qz1d6d Qz1d6f Qz1d70 Qz56 Qz616 Qz60c Qz1483 Qz55 Qz54 Qz477 Qze50 Qz2ef.
Import Qz17b Qz1d71 Qzaaf Qzaa2 Qzcf7 Qz17c Qz3e4 Qz5ad Qz4a Qz2c8 Qz86f Qz1715.
Import Qz1d72 Qz19a9 Qzebc Qz16b8 Qzd4 Qzd5b.
Import Qz624 Qz625 Qz1d73 Qz1d90 Qz1d91 Qz1d92 Qz1d98.
Import Qz1e49 Qz1d1e Qz1d45 Qz709 Qze05 Qz491 Qz165e Qz473 Qz8a9 Qze7f Qz319 Qz3ab.
Definition account_query f:=existsb(fun k=>bool_decide(f=strlit k))["account_exists";"validate_authorization_checks";"get_pre_state_account";"get_account"].
Definition query_boundary f:=bool_decide(f=strlit "htab_set") || bool_decide(f=strlit "get_code") ||
bool_decide(f=strlit "ws_get_account_optional").
Definition terminal_query f:=arithmetic_reader 8 f ||bool_decide(f=strlit "acct_empty")||query_boundary f.
Fixpoint query_check (depth:nat) f:bool:=match depth with
|O=>terminal_query f
|S d=>terminal_query f ||invariant_check pure_statement(query_check d)(bodyof f)
end.
Example query_checks:forallb(query_check 5)(map strlit["account_exists";"validate_authorization_checks";"get_pre_state_account";"get_account"])=true.
Proof. vm_compute;reflexivity. Qed.

Definition query_layouts {F} root(en:state 64 F) written second:=
(forall u,reached root en(function_body guestFn_htab_set)u ->query_setter_layout u written second) /\
(forall u hp a b,reached root en(function_body guestFn_get_code)u ->heap_ptr_at u hp ->
instance_group u hp (below_owns prefix_base written)[auth_row written a;auth_row second b] ->
code_peer_catalog u written second a b) /\
(forall u t hp cell out,reached root en witness_optional u ->authorization_tables u written second ->heap_ptr_at u hp ->
w2n written<=w2n cell ->w2n cell+8<=w2n hp ->evaluate(witness_optional,u)=(out,t) ->finish_or_error out ->memory t cell=memory u cell).

Lemma acct_empty_query_body:bodyof(strlit "acct_empty")=function_body guestFn_acct_empty.
Proof. vm_compute;reflexivity. Qed.
Lemma htab_set_query_body:bodyof(strlit "htab_set")=function_body guestFn_htab_set.
Proof. vm_compute;reflexivity. Qed.
Lemma get_code_query_body:bodyof(strlit "get_code")=function_body guestFn_get_code.
Proof. vm_compute;reflexivity. Qed.
Lemma ws_get_account_optional_query_body:bodyof(strlit "ws_get_account_optional")=function_body guestFn_ws_get_account_optional.
Proof. vm_compute;reflexivity. Qed.
Lemma query_empty_pair {F}(e t:state 64 F)written second r:
mapped e ->w2n written<=w2n second ->authorization_tables e written second ->
evaluate(function_body guestFn_acct_empty,e)=(r,t) ->finish_or_error r ->authorization_tables t written second.
Proof.
intros Me Order Pe Run Good;destruct r as[[| | | |rv|tag err|ev]|];try contradiction.
- pose proof Pe as(hp & a & d & H & A & Cap & _);
destruct(empty_account_floor (w2n hp)e t _ Me (ex_intro _ hp(conj H(conj(N.le_refl _)Cap)))Run Logic.I)as(top & Pt & Size);
destruct(empty_account_alignment e t _ Me(ex_intro _ hp(conj H A))Run Logic.I)as(h & Ph & Al);rewrite Pt in Ph;injection Ph as <-;
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Bt & _);
exact(authorization_tables_frame e t written second hp top Pe H Pt Al Size Dom Bt
(fun a _ Hi=>empty_account_preserves_older e t hp rv Me H Cap Run a ltac:(lia))Order).
- change(tag=strlit "EvmErr")in Good;subst tag.
destruct(exception_origin (strlit "EvmErr")err (function_body guestFn_acct_empty,e)t Run)as(label & ex & v & At & -> & _).
pose proof(excluded_reach raises_evm dispatch_nonfee dispatch_nonfee_closed (function_body guestFn_acct_empty) e (Raise(strlit "EvmErr")ex)v (proj1 Me) ltac:(vm_compute;reflexivity) At)as Bad;discriminate Bad.
Qed.
Lemma query_get_code_pair {F}(e t:state 64 F)written second r:
mapped e ->w2n written<=w2n second ->authorization_tables e written second ->
(forall hp a d,heap_ptr_at e hp ->instance_group e hp (below_owns prefix_base written)[auth_row written a;auth_row second d] ->
code_peer_catalog e written second a d) ->
evaluate(function_body guestFn_get_code,e)=(r,t) ->finish_or_error r ->authorization_tables t written second.
Proof.
intros Me Order Pe Codes Run Good;destruct r as[[| | | |rv|tag err|ev]|];try contradiction.
- destruct Pe as(hp & a & d & H & A & Cap & Gr).
exact(code_peer_frame e t hp written second a d rv Me Order H A Cap Gr (Codes hp a d H Gr)Run).
- change(tag=strlit "EvmErr")in Good;subst tag.
destruct(exception_origin (strlit "EvmErr")err (function_body guestFn_get_code,e)t Run)as(label & ex & v & At & -> & _).
pose proof(excluded_reach raises_evm dispatch_nonfee dispatch_nonfee_closed (function_body guestFn_get_code) e (Raise(strlit "EvmErr")ex)v (proj1 Me) ltac:(vm_compute;reflexivity) At)as Bad;discriminate Bad.
Qed.
End Qz1e4a.

Module Qz1e4b.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.

Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz1d1d Qz19a9 Qzd5b Qzc08 Qzc09 Qzc06 Qz670 Qz19d2 Qz1 Qz1c6 Qz4f Qz159 Qz1d1c Qzd4 Qz18 Qz81 Qz16b8 Qzfbb Qzebc Qz6a4 Qz473 Qze05 Qz8a9 Qz318 Qz5 Qz3.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qzefe Qz64c Qze97 Qz16fc Qz55 Qz54 Qz123d Qz5 Qz81 Qze98 Qze96 Qze1.
Import Qz8d6 Qz1bc7 Qz1d71.
Import alist.

Import Qz1e49 Qz1e4a Qz649 Qz31f Qz61c Qz873 Qz874 Qz1d68 Qz1d63 Qzf0d Qz8c5 Qzc0c Qz6aa Qz184 Qzd65 Qz1542 Qz6a5 Qz1 Qz1218 Qz31e.
Definition query_fields:=[block_reads;Qz873.transaction_reads;transaction_code].
Definition foreign_query_set(p:prog 64):=match p with
|Call _ f args |DecCall _ _ f args _=>named_setter f &&negb(existsb(fun k=>matches_table k args)query_fields)
|_=>false end.
Definition query_names:=map strlit["account_exists";"validate_authorization_checks";"get_pre_state_account";"get_account"].
Definition query_family:=Eval vm_compute in grow_preparation 14 query_names.
Definition query_member f:=existsb(fun k=>bool_decide(f=k))query_family.
Definition query_origin_checks f:=
excludes_site foreign_query_set query_member(bodyof f) &&
excludes_site(disallowed_parent setter_header(fun _=>false))(fun _=>true)(bodyof f) &&
negb(setter_header(bodyof f)).
Example query_origin_quote:
forallb(excluded_entry foreign_query_set query_member)(functions guestAst)=true /\ forallb query_origin_checks query_names=true.
Proof. vm_compute;split;reflexivity. Qed.

Theorem query_set_field {F} f(en v:state 64 F):
account_query f=true ->code en=guest_table ->reached(bodyof f)en(function_body guestFn_htab_set)v ->
exists field holder tab key,List.In field query_fields /\field_table_entry v field holder tab key.
Proof.
intros Q C At;unfold account_query in Q;apply existsb_exists in Q as(k & K & Eq);apply bool_decide_spec in Eq;subst f.
assert(In:List.In(strlit k)query_names)by(now apply in_map).
pose proof(proj1(forallb_forall _ _)(proj2 query_origin_quote)_ In)as Checks.
unfold query_origin_checks in Checks;repeat rewrite Bool.andb_true_iff in Checks;destruct Checks as((Exclude & NoParents) & Off).
apply Bool.negb_true_iff in Off.
destruct setter_incoming_checked as(Decl & Parents).
destruct(reached_incoming setter_header(fun _=>false)named_setter Decl Parents (bodyof(strlit k)) en v (function_body guestFn_htab_set)
C NoParents Off At eq_refl)as(site & x & V & _ & [Bad|(fn & args & ls & rt & Name & Here & Enter & ->)]);[discriminate Bad|].
apply bool_decide_spec in Name;subst fn.
pose proof(excluded_reach _ _ (proj1 query_origin_quote) _ _ _ _ C Exclude V)as Good.
assert(M:existsb(fun d=>matches_table d args)query_fields=true).
{ destruct site;cbn[calls_here]in Here;try contradiction;destruct Here as[-> ->];
change(negb(existsb(fun d=>matches_table d args)query_fields)=false)in Good;now apply Bool.negb_false_iff in Good. }
apply existsb_exists in M as(field & I & Arg);rewrite(matched_arguments _ _ Arg)in Enter.
destruct(account_setter_entry x field _ ls rt(path_code _ _ C _ _ V) Enter)as(_ & h & tab & key & Fields & _).
exists field,h,tab,key;auto.
Qed.

Definition query_setter_registration {F}(en:state 64 F) written second:=
forall hp a d,heap_ptr_at en hp ->instance_group en hp (below_owns prefix_base written)[auth_row written a;auth_row second d] ->
exists bs tx msg fence first owns,runtime_tables_owning en bs tx msg fence first owns /\
forall row,List.In row [auth_row written a;auth_row second d] ->forall c k,
instance_segments row c k ->exists b n,owns b n /\w2n b<=w2n c /\w2n c+k<=w2n b+n.
Theorem registered_query_setter {F} f(en v:state 64 F)written second:
account_query f=true ->code en=guest_table ->reached(bodyof f)en(function_body guestFn_htab_set)v ->
query_setter_registration v written second ->query_setter_layout v written second.
Proof.
intros Q C At Reg hp a d Heap Group.
destruct(Reg hp a d Heap Group)as(bs & tx & msg & fence & first & owns & Tables & Cover).
destruct(query_set_field f en v Q C At)as(field & holder & tab & key & Member & Fields).
pose proof Tables as(h & os & fs & ws & _ & _ & _ & _ & _ & _ & _ & _ & Bs & Ts & _).
assert(Slot:runtime_catalog_slot v bs tx msg tab /\has_word v(strlit "t")tab).
{ destruct Member as[<-|[<-|[<-|[]]]];destruct Fields as(G & Dom & Slot & T & _);split;try exact T.
- rewrite Bs in G;injection G as <-;exists bs,(block_rows++[account_index_table]),account_index_table;
split;[auto|split;[apply List.in_or_app;right;now left|exact(conj Dom Slot)]].
- rewrite Ts in G;injection G as <-;exists tx,tx_rows,(Build_record_table 8 20 24 32);
split;[right;left;auto|split;[cbn;tauto|exact(conj Dom Slot)]].
- rewrite Ts in G;injection G as <-;exists tx,tx_rows,(Build_record_table 40 52 56 8);
split;[right;left;auto|split;[cbn;tauto|exact(conj Dom Slot)]]. }
destruct Slot as(Slot & T).
destruct(catalog_slot_row v bs tx msg fence first owns tab Tables Slot)as(h0 & dest & H & _ & Addr & Ready & Away).
unfold heap_ptr_at in H,Heap;rewrite Heap in H;injection H as <-.
exists dest;split;[now rewrite Addr|split;[exact Ready|]].
intros row I c k x len Seg Part;destruct(Cover row I c k Seg)as(b & n & O & Low & High).
destruct(Away b n x len O Part);[left|right];lia.
Qed.
End Qz1e4b.

Module Qz1e4c.
Import Base.
Import words.
Import panSem.
Import string.
Import mlstring.
Import Qz1 Qz2ac Qze3 Qze1 Qz5.
Import finite_map.
Import Qze97 Qze99 Qz54 Qz670 Qz1321 Qz171c Qzf0d Qz11bd Qzc08 Qzd60 Qz10e4 Qzed2 Qzd5d Qz6a5 Qz6aa Qz159 Qzd4 Qz184 Qz107e Qz178f Qz81 Qz18 Qz1e Qz1052 Qz4f Qzc06 Qz378.
Open Scope N_scope.

Import Qz1813 Qz1e2f Qz1e4b Qz1d1d Qz1d52 Qz1d1c Qz19d2 Qzc06 Qz1321 Qzc0c Qz1785 Qz1783 Qz1d91.

(* A runtime table may grow above the two local headers.  The read cover
   separates its current segments, including relocated arrays, from the pair. *)
Lemma runtime_owns_covered_peers {F}(s:state 64 F) hp bs tx msg fence first region X peers:
runtime_tables_owning s bs tx msg fence first region ->covers_runtime_lookup s bs tx msg region X ->
heap_ptr_at s hp ->(forall peer,List.In peer peers ->instance_ready s hp peer /\apart_from X peer) ->
runtime_tables_owning s bs tx msg fence first(other_segments region peers).
Proof.
intros(h & os & fs & ws & Ptr & A & Cap & Bs & Tx & Fence & Msg & Top & Bg & Tg & Block & Fresh & Warm & Gr & ND & Bounds)
Cover H Peers.
unfold heap_ptr_at in Ptr,H;rewrite H in Ptr;injection Ptr as <-.
exists hp,os,fs,ws;do 13(split;[assumption|]);split;[|split;[exact ND|]].
- split;[|exact(proj2 Gr)];intros row I;pose proof(proj1 Gr row I)as(R & Old).
split;[exact R|];intros c k b n [O|(peer & J & Seg)] Part;[exact(Old c k b n O Part)|].
destruct(Peers peer J)as((Low & _ & Wide & Live) & Away).
destruct R as(L & _ & Stride & Values).
destruct(reusable_table_contents_segments s hp _ _ _ _ Values L Stride b n Part)as(_ & Mn & Fit).
destruct(table_contents_segments s hp _ _ _ _ Live Low Wide c k Seg)as(_ & Mk & _).
assert(Sep:segment_apart b n c k).
{ apply(segment_apart_from_word_cover b c n k X);[lia|pose proof(w2n_lt hp);lia|lia| |intros p len O;exact(Away p len c k O Seg)].
intros a Cell;eapply(Cover hp os fs ws H Block Fresh Warm Gr);right;right;right;exists row,b,n;auto. }
destruct Sep;unfold segment_apart;auto.
- intros b n [O|(peer & J & Seg)];[exact(Bounds b n O)|].
destruct(proj1(Peers peer J))as(L & _ & W & Contents).
exact(table_contents_segments s hp _ _ _ _ Contents L W b n Seg).
Qed.

Theorem layout_owns_authorization_pair {F}(s:state 64 F)written second bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns extra:
authorization_layout written second bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns s extra ->
forall hp a d,heap_ptr_at s hp ->instance_group s hp (below_owns prefix_base written)[auth_row written a;auth_row second d] ->
runtime_tables_owning s bs tx msg fence first(other_segments owns [auth_row written a;auth_row second d]).
Proof.
intros(h & a0 & d0 & X & H & A & Cap & Group & Bounds & Below & Cover & Scan & _) hp a d Ptr Pair.
unfold heap_ptr_at in H,Ptr;rewrite Ptr in H;injection H as <-.
assert(Same:forall p q,instance_ready s hp p ->instance_ready s hp q ->table_address p=table_address q ->p=q).
{ intros p q P Q;exact(reusable_address_unique s hp hp p q(fresh_instance_is_reusable _ _ _ P)(fresh_instance_is_reusable _ _ _ Q)). }
pose proof(Same _ _ (proj1(proj1 Group _ (or_introl eq_refl))) (proj1(proj1 Pair _ (or_introl eq_refl)))eq_refl)as E.
pose proof(Same _ _ (proj1(proj1 Group _ (or_intror(or_introl eq_refl)))) (proj1(proj1 Pair _ (or_intror(or_introl eq_refl))))eq_refl)as D.
rewrite E,D in Group.
apply(runtime_owns_covered_peers s hp bs tx msg fence first owns X _ (proj1 Scan)Cover Ptr).
intros peer I;destruct(proj1 Group peer I)as(R & Apart);split;[exact R|].
intros c k b len O Seg;exact(Apart c k b len(or_introl O)Seg).
Qed.

Lemma layout_query_registration {F}(s:state 64 F)written second bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns extra:
authorization_layout written second bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns s extra ->
query_setter_registration s written second.
Proof.
intros Layout hp a d Ptr Pair;exists bs,tx,msg,fence,first,(other_segments owns [auth_row written a;auth_row second d]);split.
- exact(layout_owns_authorization_pair s written second bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns extra Layout hp a d Ptr Pair).
- intros peer I c k Seg;exists c,k;split;[right;exists peer;auto|lia].
Qed.

Lemma runtime_owns_prefix {F}(s:state 64 F)bs tx msg fence first (owns:word 64->N->Prop) buf size len:
runtime_tables_owning s bs tx msg fence first owns ->owns buf size ->24<=len<=size ->
runtime_tables_owning s bs tx msg fence first(fun b n=>owns b n \/(b=buf /\n=len)).
Proof.
intros(h & os & fs & ws & Ptr & A & Cap & Bs & Tx & Fence & Msg & Top & Bg & Tg & Block & Fresh & Warm & Gr & ND & Bounds) Own Fit.
exists h,os,fs,ws;do 13(split;[assumption|]);split;[|split;[exact ND|]].
- split;[|exact(proj2 Gr)];intros row I;destruct(proj1 Gr row I)as(R & Away);split;[exact R|].
intros b n c k [O|(-> & ->)] Seg;[exact(Away b n c k O Seg)|].
specialize(Away buf size c k Own Seg);unfold segment_apart in *;lia.
- intros b n [O|(-> & ->)];[exact(Bounds b n O)|specialize(Bounds buf size Own);lia].
Qed.
End Qz1e4c.

Module Qz1e4d.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz1d63 Qz1d62 Qz1d58 Qz1d4e Qz1d50 Qzab0 Qz1d57 Qz150a Qzfcf SiteEm Qz1010 Qz1218 Qz81 Qz31e Qze1 Qz1e Qz18 Qz3 Qz5 Qz2ac Qz1270 Qz101e.
Open Scope N_scope.
Local Opaque evaluate.

Import Qz1d64 Qz1d67 Qz1541 Qz1543 Qz31f Qz318 Qz173 Qz105f Qze3.

Import Qz8c.
Import Qz1011 Qz1d6c Qz1d66 Qz15b0 Qzf0d Qz1d69 Qz123d Qz2ac Qz159.
Definition account_mark(p:prog 64):=match p with
|panLang.Call _ f (panLang.Load One(Op asm.Add[Var Global g;Const off])::_)
|DecCall _ _ f (panLang.Load One(Op asm.Add[Var Global g;Const off])::_) _=>
bool_decide(f=strlit "htab_set")&&((bool_decide(g=strlit "bs")&&bool_decide(off=n2w 72))||
(bool_decide(g=strlit "ts")&&bool_decide(off=n2w 8)))
|_=>false end.
Definition account_mark_names:=map strlit["record_pre_state_read";"get_account_optional";"get_pre_state_account_optional"].
Definition leading_account_mark(p:prog 64):=match p with
|Seq(Call(Some(_,None)) _ _) tail=>forallb(fun x=>negb(account_mark x))(subs tail)
|_=>false end.
Example account_mark_owners:
forallb(fun p=>negb(account_mark p))(subs deleg_body)=true /\
forallb(fun g=>existsb(fun k=>bool_decide(g=k))account_mark_names ||
forallb(fun p=>negb(account_mark p))(subs(bodyof g)))sender_callees=true /\
forallb(fun g=>leading_account_mark(bodyof g))account_mark_names=true.
Proof. vm_compute;repeat split;reflexivity. Qed.

Theorem leading_mark_at_entry {F} p(e u:state 64 F)site:
leading_account_mark p=true ->lreach p e site u ->account_mark site=true ->u=e.
Proof.
destruct p;try discriminate;destruct p1;try discriminate.
lazymatch goal with o:option _ |- _=>destruct o as[[dst catch]|];try discriminate;destruct catch;try discriminate end.
intros Check Path Hit;destruct(lreach_seq _ _ _ _ _ Path)as[(-> & ->)|[First|(v & Run & Tail)]];[discriminate| |].
- exact(proj2(lreach_plain2 _ _ _ _ _ _ First)).
- pose proof(proj1(forallb_forall _ _)Check _ (lreach_sub _ _ _ _ Tail))as Bad.
change(negb(account_mark site)=true)in Bad;rewrite Hit in Bad;discriminate.
Qed.

Theorem account_mark_entry {F}(en s:state 64 F)site:
code en=guest_table ->reached deleg_body en site s ->account_mark site=true ->
exists g,In g account_mark_names /\reached deleg_body en(bodyof g)s.
Proof.
intros C Visit Mark;destruct account_mark_owners as(No & Class & Heads);destruct delegation_update_scope as(A & B & _).
pose (root_member:=fun f I=>memb_in f sender_callees(proj1(forallb_forall _ _)A f I)).
pose (child_member:=fun g f Ig I=>memb_in f sender_callees(proj1(forallb_forall _ _)
(proj1(forallb_forall _ _)B g Ig) f I)).
destruct(activation_split _ _ _ _ Visit)as[L|(p & u & g & xs & b & ls & sh & Prior & Here & Enter & L)].
- pose proof(proj1(forallb_forall _ _)No _ (lreach_sub _ _ _ _ L))as Bad;change(negb(account_mark site)=true)in Bad;rewrite Mark in Bad;discriminate.
- assert(Ig:In g sender_callees).
{ destruct(reached_closure deleg_body en sender_callees C root_member child_member _ _ Prior)as[P|(f & If & Ip)].
- exact(root_member g(calls_callees _ _ _ _ (lreach_sub _ _ _ _ P)Here)).
- exact(child_member f g If(calls_callees _ _ _ _ Ip Here)). }
pose proof(entry_reached _ _ _ _ _ _ _ _ _ Prior Here Enter)as Inside.
pose proof(entry_body _ _ _ _ _ _ (path_code _ _ C _ _ Prior)Enter)as Body.
pose proof(proj1(forallb_forall _ _)Class _ Ig)as K;apply orb_true_iff in K as[K|K].
+ apply existsb_exists in K as(g' & Ig' & Eq);apply bool_decide_spec in Eq;subst g'.
pose proof(proj1(forallb_forall _ _)Heads g Ig')as Head;subst b.
pose proof(leading_mark_at_entry _ _ _ _ Head L Mark)as ->;exists g;auto.
+ subst b;pose proof(proj1(forallb_forall _ _)K _ (lreach_sub _ _ _ _ L))as Bad;change(negb(account_mark site)=true)in Bad;rewrite Mark in Bad;discriminate.
Qed.
End Qz1e4d.

Module Qz1e4e.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qz876 Qz1d4e Qz1d52 Qz1e4d Qz1e4a Qzab0 Qz19cc Qz32a Qz318 Qze1 Qz81 Qz5 Qz3 Qz1218 Qz1010.

Definition authorization_gate (p:prog 64):=match p with
|Dec a _ _ (Dec n _ _ (Dec i _ _ _))=>bool_decide(a=strlit "auths") && bool_decide(n=strlit "n") && bool_decide(i=strlit "i")
|_=>false end.
Definition reader_entry (p:prog 64):=match p with
|Seq a _=>account_mark a
|DecCall x _ f [Var Local k;Var Global empty;Const _] _=>
bool_decide(x=strlit "eq") && bool_decide(f=strlit "memeq") && bool_decide(k=strlit "code_hash") && bool_decide(empty=strlit "empty_code_hash")
|_=>false end.
Definition prefix_names:=Eval vm_compute in fwd_iter 24 (map strlit ["htab_new";"htab_set";"u256_is_zero"]).
Definition prefix_name f:=existsb(fun k=>bool_decide(f=k))prefix_names.
Example reader_gate_checks:
forallb(cut_entry authorization_gate reader_entry prefix_name)(functions guestAst)=true /\
before_cut authorization_gate reader_entry prefix_name deleg_body=true /\
forallb(fun g=>negb(before_cut authorization_gate reader_entry prefix_name(bodyof g)))account_mark_names=true /\
before_cut authorization_gate reader_entry prefix_name(function_body guestFn_get_code)=false /\
forallb(excluded_entry authorization_gate sender_member)(functions guestAst)=true /\
filter authorization_gate (subs deleg_body)=[after_set_for].
Proof. vm_compute;repeat split;reflexivity. Qed.

Theorem delegation_reader_after_gate {F}(en s:state 64 F) body:
code en=guest_table ->reached deleg_body en body s ->
((exists g,In g account_mark_names /\body=bodyof g) \/ body=function_body guestFn_get_code) ->
exists gate,lreach deleg_body en after_set_for gate /\reached after_set_for gate body s.
Proof.
intros C Visit Reader;destruct reader_gate_checks as(Closed & Init & Acct & Get & Lex & Unique).
assert(Bad:before_cut authorization_gate reader_entry prefix_name body=false).
{ destruct Reader as[(g & I & ->)| ->];[|exact Get].
apply negb_true_iff;exact(proj1(forallb_forall _ _)Acct g I). }
destruct(reached_cut _ _ _ Closed _ _ _ _ C Init Bad Visit)as(q & gate & On & Pre & Post).
pose proof(marked_delegation_lexical authorization_gate en gate q Lex C Pre On)as Path.
assert(InQ:In q(filter authorization_gate (subs deleg_body))).
{ apply filter_In;split;[exact(lreach_sub _ _ _ _ Path)|exact On]. }
rewrite Unique in InQ;destruct InQ as[<-|[]];exists gate;auto.
Qed.
End Qz1e4e.

Module Qz1e4f.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qze0 Qz144e Qzdee Qz31e Qz1 Qz101e Qz1011 Qz150 Qz2ac Qzcde Qz55 Qz4f5 Qz81 Qze1 Qz5 Qz3 Qz1010 Qz1218 Qz1019 Qzcdf Qz16a Qz173 Qz8c3 Qz10ff Qze3 Qz18 Qz9d Qz159 Qz40 Qz67 Qz6a4.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst arithmetic_reader arithmetic_read_only.

Lemma read_caller_path {F} mark allow target (u:state 64 F) p s:
@read_env F allow ->caller_path mark target u p s ->find_read_prefix allow mark p=Some target ->
code s=guest_table ->memory_globals u=memory_globals s.
Proof.
intros Readers Path;induction Path;intros Found C;[reflexivity| | |];
cbn[find_read_prefix]in Found;rewrite H in Found;try discriminate Found.
- destruct(arithmetic_read_only allow a)eqn:Read in Found;[|discriminate Found].
rewrite(IHPath Found(eq_trans(evaluate_code_invariant _ _ _ _ H0)C)).
exact(arithmetic_read_only_sound _ Readers a Read _ _ _ C H0).
- destruct(allow f)eqn:Read in Found;[|discriminate Found].
assert(Cmid:code mid=guest_table)by(rewrite(evaluate_code_invariant _ _ _ _ H1);exact C).
rewrite(IHPath Found Cmid);destruct H0 as(vs & Args & Lookup & Tick);rewrite C in Lookup.
exact(Readers f Read _ _ _ _ Lookup (set_locals ls(dec_clock s)) _ _ C H1).
Qed.

Local Abbreviation getcode:=(function_body guestFn_get_code).
Example code_mark_scope:
first_mark_before_call code_key_binding(strlit "htab_set")getcode=Some code_key_prefix /\
allcalls(strlit "htab_set")after_code_insert=[].
Proof. vm_compute;split;reflexivity. Qed.

Theorem code_mark_prefix {F}(s u:state 64 F) q args buf:
mapped s ->FLOOKUP(globals s)(strlit "sk_buf")=Some(ValWord buf) ->w2n buf+52<=dimword 64 ->
lreach getcode s q u ->calls_here q(strlit "htab_set")args ->
q=mark_read_call 40 "k" /\has_word u(strlit "k")buf /\globals u=globals s /\
memaddrs u=memaddrs s /\be u=be s /\unchanged_around_bytes s u(w2n buf)52.
Proof.
intros M Buf Fit At Here.
destruct(first_mark_run _ _ _ _ _ _ _ _ (proj1 code_mark_scope) At Here)as(en & Path & Tail).
pose proof(read_caller_path _ _ _ _ _ _ (arithmetic_reader_sound 8)Path(proj1 get_code_read_prefix)(proj1 M))as Data.
pose proof(lreach_code _ _ _ _ (proj1 M)(caller_path_lexical _ _ _ _ _ Path))as C.
rewrite(proj1 code_insert_suffix)in Tail.
destruct(lreach_deccall _ _ _ _ _ _ _ _ Tail)as[(-> & _)|(b & ls & rt & val & z & En & E & Sh & Rest)].
{ destruct Here as[Bad _];discriminate Bad. }
destruct(lreach_seq _ _ _ _ _ Rest)as[(-> & _)|[Hit|(mid & _ & Wrong)]];[contradiction| |].
2:{ pose proof(allcalls_reach _ _ _ _ _ _ Wrong Here)as Bad;rewrite(proj2 code_mark_scope)in Bad;contradiction. }
apply lreach_plain2 in Hit as(-> & ->).
destruct En as(vs & Args & Lookup & Tick).
assert(Fn:FLOOKUP guest_table(strlit "sk_make")=Some([(strlit "addr",One);(strlit "key",One)],(function_body guestFn_sk_make,One)))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ C Fn Lookup)as ->.
set(mk:=set_locals ls(dec_clock en))in *.
assert(Sk:FLOOKUP(globals mk)(strlit "sk_buf")=Some(ValWord buf))by(change(FLOOKUP(globals en)(strlit "sk_buf")=Some(ValWord buf));rewrite(f_equal snd Data:globals en=globals s);exact Buf).
pose proof(storage_key_result mk z buf val C Sk Fit E)as ->.
destruct(storage_key_range mk z buf _ C Sk Fit E)as(G & W).
split;[reflexivity|split;[apply bind_same|split]].
- change(globals z=globals s);rewrite G;exact(f_equal snd Data).
- split;[exact(eq_trans(proj2(path_mapped _ _ _ _ M(lreach_reached _ _ _ _ At)))(eq_sym(proj2 M)))|split].
+ exact(Qz10ff.reached_byte_order _ _ _ _ (lreach_reached _ _ _ _ At)).
+ intros a Away;change(memory z a=memory s a);rewrite(W a Away);change(memory en a=memory s a);now rewrite(f_equal fst Data:memory en=memory s).
Qed.
End Qz1e4f.

Module Qz1e50.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz1d56 Qzcca Qz6ad Qz876 Qz8e6 Qz32a Qz8eb Qz17c Qz1e Qze1 Qz81 Qz18 Qz3 Qz5 Qze3 Qz31e Qz8f2 Qz6ac.
Open Scope N_scope.
Local Opaque evaluate.

Example destroy_requires_initialization:
before_cut tail_marker ProofBatch0085.Qz1d56.journal_entry_mark
ProofBatch0085.Qz1d56.before_journal_name (function_body guestFn_destroy_storage)=false.
Proof. vm_compute;reflexivity. Qed.

Theorem initialized_destroy_key input ctxt s0 k en bs:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start(function_body guestFn_destroy_storage)en ->
FLOOKUP(globals en)(strlit "bs")=Some(ValWord bs) ->
forall p u,reached(function_body guestFn_destroy_storage)en p u ->
FLOOKUP(globals u)sk_key=Some(ValWord(block_key_address bs)).
Proof.
intros D start Root G p u Within.
assert(C:code start=guest_table)by exact(evaluate_decls_functions _ guestAst s0 D).
destruct ProofBatch0085.Qz1d56.journal_entry_checks as(_ & _ & _ & Closed & Good).
destruct(reached_cut _ _ _ Closed _ _ _ _ C Good destroy_requires_initialization Root)
as(q & st & Q & At & Path).
pose proof(reached_selected tail_marker _ _ _ _ C At Q)as In;rewrite unique_initialized_tail in In;destruct In as[<-|[]].
destruct(initialized_block_key_address input ctxt s0 k st D At)as(base & BG & Key).
pose proof(path_code _ _ C _ _ At)as Cs.
destruct initialized_tail_checked as(_ & _ & _ & _ & Stable & Keeps & _).
rewrite(proj2(reached_keeps_key _ _ (proj1 block_pointer_after_init) _ _ _ _ Cs (proj2 block_pointer_after_init) Path)),BG in G;injection G as <-.
rewrite(proj2(reached_keeps_key _ _ Keeps _ _ _ _ Cs Stable (reached_trans _ _ _ _ _ _ Path Within)));exact Key.
Qed.
End Qz1e50.

Module Qz1e51.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz1e50 Qz1d56 Qzcca Qz6ad Qz876 Qz8e6 Qz32a Qz8eb Qz17c Qz1e Qze1 Qz81 Qz18 Qz3 Qz5 Qze3 Qz31e Qz8f2 Qz6ac Qz3ac Qz333 Qz1aaa Qz1aab Qzd52 Qzd54 Qz450 Qz23 Qze97 Qz4f.
Open Scope N_scope.
Local Opaque evaluate.

Theorem tail_transaction_floor input ctxt s0 k st p u bs tx:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start initialized_attempt_tail st ->reached initialized_attempt_tail st p u ->
FLOOKUP(globals u)(strlit "bs")=Some(ValWord bs) ->FLOOKUP(globals u)(strlit "ts")=Some(ValWord tx) ->
w2n bs+80<=w2n tx ->exists log,w2n(block_key_address bs)+64<=w2n log /\w2n log+journal_bytes<=w2n tx /\
FLOOKUP(globals st)(strlit "journal")=Some(ValWord log).
Proof.
intros D start Init At B T Positive.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain _ _ _ D)).
pose proof(path_code _ _ (proj1 M) _ _ Init)as C.
destruct(initialized_block_key_address input ctxt s0 k st D Init)as(block & BG & Key).
rewrite(proj2(reached_keeps_key _ _ (proj1 block_pointer_after_init) _ _ _ _ C (proj2 block_pointer_after_init) At)),BG in B;injection B as <-.
destruct(initialized_tail_journal start st M (declaration_base _ _ _ D)Init)as(buf & log & stop & (Buf & J & Cap & Pt) & Pre & Size).
change(FLOOKUP(globals st)sk_key=Some(ValWord buf))in Buf;rewrite Key in Buf;injection Buf as <-.
assert(Floor:pointer_property(above_floor(w2n log+journal_bytes))st)by(exists stop;exact(conj Pt Size)).
destruct(tx_floor_in_attempt st _ C Floor(initialized_attempt_tx_zero input ctxt s0 k st D Init)_ _ At)as(w & W & Bound).
rewrite T in W;injection W as <-;exists log;split;[exact Pre|split;[|exact J]].
destruct Bound as[->|Ok];[change(w2n block+80<=0)in Positive;lia|exact Ok].
Qed.
End Qz1e51.

Module Qz1e52.
Import Base.
Import Ast.
Import Qz1db5 Qz876 Qz1d56.
Example written_after_initialization:
before_cut tail_marker ProofBatch0085.Qz1d56.journal_entry_mark ProofBatch0085.Qz1d56.before_journal_name written_binding=false.
Proof. vm_compute;reflexivity. Qed.
End Qz1e52.

Module Qz1e53.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz1c3 Qz17c Qz318 Qz32a Qz3ad Qz6ad Qz876 Qz18 Qze1 Qz81 Qze3 Qz1e Qz6ac Qz600 Qz8e6 Qz159.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque guestAst guest_table.
Import lemmas.
Import alignment.


Import Qz1db5 Qz1d4b Qz1d4c Qz1e2f Qz1e4c Qz1e4b Qz1d1d Qz1d1c Qz1d52 Qz19d2 Qz1d91 Qzab0 Qz1e51 Qzdef Qzf0d Qzd52 Qzd54 Qz3ac Qz333 Qz450 Qz23 Qz8f2 Qz31f Qzcca Qz8eb Qz1d56 Qz1010 Qz3ad Qz18 Qzdf7 Qzd65 Qz670 Qzc08 Qz8b7.
Import Qz1e52 Qz1 Qz101e Qz4f Qz31e.
Local Opaque evaluate guest_table guestAst before_cut constructor_binding.
Theorem written_storage_key {F}(start en gate:state 64 F) written:
mapped start ->base_addr start=n2w sourceBase ->reached Qz1e.entry_call start deleg_body en ->
lreach deleg_body en after_set_for gate ->has_word gate(strlit "written")written ->
exists st key log,reached Qz1e.entry_call start initialized_attempt_tail st /\
reached initialized_attempt_tail st after_set_for gate /\ FLOOKUP(globals st)sk_key=Some(ValWord key) /\FLOOKUP(globals st)(strlit "journal")=Some(ValWord log) /\w2n key+64<=w2n log /\w2n log+journal_bytes<=w2n written.
Proof.
intros M Base Root Prefix W;destruct(written_allocation_origin start en gate written M Base Root Prefix W)as(pre & At & H & Rest).
destruct ProofBatch0085.Qz1d56.journal_entry_checks as(_ & _ & _ & Closed & Good).
destruct(reached_cut _ _ _ Closed _ _ _ _ (proj1 M)Good written_after_initialization At)as(q & st & Q & Visit & Path).
pose proof(reached_selected tail_marker _ _ _ _ (proj1 M)Visit Q)as In;rewrite unique_initialized_tail in In;destruct In as[<-|[]].
destruct(initialized_tail_journal start st M Base Visit)as(key & log & stop & (Buf & J & Cap & Top) & Gap & Size).
assert(Floor:pointer_property(above_floor(w2n log+journal_bytes))st)by(exists stop;auto).
destruct constructor_heap_checks as(Writers & _).
destruct(observed_output_floor constructor_binding initialized_attempt_tail st pre written_binding (w2n log+journal_bytes)
Writers (path_code _ _ (proj1 M) _ _ Visit)(proj1(proj2 initialized_tail_checked))Floor Path ltac:(vm_compute;reflexivity))as(hp & Ptr & Bound & _).
unfold heap_ptr_at in H;rewrite H in Ptr;injection Ptr as <-.
exists st,key,log;exact(conj Visit(conj(reached_trans _ _ _ _ _ _ Path Rest)(conj Buf(conj J(conj Gap Bound))))).
Qed.

Theorem authorization_key_at_lookup input ctxt s0 k en gate written p u bs tx:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start deleg_body en ->lreach deleg_body en after_set_for gate ->has_word gate(strlit "written")written ->
reached after_set_for gate p u ->FLOOKUP(globals u)(strlit "bs")=Some(ValWord bs) ->FLOOKUP(globals u)(strlit "ts")=Some(ValWord tx) ->w2n bs+80<=w2n tx ->
FLOOKUP(globals u)sk_key=Some(ValWord(block_key_address bs)) /\w2n(block_key_address bs)+64<=w2n written /\w2n(block_key_address bs)+64<=w2n tx.
Proof.
intros D start Root Prefix W Here Bs Ts Positive.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qz23.declaration_domain _ _ _ D)).
destruct(written_storage_key start en gate written M (Qz450.declaration_base _ _ _ D) Root Prefix W)as(st & key & log & Visit & Path & Buf & J & Gap & Fit).
pose proof(reached_trans _ _ _ _ _ _ Path Here)as Full.
destruct(tail_transaction_floor input ctxt s0 k st p u bs tx D Visit Full Bs Ts Positive)as(j & Lo & Hi & _).
destruct(initialized_block_key_address input ctxt s0 k st D Visit)as(base & BG & Key).
rewrite Key in Buf;injection Buf as <-.
pose proof(path_code _ _ (proj1 M) _ _ Visit)as C.
rewrite(proj2(reached_keeps_key _ _ (proj1 block_pointer_after_init) _ _ _ _ C (proj2 block_pointer_after_init) Full)),BG in Bs;injection Bs as <-.
destruct initialized_tail_checked as(_ & _ & _ & _ & Stable & Keeps & _).
rewrite(proj2(reached_keeps_key _ _ Keeps _ _ _ _ C Stable Full));split;[exact Key|lia].
Qed.




Definition registered_code_rows {F}(s:state 64 F) written second a d:=
exists bs tx msg fence first owns,runtime_tables_owning s bs tx msg fence first owns /\
(exists bytes,52<=bytes /\owns(block_key_address bs)bytes) /\
forall row,List.In row [auth_row written a;auth_row second d] ->forall c k,
instance_segments row c k ->exists b n,owns b n /\w2n b<=w2n c /\w2n c+k<=w2n b+n.

Theorem initialized_code_rows input ctxt s0 k en gate written second p u a d:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start deleg_body en ->lreach deleg_body en after_set_for gate ->has_word gate(strlit "written")written ->
reached after_set_for gate p u ->registered_code_rows u written second a d ->code_peer_catalog u written second a d.
Proof.
intros D start Root Prefix W Here (bs & tx & msg & fence & first & owns & Tables & (bytes & Len & Buf) & Cover).
pose proof Tables as(h & os & fs & ws & _ & _ & _ & Pos & _ & _ & _ & _ & B & T & _).
destruct(authorization_key_at_lookup input ctxt s0 k en gate written p u bs tx D Root Prefix W Here B T Pos)as(Sk & Old & Before).
set(addr:=block_key_address bs).
exists bs,tx,msg,fence,first,(fun b n=>owns b n \/(b=addr /\n=52)),addr.
split;[exact(runtime_owns_prefix u bs tx msg fence first owns addr bytes 52 Tables Buf ltac:(lia))|].
split;[exact Sk|split;[unfold addr;lia|split;[unfold addr;lia|split;[right;auto|]]]].
intros peer I c width Seg;destruct(Cover peer I c width Seg)as(b & n & O & Lo & Hi);exists b,n;auto.
Qed.
End Qz1e53.

Module Qz1e54.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qze0 Qz144e Qz101e Qz1011 Qz150 Qz2ac Qzcde Qz55 Qz4f5 Qz81 Qze1 Qz5 Qz3 Qz1010 Qz1218 Qz1019 Qzcdf Qz16a Qz173 Qz8c3 Qz10ff Qze3 Qz18 Qz9d Qz159 Qz40 Qz67 Qz6a4.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst arithmetic_reader arithmetic_read_only.

Import Qz123d Qz1e4f Qzc08 Qz8c2 Qz1d4a Qz31e Qzdee Qzf0d Qze98 Qz159 Qz1270 Qze97 Qz8c5 Qzd60 Qz8d8 Qz1c3 Qzefe Qz4a Qz670 Qz8c Qzd4 Qz184 Qz2ac Qz6a5 Qz1 Qz4f Qzd64 Qzddd Qzc0c Qz17ca Qz8b7 Qzd62.
Local Abbreviation getcode:=(function_body guestFn_get_code).
Import Qz10d5 Qz15c5 Qz1321 Qz8f2 Qz19d2 Qz1d1c Qzc09 Qzd5b Qz1d1d Qz19a9 Qz1e2d Qz1e53 Qz1e4b Qz1d91.

Lemma lookup_key_group_frame {F}(s t:state 64 F)bs tx msg fence first owns bytes:
runtime_tables_owning s bs tx msg fence first owns ->owns(block_key_address bs)bytes ->52<=bytes ->
w2n(block_key_address bs)+52<=w2n tx ->globals t=globals s ->memaddrs t=memaddrs s ->be t=be s ->
unchanged_around_bytes s t(w2n(block_key_address bs))52 ->runtime_tables_owning t bs tx msg fence first owns.
Proof.
intros Tabs O Len Gap G D B W;pose proof Tabs as(hp & os & fs & ws & H & A & Cap & Bs & Tx & Fence & Msg & Bound & _).
pose proof(block_key_above_record bs ltac:(lia))as KLow.
destruct(runtime_group_snapshot s bs tx msg fence first hp owns Tabs H)as(old & fresh & warm & _ & _ & _ & Group & Frame).
apply(Frame t hp);try solve[unfold heap_ptr_at;now rewrite G|exact A|lia|now rewrite G|exact D|exact B].
intros a Cell;apply W;destruct Cell as[Old|[New|[Mslot|(r & b & n & I & Seg & Word)]]].
- left;unfold contained_word in Old;lia.
- right;unfold contained_word in New;lia.
- right;unfold contained_word in Mslot;lia.
- pose proof(proj2(proj1 Group r I) _ _ _ _ O Seg)as Apart.
unfold contained_word in Word;unfold segment_apart in Apart;lia.
Qed.

Lemma code_mark_pair_before {F}(s u:state 64 F) ls q xs hp written second a d buf:
mapped s ->w2n written<=w2n second ->FLOOKUP(globals s)(strlit "sk_buf")=Some(ValWord buf) ->
w2n buf+52<=w2n written ->lreach getcode s q u ->calls_here q(strlit "htab_set")xs ->
let e:=set_locals ls(dec_clock u) in heap_ptr_at e hp ->
instance_group e hp (below_owns prefix_base written)[auth_row written a;auth_row second d] ->
heap_ptr_at s hp /\instance_group s hp (below_owns prefix_base written)[auth_row written a;auth_row second d].
Proof.
intros M Order Sk End Lex Call e H Group.
destruct(code_mark_prefix s u q xs buf M Sk ltac:(pose proof(w2n_lt written);lia) Lex Call)as(_ & _ & G & D & B & W).
split;[unfold heap_ptr_at in *;change(FLOOKUP(globals u)(strlit "heap_ptr")=Some(ValWord hp))in H;now rewrite G in H|].
apply(group_data_frame e s hp hp _ _ Group (N.le_refl _) (eq_sym D)(eq_sym B)).
intros row c n cell I Seg Inside;pose proof(proj1(instance_span e hp row c n (proj1(proj1 Group row I)) Seg))as Low.
symmetry;apply W;right;unfold contained_word in Inside;destruct I as[<-|[<-|[]]];cbn[auth_row table_address]in Low;lia.
Qed.
End Qz1e54.

Module Qz1e55.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz1d63 Qz1d62 Qz1d58 Qz1d4e Qz1d50 Qzab0 Qz1d57 Qz150a Qzfcf SiteEm Qz1010 Qz1218 Qz81 Qz31e Qze1 Qz1e Qz18 Qz3 Qz5 Qz2ac Qz1270 Qz101e.
Open Scope N_scope.
Local Opaque evaluate.

Import Qz1d64 Qz1d67 Qz1541 Qz1543 Qz31f Qz318 Qz173 Qz105f Qze3.

Import Qz8c.
Definition code_operand(p:prog 64):=match p with
|panLang.Call _ f (panLang.Load One(Op asm.Add[Var Global g;Const off])::_)
|DecCall _ _ f (panLang.Load One(Op asm.Add[Var Global g;Const off])::_) _=>
bool_decide(f=strlit "htab_set")&&bool_decide(g=strlit "ts")&&bool_decide(off=n2w 40)
|_=>false end.
Example delegated_code_check:
forallb(fun p=>negb(code_operand p))(subs deleg_body)=true /\
forallb(fun g=>bool_decide(g=strlit "get_code") ||
forallb(fun p=>negb(code_operand p))(subs(bodyof g)))sender_callees=true.
Proof. vm_compute;split;reflexivity. Qed.

Theorem delegated_code_site {F} mark(en s:state 64 F) site:
forallb(fun p=>negb(mark p))(subs deleg_body)=true ->
forallb(fun g=>bool_decide(g=strlit "get_code") || forallb(fun p=>negb(mark p))(subs(bodyof g)))sender_callees=true ->
code en=guest_table ->reached deleg_body en site s ->mark site=true ->
exists u,reached deleg_body en (function_body guestFn_get_code)u /\ lreach(function_body guestFn_get_code)u site s.
Proof.
intros No Class C Visit Mark;destruct delegation_update_scope as(A & B & _).
pose (root_member:=fun f I=>memb_in f sender_callees(proj1(forallb_forall _ _)A f I)).
pose (child_member:=fun g f Ig I=>memb_in f sender_callees(proj1(forallb_forall _ _)
(proj1(forallb_forall _ _)B g Ig) f I)).
destruct(activation_split _ _ _ _ Visit)as[L|(p & u & g & xs & b & ls & sh & Prior & Here & Enter & L)].
- pose proof(proj1(forallb_forall _ _)No _ (lreach_sub _ _ _ _ L))as Bad;change(negb(mark site)=true)in Bad;rewrite Mark in Bad;discriminate.
- assert(Ig:In g sender_callees).
{ destruct(reached_closure deleg_body en sender_callees C root_member child_member _ _ Prior)as[P|(f & If & Ip)].
- exact(root_member g(calls_callees _ _ _ _ (lreach_sub _ _ _ _ P)Here)).
- exact(child_member f g If(calls_callees _ _ _ _ Ip Here)). }
pose proof(entry_reached _ _ _ _ _ _ _ _ _ Prior Here Enter)as Inside.
pose proof(entry_body _ _ _ _ _ _ (path_code _ _ C _ _ Prior)Enter)as Body.
pose proof(proj1(forallb_forall _ _)Class _ Ig)as K;apply orb_true_iff in K as[K|K].
+ apply bool_decide_spec in K;subst g;
exists(set_locals ls(dec_clock u));subst b;exact(conj Inside L).
+ subst b;pose proof(proj1(forallb_forall _ _)K _ (lreach_sub _ _ _ _ L))as Bad;change(negb(mark site)=true)in Bad;rewrite Mark in Bad;discriminate.
Qed.
End Qz1e55.

Module Qz1e56.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzf31 Qz479 Qz60c Qz55 Qz2ac Qz18 Qz1e Qze1 Qz81 Qz31e Qze3.
Open Scope N_scope.

Import Qz1c6c Qz616 Qz4f5 Qz56 Qz5 Qz3 Qz8b8 Qz477 Qz473 Qz150a Qze50 Qz173.
Local Opaque evaluate guest_table guestAst.


Import Qzab0 Qz1d6e Qz1 Qzd4.
Import Qz1715 Qz1010.
Import Qz1be0 Qz1218.
Import Qz1d8f Qz1d8e Qz1d1d Qz1d77 Qz159 Qz4f Qzc08 Qz31e.
Definition selector_writer(f:funname):=existsb(fun g=>bool_decide(f=g))(map strlit["recover_authority";"warm_address";"validate_authorization_checks"]).
Example selector_end_quote:
invariant_check pure_statement selector_writer selection_test=true.
Proof. vm_compute;reflexivity. Qed.




Theorem selected_key_above_arrays {F}(s chosen:state 64 F) written second tab key:
mapped s ->authorization_tables s written second ->(tab=written \/tab=second) ->
has_word s(strlit "authority")(n2w 0) ->evaluate(selection_test,s)=(None,chosen) ->
has_word chosen(strlit "authority")key ->key<>n2w 0 ->
authorization_array_end chosen tab=authorization_array_end s tab ->
authorization_array_end chosen tab<=w2n key.
Proof.
intros M(hp & a & b & Ptr & A & Cap & Pair) Table Zero Run K NZ Frame.
destruct(selection_recovers_key s chosen key M Zero Run K NZ)as(ls & z & _ & _ & Recover & _).
assert(Nonzero:ValWord key<>ValWord(n2w 0))by(intros Eq;injection Eq as Eq;contradiction).
destruct(successful_authority_at_entry_heap (set_locals ls(dec_clock s)) z hp _ M Ptr A Cap Recover Nonzero)as(Eq & _);injection Eq as Eq;subst key.
rewrite Frame;destruct Table as[->| ->].
- exact(authorization_array_end_bounded s hp (auth_row written a)(proj1(proj1 Pair _ (or_introl eq_refl)))).
- exact(authorization_array_end_bounded s hp (auth_row second b)(proj1(proj1 Pair _ (or_intror(or_introl eq_refl))))).
Qed.
End Qz1e56.

Module Qz1e57.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Qz60c Qz479 Qz55 Qz1715 Qz31e Qz1218 Qz1011 Qz1010 Qz5 Qz81 Qze1 Qz477 Qz473 Qz1483 Qz1d76 Qz1d8e Qz616.

Section Prefix.
Variables (mark leaf:prog 64->bool)(callee:funname->bool).
Definition contains_mark(p:prog 64):=existsb mark(subs p).
Fixpoint before_setter(p:prog 64):bool:=
if contains_mark p then match p with
| Dec _ _ _ a=>before_setter a
| DecCall _ _ f _ a=>negb(mark p) &&callee f &&before_setter a
| Seq a b=>before_setter a &&before_setter b &&(negb(contains_mark b)||(negb(contains_mark a) &&invariant_check leaf callee a))
| If _ a b=>before_setter a &&before_setter b
| Call (Some(_,None)) _ _=>true
| _=>false end else true.

Context {F:Type}(root:prog 64)(start:state 64 F)(P:state 64 F->Prop).
Hypothesis same:forall x y,memory_globals y=memory_globals x ->P x ->P y.
Hypothesis leaves:forall p,leaf p=true ->ProofBatch0068.Qz1483.preserves_lexical_phrase root start P p.
Hypothesis calls:forall p f xs,mark p=false ->callee f=true ->calls_here p f xs ->preserves_lexical_invocation root start P p f xs.

Lemma marked_in p s q (u:state 64 F):lreach p s q u ->mark q=true ->contains_mark p=true.
Proof. intros R Hit;apply existsb_exists;exists q;split;[exact(lreach_sub _ _ _ _ R)|exact Hit]. Qed.

Theorem before_setter_sound p:before_setter p=true ->forall s q u,lreach root start p s ->P s ->
lreach p s q u ->mark q=true ->P u.
Proof.
induction p;intros Check st q u At Live Path Hit;pose proof(marked_in _ _ _ _ Path Hit)as Seen;
cbn[before_setter]in Check;rewrite Seen in Check;try discriminate Check;
destruct(lreach_first _ _ _ _ Path)as[(_ & ->)|(v & z & Step & Rest)];try exact Live;
pose proof(lrs _ _ _ _ _ _ At Step)as Next.
- inversion Step;subst;eapply IHp;[exact Check|exact Next|exact(same st (set_var m val st) eq_refl Live)|exact Rest|exact Hit].
- repeat rewrite andb_true_iff in Check;destruct Check as((L & R) & Pre);inversion Step;subst.
+ eapply IHp1;eassumption.
+ pose proof(marked_in _ _ _ _ Rest Hit)as InR;rewrite InR in Pre;cbn in Pre.
eapply IHp2;[exact R|exact Next| |exact Rest|exact Hit].
apply andb_true_iff in Pre as(Absent & Full);apply negb_true_iff in Absent.
assert(Left:lreach root start p1 st)by(eapply lrs;[exact At|apply l_seql]).
refine(lexical_phrase_check p1 st P same leaf callee _ _ p1 Full st None _ (lr0 _ _) Live _ Logic.I);[| |assumption].
* intros node Ok x o endp Local;exact(leaves node Ok x o endp(join_lexical_paths _ _ _ _ _ _ Left Local)).
* intros node f xs Ok Here x body ls rt o endp Local.
assert(Off:mark node=false)by(destruct(mark node)eqn:Test;[pose proof(marked_in _ _ _ _ Local Test);congruence|reflexivity]).
exact(calls node f xs Off Ok Here x body ls rt o endp(join_lexical_paths _ _ _ _ _ _ Left Local)).
- apply andb_true_iff in Check as(L & R);inversion Step;subst;
match type of Rest with lreach(if ?g then _ else _)_ _ _=>destruct g end;[eapply IHp1|eapply IHp2];eassumption.
- destruct o as[[dst[h|]]|];try discriminate;inversion Step.
- repeat rewrite andb_true_iff in Check;destruct Check as((Off & C) & B);apply negb_true_iff in Off;inversion Step;subst.
eapply IHp;[exact B|exact Next| |exact Rest|exact Hit].
lazymatch type of At with lreach _ _ ?site _ =>
lazymatch goal with E:Qz81.entry_call st ?f ?xs ?body ?ls ?rt,
Bdy:evaluate(_,_)=(Some(panSem.Return ?rv),?fin) |- P ?dst =>
exact(same fin dst eq_refl (calls site f xs Off C (conj eq_refl eq_refl) st body ls rt _ fin At Live E Bdy Logic.I)) end end.
Qed.
End Prefix.

Definition inserts_into (name:mlstring)(p:prog 64):=match p with
| Call _ f (Var Local k::_)|DecCall _ _ f (Var Local k::_) _=>bool_decide(f=strlit "htab_set") &&bool_decide(k=name)
| _=>false end.
Definition before_written_writer(f:funname):=existsb(fun n=>bool_decide(f=n))
(map strlit["account_exists";"charge_state_gas";"charge_gas";"htab_has"]).
Definition before_second_writer(f:funname):=before_written_writer f ||existsb(fun n=>bool_decide(f=n))
(map strlit["htab_set";"get_pre_state_account";"get_code";"is_valid_delegation";"memeq"]).
Example authority_setter_prefixes:
before_setter(inserts_into(strlit "written"))pure_statement before_written_writer valid_authority_body=true /\
before_setter(inserts_into(strlit "set_for"))pure_statement before_second_writer valid_authority_body=true.
Proof. vm_compute;split;reflexivity. Qed.

Import Qz1e56 Qz1d77 Qz1d1d Qzd4 Qz4f5 Qz18 Qz2ac Qze3 Qz31e Qz56 Qz1 Qz1d6e Qz101e.
Open Scope N_scope.
End Qz1e57.

Module Qz1e58.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz1d63 Qz1d62 Qz1d58 Qz1d4e Qz1d50 Qzab0 Qz1d57 Qz150a Qzfcf SiteEm Qz1010 Qz1218 Qz81 Qz31e Qze1 Qz1e Qz18 Qz3 Qz5 Qz2ac Qz1270 Qz101e.
Open Scope N_scope.
Local Opaque evaluate.

Import Qz1d64 Qz1d67 Qz1541 Qz1543 Qz31f Qz318 Qz173 Qz105f Qze3.

Import Qz8c.
Import Qz1011 Qz1d6c Qz1d66 Qz15b0 Qzf0d Qz1d69 Qz123d Qz2ac Qz159.
Import Qz1e4d Qz1e55 Qz1e4b Qz1e4a Qz873 Qz649 Qz31f Qz1e57.
Definition read_mark(p:prog 64):=account_mark p ||code_operand p.
Definition reader_name g:=existsb(fun k=>bool_decide(g=k))account_mark_names ||bool_decide(g=strlit "get_code").
Example query_mark_declarations:
forallb(declaration_origin (contains_mark read_mark) reader_name)(functions guestAst)=true /\
forallb(fun g=>negb(contains_mark read_mark(bodyof g)))query_names=true /\
forallb(fun g=>forallb(fun p=>negb(code_operand p))(subs(bodyof g)))account_mark_names=true /\
forallb(fun p=>negb(account_mark p))(subs(function_body guestFn_get_code))=true.
Proof. vm_compute;repeat split;reflexivity. Qed.

Theorem query_mark_owner {F} root(e s:state 64 F)q:
contains_mark read_mark root=false ->code e=guest_table ->reached root e q s ->read_mark q=true ->
(exists g,In g account_mark_names /\reached root e(bodyof g)s) \/
exists getter,reached root e(function_body guestFn_get_code)getter /\lreach(function_body guestFn_get_code)getter q s.
Proof.
intros Off C At Mark;destruct query_mark_declarations as(Decl & _ & Readers & Code).
assert(Has:forall p z,lreach p z q s ->contains_mark read_mark p=true).
{ intros p z Path;apply existsb_exists;exists q;split;[exact(lreach_sub _ _ _ _ Path)|exact Mark]. }
destruct(activation_split _ _ _ _ At)as[L|(node & u & g & xs & b & ls & rt & Prior & Here & Enter & L)].
{ pose proof(Has _ _ L)as On;rewrite Off in On;discriminate On. }
pose proof(path_code _ _ C _ _ Prior)as Cu.
pose proof(marked_call_origin (contains_mark read_mark) reader_name Decl _ _ _ _ _ _ Cu Enter(Has _ _ L))as Name.
pose proof(entry_body _ _ _ _ _ _ Cu Enter)as Body.
pose proof(entry_reached _ _ _ _ _ _ _ _ _ Prior Here Enter)as Visit;subst b.
unfold reader_name in Name;apply orb_true_iff in Name as[Acct|Lookup].
- apply existsb_exists in Acct as(k & I & Eq);apply bool_decide_spec in Eq;subst k.
pose proof(proj1(forallb_forall _ _)(proj1(forallb_forall _ _)Readers _ I)_ (lreach_sub _ _ _ _ L))as No.
assert(M:account_mark q=true)by(unfold read_mark in Mark;change(negb(code_operand q)=true)in No;apply negb_true_iff in No;rewrite No,orb_false_r in Mark;exact Mark).
pose proof(proj1(forallb_forall _ _)(proj2(proj2 account_mark_owners)) _ I)as Head.
pose proof(leading_mark_at_entry _ _ _ _ Head L M)as ->;left;exists g;auto.
- apply bool_decide_spec in Lookup;subst g;right;exists(set_locals ls(dec_clock u));auto.
Qed.

Lemma field_read_mark site args: calls_here site(strlit "htab_set")args ->
existsb(fun d=>matches_table d args)query_fields=true ->read_mark site=true.
Proof.
intros Here Fields;apply existsb_exists in Fields as(field & Fld & Match).
rewrite(matched_arguments _ _ Match)in Here;destruct Fld as[<-|[<-|[<-|[]]]];
destruct site;try contradiction;destruct Here as[-> ->];reflexivity.
Qed.

Lemma allowed_set_fields site args: calls_here site(strlit "htab_set")args ->foreign_query_set site=false ->
existsb(fun d=>matches_table d args)query_fields=true.
Proof.
intros Here Good;destruct site;cbn[calls_here]in Here;try contradiction;destruct Here as[-> ->];
change(negb(existsb(fun d=>matches_table d args)query_fields)=false)in Good;now apply Bool.negb_false_iff in Good.
Qed.

Lemma checked_query_setter_reader {F} (root:prog 64)(e v:state 64 F):
excludes_site foreign_query_set query_member root=true ->
excludes_site(disallowed_parent setter_header(fun _=>false))(fun _=>true)root=true ->
setter_header root=false ->contains_mark read_mark root=false ->code e=guest_table ->reached root e(function_body guestFn_htab_set)v ->
exists q u args ls,(reached root e q u /\calls_here q(strlit "htab_set")args /\v=set_locals ls(dec_clock u)) /\
((exists g,In g account_mark_names /\reached root e(bodyof g)u) \/
exists getter,reached root e(function_body guestFn_get_code)getter /\lreach(function_body guestFn_get_code)getter q u).
Proof.
intros Exclude NoParents Off No C At;destruct setter_incoming_checked as(Decl & Parents).
destruct(reached_incoming setter_header(fun _=>false)named_setter Decl Parents root e v (function_body guestFn_htab_set) C NoParents Off At eq_refl)
as(site & x & V & _ & [Bad|(fn & args & ls & rt & Name & Here & Enter & ->)]);[discriminate Bad|].
apply bool_decide_spec in Name;subst fn.
pose proof(excluded_reach _ _ (proj1 query_origin_quote) _ _ _ _ C Exclude V)as Good.
assert(M:existsb(fun d=>matches_table d args)query_fields=true).
{ exact(allowed_set_fields site args Here Good). }
exists site,x,args,ls;split;[auto|].
exact(query_mark_owner root e x site No C V(field_read_mark site args Here M)).
Qed.


Lemma query_name_member f:account_query f=true ->List.In f query_names.
Proof.
unfold account_query;intros Q;apply existsb_exists in Q as(k & K & Eq).
apply bool_decide_spec in Eq;subst f;now apply in_map.
Qed.
Definition reader_checks f:=query_origin_checks f && negb(contains_mark read_mark(bodyof f)).
Example quoted_reader_checks:forallb reader_checks query_names=true.
Proof. vm_compute;reflexivity. Qed.

Lemma split_four a b c d:(a && b && negb c && negb d)%bool=true ->
a=true /\b=true /\c=false /\d=false.
Proof. destruct a,b,c,d;simpl;intuition discriminate. Qed.

Local Opaque bodyof excludes_site contains_mark setter_header query_member.
Theorem query_setter_reader {F} f(e v:state 64 F):
account_query f=true ->code e=guest_table ->reached(bodyof f)e(function_body guestFn_htab_set)v ->
exists q u args ls,(reached(bodyof f)e q u /\calls_here q(strlit "htab_set")args /\v=set_locals ls(dec_clock u)) /\
((exists g,In g account_mark_names /\reached(bodyof f)e(bodyof g)u) \/
exists getter,reached(bodyof f)e(function_body guestFn_get_code)getter /\lreach(function_body guestFn_get_code)getter q u).
Proof.
intros Q C At.
pose proof(proj1(forallb_forall _ _)quoted_reader_checks f(query_name_member f Q))as Check.
unfold reader_checks,query_origin_checks in Check.
destruct(split_four _ _ _ _ Check)as(A & B & Off & No).
exact(checked_query_setter_reader (bodyof f) e v A B Off No C At).
Qed.
End Qz1e58.

Module Qz1e59.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qze0 Qz144e Qz101e Qz1011 Qz150 Qz2ac Qzcde Qz55 Qz4f5 Qz81 Qze1 Qz5 Qz3 Qz1010 Qz1218 Qz1019 Qzcdf Qz16a Qz173 Qz8c3 Qz10ff Qze3 Qz18 Qz9d Qz159 Qz40 Qz67 Qz6a4.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst arithmetic_reader arithmetic_read_only.

Import Qz123d Qz1e4f Qzc08 Qz8c2 Qz1d4a Qz31e Qzdee Qzf0d Qze98 Qz159 Qz1270 Qze97 Qz8c5 Qzd60 Qz8d8 Qz1c3 Qzefe Qz4a Qz670 Qz8c Qzd4 Qz184 Qz2ac Qz6a5 Qz1 Qz4f Qzd64 Qzddd Qzc0c Qz17ca Qz8b7 Qzd62.
Local Abbreviation getcode:=(function_body guestFn_get_code).
Import Qz10d5 Qz15c5 Qz1321 Qz8f2 Qz19d2 Qz1d1c Qzc09 Qzd5b Qz1d1d Qz19a9 Qz1e2d Qz1e53 Qz1e4b Qz1d91.

Import SourceSemantics Parameters.
Import Qz1e54 Qz6ad Qz876 Qz17c Qz1e Qz1d52 Qz450 Qz23 Qzab0 Qz1d54 Qz8f2 Qz6ac.

Theorem code_query_registration input ctxt s0 k en gate written second s q u xs ls:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start deleg_body en ->lreach deleg_body en after_set_for gate ->has_word gate(strlit "written")written ->
w2n written<=w2n second ->reached after_set_for gate getcode s ->lreach getcode s q u ->calls_here q(strlit "htab_set")xs ->
(forall hp a d,heap_ptr_at s hp ->instance_group s hp (below_owns prefix_base written)
[auth_row written a;auth_row second d] ->registered_code_rows s written second a d) ->
query_setter_registration(set_locals ls(dec_clock u))written second.
Proof.
intros D start Root Pre W Order Getter Path Here Rows hp a d Ptr Pair.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qz23.declaration_domain _ _ _ D)).
pose proof(path_mapped _ _ _ _ (path_mapped _ _ _ _ (path_mapped _ _ _ _ M Root)(lreach_reached _ _ _ _ Pre)) Getter)as Mg.
destruct(written_storage_key start en gate written M (Qz450.declaration_base _ _ _ D)Root Pre W)
as(st & key & log & At & Tail & Sk & J & Old & Top).
pose proof(path_code _ _ (proj1 M) _ _ At)as Cs.
destruct initialized_tail_checked as(_ & _ & _ & _ & Stable & Keeps & _).
assert(Key:FLOOKUP(globals s)sk_key=Some(ValWord key)).
{ rewrite(proj2(reached_keeps_key _ _ Keeps _ _ _ _ Cs Stable (reached_trans _ _ _ _ _ _ Tail Getter)));exact Sk. }
destruct(code_mark_pair_before s u ls q xs hp written second a d key Mg Order Key ltac:(lia) Path Here Ptr Pair)as(H & Before).
destruct(Rows hp a d H Before)as(bs & tx & msg & fence & first & owns & Tables & (bytes & Len & Buf) & Cover).
pose proof Tables as(h0 & os & fs & ws & _ & _ & _ & Pos & _ & _ & _ & _ & B & T & _).
destruct(authorization_key_at_lookup input ctxt s0 k en gate written _ s bs tx D Root Pre W Getter B T Pos)as(Sk0 & _ & End).
rewrite Key in Sk0;injection Sk0 as ->.
destruct(code_mark_prefix s u q xs (block_key_address bs) Mg Key ltac:(pose proof(w2n_lt tx);lia) Path Here)as(_ & _ & G & Dom & Byte & Words).
exists bs,tx,msg,fence,first,owns;split;[|exact Cover].
apply(lookup_key_group_frame s (set_locals ls(dec_clock u)) bs tx msg fence first owns bytes Tables Buf Len ltac:(lia) G Dom Byte Words).
Qed.
End Qz1e59.

Module Qz1e5a.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz1d4b Qz1d1a Qz1d4c Qz1d4d Qz1d19 Qzab0 Qz6a4 Qz1d4e Qz1d4f Qz1d1c Qz4f5 Qz159 Qz4f Qz1270 Qz101e Qz1e Qze3 Qze1 Qz81 Qz31e Qz1010 Qz1bd1 Qz1011 Qz1 Qz318 Qz44a Qz1218 Qz1bcd Qz1bcc Qz19cc Qz18 Qz5 Qz3 Qz2ac Qz450 Qz23.
Open Scope N_scope.
Local Opaque evaluate.


Import extra.
Import Qz8f Qz1d50 Qz1d53 Qz1d1d Qz1d52.
Import Qzc14 Qz1d54 Qz1d69 Qz19d2 Qzc09 Qzc08 Qz670 Qz675 Qzc06.

Import Qz1d6b Qz1d6c Qz1d6d Qz1d6f Qz1d70 Qz56 Qz616 Qz60c Qz1483 Qz55 Qz54 Qz477 Qze50 Qz2ef.
Import Qz17b Qz1d71 Qzaaf Qzaa2 Qzcf7 Qz17c Qz3e4 Qz5ad Qz4a Qz2c8 Qz86f Qz1715.
Import Qz1d72 Qz19a9 Qzebc Qz16b8 Qzd4 Qzd5b.
Import Qz624 Qz625 Qz1d73 Qz1d90 Qz1d91 Qz1d92 Qz1d98.
Import Qz1e49 Qz1d1e Qz1d45 Qz709 Qze05 Qz491 Qz165e Qz473 Qze7f Qz319 Qz3ab.
Import Qz1e4a.
Local Opaque arithmetic_reader arithmetic_read_only invariant_check bodyof guest_table guestAst.
Lemma query_leaf_pair {F}(s t:state 64 F) f args body ls rt r written second:
mapped s ->base_addr s=n2w sourceBase ->w2n written<=w2n second ->
terminal_query f=true ->
Qz81.entry_call s f args body ls rt ->query_layouts body(set_locals ls(dec_clock s))written second ->
authorization_tables s written second ->evaluate(body,set_locals ls(dec_clock s))=(r,t) ->finish_or_error r ->
authorization_tables t written second.
Proof.
intros Ms Base Order Leaf Enter (Setters & Codes & Witness) Pair Run Good.
pose proof(entry_body _ _ _ _ _ _ (proj1 Ms)Enter)as Id.
set(e:=set_locals ls(dec_clock s))in *;assert(Me:mapped e)by exact Ms.
pose proof(pair_same_data s e written second Order eq_refl eq_refl eq_refl Pair)as Pe.
unfold terminal_query in Leaf;repeat rewrite Bool.orb_true_iff in Leaf;destruct Leaf as[[Reader|Empty]|Special].
- destruct Enter as(vs & _ & Look & _);rewrite(proj1 Ms)in Look.
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _).
exact(pair_same_data e t written second Order(arithmetic_reader_sound 8 f Reader _ _ _ _ Look e t r (proj1 Me) Run)D B Pe).
- apply bool_decide_spec in Empty;subst f;rewrite acct_empty_query_body in Id;subst body.
exact(query_empty_pair e t written second r Me Order Pe Run Good).
- unfold query_boundary in Special;repeat rewrite Bool.orb_true_iff in Special;destruct Special as[[Setter|Code]|Ws].
+ apply bool_decide_spec in Setter;subst f;rewrite htab_set_query_body in Id;subst body.
exact(query_setter_pair s t args _ ls rt r written second Ms Order Pair Enter (Setters e (reached_root _ _)) Run Good).
+ apply bool_decide_spec in Code;subst f;rewrite get_code_query_body in Id;subst body.
exact(query_get_code_pair e t written second r Me Order Pe(fun hp a d=>Codes e hp a d(reached_root _ _))Run Good).
+ apply bool_decide_spec in Ws;subst f;rewrite ws_get_account_optional_query_body in Id;subst body.
pose proof Pe as(hp & a & d & H & A & Cap & Gr);
pose proof(proj1(proj1(proj1 Gr _ (or_introl eq_refl))))as BaseW;change(sourceBase<=w2n written)in BaseW;
pose proof(authorization_tables_floor e written second hp Pe H)as Floor;
assert(Res:heap_resumes r)by(clear -Good;destruct r as[[| | | |v|tag err|event]|];cbn in *;tauto);
destruct(witness_heap_frontier e t hp r(proj1 Me)Base H ltac:(lia) A Cap Run Res)as(top & Pt & Al & Size);
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Bt & _);
exact(authorization_tables_frame e t written second hp top Pe H Pt Al Size Dom Bt
(fun cell Low High=>Witness e t hp cell r (reached_root _ _) Pe H Low High Run Good)Order).
Qed.
Definition query_sound {F} root(en:state 64 F)written second(allow:funname->bool):=
forall f site args s body ls rt r t,allow f=true ->reached root en site s ->calls_here site f args ->
Qz81.entry_call s f args body ls rt ->query_layouts body(set_locals ls(dec_clock s))written second ->authorization_tables s written second ->
evaluate(body,set_locals ls(dec_clock s))=(r,t) ->finish_or_error r ->authorization_tables t written second.

Lemma query_control {F} root(en:state 64 F)written second (allow:funname->bool):
mapped en ->w2n written<=w2n second ->query_sound root en written second allow ->
forall f site args s body ls rt r t,invariant_check pure_statement allow body=true ->
reached root en site s ->calls_here site f args ->Qz81.entry_call s f args body ls rt ->
query_layouts body(set_locals ls(dec_clock s))written second ->authorization_tables s written second ->
evaluate(body,set_locals ls(dec_clock s))=(r,t) ->finish_or_error r ->authorization_tables t written second.
Proof.
intros M Order IH f site args s body ls rt r t Desc At Here Enter Layout Pair Run Good.
pose proof(path_mapped _ _ _ _ M At)as Ms.
set(e:=set_locals ls(dec_clock s))in *;assert(Me:mapped e)by exact Ms.
pose proof(call_lift _ _ _ _ _ _ _ _ _ At Here Enter _ _ (reached_root _ _))as Full.
pose proof(pair_same_data s e written second Order eq_refl eq_refl eq_refl Pair)as Pe.
destruct Layout as(Setters & Codes & Witness).
refine(mapped_lexical_check _ e (fun x=>authorization_tables x written second) pure_statement allow Me
(fun x y _=>pair_same_data x y written second Order) _ _ Desc r t Pe Run _).
+ intros q Leaf x o z Lex Live Ev Flow;destruct(evaluate_invariants _ _ _ _ Ev)as(D & _ & B & _).
exact(pair_same_data x z written second Order (arithmetic_read_only_sound no_reads no_reads_sound q Leaf x z o
(lreach_code _ _ _ _ (proj1 Me) Lex) Ev) D B Live).
+ intros q g xs Allow Call x b loc sh o z Lex Live Ent Ev Flow.
refine(IH g q xs x b loc sh o z Allow(reached_trans _ _ _ _ _ _ Full(lreach_reached _ _ _ _ Lex))Call Ent _ Live Ev Flow).
pose proof(call_lift _ _ _ _ _ _ _ _ _ (lreach_reached _ _ _ _ Lex) Call Ent _ _ (reached_root _ _)) as Child.
split;[intros v V;exact(Setters _ (reached_trans _ _ _ _ _ _ Child V))|split].
* intros v h a d V;exact(Codes _ h a d(reached_trans _ _ _ _ _ _ Child V)).
* intros v y h cell out V;exact(Witness _ y h cell out(reached_trans _ _ _ _ _ _ Child V)).
+ destruct r;[exact Good|contradiction].
Qed.

Lemma next_query d f:query_check(S d)f=true ->terminal_query f=true \/invariant_check pure_statement(query_check d)(bodyof f)=true.
Proof. exact(proj1(Bool.orb_true_iff _ _)). Qed.
Theorem checked_query_pair {F} root(en:state 64 F)written second depth:
mapped en ->base_addr en=n2w sourceBase ->w2n written<=w2n second ->
query_sound root en written second (query_check depth).
Proof.
intros M Base Order.
assert(Leaves:query_sound root en written second terminal_query).
{ intros f site args s body ls rt r t Ch At Here Enter Layout Pair Run Good.
exact(query_leaf_pair s t f args body ls rt r written second (path_mapped _ _ _ _ M At)
(eq_trans(path_base_address _ _ _ _ At)Base) Order Ch Enter Layout Pair Run Good). }
induction depth as[|depth IH];intros f site args s body ls rt r t Ch At Here Enter Layout Pair Run Good.
- exact(Leaves _ _ _ _ _ _ _ _ _ Ch At Here Enter Layout Pair Run Good).
- destruct(next_query depth f Ch)as[Leaf|Desc].
+ exact(Leaves _ _ _ _ _ _ _ _ _ Leaf At Here Enter Layout Pair Run Good).
+ pose proof(entry_body _ _ _ _ _ _ (path_code _ _ (proj1 M) _ _ At)Enter)as Id.
rewrite <-Id in Desc;exact(query_control root en written second (query_check depth) M Order IH f site args s body ls rt r t Desc At Here Enter Layout Pair Run Good).
Qed.
End Qz1e5a.

Module Qz1e5b.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz1d4b Qz1d1a Qz1d4c Qz1d4d Qz1d19 Qzab0 Qz6a4 Qz1d4e Qz1d4f Qz1d1c Qz4f5 Qz159 Qz4f Qz1270 Qz101e Qz1e Qze3 Qze1 Qz81 Qz31e Qz1010 Qz1bd1 Qz1011 Qz1 Qz318 Qz44a Qz1218 Qz1bcd Qz1bcc Qz19cc Qz18 Qz5 Qz3 Qz2ac Qz450 Qz23.
Open Scope N_scope.
Local Opaque evaluate.


Import extra.
Import Qz8f Qz1d50 Qz1d53 Qz1d1d Qz1d52.
Import Qzc14 Qz1d54 Qz1d69 Qz19d2 Qzc09 Qzc08 Qz670 Qz675 Qzc06.

Import Qz1d6b Qz1d6c Qz1d6d Qz1d6f Qz1d70 Qz56 Qz616 Qz60c Qz1483 Qz55 Qz54 Qz477 Qze50 Qz2ef.
Import Qz17b Qz1d71 Qzaaf Qzaa2 Qzcf7 Qz17c Qz3e4 Qz5ad Qz4a Qz2c8 Qz86f Qz1715.
Import Qz1d72 Qz19a9 Qzebc Qz16b8 Qzd4 Qzd5b.
Import Qz624 Qz625 Qz1dbb Qz1d73 Qz1d90 Qz1d91 Qz1d92 Qz1d98.
Import Qz1e4b Qz1e4a Qz1e5a Qz1dbd Qz1dbc Qz1d1e Qze7f Qz3de Qzcfc Qzbcc Qz63 Qz3ac Qz333 Qz1e49.
Definition registered_query_body {F} b(e:state 64 F)written second:=
(forall v,reached b e(function_body guestFn_htab_set)v ->query_setter_registration v written second) /\
(forall v hp a d,reached b e(function_body guestFn_get_code)v ->heap_ptr_at v hp ->
instance_group v hp (below_owns prefix_base written)[auth_row written a;auth_row second d] ->code_peer_catalog v written second a d).

Theorem query_gate_layout {F}(start parent gate e:state 64 F)written second f b:
mapped start ->base_addr start=n2w sourceBase ->reached Qz1e.entry_call start deleg_body parent ->
(forall k,List.In k root_constants ->global_word start k) ->
(forall v,reached deleg_body parent decode_call v ->guest_arenas v) ->
lreach deleg_body parent after_set_for gate ->has_word gate(strlit "written")written ->
reached after_set_for gate b e ->account_query f=true ->b=bodyof f ->
registered_query_body b e written second ->query_layouts b e written second.
Proof.
intros M Base Root Constants Arena Prefix W Path Q Id (Sets & Codes).
pose proof(lreach_reached _ _ _ _ Prefix)as Begin.
pose proof(reached_trans _ _ _ _ _ _ Begin Path)as Child.
pose proof(reached_trans _ _ _ _ _ _ Root Child)as Source.
split;[|split;[exact Codes|]].
- intros v Visit;apply(registered_query_setter f e v written second Q (path_code _ _ (proj1 M) _ _ Source));
[rewrite <-Id;exact Visit|exact(Sets _ Visit)].
- intros v z hp cell out Visit Pv H Low High E Flow.
pose proof(reached_trans _ _ _ _ _ _ Path Visit)as ToV.
assert(Floor:pointer_property(above_floor(w2n cell+8))v).
{ destruct Pv as(h & a & d & P & _ & Cap & _);unfold heap_ptr_at in H,P;rewrite H in P;injection P as <-;exists hp;auto. }
refine(initialized_witness_word start parent gate v z written cell out M Base Root Prefix W ToV Low Floor _ E Flow).
exact(witness_decoder_from_arenas start v cell M Base Constants (reached_trans _ _ _ _ _ _ Source Visit) Floor
(fun x V=>Arena _ (reached_trans _ _ _ _ _ _ Child (reached_trans _ _ _ _ _ _ Visit V)))).
Qed.
End Qz1e5b.

Module Qz1e5c.
Import Qz8b8.
Import Qz957.
Import Qz5d5 Qzaff Qz4a Qzb00 Qzaea.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz81 Qze1 Qze0 Qz5bf Qz17c Qz3ad Qz5c0 Qz317 Qz600 Qz5fa Qz5ff Qz382 Qz3b3 Qz1 Qz3ab Qz333 Qz3ac ProtectedGlobal Qz6ac Qz628 Qz318.
Open Scope N_scope.

Import Parameters.
Import Qz6ad Qz876 Qz877 Qz32b Qz330 Qz88f Qz8f Qz173 Qz7 Qz55 Qz8c Qz18.
Import Qze3 Qz4ff Qz32a Qz890 Qz8b9 Qz8d0 Qz4a6 Qz4a5 Qz4f9 Qz3b8 Qz1e Qzf7 Qz159 Qz4f Qz31e Qz2db.
Import SourceSemantics.
Import Qz2ac Qz23 Qz453 Qz8d4 Qz6aa Qz6a4 Qz6a6 Qz6a5 Qz184 Qz64a Qz4a Qz44a Qz1e Qz874.
Import Qz8cb Qz8dd Qz676.
Local Opaque guestAst guest_table.
Import Qz8de.
Import lemmas.
Import Qz450 Qzd4 Qz1 Qz67 Qz8c Qz4a Qz8ec Qz8eb.
Import Qz8f3 Qz8ea Qz32a Qz876 Qz8e6 Qz32b Qz7c5 Qz8f4 Qz362 Qz883 Qz44a Qz2ac Qz173 Qze6 Qz55.
Import Qz8fd Qz8fe Qz8ff Qz8f6.
Import Qzae4 Qzae5.
Import Qzb01 Qzae6.
Import Qzb02 Qzb03 Qzb1d Qzb5f Qzb9c Qzb1e Qzb5c Qzb5b Qz82c Qz908 Qz44f.
Import Qzb9d Qzba0.
Import Qz31b Qzc4a Qzc53 Qzc54.
Import Qzc55 Qzc7f Qzc80 Qzc75 Qz1c6.
Import Qzc81 Qzc87 Qzc85 Qzc88 Qz624 Qz8f.
Import Qzcab Qzcac Qzc77 Qzc63 Qzc60 Qzfc Qz2e9 Qz4fa Qz4ff Qzc49 Qz63 Qz17c.
Import Qzcad Qz1c2 Qz8f5.
Import Qzcb0 Qzcaf Qz1c3 Qzcb3 Qzcb8.
Import Qzcb9 Qzd1f Qzd20 Qzd21 Qzd22 Qzd23.
Import Qzd45 Qzd43 Qzd41 Qzd46.
Import Qzd57 Qzd58 Qzcc1 Qzcc3 Qzcc2 Qz54.
Import Qz8f2 Qzc0b.
Import Qzd59 Qzc0c Qzc08 Qzcca Qzcb7 Qzd5a Qzd4f Qzd52.
Import Qzc09 Qz8c5 Qzd5b Qz5ad.
Import Qzc06 Qz663 Qzc07 Qz662 Qz670.
Import alignment.
Import Qzd5e Qzd5d Qzd5f Qz8c3.
Import Qzd60 Qzd64 Qzd6f Qz6a8.
Import Qzd71.
Import Qzdda Qz455 Qz31e Qz319 Qz2f2 Qz197 Qzc54 Qzcee Qzd14 Qz8e9 Qz8d7 Qzd13.
Import alignment.
Import Qzddb.
Import Qz1156 Qz114e Qz111f Qz1136 Qz114b Qz114a Qz8b7.
Import Qz1180 Qzdcd Qzd52.
Theorem catalog_directory_journal_frame {F}(s t:state 64 F)hp top directory segments records zones floor log:
mapped s ->catalog_directory s hp directory segments records zones ->
catalog_address_floor directory records zones floor ->w2n log+journal_bytes<=floor ->
heap_ptr_at t top ->w2n hp<=w2n top ->memaddrs t=memaddrs s ->be t=be s ->
FLOOKUP(globals t)(strlit "bal_accounts")=FLOOKUP(globals s)(strlit "bal_accounts") ->
journal_older_frame s t hp log ->catalog_directory t top directory segments records zones.
Proof.
intros M Dir Floor Journal Ptr Grow Dom Byte Key Frame.
refine(catalog_directory_piece_frame s t hp top directory segments segments records zones Dir M Dom Byte Ptr Grow (or_introl eq_refl) Key _).
pose proof Dir as(_ & _ & _ & _ & _ & Cat).
intros b len Piece a Cell.
pose proof(catalog_read_piece_floor s hp directory segments records zones floor Cat Floor b len Piece)as Above.
pose proof(directory_piece_bounds s hp directory segments records zones Dir b len Piece)as(_ & _ & End).
unfold contained_word in Cell;apply Frame;lia.
Qed.
End Qz1e5c.

Module Qz1e5d.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qz1de1 Qzd6a Qz158 Qzd64 Qz8c5 Qz6a5 Qz6a6 Qzd60 Qz184 Qzc08 Qzc09 Qzddd Qz159 Qz4a Qz6a8 Qzd4 Qz1 Qz54.
Open Scope N_scope.
Definition storage_before {F}(s:state 64 F)(tx fence:word64):=exists tab,
FLOOKUP(globals s)(strlit "ts")=Some(ValWord tx) /\leaf_table_slot s tx 32 tab /\root_known_empty s tab /\
w2n tx+72<=w2n tab /\w2n tab+88<=w2n fence.
Lemma storage_before_empty {F}(s:state 64 F)tx fence:storage_before s tx fence ->empty_transaction_storage s.
Proof. intros(tab & T & Slot & R & _);exists tx,tab;auto. Qed.

Theorem carried_storage_before {F}(s t:state 64 F)tx fence:
storage_before s tx fence ->memaddrs t=memaddrs s ->
FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts") ->
(forall a,w2n tx<=w2n a ->w2n a+8<=w2n fence ->memory t a=memory s a) ->storage_before t tx fence.
Proof.
intros(tab & Ts & (Dom & Field) & Root & Below & End) D G Keep.
exists tab;split;[now rewrite G|split;[split;[now rewrite D|]|split;[|auto]]].
- unfold gas_cell in *;rewrite Keep;[exact Field|rewrite frame_slot_offset by(pose proof(w2n_lt fence);lia);lia..].
- unfold root_known_empty,gas_cell in *;rewrite Keep;[exact Root|rewrite frame_slot_offset by(pose proof(w2n_lt fence);lia);lia..].
Qed.

Theorem warmed_empty_storage {F}(s t:state 64 F)bs pl rows n bo arr tx log builder fence tab:
active_block_transaction_tables s bs pl rows n bo arr tx log builder ->heap_ptr_at s fence ->
w2n tx+72<=w2n tab ->storage_root_cells tx tab s ->memaddrs t=memaddrs s ->
FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts") ->
(forall a,w2n tx<=w2n a ->w2n a+8<=w2n fence ->memory t a=memory s a) ->storage_before t tx fence.
Proof.
intros(h & os & fs & Hp & _ & _ & _ & _ & _ & Ts & _ & Tx & _ & Gr & _) H Low (Slot & Root) D G K.
pose proof(eq_trans(eq_sym Hp)H)as E;injection E as <-.
set(spec:=Build_record_table 32 20 24 8).
assert(Member:List.In spec tx_rows)by(unfold tx_rows,spec;cbn[List.In];tauto).
destruct(row_binding_member s tx _ fs spec Tx Member)as(xs & q & ys & Eq & (Dom & Field) & _).
change(gas_cell s tx 32=Word(table_address q))in Field;rewrite Slot in Field;injection Field as Addr.
assert(In:List.In q(os++fs))by(apply in_or_app;right;rewrite Eq;apply in_elt).
pose proof(instance_span s h q(table_address q)88(proj1(proj1 Gr q In))ltac:(left;auto))as(_ & Bound).
apply(carried_storage_before s t tx h);[|exact D|exact G|exact K].
exists tab;split;[exact Ts|split;[split;[exact Dom|exact Slot]|split;[exact Root|split;[exact Low|]]]].
now rewrite Addr.
Qed.
End Qz1e5d.

Module Qz1e5e.
Import Base.
Import words.
Import panSem.
Import Qz19d1 Qz17c9 Qzed2 Qzc08 Qz8c5 Qzc0c Qzc06 Qz6a5 Qz1 Qzd4 Qz184 Qzd60 Qz54 Qz159 Qzc09 Qz670 Qz10e4.
Open Scope N_scope.

Definition modified_account_spec:=Build_record_table 16 20 24 32.
Definition creation_account_row {F}(s:state 64 F)tx fence:=
exists row,gas_cell s tx 16=Word(table_address row) /\instance_ready s fence row.

Lemma warmed_creation_account_row {F}(s:state 64 F)bs tx fence:
cold_message_rows s bs tx fence ->creation_account_row s tx fence.
Proof.
intros(os & fs & _ & Tx & Ready).
assert(In:List.In modified_account_spec tx_rows)by(unfold modified_account_spec,tx_rows;cbn[List.In];tauto).
destruct(row_binding_member s tx _ fs _ Tx In)as(pre & row & post & E & (_ & Field) & _).
exists row;split;[exact Field|apply Ready,in_or_app;right;rewrite E;apply in_elt].
Qed.

Lemma creation_account_row_frame {F}(s t:state 64 F)tx fence:
creation_account_row s tx fence ->memaddrs t=memaddrs s ->be t=be s ->
gas_cell t tx 16=gas_cell s tx 16 ->
(forall row,gas_cell s tx 16=Word(table_address row) ->instance_ready s fence row ->
forall b len a,instance_segments row b len ->contained_word b len a ->memory t a=memory s a) ->
creation_account_row t tx fence.
Proof.
intros(row & Field & Ready) D B Slot Keep;exists row;split;[now rewrite Slot|].
pose proof(Keep row Field Ready)as Cells;destruct Ready as(L & W & Wide & Live).
split;[exact L|split;[exact W|split;[exact Wide|]]].
exact(table_contents_frame s t fence fence _ _ _ (table_lanes row) _ Live (N.le_refl _) W eq_refl D B Cells).
Qed.

Lemma creation_account_destination {F}(s:state 64 F)tx fence dst:
creation_account_row s tx fence ->gas_cell s tx 16=Word dst ->
(forall hp,heap_ptr_at s hp ->w2n fence<=w2n hp) ->
strong_transaction_target s modified_account_spec dst.
Proof.
intros(row & Field & Ready) Slot Floor;right;intros hp item Ptr Addr Reusable.
assert(E:item=row).
{ apply(reusable_address_unique s hp fence item row Reusable);[apply fresh_instance_is_reusable;exact Ready|congruence]. }
subst item;destruct Ready as(L & W & Wide & Live);split;[exact L|split;[exact W|split;[exact Wide|]]].
apply(table_contents_frame s s fence hp _ _ _ (table_lanes row) _ Live (Floor hp Ptr) W eq_refl eq_refl eq_refl).
intros;reflexivity.
Qed.
End Qz1e5e.

Module Qz1e5f.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz1789 Qz16af Qz177c Qz15b8 Qzf0d Qz18 Qz1e Qze3 Qz54 Qz2ac Qz5 Qz3 Qze1 Qz81 Qz11e5 Qz1c3 Qz8f2 Qzce7 Qz10bc Qz64f Qz629 Qzd51 Qz6fe Qz8c Qzdf7 Qz23.
Open Scope N_scope.
Local Abbreviation body := (function_body guestFn_get_code).
Import Qz184 Qzdf6 Qz8b7 Qzd65 Qze97 Qze99 Qz1083 Qz874 Qz873 Qz178a Qzefe Qz670 Qzc08 Qz8c5 Qzc0c Qzc09 Qzed2 Qz159 Qzd4 Qzc06 Qz4a Qz6a5 Qz1 Qzd62 Qze9f Qzd60 Qz6a4 Qz378.
Import lemmas.
Import Qz1395 Qze99 Qzefe Qzd5f Qz6aa Qz143c Qz102c Qzd5d.

Import Qz1787 Qz1e5d Qz158 Qz1844.
Import pan_commonProps.
Theorem creation_set_keeps_peer {F}(s t:state 64 F)bs tx msg fence first owns
(in_block:bool) row dst key value ret peer j kept prior:
runtime_tables_owning s bs tx msg fence first owns ->
List.In row(if in_block then block_rows++[account_index_table] else tx_rows) ->
List.nth_error tx_rows j=Some peer ->(if in_block then True else row<>peer) ->
gas_cell s (if in_block then bs else tx)(record_offset row)=Word dst ->
gas_cell s tx(record_offset peer)=Word(table_address kept) ->reusable_instance_ready s prior kept ->
mapped s ->has_word s(strlit "t")dst ->has_word s(strlit "key")key ->has_word s(strlit "value")value ->
evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
forall b len a,instance_segments kept b len ->contained_word b len a ->memory t a=memory s a.
Proof.
intros(hp & old & fresh & warm & Ptr & A & Max & BL & TL & MF & Fst & Limit & Bs & Ts & Block & Tx & Warm & Gr & ND & Bounds)
Member Index Different Slot Field Kept M T K V Run.
destruct(row_binding_member s tx _ fresh peer Tx (List.nth_error_In _ _ Index))as(xs & q & ys & Eq & (_ & Sl) & _ & Str).
assert(Iq:List.In q((old++fresh)++warm))by(apply in_or_app;left;apply in_or_app;right;rewrite Eq;apply in_elt).
assert(Same:q=kept).
{ apply(reusable_address_unique s hp prior q kept (proj1(proj1 Gr q Iq))Kept);congruence. }
subst kept.
assert(Selected:exists target,List.In target((old++fresh)++warm) /\table_address target=dst /\table_stride target=record_stride row).
{ destruct in_block.
- destruct(row_binding_member s bs _ old row Block Member)as(pre & target & post & Eq0 & (_ & Cell) & _ & Size).
rewrite Slot in Cell;injection Cell as E;exists target;split;[apply in_or_app;left;apply in_or_app;left;rewrite Eq0;apply in_elt|auto].
- destruct(row_binding_member s tx _ fresh row Tx Member)as(pre & target & post & Eq0 & (_ & Cell) & _ & Size).
rewrite Slot in Cell;injection Cell as E;exists target;split;[apply in_or_app;left;apply in_or_app;right;rewrite Eq0;apply in_elt|auto]. }
assert(Distinct:dst<>table_address q).
{ rewrite map_app in ND;apply NoDup_app_remove_r in ND.
destruct in_block.
- destruct(row_binding_member s bs _ old row Block Member)as(pre & target & post & Old & (_ & Cell) & _).
rewrite Slot in Cell;injection Cell as ->;rewrite Old,<-app_assoc,map_app in ND;cbn[map]in ND.
intro Same;apply(List.NoDup_remove_2 (map table_address pre)(map table_address(post++fresh))(table_address target)ND).
rewrite <-map_app,Same;apply in_map;apply in_or_app;right;apply in_or_app;right;rewrite Eq;apply in_elt.
- destruct(List.In_nth_error _ _ Member)as(i & I).

destruct(bound_row_nth _ _ _ i row Tx I)as(u & U & (_ & Su) & _).
destruct(bound_row_nth _ _ _ j peer Tx Index)as(v & Vv & (_ & Sv) & _).
rewrite Slot in Su;rewrite Field in Sv;injection Su as ->;injection Sv as ->.
rewrite map_app in ND;apply NoDup_app_remove_l in ND;intro Same.
assert(E:i=j).
{ apply(proj1(List.NoDup_nth_error _)ND i j).
- apply List.nth_error_Some;rewrite List.nth_error_map,U;discriminate.
- rewrite !List.nth_error_map,U,Vv;cbn;congruence. }
subst i;rewrite Index in I;injection I as <-;apply Different;reflexivity. }
destruct Selected as(target & It & <- & Size).
pose proof(proj1(proj1 Gr target It))as Rt;pose proof(proj1(proj1 Gr q Iq))as Rq.

intros b len a Seg Cell.
destruct Rq as(Base & Width & Wide & Contents).
destruct(reusable_table_contents_segments s hp _ _ _ _ Contents Base Wide _ _ Seg)as(L & Len & Hi).
exact(reusable_set_segment s t hp target key value ret Rt Ptr Max M T K V Run b len a L Len Hi
(proj1(apart_as_segments _ _)(proj2 Gr target q It Iq Distinct) _ _ Seg) Cell).
Qed.

Import Qz1e5e Qz10e4 Qz1390.
Theorem creation_set_keeps_account {F}(s t:state 64 F)bs tx msg fence first owns
(in_block:bool) row dst key value ret:
runtime_tables_owning s bs tx msg fence first owns ->
List.In row(if in_block then block_rows++[account_index_table] else tx_rows) ->
(if in_block then True else row<>modified_account_spec) ->
gas_cell s (if in_block then bs else tx)(record_offset row)=Word dst ->
mapped s ->has_word s(strlit "t")dst ->has_word s(strlit "key")key ->has_word s(strlit "value")value ->
evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
creation_account_row s tx fence ->gas_cell t tx 16=gas_cell s tx 16 ->
creation_account_row t tx fence.
Proof.
intros R Member Diff Slot M T K V Run Seed Field.
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _).
apply(creation_account_row_frame s t tx fence Seed D B Field);intros item Cell Ready.
exact(creation_set_keeps_peer s t bs tx msg fence first owns in_block row dst key value ret
modified_account_spec 1%nat item fence R Member eq_refl Diff Slot Cell
(fresh_instance_is_reusable s fence item Ready) M T K V Run).
Qed.

Theorem carried_creation_account {F}(s t:state 64 F)bs tx msg fence first owns:
runtime_tables_owning s bs tx msg fence first owns ->
owns(n2w 88)(w2n bs+80-88) ->creation_account_row s tx fence ->
memaddrs t=memaddrs s ->be t=be s ->
(forall a,w2n bs<=w2n a ->w2n a+8<=w2n fence ->memory t a=memory s a) ->
creation_account_row t tx fence.
Proof.
intros(h & os & fs & ws & Hp & _ & _ & Bt & Tf & _ & _ & _ & _ & _ & _ & Tx & _ & Gr & _) Own Seed D B Keep.
apply(creation_account_row_frame s t tx fence Seed D B).
- unfold gas_cell;apply Keep;rewrite frame_slot_offset by(pose proof(w2n_lt fence);lia);lia.
- intros r Cell Ready b len a Seg [Lo Hi].
assert(Member:List.In modified_account_spec tx_rows)by(unfold modified_account_spec,tx_rows;cbn[List.In];tauto).
destruct(row_binding_member s tx _ fs _ Tx Member)as(xs & q & ys & Eq & (_ & Field) & _).
assert(Iq:List.In q((os++fs)++ws))by(apply in_or_app;left;apply in_or_app;right;rewrite Eq;apply in_elt).
destruct(proj1 Gr q Iq)as(Rq & Apart).
assert(Same:q=r).
{ apply(reusable_address_unique s h fence q r Rq (fresh_instance_is_reusable s fence r Ready)).
change(gas_cell s tx 16=Word(table_address q))in Field;congruence. }
subst q;pose proof(Apart _ _ _ _ Own Seg)as Separation.
destruct(instance_span s fence r b len Ready Seg)as(L & H).
unfold segment_apart in Separation;change(w2n(n2w 88:word 64))with 88 in Separation.
pose proof(proj1 Ready);apply Keep;unfold sourceBase in *;lia.
Qed.
End Qz1e5f.

Module Qz1e60.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz1789 Qz16af Qz177c Qz15b8 Qzf0d Qz18 Qz1e Qze3 Qz54 Qz2ac Qz5 Qz3 Qze1 Qz81 Qz11e5 Qz1c3 Qz8f2 Qzce7 Qz10bc Qz64f Qz629 Qzd51 Qz6fe Qz8c Qzdf7 Qz23.
Open Scope N_scope.
Local Abbreviation body := (function_body guestFn_get_code).
Import Qz184 Qzdf6 Qz8b7 Qzd65 Qze97 Qze99 Qz1083 Qz874 Qz873 Qz178a Qzefe Qz670 Qzc08 Qz8c5 Qzc0c Qzc09 Qzed2 Qz159 Qzd4 Qzc06 Qz4a Qz6a5 Qz1 Qzd62 Qze9f Qzd60 Qz6a4 Qz378.
Import lemmas.
Import Qz1395 Qze99 Qzefe Qzd5f Qz6aa Qz143c Qz102c Qzd5d.

Import Qz1787 Qz1e5d Qz158 Qz1844.
Import pan_commonProps.
Import Qz1e5e Qz1e5f Qz19d1 Qzd66 Qzddd.
Definition creation_cold_rows {F}(s:state 64 F)tx fence:=
storage_before s tx fence /\creation_account_row s tx fence.

Lemma creation_cold_older {F}(s t:state 64 F)bs tx msg fence first owns:
runtime_tables_owning s bs tx msg fence first owns ->owns(n2w 88)(w2n bs+80-88) ->
creation_cold_rows s tx fence ->memaddrs t=memaddrs s ->be t=be s ->
FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts") ->
(forall a,w2n bs<=w2n a ->w2n a+8<=w2n fence ->memory t a=memory s a) ->
creation_cold_rows t tx fence.
Proof.
intros R Own (S & A) D B G Keep;split.
- pose proof R as(h & os & fs & ws & _ & _ & _ & H & _).
apply(carried_storage_before s t tx fence S D G);intros;apply Keep;lia.
- exact(carried_creation_account s t bs tx msg fence first owns R Own A D B Keep).
Qed.

Lemma creation_cold_at_route {F}(site route:state 64 F)ls tx msg bs fence first packet stop owns:
storage_before site tx fence ->cold_message_rows site bs tx fence ->
message_tables_owning site bs tx msg fence first owns ->owns(n2w 88)(w2n bs+80-88) ->
table_heap_frame (set_locals ls(dec_clock site))route packet stop ->w2n msg+176<=w2n packet ->
creation_cold_rows route tx fence.
Proof.
intros S Cold Own Prefix Frame Room;pose proof Own as(h & os & fs & ws & _ & _ & _ & _ & _ & MF & _).
destruct Frame as[H T A Span BG TG Dom Byte Keep].
refine(creation_cold_older site route bs tx msg fence first owns
(seed_owned_runtime_tables site bs tx msg fence first owns Own) Prefix
(conj S(warmed_creation_account_row site bs tx fence Cold)) Dom Byte TG _).
intros a L Bound;apply Keep;lia.
Qed.

Lemma creation_cold_heap {F}(s t:state 64 F)bs tx msg fence first owns h top:
runtime_tables_owning s bs tx msg fence first owns ->creation_cold_rows s tx fence ->
table_heap_frame s t h top ->creation_cold_rows t tx fence.
Proof.
intros(h0 & os & fs & ws & Ptr & _ & _ & _ & TxFit & MF & FF & FH & _) (Storage & Account)
[H T A Span BG TG Dom Byte Keep].
unfold heap_ptr_at in Ptr,H;rewrite H in Ptr;injection Ptr as <-.
split.
- apply(carried_storage_before s t tx fence Storage Dom TG);intros;apply Keep;lia.
- apply(creation_account_row_frame s t tx fence Account Dom Byte).
+ unfold gas_cell;apply Keep;rewrite frame_slot_offset by(pose proof(w2n_lt h);lia);lia.
+ intros row Field Ready b len a Seg [Lo Hi];apply Keep;destruct(instance_span s fence row b len Ready Seg);lia.
Qed.
End Qz1e60.

Module Qz1e61.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1e14 Qz8d7 Qz1d35 Qz1c6c Qz60c Qz479 Qz4f5 Qz56 Qz55 Qz54 Qze3 Qz81 Qz31e Qz8b8 Qz477 Qz473 Qz616 Qz18 Qz1e Qze1 Qz2ac Qzddd Qz159 Qz15bf Qzf0d Qz107e Qz1 Qz5 Qz3 Qz67 Qz4f Qz1d47 Qz1d45 Qz709 Qz1d34 Qz123e Qz173 Qz2b5 Qz17c ProtectedGlobal Qz48f Qz150a.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Local Abbreviation deploy:=(function_body guestFn_account_deployable).
Definition deployable_leaf f:=bool_decide(f=strlit "htab_set") || bool_decide(f=strlit "ws_storage_root_of") || bool_decide(f=strlit "acct_empty").
Example deployable_body_checked:invariant_check pure_statement (phrase_tree_check account_witness_site deployable_leaf 7) deploy=true.
Proof. vm_compute;reflexivity. Qed.

Section Registration.
Context {F:Type}(entry:state 64 F)(lower:N)(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(msg fence first packet:word 64)(bytes:N)(owns:word 64->N->Prop)(watch:word 64->Prop).
Local Abbreviation registered s:=(registered_heap s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes).
Hypotheses (Room:w2n msg+176<=w2n packet)(Owned:owns packet bytes)(Before:forall a,watch a ->w2n a+8<=w2n packet).

Definition read_setters_at (root:prog 64):=forall site f args x body ls rt r z,
f=strlit "htab_set" ->
reached root entry site x ->calls_here site f args ->Qz81.entry_call x f args body ls rt ->
let call:=set_locals ls(dec_clock x)in evaluate(body,call)=(r,z) ->finish_or_error r ->
lower<=clock z ->registered call ->registered z /\forall a,watch a ->memory z a=memory call a.

Definition read_updates_at (root:prog 64):=read_setters_at root /\
(forall body x z v,(body=after_block_read \/body=function_body guestFn_ws_storage_root_of) ->
reached root entry body x ->evaluate(body,x)=(Some(panSem.Return v),z) ->
lower<=clock z ->registered x ->registered z /\forall a,watch a ->memory z a=memory x a).



Definition deployable_setters:=read_setters_at deploy.
Definition deployable_updates:=read_updates_at deploy.
Theorem read_observed_at_allocations (root:prog 64)
(Checked:invariant_check pure_statement (phrase_tree_check account_witness_site deployable_leaf 7) root=true)
(Q:state 64 F->Prop) t rv:
(forall s z h top,registered s ->table_heap_frame s z h top ->
(memory z=memory s \/(reached root entry (function_body guestFn_acct_empty)s /\
exists v,evaluate(function_body guestFn_acct_empty,s)=(Some(panSem.Return v),z))) ->Q s ->Q z) ->
(forall site f args x body ls rt r z,f=strlit "htab_set" ->
reached root entry site x ->calls_here site f args ->Qz81.entry_call x f args body ls rt ->
let call:=set_locals ls(dec_clock x)in evaluate(body,call)=(r,z) ->finish_or_error r ->
lower<=clock z ->registered call ->Q call ->Q z) ->
(forall body x z v,(body=after_block_read \/body=function_body guestFn_ws_storage_root_of) ->
reached root entry body x ->evaluate(body,x)=(Some(panSem.Return v),z) ->
lower<=clock z ->registered x ->Q x ->Q z) ->
mapped entry ->evaluate(root,entry)=(Some(panSem.Return rv),t) ->
lower<=clock t ->read_updates_at root ->registered entry ->Q entry ->
Q t /\registered t /\forall a,watch a ->memory t a=memory entry a.
Proof.
intros FrameQ SetterQ WitnessQ M Run Time (Updates & Witness) Init InitialQ.
set(P:=fun s:state 64 F=>Q s /\registered s /\forall a,watch a ->memory s a=memory entry a).
assert(Same:forall s z,mapped s ->memory_globals z=memory_globals s ->memaddrs z=memaddrs s ->be z=be s ->P s ->P z).
{ intros s z Ms Eq Dom Byte (Observe & (Gr & Cat) & W).
pose proof(f_equal fst Eq:memory z=memory s)as Mem;pose proof(f_equal snd Eq:globals z=globals s)as Gl.
pose proof Gr as(h & old & fresh & warm & Ptr & Align & High & _).
assert(Fr:table_heap_frame s z h h).
{ constructor;[exact Ptr|unfold heap_ptr_at;now rewrite Gl|exact Align|exact(conj(N.le_refl _)High)|now rewrite Gl|now rewrite Gl|exact Dom|exact Byte|intros a Bound;now rewrite Mem]. }
split;[exact(FrameQ s z h h (conj Gr Cat) Fr (or_introl Mem) Observe)|].
split;[refine(registered_table_heap_frame s z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h h Ms (conj Gr Cat) Owned Room Fr _ _);now rewrite Gl|
intros a A;rewrite Mem;exact(W a A)]. }
assert(Leaves:forall site f args x body ls rt r z,deployable_leaf f=true ->reached root entry site x ->calls_here site f args ->
Qz81.entry_call x f args body ls rt ->let call:=set_locals ls(dec_clock x)in
evaluate(body,call)=(r,z) ->finish_or_error r ->lower<=clock z ->P call ->P z).
{ intros site f args x body ls rt r z Leaf At Here Enter call Ev Flow Cut (Observe & Reg & W).
unfold deployable_leaf in Leaf;apply orb_true_iff in Leaf as[Other|Empty].
- apply orb_true_iff in Other as[Setter|Storage];apply bool_decide_spec in Setter ||apply bool_decide_spec in Storage.
+ destruct(Updates site f args x body ls rt r z Setter At Here Enter Ev Flow Cut Reg)as(R & K).
split;[exact(SetterQ site f args x body ls rt r z Setter At Here Enter Ev Flow Cut Reg Observe)|].
split;[exact R|intros a Seen;exact(eq_trans(K a Seen)(W a Seen))].
+ subst f;pose proof(path_mapped _ _ _ _ M At)as Mx.
destruct(quiet_call_finishes_as_return x z (strlit "ws_storage_root_of") args body ls rt r (proj1 Mx) ltac:(vm_compute;reflexivity) Enter Ev Flow)as[v ->].
pose proof(entry_reached root entry site x _ args body ls rt At Here Enter)as Root.
assert(Fn:FLOOKUP guest_table(strlit "ws_storage_root_of")=Some([(strlit "addr",One)],(function_body guestFn_ws_storage_root_of,One)))by(vm_compute;reflexivity).
destruct Enter as(vs & Args & Look & Tick);pose proof(mapped_body _ _ _ _ _ _ _ _ _ (proj1 Mx) Fn Look)as ->.
destruct(Witness _ call z v (or_intror eq_refl) Root Ev Cut Reg)as(R & K).
split;[exact(WitnessQ _ call z v (or_intror eq_refl) Root Ev Cut Reg Observe)|].
exact(conj R(fun a Seen=>eq_trans(K a Seen)(W a Seen))).
- apply bool_decide_spec in Empty;subst f;pose proof(path_mapped _ _ _ _ M At)as Mx.
destruct(quiet_call_finishes_as_return x z (strlit "acct_empty") args body ls rt r (proj1 Mx) ltac:(vm_compute;reflexivity) Enter Ev Flow)as[v ->].
assert(Fn:FLOOKUP guest_table(strlit "acct_empty")=Some([],(function_body guestFn_acct_empty,One)))by(vm_compute;reflexivity).
pose proof(entry_reached root entry site x _ args body ls rt At Here Enter)as Inside.
destruct Enter as(vs & Args & Look & Tick);pose proof(mapped_body _ _ _ _ _ _ _ _ _ (proj1 Mx) Fn Look)as ->.
pose proof(proj1 Reg)as(h & old & fresh & warm & Ptr & Al & Max & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Fits).
destruct(empty_account_floor (w2n h)call z _ Mx (ex_intro _ h(conj Ptr(conj(N.le_refl _)Max))) Ev I)as(top & Top & Grow).
destruct(empty_account_alignment call z _ Mx (ex_intro _ h(conj Ptr Al)) Ev I)as(h1 & Hp & Align).
rewrite Top in Hp;injection Hp as <-.
pose proof(empty_account_preserves_older call z h v Mx Ptr Max Ev)as Keep.
assert(Names:forall k,List.In k dispatch_names ->FLOOKUP(globals z)k=FLOOKUP(globals call)k).
{ intros k K;pose proof empty_account_keys as Keys;rewrite List.forallb_forall in Keys.
exact(full_globals_sound k _ (preserves_key_sound k 5) (function_body guestFn_acct_empty) (Keys k K) call z _ (proj1 Mx) Ev). }
destruct(evaluate_invariants _ _ _ _ Ev)as(D & _ & B & _).
assert(Frame:table_heap_frame call z h top).
{ constructor;[exact Ptr|exact Top|exact Align|exact Grow|apply Names;cbn;tauto|apply Names;cbn;tauto|exact D|exact B|intros a Low;apply Keep;lia]. }
split;[exact(FrameQ call z h top Reg Frame (or_intror(conj Inside(ex_intro _ v Ev))) Observe)|].
split;[refine(registered_table_heap_frame call z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h top Mx Reg Owned Room Frame _ _);apply Names;cbn;tauto|].
intros a Seen;rewrite <-(W a Seen);apply Keep;pose proof(Before a Seen);pose proof(Fits packet bytes Owned);lia. }
assert(Atom:forall q x r z,account_witness_site q=true ->reached root entry q x ->evaluate(q,x)=(r,z) ->
launch_flow r ->lower<=clock z ->P x ->P z).
{ intros q x r z Match At Ev Flow Cut (Observe & Reg & W);apply account_witness_site_exact in Match;subst q.
destruct(witness_flow_return x z r (path_code _ _ (proj1 M) _ _ At) Ev Flow)as[v ->].
destruct(Witness _ x z v (or_introl eq_refl) At Ev Cut Reg)as(R & K).
split;[exact(WitnessQ _ x z v (or_introl eq_refl) At Ev Cut Reg Observe)|].
exact(conj R (fun a Seen=>eq_trans(K a Seen)(W a Seen))). }
assert(Plan:preserves_phrase root entry P root).
{ apply(mapped_invariant_check root entry P pure_statement (phrase_tree_check account_witness_site deployable_leaf 7) root M Same).
- intros p Pure s o z At Live Ev Flow;destruct(evaluate_invariants _ _ _ _ Ev)as(D & _ & B & _).
pose proof(path_mapped _ _ _ _ M At)as Ms.
exact(Same s z Ms (arithmetic_read_only_sound no_reads no_reads_sound p Pure s z o (proj1 Ms) Ev) D B Live).
- intros site f args Good Here x body ls rt r z At Live Enter Ev Flow.
pose proof(entry_reached root entry site x f args body ls rt At Here Enter)as Inside.
pose proof(reached_return_time _ _ _ _ Inside)as Clock;rewrite Run,Ev in Clock;cbn[snd]in Clock.
exact(checked_phrase_tree root entry P lower account_witness_site deployable_leaf M Same Atom Leaves 7 _ _ _ _ _ _ _ _ _ Good At Here Enter Ev Flow ltac:(lia)
(Same x (set_locals ls(dec_clock x)) (path_mapped _ _ _ _ M At) eq_refl eq_refl eq_refl Live)).
- exact Checked. }
exact(Plan entry _ t(reached_root _ _)(conj InitialQ(conj Init(fun _ _=>eq_refl))) Run I).
Qed.
Theorem read_observed (root:prog 64)
(Checked:invariant_check pure_statement (phrase_tree_check account_witness_site deployable_leaf 7) root=true)
(Q:state 64 F->Prop) t rv:
(forall s z h top,registered s ->table_heap_frame s z h top ->Q s ->Q z) ->
(forall site f args x body ls rt r z,f=strlit "htab_set" ->
reached root entry site x ->calls_here site f args ->Qz81.entry_call x f args body ls rt ->
let call:=set_locals ls(dec_clock x)in evaluate(body,call)=(r,z) ->finish_or_error r ->
lower<=clock z ->registered call ->Q call ->Q z) ->
(forall body x z v,(body=after_block_read \/body=function_body guestFn_ws_storage_root_of) ->
reached root entry body x ->evaluate(body,x)=(Some(panSem.Return v),z) ->
lower<=clock z ->registered x ->Q x ->Q z) ->
mapped entry ->evaluate(root,entry)=(Some(panSem.Return rv),t) ->
lower<=clock t ->read_updates_at root ->registered entry ->Q entry ->
Q t /\registered t /\forall a,watch a ->memory t a=memory entry a.
Proof.
intros Frame;apply(read_observed_at_allocations root Checked Q t rv).
intros s z h top Reg Heap _;exact(Frame s z h top Reg Heap).
Qed.




End Registration.
End Qz1e61.

Module Qz1e62.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qz1e61 Qz15bf Qzf0d Qz17ca Qz178c Qz1787 Qz673 Qzd65 Qzd62 Qz8b7 Qz2ac Qz18 Qz873 Qz874 Qzcf0 Qzc0c Qz6a5 Qz6aa Qz8c5 Qz81 Qze1 Qze3 Qz31e Qz4a Qz1 Qz5 Qz3 Qz159 Qz670 Qz184 Qz55 Qz123e Qz173 Qz48f Qz150a.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation deploy:=(function_body guestFn_account_deployable).
Local Abbreviation setter:=(function_body guestFn_htab_set).

Import Qz1d32 Qz1d2f Qz649 Qz31f Qz318 Qzaa7.
Definition foreign_read_site q:=match q with
|Call _ f _ |DecCall _ _ f _ _=>named_setter f &&negb(read_mark q)
|_=>false end.
Example deploy_reads_only:forallb(excluded_entry foreign_read_site deploy_member)(functions guestAst)=true /\
excludes_site foreign_read_site deploy_member deploy=true.
Proof. vm_compute;split;reflexivity. Qed.

Definition creation_read_root (p:prog 64):=p=deploy \/p=function_body guestFn_get_account \/p=function_body guestFn_get_pre_state_account.
Lemma creation_read_key {F}(root:prog 64)(en u:state 64 F) key actual:creation_read_root root ->
code en=guest_table ->has_word en(strlit "addr")key ->reached root en setter u ->has_word u(strlit "key")actual ->actual=key.
Proof.
intros Source C Addr At Local;destruct setter_incoming_checked as(Decl & Parents).
destruct(reached_incoming setter_header (fun _=>false) named_setter Decl Parents root en u setter C ltac:(destruct Source as[->|[->| ->]];reflexivity) ltac:(destruct Source as[->|[->| ->]];reflexivity) At eq_refl)
as(site & x & Visit & _ & [Bad|(fn & args & ls & rt & Name & Here & Enter & ->)]);[discriminate Bad|].
apply bool_decide_spec in Name;subst fn.
pose proof(excluded_reach _ _ (proj1 deploy_reads_only) root en site x C ltac:(destruct Source as[->|[->| ->]];first [exact(proj2 deploy_reads_only)|vm_compute;reflexivity]) Visit)as Allowed.
assert(Mark:read_mark site=true).
{ destruct site;cbn[calls_here]in Here;try contradiction;destruct Here as[-> ->];
lazymatch goal with |- ?test=true=>change(negb test=false)in Allowed;now apply Bool.negb_false_iff in Allowed end. }
pose proof(read_key_at_site root en key C ltac:(destruct Source as[->|[->| ->]];first [exact deploy_read_path|vm_compute;reflexivity]) Addr site x Visit Mark)as Word.
unfold read_mark in Mark;apply orb_true_iff in Mark as[Mark|Mark].
all:unfold matches_dispatch_set in Mark;destruct site;try discriminate Mark;
repeat match type of Mark with context[match ?o with _=>_ end]=>destruct o;try discriminate Mark end;
apply andb_true_iff in Mark as(_ & Args);apply matched_arguments in Args;
cbn[calls_here]in Here;destruct Here as[-> Eq];rewrite <-Eq,Args in Enter.
all:match type of Enter with context[table_arguments ?f]=>destruct(account_setter_entry x f _ _ _ (path_code _ _ C _ _ Visit) Enter)
as(_ & holder & dst & k & (_ & _ & _ & _ & Key & _) & Arg)end;
cbn [table_source] in Arg;unfold has_word in *;rewrite Key in Local;rewrite Arg in Word;injection Local as <-;now injection Word.
Qed.

Theorem read_set_destination {F}(root:prog 64)(s u:state 64 F):creation_read_root root ->
code s=guest_table ->reached root s setter u ->
exists field holder tab key,(field=Qz873.transaction_reads \/field=block_reads) /\
field_table_entry u field holder tab key.
Proof.
intros Source C At;destruct setter_incoming_checked as(Decl & Parents).
destruct(reached_incoming setter_header (fun _=>false) named_setter Decl Parents root s u setter
C ltac:(destruct Source as[->|[->| ->]];reflexivity) ltac:(destruct Source as[->|[->| ->]];reflexivity) At eq_refl)as(site & caller & Visit & _ & [Bad|(fn & args & ls & rt & Name & Here & Enter & ->)]);[discriminate Bad|].
apply bool_decide_spec in Name;subst fn.
pose proof(excluded_reach _ _ (proj1 deploy_set_sites_checked) root s site caller C ltac:(destruct Source as[->|[->| ->]];first [exact(proj2 deploy_set_sites_checked)|vm_compute;reflexivity]) Visit)as Good.
assert(Mat:deploy_fields args=true).
{ destruct site;cbn [calls_here]in Here;try contradiction;
destruct Here as[-> ->];change(negb(deploy_fields args)=false)in Good;now apply Bool.negb_false_iff in Good. }
unfold deploy_fields in Mat;apply Bool.orb_true_iff in Mat as[Tx|Blk].
all:match goal with H:matches_table ?f ?xs=true |- _ =>
rewrite(matched_arguments f xs H)in Enter;
destruct(account_setter_entry caller f setter ls rt (path_code _ _ C _ _ Visit) Enter)
as(_ & h & tab & key & Fields & _);exists f,h,tab,key;auto end.
Qed.
Definition deployable_key_region {F}(en:state 64 F) bs tx msg fence first owns :=
exists key (extra:word 64->N->Prop),has_word en(strlit "addr")key /\
runtime_tables_owning en bs tx msg fence first (fun b len=>owns b len \/extra b len) /\
owned_query 20 (fun b len=>owns b len \/extra b len) key.

Theorem creation_read_setters {F}(root:prog 64)(en:state 64 F) lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns watch:
creation_read_root root ->mapped en ->
(forall b len,add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first) packet stop b len ->owns b len) ->
(forall a,watch a ->exists b len,owns b len /\contained_word b len a) ->
(exists key,has_word en(strlit "addr")key /\owned_query 20 owns key) ->
read_setters_at en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet(w2n stop-w2n packet)owns watch root.
Proof.
intros Source M Sub Watched (arg & Addr & Operand) site f args x body ls rt r z -> At Here Enter call Ev Flow Cut Reg.
pose proof(path_mapped _ _ _ _ M At)as Mx.
destruct(quiet_call_finishes_as_return x z (strlit "htab_set") args body ls rt r (proj1 Mx) ltac:(vm_compute;reflexivity) Enter Ev Flow)as[v ->].
pose proof(entry_reached root en site x _ args body ls rt At Here Enter)as Inside.
assert(Fn:FLOOKUP guest_table(strlit "htab_set")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(setter,One)))by(vm_compute;reflexivity).
destruct Enter as(vs & Args & Look & Tick);pose proof(mapped_body _ _ _ _ _ _ _ _ _ (proj1 Mx) Fn Look)as ->.
destruct(read_set_destination root en call Source (proj1 M) Inside)as(field & holder & dst & key & Kind & Fields).
pose proof(proj1 Reg)as(h & os & fs & warm & _ & _ & _ & _ & _ & _ & _ & _ & Bs & Ts & _).
assert(Effects:registered_heap z bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet) /\
forall b len a,owns b len ->contained_word b len a ->memory z a=memory call a).
{ destruct Kind as[->| ->];cbn[field_table_entry table_source]in Fields;destruct Fields as(G & _ & Slot & Dst & Key & Val).
- rewrite Ts in G;injection G as <-;pose proof(creation_read_key root en call arg key Source (proj1 M) Addr Inside Key)as ->;destruct Operand as(Fit & Words).
exact(registered_transaction_owned_set_mode false call z bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop
(Build_record_table 8 20 24 32) dst arg (n2w 1) v owns Sub Mx Reg ltac:(left;reflexivity) ltac:(left;reflexivity) Slot Fit Words Dst Key Val Ev).
- rewrite Bs in G;injection G as <-;pose proof(creation_read_key root en call arg key Source (proj1 M) Addr Inside Key)as ->.
exact(registered_block_query_set_mode false call z bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop
account_index_table dst arg (n2w 1) v owns Sub Mx Reg ltac:(apply in_or_app;right;left;reflexivity) Slot
(or_introl Operand) Dst Key Val Ev). }
destruct Effects as(Final & Keep);split;[exact Final|].
intros a W;destruct(Watched a W)as(b & len & O & C);exact(Keep b len a O C).
Qed.
Theorem deployable_read_setters {F}(en:state 64 F) lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns watch:
mapped en ->
(forall b len,add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first) packet stop b len ->owns b len) ->
(forall a,watch a ->exists b len,owns b len /\contained_word b len a) ->
(exists key,has_word en(strlit "addr")key /\owned_query 20 owns key) ->
deployable_setters en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet(w2n stop-w2n packet)owns watch.
Proof. apply(creation_read_setters deploy);left;reflexivity. Qed.
End Qz1e62.

Module Qz1e63.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz1789 Qz16af Qz177c Qz15b8 Qzf0d Qz18 Qz1e Qze3 Qz54 Qz2ac Qz5 Qz3 Qze1 Qz81 Qz11e5 Qz1c3 Qz8f2 Qzce7 Qz10bc Qz64f Qz629 Qzd51 Qz6fe Qz8c Qzdf7 Qz23.
Open Scope N_scope.
Local Abbreviation body := (function_body guestFn_get_code).
Import Qz184 Qzdf6 Qz8b7 Qzd65 Qze97 Qze99 Qz1083 Qz874 Qz873 Qz178a Qzefe Qz670 Qzc08 Qz8c5 Qzc0c Qzc09 Qzed2 Qz159 Qzd4 Qzc06 Qz4a Qz6a5 Qz1 Qzd62 Qze9f Qzd60 Qz6a4 Qz378.
Import lemmas.
Import Qz1395 Qze99 Qzefe Qzd5f Qz6aa Qz143c Qz102c Qzd5d.

Import Qz1787 Qz1e5d Qz158 Qz1844.
Import pan_commonProps.
Import Qz1e5f Qz1e5e Qz10e4 Qz1390.
Theorem creation_set_keeps_account_at {F}(s t:state 64 F)bs tx msg fence first owns bound
(in_block:bool) row dst key value ret:
runtime_tables_owning s bs tx msg fence first owns ->
List.In row(if in_block then block_rows++[account_index_table] else tx_rows) ->
(if in_block then True else row<>modified_account_spec) ->
gas_cell s (if in_block then bs else tx)(record_offset row)=Word dst ->
mapped s ->has_word s(strlit "t")dst ->has_word s(strlit "key")key ->has_word s(strlit "value")value ->
evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
creation_account_row s tx bound ->gas_cell t tx 16=gas_cell s tx 16 ->
creation_account_row t tx bound.
Proof.
intros R Member Diff Slot M T K V Run Seed Field.
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _).
apply(creation_account_row_frame s t tx bound Seed D B Field);intros item Cell Ready.
exact(creation_set_keeps_peer s t bs tx msg fence first owns in_block row dst key value ret
modified_account_spec 1%nat item bound R Member eq_refl Diff Slot Cell
(fresh_instance_is_reusable s bound item Ready) M T K V Run).
Qed.

Theorem carried_account_at {F}(s t:state 64 F)bs tx msg fence first owns bound:
runtime_tables_owning s bs tx msg fence first owns ->
owns(n2w 88)(w2n bs+80-88) ->w2n tx+72<=w2n bound ->creation_account_row s tx bound ->
memaddrs t=memaddrs s ->be t=be s ->
(forall a,w2n bs<=w2n a ->w2n a+8<=w2n bound ->memory t a=memory s a) ->
creation_account_row t tx bound.
Proof.
intros(h & os & fs & ws & Hp & _ & _ & Bt & Tf & _ & _ & _ & _ & _ & _ & Tx & _ & Gr & _) Own TxEnd Seed D B Keep.
apply(creation_account_row_frame s t tx bound Seed D B).
- unfold gas_cell;apply Keep;rewrite frame_slot_offset by(pose proof(w2n_lt bound);lia);lia.
- intros r Cell Ready b len a Seg [Lo Hi].
assert(Member:List.In modified_account_spec tx_rows)by(unfold modified_account_spec,tx_rows;cbn[List.In];tauto).
destruct(row_binding_member s tx _ fs _ Tx Member)as(xs & q & ys & Eq & (_ & Field) & _).
assert(Iq:List.In q((os++fs)++ws))by(apply in_or_app;left;apply in_or_app;right;rewrite Eq;apply in_elt).
destruct(proj1 Gr q Iq)as(Rq & Apart).
assert(Same:q=r).
{ apply(reusable_address_unique s h bound q r Rq (fresh_instance_is_reusable s bound r Ready)).
change(gas_cell s tx 16=Word(table_address q))in Field;congruence. }
subst q;pose proof(Apart _ _ _ _ Own Seg)as Separation.
destruct(instance_span s bound r b len Ready Seg)as(L & H).
unfold segment_apart in Separation;change(w2n(n2w 88:word 64))with 88 in Separation.
pose proof(proj1 Ready);apply Keep;unfold sourceBase in *;lia.
Qed.

Lemma account_row_at_heap {F}(s:state 64 F)bs tx msg fence first owns bound hp:
runtime_tables_owning s bs tx msg fence first owns ->heap_ptr_at s hp ->
creation_account_row s tx bound ->creation_account_row s tx hp.
Proof.
intros(h & os & fs & ws & H & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Tx & _ & Gr & _) Ptr (r & Slot & Ready).
unfold heap_ptr_at in Ptr,H;rewrite H in Ptr;injection Ptr as <-.
assert(In:List.In modified_account_spec tx_rows)by(unfold modified_account_spec,tx_rows;cbn[List.In];tauto).
destruct(row_binding_member s tx _ fs _ Tx In)as(pre & q & post & Eq & (_ & Field) & _).
assert(Member:List.In q((os++fs)++ws))by(apply in_or_app;left;apply in_or_app;right;rewrite Eq;apply in_elt).
pose proof(proj1(proj1 Gr q Member))as Rq.
change(gas_cell s tx 16=Word(table_address q))in Field.
pose proof(reusable_address_unique s h bound q r Rq (fresh_instance_is_reusable s bound r Ready) ltac:(congruence))as ->.
exists r;split;[exact Slot|]. destruct Ready as(L & W & S & Min & K & N & O & End & C).
destruct Rq as(_ & _ & _ & _ & _ & _ & _ & Top & _).
exact(conj L(conj W(conj S(conj Min(conj K(conj N(conj O(conj Top C)))))))).
Qed.
End Qz1e63.

Module Qz1e64.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz1789 Qz16af Qz177c Qz15b8 Qzf0d Qz18 Qz1e Qze3 Qz54 Qz2ac Qz5 Qz3 Qze1 Qz81 Qz11e5 Qz1c3 Qz8f2 Qzce7 Qz10bc Qz64f Qz629 Qzd51 Qz6fe Qz8c Qzdf7 Qz23.
Open Scope N_scope.
Local Abbreviation body := (function_body guestFn_get_code).
Import Qz184 Qzdf6 Qz8b7 Qzd65 Qze97 Qze99 Qz1083 Qz874 Qz873 Qz178a Qzefe Qz670 Qzc08 Qz8c5 Qzc0c Qzc09 Qzed2 Qz159 Qzd4 Qzc06 Qz4a Qz6a5 Qz1 Qzd62 Qze9f Qzd60 Qz6a4 Qz378.
Import lemmas.
Import Qz1395 Qze99 Qzefe Qzd5f Qz6aa Qz143c Qz102c Qzd5d.

Import Qz1787 Qz1e5d Qz158 Qz1844.
Import pan_commonProps.
Import Qz1e5f Qz1e5e.
Theorem creation_set_keeps_storage {F}(s t:state 64 F)bs tx msg fence first owns
(in_block:bool) row dst key value ret:
runtime_tables_owning s bs tx msg fence first owns ->
List.In row(if in_block then block_rows++[account_index_table] else tx_rows) ->
(if in_block then True else record_offset row<>32) ->
gas_cell s (if in_block then bs else tx)(record_offset row)=Word dst ->
mapped s ->has_word s(strlit "t")dst ->has_word s(strlit "key")key ->has_word s(strlit "value")value ->
evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
storage_before s tx fence ->gas_cell t tx 32=gas_cell s tx 32 ->
storage_before t tx fence.
Proof.
intros R Member Different Slot M T K V Run (tab & TxName & (Dom & Field) & Root & Below & End) Preserve.
pose proof R as(hp & old & fresh & warm & Ptr & A & Max & BL & TL & MF & Fst & Limit & Bs & Ts & Block & Tx & Warm & Gr & ND & Bounds).
set(peer:=Build_record_table 32 20 24 8).
assert(InPeer:List.In peer tx_rows)by(unfold tx_rows,peer;cbn[List.In];tauto).
destruct(row_binding_member s tx _ fresh peer Tx InPeer)as(xs & q & ys & Eq & (_ & Sl) & _).
assert(Iq:List.In q((old++fresh)++warm))by(apply in_or_app;left;apply in_or_app;right;rewrite Eq;apply in_elt).
assert(Ne:if in_block then True else row<>peer)by(destruct in_block;[exact I|intros ->;apply Different;reflexivity]).
pose proof(creation_set_keeps_peer s t bs tx msg fence first owns in_block row dst key value ret peer 3%nat q hp
R Member eq_refl Ne Slot Sl (proj1(proj1 Gr q Iq)) M T K V Run)as Keep.
change(gas_cell s tx 32=Word(table_address q))in Sl;rewrite Field in Sl;injection Sl as ->.
exists(table_address q);split;[rewrite(block_set_names s t ret M Run) by(cbn;tauto);exact TxName|].
split;[split;[now rewrite(proj1(evaluate_invariants _ _ _ _ Run))|now rewrite Preserve]|].
split;[|auto];unfold root_known_empty,gas_cell in *.
rewrite(Keep _ 88 _ (or_introl(conj eq_refl eq_refl)));[exact Root|].
unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt fence);lia);lia.
Qed.

Import Qz1e61 Qz15bf Qzf0d Qz17ca Qz178c Qz1787 Qz673 Qzd65 Qzd62 Qz8b7 Qz2ac Qz18 Qz873 Qz874 Qzcf0 Qzc0c Qz6a5 Qz6aa Qz8c5 Qz81 Qze1 Qze3 Qz31e Qz4a Qz1 Qz5 Qz3 Qz159 Qz670 Qz184 Qz55 Qz123e Qz173 Qz48f Qz150a.
Import panLang.
Import Qz1e62 Qz473.

Import Qz1e63.
Theorem creation_read_setter_rows {F}(root:prog 64)(en:state 64 F) lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns bound:
creation_read_root root ->mapped en ->
(forall b len,add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first) packet stop b len ->owns b len) ->
(exists key,has_word en(strlit "addr")key /\owned_query 20 owns key) ->
forall site args x body ls rt r z,
reached root en site x ->calls_here site(strlit "htab_set")args ->
Qz81.entry_call x(strlit "htab_set")args body ls rt ->let call:=set_locals ls(dec_clock x)in
evaluate(body,call)=(r,z) ->finish_or_error r ->lower<=clock z ->
registered_heap call bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet) ->
(storage_before call tx fence /\creation_account_row call tx bound) ->storage_before z tx fence /\creation_account_row z tx bound.
Proof.
intros Source M Sub Key site args x body ls rt r z At Here Enter call Ev Flow Cut Reg (Storage & Account).
pose proof(proj1 Reg)as(h & os & fs & ws0 & Ptr & _ & _ & Bl & TxFit & _).
set(seen:=fun a:word64=>a=(tx+n2w 32)%w \/a=(tx+n2w 16)%w).
assert(Watch:forall a,seen a ->exists b len,owns b len /\contained_word b len a).
{ intros a Which;exists tx,72;split;[apply Sub;left;left;right;auto|].
destruct Which as[->| ->];unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt fence);lia);lia. }
destruct(creation_read_setters root en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns
_ Source M Sub Watch Key site _ args x body ls rt r z eq_refl At Here Enter Ev Flow Cut Reg)as(_ & Keep).
assert(Preserve:gas_cell z tx 32=gas_cell call tx 32)by(apply Keep;left;reflexivity).
assert(Acct:gas_cell z tx 16=gas_cell call tx 16)by(apply Keep;right;reflexivity).
pose proof(path_mapped _ _ _ _ M At)as Mx.
destruct(quiet_call_finishes_as_return x z (strlit "htab_set") args body ls rt r (proj1 Mx) ltac:(vm_compute;reflexivity) Enter Ev Flow)as[v ->].
pose proof(entry_reached _ en site x _ args body ls rt At Here Enter)as Inside.
assert(Fn:FLOOKUP guest_table(strlit "htab_set")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(function_body guestFn_htab_set,One)))by(vm_compute;reflexivity).
destruct Enter as(vs & Args & Look & Tick);pose proof(mapped_body _ _ _ _ _ _ _ _ _ (proj1 Mx) Fn Look)as ->.
destruct(read_set_destination root en call Source (proj1 M) Inside)as(field & holder & dst & key & Kind & Fields).
pose proof(proj1 Reg)as(h0 & os0 & fs0 & ws1 & _ & _ & _ & _ & _ & _ & _ & _ & Bs & Ts & _).
destruct Kind as[->| ->];cbn[field_table_entry table_source]in Fields;destruct Fields as(G & _ & Slot & Dst & K & Val).
- rewrite Ts in G;injection G as <-;split;[exact(creation_set_keeps_storage call z bs tx msg fence first owns false
(Build_record_table 8 20 24 32) dst key (n2w 1) v (proj1 Reg) (or_introl eq_refl) ltac:(discriminate) Slot Mx Dst K Val Ev Storage Preserve)|].
exact(creation_set_keeps_account_at call z bs tx msg fence first owns bound false
(Build_record_table 8 20 24 32) dst key (n2w 1) v (proj1 Reg) (or_introl eq_refl) ltac:(discriminate) Slot Mx Dst K Val Ev Account Acct).
- rewrite Bs in G;injection G as <-;split;[exact(creation_set_keeps_storage call z bs tx msg fence first owns true
account_index_table dst key (n2w 1) v (proj1 Reg) ltac:(apply in_or_app;right;left;reflexivity) I Slot Mx Dst K Val Ev Storage Preserve)|].
exact(creation_set_keeps_account_at call z bs tx msg fence first owns bound true
account_index_table dst key (n2w 1) v (proj1 Reg) ltac:(apply in_or_app;right;left;reflexivity) I Slot Mx Dst K Val Ev Account Acct).
Qed.

Theorem creation_cold_setter {F}(root:prog 64)(en:state 64 F) lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns:
creation_read_root root ->mapped en ->
(forall b len,add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first) packet stop b len ->owns b len) ->
(exists key,has_word en(strlit "addr")key /\owned_query 20 owns key) ->
forall site args x body ls rt r z,
reached root en site x ->calls_here site(strlit "htab_set")args ->
Qz81.entry_call x(strlit "htab_set")args body ls rt ->let call:=set_locals ls(dec_clock x)in
evaluate(body,call)=(r,z) ->finish_or_error r ->lower<=clock z ->
registered_heap call bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet) ->
(storage_before call tx fence /\creation_account_row call tx fence) ->storage_before z tx fence /\creation_account_row z tx fence.
Proof. exact(creation_read_setter_rows root en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns fence). Qed.
End Qz1e64.

Module Qz1e65.
Import list.
Import pan_commonProps.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz8f2 Qz1393 Qzd57 Qzd41 Qzd4 Qz44f.
Open Scope N_scope.

Import alignment.
Import Qz118b Qzd64 Qz8b7 Qz114e Qz1157 Qz10e4 Qzed2 Qzc08 Qzc09 Qzc0c Qz1390 Qz10e3 Qzd5d Qz8c5 Qz116d Qz1144 Qzd5a Qzd5e Qz10e0 Qz10e1 Qz670 Qzcb7 Qz159.
Import Qze97 Qz1394 Qzd65.
Import Qz6a5 Qze9a Qze9b Qze9f Qz10c2 Qzc06 Qz1 Qze3 Qz18 Qz5 Qz3 Qze1 Qz81 Qz184 Qzd4 Qz378 Qz6a4.
Import Qz107e Qz114b Qz114a Qze99 Qzf0d Qzd52 Qzdcd Qz111f Qz6aa Qzd60 Qz6a8 Qzd5b Qz118d Qz1180.
Import Qz15bc Qz1c2f Qz15bf Qz4f Qz1e5c.
Theorem journal_keeps_registered_packet {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet bytes hp top:
mapped s ->runtime_registered_packet s bs pl rows n bo arr tx log buf cell dir floor packet bytes ->
heap_ptr_at s hp ->heap_ptr_at t top ->w2n hp<=w2n top ->w2n tx+72<=w2n hp ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
w2n log+journal_bytes<=w2n arr+128 ->w2n log+journal_bytes<=floor ->
FLOOKUP(globals t)(strlit "bal_accounts")=FLOOKUP(globals s)(strlit "bal_accounts") ->
FLOOKUP(globals t)(builder_index_name false)=FLOOKUP(globals s)(builder_index_name false) ->
memaddrs t=memaddrs s ->be t=be s ->journal_older_frame s t hp log ->
runtime_registered_packet t bs pl rows n bo arr tx log buf cell dir floor packet bytes.
Proof.
intros M (h & parts & records & zones & old & fresh & index & H & Dir & B & T & Group & Strong & Sep & Name & Width & Start & Ready & Apart & Scratch & Safe & Floor & Bound & Regions & Packet & IndexGap)
Ptr Stop Grow TxEnd Before After IdxLo FloorLo Accounts K Dom Byte Write.
unfold heap_ptr_at in H,Ptr;rewrite Ptr in H;injection H as <-.
set(reg:=plus_tx_record(withdrawal_block_regions bs pl rows n log bo arr(BuilderKeyBuffer buf)tx)tx)in *.
assert(Own:reg log journal_bytes)by(left;right;right;right;left;right;split;reflexivity).
assert(RowWords:forall r,List.In r(old++fresh) ->forall b len a,instance_segments r b len ->contained_word b len a ->memory t a=memory s a).
{ intros r I b len a Seg [L U];destruct(proj1 Group r I)as((Base & W & Wide & Live) & Far).
destruct(reusable_table_contents_segments s hp _ _ _ _ Live Base Wide b len Seg)as(_ & _ & End).
specialize(Far log journal_bytes b len Own Seg);unfold segment_apart in Far;apply Write;lia. }
assert(Ix:instance_ready t top index).
{ destruct Ready as(Base & W & Wide & Live);split;[exact Base|split;[exact W|split;[exact Wide|]]].
apply(table_contents_frame s t hp top _ _ _ (table_lanes index)_ Live Grow W eq_refl Dom Byte).
intros b len a Seg [L U];destruct(instance_span s hp index b len (conj Base(conj W(conj Wide Live)))Seg);apply Write;lia. }
exists top,parts,records,zones,old,fresh,index;split;[exact Stop|split].
- exact(catalog_directory_journal_frame s t hp top dir parts records zones floor log M Dir Floor FloorLo Stop Grow Dom Byte Accounts Write).
- split.
+ apply(transfer_table_bindings s t bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros a [L U];apply Write;lia]|exact B].
intros spec I;apply in_app_or in I as[I|[<-|[]]];[exact(planned_offsets _ _ block_rows_checked _ I)|reflexivity].
+ split.
* apply(transfer_table_bindings s t tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros a [L U];apply Write;lia]|exact T].
intros spec I;unfold tx_rows in I;cbn[List.In]in I;repeat destruct I as[<-|I];try contradiction;reflexivity || (vm_compute;discriminate).
* split;[exact(runtime_group_data_frame s t hp top reg _ Group Grow Dom Byte (fun r b len a I=>RowWords r I b len a))|split].
-- intros r I Case;assert(Pre:List.In r old \/exists i,List.In i [8;24;40;56] /\gas_cell s tx i=Word(table_address r)).
{ destruct Case as[Old|(i & Off & Slot)];[now left|right;exists i;split;[exact Off|]].
unfold gas_cell in *;rewrite <-Slot;symmetry;apply Write;destruct Off as[<-|[<-|[<-|[<-|[]]]]];rewrite w2n_add,w2n_n2w;change(dimword 64)with 18446744073709551616 in *;pose proof(w2n_lt hp);change(dimword 64)with 18446744073709551616 in *;repeat rewrite N.mod_small by lia;lia. }
destruct(Strong r I Pre)as(Base & W & Wide & Live);split;[exact Base|split;[exact W|split;[exact Wide|]]].
apply(table_contents_frame s t hp top _ _ _ (table_lanes r)_ Live Grow W eq_refl Dom Byte);exact(RowWords r I).
-- split;[exact Sep|split;[now rewrite K|split;[exact Width|split;[exact Start|split;[exact Ix|split;[exact Apart|split;[exact Scratch|split;[exact Safe|split;[exact Floor|split;[lia|split;[exact Regions|]]]]]]]]]]].
exact(conj Packet IndexGap).
Qed.

Theorem journal_keeps_registered_heap {F}(s t:state 64 F)bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes hp top:
mapped s ->registered_heap s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes ->
heap_ptr_at s hp ->heap_ptr_at t top ->aligned 3 top ->w2n hp<=w2n top<=w2n heap_limit ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
w2n log+journal_bytes<=w2n arr+128 ->w2n log+journal_bytes<=floor ->owns log journal_bytes ->
(forall nm,List.In nm [strlit "bs";strlit "ts";strlit "bal_accounts";builder_index_name false] ->
FLOOKUP(globals t)nm=FLOOKUP(globals s)nm) ->
memaddrs t=memaddrs s ->be t=be s ->journal_older_frame s t hp log ->
registered_heap t bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes.
Proof.
intros M (Gr & Cat) Ptr Stop Al Span Before After IxLo FloorLo Own Names Dom Byte Write.
split.
- refine(reserved_tables_across_journal s t bs tx msg fence first hp top owns log Gr Ptr Stop Al Span Before After Own _ _ Dom Byte Write);
apply Names;cbn;tauto.
- pose proof Gr as(h & os & fs & ws0 & Ph & _ & _ & _ & Tf & MF & Ff & Fh & _).
pose proof(eq_trans(eq_sym Ph)Ptr)as E;injection E as <-.
refine(journal_keeps_registered_packet s t bs pl rows n bo arr tx log buf ws dir floor packet bytes h top M Cat Ptr Stop (proj1 Span)
ltac:(lia) Before After IxLo FloorLo _ _ Dom Byte Write);apply Names;cbn;tauto.
Qed.

Import Qz1e60 Qz1e5e Qz1e5d Qz4a.
Theorem journal_keeps_creation_rows {F}(s t:state 64 F)bs tx msg fence first owns hp log cap:
runtime_tables_owning s bs tx msg fence first owns ->heap_ptr_at s hp ->
owns log journal_bytes ->w2n log+journal_bytes<=w2n tx ->
w2n cap<=w2n hp ->storage_before s tx fence ->creation_account_row s tx cap ->FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts") ->
memaddrs t=memaddrs s ->be t=be s ->journal_older_frame s t hp log ->
storage_before t tx fence /\creation_account_row t tx cap.
Proof.
intros(h & os & fs & ws & H & _ & _ & Bt & Tf & MF & Ff & Fh & _ & _ & _ & Tx & _ & Group & _) Ptr
Own Before Cap Storage Account Name Dom Byte Write.
pose proof(eq_trans(eq_sym H)Ptr)as E;injection E as <-;split.
- apply(carried_storage_before s t tx fence Storage Dom Name);intros;apply Write;lia.
- apply(creation_account_row_frame s t tx cap Account Dom Byte).
+ unfold gas_cell;apply Write;rewrite frame_slot_offset by(pose proof(w2n_lt h);lia);lia.
+ intros item Field Ready b len a Seg [Lo Hi].
assert(Member:List.In modified_account_spec tx_rows)by(unfold modified_account_spec,tx_rows;cbn[List.In];tauto).
destruct(row_binding_member s tx _ fs _ Tx Member)as(xs & q & ys & Eq & (_ & Sl) & _).
assert(Iq:List.In q((os++fs)++ws))by(apply in_or_app;left;apply in_or_app;right;rewrite Eq;apply in_elt).
destruct(proj1 Group q Iq)as(Rq & Apart).
assert(Same:q=item).
{ apply(reusable_address_unique s h cap q item Rq (fresh_instance_is_reusable s cap item Ready)).
change(gas_cell s tx 16=Word(table_address q))in Sl;congruence. }
subst q;pose proof(Apart _ _ _ _ Own Seg)as Far.
destruct(instance_span s cap item b len Ready Seg);apply Write;unfold segment_apart in Far;lia.
Qed.
End Qz1e65.

Module Qz1e66.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.

Import panLang.
Import panSem.
Import Ast.
Import Qz874 Qzd4 Qz3 Qz1 Qz318 Qz8c Qz31f Qze78 Qzef Qz54 Qze1 Qz31e Qz81 Qz5 Qz173.

Open Scope N_scope.

Local Abbreviation commit := (function_body guestFn_modify_state_commit).
Local Abbreviation jset := (function_body guestFn_jset).

Local Definition journal_set_entry(p:prog 64):bool:=
match p with DecCall k _ f _ (Seq (If (Cmp asm.NotLower _ _) _ _) _) =>
bool_decide(k=strlit "old")&&bool_decide(f=strlit "htab_get")
|_=>false end.
Local Definition account_row_operand(e:exp 64):bool:=
match e with
| panLang.Load One addr=>
match addr with
| Op asm.Add args=>
match args with
| [a;b]=>match a with
| Var Global g=>match b with
| Const off=>bool_decide(g=strlit "ts")&&bool_decide(off=n2w 16)
| _=>false end
| _=>false end
| _=>false end
| _=>false end
| _=>false end.
Local Definition local_operand key(e:exp 64):bool:=
match e with Var Local k=>bool_decide(k=key)|_=>false end.
Local Definition reads_account_slot(xs:list(exp 64)):bool:=
match xs with [field;key;value]=>
account_row_operand field&&local_operand(strlit "addr")key&&local_operand(strlit "a")value
|_=>false end.
Local Definition account_slot_args:=[gas_load(strlit "ts")16;Var Local(strlit "addr");Var Local(strlit "a")].
Local Definition wrong_account_write(p:prog 64):bool:=
match p with panLang.Call _ f xs|DecCall _ _ f xs _=>
bool_decide(f=strlit "jset")&&negb(reads_account_slot xs)
|_=>false end.
Local Definition commit_functions:=Eval vm_compute in call_closure 5000 [](Qze78.callees commit).
Local Definition commit_callee f:=existsb(fun k=>bool_decide(k=f))commit_functions.
Local Definition is_jset f:=bool_decide(f=strlit "jset").

Local Example commit_jset_checked:
forallb(declaration_origin journal_set_entry is_jset)(functions guestAst)=true /\
forallb(excluded_entry(disallowed_parent journal_set_entry(fun _=>false))(fun _=>true))(functions guestAst)=true /\
excludes_site(disallowed_parent journal_set_entry(fun _=>false))(fun _=>true)commit=true /\
journal_set_entry commit=false /\journal_set_entry jset=true /\
forallb(excluded_entry wrong_account_write commit_callee)(functions guestAst)=true /\
excludes_site wrong_account_write commit_callee commit=true.
Proof. vm_compute;repeat split;reflexivity. Qed.

Local Example journal_set_decl:
FLOOKUP guest_table(strlit "jset")=Some(
[(strlit "t",One);(strlit "key",One);(strlit "value",One)],(jset,One)).
Proof. vm_compute;reflexivity. Qed.

Local Opaque guest_table.

Local Lemma account_row_operand_checked e:account_row_operand e=true ->e=gas_load(strlit "ts")16.
Proof.
destruct e as[ | | | | | |sh addr| | | | | | | | | ];try discriminate.
destruct sh;try discriminate.
destruct addr as[ | | | | | | | | |op args| | | | | | ];try discriminate.
destruct op;try discriminate.
destruct args as[|a[|b[|c args]]];try discriminate.
destruct a as[ |kind name| | | | | | | | | | | | | | ];try discriminate.
destruct kind;try discriminate.
destruct b as[off| | | | | | | | | | | | | | | ];try discriminate.
intro Good;cbn[account_row_operand]in Good;apply andb_true_iff in Good as[Name Offset].
apply bool_decide_spec in Name,Offset;subst;reflexivity.
Qed.

Local Lemma local_operand_checked key e:local_operand key e=true ->e=Var Local key.
Proof.
destruct e as[ |kind name| | | | | | | | | | | | | | ];try discriminate.
destruct kind;try discriminate.
intro Good;apply bool_decide_spec in Good;subst;reflexivity.
Qed.

Local Lemma account_slot_args_checked xs:reads_account_slot xs=true ->xs=account_slot_args.
Proof.
destruct xs as[|a[|b[|c[|d xs]]]];cbn[reads_account_slot];try discriminate.
intro Check;apply andb_true_iff in Check as[Pair Value];apply andb_true_iff in Pair as[Field Key].
rewrite(account_row_operand_checked a Field),(local_operand_checked _ _ Key),(local_operand_checked _ _ Value).
reflexivity.
Qed.

Theorem commit_jset_operands {F}(en s:state 64 F)tx:
code en=guest_table ->reached commit en jset s ->
FLOOKUP(globals s)(strlit "ts")=Some(ValWord tx) ->
exists tab key value,memaddrs s(tx+n2w 16)%w /\gas_cell s tx 16=Word tab /\
has_word s(strlit "t")tab /\has_word s(strlit "key")key /\has_word s(strlit "value")value.
Proof.
intros Code Visit Tx.
destruct commit_jset_checked as(Decl & Parents & Root & Off & Mark & Closed & Safe).
destruct(reached_incoming journal_set_entry (fun _=>false) is_jset Decl Parents
commit en s jset Code Root Off Visit Mark)
as(site & caller & Path & _ & [No|(f & args & ls & rt & Tag & Called & Entry & Eq)]);[discriminate No|].
apply bool_decide_spec in Tag;subst f.
pose proof(excluded_reach wrong_account_write commit_callee Closed commit en site caller Code Safe Path)as Good.
assert(Exact:args=account_slot_args).
{ apply account_slot_args_checked;destruct site;cbn[calls_here]in Called;try contradiction;
destruct Called as[-> ->];cbn[wrong_account_write]in Good;
apply Bool.negb_false_iff;exact Good. }
subst args;destruct Entry as(vs & Args & Lookup & Tick).
change(extra.OPT_MMAP(eval caller)[gas_load(strlit "ts")16;Var Local(strlit "addr");Var Local(strlit "a")]=Some vs)in Args.
cbn[extra.OPT_MMAP]in Args.
destruct(eval caller(gas_load(strlit "ts")16))as[ptr|]eqn:E;[|discriminate Args].
destruct(table_field_loaded caller(strlit "ts")16 ptr E)as(holder & tab & T & Access & Cell & ->).
rewrite Eq in Tx;change(FLOOKUP(globals caller)(strlit "ts")=Some(ValWord tx))in Tx.
rewrite Tx in T;injection T as <-.
destruct(eval caller(Var Local(strlit "addr")))as[key|]in Args;[|discriminate Args].
destruct(eval caller(Var Local(strlit "a")))as[value|]in Args;[|discriminate Args].
injection Args as <-.
unfold lookup_code in Lookup;rewrite(path_code _ _ Code _ _ Path),journal_set_decl in Lookup.
lazymatch type of Lookup with context[if ?guard then _ else _]=>destruct guard eqn:Shape in Lookup end;
[injection Lookup as <- <-|discriminate Lookup].
apply andb_true_iff in Shape as(_ & Types);apply bool_decide_spec in Types.
inversion Types as[|? a ? ? A Rest1];subst.
inversion Rest1 as[|? b ? ? B Rest2];subst.
inversion Rest2 as[|? c ? ? C Rest3];subst.
destruct(shaped_one key(eq_sym B))as(k & ->).
destruct(shaped_one value(eq_sym C))as(v & ->).
exists tab,k,v;repeat split;try assumption;reflexivity.
Qed.
End Qz1e66.

Module Qz1e67.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.

Import panLang.
Import panSem.
Import Ast.
Import Qz3 Qz1 Qz318 Qz4f9 Qz42 Qze78 Qze1 Qz81 Qz5.

Local Abbreviation commit := (function_body guestFn_modify_state_commit).
Local Abbreviation destroy := (function_body guestFn_destroy_account).
Local Abbreviation account := (function_body guestFn_set_account).
Local Abbreviation jset := (function_body guestFn_jset).
Local Definition addr:=strlit "addr".
Local Definition key:=strlit "key".

Local Definition journal_set_entry(p:prog 64):bool:=
match p with DecCall k _ f _ (Seq (If (Cmp asm.NotLower _ _) _ _) _) =>
bool_decide(k=strlit "old")&&bool_decide(f=strlit "htab_get")
|_=>false end.

Local Definition outside_names:=Eval vm_compute in call_closure 5000 []
(List.map strlit ["acct_is_empty";"destroy_storage";"htab_get";"trap_with";"alloc";"memcpy";"htab_set"]).
Local Definition outside f:=existsb(fun k=>bool_decide(k=f))outside_names.
Local Definition addr_operand(e:exp 64):bool:=
match e with Var Local n=>bool_decide(n=addr)|_=>false end.
Local Definition forwarded f args:=
match args with
| [a] => bool_decide(f=strlit "destroy_account")&&addr_operand a
| [a;_] => bool_decide(f=strlit "set_account")&&addr_operand a
| [_;a;_] => bool_decide(f=strlit "jset")&&addr_operand a
| _=>false end.
Local Fixpoint follows_addr(p:prog 64):bool:=
negb(journal_set_entry p)&&
match p with
| Seq a b=>framed addr a&&follows_addr a&&follows_addr b
| If _ a b=>follows_addr a&&follows_addr b
| Dec n _ _ b=>negb(bool_decide(addr=n))&&follows_addr b
| DecCall n _ f _ b=>outside f&&negb(bool_decide(addr=n))&&follows_addr b
| Call None f args|Call(Some(_,None))f args=>outside f||forwarded f args
| Call(Some(_,Some _))_ _|While _ _=>false
| _=>true
end.
Local Definition journal_descendants :=
match jset with
| DecCall _ _ f _ b=>outside f&&excludes_site journal_set_entry outside b
| _=>false
end.
Local Example commit_key_checked:
forallb(excluded_entry journal_set_entry outside)(functions guestAst)=true /\
follows_addr commit=true /\follows_addr destroy=true /\follows_addr account=true /\
journal_set_entry jset=true /\journal_descendants=true.
Proof. vm_compute;repeat split;reflexivity. Qed.

Local Example commit_key_declarations:
FLOOKUP guest_table(strlit "destroy_account")=Some([(addr,One)],(destroy,One)) /\
FLOOKUP guest_table(strlit "set_account")=Some([(addr,One);(strlit "a",One)],(account,One)) /\
FLOOKUP guest_table(strlit "jset")=Some([(strlit "t",One);(key,One);(strlit "value",One)],(jset,One)).
Proof. vm_compute;repeat split;reflexivity. Qed.

Local Opaque functions guest_table evaluate.
Local Strategy opaque [outside].

Local Lemma addr_operand_exact e:addr_operand e=true ->e=Var Local addr.
Proof.
destruct e;try discriminate;destruct v;try discriminate;cbn[addr_operand].
intro E;apply bool_decide_spec in E;now subst.
Qed.

Local Lemma forwarded_binding {F}(s:state 64 F) f args body ls rt w:
code s=guest_table ->forwarded f args=true ->
has_word s addr w ->entry_call s f args body ls rt ->
(body=jset /\has_word(set_locals ls(dec_clock s))key w) \/
(follows_addr body=true /\has_word(set_locals ls(dec_clock s))addr w).
Proof.
intros Code Check Ptr (vs & Args & Lookup & Tick).
destruct args as[|a[|b[|c[|d more]]]];cbn[forwarded]in Check;try discriminate Check.
all:apply andb_true_iff in Check as[Name Arg];apply bool_decide_spec in Name;subst f;
apply addr_operand_exact in Arg;subst;
unfold has_word in Ptr;
cbn[extra.OPT_MMAP eval]in Args;rewrite Ptr in Args.
- injection Args as <-.
unfold lookup_code in Lookup;rewrite Code,(proj1 commit_key_declarations)in Lookup.
destruct(_ && _)%bool in Lookup;[injection Lookup as <- <- _|discriminate Lookup].
right;split;[exact(proj1(proj2(proj2 commit_key_checked)))|].
unfold has_word;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity.
- destruct(eval s b)as[value|]in Args;[injection Args as <-|discriminate Args].
unfold lookup_code in Lookup;rewrite Code,(proj1(proj2 commit_key_declarations))in Lookup.
destruct(_ && _)%bool in Lookup;[injection Lookup as <- <- _|discriminate Lookup].
right;split;[exact(proj1(proj2(proj2(proj2 commit_key_checked))))|].
unfold has_word;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity.
- destruct(eval s a)as[tab|]in Args;[|discriminate Args].
destruct(eval s c)as[value|]in Args;[injection Args as <-|discriminate Args].
unfold lookup_code in Lookup;rewrite Code,(proj2(proj2 commit_key_declarations))in Lookup.
destruct(_ && _)%bool in Lookup;[injection Lookup as <- <- _|discriminate Lookup].
left;split;[reflexivity|].
unfold has_word;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity.
Qed.

Local Definition key_flow {F} p(s:state 64 F)w:=
(p=jset /\has_word s key w) \/
(follows_addr p=true /\has_word s addr w) \/excludes_site journal_set_entry outside p=true.

Local Lemma address_flow_step {F} p(s:state 64 F)q u w:
code s=guest_table ->follows_addr p=true ->has_word s addr w ->
child_run p s q u ->key_flow q u w.
Proof.
intros Code Check Ptr Step;destruct Step;cbn[follows_addr]in Check;
apply andb_true_iff in Check as[_ Check];try discriminate Check;unfold key_flow.
- apply andb_true_iff in Check as[Keep Next].
right;left;split;[exact Next|].
unfold has_word,set_var,upd_locals;cbn[set_locals locals];rewrite(slot_update_unequal _ _ _ _ Keep);exact Ptr.
- repeat rewrite andb_true_iff in Check;tauto.
- repeat rewrite andb_true_iff in Check;destruct Check as((Frame & _) & Next).
right;left;split;[exact Next|].
unfold has_word;rewrite(framed_sound _ _ Frame _ _ _ H Logic.I);exact Ptr.
- apply andb_true_iff in Check as[Left Right];destruct(negb _);tauto.
- destruct kind as[[dst [[tag [n h]]|]]|];try discriminate Check;
apply orb_true_iff in Check as [Outside|Forward].
all:try solve[right;right;eapply excluded_body;[exact(proj1 commit_key_checked)|exact Code|eassumption|exact Outside]].
all:destruct(forwarded_binding _ _ _ _ _ _ w Code Forward Ptr H)as[At|Keep];tauto.
- repeat rewrite andb_true_iff in Check;destruct Check as((Outside & _) & _).
right;right;eapply excluded_body;[exact(proj1 commit_key_checked)|exact Code|eassumption|exact Outside].
- repeat rewrite andb_true_iff in Check;destruct Check as((_ & Keep) & Next).
right;left;split;[exact Next|].
unfold has_word,set_var,upd_locals;cbn[set_locals locals];rewrite(slot_update_unequal _ _ _ _ Keep);exact Ptr.
Qed.

Theorem modify_state_commit_journal_key {F}(en s:state 64 F)w:
code en=guest_table ->has_word en addr w ->reached commit en jset s ->has_word s key w.
Proof.
intros Code Ptr Visit.
assert(Flow:forall p z,reached commit en p z ->key_flow p z w).
{ intros p z R;induction R as[|p u q v Reach IH Step].
- right;left;exact(conj(proj1(proj2 commit_key_checked))Ptr).
- pose proof(path_code _ _ Code _ _ Reach)as C.
destruct IH as[(-> & _)|[(Follow & Same)|Excluded]].
+ right;right.
assert(Desc:journal_descendants=true)by exact(proj2(proj2(proj2(proj2(proj2 commit_key_checked))))).
revert Step Desc;cbn[journal_descendants function_body guestFn_jset];intros Step Desc.
apply andb_true_iff in Desc as(Outside & Suffix);inversion Step;subst;[|exact Suffix].
eapply excluded_body;[exact(proj1 commit_key_checked)|exact C|eassumption|exact Outside].
+ exact(address_flow_step p u q v w C Follow Same Step).
+ right;right;exact(exclusion_step _ _ (proj1 commit_key_checked) _ _ _ _ C Step Excluded). }
destruct(Flow _ _ Visit)as[(_ & Key)|[(Bad & _)|Bad]];[exact Key|discriminate Bad|discriminate Bad].
Qed.
End Qz1e67.

Module Qz1e68.
Import list.
Import pan_commonProps.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz8f2 Qz1393 Qzd57 Qzd41 Qzd4 Qz44f.
Open Scope N_scope.

Import alignment.
Import Qz118b Qzd64 Qz8b7 Qz114e Qz1157 Qz10e4 Qzed2 Qzc08 Qzc09 Qzc0c Qz1390 Qz10e3 Qzd5d Qz8c5 Qz116d Qz1144 Qzd5a Qzd5e Qz10e0 Qz10e1 Qz670 Qzcb7 Qz159.
Import Qze97 Qz1394 Qzd65.
Import Qz6a5 Qze9a Qze9b Qze9f Qz10c2 Qzc06 Qz1 Qze3 Qz18 Qz5 Qz3 Qze1 Qz81 Qz184 Qzd4 Qz378 Qz6a4.
Import Qz107e Qz114b Qz114a Qze99 Qzf0d Qzd52 Qzdcd Qz111f Qz6aa Qzd60 Qz6a8 Qzd5b Qz118d Qz1180.
Import Qz15bc Qz1c2f Qz15bf Qz1e5c.
Import Qz1e60 Qz1e5e Qz2ac Qz54 Qz17c9 Qz1e64 Qz17ca Qz15c3 Qz1e65 Qz1e66 Qz1e67 Qzdd3 Qz1e5d Qz673 Qzd62 Qz4a Qz4f.
Local Abbreviation commit:=(function_body guestFn_modify_state_commit).
Local Abbreviation jset:=(function_body guestFn_jset).
Definition commit_rows {F}(s:state 64 F)tx fence:=
storage_before s tx fence /\exists hp,heap_ptr_at s hp /\creation_account_row s tx hp.

Theorem registered_account_jset {F}(entry s t:state 64 F)bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns key rv:
let base:=add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
let reg:=fun st=>registered_heap st bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet) in
mapped entry ->reached commit entry jset s ->has_word entry(strlit "addr")key ->owned_query 20 owns key ->
(forall b len,base b len ->owns b len) ->reg s ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
w2n log+journal_bytes<=w2n arr+128 ->w2n log+journal_bytes<=floor ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->
FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)) ->
commit_rows s tx fence ->evaluate(jset,s)=(Some(panSem.Return rv),t) ->
commit_rows t tx fence /\reg t /\forall b len a,owns b len ->contained_word b len a ->
~(w2n log<=w2n a<w2n log+journal_bytes) ->memory t a=memory s a.
Proof.
intros base reg M At Addr Q Base R Before After IxLo FloorLo J Cap (Storage & hp & H & Account) Run.
pose proof(proj1 R)as(h & os & fs & ws0 & Ptr & _ & Max & BL & TL & MF & Ff & Fh & _ & Ts & _ & _ & _ & _ & _ & Bounds).
pose proof(eq_trans(eq_sym Ptr)H)as Equal;injection Equal as <-.
destruct(commit_jset_operands entry s tx (proj1 M) At Ts)as(tab & arg & val & _ & Slot & Tab & Key & Value).
pose proof(modify_state_commit_journal_key entry s key (proj1 M) Addr At)as K0.
change(has_word s(strlit "key")key)in K0;unfold has_word in K0,Key;rewrite K0 in Key;injection Key as <-.
pose proof(path_mapped _ _ _ _ M At)as Ms.
destruct(returning_jset_writer commit entry s t h log tab key val rv Ms H Max ltac:(pose proof(w2n_lt tx);lia) J Cap Tab K0 Value At Run)
as(en & fin & v & top & count & Visit & Exec & End & _ & T & K & V & Al & Span & _ & Names & Dom & Byte & Write).
assert(Jown:owns log journal_bytes)by(apply Base;left;left;left;right;right;right;left;right;auto).
assert(Top:heap_ptr_at en top)by(unfold heap_ptr_at;rewrite Names,!FLOOKUP_UPDATE;reflexivity).
assert(Nm:forall nm,List.In nm [strlit "bs";strlit "ts";strlit "bal_accounts";builder_index_name false] ->
FLOOKUP(globals en)nm=FLOOKUP(globals s)nm).
{ intros nm [<-|[<-|[<-|[<-|[]]]]];rewrite Names,!FLOOKUP_UPDATE;reflexivity. }
pose proof(journal_keeps_registered_heap s en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h top Ms R H Top Al Span Before After IxLo FloorLo Jown Nm Dom Byte Write)as Ren.
destruct(journal_keeps_creation_rows s en bs tx msg fence first owns h log h (proj1 R) H Jown After
(N.le_refl _) Storage Account (Nm _ (or_intror(or_introl eq_refl)))Dom Byte Write)as(Empty & Ready).
assert(TxWord:forall i,i<=64 ->gas_cell en tx i=gas_cell s tx i).
{ intros i Bound;unfold gas_cell;apply Write;rewrite frame_slot_offset by(pose proof(w2n_lt h);lia);lia. }
assert(Field:gas_cell en tx 16=Word tab)by(now rewrite TxWord by lia).
assert(Strong:strong_transaction_target en modified_account_spec tab).
{ apply(creation_account_destination en tx h tab Ready Field);intros hp P.
pose proof(eq_trans(eq_sym Top)P)as E;injection E as <-;lia. }
assert(Member:List.In modified_account_spec tx_rows)by(unfold modified_account_spec,tx_rows;cbn[List.In];tauto).
pose proof(path_mapped _ _ _ _ M Visit)as Me.
destruct(registered_transaction_published_set false en fin bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop modified_account_spec tab key val v owns
Base Me Ren Member Strong Field (proj1 Q)(proj2 Q) T K V Exec)as((hi & row & Hp & Address & New) & Rfin & Cells).
assert(Slots:forall i,i<=64 ->gas_cell fin tx i=gas_cell en tx i).
{ intros i Bound;unfold gas_cell;apply(Cells tx 72);[apply Base;left;left;right;auto|].
unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt h);lia);lia. }
assert(Sf:storage_before fin tx fence).
{ exact(creation_set_keeps_storage en fin bs tx msg fence first owns false modified_account_spec tab key val v (proj1 Ren) Member
ltac:(discriminate) Field Me T K V Exec Empty (Slots 32 ltac:(lia))). }
split.
- change(commit_rows(state_frame t)tx fence);rewrite End;split;[exact Sf|exists hi;split;[exact Hp|exists row;split;[|exact New]]].
change(gas_cell fin tx 16=Word(table_address row));rewrite Slots by lia;congruence.
- split;[exact(registered_message_frame fin t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ End Rfin)|].
intros b len a O Cell Away;change(memory(state_frame t)a=memory s a);rewrite End.
exact(eq_trans(Cells b len a O Cell)(Write a ltac:(destruct Cell;pose proof(Bounds b len O);lia)Away)).
Qed.
End Qz1e68.

Module Qz1e69.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qz3 Qz17c Qze78 Qz81 Qz5.

Local Abbreviation commit := (function_body guestFn_modify_state_commit).
Local Abbreviation clear_storage := (function_body guestFn_destroy_storage).
Local Abbreviation move := (function_body guestFn_move_ether).

Definition transfer_table_bindings:=List.map strlit ["bs";"ts";"sk_buf";"journal";"journal_cap"].

Local Definition all_callees p:=call_closure 5000 [](Qze78.callees p).
Local Definition commit_names:=Eval vm_compute in all_callees commit.
Local Definition clear_names:=Eval vm_compute in all_callees clear_storage.
Local Definition move_names:=Eval vm_compute in all_callees move.

Local Definition preserve_binding p allowed key:=
forallb(Qz17c.entry_ok key allowed)(functions guestAst) &&
keeps_key key allowed p.
Local Definition preserve_transfer_bindings p (names:list funname):=
forallb(preserve_binding p(fun f=>existsb(fun k=>bool_decide(k=f))names))transfer_table_bindings.

Local Example transfer_bindings_checked:
preserve_transfer_bindings commit commit_names=true /\
preserve_transfer_bindings clear_storage clear_names=true /\
preserve_transfer_bindings move move_names=true.
Proof. vm_compute;repeat split;reflexivity. Qed.

Local Opaque guest_table commit_names clear_names move_names.
Local Opaque functions keeps_key Qz17c.entry_ok forallb.

Local Lemma checked_transfer_binding {F}(en s:state 64 F)root site names key:
preserve_transfer_bindings root names=true ->code en=guest_table ->reached root en site s ->
List.In key transfer_table_bindings ->FLOOKUP(globals s)key=FLOOKUP(globals en)key.
Proof.
intros Checked Code Visit Key;unfold preserve_transfer_bindings in Checked.
apply forallb_forall with(x:=key)in Checked;[|exact Key].
apply andb_true_iff in Checked as[Closed Keeps].
exact(proj2(reached_keeps_key _ _ Closed _ _ _ _ Code Keeps Visit)).
Qed.

Theorem transfer_table_bindings_at_reached {F}(en s:state 64 F)root site:
(root=commit \/root=clear_storage \/root=move) ->
code en=guest_table ->reached root en site s ->
forall key,List.In key transfer_table_bindings ->
FLOOKUP(globals s)key=FLOOKUP(globals en)key.
Proof.
intros Scope Code Visit key Key;destruct transfer_bindings_checked as(C & D & M).
destruct Scope as[->|[->| ->]].
- exact(checked_transfer_binding en s commit site commit_names key C Code Visit Key).
- exact(checked_transfer_binding en s clear_storage site clear_names key D Code Visit Key).
- exact(checked_transfer_binding en s move site move_names key M Code Visit Key).
Qed.
End Qz1e69.

Module Qz1e6a.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import Parameters.
Import Qzd4 Qz3 Qz1e66 Qz1 Qzd52 Qz18 Qzc0c Qz2ac Qz54 Qz81 Qzeff Qz1382 Qze97 Qz129c Qz5 Qzc08 Qz6a5 Qz159 Qz8c5 Qz4f.

Open Scope N_scope.

Local Abbreviation commit := (function_body guestFn_modify_state_commit).
Local Abbreviation journal_set := (function_body guestFn_jset).
Local Abbreviation table_set := (function_body guestFn_htab_set).
Local Definition committed_account_row:=Build_record_table 16 20 24 32.

Theorem commit_jset_reaches_account_setter {F}(en s t:state 64 F)
bs pl rows n bo arr tx log builder msg fence first ret:
let R:=fun st=>runtime_message_tables st bs pl rows n bo arr tx log builder msg fence first in
mapped en ->R s ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->
FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)) ->
reached commit en journal_set s ->
evaluate(journal_set,s)=(Some(panSem.Return ret),t) ->
exists inside last v hp row key value,
reached commit en table_set inside /\evaluate(table_set,inside)=(Some(panSem.Return v),last) /\
state_frame t=state_frame last /\R inside /\reusable_instance_ready inside hp row /\
heap_ptr_at inside hp /\w2n hp<=w2n heap_limit /\
gas_cell inside tx 16=Word(table_address row) /\
has_word inside(strlit "t")(table_address row) /\has_word inside(strlit "key")key /\
has_word inside(strlit "value")value /\
(forall a,w2n heap_limit<=w2n a ->memory inside a=memory s a).
Proof.
intros R Map Layout Before After Log Cap Visit Run.
pose proof Layout as(h & past & fresh & warm & Ptr & Al & Fit & Bs & Tx & Fence & Msg & First & Block & Ts & _).
destruct(commit_jset_operands en s tx (proj1 Map)Visit Ts)as(tab & key & value & _ & Field & T & K & V).
destruct(runtime_jset_prepares_table_store commit en s t bs pl rows n bo arr tx log builder msg fence first
tab key value ret Map Layout Before After Log Cap T K V Visit Run)
as(inside & last & v & Seen & Eval & End & Live & Table & Key & Value & Old & High).
pose proof(eq_trans(Old 16 ltac:(lia))Field)as Fld.
destruct(runtime_transaction_field_row inside bs pl rows n bo arr tx log builder msg fence first
committed_account_row tab Live ltac:(unfold committed_account_row;cbn[tx_rows List.In];tauto)Fld)
as(hp & row & Hp & Hi & Address & _ & Ready & Apart).
subst tab;exists inside,last,v,hp,row,key,value;repeat first[assumption|split].
Qed.

Theorem returning_commit_jset_keeps_high_cell {F}(en s t:state 64 F)
bs pl rows n bo arr tx log builder msg fence first ret a:
mapped en ->runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->
FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)) ->
reached commit en journal_set s ->
evaluate(journal_set,s)=(Some(panSem.Return ret),t) ->scratchStart<=w2n a ->
memory t a=memory s a.
Proof.
intros Map Layout Before After Log Cap Visit Run High.
destruct(commit_jset_reaches_account_setter en s t bs pl rows n bo arr tx log builder msg fence first
ret Map Layout Before After Log Cap Visit Run)
as(inside & last & v & hp & row & key & value & Seen & Eval & End & _ & Ready & Heap & Fit & _
& Table & Key & Value & Older).
change(memory(state_frame t)a=memory s a);rewrite End.
change(memory last a=memory s a).
rewrite(reusable_set_high inside last hp row key value v Ready Heap Fit
(path_mapped _ _ _ _ Map Seen)Table Key Value Eval a High).
exact(Older a High).
Qed.
End Qz1e6a.

Module Qz1e6b.
Import list.
Import pan_commonProps.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz8f2 Qz1393 Qzd57 Qzd41 Qzd4 Qz44f.
Open Scope N_scope.

Import alignment.
Import Qz118b Qzd64 Qz8b7 Qz114e Qz1157 Qz10e4 Qzed2 Qzc08 Qzc09 Qzc0c Qz1390 Qz10e3 Qzd5d Qz8c5 Qz116d Qz1144 Qzd5a Qzd5e Qz10e0 Qz10e1 Qz670 Qzcb7 Qz159.
Import Qze97 Qz1394 Qzd65.
Import Qz6a5 Qze9a Qze9b Qze9f Qz10c2 Qzc06 Qz1 Qze3 Qz18 Qz5 Qz3 Qze1 Qz81 Qz184 Qzd4 Qz378 Qz6a4.
Import Qz107e Qz114b Qz114a Qze99 Qzf0d Qzd52 Qzdcd Qz111f Qz6aa Qzd60 Qz6a8 Qzd5b Qz118d Qz1180.
Import Qz15bc Qz1c2f Qz15bf Qz1e5c.
Import Qz1e60 Qz1e5e Qz2ac Qz54 Qz17c9 Qz1e64 Qz17ca Qz15c3 Qz1e65 Qz1e66 Qz1e67 Qzdd3 Qz1e5d Qz673 Qzd62 Qz4a Qz4f.
Import panLang.
Import Qz1e68 Qz4f5 Qz64f Qz1e69 Qzd6a Qz55 Qzddd Qz4a.
Local Abbreviation commit:=(function_body guestFn_modify_state_commit).
Local Abbreviation jset:=(function_body guestFn_jset).
Local Abbreviation clear_storage:=(function_body guestFn_destroy_storage).
Local Definition commit_writer f:=bool_decide(f=strlit "jset")||bool_decide(f=strlit "destroy_storage").
Local Fixpoint indexed_commit_callee(fuel:nat)(f:funname):bool:=
commit_writer f||arithmetic_reader 10 f||
match fuel with
| O=>false
| S k=>match FLOOKUP guest_table f with
| Some(_,(p,_))=>checked_frame_control(fun _=>false)(indexed_commit_callee k)p
| None=>false
end
end.

Local Example commit_control:
checked_frame_control(fun _=>false)(indexed_commit_callee 4)commit=true.
Proof. vm_compute;reflexivity. Qed.

Local Example commit_writer_decls:
FLOOKUP guest_table(strlit "jset")=Some(
[(strlit "t",One);(strlit "key",One);(strlit "value",One)],(jset,One)) /\
FLOOKUP guest_table(strlit "destroy_storage")=Some([(strlit "addr",One)],(clear_storage,One)).
Proof. vm_compute;split;reflexivity. Qed.

Local Opaque evaluate guest_table arithmetic_reader.


Theorem observed_commit_return {F}(en t:state 64 F)(P:state 64 F->Prop) ret:
mapped en ->evaluate(commit,en)=(Some(panSem.Return ret),t) ->
(forall s z,state_frame z=state_frame s ->P s ->P z) ->
(forall s z,mapped s ->memory_globals z=memory_globals s ->memaddrs z=memaddrs s ->be z=be s ->P s ->P z) ->
(forall b u v value,(b=jset \/b=clear_storage) ->reached commit en b u ->
evaluate(b,u)=(Some(panSem.Return value),v) ->P u ->P v) ->
P en ->P t.
Proof.
intros Map Run Lift Same Step Start;pose proof(proj1 Map)as Code.
assert(Writers:returning_frame_calls commit en P commit_writer).
{ intros f vs body ls rt Check Lookup u v value Visit Eval Inv.
apply(Lift v (state_frame v)eq_refl).
unfold commit_writer in Check;apply orb_true_iff in Check as[Write|Destroy].
- apply bool_decide_spec in Write;subst f;unfold lookup_code in Lookup;rewrite(proj1 commit_writer_decls)in Lookup.
destruct(_ && _)%bool in Lookup;[injection Lookup as <- _ _|discriminate Lookup].
exact(Step jset u v value(or_introl eq_refl) Visit Eval(Lift (state_frame u)u eq_refl Inv)).
- apply bool_decide_spec in Destroy;subst f;unfold lookup_code in Lookup;rewrite(proj2 commit_writer_decls)in Lookup.
destruct(_ && _)%bool in Lookup;[injection Lookup as <- _ _|discriminate Lookup].
exact(Step clear_storage u v value(or_intror eq_refl) Visit Eval(Lift (state_frame u)u eq_refl Inv)). }
assert(Callees:forall fuel,returning_frame_calls commit en P(indexed_commit_callee fuel)).
{ induction fuel as[|fuel IH];intros f vs body ls rt Check Lookup u v value Visit Eval Inv;
cbn[indexed_commit_callee]in Check;
repeat rewrite orb_true_iff in Check;destruct Check as[[Write|Pure]|Nested].
all:try solve[exact(Writers f vs body ls rt Write Lookup u v value Visit Eval Inv)].
all:try solve[
pose proof(path_code _ _ Code _ _ Visit)as C;
destruct(evaluate_invariants _ _ _ _ Eval)as(D & _ & B & _);
apply(Lift v (state_frame v)eq_refl);exact(Same u v (path_mapped _ _ _ _ Map Visit)
(@arithmetic_reader_sound F 10 f Pure vs body ls rt Lookup u v _ C Eval)D B (Lift (state_frame u)u eq_refl Inv))].
- discriminate Nested.
- unfold lookup_code in Lookup;destruct(FLOOKUP guest_table f)as[[ps [p sh]]|]eqn:Decl;[|discriminate Lookup].
lazymatch type of Lookup with context[if ?guard then _ else _]=>destruct guard in Lookup end;
[injection Lookup as <- _ _|discriminate Lookup].
exact(checked_normal_frame_control commit en P Code(fun _=>false)(indexed_commit_callee fuel)
IH ltac:(intros p' Impossible;discriminate Impossible)p Nested u v _ Visit Eval Logic.I Inv). }
apply(Lift (state_frame t)t eq_refl).
exact(checked_normal_frame_control commit en P Code(fun _=>false)(indexed_commit_callee 4)
(Callees 4%nat)ltac:(intros p Impossible;discriminate Impossible)commit commit_control en t _
(reached_root _ _)Run Logic.I (Lift en (state_frame en)eq_refl Start)).
Qed.

Import Qz1e6a Qz1659.
Theorem registered_regular_commit_cells {F}(en t:state 64 F)bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns (watch:word64->Prop) key ret:
let base:=add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
let reg:=fun st=>registered_heap st bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet) in
mapped en ->has_word en(strlit "addr")key ->owned_query 20 owns key ->
(forall b len,base b len ->owns b len) ->w2n msg+176<=w2n packet ->
(forall a,watch a ->scratchStart<=w2n a \/exists b len,owns b len /\contained_word b len a) ->
(forall a,watch a ->~(w2n log<=w2n a<w2n log+journal_bytes)) ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
w2n log+journal_bytes<=w2n arr+128 ->w2n log+journal_bytes<=floor ->
FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) ->
FLOOKUP(globals en)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)) ->
reg en ->commit_rows en tx fence ->evaluate(commit,en)=(Some(panSem.Return ret),t) ->
commit_rows t tx fence /\reg t /\forall a,watch a ->memory t a=memory en a.
Proof.
intros base reg Map Key Q Base Room Cover Away Before After IxLo FloorLo J Cap Init Rows Run.
pose proof(proj1 Map)as Code.
assert(Owned:owns packet(w2n stop-w2n packet))by(apply Base;right;auto).
set(P:=fun s:state 64 F=>commit_rows s tx fence /\reg s /\forall a,watch a ->memory s a=memory en a).
assert(Lift:forall s z,state_frame z=state_frame s ->P s ->P z).
{ intros s z E (C & R & W);split;[change(commit_rows(state_frame z)tx fence);now rewrite E|split].
- exact(registered_message_frame s z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ E R).
- intros a A;exact(eq_trans(f_equal(fun st=>memory st a)E)(W a A)). }
assert(Same:forall s z,mapped s ->memory_globals z=memory_globals s ->memaddrs z=memaddrs s ->be z=be s ->P s ->P z).
{ intros s z Ms Data Dom Byte ((S & hp & H & A) & R & W).
pose proof(f_equal fst Data:memory z=memory s)as Mem;pose proof(f_equal snd Data:globals z=globals s)as Gl.
pose proof(proj1 R)as(h & os & fs & ws0 & Ptr & Al & Max & _).
assert(Fr:table_heap_frame s z h h).
{ constructor;[exact Ptr|unfold heap_ptr_at;now rewrite Gl|exact Al|exact(conj(N.le_refl _)Max)|now rewrite Gl|now rewrite Gl|exact Dom|exact Byte|intros;now rewrite Mem]. }
split;[split|split].
- apply(carried_storage_before s z tx fence S Dom);[now rewrite Gl|intros;now rewrite Mem].
- exists hp;split;[unfold heap_ptr_at;now rewrite Gl|].
apply(creation_account_row_frame s z tx hp A Dom Byte);[unfold gas_cell;now rewrite Mem|intros;now rewrite Mem].
- refine(registered_table_heap_frame s z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h h Ms R Owned Room Fr _ _);now rewrite Gl.
- intros a Wa;rewrite Mem;exact(W a Wa). }
assert(Writers:forall b u v value,(b=jset \/b=clear_storage) ->reached commit en b u ->
evaluate(b,u)=(Some(panSem.Return value),v) ->P u ->P v).
{ intros body u v value Kind Visit Eval (C & R & W).
pose proof(path_mapped _ _ _ _ Map Visit)as Mu.
destruct Kind as[->| ->].
- pose proof(transfer_table_bindings_at_reached en u commit jset (or_introl eq_refl) Code Visit)as Bind.
destruct(registered_account_jset en u v bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns key value
Map Visit Key Q Base R Before After IxLo FloorLo ltac:(rewrite Bind;[exact J|cbn[transfer_table_bindings List.map List.In];tauto])
ltac:(rewrite Bind;[exact Cap|cbn[transfer_table_bindings List.map List.In];tauto]) C Eval)as(C1 & R1 & Kept).
split;[exact C1|split;[exact R1|intros a Wa]];transitivity(memory u a);[|exact(W a Wa)].
destruct(Cover a Wa)as[High|(b & len & O & Fit)];[|exact(Kept b len a O Fit (Away a Wa))].
refine(returning_commit_jset_keeps_high_cell en u v bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first value a
Map _ Before After _ _ Visit Eval High).
+ exact(runtime_table_restriction u bs tx msg fence first owns _ (fun b len B=>Base b len(or_introl B))(proj1 R)).
+ rewrite Bind;[exact J|cbn[transfer_table_bindings List.map List.In];tauto].
+ rewrite Bind;[exact Cap|cbn[transfer_table_bindings List.map List.In];tauto].
- pose proof(destroy_storage_empty_frame u v value Mu (storage_before_empty u tx fence(proj1 C)) Eval)as Data.
destruct(evaluate_invariants _ _ _ _ Eval)as(D & _ & B & _);exact(Same u v Mu Data D B (conj C(conj R W))). }
exact(observed_commit_return en t P ret Map Run Lift Same Writers (conj Rows(conj Init(fun _ _=>eq_refl)))).
Qed.

Theorem registered_regular_commit {F}(en t:state 64 F)bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns (watch:word64->Prop) key ret:
let base:=add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
let reg:=fun st=>registered_heap st bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet) in
mapped en ->has_word en(strlit "addr")key ->owned_query 20 owns key ->
(forall b len,base b len ->owns b len) ->w2n msg+176<=w2n packet ->
(forall a,watch a ->exists b len,owns b len /\contained_word b len a) ->
(forall a,watch a ->~(w2n log<=w2n a<w2n log+journal_bytes)) ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
w2n log+journal_bytes<=w2n arr+128 ->w2n log+journal_bytes<=floor ->
FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) ->
FLOOKUP(globals en)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)) ->
reg en ->commit_rows en tx fence ->evaluate(commit,en)=(Some(panSem.Return ret),t) ->
commit_rows t tx fence /\reg t /\forall a,watch a ->memory t a=memory en a.
Proof.
intros base reg M Key Query Included Room Cover.
exact(registered_regular_commit_cells en t bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns watch key ret
M Key Query Included Room (fun a W=>or_intror(Cover a W))).
Qed.
End Qz1e6b.

Module Qz1e6c.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qz382 Qzd77 Qzd76 Qz381 Qz4a2 Qz3b3 Qz4a1 Qzdc3 Qz1003 Qz1397 Qz895 Qz3ba Qz3b8 Qze0 Qz1c6 Qzc3 Qz173 Qz1c7 Qz159 Qzddd Qz107e Qzd7f Qz8b8 Qz1da Qzf0 Qz891 Qzd4 Qz7ca Qz1 Qz2ac Qz4a Qz63 Qz4f Qz18 Qz1e Qz5 Qz3 Qz81 Qze1 Qze3 Qz54.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qz15c2 Qz15c3 Qzf0d Qz15bc Qzd62.

Import Qz1399 Qz381 Qzdf6 Qz139a Qz670 Qzd66 Qzd65 Qz118e Qz8b7 Qz139d ProtectedGlobal Qz17c Qz2b5 Qz159 Qz4f Qz1 Qz4a Qz18 Qz1e Qz5 Qz3 Qz81 Qze1.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qz1395 Qzf0d Qz1394 Qz139e.
Import Qz15be Qz3b2 Qz2c2.

Example collision_catalog_keys:
forallb(fun k=>call_global_check k(preserves_key k 5)collision_stores)startup_catalog_keys=true.
Proof. vm_compute;reflexivity. Qed.

Theorem collision_keeps_registered_packet {F}(s t:state 64 F) packet rv bs pl rows n bo arr tx log buf ws dir floor msg fence first owns bytes:
owns packet bytes ->96<=bytes ->mapped s ->has_word s(strlit "out")packet ->
empty_word s ->w2n msg+176<=w2n packet ->
runtime_tables_owning s bs tx msg fence first owns ->
runtime_registered_packet s bs pl rows n bo arr tx log buf ws dir floor packet bytes ->
evaluate(collision_stores,s)=(Some(panSem.Return rv),t) ->
runtime_tables_owning t bs tx msg fence first owns /\
runtime_registered_packet t bs pl rows n bo arr tx log buf ws dir floor packet bytes /\
forall a,w2n a+8<=w2n packet ->memory t a=memory s a.
Proof.
intros Owned End M Out Empty AfterMsg Tables Catalog Run.
pose proof Tables as(hp & os & fs & warm & Ptr & Align & High & BsEnd & TxEnd & Fence & _ & FirstEnd & _ & _ & _ & _ & _ & _ & _ & Bounds).
assert(Keys:forall k,List.In k startup_catalog_keys ->FLOOKUP(globals t)k=FLOOKUP(globals s)k).
{ intros k K;pose proof collision_catalog_keys as Check;rewrite forallb_forall in Check.
exact(full_globals_sound k _ (preserves_key_sound k 5) collision_stores (Check k K) s t _ (proj1 M) Run). }
assert(Top:heap_ptr_at t hp)by(unfold heap_ptr_at;rewrite Keys by(cbn;tauto);exact Ptr).
destruct(evaluate_invariants _ _ _ _ Run)as(Domain & _ & Byte & _).
pose proof(proj2(proj2(Bounds packet bytes Owned)))as Region.
assert(Keep:forall a,w2n a+8<=w2n hp ->(w2n a+8<=w2n packet \/w2n packet+96<=w2n a) ->
memory t a=memory s a).
{ rewrite collision_writes in Run.
assert(Fields:forall d e,List.In(d,e)collision_rows ->scalar_field [] e).
{ intros d e I;cbn[collision_rows List.In]in I;repeat destruct I as[E|I];try contradiction;injection E as <- <-;reflexivity. }
destruct(output_scalar_writes collision_rows s t packet rv Out Empty Fields Run)as(_ & Away).
intros a Upper Apart;apply Away;intros d e I Eq;subst a.
assert(Off:d=32 \/d=56 \/d=64 \/d=40).
{ cbn[collision_rows List.In]in I;repeat destruct I as[E|I];try contradiction;injection E as <- <-;auto. }
rewrite frame_slot_offset in Apart by(pose proof(w2n_lt hp);lia);lia. }
assert(Same:forall a,w2n a+8<=w2n hp ->(w2n a+8<=w2n packet \/w2n packet+bytes<=w2n a) ->memory t a=memory s a).
{ intros a Fit Apart;apply Keep;[exact Fit|destruct Apart;[left|right];lia]. }
split.
- refine(reserved_tables_across_packet s t bs tx msg fence first hp hp owns packet bytes Tables Ptr Top Align (conj(N.le_refl _)High) AfterMsg Owned _ _ Domain Byte Same);apply Keys;cbn;tauto.
- split.
+ refine(packet_edits_keep_registration s t bs pl rows n bo arr tx log buf ws dir floor hp hp msg fence first owns packet bytes M Catalog Ptr Top (N.le_refl _)Tables Owned AfterMsg _ _ Domain Byte Same);apply Keys;cbn;tauto.
+ intros a Small;apply Keep;[lia|now left].
Qed.
End Qz1e6c.

Module Qz1e6d.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.

Import Ast.
Import Parameters.
Import Qz382 Qzd77 Qzd76 Qz381 Qz4a2 Qz3b3 Qz4a1 Qzdc3 Qz1003 Qz1397 Qz895 Qz3ba Qz3b8 Qze0 Qz1c6 Qzc3 Qz173 Qz1c7 Qz159 Qzddd Qz107e Qzd7f Qz8b8 Qz1da Qzf0 Qz891 Qzd4 Qz7ca Qz1 Qz2ac Qz4a Qz63 Qz4f Qz18 Qz1e Qz5 Qz3 Qz81 Qze1 Qze3 Qz54.
Open Scope N_scope.
Local Opaque evaluate guest_table.


Import Qz2ef Qz4fd Qz3b2 Qz2c2 Qz40 Qz67 Qz323 Qz894 Qz380 Qz56 Qz9a.

Local Opaque collision_guard create_branch collision_stores route_site frame_results guestAst.
Lemma selected_if_run {F}(s:state 64 F)g w p q:eval s g=Some(ValWord w) ->
evaluate(If g p q,s)=evaluate(if negb(bool_decide(w=n2w 0))then p else q,s).
Proof. intro G;rewrite(evaluate_eqn(If _ _ _));cbn[evaluate_body];rewrite G;cbn[ValWord];destruct(bool_decide(w=n2w 0));reflexivity. Qed.

Section Creation.
Context {F:Type}(s:state 64 F)(packet:word 64)(P:state 64 F->Prop).
Hypothesis Frame:forall u v,state_frame v=state_frame u ->P u ->P v.
Hypothesis M:mapped s.
Hypothesis Out:has_word s(strlit "out")packet.

Theorem creation_branch_layout_between_calls (Q:state 64 F->Prop) t r:
(forall u v,state_frame v=state_frame u ->Q u ->Q v) ->
evaluate(create_branch,s)=(r,t) ->finishes r ->P s ->
(forall ls rt mid val,let en:=set_locals ls(dec_clock s)in
Qz81.entry_call s(strlit "account_deployable")deploy_arguments (function_body guestFn_account_deployable)ls rt ->
reached create_branch s (function_body guestFn_account_deployable)en ->
evaluate(function_body guestFn_account_deployable,en)=(Some(panSem.Return val),mid) ->
clock t<=clock mid ->P en ->P mid /\Q mid /\empty_word mid) ->
(forall en mid val,reached create_branch s (function_body guestFn_process_create_message)en ->
evaluate(function_body guestFn_process_create_message,en)=(Some(panSem.Return val),mid) ->
clock t<=clock mid ->(forall ptr,has_word s(strlit "msg")ptr ->has_word en(strlit "msg")ptr) ->Q en ->P en ->P mid) ->
(forall en mid val,reached create_branch s collision_stores en ->has_word en(strlit "out")packet ->
empty_word en ->evaluate(collision_stores,en)=(Some(panSem.Return val),mid) ->P en ->P mid) ->
P t /\(r=None ->has_word t(strlit "out")packet).
Proof.
intros FrameQ Run Good Initial Deploy Create Collision;pose proof Run as Orig;rewrite creation_shape in Run.
set(tail:=Seq(If collision_guard collision_stores Skip)creation_call)in *.
assert(Split:exists vs pc ls rt val mid last,
extra.OPT_MMAP(eval s)deploy_arguments=Some vs /\lookup_code(code s)(strlit "account_deployable")vs=Some(pc,(ls,rt)) /\
evaluate(pc,set_locals ls(dec_clock s))=(Some(panSem.Return val),mid) /\
evaluate(tail,set_var(strlit "dep")val(set_locals(locals s)mid))=(r,last) /\t=leave_local s last(strlit "dep")).
{ destruct Good as[->|(v & ->)];[exact(normal_bind _ _ _ _ _ _ _ Run)|exact(returned_bind_state _ _ _ _ _ _ _ _ Run)]. }
destruct Split as(vs & pc & ls & rt & val & mid & last & Args & Look & Body & Tail & ->).
assert(Fn:FLOOKUP guest_table(strlit "account_deployable")=Some([(strlit "addr",One)],(function_body guestFn_account_deployable,One)))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ (proj1 M) Fn Look)as ->.
set(en:=set_locals ls(dec_clock s))in *;set(after:=set_var(strlit "dep")val(set_locals(locals s)mid))in *.
assert(Clock:clock s<>0 /\shape_of val=One /\shape_of val=rt).
{ rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite Args,Look in Run;destruct(clock s=?0)eqn:Tick.
- destruct Good as[->|(v & ->)];discriminate Run.
- rewrite fix_clock_evaluate in Run;fold en in Run;rewrite Body in Run;destruct(_ && _)%bool eqn:B in Run.
+ apply andb_true_iff in B as(A & B);apply bool_decide_spec in A,B;apply N.eqb_neq in Tick;auto.
+ destruct Good as[->|(v & ->)];discriminate Run. }
destruct Clock as(Tick & Sh & Shape).
assert(Enter:Qz81.entry_call s(strlit "account_deployable")deploy_arguments (function_body guestFn_account_deployable)ls rt)
by(exists vs;auto).
assert(At:reached create_branch s (function_body guestFn_account_deployable)en)by(rewrite creation_shape;eapply reached_child;[apply reached_root|eapply bound_run;exact Enter]).
assert(Cont:reached create_branch s tail after)by(rewrite creation_shape;eapply reached_child;[apply reached_root|eapply continuation_run;eassumption]).
pose proof(reached_return_time _ _ _ _ At)as Time;rewrite Orig,Body in Time;cbn[snd]in Time.
destruct(Deploy ls rt mid val Enter At Body Time (Frame s en eq_refl Initial))as(Ok & Between & Empty).
assert(Pa:P after)by(exact(Frame mid after eq_refl Ok)).
assert(Oa:has_word after(strlit "out")packet)by(unfold after,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Out).
assert(Sel:reached create_branch s(If collision_guard collision_stores Skip)after)
by(eapply reached_child;[exact Cont|apply seq_left_run]).
unfold tail in Tail;rewrite evaluate_eqn in Tail;cbn[evaluate_body]in Tail;rewrite fix_clock_evaluate in Tail.
set(cond:=If collision_guard collision_stores Skip).
assert(Guard:exists w,eval after collision_guard=Some(ValWord w)).
{ rewrite(evaluate_eqn(If _ _ _))in Tail;cbn[evaluate_body]in Tail.
destruct(eval after collision_guard)as[[[w]| |]|]eqn:G;[exists w;reflexivity|..];destruct Good as[->|(v & ->)];discriminate Tail. }
destruct Guard as(w & G).
assert(IfRun:evaluate(cond,after)=evaluate(if negb(bool_decide(w=n2w 0))then collision_stores else Skip,after))
by(exact(selected_if_run after collision_guard w collision_stores Skip G)).
fold cond in Tail;rewrite IfRun in Tail.
destruct(negb(bool_decide(w=n2w 0)))eqn:Arm.
- assert(Here:reached create_branch s collision_stores after)
by(pose proof(branch_run collision_guard collision_stores Skip after w G)as Edge;rewrite Arm in Edge;eapply reached_child;eassumption).
destruct(evaluate(collision_stores,after))as[[res|]z]eqn:Writes.
+ injection Tail as <- <-;destruct Good as[Bad|(v & E)];[discriminate Bad|injection E as ->].
split;[exact(Frame z (leave_local s z(strlit "dep")) eq_refl (Collision after z v Here Oa Empty Writes Pa))|discriminate].
+ exfalso;exact(ends_path_sound collision_stores eq_refl after z Writes).
- rewrite(evaluate_eqn Skip)in Tail;cbn[evaluate_body]in Tail.
destruct Good as[->|(v & ->)];[|exfalso;exact(falls_through_sound creation_call eq_refl _ _ _ Tail)].
assert(SkipRun:evaluate(cond,after)=(None,after))by(rewrite IfRun,evaluate_eqn;reflexivity).
assert(Call:reached create_branch s creation_call after)by(eapply reached_child;[exact Cont|apply seq_right_run;exact SkipRun]).
destruct(assignment_call _ _ _ _ _ Tail)as(args & b & env & sh & value & z & A & L & B & ->).
assert(D:FLOOKUP guest_table(strlit "process_create_message")=Some([(strlit "msg",One)],(function_body guestFn_process_create_message,One)))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ (proj1(path_mapped _ _ _ _ M Call)) D L)as ->.
set(child:=set_locals env(dec_clock after))in *.
assert(Here:reached create_branch s (function_body guestFn_process_create_message)child)
by(eapply reached_child;[exact Call|unfold creation_call,child;eapply called_run;exists args;exact(conj A(conj L(assigned_call_clock _ _ _ _ _ Tail)))]).
pose proof(reached_return_time _ _ _ _ Here)as End;rewrite Orig,B in End;cbn[snd]in End.
assert(ChildMsg:forall ptr,has_word s(strlit "msg")ptr ->has_word child(strlit "msg")ptr).
{ intros ptr Named.
assert(N:has_word after(strlit "msg")ptr)by(unfold after,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Named).
pose proof L as Lookup;rewrite(path_code _ _ (proj1 M) _ _ Call)in Lookup.
destruct(Qz2ef.unary_entry_value _ _ _ _ _ _ _ _ D Lookup)as(m & -> & ChildLocal & _).
change(extra.OPT_MMAP(eval after)[Var Local(strlit "msg")]=Some[ValWord m])in A.
cbn[extra.OPT_MMAP eval]in A;unfold has_word in N;rewrite N in A;injection A as ->;exact ChildLocal. }
split;[exact(Frame z (leave_local s(set_var(strlit "frame")value(set_locals(locals after)z))(strlit "dep")) eq_refl (Create child z value Here B End ChildMsg (FrameQ mid child eq_refl Between) (Frame after child eq_refl Pa)))|].
intros _;apply leave_word;[discriminate|];unfold has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Oa.
Qed.







End Creation.

Lemma creation_selection {F}(s t:state 64 F)msg rv:
has_word s(strlit "msg")msg ->gas_cell s msg 24=Word(n2w 0) ->
evaluate(route_site,s)=(Some(panSem.Return rv),t) ->eval s route_guard=Some(ValWord(n2w 1)).
Proof.
intros Msg Cell Run;rewrite(proj2 wrapper_route),evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
rewrite(evaluate_eqn(If _ _ _))in Run;cbn[evaluate_body]in Run.
destruct(eval s route_guard)as[[[w]| |]|]eqn:G;try discriminate Run.
change(eval s(Cmp asm.Equal message_target_load(Const(n2w 0)))=Some(ValWord w))in G;cbn[eval]in G.
destruct(eval s message_target_load)as[[[v]| |]|]eqn:V;try discriminate G.
destruct(frame_operand_cell s _ 24 v V)as(m & Ptr & Read);unfold has_word in Msg,Ptr;rewrite Msg in Ptr;injection Ptr as <-.
rewrite Cell in Read;injection Read as <-;exact(eq_sym G).
Qed.

Theorem creation_route_layout {F}(s t:state 64 F)rv msg packet(P:state 64 F->Prop):
mapped s ->has_word s(strlit "out")packet ->has_word s(strlit "msg")msg ->gas_cell s msg 24=Word(n2w 0) ->
evaluate(route_site,s)=(Some(panSem.Return rv),t) ->P s ->
(forall r mid,evaluate(create_branch,s)=(r,mid) ->finishes r ->clock t<=clock mid ->
P mid /\(r=None ->has_word mid(strlit "out")packet)) ->
(forall post,reached route_site s frame_results post ->evaluate(frame_results,post)=(Some(panSem.Return rv),t) ->
has_word post(strlit "out")packet ->P post ->P t) ->P t.
Proof.
intros M Out Msg Zero Run Start Branch Results.
pose proof(creation_selection s t msg rv Msg Zero Run)as Guard.
set(sel:=If route_guard create_branch process_call).
assert(Call:evaluate(sel,s)=evaluate(create_branch,s))by(unfold sel;rewrite evaluate_eqn;cbn[evaluate_body];now rewrite Guard).
pose proof Run as Whole;rewrite(proj2 wrapper_route)in Whole;change(evaluate(Seq sel frame_results,s)=(Some(panSem.Return rv),t))in Whole.
rewrite evaluate_eqn in Whole;cbn[evaluate_body]in Whole;rewrite fix_clock_evaluate,Call in Whole.
destruct(evaluate(create_branch,s))as[[r|]mid]eqn:E.
- injection Whole as -> ->;exact(proj1(Branch _ t eq_refl (or_intror(ex_intro _ rv eq_refl)) (N.le_refl _))).
- assert(At:reached route_site s frame_results mid)by(rewrite(proj2 wrapper_route);eapply reached_child;[apply reached_root|apply seq_right_run;exact Call]).
destruct(Branch _ mid eq_refl (or_introl eq_refl) (evaluate_clock _ _ _ _ Whole))as(Live & O).
exact(Results mid At Whole (O eq_refl) Live).
Qed.
End Qz1e6d.

Module Qz1e6e.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Parameters.
Import Qz1e Qze1 Qze3 Qz54 Qz1 Qz382 Qz175 Qz164a Qz1d27 Qz1659 Qz1d28 Qzd65 Qzf0d Qzd66 Qzd62 Qz3b3 Qz4a2 Qz8b7 Qz13ac Qz118e Qz15bc Qz1394 Qz140e Qzd57 Qzd5d Qzd4f Qzd5e Qz378 Qzddd Qz159 Qz81 Qz8f2 Qzd52 Qzd4 Qz1656 Qz1615 Qzccc Qz1da Qz1393.
Import Qz1620 Qz4a Qz6ac Qz8b8 Qz23 Qzf7.
Import Qz18 Qz2ac Qz173 Qz4f Qz5fa.
Import Qz1d29 Qz15c3.
Import Qz3 Qz1d2a Qz1e6c Qz1e6d Qz4fd Qz3b2 Qz15be Qz3de Qz2c2 Qz381 Qz380 Qz894 Qz3b8 Qz1398 Qzd77.
Import Ast.
Import SourceSemantics.
Open Scope N_scope.

Section Creation.
Context {F:Type}.
Variables (start:state 64 F) (lower:N) (bo arr pl rows n bs ws:word 64).
Local Abbreviation inv:=(transaction_request_invariant bo arr pl rows n bs (fun c=>c=ws)).
Local Abbreviation regions tx log buf fence first:=
(fun b len=>message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len \/
(b=bo /\ len=receipt_region_size bo arr)).


Definition creation_child_layouts_between msg tx log buf dir floor fence first (base:word 64->N->Prop)(watch:word 64->Prop)(seed bridge:state 64 F->word 64->word 64->Prop):=forall en mid child val packet stop,
let owns:=add_interval base packet stop in
let registered:=fun s=>runtime_tables_owning s bs tx msg fence first owns /\
runtime_registered_packet s bs pl rows n bo arr tx log buf ws dir floor packet(w2n stop-w2n packet) in
((child=function_body guestFn_account_deployable /\seed en packet stop) \/ (child=function_body guestFn_process_create_message /\has_word en(strlit "msg")msg /\bridge en packet stop)) ->
wrapper_packet_origin start lower child en msg packet ->reached Qz1e.entry_call start child en ->evaluate(child,en)=(Some(panSem.Return val),mid) ->
lower<=clock mid ->w2n msg+176<=w2n packet ->w2n packet+96<=w2n stop ->
(forall a,watch a ->w2n a+8<=w2n packet) ->
registered en ->(child=function_body guestFn_account_deployable ->bridge mid packet stop) /\registered mid /\forall a,watch a ->memory mid a=memory en a.










Theorem creation_route_between_children msg tx log buf dir floor fence first (base:word 64->N->Prop)(watch:word 64->Prop)(seed bridge:state 64 F->word 64->word 64->Prop):
(forall s t packet stop,state_frame t=state_frame s ->bridge s packet stop ->bridge t packet stop) ->
mapped start ->empty_word start ->
(forall b len,message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->base b len) ->
creation_child_layouts_between msg tx log buf dir floor fence first base watch seed bridge ->forall route last packet stop,
let owns:=add_interval base packet stop in
let registered:=fun s=>runtime_tables_owning s bs tx msg fence first owns /\
runtime_registered_packet s bs pl rows n bo arr tx log buf ws dir floor packet(w2n stop-w2n packet) in
wrapper_packet_origin start lower route_site route msg packet ->reached Qz1e.entry_call start route_site route ->
evaluate(route_site,route)=(Some(panSem.Return(ValWord packet)),last) ->
lower<=clock last ->has_word route(strlit "msg")msg ->gas_cell route msg 24=Word(n2w 0) ->
has_word route(strlit "out")packet ->w2n msg+176<=w2n packet ->w2n packet+96<=w2n stop ->
(forall a,watch a ->w2n a+8<=w2n packet) ->
(forall ls rt,Qz81.entry_call route(strlit "account_deployable")deploy_arguments (function_body guestFn_account_deployable)ls rt ->seed(set_locals ls(dec_clock route)) packet stop) ->
registered route ->registered last /\forall a,watch a ->memory last a=memory route a.
Proof.
intros FrameBridge M Empty Included Calls route last packet stop owns registered Origin Visit Run Cut Msg Zero Out Room Span Before Seed Init.
set(P:=fun s:state 64 F=>registered s /\forall a,watch a ->memory s a=memory route a).
assert(Fr:forall u v,state_frame v=state_frame u ->P u ->P v).
{ intros u v E (T & W);split;[exact(registered_message_frame u v bs pl rows n bo arr tx log buf ws dir floor packet _ msg fence first owns E T)|].
intros a A;exact(eq_trans(f_equal(fun z=>memory z a)E)(W a A)). }
assert(I:P route)by(split;[exact Init|reflexivity]).
pose proof(path_mapped _ _ _ _ M Visit)as Mr.
assert(At:reached route_site route create_branch route).
{ rewrite(proj2 wrapper_route);eapply reached_child;[eapply reached_child;[apply reached_root|apply seq_left_run]|].
exact(branch_run _ _ _ _ _ (creation_selection route last msg _ Msg Zero Run)). }
assert(Outer:reached Qz1e.entry_call start create_branch route)by(exact(reached_trans _ _ _ _ _ _ Visit At)).
assert(Use:forall p en mid v,((p=function_body guestFn_account_deployable /\seed en packet stop) \/(p=function_body guestFn_process_create_message /\has_word en(strlit "msg")msg /\bridge en packet stop)) ->
reached create_branch route p en ->evaluate(p,en)=(Some(panSem.Return v),mid) ->lower<=clock mid ->P en ->(p=function_body guestFn_account_deployable ->bridge mid packet stop) /\P mid).
{ intros p en mid v Kind To Ev T (Reg & W).
destruct(Calls en mid p v packet stop Kind
ltac:(destruct Origin as(site & ls & ret & V & E & R & C & N & Hp & Path);
exists site,ls,ret;exact(conj V(conj E(conj R(conj C(conj N(conj Hp
(reached_trans _ _ _ _ _ _ Path(reached_trans _ _ _ _ _ _ At To)))))))))
(reached_trans _ _ _ _ _ _ Outer To) Ev T Room Span Before Reg)as(Next & R & K);split;[exact Next|].
split;[exact R|intros a A;exact(eq_trans(K a A)(W a A))]. }
change(P last).
refine(creation_route_layout route last _ msg packet P Mr Out Msg Zero Run I _ _).
- intros r mid Ev Good Time.
refine(creation_branch_layout_between_calls route packet P Fr Mr Out (fun s=>bridge s packet stop) mid r (fun u v=>FrameBridge u v packet stop) Ev Good I _ _ _).
+ intros ls rt z v en Enter To Ex T Live;destruct(Use _ en z v (or_introl(conj eq_refl (Seed ls rt Enter))) To Ex ltac:(lia) Live)as(Next & Pz);split;[exact Pz|split;[apply Next;reflexivity|]].
exact(global_word_after _ en z _ (strlit "evm_empty")
(reached_global_word _ _ _ _ _ (reached_trans _ _ _ _ _ _ Outer To) Empty) Ex).
+ intros en z v To Ex T Name Next Live;exact(proj2(Use _ en z v (or_intror(conj eq_refl(conj(Name msg Msg)Next))) To Ex ltac:(lia) Live)).
+ intros en z v To Output E Ex ((Tables & Catalog) & W).
destruct(collision_keeps_registered_packet en z packet v bs pl rows n bo arr tx log buf ws dir floor msg fence first owns _
(or_intror(conj eq_refl eq_refl)) ltac:(lia) (path_mapped _ _ _ _ Mr To) Output E Room Tables Catalog Ex)
as(T & C & K);split;[exact(conj T C)|intros a A;exact(eq_trans(K a(Before a A))(W a A))].
- intros post To Ex Output ((Tables & Catalog) & W).
destruct(wrapper_results_keep_registered_packet post last packet _ bs pl rows n bo arr tx log buf ws dir floor msg fence first owns _
(fun b len R=>or_introl(Included b len R))(or_intror(conj eq_refl eq_refl)) ltac:(lia)
(path_mapped _ _ _ _ Mr To) Output Room Tables Catalog Ex)as(T & C & K).
split;[exact(conj T C)|intros a A;exact(eq_trans(K a(Before a A))(W a A))].
Qed.









End Creation.
End Qz1e6e.

Module Qz1e6f.
Import list.
Import pan_commonProps.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz8f2 Qz1393 Qzd57 Qzd41 Qzd4 Qz44f.
Open Scope N_scope.

Import alignment.
Import Qz118b Qzd64 Qz8b7 Qz114e Qz1157 Qz10e4 Qzed2 Qzc08 Qzc09 Qzc0c Qz1390 Qz10e3 Qzd5d Qz8c5 Qz116d Qz1144 Qzd5a Qzd5e Qz10e0 Qz10e1 Qz670 Qzcb7 Qz159.
Import Qze97 Qz1394 Qzd65.
Import Qz6a5 Qze9a Qze9b Qze9f Qz10c2 Qzc06 Qz1 Qze3 Qz18 Qz5 Qz3 Qze1 Qz81 Qz184 Qzd4 Qz378 Qz6a4.
Import Qz107e Qz114b Qz114a Qze99 Qzf0d Qzd52 Qzdcd Qz111f Qz6aa Qzd60 Qz6a8 Qzd5b Qz118d Qz1180.
Import Qz15bc Qz1c2f Qz15bf Qz1e5c.
Import Qz1e60 Qz1e5e Qz2ac Qz54 Qz17c9 Qz1e64 Qz17ca Qz15c3 Qz1e65 Qz1e66 Qz1e67 Qzdd3 Qz1e5d Qz673 Qzd62 Qz4a Qz4f.
Import panLang.
Import Qz1e68 Qz4f5 Qz64f Qz1e69 Qzd6a Qz55 Qzddd Qz4a.
Import Qz6ad Qzd54 Qz17c Qzd57 Qz13ac Qz1d2a Qz1659 Qz1615 Qz8f2 Qzd52 Qz1e6e Qz3b5.
Definition creation_journal_names {F}(s:state 64 F)log:=
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) /\
FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)).
Definition creation_journal_bounds (bs tx log bo arr:word64) floor:=
w2n bs+80<=w2n log /\w2n log+journal_bytes<=w2n bo /\w2n bo+88<=w2n arr /\
w2n arr+128<=w2n tx /\w2n arr+128<=floor.

Lemma wrapper_creation_journal {F}(s:state 64 F)bo arr pl rows n bs ws msg ptr tx log buf dir floor fence first:
transaction_request_invariant bo arr pl rows n bs(fun x=>x=ws)s ->
wrapper_entry_layout bo arr pl rows n bs ws s msg ptr tx log buf dir floor fence first ->
creation_journal_names s log /\creation_journal_bounds bs tx log bo arr floor.
Proof.
intros(_ & All)(_ & _ & _ & _ & Geo & Sk & J & _).
destruct(All ws eq_refl)as(_ & idxJ & _);destruct idxJ as(idx & hp & key & j & owner & tab & _ & Key & Log & Cap & _ & After & End & Gap & _).
rewrite Sk in Key;injection Key as <-;rewrite J in Log;injection Log as <-.
destruct Geo as[Buf [BsLo Tail] KeyArr ArrBuf Al Fit Floor].
split;[exact(conj J Cap)|unfold creation_journal_bounds;repeat split;lia].
Qed.

Definition journal_code(p:prog 64):=keeps_key(strlit "journal")after_init_name p=true /\
keeps_key(strlit "journal_cap")after_init_name p=true.

Lemma creation_journal_reached {F} p(s:state 64 F)q t log:
code s=guest_table ->journal_code p ->reached p s q t ->
creation_journal_names s log ->creation_journal_names t log.
Proof.
intros C (J & Cap) At (Name & Limit);split.
- rewrite(proj2(reached_keeps_key _ _ (proj2(proj1 journal_globals_fixed)) _ _ _ _ C J At));exact Name.
- rewrite(proj2(reached_keeps_key _ _ (proj2(proj2 journal_globals_fixed)) _ _ _ _ C Cap At));exact Limit.
Qed.
Lemma creation_journal_run {F} p(s t:state 64 F)r log:
code s=guest_table ->journal_code p ->evaluate(p,s)=(r,t) ->
creation_journal_names s log ->creation_journal_names t log.
Proof.
intros C (J & Cap) Ev (Name & Limit);split.
- rewrite(run_keeps_key _ _ (proj2(proj1 journal_globals_fixed))(p,s) C J _ _ Ev);exact Name.
- rewrite(run_keeps_key _ _ (proj2(proj2 journal_globals_fixed))(p,s) C Cap _ _ Ev);exact Limit.
Qed.
End Qz1e6f.

Module Qz1e70.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.

Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz1d1d Qz19a9 Qzd5b Qzc08 Qzc09 Qzc06 Qz670 Qz19d2 Qz1 Qz1c6 Qz4f Qz159 Qz1d1c Qzd4 Qz18 Qz81 Qz16b8 Qzfbb Qzebc Qz6a4 Qz473 Qze05 Qz8a9 Qz318 Qz5 Qz3.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qzefe Qz64c Qze97 Qz16fc Qz55 Qz54 Qz123d Qz5 Qz81 Qze98 Qze96 Qze1.
Import lemmas.
Import Qz17cc Qzf0d Qzd60 Qzc0c Qz184 Qz6a5 Qz8c5 Qzd65 Qz1542 Qze05 Qz48e Qz48f Qz1218.

Import Qz1be0 Qz2db Qz2f2 Qz332 Qz31b Qz319 Qz31e Qz1646 Qz5be Qz7c1 Qz3ab Qz197 Qz318 Qz44a Qz454 Qz1483 Qz1010 Qz2ac Qze3 Qz81.

Local Abbreviation commit_body:=(function_body guestFn_modify_state_commit).
Example commit_frontier_checks:check_marks [] commit_body=true /\writes_other_heap commit_body=true /\
excludes_site mem_init_mark after_memory_init commit_body=true.
Proof. vm_compute;repeat split;reflexivity. Qed.

Import Qz1e6b Qz15bf Qz874 Qzdcd Qzd52 Qz17ca Qz8b7 Qz4a Qz1e6f Qz1e68 Qzd65 Qzd4 Qz4f5 Qzd62 Qz673 Qzf0d.
Definition commit_registration {F}(en:state 64 F)written second:=
forall hp a d,heap_ptr_at en hp ->instance_group en hp (below_owns prefix_base written)[auth_row written a;auth_row second d] ->
exists bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns key,
registered_heap en bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet) /\
Qz1e68.commit_rows en tx fence /\has_word en(strlit "addr")key /\owned_query 20 owns key /\
(forall b len,add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->owns b len) /\
w2n msg+176<=w2n packet /\creation_journal_names en log /\creation_journal_bounds bs tx log bo arr floor /\
w2n log+journal_bytes<=w2n written /\
forall row,List.In row [auth_row written a;auth_row second d] ->forall c k,
instance_segments row c k ->exists b len,owns b len /\w2n b<=w2n c /\w2n c+k<=w2n b+len.

Theorem commit_preserves_pair {F}(en t:state 64 F)written second rv:
mapped en ->w2n written<=w2n second ->
authorization_tables en written second ->commit_registration en written second ->
evaluate(commit_body,en)=(Some(panSem.Return rv),t) ->authorization_tables t written second.
Proof.
intros M Order Pair Reg Run;destruct Pair as(hp & a & d & H & A & Cap & Group).
destruct(Reg hp a d H Group)as(bs & pl & rows & n & bo & arr & tx & log & buf & ws & dir & floor & msg & fence & first
& packet & stop & owns & key & R & Rows & Key & Owned & Included & Room & (J & JC) & Bounds & Before & Cover).
destruct Bounds as(BL & LB & BA & AT & AF).
set(watch:=fun cell=>exists row c k,List.In row [auth_row written a;auth_row second d] /\
instance_segments row c k /\contained_word c k cell).
assert(Protected:forall cell,watch cell ->exists b len,owns b len /\contained_word b len cell).
{ intros cell(row & c & k & I & Seg & (Lo & Hi));destruct(Cover row I c k Seg)as(b & len & O & L & U).
exists b,len;split;[exact O|unfold contained_word;lia]. }
assert(Away:forall cell,watch cell ->~(w2n log<=w2n cell<w2n log+journal_bytes)).
{ intros cell(row & c & k & I & Seg & (Lo & Hi)).
pose proof(proj1(instance_span en hp row c k (proj1(proj1 Group row I)) Seg))as Low.
destruct I as[<-|[<-|[]]];cbn [auth_row table_address]in Low;lia. }
destruct(registered_regular_commit en t bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns watch key rv
M Key Owned Included Room Protected Away BL ltac:(lia) ltac:(lia) ltac:(lia) J JC R Rows Run)as(_ & (Final & _) & Keep).
destruct commit_frontier_checks as(Mark & Pure & No).
destruct Final as(top & os & fs & ws0 & Ptr & Al & Max & _).
assert(Init:allocated_through(w2n hp)(globals en))by(exists hp;exact(conj H(conj(N.le_refl _)Cap))).
destruct(resuming_marked_heap_floor _ _ _ _ _ (proj1 M) Mark Pure No Init Run Logic.I)as(h & P & Size).
unfold heap_ptr_at in Ptr;rewrite Ptr in P;injection P as <-.
exists top,a,d;split;[exact Ptr|split;[exact Al|split;[exact(proj2 Size)|]]].
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _);apply(group_data_frame en t hp top _ _ Group(proj1 Size) D B).
intros row c k cell I Seg In;apply Keep;exists row,c,k;auto.
Qed.
End Qz1e70.

Module Qz1e71.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz1d4b Qz1d1a Qz1d4c Qz1d4d Qz1d19 Qzab0 Qz6a4 Qz1d4e Qz1d4f Qz1d1c Qz4f5 Qz159 Qz4f Qz1270 Qz101e Qz1e Qze3 Qze1 Qz81 Qz31e Qz1010 Qz1bd1 Qz1011 Qz1 Qz318 Qz44a Qz1218 Qz1bcd Qz1bcc Qz19cc Qz18 Qz5 Qz3 Qz2ac Qz450 Qz23.
Open Scope N_scope.
Local Opaque evaluate.


Import extra.
Import Qz8f Qz1d50 Qz1d53 Qz1d1d Qz1d52.
Import Qzc14 Qz1d54 Qz1d69 Qz19d2 Qzc09 Qzc08 Qz670 Qz675 Qzc06.

Import Qz1d6b Qz1d6c Qz1d6d Qz1d6f Qz1d70 Qz56 Qz616 Qz60c Qz1483 Qz55 Qz54 Qz477 Qze50 Qz2ef.
Import Qz17b Qz1d71 Qzaaf Qzaa2 Qzcf7 Qz17c Qz3e4 Qz5ad Qz4a Qz2c8 Qz86f Qz1715.
Import Qz1d72 Qz19a9 Qzebc Qz16b8 Qzd4 Qzd5b.
Import Qz624 Qz625 Qz1d73 Qz1d90 Qz1d91 Qz1d92 Qz1d98.
Import Qz1e49 Qz1d1e Qz1d45 Qz709 Qze05 Qz491 Qz165e Qz473 Qze7f Qz319 Qz3ab.
Import Qz1e4a.
Local Opaque arithmetic_reader arithmetic_read_only invariant_check bodyof guest_table guestAst.
Import Qz1bd4 Qzddd Qz1e5a Qz1e70 Qz61c Qz8a9.
Local Abbreviation getter:=(function_body guestFn_get_account).
Local Abbreviation nonce:=(function_body guestFn_increment_nonce).
Local Abbreviation commit:=(function_body guestFn_modify_state_commit).
Example authorization_getter_check:invariant_check pure_statement(query_check 5)getter=true.
Proof. vm_compute;reflexivity. Qed.

Theorem returned_getter_pair {F}(en t:state 64 F)written second rv:
mapped en ->base_addr en=n2w sourceBase ->w2n written<=w2n second ->authorization_tables en written second ->
query_layouts getter en written second ->evaluate(getter,en)=(Some(panSem.Return rv),t) ->authorization_tables t written second.
Proof.
intros M Base Order Pair (Sets & Codes & Witness) Run.
refine(mapped_lexical_check getter en (fun v=>authorization_tables v written second) pure_statement(query_check 5) M
(fun x y _=>pair_same_data x y written second Order) _ _ authorization_getter_check _ t Pair Run Logic.I).
- intros q Leaf x o z Lex Live Ev Flow;destruct(evaluate_invariants _ _ _ _ Ev)as(D & _ & B & _).
exact(pair_same_data x z written second Order(arithmetic_read_only_sound no_reads no_reads_sound q Leaf x z o
(lreach_code _ _ _ _ (proj1 M)Lex)Ev) D B Live).
- intros q f xs Ch Here x b ls rt o z Path Live Ent E Flow;pose proof(lreach_reached _ _ _ _ Path)as Visit.
refine(checked_query_pair getter en written second 5 M Base Order f q xs x b ls rt o z Ch Visit Here Ent _ Live E Flow).
pose proof(call_lift _ _ _ _ _ _ _ _ _ Visit Here Ent _ _ (reached_root _ _))as Enter.
split;[intros v V;exact(Sets _ (reached_trans _ _ _ _ _ _ Enter V))|split].
+ intros v h a d V;exact(Codes _ h a d(reached_trans _ _ _ _ _ _ Enter V)).
+ intros v y h cell out V;exact(Witness _ y h cell out(reached_trans _ _ _ _ _ _ Enter V)).
Qed.

Definition nonce_family:=Eval vm_compute in grow_preparation 14 [strlit "increment_nonce"].
Definition nonce_member f:=existsb(fun k=>bool_decide(f=k))nonce_family.
Example nonce_avoids_evm:forallb(excluded_entry raises_evm nonce_member)(functions guestAst)=true /\excludes_site raises_evm nonce_member nonce=true.
Proof. vm_compute;split;reflexivity. Qed.
Theorem nonce_preserves_pair {F}(en t:state 64 F)written second r:
mapped en ->base_addr en=n2w sourceBase ->w2n written<=w2n second ->authorization_tables en written second ->
(forall x,reached nonce en getter x ->query_layouts getter x written second) ->
(forall x,reached nonce en commit x ->commit_registration x written second) ->
evaluate(nonce,en)=(r,t) ->finish_or_error r ->authorization_tables t written second.
Proof.
intros M Base Order Pair Get Commit Run Good;destruct r as[[| | | |rv|tag err|ev]|];try contradiction.
- refine(returning_increment_nonce_frame en t rv (fun v=>authorization_tables v written second) M Pair _ _ _ _ _ Run).
+ intros x z E;change(authorization_tables (state_frame x) written second ->authorization_tables (state_frame z) written second);now rewrite E.
+ intros x z v At Live E;exact(returned_getter_pair x z written second v (path_mapped _ _ _ _ M At)
(eq_trans(path_base_address _ _ _ _ At)Base) Order Live (Get x At) E).
+ intros x At(h & a & d & H & A & Cap & _);eauto.
+ intros x z h top At Live Fr.
refine(authorization_tables_frame x z written second h top Live (table_heap_before _ _ _ _ Fr)(table_heap_after _ _ _ _ Fr)
(table_heap_aligned _ _ _ _ Fr)(table_heap_span _ _ _ _ Fr)(table_memory_domain _ _ _ _ Fr)
(table_byte_order _ _ _ _ Fr) (fun c _ Hi=>table_older_words _ _ _ _ Fr c Hi) Order).
+ intros x z v At Live E;exact(commit_preserves_pair x z written second v (path_mapped _ _ _ _ M At)Order Live (Commit x At)E).
- change(tag=strlit "EvmErr")in Good;subst tag.
destruct(exception_origin (strlit "EvmErr")err (nonce,en)t Run)as(label & ex & v & At & -> & _).
pose proof(excluded_reach _ _ (proj1 nonce_avoids_evm) nonce en _ _ (proj1 M)(proj2 nonce_avoids_evm) At)as Bad;discriminate Bad.
Qed.
End Qz1e71.

Module Qz1e72.
Import list.
Import pan_commonProps.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz8f2 Qz1393 Qzd57 Qzd41 Qzd4 Qz44f.
Open Scope N_scope.

Import alignment.
Import Qz118b Qzd64 Qz8b7 Qz114e Qz1157 Qz10e4 Qzed2 Qzc08 Qzc09 Qzc0c Qz1390 Qz10e3 Qzd5d Qz8c5 Qz116d Qz1144 Qzd5a Qzd5e Qz10e0 Qz10e1 Qz670 Qzcb7 Qz159.
Import Qze97 Qz1394 Qzd65.
Import Qz6a5 Qze9a Qze9b Qze9f Qz10c2 Qzc06 Qz1 Qze3 Qz18 Qz5 Qz3 Qze1 Qz81 Qz184 Qzd4 Qz378 Qz6a4.
Import Qz107e Qz114b Qz114a Qze99 Qzf0d Qzd52 Qzdcd Qz111f Qz6aa Qzd60 Qz6a8 Qzd5b Qz118d Qz1180.
Import Qz15bc Qz1c2f Qz15bf Qz1e5c.
Import Qz1e60 Qz1e5e Qz2ac Qz54 Qz17c9 Qz1e64 Qz17ca Qz15c3 Qz1e65 Qz1e66 Qz1e67 Qzdd3 Qz1e5d Qz673 Qzd62 Qz4a Qz4f.
Local Abbreviation commit:=(function_body guestFn_modify_state_commit).
Local Abbreviation jset:=(function_body guestFn_jset).
Definition commit_rows {F}(s:state 64 F)tx fence:=
storage_before s tx fence /\exists hp,heap_ptr_at s hp /\creation_account_row s tx hp.

Import Qz1e6f Qz1659.
End Qz1e72.

Module Qz1e73.
Import list.
Import pan_commonProps.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz8f2 Qz1393 Qzd57 Qzd41 Qzd4 Qz44f.
Open Scope N_scope.

Import alignment.
Import Qz118b Qzd64 Qz8b7 Qz114e Qz1157 Qz10e4 Qzed2 Qzc08 Qzc09 Qzc0c Qz1390 Qz10e3 Qzd5d Qz8c5 Qz116d Qz1144 Qzd5a Qzd5e Qz10e0 Qz10e1 Qz670 Qzcb7 Qz159.
Import Qze97 Qz1394 Qzd65.
Import Qz6a5 Qze9a Qze9b Qze9f Qz10c2 Qzc06 Qz1 Qze3 Qz18 Qz5 Qz3 Qze1 Qz81 Qz184 Qzd4 Qz378 Qz6a4.
Import Qz107e Qz114b Qz114a Qze99 Qzf0d Qzd52 Qzdcd Qz111f Qz6aa Qzd60 Qz6a8 Qzd5b Qz118d Qz1180.
Import Qz15bc Qz1c2f Qz15bf Qz1e5c.
Import Qz1e60 Qz1e5e Qz2ac Qz54 Qz17c9 Qz1e64 Qz17ca Qz15c3 Qz1e65 Qz1e66 Qz1e67 Qzdd3 Qz1e5d Qz673 Qzd62 Qz4a Qz4f.
Local Abbreviation commit:=(function_body guestFn_modify_state_commit).
Local Abbreviation jset:=(function_body guestFn_jset).
Definition commit_rows {F}(s:state 64 F)tx fence:=
storage_before s tx fence /\exists hp,heap_ptr_at s hp /\creation_account_row s tx hp.

Import Qz1e6f Qz1659.
Import Qz1843 Qzeed Qzebc Qz11a9.
Lemma linked_journal_target {F}(s t:state 64 F)bs tx msg fence first owns h top spec dst log:
runtime_tables_owning s bs tx msg fence first owns ->heap_ptr_at s h ->heap_ptr_at t top ->
w2n h<=w2n top ->owns log journal_bytes ->List.In spec tx_rows ->
gas_cell s tx(record_offset spec)=Word dst ->linked_transaction_target s dst ->
memaddrs t=memaddrs s ->be t=be s ->journal_older_frame s t h log ->
linked_transaction_target t dst.
Proof.
intros(hp & os & fs & ws & Hp & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Tx & _ & Group & _) H T Span Own Member Field Strong Dom Byte Write.
pose proof(eq_trans(eq_sym Hp)H)as Equal;injection Equal as <-.
destruct(row_binding_member s tx _ fs _ Tx Member)as(xs & q & ys & Eq & (_ & Sl) & _).
assert(Iq:List.In q((os++fs)++ws))by(apply in_or_app;left;apply in_or_app;right;rewrite Eq;apply in_elt).
destruct(proj1 Group q Iq)as(Rq & Apart).
assert(Addr:table_address q=dst)by(congruence).
pose proof(Strong hp q Hp Addr Rq)as Ready.
assert(After:truncate_row t top q).
{ eapply raise_row_bound;[|exact Span].
apply(truncate_row_segments s t hp q (conj Rq Ready) Dom Byte).
intros b len a Seg [Lo Hi];pose proof(Apart _ _ _ _ Own Seg)as Far.
pose proof Rq as(Base & Width & Wide & Live).
pose proof(reusable_table_contents_segments _ _ _ _ _ _ Live Base Wide b len Seg).
apply Write;unfold segment_apart in Far;lia. }
intros p row Ptr Same Item;pose proof(eq_trans(eq_sym T)Ptr)as Ident;injection Ident as <-.
assert(row=q)by(apply(reusable_address_unique t top top row q Item (proj1 After));congruence).
subst row;exact(proj2 After).
Qed.
End Qz1e73.

Module Qz1e74.
Import list.
Import pan_commonProps.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz8f2 Qz1393 Qzd57 Qzd41 Qzd4 Qz44f.
Open Scope N_scope.

Import alignment.
Import Qz118b Qzd64 Qz8b7 Qz114e Qz1157 Qz10e4 Qzed2 Qzc08 Qzc09 Qzc0c Qz1390 Qz10e3 Qzd5d Qz8c5 Qz116d Qz1144 Qzd5a Qzd5e Qz10e0 Qz10e1 Qz670 Qzcb7 Qz159.
Import Qze97 Qz1394 Qzd65.
Import Qz6a5 Qze9a Qze9b Qze9f Qz10c2 Qzc06 Qz1 Qze3 Qz18 Qz5 Qz3 Qze1 Qz81 Qz184 Qzd4 Qz378 Qz6a4.
Import Qz107e Qz114b Qz114a Qze99 Qzf0d Qzd52 Qzdcd Qz111f Qz6aa Qzd60 Qz6a8 Qzd5b Qz118d Qz1180.
Import Qz15bc Qz1c2f Qz15bf Qz1e5c.
Import Qz1e60 Qz1e5e Qz2ac Qz54 Qz17c9 Qz1e64 Qz17ca Qz15c3 Qz1e65 Qz1e66 Qz1e67 Qzdd3 Qz1e5d Qz673 Qzd62 Qz4a Qz4f.
Local Abbreviation commit:=(function_body guestFn_modify_state_commit).
Local Abbreviation jset:=(function_body guestFn_jset).
Definition commit_rows {F}(s:state 64 F)tx fence:=
storage_before s tx fence /\exists hp,heap_ptr_at s hp /\creation_account_row s tx hp.

Import Qz1e72 Qz1e6f.
Import Qz1e73 Qz1843 Qz1845.
Theorem registered_mutable_jset {F}(s t:state 64 F)bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns spec dst key val rv:
let base:=add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
let reg:=fun st=>registered_heap st bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet) in
mapped s ->(forall b len,base b len ->owns b len) ->creation_journal_names s log ->creation_journal_bounds bs tx log bo arr floor ->
List.In spec tx_rows ->record_offset spec<=64 ->gas_cell s tx(record_offset spec)=Word dst ->
~List.In(record_offset spec)[8;24;40;56] ->linked_transaction_target s dst ->owned_query (record_key_size spec)owns key ->
has_word s(strlit "t")dst ->has_word s(strlit "key")key ->has_word s(strlit "value")val ->reg s ->
evaluate(jset,s)=(Some(panSem.Return rv),t) ->
reg t /\forall b len a,owns b len ->contained_word b len a ->
~(w2n log<=w2n a<w2n log+journal_bytes) ->memory t a=memory s a.
Proof.
intros base reg Ms Base (J & Cap) (Before & Bo & Arr & Tx & Floor) Member Off Slot Mut Ready Query Tab K0 Value R Run.
pose proof(proj1 R)as(h & os & fs & ws0 & Ptr & _ & Max & BL & TL & MF & Ff & Fh & _ & Ts & _ & _ & _ & _ & _ & Bounds).
destruct(returning_jset_writer jset s s t h log dst key val rv Ms Ptr Max ltac:(pose proof(w2n_lt tx);lia) J Cap Tab K0 Value (reached_root _ _) Run)
as(en & fin & v & top & count & Visit & Exec & End & _ & T & K & V & Al & Span & _ & Names & Dom & Byte & Write).
assert(Jown:owns log journal_bytes)by(apply Base;left;left;left;right;right;right;left;right;auto).
assert(Top:heap_ptr_at en top)by(unfold heap_ptr_at;rewrite Names,!FLOOKUP_UPDATE;reflexivity).
assert(Nm:forall nm,List.In nm [strlit "bs";strlit "ts";strlit "bal_accounts";builder_index_name false] ->
FLOOKUP(globals en)nm=FLOOKUP(globals s)nm).
{ intros nm [<-|[<-|[<-|[<-|[]]]]];rewrite Names,!FLOOKUP_UPDATE;reflexivity. }
pose proof(journal_keeps_registered_heap s en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h top Ms R Ptr Top Al Span Before ltac:(lia) ltac:(lia) ltac:(lia) Jown Nm Dom Byte Write)as Ren.
assert(Strong:linked_transaction_target en dst).
{ exact(linked_journal_target s en bs tx msg fence first owns h top spec dst log (proj1 R) Ptr Top (proj1 Span)
Jown Member Slot Ready Dom Byte Write). }
assert(Field:gas_cell en tx(record_offset spec)=Word dst).
{ rewrite <-Slot;unfold gas_cell;apply Write;rewrite frame_slot_offset by(pose proof(w2n_lt h);lia);lia. }
destruct(registered_transaction_linked_set false en fin bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop spec dst key val v owns
Base (path_mapped _ _ _ _ Ms Visit) Ren Member Mut Strong Field (proj1 Query)(proj2 Query) T K V Exec)as(_ & RF & Cells).
split;[exact(registered_message_frame fin t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ End RF)|].
intros b len a O Cell Away;change(memory(state_frame t)a=memory s a);rewrite End.
exact(eq_trans(Cells b len a O Cell)(Write a ltac:(destruct Cell;pose proof(Bounds b len O);lia)Away)).
Qed.
End Qz1e74.

Module Qz1e75.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import extra.
Import mlstring.
Import panSem panProps.
Import panLang.
Import Ast.
Import Parameters.
Import Qz145b Qz1456 Qz6a4 Qzc0c Qzc09 Qzc06 Qzc08 Qze97 Qze99 Qze96 Qz679 Qz184 Qz4f Qz3 Qz1 Qz18 Qz5 Qz631 Qz6a1 Qz54 Qz6a5 Qz31e Qz8c5 Qz81 Qz670 Qz4a Qz159 Qze1 Qze3.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qz145c Qz145d Qz1458 Qz629 Qz649.
Import Qz145f Qz1460 Qz143a.
Import Qz67b Qz143b Qz1431.
Import Qz143c Qz682 Qz1010 Qz1454 Qz1461.
Import Permutation.
Import Qz1463 Qz153 Qz14e.
Import Qz1464 Qz1459 Qze96 Qz189.
Import lemmas.
Import Qz515 Qz678 Qz514 Qz153 Qz158.
Import Qzdd3 Qzdcd Qzd52 Qzd97 Qzd57 Qzd4 Qz378.

Import Qz1465.
Import Qzead Qzebc Qz11a8 Qz68b Qz683.
Import Qz1466 Qzf13 Qzed5 Qz11b0 Qz11aa Qz66e Qzebd Qz11a1.
Import Qz1467 Qz11ab Qzeed Qz11a9 Qz64c Qz2ac.
Import Qz10bf Qze98.
Import Qz1469 Qz1468 Qz146a.
Import Qz64 Qz1c6 Qz146c.
Import Qz146e Qz146d.

Import Qz146f.
Import Qz1470 Qz138f Qz138e Qz138d Qzc54 Qz2db Qz2f2 Qz318 Qz7c1 Qz3ab Qz1e.
Import Qz1522 Qz1523.
Import Qz1524 Qzf79 Qzd54.
Import Qz1532 Qz16a Qz1530.
Import Qz16e6 Qz16e3 Qz16e8 Qz1557 Qz4f5 Qz64f Qz55 Qzf0d Qz6ad Qz6ac Qz17c.
Local Abbreviation destroy:=(function_body guestFn_destroy_storage).
Local Abbreviation setter:=(function_body guestFn_htab_set).
Local Abbreviation make_key:=(function_body guestFn_sk_make).
Local Abbreviation journal_del:=(function_body guestFn_jdel).
Definition destroy_callee f:=arithmetic_reader 10 f || bool_decide(f=strlit "htab_set") || bool_decide(f=strlit "sk_make") || bool_decide(f=strlit "jdel").
Example destroy_directory_checks:checked_frame_control(fun _=>false)destroy_callee destroy=true /\
FLOOKUP guest_table(strlit "htab_set")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(setter,One)) /\
FLOOKUP guest_table(strlit "sk_make")=Some([(strlit "addr",One);(strlit "key",One)],(make_key,One)) /\
FLOOKUP guest_table(strlit "jdel")=Some([(strlit "t",One);(strlit "key",One)],(journal_del,One)).
Proof. vm_compute;repeat split;reflexivity. Qed.
Local Opaque evaluate guest_table guestAst arithmetic_reader.
Import Qz154e Qz1560 Qz16ea Qz16e5 Qz16e2 Qz1555 Qz16e4 Qz1551 Qz1562 Qz1535 Qz154a Qz1556 Qz1566.
End Qz1e75.

Module Qz1e76.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Parameters.
Import Ast.
Import Qz5 Qz3 Qz1 Qz159 Qz4f Qz6f5 Qzde Qz4a Qzef6 Qz16a Qz9d Qzc08 Qz670 Qzebc Qzeed.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Theorem storage_key_child_rows {F}(s t:state 64 F) floor child a b buf ret :
code s=guest_table ->FLOOKUP(globals s)(strlit "sk_buf")=Some(ValWord buf) ->
w2n buf+52<=scratchStart ->
(forall r, r=a \/ r=b ->forall base len,instance_segments r base len ->segment_apart buf 64 base len) ->
frame_record child ->child_access_rows s floor child a b ->
evaluate(function_body guestFn_sk_make,s)=(Some(panSem.Return ret),t) ->child_access_rows t floor child a b.
Proof.
intros C Buf High ApartBuf (Low & End & _) (Pa & Pb & Wa & Wb & Ra & Rb & Apart & Ca & Cb) Run.
pose proof(evaluate_invariants _ _ _ _ Run)as(D & _ & Bt & _).
destruct(storage_key_range s t buf ret C Buf ltac:(change scratchStart with 2952790016 in High;change(dimword 64)with 18446744073709551616;lia) Run)as(_ & W).
assert(P:forall r,(r=a \/ r=b) ->truncate_row s floor r ->truncate_row t floor r).
{ intros r Bound R;apply(truncate_row_segments s t floor r R D Bt).
intros base len addr Seg (Lo & Hi);specialize(ApartBuf r Bound base len Seg);unfold segment_apart in ApartBuf;apply W;lia. }
assert(H:forall off,off<=176 ->load_table(memory t)child off=load_table(memory s)child off).
{ intros off Small;unfold load_table;f_equal;apply W;right;change(w2n child+280<=2965299200)in End;rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia. }
unfold child_access_rows;rewrite !H by lia;exact(conj Pa(conj Pb(conj Wa(conj Wb(conj(P a (or_introl eq_refl) Ra)(conj(P b (or_intror eq_refl) Rb)(conj Apart(conj Ca Cb)))))))).
Qed.
End Qz1e76.

Module Qz1e77.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Parameters.
Import Ast.
Import Qz5 Qz3 Qz1 Qz159 Qz4f Qz6f5 Qzde Qz4a Qzef6 Qz16a Qz9d Qzc08 Qz670 Qzebc Qzeed.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz6a5 Qzed2 Qzd4 Qzf0d Qzf01 Qz6a4 Qz184 Qzc0c Qze1.
Lemma owned_segments_apart_child_rows {F}(s:state 64 F)bs tx msg fence first owns child floor a b:
runtime_tables_owning s bs tx msg fence first owns ->child_access_rows s floor child a b ->
load_table(memory s)child 168=load_table(memory s)msg 152 ->load_table(memory s)child 176=load_table(memory s)msg 160 ->
forall r, r=a \/ r=b ->forall buf count base len, owns buf count ->instance_segments r base len ->segment_apart buf count base len.
Proof.
intros(h & old & fresh & warm & H & Al & Limit & Bsf & Txf & Floor & Top & First & Bs & Ts & Block & Tx & Warm & Group & Unique & Bounds) C Ac St.

inversion Warm as[|? ? ? ? Ba Tail];subst;inversion Tail as[|? ? ? ? Bb End];subst;inversion End;subst.
destruct Ba as((_ & Sa) & _),Bb as((_ & Sb) & _).
cbn[record_offset]in Sa,Sb.
pose proof C as(Pa & Pb & Wa & Wb & Ra & Rb & _);rewrite Ac in Pa;rewrite St in Pb.
unfold load_table in Pa,Pb;unfold gas_cell in Sa,Sb;rewrite Sa in Pa;rewrite Sb in Pb;cbn[theWord]in Pa,Pb.
lazymatch type of Pa with table_address a=table_address ?x=>set(account:=x) in * end.
lazymatch type of Pb with table_address b=table_address ?x=>set(storage:=x) in * end.
assert(Ia:List.In account((old++fresh)++[account;storage]))by(apply in_or_app;right;cbn;auto).
assert(Ib:List.In storage((old++fresh)++[account;storage]))by(apply in_or_app;right;cbn;auto).

assert(Aeq:a=account)by(exact(reusable_address_unique s floor h a account(proj1 Ra)(proj1(proj1 Group account Ia))Pa)).
assert(Beq:b=storage)by(exact(reusable_address_unique s floor h b storage(proj1 Rb)(proj1(proj1 Group storage Ib))Pb)).

intros r [->| ->] buf n base len Own Seg.
- rewrite Aeq in Seg;exact(proj2(proj1 Group account Ia) buf n base len Own Seg).
- rewrite Beq in Seg;exact(proj2(proj1 Group storage Ib) buf n base len Own Seg).
Qed.
Import Qz1e76.
Theorem owned_storage_key_child_rows {F}(s t:state 64 F) bs tx msg fence first owns child floor a b buf ret :
runtime_tables_owning s bs tx msg fence first owns ->owns buf 64 ->
load_table(memory s)child 168=load_table(memory s)msg 152 ->load_table(memory s)child 176=load_table(memory s)msg 160 ->
code s=guest_table ->FLOOKUP(globals s)(strlit "sk_buf")=Some(ValWord buf) ->
frame_record child ->child_access_rows s floor child a b ->
evaluate(function_body guestFn_sk_make,s)=(Some(panSem.Return ret),t) ->child_access_rows t floor child a b.
Proof.
intros Group Own Ac St C B Fr Rows Run.
pose proof Group as(h & os & fs & ws & Hp & Al & Limit & Bs & Tx & Fence & Top & First & Gb & Gt & Or & Tr & Wr & Gr & Unique & Bounds).
pose proof(Bounds buf 64 Own)as(_ & _ & End).
apply(storage_key_child_rows s t floor child a b buf ret C B);[change(w2n heap_limit)with scratchStart in Limit;lia| |exact Fr|exact Rows|exact Run].
intros r One base len Seg;exact(owned_segments_apart_child_rows s bs tx msg fence first owns child floor a b Group Rows Ac St r One buf 64 base len Own Seg).
Qed.
End Qz1e77.

Module Qz1e78.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Parameters.
Import Ast.
Import Qz5 Qz3 Qz1 Qz159 Qz4f Qz6f5 Qzde Qz4a Qzef6 Qz16a Qz9d Qzc08 Qz670 Qzebc Qzeed.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qze99 Qzf0d Qz1e77 Qz1cfb Qzdcd Qzd52 Qzc06 Qzf51.
Theorem journal_prefix_child_rows {F}(s t:state 64 F)bs tx msg fence first owns child floor a b hp top log:
runtime_tables_owning s bs tx msg fence first owns ->heap_ptr_at s hp ->owns log journal_bytes ->
load_table(memory s)child 168=load_table(memory s)msg 152 ->load_table(memory s)child 176=load_table(memory s)msg 160 ->
frame_record child ->child_access_rows s floor child a b ->w2n top<=w2n heap_limit ->
memaddrs t=memaddrs s ->be t=be s ->journal_write_frame s t hp top log ->child_access_rows t hp child a b.
Proof.
intros Group Ptr Own Ac St (Low & End & Al) Rows Limit Dom Byte Frame.
pose proof(rebase_child_rows_to_runtime s bs tx hp msg fence first owns child floor a b Group Ptr Rows Ac St)as At.
pose proof Group as(h & os & fs & ws & H & _ & Hi & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bounds).
destruct(Bounds log journal_bytes Own)as(_ & _ & LogEnd).
destruct At as(Pa & Pb & Wa & Wb & Ra & Rb & Apart & Ca & Cb).
assert(P:forall r,(r=a \/ r=b) ->truncate_row s hp r ->truncate_row t hp r).
{ intros r One R;apply(truncate_row_segments s t hp r R Dom Byte).
pose proof R as((Base & Width & Wide & Rep) & _);intros base len addr Seg (Lo & EndWord).
pose proof(reusable_table_contents_segments s hp _ _ _ _ Rep Base Wide base len Seg)as(_ & _ & Bound).
pose proof(owned_segments_apart_child_rows s bs tx msg fence first owns child floor a b Group Rows Ac St r One log journal_bytes base len Own Seg)as Sep.
unfold segment_apart in Sep;apply Frame;[left;lia|lia]. }
assert(C:forall off,off<=176 ->load_table(memory t)child off=load_table(memory s)child off).
{ intros off Small;unfold load_table;f_equal;apply Frame;change(w2n child+280<=2965299200)in End;rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);change(w2n heap_limit)with scratchStart in Hi,Limit;[right;lia|lia]. }
unfold child_access_rows;rewrite !C by lia;exact(conj Pa(conj Pb(conj Wa(conj Wb(conj(P a (or_introl eq_refl) Ra)(conj(P b (or_intror eq_refl) Rb)(conj Apart(conj Ca Cb)))))))).
Qed.
End Qz1e78.

Module Qz1e79.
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
Import Qz3 Qz1 Qz5 Qz67 Qzc Qz10 Qz157 Qz169 Qz167 Qz18 Qz80 Qz12f Qz14a Qzd4 Qz8c.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz159 Qz154 Qz4a Qz4f Qz50 Qz51 Qz4d Qz8f Qz8c Qz40 Qz5 Qz3 Qz156 Qz152 Qz68 Qz150 Qz1c Qzde Qz86 Qz9d.
Import Qz155 Qz9e Qz169 Qz16b Qz16c.
Import Qz16d.
Import Qz17e Qz183.
Import Qz14e Qz153.
Import Qz184 Qz186.
Import Qz187 Qz188.
Import Qz189.
Import Qz500.
Import Qz501 Qz166 Qz16a Qz158 Qz14b Qz54.
Import Qz509 Qz507 Qz165 Qz15a Qz50d Qz50c Qz164.
Import Parameters.
Import Qz50e Qz515 Qz514 Qz163.
Import Qz151 Qz51c Qz505.
Import Qze96 Qze9d Qze94 Qze95 Qzc06.
Import alignment.
Import Qzc08 Qze9e Qze97 Qze9f Qze96 Qz582 Qzea2 Qzdf2 Qzd65 Qzc0c.
Import Qzd84 Qz52c Qz54d Qz521 Qzea3 Qzea4 Qzea5 Qze94 Qzea7 Qz52d Qz2f5 Qzead Qz527.
Import Qzeae Qzeb5 Qzeb2 Qzea8.
Import Qzeb6 Qz158 Qz515.
Import Qzeb7 Qzeb8 Qzebc Qzeb3.
Import Qzebd Qz54b.
Import Qzee5 Qzee1 Qzee4 Qz663 Qz662 Qz66e.
Import Qzee9 Qzec2 Qz670 Qz5ae Qzed4.
Import Qzeea Qzeeb Qzed5 Qze99 Qze9c.
Import Qze9b.
Import Qzeee Qzeef Qz6f5.

Import Qzefe Qzeff Qzef6 Qzeed Qzef0.
Import Qze9a.
Theorem rollback_table_child_rows_framed {F}(s t:state 64 F)floor hp child account storage target ret:
child_access_rows s floor child account storage ->frame_record child ->w2n floor<=w2n hp ->
reusable_instance_ready s hp target ->apart_from(instance_segments account)target ->apart_from(instance_segments storage)target ->
heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->mapped s ->has_word s(strlit "t")(table_address target) ->
((exists key value,has_word s(strlit "key")key /\has_word s(strlit "value")value /\
evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t)) \/
evaluate(function_body guestFn_htab_del,s)=(Some(panSem.Return ret),t)) ->
child_access_rows t floor child account storage /\(forall x,w2n heap_limit<=w2n x ->memory t x=memory s x).
Proof.
intros(Pa & Pb & Wa & Wb & Ra & Rb & Apart & Ca & Cb) Fr Grow Ready Aa Ab Ptr Limit M T Run.
assert(Inv:memaddrs t=memaddrs s /\be t=be s).
{ destruct Run as[(key & value & K & V & E)|E];destruct(evaluate_invariants _ _ _ _ E)as(D & _ & B & _);auto. }
assert(High:forall x,w2n heap_limit<=w2n x ->memory t x=memory s x).
{ destruct Run as[(key & value & K & V & E)|E].
- exact(reusable_set_high s t hp target key value ret Ready Ptr Limit M T K V E).
- intros x H;apply(runtime_delete_writes s t target hp ret Ready(proj1 M)T E).
destruct Ready as(Base & Width & Wide & Contents);intros(b & n & Seg & Start & End).
destruct(reusable_table_contents_segments s hp _ _ _ _ Contents Base Wide b n Seg)as(_ & _ & Top);lia. }
assert(P:forall r,truncate_row s floor r ->apart_from(instance_segments r)target ->truncate_row t floor r).
{ intros r R Sep;apply(truncate_row_segments s t floor r R (proj1 Inv)(proj2 Inv)).
pose proof R as((Base & Width & Wide & Contents) & _).
intros b n x Seg Own;destruct(reusable_table_contents_segments s floor _ _ _ _ Contents Base Wide b n Seg)as(Low & Len & Top).
destruct Run as[(key & value & K & V & E)|E].
- exact(reusable_set_segment s t hp target key value ret Ready Ptr Limit M T K V E b n x Low Len ltac:(lia)(proj1(apart_as_segments _ _)Sep b n Seg)Own).
- apply(runtime_delete_writes s t target hp ret Ready(proj1 M)T E);intros(c & k & Hit & Start & End).
pose proof(Sep b n c k Seg Hit)as S;unfold contained_word in Own;unfold segment_apart in S;destruct S;lia. }
assert(Keep:forall off,off<=176 ->load_table(memory t)child off=load_table(memory s)child off).
{ intros off Small;unfold load_table;f_equal;apply High;destruct Fr as(Low & End & _);change(w2n heap_limit<=w2n child)in Low;change(w2n child+280<=2965299200)in End;rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia. }
split;[|exact High].
unfold child_access_rows;rewrite !Keep by lia;exact(conj Pa(conj Pb(conj Wa(conj Wb(conj(P _ Ra Aa)(conj(P _ Rb Ab)(conj Apart(conj Ca Cb)))))))).
Qed.

Theorem rollback_table_child_rows {F}(s t:state 64 F)floor hp child account storage target ret:
child_access_rows s floor child account storage ->frame_record child ->w2n floor<=w2n hp ->
reusable_instance_ready s hp target ->apart_from(instance_segments account)target ->apart_from(instance_segments storage)target ->
heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->mapped s ->has_word s(strlit "t")(table_address target) ->
((exists key value,has_word s(strlit "key")key /\has_word s(strlit "value")value /\
evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t)) \/
evaluate(function_body guestFn_htab_del,s)=(Some(panSem.Return ret),t)) ->
child_access_rows t floor child account storage.
Proof.
intros Rows Fr Grow Ready Aa Ab Ptr Limit M T Run.
exact(proj1(rollback_table_child_rows_framed s t floor hp child account storage target ret Rows Fr Grow Ready Aa Ab Ptr Limit M T Run)).
Qed.
End Qz1e79.

Module Qz1e7a.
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
Import Qz3 Qz1 Qz5 Qz67 Qzc Qz10 Qz157 Qz169 Qz167 Qz18 Qz80 Qz12f Qz14a Qzd4 Qz8c.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz159 Qz154 Qz4a Qz4f Qz50 Qz51 Qz4d Qz8f Qz8c Qz40 Qz5 Qz3 Qz156 Qz152 Qz68 Qz150 Qz1c Qzde Qz86 Qz9d.
Import Qz155 Qz9e Qz169 Qz16b Qz16c.
Import Qz16d.
Import Qz17e Qz183.
Import Qz14e Qz153.
Import Qz184 Qz186.
Import Qz187 Qz188.
Import Qz189.
Import Qz500.
Import Qz501 Qz166 Qz16a Qz158 Qz14b Qz54.
Import Qz509 Qz507 Qz165 Qz15a Qz50d Qz50c Qz164.
Import Parameters.
Import Qz50e Qz515 Qz514 Qz163.
Import Qz151 Qz51c Qz505.
Import Qze96 Qze9d Qze94 Qze95 Qzc06.
Import alignment.
Import Qzc08 Qze9e Qze97 Qze9f Qze96 Qz582 Qzea2 Qzdf2 Qzd65 Qzc0c.
Import Qzd84 Qz52c Qz54d Qz521 Qzea3 Qzea4 Qzea5 Qze94 Qzea7 Qz52d Qz2f5 Qzead Qz527.
Import Qzeae Qzeb5 Qzeb2 Qzea8.
Import Qzeb6 Qz158 Qz515.
Import Qzeb7 Qzeb8 Qzebc Qzeb3.
Import Qzebd Qz54b.
Import Qzee5 Qzee1 Qzee4 Qz663 Qz662 Qz66e.
Import Qzee9 Qzec2 Qz670 Qz5ae Qzed4.
Import Qzeea Qzeeb Qzed5 Qze99 Qze9c.
Import Qze9b.
Import Qzeee Qzeef Qz6f5.

Import Qzefe Qzeff Qzef6 Qzeed Qzef0.
Import Qze9a.
Import Qz2ac Qz1e79 Qz64f Qz64e Qze1 Qz81 Qz629 Qzf4e.


Definition restore_table_writer f:=bool_decide(f=strlit "htab_set")||bool_decide(f=strlit "htab_del").
End Qz1e7a.

Module Qz1e7b.
Import Qz8b8.
Import Qz957.
Import Qz5d5 Qzaff Qz4a Qzb00 Qzaea.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz81 Qze1 Qze0 Qz5bf Qz17c Qz3ad Qz5c0 Qz317 Qz600 Qz5fa Qz5ff Qz382 Qz3b3 Qz1 Qz3ab Qz333 Qz3ac ProtectedGlobal Qz6ac Qz628 Qz318.
Open Scope N_scope.

Import Parameters.
Import Qz6ad Qz876 Qz877 Qz32b Qz330 Qz88f Qz8f Qz173 Qz7 Qz55 Qz8c Qz18.
Import Qze3 Qz4ff Qz32a Qz890 Qz8b9 Qz8d0 Qz4a6 Qz4a5 Qz4f9 Qz3b8 Qz1e Qzf7 Qz159 Qz4f Qz31e Qz2db.
Import SourceSemantics.
Import Qz2ac Qz23 Qz453 Qz8d4 Qz6aa Qz6a4 Qz6a6 Qz6a5 Qz184 Qz64a Qz4a Qz44a Qz1e Qz874.
Import Qz8cb Qz8dd Qz676.
Local Opaque guestAst guest_table.
Import Qz8de.
Import lemmas.
Import Qz450 Qzd4 Qz1 Qz67 Qz8c Qz4a Qz8ec Qz8eb.
Import Qz8f3 Qz8ea Qz32a Qz876 Qz8e6 Qz32b Qz7c5 Qz8f4 Qz362 Qz883 Qz44a Qz2ac Qz173 Qze6 Qz55.
Import Qz8fd Qz8fe Qz8ff Qz8f6.
Import Qzae4 Qzae5.
Import Qzb01 Qzae6.
Import Qzb02 Qzb03 Qzb1d Qzb5f Qzb9c Qzb1e Qzb5c Qzb5b Qz82c Qz908 Qz44f.
Import Qzb9d Qzba0.
Import Qz31b Qzc4a Qzc53 Qzc54.
Import Qzc55 Qzc7f Qzc80 Qzc75 Qz1c6.
Import Qzc81 Qzc87 Qzc85 Qzc88 Qz624 Qz8f.
Import Qzcab Qzcac Qzc77 Qzc63 Qzc60 Qzfc Qz2e9 Qz4fa Qz4ff Qzc49 Qz63 Qz17c.
Import Qzcad Qz1c2 Qz8f5.
Import Qzcb0 Qzcaf Qz1c3 Qzcb3 Qzcb8.
Import Qzcb9 Qzd1f Qzd20 Qzd21 Qzd22 Qzd23.
Import Qzd45 Qzd43 Qzd41 Qzd46.
Import Qzd57 Qzd58 Qzcc1 Qzcc3 Qzcc2 Qz54.
Import Qz8f2 Qzc0b.
Import Qzd59 Qzc0c Qzc08 Qzcca Qzcb7 Qzd5a Qzd4f Qzd52.
Import Qzc09 Qz8c5 Qzd5b Qz5ad.
Import Qzc06 Qz663 Qzc07 Qz662 Qz670.
Import alignment.
Import Qzd5e Qzd5d Qzd5f Qz8c3.
Import Qzd60 Qzd64 Qzd6f Qz6a8.
Import Qzd70.
Import Qzd65 Qzd62.
Import Qzd66.
Import Qz14b Qze98 Qze9b Qze9a Qze97 Qze99 Qze96 Qz2c8 Qzdf2 Qz5bc ProtectedGlobal Qz17c.
Definition delete_family:=member_name(List.map strlit ["htab_find_leaf";"memeq"]).
Definition delete_keeps k:=forallb(Qz17c.entry_ok k delete_family)(functions guestAst) && keeps_key k delete_family(function_body guestFn_htab_del).
Lemma delete_globals_checked:List.forallb delete_keeps(List.map strlit ["bs";"ts";"heap_ptr";"cur_cont"])=true.
Proof. vm_compute;reflexivity. Qed.
Lemma delete_global_read {F}(s t:state 64 F)k ret:List.In k(List.map strlit ["bs";"ts";"heap_ptr";"cur_cont"]) ->
code s=guest_table ->evaluate(function_body guestFn_htab_del,s)=(Some(panSem.Return ret),t) ->FLOOKUP(globals t)k=FLOOKUP(globals s)k.
Proof.
intros I C E;pose proof delete_globals_checked as Check;rewrite forallb_forall in Check;specialize(Check k I).
apply Bool.andb_true_iff in Check as(Closed & Body);exact(run_keeps_key k delete_family Closed (_,s) C Body _ _ E).
Qed.
Import Qze9c Qzebd Qzec2 Qz158 Qzeb3 Qzebc.
Import Qzde Qzed2 Qzef6 Qzf00 Qz6f5.
Import Qz1c3a Qzf0d Qz1524 Qz1556 Qz1466 Qz1844 Qz1522 Qz6a5.
Theorem child_rows_journal_target {F}(s:state 64 F)bs tx hp log buf outer rows msg fence first owns child floor a b tab k:
runtime_tables_owning s bs tx msg fence first owns ->
transaction_storage_directory s tx hp log buf outer rows ->
(forall r,List.In r rows ->forall c n,instance_segments r c n ->owns c n) ->
child_access_rows s floor child a b ->
load_table(memory s)child 168=load_table(memory s)msg 152 ->load_table(memory s)child 176=load_table(memory s)msg 160 ->
known_journal_table s tx(table_address outer)rows tab k ->
exists r,table_address r=tab /\reusable_instance_ready s hp r /\
apart_from(instance_segments a)r /\apart_from(instance_segments b)r.
Proof.
intros(h & old & fresh & warm & H & Al & Limit & Bsf & Txf & Floor & Top & First & Bs & Ts & Block & Tx & Warm & Group & Unique & Bounds) Dir Covered C Ac St Known.
pose proof Dir as(_ & Slot & _ & _ & Ptr & _ & _ & _ & Directory & _).
unfold heap_ptr_at in Ptr,H;rewrite Ptr in H;injection H as <-.
inversion Warm as[|? ? ? ? Ba Tail];subst;inversion Tail as[|? ? ? ? Bb End];subst;inversion End;subst.
destruct Ba as((_ & Sa) & _),Bb as((_ & Sb) & _).
cbn[record_offset]in Sa,Sb.
pose proof C as(Pa & Pb & Wa & Wb & Ra & Rb & _);rewrite Ac in Pa;rewrite St in Pb.
unfold load_table in Pa,Pb;unfold gas_cell in Sa,Sb;rewrite Sa in Pa;rewrite Sb in Pb;cbn[theWord]in Pa,Pb.
lazymatch type of Pa with table_address a=table_address ?x=>set(account:=x) in * end.
lazymatch type of Pb with table_address b=table_address ?x=>set(storage:=x) in * end.
assert(Ia:List.In account((old++fresh)++[account;storage]))by(apply in_or_app;right;cbn;auto).
assert(Ib:List.In storage((old++fresh)++[account;storage]))by(apply in_or_app;right;cbn;auto).

assert(Aeq:a=account)by(exact(reusable_address_unique s floor hp a account(proj1 Ra)(proj1(proj1 Group account Ia))Pa)).
assert(Beq:b=storage)by(exact(reusable_address_unique s floor hp b storage(proj1 Rb)(proj1(proj1 Group storage Ib))Pb)).

assert(Selected:(exists r,List.In r(old++fresh) /\table_address r=tab) \/registered_storage_table rows tab).
{ destruct Known as[(off & Ix & Bind)|[Eq|Reg]];[left|left|now right].
- destruct(transaction_journal_index off Ix)as(i & spec & At & Off & _).
destruct(bound_row_nth _ _ _ i spec Tx At)as(r & I & ((L & S) & _)).
exists r;split;[apply in_or_app;right;eapply List.nth_error_In;exact I|].
rewrite Off,(proj2 Bind)in S;congruence.
- destruct(bound_row_nth _ _ _ 3%nat (Build_record_table 32 20 24 8) Tx eq_refl)as(r & I & ((L & S) & _)).
exists r;split;[apply in_or_app;right;eapply List.nth_error_In;exact I|].
change(gas_cell s tx 32=Word(table_address r))in S;rewrite(proj2 Slot)in S;congruence. }
destruct Selected as[(r & Ir & Id)|(r & Ir & Id & Width)].
- assert(R:List.In r((old++fresh)++[account;storage]))by(apply in_or_app;auto).
rewrite map_app in Unique.
assert(Dis:forall q,List.In q [account;storage] ->table_address r<>table_address q).
{ intros q Q Eq;destruct Q as[<-|[<-|[]]].
- apply(List.NoDup_remove_2 (map table_address(old++fresh))[table_address storage](table_address account) Unique).
apply in_or_app;left;rewrite <-Eq;apply in_map;exact Ir.
- change(List.NoDup(map table_address(old++fresh)++[table_address account;table_address storage]))in Unique.
pose proof(List.NoDup_remove_1 (map table_address(old++fresh))[table_address storage](table_address account)Unique)as TailUnique.
apply(List.NoDup_remove_2 (map table_address(old++fresh))[](table_address storage) TailUnique).
apply in_or_app;left;rewrite <-Eq;apply in_map;exact Ir. }

exists r;refine(conj Id(conj(proj1(proj1 Group r R)) _));rewrite Aeq,Beq;split.
+ exact(proj2 Group r account R Ia (Dis account ltac:(cbn;auto))).
+ exact(proj2 Group r storage R Ib (Dis storage ltac:(cbn;auto))).
- exists r;refine(conj Id(conj(proj1(proj1(proj1(proj2(proj2 Directory))r Ir))) _)).
rewrite Aeq,Beq;split;intros warm_base warm_len region_base region_len W Seg;
first [pose proof(proj2(proj1 Group account Ia)region_base region_len warm_base warm_len(Covered r Ir region_base region_len Seg)W)as Sep
|pose proof(proj2(proj1 Group storage Ib)region_base region_len warm_base warm_len(Covered r Ir region_base region_len Seg)W)as Sep];
unfold segment_apart in *;tauto.
Qed.


Import Qz1e7a Qz81.
End Qz1e7b.

Module Qz1e7c.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Parameters.
Import Ast.
Import Qz5 Qz3 Qz1 Qz159 Qz4f Qz6f5 Qzde Qz4a Qzef6 Qz16a Qz9d Qzc08 Qz670 Qzebc Qzeed.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qze99 Qzf0d Qz1e77 Qz1cfb Qzdcd Qzd52 Qzc06 Qzf51.
Import Qz1e78 Qz18 Qz81 Qze1 Qz2ac Qze3 Qz54 Qzf4e Qzdd3 Qz1c36 Qz1e79 Qz1e7b Qz1556 Qz1524.
Import Qze97 Qz16ee Qze96.
Section Journal.
Context {F}(s t:state 64 F)(bs tx msg fence first:word 64)(owns:word 64->N->Prop)(child tab hp log:word 64)(ret:panSem.v 64).
Hypothesis M:mapped s.
Hypothesis Fr:frame_record child.
Hypothesis Group:runtime_tables_owning s bs tx msg fence first owns.
Hypothesis Ptr:heap_ptr_at s hp.
Hypothesis Own:owns log journal_bytes.
Hypothesis Ac:load_table(memory s)child 168=load_table(memory s)msg 152.
Hypothesis St:load_table(memory s)child 176=load_table(memory s)msg 160.
Hypothesis J:FLOOKUP(globals s)(strlit "journal")=Some(ValWord log).
Hypothesis Cap:FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)).
Hypothesis T:has_word s(strlit "t")tab.
Context (floor:word 64)(a b row:table_instance).
Hypothesis Seed:child_access_rows s floor child a b.
Hypothesis Target:table_address row=tab.
Hypothesis Ready:reusable_instance_ready s hp row.
Hypothesis ApartA:apart_from(instance_segments a)row.
Hypothesis ApartB:apart_from(instance_segments b)row.
Hypothesis ApartLog:apart_from(fun p size=>p=log /\size=journal_bytes)row.
Local Lemma journal_live_limits:w2n hp<=w2n heap_limit /\w2n log+journal_bytes<=dimword 64.
Proof.
destruct Group as(h & os & fs & ws & H & _ & Hi & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bounds).
unfold heap_ptr_at in Ptr,H;rewrite Ptr in H;injection H as <-;pose proof(Bounds log journal_bytes Own)as(_ & _ & Bound);pose proof(w2n_lt hp);lia.
Qed.
Local Lemma write_prepared_rows en last rv top count:
mapped en ->has_word en(strlit "t")tab ->w2n hp<=w2n top<=w2n heap_limit ->
globals en=(globals s |+(strlit "heap_ptr",ValWord top))|+(strlit "journal_n",ValWord count) ->
memaddrs en=memaddrs s ->be en=be s ->journal_write_frame s en hp top log ->
((exists k v,has_word en(strlit "key")k /\has_word en(strlit "value")v /\evaluate(function_body guestFn_htab_set,en)=(Some(panSem.Return rv),last)) \/
evaluate(function_body guestFn_htab_del,en)=(Some(panSem.Return rv),last)) ->child_access_rows last hp child a b.
Proof.
intros Mapped Tab (Grow & Hi) G D B W E.
pose proof(journal_prefix_child_rows s en bs tx msg fence first owns child floor a b hp top log Group Ptr Own Ac St Fr Seed Hi D B W)as R.
pose proof(journal_prefix_reusable_row s en hp top log row Ready ApartLog Grow D B W)as Live.
assert(H:heap_ptr_at en top)by(unfold heap_ptr_at;rewrite G,!FLOOKUP_UPDATE;reflexivity).
rewrite <-Target in Tab;exact(rollback_table_child_rows en last hp top child a b row rv R Fr Grow Live ApartA ApartB H Hi Mapped Tab E).
Qed.
Theorem prepared_jset_child_rows key value:has_word s(strlit "key")key ->has_word s(strlit "value")value ->
evaluate(function_body guestFn_jset,s)=(Some(panSem.Return ret),t) ->child_access_rows t hp child a b.
Proof.
intros Key Value Run;destruct journal_live_limits as(Fit & Bound).
destruct(returning_jset_writer_frame _ s s t hp log tab key value ret M Ptr Fit Bound J Cap T Key Value(reached_root _ _)Run)as(en & last & rv & top & n & At & E & Frame & _ & Tab & K & V & _ & Size & _ & G & D & B & W).
apply(rollback_rows_same_heap last t hp child a b(f_equal (@memory _ _)Frame)(f_equal (@memaddrs _ _)Frame)(f_equal (@be _ _)Frame)).
apply(write_prepared_rows en last rv top _ (path_mapped _ _ _ _ M At)Tab Size G D B W);left;exists key,value;auto.
Qed.


End Journal.
End Qz1e7c.

Module Qz1e7d.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Parameters.
Import Ast.
Import Qz5 Qz3 Qz1 Qz159 Qz4f Qz6f5 Qzde Qz4a Qzef6 Qz16a Qz9d Qzc08 Qz670 Qzebc Qzeed.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qze99 Qzf0d Qz1e77 Qz1cfb Qzdcd Qzd52 Qzc06 Qzf51.
Import Qz1e78 Qz18 Qz81 Qze1 Qz2ac Qze3 Qz54 Qzf4e Qzdd3 Qz1c36 Qz1e79 Qz1e7b Qz1556 Qz1524.
Import Qze97 Qz16ee Qze96.
Import Qz1e7c Qz1c3a Qz1540 Qz1466 Qzed2 Qz1522.


Section JournalEntry.
Context {F}(s t:state 64 F)(bs tx hp log buf msg fence first child tab kind:word 64)(outer:table_instance)(rows:list table_instance)(owns:word 64->N->Prop)(ret:panSem.v 64).
Hypothesis M:mapped s.
Hypothesis Fr:frame_record child.
Hypothesis Group:runtime_tables_owning s bs tx msg fence first owns.
Hypothesis Tx:owns tx 72.
Hypothesis Log:owns log journal_bytes.
Hypothesis Reg:forall r,List.In r rows ->forall b n,instance_segments r b n ->owns b n.
Hypothesis Dir:transaction_storage_directory s tx hp log buf outer rows.
Hypothesis Ac:load_table(memory s)child 168=load_table(memory s)msg 152.
Hypothesis St:load_table(memory s)child 176=load_table(memory s)msg 160.
Hypothesis Known:known_journal_table s tx(table_address outer)rows tab kind.
Hypothesis T:has_word s(strlit "t")tab.


End JournalEntry.
End Qz1e7d.

Module Qz1e7e.
Import Qz8b8.
Import Qz957.
Import Qz5d5 Qzaff Qz4a Qzb00 Qzaea.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz81 Qze1 Qze0 Qz5bf Qz17c Qz3ad Qz5c0 Qz317 Qz600 Qz5fa Qz5ff Qz382 Qz3b3 Qz1 Qz3ab Qz333 Qz3ac ProtectedGlobal Qz6ac Qz628 Qz318.
Open Scope N_scope.

Import Parameters.
Import Qz6ad Qz876 Qz877 Qz32b Qz330 Qz88f Qz8f Qz173 Qz7 Qz55 Qz8c Qz18.
Import Qze3 Qz4ff Qz32a Qz890 Qz8b9 Qz8d0 Qz4a6 Qz4a5 Qz4f9 Qz3b8 Qz1e Qzf7 Qz159 Qz4f Qz31e Qz2db.
Import SourceSemantics.
Import Qz2ac Qz23 Qz453 Qz8d4 Qz6aa Qz6a4 Qz6a6 Qz6a5 Qz184 Qz64a Qz4a Qz44a Qz1e Qz874.
Import Qz8cb Qz8dd Qz676.
Local Opaque guestAst guest_table.
Import Qz8de.
Import lemmas.
Import Qz450 Qzd4 Qz1 Qz67 Qz8c Qz4a Qz8ec Qz8eb.
Import Qz8f3 Qz8ea Qz32a Qz876 Qz8e6 Qz32b Qz7c5 Qz8f4 Qz362 Qz883 Qz44a Qz2ac Qz173 Qze6 Qz55.
Import Qz8fd Qz8fe Qz8ff Qz8f6.
Import Qzae4 Qzae5.
Import Qzb01 Qzae6.
Import Qzb02 Qzb03 Qzb1d Qzb5f Qzb9c Qzb1e Qzb5c Qzb5b Qz82c Qz908 Qz44f.
Import Qzb9d Qzba0.
Import Qz31b Qzc4a Qzc53 Qzc54.
Import Qzc55 Qzc7f Qzc80 Qzc75 Qz1c6.
Import Qzc81 Qzc87 Qzc85 Qzc88 Qz624 Qz8f.
Import Qzcab Qzcac Qzc77 Qzc63 Qzc60 Qzfc Qz2e9 Qz4fa Qz4ff Qzc49 Qz63 Qz17c.
Import Qzcad Qz1c2 Qz8f5.
Import Qzcb0 Qzcaf Qz1c3 Qzcb3 Qzcb8.
Import Qzcb9 Qzd1f Qzd20 Qzd21 Qzd22 Qzd23.
Import Qzd45 Qzd43 Qzd41 Qzd46.
Import Qzd57 Qzd58 Qzcc1 Qzcc3 Qzcc2 Qz54.
Import Qz8f2 Qzc0b.
Import Qzd59 Qzc0c Qzc08 Qzcca Qzcb7 Qzd5a Qzd4f Qzd52.
Import Qzc09 Qz8c5 Qzd5b Qz5ad.
Import Qzc06 Qz663 Qzc07 Qz662 Qz670.
Import alignment.
Import Qzd5e Qzd5d Qzd5f Qz8c3.
Import Qzd60 Qzd64 Qzd6f Qz6a8.
Import Qzd70.
Import Qzd65 Qzd62.
Import Qzd66.
Import Qz14b Qze98 Qze9b Qze9a Qze97 Qze99 Qze96 Qz2c8 Qzdf2 Qz5bc ProtectedGlobal Qz17c.
Import Qze9c Qzebd Qzec2 Qz158 Qzeb3 Qzebc.
Import Qzde Qzed2 Qzef6 Qzf00 Qz6f5.
Import Qzf0d Qz1cfb Qz16e8 Qz2ac Qzf51.
Import Qzf0e.
Theorem destroy_mark_child_rows {F}(start s t:state 64 F)bs tx msg fence first owns child ret:
mapped start ->reached(function_body guestFn_destroy_storage) start(function_body guestFn_htab_set)s ->
runtime_tables_owning s bs tx msg fence first owns ->frame_record child ->
load_table(memory s)child 168=load_table(memory s)msg 152 ->load_table(memory s)child 176=load_table(memory s)msg 160 ->
nested_child_rows s child -> evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->nested_child_rows t child.
Proof.
intros M Visit Group Fr Ac St (floor & a & b & Bound & Rows) Run.
pose proof Group as(hp & os & fs & ws & Ptr & Al & Lim & Bs & Tx & Fence & Top & First & Gb & Ts & O & T & W & Gr & Unique & Bounds).
destruct(clear_storage_set_operands start s tx(proj1 M)Visit Ts)as(tab & addr & _ & Field & Tab & Key & Val).
pose proof(rebase_child_rows_to_runtime s bs tx hp msg fence first owns child floor a b Group Ptr Rows Ac St)as At.
exists hp,a,b;split;[exact Bound|].
apply(owned_nonwarm_set_child_rows s t bs tx msg fence first owns child hp a b transaction_fields (Build_record_table 24 52 56 32) tab addr (n2w 1) ret Group Ptr At Fr Ac St);[discriminate|unfold owner_rows,tx_rows;cbn;tauto|exact Field|exact(path_mapped _ _ _ _ M Visit)|exact Tab|exact Key|exact Val|exact Run].
Qed.
End Qz1e7e.

Module Qz1e7f.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz64f Qz81 Qz54 Qz55 Qz4f5 Qze1 Qz5 Qz3.

Open Scope N_scope.

Local Definition set_body:=function_body guestFn_set_account.
Local Definition delete_storage_body:=function_body guestFn_destroy_storage.
Local Definition destroy_body:=function_body guestFn_destroy_account.
Local Definition commit_body:=function_body guestFn_modify_state_commit.

Local Definition account_writes f:bool:=
bool_decide(f=strlit "set_account")||bool_decide(f=strlit "destroy_storage").
Local Definition commit_calls f:bool:=
account_writes f||bool_decide(f=strlit "destroy_account")||arithmetic_reader 8 f.

Local Example commit_control_checked:
checked_frame_control (fun _=>false)account_writes destroy_body=true /\
checked_frame_control (fun _=>false)commit_calls commit_body=true.
Proof. vm_compute;split;reflexivity. Qed.

Local Example commit_leaf_declarations:
FLOOKUP guest_table(strlit "set_account")=Some([(strlit "addr",One);(strlit "a",One)],(set_body,One)) /\
FLOOKUP guest_table(strlit "destroy_storage")=Some([(strlit "addr",One)],(delete_storage_body,One)) /\
FLOOKUP guest_table(strlit "destroy_account")=Some([(strlit "addr",One)],(destroy_body,One)).
Proof. vm_compute;repeat split;reflexivity. Qed.

Local Opaque guest_table evaluate.

Import Qzf51 Qz64e.
Section Rows.
Context {F}(s t:state 64 F)(child:word 64)(ret:panSem.v 64).
Local Abbreviation P:=(fun u:state 64 F=>nested_child_rows u child).
Hypothesis C:code s=guest_table.
Hypothesis Leaves:forall b en last rv,
(b=set_body \/ b=delete_storage_body) ->reached commit_body s b en ->evaluate(b,en)=(Some(panSem.Return rv),last) ->
P en ->P last.


End Rows.
End Qz1e7f.
