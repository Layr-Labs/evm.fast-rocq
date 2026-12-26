From Candidate Require Import ProofBatch0005 ProofBatch0011 ProofBatch0014 ProofBatch0000 ProofBatch0042 ProofBatch0018 ProofBatch0024 ProofBatch0026 ProofBatch0004 ProofBatch0012 ProofBatch0013 ProofBatch0015 ProofBatch0030 ProofBatch0023 ProofBatch0006 ProofBatch0016 ProofBatch0038 ProofBatch0037 ProofBatch0033 ProofBatch0028 ProofBatch0009 ProofBatch0001 ProofBatch0007 ProofBatch0003 ProofBatch0025 ProofBatch0039 ProofBatch0019 ProofBatch0022 ProofBatch0029 ProofBatch0008 ProofBatch0010 ProofBatch0031 ProofBatch0034 ProofBatch0032 ProofBatch0035 ProofBatch0027 ProofBatch0036 ProofBatch0021 ProofBatch0041 ProofBatch0017 ProofBatch0020 ProofBatch0040.
From Galette Require Base Classical.
From Galette.HOL.src.n_bit Require words alignment byte.
From Galette.HOL.src.finite_maps Require finite_map alist.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.cakeml.pancake Require panLang.
From Galette.cakeml.pancake.semantics Require panSem panProps.
From InitE.Guest Require Ast HostMemory GasLimit.
From Galette.HOL.src.string Require string.
From Galette.HOL.src.n_bit.words Require lemmas.
From Galette.HOL.src.list.src.list Require extra.
From Galette.cakeml.compiler.encoders.asm Require asm.
From InitE.InitE Require Parameters SourceSemantics Challenge NatE SubmissionModel Observations.
From Galette.HOL.src.list.src Require list.
From Galette.HOL.src.coretypes Require option.
From Galette.cakeml.compiler.backend.proofs Require stack_removeProof.
From Galette.cakeml.semantics.ffi Require ffi.
From Galette.cakeml.compiler.backend Require wordLang.
From InitE.Baseline Require Submission.

Module Qz800.
Import Base.
Import words.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Qza0 Qz163 Qza1 Qza2 Qz1d0 Qzd Qzf.
Open Scope N_scope.
Import Qz1dd.
Import Qz7f7.
Import Ast.
Import Qz7f8 Qz248.
Import string.
Import Qz7f9 Qz7fb Qz7b2.
Import Qz7f2 Qz30f Qz310 Qz7fa Qzb.
Import Qz7fe Qz351 Qz34e Qz15.
Local Abbreviation item_body := (function_body guestFn_htab_item).
Definition item_binding:=match function_body guestFn_htab_union_into with
|Dec _ _ _ (Dec _ _ _ (Seq (While _ b) _))=>b|_=>Skip end.
Definition item_route:=[binding_tail;seq_first;conditional_yes].
Definition union_exact_set(p:prog 64):=match p with
|Call(Some(None,None)) f args=>named_setter f &&union_args_match args|_=>false end.
Example item_write_route:unique_route item_route union_exact_set item_binding union_write_site.
Proof. vm_compute;repeat split;reflexivity. Qed.

Definition item_seq:=match item_binding with DecCall _ _ _ _ b=>b|_=>Skip end.
Definition item_if:=match item_seq with Seq b _=>b|_=>Skip end.
Definition item_guard:=match item_if with If g _ _=>g|_=>Const(n2w 0) end.
Definition item_advance:=match item_seq with Seq _ a=>a|_=>Skip end.
Lemma binding_shape:item_binding=DecCall(strlit "s")(Comb[One;One;One])(strlit "htab_item")
[Var Local(strlit "src");Var Local(strlit "i")]item_seq.
Proof. reflexivity. Qed.
Lemma item_shape:item_seq=Seq item_if item_advance.
Proof. reflexivity. Qed.
Lemma guard_shape:item_if=If item_guard union_write_site Skip.
Proof. reflexivity. Qed.
Example item_decl:FLOOKUP guest_table(strlit "htab_item")=
Some([(strlit "t",One);(strlit "ordinal",One)],(item_body,Comb[One;One;One])).
Proof. vm_compute;reflexivity. Qed.
Local Opaque guest_table evaluate.
Import Qz7ff.
Theorem scoped_key_from_item {F} scope (initial start caller:state 64 F) key:
code initial=guest_table ->reached Qz15.entry_call initial scope start ->
scope_route item_route union_exact_set scope ->reached scope start union_write_site caller ->
eval caller(RField 1(Var Local(strlit "s")))=Some(ValWord key) ->
exists x entry finish ret, (exists ls rt,Qz1d0.entry_call x (strlit "htab_item")
[Var Local(strlit "src");Var Local(strlit "i")] item_body ls rt /\ entry=set_locals ls(dec_clock x)) /\
reached scope start item_binding x /\
reached scope start item_body entry /\
evaluate(item_body,entry)=(Some(panSem.Return ret),finish) /\
caller=set_var(strlit "s")ret(set_locals(locals x)finish) /\
(exists flag,eval caller item_guard=Some(ValWord flag) /\ flag<>n2w 0).
Proof.
intros C0 Entered Scope At Key;pose proof(path_code _ _ C0 _ _ Entered) as Code.
destruct(recover_scoped_route _ _ _ _ _ _ _ _ item_write_route Scope C0 Entered At) as(x & X & p & y & A & Bind & q & z & B & SeqStep & u & last & C & IfStep & Id & End).
change(Some item_seq=Some p) in A;injection A as <-.
change(Some item_if=Some q) in B;injection B as <-.
change(Some union_write_site=Some u) in C;injection C as <-;subst last.
rewrite guard_shape in IfStep;inversion IfStep;subst.
rewrite item_shape in SeqStep;inversion SeqStep;subst.
rewrite binding_shape in Bind;inversion Bind;subst.
- match goal with H:Qz1d0.entry_call _ _ _ _ _ _ |- _=>destruct H as(vs & Args & Look & Tick);
unfold lookup_code in Look;rewrite (path_code _ _ Code _ _ X),item_decl in Look;
destruct(_ && _)%bool in Look;discriminate Look end.
- match goal with H:Qz1d0.entry_call _ _ _ _ _ _ |- _=>pose proof H as Enter;
destruct H as(vs & Args & Look & Tick);unfold lookup_code in Look;
rewrite(path_code _ _ Code _ _ X),item_decl in Look;destruct(_ && _)%bool in Look;[injection Look as Eq EqLs EqSh;subst body|discriminate Look] end.
exists x,(set_locals ls(dec_clock x)),u,val;split;[do 2 eexists;split;[exact Enter|reflexivity]|].
split;[exact X|split;[eapply reached_child;[exact X|rewrite binding_shape;eapply bound_run;exact Enter]|]].
split;[exact H9|split;[reflexivity|exists w;split;[exact H5|]]].
intro Z;subst w;discriminate H4.
Qed.
End Qz800.

Module Qz801.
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
Import Qzb Qzf Qzd Qz96 Qza0 Qzb0 Qz19a Qz1bd Qz197 Qz199 Qz99 Qz191.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Local Abbreviation item_body := (function_body guestFn_htab_item).
Definition item_leaf_tail:=match item_body with Seq _ q=>q|_=>Skip end.
Definition item_leaf_address:exp 64:=Op Add [table_arg 48;Panop Mul[Var Local(strlit "ordinal");Const(n2w 8)]].
Lemma item_ordinal_read {F} (s:state 64 F) tab ord index leaf:
has_word s(strlit "t")tab ->has_word s(strlit "ordinal")index ->leaf_table_slot s tab 48 ord ->
memory s(order_slot ord index)=Word leaf ->forall v,
eval s(panLang.Load One item_leaf_address)=Some v ->v=ValWord leaf.
Proof.
intros T I [D O] Cell v L.
pose proof(header_read_at s tab 48 ord T D O) as Read.
assert(A:eval s item_leaf_address=Some(ValWord(order_slot ord index))).
{ unfold item_leaf_address;cbn [eval extra.OPT_MMAP];rewrite Read,I.
change(Some(ValWord(ord+((index*n2w 8)+n2w 0))%w)=Some(ValWord(order_slot ord index)));
rewrite(proj1 WORD_ADD_0);reflexivity. }
cbn [eval] in L;rewrite A in L;cbn [ValWord mem_load mem_load_f is_wf_shape] in L.
destruct(classical_dec _) in L;[rewrite Cell in L;injection L as <-;reflexivity|discriminate L].
Qed.
Theorem item_tail_key {F} (s t:state 64 F) tab keys stride ord index leaf ret:
has_word s(strlit "t")tab ->has_word s(strlit "ordinal")index ->
leaf_table_slot s tab 32 keys ->leaf_table_slot s tab 8 stride ->leaf_table_slot s tab 48 ord ->
memory s(order_slot ord index)=Word leaf ->
evaluate(item_leaf_tail,s)=(Some(panSem.Return ret),t) ->
exists v,ret=panSem.RStruct [ValWord(n2w 1);ValWord(keys+leaf*stride)%w;v].
Proof.
intros T I [KD KC] [SD SC] O Cell Run.
destruct(returned_decl _ _ _ _ _ _ _ Run) as(vl & u & L & E & ->).
change(eval s(panLang.Load One item_leaf_address)=Some vl) in L.
pose proof(item_ordinal_read _ _ _ _ _ T I O Cell vl L) as ->.
set(a:=set_var(strlit "leaf")(ValWord leaf)s) in *.
assert(Ta:has_word a(strlit "t")tab) by(apply bind_other;[discriminate|exact T]).
destruct(returned_decl _ _ _ _ _ _ _ E) as(vs & u2 & S & E2 & ->).
change(eval a(table_arg 8)=Some vs) in S.
rewrite(header_read_at a tab 8 stride Ta SD SC) in S;injection S as <-.
set(b:=set_var(strlit "stride")(ValWord stride)a) in *.
assert(Tb:has_word b(strlit "t")tab) by(apply bind_other;[discriminate|exact Ta]).
assert(Lb:has_word b(strlit "leaf")leaf) by(apply bind_other;[discriminate|apply bind_same]).
assert(Sb:has_word b(strlit "stride")stride) by apply bind_same.
destruct(returned_decl _ _ _ _ _ _ _ E2) as(vk & u3 & K & E3 & ->).
change(eval b(Op Add [table_arg 32;Panop Mul[Var Local(strlit "leaf");Var Local(strlit "stride")]])=Some vk) in K.
cbn [eval extra.OPT_MMAP] in K;rewrite(header_read_at b tab 32 keys Tb KD KC),Lb,Sb in K.
change(Some(ValWord(keys+((leaf*stride)+n2w 0))%w)=Some vk) in K;rewrite(proj1 WORD_ADD_0) in K;injection K as <-.
destruct(returned_decl _ _ _ _ _ _ _ E3) as(v & u4 & V & R & ->).
rewrite evaluate_eqn in R;cbn [evaluate_body eval extra.OPT_MMAP set_var set_locals locals] in R.
rewrite !FLOOKUP_UPDATE in R;cbn in R;destruct(_<=?_) in R;[injection R as <- _|discriminate R].
exists v;reflexivity.
Qed.

Definition item_guard_expr:=Cmp NotLower (Var Local(strlit "ordinal")) (table_arg 24).
Definition empty_item:panSem.v 64:=panSem.RStruct[ValWord(n2w 0);ValWord(n2w 0);ValWord(n2w 0)].
Definition no_item:prog 64:=panLang.Return(panLang.RStruct[Const(n2w 0);Const(n2w 0);Const(n2w 0)]).
Theorem item_return_cases {F} (s t:state 64 F) tab index count ret:
has_word s(strlit "t")tab ->has_word s(strlit "ordinal")index ->leaf_table_slot s tab 24 count ->
evaluate(item_body,s)=(Some(panSem.Return ret),t) ->
ret=empty_item \/ (w2n index<w2n count /\evaluate(item_leaf_tail,s)=(Some(panSem.Return ret),t)).
Proof.
intros T I [D C] E;change(evaluate(Seq(If item_guard_expr no_item Skip)item_leaf_tail,s)=(Some(panSem.Return ret),t)) in E.
rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _)) in E.
unfold item_guard_expr in E;cbn [evaluate_body eval] in E;rewrite I,(header_read_at _ _ _ _ T D C) in E.
cbn [ValWord word_cmp] in E;rewrite word_lo_w2n in E.
destruct(N.ltb_spec(w2n index)(w2n count)) as[In|Out];
cbn [negb] in E.
- change(evaluate(item_leaf_tail,s)=(Some(panSem.Return ret),t)) in E || idtac.
rewrite ?(evaluate_eqn Skip) in E;right;auto.
- change(evaluate(no_item,s)=(Some(panSem.Return ret),t)) in E || idtac.
rewrite ?(evaluate_eqn no_item) in E;cbn [no_item evaluate_body eval extra.OPT_MMAP] in E.
change((Some(panSem.Return empty_item),empty_locals s)=(Some(panSem.Return ret),t)) in E.
injection E as <- _;left;reflexivity.
Qed.
End Qz801.

Module Qz802.
Import Base.
Import words.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Qza0 Qz163 Qza1 Qza2 Qz1d0 Qzd Qzf.
Open Scope N_scope.
Import Qz1dd.
Import Qz7f7.
Import Ast.
Import Qz7f8 Qz248.
Import string.
Import Qz7f9 Qz7fb Qz7b2.
Import Qz7f2 Qz30f Qz310 Qz7fa Qzb.
Import list.
Import asm.
Import Qz1d6 Qz800 Qz7ff Qz7fe Qz15 Qz801 Qz1e3.
Local Abbreviation union_body := (function_body guestFn_htab_union_into).
Local Abbreviation item_body := (function_body guestFn_htab_item).
Local Abbreviation setter := (function_body guestFn_htab_set).
Definition binds_item(p:prog 64):=match p with DecCall _ _ f _ _=>bool_decide(f=strlit "htab_item")|_=>false end.
Example item_scope_layout:
scope_route item_route union_exact_set union_body /\
forallb(excluded_entry binds_item union_helper)(functions guestAst)=true /\
local_path_check(strlit "src")union_helper union_body=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Local Opaque evaluate guest_table.
Lemma item_call_words {F} (x:state 64 F) ls rt src:
code x=guest_table ->has_word x(strlit "src")src ->Qz1d0.entry_call x(strlit "htab_item")
[Var Local(strlit "src");Var Local(strlit "i")]item_body ls rt ->
exists i,FLOOKUP ls(strlit "t")=Some(ValWord src) /\FLOOKUP ls(strlit "ordinal")=Some(ValWord i).
Proof.
intros C Src (vals & Args & Look & Clock);cbn [extra.OPT_MMAP eval] in Args;rewrite Src in Args.
destruct(FLOOKUP(locals x)(strlit "i")) as[v|] eqn:Idx in Args;[|discriminate Args];injection Args as <-.
unfold lookup_code in Look;rewrite C,item_decl in Look;destruct(_ && _)%bool eqn:Good in Look;[|discriminate Look].
injection Look as <- <-;apply andb_true_iff in Good as(_ & Sh);apply bool_decide_spec in Sh.
inversion Sh;subst;match goal with H:list.LIST_REL _ [_] [_] |- _=>inversion H;subst end.
match goal with H:snd (_,One)=shape_of v |- _=>destruct(shaped_one v(eq_sym H)) as(i & ->) end.
eexists;split;reflexivity.
Qed.
End Qz802.

Module Qz803.
Import Base.
Import words.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Qza0 Qz163 Qza1 Qza2 Qz1d0 Qzd Qzf.
Open Scope N_scope.
Import Qz1dd.
Import Qz7f7.
Import Ast.
Import Qz7f8 Qz248.
Import string.
Import Qz7f9 Qz7fb Qz7b2.
Import Qz7f2 Qz30f Qz310 Qz7fa Qzb.
Import list.
Import asm.
Import Qz1d6 Qz800 Qz7ff Qz7fe Qz15 Qz801 Qz1e3.
Local Abbreviation union_body := (function_body guestFn_htab_union_into).
Local Abbreviation item_body := (function_body guestFn_htab_item).
Local Abbreviation setter := (function_body guestFn_htab_set).
Import Qz802 Qz96 Qzb0 Qz19a Qz1bd.
Local Opaque evaluate guest_table.
Definition classified_rows {F} (s:state 64 F) tab (accept:word 64 -> Prop) :=
exists count,leaf_table_slot s tab 24 count /\ forall index,w2n index<w2n count ->
exists keys stride ord leaf,leaf_table_slot s tab 32 keys /\leaf_table_slot s tab 8 stride /\
leaf_table_slot s tab 48 ord /\memory s(order_slot ord index)=Word leaf /\accept (keys+leaf*stride)%w.
Theorem classified_item_return {F}(s t:state 64 F) tab index accept ret:
has_word s(strlit "t")tab ->has_word s(strlit "ordinal")index ->
classified_rows s tab accept ->evaluate(item_body,s)=(Some(panSem.Return ret),t) ->
ret=empty_item \/ exists key value,ret=panSem.RStruct[ValWord(n2w 1);ValWord key;value] /\
accept key.
Proof.
intros T I (count & C & Rows) Run;destruct(item_return_cases _ _ _ _ _ _ T I C Run) as [E|(In & Body)];
[now left|right]. destruct(Rows index In)as(keys & stride & ord & leaf & K & S & O & Read & Fits).
destruct(item_tail_key _ _ _ _ _ _ _ _ _ T I K S O Read Body) as(v & E).
do 2 eexists;split;[exact E|exact Fits].
Qed.

Theorem classified_union_operands {F}(initial start entry:state 64 F) src dst accept:
code initial=guest_table ->reached Qz15.entry_call initial union_body start ->
has_word start(strlit "src")src ->has_word start(strlit "dst")dst ->reached union_body start setter entry ->
classified_rows entry src accept ->
exists key value,has_word entry(strlit "t")dst /\has_word entry(strlit "key")key /\
has_word entry(strlit "value")value /\ accept key.
Proof.
intros C Scope Src Dst At Placed;pose proof(path_code _ _ C _ _ Scope) as Code.
destruct(union_setter_arguments start entry dst Code Dst At) as(caller & key & value & Site & T & K & V & Project & Frame).
destruct(scoped_key_from_item _ initial start caller key C Scope (proj1 item_scope_layout) Site Project)
as(x & en & finish & ret & (ls & rt & Enter & ->) & X & En & Run & -> & flag & Flag & Nonzero).
pose proof(checked_local_at_site binds_item union_helper (strlit "src") union_body start
(proj1(proj2 item_scope_layout)) Code (proj2(proj2 item_scope_layout)) item_binding x X eq_refl) as Eq.
assert(Sx:has_word x(strlit "src")src) by(unfold has_word;rewrite Eq;exact Src).
destruct(item_call_words x ls rt src (path_code _ _ Code _ _ X) Sx Enter) as(i & Tab & Ord).
pose proof(read_only_observation (fun s:state 64 F=>s)(fun _=>false)
ltac:(intros f H;discriminate H) item_body eq_refl _ _ _ (path_code _ _ Code _ _ En) Run) as Fr.
assert(P:classified_rows(set_locals ls(dec_clock x))src accept).
{ change(classified_rows(state_frame(set_locals ls(dec_clock x)))src accept).
change(classified_rows(state_frame entry)src accept) in Placed.
rewrite Frame in Placed;change(classified_rows(state_frame finish)src accept) in Placed.
rewrite <-Fr;exact Placed. }
destruct(classified_item_return (set_locals ls(dec_clock x)) finish src i accept ret Tab Ord P Run) as[->|(other & v & -> & Fits)].
- change(eval (set_var(strlit "s")empty_item(set_locals(locals x)finish))
(Cmp NotEqual (RField 0(Var Local(strlit "s"))) (panLang.Const(n2w 0)))=Some(ValWord flag)) in Flag;cbn [eval set_var set_locals locals empty_item] in Flag;rewrite FLOOKUP_UPDATE in Flag.
injection Flag as <-;exfalso;apply Nonzero;reflexivity.
- cbn [eval set_var set_locals locals] in Project;rewrite FLOOKUP_UPDATE in Project;injection Project as <-.
exists other,value;repeat split;assumption.
Qed.
End Qz803.

Module Qz804.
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
Import Qzf Qzd Qzb Qz8a Qzb0 Qz1e Qza1 Qza2 Qz8e Qz3c6 Qz9b Qz2e9 Qz9c Qz96 Qz19b Qz3cf Qz7b2 Qzc0 Qz197 Qz9d Qz1a0.

Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qz1d0 Qz1dd Qz209 Qz7d2 Qz7d8 Qz7b0 Qz7d6 Qz7ca Qz7ad Qz15.

Import Qz7da Qz7d9 Qz7b1.
Import Qz1e3 Qz7db Qz7ee Qz7ef Qz7e9 Qz5bd Qz19f Qz1c0 Qz1b6 Qz1a0.
Import Qz7f0 Qz7f2 Qz7f1 Qza0.
Import Qz7f3 Qz51e Qz5da Qz432.
Import Qz5bf Qz5be Qz55b.
Import alignment.
Import Qz7f4 Qz7f5 Qz382.
Import Qz5c9.
Import Qz7f6 Qz525 Qz5c7.

Import Qz7fc Qz7fb.

Import Qz7fd Qz802.
Local Abbreviation union_body := (function_body guestFn_htab_union_into).
Local Abbreviation setter := (function_body guestFn_htab_set).
Section Union.
Context {F:Type} (initial start:state 64 F) (src dst:word 64).
Hypothesis M:mapped initial.
Hypothesis Reach:reached Qz15.entry_call initial union_body start.
Hypothesis Src:has_word start(strlit "src")src.
Hypothesis Dst:has_word start(strlit "dst")dst.
Hypothesis Base:sourceBase<=w2n dst.








End Union.
End Qz804.

Module Qz805.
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
Import Qz192 Qz1f Qz12c Qz9c Qz171.
Import asm.
Import Qz193 Qz13a Qz9d Qz129.
Import Qz194 Qz8b.
Import Qz195.
Import Qz197.
Import Qz1a7.
Import Qz196 Qz1e Qzf6 Qz70 Qz6f Qzeb Qzbf.
Import Qz1a8 Qz1d0 Qz1a9.
Import alignment.
Import Qz571.
Import Qz18e.
Import Qzb Qzb0 Qz6f Qzeb Qz19e Qz1b5 Qz1ae Qz1e Qzfc Qz175 Qz191 Qz12c.
Import Qz1a0 Qz19b Qz96 Qz9b Qz9c Qz9d Qz99 Qzc7 Qzc4 Qz8a Qzf Qzd Qz19d Qz199 Qzb4 Qz197 Qz22 Qz136 Qz1b8 Qzfe Qzd5.
Import Qz1b9.
Import Qz1bf.
Import Qz54e Qz52e Qz572 Qz327.
Import Qz195 Qz573 Qz574.
Import Qz129 Qz575.
Import Qz52f.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Import Qz572 Qz574 Qz571 Qz18e Qz19d.
Import Parameters SourceSemantics.
Import Qz318 Qz577 Qz1bf Qz1a0 Qz537 Qz1e Qz96.
Import Qz1b9 Qz19a Qz1bd.
Import Qz1ba.
Import Qz1bb Qz570 Qz515 Qz531 Qz53c.
Import Qz576.
Import Qz57a Qz57b.
Theorem grow_call_order_cells {F} (s t:state 64 F) tab heap old cap stride:
code s=guest_table ->has_word s(strlit "t")tab ->growth_header s tab heap cap stride ->
w2n tab+88<=w2n heap ->w2n heap<=w2n heap_limit ->
gas_cell s tab 48=Word old ->aligned 3 old ->w2n tab+88<=w2n old ->w2n old+8*(cap+1)<=w2n heap ->
growth_fits cap stride ->allocated_growth_fits cap stride ->evaluate(grow_call,s)=(None,t) ->
exists nodes,gas_cell t tab 48=Word nodes /\aligned 3 nodes /\w2n heap<=w2n nodes /\
forall i,w2n i<=cap ->memory t(order_slot nodes i)=memory s(order_slot old i).
Proof.
intros C T (Hp & D & Cap & Ds & S) Low Lim Old Al Lo Hi Fit Large E;unfold grow_call in E.
rewrite evaluate_eqn in E;cbn [evaluate_body extra.OPT_MMAP eval] in E;rewrite T in E;cbn [option.OPTION_BIND Basics.compose] in E.
assert (Fn:FLOOKUP guest_table (strlit "htab_grow")=Some([(strlit "t",One)],(function_body guestFn_htab_grow,One))) by (vm_compute;reflexivity).
unfold lookup_code in E;rewrite C,Fn in E;destruct (_ && _)%bool in E;try discriminate E.
destruct (clock s=?0) in E;try discriminate E;rewrite fix_clock_evaluate in E.
lazymatch type of E with context[evaluate(_,?st)]=>set (entry:=st) in * end.
destruct (evaluate(function_body guestFn_htab_grow,entry)) as [[r|] u] eqn:R;[destruct r|];try discriminate E.
destruct (negb _) in E;try discriminate E;injection E as <-.
exact(grown_table_preserves_order_slots entry u tab heap old cap stride _ C eq_refl Hp Low Lim D Cap Ds S Old Al Lo Hi Fit Large R).
Qed.
Lemma grow_call_preserves_root {F} (s t:state 64 F) tab heap cap stride:
code s=guest_table ->has_word s(strlit "t")tab ->growth_header s tab heap cap stride ->
w2n tab+88<=w2n heap ->w2n heap<=w2n heap_limit ->growth_fits cap stride ->allocated_growth_fits cap stride ->
evaluate(grow_call,s)=(None,t) ->gas_cell t tab 56=gas_cell s tab 56.
Proof.
intros C T (Hp & D & Cap & Ds & S) Low Lim Fit Large E;unfold grow_call in E.
rewrite evaluate_eqn in E;cbn [evaluate_body extra.OPT_MMAP eval] in E;rewrite T in E;cbn [option.OPTION_BIND Basics.compose] in E.
assert (Fn:FLOOKUP guest_table (strlit "htab_grow")=Some([(strlit "t",One)],(function_body guestFn_htab_grow,One))) by (vm_compute;reflexivity).
unfold lookup_code in E;rewrite C,Fn in E;destruct (_ && _)%bool in E;try discriminate E.
destruct (clock s=?0) in E;try discriminate E;rewrite fix_clock_evaluate in E.
lazymatch type of E with context[evaluate(_,?st)]=>set (entry:=st) in * end.
destruct (evaluate(function_body guestFn_htab_grow,entry)) as [[r|] u] eqn:R;[destruct r|];try discriminate E.
destruct (negb _) in E;try discriminate E;injection E as <-.
exact(growth_root_header entry u tab heap cap stride 56 _ eq_refl C eq_refl Hp Low Lim D Cap Ds S Fit Large R).
Qed.
End Qz805.

Module Qz806.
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
Import Qz192 Qz1f Qz12c Qz9c Qz171.
Import asm.
Import Qz193 Qz13a Qz9d Qz129.
Import Qz194 Qz8b.
Import Qz195.
Import Qz197.
Import Qz1a7.
Import Qz196 Qz1e Qzf6 Qz70 Qz6f Qzeb Qzbf.
Import Qz1a8 Qz1d0 Qz1a9.
Import alignment.
Import Qz571.
Import Qz18e.
Import Qzb Qzb0 Qz6f Qzeb Qz19e Qz1b5 Qz1ae Qz1e Qzfc Qz175 Qz191 Qz12c.
Import Qz1a0 Qz19b Qz96 Qz9b Qz9c Qz9d Qz99 Qzc7 Qzc4 Qz8a Qzf Qzd Qz19d Qz199 Qzb4 Qz197 Qz22 Qz136 Qz1b8 Qzfe Qzd5.
Import Qz1b9.
Import Qz1bf.
Import Qz54e Qz52e Qz572 Qz327.
Import Qz195 Qz573 Qz574.
Import Qz129 Qz575.
Import Qz52f.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Import Qz572 Qz574 Qz571 Qz18e Qz19d.
Import Parameters SourceSemantics.
Import Qz318 Qz576 Qz577 Qz1bf Qz1a0 Qz537 Qz1e Qz96.
Import Qz57a Qz57b Qz1b9 Qz19a Qz1bd.
Import Qz1ba.
Import Qz1b6 Qz19c Qz54f Qz1bb.
Import Qz7e2 Qz572 Qz515.
Import Qz805 Qz531 Qz579.
Theorem growing_allocator_contents {F} (s t:state 64 F) tab heap old order idx cap stride ret:
code s=guest_table ->array_ranges tab old order cap ->gas_cell s tab 40=Word old ->gas_cell s tab 48=Word order ->
has_word s(strlit "t")tab ->node_header s tab(n2w 0)idx cap stride ->heap_ptr_at s heap ->w2n heap<=w2n heap_limit ->
aligned 3 old ->aligned 3 order ->w2n order+(cap+1)*8<=w2n heap ->cap<w2n idx ->
growth_fits cap stride ->allocated_growth_fits cap stride ->
evaluate(function_body guestFn_htab_new_node,s)=(Some(panSem.Return ret),t) ->
exists nodes ord,gas_cell t tab 40=Word nodes /\gas_cell t tab 48=Word ord /\
aligned 3 nodes /\aligned 3 ord /\w2n heap<=w2n nodes /\array_ranges tab nodes ord (2*cap) /\
gas_cell t tab 56=gas_cell s tab 56 /\
(forall i lane,w2n i<=cap ->lane<4 ->memory t(node_field_word nodes i(n2w(8*lane)))=memory s(node_field_word old i(n2w(8*lane)))) /\forall j,w2n j<=cap ->memory t(order_slot ord j)=memory s(order_slot order j).
Proof.
intros Code R Old OldOrd T Head Hp Lim Al AO Size Grow Fit Large Run.
pose proof R as (Lo & NR & OR);assert(Low:w2n tab+88<=w2n heap) by lia.
assert(Small:cap<dimword 64) by(pose proof(w2n_lt idx);lia).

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
destruct (seq_return_after _ _ _ _ _ (fun a b r R=>Qz171.falls_through_sound (If grow_node_test grow_call panLang.Skip) eq_refl a b _ R) Tail) as (u & Guard & End).

destruct (Head 80 _ (or_intror(or_intror(or_introl eq_refl)))) as (Dc & C).
destruct (Head 8 _ (or_intror(or_intror(or_intror eq_refl)))) as (Ds & S).
assert (H:growth_header two tab heap cap stride) by (unfold growth_header;auto).
assert (Test:eval two grow_node_test=Some(ValWord(n2w 1))).
{ unfold grow_node_test;cbn [eval];rewrite (header_read_at two tab 80 _ T2 Dc C).
assert (I:has_word two (strlit "next") idx) by apply bind_same;rewrite I;cbn [ValWord word_cmp];rewrite word_lo_w2n,w2n_n2w,N.mod_small by exact Small.
destruct (N.ltb_spec cap (w2n idx));[reflexivity|lia]. }
rewrite evaluate_eqn in Guard;cbn [evaluate_body] in Guard;rewrite Test in Guard;change (evaluate(grow_call,two)=(None,u)) in Guard.
assert(Tu:has_word u(strlit "t")tab) by(unfold has_word;rewrite(proj1(discard_done _ _ _ _ Guard));exact T2).
pose proof(grow_call_header two u tab heap cap stride 64 ltac:(auto) Code T2 H Low Lim Fit Large Guard) as K.
change(gas_cell u tab 64=gas_cell two tab 64) in K.
assert(Slot:leaf_table_slot u tab 64 idx) by(split;[rewrite(proj1(evaluate_invariants _ _ _ _ Guard));exact Dn|rewrite K;exact Nv]).
destruct(grow_call_heap two u tab heap cap stride Code T2 H Low Lim Fit Large Guard) as (((nodes & ord & R2 & _ & _ & _ & NP & OP) & _) & _).
destruct(grow_call_node_cells two u tab heap old cap stride Code T2 H Low Lim Old Al Lo ltac:(lia) Fit Large Guard) as (copied & Ptr & AN & Above & Copy).
destruct(grow_call_order_cells two u tab heap order cap stride Code T2 H Low Lim OldOrd AO ltac:(lia) ltac:(lia) Fit Large Guard) as (slots & OPtr & AOrd & _ & OrdCopy).
rewrite NP in Ptr;injection Ptr as <-;rewrite OP in OPtr;injection OPtr as <-.
pose proof R2 as (Lo2 & NR2 & OR2).
pose proof(finish_node_footprint u finish tab idx ret Tu Slot End) as Keep.
assert(Header:forall f,f<64 ->gas_cell finish tab f=gas_cell u tab f).
{ intros f SmallF;unfold gas_cell;apply Keep;intro Eq;apply offset_equal in Eq;[lia|change(f<18446744073709551616);lia|reflexivity]. }
exists nodes,ord;split;[change(gas_cell finish tab 40=Word nodes);rewrite Header by lia;exact NP|].
split;[change(gas_cell finish tab 48=Word ord);rewrite Header by lia;exact OP|].
split;[exact AN|split;[exact AOrd|split;[exact Above|split;[exact R2|]]]].
split;[change(gas_cell finish tab 56=gas_cell two tab 56);rewrite Header by lia;exact(grow_call_preserves_root two u tab heap cap stride Code T2 H Low Lim Fit Large Guard)|split].
- intros i lane I L;change(memory finish(node_field_word nodes i(n2w(8*lane)))=memory two(node_field_word old i(n2w(8*lane)))).
rewrite Keep;[exact(Copy i lane I L)|intro Eq;apply(f_equal w2n) in Eq;rewrite array_field_address,!frame_slot_offset in Eq by(pose proof(w2n_lt ord);lia);lia].
- intros j J;change(memory finish(order_slot ord j)=memory two(order_slot order j)).
rewrite Keep;[exact(OrdCopy j J)|intro Eq;apply(f_equal w2n) in Eq;rewrite(order_slot_unsigned ord j (2*cap) OR2 ltac:(lia)),frame_slot_offset in Eq by(pose proof(w2n_lt nodes);lia);lia].
Qed.
End Qz806.

Module Qz807.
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
Import Qz192 Qz1f Qz12c Qz9c Qz171.
Import asm.
Import Qz193 Qz13a Qz9d Qz129.
Import Qz194 Qz8b.
Import Qz195.
Import Qz197.
Import Qz1a7.
Import Qz196 Qz1e Qzf6 Qz70 Qz6f Qzeb Qzbf.
Import Qz1a8 Qz1d0 Qz1a9.
Import alignment.
Import Qz571.
Import Qz18e.
Import Qzb Qzb0 Qz6f Qzeb Qz19e Qz1b5 Qz1ae Qz1e Qzfc Qz175 Qz191 Qz12c.
Import Qz1a0 Qz19b Qz96 Qz9b Qz9c Qz9d Qz99 Qzc7 Qzc4 Qz8a Qzf Qzd Qz19d Qz199 Qzb4 Qz197 Qz22 Qz136 Qz1b8 Qzfe Qzd5.
Import Qz1b9.
Import Qz1bf.
Import Qz54e Qz52e Qz572 Qz327.
Import Qz195 Qz573 Qz574.
Import Qz129 Qz575.
Import Qz52f.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Import Qz572 Qz574 Qz571 Qz18e Qz19d.
Import Parameters SourceSemantics.
Import Qz318 Qz576 Qz577 Qz1bf Qz1a0 Qz537 Qz1e Qz96.
Import Qz57c Qz198 Qz19a Qz568 Qz569.
Theorem relocate_staged_leaf {F} (s t:state 64 F) tab old prior nodes order root bytes pos nl cap live tag p n d:
mapped t ->sourceBase<=w2n nodes ->aligned 3 nodes ->array_ranges tab nodes order (2*cap) ->
memaddrs t=memaddrs s ->gas_cell t tab 56=gas_cell s tab 56 ->
(forall i k,w2n i<=cap ->k<4 ->memory t(node_field_word nodes i(n2w(8*k)))=memory s(node_field_word old i(n2w(8*k)))) ->
(forall j,w2n j<=cap ->memory t(order_slot order j)=memory s(order_slot prior j)) ->
w2n nl<=cap ->w2n(pos+n2w 1)%w<=cap ->
staged_leaf_index s tab old prior root bytes pos nl cap live tag ->insertion_parent live tag(recorded_edge s old)root d p n ->
staged_leaf_index t tab nodes order root bytes pos nl (2*cap) live tag /\insertion_parent live tag(recorded_edge t nodes)root d p n.
Proof.
intros M Base Al (Lo & NR & OR) Dom H Copy OC BL Count ((D & Root) & Tree & (Tag & DT) & Back & Entries) Par.
change(w2n heap_limit) with 2952790016 in OR;pose proof Tree as (_ & _ & B & _).
assert(Domain:forall i k,w2n i<=cap ->k<4 ->memaddrs t(node_field_word nodes i(n2w(8*k)))).
{ intros i k Ix K;rewrite(proj2 M);apply heap_word_access;rewrite array_field_address.
- rewrite frame_slot_offset by(pose proof(w2n_lt order);lia);lia.
- rewrite frame_slot_offset by(pose proof(w2n_lt order);lia);change(w2n nodes+8*(4*w2n i+k)<2952790016);lia.
- apply aligned_iff;rewrite frame_slot_offset by(pose proof(w2n_lt order);lia).
apply aligned_iff in Al;change(w2n nodes mod 8=0) in Al;change((w2n nodes+8*(4*w2n i+k)) mod 8=0);lia. }
assert(Tr:rollback_tree t nodes root(bytes*n2w 8)%w cap live tag).
{ apply(rollback_tree_lane_transfer s t old nodes root _ cap live tag Tree).
intros i off L In;assert(Ix:w2n i<=cap) by exact(B i L).
assert(Lane:exists k,off=8*k /\ k<4).
{ destruct In as [<-|[<-|[<-|[<-|[]]]]];[exists 0|exists 1|exists 2|exists 3];split;reflexivity. }
destruct Lane as (k & -> & K);split;[exact(Copy i k Ix K)|intros _;exact(Domain i k Ix K)]. }
split.
- split;[split;[rewrite Dom;exact D|rewrite H;exact Root]|split].
+ destruct Tr as (O & Top & Bound & Parents);split;[exact O|split;[exact Top|split]].
* intros i L;specialize(Bound i L);lia.
* intros i L Leaf;destruct(Parents i L Leaf) as (Ord & Parent);split;[lia|].
intros Diff;destruct(Parent Diff) as (V & Internal & Grand);split;[exact V|split;[exact Internal|lia]].
+ split;[split;[unfold node_link;change 24 with (8*3);rewrite Copy by lia;exact Tag|exact(Domain nl 3 BL ltac:(lia))]|].
split;[unfold node_link;change 16 with (8*2);rewrite Copy by lia;exact Back|].
intros j J;destruct(Entries j J) as (i & Val & L);exists i;split;[rewrite OC by lia;exact Val|exact L].
- destruct Par as [R|(V & Cut & Edge)];[left;exact R|right;split;[exact V|split;[exact Cut|]]].
pose proof(Copy p 1 (B p V) ltac:(lia)) as Left;pose proof(Copy p 2 (B p V) ltac:(lia)) as Right.
change(8*1) with 8 in Left;change(8*2) with 16 in Right;unfold recorded_edge,node_link in *;rewrite Left,Right;exact Edge.
Qed.
End Qz807.

Module Qz808.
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
Import Qz192 Qz1f Qz12c Qz9c Qz171.
Import asm.
Import Qz193 Qz13a Qz9d Qz129.
Import Qz194 Qz8b.
Import Qz195.
Import Qz197.
Import Qz1a7.
Import Qz196 Qz1e Qzf6 Qz70 Qz6f Qzeb Qzbf.
Import Qz1a8 Qz1d0 Qz1a9.
Import alignment.
Import Qz571.
Import Qz18e.
Import Qzb Qzb0 Qz6f Qzeb Qz19e Qz1b5 Qz1ae Qz1e Qzfc Qz175 Qz191 Qz12c.
Import Qz1a0 Qz19b Qz96 Qz9b Qz9c Qz9d Qz99 Qzc7 Qzc4 Qz8a Qzf Qzd Qz19d Qz199 Qzb4 Qz197 Qz22 Qz136 Qz1b8 Qzfe Qzd5.
Import Qz1b9.
Import Qz1bf.
Import Qz54e Qz52e Qz572 Qz327.
Import Qz195 Qz573 Qz574.
Import Qz129 Qz575.
Import Qz52f.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Import Qz572 Qz574 Qz571 Qz18e Qz19d.
Import Parameters SourceSemantics.
Import Qz318 Qz576 Qz577 Qz1bf Qz1a0 Qz537 Qz1e Qz96.
Import Qz57a Qz57b Qz1b9 Qz19a Qz1bd.
Import Qz1ba.
Import Qz1b6 Qz19c Qz54f Qz1bb.
Import Qz1c0.
Import Qz806 Qz807 Qz57c Qz568 Qz569.
Theorem growing_staged_allocator {F} (s t:state 64 F) tab heap keys old order root size pos nl idx cap stride live tag p n d ret:
let count:=(pos+n2w 1)%w in
mapped s ->sourceBase<=w2n heap ->insertion_table_layout s tab keys old order count size stride cap ->
staged_leaf_index s tab old order root(n2w size)pos nl cap live tag ->insertion_parent live tag(recorded_edge s old)root d p n ->
has_word s(strlit "t")tab ->node_header s tab(n2w 0)idx cap stride ->heap_ptr_at s heap ->w2n heap<=w2n heap_limit ->
aligned 3 old ->aligned 3 order ->w2n order+(cap+1)*8<=w2n heap ->cap<w2n idx<=2*cap ->w2n nl<=cap ->
growth_fits cap stride ->allocated_growth_fits cap stride ->
evaluate(function_body guestFn_htab_new_node,s)=(Some(panSem.Return ret),t) ->
ret=ValWord idx /\exists nodes ord,insertion_table_layout t tab heap nodes ord count size stride (2*cap) /\
staged_leaf_index t tab nodes ord root(n2w size)pos nl (2*cap) live tag /\insertion_parent live tag(recorded_edge t nodes)root d p n.
Proof.
intros count M Base Lay Stage Par T Head Hp Lim Al AO End [Greater Bound] BL Fit Large Run.
destruct Lay as (R & KLo & KEnd & P & Width & Len & Str & K & N & Count & O).
pose proof R as (Lo & NR & OR).
destruct(growing_allocator_contents s t tab heap old order idx cap stride ret (proj1 M) R (proj2 N) (proj2 O) T Head Hp Lim Al AO End Greater Fit Large Run) as (nn & oo & PN & PO & AN & _ & Above & R2 & Root & Copy & OC).
pose proof(proj1(evaluate_invariants _ _ _ _ Run)) as Dom.
destruct(relocate_staged_leaf s t tab old order nn oo root(n2w size)pos nl cap live tag p n d (mapped_preserved _ _ _ _ Run M) ltac:(lia) AN R2 Dom Root Copy OC BL P Stage Par) as (Stage2 & Par2).
assert(Slots:growth_leaf_slots s tab size count).
{ split;[exact Len|split;[exact Count|intros f [->|[->| ->]];first [exact(proj1 K)|exact(proj1 N)|exact(proj1 O)]]]. }
change(w2n heap_limit) with 2952790016 in Lim.
destruct(grown_node_table_layout s t tab heap idx size stride count cap ret (proj1 M) T Head Hp ltac:(lia) Lim ltac:(pose proof(w2n_lt idx);lia) Fit Large Slots (conj Greater Bound) ltac:(lia) Width ltac:(change(dimword 64) with 18446744073709551616;nia) Run)
as (nodes & ord & stop & Layout & _).
pose proof Layout as (_ & _ & _ & _ & _ & _ & _ & _ & [_ Node] & _ & [_ Order]).
rewrite Node in PN;injection PN as <-;rewrite Order in PO;injection PO as <-.
split;[exact(proj1(unused_allocation_header s t tab heap idx cap stride ret (proj1 M) T Head Hp ltac:(lia) Lim ltac:(pose proof(w2n_lt idx);lia) Fit Large Run))|exists nodes,ord;auto].
Qed.
End Qz808.

Module Qz809.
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
Import Qz1a0 Qz19b Qz96 Qz9b Qz9c Qz9d Qz99 Qzc7 Qzc4 Qz8a Qzf Qzd Qz19d Qz199 Qzb4 Qz197 Qz22 Qz136 Qz1b8 Qzfe Qzd5.
Import Qz19c Qzd6 Qz1b5 Qz1b6 Qz1b9.
Import Qz1ba.
Import Qz1bb Qz1b7.
Import Qz195 Qz19a.
Import Qz1bd Qz1bc.
Import Qz1be Qz1bf.
Import Qz1f.

Import Qz522 Qz515 Qz538.
Import Qz53c Qz541.
Import Qz537 Qz198.
Import Qz55c Qz55e.
Import Qz55f.
Import Qz53d Qz560.
Import Qz561 Qz540 Qz523 Qz51f Qz524 Qz1c0.
Import Qz584 Qz1c1 Qz1b3 Qza0.




Import Qz55a Qz582 Qz587 Qz591 Qz559.
Import Qz55d Qz52e.
Import Qz595.
Import Qz5a2 Qz57c.
Lemma move_staged_key_facts {F G}(s:state 64 F)(t:state 64 G) old nodes bits live tag stored copied n witness d nl key side:
ordered_nodes s old bits live tag ->ordered_nodes t nodes bits live tag ->live n ->w2n d<w2n bits ->
link_frame s t old nodes bits live tag ->
(forall i q,(live i \/i=nl) ->w2n q<w2n bits ->key_bit t(copied i)q=key_bit s(stored i)q) ->
key_bit t key d=key_bit s key d ->
staged_key_facts s old bits live tag stored n witness d nl key side ->
staged_key_facts t nodes bits live tag copied n witness d nl key side.
Proof.
intros Old New Sub Small Links Stable External (Facts & Query & Copied & Prior).
pose proof(move_split_key_facts s t old nodes bits live tag stored copied n witness d side Old New Sub Small Links
(fun i q L _ B=>Stable i q (or_introl L) B) Facts) as Part.
destruct Facts as(Path & _).
assert(Witness:live witness) by(exact(proj1(transport_descendant s s old old bits live tag Old n witness ltac:(intros i b _ _;reflexivity) Path Sub))).
split;[exact Part|split;[exact(eq_trans External Query)|split]].
- rewrite(Stable nl d (or_intror eq_refl) Small);exact Copied.
- intros q Before;rewrite(Stable nl q (or_intror eq_refl) ltac:(lia)),(Stable witness q (or_introl Witness) ltac:(lia));exact(Prior q Before).
Qed.
End Qz809.

Module Qz80a.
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
Import Qz192 Qz1f Qz12c Qz9c Qz171.
Import asm.
Import Qz193 Qz13a Qz9d Qz129.
Import Qz194 Qz8b.
Import Qz195.
Import Qz197.
Import Qz1a7.
Import Qz196 Qz1e Qzf6 Qz70 Qz6f Qzeb Qzbf.
Import Qz1a8 Qz1d0 Qz1a9.
Import alignment.
Import Qz571.
Import Qz18e.
Import Qzb Qzb0 Qz6f Qzeb Qz19e Qz1b5 Qz1ae Qz1e Qzfc Qz175 Qz191 Qz12c.
Import Qz1a0 Qz19b Qz96 Qz9b Qz9c Qz9d Qz99 Qzc7 Qzc4 Qz8a Qzf Qzd Qz19d Qz199 Qzb4 Qz197 Qz22 Qz136 Qz1b8 Qzfe Qzd5.
Import Qz1b9.
Import Qz1bf.
Import Qz54e Qz52e Qz572 Qz327.
Import Qz195 Qz573 Qz574.
Import Qz129 Qz575.
Import Qz52f.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Import Qz572 Qz574 Qz571 Qz18e Qz19d.
Import Parameters SourceSemantics.
Import Qz318 Qz576 Qz577 Qz1bf Qz1a0 Qz537 Qz1e Qz96.
Import Qz57a Qz57b Qz1b9 Qz19a Qz1bd.
Import Qz1ba.
Import Qz1b6 Qz19c Qz54f Qz1bb.
Import Qz7e2 Qz572 Qz515.
Import Qz805 Qz531 Qz579.
Import Qz54c Qz591 Qz7e0 Qz7e4 Qz546 Qz559 Qz7de.
Lemma heap_key_byte_not_header (tab heap nodes:word 64) cap stride size (i q:word 64):
w2n tab+88<=w2n heap ->w2n heap+(2*cap+1)*stride<=w2n nodes ->size<=stride ->w2n i<=cap ->w2n q<size*8 ->
byte_align(slot_address heap i stride+n2w(w2n q/8))%w<>(tab+n2w 64)%w.
Proof.
intros Low End Width Bound Q Eq;set(j:=w2n q/8) in *;assert(J:j<size) by(unfold j;apply N.Div0.div_lt_upper_bound;lia).
assert(P:w2n i*stride<=cap*stride) by(apply N.mul_le_mono_r;exact Bound).
pose proof(w2n_lt nodes) as Limit.
assert(Slot:w2n(slot_address heap i stride)=w2n heap+w2n i*stride) by(unfold slot_address;apply byte_offset_value;nia).
apply(f_equal w2n) in Eq;unfold byte_align in Eq;rewrite w2n_align in Eq.
change(w2n(slot_address heap i stride+n2w j)%w) with (w2n(byte_offset(slot_address heap i stride)j)) in Eq.
rewrite byte_offset_value in Eq by nia;rewrite Slot,(frame_slot_offset tab 64) in Eq by lia;change((w2n heap+w2n i*stride+j)/8*8=w2n tab+64) in Eq;lia.
Qed.
Lemma grown_call_key_bit {F}(s t:state 64 F) tab heap keys cap stride lanes size :
stride=8*lanes ->size<=stride ->mapped s ->has_word s(strlit "t")tab ->growth_header s tab heap cap stride ->
sourceBase<=w2n keys ->w2n tab+88<=w2n keys ->w2n keys+(cap+1)*stride<=w2n heap ->
w2n heap<=w2n heap_limit ->aligned 3 keys ->aligned 3 heap ->gas_cell s tab 32=Word keys ->
growth_fits cap stride ->allocated_growth_fits cap stride ->evaluate(grow_call,s)=(None,t) ->
forall i q,w2n i<=cap ->w2n q<size*8 ->key_bit t(slot_address heap i stride)q=key_bit s(slot_address keys i stride)q.
Proof.
intros Str Width M T (Hp & Dc & Cap & Ds & St) Base Low SrcEnd Lim Ak Ah Keys Fit Large E;pose proof(proj1 M) as Code.
destruct(ordinary_call_exit _ _ _ _ _ E Logic.I) as(vs & pc & ls & rt & ret & mid & Args & Look & Body & _ & ->).
cbn [extra.OPT_MMAP eval] in Args;rewrite T in Args;injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "htab_grow")=Some([(strlit "t",One)],(function_body guestFn_htab_grow,One))) by(vm_compute;reflexivity).
unfold lookup_code in Look.
rewrite Code in Look.
rewrite Fn in Look.
destruct(_ && _)%bool in Look;[|discriminate Look].
injection Look as BP LS RT;subst pc ls rt.
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st) in Body end.
exact(grown_table_preserves_key_bits en mid tab heap keys cap stride lanes size ret Str Width M eq_refl Hp Base Low SrcEnd Lim Ak Ah Dc Cap Ds St Keys Fit Large Body).
Qed.
Theorem growing_node_key_bit {F}(s t:state 64 F) tab heap keys idx cap stride lanes size ret :
stride=8*lanes ->size<=stride ->mapped s ->has_word s(strlit "t")tab ->node_header s tab(n2w 0)idx cap stride ->
heap_ptr_at s heap ->sourceBase<=w2n keys ->w2n tab+88<=w2n keys ->w2n keys+(cap+1)*stride<=w2n heap ->
w2n heap<=w2n heap_limit ->aligned 3 keys ->aligned 3 heap ->gas_cell s tab 32=Word keys ->
cap<w2n idx ->growth_fits cap stride ->allocated_growth_fits cap stride ->
evaluate(function_body guestFn_htab_new_node,s)=(Some(panSem.Return ret),t) ->
forall i q,w2n i<=cap ->w2n q<size*8 ->key_bit t(slot_address heap i stride)q=key_bit s(slot_address keys i stride)q.
Proof.
intros Str Width M T Head Hp Base Header SrcEnd Lim Ak Ah Keys Grow Fit Large Run;pose proof(proj1 M) as Code.
assert(Low:w2n tab+88<=w2n heap) by lia;assert(Small:cap<dimword 64) by(pose proof(w2n_lt idx);lia).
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
destruct (seq_return_after _ _ _ _ _ (fun a b r R=>Qz171.falls_through_sound (If grow_node_test grow_call panLang.Skip) eq_refl a b _ R) Tail) as (u & Guard & End).

destruct (Head 80 _ (or_intror(or_intror(or_introl eq_refl)))) as (Dc & C).
destruct (Head 8 _ (or_intror(or_intror(or_intror eq_refl)))) as (Ds & S).
assert (H:growth_header two tab heap cap stride) by (unfold growth_header;auto).
assert (Test:eval two grow_node_test=Some(ValWord(n2w 1))).
{ unfold grow_node_test;cbn [eval];rewrite (header_read_at two tab 80 _ T2 Dc C).
assert (I:has_word two (strlit "next") idx) by apply bind_same;rewrite I;cbn [ValWord word_cmp];rewrite word_lo_w2n,w2n_n2w,N.mod_small by exact Small.
destruct (N.ltb_spec cap (w2n idx));[reflexivity|lia]. }
rewrite evaluate_eqn in Guard;cbn [evaluate_body] in Guard;rewrite Test in Guard;change (evaluate(grow_call,two)=(None,u)) in Guard.
assert(Tu:has_word u(strlit "t")tab) by(unfold has_word;rewrite(proj1(discard_done _ _ _ _ Guard));exact T2).
pose proof(grow_call_header two u tab heap cap stride 64 ltac:(auto) Code T2 H Low Lim Fit Large Guard) as K.
change(gas_cell u tab 64=gas_cell two tab 64) in K.
assert(Slot:leaf_table_slot u tab 64 idx) by(split;[rewrite(proj1(evaluate_invariants _ _ _ _ Guard));exact Dn|rewrite K;exact Nv]).
destruct(grow_call_heap two u tab heap cap stride Code T2 H Low Lim Fit Large Guard) as (((nodes & ord & _ & _ & KeyEnd & _) & _) & _).
pose proof(grown_call_key_bit two u tab heap keys cap stride lanes size Str Width M T2 H Base Header SrcEnd Lim Ak Ah Keys Fit Large Guard) as Copied.
intros i q I Q;transitivity(key_bit u(slot_address heap i stride)q);[|exact(Copied i q I Q)].
change(key_bit finish(slot_address heap i stride)q=key_bit u(slot_address heap i stride)q).
unfold key_bit;f_equal;apply(frame_byte_from_cell _ _ _ _ _ End);apply(finish_node_footprint u finish tab idx ret Tu Slot End).
apply(heap_key_byte_not_header tab heap nodes cap stride size i q Low KeyEnd Width I Q).
Qed.
End Qz80a.

Module Qz80b.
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
Import Qz192 Qz1f Qz12c Qz9c Qz171.
Import asm.
Import Qz193 Qz13a Qz9d Qz129.
Import Qz194 Qz8b.
Import Qz195.
Import Qz197.
Import Qz1a7.
Import Qz196 Qz1e Qzf6 Qz70 Qz6f Qzeb Qzbf.
Import Qz1a8 Qz1d0 Qz1a9.
Import alignment.
Import Qz571.
Import Qz18e.
Import Qzb Qzb0 Qz6f Qzeb Qz19e Qz1b5 Qz1ae Qz1e Qzfc Qz175 Qz191 Qz12c.
Import Qz1a0 Qz19b Qz96 Qz9b Qz9c Qz9d Qz99 Qzc7 Qzc4 Qz8a Qzf Qzd Qz19d Qz199 Qzb4 Qz197 Qz22 Qz136 Qz1b8 Qzfe Qzd5.
Import Qz1b9.
Import Qz1bf.
Import Qz54e Qz52e Qz572 Qz327.
Import Qz195 Qz573 Qz574.
Import Qz129 Qz575.
Import Qz52f.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Import Qz572 Qz574 Qz571 Qz18e Qz19d.
Import Parameters SourceSemantics.
Import Qz318 Qz576 Qz577 Qz1bf Qz1a0 Qz537 Qz1e Qz96.
Import Qz57a Qz57b Qz1b9 Qz19a Qz1bd.
Import Qz1ba.
Import Qz1b6 Qz19c Qz54f Qz1bb.
Import Qz1c0.
Import Qz806 Qz807 Qz57c Qz568 Qz569.
Import Qz808 Qz809 Qz80a Qz5a2 Qz595 Qz591 Qz559 Qz546 Qz54c.
Import Qz3c6 Qz7e4 Qz7e3 Qz7e7.
Definition query_words(key:word 64)(size:N):footprint:=fun a=>exists j,j<size /\a=byte_align(byte_offset key j).
Definition allocated_query (tab heap key:word 64)(size:N):=
forall a,query_words key size a ->w2n a+8<=w2n heap /\outside_array a tab 88.
Lemma query_cell_address key size j:
w2n key+size<=dimword 64 ->j<size ->w2n(byte_align(byte_offset key j))=(w2n key+j)/8*8.
Proof. intros;unfold byte_align;rewrite w2n_align,byte_offset_value by lia;reflexivity. Qed.
Lemma query_below_header (tab heap key:word 64) size:
w2n key+size+7<=w2n tab ->w2n tab<=w2n heap ->allocated_query tab heap key size.
Proof.
intros B H a (j & J & ->);rewrite (query_cell_address key size j) by(pose proof(w2n_lt tab);lia).
unfold outside_array;rewrite (query_cell_address key size j) by(pose proof(w2n_lt tab);lia).
split;[lia|left;lia].
Qed.


Lemma allocating_node_preserves_query {F}(s t:state 64 F) tab heap cap stride next ret key size d:
code s=guest_table ->has_word s(strlit "t")tab ->node_header s tab(n2w 0)next cap stride ->
heap_ptr_at s heap ->w2n tab+88<=w2n heap ->w2n heap<=w2n heap_limit ->cap<dimword 64 ->
growth_fits cap stride ->allocated_growth_fits cap stride ->
evaluate(function_body guestFn_htab_new_node,s)=(Some(panSem.Return ret),t) ->
allocated_query tab heap key size ->w2n d/8<size ->key_bit t key d=key_bit s key d.
Proof.
intros C T Head Hp Room Limit Small Fit Large Run Foot J.
unfold key_bit;f_equal;apply(frame_byte_from_cell _ _ _ _ _ Run).
apply(node_allocation_outside s t tab heap cap stride next ret C T Head Hp Room Limit Small Fit Large Run).
all:destruct(Foot (byte_align(byte_offset key(w2n d/8)))(ex_intro _ (w2n d/8)(conj J eq_refl))) as(Below & Apart).
- exact Below.
- intros off O Eq;apply(f_equal w2n) in Eq;rewrite frame_slot_offset in Eq by
(unfold growth_header_offset in O;pose proof(w2n_lt heap);intuition subst;lia).
unfold growth_header_offset in O;unfold outside_array in Apart;change
(w2n(byte_align(byte_offset key(w2n d/8)))=w2n tab+off) in Eq;intuition subst;lia.
Qed.
End Qz80b.

Module Qz80c.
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
Import Qz192 Qz1f Qz12c Qz9c Qz171.
Import asm.
Import Qz193 Qz13a Qz9d Qz129.
Import Qz194 Qz8b.
Import Qz195.
Import Qz197.
Import Qz1a7.
Import Qz196 Qz1e Qzf6 Qz70 Qz6f Qzeb Qzbf.
Import Qz1a8 Qz1d0 Qz1a9.
Import alignment.
Import Qz571.
Import Qz18e.
Import Qzb Qzb0 Qz6f Qzeb Qz19e Qz1b5 Qz1ae Qz1e Qzfc Qz175 Qz191 Qz12c.
Import Qz1a0 Qz19b Qz96 Qz9b Qz9c Qz9d Qz99 Qzc7 Qzc4 Qz8a Qzf Qzd Qz19d Qz199 Qzb4 Qz197 Qz22 Qz136 Qz1b8 Qzfe Qzd5.
Import Qz1b9.
Import Qz1bf.
Import Qz54e Qz52e Qz572 Qz327.
Import Qz195 Qz573 Qz574.
Import Qz129 Qz575.
Import Qz52f.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Import Qz572 Qz574 Qz571 Qz18e Qz19d.
Import Parameters SourceSemantics.
Import Qz318 Qz576 Qz577 Qz1bf Qz1a0 Qz537 Qz1e Qz96.
Import Qz57a Qz57b Qz1b9 Qz19a Qz1bd.
Import Qz1ba.
Import Qz1b6 Qz19c Qz54f Qz1bb.
Import Qz1c0.
Import Qz806 Qz807 Qz57c Qz568 Qz569.
Import Qz808 Qz809 Qz80a Qz5a2 Qz595 Qz591 Qz559 Qz546 Qz54c.
Import Qz3c6 Qz7e4 Qz7e3 Qz7e7.
Import Qz531 Qz80b Qz7dd Qz55b Qz55a.
Definition disjoint_table_query (tab keys nodes ord:word 64) cap stride key size :=
(w2n key+size<=w2n keys \/ w2n keys+(cap+1)*stride<=w2n key) /\
forall a,query_words key size a ->
outside_array a tab 88 /\outside_array a keys((cap+1)*stride) /\
outside_array a nodes((cap+1)*32) /\outside_array a ord((cap+1)*8).
Lemma query_before_arrays {F}(s:state 64 F) tab keys nodes ord pos size stride cap key:
insertion_table_layout s tab keys nodes ord pos size stride cap ->
allocated_query tab keys key size ->w2n key+size<=w2n keys ->
disjoint_table_query tab keys nodes ord cap stride key size.
Proof.
intros ((Low & NR & OR) & K & KR & _) Foot End;split;[left;exact End|].
intros a Read;destruct(Foot a Read) as(B & H);split;[exact H|].
split;[left;lia|split;left;lia].
Qed.
Lemma region_byte_addresses tab keys nodes ord cap stride key size:
array_ranges tab nodes ord cap ->disjoint_table_query tab keys nodes ord cap stride key size ->
forall j,j<size ->let a:=byte_align(byte_offset key j) in
outside_array a keys((cap+1)*stride) /\away_from_links tab nodes cap a /\
forall i,w2n i<=cap ->a<>order_slot ord i.
Proof.
intros R (_ & All) j J a;destruct(All a(ex_intro _ j(conj J eq_refl))) as(H & K & N & O).
pose proof R as(Low & NR & OR);split;[exact K|split;[split|]].
- intros off B E;apply(f_equal w2n) in E;rewrite frame_slot_offset in E by(pose proof(w2n_lt nodes);lia);destruct H;lia.
- intros i off I B E;apply(f_equal w2n) in E;assert(S:w2n(n2w off:word 64)=off)
by(rewrite w2n_n2w,N.mod_small;[reflexivity|change(dimword 64) with 18446744073709551616;lia]).
rewrite(bounded_node_field nodes i(n2w off)cap ltac:(pose proof(w2n_lt ord);lia) I ltac:(lia)),S in E;destruct N;lia.
- intros i I E;apply(f_equal w2n) in E;rewrite(order_slot_unsigned _ _ _ OR I) in E;destruct O;lia.
Qed.
Theorem leaf_preserves_disjoint_query {F}(s t:state 64 F) tab next size stride keys nodes ord pos cap value key ret:
mapped s ->has_word s(strlit "t")tab ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->
node_header s tab(n2w 0)next cap stride ->w2n next<=cap ->w2n pos<cap ->
insertion_table_layout s tab keys nodes ord pos size stride cap ->
disjoint_table_query tab keys nodes ord cap stride key size ->
evaluate(function_body guestFn_htab_new_leaf,s)=(Some(panSem.Return ret),t) ->
forall d,w2n d<size*8 ->key_bit t key d=key_bit s key d.
Proof.
intros M T V Head Bound Pos Layout Apart Run d Width.
set(j:=w2n d/8);assert(J:j<size) by(unfold j;apply N.Div0.div_lt_upper_bound;lia).
destruct(region_byte_addresses tab keys nodes ord cap stride key size (proj1 Layout) Apart j J)
as(K & (H & N) & O).
pose proof Layout as(_ & _ & _ & _ & W & _).
unfold key_bit;fold j;f_equal;apply(frame_byte_from_cell _ _ _ _ _ Run).
apply(unused_leaf_write_exclusions s t tab next size stride keys nodes ord pos cap value ret M T V Head Bound Pos Layout Run).
- change(w2n(byte_align(byte_offset key j))+8<=w2n keys+w2n next*stride \/ w2n keys+w2n next*stride+size<=w2n(byte_align(byte_offset key j))).
destruct K as[K|K];[left;lia|right];pose proof(N.mul_le_mono_r _ _ stride Bound);rewrite N.mul_add_distr_r,N.mul_1_l in K;lia.
- intros(off & In & Eq);apply(N next off Bound ltac:(cbn [List.In] in In;lia));exact Eq.
- apply O;lia.
- apply H;lia.
- apply H;lia.
Qed.
End Qz80c.

Module Qz80d.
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
Import Qz55b Qz5b1.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz1a0 Qz19b Qz96 Qz9b Qz9c Qz9d Qz99 Qzc7 Qz8a Qz19d Qz199 Qzb4 Qz197 Qz22 Qz136 Qz1b8 Qzfe Qzd5.
Import Qz19c Qzd6 Qz1b6 Qz1b9.
Import Qz1ba.
Import Qz1bb Qz1b7.
Import Qz1bc Qz195 Qz19a.
Import Qz1bd.
Import Qz1be Qz1bf.
Import Qz1f.

Import Qz522 Qz515 Qz537 Qz538.
Import Qz53c Qz541.
Import Qz198 Qz52e.
Import Qz55c Qz55d Qz55e.
Import Qz55f.
Import Qz53d Qz560.
Import Qz56f Qz564 Qz566 Qz570 Qz568 Qz569.
Import alignment.
Import Qz559 Qz5a2 Qz595 Qz591 Qz598 Qz54c Qz546 Qz55a Qz5a6 Qz57c Qz592 Qz587 Qz582.
Import Qz545 Qz809 Qz512 Qz5a4 Qz5a5.

Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qz1c0 Qz5a7 Qz51f Qz561 Qz5aa Qz5b0 Qz5af.
Import Qz80c.
Theorem initialize_region_split {F}(s t:state 64 F) tab keys nodes order size stride cap root pos ni nl n p d live tag key witness side ret:
let bits:=(n2w size*n2w 8)%w in let stored:=fun i=>slot_address keys i stride in
leaf_array_layout s tab ni size stride keys nodes order(pos+n2w 1)%w cap ->
staged_leaf_index s tab nodes order root(n2w size)pos nl cap live tag ->
insertion_parent live tag(recorded_edge s nodes)root d p n ->~live ni ->ni<>nl ->w2n nl<=cap ->live n ->
w2n d<w2n bits ->staged_key_facts s nodes bits live tag stored n witness d nl key side ->
w2n keys+(cap+1)*stride<=w2n nodes ->size<=stride ->disjoint_table_query tab keys nodes order cap stride key size ->w2n key+size<=dimword 64 ->
has_word s(strlit "n")ni ->has_word s(strlit "t")tab ->has_word s(strlit "bit")d ->
evaluate(internal_after_alloc,s)=(Some(panSem.Return ret),t) ->
ret=ValWord ni /\initialized_split t tab keys nodes order root size stride pos ni nl n p d cap live tag /\
staged_key_facts t nodes bits live tag stored n witness d nl key side.
Proof.
intros bits stored Lay Stage Par Fresh Dist BL Sub Small Facts Room Width Sep Fit Id T Bit Run.
destruct(initialized_split_after_alloc s t tab keys nodes order root size stride pos ni nl n p d cap live tag ret Lay Stage Par Fresh Dist BL Id T Bit Run) as(Ret & Result).
split;[exact Ret|split;[exact Result|]].
pose proof Lay as(Range & BI & _ & Low & _ & _ & _ & _ & _ & Ns & _).
pose proof Stage as(_ & (Tree & _ & Bounds & _) & _);pose proof Result as(_ & (_ & (Tree2 & _) & _) & _).
destruct(initialize_internal_frame s t tab nodes order ni cap d ret Range BI Id T Bit Ns Run) as(_ & _ & _ & Other & _).
destruct(initialize_internal_effect s t tab nodes ni d ret T Id Bit Ns Run) as(_ & _ & Writes).
assert(Bytes:forall a,away_from_links tab nodes cap(byte_align a) ->loaded_byte t a=loaded_byte s a).
{ intros a (_ & Nodes);apply(frame_byte_from_cell _ _ _ _ _ Run);rewrite Writes,initialized_word_elsewhere;[reflexivity|].
intros(off & In & Eq);apply(Nodes ni off BI ltac:(cbn [List.In] in In;lia));exact Eq. }
assert(BoundD:w2n bits<=size*8) by(unfold bits;rewrite word_mul_n2w,w2n_n2w;apply N.Div0.mod_le).
apply(move_staged_key_facts s t nodes nodes bits live tag stored stored n witness d nl key side Tree Tree2 Sub Small).
- intros i b V _;unfold node_word;destruct b;rewrite Other;try reflexivity;try apply Bounds;try exact V;try solve[intro E;apply Fresh;rewrite <-E;exact V|lia].
- intros i q Valid B;assert(I:w2n i<=cap) by(destruct Valid as[V| ->];[apply Bounds;exact V|exact BL]).
unfold key_bit;rewrite Bytes;[reflexivity|].
set(j:=w2n q/8);assert(J:j<size) by(unfold j;apply N.Div0.div_lt_upper_bound;lia).
assert(Prod:w2n i*stride<=cap*stride) by(apply N.mul_le_mono_r;exact I).
assert(Slot:w2n(stored i)=w2n keys+w2n i*stride) by(unfold stored,slot_address;apply byte_offset_value;pose proof(w2n_lt nodes);nia).
apply(key_byte_away _ _ _ _ _ Range);change(w2n(stored i+n2w j)%w) with (w2n(byte_offset(stored i)j));rewrite byte_offset_value by(pose proof(w2n_lt nodes);nia);lia.
- unfold key_bit;rewrite Bytes;[reflexivity|].
exact(proj1(proj2(region_byte_addresses tab keys nodes order cap stride key size Range Sep (w2n d/8) ltac:(apply N.Div0.div_lt_upper_bound;lia)))).
- exact Facts.
Qed.

Theorem publish_region_split {F} (s t:state 64 F) tab keys nodes order root size stride pos ni nl n p d cap live tag key witness side ret:
let bits:=(n2w size*n2w 8)%w in let stored:=fun i=>slot_address keys i stride in
initialized_split s tab keys nodes order root size stride pos ni nl n p d cap live tag ->
(forall i,live i ->i<>n2w 0) ->w2n nl<=cap ->w2n pos<=cap ->ni<>nl ->ni<>n2w 0 ->nl<>n2w 0 ->~live ni ->~live nl ->live n ->
w2n d<w2n(tag n) ->below s nodes tag bits n witness ->tag witness=bits ->
partitioned_keys s nodes live tag stored bits ->shared_key_prefix s nodes live tag stored bits ->
key_bit s key d=Some side ->key_bit s(stored nl)d=Some side ->
(forall q,w2n q<w2n d ->key_bit s(stored nl)q=key_bit s(stored witness)q) ->
(forall x,tag x=bits ->below s nodes tag bits n x ->key_bit s(stored x)d=Some(negb side)) ->
w2n keys+(cap+1)*stride<=w2n nodes ->size<=stride ->disjoint_table_query tab keys nodes order cap stride key size ->w2n key+size<=dimword 64 ->
has_word s(strlit "t")tab ->has_word s(strlit "ni")ni ->has_word s(strlit "nl")nl ->has_word s(strlit "n")n ->has_word s(strlit "p")p ->has_word s(strlit "key")key ->has_word s(strlit "d")d ->
evaluate(insertion_relink,s)=(Some(panSem.Return ret),t) ->
routed_index t tab nodes order(splice_root p ni root)size(pos+n2w 1)%w cap(inserted_live live ni nl)(inserted_tag tag ni nl d bits)stored.
Proof.
intros bits stored (Layout & (Root & Tree & TL & Back & Entries) & Parent & TI & D8 & D16) NZ BL Pos Dist IZ LZ Fresh Free Sub Cut Located Leaf Part Prefix Query NewBit Earlier Opp Room Width Above SR T I L N P K D Run.
assert(Ordinal:w2n(node_word s nodes nl 16)<=cap) by(rewrite(link_value _ _ _ _ _ Back);exact Pos).
pose proof(general_splice_indexed s t tab nodes order keys size stride cap root(pos+n2w 1)%w ni nl n p d live tag ret Layout Root Tree NZ BL Dist IZ LZ Fresh Free Sub Parent Cut TI TL Ordinal D8 D16 Entries T I L N P Run) as Done.
pose proof Layout as (Ranges & BI & _ & Low & _ & _ & _ & _ & _ & Ns & _).
pose proof Tree as (Ordered & _ & Bounds & _);pose proof Done as (_ & _ & _ & _ & _ & _ & _ & (NewTree & _) & _).
pose proof Ranges as (Hdr & NR & OR);change(w2n heap_limit) with 2952790016 in OR.
assert(Small:size*8<dimword 64) by(change(dimword 64) with 18446744073709551616;nia).
assert(WidthBits:w2n bits=size*8) by(unfold bits;rewrite word_mul_n2w,w2n_n2w,N.mod_small by exact Small;reflexivity).
assert(BP:w2n p<=cap) by(destruct Parent as [(-> & _)|(V & _)];[apply N.le_0_l|apply Bounds;exact V]).
assert(NP:ni<>p) by(destruct Parent as [(-> & _)|(V & _)];[exact IZ|intro Eq;apply Fresh;rewrite Eq;exact V]).
assert(Edge:live p ->recorded_edge s nodes p n) by(intro V;destruct Parent as [(Z & _)|(_ & _ & H)];[contradiction(NZ _ V Z)|exact H]).
assert(Safe:forall i q,w2n i<=cap ->w2n q<w2n bits ->away_from_links tab nodes cap(split_byte_cell(stored i)q)).
{ intros i q Ix Q;set(j:=w2n q/8);assert(J:j<size) by(unfold j;apply N.Div0.div_lt_upper_bound;lia).
assert(Prod:w2n i*stride<=cap*stride) by(apply N.mul_le_mono_r;exact Ix).
assert(Slot:w2n(stored i)=w2n keys+w2n i*stride) by(unfold stored,slot_address;apply byte_offset_value;pose proof(w2n_lt nodes);nia).
assert(Addr:w2n(byte_offset(stored i)j)=w2n(stored i)+j) by(apply byte_offset_value;pose proof(w2n_lt nodes);nia).
change(away_from_links tab nodes cap(byte_align(byte_offset(stored i)j)));apply(key_byte_away _ _ _ _ _ Ranges);lia. }
assert(Away:away_from_links tab nodes cap(split_byte_cell key d)).
{ pose proof(proj1(proj2(Ordered n Sub))) as Bound;change(w2n(tag n)<=w2n bits) in Bound.
assert(B:w2n d/8<size) by(apply N.Div0.div_lt_upper_bound;lia).
exact(proj1(proj2(region_byte_addresses tab keys nodes order cap stride key size Ranges Above (w2n d/8) B))). }
split;[exact Done|rewrite <-word_mul_n2w;exact(relink_preserves_key_routing s t tab nodes order cap bits ni nl n p witness d key live tag stored side ret Ordered NewTree Fresh Free Dist NP Sub Located Leaf Cut Bounds NZ Edge Part Prefix Query NewBit Earlier Opp Ranges BI BL BP Away Safe T (header_read_at _ _ _ _ T(proj1 Ns)(proj2 Ns)) I L N P K D Run)].
Qed.
Theorem region_leaf_key_facts {F} (s t:state 64 F) tab keys nodes order pos size stride cap root nl n witness d key side live tag value ret:
let bits:=(n2w size*n2w 8)%w in let stored:=fun i=>slot_address keys i stride in
insertion_table_layout s tab keys nodes order pos size stride cap ->node_header s tab(n2w 0)nl cap stride ->
rollback_tree s nodes root bits cap live tag ->live n ->~live nl ->w2n nl<=cap ->w2n pos<cap ->w2n d<w2n bits ->
split_key_facts s nodes bits live tag stored n witness d side ->key_bit s key d=Some side ->
(forall q,w2n q<w2n d ->key_bit s key q=key_bit s(stored witness)q) ->
disjoint_table_query tab keys nodes order cap stride key size ->w2n key+size<=dimword 64 ->
mapped s ->has_word s(strlit "t")tab ->has_word s(strlit "key")key ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->
evaluate(function_body guestFn_htab_new_leaf,s)=(Some(panSem.Return ret),t) ->
staged_key_facts t nodes bits live tag stored n witness d nl key side.
Proof.
intros bits stored Lay Head Tree Sub Fresh B Pos Cut Facts Query Earlier Above SR M T K V Run.
pose proof Lay as (Ranges & Low & Room & _ & Width & _);pose proof Ranges as (_ & NR & OR);change(w2n heap_limit) with 2952790016 in OR.
assert(WidthBits:w2n bits=size*8) by(unfold bits;rewrite word_mul_n2w,w2n_n2w,N.mod_small;[reflexivity|change(dimword 64) with 18446744073709551616;nia]).
assert(Prod:w2n nl*stride<=cap*stride) by(apply N.mul_le_mono_r;exact B).
assert(Sep:w2n(slot_address keys nl stride)+size<=w2n key \/w2n key+size<=w2n(slot_address keys nl stride)).
{ unfold slot_address;rewrite byte_offset_value by(pose proof(w2n_lt nodes);nia);destruct (proj1 Above);nia. }
pose proof(unused_leaf_bits s t tab nl size stride keys nodes order pos cap value key ret K SR Sep
ltac:(intros j J;apply(proj1(proj1(proj2(region_byte_addresses tab keys nodes order cap stride key size Ranges Above j J)))64);lia)
M T V Head B Pos Lay Run) as Copy.
destruct(unused_leaf_old_records s t tab nl size stride keys nodes order pos cap value ret M T V Head B Pos Lay Run) as (Keep & _).
pose proof Tree as (O & _ & Bound & _).
assert(Field:forall i off,live i ->off<32 ->memory t(node_field_word nodes i(n2w off))=memory s(node_field_word nodes i(n2w off))) by(intros i off L J;apply Keep;[exact(Bound i L)|intro E;apply Fresh;rewrite <-E;exact L|exact J]).
assert(Tr:rollback_tree t nodes root bits cap live tag).
{ apply(rollback_tree_transfer s t nodes nodes root bits cap live tag Tree);intros i off L J;split;[exact(Field i off L J)|rewrite(proj1(evaluate_invariants _ _ _ _ Run));auto]. }
assert(Links:link_frame s t nodes nodes bits live tag) by(intros i b L I;unfold node_word;rewrite Field;[reflexivity|exact L|destruct b;reflexivity]).
assert(Old:forall i q,live i ->tag i=bits ->w2n q<w2n bits ->key_bit t(stored i)q=key_bit s(stored i)q).
{ intros i q L _ Q;apply(proj2(Copy q ltac:(lia)));[intro Eq;apply Fresh;rewrite <-Eq;exact L|exact(Bound i L)]. }
split;[exact(move_split_key_facts s t nodes nodes bits live tag stored stored n witness d side O(proj1 Tr) Sub Cut Links Old Facts)|].
split;[rewrite(leaf_preserves_disjoint_query s t tab nl size stride keys nodes order pos cap value key ret M T V Head B Pos Lay Above Run d ltac:(lia));exact Query|].
split;[unfold stored;rewrite(proj1(Copy d ltac:(lia)));exact Query|].
destruct Facts as (Path & Leaf & _);destruct(transport_descendant s s nodes nodes bits live tag O n witness ltac:(unfold link_frame;intros;reflexivity) Path Sub) as (Valid & _).
intros q Q;rewrite(Old witness q Valid Leaf ltac:(lia));unfold stored;rewrite(proj1(Copy q ltac:(lia)));exact(Earlier q Q).
Qed.
End Qz80d.

Module Qz80e.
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
Import Qz55b Qz5b1.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz1a0 Qz19b Qz96 Qz9b Qz9c Qz9d Qz99 Qzc7 Qz8a Qz19d Qz199 Qzb4 Qz197 Qz22 Qz136 Qz1b8 Qzfe Qzd5.
Import Qz19c Qzd6 Qz1b6 Qz1b9.
Import Qz1ba.
Import Qz1bb Qz1b7.
Import Qz1bc Qz195 Qz19a.
Import Qz1bd.
Import Qz1be Qz1bf.
Import Qz1f.

Import Qz522 Qz515 Qz537 Qz538.
Import Qz53c Qz541.
Import Qz198 Qz52e.
Import Qz55c Qz55d Qz55e.
Import Qz55f.
Import Qz53d Qz560.
Import Qz56f Qz564 Qz566 Qz570 Qz568 Qz569.
Import alignment.
Import Qz559 Qz5a2 Qz595 Qz591 Qz598 Qz54c Qz546 Qz55a Qz5a6 Qz57c Qz592 Qz587 Qz582.

Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qz561 Qz540 Qz523 Qz51f Qz524 Qz1c0.
Import Qz562.

Import Parameters.

Import Qz5b2.

Open Scope N_scope.
Local Opaque evaluate guest_table.



Import Qz583 Qz57f Qz1b3 Qza0 Qz7f Qz54d Qz1c1 Qz7a.
Import Qz5b3.
Import Qz5b4 Qz5b6.

Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qz59a Qz1b0 Qz1c3 Qz5a0.

Import Qz5b7.

Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qz5a1 Qz534 Qz192 Qz1ad.

Import Qz5be.
Import Qz5bd.
Import Qz80c Qz80d.
Theorem region_internal_routed_spare {F} (s t:state 64 F) tab nodes order keys size stride cap root pos ni nl n p d live tag key witness side ret:
let bits:=(n2w size*n2w 8)%w in let stored:=fun i=>slot_address keys i stride in let count:=(pos+n2w 1)%w in
leaf_array_layout s tab ni size stride keys nodes order count cap ->staged_leaf_index s tab nodes order root(n2w size)pos nl cap live tag ->
(forall i,live i ->i<>n2w 0) ->w2n nl<=cap ->w2n pos<=cap ->ni<>nl ->ni<>n2w 0 ->nl<>n2w 0 ->~live ni ->~live nl ->live n ->
insertion_parent live tag(recorded_edge s nodes)root d p n ->w2n d<w2n(tag n) ->
staged_key_facts s nodes bits live tag stored n witness d nl key side ->w2n keys+(cap+1)*stride<=w2n nodes ->size<=stride ->disjoint_table_query tab keys nodes order cap stride key size ->w2n key+size<=dimword 64 ->
unused_node_header s tab ni(n2w cap) ->code s=guest_table ->has_word s(strlit "d")d ->
has_word s(strlit "t")tab ->has_word s(strlit "nl")nl ->has_word s(strlit "n")n ->has_word s(strlit "p")p ->has_word s(strlit "key")key ->
evaluate(insertion_internal,s)=(Some(panSem.Return ret),t) ->
routed_index t tab nodes order(splice_root p ni root)size count cap(inserted_live live ni nl)(inserted_tag tag ni nl d bits)stored.
Proof.
intros bits stored count Layout (Root & Tree & TL & Back & Entries) NZ BL Pos Dist IZ LZ Fresh Free Sub Par Strict (Facts & Query & NewBit & Earlier) Room Width Above SR Head Code Bit T L N P K Run.
change insertion_internal with (DecCall(strlit "ni")One(strlit "htab_new_internal")[Var Local(strlit "t");Var Local(strlit "d")]insertion_relink) in Run.
destruct(returned_bind_state _ _ _ _ _ _ _ _ Run) as (vs & pc & ls & sh & id & z & fin & Args & Look & Call & Tail & ->).
cbn [extra.OPT_MMAP eval] in Args;rewrite T,Bit in Args;injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "htab_new_internal")=Some([(strlit "t",One);(strlit "bit",One)],(function_body guestFn_htab_new_internal,One))) by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite Code,Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st) in * end.
pose proof Layout as (Ranges & BI & Count & Low & _ & _ & _ & _ & _ & Ns & _).
assert(Ix:w2n ni<=w2n(n2w cap:word 64)).
{ pose proof Ranges as (Lo & NR & OR);change(w2n heap_limit) with 2952790016 in OR;rewrite w2n_n2w,N.mod_small;[exact BI|change(cap<18446744073709551616);lia]. }
assert(Domain:forall off,off=8 \/off=16 \/off=24 ->memaddrs s(node_field_word nodes ni(n2w off))).
{ intros off Test;apply(unused_internal_domains entry z tab nodes ni (n2w cap) d id Code eq_refl eq_refl Head Ix Ns Call);cbn [List.In];intuition congruence. }
destruct(unused_internal_frame entry z tab nodes order ni cap d id Ranges BI Code eq_refl eq_refl Head Ns Call) as (-> & Internal & Header & Other & Order).
lazymatch type of Tail with evaluate(_,?st)=_=>set(pre:=st) in * end.
assert(Dom:memaddrs pre=memaddrs s) by exact(proj1(evaluate_invariants _ _ _ _ Call)).
assert(Lay:leaf_array_layout pre tab ni size stride keys nodes order count cap) by exact(leaf_layout_transfer s pre _ _ _ _ _ _ _ _ _ Dom Header Layout).
pose proof Tree as (_ & Top & Bounds & _).
assert(BN:w2n n<=cap) by exact(Bounds n Sub).
assert(Field:forall i off,live i ->off<32 ->memory pre(node_field_word nodes i(n2w off))=memory s(node_field_word nodes i(n2w off))).
{ intros i off V Small;apply Other;[apply Bounds;exact V|intro Eq;apply Fresh;rewrite <-Eq;exact V|exact Small]. }
assert(Tr:rollback_tree pre nodes root bits cap live tag).
{ apply(rollback_tree_transfer s pre nodes nodes root bits cap live tag Tree);intros i off V Small;split;[exact(Field i off V Small)|rewrite Dom;auto]. }
assert(Pr:insertion_parent live tag(recorded_edge pre nodes)root d p n).
{ destruct Par as [R|(VP & Cut & Edge)];[left;exact R|right;split;[exact VP|split;[exact Cut|]]].
unfold recorded_edge,node_link in *;rewrite(Field p 8 VP ltac:(reflexivity)),(Field p 16 VP ltac:(reflexivity));exact Edge. }
assert(Ready:initialized_split pre tab keys nodes order root size stride pos ni nl n p d cap live tag).
{ split;[exact Lay|split;[|split;[exact Pr|split;[split;[exact Internal|rewrite Dom;apply Domain;auto]|split;rewrite Dom;apply Domain;auto]]]].
split;[destruct Root as (RD & Cell);split;[rewrite Dom;exact RD|change(gas_cell z tab 56=Word root);rewrite Header by lia;exact Cell]|split;[exact Tr|]].
split;[destruct TL as (Val & DomL);split;[unfold node_link;change(memory pre) with (memory z);rewrite(Other nl 24 BL ltac:(congruence) ltac:(lia));exact Val|rewrite Dom;exact DomL]|].
split;[unfold node_link;change(memory pre) with (memory z);rewrite(Other nl 16 BL ltac:(congruence) ltac:(lia));exact Back|].
intros j J;change(w2n j<w2n count) in J;destruct(Entries j J) as (v & E & Valid);exists v;split;[change(memory pre) with (memory z);rewrite(Order j ltac:(lia));exact E|exact Valid]. }
pose proof(unused_internal_bytes entry z tab nodes order ni cap d _ Ranges BI Code eq_refl eq_refl Head Ns Call) as Bytes.
pose proof Ranges as (_ & NR & OR);change(w2n heap_limit) with 2952790016 in OR.
assert(W:w2n bits=size*8) by(unfold bits;rewrite word_mul_n2w,w2n_n2w,N.mod_small;[reflexivity|change(dimword 64) with 18446744073709551616;nia]).
assert(BoundD:w2n d<w2n bits) by(apply(N.lt_le_trans _ _ _ Strict);exact(proj1(proj2(proj1 Tree n Sub)))).
assert(Stable:forall i q,w2n i<=cap ->w2n q<w2n bits ->key_bit pre(stored i)q=key_bit s(stored i)q).
{ intros i q B Q;change(key_bit pre) with (key_bit z);unfold key_bit;rewrite Bytes;[reflexivity|].
set(j:=w2n q/8);assert(J:j<size) by(unfold j;apply N.Div0.div_lt_upper_bound;lia).
assert(Prod:w2n i*stride<=cap*stride) by(apply N.mul_le_mono_r;exact B).
assert(Slot:w2n(stored i)=w2n keys+w2n i*stride) by(unfold stored,slot_address;apply byte_offset_value;pose proof(w2n_lt nodes);nia).
apply(key_byte_away _ _ _ _ _ Ranges);change(w2n(stored i+n2w j)%w) with (w2n(byte_offset(stored i)j));rewrite byte_offset_value by(pose proof(w2n_lt nodes);nia);lia. }
assert(Links:link_frame s pre nodes nodes bits live tag) by(intros i b V H;unfold node_word;rewrite Field;[reflexivity|exact V|destruct b;reflexivity]).
destruct(move_split_key_facts s pre nodes nodes bits live tag stored stored n witness d side (proj1 Tree)(proj1 Tr) Sub BoundD Links ltac:(intros;apply Stable;auto) Facts) as (Located & Leaf & Part & Prefix & Opp).
assert(Witness:live witness) by(exact(proj1(transport_descendant pre pre nodes nodes bits live tag (proj1 Tr) n witness ltac:(unfold link_frame;intros;reflexivity) Located Sub))).
change(routed_index fin tab nodes order(splice_root p ni root)size count cap(inserted_live live ni nl)(inserted_tag tag ni nl d bits)stored).
apply(publish_region_split pre fin tab keys nodes order root size stride pos ni nl n p d cap live tag key witness side ret Ready NZ BL Pos Dist IZ LZ Fresh Free Sub Strict Located Leaf Part Prefix).
- change(key_bit z key d=Some side);unfold key_bit;rewrite Bytes;[exact Query|apply(proj1(proj2(region_byte_addresses tab keys nodes order cap stride key size Ranges Above (w2n d/8) ltac:(apply N.Div0.div_lt_upper_bound;lia))))].
- exact(eq_trans(Stable nl d BL BoundD)NewBit).
- intros q Q;change(key_bit pre(stored nl)q=key_bit pre(stored witness)q);rewrite(Stable nl q BL ltac:(lia)),(Stable witness q (Bounds witness Witness) ltac:(lia));exact(Earlier q Q).
- exact Opp.
- exact Room.
- exact Width.
- exact Above.
- exact SR.
- apply bind_other;[discriminate|exact T].
- apply bind_same.
- apply bind_other;[discriminate|exact L].
- apply bind_other;[discriminate|exact N].
- apply bind_other;[discriminate|exact P].
- apply bind_other;[discriminate|exact K].
- apply bind_other;[discriminate|exact Bit].
- exact Tail.
Qed.

Theorem region_pair_routed_spare {F} (s t:state 64 F) tab keys nodes order pos size stride cap root next n p d live tag key witness side value ret:
let ni:=(next+n2w 1)%w in let count:=(pos+n2w 1)%w in let bits:=(n2w size*n2w 8)%w in let stored:=fun i=>slot_address keys i stride in
insertion_table_layout s tab keys nodes order pos size stride cap ->
indexed_rollback_table s tab nodes order root(n2w size)pos cap live tag ->
node_header s tab(n2w 0)next cap stride ->w2n next+1<=cap ->w2n pos<cap ->next<>n2w 0 ->
(forall i,live i ->i<>n2w 0) ->~live ni ->~live next ->live n ->
insertion_parent live tag(recorded_edge s nodes)root d p n ->w2n d<w2n(tag n) ->
split_key_facts s nodes bits live tag stored n witness d side ->key_bit s key d=Some side ->
(forall q,w2n q<w2n d ->key_bit s key q=key_bit s(stored witness)q) ->
disjoint_table_query tab keys nodes order cap stride key size ->w2n key+size<=dimword 64 ->has_word s(strlit "key")key ->
mapped s ->has_word s(strlit "t")tab ->has_word s(strlit "d")d ->
FLOOKUP(locals s)(strlit "value")=Some(Val value) ->has_word s(strlit "n")n ->has_word s(strlit "p")p ->
evaluate(insertion_allocations,s)=(Some(panSem.Return ret),t) ->
routed_index t tab nodes order(splice_root p ni root)size count cap(inserted_live live ni next)(inserted_tag tag ni next d bits)stored.
Proof.
intros ni count bits stored Lay (Ranges & _ & _ & _ & _ & _ & Root & Tree & Index) Head Room Pos LZ NZ Fresh Free Sub Par Strict Facts Query Earlier Above SR K M T Bit V N P Run.
change insertion_allocations with (DecCall(strlit "nl")One(strlit "htab_new_leaf")[Var Local(strlit "t");Var Local(strlit "key");Var Local(strlit "value")]insertion_internal) in Run.
destruct(returned_bind_state _ _ _ _ _ _ _ _ Run) as (vs & pc & ls & sh & id & z & fin & Args & Look & Call & Tail & ->).
cbn [extra.OPT_MMAP eval] in Args;rewrite T,K,V in Args;injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "htab_new_leaf")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(function_body guestFn_htab_new_leaf,One))) by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st) in * end.
pose proof Ranges as (_ & _ & OR);change(w2n heap_limit) with 2952790016 in OR.
assert(Small:cap+2<dimword 64) by(change(dimword 64) with 18446744073709551616;lia).
assert(B:w2n next<=cap) by lia.
assert(IS:w2n ni=w2n next+1) by(apply frame_slot_offset;lia).
assert(CS:w2n count=w2n pos+1) by(apply frame_slot_offset;lia).
destruct(in_capacity_leaf_layout entry z tab next size stride keys nodes order pos cap value id M eq_refl eq_refl Head B Pos Lay Call) as (-> & Gl & Next & Layout).
destruct(in_capacity_leaf_fields entry z tab next size stride keys nodes order pos cap value _ M eq_refl eq_refl Head B Pos Lay Call) as (Tag & E1 & Back).
destruct(unused_leaf_old_records entry z tab next size stride keys nodes order pos cap value _ M eq_refl eq_refl Head B Pos Lay Call) as (Old & Entries).
lazymatch type of Tail with evaluate(_,?st)=_=>set(pre:=st) in * end.
assert(Dom:memaddrs pre=memaddrs s) by exact(proj1(evaluate_invariants _ _ _ _ Call)).
assert(Alloc:unused_node_header pre tab ni(n2w cap)) by(intros off w Cases;apply Next;destruct Cases as [Eq|[Eq|Eq]];auto).
pose proof Tree as (_ & _ & Bounds & _).
assert(Field:forall i off,live i ->off<32 ->memory pre(node_field_word nodes i(n2w off))=memory s(node_field_word nodes i(n2w off))).
{ intros i off Valid Low;apply Old;[apply Bounds;exact Valid|intro Eq;apply Free;rewrite <-Eq;exact Valid|exact Low]. }
assert(Tr:rollback_tree pre nodes root bits cap live tag).
{ apply(rollback_tree_transfer s pre nodes nodes root bits cap live tag Tree);intros i off Val Low;split;[exact(Field i off Val Low)|rewrite Dom;auto]. }
assert(Pr:insertion_parent live tag(recorded_edge pre nodes)root d p n).
{ destruct Par as [R|(VP & Cut & Edge)];[left;exact R|right;split;[exact VP|split;[exact Cut|]]].
unfold recorded_edge,node_link in *;rewrite(Field p 8 VP ltac:(reflexivity)),(Field p 16 VP ltac:(reflexivity));exact Edge. }
assert(Stage:staged_leaf_index pre tab nodes order root(n2w size)pos next cap live tag).
{ split;[exact(unused_leaf_header_slot entry z tab next size stride keys nodes order pos cap value _ M eq_refl eq_refl Head B Pos Lay Call 56 root ltac:(lia) ltac:(discriminate) ltac:(discriminate) Root)|split;[exact Tr|]].
split;[rewrite word_mul_n2w;exact Tag|split;[exact Back|]].
intros j J;change(w2n j<w2n count) in J;destruct(N.lt_ge_cases(w2n j)(w2n pos)) as [Prior|Last].
- destruct(Index j Prior) as (oldleaf & E & Valid);exists oldleaf;split;[change(memory pre) with (memory z);rewrite(Entries j Prior);exact E|left;exact Valid].
- assert(Eq:j=pos) by(apply word_eq_w2n;lia);subst j;exists next;split;[exact E1|right;reflexivity]. }
pose proof(region_leaf_key_facts entry z tab keys nodes order pos size stride cap root next n witness d key side live tag value (ValWord next) Lay Head Tree Sub Free B Pos ltac:(apply(N.lt_le_trans _ _ _ Strict);exact(proj1(proj2(proj1 Tree n Sub))))) as KF.
specialize(KF Facts Query Earlier Above SR M eq_refl eq_refl eq_refl Call).
pose proof Lay as (_ & _ & KeyRoom & _ & Width & _).
change(routed_index fin tab nodes order(splice_root p ni root)size count cap(inserted_live live ni next)(inserted_tag tag ni next d bits)stored).
exact(region_internal_routed_spare pre fin tab nodes order keys size stride cap root pos ni next n p d live tag key witness side ret
(next_leaf_layout pre tab keys nodes order count size stride cap ni Layout ltac:(lia)) Stage NZ B ltac:(lia)
ltac:(intro Eq;rewrite Eq in IS;lia) ltac:(intro Eq;rewrite Eq in IS;change(0=w2n next+1) in IS;lia) LZ Fresh Free Sub Pr Strict KF KeyRoom Width Above SR Alloc
(eq_trans(evaluate_code_invariant _ _ _ _ Call)(proj1 M)) ltac:(apply bind_other;[discriminate|exact Bit]) ltac:(apply bind_other;[discriminate|exact T])
(bind_same _ _ _) ltac:(apply bind_other;[discriminate|exact N]) ltac:(apply bind_other;[discriminate|exact P]) ltac:(apply bind_other;[discriminate|exact K]) Tail).
Qed.

Theorem region_search_spare {F} (s t:state 64 F) tab keys nodes order pos size stride cap root next d live tag value key side leaf ret:
let ni:=(next+n2w 1)%w in let count:=(pos+n2w 1)%w in let bits:=(n2w size*n2w 8)%w in let stored:=fun i=>slot_address keys i stride in
insertion_table_layout s tab keys nodes order pos size stride cap ->
indexed_rollback_table s tab nodes order root(n2w size)pos cap live tag ->
node_header s tab(n2w 0)next cap stride ->0<w2n next ->w2n next+1<=cap ->w2n pos<cap ->
disjoint_table_query tab keys nodes order cap stride key size ->w2n key+size<=dimword 64 ->
(forall i,live i ->0<w2n i<w2n next) ->mapped s ->has_word s(strlit "t")tab ->has_word s(strlit "d")d ->
FLOOKUP(locals s)(strlit "value")=Some(Val value) ->has_word s(strlit "key")key ->
w2n d<w2n bits ->tag leaf=bits ->partitioned_keys s nodes live tag stored bits ->shared_key_prefix s nodes live tag stored bits ->key_bit s key d=Some side ->key_bit s(stored leaf)d=Some(negb side) ->
(forall q,w2n q<w2n d ->key_bit s key q=key_bit s(stored leaf)q) ->
lookup_path(lookup_next s nodes key tag)(fun j=>j=n2w 0 \/tag j=bits)root leaf ->
evaluate(insertion_setup insertion_allocations,s)=(Some(panSem.Return ret),t) ->
exists p,fresh_layout t tab keys nodes order count size stride cap(ni+n2w 1)%w /\ routed_index t tab nodes order(splice_root p ni root)size count cap(inserted_live live ni next)(inserted_tag tag ni next d bits)stored.
Proof.
intros ni count bits stored Lay Index Head Nonzero Room Pos Above SR Before M T D V Key Cut Leaf Parts Prefix Query Opp Earlier Path Run.
pose proof Index as ((Lo & NR & OR) & _ & _ & _ & [ND NV] & _ & [RD RV] & (Tree & Top & _) & _).
pose proof Lay as (_ & KL & KR & _ & W & _);change(w2n heap_limit) with 2952790016 in OR.
assert(NZ:forall i,live i ->i<>n2w 0) by(intros i L Eq;specialize(Before i L);rewrite Eq in Before;change(0<0<w2n next) in Before;lia).
destruct(insertion_setup_strict s t insertion_allocations nodes root bits live tag d key stored leaf ret NZ Tree Top D Cut Key Leaf Parts ltac:(rewrite Query,Opp;destruct side;discriminate) Path
(header_read_at s tab 40 nodes T ND NV)(header_read_at s tab 56 root T RD RV) Run) as (u & fin & (i & p & I & L & P & Par & Strict & Located) & Fr & Loc & Tail & Final).
assert(Tu:has_word u(strlit "t")tab) by(unfold has_word;rewrite(Loc(strlit "t")eq_refl ltac:(discriminate) ltac:(discriminate) ltac:(discriminate));exact T).
assert(Du:has_word u(strlit "d")d) by(unfold has_word;rewrite(Loc(strlit "d")eq_refl ltac:(discriminate) ltac:(discriminate) ltac:(discriminate));exact D).
assert(Vu:FLOOKUP(locals u)(strlit "value")=Some(Val value)) by(rewrite(Loc(strlit "value")eq_refl ltac:(discriminate) ltac:(discriminate) ltac:(discriminate));exact V).
assert(Ku:has_word u(strlit "key")key) by(unfold has_word;rewrite(Loc(strlit "key")eq_refl ltac:(discriminate) ltac:(discriminate) ltac:(discriminate));exact Key).
assert(Facts:split_key_facts s nodes bits live tag stored i leaf d side).
{ split;[exact Located|split;[exact Leaf|split;[exact Parts|split;[exact Prefix|]]]].
intros x X Desc;rewrite(Prefix i x leaf L X Leaf Desc Located d Strict);exact Opp. }
assert(IS:w2n ni=w2n next+1) by(apply frame_slot_offset;change(dimword 64) with 18446744073709551616;lia).
assert(LZ:next<>n2w 0) by(intros E;rewrite E in Nonzero;change(0<0) in Nonzero;lia).
assert(Fresh:~live ni) by(intro Valid;specialize(Before ni Valid);lia).
assert(Free:~live next) by(intro Valid;specialize(Before next Valid);lia).
assert(Post:routed_index fin tab nodes order(splice_root p ni root)size count cap(inserted_live live ni next)(inserted_tag tag ni next d bits)stored).
{ apply(region_pair_routed_spare u fin tab keys nodes order pos size stride cap root next i p d live tag key leaf side value ret);try assumption.
all:first [change(insertion_table_layout(state_frame u)tab keys nodes order pos size stride cap)|change(indexed_rollback_table(state_frame u)tab nodes order root(n2w size)pos cap live tag)|change(node_header(state_frame u)tab(n2w 0)next cap stride)|change(insertion_parent live tag(recorded_edge(state_frame u)nodes)root d p i)|change(mapped(state_frame u))|change(split_key_facts(state_frame u)nodes bits live tag stored i leaf d side)|change(key_bit(state_frame u)key d=Some side)|change(forall q,w2n q<w2n d ->key_bit(state_frame u)key q=key_bit(state_frame u)(stored leaf)q)];rewrite Fr;assumption. }
assert(LayU:fresh_layout u tab keys nodes order pos size stride cap next).
{ change(fresh_layout(state_frame u)tab keys nodes order pos size stride cap next);rewrite Fr;exact(conj Lay Head). }
assert(BN:w2n i<=cap) by(pose proof(Before i L);lia).
assert(BP:w2n p<=cap) by(destruct Par as [(-> & _)|(VP & _)];[apply N.le_0_l|pose proof(Before p VP);lia]).
pose proof(fresh_pair_layout u fin tab keys nodes order pos size stride cap next i p d value ret LayU Room Pos BN BP ltac:(change(mapped(state_frame u));rewrite Fr;exact M) Tu Du Vu I P Tail) as Allocator.
exists p;split.
- change(fresh_layout(state_frame t)tab keys nodes order count size stride cap(ni+n2w 1)%w);rewrite <-Final;exact Allocator.
- change(routed_index(state_frame t)tab nodes order(splice_root p ni root)size count cap(inserted_live live ni next)(inserted_tag tag ni next d bits)stored);rewrite <-Final;exact Post.
Qed.

Theorem region_comparison_spare {F} (s t:state 64 F) tab keys nodes order pos size stride cap root next live tag value key leaf ret:
let stored:=fun i=>slot_address keys i stride in let bits:=(n2w size*n2w 8)%w in
insertion_table_layout s tab keys nodes order pos size stride cap ->routed_index s tab nodes order root size pos cap live tag stored ->
node_header s tab(n2w 0)next cap stride ->0<w2n next ->w2n next+1<=cap ->w2n pos<cap ->
disjoint_table_query tab keys nodes order cap stride key size ->w2n key+size<=dimword 64 ->
(forall i,live i ->0<w2n i<w2n next) ->mapped s ->has_word s(strlit "t")tab ->
FLOOKUP(locals s)(strlit "value")=Some(Val value) ->has_word s(strlit "key")key ->
has_word s(strlit "klen")(n2w size) ->table_key_width size ->has_word s(strlit "leaf")leaf ->live leaf ->tag leaf=bits ->
eval s existing_key_address=Some(ValWord(stored leaf)) ->lookup_path(lookup_next s nodes key tag)(fun j=>j=n2w 0 \/tag j=bits)root leaf ->
evaluate(set_comparison,s)=(Some(panSem.Return ret),t) ->ready_set_result t tab keys nodes order size stride cap pos next.
Proof.
intros stored bits Lay Routed Head Nonzero Room Pos Above SR Before M T V Key Len Width Leaf Live Tag A Path Run.
destruct(table_key_prefix_path s t (stored leaf)key size ret M Key A Len Width Run) as [(f & w & fin & Ne & Up & Frame)|(f & g & d & fin & side & Small & Side & Opp & Earlier & New & Frame)].
- left;split.
+ lazymatch type of Up with evaluate(_,?st)=_=>set(pre:=st) in Up end.
pose proof(Before leaf Live) as LL.
change(fresh_layout(state_frame t)tab keys nodes order pos size stride cap next);rewrite Frame.
exact(existing_fresh_layout pre fin tab keys nodes order pos size stride cap next leaf value ret (conj Lay Head) ltac:(lia)
ltac:(unfold pre,has_word;cbn [set_clock set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact T)
ltac:(unfold pre,has_word;cbn [set_clock set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Leaf)
ltac:(unfold pre;cbn [eval set_clock set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact V) Up).
+ exists root,live,tag;split;[|exact Before];apply(routed_index_frame fin t _ _ _ _ _ _ _ _ _ _ Frame).
lazymatch type of Up with evaluate(_,?st)=_=>set(pre:=st) in Up end.
pose proof Lay as (_ & LK & KN & _ & Size & _).
apply(update_existing_routed pre fin tab keys nodes order root size stride pos cap live tag leaf value ret Routed LK KN Size Live).
* rewrite <-word_mul_n2w;exact Tag.
* unfold pre,has_word;cbn [set_clock set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact T.
* unfold pre,has_word;cbn [set_clock set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Leaf.
* unfold pre;cbn [eval set_clock set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact V.
* exact Up.
- right;lazymatch type of New with evaluate(_,?st)=_=>set(pre:=st) in New end.
destruct Routed as (Index & Part & Prefix).
assert(Cut:w2n d<w2n bits) by(unfold bits;rewrite word_mul_n2w,w2n_n2w,N.mod_small;[exact Small|exact(proj2(table_key_width_fits _ Width))]).
assert(Tu:has_word pre(strlit "t")tab) by(unfold pre,has_word;cbn [set_clock set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact T).
assert(Ku:has_word pre(strlit "key")key) by(unfold pre,has_word;cbn [set_clock set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Key).
assert(Vu:FLOOKUP(locals pre)(strlit "value")=Some(Val value)) by(unfold pre;cbn [set_clock set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact V).
assert(Du:has_word pre(strlit "d")d) by apply bind_same.
destruct(region_search_spare pre fin tab keys nodes order pos size stride cap root next d live tag value key side leaf ret Lay Index Head Nonzero Room Pos Above SR Before M Tu Du Vu Ku Cut Tag
ltac:(rewrite word_mul_n2w;exact Part) ltac:(rewrite word_mul_n2w;exact Prefix) Side Opp Earlier Path New) as (p & Layout & Post).
set(ni:=(next+n2w 1)%w) in *;set(count:=(pos+n2w 1)%w) in *.
split;[change(fresh_layout(state_frame t)tab keys nodes order count size stride cap(ni+n2w 1)%w);rewrite Frame;exact Layout|].
exists (splice_root p ni root),(inserted_live live ni next),(inserted_tag tag ni next d bits);split.
+ change(routed_index(state_frame t)tab nodes order(splice_root p ni root)size count cap(inserted_live live ni next)(inserted_tag tag ni next d bits)stored);rewrite Frame;exact Post.
+ pose proof Lay as ((_ & _ & OR) & _);change(w2n heap_limit) with 2952790016 in OR.
assert(IS:w2n ni=w2n next+1) by(apply frame_slot_offset;change(dimword 64) with 18446744073709551616;lia).
intros i [Valid|[->| ->]];rewrite frame_slot_offset by(change(dimword 64) with 18446744073709551616;lia);[specialize(Before i Valid);lia|lia|lia].
Qed.

Theorem region_public_spare {F} (s t:state 64 F) tab keys nodes order pos size stride cap next value key ret:
ready_routed_table s tab keys nodes order size stride cap pos next ->0<w2n next ->w2n next+1<=cap ->w2n pos<cap ->
disjoint_table_query tab keys nodes order cap stride key size ->w2n key+size<=dimword 64 ->
mapped s ->has_word s(strlit "t")tab ->
FLOOKUP(locals s)(strlit "value")=Some(Val value) ->has_word s(strlit "key")key ->
table_key_width size ->evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
ready_set_result t tab keys nodes order size stride cap pos next.
Proof.
intros ((Lay & Head) & root & live & tag & Routed & Before) Nonzero Room Pos Above SR M T V K Width Run.
set(stored:=fun i=>slot_address keys i stride) in *.
pose proof Routed as ((R & _ & Len & _ & Ns & _ & Root & (Tree & Top & _) & _) & _).
pose proof Lay as (_ & _ & _ & _ & _ & _ & Str & Ks & _).
destruct(returned_decl _ _ _ _ _ _ _ Run) as (len & last1 & Read & R1 & ->).
change(eval s (table_arg 0)=Some len) in Read;rewrite(header_read_at _ _ _ _ T (proj1 Len) (proj2 Len)) in Read;injection Read as <-.
destruct(returned_decl _ _ _ _ _ _ _ R1) as (str & last2 & ReadS & R2 & ->).
assert(T1:has_word (set_var(strlit "klen")(ValWord(n2w size))s)(strlit "t")tab) by(apply bind_other;[discriminate|exact T]).
change(eval(set_var(strlit "klen")(ValWord(n2w size))s)(table_arg 8)=Some str) in ReadS.
rewrite(header_read_at _ _ _ _ T1 (proj1 Str)(proj2 Str)) in ReadS;injection ReadS as <-.
lazymatch type of R2 with evaluate(_,?st)=_=>set(before:=st) in * end.
assert (Tb:has_word before (strlit "t") tab) by (unfold before,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact T).
destruct(returned_bind_state _ _ _ _ _ _ _ _ R2) as (vs & b & ls & rt & val & z & u & A & L & Call & Tail & ->);clear Run R1 R2.
assert(Kb:has_word before(strlit "key")key) by(unfold before,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact K).
cbn [extra.OPT_MMAP eval] in A;rewrite Tb,Kb in A;injection A as <-.
assert (Fn:FLOOKUP guest_table(strlit "htab_find_leaf")=Some([(strlit "t",One);(strlit "key",One)],(function_body guestFn_htab_find_leaf,One))) by (vm_compute;reflexivity).
unfold lookup_code in L;change(code before) with (code s) in L;rewrite (proj1 M),Fn in L;destruct(_ && _)%bool in L;[|discriminate L].
injection L as B LS RT;subst b ls rt.
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st) in * end.
destruct(lookup_routed_result entry z tab(n2w size)nodes root live tag key val eq_refl eq_refl Len Ns Root Tree Top Call) as (leaf & -> & Valid & Path).
destruct(lookup_terminal_result entry z tab(n2w size)nodes root live tag _ eq_refl Len Ns Root Tree Top Call) as (other & Eq & _ & Terminal);injection Eq as <-.
assert(NZ:leaf<>n2w 0) by(intro Eq;pose proof(Before leaf Valid) as B;rewrite Eq in B;change(0<0<w2n next) in B;lia).
destruct Terminal as [Zero|Tag];[contradiction|].
pose proof(leaf_preserves_frame entry z _ (proj1 M) Call) as Frame.
destruct(returned_decl _ _ _ _ _ _ _ Tail) as (keyptr & last & KR & End & ->).
lazymatch type of KR with eval ?q _=_=>set(lookup_end:=q) in * end.
assert(Tl:has_word lookup_end(strlit "t")tab) by(unfold lookup_end,before,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact T).
assert(KSlot:leaf_table_slot lookup_end tab 32 keys) by(change(leaf_table_slot(state_frame z)tab 32 keys);rewrite Frame;exact Ks).
change(eval lookup_end(table_arg 32)=Some keyptr) in KR;rewrite(header_read_at _ _ _ _ Tl(proj1 KSlot)(proj2 KSlot)) in KR;injection KR as <-.
lazymatch type of End with evaluate(_,?st)=_=>set(st0:=st) in * end.
assert(F0:state_frame st0=state_frame s) by exact Frame.
assert(L:has_word st0(strlit "leaf")leaf) by(unfold st0,lookup_end,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
change(evaluate(Seq(If zero_leaf_guard first_insert_arm panLang.Skip)set_comparison,st0)=(Some(panSem.Return ret),last)) in End.
rewrite evaluate_eqn in End;cbn [evaluate_body] in End;rewrite fix_clock_evaluate,(evaluate_eqn (If _ _ _)) in End;cbn [evaluate_body] in End.
assert (Z:eval st0 zero_leaf_guard=Some(ValWord(n2w 0))).
{ cbn [zero_leaf_guard eval];rewrite L;cbn [ValWord word_cmp];destruct(bool_decide(leaf=n2w 0)) eqn:Q;[apply bool_decide_spec in Q;contradiction|reflexivity]. }
rewrite Z in End;change (negb(bool_decide((n2w 0:word 64)=n2w 0))) with false in End.
rewrite(evaluate_eqn panLang.Skip) in End;cbn [evaluate_body] in End.
assert(Adr:eval st0 existing_key_address=Some(ValWord(stored leaf))).
{ unfold existing_key_address,st0,lookup_end,before;cbn [eval extra.OPT_MMAP set_var set_locals locals];rewrite !FLOOKUP_UPDATE.
change(Some(ValWord(keys+(leaf*n2w stride+n2w 0))%w)=Some(ValWord(slot_address keys leaf stride))).
unfold slot_address,byte_offset;rewrite(proj1 WORD_ADD_0),<-(n2w_w2n leaf) at 1;rewrite word_mul_n2w;reflexivity. }
change(ready_set_result last tab keys nodes order size stride cap pos next).
apply(region_comparison_spare st0 last tab keys nodes order pos size stride cap root next live tag value key leaf ret).
- change(insertion_table_layout(state_frame st0)tab keys nodes order pos size stride cap);rewrite F0;exact Lay.
- exact(routed_index_frame s st0 _ _ _ _ _ _ _ _ _ _ F0 Routed).
- change(node_header(state_frame st0)tab(n2w 0)next cap stride);rewrite F0;exact Head.
- exact Nonzero.
- exact Room.
- exact Pos.
- exact Above.
- exact SR.
- exact Before.
- exact(mapped_preserved _ entry _ _ Call M).
- unfold st0,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Tl.
- unfold st0,lookup_end,before;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact V.
- unfold st0,lookup_end,before,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact K.
- unfold st0,lookup_end,before,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity.
- exact Width.
- exact L.
- exact Valid.
- exact Tag.
- exact Adr.
- change(lookup_path(lookup_next(state_frame st0)nodes key tag)(fun j=>j=n2w 0 \/tag j=(n2w size*n2w 8)%w)root leaf);rewrite F0;exact Path.
- exact End.
Qed.
End Qz80e.

Module Qz80f.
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
Import Qz1a0 Qz19b Qz96 Qz9b Qz9c Qz9d Qz99 Qzc7 Qzc4 Qz8a Qzf Qzd Qz19d Qz199 Qzb4 Qz197 Qz22 Qz136 Qz1b8 Qzfe Qzd5.
Import Qz19c Qzd6 Qz1b5 Qz1b6 Qz1b9.
Import Qz1ba.
Import Qz1bb Qz1b7.
Import Qz195 Qz19a.
Import Qz1bd Qz1bc.
Import Qz1be Qz1bf.
Import Qz1c0 Qz511.
Import Qz11 Qz1f.
Import Qz513.
Import Qz51f Qz54f.
Import Qz7e4 Qz540 Qz5c0 Qz5c1.
Import Qz515 Qz5b5 Qz5b4 Qz541 Qz53d Qz5a4 Qz512 Qz5c3 Qz55c.
Theorem growing_internal_fresh {F}(s t:state 64 F) tab heap keys nodes order pos size stride cap idx bit ret:
mapped s ->has_word s(strlit "t")tab ->has_word s(strlit "bit")bit ->
node_header s tab(n2w 0)idx cap stride ->heap_ptr_at s heap ->w2n tab+88<=w2n heap ->w2n heap<=w2n heap_limit ->
2<=cap ->cap<w2n idx<=cap+1 ->insertion_table_layout s tab keys nodes order pos size stride cap ->
evaluate(function_body guestFn_htab_new_internal,s)=(Some(panSem.Return ret),t) ->
ret=ValWord idx /\exists ns ord,fresh_layout t tab heap ns ord pos size stride (2*cap)(idx+n2w 1)%w.
Proof.
intros M T Bit Head Hp Low Lim Min Grow Layout0 Run.
pose proof Layout0 as (Ranges & KeyLow & Room & P & Width & Len & Str & K & N & Count & O).
pose proof Ranges as (_ & RoomN & RoomO);change (w2n heap_limit) with 2952790016 in RoomO.
assert (Small:cap+2<dimword 64 /\ size+32<dimword 64) by (change (dimword 64) with 18446744073709551616;nia).
change(evaluate(DecCall(strlit "n")One(strlit "htab_new_node")[Var Local(strlit "t")] internal_after_alloc,s)=(Some(panSem.Return ret),t)) in Run.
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
destruct(grown_node_table_layout entry z tab heap idx size stride pos cap id (proj1 M) eq_refl Head Hp Low Lim ltac:(lia)
Fit Large Slots ltac:(lia) ltac:(lia) Width ltac:(lia) Node) as (ns & ord & stop & Lz & Hz & Bz & Limit).
destruct(unused_allocation_header entry z tab heap idx cap stride id (proj1 M) eq_refl Head Hp Low Lim ltac:(lia) Fit Large Node) as (-> & Header).
unfold next_capacity in Header;destruct(N.ltb_spec cap (w2n idx));[|lia].
assert (Cp:code pre=guest_table) by (change (code z=guest_table);rewrite (evaluate_code_invariant _ _ _ _ Node);exact(proj1 M)).
assert (Tp:has_word pre (strlit "t") tab) by (apply bind_other;[discriminate|exact T]).
assert(Bp:has_word pre(strlit "bit")bit) by(apply bind_other;[discriminate|exact Bit]).
pose proof Lz as (Range & _ & _ & _ & _ & _ & _ & _ & Ns & _).
destruct(internal_after_alloc_header pre fin tab ns ord (2*cap) idx bit ret Range ltac:(lia)
(header_read_at pre tab 40 ns Tp (proj1 Ns)(proj2 Ns)) (bind_same _ _ _) Bp Tail) as(Id & Dom & Hdr).
split;[exact Id|exists ns,ord;change(fresh_layout fin tab heap ns ord pos size stride (2*cap)(idx+n2w 1)%w)].
apply(transport_fresh_layout pre fin);[|exact(conj Lz Header)].
intros off w SmallOff _ [D W];split;[rewrite Dom;exact D|exact(eq_trans(Hdr off SmallOff)W)].
Qed.
Theorem internal_resize_layout {F} (s t:state 64 F) tab heap keys nodes order pos size stride cap ni nl n p d ret:
fresh_layout s tab keys nodes order pos size stride cap ni ->heap_ptr_at s heap ->w2n tab+88<=w2n heap ->w2n heap<=w2n heap_limit ->2<=cap ->cap<w2n ni<=cap+1 ->w2n nl<=cap ->w2n n<=cap ->w2n p<=cap ->
mapped s ->has_word s(strlit "t")tab ->has_word s(strlit "d")d ->has_word s(strlit "nl")nl ->has_word s(strlit "n")n ->has_word s(strlit "p")p ->
evaluate(insertion_internal,s)=(Some(panSem.Return ret),t) ->exists ns ord,fresh_layout t tab heap ns ord pos size stride (2*cap)(ni+n2w 1)%w.
Proof.
intros (Layout & Head) Hp Low Lim Min BI BL BN BP M T Bit L N P Run;pose proof(proj1 M) as Code.
change insertion_internal with (DecCall(strlit "ni")One(strlit "htab_new_internal")[Var Local(strlit "t");Var Local(strlit "d")]insertion_relink) in Run.
destruct(returned_bind_state _ _ _ _ _ _ _ _ Run) as (vs & pc & ls & sh & id & z & fin & Args & Look & Call & Tail & ->).
cbn [extra.OPT_MMAP eval] in Args;rewrite T,Bit in Args;injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "htab_new_internal")=Some([(strlit "t",One);(strlit "bit",One)],(function_body guestFn_htab_new_internal,One))) by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite Code,Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st) in * end.
destruct(growing_internal_fresh entry z tab heap keys nodes order pos size stride cap ni d id M eq_refl eq_refl Head Hp Low Lim Min BI Layout Call) as(-> & ns & ord & New).
lazymatch type of Tail with evaluate(_,?st)=_=>set(pre:=st) in * end.
pose proof New as ((Range & _ & _ & _ & _ & _ & _ & _ & Ns & _) & _).
assert(Tp:has_word pre(strlit "t")tab) by(apply bind_other;[discriminate|exact T]).
assert(Read:eval pre(table_arg 40)=Some(ValWord ns)) by(exact(header_read_at pre tab 40 ns Tp (proj1 Ns)(proj2 Ns))).
assert(Binds:forall k,List.In k link_indices ->exists i,has_word pre k i /\w2n i<=2*cap).
{ intros k [<-|[<-|[<-|[<-|Bad]]]];try contradiction.
- exists ni;split;[apply bind_same|lia].
- exists nl;split;[apply bind_other;[discriminate|exact L]|lia].
- exists n;split;[apply bind_other;[discriminate|exact N]|lia].
- exists p;split;[apply bind_other;[discriminate|exact P]|lia]. }
exists ns,ord;change(fresh_layout fin tab heap ns ord pos size stride (2*cap)(ni+n2w 1)%w).
apply(transport_fresh_layout pre fin);[|exact New].
intros off w Small Keep Slot;exact(relink_table_field pre fin tab ns ord (2*cap) w off ret Small Keep Range Tp Read Slot Binds Tail).
Qed.
End Qz80f.

Module Qz810.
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
Import Qz192 Qz1f Qz12c Qz9c Qz171.
Import asm.
Import Qz193 Qz13a Qz9d Qz129.
Import Qz194 Qz8b.
Import Qz195.
Import Qz197.
Import Qz1a7.
Import Qz196 Qz1e Qzf6 Qz70 Qz6f Qzeb Qzbf.
Import Qz1a8 Qz1d0 Qz1a9.
Import alignment.
Import Qz571.
Import Qz18e.
Import Qzb Qzb0 Qz6f Qzeb Qz19e Qz1b5 Qz1ae Qz1e Qzfc Qz175 Qz191 Qz12c.
Import Qz1a0 Qz19b Qz96 Qz9b Qz9c Qz9d Qz99 Qzc7 Qzc4 Qz8a Qzf Qzd Qz19d Qz199 Qzb4 Qz197 Qz22 Qz136 Qz1b8 Qzfe Qzd5.
Import Qz1b9.
Import Qz1bf.
Import Qz54e Qz52e Qz572 Qz327.
Import Qz195 Qz573 Qz574.
Import Qz129 Qz575.
Import Qz52f.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Import Qz572 Qz574 Qz571 Qz18e Qz19d.
Import Parameters SourceSemantics.
Import Qz318 Qz576 Qz577 Qz1bf Qz1a0 Qz537 Qz1e Qz96.
Import Qz57a Qz57b Qz1b9 Qz19a Qz1bd.
Import Qz1ba.
Import Qz1b6 Qz19c Qz54f Qz1bb.
Import Qz7e2 Qz572 Qz515.
Import Qz805 Qz531 Qz579.
Import Qz5c9 Qz7e1 Qz7e4 Qz51f Qzfe Qz1b8.
Lemma grow_call_frontier {F}(s t:state 64 F) tab heap cap stride:
code s=guest_table ->has_word s(strlit "t")tab ->growth_header s tab heap cap stride ->w2n tab+88<=w2n heap ->w2n heap<=w2n heap_limit ->
growth_fits cap stride ->allocated_growth_fits cap stride ->evaluate(grow_call,s)=(None,t) ->
gas_cell t tab 32=Word heap /\exists ord stop,gas_cell t tab 48=Word ord /\heap_ptr_at t stop /\w2n ord+(2*cap+1)*8<=w2n stop /\aligned 3 stop.
Proof.
intros Code T (Hp & Dc & Cap & Ds & St) Low Lim Fit Large E.
destruct(ordinary_call_exit _ _ _ _ _ E Logic.I) as(vs & pc & ls & rt & ret & mid & Args & Look & Body & _ & ->).
cbn [extra.OPT_MMAP eval] in Args;rewrite T in Args;injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "htab_grow")=Some([(strlit "t",One)],(function_body guestFn_htab_grow,One))) by(vm_compute;reflexivity).
unfold lookup_code in Look.
rewrite Code in Look.
rewrite Fn in Look.
destruct(_ && _)%bool in Look;[|discriminate Look].
injection Look as BP LS RT;subst pc ls rt.
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st) in Body end.
destruct(grow_relocation_frontier en mid tab heap cap stride ret Code eq_refl Hp Low Lim Dc Cap Ds St Fit Large Body)
as(((ns & oo & R & Below & Room & K & N & O) & _) & ord & stop & Order & Stop & Bound & Limit & Align).
split;[exact K|exists ord,stop;exact(conj Order(conj Stop(conj Bound Align)))].
Qed.
Theorem growing_node_storage {F} (s t:state 64 F) tab heap old order idx cap stride ret:
code s=guest_table ->array_ranges tab old order cap ->gas_cell s tab 40=Word old ->gas_cell s tab 48=Word order ->
has_word s(strlit "t")tab ->node_header s tab(n2w 0)idx cap stride ->heap_ptr_at s heap ->w2n heap<=w2n heap_limit ->
aligned 3 heap ->aligned 3 old ->aligned 3 order ->w2n order+(cap+1)*8<=w2n heap ->cap<w2n idx ->
growth_fits cap stride ->allocated_growth_fits cap stride ->
evaluate(function_body guestFn_htab_new_node,s)=(Some(panSem.Return ret),t) ->
table_array_storage t tab (2*cap).
Proof.
intros Code R Old OldOrd T Head Hp Lim Ah Al AO Size Grow Fit Large Run.
pose proof R as (Lo & NR & OR);assert(Low:w2n tab+88<=w2n heap) by lia.
assert(Small:cap<dimword 64) by(pose proof(w2n_lt idx);lia).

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
destruct (seq_return_after _ _ _ _ _ (fun a b r R=>Qz171.falls_through_sound (If grow_node_test grow_call panLang.Skip) eq_refl a b _ R) Tail) as (u & Guard & End).

destruct (Head 80 _ (or_intror(or_intror(or_introl eq_refl)))) as (Dc & C).
destruct (Head 8 _ (or_intror(or_intror(or_intror eq_refl)))) as (Ds & S).
assert (H:growth_header two tab heap cap stride) by (unfold growth_header;auto).
assert (Test:eval two grow_node_test=Some(ValWord(n2w 1))).
{ unfold grow_node_test;cbn [eval];rewrite (header_read_at two tab 80 _ T2 Dc C).
assert (I:has_word two (strlit "next") idx) by apply bind_same;rewrite I;cbn [ValWord word_cmp];rewrite word_lo_w2n,w2n_n2w,N.mod_small by exact Small.
destruct (N.ltb_spec cap (w2n idx));[reflexivity|lia]. }
rewrite evaluate_eqn in Guard;cbn [evaluate_body] in Guard;rewrite Test in Guard;change (evaluate(grow_call,two)=(None,u)) in Guard.
assert(Tu:has_word u(strlit "t")tab) by(unfold has_word;rewrite(proj1(discard_done _ _ _ _ Guard));exact T2).
pose proof(grow_call_header two u tab heap cap stride 64 ltac:(auto) Code T2 H Low Lim Fit Large Guard) as K.
change(gas_cell u tab 64=gas_cell two tab 64) in K.
assert(Slot:leaf_table_slot u tab 64 idx) by(split;[rewrite(proj1(evaluate_invariants _ _ _ _ Guard));exact Dn|rewrite K;exact Nv]).
destruct(grow_call_heap two u tab heap cap stride Code T2 H Low Lim Fit Large Guard) as (((nodes & ord & R2 & _ & _ & _ & NP & OP) & _) & _).
destruct(grow_call_frontier two u tab heap cap stride Code T2 H Low Lim Fit Large Guard) as(Key & oo & stop & Order & Stop & Bound & As).
destruct(grow_call_node_cells two u tab heap old cap stride Code T2 H Low Lim Old Al Lo ltac:(lia) Fit Large Guard) as(nn & Ptr & AN & Above & Copy).
destruct(grow_call_order_cells two u tab heap order cap stride Code T2 H Low Lim OldOrd AO ltac:(lia) ltac:(lia) Fit Large Guard) as(oo' & PtrO & AO' & _).
rewrite NP in Ptr;injection Ptr as <-;rewrite OP in Order,PtrO;injection Order as <-;injection PtrO as <-.
assert(Gl:globals finish=globals u) by(exact(globals_check_sound _ copy_globals_env node_finish eq_refl u finish _ (eq_trans(evaluate_code_invariant _ _ _ _ Guard) Code) End)).
pose proof(finish_node_footprint u finish tab idx ret Tu Slot End) as Keep.
assert(Hdr:forall f,f<64 ->gas_cell finish tab f=gas_cell u tab f).
{ intros f B;unfold gas_cell;apply Keep;intro E;apply offset_equal in E;[lia|change(f<18446744073709551616);lia|reflexivity]. }
change(table_array_storage finish tab (2*cap));exists heap,nodes,ord,stop.
rewrite !Hdr by lia;split;[exact Key|split;[exact NP|split;[exact OP|]]].
split;[exact Ah|split;[exact AN|split;[exact AO'|split;[unfold heap_ptr_at;rewrite Gl;exact Stop|]]]].
exact(conj As Bound).
Qed.
End Qz810.

Module Qz811.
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
Import Qz1a0 Qz19b Qz96 Qz9b Qz9c Qz9d Qz99 Qzc7 Qzc4 Qz8a Qzf Qzd Qz19d Qz199 Qzb4 Qz197 Qz22 Qz136 Qzd5.
Import Qz19c Qzd6 Qz1b5 Qz1b6 Qz1b9.
Import Qz1ba.
Import Qz1bb Qz1b7.
Import Qz195 Qz19a.
Import Qz1bd Qz1bc.
Import Qz1be Qz1bf.
Import Qz1c0 Qz511.
Import Qz11 Qz1f.
Import Qz513.
Import Qz51f Qz54f.
Import Qz7e4 Qz540 Qz5c0 Qz5c1.
Import Qz515 Qz5b5 Qz5b4 Qz541 Qz53d Qz5a4 Qz512 Qz5c3 Qz55c.
Import Qz5c9 Qz810 Qz1b8 Qzfe.
Import alignment.
Import Qz80f.
Definition array_storage_bounds {F}(s:state 64 F) (keys nodes order:word 64) cap:=aligned 3 keys /\aligned 3 nodes /\aligned 3 order /\
exists hp,heap_ptr_at s hp /\aligned 3 hp /\w2n order+(cap+1)*8<=w2n hp.
Lemma storage_bounds {F}(s:state 64 F) tab keys nodes order pos size stride cap:
insertion_table_layout s tab keys nodes order pos size stride cap ->table_array_storage s tab cap ->array_storage_bounds s keys nodes order cap.
Proof.
intros(_ & _ & _ & _ & _ & _ & _ & (_ & K) & (_ & N) & _ & (_ & O))
(k & n & o & hp & K0 & N0 & O0 & Ak & An & Ao & Hp & Ah & End).
rewrite K in K0;injection K0 as <-;rewrite N in N0;injection N0 as <-;rewrite O in O0;injection O0 as <-.
exact(conj Ak(conj An(conj Ao(ex_intro _ hp(conj Hp(conj Ah End)))))).
Qed.
Lemma bounds_storage {F}(s:state 64 F) tab keys nodes order pos size stride cap:
insertion_table_layout s tab keys nodes order pos size stride cap ->array_storage_bounds s keys nodes order cap ->table_array_storage s tab cap.
Proof.
intros(_ & _ & _ & _ & _ & _ & _ & (_ & K) & (_ & N) & _ & (_ & O))
(Ak & An & Ao & hp & Hp & Ah & End).
exists keys,nodes,order,hp;auto 9.
Qed.
Lemma storage_same_fields {F}(s t:state 64 F) tab cap:
globals t=globals s ->(forall off,off=32 \/off=40 \/off=48 ->gas_cell t tab off=gas_cell s tab off) ->
table_array_storage s tab cap ->table_array_storage t tab cap.
Proof.
intros G H (k & n & o & hp & K & N & O & Ak & An & Ao & Hp & Ah & End).
exists k,n,o,hp;rewrite !H by auto;unfold heap_ptr_at in *;rewrite G;auto 10.
Qed.
Theorem growing_internal_storage {F}(s t:state 64 F) tab heap keys nodes order pos size stride cap idx bit ret:
mapped s ->has_word s(strlit "t")tab ->has_word s(strlit "bit")bit ->
node_header s tab(n2w 0)idx cap stride ->heap_ptr_at s heap ->w2n tab+88<=w2n heap ->w2n heap<=w2n heap_limit ->
2<=cap ->cap<w2n idx<=cap+1 ->insertion_table_layout s tab keys nodes order pos size stride cap ->
aligned 3 heap ->aligned 3 nodes ->aligned 3 order ->w2n order+(cap+1)*8<=w2n heap ->
evaluate(function_body guestFn_htab_new_internal,s)=(Some(panSem.Return ret),t) ->
table_array_storage t tab (2*cap).
Proof.
intros M T Bit Head Hp Low Lim Min Grow Layout0 Ah An Ao Bound Run.
pose proof Layout0 as (Ranges & KeyLow & Room & P & Width & Len & Str & K & N & Count & O).
pose proof Ranges as (_ & RoomN & RoomO);change (w2n heap_limit) with 2952790016 in RoomO.
assert (Small:cap+2<dimword 64 /\ size+32<dimword 64) by (change (dimword 64) with 18446744073709551616;nia).
change(evaluate(DecCall(strlit "n")One(strlit "htab_new_node")[Var Local(strlit "t")] internal_after_alloc,s)=(Some(panSem.Return ret),t)) in Run.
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
destruct(grown_node_table_layout entry z tab heap idx size stride pos cap id (proj1 M) eq_refl Head Hp Low Lim ltac:(lia)
Fit Large Slots ltac:(lia) ltac:(lia) Width ltac:(lia) Node) as (ns & ord & stop & Lz & Hz & Bz & Limit).
destruct(unused_allocation_header entry z tab heap idx cap stride id (proj1 M) eq_refl Head Hp Low Lim ltac:(lia) Fit Large Node) as (-> & Header).
unfold next_capacity in Header;destruct(N.ltb_spec cap (w2n idx));[|lia].
assert (Cp:code pre=guest_table) by (change (code z=guest_table);rewrite (evaluate_code_invariant _ _ _ _ Node);exact(proj1 M)).
assert (Tp:has_word pre (strlit "t") tab) by (apply bind_other;[discriminate|exact T]).
assert(Bp:has_word pre(strlit "bit")bit) by(apply bind_other;[discriminate|exact Bit]).
pose proof Lz as (Range & _ & _ & _ & _ & _ & _ & _ & Ns & _).
destruct(internal_after_alloc_header pre fin tab ns ord (2*cap) idx bit ret Range ltac:(lia)
(header_read_at pre tab 40 ns Tp (proj1 Ns)(proj2 Ns)) (bind_same _ _ _) Bp Tail) as(Id & Dom & Hdr).
pose proof(growing_node_storage entry z tab heap nodes order idx cap stride _ (proj1 M) Ranges (proj2 N)(proj2 O) eq_refl Head Hp Lim Ah An Ao Bound (proj1 Grow) Fit Large Node) as At.
change(table_array_storage fin tab (2*cap));refine(storage_same_fields pre fin tab (2*cap) _ _ At).
- exact(globals_check_sound _ copy_globals_env internal_after_alloc eq_refl pre fin _ Cp Tail).
- intros off Cases;apply Hdr;lia.
Qed.
Theorem internal_resize_storage {F} (s t:state 64 F) tab heap keys nodes order pos size stride cap ni nl n p d ret:
fresh_layout s tab keys nodes order pos size stride cap ni ->heap_ptr_at s heap ->w2n tab+88<=w2n heap ->w2n heap<=w2n heap_limit ->2<=cap ->cap<w2n ni<=cap+1 ->w2n nl<=cap ->w2n n<=cap ->w2n p<=cap ->
mapped s ->has_word s(strlit "t")tab ->has_word s(strlit "d")d ->has_word s(strlit "nl")nl ->has_word s(strlit "n")n ->has_word s(strlit "p")p ->
aligned 3 heap ->aligned 3 nodes ->aligned 3 order ->w2n order+(cap+1)*8<=w2n heap ->
evaluate(insertion_internal,s)=(Some(panSem.Return ret),t) ->table_array_storage t tab (2*cap).
Proof.
intros (Layout & Head) Hp Low Lim Min BI BL BN BP M T Bit L N P Ah An Ao Bound Run;pose proof(proj1 M) as Code.
change insertion_internal with (DecCall(strlit "ni")One(strlit "htab_new_internal")[Var Local(strlit "t");Var Local(strlit "d")]insertion_relink) in Run.
destruct(returned_bind_state _ _ _ _ _ _ _ _ Run) as (vs & pc & ls & sh & id & z & fin & Args & Look & Call & Tail & ->).
cbn [extra.OPT_MMAP eval] in Args;rewrite T,Bit in Args;injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "htab_new_internal")=Some([(strlit "t",One);(strlit "bit",One)],(function_body guestFn_htab_new_internal,One))) by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite Code,Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st) in * end.
pose proof(growing_internal_storage entry z tab heap keys nodes order pos size stride cap ni d id M eq_refl eq_refl Head Hp Low Lim Min BI Layout Ah An Ao Bound Call) as Arrays.
destruct(growing_internal_fresh entry z tab heap keys nodes order pos size stride cap ni d id M eq_refl eq_refl Head Hp Low Lim Min BI Layout Call) as(-> & ns & ord & New).
lazymatch type of Tail with evaluate(_,?st)=_=>set(pre:=st) in * end.
pose proof New as ((Range & _ & _ & _ & _ & _ & _ & _ & Ns & _) & _).
assert(Tp:has_word pre(strlit "t")tab) by(apply bind_other;[discriminate|exact T]).
assert(Read:eval pre(table_arg 40)=Some(ValWord ns)) by(exact(header_read_at pre tab 40 ns Tp (proj1 Ns)(proj2 Ns))).
assert(Binds:forall k,List.In k link_indices ->exists i,has_word pre k i /\w2n i<=2*cap).
{ intros k [<-|[<-|[<-|[<-|Bad]]]];try contradiction.
- exists ni;split;[apply bind_same|lia].
- exists nl;split;[apply bind_other;[discriminate|exact L]|lia].
- exists n;split;[apply bind_other;[discriminate|exact N]|lia].
- exists p;split;[apply bind_other;[discriminate|exact P]|lia]. }
assert(Final:fresh_layout fin tab heap ns ord pos size stride (2*cap)(ni+n2w 1)%w).
{ apply(transport_fresh_layout pre fin);[|exact New].
intros off w Small Keep Slot;exact(relink_table_field pre fin tab ns ord (2*cap) w off ret Small Keep Range Tp Read Slot Binds Tail). }
destruct(storage_bounds pre tab heap ns ord pos size stride (2*cap) (proj1 New) Arrays) as(Ak & Am & Ao' & stop & Hstop & As' & Space).
change(table_array_storage fin tab (2*cap));apply(bounds_storage fin tab heap ns ord pos size stride _ (proj1 Final));split;[exact Ak|split;[exact Am|split;[exact Ao'|]]].
exists stop;split;[unfold heap_ptr_at;rewrite(globals_check_sound _ copy_globals_env insertion_relink eq_refl pre fin _ (eq_trans(evaluate_code_invariant _ _ _ _ Call) Code) Tail);exact Hstop|auto].
Qed.
End Qz811.

Module Qz812.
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
Import Qz55b Qz5b1.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz1a0 Qz19b Qz96 Qz9b Qz9c Qz9d Qz99 Qzc7 Qzc4 Qz8a Qzf Qzd Qz19d Qz199 Qzb4 Qz197 Qz22 Qz136 Qz1b8 Qzfe Qzd5.
Import Qz19c Qzd6 Qz1b5 Qz1b6 Qz1b9.
Import Qz1ba.
Import Qz1bb Qz1b7.
Import Qz195 Qz19a.
Import Qz1bd Qz1bc.
Import Qz1be Qz1bf.
Import Qz1f.

Import Qz522 Qz515 Qz538.
Import Qz53c Qz541.
Import Qz537 Qz198 Qz52e.
Import Qz55c Qz55d Qz55e.
Import Qz55f.
Import Qz53d Qz560.
Import Qz561 Qz540 Qz523 Qz51f Qz524 Qz1c0.
Import Qz562 Qz56f Qz564 Qz566 Qz570 Qz568 Qz569.
Import alignment.
Import Parameters.
Import Qz57c.
Import Qz5b2 Qz5a2 Qz591 Qz559 Qz55a Qz592.
Import Qz1b6 Qz1b9.
Import Qz80f Qz5be Qz5b4.
Import Qz5c9 Qz811.
Theorem internal_growth_pair_storage {F} (s t:state 64 F) tab heap keys nodes order pos size stride cap next n p d value ret:
fresh_layout s tab keys nodes order pos size stride cap next ->heap_ptr_at s heap ->w2n tab+88<=w2n heap ->w2n heap<=w2n heap_limit ->2<=cap ->w2n next=cap ->w2n pos<cap ->w2n n<=cap ->w2n p<=cap ->
mapped s ->has_word s(strlit "t")tab ->has_word s(strlit "d")d ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->has_word s(strlit "n")n ->has_word s(strlit "p")p ->
aligned 3 heap ->aligned 3 nodes ->aligned 3 order ->w2n order+(cap+1)*8<=w2n heap ->
evaluate(insertion_allocations,s)=(Some(panSem.Return ret),t) ->
table_array_storage t tab (2*cap).
Proof.
intros (Lay & Head) Hp Low Lim Min Room Pos BN BP M T Bit V N P Ah An Ao Bound Run.
change insertion_allocations with (DecCall(strlit "nl")One(strlit "htab_new_leaf")[Var Local(strlit "t");Var Local(strlit "key");Var Local(strlit "value")]insertion_internal) in Run.
destruct(returned_bind_state _ _ _ _ _ _ _ _ Run) as (vs & pc & ls & sh & id & z & fin & Args & Look & Call & Tail & ->).
cbn [extra.OPT_MMAP eval] in Args;rewrite T,V in Args;destruct(FLOOKUP(locals s)(strlit "key"));[injection Args as <-|discriminate Args].
assert(Fn:FLOOKUP guest_table(strlit "htab_new_leaf")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(function_body guestFn_htab_new_leaf,One))) by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st) in * end.
destruct(in_capacity_leaf_layout entry z tab next size stride keys nodes order pos cap value id M eq_refl eq_refl Head ltac:(lia) Pos Lay Call) as (-> & Globals & Next & Layout).
lazymatch type of Tail with evaluate(_,?st)=_=>set(pre:=st) in * end.
pose proof Lay as ((_ & _ & OR) & _);change(w2n heap_limit) with 2952790016 in OR.
assert(BI:w2n(next+n2w 1)%w=cap+1) by(rewrite frame_slot_offset by(change(dimword 64) with 18446744073709551616;lia);lia).
assert(Heap:heap_ptr_at pre heap) by(change(heap_ptr_at z heap);unfold heap_ptr_at;rewrite Globals;exact Hp).
exact(internal_resize_storage pre fin tab heap keys nodes order(pos+n2w 1)%w size stride cap(next+n2w 1)%w next n p d ret
(conj Layout Next) Heap Low Lim Min ltac:(lia) ltac:(lia) BN BP (mapped_preserved _ _ _ _ Call M)
ltac:(apply bind_other;[discriminate|exact T]) ltac:(apply bind_other;[discriminate|exact Bit]) (bind_same _ _ _)
ltac:(apply bind_other;[discriminate|exact N]) ltac:(apply bind_other;[discriminate|exact P]) Ah An Ao Bound Tail).
Qed.
End Qz812.

Module Qz813.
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
Import Qz55b Qz5b1.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz1a0 Qz19b Qz96 Qz9b Qz9c Qz9d Qz99 Qzc7 Qzc4 Qz8a Qzf Qzd Qz19d Qz199 Qzb4 Qz197 Qz22 Qz136 Qz1b8 Qzfe Qzd5.
Import Qz19c Qzd6 Qz1b5 Qz1b6 Qz1b9.
Import Qz1ba.
Import Qz1bb Qz1b7.
Import Qz195 Qz19a.
Import Qz1bd Qz1bc.
Import Qz1be Qz1bf.
Import Qz1f.

Import Qz522 Qz515 Qz538.
Import Qz53c Qz541.
Import Qz537 Qz198 Qz52e.
Import Qz55c Qz55d Qz55e.
Import Qz55f.
Import Qz53d Qz560.
Import Qz561 Qz540 Qz523 Qz51f Qz524 Qz1c0.
Import Qz562 Qz56f Qz564 Qz566 Qz570 Qz568 Qz569.
Import alignment.
Import Parameters.
Import Qz57c.
Import Qz5b2 Qz5a2 Qz591 Qz559 Qz55a Qz592.
Import Qz1b6 Qz1b9.
Import Qz80f Qz5be Qz5b4.
Theorem internal_growth_pair_layout {F} (s t:state 64 F) tab heap keys nodes order pos size stride cap next n p d value ret:
fresh_layout s tab keys nodes order pos size stride cap next ->heap_ptr_at s heap ->w2n tab+88<=w2n heap ->w2n heap<=w2n heap_limit ->2<=cap ->w2n next=cap ->w2n pos<cap ->w2n n<=cap ->w2n p<=cap ->
mapped s ->has_word s(strlit "t")tab ->has_word s(strlit "d")d ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->has_word s(strlit "n")n ->has_word s(strlit "p")p ->
evaluate(insertion_allocations,s)=(Some(panSem.Return ret),t) ->
exists ns ord,fresh_layout t tab heap ns ord (pos+n2w 1)%w size stride (2*cap)((next+n2w 1)+n2w 1)%w.
Proof.
intros (Lay & Head) Hp Low Lim Min Room Pos BN BP M T Bit V N P Run.
change insertion_allocations with (DecCall(strlit "nl")One(strlit "htab_new_leaf")[Var Local(strlit "t");Var Local(strlit "key");Var Local(strlit "value")]insertion_internal) in Run.
destruct(returned_bind_state _ _ _ _ _ _ _ _ Run) as (vs & pc & ls & sh & id & z & fin & Args & Look & Call & Tail & ->).
cbn [extra.OPT_MMAP eval] in Args;rewrite T,V in Args;destruct(FLOOKUP(locals s)(strlit "key"));[injection Args as <-|discriminate Args].
assert(Fn:FLOOKUP guest_table(strlit "htab_new_leaf")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(function_body guestFn_htab_new_leaf,One))) by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st) in * end.
destruct(in_capacity_leaf_layout entry z tab next size stride keys nodes order pos cap value id M eq_refl eq_refl Head ltac:(lia) Pos Lay Call) as (-> & Globals & Next & Layout).
lazymatch type of Tail with evaluate(_,?st)=_=>set(pre:=st) in * end.
pose proof Lay as ((_ & _ & OR) & _);change(w2n heap_limit) with 2952790016 in OR.
assert(BI:w2n(next+n2w 1)%w=cap+1) by(rewrite frame_slot_offset by(change(dimword 64) with 18446744073709551616;lia);lia).
assert(Heap:heap_ptr_at pre heap) by(change(heap_ptr_at z heap);unfold heap_ptr_at;rewrite Globals;exact Hp).
exact(internal_resize_layout pre fin tab heap keys nodes order(pos+n2w 1)%w size stride cap(next+n2w 1)%w next n p d ret
(conj Layout Next) Heap Low Lim Min ltac:(lia) ltac:(lia) BN BP (mapped_preserved _ _ _ _ Call M)
ltac:(apply bind_other;[discriminate|exact T]) ltac:(apply bind_other;[discriminate|exact Bit]) (bind_same _ _ _)
ltac:(apply bind_other;[discriminate|exact N]) ltac:(apply bind_other;[discriminate|exact P]) Tail).
Qed.
End Qz813.

Module Qz814.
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
Import Qz192 Qz1f Qz12c Qz9c Qz171.
Import asm.
Import Qz193 Qz13a Qz9d Qz129.
Import Qz194 Qz8b.
Import Qz195.
Import Qz197.
Import Qz1a7.
Import Qz196 Qz1e Qzf6 Qz70 Qz6f Qzeb Qzbf.
Import Qz1a8 Qz1d0 Qz1a9.
Import alignment.
Import Qz571.
Import Qz18e.
Import Qzb Qzb0 Qz6f Qzeb Qz19e Qz1b5 Qz1ae Qz1e Qzfc Qz175 Qz191 Qz12c.
Import Qz1a0 Qz19b Qz96 Qz9b Qz9c Qz9d Qz99 Qzc7 Qzc4 Qz8a Qzf Qzd Qz19d Qz199 Qzb4 Qz197 Qz22 Qz136 Qz1b8 Qzfe Qzd5.
Import Qz1b9.
Import Qz1bf.
Import Qz54e Qz52e Qz572 Qz327.
Import Qz195 Qz573 Qz574.
Import Qz129 Qz575.
Import Qz52f.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Import Qz572 Qz574 Qz571 Qz18e Qz19d.
Import Parameters SourceSemantics.
Import Qz318 Qz576 Qz577 Qz1bf Qz1a0 Qz537 Qz1e Qz96.
Import Qz57a Qz57b Qz1b9 Qz19a Qz1bd.
Import Qz1ba.
Import Qz1b6 Qz19c Qz54f Qz1bb.
Import Qz1c0.
Import Qz806 Qz807 Qz57c Qz568 Qz569.
Import Qz512 Qz5a6 Qz808 Qz540.
Theorem growing_internal_ready {F} (s t:state 64 F) tab heap keys old order root size pos nl idx cap stride live tag p n d ret:
let count:=(pos+n2w 1)%w in
mapped s ->sourceBase<=w2n heap ->insertion_table_layout s tab keys old order count size stride cap ->
staged_leaf_index s tab old order root(n2w size)pos nl cap live tag ->insertion_parent live tag(recorded_edge s old)root d p n ->
has_word s(strlit "t")tab ->has_word s(strlit "bit")d ->node_header s tab(n2w 0)idx cap stride ->heap_ptr_at s heap ->w2n heap<=w2n heap_limit ->
aligned 3 old ->aligned 3 order ->w2n order+(cap+1)*8<=w2n heap ->cap<w2n idx<=2*cap ->w2n nl<=cap ->
growth_fits cap stride ->allocated_growth_fits cap stride ->
evaluate(function_body guestFn_htab_new_internal,s)=(Some(panSem.Return ret),t) ->
ret=ValWord idx /\exists nodes ord,initialized_split t tab heap nodes ord root size stride pos idx nl n p d (2*cap) live tag.
Proof.
intros count M Base Layout Stage Par T Bit Head Hp Lim Al AO End Bound BL Fit Large Run.
pose proof Stage as (_ & (_ & _ & Bounds & _) & _);assert(Fresh:~live idx) by(intro L;specialize(Bounds idx L);lia).
assert(Dist:idx<>nl) by(intros ->;lia).
pose proof(proj1 M) as C.
change(evaluate(DecCall(strlit "n")One(strlit "htab_new_node")[Var Local(strlit "t")] internal_after_alloc,s)=(Some(panSem.Return ret),t)) in Run.
destruct(returned_bind_state _ _ _ _ _ _ _ _ Run) as (vs & pc & ls & sh & id & z & fin & Args & Look & Call & Tail & ->).
cbn [extra.OPT_MMAP eval] in Args;rewrite T in Args;injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "htab_new_node")=Some([(strlit "t",One)],(function_body guestFn_htab_new_node,One))) by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite C,Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st) in * end.
destruct(growing_staged_allocator entry z tab heap keys old order root size pos nl idx cap stride live tag p n d id M Base Layout Stage Par eq_refl Head Hp Lim Al AO End Bound BL Fit Large Call) as (-> & nodes & ord & Layout2 & Stage2 & Parent).
lazymatch type of Tail with evaluate(_,?st)=_=>set(pre:=st) in * end.
pose proof(next_leaf_layout pre tab heap nodes ord count size stride (2*cap) idx Layout2 ltac:(lia)) as Ready.
destruct(initialized_split_after_alloc pre fin tab heap nodes ord root size stride pos idx nl n p d (2*cap) live tag ret Ready Stage2 Parent Fresh Dist ltac:(lia) (bind_same _ _ _) ltac:(apply bind_other;[discriminate|exact T]) ltac:(apply bind_other;[discriminate|exact Bit]) Tail) as (Ret & Done).
split;[exact Ret|exists nodes,ord;exact Done].
Qed.
End Qz814.

Module Qz815.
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
Import Qz192 Qz1f Qz12c Qz9c Qz171.
Import asm.
Import Qz193 Qz13a Qz9d Qz129.
Import Qz194 Qz8b.
Import Qz195.
Import Qz197.
Import Qz1a7.
Import Qz196 Qz1e Qzf6 Qz70 Qz6f Qzeb Qzbf.
Import Qz1a8 Qz1d0 Qz1a9.
Import alignment.
Import Qz571.
Import Qz18e.
Import Qzb Qzb0 Qz6f Qzeb Qz19e Qz1b5 Qz1ae Qz1e Qzfc Qz175 Qz191 Qz12c.
Import Qz1a0 Qz19b Qz96 Qz9b Qz9c Qz9d Qz99 Qzc7 Qzc4 Qz8a Qzf Qzd Qz19d Qz199 Qzb4 Qz197 Qz22 Qz136 Qz1b8 Qzfe Qzd5.
Import Qz1b9.
Import Qz1bf.
Import Qz54e Qz52e Qz572 Qz327.
Import Qz195 Qz573 Qz574.
Import Qz129 Qz575.
Import Qz52f.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Import Qz572 Qz574 Qz571 Qz18e Qz19d.
Import Parameters SourceSemantics.
Import Qz318 Qz576 Qz577 Qz1bf Qz1a0 Qz537 Qz1e Qz96.
Import Qz57a Qz57b Qz1b9 Qz19a Qz1bd.
Import Qz1ba.
Import Qz1b6 Qz19c Qz54f Qz1bb.
Import Qz1c0.
Import Qz806 Qz807 Qz57c Qz568 Qz569.
Import Qz808 Qz809 Qz80a Qz7e4 Qz5a2 Qz595 Qz591 Qz559 Qz546 Qz54c.
Import Qz80b.
Theorem allocated_staged_key_facts {F}(s t:state 64 F) tab heap keys old order root size pos nl idx cap stride lanes live tag p n d key witness side ret:
let bits:=(n2w size*n2w 8)%w in let count:=(pos+n2w 1)%w in
mapped s ->sourceBase<=w2n heap ->insertion_table_layout s tab keys old order count size stride cap ->
staged_leaf_index s tab old order root(n2w size)pos nl cap live tag ->insertion_parent live tag(recorded_edge s old)root d p n ->
has_word s(strlit "t")tab ->node_header s tab(n2w 0)idx cap stride ->heap_ptr_at s heap ->w2n heap<=w2n heap_limit ->
aligned 3 old ->aligned 3 order ->w2n order+(cap+1)*8<=w2n heap ->cap<w2n idx<=2*cap ->w2n nl<=cap ->
growth_fits cap stride ->allocated_growth_fits cap stride ->stride=8*lanes ->aligned 3 keys ->aligned 3 heap ->
sourceBase<=w2n keys ->allocated_query tab heap key size ->live n ->w2n d<w2n bits ->
staged_key_facts s old bits live tag (fun i=>slot_address keys i stride) n witness d nl key side ->
evaluate(function_body guestFn_htab_new_node,s)=(Some(panSem.Return ret),t) ->
exists ns ord,insertion_table_layout t tab heap ns ord count size stride (2*cap) /\
staged_leaf_index t tab ns ord root(n2w size)pos nl (2*cap) live tag /\
insertion_parent live tag(recorded_edge t ns)root d p n /\
staged_key_facts t ns bits live tag (fun i=>slot_address heap i stride) n witness d nl key side.
Proof.
intros bits count M Base Lay Stage Parent T Head Hp Lim An Ao End Grow BL Fit Large Str Ak Ah KB KLow Live Strict Facts Run.
destruct(growing_staged_allocator s t tab heap keys old order root size pos nl idx cap stride live tag p n d ret M Base Lay Stage Parent T Head Hp Lim An Ao End Grow BL Fit Large Run) as(_ & ns & ord & Lay2 & Stage2 & Parent2).
exists ns,ord;split;[exact Lay2|split;[exact Stage2|split;[exact Parent2|]]].
pose proof Lay as(R & KeyLow & KeyEnd & _ & Width & _ & _ & Ks & Ns & _ & Os).
pose proof R as(HLow & NR & OR);pose proof Stage as(_ & (Tree & _ & Bounds & _) & _);pose proof Stage2 as(_ & (Tree2 & _) & _).
destruct(growing_allocator_contents s t tab heap old order idx cap stride ret (proj1 M) R (proj2 Ns)(proj2 Os) T Head Hp Lim An Ao End (proj1 Grow) Fit Large Run) as(moved & ord2 & Ptr & _ & _ & _ & _ & _ & _ & Copy & _).
pose proof Lay2 as(_ & _ & _ & _ & _ & _ & _ & _ & (_ & Ptr2) & _);rewrite Ptr2 in Ptr;injection Ptr as <-.
assert(Keys:=growing_node_key_bit s t tab heap keys idx cap stride lanes size ret Str Width M T Head Hp KB KeyLow ltac:(lia) Lim Ak Ah (proj2 Ks) (proj1 Grow) Fit Large Run).
assert(SmallBits:w2n bits<=size*8) by(unfold bits;rewrite word_mul_n2w,w2n_n2w;apply N.Div0.mod_le).
apply(move_staged_key_facts s t old ns bits live tag (fun i=>slot_address keys i stride)(fun i=>slot_address heap i stride) n witness d nl key side Tree Tree2 Live Strict).
- intros i b V _;unfold node_word;destruct b;f_equal;[pose proof(Copy i 2 (Bounds i V) ltac:(lia)) as E|pose proof(Copy i 1 (Bounds i V) ltac:(lia)) as E];cbn in E;rewrite E;reflexivity.
- intros i q [V| ->] B;[apply Keys;[exact(Bounds i V)|lia]|apply Keys;lia].
- eapply(allocating_node_preserves_query s t tab heap cap stride idx ret key size d (proj1 M) T Head Hp ltac:(lia) Lim ltac:(pose proof(w2n_lt idx);lia) Fit Large Run KLow).
apply N.Div0.div_lt_upper_bound;lia.
- exact Facts.
Qed.
End Qz815.

Module Qz816.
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
Import Qz192 Qz1f Qz12c Qz9c Qz171.
Import asm.
Import Qz193 Qz13a Qz9d Qz129.
Import Qz194 Qz8b.
Import Qz195.
Import Qz197.
Import Qz1a7.
Import Qz196 Qz1e Qzf6 Qz70 Qz6f Qzeb Qzbf.
Import Qz1a8 Qz1d0 Qz1a9.
Import alignment.
Import Qz96 Qz571 Qz52e.
Import Qzc7 Qz572 Qz19d Qz18e.
Import Qz19e Qz1b5 Qz1ae Qzfc Qz175.
Import Qz1a0 Qz19b Qz9b Qz199 Qzb4 Qz22 Qz1b8 Qzfe Qzd5.
Import Qz1b9.
Import Qz1bf.
Import Qz54e Qz327.
Import Qz573 Qz574.
Import Qz575.
Import Qz52f.
Open Scope N_scope.
Local Opaque guest_table evaluate.

Import Parameters SourceSemantics.
Import Qz318 Qz576 Qz577 Qz537.
Import Qz57a Qz57b Qz19a Qz1bd.
Import Qz1ba.
Import Qz1b6 Qz19c Qz54f Qz1bb.
Import Qz1c0.
Import Qz806 Qz807 Qz57c Qz568 Qz569.
Import Qz512 Qz5a6 Qz808 Qz540.
Import Qz5a2 Qz591.

Open Scope N_scope.
Local Opaque guest_table evaluate.

Import Qz1b7 Qz55d Qz814 Qz56f Qz564 Qz566.
Import Qz592 Qz5b1 Qz595.
Import Qz80b Qz80c Qz815 Qz80d.
Lemma relocated_query_regions tab heap nodes ord cap stride key size:
allocated_query tab heap key size ->w2n key+size<=w2n heap ->w2n heap<=w2n nodes ->w2n nodes<=w2n ord ->
disjoint_table_query tab heap nodes ord cap stride key size.
Proof.
intros Q End NS OS;split;[now left|intros a J]. destruct(Q a J) as(B & H).
split;[exact H|split;[left;exact B|split;left;lia]].
Qed.
Theorem region_internal_keys {F} (s t:state 64 F) tab heap keys old order root size pos nl idx cap stride lanes live tag p n d key witness side ret:
let count:=(pos+n2w 1)%w in
mapped s ->sourceBase<=w2n heap ->insertion_table_layout s tab keys old order count size stride cap ->
staged_leaf_index s tab old order root(n2w size)pos nl cap live tag ->insertion_parent live tag(recorded_edge s old)root d p n ->
has_word s(strlit "t")tab ->has_word s(strlit "bit")d ->node_header s tab(n2w 0)idx cap stride ->heap_ptr_at s heap ->w2n heap<=w2n heap_limit ->
aligned 3 old ->aligned 3 order ->w2n order+(cap+1)*8<=w2n heap ->cap<w2n idx<=2*cap ->w2n nl<=cap ->
growth_fits cap stride ->allocated_growth_fits cap stride ->
stride=8*lanes ->aligned 3 keys ->aligned 3 heap ->sourceBase<=w2n keys ->allocated_query tab heap key size ->w2n key+size<=w2n heap ->live n ->
w2n d<w2n(n2w size*n2w 8:word 64)%w ->staged_key_facts s old(n2w size*n2w 8)%w live tag(fun i=>slot_address keys i stride)n witness d nl key side ->
evaluate(function_body guestFn_htab_new_internal,s)=(Some(panSem.Return ret),t) ->
ret=ValWord idx /\exists nodes ord,initialized_split t tab heap nodes ord root size stride pos idx nl n p d (2*cap) live tag /\w2n heap+(2*cap+1)*stride<=w2n nodes /\staged_key_facts t nodes(n2w size*n2w 8)%w live tag(fun i=>slot_address heap i stride)n witness d nl key side.
Proof.
intros count M Base Layout Stage Par T Bit Head Hp Lim Al AO End Bound BL Fit Large Str Ak Ah KB Foot Space Sub Small Facts Run.
pose proof Stage as (_ & (_ & _ & Bounds & _) & _);assert(Fresh:~live idx) by(intro L;specialize(Bounds idx L);lia).
assert(Dist:idx<>nl) by(intros ->;lia).
pose proof(proj1 M) as C.
change(evaluate(DecCall(strlit "n")One(strlit "htab_new_node")[Var Local(strlit "t")] internal_after_alloc,s)=(Some(panSem.Return ret),t)) in Run.
destruct(returned_bind_state _ _ _ _ _ _ _ _ Run) as (vs & pc & ls & sh & id & z & fin & Args & Look & Call & Tail & ->).
cbn [extra.OPT_MMAP eval] in Args;rewrite T in Args;injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "htab_new_node")=Some([(strlit "t",One)],(function_body guestFn_htab_new_node,One))) by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite C,Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st) in * end.
destruct(allocated_staged_key_facts entry z tab heap keys old order root size pos nl idx cap stride lanes live tag p n d key witness side id M Base Layout Stage Par eq_refl Head Hp Lim Al AO End Bound BL Fit Large Str Ak Ah KB Foot Sub Small Facts Call) as(nodes & ord & Layout2 & Stage2 & Parent & Moved).
destruct(unused_allocation_header entry z tab heap idx cap stride id (proj1 M) eq_refl Head Hp ltac:(pose proof(proj1 Layout) as(G0 & G1 & G2);lia) Lim ltac:(pose proof(w2n_lt idx);lia) Fit Large Call) as(-> & _).
lazymatch type of Tail with evaluate(_,?st)=_=>set(pre:=st) in * end.
pose proof(next_leaf_layout pre tab heap nodes ord count size stride (2*cap) idx Layout2 ltac:(lia)) as Ready.
pose proof Layout2 as(_ & _ & Room & _ & Width & _).
destruct(initialize_region_split pre fin tab heap nodes ord size stride (2*cap) root pos idx nl n p d live tag key witness side ret Ready Stage2 Parent Fresh Dist ltac:(lia) Sub Small Moved Room Width (query_before_arrays _ _ _ _ _ _ _ _ _ _ Layout2 Foot Space) ltac:(pose proof(w2n_lt heap);lia) (bind_same _ _ _) ltac:(apply bind_other;[discriminate|exact T]) ltac:(apply bind_other;[discriminate|exact Bit]) Tail) as(Ret & Done & Keys).
split;[exact Ret|exists nodes,ord;exact(conj Done(conj Room Keys))].
Qed.

Theorem region_internal_routed {F} (s t:state 64 F) tab heap keys old order root size pos nl idx cap stride lanes live tag p n d key witness side ret:
let count:=(pos+n2w 1)%w in
mapped s ->sourceBase<=w2n heap ->insertion_table_layout s tab keys old order count size stride cap ->
staged_leaf_index s tab old order root(n2w size)pos nl cap live tag ->insertion_parent live tag(recorded_edge s old)root d p n ->
has_word s(strlit "t")tab ->has_word s(strlit "d")d ->has_word s(strlit "nl")nl ->has_word s(strlit "n")n ->has_word s(strlit "p")p ->node_header s tab(n2w 0)idx cap stride ->heap_ptr_at s heap ->w2n heap<=w2n heap_limit ->
aligned 3 old ->aligned 3 order ->w2n order+(cap+1)*8<=w2n heap ->cap<w2n idx<=2*cap ->w2n nl<=cap ->
w2n pos<=cap ->nl<>n2w 0 ->(forall i,live i ->i<>n2w 0) ->~live nl ->live n ->w2n d<w2n(tag n) ->
growth_fits cap stride ->allocated_growth_fits cap stride ->
stride=8*lanes ->aligned 3 keys ->aligned 3 heap ->sourceBase<=w2n keys ->allocated_query tab heap key size ->w2n key+size<=w2n heap ->
has_word s(strlit "key")key ->w2n d<w2n(n2w size*n2w 8:word 64)%w ->
staged_key_facts s old(n2w size*n2w 8)%w live tag(fun i=>slot_address keys i stride)n witness d nl key side ->
evaluate(insertion_internal,s)=(Some(panSem.Return ret),t) ->
exists nodes ord,routed_index t tab nodes ord(splice_root p idx root)size count (2*cap)(inserted_live live idx nl)(inserted_tag tag idx nl d(n2w size*n2w 8)%w)(fun i=>slot_address heap i stride).
Proof.
intros count M Base Lay Stage Par T Bit L N P Head Hp Lim Al AO End Bound BL Pos LZ NZ Free Sub Strict Fit Large Str Ak Ah KB Foot Space Key Small Facts Run.
pose proof Stage as (_ & (_ & _ & Bounds & _) & _);assert(Fresh:~live idx) by(intro V;specialize(Bounds idx V);lia).
assert(Dist:idx<>nl) by(intros ->;lia).
assert(IZ:idx<>n2w 0) by(intro E;rewrite E in Bound;change(cap<0<=2*cap) in Bound;lia).
pose proof(proj1 M) as Code.
change insertion_internal with (DecCall(strlit "ni")One(strlit "htab_new_internal")[Var Local(strlit "t");Var Local(strlit "d")]insertion_relink) in Run.
destruct(returned_bind_state _ _ _ _ _ _ _ _ Run) as (vs & pc & ls & sh & id & z & fin & Args & Look & Call & Tail & ->).
cbn [extra.OPT_MMAP eval] in Args;rewrite T,Bit in Args;injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "htab_new_internal")=Some([(strlit "t",One);(strlit "bit",One)],(function_body guestFn_htab_new_internal,One))) by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite Code,Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st) in * end.
destruct(region_internal_keys entry z tab heap keys old order root size pos nl idx cap stride lanes live tag p n d key witness side id M Base Lay Stage Par eq_refl eq_refl Head Hp Lim Al AO End Bound BL Fit Large Str Ak Ah KB Foot Space Sub Small Facts Call) as(-> & ns & ord & Ready & AllKeys & (Located & Leaf & Part & Prefix & Opp) & Query & NewBit & Earlier).
lazymatch type of Tail with evaluate(_,?st)=_=>set(pre:=st) in * end.
pose proof Ready as((Range & BoundI & CPos & Low & KeyRoom & Size & _) & _).
exists ns,ord;change(routed_index fin tab ns ord(splice_root p idx root)size count (2*cap)(inserted_live live idx nl)(inserted_tag tag idx nl d(n2w size*n2w 8)%w)(fun i=>slot_address heap i stride)).
apply(publish_region_split pre fin tab heap ns ord root size stride pos idx nl n p d (2*cap) live tag key witness side ret Ready NZ ltac:(lia) ltac:(lia) Dist IZ LZ Fresh Free Sub Strict Located Leaf Part Prefix Query NewBit Earlier Opp).
- exact AllKeys.
- destruct Lay as(_ & _ & _ & _ & Width & _);exact Width.
- eapply relocated_query_regions;[exact Foot|exact Space|lia|destruct Range as(_ & NR & _);lia].
- pose proof(w2n_lt heap);lia.
- apply bind_other;[discriminate|exact T].
- apply bind_same.
- apply bind_other;[discriminate|exact L].
- apply bind_other;[discriminate|exact N].
- apply bind_other;[discriminate|exact P].
- apply bind_other;[discriminate|exact Key].
- apply bind_other;[discriminate|exact Bit].
- exact Tail.
Qed.
End Qz816.

Module Qz817.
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
Import Qz55b Qz5b1.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz1a0 Qz19b Qz96 Qz9b Qz9c Qz9d Qz99 Qzc7 Qz8a Qz19d Qz199 Qzb4 Qz197 Qz22 Qz136 Qz1b8 Qzfe Qzd5.
Import Qz19c Qzd6 Qz1b6 Qz1b9.
Import Qz1ba.
Import Qz1bb Qz1b7.
Import Qz1bc Qz195 Qz19a.
Import Qz1bd.
Import Qz1be Qz1bf.
Import Qz1f.

Import Qz522 Qz515 Qz537 Qz538.
Import Qz53c Qz541.
Import Qz198 Qz52e.
Import Qz55c Qz55d Qz55e.
Import Qz55f.
Import Qz53d Qz560.
Import Qz561 Qz540 Qz523 Qz51f Qz524 Qz1c0.
Import Qz562 Qz56f Qz564 Qz566 Qz570 Qz568 Qz569.
Import alignment.
Import Parameters.
Import Qz57c.
Import Qz5b2 Qz5a2 Qz591 Qz559 Qz55a Qz592.


Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qz80f Qz5be Qz5b4.

Open Scope N_scope.
Local Opaque evaluate guest_table.



Import Qz583 Qz582 Qz57f Qz1b3 Qza0 Qz7f Qz54d Qz1c1 Qz7a.
Import Qz5b3 Qz587.
Import Qz5b6.
Import Qz812 Qz5c9 Qz813.

Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qz59a Qz1b0 Qz1c3 Qz5a0.
Import Qz5a1 Qz534 Qz192 Qz1ad Qz54c.



Import Qz7f4.
Import Qz5bd.
Import Qz80b Qz80c Qz80d Qz816.
Definition resident_table_query tab heap keys nodes ord cap stride key size :=
allocated_query tab heap key size /\ w2n key+size<=w2n heap /\disjoint_table_query tab keys nodes ord cap stride key size.
Theorem resident_pair_routed {F} (s t:state 64 F) tab heap keys nodes order pos size stride lanes cap root next n p d live tag key witness side value ret:
let ni:=(next+n2w 1)%w in let count:=(pos+n2w 1)%w in let bits:=(n2w size*n2w 8)%w in let stored:=fun i=>slot_address keys i stride in
insertion_table_layout s tab keys nodes order pos size stride cap ->
indexed_rollback_table s tab nodes order root(n2w size)pos cap live tag ->
node_header s tab(n2w 0)next cap stride ->w2n next=cap ->w2n pos<cap ->next<>n2w 0 ->
(forall i,live i ->i<>n2w 0) ->~live ni ->~live next ->live n ->
insertion_parent live tag(recorded_edge s nodes)root d p n ->w2n d<w2n(tag n) ->
split_key_facts s nodes bits live tag stored n witness d side ->key_bit s key d=Some side ->
(forall q,w2n q<w2n d ->key_bit s key q=key_bit s(stored witness)q) ->
heap_ptr_at s heap ->w2n heap<=w2n heap_limit ->sourceBase<=w2n keys ->aligned 3 keys ->aligned 3 nodes ->aligned 3 order ->aligned 3 heap ->
w2n order+(cap+1)*8<=w2n heap ->stride=8*lanes ->2<=cap ->resident_table_query tab heap keys nodes order cap stride key size ->has_word s(strlit "key")key ->
mapped s ->has_word s(strlit "t")tab ->has_word s(strlit "d")d ->
FLOOKUP(locals s)(strlit "value")=Some(Val value) ->has_word s(strlit "n")n ->has_word s(strlit "p")p ->
evaluate(insertion_allocations,s)=(Some(panSem.Return ret),t) ->
exists ns ord,routed_index t tab ns ord(splice_root p ni root)size count (2*cap)(inserted_live live ni next)(inserted_tag tag ni next d bits)(fun i=>slot_address heap i stride).
Proof.
intros ni count bits stored Lay (Ranges & _ & _ & _ & _ & _ & Root & Tree & Index) Head Room Pos LZ NZ Fresh Free Sub Par Strict Facts Query Earlier Hp Lim KB Ak An Ao Ah End Str Min Sep K M T Bit V N P Run.
change insertion_allocations with (DecCall(strlit "nl")One(strlit "htab_new_leaf")[Var Local(strlit "t");Var Local(strlit "key");Var Local(strlit "value")]insertion_internal) in Run.
destruct(returned_bind_state _ _ _ _ _ _ _ _ Run) as (vs & pc & ls & sh & id & z & fin & Args & Look & Call & Tail & ->).
cbn [extra.OPT_MMAP eval] in Args;rewrite T,K,V in Args;injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "htab_new_leaf")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(function_body guestFn_htab_new_leaf,One))) by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st) in * end.
pose proof Ranges as (_ & _ & OR);change(w2n heap_limit) with 2952790016 in OR.
assert(Small:cap+2<dimword 64) by(change(dimword 64) with 18446744073709551616;lia).
assert(B:w2n next<=cap) by lia.
assert(IS:w2n ni=w2n next+1) by(apply frame_slot_offset;lia).
assert(CS:w2n count=w2n pos+1) by(apply frame_slot_offset;lia).
destruct(in_capacity_leaf_layout entry z tab next size stride keys nodes order pos cap value id M eq_refl eq_refl Head B Pos Lay Call) as (-> & Gl & Next & Layout).
destruct(in_capacity_leaf_fields entry z tab next size stride keys nodes order pos cap value _ M eq_refl eq_refl Head B Pos Lay Call) as (Tag & E1 & Back).
destruct(unused_leaf_old_records entry z tab next size stride keys nodes order pos cap value _ M eq_refl eq_refl Head B Pos Lay Call) as (Old & Entries).
lazymatch type of Tail with evaluate(_,?st)=_=>set(pre:=st) in * end.
assert(Dom:memaddrs pre=memaddrs s) by exact(proj1(evaluate_invariants _ _ _ _ Call)).
pose proof Tree as (_ & _ & Bounds & _).
assert(Field:forall i off,live i ->off<32 ->memory pre(node_field_word nodes i(n2w off))=memory s(node_field_word nodes i(n2w off))).
{ intros i off Valid Low;apply Old;[apply Bounds;exact Valid|intro Eq;apply Free;rewrite <-Eq;exact Valid|exact Low]. }
assert(Tr:rollback_tree pre nodes root bits cap live tag).
{ apply(rollback_tree_transfer s pre nodes nodes root bits cap live tag Tree);intros i off Val Low;split;[exact(Field i off Val Low)|rewrite Dom;auto]. }
assert(Pr:insertion_parent live tag(recorded_edge pre nodes)root d p n).
{ destruct Par as [R|(VP & Cut & Edge)];[left;exact R|right;split;[exact VP|split;[exact Cut|]]].
unfold recorded_edge,node_link in *;rewrite(Field p 8 VP ltac:(reflexivity)),(Field p 16 VP ltac:(reflexivity));exact Edge. }
assert(Stage:staged_leaf_index pre tab nodes order root(n2w size)pos next cap live tag).
{ split;[exact(unused_leaf_header_slot entry z tab next size stride keys nodes order pos cap value _ M eq_refl eq_refl Head B Pos Lay Call 56 root ltac:(lia) ltac:(discriminate) ltac:(discriminate) Root)|split;[exact Tr|]].
split;[rewrite word_mul_n2w;exact Tag|split;[exact Back|]].
intros j J;change(w2n j<w2n count) in J;destruct(N.lt_ge_cases(w2n j)(w2n pos)) as [Prior|Last].
- destruct(Index j Prior) as (oldleaf & E & Valid);exists oldleaf;split;[change(memory pre) with (memory z);rewrite(Entries j Prior);exact E|left;exact Valid].
- assert(Eq:j=pos) by(apply word_eq_w2n;lia);subst j;exists next;split;[exact E1|right;reflexivity]. }
pose proof(region_leaf_key_facts entry z tab keys nodes order pos size stride cap root next n witness d key side live tag value (ValWord next) Lay Head Tree Sub Free B Pos ltac:(apply(N.lt_le_trans _ _ _ Strict);exact(proj1(proj2(proj1 Tree n Sub))))) as KF.
specialize(KF Facts Query Earlier (proj2(proj2 Sep)) ltac:(pose proof(w2n_lt heap);pose proof(proj1(proj2 Sep));lia) M eq_refl eq_refl eq_refl Call).
pose proof Lay as(_ & KL & KR & _ & Width & _).
assert(Hp2:heap_ptr_at pre heap) by(change(heap_ptr_at z heap);unfold heap_ptr_at;rewrite Gl;exact Hp).
assert(Fits:growth_fits cap stride /\allocated_growth_fits cap stride).
{ unfold growth_fits,allocated_growth_fits;split;intros j [->|[->| ->]];change(dimword 64) with 18446744073709551616;pose proof Ranges as(HL & NR & OR2);change(w2n heap_limit) with 2952790016 in OR2;nia. }
exact(region_internal_routed pre fin tab heap keys nodes order root size pos next ni cap stride lanes live tag p n d key witness side ret
(mapped_preserved _ _ _ _ Call M) ltac:(destruct Ranges as(_ & NR & _);lia) Layout Stage Pr
ltac:(apply bind_other;[discriminate|exact T]) ltac:(apply bind_other;[discriminate|exact Bit]) (bind_same _ _ _)
ltac:(apply bind_other;[discriminate|exact N]) ltac:(apply bind_other;[discriminate|exact P]) Next Hp2 Lim An Ao End ltac:(lia) B ltac:(lia) LZ NZ Free Sub Strict (proj1 Fits)(proj2 Fits) Str Ak Ah KB (proj1 Sep) (proj1(proj2 Sep))
ltac:(apply bind_other;[discriminate|exact K]) ltac:(apply(N.lt_le_trans _ _ _ Strict);exact(proj1(proj2(proj1 Tree n Sub)))) KF Tail).
Qed.

Theorem resident_pair_ready {F} (s t:state 64 F) tab heap keys nodes order pos size stride lanes cap root next n p d live tag key witness side value ret:
let ni:=(next+n2w 1)%w in let count:=(pos+n2w 1)%w in let bits:=(n2w size*n2w 8)%w in let stored:=fun i=>slot_address keys i stride in
insertion_table_layout s tab keys nodes order pos size stride cap ->
indexed_rollback_table s tab nodes order root(n2w size)pos cap live tag ->
node_header s tab(n2w 0)next cap stride ->w2n next=cap ->w2n pos<cap ->next<>n2w 0 ->
(forall i,live i ->i<>n2w 0) ->~live ni ->~live next ->live n ->
insertion_parent live tag(recorded_edge s nodes)root d p n ->w2n d<w2n(tag n) ->
split_key_facts s nodes bits live tag stored n witness d side ->key_bit s key d=Some side ->
(forall q,w2n q<w2n d ->key_bit s key q=key_bit s(stored witness)q) ->
heap_ptr_at s heap ->w2n heap<=w2n heap_limit ->sourceBase<=w2n keys ->aligned 3 keys ->aligned 3 nodes ->aligned 3 order ->aligned 3 heap ->
w2n order+(cap+1)*8<=w2n heap ->stride=8*lanes ->2<=cap ->resident_table_query tab heap keys nodes order cap stride key size ->has_word s(strlit "key")key ->
mapped s ->has_word s(strlit "t")tab ->has_word s(strlit "d")d ->
FLOOKUP(locals s)(strlit "value")=Some(Val value) ->has_word s(strlit "n")n ->has_word s(strlit "p")p ->
evaluate(insertion_allocations,s)=(Some(panSem.Return ret),t) ->
exists ns ord,ready_routed_table t tab heap ns ord size stride (2*cap) count(ni+n2w 1)%w.
Proof.
intros ni count bits stored Lay Index Head Room Pos LZ NZ Fresh Free Sub Par Strict Facts Query Earlier Hp Lim KB Ak An Ao Ah End Str Min Sep K M T Bit V N P Run.
destruct(resident_pair_routed s t tab heap keys nodes order pos size stride lanes cap root next n p d live tag key witness side value ret Lay Index Head Room Pos LZ NZ Fresh Free Sub Par Strict Facts Query Earlier Hp Lim KB Ak An Ao Ah End Str Min Sep K M T Bit V N P Run) as(ns & ord & Routed).
pose proof Index as(Ranges & _ & _ & _ & _ & _ & _ & (_ & _ & Bounds & _) & _).
assert(BN:w2n n<=cap) by exact(Bounds n Sub).
assert(BP:w2n p<=cap) by(destruct Par as[(-> & _)|(Valid & _)];[apply N.le_0_l|exact(Bounds p Valid)]).
destruct(internal_growth_pair_layout s t tab heap keys nodes order pos size stride cap next n p d value ret (conj Lay Head) Hp ltac:(destruct Ranges as(A & B & _);lia) Lim Min Room Pos BN BP M T Bit V N P Run) as(nodes2 & order2 & Layout).
pose proof Layout as((_ & _ & _ & _ & _ & _ & _ & _ & (_ & NPtr) & _ & (_ & OPtr)) & _).
pose proof Routed as((_ & _ & _ & _ & (_ & N2) & (_ & O2) & _) & _).
rewrite NPtr in N2;injection N2 as <-;rewrite OPtr in O2;injection O2 as <-.
exists nodes2,order2;split;[exact Layout|exists(splice_root p ni root),(inserted_live live ni next),(inserted_tag tag ni next d bits);split;[exact Routed|]].
pose proof Ranges as(_ & _ & OR);change(w2n heap_limit) with 2952790016 in OR.
assert(NI:w2n ni=cap+1) by(unfold ni;rewrite frame_slot_offset by(change(dimword 64) with 18446744073709551616;lia);lia).
intros i [Valid|[->| ->]];rewrite frame_slot_offset by(change(dimword 64) with 18446744073709551616;lia).
- split;[destruct(N.eq_dec(w2n i)0) as[Z|Ne];[exfalso;apply(NZ i Valid);apply word_eq_w2n;exact Z|lia]|pose proof(Bounds i Valid);lia].
- lia.
- lia.
Qed.

Theorem resident_search_growth {F} (s t:state 64 F) tab heap keys nodes order pos size stride lanes cap root next d live tag value key side leaf ret:
let ni:=(next+n2w 1)%w in let count:=(pos+n2w 1)%w in let bits:=(n2w size*n2w 8)%w in let stored:=fun i=>slot_address keys i stride in
insertion_table_layout s tab keys nodes order pos size stride cap ->
indexed_rollback_table s tab nodes order root(n2w size)pos cap live tag ->
node_header s tab(n2w 0)next cap stride ->0<w2n next ->w2n next=cap ->w2n pos<cap ->
heap_ptr_at s heap ->w2n heap<=w2n heap_limit ->sourceBase<=w2n keys ->aligned 3 keys ->aligned 3 nodes ->aligned 3 order ->aligned 3 heap ->w2n order+(cap+1)*8<=w2n heap ->stride=8*lanes ->2<=cap ->resident_table_query tab heap keys nodes order cap stride key size ->
(forall i,live i ->0<w2n i<w2n next) ->mapped s ->has_word s(strlit "t")tab ->has_word s(strlit "d")d ->
FLOOKUP(locals s)(strlit "value")=Some(Val value) ->has_word s(strlit "key")key ->
w2n d<w2n bits ->tag leaf=bits ->partitioned_keys s nodes live tag stored bits ->shared_key_prefix s nodes live tag stored bits ->key_bit s key d=Some side ->key_bit s(stored leaf)d=Some(negb side) ->
(forall q,w2n q<w2n d ->key_bit s key q=key_bit s(stored leaf)q) ->
lookup_path(lookup_next s nodes key tag)(fun j=>j=n2w 0 \/tag j=bits)root leaf ->
evaluate(insertion_setup insertion_allocations,s)=(Some(panSem.Return ret),t) ->
exists ns ord,ready_routed_table t tab heap ns ord size stride (2*cap) count(ni+n2w 1)%w /\table_array_storage t tab (2*cap).
Proof.
intros ni count bits stored Lay Index Head Nonzero Room Pos Hp Lim KB Ak An Ao Ah End Str Min Sep Before M T D V Key Cut Leaf Parts Prefix Query Opp Earlier Path Run.
pose proof Index as ((Lo & NR & OR) & _ & _ & _ & [ND NV] & _ & [RD RV] & (Tree & Top & _) & _).
pose proof Lay as (_ & KL & KR & _ & W & _);change(w2n heap_limit) with 2952790016 in OR.
assert(NZ:forall i,live i ->i<>n2w 0) by(intros i L Eq;specialize(Before i L);rewrite Eq in Before;change(0<0<w2n next) in Before;lia).
destruct(insertion_setup_strict s t insertion_allocations nodes root bits live tag d key stored leaf ret NZ Tree Top D Cut Key Leaf Parts ltac:(rewrite Query,Opp;destruct side;discriminate) Path
(header_read_at s tab 40 nodes T ND NV)(header_read_at s tab 56 root T RD RV) Run) as (u & fin & (i & p & I & L & P & Par & Strict & Located) & Fr & Loc & Tail & Final).
assert(Tu:has_word u(strlit "t")tab) by(unfold has_word;rewrite(Loc(strlit "t")eq_refl ltac:(discriminate) ltac:(discriminate) ltac:(discriminate));exact T).
assert(Du:has_word u(strlit "d")d) by(unfold has_word;rewrite(Loc(strlit "d")eq_refl ltac:(discriminate) ltac:(discriminate) ltac:(discriminate));exact D).
assert(Vu:FLOOKUP(locals u)(strlit "value")=Some(Val value)) by(rewrite(Loc(strlit "value")eq_refl ltac:(discriminate) ltac:(discriminate) ltac:(discriminate));exact V).
assert(Ku:has_word u(strlit "key")key) by(unfold has_word;rewrite(Loc(strlit "key")eq_refl ltac:(discriminate) ltac:(discriminate) ltac:(discriminate));exact Key).
assert(Facts:split_key_facts s nodes bits live tag stored i leaf d side).
{ split;[exact Located|split;[exact Leaf|split;[exact Parts|split;[exact Prefix|]]]].
intros x X Desc;rewrite(Prefix i x leaf L X Leaf Desc Located d Strict);exact Opp. }
assert(IS:w2n ni=w2n next+1) by(apply frame_slot_offset;change(dimword 64) with 18446744073709551616;lia).
assert(LZ:next<>n2w 0) by(intros E;rewrite E in Nonzero;change(0<0) in Nonzero;lia).
assert(Fresh:~live ni) by(intro Valid;specialize(Before ni Valid);lia).
assert(Free:~live next) by(intro Valid;specialize(Before next Valid);lia).
assert(Post:exists ns ord,ready_routed_table fin tab heap ns ord size stride (2*cap) count(ni+n2w 1)%w).
{ apply(resident_pair_ready u fin tab heap keys nodes order pos size stride lanes cap root next i p d live tag key leaf side value ret);try assumption.
all:first [change(heap_ptr_at(state_frame u)heap)|change(insertion_table_layout(state_frame u)tab keys nodes order pos size stride cap)|change(indexed_rollback_table(state_frame u)tab nodes order root(n2w size)pos cap live tag)|change(node_header(state_frame u)tab(n2w 0)next cap stride)|change(insertion_parent live tag(recorded_edge(state_frame u)nodes)root d p i)|change(mapped(state_frame u))|change(split_key_facts(state_frame u)nodes bits live tag stored i leaf d side)|change(key_bit(state_frame u)key d=Some side)|change(forall q,w2n q<w2n d ->key_bit(state_frame u)key q=key_bit(state_frame u)(stored leaf)q)];rewrite Fr;assumption. }
assert(Frame:table_array_storage fin tab (2*cap)).
{ apply(internal_growth_pair_storage u fin tab heap keys nodes order pos size stride cap next i p d value ret);try assumption.
- change(fresh_layout(state_frame u)tab keys nodes order pos size stride cap next);rewrite Fr;exact(conj Lay Head).
- change(heap_ptr_at(state_frame u)heap);rewrite Fr;exact Hp.
- lia.
- pose proof(Before i L);lia.
- destruct Par as[(-> & _)|(VP & _)];[apply N.le_0_l|pose proof(Before p VP);lia].
- change(mapped(state_frame u));rewrite Fr;exact M. }
destruct Post as(ns & ord & Post);exists ns,ord;split;[|change(table_array_storage(state_frame t)tab (2*cap));rewrite <-Final;exact Frame];change(ready_routed_table(state_frame t)tab heap ns ord size stride (2*cap) count(ni+n2w 1)%w);rewrite <-Final;exact Post.
Qed.

Theorem resident_comparison_growth {F} (s t:state 64 F) tab heap keys nodes order pos size stride lanes cap root next live tag value key leaf ret:
let stored:=fun i=>slot_address keys i stride in let bits:=(n2w size*n2w 8)%w in
insertion_table_layout s tab keys nodes order pos size stride cap ->routed_index s tab nodes order root size pos cap live tag stored ->
node_header s tab(n2w 0)next cap stride ->0<w2n next ->w2n next=cap ->w2n pos<cap ->
heap_ptr_at s heap ->w2n heap<=w2n heap_limit ->sourceBase<=w2n keys ->aligned 3 keys ->aligned 3 nodes ->aligned 3 order ->aligned 3 heap ->w2n order+(cap+1)*8<=w2n heap ->stride=8*lanes ->2<=cap ->resident_table_query tab heap keys nodes order cap stride key size ->
(forall i,live i ->0<w2n i<w2n next) ->mapped s ->has_word s(strlit "t")tab ->
FLOOKUP(locals s)(strlit "value")=Some(Val value) ->has_word s(strlit "key")key ->
has_word s(strlit "klen")(n2w size) ->table_key_width size ->has_word s(strlit "leaf")leaf ->live leaf ->tag leaf=bits ->
eval s existing_key_address=Some(ValWord(stored leaf)) ->lookup_path(lookup_next s nodes key tag)(fun j=>j=n2w 0 \/tag j=bits)root leaf ->
evaluate(set_comparison,s)=(Some(panSem.Return ret),t) ->growing_set_result t tab heap keys nodes order size stride cap pos next.
Proof.
intros stored bits Lay Routed Head Nonzero Room Pos Hp Lim KB Ak An Ao Ah End Str Min Sep Before M T V Key Len Width Leaf Live Tag A Path Run.
destruct(table_key_prefix_path s t (stored leaf)key size ret M Key A Len Width Run) as [(f & w & fin & Ne & Up & Frame)|(f & g & d & fin & side & Small & Side & Opp & Earlier & New & Frame)].
- left;split.
+ lazymatch type of Up with evaluate(_,?st)=_=>set(pre:=st) in Up end.
pose proof(Before leaf Live) as LL.
change(fresh_layout(state_frame t)tab keys nodes order pos size stride cap next);rewrite Frame.
exact(existing_fresh_layout pre fin tab keys nodes order pos size stride cap next leaf value ret (conj Lay Head) ltac:(lia)
ltac:(unfold pre,has_word;cbn [set_clock set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact T)
ltac:(unfold pre,has_word;cbn [set_clock set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Leaf)
ltac:(unfold pre;cbn [eval set_clock set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact V) Up).
+ exists root,live,tag;split;[|exact Before];apply(routed_index_frame fin t _ _ _ _ _ _ _ _ _ _ Frame).
lazymatch type of Up with evaluate(_,?st)=_=>set(pre:=st) in Up end.
pose proof Lay as (_ & LK & KN & _ & Size & _).
apply(update_existing_routed pre fin tab keys nodes order root size stride pos cap live tag leaf value ret Routed LK KN Size Live).
* rewrite <-word_mul_n2w;exact Tag.
* unfold pre,has_word;cbn [set_clock set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact T.
* unfold pre,has_word;cbn [set_clock set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Leaf.
* unfold pre;cbn [eval set_clock set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact V.
* exact Up.
- right;lazymatch type of New with evaluate(_,?st)=_=>set(pre:=st) in New end.
destruct Routed as (Index & Part & Prefix).
assert(Cut:w2n d<w2n bits) by(unfold bits;rewrite word_mul_n2w,w2n_n2w,N.mod_small;[exact Small|exact(proj2(table_key_width_fits _ Width))]).
assert(Tu:has_word pre(strlit "t")tab) by(unfold pre,has_word;cbn [set_clock set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact T).
assert(Ku:has_word pre(strlit "key")key) by(unfold pre,has_word;cbn [set_clock set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Key).
assert(Vu:FLOOKUP(locals pre)(strlit "value")=Some(Val value)) by(unfold pre;cbn [set_clock set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact V).
assert(Du:has_word pre(strlit "d")d) by apply bind_same.
destruct(resident_search_growth pre fin tab heap keys nodes order pos size stride lanes cap root next d live tag value key side leaf ret Lay Index Head Nonzero Room Pos Hp Lim KB Ak An Ao Ah End Str Min Sep Before M Tu Du Vu Ku Cut Tag ltac:(rewrite word_mul_n2w;exact Part) ltac:(rewrite word_mul_n2w;exact Prefix) Side Opp Earlier Path New) as(ns & ord & Ready & Storage).
exists ns,ord;split;[|change(table_array_storage(state_frame t)tab (2*cap));rewrite Frame;exact Storage];change(ready_routed_table(state_frame t)tab heap ns ord size stride (2*cap)(pos+n2w 1)%w((next+n2w 1)+n2w 1)%w);rewrite Frame;exact Ready.
Qed.
Theorem resident_public_growth {F} (s t:state 64 F) tab heap keys nodes order pos size stride lanes cap next value key ret:
ready_routed_table s tab keys nodes order size stride cap pos next ->0<w2n next ->w2n next=cap ->w2n pos<cap ->
heap_ptr_at s heap ->w2n heap<=w2n heap_limit ->sourceBase<=w2n keys ->aligned 3 keys ->aligned 3 nodes ->aligned 3 order ->aligned 3 heap ->w2n order+(cap+1)*8<=w2n heap ->stride=8*lanes ->2<=cap ->resident_table_query tab heap keys nodes order cap stride key size ->
mapped s ->has_word s(strlit "t")tab ->
FLOOKUP(locals s)(strlit "value")=Some(Val value) ->has_word s(strlit "key")key ->
table_key_width size ->evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
growing_set_result t tab heap keys nodes order size stride cap pos next.
Proof.
intros ((Lay & Head) & root & live & tag & Routed & Before) Nonzero Room Pos Hp Lim KB Ak An Ao Ah After Lanes Min Sep M T V K Width Run.
set(stored:=fun i=>slot_address keys i stride) in *.
pose proof Routed as ((R & _ & Len & _ & Ns & _ & Root & (Tree & Top & _) & _) & _).
pose proof Lay as (_ & _ & _ & _ & _ & _ & Str & Ks & _).
destruct(returned_decl _ _ _ _ _ _ _ Run) as (len & last1 & Read & R1 & ->).
change(eval s (table_arg 0)=Some len) in Read;rewrite(header_read_at _ _ _ _ T (proj1 Len) (proj2 Len)) in Read;injection Read as <-.
destruct(returned_decl _ _ _ _ _ _ _ R1) as (str & last2 & ReadS & R2 & ->).
assert(T1:has_word (set_var(strlit "klen")(ValWord(n2w size))s)(strlit "t")tab) by(apply bind_other;[discriminate|exact T]).
change(eval(set_var(strlit "klen")(ValWord(n2w size))s)(table_arg 8)=Some str) in ReadS.
rewrite(header_read_at _ _ _ _ T1 (proj1 Str)(proj2 Str)) in ReadS;injection ReadS as <-.
lazymatch type of R2 with evaluate(_,?st)=_=>set(before:=st) in * end.
assert (Tb:has_word before (strlit "t") tab) by (unfold before,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact T).
destruct(returned_bind_state _ _ _ _ _ _ _ _ R2) as (vs & b & ls & rt & val & z & u & A & L & Call & Tail & ->);clear Run R1 R2.
assert(Kb:has_word before(strlit "key")key) by(unfold before,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact K).
cbn [extra.OPT_MMAP eval] in A;rewrite Tb,Kb in A;injection A as <-.
assert (Fn:FLOOKUP guest_table(strlit "htab_find_leaf")=Some([(strlit "t",One);(strlit "key",One)],(function_body guestFn_htab_find_leaf,One))) by (vm_compute;reflexivity).
unfold lookup_code in L;change(code before) with (code s) in L;rewrite (proj1 M),Fn in L;destruct(_ && _)%bool in L;[|discriminate L].
injection L as B LS RT;subst b ls rt.
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st) in * end.
destruct(lookup_routed_result entry z tab(n2w size)nodes root live tag key val eq_refl eq_refl Len Ns Root Tree Top Call) as (leaf & -> & Valid & Path).
destruct(lookup_terminal_result entry z tab(n2w size)nodes root live tag _ eq_refl Len Ns Root Tree Top Call) as (other & Eq & _ & Terminal);injection Eq as <-.
assert(NZ:leaf<>n2w 0) by(intro Eq;pose proof(Before leaf Valid) as B;rewrite Eq in B;change(0<0<w2n next) in B;lia).
destruct Terminal as [Zero|Tag];[contradiction|].
pose proof(leaf_preserves_frame entry z _ (proj1 M) Call) as Frame.
destruct(returned_decl _ _ _ _ _ _ _ Tail) as (keyptr & last & KR & End & ->).
lazymatch type of KR with eval ?q _=_=>set(lookup_end:=q) in * end.
assert(Tl:has_word lookup_end(strlit "t")tab) by(unfold lookup_end,before,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact T).
assert(KSlot:leaf_table_slot lookup_end tab 32 keys) by(change(leaf_table_slot(state_frame z)tab 32 keys);rewrite Frame;exact Ks).
change(eval lookup_end(table_arg 32)=Some keyptr) in KR;rewrite(header_read_at _ _ _ _ Tl(proj1 KSlot)(proj2 KSlot)) in KR;injection KR as <-.
lazymatch type of End with evaluate(_,?st)=_=>set(st0:=st) in * end.
assert(F0:state_frame st0=state_frame s) by exact Frame.
assert(L:has_word st0(strlit "leaf")leaf) by(unfold st0,lookup_end,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
change(evaluate(Seq(If zero_leaf_guard first_insert_arm panLang.Skip)set_comparison,st0)=(Some(panSem.Return ret),last)) in End.
rewrite evaluate_eqn in End;cbn [evaluate_body] in End;rewrite fix_clock_evaluate,(evaluate_eqn (If _ _ _)) in End;cbn [evaluate_body] in End.
assert (Z:eval st0 zero_leaf_guard=Some(ValWord(n2w 0))).
{ cbn [zero_leaf_guard eval];rewrite L;cbn [ValWord word_cmp];destruct(bool_decide(leaf=n2w 0)) eqn:Q;[apply bool_decide_spec in Q;contradiction|reflexivity]. }
rewrite Z in End;change (negb(bool_decide((n2w 0:word 64)=n2w 0))) with false in End.
rewrite(evaluate_eqn panLang.Skip) in End;cbn [evaluate_body] in End.
assert(Adr:eval st0 existing_key_address=Some(ValWord(stored leaf))).
{ unfold existing_key_address,st0,lookup_end,before;cbn [eval extra.OPT_MMAP set_var set_locals locals];rewrite !FLOOKUP_UPDATE.
change(Some(ValWord(keys+(leaf*n2w stride+n2w 0))%w)=Some(ValWord(slot_address keys leaf stride))).
unfold slot_address,byte_offset;rewrite(proj1 WORD_ADD_0),<-(n2w_w2n leaf) at 1;rewrite word_mul_n2w;reflexivity. }
change(growing_set_result last tab heap keys nodes order size stride cap pos next).
apply(resident_comparison_growth st0 last tab heap keys nodes order pos size stride lanes cap root next live tag value key leaf ret).
- change(insertion_table_layout(state_frame st0)tab keys nodes order pos size stride cap);rewrite F0;exact Lay.
- exact(routed_index_frame s st0 _ _ _ _ _ _ _ _ _ _ F0 Routed).
- change(node_header(state_frame st0)tab(n2w 0)next cap stride);rewrite F0;exact Head.
- exact Nonzero.
- exact Room.
- exact Pos.
- change(heap_ptr_at(state_frame st0)heap);rewrite F0;exact Hp.
- exact Lim.
- exact KB.
- exact Ak.
- exact An.
- exact Ao.
- exact Ah.
- exact After.
- exact Lanes.
- exact Min.
- exact Sep.
- exact Before.
- exact(mapped_preserved _ entry _ _ Call M).
- unfold st0,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Tl.
- unfold st0,lookup_end,before;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact V.
- unfold st0,lookup_end,before,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact K.
- unfold st0,lookup_end,before,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity.
- exact Width.
- exact L.
- exact Valid.
- exact Tag.
- exact Adr.
- change(lookup_path(lookup_next(state_frame st0)nodes key tag)(fun j=>j=n2w 0 \/tag j=(n2w size*n2w 8)%w)root leaf);rewrite F0;exact Path.
- exact End.
Qed.
End Qz817.

Module Qz818.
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
Import Qzf Qzd Qzb Qz8a Qzb0 Qz1e Qza1 Qza2 Qz8e Qz3c6 Qz9b Qz2e9 Qz9c Qz96 Qz19b Qz3cf Qz7b2 Qzc0 Qz197 Qz9d Qz1a0.

Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qz1d0 Qz1dd Qz209 Qz7d2 Qz7d8 Qz7b0 Qz7d6 Qz7ca Qz7ad Qz15.

Import Qz7da Qz7d9 Qz7b1.
Import Qz1e3 Qz7db Qz7ee Qz7ef Qz7e9 Qz5bd Qz19f Qz1c0 Qz1b6 Qz1a0.
Import Qz7f0 Qz7f2 Qz7f1 Qza0.
Import Qz7f3 Qz51e Qz5da Qz432.
Import Qz5bf Qz5be Qz55b.
Import alignment.
Import Qz7f4 Qz7f5 Qz382.
Import Qz5c9.
Import Qz7f6 Qz80e Qz817.
Definition live_heap_table {F} (s:state 64 F) (heap tab:word 64) size stride :=
exists keys nodes order half pos next, let cap:=2*half in
ready_routed_table s tab keys nodes order size stride cap pos next /\
0<w2n next<=cap /\w2n next=2*w2n pos /\1<=half /\
aligned 3 keys /\aligned 3 nodes /\aligned 3 order /\w2n order+(cap+1)*8<=w2n heap.

Definition owned_heap_table {F} (s:state 64 F) (heap tab:word 64) size stride (P:word 64 ->word 64 ->word 64 ->N ->Prop) :=
exists keys nodes order half pos next, let cap:=2*half in
P keys nodes order cap /\
ready_routed_table s tab keys nodes order size stride cap pos next /\
0<w2n next<=cap /\w2n next=2*w2n pos /\1<=half /\
aligned 3 keys /\aligned 3 nodes /\aligned 3 order /\w2n order+(cap+1)*8<=w2n heap.

Theorem insert_owned_heap_table {F} (s t:state 64 F) tab heap key value ret size stride lanes P:
owned_heap_table s heap tab size stride P ->
(forall oldk oldn oldo cap ns ord, P oldk oldn oldo cap ->w2n heap<=w2n ns ->w2n heap<=w2n ord ->P heap ns ord (2*cap)) ->heap_ptr_at s heap ->aligned 3 heap ->w2n heap<=w2n heap_limit ->
sourceBase<=w2n tab ->table_key_width size ->stride=8*lanes ->
(forall keys nodes ord cap pos next,ready_routed_table s tab keys nodes ord size stride cap pos next -> P keys nodes ord cap ->
resident_table_query tab heap keys nodes ord cap stride key size) ->
mapped s ->has_word s(strlit "t")tab ->has_word s(strlit "key")key ->
FLOOKUP(locals s)(strlit "value")=Some(Val value) ->
evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
exists stop,heap_ptr_at t stop /\aligned 3 stop /\ w2n heap<=w2n stop<=w2n heap_limit /\
owned_heap_table t stop tab size stride P.
Proof.
intros (keys & nodes & order & half & pos & next & Protected & Ready & Bounds & Twice & Min & Ak & An & Ao & End)
Growth Hp Ah Limit Base Width Lanes Query M T K V Run.
set(cap:=2*half) in *.
pose proof Ready as((((TL & NR & ORoom) & KL & _ ) & _) & _).
change(w2n heap_limit) with 2952790016 in ORoom.
pose proof(Query keys nodes order cap pos next Ready Protected) as Regions.
assert(Front:allocated_through(w2n heap)(globals s)) by(exists heap;split;[exact Hp|lia]).
destruct(setter_keeps_frontier (w2n heap) s t _ M Front Run Logic.I) as(stop & Ptr & Grows & Fits).
destruct(setter_keeps_heap_alignment s t _ M (ex_intro _ heap (conj Hp Ah)) Run Logic.I) as(h & Other & Al).
rewrite Ptr in Other;injection Other as <-. exists stop;split;[exact Ptr|split;[exact Al|split;[lia|]]].
assert(Next:w2n((next+n2w 1)+n2w 1)%w=w2n next+2).
{ rewrite !frame_slot_offset by(change(dimword 64) with 18446744073709551616;
try rewrite frame_slot_offset by(change(dimword 64) with 18446744073709551616;lia);lia);lia. }
assert(Count:w2n(pos+n2w 1)%w=w2n pos+1) by(apply frame_slot_offset;change(dimword 64) with 18446744073709551616;lia).
assert(Hit:ready_routed_table t tab keys nodes order size stride cap pos next ->owned_heap_table t stop tab size stride P).
{ intro R;exists keys,nodes,order,half,pos,next;split;[exact Protected|split];[exact R|].
repeat split;try assumption;unfold cap in *;lia. }
destruct(N.eq_dec(w2n next)cap) as [Edge|Spare].
- destruct(resident_public_growth s t tab heap keys nodes order pos size stride lanes cap next value key ret Ready
ltac:(lia) Edge ltac:(lia) Hp Limit ltac:(lia) Ak An Ao Ah End Lanes ltac:(unfold cap;lia) Regions M T V K Width Run)
as[Same|(ns & ord & New & Storage)];[exact(Hit Same)|].
destruct(grown_storage_alignment _ _ _ _ _ _ _ _ _ _ New Storage) as(hp & HP & AK & AN & AO & Room).
unfold heap_ptr_at in HP;rewrite Ptr in HP;injection HP as <-.
exists heap,ns,ord,cap,(pos+n2w 1)%w,((next+n2w 1)+n2w 1)%w;split.
+ pose proof New as((((NT & NN & NO) & NK & KN & _) & _) & _).
assert(HN:w2n heap<=w2n ns) by(exact(N.le_trans _ _ _ (N.le_add_r _ _) KN)).
eapply Growth;[exact Protected|exact HN|exact(N.le_trans _ _ _ HN (N.le_trans _ _ _ (N.le_add_r _ _) NN))].
+ split;[exact New|].
repeat split;try assumption;rewrite ?Next,?Count;unfold cap in *;lia.
- destruct(region_public_spare s t tab keys nodes order pos size stride cap next value key ret Ready
ltac:(lia) ltac:(lia) ltac:(lia) (proj2(proj2 Regions)) ltac:(pose proof(proj1(proj2 Regions));pose proof(w2n_lt heap);lia) M T V K Width Run)
as[Same|New];[exact(Hit Same)|].
exists keys,nodes,order,half,(pos+n2w 1)%w,((next+n2w 1)+n2w 1)%w;split;[exact Protected|split];[exact New|].
repeat split;try assumption;rewrite ?Next,?Count;unfold cap in *;lia.
Qed.

Theorem insert_live_heap_table {F} (s t:state 64 F) tab heap key value ret size stride lanes:
live_heap_table s heap tab size stride ->heap_ptr_at s heap ->aligned 3 heap ->w2n heap<=w2n heap_limit ->
sourceBase<=w2n tab ->table_key_width size ->stride=8*lanes ->
(forall keys nodes ord cap pos next,ready_routed_table s tab keys nodes ord size stride cap pos next ->
resident_table_query tab heap keys nodes ord cap stride key size) ->
mapped s ->has_word s(strlit "t")tab ->has_word s(strlit "key")key ->
FLOOKUP(locals s)(strlit "value")=Some(Val value) ->
evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
exists stop,heap_ptr_at t stop /\aligned 3 stop /\ w2n heap<=w2n stop<=w2n heap_limit /\
live_heap_table t stop tab size stride.
Proof.
intros (keys & nodes & ord & half & pos & next & Layout) Hp Ah Lim Base Width Str Query M T K V Run.
eassert(Entry:owned_heap_table s heap tab size stride (fun _ _ _ _=>True)).
{ exists keys,nodes,ord,half,pos,next;auto. }
destruct(insert_owned_heap_table s t tab heap key value ret size stride lanes _ Entry
ltac:(intros;exact Logic.I) Hp Ah Lim Base Width Str (fun k n o c p nx R _=>Query k n o c p nx R) M T K V Run)
as(stop & Ptr & Al & Grows & ks & ns & os & h & p & n & _ & Post).
exists stop;split;[exact Ptr|split;[exact Al|split;[exact Grows|]]].
exists ks,ns,os,h,p,n;exact Post.
Qed.
End Qz818.

Module Qz819.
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
Import Qzf Qzd Qzb Qz8a Qzb0 Qz1e Qza1 Qza2 Qz8e Qz3c6 Qz9b Qz2e9 Qz9c Qz96 Qz19b Qz3cf Qz7b2 Qzc0 Qz197 Qz9d Qz1a0.

Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qz1d0 Qz1dd Qz209 Qz7d2 Qz7d8 Qz7b0 Qz7d6 Qz7ca Qz7ad Qz15.

Import Qz7da Qz7d9 Qz7b1.
Import Qz1e3 Qz7db Qz7ee Qz7ef Qz7e9 Qz5bd Qz19f Qz1c0 Qz1b6 Qz1a0.
Import Qz7f0 Qz7f2 Qz7f1 Qza0.
Import Qz7f3 Qz51e Qz5da Qz432.
Import Qz5bf Qz5be Qz55b.
Import alignment.
Import Qz7f4 Qz7f5 Qz382.
Import Qz5c9.
Import Qz7f6 Qz525 Qz5c7.

Import Qz7fc Qz7fb.

Import Qz7fd Qz802.
Import Qz804.
Import Qz7e7.
Definition segment_apart (base:word 64) bytes (other:word 64) len :=
w2n base+bytes<=w2n other \/w2n other+len<=w2n base.
Definition contained_word (base:word 64) bytes (a:word 64) :=
w2n base<=w2n a /\w2n a+8<=w2n base+bytes.
Lemma segment_packet base bytes a heap:
88<=w2n base ->24<=bytes ->w2n base+bytes<=w2n(heap:word 64) ->contained_word base bytes a ->
exists out:word 64,w2n base<=w2n out+80 /\w2n out+96<=w2n base+bytes /\
cells(saved_arena_packet out(n2w 0)(n2w 0))a.
Proof.
intros Low Size Room (Start & End);pose proof(w2n_lt heap) as Top;pose proof(w2n_lt a) as Fit.
destruct(N.le_gt_cases(w2n a+16)(w2n base+bytes)) as[First|Last].
- exists(n2w(w2n a-80));assert(Off:w2n(n2w(w2n a-80):word 64)=w2n a-80)
by(rewrite w2n_n2w,N.mod_small by lia;reflexivity).
split;[rewrite Off;lia|split;[rewrite Off;lia|left;apply w2n_11;rewrite frame_slot_offset,Off;lia]].
- exists(n2w(w2n a-88));assert(Off:w2n(n2w(w2n a-88):word 64)=w2n a-88)
by(rewrite w2n_n2w,N.mod_small by lia;reflexivity).
split;[rewrite Off;lia|split;[rewrite Off;lia|right;apply w2n_11;rewrite frame_slot_offset,Off;lia]].
Qed.
Definition table_outside_segment base bytes tab keys nodes ord cap stride:=
segment_apart base bytes tab 88 /\segment_apart base bytes keys((cap+1)*stride) /\
segment_apart base bytes nodes((cap+1)*32) /\segment_apart base bytes ord((cap+1)*8).
Lemma setter_segment_frame {F}(s t:state 64 F) tab keys nodes ord pos size stride cap next heap key value ret base bytes:
mapped s ->heap_ptr_at s heap ->w2n tab+88<=w2n heap ->w2n heap<=w2n heap_limit ->2<=cap ->
has_word s(strlit "t")tab ->has_word s(strlit "key")key ->has_word s(strlit "value")value ->
((root_known_empty s tab /\node_header s tab(n2w 0)next cap stride /\w2n next<=cap /\w2n pos<cap /\
insertion_table_layout s tab keys nodes ord pos size stride cap) \/
(table_key_width size /\ready_routed_table s tab keys nodes ord size stride cap pos next /\
0<w2n next /\w2n next<=cap+1 /\(w2n next<=cap ->w2n pos<cap))) ->
88<=w2n base ->24<=bytes ->w2n base+bytes<=w2n heap ->table_outside_segment base bytes tab keys nodes ord cap stride ->
evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
forall a,contained_word base bytes a ->memory t a=memory s a.
Proof.
intros M Ptr Floor Limit Min T K V Cases Base Size Fits (HT & KS & NS & OS) Run a Own.
destruct(segment_packet _ _ _ _ Base Size Fits Own) as(out & Low & End & Cell).
refine(separated_setter_keeps_cell s t out(n2w 0)(n2w 0)heap ret M Ptr ltac:(lia) Limit _ Run a Cell).
exists tab,keys,nodes,ord,pos,size,stride,cap,next,(Word value);split;[exact T|split;[exact V|split;[exact Floor|split;[exact Min|split]]]].
- destruct HT;[right|left];lia.
- split.
+ intros c Includes;destruct Includes as[->| ->];unfold outside_array;
rewrite frame_slot_offset by(pose proof(w2n_lt heap);lia);unfold segment_apart in KS,NS,OS;repeat split;lia.
+ destruct Cases as[E|R];[left;exact E|right;exists key;auto].
Qed.
End Qz819.

Module Qz81a.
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
Import Qz192 Qz1f Qz12c Qz9c Qz171.
Import asm.
Import Qz193 Qz13a Qz9d Qz129.
Import Qz194 Qz8b.
Import Qz195.
Import Qz197.
Import Qz1a7.
Import Qz196 Qz1e Qzf6 Qz70 Qz6f Qzeb Qzbf.
Import Qz1a8 Qz1d0 Qz1a9.
Import alignment.
Import Qz571.
Import Qz18e.
Import Qzb Qzb0 Qz6f Qzeb Qz19e Qz1b5 Qz1ae Qz1e Qzfc Qz175 Qz191 Qz12c.
Import Qz1a0 Qz19b Qz96 Qz9b Qz9c Qz9d Qz99 Qzc7 Qzc4 Qz8a Qzf Qzd Qz19d Qz199 Qzb4 Qz197 Qz22 Qz136 Qz1b8 Qzfe Qzd5.
Import Qz1b9.
Import Qz1bf.
Import Qz54e Qz52e Qz572 Qz327.
Import Qz195 Qz573 Qz574.
Import Qz129 Qz575.
Import Qz52f.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Import Qz572 Qz574 Qz571 Qz18e Qz19d.
Import Parameters SourceSemantics.
Import Qz318 Qz576 Qz577 Qz1bf Qz1a0 Qz537 Qz1e Qz96.
Import Qz57a Qz57b Qz1b9 Qz19a Qz1bd.
Import Qz1ba.
Import Qz1b6 Qz19c Qz54f Qz1bb.
Import Qz1c0.
Import Qz806 Qz807 Qz57c Qz568 Qz569.
Import Qz808 Qz809 Qz80a Qz5a2 Qz595 Qz591 Qz559 Qz546 Qz54c.
Import Qz3c6 Qz7e4 Qz7e3 Qz7e7.
Import Qz531 Qz80b Qz7dd Qz55b Qz55a.
Import Qz80c Qz818 Qz817.
Definition table_regions tab keys nodes ord cap stride:footprint :=
fun a=>~outside_array a tab 88 \/ ~outside_array a keys((cap+1)*stride) \/
~outside_array a nodes((cap+1)*32) \/ ~outside_array a ord((cap+1)*8).
Lemma disjoint_query_intervals keys bytes key size:
w2n key+size<=dimword 64 ->(forall a,query_words key size a ->outside_array a keys bytes) ->
w2n key+size<=w2n keys \/ w2n keys+bytes<=w2n key \/bytes=0 \/size=0.
Proof.
intros Fit Apart;destruct(N.le_gt_cases(w2n key+size)(w2n keys)) as[L|L];[now left|right].
destruct(N.le_gt_cases(w2n keys+bytes)(w2n key)) as[R|R];[now left|right].
destruct(N.eq_dec bytes 0) as[->|B];[now left|];destruct(N.eq_dec size 0) as[->|S];[now right|exfalso].
set(b:=N.max(w2n keys)(w2n key));set(j:=b-w2n key).
assert(J:j<size /\w2n key+j=b /\w2n keys<=b<w2n keys+bytes) by(unfold j,b;lia).
specialize(Apart _ (ex_intro _ j(conj (proj1 J) eq_refl)));unfold outside_array in Apart.
rewrite(query_cell_address key size j Fit (proj1 J)) in Apart;lia.
Qed.
Lemma resident_from_separation tab heap keys nodes ord cap stride key size:
0<size ->size<=stride ->w2n key+size<=dimword 64 ->
(forall a,query_words key size a ->w2n a+8<=w2n heap) ->
disjoint_cells(query_words key size)(table_regions tab keys nodes ord cap stride) ->
resident_table_query tab heap keys nodes ord cap stride key size.
Proof.
intros Width S Fit Below Apart.
assert(Ranges:forall a,query_words key size a ->outside_array a tab 88 /\
outside_array a keys((cap+1)*stride) /\outside_array a nodes((cap+1)*32) /\outside_array a ord((cap+1)*8)).
{ intros a Own;specialize(Apart a Own);unfold table_regions in Apart.
repeat split;apply NNPP;intro Bad;apply Apart;tauto. }
assert(J:size-1<size) by lia.
pose proof(Below _ (ex_intro _ (size-1)(conj J eq_refl))) as End.
rewrite(query_cell_address key size (size-1) Fit J) in End.
split;[intros a Own;split;[exact(Below a Own)|exact(proj1(Ranges a Own))]|split;[lia|split;[|exact Ranges]]].
destruct(disjoint_query_intervals keys ((cap+1)*stride) key size Fit
(fun a H=>proj1(proj2(Ranges a H)))) as[L|[R|[Z|Z]]];try tauto;nia.
Qed.
End Qz81a.

Module Qz81b.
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
Import Qzf Qzd Qzb Qz8a Qzb0 Qz1e Qza1 Qza2 Qz8e Qz3c6 Qz9b Qz2e9 Qz9c Qz96 Qz19b Qz3cf Qz7b2 Qzc0 Qz197 Qz9d Qz1a0.

Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qz1d0 Qz1dd Qz209 Qz7d2 Qz7d8 Qz7b0 Qz7d6 Qz7ca Qz7ad Qz15.

Import Qz7da Qz7d9 Qz7b1.
Import Qz1e3 Qz7db Qz7ee Qz7ef Qz7e9 Qz5bd Qz19f Qz1c0 Qz1b6 Qz1a0.
Import Qz7f0 Qz7f2 Qz7f1 Qza0.
Import Qz7f3 Qz51e Qz5da Qz432.
Import Qz5bf Qz5be Qz55b.
Import alignment.
Import Qz7f4 Qz7f5 Qz382.
Import Qz5c9.
Import Qz7f6 Qz525 Qz5c7.

Import Qz7fc Qz7fb.

Import Qz7fd Qz802.
Import Qz804.
Import Qz7e7.
Import Qz818 Qz819 Qz81a Qz817 Qz80b.
Definition separated_segments (owns:word 64 -> N -> Prop) tab stride keys nodes ord cap :=
forall base bytes,owns base bytes ->table_outside_segment base bytes tab keys nodes ord cap stride.

Lemma contained_outside base bytes a other len:
contained_word base bytes a -> segment_apart base bytes other len ->outside_array a other len.
Proof. unfold contained_word,segment_apart,outside_array;intros [? ?] [?|?];[left|right];lia. Qed.

Theorem insert_around_segments {F} (s t:state 64 F) tab heap key value ret size stride lanes
(owns:word 64 ->N ->Prop):
owned_heap_table s heap tab size stride (separated_segments owns tab stride) ->
(forall base bytes,owns base bytes ->88<=w2n base /\24<=bytes /\w2n base+bytes<=w2n heap) ->
(forall a,query_words key size a ->exists base bytes,owns base bytes /\contained_word base bytes a) ->
w2n key+size<=dimword 64 ->heap_ptr_at s heap ->aligned 3 heap ->w2n heap<=w2n heap_limit ->
sourceBase<=w2n tab ->table_key_width size ->stride=8*lanes ->
mapped s ->has_word s(strlit "t")tab ->has_word s(strlit "key")key ->has_word s(strlit "value")value ->
evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
(exists stop,heap_ptr_at t stop /\aligned 3 stop /\w2n heap<=w2n stop<=w2n heap_limit /\
owned_heap_table t stop tab size stride (separated_segments owns tab stride)) /\
forall base bytes a,owns base bytes ->contained_word base bytes a ->memory t a=memory s a.
Proof.
intros Entry Bounds Query Fit Hp Ah Limit Base Width Str M T K V Run.
split.
- eapply insert_owned_heap_table;[exact Entry| |exact Hp|exact Ah|exact Limit|exact Base|exact Width|exact Str| |exact M|exact T|exact K|exact V|exact Run].
+ intros ks ns os cap ns' os' Sep Nodes Order b len Hb.
destruct(Sep b len Hb) as(Header & _);destruct(Bounds b len Hb) as(_ & _ & End).
split;[exact Header|split;[left;exact End|split;left;lia]].
+ intros ks ns os cap pos next Ready Sep.
pose proof Ready as (((_ & _ & _ & _ & Small & _) & _) & _).
apply resident_from_separation;[unfold table_key_width in Width;lia|exact Small|exact Fit| |].
* intros a H;destruct(Query a H) as(b & len & Hb & [_ End]);specialize(Bounds b len Hb);lia.
* intros a H;destruct(Query a H) as(b & len & Hb & Own).
destruct(Sep b len Hb) as(A & B & C & D);unfold table_regions.
pose proof (contained_outside _ _ _ _ _ Own A);pose proof (contained_outside _ _ _ _ _ Own B);
pose proof (contained_outside _ _ _ _ _ Own C);pose proof (contained_outside _ _ _ _ _ Own D);tauto.
- intros b len a Hb Cell;destruct Entry as(ks & ns & os & half & pos & next & Sep & Ready & Nx & Twice & Min & Ak & An & Ao & End).
destruct(Bounds b len Hb) as(Low & Size & Below).
pose proof Ready as((((Floor & NR & ORoom) & _ ) & _) & _).
eapply setter_segment_frame with(tab:=tab)(heap:=heap)(keys:=ks)(nodes:=ns)(ord:=os)(cap:=2*half)(stride:=stride)(pos:=pos)(size:=size)(next:=next)(key:=key)(value:=value);
[exact M|exact Hp|lia|exact Limit| |exact T|exact K|exact V| |exact Low|exact Size|exact Below|exact(Sep b len Hb)|exact Run|exact Cell].
+ lia.
+ right;split;[exact Width|split;[exact Ready|]];lia.
Qed.
End Qz81b.

Module Qz81c.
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
Import Qzf Qzd Qzb Qz8a Qzb0 Qz1e Qza1 Qza2 Qz8e Qz3c6 Qz9b Qz2e9 Qz9c Qz96 Qz19b Qz3cf Qz7b2 Qzc0 Qz197 Qz9d Qz1a0.

Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qz1d0 Qz1dd Qz209 Qz7d2 Qz7d8 Qz7b0 Qz7d6 Qz7ca Qz7ad Qz15.

Import Qz7da Qz7d9 Qz7b1.
Import Qz1e3 Qz7db Qz7ee Qz7ef Qz7e9 Qz5bd Qz19f Qz1c0 Qz1b6 Qz1a0.
Import Qz7f0 Qz7f2 Qz7f1 Qza0.
Import Qz7f3 Qz51e Qz5da Qz432.
Import Qz5bf Qz5be Qz55b.
Import alignment.
Import Qz7f4 Qz7f5 Qz382.
Import Qz5c9.
Import Qz7f6 Qz525 Qz5c7.

Import Qz7fc Qz7fb.

Import Qz7fd Qz802.
Local Abbreviation union_body := (function_body guestFn_htab_union_into).
Local Abbreviation setter := (function_body guestFn_htab_set).
Import Qz803 Qz81b Qz819 Qz818 Qz80b.
Section ProtectedUnion.
Context {F:Type} (initial start:state 64 F) (src dst:word 64)(size stride lanes:N)
(owns:word 64 ->N ->Prop).
Definition owned_query key:=w2n key+size<=dimword 64 /\
forall a,query_words key size a ->exists b len,owns b len /\contained_word b len a.
Definition source_view (s:state 64 F) := forall t:state 64 F,memaddrs t=memaddrs s ->
(forall b len a,owns b len ->contained_word b len a ->memory t a=memory s a) ->
classified_rows t src owned_query.


Hypothesis M:mapped initial.
Hypothesis Reach:reached Qz15.entry_call initial union_body start.
Hypothesis Src:has_word start(strlit "src")src.
Hypothesis Dst:has_word start(strlit "dst")dst.
Hypothesis Base:sourceBase<=w2n dst.
Hypothesis Width:table_key_width size.
Hypothesis Str:stride=8*lanes.






End ProtectedUnion.
End Qz81c.

Module Qz81d.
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
Import Qzf Qzd Qzb Qz8a Qzb0 Qz1e Qza1 Qza2 Qz8e Qz3c6 Qz9b Qz2e9 Qz9c Qz96 Qz19b Qz3cf Qz7b2 Qzc0 Qz197 Qz9d Qz1a0.

Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qz1d0 Qz1dd Qz209 Qz7d2 Qz7d8 Qz7b0 Qz7d6 Qz7ca Qz7ad Qz15.

Import Qz7da Qz7d9 Qz7b1.
Import Qz1e3 Qz7db Qz7ee Qz7ef Qz7e9 Qz5bd Qz19f Qz1c0 Qz1b6 Qz1a0.
Import Qz7f0 Qz7f2 Qz7f1 Qza0.
Import Qz7f3 Qz51e Qz5da Qz432.
Import Qz5bf Qz5be Qz55b.
Import alignment.
Import Qz7f4 Qz7f5 Qz382.
Import Qz5c9.
Import Qz7f6 Qz525 Qz5c7.

Import Qz7fc Qz7fb.

Import Qz7fd Qz802.
Local Abbreviation union_body := (function_body guestFn_htab_union_into).
Local Abbreviation setter := (function_body guestFn_htab_set).
Import Qz803 Qz81b Qz819 Qz818.
Import Qz81c Qz12c Qz19a Qz1bd Qz80b.
Lemma row_query_segment (keys leaf:word 64) size stride lanes cap:
aligned 3 keys ->stride=8*lanes ->size<=stride ->w2n leaf<=cap ->
w2n keys+(cap+1)*stride<dimword 64 ->
let key:=(keys+leaf*n2w stride)%w in
w2n key+size<=dimword 64 /\
forall a,query_words key size a ->contained_word keys ((cap+1)*stride) a.
Proof.
intros A Step Width Index End key.
assert(I:w2n leaf*stride+stride<=(cap+1)*stride) by nia.
assert(E:w2n key=w2n keys+w2n leaf*stride).
{ unfold key;rewrite <-(n2w_w2n leaf) at 1;rewrite word_mul_n2w,frame_slot_offset by lia;reflexivity. }
apply aligned_iff in A;change(w2n keys mod 8=0) in A.
assert(R:((cap+1)*stride) mod 8=0) by(rewrite Step;replace ((cap+1)*(8*lanes)) with (((cap+1)*lanes)*8) by ring;apply N.mod_mul;discriminate).
split;[lia|]. intros a (j & J & ->);unfold contained_word;rewrite(query_cell_address key size j) by lia.
lia.
Qed.

Theorem routed_source_view {F} (s:state 64 F) src keys nodes ord size stride lanes cap pos next
(owns:word 64 -> N ->Prop):
ready_routed_table s src keys nodes ord size stride cap pos next ->
w2n next<=cap ->aligned 3 keys ->stride=8*lanes ->
owns src 88 ->owns keys ((cap+1)*stride) ->owns ord ((cap+1)*8) ->
source_view src size owns s.
Proof.
intros ((Lay & _) & root & live & tag & (Index & _) & Live) Next Al Step Header KeyArray OrdArray.
destruct Lay as((NR & ORoom & Fit) & Tab & Nodes & Pc & Small & _ & Str & Ks & _ & Count & Order).
destruct Index as(_ & _ & _ & _ & _ & _ & _ & _ & Rows).
change(w2n heap_limit) with 2952790016 in Fit.
intros t Dom Same.
assert(Slot:forall off v,off<=48 ->leaf_table_slot s src off v ->leaf_table_slot t src off v).
{ intros off v B [D V];split;[rewrite Dom;exact D|unfold gas_cell;rewrite(Same src 88 _ Header);[exact V|]].
unfold contained_word;rewrite frame_slot_offset by(change(dimword 64) with 18446744073709551616;lia);lia. }
exists pos;split;[apply Slot;[lia|exact Count]|]. intros i In;destruct(Rows i In) as(leaf & Read & Valid).
specialize(Live leaf Valid);exists keys,(n2w stride),ord,leaf.
split;[apply Slot;[lia|exact Ks]|split;[apply Slot;[lia|exact Str]|split;[apply Slot;[lia|exact Order]|split]]].
- rewrite(Same ord ((cap+1)*8) _ OrdArray);[exact Read|].
unfold contained_word,order_slot;rewrite <-(n2w_w2n i) at 1 2;rewrite !word_mul_n2w,!frame_slot_offset by
(change(dimword 64) with 18446744073709551616;lia);lia.
- destruct(row_query_segment keys leaf size stride lanes cap Al Step Small ltac:(lia)
ltac:(change(dimword 64) with 18446744073709551616;lia)) as(End & Words).
split;[exact End|intros a H;exists keys,((cap+1)*stride);auto].
Qed.
End Qz81d.

Module Qz81e.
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
Import Qzf Qzd Qzb Qz8a Qzb0 Qz1e Qza1 Qza2 Qz8e Qz3c6 Qz9b Qz2e9 Qz9c Qz96 Qz19b Qz3cf Qz7b2 Qzc0 Qz197 Qz9d Qz1a0.

Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qz1d0 Qz1dd Qz209 Qz7d2 Qz7d8 Qz7b0 Qz7d6 Qz7ca Qz7ad Qz15.

Import Qz7da Qz7d9 Qz7b1.
Import Qz1e3 Qz7db Qz7ee Qz7ef Qz7e9 Qz5bd Qz19f Qz1c0 Qz1b6 Qz1a0.
Import Qz7f0 Qz7f2 Qz7f1 Qza0.
Import Qz7f3 Qz51e Qz5da Qz432.
Import Qz5bf Qz5be Qz55b.
Import alignment.
Import Qz7f4 Qz7f5 Qz382.
Import Qz5c9.
Import Qz7f6 Qz525 Qz5c7.

Import Qz7fc Qz7fb.

Import Qz7fd Qz802.
Local Abbreviation union_body := (function_body guestFn_htab_union_into).
Local Abbreviation setter := (function_body guestFn_htab_set).
Import Qz803 Qz81b Qz819 Qz818.
Import Qz81c Qz19a Qz1bd Qz80b.
Import Qz81d Qz195 Qz531 Qz198 Qz537 Qz570 Qz595 Qz559 Qz545 Qz591 Qz52e Qz12c.
Definition table_segment tab ks ns ord cap stride (b:word 64) len:=
(b=tab /\len=88) \/ (b=ks /\len=(cap+1)*stride) \/ (b=ns /\len=(cap+1)*32) \/(b=ord /\len=(cap+1)*8).
Theorem frame_routed_table {F}(s t:state 64 F) tab ks ns ord size stride lanes cap pos next:
ready_routed_table s tab ks ns ord size stride cap pos next ->w2n next<=cap ->
aligned 3 ks ->stride=8*lanes ->table_key_width size ->
memaddrs t=memaddrs s ->be t=be s ->
(forall b len a,table_segment tab ks ns ord cap stride b len ->contained_word b len a ->memory t a=memory s a) ->
ready_routed_table t tab ks ns ord size stride cap pos next.
Proof.
intros((Layout & Head) & root & live & tag & (Idx & Part & Prefix) & Bound) Nx Al Step Width Dom Endian Same.
pose proof Layout as((Floor & NR & OR) & KF & KN & Pc & Small & Len & Str & Ks & Ns & Count & Ord).
assert(Slot:forall off v,off<=80 ->leaf_table_slot s tab off v ->leaf_table_slot t tab off v).
{ intros off v O [D V];split;[rewrite Dom;exact D|unfold gas_cell;rewrite(Same tab 88 _ (or_introl(conj eq_refl eq_refl)));[exact V|]].
unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt ns);lia);lia. }
assert(Node:forall i off,live i ->off<32 ->memory t(node_field_word ns i(n2w off))=memory s(node_field_word ns i(n2w off))).
{ intros i off Live O;pose proof(Bound i Live) as Valid;apply(Same ns ((cap+1)*32));[right;right;left;auto|].
assert(Of:w2n(n2w off:word 64)=off) by(rewrite w2n_n2w,N.mod_small;[reflexivity|change(off<18446744073709551616);lia]).
unfold contained_word;rewrite(bounded_node_field ns i (n2w off) cap ltac:(pose proof(w2n_lt ord);lia) ltac:(lia) ltac:(lia)),Of;lia. }
split.
- split.
+ pose proof(proj1 Layout) as Range;unfold insertion_table_layout;repeat first[assumption|solve[eapply Slot;[lia|assumption]]|split;[apply Slot;[lia|assumption]|]|split;[assumption|]].
+ intros off v Cases;apply Slot;[destruct Cases as [[= -> ->]|[[= -> ->]|[[= -> ->]|[= -> ->]]]];lia|apply Head;exact Cases].
- exists root,live,tag;split;[|exact Bound].
pose proof Idx as(_ & _ & _ & _ & _ & _ & Root & Tree & Rows).
split.
+ split;[exact(proj1 Layout)|split;[exact Pc|]].
repeat first[split;[apply Slot;[lia|assumption]|]|split;[apply(rollback_tree_transfer s t ns ns root _ cap live tag Tree);
intros i off Alive O;split;[apply Node;assumption|rewrite Dom;auto]|]].
intros j In;destruct(Rows j In) as(i & Read & Alive);exists i;split;[|exact Alive].
rewrite(Same ord ((cap+1)*8));[exact Read|right;right;right;auto|].
unfold contained_word;rewrite(order_slot_unsigned ord j cap OR ltac:(lia));lia.
+ set(bits:=n2w(size*8):word 64) in *.
assert(Tree0:ordered_nodes s ns bits live tag) by(unfold bits;rewrite <-word_mul_n2w;exact(proj1 Tree)).
apply(transport_key_invariants s t ns ns bits live tag Tree0 (fun i=>Qz591.slot_address ks i stride)(fun i=>Qz591.slot_address ks i stride));[| |exact Part|exact Prefix].
* intros i side Alive _;unfold node_word;destruct side;rewrite Node by (assumption||lia);reflexivity.
* intros i q Alive Tag Cut;pose proof(Bound i Alive) as Valid.
assert(Fit:w2n ks+(cap+1)*stride<dimword 64) by(pose proof(w2n_lt ns);lia).
destruct(row_query_segment ks i size stride lanes cap Al Step Small ltac:(lia) Fit) as(_ & Cells).
assert(A:Qz591.slot_address ks i stride=(ks+i*n2w stride)%w).
{ unfold Qz591.slot_address,byte_offset;rewrite <-(n2w_w2n i) at 2;rewrite word_mul_n2w;reflexivity. }
assert(J:w2n q/8<size).
{ unfold bits in Cut;rewrite w2n_n2w in Cut;apply N.Div0.div_lt_upper_bound;pose proof(N.mod_le (size*8)(dimword 64) ltac:(discriminate));lia. }
unfold key_bit,loaded_byte,mem_load_byte;rewrite Dom,Endian,A.
rewrite(Same ks ((cap+1)*stride));[reflexivity|right;left;auto|apply Cells;exists(w2n q/8);auto].
Qed.
End Qz81e.

Module Qz81f.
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
Import Qzf Qzd Qzb Qz8a Qzb0 Qz1e Qza1 Qza2 Qz8e Qz3c6 Qz9b Qz2e9 Qz9c Qz96 Qz19b Qz3cf Qz7b2 Qzc0 Qz197 Qz9d Qz1a0.

Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qz1d0 Qz1dd Qz209 Qz7d2 Qz7d8 Qz7b0 Qz7d6 Qz7ca Qz7ad Qz15.

Import Qz7da Qz7d9 Qz7b1.
Import Qz1e3 Qz7db Qz7ee Qz7ef Qz7e9 Qz5bd Qz19f Qz1c0 Qz1b6 Qz1a0.
Import Qz7f0 Qz7f2 Qz7f1 Qza0.
Import Qz7f3 Qz51e Qz5da Qz432.
Import Qz5bf Qz5be Qz55b.
Import alignment.
Import Qz7f4 Qz7f5 Qz382.
Import Qz5c9.
Import Qz7f6 Qz525 Qz5c7.

Import Qz7fc Qz7fb.

Import Qz7fd Qz802.
Local Abbreviation union_body := (function_body guestFn_htab_union_into).
Local Abbreviation setter := (function_body guestFn_htab_set).
Import Qz803 Qz81b Qz819 Qz818 Qz80b.
Import Qz1bf.
Definition empty_owned_table {F}(s:state 64 F) (heap tab:word 64) size stride (owns:word 64 ->N ->Prop):=
exists ks ns ord half,let cap:=2*half in
insertion_table_layout s tab ks ns ord (n2w 0) size stride cap /\
node_header s tab (n2w 0)(n2w 1)cap stride /\root_known_empty s tab /\1<=half /\
aligned 3 ks /\aligned 3 ns /\aligned 3 ord /\w2n ord+(cap+1)*8<=w2n heap /\
separated_segments owns tab stride ks ns ord cap.

Theorem first_owned_table_insert {F}(s t:state 64 F) tab heap size stride owns key value ret:
empty_owned_table s heap tab size stride owns ->
(forall b len,owns b len ->88<=w2n b /\24<=len /\w2n b+len<=w2n heap) ->
heap_ptr_at s heap ->w2n heap<=w2n heap_limit ->mapped s ->
has_word s(strlit "t")tab ->has_word s(strlit "key")key ->has_word s(strlit "value")value ->
evaluate(setter,s)=(Some(panSem.Return ret),t) ->
heap_ptr_at t heap /\owned_heap_table t heap tab size stride (separated_segments owns tab stride) /\
forall b len a,owns b len ->contained_word b len a ->memory t a=memory s a.
Proof.
intros(ks & ns & ord & half & Lay & Head & Empty & Min & Ak & An & Ao & End & Sep)
Bounds Hp Limit M T K V Run.
set(cap:=2*half) in *.
destruct(empty_table_set_ready s t tab (n2w 1) size stride ks ns ord (n2w 0) cap (Word value) ret M T V
Empty Head ltac:(change(1<=cap);unfold cap;lia) ltac:(change(0<cap);unfold cap;lia) Lay Run) as(G & Ready).
split;[unfold heap_ptr_at;rewrite G;exact Hp|split].
- exists ks,ns,ord,half,(n2w 1),(n2w 2);split;[exact Sep|split].
+ apply singleton_ready_routed;[lia|exact Ready].
+ repeat split;try assumption;change(2<=2*half);lia.
- intros b len a O Own;destruct(Bounds _ _ O) as(Low & Size & Fits).
pose proof Lay as((Floor & NR & ORoom) & _).
eapply setter_segment_frame with(tab:=tab)(heap:=heap)(pos:=n2w 0)(next:=n2w 1)(size:=size)
(keys:=ks)(nodes:=ns)(ord:=ord)(cap:=cap)(stride:=stride)(key:=key)(value:=value);
[exact M|exact Hp|lia|exact Limit|unfold cap;lia|exact T|exact K|exact V| |exact Low|exact Size|exact Fits|exact(Sep b len O)|exact Run|exact Own].
left;split;[exact Empty|split;[exact Head|split;[change(1<=cap);unfold cap;lia|split;[change(0<cap);unfold cap;lia|exact Lay]]]].
Qed.
End Qz81f.

Module Qz820.
Import Base Classical.
Import words.
Import lemmas.
Import panLang.
Import panSem.
Import SourceSemantics.
Import Qz96 Qz79 Qz1c.

Import finite_map.
Import string.
Import mlstring.
Import asm.

Import panProps.
Import Ast.
Import Qzd Qzb Qzf Qzb0 Qz6f Qzeb Qz19e Qz1b5 Qz1ae Qz1e Qzfc Qz175 Qz191 Qz12c Qzc4.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz1a0 Qz19b Qz9b Qz9c Qz9d Qz99 Qzc7 Qz8a Qz19d Qz199 Qzb4 Qz197 Qz22 Qz136 Qz1b8 Qzfe Qzd5.
Import Qz19c Qzd6 Qz1b6 Qz1b9.
Import Qz1ba.
Import Qz1bb Qz1b7.
Import Qz1bc Qz195 Qz19a.
Import Qz1bd.
Import Qz1be Qz1bf.
Import Qz1c0 Qz511 Qz512.
Import Qz11 Qz1f.
Import Qz513 Qz198 Qz516.
Import Qz514 Qz515.
Lemma stored_scalar {F} (s t:state 64 F) a e addr w :
eval s a=Some (ValWord addr) -> eval s e=Some (Val w) ->
evaluate(panLang.Store a e,s)=(None,t) ->
memaddrs s addr /\ memory t addr=w /\
(forall x,x<>addr -> memory t x=memory s x).
Proof.
intros A W E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite A,W in E.
cbn [ValWord flatten mem_stores] in E;unfold mem_store in E.
destruct (classical_dec (pred_set.IN addr (memaddrs s))) as [inside|];[|discriminate E].
injection E as <-. split;[exact inside|]. cbn [memory set_memory].
split;[rewrite combin.APPLY_UPDATE_THM;destruct (decide _);congruence|].
intros x X;rewrite combin.APPLY_UPDATE_THM;destruct (decide _);congruence.
Qed.
Lemma marked_value_survives {F} (s t:state 64 F) tab nodes idx bytes pos order cap ret value:
array_ranges tab nodes order cap ->w2n idx<=cap ->w2n pos<=cap ->
has_word s(strlit "t")tab ->has_word s(strlit "nodes")nodes ->has_word s(strlit "n")idx ->
has_word s(strlit "klen")bytes ->has_word s(strlit "pos")pos ->leaf_table_slot s tab 48 order ->
memory s(node_field_word nodes idx(n2w 8))=value -> evaluate(leaf_mark_code,s)=(Some(panSem.Return ret),t) ->
memory t(node_field_word nodes idx(n2w 8))=value.
Proof.
intros R Ix P T B I K LP [D O] Pos Run.
destruct(leaf_allocation_separation _ _ _ _ _ _ R Ix P) as (A & B' & C & E & _).
pose proof(leaf_mark_footprint s t tab nodes idx bytes pos order ret T B I K LP D O A B' C E Run) as Mem.
rewrite Mem;[exact Pos|apply node_offsets_diff;[reflexivity|reflexivity|discriminate]| |].
- destruct R as (Low & NR & OR);change(w2n heap_limit) with 2952790016 in OR.
intro Eq;apply(f_equal w2n) in Eq;rewrite (bounded_node_field nodes idx (n2w 8) cap ltac:(change(dimword 64) with 18446744073709551616;lia) Ix ltac:(reflexivity)) in Eq.
unfold order_slot,word_add,word_mul in Eq;rewrite !w2n_n2w in Eq;change(w2n(n2w 8:word 64)) with 8 in Eq;change(dimword 64) with 18446744073709551616 in *;repeat rewrite N.mod_small in Eq by lia;lia.
- intro Eq;apply (count_outside_nodes tab nodes cap idx (n2w 8));[destruct R as (Lo & NR & OR);unfold nodes_separate;pose proof(w2n_lt order);split;[lia|split;[lia|auto]]|exact Ix|reflexivity|symmetry;exact Eq].
Qed.

Theorem leaf_copy_value {F} (s t:state 64 F) tab nodes idx bytes value pos order cap ret:
array_ranges tab nodes order cap -> w2n idx<=cap -> w2n pos<=cap ->
has_word s (strlit "t") tab -> has_word s (strlit "n") idx -> has_word s (strlit "klen") bytes ->
FLOOKUP (locals s) (strlit "value")=Some(Val value) ->
leaf_table_slot s tab 40 nodes -> leaf_table_slot s tab 24 pos -> leaf_table_slot s tab 48 order ->
evaluate(leaf_after_copy,s)=(Some(panSem.Return ret),t) ->
memory t(node_field_word nodes idx(n2w 8))=value.
Proof.
intros Layout Ix Bound T I K V (Dn & Mn) Count Ord Run.
destruct (returned_decl _ _ _ _ _ _ _ Run) as (v & last & Read & Body & ->).
change (eval s (table_arg 40)=Some v) in Read;rewrite (header_read_at _ _ _ _ T Dn Mn) in Read;injection Read as <-.
set (one:=set_var (strlit "nodes") (ValWord nodes) s) in *.
assert (B:has_word one (strlit "nodes") nodes) by apply bind_same.
assert (I1:has_word one (strlit "n") idx) by (apply bind_other;[discriminate|exact I]).
destruct (return_after_store _ _ _ _ _ _ Body) as (u & S0 & Tail).
pose proof (leaf_node_header_store one u tab nodes order idx cap (n2w 0) (panLang.Const(n2w 0)) _ Layout Ix ltac:(reflexivity) B I1 eq_refl S0) as F0.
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
assert(Value:memory z(node_field_word nodes idx(n2w 8))=value).
{ exact(proj1(proj2(stored_scalar u z _ (Var Local(strlit "value")) _ _ (node_field_eval u _ _ _ (n2w 8) Bu Iu) Vu S8))). }
destruct(stored_word pre endst _ (Var Local(strlit "pos")) _ _ (node_field_eval pre _ _ _ (n2w 16) Bp Ip) P S16) as(_ & _ & Other).
change(memory fin(node_field_word nodes idx(n2w 8))=value).
eapply(marked_value_survives endst fin tab nodes idx bytes pos order cap ret value Layout Ix Bound);try exact Mark;try exact OrdE.
all:try (unfold has_word;rewrite Le;first [exact Bp|exact Ip|exact P|apply bind_other;[discriminate|first [exact Tz|unfold has_word;rewrite Lz,Lu;apply bind_other;[discriminate|exact K]]]]).
rewrite Other;[exact Value|apply node_offsets_diff;[reflexivity|reflexivity|discriminate]].
Qed.
Theorem constructed_leaf_value {F} (s t:state 64 F) tab idx size stride keys nodes order pos cap value ret:
code s=guest_table -> has_word s (strlit "t") tab -> has_word s (strlit "n") idx ->
FLOOKUP (locals s) (strlit "value")=Some(Val value) ->
leaf_array_layout s tab idx size stride keys nodes order pos cap ->
evaluate(leaf_after_node,s)=(Some(panSem.Return ret),t) ->
memory t(node_field_word nodes idx(n2w 8))=value.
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
exact (leaf_copy_value u fin tab nodes idx (n2w size) value pos order cap ret Ranges Ix Bound
ltac:(unfold has_word;rewrite Lu;exact T2) ltac:(unfold has_word;rewrite Lu;exact I2) ltac:(unfold has_word;rewrite Lu;exact K2) Vu
(Slots 40 _ ltac:(lia) Nodes) (Slots 24 _ ltac:(lia) Count) (Slots 48 _ ltac:(lia) Ord) Stores).
Qed.
End Qz820.

Module Qz821.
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
Import Qz1a0 Qz19b Qz96 Qz9b Qz9c Qz9d Qz99 Qzc7 Qz8a Qz19d Qz199 Qzb4 Qz197 Qz22 Qz136 Qz1b8 Qzfe Qzd5.
Import Qz19c Qzd6 Qz1b6 Qz1b9.
Import Qz1ba.
Import Qz1bb Qz1b7.
Import Qz1bc Qz195 Qz19a.
Import Qz1bd.
Import Qz1be Qz1bf.
Import Qz1c0 Qz511 Qz512.
Import Qz11 Qz1f.
Import Qz513.
Import Qz517 Qz51f Qz198.

Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qz518.
Import Qz519 Qz523 Qz515.

Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qz510.
Import Qz1ad Qz19f Qz192 Qza0.
Import Qz524.

Import Qz820 Qz525.
Theorem in_capacity_leaf_value {F} (s t:state 64 F) tab next size stride keys nodes order pos cap value ret :
mapped s -> has_word s (strlit "t") tab -> FLOOKUP(locals s)(strlit "value")=Some(Val value) ->
node_header s tab (n2w 0) next cap stride -> w2n next<=cap -> w2n pos<cap ->
insertion_table_layout s tab keys nodes order pos size stride cap ->
evaluate(function_body guestFn_htab_new_leaf,s)=(Some(panSem.Return ret),t) ->
memory t(node_field_word nodes next(n2w 8))=value.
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
pose proof(constructed_leaf_value pre fin tab next size stride keys nodes order pos cap value ret Cp Tp (bind_same _ _ _) Vp Ready Tail) as Result.
exact Result.
Qed.

Lemma first_insert_value {F} (s t:state 64 F) tab idx size stride keys nodes order pos cap value ret:
mapped s -> has_word s (strlit "t") tab -> FLOOKUP(locals s)(strlit "value")=Some(Val value) ->
node_header s tab (n2w 0) idx cap stride -> w2n idx<=cap -> w2n pos<cap ->
insertion_table_layout s tab keys nodes order pos size stride cap ->
evaluate(first_insert_arm,s)=(Some(panSem.Return ret),t) -> memory t(node_field_word nodes idx(n2w 8))=value.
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
pose proof(in_capacity_leaf_value entry z tab idx size stride keys nodes order pos cap value val M eq_refl eq_refl Head Ix Bound Layout Call) as Cell.
subst val;lazymatch type of Tail with evaluate(_,?st)=_=>set(pre:=st) in * end.
destruct(return_after_store _ _ _ _ _ _ Tail) as(fin & Store & End).
pose proof(return_zero_state _ _ _ End) as EndState.
assert(Tp:has_word pre(strlit "t")tab) by(apply bind_other;[discriminate|exact T]).
assert(Lp:has_word pre(strlit "nl")idx) by apply bind_same.
destruct(stored_word pre fin _ (Var Local(strlit "nl")) _ _ (increment_eval pre _ _ (n2w 56) Tp) Lp Store) as(_ & _ & Other).
change(memory u(node_field_word nodes idx(n2w 8))=value);rewrite EndState;change(memory fin(node_field_word nodes idx(n2w 8))=value).
rewrite Other;[exact Cell|].
destruct Layout as((Low & NR & OR) & _);intro Eq;apply(f_equal w2n) in Eq.
rewrite(bounded_node_field nodes idx(n2w 8)cap ltac:(pose proof(w2n_lt order);lia) Ix ltac:(reflexivity)),frame_slot_offset in Eq by(pose proof(w2n_lt order);lia).
change(w2n(n2w 8:word 64)) with 8 in Eq;lia.
Qed.

Theorem empty_table_set_value {F} (s t:state 64 F) tab idx size stride keys nodes order pos cap value ret:
mapped s -> has_word s (strlit "t") tab -> FLOOKUP(locals s)(strlit "value")=Some(Val value) ->
root_known_empty s tab -> node_header s tab (n2w 0) idx cap stride -> w2n idx<=cap -> w2n pos<cap ->
insertion_table_layout s tab keys nodes order pos size stride cap ->
evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) -> memory t(node_field_word nodes idx(n2w 8))=value.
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
exact(first_insert_value st0 fin tab idx size stride keys nodes order pos cap value ret
(mapped_preserved _ entry _ _ Call M) T0 V0 Head0 Ix Bound Layout0 R).
Qed.
End Qz821.

Module Qz822.
Import Base.
Import words.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Qza0 Qz163 Qza1 Qza2 Qz1d0 Qzd Qzf.
Open Scope N_scope.
Import Qz1dd.
Import Qz7f7.
Import Ast.
Import Qz7f8 Qz248.
Import string.
Import Qz7f9 Qz7fb Qz7b2.
Import Qz7f2 Qz30f Qz310 Qz7fa Qzb.
Import Qz7fe Qz351 Qz34e Qz15.
Import Qza0.
Definition local_destination (dst:option varname):option(varkind*varname):=
match dst with Some n=>Some(Local,n)|None=>None end.
Definition restored_bindings {F}(s:state 64 F)(dst:option varname)(ret:panSem.v 64):=
match dst with Some n=>locals s |+ (n,ret)|None=>locals s end.
Lemma returning_local_call {F}(s t:state 64 F) dst f args:
evaluate(Call(Some(local_destination dst,None)) f args,s)=(None,t) ->
exists body ls sh ret u,Qz1d0.entry_call s f args body ls sh /\
evaluate(body,set_locals ls(dec_clock s))=(Some(panSem.Return ret),u) /\
state_frame t=state_frame u /\locals t=restored_bindings s dst ret.
Proof.
intro E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E.
destruct(extra.OPT_MMAP _ args) as[vs|] eqn:A;[|discriminate E].
destruct(lookup_code _ _ _) as[[p [ls sh]]|] eqn:L;[|discriminate E].
destruct(clock s=?0) eqn:Cl;[discriminate E|apply N.eqb_neq in Cl];rewrite fix_clock_evaluate in E.
destruct(evaluate(p,_)) as[[r|] u] eqn:B;[destruct r|];try discriminate E.
destruct(negb _) in E;[discriminate E|].
exists p,ls,sh,v,u;split;[exists vs;auto|split;[exact B|]].
destruct dst;cbn [local_destination] in E.
- destruct(is_valid_value _ _ _ _) in E;[injection E as <-;split;reflexivity|discriminate E].
- injection E as <-;split;reflexivity.
Qed.
End Qz822.

Module Qz823.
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
Import Qzf Qzd Qzb Qz8a Qzb0 Qz1e Qza1 Qza2 Qz8e Qz3c6 Qz9b Qz2e9 Qz9c Qz96 Qz19b Qz3cf Qz7b2 Qzc0 Qz197 Qz9d Qz1a0.

Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qz1d0 Qz1dd Qz209 Qz7d2 Qz7d8 Qz7b0 Qz7d6 Qz7ca Qz7ad Qz15.

Import Qz7da Qz7d9 Qz7b1.
Import Qz1e3 Qz7db Qz7ee Qz7ef Qz7e9 Qz5bd Qz19f Qz1c0 Qz1b6 Qz1a0.
Import Qz7f0 Qz7f2 Qz7f1 Qza0.
Import Qz7f3 Qz51e Qz5da Qz432.
Import Qz5bf Qz5be Qz55b.
Import alignment.
Import Qz7f4 Qz7f5 Qz382.
Import Qz5c9.
Import Qz7f6 Qz525 Qz5c7.

Import Qz7fc Qz7fb.

Import Qz7fd Qz802.
Import Qz12c Qz1bd.

Import Qz822 Qz7f2 Qz22.
Local Abbreviation new_body := (function_body guestFn_htab_new).
Local Abbreviation setter := (function_body guestFn_htab_set).
Definition bind_inner:prog 64:=Call(Some(Some(Local,strlit "binner"),None))(strlit "htab_new")
[panLang.Const(n2w 32);panLang.Const(n2w 8)].
Definition publish_inner:prog 64:=Call(Some(None,None))(strlit "htab_set")
[Var Local(strlit "bouter");RField 1(Var Local(strlit "s"));Var Local(strlit "binner")].
Definition fresh_publication:=Seq bind_inner publish_inner.
End Qz823.

Module Qz824.
Import Base.
Import words.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Qza0 Qz163 Qza1 Qza2 Qz1d0 Qzd Qzf.
Open Scope N_scope.
Import Qz1dd.
Import Qz7f7.
Import Ast.
Import Qz7f8 Qz248.
Import string.
Import Qz7f9 Qz7fb Qz7b2.
Import Qz7f2 Qz30f Qz310 Qz7fa Qzb.
Import Qz7fe Qz351 Qz34e Qz15.
Import asm.
Import Qz823 Qz7ff.
Local Abbreviation merge_body:=(function_body guestFn_merge_tx_into_block).
Definition inner_union_call:prog 64:=panLang.Call(Some(None,None))(strlit "htab_union_into")
[Var Local(strlit "binner");RField 2(Var Local(strlit "s"))].
Definition select_inner:exp 64:=Cmp Equal (RField 0(Var Local(strlit "m")))(panLang.Const(n2w 0)).
Definition existing_inner:prog 64:=panLang.Assign Local(strlit "binner")(RField 1(Var Local(strlit "m"))).
Definition select_and_union:=panLang.Seq (If select_inner fresh_publication existing_inner) inner_union_call.




Local Opaque guest_table evaluate.
End Qz824.

Module Qz825.
Import Base.
Import words.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Qza0 Qz163 Qza1 Qza2 Qz1d0 Qzd Qzf.
Open Scope N_scope.
Import Qz1dd.
Import Qz7f7.
Import Ast.
Import Qz7f8 Qz248.
Import string.
Import Qz7f9 Qz7fb Qz7b2.
Import Qz7f2 Qz30f Qz310 Qz7fa Qzb.
Import Qz7fe Qz351 Qz34e Qz15.
Import asm.
Import Qz823 Qz7ff.
Import Qz824 Qz800 Qza0.
Local Abbreviation merge_body:=(function_body guestFn_merge_tx_into_block).
Local Abbreviation get_body:=(function_body guestFn_htab_get).










Example get_decl:FLOOKUP guest_table(strlit "htab_get")=
Some([(strlit "t",One);(strlit "key",One)],(get_body,Comb[One;One])).
Proof. vm_compute;reflexivity. Qed.
Local Opaque guest_table evaluate.
End Qz825.

Module Qz826.
Import Base.
Import words.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Qza0 Qz163 Qza1 Qza2 Qz1d0 Qzd Qzf.
Open Scope N_scope.
Import Qz1dd.
Import Qz7f7.
Fixpoint local_returns(p:prog 64):option(list(exp 64)):=
match p with
|Skip=>Some []
|panLang.Return e=>Some[e]
|Seq a b|If _ a b=>match local_returns a,local_returns b with Some xs,Some ys=>Some(xs++ys)%list|_,_=>None end
|Dec _ _ _ p|DecCall _ _ _ _ p=>local_returns p
|_=>None end.
Local Opaque evaluate.
Theorem reached_return_expression {F} p xs:local_returns p=Some xs ->
forall (root:prog 64)(start s t:state 64 F) ret,reached root start p s ->
evaluate(p,s)=(Some(panSem.Return ret),t) ->
exists expr st,List.In expr xs /\ reached root start (panLang.Return expr) st /\eval st expr=Some ret.
Proof.
revert xs;induction p;intros xs Check;cbn [local_returns] in Check;try discriminate Check;
intros root start st0 t ret At Run;rewrite evaluate_eqn in Run;cbn [evaluate_body] in Run;rewrite ?fix_clock_evaluate in Run.
- discriminate Run.
- destruct(eval st0 e) as[val|] eqn:E;[|discriminate Run];destruct(bool_decide _) eqn:Sh;[apply bool_decide_spec in Sh|discriminate Run].
destruct(evaluate(p,_)) as[o u] eqn:Body;injection Run as -> _.
eapply IHp;[exact Check|eapply reached_child;[exact At|eapply dec_run;eassumption]|exact Body].
- destruct(local_returns p1) as[lefts|];[|discriminate Check];destruct(local_returns p2) as[rights|];[injection Check as <-|discriminate Check].
destruct(evaluate(p1,st0)) as[[r|] u] eqn:First.
+ injection Run as -> <-. destruct(IHp1 _ eq_refl _ _ _ _ _ (reached_child _ _ _ _ _ _ At(seq_left_run _ _ _)) First) as(x & st & In & R & E).
exists x,st;split;[apply in_or_app;left;exact In|auto].
+ destruct(IHp2 _ eq_refl _ _ _ _ _ (reached_child _ _ _ _ _ _ At(seq_right_run _ _ _ _ First)) Run) as(x & st & In & R & E).
exists x,st;split;[apply in_or_app;right;exact In|auto].
- destruct(local_returns p1) as[lefts|];[|discriminate Check];destruct(local_returns p2) as[rights|];[injection Check as <-|discriminate Check].
destruct(eval st0 e) as[[[w]| | ]|] eqn:G;try discriminate Run.
pose proof(reached_child _ _ _ _ _ _ At(branch_run _ p1 p2 _ _ G)) as Branch.
destruct(negb _) eqn:Z in Run,Branch.
+ destruct(IHp1 _ eq_refl _ _ _ _ _ Branch Run) as(x & st & In & R & E);exists x,st;split;[apply in_or_app;left;exact In|auto].
+ destruct(IHp2 _ eq_refl _ _ _ _ _ Branch Run) as(x & st & In & R & E);exists x,st;split;[apply in_or_app;right;exact In|auto].
- destruct(extra.OPT_MMAP _ _) as[vs|] eqn:A;[|discriminate Run].
destruct(lookup_code _ _ _) as[[b [ls rt]]|] eqn:L;[|discriminate Run].
destruct(clock st0=?0) eqn:Cl;[discriminate Run|apply N.eqb_neq in Cl];rewrite fix_clock_evaluate in Run.
destruct(evaluate(b,_)) as[[r|] u] eqn:B;[destruct r|];try discriminate Run.
destruct(_ && _)%bool eqn:Sh;[|discriminate Run];apply andb_true_iff in Sh as[S T];apply bool_decide_spec in S,T.
destruct(evaluate(p,_)) as[o z] eqn:Body;injection Run as -> _.
eapply IHp;[exact Check|eapply reached_child;[exact At|eapply continuation_run;[exists vs;auto|exact B|exact S|exact T]]|exact Body].
repeat split;assumption.
- injection Check as <-;destruct(eval st0 e) eqn:E;[|discriminate Run];destruct(_<=?_) in Run;[injection Run as -> _|discriminate Run].
exists e,st0;split;[now left|auto].
Qed.
End Qz826.

Module Qz827.
Import Base.
Import words.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Qza0 Qz163 Qza1 Qza2 Qz1d0 Qzd Qzf.
Open Scope N_scope.
Import Qz1dd.
Import Qz7f7.
Import Ast.
Import Qz7f8 Qz248.
Import string.
Import Qz7f9 Qz7fb Qz7b2.
Import Qz7f2 Qz30f Qz310 Qz7fa Qzb.
Import Qz7fe Qz351 Qz34e Qz15.
Import asm.
Import Qz823 Qz7ff.
Import Qz824 Qz800 Qza0.
Import Qz825 Qz826 Qz191 Qza1.
Local Abbreviation get_body:=(function_body guestFn_htab_get).
Local Abbreviation merge_body:=(function_body guestFn_merge_tx_into_block).
Definition lookup_missing:exp 64:=panLang.RStruct[panLang.Const(n2w 0);panLang.Const(n2w 0)].
Definition lookup_value_address:exp 64:=Op Add[table_arg 40;Panop Mul[Var Local(strlit "leaf");panLang.Const(n2w 32)];panLang.Const(n2w 8)].
Definition lookup_found:exp 64:=panLang.RStruct[panLang.Const(n2w 1);panLang.Load One lookup_value_address].
Example lookup_returns:local_returns get_body=Some[lookup_missing;lookup_missing;lookup_found].
Proof. reflexivity. Qed.
Lemma checked_lookup_return_value {F} p (s t:state 64 F) ret:
local_returns p=Some[lookup_missing;lookup_missing;lookup_found] ->
evaluate(p,s)=(Some(panSem.Return ret),t) ->
ret=panSem.RStruct[ValWord(n2w 0);ValWord(n2w 0)] \/
exists st val,reached p s (panLang.Return lookup_found)st /\
eval st(panLang.Load One lookup_value_address)=Some val /\ret=panSem.RStruct[ValWord(n2w 1);val].
Proof.
intros Returns Run;destruct(reached_return_expression _ _ Returns p s s t ret (reached_root _ _) Run)
as(e & st & [<-|[<-|[<-|[]]]] & At & Read);try solve[left;injection Read as <-;reflexivity].
right;change(eval st(panLang.RStruct[panLang.Const(n2w 1);panLang.Load One lookup_value_address])=Some ret) in Read.
remember(panLang.Load One lookup_value_address) as expr in Read;cbn [eval extra.OPT_MMAP] in Read.
destruct(eval st expr) as[v|] eqn:Val in Read;[|discriminate Read];subst expr.
injection Read as <-;exists st,v;auto.
Qed.
Lemma lookup_return_value {F}(s t:state 64 F) ret:
evaluate(get_body,s)=(Some(panSem.Return ret),t) ->
ret=panSem.RStruct[ValWord(n2w 0);ValWord(n2w 0)] \/
exists st val,reached get_body s (panLang.Return lookup_found)st /\
eval st(panLang.Load One lookup_value_address)=Some val /\ret=panSem.RStruct[ValWord(n2w 1);val].
Proof. exact(checked_lookup_return_value get_body s t ret lookup_returns). Qed.
End Qz827.

Module Qz828.
Import Base.
Import words.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Qza0 Qz163 Qza1 Qza2 Qz1d0 Qzd Qzf.
Open Scope N_scope.
Import Qz1dd.
Import Qz7f7.
Import Ast.
Import Qz7f8 Qz248.
Import string.
Import Qz7f9 Qz7fb Qz7b2.
Import Qz7f2 Qz30f Qz310 Qz7fa Qzb.
Import Qz7fe Qz351 Qz34e Qz15.
Import asm.
Import Qz823 Qz7ff.
Import Qz824 Qz800 Qza0.
Import Qz825 Qz826 Qz191 Qza1.
Import Qz827 Qz7f9 Qz7f8 Qz7fa Qz192 Qz7b2 Qz7a8.
Local Abbreviation get_body:=(function_body guestFn_htab_get).
Definition after_find:=match get_body with DecCall _ _ _ _ b=>b|_=>panLang.Skip end.
Definition eq_reader(f:mlstring):=bool_decide(f=strlit "memeq").
Definition hit_pair(p:prog 64):=match p with panLang.Return(panLang.RStruct[panLang.Const one;panLang.Load One _])=>bool_decide(one=n2w 1)|_=>false end.
Example hit_frame_checks:forallb(excluded_entry hit_pair eq_reader)(functions guestAst)=true /\
local_path_check(strlit "t")eq_reader after_find=true /\local_path_check(strlit "leaf")eq_reader after_find=true /\
checked_frame_control(fun _=>false)eq_reader after_find=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma hit_frame {F}(start st:state 64 F):code start=guest_table ->reached after_find start(panLang.Return lookup_found)st ->
FLOOKUP(locals st)(strlit "t")=FLOOKUP(locals start)(strlit "t") /\
FLOOKUP(locals st)(strlit "leaf")=FLOOKUP(locals start)(strlit "leaf") /\state_frame st=state_frame start.
Proof.
intros Code At;destruct hit_frame_checks as(Closed & T & Leaf & Frame).
split;[exact(checked_local_at_site hit_pair eq_reader _ _ _ Closed Code T _ _ At eq_refl)|split].
- exact(checked_local_at_site hit_pair eq_reader _ _ _ Closed Code Leaf _ _ At eq_refl).
- refine(checked_frame_at_site hit_pair eq_reader eq_reader after_find start
(fun s=>s=state_frame start) Closed (fun _ x=>x) Code _ _ _ Frame eq_refl At eq_refl).
intros f vs p ls rt H L entry finish v Reach Run Initial.
apply bool_decide_spec in H;subst f;lookup_merge_table_body L (function_body guestFn_memeq).
rewrite(comparison_preserves_frame entry finish _ (path_code _ _ Code _ _ Reach) Run);exact Initial.
Qed.
End Qz828.

Module Qz829.
Import Base.
Import words.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Qza0 Qz163 Qza1 Qza2 Qz1d0 Qzd Qzf.
Open Scope N_scope.
Import Qz1dd.
Import Qz7f7.
Import Ast.
Import Qz7f8 Qz248.
Import string.
Import Qz7f9 Qz7fb Qz7b2.
Import Qz7f2 Qz30f Qz310 Qz7fa Qzb.
Import Qz7fe Qz351 Qz34e Qz15.
Import asm.
Import Qz823 Qz7ff.
Import Qz824 Qz800 Qza0.
Import Qz825 Qz191 Qza1.
Import Qz827 Qz7f9 Qz7f8 Qz7fa Qz192 Qz7b2 Qz7a8.
Import Qz198 Qz57f Qz828 Qz199 Qz5a1 Qzb0 Qz1bd Qz195 Qz1c0 Qz96 Qz7d6 Qz826 Qz93.
Import lemmas.
Import Qz19f.
Local Abbreviation get_body := (function_body guestFn_htab_get).
Local Abbreviation find_body := (function_body guestFn_htab_find_leaf).
Local Opaque evaluate guest_table.
Lemma empty_get_returns {F}(s t:state 64 F) tab key ret:
code s=guest_table ->has_word s(strlit "key")key ->has_word s(strlit "t")tab ->
root_known_empty s tab ->evaluate(get_body,s)=(Some(panSem.Return ret),t) ->
ret=panSem.RStruct[ValWord(n2w 0);ValWord(n2w 0)].
Proof.
intros C K T Empty Run.
destruct(returned_bind_state _ _ _ _ _ _ _ _ Run) as(vs & b & ls & rt & v & z & u & Args & Look & Call & Tail & ->).
cbn [extra.OPT_MMAP eval] in Args;rewrite T,K in Args;injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "htab_find_leaf")=Some([(strlit "t",One);(strlit "key",One)],(find_body,One))) by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite C,Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?x)=_=>set(en:=x) in * end.
pose proof(empty_lookup_returns en z tab v eq_refl Empty Call) as ->.
lazymatch type of Tail with evaluate(_,?x)=_=>set(cont:=x) in * end.
assert(L:has_word cont(strlit "leaf")(n2w 0)) by(unfold cont,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
rewrite evaluate_eqn in Tail;cbn [evaluate_body] in Tail;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _)) in Tail;
cbn [evaluate_body eval] in Tail;rewrite L in Tail.
change(evaluate(panLang.Return lookup_missing,cont)=(Some(panSem.Return ret),u)) in Tail || idtac.
rewrite(evaluate_eqn(panLang.Return _)) in Tail.
change((Some(panSem.Return(panSem.RStruct[ValWord(n2w 0);ValWord(n2w 0)])),empty_locals cont)=(Some(panSem.Return ret),u)) in Tail.
now injection Tail.
Qed.
End Qz829.

Module Qz82a.
Import Base.
Import words.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Qza0 Qz163 Qza1 Qza2 Qz1d0 Qzd Qzf.
Open Scope N_scope.
Import Qz1dd.
Import Qz7f7.
Import Ast.
Import Qz7f8 Qz248.
Import string.
Import Qz7f9 Qz7fb Qz7b2.
Import Qz7f2 Qz30f Qz310 Qz7fa Qzb.
Import Qz7fe Qz351 Qz34e Qz15.
Import asm.
Import Qz823 Qz7ff.
Import Qz824 Qz800 Qza0.
Import Qz825 Qz191 Qza1.
Import Qz827 Qz7f9 Qz7f8 Qz7fa Qz192 Qz7b2 Qz7a8.
Import Qz198 Qz57f Qz828 Qz199 Qz5a1 Qzb0 Qz1bd Qz195 Qz1c0 Qz96 Qz7d6 Qz826 Qz93.
Import lemmas.
Local Abbreviation get_body := (function_body guestFn_htab_get).
Local Abbreviation find_body := (function_body guestFn_htab_find_leaf).
Local Opaque guest_table evaluate.
Lemma loaded_lookup_value {F}(s:state 64 F) tab nodes leaf result:
has_word s(strlit "t")tab ->has_word s(strlit "leaf")leaf ->leaf_table_slot s tab 40 nodes ->
eval s(panLang.Load One lookup_value_address)=Some(ValWord result) ->
memory s(node_field_word nodes leaf(n2w 8))=Word result.
Proof.
intros T L [D N] Read.
assert(A:eval s lookup_value_address=Some(ValWord(node_field_word nodes leaf(n2w 8)))).
{ unfold lookup_value_address;cbn [eval extra.OPT_MMAP];rewrite(header_read_at _ _ _ _ T D N),L.
change(Some(ValWord(nodes+(leaf*n2w 32+(n2w 8+n2w 0)))%w)=Some(ValWord(node_field_word nodes leaf(n2w 8))));rewrite(proj1 WORD_ADD_0);reflexivity. }
cbn [eval] in Read;rewrite A in Read;cbn [ValWord mem_load mem_load_f is_wf_shape] in Read.
destruct(classical_dec _) in Read;[|discriminate Read];destruct(memory s(node_field_word nodes leaf(n2w 8))) eqn:H;
injection Read as <-;reflexivity.
Qed.
Lemma path_stops next stop a b:lookup_path next stop a b ->stop b.
Proof. intro Path;induction Path;assumption. Qed.
Theorem lookup_hit_live_value {F}(s t:state 64 F) tab key bytes nodes root live tag ptr:
code s=guest_table ->has_word s(strlit "key")key ->has_word s(strlit "t")tab ->
leaf_table_slot s tab 0 bytes ->leaf_table_slot s tab 40 nodes ->leaf_table_slot s tab 56 root ->
ordered_nodes s nodes (bytes*n2w 8)%w live tag ->live root ->(forall i,live i ->i<>n2w 0) ->
evaluate(get_body,s)=(Some(panSem.Return(panSem.RStruct[ValWord(n2w 1);ValWord ptr])),t) ->
exists leaf,live leaf /\tag leaf=(bytes*n2w 8)%w /\ memory s(node_field_word nodes leaf(n2w 8))=Word ptr.
Proof.
intros C K T B N R Tree Top NZ Run.
destruct(returned_bind_state _ _ _ _ _ _ _ _ Run) as(vs & b & ls & rt & ret & z & u & Args & Look & Call & Tail & ->).
cbn [extra.OPT_MMAP eval] in Args;rewrite T,K in Args;injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "htab_find_leaf")=Some([(strlit "t",One);(strlit "key",One)],(find_body,One))) by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite C,Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?x)=_=>set(en:=x) in * end.
destruct(lookup_routed_result en z tab bytes nodes root live tag key ret eq_refl eq_refl B N R Tree Top Call) as(leaf & -> & Valid & Path).
destruct(path_stops _ _ _ _ Path) as[Zero|Terminal];[contradiction(NZ leaf Valid)|].
pose proof(leaf_preserves_frame en z _ C Call) as Frame.
set(cont:=set_var(strlit "leaf")(ValWord leaf)(set_locals(locals s)z)) in *.
assert(InitialFrame:state_frame cont=state_frame s) by exact Frame.
change(evaluate(after_find,cont)=(Some(panSem.Return(panSem.RStruct[ValWord(n2w 1);ValWord ptr])),u)) in Tail.
destruct(checked_lookup_return_value after_find cont u _ eq_refl Tail) as[Bad|(st & val & Site & Read & Eq)];[discriminate Bad|injection Eq as <-].
destruct(hit_frame cont st (eq_trans(evaluate_code_invariant _ _ _ _ Call)C) Site) as(Tst & Leaf & Fr).
assert(Tab:has_word st(strlit "t")tab) by(unfold has_word;rewrite Tst;unfold cont;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact T).
assert(L:has_word st(strlit "leaf")leaf) by(unfold has_word;rewrite Leaf;unfold cont;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Slot:leaf_table_slot st tab 40 nodes) by(change(leaf_table_slot(state_frame st)tab 40 nodes);rewrite Fr,InitialFrame;exact N).
exists leaf;split;[exact Valid|split;[exact Terminal|]];pose proof(loaded_lookup_value st tab nodes leaf ptr Tab L Slot Read) as Cell.
change(memory(state_frame st)(node_field_word nodes leaf(n2w 8))=Word ptr) in Cell;rewrite Fr,InitialFrame in Cell;exact Cell.
Qed.
End Qz82a.

Module Qz82b.
Import Base.
Import words.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Qza0 Qz163 Qza1 Qza2 Qz1d0 Qzd Qzf.
Open Scope N_scope.
Import Qz1dd.
Import Qz7f7.
Import Ast.
Import Qz7f8 Qz248.
Import string.
Import Qz7f9 Qz7fb Qz7b2.
Import Qz7f2 Qz30f Qz310 Qz7fa Qzb.
Import Qz7fe Qz351 Qz34e Qz15.
Import asm.
Import Qz823 Qz7ff.
Import Qz824 Qz800 Qza0.
Import Qz825 Qz191 Qza1.
Import Qz827 Qz7f9 Qz7f8 Qz7fa Qz192 Qz7b2 Qz7a8.
Import Qz198 Qz57f Qz828 Qz199 Qz5a1 Qzb0 Qz1bd Qz195 Qz1c0 Qz96 Qz7d6 Qz826 Qz93.
Import lemmas.
Import Qz829 Qz19f Qz82a Qz7fd Qz1d6.
Local Abbreviation get_body:=(function_body guestFn_htab_get).
Local Abbreviation merge_body:=(function_body guestFn_merge_tx_into_block).
Definition lookup_reader(f:mlstring):=bool_decide(f=strlit "htab_find_leaf" \/ f=strlit "memeq").
Lemma get_return_frame {F}(s t:state 64 F) v:code s=guest_table ->
evaluate(get_body,s)=(Some(panSem.Return v),t) ->state_frame t=state_frame s.
Proof.
intros C Run;refine(checked_normal_frame_control get_body s (fun st=>st=state_frame s) C
(fun _=>false) lookup_reader _ ltac:(intros p H;discriminate H) get_body eq_refl s t _ (reached_root _ _) Run I eq_refl).
intros f vs p ls rt H L entry finish r At E Initial;apply bool_decide_spec in H as[->| ->].
- lookup_merge_table_body L (function_body guestFn_htab_find_leaf).
rewrite(leaf_preserves_frame entry finish _ (path_code _ _ C _ _ At) E);exact Initial.
- lookup_merge_table_body L (function_body guestFn_memeq).
rewrite(comparison_preserves_frame entry finish _ (path_code _ _ C _ _ At) E);exact Initial.
Qed.
Definition terminal_values {F}(s:state 64 F)(t:word 64)(owns:word 64->Prop):=
exists bytes nodes root live tag, leaf_table_slot s t 0 bytes /\leaf_table_slot s t 40 nodes /\
leaf_table_slot s t 56 root /\ordered_nodes s nodes(bytes*n2w 8)%w live tag /\live root /\
(forall i,live i ->i<>n2w 0) /\
forall i v,live i ->tag i=(bytes*n2w 8)%w ->memory s(node_field_word nodes i(n2w 8))=Word v ->owns v.
Lemma found_value_owned {F}(s t:state 64 F) tab key value owns:
code s=guest_table ->has_word s(strlit "t")tab ->has_word s(strlit "key")key ->
terminal_values s tab owns ->evaluate(get_body,s)=(Some(panSem.Return(panSem.RStruct[ValWord(n2w 1);ValWord value])),t) ->
owns value.
Proof.
intros C T K (bytes & nodes & root & live & tag & B & N & R & Tree & Top & NZ & Row) Run.
destruct(lookup_hit_live_value s t tab key bytes nodes root live tag value C K T B N R Tree Top NZ Run)
as(i & Valid & Terminal & Read);exact(Row i value Valid Terminal Read).
Qed.
Definition outer_values {F}(s:state 64 F) tab owns:=root_known_empty s tab \/terminal_values s tab owns.
Lemma outer_hit_owned {F}(s t:state 64 F) tab key value owns:
code s=guest_table ->has_word s(strlit "t")tab ->has_word s(strlit "key")key ->
outer_values s tab owns ->evaluate(get_body,s)=(Some(panSem.Return(panSem.RStruct[ValWord(n2w 1);ValWord value])),t) ->
owns value.
Proof.
intros C T K [Empty|Rows] Run;[pose proof(empty_get_returns s t tab key _ C K T Empty Run);discriminate|].
exact(found_value_owned s t tab key value owns C T K Rows Run).
Qed.
Local Opaque evaluate guest_table.
End Qz82b.

Module Qz82c.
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
Import Qzf Qzd Qzb Qz8a Qzb0 Qz1e Qza1 Qza2 Qz8e Qz3c6 Qz9b Qz2e9 Qz9c Qz96 Qz19b Qz3cf Qz7b2 Qzc0 Qz197 Qz9d Qz1a0.

Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qz1d0 Qz1dd Qz209 Qz7d2 Qz7d8 Qz7b0 Qz7d6 Qz7ca Qz7ad Qz15.

Import Qz7da Qz7d9 Qz7b1.
Import Qz1e3 Qz7db Qz7ee Qz7ef Qz7e9 Qz5bd Qz19f Qz1c0 Qz1b6 Qz1a0.
Import Qz7f0 Qz7f2 Qz7f1 Qza0.
Import Qz7f3 Qz51e Qz5da Qz432.
Import Qz5bf Qz5be Qz55b.
Import alignment.
Import Qz7f4 Qz7f5 Qz382.
Import Qz5c9.
Import Qz7f6 Qz5c7.

Import Qz7fc Qz7fb.

Import Qz7fd Qz802.
Import Qz12c Qz1bd.

Import Qz821 Qz524 Qz525 Qz195.
Import Qz198 Qz82b Qz806 Qz1b9.
Definition allocated_terminals {F}(s:state 64 F) (nodes bits next:word 64) (owns:word 64 ->Prop):=
forall i v,0<w2n i<w2n next ->node_link s nodes i 24 bits ->
node_link s nodes i 8 v ->owns v.

Lemma routed_terminal_values {F}(s:state 64 F) tab ks ns ord size stride cap pos next owns:
ready_routed_table s tab ks ns ord size stride cap pos next ->
allocated_terminals s ns (n2w(size*8)) next owns ->terminal_values s tab owns.
Proof.
intros(_ & root & live & tag & (Index & _) & Bound) Rows.
destruct Index as(_ & _ & Len & _ & Nodes & _ & Root & (Tree & Top & NZ & _) & _).
exists(n2w size),ns,root,live,tag;split;[exact Len|split;[exact Nodes|split;[exact Root|split;[exact Tree|split;[exact Top|]]]]].
split;[intros i L E;specialize(Bound i L);subst i;change(0<0<w2n next) in Bound;lia|].
intros i v L Term Value;apply(Rows i v (Bound i L));[|exact Value].
rewrite <-word_mul_n2w,<-Term;exact(proj1(proj1(Tree i L))).
Qed.

Lemma copy_terminal_values {F}(s t:state 64 F) old new bits next owns:
allocated_terminals s old bits next owns ->
(forall i lane,0<w2n i<w2n next ->(lane=1 \/lane=3) ->
memory t(node_field_word new i(n2w(8*lane)))=memory s(node_field_word old i(n2w(8*lane)))) ->
allocated_terminals t new bits next owns.
Proof.
intros Rows Copy i v I Tag Val;apply(Rows i v I);unfold node_link in *.
- pose proof(Copy i 3 I (or_intror eq_refl)) as H;change(8*3) with 24 in H;congruence.
- pose proof(Copy i 1 I (or_introl eq_refl)) as H;change(8*1) with 8 in H;congruence.
Qed.

Lemma extend_terminal_values {F}(s:state 64 F) nodes bits next (after:word 64) owns:
w2n after=w2n next+1 ->allocated_terminals s nodes bits next owns ->
(forall v,node_link s nodes next 24 bits ->node_link s nodes next 8 v ->owns v) ->
allocated_terminals s nodes bits after owns.
Proof.
intros End Rows New i v Bound Tag V;destruct(N.eq_dec(w2n i)(w2n next)) as[E|E].
- apply w2n_11 in E;subst i;auto.
- apply(Rows i v);[lia|exact Tag|exact V].
Qed.
End Qz82c.

Module Qz82d.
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
Import Qzf Qzd Qzb Qz8a Qzb0 Qz1e Qza1 Qza2 Qz8e Qz3c6 Qz9b Qz2e9 Qz9c Qz96 Qz19b Qz3cf Qz7b2 Qzc0 Qz197 Qz9d Qz1a0.

Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qz1d0 Qz1dd Qz209 Qz7d2 Qz7d8 Qz7b0 Qz7d6 Qz7ca Qz7ad Qz15.

Import Qz7da Qz7d9 Qz7b1.
Import Qz1e3 Qz7db Qz7ee Qz7ef Qz7e9 Qz5bd Qz19f Qz1c0 Qz1b6 Qz1a0.
Import Qz7f0 Qz7f2 Qz7f1 Qza0.
Import Qz7f3 Qz51e Qz5da Qz432.
Import Qz5bf Qz5be Qz55b.
Import alignment.
Import Qz7f4 Qz7f5 Qz382.
Import Qz5c9.
Import Qz7f6 Qz5c7.

Import Qz7fc Qz7fb.

Import Qz7fd Qz802.
Import Qz1bd.

Import Qz524 Qz525 Qz195.
Import Qz198 Qz82b Qz1b9.
Import Qz82c Qz821 Qz561 Qz806 Qz1b5 Qz1ae Qz19e Qz1b6 Qz1bf Qz19c Qz53d Qz12c.
Import Qz53c Qz541 Qz522 Qz515 Qz1b7 Qz191.
Lemma terminal_relink_exclusion tab nodes order cap ni nl n p i off v:
array_ranges tab nodes order cap ->w2n i<=cap ->w2n ni<=cap ->w2n nl<=cap ->w2n n<=cap ->w2n p<=cap ->
(off=24 \/(off=8 /\ i<>ni /\ i<>p)) ->
~List.In(node_field_word nodes i(n2w off),v)(relink_word_pairs tab nodes ni nl n p).
Proof.
intros (Floor & Room & End) I Ni Nl Nn P Fields Writes.
assert(O:off<32) by lia.
assert(H:forall j k,w2n j<=cap ->k<32 ->node_field_word nodes j(n2w k)=node_field_word nodes i(n2w off) ->i=j /\off=k).
{ intros j k J K Eq;exact(node_address_unique nodes order cap i j off k Room I J O K (eq_sym Eq)). }
assert(Sep:nodes_separate tab nodes cap) by(unfold nodes_separate;pose proof(w2n_lt order);split;[lia|split;[lia|now left]]).
assert(Dtab:(tab+n2w 56)%w<>node_field_word nodes i(n2w off)).
{ apply(header_outside_nodes tab nodes cap i _ 56 Sep I);[rewrite w2n_n2w,N.mod_small;[lia|change(off<18446744073709551616);lia]|lia]. }
cbn [relink_word_pairs List.In] in Writes.
repeat destruct Writes as[Pair|Writes];try contradiction;
pose proof(f_equal (@fst (word 64)(word 64)) Pair) as Eq;cbn [fst] in Eq;
first[exact(Dtab Eq)|match type of Eq with node_field_word _ ?j (n2w ?k)=_ =>destruct(H j k ltac:(assumption) ltac:(lia) Eq);intuition congruence end].
Qed.
Theorem relink_keeps_terminal_values {F}(s t:state 64 F) tab nodes order cap ni nl n p ret bits next owns:
array_ranges tab nodes order cap ->w2n next<=cap+1 ->w2n ni<=cap ->w2n nl<=cap ->w2n n<=cap ->w2n p<=cap ->
~node_link s nodes ni 24 bits ->(p=n2w 0 \/~node_link s nodes p 24 bits) ->
allocated_terminals s nodes bits next owns ->has_word s(strlit "t")tab ->eval s(table_arg 40)=Some(ValWord nodes) ->
has_word s(strlit "ni")ni ->has_word s(strlit "nl")nl ->has_word s(strlit "n")n ->has_word s(strlit "p")p ->
evaluate(insertion_relink,s)=(Some(panSem.Return ret),t) ->allocated_terminals t nodes bits next owns.
Proof.
intros R Bound Ni Nl Nn P New Parent Rows T Read Bi Bl Bn Bp Run i v Id Tag V.
pose proof(insertion_relink_values s t tab nodes ni nl n p ret T Read Bi Bl Bn Bp Run) as Effect.
assert(Keep:forall off,(off=24 \/(off=8 /\ i<>ni /\ i<>p)) ->
memory t(node_field_word nodes i(n2w off))=memory s(node_field_word nodes i(n2w off))).
{ intros off Field;destruct(Effect(node_field_word nodes i(n2w off))) as[Same|(w & _ & Write)];[exact Same|].
exfalso;exact(terminal_relink_exclusion tab nodes order cap ni nl n p i off w R ltac:(lia) Ni Nl Nn P Field Write). }
unfold node_link in Tag,V;rewrite(Keep 24 (or_introl eq_refl)) in Tag.
apply(Rows i v Id Tag);unfold node_link;rewrite <-Keep;[exact V|right;split;[reflexivity|]].
split;intro E;subst i;[exact(New Tag)|destruct Parent as[Z|Diff];[subst p;change(0<0<w2n next) in Id;lia|exact(Diff Tag)]].
Qed.
End Qz82d.

Module Qz82e.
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
Import Qzf Qzd Qzb Qz8a Qzb0 Qz1e Qza1 Qza2 Qz8e Qz3c6 Qz9b Qz2e9 Qz9c Qz96 Qz19b Qz3cf Qz7b2 Qzc0 Qz197 Qz9d Qz1a0.

Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qz1d0 Qz1dd Qz209 Qz7d2 Qz7d8 Qz7b0 Qz7d6 Qz7ca Qz7ad Qz15.

Import Qz7da Qz7d9 Qz7b1.
Import Qz1e3 Qz7db Qz7ee Qz7ef Qz7e9 Qz5bd Qz19f Qz1c0 Qz1b6 Qz1a0.
Import Qz7f0 Qz7f2 Qz7f1 Qza0.
Import Qz7f3 Qz51e Qz5da Qz432.
Import Qz5bf Qz5be Qz55b.
Import alignment.
Import Qz7f4 Qz7f5 Qz382.
Import Qz5c9.
Import Qz7f6 Qz5c7.

Import Qz7fc Qz7fb.

Import Qz7fd Qz802.
Import Qz1bd.

Import Qz524 Qz525 Qz195.
Import Qz198 Qz82b Qz1b9.
Import Qz82c Qz821 Qz561 Qz806 Qz1b5 Qz1ae Qz19e Qz1b6 Qz1bf Qz19c Qz53d Qz12c.
Theorem leaf_extends_terminal_values {F} (s t:state 64 F) tab next size stride keys nodes order pos cap value ret owns:
mapped s ->has_word s(strlit "t")tab ->has_word s(strlit "value")value ->
node_header s tab(n2w 0)next cap stride ->w2n next<=cap ->w2n pos<cap ->
insertion_table_layout s tab keys nodes order pos size stride cap ->
allocated_terminals s nodes (n2w(size*8)) next owns ->owns value ->
evaluate(function_body guestFn_htab_new_leaf,s)=(Some(panSem.Return ret),t) ->
allocated_terminals t nodes (n2w(size*8)) (next+n2w 1)%w owns.
Proof.
intros M T V Head Ix P Layout Rows New Run.
destruct(unused_leaf_old_records s t tab next size stride keys nodes order pos cap (Word value) ret M T V Head Ix P Layout Run) as(Old & _).
pose proof(in_capacity_leaf_value s t tab next size stride keys nodes order pos cap (Word value) ret M T V Head Ix P Layout Run) as Stored.
pose proof Layout as((_ & _ & Room) & _);change(w2n heap_limit) with 2952790016 in Room.
apply(extend_terminal_values t nodes (n2w(size*8)) next _ owns).
- apply frame_slot_offset;change(dimword 64) with 18446744073709551616;lia.
- apply(copy_terminal_values s t nodes nodes _ next owns Rows).
intros i lane Range Case;apply Old;[lia|intro E;subst i;lia|lia].
- intros v _ R;unfold node_link in R;rewrite Stored in R;injection R as <-;exact New.
Qed.
Theorem growth_transports_terminal_values {F} (s t:state 64 F) tab heap old order idx cap stride ret bits owns:
code s=guest_table ->array_ranges tab old order cap ->gas_cell s tab 40=Word old ->gas_cell s tab 48=Word order ->
has_word s(strlit "t")tab ->node_header s tab(n2w 0)idx cap stride ->heap_ptr_at s heap ->w2n heap<=w2n heap_limit ->
aligned 3 old ->aligned 3 order ->w2n order+(cap+1)*8<=w2n heap ->cap<w2n idx ->
growth_fits cap stride ->allocated_growth_fits cap stride ->
w2n idx=cap+1 ->allocated_terminals s old bits idx owns ->
evaluate(function_body guestFn_htab_new_node,s)=(Some(panSem.Return ret),t) ->
exists nodes,gas_cell t tab 40=Word nodes /\allocated_terminals t nodes bits idx owns.
Proof.
intros C R Old OldOrd T Head Hp Lim Al AO Size Grow Fit Large Edge Rows Run.
destruct(growing_allocator_contents s t tab heap old order idx cap stride ret C R Old OldOrd T Head Hp Lim Al AO Size Grow Fit Large Run)
as(nodes & ord & Ns & _ & _ & _ & _ & _ & _ & Copy & _).
exists nodes;split;[exact Ns|apply(copy_terminal_values s t old nodes bits idx owns Rows)].
intros i lane Range Cases;apply Copy;lia.
Qed.
Theorem internal_extends_terminal_values {F}(s t:state 64 F) tab nodes order next cap bit bits ret owns:
array_ranges tab nodes order cap ->w2n next<=cap ->
code s=guest_table ->has_word s(strlit "t")tab ->has_word s(strlit "bit")bit ->
unused_node_header s tab next(n2w cap) ->leaf_table_slot s tab 40 nodes ->
allocated_terminals s nodes bits next owns ->bit<>bits ->
evaluate(function_body guestFn_htab_new_internal,s)=(Some(panSem.Return ret),t) ->
allocated_terminals t nodes bits (next+n2w 1)%w owns.
Proof.
intros R Ix C T B Head Ns Rows Diff Run.
destruct(unused_internal_frame s t tab nodes order next cap bit ret R Ix C T B Head Ns Run)
as(_ & Tag & _ & Old & _).
destruct R as(_ & _ & Room);change(w2n heap_limit) with 2952790016 in Room.
apply(extend_terminal_values t nodes bits next _ owns).
- apply frame_slot_offset;change(dimword 64) with 18446744073709551616;lia.
- apply(copy_terminal_values s t nodes nodes _ next owns Rows).
intros i lane Range Case;apply Old;[lia|intro E;subst i;lia|lia].
- intros v E;unfold node_link in Tag,E;congruence.
Qed.
End Qz82e.

Module Qz82f.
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
Import Qz1a0 Qz19b Qz96 Qz9b Qz9c Qz9d Qz99 Qzc7 Qzc4 Qz8a Qzf Qzd Qz19d Qz199 Qzb4 Qz197 Qz22 Qz136 Qz1b8 Qzfe Qzd5.
Import Qz19c Qzd6 Qz1b5 Qz1b6 Qz1b9.
Import Qz1ba.
Import Qz1bb Qz1b7.
Import Qz195 Qz19a.
Import Qz1bd Qz1bc.
Import Qz1be Qz1bf.
Import Qz1f.

Import Qz522 Qz515 Qz538.
Import Qz53c Qz541.
Import Qz537 Qz198 Qz52e.
Import Qz55c Qz55d Qz55e.
Import Qz55f.
Import Qz53d Qz560.
Import Qz56f Qz564 Qz566 Qz570 Qz568 Qz569.
Import Qz82d Qz82e Qz82c.
Theorem spare_splice_terminals {F}(s t:state 64 F) tab nodes order keys size stride cap root count ni nl n p d live tag ret owns:
let bits:=(n2w size*n2w 8)%w in
leaf_array_layout s tab ni size stride keys nodes order count cap ->
rollback_tree s nodes root bits cap live tag ->w2n nl<=cap ->~live ni ->live n ->
insertion_parent live tag(recorded_edge s nodes) root d p n ->w2n d<w2n(tag n) ->
unused_node_header s tab ni(n2w cap) ->code s=guest_table ->has_word s(strlit "d")d ->
has_word s(strlit "t")tab ->has_word s(strlit "nl")nl ->has_word s(strlit "n")n ->has_word s(strlit "p")p ->
allocated_terminals s nodes bits ni owns ->
evaluate(insertion_internal,s)=(Some(panSem.Return ret),t) ->
allocated_terminals t nodes bits (ni+n2w 1)%w owns.
Proof.
intros bits Layout Tree BL Fresh Sub Par Strict Head Code Bit T L N P Rows Run.
change insertion_internal with (DecCall(strlit "ni")One(strlit "htab_new_internal")[Var Local(strlit "t");Var Local(strlit "d")]insertion_relink) in Run.
destruct(returned_bind_state _ _ _ _ _ _ _ _ Run) as (vs & pc & ls & sh & id & z & fin & Args & Look & Call & Tail & ->).
cbn [extra.OPT_MMAP eval] in Args;rewrite T,Bit in Args;injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "htab_new_internal")=Some([(strlit "t",One);(strlit "bit",One)],(function_body guestFn_htab_new_internal,One))) by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite Code,Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st) in * end.
pose proof Layout as (Ranges & BI & Count & _ & _ & _ & _ & _ & _ & Ns & _).
pose proof Tree as(Ordered & Top & Bound & _).
assert(Small:w2n d<w2n bits) by(pose proof(proj1(proj2(Ordered n Sub)));lia).
destruct(unused_internal_frame entry z tab nodes order ni cap d id Ranges BI Code eq_refl eq_refl Head Ns Call) as (-> & Internal & Header & Other & _).
pose proof(internal_extends_terminal_values entry z tab nodes order ni cap d bits (ValWord ni) owns Ranges BI Code eq_refl eq_refl Head Ns Rows ltac:(intro E;rewrite E in Small;lia) Call) as Kept.
lazymatch type of Tail with evaluate(_,?st)=_=>set(pre:=st) in * end.
assert(BP:w2n p<=cap) by(destruct Par as[(-> & _)|(Valid & _)];[apply N.le_0_l|exact(Bound p Valid)]).
pose proof Ranges as(_ & _ & End);change(w2n heap_limit) with 2952790016 in End.
apply(relink_keeps_terminal_values pre fin tab nodes order cap ni nl n p ret bits (ni+n2w 1)%w owns Ranges
ltac:(rewrite frame_slot_offset by(change(dimword 64) with 18446744073709551616;lia);lia) BI BL (Bound n Sub) BP).
- change(~node_link z nodes ni 24 bits);unfold node_link in Internal;intro E;unfold node_link in E;rewrite Internal in E;injection E as Eq;rewrite Eq in Small;lia.
- destruct Par as[(-> & _)|(Valid & Cut & _)];[now left|right].
pose proof(proj1(proj1(Ordered p Valid))) as Tag;change(~node_link z nodes p 24 bits);unfold node_link.
rewrite Other by(first[exact BP|intro E;subst p;contradiction|lia]);change(~node_link s nodes p 24 bits);unfold node_link in Tag |- *;rewrite Tag;intro E;injection E as Eq;rewrite Eq in Cut;lia.
- exact Kept.
- apply bind_other;[discriminate|exact T].
- apply(header_read_at pre tab 40 nodes ltac:(apply bind_other;[discriminate|exact T]));[change(memaddrs z (tab+n2w 40)%w);rewrite(proj1(evaluate_invariants _ _ _ _ Call));exact(proj1 Ns)|change(gas_cell z tab 40=Word nodes);rewrite Header by lia;exact(proj2 Ns)].
- apply bind_same.
- apply bind_other;[discriminate|exact L].
- apply bind_other;[discriminate|exact N].
- apply bind_other;[discriminate|exact P].
- exact Tail.
Qed.
End Qz82f.

Module Qz830.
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
Import Qz192 Qz1f Qz12c Qz9c Qz171.
Import asm.
Import Qz193 Qz13a Qz9d Qz129.
Import Qz194 Qz8b.
Import Qz195.
Import Qz197.
Import Qz1a7.
Import Qz196 Qz1e Qzf6 Qz70 Qz6f Qzeb Qzbf.
Import Qz1a8 Qz1d0 Qz1a9.
Import alignment.
Import Qz571.
Import Qz18e.
Import Qzb Qzb0 Qz6f Qzeb Qz19e Qz1b5 Qz1ae Qz1e Qzfc Qz175 Qz191 Qz12c.
Import Qz1a0 Qz19b Qz96 Qz9b Qz9c Qz9d Qz99 Qzc7 Qzc4 Qz8a Qzf Qzd Qz19d Qz199 Qzb4 Qz197 Qz22 Qz136 Qz1b8 Qzfe Qzd5.
Import Qz1b9.
Import Qz1bf.
Import Qz54e Qz52e Qz572 Qz327.
Import Qz195 Qz573 Qz574.
Import Qz129 Qz575.
Import Qz52f.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Import Qz572 Qz574 Qz571 Qz18e Qz19d.
Import Parameters SourceSemantics.
Import Qz318 Qz576 Qz577 Qz1bf Qz1a0 Qz537 Qz1e Qz96.
Import Qz57a Qz57b Qz1b9 Qz19a Qz1bd.
Import Qz1ba.
Import Qz1b6 Qz19c Qz54f Qz1bb.
Import Qz1c0.
Import Qz806 Qz807 Qz57c Qz568 Qz569.
Import Qz512 Qz5a6 Qz808 Qz540.
Import Qz82e Qz82c Qz5a5.
Theorem growing_internal_terminal_values {F} (s t:state 64 F) tab heap keys old order root size pos nl idx cap stride live tag p n d ret bits owns:
let count:=(pos+n2w 1)%w in
mapped s ->sourceBase<=w2n heap ->insertion_table_layout s tab keys old order count size stride cap ->
staged_leaf_index s tab old order root(n2w size)pos nl cap live tag ->insertion_parent live tag(recorded_edge s old)root d p n ->
has_word s(strlit "t")tab ->has_word s(strlit "bit")d ->node_header s tab(n2w 0)idx cap stride ->heap_ptr_at s heap ->w2n heap<=w2n heap_limit ->
aligned 3 old ->aligned 3 order ->w2n order+(cap+1)*8<=w2n heap ->cap<w2n idx<=2*cap ->w2n nl<=cap ->
growth_fits cap stride ->allocated_growth_fits cap stride ->
w2n idx=cap+1 ->allocated_terminals s old bits idx owns ->d<>bits ->
evaluate(function_body guestFn_htab_new_internal,s)=(Some(panSem.Return ret),t) ->
exists nodes,leaf_table_slot t tab 40 nodes /\allocated_terminals t nodes bits (idx+n2w 1)%w owns.
Proof.
intros count M Base Layout Stage Par T Bit Head Hp Lim Al AO End Bound BL Fit Large Edge Rows Diff Run.
pose proof Stage as (_ & (_ & _ & Bounds & _) & _);assert(Fresh:~live idx) by(intro L;specialize(Bounds idx L);lia).
assert(Dist:idx<>nl) by(intros ->;lia).
pose proof(proj1 M) as C.
change(evaluate(DecCall(strlit "n")One(strlit "htab_new_node")[Var Local(strlit "t")] internal_after_alloc,s)=(Some(panSem.Return ret),t)) in Run.
destruct(returned_bind_state _ _ _ _ _ _ _ _ Run) as (vs & pc & ls & sh & id & z & fin & Args & Look & Call & Tail & ->).
cbn [extra.OPT_MMAP eval] in Args;rewrite T in Args;injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "htab_new_node")=Some([(strlit "t",One)],(function_body guestFn_htab_new_node,One))) by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite C,Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st) in * end.
destruct(growing_staged_allocator entry z tab heap keys old order root size pos nl idx cap stride live tag p n d id M Base Layout Stage Par eq_refl Head Hp Lim Al AO End Bound BL Fit Large Call) as (-> & nodes & ord & Layout2 & Stage2 & Parent).
lazymatch type of Tail with evaluate(_,?st)=_=>set(pre:=st) in * end.
pose proof(next_leaf_layout pre tab heap nodes ord count size stride (2*cap) idx Layout2 ltac:(lia)) as Ready.
pose proof Layout as(Ranges & _ & _ & _ & _ & _ & _ & _ & [_ Old] & _ & [_ Ord]).
destruct(growth_transports_terminal_values entry z tab heap old order idx cap stride (ValWord idx) bits owns C Ranges Old Ord eq_refl Head Hp Lim Al AO End ltac:(lia) Fit Large Edge Rows Call) as(ns & Stored & Kept).
pose proof Layout2 as(R2 & _ & _ & _ & _ & _ & _ & _ & Slot & _).
assert(Same:ns=nodes) by(pose proof(proj2 Slot) as S;change(gas_cell z tab 40=Word nodes) in S;congruence).
subst ns.
destruct(initialize_internal_frame pre fin tab nodes ord idx (2*cap) d ret R2 ltac:(lia)
(bind_same _ _ _) ltac:(apply bind_other;[discriminate|exact T]) ltac:(apply bind_other;[discriminate|exact Bit]) Slot Tail)
as(_ & Tag & Header & Other & _).
exists nodes;split.
- change(leaf_table_slot fin tab 40 nodes);split;[rewrite(proj1(evaluate_invariants _ _ _ _ Tail));exact(proj1 Slot)|rewrite Header by lia;exact(proj2 Slot)].
- apply(extend_terminal_values fin nodes bits idx _ owns).
+ apply frame_slot_offset;destruct R2 as(_ & _ & B);change(w2n heap_limit) with 2952790016 in B;change(dimword 64) with 18446744073709551616;lia.
+ apply(copy_terminal_values pre fin nodes nodes bits idx owns Kept);intros i lane I Case;apply Other;[lia|intro E;subst i;lia|lia].
+ intros v E;unfold node_link in E,Tag;congruence.
Qed.
End Qz830.

Module Qz831.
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
Import Qz192 Qz1f Qz12c Qz9c Qz171.
Import asm.
Import Qz193 Qz13a Qz9d Qz129.
Import Qz194 Qz8b.
Import Qz195.
Import Qz197.
Import Qz1a7.
Import Qz196 Qz1e Qzf6 Qz70 Qz6f Qzeb Qzbf.
Import Qz1a8 Qz1d0 Qz1a9.
Import alignment.
Import Qz571.
Import Qz18e.
Import Qzb Qzb0 Qz6f Qzeb Qz19e Qz1b5 Qz1ae Qz1e Qzfc Qz175 Qz191 Qz12c.
Import Qz1a0 Qz19b Qz96 Qz9b Qz9c Qz9d Qz99 Qzc7 Qzc4 Qz8a Qzf Qzd Qz19d Qz199 Qzb4 Qz197 Qz22 Qz136 Qz1b8 Qzfe Qzd5.
Import Qz1b9.
Import Qz1bf.
Import Qz54e Qz52e Qz572 Qz327.
Import Qz195 Qz573 Qz574.
Import Qz129 Qz575.
Import Qz52f.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Import Qz572 Qz574 Qz571 Qz18e Qz19d.
Import Parameters SourceSemantics.
Import Qz318 Qz576 Qz577 Qz1bf Qz1a0 Qz537 Qz1e Qz96.
Import Qz57a Qz57b Qz1b9 Qz19a Qz1bd.
Import Qz1ba.
Import Qz1b6 Qz19c Qz54f Qz1bb.
Import Qz1c0.
Import Qz806 Qz807 Qz57c Qz568 Qz569.
Import Qz512 Qz5a6 Qz808 Qz540.
Import Qz82e Qz5a5.
Import Qz82c Qz82d Qz1b7.
Theorem initialized_relink_terminals {F}(s t:state 64 F) tab keys nodes ord root size stride pos ni nl n p d cap live tag next owns ret:
let bits:=(n2w size*n2w 8)%w in
initialized_split s tab keys nodes ord root size stride pos ni nl n p d cap live tag ->
live n ->w2n d<w2n bits ->w2n next<=cap+1 ->w2n nl<=cap ->allocated_terminals s nodes bits next owns ->
has_word s(strlit "t")tab ->has_word s(strlit "ni")ni ->has_word s(strlit "nl")nl ->
has_word s(strlit "n")n ->has_word s(strlit "p")p ->
evaluate(insertion_relink,s)=(Some(panSem.Return ret),t) ->allocated_terminals t nodes bits next owns.
Proof.
intros bits ((R & BI & _ & _ & _ & _ & _ & _ & _ & NS & _) & (_ & (Tree & Top & Bounds & _) & _) &
Parent & (Node & _) & _) Live Strict End BL Rows T I L N P Run.
assert(BP:w2n p<=cap) by(destruct Parent as[(-> & _)|(Valid & _)];[apply N.le_0_l|exact(Bounds p Valid)]).
apply(relink_keeps_terminal_values s t tab nodes ord cap ni nl n p ret bits next owns R End BI BL (Bounds n Live) BP).
- intro E;unfold node_link in Node,E;rewrite Node in E;injection E as Eq;rewrite Eq in Strict;lia.
- destruct Parent as[(-> & _)|(Valid & Cut & _)];[now left|right].
pose proof(proj1(proj1(Tree p Valid))) as Tag;unfold node_link in Tag;intro E;unfold node_link in E;rewrite Tag in E;injection E as Eq;rewrite Eq in Cut;lia.
- exact Rows.
- exact T.
- exact(header_read_at s tab 40 nodes T (proj1 NS)(proj2 NS)).
- exact I.
- exact L.
- exact N.
- exact P.
- exact Run.
Qed.
End Qz831.

Module Qz832.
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
Import Qz192 Qz1f Qz12c Qz9c Qz171.
Import asm.
Import Qz193 Qz13a Qz9d Qz129.
Import Qz194 Qz8b.
Import Qz195.
Import Qz197.
Import Qz1a7.
Import Qz196 Qz1e Qzf6 Qz70 Qz6f Qzeb Qzbf.
Import Qz1a8 Qz1d0 Qz1a9.
Import alignment.
Import Qz571.
Import Qz18e.
Import Qzb Qzb0 Qz6f Qzeb Qz19e Qz1b5 Qz1ae Qz1e Qzfc Qz175 Qz191 Qz12c.
Import Qz1a0 Qz19b Qz96 Qz9b Qz9c Qz9d Qz99 Qzc7 Qzc4 Qz8a Qzf Qzd Qz19d Qz199 Qzb4 Qz197 Qz22 Qz136 Qz1b8 Qzfe Qzd5.
Import Qz1b9.
Import Qz1bf.
Import Qz54e Qz52e Qz572 Qz327.
Import Qz195 Qz573 Qz574.
Import Qz129 Qz575.
Import Qz52f.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Import Qz572 Qz574 Qz571 Qz18e Qz19d.
Import Parameters SourceSemantics.
Import Qz318 Qz576 Qz577 Qz1bf Qz1a0 Qz537 Qz1e Qz96.
Import Qz57a Qz57b Qz1b9 Qz19a Qz1bd.
Import Qz1ba.
Import Qz1b6 Qz19c Qz54f Qz1bb.
Import Qz1c0.
Import Qz806 Qz807 Qz57c Qz568 Qz569.
Import Qz512 Qz5a6 Qz808 Qz540.
Import Qz1b7 Qz55d Qz814 Qz56f Qz564 Qz566.
Import Qz830 Qz831 Qz82c.
Theorem growing_splice_terminals {F} (s t:state 64 F) tab heap keys old order root size pos nl idx cap stride live tag p n d ret owns:
let count:=(pos+n2w 1)%w in
mapped s ->sourceBase<=w2n heap ->insertion_table_layout s tab keys old order count size stride cap ->
staged_leaf_index s tab old order root(n2w size)pos nl cap live tag ->insertion_parent live tag(recorded_edge s old)root d p n ->
has_word s(strlit "t")tab ->has_word s(strlit "d")d ->has_word s(strlit "nl")nl ->has_word s(strlit "n")n ->has_word s(strlit "p")p ->node_header s tab(n2w 0)idx cap stride ->heap_ptr_at s heap ->w2n heap<=w2n heap_limit ->
aligned 3 old ->aligned 3 order ->w2n order+(cap+1)*8<=w2n heap ->cap<w2n idx<=2*cap ->w2n nl<=cap ->
w2n pos<=cap ->nl<>n2w 0 ->(forall i,live i ->i<>n2w 0) ->~live nl ->live n ->w2n d<w2n(tag n) ->
growth_fits cap stride ->allocated_growth_fits cap stride ->
w2n idx=cap+1 ->allocated_terminals s old (n2w size*n2w 8)%w idx owns ->
evaluate(insertion_internal,s)=(Some(panSem.Return ret),t) ->
exists nodes ord,allocated_terminals t nodes (n2w size*n2w 8)%w (idx+n2w 1)%w owns /\indexed_rollback_table t tab nodes ord(splice_root p idx root)(n2w size)count (2*cap)(inserted_live live idx nl)(inserted_tag tag idx nl d(n2w size*n2w 8)%w).
Proof.
intros count M Base Lay Stage Par T Bit L N P Head Hp Lim Al AO End Bound BL Pos LZ NZ Free Sub Strict Fit Large Edge Rows Run.
pose proof Stage as (_ & (_ & _ & Bounds & _) & _);assert(Fresh:~live idx) by(intro V;specialize(Bounds idx V);lia).
assert(IZ:idx<>n2w 0) by(intro E;rewrite E in Bound;change(cap<0<=2*cap) in Bound;lia).
pose proof(proj1 M) as Code.
change insertion_internal with (DecCall(strlit "ni")One(strlit "htab_new_internal")[Var Local(strlit "t");Var Local(strlit "d")]insertion_relink) in Run.
destruct(returned_bind_state _ _ _ _ _ _ _ _ Run) as (vs & pc & ls & sh & id & z & fin & Args & Look & Call & Tail & ->).
cbn [extra.OPT_MMAP eval] in Args;rewrite T,Bit in Args;injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "htab_new_internal")=Some([(strlit "t",One);(strlit "bit",One)],(function_body guestFn_htab_new_internal,One))) by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite Code,Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st) in * end.
destruct(growing_internal_ready entry z tab heap keys old order root size pos nl idx cap stride live tag p n d id M Base Lay Stage Par eq_refl eq_refl Head Hp Lim Al AO End Bound BL Fit Large Call) as (-> & moved & ord & Layout & (Root & Tree & Leaf & Back & Entries) & Parent & Internal & D8 & D16).
lazymatch type of Tail with evaluate(_,?st)=_=>set(pre:=st) in * end.
assert(D:w2n d<w2n((n2w size:word 64)*n2w 8)%w) by(pose proof Stage as(_ & (Tr & _) & _);pose proof(proj1(proj2(Tr n Sub)));lia).
destruct(growing_internal_terminal_values entry z tab heap keys old order root size pos nl idx cap stride live tag p n d (ValWord idx) (n2w size*n2w 8)%w owns M Base Lay Stage Par eq_refl eq_refl Head Hp Lim Al AO End Bound BL Fit Large Edge Rows ltac:(intros E;rewrite E in D;lia) Call) as(ns & S & Kept).
assert(NS:ns=moved) by(destruct Layout as(_ & _ & _ & _ & _ & _ & _ & _ & _ & [_ X] & _);destruct S as[_ Y];rewrite X in Y;now injection Y).
subst ns;exists moved,ord;split.
{ apply(initialized_relink_terminals pre fin tab heap moved ord root size stride pos idx nl n p d (2*cap) live tag (idx+n2w 1)%w owns ret).
- exact(conj Layout(conj(conj Root(conj Tree(conj Leaf(conj Back Entries))))(conj Parent(conj Internal(conj D8 D16))))).
- exact Sub.
- exact D.
- destruct Layout as((_ & _ & Room) & _);change(w2n heap_limit) with 2952790016 in Room;rewrite frame_slot_offset by(change(dimword 64) with 18446744073709551616;lia);lia.
- lia.
- exact Kept.
- apply bind_other;[discriminate|exact T].
- apply bind_same.
- apply bind_other;[discriminate|exact L].
- apply bind_other;[discriminate|exact N].
- apply bind_other;[discriminate|exact P].
- exact Tail. }
change(indexed_rollback_table fin tab moved ord(splice_root p idx root)(n2w size)count (2*cap)(inserted_live live idx nl)(inserted_tag tag idx nl d(n2w size*n2w 8)%w)).
apply(general_splice_indexed pre fin tab moved ord heap size stride (2*cap) root count idx nl n p d live tag ret Layout Root Tree NZ ltac:(lia) ltac:(intro E;rewrite E in Bound;lia) IZ LZ Fresh Free Sub Parent Strict Internal Leaf).
- change(w2n(node_word z moved nl 16)<=2*cap);rewrite(link_value _ _ _ _ _ Back);lia.
- exact D8.
- exact D16.
- exact Entries.
- apply bind_other;[discriminate|exact T].
- apply bind_same.
- apply bind_other;[discriminate|exact L].
- apply bind_other;[discriminate|exact N].
- apply bind_other;[discriminate|exact P].
- exact Tail.
Qed.
End Qz832.

Module Qz833.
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
Import Qz55b Qz5b1.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz1a0 Qz19b Qz96 Qz9b Qz9c Qz9d Qz99 Qzc7 Qzc4 Qz8a Qzf Qzd Qz19d Qz199 Qzb4 Qz197 Qz22 Qz136 Qz1b8 Qzfe Qzd5.
Import Qz19c Qzd6 Qz1b5 Qz1b6 Qz1b9.
Import Qz1ba.
Import Qz1bb Qz1b7.
Import Qz195 Qz19a.
Import Qz1bd Qz1bc.
Import Qz1be Qz1bf.
Import Qz1f.

Import Qz522 Qz515 Qz538.
Import Qz53c Qz541.
Import Qz537 Qz198 Qz52e.
Import Qz55c Qz55d Qz55e.
Import Qz55f.
Import Qz53d Qz560.
Import Qz561 Qz540 Qz523 Qz51f Qz524 Qz1c0.
Import Qz562 Qz56f Qz564 Qz566 Qz570 Qz568 Qz569.
Import alignment.
Import Parameters.
Import Qz57c.
Import Qz5b2 Qz5a2 Qz591 Qz559 Qz55a Qz592.
Import Qz1b6 Qz1b9.
Import Qz5b6 Qz813 Qz5b4 Qz5b5 Qz82f Qz832 Qz82e Qz82c.
Theorem pair_preserves_terminal_values {F}(s t:state 64 F) tab heap keys nodes order pos size stride cap root next n p d live tag value ret owns:
let ni:=(next+n2w 1)%w in let count:=(pos+n2w 1)%w in let bits:=(n2w size*n2w 8)%w in
insertion_table_layout s tab keys nodes order pos size stride cap ->
indexed_rollback_table s tab nodes order root(n2w size)pos cap live tag ->
node_header s tab(n2w 0)next cap stride ->0<w2n next<=cap ->w2n pos<cap ->2<=cap ->
(forall i,live i ->0<w2n i<w2n next) ->live n ->
insertion_parent live tag(recorded_edge s nodes)root d p n ->w2n d<w2n(tag n) ->
heap_ptr_at s heap ->w2n heap<=w2n heap_limit ->sourceBase<=w2n keys ->
aligned 3 nodes ->aligned 3 order ->w2n order+(cap+1)*8<=w2n heap ->
mapped s ->has_word s(strlit "t")tab ->has_word s(strlit "d")d ->
has_word s(strlit "value")value ->has_word s(strlit "n")n ->has_word s(strlit "p")p ->
allocated_terminals s nodes bits next owns ->owns value ->
evaluate(insertion_allocations,s)=(Some(panSem.Return ret),t) ->
leaf_table_slot t tab 64 (ni+n2w 1)%w /\exists ns,leaf_table_slot t tab 40 ns /\allocated_terminals t ns bits (ni+n2w 1)%w owns.
Proof.
intros ni count bits Lay (Ranges & _ & _ & _ & _ & _ & Root & Tree & Index) Head Bound Pos Min Before Sub Par Strict Hp Lim KB An Ao End M T Bit V N P Rows New Run.
assert(Free:~live next) by(intro H;specialize(Before next H);lia).
assert(NZ:forall i,live i ->i<>n2w 0) by(intros i H E;specialize(Before i H);subst i;change(0<0<w2n next) in Before;lia).
assert(LZ:next<>n2w 0) by(intro E;rewrite E in Bound;change(0<0<=cap) in Bound;lia).
split.
{ pose proof(Before n Sub) as BN;assert(BP:w2n p<=cap) by(destruct Par as[(-> & _)|(VP & _)];[apply N.le_0_l|pose proof(Before p VP);lia]).
assert(Floor:w2n tab+88<=w2n heap) by(destruct Ranges as(Floor & NR & OR);lia).
assert(Header:exists c,node_header t tab(n2w 0)(ni+n2w 1)%w c stride).
{ destruct(N.eq_dec(w2n next)cap) as[Edge|Spare].
- destruct(internal_growth_pair_layout s t tab heap keys nodes order pos size stride cap next n p d (Word value) ret
(conj Lay Head) Hp Floor Lim Min Edge Pos ltac:(lia) BP M T Bit V N P Run) as(ns & ord & _ & Done);eauto.
- destruct(fresh_pair_layout s t tab keys nodes order pos size stride cap next n p d (Word value) ret
(conj Lay Head) ltac:(lia) Pos ltac:(lia) BP M T Bit V N P Run) as(_ & Done);eauto. }
destruct Header as(c & H);apply H;right;left;reflexivity. }
change insertion_allocations with (DecCall(strlit "nl")One(strlit "htab_new_leaf")[Var Local(strlit "t");Var Local(strlit "key");Var Local(strlit "value")]insertion_internal) in Run.
destruct(returned_bind_state _ _ _ _ _ _ _ _ Run) as (vs & pc & ls & sh & id & z & fin & Args & Look & Call & Tail & ->).
cbn [extra.OPT_MMAP eval] in Args;rewrite T,V in Args;destruct(FLOOKUP(locals s)(strlit "key"));[injection Args as <-|discriminate Args].
assert(Fn:FLOOKUP guest_table(strlit "htab_new_leaf")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(function_body guestFn_htab_new_leaf,One))) by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st) in * end.
pose proof Ranges as (_ & _ & OR);change(w2n heap_limit) with 2952790016 in OR.
assert(Small:cap+2<dimword 64) by(change(dimword 64) with 18446744073709551616;lia).
assert(B:w2n next<=cap) by lia.
assert(IS:w2n ni=w2n next+1) by(apply frame_slot_offset;lia).
assert(CS:w2n count=w2n pos+1) by(apply frame_slot_offset;lia).
destruct(in_capacity_leaf_layout entry z tab next size stride keys nodes order pos cap (Word value) id M eq_refl eq_refl Head B Pos Lay Call) as (-> & Gl & Next & Layout).
destruct(in_capacity_leaf_fields entry z tab next size stride keys nodes order pos cap (Word value) _ M eq_refl eq_refl Head B Pos Lay Call) as (Tag & E1 & Back).
destruct(unused_leaf_old_records entry z tab next size stride keys nodes order pos cap (Word value) _ M eq_refl eq_refl Head B Pos Lay Call) as (Old & Entries).
lazymatch type of Tail with evaluate(_,?st)=_=>set(pre:=st) in * end.
assert(Dom:memaddrs pre=memaddrs s) by exact(proj1(evaluate_invariants _ _ _ _ Call)).
pose proof Tree as (_ & _ & Bounds & _).
assert(Field:forall i off,live i ->off<32 ->memory pre(node_field_word nodes i(n2w off))=memory s(node_field_word nodes i(n2w off))).
{ intros i off Valid Low;apply Old;[apply Bounds;exact Valid|intro Eq;apply Free;rewrite <-Eq;exact Valid|exact Low]. }
assert(Tr:rollback_tree pre nodes root bits cap live tag).
{ apply(rollback_tree_transfer s pre nodes nodes root bits cap live tag Tree);intros i off Val Low;split;[exact(Field i off Val Low)|rewrite Dom;auto]. }
assert(Pr:insertion_parent live tag(recorded_edge pre nodes)root d p n).
{ destruct Par as [R|(VP & Cut & Edge)];[left;exact R|right;split;[exact VP|split;[exact Cut|]]].
unfold recorded_edge,node_link in *;rewrite(Field p 8 VP ltac:(reflexivity)),(Field p 16 VP ltac:(reflexivity));exact Edge. }
assert(Stage:staged_leaf_index pre tab nodes order root(n2w size)pos next cap live tag).
{ split;[exact(unused_leaf_header_slot entry z tab next size stride keys nodes order pos cap (Word value) _ M eq_refl eq_refl Head B Pos Lay Call 56 root ltac:(lia) ltac:(discriminate) ltac:(discriminate) Root)|split;[exact Tr|]].
split;[rewrite word_mul_n2w;exact Tag|split;[exact Back|]].
intros j J;change(w2n j<w2n count) in J;destruct(N.lt_ge_cases(w2n j)(w2n pos)) as [Prior|Last].
- destruct(Index j Prior) as (oldleaf & E & Valid);exists oldleaf;split;[change(memory pre) with (memory z);rewrite(Entries j Prior);exact E|left;exact Valid].
- assert(Eq:j=pos) by(apply word_eq_w2n;lia);subst j;exists next;split;[exact E1|right;reflexivity]. }
pose proof(leaf_extends_terminal_values entry z tab next size stride keys nodes order pos cap value (ValWord next) owns M eq_refl eq_refl Head B Pos Lay ltac:(rewrite <-word_mul_n2w;exact Rows) New Call) as More.
change(allocated_terminals pre nodes (n2w(size*8)) ni owns) in More;rewrite <-word_mul_n2w in More.
pose proof Lay as(_ & KL & KR & _ & Width & _).
assert(Hp2:heap_ptr_at pre heap) by(change(heap_ptr_at z heap);unfold heap_ptr_at;rewrite Gl;exact Hp).
destruct(N.eq_dec(w2n next)cap) as[Edge|Spare].
- assert(Fits:growth_fits cap stride /\allocated_growth_fits cap stride).
{ unfold growth_fits,allocated_growth_fits;split;intros j [->|[->| ->]];change(dimword 64) with 18446744073709551616;pose proof Ranges as(HL & NR & OR2);change(w2n heap_limit) with 2952790016 in OR2;nia. }
destruct(growing_splice_terminals pre fin tab heap keys nodes order root size pos next ni cap stride live tag p n d ret owns
(mapped_preserved _ _ _ _ Call M) ltac:(destruct Ranges as(_ & NR & _);lia) Layout Stage Pr
ltac:(apply bind_other;[discriminate|exact T]) ltac:(apply bind_other;[discriminate|exact Bit]) (bind_same _ _ _)
ltac:(apply bind_other;[discriminate|exact N]) ltac:(apply bind_other;[discriminate|exact P]) Next Hp2 Lim An Ao End ltac:(lia) B ltac:(lia) LZ NZ Free Sub Strict (proj1 Fits)(proj2 Fits) ltac:(lia) More Tail) as(ns & ord & Done & _ & _ & _ & _ & Node & _).
exists ns;split;[exact Node|exact Done].
- assert(S:leaf_array_layout pre tab ni size stride keys nodes order count cap)
by(apply next_leaf_layout;[exact Layout|lia]).
assert(H:unused_node_header pre tab ni(n2w cap)) by(intros off w Cases;apply Next;destruct Cases as [Eq|[Eq|Eq]];auto).
assert(Code:code pre=guest_table) by exact(proj1(mapped_preserved _ _ _ _ Call M)).
assert(BP:w2n p<=cap) by(destruct Par as[(-> & _)|(Valid & _)];[apply N.le_0_l|exact(Bounds p Valid)]).
assert(Tp:has_word pre(strlit "t")tab) by(apply bind_other;[discriminate|exact T]).
assert(Dp:has_word pre(strlit "d")d) by(apply bind_other;[discriminate|exact Bit]).
assert(Np:has_word pre(strlit "n")n) by(apply bind_other;[discriminate|exact N]).
assert(Pp:has_word pre(strlit "p")p) by(apply bind_other;[discriminate|exact P]).
pose proof(internal_relink_layout pre fin tab keys nodes order count size stride cap ni next n p d ret
(conj Layout Next) ltac:(lia) B (Bounds n Sub) BP Code Tp Dp (bind_same _ _ _) Np Pp Tail) as(( _ & _ & _ & _ & _ & _ & _ & _ & Ns & _) & _).
exists nodes;split;[exact Ns|].
exact(spare_splice_terminals pre fin tab nodes order keys size stride cap root count ni next n p d live tag ret owns S Tr B
ltac:(intro I;specialize(Before ni I);lia) Sub Pr Strict H Code Dp Tp (bind_same _ _ _) Np Pp More Tail).
Qed.
End Qz833.

Module Qz834.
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
Import Qz55b Qz5b1.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz1a0 Qz19b Qz96 Qz9b Qz9c Qz9d Qz99 Qzc7 Qz8a Qz19d Qz199 Qzb4 Qz197 Qz22 Qz136 Qz1b8 Qzfe Qzd5.
Import Qz19c Qzd6 Qz1b6 Qz1b9.
Import Qz1ba.
Import Qz1bb Qz1b7.
Import Qz1bc Qz195 Qz19a.
Import Qz1bd.
Import Qz1be Qz1bf.
Import Qz1f.

Import Qz522 Qz515 Qz537 Qz538.
Import Qz53c Qz541.
Import Qz198 Qz52e.
Import Qz55c Qz55d Qz55e.
Import Qz55f.
Import Qz53d Qz560.
Import Qz56f Qz564 Qz566 Qz570 Qz568 Qz569.
Import alignment.
Import Qz559 Qz5a2 Qz595 Qz591 Qz598 Qz54c Qz546 Qz55a Qz5a6 Qz57c Qz592 Qz587 Qz582.

Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qz561 Qz540 Qz523 Qz51f Qz524 Qz1c0.
Import Qz562.

Import Parameters.

Import Qz5b2.

Open Scope N_scope.
Local Opaque evaluate guest_table.



Import Qz583 Qz57f Qz1b3 Qza0 Qz7f Qz54d Qz1c1 Qz7a.
Import Qz5b3.
Import Qz5b4 Qz5b6.

Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qz59a Qz1b0 Qz1c3 Qz5a0.

Import Qz5b7.

Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qz5a1 Qz534 Qz192 Qz1ad.

Import Qz5be.
Import Qz5bd.
Import Qz80c Qz80d.
Import Qz833 Qz82e Qz82c.
Definition owned_terminal_table {F}(s:state 64 F) tab bits owns:=exists nodes next,
leaf_table_slot s tab 40 nodes /\leaf_table_slot s tab 64 next /\allocated_terminals s nodes bits next owns.
Theorem search_terminal_values {F} (s t:state 64 F) tab heap keys nodes order pos size stride cap root next d live tag value key side leaf ret owns:
let ni:=(next+n2w 1)%w in let count:=(pos+n2w 1)%w in let bits:=(n2w size*n2w 8)%w in let stored:=fun i=>slot_address keys i stride in
insertion_table_layout s tab keys nodes order pos size stride cap ->
indexed_rollback_table s tab nodes order root(n2w size)pos cap live tag ->
node_header s tab(n2w 0)next cap stride ->0<w2n next ->w2n next<=cap ->w2n pos<cap ->
2<=cap ->heap_ptr_at s heap ->w2n heap<=w2n heap_limit ->sourceBase<=w2n keys ->aligned 3 nodes ->aligned 3 order ->w2n order+(cap+1)*8<=w2n heap ->
(forall i,live i ->0<w2n i<w2n next) ->mapped s ->has_word s(strlit "t")tab ->has_word s(strlit "d")d ->
has_word s(strlit "value")value ->has_word s(strlit "key")key ->
w2n d<w2n bits ->tag leaf=bits ->partitioned_keys s nodes live tag stored bits ->shared_key_prefix s nodes live tag stored bits ->key_bit s key d=Some side ->key_bit s(stored leaf)d=Some(negb side) ->
(forall q,w2n q<w2n d ->key_bit s key q=key_bit s(stored leaf)q) ->
lookup_path(lookup_next s nodes key tag)(fun j=>j=n2w 0 \/tag j=bits)root leaf ->
allocated_terminals s nodes bits next owns ->owns value ->
evaluate(insertion_setup insertion_allocations,s)=(Some(panSem.Return ret),t) ->
owned_terminal_table t tab bits owns.
Proof.
intros ni count bits stored Lay Index Head Nonzero Room Pos Min Hp Lim Base An Ao End Before M T D V Key Cut Leaf Parts Prefix Query Opp Earlier Path Rows New Run.
pose proof Index as ((Lo & NR & OR) & _ & _ & _ & [ND NV] & _ & [RD RV] & (Tree & Top & _) & _).
pose proof Lay as (_ & KL & KR & _ & W & _);change(w2n heap_limit) with 2952790016 in OR.
assert(NZ:forall i,live i ->i<>n2w 0) by(intros i L Eq;specialize(Before i L);rewrite Eq in Before;change(0<0<w2n next) in Before;lia).
destruct(insertion_setup_strict s t insertion_allocations nodes root bits live tag d key stored leaf ret NZ Tree Top D Cut Key Leaf Parts ltac:(rewrite Query,Opp;destruct side;discriminate) Path
(header_read_at s tab 40 nodes T ND NV)(header_read_at s tab 56 root T RD RV) Run) as (u & fin & (i & p & I & L & P & Par & Strict & Located) & Fr & Loc & Tail & Final).
assert(Tu:has_word u(strlit "t")tab) by(unfold has_word;rewrite(Loc(strlit "t")eq_refl ltac:(discriminate) ltac:(discriminate) ltac:(discriminate));exact T).
assert(Du:has_word u(strlit "d")d) by(unfold has_word;rewrite(Loc(strlit "d")eq_refl ltac:(discriminate) ltac:(discriminate) ltac:(discriminate));exact D).
assert(Vu:has_word u(strlit "value")value) by(unfold has_word;rewrite(Loc(strlit "value")eq_refl ltac:(discriminate) ltac:(discriminate) ltac:(discriminate));exact V).
assert(Post:owned_terminal_table fin tab bits owns).
{ assert(Result:leaf_table_slot fin tab 64 (ni+n2w 1)%w /\exists ns,leaf_table_slot fin tab 40 ns /\allocated_terminals fin ns bits (ni+n2w 1)%w owns).
{ apply(pair_preserves_terminal_values u fin tab heap keys nodes order pos size stride cap root next i p d live tag value ret owns);try assumption;try lia.
all:first [change(insertion_table_layout(state_frame u)tab keys nodes order pos size stride cap)|change(indexed_rollback_table(state_frame u)tab nodes order root(n2w size)pos cap live tag)|change(node_header(state_frame u)tab(n2w 0)next cap stride)|change(insertion_parent live tag(recorded_edge(state_frame u)nodes)root d p i)|change(mapped(state_frame u))|change(heap_ptr_at(state_frame u)heap)|change(allocated_terminals(state_frame u) nodes bits next owns)];rewrite Fr;assumption. }
destruct Result as(Next & ns & Slot & Keep);exists ns,(ni+n2w 1)%w;auto. }
change(owned_terminal_table(state_frame t)tab bits owns);rewrite <-Final;exact Post.
Qed.
End Qz834.

Module Qz835.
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
Import Qzf Qzd Qzb Qz8a Qzb0 Qz1e Qza1 Qza2 Qz8e Qz3c6 Qz9b Qz2e9 Qz9c Qz96 Qz19b Qz3cf Qz7b2 Qzc0 Qz197 Qz9d Qz1a0.

Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qz1d0 Qz1dd Qz209 Qz7d2 Qz7d8 Qz7b0 Qz7d6 Qz7ca Qz7ad Qz15.

Import Qz7da Qz7d9 Qz7b1.
Import Qz1e3 Qz7db Qz7ee Qz7ef Qz7e9 Qz5bd Qz19f Qz1c0 Qz1b6 Qz1a0.
Import Qz7f0 Qz7f2 Qz7f1 Qza0.
Import Qz7f3 Qz51e Qz5da Qz432.
Import Qz5bf Qz5be Qz55b.
Import alignment.
Import Qz7f4 Qz7f5 Qz382.
Import Qz5c9.
Import Qz7f6 Qz5c7.

Import Qz7fc Qz7fb.

Import Qz7fd Qz802.
Import Qz1bd.

Import Qz524 Qz525 Qz195.
Import Qz198 Qz82b Qz1b9.
Import Qz82c Qz821 Qz561 Qz806 Qz1b5 Qz1ae Qz19e Qz1b6 Qz1bf Qz19c Qz53d Qz12c.
Import Qz53c Qz541 Qz522 Qz515 Qz1b7 Qz191.
Import Qzc4 Qz594 Qz593 Qz820 Qz1c3.
Theorem hit_preserves_terminal_values {F}(s t:state 64 F) (nodes order:word 64) cap idx value ret bits next owns:
w2n nodes+(cap+1)*32<=w2n order ->w2n next<=cap+1 ->w2n idx<=cap ->
eval s(table_arg 40)=Some(ValWord nodes) ->has_word s(strlit "leaf")idx ->
has_word s(strlit "value")value ->allocated_terminals s nodes bits next owns ->owns value ->
evaluate(update_existing,s)=(Some(panSem.Return ret),t) ->allocated_terminals t nodes bits next owns.
Proof.
intros Room Bound Ix Nodes Leaf V Rows New Run.
change(evaluate(Seq(Store existing_value_address (Var Local(strlit "value")))
(panLang.Return(panLang.Const(n2w 0))),s)=(Some(panSem.Return ret),t)) in Run.
destruct(return_after_store _ _ _ _ _ _ Run) as(u & Write & Done).
rewrite evaluate_eqn in Done;cbn [evaluate_body eval] in Done;destruct(_<=?_) in Done;[injection Done as _ <-|discriminate Done].
assert(A:eval s existing_value_address=Some(ValWord(node_field_word nodes idx(n2w 8)))).
{ unfold existing_value_address;cbn [eval extra.OPT_MMAP];rewrite Nodes,Leaf;reflexivity. }
destruct(stored_scalar s u existing_value_address (Var Local(strlit "value")) _ (Word value) A V Write) as(_ & Written & Old).
change(allocated_terminals u nodes bits next owns);intros i v I Tag Val;unfold node_link in *.
destruct(decide(node_field_word nodes i(n2w 8)=node_field_word nodes idx(n2w 8))) as[Eq|Diff].
- rewrite Eq,Written in Val;injection Val as <-;exact New.
- apply(Rows i v I);unfold node_link.
+ rewrite <-Old;[exact Tag|]. intro E.
destruct(node_address_unique nodes order cap i idx 24 8 Room ltac:(lia) Ix ltac:(lia) ltac:(lia) E);discriminate.
+ rewrite <-Old by exact Diff;exact Val.
Qed.
End Qz835.

Module Qz836.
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
Import Qz55b Qz5b1.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz1a0 Qz19b Qz96 Qz9b Qz9c Qz9d Qz99 Qzc7 Qz8a Qz19d Qz199 Qzb4 Qz197 Qz22 Qz136 Qz1b8 Qzfe Qzd5.
Import Qz19c Qzd6 Qz1b6 Qz1b9.
Import Qz1ba.
Import Qz1bb Qz1b7.
Import Qz1bc Qz195 Qz19a.
Import Qz1bd.
Import Qz1be Qz1bf.
Import Qz1f.

Import Qz522 Qz515 Qz537 Qz538.
Import Qz53c Qz541.
Import Qz198 Qz52e.
Import Qz55c Qz55d Qz55e.
Import Qz55f.
Import Qz53d Qz560.
Import Qz56f Qz564 Qz566 Qz570 Qz568 Qz569.
Import alignment.
Import Qz559 Qz5a2 Qz595 Qz591 Qz598 Qz54c Qz546 Qz55a Qz5a6 Qz57c Qz592 Qz587 Qz582.

Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qz561 Qz540 Qz523 Qz51f Qz524 Qz1c0.
Import Qz562.

Import Parameters.

Import Qz5b2.

Open Scope N_scope.
Local Opaque evaluate guest_table.



Import Qz583 Qz57f Qz1b3 Qza0 Qz7f Qz54d Qz1c1 Qz7a.
Import Qz5b3.
Import Qz5b4 Qz5b6.

Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qz59a Qz1b0 Qz1c3 Qz5a0.

Import Qz5b7.

Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qz5a1 Qz534 Qz192 Qz1ad.

Import Qz5be.
Import Qz5bd.
Import Qz80c Qz80d.
Import Qz833 Qz82e Qz82c.
Import Qz834 Qz835.
Theorem comparison_terminal_values {F} (s t:state 64 F) tab heap keys nodes order pos size stride cap root next live tag value key leaf ret owns:
let stored:=fun i=>slot_address keys i stride in let bits:=(n2w size*n2w 8)%w in
insertion_table_layout s tab keys nodes order pos size stride cap ->routed_index s tab nodes order root size pos cap live tag stored ->
node_header s tab(n2w 0)next cap stride ->0<w2n next ->w2n next<=cap ->w2n pos<cap ->
2<=cap ->heap_ptr_at s heap ->w2n heap<=w2n heap_limit ->sourceBase<=w2n keys ->aligned 3 nodes ->aligned 3 order ->w2n order+(cap+1)*8<=w2n heap ->
(forall i,live i ->0<w2n i<w2n next) ->mapped s ->has_word s(strlit "t")tab ->
has_word s(strlit "value")value ->has_word s(strlit "key")key ->
has_word s(strlit "klen")(n2w size) ->table_key_width size ->has_word s(strlit "leaf")leaf ->live leaf ->tag leaf=bits ->
eval s existing_key_address=Some(ValWord(stored leaf)) ->lookup_path(lookup_next s nodes key tag)(fun j=>j=n2w 0 \/tag j=bits)root leaf ->
allocated_terminals s nodes bits next owns ->owns value ->
evaluate(set_comparison,s)=(Some(panSem.Return ret),t) ->owned_terminal_table t tab bits owns.
Proof.
intros stored bits Lay Routed Head Nonzero Room Pos Min Hp Lim Base An Ao End Before M T V Key Len Width Leaf Live Tag A Path Rows NewValue Run.
destruct(table_key_prefix_path s t (stored leaf)key size ret M Key A Len Width Run) as [(f & w & fin & Ne & Up & Frame)|(f & g & d & fin & side & Small & Side & Opp & Earlier & New & Frame)].
- lazymatch type of Up with evaluate(_,?st)=_=>set(pre:=st) in Up end.
pose proof(Before leaf Live) as LL.
assert(Tp:has_word pre(strlit "t")tab) by(unfold pre,has_word;cbn [set_clock set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact T).
assert(Lp:has_word pre(strlit "leaf")leaf) by(unfold pre,has_word;cbn [set_clock set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Leaf).
assert(Vp:has_word pre(strlit "value")value) by(unfold pre,has_word;cbn [set_clock set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact V).
destruct(existing_fresh_layout pre fin tab keys nodes order pos size stride cap next leaf (Word value) ret (conj Lay Head) ltac:(lia) Tp Lp Vp Up) as(Layout & Header).
pose proof Layout as(_ & _ & _ & _ & _ & _ & _ & _ & Ns & _).
pose proof Lay as((_ & NR & _) & _ & _ & _ & _ & _ & _ & _ & Os & _).
change(owned_terminal_table(state_frame t)tab bits owns);rewrite Frame.
exists nodes,next;split;[exact Ns|split;[apply Header;right;left;reflexivity|]].
exact(hit_preserves_terminal_values pre fin nodes order cap leaf value ret bits next owns NR ltac:(lia) ltac:(lia)
(header_read_at pre tab 40 nodes Tp (proj1 Os)(proj2 Os)) Lp Vp Rows NewValue Up).
- lazymatch type of New with evaluate(_,?st)=_=>set(pre:=st) in New end.
destruct Routed as (Index & Part & Prefix).
assert(Cut:w2n d<w2n bits) by(unfold bits;rewrite word_mul_n2w,w2n_n2w,N.mod_small;[exact Small|exact(proj2(table_key_width_fits _ Width))]).
assert(Tu:has_word pre(strlit "t")tab) by(unfold pre,has_word;cbn [set_clock set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact T).
assert(Ku:has_word pre(strlit "key")key) by(unfold pre,has_word;cbn [set_clock set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Key).
assert(Vu:has_word pre(strlit "value")value) by(unfold pre,has_word;cbn [set_clock set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact V).
assert(Du:has_word pre(strlit "d")d) by apply bind_same.
change(owned_terminal_table(state_frame t)tab bits owns);rewrite Frame.
exact(search_terminal_values pre fin tab heap keys nodes order pos size stride cap root next d live tag value key side leaf ret owns Lay Index Head Nonzero Room Pos Min Hp Lim Base An Ao End Before M Tu Du Vu Ku Cut Tag
ltac:(rewrite word_mul_n2w;exact Part) ltac:(rewrite word_mul_n2w;exact Prefix) Side Opp Earlier Path Rows NewValue New).
Qed.
End Qz836.

Module Qz837.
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
Import Qz55b Qz5b1.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz1a0 Qz19b Qz96 Qz9b Qz9c Qz9d Qz99 Qzc7 Qz8a Qz19d Qz199 Qzb4 Qz197 Qz22 Qz136 Qz1b8 Qzfe Qzd5.
Import Qz19c Qzd6 Qz1b6 Qz1b9.
Import Qz1ba.
Import Qz1bb Qz1b7.
Import Qz1bc Qz195 Qz19a.
Import Qz1bd.
Import Qz1be Qz1bf.
Import Qz1f.

Import Qz522 Qz515 Qz537 Qz538.
Import Qz53c Qz541.
Import Qz198 Qz52e.
Import Qz55c Qz55d Qz55e.
Import Qz55f.
Import Qz53d Qz560.
Import Qz56f Qz564 Qz566 Qz570 Qz568 Qz569.
Import alignment.
Import Qz559 Qz5a2 Qz595 Qz591 Qz598 Qz54c Qz546 Qz55a Qz5a6 Qz57c Qz592 Qz587 Qz582.

Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qz561 Qz540 Qz523 Qz51f Qz524 Qz1c0.
Import Qz562.

Import Parameters.

Import Qz5b2.

Open Scope N_scope.
Local Opaque evaluate guest_table.



Import Qz583 Qz57f Qz1b3 Qza0 Qz7f Qz54d Qz1c1 Qz7a.
Import Qz5b3.
Import Qz5b4 Qz5b6.

Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qz59a Qz1b0 Qz1c3 Qz5a0.

Import Qz5b7.

Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qz5a1 Qz534 Qz192 Qz1ad.

Import Qz5be.
Import Qz5bd.
Import Qz80c Qz80d.
Import Qz833 Qz82e Qz82c.
Import Qz834 Qz836.
Theorem setter_terminal_values {F} (s t:state 64 F) tab heap keys nodes order pos size stride cap next value key ret owns:
ready_routed_table s tab keys nodes order size stride cap pos next ->0<w2n next ->w2n next<=cap ->w2n pos<cap ->
2<=cap ->heap_ptr_at s heap ->w2n heap<=w2n heap_limit ->sourceBase<=w2n keys ->aligned 3 nodes ->aligned 3 order ->w2n order+(cap+1)*8<=w2n heap ->
mapped s ->has_word s(strlit "t")tab ->
has_word s(strlit "value")value ->has_word s(strlit "key")key ->
table_key_width size ->allocated_terminals s nodes (n2w size*n2w 8)%w next owns ->owns value ->evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
owned_terminal_table t tab (n2w size*n2w 8)%w owns.
Proof.
intros ((Lay & Head) & root & live & tag & Routed & Before) Nonzero Room Pos Min Hp Limit Base An Ao BeforeEnd M T V K Width Rows New Run.
set(stored:=fun i=>slot_address keys i stride) in *.
pose proof Routed as ((R & _ & Len & _ & Ns & _ & Root & (Tree & Top & _) & _) & _).
pose proof Lay as (_ & _ & _ & _ & _ & _ & Str & Ks & _).
destruct(returned_decl _ _ _ _ _ _ _ Run) as (len & last1 & Read & R1 & ->).
change(eval s (table_arg 0)=Some len) in Read;rewrite(header_read_at _ _ _ _ T (proj1 Len) (proj2 Len)) in Read;injection Read as <-.
destruct(returned_decl _ _ _ _ _ _ _ R1) as (str & last2 & ReadS & R2 & ->).
assert(T1:has_word (set_var(strlit "klen")(ValWord(n2w size))s)(strlit "t")tab) by(apply bind_other;[discriminate|exact T]).
change(eval(set_var(strlit "klen")(ValWord(n2w size))s)(table_arg 8)=Some str) in ReadS.
rewrite(header_read_at _ _ _ _ T1 (proj1 Str)(proj2 Str)) in ReadS;injection ReadS as <-.
lazymatch type of R2 with evaluate(_,?st)=_=>set(before:=st) in * end.
assert (Tb:has_word before (strlit "t") tab) by (unfold before,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact T).
destruct(returned_bind_state _ _ _ _ _ _ _ _ R2) as (vs & b & ls & rt & val & z & u & A & L & Call & Tail & ->);clear Run R1 R2.
assert(Kb:has_word before(strlit "key")key) by(unfold before,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact K).
cbn [extra.OPT_MMAP eval] in A;rewrite Tb,Kb in A;injection A as <-.
assert (Fn:FLOOKUP guest_table(strlit "htab_find_leaf")=Some([(strlit "t",One);(strlit "key",One)],(function_body guestFn_htab_find_leaf,One))) by (vm_compute;reflexivity).
unfold lookup_code in L;change(code before) with (code s) in L;rewrite (proj1 M),Fn in L;destruct(_ && _)%bool in L;[|discriminate L].
injection L as B LS RT;subst b ls rt.
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st) in * end.
destruct(lookup_routed_result entry z tab(n2w size)nodes root live tag key val eq_refl eq_refl Len Ns Root Tree Top Call) as (leaf & -> & Valid & Path).
destruct(lookup_terminal_result entry z tab(n2w size)nodes root live tag _ eq_refl Len Ns Root Tree Top Call) as (other & Eq & _ & Terminal);injection Eq as <-.
assert(NZ:leaf<>n2w 0) by(intro Eq;pose proof(Before leaf Valid) as B;rewrite Eq in B;change(0<0<w2n next) in B;lia).
destruct Terminal as [Zero|Tag];[contradiction|].
pose proof(leaf_preserves_frame entry z _ (proj1 M) Call) as Frame.
destruct(returned_decl _ _ _ _ _ _ _ Tail) as (keyptr & last & KR & End & ->).
lazymatch type of KR with eval ?q _=_=>set(lookup_end:=q) in * end.
assert(Tl:has_word lookup_end(strlit "t")tab) by(unfold lookup_end,before,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact T).
assert(KSlot:leaf_table_slot lookup_end tab 32 keys) by(change(leaf_table_slot(state_frame z)tab 32 keys);rewrite Frame;exact Ks).
change(eval lookup_end(table_arg 32)=Some keyptr) in KR;rewrite(header_read_at _ _ _ _ Tl(proj1 KSlot)(proj2 KSlot)) in KR;injection KR as <-.
lazymatch type of End with evaluate(_,?st)=_=>set(st0:=st) in * end.
assert(F0:state_frame st0=state_frame s) by exact Frame.
assert(L:has_word st0(strlit "leaf")leaf) by(unfold st0,lookup_end,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
change(evaluate(Seq(If zero_leaf_guard first_insert_arm panLang.Skip)set_comparison,st0)=(Some(panSem.Return ret),last)) in End.
rewrite evaluate_eqn in End;cbn [evaluate_body] in End;rewrite fix_clock_evaluate,(evaluate_eqn (If _ _ _)) in End;cbn [evaluate_body] in End.
assert (Z:eval st0 zero_leaf_guard=Some(ValWord(n2w 0))).
{ cbn [zero_leaf_guard eval];rewrite L;cbn [ValWord word_cmp];destruct(bool_decide(leaf=n2w 0)) eqn:Q;[apply bool_decide_spec in Q;contradiction|reflexivity]. }
rewrite Z in End;change (negb(bool_decide((n2w 0:word 64)=n2w 0))) with false in End.
rewrite(evaluate_eqn panLang.Skip) in End;cbn [evaluate_body] in End.
assert(Adr:eval st0 existing_key_address=Some(ValWord(stored leaf))).
{ unfold existing_key_address,st0,lookup_end,before;cbn [eval extra.OPT_MMAP set_var set_locals locals];rewrite !FLOOKUP_UPDATE.
change(Some(ValWord(keys+(leaf*n2w stride+n2w 0))%w)=Some(ValWord(slot_address keys leaf stride))).
unfold slot_address,byte_offset;rewrite(proj1 WORD_ADD_0),<-(n2w_w2n leaf) at 1;rewrite word_mul_n2w;reflexivity. }
change(owned_terminal_table last tab (n2w size*n2w 8)%w owns).
apply(comparison_terminal_values st0 last tab heap keys nodes order pos size stride cap root next live tag value key leaf ret owns).
- change(insertion_table_layout(state_frame st0)tab keys nodes order pos size stride cap);rewrite F0;exact Lay.
- exact(routed_index_frame s st0 _ _ _ _ _ _ _ _ _ _ F0 Routed).
- change(node_header(state_frame st0)tab(n2w 0)next cap stride);rewrite F0;exact Head.
- exact Nonzero.
- exact Room.
- exact Pos.
- exact Min.
- change(heap_ptr_at(state_frame st0)heap);rewrite F0;exact Hp.
- exact Limit.
- exact Base.
- exact An.
- exact Ao.
- exact BeforeEnd.
- exact Before.
- exact(mapped_preserved _ entry _ _ Call M).
- unfold st0,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Tl.
- unfold has_word,st0,lookup_end,before;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact V.
- unfold st0,lookup_end,before,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact K.
- unfold st0,lookup_end,before,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity.
- exact Width.
- exact L.
- exact Valid.
- exact Tag.
- exact Adr.
- change(lookup_path(lookup_next(state_frame st0)nodes key tag)(fun j=>j=n2w 0 \/tag j=(n2w size*n2w 8)%w)root leaf);rewrite F0;exact Path.
- change(allocated_terminals(state_frame st0)nodes (n2w size*n2w 8)%w next owns);rewrite F0;exact Rows.
- exact New.
- exact End.
Qed.
End Qz837.

Module Qz838.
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
Import Qzf Qzd Qzb Qz8a Qzb0 Qz1e Qza1 Qza2 Qz8e Qz3c6 Qz9b Qz2e9 Qz9c Qz96 Qz19b Qz3cf Qz7b2 Qzc0 Qz197 Qz9d Qz1a0.

Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qz1d0 Qz1dd Qz209 Qz7d2 Qz7d8 Qz7b0 Qz7d6 Qz7ca Qz7ad Qz15.

Import Qz7da Qz7d9 Qz7b1.
Import Qz1e3 Qz7db Qz7ee Qz7ef Qz7e9 Qz5bd Qz19f Qz1c0 Qz1b6 Qz1a0.
Import Qz7f0 Qz7f2 Qz7f1 Qza0.
Import Qz7f3 Qz51e Qz5da Qz432.
Import Qz5bf Qz5be Qz55b.
Import alignment.
Import Qz7f4 Qz7f5 Qz382.
Import Qz5c9.
Import Qz7f6 Qz525 Qz5c7.

Import Qz7fc Qz7fb.

Import Qz7fd Qz802.
Local Abbreviation union_body := (function_body guestFn_htab_union_into).
Local Abbreviation setter := (function_body guestFn_htab_set).
Import Qz803 Qz81b Qz819 Qz818 Qz80b.
Import Qz1bf.
Import Qz821 Qz82c Qz834 Qz837 Qz81f Qz1bd Qz82b.
Lemma owned_table_records {F}(s:state 64 F) tab ns next bits owns:
leaf_table_slot s tab 40 ns ->leaf_table_slot s tab 64 next ->
owned_terminal_table s tab bits owns ->allocated_terminals s ns bits next owns.
Proof.
intros [_ N] [_ H] (other & bound & [_ A] & [_ B] & Rows).
rewrite N in A;rewrite H in B;injection A as <-;injection B as <-;exact Rows.
Qed.

Lemma live_outer_values {F}(s:state 64 F) tab hp size stride P owns:
owned_heap_table s hp tab size stride P ->owned_terminal_table s tab (n2w size*n2w 8)%w owns ->
outer_values s tab owns.
Proof.
intros(ks & ns & ord & half & pos & next & Sep & Ready & _) Rows;right.
pose proof Ready as(((_ & _ & _ & _ & _ & _ & _ & _ & Ns & _) & Head) & _).
apply(routed_terminal_values s tab ks ns ord size stride (2*half) pos next owns Ready).
rewrite <-word_mul_n2w;apply(owned_table_records s tab ns next _ owns Ns);[apply Head;right;left;reflexivity|exact Rows].
Qed.

Theorem publish_terminal_pointer {F}(s t:state 64 F) tab heap size stride segments key value ret owns:
(empty_owned_table s heap tab size stride segments \/
(owned_heap_table s heap tab size stride (separated_segments segments tab stride) /\
owned_terminal_table s tab (n2w size*n2w 8)%w owns)) ->
heap_ptr_at s heap ->w2n heap<=w2n heap_limit ->sourceBase<=w2n tab ->
mapped s ->has_word s(strlit "t")tab ->has_word s(strlit "key")key ->has_word s(strlit "value")value ->
table_key_width size ->owns value ->
evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
owned_terminal_table t tab (n2w size*n2w 8)%w owns.
Proof.
intros[Empty|(Table & Rows)] Hp Limit Base M T K V Width New Run.
- destruct Empty as(ks & ns & ord & half & Lay & Head & Empty & Min & _).
set(cap:=2*half) in *.
destruct(empty_table_set_ready s t tab(n2w 1)size stride ks ns ord(n2w 0)cap (Word value) ret M T V Empty Head
ltac:(change(1<=cap);unfold cap;lia) ltac:(change(0<cap);unfold cap;lia) Lay Run) as(_ & Layout & Done & _).
pose proof(empty_table_set_value s t tab(n2w 1)size stride ks ns ord(n2w 0)cap (Word value) ret M T V Empty Head
ltac:(change(1<=cap);unfold cap;lia) ltac:(change(0<cap);unfold cap;lia) Lay Run) as Stored.
destruct Layout as(_ & _ & _ & _ & _ & _ & _ & _ & Ns & _).
exists ns,(n2w 2);split;[exact Ns|split;[apply Done;right;left;reflexivity|]].
intros i v I Tag Val;change(0<w2n i<2) in I;assert(E:i=n2w 1) by(apply word_eq_w2n;change(w2n i=1);lia).
subst i;unfold node_link in Val;rewrite Stored in Val;injection Val as <-;exact New.
- destruct Table as(ks & ns & ord & half & pos & next & Sep & Ready & Nx & Twice & Min & Ak & An & Ao & End).
pose proof Ready as((( _ & Floor & _ & _ & _ & _ & _ & _ & Ns & _) & Head) & _).
exact(setter_terminal_values s t tab heap ks ns ord pos size stride (2*half) next value key ret owns
Ready ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) Hp Limit ltac:(lia) An Ao End M T V K Width
(owned_table_records s tab ns next _ owns Ns (Head 64 next (or_intror(or_introl eq_refl))) Rows) New Run).
Qed.
End Qz838.

Module Qz839.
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
Import Qzf Qzd Qzb Qz8a Qzb0 Qz1e Qza1 Qza2 Qz8e Qz3c6 Qz9b Qz2e9 Qz9c Qz96 Qz19b Qz3cf Qz7b2 Qzc0 Qz197 Qz9d Qz1a0.

Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qz1d0 Qz1dd Qz209 Qz7d2 Qz7d8 Qz7b0 Qz7d6 Qz7ca Qz7ad Qz15.

Import Qz7da Qz7d9 Qz7b1.
Import Qz1e3 Qz7db Qz7ee Qz7ef Qz7e9 Qz5bd Qz19f Qz1c0 Qz1b6 Qz1a0.
Import Qz7f0 Qz7f2 Qz7f1 Qza0.
Import Qz7f3 Qz51e Qz5da Qz432.
Import Qz5bf Qz5be Qz55b.
Import alignment.
Import Qz7f4 Qz7f5 Qz382.
Import Qz5c9.
Import Qz7f6 Qz525 Qz5c7.

Import Qz7fc Qz7fb.

Import Qz7fd Qz802.
Local Abbreviation union_body := (function_body guestFn_htab_union_into).
Local Abbreviation setter := (function_body guestFn_htab_set).
Import Qz803 Qz81b Qz819 Qz818 Qz80b.
Import Qz81c Qz81f Qz7fe.
Section UnionLifecycle.
Context {F:Type} (initial start:state 64 F) (src dst:word 64)(size stride lanes:N)
(owns:word 64 ->N ->Prop).


Hypothesis M:mapped initial.
Hypothesis Reach:reached Qz15.entry_call initial union_body start.
Hypothesis Src:has_word start(strlit "src")src.
Hypothesis Dst:has_word start(strlit "dst")dst.
Hypothesis Base:sourceBase<=w2n dst.
Hypothesis Width:table_key_width size.
Hypothesis Str:stride=8*lanes.






End UnionLifecycle.
End Qz839.

Module Qz83a.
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
Import Qzf Qzd Qzb Qz8a Qzb0 Qz1e Qza1 Qza2 Qz8e Qz3c6 Qz9b Qz2e9 Qz9c Qz96 Qz19b Qz3cf Qz7b2 Qzc0 Qz197 Qz9d Qz1a0.

Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qz1d0 Qz1dd Qz209 Qz7d2 Qz7d8 Qz7b0 Qz7d6 Qz7ca Qz7ad Qz15.

Import Qz7da Qz7d9 Qz7b1.
Import Qz1e3 Qz7db Qz7ee Qz7ef Qz7e9 Qz5bd Qz19f Qz1c0 Qz1b6 Qz1a0.
Import Qz7f0 Qz7f2 Qz7f1 Qza0.
Import Qz7f3 Qz51e Qz5da Qz432.
Import Qz5bf Qz5be Qz55b.
Import alignment.
Import Qz7f4 Qz7f5 Qz382.
Import Qz5c9.
Import Qz7f6 Qz525 Qz5c7.

Import Qz7fc Qz7fb.

Import Qz7fd Qz802.
Local Abbreviation union_body := (function_body guestFn_htab_union_into).
Local Abbreviation setter := (function_body guestFn_htab_set).
Import Qz803 Qz81b Qz819 Qz818 Qz80b.
Import Qz1bf.
Import Qz821 Qz837 Qz81f Qz1bd Qz82b.
Import Qz838 Qz839 Qz834 Qz82c.



Lemma terminal_table_mono {F}(s:state 64 F) tab bits (P Q:word 64 ->Prop):
(forall ptr,P ptr ->Q ptr) ->owned_terminal_table s tab bits P ->owned_terminal_table s tab bits Q.
Proof.
intros Move(ns & next & N & H & Rows);exists ns,next;split;[exact N|split;[exact H|]].
intros i v I Tag Value;apply Move;exact(Rows i v I Tag Value).
Qed.
End Qz83a.

Module Qz83b.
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
Import Qzf Qzd Qzb Qz8a Qzb0 Qz1e Qza1 Qza2 Qz8e Qz3c6 Qz9b Qz2e9 Qz9c Qz96 Qz19b Qz3cf Qz7b2 Qzc0 Qz197 Qz9d Qz1a0.

Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qz1d0 Qz1dd Qz209 Qz7d2 Qz7d8 Qz7b0 Qz7d6 Qz7ca Qz7ad Qz15.

Import Qz7da Qz7d9 Qz7b1.
Import Qz1e3 Qz7db Qz7ee Qz7ef Qz7e9 Qz5bd Qz19f Qz1c0 Qz1b6 Qz1a0.
Import Qz7f0 Qz7f2 Qz7f1 Qza0.
Import Qz7f3 Qz51e Qz5da Qz432.
Import Qz5bf Qz5be Qz55b.
Import alignment.
Import Qz7f4 Qz7f5 Qz382.
Import Qz5c9.
Import Qz7f6 Qz525 Qz5c7.

Import Qz7fc Qz7fb.

Import Qz7fd Qz802.
Local Abbreviation union_body := (function_body guestFn_htab_union_into).
Local Abbreviation setter := (function_body guestFn_htab_set).
Import Qz803 Qz81b Qz819 Qz818 Qz80b.
Import Qz1bf.
Import Qz81f Qz51e.
Theorem construct_owned_destination {F}(s t:state 64 F) tab size stride half ret (owns:word 64 ->N ->Prop):
let cap:=2*half in mapped s ->heap_ptr_at s tab ->sourceBase<=w2n tab ->w2n tab<=w2n heap_limit ->
aligned 3 tab ->has_word s(strlit "key_len")(n2w size) ->has_word s(strlit "cap")(n2w cap) ->
1<=half ->(cap+1)*32<dimword 64 ->table_stride(n2w size)=n2w stride ->size<=stride ->
(cap+1)*stride<dimword 64 ->(forall b len,owns b len ->w2n b+len<=w2n tab) ->
evaluate(function_body guestFn_htab_new,s)=(Some(panSem.Return ret),t) ->
ret=ValWord tab /\exists stop,heap_ptr_at t stop /\aligned 3 stop /\
w2n tab<=w2n stop /\empty_owned_table t stop tab size stride owns.
Proof.
intros cap M Hp Base Limit A K C Min Fit Str Width Room Before Run.
assert(Cap:2<=cap) by(unfold cap;lia).
assert(Norm:N.max 2(w2n(n2w cap:word 64))=cap) by(rewrite w2n_n2w,N.mod_small,N.max_r by lia;reflexivity).
destruct(constructor_insert_layout s t tab size stride cap ret M Hp Base Limit ((proj1(aligned_iff 3 tab))A)
K C Cap Fit Str Width Room Run) as(Id & ks & ns & ord & Lay & Head & Empty).
pose proof(constructor_storage_frontier s t tab _ _ ret (proj1 M) Hp Limit K C ltac:(rewrite Norm;exact Fit) Run) as Storage.
rewrite Norm in Storage;destruct Storage as(k & n & o & stop & K0 & N0 & O0 & Ak & An & Ao & Ptr & Al & End).
pose proof Lay as((Low & NR & ORoom) & KF & KN & _ & _ & _ & _ & [_ Ks] & [_ Ns] & _ & [_ Os]).
rewrite Ks in K0;rewrite Ns in N0;rewrite Os in O0;injection K0 as <-;injection N0 as <-;injection O0 as <-.
split;[exact Id|exists stop;split;[exact Ptr|split;[exact Al|split;[lia|]]]].
exists ks,ns,ord,half;split;[exact Lay|split;[exact Head|split;[exact Empty|split;[exact Min|]]]].
split;[exact Ak|split;[exact An|split;[exact Ao|split;[exact End|]]]].
intros b len O;specialize(Before b len O);unfold table_outside_segment;repeat split;left;lia.
Qed.
End Qz83b.

Module Qz83c.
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
Import Qzf Qzd Qzb Qz8a Qzb0 Qz1e Qza1 Qza2 Qz8e Qz3c6 Qz9b Qz2e9 Qz9c Qz96 Qz19b Qz3cf Qz7b2 Qzc0 Qz197 Qz9d Qz1a0.

Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qz1d0 Qz1dd Qz209 Qz7d2 Qz7d8 Qz7b0 Qz7d6 Qz7ca Qz7ad Qz15.

Import Qz7da Qz7d9 Qz7b1.
Import Qz1e3 Qz7db Qz7ee Qz7ef Qz7e9 Qz5bd Qz19f Qz1c0 Qz1b6 Qz1a0.
Import Qz7f0 Qz7f2 Qz7f1 Qza0.
Import Qz7f3 Qz51e Qz5da Qz432.
Import Qz5bf Qz5be Qz55b.
Import alignment.
Import Qz7f4 Qz7f5 Qz382.
Import Qz5c9.
Import Qz7f6 Qz525 Qz5c7.

Import Qz7fc Qz7fb.

Import Qz7fd Qz802.
Local Abbreviation union_body := (function_body guestFn_htab_union_into).
Local Abbreviation setter := (function_body guestFn_htab_set).
Import Qz803 Qz81b Qz819 Qz818.
Import Qz81c Qz19a Qz1bd Qz80b.
Import Qz81d Qz195 Qz531 Qz198 Qz537 Qz570 Qz595 Qz559 Qz545 Qz591 Qz52e Qz12c.
Import Qz81e Qz81f Qz83a Qz838 Qz82c Qz834.
Lemma table_segments_fit {F}(s:state 64 F) tab ks ns ord pos size stride cap (heap:word 64):
insertion_table_layout s tab ks ns ord pos size stride cap ->w2n ord+(cap+1)*8<=w2n heap ->
forall b len,table_segment tab ks ns ord cap stride b len ->w2n b+len<=w2n heap.
Proof.
intros ((Nfloor & Nodes & _) & KeyFloor & Keys & _) End b len Cases;
destruct Cases as[(-> & ->)|[(-> & ->)|[(-> & ->)|(-> & ->)]]];lia.
Qed.

Lemma empty_owned_frame {F}(s t:state 64 F) (hp stop tab:word 64) size stride owns:
empty_owned_table s hp tab size stride owns ->w2n hp<=w2n stop ->memaddrs t=memaddrs s ->
(forall a,w2n a+8<=w2n hp ->memory t a=memory s a) ->empty_owned_table t stop tab size stride owns.
Proof.
intros(ks & ns & ord & h & Layout & Head & Empty & Min & Ak & An & Ao & End & Sep) Grows Dom Same.
pose proof Layout as((Floor & NR & OR) & KF & KN & Pc & Small & Len & Str & Ks & Ns & Count & Ord).
assert(Cell:forall off,off<=80 ->gas_cell t tab off=gas_cell s tab off).
{ intros off O;unfold gas_cell;apply Same;rewrite frame_slot_offset by(pose proof(w2n_lt ns);lia);lia. }
assert(Slot:forall off v,off<=80 ->leaf_table_slot s tab off v ->leaf_table_slot t tab off v).
{ intros off v O [D V];split;[rewrite Dom;exact D|rewrite Cell by exact O;exact V]. }
exists ks,ns,ord,h;split.
- pose proof(proj1 Layout) as Range;unfold insertion_table_layout;repeat first[assumption|solve[eapply Slot;[lia|assumption]]|split;[apply Slot;[lia|assumption]|]|split;[assumption|]].
- split;[intros off v Cases;apply Slot;[destruct Cases as [[= -> ->]|[[= -> ->]|[[= -> ->]|[= -> ->]]]];lia|apply Head;exact Cases]|].
split;[unfold root_known_empty;rewrite Cell by lia;exact Empty|].
split;[exact Min|split;[exact Ak|split;[exact An|split;[exact Ao|split;[lia|exact Sep]]]]].
Qed.
End Qz83c.

Module Qz83d.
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
Import Qz55b.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz1a0 Qz19b Qz96 Qz9b Qz9c Qz9d Qz99 Qzc7 Qzc4 Qz8a Qzf Qzd Qz19d Qz199 Qzb4 Qz197 Qz22 Qz136 Qz1b8 Qzfe Qzd5.
Import Qz19c Qzd6 Qz1b5 Qz1b6 Qz1b9.
Import Qz1ba.
Import Qz1bb Qz1b7.
Import Qz195 Qz19a.
Import Qz1bd Qz1bc.
Import Qz1be Qz1bf.
Import Qz1f.

Import Qz522 Qz515 Qz538.
Import Qz53c Qz541.
Import Qz537 Qz198 Qz52e.
Import Qz55c Qz55d Qz55e.
Import Qz55f.
Import Qz53d Qz560.
Import Qz561 Qz540 Qz523 Qz51f Qz524 Qz1c0.
Import Qz562 Qz56f Qz564 Qz566 Qz570 Qz568 Qz569.
Import alignment.
Import Parameters.
Import Qz57c.

Import Qz583 Qz582 Qz559 Qz57f Qz1b3 Qz7f Qz54d Qz1c1 Qz7a.
Import Qz592 Qz591 Qz59a Qz1b0 Qz1c3 Qza0 Qz5a0.
Import Qz5a1 Qz534 Qz192 Qz1ad Qz19a Qz54c.
Import Qz55a.
Import Qz5be Qz5b4.
Import Qz5bd.
Import Qz55b Qz19f Qz5c0 Qz525 Qz5c2 Qz5bf Qz5c6 Qz5c7 Qz96.
Definition node_database_index {F}(s:state 64 F) tab keys nodes order cap rows:=
(rows=0 /\ root_known_empty s tab /\fresh_layout s tab keys nodes order(n2w 0)32 32 cap(n2w 1)) \/
exists pos next,ready_routed_table s tab keys nodes order 32 32 cap pos next /\
1<=w2n pos<=rows /\w2n next=2*w2n pos.
Theorem node_database_insert {F}(s t:state 64 F)tab keys nodes order cap rows total key value ret:
node_database_index s tab keys nodes order cap rows ->rows<total ->2*total+2<=cap ->cap<dimword 64 ->
separated_query tab order cap key 32 ->w2n key+32<=dimword 64 ->mapped s ->has_word s(strlit "t")tab ->
FLOOKUP(locals s)(strlit "value")=Some(Val value) ->has_word s(strlit "key")key ->
evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
node_database_index t tab keys nodes order cap (rows+1) /\
(forall cell,outside_table tab order cap cell ->memory t cell=memory s cell).
Proof.
intros Index Row Capacity Fits Sep Addr M T V K Run;destruct Index as[(-> & Empty & Lay & Head)|(pos & next & Ready & Count & Frontier)].
- destruct(empty_table_set_ready s t tab(n2w 1)32 32 keys nodes order(n2w 0)cap value ret M T V Empty Head
ltac:(change(1<=cap);lia) ltac:(change(0<cap);lia) Lay Run) as(_ & One).
split;[right;exists(n2w 1),(n2w 2);split;[apply(singleton_ready_routed t tab keys nodes order 32 32 cap ltac:(lia) One)|change ((1<=1<=0+1) /\2=2*1);lia]|].
exact(empty_setter_outside s t tab(n2w 1)32 32 keys nodes order(n2w 0)cap value ret M T V Empty Head
ltac:(change(1<=cap);lia) ltac:(change(0<cap);lia) Lay Run).
- assert(Width:table_key_width 32) by(right;reflexivity).
split;[|exact(table_set_outside s t tab keys nodes order pos 32 32 cap next value key ret Ready ltac:(lia) ltac:(lia) ltac:(lia) Sep Addr M T V K Width Run)].
right;destruct(table_ready_set s t tab keys nodes order pos 32 32 cap next value key ret Ready ltac:(lia) ltac:(lia) ltac:(lia) Sep Addr M T V K Width Run) as[Same|New].
+ exists pos,next;split;[exact Same|lia].
+ exists(pos+n2w 1)%w,((next+n2w 1)+n2w 1)%w;split;[exact New|].
assert(P:w2n(pos+n2w 1)%w=w2n pos+1) by(apply frame_slot_offset;lia).
assert(N:w2n(next+n2w 1)%w=w2n next+1) by(apply frame_slot_offset;lia).
rewrite P,frame_slot_offset by lia;lia.
Qed.
End Qz83d.

Module Qz83e.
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
Import Qz1a0 Qz19b Qz96 Qz9b Qz9c Qz9d Qz99 Qzc7 Qzc4 Qz8a Qzf Qzd Qz19d Qz199 Qzb4 Qz197 Qz22 Qz136 Qz1b8 Qzfe Qzd5.
Import Qz19c Qzd6 Qz1b5 Qz1b6 Qz1b9.
Import Qz1ba.
Import Qz1bb Qz1b7.
Import Qz195 Qz19a.
Import Qz1bd Qz1bc.
Import Qz1be Qz1bf.
Import Qz1f.

Import Qz522 Qz515 Qz538.
Import Qz53c Qz541.
Import Qz537 Qz198 Qz52e.
Import Qz55c Qz55d Qz55e.
Import Qz55f.
Import Qz53d Qz560.
Import Qz56f Qz564 Qz566 Qz570 Qz568 Qz569.
Import alignment.
Import Qz559 Qz5a2 Qz595 Qz591 Qz598 Qz54c Qz546 Qz55a Qz5a6 Qz57c Qz592 Qz587 Qz582.
Import Qz5be Qz5b4 Qz538 Qz531 Qzd5 Qz545.
Theorem ready_after_separated_write {F} (s t:state 64 F) tab keys nodes order size stride cap pos next buf bytes:
ready_routed_table s tab keys nodes order size stride cap pos next ->
(key_above_table order cap buf \/ w2n buf+bytes<=w2n tab) ->unchanged_around_bytes s t(w2n buf)bytes ->
memaddrs t=memaddrs s ->be t=be s ->
ready_routed_table t tab keys nodes order size stride cap pos next.
Proof.
intros ((Lay & Head) & root & live & tag & (Index & Part & Prefix) & Before) Above Outside Dom Endian.
pose proof Lay as ((Lo & NR & OR) & Low & Room & P & Width & _);unfold key_above_table in Above.
assert(Frame:forall a,indexed_cell tab nodes order cap a ->memory t a=memory s a).
{ intros a Cell;apply Outside;destruct Cell as [off B|i off BI B|j J].
- rewrite frame_slot_offset by(pose proof(w2n_lt nodes);lia);lia.
- rewrite(bounded_node_field nodes i(n2w off)cap ltac:(pose proof(w2n_lt order);lia) BI ltac:(rewrite w2n_n2w,N.mod_small;[exact B|change(off<18446744073709551616);lia])).
rewrite w2n_n2w,N.mod_small by(change(off<18446744073709551616);lia);lia.
- rewrite(order_slot_unsigned order j cap OR J);lia. }
assert(New:indexed_rollback_table t tab nodes order root(n2w size)pos cap live tag) by(apply(indexed_table_frame s t _ _ _ _ _ _ _ _ _ Index);intros a C;split;[apply Frame;exact C|rewrite Dom;auto]).
split.
- apply(transport_fresh_layout s t);[|exact(conj Lay Head)];intros off w B _ (D & V);split;[rewrite Dom;exact D|unfold gas_cell;rewrite Frame;[exact V|apply indexed_header;exact B]].
- exists root,live,tag;split;[split;[exact New|]|exact Before].
pose proof Index as (_ & _ & _ & _ & _ & _ & _ & (Tree & _ & Bounds & _) & _);rewrite word_mul_n2w in Tree.
apply(transport_key_invariants s t nodes nodes(n2w(size*8))live tag Tree (fun i=>slot_address keys i stride)(fun i=>slot_address keys i stride));try assumption.
+ intros i b V H;unfold node_word;rewrite Frame;[reflexivity|apply indexed_node;[exact(Bounds i V)|destruct b;reflexivity]].
+ intros i q V Leaf Q;pose proof(Bounds i V) as B;pose proof(N.mul_le_mono_r _ _ stride B) as Prod.
assert(SS:size*8<dimword 64) by(change(w2n heap_limit) with 2952790016 in OR;change(dimword 64) with 18446744073709551616;nia).
rewrite w2n_n2w,N.mod_small in Q by exact SS.
set(j:=w2n q/8);assert(J:j<size) by(unfold j;apply N.Div0.div_lt_upper_bound;lia).
assert(Slot:w2n(slot_address keys i stride)=w2n keys+w2n i*stride) by(unfold slot_address;apply byte_offset_value;pose proof(w2n_lt nodes);nia).
assert(Addr:w2n(byte_offset(slot_address keys i stride)j)=w2n(slot_address keys i stride)+j) by(apply byte_offset_value;pose proof(w2n_lt nodes);nia).
assert(Cell:memory t(byte_align(byte_offset(slot_address keys i stride)j))=memory s(byte_align(byte_offset(slot_address keys i stride)j))).
{ apply Outside;unfold byte_align;rewrite w2n_align;change(w2n(byte_offset(slot_address keys i stride)j)/8*8+8<=w2n buf \/ w2n buf+bytes<=w2n(byte_offset(slot_address keys i stride)j)/8*8);lia. }
unfold key_bit,loaded_byte,mem_load_byte;rewrite Dom,Endian;fold j;change(byte_offset(slot_address keys i stride)j) with (slot_address keys i stride+n2w j)%w in Cell;rewrite Cell;reflexivity.
Qed.

Theorem ready_after_external_write {F} (s t:state 64 F) tab keys nodes order size stride cap pos next buf bytes:
ready_routed_table s tab keys nodes order size stride cap pos next ->
key_above_table order cap buf ->unchanged_around_bytes s t(w2n buf)bytes ->
memaddrs t=memaddrs s ->be t=be s ->
ready_routed_table t tab keys nodes order size stride cap pos next.
Proof.
intros Ready Above;apply ready_after_separated_write;[exact Ready|left;exact Above].
Qed.
End Qz83e.

Module Qz83f.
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
Import Qz55b.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz1a0 Qz19b Qz96 Qz9b Qz9c Qz9d Qz99 Qzc7 Qzc4 Qz8a Qzf Qzd Qz19d Qz199 Qzb4 Qz197 Qz22 Qz136 Qz1b8 Qzfe Qzd5.
Import Qz19c Qzd6 Qz1b5 Qz1b6 Qz1b9.
Import Qz1ba.
Import Qz1bb Qz1b7.
Import Qz195 Qz19a.
Import Qz1bd Qz1bc.
Import Qz1be Qz1bf.
Import Qz1f.

Import Qz522 Qz515 Qz538.
Import Qz53c Qz541.
Import Qz537 Qz198 Qz52e.
Import Qz55c Qz55d Qz55e.
Import Qz55f.
Import Qz53d Qz560.
Import Qz561 Qz540 Qz523 Qz51f Qz524 Qz1c0.
Import Qz562 Qz56f Qz564 Qz566 Qz570 Qz568 Qz569.
Import alignment.
Import Parameters.
Import Qz57c.

Import Qz583 Qz582 Qz559 Qz57f Qz1b3 Qz7f Qz54d Qz1c1 Qz7a.
Import Qz592 Qz591 Qz59a Qz1b0 Qz1c3 Qza0 Qz5a0.
Import Qz5a1 Qz534 Qz192 Qz1ad Qz19a Qz54c.
Import Qz55a.
Import Qz5be Qz5b4.
Import Qz5bd.
Import Qz55b Qz19f Qz5c0 Qz525 Qz5c2 Qz5bf Qz5c6 Qz5c7 Qz96.
Import Qz1a0 Qz1bd Qz9b Qz12c.
Import Qz11 Qz424 Qz83d Qz83e Qzd5 Qz648 Qz3c6 Qz426 Qz422 Qz428 Qz3d7.
Lemma database_index_below_write {F}(s t:state 64 F) tab keys nodes order cap rows:
node_database_index s tab keys nodes order cap rows ->memaddrs t=memaddrs s ->be t=be s ->
(forall a,w2n tab<=w2n a ->memory t a=memory s a) ->
node_database_index t tab keys nodes order cap rows.
Proof.
intros Index Dom Endian Keep;destruct Index as[(Rows & Empty & Lay)|(pos & next & Ready & Count)].
- left;split;[exact Rows|];pose proof(proj1(proj1 Lay)) as(Lo & R & Hi).
assert(Header:forall off,off<88 ->gas_cell t tab off=gas_cell s tab off).
{ intros off O;unfold gas_cell;apply Keep;rewrite frame_slot_offset by(pose proof(w2n_lt nodes);lia);lia. }
split;[unfold root_known_empty;rewrite Header by lia;exact Empty|].
apply(transport_fresh_layout s t tab keys nodes order (n2w 0) 32 32 cap (n2w 1));[|exact Lay].
intros off w Small _ (D & V);split;[rewrite Dom;exact D|rewrite(Header off Small);exact V].
- right;exists pos,next;split;[|exact Count].
apply(ready_after_separated_write s t tab keys nodes order 32 32 cap pos next(n2w 0)(w2n tab) Ready);
[right;change(0+w2n tab<=w2n tab);lia|intros a [Bad|Good];[change(w2n a+8<=0) in Bad;lia|apply Keep;exact Good]|exact Dom|exact Endian].
Qed.
Lemma database_hash_high_cell {F}(s t:state 64 F) src len dst st pad out n a:
code s=guest_table ->FLOOKUP(globals s)(strlit "keccak_st")=Some(ValWord st) ->
FLOOKUP(globals s)(strlit "keccak_pad")=Some(ValWord pad) ->
eval s dst=Some(ValWord out) ->eval s len=Some(ValWord n) ->aligned 3 st ->aligned 3 pad ->
w2n st+200<=w2n a ->w2n pad+136<=w2n a ->w2n out+32<=w2n a ->
evaluate(discard "keccak256"[src;len;dst],s)=(None,t) ->memory t a=memory s a.
Proof.
intros C St Pad Out Len As Ap S P O Hash;pose proof(w2n_lt a) as Limit.
apply(word_keccak_call_frame s t src len dst st pad out n C St Pad Out Len As Ap ltac:(lia) ltac:(lia) ltac:(lia) Hash (word_points_to a(memory s a))).
- unfold hash_permissions,disjoint_cells,overlaps_bytes;cbn [word_points_to cells];repeat split;intros x Eq Over;subst x;lia.
- reflexivity.
Qed.
Theorem database_index_after_hash {F}(s t:state 64 F) tab keys nodes order cap rows src len dst st pad out n:
node_database_index s tab keys nodes order cap rows ->code s=guest_table ->
FLOOKUP(globals s)(strlit "keccak_st")=Some(ValWord st) ->FLOOKUP(globals s)(strlit "keccak_pad")=Some(ValWord pad) ->
eval s dst=Some(ValWord out) ->eval s len=Some(ValWord n) ->aligned 3 st ->aligned 3 pad ->
w2n st+200<=w2n tab ->w2n pad+136<=w2n tab ->w2n out+32<=w2n tab ->
evaluate(discard "keccak256"[src;len;dst],s)=(None,t) ->
node_database_index t tab keys nodes order cap rows.
Proof.
intros Index C St Pad Out Len As Ap S P O Hash;destruct(evaluate_invariants _ _ _ _ Hash) as(D & _ & B & _).
apply(database_index_below_write s t tab keys nodes order cap rows Index D B);intros a Above.
exact(database_hash_high_cell s t src len dst st pad out n a C St Pad Out Len As Ap ltac:(lia) ltac:(lia) ltac:(lia) Hash).
Qed.
End Qz83f.

Module Qz840.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import lemmas.
Import Qzd Qzb Qzf Qz197.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz265 Qz263 Qzaa Qz6f Qzfc Qz81 Qz7e Qz25.
Import Qz653.
Import Parameters SourceSemantics.
Import Qzc Qz16 Qz1e Qz73 Qz71 Qz76 Qz77 Qz1c Qz74 Qz8a Qz8b Qz8d Qzf6 Qz8e Qz22.
Import Qzeb Qz654 Qz96.
Definition row_loop:=While(fst database_rows)(snd database_rows).
End Qz840.

Module Qz841.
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
Import Qz55b.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz1a0 Qz19b Qz96 Qz9b Qz9c Qz9d Qz99 Qzc7 Qzc4 Qz8a Qzf Qzd Qz19d Qz199 Qzb4 Qz197 Qz22 Qz136 Qz1b8 Qzfe Qzd5.
Import Qz19c Qzd6 Qz1b5 Qz1b6 Qz1b9.
Import Qz1ba.
Import Qz1bb Qz1b7.
Import Qz195 Qz19a.
Import Qz1bd Qz1bc.
Import Qz1be Qz1bf.
Import Qz1f.

Import Qz522 Qz515 Qz538.
Import Qz53c Qz541.
Import Qz537 Qz198 Qz52e.
Import Qz55c Qz55d Qz55e.
Import Qz55f.
Import Qz53d Qz560.
Import Qz561 Qz540 Qz523 Qz51f Qz524 Qz1c0.
Import Qz562 Qz56f Qz564 Qz566 Qz570 Qz568 Qz569.
Import alignment.
Import Parameters.
Import Qz57c.

Import Qz583 Qz582 Qz559 Qz57f Qz1b3 Qz7f Qz54d Qz1c1 Qz7a.
Import Qz592 Qz591 Qz59a Qz1b0 Qz1c3 Qza0 Qz5a0.
Import Qz5a1 Qz534 Qz192 Qz1ad Qz19a Qz54c.
Import Qz55a.
Import Qz5be Qz5b4.
Import Qz5bd.
Import Qz55b Qz19f Qz5c0 Qz525 Qz5c2 Qz5bf Qz5c6 Qz5c7 Qz96.
Import Qz1a0 Qz1bd Qz9b Qz12c.
Import Qz11 Qz424 Qz83d Qz83e Qzd5 Qz648 Qz3c6 Qz426 Qz422 Qz428 Qz3d7.
Import Qz83f Qzc7 Qz81.
Theorem database_set_call {F}(s t:state 64 F) tab keys nodes order cap rows total key value tab_exp key_exp val_exp:
node_database_index s tab keys nodes order cap rows ->rows<total ->2*total+2<=cap ->cap<dimword 64 ->
separated_query tab order cap key 32 ->w2n key+32<=dimword 64 ->mapped s ->
eval s tab_exp=Some(ValWord tab) ->eval s key_exp=Some(ValWord key) ->eval s val_exp=Some(Val value) ->
evaluate(discard "htab_set"[tab_exp;key_exp;val_exp],s)=(None,t) ->
node_database_index t tab keys nodes order cap(rows+1) /\
(forall cell,outside_table tab order cap cell ->memory t cell=memory s cell).
Proof.
intros Index Row Room Cap Sep Fit M T K V E.
destruct(ordinary_call_exit _ _ _ _ _ E Logic.I) as(vs & p & ls & rt & rv & z & Args & Look & Call & _ & ->).
cbn [extra.OPT_MMAP] in Args;rewrite T,K,V in Args;injection Args as <-.
unfold lookup_code in Look;rewrite(proj1 M),(proj1(proj2 database_declarations)) in Look.
destruct(_ && _)%bool in Look;[injection Look as P L R;subst p ls rt|discriminate].
lazymatch type of Call with evaluate(_,?en)=_=>set(entry:=en) in * end.
assert(LocalT:has_word entry(strlit "t")tab) by reflexivity.
assert(LocalV:FLOOKUP(locals entry)(strlit "value")=Some(Val value)) by reflexivity.
assert(LocalK:has_word entry(strlit "key")key) by reflexivity.
destruct(node_database_insert entry z tab keys nodes order cap rows total key value rv
ltac:(apply(database_index_below_write s entry tab keys nodes order cap rows Index);reflexivity) Row Room Cap Sep Fit M LocalT LocalV LocalK Call)
as(New & Frame).
split;[apply(database_index_below_write z _ tab keys nodes order cap (rows+1) New);reflexivity|exact Frame].
Qed.
End Qz841.

Module Qz842.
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
Import Qz55b.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz1a0 Qz19b Qz96 Qz9b Qz9c Qz9d Qz99 Qzc7 Qzc4 Qz8a Qzf Qzd Qz19d Qz199 Qzb4 Qz197 Qz22 Qz136 Qz1b8 Qzfe Qzd5.
Import Qz19c Qzd6 Qz1b5 Qz1b6 Qz1b9.
Import Qz1ba.
Import Qz1bb Qz1b7.
Import Qz195 Qz19a.
Import Qz1bd Qz1bc.
Import Qz1be Qz1bf.
Import Qz1f.

Import Qz522 Qz515 Qz538.
Import Qz53c Qz541.
Import Qz537 Qz198 Qz52e.
Import Qz55c Qz55d Qz55e.
Import Qz55f.
Import Qz53d Qz560.
Import Qz561 Qz540 Qz523 Qz51f Qz524 Qz1c0.
Import Qz562 Qz56f Qz564 Qz566 Qz570 Qz568 Qz569.
Import alignment.
Import Parameters.
Import Qz57c.

Import Qz583 Qz582 Qz559 Qz57f Qz1b3 Qz7f Qz54d Qz1c1 Qz7a.
Import Qz592 Qz591 Qz59a Qz1b0 Qz1c3 Qza0 Qz5a0.
Import Qz5a1 Qz534 Qz192 Qz1ad Qz19a Qz54c.
Import Qz55a.
Import Qz5be Qz5b4.
Import Qz5bd.
Import Qz55b Qz19f Qz5c0 Qz525 Qz5c2 Qz5bf Qz5c6 Qz5c7 Qz96.
Import Qz1a0 Qz1bd Qz9b Qz12c.
Import Qz11 Qz424 Qz83d Qz83e Qzd5 Qz648 Qz3c6 Qz426 Qz422 Qz428 Qz3d7.
Import Qz83f Qzc7 Qz81.
Import Qz841 Qz653 Qz8b Qz22 Qz257 Qz258 Qz2c0 Qzb Qz197.
Import Qzb1.
Definition db_offset:=indexed_address(strlit "slice_arr")(strlit "i")16.
Definition db_src:=panLang.Load One db_offset.
Definition db_len:=panLang.Load One(Op Add[Var Local(strlit "slice_arr");Panop Mul[Var Local(strlit "i");panLang.Const(n2w 16)];panLang.Const(n2w 8)]):exp 64.
Definition db_key:=Var Global(strlit "mpt_hash_scratch"):exp 64.
Definition db_hash:=discard "keccak256"[db_src;db_len;db_key].
Definition db_set:=discard "htab_set"[Var Local(strlit "t");db_key;db_offset].
Definition db_advance:=Assign Local(strlit "i")(increment(strlit "i")(n2w 1)).
Example db_row_shape:snd database_rows=Seq db_hash(Seq db_set db_advance).
Proof. reflexivity. Qed.
Theorem completed_database_row {F}(s t:state 64 F)tab keys nodes order cap rows total base st pad out:
node_database_index s tab keys nodes order cap rows ->rows<total ->2*total+2<=cap ->cap<dimword 64 ->
mapped s ->has_word s(strlit "t")tab ->has_word s(strlit "slice_arr")base ->has_word s(strlit "i")(n2w rows) ->
FLOOKUP(globals s)(strlit "keccak_st")=Some(ValWord st) ->FLOOKUP(globals s)(strlit "keccak_pad")=Some(ValWord pad) ->
FLOOKUP(globals s)(strlit "mpt_hash_scratch")=Some(ValWord out) ->aligned 3 st ->aligned 3 pad ->
w2n st+200<=w2n tab ->w2n pad+136<=w2n tab ->w2n out+39<=w2n tab ->
evaluate(snd database_rows,s)=(None,t) ->
node_database_index t tab keys nodes order cap(rows+1) /\
(forall a,w2n st+200<=w2n a ->w2n pad+136<=w2n a ->w2n out+32<=w2n a ->w2n a+8<=w2n tab ->memory t a=memory s a).
Proof.
intros Index Row Room Cap M T Base I St Pad Out As Ap S P O E;rewrite db_row_shape in E.
destruct(seq_done _ _ _ _ E) as(mid & Hash & Rest);destruct(seq_done _ _ _ _ Rest) as(z & Hset & Inc).
destruct(ordinary_call_exit _ _ _ _ _ Hash Logic.I) as(vs & pc & ls & rt & v & w & Args & _ & _ & _ & Eq).
change(extra.OPT_MMAP(eval s)[db_src;db_len;db_key]=Some vs) in Args.
cbn [extra.OPT_MMAP] in Args;destruct(eval s db_src);[|discriminate Args];destruct(eval s db_len) as[len|] eqn:L;[|discriminate Args].
destruct(scalar_load_word _ _ _ L) as(n & ->).
pose proof(database_index_after_hash s mid tab keys nodes order cap rows db_src db_len db_key st pad out n Index (proj1 M) St Pad Out L As Ap S P ltac:(lia) Hash) as Im.
pose proof(f_equal (@locals 64 F) Eq) as Loc;change(locals mid=locals s) in Loc.
assert(Key:eval mid db_key=Some(ValWord out)).
{ change(FLOOKUP(globals mid)(strlit "mpt_hash_scratch")=Some(ValWord out)).
rewrite(full_globals_sound (strlit "mpt_hash_scratch") _ (preserves_key_sound (strlit "mpt_hash_scratch") 6) db_hash eq_refl s mid _ (proj1 M) Hash);exact Out. }
pose proof(w2n_lt tab) as Limit;destruct(database_set_call mid z tab keys nodes order cap rows total out
(panSem.Word(indexed_word base(n2w rows)16)) (Var Local(strlit "t")) db_key db_offset Im Row Room Cap
ltac:(right;lia) ltac:(lia) (mapped_preserved _ _ _ _ Hash M)
ltac:(cbn [eval];rewrite Loc;exact T) Key
ltac:(apply indexed_eval;unfold has_word;rewrite Loc;assumption) Hset) as(New & Outside).
destruct(assignment_state _ _ _ _ Inc) as(value & _ & ->).
split;[apply(database_index_below_write z _ tab keys nodes order cap (rows+1) New);reflexivity|].
intros a S0 P0 O0 Before;change(memory z a=memory s a);rewrite(Outside a (or_introl Before)).
exact(database_hash_high_cell s mid db_src db_len db_key st pad out n a (proj1 M) St Pad Out L As Ap S0 P0 O0 Hash).
Qed.
End Qz842.

Module Qz843.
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
Import Qz55b.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz1a0 Qz19b Qz96 Qz9b Qz9c Qz9d Qz99 Qzc7 Qzc4 Qz8a Qzf Qzd Qz19d Qz199 Qzb4 Qz197 Qz22 Qz136 Qz1b8 Qzfe Qzd5.
Import Qz19c Qzd6 Qz1b5 Qz1b6 Qz1b9.
Import Qz1ba.
Import Qz1bb Qz1b7.
Import Qz195 Qz19a.
Import Qz1bd Qz1bc.
Import Qz1be Qz1bf.
Import Qz1f.

Import Qz522 Qz515 Qz538.
Import Qz53c Qz541.
Import Qz537 Qz198 Qz52e.
Import Qz55c Qz55d Qz55e.
Import Qz55f.
Import Qz53d Qz560.
Import Qz561 Qz540 Qz523 Qz51f Qz524 Qz1c0.
Import Qz562 Qz56f Qz564 Qz566 Qz570 Qz568 Qz569.
Import alignment.
Import Parameters.
Import Qz57c.

Import Qz583 Qz582 Qz559 Qz57f Qz1b3 Qz7f Qz54d Qz1c1 Qz7a.
Import Qz592 Qz591 Qz59a Qz1b0 Qz1c3 Qza0 Qz5a0.
Import Qz5a1 Qz534 Qz192 Qz1ad Qz19a Qz54c.
Import Qz55a.
Import Qz5be Qz5b4.
Import Qz5bd.
Import Qz55b Qz19f Qz5c0 Qz525 Qz5c2 Qz5bf Qz5c6 Qz5c7 Qz96.
Import Qz1a0 Qz1bd Qz9b Qz12c.
Import Qz11 Qz424 Qz83d Qz83e Qzd5 Qz648 Qz3c6 Qz426 Qz422 Qz428 Qz3d7.
Import Qz83f Qzc7 Qz81.
Import Qz841 Qz653 Qz8b Qz22 Qz257 Qz258 Qz2c0 Qzb Qz197.
Import Qzb1.
Import Qz98 Qz842 Qz840 Qz76 Qzc Qz5cd Qz5f2.
Theorem database_rows_frame {F}(s t:state 64 F) tab keys nodes order cap total base st pad out a:
mapped s ->node_database_index s tab keys nodes order cap 0 ->
has_word s(strlit "i")(n2w 0) ->has_word s(strlit "n")total ->
has_word s(strlit "t")tab ->has_word s(strlit "slice_arr")base ->
FLOOKUP(globals s)(strlit "keccak_st")=Some(ValWord st) ->FLOOKUP(globals s)(strlit "keccak_pad")=Some(ValWord pad) ->
FLOOKUP(globals s)(strlit "mpt_hash_scratch")=Some(ValWord out) ->
aligned 3 st -> aligned 3 pad ->w2n st+200<=w2n a ->w2n pad+136<=w2n a ->w2n out+32<=w2n a ->
w2n a+8<=w2n tab ->2*w2n total+2<=cap ->cap<dimword 64 ->
evaluate(row_loop,s)=(None,t) ->memory t a=memory s a /\ node_database_index t tab keys nodes order cap(w2n total).
Proof.
intros Map Index Zero Count Tab Base St Pad Out Ast Apad S P O Before Room Cap Run.
set(Inv:=fun (z:state 64 F) i=>mapped z /\ node_database_index z tab keys nodes order cap i /\
has_word z(strlit "i")(n2w i) /\ has_word z(strlit "n")total /\ has_word z(strlit "t")tab /\ has_word z(strlit "slice_arr")base /\
FLOOKUP(globals z)(strlit "keccak_st")=Some(ValWord st) /\ FLOOKUP(globals z)(strlit "keccak_pad")=Some(ValWord pad) /\
FLOOKUP(globals z)(strlit "mpt_hash_scratch")=Some(ValWord out) /\ memory z a=memory s a).
assert(Start:Inv s 0) by (unfold Inv;repeat first [assumption|reflexivity|apply conj];assumption || reflexivity).
assert(Loop:forall z u i,Inv z i ->i<=w2n total ->evaluate(row_loop,z)=(None,u) ->
memory u a=memory s a /\ node_database_index u tab keys nodes order cap(w2n total)).
{ intros z;remember(clock z) as fuel;revert z Heqfuel;induction fuel as[fuel IH] using(well_founded_induction N.lt_wf_0).
intros z -> u i (M & Idx & Ix & Nn & T & B & Ks & Kp & Ko & Mem) Li E.
unfold row_loop in E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E.
destruct(eval z (fst database_rows)) as[[[v]| | ]|] eqn:G;try discriminate E.
destruct(negb _) eqn:On in E.
- destruct(clock z=?0) eqn:Fuel in E;[discriminate|apply N.eqb_neq in Fuel].
rewrite fix_clock_evaluate in E;destruct(evaluate(snd database_rows,dec_clock z)) as[[r|]mid] eqn:R in E.
{ pose proof(byte_flow_sound (snd database_rows) eq_refl _ _ _ R) as Flow;destruct r;try discriminate;contradiction. }
assert(Lt:i<w2n total).
{ destruct(lower_true z (strlit "i")(Var Local(strlit "n")) v G ltac:(intro Eq;subst v;discriminate On)) as(j & n & J & Nw & H).
unfold has_word in Ix,J,Nn;change(FLOOKUP(locals z)(strlit "n")=Some(ValWord n)) in Nw.
rewrite Ix in J;rewrite Nn in Nw;injection J as <-;injection Nw as <-;rewrite w2n_n2w,N.mod_small in H by(pose proof(w2n_lt total);lia);exact H. }
destruct(completed_database_row (dec_clock z) mid tab keys nodes order cap i (w2n total) base st pad out Idx Lt Room Cap M T B Ix Ks Kp Ko Ast Apad ltac:(lia) ltac:(lia) ltac:(lia) R) as(New & Earlier).
pose proof(evaluate_clock _ _ _ _ R) as C;change(clock mid<=clock z-1) in C.
apply(IH(clock mid) ltac:(lia) mid eq_refl u (i+1));[|lia|exact E].
unfold Inv;refine(conj _ (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ (_)))))))))).
+ exact(mapped_preserved _ _ _ _ R M).
+ exact New.
+ pose proof(nested_stride_sound (strlit "i") (snd database_rows) 1 eq_refl (dec_clock z) _ Ix) as A;rewrite R,word_add_n2w in A;exact A.
+ pose proof(nested_stride_sound (strlit "n") (snd database_rows) 0 eq_refl (dec_clock z) _ Nn) as A;rewrite R,(proj1 WORD_ADD_0) in A;exact A.
+ pose proof(nested_stride_sound (strlit "t") (snd database_rows) 0 eq_refl (dec_clock z) _ T) as A;rewrite R,(proj1 WORD_ADD_0) in A;exact A.
+ pose proof(nested_stride_sound (strlit "slice_arr") (snd database_rows) 0 eq_refl (dec_clock z) _ B) as A;rewrite R,(proj1 WORD_ADD_0) in A;exact A.
+ rewrite(full_globals_sound _ _ (preserves_key_sound (strlit "keccak_st") 6) (snd database_rows) eq_refl (dec_clock z) mid None (proj1 M) R);exact Ks.
+ rewrite(full_globals_sound _ _ (preserves_key_sound (strlit "keccak_pad") 6) (snd database_rows) eq_refl (dec_clock z) mid None (proj1 M) R);exact Kp.
+ rewrite(full_globals_sound _ _ (preserves_key_sound (strlit "mpt_hash_scratch") 6) (snd database_rows) eq_refl (dec_clock z) mid None (proj1 M) R);exact Ko.
+ rewrite(Earlier a S P O Before);exact Mem.
- injection E as <-;split;[exact Mem|].
assert(Not:i=w2n total).
{ apply Bool.negb_false_iff in On;apply bool_decide_spec in On;subst v.
destruct(cmp_lower_false z (Var Local(strlit "i"))(Var Local(strlit "n")) G) as(x & y & X & Y & Ge).
change(FLOOKUP(locals z)(strlit "i")=Some(ValWord x)) in X;change(FLOOKUP(locals z)(strlit "n")=Some(ValWord y)) in Y.
rewrite Ix in X;rewrite Nn in Y;injection X as <-;injection Y as <-;rewrite w2n_n2w,N.mod_small in Ge by(pose proof(w2n_lt total);lia);lia. }
subst i;exact Idx. }
exact(Loop s t 0 Start ltac:(lia) Run).
Qed.
End Qz843.

Module Qz844.
Import alist.
Import Base Classical.
Import words.
Import lemmas.
Import string.
Import finite_map.
Import extra.
Import option.
Import mlstring.
Import panLang.
Import panSem panProps.

Import Ast.
Import Qzc4 Qzf Qzd Qz1e3.
Open Scope N_scope.
Import Qz128 Qz26f Qz137 Qz99 Qzb Qz1d1 Qz1e2 Qz1db Qz1d5 Qz1d0 Qz270.
Local Opaque evaluate guest_table.
Import Qz8a Qzb1 Qz22 Qz2c1.
Import Qz3b8 Qz3b9 Qz1c Qz3b7 Qz96 Qz1e Qz311 Qza1 Qza2 Qza8 Qz101 Qzed Qz209.
Import Qz2c0 Qz8b Qz12c Qz171.
Import Parameters SourceSemantics.

Import Qz343 Qz1cc Qz1cb Qz76 Qz1d4 Qz3bb Qz258 ProtectedGlobal Qzed.
Import Qz3be.
Import Qz3c0 Qz3bc Qzb4 Qz9d Qz9c Qz3c1.
Import Qzd6 Qzd7 Qzb5 Qzb6 Qzbf Qzaf Qzbc Qzaa Qzc7 Qzc6.
Import Qz3c2 Qz3c3 Qzc8 Qz1d6.
Import Qz3c4.
Import Qz3c5 Qz3c7 Qz3c9.
Import Qz3c8 Qzc0 Qz1ce Qz112.

Import Qz3cf Qzb0 Qz9b Qz19b Qz1a0 Qz5c8 Qz197.
Lemma allocating_call_memory {F} vs pc ls rt (s t:state 64 F) ret:
lookup_code guest_table(strlit "alloc")vs=Some(pc,(ls,rt)) ->code s=guest_table ->
evaluate(pc,set_locals ls s)=(Some(panSem.Return ret),t) ->memory t=memory s.
Proof.
intros L C Run;pose proof L as Shape;unfold lookup_code in Shape;rewrite alloc_lookup_fields in Shape.
destruct(_ && _)%bool eqn:B in Shape;[|discriminate];apply Bool.andb_true_iff in B as[_ OK];apply bool_decide_spec in OK.
inversion OK as[|? arg ? rest Eq Nil];subst;inversion Nil;subst;destruct arg as[[bytes]| |];try discriminate Eq.
injection Shape as <- <- <-;lazymatch type of Run with evaluate(_,?st)=_=>destruct(heap_alloc_return st t bytes ret C eq_refl Run) as(p & _ & _ & _ & _ & Mem & _);exact Mem end.
Qed.
Definition header_prefix {F}(p:prog 64):=forall(s t:state 64 F) tab ret,
mapped s ->has_word s(strlit "t")tab ->w2n tab+88<=dimword 64 ->
evaluate(p,s)=(Some(panSem.Return ret),t) ->
forall cell,w2n cell+8<=w2n tab ->memory t cell=memory s cell.
Lemma prefix_return {F} e:@header_prefix F (panLang.Return e).
Proof.
intros s t tab ret M T Fit E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E.
destruct(eval s e);[|discriminate];destruct(_ <=? _) in E;[injection E as _ <-;reflexivity|discriminate].
Qed.
Lemma prefix_local {F} k sh e q:k<>strlit "t" ->@header_prefix F q ->@header_prefix F (Dec k sh e q).
Proof.
intros Ne IH s t tab ret M T Fit E;destruct(returned_decl _ _ _ _ _ _ _ E) as(v & z & _ & Body & ->).
exact(IH (set_var k v s) z tab ret M (bind_other _ _ _ _ _ Ne T) Fit Body).
Qed.
Lemma prefix_allocate {F} k sh args q:k<>strlit "t" ->@header_prefix F q ->@header_prefix F (DecCall k sh(strlit "alloc")args q).
Proof.
intros Ne IH s t tab ret M T Fit E;destruct(returned_bind_state _ _ _ _ _ _ _ _ E) as(vs & pc & ls & rt & v & mid & last & _ & L & Call & Body & ->).
rewrite(proj1 M) in L;pose proof(allocating_call_memory _ _ _ _ (dec_clock s) _ _ L (proj1 M) Call) as Mem.
lazymatch type of Body with evaluate(_,?st)=_=>set(bound:=st) in * end.
assert(Tb:has_word bound(strlit "t")tab) by(apply bind_other;[exact Ne|exact T]).
intros cell Low;change(memory last cell=memory s cell);rewrite(IH bound last tab ret (mapped_preserved _ _ _ _ Call M) Tb Fit Body cell Low);change(memory mid cell=memory s cell);rewrite Mem;reflexivity.
Qed.
Lemma prefix_store {F} e off q:off<88 ->@header_prefix F q ->
@header_prefix F(Seq(Store(increment(strlit "t")(n2w off))e)q).
Proof.
intros Off IH s t tab ret M T Fit Run cell Low;destruct(return_after_store _ _ _ _ _ _ Run) as(u & Put & Tail).
destruct(store_keeps_bindings _ _ _ _ Put) as(Lu & _).
assert(Tu:has_word u(strlit "t")tab) by(unfold has_word;rewrite Lu;exact T).
rewrite(IH u t tab ret (mapped_preserved _ _ _ _ Put M) Tu Fit Tail cell Low).
eapply(store_above s u _ _ (tab+n2w off)%w (w2n tab) M (increment_eval _ _ _ _ T));[rewrite frame_slot_offset by lia;lia|exact Put|lia].
Qed.
Lemma prefix_read {F} a q:falls_through a=true ->read_only no_reads a=true ->Qz8e.framed(strlit "t")a=true ->
@header_prefix F q ->@header_prefix F (Seq a q).
Proof.
intros Flow Read Frame IH s t tab ret M T Fit E;destruct(returning_sequence _ _ _ _ _ Flow E) as(u & A & B).
pose proof(read_only_sound _ (@no_reads_sound F) _ Read _ _ _ (proj1 M) A) as MG.
assert(Tu:has_word u(strlit "t")tab) by(unfold has_word;rewrite(Qz8e.framed_sound _ _ Frame _ _ _ A Logic.I);exact T).
intros cell Low;rewrite(IH u t tab ret (mapped_preserved _ _ _ _ A M) Tu Fit B cell Low),(f_equal fst MG:memory u=memory s);reflexivity.
Qed.
Lemma checked_header_prefix {F}:@header_prefix F constructor_tail.
Proof.
unfold constructor_tail,function_body;cbn [guestFn_htab_new body].
repeat first [apply prefix_return|apply prefix_local;[discriminate|]|apply prefix_allocate;[discriminate|]|
lazymatch goal with |- header_prefix(Seq(Store(Op asm.Add [_;Const(n2w ?off)])?e)?q)=>apply(prefix_store e off q);[vm_compute;reflexivity|] end|
apply prefix_read;[reflexivity|reflexivity|reflexivity|]].
Qed.
Theorem constructor_heap_prefix {F}(s t:state 64 F) tab ret:
mapped s ->heap_ptr_at s tab ->w2n tab<=w2n heap_limit ->
evaluate(function_body guestFn_htab_new,s)=(Some(panSem.Return ret),t) ->
forall cell,w2n cell+8<=w2n tab ->memory t cell=memory s cell.
Proof.
intros M Hp Fit E;destruct(returned_bind_state _ _ _ _ _ _ _ _ E) as(vs & pc & ls & rt & val & mid & last & Args & Look & Call & Body & ->).
cbn [extra.OPT_MMAP eval] in Args;injection Args as <-.
unfold lookup_code in Look;rewrite(proj1 M),alloc_lookup_fields in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate].
lazymatch type of Call with evaluate(_,?st)=_=>destruct(heap_alloc_return st mid (n2w 88) val (proj1 M) eq_refl Call) as(p & Ptr & Room & Lim & -> & Mem & G) end.
change(heap_ptr_at s p) in Ptr;unfold heap_ptr_at in Hp,Ptr;rewrite Hp in Ptr;injection Ptr as <-.
specialize(Room Fit);change(w2n tab+88<=w2n(heap_next tab(n2w 88))) in Room.
lazymatch type of Body with evaluate(_,?st)=_=>set(bound:=st) in * end.
intros cell Low;change(memory last cell=memory s cell);rewrite(checked_header_prefix bound last tab ret (mapped_preserved _ _ _ _ Call M) (bind_same _ _ _) ltac:(pose proof(w2n_lt(heap_next tab(n2w 88)));lia) Body cell Low).
change(memory mid cell=memory s cell);rewrite Mem;reflexivity.
Qed.
End Qz844.

Module Qz845.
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
Import alignment.
Import Qzf Qzd Qzb Qz1e Qz83d Qz83f Qz840 Qz7e Qz5cd Qz843 Qz8e Qz99.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Parameters.
Import Qz844 Qz1a0 Qz9b Qz432 Qz5ca Qzed Qz382 Qz258 Qz171 Qz2c1 Qzc0 Qz96 Qzb0.
Definition allocated_cell_safe {F}(p:prog 64):=forall(s t:state 64 F)a,
mapped s ->allocated_through(w2n a+8)(globals s) ->evaluate(p,s)=(None,t) ->memory t a=memory s a.
Lemma allocated_call_safe {F} kind key f args:(f=strlit "htab_new" \/f=strlit "alloc") ->
@allocated_cell_safe F (Call(Some(Some(kind,key),None))f args).
Proof.
intros Fn s t a M (hp & Hp & Low & Hi) E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E.
destruct(extra.OPT_MMAP _ _) as[vs|];[|discriminate E].
destruct(lookup_code _ _ _) as[[pc[ls rt]]|] eqn:L;[|discriminate E].
destruct(clock s=?0);[discriminate E|];rewrite fix_clock_evaluate in E.
destruct(evaluate(pc,set_locals ls(dec_clock s))) as[[r|]z] eqn:Run;[destruct r|];try discriminate E.
destruct(negb _) in E;[discriminate E|];destruct(is_valid_value _ _ _ _) in E;[injection E as <-|discriminate E].
assert(Mem:memory z a=memory s a).
{ rewrite(proj1 M) in L;destruct Fn as[-> | ->].
- assert(D:FLOOKUP guest_table(strlit "htab_new")=Some([(strlit "key_len",One);(strlit "cap",One)],(function_body guestFn_htab_new,One))) by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite D in L;destruct(_ && _)%bool in L;[|discriminate L]. injection L as P _ _;subst pc.
exact(constructor_heap_prefix (set_locals ls(dec_clock s)) z hp _ M Hp Hi Run a Low).
- rewrite(allocating_call_memory vs pc ls rt (dec_clock s) z _ L (proj1 M) Run);reflexivity. }
destruct kind;exact Mem.
Qed.
Lemma assigned_global_memory {F} key e:@allocated_cell_safe F (Assign Global key e).
Proof.
intros s t a M Hp Run;rewrite evaluate_eqn in Run;cbn [evaluate_body] in Run;destruct(eval s e);[|discriminate Run].
destruct(is_valid_value _ _ _ _);[injection Run as <-;reflexivity|discriminate Run].
Qed.
End Qz845.

Module Qz846.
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
Import alignment.
Import Qzf Qzd Qzb Qz1e Qz83d Qz83f Qz840 Qz7e Qz5cd Qz843 Qz8e Qz99.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Parameters.
Import Qz844 Qz1a0 Qz9b Qz432 Qz5ca Qzed Qz382 Qz258 Qz171 Qz2c1 Qzc0 Qz96 Qzb0.
Import Qz845 Qz257.
Definition field_constructors(f:funname):=bool_decide(f=strlit "alloc")||bool_decide(f=strlit "trap_with")||bool_decide(f=strlit "htab_new").
Definition global_field key w:exp 64:=Op Add[Var Global key;panLang.Const w].
Definition field_cell_safe {F}(key:varname)(p:prog 64):=forall(s t:state 64 F)(a ptr:word 64),
mapped s ->allocated_through(w2n a+8)(globals s) ->FLOOKUP(globals s)key=Some(ValWord ptr) ->
w2n a+8<=w2n ptr ->w2n ptr<=w2n heap_limit ->evaluate(p,s)=(None,t) ->memory t a=memory s a.
Lemma field_cell_call {F} key p:@allocated_cell_safe F p ->@field_cell_safe F key p.
Proof. intros P s t a ptr M F0 K Lo Hi Run;exact(P s t a M F0 Run). Qed.
Lemma field_cell_store {F} key w e:w2n w<128 ->@field_cell_safe F key (Store(global_field key w)e).
Proof.
intros Small s t a ptr M H K Low High E.
apply(store_above s t (global_field key w) e (ptr+w)%w (w2n ptr) M).
- unfold global_field;cbn [eval extra.OPT_MMAP];rewrite K;change(Some(ValWord(ptr+(w+n2w 0))%w)=Some(ValWord(ptr+w)%w));rewrite(proj1 WORD_ADD_0);reflexivity.
- rewrite <- (n2w_w2n w) at 1;rewrite frame_slot_offset;[lia|change(w2n heap_limit) with 2952790016 in High;change(dimword 64) with 18446744073709551616;lia].
- exact E.
- lia.
Qed.
Definition field_tail_safe {F} key (p:prog 64):=forall(s t:state 64 F)(a ptr:word 64)ret,
mapped s ->allocated_through(w2n a+8)(globals s) ->FLOOKUP(globals s)key=Some(ValWord ptr) ->
w2n a+8<=w2n ptr ->w2n ptr<=w2n heap_limit ->evaluate(p,s)=(Some(panSem.Return ret),t) ->memory t a=memory s a.
Lemma field_tail_return {F} key e:@field_tail_safe F key(panLang.Return e).
Proof. intros s t a ptr ret M H K L B E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E;destruct(eval s e);[destruct(_<=?_)|];try discriminate E;injection E as _ <-;reflexivity. Qed.
Lemma field_tail_sequence {F} key head tail:falls_through head=true ->arena_check table_floor_env head=true ->
List.forallb(entry_ok key field_constructors)(functions guestAst)=true ->keeps_key key field_constructors head=true ->@field_cell_safe F key head ->
@field_tail_safe F key tail ->@field_tail_safe F key(Seq head tail).
Proof.
intros Fall Check Closed Key Head Tail s t a ptr ret M Floor K L Hi E.
destruct(returning_sequence head tail s t ret Fall E) as(u & H & T).
rewrite(Tail u t a ptr ret (mapped_preserved _ _ _ _ H M) (table_run_floor s u head _ _ Check M Floor H (or_introl eq_refl))
ltac:(rewrite(run_keeps_key key _ Closed (head,s) (proj1 M) Key _ _ H);exact K) L Hi T).
exact(Head s u a ptr M Floor K L Hi H).
Qed.
Fixpoint after_global_alloc key(p:prog 64):option(prog 64):=match p with
|Seq a b=>match a with Call(Some(Some(Global,k),None)) f _=>if bool_decide(k=key /\f=strlit "alloc")then Some b else after_global_alloc key b
|_=>after_global_alloc key b end
|Dec _ _ _ b|DecCall _ _ _ _ b=>after_global_alloc key b|_=>None end.
Definition block_state_fields:=match after_global_alloc(strlit "bs")(function_body guestFn_state_init) with Some p=>p|_=>panLang.Skip end.
Example block_state_unchanged_by_tables:List.forallb(entry_ok(strlit "bs")field_constructors)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Theorem block_state_fields_preserve_input {F}:@field_tail_safe F(strlit "bs")block_state_fields.
Proof.
unfold block_state_fields,after_global_alloc,function_body;cbn [guestFn_state_init body].
repeat first[apply field_tail_return|apply field_tail_sequence;[reflexivity|vm_compute;reflexivity|exact block_state_unchanged_by_tables|vm_compute;reflexivity|
first[apply field_cell_store;vm_compute;reflexivity|apply field_cell_call;first[apply assigned_global_memory|apply allocated_call_safe;first[left;reflexivity|right;reflexivity]]]|]].
Qed.
End Qz846.

Module Qz847.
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
Import Qzf Qzd Qzb Qz8a Qzb0 Qz1e Qza1 Qza2 Qz8e Qz3c6 Qz9b Qz2e9 Qz9c Qz96 Qz19b Qz3cf Qz7b2 Qzc0 Qz197 Qz9d Qz1a0.

Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qz1d0 Qz1dd Qz209 Qz7d2 Qz7d8 Qz7b0 Qz7d6 Qz7ca Qz7ad Qz15.

Import Qz7da Qz7d9 Qz7b1.
Import Qz1e3 Qz7db Qz7ee Qz7ef Qz7e9 Qz5bd Qz19f Qz1c0 Qz1b6 Qz1a0.
Import Qz7f0 Qz7f2 Qz7f1 Qza0.
Import Qz7f3 Qz51e Qz5da Qz432.
Import Qz5bf Qz5be Qz55b.
Import alignment.
Import Qz7f4 Qz7f5 Qz382.
Import Qz5c9.
Import Qz7f6 Qz525 Qz5c7.

Import Qz7fc Qz7fb.

Import Qz7fd Qz802.
Local Abbreviation union_body := (function_body guestFn_htab_union_into).
Local Abbreviation setter := (function_body guestFn_htab_set).
Import Qz803 Qz81b Qz819 Qz818.
Import Qz81c Qz19a Qz1bd Qz80b.
Import Qz81d Qz195 Qz531 Qz198 Qz537 Qz570 Qz595 Qz559 Qz545 Qz591 Qz52e Qz12c.
Import Qz81e Qz81f Qz83a Qz838 Qz82c Qz834.
Import Qz83b Qz822 Qz5ca Qz823 Qz83c Qz820 Qz846.
Definition no_segments (_:word 64)(_:N):Prop:=False.
Definition table_constructor_ok size stride half:=
let cap:=2*half in bool_decide(1<=half /\(cap+1)*32<dimword 64 /\table_stride(n2w size)=n2w stride /\
size<=stride /\(cap+1)*stride<dimword 64).
Definition constructor_operands size half:list(exp 64):=[panLang.Const(n2w size);panLang.Const(n2w(2*half))].
Definition local_table_constructor size half:prog 64:=panLang.Call(Some(Some(Local,strlit "t"),None))(strlit "htab_new")(constructor_operands size half).
Definition created_table {F}(s:state 64 F) tab stop size stride:=
heap_ptr_at s stop /\aligned 3 stop /\ w2n tab+88<=w2n stop<=w2n heap_limit /\
empty_owned_table s stop tab size stride no_segments.

Theorem returned_record_constructor {F}(s t:state 64 F) tab size stride half ret:
mapped s ->heap_ptr_at s tab ->sourceBase<=w2n tab ->w2n tab<=w2n heap_limit ->aligned 3 tab ->
table_constructor_ok size stride half=true ->has_word s(strlit "key_len")(n2w size) ->
has_word s(strlit "cap")(n2w(2*half)) ->evaluate(function_body guestFn_htab_new,s)=(Some(panSem.Return ret),t) ->
ret=ValWord tab /\exists stop,created_table t tab stop size stride.
Proof.
intros M Hp Base Limit Al Ok K C Run;apply bool_decide_spec in Ok as(Min & Fit & Str & W & Size).
destruct(construct_owned_destination s t tab size stride half ret no_segments M Hp Base Limit Al K C Min Fit Str W Size
ltac:(intros b len X;contradiction) Run) as(Id & stop & Ptr & A & Grow & Empty).
pose proof Empty as(ks & ns & ord & h & ((Floor & NR & _) & _) & _ & _ & _ & _ & _ & _ & End & _).
assert(Credit:allocated_through(w2n tab)(globals t)).
{ apply(table_run_floor s t (function_body guestFn_htab_new) (Some(panSem.Return ret)) _ ltac:(vm_compute;reflexivity) M);[exists tab;split;[exact Hp|lia]|exact Run|right;exists ret;reflexivity]. }
destruct Credit as(q & P & Low & Fits);rewrite Ptr in P;injection P as <-.
split;[exact Id|exists stop;split;[exact Ptr|split;[exact A|split;[lia|exact Empty]]]].
Qed.

Lemma record_constructor_call {F}(s t:state 64 F) tab size stride half:
mapped s ->heap_ptr_at s tab ->sourceBase<=w2n tab ->w2n tab<=w2n heap_limit ->aligned 3 tab ->
table_constructor_ok size stride half=true ->evaluate(local_table_constructor size half,s)=(None,t) ->
has_word t(strlit "t")tab /\(exists stop,created_table t tab stop size stride) /\
forall a,w2n a+8<=w2n tab ->memory t a=memory s a.
Proof.
intros M Hp Low Hi Al Ok Run;destruct(returning_local_call s t (Some(strlit "t")) _ _ Run) as(p & ls & sh & ret & fin & (vs & A & Lookup & Tick) & E & Frame & Loc).
cbn [constructor_operands extra.OPT_MMAP eval] in A;injection A as <-.
unfold lookup_code in Lookup;rewrite(proj1 M) in Lookup.
assert(D:FLOOKUP guest_table(strlit "htab_new")=Some([(strlit "key_len",One);(strlit "cap",One)],(function_body guestFn_htab_new,One))) by(vm_compute;reflexivity).
rewrite D in Lookup;destruct(_ && _)%bool in Lookup;[injection Lookup as <- <- <-|discriminate Lookup].
lazymatch type of E with evaluate(_,?st)=_=>set(en:=st) in E end.
destruct(returned_record_constructor en fin tab size stride half ret M Hp Low Hi Al Ok eq_refl eq_refl E) as(-> & stop & New).
split;[unfold has_word;rewrite Loc;cbn [restored_bindings];rewrite FLOOKUP_UPDATE;reflexivity|split].
- exists stop;change(created_table (state_frame t) tab stop size stride);rewrite Frame;exact New.
- intros a Fits;change(memory(state_frame t)a=memory s a);rewrite Frame;exact(fresh_table_keeps_cell en fin tab _ a M Hp Hi Fits E).
Qed.
End Qz847.

Module Qz848.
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
Import Qzf Qzd Qzb Qz8a Qzb0 Qz1e Qza1 Qza2 Qz8e Qz3c6 Qz9b Qz2e9 Qz9c Qz96 Qz19b Qz3cf Qz7b2 Qzc0 Qz197 Qz9d Qz1a0.

Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qz1d0 Qz1dd Qz209 Qz7d2 Qz7d8 Qz7b0 Qz7d6 Qz7ca Qz7ad Qz15.

Import Qz7da Qz7d9 Qz7b1.
Import Qz1e3 Qz7db Qz7ee Qz7ef Qz7e9 Qz5bd Qz19f Qz1c0 Qz1b6 Qz1a0.
Import Qz7f0 Qz7f2 Qz7f1 Qza0.
Import Qz7f3 Qz51e Qz5da Qz432.
Import Qz5bf Qz5be Qz55b.
Import alignment.
Import Qz7f4 Qz7f5 Qz382.
Import Qz5c9.
Import Qz7f6 Qz525 Qz5c7.

Import Qz7fc Qz7fb.

Import Qz7fd Qz802.
Local Abbreviation union_body := (function_body guestFn_htab_union_into).
Local Abbreviation setter := (function_body guestFn_htab_set).
Import Qz803 Qz81b Qz819 Qz818.
Import Qz81c Qz19a Qz80b.
Import Qz81d Qz195 Qz531 Qz198 Qz537 Qz570 Qz595 Qz559 Qz545 Qz591 Qz52e.
Import Qz81e Qz81f Qz83a Qz838 Qz82c Qz834.
Import Qz83b Qz822 Qz5ca Qz823 Qz83c Qz820 Qz846.
Import Qz847 Qz12c Qz1bd.
Lemma empty_header_transport {F}(s t:state 64 F) (hp stop tab:word 64) size stride owns:
empty_owned_table s hp tab size stride owns ->w2n hp<=w2n stop ->memaddrs t=memaddrs s ->
(forall off,off<=80 ->gas_cell t tab off=gas_cell s tab off) ->empty_owned_table t stop tab size stride owns.
Proof.
intros(ks & ns & ord & h & Layout & Head & Empty & Min & Ak & An & Ao & End & Sep) Grows Dom Cell.
pose proof Layout as((Floor & NR & OR) & KF & KN & Pc & Small & Len & Str & Ks & Ns & Count & Ord).
assert(Slot:forall off v,off<=80 ->leaf_table_slot s tab off v ->leaf_table_slot t tab off v).
{ intros off v O [D V];split;[rewrite Dom;exact D|rewrite Cell by exact O;exact V]. }
exists ks,ns,ord,h;split.
- pose proof(proj1 Layout) as Range;unfold insertion_table_layout;repeat first[assumption|solve[eapply Slot;[lia|assumption]]|split;[apply Slot;[lia|assumption]|]|split;[assumption|]].
- split;[intros off v Cases;apply Slot;[destruct Cases as [[= -> ->]|[[= -> ->]|[[= -> ->]|[= -> ->]]]];lia|apply Head;exact Cases]|].
split;[unfold root_known_empty;rewrite Cell by lia;exact Empty|].
split;[exact Min|split;[exact Ak|split;[exact An|split;[exact Ao|split;[lia|exact Sep]]]]].
Qed.

Record record_table:= {
record_offset:N; record_key_size:N; record_stride:N; record_half:N
}.
Definition install_field record row :=
panLang.Store (global_field record(n2w(record_offset row))) (Var Local(strlit "t")).
Definition stored_record_table {F}(s:state 64 F)(record tab endp:word 64)(row:record_table) :=
leaf_table_slot s record (record_offset row) tab /\w2n tab+88<=w2n endp /\
empty_owned_table s endp tab (record_key_size row)(record_stride row) no_segments.
Lemma table_field_store {F}(s t:state 64 F) record name tab endp width row:
FLOOKUP(globals s)name=Some(ValWord record) ->has_word s(strlit "t")tab ->
record_offset row+8<=width ->w2n record+width<=w2n tab ->created_table s tab endp (record_key_size row)(record_stride row) ->
evaluate(install_field name row,s)=(None,t) ->
stored_record_table t record tab endp row /\globals t=globals s /\locals t=locals s /\
forall a,a<>(record+n2w(record_offset row))%w ->memory t a=memory s a.
Proof.
intros Rec T Off Base (Hp & Al & Bounds & Layout) Run.
assert(Addr:eval s(global_field name(n2w(record_offset row)))=Some(ValWord(record+n2w(record_offset row))%w)).
{ unfold global_field;cbn [eval extra.OPT_MMAP];rewrite Rec;change(Some(ValWord(record+(n2w(record_offset row)+n2w 0))%w)=Some(ValWord(record+n2w(record_offset row))%w));rewrite(proj1 WORD_ADD_0);reflexivity. }
destruct(stored_scalar s t _ (Var Local(strlit "t")) _ (Word tab) Addr T Run) as(D & Cell & Other).
pose proof(proj1(evaluate_invariants _ _ _ _ Run)) as Dom.
assert(UG:locals t=locals s /\globals t=globals s) by(exact(store_keeps_bindings _ _ _ _ Run)).
split;[split;[split;[rewrite Dom;exact D|exact Cell]|split;[lia|]]|tauto].
apply(empty_header_transport s t endp endp tab _ _ _ Layout ltac:(lia) Dom).
intros k K;unfold gas_cell;apply Other;intro E;apply(f_equal w2n) in E.
rewrite !frame_slot_offset in E by(pose proof(w2n_lt endp);lia);lia.
Qed.
End Qz848.

Module Qz849.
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
Import Qzf Qzd Qzb Qz8a Qzb0 Qz1e Qza1 Qza2 Qz8e Qz3c6 Qz9b Qz2e9 Qz9c Qz96 Qz19b Qz3cf Qz7b2 Qzc0 Qz197 Qz9d Qz1a0.

Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qz1d0 Qz1dd Qz209 Qz7d2 Qz7d8 Qz7b0 Qz7d6 Qz7ca Qz7ad Qz15.

Import Qz7da Qz7d9 Qz7b1.
Import Qz1e3 Qz7db Qz7ee Qz7ef Qz7e9 Qz5bd Qz19f Qz1c0 Qz1b6 Qz1a0.
Import Qz7f0 Qz7f2 Qz7f1 Qza0.
Import Qz7f3 Qz51e Qz5da Qz432.
Import Qz5bf Qz5be Qz55b.
Import alignment.
Import Qz7f4 Qz7f5 Qz382.
Import Qz5c9.
Import Qz7f6 Qz525 Qz5c7.

Import Qz7fc Qz7fb.

Import Qz7fd Qz802.
Local Abbreviation union_body := (function_body guestFn_htab_union_into).
Local Abbreviation setter := (function_body guestFn_htab_set).
Import Qz803 Qz81b Qz819 Qz818.
Import Qz81c Qz19a Qz80b.
Import Qz81d Qz195 Qz531 Qz198 Qz537 Qz570 Qz595 Qz559 Qz545 Qz591 Qz52e.
Import Qz81e Qz81f Qz83a Qz838 Qz82c Qz834.
Import Qz83b Qz822 Qz5ca Qz823 Qz83c Qz820 Qz846.
Import Qz847 Qz12c Qz1bd.
Import Qz848.
Fixpoint records_in_order {F}(s:state 64 F)(base lo hi:word 64)(rows:list record_table):Prop:=
match rows with
|[]=>w2n lo<=w2n hi
|r::more=>exists tab stop,w2n lo<=w2n tab /\stored_record_table s base tab stop r /\
w2n stop<=w2n hi /\records_in_order s base stop hi more
end.
Definition outside_fields (base a:word 64)(rows:list record_table):=
forall r,List.In r rows ->a<>(base+n2w(record_offset r))%w.
Definition records_result {F}(s t:state 64 F)(base initial last:word 64) rows :=
heap_ptr_at t last /\aligned 3 last /\w2n initial<=w2n last<=w2n heap_limit /\
records_in_order t base initial last rows /\
forall a,w2n a+8<=w2n initial ->outside_fields base a rows ->memory t a=memory s a.

Lemma prepend_stored_table {F}(s u t:state 64 F) base tab stop last width row rows:
(forall r,List.In r (row::rows) ->record_offset r+8<=width) ->
(forall r,List.In r rows ->record_offset r<>record_offset row) ->
w2n base+width<=w2n tab ->stored_record_table u base tab stop row ->
memaddrs t=memaddrs u ->
(forall a,w2n a+8<=w2n tab ->a<>(base+n2w(record_offset row))%w ->memory u a=memory s a) ->
records_result u t base stop last rows ->records_result s t base tab last(row::rows).
Proof.
intros Size Fresh Before (Slot & Range & Layout) Dom Prefix (Hp & Al & End & Built & Frame).
pose proof(Size row (or_introl eq_refl)) as Off.
pose proof(w2n_lt tab) as Fit.
assert(Field:memory t(base+n2w(record_offset row))%w=memory u(base+n2w(record_offset row))%w).
{ apply Frame;[rewrite frame_slot_offset by lia;lia|].
intros r Member E;specialize(Fresh r Member);specialize(Size r(or_intror Member));apply(f_equal w2n) in E;rewrite !frame_slot_offset in E by lia;lia. }
assert(Head:forall k,k<=80 ->gas_cell t tab k=gas_cell u tab k).
{ intros k K;unfold gas_cell;apply Frame;[rewrite frame_slot_offset by(pose proof(w2n_lt stop);lia);lia|].
intros r Member E;specialize(Size r(or_intror Member));apply(f_equal w2n) in E;
rewrite !frame_slot_offset in E by(pose proof(w2n_lt stop);lia);lia. }
split;[exact Hp|split;[exact Al|split;[lia|split]]].
- exists tab,stop;split;[lia|split;[|split;[lia|exact Built]]].
split;[destruct Slot as(D & C);split;[rewrite Dom;exact D|unfold gas_cell;rewrite Field;exact C]|split;[exact Range|]].
exact(empty_header_transport u t stop stop tab _ _ _ Layout ltac:(lia) Dom Head).
- intros a Low Apart;rewrite Frame;[apply Prefix;[exact Low|apply(Apart row);now left]|lia|intros r I;apply(Apart r);now right].
Qed.
End Qz849.

Module Qz84a.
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
Import Qzf Qzd Qzb Qz8a Qzb0 Qz1e Qza1 Qza2 Qz8e Qz3c6 Qz9b Qz2e9 Qz9c Qz96 Qz19b Qz3cf Qz7b2 Qzc0 Qz197 Qz9d Qz1a0.

Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qz1d0 Qz1dd Qz209 Qz7d2 Qz7d8 Qz7b0 Qz7d6 Qz7ca Qz7ad Qz15.

Import Qz7da Qz7d9 Qz7b1.
Import Qz1e3 Qz7db Qz7ee Qz7ef Qz7e9 Qz5bd Qz19f Qz1c0 Qz1b6 Qz1a0.
Import Qz7f0 Qz7f2 Qz7f1 Qza0.
Import Qz7f3 Qz51e Qz5da Qz432.
Import Qz5bf Qz5be Qz55b.
Import alignment.
Import Qz7f4 Qz7f5 Qz382.
Import Qz5c9.
Import Qz7f6 Qz525 Qz5c7.

Import Qz7fc Qz7fb.

Import Qz7fd Qz802.
Local Abbreviation union_body := (function_body guestFn_htab_union_into).
Local Abbreviation setter := (function_body guestFn_htab_set).
Import Qz803 Qz81b Qz819 Qz818.
Import Qz81c Qz19a Qz80b.
Import Qz81d Qz195 Qz531 Qz198 Qz537 Qz570 Qz595 Qz559 Qz545 Qz591 Qz52e.
Import Qz81e Qz81f Qz83a Qz838 Qz82c Qz834.
Import Qz83b Qz822 Qz5ca Qz823 Qz83c Qz820.
Import Qz847 Qz12c Qz1bd.
Import Qz848.
Import Qz2c1 Qzc4 Qz849 Qz257 Qz845 Qz846.
Definition record_chain name row tail:prog 64:=
Seq(local_table_constructor(record_key_size row)(record_half row))(Seq(install_field name row)tail).
Definition record_tail_contract {F}(name:varname) width rows (p:prog 64):=
forall(s t:state 64 F)(base hp:word 64)ret,
mapped s ->FLOOKUP(globals s)name=Some(ValWord base) ->heap_ptr_at s hp ->aligned 3 hp ->
sourceBase<=w2n hp ->w2n base+width<=w2n hp ->w2n hp<=w2n heap_limit ->
evaluate(p,s)=(Some(panSem.Return ret),t) ->
exists stop,records_result s t base hp stop rows.
Definition installed_record_name n:=n=strlit "ts" \/n=strlit "bs".
Lemma record_constructors_closed n:installed_record_name n ->
forallb(entry_ok n field_constructors)(functions guestAst)=true.
Proof. intros [->| ->];vm_compute;reflexivity. Qed.

Lemma put_created_record_field {F} name width rows (row:record_table) tail:
(forall r,List.In r(row::rows) ->record_offset r+8<=width) ->
(forall r,List.In r rows ->record_offset r<>record_offset row) ->
@record_tail_contract F name width rows tail ->
forall(s t:state 64 F) base tab hp ret,
mapped s ->FLOOKUP(globals s)name=Some(ValWord base) ->has_word s(strlit "t")tab ->
sourceBase<=w2n tab ->w2n base+width<=w2n tab ->created_table s tab hp(record_key_size row)(record_stride row) ->
evaluate(Seq(install_field name row)tail,s)=(Some(panSem.Return ret),t) ->
exists stop,records_result s t base tab stop(row::rows).
Proof.
intros Width Dist IH s t base tab hp ret M G T Low Room Created E.
destruct(return_after_store _ _ _ _ _ _ E) as(u & Write & Tail).
destruct(table_field_store s u base name tab hp width row G T (Width row (or_introl eq_refl)) Room Created Write)
as(Stored & Globals & Loc & Other).
destruct Created as(Ptr & Al & End & _).
destruct(IH u t base hp ret (mapped_preserved _ _ _ _ Write M) ltac:(rewrite Globals;exact G)
ltac:(unfold heap_ptr_at in *;rewrite Globals;exact Ptr) Al ltac:(lia) ltac:(lia) ltac:(lia) Tail) as(stop & Post).
exists stop;exact(prepend_stored_table s u t base tab hp stop width row rows Width Dist Room Stored
(proj1(evaluate_invariants _ _ _ _ Tail)) (fun a _ X=>Other a X) Post).
Qed.
Lemma record_chain_sound {F} name width rows (row:record_table) tail:
installed_record_name name ->table_constructor_ok (record_key_size row)(record_stride row)(record_half row)=true ->
(forall r,List.In r(row::rows) ->record_offset r+8<=width) ->
(forall r,List.In r rows ->record_offset r<>record_offset row) ->
@record_tail_contract F name width rows tail ->@record_tail_contract F name width(row::rows)(record_chain name row tail).
Proof.
intros Name Ok Width Dist IH s t base hp ret M G Ptr Al Low Room Limit Run.
unfold record_chain in Run.
destruct(returning_sequence (local_table_constructor (record_key_size row)(record_half row)) _ _ _ _ eq_refl Run) as(mid & New & Tail).
destruct(record_constructor_call s mid hp _ _ _ M Ptr Low Limit Al Ok New) as(T & (endp & Created) & Old).
assert(Gmid:FLOOKUP(globals mid)name=Some(ValWord base)).
{ rewrite(run_keeps_key name field_constructors (record_constructors_closed name Name)
(local_table_constructor (record_key_size row)(record_half row),s)(proj1 M) eq_refl _ _ New);exact G. }
destruct(put_created_record_field name width rows row tail Width Dist IH mid t base hp endp ret
(mapped_preserved _ _ _ _ New M) Gmid T Low Room Created Tail) as(stop & H & A & E & Tables & Frame).
exists stop;split;[exact H|split;[exact A|split;[exact E|split;[exact Tables|]]]].
intros a B X;rewrite Frame by assumption;exact(Old a B).
Qed.
End Qz84a.

Module Qz84b.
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
Import Qzf Qzd Qzb Qz8a Qzb0 Qz1e Qza1 Qza2 Qz8e Qz3c6 Qz9b Qz2e9 Qz9c Qz96 Qz19b Qz3cf Qz7b2 Qzc0 Qz197 Qz9d Qz1a0.

Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qz1d0 Qz1dd Qz209 Qz7d2 Qz7d8 Qz7b0 Qz7d6 Qz7ca Qz7ad Qz15.

Import Qz7da Qz7d9 Qz7b1.
Import Qz1e3 Qz7db Qz7ee Qz7ef Qz7e9 Qz5bd Qz19f Qz1c0 Qz1b6 Qz1a0.
Import Qz7f0 Qz7f2 Qz7f1 Qza0.
Import Qz7f3 Qz51e Qz5da Qz432.
Import Qz5bf Qz5be Qz55b.
Import alignment.
Import Qz7f4 Qz7f5 Qz382.
Import Qz5c9.
Import Qz7f6 Qz525 Qz5c7.

Import Qz7fc Qz7fb.

Import Qz7fd Qz802.
Local Abbreviation union_body := (function_body guestFn_htab_union_into).
Local Abbreviation setter := (function_body guestFn_htab_set).
Import Qz803 Qz81b Qz819 Qz818.
Import Qz81c Qz19a Qz80b.
Import Qz81d Qz195 Qz531 Qz198 Qz537 Qz570 Qz595 Qz559 Qz545 Qz591 Qz52e.
Import Qz81e Qz81f Qz83a Qz838 Qz82c Qz834.
Import Qz83b Qz822 Qz5ca Qz823 Qz83c Qz820.
Import Qz847 Qz12c Qz1bd.
Import Qz848.
Import Qz2c1 Qzc4 Qz849 Qz257 Qz845 Qz846.
Import Qz84a.
Definition record_bind name row tail:prog 64:=DecCall(strlit "t")One(strlit "htab_new")(constructor_operands (record_key_size row)(record_half row))(Seq(install_field name row)tail).

Lemma records_ignore_locals {F}(s t:state 64 F) base lo hi rows:
state_frame s=state_frame t ->records_in_order s base lo hi rows ->records_in_order t base lo hi rows.
Proof.
intros Eq;revert lo;induction rows as[|r rs IH];intros lo H;[exact H|].
destruct H as(tab & stop & Begin & Stored & Bound & Tail).
exists tab,stop;split;[exact Begin|split;[|split;[exact Bound|exact(IH stop Tail)]]].
change(stored_record_table(state_frame t)base tab stop r);rewrite <-Eq;exact Stored.
Qed.
Lemma record_bind_sound {F} name width rows (row:record_table) tail:
installed_record_name name ->table_constructor_ok (record_key_size row)(record_stride row)(record_half row)=true ->
(forall r,List.In r(row::rows) ->record_offset r+8<=width) ->
(forall r,List.In r rows ->record_offset r<>record_offset row) ->
@record_tail_contract F name width rows tail ->@record_tail_contract F name width(row::rows)(record_bind name row tail).
Proof.
intros Name Ok Width Dist IH s t base hp ret M G Ptr Al Low Room Limit Run.
destruct(returned_bind_state _ _ _ _ _ _ _ _ Run) as(vs & p & ls & sh & value & mid & fin & A & L & New & Tail & ->).
cbn [constructor_operands extra.OPT_MMAP eval] in A;injection A as <-.
unfold lookup_code in L;rewrite(proj1 M) in L.
assert(D:FLOOKUP guest_table(strlit "htab_new")=Some([(strlit "key_len",One);(strlit "cap",One)],(function_body guestFn_htab_new,One))) by(vm_compute;reflexivity).
rewrite D in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of New with evaluate(_,?st)=_=>set(en:=st) in New end.
destruct(returned_record_constructor en mid hp _ _ _ value M Ptr Low Limit Al Ok eq_refl eq_refl New) as(-> & endp & Created).
lazymatch type of Tail with evaluate(_,?st)=_=>set(pre:=st) in Tail end.
assert(Binding:FLOOKUP(globals pre)name=Some(ValWord base)).
{ change(FLOOKUP(globals mid)name=Some(ValWord base));rewrite(run_keeps_key name field_constructors
(record_constructors_closed name Name)(function_body guestFn_htab_new,en)(proj1 M) ltac:(vm_compute;reflexivity) _ _ New);exact G. }
destruct(put_created_record_field name width rows row tail Width Dist IH pre fin base hp endp ret
(mapped_preserved _ _ _ _ New M) Binding (bind_same _ _ _) Low Room Created Tail) as(stop & H & A & E & Tables & Frame).
exists stop;split;[exact H|split;[exact A|split;[exact E|split;[exact(records_ignore_locals fin (leave_local s fin (strlit "t")) base hp stop _ eq_refl Tables)|]]]].
intros a B X;change(memory fin a=memory s a);rewrite Frame by assumption;exact(fresh_table_keeps_cell en mid hp _ a M Ptr Limit B New).
Qed.
Fixpoint plan_fields_ok width (rows:list record_table):bool:=match rows with
|[]=>true
|r::rs=>table_constructor_ok(record_key_size r)(record_stride r)(record_half r) &&
(record_offset r+8<=?width) && forallb(fun k=>negb(record_offset k=?record_offset r))rs &&
plan_fields_ok width rs end.
Lemma planned_offsets width rows:plan_fields_ok width rows=true ->forall r,List.In r rows ->record_offset r+8<=width.
Proof.
induction rows as[|h tl IH];intros Check r In;[contradiction|];cbn [plan_fields_ok] in Check;
repeat rewrite andb_true_iff in Check;destruct Check as(((_ & B) & _) & C).
destruct In as[<-|In];[now apply N.leb_le|exact(IH C r In)].
Qed.
Lemma plan_head width row rows:plan_fields_ok width (row::rows)=true ->
table_constructor_ok(record_key_size row)(record_stride row)(record_half row)=true /\
(forall r,List.In r(row::rows) ->record_offset r+8<=width) /\
(forall r,List.In r rows ->record_offset r<>record_offset row) /\plan_fields_ok width rows=true.
Proof.
intros C;pose proof(planned_offsets width _ C) as Bound;cbn [plan_fields_ok] in C;repeat rewrite andb_true_iff in C.
destruct C as(((Ok & _) & Different) & Good);split;[exact Ok|split;[exact Bound|split;[|exact Good]]].
rewrite forallb_forall in Different;intros r In;specialize(Different r In);apply negb_true_iff,N.eqb_neq in Different;exact Different.
Qed.
Theorem checked_record_chain {F} name width rows tail:
installed_record_name name ->plan_fields_ok width rows=true ->@record_tail_contract F name width [] tail ->
@record_tail_contract F name width rows (fold_right(record_chain name)tail rows).
Proof.
intros Name;induction rows as[|r rs IH];intros Check End;[exact End|].
destruct(plan_head width r rs Check) as(Ok & B & D & More).
apply(record_chain_sound name width rs r _ Name Ok B D);exact(IH More End).
Qed.
End Qz84b.

Module Qz84c.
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
Import Qzf Qzd Qzb Qz8a Qzb0 Qz1e Qza1 Qza2 Qz8e Qz3c6 Qz9b Qz2e9 Qz9c Qz96 Qz19b Qz3cf Qz7b2 Qzc0 Qz197 Qz9d Qz1a0.

Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qz1d0 Qz1dd Qz209 Qz7d2 Qz7d8 Qz7b0 Qz7d6 Qz7ca Qz7ad Qz15.

Import Qz7da Qz7d9 Qz7b1.
Import Qz1e3 Qz7db Qz7ee Qz7ef Qz7e9 Qz5bd Qz19f Qz1c0 Qz1b6 Qz1a0.
Import Qz7f0 Qz7f2 Qz7f1 Qza0.
Import Qz7f3 Qz51e Qz5da Qz432.
Import Qz5bf Qz5be Qz55b.
Import alignment.
Import Qz7f4 Qz7f5 Qz382.
Import Qz5c9.
Import Qz7f6 Qz525 Qz5c7.

Import Qz7fc Qz7fb.

Import Qz7fd Qz802.
Local Abbreviation union_body := (function_body guestFn_htab_union_into).
Local Abbreviation setter := (function_body guestFn_htab_set).
Import Qz803 Qz81b Qz819 Qz818.
Import Qz81c Qz19a Qz80b.
Import Qz81d Qz195 Qz531 Qz198 Qz537 Qz570 Qz595 Qz559 Qz545 Qz591 Qz52e.
Import Qz81e Qz81f Qz83a Qz838 Qz82c Qz834.
Import Qz83b Qz822 Qz5ca Qz823 Qz83c Qz820.
Import Qz847 Qz12c Qz1bd.
Import Qz848.
Import Qz2c1 Qzc4 Qz849 Qz257 Qz845 Qz846.
Import Qz84a.
Import Qz84b.
Theorem record_sequence_prefix {F} name width rows tail (s t:state 64 F) base hp ret:
installed_record_name name ->plan_fields_ok width rows=true ->mapped s ->
FLOOKUP(globals s)name=Some(ValWord base) ->heap_ptr_at s hp ->aligned 3 hp ->
sourceBase<=w2n hp ->w2n base+width<=w2n hp ->w2n hp<=w2n heap_limit ->
evaluate(fold_right(record_chain name)tail rows,s)=(Some(panSem.Return ret),t) ->
exists mid stop,records_result s mid base hp stop rows /\mapped mid /\memaddrs mid=memaddrs s /\
FLOOKUP(globals mid)name=Some(ValWord base) /\evaluate(tail,mid)=(Some(panSem.Return ret),t).
Proof.
intros Name;revert s hp;induction rows as[|row rows IH];intros s hp Good M G Ptr Al Low Room Limit Run.
- exists s,hp;split;[split;[exact Ptr|split;[exact Al|split;[lia|split;[change(w2n hp<=w2n hp);lia|reflexivity]]]]|auto].
- destruct(plan_head _ _ _ Good) as(Ok & Width & Fresh & Checked).
change(evaluate(record_chain name row (fold_right(record_chain name)tail rows),s)=(Some(panSem.Return ret),t)) in Run.
unfold record_chain in Run;destruct(returning_sequence (local_table_constructor _ _) _ _ _ _ eq_refl Run) as(after & C & Rest).
destruct(return_after_store _ _ _ _ _ _ Rest) as(u & Write & More).
destruct(record_constructor_call s after hp _ _ _ M Ptr Low Limit Al Ok C) as(T & (hi & Created) & Old).
assert(Ga:FLOOKUP(globals after)name=Some(ValWord base)).
{ rewrite(run_keeps_key name field_constructors (record_constructors_closed name Name)
(local_table_constructor(record_key_size row)(record_half row),s)(proj1 M) eq_refl _ _ C);exact G. }
destruct(table_field_store after u base name hp hi width row Ga T (Width row(or_introl eq_refl)) Room Created Write)
as(Stored & Globals & Loc & Other).
destruct Created as(H & Align & Limit2 & _).
destruct(IH u hi Checked (mapped_preserved _ _ _ _ Write(mapped_preserved _ _ _ _ C M))
ltac:(rewrite Globals;exact Ga) ltac:(unfold heap_ptr_at in *;rewrite Globals;exact H)
Align ltac:(lia) ltac:(lia) ltac:(lia) More) as(mid & stop & Post & Mm & Dom & Gm & Tail).
exists mid,stop;split.
+ apply(prepend_stored_table s u mid base hp hi stop width row rows Width Fresh Room Stored Dom);[|exact Post].
intros a B X;rewrite Other by exact X;exact(Old a B).
+ split;[exact Mm|split;[rewrite Dom,(proj1(evaluate_invariants _ _ _ _ Write)),(proj1(evaluate_invariants _ _ _ _ C));reflexivity|auto]].
Qed.
End Qz84c.

Module Qz84d.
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
Import Qzf Qzd Qzb Qz8a Qzb0 Qz1e Qza1 Qza2 Qz8e Qz3c6 Qz9b Qz2e9 Qz9c Qz96 Qz19b Qz3cf Qz7b2 Qzc0 Qz197 Qz9d Qz1a0.

Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qz1d0 Qz1dd Qz209 Qz7d2 Qz7d8 Qz7b0 Qz7d6 Qz7ca Qz7ad Qz15.

Import Qz7da Qz7d9 Qz7b1.
Import Qz1e3 Qz7db Qz7ee Qz7ef Qz7e9 Qz5bd Qz19f Qz1c0 Qz1b6 Qz1a0.
Import Qz7f0 Qz7f2 Qz7f1 Qza0.
Import Qz7f3 Qz51e Qz5da Qz432.
Import Qz5bf Qz5be Qz55b.
Import alignment.
Import Qz7f4 Qz7f5 Qz382.
Import Qz5c9.
Import Qz7f6 Qz525 Qz5c7.

Import Qz7fc Qz7fb.

Import Qz7fd Qz802.
Local Abbreviation union_body := (function_body guestFn_htab_union_into).
Local Abbreviation setter := (function_body guestFn_htab_set).
Import Qz803 Qz81b Qz819 Qz818.
Import Qz81c Qz19a Qz80b.
Import Qz81d Qz195 Qz531 Qz198 Qz537 Qz570 Qz595 Qz559 Qz545 Qz591 Qz52e.
Import Qz81e Qz81f Qz83a Qz838 Qz82c Qz834.
Import Qz83b Qz822 Qz823 Qz83c Qz820.
Import Qz847 Qz12c Qz1bd.
Import Qz848.
Import Qz2c1 Qzc4 Qz849 Qz257 Qz845 Qz846.
Import Qz5ca Qz383 Qz171 Qz84a Qz84b Qz84c Qz7f5 Qzed.
Definition block_rows:list record_table:=[
Build_record_table 8 20 24 128;Build_record_table 16 20 24 128;Build_record_table 24 52 56 128;
Build_record_table 32 20 24 32;Build_record_table 40 52 56 32;Build_record_table 48 32 32 32].
Definition account_index_table:=Build_record_table 72 20 24 128.
Definition set_zero_field off:prog 64:=panLang.Store(global_field(strlit "bs")(n2w off))(panLang.Const(n2w 0)).
Definition allocated_global key e:prog 64:=panLang.Call(Some(Some(Global,strlit key),None))(strlit "alloc")[e].
Definition journal_tail:prog 64:=
Seq(allocated_global "sk_buf" (panLang.Const(n2w 64)))
(Seq(Assign Global(strlit "journal_cap")(panLang.Const(n2w 524288)))
(Seq(allocated_global "journal" (Panop Mul[Var Global(strlit "journal_cap");panLang.Const(n2w 32)]))
(Seq(Assign Global(strlit "journal_n")(panLang.Const(n2w 0)))
(Seq(Assign Global(strlit "ts")(panLang.Const(n2w 0)))(panLang.Return(panLang.Const(n2w 0))))))).
Definition block_extra:=Seq(set_zero_field 56)(Seq(set_zero_field 64)(record_chain(strlit "bs")account_index_table journal_tail)).
Example block_initializer_shape:block_state_fields=Seq(panLang.Store(global_field(strlit "bs")(n2w 0))(Var Global(strlit "ws")))
(fold_right(record_chain(strlit "bs"))block_extra block_rows).
Proof. reflexivity. Qed.
Example block_rows_checked:plan_fields_ok 80 block_rows=true.
Proof. vm_compute;reflexivity. Qed.
Lemma protected_global_step {F} p q:
falls_through p=true ->arena_check allocator_only p=true ->arena_check table_floor_env p=true ->
keeps_key(strlit "bs")field_constructors p=true ->@allocated_cell_safe F p ->
@record_tail_contract F(strlit "bs")80 [] q ->@record_tail_contract F(strlit "bs")80 [](Seq p q).
Proof.
intros Fall Align Floor Stable Keep IH s t base hp ret M G Ptr Al Low Room Limit Run.
destruct(returning_sequence p q s t ret Fall Run) as(mid & Head & Tail).
destruct(table_run_floor s mid p None (w2n hp) Floor M ltac:(exists hp;split;[exact Ptr|lia]) Head (or_introl eq_refl)) as(h & H & B & End).
destruct(credit_check_sound _ unrelated_heap_alignment _ allocator_aligned_heap p Align s mid None M (ex_intro _ hp (conj Ptr Al)) Head Logic.I) as(h2 & P & Ah).
rewrite H in P;injection P as <-.
destruct(IH mid t base h ret (mapped_preserved _ _ _ _ Head M)
ltac:(rewrite(run_keeps_key _ _ block_state_unchanged_by_tables (p,s)(proj1 M)Stable _ _ Head);exact G) H Ah ltac:(lia) ltac:(lia) End Tail) as(stop & P & A & E & _ & Frame).
exists stop;split;[exact P|split;[exact A|split;[lia|split;[change(w2n hp<=w2n stop);lia|]]]].
intros a Bound X;rewrite Frame by(first[lia|exact X]);apply(Keep s mid a M);[exists hp;split;[exact Ptr|lia]|exact Head].
Qed.
Theorem journal_tail_checked {F}:@record_tail_contract F(strlit "bs")80 [] journal_tail.
Proof.
unfold journal_tail,allocated_global;repeat first[apply protected_global_step;[reflexivity|reflexivity|reflexivity|reflexivity|first[apply assigned_global_memory|apply allocated_call_safe;now right]|]].
intros s t base hp ret M G Ptr Al Low Room Limit Run;rewrite evaluate_eqn in Run;cbn [evaluate_body eval] in Run;injection Run as _ <-.
exists hp;split;[exact Ptr|split;[exact Al|split;[lia|split;[change(w2n hp<=w2n hp);lia|reflexivity]]]].
Qed.
End Qz84d.

Module Qz84e.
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
Import Qz384 Qz385 Qz1d0 Qz3b6 Qzf5 Qz2ff Qz2f3 Qzf3 Qz2f4 Qz21f Qz6f Qzf6.
Local Opaque evaluate.
Import Qz343 Qzc7 Qz250.
Import Ast.
Import Qz128 Qz137 Qz3de.
Import lemmas.
Import Qz8e.
Import alist.
Import panProps.
Import Qzb1 Qz3ab Qz3b2 Qz9d Qzb2 Qzc.
Import asm.
Import Qz3df Qzc4 Qz9c Qz136 Qzd5.
Import Qz3e0 Qz3e1.
Import Qz163 Qz22 Qz11 Qzf2 Qz76 Qz2c0 Qz3d6 Qza1 Qz32d.
Import Qzb4 Qz96.
Import Qz112 Qz3e4 Qzf0 Qz3e3.
Import Parameters.
Import Qz3e5 Qz3e7 Qz3e6 Qz3e8 Qz3e9.
Import Qz3ea.
Local Opaque guest_table.
Import Qz3eb Qz3ec Qz3ed.
Import Qz3ee.
Local Opaque guest_table.
Import Qz3ef Qz3f0 Qz3aa Qz258.
Import Qz3f1 Qz3f4 Qzcb.
Import Qz3f6 Qz3f5 Qz3f7 Qz3f8 Qz1d1 Qz332 Qz32c Qzaf.
Import Qz3f9 Qz452 Qz455 Qz456.
Import Qz457 Qz458 Qz41f Qz44f.
Import Qz248 Qz459 Qz45e Qz45d Qz428 Qz45c Qz45a Qz15 Qz462 Qz26 Qz45f.
Import Qz306 Qz307 Qz308.
Import Qz463 Qz30f Qz30c Qz309 Qz30a.
Import Qz465 Qz464 Qz5ec Qz348.
Import Qzf Qz1d0 Qz255 Qz1dd Qz256 ProtectedGlobal.
Import string.
Open Scope N_scope.


Import Qz257 Qz309.
Import Parameters.
Import Qz30a Qz30b Qz30c Qz30d Qz30e.
Import Qz30f Qz306 Qz307 Qz308 Qz248.
Import Qz1e3 Qz1a0 Qz9b Qz5ce Qz5ed Qz5da Qz5d8 Qz5cf Qz5cc.
Import alignment.
Import Qz5ef Qz45e Qz45d Qz462 Qz428.
Import Qz79e Qz79a Qz7a0 Qz34e Qz342 Qzb0.
Import panLang.
Import Qz7a6 Qz7a7 Qz466 Qz84d Qz341 Qz1d6.
Section FixedBuffer.
Variable key:mlstring.
Variable bytes:N.
Hypothesis sized:bytes<=scratchStart.
Definition buffer_alloc:prog 64:=Call(Some(Some(Global,key),None))(strlit "alloc")[Const(n2w bytes)].
Definition buffer_alloc_mark(p:prog 64):=match p with
|Call(Some(Some(Global,k),None)) f [Const n]=>bool_decide(k=key)&&bool_decide(f=strlit "alloc")&&bool_decide(n=n2w bytes)
|_=>false end.
Lemma buffer_alloc_selected:buffer_alloc_mark buffer_alloc=true.
Proof. unfold buffer_alloc_mark,buffer_alloc;repeat rewrite Bool.andb_true_iff;repeat split;apply bool_decide_spec;reflexivity. Qed.
Definition foreign_buffer_update(p:prog 64):=negb(compound_cmd p)&&negb(keeps_key key(fun _=>true)p)&&negb(buffer_alloc_mark p).
Hypothesis buffer_only_update:forallb(excluded_entry foreign_buffer_update(fun _=>true))(functions guestAst)=true.
Hypothesis buffer_alloc_heap_observer:forallb(excluded_entry buffer_alloc_mark writer_family)(functions guestAst)=true /\
forallb(excluded_entry buffer_alloc_mark init_only)(functions guestAst)=true.
Hypothesis buffer_alloc_callees:forallb(entry_ok key writer_family)(functions guestAst)=true.
Lemma buffer_alloc_exact p:buffer_alloc_mark p=true ->p=buffer_alloc.
Proof.
intro Q;unfold buffer_alloc_mark in Q;solve_mark_match Q;repeat rewrite Bool.andb_true_iff in Q;
destruct Q as((K & Fn) & N);apply bool_decide_spec in K,Fn,N;subst;reflexivity.
Qed.
Definition buffer_range (gs:fmap mlstring(panSem.v 64)):=exists w,FLOOKUP gs key=Some(ValWord w) /\w2n w+bytes<=scratchStart.
Lemma buffer_alloc_post {F}(s:state 64 F):code s=guest_table -> heap_in_range s ->global_post buffer_range 0 buffer_alloc s.
Proof.
intros C (hp & Hp & Lo & Fit & Align) r t Run Ok Low (old & Old & OldRange).
unfold buffer_alloc in Run;rewrite evaluate_eqn in Run;cbn [evaluate_body eval extra.OPT_MMAP option.OPTION_BIND] in Run.
destruct(lookup_code(code s)(strlit "alloc")[ValWord(n2w bytes)]) as[[p [ls rt]]|] eqn:L;[|injection Run as <- <-;contradiction].
destruct(clock s=?0);[injection Run as <- <-;contradiction|];rewrite fix_clock_evaluate in Run.
destruct(evaluate(p,set_locals ls(dec_clock s))) as[res fin] eqn:Body.
unfold lookup_code in L;rewrite C,alloc_lookup_fields in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
assert(G:FLOOKUP(globals fin)key=Some(ValWord old)).
{ lazymatch type of Body with evaluate(?body,?entry)=_=>rewrite(run_keeps_key _ _ buffer_alloc_callees (body,entry) C ltac:(apply(lookup_guest_entry _ _ _ _ _ _ buffer_alloc_callees alloc_lookup_fields);reflexivity) _ _ Body);exact Old end. }
destruct res as[[| | | |v|tag ex|event]|];try solve[injection Run as <- <-;contradiction || (exists old;split;assumption)].
destruct(negb _) in Run;[injection Run as <- <-;contradiction|];destruct(is_valid_value _ _ _ _) in Run;[injection Run as <- <-|injection Run as <- <-;contradiction].
lazymatch type of Body with evaluate(_,?entry)=_=>destruct(heap_alloc_return entry fin (n2w bytes) v C eq_refl Body) as(ptr & Start & Space & End & -> & _) end.
change(FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord ptr)) in Start;rewrite Hp in Start;injection Start as <-.
exists hp;split;[cbn [set_kvar set_global set_globals globals];rewrite FLOOKUP_UPDATE;destruct(decide(key=key));congruence|].
specialize(Space Fit);rewrite w2n_n2w,N.mod_small in Space by(unfold scratchStart in sized;change(dimword 64) with 18446744073709551616;lia);change(w2n heap_limit) with scratchStart in End;lia.
Qed.
Theorem reached_buffer_range {F}(start:state 64 F):mapped start ->base_addr start=n2w sourceBase ->
buffer_range(globals start) ->forall p s,reached Qz15.entry_call start p s ->buffer_range(globals s).
Proof.
intros M Base Initial;apply(global_at_sites [key] buffer_range).
- intros g h Same (w & W & Bound);exists w;rewrite(Same _ (or_introl eq_refl));auto.
- exact(proj1 M).
- intros p s At Simple;pose proof(excluded_reach foreign_buffer_update(fun _=>true)buffer_only_update Qz15.entry_call start p s (proj1 M) eq_refl At) as Good.
unfold foreign_buffer_update in Good;rewrite Simple in Good;cbn [negb andb] in Good.
destruct(keeps_key key(fun _=>true)p)eqn:Safe;[left;intros k [<-|[]];exact Safe|right].
assert(Mark:buffer_alloc_mark p=true) by(destruct(buffer_alloc_mark p);[reflexivity|discriminate Good]).
apply buffer_alloc_exact in Mark;subst p;apply buffer_alloc_post;[exact(path_code _ _ (proj1 M) _ _ At)|].
exact(source_selected_heap buffer_alloc_mark (proj1 buffer_alloc_heap_observer)(proj2 buffer_alloc_heap_observer)
eq_refl eq_refl eq_refl start s buffer_alloc M Base buffer_alloc_selected At).
- exact Initial.
Qed.
Hypothesis starts_zero:declared_literal key(n2w 0)false guestAst=true.
Lemma initialized_buffer_range {F}(s t:state 64 F):evaluate_decls s guestAst=Some t ->buffer_range(globals t).
Proof. intro D;exists(n2w 0);split;[apply(declared_literal_sound key _ guestAst s t false);[discriminate|exact D|exact starts_zero]|change(0+bytes<=scratchStart);exact sized]. Qed.

End FixedBuffer.
End Qz84e.

Module Qz84f.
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
Import Qz384 Qz385 Qz1d0 Qz3b6 Qzf5 Qz2ff Qz2f3 Qzf3 Qz2f4 Qz21f Qz6f Qzf6.
Local Opaque evaluate.
Import Qz343 Qzc7 Qz250.
Import Ast.
Import Qz128 Qz137 Qz3de.
Import lemmas.
Import Qz8e.
Import alist.
Import panProps.
Import Qzb1 Qz3ab Qz3b2 Qz9d Qzb2 Qzc.
Import asm.
Import Qz3df Qzc4 Qz9c Qz136 Qzd5.
Import Qz3e0 Qz3e1.
Import Qz163 Qz22 Qz11 Qzf2 Qz76 Qz2c0 Qz3d6 Qza1 Qz32d.
Import Qzb4 Qz96.
Import Qz112 Qz3e4 Qzf0 Qz3e3.
Import Parameters.
Import Qz3e5 Qz3e7 Qz3e6 Qz3e8 Qz3e9.
Import Qz3ea.
Local Opaque guest_table.
Import Qz3eb Qz3ec Qz3ed.
Import Qz3ee.
Local Opaque guest_table.
Import Qz3ef Qz3f0 Qz3aa Qz258.
Import Qz3f1 Qz3f4 Qzcb.
Import Qz3f6 Qz3f5 Qz3f7 Qz3f8 Qz1d1 Qz332 Qz32c Qzaf.
Import Qz3f9 Qz452 Qz455 Qz456.
Import Qz457 Qz458 Qz41f Qz44f.
Import Qz248 Qz459 Qz45e Qz45d Qz428 Qz45c Qz45a Qz15 Qz462 Qz26 Qz45f.
Import Qz306 Qz307 Qz308.
Import Qz463 Qz30f Qz30c Qz309 Qz30a.
Import Qz465 Qz464 Qz5ec Qz348.
Import Qzf Qz1d0 Qz255 Qz1dd Qz256 ProtectedGlobal.
Import string.
Open Scope N_scope.


Import Qz257 Qz309.
Import Parameters.
Import Qz30a Qz30b Qz30c Qz30d Qz30e.
Import Qz30f Qz306 Qz307 Qz308 Qz248.
Import Qz1e3 Qz1a0 Qz9b Qz5ce Qz5ed Qz5da Qz5d8 Qz5cf Qz5cc.
Import alignment.
Import Qz5ef Qz45e Qz45d Qz462 Qz428.
Import Qz79e Qz79a Qz7a0 Qz34e Qz342 Qzb0.
Import panLang.
Import Qz7a6 Qz7a7 Qz466 Qz84d Qz341 Qz1d6.
Import Qz84e.
Definition sk_key:=strlit "sk_buf".
Definition sk_alloc:=buffer_alloc sk_key 64.
Definition sk_alloc_mark:=buffer_alloc_mark sk_key 64.
Definition foreign_sk_update:=foreign_buffer_update sk_key 64.
Example sk_only_update:forallb(excluded_entry foreign_sk_update(fun _=>true))(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Example sk_alloc_heap_observer:forallb(excluded_entry sk_alloc_mark writer_family)(functions guestAst)=true /\
forallb(excluded_entry sk_alloc_mark init_only)(functions guestAst)=true.
Proof. vm_compute;split;reflexivity. Qed.
Example sk_alloc_callees:forallb(entry_ok sk_key writer_family)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.


Definition sk_range:=buffer_range sk_key 64.


Theorem reached_storage_key_range {F}(start:state 64 F):mapped start ->base_addr start=n2w sourceBase ->
sk_range(globals start) ->forall p s,reached Qz15.entry_call start p s ->sk_range(globals s).
Proof. apply(reached_buffer_range sk_key 64 ltac:(change(64<=2952790016);lia) sk_only_update sk_alloc_heap_observer sk_alloc_callees). Qed.
Lemma initialized_sk_range {F}(s t:state 64 F):evaluate_decls s guestAst=Some t ->sk_range(globals t).
Proof. apply(initialized_buffer_range sk_key 64 ltac:(change(64<=2952790016);lia) eq_refl). Qed.
End Qz84f.

Module Qz850.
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
Import Qz7a0 Qz1b8 Qzc4 Qz19d Qzfe.
Import extra.
Lemma memcpy_call_writes {F}(s:state 64 F) de se le dst size addr:
code s=guest_table ->eval s de=Some(ValWord dst) ->eval s le=Some(ValWord(n2w size)) ->
size+32<dimword 64 ->w2n dst+size<=w2n addr ->all_writes_safe addr (copy_call de se le)s.
Proof.
intros C D Len Fit Cap q t R;destruct(reach_first _ _ _ _ R) as[(<- & <-)|(b & u & Edge & Inside)];[exact Logic.I|].
unfold copy_call in Edge;inversion Edge;subst.
match goal with E:entry_call _ _ _ _ _ _ |- _=>destruct E as(vs & Args & L & Tick) end.
cbn [OPT_MMAP] in Args;rewrite D,Len in Args;destruct(eval s se)as[v|] in Args;[injection Args as <-|discriminate Args].
unfold lookup_code in L;rewrite C,(proj2 scan_code_lookup) in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Inside with reached _ ?en _ _=>pose proof(memcpy_reached_writes en dst size addr eq_refl eq_refl Fit Cap) as(Word & Byte) end.
destruct q;cbn [single_write_safe];try exact Logic.I;[intros dst0 v0;apply(Word _ _ _ dst0 v0 Inside)|intros dst0;apply(Byte _ _ _ dst0 Inside)].
Qed.
Theorem storage_key_reached_writes {F}(s:state 64 F) buf addr:
code s=guest_table ->FLOOKUP(globals s)(strlit "sk_buf")=Some(ValWord buf) ->
w2n buf+52<=w2n addr ->table_writes_separate (function_body guestFn_sk_make)s addr.
Proof.
intros C Buf Cap;assert(Fit:w2n buf+20<dimword 64) by(pose proof(w2n_lt addr);lia).
apply writes_safe_separate;change(all_writes_safe addr(Seq storage_key_copy1(Seq storage_key_copy2 storage_key_return))s).
apply safe_write_seq;[exact(memcpy_call_writes s (Var Global(strlit "sk_buf")) (Var Local(strlit "addr")) (Const(n2w 20)) buf 20 addr C Buf eq_refl ltac:(vm_compute;reflexivity) ltac:(lia))|].
intros u One;pose proof(Qzfe.globals_check_sound _ copy_globals_env storage_key_copy1 eq_refl _ _ _ C One) as G.
assert(Cu:code u=guest_table) by exact(eq_trans(evaluate_code_invariant _ _ _ _ One) C).
apply safe_write_seq;[|intros v Two;apply safe_simple_write;[exact Logic.I|intros q t Bad;inversion Bad]].
apply(memcpy_call_writes u _ _ _ (buf+n2w 20)%w 32 addr Cu);[apply gas_address_eval;rewrite G;exact Buf|reflexivity|vm_compute;reflexivity|rewrite frame_slot_offset by lia;lia].
Qed.
End Qz850.

Module Qz851.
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
Import Qz79f Qz8e.
Import list.
Definition field_source {F}(s:state 64 F) src key:=eval s(Var src key).
Definition field_words {F} (width:varkind->varname->option N)(s:state 64 F):=forall src key count v,
width src key=Some count ->field_source s src key=Some v ->list.LENGTH(flatten v)=count.
Lemma misses_packed_words (words:list(word_lab 64)) dst addr:
w2n dst+8*list.LENGTH words<=w2n addr ->misses_words addr dst words.
Proof.
revert dst;induction words as[|w tail IH];intros dst Bound;[exact Logic.I|].
cbn [list.LENGTH] in Bound;split;[intro Eq;subst;lia|].
apply IH;change byte.bytes_in_word with (n2w 8:word 64).
rewrite frame_slot_offset by(pose proof(w2n_lt addr);lia);lia.
Qed.
Fixpoint packed_fields (base:varname) (size:N) (width:varkind->varname->option N)(p:prog 64):bool:=
match p with
|Seq(Store(Op Add[Var Local k;Const off])(Var src key))tail=>
bool_decide(k=base) &&(match width src key with Some count=>w2n off+8*count<=?size|None=>false end)&&packed_fields base size width tail
|panLang.Return _=>true|_=>false end.
Lemma packed_fields_separate {F} base size width p:
packed_fields base size width p=true ->forall(s:state 64 F) ptr addr,
has_word s base ptr ->field_words width s ->w2n ptr+size<=w2n addr ->all_writes_safe addr p s.
Proof.
induction p;intro Check;try discriminate Check;intros s ptr addr Ptr Fields Bound.
2:{ apply safe_simple_write;[exact Logic.I|intros q t Bad;inversion Bad]. }
cbn [packed_fields] in Check;repeat match type of Check with context[match ?x with _=>_ end]=>first[is_var x;destruct x;try discriminate Check|fail 1] end.
repeat rewrite Bool.andb_true_iff in Check;destruct Check as((Eq & Fit) & Tail);apply bool_decide_spec in Eq;subst.
lazymatch type of Fit with context[match ?lookup with _=>_ end]=>destruct lookup as[count|] eqn:Width in Fit;[|discriminate Fit] end.
apply N.leb_le in Fit;apply safe_write_seq.
- apply safe_simple_write;[|intros q t Bad;inversion Bad].
intros dst val D V;match type of D with eval _ (Op Add[_;Const ?i])=_=>change(eval s(increment base i)=Some(ValWord dst)) in D;rewrite(increment_eval _ _ _ _ Ptr) in D;injection D as <-;
rewrite <-(n2w_w2n i) end.
apply misses_packed_words;rewrite frame_slot_offset by(pose proof(w2n_lt addr);lia);rewrite(Fields _ _ _ val Width V);lia.
- intros u E;destruct(store_keeps_bindings _ _ _ _ E) as(L & G).
apply(IHp2 Tail u ptr addr);[unfold has_word;rewrite L;exact Ptr| |exact Bound].
intros source name count' value W;unfold field_source;destruct source;cbn [eval];rewrite L || rewrite G;exact(Fields _ _ _ value W).
Qed.
End Qz851.

Module Qz852.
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
Import Qz384 Qz385 Qz1d0 Qz3b6 Qzf5 Qz2ff Qz2f3 Qzf3 Qz2f4 Qz21f Qz6f Qzf6.
Local Opaque evaluate.
Import Qz343 Qzc7 Qz250.
Import Ast.
Import Qz128 Qz137 Qz3de.
Import lemmas.
Import Qz8e.
Import alist.
Import panProps.
Import Qzb1 Qz3ab Qz3b2 Qz9d Qzb2 Qzc.
Import asm.
Import Qz3df Qzc4 Qz9c Qz136 Qzd5.
Import Qz3e0 Qz3e1.
Import Qz163 Qz22 Qz11 Qzf2 Qz76 Qz2c0 Qz3d6 Qza1 Qz32d.
Import Qzb4 Qz96.
Import Qz112 Qz3e4 Qzf0 Qz3e3.
Import Parameters.
Import Qz3e5 Qz3e7 Qz3e6 Qz3e8 Qz3e9.
Import Qz3ea.
Local Opaque guest_table.
Import Qz3eb Qz3ec Qz3ed.
Import Qz3ee.
Local Opaque guest_table.
Import Qz3ef Qz3f0 Qz3aa Qz258.
Import Qz3f1 Qz3f4 Qzcb.
Import Qz3f6 Qz3f5 Qz3f7 Qz3f8 Qz1d1 Qz332 Qz32c Qzaf.
Import Qz3f9 Qz452 Qz455 Qz456.
Import Qz457 Qz458 Qz41f Qz44f.
Import Qz248 Qz459 Qz45e Qz45d Qz428 Qz45c Qz45a Qz15 Qz462 Qz26 Qz45f.
Import Qz306 Qz307 Qz308.
Import Qz463 Qz30f Qz30c Qz309 Qz30a.
Import Qz465 Qz464 Qz5ec Qz348.
Import Qzf Qz1d0 Qz255 Qz1dd Qz256 ProtectedGlobal.
Import string.
Open Scope N_scope.


Import Qz257 Qz309.
Import Parameters.
Import Qz30a Qz30b Qz30c Qz30d Qz30e.
Import Qz30f Qz306 Qz307 Qz308 Qz248.
Import Qz1e3 Qz1a0 Qz9b Qz5ce Qz5ed Qz5da Qz5d8 Qz5cf Qz5cc.
Import alignment.
Import Qz5ef Qz45e Qz45d Qz462 Qz428.
Import Qz79e Qz79a Qz7a0 Qz34e Qz342 Qzb0.
Import panLang.
Import Qz7a6 Qz7a7 Qz466 Qz84d Qz341 Qz1d6.
Import Qz851 Qz79f Qz377 Qz1e2 Qz4f8 Qz1e3 Qz79c.
Import list.
Import extra.
Definition acct_fields:=(match function_body guestFn_acct_new with DecCall _ _ _ _ b=>b|_=>Skip end).
Definition acct_width (src:varkind)(key:varname):option N:=match src with
|Local=>if decide(key=strlit "balance")then Some 4 else if bool_decide(key=strlit "nonce")||bool_decide(key=strlit "code_hash") then Some 1 else None
|Global=>if decide(key=strlit "empty_trie_root")then Some 1 else None end.
Example account_fields_fit:packed_fields(strlit "a")56 acct_width acct_fields=true.
Proof. vm_compute;reflexivity. Qed.
Definition acct_alloc_mark(p:prog 64):=match p with DecCall k One f [Const n] _=>
bool_decide(k=strlit "a")&&bool_decide(f=strlit "alloc")&&bool_decide(n=n2w 56)|_=>false end.
Example account_alloc_writers:forallb(excluded_entry acct_alloc_mark writer_family)(functions guestAst)=true /\forallb(excluded_entry acct_alloc_mark init_only)(functions guestAst)=true.
Proof. vm_compute;split;reflexivity. Qed.
Definition acct_decl_params:=[(strlit "nonce",One);(strlit "balance",Comb[One;One;One;One]);(strlit "code_hash",One)].
Example account_declaration:FLOOKUP guest_table(strlit "acct_new")=Some(acct_decl_params,(function_body guestFn_acct_new,One)).
Proof. vm_compute;reflexivity. Qed.
Lemma account_inputs {F}(s:state 64 F) args ls rt p:code s=guest_table ->
lookup_code(code s)(strlit "acct_new")args=Some(p,(ls,rt)) ->
exists (nonce balance hash:panSem.v 64),FLOOKUP ls(strlit "nonce")=Some nonce /\FLOOKUP ls(strlit "balance")=Some balance /\FLOOKUP ls(strlit "code_hash")=Some hash /\
shape_of nonce=One /\shape_of balance=Comb[One;One;One;One] /\shape_of hash=One.
Proof.
intros C L;unfold lookup_code in L;rewrite C,account_declaration in L;destruct(_ && _)%bool eqn:Good in L;[injection L as <- <- <-|discriminate].
apply Bool.andb_true_iff in Good as(_ & Shapes);apply bool_decide_spec in Shapes.
cbv [acct_decl_params] in Shapes;repeat match goal with H:list.LIST_REL _ (_::_) _ |- _=>inversion H;clear H;subst end.
match goal with H:list.LIST_REL _ [] _ |- _=>inversion H;clear H;subst end.
do 3 eexists;repeat split;reflexivity || symmetry;assumption.
Qed.
Local Opaque acct_fields function_body guest_table evaluate.
Theorem account_constructor_writes {F}(start s:state 64 F) site args p ls rt addr:
mapped start ->base_addr start=n2w sourceBase ->global_word start(strlit "empty_trie_root") ->
reached Qz15.entry_call start site s ->calls_here site(strlit "acct_new")args ->
Qz1d0.entry_call s(strlit "acct_new")args p ls rt ->scratchStart<=w2n addr ->
table_writes_separate p(set_locals ls(dec_clock s))addr.
Proof.
intros M Base Trie At Here Enter Floor;pose proof(path_code _ _ (proj1 M) _ _ At) as C.
pose proof Enter as(vs & A & L & Tick);pose proof(mapped_body _ _ _ _ _ _ _ _ _ C account_declaration L) as ->.
destruct(account_inputs _ _ _ _ _ C L) as(nonce & balance & hash & N & B & H & Sn & Sb & Sh).
set(en:=set_locals ls(dec_clock s));assert(Site:reached Qz15.entry_call start(function_body guestFn_acct_new)en).
{ eapply reached_child;[exact At|];destruct site;cbn [calls_here] in Here;try contradiction;destruct Here as[-> ->];first[eapply(called_run _ _ _ _ _ ls rt)|eapply(bound_run _ _ _ _ _ _ _ ls rt)];exact Enter. }
destruct(source_selected_heap acct_alloc_mark (proj1 account_alloc_writers)(proj2 account_alloc_writers) eq_refl eq_refl eq_refl start en (function_body guestFn_acct_new) M Base eq_refl Site)as(hp & Hp & Lo & Hi & Align).
pose proof(reached_global_word _ _ _ _ _ Site Trie) as TE.
apply writes_safe_separate;intros q t Path.
assert(Form:function_body guestFn_acct_new=DecCall(strlit "a")One(strlit "alloc")[Const(n2w 56)]acct_fields) by reflexivity.
rewrite Form in Path;destruct(reach_first _ _ _ _ Path) as[(<- & <-)|(b & u & Edge & More)];[exact Logic.I|].
inversion Edge;subst;match goal with E:Qz1d0.entry_call _ _ _ _ _ _ |- _=>destruct E as(av & AA & LL & _);injection AA as <- end.
all:unfold lookup_code in LL;rewrite C in LL || change(code en) with (code s) in LL;try rewrite C in LL;rewrite alloc_lookup_fields in LL;destruct(_ && _)%bool in LL;[injection LL as <- LL1 LL2;subst|discriminate LL].
- lazymatch type of More with reached _ ?st _ _=>pose proof(excluded_reach any_store dispatch_reader dispatch_readers_closed (function_body guestFn_alloc) st q t C ltac:(vm_compute;reflexivity) More) as Bad end.
destruct q;try exact Logic.I;discriminate Bad.
-
lazymatch goal with E:evaluate(_,?st)=(Some(panSem.Return ?v),?z) |- _=>pose proof(heap_alloc_return st z (n2w 56) v C eq_refl E) as(ptr & Old & Room & End & Ret & _) end.
subst val.
lazymatch goal with E:evaluate(_,?st)=(Some(panSem.Return _),?z) |- _=>pose proof(global_word_after _ st _ _ (strlit "empty_trie_root") TE E) as(zero & Z) end.
change(FLOOKUP(globals en)(strlit "heap_ptr")=Some(ValWord ptr)) in Old;rewrite Hp in Old;injection Old as <-.
specialize(Room Hi);change(w2n(n2w 56:word 64)) with 56 in Room;change(w2n heap_limit) with scratchStart in End.
lazymatch type of More with reached _ ?st _ _=>eapply(packed_fields_separate _ _ _ _ account_fields_fit st hp addr) end;[reflexivity| |lia|exact More].
intros src key count val Width Read;unfold acct_width in Width;unfold field_source in Read.
destruct src.
+ cbn [eval set_var set_locals locals] in Read;rewrite FLOOKUP_UPDATE in Read.
destruct(decide(key=strlit "balance"))as[->|Diff].
* injection Width as <-;change(FLOOKUP ls(strlit "balance")=Some val) in Read;rewrite B in Read;injection Read as <-.
rewrite length_flatten_eq_size_of_shape,Sb;[reflexivity|rewrite Sb;reflexivity].
* destruct(_ || _)%bool eqn:Name in Width;[injection Width as <-|discriminate Width].
apply Bool.orb_true_iff in Name as[K|K];apply bool_decide_spec in K;subst key;
[change(FLOOKUP ls(strlit "nonce")=Some val) in Read;rewrite N in Read;injection Read as <-;destruct(shaped_one _ Sn) as(w & ->)
|change(FLOOKUP ls(strlit "code_hash")=Some val) in Read;rewrite H in Read;injection Read as <-;destruct(shaped_one _ Sh) as(w & ->)];reflexivity.
+ destruct(decide(key=strlit "empty_trie_root")) as[->|Diff];[injection Width as <-|discriminate Width].
cbn [eval set_var set_locals globals] in Read;rewrite Z in Read;injection Read as <-;reflexivity.
Qed.
End Qz852.

Module Qz853.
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
Import Qz378 Qz37a.
Local Opaque evaluate.
Import Qz33f Qz37b Qz2c4 Qz312 Qzc7 Qz33e Qz209 Qz1dd Qz15.
Import SourceSemantics.
Import Qz26 Qz1e2.
Import Qz257 Qz37d Qz256 Qz255 Qz489 Qz30f Qz483.
Import Qz782 Qz786 Qz37b Qz377 Qz33f Qz781 Qz479.
Import Qz787 Qz34e Qz341 Qz4af Qz18e Qz2ef.
Import Qz78a.
Import Qz48a Qzc0 Qz78d Qz78f Qz790 Qz785 Qz78e Qz505 Qza2 Qz78b Qz487 Qz136 Qz9c Qz9d Qz791 Qz3ba Qz4f8.
Import Qz12b Qz793 Qz794 Qz795 Qz248 Qz459 Qz8e Qz509.
Import Qz96 Qz789 Qz796.
Import asm.
Import panLang.
Import Qz79a Qz79b Qz799.
Import Parameters.
Import Qz1df.
Import Qz79c Qz79d Qz7a1 Qz1e3.
Import Qz7a2 Qz7a3.
Import Qz7a4 Qz84f Qz850 Qz852 Qz377 Qz7a6 Qz26 Qz45f.
Import SourceSemantics Parameters.
Definition account_remaining f:=existsb(fun g=>bool_decide(f=g))(List.map strlit
["htab_set";"decode_account_from_leaf";"keccak256";"key_to_nibbles"]).
Lemma account_data_split f:account_writer f=true ->f=strlit "acct_new" \/ f=strlit "sk_make" \/ account_remaining f=true.
Proof.
unfold account_writer;rewrite existsb_exists;intros(g & In & Eq);apply bool_decide_spec in Eq;subst.
destruct In as[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]];auto;right;right;reflexivity.
Qed.
End Qz853.

Module Qz854.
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
Import Qz11 Qz75 Qzf6 Qz116 Qz1e Qz25 Qz6f Qzeb Qzd Qzb Qz104 Qz145 Qz8a Qzf Qz74 Qz9d Qz119.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz1f Qz1b0 Qz10 Qz70 Qz99 Qzc.
Import Qz542 Qz1b2.
Import Qz543 Qz545.
Import Qz547 Qz548 Qz197 Qz8e.
Import Qz549 Qza0 Qz544 Qz54a.
Import byte alignment.
Import Qz54b Qzd5.
Lemma scalar_byte_store {F} (s t:state 64 F) dst rhs a w:
eval s dst=Some(ValWord a) ->eval s rhs=Some(ValWord w) ->evaluate(StoreByte dst rhs,s)=(None,t) ->
loaded_byte t a=Some(w2w w) /\forall other,other<>a ->loaded_byte t other=loaded_byte s other.
Proof.
intros D V Run;rewrite evaluate_eqn in Run;cbn [evaluate_body] in Run;rewrite D,V in Run.
cbn [ValWord] in Run;unfold mem_store_byte in Run;destruct(memory s(byte_align a)) as [old] eqn:Old.
destruct(classical_dec(pred_set.IN (byte_align a)(memaddrs s))) as [Dom|];[|discriminate Run].
injection Run as <-;unfold loaded_byte,mem_load_byte;cbn [memory set_memory be memaddrs];split.
- rewrite combin.APPLY_UPDATE_THM;destruct(decide _) as [|Bad];[|contradiction];destruct(classical_dec _) as [|Bad];[rewrite get_byte_set_byte by(change(8<=64);lia);reflexivity|contradiction].
- intros other Diff;rewrite combin.APPLY_UPDATE_THM;destruct(decide _) as [Same|];[|reflexivity];rewrite <-Same,Old.
destruct(classical_dec _);[rewrite get_byte_set_byte_irrelevant;[reflexivity|split;[change(16<=64);lia|apply distinct_lane;congruence]]|reflexivity].
Qed.
Definition small_byte_at {F} (s:state 64 F)(addr:word64):=exists w,loaded_byte s addr=Some w /\w2n w<16.
Lemma small_store {F} (s t:state 64 F) dst rhs a w:
eval s dst=Some(ValWord a) ->eval s rhs=Some(ValWord w) ->w2n w<16 ->evaluate(StoreByte dst rhs,s)=(None,t) ->
small_byte_at t a /\forall b,b<>a ->small_byte_at s b ->small_byte_at t b.
Proof.
intros D V Size W;destruct(scalar_byte_store s t dst rhs a w D V W) as (Here & Keep);split.
- exists(w2w w);split;[exact Here|unfold w2w;rewrite w2n_n2w,N.mod_small;[exact Size|change(w2n w<256);lia]].
- intros b Diff (u & B & Small);exists u;rewrite Keep by exact Diff;auto.
Qed.
Lemma small_nibble_index {F} (s:state 64 F) addr:small_byte_at s addr ->
exists i,i<16 /\eval s(LoadByte(panLang.Const addr))=Some(ValWord(n2w i)).
Proof.
intros(w & Read & Small);exists(w2n w);split;[exact Small|cbn [eval ValWord];fold(loaded_byte s addr);rewrite Read;reflexivity].
Qed.
End Qz854.

Module Qz855.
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
Import Qz11 Qz75 Qzf6 Qz116 Qz1e Qz25 Qz6f Qzeb Qzd Qzb Qz104 Qz145 Qz8a Qzf Qz74 Qz9d Qz119.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz1f Qz1b0 Qz10 Qz70 Qz99 Qzc.
Import Qz542 Qz1b2.
Import Qz543 Qz545.
Import Qz547 Qz548 Qz197 Qz8e.
Import Qz549 Qza0 Qz544 Qz54a.
Import byte alignment.
Import wordLang.
Import Qz854 Qzd5.
Definition nibble_op hi (w:word 64):=if hi:bool then wordLang.word_sh ast.Lsr w 4 else wordLang.word_op asm.And[w;n2w 15].
Definition nibble_test hi i:=match nibble_op hi(n2w(N.of_nat i)) with Some w=>w2n w<?16|None=>false end.
Example nibble_values_checked:forallb(nibble_test true)(List.seq 0 256) && forallb(nibble_test false)(List.seq 0 256)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma nibble_op_small hi w:w2n w<256 ->exists n,nibble_op hi w=Some n /\w2n n<16.
Proof.
intro Small;destruct(proj1(andb_true_iff _ _)nibble_values_checked) as [H L].
assert(Table:forallb(nibble_test hi)(List.seq 0 256)=true) by(destruct hi;assumption).
rewrite forallb_forall in Table;specialize(Table (N.to_nat(w2n w)) ltac:(apply in_seq;lia)).
unfold nibble_test in Table;rewrite N2Nat.id,n2w_w2n in Table;destruct(nibble_op hi w) as [v|];[exists v;split;[reflexivity|apply N.ltb_lt,Table]|discriminate].
Qed.
Definition nibble_expr hi k:panLang.exp 64:=if hi:bool then panLang.Shift ast.Lsr(panLang.Var Local k)(panLang.Const(n2w 4)) else panLang.Op asm.And[panLang.Var Local k;panLang.Const(n2w 15)].
Lemma byte_yields_nibble {F} (s:state 64 F) k w hi:has_word s k w ->w2n w<256 ->
exists n,eval s(nibble_expr hi k)=Some(ValWord n) /\w2n n<16.
Proof.
intros K Small;destruct(nibble_op_small hi w Small) as(n & Calc & B);exists n;split;[|exact B].
destruct hi;cbn [nibble_expr eval extra.OPT_MMAP];rewrite K;
[change(option_map ValWord (nibble_op true w)=Some(ValWord n))|change(option_map ValWord (nibble_op false w)=Some(ValWord n))];rewrite Calc;reflexivity.
Qed.
Lemma loaded_value_small {F} (s:state 64 F) e v:eval s(panLang.LoadByte e)=Some v ->exists w,v=ValWord w /\w2n w<256.
Proof.
cbn [eval];destruct(eval s e) as [[[a]| | ]|];try discriminate;lazymatch goal with |-context[match ?opt with Some _=>_ | None=>_ end]=>destruct opt as [b|] end;try discriminate.
intros [= <-];exists(w2w b);split;[reflexivity|unfold w2w;rewrite w2n_n2w,N.mod_small;pose proof(w2n_lt b) as Bound;change(w2n b<256) in Bound;[exact Bound|change(w2n b<18446744073709551616);lia]].
Qed.
End Qz855.

Module Qz856.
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
Import Qz11 Qz75 Qzf6 Qz116 Qz1e Qz25 Qz6f Qzeb Qzd Qzb Qz104 Qz145 Qz8a Qzf Qz74 Qz9d Qz119.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz1f Qz1b0 Qz10 Qz70 Qz99 Qzc.
Import Qz542 Qz1b2.
Import Qz543 Qz545.
Import Qz547 Qz548 Qz197 Qz8e.
Import Qz549 Qza0 Qz544 Qz54a.
Import byte alignment.
Import Qzb1 Qzd4 Qz855 Qz854 Qzd5 Qz3b0 Qz96 Qz22.
Definition nibble_prefix {F} (s:state 64 F) dst count:=forall j,j<count ->small_byte_at s(dst+n2w j)%w.
Lemma append_nibble {F} (s t:state 64 F) dst j a rhs w:
nibble_prefix s dst j ->j<dimword 64 ->eval s a=Some(ValWord(dst+n2w j)%w) ->eval s rhs=Some(ValWord w) ->
w2n w<16 ->evaluate(StoreByte a rhs,s)=(None,t) ->nibble_prefix t dst (j+1).
Proof.
intros Old Room A V B W;destruct(small_store s t a rhs _ w A V B W) as (New & Keep).
intros i I;destruct(N.eq_dec i j) as [->|Diff];[exact New|apply Keep].
- intro E;apply WORD_EQ_ADD_LCANCEL in E;apply(f_equal w2n) in E;rewrite !w2n_n2w,!N.mod_small in E by lia;lia.
- apply Old;lia.
Qed.
Inductive nibble_pairs d:N->prog 64->Prop:=
|pairs_end:nibble_pairs d(2*d)(Assign Local(strlit "i")(increment(strlit "i")(n2w d)))
|pairs_next off key src p:key<>strlit "out" ->key<>strlit "i" ->off+2<=2*d ->nibble_pairs d(off+2)p ->
nibble_pairs d off(Dec key One(LoadByte src)(Seq(StoreByte(nibble_address off)(nibble_expr true key))
(Seq(StoreByte(nibble_address(off+1))(nibble_expr false key))p))).
Lemma guest_nibble_pairs:nibble_pairs 4 0 nibble_four_body /\nibble_pairs 1 0 nibble_one_body.
Proof. split;repeat first[apply pairs_end|eapply pairs_next;[discriminate|discriminate|lia|]]. Qed.
Lemma nibble_pairs_sound {F} d off p:nibble_pairs d off p ->forall (s t:state 64 F) dst x,
has_word s(strlit "out")dst ->has_word s(strlit "i")(n2w x) ->
2*(x+d)<=dimword 64 ->nibble_prefix s dst(2*x+off) ->evaluate(p,s)=(None,t) ->nibble_prefix t dst(2*(x+d)).
Proof.
induction 1 as [|off key src p Dk Ik Limit Pair IH];intros s t dst x D X Room Prefix Run.
- destruct(assignment_state _ _ _ _ Run) as (w & _ & ->);replace (2*(x+d)) with (2*x+2*d) by lia;exact Prefix.
- destruct(normal_decl _ _ _ _ _ _ Run) as (v & z & Read & Steps & ->).
destruct(loaded_value_small s src v Read) as (w & -> & Small).
set(entry:=set_var key(ValWord w)s) in Steps.
assert(Keys:has_word entry key w /\has_word entry(strlit "out")dst /\has_word entry(strlit "i")(n2w x)).
{ unfold entry,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;repeat destruct(decide _);intuition congruence. }
destruct Keys as (K & O & I);destruct(seq_done _ _ _ _ Steps) as (u & A & Tail).
destruct(seq_done _ _ _ _ Tail) as (y & B & End).
destruct(byte_yields_nibble entry key w true K Small) as (hi & Hi & HSmall).
pose proof(append_nibble entry u dst (2*x+off) _ _ hi Prefix ltac:(lia) (nibble_address_eval entry dst x off O I) Hi HSmall A) as P1.
pose proof(store_byte_locals _ _ _ _ A) as L1;pose proof(store_byte_locals _ _ _ _ B) as L2.
assert(Keys:has_word u key w /\has_word u(strlit "out")dst /\has_word u(strlit "i")(n2w x)) by(unfold has_word;rewrite L1;auto).
destruct Keys as (Ku & Ou & Iu);destruct(byte_yields_nibble u key w false Ku Small) as (lo & Lo & LSmall).
replace (2*x+off+1) with (2*x+(off+1)) in P1 by lia.
pose proof(append_nibble u y dst (2*x+(off+1)) _ _ lo P1 ltac:(lia) (nibble_address_eval u dst x (off+1) Ou Iu) Lo LSmall B) as P2.
replace(2*x+(off+1)+1) with (2*x+(off+2)) in P2 by lia.
apply(IH y z dst x);[unfold has_word;rewrite L2;exact Ou|unfold has_word;rewrite L2;exact Iu|exact Room|exact P2|exact End].
Qed.
End Qz856.

Module Qz857.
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
Import Qz82 Qzd4 Qz76 Qzd5 Qz856.
Lemma reached_nibble_chunk {F} d p:nibble_chunk d p ->forall(s:state 64 F) dst x size addr,
has_word s(strlit "out")dst ->has_word s(strlit "i")(n2w x) ->x+d<=size ->
w2n dst+2*size<=dimword 64 ->w2n dst+2*size<=w2n addr ->all_writes_safe addr p s.
Proof.
induction 1;intros s dst x size addr D X Fit Room Beyond.
- apply safe_simple_write;[exact Logic.I|intros q t Bad;inversion Bad].
- intros q t At;destruct(reach_first _ _ _ _ At) as[(<- & <-)|(b & u & Step & More)];[exact Logic.I|].
inversion Step;subst;lazymatch type of More with reached _ ?st _ _=>eapply(IHnibble_chunk st dst x size addr) end;try eassumption;
unfold has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence.
- pose proof(nibble_address_eval s dst x k D X) as A.
assert(B:w2n dst<=w2n(dst+n2w(2*x+k))%w<w2n dst+2*size) by(rewrite frame_slot_offset by lia;lia).
apply safe_write_seq.
+ apply safe_simple_write;[|intros q t Bad;inversion Bad].
intros v V;rewrite A in V;injection V as <-;intro Eq;apply(f_equal w2n) in Eq;unfold byte_align in Eq;rewrite w2n_align in Eq;change(w2n addr=w2n(dst+n2w(2*x+k))%w/8*8) in Eq;lia.
+ intros t Put;pose proof(proj1(byte_write_range _ _ _ _ _ _ _ A B Put)) as L.
apply(IHnibble_chunk t dst x size addr);try assumption;unfold has_word;rewrite L;assumption.
Qed.
Lemma reached_nibble_loop {F} dst size addr full d p:
nibble_chunk d p ->byte_assign_block p=true ->nested_stride(strlit "i")p=Some d ->
nested_stride(strlit "out")p=Some 0 ->nested_stride(strlit "n")p=Some 0 ->
0<d ->(full=false ->d=1) ->size+d<dimword 64 ->w2n dst+2*size<=dimword 64 ->w2n dst+2*size<=w2n addr ->
forall x(s:state 64 F),x<=size ->cursor s(strlit "i")(strlit "n")x size -> has_word s(strlit "out")dst ->
all_writes_safe addr (While(chunk_guard(strlit "i")(strlit "n")d full)p)s.
Proof.
intros Shape Ordinary Step Out Len Pos Unit Fits Room Beyond x;remember(size-x) as rem;revert x Heqrem.
induction rem as[rem IH] using(well_founded_induction N.lt_wf_0);intros x -> s Bound Cur D q t At.
destruct(reach_first _ _ _ _ At) as[(<- & <-)|(a & u & Edge & More)];[exact Logic.I|].
pose proof(chunk_guard_eval s _ _ d full x size Cur Bound Fits Unit) as Guard.
assert(Go:forall w,eval s(chunk_guard(strlit "i")(strlit "n")d full)=Some(ValWord w) ->w<>n2w 0 ->x+d<=size).
{ intros w E NZ;rewrite Guard in E;destruct(N.leb_spec(x+d)size);[assumption|injection E as <-;contradiction]. }
inversion Edge;subst.
- eapply(reached_nibble_chunk d _ Shape (dec_clock s) dst x size addr D (proj1 Cur));try eassumption;eapply Go;eassumption.
- match goal with B:evaluate(p,dec_clock s)=(?r,?mid),A:?r=None \/ ?r=Some Continue |- _=>
assert(Done:evaluate(p,dec_clock s)=(None,mid)) by(destruct A as[->| ->];[exact B|pose proof(byte_assign_exit p Ordinary (dec_clock s) _ _ B) as Bad;contradiction]) end.
assert(Next:x+d<=size) by(eapply Go;eassumption).
destruct Cur as(I & Narg).
pose proof(nested_stride_sound _ _ _ Step (dec_clock s) _ I) as NI;rewrite Done in NI;rewrite word_add_n2w in NI.
pose proof(nested_stride_sound _ _ _ Out (dec_clock s) _ D) as ND;rewrite Done in ND;rewrite(proj1 WORD_ADD_0) in ND.
pose proof(nested_stride_sound _ _ _ Len (dec_clock s) _ Narg) as NN;rewrite Done in NN;rewrite(proj1 WORD_ADD_0) in NN.
exact(IH(size-(x+d)) ltac:(lia) (x+d) eq_refl u Next (conj NI NN) ND _ _ More).
Qed.

Theorem nibble_reached_writes {F}(s:state 64 F) dst n addr:
has_word s(strlit "out")dst ->has_word s(strlit "n") n ->w2n n+4<dimword 64 ->
w2n dst+2*w2n n<=w2n addr ->table_writes_separate(function_body guestFn_key_to_nibbles)s addr.
Proof.
intros D Nw Fits Beyond;pose proof(w2n_lt addr) as Max;apply writes_safe_separate;intros q t At.
destruct(reach_first _ _ _ _ At) as[(<- & <-)|(a & u & Step & More)];[exact Logic.I|].
inversion Step;subst;match goal with H:eval s(Const _)=Some _ |- _=>injection H as <- end.
set(en:=set_var(strlit "i")(ValWord(n2w 0))s) in *.
assert(DS:has_word en(strlit "out")dst) by(unfold has_word,en;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact D).
assert(Cur:cursor en(strlit "i")(strlit "n")0(w2n n)) by(unfold cursor,has_word,en;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE,n2w_w2n;auto).
eapply safe_write_seq;[| |exact More].
- exact(reached_nibble_loop dst(w2n n)addr true 4 nibble_four_body (proj1 nibble_chunks_checked) eq_refl eq_refl eq_refl eq_refl ltac:(lia) ltac:(discriminate) Fits ltac:(lia) Beyond 0 en ltac:(lia) Cur DS).
- intros mid Wide;destruct(nibble_loop_writes true 4 nibble_four_body (w2n n)dst (proj1 nibble_chunks_checked) eq_refl eq_refl eq_refl eq_refl ltac:(lia) ltac:(discriminate) Fits ltac:(lia) 0 en mid ltac:(lia) Cur DS Wide) as(x & Bound & C & DM & _).
apply safe_write_seq.
+ apply(reached_nibble_loop dst(w2n n)addr false 1 nibble_one_body (proj2 nibble_chunks_checked) eq_refl eq_refl eq_refl eq_refl ltac:(lia) ltac:(auto) ltac:(lia) ltac:(lia) Beyond x mid Bound C DM).
+ intros z End;apply safe_simple_write;[exact Logic.I|intros cmd u Bad;inversion Bad].
Qed.
End Qz857.

Module Qz858.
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
Import Qz384 Qz385 Qz1d0 Qz3b6 Qzf5 Qz2ff Qz2f3 Qzf3 Qz2f4 Qz21f Qz6f Qzf6.
Local Opaque evaluate.
Import Qz343 Qzc7 Qz250.
Import Ast.
Import Qz128 Qz137 Qz3de.
Import lemmas.
Import Qz8e.
Import alist.
Import panProps.
Import Qzb1 Qz3ab Qz3b2 Qz9d Qzb2 Qzc.
Import asm.
Import Qz3df Qzc4 Qz9c Qz136 Qzd5.
Import Qz3e0 Qz3e1.
Import Qz163 Qz22 Qz11 Qzf2 Qz76 Qz2c0 Qz3d6 Qza1 Qz32d.
Import Qzb4 Qz96.
Import Qz112 Qz3e4 Qzf0 Qz3e3.
Import Parameters.
Import Qz3e5 Qz3e7 Qz3e6 Qz3e8 Qz3e9.
Import Qz3ea.
Local Opaque guest_table.
Import Qz3eb Qz3ec Qz3ed.
Import Qz3ee.
Local Opaque guest_table.
Import Qz3ef Qz3f0 Qz3aa Qz258.
Import Qz3f1 Qz3f4 Qzcb.
Import Qz3f6 Qz3f5 Qz3f7 Qz3f8 Qz1d1 Qz332 Qz32c Qzaf.
Import Qz3f9 Qz452 Qz455 Qz456.
Import Qz457 Qz458 Qz41f Qz44f.
Import Qz248 Qz459 Qz45e Qz45d Qz428 Qz45c Qz45a Qz15 Qz462 Qz26 Qz45f.
Import Qz306 Qz307 Qz308.
Import Qz463 Qz30f Qz30c Qz309 Qz30a.
Import Qz465 Qz464 Qz5ec Qz348.
Import Qzf Qz1d0 Qz255 Qz1dd Qz256 ProtectedGlobal.
Import string.
Open Scope N_scope.


Import Qz257 Qz309.
Import Parameters.
Import Qz30a Qz30b Qz30c Qz30d Qz30e.
Import Qz30f Qz306 Qz307 Qz308 Qz248.
Import Qz1e3 Qz1a0 Qz9b Qz5ce Qz5ed Qz5da Qz5d8 Qz5cf Qz5cc.
Import alignment.
Import Qz5ef Qz45e Qz45d Qz462 Qz428.
Import Qz79e Qz79a Qz7a0 Qz34e Qz342 Qzb0.
Import panLang.
Import Qz7a6 Qz7a7 Qz466 Qz84d Qz341 Qz1d6.
Import Qz84e.
Import Qz857 Qz79c.
Import SourceSemantics.
Definition nibble_buffer:=strlit "mpt_nib_scratch".
Example nibble_global_sources:
forallb(excluded_entry (foreign_buffer_update nibble_buffer 64)(fun _=>true))(functions guestAst)=true /\
(forallb(excluded_entry (buffer_alloc_mark nibble_buffer 64)writer_family)(functions guestAst)=true /\
forallb(excluded_entry (buffer_alloc_mark nibble_buffer 64)init_only)(functions guestAst)=true) /\
forallb(entry_ok nibble_buffer writer_family)(functions guestAst)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Definition trie_key_args:list(exp 64):=[Var Local(strlit "key_hash32");Const(n2w 32);Var Global nibble_buffer].
Definition invalid_key_copy(p:prog 64):=match p with Call _ f args|DecCall _ _ f args _=>
bool_decide(f=strlit "key_to_nibbles") &&negb(match args with [Var Local key;Const n;Var Global buf]=>
bool_decide(key=strlit "key_hash32") &&bool_decide(n=n2w 32)&&bool_decide(buf=nibble_buffer)|_=>false end)|_=>false end.
Example dispatch_key_arguments:forallb(excluded_entry invalid_key_copy dispatch_member)(functions guestAst)=true /\
excludes_site invalid_key_copy dispatch_member dispatch_body=true.
Proof. vm_compute;split;reflexivity. Qed.
Lemma reached_key_args {F}(en s:state 64 F) p args:
code en=guest_table ->reached dispatch_body en p s ->calls_here p(strlit "key_to_nibbles")args ->args=trie_key_args.
Proof.
intros C At Here;pose proof(excluded_reach invalid_key_copy dispatch_member (proj1 dispatch_key_arguments)
_ _ _ _ C (proj2 dispatch_key_arguments) At) as Good.
destruct p;cbn [calls_here] in Here;try contradiction;destruct Here as[-> ->];cbn [invalid_key_copy] in Good.
all:change(negb(match args with [Var Local k;Const n;Var Global g]=>bool_decide(k=strlit "key_hash32")&&bool_decide(n=n2w 32)&&bool_decide(g=nibble_buffer)|_=>false end)=false) in Good;
apply Bool.negb_false_iff in Good;solve_mark_match Good;repeat rewrite Bool.andb_true_iff in Good;destruct Good as((K & N) & G);apply bool_decide_spec in K,N,G;subst;reflexivity.
Qed.
Import Qz26.
Local Opaque guestAst.
Theorem initialized_nibble_writes input ctxt s0 k en site s args b ls rt addr:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->
let start:=set_clock k s0 in reached Qz15.entry_call start dispatch_body en ->
reached dispatch_body en site s ->calls_here site(strlit "key_to_nibbles")args ->
Qz1d0.entry_call s(strlit "key_to_nibbles")args b ls rt ->scratchStart<=w2n addr ->
table_writes_separate b(set_locals ls(dec_clock s))addr.
Proof.
intros D start Root At Here (vs & A & L & Tick) Floor.
assert(M:mapped start).
{ split.
- change(code s0=guest_table);exact(evaluate_decls_functions _ guestAst s0 D).
- exact(declaration_domain guestAst _ s0 D). }
destruct nibble_global_sources as(Only & Observe & Callees);pose proof(reached_trans _ _ _ _ _ _ Root At)as All.
pose proof(reached_key_args en s site args (path_code _ _ (proj1 M) _ _ Root) At Here)as ->.
assert(Small:64<=scratchStart) by(change(64<=2952790016);lia).
pose proof(initialized_buffer_range nibble_buffer 64 Small eq_refl _ _ D) as Init.
destruct(reached_buffer_range nibble_buffer 64 Small Only Observe Callees start M (declaration_base _ _ _ D) Init site s All) as(buf & Buf & End).
cbn [trie_key_args extra.OPT_MMAP eval] in A;rewrite Buf in A;destruct(FLOOKUP(locals s)(strlit "key_hash32"))as[v|] in A;[injection A as <-|discriminate A].
assert(Fn:FLOOKUP guest_table(strlit "key_to_nibbles")=Some([(strlit "key",One);(strlit "n",One);(strlit "out",One)],(function_body guestFn_key_to_nibbles,One))) by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(path_code _ _ (proj1 M) _ _ All),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
apply(nibble_reached_writes _ buf(n2w 32)addr);try reflexivity;change(w2n buf+64<=w2n addr);lia.
Qed.
End Qz858.

Module Qz859.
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
Import Qz378 Qz37a.
Local Opaque evaluate.
Import Qz33f Qz37b Qz2c4 Qz312 Qzc7 Qz33e Qz209 Qz1dd Qz15.
Import SourceSemantics.
Import Qz26 Qz1e2.
Import Qz257 Qz37d Qz256 Qz255 Qz489 Qz30f Qz483.
Import Qz782 Qz786 Qz37b Qz377 Qz33f Qz781 Qz479.
Import Qz787 Qz34e Qz341 Qz4af Qz18e Qz2ef.
Import Qz789 Qz78a.
Import Qz48a Qzc0 Qz78d Qz78f Qz790 Qz785 Qz78e Qz505 Qza2 Qz78b Qz487 Qz136 Qz9c Qz9d Qz791 Qz3ba Qz4f8.
Import Qz12b Qz793 Qz794 Qz795 Qz248 Qz459 Qz8e Qz509.
Definition nested_prepare f:=checked_preparation_members f &&negb(bool_decide(f=strlit "depth0_prepare")).
Example nested_reservoir_exclusion:forallb(excluded_entry reservoir_store nested_prepare)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Definition after_message_read:=match depth_prepare with Seq _ (Dec _ _ _ b)=>b|_=>Skip end.
Definition depth_message_decl:=Dec(strlit "msg") One (frame_slot 112) after_message_read.
Example depth_message_origin:depth_prepare=Seq Skip depth_message_decl.
Proof. reflexivity. Qed.
Example reservoir_message_scope:scoped_slot (strlit "msg") reservoir_store nested_prepare after_message_read=true.
Proof. vm_compute;reflexivity. Qed.
Local Opaque after_message_read.
Lemma reservoir_message_read {F}(en s:state 64 F) ev msg:code en=guest_table ->
FLOOKUP(globals en)(strlit "ev")=Some(ValWord ev) ->
memaddrs en(ev+n2w 112)%w ->gas_cell en ev 112=panSem.Word msg ->
reached depth_prepare en save_reservoir s ->has_word s(strlit "msg")msg.
Proof.
intros C E D Cell At;rewrite depth_message_origin in At.
destruct(reach_first _ _ _ _ At) as[(Bad & _)|(a & u & Edge & Rest)];[discriminate Bad|].
inversion Edge;subst.
- destruct(reach_first _ _ _ _ Rest) as[(Bad & _)|(other & mid & Edge' & _)];[discriminate Bad|inversion Edge'].
- match goal with R:evaluate(Skip,_)=(None,_) |- _=>rewrite evaluate_eqn in R;injection R as <- end.
destruct(reach_first _ _ _ _ Rest) as[(Bad & _)|(b & v & Step & Tail)];[discriminate Bad|].
unfold depth_message_decl in Step;inversion Step;subst.
pose proof(frame_slot_read en ev 112 msg E D Cell) as Read.
match goal with R:eval en _=Some _ |- _=>rewrite Read in R;injection R as <- end.
unfold has_word;rewrite(scoped_slot_sound (strlit "msg") reservoir_store nested_prepare nested_reservoir_exclusion
after_message_read reservoir_message_scope (set_var(strlit "msg")(ValWord msg)en) s save_reservoir C Tail eq_refl).
cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
Qed.
Theorem published_message_misses_reservoir_tag {F}(en:state 64 F) ev rec msg:
mapped en ->singleton_root en ev rec ->handler_frame_cells ev ->gas_cell en ev 112=panSem.Word msg ->
(rec+n2w 16)%w<>(msg+n2w 48)%w ->reservoir_tag_separate en ev rec.
Proof.
intros M Root (_ & Cells) V Away s local At _ L.
assert(D:memaddrs en(ev+n2w 112)%w) by(rewrite(proj2 M);apply Cells;try lia;reflexivity).
pose proof(reservoir_message_read en s ev msg (proj1 M)(proj1 Root) D V At) as Local.
unfold has_word in L,Local;rewrite Local in L;injection L as <-;exact Away.
Qed.
End Qz859.

Module Qz85a.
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
Import Qz378 Qz37a.
Local Opaque evaluate.
Import Qz33f Qz37b Qz2c4 Qz312 Qzc7 Qz33e Qz209 Qz1dd Qz15.
Import SourceSemantics.
Import Qz26 Qz1e2.
Import Qz257 Qz37d Qz256 Qz255 Qz489 Qz30f Qz483.
Import Qz782 Qz786 Qz37b Qz377 Qz33f Qz781 Qz479.
Import Qz787 Qz34e Qz341 Qz4af Qz18e Qz2ef.
Import Qz78a.
Import Qz48a Qzc0 Qz78d Qz78f Qz790 Qz785 Qz78e Qz505 Qza2 Qz78b Qz487 Qz136 Qz9c Qz9d Qz791 Qz3ba Qz4f8.
Import Qz12b Qz793 Qz794 Qz795 Qz248 Qz459 Qz8e Qz509.
Import Qz96 Qz789 Qz796.
Import asm.
Import panLang.
Import Qz79a Qz79b Qz799.
Import Parameters.
Import Qz1df.
Import Qz79c Qz79d Qz7a1 Qz1e3.
Import Qz7a2 Qz7a3.
Import Qz7a4 Qz84f Qz850 Qz852 Qz377 Qz7a6 Qz26 Qz45f.
Import SourceSemantics Parameters.
Import Qz853.
Import Qz859 Qz248.
Definition dispatch_mark (p:prog 64):=match p with
|Call _ f _|DecCall _ _ f _ _=>bool_decide(f=strlit "prepare_dispatch")|_=>false end.
Example inside_depth_excludes_dispatch:forallb(excluded_entry dispatch_mark nested_prepare)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Section Paths.
Context {F:Type}(en:state 64 F)(addr:word 64).
Definition dispatch_prefix_frame p:=forall s t, reached depth_prepare en p s ->
evaluate(p,s)=(None,t) ->memory t addr=memory s addr.
Fixpoint dispatch_path(p:prog 64):Prop:=
if excludes_site dispatch_mark nested_prepare p then True else match p with
|Dec _ _ _ b=>dispatch_path b
|Seq a b=>dispatch_path a /\dispatch_path b /\
(excludes_site dispatch_mark nested_prepare b=false ->dispatch_prefix_frame a)
|Call(Some(None,None)) f _=>nested_prepare f=true
|_=>False end.
Local Opaque guest_table evaluate.
Lemma dispatch_path_sound p:dispatch_path p ->forall s site t,code s=guest_table ->
reached depth_prepare en p s ->reached p s site t ->dispatch_mark site=true ->memory t addr=memory s addr.
Proof.
induction p;intros Check st site fin C At R Mark;
cbn [dispatch_path] in Check;
match type of Check with context[if ?test then _ else _]=>destruct test eqn:Safe end;
try solve[pose proof(excluded_reach _ _ inside_depth_excludes_dispatch _ _ _ _ C Safe R);congruence];
try contradiction;
destruct(reach_first _ _ _ _ R)as[(_ & ->)|(x & u & E & Tail)];try reflexivity;
pose proof(child_code _ _ _ _ C E)as Cu;pose proof(reached_child _ _ _ _ _ _ At E)as Next.
- inversion E;subst;exact(IHp Check _ _ _ Cu Next Tail Mark).
- destruct Check as(L & Right & Fr);inversion E;subst.
+ eapply IHp1;eassumption.
+ rewrite(IHp2 Right _ _ _ Cu Next Tail Mark);eapply Fr;[|eapply reached_child;[exact At|apply seq_left_run]|eassumption].
match goal with |- ?test=false=>destruct test eqn:Q end;[|reflexivity].
pose proof(excluded_reach _ _ inside_depth_excludes_dispatch _ _ _ _ Cu Q Tail);congruence.
- destruct o as[[dst handler]|];try contradiction;destruct dst,handler;try contradiction.
inversion E;subst.
match goal with H:Qz1d0.entry_call _ _ _ _ _ _ |- _=>
pose proof(excluded_body _ _ inside_depth_excludes_dispatch _ _ _ _ _ _ C H Check) as Off end.
pose proof(excluded_reach _ _ inside_depth_excludes_dispatch _ _ _ _ Cu Off Tail);congruence.
Qed.
Definition depth_authorizations:=match depth_prepare with Seq _ (Dec _ _ _ (Dec _ _ _ (Seq a _)))=>a|_=>Skip end.
Lemma skip_prefix:dispatch_prefix_frame Skip.
Proof. intros s t _ Run;rewrite evaluate_eqn in Run;injection Run as <-;reflexivity. Qed.
Lemma installed_dispatch_path:dispatch_prefix_frame depth_authorizations ->dispatch_path depth_prepare.
Proof.
intro Auth;change (True /\ (True /\ (True /\ ((nested_prepare (strlit "prepare_dispatch")=true) /\ True /\ (true=false ->dispatch_prefix_frame (Call (Some (None,None)) (strlit "prepare_dispatch") []))) /\ (false=false ->dispatch_prefix_frame Skip)) /\ (false=false ->dispatch_prefix_frame depth_authorizations)) /\ (false=false ->dispatch_prefix_frame Skip)).
repeat split;intros;try discriminate;try exact Auth;apply skip_prefix.
Qed.
End Paths.

Theorem original_dispatch_message {F}(en s:state 64 F) ev msg site args:
code en=guest_table ->gas_cell en ev 112=panSem.Word msg ->
dispatch_prefix_frame en (ev+n2w 112)%w depth_authorizations ->
reached depth_prepare en site s ->calls_here site(strlit "prepare_dispatch")args ->
gas_cell s ev 112=panSem.Word msg.
Proof.
intros C Init Auth At Here;assert(Mark:dispatch_mark site=true).
{ destruct site;cbn[calls_here] in Here;try contradiction;destruct Here as[-> _];reflexivity. }
unfold gas_cell;rewrite(dispatch_path_sound en _ depth_prepare (installed_dispatch_path en _ Auth)
en site s C (reached_root _ _) At Mark);exact Init.
Qed.
End Qz85a.

Module Qz85b.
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
Import Qz378 Qz37a.
Local Opaque evaluate.
Import Qz33f Qz37b Qz2c4 Qz312 Qzc7 Qz33e Qz209 Qz1dd Qz15.
Import SourceSemantics.
Import Qz26 Qz1e2.
Import Qz257 Qz37d Qz256 Qz255 Qz489 Qz30f Qz483.
Import Qz782 Qz786 Qz37b Qz377 Qz33f Qz781 Qz479.
Import Qz787 Qz34e Qz341 Qz4af Qz18e Qz2ef.
Import Qz78a.
Import Qz48a Qzc0 Qz78d Qz78f Qz790 Qz785 Qz78e Qz505 Qza2 Qz78b Qz487 Qz136 Qz9c Qz9d Qz791 Qz3ba Qz4f8.
Import Qz12b Qz793 Qz794 Qz795 Qz248 Qz459 Qz8e Qz509.
Import Qz96 Qz789 Qz796.
Import asm.
Import panLang.
Import Qz79a Qz79b Qz799.
Import Parameters.
Import Qz1df.
Import Qz79c Qz79d Qz7a1 Qz1e3.
Import Qz7a2 Qz7a3.
Import Qz7a4 Qz84f Qz850 Qz852 Qz377 Qz7a6 Qz26 Qz45f.
Import SourceSemantics Parameters.
Import Qz853.
Import Qz858.
Import Qz85a Qz859.
Definition authorization_call f:=bool_decide(f=strlit "set_delegation")||bool_decide(f=strlit "frame_state_gas_used").
Example authorization_plan:invariant_check direct_prepare authorization_call depth_authorizations=true.
Proof. vm_compute;reflexivity. Qed.
Example depth_keeps_active:keeps_key(strlit "ev")leaves_active depth_prepare=true.
Proof. vm_compute;reflexivity. Qed.
Lemma authorization_message_cell {F}(en:state 64 F) ev msg:
mapped en ->FLOOKUP(globals en)(strlit "ev")=Some(ValWord ev) ->handler_frame_cells ev ->
gas_cell en ev 112=panSem.Word msg ->w2n msg+176<=scratchStart ->scratchStart<=w2n ev ->
(forall p s args b ls rt,reached depth_prepare en p s ->calls_here p(strlit "set_delegation")args ->
Qz1d0.entry_call s(strlit "set_delegation")args b ls rt ->
table_writes_separate b(set_locals ls(dec_clock s))(ev+n2w 112)%w) ->
dispatch_prefix_frame en (ev+n2w 112)%w depth_authorizations.
Proof.
intros M Ev Cells Value Ext Floor Delegate initial final At Run.
set(addr:=(ev+n2w 112)%w). set(P:=fun s:state 64 F=>memory s addr=memory initial addr).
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
[exact Prior|unfold addr;rewrite frame_slot_offset by(pose proof(proj1 Cells);lia);lia].
* rewrite(store_above _ _ _ _ _ (w2n ev+192) Ms (gas_address_eval s _ ev 192 Active) ltac:(rewrite frame_slot_offset by(pose proof(proj1 Cells);lia);lia) E);
[exact Prior|unfold addr;rewrite frame_slot_offset by(pose proof(proj1 Cells);lia);lia].
* pose proof(reservoir_message_read en s ev msg (proj1 M) Ev Dom Value Visit)as Local.
destruct(gas_cell s ev 72)as[w]eqn:W.
assert(D:memaddrs s(ev+n2w 72)%w) by(rewrite(proj2 Ms);apply(proj2 Cells);try lia;reflexivity).
destruct(stored_word s t _ _ _ _ (increment_eval s _ msg (n2w 48) Local) (frame_slot_read s ev 72 w Active D W) E)as(_ & _ & Keep).
rewrite Keep;[exact Prior|intro Eq;apply(f_equal w2n) in Eq;unfold addr in Eq;rewrite !frame_slot_offset in Eq by(pose proof(proj1 Cells);unfold scratchStart in Ext;change(dimword 64) with 18446744073709551616 in *;lia);lia].
- intros p f args Q Here s b ls rt r t Visit Prior Enter E Flow;unfold authorization_call in Q;apply orb_true_iff in Q as[H|H];apply bool_decide_spec in H;subst f;
pose proof(path_code _ _ (proj1 M) _ _ Visit) as C;pose proof Enter as(vs & _ & L & _).
+ assert(Fn:FLOOKUP guest_table(strlit "set_delegation")=Some([],(function_body guestFn_set_delegation,One))) by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ C Fn L) as ->.
set(st:=set_locals ls(dec_clock s)) in *;unfold P in *;rewrite(run_memory_cell _ st addr C (Delegate _ _ _ _ _ _ Visit Here Enter) (_,st) (reached_root _ _) ltac:(vm_compute;reflexivity) r t E);exact Prior.
+ assert(Fn:FLOOKUP guest_table(strlit "frame_state_gas_used")=Some([(strlit "e",One)],(function_body guestFn_frame_state_gas_used,One))) by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ C Fn L) as ->.
exact(Same _ _ (arithmetic_read_only_sound _ (@no_reads_sound F) (function_body guestFn_frame_state_gas_used) eq_refl (set_locals ls(dec_clock s)) t r C E) Prior). }
exact(Act initial None final At eq_refl Run Logic.I).
Qed.
End Qz85b.

Module Qz85c.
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
Import Qz384 Qz385 Qz1d0 Qz3b6 Qzf5 Qz2ff Qz2f3 Qzf3 Qz2f4 Qz21f Qz6f Qzf6.
Local Opaque evaluate.
Import Qz343 Qzc7 Qz250.
Import Ast.
Import Qz128 Qz137 Qz3de.
Import lemmas.
Import Qz8e.
Import alist.
Import panProps.
Import Qzb1 Qz3ab Qz3b2 Qz9d Qzb2 Qzc.
Import asm.
Import Qz3df Qzc4 Qz9c Qz136 Qzd5.
Import Qz3e0 Qz3e1.
Import Qz163 Qz22 Qz11 Qzf2 Qz76 Qz2c0 Qz3d6 Qza1 Qz32d.
Import Qzb4 Qz96.
Import Qz112 Qz3e4 Qzf0 Qz3e3.
Import Parameters.
Import Qz3e5 Qz3e7 Qz3e6 Qz3e8 Qz3e9.
Import Qz3ea.
Local Opaque guest_table.
Import Qz3eb Qz3ec Qz3ed.
Import Qz3ee.
Local Opaque guest_table.
Import Qz3ef Qz3f0 Qz3aa Qz258.
Import Qz3f1 Qz3f4 Qzcb.
Import Qz3f6 Qz3f5 Qz3f7 Qz3f8 Qz1d1 Qz332 Qz32c Qzaf.
Import Qz3f9 Qz452 Qz455 Qz456.
Import Qz457 Qz458 Qz41f Qz44f.
Import Qz248 Qz459 Qz45e Qz45d Qz428 Qz45c Qz45a Qz15 Qz462 Qz26 Qz45f.
Import Qz306 Qz307 Qz308.
Import Qz463 Qz30f Qz30c Qz309 Qz30a.
Import Qz465 Qz464 Qz5ec Qz348.
Import Qzf Qz1d0 Qz255 Qz1dd Qz256 ProtectedGlobal.
Import string.
Open Scope N_scope.


Import Qz257 Qz309.
Import Parameters.
Import Qz30a Qz30b Qz30c Qz30d Qz30e.
Import Qz30f Qz306 Qz307 Qz308 Qz248.
Import Qz1e3 Qz1a0 Qz9b Qz5ce Qz5ed Qz5da Qz5d8 Qz5cf Qz5cc.
Import alignment.
Import Qz5ef Qz45e Qz45d Qz462 Qz428.
Import Qz79e Qz79a Qz7a0 Qz34e Qz342 Qzb0.
Import panLang.
Definition deleg_body:=function_body guestFn_set_delegation.
Definition code_key:=strlit "code".
Definition code_addr (i:N):exp 64:=if i=?0 then Var Local code_key else increment code_key(n2w i).
Definition prefix_byte i n:prog 64:=StoreByte(code_addr i)(Const(n2w n)).
Definition copy_args:list(exp 64):=[code_addr 3;panLang.Load One(increment(strlit "auth")(n2w 32));Const(n2w 20)].
Definition code_copy:prog 64:=Call(Some(None,None))(strlit "memcpy")copy_args.
Definition publish_code:prog 64:=Call(Some(None,None))(strlit "set_code")[Var Local(strlit "authority");Var Local code_key;Const(n2w 23)].
Definition copy_tail:=Seq code_copy publish_code.
Definition third_tail:=Seq(prefix_byte 2 0)copy_tail.
Definition second_tail:=Seq(prefix_byte 1 1)third_tail.
Definition first_tail:=Seq(prefix_byte 0 239)second_tail.
Definition code_alloc:=DecCall code_key One(strlit "alloc")[Const(n2w 24)]first_tail.
Definition alloc_code_mark(p:prog 64):=match p with DecCall k One f [Const n] _=>
bool_decide(k=code_key)&&bool_decide(f=strlit "alloc")&&bool_decide(n=n2w 24)|_=>false end.
Definition code_addr_mark i(e:exp 64):=match e with
|Var Local k=>bool_decide(k=code_key)&&(i=?0)
|Op Add [Var Local k;Const w]=>bool_decide(k=code_key)&&bool_decide(w=n2w i)
|_=>false end.
Definition byte_mark i n(p:prog 64):=match p with StoreByte e(Const v)=>code_addr_mark i e&&bool_decide(v=n2w n)|_=>false end.
Definition copy_mark(p:prog 64):=match p with Call _ f [e;_;Const n]=>bool_decide(f=strlit "memcpy")&&code_addr_mark 3 e&&bool_decide(n=n2w 20)|_=>false end.
Definition seq_mark(m:prog 64->bool)(p:prog 64):=match p with Seq a _=>m a|_=>false end.
Example allocation_sources:
forallb(excluded_entry alloc_code_mark writer_family)(functions guestAst)=true /\
forallb(excluded_entry alloc_code_mark init_only)(functions guestAst)=true.
Proof. vm_compute;split;reflexivity. Qed.
Example header_parents:
sole_parent(seq_mark(byte_mark 0 239))code_alloc /\sole_parent(seq_mark(byte_mark 1 1))first_tail /\
sole_parent(seq_mark(byte_mark 2 0))second_tail /\sole_parent(seq_mark copy_mark)third_tail /\
sole_parent(byte_mark 0 239)first_tail /\sole_parent(byte_mark 1 1)second_tail /\
sole_parent(byte_mark 2 0)third_tail /\sole_parent copy_mark copy_tail.
Proof. vm_compute;repeat split;reflexivity. Qed.
Definition code_buffer {F}(s:state 64 F):=exists dst,has_word s code_key dst /\w2n dst+24<=scratchStart.
Lemma allocated_code_range {F}(start s:state 64 F):mapped start ->base_addr start=n2w sourceBase ->
reached Qz15.entry_call start first_tail s ->code_buffer s.
Proof.
intros M Base At;pose proof(proj1 M) as C.
destruct(recover_sole_parent _ _ _ _ _ (proj1 header_parents) C At eq_refl) as(en & Alloc & Step).
pose proof(source_selected_heap alloc_code_mark (proj1 allocation_sources)(proj2 allocation_sources)
eq_refl eq_refl eq_refl start en code_alloc M Base eq_refl Alloc) as(hp & Pointer & Lo & Hi & Align).
unfold code_alloc in Step;inversion Step;subst;
match goal with E:Qz1d0.entry_call _ _ _ _ _ _ |- _=>destruct E as(vs & A & L & _);injection A as <- end.
all:unfold lookup_code in L;rewrite(path_code _ _ C _ _ Alloc),alloc_lookup_fields in L;destruct(_ && _)%bool in L;try discriminate L.
injection L as BodyEq LocEq ShEq;subst.
match goal with H:evaluate(_,?st)=(Some(panSem.Return ?v),?z) |- _=>
destruct(heap_alloc_return st z (n2w 24) v (path_code _ _ C _ _ Alloc) eq_refl H) as(dst & Old & Space & End & -> & _) end.
change(FLOOKUP(globals en)(strlit "heap_ptr")=Some(ValWord dst)) in Old;rewrite Pointer in Old;injection Old as <-.
exists hp;split;[unfold has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity|].
specialize(Space Hi);change(w2n(n2w 24:word 64)) with 24 in Space;change(w2n heap_limit) with scratchStart in End;lia.
Qed.

Import Qz76.
Section Header.
Context {F:Type}(start:state 64 F).
Definition reached_buffer p:=forall s,reached Qz15.entry_call start p s ->code_buffer s.
Context(C:code start=guest_table).
Lemma right_buffer m a b:sole_parent m (Seq a b) ->m b=true ->a<>b ->
nested_stride code_key a=Some 0 ->reached_buffer(Seq a b) ->reached_buffer b.
Proof.
intros Parents Mark Ne Fr Buf s At;destruct(recover_sole_parent _ _ _ _ _ Parents C At Mark)as(en & Visit & Edge).
destruct(Buf en Visit)as(dst & D & End);inversion Edge;subst;try congruence.
exists dst;split;[|exact End].
match goal with H:evaluate(_,_)=(None,_) |- _=>pose proof(nested_stride_sound _ _ _ Fr en _ D) as Keep;rewrite H,(proj1 WORD_ADD_0) in Keep;exact Keep end.
Qed.
Lemma left_buffer m a b:sole_parent m (Seq a b) ->m a=true ->a<>b ->
reached_buffer(Seq a b) ->reached_buffer a.
Proof.
intros Parents Mark Ne Buf s At;destruct(recover_sole_parent _ _ _ _ _ Parents C At Mark)as(en & Visit & Edge).
inversion Edge;subst;[exact(Buf _ Visit)|congruence].
Qed.
Lemma reached_header_buffers:mapped start ->base_addr start=n2w sourceBase ->
reached_buffer(prefix_byte 0 239) /\reached_buffer(prefix_byte 1 1) /\reached_buffer(prefix_byte 2 0) /\reached_buffer code_copy.
Proof.
intros M Base;destruct header_parents as(P0 & P1 & P2 & P3 & A & B & D & E).
assert(First:reached_buffer first_tail) by(intros s R;exact(allocated_code_range start s M Base R)).
assert(Second:reached_buffer second_tail) by(exact(right_buffer _ _ _ P1 eq_refl ltac:(discriminate) eq_refl First)).
assert(Third:reached_buffer third_tail) by(exact(right_buffer _ _ _ P2 eq_refl ltac:(discriminate) eq_refl Second)).
assert(Copy:reached_buffer copy_tail) by(exact(right_buffer _ _ _ P3 eq_refl ltac:(discriminate) eq_refl Third)).
repeat split;first[exact(left_buffer _ _ _ A eq_refl ltac:(discriminate) First)|
exact(left_buffer _ _ _ B eq_refl ltac:(discriminate) Second)|
exact(left_buffer _ _ _ D eq_refl ltac:(discriminate) Third)|
exact(left_buffer _ _ _ E eq_refl ltac:(discriminate) Copy)].
Qed.
End Header.
End Qz85c.

Module Qz85d.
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
Import Qz384 Qz385 Qz1d0 Qz3b6 Qzf5 Qz2ff Qz2f3 Qzf3 Qz2f4 Qz21f Qz6f Qzf6.
Local Opaque evaluate.
Import Qz343 Qzc7 Qz250.
Import Ast.
Import Qz128 Qz137 Qz3de.
Import lemmas.
Import Qz8e.
Import alist.
Import panProps.
Import Qzb1 Qz3ab Qz3b2 Qz9d Qzb2 Qzc.
Import asm.
Import Qz3df Qzc4 Qz9c Qz136 Qzd5.
Import Qz3e0 Qz3e1.
Import Qz163 Qz22 Qz11 Qzf2 Qz76 Qz2c0 Qz3d6 Qza1 Qz32d.
Import Qzb4 Qz96.
Import Qz112 Qz3e4 Qzf0 Qz3e3.
Import Parameters.
Import Qz3e5 Qz3e7 Qz3e6 Qz3e8 Qz3e9.
Import Qz3ea.
Local Opaque guest_table.
Import Qz3eb Qz3ec Qz3ed.
Import Qz3ee.
Local Opaque guest_table.
Import Qz3ef Qz3f0 Qz3aa Qz258.
Import Qz3f1 Qz3f4 Qzcb.
Import Qz3f6 Qz3f5 Qz3f7 Qz3f8 Qz1d1 Qz332 Qz32c Qzaf.
Import Qz3f9 Qz452 Qz455 Qz456.
Import Qz457 Qz458 Qz41f Qz44f.
Import Qz248 Qz459 Qz45e Qz45d Qz428 Qz45c Qz45a Qz15 Qz462 Qz26 Qz45f.
Import Qz306 Qz307 Qz308.
Import Qz463 Qz30f Qz30c Qz309 Qz30a.
Import Qz465 Qz464 Qz5ec Qz348.
Import Qzf Qz1d0 Qz255 Qz1dd Qz256 ProtectedGlobal.
Import string.
Open Scope N_scope.


Import Qz257 Qz309.
Import Parameters.
Import Qz30a Qz30b Qz30c Qz30d Qz30e.
Import Qz30f Qz306 Qz307 Qz308 Qz248.
Import Qz1e3 Qz1a0 Qz9b Qz5ce Qz5ed Qz5da Qz5d8 Qz5cf Qz5cc.
Import alignment.
Import Qz5ef Qz45e Qz45d Qz462 Qz428.
Import Qz79e Qz79a Qz7a0 Qz34e Qz342 Qzb0.
Import panLang.
Import Qz85c.
Definition header_byte a v:=byte_mark 0 239(StoreByte a v)||byte_mark 1 1(StoreByte a v)||byte_mark 2 0(StoreByte a v).
Lemma marked_left_source {F} mark a b(start s:state 64 F) p:
sole_parent mark (Seq a b) -> mark b=false ->code start=guest_table ->
reached Qz15.entry_call start p s ->mark p=true ->p=a.
Proof.
intros Parent Off C At On;destruct(recover_sole_parent _ _ _ _ _ Parent C At On)as(en & Visit & Edge).
inversion Edge;subst;congruence.
Qed.
Lemma reached_header_address {F}(start s:state 64 F) a e dst addr: mapped start ->
base_addr start=n2w sourceBase ->scratchStart<=w2n addr ->
reached Qz15.entry_call start(StoreByte a e)s ->header_byte a e=true ->
eval s a=Some(ValWord dst) ->addr<>byte_align dst.
Proof.
intros M Base Floor At Mark Dest.
destruct(reached_header_buffers start (proj1 M) M Base)as(First & Second & Third & Copy).
destruct header_parents as(_ & _ & _ & _ & A & B & D & _).
unfold header_byte in Mark;repeat rewrite Bool.orb_true_iff in Mark;destruct Mark as[[H|H]|H].
all:first[pose proof(marked_left_source _ _ _ _ _ _ A eq_refl (proj1 M) At H) as Eq|
pose proof(marked_left_source _ _ _ _ _ _ B eq_refl (proj1 M) At H) as Eq|
pose proof(marked_left_source _ _ _ _ _ _ D eq_refl (proj1 M) At H) as Eq].
all:rewrite Eq in At;injection Eq as -> ->;
first[destruct(First s At)as[buf [Ptr Bound]]|destruct(Second s At)as[buf [Ptr Bound]]|destruct(Third s At)as[buf [Ptr Bound]]].
- change(FLOOKUP(locals s)code_key=Some(ValWord dst)) in Dest;unfold has_word in Ptr;rewrite Ptr in Dest;injection Dest as <-.
intro Eq;apply(f_equal w2n)in Eq;unfold byte_align in Eq;rewrite w2n_align in Eq;change(w2n addr=w2n buf/8*8)in Eq;lia.
- change(eval s(increment code_key(n2w 1))=Some(ValWord dst))in Dest;
rewrite(increment_eval s _ buf _ Ptr) in Dest;injection Dest as <-.
intro Eq;apply(f_equal w2n)in Eq;unfold byte_align in Eq;rewrite w2n_align in Eq;change(w2n addr=w2n(buf+n2w 1)%w/8*8)in Eq;
rewrite frame_slot_offset in Eq by(unfold scratchStart in Bound;change(dimword 64) with 18446744073709551616;lia);lia.
- change(eval s(increment code_key(n2w 2))=Some(ValWord dst))in Dest;
rewrite(increment_eval s _ buf _ Ptr) in Dest;injection Dest as <-.
intro Eq;apply(f_equal w2n)in Eq;unfold byte_align in Eq;rewrite w2n_align in Eq;change(w2n addr=w2n(buf+n2w 2)%w/8*8)in Eq;
rewrite frame_slot_offset in Eq by(unfold scratchStart in Bound;change(dimword 64) with 18446744073709551616;lia);lia.
Qed.
Lemma reached_code_copy {F}(start s:state 64 F) site args b ls rt addr:
mapped start ->base_addr start=n2w sourceBase ->scratchStart<=w2n addr ->
reached Qz15.entry_call start site s ->copy_mark site=true ->calls_here site(strlit "memcpy")args ->
Qz1d0.entry_call s(strlit "memcpy")args b ls rt ->table_writes_separate b(set_locals ls(dec_clock s))addr.
Proof.
intros M Base Floor At Mark Here(vs & Args & L & Tick).
destruct header_parents as(_ & _ & _ & _ & _ & _ & _ & Parent).
pose proof(marked_left_source _ _ _ _ _ _ Parent eq_refl (proj1 M) At Mark) as ->.
destruct Here as(_ & <-);destruct(reached_header_buffers start (proj1 M) M Base)as(_ & _ & _ & Copy).
destruct(Copy s At)as(buf & Ptr & Bound).
change(extra.OPT_MMAP(eval s)[increment code_key(n2w 3);panLang.Load One(increment(strlit "auth")(n2w 32));Const(n2w 20)]=Some vs) in Args;
cbn [extra.OPT_MMAP] in Args;rewrite(increment_eval s _ buf _ Ptr) in Args;destruct(eval s(panLang.Load One(increment(strlit "auth")(n2w 32))))as[v|]in Args;[injection Args as <-|discriminate Args].
assert(Fn:FLOOKUP guest_table(strlit "memcpy")=Some([(strlit "dst",One);(strlit "src",One);(strlit "n",One)],(function_body guestFn_memcpy,One))) by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(path_code _ _ (proj1 M) _ _ At),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
apply(memcpy_reached_writes _ (buf+n2w 3)%w 20 addr);try reflexivity;
rewrite frame_slot_offset by(unfold scratchStart in Bound;change(dimword 64) with 18446744073709551616;lia);lia.
Qed.
End Qz85d.

Module Qz85e.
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
Import Qz378 Qz37a.
Local Opaque evaluate.
Import Qz33f Qz37b Qz2c4 Qz312 Qzc7 Qz33e Qz209 Qz1dd Qz15.
Import SourceSemantics.
Import Qz26 Qz1e2.
Import Qz257 Qz37d Qz256 Qz255 Qz489 Qz30f Qz483.
Import Qz782 Qz786 Qz37b Qz377 Qz33f Qz781 Qz479.
Import Qz787 Qz34e Qz341 Qz4af Qz18e Qz2ef.
Import Qz78a.
Import Qz48a Qzc0 Qz78d Qz78f Qz790 Qz785 Qz78e Qz505 Qza2 Qz78b Qz487 Qz136 Qz9c Qz9d Qz791 Qz3ba Qz4f8.
Import Qz12b Qz793 Qz794 Qz795 Qz248 Qz459 Qz8e Qz509.
Import Qz96 Qz789 Qz796.
Import asm.
Import panLang.
Import Qz79a Qz79b Qz799.
Import Parameters.
Import Qz1df.
Import Qz79c Qz79d Qz7a1 Qz1e3.
Import Qz7a2 Qz7a3.
Import Qz7a4 Qz84f Qz850 Qz852 Qz377 Qz7a6 Qz26 Qz45f.
Import SourceSemantics Parameters.
Import Qz853.
Import Qz858.
Import Qz85a Qz85b.
Import Qz85c Qz85d.
Lemma separated_fee_writes {F}(s:state 64 F) f args b ls rt ev addr:
code s=guest_table ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->
(forall i,List.In i [64;72;184;192] -> addr<>(ev+n2w i)%w) ->fee_entry f=true ->
Qz1d0.entry_call s f args b ls rt ->table_writes_separate b(set_locals ls(dec_clock s))addr.
Proof.
intros C Ev Away Fee Enter;assert(Member:fee_member f=true) by(unfold fee_member;rewrite Fee;reflexivity).
pose proof(excluded_body foreign_fee_store fee_member fee_store_table s f args b ls rt C Enter Member) as Region.
assert(NoChange:keeps_key(strlit "ev")leaves_active b=true).
{ apply(allowed_callee _ _ (proj1 active_writer_table) _ _ _ _ _ _ C Enter).
unfold fee_entry in Fee;apply Bool.orb_true_iff in Fee as[F1|F2];[apply bool_decide_spec in F1;subst f|apply bool_decide_spec in F2;subst f];vm_compute;reflexivity. }
set(en:=set_locals ls(dec_clock s)) in *;split.
- intros a e q dst v At D V;pose proof(excluded_reach _ _ fee_store_table _ en _ q C Region At) as Check.
change(negb(fee_store_ok a e)=false) in Check;apply Bool.negb_false_iff in Check.
destruct(actual_fee_store a e Check) as(i & I & -> & Sc);destruct(scalar_rhs_value _ _ _ Sc V) as(w & ->).
pose proof(proj2(reached_keeps_key _ _ (proj1 active_writer_table) _ en _ _ C NoChange At)) as G.
rewrite(gas_address_eval q _ ev i (eq_trans G Ev)) in D;injection D as <-;split;[|exact Logic.I].
exact(Away i I).
- intros a e q dst At;pose proof(excluded_reach _ _ fee_store_table _ en _ q C Region At) as Bad;discriminate Bad.
Qed.

Definition delegation_data f:=existsb(fun g=>bool_decide(f=g))(List.map strlit
["htab_new";"htab_set";"recover_authority";"set_code";"increment_nonce";"decode_account_from_leaf";"keccak256";"key_to_nibbles"]).
Definition delegation_cut f:= fee_entry f||bool_decide(f=strlit "acct_new")||bool_decide(f=strlit "sk_make")||delegation_data f.
Definition delegation_calls p f:=if bool_decide(f=strlit "memcpy") then copy_mark p else bounded_writers delegation_cut 12 f.
Example delegation_cut_checked:site_writer_check(fun _ _=>false)header_byte delegation_calls deleg_body=true.
Proof. vm_compute;reflexivity. Qed.
Example delegation_keeps_active:keeps_key(strlit "ev")leaves_active deleg_body=true.
Proof. vm_compute;reflexivity. Qed.
Theorem delegation_data_footprint input ctxt s0 k en ev addr:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz15.entry_call start deleg_body en ->FLOOKUP(globals en)(strlit "ev")=Some(ValWord ev) ->
scratchStart<=w2n addr ->(forall i,List.In i [64;72;184;192] ->addr<>(ev+n2w i)%w) ->
(forall site s f args b ls rt,reached deleg_body en site s ->calls_here site f args ->
delegation_data f=true ->Qz1d0.entry_call s f args b ls rt ->table_writes_separate b(set_locals ls(dec_clock s))addr) ->
table_writes_separate deleg_body en addr.
Proof.
intros D start Root Ev Floor Away Data.
assert(M:mapped start) by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
assert(Base:base_addr start=n2w sourceBase) by exact(declaration_base _ _ _ D).
pose proof(path_code _ _ (proj1 M) _ _ Root)as C.
apply(site_writer_footprint(fun _ _=>false)header_byte delegation_calls deleg_body en addr delegation_cut_checked).
- intros site s f args b ls rt At Here Good Enter;unfold delegation_calls in Good;destruct(bool_decide(f=strlit "memcpy"))eqn:Eq.
+ apply bool_decide_spec in Eq;subst f;exact(reached_code_copy start s site args b ls rt addr M Base Floor (reached_trans _ _ _ _ _ _ Root At) Good Here Enter).
+ refine(bounded_writers_sound delegation_cut deleg_body en addr C _ 12 site s f args b ls rt At Here Good Enter).
intros p u g xs q loc sh Visit Call Class Entry.
pose proof(reached_trans _ _ _ _ _ _ Root Visit) as All.
unfold delegation_cut in Class;repeat rewrite Bool.orb_true_iff in Class;destruct Class as[[[Fee|Acct]|Sk]|Other].
* pose proof(proj2(reached_keeps_key _ _ (proj1 active_writer_table) _ en _ _ C delegation_keeps_active Visit))as G.
exact(separated_fee_writes u g xs q loc sh ev addr (path_code _ _ C _ _ Visit) (eq_trans G Ev) Away Fee Entry).
* apply bool_decide_spec in Acct;subst g.
assert(G:global_word start(strlit "empty_trie_root")).
{ change(global_word s0(strlit "empty_trie_root"));eapply(install_word _ guestAst _ s0 false);[discriminate|exact D|vm_compute;reflexivity]. }
exact(account_constructor_writes start u p xs q loc sh addr M Base G All Call Entry Floor).
* apply bool_decide_spec in Sk;subst g.
destruct(reached_storage_key_range start M Base (initialized_sk_range _ _ D) p u All)as(buf & Buf & End).
destruct Entry as(vs & A & L & Tick);pose proof(path_code _ _ C _ _ Visit)as Cu.
assert(Fn:FLOOKUP guest_table(strlit "sk_make")=Some([(strlit "addr",One);(strlit "key",One)],(function_body guestFn_sk_make,One))) by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ Cu Fn L)as ->.
exact(storage_key_reached_writes (set_locals loc(dec_clock u))buf addr Cu Buf ltac:(lia)).
* exact(Data _ _ _ _ _ _ _ Visit Call Other Entry).
- intros a e st dst v Visit Bad;discriminate Bad.
- intros a e st dst Visit Mark Dest;exact(reached_header_address start st a e dst addr M Base Floor
(reached_trans _ _ _ _ _ _ Root Visit) Mark Dest).
Qed.
End Qz85e.

Module Qz85f.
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
Import Qz384 Qz385 Qz1d0 Qz3b6 Qzf5 Qz2ff Qz2f3 Qzf3 Qz2f4 Qz21f Qz6f Qzf6.
Local Opaque evaluate.
Import Qz343 Qzc7 Qz250.
Import Ast.
Import Qz128 Qz137 Qz3de.
Import lemmas.
Import Qz8e.
Import alist.
Import panProps.
Import Qzb1 Qz3ab Qz3b2 Qz9d Qzb2 Qzc.
Import asm.
Import Qz3df Qzc4 Qz9c Qz136 Qzd5.
Import Qz3e0 Qz3e1.
Import Qz163 Qz22 Qz11 Qzf2 Qz76 Qz2c0 Qz3d6 Qza1 Qz32d.
Import Qzb4 Qz96.
Import Qz112 Qz3e4 Qzf0 Qz3e3.
Import Parameters.
Import Qz3e5 Qz3e7 Qz3e6 Qz3e8 Qz3e9.
Import Qz3ea.
Local Opaque guest_table.
Import Qz3eb Qz3ec Qz3ed.
Import Qz3ee.
Local Opaque guest_table.
Import Qz3ef Qz3f0 Qz3aa Qz258.
Import Qz3f1 Qz3f4 Qzcb.
Import Qz3f6 Qz3f5 Qz3f7 Qz3f8 Qz1d1 Qz332 Qz32c Qzaf.
Import Qz3f9 Qz452 Qz455 Qz456.
Import Qz457 Qz458 Qz41f Qz44f.
Import Qz248 Qz459 Qz45e Qz45d Qz428 Qz45c Qz45a Qz15 Qz462 Qz26 Qz45f.
Import Qz306 Qz307 Qz308.
Import Qz463 Qz30f Qz30c Qz309 Qz30a.
Import Qz465 Qz464 Qz5ec Qz348.
Import Qzf Qz1d0 Qz255 Qz1dd Qz256 ProtectedGlobal.
Import string.
Open Scope N_scope.


Import Qz257 Qz309.
Import Parameters.
Import Qz30a Qz30b Qz30c Qz30d Qz30e.
Import Qz30f Qz306 Qz307 Qz308 Qz248.
Import Qz1e3 Qz1a0 Qz9b Qz5ce Qz5ed Qz5da Qz5d8 Qz5cf Qz5cc.
Import alignment.
Import Qz5ef Qz45e Qz45d Qz462 Qz428.
Import Qz79e Qz79a Qz7a0 Qz34e Qz342 Qzb0.
Import panLang.
Import Qz7a6 Qz7a7 Qz466 Qz84d Qz341 Qz1d6.
Import Qz851 Qz79f Qz377 Qz1e2 Qz4f8 Qz1e3 Qz79c.
Import list.
Import extra.
Import Qz509 Qz799 Qz794 Qz798 Qz79b.
Definition table_fields:=match function_body guestFn_htab_new with DecCall _ _ _ _ p=>p|_=>Skip end.
Definition header_key:=strlit "t".
Definition table_header_mark(p:prog 64):=match p with Store (Op Add [Var Local k;Const off]) _=>bool_decide(k=header_key)&&(w2n off<=?80)|_=>false end.
Definition table_field_env:lexical_env:=(FEMPTY |+ (strlit "key_len",One)) |+ (strlit "cap",One).
Example table_field_checks:
forallb(excluded_entry table_header_mark dispatch_reader)(functions guestAst)=true /\
scoped_slot header_key table_header_mark dispatch_reader table_fields=true /\
scalar_store_scope table_header_mark dispatch_reader table_field_env table_fields=true /\
direct_writer_check(fun a e=>table_header_mark(Store a e))(fun _ _=>false)dispatch_reader table_fields=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma field_offset a e:table_header_mark(Store a e)=true ->exists i,w2n i<=80 /\a=increment header_key i.
Proof. intro Q;unfold table_header_mark in Q;solve_mark_match Q;apply andb_true_iff in Q as(K & B);apply bool_decide_spec in K;subst;apply N.leb_le in B;eauto. Qed.
Lemma table_field_writes {F}(s:state 64 F)t addr:
code s=guest_table ->has_word s header_key t ->lexical_state table_field_env s ->w2n t+88<=w2n addr ->
table_writes_separate table_fields s addr.
Proof.
intros C Ptr Lex End;destruct table_field_checks as(Closed & Scope & Shapes & Direct).
apply(direct_writer_footprint _ _ _ _ _ _ Direct).
- intros p u f xs b ls rt At Here Read Enter.
pose proof(path_code _ _ C _ _ At) as Cu.
pose proof(excluded_body any_store dispatch_reader dispatch_readers_closed u f xs b ls rt Cu Enter Read) as Z.
split;intros a e st dst;[intros v Visit|intro Visit];pose proof(excluded_reach any_store dispatch_reader dispatch_readers_closed _ (set_locals ls(dec_clock u)) _ st Cu Z Visit) as Bad;discriminate Bad.
- intros a e u dst v At Mark D V.
destruct(scoped_stores_scalar _ _ Closed _ _ Shapes s u a e C Lex At Mark v V)as(w & ->).
pose proof(scoped_slot_sound header_key _ _ Closed table_fields Scope s u _ C At Mark)as Same.
destruct(field_offset _ _ Mark)as(i & B & ->);rewrite(increment_eval u _ t _ (eq_trans Same Ptr))in D;injection D as <-.
split;[|exact Logic.I];intro Eq;apply(f_equal w2n)in Eq;rewrite <-(n2w_w2n i),frame_slot_offset in Eq by(pose proof(w2n_lt addr);lia);lia.
- intros a e st dst At Bad;discriminate Bad.
Qed.
Definition table_alloc_mark(p:prog 64):=match p with DecCall k One f [Const n] _=>
bool_decide(k=header_key)&&bool_decide(f=strlit "alloc")&&bool_decide(n=n2w 88)|_=>false end.
Example table_alloc_sources:forallb(excluded_entry table_alloc_mark writer_family)(functions guestAst)=true /\forallb(excluded_entry table_alloc_mark init_only)(functions guestAst)=true.
Proof. vm_compute;split;reflexivity. Qed.
Definition table_params:=[(strlit "key_len",One);(strlit "cap",One)].
Example table_decl:FLOOKUP guest_table(strlit "htab_new")=Some(table_params,(function_body guestFn_htab_new,One)).
Proof. vm_compute;reflexivity. Qed.
Lemma table_inputs {F}(s:state 64 F)args ls rt p:code s=guest_table ->
lookup_code(code s)(strlit "htab_new")args=Some(p,(ls,rt)) ->exists (l c:panSem.v 64), FLOOKUP ls(strlit "key_len")=Some l /\ FLOOKUP ls(strlit "cap")=Some c /\shape_of l=One /\shape_of c=One.
Proof.
intros C L;unfold lookup_code in L;rewrite C,table_decl in L;destruct(_ && _)%bool eqn:Good in L;[injection L as <- <- <-|discriminate].
apply Bool.andb_true_iff in Good as(_ & Shapes);apply bool_decide_spec in Shapes.
cbv [table_params] in Shapes;repeat match goal with H:list.LIST_REL _ (_::_) _ |- _=>inversion H;clear H;subst end.
match goal with H:list.LIST_REL _ [] _ |- _=>inversion H;clear H;subst end.
do 2 eexists;repeat split;reflexivity || symmetry;assumption.
Qed.
Lemma table_input_shapes {F}(s:state 64 F)args ls rt p:code s=guest_table ->
lookup_code(code s)(strlit "htab_new")args=Some(p,(ls,rt)) ->lexical_state table_field_env (set_locals ls s).
Proof.
intros C L;destruct(table_inputs s args ls rt p C L) as(l & c & Len & Cap & Sl & Sc).
intros key sh;unfold table_field_env;rewrite !FLOOKUP_UPDATE;
destruct(decide(key=strlit "cap"))as[->|N];[|destruct(decide(key=strlit "key_len"))as[->|N2]];intro E.
- injection E as <-;unfold slot_shape;change(option_map (@shape_of 64) (FLOOKUP ls(strlit "cap"))=Some One);rewrite Cap;cbn;congruence.
- injection E as <-;unfold slot_shape;change(option_map (@shape_of 64) (FLOOKUP ls(strlit "key_len"))=Some One);rewrite Len;cbn;congruence.
- rewrite FLOOKUP_EMPTY in E;repeat match type of E with context[if ?x then _ else _]=>destruct x end;congruence.
Qed.
Local Opaque table_fields function_body guest_table evaluate.
Theorem heap_table_constructor_writes {F}(start s:state 64 F) site args p ls rt addr:
mapped start ->base_addr start=n2w sourceBase ->
reached Qz15.entry_call start site s ->calls_here site(strlit "htab_new")args ->
Qz1d0.entry_call s(strlit "htab_new")args p ls rt ->scratchStart<=w2n addr ->
table_writes_separate p(set_locals ls(dec_clock s))addr.
Proof.
intros M Base At Here Enter Floor;pose proof(path_code _ _ (proj1 M) _ _ At) as C.
pose proof Enter as(vs & A & L & Tick);pose proof(mapped_body _ _ _ _ _ _ _ _ _ C table_decl L) as ->.
pose proof(table_input_shapes _ _ _ _ _ C L) as Lex.
set(en:=set_locals ls(dec_clock s));assert(Site:reached Qz15.entry_call start(function_body guestFn_htab_new)en).
{ eapply reached_child;[exact At|];destruct site;cbn [calls_here] in Here;try contradiction;destruct Here as[-> ->];first[eapply(called_run _ _ _ _ _ ls rt)|eapply(bound_run _ _ _ _ _ _ _ ls rt)];exact Enter. }
destruct(source_selected_heap table_alloc_mark (proj1 table_alloc_sources)(proj2 table_alloc_sources) eq_refl eq_refl eq_refl start en (function_body guestFn_htab_new) M Base eq_refl Site)as(hp & Hp & Lo & Hi & Align).
apply writes_safe_separate;intros q t Path.
assert(Form:function_body guestFn_htab_new=DecCall(strlit "t")One(strlit "alloc")[Const(n2w 88)]table_fields) by reflexivity.
rewrite Form in Path;destruct(reach_first _ _ _ _ Path) as[(<- & <-)|(b & u & Edge & More)];[exact Logic.I|].
inversion Edge;subst;match goal with E:Qz1d0.entry_call _ _ _ _ _ _ |- _=>destruct E as(av & AA & LL & _);injection AA as <- end.
all:unfold lookup_code in LL;rewrite C in LL || change(code en) with (code s) in LL;try rewrite C in LL;rewrite alloc_lookup_fields in LL;destruct(_ && _)%bool in LL;[injection LL as <- LL1 LL2;subst|discriminate LL].
- lazymatch type of More with reached _ ?st _ _=>pose proof(excluded_reach any_store dispatch_reader dispatch_readers_closed (function_body guestFn_alloc) st q t C ltac:(vm_compute;reflexivity) More) as Bad end.
destruct q;try exact Logic.I;discriminate Bad.
-
lazymatch goal with E:evaluate(_,?st)=(Some(panSem.Return ?v),?z) |- _=>pose proof(heap_alloc_return st z (n2w 88) v C eq_refl E) as(ptr & Old & Room & End & Ret & _) end.
subst val.
change(FLOOKUP(globals en)(strlit "heap_ptr")=Some(ValWord ptr)) in Old;rewrite Hp in Old;injection Old as <-.
specialize(Room Hi);change(w2n(n2w 88:word 64)) with 88 in Room;change(w2n heap_limit) with scratchStart in End.
lazymatch type of More with reached _ ?st _ _=>assert(Fields:table_writes_separate table_fields st addr) end.
{ lazymatch goal with |-table_writes_separate _ ?st _=>apply(table_field_writes st hp addr) end;
[exact(child_code _ en _ _ C Edge)|reflexivity| |lia].
intros key sh Known;assert(Ne:key<>strlit "t") by(intro Eq;subst key;discriminate Known).
unfold slot_shape;cbn [set_var locals set_locals];rewrite FLOOKUP_UPDATE;
repeat match goal with |-context[if ?d then _ else _]=>destruct d end;try congruence;exact(Lex key sh Known). }
destruct Fields as(W & B);destruct q;try exact Logic.I;
[intros dst v;exact(W _ _ _ dst v More)|intro dst;exact(B _ _ _ dst More)].
Qed.
End Qz85f.

Module Qz860.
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
Import Qz384 Qz385 Qz1d0 Qz3b6 Qzf5 Qz2ff Qz2f3 Qzf3 Qz2f4 Qz21f Qz6f Qzf6.
Local Opaque evaluate.
Import Qz343 Qzc7 Qz250.
Import Ast.
Import Qz128 Qz137 Qz3de.
Import lemmas.
Import Qz8e.
Import alist.
Import panProps.
Import Qzb1 Qz3ab Qz3b2 Qz9d Qzb2 Qzc.
Import asm.
Import Qz3df Qzc4 Qz9c Qz136 Qzd5.
Import Qz3e0 Qz3e1.
Import Qz163 Qz22 Qz11 Qzf2 Qz76 Qz2c0 Qz3d6 Qza1 Qz32d.
Import Qzb4 Qz96.
Import Qz112 Qz3e4 Qzf0 Qz3e3.
Import Parameters.
Import Qz3e5 Qz3e7 Qz3e6 Qz3e8 Qz3e9.
Import Qz3ea.
Local Opaque guest_table.
Import Qz3eb Qz3ec Qz3ed.
Import Qz3ee.
Local Opaque guest_table.
Import Qz3ef Qz3f0 Qz3aa Qz258.
Import Qz3f1 Qz3f4 Qzcb.
Import Qz3f6 Qz3f5 Qz3f7 Qz3f8 Qz1d1 Qz332 Qz32c Qzaf.
Import Qz3f9 Qz452 Qz455 Qz456.
Import Qz457 Qz458 Qz41f Qz44f.
Import Qz248 Qz459 Qz45e Qz45d Qz428 Qz45c Qz45a Qz15 Qz462 Qz26 Qz45f.
Import Qz306 Qz307 Qz308.
Import Qz463 Qz30f Qz30c Qz309 Qz30a.
Import Qz465 Qz464 Qz5ec Qz348.
Import Qzf Qz1d0 Qz255 Qz1dd Qz256 ProtectedGlobal.
Import string.
Open Scope N_scope.


Import Qz257 Qz309.
Import Parameters.
Import Qz30a Qz30b Qz30c Qz30d Qz30e.
Import Qz30f Qz306 Qz307 Qz308 Qz248.
Import Qz1e3 Qz1a0 Qz9b Qz5ce Qz5ed Qz5da Qz5d8 Qz5cf Qz5cc.
Import alignment.
Import Qz5ef Qz45e Qz45d Qz462 Qz428.
Import Qz79e Qz79a Qz7a0 Qz34e Qz342 Qzb0.
Import panLang.
Import Qz7a6 Qz7a7 Qz466 Qz84d Qz341 Qz1d6.
Import Qz84e.
Import Qz857 Qz79c.
Import SourceSemantics.
Import Qz858 Qz85c Qz859.
Example delegation_key_arguments:forallb(excluded_entry invalid_key_copy nested_prepare)(functions guestAst)=true /\
excludes_site invalid_key_copy nested_prepare deleg_body=true.
Proof. vm_compute;split;reflexivity. Qed.
Lemma delegation_key_args {F}(en s:state 64 F) p args:
code en=guest_table ->reached deleg_body en p s ->calls_here p(strlit "key_to_nibbles")args ->args=trie_key_args.
Proof.
intros C At Here;pose proof(excluded_reach invalid_key_copy nested_prepare (proj1 delegation_key_arguments)
_ _ _ _ C (proj2 delegation_key_arguments) At) as Good.
destruct p;cbn [calls_here] in Here;try contradiction;destruct Here as[-> ->];cbn [invalid_key_copy] in Good.
all:change(negb(match args with [Var Local k;Const n;Var Global g]=>bool_decide(k=strlit "key_hash32")&&bool_decide(n=n2w 32)&&bool_decide(g=nibble_buffer)|_=>false end)=false) in Good;
apply Bool.negb_false_iff in Good;solve_mark_match Good;repeat rewrite Bool.andb_true_iff in Good;destruct Good as((K & N) & G);apply bool_decide_spec in K,N,G;subst;reflexivity.
Qed.
Import Qz26.
Local Opaque guestAst.
Theorem delegation_nibble_writes input ctxt s0 k en site s args b ls rt addr:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->
let start:=set_clock k s0 in reached Qz15.entry_call start deleg_body en ->
reached deleg_body en site s ->calls_here site(strlit "key_to_nibbles")args ->
Qz1d0.entry_call s(strlit "key_to_nibbles")args b ls rt ->scratchStart<=w2n addr ->
table_writes_separate b(set_locals ls(dec_clock s))addr.
Proof.
intros D start Root At Here (vs & A & L & Tick) Floor.
assert(M:mapped start).
{ split.
- change(code s0=guest_table);exact(evaluate_decls_functions _ guestAst s0 D).
- exact(declaration_domain guestAst _ s0 D). }
destruct nibble_global_sources as(Only & Observe & Callees);pose proof(reached_trans _ _ _ _ _ _ Root At)as All.
pose proof(delegation_key_args en s site args (path_code _ _ (proj1 M) _ _ Root) At Here)as ->.
assert(Small:64<=scratchStart) by(change(64<=2952790016);lia).
pose proof(initialized_buffer_range nibble_buffer 64 Small eq_refl _ _ D) as Init.
destruct(reached_buffer_range nibble_buffer 64 Small Only Observe Callees start M (declaration_base _ _ _ D) Init site s All) as(buf & Buf & End).
cbn [trie_key_args extra.OPT_MMAP eval] in A;rewrite Buf in A;destruct(FLOOKUP(locals s)(strlit "key_hash32"))as[v|] in A;[injection A as <-|discriminate A].
assert(Fn:FLOOKUP guest_table(strlit "key_to_nibbles")=Some([(strlit "key",One);(strlit "n",One);(strlit "out",One)],(function_body guestFn_key_to_nibbles,One))) by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(path_code _ _ (proj1 M) _ _ All),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
apply(nibble_reached_writes _ buf(n2w 32)addr);try reflexivity;change(w2n buf+64<=w2n addr);lia.
Qed.
End Qz860.

Module Qz861.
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
Import Qz378 Qz37a.
Local Opaque evaluate.
Import Qz33f Qz37b Qz2c4 Qz312 Qzc7 Qz33e Qz209 Qz1dd Qz15.
Import SourceSemantics.
Import Qz26 Qz1e2.
Import Qz257 Qz37d Qz256 Qz255 Qz489 Qz30f Qz483.
Import Qz782 Qz786 Qz37b Qz377 Qz33f Qz781 Qz479.
Import Qz787 Qz34e Qz341 Qz4af Qz18e Qz2ef.
Import Qz78a.
Import Qz48a Qzc0 Qz78d Qz78f Qz790 Qz785 Qz78e Qz505 Qza2 Qz78b Qz487 Qz136 Qz9c Qz9d Qz791 Qz3ba Qz4f8.
Import Qz12b Qz793 Qz794 Qz795 Qz248 Qz459 Qz8e Qz509.
Import Qz96 Qz789 Qz796.
Import asm.
Import panLang.
Import Qz79a Qz79b Qz799.
Import Parameters.
Import Qz1df.
Import Qz79c Qz79d Qz7a1 Qz1e3.
Import Qz7a2 Qz7a3.
Import Qz7a4 Qz84f Qz850 Qz852 Qz377 Qz7a6 Qz26 Qz45f.
Import SourceSemantics Parameters.
Import Qz853.
Import Qz858.
Import Qz85a Qz85b.
Import Qz85e Qz85f Qz860 Qz85c.
Definition delegation_unproved f:=existsb(fun g=>bool_decide(f=g))(List.map strlit
["htab_set";"recover_authority";"set_code";"increment_nonce";"decode_account_from_leaf";"keccak256"]).


Lemma delegation_cases f:delegation_data f=true ->
f=strlit "htab_new" \/f=strlit "key_to_nibbles" \/delegation_unproved f=true.
Proof.
unfold delegation_data;rewrite existsb_exists;intros(g & In & Eq);apply bool_decide_spec in Eq;subst.
destruct In as[<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]]];first[left;reflexivity|right;left;reflexivity|right;right;reflexivity].
Qed.
Theorem initialized_delegation_words input ctxt s0 k en ev rec msg:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 -> let start:=set_clock k s0 in
reached Qz15.entry_call start depth_prepare en ->singleton_root en ev rec ->
w2n rec+104<=w2n ev ->handler_frame_cells ev ->scratchStart<=w2n rec ->
w2n msg+176<=scratchStart ->gas_cell en ev 112=panSem.Word msg ->
(forall entry, reached depth_prepare en deleg_body entry ->forall site s f args b ls rt,
reached deleg_body entry site s ->calls_here site f args ->delegation_unproved f=true ->
Qz1d0.entry_call s f args b ls rt -> forall addr,addr=(ev+n2w 112)%w \/addr=(rec+n2w 16)%w ->
table_writes_separate b(set_locals ls(dec_clock s))addr) ->
(forall site s args b ls rt,reached depth_prepare en site s ->calls_here site(strlit "set_delegation")args ->
Qz1d0.entry_call s(strlit "set_delegation")args b ls rt ->
table_writes_separate b(set_locals ls(dec_clock s))(ev+n2w 112)%w /\
(singleton_root s ev rec ->table_writes_separate b(set_locals ls(dec_clock s))(rec+n2w 16)%w)).
Proof.
intros D start Depth Root Gap Cells Floor Ext Value Delegate.
intros site s args b ls rt At Here Enter.
assert(M:mapped start) by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_code _ _ (proj1 M) _ _ Depth) as C.
pose proof(path_code _ _ C _ _ At) as Cs.
assert(Fn:FLOOKUP guest_table(strlit "set_delegation")=Some([],(deleg_body,One))) by(vm_compute;reflexivity).
pose proof Enter as(vs & Args & L & Tick);pose proof(mapped_body _ _ _ _ _ _ _ _ _ Cs Fn L) as ->.
set(entry:=set_locals ls(dec_clock s)) in *.
assert(Body:reached depth_prepare en deleg_body entry).
{ eapply reached_child;[exact At|];destruct site;cbn[calls_here]in Here;try contradiction;destruct Here as[-> ->];
first[exact(called_run _ _ _ _ _ _ _ Enter)|exact(bound_run _ _ _ _ _ _ _ _ _ Enter)]. }
pose proof(reached_trans _ _ _ _ _ _ Depth Body)as BodyAt.
pose proof(proj2(reached_keeps_key _ _ (proj1 active_writer_table) _ en _ _ C depth_keeps_active At))as G.
assert(W:forall addr, addr=(ev+n2w 112)%w \/addr=(rec+n2w 16)%w ->table_writes_separate deleg_body entry addr).
{ intros addr Choice;assert(FloorA:scratchStart<=w2n addr).
{ destruct Choice as[Eq|Eq];rewrite Eq;rewrite frame_slot_offset by(pose proof(proj1 Cells);lia);lia. }
apply(delegation_data_footprint input ctxt s0 k entry ev addr D BodyAt (eq_trans G (proj1 Root)) FloorA).
- intros i In Bad;apply(f_equal w2n)in Bad;destruct Choice as[Eq|Eq];rewrite Eq in Bad;
destruct In as[<-|[<-|[<-|[<-|[]]]]];rewrite !frame_slot_offset in Bad by(pose proof(proj1 Cells);lia);lia.
- intros p u f xs q loc sh Visit Call Class H;pose proof(reached_trans _ _ _ _ _ _ BodyAt Visit)as All.
destruct(delegation_cases f Class)as[Eq|[Eq|Other]];[subst f|subst f|exact(Delegate _ Body _ _ _ _ _ _ _ Visit Call Other H addr Choice)].
+ exact(heap_table_constructor_writes start u p xs q loc sh addr M (declaration_base _ _ _ D) All Call H FloorA).
+ exact(delegation_nibble_writes input ctxt s0 k entry p u xs q loc sh addr D BodyAt Visit Call H FloorA). }
split;[apply W;left;reflexivity|intro _Root;apply W;right;reflexivity].
Qed.
End Qz861.

Module Qz862.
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
Import Qz384 Qz385 Qz1d0 Qz3b6 Qzf5 Qz2ff Qz2f3 Qzf3 Qz2f4 Qz21f Qz6f Qzf6.
Local Opaque evaluate.
Import Qz343 Qzc7 Qz250.
Import Ast.
Import Qz128 Qz137 Qz3de.
Import lemmas.
Import Qz8e.
Import alist.
Import panProps.
Import Qzb1 Qz3ab Qz3b2 Qz9d Qzb2 Qzc.
Import asm.
Import Qz3df Qzc4 Qz9c Qz136 Qzd5.
Import Qz3e0 Qz3e1.
Import Qz163 Qz22 Qz11 Qzf2 Qz76 Qz2c0 Qz3d6 Qza1 Qz32d.
Import Qzb4 Qz96.
Import Qz112 Qz3e4 Qzf0 Qz3e3.
Import Parameters.
Import Qz3e5 Qz3e7 Qz3e6 Qz3e8 Qz3e9.
Import Qz3ea.
Local Opaque guest_table.
Import Qz3eb Qz3ec Qz3ed.
Import Qz3ee.
Local Opaque guest_table.
Import Qz3ef Qz3f0 Qz3aa Qz258.
Import Qz3f1 Qz3f4 Qzcb.
Import Qz3f6 Qz3f5 Qz3f7 Qz3f8 Qz1d1 Qz332 Qz32c Qzaf.
Import Qz3f9 Qz452 Qz455 Qz456.
Import Qz457 Qz458 Qz41f Qz44f.
Import Qz248 Qz459 Qz45e Qz45d Qz428 Qz45c Qz45a Qz15 Qz462 Qz26 Qz45f.
Import Qz306 Qz307 Qz308.
Import Qz463 Qz30f Qz30c Qz309 Qz30a.
Import Qz465 Qz464 Qz5ec Qz348.
Import Qzf Qz1d0 Qz255 Qz1dd Qz256 ProtectedGlobal.
Import string.
Open Scope N_scope.


Import Qz257 Qz309.
Import Parameters.
Import Qz30a Qz30b Qz30c Qz30d Qz30e.
Import Qz30f Qz306 Qz307 Qz308 Qz248.
Import Qz1e3 Qz1a0 Qz9b Qz5ce Qz5ed Qz5da Qz5d8 Qz5cf Qz5cc.
Import alignment.
Import Qz5ef Qz45e Qz45d Qz462 Qz428.
Import Qz79e Qz79a Qz7a0 Qz34e Qz342 Qzb0.
Import panLang.
Import Qz5ef Qz85d Qz341.
Definition account_hash_args:list(exp 64):=[Var Local(strlit "addr");Const(n2w 20);Var Local(strlit "h")].
Definition account_hash:=Call(Some(None,None))(strlit "keccak256")account_hash_args.
Definition hash_site(p:prog 64):=match p with Call(Some(None,None)) f [Var Local a;Const n;Var Local h]=>
bool_decide(f=strlit "keccak256")&&bool_decide(a=strlit "addr")&&bool_decide(n=n2w 20)&&bool_decide(h=strlit "h")|_=>false end.
Definition hash_tail:=match function_body guestFn_ws_account_leaf with DecCall _ _ _ _ (DecCall _ _ _ _ (Seq _ b))=>b|_=>Skip end.
Definition hash_seq:=Seq account_hash hash_tail.
Definition hash_bind:=DecCall(strlit "h")One(strlit "alloc")[Const(n2w 32)]hash_seq.
Definition hash_seq_mark(p:prog 64):=match p with Seq a _=>hash_site a|_=>false end.
Definition hash_bind_mark(p:prog 64):=match p with DecCall _ _ _ _ b=>hash_seq_mark b|_=>false end.
Example hash_sources:sole_parent hash_site hash_seq /\sole_parent hash_seq_mark hash_bind.
Proof. vm_compute;repeat split;reflexivity. Qed.
Example hash_alloc_sources:forallb(excluded_entry hash_bind_mark writer_family)(functions guestAst)=true /\
forallb(excluded_entry hash_bind_mark init_only)(functions guestAst)=true.
Proof. vm_compute;split;reflexivity. Qed.
Definition other_dispatch_hash(p:prog 64):=match p with Call _ f _|DecCall _ _ f _ _=>
bool_decide(f=strlit "keccak256")&&negb(hash_site p)|_=>false end.
Example only_dispatch_hash:forallb(excluded_entry other_dispatch_hash dispatch_member)(functions guestAst)=true /\
excludes_site other_dispatch_hash dispatch_member dispatch_body=true.
Proof. vm_compute;split;reflexivity. Qed.
Lemma dispatch_hash_site {F}(en s:state 64 F)p args:code en=guest_table ->reached dispatch_body en p s ->
calls_here p(strlit "keccak256")args -> hash_site p=true.
Proof.
intros C At Here;pose proof(excluded_reach _ _ (proj1 only_dispatch_hash) _ _ _ _ C (proj2 only_dispatch_hash) At) as Good.
destruct p;cbn[calls_here] in Here;try contradiction;destruct Here as[-> _];lazymatch type of Good with other_dispatch_hash ?p=false=>change(negb(hash_site p)=false) in Good end;
exact(proj1(Bool.negb_false_iff _) Good).
Qed.
Local Opaque hash_tail.
Lemma account_hash_destination {F}(start s:state 64 F):mapped start ->base_addr start=n2w sourceBase ->
reached Qz15.entry_call start account_hash s ->exists dst,has_word s(strlit "h")dst /\w2n dst+32<=scratchStart.
Proof.
intros M Base At;pose proof(proj1 M) as C.
destruct(recover_sole_parent _ _ _ _ _ (proj1 hash_sources) C At eq_refl)as(mid & Visit & Edge).
change(child_run (Seq account_hash hash_tail) mid account_hash s) in Edge;inversion Edge;subst.
destruct(recover_sole_parent _ _ _ _ _ (proj2 hash_sources) C Visit eq_refl)as(en & Alloc & Step).
pose proof(source_selected_heap hash_bind_mark (proj1 hash_alloc_sources) (proj2 hash_alloc_sources)
eq_refl eq_refl eq_refl start en hash_bind M Base eq_refl Alloc) as(hp & Pointer & Lo & Hi & Align).
unfold hash_bind in Step;inversion Step;subst;
match goal with E:Qz1d0.entry_call _ _ _ _ _ _ |- _=>destruct E as(vs & A & L & _);injection A as <- end.
all:unfold lookup_code in L;rewrite(path_code _ _ C _ _ Alloc),alloc_lookup_fields in L;destruct(_ && _)%bool in L;try discriminate L.
injection L as BodyEq LocEq ShEq;subst.
match goal with H:evaluate(_,?st)=(Some(panSem.Return ?v),?z) |- _=>
destruct(heap_alloc_return st z (n2w 32) v (path_code _ _ C _ _ Alloc) eq_refl H) as(dst & Old & Space & End & -> & _) end.
change(FLOOKUP(globals en)(strlit "heap_ptr")=Some(ValWord dst)) in Old;rewrite Pointer in Old;injection Old as <-.
exists hp;split;[unfold has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity|].
specialize(Space Hi);change(w2n(n2w 32:word 64)) with 32 in Space;change(w2n heap_limit) with scratchStart in End;lia.
Qed.
Example early_hash_exclusion:forallb(excluded_entry hash_site early_calls)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma skip_before_hash {F} a b (s dest:state 64 F) p:
code s=guest_table ->excludes_site hash_site early_calls a=true ->hash_site p=true ->
reached(Seq a b)s p dest ->exists u,evaluate(a,s)=(None,u) /\reached b u p dest.
Proof.
intros C Early Mark Visit;destruct(reach_first _ _ _ _ Visit) as [(<- & <-)|(q & t & Edge & Tail)];[discriminate|].
inversion Edge;subst.
- pose proof(excluded_reach _ _ early_hash_exclusion _ _ _ _ C Early Tail);congruence.
- eauto.
Qed.
Theorem source_account_hash_workspace {F} (s u:state 64 F) p:mapped s ->base_addr s=n2w sourceBase ->
hash_site p=true ->reached Qz15.entry_call s p u ->
keccak_scratch_layout u sponge_state_address sponge_pad_address sponge_frontier.
Proof.
intros M Base Mark Path;destruct(reach_first _ _ _ _ Path) as [(<- & <-)|(q & t & Edge & Tail)];[discriminate|].
inversion Edge;subst.
match goal with E:Qz1d0.entry_call _ _ _ _ _ _ |- _=>destruct E as (vs & Args & L & _);
unfold lookup_code in L;rewrite(proj1 M),entry_declaration in L;destruct(_ && _)%bool in L;[injection L as <- _ _|discriminate] end.
lazymatch type of Tail with reached _ ?x _ _=>change(reached(function_body guestFn_main)x p u) in Tail end.
rewrite main_scratch_prefix in Tail.
lazymatch type of Tail with reached _ ?x _ _=>set(entry:=x) in Tail end.
assert(C:code entry=guest_table) by exact(proj1 M).
destruct(skip_before_hash first_initializer _ entry u p C eq_refl Mark Tail) as (a & Mem & T1).
pose proof(evaluate_code_invariant _ _ _ _ Mem) as Ca;rewrite C in Ca.
destruct(skip_before_hash sha_start _ a u p Ca eq_refl Mark T1) as (b & Sha & T2).
pose proof(evaluate_code_invariant _ _ _ _ Sha) as Cb;rewrite Ca in Cb.
destruct(skip_before_hash sponge_start _ b u p Cb eq_refl Mark T2) as (c & Sponge & T3).
exact(fixed_runtime_scratch_layout entry a b c M Base Mem Sha Sponge p u T3).
Qed.

Import Qz648 Qz647 Qz422 Qz424 Qz3c6.
End Qz862.

Module Qz863.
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
Import Qz384 Qz385 Qz1d0 Qz3b6 Qzf5 Qz2ff Qz2f3 Qzf3 Qz2f4 Qz21f Qz6f Qzf6.
Local Opaque evaluate.
Import Qz343 Qzc7 Qz250.
Import Ast.
Import Qz128 Qz137 Qz3de.
Import lemmas.
Import Qz8e.
Import alist.
Import panProps.
Import Qzb1 Qz3ab Qz3b2 Qz9d Qzb2 Qzc.
Import asm.
Import Qz3df Qzc4 Qz9c Qz136 Qzd5.
Import Qz3e0 Qz3e1.
Import Qz163 Qz22 Qz11 Qzf2 Qz76 Qz2c0 Qz3d6 Qza1 Qz32d.
Import Qzb4 Qz96.
Import Qz112 Qz3e4 Qzf0 Qz3e3.
Import Parameters.
Import Qz3e5 Qz3e7 Qz3e6 Qz3e8 Qz3e9.
Import Qz3ea.
Local Opaque guest_table.
Import Qz3eb Qz3ec Qz3ed.
Import Qz3ee.
Local Opaque guest_table.
Import Qz3ef Qz3f0 Qz3aa Qz258.
Import Qz3f1 Qz3f4 Qzcb.
Import Qz3f6 Qz3f5 Qz3f7 Qz3f8 Qz1d1 Qz332 Qz32c Qzaf.
Import Qz3f9 Qz452 Qz455 Qz456.
Import Qz457 Qz458 Qz41f Qz44f.
Import Qz248 Qz459 Qz45e Qz45d Qz428 Qz45c Qz45a Qz15 Qz462 Qz26 Qz45f.
Import Qz306 Qz307 Qz308.
Import Qz463 Qz30f Qz30c Qz309 Qz30a.
Import Qz465 Qz464 Qz5ec Qz348.
Import Qzf Qz1d0 Qz255 Qz1dd Qz256 ProtectedGlobal.
Import string.
Open Scope N_scope.


Import Qz257 Qz309.
Import Parameters.
Import Qz30a Qz30b Qz30c Qz30d Qz30e.
Import Qz30f Qz306 Qz307 Qz308 Qz248.
Import Qz1e3 Qz1a0 Qz9b Qz5ce Qz5ed Qz5da Qz5d8 Qz5cf Qz5cc.
Import alignment.
Import Qz5ef Qz45e Qz45d Qz462 Qz428.
Import Qz79e Qz79a Qz7a0 Qz34e Qz342 Qzb0.
Import panLang.
Import Qz5ef Qz85d Qz341.
Import Qz862 Qz648 Qz647 Qz422 Qz424 Qz3c6 Qz11 Qz4a1 Qz49e Qz49f Qz483.
Import list.
Import extra.
Example hash_avoids_evm_error:evm_safe_callee 6(strlit "keccak256")=true.
Proof. vm_compute;reflexivity. Qed.
Theorem dispatch_hash_invocation_frame {F}(start en s t:state 64 F)p args b ls rt r:
mapped start ->base_addr start=n2w sourceBase ->reached Qz15.entry_call start dispatch_body en ->
reached dispatch_body en p s ->calls_here p(strlit "keccak256")args ->Qz1d0.entry_call s(strlit "keccak256")args b ls rt ->
evaluate(b,set_locals ls(dec_clock s))=(r,t) ->finish_or_error r ->
forall frame,(forall a,cells frame a ->scratchStart<=w2n a) ->holds frame(memory s) ->holds frame(memory t).
Proof.
intros M Base Root At Here Enter Run Flow frame High Own.
pose proof(reached_trans _ _ _ _ _ _ Root At)as All.
pose proof(path_code _ _ (proj1 M) _ _ All)as C.
pose proof(dispatch_hash_site en s p args (path_code _ _ (proj1 M) _ _ Root) At Here)as Mark.
pose proof(marked_left_source _ _ _ _ _ _ (proj1 hash_sources) eq_refl (proj1 M) All Mark)as ->.
destruct Here as(_ & <-);destruct Enter as(vs & A & L & Tick);rewrite C in L.
destruct r as[[| | | |v|tag ex|evt]|];try contradiction.
2:{ change(tag=strlit "EvmErr") in Flow;subst tag;exfalso;exact(evm_safe_callee_sound 6 _ hash_avoids_evm_error _ _ _ _ L (set_locals ls(dec_clock s)) t ex C Run). }
destruct(account_hash_destination start s M Base All)as(out & Out & Fit).
destruct(source_account_hash_workspace start s account_hash M Base eq_refl All)as(St & Pad & As & Ap & Sroom & Proom).
assert(Top:w2n sponge_frontier<=scratchStart) by(change(2701132496<=2952790016);lia).
assert(Limit:scratchStart<dimword 64) by(change(2952790016<18446744073709551616);lia).
change(extra.OPT_MMAP(eval s)account_hash_args=Some vs)in A;cbn[account_hash_args extra.OPT_MMAP eval]in A;
rewrite Out in A;destruct(FLOOKUP(locals s)(strlit "addr"))as[x|]in A;[injection A as <-|discriminate A].
assert(Fn:FLOOKUP guest_table(strlit "keccak256")=Some([(strlit "p",One);(strlit "n",One);(strlit "out",One)],(hash_body,One))) by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Run with evaluate(_,?entry)=_=>refine(word_keccak256_preserves_frame entry t sponge_state_address sponge_pad_address out 20 v C St Pad _ _ ltac:(change(20<18446744073709551616);lia) As Ap ltac:(lia) ltac:(lia) ltac:(lia) Run frame _ Own)end.
all:try exact Own;try reflexivity.
all:unfold hash_permissions,disjoint_cells,overlaps_bytes;repeat split;intros a Cell Over;specialize(High _ Cell);lia.
Qed.
End Qz863.

Module Qz864.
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
Import Qz378 Qz37a.
Local Opaque evaluate.
Import Qz33f Qz37b Qz2c4 Qz312 Qzc7 Qz33e Qz209 Qz1dd Qz15.
Import SourceSemantics.
Import Qz26 Qz1e2.
Import Qz257 Qz37d Qz256 Qz255 Qz489 Qz30f Qz483.
Import Qz782 Qz786 Qz37b Qz377 Qz33f Qz781 Qz479.
Import Qz787 Qz34e Qz341 Qz4af Qz18e Qz2ef.
Import Qz78a.
Import Qz48a Qzc0 Qz78d Qz78f Qz790 Qz785 Qz78e Qz505 Qza2 Qz78b Qz487 Qz136 Qz9c Qz9d Qz791 Qz3ba Qz4f8.
Import Qz12b Qz793 Qz794 Qz795 Qz248 Qz459 Qz8e Qz509.
Import Qz96 Qz789 Qz796.
Import asm.
Import panLang.
Import Qz79a Qz79b Qz799.
Import Parameters.
Import Qz1df.
Import Qz79c Qz79d Qz7a1 Qz1e3.
Import Qz7a2 Qz7a3.
Import Qz7a4 Qz84f Qz850 Qz852 Qz377 Qz7a6 Qz26 Qz45f.
Import SourceSemantics Parameters.
Import Qz853.
Import Qz858.
Import Qz85a Qz85b.
Import Qz863 Qz7a2.
Section Calls.
Variables (semantic spatial:funname->bool) (write_depth:nat).
Fixpoint call_frame_check(n:nat)(f:funname):bool:=
if semantic f then true else if bounded_writers spatial write_depth f then true else
match n with O=>false|S k=>match FLOOKUP guest_table f with
|Some(_,(body,_))=>invariant_check pure_statement(call_frame_check k)body|None=>false end end.
Context {F:Type}(root:prog 64)(start:state 64 F)(addr:word 64)(C:code start=guest_table).
Variable initial:word_lab 64.
Definition tracked_word(s:state 64 F):=memory s addr=initial.
Hypothesis Semantic:forall site f args,semantic f=true ->calls_here site f args ->
preserves_invocation root start tracked_word site f args.
Hypothesis Spatial:forall site s f args b ls rt,reached root start site s ->calls_here site f args ->spatial f=true ->
Qz1d0.entry_call s f args b ls rt ->table_writes_separate b(set_locals ls(dec_clock s))addr.
Local Opaque guest_table guestAst evaluate.
Lemma tracked_word_frame (s t:state 64 F):memory_globals t=memory_globals s ->tracked_word s ->tracked_word t.
Proof. intros Eq;unfold tracked_word;rewrite(f_equal fst Eq:memory t=memory s);auto. Qed.
Theorem checked_call_frame fuel:forall p f args,call_frame_check fuel f=true ->calls_here p f args ->
preserves_invocation root start tracked_word p f args.
Proof.
induction fuel as[|fuel IH];intros p f args Good Here;cbn [call_frame_check] in Good.
all:destruct(semantic f)eqn:Sem.
1,3:exact(Semantic p f args Sem Here).
all:destruct(bounded_writers spatial write_depth f)eqn:W.
2:discriminate Good.
all:intros s b ls rt r t At Prior Enter E Flow;pose proof(path_code _ _ C _ _ At)as Cs.
1,2:pose proof(bounded_writers_sound spatial root start addr C Spatial write_depth p s f args b ls rt At Here W Enter)as Foot;
unfold tracked_word in *;rewrite(run_memory_cell _ (set_locals ls(dec_clock s))addr Cs Foot (_,_) (reached_root _ _)
(Qz256.checked_callee _ _ _ _ _ _ Cs Enter) r t E);exact Prior.
destruct(FLOOKUP guest_table f)as[[ps [body sh]]|]eqn:Fn in Good;[|discriminate Good].
pose proof Enter as(vs & A & L & Tick);pose proof(mapped_body _ _ _ _ _ _ _ _ _ Cs Fn L)as ->.
assert(Inside:reached root start body(set_locals ls(dec_clock s))).
{ eapply reached_child;[exact At|];destruct p;cbn[calls_here]in Here;try contradiction;destruct Here as[-> ->];
first[exact(called_run _ _ _ _ _ _ _ Enter)|exact(bound_run _ _ _ _ _ _ _ _ _ Enter)]. }
assert(Body:preserves_phrase root start tracked_word body).
{ refine(invariant_check_sound root start tracked_word tracked_word_frame pure_statement (call_frame_check fuel) _ IH body Good).
intros q Pure u o z Site In Run _;apply(tracked_word_frame u z);[|exact In].
exact(arithmetic_read_only_sound _ (@no_reads_sound F) q Pure u z o (path_code _ _ C _ _ Site) Run). }
apply(Body _ _ _ Inside Prior E).
destruct r as[[| | | |v|tag ex|event]|];exact Flow || contradiction.
Qed.
End Calls.
End Qz864.

Module Qz865.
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
Import Qz378 Qz37a.
Local Opaque evaluate.
Import Qz33f Qz37b Qz2c4 Qz312 Qzc7 Qz33e Qz209 Qz1dd Qz15.
Import SourceSemantics.
Import Qz26 Qz1e2.
Import Qz257 Qz37d Qz256 Qz255 Qz489 Qz30f Qz483.
Import Qz782 Qz786 Qz37b Qz377 Qz33f Qz781 Qz479.
Import Qz787 Qz34e Qz341 Qz4af Qz18e Qz2ef.
Import Qz78a.
Import Qz48a Qzc0 Qz78d Qz78f Qz790 Qz785 Qz78e Qz505 Qza2 Qz78b Qz487 Qz136 Qz9c Qz9d Qz791 Qz3ba Qz4f8.
Import Qz12b Qz793 Qz794 Qz795 Qz248 Qz459 Qz8e Qz509.
Import Qz96 Qz789 Qz796.
Import asm.
Import panLang.
Import Qz79a Qz79b Qz799.
Import Parameters.
Import Qz1df.
Import Qz79c Qz79d Qz7a1 Qz1e3.
Import Qz7a2 Qz7a3.
Import Qz7a4 Qz84f Qz850 Qz852 Qz377 Qz7a6 Qz26 Qz45f.
Import SourceSemantics Parameters.
Import Qz853.
Import Qz858.
Import Qz85a Qz85b.
Import Qz85e Qz85f Qz860 Qz85c.
Import Qz864 Qz863 Qz3c6.
Definition hash_frame_callee f:=bool_decide(f=strlit "keccak256").
Definition semantic_query f:=hash_frame_callee f ||bool_decide(f=strlit "decode_account_from_leaf").
End Qz865.

Module Qz866.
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
Import Qz378 Qz37a.
Local Opaque evaluate.
Import Qz33f Qz37b Qz2c4 Qz312 Qzc7 Qz33e Qz209 Qz1dd Qz15.
Import SourceSemantics.
Import Qz26 Qz1e2.
Import Qz257 Qz37d Qz256 Qz255 Qz489 Qz30f Qz483.
Import Qz782 Qz786 Qz37b Qz377 Qz33f Qz781 Qz479.
Import Qz787 Qz34e Qz341 Qz4af Qz18e Qz2ef.
Import Qz78a.
Import Qz48a Qzc0 Qz78d Qz78f Qz790 Qz785 Qz78e Qz505 Qza2 Qz78b Qz487 Qz136 Qz9c Qz9d Qz791 Qz3ba Qz4f8.
Import Qz12b Qz793 Qz794 Qz795 Qz248 Qz459 Qz8e Qz509.
Import Qz96 Qz789 Qz796.
Import asm.
Import panLang.
Import Qz79a Qz79b Qz799.
Import Parameters.
Import Qz1df.
Import Qz79c Qz79d Qz7a1 Qz1e3.
Import Qz7a2 Qz7a3.
Import Qz7a4 Qz84f Qz850 Qz852 Qz377 Qz7a6 Qz26 Qz45f.
Import SourceSemantics Parameters.
Import Qz853.
Import Qz858.
Import Qz85a Qz85b.
Import Qz85e Qz85f Qz860 Qz85c.
Import Qz864 Qz863 Qz3c6.
Import Qz865.
Definition semantic_dispatch_leaf(p:prog 64):=
pure_statement p ||dispatch_copy_mark p || match p with Store a e=>dispatch_direct a e|_=>false end.
Definition query_name f:=existsb(fun g=>bool_decide(f=g))account_queries.
Definition semantic_dispatch_callee f:= dispatch_reader f ||fee_entry f ||bool_decide(f=strlit "compute_jumpdests") ||query_name f.
Example semantic_dispatch_check:invariant_check semantic_dispatch_leaf semantic_dispatch_callee dispatch_body=true.
Proof. vm_compute;reflexivity. Qed.
Lemma below_dispatch_offsets ev addr:
handler_frame_cells ev ->w2n addr<w2n ev ->
forall i,i<=192 ->i<>88 ->addr<>(ev+n2w i)%w.
Proof.
intros Cells Below i Small _ Eq;apply(f_equal w2n)in Eq.
rewrite frame_slot_offset in Eq by(pose proof(proj1 Cells);lia);lia.
Qed.
Lemma direct_separated_dispatch_cell {F}(en s t:state 64 F) ev msg addr a e r:
mapped en ->FLOOKUP(globals en)(strlit "ev")=Some(ValWord ev) ->handler_frame_cells ev ->
gas_cell en ev 112=panSem.Word msg ->w2n msg+176<=scratchStart ->scratchStart<=w2n addr ->
(forall i,i<=192 ->i<>88 ->addr<>(ev+n2w i)%w) ->
reached dispatch_body en(Store a e)s ->dispatch_direct a e=true ->evaluate(Store a e,s)=(r,t) ->
memory t addr=memory s addr.
Proof.
intros M Ev Cells V Extent Floor Away At Q E;pose proof(proj1 M) as C.
assert(Sep:forall dst v,eval s a=Some(ValWord dst) ->eval s e=Some v ->misses_words addr dst(flatten v)).
{ intros dst v Dest Val;unfold dispatch_direct in Q;apply Bool.orb_true_iff in Q as[Message|Frame].
+ apply(dispatch_message_store_separate en s ev msg addr a e dst v C Ev);try assumption.
rewrite(proj2 M);apply(proj2 Cells);try lia;reflexivity.
+ destruct(scoped_stores_scalar dispatch_frame_write dispatch_member dispatch_frame_nested dispatch_body FEMPTY dispatch_frame_shapes
en s a e C ltac:(intros k sh Bad;discriminate Bad) At Frame v Val) as(w & ->).
destruct(dispatch_frame_offset a e Frame) as(i & Inside & ->).
pose proof(proj2(reached_keeps_key _ _ (proj1 active_writer_table) _ en _ _ C dispatch_keeps_ev At))as G.
change(eval s(gas_addr(strlit "ev")i)=Some(ValWord dst))in Dest;
rewrite(gas_address_eval s _ ev i (eq_trans G Ev)) in Dest;injection Dest as <-;split;[|exact Logic.I].
assert(B:i<=80)by(destruct Inside as[<-|[<-|[<-|[]]]];lia).
apply Away;lia. }
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s a)as[[[dst]| | ]|]eqn:A in E;try solve[injection E as <- <-;reflexivity].
destruct(eval s e)as[v|]eqn:Val in E;[|injection E as <- <-;reflexivity].
destruct(mem_stores _ _ _ _)as[m|]eqn:Put in E;injection E as <- <-;[|reflexivity].
exact(misses_words_sound _ _ _ _ _ _ (Sep dst v A Val) Put).
Qed.


Theorem separated_dispatch_from_account_frames input ctxt s0 k en ev msg addr r t:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz15.entry_call start dispatch_body en ->FLOOKUP(globals en)(strlit "ev")=Some(ValWord ev) ->
handler_frame_cells ev ->gas_cell en ev 112=panSem.Word msg ->w2n msg+176<=scratchStart ->
scratchStart<=w2n addr ->(forall i,i<=192 ->i<>88 ->addr<>(ev+n2w i)%w) ->
(forall p args,calls_here p(strlit "compute_jumpdests")args ->
preserves_invocation dispatch_body en (tracked_word addr(memory en addr))p(strlit "compute_jumpdests")args) ->
(forall p f args,List.In f account_queries ->calls_here p f args ->
preserves_invocation dispatch_body en (tracked_word addr(memory en addr))p f args) ->
evaluate(dispatch_body,en)=(r,t) ->finish_or_error r ->memory t addr=memory en addr.
Proof.
intros D start Root Ev Cells Value Ext Floor Away Bitmap Data Run Flow.
assert(M:mapped start) by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M Root)as Me;pose proof(proj1 Me)as C.
lazymatch type of en with state 64 ?F=>set(P:=@tracked_word F addr(memory en addr))end.
assert(Keep:preserves_phrase dispatch_body en P dispatch_body).
{ refine(invariant_check_sound _ _ P (tracked_word_frame addr(memory en addr)) semantic_dispatch_leaf semantic_dispatch_callee _ _ _ semantic_dispatch_check).
- intros p H s o z Visit Val E Good;unfold semantic_dispatch_leaf in H;repeat rewrite Bool.orb_true_iff in H;destruct H as[[Pure|Copy]|Direct].
+ exact(tracked_word_frame _ _ _ _ (arithmetic_read_only_sound _ (@no_reads_sound _) p Pure s z o (path_code _ _ C _ _ Visit) E) Val).
+ apply dispatch_copy_exact in Copy;subst p.
refine(preserves_plain_call dispatch_body en P (tracked_word_frame addr(memory en addr)) None _ _ eq_refl _ s o z Visit Val E Good).
intros u b ls rt rr v At Prior Enter Body _;pose proof(dispatch_copy_separates_scratch start u b ls rt addr M
(declaration_base _ _ _ D)(reached_trans _ _ _ _ _ _ Root At) Enter Floor)as Foot.
pose proof(path_code _ _ C _ _ At)as Cu;unfold P,tracked_word in *;
rewrite(run_memory_cell b (set_locals ls(dec_clock u))addr Cu Foot (_,_) (reached_root _ _)
(Qz256.checked_callee _ _ _ _ _ _ Cu Enter) rr v Body);exact Prior.
+ destruct p;try discriminate Direct;unfold P,tracked_word in *;
rewrite(direct_separated_dispatch_cell en s z ev msg addr _ _ o Me Ev Cells Value Ext Floor Away Visit Direct E);exact Val.
- intros p f args H Here;unfold semantic_dispatch_callee in H;repeat rewrite Bool.orb_true_iff in H;destruct H as[[[Read|Fee]|Bit]|Query].
+ intros s b ls rt o z At Prior Enter E _;pose proof(path_code _ _ C _ _ At)as Cu.
pose proof(excluded_body any_store dispatch_reader dispatch_readers_closed s f args b ls rt Cu Enter Read)as Safe.
assert(Foot:table_writes_separate b(set_locals ls(dec_clock s))addr).
{ split;intros a e st dst;[intros v Visit|intro Visit];pose proof(excluded_reach any_store dispatch_reader dispatch_readers_closed _ (set_locals ls(dec_clock s)) _ st Cu Safe Visit)as Bad;discriminate Bad. }
unfold P,tracked_word in *;rewrite(run_memory_cell b (set_locals ls(dec_clock s)) addr Cu Foot (_,_) (reached_root _ _)
(Qz256.checked_callee _ _ _ _ _ _ Cu Enter) o z E);exact Prior.
+ intros s b ls rt o z At Prior Enter E _;pose proof(path_code _ _ C _ _ At)as Cu.
pose proof(proj2(reached_keeps_key _ _ (proj1 active_writer_table) _ en _ _ C dispatch_keeps_ev At))as G.
assert(AwayFee:forall i,List.In i [64;72;184;192] ->addr<>(ev+n2w i)%w).
{ intros i [<-|[<-|[<-|[<-|[]]]]];apply Away;lia. }
pose proof(separated_fee_writes s f args b ls rt ev addr Cu(eq_trans G Ev)AwayFee Fee Enter)as Foot.
unfold P,tracked_word in *;rewrite(run_memory_cell b (set_locals ls(dec_clock s)) addr Cu Foot (_,_) (reached_root _ _)
(Qz256.checked_callee _ _ _ _ _ _ Cu Enter) o z E);exact Prior.
+ apply bool_decide_spec in Bit;subst f;exact(Bitmap p args Here).
+ unfold query_name in Query;apply existsb_exists in Query as(g & In & Eq);apply bool_decide_spec in Eq;subst g;
exact(Data p f args In Here). }
apply(Keep _ r _ (reached_root _ _) eq_refl Run);destruct r as[[| | | |v|tag ex|event]|];exact Flow || contradiction.
Qed.
Theorem dispatch_from_account_frames input ctxt s0 k en ev msg addr r t:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz15.entry_call start dispatch_body en ->FLOOKUP(globals en)(strlit "ev")=Some(ValWord ev) ->
handler_frame_cells ev ->gas_cell en ev 112=panSem.Word msg ->w2n msg+176<=scratchStart ->
scratchStart<=w2n addr ->w2n addr<w2n ev ->
(forall p args,calls_here p(strlit "compute_jumpdests")args ->
preserves_invocation dispatch_body en (tracked_word addr(memory en addr))p(strlit "compute_jumpdests")args) ->
(forall p f args,List.In f account_queries ->calls_here p f args ->
preserves_invocation dispatch_body en (tracked_word addr(memory en addr))p f args) ->
evaluate(dispatch_body,en)=(r,t) ->finish_or_error r ->memory t addr=memory en addr.
Proof.
intros D start Root Ev Cells Value Ext Floor Below Bitmap Data Run Flow.
exact(separated_dispatch_from_account_frames input ctxt s0 k en ev msg addr r t
D Root Ev Cells Value Ext Floor(below_dispatch_offsets ev addr Cells Below)Bitmap Data Run Flow).
Qed.
End Qz866.

Module Qz867.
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
Import Qz378 Qz37a.
Local Opaque evaluate.
Import Qz33f Qz37b Qz2c4 Qz312 Qzc7 Qz33e Qz209 Qz1dd Qz15.
Import SourceSemantics.
Import Qz26 Qz1e2.
Import Qz257 Qz37d Qz256 Qz255 Qz489 Qz30f Qz483.
Import Qz782 Qz786 Qz37b Qz377 Qz33f Qz781 Qz479.
Import Qz787 Qz34e Qz341 Qz4af Qz18e Qz2ef.
Import Qz78a.
Import Qz48a Qzc0 Qz78d Qz78f Qz790 Qz785 Qz78e Qz505 Qza2 Qz78b Qz487 Qz136 Qz9c Qz9d Qz791 Qz3ba Qz4f8.
Import Qz12b Qz793 Qz794 Qz795 Qz248 Qz459 Qz8e Qz509.
Import Qz96 Qz789 Qz796.
Import asm.
Import panLang.
Import Qz79a Qz79b Qz799.
Import Parameters.
Import Qz1df.
Import Qz79c Qz79d Qz7a1 Qz1e3.
Import Qz7a2 Qz7a3.
Import Qz7a4 Qz84f Qz850 Qz852 Qz377 Qz7a6 Qz26 Qz45f.
Import SourceSemantics Parameters.
Import Qz853.
Import Qz858.
Import Qz85a Qz85b.
Import Qz85e Qz85f Qz860 Qz85c.
Import Qz864 Qz863 Qz3c6.
Import Qz2ca Qzb0 Qz4a1 Qz49f Qz49e.


Example bitmap_no_error:evm_safe_callee 6(strlit "compute_jumpdests")=true.
Proof. vm_compute;reflexivity. Qed.
End Qz867.

Module Qz868.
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
Import Qz378 Qz37a.
Local Opaque evaluate.
Import Qz33f Qz37b Qz2c4 Qz312 Qzc7 Qz33e Qz209 Qz1dd Qz15.
Import SourceSemantics.
Import Qz26 Qz1e2.
Import Qz257 Qz37d Qz256 Qz255 Qz489 Qz30f Qz483.
Import Qz782 Qz786 Qz37b Qz377 Qz33f Qz781 Qz479.
Import Qz787 Qz34e Qz341 Qz4af Qz18e Qz2ef.
Import Qz789 Qz78a.
Import Qz48a Qzc0 Qz78d Qz78f Qz790 Qz785 Qz78e Qz505 Qza2 Qz78b Qz487 Qz136 Qz9c Qz9d Qz791 Qz3ba Qz4f8.
Import Qz793 Qz792.
Definition depth_tag_actions {F}(en:state 64 F) ev rec:=forall p f args,
depth_helper f=true ->calls_here p f args ->
preserves_invocation depth_prepare en (fun s=>root_credit s ev rec word_root_cap)p f args.


Theorem depth_actions_keep_tag {F}(en t:state 64 F) ev rec rv:mapped en ->singleton_root en ev rec ->
w2n rec+104<=w2n ev ->handler_frame_cells ev ->reservoir_tag_separate en ev rec ->depth_tag_actions en ev rec ->
evaluate(depth_prepare,en)=(Some(panSem.Return rv),t) ->singleton_root t ev rec.
Proof.
intros M Root Gap Cells Reservoir Calls Run.
set(P:=fun s:state 64 F=>root_credit s ev rec word_root_cap).
assert(Plan:preserves_phrase depth_prepare en P depth_prepare).
{ refine(invariant_check_sound depth_prepare en P (fun s t Eq=>root_credit_frame s t ev rec word_root_cap Eq)
direct_prepare preparation_callee _ _ depth_prepare direct_prepare_plan).
- intros p H;unfold direct_prepare in H;apply orb_true_iff in H as[Pure|H];[exact(pure_funding_phrase _ _ _ _ _ _ (proj1 M) Pure)|].
apply prepare_store_exact in H;intros s r z At Fund E Flow;apply single_root_credit;apply single_root_credit in Fund.
pose proof(path_mapped _ _ _ _ M At) as Ms.
destruct H as[H|[H|H]];subst p;pose proof(normal_store_flow _ _ _ _ _ E Flow) as ->.
+ exact(frame_store_keeps_tag 200 _ s z ev rec Ms Fund Gap Cells ltac:(lia) E).
+ exact(frame_store_keeps_tag 192 _ s z ev rec Ms Fund Gap Cells ltac:(lia) E).
+ exact(reservoir_keeps_tag en s z ev rec Ms Fund Cells Reservoir At E).
- intros p f args H Here;apply orb_true_iff in H as[Helper|Reader].
+ exact(Calls p f args Helper Here).
+ apply bool_decide_spec in Reader;subst f;intros s b ls rt r z At Fund (vs & _ & L & _) E Flow.
pose proof(path_code _ _ (proj1 M) _ _ At) as C.
assert(Fn:FLOOKUP guest_table(strlit "frame_state_gas_used")=Some([(strlit "e",One)],(function_body guestFn_frame_state_gas_used,One))) by(vm_compute;reflexivity).
pose proof(mapped_body s _ _ _ _ _ _ _ _ C Fn L) as ->.
set(st:=set_locals ls(dec_clock s)) in *.
exact(root_credit_frame st z ev rec word_root_cap
(arithmetic_read_only_sound _ (@no_reads_sound F) (function_body guestFn_frame_state_gas_used) eq_refl st z r C E) (root_credit_frame s st ev rec word_root_cap eq_refl Fund)). }
apply single_root_credit;exact(Plan en _ t (reached_root _ _) (proj1(single_root_credit en ev rec) Root) Run Logic.I).
Qed.
Lemma normal_prepare_actions {F}(u s:state 64 F) ev rec:mapped u ->singleton_root u ev rec ->
w2n rec+104<=w2n ev ->handler_frame_cells ev ->
(forall en,reached preparation u depth_prepare en ->memory_globals en=memory_globals u ->
reservoir_tag_separate en ev rec /\ depth_tag_actions en ev rec) ->
evaluate(preparation,u)=(None,s) ->singleton_root s ev rec.
Proof.
intros M Root Gap Cells Sites Run;pose proof(proj1 M) as Cu.
destruct(Qzeb.source_work_total statement_steps preparation u) as(j & W).
destruct(normal_preparation_mapped_trace u s j Cu Run W) as[(Eq & _)|(en & z & value & i & Ce & Mu & Call & Work & Mt & Cost & _ & Edge)].
- exact(singleton_root_frame u s ev rec Eq Root).
- destruct(Sites en Edge Mu) as(Reservoir & Calls).
exact(singleton_root_frame z s ev rec Mt (depth_actions_keep_tag en z ev rec value
(path_mapped _ _ _ _ M Edge) (singleton_root_frame u en ev rec Mu Root) Gap Cells Reservoir Calls Call)).
Qed.
End Qz868.

Module Qz869.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzf Qzb0 Qz18e Qz9c Qz99 Qz9a ProtectedGlobal Qz788 Qzb Qzc4 Qz9d Qz2bb Qzd9 Qz355 Qz1e2 Qz1e Qzd Qz136.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Definition record_is_cursor {F}(s:state 64 F):=
FLOOKUP(globals s)(strlit "cur_cont")=FLOOKUP(globals s)(strlit "scratch_ptr").
Lemma installed_record_cursor {F}(s t:state 64 F) rec ret:
has_word s(strlit "rec")rec ->FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord rec) ->
evaluate(install_continuation,s)=(Some(panSem.Return ret),t) ->record_is_cursor t.
Proof.
intros R G E;unfold install_continuation,frame_open_tail in E.
unfold has_word in R.
do 4 (let u:=fresh "u" in destruct(return_after_store _ _ _ _ _ _ E) as(u & Store & Tail);
destruct(store_keeps_bindings _ _ _ _ Store) as(L & Gl);
rewrite <-L in R;rewrite <-Gl in G;clear E Store L Gl;rename Tail into E).
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate,(evaluate_eqn(Assign _ _ _))in E.
cbn[evaluate_body]in E;destruct(eval _ _)as[v|]in E;[|discriminate].
destruct(is_valid_value _ _ _ _)in E;[|discriminate].
lazymatch type of E with evaluate(_,?st)=_=>apply(set_frame_global _ _ _ st _ _ _ R)in E end.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;destruct(eval _ _)in E;[|discriminate].
destruct(_<=?_)in E;[|discriminate];injection E as _ <-.
unfold record_is_cursor;cbn[globals empty_locals set_locals set_var set_kvar set_global set_globals];rewrite !FLOOKUP_UPDATE;cbn;congruence.
Qed.
Definition ordered_record_globals (gs:fmap mlstring(panSem.v 64)):=
exists rec,FLOOKUP gs(strlit "cur_cont")=Some(ValWord rec) /\scratch_order (w2n rec) gs.
Theorem frame_open_record_order {F}(s t:state 64 F) ret:code s=guest_table ->
evaluate(function_body guestFn_frame_open,s)=(Some(panSem.Return ret),t) ->record_is_cursor t /\ ordered_record_globals(globals t).
Proof.
intros C E;destruct(returned_decl _ _ _ _ _ _ _ E)as(pv & z & P & B & ->).
destruct(returned_bind_state _ _ _ _ _ _ _ _ B)as(vs & pc & ls & sh & val & u & last & _ & _ & New & Tail & ->).
assert(Cu:code u=guest_table) by exact(eq_trans(evaluate_code_invariant _ _ _ _ New) C).
destruct(returned_bind_state _ _ _ _ _ _ _ _ Tail)as(args & b & loc & shape & rv & a & final & Args & L & Alloc & Body & ->).
injection Args as <-;unfold lookup_code in L;cbn[set_var set_locals code]in L;rewrite Cu,scratch_lookup_sized in L;
destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate].
assert(Ca:code a=guest_table) by exact(eq_trans(evaluate_code_invariant _ _ _ _ Alloc) Cu).
lazymatch type of Alloc with evaluate(_,?st)=_=>set(alloc_entry:=st)in Alloc end.
destruct(scratch_sized_return (n2w 104) alloc_entry _ _ Cu eq_refl Alloc)as(old & fp & _ & Fp & Below & _ & -> & _ & Gl).
set(rec:=scratch_base(n2w 104)old)in *.
lazymatch type of Body with evaluate(_,?st)=_=>set(entry:=st)in Body end.
assert(R:has_word entry(strlit "rec")rec)by(unfold entry,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(call_then_return _ _ _ entry final _ Body)as(vv & pp & ll & ss & value & cleared & _ & Lookup & Zero & Finish).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ (Ca:code entry=guest_table) memzero_lookup_region Lookup)as ->.
pose proof(memzero_keeps_globals (set_locals ll(dec_clock entry)) cleared _ Ca Zero)as G.
set(mid:=set_locals(locals entry)cleared)in Finish.
assert(Ps:FLOOKUP(globals mid)(strlit "scratch_ptr")=Some(ValWord rec)).
{ change(FLOOKUP(globals cleared)(strlit "scratch_ptr")=Some(ValWord rec));rewrite G;change(FLOOKUP(globals a)(strlit "scratch_ptr")=Some(ValWord rec));rewrite Gl,FLOOKUP_UPDATE;reflexivity. }
assert(Cursor:record_is_cursor final)by exact(installed_record_cursor mid final rec ret R Ps Finish).
assert(Cm:code mid=guest_table)by exact(eq_trans(evaluate_code_invariant _ _ _ _ Zero) Ca).
assert(Kept:forall k,k=strlit "scratch_ptr" \/ k=strlit "frame_mem_ptr" ->
FLOOKUP(globals final)k=FLOOKUP(globals mid)k).
{ intros k [->| ->];refine(globals_check_sound _ _ (routine_keeps_global_sound _ 0) install_continuation _ mid final _ Cm Finish);vm_compute;reflexivity. }
split;[exact Cursor|];exists rec;split;[rewrite Cursor,(Kept _ (or_introl eq_refl));exact Ps|].
change(scratch_order(w2n rec)(globals final));exists fp,rec;rewrite(Kept _ (or_intror eq_refl)),(Kept _ (or_introl eq_refl));split.
- change(FLOOKUP(globals cleared)(strlit "frame_mem_ptr")=Some(ValWord fp));rewrite G;change(FLOOKUP(globals a)(strlit "frame_mem_ptr")=Some(ValWord fp));rewrite Gl,FLOOKUP_UPDATE;exact Fp.
- split;[exact Ps|lia].
Qed.
End Qz869.

Module Qz86a.
Import Base Classical.
Import string.
Import mlstring.
Import panLang.
Import Ast.
Import Qzf Qz1d0 Qz34e Qz3ba Qz2e4 Qz2c4 Qz339 Qz7ad Qz342 Qz310.

Definition child_release_mark p:=
match preceding_pair p with Some child_pair=>true|_=>false end.
Definition child_revert_branch:=match prep_handler with
|Seq (If _ yes _) _=>yes
|_=>Skip
end.
Definition child_revert_if:=match prep_handler with Seq test _=>test|_=>Skip end.
Definition child_branch_mark:=immediate_mark child_release_mark.
Definition child_if_mark:=immediate_mark child_branch_mark.
Definition child_handler_mark:=immediate_mark child_if_mark.
Definition child_catch_mark:=immediate_mark child_handler_mark.
Definition child_error_mark:=immediate_mark child_catch_mark.
Definition child_reservoir_mark:=immediate_mark child_error_mark.
Definition child_arm_mark:=immediate_mark child_reservoir_mark.
Definition child_preparation_mark:=immediate_mark child_arm_mark.

Example checked_child_restore_parents:
sole_parent child_release_mark child_revert_branch /\
sole_parent child_branch_mark child_revert_if /\
sole_parent child_if_mark prep_handler /\
sole_parent child_handler_mark catch_prepare /\
sole_parent child_catch_mark error_binding /\
sole_parent child_error_mark reservoir_binding /\
sole_parent child_reservoir_mark snapshot_arm /\
sole_parent child_arm_mark preparation /\
sole_parent child_preparation_mark after_open_site.
Proof. vm_compute;repeat split;reflexivity. Qed.
End Qz86a.

Module Qz86b.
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
Import Qz50d Qz22 Qzd2.
Local Opaque create_branch collision_guard collision_stores evaluate guest_table.
Lemma assigned_call_clock {F} key f args (s t:state 64 F):
evaluate(Call(Some(Some(Local,key),None))f args,s)=(None,t) ->clock s<>0.
Proof.
intros E Z;rewrite evaluate_eqn in E;cbn [evaluate_body] in E;destruct(extra.OPT_MMAP _ _);[|discriminate];destruct(lookup_code _ _ _) as [[p[ls sh]]|];[rewrite Z in E|];discriminate.
Qed.
Theorem creation_frame_exit {F} (s t:state 64 F) out frame:
code s=guest_table ->has_word s(strlit "out")out ->evaluate(create_branch,s)=(None,t) ->
has_word t(strlit "frame")frame ->
exists entry mid,reached create_branch s (function_body guestFn_process_create_message) entry /\
evaluate(function_body guestFn_process_create_message,entry)=(Some(panSem.Return(ValWord frame)),mid) /\
has_word t(strlit "out")out /\memory t=memory mid.
Proof.
intros C O E Fm;rewrite creation_shape in E;pose proof E as Orig.
destruct(normal_bind _ _ _ _ _ _ _ E) as (vs & b & ls & rt & v & z & u & Args & Look & Body & Tail & ->).
set(after:=set_var (strlit "dep") v(set_locals(locals s)z)) in *.
assert(Entry:Qz1d0.entry_call s(strlit "account_deployable")deploy_arguments b ls rt).
{ exists vs;split;[exact Args|split;[exact Look|intro Z;rewrite evaluate_eqn in Orig;cbn [evaluate_body] in Orig;rewrite Args,Look,Z in Orig;discriminate]]. }
assert(Shapes:shape_of v=One /\shape_of v=rt).
{ rewrite evaluate_eqn in Orig;cbn [evaluate_body] in Orig;rewrite Args,Look in Orig;destruct(clock s=?0);[discriminate|].
rewrite fix_clock_evaluate,Body in Orig;destruct(_ && _)%bool eqn:V;[|discriminate];apply Bool.andb_true_iff in V as (A & B);apply bool_decide_spec in A,B;auto. }
destruct(seq_done _ _ _ _ Tail) as (a & Cond & Call).
assert(Eq:a=after).
{ rewrite evaluate_eqn in Cond;cbn [evaluate_body] in Cond;destruct(eval after collision_guard) as [[[w]| |]|];try discriminate Cond.
destruct(negb(bool_decide(w=n2w 0)));[exfalso;exact(ends_path_sound collision_stores eq_refl _ _ Cond)|].
rewrite evaluate_eqn in Cond;injection Cond;auto. }
subst a;destruct(assignment_call _ _ _ _ _ Call) as (vals & p & binds & sh & ret & m & A & L & Run & ->).
assert(Ca:code after=guest_table) by(exact(eq_trans(evaluate_code_invariant _ _ _ _ Body) C)).
assert(D:FLOOKUP guest_table(strlit "process_create_message")=Some([(strlit "msg",One)],(function_body guestFn_process_create_message,One))) by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ Ca D L) as ->.
unfold has_word,leave_local in Fm;cbn [set_locals locals] in Fm;rewrite FLOOKUP_pan_res_var_thm in Fm;cbn [set_var set_locals locals] in Fm;rewrite FLOOKUP_UPDATE in Fm;injection Fm as ->.
exists(set_locals binds(dec_clock after)),m;split.
- rewrite creation_shape;eapply reached_child;[eapply reached_child;[eapply reached_child;[apply reached_root|eapply continuation_run;[exact Entry|exact Body|exact(proj1 Shapes)|exact(proj2 Shapes)]]|apply seq_right_run;exact Cond]|].
unfold creation_call;eapply(called_run _ _ _ _ _ binds sh);exists vals;split;[exact A|split;[exact L|]].
exact(assigned_call_clock _ _ _ _ _ Call).
- split;[exact Run|split;[|reflexivity]]. apply leave_word;[discriminate|].
unfold after,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact O.
Qed.
End Qz86b.

Module Qz86c.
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
Theorem ordinary_route_marks {F} (s t:state 64 F) rv :
code s=guest_table ->eval s route_guard=Some(ValWord(n2w 0)) ->
evaluate(route_site,s)=(Some(panSem.Return rv),t) ->
exists entry mid out frame,has_word s(strlit "out")out /\reached route_site s process_body entry /\
evaluate(process_body,entry)=(Some(panSem.Return(ValWord frame)),mid) /\
forall scratch saved,gas_cell mid frame 208=panSem.Word scratch ->
gas_cell mid frame 224=panSem.Word saved ->
(forall i j,List.In i[208;224] ->j<=72 ->(frame+n2w i)%w<>(out+n2w j)%w) ->
alignment.aligned 3 scratch ->safe_frame_mark scratch saved ->output_marks t out scratch rv.
Proof.
intros C Guard E;rewrite(proj2 wrapper_route) in E.
set(sel:=If route_guard create_branch process_call).
assert(Route:evaluate(sel,s)=evaluate(process_call,s)) by (unfold sel;rewrite (evaluate_eqn (If _ _ _));cbn [evaluate_body];rewrite Guard;reflexivity).
rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite fix_clock_evaluate in E;fold sel in E;rewrite Route in E.
destruct(evaluate(process_call,s)) as [[r|] u] eqn:Call.
{ injection E as -> ->;exfalso;exact(Qz171.falls_through_sound process_call eq_refl _ _ _ Call). }
destruct(assignment_call _ _ _ _ _ Call) as (vs & p & ls & rt & ret & mid & Args & Look & Exec & ->).
assert(D:FLOOKUP guest_table(strlit "process_message")=Some([(strlit "msg",One)],(process_body,One))) by (vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ C D Look) as ->.
assert(Clock:clock s<>0) by (intro Z;unfold process_call in Call;rewrite evaluate_eqn in Call;cbn [evaluate_body] in Call;rewrite Args,Look,Z in Call;discriminate Call).
set(entry:=set_locals ls(dec_clock s)) in *;set(post:=set_var(strlit "frame")ret(set_locals(locals s)mid)) in *.
destruct(result_pointers post t rv E) as (out & frame & Out & Frame).
assert(Ret:ret=ValWord frame) by (unfold post,has_word in Frame;cbn [set_var set_locals locals] in Frame;rewrite FLOOKUP_UPDATE in Frame;injection Frame as Eq;exact Eq).
subst ret.
assert(Reach:reached route_site s process_body entry).
{ rewrite(proj2 wrapper_route);eapply reached_child;[eapply reached_child;[eapply reached_child;[apply reached_root|apply seq_left_run]|exact(branch_run _ _ _ _ _ Guard)]|].
eapply(called_run _ _ _ _ process_body ls rt);exists vs;auto. }
exists entry,mid,out,frame;split;[exact Out|split;[exact Reach|split;[exact Exec|]]].
intros scratch saved S A Sep Align Safe.
exact(completed_message_marks post t out frame scratch saved rv (eq_trans(evaluate_code_invariant _ _ _ _ Exec) C) Out Frame S A Sep Align Safe E).
Qed.
End Qz86c.

Module Qz86d.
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
Import Qz86c Qz5ed Qz15 Qz9b Qz96.
Import SourceSemantics.
Import HostMemory.
Lemma separate_message_fields (out frame:word 64) :
w2n out+96<=w2n heap_limit ->w2n heap_limit<=w2n frame ->w2n frame+280<=dimword 64 ->
forall i j,List.In i[208;224] ->j<=72 ->(frame+n2w i)%w<>(out+n2w j)%w.
Proof.
intros Out Low End i j I J E;pose proof(w2n_lt heap_limit);apply(f_equal w2n) in E.
cbn [List.In] in I;rewrite !frame_slot_offset in E by lia;lia.
Qed.
End Qz86d.

Module Qz86e.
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
Import Qz50d Qz22 Qzd2.
Local Opaque create_branch collision_guard collision_stores evaluate guest_table.
Import Qz86b Qz86d Qz86c Qz9b.
Definition completed_frame_path {F} (s t:state 64 F) out ret body:=
exists entry mid frame,reached route_site s body entry /\evaluate(body,entry)=(Some(panSem.Return(ValWord frame)),mid) /\
forall scratch saved,w2n heap_limit<=w2n frame ->w2n frame+280<=dimword 64 ->
gas_cell mid frame 208=panSem.Word scratch ->gas_cell mid frame 224=panSem.Word saved ->
alignment.aligned 3 scratch ->safe_frame_mark scratch saved ->output_marks t out scratch ret.
End Qz86e.

Module Qz86f.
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
Import Qz34c Qz1d6 Qz136.
Import Qz34d Qz86e.
Definition frame_open_body:=function_body guestFn_frame_open.
Example process_open_site:prefix_target(child_binding(strlit "frame_open"))[] process_body=
Some(DecCall(strlit "child")One(strlit "frame_open")[Var Local(strlit "msg");Const(n2w 0)]process_child_tail).
Proof. reflexivity. Qed.
Example open_decl:FLOOKUP guest_table(strlit "frame_open")=Some([(strlit "msg",One);(strlit "kind",One)],(frame_open_body,One)).
Proof. vm_compute;reflexivity. Qed.
Example process_decl:FLOOKUP guest_table(strlit "process_message")=Some([(strlit "msg",One)],(process_body,One)).
Proof. vm_compute;reflexivity. Qed.
Definition child_suffix {F} root (start s t:state 64 F) tail ret:=
exists body_start last,reached root start tail body_start /\memory body_start=memory s /\
evaluate(tail,body_start)=(Some(panSem.Return ret),last) /\memory t=memory last.
Definition frame_open_origin {F} root (start mid:state 64 F) frame:=
exists entry opened,reached root start frame_open_body entry /\
evaluate(frame_open_body,entry)=(Some(panSem.Return(ValWord frame)),opened) /\
child_suffix root start opened mid process_child_tail (ValWord frame).
Lemma process_open_origin {F} root (start s t:state 64 F) frame:
code start=guest_table ->reached root start process_body s ->evaluate(process_body,s)=(Some(panSem.Return(ValWord frame)),t) ->
frame_open_origin root start t frame.
Proof.
intros C Site Run;destruct(message_child_origin root start s t _ _ _ _ _ _ _ (eq_trans(reached_code _ _ _ _ Site) C) Site process_open_site open_decl (proj2 child_return_checks) Run)
as (child & entry & mid & b & z & Ret & Visit & Body & At & M & Q & T);injection Ret as <-.
exists entry,mid;split;[exact Visit|split;[exact Body|exists b,z;auto]].
Qed.
Theorem created_open_origin {F} root (start s t:state 64 F) frame:
code start=guest_table ->reached root start creation_body s ->evaluate(creation_body,s)=(Some(panSem.Return(ValWord frame)),t) ->
exists mid,frame_open_origin root start mid frame /\child_suffix root start mid t creation_child_tail (ValWord frame).
Proof.
intros C Site Run;destruct(message_child_origin root start s t _ _ _ _ _ _ _ (eq_trans(reached_code _ _ _ _ Site) C) Site creation_child_site process_decl creation_returns_child Run)
as (child & entry & mid & b & z & Ret & Visit & Body & At & M & Q & T);injection Ret as <-.
exists mid;split;[exact(process_open_origin root start entry mid frame C Visit Body)|exists b,z;auto].
Qed.
End Qz86f.

Module Qz870.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzf Qz1d0 Qz15 Qz3ba Qz869 Qz33f Qz34e Qz310 Qz86a Qz1dd Qz30f Qz342 Qz248 Qz2e4 Qz2c4 Qz1e2 Qz86f.
Definition depth_entry_mark(p:prog 64):=match p with
| Seq Skip (Dec k One _ (Dec l One _ _))=>bool_decide(k=strlit "msg") && bool_decide(l=strlit "te")
| _=>false end.
Definition depth_named(f:funname):=bool_decide(f=strlit "depth0_prepare").
Definition invokes_depth(p:prog 64):=match p with Call _ f _|DecCall _ _ f _ _=>depth_named f|_=>false end.
Example depth_origins:origins_checked depth_entry_mark no_origin depth_named /\
guest_sites invokes_depth Qz15.entry_call=[catch_prepare].
Proof. vm_compute;repeat split;reflexivity. Qed.
Local Opaque evaluate guest_table guestAst.
Lemma snapshot_globals {F}(s t:state 64 F) v:evaluate(snapshot_body,s)=(Some(panSem.Return v),t) ->globals t=globals s.
Proof.
intro E;change(evaluate(panLang.Return(Var Global(strlit "journal_n")),s)=(Some(panSem.Return v),t))in E.
rewrite evaluate_eqn in E;cbn[evaluate_body eval]in E;destruct(FLOOKUP _ _)in E;[|discriminate E].
destruct(_<=?_)in E;[injection E as _ <-;reflexivity|discriminate E].
Qed.
Theorem reached_depth_record_order {F}(start en:state 64 F):code start=guest_table ->
reached Qz15.entry_call start depth_prepare en ->record_is_cursor en /\ ordered_record_globals(globals en).
Proof.
intros C Site;destruct depth_origins as((D & P) & Only).
destruct(reached_incoming _ _ _ D P Qz15.entry_call start en depth_prepare C eq_refl eq_refl Site eq_refl)
as(p & s & Seen & Edge & [Bad|(f & xs & ls & rt & Name & Here & Enter & ->)]);[discriminate Bad|].
assert(Inv:invokes_depth p=true)by(destruct p;cbn[calls_here]in Here;try contradiction;destruct Here as[-> _];exact Name).
pose proof(reached_selected _ _ _ _ _ C Seen Inv)as In;rewrite Only in In;destruct In as[<-|[]].
destruct checked_child_restore_parents as(_ & _ & _ & _ & A & B & D1 & E & G).
destruct(recover_sole_parent _ _ _ _ _ A C Seen eq_refl)as(u5 & P5 & X5).
destruct(recover_sole_parent _ _ _ _ _ B C P5 eq_refl)as(u6 & P6 & X6).
destruct(recover_sole_parent _ _ _ _ _ D1 C P6 eq_refl)as(u7 & P7 & X7).
destruct(recover_sole_parent _ _ _ _ _ E C P7 eq_refl)as(u8 & P8 & X8).
destruct(recover_sole_parent _ _ _ _ _ G C P8 eq_refl)as(u9 & P9 & X9).
destruct preparation_origins as(_ & Prep & Cont).
destruct(recover_sole_parent _ _ _ _ _ Prep C P9 eq_refl)as(u10 & P10 & X10).
destruct(recover_sole_parent _ _ _ _ _ Cont C P10 eq_refl)as(u11 & P11 & X11).
assert(G5:globals s=globals u5)by(unfold error_binding in X5;inversion X5;subst;reflexivity).
assert(G6:globals u5=globals u6)by(unfold reservoir_binding in X6;inversion X6;subst;reflexivity).
assert(G7:globals u6=globals u7).
{ pose proof(path_code _ _ C _ _ P7) as Cu.
assert(Fn:FLOOKUP guest_table(strlit "state_snapshot")=Some([],(snapshot_body,One)))by(vm_compute;reflexivity).
unfold snapshot_arm in X7;inversion X7;subst;
match goal with En:Qz1d0.entry_call _ _ _ _ _ _ |- _=>destruct En as(vs & Args & L & _);
pose proof(mapped_body _ _ _ _ _ _ _ _ _ Cu Fn L)as Eq end.
- discriminate Eq.
- subst;match goal with H:evaluate(_,_)=(Some(panSem.Return _),_)|-_=>exact(snapshot_globals _ _ _ H)end. }
assert(G8:globals u7=globals u8)by(inversion X8;subst;reflexivity).
assert(G9:globals u8=globals u9)by(inversion X9;subst;reflexivity).
assert(G10:globals u9=globals u10).
{ unfold root_open_cont in X10;inversion X10;subst;match goal with H:evaluate(Skip,_)=(None,_)|-_=>
rewrite evaluate_eqn in H;injection H as <-;reflexivity end. }
change(record_is_cursor s /\ ordered_record_globals(globals s));unfold record_is_cursor;rewrite G5,G6,G7,G8,G9,G10.
pose proof(path_code _ _ C _ _ P11)as Cu.
unfold root_open in X11;inversion X11;subst;
match goal with En:Qz1d0.entry_call _ _ _ _ _ _|-_=>destruct En as(vs & Args & L & _);
pose proof(mapped_body _ _ _ _ _ _ _ _ _ Cu open_decl L)as Eq end.
- discriminate Eq.
- subst;match goal with H:evaluate(_,?st)=(Some(panSem.Return ?v),?t)|-_=>exact(frame_open_record_order st t v Cu H)end.
Qed.
End Qz870.

Module Qz871.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzf Qzd Qzb Qz1d0 Qz30f Qz248 Qz795 Qz3ba Qz46c Qz46f.
Open Scope N_scope.
Definition nonlocal_release f (args:list(exp 64)):=
bool_decide(f=strlit "scratch_release") && negb(reads_local_mark args).
Definition depth_unsafe_release(p:prog 64):=match p with
|Call _ f args|DecCall _ _ f args _ =>nonlocal_release f args ||bool_decide(f=strlit "frame_mem_release" \/ f=strlit "mem_init")
|_=>false end.
Example depth_release_check:
forallb(excluded_entry depth_unsafe_release checked_preparation_members)(functions guestAst)=true /\
excludes_site depth_unsafe_release checked_preparation_members depth_prepare=true /\check_live false depth_prepare=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma reached_release_arg {F}(en s:state 64 F) p args:code en=guest_table ->reached depth_prepare en p s ->
calls_here p(strlit "scratch_release")args ->args=[Var Local mark_key].
Proof.
intros C At Here;destruct depth_release_check as(Table & Body & _).
pose proof(excluded_reach _ _ Table _ en _ _ C Body At)as Good.
destruct p;cbn[calls_here]in Here;try contradiction;destruct Here as[-> ->];
change((true && negb(reads_local_mark args)) || false=false)in Good;
destruct args as[|x [|y tail]];try discriminate Good;destruct x;try discriminate Good;
match goal with k:varkind|-_=>destruct k end;try discriminate Good;
unfold reads_local_mark in Good;destruct(bool_decide _)eqn:Eq in Good;try discriminate Good;apply bool_decide_spec in Eq;subst;reflexivity.
Qed.
End Qz871.

Module Qz872.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzf Qzd Qz1d0 Qz30f Qz1dd Qz30a Qz468 Qz466 Qz871 Qz795 Qz3ba Qz259 ProtectedGlobal Qz30d Qz788 Qzb Qz9a Qzc7 Qz2e9 Qz46c Qz46f Qz37c Qz248.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Definition frame_reset_site(p:prog 64):=match p with Call _ f _|DecCall _ _ f _ _ =>
bool_decide(f=strlit "mem_init" \/ f=strlit "frame_mem_alloc" \/ f=strlit "frame_mem_release")|_=>false end.
Example no_frame_reset:forallb(excluded_entry frame_reset_site checked_preparation_members)(functions guestAst)=true /\
excludes_site frame_reset_site checked_preparation_members depth_prepare=true.
Proof. vm_compute;split;reflexivity. Qed.
Definition cursor_keys:=map strlit ["frame_mem_ptr";"scratch_ptr"].
Lemma scratch_order_agrees cap g h:(forall k,List.In k cursor_keys ->FLOOKUP h k=FLOOKUP g k) ->
scratch_order cap g ->scratch_order cap h.
Proof. intros Eq (fp & sp & Fp & Sp & O);exists fp,sp;rewrite !Eq by(cbn[cursor_keys List.map List.In];auto);auto. Qed.
Definition before_depth_marks {F}(en:state 64 F) cap lower:=forall st shape tail,
reached depth_prepare en(DecCall mark_key shape(strlit "scratch_mark")[] tail)st ->
lower<clock st ->scratch_order cap(globals st).
Lemma depth_writer_order {F}(en:state 64 F) cap lower p s q u:code en=guest_table ->
before_depth_marks en cap lower ->reached depth_prepare en p s ->enters_arena_writer p s q u ->
global_post(scratch_order cap)lower q u.
Proof.
intros C Prior Site (f & args & ls & sh & In & Here & Enter & ->) r t Run Ok Low Ord.
pose proof(path_code _ _ C _ _ Site)as Cs;pose proof Enter as(vs & Args & Look & Tick);rewrite Cs in Look.
pose proof Look as Raw;unfold lookup_code in Raw;destruct(FLOOKUP guest_table f)as[[ps[b rt]]|]eqn:D;[|discriminate].
destruct(_ && _)%bool in Raw;[injection Raw as <- _ _|discriminate].
pose proof checked_writer_exits as Ex;apply forallb_forall with(x:=f)in Ex;[|exact In].
unfold all_writer_exits in Ex;rewrite D in Ex;pose proof(writer_exit_sound _ false Ex _ _ _ Run)as Exit.
destruct r as[[| | | |v|tag x|evt]|];try contradiction;try discriminate Exit.
2:{ apply(scratch_order_agrees cap(globals s));[|exact Ord].
pose proof writer_exceptions_checked as All;apply forallb_forall with(x:=f)in All;[|exact In].
unfold exception_fields in All;rewrite D in All;rewrite forallb_forall in All.
intros k K;assert(A:List.In k arena_fields)by(right;exact K).
exact(before_exception_sound 8 k _ (All k A) (set_locals ls(dec_clock s)) t tag x Cs Run). }
assert(No:f<>strlit "mem_init" /\ f<>strlit "frame_mem_alloc" /\ f<>strlit "frame_mem_release").
{ destruct no_frame_reset as(Table & Root);pose proof(excluded_reach _ _ Table _ en _ _ C Root Site)as Clean.
clear - Here Clean. destruct p;cbn[calls_here]in Here;try contradiction;destruct Here as[-> _];cbn[frame_reset_site]in Clean;
assert(Bad:~(f=strlit "mem_init" \/ f=strlit "frame_mem_alloc" \/ f=strlit "frame_mem_release"))by
(intro Yes;apply (proj2(bool_decide_spec _))in Yes;congruence);tauto. }
destruct In as[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]];try solve[exfalso;destruct No as(A & B & D0);first[exact(A eq_refl)|exact(B eq_refl)|exact(D0 eq_refl)]].
1,2:apply(scratch_order_agrees cap(globals s));try exact Ord;
intros k [<-|[<-|[]]];refine (routine_keeps_global_sound _ 6 _ _ vs _ ls sh Look (set_locals ls(dec_clock s)) t _ Cs Run);vm_compute;reflexivity.
- destruct(unary_entry_value _ _ _ _ _ _ _ _ scratch_lookup_sized Look)as(n & _ & N & ->).
destruct(scratch_sized_return n (set_locals ls(dec_clock s)) t v Cs N Run)as(old & low & S & Fp & Above & Room & _ & _ & G).
destruct Ord as(fp & sp & Fg & Sg & O);change(FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord old))in S;change(FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord low))in Fp.
cbn[globals set_locals dec_clock set_clock]in Sg,Fg;rewrite Sg in S;injection S as <-;rewrite Fg in Fp;injection Fp as <-;specialize(Room(proj1 O)).
exists fp,(scratch_base n sp);rewrite G,!FLOOKUP_UPDATE;repeat split;try assumption;try reflexivity;lia.
- destruct(unary_entry_value _ _ _ _ _ _ _ _ Qzc7.release_lookup Look)as(w & -> & W & ->).
pose proof(reached_release_arg en s p args C Site Here)as ->.
destruct(released_checkpoint depth_prepare en s p _ ls sh w C (proj2(proj2 depth_release_check)) Site Here Enter W)
as(st & shape & tail & Mark & Earlier & Frame & Saved).
pose proof(evaluate_clock _ _ _ _ Run)as Time;change(clock t<=clock s-1)in Time.
destruct(Prior st shape tail Mark ltac:(lia))as(fp & sp & Fg & Sg & O);rewrite Sg in Saved;injection Saved as <-.
destruct(release_result _ _ _ s t sp v Look Run)as(G & _).
exists fp,sp;rewrite G,!FLOOKUP_UPDATE;split;[change(FLOOKUP(globals s)frame_ptr_key=Some(ValWord fp));rewrite Frame;exact Fg|auto].
Qed.
End Qz872.

Module Qz873.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz256 Qzf Qz1d0 Qz1dd Qz1e3 Qz30c Qz466 Qz468 Qz872 Qz788 Qz259 Qz3ba Qz248 Qz463 Qz469 Qz30f Qz46c.
Open Scope N_scope.
Definition depth_observer(p:prog 64):=match p with
|DecCall _ _ f _ _|Call _ f _=>existsb(fun g=>bool_decide(f=g))(map strlit ["scratch_mark";"compute_jumpdests";"decode_account_from_leaf"])
|_=>false end.
Example depth_observer_excluded:forallb(excluded_entry depth_observer arena_family)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Example depth_locally_safe:directly_safe depth_prepare.
Proof. intros k [<-|[<-|[<-|[]]]];vm_compute;reflexivity. Qed.
Local Opaque evaluate guest_table guestAst.
Section Within.
Context {F:Type}(en:state 64 F)(cap lower:N).
Hypothesis Code:code en=guest_table.
Hypothesis Prior:before_depth_marks en cap lower.
Lemma depth_post x:reached depth_prepare en(fst x)(snd x) ->directly_safe(fst x) ->global_post(scratch_order cap)lower(fst x)(snd x).
Proof.
induction x as[[p s] IH] using(well_founded_induction eval_lt_wf);cbn[fst snd];intros Site Safe.
refine(global_step_post arena_fields(scratch_order cap) _ lower p s (path_code _ _ Code _ _ Site) Safe _).
- intros g h Eq;apply scratch_order_agrees;intros k In;apply Eq;right;exact In.
- intros q u Edge;destruct(arena_child_class p s q u Edge (path_code _ _ Code _ _ Site) Safe)as[Child|Writer].
+ exact(IH(q,u)(child_decreases _ _ _ _ Edge)(reached_child _ _ _ _ _ _ Site Edge) Child).
+ exact(depth_writer_order en cap lower _ _ _ _ Code Prior Site Writer).
Qed.
Lemma depth_child_post p s q u:reached depth_prepare en p s ->directly_safe p ->child_run p s q u ->global_post(scratch_order cap)lower q u.
Proof.
intros Site Safe Edge;destruct(arena_child_class p s q u Edge(path_code _ _ Code _ _ Site)Safe)as[Child|W].
- exact(depth_post(q,u)(reached_child _ _ _ _ _ _ Site Edge) Child).
- exact(depth_writer_order en cap lower _ _ _ _ Code Prior Site W).
Qed.
Lemma depth_child_order p s q u:reached depth_prepare en p s ->directly_safe p ->
scratch_order cap(globals s) ->child_run p s q u ->lower<=clock u ->scratch_order cap(globals u).
Proof.
intros Site Safe Range Edge Low;destruct Edge;try exact Range.
- exact(depth_child_post _ _ _ _ Site Safe (seq_left_run _ _ _) _ _ H I Low Range).
- exact(depth_child_post _ _ _ _ Site Safe (while_body_run _ _ _ _ H H0 H1) _ _ H2 ltac:(destruct H3 as[->| ->];exact I) Low Range).
- exact(depth_child_post _ _ _ _ Site Safe (called_run _ _ _ _ _ _ _ H) _ _ H0 I Low Range).
- exact(depth_child_post _ _ _ _ Site Safe (bound_run _ _ _ _ _ _ _ _ _ H) _ _ H0 I Low Range).
Qed.
Theorem depth_timed_observer: scratch_order cap(globals en) ->forall p s,reached depth_prepare en p s ->
depth_observer p=true ->lower<=clock s ->scratch_order cap(globals s).
Proof.
intros Init p s Path Mark Low.
assert(Track:(directly_safe p /\(lower<=clock s ->scratch_order cap(globals s))) \/excludes_site depth_observer arena_family p=true).
{ clear Mark Low;induction Path.
- left;split;[exact depth_locally_safe|auto].
- pose proof(path_code _ _ Code _ _ Path)as C.
destruct IHPath as[(Safe & Range)|Closed].
+ destruct(arena_child_class _ _ _ _ H C Safe)as[Child|Writer].
* left;split;[exact Child|intro L;apply(depth_child_order _ _ _ _ Path Safe (Range ltac:(pose proof(child_clock_bound _ _ _ _ H);lia)) H L)].
* right;destruct Writer as(f & args & ls & sh & In & _ & Enter & _).
exact(excluded_body depth_observer arena_family depth_observer_excluded _ _ _ _ _ _ C Enter (arena_writer_allowed f In)).
+ right;exact(exclusion_step depth_observer arena_family depth_observer_excluded _ _ _ _ C H Closed). }
destruct Track as[(_ & V)|X];[exact(V Low)|].
pose proof(excluded_reach _ _ depth_observer_excluded p s p s(path_code _ _ Code _ _ Path) X (reached_root _ _));congruence.
Qed.
End Within.
Theorem depth_reached_order {F}(en s:state 64 F) cap p:code en=guest_table ->scratch_order cap(globals en) ->
reached depth_prepare en p s ->depth_observer p=true ->scratch_order cap(globals s).
Proof.
intros C Init Path Mark;remember(clock en-clock s)as n eqn:N;revert s p Path Mark N.
induction n as[n IH]using(well_founded_induction N.lt_wf_0);intros s p At Seen N.
refine(depth_timed_observer en cap(clock s) C _ Init p s At Seen (N.le_refl _)).
intros st sh tail Visit Earlier;refine(IH(clock en-clock st) _ st _ Visit eq_refl eq_refl).
pose proof(path_clock_bound _ _ _ _ Visit);lia.
Qed.
End Qz873.

Module Qz874.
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
Import Qz384 Qz385 Qz1d0 Qz3b6 Qzf5 Qz2ff Qz2f3 Qzf3 Qz2f4 Qz21f Qz6f Qzf6.
Local Opaque evaluate.
Import Qz343 Qzc7 Qz250.
Import Ast.
Import Qz128 Qz137 Qz3de.
Import lemmas.
Import Qz8e.
Import alist.
Import panProps.
Import Qzb1 Qz3ab Qz3b2 Qz9d Qzb2 Qzc.
Import asm.
Import Qz3df Qzc4 Qz9c Qz136 Qzd5.
Import Qz3e0 Qz3e1.
Import Qz163 Qz22 Qz11 Qzf2 Qz76 Qz2c0 Qz3d6 Qza1 Qz32d.
Import Qzb4 Qz96.
Import Qz112 Qz3e4 Qzf0 Qz3e3.
Import Parameters.
Import Qz3e5 Qz3e7 Qz3e6 Qz3e8 Qz3e9.
Import Qz3ea.
Local Opaque guest_table.
Import Qz3eb Qz3ec Qz3ed.
Import Qz3ee.
Local Opaque guest_table.
Import Qz3ef ProtectedGlobal Qz3f0 Qz3aa Qz258.
Import Qz3f1 Qz3f4 Qzcb.
Import Qz3f6 Qz3f5 Qz3f7 Qz3f8 Qz1d1 Qz332 Qz32c Qzaf.
Import Qz3f9 Qz452 Qz455 Qz456.
Import Qz457 Qz458 Qz41f Qz44f.
Import Qz248 Qz459 Qz45e Qz45d Qz428 Qz45c Qz45a Qz15 Qz462 Qz26 Qz45f.
Import Qz306 Qz307 Qz308.
Import Qz463 Qz30f Qz309 Qz30a.
Import Qz1e3 Qz465 Qz466 Qz468 Qz469 Qz336 Qz317 Qz313 Qz25e Qz2e9 Qz259 Qz257.
Import Qz46a Qz46b Qz46f Qz46c Qz30c Qz464.
Import Qz1dd Qz206 Qz207.
Import Base Classical.
Import words.
Import list.
Import extra.
Import finite_map alist.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzf Qz1d0 Qz255 Qz1dd Qz256 ProtectedGlobal.
Import string.
Open Scope N_scope.


Import Qz257 Qz309.
Import Parameters.
Import Qz30a Qz30b Qz30c Qz30e.
Import Qz466 Qz30f Qz30d Qz467 Qzaf Qz1ee Qz2e9 Qz259.
Import Qz468 Qz463 Qz469.
Import Qz248.
Local Opaque guest_table guestAst evaluate.
Import Qz46b Qz339 Qz337.
Section Post.
Context {F:Type} (root:prog 64) (start:state 64 F).
Variable lower:N.
Hypothesis Code:code start=guest_table.
Hypothesis Base:base_addr start=n2w sourceBase.
Hypothesis Release:releases_from root start lower.
Lemma pre_release_writer_post p s q u:reached root start p s ->enters_arena_writer p s q u ->
global_post arena_globals (lower-1) q u.
Proof.
intros Site (f & args & ls & sh & In & Here & Enter & ->) r t E Ok Low Arena.
pose proof(path_code _ _ Code _ _ Site) as C;destruct Enter as (vs & A & L & Time);pose proof L as Lookup;rewrite C in Lookup.
pose proof Lookup as Raw;unfold lookup_code in Raw;destruct(FLOOKUP guest_table f) as [[ps [body rt]]|] eqn:D;[|discriminate].
destruct(_ && _)%bool in Raw;[injection Raw as <- _ _|discriminate].
pose proof checked_writer_exits as X;apply forallb_forall with(x:=f) in X;[|exact In];unfold all_writer_exits in X;rewrite D in X.
pose proof(writer_exit_sound _ false X _ _ _ E) as Exit.
pose proof(evaluate_clock _ _ _ _ E) as TimeAfter;change(clock t<=clock s-1) in TimeAfter.
refine(primitive_resume_arenas f vs body ls sh (dec_clock s)t r In Lookup C (eq_trans(path_base_address _ _ _ _ Site) Base) Arena
(Release p s f args body ls sh Site Here (ex_intro _ vs(conj A(conj L Time))) ltac:(lia) Arena) E _).
destruct r as [[| | | |v|tag val|ev]|];try contradiction;try discriminate Exit;exact I.
Qed.
Theorem pre_release_arena_post x:reached root start (fst x)(snd x) ->directly_safe(fst x) ->global_post arena_globals (lower-1)(fst x)(snd x).
Proof.
induction x as [[p s] IH] using(well_founded_induction eval_lt_wf);cbn [fst snd].
intros Site Normal;pose proof(path_code _ _ Code _ _ Site) as C.
apply(global_step_post arena_fields arena_globals same_arena_globals (lower-1) p s C Normal).
intros q u Edge;destruct(arena_child_class p s q u Edge C Normal) as [Safe|W].
- exact(IH(q,u)(child_decreases _ _ _ _ Edge)(reached_child _ _ _ _ _ _ Site Edge) Safe).
- exact(pre_release_writer_post _ _ _ _ Site W).
Qed.
End Post.
Section Reach.
Context {F:Type} (root:prog 64) (start:state 64 F) (lower:N).
Hypothesis Code:code start=guest_table.
Hypothesis Base:base_addr start=n2w sourceBase.
Hypothesis Releases:releases_from root start lower.
Let Valid p (s:state 64 F):=directly_safe p /\(lower-1<=clock s ->guest_arenas s).
Let Closed p:=excludes_site heap_observer arena_family p=true.
Lemma pre_release_child_post p s q u:reached root start p s ->directly_safe p ->child_run p s q u ->
global_post arena_globals (lower-1) q u.
Proof.
intros Site Pure Edge;destruct(arena_child_class p s q u Edge (path_code _ _ Code _ _ Site) Pure) as [Safe|Writer].
- exact(pre_release_arena_post root start lower Code Base Releases (q,u) (reached_child _ _ _ _ _ _ Site Edge) Safe).
- exact(pre_release_writer_post root start lower Code Base Releases p s q u Site Writer).
Qed.
Lemma pre_release_child_range p s q u:reached root start p s ->Valid p s ->child_run p s q u ->
(lower-1<=clock u ->guest_arenas u).
Proof.
intros Site (Safe & Range) Edge Low;specialize(Range (N.le_trans _ _ _ Low (child_clock_bound _ _ _ _ Edge))).
destruct Edge;try exact Range.
- exact(pre_release_child_post _ _ _ _ Site Safe (seq_left_run _ _ _) _ _ H I Low Range).
- exact(pre_release_child_post _ _ _ _ Site Safe (while_body_run _ _ _ _ H H0 H1) _ _ H2 ltac:(destruct H3 as [->| ->];exact I) Low Range).
- exact(pre_release_child_post _ _ _ _ Site Safe (called_run _ _ _ _ _ _ _ H) _ _ H0 I Low Range).
- exact(pre_release_child_post _ _ _ _ Site Safe (bound_run _ _ _ _ _ _ _ _ _ H) _ _ H0 I Low Range).
Qed.

End Reach.
Section Observed.
Variable observer:prog 64->bool.
Hypothesis Excluded:forallb(excluded_entry observer arena_family)(functions guestAst)=true.
Context {F:Type}(root:prog 64)(start:state 64 F)(lower:N).
Hypothesis Code:code start=guest_table.
Hypothesis Base:base_addr start=n2w sourceBase.
Hypothesis Releases:releases_from root start lower.
Let Valid p (s:state 64 F):=directly_safe p /\(lower-1<=clock s ->guest_arenas s).
Let Closed p:=excludes_site observer arena_family p=true.
Theorem observed_pre_release_range:guest_arenas start ->directly_safe root ->
forall p s,reached root start p s ->observer p=true ->lower-1<=clock s ->guest_arenas s.
Proof.
intros Init Pure p s Path Mark Low.
assert(Track:Valid p s \/Closed p).
{ clear Mark Low;induction Path.
- left;split;auto.
- pose proof(path_code _ _ Code _ _ Path) as C.
destruct IHPath as [[Safe Range]|Disjoint].
+ destruct(arena_child_class _ _ _ _ H C Safe) as [Child|Writer].
* left;split;[exact Child|exact(pre_release_child_range root start lower Code Base Releases _ _ _ _ Path (conj Safe Range) H)].
* right;destruct Writer as (f & args & ls & sh & W & _ & Enter & _).
exact(excluded_body observer arena_family Excluded _ _ _ _ _ _ C Enter (arena_writer_allowed f W)).
+ right;exact(exclusion_step observer arena_family Excluded _ _ _ _ C H Disjoint). }
destruct Track as [[_ V]|X];[exact(V Low)|].
pose proof(excluded_reach observer arena_family Excluded p s p s (path_code _ _ Code _ _ Path) X (reached_root _ _));congruence.
Qed.
End Observed.








Local Opaque guestAst guest_table evaluate.
End Qz874.

Module Qz875.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qz1e3 Qzf Qz873 Qz872 Qz871 Qz874 Qz46b Qz465 Qz1d0 Qz30f Qz1dd Qz30c Qz15 Qzb Qz1e Qzaf Qz2e9 Qz3ba Qz46f Qz46c Qz795 Qz248 Qz796 Qzed.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Theorem depth_observed_arenas {F}(start en s:state 64 F) p:
mapped start ->base_addr start=n2w sourceBase ->reached Qz15.entry_call start depth_prepare en ->guest_arenas en ->
reached depth_prepare en p s ->depth_observer p=true ->guest_arenas s.
Proof.
intros M B Root Init At Seen;pose proof(path_code _ _ (proj1 M) _ _ Root)as C.
remember(clock en-clock s)as n eqn:N;revert s p At Seen N.
induction n as[n IH]using(well_founded_induction N.lt_wf_0);intros s p At Seen N.
refine(observed_pre_release_range depth_observer depth_observer_excluded depth_prepare en (clock s+1) C
(eq_trans(path_base_address _ _ _ _ Root) B) _ Init depth_locally_safe p s At Seen ltac:(lia)).
intros q u f args b ls sh Visit Here Enter Later Arena hp fp sp w Ptr Word;split.
- intros ->;refine(source_release_marks start M B q u args b ls sh w (reached_trans _ _ _ _ _ _ Root Visit) _ (N.le_0_l _) Enter Word);destruct q;exact Here.
- split;intros ->.
+ destruct no_frame_reset as(Table & H);pose proof(excluded_reach _ _ Table _ en _ _ C H Visit)as Bad.
clear -Here Bad;destruct q;cbn[calls_here]in Here;try contradiction;destruct Here as[-> _];discriminate Bad.
+ pose proof(reached_release_arg en u q args C Visit Here) as ->.
refine(lexical_release_order depth_prepare en u q b ls sh w hp fp sp C (proj2(proj2 depth_release_check)) Visit Here Enter Word Ptr _).
intros st shape tail Mark Earlier;refine(IH(clock en-clock st) _ st _ Mark eq_refl eq_refl).
pose proof(path_clock_bound _ _ _ _ Mark);lia.
Qed.
End Qz875.

Module Qz876.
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
Import Qz378 Qz37a.
Local Opaque evaluate.
Import Qz33f Qz37b Qz2c4 Qz312 Qzc7 Qz33e Qz209 Qz1dd Qz15.
Import SourceSemantics.
Import Qz26 Qz1e2.
Import Qz257 Qz37d Qz256 Qz255 Qz489 Qz30f Qz483.
Import Qz782 Qz786 Qz37b Qz377 Qz33f Qz781 Qz479.
Import Qz787 Qz34e Qz341 Qz4af Qz18e Qz2ef.
Import Qz78a.
Import Qz48a Qzc0 Qz78d Qz78f Qz790 Qz785 Qz78e Qz505 Qza2 Qz78b Qz487 Qz136 Qz9c Qz9d Qz791 Qz3ba Qz4f8.
Import Qz12b Qz793 Qz794 Qz795 Qz248 Qz459 Qz8e Qz509.
Import Qz96 Qz789 Qz796.
Import asm.
Import panLang.
Import Qz79a Qz79b Qz799.
Import Parameters.
Import Qz1df.
Import Qz79c Qz79d Qz7a1 Qz1e3.
Import Qz7a2 Qz7a3.
Import Qz7a4 Qz84f Qz850 Qz852 Qz377 Qz7a6 Qz26 Qz45f.
Import SourceSemantics Parameters.
Import Qz853.
Import Qz858.
Import Qz85a Qz85b.
Import Qz85e Qz85f Qz860 Qz85c.
Import Qz861 Qz866 Qz867 Qz868 Qz865.
Import Qz864 Qz870 Qz869 Qz873 Qz875 Qz788 Qzaf.
Import Qz4db Qz2ca Qz4a1 Qz49f Qz49e.
Definition dispatch_order {F}(en:state 64 F)(addr:word 64):=forall p s,reached dispatch_body en p s ->
depth_observer p=true ->scratch_order(w2n addr)(globals s) /\ guest_arenas s.
Lemma observe_call p f args:calls_here p f args ->(f=strlit "compute_jumpdests" \/ f=strlit "decode_account_from_leaf") ->
depth_observer p=true.
Proof. intros Here N;destruct p;cbn[calls_here]in Here;try contradiction;destruct Here as[-> _];destruct N as[->| ->];reflexivity. Qed.
Lemma bitmap_order_frames_cell {F}(en:state 64 F)addr initial:mapped en ->dispatch_order en addr ->
forall site args,calls_here site(strlit "compute_jumpdests")args ->
preserves_invocation dispatch_body en (tracked_word addr initial) site(strlit "compute_jumpdests")args.
Proof.
intros Map Ord site args Here s b ls rt r t At Prior Enter Run Flow.
pose proof(path_mapped _ en _ _ Map At)as M.
destruct r as[[| | | |v|tag x|evt]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Flow;subst tag;destruct Enter as(vs & _ & Look & _);rewrite(proj1 M)in Look.
exfalso;exact(evm_safe_callee_sound 6 _ bitmap_no_error _ _ _ _ Look (set_locals ls(dec_clock s)) t x (proj1 M) Run). }
destruct(bitmap_call_length s t args b ls rt v M Enter Run)as(len & -> & Len & Fit).
destruct(Ord _ _ At (observe_call _ _ _ Here (or_introl eq_refl)))as[(fp & sp & Fp & Sp & Range) _].
destruct(compute_jumpdest_footprint (set_locals ls(dec_clock s)) t len fp sp v (proj1 M) Len Fit Fp Sp (proj1 Range) Run)
as(bm & _ & _ & Ext & _ & Keep).
unfold tracked_word in *;rewrite Keep;[exact Prior|right;lia].
Qed.
End Qz876.

Module Qz877.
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
Import Qz317 Qz336 Qz46c.
Definition record_release_args a f args names:=
if bool_decide(f=restore_name a) then
(match a with ScratchMark=>reads_local_mark args|FrameMark=>false end) ||
match args with [e]=>known_mark a e names|_=>false end else true.
Fixpoint record_sources a names (p:prog 64):bool:=match p with
|Seq l r=>record_sources a names l &&record_sources a(frame_survivors l names)r
|If _ l r=>record_sources a names l &&record_sources a names r
|While _ b=>record_sources a(frame_survivors b names)b
|Dec k _ e b=>record_sources a(slot_after_value a k e names)b
|DecCall k _ f args b=>record_release_args a f args names &&record_sources a(erase_mark k names)b
|panLang.Call(Some(_,Some(_, (k,b)))) f args=>record_release_args a f args names &&record_sources a(erase_mark k names)b
|panLang.Call _ f args=>record_release_args a f args names
|_=>true end.
Definition record_entry a (d:funname*(list(varname*shape)*(prog 64*shape))):=record_sources a [] (fst(snd(snd d))).
Example checked_record_sources a:forallb(record_entry a)(functions guestAst)=true.
Proof. destruct a;vm_compute;reflexivity. Qed.
Local Opaque guestAst.
Lemma record_callee {F} a (s:state 64 F) f args b ls sh:
code s=guest_table ->Qz1d0.entry_call s f args b ls sh ->record_sources a [] b=true.
Proof.
intros C (vs & V & L & T);unfold lookup_code in L;rewrite C in L.
destruct(FLOOKUP guest_table f) as [[ps [q rt]]|] eqn:D;[|discriminate L];destruct(_ && _)%bool in L;[injection L as <- _ _|discriminate L].
change(FLOOKUP(FUPDATE_LIST FEMPTY(functions guestAst)) f=Some(ps,(q,rt))) in D.
rewrite FLOOKUP_FUPDATE_LIST in D;destruct(ALOOKUP _ _) as [value|] eqn:Found;[|discriminate D].
injection D as ->;apply ALOOKUP_In in Found;apply List.in_rev in Found;pose proof(checked_record_sources a) as Check.
apply forallb_forall with(x:=(f,(ps,(q,rt)))) in Check;[exact Check|exact Found].
Qed.
Local Opaque guest_table evaluate.


Section Records.
Context {F:Type} (a:arena_kind) (root:prog 64) (start:state 64 F).
Let origin v:=exists p s e,reached root start p s /\uses_mark_expr p e /\record_mark a e=true /\eval s e=Some v.




End Records.
End Qz877.

Module Qz878.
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
Import Qz384 Qz385 Qz1d0 Qz3b6 Qzf5 Qz2ff Qz2f3 Qzf3 Qz2f4 Qz21f Qz6f Qzf6.
Local Opaque evaluate.
Import Qz343 Qzc7 Qz250.
Import Ast.
Import Qz128 Qz137 Qz3de.
Import lemmas.
Import Qz8e.
Import alist.
Import panProps.
Import Qzb1 Qz3ab Qz3b2 Qz9d Qzb2 Qzc.
Import asm.
Import Qz3df Qzc4 Qz9c Qz136 Qzd5.
Import Qz3e0 Qz3e1.
Import Qz163 Qz22 Qz11 Qzf2 Qz76 Qz2c0 Qz3d6 Qza1 Qz32d.
Import Qzb4 Qz96.
Import Qz112 Qz3e4 Qzf0 Qz3e3.
Import Parameters.
Import Qz3e5 Qz3e7 Qz3e6 Qz3e8 Qz3e9.
Import Qz3ea.
Local Opaque guest_table.
Import Qz3eb Qz3ec Qz3ed.
Import Qz3ee.
Local Opaque guest_table.
Import Qz3ef ProtectedGlobal Qz3f0 Qz3aa Qz258.
Import Qz3f1 Qz3f4 Qzcb.
Import Qz3f6 Qz3f5 Qz3f7 Qz3f8 Qz1d1 Qz332 Qz32c Qzaf.
Import Qz3f9 Qz452 Qz455 Qz456.
Import Qz457 Qz458 Qz41f Qz44f.
Import Qz248 Qz459 Qz45e Qz45d Qz428 Qz45c Qz45a Qz15 Qz462 Qz26 Qz45f.
Import Qz306 Qz307 Qz308.
Import Qz463 Qz30f Qz309 Qz30a.
Import Qz1e3 Qz465 Qz466 Qz468 Qz469 Qz336 Qz317 Qz313 Qz25e Qz2e9 Qz259 Qz257.
Import Qz46a Qz46b Qz46f Qz46c Qz30c Qz464.
Local Opaque guestAst guest_table evaluate.
Import Qz877 Qz33b Qz337 Qz339 Qz336 Qz316.
Import Qz248 Qz77d.
Import alignment.








Definition frame_order_check (sp w:word 64):bool :=
(scratchStart<=?w2n w) && (w2n w<=?w2n sp) && (w2n w mod 8=?0).


Lemma frame_order_exact sp w:frame_order_check sp w=true <->safe_frame_mark sp w.
Proof. unfold frame_order_check,safe_frame_mark;rewrite !Bool.andb_true_iff,!N.leb_le,N.eqb_eq,aligned_iff;change (2^3) with 8;tauto. Qed.
End Qz878.

Module Qz879.
Import Base.
Import string.
Import mlstring.
Import panLang.
Import Qz30f Qz7aa.

Lemma checked_call_isolated p f args:
complete_pairs p=true ->calls_here p f args ->only_lexical_release f args=true.
Proof.
destruct p;cbn [calls_here];try contradiction;intros Checked [<- <-].
- destruct o as [[dest handler]|];[destruct handler as [[name [key tail]]|]|];
cbn [complete_pairs] in Checked;try exact Checked.
apply Bool.andb_true_iff in Checked;tauto.
- cbn [complete_pairs] in Checked;apply Bool.andb_true_iff in Checked;tauto.
Qed.

Lemma solitary_scratch_mark args:
only_lexical_release (strlit "scratch_release") args=true ->
args=[Var Local(strlit "mark")].
Proof.
change((match args with [Var Local key]=>bool_decide(key=strlit "mark")|_=>false end)=true -> args=[Var Local(strlit "mark")]).
destruct args as [|e [|a tail]];try discriminate.
- destruct e;try discriminate;destruct v;try discriminate.
intro H;apply bool_decide_spec in H;subst;reflexivity.
- destruct e;try discriminate;destruct v;discriminate.
Qed.

Lemma solitary_frame_impossible args:
only_lexical_release (strlit "frame_mem_release") args=false.
Proof. reflexivity. Qed.
End Qz879.

Module Qz87a.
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
Import Qz384 Qz385 Qz1d0 Qz3b6 Qzf5 Qz2ff Qz2f3 Qzf3 Qz2f4 Qz21f Qz6f Qzf6.
Local Opaque evaluate.
Import Qz343 Qzc7 Qz250.
Import Ast.
Import Qz128 Qz137 Qz3de.
Import lemmas.
Import Qz8e.
Import alist.
Import panProps.
Import Qzb1 Qz3ab Qz3b2 Qz9d Qzb2 Qzc.
Import asm.
Import Qz3df Qzc4 Qz9c Qz136 Qzd5.
Import Qz3e0 Qz3e1.
Import Qz163 Qz22 Qz11 Qzf2 Qz76 Qz2c0 Qz3d6 Qza1 Qz32d.
Import Qzb4 Qz96.
Import Qz112 Qz3e4 Qzf0 Qz3e3.
Import Parameters.
Import Qz3e5 Qz3e7 Qz3e6 Qz3e8 Qz3e9.
Import Qz3ea.
Local Opaque guest_table.
Import Qz3eb Qz3ec Qz3ed.
Import Qz3ee.
Local Opaque guest_table.
Import Qz3ef ProtectedGlobal Qz3f0 Qz3aa Qz258.
Import Qz3f1 Qz3f4 Qzcb.
Import Qz3f6 Qz3f5 Qz3f7 Qz3f8 Qz1d1 Qz332 Qz32c Qzaf.
Import Qz3f9 Qz452 Qz455 Qz456.
Import Qz457 Qz458 Qz41f Qz44f.
Import Qz248 Qz459 Qz45e Qz45d Qz428 Qz45c Qz45a Qz15 Qz462 Qz26 Qz45f.
Import Qz306 Qz307 Qz308.
Import Qz463 Qz30f Qz309 Qz30a.
Import Qz1e3 Qz465 Qz466 Qz468 Qz469 Qz336 Qz317 Qz313 Qz25e Qz2e9 Qz259 Qz257.
Import Qz46a Qz46b Qz46f Qz46c Qz30c Qz464.
Local Opaque guestAst guest_table evaluate.
Import Qz877 Qz33b Qz337 Qz339 Qz336 Qz316.
Import Qz248 Qz77d Qz1dd.
Import alignment.
Import Qz878 Qz33a Qz774.
Import extra.
Import Qz7ca Qz7cd Qz879 Qz7ad.
Definition pair_words_check {F} tag (s:state 64 F) :=
match read_size_word s (scratch_operand tag),read_size_word s (frame_operand tag) with
|Some scratch,Some frame=> (w2n scratch<=?scratchEnd) && (w2n scratch mod 8=?0) && frame_order_check scratch frame
|_,_=>true
end.
Lemma pair_words_check_sound {F} tag (s:state 64 F) scratch frame:
eval s(scratch_operand tag)=Some(ValWord scratch) ->
eval s(frame_operand tag)=Some(ValWord frame) ->
pair_words_check tag s=true ->
w2n scratch<=scratchEnd /\ aligned 3 scratch /\ safe_frame_mark scratch frame.
Proof.
intros S Fm;unfold pair_words_check;rewrite(read_size_at _ _ _ S),(read_size_at _ _ _ Fm).
rewrite !Bool.andb_true_iff,N.leb_le,N.eqb_eq,aligned_iff,frame_order_exact.
change(2^3) with 8;tauto.
Qed.
Definition checked_saved_pairs {F} (start:state 64 F):=
forall tag s,reached Qz15.entry_call start(scratch_restore tag)s ->
unpaired_releases_from Qz15.entry_call start (clock s+1) ->
saved_pair_words Qz15.entry_call start (clock s+1) ->
pair_words_check tag s=true.

Lemma narrow_pair_history {F} root (start:state 64 F) lo hi:
lo<=hi ->unpaired_releases_from root start lo ->saved_pair_words root start lo ->
unpaired_releases_from root start hi /\ saved_pair_words root start hi.
Proof.
intros Bound Standalone Saved;split.
- intros p s f args b ls sh Check Site Here Enter Time;apply(Standalone p s f args b ls sh Check Site Here Enter);lia.
- intros tag s scratch frame Site Time;apply(Saved tag s scratch frame Site);lia.
Qed.

Lemma checked_pair_step {F} (start:state 64 F) lower:
mapped start ->base_addr start=n2w sourceBase ->checked_saved_pairs start ->
unpaired_releases_from Qz15.entry_call start (lower+1) ->
saved_pair_words Qz15.entry_call start (lower+1) ->
unpaired_releases_from Qz15.entry_call start lower /\saved_pair_words Qz15.entry_call start lower.
Proof.
intros M B Checked Prior Pairs;split.
- intros p s f args b ls sh Check Site Here Enter Low Range hp fp sp w P W;split.
+ intros ->;refine(source_release_marks start M B p s args b ls sh w Site _ (N.le_0_l _) Enter W);destruct p;exact Here.
+ pose proof(checked_call_isolated _ _ _ Check Here) as Form.
split.
* intros ->;rewrite solitary_frame_impossible in Form;discriminate.
* intros ->;apply solitary_scratch_mark in Form;subst args.
apply(lexical_release_order Qz15.entry_call start s p b ls sh w hp fp sp (proj1 M) eq_refl Site Here Enter W P).
intros st shape tail At Strict.
apply(consumer_arenas start st (DecCall mark_key shape(strlit "scratch_mark")[]tail) (lower+1) M B Prior Pairs);[reflexivity|exact At|lia].
- intros tag s scratch frame At Low S Fm.
destruct(narrow_pair_history Qz15.entry_call start (lower+1) (clock s+1) ltac:(lia) Prior Pairs) as [P R].
exact(pair_words_check_sound tag s scratch frame S Fm (Checked tag s At P R)).
Qed.
Theorem checked_pair_order {F} (start:state 64 F):
mapped start ->base_addr start=n2w sourceBase ->checked_saved_pairs start ->
unpaired_releases_from Qz15.entry_call start 0 /\saved_pair_words Qz15.entry_call start 0.
Proof.
intros M B Sites.
assert(R:forall fuel lower,clock start<lower+fuel ->
unpaired_releases_from Qz15.entry_call start lower /\ saved_pair_words Qz15.entry_call start lower).
{ induction fuel as [fuel IH] using(well_founded_induction N.lt_wf_0).
intros lower Bound;destruct(N.eq_dec fuel 0) as [->|Pos].
- split.
+ intros p s f args b ls sh _ At _ _ Low;pose proof(path_clock_bound _ _ _ _ At);lia.
+ intros tag s scratch frame At Low;pose proof(path_clock_bound _ _ _ _ At);lia.
- destruct(IH (fuel-1) ltac:(lia) (lower+1) ltac:(lia)) as [Prior Pairs].
exact(checked_pair_step start lower M B Sites Prior Pairs). }
apply(R (clock start+1) 0);lia.
Qed.
End Qz87a.

Module Qz87b.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import ffi.
Import Ast.
Import Qzd Qzf Qz1e3 Qz1d0 Qz49d Qz95.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz30c Qz256.
Section Origin.
Context {F:Type}.
Variable tag:mlstring.
Variable err:panSem.v 64.
Let target:option(result 64):=Some(Exception tag err).

Theorem exception_origin (x:prog 64*state 64 F) :
forall t,evaluate x=(target,t) ->
exists label e u,reached (fst x)(snd x)(Raise label e)u /\ label=tag /\eval u e=Some err.
Proof.
induction x as [[p s] IH] using(well_founded_induction eval_lt_wf);intros t Run;cbn [fst snd].
assert(Descend:forall q u z,child_run p s q u ->evaluate(q,u)=(target,z) ->
exists label e v,reached p s (Raise label e)v /\label=tag /\eval v e=Some err).
{ intros q u z Edge Body;destruct(IH(q,u)(child_decreases _ _ _ _ Edge) z Body) as (label & e & v & R & T & E).
exists label,e,v;split;[eapply reached_trans;[eapply reached_child;[apply reached_root|exact Edge]|exact R]|auto]. }
clear IH;destruct p.
all:try solve[rewrite evaluate_eqn in Run;discriminate Run].
all:rewrite evaluate_eqn in Run;cbn [evaluate_body] in Run;rewrite ?fix_clock_evaluate in Run.
all:try solve[case_evals Run; repeat match type of Run with context[if ?b then _ else _]=>destruct b;try discriminate Run end;discriminate Run].
- destruct(eval s e) as [v|] eqn:V;[|discriminate Run].
destruct(bool_decide _) eqn:Shape;[|discriminate Run].
destruct(evaluate(p,set_locals(locals s |+ (m,v))s)) as [r u] eqn:Body.
injection Run as -> _.
eapply (Descend p (set_var m v s));[apply dec_run;[exact V|now apply bool_decide_spec in Shape]|exact Body].
- destruct(OPT_MMAP _ _) as [vs|];[|discriminate Run].
destruct(pan_primop _ _);[destruct(is_valid_value _ _ _ _)|];discriminate Run.
- destruct(eval s e) as [[[w]| | ]|],(eval s e0);try discriminate Run.
destruct(mem_stores _ _ _ _);discriminate Run.
- destruct(eval s e) as [[[w]| | ]|],(eval s e0) as [[[x]| | ]|];try discriminate Run.
destruct(mem_store_32 _ _ _ _ _);discriminate Run.
- destruct(eval s e) as [[[w]| | ]|],(eval s e0) as [[[x]| | ]|];try discriminate Run.
destruct(mem_store_byte _ _ _ _ _);discriminate Run.
- destruct(evaluate(p1,s)) as[[r|]u] eqn:First.
+ injection Run as -> _;eapply Descend;[apply seq_left_run|exact First].
+ eapply Descend;[exact(seq_right_run _ _ _ _ First)|exact Run].
- destruct(eval s e) as [[[w]| | ]|] eqn:Cond;try discriminate Run.
pose proof(branch_run e p1 p2 s w Cond) as Edge.
destruct(negb _);[eapply Descend;[exact Edge|exact Run]|eapply Descend;[exact Edge|exact Run]].
- destruct(eval s e) as [[[w]| | ]|] eqn:Cond;try discriminate Run.
destruct(negb(bool_decide(w=n2w 0))) eqn:On;[|discriminate Run].
assert(Nonzero:w<>n2w 0) by(intro Z;subst;discriminate On).
destruct(clock s=?0) eqn:Clock in Run;[discriminate Run|apply N.eqb_neq in Clock].
rewrite ?fix_clock_evaluate in Run.
destruct(evaluate(p,dec_clock s)) as[[r|]u] eqn:Body;[destruct r|];try discriminate Run.
+ eapply (Descend (While e p) u t);[eapply while_next_run;[exact Cond|exact Nonzero|exact Clock|exact Body|auto]|exact Run].
+ apply(Descend p (dec_clock s) u).
* exact(while_body_run e p s w Cond Nonzero Clock).
* assert(Result:target=Some(Exception m v)) by exact(eq_sym(f_equal fst Run)).
rewrite Result;exact Body.
+ eapply (Descend (While e p) u t);[eapply while_next_run;[exact Cond|exact Nonzero|exact Clock|exact Body|auto]|exact Run].
- destruct o as [[dst handler]|].
all:destruct(extra.OPT_MMAP _ _) as[vs|] eqn:Args;[|discriminate Run].
all:destruct(lookup_code _ _ _) as[[b[ls rt]]|] eqn:L;[|discriminate Run].
all:destruct(clock s=?0) eqn:Clock;[discriminate Run|apply N.eqb_neq in Clock].
all:rewrite ?fix_clock_evaluate in Run.
all:assert(Entry:entry_call s m l b ls rt) by(exists vs;auto).
all:destruct(evaluate(b,set_locals ls(dec_clock s))) as[[r|]u] eqn:Body;[destruct r|];try discriminate Run.
all:try solve[destruct(negb _) in Run;[discriminate Run|destruct dst as [[kind key]|];try discriminate Run;destruct(is_valid_value _ _ _ _) in Run;discriminate Run]].
all:try solve[destruct(negb _) in Run;discriminate Run].
+ destruct handler as [[catch [key h]]|].
* destruct(bool_decide _) eqn:Tag in Run.
-- apply bool_decide_spec in Tag;subst.
destruct(FLOOKUP(eshapes s)catch) as[shape|] eqn:Sh;[|discriminate Run].
destruct(_&&_)%bool eqn:Good in Run;[|discriminate Run].
apply andb_true_iff in Good as[Shape Valid];apply bool_decide_spec in Shape.
eapply Descend;[eapply handler_run;eassumption|exact Run].
-- eapply Descend;[eapply called_run;exact Entry|let R:=fresh "Result" in pose proof(eq_sym(f_equal fst Run)) as R;cbn [fst] in R;rewrite R;exact Body].
* eapply Descend;[eapply called_run;exact Entry|let R:=fresh "Result" in pose proof(eq_sym(f_equal fst Run)) as R;cbn [fst] in R;rewrite R;exact Body].
+ eapply Descend;[eapply called_run;exact Entry|let R:=fresh "Result" in pose proof(eq_sym(f_equal fst Run)) as R;cbn [fst] in R;rewrite R;exact Body].
- destruct(extra.OPT_MMAP _ _) as[vs|] eqn:Args;[|discriminate Run].
destruct(lookup_code _ _ _) as[[b[ls rt]]|] eqn:L;[|discriminate Run].
destruct(clock s=?0) eqn:Clock;[discriminate Run|apply N.eqb_neq in Clock];rewrite ?fix_clock_evaluate in Run.
assert(Entry:entry_call s m0 l b ls rt) by(exists vs;auto).
destruct(evaluate(b,set_locals ls(dec_clock s))) as[[r|]u] eqn:Body;[destruct r|];try discriminate Run.
+ destruct(_&&_)%bool eqn:Good in Run;[|discriminate Run].
apply andb_true_iff in Good as [S T];apply bool_decide_spec in S,T.
destruct(evaluate(p,set_var m v(set_locals(locals s)u))) as [r last] eqn:Tail.
injection Run as -> _.
eapply Descend;[eapply continuation_run;eassumption|exact Tail].
+ eapply Descend;[eapply bound_run;exact Entry|let R:=fresh "Result" in pose proof(eq_sym(f_equal fst Run)) as R;cbn [fst] in R;rewrite R;exact Body].
- case_evals Run;repeat match type of Run with context[match ?v with Some _=>_|None=>_ end]=>destruct v;try discriminate Run end.
all:destruct(ffi.call_FFI _ _ _ _);discriminate Run.
- destruct(FLOOKUP _ _) as [shape|];[|discriminate Run].
destruct(eval s e) as [v|] eqn:V;[|discriminate Run].
destruct(_ && _)%bool;[|discriminate Run].
injection Run as -> -> _;exists tag,e,s;repeat split;apply reached_root || exact V.
- case_evals Run;destruct(lookup_kvar _ _ _) as [[[previous]| | ]|];try discriminate Run.
unfold sh_mem_load in Run;repeat match type of Run with context[if ?b then _ else _]=>destruct b;try discriminate Run end.
all:destruct(ffi.call_FFI _ _ _ _);discriminate Run.
- case_evals Run;unfold sh_mem_store in Run;repeat match type of Run with context[if ?b then _ else _]=>destruct b;try discriminate Run end.
all:destruct(ffi.call_FFI _ _ _ _);discriminate Run.
Qed.
End Origin.
End Qz87b.

Module Qz87c.
Import Base Classical.
Import string.
Import mlstring.
Import panLang.
Import Ast.
Import Qzf Qz1d0 Qz34e Qz3ba Qz2e4 Qz2c4 Qz339 Qz7ad Qz342 Qz310.

Import panSem panProps.
Import Qz86a Qz15 Qz1dd Qz86f Qz1d1 Qzb.
Local Opaque root_open root_open_cont after_open_site preparation evaluate guest_table.

Import words.
Import finite_map.
Import asm.
Import Qz1e2.

Definition caught_revert_guard:exp 64:=Cmp asm.Equal(Var Local(strlit "perr"))(panLang.Const(n2w 1)).
Example child_revert_shape:child_revert_if=If caught_revert_guard child_revert_branch panLang.Skip.
Proof. reflexivity. Qed.
Lemma revert_selected {F} (s t:state 64 F):
child_run child_revert_if s child_revert_branch t -> s=t /\ has_word s(strlit "perr")(n2w 1).
Proof.
rewrite child_revert_shape;intro Step;inversion Step;subst.
destruct(negb(bool_decide(w=n2w 0))) eqn:On in H4;[|discriminate H4].
split;[reflexivity|].

change((match FLOOKUP(locals t)(strlit "perr") with
|Some(Val(Word a))=>Some(ValWord(if bool_decide(a=n2w 1) then n2w 1 else n2w 0))
|_=>None end)=Some(ValWord w)) in H5.
destruct(FLOOKUP(locals t)(strlit "perr")) as [[[a]| | ]|] eqn:A;try discriminate H5.
destruct(bool_decide(a=n2w 1)) eqn:Same.
- apply bool_decide_spec in Same;subst a;exact A.
- injection H5 as <-;discriminate On.
Qed.
Theorem child_restore_requires_revert {F} (start s:state 64 F):
code start=guest_table ->reached Qz15.entry_call start(scratch_restore child_pair)s ->
exists en failed,reached Qz15.entry_call start depth_prepare en /\
evaluate(depth_prepare,en)=(Some(Exception(strlit "EvmErr")(ValWord(n2w 1))),failed).
Proof.
intros C Path;destruct checked_child_restore_parents as (A & B & D & E & _).
destruct(recover_sole_parent _ _ _ _ _ A C Path eq_refl) as (u1 & P1 & X1).
destruct(recover_sole_parent _ _ _ _ _ B C P1 eq_refl) as (u2 & P2 & X2).
destruct(recover_sole_parent _ _ _ _ _ D C P2 eq_refl) as (u3 & P3 & X3).
destruct(recover_sole_parent _ _ _ _ _ E C P3 eq_refl) as (u4 & P4 & X4).
destruct(revert_selected _ _ X2) as [_ Value].
assert(Local:locals u2=locals u3).
{ unfold child_revert_if,prep_handler in X3;inversion X3;subst;reflexivity. }
unfold has_word in Value;rewrite Local in Value.
assert(Decl:FLOOKUP guest_table(strlit "depth0_prepare")=Some([],(depth_prepare,One))) by(vm_compute;reflexivity).
unfold catch_prepare in X4;inversion X4;subst.
- match goal with Entry:Qz1d0.entry_call u4 _ _ _ _ _ |- _=>destruct Entry as (vs & Args & Look & _) end.
pose proof(mapped_body _ _ _ _ _ _ _ _ _ (path_code _ _ C _ _ P4) Decl Look) as Eq;discriminate Eq.
- cbn [set_var set_locals locals] in Value;rewrite FLOOKUP_UPDATE in Value;injection Value as ->.
match goal with Entry:Qz1d0.entry_call u4 _ _ _ _ _ |- _=>pose proof Entry as (vs & Args & Look & Time) end.
pose proof(mapped_body _ _ _ _ _ _ _ _ _ (path_code _ _ C _ _ P4) Decl Look) as Eq;subst.
match goal with Run:evaluate(_,?en)=(Some(Exception _ _),?failed) |- _=>exists en,failed end.
split;[eapply reached_child;[exact P4|eapply called_run;eassumption]|assumption].
Qed.
End Qz87c.

Module Qz87d.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Qzf Qz1dd Qz1d0 Qz248 Qz3ba Qz795 Qz87b Qz87c Qz7ad Qz339 Qz15.

Theorem depth_preparation_no_revert {F} (s t:state 64 F) :
code s=guest_table ->
evaluate(depth_prepare,s)<>(Some(Exception(strlit "EvmErr")(ValWord(n2w 1))),t).
Proof.
intros C Run.
destruct(exception_origin (strlit "EvmErr") (ValWord(n2w 1)) (depth_prepare,s) t Run)
as (label & e & u & At & -> & Value).
pose proof(excluded_reach may_raise_revert checked_preparation_members closed_preparation_members
depth_prepare s (Raise (strlit "EvmErr") e) u C preparation_revert_source_check At) as Excluded.
change((match e with Const w=>bool_decide(w=n2w 1)|_=>true end)=false) in Excluded.
destruct e;try discriminate Excluded.
cbn [eval] in Value;injection Value as ->;discriminate Excluded.
Qed.

Theorem child_restore_unreachable {F} (start s:state 64 F) :
code start=guest_table ->~reached Qz15.entry_call start(scratch_restore child_pair)s.
Proof.
intros C Path;destruct(child_restore_requires_revert start s C Path) as (en & failed & At & Run).
exact(depth_preparation_no_revert en failed (path_code _ _ C _ _ At) Run).
Qed.
End Qz87d.

Module Qz87e.
Import Base Classical.
Import panLang.
Import panSem panProps.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit.
Import words.
Import Submission.
Import Qz0 Qz15 Qzd Qz1e Qzaf Qz1d0 Qz233 Qz246 Qz268 Qz26c Qz26a.
Open Scope N_scope.
Import string.
Import mlstring.
Import finite_map.
Import Qz26e Qz26d Qz208 Qz26f Qz270 Qz262 Qz264 Qzf.
Import Qz271 Qz272 Qz299 Qz29a.
Import Qz29b Qz2a0.
Import Qz2b4 Qz2b3 Qz2b5 Qz2b0 Qz2ab.
Import Qz2b6 Qz2b7.
Import Qz668.
Import Qz6c9 Qz6c6.
Import Qz6c2 Qz29d Qz1e2.
Import Qz6c3 Qz2dc Qz116.
Import Qz2f3 Qz303.
Import Qz265 Qz20e Qz223 Qz245.
Import HostMemory.
Import Qz206.
Import Qz6ca Qz6cb Qz6c7 Qz3a8 Qz139 Qz247.
Import Qz6cc Qz462.
Import Qz6d0 Qz6d1 Qz6c8 Qz2aa Qz6c4.
Import Qz6d7 Qz6d9 Qz1ec Qz35b Qz368.
Import Qz37a Qz6da Qz6db.
Import Qz6dc Qz6f7.
Import Qz1a8.
Import Qz302 Qz6f8 Qz716 Qz3e2.
Import Qz73c Qz736 Qz733 Qz71c Qz717 Qz719 Qz71a.
Import Qz744 Qz745 Qz73f Qz746 Qz26 Qz6c1 Qz11d Qz11c.
Import Qz6f Qzb Qz1e3 Qz102 Qz747 Qz269 Qz209 Qzf6 Qz263 Qz45f.
Import Qz748 Qz75d Qz75b Qz757 Qz52e.
Import Qz12c Qz70 Qz193 Qz194 Qz191 Qz752 Qz762 Qz760 Qz530 Qzc4 Qzb0 Qz75c.
Import words.

Import Qz771 Qz197 Qzeb Qz6f Qz772 Qz104 Qz105.
Import Qz207 Qz773 Qz774 Qz775 Qz769 Qz275 Qz364 Qz6df Qz6e8 Qz6f0 Qz6f7 Qz36b Qz36a Qz6e7 Qz352 Qz37a Qz776.
Import Parameters.
Import Base Classical.
Import panLang.
Import panSem panProps.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit.
Import words.
Import Submission.
Import Qz0 Qz15 Qzd Qz1e Qzaf Qz1d0 Qz233 Qz246 Qz268 Qz26c Qz26a.
Open Scope N_scope.
Import string.
Import mlstring.
Import finite_map.
Import Qz26e Qz26d Qz208 Qz26f Qz270 Qz262 Qz264 Qzf.
Import Qz271 Qz272 Qz299 Qz29a.
Import Qz29b Qz2a0.
Import Qz2b4 Qz2b3 Qz2b5 Qz2b0 Qz2ab.
Import Qz2b6 Qz2b7.
Import Qz668.
Import Qz6c9 Qz6c6.
Import Qz6c2 Qz29d Qz1e2.
Import Qz6c3 Qz2dc Qz116.
Import Qz2f3 Qz303.
Import Qz265 Qz20e Qz223 Qz245.
Import HostMemory.
Import Qz206.
Import Qz6ca Qz6cb Qz6c7 Qz3a8 Qz139 Qz247.
Import Qz6cc Qz462.
Import Qz6d0 Qz6d1 Qz6c8 Qz2aa Qz6c4.
Import Qz6d7 Qz6d9 Qz1ec Qz35b Qz368.
Import Qz37a Qz6da Qz6db.
Import Qz6dc Qz6f7.
Import Qz1a8.
Import Qz302 Qz6f8 Qz716 Qz3e2.
Import Qz73c Qz736 Qz733 Qz71c Qz717 Qz719 Qz71a.
Import Qz744 Qz745 Qz73f Qz746 Qz26 Qz6c1 Qz11d Qz11c.
Import Qz6f Qzb Qz1e3 Qz102 Qz747 Qz269 Qz209 Qzf6 Qz263 Qz45f.
Import Qz748 Qz75d Qz75b Qz757 Qz52e.
Import Qz12c Qz70 Qz193 Qz194 Qz191 Qz752 Qz762 Qz760 Qz530 Qzc4 Qzb0 Qz75c.
Import words.

Import Qz771 Qz197 Qzeb Qz6f Qz772 Qz104 Qz105.
Import Qz207 Qz773 Qz774 Qz775 Qz769 Qz275 Qz364 Qz6df Qz6e8 Qz6f0 Qz6f7 Qz36b Qz36a Qz6e7 Qz352 Qz37a Qz776.
Import Parameters.
Import Qz777.
Import Qz3df Qz77d Qz77a Qz77b Qz779 Qz3f2 Qz77c Qz778 Qz3e1 Qz746 Qz384 Qz1dd Qz747.
Import Qz77e Qz749 Qz74a.
Import Qz751.
Import Qz77f Qz773 Qz46b Qz468.
Import Qz7cd.
Import Qz87d Qz87a Qz7ca Qz7ad Qz339.
Definition checked_live_saved_pairs {F} (start:state 64 F):=
forall tag s,tag<>child_pair ->
reached Qz15.entry_call start(scratch_restore tag)s ->
unpaired_releases_from Qz15.entry_call start (clock s+1) ->
saved_pair_words Qz15.entry_call start (clock s+1) ->
pair_words_check tag s=true.
Lemma live_saved_pairs_sound {F} (start:state 64 F):
panSem.code start=guest_table ->checked_live_saved_pairs start ->checked_saved_pairs start.
Proof.
intros C Live tag s At Prior Saved.
destruct tag.
- exact(Live system_pair s ltac:(discriminate) At Prior Saved).
- exact(Live transaction_pair s ltac:(discriminate) At Prior Saved).
- exact(Live continuation_pair s ltac:(discriminate) At Prior Saved).
- exfalso;exact(child_restore_unreachable start s C At).
Qed.
End Qz87e.

Module Qz87f.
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
Import Qz19d Qzb0 Qzd7 Qzaf Qz171 Qz3a7 Qzfe Qz1b8 Qz1e Qz3aa.
Import Qz3a8 Qzb2 Qz9c.
Import Qzd2 Qz1d9.
Import Qzd1 Qz9b Qzc6.
Import Parameters.
Import alist.
Import Qz3ab Qz3ac Qz3ad Qz96 Qzd2 Qzb0 Qz8a.
Import Qz3ae.
Import Qz1d0 Qzb Qzc Qz8e Qz9d Qzb1 Qz22 Qz3b1.
Import Qz3b2 Qza1 Qza2 Qz12c Qz343.
Import Qz3b3 Qz3b4 Qz112.
Import Qz3b5 Qz1dd.
Import Qzf5 Qzf3 Qz21f Qzf6 Qz77 Qz2ff Qz2f4 Qz2f1 Qz1e Qz6f Qz16 Qz2f3.
Import Parameters.
Import Qz3b6 Qz8b Qza8 Qz9d.
Import Qz736.
Import Qz749 Qz732.
Import Qz3c6 Qzcb.
Import extra.

Definition delete_record_layout (q:word 64) (limit:N) : heap_assertion.
Proof.
refine {| cells:=fun a=>a=(q+n2w 8)%w \/ a=(q+n2w 16)%w \/ a=(q+n2w 32)%w;
holds:=fun m=>exists node,m(q+n2w 8)%w=panSem.Word node /\
((m(q+n2w 16)%w=panSem.Word(n2w 2) /\ w2n node+56<=limit) \/
(m(q+n2w 16)%w=panSem.Word(n2w 3) /\ w2n node+176<=limit /\
exists slot,m(q+n2w 32)%w=panSem.Word slot /\ w2n slot<16)) |}.
intros m m' Same (node & Value & Shape);exists node.
rewrite (Same _ (or_introl eq_refl)),(Same _ (or_intror(or_introl eq_refl))),
(Same _ (or_intror(or_intror eq_refl)));auto.
Defined.

Local Lemma record_guard_value {F}(s:state 64 F) q tag w:
has_word s top_key q ->memory s(q+n2w 16)%w=panSem.Word tag ->
eval s frame_kind_guard=Some(ValWord w) ->
w=(if bool_decide(tag=n2w 2) then n2w 1 else n2w 0).
Proof.
intros T Cell G;unfold frame_kind_guard in G.
set(e:=panLang.Load One (increment top_key(n2w 16))) in G.
cbn [eval] in G;fold e in G.
destruct(eval s e) as[v|] eqn:R;[|discriminate].
rewrite(frame_load_value _ _ _ _ _ T Cell R) in G.
cbn [word_cmp ValWord] in G;destruct(bool_decide(tag=n2w 2));now injection G.
Qed.

Local Lemma record_child_address {F}(s:state 64 F) q node slot a:
has_word s top_key q ->has_word s(strlit "fnode")node ->
memory s(q+n2w 32)%w=panSem.Word slot ->eval s delete_child_addr=Some(ValWord a) ->
a=(node+n2w(32+w2n slot*8))%w.
Proof.
intros T Nn Cell A;unfold delete_child_addr in A;cbn [eval extra.OPT_MMAP] in A;fold saved_slot in A;rewrite Nn in A.
destruct(eval s saved_slot) as[v|] eqn:R;[|discriminate].
rewrite(frame_load_value _ _ _ _ _ T Cell R) in A.
change(Some(ValWord(node+(n2w 32+((slot*n2w 8)+n2w 0)))%w)=Some(ValWord a)) in A.
rewrite(proj1 WORD_ADD_0),<-(n2w_w2n slot),word_mul_n2w,word_add_n2w in A;now injection A.
Qed.

Theorem record_supplies_unwind_slots {F}(s:state 64 F) q node res fp limit:
has_word s top_key q ->has_word s(strlit "fnode")node ->has_word s(strlit "res")res ->
memory s(q+n2w 8)%w=panSem.Word node ->holds(delete_record_layout q limit)(memory s) ->
limit<=w2n fp ->unwind_slots s fp.
Proof.
intros T Nn R Cell (nd & Stored & Cases) Bound;rewrite Cell in Stored;injection Stored as <-.
exists node,res;split;[exact Nn|split;[exact R|]].
intros w G;pose proof(w2n_lt fp) as Fit.
destruct Cases as[(Tag & Room)|(Tag & Room & slot & S & Small)];
rewrite(record_guard_value _ _ _ _ T Tag G).
- change(res<>n2w 0 ->memory s res=panSem.Word(n2w 3) ->w2n(node+n2w 48)%w<w2n fp).
intros;rewrite frame_slot_offset by lia;lia.
- change(forall a,eval s delete_child_addr=Some(ValWord a) ->w2n a<w2n fp).
intros a A;rewrite(record_child_address _ _ _ _ _ T Nn S A),frame_slot_offset by lia;lia.
Qed.
End Qz87f.
