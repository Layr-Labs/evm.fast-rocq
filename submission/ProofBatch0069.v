From Candidate Require Import ProofBatch0039 ProofBatch0036 ProofBatch0012 ProofBatch0000 ProofBatch0003 ProofBatch0023 ProofBatch0013 ProofBatch0006 ProofBatch0033 ProofBatch0066 ProofBatch0040 ProofBatch0053 ProofBatch0067 ProofBatch0038 ProofBatch0004 ProofBatch0035 ProofBatch0046 ProofBatch0044 ProofBatch0002 ProofBatch0021 ProofBatch0001 ProofBatch0068 ProofBatch0010 ProofBatch0052 ProofBatch0009 ProofBatch0024 ProofBatch0025 ProofBatch0026 ProofBatch0051 ProofBatch0045 ProofBatch0005 ProofBatch0064 ProofBatch0011 ProofBatch0054 ProofBatch0018 ProofBatch0028 ProofBatch0055 ProofBatch0014 ProofBatch0047 ProofBatch0049 ProofBatch0029 ProofBatch0032 ProofBatch0037 ProofBatch0042 ProofBatch0050 ProofBatch0022 ProofBatch0020 ProofBatch0048 ProofBatch0056 ProofBatch0060 ProofBatch0034 ProofBatch0063 ProofBatch0058 ProofBatch0007 ProofBatch0057 ProofBatch0062 ProofBatch0059 ProofBatch0061 ProofBatch0043.
From Galette Require Base Classical.
From Galette.HOL.src.n_bit Require words alignment.
From Galette.HOL.src.n_bit.words Require lemmas.
From Galette.HOL.src.finite_maps Require finite_map alist.
From Galette.HOL.src.list.src.list Require extra.
From Galette.HOL.src.string Require string.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.cakeml.pancake Require panLang.
From Galette.cakeml.pancake.semantics Require panSem panProps pan_commonProps.
From InitE.Guest Require Ast.
From Galette.cakeml.compiler.encoders.asm Require asm.
From InitE.InitE Require SourceSemantics Parameters.
From Galette.HOL.src.list.src Require list.

Module Qz1500.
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
Import Qz653 Qz4c1 Qz195 Qz5 Qz3 Qz7e Qz19d Qz2f4 Qz65c Qz1 Qz1a3 Qzdb Qz431.
Open Scope N_scope.
Local Abbreviation body:=(function_body guestFn_merge_tx_into_block).
Import asm.
Import Qz13d9 Qz687 Qz183 Qzd74 Qz7f Qz4bf.
Import Qz1437 Qz659 Qz5f7 Qz8c Qz464 Qz9b4.
Local Abbreviation union_body:=(function_body guestFn_htab_union_into).
Local Abbreviation setter:=(function_body guestFn_htab_set).
Import Qz1438 Qz143d Qz6b0 Qz889 Qzd74 Qz67b Qz46 Qz2a0 Qz8c Qz2f5.
Import Qz146a Qz146b Qz146c Qz49 Qz191 Qz3d Qz1469 Qz9dc Qz65c.
Import Qz5f6 Qz50 Qz14fd Qz146d Qz148f Qz148e Qz465.
Import Qz154 Qz65a Qz14fe Qz659.
Import Qz5f5 Qz14ff Qzd6a Qz143f Qz1d Qz17.
Definition withdrawal_named_transfers {F}(names:list mlstring)(en:state 64 F)bs pl rows n bo arr tx log builder cell pins:=
forall f (vs:list(panSem.v 64)) cmd ls rt b u z val,List.In f names ->
lookup_code guest_table f vs=Some(cmd,(ls,rt)) ->reached system_incorporate_call en builder_incorporation_call b ->reached builder_incorporation_call b cmd u ->evaluate(cmd,u)=(Some(panSem.Return val),z) ->
active_block_transaction_tables u bs pl rows n bo arr tx log builder ->pinned_sources u tx pins ->
active_block_transaction_tables z bs pl rows n bo arr tx log builder /\
(forall a,pinned_word tx cell pins a ->memory z a=memory u a).
Local Abbreviation withdrawal_account_transfers := (withdrawal_named_transfers withdrawal_account_changes).
End Qz1500.

Module Qz1501.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import Qzced Qz99a Qz99b Qzc97 Qz46b Qz2f5 Qz1d Qz1a3 Qz7e Qz19d Qz5 Qz3.
Theorem initialized_withdrawal_key_address input ctxt s0 k sys p u:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1d.entry_call start (function_body guestFn_process_withdrawals)sys ->
reached (function_body guestFn_process_withdrawals)sys p u ->installed_key_address u.
Proof.
intros D start Root Later;assert(C:code start=guest_table)by exact(evaluate_decls_functions _ guestAst s0 D).
destruct system_tail_dominance_checked as(Closed & Safe & _).
assert(Bad:before_cut tail_marker system_packet_site safe_before_init(function_body guestFn_process_withdrawals)=false)by(vm_compute;reflexivity).
destruct(reached_cut _ _ _ Closed _ _ _ _ C Safe Bad Root)as(q & st & K & Visit & From).
pose proof(reached_selected tail_marker _ _ _ _ C Visit K)as In;rewrite unique_initialized_tail in In;destruct In as[<-|[]].
destruct(initialized_block_key_address input ctxt s0 k st D Visit)as(bs & B & P).
pose proof(reached_trans _ _ _ _ _ _ From Later)as Full;pose proof(path_code _ _ C _ _ Visit)as Cs.
destruct initialized_tail_checked as(_ & _ & _ & _ & Stable & Keeps & _).
exists bs;split;[rewrite(proj2(reached_keeps_key _ _ (proj1 block_pointer_after_init) _ _ _ _ Cs (proj2 block_pointer_after_init) Full));exact B|rewrite(proj2(reached_keeps_key _ _ Keeps _ _ _ _ Cs Stable Full));exact P].
Qed.
End Qz1501.

Module Qz1502.
Import Base.
Import words alignment.
Import lemmas.
Import Qz6b0 Qz6b5 Qz4b Qz9ec.
Open Scope N_scope.

Definition row_allocations (r:record_table) : list N :=
let slots:=N.max 2 (2*record_half r)+1 in
[88; slots*record_stride r; slots*32; slots*8].
Definition block_allocations := List.flat_map row_allocations (block_rows++[account_index_table]).
Definition alloc_sizes := List.fold_left (fun (p:word 64) n=>heap_next p (n2w n)).
Lemma block_key_allocation_schedule bs:
block_key_address bs=alloc_sizes block_allocations (heap_next bs(n2w 80)).
Proof. reflexivity. Qed.

Definition padded_bytes := List.fold_right (fun n total=>n+7+total) 0.
Lemma heap_next_interval (p:word 64) n:
w2n p+n+7<dimword 64 ->w2n p+n<=w2n(heap_next p(n2w n))<=w2n p+n+7.
Proof.
intros Room;unfold heap_next;rewrite w2n_align;unfold word_add;rewrite !w2n_n2w.
change (dimword 64) with 18446744073709551616 in *;change (2^3) with 8.
rewrite !N.mod_small by lia.
pose proof(N.div_mod (w2n p+(n+7)) 8 ltac:(discriminate)).
pose proof(N.mod_lt (w2n p+(n+7)) 8 ltac:(discriminate));lia.
Qed.
Lemma allocation_schedule_above sizes (p:word 64): w2n p+padded_bytes sizes<dimword 64 ->
w2n p<=w2n(alloc_sizes sizes p).
Proof.
revert p;induction sizes as[|n rest IH];intros p Fit;[reflexivity|].
change(w2n p+(n+7+padded_bytes rest)<dimword 64)in Fit.
destruct(heap_next_interval p n ltac:(lia))as[Lo Hi].
change(w2n p<=w2n(alloc_sizes rest (heap_next p(n2w n)))).
specialize(IH (heap_next p(n2w n)) ltac:(lia));lia.
Qed.
Lemma block_key_above_record (bs:word 64): w2n bs<=w2n heap_limit ->
w2n bs+80<=w2n(block_key_address bs).
Proof.
intros Fit;change(w2n bs<=2952790016)in Fit.
assert(Cost:padded_bytes block_allocations < 1000000)by(vm_compute;reflexivity).
rewrite block_key_allocation_schedule.
destruct(heap_next_interval bs 80 ltac:(change(dimword 64)with 18446744073709551616;lia))as[Lo Hi].
pose proof(allocation_schedule_above block_allocations (heap_next bs(n2w 80)) ltac:(change(dimword 64)with 18446744073709551616;lia));lia.
Qed.
End Qz1502.

Module Qz1503.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import Qz1d Qz5 Qz3 Qz7e Qz19d Qz1501 Qzced Qzd74 Qz1502 Qz9ec Qzd6a Qz143f Qz149b Qzdb Qz17 Qz4b Qz22 Qz2ff Qz1a3.
Open Scope N_scope.

Lemma withdrawal_key_at_merge {F}(s:state 64 F) bo arr idx w:
withdrawal_tables s bo arr idx w ->installed_key_address s ->
w_buf w=block_key_address(w_bs w) /\
w2n(w_bs w)+80<=w2n(block_key_address(w_bs w)) /\w2n(block_key_address(w_bs w))+64<=w2n(w_ts w).
Proof.
intros(hp & a & d & e & H & Al & Max & K & J & Cap & B & T & Low & BufEnd & LogEnd & OutEnd & ArrEnd & Before & BEnd & BtEnd & R0 & R1 & R2 & R3 & Rest) (bs & Bs & Key).
rewrite B in Bs;injection Bs as <-;rewrite K in Key;injection Key as Eq.
split;[exact Eq|split;[apply block_key_above_record;lia|rewrite <-Eq;lia]].
Qed.
End Qz1503.

Module Qz1504.
Import Base.
Import finite_map.
Import panSem.
Import Ast.
Import Qz13e5 Qz2f5 Qz1a3 Qz7e Qz5 Qz3.
Lemma withdrawal_reached_builder_key {F}(en u:state 64 F) q:
code en=guest_table ->reached(function_body guestFn_process_withdrawals)en q u ->
FLOOKUP(globals u)builder_key=FLOOKUP(globals en)builder_key.
Proof.
intros C At;apply(proj2(reached_keeps_key _ _ (proj1 builder_key_checks) _ _ _ _ C
(eq_refl:keeps_key builder_key after_builder_name (function_body guestFn_process_withdrawals)=true) At)).
Qed.
End Qz1504.

Module Qz1505.
Import Base.
Import words.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Qz50 Qz123 Qz51 Qz52 Qz7e Qz3 Qz5.
Open Scope N_scope.
Import Qz19d.
Import Qz659.
Import Ast.
Import Qz65a Qz2f4.
Import string.
Import Qz65b Qz65d Qz5f7.
Import Qz654 Qz31f Qz320 Qz65c Qz1.
Import Qz660 Qz4be Qz46c Qz1d.
Local Abbreviation item_body := (function_body guestFn_htab_item).
Import Qz661 Qz146a Qz5f6 Qz662.
Definition index_binding_marker(p:prog 64):=match p with
|DecCall _ _ f _ _=>bool_decide(f=strlit "idx_start_account")|_=>false end.
Definition scan_item_seq:=match account_scan_body with DecCall _ _ _ _ q=>q|_=>Skip end.
Definition scan_item_if:=match scan_item_seq with Seq p _=>p|_=>Skip end.
Definition scan_item_yes:=match scan_item_if with If _ p _=>p|_=>Skip end.
Definition scan_item_post:=match scan_item_yes with Dec _ _ _ q=>q|_=>Skip end.
Definition scan_index_bind:=match scan_item_post with Dec _ _ _ q=>q|_=>Skip end.
Definition scan_index_route:=[binding_tail;seq_first;conditional_yes;declaration_tail;declaration_tail].
Example scan_index_route_checked:unique_route scan_index_route index_binding_marker account_scan_body scan_index_bind.
Proof. vm_compute;repeat split;reflexivity. Qed.


Import Qz196 Qz1a3 Qz4d1 Qz34f Qz46b Qz2ff Qzc2c.
Local Abbreviation index_body:=(function_body guestFn_idx_start_account).
Definition account_index_header(p:prog 64):=match p with
|Dec k _ _ (Seq _ (Seq _ (DecCall _ _ f (Var Global tab::_) _)))=>
bool_decide(k=strlit "kb" /\f=strlit "htab_get" /\tab=strlit "bal_idx_accts")|_=>false end.
Example account_index_caller_checked:origins_checked account_index_header no_origin(message_named(strlit "idx_start_account")) /\
route_sites(strlit "idx_start_account")=[scan_index_bind] /\
FLOOKUP guest_table(strlit "idx_start_account")=Some([(strlit "addr",One)],(index_body,One)).
Proof. vm_compute;repeat split;reflexivity. Qed.
Local Opaque guestAst guest_table.
Lemma scoped_account_index_caller {F} scope (initial b en:state 64 F):
excludes_site(disallowed_parent account_index_header no_origin)(fun _=>true)scope=true ->account_index_header scope=false ->code initial=guest_table ->reached Qz1d.entry_call initial scope b ->
reached scope b index_body en ->exists caller addr,
reached scope b scan_index_bind caller /\has_word caller(strlit "addr")addr /\
has_word en(strlit "addr")addr /\state_frame en=state_frame caller.
Proof.
intros Allowed Off C Root At;destruct account_index_caller_checked as((D & P) & Only & Fn).
pose proof(path_code _ _ C _ _ Root)as Cb.
destruct(reached_incoming _ _ _ D P scope b en index_body Cb Allowed Off At eq_refl)
as(site & caller & Site & _ & [Bad|(f & args & ls & rt & Name & Here & (vs & Args & Look & Tick) & ->)]);[discriminate Bad|].
apply bool_decide_spec in Name;subst f.
assert(Mark:invokes_name(strlit "idx_start_account")site=true).
{ destruct site;cbn[calls_here]in Here;try contradiction;destruct Here as[-> _];reflexivity. }
pose proof(reached_selected _ _ _ _ _ C (reached_trans _ _ _ _ _ _ Root Site) Mark)as Member.
change(List.In site(route_sites(strlit "idx_start_account")))in Member;rewrite Only in Member;destruct Member as[<-|[]].
change(strlit "idx_start_account"=strlit "idx_start_account" /\ [Var Local(strlit "addr")]=args)in Here;destruct Here as[_ <-].
cbn[extra.OPT_MMAP eval]in Args;destruct(FLOOKUP(locals caller)(strlit "addr"))as[v|]eqn:Ptr in Args;[injection Args as <-|discriminate Args].
unfold lookup_code in Look;rewrite(path_code _ _ Cb _ _ Site),Fn in Look;destruct(_ && _)%bool eqn:Shape in Look;[injection Look as <- <-|discriminate Look].
apply andb_true_iff in Shape as(_ & Rel);apply bool_decide_spec in Rel;inversion Rel as[|q v' aa vv Sh Rest];subst.
destruct(shaped_one v (eq_sym Sh))as[addr ->];exists caller,addr;exact(conj Site(conj Ptr(conj eq_refl eq_refl))).
Qed.
End Qz1505.

Module Qz1506.
Import Base.
Import words.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Qz50 Qz123 Qz51 Qz52 Qz7e Qz3 Qz5.
Open Scope N_scope.
Import Qz19d.
Import Qz659.
Import Ast.
Import Qz65a Qz2f4.
Import string.
Import Qz65b Qz65d Qz5f7.
Import Qz654 Qz31f Qz320 Qz65c Qz1.
Import Qz660 Qz4be Qz46c Qz1d.
Local Abbreviation item_body := (function_body guestFn_htab_item).
Import Qz661 Qz146a Qz5f6 Qz662.
Import Qz431 Qz1505 Qz13e6 Qz13e2 Qz1458 Qz5ed Qz942 Qz65b Qz50 Qz1a3 Qz13e5.
Local Abbreviation index_body:=(function_body guestFn_idx_start_account).
Definition miss_marker(p:prog 64):=match p with DecCall _ _ f _ _=>bool_decide(f=strlit "get_pre_tx_account")|_=>false end.
Definition miss_route:=[declaration_tail;seq_second;seq_second;binding_tail;seq_second].
Example account_miss_route:unique_route miss_route miss_marker index_body(builder_read_bind false).
Proof. vm_compute;repeat split;reflexivity. Qed.
Example account_miss_scope:scope_route miss_route miss_marker index_body.
Proof. vm_compute;repeat split;reflexivity. Qed.
Definition index_tail:=match index_body with Dec _ _ _ p=>p|_=>panLang.Skip end.
Definition index_callees:=Eval vm_compute in call_closure 5000 [] [strlit "idx_start_account"].
Definition proper_index_child f:=negb(bool_decide(f=strlit "idx_start_account")) &&existsb(fun k=>bool_decide(k=f))index_callees.
Example index_no_recursion:forallb(excluded_entry account_index_header proper_index_child)(functions guestAst)=true /\
excludes_site account_index_header proper_index_child index_tail=true.
Proof. vm_compute;split;reflexivity. Qed.
Lemma index_no_reentry {F}(s t:state 64 F):code s=guest_table ->reached index_body s index_body t ->t=s.
Proof.
intros C At;destruct(reach_first _ _ _ _ At)as[(_ & ->)|(p & u & Edge & Next)];[reflexivity|].
change(child_run(Dec(strlit "kb")One(Var Global(strlit "bal_key_buf"))index_tail)s p u)in Edge;inversion Edge;subst.
lazymatch type of Next with reached _ ?st _ _=>pose proof(excluded_reach _ _ (proj1 index_no_recursion) index_tail st index_body t C (proj2 index_no_recursion) Next)as Bad;discriminate Bad end.
Qed.
Import extra.
Import Qza4 Qz68d Qz70 Qz60 Qz191 Qz5f7.
Import asm.
Definition index_after_tag:=match index_tail with Seq _ q=>q|_=>panLang.Skip end.
Definition index_lookup:=match index_after_tag with Seq _ q=>q|_=>panLang.Skip end.
Definition index_after_lookup:=match index_lookup with DecCall _ _ _ _ q=>q|_=>panLang.Skip end.
Definition index_hit:=match index_after_lookup with Seq p _=>p|_=>panLang.Skip end.
Lemma index_hit_falls {F}(s t:state 64 F):evaluate(index_hit,s)=(None,t) ->t=s.
Proof.
change index_hit with (@panLang.If 64 (Cmp NotEqual(RField 0(Var Local(strlit "m")))(panLang.Const(n2w 0)))(panLang.Return(RField 1(Var Local(strlit "m"))))panLang.Skip).
intro Run;destruct(if_or_skip _ _ _ _ Run)as[(w & _ & _ & Yes)|No];[rewrite evaluate_eqn in Yes;cbn[evaluate_body]in Yes;destruct(eval s _);[destruct(_<=?_)|];discriminate Yes|congruence].
Qed.
Lemma reached_account_miss_frame {F}(initial s t:state 64 F)buf addr:
code initial=guest_table ->reached Qz1d.entry_call initial index_body s ->
reached index_body s(builder_read_bind false)t ->FLOOKUP(globals s)builder_key=Some(ValWord buf) ->
has_word s(strlit "addr")addr ->w2n buf+64<=dimword 64 ->
has_word t(strlit "addr")addr /\unchanged_around_bytes s t(w2n buf)64.
Proof.
intros C Root At KB Addr Fit;pose proof(path_code _ _ C _ _ Root)as Cs.
destruct(recover_scoped_route _ _ _ _ _ _ _ _ account_miss_route account_miss_scope C Root At)
as(x & X & p1 & y1 & A1 & B1 & p2 & y2 & A2 & B2 & p3 & y3 & A3 & B3 & p4 & y4 & A4 & B4 & p5 & y5 & A5 & B5 & Id & End).
pose proof(index_no_reentry s x Cs X)as ->.
change(Some index_tail=Some p1)in A1;injection A1 as <-.
change(Some index_after_tag=Some p2)in A2;injection A2 as <-.
change(Some index_lookup=Some p3)in A3;injection A3 as <-.
change(Some index_after_lookup=Some p4)in A4;injection A4 as <-.
change(Some(builder_read_bind false)=Some p5)in A5;injection A5 as <-;subst y5.
assert(C3:code y3=guest_table)by(exact(path_code _ _ Cs _ _ (reached_child _ _ _ _ _ _ (reached_child _ _ _ _ _ _ (reached_child _ _ _ _ _ _ (reached_root _ _) B1) B2) B3))).
change(child_run(Seq index_hit(builder_read_bind false))y4 (builder_read_bind false)t)in B5;inversion B5;subst.
match goal with H:evaluate(index_hit,_)=(None,_)|-_=>apply index_hit_falls in H;subst t end.
change(child_run(Dec(strlit "kb")One(Var Global(strlit "bal_key_buf"))index_tail)s index_tail y1)in B1;inversion B1;subst.
lazymatch type of B2 with child_run _ ?st _ _=>change(child_run(Seq index_tag index_after_tag)st index_after_tag y2)in B2 end;inversion B2;subst.
change(child_run(Seq (index_part(strlit "addr")8 20)index_lookup)y2 index_lookup y3)in B3;inversion B3;subst.
change(child_run(DecCall(strlit "m")(Comb[One;One])(strlit "htab_get")[Var Global(strlit "bal_idx_accts");Var Local(strlit "kb")]index_after_lookup)y3 index_after_lookup y4)in B4;inversion B4;subst.
- match goal with H:Qz7e.entry_call _ _ _ _ _ _ |- _=>destruct H as(vs & Args & Look & Tick)end.
assert(Fn:FLOOKUP guest_table(strlit "htab_get")=Some([(strlit "t",One);(strlit "key",One)],(function_body guestFn_htab_get,Comb[One;One])))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite C3,Fn in Look;destruct(_ && _)%bool in Look;discriminate Look.
- change(FLOOKUP(globals s)builder_key=Some val)in H5;rewrite KB in H5;injection H5 as <-.
destruct(builder_key_piece_frame (set_var(strlit "kb")(ValWord buf)s) y2 buf index_tag (or_introl eq_refl) Cs ltac:(reflexivity) Fit H2)as(L2 & W2).
assert(C2:code y2=guest_table)by(rewrite(evaluate_code_invariant _ _ _ _ H2);exact Cs).
assert(K2:has_word y2(strlit "kb")buf)by(unfold has_word;rewrite L2;reflexivity).
destruct(builder_key_piece_frame y2 y3 buf _ (or_intror(or_introl eq_refl)) C2 K2 Fit H3)as(L3 & W3).
destruct H9 as(vs & Args & Look & Tick);rewrite C3 in Look;lookup_merge_table_body Look (function_body guestFn_htab_get).
pose proof(get_return_frame (set_locals ls(dec_clock y3)) u val0 C3 H11)as Fr.
split.
+ unfold has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;change(FLOOKUP(locals y3)(strlit "addr")=Some(ValWord addr)).
rewrite L3,L2;exact Addr.
+ intros a Away;change(memory(state_frame u)a=memory s a);rewrite Fr;change(memory y3 a=memory s a).
exact(eq_trans(W3 a Away)(W2 a Away)).
Qed.
End Qz1506.

Module Qz1507.
Import Base.
Import words.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Qz50 Qz123 Qz51 Qz52 Qz7e Qz3 Qz5.
Open Scope N_scope.
Import Qz19d.
Import Qz659.
Import Ast.
Import Qz65a Qz2f4.
Import string.
Import Qz65b Qz65d Qz5f7.
Import Qz654 Qz31f Qz320 Qz65c Qz1.
Import Qz660 Qz4be Qz46c Qz1d.
Local Abbreviation item_body := (function_body guestFn_htab_item).
Import Qz661 Qz146a Qz5f6 Qz662.
Import extra.
Import list.
Import asm.
Import Qz1505 Qz12c0 Qz663 Qz196 Qz1a3.
Definition scan_guard:exp 64:=Cmp NotEqual (RField 0(Var Local(strlit "s"))) (panLang.Const(n2w 0)).
Definition scan_advance:=match scan_item_seq with Seq _ q=>q|_=>panLang.Skip end.
Lemma scan_item_entry_shape:account_scan_body=DecCall(strlit "s")(Comb[One;One;One])(strlit "htab_item")
[Var Local(strlit "aw");Var Local(strlit "i")]scan_item_seq.
Proof. reflexivity. Qed.
Lemma scan_item_arguments {F}(x:state 64 F) body ls rt:
code x=guest_table ->Qz7e.entry_call x(strlit "htab_item")[Var Local(strlit "aw");Var Local(strlit "i")]body ls rt ->
body=item_body /\exists aw i,has_word x(strlit "aw")aw /\FLOOKUP ls(strlit "t")=Some(ValWord aw) /\FLOOKUP ls(strlit "ordinal")=Some(ValWord i).
Proof.
intros C (vs & Args & Look & Tick);cbn[extra.OPT_MMAP eval]in Args.
destruct(FLOOKUP(locals x)(strlit "aw"))as[a|]eqn:A in Args;[|discriminate Args].
destruct(FLOOKUP(locals x)(strlit "i"))as[i|]eqn:I in Args;[injection Args as <-|discriminate Args].
unfold lookup_code in Look;rewrite C,item_decl in Look;destruct(_ && _)%bool eqn:Shape in Look;[injection Look as <- <- <-|discriminate Look].
apply andb_true_iff in Shape as(_ & R);apply bool_decide_spec in R;inversion R;subst;match goal with H:list.LIST_REL _ [_] [_] |- _=>inversion H;subst end.
match goal with H:snd (_,One)=shape_of a |- _=>destruct(shaped_one a(eq_sym H))as[aw ->]end.
match goal with H:snd (_,One)=shape_of i |- _=>destruct(shaped_one i(eq_sym H))as[ord ->]end.
split;[reflexivity|exists aw,ord;exact(conj A(conj eq_refl eq_refl))].
Qed.
Lemma scoped_scan_index_item_path {F} scope (initial b caller:state 64 F)addr:
scope_route scan_index_route index_binding_marker scope ->code initial=guest_table ->reached Qz1d.entry_call initial scope b ->
reached scope b scan_index_bind caller ->has_word caller(strlit "addr")addr ->
exists x en finish aw i value,reached scope b account_scan_body x /\
has_word x(strlit "aw")aw /\has_word en(strlit "t")aw /\has_word en(strlit "ordinal")i /\
evaluate(item_body,en)=(Some(panSem.Return(panSem.RStruct[ValWord(n2w 1);ValWord addr;value])),finish) /\
state_frame en=state_frame x /\state_frame en=state_frame caller.
Proof.
intros Scope C Root Site Key;pose proof(path_code _ _ C _ _ Root)as Cb.
destruct(recover_scoped_route _ _ _ _ _ _ _ _ scan_index_route_checked Scope C Root Site)
as(x & X & p1 & y1 & A1 & B1 & p2 & y2 & A2 & B2 & p3 & y3 & A3 & B3 & p4 & y4 & A4 & B4 & p5 & y5 & A5 & B5 & Id & End).
change(Some scan_item_seq=Some p1)in A1;injection A1 as <-.
change(Some scan_item_if=Some p2)in A2;injection A2 as <-.
change(Some scan_item_yes=Some p3)in A3;injection A3 as <-.
change(Some scan_item_post=Some p4)in A4;injection A4 as <-.
change(Some scan_index_bind=Some p5)in A5;injection A5 as <-;subst y5.
change(child_run(Dec(strlit "post")One(RField 2(Var Local(strlit "s")))scan_index_bind)y4 scan_index_bind caller)in B5;inversion B5;subst.
change(child_run(Dec(strlit "addr")One(RField 1(Var Local(strlit "s")))scan_item_post)y3 scan_item_post y4)in B4;inversion B4;subst.
change(child_run(If scan_guard scan_item_yes panLang.Skip)y2 scan_item_yes y3)in B3;inversion B3;subst.
lazymatch type of B2 with child_run _ ?st _ ?en=>change(child_run(Seq scan_item_if scan_advance)st scan_item_if en)in B2 end;inversion B2;subst.
rewrite scan_item_entry_shape in B1;inversion B1;subst.
- match goal with H:Qz7e.entry_call _ _ _ _ _ _ |- _=>destruct H as(vs & Args & Look & Tick);
unfold lookup_code in Look;rewrite (path_code _ _ Cb _ _ X),item_decl in Look;
destruct(_ && _)%bool in Look;discriminate Look end.
- destruct(scan_item_arguments x _ _ _ (path_code _ _ Cb _ _ X) H11)as(-> & aw & i & Aw & T & I).
change(Some val0=Some(ValWord addr))in Key;injection Key as ->.
destruct(item_result_fields _ _ _ H13)as[Empty|(key & value & Fields)].
+ rewrite Empty in H9;cbn[scan_guard eval set_var set_locals locals empty_item]in H9;rewrite FLOOKUP_UPDATE in H9.
injection H9 as <-;discriminate H4.
+ rewrite Fields in H7;cbn[eval set_var set_locals locals]in H7;rewrite FLOOKUP_UPDATE in H7;injection H7 as ->.
exists x,(set_locals ls(dec_clock x)),u,aw,i,value;split;[exact X|split;[exact Aw|split;[exact T|split;[exact I|split;[now rewrite <-Fields|]]]]].
split;[reflexivity|].
exact(eq_sym(read_only_observation (fun st:state 64 F=>st)(fun _=>false) ltac:(intros f Bad;discriminate Bad) item_body eq_refl (set_locals ls(dec_clock x)) u _ (path_code _ _ Cb _ _ X) H13)).
Qed.
End Qz1507.

Module Qz1508.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import Qzd62.
Import Qz1435 Qzd65 Qz9fd Qzc2d Qz9f7 Qz67b Qz183 Qz162 Qz46 Qzd64 Qzd63 Qz889 Qzc30 Qz6b3 Qzd66 Qz6b0 Qz6b5 Qzd76 Qzd6a Qzdb Qz17 Qz1d Qz7e Qz19d Qz1a3 Qz50 Qz2ff Qz1 Qz4b Qz3 Qz5 Qz2f5 Qz942 Qz992.
Import Qz149f.
Open Scope N_scope.
Local Abbreviation union_body := (function_body guestFn_htab_union_into).
Import alignment.
Import Qzde7 Qzd60.
Import Qz1436 Qz13e2 ProtectedGlobal Qz70 Qz1499 Qz143f Qz39b.
Import Qza4 Qz14fc.
Import Qz14ea Qz149f.
Lemma prior_item_after_key_write {F}(item entry now:state 64 F)bs pl rows n bo arr tx log builder aw (buf:word 64):
state_frame item=state_frame entry ->memaddrs entry=memaddrs now ->
gas_cell entry tx 16=Word aw ->w2n tx+72<=dimword 64 ->builder_buffer_binding builder buf ->w2n buf+64<=w2n tx ->
unchanged_around_bytes entry now(w2n buf)64 ->scoped_prior_item item now bs pl rows n bo arr tx log builder aw.
Proof.
intros Frame Dom Field Fit Lo Hi Same.
destruct(active_key_region bs pl rows n log bo arr builder tx buf Lo Hi)as(base & size & Cover & Bl & Bh).
assert(Region:plus_tx_record(active_regions bs pl rows n log bo arr builder tx)tx base size)by(left;exact Cover).
split;[change(memaddrs(state_frame item)=memaddrs now);rewrite Frame;exact Dom|split].
- unfold gas_cell in *;rewrite Same;[exact Field|right;rewrite frame_slot_offset by lia;lia].
- intros hp old fresh r B T Gr In _ b len a Seg Bound.
assert(Member:List.In r(old++fresh))by(apply in_or_app;auto).
destruct(proj1 Gr r Member)as(_ & Apart);pose proof(Apart _ _ _ _ Region Seg)as Away.
change(memory(state_frame item)a=memory now a);rewrite Frame;change(memory entry a=memory now a);symmetry;apply Same.
unfold contained_word in Bound;unfold segment_apart in Away;lia.
Qed.
End Qz1508.

Module Qz1509.
Import Base.
Import words.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Qz50 Qz123 Qz51 Qz52 Qz7e Qz3 Qz5.
Open Scope N_scope.
Import Qz19d.
Import Qz659.
Import Ast.
Import Qz65a Qz2f4.
Import string.
Import Qz65b Qz65d Qz5f7.
Import Qz654 Qz31f Qz320 Qz65c Qz1.
Import Qz660 Qz4be Qz46c Qz1d.
Local Abbreviation item_body := (function_body guestFn_htab_item).
Import Qz661 Qz146a Qz5f6 Qz662.
Import Qz1505 Qz942 Qz146c Qz9dc Qz431 Qz183 Qz1437 Qz65c.
Definition account_item_marker(p:prog 64):=match p with
|DecCall _ _ f [Var Local k;_] _=>bool_decide(f=strlit "htab_item" /\k=strlit "aw")|_=>false end.
Definition builder_family:=Eval vm_compute in call_closure 5000 [] [strlit "update_builder_from_tx"].
Definition builder_children f:=negb(bool_decide(f=strlit "update_builder_from_tx")) &&existsb(fun k=>bool_decide(k=f))builder_family.
Example aw_protected:
forallb(excluded_entry account_item_marker builder_children)(functions guestAst)=true /\
local_path_check(strlit "aw")builder_children account_scan_region=true /\account_item_marker account_scan_body=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma scan_decl_step {F}(s x:state 64 F)k sh e q:
reached(Dec k sh e q)s account_scan_body x ->exists v,eval s e=Some v /\reached q(set_var k v s)account_scan_body x.
Proof.
intros R;destruct(reach_first _ _ _ _ R)as[(Bad & _)|(p & u & Edge & Tail)];[discriminate Bad|inversion Edge;subst;eauto].
Qed.
Theorem captured_account_write_table {F}(b x:state 64 F)tx aw:
code b=guest_table ->FLOOKUP(globals b)(strlit "ts")=Some(ValWord tx) ->leaf_table_slot b tx 16 aw ->
reached builder_incorporation_call b account_scan_body x ->has_word x(strlit "aw")aw.
Proof.
intros C Ts Slot R;destruct(reach_first _ _ _ _ R)as[(Bad & _)|(p & u & Edge & Tail)];[discriminate Bad|].
change(child_run(panLang.Call(Some(None,None))(strlit "update_builder_from_tx")[])b p u)in Edge;inversion Edge;subst.
match goal with H:Qz7e.entry_call _ _ _ _ _ _ |- _=>destruct H as(vs & Args & Look & Tick);change(Some []=Some vs)in Args;injection Args as <-;
unfold lookup_code in Look;rewrite C,builder_decl in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look] end.
change(reached builder_program(set_locals FEMPTY(dec_clock b))account_scan_body x)in Tail.
rewrite builder_entry_shape in Tail;destruct(scan_decl_step _ _ _ _ _ _ Tail)as(idx & Read & Rest).
unfold builder_after_index in Rest;destruct(scan_decl_step _ _ _ _ _ _ Rest)as(v & LoadedValue & Path).
lazymatch type of LoadedValue with eval ?st _ =Some v=>change(eval st(field_load "ts" 16)=Some v)in LoadedValue;rewrite(field_load_value st "ts" tx 16 aw Ts Slot)in LoadedValue end;injection LoadedValue as <-.
destruct aw_protected as(Closed & PathOK & Mark).
unfold has_word;lazymatch type of Path with reached _ ?st _ _=>rewrite(checked_local_at_site _ _ _ _ st Closed C PathOK _ _ Path Mark);reflexivity end.
Qed.
End Qz1509.

Module Qz150a.
Import Base.
Import words.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Qz50 Qz123 Qz51 Qz52 Qz7e Qz3 Qz5.
Open Scope N_scope.
Import Qz19d.
Import Qz659.
Import Ast.
Import Qz65a Qz2f4.
Import string.
Import Qz65b Qz65d Qz5f7.
Import Qz654 Qz31f Qz320 Qz65c Qz1.
Import Qz660 Qz4be Qz46c Qz1d.
Local Abbreviation item_body := (function_body guestFn_htab_item).
Import Qz661 Qz146a Qz5f6 Qz662.
Import Qz942 Qz146c Qz9dc Qz431 Qz183 Qz1437 Qz65c.
Import Qz1509 Qz1505 Qz1507.
Local Abbreviation loop := (While outer_guard account_scan_body).
Local Abbreviation closed := (excludes_site account_item_marker builder_children).
Example account_tail_closed:closed scan_item_seq=true /\ closed storage_outer_tail=true /\ builder_children(strlit "htab_item")=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma account_body_child_closed {F}(s t:state 64 F)p:
code s=guest_table ->child_run account_scan_body s p t ->closed p=true.
Proof.
intros C E;rewrite scan_item_entry_shape in E;inversion E;subst.
- eapply excluded_body;[exact(proj1 aw_protected)|exact C|eassumption|exact(proj2(proj2 account_tail_closed))].
- exact(proj1 account_tail_closed).
Qed.
End Qz150a.

Module Qz150b.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import Qzd62.
Import Qz1435 Qzd65 Qz9fd Qzc2d Qz9f7 Qz67b Qz183 Qz162 Qz46 Qzd64 Qzd63 Qz889 Qzc30 Qz6b3 Qzd66 Qz6b0 Qz6b5 Qzd76 Qzd6a Qzdb Qz17 Qz1d Qz7e Qz19d Qz1a3 Qz50 Qz2ff Qz1 Qz4b Qz3 Qz5 Qz2f5 Qz942 Qz992.
Open Scope N_scope.
Local Abbreviation union_body := (function_body guestFn_htab_union_into).
Import Qz66d Qzd75 Qzd82 Qz993 Qzd74.
Local Abbreviation setter:=(function_body guestFn_htab_set).
Import Qz14eb Qzdfa Qz994 Qz143f.
Import SourceSemantics.
Import Qz14f8 Qze63 Qz1440 Qz14fa Qzcfa Qz9b7 Qzd0d Qzd19 Qz60f Qz436 Qz9e3 Qz22 Qz9ff.
Local Abbreviation index_body:=(function_body guestFn_idx_start_account).
Import Qz437 Qz14a0 Qz14fb Qz14fc Qz13e6 Qz1458 Qz9b7.
Import Qz1506 Qz1507 Qz1505 Qz1508 Qz1c8 Qz5f6 Qz146a Qz70 Qz13e5.
Import Qz1509 Qz150a Qz661 Qz2f4 Qz431.
Example iteration_index_scope:scope_route scan_index_route index_binding_marker account_scan_body.
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma iteration_no_reentry {F}(x y:state 64 F):
code x=guest_table ->reached account_scan_body x account_scan_body y ->y=x.
Proof.
intros C At;destruct(reach_first _ _ _ _ At)as[(_ & <-)|(p & u & Edge & Tail)];[reflexivity|].
pose proof(account_body_child_closed x u p C Edge)as Closed.
pose proof(excluded_reach _ _ (proj1 aw_protected) p u account_scan_body y
(path_code _ _ C _ _ (reached_child _ _ _ _ _ _ (reached_root _ _) Edge)) Closed Tail)as Bad;discriminate Bad.
Qed.
Import Qz149f.
Theorem scoped_iteration_item_operand {F}(initial b en u:state 64 F)bs pl rows n bo arr tx log builder buf:
mapped initial ->reached Qz1d.entry_call initial account_scan_body b ->reached account_scan_body b index_body en ->
(forall aw,has_word b(strlit "aw")aw ->gas_cell b tx 16=Word aw) ->FLOOKUP(globals en)builder_key=Some(ValWord buf) ->
builder_buffer_binding builder buf ->w2n buf+64<=w2n tx ->w2n tx+72<=dimword 64 ->
reached index_body en(builder_read_bind false)u ->exists item finish aw i addr value,
has_word u(strlit "addr")addr /\scoped_prior_item item u bs pl rows n bo arr tx log builder aw /\
has_word item(strlit "t")aw /\has_word item(strlit "ordinal")i /\
evaluate(function_body guestFn_htab_item,item)=(Some(panSem.Return(panSem.RStruct[ValWord(n2w 1);ValWord addr;value])),finish).
Proof.
intros M Root At Write KB Lo Hi Fit Site.
destruct(scoped_account_index_caller account_scan_body initial b en eq_refl eq_refl (proj1 M) Root At)as(caller & addr & Call & In & Arg & Entry).
destruct(scoped_scan_index_item_path account_scan_body initial b caller addr iteration_index_scope (proj1 M) Root Call In)
as(x & item & finish & aw & i & value & X & Aw & T & I & Item & Orig & Exit).
pose proof(iteration_no_reentry b x (path_code _ _ (proj1 M) _ _ Root) X)as ->.
destruct(reached_account_miss_frame initial en u buf addr (proj1 M)(reached_trans _ _ _ _ _ _ Root At) Site KB Arg
ltac:(pose proof(w2n_lt tx);lia))as(Key & Keep).
assert(Slot:gas_cell en tx 16=Word aw).
{ change(gas_cell(state_frame en)tx 16=Word aw);rewrite Entry,<-Exit,Orig;exact(Write aw Aw). }
exists item,finish,aw,i,addr,value;split;[exact Key|split;[|exact(conj T(conj I Item))]].
apply(prior_item_after_key_write item en u bs pl rows n bo arr tx log builder aw buf);try assumption.
- congruence.
- symmetry;exact(reached_domain _ _ _ _ Site).
Qed.
Theorem iteration_index_item_operand {F}(initial b en u:state 64 F)bs pl rows n bo arr tx log builder buf:
mapped initial ->reached Qz1d.entry_call initial account_scan_body b ->reached account_scan_body b index_body en ->
(forall aw,has_word b(strlit "aw")aw ->gas_cell b tx 16=Word aw) ->FLOOKUP(globals en)builder_key=Some(ValWord buf) ->
builder_buffer_binding builder buf ->w2n buf+64<=w2n tx ->w2n tx+72<=dimword 64 ->
reached index_body en(builder_read_bind false)u ->exists item finish aw i addr value,
has_word u(strlit "addr")addr /\prior_transaction_item item u bs pl rows n bo arr tx log builder aw /\
has_word item(strlit "t")aw /\has_word item(strlit "ordinal")i /\
evaluate(function_body guestFn_htab_item,item)=(Some(panSem.Return(panSem.RStruct[ValWord(n2w 1);ValWord addr;value])),finish).
Proof. exact(scoped_iteration_item_operand initial b en u bs pl rows n bo arr tx log builder buf). Qed.
End Qz150b.

Module Qz150c.
Import Qzd62.
Import Qz9ff.
Import Qza15.
Import Qz60f Qzb33 Qz46 Qzb34 Qzb1e.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz7e Qz19d Qz191 Qz5f9 Qz2f5 Qz5da Qz5fa Qz5f8 Qz634 Qz630 Qz5f5 Qz3a5 Qz4b8 Qz1 Qz40a Qz5d9 Qz5db ProtectedGlobal Qz6b7 Qz5f6 Qz2f4.
Open Scope N_scope.

Import Parameters.
Import Qz99a Qz99b Qz99c Qz46c Qz5f2 Qz9b3 Qz8c Qz1a2 Qz7 Qz51 Qz7f Qz17.
Import Qz1a3 Qz516 Qz46b Qz9b4 Qz9bf Qz9c8 Qz4da Qz4d9 Qz4bf Qz4be Qz1d Qz19b Qz162 Qz4b Qz31f Qz316.
Import SourceSemantics.
Import Qz2ff Qz22 Qz43a Qz9cc Qz6b5 Qz6af Qz6b1 Qz6b0 Qz183 Qz655 Qz46 Qz431 Qz1d Qz973.
Import Qz9b5 Qz9c3 Qz681.
Local Opaque guestAst guest_table.
Import Qz9c4.
Import lemmas.
Import Qz437 Qzdb Qz1 Qz63 Qz7f Qz46 Qz9e6 Qz9e5.
Import Qz9ed Qz9e4 Qz46b Qz99b Qz9e2 Qz46c Qz792 Qza00 Qz384 Qz9a8 Qz431 Qz2ff Qz1a2 Qz194 Qz51.
Import Qza09 Qza0a Qza0b Qza02.
Import Qzb18 Qzb19.
Import Qzb35 Qzb1a.
Import Qzb36 Qzb37 Qzb51 Qzb93 Qzbd0 Qzb52 Qzb90 Qzb8f Qz7fa Qza14 Qz436.
Import Qzbd1 Qzbd4.
Import Qz31c Qzc6d Qzc76 Qzc77.
Import Qzc78 Qzca2 Qzca3 Qzc98 Qz2a0.
Import Qzca4 Qzcaa Qzca8 Qzcab Qz5ea Qz8c.
Import Qzcce Qzccf Qzc9a Qzc86 Qzc83 Qz248 Qz2c8 Qz511 Qz516 Qzc6c Qz5f Qz2f5.
Import Qzcd0 Qz1c7 Qza01.
Import Qzcd3 Qzcd2 Qz29d Qzcd6 Qzcdb.
Import Qzcdc Qzd24 Qzd25 Qzd26 Qzd27 Qzd28.
Import Qzd4a Qzd48 Qzd46 Qzd4b.
Import Qzd5c Qzd5d Qzce4 Qzce6 Qzce5 Qz50.
Import Qz9ec Qzc2f.
Import Qzd5e Qzc30 Qz9fd Qzced Qzcda Qzd5f Qzd54 Qzd57.
Import Qzc2d Qz889 Qzd60 Qz5c4.
Import Qz9f7 Qz66e Qz9fc Qz66d Qz67b.
Import alignment.
Import Qzd64 Qzd63 Qzd65 Qz993.
Import Qzd66 Qzd6a Qzd75 Qz6b3.
Import Qzd82.
Import Qzde6 Qz43d Qz31f Qz31a Qz319 Qz1ad Qzc77 Qzd0d Qzd19 Qz9e3 Qz9b7 Qzd18.
Import alignment.
Import Qz14a5 Qz1444 Qz13e7 Qz1441.
Lemma index_older_frame {F}(en last:state 64 F)bs pl rows n bo arr tx log builder hp next buf:
active_block_transaction_tables en bs pl rows n bo arr tx log builder ->heap_ptr_at en hp ->
heap_ptr_at last next ->aligned 3 next ->w2n hp<=w2n next<=w2n heap_limit ->
FLOOKUP(globals last)(strlit "bs")=FLOOKUP(globals en)(strlit "bs") ->
FLOOKUP(globals last)(strlit "ts")=FLOOKUP(globals en)(strlit "ts") ->
memaddrs last=memaddrs en ->be last=be en ->
(forall x,w2n bs<=w2n x ->w2n x+8<=w2n hp ->memory last x=memory en x) ->
FLOOKUP(globals last)(builder_index_name false)=FLOOKUP(globals en)(builder_index_name false) ->
active_builder_index en bs pl rows n bo arr tx log builder buf ->active_builder_index last bs pl rows n bo arr tx log builder buf.
Proof.
intros (h & old & fresh & Ptr & Al & Hi & BsFit & TxFit & Bs & Ts & Block & Tx & Unique & Gr & Bounds) Hp H Align Span G T Dom Byte Old Name Index.
unfold heap_ptr_at in Ptr;rewrite Hp in Ptr;injection Ptr as <-.
set(owns:=plus_tx_record(withdrawal_block_regions bs pl rows n log bo arr builder tx)tx).
assert(Bo:List.Forall2(represents_block_row last bs)(block_rows++[account_index_table])old).
{ apply(transfer_table_bindings en last bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x [L E];apply Old;lia]|exact Block].
intros r InR;apply in_app_or in InR as[I|[<-|[]]];[exact(planned_offsets _ _ block_rows_checked _ I)|reflexivity]. }
assert(Tf:List.Forall2(represents_block_row last tx)tx_rows fresh).
{ apply(transfer_table_bindings en last tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x [L E];apply Old;lia]|exact Tx].
intros r InR;unfold tx_rows in InR;cbn[List.In]in InR;repeat destruct InR as[<-|InR];try contradiction;reflexivity || (vm_compute;discriminate). }
assert(Full:instance_group last next owns(old++fresh)).
{ apply(group_data_frame en last hp next _ _ Gr (proj1 Span) Dom Byte).
intros r b len a R Sg [L E];destruct(proj1 Gr r R)as(Ready & Apart).
destruct(instance_span en hp r b len Ready Sg)as(Lo & End).
assert(ApartPrefix:segment_apart(n2w 88)(w2n bs+80-88)b len).
{ apply Apart;[left;unfold withdrawal_block_regions;right;right;right;right;right;auto|exact Sg]. }
unfold segment_apart in ApartPrefix;change(w2n(n2w 88:word 64))with 88 in ApartPrefix;destruct ApartPrefix;apply Old;try lia.
destruct Ready as(BaseR & _);unfold sourceBase in BaseR;lia. }
intros h xs ys P B' T' Gr';unfold heap_ptr_at in P;rewrite H in P;injection P as <-.
destruct(record_groups_agree last next next bs tx _ _ old fresh xs ys _ _ Bo Tf Full B' T' Gr')as(<- & <-).
destruct(Index hp old fresh Hp Block Tx Gr)as(r & Global & Width & Order & Ready & Apart & Scratch).
exists r;split;[now rewrite Name|split;[exact Width|split;[exact Order|split;[|auto]]]].
pose proof Ready as(L & W & Wide & Content);split;[exact L|split;[exact W|split;[exact Wide|]]].
refine(table_contents_frame en last hp next _ _ _ (table_lanes r) _ Content (proj1 Span) W eq_refl Dom Byte _).
intros b len x Seg [Cell End];pose proof(instance_span en hp r b len Ready Seg).
pose proof(Apart (n2w 88)(w2n bs+80-88)b len (or_introl(conj eq_refl eq_refl)) Seg)as Away.
unfold segment_apart in Away;change(w2n(n2w 88:word 64))with 88 in Away;unfold sourceBase in L;apply Old;lia.
Qed.
End Qz150c.

Module Qz150d.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import Qz1435 Qzd65 Qz9fd Qzc2d Qz9f7 Qz67b Qz183 Qz162 Qz46 Qzd64 Qzd63 Qz889 Qzc30 Qz6b3 Qzd66 Qz6b0 Qz6b5 Qzd76 Qzd6a Qzdb Qz17 Qz1d Qz7e Qz19d Qz1a3 Qz50 Qz2ff Qz1 Qz4b Qz3 Qz5 Qz2f5 Qz942 Qz992.
Open Scope N_scope.
Local Abbreviation union_body := (function_body guestFn_htab_union_into).
Import alignment.
Import Qzde7 Qzd60.
Definition active_record_cells (bs tx:word 64)(members:list table_instance)(x:word 64):=
contained_word bs 80 x \/contained_word tx 72 x \/exists r b len,List.In r members /\instance_segments r b len /\contained_word b len x.
Import Qz1444.
Lemma sparse_frame_row_lists {F}(en last:state 64 F)bs tx hp next owns old fresh xs ys:
w2n bs+80<=w2n hp ->w2n tx+72<=w2n hp ->w2n hp<=w2n next ->
List.Forall2(represents_block_row en bs)(block_rows++[account_index_table])old ->
List.Forall2(represents_block_row en tx)tx_rows fresh ->instance_group en hp owns(old++fresh) ->
memaddrs last=memaddrs en ->be last=be en ->
(forall x,active_record_cells bs tx(old++fresh)x ->memory last x=memory en x) ->
List.Forall2(represents_block_row last bs)(block_rows++[account_index_table])xs ->
List.Forall2(represents_block_row last tx)tx_rows ys ->instance_group last next owns(xs++ys) ->
old=xs /\fresh=ys.
Proof.
intros BsFit TxFit Grow Block Tx Gr Dom Byte Old Bo Tf Full.
refine(record_groups_agree last next next bs tx _ _ old fresh xs ys owns owns _ _ _ Bo Tf Full).
- apply(transfer_table_bindings en last bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x In;apply Old;left;exact In]|exact Block].
intros r InR;apply in_app_or in InR as[I|[<-|[]]];[exact(planned_offsets _ _ block_rows_checked _ I)|reflexivity].
- apply(transfer_table_bindings en last tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x In;apply Old;right;left;exact In]|exact Tx].
intros r InR;unfold tx_rows in InR;cbn[List.In]in InR;repeat destruct InR as[<-|InR];try contradiction;reflexivity || (vm_compute;discriminate).
- apply(group_data_frame en last hp next _ _ Gr Grow Dom Byte).
intros r b len a R Sg Cell;apply Old;right;right;exists r,b,len;auto.
Qed.
End Qz150d.

Module Qz150e.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import Qz1435 Qzd65 Qz9fd Qzc2d Qz9f7 Qz67b Qz183 Qz162 Qz46 Qzd64 Qzd63 Qz889 Qzc30 Qz6b3 Qzd66 Qz6b0 Qz6b5 Qzd76 Qzd6a Qzdb Qz17 Qz1d Qz7e Qz19d Qz1a3 Qz50 Qz2ff Qz1 Qz4b Qz3 Qz5 Qz2f5 Qz942 Qz992.
Import Qz149f.
Open Scope N_scope.
Local Abbreviation union_body := (function_body guestFn_htab_union_into).
Import alignment.
Import Qzde7 Qzd60.
Import Qz1436 Qz13e2 ProtectedGlobal Qz70 Qz1499 Qz143f Qz39b.
Import Qz14a5 Qz150d Qz13e7.
Import Qzdf9 Qz9ec Qz9f2 Qza4 Qze6f.
Theorem storage_key_index_frame {F}(s t:state 64 F)bs pl rows n bo arr tx log builder keybuf:
let buf:=block_key_address bs in
w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->w2n buf+64<=w2n arr+128 ->
active_block_transaction_tables s bs pl rows n bo arr tx log builder ->
active_builder_index s bs pl rows n bo arr tx log builder keybuf ->
globals t=globals s ->memaddrs t=memaddrs s ->be t=be s ->unchanged_around_bytes s t(w2n buf)52 ->
active_builder_index t bs pl rows n bo arr tx log builder keybuf.
Proof.
intros buf Low Hi Early Group Index Globals D Byte Around.
destruct Group as(hp & old & fresh & H & A & Max & BL & TL & _ & _ & B & T & _ & Gr & Bounds).
destruct(Index hp old fresh H B T Gr)as(r & Name & Width & Order & Ready & Apart & Scratch).
pose proof(Qzdf9.active_key_region bs pl rows n bo arr tx log builder)as Region.
intros h xs ys Ph B' T' Gr';unfold heap_ptr_at in Ph;rewrite Globals,H in Ph;injection Ph as <-.
assert(Keep:forall x,active_record_cells bs tx(old++fresh)x ->memory t x=memory s x).
{ intros a [Bound|[Bound|(q & b & len & R & Seg & Cell)]];apply Around.
- unfold contained_word in Bound;lia.
- unfold contained_word in Bound;lia.
- pose proof(proj2(proj1 Gr q R) _ _ _ _ Region Seg);unfold segment_apart,buf in *;unfold contained_word in Cell;lia. }
destruct(sparse_frame_row_lists s t bs tx hp hp _ old fresh xs ys ltac:(lia) TL (N.le_refl _) B T Gr D Byte Keep B' T' Gr')as(<- & <-).
exists r;split;[now rewrite Globals|split;[exact Width|split;[exact Order|split;[|auto]]]].
pose proof Ready as(L & W & Wide & Content);split;[exact L|split;[exact W|split;[exact Wide|]]].
refine(table_contents_frame s t hp hp _ _ _ (table_lanes r) _ Content (N.le_refl _) W eq_refl D Byte _).
intros b len x Seg Cell;apply Around;pose proof(instance_span s hp r b len Ready Seg);unfold contained_word in Cell;right;lia.
Qed.
End Qz150e.

Module Qz150f.
Import Qzd62.
Import Qz9ff.
Import Qza15.
Import Qz60f Qzb33 Qz46 Qzb34 Qzb1e.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz7e Qz19d Qz191 Qz5f9 Qz2f5 Qz5da Qz5fa Qz5f8 Qz634 Qz630 Qz5f5 Qz3a5 Qz4b8 Qz1 Qz40a Qz5d9 Qz5db ProtectedGlobal Qz6b7 Qz5f6 Qz2f4.
Open Scope N_scope.

Import Parameters.
Import Qz99a Qz99b Qz99c Qz46c Qz5f2 Qz9b3 Qz8c Qz1a2 Qz7 Qz51 Qz7f Qz17.
Import Qz1a3 Qz516 Qz46b Qz9b4 Qz9bf Qz9c8 Qz4da Qz4d9 Qz4bf Qz4be Qz1d Qz19b Qz162 Qz4b Qz31f Qz316.
Import SourceSemantics.
Import Qz2ff Qz22 Qz43a Qz9cc Qz6b5 Qz6af Qz6b1 Qz6b0 Qz183 Qz655 Qz46 Qz431 Qz1d Qz973.
Import Qz9b5 Qz9c3 Qz681.
Local Opaque guestAst guest_table.
Import Qz9c4.
Import lemmas.
Import Qz437 Qzdb Qz1 Qz63 Qz7f Qz46 Qz9e6 Qz9e5.
Import Qz9ed Qz9e4 Qz46b Qz99b Qz9e2 Qz46c Qz792 Qza00 Qz384 Qz9a8 Qz431 Qz2ff Qz1a2 Qz194 Qz51.
Import Qza09 Qza0a Qza0b Qza02.
Import Qzb18 Qzb19.
Import Qzb35 Qzb1a.
Import Qzb36 Qzb37 Qzb51 Qzb93 Qzbd0 Qzb52 Qzb90 Qzb8f Qz7fa Qza14 Qz436.
Import Qzbd1 Qzbd4.
Import Qz31c Qzc6d Qzc76 Qzc77.
Import Qzc78 Qzca2 Qzca3 Qzc98 Qz2a0.
Import Qzca4 Qzcaa Qzca8 Qzcab Qz5ea Qz8c.
Import Qzcce Qzccf Qzc9a Qzc86 Qzc83 Qz248 Qz2c8 Qz511 Qz516 Qzc6c Qz5f Qz2f5.
Import Qzcd0 Qz1c7 Qza01.
Import Qzcd3 Qzcd2 Qz29d Qzcd6 Qzcdb.
Import Qzcdc Qzd24 Qzd25 Qzd26 Qzd27 Qzd28.
Import Qzd4a Qzd48 Qzd46 Qzd4b.
Import Qzd5c Qzd5d Qzce4 Qzce6 Qzce5 Qz50.
Import Qz9ec Qzc2f.
Import Qzd5e Qzc30 Qz9fd Qzced Qzcda Qzd5f Qzd54 Qzd57.
Import Qzc2d Qz889 Qzd60 Qz5c4.
Import Qz9f7 Qz66e Qz9fc Qz66d Qz67b.
Import alignment.
Import Qzd64 Qzd63 Qzd65 Qz993.
Import Qzd66 Qzd6a Qzd75 Qz6b3.
Import Qzd76.
Import Qz14a5 Qz14ee Qz1444 Qz14a4 Qz13e7.
Theorem index_across_peer_record_set {F}(s t:state 64 F) bs pl rows n bo arr tx log builder (in_block:bool) row tab key value ret buf:
let owns:=plus_tx_record(withdrawal_block_regions bs pl rows n log bo arr builder tx)tx in
active_block_transaction_tables s bs pl rows n bo arr tx log builder ->List.In row (if in_block then block_rows++[account_index_table] else tx_rows) ->
gas_cell s (if in_block then bs else tx)(record_offset row)=Word tab ->mapped s ->has_word s(strlit "t")tab ->has_word s(strlit "key")key ->has_word s(strlit "value")value ->
w2n key+record_key_size row<=dimword 64 ->
(forall hp old fresh,List.Forall2(represents_block_row s bs)(block_rows++[account_index_table])old ->
List.Forall2(represents_block_row s tx)tx_rows fresh ->instance_group s hp owns(old++fresh) ->
forall a,query_words key(record_key_size row)a ->exists b len,(owns b len \/exists q,List.In q(old++fresh) /\table_address q<>tab /\instance_segments q b len) /\contained_word b len a) ->
active_builder_index s bs pl rows n bo arr tx log builder buf ->
evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
active_builder_index t bs pl rows n bo arr tx log builder buf.
Proof.
intros owns G Member Slot M T K V Fit Query Index Run.
destruct G as(hp & old & fresh & H & Al & Limit & BsFit & TxFit & Bs & Ts & B & Y & ND & Gr & Bounds).
destruct(Index hp old fresh H B Y Gr)as(r & Name & Width & Order & Ready & Apart & Scratch).
assert(Extra:forall h,heap_ptr_at s h ->forall b len,instance_segments r b len ->88<=w2n b /\24<=len /\w2n b+len<=w2n h).
{ intros h P;unfold heap_ptr_at in P;rewrite H in P;injection P as <-;destruct Ready as(L & _ & Wide & Content);exact(table_contents_segments s hp _ _ _ _ Content L Wide). }
assert(Sep:forall h xs ys,heap_ptr_at s h ->List.Forall2(represents_block_row s bs)(block_rows++[account_index_table])xs ->
List.Forall2(represents_block_row s tx)tx_rows ys ->instance_group s h owns(xs++ys) ->
forall item,List.In item(xs++ys) ->apart_from(instance_segments r)item).
{ intros h xs ys P B' Y' Gr' item In;destruct(record_groups_agree s hp h bs tx _ _ old fresh xs ys _ _ B Y Gr B' Y' Gr')as(<- & <-).
apply apart_instances;intros b len c k Seg Sr;exact(Apart b len c k (or_intror(or_intror(ex_intro _ item(conj In Seg)))) Sr). }
assert(Orig:active_block_transaction_tables s bs pl rows n bo arr tx log builder)by(exists hp,old,fresh;tauto).
destruct(framed_peer_record_set s t bs pl rows n bo arr tx log builder in_block row tab key value ret (instance_segments r)
Orig Member Slot M T K V Fit Query Extra Sep Run)as(top & os & fs & P & Align & Hi & Bo & Tf & Full & Grow & Keep).
intros h xs ys P' B' T' Gr';unfold heap_ptr_at in P';rewrite P in P';injection P' as <-.
destruct(record_groups_agree t top top bs tx _ _ os fs xs ys _ _ Bo Tf Full B' T' Gr')as(<- & <-).
exists r;split.
- rewrite(run_keeps_key _ _ (proj1 fill_preserves_builder_index) (function_body guestFn_htab_set,s)(proj1 M) eq_refl _ _ Run);exact Name.
- split;[exact Width|split;[exact Order|split]].
+ destruct Ready as(L & W & Wide & Content);split;[exact L|split;[exact W|split;[exact Wide|]]].
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Endian & _).
refine(table_contents_frame s t hp top _ _ _ (table_lanes r) _ Content (Grow hp H) W eq_refl Dom _ _).
* assumption.
* intros b len x Seg Cell;exact(Keep b len x (or_intror Seg) Cell).
+ split;[|exact Scratch];intros b len c k Own Seg.
destruct Own as[Pfx|[Tx|(q & In & Sq)]].
* exact(Apart b len c k (or_introl Pfx) Seg).
* exact(Apart b len c k (or_intror(or_introl Tx)) Seg).
* destruct(proj2(proj1 Full q In)c k b len (or_intror Seg) Sq);unfold segment_apart;auto.
Qed.

Theorem index_across_record_set {F}(s t:state 64 F) bs pl rows n bo arr tx log builder (in_block:bool) row tab key value ret buf:
let owns:=plus_tx_record(withdrawal_block_regions bs pl rows n log bo arr builder tx)tx in
active_block_transaction_tables s bs pl rows n bo arr tx log builder ->List.In row (if in_block then block_rows++[account_index_table] else tx_rows) ->
gas_cell s (if in_block then bs else tx)(record_offset row)=Word tab ->mapped s ->has_word s(strlit "t")tab ->has_word s(strlit "key")key ->has_word s(strlit "value")value ->
w2n key+record_key_size row<=dimword 64 ->
(forall a,query_words key(record_key_size row)a ->exists b len,owns b len /\contained_word b len a) ->
active_builder_index s bs pl rows n bo arr tx log builder buf ->
evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
active_builder_index t bs pl rows n bo arr tx log builder buf.
Proof.
intros owns G Member Slot M T K V Fit Query Index Run.
refine(index_across_peer_record_set s t bs pl rows n bo arr tx log builder in_block row tab key value ret buf G Member Slot M T K V Fit _ Index Run).
intros hp old fresh B Y Gr a Q;destruct(Query a Q)as(b & len & O & C);exists b,len;auto.
Qed.
End Qz150f.

Module Qz1510.
Import Qzd62.
Import Qz9ff.
Import Qza15.
Import Qz60f Qzb33 Qz46 Qzb34 Qzb1e.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz7e Qz19d Qz191 Qz5f9 Qz2f5 Qz5da Qz5fa Qz5f8 Qz634 Qz630 Qz5f5 Qz3a5 Qz4b8 Qz1 Qz40a Qz5d9 Qz5db ProtectedGlobal Qz6b7 Qz5f6 Qz2f4.
Open Scope N_scope.

Import Parameters.
Import Qz99a Qz99b Qz99c Qz46c Qz5f2 Qz9b3 Qz8c Qz1a2 Qz7 Qz51 Qz7f Qz17.
Import Qz1a3 Qz516 Qz46b Qz9b4 Qz9bf Qz9c8 Qz4da Qz4d9 Qz4bf Qz4be Qz1d Qz19b Qz162 Qz4b Qz31f Qz316.
Import SourceSemantics.
Import Qz2ff Qz22 Qz43a Qz9cc Qz6b5 Qz6af Qz6b1 Qz6b0 Qz183 Qz655 Qz46 Qz431 Qz1d Qz973.
Import Qz9b5 Qz9c3 Qz681.
Local Opaque guestAst guest_table.
Import Qz9c4.
Import lemmas.
Import Qz437 Qzdb Qz1 Qz63 Qz7f Qz46 Qz9e6 Qz9e5.
Import Qz9ed Qz9e4 Qz46b Qz99b Qz9e2 Qz46c Qz792 Qza00 Qz384 Qz9a8 Qz431 Qz2ff Qz1a2 Qz194 Qz51.
Import Qza09 Qza0a Qza0b Qza02.
Import Qzb18 Qzb19.
Import Qzb35 Qzb1a.
Import Qzb36 Qzb37 Qzb51 Qzb93 Qzbd0 Qzb52 Qzb90 Qzb8f Qz7fa Qza14 Qz436.
Import Qzbd1 Qzbd4.
Import Qz31c Qzc6d Qzc76 Qzc77.
Import Qzc78 Qzca2 Qzca3 Qzc98 Qz2a0.
Import Qzca4 Qzcaa Qzca8 Qzcab Qz5ea Qz8c.
Import Qzcce Qzccf Qzc9a Qzc86 Qzc83 Qz248 Qz2c8 Qz511 Qz516 Qzc6c Qz5f Qz2f5.
Import Qzcd0 Qz1c7 Qza01.
Import Qzcd3 Qzcd2 Qz29d Qzcd6 Qzcdb.
Import Qzcdc Qzd24 Qzd25 Qzd26 Qzd27 Qzd28.
Import Qzd4a Qzd48 Qzd46 Qzd4b.
Import Qzd5c Qzd5d Qzce4 Qzce6 Qzce5 Qz50.
Import Qz9ec Qzc2f.
Import Qzd5e Qzc30 Qz9fd Qzced Qzcda Qzd5f Qzd54 Qzd57.
Import Qzc2d Qz889 Qzd60 Qz5c4.
Import Qz9f7 Qz66e Qz9fc Qz66d Qz67b.
Import alignment.
Import Qzd64 Qzd63 Qzd65 Qz993.
Import Qzd66 Qzd6a Qzd75 Qz6b3.
Import Qzd82.
Import Qzdf9 Qz9ec.
Import alignment.
Import Qz150f Qz14a5.
Lemma mark_indexed_code_key {F}(s t:state 64 F) bs pl rows n bo arr tx log builder keybuf:
mapped s ->active_block_transaction_tables s bs pl rows n bo arr tx log builder ->
active_builder_index s bs pl rows n bo arr tx log builder keybuf ->
let addr:=block_key_address bs in w2n addr+64<=dimword 64 ->has_word s(strlit "k")addr ->evaluate(mark_read_call 40 "k",s)=(None,t) ->
active_builder_index t bs pl rows n bo arr tx log builder keybuf.
Proof.
intros M G Index addr FitKey Addr Run;pose proof G as(hp & old & fresh & H & Al & End & BsFit & TxFit & Bs & Ts & Block & Tx & Unique & Gr & Bounds).
set(row:=Build_record_table 40 52 56 8).
assert(Member:List.In row tx_rows)by(unfold row,tx_rows;cbn[List.In];tauto).
destruct(row_binding_member s tx tx_rows fresh row Tx Member)as(pre & item & post & _ & (Slot & _)).
destruct(returning_mark_read s t 40 "k" tx (table_address item)addr (proj1 M) Ts Slot Addr Run)
as(en & fin & rv & T & K & V & Entry & Body & Exit).
assert(Ge:active_block_transaction_tables en bs pl rows n bo arr tx log builder)
by(change(active_block_transaction_tables(state_frame en)bs pl rows n bo arr tx log builder);rewrite Entry;exact G).
assert(Se:gas_cell en tx(record_offset row)=Word(table_address item))
by(change(gas_cell(state_frame en)tx(record_offset row)=Word(table_address item));rewrite Entry;exact(proj2 Slot)).
assert(Me:mapped en)by(change(mapped(state_frame en));rewrite Entry;exact M).
assert(Fit:w2n bs+80<=dimword 64)by(pose proof(w2n_lt tx);lia).
assert(Covered:forall a,query_words addr(record_key_size row)a ->exists b len,plus_tx_record(withdrawal_block_regions bs pl rows n log bo arr builder tx)tx b len /\contained_word b len a).
{ intros cell(j & J & ->);change(j<52)in J;exists addr,64;split;[apply active_key_region|].
unfold contained_word;rewrite(query_cell_address addr 52 j ltac:(lia) J).
assert(A:aligned 3 addr)by(apply aligned_align);apply aligned_w2n in A;change(w2n addr mod 8=0)in A.
pose proof(N.div_mod(w2n addr)8 ltac:(discriminate));lia. }
assert(Ie:active_builder_index en bs pl rows n bo arr tx log builder keybuf)by(change(active_builder_index(state_frame en)bs pl rows n bo arr tx log builder keybuf);rewrite Entry;exact Index).
change(active_builder_index(state_frame t)bs pl rows n bo arr tx log builder keybuf);rewrite Exit.
exact(index_across_record_set en fin bs pl rows n bo arr tx log builder false row (table_address item) addr (n2w 1) rv keybuf Ge Member Se Me T K V ltac:(change(w2n addr+52<=dimword 64);lia) Covered Ie Body).
Qed.
End Qz1510.

Module Qz1511.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz7e Qz1d Qz17 Qz993 Qz6af Qz6b0 Qz681 Qz52c Qz162 Qz4b Qz50 Qz183 Qz1 Qz67b Qz67d Qz46 Qzdb.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qz655 Qz5c5 Qz525 Qz67a Qz5ce Qz64b Qz649 Qz5c4.
Import Qz17c Qz161 Qz972 Qz973 Qz4c Qz5c9 Qz5cd Qz5c7 Qz186 Qz562.
Import lemmas.
Import Qz684 Qz2a0 Qz3a7 Qz63 Qz163 Qz5c7.
Import panLang.
Import Qz994 Qz67d Qz66d Qz2f5 Qz974.
Import Parameters.
Import alignment.
Import Qz4d2 Qz4be Qz9b6 Qz9b7 Qz9b8 Qz4d1 Qz889.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import Qz9c3 Qz67b Qz67a.
Import Qz159 Qz1a2 Qzcfd Qzae8 Qz464 Qz51 Qz19d Qz2ff Qz17e Qzae6 Qz4d0 Qz196 Qza12.
Local Abbreviation getcode:=(function_body guestFn_get_code).
Import Qzcfe Qz9f2 Qza4.
Import Qzd0a Qzd04.
Import Qze6d Qzb06.
Import Qze6e.
Import Qzde7 Qzdf9 Qze6f Qzd6a Qz9ec.
Import Qz14a5 Qz150c Qz150e Qz1510 Qze70.
Lemma index_same_data {F}(s t:state 64 F)bs pl rows n bo arr tx log builder keybuf:
active_block_transaction_tables s bs pl rows n bo arr tx log builder ->
active_builder_index s bs pl rows n bo arr tx log builder keybuf ->memory_globals t=memory_globals s ->memaddrs t=memaddrs s ->be t=be s ->
active_builder_index t bs pl rows n bo arr tx log builder keybuf.
Proof.
intros G Index Data Dom Byte;pose proof G as(hp & old & fresh & Ptr & Al & Hi & _).
pose proof(f_equal snd Data:globals t=globals s)as Gl.
apply(index_older_frame s t bs pl rows n bo arr tx log builder hp hp keybuf);try assumption;try lia;try now rewrite Gl.
- unfold heap_ptr_at;rewrite Gl;exact Ptr.
- intros;now rewrite(f_equal fst Data:memory t=memory s).
Qed.
Theorem indexed_code_return {F}(s t:state 64 F)bs pl rows n bo arr tx log builder ret keybuf:
let buf:=block_key_address bs in mapped s ->active_block_transaction_tables s bs pl rows n bo arr tx log builder ->
active_builder_index s bs pl rows n bo arr tx log builder keybuf ->w2n buf+64<=w2n arr+128 ->
FLOOKUP(globals s)(strlit "sk_buf")=Some(ValWord buf) ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->
evaluate(getcode,s)=(Some(panSem.Return ret),t) ->active_builder_index t bs pl rows n bo arr tx log builder keybuf.
Proof.
intros buf M G Index Early Buf Lo Floor Run.
pose proof(proj1(evaluate_invariants _ _ _ _ Run))as Dom.
pose proof(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Run))))as Byte.
destruct(reached_read_prefix _ (arithmetic_reader_sound 8) _ _ _ (proj1 get_code_read_prefix) s t ret (proj1 M) Run)
as[Data|(en & last & At & Body & Before & Final)].
- exact(index_same_data s t bs pl rows n bo arr tx log builder keybuf G Index Data Dom Byte).
- pose proof(path_mapped _ _ _ _ M At)as Me.
assert(De:memaddrs en=memaddrs s)by(rewrite(proj2 Me);exact(eq_sym(proj2 M))).
assert(Be:be en=be s).
{ clear -At;induction At;[reflexivity|];rewrite <-IHAt;destruct H;try reflexivity;try match goal with E:evaluate(_,_) = (_,_) |- _=>exact(proj1(proj2(proj2(evaluate_invariants _ _ _ _ E))))end. }
pose proof(active_same_data s en bs pl rows n bo arr tx log builder G Before De Be)as Ge0.
pose proof(index_same_data s en bs pl rows n bo arr tx log builder keybuf G Index Before De Be)as Ie.
rewrite(proj1 code_insert_suffix)in Body.
destruct(returned_bind_state _ _ _ _ _ _ _ _ Body)as(vs & b & ls & rt & val & z & last' & A & L & Make & Tail & Close).
destruct(shaped_one val (returning_bind_shape _ _ _ _ _ _ _ _ _ _ _ _ _ Body A L Make))as[key ->].
assert(Fn:FLOOKUP guest_table(strlit "sk_make")=Some([(strlit "addr",One);(strlit "key",One)],(function_body guestFn_sk_make,One)))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ (proj1 Me) Fn L)as ->.
pose proof(f_equal snd Before:globals en=globals s)as Ge.
lazymatch type of Make with evaluate(_,?entry)=_=>
assert(Sk:FLOOKUP(globals entry)(strlit "sk_buf")=Some(ValWord buf))by(change(FLOOKUP(globals en)(strlit "sk_buf")=Some(ValWord buf));rewrite Ge;exact Buf);
pose proof(storage_key_result entry z buf (ValWord key)(proj1 Me) Sk ltac:(pose proof(w2n_lt tx);lia) Make)as Id;assert(EqualKey:key=buf)by(now injection Id);
destruct(storage_key_range entry z buf (ValWord key)(proj1 Me) Sk ltac:(pose proof(w2n_lt tx);lia) Make)as(Gz & Around);
pose proof(active_storage_key_frame entry z bs pl rows n bo arr tx log builder Ge0 Lo Floor Gz (proj1(evaluate_invariants _ _ _ _ Make)) (proj1(proj2(proj2(evaluate_invariants _ _ _ _ Make)))) Around)as Gz0;
pose proof(storage_key_index_frame entry z bs pl rows n bo arr tx log builder keybuf Lo Floor Early Ge0 Ie Gz (proj1(evaluate_invariants _ _ _ _ Make))(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Make)))) Around)as Iz end.
lazymatch type of Tail with evaluate(_,?bound)=_=>set(u:=bound)in * end.
destruct(returning_sequence (mark_read_call 40 "k") _ _ _ _ eq_refl Tail)as(mid & Write & Last).
assert(Mu:mapped u)by exact(mapped_preserved _ _ _ _ Make Me).
assert(Key:has_word u(strlit "k")buf)by(rewrite <-EqualKey;unfold u;apply bind_same).
destruct(mark_active_code_key u mid bs pl rows n bo arr tx log builder Mu Gz0 ltac:(change(w2n buf+64<=dimword 64);pose proof(w2n_lt tx);lia) Key Write)as(Gm & _).
pose proof(mark_indexed_code_key u mid bs pl rows n bo arr tx log builder keybuf Mu Gz0 Iz ltac:(change(w2n buf+64<=dimword 64);pose proof(w2n_lt tx);lia) Key Write)as Im.
pose proof(mapped_preserved _ _ _ _ Write Mu)as Mm;pose proof(mapped_preserved _ _ _ _ Run M)as Mt.
pose proof(arithmetic_read_only_sound _ (arithmetic_reader_sound 8) after_code_insert (proj2 code_insert_suffix) _ _ _ (proj1 Mm) Last)as LastData.
assert(All:memory_globals t=memory_globals mid)by(rewrite Final,Close;exact LastData).
pose proof(f_equal fst All:memory t=memory mid)as Mem;pose proof(f_equal snd All:globals t=globals mid)as Gl.
apply(index_same_data mid t bs pl rows n bo arr tx log builder keybuf Gm Im All);[now rewrite(proj2 Mt),(proj2 Mm)|].
pose proof(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Write))))as Bm;pose proof(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Make))))as Bz.
rewrite Byte,Bm;change(be s=be z);rewrite Bz;exact(eq_sym Be).
Qed.
End Qz1511.

Module Qz1512.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import Qz1d Qz5 Qz3 Qz7e Qz19d Qz1501 Qzced Qzd74 Qz1502 Qz9ec Qzd6a Qz143f Qz149b Qzdb Qz17 Qz4b Qz22 Qz2ff Qz1a3.
Open Scope N_scope.

Import Classical.
Import Qz1500 Qz1503 Qze70 Qz148f Qz148e Qz5f7 Qz5f5.
Import Qz5f6 Qzd6a Qz143f.


Import Qz1511 Qz14a5.
Theorem indexed_get_code_change input ctxt s0 k body en bo arr idx w pl rows n builder cell pins b u z val buf:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1d.entry_call start (function_body guestFn_process_withdrawals)body ->
reached (function_body guestFn_process_withdrawals)body system_incorporate_call en ->withdrawal_tables en bo arr idx w ->
88<=w2n cell ->w2n cell+8<=w2n(w_bs w) ->map fst pins=[24;32;48] ->
reached system_incorporate_call en builder_incorporation_call b ->
reached builder_incorporation_call b (function_body guestFn_get_code)u ->
evaluate(function_body guestFn_get_code,u)=(Some(panSem.Return val),z) ->
active_block_transaction_tables u (w_bs w)pl rows n bo arr(w_ts w)(w_log w)builder ->pinned_sources u(w_ts w)pins ->active_builder_index u (w_bs w)pl rows n bo arr(w_ts w)(w_log w)builder buf ->
active_block_transaction_tables z (w_bs w)pl rows n bo arr(w_ts w)(w_log w)builder /\active_builder_index z (w_bs w)pl rows n bo arr(w_ts w)(w_log w)builder buf /\
(forall a,pinned_word (w_ts w)cell pins a ->memory z a=memory u a).
Proof.
intros D start Root ToMerge W Low High Offsets Build FromBuild Run Group Pin Index.
pose proof(reached_trans _ _ _ _ _ _ Build FromBuild)as Site.
pose proof(reached_trans _ _ _ _ _ _ ToMerge Site)as At.
assert(M:mapped u)by(refine(path_mapped _ _ _ _ _ (reached_trans _ _ _ _ _ _ Root At));split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
destruct(withdrawal_key_at_merge en bo arr idx w W (initialized_withdrawal_key_address input ctxt s0 k body _ en D Root ToMerge))as(Id & Lo & Hi).
destruct(initialized_withdrawal_key_address input ctxt s0 k body _ u D Root At)as(bs & Bs & Key).
pose proof Group as(h & old & fresh & _ & _ & _ & _ & _ & B & _);rewrite B in Bs;injection Bs as <-.
split;[exact(active_code_return u z _ pl rows n bo arr _ _ builder val M Group Key Lo Hi Run)|].
split;[|refine(active_withdrawal_code_words u z _ pl rows n bo arr _ _ builder cell pins val M Group Key Lo Hi Low High Offsets _ Run);intros off tab I;exact(proj2(proj1(Pin off tab I)))].
refine(indexed_code_return u z _ pl rows n bo arr _ _ builder val buf M Group Index _ Key Lo Hi Run).
pose proof W as(hp & aa & dd & ee & _ & _ & _ & _ & _ & _ & _ & _ & _ & KeyEnd & LogEnd & OutEnd & _);rewrite <-Id;lia.
Qed.
End Qz1512.

Module Qz1513.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz7e Qz1d Qz17 Qz993 Qz6af Qz6b0 Qz681 Qz52c Qz162 Qz4b Qz50 Qz183 Qz1 Qz67b Qz67d Qz46 Qzdb.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qz655 Qz5c5 Qz525 Qz67a Qz5ce Qz64b Qz649 Qz5c4.
Import Qz17c Qz161 Qz972 Qz973 Qz4c Qz5c9 Qz5cd Qz5c7 Qz186 Qz562.
Import lemmas.
Import Qz684 Qz2a0 Qz3a7 Qz63 Qz163 Qz5c7.
Import panLang.
Import Qz994 Qz67d Qz66d Qz2f5 Qz974.
Import Parameters.
Import alignment.
Import Qz4d2 Qz4be Qz9b6 Qz9b7 Qz9b8 Qz4d1 Qz889.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import Qz9c3 Qz67b Qz67a.
Import Qz159 Qz1a2 Qzcfd Qzae8 Qz464 Qz51 Qz19d Qz2ff Qz17e Qzae6 Qz4d0 Qz196 Qza12.
Local Abbreviation getcode:=(function_body guestFn_get_code).
Import Qzcfe Qz9f2 Qza4.
Import Qzd0a Qzd04.
Import Qze6d Qzb06.
Import Qze6e.
Import Qzde7 Qzdf9 Qze6f Qzd6a Qz9ec.
Import Qz14a5 Qz150c Qz150e Qz1510 Qze70.
Import Qz14ef Qz14e3 Qz14be Qz14d5 Qz1425 Qz1430 Qzc2c.
Theorem get_code_storage_key_transition {F}(s t:state 64 F)buf rv:
mapped s ->FLOOKUP(globals s)(strlit "sk_buf")=Some(ValWord buf) ->w2n buf+52<=dimword 64 ->
evaluate(getcode,s)=(Some(panSem.Return rv),t) ->
(memory_globals t=memory_globals s /\memaddrs t=memaddrs s /\be t=be s) \/
exists u mid,
reached getcode s (mark_read_call 40 "k")u /\has_word u(strlit "k")buf /\
globals u=globals s /\memaddrs u=memaddrs s /\be u=be s /\unchanged_around_bytes s u(w2n buf)52 /\
evaluate(mark_read_call 40 "k",u)=(None,mid) /\
memory_globals t=memory_globals mid /\memaddrs t=memaddrs mid /\be t=be mid.
Proof.
intros M Sk Fit Run.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
destruct(reached_read_prefix _ (arithmetic_reader_sound 8) _ _ _ (proj1 get_code_read_prefix) s t rv (proj1 M) Run)as[Data|(en & last & At & Body & Before & Final)].
- left;exact(conj Data(conj Dom Byte)).
- pose proof(path_mapped _ _ _ _ M At)as Me.
assert(De:memaddrs en=memaddrs s)by(rewrite(proj2 Me);exact(eq_sym(proj2 M))).
assert(Be:be en=be s)by(exact(Qz1425.reached_byte_order _ _ _ _ At)).
rewrite(proj1 code_insert_suffix)in Body,At.
destruct(binding_returns_with_clock _ _ _ _ _ _ _ _ _ _ At Body)as(vs & b & ls & rt & val & z & last' & A & L & AtMake & Make & Here & Tail & Close & Tick).
destruct(shaped_one val (returning_bind_shape _ _ _ _ _ _ _ _ _ _ _ _ _ Body A L Make))as[key ->].
assert(Fn:FLOOKUP guest_table(strlit "sk_make")=Some([(strlit "addr",One);(strlit "key",One)],(function_body guestFn_sk_make,One)))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ (proj1 Me) Fn L)as ->.
pose proof(f_equal snd Before:globals en=globals s)as Ge.
lazymatch type of Make with evaluate(_,?entry)=_=>set(mk:=entry)in * end.
assert(Sk':FLOOKUP(globals mk)(strlit "sk_buf")=Some(ValWord buf))by(change(FLOOKUP(globals en)(strlit "sk_buf")=Some(ValWord buf));rewrite Ge;exact Sk).
pose proof(storage_key_result mk z buf (ValWord key)(proj1 Me) Sk' Fit Make)as Id;injection Id as ->.
lazymatch type of Tail with evaluate(_,?st)=_=>set(u:=st)in * end.
destruct(returning_sequence (mark_read_call 40 "k") _ _ _ _ eq_refl Tail)as(mid & Write & Last).
assert(Key:has_word u(strlit "k")buf)by(apply bind_same).
pose proof(reached_child _ _ _ _ _ _ Here (seq_left_run _ _ _))as Visit.
destruct(storage_key_range mk z buf _ (proj1 Me) Sk' Fit Make)as(Gz & Around).
assert(Gl:globals u=globals s)by(change(globals z=globals s);rewrite Gz;exact Ge).
assert(Du:memaddrs u=memaddrs s)by(change(memaddrs z=memaddrs s);rewrite(proj1(evaluate_invariants _ _ _ _ Make));exact De).
assert(Bu:be u=be s)by(change(be z=be s);rewrite(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Make))));exact Be).
assert(Read:unchanged_around_bytes s u(w2n buf)52)by(intros a O;change(memory z a=memory s a);rewrite(Around a O);change(memory en a=memory s a);rewrite(f_equal fst Before:memory en=memory s);reflexivity).
pose proof(mapped_preserved _ _ _ _ Write (mapped_preserved _ _ _ _ Make Me))as Mm;pose proof(mapped_preserved _ _ _ _ Run M)as Mt.
pose proof(arithmetic_read_only_sound _ (arithmetic_reader_sound 8) after_code_insert (proj2 code_insert_suffix) _ _ _ (proj1 Mm) Last)as LastData.
assert(All:memory_globals t=memory_globals mid).
{ rewrite Final;change(memory_globals(state_frame last)=memory_globals mid);rewrite Close;exact LastData. }
assert(SameDom:memaddrs t=memaddrs mid)by(now rewrite(proj2 Mt),(proj2 Mm)).
assert(SameByte:be t=be mid).
{ pose proof(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Write))))as Bm.
pose proof(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Make))))as Bz.
rewrite Byte,Bm;change(be s=be z);rewrite Bz;exact(eq_sym Be). }
right;exists u,mid.
exact(conj Visit(conj Key(conj Gl(conj Du(conj Bu(conj Read(conj Write(conj All(conj SameDom SameByte))))))))).
Qed.

Theorem catalog_get_code {F}(s t:state 64 F)hp tab segments records zones buf rv
(preserved:state 64 F->word64->(word64->N->Prop)->Prop):
mapped s ->catalog_directory s hp tab segments records zones ->FLOOKUP(globals s)(strlit "sk_buf")=Some(ValWord buf) ->w2n buf+52<=dimword 64 ->
covers_list_region segments buf 52 ->outside_catalog records zones buf 52 ->
preserved s hp segments ->
(forall x y h rs,w2n hp<=w2n h ->memory_globals y=memory_globals x ->memaddrs y=memaddrs x ->be y=be x ->preserved x h rs ->preserved y h rs) ->
(forall u mid,reached getcode s (mark_read_call 40 "k")u ->has_word u(strlit "k")buf ->catalog_directory u hp tab segments records zones ->globals u=globals s ->memaddrs u=memaddrs s ->be u=be s ->unchanged_around_bytes s u(w2n buf)52 ->
evaluate(mark_read_call 40 "k",u)=(None,mid) ->exists stop more,w2n hp<=w2n stop /\directory_growth hp segments records zones more records zones /\catalog_directory mid stop tab more records zones /\preserved mid stop more) ->
evaluate(getcode,s)=(Some(panSem.Return rv),t) ->
exists stop more,w2n hp<=w2n stop /\directory_growth hp segments records zones more records zones /\catalog_directory t stop tab more records zones /\preserved t stop more.
Proof.
intros M Dir Sk Fit Cover Away InitialPreserved Preserve Mark Run.
destruct(get_code_storage_key_transition s t buf rv M Sk Fit Run)
as[(Data & Dom & Byte)|(u & mid & At & Key & Gl & Dom & Byte & Read & Write & Final & SameDom & SameByte)].
- exists hp,segments;split;[lia|split;[apply directory_growth_refl|split]].
+ exact(catalog_directory_same_data s t hp tab segments records zones Data Dom Byte Dir).
+ exact(Preserve s t hp segments (N.le_refl _) Data Dom Byte InitialPreserved).
- pose proof(catalog_directory_storage_key_frame s u hp tab segments records zones buf M Dir Gl Dom Byte Read Cover Away)as D.
destruct(Mark u mid At Key D Gl Dom Byte Read Write)as(stop & more & Grow & Progress & After & Marked).
exists stop,more;split;[exact Grow|split;[exact Progress|split]].
+ exact(catalog_directory_same_data mid t stop tab more records zones Final SameDom SameByte After).
+ exact(Preserve mid t stop more Grow Final SameDom SameByte Marked).
Qed.
End Qz1513.

Module Qz1514.
Import Qz9ff.
Import Qza15.
Import Qz60f Qzb33 Qz46 Qzb34 Qzb1e.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz7e Qz19d Qz191 Qz5f9 Qz2f5 Qz5da Qz5fa Qz5f8 Qz634 Qz630 Qz5f5 Qz3a5 Qz4b8 Qz1 Qz40a Qz5d9 Qz5db ProtectedGlobal Qz6b7 Qz5f6 Qz2f4.
Open Scope N_scope.

Import Parameters.
Import Qz99a Qz99b Qz99c Qz46c Qz5f2 Qz9b3 Qz8c Qz1a2 Qz7 Qz51 Qz7f Qz17.
Import Qz1a3 Qz516 Qz46b Qz9b4 Qz9bf Qz9c8 Qz4da Qz4d9 Qz4bf Qz4be Qz1d Qz19b Qz162 Qz4b Qz31f Qz316.
Import SourceSemantics.
Import Qz2ff Qz22 Qz43a Qz9cc Qz6b5 Qz6af Qz6b1 Qz6b0 Qz183 Qz655 Qz46 Qz431 Qz1d Qz973.
Import Qz9b5 Qz9c3 Qz681.
Local Opaque guestAst guest_table.
Import Qz9c4.
Import lemmas.
Import Qz437 Qzdb Qz1 Qz63 Qz7f Qz46 Qz9e6 Qz9e5.
Import Qz9ed Qz9e4 Qz46b Qz99b Qz9e2 Qz46c Qz792 Qza00 Qz384 Qz9a8 Qz431 Qz2ff Qz1a2 Qz194 Qz51.
Import Qza09 Qza0a Qza0b Qza02.
Import Qzb18 Qzb19.
Import Qzb35 Qzb1a.
Import Qzb36 Qzb37 Qzb51 Qzb93 Qzbd0 Qzb52 Qzb90 Qzb8f Qz7fa Qza14 Qz436.
Import Qzbd1 Qzbd4.
Import Qz31c Qzc6d Qzc76 Qzc77.
Import Qzc78 Qzca2 Qzca3 Qzc98 Qz2a0.
Import Qzca4 Qzcaa Qzca8 Qzcab Qz5ea Qz8c.
Import Qzcce Qzccf Qzc9a Qzc86 Qzc83 Qz248 Qz2c8 Qz511 Qz516 Qzc6c Qz5f Qz2f5.
Import Qzcd0 Qz1c7 Qza01.
Import Qzcd3 Qzcd2 Qz29d Qzcd6 Qzcdb.
Import Qzcdc Qzd24 Qzd25 Qzd26 Qzd27 Qzd28.
Import Qzd4a Qzd48 Qzd46 Qzd4b.
Import Qzd5c Qzd5d Qzce4 Qzce6 Qzce5 Qz50.
Import Qz9ec Qzc2f.
Import Qzd5e Qzc30 Qz9fd Qzced Qzcda Qzd5f Qzd54 Qzd57.
Import Qzc2d Qz889 Qzd60 Qz5c4.
Import Qz9f7 Qz66e Qz9fc Qz66d Qz67b.
Import alignment.
Import Qzd64 Qzd63 Qzd65 Qz993.
Import Qzd66 Qzd6a Qzd75 Qz6b3.
Import Qzd82.
Import Qzde6 Qz43d Qz31f Qz31a Qz319 Qz1ad Qzc77 Qzd0d Qzd19 Qz9e3 Qz9b7 Qzd18.
Import alignment.
Import Qz9f2 Qza4.
Import Qzdf9 Qz14f1 Qz1444.
Import Qz14f2 Qz14d5 Qz1430.
Import Qz14be Qz14ef Qz186.
Lemma catalog_relocated_table {F}(s t:state 64 F)hp top tab segments records zones r q:
catalog_directory s hp tab segments records zones ->catalog_separates_table segments records zones r ->
instance_ready t top q ->table_address q=table_address r ->(q=r \/w2n hp<=w2n(array_keys(table_arrays_at q))) ->
catalog_separates_table(external_regions segments hp top) records zones q.
Proof.
intros Dir Sep (Base & W & Wide & Live) Addr Origin.
pose proof Dir as(P & Name & Floor & Bounds & I & [Lists Rows Cov Apart Pairs Limit]).
assert(Ext:forall b n,segments b n ->external_regions segments hp top b n)by(intros b n S;unfold external_regions;destruct(decide _);[left|];exact S).
assert(Old:forall p n,instance_segments r p n ->covers_list_region(external_regions segments hp top)p n /\outside_catalog records zones p n).
{ intros p n R;destruct(Sep p n R)as((b & len & S & L & H) & A);split;[exists b,len;auto|exact A]. }
intros b len Seg;destruct Origin as[->|Low];[exact(Old b len Seg)|].
pose proof(table_contents_segments _ _ _ _ _ _ Live Base Wide b len Seg)as(Lb & Min & End).
assert(Header:b=table_address q /\ len=88 \/w2n hp<=w2n b).
{ destruct Live as(Min' & Ak & An & Ao & E & Shape).
assert(L:exists pos,insertion_table_layout t(table_address q)(array_keys(table_arrays_at q))(array_nodes(table_arrays_at q))(array_order(table_arrays_at q))pos(table_bytes q)(table_stride q)(array_capacity(table_arrays_at q))).
{ destruct Shape as[(Lay & _)|(p & n & ((Lay & _) & _) & _)];eauto. }
destruct L as(pos & (F0 & N0 & O0) & K0 & K1 & _).
destruct Seg as[(-> & ->)|[(-> & ->)|[(-> & ->)|(-> & ->)]]];[left;auto|right;lia|right;lia|right;lia]. }
destruct Header as[(-> & ->)|Fresh];[rewrite Addr;exact(Old _ _ (or_introl(conj eq_refl eq_refl)))|].
split.
- exists hp,(w2n top-w2n hp);split;[unfold external_regions;destruct(decide _)as[Y|N];[right;auto|exfalso;lia]|lia].
- split.
+ intros ad A;destruct(Rows ad A)as(b' & n & S & L & U);specialize(Bounds b' n S);left;lia.
+ intros ad k p n A Z;pose proof(Limit ad k p n A Z);left;lia.
Qed.
End Qz1514.

Module Qz1515.
Import Qzd62.
Import Qz9ff.
Import Qza15.
Import Qz60f Qzb33 Qz46 Qzb34 Qzb1e.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz7e Qz19d Qz191 Qz5f9 Qz2f5 Qz5da Qz5fa Qz5f8 Qz634 Qz630 Qz5f5 Qz3a5 Qz4b8 Qz1 Qz40a Qz5d9 Qz5db ProtectedGlobal Qz6b7 Qz5f6 Qz2f4.
Open Scope N_scope.

Import Parameters.
Import Qz99a Qz99b Qz99c Qz46c Qz5f2 Qz9b3 Qz8c Qz1a2 Qz7 Qz51 Qz7f Qz17.
Import Qz1a3 Qz516 Qz46b Qz9b4 Qz9bf Qz9c8 Qz4da Qz4d9 Qz4bf Qz4be Qz1d Qz19b Qz162 Qz4b Qz31f Qz316.
Import SourceSemantics.
Import Qz2ff Qz22 Qz43a Qz9cc Qz6b5 Qz6af Qz6b1 Qz6b0 Qz183 Qz655 Qz46 Qz431 Qz1d Qz973.
Import Qz9b5 Qz9c3 Qz681.
Local Opaque guestAst guest_table.
Import Qz9c4.
Import lemmas.
Import Qz437 Qzdb Qz1 Qz63 Qz7f Qz46 Qz9e6 Qz9e5.
Import Qz9ed Qz9e4 Qz46b Qz99b Qz9e2 Qz46c Qz792 Qza00 Qz384 Qz9a8 Qz431 Qz2ff Qz1a2 Qz194 Qz51.
Import Qza09 Qza0a Qza0b Qza02.
Import Qzb18 Qzb19.
Import Qzb35 Qzb1a.
Import Qzb36 Qzb37 Qzb51 Qzb93 Qzbd0 Qzb52 Qzb90 Qzb8f Qz7fa Qza14 Qz436.
Import Qzbd1 Qzbd4.
Import Qz31c Qzc6d Qzc76 Qzc77.
Import Qzc78 Qzca2 Qzca3 Qzc98 Qz2a0.
Import Qzca4 Qzcaa Qzca8 Qzcab Qz5ea Qz8c.
Import Qzcce Qzccf Qzc9a Qzc86 Qzc83 Qz248 Qz2c8 Qz511 Qz516 Qzc6c Qz5f Qz2f5.
Import Qzcd0 Qz1c7 Qza01.
Import Qzcd3 Qzcd2 Qz29d Qzcd6 Qzcdb.
Import Qzcdc Qzd24 Qzd25 Qzd26 Qzd27 Qzd28.
Import Qzd4a Qzd48 Qzd46 Qzd4b.
Import Qzd5c Qzd5d Qzce4 Qzce6 Qzce5 Qz50.
Import Qz9ec Qzc2f.
Import Qzd5e Qzc30 Qz9fd Qzced Qzcda Qzd5f Qzd54 Qzd57.
Import Qzc2d Qz889 Qzd60 Qz5c4.
Import Qz9f7 Qz66e Qz9fc Qz66d Qz67b.
Import alignment.
Import Qzd64 Qzd63 Qzd65 Qz993.
Import Qzd66 Qzd6a Qzd75 Qz6b3.
Import Qzd76.
Import Qz14ee Qz14e8 Qz14e7 Qz14e3 Qz14be Qz14d5 Qz14ef Qz1431 Qz1427 Qz13e5 Qz2f5 Qz1429 Qz1430.
Import Qz14f1 Qz1514 Qz14f2.
Import Qz14f0 Qz1444.
Theorem catalog_owned_record_set_snapshot {F}(s t:state 64 F)hp directory segments records zones bs pl rows n bo arr tx log builder (in_block:bool) row tab key value ret (external:word 64->N->Prop):
let owns:=plus_tx_record(withdrawal_block_regions bs pl rows n log bo arr builder tx)tx in
catalog_directory s hp directory segments records zones ->
active_block_transaction_tables s bs pl rows n bo arr tx log builder ->List.In row (if in_block then block_rows++[account_index_table] else tx_rows) ->
gas_cell s (if in_block then bs else tx)(record_offset row)=Word tab ->mapped s ->has_word s(strlit "t")tab ->has_word s(strlit "key")key ->has_word s(strlit "value")value ->
w2n key+record_key_size row<=dimword 64 ->
(forall h old fresh,List.Forall2(represents_block_row s bs)(block_rows++[account_index_table])old ->List.Forall2(represents_block_row s tx)tx_rows fresh ->instance_group s h owns(old++fresh) ->
forall a,query_words key(record_key_size row)a ->exists b len,(owns b len \/external b len \/exists q,List.In q(old++fresh) /\table_address q<>tab /\instance_segments q b len) /\contained_word b len a) ->
(forall b len,external b len ->88<=w2n b /\24<=len /\w2n b+len<=w2n hp) ->
(forall h old fresh,heap_ptr_at s h ->List.Forall2(represents_block_row s bs)(block_rows++[account_index_table])old ->
List.Forall2(represents_block_row s tx)tx_rows fresh ->instance_group s h owns(old++fresh) ->
forall item,List.In item(old++fresh) ->apart_from external item) ->
(forall old fresh,List.Forall2(represents_block_row s bs)(block_rows++[account_index_table])old ->List.Forall2(represents_block_row s tx)tx_rows fresh ->instance_group s hp owns(old++fresh) ->
forall item,List.In item(old++fresh) ->catalog_separates_table segments records zones item) ->
evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
exists top more,w2n hp<=w2n top /\directory_growth hp segments records zones more records zones /\catalog_directory t top directory more records zones /\catalog_table_snapshot t top bs pl rows n bo arr tx log builder more records zones /\
(forall r,account_write_member s bs pl rows n bo arr tx log builder r ->table_address r<>tab ->account_write_member t bs pl rows n bo arr tx log builder r) /\
(forall b len a,external b len ->contained_word b len a ->memory t a=memory s a) /\
(forall b len a,directory_read_piece s hp directory segments records zones b len ->
contained_word b len a ->memory t a=memory s a).
Proof.
intros owns Dir G Member Slot M T K V Fit Query BoundsExternal ApartExternal Sep Run;pose proof Dir as(P & _).
destruct(catalog_owned_record_set_provenance s t hp directory segments records zones bs pl rows n bo arr tx log builder in_block row tab key value ret external Dir G Member Slot M T K V Fit Query BoundsExternal ApartExternal Sep Run)
as(top & Grow & Progress & Final & os & fs & Bl & Tx & Group & Origin & Field & _ & Keep & KeepDirectory).
exists top,(external_regions segments hp top);split;[exact Grow|split;[exact Progress|split;[exact Final|split]]].
2:{ split;[|exact(conj Keep KeepDirectory)].
intros r Present Diff;destruct Present as(SlotR & h & xs & ys & X & Y & Gr & In).
pose proof G as(base & old & fresh & Ptr & _ & _ & _ & _ & _ & _ & B & Y' & _ & Canon & _).
unfold heap_ptr_at in Ptr;rewrite P in Ptr;injection Ptr as <-.
destruct(record_groups_agree s hp h bs tx _ _ old fresh xs ys _ _ B Y' Canon X Y Gr)as(<- & <-).
exact(account_write_member_at_slot t top bs pl rows n bo arr tx log builder os fs r Bl Tx Group
(proj2(Origin old fresh B Y' Canon)r (in_or_app _ _ _ (or_intror In)) Diff) ltac:(congruence)). }
exists os,fs;split;[exact Bl|split;[exact Tx|split;[exact Group|]]].
destruct G as(h & old & fresh & H & Al & High & BsFit & TxFit & Bs & Ts & B & Y & ND & Before & Bounds).
unfold heap_ptr_at in H;rewrite P in H;injection H as <-.
intros q In;destruct(proj1(Origin old fresh B Y Before)q In)as(r & R & Addr & Loc).
exact(catalog_relocated_table s t hp top directory segments records zones r q Dir (Sep old fresh B Y Before r R)(proj1(proj1 Group q In)) Addr Loc).
Qed.

Theorem catalog_record_set_snapshot {F}(s t:state 64 F)hp directory segments records zones bs pl rows n bo arr tx log builder (in_block:bool) row tab key value ret:
let owns:=plus_tx_record(withdrawal_block_regions bs pl rows n log bo arr builder tx)tx in
catalog_directory s hp directory segments records zones ->
active_block_transaction_tables s bs pl rows n bo arr tx log builder ->List.In row (if in_block then block_rows++[account_index_table] else tx_rows) ->
gas_cell s (if in_block then bs else tx)(record_offset row)=Word tab ->mapped s ->has_word s(strlit "t")tab ->has_word s(strlit "key")key ->has_word s(strlit "value")value ->
w2n key+record_key_size row<=dimword 64 ->
(forall h old fresh,List.Forall2(represents_block_row s bs)(block_rows++[account_index_table])old ->List.Forall2(represents_block_row s tx)tx_rows fresh ->instance_group s h owns(old++fresh) ->
forall a,query_words key(record_key_size row)a ->exists b len,(owns b len \/exists q,List.In q(old++fresh) /\table_address q<>tab /\instance_segments q b len) /\contained_word b len a) ->
(forall old fresh,List.Forall2(represents_block_row s bs)(block_rows++[account_index_table])old ->List.Forall2(represents_block_row s tx)tx_rows fresh ->instance_group s hp owns(old++fresh) ->
forall item,List.In item(old++fresh) ->catalog_separates_table segments records zones item) ->
evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
exists top more,w2n hp<=w2n top /\directory_growth hp segments records zones more records zones /\catalog_directory t top directory more records zones /\catalog_table_snapshot t top bs pl rows n bo arr tx log builder more records zones /\
(forall r,account_write_member s bs pl rows n bo arr tx log builder r ->table_address r<>tab ->account_write_member t bs pl rows n bo arr tx log builder r).
Proof.
intros owns Dir G Member Slot M T K V Fit Query Sep Run.
assert(ExtQuery:forall h os fs,List.Forall2(represents_block_row s bs)(block_rows++[account_index_table])os ->
List.Forall2(represents_block_row s tx)tx_rows fs ->instance_group s h owns(os++fs) ->
forall a,query_words key(record_key_size row)a ->exists b len,(owns b len \/False \/
exists q,List.In q(os++fs) /\table_address q<>tab /\instance_segments q b len) /\contained_word b len a).
{ intros h os fs X Y All a Q;destruct(Query h os fs X Y All a Q)as(b & len & R & W).
exists b,len;split;[tauto|exact W]. }
destruct(catalog_owned_record_set_snapshot s t hp directory segments records zones bs pl rows n bo arr tx log builder
in_block row tab key value ret (fun _ _=>False) Dir G Member Slot M T K V Fit ExtQuery
ltac:(intros;contradiction) ltac:(intros h os fs H X Y Gr i I b l c k FalsePiece;contradiction) Sep Run)
as(top & more & Grow & Progress & Final & Snapshot & Account & _).
exists top,more;exact(conj Grow(conj Progress(conj Final(conj Snapshot Account)))).
Qed.
End Qz1515.

Module Qz1516.
Import Qzd62.
Import Qz9ff.
Import Qza15.
Import Qz60f Qzb33 Qz46 Qzb34 Qzb1e.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz7e Qz19d Qz191 Qz5f9 Qz2f5 Qz5da Qz5fa Qz5f8 Qz634 Qz630 Qz5f5 Qz3a5 Qz4b8 Qz1 Qz40a Qz5d9 Qz5db ProtectedGlobal Qz6b7 Qz5f6 Qz2f4.
Open Scope N_scope.

Import Parameters.
Import Qz99a Qz99b Qz99c Qz46c Qz5f2 Qz9b3 Qz8c Qz1a2 Qz7 Qz51 Qz7f Qz17.
Import Qz1a3 Qz516 Qz46b Qz9b4 Qz9bf Qz9c8 Qz4da Qz4d9 Qz4bf Qz4be Qz1d Qz19b Qz162 Qz4b Qz31f Qz316.
Import SourceSemantics.
Import Qz2ff Qz22 Qz43a Qz9cc Qz6b5 Qz6af Qz6b1 Qz6b0 Qz183 Qz655 Qz46 Qz431 Qz1d Qz973.
Import Qz9b5 Qz9c3 Qz681.
Local Opaque guestAst guest_table.
Import Qz9c4.
Import lemmas.
Import Qz437 Qzdb Qz1 Qz63 Qz7f Qz46 Qz9e6 Qz9e5.
Import Qz9ed Qz9e4 Qz46b Qz99b Qz9e2 Qz46c Qz792 Qza00 Qz384 Qz9a8 Qz431 Qz2ff Qz1a2 Qz194 Qz51.
Import Qza09 Qza0a Qza0b Qza02.
Import Qzb18 Qzb19.
Import Qzb35 Qzb1a.
Import Qzb36 Qzb37 Qzb51 Qzb93 Qzbd0 Qzb52 Qzb90 Qzb8f Qz7fa Qza14 Qz436.
Import Qzbd1 Qzbd4.
Import Qz31c Qzc6d Qzc76 Qzc77.
Import Qzc78 Qzca2 Qzca3 Qzc98 Qz2a0.
Import Qzca4 Qzcaa Qzca8 Qzcab Qz5ea Qz8c.
Import Qzcce Qzccf Qzc9a Qzc86 Qzc83 Qz248 Qz2c8 Qz511 Qz516 Qzc6c Qz5f Qz2f5.
Import Qzcd0 Qz1c7 Qza01.
Import Qzcd3 Qzcd2 Qz29d Qzcd6 Qzcdb.
Import Qzcdc Qzd24 Qzd25 Qzd26 Qzd27 Qzd28.
Import Qzd4a Qzd48 Qzd46 Qzd4b.
Import Qzd5c Qzd5d Qzce4 Qzce6 Qzce5 Qz50.
Import Qz9ec Qzc2f.
Import Qzd5e Qzc30 Qz9fd Qzced Qzcda Qzd5f Qzd54 Qzd57.
Import Qzc2d Qz889 Qzd60 Qz5c4.
Import Qz9f7 Qz66e Qz9fc Qz66d Qz67b.
Import alignment.
Import Qzd64 Qzd63 Qzd65 Qz993.
Import Qzd66 Qzd6a Qzd75 Qz6b3.
Import Qzd82.
Import Qzdf9 Qz9ec.
Import alignment.
Import Qz14e3 Qz14be Qz14d5 Qz14f1 Qz14f2 Qz1444 Qz1515.
Import Qz14f0 Qzefa.
Theorem catalog_code_mark {F}(s t:state 64 F)hp tab segments records zones bs pl rows n bo arr tx log builder:
mapped s ->catalog_directory s hp tab segments records zones ->active_block_transaction_tables s bs pl rows n bo arr tx log builder ->
catalog_table_snapshot s hp bs pl rows n bo arr tx log builder segments records zones ->
let addr:=block_key_address bs in w2n addr+64<=dimword 64 ->has_word s(strlit "k")addr ->evaluate(mark_read_call 40 "k",s)=(None,t) ->
exists top more,w2n hp<=w2n top /\directory_growth hp segments records zones more records zones /\catalog_directory t top tab more records zones /\catalog_table_snapshot t top bs pl rows n bo arr tx log builder more records zones /\retains_account_write s t bs pl rows n bo arr tx log builder.
Proof.
intros M Dir G Snapshot addr FitKey Addr Run;pose proof Dir as(P & Name & Floor & DB & I & Cat).
pose proof G as(h & old & fresh & H & Al & End & BsFit & TxFit & Bs & Ts & Block & Tx & Unique & Gr & Bounds).
unfold heap_ptr_at in H;rewrite P in H;injection H as <-.
set(row:=Build_record_table 40 52 56 8).
assert(Member:List.In row tx_rows)by(unfold row,tx_rows;cbn[List.In];tauto).
destruct(row_binding_member s tx tx_rows fresh row Tx Member)as(pre & item & post & Cut & (Slot & Width & _)).
destruct(returning_mark_read s t 40 "k" tx (table_address item)addr (proj1 M) Ts Slot Addr Run)
as(en & fin & rv & T & K & V & Entry & Body & Exit).
assert(Ge:active_block_transaction_tables en bs pl rows n bo arr tx log builder)
by(change(active_block_transaction_tables(state_frame en)bs pl rows n bo arr tx log builder);rewrite Entry;exact G).
assert(Se:gas_cell en tx(record_offset row)=Word(table_address item))
by(change(gas_cell(state_frame en)tx(record_offset row)=Word(table_address item));rewrite Entry;exact(proj2 Slot)).
assert(Me:mapped en)by(change(mapped(state_frame en));rewrite Entry;exact M).
assert(Fit:w2n bs+80<=dimword 64)by(pose proof(w2n_lt tx);lia).
assert(Covered:forall a,query_words addr(record_key_size row)a ->exists b len,plus_tx_record(withdrawal_block_regions bs pl rows n log bo arr builder tx)tx b len /\contained_word b len a).
{ intros cell(j & J & ->);change(j<52)in J;exists addr,64;split;[apply active_key_region|].
unfold contained_word;rewrite(query_cell_address addr 52 j ltac:(lia) J).
assert(A:aligned 3 addr)by(apply aligned_align);apply aligned_w2n in A;change(w2n addr mod 8=0)in A.
pose proof(N.div_mod(w2n addr)8 ltac:(discriminate));lia. }
assert(D:catalog_directory en hp tab segments records zones)by(exact(catalog_directory_same_frame s en hp tab segments records zones Entry Dir)).
assert(Snap:catalog_table_snapshot en hp bs pl rows n bo arr tx log builder segments records zones).
{ change(catalog_table_snapshot(state_frame en)hp bs pl rows n bo arr tx log builder segments records zones);rewrite Entry;exact Snapshot. }
destruct(Snap)as(os & fs & B & Y & Group & Sep).
destruct(catalog_record_set_snapshot en fin hp tab segments records zones bs pl rows n bo arr tx log builder false row (table_address item) addr (n2w 1) rv D Ge Member Se Me T K V ltac:(change(w2n addr+52<=dimword 64);lia)
ltac:(intros h xs ys B' Y' Gr' a Q;destruct(Covered a Q)as(b & len & R & C);exists b,len;auto)
ltac:(intros xs ys B' Y' Gr';destruct(record_groups_agree en hp hp bs tx _ _ os fs xs ys _ _ B Y Group B' Y' Gr')as(<- & <-);exact Sep) Body)
as(top & more & Grow & Progress & Final & Tables & Retains).
exists top,more;split;[exact Grow|split;[exact Progress|split;[exact(catalog_directory_same_frame fin t top tab more records zones Exit Final)|split]]].
- change(catalog_table_snapshot(state_frame t)top bs pl rows n bo arr tx log builder more records zones);rewrite Exit;exact Tables.
- intros r Present;change(account_write_member(state_frame t)bs pl rows n bo arr tx log builder r);rewrite Exit.
apply Retains.
+ change(account_write_member(state_frame en)bs pl rows n bo arr tx log builder r);rewrite Entry;exact Present.
+ intro E.
pose proof(account_write_member_in_group s hp bs pl rows n bo arr tx log builder old fresh r Present Block Tx Gr)as InR.
assert(InI:List.In item fresh)by(rewrite Cut;apply in_or_app;right;left;reflexivity).
pose proof(proj1(proj1 Gr r (in_or_app _ _ _ (or_intror InR))))as R.
pose proof(proj1(proj1 Gr item (in_or_app _ _ _ (or_intror InI))))as I'.
pose proof(reusable_address_unique s hp hp r item (fresh_instance_is_reusable s hp r R)
(fresh_instance_is_reusable s hp item I') E)as ->.
pose proof(account_write_member_width s bs pl rows n bo arr tx log builder item Present);change(table_bytes item=52)in Width;lia.
Qed.
End Qz1516.

Module Qz1517.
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
Import Qz5 Qz3 Qz1 Qz195 Qz15f Qz46 Qz4d Qz49 Qz2a0 Qz8c Qz4c Qz885 Qza4 Qz60.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Qz13da Qz131 Qz6f Qz1b.
Import Qz13db Qz50 Qz154 Qz31.
Import Qz13de Qz13df Qz7f Qzdb Qz172 Qz95b Qz39b Qz10a8 Qz17 Qz4b Qz1a3 Qz162 Qz4c Qz63.
Import Qz159 Qz13e1 Qzc2c Qz1a2 Qz7e Qz19d.
Import Qz70 Qz13e2 Qz3e Qza8 Qz2b8 Qzef3.
Import Qz13e3 Qz459 Qz684 Qz2ff.
Import Qz13e4 Qz13e5 Qz5f7 Qz47b.
Definition index_pre_reader f:=List.In f [strlit "htab_get";strlit "get_pre_tx_account";strlit "get_pre_tx_storage"].
Import Qz1457 Qz13e6.
Import Qz13e7 Qz654 Qz2f4 Qz431.
Import Qz14a2 Qz31f Qz320 Qz19d.
Local Abbreviation alloc_body:=(index_record_alloc false).
Local Abbreviation setter:=(function_body guestFn_htab_set).
Import Qz195 Qz14fd Qz8c.
Theorem builder_index_allocation_returned_setter {F}storage(s t:state 64 F)rv:
let allocation:=index_record_alloc storage in
code s=guest_table ->evaluate(allocation,s)=(Some(panSem.Return rv),t) ->
exists en fin value,reached allocation s setter en /\evaluate(setter,en)=(Some(panSem.Return value),fin) /\state_frame t=state_frame fin.
Proof.
intros allocation C Run;destruct(binding_returns_with_clock _ _ _ _ _ _ _ _ _ _ (reached_root allocation s) Run)
as(vs & alloc & ls & alloc_shape & v & mid & last & Args & Look & Enter & Get & Post & Tail & End & Clock).
lazymatch type of Tail with evaluate(_,?st)=_=>change(evaluate(index_fields storage,st)=(Some(panSem.Return rv),last))in Tail;
change(reached allocation s(index_fields storage)st)in Post end.
destruct storage;
cbn[index_fields allocated_index_fields function_body guestFn_idx_start_account
guestFn_idx_start_storage body]in Post,Tail.
all: repeat (let next:=fresh "u" in lazymatch type of Tail with evaluate(Seq ?p (Seq ?q ?rest),?st)=_=>
destruct(returning_sequence p (Seq q rest) st last rv eq_refl Tail)as(next & Step & Rest);
pose proof(reached_child _ _ _ _ _ _ Post (seq_right_run _ _ _ _ Step))as Next;
clear Tail Post Step;rename Next into Post,Rest into Tail end).
all: lazymatch type of Tail with evaluate(Seq ?call ?ret,?st)=_=>
destruct(returning_sequence call ret st last rv eq_refl Tail)as(next & Step & Return);
pose proof(reached_child _ _ _ _ _ _ Post (seq_left_run _ _ _))as Call end.
all: rewrite(return_state _ _ _ _ Return)in End.
all: destruct(returning_local_call _ _ None _ _ Step)as(p & l & rt & value & fin & E & Eval & Frame & _).
all: destruct E as(vals & A & L & Tick);rewrite(path_code _ _ C _ _ Call)in L;pose proof L as Original;lookup_merge_table_body L (function_body guestFn_htab_set).
all: eexists;exists fin,value;split;[|split;[exact Eval|exact(eq_trans End Frame)]].
all: eapply reached_child;[exact Call|eapply called_run;exists vals;split;[exact A|split;[rewrite(path_code _ _ C _ _ Call);exact Original|exact Tick]]].
Qed.
End Qz1517.

Module Qz1518.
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
Import Qz5 Qz3 Qz1 Qz195 Qz15f Qz46 Qz4d Qz49 Qz2a0 Qz8c Qz4c Qz885 Qza4 Qz60.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Qz13da Qz131 Qz6f Qz1b.
Import Qz13db Qz50 Qz154 Qz31.
Import Qz13de Qz13df Qz7f Qzdb Qz172 Qz95b Qz39b Qz10a8 Qz17 Qz4b Qz1a3 Qz162 Qz4c Qz63.
Import Qz159 Qz13e1 Qzc2c Qz1a2 Qz7e Qz19d.
Import Qz70 Qz13e2 Qz3e Qza8 Qz2b8 Qzef3.
Import Qz13e3 Qz459 Qz684 Qz2ff.
Import Qz13e4 Qz13e5 Qz5f7 Qz47b.
Definition index_pre_reader f:=List.In f [strlit "htab_get";strlit "get_pre_tx_account";strlit "get_pre_tx_storage"].
Import Qz1457 Qz13e6.
Import Qz13e7 Qz654 Qz2f4 Qz431.
Import Qz14a2 Qz31f Qz320 Qz19d.
Local Abbreviation alloc_body:=(index_record_alloc false).
Local Abbreviation setter:=(function_body guestFn_htab_set).
Import Qz65c.
Definition wrong_index_key(p:prog 64):=match p with
|Call _ f (_::Var Local k::_)|DecCall _ _ f (_::Var Local k::_) _=>named_setter f &&negb(bool_decide(k=strlit "kb"))
|Call _ f _|DecCall _ _ f _ _=>named_setter f|_=>false end.
Example fill_key_path_for storage:
local_path_check(strlit "kb")builder_fill_member (index_record_alloc storage)=true /\
forallb(excluded_entry wrong_index_key builder_fill_member)(functions guestAst)=true /\
excludes_site wrong_index_key builder_fill_member (index_record_alloc storage)=true.
Proof. destruct storage;vm_compute;repeat split;reflexivity. Qed.


Lemma index_fill_key_argument args site:
calls_here site(strlit "htab_set")args ->wrong_index_key site=false ->
exists dst tail,args=dst::Var Local(strlit "kb")::tail.
Proof.
intros Here;destruct site;cbn[calls_here]in Here;try contradiction;destruct Here as[-> ->];
destruct args as[|dst [|key tail]];try discriminate;destruct key;try discriminate;destruct v;try discriminate;
cbn[wrong_index_key named_setter];intros Eq;apply Bool.negb_false_iff in Eq;apply bool_decide_spec in Eq;subst;eauto.
Qed.
Theorem builder_allocation_setter_key {F}storage(s en:state 64 F)buf:
let allocation:=index_record_alloc storage in
code s=guest_table ->has_word s(strlit "kb")buf ->reached allocation s setter en ->has_word en(strlit "key")buf.
Proof.
intros allocation C KB At;destruct setter_incoming_checked as(Decl & Parents).
destruct(reached_incoming setter_header (fun _=>false) named_setter Decl Parents allocation s en setter C ltac:(destruct storage;reflexivity) ltac:(destruct storage;reflexivity) At eq_refl)
as(site & caller & Site & _ & [Bad|(fn & args & ls & rt & Name & Here & Enter & ->)]);[discriminate|].
unfold named_setter in Name;apply bool_decide_spec in Name;subst fn.
pose proof(excluded_reach _ _ (proj1(proj2 (fill_key_path_for storage))) _ _ _ _ C (proj2(proj2 (fill_key_path_for storage))) Site)as Ok.
destruct(index_fill_key_argument args site Here Ok)as(dst & tail & ->).
assert(Mark:fill_setter_call site=true)by(destruct site;cbn[calls_here]in Here;try contradiction;destruct Here as[-> ->];reflexivity).
pose proof(checked_local_at_site _ _ _ _ s fill_routines_no_setter C (proj1 (fill_key_path_for storage)) _ _ Site Mark)as Slot.
destruct Enter as(vs & Args & Look & Tick);rewrite(path_code _ _ C _ _ Site)in Look.
destruct(setter_lookup_words _ _ _ Look)as(tab & key & val & -> & _ & Key & _).
cbn[extra.OPT_MMAP]in Args;destruct(eval caller dst);[|discriminate Args].
change(eval caller(Var Local(strlit "kb")))with(FLOOKUP(locals caller)(strlit "kb"))in Args.
unfold has_word in KB;rewrite Slot,KB in Args;destruct(extra.OPT_MMAP(eval caller)tail);[injection Args as _ -> _|discriminate Args];exact Key.
Qed.
End Qz1518.

Module Qz1519.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3.
Import lemmas.
Import Qz1436 Qz143f Qzd66 Qz6af Qz889 Qzc30 Qz9fd Qzc2d Qz9f7 Qz46 Qz67b Qz1227 Qz6b0.
Open Scope N_scope.
Import Parameters.
Import Qzcda Qzd6c Qz13e7 Qzd63 Qz1441 Qz9fa Qzd78 Qz5c4.
Import Qz1 Qz19d Qz4b Qzd65 Qzd5f Qz17 Qz1d Qz162.
Import alignment.
Import Qz14ed Qz66d.
Theorem returning_builder_index_set_bounded_width {F}(en z:state 64 F)hp r buf val rv owns:
let protected:=with_builder_buffer owns buf in
mapped en ->heap_ptr_at en hp ->aligned 3 hp ->w2n hp<=w2n heap_limit ->
table_bytes r<=60 ->instance_ready en hp r ->apart_from protected r ->
(forall b len,protected b len ->88<=w2n b /\24<=len /\w2n b+len<=w2n hp) ->
aligned 3 buf ->w2n buf+64<=dimword 64 ->
has_word en(strlit "t")(table_address r) ->has_word en(strlit "key")buf ->has_word en(strlit "value")val ->
evaluate(function_body guestFn_htab_set,en)=(Some(panSem.Return rv),z) ->
exists top arrays,heap_ptr_at z top /\aligned 3 top /\w2n hp<=w2n top<=w2n heap_limit /\
instance_ready z top(replace_arrays r arrays) /\apart_from protected(replace_arrays r arrays) /\
(replace_arrays r arrays=r \/w2n hp<=w2n(array_keys arrays)) /\
forall b len a,protected b len ->contained_word b len a ->memory z a=memory en a.
Proof.
intros protected M H A Limit Width Ready Apart Bounds Align Fit T K V Run.
assert(Gr:instance_group en hp protected[r]).
{ split;[intros q [<-|[]];exact(conj Ready Apart)|intros q v [<-|[]] [<-|[]] Ne;congruence]. }
assert(Q:forall a,query_words buf(table_bytes r)a ->exists b len,other_segments protected ([]++[])b len /\contained_word b len a).
{ intros a KeyWord;destruct(builder_query_covered owns buf (table_bytes r) Width Align Fit a KeyWord)as(b & len & Region & In).
exists b,len;split;[left;exact Region|exact In]. }
destruct(set_group_member en z hp protected [] r [] buf val rv Gr
ltac:(constructor;[intros []|constructor]) Bounds Q ltac:(lia) H A Limit M T K V Run)
as(top & arrays & Hp & Al & Span & G & Kept).
destruct(proj1 G (replace_arrays r arrays)(or_introl eq_refl))as(New & Frame).
exists top,arrays;split;[exact Hp|split;[exact Al|split;[exact Span|split;[exact New|split;[exact Frame|split]]]]].
+ exact(group_member_array_origin en z hp top protected [] r [] arrays buf val rv Gr
ltac:(constructor;[intros []|constructor]) Bounds Q ltac:(lia) H A Limit M T K V Run G).
+ intros b len a O Cell;apply(Kept b len a);[left;exact O|exact Cell].
Qed.
End Qz1519.

Module Qz151a.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import Qz1435 Qzd65 Qz9fd Qzc2d Qz9f7 Qz67b Qz183 Qz162 Qz46 Qzd64 Qzd63 Qz889 Qzc30 Qz6b3 Qzd66 Qz6b0 Qz6b5 Qzd76 Qzd6a Qzdb Qz17 Qz1d Qz7e Qz19d Qz1a3 Qz50 Qz2ff Qz1 Qz4b Qz3 Qz5 Qz2f5 Qz942 Qz992.
Open Scope N_scope.
Local Abbreviation union_body := (function_body guestFn_htab_union_into).
Import alignment.
Import Qzde7 Qzd60.
Import Parameters.
Import Qz1436 Qz143f Qz1467 Qz5f7 Qz1490 Qz149c Qz39b Qz316 Qz5dd Qz2f5 Qz1ad Qz43d Qz31f Qz319 Qzc77 Qz31a Qz5f Qz1d Qz31c Qz436 Qz78e Qz5f6 Qzcef Qzb06 Qz2f4 Qz99a Qz5f9 Qz1460 Qz149d Qz51.
Import Qz149e Qz13e6 Qz13e7 Qz1458 Qz1499 Qz1440 Qz1227 Qzd6c Qz1457 Qz13e3.
Local Abbreviation alloc_body:=(index_record_alloc false).
Local Abbreviation setter:=(function_body guestFn_htab_set).
Import Qz1441 Qz14a0 Qz63d Qz634.
Import Qz14a1 Qz14a3 Qzdea Qzd78 Qzdf8 Qz1c8 Qz67b Qz2f5.
Import Qz14a4 Qz1517 Qz1518 Qz1519 Qzd5f Qz43b Qz5d5 Qz654.
Example index_set_heap_observer:
forallb(excluded_entry setter_header Qz43b.writer_family)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Theorem builder_index_setter_heap_range {F}storage(initial s en:state 64 F):
let allocation:=index_record_alloc storage in
mapped initial ->base_addr initial=n2w sourceBase ->reached Qz1d.entry_call initial allocation s ->
heap_in_range s ->reached allocation s setter en ->heap_in_range en.
Proof.
intros allocation M Base Root Range At.
assert(Rel:releases_in_range_from allocation s 0).
{ intros p u args body ls sh w R;exact(source_release_marks initial M Base p u args body ls sh w (reached_trans _ _ _ _ _ _ Root R)). }
refine(generic_heap_observer allocation s 0 (path_code _ _ (proj1 M) _ _ Root)
(eq_trans(path_base_address _ _ _ _ Root) Base) Rel setter_header index_set_heap_observer Range ltac:(destruct storage;reflexivity) setter en At eq_refl (N.le_0_l _)).
Qed.



Example index_allocation_keeps_destination storage :
forallb(Qz2f5.entry_ok (builder_index_name storage) builder_fill_member)(functions guestAst)=true /\
keeps_key (builder_index_name storage) builder_fill_member(index_record_alloc storage)=true.
Proof. destruct storage;vm_compute;split;reflexivity. Qed.

Theorem builder_index_allocation_updates_row {F}storage(initial s t:state 64 F)hp r buf rv owns:
let allocation:=index_record_alloc storage in
let protected:=with_builder_buffer owns buf in
mapped initial ->base_addr initial=n2w sourceBase ->reached Qz1d.entry_call initial allocation s ->
heap_ptr_at s hp ->aligned 3 hp ->sourceBase<=w2n hp ->w2n hp<=w2n heap_limit ->
table_bytes r<=60 ->instance_ready s hp r ->apart_from protected r ->
(forall b len,protected b len ->88<=w2n b /\24<=len /\w2n b+len<=w2n hp) ->
aligned 3 buf ->w2n buf+64<=dimword 64 ->has_word s(strlit "kb")buf ->
FLOOKUP(globals s)(builder_index_name storage)=Some(ValWord(table_address r)) ->
evaluate(allocation,s)=(Some(panSem.Return rv),t) ->
exists top arrays,heap_ptr_at t top /\aligned 3 top /\w2n hp<=w2n top<=w2n heap_limit /\
instance_ready t top(replace_arrays r arrays) /\apart_from protected(replace_arrays r arrays) /\
(replace_arrays r arrays=r \/w2n hp<=w2n(array_keys arrays)) /\
forall b len x,owns b len ->contained_word b len x ->(w2n x+8<=w2n buf \/w2n buf+64<=w2n x) ->memory t x=memory s x.
Proof.
intros allocation protected M Base Root H A Low Max Width Ready Apart Bounds Align Fit KB Name Run.
pose proof(path_mapped _ _ _ _ M Root)as Ms;pose proof(proj1 Ms)as C.
destruct(builder_index_allocation_returned_setter storage s t rv C Run)as(en & z & ret & Site & SetRun & End).
destruct(builder_fill_setter_source storage s en C Site)as(tab & key & val & Table & T & K & V).
rewrite(proj2(reached_keeps_key _ _ (proj1 (index_allocation_keeps_destination storage)) _ _ _ _ C (proj2 (index_allocation_keeps_destination storage)) Site)),Name in Table;injection Table as <-.
pose proof(builder_allocation_setter_key storage s en buf C KB Site)as Arg.
destruct(observed_output_floor table_set_entry_observer allocation s en setter (w2n hp)
setter_floor_checked C ltac:(destruct storage;vm_compute;reflexivity) (ex_intro _ hp(conj H(conj(N.le_refl _)Max))) Site eq_refl)as(h & Ptr & Grow & Limit).
destruct(builder_index_setter_heap_range storage initial s en M Base Root (ex_intro _ hp(conj H(conj Low(conj Max A)))) Site)
as(h' & P & _ & _ & Al).
rewrite Ptr in P;injection P as <-.
assert(Live:instance_ready en h r).
{ destruct Ready as(L & W & Wide & Content);split;[exact L|split;[exact W|split;[exact Wide|]]].
refine(table_contents_frame s en hp h _ _ _ (table_lanes r) _ Content Grow W eq_refl (reached_domain _ _ _ _ Site)(reached_byte_order _ _ _ _ Site) _).
intros b len a Seg Cell;destruct(table_contents_segments s hp _ _ _ _ Content L Wide b len Seg)as(_ & _ & B).
pose proof(Apart buf 64 b len (or_intror(conj eq_refl eq_refl)) Seg)as Away.
apply(builder_allocation_setter_older_words storage s en hp buf Ms H Max KB Fit Site a);unfold contained_word in Cell;unfold segment_apart in Away;lia. }
destruct(returning_builder_index_set_bounded_width en z h r buf val ret owns (path_mapped _ _ _ _ Ms Site) Ptr Al Limit Width Live Apart
ltac:(intros b len O;specialize(Bounds b len O);lia) Align Fit T Arg V SetRun)
as(top & arrays & Hp & Ag & Span & New & Away & Origin & Words).
exists top,arrays;split;[change(heap_ptr_at(state_frame t)top);rewrite End;exact Hp|split;[exact Ag|split;[lia|split;[|split;[exact Away|split]]]]].
- change(instance_ready(state_frame t)top(replace_arrays r arrays));rewrite End;exact New.
- destruct Origin as[Same|NewArrays];[left;exact Same|right;lia].
- intros b len x O Cell Outside;change(memory(state_frame t)x=memory s x);rewrite End.
change(memory z x=memory s x);rewrite(Words b len x (or_introl O) Cell).
apply(builder_allocation_setter_older_words storage s en hp buf Ms H Max KB Fit Site x);[specialize(Bounds b len (or_introl O));unfold contained_word in Cell;lia|exact Outside].
Qed.

Theorem index_allocation_updates_row_origin {F}(initial s t:state 64 F)hp r buf rv owns:
let protected:=with_builder_buffer owns buf in
mapped initial ->base_addr initial=n2w sourceBase ->reached Qz1d.entry_call initial alloc_body s ->
heap_ptr_at s hp ->aligned 3 hp ->sourceBase<=w2n hp ->w2n hp<=w2n heap_limit ->
table_bytes r=28 ->instance_ready s hp r ->apart_from protected r ->
(forall b len,protected b len ->88<=w2n b /\24<=len /\w2n b+len<=w2n hp) ->
aligned 3 buf ->w2n buf+64<=dimword 64 ->has_word s(strlit "kb")buf ->
FLOOKUP(globals s)(builder_index_name false)=Some(ValWord(table_address r)) ->
evaluate(alloc_body,s)=(Some(panSem.Return rv),t) ->
exists top arrays,heap_ptr_at t top /\aligned 3 top /\w2n hp<=w2n top<=w2n heap_limit /\
instance_ready t top(replace_arrays r arrays) /\apart_from protected(replace_arrays r arrays) /\
(replace_arrays r arrays=r \/w2n hp<=w2n(array_keys arrays)) /\
forall b len x,owns b len ->contained_word b len x ->(w2n x+8<=w2n buf \/w2n buf+64<=w2n x) ->memory t x=memory s x.
Proof.
intros protected M Base Root H A Low Max Width Ready Apart Bounds Align Fit KB Name Run.
exact(builder_index_allocation_updates_row false initial s t hp r buf rv owns
M Base Root H A Low Max ltac:(lia) Ready Apart Bounds Align Fit KB Name Run).
Qed.
End Qz151a.

Module Qz151b.
Import Qzd62.
Import Qz9ff.
Import Qza15.
Import Qz60f Qzb33 Qz46 Qzb34 Qzb1e.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz7e Qz19d Qz191 Qz5f9 Qz2f5 Qz5da Qz5fa Qz5f8 Qz634 Qz630 Qz5f5 Qz3a5 Qz4b8 Qz1 Qz40a Qz5d9 Qz5db ProtectedGlobal Qz6b7 Qz5f6 Qz2f4.
Open Scope N_scope.

Import Parameters.
Import Qz99a Qz99b Qz99c Qz46c Qz5f2 Qz9b3 Qz8c Qz1a2 Qz7 Qz51 Qz7f Qz17.
Import Qz1a3 Qz516 Qz46b Qz9b4 Qz9bf Qz9c8 Qz4da Qz4d9 Qz4bf Qz4be Qz1d Qz19b Qz162 Qz4b Qz31f Qz316.
Import SourceSemantics.
Import Qz2ff Qz22 Qz43a Qz9cc Qz6b5 Qz6af Qz6b1 Qz6b0 Qz183 Qz655 Qz46 Qz431 Qz1d Qz973.
Import Qz9b5 Qz9c3 Qz681.
Local Opaque guestAst guest_table.
Import Qz9c4.
Import lemmas.
Import Qz437 Qzdb Qz1 Qz63 Qz7f Qz46 Qz9e6 Qz9e5.
Import Qz9ed Qz9e4 Qz46b Qz99b Qz9e2 Qz46c Qz792 Qza00 Qz384 Qz9a8 Qz431 Qz2ff Qz1a2 Qz194 Qz51.
Import Qza09 Qza0a Qza0b Qza02.
Import Qzb18 Qzb19.
Import Qzb35 Qzb1a.
Import Qzb36 Qzb37 Qzb51 Qzb93 Qzbd0 Qzb52 Qzb90 Qzb8f Qz7fa Qza14 Qz436.
Import Qzbd1 Qzbd4.
Import Qz31c Qzc6d Qzc76 Qzc77.
Import Qzc78 Qzca2 Qzca3 Qzc98 Qz2a0.
Import Qzca4 Qzcaa Qzca8 Qzcab Qz5ea Qz8c.
Import Qzcce Qzccf Qzc9a Qzc86 Qzc83 Qz248 Qz2c8 Qz511 Qz516 Qzc6c Qz5f Qz2f5.
Import Qzcd0 Qz1c7 Qza01.
Import Qzcd3 Qzcd2 Qz29d Qzcd6 Qzcdb.
Import Qzcdc Qzd24 Qzd25 Qzd26 Qzd27 Qzd28.
Import Qzd4a Qzd48 Qzd46 Qzd4b.
Import Qzd5c Qzd5d Qzce4 Qzce6 Qzce5 Qz50.
Import Qz9ec Qzc2f.
Import Qzd5e Qzc30 Qz9fd Qzced Qzcda Qzd5f Qzd54 Qzd57.
Import Qzc2d Qz889 Qzd60 Qz5c4.
Import Qz9f7 Qz66e Qz9fc Qz66d Qz67b.
Import alignment.
Import Qzd64 Qzd63 Qzd65 Qz993.
Import Qzd66 Qzd6a Qzd75 Qz6b3.
Import Qzd82.
Import Qzde6 Qz43d Qz31f Qz31a Qz319 Qz1ad Qzc77 Qzd0d Qzd19 Qz9e3 Qz9b7 Qzd18.
Import alignment.
Import Qz9f2 Qza4.
Import Qzdf9 Qz14f1 Qz1444.
Import Qz14f2 Qz14d5 Qz1430.
Import Qz14f0.
Lemma catalog_table_after_growth {F}(s:state 64 F)hp r segments records zones more rs zs:
instance_ready s hp r ->catalog_separates_table segments records zones r ->
directory_growth hp segments records zones more rs zs ->catalog_separates_table more rs zs r.
Proof.
intros(Base & Width & Wide & Live) Sep (Ext & Records & Regions) b len W.
destruct(Sep b len W)as((p & n & P & L & H) & R & Z).
pose proof(table_contents_segments _ _ _ _ _ _ Live Base Wide b len W)as(_ & _ & Bound).
split;[exists p,n;auto|split].
- intros ad A;destruct(Records ad A);[apply R;assumption|right;lia].
- intros ad k q cap A Q;destruct(Regions q cap ltac:(exists ad,k;auto))as[(peer & j & Old & S)|Low];[exact(Z peer j q cap Old S)|right;lia].
Qed.
Theorem catalog_snapshot_after_growth {F}(s t:state 64 F)hp (stop:word 64)bs pl rows n bo arr tx log builder segments records zones more rs zs:
let owns:=plus_tx_record(withdrawal_block_regions bs pl rows n log bo arr builder tx)tx in
catalog_table_snapshot s hp bs pl rows n bo arr tx log builder segments records zones ->
directory_growth hp segments records zones more rs zs ->w2n hp<=w2n stop ->w2n bs+80<=dimword 64 ->w2n tx+72<=dimword 64 ->
memaddrs t=memaddrs s ->be t=be s ->
table_bindings_frame s t bs 80 ->table_bindings_frame s t tx 72 ->
(forall old fresh,List.Forall2(represents_block_row s bs)(block_rows++[account_index_table])old ->List.Forall2(represents_block_row s tx)tx_rows fresh ->instance_group s hp owns(old++fresh) ->
forall r b len a,List.In r(old++fresh) ->instance_segments r b len ->contained_word b len a ->memory t a=memory s a) ->
catalog_table_snapshot t stop bs pl rows n bo arr tx log builder more rs zs /\retains_account_write s t bs pl rows n bo arr tx log builder.
Proof.
intros owns(old & fresh & Block & Tx & Group & Sep) Grow Larger BF TF Dom Byte Bs TxF Keep.
destruct(table_groups_data_frame s t hp stop bs pl rows n bo arr tx log builder old fresh Block Tx Group Larger BF TF Dom Byte Bs TxF
(Keep old fresh Block Tx Group))as(B & T & Gr).
split.
- exists old,fresh;split;[exact B|split;[exact T|split;[exact Gr|]]].
intros r In;exact(catalog_table_after_growth s hp r segments records zones more rs zs (proj1(proj1 Group r In))(Sep r In) Grow).
- exact(account_write_frame_lists s t hp stop bs pl rows n bo arr tx log builder old fresh Block Tx Group B T Gr (account_write_header_frame s t tx TF TxF)).
Qed.
End Qz151b.

Module Qz151c.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import Qzd62.
Import Qz1435 Qzd65 Qz9fd Qzc2d Qz9f7 Qz67b Qz183 Qz162 Qz46 Qzd64 Qzd63 Qz889 Qzc30 Qz6b3 Qzd66 Qz6b0 Qz6b5 Qzd76 Qzd6a Qzdb Qz17 Qz1d Qz7e Qz19d Qz1a3 Qz50 Qz2ff Qz1 Qz4b Qz3 Qz5 Qz2f5 Qz942 Qz992.
Open Scope N_scope.
Local Abbreviation union_body := (function_body guestFn_htab_union_into).
Import alignment.
Import Qzde7 Qzd60.
Import Parameters.
Import Qz1436 Qz143f Qz1467 Qz5f7 Qz1490 Qz149c Qz39b Qz316 Qz5dd Qz2f5 Qz1ad Qz43d Qz31f Qz319 Qzc77 Qz31a Qz5f Qz1d Qz31c Qz436 Qz78e Qz5f6 Qzcef Qzb06 Qz2f4 Qz99a Qz5f9 Qz1460 Qz149d Qz51.
Import Qz149e Qz13e6 Qz13e7 Qz1458 Qz1499 Qz1440 Qz1227 Qzd6c Qz1457 Qz13e3.
Local Abbreviation alloc_body:=(index_record_alloc false).
Local Abbreviation setter:=(function_body guestFn_htab_set).
Import Qz1441 Qz14a0 Qz63d Qz634.
Import Qz14a1 Qz14a3 Qzdea Qzd78 Qzdf8 Qz1c8 Qz67b Qz2f5.
Import Qz14a4 Qz1517 Qz1518 Qz1519 Qzd5f Qz43b Qz5d5 Qz654.
Import Qz151a Qz14a5 Qz150d.
Import Qz14e8 Qz14e7 Qz14be Qz1430 Qz1429 Qz14d5 Qz14ef Qz151b Qz14f2 Qz14f1 Qz1514 Qz1444.
Import Qz14f0.
Definition separated_builder_index {F}(s:state 64 F)bs pl rows n bo arr tx log region buf segments records zones:=
forall hp old fresh,heap_ptr_at s hp ->List.Forall2(represents_block_row s bs)(block_rows++[account_index_table])old ->
List.Forall2(represents_block_row s tx)tx_rows fresh ->instance_group s hp(plus_tx_record(withdrawal_block_regions bs pl rows n log bo arr region tx)tx)(old++fresh) ->
exists r,FLOOKUP(globals s)(builder_index_name false)=Some(ValWord(table_address r)) /\table_bytes r=28 /\w2n arr+128<=w2n(table_address r) /\
instance_ready s hp r /\apart_from(builder_protected_segments bs tx(old++fresh))r /\apart_from(fun b len=>b=buf /\len=64)r /\
catalog_separates_table segments records zones r.
Lemma separated_builder_index_active {F}(s:state 64 F)bs pl rows n bo arr tx log region buf segments records zones:
separated_builder_index s bs pl rows n bo arr tx log region buf segments records zones ->
active_builder_index s bs pl rows n bo arr tx log region buf.
Proof.
intros Indexed hp old fresh H Bl Tx Group.
destruct(Indexed hp old fresh H Bl Tx Group)as(r & Key & W & O & R & Apart & Scratch & _).
exists r;exact(conj Key(conj W(conj O(conj R(conj Apart Scratch))))).
Qed.
Example fill_preserves_account_directory:
forallb(Qz2f5.entry_ok (strlit "bal_accounts") builder_fill_member)(functions guestAst)=true /\
keeps_key (strlit "bal_accounts") builder_fill_member alloc_body=true.
Proof. vm_compute;split;reflexivity. Qed.

Theorem catalog_index_allocation {F}(initial s t:state 64 F)hp directory segments records zones bs pl rows n bo arr tx log buf rv:
let region:=BuilderKeyBuffer buf in
mapped initial ->base_addr initial=n2w sourceBase ->reached Qz1d.entry_call initial alloc_body s ->
sourceBase<=w2n bs ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->aligned 3 buf ->has_word s(strlit "kb")buf ->
active_block_transaction_tables s bs pl rows n bo arr tx log region ->
separated_builder_index s bs pl rows n bo arr tx log region buf segments records zones ->
catalog_directory s hp directory segments records zones ->
catalog_table_snapshot s hp bs pl rows n bo arr tx log region segments records zones ->
covers_list_region segments buf 64 ->outside_catalog records zones buf 64 ->
evaluate(alloc_body,s)=(Some(panSem.Return rv),t) ->
exists top more,w2n hp<=w2n top /\directory_growth hp segments records zones more records zones /\
catalog_directory t top directory more records zones /\catalog_table_snapshot t top bs pl rows n bo arr tx log region more records zones /\
separated_builder_index t bs pl rows n bo arr tx log region buf more records zones /\retains_account_write s t bs pl rows n bo arr tx log region.
Proof.
intros region M Base Root Low Before Hi Align KB Group Index Dir Snapshot Covered (RecordAway & ListsAway) Run.
destruct Group as(h & old & fresh & H & A & Max & BL & TL & _ & _ & B & T & _ & Gr & Bounds).
unfold heap_ptr_at in H;rewrite (proj1 Dir) in H;injection H as <-.
destruct(Index hp old fresh (proj1 Dir) B T Gr)as(r & Global & Width & Order & Ready & Apart & Scratch & SeparatedRanges).
set(pieces:=directory_read_piece s hp directory segments records zones).
set(pinned:=builder_protected_segments bs tx(old++fresh)).
set(owns:=fun b len=>pinned b len \/pieces b len).
assert(Sep:apart_from(with_builder_buffer owns buf)r).
{ intros b k c len [[O|Piece]|O] Seg.
- exact(Apart b k c len O Seg).
- destruct(SeparatedRanges c len Seg)as(Cover & Rows & Lists).
exact(catalog_pieces_apart s hp directory segments records zones c len
(proj2(proj2(proj2(proj2(proj2 Dir))))) Cover Rows Lists b k Piece).
- exact(Scratch b k c len O Seg). }
assert(Range:forall b k,with_builder_buffer owns buf b k ->88<=w2n b /\24<=k /\w2n b+k<=w2n hp).
{ intros b k [[[(-> & ->)|[(-> & ->)|(q & In & Seg)]]|Piece]|(-> & ->)].
- change(w2n(n2w 88:word 64))with 88;unfold sourceBase in Low;lia.
- unfold sourceBase in Low;lia.
- destruct(proj1(proj1 Gr q In))as(L & W & Wide & Content);exact(table_contents_segments s hp _ _ _ _ Content L Wide b k Seg).
- exact(directory_piece_bounds s hp directory segments records zones Dir b k Piece).
- unfold sourceBase in Low;lia. }
destruct(index_allocation_updates_row_origin initial s t hp r buf rv owns M Base Root (proj1 Dir) A ltac:(lia) Max Width Ready Sep Range Align ltac:(pose proof(w2n_lt hp);lia) KB Global Run)
as(top & arrays & Ptr & Al & Span & New & Away & Origin & Words).
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & Byte & _).
set(more:=external_regions segments hp top).
assert(Shape:more=segments \/(more=with_builder_region segments hp top /\w2n hp+24<=w2n top))
by(unfold more,external_regions;destruct(decide _);auto).
assert(Growth:directory_growth hp segments records zones more records zones).
{ split;[|split;[auto|intros b len Q;left;exact Q]].
intros b len S;destruct Shape as[->|(-> & _)];[exact S|left;exact S]. }
assert(GoalDir:catalog_directory t top directory more records zones).
{ refine(catalog_directory_piece_frame s t hp top directory segments more records zones Dir (path_mapped _ _ _ _ M Root) D Byte Ptr (proj1 Span) Shape
(run_keeps_key _ _ (proj1 fill_preserves_account_directory)(alloc_body,s)(path_code _ _ (proj1 M) _ _ Root)(proj2 fill_preserves_account_directory) _ _ Run) _).
intros b len Piece a Cell;apply(Words b len a);[right;exact Piece|exact Cell|].
pose proof(catalog_pieces_apart s hp directory segments records zones buf 64
(proj2(proj2(proj2(proj2(proj2 Dir))))) Covered RecordAway ListsAway b len Piece)as Out.
unfold contained_word in Cell;unfold segment_apart in Out;lia. }
assert(Keep:forall x,active_record_cells bs tx(old++fresh)x ->memory t x=memory s x).
{ intros x [Bcell|[Tcell|(q & b & k & In & Seg & Cell)]].
- apply(Words (n2w 88)(w2n bs+80-88)x);[left;left;auto|unfold contained_word in *;change(w2n(n2w 88:word 64))with 88;unfold sourceBase in Low;lia|unfold contained_word in Bcell;lia].
- apply(Words tx 72 x);[left;right;left;auto|exact Tcell|unfold contained_word in Tcell;lia].
- apply(Words b k x);[left;right;right;exists q;auto|exact Cell|].
assert(Buf:plus_tx_record(withdrawal_block_regions bs pl rows n log bo arr region tx)tx buf 64).
{ left;unfold withdrawal_block_regions,region;cbn[builder_base builder_end];right;right;right;right;left;split;[reflexivity|rewrite frame_slot_offset by(pose proof(w2n_lt tx);lia);lia]. }
pose proof(proj2(proj1 Gr q In)buf 64 b k Buf Seg);unfold segment_apart in *;unfold contained_word in Cell;lia. }
assert(Kept:catalog_table_snapshot t top bs pl rows n bo arr tx log region more records zones /\retains_account_write s t bs pl rows n bo arr tx log region).
{ refine(catalog_snapshot_after_growth s t hp top bs pl rows n bo arr tx log region segments records zones more records zones Snapshot Growth
(proj1 Span) ltac:(pose proof(w2n_lt hp);lia) ltac:(pose proof(w2n_lt hp);lia) D Byte _ _ _).
- split;[exact D|intros a C;apply Keep;left;exact C].
- split;[exact D|intros a C;apply Keep;right;left;exact C].
- intros xs ys X Y All q b len a In Seg Cell.
destruct(record_groups_agree s hp hp bs tx _ _ old fresh xs ys _ _ B T Gr X Y All)as(<- & <-).
apply Keep;right;right;exists q,b,len;auto. }
exists top,more;split;[exact(proj1 Span)|split;[exact Growth|split;[exact GoalDir|split;[exact(proj1 Kept)|split;[|exact(proj2 Kept)]]]]].

intros h xs ys Ph B' T' Gr';unfold heap_ptr_at in Ph;rewrite Ptr in Ph;injection Ph as <-.
destruct(sparse_frame_row_lists s t bs tx hp top _ old fresh xs ys ltac:(lia) TL (proj1 Span) B T Gr D Byte Keep B' T' Gr')as(<- & <-).
exists(replace_arrays r arrays);split.
- rewrite(run_keeps_key _ _ (proj1 fill_preserves_builder_index)(alloc_body,s)(path_code _ _ (proj1 M) _ _ Root)(proj2 fill_preserves_builder_index) _ _ Run);exact Global.
- split;[exact Width|split;[exact Order|split;[exact New|split;[|split]]]].
+ intros b len c k O Seg;exact(Away b len c k (or_introl(or_introl O)) Seg).
+ intros b len c k O Seg;exact(Away b len c k (or_intror O) Seg).
+ exact(catalog_relocated_table s t hp top directory segments records zones r (replace_arrays r arrays) Dir SeparatedRanges New eq_refl Origin).
Qed.
End Qz151c.

Module Qz151d.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import Qz1435 Qzd65 Qz9fd Qzc2d Qz9f7 Qz67b Qz183 Qz162 Qz46 Qzd64 Qzd63 Qz889 Qzc30 Qz6b3 Qzd66 Qz6b0 Qz6b5 Qzd76 Qzd6a Qzdb Qz17 Qz1d Qz7e Qz19d Qz1a3 Qz50 Qz2ff Qz1 Qz4b Qz3 Qz5 Qz2f5 Qz942 Qz992.
Import Qz149f.
Open Scope N_scope.
Local Abbreviation union_body := (function_body guestFn_htab_union_into).
Import alignment.
Import Qzde7 Qzd60.
Import Qz1436 Qz13e2 ProtectedGlobal Qz70 Qz1499 Qz143f Qz39b.
Import Qz14a5 Qz150d Qz13e7.
Import Qzdf9 Qz9ec Qz9f2 Qza4 Qze6f.
Import Qz151c Qz50.
Theorem separated_storage_key_index_frame {F}(s t:state 64 F)bs pl rows n bo arr tx log builder keybuf segments records zones:
let buf:=block_key_address bs in
w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->w2n buf+64<=w2n arr+128 ->
active_block_transaction_tables s bs pl rows n bo arr tx log builder ->
separated_builder_index s bs pl rows n bo arr tx log builder keybuf segments records zones ->
globals t=globals s ->memaddrs t=memaddrs s ->be t=be s ->unchanged_around_bytes s t(w2n buf)52 ->
separated_builder_index t bs pl rows n bo arr tx log builder keybuf segments records zones.
Proof.
intros buf Low Hi Early Group Index Globals D Byte Around.
destruct Group as(hp & old & fresh & H & A & Max & BL & TL & _ & _ & B & T & _ & Gr & Bounds).
destruct(Index hp old fresh H B T Gr)as(r & Name & Width & Order & Ready & Apart & Scratch & Catalog).
pose proof(Qzdf9.active_key_region bs pl rows n bo arr tx log builder)as Region.
intros h xs ys Ph B' T' Gr';unfold heap_ptr_at in Ph;rewrite Globals,H in Ph;injection Ph as <-.
assert(Keep:forall x,active_record_cells bs tx(old++fresh)x ->memory t x=memory s x).
{ intros a [Bound|[Bound|(q & b & len & R & Seg & Cell)]];apply Around.
- unfold contained_word in Bound;lia.
- unfold contained_word in Bound;lia.
- pose proof(proj2(proj1 Gr q R) _ _ _ _ Region Seg);unfold segment_apart,buf in *;unfold contained_word in Cell;lia. }
destruct(sparse_frame_row_lists s t bs tx hp hp _ old fresh xs ys ltac:(lia) TL (N.le_refl _) B T Gr D Byte Keep B' T' Gr')as(<- & <-).
exists r;split;[now rewrite Globals|split;[exact Width|split;[exact Order|split;[|exact(conj Apart(conj Scratch Catalog))]]]].
pose proof Ready as(L & W & Wide & Content);split;[exact L|split;[exact W|split;[exact Wide|]]].
refine(table_contents_frame s t hp hp _ _ _ (table_lanes r) _ Content (N.le_refl _) W eq_refl D Byte _).
intros b len x Seg Cell;apply Around;pose proof(instance_span s hp r b len Ready Seg);unfold contained_word in Cell;right;lia.
Qed.
End Qz151d.

Module Qz151e.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import Qzd62.
Import Qz1435 Qzd65 Qz9fd Qzc2d Qz9f7 Qz67b Qz183 Qz162 Qz46 Qzd64 Qzd63 Qz889 Qzc30 Qz6b3 Qzd66 Qz6b0 Qz6b5 Qzd76 Qzd6a Qzdb Qz17 Qz1d Qz7e Qz19d Qz1a3 Qz50 Qz2ff Qz1 Qz4b Qz3 Qz5 Qz2f5 Qz942 Qz992.
Import Qz149f.
Open Scope N_scope.
Local Abbreviation union_body := (function_body guestFn_htab_union_into).
Import alignment.
Import Qzde7 Qzd60.
Import Qz1436 Qz13e2 ProtectedGlobal Qz70 Qz1499 Qz143f Qz39b.
Import Qz14a5 Qz150d Qz13e7.
Import Qz151c Qz50.
Lemma separated_builder_index_same_frame {F}(s t:state 64 F)bs pl rows n bo arr tx log builder buf segments records zones:
state_frame t=state_frame s ->
separated_builder_index s bs pl rows n bo arr tx log builder buf segments records zones ->
separated_builder_index t bs pl rows n bo arr tx log builder buf segments records zones.
Proof.
intros Frame Index.
change(separated_builder_index(state_frame t)bs pl rows n bo arr tx log builder buf segments records zones).
rewrite Frame;exact Index.
Qed.

Theorem separated_index_key_piece {F}(s t:state 64 F)p buf bs pl rows n bo arr tx log segments records zones:
index_key_piece p ->mapped s ->has_word s(strlit "kb")buf ->
w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->
active_block_transaction_tables s bs pl rows n bo arr tx log (BuilderKeyBuffer buf) ->
separated_builder_index s bs pl rows n bo arr tx log (BuilderKeyBuffer buf) buf segments records zones ->
evaluate(p,s)=(None,t) ->separated_builder_index t bs pl rows n bo arr tx log (BuilderKeyBuffer buf) buf segments records zones.
Proof.
intros Piece M K Low Hi Group Index Run.
destruct Group as(hp & old & fresh & H & A & Max & BL & TL & _ & _ & B & T & _ & Gr & Bounds).
destruct(Index hp old fresh H B T Gr)as(r & Name & Width & Order & Ready & Apart & Scratch & Catalog).
destruct(builder_key_piece_frame s t buf p Piece (proj1 M) K ltac:(pose proof(w2n_lt tx);lia) Run)as(Loc & Around).
assert(Same:forall k,FLOOKUP(globals t)k=FLOOKUP(globals s)k).
{ intro k;refine(ProtectedGlobal.globals_check_sound k _ (routine_keeps_global_sound k 5) p _ s t _ (proj1 M) Run).
destruct Piece as[->|[->| ->]];reflexivity. }
destruct(active_key_region bs pl rows n log bo arr (BuilderKeyBuffer buf) tx buf eq_refl Hi)as(base0 & size0 & Cover & Bl & Bh).
assert(Region:plus_tx_record(withdrawal_block_regions bs pl rows n log bo arr (BuilderKeyBuffer buf)tx)tx base0 size0)by(left;exact Cover).
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & Byte & _).
intros h xs ys Ph B' T' Gr';unfold heap_ptr_at in Ph;rewrite Same,H in Ph;injection Ph as <-.
assert(Keep:forall x,active_record_cells bs tx(old++fresh)x ->memory t x=memory s x).
{ intros a [Bound|[Bound|(q & b & len & R & Seg & Cell)]];apply Around.
- unfold contained_word in Bound;lia.
- unfold contained_word in Bound;lia.
- pose proof(proj2(proj1 Gr q R) _ _ _ _ Region Seg);unfold segment_apart in *;unfold contained_word in Cell;lia. }
destruct(sparse_frame_row_lists s t bs tx hp hp _ old fresh xs ys ltac:(lia) TL (N.le_refl _) B T Gr D Byte Keep B' T' Gr')as(<- & <-).
exists r;split;[now rewrite Same|split;[exact Width|split;[exact Order|split;[|exact(conj Apart(conj Scratch Catalog))]]]].
pose proof Ready as(L & W & Wide & Content);split;[exact L|split;[exact W|split;[exact Wide|]]].
refine(table_contents_frame s t hp hp _ _ _ (table_lanes r) _ Content (N.le_refl _) W eq_refl D Byte _).
intros b len x Seg Cell;apply Around;pose proof(Scratch buf 64 b len (conj eq_refl eq_refl) Seg).
unfold segment_apart in *;unfold contained_word in Cell;lia.
Qed.
End Qz151e.

Module Qz151f.
Import Qzd62.
Import Qz9ff.
Import Qza15.
Import Qz60f Qzb33 Qz46 Qzb34 Qzb1e.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz7e Qz19d Qz191 Qz5f9 Qz2f5 Qz5da Qz5fa Qz5f8 Qz634 Qz630 Qz5f5 Qz3a5 Qz4b8 Qz1 Qz40a Qz5d9 Qz5db ProtectedGlobal Qz6b7 Qz5f6 Qz2f4.
Open Scope N_scope.

Import Parameters.
Import Qz99a Qz99b Qz99c Qz46c Qz5f2 Qz9b3 Qz8c Qz1a2 Qz7 Qz51 Qz7f Qz17.
Import Qz1a3 Qz516 Qz46b Qz9b4 Qz9bf Qz9c8 Qz4da Qz4d9 Qz4bf Qz4be Qz1d Qz19b Qz162 Qz4b Qz31f Qz316.
Import SourceSemantics.
Import Qz2ff Qz22 Qz43a Qz9cc Qz6b5 Qz6af Qz6b1 Qz6b0 Qz183 Qz655 Qz46 Qz431 Qz1d Qz973.
Import Qz9b5 Qz9c3 Qz681.
Local Opaque guestAst guest_table.
Import Qz9c4.
Import lemmas.
Import Qz437 Qzdb Qz1 Qz63 Qz7f Qz46 Qz9e6 Qz9e5.
Import Qz9ed Qz9e4 Qz46b Qz99b Qz9e2 Qz46c Qz792 Qza00 Qz384 Qz9a8 Qz431 Qz2ff Qz1a2 Qz194 Qz51.
Import Qza09 Qza0a Qza0b Qza02.
Import Qzb18 Qzb19.
Import Qzb35 Qzb1a.
Import Qzb36 Qzb37 Qzb51 Qzb93 Qzbd0 Qzb52 Qzb90 Qzb8f Qz7fa Qza14 Qz436.
Import Qzbd1 Qzbd4.
Import Qz31c Qzc6d Qzc76 Qzc77.
Import Qzc78 Qzca2 Qzca3 Qzc98 Qz2a0.
Import Qzca4 Qzcaa Qzca8 Qzcab Qz5ea Qz8c.
Import Qzcce Qzccf Qzc9a Qzc86 Qzc83 Qz248 Qz2c8 Qz511 Qz516 Qzc6c Qz5f Qz2f5.
Import Qzcd0 Qz1c7 Qza01.
Import Qzcd3 Qzcd2 Qz29d Qzcd6 Qzcdb.
Import Qzcdc Qzd24 Qzd25 Qzd26 Qzd27 Qzd28.
Import Qzd4a Qzd48 Qzd46 Qzd4b.
Import Qzd5c Qzd5d Qzce4 Qzce6 Qzce5 Qz50.
Import Qz9ec Qzc2f.
Import Qzd5e Qzc30 Qz9fd Qzced Qzcda Qzd5f Qzd54 Qzd57.
Import Qzc2d Qz889 Qzd60 Qz5c4.
Import Qz9f7 Qz66e Qz9fc Qz66d Qz67b.
Import alignment.
Import Qzd64 Qzd63 Qzd65 Qz993.
Import Qzd66 Qzd6a Qzd75 Qz6b3.
Import Qzd76.
Import Qz14a5 Qz14ee Qz1444 Qz14a4 Qz13e7.

Import Qz151c Qz14f1 Qz1430.
Theorem catalog_index_owned_set_origin {F}(s t:state 64 F) bs pl rows n bo arr tx log builder (in_block:bool) row tab key value ret buf segments next records zones (external:word 64->N->Prop):
let owns:=plus_tx_record(withdrawal_block_regions bs pl rows n log bo arr builder tx)tx in
active_block_transaction_tables s bs pl rows n bo arr tx log builder ->List.In row (if in_block then block_rows++[account_index_table] else tx_rows) ->
gas_cell s (if in_block then bs else tx)(record_offset row)=Word tab ->mapped s ->has_word s(strlit "t")tab ->has_word s(strlit "key")key ->has_word s(strlit "value")value ->
w2n key+record_key_size row<=dimword 64 ->
(forall hp old fresh,List.Forall2(represents_block_row s bs)(block_rows++[account_index_table])old ->
List.Forall2(represents_block_row s tx)tx_rows fresh ->instance_group s hp owns(old++fresh) ->
forall a,query_words key(record_key_size row)a ->exists b len,(owns b len \/external b len \/exists q,List.In q(old++fresh) /\table_address q<>tab /\instance_segments q b len) /\contained_word b len a) ->
(forall hp,heap_ptr_at s hp ->forall b len,external b len ->88<=w2n b /\24<=len /\w2n b+len<=w2n hp) ->
(forall hp old fresh,heap_ptr_at s hp ->List.Forall2(represents_block_row s bs)(block_rows++[account_index_table])old ->
List.Forall2(represents_block_row s tx)tx_rows fresh ->instance_group s hp owns(old++fresh) ->
forall item,List.In item(old++fresh) ->apart_from external item) ->
separated_builder_index s bs pl rows n bo arr tx log builder buf segments records zones ->
(forall b len,segments b len ->next b len) ->
evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
separated_builder_index t bs pl rows n bo arr tx log builder buf next records zones /\
(exists hp top r,heap_ptr_at s hp /\heap_ptr_at t top /\
FLOOKUP(globals s)(builder_index_name false)=Some(ValWord(table_address r)) /\
FLOOKUP(globals t)(builder_index_name false)=FLOOKUP(globals s)(builder_index_name false) /\
instance_ready s hp r /\instance_ready t top r).
Proof.
intros owns G Member Slot M T K V Fit Query BoundsExternal ApartExternal Index Ext Run.
destruct G as(hp & old & fresh & H & Al & Limit & BsFit & TxFit & Bs & Ts & B & Y & ND & Gr & Bounds).
destruct(Index hp old fresh H B Y Gr)as(r & Name & Width & Order & Ready & Apart & Scratch & SeparatedRanges).
set(extra:=fun b len=>instance_segments r b len \/external b len).
assert(Extra:forall h,heap_ptr_at s h ->forall b len,extra b len ->88<=w2n b /\24<=len /\w2n b+len<=w2n h).
{ intros h P b len [Segment|Other];[|exact(BoundsExternal h P b len Other)].
unfold heap_ptr_at in P;rewrite H in P;injection P as <-.
destruct Ready as(L & _ & Wide & Content);exact(table_contents_segments s hp _ _ _ _ Content L Wide b len Segment). }
assert(Sep:forall h xs ys,heap_ptr_at s h ->List.Forall2(represents_block_row s bs)(block_rows++[account_index_table])xs ->
List.Forall2(represents_block_row s tx)tx_rows ys ->instance_group s h owns(xs++ys) ->
forall item,List.In item(xs++ys) ->apart_from extra item).
{ intros h xs ys P B' Y' Gr' item In b len c k [Segment|Other] Field.
2:{ exact(ApartExternal h xs ys P B' Y' Gr' item In b len c k Other Field). }
destruct(record_groups_agree s hp h bs tx _ _ old fresh xs ys _ _ B Y Gr B' Y' Gr')as(<- & <-).
pose proof(Apart c k b len (or_intror(or_intror(ex_intro _ item(conj In Field)))) Segment)as Separate'.
unfold segment_apart in *;tauto. }
assert(Orig:active_block_transaction_tables s bs pl rows n bo arr tx log builder)by(exists hp,old,fresh;tauto).
assert(QueryWithIndex:forall h xs ys,List.Forall2(represents_block_row s bs)(block_rows++[account_index_table])xs ->
List.Forall2(represents_block_row s tx)tx_rows ys ->instance_group s h owns(xs++ys) ->
forall a,query_words key(record_key_size row)a ->exists b len,(owns b len \/extra b len \/
exists q,List.In q(xs++ys) /\table_address q<>tab /\instance_segments q b len) /\contained_word b len a).
{ intros h xs ys X Z All a Q;destruct(Query h xs ys X Z All a Q)as(b & len & R & W).
exists b,len;split;[unfold extra;tauto|exact W]. }
destruct(framed_owned_record_set_origin s t bs pl rows n bo arr tx log builder in_block row tab key value ret extra
Orig Member Slot M T K V Fit QueryWithIndex Extra Sep Run)as(top & os & fs & P & Align & Hi & Bo & Tf & Full & Grow & Keep & _).
assert(SameName:FLOOKUP(globals t)(builder_index_name false)=FLOOKUP(globals s)(builder_index_name false))
by(exact(run_keeps_key _ _ (proj1 fill_preserves_builder_index) (function_body guestFn_htab_set,s)(proj1 M) eq_refl _ _ Run)).
assert(ReadyAtExit:instance_ready t top r).
{ pose proof Ready as(L & W & Wide & Content);split;[exact L|split;[exact W|split;[exact Wide|]]].
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Endian & _).
apply(table_contents_frame s t hp top _ _ _ (table_lanes r) _ Content (Grow hp H) W eq_refl Dom Endian).
intros b len x Seg Cell;exact(Keep b len x (or_intror(or_introl Seg)) Cell). }
split;[|exists hp,top,r;exact(conj H(conj P(conj Name(conj SameName(conj Ready ReadyAtExit)))))].
intros h xs ys P' B' T' Gr';unfold heap_ptr_at in P';rewrite P in P';injection P' as <-.
destruct(record_groups_agree t top top bs tx _ _ os fs xs ys _ _ Bo Tf Full B' T' Gr')as(<- & <-).
exists r;split.
- now rewrite SameName.
- split;[exact Width|split;[exact Order|split]].
+ exact ReadyAtExit.
+ split;[|split;[exact Scratch|]].
* intros b len c k Own Seg;destruct Own as[Pfx|[Tx|(q & In & Sq)]].
-- exact(Apart b len c k (or_introl Pfx) Seg).
-- exact(Apart b len c k (or_intror(or_introl Tx)) Seg).
-- destruct(proj2(proj1 Full q In)c k b len (or_intror(or_introl Seg)) Sq);unfold segment_apart;auto.
* intros b len Piece;destruct(SeparatedRanges b len Piece)as((p & size & Owned & L & U) & Away).
split;[exists p,size;auto|exact Away].
Qed.

Theorem catalog_index_owned_set {F}(s t:state 64 F) bs pl rows n bo arr tx log builder (in_block:bool) row tab key value ret buf segments next records zones (external:word 64->N->Prop):
let owns:=plus_tx_record(withdrawal_block_regions bs pl rows n log bo arr builder tx)tx in
active_block_transaction_tables s bs pl rows n bo arr tx log builder ->List.In row (if in_block then block_rows++[account_index_table] else tx_rows) ->
gas_cell s (if in_block then bs else tx)(record_offset row)=Word tab ->mapped s ->has_word s(strlit "t")tab ->has_word s(strlit "key")key ->has_word s(strlit "value")value ->
w2n key+record_key_size row<=dimword 64 ->
(forall hp old fresh,List.Forall2(represents_block_row s bs)(block_rows++[account_index_table])old ->
List.Forall2(represents_block_row s tx)tx_rows fresh ->instance_group s hp owns(old++fresh) ->
forall a,query_words key(record_key_size row)a ->exists b len,(owns b len \/external b len \/exists q,List.In q(old++fresh) /\table_address q<>tab /\instance_segments q b len) /\contained_word b len a) ->
(forall hp,heap_ptr_at s hp ->forall b len,external b len ->88<=w2n b /\24<=len /\w2n b+len<=w2n hp) ->
(forall hp old fresh,heap_ptr_at s hp ->List.Forall2(represents_block_row s bs)(block_rows++[account_index_table])old ->
List.Forall2(represents_block_row s tx)tx_rows fresh ->instance_group s hp owns(old++fresh) ->
forall item,List.In item(old++fresh) ->apart_from external item) ->
separated_builder_index s bs pl rows n bo arr tx log builder buf segments records zones ->
(forall b len,segments b len ->next b len) ->
evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
separated_builder_index t bs pl rows n bo arr tx log builder buf next records zones.
Proof.
intros owns G Member Slot M T K V Fit Query BoundsExternal ApartExternal Index Ext Run.
exact(proj1(catalog_index_owned_set_origin s t bs pl rows n bo arr tx log builder in_block row tab key value ret buf
segments next records zones external G Member Slot M T K V Fit Query BoundsExternal ApartExternal Index Ext Run)).
Qed.

Theorem catalog_index_peer_set {F}(s t:state 64 F) bs pl rows n bo arr tx log builder (in_block:bool) row tab key value ret buf segments next records zones:
let owns:=plus_tx_record(withdrawal_block_regions bs pl rows n log bo arr builder tx)tx in
active_block_transaction_tables s bs pl rows n bo arr tx log builder ->List.In row (if in_block then block_rows++[account_index_table] else tx_rows) ->
gas_cell s (if in_block then bs else tx)(record_offset row)=Word tab ->mapped s ->has_word s(strlit "t")tab ->has_word s(strlit "key")key ->has_word s(strlit "value")value ->
w2n key+record_key_size row<=dimword 64 ->
(forall hp old fresh,List.Forall2(represents_block_row s bs)(block_rows++[account_index_table])old ->
List.Forall2(represents_block_row s tx)tx_rows fresh ->instance_group s hp owns(old++fresh) ->
forall a,query_words key(record_key_size row)a ->exists b len,(owns b len \/exists q,List.In q(old++fresh) /\table_address q<>tab /\instance_segments q b len) /\contained_word b len a) ->
separated_builder_index s bs pl rows n bo arr tx log builder buf segments records zones ->
(forall b len,segments b len ->next b len) ->
evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
separated_builder_index t bs pl rows n bo arr tx log builder buf next records zones.
Proof.
intros owns G Member Slot M T K V Fit Query Index Ext Run.
eapply(catalog_index_owned_set s t bs pl rows n bo arr tx log builder in_block row tab key value ret buf segments next records zones
(fun _ _=>False) G Member Slot M T K V Fit);[|intros;contradiction|intros ? ? ? ? ? ? ? ? ? ? ? ? Bad;contradiction|exact Index|exact Ext|exact Run].
intros hp old fresh B Y Gr a Q;destruct(Query hp old fresh B Y Gr a Q)as(b & len & R & W).
exists b,len;split;[tauto|exact W].
Qed.
End Qz151f.

Module Qz1520.
Import Qzd62.
Import Qz9ff.
Import Qza15.
Import Qz60f Qzb33 Qz46 Qzb34 Qzb1e.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz7e Qz19d Qz191 Qz5f9 Qz2f5 Qz5da Qz5fa Qz5f8 Qz634 Qz630 Qz5f5 Qz3a5 Qz4b8 Qz1 Qz40a Qz5d9 Qz5db ProtectedGlobal Qz6b7 Qz5f6 Qz2f4.
Open Scope N_scope.

Import Parameters.
Import Qz99a Qz99b Qz99c Qz46c Qz5f2 Qz9b3 Qz8c Qz1a2 Qz7 Qz51 Qz7f Qz17.
Import Qz1a3 Qz516 Qz46b Qz9b4 Qz9bf Qz9c8 Qz4da Qz4d9 Qz4bf Qz4be Qz1d Qz19b Qz162 Qz4b Qz31f Qz316.
Import SourceSemantics.
Import Qz2ff Qz22 Qz43a Qz9cc Qz6b5 Qz6af Qz6b1 Qz6b0 Qz183 Qz655 Qz46 Qz431 Qz1d Qz973.
Import Qz9b5 Qz9c3 Qz681.
Local Opaque guestAst guest_table.
Import Qz9c4.
Import lemmas.
Import Qz437 Qzdb Qz1 Qz63 Qz7f Qz46 Qz9e6 Qz9e5.
Import Qz9ed Qz9e4 Qz46b Qz99b Qz9e2 Qz46c Qz792 Qza00 Qz384 Qz9a8 Qz431 Qz2ff Qz1a2 Qz194 Qz51.
Import Qza09 Qza0a Qza0b Qza02.
Import Qzb18 Qzb19.
Import Qzb35 Qzb1a.
Import Qzb36 Qzb37 Qzb51 Qzb93 Qzbd0 Qzb52 Qzb90 Qzb8f Qz7fa Qza14 Qz436.
Import Qzbd1 Qzbd4.
Import Qz31c Qzc6d Qzc76 Qzc77.
Import Qzc78 Qzca2 Qzca3 Qzc98 Qz2a0.
Import Qzca4 Qzcaa Qzca8 Qzcab Qz5ea Qz8c.
Import Qzcce Qzccf Qzc9a Qzc86 Qzc83 Qz248 Qz2c8 Qz511 Qz516 Qzc6c Qz5f Qz2f5.
Import Qzcd0 Qz1c7 Qza01.
Import Qzcd3 Qzcd2 Qz29d Qzcd6 Qzcdb.
Import Qzcdc Qzd24 Qzd25 Qzd26 Qzd27 Qzd28.
Import Qzd4a Qzd48 Qzd46 Qzd4b.
Import Qzd5c Qzd5d Qzce4 Qzce6 Qzce5 Qz50.
Import Qz9ec Qzc2f.
Import Qzd5e Qzc30 Qz9fd Qzced Qzcda Qzd5f Qzd54 Qzd57.
Import Qzc2d Qz889 Qzd60 Qz5c4.
Import Qz9f7 Qz66e Qz9fc Qz66d Qz67b.
Import alignment.
Import Qzd64 Qzd63 Qzd65 Qz993.
Import Qzd66 Qzd6a Qzd75 Qz6b3.
Import Qzd82.
Import Qzdf9 Qz9ec.
Import alignment.
Import Qz14e3 Qz14be Qz14d5 Qz14f1 Qz14f2 Qz1444 Qz1515.
Import Qz151c Qz151e Qz151f.
Theorem catalog_index_code_mark {F}(s t:state 64 F) bs pl rows n bo arr tx log builder keybuf segments next records zones:
mapped s ->active_block_transaction_tables s bs pl rows n bo arr tx log builder ->
separated_builder_index s bs pl rows n bo arr tx log builder keybuf segments records zones ->
(forall b len,segments b len ->next b len) ->
let addr:=block_key_address bs in w2n addr+64<=dimword 64 ->has_word s(strlit "k")addr ->evaluate(mark_read_call 40 "k",s)=(None,t) ->
separated_builder_index t bs pl rows n bo arr tx log builder keybuf next records zones.
Proof.
intros M G Index Ext addr FitKey Addr Run.
pose proof G as(hp & old & fresh & _ & _ & _ & BsFit & TxFit & Bs & Ts & Block & Tx & _ & Gr & Bounds).
set(row:=Build_record_table 40 52 56 8).
assert(Member:List.In row tx_rows)by(unfold row,tx_rows;cbn[List.In];tauto).
destruct(row_binding_member s tx tx_rows fresh row Tx Member)as(pre & item & post & _ & (Slot & _)).
destruct(returning_mark_read s t 40 "k" tx (table_address item)addr (proj1 M) Ts Slot Addr Run)
as(en & fin & rv & T & K & V & Entry & Body & Exit).
assert(Ge:active_block_transaction_tables en bs pl rows n bo arr tx log builder)
by(change(active_block_transaction_tables(state_frame en)bs pl rows n bo arr tx log builder);rewrite Entry;exact G).
assert(Se:gas_cell en tx(record_offset row)=Word(table_address item))
by(change(gas_cell(state_frame en)tx(record_offset row)=Word(table_address item));rewrite Entry;exact(proj2 Slot)).
assert(Me:mapped en)by(change(mapped(state_frame en));rewrite Entry;exact M).
assert(Fit:w2n bs+80<=dimword 64)by(pose proof(w2n_lt tx);lia).
assert(Covered:forall a,query_words addr(record_key_size row)a ->exists b len,plus_tx_record(withdrawal_block_regions bs pl rows n log bo arr builder tx)tx b len /\contained_word b len a).
{ intros cell(j & J & ->);change(j<52)in J;exists addr,64;split;[apply active_key_region|].
unfold contained_word;rewrite(query_cell_address addr 52 j ltac:(lia) J).
assert(A:aligned 3 addr)by(apply aligned_align);apply aligned_w2n in A;change(w2n addr mod 8=0)in A.
pose proof(N.div_mod(w2n addr)8 ltac:(discriminate));lia. }
assert(Ie:separated_builder_index en bs pl rows n bo arr tx log builder keybuf segments records zones)
by(exact(separated_builder_index_same_frame s en bs pl rows n bo arr tx log builder keybuf segments records zones Entry Index)).
refine(separated_builder_index_same_frame fin t bs pl rows n bo arr tx log builder keybuf next records zones Exit _).
refine(catalog_index_peer_set en fin bs pl rows n bo arr tx log builder false row (table_address item) addr (n2w 1) rv keybuf segments next records zones
Ge Member Se Me T K V ltac:(change(w2n addr+52<=dimword 64);lia) _ Ie Ext Body).
intros h xs ys B Y Group a Q;destruct(Covered a Q)as(b & len & R & C);exists b,len;auto.
Qed.
End Qz1520.

Module Qz1521.
Import Qzd62.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz7e Qz1d Qz17 Qz993 Qz6af Qz6b0 Qz681 Qz52c Qz162 Qz4b Qz50 Qz183 Qz1 Qz67b Qz67d Qz46 Qzdb.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qz655 Qz5c5 Qz525 Qz67a Qz5ce Qz64b Qz649 Qz5c4.
Import Qz17c Qz161 Qz972 Qz973 Qz4c Qz5c9 Qz5cd Qz5c7 Qz186 Qz562.
Import lemmas.
Import Qz684 Qz2a0 Qz3a7 Qz63 Qz163 Qz5c7.
Import panLang.
Import Qz994 Qz67d Qz66d Qz2f5 Qz974.
Import Parameters.
Import alignment.
Import Qz4d2 Qz4be Qz9b6 Qz9b7 Qz9b8 Qz4d1 Qz889.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import Qz9c3 Qz67b Qz67a.
Import Qz159 Qz1a2 Qzcfd Qzae8 Qz464 Qz51 Qz19d Qz2ff Qz17e Qzae6 Qz4d0 Qz196 Qza12.
Local Abbreviation getcode:=(function_body guestFn_get_code).
Import Qzcfe Qz9f2 Qza4.
Import Qzd0a Qzd04.
Import Qze6d Qzb06.
Import Qze6e.
Import Qzde7 Qzdf9 Qze6f Qzd6a Qz9ec.
Import Qz14a5 Qz150c Qz150e Qz1510 Qze70.
Import Qz14ef Qz14e3 Qz14be Qz14d5 Qz1425 Qz1430 Qzc2c.
Import Qz1513 Qz1516 Qz14f2.
Import Qz151d Qz151c Qz1520.
Import Qz14f0 Qzd64 Qzd63.
Theorem catalog_indexed_get_code_keeps_older {F}(s t:state 64 F)hp tab segments records zones bs pl rows n bo arr tx log builder keybuf rv:
let buf:=block_key_address bs in mapped s ->catalog_directory s hp tab segments records zones ->
active_block_transaction_tables s bs pl rows n bo arr tx log builder ->
separated_builder_index s bs pl rows n bo arr tx log builder keybuf segments records zones ->
catalog_table_snapshot s hp bs pl rows n bo arr tx log builder segments records zones ->
FLOOKUP(globals s)(strlit "sk_buf")=Some(ValWord buf) ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->w2n buf+64<=w2n arr+128 ->
covers_list_region segments buf 52 ->outside_catalog records zones buf 52 ->
evaluate(getcode,s)=(Some(panSem.Return rv),t) ->
exists top more,w2n hp<=w2n top /\directory_growth hp segments records zones more records zones /\catalog_directory t top tab more records zones /\
catalog_table_snapshot t top bs pl rows n bo arr tx log builder more records zones /\active_block_transaction_tables t bs pl rows n bo arr tx log builder /\
separated_builder_index t bs pl rows n bo arr tx log builder keybuf more records zones /\retains_account_write s t bs pl rows n bo arr tx log builder /\
(forall a,88<=w2n a ->w2n a+8<=w2n bs ->memory t a=memory s a).
Proof.
intros buf M Dir G Index Snapshot Sk Lo End Early Covered Away Run.
pose proof Dir as(P & _);pose proof G as(h & old & fresh & H & Al & High & BsFit & TxFit & Rest);unfold heap_ptr_at in H;rewrite P in H;injection H as <-.
refine(catalog_get_code s t hp tab segments records zones buf rv
(fun x stop more=>catalog_table_snapshot x stop bs pl rows n bo arr tx log builder more records zones /\
active_block_transaction_tables x bs pl rows n bo arr tx log builder /\
separated_builder_index x bs pl rows n bo arr tx log builder keybuf more records zones /\retains_account_write s x bs pl rows n bo arr tx log builder /\
(forall a,88<=w2n a ->w2n a+8<=w2n bs ->memory x a=memory s a))
M Dir Sk ltac:(pose proof(w2n_lt tx);lia) Covered Away (conj Snapshot(conj G(conj Index(conj(fun _ H=>H)(fun _ _ _=>eq_refl))))) _ _ Run).
- intros x y stop more Grow Data Dom Byte (Snap & Gr & Ix & Retained & Earlier).
assert(Keep:unchanged_around_bytes x y(w2n buf)52)
by(intros a _;rewrite(f_equal fst Data:memory y=memory x);reflexivity).
assert(Gl:globals y=globals x)by(exact(f_equal snd Data)).
destruct(catalog_snapshot_frame_with_write x y stop bs pl rows n bo arr tx log builder more records zones Snap Lo End ltac:(lia) Dom Byte Keep)
as(Tables & Retains).
split;[exact Tables|].
split.
+ exact(active_storage_key_frame x y bs pl rows n bo arr tx log builder Gr Lo End Gl Dom Byte Keep).
+ split.
* exact(separated_storage_key_index_frame x y bs pl rows n bo arr tx log builder keybuf more records zones Lo End Early Gr Ix Gl Dom Byte Keep).
* split.
-- intros r Present;exact(Retains r (Retained r Present)).
-- intros a L E;rewrite(f_equal fst Data:memory y=memory x);exact(Earlier a L E).
- intros u mid At Key D Gl Dom Byte W Mark.
pose proof(path_mapped _ _ _ _ M At)as Me.
pose proof(active_storage_key_frame s u bs pl rows n bo arr tx log builder G Lo End Gl Dom Byte W)as Gu.
pose proof(separated_storage_key_index_frame s u bs pl rows n bo arr tx log builder keybuf segments records zones Lo End Early G Index Gl Dom Byte W)as Iu.
assert(Fit:w2n buf+64<=dimword 64)by(pose proof(w2n_lt tx);lia).
destruct(catalog_snapshot_frame_with_write s u hp bs pl rows n bo arr tx log builder segments records zones Snapshot Lo End TxFit Dom Byte W)
as(TablesU & Retained).
destruct(catalog_code_mark u mid hp tab segments records zones bs pl rows n bo arr tx log builder Me D Gu
TablesU Fit Key Mark)
as(top & more & Grow & Progress & Final & Tables & Retains).
exists top,more;split;[exact Grow|split;[exact Progress|split;[exact Final|split;[exact Tables|split]]]].
+ exact(proj1(mark_active_code_key u mid bs pl rows n bo arr tx log builder Me Gu Fit Key Mark)).
+ split.
* exact(catalog_index_code_mark u mid bs pl rows n bo arr tx log builder keybuf segments more records zones Me Gu Iu (proj1 Progress) Fit Key Mark).
* split.
-- intros r Present;exact(Retains r (Retained r Present)).
-- intros a L E.
destruct(mark_active_code_key u mid bs pl rows n bo arr tx log builder Me Gu Fit Key Mark)as(_ & Words).
assert(Prefix:plus_tx_record(withdrawal_block_regions bs pl rows n log bo arr builder tx)tx
(n2w 88)(w2n bs+80-88))by(left;unfold withdrawal_block_regions;right;right;right;right;right;auto).
rewrite(Words _ _ a Prefix);[apply W;left;lia|].
unfold contained_word;change(w2n(n2w 88:word 64))with 88;lia.
Qed.

Theorem catalog_indexed_get_code {F}(s t:state 64 F)hp tab segments records zones bs pl rows n bo arr tx log builder keybuf rv:
let buf:=block_key_address bs in mapped s ->catalog_directory s hp tab segments records zones ->
active_block_transaction_tables s bs pl rows n bo arr tx log builder ->
separated_builder_index s bs pl rows n bo arr tx log builder keybuf segments records zones ->
catalog_table_snapshot s hp bs pl rows n bo arr tx log builder segments records zones ->
FLOOKUP(globals s)(strlit "sk_buf")=Some(ValWord buf) ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->w2n buf+64<=w2n arr+128 ->
covers_list_region segments buf 52 ->outside_catalog records zones buf 52 ->
evaluate(getcode,s)=(Some(panSem.Return rv),t) ->
exists top more,w2n hp<=w2n top /\directory_growth hp segments records zones more records zones /\catalog_directory t top tab more records zones /\
catalog_table_snapshot t top bs pl rows n bo arr tx log builder more records zones /\active_block_transaction_tables t bs pl rows n bo arr tx log builder /\
separated_builder_index t bs pl rows n bo arr tx log builder keybuf more records zones /\retains_account_write s t bs pl rows n bo arr tx log builder.
Proof.
intros buf M Dir G Index Snapshot Sk Lo End Early Covered Away Run.
destruct(catalog_indexed_get_code_keeps_older s t hp tab segments records zones bs pl rows n bo arr tx log builder keybuf rv
M Dir G Index Snapshot Sk Lo End Early Covered Away Run)as(top & more & Span & Growth & Final & Tables & Stable & Ix & Write & _).
exists top,more;exact(conj Span(conj Growth(conj Final(conj Tables(conj Stable(conj Ix Write)))))).
Qed.
End Qz1521.

Module Qz1522.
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
Import Qz5 Qz3 Qz1 Qz7f Qzdb Qz49 Qz4c Qz4d Qz172 Qz64 Qzd8.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Import Qz95b Qza18 Qz63 Qz17 Qz162 Qz4b Qz15f Qza4 Qz14f Qz46 Qz8c Qz3c.
Import Qz10a5 Qz2a0.
Import Qz13dc.
Import Qz13dd Qz39b Qz10a8.
Import Qz13de Qzfe6.
Import Qz141a Qz10a9 Qz638.
Import Qz141b Qz4c Qz7f Qzdb.
Import Qzfe4 Qz141c Qz7e Qz684 Qz50.
Import alignment.
Import Parameters.
Import Qz63c Qz6b0 Qz6af Qz183 Qz15f Qz46.
Import Qz141d Qz630.
Import Qz141e.

Import Qz5c4 Qz681 Qz67a Qz69e Qz680 Qz67b Qz5c5 Qz17.
Import Qz2ff Qz1a3 Qz19d Qz1424 Qz1421 Qz1425 Qz1426 Qz1422 Qz13e5 Qz2f5.
Import list.
Import Qz1427 Qz159.
Local Opaque guestAst.
Import Qz68b Qz161 Qz5f7 Qz4c1.
Import Qz68d Qz689.
Import Qz14b1 Qz14b0 Qz320 Qz2f4 Qz31f Qz14af Qz5f5 Qz634.
Import Qz14b2.
Import Qz195 Qz4d1 Qz46b Qz5ed.
Definition removal_args (storage:bool):list(exp 64):=if storage then
[RField 1(loc "sl");Const(n2w 40);loc "idx"] else
[panLang.Load One(Op Add[RField 1(loc "m");loc "which"]);loc "esz";loc "idx"].
Definition removal_call storage:=Call(Some(None,None))(strlit "bal_list_remove_idx")(removal_args storage).
Definition removal_head(p:prog 64):=match p with
|Dec n _ _ (Dec ptr _ _ (Dec i _ _ (Seq(While _ (Seq(If _ (Seq(If _ (Call _ f _) _) _) _) _) ) (panLang.Return _))))=>
bool_decide(n=strlit "n" /\ptr=strlit "p" /\i=strlit "i" /\f=strlit "memcpy")
|_=>false end.
Definition remove_name(f:funname):=bool_decide(f=strlit "bal_list_remove_idx").
Example removal_callers_checked:
forallb(declaration_origin removal_head remove_name)(functions guestAst)=true /\
forallb(excluded_entry(disallowed_parent removal_head(fun _=>false))(fun _=>true))(functions guestAst)=true /\
(guest_sites(Qz4d1.invokes_name(strlit "bal_list_remove_idx"))system_incorporate_call=
[removal_call true;removal_call false] \/guest_sites(Qz4d1.invokes_name(strlit "bal_list_remove_idx"))system_incorporate_call=[removal_call false;removal_call true]).
Proof. vm_compute;split;[reflexivity|split;[reflexivity|first[left;reflexivity|right;reflexivity]]]. Qed.
End Qz1522.

Module Qz1523.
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
Import Qz1522 Qz195 Qz661 Qz4be Qz687 Qz689 Qz1d Qz5f5 Qz7e Qz19d Qz5 Qz3 Qz1 Qz68d Qz50.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Definition removal_row (storage:bool):=if storage then strlit "sl" else strlit "m".
Definition removal_table (storage:bool):exp 64:=if storage then loc "t" else Var Global(strlit "bal_accounts").
Definition removal_key (storage:bool):exp 64:=if storage then loc "slot" else loc "addr".
Definition removal_return:prog 64:=panLang.Return(Const(n2w 0)).
Definition removal_guard storage:=If(Cmp Equal(RField 0(Var Local(removal_row storage)))(Const(n2w 0)))removal_return Skip.
Definition removal_after(storage:bool):=if storage then
Seq(If(Cmp Equal(panLang.Load One(Op Add[RField 1(loc "sl");Const(n2w 8)]))(Const(n2w 0)))
(Call(Some(None,None))(strlit "htab_del")[loc "t";loc "slot"])Skip)removal_return else removal_return.
Definition removal_tail storage:=Seq(removal_call storage)(removal_after storage).
Definition removal_choice storage:=Seq(removal_guard storage)(removal_tail storage).
Definition removal_lookup storage:=DecCall(removal_row storage)(Comb[One;One])(strlit "htab_get")[removal_table storage;removal_key storage](removal_choice storage).
Definition removal_route:=[binding_tail;seq_second;seq_first].
Definition removal_mark storage (p:prog 64):=match p with
|Call _ f [panLang.Load _ _;_;_]=>negb storage &&bool_decide(f=strlit "bal_list_remove_idx")
|Call _ f [RField _ _;_;_]=>storage &&bool_decide(f=strlit "bal_list_remove_idx")
|_=>false end.
Example removal_route_checked storage:unique_route removal_route (removal_mark storage)(removal_lookup storage)(removal_call storage) /\scope_route removal_route (removal_mark storage) system_incorporate_call.
Proof. destruct storage;vm_compute;repeat split;reflexivity. Qed.
End Qz1523.

Module Qz1524.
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
Import Qz5 Qz3 Qz1 Qz7f Qzdb Qz49 Qz4c Qz4d Qz172 Qz64 Qzd8.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Import Qz95b Qza18 Qz63 Qz17 Qz162 Qz4b Qz15f Qza4 Qz14f Qz46 Qz8c Qz3c.
Import Qz10a5 Qz2a0.
Import Qz13dc.
Import Qz13dd Qz39b Qz10a8.
Import Qz13de Qzfe6.
Import Qz141a Qz10a9 Qz638.
Import Qz141b Qz4c Qz7f Qzdb.
Import Qzfe4 Qz141c Qz7e Qz684 Qz50.
Import alignment.
Import Parameters.
Import Qz63c Qz6b0 Qz6af Qz183 Qz15f Qz46.
Import Qz141d Qz630.
Import Qz141e.

Import Qz5c4 Qz681 Qz67a Qz69e Qz680 Qz67b Qz5c5 Qz17.
Import Qz2ff Qz1a3 Qz19d Qz1424 Qz1421 Qz1425 Qz1426 Qz1422 Qz13e5 Qz2f5.
Import list.
Import Qz1427 Qz159.
Local Opaque guestAst.
Import Qz68b Qz161 Qz5f7 Qz4c1.
Import Qz68d Qz689.
Import Qz14b1 Qz14b0 Qz320 Qz2f4 Qz31f Qz14af Qz5f5 Qz634.
Import Qz14b2.
Import Qz195 Qz4d1 Qz46b Qz5ed.
Import Qz1522 Qz1523 Qz1490.
Import Qz431 Qz19d Qz1a3 Qz14bc Qz14bb.
Definition directory_lookup_mark(p:prog 64):=match p with
|DecCall _ _ f [Var Global tab;Var Local arg] _=>bool_decide(f=strlit "htab_get" /\tab=strlit "bal_accounts" /\arg=strlit "addr")
|_=>false end.
Definition directory_below f:=vector_member f &&negb(existsb(fun k=>bool_decide(k=f))(strlit "bal_ensure_account"::vector_names)).
Example directory_lookup_excluded:forallb(excluded_entry directory_lookup_mark directory_below)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma lookup_only_at_entry {F} dst sh args tail(s t:state 64 F) q:
code s=guest_table ->excludes_site directory_lookup_mark directory_below tail=true ->
reached(DecCall dst sh(strlit "htab_get")args tail)s q t ->directory_lookup_mark q=true ->t=s.
Proof.
intros C Safe At Mark;destruct(reach_first _ _ _ _ At)as[(_ & E)|(p & u & Edge & More)];[congruence|].
assert(Cu:code u=guest_table)by(eapply path_code;[exact C|eapply reached_child;[apply reached_root|exact Edge]]).
assert(X:excludes_site directory_lookup_mark directory_below p=true).
{ inversion Edge;subst;[eapply excluded_body;[exact directory_lookup_excluded|exact C|eassumption|reflexivity]|assumption]. }
pose proof(excluded_reach _ _ directory_lookup_excluded _ _ _ _ Cu X More);congruence.
Qed.
Definition first_tail(p:prog 64):=match p with DecCall _ _ _ _ next=>next|_=>Skip end.
Local Abbreviation ensure := (function_body guestFn_bal_ensure_account).
Lemma vector_directory_frame {F} root(s t:state 64 F) q key:
List.In root vector_bodies ->code s=guest_table ->has_word s(strlit "addr")key ->
reached root s q t ->(q=ensure \/q=removal_lookup false) ->
state_frame t=state_frame s /\has_word t(strlit "addr")key.
Proof.
intros V C Key At Which.
assert(Mark:directory_lookup_mark q=true)by(destruct Which as[->| ->];reflexivity).
assert(Tail:excludes_site directory_lookup_mark directory_below(first_tail root)=true)by(destruct V as[<-|[<-|[<-|[<-|[]]]]];reflexivity).
assert(Entry:root=removal_lookup false \/root=DecCall(strlit "ad")One(strlit "bal_ensure_account")[loc "addr"](first_tail root))
by(destruct V as[<-|[<-|[<-|[<-|[]]]]];first[left;reflexivity|right;reflexivity]).
destruct Entry as[->|R].
- assert(E:t=s)by(eapply lookup_only_at_entry;[exact C|exact Tail|exact At|exact Mark]);subst;auto.
- remember(first_tail root)as tail;clear Heqtail;subst root.
destruct(reach_first _ _ _ _ At)as[(E & _)|(p & u & Edge & More)];[subst q;discriminate Mark|].
assert(Cu:code u=guest_table)by(eapply path_code;[exact C|eapply reached_child;[apply reached_root|exact Edge]]).
inversion Edge;subst.
+ match goal with H:Qz7e.entry_call _ _ _ _ _ _ |- _=>destruct H as(vals & Args & Look & Tick)end.
change(extra.OPT_MMAP(eval s)[loc "addr"]=Some vals)in Args;cbn [extra.OPT_MMAP]in Args;change(eval s(loc "addr")=Some(ValWord key))in Key;rewrite Key in Args;injection Args as <-.
assert(Decl:FLOOKUP guest_table(strlit "bal_ensure_account")=Some([(strlit "addr",One)],(ensure,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite C,Decl in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- _|discriminate Look].
lazymatch type of More with reached (DecCall ?dst ?sh _ ?args ?body) ?en _ _=>assert(E:t=en)by(exact(lookup_only_at_entry dst sh args body en t q Cu eq_refl More Mark))end;subst t;split;reflexivity.
+ pose proof(excluded_reach _ _ directory_lookup_excluded _ _ _ _ Cu Tail More);congruence.
Qed.
End Qz1524.

Module Qz1525.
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
Import Qz5 Qz3 Qz1 Qz7f Qzdb Qz49 Qz4c Qz4d Qz172 Qz64 Qzd8.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Import Qz95b Qza18 Qz63 Qz17 Qz162 Qz4b Qz15f Qza4 Qz14f Qz46 Qz8c Qz3c.
Import Qz10a5 Qz2a0.
Import Qz13dc.
Import Qz13dd Qz39b Qz10a8.
Import Qz13de Qzfe6.
Import Qz141a Qz10a9 Qz638.
Import Qz141b Qz4c Qz7f Qzdb.
Import Qzfe4 Qz141c Qz7e Qz684 Qz50.
Import alignment.
Import Parameters.
Import Qz63c Qz6b0 Qz6af Qz681 Qz183 Qz15f Qz46.
Import Qz141d Qz630.
Import Qz141e Qz1421 Qz1422.

Import Qz1423 Qz68d.
Import Qz69e Qz1427 Qz1424 Qz1a3 Qz1425 Qz13e5 Qz2f5.
Local Opaque guestAst.
Import Qz1429 Qz14a6 Qz1428 Qz14a7 Qz1d Qz66d Qz67b.
Import Qz2ff Qz14a8 Qz14a9.
Import Qz14b4 Qz14b6 Qz1430 Qz14b7 Qz14b8 Qz12.
Import Qz14b9 Qz14b2 Qz2f4 Qz320 Qz39b Qz13de.
Import Qz14ba Qz14bb.
Import Qz14bc Qz1524 Qz1490 Qz1523.
Theorem directory_at_vector_entry {F} root(s t:state 64 F) q frame:
List.In root vector_bodies ->code s=guest_table ->framed_directory_entry s frame ->reached root s q t ->
(q=function_body guestFn_bal_ensure_account \/q=removal_lookup false) ->framed_directory_entry t frame.
Proof.
intros V C (hp & tab & key & segments & regions & H & A & Hi & Lo & Name & Key & I & Bounds & Query & Fit & Bound & Away & Coverage) At Which.
destruct(vector_directory_frame root s t q key V C Key At Which)as(Fr & K).
exists hp,tab,key,segments,regions;split;[change(heap_ptr_at(state_frame t)hp);rewrite Fr;exact H|split;[exact A|split;[exact Hi|split;[exact Lo|split]]]].
- change(FLOOKUP(globals(state_frame t))(strlit "bal_accounts")=Some(ValWord tab));rewrite Fr;exact Name.
- split;[exact K|split;[change(builder_index(state_frame t)hp tab 20 24 segments(fun u=>resident_account_lists u regions));rewrite Fr;exact I|]].
exact(conj Bounds(conj Query(conj Fit(conj Bound(conj Away Coverage))))).
Qed.
End Qz1525.

Module Qz1526.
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
Import Qz5 Qz3 Qz1 Qz7f Qzdb Qz49 Qz4c Qz4d Qz172 Qz64 Qzd8.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Import Qz95b Qza18 Qz63 Qz17 Qz162 Qz4b Qz15f Qza4 Qz14f Qz46 Qz8c Qz3c.
Import Qz10a5 Qz2a0.
Import Qz13dc.
Import Qz13dd Qz39b Qz10a8.
Import Qz13de Qzfe6.
Import Qz141a Qz10a9 Qz638.
Import Qz141b Qz4c Qz7f Qzdb.
Import Qzfe4 Qz141c Qz7e Qz684 Qz50.
Import alignment.
Import Parameters.
Import Qz63c Qz6b0 Qz6af Qz183 Qz15f Qz46.
Import Qz141d Qz630.
Import Qz141e.

Import Qz5c4 Qz681 Qz67a Qz69e Qz680 Qz67b Qz5c5 Qz17.
Import Qz2ff Qz1a3 Qz19d Qz1424 Qz1421 Qz1425 Qz1426 Qz1422 Qz13e5 Qz2f5.
Import list.
Import Qz1427 Qz159.
Local Opaque guestAst.
Import Qz68b Qz161 Qz5f7 Qz4c1.
Import Qz68d Qz689.
Import Qz14b1 Qz14b0 Qz320 Qz2f4 Qz31f Qz14af Qz5f5 Qz634.
Import Qz14b2.
Import Qz12 Qz14b3 Qz186 Qz15b.
Import Qz141f.
Import Qz1b Qz195 Qz1423.
Import Qz60.
Import Qz661 Qz4be Qz687 Qz1d.
Import Qz142f Qz29e Qz384.
Definition nonce_list_entry:=Dec(strlit "l")One(header_load(strlit "ad")24)nonce_count_entry.
Definition nonce_route:=[binding_tail;declaration_tail].
Definition nonce_count_mark(p:prog 64):=match p with
|Dec n _ _ (Dec ptr _ _ (Dec i _ _ (Seq(While _ _) (DecCall _ _ f [Var Local _;Const sz] _))))=>
bool_decide(n=strlit "n" /\ptr=strlit "p" /\i=strlit "i" /\f=strlit "lst_push" /\w2n sz=16)
|_=>false end.
Example nonce_route_checked:unique_route nonce_route nonce_count_mark(function_body guestFn_add_nonce_change)nonce_count_entry /\scope_route nonce_route nonce_count_mark system_incorporate_call.
Proof. vm_compute;repeat split;reflexivity. Qed.
End Qz1526.

Module Qz1527.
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
Import Qz5 Qz3 Qz1 Qz7f Qzdb Qz49 Qz4c Qz4d Qz172 Qz64 Qzd8.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Import Qz95b Qza18 Qz63 Qz17 Qz162 Qz4b Qz15f Qza4 Qz14f Qz46 Qz8c Qz3c.
Import Qz10a5 Qz2a0.
Import Qz13dc.
Import Qz13dd Qz39b Qz10a8.
Import Qz13de Qzfe6.
Import Qz141a Qz10a9 Qz638.
Import Qz141b Qz4c Qz7f Qzdb.
Import Qzfe4 Qz141c Qz7e Qz684 Qz50.
Import alignment.
Import Parameters.
Import Qz63c Qz6b0 Qz6af Qz183 Qz15f Qz46.
Import Qz141d Qz630.
Import Qz141e.

Import Qz5c4 Qz681 Qz67a Qz69e Qz680 Qz67b Qz5c5 Qz17.
Import Qz2ff Qz1a3 Qz19d Qz1424 Qz1421 Qz1425 Qz1426 Qz1422 Qz13e5 Qz2f5.
Import list.
Import Qz1427 Qz159.
Local Opaque guestAst.
Import Qz68b Qz161 Qz5f7 Qz4c1.
Import Qz68d Qz689.
Import Qz14b1 Qz14b0 Qz320 Qz2f4 Qz31f Qz14af Qz5f5 Qz634.
Import Qz14b2.
Import Qz12 Qz14b3 Qz186 Qz15b.
Import Qz141f.
Import Qz1b Qz195 Qz1423.
Import Qz60.
Import Qz661 Qz4be Qz687 Qz1d.
Import Qz142f Qz29e Qz384.
Import Qz1526 Qz1490.
Theorem vector_nonce_account_origin {F} root(start before caller:state 64 F)l:
List.In root vector_bodies ->code start=guest_table ->reached Qz1d.entry_call start root before ->
reached root before nonce_count_entry caller ->has_word caller(strlit "l")l ->
exists en fin ad,reached root before(function_body guestFn_bal_ensure_account)en /\
evaluate(function_body guestFn_bal_ensure_account,en)=(Some(panSem.Return(ValWord ad)),fin) /\
state_frame caller=state_frame fin /\gas_cell fin ad 24=Word l.
Proof.
intros V C Enter Here L.
assert(Scope:scope_route nonce_route nonce_count_mark root)by(destruct V as[<-|[<-|[<-|[<-|[]]]]];vm_compute;repeat split;reflexivity).
destruct(recover_scoped_route _ _ _ _ _ _ _ _ (proj1 nonce_route_checked)Scope C Enter Here)
as(x & X & p & a & D & Bind & q & b & E & DecStep & Id & End).
change(Some nonce_list_entry=Some p)in D;injection D as <-.
change(Some nonce_count_entry=Some q)in E;injection E as <-;subst b.
unfold nonce_list_entry in DecStep;inversion DecStep;subst.
match goal with H:eval _ _=Some ?v |- _=>unfold has_word in L;cbn [set_var set_locals locals]in L;rewrite FLOOKUP_UPDATE in L;change(Some v=Some(ValWord l))in L;injection L as -> end.
change(child_run (DecCall(strlit "ad")One(strlit "bal_ensure_account")[loc "addr"]nonce_list_entry)x nonce_list_entry a)in Bind.
inversion Bind;subst.
all:match goal with H:Qz7e.entry_call _ _ _ _ _ _ |- _=>pose proof H as Ent;destruct H as(vs & Args & Look & Tick);unfold lookup_code in Look;rewrite(path_code _ _ (path_code _ _ C _ _ Enter) _ _ X)in Look end.
all:assert(Decl:FLOOKUP guest_table(strlit "bal_ensure_account")=Some([(strlit "addr",One)],(function_body guestFn_bal_ensure_account,One)))by(vm_compute;reflexivity);rewrite Decl in Look;destruct(_ && _)%bool in Look;[|discriminate Look].
- discriminate Look.
- injection Look as <- _ Ty;destruct val as[[ad]| |];try discriminate Ty.
match goal with H:eval ?u _=Some(ValWord l) |- _=>destruct(local_field_pointer u (strlit "ad") 24 l H)as(other & A & Slot) end.
unfold has_word in A;cbn [set_var set_locals locals]in A;rewrite FLOOKUP_UPDATE in A;injection A as <-.
eexists _,_,_;split;[eapply reached_child;[exact X|eapply bound_run;exact Ent]|split;[eassumption|split;[reflexivity|exact Slot]]].
Qed.
End Qz1527.

Module Qz1528.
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
Import Qz5 Qz3 Qz1 Qz7f Qzdb Qz49 Qz4c Qz4d Qz172 Qz64 Qzd8.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Import Qz95b Qza18 Qz63 Qz17 Qz162 Qz4b Qz15f Qza4 Qz14f Qz46 Qz8c Qz3c.
Import Qz10a5 Qz2a0.
Import Qz13dc.
Import Qz13dd Qz39b Qz10a8.
Import Qz13de Qzfe6.
Import Qz141a Qz10a9 Qz638.
Import Qz141b Qz4c Qz7f Qzdb.
Import Qzfe4 Qz141c Qz7e Qz684 Qz50.
Import alignment.
Import Parameters.
Import Qz63c Qz6b0 Qz6af Qz681 Qz183 Qz15f Qz46.
Import Qz141d Qz630.
Import Qz141e Qz1421 Qz1422.

Import Qz1423 Qz68d.
Import Qz69e Qz1427 Qz1424 Qz1a3 Qz1425 Qz13e5 Qz2f5.
Local Opaque guestAst.
Import Qz1429 Qz14a6 Qz1428 Qz14a7 Qz1d Qz66d Qz67b.
Import Qz2ff Qz14a8 Qz14a9.
Import Qz14b4 Qz14b6 Qz1430 Qz14b7 Qz14b8 Qz12.
Import Qz14b9 Qz14b2 Qz2f4 Qz320 Qz39b Qz13de.
Import Qz14bb Qz1527 Qz1490 Qz142f.
Theorem resident_vector_nonce {F} root(start before:state 64 F) frame:
List.In root vector_bodies ->mapped start ->base_addr start=n2w sourceBase ->reached Qz1d.entry_call start root before ->
(forall en,reached root before(function_body guestFn_bal_ensure_account)en ->resident_directory_entry en frame) ->
forall u l,reached root before nonce_count_entry u ->has_word u(strlit "l")l ->forall h,heap_ptr_at u h ->nonce_scan_layout u l h frame.
Proof.
intros Root M B Enter Directory u l At L h Ptr.
destruct(vector_nonce_account_origin root start before u l Root (proj1 M) Enter At L)
as(en & fin & ad & Here & Run & Fr & Slot).
destruct(Directory en Here)as(hp & accounts & key & segments & residents & H & A & Hi & Lo & Table & Key & I & Bounds & Query & Fit & Bound & Away).
destruct(ensure_resident_account start en fin hp accounts key ad segments residents M B (reached_trans _ _ _ _ _ _ Enter Here)
H A Hi Lo Table Key I Bounds Query Fit Run)as(next & more & regions & P & Align & Room & Ext & Sized & Index & (_ & Nonce & _) & G).
assert(P':heap_ptr_at u next)by(change(heap_ptr_at(state_frame u)next);rewrite Fr;exact P).
unfold heap_ptr_at in Ptr,P';rewrite Ptr in P';injection P' as <-.
destruct(resident_list_at_use fin regions ad 24 16 l h frame Nonce Slot)as(data & n & cap & Before & Layout).
- intros x X;specialize(Bound x X);lia.
- intros x X b len R;destruct G as[->|(stop & Size & ->)];[exact(Away x X b len R)|].
destruct R as[R|(-> & ->)];[exact(Away x X b len R)|left;exact(Bound x X)].
- exists data,n,cap;change(builder_list_layout(state_frame u)l data h n cap 16 frame);rewrite Fr;exact Layout.
Qed.
End Qz1528.

Module Qz1529.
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
Import Qz5 Qz3 Qz1 Qz195 Qz15f Qz46 Qz4d Qz49 Qz2a0 Qz8c Qz4c Qz885 Qza4 Qz60.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Qz13da Qz131 Qz6f Qz1b.
Import Qz13db Qz3e Qz50 Qz154 Qz31.
Import Qz13de Qz13df Qz7f Qzdb Qz172 Qz95b Qz39b Qz10a8 Qz17 Qz4b Qz684 Qz1a3 Qz162 Qz4c Qz63.
Import Qz159 Qz13e1 Qzc2c Qz1a2 Qz7e Qz19d.
Import Qz14ad Qz142b Qz142c.
Import Qz14ae Qz1465 Qz194.
Import Qz31f Qz14af Qz4d1 Qz46b Qz2f4 Qz320 Qz5f5 Qz634.
Import Qz14b0 Qz1490 Qz14b2.
Definition storage_upsert(p:prog 64):=match p with
|DecCall _ _ f [Var Local _;_;_] _=>bool_decide(f=strlit "lst_upsert_idx")|_=>false end.
Example storage_upsert_closed:forallb(excluded_entry storage_upsert vector_member)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma vector_upsert_root root:List.In root vector_bodies ->
excludes_site(disallowed_parent upsert_head(fun _=>false))(fun _=>true)root=true /\upsert_head root=false /\
excludes_site storage_upsert vector_member root=true /\
List.Forall(fun p=>exists kind,p=row_update kind)(collect_sites(Qz4d1.invokes_name(strlit "lst_upsert_idx"))root).
Proof.
intros[<-|[<-|[<-|[<-|[]]]]];repeat split;try reflexivity;
repeat constructor;first[exists BalanceRow;reflexivity|exists CodeRow;reflexivity].
Qed.
Theorem vector_upsert_caller {F} root(before en:state 64 F)l:
List.In root vector_bodies ->code before=guest_table ->reached root before(function_body guestFn_lst_upsert_idx)en ->has_word en(strlit "l")l ->
exists kind caller,reached root before(row_update kind)caller /\eval caller(row_list kind)=Some(ValWord l) /\
has_word en(strlit "esz")(n2w(row_width kind)) /\state_frame en=state_frame caller /\kind<>StorageRow.
Proof.
intros Root C At L;pose proof(vector_upsert_root _ Root)as(Safe & Off & NoStorage & Sites);destruct upsert_entry_checked as(D & Parents).
destruct(reached_incoming upsert_head (fun _=>false) upsert_name D Parents root before en _ C Safe Off At eq_refl)
as(site & caller & Visit & _ & [Bad|(fn & args & ls & rt & Name & Here & (vals & A & Look & Tick) & ->)]);[discriminate Bad|].
apply bool_decide_spec in Name;subst fn.
assert(Mark:Qz4d1.invokes_name(strlit "lst_upsert_idx")site=true).
{ destruct site;cbn[calls_here]in Here;try contradiction;destruct Here as[-> _];reflexivity. }
pose proof(reached_selected _ _ _ _ _ C Visit Mark)as Member.
assert(Kind:exists kind,site=row_update kind).
{ apply in_app_or in Member;destruct Member as[Own|Global].
- rewrite List.Forall_forall in Sites;exact(Sites site Own).
- assert(All:List.In site(guest_sites(Qz4d1.invokes_name(strlit "lst_upsert_idx"))system_incorporate_call))by(apply in_or_app;right;exact Global).
pose proof upsert_calls_checked as AllKinds;rewrite List.Forall_forall in AllKinds;exact(AllKinds site All). }
destruct Kind as(kind & ->).
assert(K:kind<>StorageRow)by(intro E;subst kind;pose proof(excluded_reach storage_upsert vector_member storage_upsert_closed root before _ caller C NoStorage Visit)as Abs;discriminate Abs).
change(strlit "lst_upsert_idx"=strlit "lst_upsert_idx" /\[row_list kind;Const(n2w(row_width kind));loc "idx"]=args)in Here;destruct Here as[_ <-].
cbn [extra.OPT_MMAP]in A;destruct(eval caller(row_list kind))as[v|]eqn:Arg in A;[|discriminate A];destruct(eval caller(loc "idx"))as[idx|]in A;[injection A as <-|discriminate A].
assert(Decl:FLOOKUP guest_table(strlit "lst_upsert_idx")=Some([(strlit "l",One);(strlit "esz",One);(strlit "idx",One)],(function_body guestFn_lst_upsert_idx,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(path_code _ _ C _ _ Visit),Decl in Look;destruct(_ && _)%bool in Look;[injection Look as <- _|discriminate Look].
change(Some v=Some(ValWord l))in L;injection L as ->.
exists kind,caller;repeat split;try assumption;reflexivity.
Qed.
End Qz1529.

Module Qz152a.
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
Import Qz5 Qz3 Qz1 Qz195 Qz15f Qz46 Qz4d Qz49 Qz2a0 Qz8c Qz4c Qz885 Qza4 Qz60.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Qz13da Qz131 Qz6f Qz1b.
Import Qz13db Qz3e Qz50 Qz154 Qz31.
Import Qz13de Qz13df Qz7f Qzdb Qz172 Qz95b Qz39b Qz10a8 Qz17 Qz4b Qz684 Qz1a3 Qz162 Qz4c Qz63.
Import Qz159 Qz13e1 Qzc2c Qz1a2 Qz7e Qz19d.
Import Qz14ad Qz142b Qz142c.
Import Qz14ae Qz1465 Qz194.
Import Qz31f Qz14af Qz4d1 Qz46b Qz2f4 Qz320 Qz5f5 Qz634.
Import Qz14b0 Qz1490 Qz14b2.
Import Qz1529 Qz14bb Qz14b1 Qz1d Qz2ff.
Theorem resident_vector_upsert {F} root(start before:state 64 F) frame:
List.In root vector_bodies ->mapped start ->base_addr start=n2w sourceBase ->reached Qz1d.entry_call start root before ->
(forall en,reached root before(function_body guestFn_bal_ensure_account)en ->resident_directory_entry en frame) ->
forall width,width=24 \/width=40 ->forall u l,reached root before(function_body guestFn_lst_upsert_idx)u ->
has_word u(strlit "l")l ->has_word u(strlit "esz")(n2w width) ->forall hp,heap_ptr_at u hp ->
exists data count cap,builder_list_layout u l data hp count cap width frame.
Proof.
intros Root M B Enter Directory width Width u l Here L W hp Ptr.
destruct(vector_upsert_caller root before u l Root (proj1(path_mapped _ _ _ _ M Enter)) Here L)
as(kind & caller & At & Arg & Size & Fr & Kind).
assert(Eq:width=row_width kind).
{ unfold has_word in W,Size;rewrite W in Size;injection Size as E;destruct Width as[->| ->];destruct kind;try reflexivity;discriminate E. }
subst width;assert(Safe:excludes_site(disallowed_parent account_upsert account_binding)(fun _=>true)root=true /\account_upsert root=false)
by(destruct Root as[<-|[<-|[<-|[<-|[]]]]];split;reflexivity).
pose proof(row_list_source kind caller l Arg)as Src.
destruct kind;[| |contradiction];destruct Src as(ad & Ad & Slot).
- destruct(resident_account_row_layout root start before caller (row_update BalanceRow) frame ad 16 40 l M B Enter (proj1 Safe)(proj2 Safe) Directory At eq_refl Ad (or_introl(conj eq_refl eq_refl)) Slot) as(h & data & n & cap & P & Order & Layout).
assert(P':heap_ptr_at u h)by(change(heap_ptr_at(state_frame u)h);rewrite Fr;exact P);unfold heap_ptr_at in Ptr,P';rewrite Ptr in P';injection P' as <-;exists data,n,cap;change(builder_list_layout(state_frame u) l data hp n cap 40 frame);rewrite Fr;exact Layout.
- destruct(resident_account_row_layout root start before caller (row_update CodeRow) frame ad 32 24 l M B Enter (proj1 Safe)(proj2 Safe) Directory At eq_refl Ad (or_intror(conj eq_refl eq_refl)) Slot) as(h & data & n & cap & P & Order & Layout).
all:assert(P':heap_ptr_at u h)by(change(heap_ptr_at(state_frame u)h);rewrite Fr;exact P);
unfold heap_ptr_at in Ptr,P';rewrite Ptr in P';injection P' as <-;
exists data,n,cap;change(builder_list_layout(state_frame u) l data hp n cap 24 frame);rewrite Fr;exact Layout.
Qed.
End Qz152a.

Module Qz152b.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1490 Qz149c Qz1492 Qz143f Qz1467 Qz13de Qz13e1 Qz142f Qz142a Qz14b3 Qz634 Qz5f9 Qz1 Qz17 Qz2ff Qz5 Qz3 Qz7e Qz19d Qz1a3 Qz39b Qz4b Qz162.
Open Scope N_scope.
Local Abbreviation setter := (function_body guestFn_htab_set).
Import Qz1227 Qzd6c Qz9fd.
Import Parameters.
Import Qz5f6 Qz14bc Qz14bb Qz1528 Qz152a Qz1d Qz634 Qz5dd Qz1460 Qz1461 Qz1462 Qz1463 Qz142b Qz142c Qz5f7 Qz148f.
Theorem directory_vector_change {F}(start b u z:state 64 F) frame f(vs:list(panSem.v 64)) cmd ls rt rv hp:
mapped start ->base_addr start=n2w sourceBase ->reached Qz1d.entry_call start builder_incorporation_call b ->
List.In f vector_names ->lookup_code guest_table f vs=Some(cmd,(ls,rt)) ->reached builder_incorporation_call b cmd u ->
heap_ptr_at u hp ->w2n hp<=w2n heap_limit ->
(forall en,reached cmd u(function_body guestFn_bal_ensure_account)en ->framed_directory_entry en frame) ->
(forall en,reached cmd u(function_body guestFn_bal_list_remove_idx)en ->removal_list_layout en frame) ->
evaluate(cmd,u)=(Some(panSem.Return rv),z) ->forall a,cells frame a ->memory z a=memory u a.
Proof.
intros M B Enter Names Look At H Hi Directory Remove Run.
pose proof(path_mapped _ _ _ _ M Enter)as Mb;pose proof(path_mapped _ _ _ _ Mb At)as Mu.
pose proof(reached_trans _ _ _ _ _ _ Enter At)as Root.
assert(V:List.In cmd vector_bodies).
{ destruct Names as[<-|[<-|[<-|[<-|[]]]]];first[lookup_merge_table_body Look (function_body guestFn_add_balance_change)|lookup_merge_table_body Look (function_body guestFn_add_nonce_change)|lookup_merge_table_body Look (function_body guestFn_add_code_change)|lookup_merge_table_body Look (function_body guestFn_bal_remove_change)];cbn[vector_bodies map List.In];tauto. }
assert(Read:forall en,reached cmd u(function_body guestFn_bal_ensure_account)en ->resident_directory_entry en frame)
by(intros en Here;apply framed_directory_readable;apply Directory;assumption).
assert(Ensure:forall en fin ret,reached cmd u(function_body guestFn_bal_ensure_account)en ->evaluate(function_body guestFn_bal_ensure_account,en)=(Some(panSem.Return ret),fin) ->forall a,cells frame a ->memory fin a=memory en a).
{ intros en fin ret Here;exact(account_setup_frame start en fin frame ret M B (reached_trans _ _ _ _ _ _ Root Here)(Directory en Here)). }
destruct(vector_body_facts cmd V)as(_ & _ & _ & Safe & _).
assert(Floor:forall q en,reached cmd u q en ->builder_list_observer q=true ->exists h,heap_ptr_at en h /\w2n hp<=w2n h<=w2n heap_limit).
{ intros q en Here Obs;exact(observed_output_floor builder_list_observer cmd u en q (w2n hp) builder_list_observed (proj1 Mu) Safe (ex_intro _ hp(conj H(conj(N.le_refl _)Hi))) Here Obs). }
assert(Push:forall width,width=24 \/width=40 ->forall en fin ret l idx,reached cmd u(function_body guestFn_lst_upsert_idx)en ->
has_word en(strlit "l")l ->has_word en(strlit "idx")idx ->has_word en(strlit "esz")(n2w width) ->evaluate(function_body guestFn_lst_upsert_idx,en)=(Some(panSem.Return ret),fin) ->upsert_cell_result en fin width frame ret).
{ intros width W en fin ret l idx Here L I Size Eval;destruct(Floor _ en Here eq_refl)as(h & Ptr & Grow & Top).
destruct(resident_vector_upsert cmd start u frame V M B Root Read width W en l Here L Size h Ptr)as(d & n & cap & Layout).
exact(builder_upsert_slot en fin l d h n cap width frame idx ret (path_mapped _ _ _ _ Mu Here) Ptr Top L Size I Layout Eval). }
assert(Nonce:forall en l,reached cmd u nonce_count_entry en ->has_word en(strlit "l")l ->exists h,heap_ptr_at en h /\w2n h<=w2n heap_limit /\nonce_scan_layout en l h frame).
{ intros en l Here L;destruct(Floor _ en Here eq_refl)as(h & Ptr & Grow & Top);exists h;exact(conj Ptr(conj Top(resident_vector_nonce cmd start u frame V M B Root Read en l Here L h Ptr))). }
pose proof(reached_root cmd u)as Self;destruct Names as[<-|[<-|[<-|[<-|[]]]]].
- lookup_merge_table_body Look (function_body guestFn_add_balance_change).
destruct(reached_balance_change_values b u (proj1 Mb) At)as(payload & Value & Shape).
exact(builder_change_balance _ u u z frame payload rv (proj1 Mu) Self Value Shape Ensure (Push 40 (or_intror eq_refl)) Run).
- lookup_merge_table_body Look (function_body guestFn_add_nonce_change).
destruct(reached_nonce_change_values b u (proj1 Mb) At)as(idx & val & Id & N).
exact(builder_change_nonce _ u u z frame idx val rv Mu Self Id N Ensure Nonce Run).
- lookup_merge_table_body Look (function_body guestFn_add_code_change).
destruct(reached_code_change_values b u (proj1 Mb) At)as(c & n & C & Nn).
exact(builder_change_code _ u u z frame c n rv (proj1 Mu) Self C Nn Ensure (Push 24 (or_introl eq_refl)) Run).
- lookup_merge_table_body Look (function_body guestFn_bal_remove_change).
refine(builder_removal_frames _ u z frame rv (or_introl eq_refl) (proj1 Mu) Remove _ Run).
intros en fin Here;exact(False_rect _ (vector_no_delete _ u en V (proj1 Mu) Here)).
Qed.
End Qz152b.

Module Qz152c.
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
Import Qz1522 Qz195 Qz661 Qz4be Qz687 Qz689 Qz1d Qz5f5 Qz7e Qz19d Qz5 Qz3 Qz1 Qz68d Qz50.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Qz1523 Qz4bf.
Lemma removal_seq_first {F} p q (s t:state 64 F):q<>p ->child_run(Seq p q)s p t ->s=t.
Proof. intros Other E;inversion E;subst;congruence. Qed.
Lemma removal_seq_second {F} p q (s t:state 64 F):p<>q ->child_run(Seq p q)s q t ->evaluate(p,s)=(None,t).
Proof. intros Other E;inversion E;subst;congruence. Qed.
Theorem scoped_removal_lookup {F} root storage(start before caller:state 64 F)ptr:
scope_route removal_route (removal_mark storage) root ->code start=guest_table ->reached Qz1d.entry_call start root before ->
reached root before(removal_call storage)caller ->eval caller(RField 1(Var Local(removal_row storage)))=Some(ValWord ptr) ->
exists x en ret tab key,reached root before(removal_lookup storage)x /\
eval x(removal_table storage)=Some(ValWord tab) /\eval x(removal_key storage)=Some(ValWord key) /\
reached root before(function_body guestFn_htab_get)en /\
has_word en(strlit "t")tab /\has_word en(strlit "key")key /\state_frame en=state_frame x /\
evaluate(function_body guestFn_htab_get,en)=(Some(panSem.Return(panSem.RStruct[ValWord(n2w 1);ValWord ptr])),ret) /\state_frame caller=state_frame x.
Proof.
intros Scope C Enter Here Read.
destruct(recover_scoped_route _ _ _ _ _ _ _ _ (proj1(removal_route_checked storage))Scope C Enter Here)
as(x & X & p & a & D & Bind & q & b & E & SeqStep & j & c & J & LeftStep & Id & End).
change(Some(removal_choice storage)=Some p)in D;injection D as <-.
change(Some(removal_tail storage)=Some q)in E;injection E as <-.
change(Some(removal_call storage)=Some j)in J;injection J as <-;subst c.
pose proof(removal_seq_first (removal_call storage)(removal_after storage) _ _ ltac:(intro Eq;destruct storage;discriminate Eq) LeftStep)as Same;subst b.
pose proof(removal_seq_second (removal_guard storage)(removal_tail storage) _ _ ltac:(discriminate) SeqStep)as GuardRun.
pose proof(path_code _ _ (path_code _ _ C _ _ Enter) _ _ X)as Cx.
destruct(installed_binding_edge _ _ _ _ _ _ _ _ x a (proj1(removal_route_checked storage)) Cx Bind)
as(body & ls & rt & val & u & Ent & Get & ->).
pose proof Ent as(vs & Args & Look & Tick);unfold lookup_code in Look;rewrite Cx,get_decl in Look.
cbn [extra.OPT_MMAP]in Args;destruct(eval x(removal_table storage))as[tv|]eqn:T in Args;[|discriminate Args];destruct(eval x(removal_key storage))as[kv|]eqn:K in Args;[injection Args as <-|discriminate Args].
destruct(_ && _)%bool eqn:B in Look;[injection Look as <- <- <-|discriminate Look].
apply Bool.andb_true_iff in B as(_ & S);apply bool_decide_spec in S;inversion S as[|? ? ? ? Ty Rest];subst;inversion Rest as[|? ? ? ? Ky _];subst.
destruct tv as[[tab]| |];try discriminate Ty;destruct kv as[[key]| |];try discriminate Ky.
lazymatch type of Get with evaluate(_,?en)=_=>set(get:=en)in * end.
lazymatch type of GuardRun with evaluate(_,?choice)=_=>set(bound:=choice)in * end.
assert(Row:FLOOKUP(locals bound)(removal_row storage)=Some val)by(unfold bound;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence);
destruct(lookup_return_value get u val Get)as[Missing|(st & v & Site & Value & Hit)];
rewrite evaluate_eqn in GuardRun;cbn [removal_guard evaluate_body eval]in GuardRun;rewrite Row in GuardRun.
+ rewrite Missing in GuardRun;change(evaluate(removal_return,bound)=(None,caller))in GuardRun.
unfold removal_return in GuardRun;rewrite(evaluate_eqn(panLang.Return _))in GuardRun;discriminate GuardRun.
+ rewrite Hit in GuardRun;change(evaluate(Skip,bound)=(None,caller))in GuardRun;rewrite evaluate_eqn in GuardRun;injection GuardRun as <-.
rewrite Hit in Row.
cbn [eval]in Read;rewrite Row in Read;change(Some v=Some(ValWord ptr))in Read;injection Read as ->.
rewrite Hit in *;exists x,get,u,tab,key;split;[exact X|split;[exact T|split;[exact K|split;[eapply reached_child;[exact X|unfold removal_lookup;eapply bound_run;exact Ent]|]]]].
split;[reflexivity|split;[reflexivity|split;[reflexivity|split;[eassumption|]]]].
exact(get_return_frame get u _ (path_code _ _ (path_code _ _ C _ _ Enter) _ _ X) ltac:(eassumption)).
Qed.
End Qz152c.

Module Qz152d.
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
Import Qz195 Qz5 Qz3 Qz7e Qz19d Qz1 Qz4d1 Qz46b Qz320 Qz2f4 Qz31f Qz5f5.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Definition account_change_args off width:list(exp 64):=[loc "addr";Const(n2w off);Const(n2w width);loc "idx"].
Definition account_change_call off width:=Call(Some(None,None))(strlit "bal_remove_change")(account_change_args off width).
Definition account_change_head(p:prog 64):=match p with
|DecCall _ _ f _ (Seq(If _ _ _) (Seq(Call _ g _) (panLang.Return _)))=>bool_decide(f=strlit "htab_get" /\g=strlit "bal_list_remove_idx")
|_=>false end.
Definition change_name(f:funname):=bool_decide(f=strlit "bal_remove_change").
Definition change_field off width:=(off=16 /\width=40) \/(off=24 /\width=16) \/(off=32 /\width=24).
Example change_origins:forallb(declaration_origin account_change_head change_name)(functions guestAst)=true /\
forallb(excluded_entry(disallowed_parent account_change_head(fun _=>false))(fun _=>true))(functions guestAst)=true.
Proof. vm_compute;split;reflexivity. Qed.
Example change_calls:guest_sites(Qz4d1.invokes_name(strlit "bal_remove_change"))system_incorporate_call=
[account_change_call 16 40;account_change_call 24 16;account_change_call 32 24].
Proof. vm_compute;reflexivity. Qed.
Theorem account_change_field {F}(before en:state 64 F):
code before=guest_table ->reached system_incorporate_call before(function_body guestFn_bal_remove_change)en ->
exists off width,change_field off width /\has_word en(strlit "which")(n2w off) /\has_word en(strlit "esz")(n2w width).
Proof.
intros C At;destruct change_origins as(D & Parents).
destruct(reached_incoming account_change_head (fun _=>false) change_name D Parents system_incorporate_call before en _ C eq_refl eq_refl At eq_refl)
as(site & caller & Visit & _ & [Bad|(fn & args & ls & rt & Name & Here & (vals & A & Look & Tick) & ->)]);[discriminate Bad|].
apply bool_decide_spec in Name;subst fn.
assert(Mark:Qz4d1.invokes_name(strlit "bal_remove_change")site=true).
{ destruct site;cbn[calls_here]in Here;try contradiction;destruct Here as[-> _];reflexivity. }
pose proof(reached_selected _ _ _ _ _ C Visit Mark)as Member;rewrite change_calls in Member.
assert(Caller:exists off width,change_field off width /\site=account_change_call off width).
{ destruct Member as[<-|[<-|[<-|[]]]];[exists 16,40|exists 24,16|exists 32,24];unfold change_field;intuition. }
destruct Caller as(off & width & Shape & ->);change(strlit "bal_remove_change"=strlit "bal_remove_change" /\account_change_args off width=args)in Here;destruct Here as[_ <-].
assert(Decl:FLOOKUP guest_table(strlit "bal_remove_change")=Some([(strlit "addr",One);(strlit "which",One);(strlit "esz",One);(strlit "idx",One)],(function_body guestFn_bal_remove_change,One)))by(vm_compute;reflexivity).
cbn [account_change_args extra.OPT_MMAP loc eval]in A;destruct(FLOOKUP(locals caller)(strlit "addr"))in A;[|discriminate A];destruct(FLOOKUP(locals caller)(strlit "idx"))in A;[injection A as <-|discriminate A].
unfold lookup_code in Look;rewrite(path_code _ _ C _ _ Visit),Decl in Look;destruct(_ && _)%bool in Look;[injection Look as <- _|discriminate Look].
exists off,width;split;[exact Shape|split;reflexivity].
Qed.
End Qz152d.

Module Qz152e.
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
Import Qz1522 Qz195 Qz661 Qz4be Qz687 Qz689 Qz1d Qz5f5 Qz7e Qz19d Qz5 Qz3 Qz1 Qz68d Qz50.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Qz3e Qz152c Qzdb Qz1523 Qz152d Qz4bf Qz58 Qz346 Qz384 Qz7f.
Lemma removal_caller_slot {F}storage(x caller:state 64 F) k:
k<>removal_row storage ->code x=guest_table ->
follows_route removal_route (removal_lookup storage)x(removal_call storage)caller ->
FLOOKUP(locals caller)k=FLOOKUP(locals x)k.
Proof.
intros Different C (p & a & D & Bind & q & b & E & Step & j & c & J & LeftStep & Id & End).
change(Some(removal_choice storage)=Some p)in D;injection D as <-.
change(Some(removal_tail storage)=Some q)in E;injection E as <-.
change(Some(removal_call storage)=Some j)in J;injection J as <-;subst c.
pose proof(removal_seq_first (removal_call storage)(removal_after storage) _ _ ltac:(intro Eq;destruct storage;discriminate Eq) LeftStep)as Same;subst b.
pose proof(removal_seq_second (removal_guard storage)(removal_tail storage) _ _ ltac:(discriminate) Step)as Run.
rewrite(framed_sound k (removal_guard storage) eq_refl _ _ _ Run Logic.I).
destruct(installed_binding_edge _ _ _ _ _ _ _ _ x a (proj1(removal_route_checked storage)) C Bind)
as(body & ls & rt & val & u & Ent & Get & ->).
cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence.
Qed.
Theorem remove_account_arguments {F}(start before caller:state 64 F)l w idx:
code start=guest_table ->reached Qz1d.entry_call start system_incorporate_call before ->
reached system_incorporate_call before(removal_call false)caller ->
extra.OPT_MMAP(eval caller)(removal_args false)=Some[ValWord l;ValWord w;ValWord idx] ->
exists ad off width,change_field off width /\w=n2w width /\eval caller(RField 1(loc "m"))=Some(ValWord ad) /\gas_cell caller ad off=Word l.
Proof.
intros C Enter Here Args.
destruct(recover_scoped_route _ _ _ _ _ _ _ _ (proj1(removal_route_checked false))(proj2(removal_route_checked false)) C Enter Here)as(x & X & Path).
destruct(account_change_field before x (path_code _ _ C _ _ Enter) X)as(off & width & Shape & O & W).
pose proof(path_code _ _ (path_code _ _ C _ _ Enter) _ _ X)as Cx.
assert(Off:has_word caller(strlit "which")(n2w off)).
{ unfold has_word;rewrite(removal_caller_slot false x caller (strlit "which") ltac:(discriminate) Cx Path);exact O. }
assert(Width:has_word caller(strlit "esz")(n2w width)).
{ unfold has_word;rewrite(removal_caller_slot false x caller (strlit "esz") ltac:(discriminate) Cx Path);exact W. }
change(extra.OPT_MMAP(eval caller)[panLang.Load One(Op Add[RField 1(loc "m");loc "which"]);loc "esz";loc "idx"]=Some[ValWord l;ValWord w;ValWord idx])in Args.
cbn [extra.OPT_MMAP]in Args;change(eval caller(loc "esz")=Some(ValWord(n2w width)))in Width;rewrite Width in Args.
destruct(eval caller(panLang.Load One _))as[v|]eqn:Read in Args;[|discriminate Args];destruct(eval caller(loc "idx"))in Args;[injection Args as -> <- _|discriminate Args].
destruct(loaded_value_address caller _ l Read)as(a & Addr & _ & Cell).
destruct(addition_inputs caller _ _ _ Addr)as(ad & delta & A & D & Eq).
change(eval caller(loc "which")=Some(ValWord(n2w off)))in Off;rewrite Off in D;injection D as <-;injection Eq as ->.
exists ad,off,width;auto 8.
Qed.
End Qz152e.

Module Qz152f.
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
Import Qz5 Qz3 Qz1 Qz7f Qzdb Qz49 Qz4c Qz4d Qz172 Qz64 Qzd8.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Import Qz95b Qza18 Qz63 Qz17 Qz162 Qz4b Qz15f Qza4 Qz14f Qz46 Qz8c Qz3c.
Import Qz10a5 Qz2a0.
Import Qz13dc.
Import Qz13dd Qz39b Qz10a8.
Import Qz13de Qzfe6.
Import Qz141a Qz10a9 Qz638.
Import Qz141b Qz4c Qz7f Qzdb.
Import Qzfe4 Qz141c Qz7e Qz684 Qz50.
Import alignment.
Import Parameters.
Import Qz63c Qz6b0 Qz6af Qz183 Qz15f Qz46.
Import Qz141d Qz630.
Import Qz141e.

Import Qz5c4 Qz681 Qz67a Qz69e Qz680 Qz67b Qz5c5 Qz17.
Import Qz2ff Qz1a3 Qz19d Qz1424 Qz1421 Qz1425 Qz1426 Qz1422 Qz13e5 Qz2f5.
Import list.
Import Qz1427 Qz159.
Local Opaque guestAst.
Import Qz68b Qz161 Qz5f7 Qz4c1.
Import Qz68d Qz689.
Import Qz14b1 Qz14b0 Qz320 Qz2f4 Qz31f Qz14af Qz5f5 Qz634.
Import Qz14b2.
Import Qz195 Qz4d1 Qz46b Qz5ed.
Import Qz1522 Qz1523 Qz1490.
Example vector_storage_removal_closed:forallb(excluded_entry(removal_mark true)vector_member)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma vector_removal_root root:List.In root vector_bodies ->
excludes_site(disallowed_parent removal_head(fun _=>false))(fun _=>true)root=true /\removal_head root=false /\
excludes_site(removal_mark true)vector_member root=true /\
List.Forall(fun p=>p=removal_call false)(collect_sites(Qz4d1.invokes_name(strlit "bal_list_remove_idx"))root).
Proof. intros[<-|[<-|[<-|[<-|[]]]]];repeat split;try reflexivity;repeat constructor. Qed.
Theorem vector_remove_origin {F} root(before en:state 64 F):
List.In root vector_bodies ->code before=guest_table ->reached root before(function_body guestFn_bal_list_remove_idx)en ->
exists caller l width idx,reached root before(removal_call false)caller /\
extra.OPT_MMAP(eval caller)(removal_args false)=Some[ValWord l;ValWord width;ValWord idx] /\
has_word en(strlit "l")l /\has_word en(strlit "esz")width /\state_frame en=state_frame caller.
Proof.
intros V C At;pose proof(vector_removal_root _ V)as(Safe & Off & NoStorage & Local);destruct removal_callers_checked as(D & Parents & Sites).
destruct(reached_incoming removal_head (fun _=>false) remove_name D Parents root before en _ C Safe Off At eq_refl)
as(site & caller & Visit & _ & [Bad|(fn & args & ls & rt & Name & Here & (vals & A & Look & Tick) & ->)]);[discriminate Bad|].
apply bool_decide_spec in Name;subst fn.
assert(Mark:Qz4d1.invokes_name(strlit "bal_list_remove_idx")site=true).
{ destruct site;cbn[calls_here]in Here;try contradiction;destruct Here as[-> _];reflexivity. }
pose proof(reached_selected _ _ _ _ _ C Visit Mark)as Member.
assert(Caller:site=removal_call false).
{ apply in_app_or in Member;destruct Member as[Own|Global].
- rewrite List.Forall_forall in Local;exact(Local site Own).
- assert(All:List.In site(guest_sites(Qz4d1.invokes_name(strlit "bal_list_remove_idx"))system_incorporate_call))by(apply in_or_app;right;exact Global).
assert(K:site=removal_call true \/site=removal_call false)by(destruct Sites as[S|S];rewrite S in All;destruct All as[<-|[<-|[]]];auto).
destruct K as[->|E];[|exact E].
pose proof(excluded_reach (removal_mark true) vector_member vector_storage_removal_closed root before _ caller C NoStorage Visit)as Abs;discriminate Abs. }
subst site;change(strlit "bal_list_remove_idx"=strlit "bal_list_remove_idx" /\removal_args false=args)in Here;destruct Here as[_ <-].
assert(Decl:FLOOKUP guest_table(strlit "bal_list_remove_idx")=Some([(strlit "l",One);(strlit "esz",One);(strlit "idx",One)],(function_body guestFn_bal_list_remove_idx,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(path_code _ _ C _ _ Visit),Decl in Look;destruct(_ && _)%bool eqn:B in Look;[injection Look as <- _|discriminate Look].
apply Bool.andb_true_iff in B as(_ & Sh);apply bool_decide_spec in Sh.
inversion Sh as[|? a ? ? Ta R];subst;inversion R as[|? b ? ? Tb R2];subst;inversion R2 as[|? c ? tail Tc R3];subst;inversion R3;subst.
destruct a as[[l]| |];try discriminate Ta;destruct b as[[w]| |];try discriminate Tb;destruct c as[[i]| |];try discriminate Tc.
exists caller,l,w,i;repeat split;try assumption;reflexivity.
Qed.
End Qz152f.

Module Qz1530.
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
Import Qz1522 Qz195 Qz661 Qz4be Qz687 Qz689 Qz1d Qz5f5 Qz7e Qz19d Qz5 Qz3 Qz1 Qz68d Qz50.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Qz3e Qz152c Qzdb Qz1523 Qz152d Qz4bf Qz58 Qz346 Qz384 Qz7f.
Import Qz1a3 Qz152e Qz152f Qz1490 Qz14bb Qz1430 Qz14b8 Qz142a Qz13de Qz17 Qz39b Qz4b.
Theorem directory_removal_layout {F} root(start merge before en:state 64 F)frame:
List.In root vector_bodies ->code start=guest_table ->
reached Qz1d.entry_call start system_incorporate_call merge ->reached system_incorporate_call merge root before ->
(forall x,reached root before(removal_lookup false)x ->resident_directory_entry x frame) ->
reached root before(function_body guestFn_bal_list_remove_idx)en ->removal_list_layout en frame.
Proof.
intros V C Start Enter Directory Here.
pose proof(path_code _ _ C _ _ Start)as Cm;pose proof(path_code _ _ Cm _ _ Enter)as Cb.
destruct(vector_remove_origin root before en V Cb Here)as(caller & l & w & idx & Visit & Args & L & W & Frame).
destruct(remove_account_arguments start merge caller l w idx C Start (reached_trans _ _ _ _ _ _ Enter Visit) Args)
as(ad & off & width & Shape & -> & Read & Cell).
assert(Scope:scope_route removal_route (removal_mark false)root)by(destruct V as[<-|[<-|[<-|[<-|[]]]]];vm_compute;repeat split;reflexivity).
destruct(scoped_removal_lookup root false start before caller ad Scope C (reached_trans _ _ _ _ _ _ Start Enter) Visit Read)
as(x & get & ret & tab & addr & Site & T & K & At & Te & Ke & Pre & Run & Post).
destruct(Directory x Site)as(hp & accounts & key & segments & regions & H & A & Hi & Lo & Name & Key & I & Bounds & Query & Fit & Bound & Away).
change(FLOOKUP(globals x)(strlit "bal_accounts")=Some(ValWord tab))in T;rewrite Name in T;injection T as <-.
destruct(builder_index_values x hp accounts 20 24 segments (fun u=>resident_account_lists u regions) I)as(Layout & Values).
assert(Rows:outer_values get accounts (resident_account_lists x regions))by(change(outer_values(state_frame get)accounts(resident_account_lists x regions));rewrite Pre;exact Values).
destruct(outer_hit_owned get ret accounts addr ad _ (path_code _ _ Cb _ _ At) Te Ke Rows Run)as(Bal & Nonce & Code).
assert(Field:resident_account_list x regions ad off width)by(destruct Shape as[(-> & ->)|[(-> & ->)|(-> & ->)]];assumption).
change(gas_cell(state_frame caller)ad off=Word l)in Cell;rewrite Post in Cell.
destruct(resident_list_at_use x regions ad off width l hp frame Field Cell Bound Away)as(data & n & cap & Before & List).
assert(Same:state_frame en=state_frame x)by(congruence).
change(builder_list_layout(state_frame x)l data hp n cap width frame)in List;rewrite <-Same in List.
destruct List as((Data & Count & Capacity) & Nn & Positive & Nonzero & Fits & Apart).
exists l,data,n,width;split;[exact L|split;[exact W|split;[exact Data|split;[exact Count|split;[exact Nonzero|split]]]]].
- destruct Shape as[(_ & ->)|[(_ & ->)|(_ & ->)]];vm_compute;reflexivity.
- split;[pose proof(w2n_lt heap_limit);nia|].
intros a Own;destruct(Apart a Own)as(_ & Sep & Different);split;[apply Different;cbn;auto|].
unfold Qz13de.outside_bytes in Sep;destruct Sep;[left;assumption|right;nia].
Qed.
End Qz1530.

Module Qz1531.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import Qz1435 Qzd65 Qz9fd Qzc2d Qz9f7 Qz67b Qz183 Qz162 Qz46 Qzd64 Qzd63 Qz889 Qzc30 Qz6b3 Qzd66 Qz6b0 Qz6b5 Qzd76 Qzd6a Qzdb Qz17 Qz1d Qz7e Qz19d Qz1a3 Qz50 Qz2ff Qz1 Qz4b Qz3 Qz5 Qz2f5 Qz942 Qz992.
Open Scope N_scope.
Local Abbreviation union_body := (function_body guestFn_htab_union_into).
Import alignment.
Import Qzde7 Qzd60.
Import Parameters.
Import Qz1436 Qz143f Qz1467 Qz5f7 Qz1490 Qz149c Qz39b Qz316 Qz5dd Qz2f5 Qz1ad Qz43d Qz31f Qz319 Qzc77 Qz31a Qz5f Qz1d Qz31c Qz436 Qz78e Qz5f6 Qzcef Qzb06 Qz2f4 Qz99a Qz5f9 Qz1460 Qz149d Qz51.
Import Qz5f5 Qz148f Qz14a5 Qz150d Qz1444 Qzdeb Qz13e7 Qz1440 Qzd62.
Definition indexed_vector_cells bs tx cell pins members r x:=
active_record_cells bs tx members x \/pinned_word tx cell pins x \/instance_cell r x.


Import Qz14bb Qz14bc Qz1525 Qz152b Qz1530 Qz1523.


Definition vector_index_names:=Eval vm_compute in call_closure 5000 [] (map strlit ["add_balance_change";"add_nonce_change";"add_code_change";"bal_remove_change"]).
Definition vector_index_family f:=existsb(fun k=>bool_decide(k=f))vector_index_names.
Example vector_index_closed:forallb(Qz2f5.entry_ok (builder_index_name false) vector_index_family)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
End Qz1531.

Module Qz1532.
Import Qzd62.
Import Qz9ff.
Import Qza15.
Import Qz60f Qzb33 Qz46 Qzb34 Qzb1e.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz7e Qz19d Qz191 Qz5f9 Qz2f5 Qz5da Qz5fa Qz5f8 Qz634 Qz630 Qz5f5 Qz3a5 Qz4b8 Qz1 Qz40a Qz5d9 Qz5db ProtectedGlobal Qz6b7 Qz5f6 Qz2f4.
Open Scope N_scope.

Import Parameters.
Import Qz99a Qz99b Qz99c Qz46c Qz5f2 Qz9b3 Qz8c Qz1a2 Qz7 Qz51 Qz7f Qz17.
Import Qz1a3 Qz516 Qz46b Qz9b4 Qz9bf Qz9c8 Qz4da Qz4d9 Qz4bf Qz4be Qz1d Qz19b Qz162 Qz4b Qz31f Qz316.
Import SourceSemantics.
Import Qz2ff Qz22 Qz43a Qz9cc Qz6b5 Qz6af Qz6b1 Qz6b0 Qz183 Qz655 Qz46 Qz431 Qz1d Qz973.
Import Qz9b5 Qz9c3 Qz681.
Local Opaque guestAst guest_table.
Import Qz9c4.
Import lemmas.
Import Qz437 Qzdb Qz1 Qz63 Qz7f Qz46 Qz9e6 Qz9e5.
Import Qz9ed Qz9e4 Qz46b Qz99b Qz9e2 Qz46c Qz792 Qza00 Qz384 Qz9a8 Qz431 Qz2ff Qz1a2 Qz194 Qz51.
Import Qza09 Qza0a Qza0b Qza02.
Import Qzb18 Qzb19.
Import Qzb35 Qzb1a.
Import Qzb36 Qzb37 Qzb51 Qzb93 Qzbd0 Qzb52 Qzb90 Qzb8f Qz7fa Qza14 Qz436.
Import Qzbd1 Qzbd4.
Import Qz31c Qzc6d Qzc76 Qzc77.
Import Qzc78 Qzca2 Qzca3 Qzc98 Qz2a0.
Import Qzca4 Qzcaa Qzca8 Qzcab Qz5ea Qz8c.
Import Qzcce Qzccf Qzc9a Qzc86 Qzc83 Qz248 Qz2c8 Qz511 Qz516 Qzc6c Qz5f Qz2f5.
Import Qzcd0 Qz1c7 Qza01.
Import Qzcd3 Qzcd2 Qz29d Qzcd6 Qzcdb.
Import Qzcdc Qzd24 Qzd25 Qzd26 Qzd27 Qzd28.
Import Qzd4a Qzd48 Qzd46 Qzd4b.
Import Qzd5c Qzd5d Qzce4 Qzce6 Qzce5 Qz50.
Import Qz9ec Qzc2f.
Import Qzd5e Qzc30 Qz9fd Qzced Qzcda Qzd5f Qzd54 Qzd57.
Import Qzc2d Qz889 Qzd60 Qz5c4.
Import Qzd63 Qzd64 Qzcff Qz9b5 Qz9f7 Qz6b3.
Import alignment.
Import Qzd61.
Import Qzd69 Qzd6a.
Import Qzd5f Qzcda.
Import Qz942 Qz1443 Qz1444 Qz14a4 Qz1441 Qz1433 Qzdf8 Qz13e7.
Import Qz14a5 Qz14aa Qz1429 Qz1430 Qz1428 Qz14bc Qz67b.
Import Qz14bd Qz14eb Qz14fc Qz150d Qz1531 Qz66d Qz14bb Qz39b.
Theorem directory_from_iterator_key {F}(en:state 64 F)hp tab key segments regions frame bs pl rows n bo arr tx log builder old fresh:
resident_directory_state en hp tab segments regions ->aligned 3 hp ->96<=w2n hp<=w2n heap_limit ->has_word en(strlit "addr")key ->
w2n key+20<=dimword 64 ->transaction_key_words en bs pl rows n bo arr tx log builder key 20 ->
List.Forall2(represents_block_row en bs)(block_rows++[account_index_table])old ->List.Forall2(represents_block_row en tx)tx_rows fresh ->
instance_group en hp(plus_tx_record(withdrawal_block_regions bs pl rows n log bo arr builder tx)tx)(old++fresh) ->
(forall r b len,List.In r fresh ->instance_segments r b len ->covers_list_region segments b len) ->
(forall x,cells frame x ->exists b len,segments b len /\contained_word b len x) ->
(forall x,cells frame x ->forall b len,regions b len ->Qz13de.outside_bytes x b len) ->
framed_directory_entry en frame.
Proof.
intros(H & Name & Base & I & Bounds & Resident) Align (Low & High) Key Fit Words Bl Tx Gr Arrays Covered Away.
exists hp,tab,key,segments,regions;split;[exact H|split;[exact Align|split;[exact High|split;[exact Low|split;[exact Name|split;[exact Key|split;[exact I|split;[exact Bounds|split]]]]]]]].
- intros x Q;destruct(Words hp old fresh Bl Tx Gr x Q)as(r & b & len & R & Seg & Cell).
destruct(Arrays r b len R Seg)as(base & size & Known & Lower & Upper);exists base,size;split;[exact Known|unfold contained_word in *;lia].
- split;[exact Fit|split;[|exact(conj Away Covered)]].
intros x Own;destruct(Covered x Own)as(b & len & R & Cell);specialize(Bounds b len R);unfold contained_word in Cell;lia.
Qed.
End Qz1532.

Module Qz1533.
Import Qzd62.
Import Qz9ff.
Import Qza15.
Import Qz60f Qzb33 Qz46 Qzb34 Qzb1e.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz7e Qz19d Qz191 Qz5f9 Qz2f5 Qz5da Qz5fa Qz5f8 Qz634 Qz630 Qz5f5 Qz3a5 Qz4b8 Qz1 Qz40a Qz5d9 Qz5db ProtectedGlobal Qz6b7 Qz5f6 Qz2f4.
Open Scope N_scope.

Import Parameters.
Import Qz99a Qz99b Qz99c Qz46c Qz5f2 Qz9b3 Qz8c Qz1a2 Qz7 Qz51 Qz7f Qz17.
Import Qz1a3 Qz516 Qz46b Qz9b4 Qz9bf Qz9c8 Qz4da Qz4d9 Qz4bf Qz4be Qz1d Qz19b Qz162 Qz4b Qz31f Qz316.
Import SourceSemantics.
Import Qz2ff Qz22 Qz43a Qz9cc Qz6b5 Qz6af Qz6b1 Qz6b0 Qz183 Qz655 Qz46 Qz431 Qz1d Qz973.
Import Qz9b5 Qz9c3 Qz681.
Local Opaque guestAst guest_table.
Import Qz9c4.
Import lemmas.
Import Qz437 Qzdb Qz1 Qz63 Qz7f Qz46 Qz9e6 Qz9e5.
Import Qz9ed Qz9e4 Qz46b Qz99b Qz9e2 Qz46c Qz792 Qza00 Qz384 Qz9a8 Qz431 Qz2ff Qz1a2 Qz194 Qz51.
Import Qza09 Qza0a Qza0b Qza02.
Import Qzb18 Qzb19.
Import Qzb35 Qzb1a.
Import Qzb36 Qzb37 Qzb51 Qzb93 Qzbd0 Qzb52 Qzb90 Qzb8f Qz7fa Qza14 Qz436.
Import Qzbd1 Qzbd4.
Import Qz31c Qzc6d Qzc76 Qzc77.
Import Qzc78 Qzca2 Qzca3 Qzc98 Qz2a0.
Import Qzca4 Qzcaa Qzca8 Qzcab Qz5ea Qz8c.
Import Qzcce Qzccf Qzc9a Qzc86 Qzc83 Qz248 Qz2c8 Qz511 Qz516 Qzc6c Qz5f Qz2f5.
Import Qzcd0 Qz1c7 Qza01.
Import Qzcd3 Qzcd2 Qz29d Qzcd6 Qzcdb.
Import Qzcdc Qzd24 Qzd25 Qzd26 Qzd27 Qzd28.
Import Qzd4a Qzd48 Qzd46 Qzd4b.
Import Qzd5c Qzd5d Qzce4 Qzce6 Qzce5 Qz50.
Import Qz9ec Qzc2f.
Import Qzd5e Qzc30 Qz9fd Qzced Qzcda Qzd5f Qzd54 Qzd57.
Import Qzc2d Qz889 Qzd60 Qz5c4.
Import Qz9f7 Qz66e Qz9fc Qz66d Qz67b.
Import alignment.
Import Qzd64 Qzd63 Qzd65 Qz993.
Import Qzd66 Qzd6a Qzd75 Qz6b3.
Import Qzd82.
Import Qzde6 Qz43d Qz31f Qz31a Qz319 Qz1ad Qzc77 Qzd0d Qzd19 Qz9e3 Qz9b7 Qzd18.
Import alignment.
Import Qz9f2 Qza4.
Import Qzdf9 Qz14f1 Qz1444.
Import Qz14f2 Qz14d5 Qz1430.
Import Qz14ef Qz66d Qz14eb Qz14be Qz5c4.
Import Qz14f3 Qz143f Qz1440 Qz1531 Qz1532 Qz14bb Qz14bc Qz150d Qz39b Qz149d.
Lemma pinned_catalog_row_word {F}(s:state 64 F)hp bs pl rows n bo arr tx log builder segments records zones cell pins a:
catalog_table_snapshot s hp bs pl rows n bo arr tx log builder segments records zones ->
catalog_protected_region segments records zones tx 72 ->
catalog_protected_region segments records zones cell 8 ->
w2n tx+72<=w2n hp ->pinned_transaction_rows pins ->pinned_sources s tx pins ->
pinned_word tx cell pins a ->
exists b len,catalog_protected_region segments records zones b len /\contained_word b len a.
Proof.
intros(os & fs & B & Y & Group & Sep) Tx Cell Fit Off Pins [->|[->|(offset & tab & In & [->| ->])]].
- exists cell,8;split;[exact Cell|unfold contained_word;lia].
- exists tx,72;split;[exact Tx|unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia].
- pose proof(transaction_offset_room offset(Off offset tab In))as Room.
exists tx,72;split;[exact Tx|unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia].
- pose proof(Off offset tab In)as Field.
apply in_map_iff in Field as(row & Offset & R).
destruct(row_binding_member s tx tx_rows fs row Y R)as(pre & item & post & Cut & Slot & _).
pose proof(proj2(proj1(Pins offset tab In)))as At.
rewrite <-Offset,(proj2 Slot)in At;injection At as <-.
assert(Member:List.In item(os++fs))by(apply in_or_app;right;rewrite Cut;apply in_or_app;right;left;reflexivity).
assert(Seg:instance_segments item(table_address item)88)by(left;auto).
exists(table_address item),88;split;[exact(Sep item Member _ _ Seg)|].
pose proof(instance_span s hp item _ _ (proj1(proj1 Group item Member))Seg)as(_ & End).
unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
Qed.



Theorem catalog_vector_input_frame_for_rows {F}(s:state 64 F)hp directory segments records zones bs pl rows n bo arr tx log builder cell pins old fresh r key:
catalog_directory s hp directory segments records zones ->
catalog_table_snapshot s hp bs pl rows n bo arr tx log builder segments records zones ->
catalog_protected_region segments records zones bs 80 ->
catalog_protected_region segments records zones tx 72 ->
catalog_protected_region segments records zones cell 8 ->
catalog_separates_table segments records zones r ->
aligned 3 hp ->96<=w2n hp<=w2n heap_limit ->w2n tx+72<=w2n hp ->pinned_transaction_rows pins ->
pinned_sources s tx pins ->has_word s(strlit "addr")key ->w2n key+20<=dimword 64 ->
transaction_key_words s bs pl rows n bo arr tx log builder key 20 ->
List.Forall2(represents_block_row s bs)(block_rows++[account_index_table])old ->
List.Forall2(represents_block_row s tx)tx_rows fresh ->
instance_group s hp(plus_tx_record(withdrawal_block_regions bs pl rows n log bo arr builder tx)tx)(old++fresh) ->
framed_directory_entry s(sender_snapshot(indexed_vector_cells bs tx cell pins(old++fresh)r)(memory s)).
Proof.
intros Dir Snapshot Block Tx Cell Index Align Bound Fit Off Pins Addr AddrFit Key B Y Group.
pose proof Snapshot as(os & fs & O & Fs & Both & Sep).
destruct(record_groups_agree s hp hp bs tx _ _ os fs old fresh _ _ O Fs Both B Y Group)as(<- & <-).
set(frame:=sender_snapshot(indexed_vector_cells bs tx cell pins(os++fs)r)(memory s)).
assert(Geometry:forall a,cells frame a ->exists b len,catalog_protected_region segments records zones b len /\contained_word b len a).
{ intros a [[Bcell|[Tcell|(q & b & len & R & Seg & C)]]|[Pin|(b & len & Seg & C)]].
- exists bs,80;auto.
- exists tx,72;auto.
- exists b,len;exact(conj(Sep q R b len Seg) C).
- exact(pinned_catalog_row_word s hp bs pl rows n bo arr tx log builder segments records zones cell pins a Snapshot Tx Cell Fit Off Pins Pin).
- exists b,len;exact(conj(Index b len Seg) C). }
refine(directory_from_iterator_key s hp directory key segments (catalog_regions records zones) frame bs pl rows n bo arr tx log builder os fs
(catalog_directory_resident s hp directory segments records zones Dir) Align Bound Addr AddrFit Key O Fs Both _ _ _).
- intros peer b len In S;assert(R:List.In peer(os++fs))by(apply in_or_app;right;exact In);exact(proj1(Sep peer R b len S)).
- intros a A;destruct(Geometry a A)as(b & len & P & C);exact(proj1(catalog_protected_word segments records zones b len a P C)).
- intros a A;destruct(Geometry a A)as(b & len & P & C);exact(proj2(catalog_protected_word segments records zones b len a P C)).
Qed.
End Qz1533.

Module Qz1534.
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
Import Qz5 Qz3 Qz1 Qz7f Qzdb Qz49 Qz4c Qz4d Qz172 Qz64 Qzd8.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Import Qz95b Qza18 Qz63 Qz17 Qz162 Qz4b Qz15f Qza4 Qz14f Qz46 Qz8c Qz3c.
Import Qz10a5 Qz2a0.
Import Qz13dc.
Import Qz13dd Qz39b Qz10a8.
Import Qz13de Qzfe6.
Import Qz141a Qz10a9 Qz638.
Import Qz141b Qz4c Qz7f Qzdb.
Import Qzfe4 Qz141c Qz7e Qz684 Qz50.
Import alignment.
Import Parameters.
Import Qz63c Qz6b0 Qz6af Qz681 Qz183 Qz15f Qz46.
Import Qz141d Qz630.
Import Qz141e Qz1421 Qz1422.

Import Qz1423 Qz68d.
Import Qz69e Qz1427 Qz1424 Qz1a3 Qz1425 Qz13e5 Qz2f5.
Local Opaque guestAst.
Import Qz1429 Qz14a6 Qz1428 Qz14a7 Qz1d Qz66d Qz67b.
Import Qz2ff Qz14a8 Qz14a9.
Import Qz14b4 Qz14b6 Qz1430 Qz14b7 Qz14b8 Qz12.
Import Qz14be Qz14d4 Qz14bf Qz14e1.
Import Qz14e2.
Import Qz14d5.
Theorem catalog_directory_ensure {F}(start s t:state 64 F)hp tab segments records zones key ptr:
mapped start ->base_addr start=n2w sourceBase ->reached Qz1d.entry_call start(function_body guestFn_bal_ensure_account)s ->
catalog_directory s hp tab segments records zones ->aligned 3 hp ->w2n hp<=w2n heap_limit ->has_word s(strlit "addr")key ->
(forall a,query_words key 20 a ->exists b len,segments b len /\contained_word b len a) ->w2n key+20<=dimword 64 ->
evaluate(function_body guestFn_bal_ensure_account,s)=(Some(panSem.Return(ValWord ptr)),t) ->
exists stop more rs zs,aligned 3 stop /\w2n hp<=w2n stop<=w2n heap_limit /\rs ptr /\
(forall b len,segments b len ->more b len) /\builder_segments_agree s t segments /\directory_growth hp segments records zones more rs zs /\catalog_directory t stop tab more rs zs.
Proof.
intros M Base Enter (H & Name & Floor & Bounds & Index & Lists) Al High Key Query Fit Run.
pose proof(path_mapped _ _ _ _ M Enter)as Ms.
destruct(builder_index_values s hp tab 20 24 segments (fun _ p=>records p) Index)as(Layout & _).
pose proof(builder_root_floor s tab hp Ms Layout)as Low.
destruct(ensure_catalog_account start s t hp tab key ptr segments records zones M Base Enter H Al High ltac:(unfold sourceBase in Low;lia) Name Key Index Lists Bounds Query Fit Run)
as(stop & more & rs & zs & Ptr & Align & Grow & Ext & Sized & Next & Post & Member & Progress & Kept).
exists stop,more,rs,zs;split;[exact Align|split;[exact Grow|split;[exact Member|split;[exact Ext|split;[exact Kept|split;[exact Progress|]]]]]].
split;[exact Ptr|split;[|exact(conj Floor(conj Sized(conj Next Post)))]].
rewrite(run_keeps_key _ _ (proj1 accounts_key_preserved)(function_body guestFn_bal_ensure_account,s)(proj1 Ms) eq_refl _ _ Run);exact Name.
Qed.
End Qz1534.

Module Qz1535.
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
Import Qz5 Qz3 Qz1 Qz7f Qzdb Qz49 Qz4c Qz4d Qz172 Qz64 Qzd8.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Import Qz95b Qza18 Qz63 Qz17 Qz162 Qz4b Qz15f Qza4 Qz14f Qz46 Qz8c Qz3c.
Import Qz10a5 Qz2a0.
Import Qz13dc.
Import Qz13dd Qz39b Qz10a8.
Import Qz13de Qzfe6.
Import Qz141a Qz10a9 Qz638.
Import Qz141b Qz4c Qz7f Qzdb.
Import Qzfe4 Qz141c Qz7e Qz684 Qz50.
Import alignment.
Import Parameters.
Import Qz63c Qz6b0 Qz6af Qz681 Qz183 Qz15f Qz46.
Import Qz141d Qz630.
Import Qz141e Qz1421 Qz1422.

Import Qz1423 Qz68d.
Import Qz69e Qz1427 Qz1424 Qz1a3 Qz1425 Qz13e5 Qz2f5.
Local Opaque guestAst.
Import Qz1429 Qz14a6 Qz1428 Qz14a7 Qz1d Qz66d Qz67b.
Import Qz2ff Qz14a8 Qz14a9.
Import Qz14b4 Qz14b6 Qz1430 Qz14b7 Qz14b8 Qz12.
Import Qz14be Qz14d4 Qz14bf Qz14e1.
Import Qz14e2.
Import Qz1534 Qz14e3 Qzc2c Qz195 Qz159.
Import Qz14d5.
Lemma bound_account_scalar {F}(s t mid:state 64 F) q key vs b ls rt val rv:
extra.OPT_MMAP(eval s)[loc "addr"]=Some vs ->lookup_code(code s)(strlit "bal_ensure_account")vs=Some(b,(ls,rt)) ->
evaluate(b,set_locals ls(dec_clock s))=(Some(panSem.Return val),mid) ->
evaluate(DecCall key One(strlit "bal_ensure_account")[loc "addr"]q,s)=(Some(panSem.Return rv),t) ->
exists ptr,val=ValWord ptr.
Proof.
intros Args Look Call;rewrite evaluate_eqn;cbn [evaluate_body];rewrite Args,Look;destruct(clock s=?0);[discriminate|];rewrite fix_clock_evaluate,Call.
destruct(_ && _)%bool eqn:Ok;[|discriminate]. apply Bool.andb_true_iff in Ok as[X Y];apply bool_decide_spec in X,Y;destruct val as[[ptr]| |];[intros;exists ptr;reflexivity| |];discriminate.
Qed.
Theorem catalog_after_account_binding {F}(start s t:state 64 F) q hp tab segments records zones key rv:
let root:=DecCall(strlit "ad")One(strlit "bal_ensure_account")[loc "addr"]q in
mapped start ->base_addr start=n2w sourceBase ->reached Qz1d.entry_call start root s ->
catalog_directory s hp tab segments records zones ->aligned 3 hp ->w2n hp<=w2n heap_limit ->has_word s(strlit "addr")key ->
(forall a,query_words key 20 a ->exists b len,segments b len /\contained_word b len a) ->w2n key+20<=dimword 64 ->
evaluate(root,s)=(Some(panSem.Return rv),t) ->
exists caller last ptr stop more rs zs,
reached Qz1d.entry_call start q caller /\evaluate(q,caller)=(Some(panSem.Return rv),last) /\state_frame t=state_frame last /\
has_word caller(strlit "ad")ptr /\(forall x,x<>strlit "ad" ->FLOOKUP(locals caller)x=FLOOKUP(locals s)x) /\
aligned 3 stop /\w2n hp<=w2n stop<=w2n heap_limit /\rs ptr /\directory_growth hp segments records zones more rs zs /\catalog_directory caller stop tab more rs zs.
Proof.
intros root M Base Enter Dir Al Hi Key Query Fit Run.
pose proof(path_mapped _ _ _ _ M Enter)as Ms.
destruct(binding_returns_with_clock _ _ _ _ _ _ _ _ _ _ Enter Run)as(vs & b & ls & rt & val & mid & last & Args & Look & At & Call & Post & Tail & Exit & Tick).
destruct(bound_account_scalar s t mid q (strlit "ad") vs b ls rt val rv Args Look Call Run)as(ptr & ->).
cbn [extra.OPT_MMAP loc eval]in Args;rewrite Key in Args;injection Args as <-.
assert(Decl:FLOOKUP guest_table(strlit "bal_ensure_account")=Some([(strlit "addr",One)],(function_body guestFn_bal_ensure_account,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 Ms),Decl in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?en)=_=>set(entry:=en)in * end.
assert(D:catalog_directory entry hp tab segments records zones)by(exact(catalog_directory_same_frame s entry hp tab segments records zones eq_refl Dir)).
destruct(catalog_directory_ensure start entry mid hp tab segments records zones key ptr M Base At D Al Hi eq_refl Query Fit Call)
as(stop & more & rs & zs & Align & Grow & Member & Ext & Kept & Progress & After).
lazymatch type of Tail with evaluate(_,?st)=_=>set(caller:=st)in * end.
exists caller,last,ptr,stop,more,rs,zs;split;[exact Post|split;[exact Tail|split;[exact Exit|split;[apply bind_same|split]]]].
- intros x N;unfold caller;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence.
- exact(conj Align(conj Grow(conj Member(conj Progress(catalog_directory_same_frame mid caller stop tab more rs zs eq_refl After))))).
Qed.
End Qz1535.

Module Qz1536.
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
Import Qz5 Qz3 Qz1 Qz7f Qzdb Qz49 Qz4c Qz4d Qz172 Qz64 Qzd8.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Import Qz95b Qza18 Qz63 Qz17 Qz162 Qz4b Qz15f Qza4 Qz14f Qz46 Qz8c Qz3c.
Import Qz10a5 Qz2a0.
Import Qz13dc.
Import Qz13dd Qz39b Qz10a8.
Import Qz13de Qzfe6.
Import Qz141a Qz10a9 Qz638.
Import Qz141b Qz4c Qz7f Qzdb.
Import Qzfe4 Qz141c Qz7e Qz684 Qz50.
Import alignment.
Import Parameters.
Import Qz63c Qz6b0 Qz6af Qz681 Qz183 Qz15f Qz46.
Import Qz141d Qz630.
Import Qz141e Qz1421 Qz1422.

Import Qz1423 Qz68d.
Import Qz69e Qz1427 Qz1424 Qz1a3 Qz1425 Qz13e5 Qz2f5.
Local Opaque guestAst.
Import Qz1428 Qz1421 Qz141c Qz67b.
Import Qz1429 Qz1426.
Import Qz69c Qz142a Qz142f.
Import Qz1430 Qz1431.
Import Qz1432 Qz14bd.
Import Qz14be.
Import Qz14bf Qz149d.
Import Qz14c0 Qz14af Qz14c1.
Import Qz14c2 Qz14c4 Qz14c3 Qz14cb.
Import Qz14d0 Qz14d3 Qz14d7 Qz14de Qz1427 Qz13e5 Qz2f5.
Import Qz14df Qz14b4 Qz14b9 Qz1425 Qz14b8.
Import Qz1535 Qz2ff Qz66d Qz195 Qz29f Qzc2c.
Import Qz14e3 Qz1523 Qz1522 Qz51a Qze5 Qz684 Qz8c Qz1a3 Qz346 Qz58 Qz384.
Lemma catalog_remove_tail {F}(s t:state 64 F)hp tab segments records zones k ad idx rv:
mapped s ->catalog_directory s hp tab segments records zones ->records ad ->
eval s(RField 1(loc "m"))=Some(ValWord ad) ->has_word s(strlit "which")(n2w(account_list_offset k)) ->
has_word s(strlit "esz")(n2w(account_list_width k)) ->has_word s(strlit "idx")idx ->
evaluate(removal_tail false,s)=(Some(panSem.Return rv),t) ->catalog_directory t hp tab segments records zones.
Proof.
intros M Dir A Read Off Width Id Run.
destruct(seq_return_after _ _ _ _ _ (frame_statement_exit (removal_call false) eq_refl) Run)as(u & Step & End).
destruct(returning_local_call s u None (strlit "bal_list_remove_idx")(removal_args false) Step)as(b & ls & sh & v & fin & (vs & Args & Look & Tick) & Call & Frame & Local).
change(extra.OPT_MMAP(eval s)[panLang.Load One(Op Add[RField 1(loc "m");loc "which"]);loc "esz";loc "idx"]=Some vs)in Args.
cbn [extra.OPT_MMAP]in Args;change(eval s(loc "esz")=Some(ValWord(n2w(account_list_width k))))in Width;change(eval s(loc "idx")=Some(ValWord idx))in Id;rewrite Width,Id in Args.
destruct(eval s(panLang.Load One _))as[out|]eqn:E in Args;[|discriminate];injection Args as <-.
destruct(scalar_load_word _ _ _ E)as(l & ->).
destruct(loaded_value_address s _ l E)as(a & Addr & _ & Cell);destruct(addition_inputs s _ _ _ Addr)as(p & delta & P & D & Eq).
rewrite Read in P;injection P as <-;change(eval s(loc "which")=Some(ValWord(n2w(account_list_offset k))))in Off;rewrite Off in D;injection D as <-;injection Eq as ->.
assert(Decl:FLOOKUP guest_table(strlit "bal_list_remove_idx")=Some([(strlit "l",One);(strlit "esz",One);(strlit "idx",One)],(function_body guestFn_bal_list_remove_idx,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Decl in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?en)=_=>set(entry:=en)in * end.
pose proof(catalog_directory_remove entry fin hp tab segments records zones ad k l v
(catalog_directory_same_frame s entry hp tab segments records zones eq_refl Dir) A Cell M eq_refl eq_refl Call)as Final.
change(evaluate(panLang.Return(Const(n2w 0)),u)=(Some(panSem.Return rv),t))in End;rewrite evaluate_eqn in End;cbn [evaluate_body eval]in End;injection End as _ <-.
exact(catalog_directory_same_frame fin (empty_locals u) hp tab segments records zones Frame Final).
Qed.
End Qz1536.

Module Qz1537.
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
Import Qz5 Qz3 Qz1 Qz7f Qzdb Qz49 Qz4c Qz4d Qz172 Qz64 Qzd8.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Import Qz95b Qza18 Qz63 Qz17 Qz162 Qz4b Qz15f Qza4 Qz14f Qz46 Qz8c Qz3c.
Import Qz10a5 Qz2a0.
Import Qz13dc.
Import Qz13dd Qz39b Qz10a8.
Import Qz13de Qzfe6.
Import Qz141a Qz10a9 Qz638.
Import Qz141b Qz4c Qz7f Qzdb.
Import Qzfe4 Qz141c Qz7e Qz684 Qz50.
Import alignment.
Import Parameters.
Import Qz63c Qz6b0 Qz6af Qz681 Qz183 Qz15f Qz46.
Import Qz141d Qz630.
Import Qz141e Qz1421 Qz1422.

Import Qz1423 Qz68d.
Import Qz69e Qz1427 Qz1424 Qz1a3 Qz1425 Qz13e5 Qz2f5.
Local Opaque guestAst.
Import Qz1428 Qz1421 Qz141c Qz67b.
Import Qz1429 Qz1426.
Import Qz69c Qz142a Qz142f.
Import Qz1430 Qz1431.
Import Qz1432 Qz14bd.
Import Qz14be.
Import Qz14bf Qz149d.
Import Qz14c0 Qz14af Qz14c1.
Import Qz14c2 Qz14c4 Qz14c3 Qz14cb.
Import Qz14d0 Qz14d3 Qz14d7 Qz14de Qz1427 Qz13e5 Qz2f5.
Import Qz14df Qz14b4 Qz14b9 Qz1425.
Import Qz1535 Qz2ff Qz66d Qz195 Qz29f Qzc2c.
Import Qz14e3 Qz1523 Qz1522 Qz51a Qze5 Qz684 Qz8c Qz1a3 Qz346 Qz384.
Import Qz1536 Qz68d Qz689 Qz68b Qz50 Qz14b8.
Theorem catalog_remove_function {F}(s t:state 64 F)hp tab segments records zones k key idx rv:
mapped s ->catalog_directory s hp tab segments records zones ->has_word s(strlit "addr")key ->
has_word s(strlit "which")(n2w(account_list_offset k)) ->has_word s(strlit "esz")(n2w(account_list_width k)) ->has_word s(strlit "idx")idx ->
evaluate(function_body guestFn_bal_remove_change,s)=(Some(panSem.Return rv),t) ->catalog_directory t hp tab segments records zones.
Proof.
intros M Dir Key Off Width Id Run;pose proof Dir as(H & Name & Floor & Bounds & Index & Lists).
destruct(binding_returns_with_clock _ _ _ _ _ _ _ _ _ _ (reached_root (removal_lookup false)s) Run)
as(vs & b & ls & rt & val & z & last & Args & Look & GetAt & Call & At & Tail & Exit & Tick).
cbn [removal_table removal_key extra.OPT_MMAP loc eval]in Args;rewrite Name,Key in Args;injection Args as <-.
assert(Decl:FLOOKUP guest_table(strlit "htab_get")=Some([(strlit "t",One);(strlit "key",One)],(function_body guestFn_htab_get,Comb[One;One])))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Decl in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?en)=_=>set(get:=en)in * end.
pose proof(get_return_frame get z _ (proj1 M) Call)as Fr.
destruct(lookup_return_value _ _ _ Call)as[->|(st & v & Site & LoadedValue & ->)].
- lazymatch type of Tail with evaluate(_,?en)=_=>set(entry:=en)in * end.
assert(Row:FLOOKUP(locals entry)(strlit "m")=Some(panSem.RStruct[ValWord(n2w 0);ValWord(n2w 0)]))by(unfold entry;cbn [removal_row set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
rewrite evaluate_eqn in Tail;cbn [removal_choice evaluate_body]in Tail;rewrite fix_clock_evaluate,(evaluate_eqn(removal_guard false))in Tail;cbn [removal_guard removal_row removal_return evaluate_body eval]in Tail;rewrite Row in Tail.
change(match evaluate(panLang.Return(Const(n2w 0)),entry) with |(Some _ as res,u)=>(res,u)|(None,u)=>evaluate(removal_tail false,u)end=(Some(panSem.Return rv),last))in Tail.
rewrite(evaluate_eqn(panLang.Return _))in Tail;cbn[evaluate_body eval]in Tail;injection Tail as _ <-.
apply(catalog_directory_same_frame s t hp tab segments records zones);[rewrite Exit;exact Fr|exact Dir].
- destruct(scalar_load_word _ _ _ LoadedValue)as(ad & ->).
lazymatch type of Tail with evaluate(_,?en)=_=>set(entry:=en)in * end.
assert(Row:FLOOKUP(locals entry)(strlit "m")=Some(panSem.RStruct[ValWord(n2w 1);ValWord ad]))by(unfold entry;cbn [removal_row set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
rewrite evaluate_eqn in Tail;cbn [removal_choice evaluate_body]in Tail;rewrite fix_clock_evaluate,(evaluate_eqn(removal_guard false))in Tail;cbn [removal_guard removal_row removal_return evaluate_body eval]in Tail;rewrite Row in Tail.
change(match evaluate(Skip,entry) with |(Some _ as res,u)=>(res,u)|(None,u)=>evaluate(removal_tail false,u)end=(Some(panSem.Return rv),last))in Tail.
rewrite(evaluate_eqn Skip)in Tail;change(evaluate(removal_tail false,entry)=(Some(panSem.Return rv),last))in Tail.
destruct(builder_index_values s hp tab 20 24 segments(fun _ p=>records p) Index)as(Layout & Values).
pose proof(outer_hit_owned get z tab key ad records (proj1 M) eq_refl eq_refl Values Call)as A.
assert(Local:forall x,x<>strlit "m" ->FLOOKUP(locals entry)x=FLOOKUP(locals s)x)by(intros x N;unfold entry;cbn [removal_row set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence).
apply(catalog_directory_same_frame last t hp tab segments records zones Exit).
refine(catalog_remove_tail entry last hp tab segments records zones k ad idx rv (path_mapped _ _ _ _ M At)
(catalog_directory_same_frame s entry hp tab segments records zones Fr Dir) A _ _ _ _ Tail).
+ cbn [eval loc];rewrite Row;reflexivity.
+ unfold has_word;rewrite Local by discriminate;exact Off.
+ unfold has_word;rewrite Local by discriminate;exact Width.
+ unfold has_word;rewrite Local by discriminate;exact Id.
Qed.
End Qz1537.

Module Qz1538.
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
Import Qz5 Qz3 Qz1 Qz7f Qzdb Qz49 Qz4c Qz4d Qz172 Qz64 Qzd8.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Import Qz95b Qza18 Qz63 Qz17 Qz162 Qz4b Qz15f Qza4 Qz14f Qz46 Qz8c Qz3c.
Import Qz10a5 Qz2a0.
Import Qz13dc.
Import Qz13dd Qz39b Qz10a8.
Import Qz13de Qzfe6.
Import Qz141a Qz10a9 Qz638.
Import Qz141b Qz4c Qz7f Qzdb.
Import Qzfe4 Qz141c Qz7e Qz684 Qz50.
Import alignment.
Import Parameters.
Import Qz63c Qz6b0 Qz6af Qz681 Qz183 Qz15f Qz46.
Import Qz141d Qz630.
Import Qz141e Qz1421 Qz1422.

Import Qz1423 Qz68d.
Import Qz69e Qz1427 Qz1424 Qz1a3 Qz1425 Qz13e5 Qz2f5.
Local Opaque guestAst.
Import Qz1428 Qz1421 Qz141c Qz67b.
Import Qz1429 Qz1426.
Import Qz69c Qz142a Qz142f.
Import Qz1430 Qz1431.
Import Qz1432 Qz14bd.
Import Qz14be.
Import Qz14bf Qz149d.
Import Qz14c0 Qz14af Qz14c1.
Import Qz14c2 Qz14c4 Qz14c3 Qz14cb.
Import Qz14d0 Qz14d3 Qz14d7 Qz14de Qz1427 Qz13e5 Qz2f5.
Import Qz14df Qz14b4 Qz14b9 Qz1425 Qz14b8.
Import Qz14e3 Qz1535 Qz2ff Qz66d Qz195 Qz384 Qz29f Qzc2c.
Definition account_row_pair kind k:=(kind=BalanceRow /\k=BalanceList) \/(kind=CodeRow /\k=CodeList).
Import Qz14d5.
Lemma account_row_returned_list {F}kind k(s t:state 64 F)ptr rv:
account_row_pair kind k ->has_word s(strlit "ad")ptr ->evaluate(row_update kind,s)=(Some(panSem.Return rv),t) ->
exists l,eval s(row_list kind)=Some(ValWord l) /\gas_cell s ptr(account_list_offset k)=Word l.
Proof.
intros Pair Ad Run;destruct(returned_bind_state _ _ _ _ _ _ _ _ Run)as(vs & b & ls & rt & val & mid & last & Args & Rest).
change(extra.OPT_MMAP(eval s)[row_list kind;Const(n2w(row_width kind));loc "idx"]=Some vs)in Args.
cbn [extra.OPT_MMAP]in Args;destruct(eval s(row_list kind))as[v|]eqn:E;[|discriminate].
destruct Pair as[(-> & ->)|(-> & ->)];destruct(scalar_load_word _ _ _ E)as(l & ->);exists l;split;[reflexivity| |reflexivity|].
all:destruct(local_field_pointer s _ _ l E)as(p & P & Cell);unfold has_word in P;rewrite Ad in P;injection P as <-;exact Cell.
Qed.
Theorem catalog_account_row_function {F}kind k(start s t:state 64 F) hp tab segments records zones key idx rv:
account_row_pair kind k ->mapped start ->base_addr start=n2w sourceBase ->reached Qz1d.entry_call start(function_body(row_function kind))s ->
catalog_directory s hp tab segments records zones ->aligned 3 hp ->w2n hp<=w2n heap_limit ->has_word s(strlit "addr")key ->
(forall a,query_words key 20 a ->exists b len,segments b len /\contained_word b len a) ->w2n key+20<=dimword 64 ->
has_word s(strlit "idx")idx ->row_values kind s ->evaluate(function_body(row_function kind),s)=(Some(panSem.Return rv),t) ->
exists stop more rs zs,w2n hp<=w2n stop<=w2n heap_limit /\directory_growth hp segments records zones more rs zs /\catalog_directory t stop tab more rs zs.
Proof.
intros Pair M Base At Dir Al High Key Query Fit I V Run.
assert(Body:function_body(row_function kind)=DecCall(strlit "ad")One(strlit "bal_ensure_account")[loc "addr"](row_update kind))by(destruct Pair as[(-> & _)|(-> & _)];reflexivity).
rewrite Body in At,Run.
destruct(catalog_after_account_binding start s t (row_update kind) hp tab segments records zones key rv M Base At Dir Al High Key Query Fit Run)
as(caller & last & ptr & mid & seg & rs & zs & Here & Tail & Exit & Ad & Locals & Align & Grow & Member & First & Next).
destruct(account_row_returned_list kind k caller last ptr rv Pair Ad Tail)as(l & Arg & Cell).
assert(Id:has_word caller(strlit "idx")idx)by(unfold has_word;rewrite Locals by discriminate;exact I).
assert(Values:row_values kind caller).
{ destruct Pair as[(-> & _)|(-> & _)].
- destruct V as(w & Val & Ty);exists w;rewrite Locals by discriminate;auto.
- destruct V as(c & len & C & L);exists c,len;unfold has_word;rewrite !Locals by discriminate;auto. }
destruct(catalog_directory_row kind caller last mid tab seg rs zs ptr k l idx rv Next Member Cell ltac:(destruct Pair as[(-> & ->)|(-> & ->)];reflexivity)
(path_mapped _ _ _ _ M Here)(proj2 Grow) Arg Id Values Tail)as(stop & more & fresh & Room & Second & End).
exists stop,more,rs,fresh;split;[lia|split;[eapply directory_growth_trans;[exact(proj1 Grow)|exact First|exact Second]|]];exact(catalog_directory_same_frame last t stop tab more rs fresh Exit End).
Qed.
End Qz1538.

Module Qz1539.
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
Import Qz5 Qz3 Qz1 Qz7f Qzdb Qz49 Qz4c Qz4d Qz172 Qz64 Qzd8.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Import Qz95b Qza18 Qz63 Qz17 Qz162 Qz4b Qz15f Qza4 Qz14f Qz46 Qz8c Qz3c.
Import Qz10a5 Qz2a0.
Import Qz13dc.
Import Qz13dd Qz39b Qz10a8.
Import Qz13de Qzfe6.
Import Qz141a Qz10a9 Qz638.
Import Qz141b Qz4c Qz7f Qzdb.
Import Qzfe4 Qz141c Qz7e Qz684 Qz50.
Import alignment.
Import Parameters.
Import Qz63c Qz6b0 Qz6af Qz681 Qz183 Qz15f Qz46.
Import Qz141d Qz630.
Import Qz141e Qz1421 Qz1422.

Import Qz1423 Qz68d.
Import Qz69e Qz1427 Qz1424 Qz1a3 Qz1425 Qz13e5 Qz2f5.
Local Opaque guestAst.
Import Qz1428 Qz1421 Qz141c Qz67b.
Import Qz1429 Qz1426.
Import Qz69c Qz142a.
Import Qz1430 Qz1431.
Import Qz1432 Qz14bd.
Import Qz14be.
Import Qz14bf Qz149d.
Import Qz14c0 Qz14af Qz14c1.
Import Qz14c2 Qz14c4 Qz14c3 Qz14cb.
Import Qz14d0 Qz14d3 Qz14d7 Qz14de Qz1427 Qz13e5 Qz2f5.
Import Qz14df Qz14b4 Qz14b9 Qz1425 Qz14b8.
Import Qz14e3 Qz1535 Qz2ff Qz66d Qz195 Qz384 Qz29f Qzc2c.
Import Qz159 Qz142f Qz191.
Import Qz14d5.
Theorem catalog_nonce_function {F}(start s t:state 64 F) hp tab segments records zones key idx val rv:
mapped start ->base_addr start=n2w sourceBase ->reached Qz1d.entry_call start(function_body guestFn_add_nonce_change)s ->
catalog_directory s hp tab segments records zones ->aligned 3 hp ->w2n hp<=w2n heap_limit ->has_word s(strlit "addr")key ->
(forall a,query_words key 20 a ->exists b len,segments b len /\contained_word b len a) ->w2n key+20<=dimword 64 ->
has_word s(strlit "idx")idx ->has_word s(strlit "new_nonce")val ->evaluate(function_body guestFn_add_nonce_change,s)=(Some(panSem.Return rv),t) ->
exists stop more rs zs,w2n hp<=w2n stop<=w2n heap_limit /\directory_growth hp segments records zones more rs zs /\catalog_directory t stop tab more rs zs.
Proof.
intros M Base At Dir Al High Key Query Fit I V Run.
destruct(catalog_after_account_binding start s t _ hp tab segments records zones key rv M Base At Dir Al High Key Query Fit Run)
as(caller & last & ptr & mid & seg & rs & zs & Here & Tail & Exit & Ad & Locals & Align & Grow & Member & First & Next).
destruct(returned_decl _ _ _ _ _ _ _ Tail)as(v & u & Read & Rest & ->);destruct(scalar_load_word _ _ _ Read)as(l & ->).
destruct(local_field_pointer caller _ _ l Read)as(p & P & Cell);unfold has_word in P;rewrite Ad in P;injection P as <-.
lazymatch type of Rest with evaluate(_,?st)=_=>set(scan:=st)in * end.
assert(Same:state_frame scan=state_frame caller)by reflexivity.
assert(D:catalog_directory scan mid tab seg rs zs)by(exact(catalog_directory_same_frame caller scan mid tab seg rs zs Same Next)).
assert(Id:has_word scan(strlit "idx")idx /\has_word scan(strlit "new_nonce")val).
{ unfold scan,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE,!Locals by discriminate;auto. }
destruct(catalog_directory_nonce scan u mid tab seg rs zs ptr l idx val rv D Member Cell (path_mapped _ _ _ _ M Here)(proj2 Grow)(bind_same _ _ _)(proj1 Id)(proj2 Id)Rest)
as(stop & more & fresh & Room & Second & End).
exists stop,more,rs,fresh;split;[lia|split;[eapply directory_growth_trans;[exact(proj1 Grow)|exact First|exact Second]|]].
apply(catalog_directory_same_frame u t stop tab more rs fresh);[rewrite Exit;reflexivity|exact End].
Qed.
End Qz1539.

Module Qz153a.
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
Import Qz195 Qz5 Qz3 Qz7e Qz19d Qz1 Qz4d1 Qz46b Qz320 Qz2f4 Qz31f Qz5f5.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Definition account_change_args off width:list(exp 64):=[loc "addr";Const(n2w off);Const(n2w width);loc "idx"].
Definition account_change_call off width:=Call(Some(None,None))(strlit "bal_remove_change")(account_change_args off width).
Import Qz1490 Qz152d Qz14af Qz14b2.
Definition vector_tag (p:prog 64):N:=match p with
|DecCall _ One f _ (DecCall _ One g [panLang.Load _ _;Const w;_] _)=>
if bool_decide(f=strlit "bal_ensure_account" /\g=strlit "lst_upsert_idx") then
if bool_decide(w=n2w 40) then 1 else if bool_decide(w=n2w 24) then 2 else 0 else 0
|DecCall _ One f _ (Dec n _ (panLang.Load _ _) (Dec _ _ _ (Dec _ _ _ _)))=>
if bool_decide(f=strlit "bal_ensure_account" /\n=strlit "l") then 3 else 0
|_=>if account_change_head p then 4 else 0 end.
Definition exact_vector_head(body p:prog 64):=negb(vector_tag p=?0) &&(vector_tag p=?vector_tag body).
Definition vector_origin_ok (name:funname)(body:prog 64):=
forallb(declaration_origin(exact_vector_head body)(fun f=>bool_decide(f=name)))(functions guestAst) &&
forallb(excluded_entry(disallowed_parent(exact_vector_head body)(fun _=>false))(fun _=>true))(functions guestAst) &&
excludes_site(disallowed_parent(exact_vector_head body)(fun _=>false))(fun _=>true)system_incorporate_call &&
negb(exact_vector_head body system_incorporate_call) && exact_vector_head body body.
Example vector_origin_checks:
vector_origin_ok(strlit "add_balance_change")(function_body guestFn_add_balance_change)=true /\
vector_origin_ok(strlit "add_nonce_change")(function_body guestFn_add_nonce_change)=true /\
vector_origin_ok(strlit "add_code_change")(function_body guestFn_add_code_change)=true /\
vector_origin_ok(strlit "bal_remove_change")(function_body guestFn_bal_remove_change)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma vector_entry_parameters {F}name body(before en:state 64 F):
vector_origin_ok name body=true ->code before=guest_table ->reached system_incorporate_call before body en ->
exists vs ls rt,lookup_code guest_table name vs=Some(body,(ls,rt)) /\locals en=ls.
Proof.
intros Check C At;unfold vector_origin_ok in Check;repeat rewrite Bool.andb_true_iff in Check;destruct Check as((((D & Parents) & Safe) & Off) & Yes);apply negb_true_iff in Off.
destruct(reached_incoming (exact_vector_head body)(fun _=>false)(fun f=>bool_decide(f=name)) D Parents system_incorporate_call before en body C Safe Off At Yes)
as(site & caller & Visit & _ & [Bad|(fn & args & ls & rt & Name & Here & (vals & A & Look & Tick) & ->)]);[discriminate Bad|].
apply bool_decide_spec in Name;subst fn;exists vals,ls,rt;rewrite(path_code _ _ C _ _ Visit)in Look;auto.
Qed.
End Qz153a.

Module Qz153b.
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
Import Qz195 Qz5 Qz3 Qz7e Qz19d Qz1 Qz4d1 Qz46b Qz320 Qz2f4 Qz31f Qz5f5.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Qz1490 Qz152d Qz14af Qz14b2.
Import Qz153a Qz196.
Import list.
Ltac vector_lookup_types Look Locals Decl :=
revert Locals;unfold lookup_code in Look;rewrite Decl in Look;destruct(_ && _)%bool eqn:OK in Look;[|discriminate Look];
apply Bool.andb_true_iff in OK as[_ Rel];apply bool_decide_spec in Rel;
repeat match type of Rel with list.LIST_REL _ (_::_) _=>inversion Rel;subst;clear Rel;match goal with H:list.LIST_REL _ _ _|-_=>rename H into Rel end end;
inversion Rel;subst;clear Rel;injection Look as <-;let Loc := fresh in intro Loc;unfold has_word;rewrite Loc;
cbn [snd] in *;repeat match goal with H:One=shape_of ?x |- _=>destruct(shaped_one x(eq_sym H))as[? ->];clear H end.
Lemma vector_balance_parameters {F}(before en:state 64 F):
code before=guest_table ->reached system_incorporate_call before(function_body guestFn_add_balance_change)en ->exists key idx,has_word en(strlit "addr")key /\has_word en(strlit "idx")idx /\row_values BalanceRow en.
Proof.
intros C At;destruct(vector_entry_parameters _ _ before en (proj1 vector_origin_checks) C At)as(vs & ls & rt & Look & Locals).
assert(Decl:FLOOKUP guest_table(strlit "add_balance_change")=Some([(strlit "addr",One);(strlit "idx",One);(strlit "post_balance",Comb[One;One;One;One])],(function_body guestFn_add_balance_change,One)))by(vm_compute;reflexivity).
unfold row_values;vector_lookup_types Look Locals Decl;repeat eexists;try reflexivity;auto.
Qed.
Lemma vector_nonce_parameters {F}(before en:state 64 F):
code before=guest_table ->reached system_incorporate_call before(function_body guestFn_add_nonce_change)en ->exists key idx val,has_word en(strlit "addr")key /\has_word en(strlit "idx")idx /\has_word en(strlit "new_nonce")val.
Proof.
intros C At;destruct(vector_entry_parameters _ _ before en (proj1(proj2 vector_origin_checks)) C At)as(vs & ls & rt & Look & Locals).
assert(Decl:FLOOKUP guest_table(strlit "add_nonce_change")=Some([(strlit "addr",One);(strlit "idx",One);(strlit "new_nonce",One)],(function_body guestFn_add_nonce_change,One)))by(vm_compute;reflexivity).
vector_lookup_types Look Locals Decl;repeat eexists;try reflexivity;auto.
Qed.
Lemma vector_code_parameters {F}(before en:state 64 F):
code before=guest_table ->reached system_incorporate_call before(function_body guestFn_add_code_change)en ->exists key idx,has_word en(strlit "addr")key /\has_word en(strlit "idx")idx /\row_values CodeRow en.
Proof.
intros C At;destruct(vector_entry_parameters _ _ before en (proj1(proj2(proj2 vector_origin_checks))) C At)as(vs & ls & rt & Look & Locals).
assert(Decl:FLOOKUP guest_table(strlit "add_code_change")=Some([(strlit "addr",One);(strlit "idx",One);(strlit "code",One);(strlit "code_len",One)],(function_body guestFn_add_code_change,One)))by(vm_compute;reflexivity).
unfold row_values;vector_lookup_types Look Locals Decl;repeat eexists;try reflexivity;auto.
Qed.
Lemma vector_remove_parameters {F}(before en:state 64 F):
code before=guest_table ->reached system_incorporate_call before(function_body guestFn_bal_remove_change)en ->exists key idx,has_word en(strlit "addr")key /\has_word en(strlit "idx")idx.
Proof.
intros C At;destruct(vector_entry_parameters _ _ before en (proj2(proj2(proj2 vector_origin_checks))) C At)as(vs & ls & rt & Look & Locals).
assert(Decl:FLOOKUP guest_table(strlit "bal_remove_change")=Some([(strlit "addr",One);(strlit "which",One);(strlit "esz",One);(strlit "idx",One)],(function_body guestFn_bal_remove_change,One)))by(vm_compute;reflexivity).
vector_lookup_types Look Locals Decl;repeat eexists;try reflexivity;auto.
Qed.
End Qz153b.

Module Qz153c.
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
Import Qz5 Qz3 Qz1 Qz7f Qzdb Qz49 Qz4c Qz4d Qz172 Qz64 Qzd8.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Import Qz95b Qza18 Qz63 Qz17 Qz162 Qz4b Qz15f Qza4 Qz14f Qz46 Qz8c Qz3c.
Import Qz10a5 Qz2a0.
Import Qz13dc.
Import Qz13dd Qz39b Qz10a8.
Import Qz13de Qzfe6.
Import Qz141a Qz10a9 Qz638.
Import Qz141b Qz4c Qz7f Qzdb.
Import Qzfe4 Qz141c Qz7e Qz684 Qz50.
Import alignment.
Import Parameters.
Import Qz63c Qz6b0 Qz6af Qz681 Qz183 Qz15f Qz46.
Import Qz141d Qz630.
Import Qz141e Qz1421 Qz1422.

Import Qz1423 Qz68d.
Import Qz69e Qz1427 Qz1424 Qz1a3 Qz1425 Qz13e5 Qz2f5.
Local Opaque guestAst.
Import Qz1428 Qz1421 Qz141c Qz67b.
Import Qz1429 Qz1426.
Import Qz69c Qz142a Qz142f.
Import Qz1430 Qz1431.
Import Qz1432 Qz14bd.
Import Qz14be.
Import Qz14bf Qz149d.
Import Qz14c0 Qz14af Qz14c1.
Import Qz14c2 Qz14c4 Qz14c3 Qz14cb.
Import Qz14d0 Qz14d3 Qz14d7 Qz14de Qz1427 Qz13e5 Qz2f5.
Import Qz14df Qz14b4 Qz14b9 Qz1425 Qz14b8.
Import Qz14e3 Qz1535 Qz2ff Qz66d Qz195 Qz384 Qz29f Qzc2c.
Import Qz1537 Qz1538 Qz1539 Qz14d5 Qz153b Qz19d Qz5f5 Qz1490 Qz152d.
Theorem catalog_vector_function {F}(start before s t:state 64 F) cmd hp tab segments records zones rv:
List.In cmd vector_bodies ->mapped start ->base_addr start=n2w sourceBase ->reached Qz1d.entry_call start system_incorporate_call before ->
reached system_incorporate_call before cmd s ->catalog_directory s hp tab segments records zones ->aligned 3 hp ->w2n hp<=w2n heap_limit ->
(forall key,has_word s(strlit "addr")key ->(forall a,query_words key 20 a ->exists b len,segments b len /\contained_word b len a) /\w2n key+20<=dimword 64) ->
evaluate(cmd,s)=(Some(panSem.Return rv),t) ->
exists stop more rs zs,w2n hp<=w2n stop<=w2n heap_limit /\directory_growth hp segments records zones more rs zs /\catalog_directory t stop tab more rs zs.
Proof.
intros Choices M Base Start At Dir Al High Query Run.
pose proof(path_code _ _ (proj1 M) _ _ Start)as C;pose proof(reached_trans _ _ _ _ _ _ Start At)as Enter.
destruct Choices as[<-|[<-|[<-|[<-|[]]]]].
- destruct(vector_balance_parameters before s C At)as(key & idx & K & I & V);destruct(Query key K)as(Q & Fit).
exact(catalog_account_row_function BalanceRow BalanceList start s t hp tab segments records zones key idx rv (or_introl(conj eq_refl eq_refl)) M Base Enter Dir Al High K Q Fit I V Run).
- destruct(vector_nonce_parameters before s C At)as(key & idx & v & K & I & V);destruct(Query key K)as(Q & Fit).
exact(catalog_nonce_function start s t hp tab segments records zones key idx v rv M Base Enter Dir Al High K Q Fit I V Run).
- destruct(vector_code_parameters before s C At)as(key & idx & K & I & V);destruct(Query key K)as(Q & Fit).
exact(catalog_account_row_function CodeRow CodeList start s t hp tab segments records zones key idx rv (or_intror(conj eq_refl eq_refl)) M Base Enter Dir Al High K Q Fit I V Run).
- destruct(vector_remove_parameters before s C At)as(key & idx & K & I).
destruct(account_change_field before s C At)as(off & width & Shape & O & W).
exists hp,segments,records,zones;split;[lia|split;[apply directory_growth_refl|]].
destruct Shape as[(-> & ->)|[(-> & ->)|(-> & ->)]];[apply(catalog_remove_function s t hp tab segments records zones BalanceList key idx rv)|apply(catalog_remove_function s t hp tab segments records zones NonceList key idx rv)|apply(catalog_remove_function s t hp tab segments records zones CodeList key idx rv)];try assumption;exact(path_mapped _ _ _ _ M Enter).
Qed.
End Qz153c.

Module Qz153d.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import Qz1435 Qzd65 Qz9fd Qzc2d Qz9f7 Qz67b Qz183 Qz162 Qz46 Qzd64 Qzd63 Qz889 Qzc30 Qz6b3 Qzd66 Qz6b0 Qz6b5 Qzd76 Qzd6a Qzdb Qz17 Qz1d Qz7e Qz19d Qz1a3 Qz50 Qz2ff Qz1 Qz4b Qz3 Qz5 Qz2f5 Qz942 Qz992.
Open Scope N_scope.
Local Abbreviation union_body := (function_body guestFn_htab_union_into).
Import alignment.
Import Qzde7 Qzd60.
Import Parameters.
Import Qz1436 Qz143f Qz1467 Qz5f7 Qz1490 Qz149c Qz39b Qz316 Qz5dd Qz2f5 Qz1ad Qz43d Qz31f Qz319 Qzc77 Qz31a Qz5f Qz1d Qz31c Qz436 Qz78e Qz5f6 Qzcef Qzb06 Qz2f4 Qz99a Qz5f9 Qz1460 Qz149d Qz51.
Import Qz5f5 Qz148f Qz14a5 Qz150d Qz1444 Qzdeb Qz13e7 Qz1440 Qzd62.
Import Qz1531 Qz151c Qz1533 Qz14f3 Qz153c Qz151b Qz14f2 Qz14d5 Qz14be Qz14f1 Qz153b Qz1525 Qz152b Qz1530 Qz1523 Qz14bb Qz14bc Qz14eb.
Import Qz14f0.
Theorem catalog_indexed_vector_transfer_for_rows {F}(start en b u z:state 64 F)bs pl rows n bo arr tx log buf cell pins
hp directory segments records zones f (vs:list(panSem.v 64)) cmd ls rt rv:
let builder:=BuilderKeyBuffer buf in
mapped start ->base_addr start=n2w sourceBase ->reached Qz1d.entry_call start system_incorporate_call en ->
w2n sponge_frontier<=w2n cell ->w2n cell+8<=w2n bs ->pinned_transaction_rows pins ->
List.In f (map strlit ["add_balance_change";"add_nonce_change";"add_code_change";"bal_remove_change"]) ->
lookup_code guest_table f vs=Some(cmd,(ls,rt)) ->
reached system_incorporate_call en builder_incorporation_call b ->
reached builder_incorporation_call b cmd u ->evaluate(cmd,u)=(Some(panSem.Return rv),z) ->
active_block_transaction_tables u bs pl rows n bo arr tx log builder ->
separated_builder_index u bs pl rows n bo arr tx log builder buf segments records zones ->pinned_sources u tx pins ->
catalog_directory u hp directory segments records zones ->
catalog_table_snapshot u hp bs pl rows n bo arr tx log builder segments records zones ->
catalog_protected_region segments records zones bs 80 ->
catalog_protected_region segments records zones tx 72 ->
catalog_protected_region segments records zones cell 8 ->
(forall key,has_word u(strlit "addr")key ->w2n key+20<=dimword 64 /\transaction_key_words u bs pl rows n bo arr tx log builder key 20) ->
exists stop more rs zs,w2n hp<=w2n stop /\directory_growth hp segments records zones more rs zs /\
catalog_directory z stop directory more rs zs /\catalog_table_snapshot z stop bs pl rows n bo arr tx log builder more rs zs /\
active_block_transaction_tables z bs pl rows n bo arr tx log builder /\
separated_builder_index z bs pl rows n bo arr tx log builder buf more rs zs /\
(forall a,pinned_word tx cell pins a ->memory z a=memory u a) /\retains_account_write u z bs pl rows n bo arr tx log builder.
Proof.
intros builder M Base Root Floor Before Off Names Look Bsite At Run Group Index Pin Dir Snapshot BlockOwned TxOwned CellOwned Operand.
pose proof(reached_trans _ _ _ _ _ _ Root Bsite)as ToB;pose proof(path_mapped _ _ _ _ M ToB)as Mb;pose proof(path_code _ _ (proj1 Mb) _ _ At)as C.
assert(Vec:List.In f builder_vector_changes)by(change(List.In f(map strlit["add_balance_change";"add_nonce_change";"add_code_change";"add_storage_write";"bal_remove_change";"remove_storage_write"]));cbn[map List.In]in *;tauto).
assert(Full:List.In f Qz148f.withdrawal_account_changes)by(cbn[Qz148f.withdrawal_account_changes map List.In]in *;tauto).
pose proof(account_vector_body f vs cmd ls rt Full Vec Look)as Vbody.
assert(Safe:check_marks [] cmd=true /\writes_other_heap cmd=true /\excludes_site mem_init_mark after_memory_init cmd=true /\
keeps_key(strlit "bs")after_init_name cmd=true /\keeps_key(strlit "ts")preserves_transaction_pointer cmd=true).
{ destruct Vec as[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]];
first [lookup_merge_table_body Look (function_body guestFn_add_balance_change)
|lookup_merge_table_body Look (function_body guestFn_add_nonce_change)
|lookup_merge_table_body Look (function_body guestFn_add_code_change)
|lookup_merge_table_body Look (function_body guestFn_add_storage_write)
|lookup_merge_table_body Look (function_body guestFn_bal_remove_change)
|lookup_merge_table_body Look (function_body guestFn_remove_storage_write)];
repeat split;reflexivity. }
destruct Safe as(Marks & Pure & NoInit & Block & Tx).
pose proof Group as(front & old & fresh & H & A & Hi & BL & TL & _ & _ & B & T & _ & Gr & _).
unfold heap_ptr_at in H;rewrite (proj1 Dir) in H;injection H as <-;pose proof(proj1 Dir)as H.
destruct(returning_marked_heap_floor cmd u z (w2n hp) rv C Marks Pure NoInit
(ex_intro _ hp(conj H(conj(N.le_refl _)Hi))) Run)as(stop & Ptr & Grow).
assert(Range:heap_in_range u).
{ exists hp;split;[exact H|unfold valid_heap_mark;change(w2n hp<=scratchStart)in Hi;assert(sourceBase<=w2n sponge_frontier)by(vm_compute;discriminate);split;[lia|exact(conj Hi A)]]. }
destruct(heap_run_post Qz1d.entry_call start 0 (proj1 M) Base (source_release_marks start M Base)(cmd,u)
(reached_trans _ _ _ _ _ _ ToB At) Pure _ _ Run Logic.I (N.le_0_l _) Range)as(h & P & _ & _ & Align).
rewrite Ptr in P;injection P as <-;destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
destruct(Index hp old fresh H B T Gr)as(r & Name & Width & Order & Ready & Apart & Scratch & SeparatedRanges).
set(frame:=sender_snapshot(indexed_vector_cells bs tx cell pins(old++fresh)r)(memory u)).
assert(SafeWord:owned_below frame hp).
{ intros a [Inside|[Pinned|(q & len & Seg & Cell)]].
- destruct Inside as[[_ Bound]|[[_ Bound]|(peer & base & len & R & Seg & _ & Bound)]];try lia.
pose proof(instance_span u hp peer base len (proj1(proj1 Gr peer R))Seg);lia.
- apply(proj2(pinned_heap_interval_for_rows u bs pl rows n bo arr tx log builder hp cell pins Group H ltac:(change(w2n sponge_frontier)with 2701132496 in Floor;lia) Before ltac:(lia) Off (fun off tab I=>proj2(proj1(Pin off tab I))) a Pinned)).
- pose proof(instance_span u hp r q len Ready Seg);unfold contained_word in Cell;lia. }
assert(Keep:forall a,cells frame a ->memory z a=memory u a).
{ assert(Key:exists key,has_word u(strlit "addr")key).
{ destruct Vbody as[<-|[<-|[<-|[<-|[]]]]].
- destruct(vector_balance_parameters en u (path_code _ _ (proj1 M) _ _ Root) (reached_trans _ _ _ _ _ _ Bsite At))as(key & _ & K & _ & _);eauto.
- destruct(vector_nonce_parameters en u (path_code _ _ (proj1 M) _ _ Root) (reached_trans _ _ _ _ _ _ Bsite At))as(key & _ & _ & K & _ & _);eauto.
- destruct(vector_code_parameters en u (path_code _ _ (proj1 M) _ _ Root) (reached_trans _ _ _ _ _ _ Bsite At))as(key & _ & K & _ & _);eauto.
- destruct(vector_remove_parameters en u (path_code _ _ (proj1 M) _ _ Root) (reached_trans _ _ _ _ _ _ Bsite At))as(key & _ & K & _);eauto. }
destruct Key as(key & K);destruct(Operand key K)as(Fit & Words).
assert(Bound:96<=w2n hp<=w2n heap_limit)by(change(w2n sponge_frontier)with 2701132496 in Floor;lia).
pose proof(catalog_vector_input_frame_for_rows u hp directory segments records zones bs pl rows n bo arr tx log builder cell pins old fresh r key
Dir Snapshot BlockOwned TxOwned CellOwned SeparatedRanges A Bound TL Off Pin K Fit Words B T Gr)as EntryDir.
assert(Setup:forall x,reached cmd u(function_body guestFn_bal_ensure_account)x ->framed_directory_entry x frame)by(intros x Here;exact(directory_at_vector_entry cmd u x _ frame Vbody C EntryDir Here (or_introl eq_refl))).
assert(Removal:forall x,reached cmd u(removal_lookup false)x ->resident_directory_entry x frame)by(intros x Here;apply framed_directory_readable;exact(directory_at_vector_entry cmd u x _ frame Vbody C EntryDir Here (or_intror eq_refl))).
refine(directory_vector_change start b u z frame f vs cmd ls rt rv hp M Base ToB Names Look At H Hi Setup _ Run).
intros x Here;exact(directory_removal_layout cmd start en u x frame Vbody (proj1 M) Root (reached_trans _ _ _ _ _ _ Bsite At) Removal Here). }
assert(Words:forall a,active_record_cells bs tx(old++fresh)a ->memory z a=memory u a)by(intros;apply Keep;left;assumption).
destruct(catalog_vector_function start en u z cmd hp directory segments records zones rv Vbody M Base Root
(reached_trans _ _ _ _ _ _ Bsite At) Dir A Hi
ltac:(intros key K;destruct(Operand key K)as(Fit & Q);split;[exact(catalog_transaction_key_segments u hp bs pl rows n bo arr tx log builder segments records zones key 20 Snapshot Q)|exact Fit]) Run)
as(top & more & rs & zs & Large & Progress & Final).
pose proof(proj1 Final)as PFinal;unfold heap_ptr_at in Ptr,PFinal;rewrite Ptr in PFinal;injection PFinal as <-.
assert(Kept:catalog_table_snapshot z stop bs pl rows n bo arr tx log builder more rs zs /\retains_account_write u z bs pl rows n bo arr tx log builder).
{ refine(catalog_snapshot_after_growth u z hp stop bs pl rows n bo arr tx log builder segments records zones more rs zs Snapshot Progress
(proj1 Grow) ltac:(pose proof(w2n_lt hp);lia) ltac:(pose proof(w2n_lt hp);lia) Dom Byte _ _ _).
- split;[exact Dom|intros a Own;apply Words;left;exact Own].
- split;[exact Dom|intros a Own;apply Words;right;left;exact Own].
- intros xs ys X Y All peer base len a Inside Seg Own.
destruct(record_groups_agree u hp hp bs tx _ _ old fresh xs ys _ _ B T Gr X Y All)as(<- & <-).
apply Words;right;right;exists peer,base,len;auto. }
exists stop,more,rs,zs;split;[exact(proj1 Grow)|split;[exact Progress|split;[exact Final|split;[exact(proj1 Kept)|]]]].
split.
- refine(active_sparse_frame u z bs pl rows n bo arr tx log builder hp stop Group H Ptr Align Grow _ _ Dom Byte _).
+ exact(run_keeps_key _ _ (proj1 block_pointer_after_init)(cmd,u) C Block _ _ Run).
+ exact(run_keeps_key _ _ (proj1 message_transaction_pointer)(cmd,u) C Tx _ _ Run).
+ intros xs ys X Y All;destruct(record_groups_agree u hp hp bs tx _ _ old fresh xs ys _ _ B T Gr X Y All)as(<- & <-);exact Words.
- split;[|split;[intros a Own;apply Keep;right;left;exact Own|exact(proj2 Kept)]].
intros h xs ys Ph B' T' Gr';unfold heap_ptr_at in Ph;rewrite Ptr in Ph;injection Ph as <-.
destruct(sparse_frame_row_lists u z bs tx hp stop _ old fresh xs ys ltac:(lia) TL (proj1 Grow) B T Gr Dom Byte Words B' T' Gr')as(<- & <-).
exists r;split.
+ assert(Key:keeps_key (builder_index_name false)vector_index_family cmd=true).
{ destruct Names as[<-|[<-|[<-|[<-|[]]]]];first[lookup_merge_table_body Look (function_body guestFn_add_balance_change)|lookup_merge_table_body Look (function_body guestFn_add_nonce_change)|lookup_merge_table_body Look (function_body guestFn_add_code_change)|lookup_merge_table_body Look (function_body guestFn_bal_remove_change)];reflexivity. }
rewrite(run_keeps_key _ _ vector_index_closed (cmd,u) C Key _ _ Run);exact Name.
+ split;[exact Width|split;[exact Order|split;[|split;[exact Apart|split;[exact Scratch|]]]]].
* destruct Ready as(L & W & Wide & Content);split;[exact L|split;[exact W|split;[exact Wide|]]].
refine(table_contents_frame u z hp stop _ _ _ (table_lanes r) _ Content (proj1 Grow) W eq_refl Dom Byte _).
intros base len a Seg Cell;apply Keep;right;right;exists base,len;auto.
* exact(catalog_table_after_growth u hp r segments records zones more rs zs Ready SeparatedRanges Progress).
Qed.

Theorem catalog_indexed_vector_transfer {F}(start en b u z:state 64 F)bs pl rows n bo arr tx log buf cell pins
hp directory segments records zones f (vs:list(panSem.v 64)) cmd ls rt rv:
let builder:=BuilderKeyBuffer buf in
mapped start ->base_addr start=n2w sourceBase ->reached Qz1d.entry_call start system_incorporate_call en ->
w2n sponge_frontier<=w2n cell ->w2n cell+8<=w2n bs ->map fst pins=[24;32;48] ->
List.In f (map strlit ["add_balance_change";"add_nonce_change";"add_code_change";"bal_remove_change"]) ->
lookup_code guest_table f vs=Some(cmd,(ls,rt)) ->
reached system_incorporate_call en builder_incorporation_call b ->
reached builder_incorporation_call b cmd u ->evaluate(cmd,u)=(Some(panSem.Return rv),z) ->
active_block_transaction_tables u bs pl rows n bo arr tx log builder ->
separated_builder_index u bs pl rows n bo arr tx log builder buf segments records zones ->pinned_sources u tx pins ->
catalog_directory u hp directory segments records zones ->
catalog_table_snapshot u hp bs pl rows n bo arr tx log builder segments records zones ->
catalog_protected_region segments records zones bs 80 ->
catalog_protected_region segments records zones tx 72 ->
catalog_protected_region segments records zones cell 8 ->
(forall key,has_word u(strlit "addr")key ->w2n key+20<=dimword 64 /\transaction_key_words u bs pl rows n bo arr tx log builder key 20) ->
exists stop more rs zs,w2n hp<=w2n stop /\directory_growth hp segments records zones more rs zs /\
catalog_directory z stop directory more rs zs /\catalog_table_snapshot z stop bs pl rows n bo arr tx log builder more rs zs /\
active_block_transaction_tables z bs pl rows n bo arr tx log builder /\
separated_builder_index z bs pl rows n bo arr tx log builder buf more rs zs /\
(forall a,pinned_word tx cell pins a ->memory z a=memory u a) /\retains_account_write u z bs pl rows n bo arr tx log builder.
Proof.
intros builder M B Root Low Before Off.
exact(catalog_indexed_vector_transfer_for_rows start en b u z bs pl rows n bo arr tx log buf cell pins
hp directory segments records zones f vs cmd ls rt rv M B Root Low Before (withdrawal_pinned_transaction_rows pins Off)).
Qed.
End Qz153d.

Module Qz153e.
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
Import Qz5 Qz3 Qz1 Qz195 Qz15f Qz46 Qz4d Qz49 Qz2a0 Qz8c Qz4c Qz885 Qza4 Qz60.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Qz13da Qz131 Qz6f Qz1b.
Import Qz13db Qz50 Qz154 Qz31.
Import Qz13de Qz13df Qz7f Qzdb Qz172 Qz95b Qz39b Qz10a8 Qz17 Qz4b Qz1a3 Qz162 Qz4c Qz63.
Import Qz159 Qz13e1 Qzc2c Qz1a2 Qz7e Qz19d.
Import Qz70 Qz13e2 Qz3e Qza8 Qz2b8 Qzef3.
Import Qz13e3 Qz459 Qz684 Qz2ff.
Import Qz13e4 Qz13e5 Qz5f7 Qz47b.
Import Qz145c Qz145d Qz1458 Qz68d Qz191.
Section BuilderIndex.
Context {F:Type}(storage:bool)(start:state 64 F)(buf:word 64)(P:state 64 F->Prop).
Local Abbreviation index_body:=(builder_index_body storage).
Definition pending_builder_index p:=forall s t rv,reached index_body start p s ->has_word s(strlit "kb")buf ->
P(state_frame s) ->evaluate(p,s)=(Some(panSem.Return rv),t) ->P(state_frame t).
Hypothesis M:mapped start.
Hypothesis Key:forall p s t,index_key_piece p ->reached index_body start p s ->has_word s(strlit "kb")buf ->
evaluate(p,s)=(None,t) ->P(state_frame s) ->locals t=locals s /\P(state_frame t).
Hypothesis Miss:pending_builder_index(builder_read_bind storage).
Lemma builder_index_prefix_key p q:index_key_piece p ->falls_through p=true ->pending_builder_index q ->pending_builder_index(Seq p q).
Proof.
intros Piece Fall Next s t rv At K Live Run;destruct(returning_sequence _ _ _ _ _ Fall Run)as(mid & Put & Tail).
destruct(Key p s mid Piece (reached_child _ _ _ _ _ _ At(seq_left_run _ _ _)) K Put Live)as(L & G).
apply(Next mid t rv (reached_child _ _ _ _ _ _ At(seq_right_run _ _ _ _ Put)));[unfold has_word;rewrite L;exact K|exact G|exact Tail].
Qed.
Lemma builder_index_prefix_lookup retshape args g e:
pending_builder_index(DecCall(strlit "m")retshape(strlit "htab_get")args (Seq(If g(panLang.Return e)Skip)(builder_read_bind storage))).
Proof.
intros s t rv At K Live Run;destruct(binding_returns_with_clock _ _ _ _ _ _ _ _ _ _ At Run)as(vs & body & ls & rt & val & mid & last & Args & Look & Enter & Get & Post & Tail & Exit & Cl).
rewrite(path_code _ _ (proj1 M) _ _ At)in Look;lookup_merge_table_body Look (function_body guestFn_htab_get).
pose proof(get_return_frame _ mid val (path_code _ _ (proj1 M) _ _ Enter) Get)as Frame.
lazymatch type of Tail with evaluate(_,?x)=_=>set(pre:=x)in * end.
assert(Fr:state_frame pre=state_frame s)by(exact Frame);rewrite Exit.
destruct(index_skipped_or_returned _ _ _ _ _ _ _ _ Post Tail)as[H|(Visit & Body)].
- now rewrite H,Fr.
- apply(Miss pre last rv Visit);[unfold pre,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact K|now rewrite Fr|exact Body].
Qed.
End BuilderIndex.

Theorem builder_index_from_miss {F}storage(start:state 64 F)(buf:word 64)(P:state 64 F->Prop):
mapped start ->
(forall p s t,index_key_piece p ->reached(builder_index_body storage)start p s ->has_word s(strlit "kb")buf ->
evaluate(p,s)=(None,t) ->P(state_frame s) ->locals t=locals s /\P(state_frame t)) ->
pending_builder_index storage start buf P (builder_read_bind storage) ->
forall t rv,FLOOKUP(globals start)builder_key=Some(ValWord buf) ->
P(state_frame start) ->evaluate(builder_index_body storage,start)=(Some(panSem.Return rv),t) ->P(state_frame t).
Proof.
intros M Key Miss t rv B Live Run.
assert(At:reached (builder_index_body storage) start (builder_index_body storage) start)by(apply reached_root).
destruct storage;cbn[builder_index_body]in At,Run.
all:destruct(returning_declaration _ _ _ _ _ _ _ _ _ At Run)as(x & last & Read & _ & Visit & Tail).
all:destruct(returned_decl _ _ _ _ _ _ _ Run)as(w & z & R & E & Final).
all:rewrite Read in R;injection R as <-;rewrite Tail in E;injection E as <-.
all:change(FLOOKUP(globals start)builder_key=Some x)in Read;rewrite B in Read;injection Read as <-.
all:rewrite Final;change(P(state_frame last)).
all:lazymatch type of Tail with evaluate(?q,?en)=_=>
lazymatch type of Miss with pending_builder_index ?mode _ _ _ _=>
assert(Prefix:pending_builder_index mode start buf P q);
[|exact(Prefix en last rv Visit (bind_same _ _ _) Live Tail)]end end.
all:repeat first[solve[eapply builder_index_prefix_lookup;[exact M|exact Miss]]|
eapply builder_index_prefix_key;[exact Key|unfold index_key_piece;auto 6|reflexivity|]].
Qed.

Theorem account_index_from_miss {F}(start:state 64 F)(buf:word 64)(P:state 64 F->Prop):
mapped start ->
(forall p s t,index_key_piece p ->reached(builder_index_body false)start p s ->has_word s(strlit "kb")buf ->
evaluate(p,s)=(None,t) ->P(state_frame s) ->locals t=locals s /\P(state_frame t)) ->
pending_builder_index false start buf P (builder_read_bind false) ->
forall t rv,FLOOKUP(globals start)builder_key=Some(ValWord buf) ->
P(state_frame start) ->evaluate(builder_index_body false,start)=(Some(panSem.Return rv),t) ->P(state_frame t).
Proof. exact(builder_index_from_miss false start buf P). Qed.
End Qz153e.

Module Qz153f.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import Qzd62.
Import Qz1435 Qzd65 Qz9fd Qzc2d Qz9f7 Qz67b Qz183 Qz162 Qz46 Qzd64 Qzd63 Qz889 Qzc30 Qz6b3 Qzd66 Qz6b0 Qz6b5 Qzd76 Qzd6a Qzdb Qz17 Qz1d Qz7e Qz19d Qz1a3 Qz50 Qz2ff Qz1 Qz4b Qz3 Qz5 Qz2f5 Qz942 Qz992.
Import Qz149f.
Import Qz1440.
Open Scope N_scope.
Local Abbreviation union_body := (function_body guestFn_htab_union_into).
Import alignment.
Import Qzde7 Qzd60.
Import Qz1436 Qz13e2 ProtectedGlobal Qz70 Qz1499 Qz143f Qz39b.
Lemma builder_index_key_piece_for_rows {F}(s t:state 64 F)p buf bs pl rows n bo arr tx log builder cell pins:
index_key_piece p ->mapped s ->has_word s(strlit "kb")buf ->
w2n bs+80<=w2n buf ->builder_buffer_binding builder buf ->w2n buf+64<=w2n tx ->w2n cell+8<=w2n bs ->
pinned_transaction_rows pins ->active_block_transaction_tables s bs pl rows n bo arr tx log builder ->
pinned_sources s tx pins ->evaluate(p,s)=(None,t) ->
locals t=locals s /\active_block_transaction_tables t bs pl rows n bo arr tx log builder /\
(forall a,pinned_word tx cell pins a ->memory t a=memory s a).
Proof.
intros Piece M K Low Lo Hi Prior Off G Pins Run.
pose proof G as(hp & xs & ys & H & A & Max & BL & TL & _).
destruct(builder_key_piece_frame s t buf p Piece (proj1 M) K ltac:(pose proof(w2n_lt tx);lia) Run)as(Loc & Around).
assert(Same:forall k,FLOOKUP(globals t)k=FLOOKUP(globals s)k).
{ intro k;refine(ProtectedGlobal.globals_check_sound k _ (routine_keeps_global_sound k 5) p _ s t _ (proj1 M) Run).
destruct Piece as[->|[->| ->]];reflexivity. }
destruct(active_key_region bs pl rows n log bo arr builder tx buf Lo Hi)as(base0 & size0 & Cover & Bl & Bh).
assert(Region:plus_tx_record(withdrawal_block_regions bs pl rows n log bo arr builder tx)tx base0 size0)by(left;exact Cover).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
split;[exact Loc|split].
- refine(active_sparse_frame s t bs pl rows n bo arr tx log builder hp hp G H _ A ltac:(lia) (Same _) (Same _) Dom Byte _).
+ unfold heap_ptr_at;rewrite Same;exact H.
+ intros old fresh B T Gr a [Bound|[Bound|(r & base & len & R & Seg & Cell)]];apply Around.
* unfold contained_word in Bound;lia.
* unfold contained_word in Bound;lia.
* destruct(proj1 Gr r R)as(_ & Apart);pose proof(Apart _ _ _ _ Region Seg)as Away.
unfold segment_apart in Away;unfold contained_word in Cell;lia.
- assert(Scratch:exists b len,plus_tx_record(withdrawal_block_regions bs pl rows n log bo arr builder tx)tx b len /\w2n b<=w2n buf /\w2n buf+64<=w2n b+len)
by(exists base0,size0;split;[exact Region|lia]).
intros a Owned;apply Around;exact(proj2(pinned_scratch_geometry_for_rows s bs pl rows n bo arr tx log builder buf hp cell pins G H Scratch Hi ltac:(lia)
Off (fun off tab I=>proj2(proj1(Pins off tab I))) a Owned)).
Qed.
End Qz153f.

Module Qz1540.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import Qz1435 Qzd65 Qz9fd Qzc2d Qz9f7 Qz67b Qz183 Qz162 Qz46 Qzd64 Qzd63 Qz889 Qzc30 Qz6b3 Qzd66 Qz6b0 Qz6b5 Qzd76 Qzd6a Qzdb Qz17 Qz1d Qz7e Qz19d Qz1a3 Qz50 Qz2ff Qz1 Qz4b Qz3 Qz5 Qz2f5 Qz942 Qz992.
Import Qz149f.
Open Scope N_scope.
Local Abbreviation union_body := (function_body guestFn_htab_union_into).
Import Qz66d Qzd75 Qzd82 Qz993 Qzd74.
Local Abbreviation setter:=(function_body guestFn_htab_set).
Import Qz14eb Qzdfa Qz994 Qz143f.
Import SourceSemantics.
Import Qz14f8 Qze63 Qz1440 Qz14fa Qzcfa Qz9b7 Qzd0d Qzd19 Qz60f Qz436 Qz9e3 Qz22 Qz9ff.
Local Abbreviation index_body:=(function_body guestFn_idx_start_account).
Import Qz437 Qz14a0 Qz14fb Qz14fc Qz13e5 Qz13e6 Qz1458 Qz9b7.
Import Qz153e Qz153f Qz14a5 Qz14a4 Qz14a1 Qz9fd Qzd62.
Import alignment.
Import Parameters.
Definition index_item_inputs {F}(en:state 64 F)bs pl rows n bo arr tx log builder:=
(forall u,reached index_body en(builder_read_bind false)u ->exists item finish aw i addr value,
has_word u(strlit "addr")addr /\prior_transaction_item item u bs pl rows n bo arr tx log builder aw /\
has_word item(strlit "t")aw /\has_word item(strlit "ordinal")i /\
evaluate(function_body guestFn_htab_item,item)=(Some(panSem.Return(panSem.RStruct[ValWord(n2w 1);ValWord addr;value])),finish)).
End Qz1540.

Module Qz1541.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import Qzd62.
Import Qz1435 Qzd65 Qz9fd Qzc2d Qz9f7 Qz67b Qz183 Qz162 Qz46 Qzd64 Qzd63 Qz889 Qzc30 Qz6b3 Qzd66 Qz6b0 Qz6b5 Qzd76 Qzd6a Qzdb Qz17 Qz1d Qz7e Qz19d Qz1a3 Qz50 Qz2ff Qz1 Qz4b Qz3 Qz5 Qz2f5 Qz942 Qz992.
Import Qz149f.
Open Scope N_scope.
Local Abbreviation union_body := (function_body guestFn_htab_union_into).
Import alignment.
Import Qzde7 Qzd60.
Import Qz1436 Qz13e2 ProtectedGlobal Qz70 Qz1499 Qz143f Qz39b.
Import Qz151b Qz14e4 Qz14ef Qz14f2 Qz14be Qz14d5 Qz1430 Qzdf9.
Import Qz14f0.
Lemma catalog_builder_key_piece {F}(s t:state 64 F)p hp directory segments records zones buf bs pl rows n bo arr tx log:
let builder:=BuilderKeyBuffer buf in
index_key_piece p ->mapped s ->has_word s(strlit "kb")buf ->
w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->w2n tx+72<=w2n hp ->
catalog_directory s hp directory segments records zones ->
catalog_table_snapshot s hp bs pl rows n bo arr tx log builder segments records zones ->
covers_list_region segments buf 64 ->outside_catalog records zones buf 64 ->
evaluate(p,s)=(None,t) ->
catalog_directory t hp directory segments records zones /\
catalog_table_snapshot t hp bs pl rows n bo arr tx log builder segments records zones /\retains_account_write s t bs pl rows n bo arr tx log builder.
Proof.
intros builder Piece M Key Low High TxFit Dir Snap Covered (RecordsAway & ListsAway) Run.
destruct(builder_key_piece_frame s t buf p Piece (proj1 M) Key ltac:(pose proof(w2n_lt hp);lia) Run)as(Loc & Around).
assert(Same:forall k,FLOOKUP(globals t)k=FLOOKUP(globals s)k).
{ intro k;refine(ProtectedGlobal.globals_check_sound k _ (routine_keeps_global_sound k 5) p _ s t _ (proj1 M) Run).
destruct Piece as[->|[->| ->]];reflexivity. }
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
assert(Ptr:heap_ptr_at t hp)by(unfold heap_ptr_at;rewrite Same;exact(proj1 Dir)).
destruct(catalog_external_write s t hp hp directory segments segments records zones (fun b len=>b=buf /\len=64)
Dir M Dom Byte Ptr (N.le_refl _) (or_introl eq_refl) (Same _) ltac:(intros a Bound Out;apply Around;exact(Out buf 64(conj eq_refl eq_refl)))
ltac:(intros b len (-> & ->);exact Covered) ltac:(intros ad b len R (-> & ->);exact(RecordsAway ad R))
ltac:(intros ad k b len z cap A Z (-> & ->);exact(ListsAway ad k b len A Z)))as(Final & Grow).
split;[exact Final|].
refine(catalog_snapshot_after_growth s t hp hp bs pl rows n bo arr tx log builder segments records zones segments records zones Snap Grow (N.le_refl _)
ltac:(pose proof(w2n_lt hp);lia) ltac:(pose proof(w2n_lt hp);lia) Dom Byte _ _ _).
- split;[exact Dom|intros a Bound;unfold contained_word in Bound;apply Around;lia].
- split;[exact Dom|intros a Bound;unfold contained_word in Bound;apply Around;lia].
- intros old fresh B Y Gr r b len a In Seg Bound.
assert(Reservation:plus_tx_record(withdrawal_block_regions bs pl rows n log bo arr builder tx)tx buf 64).
{ left;unfold withdrawal_block_regions,builder;cbn[builder_base builder_end].
right;right;right;right;left;split;[reflexivity|rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia]. }
pose proof(proj2(proj1 Gr r In)buf 64 b len Reservation Seg)as Away.
unfold segment_apart in Away;unfold contained_word in Bound;apply Around;lia.
Qed.
End Qz1541.

Module Qz1542.
Import Qzd62.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import Qz1435 Qzd65 Qz9fd Qzc2d Qz9f7 Qz67b Qz183 Qz162 Qz46 Qzd64 Qzd63 Qz889 Qzc30 Qz6b3 Qzd66 Qz6b0 Qz6b5 Qzd76 Qzd6a Qzdb Qz17 Qz1d Qz7e Qz19d Qz1a3 Qz50 Qz2ff Qz1 Qz4b Qz3 Qz5 Qz2f5 Qz942 Qz992.
Open Scope N_scope.
Local Abbreviation union_body := (function_body guestFn_htab_union_into).
Import Qz66d Qzd75 Qzd82 Qz993 Qzd74.
Local Abbreviation setter:=(function_body guestFn_htab_set).
Import Qz14eb Qzdfa Qz994 Qz143f.
Import Qz150f Qz14a5 Qz1444.
Import Qz1515 Qz14f2 Qz14be Qz14d5 Qz14e3 Qz151c Qz151e Qz151f.
Import Qz14f0.
Theorem catalog_block_read_mark {F}(s t:state 64 F)hp directory segments records zones bs pl rows n bo arr tx log builder addr ret keybuf:
mapped s ->active_block_transaction_tables s bs pl rows n bo arr tx log builder ->
catalog_directory s hp directory segments records zones ->
separated_builder_index s bs pl rows n bo arr tx log builder keybuf segments records zones ->
catalog_table_snapshot s hp bs pl rows n bo arr tx log builder segments records zones ->has_word s(strlit "addr")addr ->w2n addr+20<=dimword 64 ->
transaction_key_words s bs pl rows n bo arr tx log builder addr 20 ->
evaluate(function_body guestFn_record_pre_state_read,s)=(Some(panSem.Return ret),t) ->
exists top more,w2n hp<=w2n top /\directory_growth hp segments records zones more records zones /\
catalog_directory t top directory more records zones /\catalog_table_snapshot t top bs pl rows n bo arr tx log builder more records zones /\
separated_builder_index t bs pl rows n bo arr tx log builder keybuf more records zones /\retains_account_write s t bs pl rows n bo arr tx log builder.
Proof.
intros M G Dir Index Snapshot Addr Fit Query Run.
pose proof G as(front & old & fresh & H & Al & End & BsFit & TxFit & Bs & Ts & Block & Tx & Unique & Gr & Bounds).
unfold heap_ptr_at in H;rewrite (proj1 Dir) in H;injection H as <-.
set(row:=account_index_table).
assert(Member:List.In row(block_rows++[account_index_table]))by(apply in_or_app;right;left;reflexivity).
destruct(row_binding_member s bs _ old row Block Member)as(pre & item & post & Cut & (Slot & _)).
destruct(returning_block_mark s t bs (table_address item) ret (proj1 M) Bs Slot Run)as(en & fin & rv & key & Entry & Exit & Input & T & K & V & Body).
unfold has_word in Input,Addr;rewrite Addr in Input;injection Input as <-.
assert(Ge:active_block_transaction_tables en bs pl rows n bo arr tx log builder)
by(change(active_block_transaction_tables(state_frame en)bs pl rows n bo arr tx log builder);rewrite Entry;exact G).
assert(Se:gas_cell en bs(record_offset row)=Word(table_address item))
by(change(gas_cell(state_frame en)bs(record_offset row)=Word(table_address item));rewrite Entry;exact(proj2 Slot)).
assert(Me:mapped en)by(change(mapped(state_frame en));rewrite Entry;exact M).
assert(Q:transaction_key_words en bs pl rows n bo arr tx log builder addr 20)
by(change(transaction_key_words(state_frame en)bs pl rows n bo arr tx log builder addr 20);rewrite Entry;exact Query).
assert(De:catalog_directory en hp directory segments records zones)
by(exact(catalog_directory_same_frame s en hp directory segments records zones Entry Dir)).
assert(Snap:catalog_table_snapshot en hp bs pl rows n bo arr tx log builder segments records zones)
by(change(catalog_table_snapshot(state_frame en)hp bs pl rows n bo arr tx log builder segments records zones);rewrite Entry;exact Snapshot).
destruct(Snap)as(os & fs & B & Y & Group & Sep).
assert(Cover:forall h xs ys,List.Forall2(represents_block_row en bs)(block_rows++[account_index_table])xs ->
List.Forall2(represents_block_row en tx)tx_rows ys ->instance_group en h(plus_tx_record(withdrawal_block_regions bs pl rows n log bo arr builder tx)tx)(xs++ys) ->
forall x,query_words addr (record_key_size row)x ->exists b len,
(plus_tx_record(withdrawal_block_regions bs pl rows n log bo arr builder tx)tx b len \/exists q,List.In q(xs++ys) /\table_address q<>table_address item /\instance_segments q b len) /\contained_word b len x).
{ intros h xs ys B' T' Gr' x Key.
destruct(Q h xs ys B' T' Gr' x Key)as(q & b & len & InQ & Seg & Cell).
assert(Gr0:instance_group en hp (plus_tx_record(withdrawal_block_regions bs pl rows n log bo arr builder tx)tx)(old++fresh))
by(change(instance_group(state_frame en)hp (plus_tx_record(withdrawal_block_regions bs pl rows n log bo arr builder tx)tx) (old++fresh));rewrite Entry;exact Gr).
assert(B0:List.Forall2(represents_block_row en bs)(block_rows++[account_index_table])old)
by(change(List.Forall2(represents_block_row(state_frame en)bs)(block_rows++[account_index_table]) old);rewrite Entry;exact Block).
assert(T0:List.Forall2(represents_block_row en tx)tx_rows fresh)
by(change(List.Forall2(represents_block_row(state_frame en)tx)tx_rows fresh);rewrite Entry;exact Tx).
destruct(record_groups_agree en hp h bs tx _ _ old fresh xs ys _ _ B0 T0 Gr0 B' T' Gr')as(<- & <-).
exists b,len;split;[right;exists q;split;[apply in_or_app;right;exact InQ|split;[|exact Seg]]|exact Cell].
intros Eq;rewrite Cut,<-app_assoc,map_app in Unique;cbn[map]in Unique.
apply(List.NoDup_remove_2 (map table_address pre)(map table_address(post++fresh))(table_address item) Unique).
apply in_or_app;right;rewrite <-Eq;apply in_map;apply in_or_app;right;exact InQ.
}
destruct(catalog_record_set_snapshot en fin hp directory segments records zones bs pl rows n bo arr tx log builder true row (table_address item) addr (n2w 1) rv De Ge Member Se Me T K V Fit Cover
ltac:(intros xs ys B' Y' Gr';destruct(record_groups_agree en hp hp bs tx _ _ os fs xs ys _ _ B Y Group B' Y' Gr')as(<- & <-);exact Sep) Body)
as(top & more & Grow & Progress & Final & Tables & Retains).
exists top,more;split;[exact Grow|split;[exact Progress|split;[exact(catalog_directory_same_frame fin t top directory more records zones Exit Final)|split]]].
- change(catalog_table_snapshot(state_frame t)top bs pl rows n bo arr tx log builder more records zones);rewrite Exit;exact Tables.
- split.
2:{ intros r Present;change(account_write_member(state_frame t)bs pl rows n bo arr tx log builder r);rewrite Exit.
apply Retains.
- change(account_write_member(state_frame en)bs pl rows n bo arr tx log builder r);rewrite Entry;exact Present.
- assert(InR:List.In r fresh)by(exact(account_write_member_in_group s hp bs pl rows n bo arr tx log builder old fresh r Present Block Tx Gr)).
intro E;rewrite Cut,<-app_assoc,map_app in Unique;cbn[map]in Unique.
apply(List.NoDup_remove_2 (map table_address pre)(map table_address(post++fresh))(table_address item) Unique).
apply in_or_app;right;rewrite <-E;apply in_map;apply in_or_app;right;exact InR. }
refine(separated_builder_index_same_frame fin t bs pl rows n bo arr tx log builder keybuf more records zones Exit _).
refine(catalog_index_peer_set en fin bs pl rows n bo arr tx log builder true row (table_address item) addr (n2w 1) rv keybuf segments more records zones
Ge Member Se Me T K V Fit Cover _ (proj1 Progress) Body).
exact(separated_builder_index_same_frame s en bs pl rows n bo arr tx log builder keybuf segments records zones Entry Index).
Qed.
End Qz1542.

Module Qz1543.
Import Qz9ff.
Import Qza15.
Import Qz60f Qzb33 Qz46 Qzb34 Qzb1e.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz7e Qz19d Qz191 Qz5f9 Qz2f5 Qz5da Qz5fa Qz5f8 Qz634 Qz630 Qz5f5 Qz3a5 Qz4b8 Qz1 Qz40a Qz5d9 Qz5db ProtectedGlobal Qz6b7 Qz5f6 Qz2f4.
Open Scope N_scope.

Import Parameters.
Import Qz99a Qz99b Qz99c Qz46c Qz5f2 Qz9b3 Qz8c Qz1a2 Qz7 Qz51 Qz7f Qz17.
Import Qz1a3 Qz516 Qz46b Qz9b4 Qz9bf Qz9c8 Qz4da Qz4d9 Qz4bf Qz4be Qz1d Qz19b Qz162 Qz4b Qz31f Qz316.
Import SourceSemantics.
Import Qz2ff Qz22 Qz43a Qz9cc Qz6b5 Qz6af Qz6b1 Qz6b0 Qz183 Qz655 Qz46 Qz431 Qz1d Qz973.
Import Qz9b5 Qz9c3 Qz681.
Local Opaque guestAst guest_table.
Import Qz9c4.
Import lemmas.
Import Qz437 Qzdb Qz1 Qz63 Qz7f Qz46 Qz9e6 Qz9e5.
Import Qz9ed Qz9e4 Qz46b Qz99b Qz9e2 Qz46c Qz792 Qza00 Qz384 Qz9a8 Qz431 Qz2ff Qz1a2 Qz194 Qz51.
Import Qza09 Qza0a Qza0b Qza02.
Import Qzb18 Qzb19.
Import Qzb35 Qzb1a.
Import Qzb36 Qzb37 Qzb51 Qzb93 Qzbd0 Qzb52 Qzb90 Qzb8f Qz7fa Qza14 Qz436.
Import Qzbd1 Qzbd4.
Import Qz31c Qzc6d Qzc76 Qzc77.
Import Qzc78 Qzca2 Qzca3 Qzc98 Qz2a0.
Import Qzca4 Qzcaa Qzca8 Qzcab Qz5ea Qz8c.
Import Qzcce Qzccf Qzc9a Qzc86 Qzc83 Qz248 Qz2c8 Qz511 Qz516 Qzc6c Qz5f Qz2f5.
Import Qzcd0 Qz1c7 Qza01.
Import Qzcd3 Qzcd2 Qz29d Qzcd6 Qzcdb.
Import Qzcdc Qzd24 Qzd25 Qzd26 Qzd27 Qzd28.
Import Qzd4a Qzd48 Qzd46 Qzd4b.
Import Qzd5c Qzd5d Qzce4 Qzce6 Qzce5 Qz50.
Import Qz9ec Qzc2f.
Import Qzd5e Qzc30 Qz9fd Qzced Qzcda Qzd5f Qzd54 Qzd57.
Import Qzc2d Qz889 Qzd60 Qz5c4.
Import Qz9f7 Qz66e Qz9fc Qz66d Qz67b.
Import alignment.
Import Qzd64 Qzd63 Qzd65 Qz993.
Import Qzd66 Qzd6a Qzd75 Qz6b3.
Import Qzd82.
Import Qzde6 Qz43d Qz31f Qz31a Qz319 Qz1ad Qzc77 Qzd0d Qzd19 Qz9e3 Qz9b7 Qzd18.
Import alignment.
Import Qzde7.
Import Qz151b Qz14f2 Qz14be Qz14d5 Qz14e8 Qz14e7 Qzd62.
Example witness_accounts_key:
forallb(Qz2f5.entry_ok(strlit "bal_accounts")ws_member)(functions guestAst)=true /\
keeps_key(strlit "bal_accounts")ws_member after_block_read=true.
Proof. vm_compute;split;reflexivity. Qed.

Import Qz14f0.
Theorem catalog_account_witness input ctxt s0 k en last lower hp directory segments records zones bs pl rows n bo arr tx log builder nib rv:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1d.entry_call start after_block_read en ->FLOOKUP(globals en)nibble_key=Some(ValWord nib) ->w2n nib+64<=w2n bs ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
active_block_transaction_tables en bs pl rows n bo arr tx log builder ->w2n sponge_frontier<=w2n bs ->
catalog_directory en hp directory segments records zones ->
catalog_table_snapshot en hp bs pl rows n bo arr tx log builder segments records zones ->
(forall b len,directory_read_piece en hp directory segments records zones b len ->w2n nib+64<=w2n b /\w2n sponge_frontier<=w2n b) ->
evaluate(after_block_read,en)=(Some(panSem.Return rv),last) ->lower<=clock last ->
exists top,w2n hp<=w2n top /\catalog_directory last top directory segments records zones /\
catalog_table_snapshot last top bs pl rows n bo arr tx log builder segments records zones /\retains_account_write en last bs pl rows n bo arr tx log builder.
Proof.
intros D start At Nib Nlo U P G Floor Dir Snap Geo Run Time.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M At)as Me;pose proof(proj1 Me)as C.
pose proof G as(h & old & fresh & Hp & Al & Hi & BsFit & TxFit & Bs & Ts & Block & Tx & Unique & Gr & Bounds).
unfold heap_ptr_at in Hp;rewrite (proj1 Dir) in Hp;injection Hp as <-.
assert(Keep:forall a,w2n nib+64<=w2n a ->w2n sponge_frontier<=w2n a ->w2n a+8<=w2n hp ->memory last a=memory en a).
{ intros a A B Top;apply(witness_word_kept en last a rv C);[|exact Run].
exact(initialized_witness_word input ctxt s0 k en last hp nib a lower rv D At (proj1 Dir) Hi Top Nib A B U P Run Time). }
destruct(returning_marked_heap_floor after_block_read en last(w2n hp)rv C eq_refl eq_refl eq_refl(ex_intro _ hp(conj(proj1 Dir)(conj(N.le_refl _)Hi)))Run)as(top & Ptr & Grow).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
exists top;split;[lia|split].
- refine(catalog_directory_piece_frame en last hp top directory segments segments records zones Dir Me Dom Byte Ptr (proj1 Grow) (or_introl eq_refl)
(run_keeps_key _ _ (proj1 witness_accounts_key)(after_block_read,en) C (proj2 witness_accounts_key) _ _ Run) _).
intros b len Piece a Cell;destruct(Geo b len Piece)as(NibFit & Old).
pose proof(directory_piece_bounds en hp directory segments records zones Dir b len Piece)as(_ & _ & End).
unfold contained_word in Cell;apply Keep;lia.
- refine(catalog_snapshot_after_growth en last hp top bs pl rows n bo arr tx log builder segments records zones segments records zones
Snap (directory_growth_refl _ _ _ _) (proj1 Grow) ltac:(pose proof(w2n_lt hp);lia) ltac:(pose proof(w2n_lt hp);lia) Dom Byte _ _ _).
+ split;[exact Dom|intros a Cell;unfold contained_word in Cell;apply Keep;lia].
+ split;[exact Dom|intros a Cell;unfold contained_word in Cell;apply Keep;lia].
+ intros xs ys X Y All r b len a In Seg Cell;destruct(proj1 All r In)as(Ready & Apart).
destruct(instance_span en hp r b len Ready Seg)as(Lo & End).
assert(Prefix:segment_apart(n2w 88)(w2n bs+80-88)b len).
{ apply Apart;[left;unfold withdrawal_block_regions;right;right;right;right;right;auto|exact Seg]. }
unfold segment_apart in Prefix;change(w2n(n2w 88:word 64))with 88 in Prefix.
unfold contained_word in Cell;destruct Prefix;apply Keep;try lia.
all:destruct Ready as(Base & _);unfold sourceBase in Base;lia.
Qed.
End Qz1543.

Module Qz1544.
Import Qz9ff.
Import Qza15.
Import Qz60f Qzb33 Qz46 Qzb34 Qzb1e.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz7e Qz19d Qz191 Qz5f9 Qz2f5 Qz5da Qz5fa Qz5f8 Qz634 Qz630 Qz5f5 Qz3a5 Qz4b8 Qz1 Qz40a Qz5d9 Qz5db ProtectedGlobal Qz6b7 Qz5f6 Qz2f4.
Open Scope N_scope.

Import Parameters.
Import Qz99a Qz99b Qz99c Qz46c Qz5f2 Qz9b3 Qz8c Qz1a2 Qz7 Qz51 Qz7f Qz17.
Import Qz1a3 Qz516 Qz46b Qz9b4 Qz9bf Qz9c8 Qz4da Qz4d9 Qz4bf Qz4be Qz1d Qz19b Qz162 Qz4b Qz31f Qz316.
Import SourceSemantics.
Import Qz2ff Qz22 Qz43a Qz9cc Qz6b5 Qz6af Qz6b1 Qz6b0 Qz183 Qz655 Qz46 Qz431 Qz1d Qz973.
Import Qz9b5 Qz9c3 Qz681.
Local Opaque guestAst guest_table.
Import Qz9c4.
Import lemmas.
Import Qz437 Qzdb Qz1 Qz63 Qz7f Qz46 Qz9e6 Qz9e5.
Import Qz9ed Qz9e4 Qz46b Qz99b Qz9e2 Qz46c Qz792 Qza00 Qz384 Qz9a8 Qz431 Qz2ff Qz1a2 Qz194 Qz51.
Import Qza09 Qza0a Qza0b Qza02.
Import Qzb18 Qzb19.
Import Qzb35 Qzb1a.
Import Qzb36 Qzb37 Qzb51 Qzb93 Qzbd0 Qzb52 Qzb90 Qzb8f Qz7fa Qza14 Qz436.
Import Qzbd1 Qzbd4.
Import Qz31c Qzc6d Qzc76 Qzc77.
Import Qzc78 Qzca2 Qzca3 Qzc98 Qz2a0.
Import Qzca4 Qzcaa Qzca8 Qzcab Qz5ea Qz8c.
Import Qzcce Qzccf Qzc9a Qzc86 Qzc83 Qz248 Qz2c8 Qz511 Qz516 Qzc6c Qz5f Qz2f5.
Import Qzcd0 Qz1c7 Qza01.
Import Qzcd3 Qzcd2 Qz29d Qzcd6 Qzcdb.
Import Qzcdc Qzd24 Qzd25 Qzd26 Qzd27 Qzd28.
Import Qzd4a Qzd48 Qzd46 Qzd4b.
Import Qzd5c Qzd5d Qzce4 Qzce6 Qzce5 Qz50.
Import Qz9ec Qzc2f.
Import Qzd5e Qzc30 Qz9fd Qzced Qzcda Qzd5f Qzd54 Qzd57.
Import Qzc2d Qz889 Qzd60 Qz5c4.
Import Qz9f7 Qz66e Qz9fc Qz66d Qz67b.
Import alignment.
Import Qzd64 Qzd63 Qzd65 Qz993.
Import Qzd66 Qzd6a Qzd75 Qz6b3.
Import Qzd82.
Import Qzde6 Qz43d Qz31f Qz31a Qz319 Qz1ad Qzc77 Qzd0d Qzd19 Qz9e3 Qz9b7 Qzd18.
Import alignment.
Import Qzde7.
Import Qz150c Qz14a5 Qz13e7.
Example witness_preserves_index:forallb(Qz2f5.entry_ok (builder_index_name false) ws_member)(functions guestAst)=true /\keeps_key (builder_index_name false) ws_member after_block_read=true.
Proof. vm_compute;split;reflexivity. Qed.
Theorem withdrawal_index_witness_return input ctxt s0 k en last lower bs pl rows n bo arr tx log builder nib rv buf:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1d.entry_call start after_block_read en ->FLOOKUP(globals en)nibble_key=Some(ValWord nib) ->w2n nib+64<=w2n bs ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
active_block_transaction_tables en bs pl rows n bo arr tx log builder ->active_builder_index en bs pl rows n bo arr tx log builder buf ->w2n sponge_frontier<=w2n bs ->
evaluate(after_block_read,en)=(Some(panSem.Return rv),last) ->lower<=clock last ->
active_builder_index last bs pl rows n bo arr tx log builder buf.
Proof.
intros D start At Nib Nlo U P G Index Floor Run Time.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(declaration_base _ _ _ D)as Base;pose proof(path_code _ _ (proj1 M) _ _ At)as C.
pose proof G as(hp & old & fresh & Hp & Al & Hi & BsFit & TxFit & Bs & Ts & Block & Tx & Unique & Gr & Bounds).

assert(Old:forall x,w2n bs<=w2n x ->w2n x+8<=w2n hp ->memory last x=memory en x).
{ intros x L H;apply(witness_word_kept en last x rv C);[|exact Run].
apply(initialized_witness_word input ctxt s0 k en last hp nib x lower rv D At Hp Hi H Nib);try assumption;lia. }
destruct(returning_marked_heap_floor after_block_read en last(w2n hp)rv C eq_refl eq_refl eq_refl(ex_intro _ hp(conj Hp(conj(N.le_refl _)Hi)))Run)as(next & H & Span).
assert(Range:heap_in_range en).
{ exists hp;split;[exact Hp|unfold valid_heap_mark;change(w2n hp<=scratchStart)in Hi;assert(sourceBase<=w2n sponge_frontier)by(vm_compute;discriminate);split;[lia|exact(conj Hi Al)]]. }
destruct(heap_run_post Qz1d.entry_call start 0 (proj1 M) Base(source_release_marks start M Base)(after_block_read,en)At eq_refl _ _ Run Logic.I (N.le_0_l _)Range)as(other & Ptr & _ & _ & Align).
unfold heap_ptr_at in H;rewrite H in Ptr;injection Ptr as <-.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
assert(Gl:withdrawal_global_frame en last).
{ intros g In;pose proof witness_withdrawal_globals as All;rewrite forallb_forall in All;specialize(All g In);apply andb_true_iff in All as(OK & Check);exact(run_keeps_key _ _ OK (_,en) C Check _ _ Run). }
apply(index_older_frame en last bs pl rows n bo arr tx log builder hp next buf G Hp H Align Span);try assumption.
- apply Gl;unfold withdrawal_globals;cbn[List.map List.In];tauto.
- apply Gl;unfold withdrawal_globals;cbn[List.map List.In];tauto.
- exact(run_keeps_key _ _ (proj1 witness_preserves_index)(after_block_read,en) C (proj2 witness_preserves_index) _ _ Run).
Qed.
End Qz1544.

Module Qz1545.
Import Qzd62.
Import Qz9ff.
Import Qza15.
Import Qz60f Qzb33 Qz46 Qzb34 Qzb1e.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz7e Qz19d Qz191 Qz5f9 Qz2f5 Qz5da Qz5fa Qz5f8 Qz634 Qz630 Qz5f5 Qz3a5 Qz4b8 Qz1 Qz40a Qz5d9 Qz5db ProtectedGlobal Qz6b7 Qz5f6 Qz2f4.
Open Scope N_scope.

Import Parameters.
Import Qz99a Qz99b Qz99c Qz46c Qz5f2 Qz9b3 Qz8c Qz1a2 Qz7 Qz51 Qz7f Qz17.
Import Qz1a3 Qz516 Qz46b Qz9b4 Qz9bf Qz9c8 Qz4da Qz4d9 Qz4bf Qz4be Qz1d Qz19b Qz162 Qz4b Qz31f Qz316.
Import SourceSemantics.
Import Qz2ff Qz22 Qz43a Qz9cc Qz6b5 Qz6af Qz6b1 Qz6b0 Qz183 Qz655 Qz46 Qz431 Qz1d Qz973.
Import Qz9b5 Qz9c3 Qz681.
Local Opaque guestAst guest_table.
Import Qz9c4.
Import lemmas.
Import Qz437 Qzdb Qz1 Qz63 Qz7f Qz46 Qz9e6 Qz9e5.
Import Qz9ed Qz9e4 Qz46b Qz99b Qz9e2 Qz46c Qz792 Qza00 Qz384 Qz9a8 Qz431 Qz2ff Qz1a2 Qz194 Qz51.
Import Qza09 Qza0a Qza0b Qza02.
Import Qzb18 Qzb19.
Import Qzb35 Qzb1a.
Import Qzb36 Qzb37 Qzb51 Qzb93 Qzbd0 Qzb52 Qzb90 Qzb8f Qz7fa Qza14 Qz436.
Import Qzbd1 Qzbd4.
Import Qz31c Qzc6d Qzc76 Qzc77.
Import Qzc78 Qzca2 Qzca3 Qzc98 Qz2a0.
Import Qzca4 Qzcaa Qzca8 Qzcab Qz5ea Qz8c.
Import Qzcce Qzccf Qzc9a Qzc86 Qzc83 Qz248 Qz2c8 Qz511 Qz516 Qzc6c Qz5f Qz2f5.
Import Qzcd0 Qz1c7 Qza01.
Import Qzcd3 Qzcd2 Qz29d Qzcd6 Qzcdb.
Import Qzcdc Qzd24 Qzd25 Qzd26 Qzd27 Qzd28.
Import Qzd4a Qzd48 Qzd46 Qzd4b.
Import Qzd5c Qzd5d Qzce4 Qzce6 Qzce5 Qz50.
Import Qz9ec Qzc2f.
Import Qzd5e Qzc30 Qz9fd Qzced Qzcda Qzd5f Qzd54 Qzd57.
Import Qzc2d Qz889 Qzd60 Qz5c4.
Import Qz9f7 Qz66e Qz9fc Qz66d Qz67b.
Import alignment.
Import Qzd64 Qzd63 Qzd65 Qz993.
Import Qzd66 Qzd6a Qzd75 Qz6b3.
Import Qzd82.
Import Qzde6 Qz43d Qz31f Qz31a Qz319 Qz1ad Qzc77 Qzd0d Qzd19 Qz9e3 Qz9b7 Qzd18.
Import alignment.
Import Qz14a5 Qz1444 Qz13e7 Qz1441.
Import Qz151c Qz1544.
Lemma separated_index_older_frame {F}(en last:state 64 F)bs pl rows n bo arr tx log builder hp next buf segments records zones:
active_block_transaction_tables en bs pl rows n bo arr tx log builder ->heap_ptr_at en hp ->
heap_ptr_at last next ->aligned 3 next ->w2n hp<=w2n next<=w2n heap_limit ->
FLOOKUP(globals last)(strlit "bs")=FLOOKUP(globals en)(strlit "bs") ->
FLOOKUP(globals last)(strlit "ts")=FLOOKUP(globals en)(strlit "ts") ->
memaddrs last=memaddrs en ->be last=be en ->
(forall x,w2n bs<=w2n x ->w2n x+8<=w2n hp ->memory last x=memory en x) ->
FLOOKUP(globals last)(builder_index_name false)=FLOOKUP(globals en)(builder_index_name false) ->
separated_builder_index en bs pl rows n bo arr tx log builder buf segments records zones ->
separated_builder_index last bs pl rows n bo arr tx log builder buf segments records zones.
Proof.
intros (h & old & fresh & Ptr & Al & Hi & BsFit & TxFit & Bs & Ts & Block & Tx & Unique & Gr & Bounds) Hp H Align Span G T Dom Byte Old Name Index.
unfold heap_ptr_at in Ptr;rewrite Hp in Ptr;injection Ptr as <-.
set(owns:=plus_tx_record(withdrawal_block_regions bs pl rows n log bo arr builder tx)tx).
assert(Bo:List.Forall2(represents_block_row last bs)(block_rows++[account_index_table])old).
{ apply(transfer_table_bindings en last bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x [L E];apply Old;lia]|exact Block].
intros r InR;apply in_app_or in InR as[I|[<-|[]]];[exact(planned_offsets _ _ block_rows_checked _ I)|reflexivity]. }
assert(Tf:List.Forall2(represents_block_row last tx)tx_rows fresh).
{ apply(transfer_table_bindings en last tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x [L E];apply Old;lia]|exact Tx].
intros r InR;unfold tx_rows in InR;cbn[List.In]in InR;repeat destruct InR as[<-|InR];try contradiction;reflexivity || (vm_compute;discriminate). }
assert(Full:instance_group last next owns(old++fresh)).
{ apply(group_data_frame en last hp next _ _ Gr (proj1 Span) Dom Byte).
intros r b len a R Sg [L E];destruct(proj1 Gr r R)as(Ready & Apart).
destruct(instance_span en hp r b len Ready Sg)as(Lo & End).
assert(ApartPrefix:segment_apart(n2w 88)(w2n bs+80-88)b len).
{ apply Apart;[left;unfold withdrawal_block_regions;right;right;right;right;right;auto|exact Sg]. }
unfold segment_apart in ApartPrefix;change(w2n(n2w 88:word 64))with 88 in ApartPrefix;destruct ApartPrefix;apply Old;try lia.
destruct Ready as(BaseR & _);unfold sourceBase in BaseR;lia. }
intros h xs ys P B' T' Gr';unfold heap_ptr_at in P;rewrite H in P;injection P as <-.
destruct(record_groups_agree last next next bs tx _ _ old fresh xs ys _ _ Bo Tf Full B' T' Gr')as(<- & <-).
destruct(Index hp old fresh Hp Block Tx Gr)as(r & Global & Width & Order & Ready & Apart & Scratch & Catalog).
exists r;split;[now rewrite Name|split;[exact Width|split;[exact Order|split;[|exact(conj Apart(conj Scratch Catalog))]]]].
pose proof Ready as(L & W & Wide & Content);split;[exact L|split;[exact W|split;[exact Wide|]]].
refine(table_contents_frame en last hp next _ _ _ (table_lanes r) _ Content (proj1 Span) W eq_refl Dom Byte _).
intros b len x Seg [Cell End];pose proof(instance_span en hp r b len Ready Seg).
pose proof(Apart (n2w 88)(w2n bs+80-88)b len (or_introl(conj eq_refl eq_refl)) Seg)as Away.
unfold segment_apart in Away;change(w2n(n2w 88:word 64))with 88 in Away;unfold sourceBase in L;apply Old;lia.
Qed.

Theorem catalog_index_witness_return input ctxt s0 k en last lower bs pl rows n bo arr tx log builder nib rv buf segments records zones:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1d.entry_call start after_block_read en ->FLOOKUP(globals en)nibble_key=Some(ValWord nib) ->w2n nib+64<=w2n bs ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
active_block_transaction_tables en bs pl rows n bo arr tx log builder ->separated_builder_index en bs pl rows n bo arr tx log builder buf segments records zones ->w2n sponge_frontier<=w2n bs ->
evaluate(after_block_read,en)=(Some(panSem.Return rv),last) ->lower<=clock last ->
separated_builder_index last bs pl rows n bo arr tx log builder buf segments records zones.
Proof.
intros D start At Nib Nlo U P G Index Floor Run Time.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(declaration_base _ _ _ D)as Base;pose proof(path_code _ _ (proj1 M) _ _ At)as C.
pose proof G as(hp & old & fresh & Hp & Al & Hi & BsFit & TxFit & Bs & Ts & Block & Tx & Unique & Gr & Bounds).

assert(Old:forall x,w2n bs<=w2n x ->w2n x+8<=w2n hp ->memory last x=memory en x).
{ intros x L H;apply(witness_word_kept en last x rv C);[|exact Run].
apply(initialized_witness_word input ctxt s0 k en last hp nib x lower rv D At Hp Hi H Nib);try assumption;lia. }
destruct(returning_marked_heap_floor after_block_read en last(w2n hp)rv C eq_refl eq_refl eq_refl(ex_intro _ hp(conj Hp(conj(N.le_refl _)Hi)))Run)as(next & H & Span).
assert(Range:heap_in_range en).
{ exists hp;split;[exact Hp|unfold valid_heap_mark;change(w2n hp<=scratchStart)in Hi;assert(sourceBase<=w2n sponge_frontier)by(vm_compute;discriminate);split;[lia|exact(conj Hi Al)]]. }
destruct(heap_run_post Qz1d.entry_call start 0 (proj1 M) Base(source_release_marks start M Base)(after_block_read,en)At eq_refl _ _ Run Logic.I (N.le_0_l _)Range)as(other & Ptr & _ & _ & Align).
unfold heap_ptr_at in H;rewrite H in Ptr;injection Ptr as <-.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
assert(Gl:withdrawal_global_frame en last).
{ intros g In;pose proof witness_withdrawal_globals as All;rewrite forallb_forall in All;specialize(All g In);apply andb_true_iff in All as(OK & Check);exact(run_keeps_key _ _ OK (_,en) C Check _ _ Run). }
apply(separated_index_older_frame en last bs pl rows n bo arr tx log builder hp next buf segments records zones G Hp H Align Span);try assumption.
- apply Gl;unfold withdrawal_globals;cbn[List.map List.In];tauto.
- apply Gl;unfold withdrawal_globals;cbn[List.map List.In];tauto.
- exact(run_keeps_key _ _ (proj1 witness_preserves_index)(after_block_read,en) C (proj2 witness_preserves_index) _ _ Run).
Qed.
End Qz1545.

Module Qz1546.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import Qz1435 Qzd65 Qz9fd Qzc2d Qz9f7 Qz67b Qz183 Qz162 Qz46 Qzd64 Qzd63 Qz889 Qzc30 Qz6b3 Qzd66 Qz6b0 Qz6b5 Qzd76 Qzd6a Qzdb Qz17 Qz1d Qz7e Qz19d Qz1a3 Qz50 Qz2ff Qz1 Qz4b Qz3 Qz5 Qz2f5 Qz942 Qz992.
Import Qz1440.
Open Scope N_scope.
Local Abbreviation union_body := (function_body guestFn_htab_union_into).
Import Qz66d Qzd75 Qzd82 Qz993 Qzd74.
Local Abbreviation setter:=(function_body guestFn_htab_set).
Import Qz14eb Qzdfa Qz994 Qz143f.
Import SourceSemantics.
Import Qz14f8 Qze63 Qz1440 Qz14fa Qzcfa Qz9b7 Qzd0d Qzd19 Qz60f Qz436 Qz9e3 Qz22 Qz9ff.
Local Abbreviation index_body:=(function_body guestFn_idx_start_account).
Import Qz1542 Qz1543 Qz14e9 Qz14e3 Qz14be Qz14f2 Qz14d5 Qz14e7 Qz151c Qz1545 Qz151e.
Import Qz14f0.
Theorem catalog_prior_account_for_rows input ctxt s0 k entry s t bs pl rows n bo arr tx log builder addr nib (cell:word64) pins lower rv hp directory segments records zones floor keybuf:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1d.entry_call start index_body entry ->reached index_body entry block_lookup_tail s ->
FLOOKUP(globals entry)nibble_key=Some(ValWord nib) ->w2n nib+64<=w2n cell ->
w2n sponge_frontier<=w2n cell ->w2n cell+8<=w2n bs ->pinned_transaction_rows pins ->
active_block_transaction_tables s bs pl rows n bo arr tx log builder ->pinned_sources s tx pins ->
catalog_directory s hp directory segments records zones ->
separated_builder_index s bs pl rows n bo arr tx log builder keybuf segments records zones ->
catalog_table_snapshot s hp bs pl rows n bo arr tx log builder segments records zones ->
catalog_address_floor directory records zones floor ->w2n nib+64<=floor ->w2n sponge_frontier<=floor ->
has_word s(strlit "addr")addr ->w2n addr+20<=dimword 64 ->transaction_key_words s bs pl rows n bo arr tx log builder addr 20 ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
evaluate(block_lookup_tail,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->
exists top more,w2n hp<=w2n top /\directory_growth hp segments records zones more records zones /\
catalog_directory t top directory more records zones /\catalog_table_snapshot t top bs pl rows n bo arr tx log builder more records zones /\
separated_builder_index t bs pl rows n bo arr tx log builder keybuf more records zones /\retains_account_write s t bs pl rows n bo arr tx log builder.
Proof.
intros D start Root At Nib Nlo Floor Prior Off G Pin Dir Index Snap HeapFloor DirectoryNib DirectorySponge Addr Fit Query U P Run Cut.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_code _ _ (proj1 M) _ _ Root)as Ce;pose proof(path_code _ _ Ce _ _ At)as Cs.
destruct(block_lookup_frame_reached_read block_lookup_tail s s t addr rv (reached_root _ _) Cs Addr Run)
as[Fr|(en & fin & before & last & val & Visit & Eq & Arg & Mark & Back & _ & Reach & Read & Exit)].
- exists hp,segments;split;[lia|split;[apply directory_growth_refl|]].
split.
+ exact(catalog_directory_same_frame s t hp directory segments records zones Fr Dir).
+ split.
* change(catalog_table_snapshot(state_frame t)hp bs pl rows n bo arr tx log builder segments records zones);rewrite Fr;exact Snap.
* split.
-- exact(separated_builder_index_same_frame s t bs pl rows n bo arr tx log builder keybuf segments records zones Fr Index).
-- exact(account_write_same_frame s t bs pl rows n bo arr tx log builder Fr).
- assert(Low:88<=w2n cell)by(change(w2n sponge_frontier)with 2701132496 in Floor;lia).
pose proof(path_mapped _ _ _ _ M (reached_trans _ _ _ _ _ _ Root(reached_trans _ _ _ _ _ _ At Visit)))as Me.
assert(Ge:active_block_transaction_tables en bs pl rows n bo arr tx log builder)
by(change(active_block_transaction_tables(state_frame en)bs pl rows n bo arr tx log builder);rewrite Eq;exact G).
assert(Q:transaction_key_words en bs pl rows n bo arr tx log builder addr 20)
by(change(transaction_key_words(state_frame en)bs pl rows n bo arr tx log builder addr 20);rewrite Eq;exact Query).
destruct(block_mark_from_peer_for_rows en fin bs pl rows n bo arr tx log builder addr cell pins val Me Ge Low Prior Off
ltac:(change(pinned_sources(state_frame en)tx pins);rewrite Eq;exact Pin) Arg Fit Q Mark)as(New & Keep).
assert(Gb:active_block_transaction_tables before bs pl rows n bo arr tx log builder)
by(change(active_block_transaction_tables(state_frame before)bs pl rows n bo arr tx log builder);rewrite Back;exact New).
destruct(catalog_block_read_mark en fin hp directory segments records zones bs pl rows n bo arr tx log builder addr val keybuf Me Ge
(catalog_directory_same_frame s en hp directory segments records zones Eq Dir)
(separated_builder_index_same_frame s en bs pl rows n bo arr tx log builder keybuf segments records zones Eq Index)
ltac:(change(catalog_table_snapshot(state_frame en)hp bs pl rows n bo arr tx log builder segments records zones);rewrite Eq;exact Snap)
Arg Fit Q Mark)as(mid & more & Grow & Progress & Mid & Snapshot & MidIndex & MarkWrite).
assert(MidDir:catalog_directory before mid directory more records zones)
by(exact(catalog_directory_same_frame fin before mid directory more records zones Back Mid)).
assert(MidSnap:catalog_table_snapshot before mid bs pl rows n bo arr tx log builder more records zones)
by(change(catalog_table_snapshot(state_frame before)mid bs pl rows n bo arr tx log builder more records zones);rewrite Back;exact Snapshot).
pose proof(reached_trans _ _ _ _ _ _ At Reach)as A;pose proof(reached_trans _ _ _ _ _ _ Root A)as Full.
destruct index_witness_checked as(_ & _ & _ & Closed & Key).
assert(Nb:FLOOKUP(globals before)nibble_key=Some(ValWord nib))by(rewrite(proj2(reached_keeps_key _ _ Closed _ _ _ _ Ce Key A));exact Nib).
assert(Time:lower<=clock last)by(pose proof(reached_return_time _ _ _ _ Reach)as T;rewrite Run,Read in T;cbn[snd]in T;lia).
assert(Geo:forall b len,directory_read_piece before mid directory more records zones b len ->w2n nib+64<=w2n b /\w2n sponge_frontier<=w2n b).
{ intros b len Piece.
pose proof(catalog_read_piece_floor before mid directory more records zones floor
(proj2(proj2(proj2(proj2(proj2 MidDir))))) HeapFloor b len Piece);lia. }
destruct(catalog_account_witness input ctxt s0 k before last lower mid directory more records zones bs pl rows n bo arr tx log builder nib rv
D Full Nb ltac:(lia) U P Gb ltac:(lia) MidDir MidSnap Geo Read Time)as(top & End & Final & Tables & WitnessWrite).
exists top,more;split;[lia|split;[exact Progress|split]].
+ exact(catalog_directory_same_frame last t top directory more records zones Exit Final).
+ split.
* change(catalog_table_snapshot(state_frame t)top bs pl rows n bo arr tx log builder more records zones);rewrite Exit;exact Tables.
* split.
-- refine(separated_builder_index_same_frame last t bs pl rows n bo arr tx log builder keybuf more records zones Exit _).
refine(catalog_index_witness_return input ctxt s0 k before last lower bs pl rows n bo arr tx log builder nib rv keybuf more records zones
D Full Nb ltac:(lia) U P Gb _ ltac:(lia) Read Time).
exact(separated_builder_index_same_frame fin before bs pl rows n bo arr tx log builder keybuf more records zones Back MidIndex).
-- intros r Present;apply(account_write_same_frame last t bs pl rows n bo arr tx log builder Exit).
apply WitnessWrite,(account_write_same_frame fin before bs pl rows n bo arr tx log builder Back),MarkWrite.
exact(account_write_same_frame s en bs pl rows n bo arr tx log builder Eq r Present).
Qed.
End Qz1546.

Module Qz1547.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import Qz1435 Qzd65 Qz9fd Qzc2d Qz9f7 Qz67b Qz183 Qz162 Qz46 Qzd64 Qzd63 Qz889 Qzc30 Qz6b3 Qzd66 Qz6b0 Qz6b5 Qzd76 Qzd6a Qzdb Qz17 Qz1d Qz7e Qz19d Qz1a3 Qz50 Qz2ff Qz1 Qz4b Qz3 Qz5 Qz2f5 Qz942 Qz992.
Import Qz149f.
Open Scope N_scope.
Local Abbreviation union_body := (function_body guestFn_htab_union_into).
Import Qz66d Qzd75 Qzd82 Qz993 Qzd74.
Local Abbreviation setter:=(function_body guestFn_htab_set).
Import Qz14eb Qzdfa Qz994 Qz143f.
Import SourceSemantics.
Import Qz14f8 Qze63 Qz1440 Qz14fa Qzcfa Qz9b7 Qzd0d Qzd19 Qz60f Qz436 Qz9e3 Qz22 Qz9ff.
Local Abbreviation index_body:=(function_body guestFn_idx_start_account).
Import Qz437 Qz14a0 Qz14fb Qz14fc Qz13e5 Qz13e6 Qz1458 Qz9b7.
Import Qz153e Qz153f Qz14a5 Qz14a4 Qz14a1 Qz9fd Qzd62.
Import alignment.
Import Parameters.
Import Qz1540 Qz1541 Qz1546 Qz151c Qz151e Qz14e3 Qz14be Qz14f2 Qz14d5 Qz14f3 Qz14e9.
Import Qz14f0.
Import Qz13e2 Qz13e3.
Theorem initialized_catalog_index_transfer_invariant input ctxt s0 k s t bs pl rows n bo arr tx log buf nib cell pins lower rv
hp directory segments records zones floor (I:state 64 HostMemory.HostMemory->Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let builder:=BuilderKeyBuffer buf in
reached Qz1d.entry_call start index_body s ->
FLOOKUP(globals s)builder_key=Some(ValWord buf) ->FLOOKUP(globals s)nibble_key=Some(ValWord nib) ->
w2n nib+64<=w2n cell ->w2n sponge_frontier<=w2n cell ->w2n cell+8<=w2n bs ->
w2n bs+80<=w2n buf ->aligned 3 buf ->w2n buf+64<=w2n tx ->pinned_transaction_rows pins ->
active_block_transaction_tables s bs pl rows n bo arr tx log builder ->pinned_sources s tx pins ->
separated_builder_index s bs pl rows n bo arr tx log builder buf segments records zones ->
catalog_directory s hp directory segments records zones ->
catalog_table_snapshot s hp bs pl rows n bo arr tx log builder segments records zones ->
catalog_protected_region segments records zones buf 64 ->
catalog_address_floor directory records zones floor ->w2n nib+64<=floor ->w2n sponge_frontier<=floor ->
index_item_inputs s bs pl rows n bo arr tx log builder ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
evaluate(index_body,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->
I(state_frame s) ->
(forall p x y,index_key_piece p ->mapped x ->has_word x(strlit "kb")buf ->
active_block_transaction_tables x bs pl rows n bo arr tx log builder ->
evaluate(p,x)=(None,y) ->I(state_frame x) ->I(state_frame y)) ->
(forall x y addr val,reached index_body s block_lookup_tail x ->
active_block_transaction_tables x bs pl rows n bo arr tx log builder ->has_word x(strlit "addr")addr ->
w2n addr+20<=dimword 64 ->transaction_key_words x bs pl rows n bo arr tx log builder addr 20 ->
evaluate(block_lookup_tail,x)=(Some(panSem.Return val),y) ->I(state_frame x) ->I(state_frame y)) ->
(forall x y val,reached index_body s(index_record_alloc false)x ->
has_word x(strlit "kb")buf ->active_block_transaction_tables x bs pl rows n bo arr tx log builder ->
active_builder_index x bs pl rows n bo arr tx log builder buf ->
evaluate(index_record_alloc false,x)=(Some(panSem.Return val),y) ->I(state_frame x) ->I(state_frame y)) ->
I(state_frame t) /\exists top more,w2n hp<=w2n top /\directory_growth hp segments records zones more records zones /\
active_block_transaction_tables t bs pl rows n bo arr tx log builder /\
separated_builder_index t bs pl rows n bo arr tx log builder buf more records zones /\
catalog_directory t top directory more records zones /\
catalog_table_snapshot t top bs pl rows n bo arr tx log builder more records zones /\
(forall a,pinned_word tx cell pins a ->memory t a=memory s a) /\retains_account_write s t bs pl rows n bo arr tx log builder.
Proof.
intros D start builder Root KB Nib NL Floor Before Low Align Hi Off G Pin Index Dir Snap BufOwned FloorHeap NibHeap SpongeHeap Source U P Run Cut InitialI KeyI ReadI AllocI.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M Root)as Ms.
assert(FrameId:forall x:state 64 HostMemory.HostMemory,state_frame(state_frame x)=state_frame x)
by(intros [];reflexivity).
set(Pred:=fun x:state 64 HostMemory.HostMemory=>I x /\exists h more,w2n hp<=w2n h /\
directory_growth hp segments records zones more records zones /\
active_block_transaction_tables x bs pl rows n bo arr tx log builder /\
separated_builder_index x bs pl rows n bo arr tx log builder buf more records zones /\
pinned_sources x tx pins /\catalog_directory x h directory more records zones /\
catalog_table_snapshot x h bs pl rows n bo arr tx log builder more records zones /\
catalog_protected_region more records zones buf 64 /\
(forall a,pinned_word tx cell pins a ->memory x a=memory s a) /\retains_account_write s x bs pl rows n bo arr tx log builder).
assert(Initial:Pred(state_frame s)).
{ split;[exact InitialI|exists hp,segments];split;[lia|split;[apply directory_growth_refl|]].
split;[exact G|split;[exact Index|split;[exact Pin|split;[|split;[exact Snap|split;[exact BufOwned|split;[intros;reflexivity|intros r Present;exact Present]]]]]]].
exact(catalog_directory_same_frame s (state_frame s)hp directory segments records zones(FrameId s)Dir). }
assert(Result:Pred(state_frame t)).
{ refine(account_index_from_miss s buf Pred Ms _ _ t rv KB Initial Run).
- intros p x y Piece At Key Do (Ix0 & h & more & Larger & Grow & Gu & Ix & Pu & DirX & SnapX & Owned & Previous & Retained).
pose proof(path_mapped _ _ _ _ Ms At)as Mx.
destruct(builder_index_key_piece_for_rows x y p buf bs pl rows n bo arr tx log builder cell pins Piece Mx Key Low eq_refl Hi Before Off Gu Pu Do)
as(Loc & G1 & Keep).
pose proof(separated_index_key_piece x y p buf bs pl rows n bo arr tx log more records zones Piece Mx Key Low Hi Gu Ix Do)as I1.
pose proof Gu as(front & _ & _ & Ptr & _ & _ & _ & TxFit & _).
unfold heap_ptr_at in Ptr;rewrite (proj1 DirX) in Ptr;injection Ptr as <-.
destruct(catalog_builder_key_piece x y p h directory more records zones buf bs pl rows n bo arr tx log Piece Mx Key Low Hi TxFit
(catalog_directory_same_frame (state_frame x) x h directory more records zones (eq_sym(FrameId x)) DirX) SnapX
(proj1 Owned)(proj2 Owned)Do)as(DirY & SnapY & Retains).
split;[exact Loc|split;[exact(KeyI p x y Piece Mx Key Gu Do Ix0)|exists h,more]].
split;[exact Larger|split;[exact Grow|split;[exact G1|split;[exact I1|split]]]].
+ exact(pinned_sources_frame x y tx cell pins Pu (proj1(evaluate_invariants _ _ _ _ Do)) Keep).
+ split;[exact(catalog_directory_same_frame y (state_frame y) h directory more records zones (FrameId y) DirY)|split;[exact SnapY|split;[exact Owned|]]].
split;[intros a Own;exact(eq_trans(Keep a Own)(Previous a Own))|].
intros r Present;exact(Retains r (Retained r Present)).
- intros u z v At Key (Iu0 & current & parts & Earlier & SoFar & Gu & Iu & Pu & DirU & SnapU & BufU & Previous & Retained) Do.
destruct(Source u At)as(item & finish & aw & i & addr & value & Addr & Row & Tab & Ord & Item).
destruct(transaction_item_key item finish u bs pl rows n bo arr tx log builder aw i addr value Gu Row Tab Ord Item)as(Fit & Words).
destruct(builder_after_getter false index_body s u z addr buf v (proj1 Ms) At Addr Key Do)
as(getter & mid & pre & last & got & Get & Entry & Arg & Read & A & After & Buf & Alloc & Exit & Cl & Time).
assert(Time0:lower<=clock mid)by(pose proof(reached_return_time _ _ _ _ Get)as E;rewrite Run,Read in E;cbn[snd]in E;lia).
destruct(prior_account_from_peer_for_rows input ctxt s0 k s getter mid bs pl rows n bo arr tx log builder addr nib cell pins lower got D Root Get Nib NL Floor Before Off
ltac:(change(active_block_transaction_tables(state_frame getter)bs pl rows n bo arr tx log builder);rewrite Entry;exact Gu)
ltac:(change(pinned_sources(state_frame getter)tx pins);rewrite Entry;exact Pu) Arg Fit
ltac:(change(transaction_key_words(state_frame getter)bs pl rows n bo arr tx log builder addr 20);rewrite Entry;exact Words) U P Read Time0)as(New & Keep).
assert(Gp:active_block_transaction_tables pre bs pl rows n bo arr tx log builder)
by(change(active_block_transaction_tables(state_frame pre)bs pl rows n bo arr tx log builder);rewrite After;exact New).
assert(Pp:pinned_sources pre tx pins).
{ change(pinned_sources(state_frame pre)tx pins);rewrite After;change(pinned_sources mid tx pins).
apply(pinned_sources_frame getter mid tx cell pins);[change(pinned_sources(state_frame getter)tx pins);rewrite Entry;exact Pu|exact(proj1(evaluate_invariants _ _ _ _ Read))|exact Keep]. }

assert(Gg:active_block_transaction_tables getter bs pl rows n bo arr tx log builder)
by(change(active_block_transaction_tables(state_frame getter)bs pl rows n bo arr tx log builder);rewrite Entry;exact Gu).
assert(Pg:pinned_sources getter tx pins)by(change(pinned_sources(state_frame getter)tx pins);rewrite Entry;exact Pu).
assert(Q:transaction_key_words getter bs pl rows n bo arr tx log builder addr 20)
by(change(transaction_key_words(state_frame getter)bs pl rows n bo arr tx log builder addr 20);rewrite Entry;exact Words).
destruct(catalog_prior_account_for_rows input ctxt s0 k s getter mid bs pl rows n bo arr tx log builder addr nib cell pins lower got current directory parts records zones floor buf
D Root Get Nib NL Floor Before Off Gg Pg
(catalog_directory_same_frame (state_frame u) getter current directory parts records zones ltac:(rewrite FrameId;exact Entry) DirU)
(separated_builder_index_same_frame u getter bs pl rows n bo arr tx log builder buf parts records zones Entry Iu)
ltac:(change(catalog_table_snapshot(state_frame getter)current bs pl rows n bo arr tx log builder parts records zones);rewrite Entry;exact SnapU)
FloorHeap NibHeap SpongeHeap Arg Fit Q U P Read Time0)as(h & more & Later & Growth & DirM & SnapM & IxM & ReadWrite).
assert(IndexAt:separated_builder_index pre bs pl rows n bo arr tx log builder buf more records zones)
by(exact(separated_builder_index_same_frame mid pre bs pl rows n bo arr tx log builder buf more records zones After IxM)).
assert(Ip:active_builder_index pre bs pl rows n bo arr tx log builder buf)
by(exact(separated_builder_index_active pre bs pl rows n bo arr tx log builder buf more records zones IndexAt)).
pose proof(reached_trans _ _ _ _ _ _ Root A)as ToAlloc.
assert(LowBs:sourceBase<=w2n bs)by(change(w2n sponge_frontier)with 2701132496 in Floor;unfold sourceBase;lia).
assert(Site:withdrawal_index_alloc_sites pre bs pl rows n bo arr tx log builder cell pins).
{ apply(builder_destination_alloc_sites_for_rows pre bs pl rows n bo arr tx log builder cell pins (path_code _ _ (proj1 M) _ _ ToAlloc) ltac:(change(w2n sponge_frontier)with 2701132496 in Floor;lia) Before Off Gp Pp).
apply(incoming_index_destination pre bs pl rows n bo arr tx log builder buf (path_mapped _ _ _ _ M ToAlloc) Buf ltac:(pose proof(w2n_lt tx);lia) Gp).
exact(active_index_before_allocation pre bs pl rows n bo arr tx log builder buf Ip). }
destruct(active_index_allocation_for_rows start pre last bs pl rows n bo arr tx log builder buf cell pins v M (declaration_base _ _ _ D)
ToAlloc Floor Before Low eq_refl Hi Buf Off Gp Pp Site Alloc)as(End & Frame).
pose proof Gu as(front & _ & _ & Ph & _ & _ & _ & TxFit & _).
unfold heap_ptr_at in Ph;rewrite (proj1 DirU) in Ph;injection Ph as <-.
assert(Protected:catalog_protected_region more records zones buf 64)
by(exact(catalog_protected_region_after_growth current parts records zones more records zones buf 64 BufU ltac:(lia) Growth)).
destruct(catalog_index_allocation start pre last h directory more records zones bs pl rows n bo arr tx log buf v
M (declaration_base _ _ _ D) ToAlloc LowBs Low Hi Align Buf Gp IndexAt
(catalog_directory_same_frame mid pre h directory more records zones After DirM)
ltac:(change(catalog_table_snapshot(state_frame pre)h bs pl rows n bo arr tx log builder more records zones);rewrite After;exact SnapM)
(proj1 Protected)(proj2 Protected) Alloc)as(top & final & Larger & Extend & DirLast & Tables & Idx & AllocWrite).
assert(Kept:forall a,pinned_word tx cell pins a ->memory z a=memory u a).
{ intros a Own;change(memory(state_frame z)a=memory(state_frame u)a);rewrite Exit,<-Entry;change(memory last a=memory getter a).
rewrite(Frame a Own);change(memory(state_frame pre)a=memory getter a);rewrite After;exact(Keep a Own). }
assert(Im:I(state_frame mid)).
{ apply(ReadI getter mid addr got Get Gg Arg Fit Q Read);now rewrite Entry. }
split;[rewrite Exit;apply(AllocI pre last v A Buf Gp Ip Alloc);now rewrite After|].
exists top,final;split;[lia|split].
+ exact(directory_growth_trans hp h segments records zones more records zones final records zones ltac:(lia)
(directory_growth_trans hp current segments records zones parts records zones more records zones Earlier SoFar Growth) Extend).
+ split;[change(active_block_transaction_tables(state_frame z)bs pl rows n bo arr tx log builder);rewrite Exit;exact End|split].
* exact(separated_builder_index_same_frame last (state_frame z)bs pl rows n bo arr tx log builder buf final records zones
ltac:(rewrite FrameId;exact Exit) Idx).
* split;[exact(pinned_sources_frame u z tx cell pins Pu (proj1(evaluate_invariants _ _ _ _ Do)) Kept)|split].
-- exact(catalog_directory_same_frame last (state_frame z)top directory final records zones ltac:(rewrite FrameId;exact Exit) DirLast).
-- split.
++ change(catalog_table_snapshot(state_frame z)top bs pl rows n bo arr tx log builder final records zones);rewrite Exit;exact Tables.
++ split.
** exact(catalog_protected_region_after_growth h more records zones final records zones buf 64 Protected ltac:(lia) Extend).
** split;[intros a Own;exact(eq_trans(Kept a Own)(Previous a Own))|].
intros r Present;apply(account_write_same_frame last z bs pl rows n bo arr tx log builder Exit).
apply AllocWrite,(account_write_same_frame mid pre bs pl rows n bo arr tx log builder After),ReadWrite.
exact(account_write_same_frame u getter bs pl rows n bo arr tx log builder Entry r (Retained r Present)). }
destruct Result as(It0 & top & more & Grow & Progress & Gt & It & Pt & DirT & Tables & Owned & Kept & Retains).
split;[exact It0|exists top,more];split;[exact Grow|split;[exact Progress|split;[exact Gt|split;[exact It|split;[|exact(conj Tables(conj Kept Retains))]]]]].
exact(catalog_directory_same_frame (state_frame t) t top directory more records zones (eq_sym(FrameId t)) DirT).
Qed.

Theorem initialized_catalog_index_transfer_for_rows input ctxt s0 k s t bs pl rows n bo arr tx log buf nib cell pins lower rv
hp directory segments records zones floor:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let builder:=BuilderKeyBuffer buf in
reached Qz1d.entry_call start index_body s ->
FLOOKUP(globals s)builder_key=Some(ValWord buf) ->FLOOKUP(globals s)nibble_key=Some(ValWord nib) ->
w2n nib+64<=w2n cell ->w2n sponge_frontier<=w2n cell ->w2n cell+8<=w2n bs ->
w2n bs+80<=w2n buf ->aligned 3 buf ->w2n buf+64<=w2n tx ->pinned_transaction_rows pins ->
active_block_transaction_tables s bs pl rows n bo arr tx log builder ->pinned_sources s tx pins ->
separated_builder_index s bs pl rows n bo arr tx log builder buf segments records zones ->
catalog_directory s hp directory segments records zones ->
catalog_table_snapshot s hp bs pl rows n bo arr tx log builder segments records zones ->
catalog_protected_region segments records zones buf 64 ->
catalog_address_floor directory records zones floor ->w2n nib+64<=floor ->w2n sponge_frontier<=floor ->
index_item_inputs s bs pl rows n bo arr tx log builder ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
evaluate(index_body,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->
exists top more,w2n hp<=w2n top /\directory_growth hp segments records zones more records zones /\
active_block_transaction_tables t bs pl rows n bo arr tx log builder /\
separated_builder_index t bs pl rows n bo arr tx log builder buf more records zones /\
catalog_directory t top directory more records zones /\
catalog_table_snapshot t top bs pl rows n bo arr tx log builder more records zones /\
(forall a,pinned_word tx cell pins a ->memory t a=memory s a) /\retains_account_write s t bs pl rows n bo arr tx log builder.
Proof.
intros D start builder Root KB Nib NL Floor Before Low Align Hi Off G Pin Index Dir Snap BufOwned FloorHeap NibHeap SpongeHeap Source U P Run Cut.
exact(proj2(initialized_catalog_index_transfer_invariant input ctxt s0 k s t bs pl rows n bo arr tx log buf nib cell pins lower rv hp directory segments records zones floor (fun _=>True) D Root KB Nib NL Floor Before Low Align Hi Off G Pin Index Dir Snap BufOwned FloorHeap NibHeap SpongeHeap Source U P Run Cut I ltac:(intros;exact I) ltac:(intros;exact I) ltac:(intros;exact I))).
Qed.

Theorem initialized_catalog_index_transfer input ctxt s0 k s t bs pl rows n bo arr tx log buf nib cell pins lower rv
hp directory segments records zones floor:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let builder:=BuilderKeyBuffer buf in
reached Qz1d.entry_call start index_body s ->
FLOOKUP(globals s)builder_key=Some(ValWord buf) ->FLOOKUP(globals s)nibble_key=Some(ValWord nib) ->
w2n nib+64<=w2n cell ->w2n sponge_frontier<=w2n cell ->w2n cell+8<=w2n bs ->
w2n bs+80<=w2n buf ->aligned 3 buf ->w2n buf+64<=w2n tx ->map fst pins=[24;32;48] ->
active_block_transaction_tables s bs pl rows n bo arr tx log builder ->pinned_sources s tx pins ->
separated_builder_index s bs pl rows n bo arr tx log builder buf segments records zones ->
catalog_directory s hp directory segments records zones ->
catalog_table_snapshot s hp bs pl rows n bo arr tx log builder segments records zones ->
catalog_protected_region segments records zones buf 64 ->
catalog_address_floor directory records zones floor ->w2n nib+64<=floor ->w2n sponge_frontier<=floor ->
index_item_inputs s bs pl rows n bo arr tx log builder ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
evaluate(index_body,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->
exists top more,w2n hp<=w2n top /\directory_growth hp segments records zones more records zones /\
active_block_transaction_tables t bs pl rows n bo arr tx log builder /\
separated_builder_index t bs pl rows n bo arr tx log builder buf more records zones /\
catalog_directory t top directory more records zones /\
catalog_table_snapshot t top bs pl rows n bo arr tx log builder more records zones /\
(forall a,pinned_word tx cell pins a ->memory t a=memory s a) /\retains_account_write s t bs pl rows n bo arr tx log builder.
Proof.
intros D start builder Root KB Nib NL Floor Before Low Align Hi Off.
exact(initialized_catalog_index_transfer_for_rows input ctxt s0 k s t bs pl rows n bo arr tx log buf nib cell pins lower rv hp directory segments records zones floor D Root KB Nib NL Floor Before Low Align Hi (withdrawal_pinned_transaction_rows pins Off)).
Qed.
End Qz1547.

Module Qz1548.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import Qz1435 Qzd65 Qz9fd Qzc2d Qz9f7 Qz67b Qz183 Qz162 Qz46 Qzd64 Qzd63 Qz889 Qzc30 Qz6b3 Qzd66 Qz6b0 Qz6b5 Qzd76 Qzd6a Qzdb Qz17 Qz1d Qz7e Qz19d Qz1a3 Qz50 Qz2ff Qz1 Qz4b Qz3 Qz5 Qz2f5 Qz942 Qz992.
Import Qz149f.
Open Scope N_scope.
Local Abbreviation union_body := (function_body guestFn_htab_union_into).
Import Qz66d Qzd75 Qzd82 Qz993 Qzd74.
Local Abbreviation setter:=(function_body guestFn_htab_set).
Import Qz14eb Qzdfa Qz994 Qz143f.
Import SourceSemantics.
Import Qz14f8 Qze63 Qz1440 Qz14fa Qzcfa Qz9b7 Qzd0d Qzd19 Qz60f Qz436 Qz9e3 Qz22 Qz9ff.
Local Abbreviation index_body:=(function_body guestFn_idx_start_account).
Import Qz437 Qz14fb Qz14fc Qz13e6 Qz1458 Qz9b7.
Import Qz14a0 Qz1500 Qz148e Qz1503 Qz1501 Qz1504 Qz890 Qzaea Qz13e5 Qz5f7 Qz5f5 Qz5f6 Qz9dc Qzd74 Qz60f Qz2f5 Qzb06 Qz51 Qz99a.
Import Qz146a Qz1540 Qz150b Qz14a5 Qzd62.
Import alignment.
Import Qz1547 Qz151c Qz14be Qz14f2 Qz14f3 Qz14e9 Qz14d5.
Import Qz14f0.
Theorem prefix_iteration_index_change input ctxt s0 k body en w pl rows n bo arr idx buf cell pins nib b x u z val hp directory segments records zones floor:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1d.entry_call start(function_body guestFn_process_withdrawals)body ->
reached(function_body guestFn_process_withdrawals)body system_incorporate_call en ->
withdrawal_tables en bo arr idx w ->FLOOKUP(globals en)builder_key=Some(ValWord buf) ->
w2n arr+128<=w2n buf ->aligned 3 buf ->w2n buf+64<=w2n(w_ts w) ->
w2n sponge_frontier<=w2n cell ->w2n cell+8<=w2n(w_bs w) ->
FLOOKUP(globals en)nibble_key=Some(ValWord nib) ->w2n nib+64<=w2n cell ->map fst pins=[24;32;48] ->
unpaired_releases_from Qz1d.entry_call start 0 ->saved_pair_words Qz1d.entry_call start 0 ->
reached system_incorporate_call en builder_incorporation_call b ->
reached builder_incorporation_call b account_scan_body x ->reached account_scan_body x index_body u ->
(forall aw,has_word x(strlit "aw")aw ->gas_cell x (w_ts w)16=Word aw) ->evaluate(index_body,u)=(Some(panSem.Return val),z) ->
active_block_transaction_tables u (w_bs w)pl rows n bo arr(w_ts w)(w_log w)(BuilderKeyBuffer buf) ->pinned_sources u(w_ts w)pins ->
separated_builder_index u (w_bs w)pl rows n bo arr(w_ts w)(w_log w)(BuilderKeyBuffer buf)buf segments records zones ->
catalog_directory u hp directory segments records zones ->
catalog_table_snapshot u hp (w_bs w)pl rows n bo arr(w_ts w)(w_log w)(BuilderKeyBuffer buf) segments records zones ->
catalog_protected_region segments records zones buf 64 ->
catalog_address_floor directory records zones floor ->w2n nib+64<=floor ->w2n sponge_frontier<=floor ->
exists top more,w2n hp<=w2n top /\directory_growth hp segments records zones more records zones /\
active_block_transaction_tables z (w_bs w)pl rows n bo arr(w_ts w)(w_log w)(BuilderKeyBuffer buf) /\
separated_builder_index z (w_bs w)pl rows n bo arr(w_ts w)(w_log w)(BuilderKeyBuffer buf)buf more records zones /\
catalog_directory z top directory more records zones /\
catalog_table_snapshot z top (w_bs w)pl rows n bo arr(w_ts w)(w_log w)(BuilderKeyBuffer buf) more records zones /\
(forall a,pinned_word (w_ts w)cell pins a ->memory z a=memory u a) /\
retains_account_write u z (w_bs w)pl rows n bo arr(w_ts w)(w_log w)(BuilderKeyBuffer buf).
Proof.
intros D start Root At W KB Arr Align Hi Floor Before Nib NL Off U P B It Visit Aw Run G Pin Index Dir Snap Owned HeapFloor NibFloor SpongeFloor.
pose proof(reached_trans _ _ _ _ _ _ It Visit)as Site.
pose proof(reached_trans _ _ _ _ _ _ B Site)as Hit;pose proof(reached_trans _ _ _ _ _ _ At Hit)as Full.
assert(Cs:code start=guest_table)by exact(evaluate_decls_functions _ guestAst s0 D).
pose proof(path_code _ _ Cs _ _ Root)as Ce;pose proof(path_code _ _ Ce _ _ At)as Cm.
assert(Key:FLOOKUP(globals u)builder_key=Some(ValWord buf)).
{ rewrite(withdrawal_reached_builder_key body u _ Ce Full),<-(withdrawal_reached_builder_key body en _ Ce At);exact KB. }
assert(Ni:FLOOKUP(globals u)nibble_key=Some(ValWord nib)).
{ rewrite(proj2(reached_keeps_key _ _ (proj1 nibble_key_checked) _ _ _ _ Cm (eq_refl:keeps_key nibble_key after_mpt_calls system_incorporate_call=true) Hit));exact Nib. }
destruct(withdrawal_key_at_merge en bo arr idx w W (initialized_withdrawal_key_address input ctxt s0 k body _ en D Root At))as(Id & First & Last).
destruct W as(frontier & aa & dd & ee & _ & _ & _ & _ & _ & _ & _ & _ & _ & KeyEnd & LogEnd & OutEnd & _).
rewrite <-Id in First.
refine(initialized_catalog_index_transfer input ctxt s0 k u z (w_bs w)pl rows n bo arr(w_ts w)(w_log w) buf nib cell pins 0 val
hp directory segments records zones floor D (reached_trans _ _ _ _ _ _ Root Full) Key Ni NL Floor Before ltac:(lia) Align Hi Off G Pin
Index Dir Snap Owned HeapFloor NibFloor SpongeFloor _ U P Run _).
- intros pre HH;pose proof G as(h & xs & ys & _ & _ & _ & _ & Fit & _).
assert(M:mapped start)by(split;[exact Cs|exact(declaration_domain guestAst _ s0 D)]).
exact(iteration_index_item_operand start x u pre (w_bs w)pl rows n bo arr(w_ts w)(w_log w)(BuilderKeyBuffer buf) buf M (reached_trans _ _ _ _ _ _ Root (reached_trans _ _ _ _ _ _ At (reached_trans _ _ _ _ _ _ B It))) Visit Aw Key eq_refl Hi ltac:(pose proof(w2n_lt h);lia) HH).
-
exact(N.le_0_l _).
Qed.

Theorem owned_catalog_iteration_index_change input ctxt s0 k body en fin w pl rows n bo arr idx buf cell pins nib lower b x u z val hp directory segments records zones floor:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1d.entry_call start(function_body guestFn_process_withdrawals)body ->
reached(function_body guestFn_process_withdrawals)body system_incorporate_call en ->
withdrawal_tables en bo arr idx w ->FLOOKUP(globals en)builder_key=Some(ValWord buf) ->
w2n arr+128<=w2n buf ->aligned 3 buf ->w2n buf+64<=w2n(w_ts w) ->
w2n sponge_frontier<=w2n cell ->w2n cell+8<=w2n(w_bs w) ->
FLOOKUP(globals en)nibble_key=Some(ValWord nib) ->w2n nib+64<=w2n cell ->map fst pins=[24;32;48] ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
evaluate(system_incorporate_call,en)=(None,fin) ->lower<=clock fin ->
reached system_incorporate_call en builder_incorporation_call b ->
reached builder_incorporation_call b account_scan_body x ->reached account_scan_body x index_body u ->
(forall aw,has_word x(strlit "aw")aw ->gas_cell x (w_ts w)16=Word aw) ->evaluate(index_body,u)=(Some(panSem.Return val),z) ->
active_block_transaction_tables u (w_bs w)pl rows n bo arr(w_ts w)(w_log w)(BuilderKeyBuffer buf) ->pinned_sources u(w_ts w)pins ->
separated_builder_index u (w_bs w)pl rows n bo arr(w_ts w)(w_log w)(BuilderKeyBuffer buf)buf segments records zones ->
catalog_directory u hp directory segments records zones ->
catalog_table_snapshot u hp (w_bs w)pl rows n bo arr(w_ts w)(w_log w)(BuilderKeyBuffer buf) segments records zones ->
catalog_protected_region segments records zones buf 64 ->
catalog_address_floor directory records zones floor ->w2n nib+64<=floor ->w2n sponge_frontier<=floor ->
exists top more,w2n hp<=w2n top /\directory_growth hp segments records zones more records zones /\
active_block_transaction_tables z (w_bs w)pl rows n bo arr(w_ts w)(w_log w)(BuilderKeyBuffer buf) /\
separated_builder_index z (w_bs w)pl rows n bo arr(w_ts w)(w_log w)(BuilderKeyBuffer buf)buf more records zones /\
catalog_directory z top directory more records zones /\
catalog_table_snapshot z top (w_bs w)pl rows n bo arr(w_ts w)(w_log w)(BuilderKeyBuffer buf) more records zones /\
(forall a,pinned_word (w_ts w)cell pins a ->memory z a=memory u a) /\
retains_account_write u z (w_bs w)pl rows n bo arr(w_ts w)(w_log w)(BuilderKeyBuffer buf).
Proof.
intros D start Root At W KB Arr Align Hi Floor Before Nib NL Off U P Merge Cut B It Visit Aw Run G Pin Index Dir Snap Owned HeapFloor NibFloor SpongeFloor.
pose proof(reached_trans _ _ _ _ _ _ It Visit)as Site.
pose proof(reached_trans _ _ _ _ _ _ B Site)as Hit;pose proof(reached_trans _ _ _ _ _ _ At Hit)as Full.
assert(Cs:code start=guest_table)by exact(evaluate_decls_functions _ guestAst s0 D).
pose proof(path_code _ _ Cs _ _ Root)as Ce;pose proof(path_code _ _ Ce _ _ At)as Cm.
assert(Key:FLOOKUP(globals u)builder_key=Some(ValWord buf)).
{ rewrite(withdrawal_reached_builder_key body u _ Ce Full),<-(withdrawal_reached_builder_key body en _ Ce At);exact KB. }
assert(Ni:FLOOKUP(globals u)nibble_key=Some(ValWord nib)).
{ rewrite(proj2(reached_keeps_key _ _ (proj1 nibble_key_checked) _ _ _ _ Cm (eq_refl:keeps_key nibble_key after_mpt_calls system_incorporate_call=true) Hit));exact Nib. }
destruct(withdrawal_key_at_merge en bo arr idx w W (initialized_withdrawal_key_address input ctxt s0 k body _ en D Root At))as(Id & First & Last).
destruct W as(frontier & aa & dd & ee & _ & _ & _ & _ & _ & _ & _ & _ & _ & KeyEnd & LogEnd & OutEnd & _).
rewrite <-Id in First.
refine(initialized_catalog_index_transfer input ctxt s0 k u z (w_bs w)pl rows n bo arr(w_ts w)(w_log w) buf nib cell pins lower val
hp directory segments records zones floor D (reached_trans _ _ _ _ _ _ Root Full) Key Ni NL Floor Before ltac:(lia) Align Hi Off G Pin
Index Dir Snap Owned HeapFloor NibFloor SpongeFloor _ U P Run _).
- intros pre HH;pose proof G as(h & xs & ys & _ & _ & _ & _ & Fit & _).
assert(M:mapped start)by(split;[exact Cs|exact(declaration_domain guestAst _ s0 D)]).
exact(iteration_index_item_operand start x u pre (w_bs w)pl rows n bo arr(w_ts w)(w_log w)(BuilderKeyBuffer buf) buf M (reached_trans _ _ _ _ _ _ Root (reached_trans _ _ _ _ _ _ At (reached_trans _ _ _ _ _ _ B It))) Visit Aw Key eq_refl Hi ltac:(pose proof(w2n_lt h);lia) HH).
-
pose proof(reached_return_time _ _ _ _ Hit)as T;rewrite Merge,Run in T;cbn[snd]in T;lia.
Qed.
End Qz1548.

Module Qz1549.
Import Qzd62.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import Qz1435 Qzd65 Qz9fd Qzc2d Qz9f7 Qz67b Qz183 Qz162 Qz46 Qzd64 Qzd63 Qz889 Qzc30 Qz6b3 Qzd66 Qz6b0 Qz6b5 Qzd76 Qzd6a Qzdb Qz17 Qz1d Qz7e Qz19d Qz1a3 Qz50 Qz2ff Qz1 Qz4b Qz3 Qz5 Qz2f5 Qz942 Qz992.
Import Qz149f.
Open Scope N_scope.
Local Abbreviation union_body := (function_body guestFn_htab_union_into).
Import Qz66d Qzd75 Qzd82 Qz993 Qzd74.
Local Abbreviation setter:=(function_body guestFn_htab_set).
Import Qz1434 Qz14eb Qz665 Qz67e Qz663.
Local Abbreviation item_body:=(function_body guestFn_htab_item).
Import Qz14ea Qz149f.
Import Qz50 Qz1444.
Lemma iterator_key_in_table {F}(x item finish:state 64 F)hp row ordinal addr value:
instance_ready x hp row ->table_bytes row=20 ->state_frame item=state_frame x ->
has_word item(strlit "t")(table_address row) ->has_word item(strlit "ordinal")ordinal ->
evaluate(item_body,item)=(Some(panSem.Return(panSem.RStruct[ValWord(n2w 1);ValWord addr;value])),finish) ->
w2n addr+20<=dimword 64 /\forall a,query_words addr 20 a ->exists b len,instance_segments row b len /\contained_word b len a.
Proof.
intros R Width Entry T I Run.
assert(Dom:memaddrs item=memaddrs x)by(change(memaddrs(state_frame item)=memaddrs(state_frame x));now rewrite Entry).
pose proof(group_member_source_view x hp row R item Dom ltac:(intros b len a Seg Cell;change(memory(state_frame item)a=memory(state_frame x)a);now rewrite Entry))as Classified.
destruct(classified_item_return item finish (table_address row) ordinal _ _ T I Classified Run)as[Bad|(key & v & Match & Fit & Words)];[discriminate Bad|].
injection Match as A V;subst key;rewrite Width in Fit,Words;exact(conj Fit Words).
Qed.
Lemma known_iterator_table_key {F}(s:state 64 F)hp bs pl rows n bo arr tx log builder old fresh row key:
List.Forall2(represents_block_row s bs)(block_rows++[account_index_table])old ->
List.Forall2(represents_block_row s tx)tx_rows fresh ->
instance_group s hp(plus_tx_record(withdrawal_block_regions bs pl rows n log bo arr builder tx)tx)(old++fresh) ->
List.In row fresh ->
(forall a,query_words key 20 a ->exists b len,instance_segments row b len /\contained_word b len a) ->
transaction_key_words s bs pl rows n bo arr tx log builder key 20.
Proof.
intros B T G Member Cover h xs ys X Y All a Q.
destruct(record_groups_agree s hp h bs tx _ _ old fresh xs ys _ _ B T G X Y All)as(<- & <-).
destruct(Cover a Q)as(b & len & Seg & Cell);exists row,b,len;auto.
Qed.
End Qz1549.

Module Qz154a.
Import Base Classical.
Import extra.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qz5 Qz3 Qz7e Qz19d.

Import Qz2f4.
Section Gate.
Context (gate mark:prog 64->bool) (allowed:funname->bool).

Fixpoint excludes_before_gate p:=
if gate p then true else
negb(mark p) &&
match p with
| Seq x y | If _ x y => excludes_before_gate x && excludes_before_gate y
| While _ x | Dec _ _ _ x => excludes_before_gate x
| DecCall _ _ f _ x => allowed f && excludes_before_gate x
| Call (Some(_,Some(_,(_,x)))) f _ => allowed f && excludes_before_gate x
| Call _ f _ => allowed f
| _ => true
end.

Lemma closed_excludes_before_gate p:
excludes_site mark allowed p=true ->excludes_before_gate p=true.
Proof.
revert p;fix IH 1;intro p;destruct p;
cbn[excludes_site excludes_before_gate];destruct(gate _) eqn:G;try reflexivity;
intros Check;try exact Check;
repeat match goal with
| H:(_ && _)%bool=true |- _=>apply andb_true_iff in H as[? ?]
end;
repeat (apply andb_true_iff;split);try assumption;try(now apply IH).
match goal with k:option _ |- _=>destruct k as[[dst [[tag [key body]]|]]|] end;
try assumption;repeat match goal with
| H:(_ && _)%bool=true |- _=>apply andb_true_iff in H as[? ?]
end;
repeat (apply andb_true_iff;split);try assumption;apply IH;assumption.
Qed.

Hypothesis closed:forallb(excluded_entry mark allowed)(functions guestAst)=true.
Lemma exclusion_before_gate_step {F} p (s:state 64 F) q u:
code s=guest_table ->child_run p s q u ->gate p=false ->excludes_before_gate p=true ->
excludes_before_gate q=true.
Proof.
intros C Step;destruct Step;cbn [excludes_before_gate];intros Before;rewrite Before;intros Q;
try exact Q;apply andb_true_iff in Q as[_ Q];try exact Q.
- apply andb_true_iff in Q;tauto.
- apply andb_true_iff in Q;tauto.
- apply andb_true_iff in Q;destruct(negb _);tauto.
- apply closed_excludes_before_gate;eapply excluded_body;[exact closed|exact C|eassumption|].
destruct kind as[[dst [[tag [k h]]|]]|];try exact Q;apply andb_true_iff in Q;tauto.
- apply closed_excludes_before_gate;eapply excluded_body;[exact closed|exact C|eassumption|];apply andb_true_iff in Q;tauto.
- apply andb_true_iff in Q;tauto.
- apply andb_true_iff in Q;tauto.
Qed.

Theorem reaches_through_gate {F} root (start:state 64 F) q u:
code start=guest_table ->excludes_before_gate root=true ->
reached root start q u ->mark q=true ->
exists p s,gate p=true /\reached root start p s /\reached p s q u.
Proof.
intros C Root Run M;assert(Path:excludes_before_gate q=true \/exists p s,gate p=true /\reached root start p s /\reached p s q u).
{ clear M;induction Run as[|p s x y Visit IH Edge];[left;exact Root|].
destruct IH as[Old|(pc & st & G & A & B)].
- destruct(gate p)eqn:G.
+ right;exists p,s;repeat split;try assumption;exact(reached_child _ _ _ _ _ _ (reached_root _ _) Edge).
+ left;exact(exclusion_before_gate_step p s x y (path_code _ _ C _ _ Visit) Edge G Old).
- right;exists pc,st;exact(conj G(conj A(reached_child _ _ _ _ _ _ B Edge))). }
destruct Path as[Check|Path];[|exact Path].
destruct(gate q)eqn:G.
- exists q,u;exact(conj G(conj Run(reached_root _ _))).
- destruct q;cbn[excludes_before_gate]in Check;rewrite G,M in Check;discriminate Check.
Qed.
End Gate.
End Qz154a.

Module Qz154b.
Import Base.
Import words.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Qz50 Qz123 Qz51 Qz52 Qz7e Qz3 Qz5.
Open Scope N_scope.
Import Qz19d.
Import Qz659.
Import Ast.
Import Qz65a Qz2f4.
Import string.
Import Qz65b Qz65d Qz5f7.
Import Qz654 Qz31f Qz320 Qz65c Qz1.
Import Qz660 Qz4be Qz46c Qz1d.
Local Abbreviation item_body := (function_body guestFn_htab_item).
Import Qz661 Qz146a Qz5f6 Qz662.
Import extra.
Import list.
Import asm.
Import Qz1505 Qz12c0 Qz663 Qz196 Qz1a3.
Import Qz154a Qz65c Qz150b Qz46b Qz942 Qz4d1 Qz1507.
Definition account_vector_site (p:prog 64):=
match p with
| panLang.Call _ f (Var Local k::_)=>bool_decide(k=strlit "addr") &&
existsb(fun g=>bool_decide(f=g))(map strlit["add_balance_change";"add_nonce_change";"add_code_change";"bal_remove_change"])
| _=>false
end.
Definition item_only_calls:=Eval vm_compute in call_closure 5000 [] [strlit "htab_item"].
Definition item_only_name f:=existsb(fun k=>bool_decide(k=f))item_only_calls.
Example account_scan_vector_gate:
forallb(excluded_entry account_vector_site item_only_name)(functions guestAst)=true /\
excludes_before_gate index_binding_marker account_vector_site item_only_name account_scan_body=true.
Proof. vm_compute;split;reflexivity. Qed.

Definition scan_vector_calls:=Eval vm_compute in call_closure 5000 []
(map strlit["idx_start_account";"u256_eq";"memeq";"get_code";"add_balance_change";"add_nonce_change";"add_code_change";"bal_remove_change"]).
Definition scan_vector_name f:=existsb(fun k=>bool_decide(k=f))scan_vector_calls.
Example account_scan_vector_addr:
forallb(excluded_entry account_vector_site scan_vector_name)(functions guestAst)=true /\
local_path_check(strlit "addr")scan_vector_name scan_index_bind=true.
Proof. vm_compute;split;reflexivity. Qed.

Lemma account_scan_index_site {F}(initial x st:state 64 F)p:
code initial=guest_table ->reached Qz1d.entry_call initial account_scan_body x ->
reached account_scan_body x p st ->index_binding_marker p=true ->p=scan_index_bind.
Proof.
intros C Start Visit Mark;assert(A:invokes_name(strlit "idx_start_account")p=true).
{ destruct p;cbn[index_binding_marker]in Mark;try discriminate Mark.
apply bool_decide_spec in Mark;subst;reflexivity. }
assert(In:List.In p(route_sites(strlit "idx_start_account"))).
{ unfold route_sites.
exact(reached_selected (invokes_name(strlit "idx_start_account")) Qz1d.entry_call initial st p C
(reached_trans _ _ _ _ _ _ Start Visit) A). }
destruct account_index_caller_checked as(_ & Only & _).
rewrite Only in In;destruct In as[<-|[]];reflexivity.
Qed.
Theorem account_scan_vector_key_binding {F}(initial x st:state 64 F)p addr:
code initial=guest_table ->reached Qz1d.entry_call initial account_scan_body x ->
reached account_scan_body x p st ->account_vector_site p=true ->has_word st(strlit "addr")addr ->
exists en finish aw i value,
has_word x(strlit "aw")aw /\has_word en(strlit "t")aw /\has_word en(strlit "ordinal")i /\
evaluate(item_body,en)=(Some(panSem.Return(panSem.RStruct[ValWord(n2w 1);ValWord addr;value])),finish) /\
state_frame en=state_frame x.
Proof.
intros C Start Visit Mark Key;pose proof(path_code _ _ C _ _ Start)as Cx.
destruct(reaches_through_gate index_binding_marker account_vector_site item_only_name (proj1 account_scan_vector_gate) account_scan_body x p st
Cx (proj2 account_scan_vector_gate) Visit Mark)as(pc & ix & G & A & B).
pose proof(account_scan_index_site initial x ix pc C Start A G)as ->.
assert(K:has_word ix(strlit "addr")addr).
{ unfold has_word in *.
rewrite(checked_local_at_site account_vector_site scan_vector_name (strlit "addr") scan_index_bind ix
(proj1 account_scan_vector_addr)(path_code _ _ Cx _ _ A)(proj2 account_scan_vector_addr)p st B Mark)in Key;exact Key. }
destruct(scoped_scan_index_item_path account_scan_body initial x ix addr iteration_index_scope C Start A K)
as(x' & en & finish & aw & i & value & Back & Aw & T & I & Item & Origin & _).
pose proof(iteration_no_reentry x x' Cx Back)as ->;exists en,finish,aw,i,value;auto.
Qed.
End Qz154b.

Module Qz154c.
Import Base.
Import words.
Import finite_map alist.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Qz50 Qz123 Qz51 Qz52 Qz7e Qz3 Qz5.
Open Scope N_scope.
Import Qz19d.
Import Qz659.
Import Ast.
Import Qz65a Qz2f4.
Import string.
Import Qz65b Qz65d Qz5f7.
Import Qz654 Qz31f Qz320 Qz65c Qz1.
Import Qz660 Qz4be Qz46c Qz1d.
Local Abbreviation item_body := (function_body guestFn_htab_item).
Import Qz661 Qz146a Qz5f6 Qz662.
Import extra.
Import list.
Import asm.
Import Qz1505 Qz12c0 Qz663 Qz196 Qz1a3.
Import Qz154a Qz65c Qz150b Qz46b Qz942 Qz4d1 Qz1507.
Import Qz154b Qz153a Qz153b.
Definition account_vector_targets: list(funname*prog 64):=
[(strlit "add_balance_change",function_body guestFn_add_balance_change);
(strlit "add_nonce_change",function_body guestFn_add_nonce_change);
(strlit "add_code_change",function_body guestFn_add_code_change);
(strlit "bal_remove_change",function_body guestFn_bal_remove_change)].

Definition scan_vector_origin f body:=
vector_origin_ok f body &&
excludes_site(disallowed_parent(exact_vector_head body)(fun _=>false))(fun _=>true)account_scan_body &&
negb(exact_vector_head body account_scan_body) &&
forallb account_vector_site(route_sites f).
Example scan_vector_origins:
forallb(fun item=>scan_vector_origin(fst item)(snd item))account_vector_targets=true.
Proof. vm_compute;reflexivity. Qed.

Lemma account_vector_first_argument f (vs:list(panSem.v 64)) body ls rt arg:
List.In(f,body)account_vector_targets ->
lookup_code guest_table f (arg::vs)=Some(body,(ls,rt)) ->
FLOOKUP ls(strlit "addr")=Some arg.
Proof.
intros Choices Look.
unfold account_vector_targets in Choices;cbn[List.In]in Choices.
destruct Choices as[E|[E|[E|[E|[]]]]];inversion E;subst f body;clear E;
unfold lookup_code in Look.
all:match goal with H:context[FLOOKUP guest_table ?f] |- _=>
let value:=eval vm_compute in (FLOOKUP guest_table f) in
let Decl:=fresh in assert(Decl:FLOOKUP guest_table f=value)by(vm_compute;reflexivity);
rewrite Decl in Look end.
all:unfold lookup_code in Look;
try (destruct(_ && _)%bool in Look;[|discriminate Look]);inversion Look;subst ls.
all:rewrite FLOOKUP_FUPDATE_LIST;destruct vs as[|a[|b[|c[|d rest]]]];reflexivity.
Qed.

Local Opaque guestAst guest_table account_scan_body Qz1d.entry_call.
Lemma account_vector_call_addr {F}(caller:state 64 F)site f args body ls rt (vals:list(panSem.v 64))addr:
account_vector_site site=true ->calls_here site f args ->List.In(f,body)account_vector_targets ->
extra.OPT_MMAP (eval caller) args=Some vals ->lookup_code guest_table f vals=Some(body,(ls,rt)) ->
FLOOKUP ls(strlit "addr")=Some(ValWord addr) ->has_word caller(strlit "addr")addr.
Proof.
intros Sites Here Target A Look Key.
destruct site;cbn[calls_here]in Here;try contradiction;destruct Here as[<- <-];cbn[account_vector_site]in Sites;try discriminate Sites.
lazymatch type of A with
| extra.OPT_MMAP _ ?es=_=>destruct es as[|first rest];[discriminate Sites|]
end.
destruct first;cbn[account_vector_site]in Sites;try discriminate Sites.
match goal with kind:varkind|-_=>destruct kind;cbn in Sites;try discriminate Sites end.
apply andb_true_iff in Sites as[VarName _];apply bool_decide_spec in VarName;subst.
cbn[extra.OPT_MMAP eval]in A.
destruct(FLOOKUP(locals caller)(strlit "addr"))as[v|]eqn:Binding in A;[|discriminate A].
destruct(extra.OPT_MMAP (eval caller) rest)as[tail|]in A;[|discriminate A];injection A as <-.
rewrite(account_vector_first_argument _ _ _ _ _ _ Target Look)in Key;injection Key as ->;exact Binding.
Qed.
Theorem account_scan_vector_item_origin {F}(initial x u:state 64 F) f body addr:
code initial=guest_table ->reached Qz1d.entry_call initial account_scan_body x ->
List.In(f,body)account_vector_targets ->reached account_scan_body x body u ->has_word u(strlit "addr")addr ->
exists en finish aw i value,
has_word x(strlit "aw")aw /\has_word en(strlit "t")aw /\has_word en(strlit "ordinal")i /\
evaluate(item_body,en)=(Some(panSem.Return(panSem.RStruct[ValWord(n2w 1);ValWord addr;value])),finish) /\
state_frame en=state_frame x.
Proof.
intros C Start Target At Key.
pose proof scan_vector_origins as Checked;rewrite forallb_forall in Checked;specialize(Checked (f,body) Target).
cbn[fst snd]in Checked;unfold scan_vector_origin,vector_origin_ok in Checked;repeat rewrite Bool.andb_true_iff in Checked.
destruct Checked as(((Origin & Scope) & Off) & Sites).
destruct Origin as((((D & Parents) & _) & _) & Head).
apply negb_true_iff in Off.
pose proof(path_code _ _ C _ _ Start)as Cx.
destruct(reached_incoming (exact_vector_head body)(fun _=>false)(fun g=>bool_decide(g=f)) D Parents account_scan_body x u body Cx Scope Off At Head)
as(site & caller & Visit & _ & [Bad|(fn & args & ls & rt & Name & Here & (vals & A & Look & Tick) & ->)]);[discriminate Bad|].
apply bool_decide_spec in Name;subst fn.
rewrite(path_code _ _ Cx _ _ Visit)in Look.
assert(Mark:invokes_name f site=true).
{ destruct site;cbn[calls_here]in Here;try contradiction;destruct Here as[-> _];cbn[invokes_name];apply bool_decide_spec;reflexivity. }
assert(In:List.In site(route_sites f)).
{ unfold route_sites;exact(reached_selected (invokes_name f) Qz1d.entry_call initial caller site C
(reached_trans _ _ _ _ _ _ Start Visit) Mark). }
rewrite forallb_forall in Sites;specialize(Sites site In).
assert(W:has_word caller(strlit "addr")addr)
by(exact(account_vector_call_addr caller site f args body ls rt vals addr Sites Here Target A Look Key)).
exact(account_scan_vector_key_binding initial x caller site addr C Start Visit Sites W).
Qed.

Import Qz14fc Qzd6a Qz14eb Qzdb.
End Qz154c.

Module Qz154d.
Import Qzd62.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import Qz1435 Qzd65 Qz9fd Qzc2d Qz9f7 Qz67b Qz183 Qz162 Qz46 Qzd64 Qzd63 Qz889 Qzc30 Qz6b3 Qzd66 Qz6b0 Qz6b5 Qzd76 Qzd6a Qzdb Qz17 Qz1d Qz7e Qz19d Qz1a3 Qz50 Qz2ff Qz1 Qz4b Qz3 Qz5 Qz2f5 Qz942 Qz992.
Import Qz149f.
Open Scope N_scope.
Local Abbreviation union_body := (function_body guestFn_htab_union_into).
Import Qz66d Qzd75 Qzd82 Qz993 Qzd74.
Local Abbreviation setter:=(function_body guestFn_htab_set).
Import Qz1434 Qz14eb Qz665 Qz67e Qz663.
Local Abbreviation item_body:=(function_body guestFn_htab_item).
Import Qz14ea Qz149f.
Import Qz50 Qz1444.
Import Qz1549 Qz154c Qz146a.
Theorem account_scan_vector_query {F}(initial x u:state 64 F) f body addr bs pl rows n bo arr tx log builder:
code initial=guest_table ->reached Qz1d.entry_call initial account_scan_body x ->
List.In(f,body)account_vector_targets ->reached account_scan_body x body u ->has_word u(strlit "addr")addr ->
(forall aw,has_word x(strlit "aw")aw ->gas_cell x tx 16=Word aw) ->
active_block_transaction_tables x bs pl rows n bo arr tx log builder ->
(forall h before after r,
List.Forall2(represents_block_row x bs)(block_rows++[account_index_table])before ->
List.Forall2(represents_block_row x tx)tx_rows after ->
instance_group x h(plus_tx_record(withdrawal_block_regions bs pl rows n log bo arr builder tx)tx)(before++after) ->
List.In r after ->gas_cell x tx 16=Word(table_address r) ->table_bytes r=20 ->
exists hp old fresh,List.Forall2(represents_block_row u bs)(block_rows++[account_index_table])old /\
List.Forall2(represents_block_row u tx)tx_rows fresh /\
instance_group u hp(plus_tx_record(withdrawal_block_regions bs pl rows n log bo arr builder tx)tx)(old++fresh) /\List.In r fresh) ->
w2n addr+20<=dimword 64 /\transaction_key_words u bs pl rows n bo arr tx log builder addr 20.
Proof.
intros C Start Target At Key Captured Group Retained.
destruct(account_scan_vector_item_origin initial x u f body addr C Start Target At Key)
as(en & finish & aw & i & value & Aw & Table & Ordinal & Item & Origin).
destruct Group as(hp & old & fresh & Ptr & Align & High & BlockFit & TxFit & Bs & Ts & Bl & Tx & Unique & Groups & Bounds).
set(spec:=Build_record_table 16 20 24 32).
assert(Spec:List.In spec tx_rows)by(right;left;reflexivity).
destruct(row_binding_member x tx tx_rows fresh spec Tx Spec)as(pre & r & post & Cut & ((_ & Slot) & Size & _)).
change(gas_cell x tx 16=Word(table_address r))in Slot;change(table_bytes r=20)in Size.
assert(Name:aw=table_address r)by(pose proof(Captured aw Aw)as Eq;rewrite Slot in Eq;congruence).
assert(InFresh:List.In r fresh)by(rewrite Cut;apply in_or_app;right;left;reflexivity).
assert(In:List.In r(old++fresh))by(apply in_or_app;right;exact InFresh).
destruct(iterator_key_in_table x en finish hp r i addr value (proj1(proj1 Groups r In)) Size Origin
ltac:(now rewrite <-Name) Ordinal Item)as(Fit & Words).
destruct(Retained hp old fresh r Bl Tx Groups InFresh Slot Size)as(top & os & fs & B & Y & All & Member).
split;[exact Fit|exact(known_iterator_table_key u top bs pl rows n bo arr tx log builder os fs r addr B Y All Member Words)].
Qed.
End Qz154d.

Module Qz154e.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import Qz1435 Qzd65 Qz9fd Qzc2d Qz9f7 Qz67b Qz183 Qz162 Qz46 Qzd64 Qzd63 Qz889 Qzc30 Qz6b3 Qzd66 Qz6b0 Qz6b5 Qzd76 Qzd6a Qzdb Qz17 Qz1d Qz7e Qz19d Qz1a3 Qz50 Qz2ff Qz1 Qz4b Qz3 Qz5 Qz2f5 Qz942 Qz992.
Import Qz149f.
Open Scope N_scope.
Local Abbreviation union_body := (function_body guestFn_htab_union_into).
Import Qz66d Qzd75 Qzd82 Qz993 Qzd74.
Local Abbreviation setter:=(function_body guestFn_htab_set).
Import Qz14eb Qzdfa Qz994 Qz143f.
Import SourceSemantics.
Import Qz14f8 Qze63 Qz1440 Qz14fa Qzcfa Qz9b7 Qzd0d Qzd19 Qz60f Qz436 Qz9e3 Qz22 Qz9ff.
Local Abbreviation index_body:=(function_body guestFn_idx_start_account).
Import Qz437 Qz14fb Qz14fc Qz13e6 Qz1458 Qz9b7.
Import Qz14a0 Qz148e Qz1503 Qz1501 Qz1504 Qz890 Qzaea Qz13e5 Qz5f7 Qz5f5 Qz5f6 Qz9dc Qzd74 Qz60f Qz2f5 Qzb06 Qz51 Qz99a.
Import Qz150b Qz148f Qz146a.
Import Qz146b Qz1512 Qz14a5 Qzd62 Qz1509 Qz65a Qz14ff Qz14fe Qz14fd Qz146d Qz1437 Qz1500.
Import alignment.

Import Qz1521 Qz153d Qz1548 Qz14f0 Qz154d Qz154c Qzefa Qz1444 Qz151e Qz9ec Qz14e3 Qz14be Qz14f2 Qz14d5 Qz14f3 Qz14e9 Qz151c Qz50.

Definition withdrawal_scan_regions segments records zones bs tx buf cell:=
catalog_protected_region segments records zones bs 80 /\
catalog_protected_region segments records zones tx 72 /\
catalog_protected_region segments records zones cell 8 /\
catalog_protected_region segments records zones buf 64 /\
catalog_protected_region segments records zones (block_key_address bs) 52.

Lemma withdrawal_scan_regions_grow hp segments records zones more rs zs bs tx buf cell:
directory_growth hp segments records zones more rs zs ->
w2n bs+80<=w2n hp ->w2n tx+72<=w2n hp ->w2n cell+8<=w2n hp ->
w2n buf+64<=w2n hp ->w2n(block_key_address bs)+52<=w2n hp ->
withdrawal_scan_regions segments records zones bs tx buf cell ->
withdrawal_scan_regions more rs zs bs tx buf cell.
Proof.
intros Grow Bs Tx Cell Buf Code (B & T & C & S & K).
unfold withdrawal_scan_regions in *;repeat first[solve[eapply catalog_protected_region_after_growth;eassumption]|apply conj].
Qed.

Definition withdrawal_scan_catalog {F}(s:state 64 F)bs pl rows n bo arr tx log buf cell directory floor:=
let builder:=BuilderKeyBuffer buf in
exists hp segments records zones,
catalog_directory s hp directory segments records zones /\
catalog_table_snapshot s hp bs pl rows n bo arr tx log builder segments records zones /\
separated_builder_index s bs pl rows n bo arr tx log builder buf segments records zones /\
catalog_address_floor directory records zones floor /\floor<=w2n hp /\
withdrawal_scan_regions segments records zones bs tx buf cell.

Lemma withdrawal_scan_catalog_frame {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell directory floor:
state_frame t=state_frame s ->withdrawal_scan_catalog s bs pl rows n bo arr tx log buf cell directory floor ->
withdrawal_scan_catalog t bs pl rows n bo arr tx log buf cell directory floor.
Proof.
intros Frame(hp & segments & records & zones & Dir & Snap & Ix & Floor & Bound & Regions).
exists hp,segments,records,zones;split.
- exact(catalog_directory_same_frame s t hp directory segments records zones Frame Dir).
- split.
+ change(catalog_table_snapshot(state_frame t)hp bs pl rows n bo arr tx log (BuilderKeyBuffer buf)segments records zones).
rewrite Frame;exact Snap.
+ split;[|exact(conj Floor(conj Bound Regions))].
exact(separated_builder_index_same_frame s t bs pl rows n bo arr tx log (BuilderKeyBuffer buf)buf segments records zones Frame Ix).
Qed.
End Qz154e.

Module Qz154f.
Import Base Classical.
Import words.
Import lemmas.
Import panSem.
Import Qz14e6 Qz14e7 Qz14be Qz1428 Qz681 Qz67a Qz186 Qz5c5 Qz17c Qz680 Qz183 Qz162 Qz67b Qz13de Qz46 Qzdb Qz1 Qz67d Qz1431.

Open Scope N_scope.

Lemma directory_index_layout {F}(s:state 64 F)hp tab segments records:
builder_index s hp tab 20 24 segments(fun _ p=>records p) ->
exists keys nodes order pos cap,
insertion_table_layout s tab keys nodes order pos 20 24 cap /\
w2n order+(cap+1)*8<=w2n hp /\2<=cap /\
gas_cell s tab 80=Word(n2w cap) /\separated_segments segments tab 24 keys nodes order cap.
Proof.
intros [Empty|(Full & Rows)].
- destruct Empty as(ks & ns & ord & half & Layout & Head & _ & Min & _ & _ & _ & End & Sep).
exists ks,ns,ord,(n2w 0),(2*half).
split;[exact Layout|split;[exact End|split;[lia|split;[|exact Sep]]]].
exact(proj2(Head 80 _ ltac:(auto))).
- destruct Full as(ks & ns & ord & half & pos & next & Sep & ((Layout & Head) & _) & _ & _ & Min & _ & _ & _ & End).
exists ks,ns,ord,pos,(2*half).
split;[exact Layout|split;[exact End|split;[lia|split;[|exact Sep]]]].
exact(proj2(Head 80 _ ltac:(auto))).
Qed.

Theorem directory_read_piece_origin {F}(s t:state 64 F)hp top tab segments more records zones:
catalog_directory s hp tab segments records zones ->
(forall b len,directory_read_piece s hp tab segments records zones b len ->
forall a,contained_word b len a ->memory t a=memory s a) ->
forall b len,directory_read_piece t top tab more records zones b len ->
directory_read_piece s hp tab segments records zones b len.
Proof.
intros Dir Keep b len [Table|[Record|(ad & kind & R & Slot & ->)]];[left|right;now left|right;right].
- pose proof Dir as(_ & _ & _ & _ & Index & _).
destruct(directory_index_layout s hp tab segments records Index)
as(ks & ns & ord & pos & cap & Layout & End & Min & Cap & Sep).
assert(HeadPiece:directory_read_piece s hp tab segments records zones tab 88).
{ left;exists ks,ns,ord,pos,cap;exact(conj Layout(conj End(conj Min(conj Cap(conj Sep (or_introl(conj eq_refl eq_refl))))))). }
assert(Header:forall off,off<=80 ->gas_cell t tab off=gas_cell s tab off).
{ intros off Off;unfold gas_cell;apply(Keep tab 88 HeadPiece);unfold contained_word.
pose proof(directory_piece_bounds s hp tab segments records zones Dir tab 88 HeadPiece)as(_ & _ & Fit).
rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia. }
destruct Table as(ks' & ns' & ord' & pos' & cap' & Layout' & End' & _ & Cap' & _ & Piece).
pose proof Layout as(_ & _ & _ & _ & _ & _ & _ & (_ & Keys) & (_ & Nodes) & _ & (_ & Order)).
destruct Layout' as(_ & _ & _ & _ & _ & _ & _ & (_ & Keys') & (_ & Nodes') & _ & (_ & Order')).
rewrite (Header 32) in Keys' by lia.
rewrite (Header 40) in Nodes' by lia.
rewrite (Header 48) in Order' by lia.
rewrite (Header 80) in Cap' by lia.
rewrite Keys in Keys';injection Keys' as <-.
rewrite Nodes in Nodes';injection Nodes' as <-.
rewrite Order in Order';injection Order' as <-.
rewrite Cap in Cap';injection Cap' as CapEq.
assert(CapFit:cap<dimword 64)by(pose proof(w2n_lt hp);lia).
assert(CapFit':cap'<dimword 64)by(pose proof(w2n_lt top);lia).
rewrite !N.mod_small in CapEq by lia;subst cap'.
exists ks,ns,ord,pos,cap;exact(conj Layout(conj End(conj Min(conj Cap(conj Sep Piece))))).
- exists ad,kind;split;[exact R|split;[|reflexivity]].
assert(Piece:directory_read_piece s hp tab segments records zones ad 40)by(right;left;auto).
unfold gas_cell in *;rewrite <-(Keep ad 40 Piece (ad+n2w(account_list_offset kind))%w).
+ exact Slot.
+ assert(Off:account_list_offset kind<=32)by(destruct kind;cbn;lia).
pose proof(directory_piece_bounds s hp tab segments records zones Dir ad 40 Piece)as(_ & _ & Fit).
unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
Qed.
End Qz154f.

Module Qz1550.
Import Base Classical.
Import words.
Import finite_map.
Import panSem.
Import Qz154f Qz14e7 Qz14be Qz9fd Qz67b Qz9f7 Qz13e7 Qzefa Qz1444.

Open Scope N_scope.

Definition catalog_reads_before {F}(s:state 64 F)hp directory segments records zones ceiling :=
(forall b len,directory_read_piece s hp directory segments records zones b len ->w2n b+len<=ceiling) /\
(forall item,FLOOKUP(globals s)(builder_index_name false)=Some(ValWord(table_address item)) ->
instance_ready s hp item ->forall b len,instance_segments item b len ->w2n b+len<=ceiling).

Lemma catalog_reads_before_frontier {F}(s:state 64 F)hp directory segments records zones ceiling:
catalog_directory s hp directory segments records zones ->w2n hp<=ceiling ->
catalog_reads_before s hp directory segments records zones ceiling.
Proof.
intros Dir Bound;split.
- intros b len Piece;pose proof(directory_piece_bounds s hp directory segments records zones Dir b len Piece)as(_ & _ & End);lia.
- intros item _ (Floor & Width & Stride & Contents) b len Piece.
pose proof(table_contents_segments _ _ _ _ _ _ Contents Floor Stride b len Piece)as(_ & _ & End);lia.
Qed.

Lemma catalog_reads_before_frame {F}(s t:state 64 F)hp top directory segments more records zones ceiling index:
catalog_directory s hp directory segments records zones ->
catalog_reads_before s hp directory segments records zones ceiling ->
(forall b len,directory_read_piece s hp directory segments records zones b len ->
forall a,contained_word b len a ->memory t a=memory s a) ->
FLOOKUP(globals s)(builder_index_name false)=Some(ValWord(table_address index)) ->
FLOOKUP(globals t)(builder_index_name false)=FLOOKUP(globals s)(builder_index_name false) ->
instance_ready s hp index ->instance_ready t top index ->
catalog_reads_before t top directory more records zones ceiling.
Proof.
intros Dir (Directory & Index) Keep Global Same Old New;split.
- intros b len Piece;apply Directory.
exact(directory_read_piece_origin s t hp top directory segments more records zones Dir Keep b len Piece).
- intros item Name Ready b len Piece.
assert(At:table_address item=table_address index).
{ rewrite Same,Global in Name;now injection Name. }
pose proof(reusable_address_unique t top top item index
(fresh_instance_is_reusable t top item Ready)(fresh_instance_is_reusable t top index New)At)as ->.
exact(Index index Global Old b len Piece).
Qed.
End Qz1550.

Module Qz1551.
Import Base Classical.
Import words.
Import panSem.
Import Qz1550 Qz154e Qz14f2 Qz14e9 Qz14be Qz151c Qzd62 Qz162 Qz50 Qz14e3 Qz151e.

Open Scope N_scope.

Definition withdrawal_catalog_before {F}(s:state 64 F)bs pl rows n bo arr tx log buf cell directory floor ceiling:=
let builder:=BuilderKeyBuffer buf in
exists hp segments records zones,
catalog_directory s hp directory segments records zones /\
catalog_table_snapshot s hp bs pl rows n bo arr tx log builder segments records zones /\
separated_builder_index s bs pl rows n bo arr tx log builder buf segments records zones /\
catalog_address_floor directory records zones floor /\floor<=w2n hp /\
withdrawal_scan_regions segments records zones bs tx buf cell /\
catalog_reads_before s hp directory segments records zones ceiling.

Lemma withdrawal_catalog_before_forget {F}(s:state 64 F)bs pl rows n bo arr tx log buf cell directory floor ceiling:
withdrawal_catalog_before s bs pl rows n bo arr tx log buf cell directory floor ceiling ->
withdrawal_scan_catalog s bs pl rows n bo arr tx log buf cell directory floor.
Proof.
intros(hp & segments & records & zones & Dir & Snap & Ix & Floor & Bound & Regions & _).
exists hp,segments,records,zones;exact(conj Dir(conj Snap(conj Ix(conj Floor(conj Bound Regions))))).
Qed.

Lemma withdrawal_catalog_before_seed {F}(s:state 64 F)hp bs pl rows n bo arr tx log buf cell directory floor ceiling:
withdrawal_scan_catalog s bs pl rows n bo arr tx log buf cell directory floor ->
heap_ptr_at s hp ->w2n hp<=ceiling ->
withdrawal_catalog_before s bs pl rows n bo arr tx log buf cell directory floor ceiling.
Proof.
intros(h & segments & records & zones & Dir & Snap & Ix & Floor & Bound & Regions) Hp End.
pose proof(proj1 Dir)as H;unfold heap_ptr_at in H,Hp;rewrite Hp in H;injection H as <-.
exists hp,segments,records,zones.
exact(conj Dir(conj Snap(conj Ix(conj Floor(conj Bound(conj Regions
(catalog_reads_before_frontier s hp directory segments records zones ceiling Dir End))))))).
Qed.

Lemma withdrawal_catalog_before_same_frame {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell directory floor ceiling:
state_frame t=state_frame s ->
withdrawal_catalog_before s bs pl rows n bo arr tx log buf cell directory floor ceiling ->
withdrawal_catalog_before t bs pl rows n bo arr tx log buf cell directory floor ceiling.
Proof.
intros Same (hp & segments & records & zones & Dir & Snap & Ix & Floor & Bound & Regions & Reads).
exists hp,segments,records,zones;split.
- exact(catalog_directory_same_frame s t hp directory segments records zones Same Dir).
- split.
+ change(catalog_table_snapshot(state_frame t)hp bs pl rows n bo arr tx log (BuilderKeyBuffer buf)segments records zones).
now rewrite Same.
+ split.
* exact(separated_builder_index_same_frame s t bs pl rows n bo arr tx log (BuilderKeyBuffer buf)buf segments records zones Same Ix).
* split;[exact Floor|split;[exact Bound|split;[exact Regions|]]].
change(catalog_reads_before(state_frame t)hp directory segments records zones ceiling).
now rewrite Same.
Qed.
End Qz1551.

Module Qz1552.
Import Base Classical.
Import words.
Import panSem.
Import Qz1550 Qz154e Qz14f2 Qz14e9 Qz14be Qz151c Qzd62 Qz162 Qz50 Qz14e3 Qz151e.

Open Scope N_scope.

Import finite_map.
Import Qz13e7 Qz1441 Qz14f1.
Import Qz1551 Qz151c Qz14f2 Qzd6c Qzf0b Qzd77 Qz889 Qzc30 Qz6b0 Qz9fd Qzc2d Qz162 Qz4b Qzd64 Qzd63 Qz67b Qzeb7 Qz6b5 Qzdb.
Definition runtime_catalog_before {F}(s:state 64 F)bs pl rows n bo arr tx log buf cell directory floor ceiling:Prop:=
let builder:=BuilderKeyBuffer buf in
let regular:=plus_tx_record(withdrawal_block_regions bs pl rows n log bo arr builder tx)tx in
exists hp segments records zones old fresh index,
heap_ptr_at s hp /\catalog_directory s hp directory segments records zones /\
List.Forall2(represents_block_row s bs)(block_rows++[account_index_table])old /\
List.Forall2(represents_block_row s tx)tx_rows fresh /\
reusable_instance_group s hp regular(old++fresh) /\
(forall r,List.In r(old++fresh) ->
(List.In r old \/exists i,List.In i [8;24;40;56] /\gas_cell s tx i=Word(table_address r)) ->instance_ready s hp r) /\
(forall r,List.In r(old++fresh) ->catalog_separates_table segments records zones r) /\
FLOOKUP(globals s)(builder_index_name false)=Some(ValWord(table_address index)) /\
table_bytes index=28 /\w2n arr+128<=w2n(table_address index) /\instance_ready s hp index /\
apart_from(builder_protected_segments bs tx(old++fresh))index /\apart_from(fun b len=>b=buf /\len=64)index /\
catalog_separates_table segments records zones index /\catalog_address_floor directory records zones floor /\floor<=w2n hp /\
withdrawal_scan_regions segments records zones bs tx buf cell /\catalog_reads_before s hp directory segments records zones ceiling.
Theorem seed_runtime_catalog_before {F}(s:state 64 F)bs pl rows n bo arr tx log buf cell directory floor ceiling:
withdrawal_catalog_before s bs pl rows n bo arr tx log buf cell directory floor ceiling ->
runtime_catalog_before s bs pl rows n bo arr tx log buf cell directory floor ceiling.
Proof.
intros(hp & segments & records & zones & Dir & (old & fresh & B & T & Group & Sep) & Ix & Floor & Bound & Regions & Reads).
pose proof Dir as(Ptr & _).
destruct(Ix hp old fresh Ptr B T Group)as(index & Name & Width & Order & Ready & Apart & Scratch & SepIndex).
exists hp,segments,records,zones,old,fresh,index.
split;[exact Ptr|split;[exact Dir|split;[exact B|split;[exact T|split;[exact(seed_runtime_group s hp _ _ Group)|]]]]].
split;[intros r In _;exact(proj1(proj1 Group r In))|].
exact(conj Sep(conj Name(conj Width(conj Order(conj Ready(conj Apart(conj Scratch(conj SepIndex(conj Floor(conj Bound(conj Regions Reads))))))))))).
Qed.
End Qz1552.

Module Qz1553.
Import Qzd62.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Qzd6b Qzdb Qz3 Qz1 Qzd5c Qz46 Qzd57 Qzdd9 Qz11fa Qz17 Qz2ff Qzd63 Qzf17 Qz50 Qz7e Qzddf Qzd6c Qz5 Qz67b Qz162 Qz4b.

Open Scope N_scope.

Import Qzdea Qzc30 Qz6b5 Qzd66 Qz6b3 Qzd60 Qz889 Qz9f7 Qzf0b.
Import Qzefa Qz6b0 Qz9fa.
Lemma reusable_bound_rows_agree {F}(s:state 64 F)hp top base specs xs ys:
List.Forall2(represents_block_row s base)specs xs ->List.Forall2(represents_block_row s base)specs ys ->
(forall r,List.In r xs ->reusable_instance_ready s hp r) ->(forall r,List.In r ys ->reusable_instance_ready s top r) ->xs=ys.
Proof.
intros X;revert ys;induction X as[|spec r rest xs Bound X IH];intros ys Y Rx Ry;inversion Y;subst;[reflexivity|].
match goal with Other:represents_block_row s base spec ?peer|-_=>
assert(E:r=peer)by(apply(reusable_address_unique s hp top r peer
(Rx r (or_introl eq_refl))
(Ry peer (or_introl eq_refl)));
destruct Bound as((_ & A) & _);destruct Other as((_ & B) & _);congruence);subst peer end.
f_equal;apply IH;[assumption|intros q I;apply Rx;now right|intros q I;apply Ry;now right].
Qed.
Theorem reserved_tables_across_packet {F}(s t:state 64 F)bs tx msg fence first hp stop owns packet bytes:
runtime_tables_owning s bs tx msg fence first owns ->heap_ptr_at s hp ->heap_ptr_at t stop ->
aligned 3 stop ->w2n hp<=w2n stop<=w2n heap_limit ->w2n msg+176<=w2n packet ->
owns packet bytes ->FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") ->
FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts") ->memaddrs t=memaddrs s ->be t=be s ->
(forall a,w2n a+8<=w2n hp ->(w2n a+8<=w2n packet \/w2n packet+bytes<=w2n a) ->memory t a=memory s a) ->runtime_tables_owning t bs tx msg fence first owns.
Proof.
intros(h & old & fresh & warm & H & Ah & Hi & BsFit & TxFit & Floor & Top & First & Bs & Ts & Block & Tx & Warm & Gr & Unique & Bounds) Ptr Stop Al Span After Own BG TG Dom Byte Write.
unfold heap_ptr_at in Ptr,H;rewrite Ptr in H;injection H as <-.
assert(Keep:forall a,lookup_layout_cell bs tx msg ((old++fresh)++warm) a ->memory t a=memory s a).
{ intros a [B|[T|[Msg| (r & b & n & I & Seg & Cell)]]];apply Write;unfold contained_word in *;try lia;try(left;lia).
- destruct(proj1(proj1 Gr r I))as(Base & Width & Wide & Live).
destruct(reusable_table_contents_segments s hp _ _ _ _ Live Base Wide b n Seg)as(_ & _ & End);lia.
- pose proof(proj2(proj1 Gr r I)packet bytes b n Own Seg)as Ext;unfold segment_apart in Ext;destruct Ext;[right|left];lia. }
exists stop,old,fresh,warm.
split;[exact Stop|split;[exact Al|split;[lia|split;[exact BsFit|split;[exact TxFit|split;[exact Floor|split;[exact Top|split;[lia|]]]]]]]].
split;[rewrite BG;exact Bs|split;[rewrite TG;exact Ts|]].
split.
- apply(transfer_table_bindings s t bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x V;apply Keep;left;exact V]|exact Block].
intros row I;apply in_app_or in I as[I|[<-|[]]];[exact(planned_offsets _ _ block_rows_checked _ I)|reflexivity].
- split.
+ apply(transfer_table_bindings s t tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x V;apply Keep;right;left;exact V]|exact Tx].
intros row I;unfold tx_rows in I;cbn[List.In]in I;repeat destruct I as[<-|I];try contradiction;reflexivity || (vm_compute;discriminate).
+ split.
* apply(transfer_table_bindings s t msg _ _ 176 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x V;apply Keep;right;right;left;exact V]|exact Warm].
intros row [<-|[<-|[]]];vm_compute;discriminate.
* split;[|split;[exact Unique|intros b len O;specialize(Bounds b len O);lia]].
apply(runtime_group_data_frame s t hp stop _ _ Gr (proj1 Span) Dom Byte);intros r b len a I Seg Word.
apply Keep;right;right;right;exists r,b,len;auto.
Qed.
End Qz1553.

Module Qz1554.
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
Import Qz9ec Qz14f7 Qzd5c Qzd46 Qzdb Qz436.
Open Scope N_scope.

Import alignment.
Import Qz154e Qzd6a Qz14f2 Qz151c Qz1444 Qzefa Qz9fd Qzc2d Qzc30 Qz14f4 Qz1443 Qzd63 Qz889 Qz14f3 Qz14e3 Qzd5f Qzd64 Qz1433 Qz1441 Qz67b Qzcda Qz162.
Import Qzd6c Qz1552 Qzd6b.
Import Qz6b0 Qzdeb Qzdec Qzdee Qz1494 Qz9f7 Qz1 Qz1a3 Qz17 Qz5 Qz3 Qz19d Qz7e Qz183 Qzdb Qz39b Qz6af.
Import Qz13e7 Qz14e8 Qz14e7 Qzdea Qzf0b Qzd57 Qzdd9 Qz14be Qz6b5 Qzd66 Qz6b3 Qzd60 Qz1550 Qz14e9.
Import Qzd62.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Qzd6b Qzdb Qz3 Qz1 Qzd5c Qz46 Qzd57 Qzdd9 Qz11fa Qz17 Qz2ff Qzd63 Qzf17 Qz50 Qz7e Qzddf Qzd6c Qz5 Qz67b Qz162 Qz4b.

Open Scope N_scope.

Import Qzdea Qzc30 Qz6b5 Qzd66 Qz6b3 Qzd60 Qz889 Qz9f7 Qzf0b.
Import Qz1553 Qz14f1 Qz154f.
Definition runtime_catalog_apart_from_packet {F}(s:state 64 F)bs pl rows n bo arr tx log buf cell directory floor packet bytes:Prop:=
let builder:=BuilderKeyBuffer buf in
let regular:=plus_tx_record(withdrawal_block_regions bs pl rows n log bo arr builder tx)tx in
exists hp segments records zones old fresh index,
heap_ptr_at s hp /\catalog_directory s hp directory segments records zones /\
List.Forall2(represents_block_row s bs)(block_rows++[account_index_table])old /\
List.Forall2(represents_block_row s tx)tx_rows fresh /\
reusable_instance_group s hp regular(old++fresh) /\
(forall r,List.In r(old++fresh) ->
(List.In r old \/exists i,List.In i [8;24;40;56] /\gas_cell s tx i=Word(table_address r)) ->instance_ready s hp r) /\
(forall r,List.In r(old++fresh) ->catalog_separates_table segments records zones r) /\
FLOOKUP(globals s)(builder_index_name false)=Some(ValWord(table_address index)) /\
table_bytes index=28 /\w2n arr+128<=w2n(table_address index) /\instance_ready s hp index /\
apart_from(builder_protected_segments bs tx(old++fresh))index /\apart_from(fun b len=>b=buf /\len=64)index /\
catalog_separates_table segments records zones index /\catalog_address_floor directory records zones floor /\floor<=w2n hp /\
withdrawal_scan_regions segments records zones bs tx buf cell /\(forall b len,directory_read_piece s hp directory segments records zones b len ->segment_apart b len packet bytes) /\
(forall b len,instance_segments index b len ->segment_apart b len packet bytes).
Theorem separated_packet_frame_keeps_apart {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor hp top msg fence first owns packet bytes:
mapped s ->runtime_catalog_apart_from_packet s bs pl rows n bo arr tx log buf cell dir floor packet bytes ->
heap_ptr_at s hp ->heap_ptr_at t top ->w2n hp<=w2n top ->runtime_tables_owning s bs tx msg fence first owns ->
owns packet bytes ->w2n msg+176<=w2n packet ->
FLOOKUP(globals t)(strlit "bal_accounts")=FLOOKUP(globals s)(strlit "bal_accounts") ->
FLOOKUP(globals t)(builder_index_name false)=FLOOKUP(globals s)(builder_index_name false) ->
memaddrs t=memaddrs s ->be t=be s ->(forall a,w2n a+8<=w2n hp ->(w2n a+8<=w2n packet \/w2n packet+bytes<=w2n a) ->memory t a=memory s a) ->
runtime_catalog_apart_from_packet t bs pl rows n bo arr tx log buf cell dir floor packet bytes.
Proof.
intros M (h & parts & records & zones & old & fresh & index & H & Dir & B & T & Group & Strong & Sep & Name & Width & Start & Ready & Apart & Scratch & Safe & Floor & Bound & Regions & DirAway & IndexAway)
Ptr Stop Grow Tables Own Packet Accounts K Dom Byte Write.
unfold heap_ptr_at in H,Ptr;rewrite Ptr in H;injection H as <-.
set(reg:=plus_tx_record(withdrawal_block_regions bs pl rows n log bo arr(BuilderKeyBuffer buf)tx)tx)in *.
destruct Tables as(hh & os & fs & ws & Hh & Al & Max & Before & TxEnd & Fence & Msg & FF & _ & _ & Bo & Tx & Warm & Gr & ND & Bounds).
change(heap_ptr_at s hh)in Hh;unfold heap_ptr_at in Hh;rewrite Ptr in Hh;injection Hh as <-.
assert(Full:forall r,List.In r(os++fs) ->reusable_instance_ready s hp r /\apart_from owns r).
{ intros r I;apply(proj1 Gr);apply in_or_app;now left. }
assert(BoEq:old=os).
{ apply(reusable_bound_rows_agree s hp hp bs _ _ _ B Bo);intros r I;[apply(proj1(proj1 Group r (in_or_app _ _ _ (or_introl I))))|apply(proj1(Full r(in_or_app _ _ _ (or_introl I))))]. }
assert(TxEq:fresh=fs).
{ apply(reusable_bound_rows_agree s hp hp tx _ _ _ T Tx);intros r I;[apply(proj1(proj1 Group r (in_or_app _ _ _ (or_intror I))))|apply(proj1(Full r(in_or_app _ _ _ (or_intror I))))]. }
subst os fs.
assert(RowWords:forall r,List.In r(old++fresh) ->forall b len a,instance_segments r b len ->contained_word b len a ->memory t a=memory s a).
{ intros r I b len a Seg [L U];destruct(proj1 Group r I)as((Base & W & Wide & Live) & Far).
destruct(reusable_table_contents_segments s hp _ _ _ _ Live Base Wide b len Seg)as(_ & _ & End).
pose proof(proj2(Full r I)packet bytes b len Own Seg)as Away;apply Write;[lia|destruct Away;[right|left];lia]. }
assert(Parts:forall b len,directory_read_piece s hp dir parts records zones b len ->forall a,contained_word b len a ->memory t a=memory s a).
{ intros b len Piece a [L U];pose proof Dir as(_ & _ & _ & _ & _ & Cat).
pose proof(catalog_read_piece_floor s hp dir parts records zones floor Cat Floor b len Piece).
destruct(directory_piece_bounds s hp dir parts records zones Dir b len Piece)as(_ & _ & End);pose proof(DirAway b len Piece)as Far;apply Write;[lia|destruct Far;[left|right];lia]. }
assert(Ix:instance_ready t top index).
{ destruct Ready as(Base & W & Wide & Live);split;[exact Base|split;[exact W|split;[exact Wide|]]].
apply(table_contents_frame s t hp top _ _ _ (table_lanes index)_ Live Grow W eq_refl Dom Byte).
intros b len a Seg [L U];pose proof(IndexAway b len Seg)as Far;destruct(instance_span s hp index b len (conj Base(conj W(conj Wide Live)))Seg);apply Write;[lia|destruct Far;[left|right];lia]. }
pose proof(catalog_directory_piece_frame s t hp top dir parts parts records zones Dir M Dom Byte Stop Grow(or_introl eq_refl)Accounts Parts)as Dt.
exists top,parts,records,zones,old,fresh,index;split;[exact Stop|split;[exact Dt|]].
split.
+ apply(transfer_table_bindings s t bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros a [L U];apply Write;[lia|left;lia]]|exact B].
intros spec I;apply in_app_or in I as[I|[<-|[]]];[exact(planned_offsets _ _ block_rows_checked _ I)|reflexivity].
+ split.
* apply(transfer_table_bindings s t tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros a [L U];apply Write;[lia|left;lia]]|exact T].
intros spec I;unfold tx_rows in I;cbn[List.In]in I;repeat destruct I as[<-|I];try contradiction;reflexivity || (vm_compute;discriminate).
* split;[exact(runtime_group_data_frame s t hp top reg _ Group Grow Dom Byte (fun r b len a I=>RowWords r I b len a))|split].
-- intros r I Case;assert(Pre:List.In r old \/exists i,List.In i [8;24;40;56] /\gas_cell s tx i=Word(table_address r)).
{ destruct Case as[Old|(i & Off & Slot)];[now left|right;exists i;split;[exact Off|]].
unfold gas_cell in *;rewrite <-Slot;symmetry;apply Write;[idtac|left];destruct Off as[<-|[<-|[<-|[<-|[]]]]];rewrite w2n_add,w2n_n2w;change(dimword 64)with 18446744073709551616 in *;pose proof(w2n_lt hp);change(dimword 64)with 18446744073709551616 in *;repeat rewrite N.mod_small by lia;lia. }
destruct(Strong r I Pre)as(Base & W & Wide & Live);split;[exact Base|split;[exact W|split;[exact Wide|]]].
apply(table_contents_frame s t hp top _ _ _ (table_lanes r)_ Live Grow W eq_refl Dom Byte);exact(RowWords r I).
-- split;[exact Sep|split;[now rewrite K|split;[exact Width|split;[exact Start|split;[exact Ix|split;[exact Apart|split;[exact Scratch|split;[exact Safe|split;[exact Floor|split;[lia|split;[exact Regions|]]]]]]]]]]].
split;[intros b len Q;apply DirAway;exact(directory_read_piece_origin s t hp top dir parts parts records zones Dir Parts b len Q)|exact IndexAway].
Qed.



Theorem separated_packet_frame_keeps_runtime_catalog {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor hp top msg fence first owns packet bytes:
mapped s ->runtime_catalog_apart_from_packet s bs pl rows n bo arr tx log buf cell dir floor packet bytes ->
heap_ptr_at s hp ->heap_ptr_at t top ->w2n hp<=w2n top ->runtime_tables_owning s bs tx msg fence first owns ->
owns packet bytes ->w2n msg+176<=w2n packet ->
FLOOKUP(globals t)(strlit "bal_accounts")=FLOOKUP(globals s)(strlit "bal_accounts") ->
FLOOKUP(globals t)(builder_index_name false)=FLOOKUP(globals s)(builder_index_name false) ->
memaddrs t=memaddrs s ->be t=be s ->(forall a,w2n a+8<=w2n hp ->(w2n a+8<=w2n packet \/w2n packet+bytes<=w2n a) ->memory t a=memory s a) ->
runtime_catalog_before t bs pl rows n bo arr tx log buf cell dir floor(w2n top).
Proof.
intros M C H T Grow Tables Owned After Names Index Dom Byte Write.
destruct(separated_packet_frame_keeps_apart s t bs pl rows n bo arr tx log buf cell dir floor hp top msg fence first owns packet bytes
M C H T Grow Tables Owned After Names Index Dom Byte Write)
as(h & parts & records & zones & old & fresh & index & Ptr & Dir & B & Tr & G & Strong & Sep & Name & Width & Start & Ready & Apart & Scratch & Safe & Floor & Bound & Regions & Gap).
unfold heap_ptr_at in Ptr,T;rewrite T in Ptr;injection Ptr as <-.
exists top,parts,records,zones,old,fresh,index;do 17(split;[assumption|]).
exact(catalog_reads_before_frontier t top dir parts records zones(w2n top)Dir(N.le_refl _)).
Qed.

Lemma bounded_catalog_apart_from_packet {F}(s:state 64 F)bs pl rows n bo arr tx log buf cell dir floor ceiling packet bytes:
runtime_catalog_before s bs pl rows n bo arr tx log buf cell dir floor ceiling ->ceiling<=w2n packet ->
runtime_catalog_apart_from_packet s bs pl rows n bo arr tx log buf cell dir floor packet bytes.
Proof.
intros(h & parts & records & zones & old & fresh & index & H & D & B & T & G & Strong & Sep & Name & Width & Start & Ready & Apart & Scratch & Safe & Floor & Bound & Regions & Reads) L.
exists h,parts,records,zones,old,fresh,index.
do 17 (split;[assumption|]).
split;intros b len Piece;left;[pose proof(proj1 Reads b len Piece)|pose proof(proj2 Reads index Name Ready b len Piece)];lia.
Qed.
End Qz1554.

Module Qz1555.
Import Qzd62.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Qzd74 Qzd75 Qzd5c Qzd57 Qzdd9 Qzd6a Qzd60 Qzd66 Qz6b3 Qz6b5 Qz889 Qz4b Qz162 Qz46 Qzd63 Qzd64 Qz67b Qzdb Qz183.
Open Scope N_scope.
Lemma active_withdrawal_journal_frame {F}(s t:state 64 F)pl rows n bo arr idx w builder hp next:
let bs:=w_bs w in let tx:=w_ts w in let log:=w_log w in
active_block_transaction_tables s bs pl rows n bo arr tx log builder ->withdrawal_tables s bo arr idx w ->
heap_ptr_at s hp ->heap_ptr_at t next ->aligned 3 next ->w2n hp<=w2n next<=w2n heap_limit ->
withdrawal_global_frame s t ->memaddrs t=memaddrs s ->be t=be s ->journal_older_frame s t hp log ->
active_block_transaction_tables t bs pl rows n bo arr tx log builder.
Proof.
intros bs tx log (h & old & fresh & Ptr & A & Hi & BsFit & TxFit & Bs & Ts & Block & Tx & Unique & Gr & Bounds)
State H Ht Al Span Gl D B W;unfold heap_ptr_at in Ptr;rewrite H in Ptr;injection Ptr as <-.
pose proof State as(hp0 & a & d & e & Ph & _ & _ & _ & _ & _ & _ & _ & _ & _ & Past & Gap & Fit & _ & Bgap & Bt & Lr & Lw & Ls & End & _ & _ & _ & _ & _ & _ & Sep & Rest).
assert(SepB:=Sep log journal_bytes(or_intror(conj eq_refl eq_refl))).
exists next,old,fresh;split;[exact Ht|split;[exact Al|split;[exact(proj2 Span)|split;[exact BsFit|split;[lia|]]]]].
split;[rewrite(Gl(strlit "bs") ltac:(cbn;auto 8));exact Bs|split;[rewrite(Gl(strlit "ts") ltac:(cbn;auto 8));exact Ts|split]].
- apply(transfer_table_bindings s t bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact D|intros x [Lo E];apply W;[lia|destruct SepB;unfold bs in *;lia]]|exact Block].
intros r I;apply in_app_or in I as[I|[<-|[]]];[exact(planned_offsets _ _ block_rows_checked _ I)|reflexivity].
- split.
+ apply(transfer_table_bindings s t tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact D|intros x [Lo E];apply W;unfold tx,log in *;lia]|exact Tx].
intros r I;unfold tx_rows in I;cbn[List.In]in I;repeat destruct I as[<-|I];try contradiction;reflexivity || (vm_compute;discriminate).
+ split;[exact Unique|split;[|intros b len O;specialize(Bounds b len O);lia]].
apply(group_older_frame s t hp next _ _ Gr (proj1 Span) D B);intros x Earlier Apart;apply(W x Earlier).
apply(Apart log journal_bytes);left;unfold withdrawal_block_regions;right;right;right;left;right;auto.
Qed.
End Qz1555.

Module Qz1556.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz7e Qz1d Qz17 Qz993 Qz6af Qz6b0 Qz681 Qz52c Qz162 Qz4b Qz50 Qz183 Qz1 Qz67b Qz67d Qz46 Qzdb.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qz655 Qz5c5 Qz525 Qz67a Qz5ce Qz64b Qz649 Qz5c4.
Import Qz17c Qz161 Qz972 Qz973 Qz4c Qz5c9 Qz5cd Qz5c7 Qz186 Qz562.
Import lemmas.
Import Qz684 Qz2a0 Qz3a7 Qz63 Qz163 Qz5c7.
Import panLang.
Import Qz994 Qz67d Qz66d Qz2f5 Qz974.
Import Parameters.
Import alignment.
Import Qz4d2 Qz4be Qz9b6 Qz9b7 Qz9b8 Qz4d1 Qz889.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import Qz9c3 Qz67b.
Import Qz9c4 Qz994 Qz67a Qz679.
Import Qz436 Qz9ed.
Import Qz9ef Qz9f0 Qz9ee Qz66e.
Import Qz9f1 Qz9f2.
Import Qz9f3 Qz9f5.
Import Qzcf4 Qzcf3 Qzcf6 Qzd00 Qzcff Qz996 Qz31c Qz60f Qz99a Qz6b7 Qz19d Qz1d Qz437.
Import Qzd01 Qzd55 Qzd5a Qzd24 Qzd27 Qz46.
Import Qzd5c Qzd59 Qzd57 Qzd6f Qzd71 Qz9b5 Qz6b0 Qz6af Qz889 Qz39b.
Import Qzd72 Qzc2d Qzd73 Qz9f7 Qz9fd.
Import Qzd74 Qzd60 Qzd54 Qz5d3 Qz2f5.
Import Qzd75 Qz66d.
Import Qzdd9.
Import Qzdda Qzddb Qzddf Qz2ff.
Import Qzde0 Qzde2 Qz8c Qz7f Qzdb.
Import Qzde3 Qz684 Qz7.
Import Qzde4 Qzd70 Qzde1 Qz464 Qz51 Qz60 Qza12.
Import Qzde5 Qzcfa Qz9b7 Qz9ff Qz1a3 Qz995.
Import Qz43d Qz31f Qz31a Qz319 Qz1ad Qzc77 Qzd0d Qzd19 Qzd52.
Import SourceSemantics.
Import Qz9e3.
Import Qzae9 Qz510.
Definition empty_account_family (f:mlstring):=existsb(fun g=>bool_decide(f=strlit g))["acct_empty";"acct_new";"alloc";"trap_with"].
Example empty_withdrawal_globals:forallb(fun k=>forallb(Qz2f5.entry_ok k empty_account_family)(functions guestAst)&&keeps_key k empty_account_family empty_sender_call)withdrawal_globals=true.
Proof. vm_compute;reflexivity. Qed.
Import Qz1555 Qzd6a.
Theorem withdrawal_empty_active {F}(start s t:state 64 F)bo arr idx w pl rows n builder:
mapped start ->base_addr start=n2w sourceBase ->reached Qz1d.entry_call start empty_sender_call s ->
withdrawal_tables s bo arr idx w ->active_block_transaction_tables s (w_bs w)pl rows n bo arr(w_ts w)(w_log w)builder ->evaluate(empty_sender_call,s)=(None,t) ->active_block_transaction_tables t (w_bs w)pl rows n bo arr(w_ts w)(w_log w)builder.
Proof.
intros M Base Site St Group Run;pose proof(path_mapped _ _ _ _ M Site)as Ms.
pose proof St as(hp & a & d & e & Hp & Al & Hi & Sk & J & Cap & Bs & Ts & Low & Key & Past & Gap & Fit & Floor & Bgap & Btend & Lr & Lw & Ls & End & _).
assert(Range:heap_in_range s).
{ exists hp;split;[exact Hp|unfold valid_heap_mark;change(w2n hp<=scratchStart)in Hi;assert(sourceBase<=w2n sponge_frontier)by(vm_compute;discriminate);split;[lia|exact(conj Hi Al)]]. }
destruct(heap_run_post Qz1d.entry_call start 0 (proj1 M) Base(source_release_marks start M Base)(empty_sender_call,s)Site eq_refl _ _ Run Logic.I (N.le_0_l _)Range)as(next & Pt & _ & Top & Align).
destruct(returning_local_call s t (Some(strlit "a"))(strlit "acct_empty")[]Run)as(pc & ls & rt & rv & z & (vs & Args & Look & Nz) & Body & Frame & L).
rewrite(proj1 Ms)in Look;destruct(tx_heap_env_sound(w2n hp)(strlit "acct_empty") eq_refl vs pc ls rt Look (dec_clock s) z _ Ms ltac:(exists hp;split;[exact Hp|lia]) Body)as(other & Pn & Size & Bound).
assert(Pt':heap_ptr_at t other)by(change(heap_ptr_at(state_frame t)other);rewrite Frame;exact Pn).
unfold heap_ptr_at in Pt';rewrite Pt in Pt';injection Pt' as <-.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
apply(active_withdrawal_journal_frame s t pl rows n bo arr idx w builder hp next Group St Hp Pt Align (conj Size Bound));try assumption.
- intros key In;pose proof empty_withdrawal_globals as All;rewrite forallb_forall in All;specialize(All key In);apply andb_true_iff in All as(OK & Check);exact(run_keeps_key _ _ OK (_,s)(proj1 Ms) Check _ _ Run).
- intros x Old _;apply(empty_sender_call_frame s t hp Ms Hp Hi Run);lia.
Qed.
End Qz1556.

Module Qz1557.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qz154e Qzd6a Qzd62 Qz1545 Qz14e8 Qz14e7 Qz151b Qz14d5 Qzde7 Qzd66 Qzd64 Qzd63 Qzc2d Qz9fd Qz67b Qz9f7 Qz14e9 Qz14be Qz13e7 Qz151c Qz17 Qz1d Qz5 Qz3 Qz7e Qz19d Qz2ff Qz1a3 Qz162 Qz4b Qz9c4 Qz1 Qz1550 Qz1551.
Open Scope N_scope.

Theorem active_catalog_older_frame_before {F}(s t:state 64 F)hp top bs pl rows n bo arr tx log buf cell directory floor ceiling:
let builder:=BuilderKeyBuffer buf in
mapped s ->active_block_transaction_tables s bs pl rows n bo arr tx log builder ->
withdrawal_catalog_before s bs pl rows n bo arr tx log buf cell directory floor ceiling ->
heap_ptr_at s hp ->heap_ptr_at t top ->aligned 3 top ->w2n hp<=w2n top<=w2n heap_limit ->
memaddrs t=memaddrs s ->be t=be s ->older_words s t hp ->
(forall k,List.In k [strlit "bs";strlit "ts";strlit "bal_accounts";builder_index_name false] ->
FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->
active_block_transaction_tables t bs pl rows n bo arr tx log builder /\
withdrawal_catalog_before t bs pl rows n bo arr tx log buf cell directory floor ceiling.
Proof.
intros builder M Group (h & parts & records & zones & Dir & Snap & Ix & Floor & Bound & Regions & Reads)
OldHp NewHp Align Span Dom Byte Words Names.
pose proof(proj1 Dir)as H;unfold heap_ptr_at in H,OldHp;rewrite OldHp in H;injection H as <-.
pose proof Group as(h & old & fresh & Ptr & _ & _ & BsEnd & TxEnd & _ & _ & _ & _ & _ & Gr & Range).
unfold heap_ptr_at in Ptr;rewrite OldHp in Ptr;injection Ptr as <-.
assert(Region:plus_tx_record(withdrawal_block_regions bs pl rows n log bo arr builder tx)tx bs 80)
by(left;left;auto).
pose proof(proj1(Range bs 80 Region))as BsLow.
assert(TxLow:88<=w2n tx).
{ exact(proj1(Range tx 72 ltac:(right;auto))). }
assert(HighWords:forall a,w2n bs<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory s a)
by(intros a L R;apply Words;lia).
assert(B:FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs"))
by(apply Names;left;reflexivity).
assert(T:FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts"))
by(apply Names;right;left;reflexivity).
assert(DirectoryKeep:forall b len,directory_read_piece s hp directory parts records zones b len ->
forall a,contained_word b len a ->memory t a=memory s a).
{ intros b len Part a (Lo & End).
destruct(directory_piece_bounds s hp directory parts records zones Dir b len Part)as(Begin & _ & Max).
apply Words;lia. }
assert(IndexName:FLOOKUP(globals t)(builder_index_name false)=FLOOKUP(globals s)(builder_index_name false))
by(apply Names;right;right;right;left;reflexivity).
split.
- exact(active_table_frame s t bs pl rows n bo arr tx log builder hp top Group OldHp NewHp Align Span B T Dom Byte HighWords).
- exists top,parts,records,zones;split.
+ refine(catalog_directory_piece_frame s t hp top directory parts parts records zones Dir M Dom Byte NewHp
(proj1 Span)(or_introl eq_refl) _ _).
* apply Names;right;right;left;reflexivity.
* exact DirectoryKeep.
+ split.
* refine(proj1(catalog_snapshot_after_growth s t hp top bs pl rows n bo arr tx log builder parts records zones parts records zones
Snap (directory_growth_refl _ _ _ _) (proj1 Span) ltac:(pose proof(w2n_lt hp);lia) ltac:(pose proof(w2n_lt hp);lia) Dom Byte _ _ _)).
-- split;[exact Dom|intros a (L & R);apply Words;lia].
-- split;[exact Dom|intros a (L & R);apply Words;lia].
-- intros xs ys X Y All r b len a Mem Seg (Lo & End).
destruct(proj1(proj1 All r Mem))as(Base & Width & Wide & Live).
destruct(table_contents_segments _ _ _ _ _ _ Live Base Wide b len Seg)as(Begin & _ & Max).
apply Words;lia.
* split.
-- exact(separated_index_older_frame s t bs pl rows n bo arr tx log builder hp top buf parts records zones
Group OldHp NewHp Align Span B T Dom Byte HighWords IndexName Ix).
-- split;[exact Floor|split;[lia|split;[exact Regions|]]].
destruct Snap as(os & fs & Block & Tx & Full & _).
destruct(Ix hp os fs OldHp Block Tx Full)as(index & Global & _ & _ & Ready & _).
apply(catalog_reads_before_frame s t hp top directory parts parts records zones ceiling index
Dir Reads DirectoryKeep Global IndexName Ready).
pose proof Ready as(Base & Width & Wide & Content).
split;[exact Base|split;[exact Width|split;[exact Wide|]]].
apply(table_contents_frame s t hp top _ _ _ (table_lanes index) _ Content
(proj1 Span) Width eq_refl Dom Byte).
intros b len a Seg (Lo & End).
destruct(table_contents_segments _ _ _ _ _ _ Content Base Wide b len Seg)as(Begin & _ & Max).
apply Words;lia.
Qed.

Theorem active_catalog_older_frame {F}(s t:state 64 F)hp top bs pl rows n bo arr tx log buf cell directory floor:
let builder:=BuilderKeyBuffer buf in
mapped s ->active_block_transaction_tables s bs pl rows n bo arr tx log builder ->
withdrawal_scan_catalog s bs pl rows n bo arr tx log buf cell directory floor ->
heap_ptr_at s hp ->heap_ptr_at t top ->aligned 3 top ->w2n hp<=w2n top<=w2n heap_limit ->
memaddrs t=memaddrs s ->be t=be s ->older_words s t hp ->
(forall k,List.In k [strlit "bs";strlit "ts";strlit "bal_accounts";builder_index_name false] ->
FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->
active_block_transaction_tables t bs pl rows n bo arr tx log builder /\
withdrawal_scan_catalog t bs pl rows n bo arr tx log buf cell directory floor.
Proof.
intros builder M Group Catalog OldHp NewHp Align Span Dom Byte Words Names.
pose proof(withdrawal_catalog_before_seed s hp bs pl rows n bo arr tx log buf cell directory floor
(w2n hp) Catalog OldHp (N.le_refl _))as Before.
destruct(active_catalog_older_frame_before s t hp top bs pl rows n bo arr tx log buf cell directory floor
(w2n hp) M Group Before OldHp NewHp Align Span Dom Byte Words Names)as(Updated & Bound).
exact(conj Updated(withdrawal_catalog_before_forget t bs pl rows n bo arr tx log buf cell directory floor _ Bound)).
Qed.

Import Qz510 Qz684 Qz43d Qz319 Qz31f Qz1ad Qzae9 Qz1556 Qz1471 Qz50 Qz436 Qz2f5 Qzde9.
Example empty_catalog_globals:
forallb(fun k=>forallb(Qz2f5.entry_ok k empty_account_family)(functions guestAst) &&
keeps_key k empty_account_family empty_sender_call)
[strlit "bs";strlit "ts";strlit "bal_accounts";builder_index_name false]=true.
Proof. vm_compute;reflexivity. Qed.

Theorem returning_empty_account_heap_frame {F}(start s t:state 64 F)hp:
mapped start ->base_addr start=n2w sourceBase ->reached Qz1d.entry_call start empty_sender_call s ->
heap_ptr_at s hp ->aligned 3 hp ->w2n hp<=w2n heap_limit ->w2n sponge_frontier<=w2n hp ->
evaluate(empty_sender_call,s)=(None,t) ->
exists top,table_heap_frame s t hp top /\
(forall k,List.In k [strlit "bs";strlit "ts";strlit "bal_accounts";builder_index_name false] ->
FLOOKUP(globals t)k=FLOOKUP(globals s)k).
Proof.
intros M B At Ptr A Limit Front Run.
pose proof(path_mapped _ _ _ _ M At)as Ms.
assert(Range:heap_in_range s).
{ exists hp;split;[exact Ptr|unfold valid_heap_mark;change(w2n hp<=scratchStart)in Limit;
assert(sourceBase<=w2n sponge_frontier)by(vm_compute;discriminate);split;[lia|exact(conj Limit A)]]. }
destruct(heap_run_post Qz1d.entry_call start 0 (proj1 M) B (source_release_marks start M B)
(empty_sender_call,s)At eq_refl _ _ Run Logic.I (N.le_0_l _)Range)as(next & P & _ & _ & Align).
destruct(returning_local_call s t (Some(strlit "a"))(strlit "acct_empty")_ Run)
as(pc & ls & rt & rv & z & (vs & Args & Look & Nz) & Body & Frame & L).
rewrite(proj1 Ms)in Look.
destruct(tx_heap_env_sound(w2n hp)(strlit "acct_empty") eq_refl vs pc ls rt Look (dec_clock s) z _ Ms
ltac:(exists hp;split;[exact Ptr|lia]) Body)as(other & Q & Size & Upper).
assert(Q':heap_ptr_at t other)by(change(heap_ptr_at(state_frame t)other);rewrite Frame;exact Q).
unfold heap_ptr_at in Q',P;rewrite Q' in P;injection P as <-.
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & Byte & _).

assert(Names:forall k,List.In k [strlit "bs";strlit "ts";strlit "bal_accounts";builder_index_name false] ->
FLOOKUP(globals t)k=FLOOKUP(globals s)k).
{ intros k In;pose proof empty_catalog_globals as Keys;rewrite List.forallb_forall in Keys;specialize(Keys k In).
apply Bool.andb_true_iff in Keys as(C & Key).
exact(run_keeps_key _ _ C (empty_sender_call,s)(proj1 Ms)Key _ _ Run). }
exists other;split;[|exact Names].
constructor;try assumption;try lia.
- apply Names;left;reflexivity.
- apply Names;right;left;reflexivity.
- intros a End;apply(empty_sender_call_frame s t hp Ms Ptr Limit Run);lia.
Qed.

Theorem returning_empty_account_catalog {F}(start s t:state 64 F)bs pl rows n bo arr tx log buf cell directory floor:
let builder:=BuilderKeyBuffer buf in
mapped start ->base_addr start=n2w sourceBase ->reached Qz1d.entry_call start empty_sender_call s ->
active_block_transaction_tables s bs pl rows n bo arr tx log builder ->
withdrawal_scan_catalog s bs pl rows n bo arr tx log buf cell directory floor ->
w2n sponge_frontier<=w2n bs ->evaluate(empty_sender_call,s)=(None,t) ->
active_block_transaction_tables t bs pl rows n bo arr tx log builder /\
withdrawal_scan_catalog t bs pl rows n bo arr tx log buf cell directory floor.
Proof.
intros builder M B At Group Catalog Front Run.
pose proof Group as(hp & old & fresh & Ptr & A & Limit & BsEnd & TxEnd & _).
destruct(returning_empty_account_heap_frame start s t hp M B At Ptr A Limit ltac:(lia) Run)
as(top & [Old New Align Span _ _ Domain Byte Keep] & Names).
exact(active_catalog_older_frame s t hp top bs pl rows n bo arr tx log buf cell directory floor
(path_mapped _ _ _ _ M At) Group Catalog Old New Align Span Domain Byte (fun a _ H=>Keep a H) Names).
Qed.
End Qz1557.

Module Qz1558.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz154e Qzd6a Qzd62 Qz1557 Qz13e7 Qz1000 Qzfec Qz9d3 Qz4d6 Qz5f Qz4b Qz2f8 Qz998 Qz797 Qz1c8 Qzee6 Qz17 Qz1d Qz5 Qz3 Qz7e Qz19d Qz2ff Qz1a3 Qz50 Qz162 Qz46 Qz1 Qz63 Qzdb Qz3a5 Qz2a3 Qz191 Qzd87 Qzdcf Qze73 Qz1551 Qz4d2 Qz321 Qzde7 Qzde9 Qz4be Qz4d5 Qzd88.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Example wrapper_catalog_globals:
forallb(fun k=>forallb(Qz2f5.entry_ok k in_alloc)(functions guestAst))
[strlit "bs";strlit "ts";strlit "bal_accounts";builder_index_name false]=true.
Proof. vm_compute;reflexivity. Qed.
End Qz1558.

Module Qz1559.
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
Import Qz3a5 Qzd88 Qzd87 Qz3a4 Qz4d6 Qz4b8 Qz4d5 Qzdcf Qz1000 Qz1558 Qz9d3 Qz4d2 Qz4be Qz191 Qz2a0 Qzca Qz1a2 Qz1c8 Qz162 Qzde9 Qz13e7 Qzd95 Qz9ff Qz2a3 Qz131 Qz6d3 Qzdb Qz797 Qz1 Qz2ff Qz46 Qz5f Qz4b Qz17 Qz1d Qz5 Qz3 Qz7e Qz19d Qz1a3 Qz50.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Lemma ordinary_route_result_path {F}(s t:state 64 F) packet msg:
code s=guest_table ->has_word s(strlit "out")packet ->has_word s(strlit "msg")msg ->
eval s route_guard=Some(ValWord(n2w 0)) ->
evaluate(route_site,s)=(Some(panSem.Return(ValWord packet)),t) ->
exists en mid frame post,
reached route_site s process_body en /\evaluate(process_body,en)=(Some(panSem.Return(ValWord frame)),mid) /\
state_frame en=state_frame s /\has_word en(strlit "msg")msg /\reached route_site s frame_results post /\state_frame post=state_frame mid /\
has_word post(strlit "out")packet /\evaluate(frame_results,post)=(Some(panSem.Return(ValWord packet)),t).
Proof.
intros C Out Msg Guard E;rewrite(proj2 wrapper_route)in E.
set(sel:=If route_guard create_branch process_call).
assert(Route:evaluate(sel,s)=evaluate(process_call,s)).
{ unfold sel;rewrite(evaluate_eqn(If _ _ _));cbn[evaluate_body];rewrite Guard;reflexivity. }
change(evaluate(Seq sel frame_results,s)=(Some(panSem.Return(ValWord packet)),t))in E.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate,Route in E.
destruct(evaluate(process_call,s))as[[r|] post]eqn:Call.
{ injection E as -> ->;exfalso;exact(falls_through_sound process_call eq_refl _ _ _ Call). }
rename E into Results.
destruct(assignment_call _ _ _ _ _ Call)as(vs & p & ls & rt & value & mid & Args & Look & Exec & ->).
assert(D:FLOOKUP guest_table(strlit "process_message")=Some([(strlit "msg",One)],(process_body,One)))
by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ C D Look)as ->.
set(en:=set_locals ls(dec_clock s))in *.
set(post:=set_var(strlit "frame")value(set_locals(locals s)mid))in *.
destruct(result_pointers post t _ Results)as(out & frame & Word & Fr).
assert(Ret:value=ValWord frame).
{ unfold post,has_word in Fr;cbn[set_var set_locals locals]in Fr;rewrite FLOOKUP_UPDATE in Fr;now injection Fr. }
subst value.
assert(Tick:clock s<>0)
by exact(assigned_call_clock _ _ _ _ _ Call).
assert(Left:reached route_site s sel s)
by(unfold sel;rewrite(proj2 wrapper_route);eapply reached_child;[apply reached_root|apply seq_left_run]).
assert(Enter:reached route_site s process_body en).
{ eapply reached_child;[eapply reached_child;[exact Left|exact(branch_run _ _ _ _ _ Guard)]|].
eapply(called_run _ _ _ _ process_body ls rt);exists vs;auto. }
assert(At:reached route_site s frame_results post).
{ rewrite(proj2 wrapper_route);eapply reached_child;[apply reached_root|].
exact(seq_right_run sel frame_results s post Route). }
assert(Bind:has_word post(strlit "out")packet).
{ unfold post,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Out. }
assert(Message:has_word en(strlit "msg")msg).
{ cbn [extra.OPT_MMAP eval]in Args;unfold has_word in Msg;rewrite Msg in Args;injection Args as <-.
unfold lookup_code in Look;rewrite C,D in Look;destruct(_ && _)%bool in Look;[|discriminate Look].
injection Look as LocalShape _;unfold en;rewrite <-LocalShape;reflexivity. }
exists en,mid,frame,post;exact(conj Enter(conj Exec(conj eq_refl(conj Message(conj At(conj eq_refl(conj Bind Results))))))).
Qed.

Theorem ordinary_wrapper_result_path {F}(s t:state 64 F) msg ptr packet:
code s=guest_table ->has_word s(strlit "msg")msg ->allocated_region s msg ->
gas_cell s msg 24=Word ptr ->sourceBase<=w2n ptr ->
evaluate(message_wrapper,s)=(Some(panSem.Return(ValWord packet)),t) ->
exists en mid frame post last stop,
reached message_wrapper s process_body en /\evaluate(process_body,en)=(Some(panSem.Return(ValWord frame)),mid) /\
reached message_wrapper s frame_results post /\state_frame post=state_frame mid /\
has_word post(strlit "out")packet /\evaluate(frame_results,post)=(Some(panSem.Return(ValWord packet)),last) /\
state_frame t=state_frame last /\has_word en(strlit "msg")msg /\w2n msg+176<=w2n packet /\
table_heap_frame s en packet stop /\w2n packet+96<=w2n stop /\
(forall key,List.In key [strlit "bs";strlit "ts";strlit "bal_accounts";builder_index_name false] ->
FLOOKUP(globals en)key=FLOOKUP(globals s)key).
Proof.
intros C Msg Region Cell Low Run.
destruct(checked_prefix_path _ _ _ _ (proj1 wrapper_route) _ _ _ _ _ (reached_root message_wrapper s) Run)
as(route & last & Path & Visit & Slots & E).
pose proof(caller_follows_spine _ _ _ _ _ Path)as Steps;change(follows_route out_path route_body s route_site route)in Steps.
destruct(output_prefix_target s route route_site msg ptr C Msg Region Cell Steps)as(_ & Arg & Read & out & Out & Fit).
assert(Ret:ValWord packet=ValWord out).
{ exact(returns_local_sound (strlit "out") route_site ltac:(vm_compute;reflexivity) route last _ out Out E). }
injection Ret as <-.
destruct(ordinary_route_result_path route last packet msg (path_code _ _ C _ _ Visit) Out Arg
(system_guard_on_return route last msg ptr _ Arg Read Low E) E)
as(en & mid & frame & post & Enter & Body & EnFrame & Message & At & Frame & Bind & Results).
destruct(caller_path_exit_frame _ _ _ _ _ Path _ _ E)as(z & Full & Final);rewrite Run in Full;injection Full as <-.
destruct(message_buffer_allocated s t (ValWord packet) C Run)as(base & V & Heap & _);injection V as <-.
destruct Region as(hp & fp & sp & Arena & Ordered & Room).
assert(Eq:hp=packet).
{ pose proof(proj1 Arena)as H;unfold heap_ptr_at in H;rewrite Heap in H;now injection H. }
subst hp.
destruct(output_prefix_heap s route route_site packet fp sp C Arena Ordered Steps)as(Ptrs & Order & Span & Keep).
set(stop:=heap_next packet(n2w 96))in *.
pose proof(reached_trans _ _ _ _ _ _ Visit Enter)as Full.
assert(Top:heap_ptr_at en stop)
by(change(heap_ptr_at(state_frame en) stop);rewrite EnFrame;exact(proj1 Ptrs)).
destruct Order as(_ & Max & _ & _ & _ & Align & _).
assert(Bound:w2n packet<=w2n stop<=w2n heap_limit)
by(change(w2n stop<=w2n heap_limit)in Max;lia).
assert(Keys:forall key,List.In key [strlit "bs";strlit "ts";strlit "bal_accounts";builder_index_name false] ->
FLOOKUP(globals en)key=FLOOKUP(globals s)key).
{ intros key In;pose proof wrapper_catalog_globals as Reflected;rewrite List.forallb_forall in Reflected.
change(FLOOKUP(globals(state_frame en))key=FLOOKUP(globals s)key);rewrite EnFrame.
exact(prefix_keeps_key key(Reflected key In) s route route_site packet fp sp C Arena Ordered Steps). }
assert(Layout:table_heap_frame s en packet stop).
{ constructor;try assumption.
- apply Keys;left;reflexivity.
- apply Keys;right;left;reflexivity.
- exact(reached_domain _ _ _ _ Full).
- exact(Qz797.reached_byte_order _ _ _ _ Full).
- intros a End;change(memory(state_frame en)a=memory s a);rewrite EnFrame;exact(Keep a End). }
exists en,mid,frame,post,last,stop.
refine(conj Full(conj Body(conj(reached_trans _ _ _ _ _ _ Visit At)
(conj Frame(conj Bind(conj Results(conj Final(conj Message(conj Room(conj Layout(conj Span Keys))))))))))).
Qed.
End Qz1559.

Module Qz155a.
Import Qzd63 Qzdfd Qzd6b Qz67b.
Import Qz9ff.
Import Qza15.
Import Qz60f Qzb33 Qz46 Qzb34 Qzb1e.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz7e Qz19d Qz191 Qz5f9 Qz2f5 Qz5da Qz5fa Qz5f8 Qz634 Qz630 Qz5f5 Qz3a5 Qz4b8 Qz1 Qz40a Qz5d9 Qz5db ProtectedGlobal Qz6b7 Qz5f6 Qz2f4.
Open Scope N_scope.

Import Parameters.
Import Qz99a Qz99b Qz99c Qz46c Qz5f2 Qz9b3 Qz8c Qz1a2 Qz7 Qz51 Qz7f Qz17.
Import Qz1a3 Qz516 Qz46b Qz9b4 Qz9bf Qz9c8 Qz4da Qz4d9 Qz4bf Qz4be Qz1d Qz19b Qz162 Qz4b Qz31f Qz316.
Import SourceSemantics.
Import Qz2ff Qz22 Qz43a Qz9cc Qz6b5 Qz6af Qz6b1 Qz6b0 Qz183 Qz655 Qz46 Qz431 Qz1d Qz973.
Import Qz9b5 Qz9c3 Qz681.
Local Opaque guestAst guest_table.
Import Qz9c4.
Import lemmas.
Import Qz437 Qzdb Qz1 Qz63 Qz7f Qz46 Qz9e6 Qz9e5.
Import Qz9ed Qz9e4 Qz46b Qz99b Qz9e2 Qz46c Qz792 Qza00 Qz384 Qz9a8 Qz431 Qz2ff Qz1a2 Qz194 Qz51.
Import Qza09 Qza0a Qza0b Qza02.
Import Qzb18 Qzb19.
Import Qzb35 Qzb1a.
Import Qzb36 Qzb37 Qzb51 Qzb93 Qzbd0 Qzb52 Qzb90 Qzb8f Qz7fa Qza14 Qz436.
Import Qzbd1 Qzbd4.
Import Qz31c Qzc6d Qzc76 Qzc77.
Import Qzc78 Qzca2 Qzca3 Qzc98 Qz2a0.
Import Qzca4 Qzcaa Qzca8 Qzcab Qz5ea Qz8c.
Import Qzcce Qzccf Qzc9a Qzc86 Qzc83 Qz248 Qz2c8 Qz511 Qz516 Qzc6c Qz5f Qz2f5.
Import Qzcd0 Qz1c7 Qza01.
Import Qzcd3 Qzcd2 Qz29d Qzcd6 Qzcdb.
Import Qzcdc Qzd24 Qzd25 Qzd26 Qzd27 Qzd28.
Import Qzd4a Qzd48 Qzd46 Qzd4b.
Import Qzd5c Qzd5d Qzce4 Qzce6 Qzce5 Qz50.
Import Qz9ec Qzc2f.
Import Qzd5e Qzc30 Qz9fd Qzced Qzcda Qzd5f Qzd54 Qzd57.
Import Qzc2d Qz889 Qzd60 Qz5c4.
Import Qz9f7 Qz66e Qz9fc Qz66d Qz67b.
Import alignment.
Import Qzd64 Qzd63 Qzd65 Qz993.
Import Qzd66 Qzd6a Qzd75 Qz6b3.
Import Qzd82.
Import Qzde6 Qz43d Qz31f Qz31a Qz319 Qz1ad Qzc77 Qzd0d Qzd19 Qz9e3 Qz9b7 Qzd18.
Import alignment.
Import Qzde7.
Import Qzd77.
Import Qzdea Qzd6c.
Import Qz1445 Qze1d Qze58 Qz1446.
Import Qz1455 Qz1454 Qz1453 Qz13d7 Qzcfa Qz1456 Qzf80.
Import Qz1458 Qz1459 Qz145a Qz13e6 Qz13e7.
Import Qz145c Qz13e5.
Import Qz145d.
Import Qz9dc Qz65a Qz5f6 Qz5f7 Qz9ff Qz63b Qz154.
Import Qz145e Qz145f Qz973 Qz972 Qze55 Qzefd Qz634 Qz63d Qz5f9 Qz9e5.
Import Qz1460 Qz5dd Qz78e Qz316.
Import Qz142b Qz142c Qz142f Qz1461 Qz1462 Qz1463 Qz1464 Qz1466 Qz142a Qzfe4 Qz39b.
Import Qz1467 Qz14b3 Qz63c.
Import Qz3a4 Qz3a3 Qz4c Qz3e Qz4d Qz29f Qz51.
Lemma result_copies_avoid {F} copies tail(s t:state 64 F) out a ret:
has_word s(strlit "out")out ->(forall d src,List.In(d,src)copies ->a<>(out+n2w d)%w) ->
evaluate(copy_fields copies tail,s)=(Some(panSem.Return ret),t) ->
exists u,evaluate(tail,u)=(Some(panSem.Return ret),t) /\code u=code s /\has_word u(strlit "out")out /\memory u a=memory s a.
Proof.
revert s;induction copies as[|[d src] tl IH];intros s O Away Run.
- exists s;auto.
- destruct(return_after_store _ _ _ _ _ _ Run)as(v & Write & Next).
destruct(stored_value _ _ _ _ Write)as(x & Read);destruct(scalar_load_word s _ x Read)as(w & ->).
destruct(stored_word _ _ _ _ _ _ (increment_eval s _ out (n2w d) O) Read Write)as(_ & _ & Keep).
pose proof(proj1(store_keeps_bindings _ _ _ _ Write))as Loc.
assert(Ov:has_word v(strlit "out")out)by(unfold has_word;rewrite Loc;exact O).
destruct(IH v Ov (fun d src I=>Away d src (or_intror I)) Next)as(u & E & C & U & Mem).
exists u;split;[exact E|split;[rewrite C;exact(evaluate_code_invariant _ _ _ _ Write)|split;[exact U|rewrite Mem;exact(Keep a(Away d src (or_introl eq_refl)))]]].
Qed.
Theorem frame_results_avoid {F}(s t:state 64 F)out a ret:
code s=guest_table ->has_word s(strlit "out")out ->
(forall i,i<96 ->a<>(out+n2w i)%w) ->
evaluate(frame_results,s)=(Some(panSem.Return ret),t) ->memory t a=memory s a.
Proof.
intros C O Away Run;rewrite(proj1 result_shape)in Run.
assert(Safe:forall d src,List.In(d,src)result_copies ->a<>(out+n2w d)%w).
{ intros d src I;apply Away;cbn[result_copies List.In]in I;repeat destruct I as[I|I];try contradiction;injection I as <- <-;lia. }
destruct(result_copies_avoid result_copies after_copies s t out a ret O Safe Run)as(x & E & Cx & Out & Kept).
rewrite(proj1(proj2 result_shape))in E.
destruct(returned_bind_state _ _ _ _ _ _ _ _ E)as(vs & b & ls & rt & value & mid & u & _ & Look & Body & Tail & ->).
assert(D:FLOOKUP guest_table(strlit "frame_state_gas_used")=Some([(strlit "e",One)],(function_body guestFn_frame_state_gas_used,One)))by(vm_compute;reflexivity).
assert(Code:code x=guest_table)by congruence.
pose proof(mapped_body _ _ _ _ _ _ _ _ _ Code D Look)as ->.
assert(M:memory mid=memory x).
{ exact(f_equal fst (@read_only_sound F (fun _=>false) ltac:(intros f H;discriminate H) (function_body guestFn_frame_state_gas_used) eq_refl
(set_locals ls(dec_clock x)) mid _ Code Body)). }
lazymatch type of Tail with evaluate(_,?st)=_=>set(entry:=st)in * end.
assert(Oe:has_word entry(strlit "out")out)by(unfold entry,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Out).
assert(Sep:forall i,List.In i [72;16;24;8;80;88] ->a<>(out+n2w i)%w).
{ intros i I;apply Away;repeat destruct I as[<-|I];try contradiction;lia. }
destruct(local_slots_sound _ _ _ (proj2(proj2 result_shape)) entry u _ out _ Oe Sep (or_intror(ex_intro _ ret eq_refl)) Tail)as(_ & W).
change(memory u a=memory s a);rewrite W;change(memory mid a=memory s a);now rewrite M.
Qed.
End Qz155a.

Module Qz155b.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qz1551 Qz1550 Qz154e Qz14e8 Qz14e7 Qz14be Qz14f2 Qz151c Qz14e9 Qz13e7 Qzeb7 Qz14f0 Qz1444 Qzd77 Qzd6b Qzd6a Qzd62 Qz9fd Qzd60 Qz9f7 Qz67b Qz162 Qzd66 Qzd64 Qzd63 Qz889 Qzc30 Qz6b5 Qz6b0 Qz1 Qzdb Qz5 Qz7e Qz19d Qz17 Qz1d.
Open Scope N_scope.

Theorem catalog_outside_message_region_frame {F}(s t:state 64 F) hp bs pl rows n bo arr tx log buf cell directory floor
msg fence first owns (packet protected:word64) (size bytes:N):
(forall b len,message_table_regions bs pl rows n bo arr tx log (BuilderKeyBuffer buf) fence first b len ->owns b len) ->
mapped s ->message_tables_owning s bs tx msg fence first owns ->
withdrawal_catalog_before s bs pl rows n bo arr tx log buf cell directory floor(w2n fence) ->
heap_ptr_at s hp ->heap_ptr_at t hp ->memaddrs t=memaddrs s ->be t=be s ->
FLOOKUP(globals t)(strlit "bal_accounts")=FLOOKUP(globals s)(strlit "bal_accounts") ->
FLOOKUP(globals t)(builder_index_name false)=FLOOKUP(globals s)(builder_index_name false) ->
owns protected bytes ->w2n fence<=w2n packet ->w2n protected<=w2n packet ->w2n packet+size<=w2n protected+bytes ->
(forall a,w2n a+8<=w2n hp ->(w2n a+8<=w2n packet \/w2n packet+size<=w2n a) ->memory t a=memory s a) ->
withdrawal_catalog_before t bs pl rows n bo arr tx log buf cell directory floor(w2n fence).
Proof.
intros Cover M Tables (h & parts & records & zones & Dir & Snap & Ix & Floor & Bound & Regions & Reads)
Ptr Top Domain Byte DirectoryName IndexName Protected PacketFloor PacketLow PacketHigh Keep.
pose proof(proj1 Dir)as H;unfold heap_ptr_at in H,Ptr;rewrite Ptr in H;injection H as <-.
destruct Tables as(h & os & fs & ws & Hw & _ & _ & BsEnd & TxEnd & LowMsg & HighMsg & FirstEnd & _ & _ & B & X & _ & All & _).
unfold heap_ptr_at in Hw;rewrite Ptr in Hw;injection Hw as <-.
destruct Snap as(old & fresh & Bo & Tx & Group & Sep).
assert(Full:instance_group s hp owns(os++fs)).
{ apply(same_table_members s hp owns ((os++fs)++ws));[intros r Mem;apply in_or_app;now left|exact All]. }
destruct(record_groups_agree s hp hp bs tx _ _ old fresh os fs _ _ Bo Tx Group B X Full)as(<- & <-).
assert(KeepTable:forall r b len a,List.In r(old++fresh) ->instance_segments r b len ->contained_word b len a ->
memory t a=memory s a).
{ intros r b len a Mem Seg (Lo & End).
destruct(proj1 Full r Mem)as((FloorT & Width & Stride & Contents) & Apart).
pose proof(table_contents_segments _ _ _ _ _ _ Contents FloorT Stride b len Seg)as(_ & _ & Cap).
pose proof(Apart protected bytes b len Protected Seg)as Outside.
apply Keep;[lia|destruct Outside;lia]. }
assert(BsFrame:table_bindings_frame s t bs 80).
{ split;[exact Domain|intros a (L & H);apply Keep;[lia|left;lia]]. }
assert(TxFrame:table_bindings_frame s t tx 72).
{ split;[exact Domain|intros a (L & H);apply Keep;[lia|left;lia]]. }
destruct(table_groups_data_frame s t hp hp bs pl rows n bo arr tx log (BuilderKeyBuffer buf) old fresh
Bo Tx Group (N.le_refl _) ltac:(pose proof(w2n_lt hp);lia) ltac:(pose proof(w2n_lt hp);lia)
Domain Byte BsFrame TxFrame KeepTable)as(AfterBlock & AfterTx & AfterGroup).
assert(DirectoryKeep:forall b len,directory_read_piece s hp directory parts records zones b len ->
forall a,contained_word b len a ->memory t a=memory s a).
{ intros b len D a (L & H);pose proof(proj1 Reads b len D).
apply Keep;[lia|left;lia]. }
destruct(Ix hp old fresh Ptr Bo Tx Group)as(item & Index & Width & Order & Ready & Apart & Scratch & Separated).
assert(IndexReady:instance_ready t hp item).
{ pose proof Ready as(B0 & W & Stride & Contents).
split;[exact B0|split;[exact W|split;[exact Stride|]]].
apply(table_contents_frame s t hp hp _ _ _ (table_lanes item) _ Contents (N.le_refl _) W eq_refl Domain Byte).
intros b len a S (L & H);pose proof(proj2 Reads item Index Ready b len S).
apply Keep;[lia|left;lia]. }
exists hp,parts,records,zones;split.
- exact(catalog_directory_piece_frame s t hp hp directory parts parts records zones Dir M Domain Byte Top
(N.le_refl _)(or_introl eq_refl) DirectoryName DirectoryKeep).
- split;[exists old,fresh;exact(conj AfterBlock(conj AfterTx(conj AfterGroup Sep)))|].
split.
+ intros top post fresh' H' B' T' G';unfold heap_ptr_at in H';unfold heap_ptr_at in Top.
rewrite Top in H';injection H' as <-.
destruct(record_groups_agree t hp hp bs tx _ _ old fresh post fresh' _ _ AfterBlock AfterTx AfterGroup B' T' G')as(<- & <-).
exists item;split;[now rewrite IndexName|].
exact(conj Width(conj Order(conj IndexReady(conj Apart(conj Scratch Separated))))).
+ split;[exact Floor|split;[exact Bound|split;[exact Regions|]]].
exact(catalog_reads_before_frame s t hp hp directory parts parts records zones (w2n fence) item
Dir Reads DirectoryKeep Index IndexName Ready IndexReady).
Qed.

Theorem catalog_outside_message_frame {F}(s t:state 64 F) hp bs pl rows n bo arr tx log buf cell directory floor
msg fence first owns:
(forall b len,message_table_regions bs pl rows n bo arr tx log (BuilderKeyBuffer buf) fence first b len ->owns b len) ->
mapped s ->message_tables_owning s bs tx msg fence first owns ->
withdrawal_catalog_before s bs pl rows n bo arr tx log buf cell directory floor(w2n fence) ->
heap_ptr_at s hp ->heap_ptr_at t hp ->memaddrs t=memaddrs s ->be t=be s ->
FLOOKUP(globals t)(strlit "bal_accounts")=FLOOKUP(globals s)(strlit "bal_accounts") ->
FLOOKUP(globals t)(builder_index_name false)=FLOOKUP(globals s)(builder_index_name false) ->
(forall a,w2n a+8<=w2n hp ->(w2n a+8<=w2n msg \/w2n msg+176<=w2n a) ->memory t a=memory s a) ->
withdrawal_catalog_before t bs pl rows n bo arr tx log buf cell directory floor(w2n fence).
Proof.
intros Cover M Tables C Ptr Top D B Names Index Keep.
pose proof Tables as(h & old & fresh & warm & _ & _ & _ & _ & _ & Low & High & _).
exact(catalog_outside_message_region_frame s t hp bs pl rows n bo arr tx log buf cell directory floor msg fence first owns
msg fence 176 (w2n first-w2n fence) Cover M Tables C Ptr Top D B Names Index
ltac:(apply Cover;right;auto) Low Low ltac:(lia) Keep).
Qed.
End Qz155b.

Module Qz155c.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qzed0 Qzd8e ProtectedGlobal Qz2f5 Qz2a5 Qz2d9 Qz2da Qz2b2 Qze5 Qz46 Qzde9 Qz162 Qz4b Qz17 Qz5 Qz3 Qz19d Qz7e.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Theorem quiet_start_heap_frame {F}(s t:state 64 F) child rec ret hp keys:
forallb(fun k=>call_global_check k(preserves_key k 5)exception_fn)keys=true ->
(forall k,List.In k startup_table_keys ->List.In k keys) ->
mapped s ->empty_word s ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord child) ->
FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->frame_record child ->
scratchStart<=w2n rec ->w2n rec+104<=w2n child ->quiet_system_message s child ->
heap_ptr_at s hp ->aligned 3 hp ->w2n hp<=w2n heap_limit ->
evaluate(function_body guestFn_frame_start,s)=(Some(panSem.Return ret),t) ->
table_heap_frame s t hp hp /\
(forall k,List.In k keys ->FLOOKUP(globals t)k=FLOOKUP(globals s)k).
Proof.
intros Check Cover M Empty Ev Cur Fr Floor Gap Q Ptr Align High Run.
destruct(quiet_start_keys s t child rec ret keys Check M Empty Ev Cur Fr Gap Q Run)as(Keys & Keep).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
assert(Names:forall k,List.In k startup_table_keys ->FLOOKUP(globals t)k=FLOOKUP(globals s)k)
by(intros k I;exact(Keys k(Cover k I))).
split;[constructor|exact Keys].
- exact Ptr.
- unfold heap_ptr_at;rewrite Names by(cbn;tauto);exact Ptr.
- exact Align.
- exact(conj(N.le_refl _)High).
- apply Names;cbn;tauto.
- apply Names;cbn;tauto.
- exact Dom.
- exact Byte.
- intros a Bound;apply Keep;destruct Fr as(_ & Limit & _);change(w2n child+280<=2965299200)in Limit.
change(w2n heap_limit)with scratchStart in High;split.
+ intros i I Eq;assert(i<=192)by(destruct I as[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]];lia).
subst a;rewrite frame_slot_offset in Bound by(change(dimword 64)with 18446744073709551616;lia);lia.
+ intro Eq;subst a;rewrite frame_slot_offset in Bound by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
End Qz155c.

Module Qz155d.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qzde9 Qzde8 Qzd77 Qzd6b Qzeb7 Qz1557 Qzd6a Qzd62 Qz13e7 Qz1551 Qz17.
Open Scope N_scope.

Theorem owned_catalog_heap_frame_before {F}(s t:state 64 F) hp top bs pl rows n bo arr tx log buf cell directory floor
msg fence first ceiling owns:
(forall b len,message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->
mapped s ->message_tables_owning s bs tx msg fence first owns ->
withdrawal_catalog_before s bs pl rows n bo arr tx log buf cell directory floor ceiling ->
table_heap_frame s t hp top ->
FLOOKUP(globals t)(strlit "bal_accounts")=FLOOKUP(globals s)(strlit "bal_accounts") ->
FLOOKUP(globals t)(builder_index_name false)=FLOOKUP(globals s)(builder_index_name false) ->
message_tables_owning t bs tx msg fence first owns /\
withdrawal_catalog_before t bs pl rows n bo arr tx log buf cell directory floor ceiling.
Proof.
intros Cover M Tables Catalog [Old Top Align Span Bs Ts Dom Byte Keep] Accounts Index.
split.
- exact(owned_message_tables_frame s t bs tx msg fence first owns hp top Tables Old Top Align Span Bs Ts Dom Byte Keep).
- pose proof(message_group_block_rows s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first owns Cover Tables)as Group.
refine(proj2(active_catalog_older_frame_before s t hp top bs pl rows n bo arr tx log buf cell directory floor
ceiling M Group Catalog Old Top Align Span Dom Byte (fun a _=>Keep a) _)).
intros k [<-|[<-|[<-|[<-|[]]]]];assumption.
Qed.

Theorem owned_catalog_heap_frame {F}(s t:state 64 F) hp top bs pl rows n bo arr tx log buf cell directory floor
msg fence first owns:
(forall b len,message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->
mapped s ->message_tables_owning s bs tx msg fence first owns ->
withdrawal_catalog_before s bs pl rows n bo arr tx log buf cell directory floor(w2n fence) ->
table_heap_frame s t hp top ->
FLOOKUP(globals t)(strlit "bal_accounts")=FLOOKUP(globals s)(strlit "bal_accounts") ->
FLOOKUP(globals t)(builder_index_name false)=FLOOKUP(globals s)(builder_index_name false) ->
message_tables_owning t bs tx msg fence first owns /\
withdrawal_catalog_before t bs pl rows n bo arr tx log buf cell directory floor(w2n fence).
Proof.
apply(owned_catalog_heap_frame_before s t hp top bs pl rows n bo arr tx log buf cell directory floor
msg fence first (w2n fence) owns).
Qed.
End Qz155d.

Module Qz155e.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import Parameters.
Import Qzed0 Qz155c Qzd8e Qz155d Qzd77 Qz1551 Qzd6b Qzd6a Qzd62 Qz13e7 Qzeb7 Qzde9 Qz162 Qze5 Qz2b2 Qz17 Qz5 Qz3 Qz19d Qz7e ProtectedGlobal Qz2f5 Qz2a5 Qz2d9.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Definition startup_catalog_keys:=
[strlit "bs";strlit "ts";strlit "heap_ptr";strlit "bal_accounts";builder_index_name false].
Example handler_catalog_keys:forallb(fun k=>call_global_check k(preserves_key k 5)exception_fn)startup_catalog_keys=true.
Proof. vm_compute;reflexivity. Qed.

Theorem quiet_start_retains_owned_catalog {F}(s t:state 64 F) child rec ret bs pl rows n bo arr tx log buf cell directory floor msg fence first owns:
(forall b len,message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->
mapped s ->empty_word s ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord child) ->
FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->frame_record child ->
scratchStart<=w2n rec ->w2n rec+104<=w2n child ->quiet_system_message s child ->
message_tables_owning s bs tx msg fence first owns ->
withdrawal_catalog_before s bs pl rows n bo arr tx log buf cell directory floor(w2n fence) ->
evaluate(function_body guestFn_frame_start,s)=(Some(panSem.Return ret),t) ->
message_tables_owning t bs tx msg fence first owns /\
withdrawal_catalog_before t bs pl rows n bo arr tx log buf cell directory floor(w2n fence).
Proof.
intros Cover M Empty Ev Cur Fr Floor Gap Q Group Catalog Run.
pose proof Group as(hp & old & fresh & warm & Ptr & Align & High & _).
destruct(quiet_start_heap_frame s t child rec ret hp startup_catalog_keys handler_catalog_keys
ltac:(intros k I;cbn[startup_table_keys startup_catalog_keys List.In List.map]in *;tauto)
M Empty Ev Cur Fr Floor Gap Q Ptr Align High Run)as(Frame & Keys).
apply(owned_catalog_heap_frame s t hp hp bs pl rows n bo arr tx log buf cell directory floor
msg fence first owns Cover M Group Catalog Frame);apply Keys;cbn;tauto.
Qed.
End Qz155e.

Module Qz155f.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Qz155a Qz3a4 Qzdfd Qz155b Qz67b Qzd77 Qzd6b Qz1551 Qzd62 Qz155e ProtectedGlobal Qz2f5 Qz2a5 Qz162 Qz4b Qz1 Qz46 Qz17 Qz1d Qz5 Qz3 Qz7e Qz19d.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Example result_catalog_keys:
forallb(fun k=>call_global_check k(preserves_key k 5)frame_results)startup_catalog_keys=true.
Proof. vm_compute;reflexivity. Qed.

Theorem wrapper_results_keep_catalog {F}(s t:state 64 F) packet rv bs pl rows n bo arr tx log buf cell directory floor msg fence first owns protected bytes:
(forall b len,message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->
owns protected bytes ->w2n protected<=w2n packet ->w2n packet+96<=w2n protected+bytes ->
mapped s ->has_word s(strlit "out")packet ->
w2n msg+176<=w2n packet ->
message_tables_owning s bs tx msg fence first owns ->
withdrawal_catalog_before s bs pl rows n bo arr tx log buf cell directory floor(w2n fence) ->
evaluate(frame_results,s)=(Some(panSem.Return rv),t) ->
message_tables_owning t bs tx msg fence first owns /\
withdrawal_catalog_before t bs pl rows n bo arr tx log buf cell directory floor(w2n fence).
Proof.
intros Cover Owned Low End M Out AfterMsg Tables Catalog Run.
pose proof Tables as(hp & os & fs & ws & Ptr & Align & High & BsEnd & TxEnd & Fence & _ & FirstEnd & _ & _ & _ & _ & _ & _ & _ & Bounds).
assert(Keys:forall k,List.In k startup_catalog_keys ->FLOOKUP(globals t)k=FLOOKUP(globals s)k).
{ intros k K;pose proof result_catalog_keys as Check;rewrite forallb_forall in Check.
exact(full_globals_sound k _ (preserves_key_sound k 5) frame_results (Check k K) s t _ (proj1 M) Run). }
assert(Top:heap_ptr_at t hp)by(unfold heap_ptr_at;rewrite Keys by(cbn;tauto);exact Ptr).
destruct(evaluate_invariants _ _ _ _ Run)as(Domain & _ & Byte & _).
pose proof(proj2(proj2(Bounds protected bytes Owned)))as Region.
assert(Keep:forall a,w2n a+8<=w2n hp ->(w2n a+8<=w2n packet \/w2n packet+96<=w2n a) ->
memory t a=memory s a).
{ intros a Bound Apart;refine(frame_results_avoid s t packet a rv (proj1 M) Out _ Run).
intros i I E;subst a;rewrite frame_slot_offset in * by(pose proof(w2n_lt hp);lia);lia. }
split.
- refine(owned_message_region_frame s t bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first owns Cover hp hp
packet 96 protected bytes Tables Ptr Top Align (conj(N.le_refl _)High) _ _ Domain Byte Owned Low End _ _ _ _).
+ apply Keys;cbn;tauto.
+ apply Keys;cbn;tauto.
+ unfold segment_apart;right;lia.
+ unfold segment_apart;right;lia.
+ unfold segment_apart;right;lia.
+ intros a _;exact(Keep a).
- refine(catalog_outside_message_region_frame s t hp bs pl rows n bo arr tx log buf cell directory floor msg fence first owns
packet protected 96 bytes Cover M Tables Catalog Ptr Top Domain Byte _ _ Owned ltac:(lia) Low End Keep).
+ apply Keys;cbn;tauto.
+ apply Keys;cbn;tauto.
Qed.
End Qz155f.

Module Qz1560.
Import Qz9ff.
Import Qza15.
Import Qz60f Qzb33 Qz46 Qzb34 Qzb1e.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz7e Qz19d Qz191 Qz5f9 Qz2f5 Qz5da Qz5fa Qz5f8 Qz634 Qz630 Qz5f5 Qz3a5 Qz4b8 Qz1 Qz40a Qz5d9 Qz5db ProtectedGlobal Qz6b7 Qz5f6 Qz2f4.
Open Scope N_scope.

Import Parameters.
Import Qz99a Qz99b Qz99c Qz46c Qz5f2 Qz9b3 Qz8c Qz1a2 Qz7 Qz51 Qz7f Qz17.
Import Qz1a3 Qz516 Qz46b Qz9b4 Qz9bf Qz9c8 Qz4da Qz4d9 Qz4bf Qz4be Qz1d Qz19b Qz162 Qz4b Qz31f Qz316.
Import SourceSemantics.
Import Qz2ff Qz22 Qz43a Qz9cc Qz6b5 Qz6af Qz6b1 Qz6b0 Qz183 Qz655 Qz46 Qz431 Qz1d Qz973.
Import Qz9b5 Qz9c3 Qz681.
Local Opaque guestAst guest_table.
Import Qz9c4.
Import lemmas.
Import Qz437 Qzdb Qz1 Qz63 Qz7f Qz46 Qz9e6 Qz9e5.
Import Qz9ed Qz9e4 Qz46b Qz99b Qz9e2 Qz46c Qz792 Qza00 Qz384 Qz9a8 Qz431 Qz2ff Qz1a2 Qz194 Qz51.
Import Qza09 Qza0a Qza0b Qza02.
Import Qzb18 Qzb19.
Import Qzb35 Qzb1a.
Import Qzb36 Qzb37 Qzb51 Qzb93 Qzbd0 Qzb52 Qzb90 Qzb8f Qz7fa Qza14 Qz436.
Import Qzbd1 Qzbd4.
Import Qz31c Qzc6d Qzc76 Qzc77.
Import Qzc78 Qzca2 Qzca3 Qzc98 Qz2a0.
Import Qzca4 Qzcaa Qzca8 Qzcab Qz5ea Qz8c.
Import Qzcce Qzccf Qzc9a Qzc86 Qzc83 Qz248 Qz2c8 Qz511 Qz516 Qzc6c Qz5f Qz2f5.
Import Qzcd0 Qz1c7 Qza01.
Import Qzcd3 Qzcd2 Qz29d Qzcd6 Qzcdb.
Import Qzcdc Qzd24 Qzd25 Qzd26 Qzd27 Qzd28.
Import Qzd4a Qzd48 Qzd46 Qzd4b.
Import Qzd5c Qzd5d Qzce4 Qzce6 Qzce5 Qz50.
Import Qz9ec Qzc2f.
Import Qzd5e Qzc30 Qz9fd Qzced Qzcda Qzd5f Qzd54 Qzd57.
Import Qzc2d Qz889 Qzd60 Qz5c4.
Import Qz9f7 Qz66e Qz9fc Qz66d Qz67b.
Import alignment.
Import Qzd62.
Import Qzd64 Qzd63 Qzd65 Qz993.
Import Qzd66 Qzd6a Qzd75 Qz6b3.
Import Qzd76.
Import Qz14ee Qz14e8 Qz14e7 Qz14e3 Qz14be Qz14d5 Qz14ef Qz1431 Qz1427 Qz13e5 Qz2f5 Qz1429 Qz1430.
Import Qz14f1 Qz1514 Qz14f2.
Import Qz1515 Qz154e Qz151f Qz151c Qz1550 Qz1551 Qz14f3 Qz14e9 Qz1444 Qz9ec.

Theorem withdrawal_catalog_owned_record_set_before {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell directory floor
(in_block:bool) row tab key value ret (external:word 64->N->Prop) ceiling:
let builder:=BuilderKeyBuffer buf in
let owns:=plus_tx_record(withdrawal_block_regions bs pl rows n log bo arr builder tx)tx in
active_block_transaction_tables s bs pl rows n bo arr tx log builder ->
withdrawal_catalog_before s bs pl rows n bo arr tx log buf cell directory floor ceiling ->
w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(block_key_address bs)+52<=w2n tx ->
List.In row (if in_block then block_rows++[account_index_table] else tx_rows) ->
gas_cell s (if in_block then bs else tx)(record_offset row)=Word tab ->
mapped s ->has_word s(strlit "t")tab ->has_word s(strlit "key")key ->has_word s(strlit "value")value ->
w2n key+record_key_size row<=dimword 64 ->
(forall h old fresh,List.Forall2(represents_block_row s bs)(block_rows++[account_index_table])old ->List.Forall2(represents_block_row s tx)tx_rows fresh ->instance_group s h owns(old++fresh) ->
forall a,query_words key(record_key_size row)a ->exists b len,(owns b len \/external b len \/exists q,List.In q(old++fresh) /\table_address q<>tab /\instance_segments q b len) /\contained_word b len a) ->
(forall hp,heap_ptr_at s hp ->forall b len,external b len ->88<=w2n b /\24<=len /\w2n b+len<=w2n hp) ->
(forall h old fresh,heap_ptr_at s h ->List.Forall2(represents_block_row s bs)(block_rows++[account_index_table])old ->
List.Forall2(represents_block_row s tx)tx_rows fresh ->instance_group s h owns(old++fresh) ->
forall item,List.In item(old++fresh) ->apart_from external item) ->
evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
withdrawal_catalog_before t bs pl rows n bo arr tx log buf cell directory floor ceiling /\
(forall b len a,external b len ->contained_word b len a ->memory t a=memory s a).
Proof.
intros builder owns Group (hp & parts & records & zones & Dir & Snap & Index & Floor & Bound & Regions & Reads)
Cell Buf Code Member Slot M T K V Fit Query ExtBounds ExtApart Run.
pose proof Group as(h & old & fresh & Ptr & _ & _ & BsFit & TxFit & _).
unfold heap_ptr_at in Ptr;rewrite (proj1 Dir) in Ptr;injection Ptr as <-.
destruct Snap as(os & fs & B & Y & Gr & Sep).
destruct(catalog_owned_record_set_snapshot s t hp directory parts records zones bs pl rows n bo arr tx log builder in_block row tab key value ret external Dir Group Member Slot
M T K V Fit Query (ExtBounds hp (proj1 Dir)) ExtApart
ltac:(intros xs ys B' Y' Gr';destruct(record_groups_agree s hp hp bs tx _ _ os fs xs ys _ _ B Y Gr B' Y' Gr')as(<- & <-);exact Sep) Run)
as(top & more & Grow & Progress & Final & Tables & Retains & Keep & DirKeep).
destruct(catalog_index_owned_set_origin s t bs pl rows n bo arr tx log builder in_block row tab key value ret buf
parts more records zones external Group Member Slot M T K V Fit Query ExtBounds ExtApart Index (proj1 Progress) Run)
as(Index' & h & dest & index & OldHp & NewHp & Name & Same & Old & New).
unfold heap_ptr_at in OldHp,NewHp;rewrite(proj1 Dir)in OldHp;injection OldHp as <-.
rewrite(proj1 Final)in NewHp;injection NewHp as <-.
split;[|exact Keep].
exists top,more,records,zones;split;[exact Final|split;[exact Tables|split;[exact Index'|]]].
split;[exact(catalog_address_floor_after_growth hp directory parts records zones more records zones floor Floor Bound Progress)|split;[lia|split]].
- exact(withdrawal_scan_regions_grow hp parts records zones more records zones bs tx buf cell Progress
ltac:(lia) TxFit ltac:(lia) ltac:(lia) ltac:(lia) Regions).
- apply(catalog_reads_before_frame s t hp top directory parts more records zones ceiling index
Dir Reads (fun b len D a C=>DirKeep b len a D C) Name Same Old New).
Qed.

Theorem withdrawal_catalog_owned_record_set {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell directory floor
(in_block:bool) row tab key value ret (external:word 64->N->Prop):
let builder:=BuilderKeyBuffer buf in
let owns:=plus_tx_record(withdrawal_block_regions bs pl rows n log bo arr builder tx)tx in
active_block_transaction_tables s bs pl rows n bo arr tx log builder ->
withdrawal_scan_catalog s bs pl rows n bo arr tx log buf cell directory floor ->
w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(block_key_address bs)+52<=w2n tx ->
List.In row (if in_block then block_rows++[account_index_table] else tx_rows) ->
gas_cell s (if in_block then bs else tx)(record_offset row)=Word tab ->
mapped s ->has_word s(strlit "t")tab ->has_word s(strlit "key")key ->has_word s(strlit "value")value ->
w2n key+record_key_size row<=dimword 64 ->
(forall h old fresh,List.Forall2(represents_block_row s bs)(block_rows++[account_index_table])old ->List.Forall2(represents_block_row s tx)tx_rows fresh ->instance_group s h owns(old++fresh) ->
forall a,query_words key(record_key_size row)a ->exists b len,(owns b len \/external b len \/exists q,List.In q(old++fresh) /\table_address q<>tab /\instance_segments q b len) /\contained_word b len a) ->
(forall hp,heap_ptr_at s hp ->forall b len,external b len ->88<=w2n b /\24<=len /\w2n b+len<=w2n hp) ->
(forall h old fresh,heap_ptr_at s h ->List.Forall2(represents_block_row s bs)(block_rows++[account_index_table])old ->
List.Forall2(represents_block_row s tx)tx_rows fresh ->instance_group s h owns(old++fresh) ->
forall item,List.In item(old++fresh) ->apart_from external item) ->
evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
withdrawal_scan_catalog t bs pl rows n bo arr tx log buf cell directory floor /\
(forall b len a,external b len ->contained_word b len a ->memory t a=memory s a).
Proof.
intros builder owns Group Catalog Cell Buf Code Member Slot M T K V Fit Query ExtBounds ExtApart Run.
pose proof Group as(h & old & fresh & Ptr & _).
pose proof(withdrawal_catalog_before_seed s h bs pl rows n bo arr tx log buf cell directory floor
(w2n h) Catalog Ptr (N.le_refl _))as Before.
destruct(withdrawal_catalog_owned_record_set_before s t bs pl rows n bo arr tx log buf cell directory floor
in_block row tab key value ret external (w2n h) Group Before Cell Buf Code Member Slot M T K V Fit
Query ExtBounds ExtApart Run)as(Updated & Keep).
exact(conj(withdrawal_catalog_before_forget t bs pl rows n bo arr tx log buf cell directory floor _ Updated)Keep).
Qed.

Theorem withdrawal_catalog_record_set {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell directory floor
(in_block:bool) row tab key value ret:
let builder:=BuilderKeyBuffer buf in
let owns:=plus_tx_record(withdrawal_block_regions bs pl rows n log bo arr builder tx)tx in
active_block_transaction_tables s bs pl rows n bo arr tx log builder ->
withdrawal_scan_catalog s bs pl rows n bo arr tx log buf cell directory floor ->
w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(block_key_address bs)+52<=w2n tx ->
List.In row (if in_block then block_rows++[account_index_table] else tx_rows) ->
gas_cell s (if in_block then bs else tx)(record_offset row)=Word tab ->
mapped s ->has_word s(strlit "t")tab ->has_word s(strlit "key")key ->has_word s(strlit "value")value ->
w2n key+record_key_size row<=dimword 64 ->
(forall h old fresh,List.Forall2(represents_block_row s bs)(block_rows++[account_index_table])old ->List.Forall2(represents_block_row s tx)tx_rows fresh ->instance_group s h owns(old++fresh) ->
forall a,query_words key(record_key_size row)a ->exists b len,(owns b len \/exists q,List.In q(old++fresh) /\table_address q<>tab /\instance_segments q b len) /\contained_word b len a) ->
evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
withdrawal_scan_catalog t bs pl rows n bo arr tx log buf cell directory floor.
Proof.
intros builder owns Group Catalog Cell Buf Code Member Slot M T K V Fit Query Run.
assert(ExtQuery:forall h os fs,List.Forall2(represents_block_row s bs)(block_rows++[account_index_table])os ->
List.Forall2(represents_block_row s tx)tx_rows fs ->instance_group s h owns(os++fs) ->
forall a,query_words key(record_key_size row)a ->exists b len,(owns b len \/False \/
exists q,List.In q(os++fs) /\table_address q<>tab /\instance_segments q b len) /\contained_word b len a).
{ intros h os fs X Y All a Q;destruct(Query h os fs X Y All a Q)as(b & len & R & W).
exists b,len;split;[tauto|exact W]. }
exact(proj1(withdrawal_catalog_owned_record_set s t bs pl rows n bo arr tx log buf cell directory floor
in_block row tab key value ret (fun _ _=>False) Group Catalog Cell Buf Code Member Slot M T K V Fit ExtQuery
ltac:(intros;contradiction) ltac:(intros h os fs H X Y Gr i I b l c k FalsePiece;contradiction) Run)).
Qed.
End Qz1560.

Module Qz1561.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import Qz1560 Qzd6a Qz154e Qz1551 Qzd6b Qzd77 Qzded Qzeb7 Qz9fd Qzd60 Qz1444 Qzd66 Qzd64 Qzd63 Qz889 Qzc30 Qz6b5 Qz6b0 Qzd62 Qz9ec Qzdb Qz1 Qz5 Qz3 Qz7e Qz19d Qz17 Qz1d Qz162 Qz66d Qz67b.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Theorem owned_catalog_message_record_set_before {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell directory floor
msg fence first (owns:word 64->N->Prop) (block:bool) row tab key value ret ceiling:
let builder:=BuilderKeyBuffer buf in
let base:=message_table_regions bs pl rows n bo arr tx log builder fence first in
(forall b len,base b len ->owns b len) ->
message_tables_owning s bs tx msg fence first owns ->
withdrawal_catalog_before s bs pl rows n bo arr tx log buf cell directory floor ceiling ->
w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(block_key_address bs)+52<=w2n tx ->
List.In row(if block then block_rows++[account_index_table] else tx_rows) ->
gas_cell s(if block then bs else tx)(record_offset row)=Word tab ->
mapped s ->has_word s(strlit "t")tab ->has_word s(strlit "key")key ->has_word s(strlit "value")value ->
w2n key+record_key_size row<=dimword 64 ->
(forall a,query_words key(record_key_size row)a ->exists b len,owns b len /\contained_word b len a) ->
evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
message_tables_owning t bs tx msg fence first owns /\
withdrawal_catalog_before t bs pl rows n bo arr tx log buf cell directory floor ceiling /\
(forall b len a,owns b len ->contained_word b len a ->memory t a=memory s a).
Proof.
intros builder base Cover Warm Catalog Cell Buf Key Member Slot M T K V Fit Query Run.
pose proof(message_group_block_rows s bs pl rows n bo arr tx log builder msg fence first owns Cover Warm)as Active.
pose proof Warm as(hp & old & fresh & warm & Ptr & A & Hi & Bf & Tf & Mf & Top & Hf & B & X & Block & Tx & W & Group & ND & Bounds).
assert(Extent:forall h,heap_ptr_at s h ->forall b len,owns b len ->88<=w2n b /\24<=len /\w2n b+len<=w2n h).
{ intros h P;unfold heap_ptr_at in Ptr,P;rewrite Ptr in P;injection P as <-;exact Bounds. }
set(regular:=plus_tx_record(withdrawal_block_regions bs pl rows n log bo arr builder tx)tx).
assert(Ready:instance_group s hp owns(old++fresh))
by(eapply same_table_members;[|exact Group];intros item I;apply in_or_app;now left).
assert(Apart:forall h os fs,heap_ptr_at s h ->List.Forall2(represents_block_row s bs)(block_rows++[account_index_table])os ->
List.Forall2(represents_block_row s tx)tx_rows fs ->instance_group s h regular(os++fs) ->
forall item,List.In item(os++fs) ->apart_from owns item).
{ intros h os fs P Bl Tr All item I.
destruct(record_groups_agree s hp h bs tx _ _ old fresh os fs owns regular Block Tx Ready Bl Tr All)as(<- & <-).
exact(proj2(proj1 Ready item I)). }
assert(Record:owns bs 80)by(apply Cover;left;left;left;auto).
assert(Trans:owns tx 72)by(apply Cover;left;right;auto).
assert(Message:owns fence(w2n first-w2n fence))by(apply Cover;right;auto).
assert(Updated:message_tables_owning t bs tx msg fence first owns /\
forall b len a,owns b len ->contained_word b len a ->memory t a=memory s a).
{ destruct block.
- exact(owned_message_record_set s t bs tx msg fence first owns block_fields row tab key value ret
Record Trans Message Warm Member Slot M T K V Fit Query Run).
- exact(owned_message_record_set s t bs tx msg fence first owns transaction_fields row tab key value ret
Record Trans Message Warm Member Slot M T K V Fit Query Run). }
destruct(Updated)as(Tables & Words).
split;[exact Tables|].
exact(withdrawal_catalog_owned_record_set_before s t bs pl rows n bo arr tx log buf cell directory floor
block row tab key value ret owns ceiling Active Catalog Cell Buf Key Member Slot M T K V Fit
ltac:(intros h os fs Bl Tr G a Q;destruct(Query a Q)as(b & len & R & Wd);exists b,len;exact(conj(or_intror(or_introl R))Wd))
Extent Apart Run).
Qed.
End Qz1561.

Module Qz1562.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import Qz1561 Qz154e Qzd62 Qz1551 Qzd6b Qzd77 Qz9fd Qz993 Qz994 Qzd66 Qzd64 Qzd63 Qz889 Qzc30 Qz6b0 Qz6b5 Qz9ec Qzdb Qz1 Qz50 Qz183 Qz5 Qz3 Qz7e Qz19d Qz17 Qz1d Qz162 Qz66d Qz67b.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Section CatalogMessageMarks.
Context {F:Type}(bs pl rows count bo arr tx log buf cell directory msg fence first:word 64)(floor:N).
Variable owns:word 64->N->Prop.
Hypothesis Cover:forall b len,message_table_regions bs pl rows count bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len.
Hypothesis CellFit:w2n cell+8<=w2n bs.
Hypothesis BufFit:w2n buf+64<=w2n tx.
Hypothesis KeyFit:w2n(block_key_address bs)+52<=w2n tx.



Definition query_owned (addr:word 64):=
w2n addr+20<=dimword 64 /\forall a,query_words addr 20 a ->exists b len,owns b len /\contained_word b len a.




Definition catalog_message_before ceiling(s:state 64 F):=
message_tables_owning s bs tx msg fence first owns /\
withdrawal_catalog_before s bs pl rows count bo arr tx log buf cell directory floor ceiling.

Lemma catalog_message_before_at_frame ceiling(s t:state 64 F):
state_frame t=state_frame s ->catalog_message_before ceiling s ->catalog_message_before ceiling t.
Proof.
intros Frame (Tables & C);split.
- change(message_tables_owning(state_frame t)bs tx msg fence first owns);rewrite Frame;exact Tables.
- exact(withdrawal_catalog_before_same_frame s t bs pl rows count bo arr tx log buf cell directory floor ceiling Frame C).
Qed.







Theorem owned_catalog_mark_transaction_before ceiling(s t:state 64 F) addr:
mapped s ->catalog_message_before ceiling s ->query_owned addr ->has_word s(strlit "addr")addr ->
evaluate(mark_read_call 8 "addr",s)=(None,t) ->catalog_message_before ceiling t.
Proof.
intros M C (Fit & Query) Addr Run.
pose proof C as(Tables & Catalog).
pose proof Tables as(hp & old & fresh & warm & _ & _ & _ & _ & _ & _ & _ & _ & _ & Ts & _ & Tx & _).
set(row:=Build_record_table 8 20 24 32).
assert(In:List.In row tx_rows)by(left;reflexivity).
destruct(row_binding_member s tx tx_rows fresh row Tx In)as(pre & item & post & _ & (Slot & _)).
destruct(returning_mark_read s t 8 "addr" tx (table_address item) addr (proj1 M) Ts Slot Addr Run)
as(ent & fin & ret & T & K & V & En & Body & Exit).
pose proof(catalog_message_before_at_frame ceiling s ent En C)as(Te & Ce).
assert(Me:mapped ent)by(change(mapped(state_frame ent));rewrite En;exact M).
assert(SlotE:gas_cell ent tx 8=Word(table_address item))
by(change(gas_cell(state_frame ent)tx 8=Word(table_address item));rewrite En;exact(proj2 Slot)).
destruct(owned_catalog_message_record_set_before ent fin bs pl rows count bo arr tx log buf cell directory floor msg fence first owns false
row (table_address item) addr (n2w 1) ret ceiling Cover Te Ce CellFit BufFit KeyFit In SlotE Me T K V Fit Query Body)
as(Warm & Final & _).
exact(catalog_message_before_at_frame ceiling fin t Exit(conj Warm Final)).
Qed.





Theorem owned_catalog_mark_block_before ceiling(s t:state 64 F) addr ret:
mapped s ->catalog_message_before ceiling s ->query_owned addr ->has_word s(strlit "addr")addr ->
evaluate(function_body guestFn_record_pre_state_read,s)=(Some(panSem.Return ret),t) ->catalog_message_before ceiling t.
Proof.
intros M C (Fit & Query) Addr Run.
pose proof C as(Tables & Catalog).
pose proof Tables as(hp & old & fresh & warm & _ & _ & _ & _ & _ & _ & _ & _ & Bs & _ & Block & _).
assert(In:List.In account_index_table(block_rows++[account_index_table]))by(apply in_or_app;right;left;reflexivity).
destruct(row_binding_member s bs _ old account_index_table Block In)as(pre & item & post & _ & (Slot & _)).
destruct(returning_block_mark s t bs (table_address item) ret (proj1 M) Bs Slot Run)
as(ent & fin & val & key & En & Exit & Bind & T & K & V & Body).
unfold has_word in Bind,Addr;rewrite Addr in Bind;injection Bind as <-.
pose proof(catalog_message_before_at_frame ceiling s ent En C)as(Te & Ce).
assert(Me:mapped ent)by(change(mapped(state_frame ent));rewrite En;exact M).
assert(SlotE:gas_cell ent bs 72=Word(table_address item))
by(change(gas_cell(state_frame ent)bs 72=Word(table_address item));rewrite En;exact(proj2 Slot)).
destruct(owned_catalog_message_record_set_before ent fin bs pl rows count bo arr tx log buf cell directory floor msg fence first owns true
account_index_table (table_address item) addr (n2w 1) val ceiling Cover Te Ce CellFit BufFit KeyFit In SlotE Me T K V Fit Query Body)
as(Warm & Final & _).
exact(catalog_message_before_at_frame ceiling fin t Exit(conj Warm Final)).
Qed.





End CatalogMessageMarks.
End Qz1562.

Module Qz1563.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panSem.
Import Parameters.
Import Qz1559 Qz155f Qz4d2 Qz4be Qz2a3 Qz3a5 Qz4d6 Qzd62 Qzde9 Qzd77 Qzd68 Qzeb7 Qzd6b Qz1557 Qz1551 Qz1562 Qz13e7 Qzdb Qz1 Qz50 Qz2ff Qz46 Qz17 Qz1d Qz19d Qz7e.
Open Scope N_scope.

Theorem ordinary_wrapper_packet_reservation {F}(s t:state 64 F)
msg ptr packet bs pl rows n bo arr tx log buf cell directory floor fence first owns:
(forall b len,message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->
mapped s ->has_word s(strlit "msg")msg ->allocated_region s msg ->
gas_cell s msg 24=Word ptr ->sourceBase<=w2n ptr ->
message_tables_owning s bs tx msg fence first owns ->
withdrawal_catalog_before s bs pl rows n bo arr tx log buf cell directory floor(w2n fence) ->
evaluate(message_wrapper,s)=(Some(panSem.Return(ValWord packet)),t) ->
exists en mid frame stop,
reached message_wrapper s process_body en /\evaluate(process_body,en)=(Some(panSem.Return(ValWord frame)),mid) /\
has_word en(strlit "msg")msg /\table_heap_frame s en packet stop /\
message_tables_owning en bs tx msg fence first(add_interval owns packet stop) /\
withdrawal_catalog_before en bs pl rows n bo arr tx log buf cell directory floor(w2n fence) /\
(message_tables_owning mid bs tx msg fence first(add_interval owns packet stop) ->
withdrawal_catalog_before mid bs pl rows n bo arr tx log buf cell directory floor(w2n fence) ->
message_tables_owning t bs tx msg fence first(add_interval owns packet stop) /\
withdrawal_catalog_before t bs pl rows n bo arr tx log buf cell directory floor(w2n fence)).
Proof.
intros Cover M Msg Region Cell Low Tables Catalog Run.
destruct(ordinary_wrapper_result_path s t msg ptr packet (proj1 M) Msg Region Cell Low Run)
as(en & mid & frame & post & last & stop & At & Body & ResultAt & Post & Out & Result & Final & Message & Room
& Layout & Span96 & Keys).
pose proof Layout as[Heap Top Align Span Bs Ts Dom Byte Keep].
pose proof(message_group_block_rows s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first owns Cover Tables)as Group.
pose proof(proj2(active_catalog_older_frame_before s en packet stop bs pl rows n bo arr tx log buf cell directory floor
(w2n fence) M Group Catalog Heap Top Align Span Dom Byte (fun a _=>Keep a) Keys))as Retained.
pose proof(reserve_message_buffer s en bs tx msg fence first packet stop owns Tables Heap Top Align
ltac:(lia) Bs Ts Dom Byte Keep)as Reservation.
exists en,mid,frame,stop;split;[exact At|split;[exact Body|split;[exact Message|split;[exact Layout|split;[exact Reservation|split;[exact Retained|]]]]]].
intros Mt Mc.
assert(Pt:message_tables_owning post bs tx msg fence first(add_interval owns packet stop)).
{ change(message_tables_owning(state_frame post)bs tx msg fence first(add_interval owns packet stop));rewrite Post;exact Mt. }
pose proof(withdrawal_catalog_before_same_frame mid post bs pl rows n bo arr tx log buf cell directory floor _ Post Mc)as Pc.
pose proof(wrapper_results_keep_catalog post last packet (ValWord packet) bs pl rows n bo arr tx log buf cell directory floor
msg fence first (add_interval owns packet stop) packet (w2n stop-w2n packet) (fun b len Own=>or_introl(Cover b len Own))
(or_intror(conj eq_refl eq_refl)) (N.le_refl _) ltac:(lia)
(path_mapped _ _ _ _ M ResultAt) Out Room Pt Pc Result)as(Lt & Lc).
split.
- change(message_tables_owning(state_frame t)bs tx msg fence first(add_interval owns packet stop));rewrite Final;exact Lt.
- exact(withdrawal_catalog_before_same_frame last t bs pl rows n bo arr tx log buf cell directory floor _ Final Lc).
Qed.
End Qz1563.

Module Qz1564.
Import Qz9ff.
Import Qza15.
Import Qz60f Qzb33 Qz46 Qzb34 Qzb1e.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz7e Qz19d Qz191 Qz5f9 Qz2f5 Qz5da Qz5fa Qz5f8 Qz634 Qz630 Qz5f5 Qz3a5 Qz4b8 Qz1 Qz40a Qz5d9 Qz5db ProtectedGlobal Qz6b7 Qz5f6 Qz2f4.
Open Scope N_scope.

Import Parameters.
Import Qz99a Qz99b Qz99c Qz46c Qz5f2 Qz9b3 Qz8c Qz1a2 Qz7 Qz51 Qz7f Qz17.
Import Qz1a3 Qz516 Qz46b Qz9b4 Qz9bf Qz9c8 Qz4da Qz4d9 Qz4bf Qz4be Qz1d Qz19b Qz162 Qz4b Qz31f Qz316.
Import SourceSemantics.
Import Qz2ff Qz22 Qz43a Qz9cc Qz6b5 Qz6af Qz6b1 Qz6b0 Qz183 Qz655 Qz46 Qz431 Qz1d Qz973.
Import Qz9b5 Qz9c3 Qz681.
Local Opaque guestAst guest_table.
Import Qz9c4.
Import lemmas.
Import Qz437 Qzdb Qz1 Qz63 Qz7f Qz46 Qz9e6 Qz9e5.
Import Qz9ed Qz9e4 Qz46b Qz99b Qz9e2 Qz46c Qz792 Qza00 Qz384 Qz9a8 Qz431 Qz2ff Qz1a2 Qz194 Qz51.
Import Qza09 Qza0a Qza0b Qza02.
Import Qzb18 Qzb19.
Import Qzb35 Qzb1a.
Import Qzb36 Qzb37 Qzb51 Qzb93 Qzbd0 Qzb52 Qzb90 Qzb8f Qz7fa Qza14 Qz436.
Import Qzbd1 Qzbd4.
Import Qz31c Qzc6d Qzc76 Qzc77.
Import Qzc78 Qzca2 Qzca3 Qzc98 Qz2a0.
Import Qzca4 Qzcaa Qzca8 Qzcab Qz5ea Qz8c.
Import Qzcce Qzccf Qzc9a Qzc86 Qzc83 Qz248 Qz2c8 Qz511 Qz516 Qzc6c Qz5f Qz2f5.
Import Qzcd0 Qz1c7 Qza01.
Import Qzcd3 Qzcd2 Qz29d Qzcd6 Qzcdb.
Import Qzcdc Qzd24 Qzd25 Qzd26 Qzd27 Qzd28.
Import Qzd4a Qzd48 Qzd46 Qzd4b.
Import Qzd5c Qzd5d Qzce4 Qzce6 Qzce5 Qz50.
Import Qz9ec Qzc2f.
Import Qzd5e Qzc30 Qz9fd Qzced Qzcda Qzd5f Qzd54 Qzd57.
Import Qzc2d Qz889 Qzd60 Qz5c4.
Import Qzd62.
Import Qzd63 Qzd64 Qzcff Qz9b5 Qz9f7 Qz6b3.
Import alignment.
Import Qzd61.
Import Qzd69 Qzd6a.
Import Qzd5f Qzcda.
Import Qz67b Qz942 Qz1443 Qz1444 Qz14a4 Qz1441 Qz1433 Qzdf8 Qz13e7.
Import Qz14a5 Qz14be Qz14f2 Qz151c Qz14f1 Qz151b Qz14f4 Qz154e Qz14f3 Qz14e9 Qz14d5 Qz14ef Qz1430 Qz1429 Qz14e5.
Theorem fresh_call_catalog_indexed_tables {F}(start s t:state 64 F)lower bs pl rows n bo arr hp0 directory parts records zones keybuf cell floor:
mapped start ->base_addr start=n2w sourceBase ->reached Qz1d.entry_call start Qz996.fresh_tx_call s ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->lower<=clock s ->
evaluate(Qz996.fresh_tx_call,s)=(None,t) ->sourceBase<=w2n bs ->
FLOOKUP(globals s)(strlit "bs")=Some(ValWord bs) ->indexed_block_tables s bs pl rows n bo arr ->
catalog_directory s hp0 directory parts records zones ->
block_catalog_views s hp0 bs parts records zones ->
catalog_address_floor directory records zones floor ->floor<=w2n hp0 ->
FLOOKUP(globals s)(strlit "bal_key_buf")=Some(ValWord keybuf) ->
w2n cell+8<=w2n bs ->w2n(block_key_address bs)+64<=w2n arr+128 ->
catalog_protected_region parts records zones bs 80 ->
catalog_protected_region parts records zones cell 8 ->
catalog_protected_region parts records zones keybuf 64 ->
catalog_protected_region parts records zones (block_key_address bs)52 ->
exists tx log,heap_ptr_at s tx /\FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) /\aligned 3 keybuf /\w2n arr+128<=w2n keybuf /\w2n keybuf+64<=w2n tx /\
active_block_transaction_tables t bs pl rows n bo arr tx log (BuilderKeyBuffer keybuf) /\
withdrawal_scan_catalog t bs pl rows n bo arr tx log keybuf cell directory floor.
Proof.
intros M Base At Prior Saved Cut Run B0 GlobalBs (hp & log & buf & old & r & H & J & Buf & Align & Arr & Fit & Bl & Gr & ND & Bounds & Index & Width & Order & Ready & Apart & Scratch)
Dir LayoutFloor HeapFloor FloorBound BufName Near SkEnd BRegion CellRegion BufRegion CodeRegion.
unfold heap_ptr_at in H;rewrite (proj1 Dir) in H;injection H as SameHeap;subst hp0;pose proof(proj1 Dir)as H.
rewrite Buf in BufName;injection BufName as <-.
destruct(fresh_call_block_frame start s t lower M Base At Prior Saved Cut Run)as(tx & Ptr & T & Bg & Dom & Byte & Cells).
unfold heap_ptr_at in Ptr;rewrite H in Ptr;injection Ptr as <-.
destruct(fresh_record_geometry start s t M Base At Run)as(tx & stop & Lo & Next & T' & Q & Al & Span & Tables).
rewrite T in T';injection T' as <-.
assert(BsFit:w2n bs+80<=w2n hp)by(exact(proj2(proj2(Bounds bs 80(or_introl(conj eq_refl eq_refl)))))).
destruct(record_instances t hp stop tx_rows (heap_next hp(n2w 72)) ltac:(lia) tx_row_compatible Tables)as(fresh & Slots & Layout).
pose proof(block_bindings_older s t bs hp old ltac:(unfold sourceBase in B0;lia) BsFit Dom Cells Bl)as B.
pose proof(extend_by_transaction s t hp stop _ old fresh Gr (fun b len O=>proj2(proj2(Bounds b len O))) ltac:(lia) ltac:(lia) Dom Byte Cells Layout)as Group.

destruct(fresh_catalog_directory start s t lower hp directory parts records zones M Base At Prior Saved Cut Run Dir)
as(last & _ & _ & _ & FinalDir).
pose proof(proj1 FinalDir)as Last;unfold heap_ptr_at in Last,Q;rewrite Q in Last;injection Last as <-.
set(more:=with_builder_region parts hp stop).
assert(Progress:directory_growth hp parts records zones more records zones).
{ split;[intros b len R;left;exact R|split;[auto|intros b len R;left;exact R]]. }
assert(After:forall b len,w2n hp<=w2n b ->w2n b+len<=w2n stop ->catalog_protected_region more records zones b len).
{ intros b len Min Max;pose proof Dir as(_ & _ & _ & Bound & _ & Cat).
split;[exists hp,(w2n stop-w2n hp);split;[right;auto|lia]|split].
- intros ad A;destruct(catalog_records _ _ _ _ _ Cat ad A)as(p & cap & P & L & R);specialize(Bound p cap P);left;lia.
- intros ad k p cap A R;pose proof(catalog_limit _ _ _ _ _ Cat ad k p cap A R);left;lia. }
assert(Active:active_block_transaction_tables t bs pl rows n bo arr hp log (BuilderKeyBuffer buf)).
{exists stop,old,fresh;split;[exact Q|split;[exact Al|split;[lia|split;[exact BsFit|split;[lia|split;[now rewrite Bg|split;[exact T|split;[exact B|split;[exact Slots|]]]]]]]]].
split;[exact(transaction_addresses_distinct s t hp stop _ old fresh Gr ND ltac:(lia) Layout)|split;[exact Group|]].
intros b len [O|(-> & ->)];[specialize(Bounds b len O)|];lia. }
exists hp,log;split;[exact H|split;[exact J|split;[exact Align|split;[exact Arr|split;[exact Fit|split;[exact Active|]]]]]].
exists stop,more,records,zones;split;[exact FinalDir|split].
- exists old,fresh;split;[exact B|split;[exact Slots|split;[exact Group|]]].
intros q In;apply in_app_or in In as[Earlier|New].
+ exact(catalog_table_after_growth s hp q parts records zones more records zones (proj1(proj1 Gr q Earlier))
(proj1 LayoutFloor old Bl (fun r In=>proj1(proj1 Gr r In)) q Earlier) Progress).
+ intros b len Seg.
destruct(ordered_instance_range t stop fresh _ q Layout New)as(hq & Start & _ & Rq).
pose proof(instance_segment_after_header t hq q Rq b len Seg)as Low.
pose proof(instance_span t stop q b len (proj1(proj1 Group q (in_or_app _ _ _ (or_intror New))))Seg)as(_ & End).
apply After;lia.
- split.
2:{ split;[exact HeapFloor|split;[lia|]].
split;[exact(catalog_protected_region_after_growth hp parts records zones more records zones bs 80 BRegion BsFit Progress)|].
split;[apply After;lia|].
split;[exact(catalog_protected_region_after_growth hp parts records zones more records zones cell 8 CellRegion ltac:(lia) Progress)|].
split;[exact(catalog_protected_region_after_growth hp parts records zones more records zones buf 64 BufRegion Fit Progress)|].
exact(catalog_protected_region_after_growth hp parts records zones more records zones (block_key_address bs)52 CodeRegion ltac:(lia) Progress). }
intros h xs ys Heap Bx Ty G;unfold heap_ptr_at in Heap;rewrite Q in Heap;injection Heap as <-.
assert(X:old=xs)by(refine(bound_instance_list_unique t stop stop bs _ old xs B Bx _ _);
intros q In;first[exact(proj1(proj1 Group q (in_or_app _ _ _ (or_introl In))))|exact(proj1(proj1 G q (in_or_app _ _ _ (or_introl In))))]).
assert(Y:fresh=ys)by(refine(bound_instance_list_unique t stop stop hp _ fresh ys Slots Ty _ _);
intros q In;first[exact(proj1(proj1 Group q (in_or_app _ _ _ (or_intror In))))|exact(proj1(proj1 G q (in_or_app _ _ _ (or_intror In))))]).
subst xs ys;exists r;split.
+ rewrite(run_keeps_key _ _ (proj1 fresh_keeps_index_global) (_,s)(path_code _ _ (proj1 M) _ _ At)(proj2 fresh_keeps_index_global) _ _ Run);exact Index.
+ split;[exact Width|split;[exact Order|split]].
* destruct Ready as(L & W & Wide & Content);split;[exact L|split;[exact W|split;[exact Wide|]]].
refine(table_contents_frame s t hp stop _ _ _ (table_lanes r) _ Content ltac:(lia) W eq_refl Dom Byte _).
intros b len a Seg Cell;destruct(table_contents_segments s hp _ _ _ _ Content L Wide b len Seg)as(Lb & _ & End).
unfold contained_word in Cell;apply Cells;lia.
* split.
2:{ exact(conj Scratch(catalog_table_after_growth s hp r parts records zones more records zones Ready (proj2 LayoutFloor r Index Ready) Progress)). }
intros b len c k Own Seg.
destruct Own as[Pfx|[Tx|(q & In & Sq)]].
-- exact(Apart b len c k (or_introl Pfx) Seg).
-- exact(Apart b len c k (or_intror(or_introl Tx)) Seg).
-- apply in_app_or in In as[O|N];[exact(Apart b len c k (or_intror(or_intror(ex_intro _ q(conj O Sq)))) Seg)|].
destruct(ordered_instance_range t stop fresh _ q Layout N)as(hq & Start & _ & Rq).
pose proof(instance_span t hq q b len Rq Sq);pose proof(instance_span s hp r c k Ready Seg);right;lia.
Qed.
End Qz1564.

Module Qz1565.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qz14f7 Qz1564 Qz154e Qz996 Qzd6a Qzd62 Qz1a2 Qz1d Qz5 Qz3 Qz7e Qz19d Qz17 Qz2ff Qz1a3 Qz60f Qz9ff Qz60 Qz162 Qz2a0.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Definition transaction_with_catalog (system:bool):prog 64:=
if system then function_body guestFn_process_unchecked_system_transaction else tx_body.
Definition transaction_after_fresh (system:bool):prog 64:=
match transaction_with_catalog system with Seq _ tail=>tail|_=>Skip end.
Example checked_transaction_fresh_prefix system:
transaction_with_catalog system=Seq Qz996.fresh_tx_call(transaction_after_fresh system).
Proof. destruct system;reflexivity. Qed.

Theorem returning_transaction_catalog_after_fresh_with_journal {F}(start s t:state 64 F)system lower bo arr pl rows n bs cell rv:
mapped start ->base_addr start=n2w sourceBase ->unpaired_releases_from Qz1d.entry_call start lower ->
saved_pair_words Qz1d.entry_call start lower ->lower<=clock t ->
reached Qz1d.entry_call start(transaction_with_catalog system)s ->
evaluate(transaction_with_catalog system,s)=(Some(panSem.Return rv),t) ->
prior_withdrawal_catalog s bo arr pl rows n bs cell ->w2n cell+8<=w2n bs ->
exists mid tx log keybuf directory floor,
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) /\
reached(transaction_with_catalog system)s(transaction_after_fresh system)mid /\
evaluate(Qz996.fresh_tx_call,s)=(None,mid) /\
evaluate(transaction_after_fresh system,mid)=(Some(panSem.Return rv),t) /\
lower<=clock mid /\
prior_withdrawal_catalog mid bo arr pl rows n bs cell /\
w2n arr+128<=floor /\
w2n arr+128<=w2n keybuf /\aligned 3 keybuf /\w2n keybuf+64<=w2n tx /\
active_block_transaction_tables mid bs pl rows n bo arr tx log(BuilderKeyBuffer keybuf) /\
withdrawal_scan_catalog mid bs pl rows n bo arr tx log keybuf cell directory floor /\
FLOOKUP(globals s)(strlit "bal_key_buf")=Some(ValWord keybuf).
Proof.
intros M B U P Cut At Run C CellOrder.
rewrite checked_transaction_fresh_prefix in At,Run|-*.
destruct(returning_sequence Qz996.fresh_tx_call (transaction_after_fresh system)s t rv eq_refl Run)as(mid & Fresh & Rest).
assert(Site:reached Qz1d.entry_call start Qz996.fresh_tx_call s)
by(eapply reached_child;[exact At|apply seq_left_run]).
assert(Clock:lower<=clock mid)by(pose proof(evaluate_clock _ _ _ _ Rest);lia).
assert(Before:lower<=clock s)by(pose proof(evaluate_clock _ _ _ _ Fresh);lia).
pose proof(fresh_call_prior_withdrawal_catalog start s mid lower bo arr pl rows n bs cell M B U P Clock Site Fresh C)as Kept.
destruct C as((Bs & _ & _ & Rlo & Rend & _)&_&Ix&hp & directory & parts & records & zones & keybuf & floor &
Dir & Views & Address & Bound & Buf & KeyEnd & Block & Cell & Buffer & Key).
destruct(fresh_call_catalog_indexed_tables start s mid lower bs pl rows n bo arr hp directory parts records zones keybuf cell floor
M B Site U P Before Fresh ltac:(lia) Bs Ix Dir Views Address (proj2 Bound) Buf CellOrder KeyEnd Block Cell Buffer Key)
as(tx & log & _ & JournalName & Align & KeyLow & KeyFit & Group & Active).
exists mid,tx,log,keybuf,directory,floor;split;[exact JournalName|];split;[eapply reached_child;[apply reached_root|apply seq_right_run;exact Fresh]|].
exact(conj Fresh(conj Rest(conj Clock(conj Kept(conj(proj1 Bound)(conj KeyLow(conj Align(conj KeyFit(conj Group(conj Active Buf)))))))))).
Qed.

Theorem returning_transaction_catalog_after_fresh {F}(start s t:state 64 F)system lower bo arr pl rows n bs cell rv:
mapped start ->base_addr start=n2w sourceBase ->unpaired_releases_from Qz1d.entry_call start lower ->
saved_pair_words Qz1d.entry_call start lower ->lower<=clock t ->
reached Qz1d.entry_call start(transaction_with_catalog system)s ->
evaluate(transaction_with_catalog system,s)=(Some(panSem.Return rv),t) ->
prior_withdrawal_catalog s bo arr pl rows n bs cell ->w2n cell+8<=w2n bs ->
exists mid tx log keybuf directory floor,
reached(transaction_with_catalog system)s(transaction_after_fresh system)mid /\
evaluate(Qz996.fresh_tx_call,s)=(None,mid) /\
evaluate(transaction_after_fresh system,mid)=(Some(panSem.Return rv),t) /\
lower<=clock mid /\
prior_withdrawal_catalog mid bo arr pl rows n bs cell /\
w2n arr+128<=floor /\
w2n arr+128<=w2n keybuf /\aligned 3 keybuf /\w2n keybuf+64<=w2n tx /\
active_block_transaction_tables mid bs pl rows n bo arr tx log(BuilderKeyBuffer keybuf) /\
withdrawal_scan_catalog mid bs pl rows n bo arr tx log keybuf cell directory floor /\
FLOOKUP(globals s)(strlit "bal_key_buf")=Some(ValWord keybuf).
Proof.
intros M B U P Cut At Run C CellOrder.
destruct(returning_transaction_catalog_after_fresh_with_journal start s t system lower bo arr pl rows n bs cell rv M B U P Cut At Run C CellOrder)
as(w_mid & w_tx & w_log & w_keybuf & w_directory & w_floor & _ & Result).
exists w_mid,w_tx,w_log,w_keybuf,w_directory,w_floor;exact Result.
Qed.
End Qz1565.

Module Qz1566.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qz154e Qz1560 Qzde3 Qz993 Qzd6a Qzd82 Qz889 Qz6b5 Qz6b0 Qzd63 Qzd62 Qz9ec Qzc30 Qz50 Qz8c Qz17 Qz1d Qz5 Qz3 Qz7e Qz19d Qzdb Qz9fd Qzd66 Qzd64 Qz183 Qz1 Qz66d Qz67b.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Definition catalog_read_mark (block:bool):prog 64:=
withdrawal_write_call (if block then BlockRead else TransactionRead)(Var Local(strlit "addr"))(Const(n2w 1)).



Theorem catalog_address_read_mark_and_regions {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell directory floor
(block:bool) addr:
let builder:=BuilderKeyBuffer buf in
mapped s ->active_block_transaction_tables s bs pl rows n bo arr tx log builder ->
withdrawal_scan_catalog s bs pl rows n bo arr tx log buf cell directory floor ->
w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(block_key_address bs)+52<=w2n tx ->
sourceBase<=w2n addr ->w2n addr+20<=w2n bs ->has_word s(strlit "addr")addr ->
evaluate(catalog_read_mark block,s)=(None,t) ->
active_block_transaction_tables t bs pl rows n bo arr tx log builder /\
withdrawal_scan_catalog t bs pl rows n bo arr tx log buf cell directory floor /\
(forall b len a,plus_tx_record(withdrawal_block_regions bs pl rows n log bo arr builder tx)tx b len ->contained_word b len a ->memory t a=memory s a).
Proof.
intros builder M Group Catalog Cell Buf Key Lo Near Addr Run.
set(row:=if block then account_index_table else Build_record_table 8 20 24 32).
set(base:=if block then bs else tx).
set(kind:=if block then BlockRead else TransactionRead).
set(specs:=if block then block_rows++[account_index_table] else tx_rows).
pose proof Group as(hp & old & fresh & Ptr & A & Limit & BsEnd & TxEnd & Bs & Ts & Bl & Tr & _).
assert(Width:record_key_size row=20)by(destruct block;reflexivity).
assert(Member:List.In row specs)by(destruct block;[apply in_or_app;right;left;reflexivity|left;reflexivity]).
assert(Selected:exists r,leaf_table_slot s base(record_offset row)(table_address r)).
{ destruct block;cbn[base specs]in *.
- destruct(row_binding_member s bs _ _ row Bl Member)as(xs & r & ys & _ & S & _);exists r;exact S.
- destruct(row_binding_member s tx _ _ row Tr Member)as(xs & r & ys & _ & S & _);exists r;exact S. }
destruct Selected as(r & Slot).
assert(Dest:eval s(writer_field kind)=Some(ValWord(table_address r))).
{ destruct block;cbn[kind base row]in *.
- exact(withdrawal_field_value s "bs" bs 72 (table_address r) Bs Slot).
- exact(withdrawal_field_value s "ts" tx 8 (table_address r) Ts Slot). }
change(evaluate(withdrawal_write_call kind (Var Local(strlit "addr"))(Const(n2w 1)),s)=(None,t))in Run.
destruct(ordinary_call_exit _ _ _ _ _ Run Logic.I)as(vs & pc & ls & sh & v & last & Args & Look & Eval & _ & ->).
change(extra.OPT_MMAP(eval s)[writer_field kind;Var Local(strlit "addr");Const(n2w 1)]=Some vs)in Args.
cbn[extra.OPT_MMAP eval]in Args;unfold has_word in Addr;rewrite Dest,Addr in Args;injection Args as <-.
unfold lookup_code in Look;rewrite(proj1 M),(withdrawal_writer_lookup kind)in Look.
destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
assert(Eq:writer_body kind=function_body guestFn_htab_set)by(destruct block;reflexivity);rewrite Eq in Eval.
lazymatch type of Eval with evaluate(_,?st)=_=>set(en:=st)in * end.
assert(Same:state_frame en=state_frame s)by(reflexivity).
assert(Ge:active_block_transaction_tables en bs pl rows n bo arr tx log builder)by(exact Group).
pose proof(withdrawal_scan_catalog_frame s en bs pl rows n bo arr tx log buf cell directory floor Same Catalog)as Ce.
assert(De:gas_cell en base(record_offset row)=Word(table_address r))by(exact(proj2 Slot)).
assert(Fit:w2n addr+record_key_size row<=dimword 64)by(rewrite Width;pose proof(w2n_lt bs);lia).
set(owns:=plus_tx_record(withdrawal_block_regions bs pl rows n log bo arr builder tx)tx).
assert(Query:forall a,query_words addr(record_key_size row)a ->exists b len,owns b len /\contained_word b len a).
{ intros a In;rewrite Width in In.
refine(preblock_query_covered bs pl rows n log bo arr builder tx addr 20 ltac:(unfold sourceBase in Lo;lia)
Near ltac:(pose proof(w2n_lt hp);lia) a In). }
assert(Tab:has_word en(strlit "t")(table_address r))by(destruct block;reflexivity).
assert(K:has_word en(strlit "key")addr)by(destruct block;reflexivity).
assert(V:has_word en(strlit "value")(n2w 1))by(destruct block;reflexivity).
destruct(active_record_set en last bs pl rows n bo arr tx log builder block row _ addr(n2w 1)v Ge Member De M Tab K V Fit Query Eval)as(Tables & Keep).
split;[exact Tables|split].
- apply(withdrawal_scan_catalog_frame last (set_locals(locals s)last)bs pl rows n bo arr tx log buf cell directory floor eq_refl).
refine(withdrawal_catalog_record_set en last bs pl rows n bo arr tx log buf cell directory floor block row _ addr(n2w 1)v
Ge Ce Cell Buf Key Member De M Tab K V Fit _ Eval).
intros h xs ys B T G a Inside;destruct(Query a Inside)as(b & len & R & W);exists b,len;exact(conj(or_introl R)W).
- exact Keep.
Qed.

Theorem catalog_address_read_mark_and_words {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell directory floor
(block:bool) addr:
let builder:=BuilderKeyBuffer buf in
mapped s ->active_block_transaction_tables s bs pl rows n bo arr tx log builder ->
withdrawal_scan_catalog s bs pl rows n bo arr tx log buf cell directory floor ->
w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(block_key_address bs)+52<=w2n tx ->
sourceBase<=w2n addr ->w2n addr+20<=w2n bs ->has_word s(strlit "addr")addr ->
evaluate(catalog_read_mark block,s)=(None,t) ->
active_block_transaction_tables t bs pl rows n bo arr tx log builder /\
withdrawal_scan_catalog t bs pl rows n bo arr tx log buf cell directory floor /\
(forall a,88<=w2n a ->w2n a+8<=w2n bs ->memory t a=memory s a).
Proof.
intros builder M Group Catalog Cell Buf Key Lo Near Addr Run.
destruct(catalog_address_read_mark_and_regions s t bs pl rows n bo arr tx log buf cell directory floor block addr
M Group Catalog Cell Buf Key Lo Near Addr Run)as(Tables & Final & Keep).
split;[exact Tables|split;[exact Final|]].
intros a Low Early;apply(Keep(n2w 88)(w2n bs+80-88)a).
- left;unfold withdrawal_block_regions;right;right;right;right;right;split;reflexivity.
- unfold contained_word;change(w2n(n2w 88:word 64))with 88;lia.
Qed.
End Qz1566.

Module Qz1567.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz1566 Qz154e Qz1543 Qz1545 Qz14e9 Qz14e7 Qz14be Qzd62 Qzd6a Qz151c Qz14f2 Qz9ec Qzde3 Qz993 Qzde5 Qzcfa Qz9b7 Qz9ff Qz50 Qz684 Qza12 Qz7 Qz146f Qz29d Qz22 Qz436 Qz9e3 Qz1544 Qze63 Qz60f Qz2a0 Qz5 Qz3 Qz19d Qz7e Qz1 Qz17 Qz1d Qz2ff Qz1a3.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation opt:=(function_body guestFn_get_account_optional).

Section ActiveAccountLookup.
Context (bs pl rows count bo arr tx log buf cell directory:word64)(floor:N).
Hypothesis CellFit:w2n cell+8<=w2n bs.
Hypothesis BufFit:w2n buf+64<=w2n tx.
Hypothesis KeyFit:w2n(block_key_address bs)+52<=w2n tx.
Local Abbreviation builder := (BuilderKeyBuffer buf).
Local Definition active_catalog {F}(s:state 64 F):=
active_block_transaction_tables s bs pl rows count bo arr tx log builder /\
withdrawal_scan_catalog s bs pl rows count bo arr tx log buf cell directory floor.
Lemma active_catalog_at_frame {F}(s t:state 64 F):state_frame t=state_frame s ->active_catalog s ->active_catalog t.
Proof.
intros Frame (Group & Catalog);split.
- change(active_block_transaction_tables(state_frame t)bs pl rows count bo arr tx log builder);rewrite Frame;exact Group.
- exact(withdrawal_scan_catalog_frame s t bs pl rows count bo arr tx log buf cell directory floor Frame Catalog).
Qed.
Local Abbreviation AtFrame := active_catalog_at_frame.





Theorem active_catalog_optional_account_observe {F}(s t:state 64 F) addr rv (observe:state 64 F->Prop):
(forall x y,(forall a,88<=w2n a ->w2n a+8<=w2n bs ->memory y a=memory x a) ->observe x ->observe y) ->
mapped s ->active_catalog s ->observe s ->sourceBase<=w2n addr ->w2n addr+20<=w2n bs ->has_word s(strlit "addr")addr ->
(forall en last v,reached opt s after_block_read en ->active_catalog en ->observe en ->
evaluate(after_block_read,en)=(Some(panSem.Return v),last) ->clock t<=clock last ->active_catalog last /\observe last) ->
evaluate(opt,s)=(Some(panSem.Return rv),t) ->active_catalog t /\observe t.
Proof.
intros Preserve M W Seen Lo Hi A Witness Run.
assert(Frames:forall x y,state_frame y=state_frame x ->observe x ->observe y).
{ intros x y Same;apply Preserve;intros a _ _;exact(f_equal(fun z=>memory z a)Same). }
assert(Marks:forall x y block,mapped x ->active_catalog x ->observe x ->has_word x(strlit "addr")addr ->
evaluate(catalog_read_mark block,x)=(None,y) ->active_catalog y /\observe y).
{ intros x y block Map (Tables & Catalog) SeenX Addr Mark.
destruct(catalog_address_read_mark_and_words x y bs pl rows count bo arr tx log buf cell directory floor block addr
Map Tables Catalog CellFit BufFit KeyFit Lo Hi Addr Mark)as(New & Final & Keep).
exact(conj(conj New Final)(Preserve x y Keep SeenX)). }
destruct(returning_sequence(mark_read_call 8 "addr") _ s t rv eq_refl Run)as(u & Mark & Tail).
destruct(Marks s u false M W Seen A Mark)as(U & SeenU).
assert(Au:has_word u(strlit "addr")addr)by(unfold has_word;rewrite(discard_call_locals _ _ _ _ Mark);exact A).
assert(Here:reached opt s (after_account_mark opt)u)by(eapply reached_child;[constructor 1|apply seq_right_run;exact Mark]).
pose proof(mapped_preserved _ _ _ _ Mark M)as Mu.
destruct(optional_tail_reached_or_mark _ _ _ _ addr rv Here(proj1 Mu)Au Tail)as[Frame|(m & z & fin & v & Frame & Key & Again & Block & Rest & Final)].
- exact(conj(AtFrame u t Frame U)(Frames u t Frame SeenU)).
- assert(Mm:mapped m)by(change(mapped(state_frame m));rewrite Frame;exact Mu).
destruct(Marks m z false Mm (AtFrame u m Frame U)(Frames u m Frame SeenU)Key Again)as(Zt & SeenZ).
assert(Az:has_word z(strlit "addr")addr)by(unfold has_word;rewrite(discard_call_locals _ _ _ _ Again);exact Key).
pose proof(mapped_preserved _ _ _ _ Again Mm)as Mz.
destruct(block_lookup_frame_reached_read _ _ _ _ addr v Block(proj1 Mz)Az Rest)
as[Same|(en & f & before & last & r & Site & Entry & Ae & Record & Exit & Ab & Visit & End & Last)].
+ pose proof(eq_trans Final Same)as Result.
exact(conj(AtFrame z t Result Zt)(Frames z t Result SeenZ)).
+ assert(Me:mapped en)by(change(mapped(state_frame en));rewrite Entry;exact Mz).
destruct(returning_sequence(catalog_read_mark true)_ en f r eq_refl Record)as(u' & Mark' & Returned).
destruct(Marks en u' true Me (AtFrame z en Entry Zt)(Frames z en Entry SeenZ)Ae Mark')as(Ut & SeenU').
pose proof(eq_trans Exit(direct_return_frame _ _ _ _ Returned))as Before.
pose proof(reached_return_time _ _ _ _ Visit)as Time;rewrite Run,End in Time.
destruct(Witness before last v Visit (AtFrame u' before Before Ut)(Frames u' before Before SeenU') End Time)as(Done & SeenLast).
pose proof(eq_trans Final Last)as Result.
exact(conj(AtFrame last t Result Done)(Frames last t Result SeenLast)).
Qed.





Theorem output_active_catalog_optional_observe input ctxt s0 k out s t addr lower rv (observe:state 64 HostMemory.HostMemory->Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1d.entry_call start output_init out ->reached output_init out opt s ->
active_catalog s ->w2n bs<=floor ->w2n sponge_frontier<=w2n bs ->
sourceBase<=w2n addr ->w2n addr+20<=w2n bs ->has_word s(strlit "addr")addr ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
(forall x y,(forall a,88<=w2n a ->w2n a+8<=w2n bs ->memory y a=memory x a) ->observe x ->observe y) ->
observe s ->
(forall en last v,reached opt s after_block_read en ->active_catalog en ->lower<=clock last ->
evaluate(after_block_read,en)=(Some(panSem.Return v),last) ->observe en ->observe last) ->
evaluate(opt,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->active_catalog t /\observe t.
Proof.
intros D start Out Site St CatalogFloor Front Lo Hi A U P Preserve Seen Witness Run Time.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
apply(active_catalog_optional_account_observe s t addr rv observe Preserve
(path_mapped _ _ _ _ M (reached_trans _ _ _ _ _ _ Out Site)) St Seen Lo Hi A);[|exact Run].
intros en last v Here (Group & Catalog) SeenEn End Ct.
pose proof(reached_trans _ _ _ _ _ _ Out(reached_trans _ _ _ _ _ _ Site Here))as Visit.
destruct(output_nibble_order input ctxt s0 k out _ en D Out(reached_trans _ _ _ _ _ _ Site Here))as(owner & nib & B & Nib & Above).
pose proof Group as(h & old & fresh & H & Al & Size & _ & _ & Bs & _);rewrite Bs in B;injection B as <-.
assert(Ct':lower<=clock last)by(lia).
split;[|exact(Witness en last v Here (conj Group Catalog) Ct' End SeenEn)].
split.
- exact(withdrawal_group_witness_return input ctxt s0 k en last lower bs pl rows count bo arr tx log builder
nib v D Visit Nib Above U P Group Front End Ct').
- destruct Catalog as(h0 & parts & records & zones & Dir & Snap & Index & Floor & Bound & Regions).
assert(Geo:forall b len,directory_read_piece en h0 directory parts records zones b len ->w2n nib+64<=w2n b /\w2n sponge_frontier<=w2n b).
{ intros b len Piece.
pose proof(catalog_read_piece_floor en h0 directory parts records zones floor
(proj2(proj2(proj2(proj2(proj2 Dir))))) Floor b len Piece);lia. }
destruct(catalog_account_witness input ctxt s0 k en last lower h0 directory parts records zones bs pl rows count bo arr tx log builder
nib v D Visit Nib Above U P Group Front Dir Snap Geo End Ct')as(top & Grow & Final & Snapshot & _).
exists top,parts,records,zones;split;[exact Final|split;[exact Snapshot|split;[|exact(conj Floor(conj(ltac:(lia):floor<=w2n top)Regions))]]].
exact(catalog_index_witness_return input ctxt s0 k en last lower bs pl rows count bo arr tx log builder
nib v buf parts records zones D Visit Nib Above U P Group Index Front End Ct').
Qed.


End ActiveAccountLookup.
End Qz1567.

Module Qz1568.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz1567 Qz1557 Qzae9 Qzc2c Qz1471 Qz437 Qz60 Qz1566 Qz154e Qz1543 Qz1545 Qzde9 Qz14e9 Qz14e7 Qz14be Qzd62 Qzd6a Qz151c Qz14f2 Qz9ec Qzde3 Qz993 Qzde5 Qz9b7 Qz9ff Qz50 Qz684 Qza12 Qz146f Qz29d Qz22 Qz436 Qz9e3 Qz1544 Qze63 Qz60f Qz2a0 Qz5 Qz3 Qz19d Qz7e Qz1 Qz17 Qz1d Qz2ff Qz1a3.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Section ActiveAccountLookup.
Context (bs pl rows count bo arr tx log buf cell directory:word64)(floor:N).
Hypothesis CellFit:w2n cell+8<=w2n bs.
Hypothesis BufFit:w2n buf+64<=w2n tx.
Hypothesis KeyFit:w2n(block_key_address bs)+52<=w2n tx.
Local Abbreviation builder := (BuilderKeyBuffer buf).
Local Definition active_catalog {F}(s:state 64 F):=
active_block_transaction_tables s bs pl rows count bo arr tx log builder /\
withdrawal_scan_catalog s bs pl rows count bo arr tx log buf cell directory floor.
Local Abbreviation AtFrame := (active_catalog_at_frame bs pl rows count bo arr tx log buf cell directory floor).

Theorem output_active_catalog_account_observe input ctxt s0 k out s t addr lower rv (observe:state 64 HostMemory.HostMemory->Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1d.entry_call start output_init out ->reached output_init out (function_body guestFn_get_account)s ->
active_catalog s ->w2n bs<=floor ->w2n sponge_frontier<=w2n bs ->
sourceBase<=w2n addr ->w2n addr+20<=w2n bs ->has_word s(strlit "addr")addr ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
(forall x y,(forall a,88<=w2n a ->w2n a+8<=w2n bs ->memory y a=memory x a) ->observe x ->observe y) ->
observe s ->
(forall en last v,reached (function_body guestFn_get_account) s after_block_read en ->active_catalog en ->lower<=clock last ->
evaluate(after_block_read,en)=(Some(panSem.Return v),last) ->observe en ->observe last) ->
evaluate(function_body guestFn_get_account,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->active_catalog t /\observe t.
Proof.
intros D start Out Site W CatalogFloor Front Lo Hi A U P Preserve Seen Witness Run Time.
assert(Frames:forall x y,state_frame y=state_frame x ->observe x ->observe y).
{ intros x y Same;apply Preserve;intros a _ _;exact(f_equal(fun z=>memory z a)Same). }
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M (reached_trans _ _ _ _ _ _ Out Site))as Ms.
rewrite get_account_shape in Run,Site,Witness.
destruct(binding_returns_with_clock _ _ _ _ _ _ _ _ _ _ (reached_root _ s) Run)as(vs & pc & ls & rt & v & z & fin & Args & L & Here & Get & Next & Rest & Exit & Cl).
change(extra.OPT_MMAP(eval s)[Var Local(strlit "addr")]=Some vs)in Args;cbn[extra.OPT_MMAP eval]in Args;unfold has_word in A;rewrite A in Args;injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "get_account_optional")=Some([(strlit "addr",One)],(function_body guestFn_get_account_optional,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Ms),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Get with evaluate(_,?st)=_=>set(en:=st)in * end.
lazymatch type of Rest with evaluate(_,?st)=_=>set(b:=st)in * end.
pose proof(reached_trans _ _ _ _ _ _ Site Here)as FullHere.
pose proof(reached_trans _ _ _ _ _ _ Site Next)as FullNext.
assert(TimeZ:lower<=clock z).
{ pose proof(evaluate_clock _ _ _ _ Rest)as Le;change(clock fin<=clock z)in Le;lia. }
destruct(output_active_catalog_optional_observe bs pl rows count bo arr tx log buf cell directory floor CellFit BufFit KeyFit
input ctxt s0 k out en z addr lower v observe D Out FullHere (AtFrame s en eq_refl W) CatalogFloor Front Lo Hi eq_refl U P
Preserve (Frames s en eq_refl Seen) (fun u last r At=>Witness u last r(reached_trans _ _ _ _ _ _ Here At)) Get TimeZ)as(Z & SeenZ).
pose proof(AtFrame z b eq_refl Z)as B.
pose proof(Frames z b eq_refl SeenZ)as SeenB.
destruct(returning_sequence (If empty_sender_test empty_sender_call Skip) _ b fin rv eq_refl Rest)as(mid & Test & End).
pose proof(eq_trans Exit(direct_return_frame _ _ _ _ End))as Result.
destruct(if_or_skip _ _ _ _ Test)as[(flag & G & Nonzero & Call)| ->];[|exact(conj(AtFrame b t Result B)(Frames b t Result SeenB))].
assert(E:reached output_init out empty_sender_call b).
{ eapply reached_child;[eapply reached_child;[exact FullNext|apply seq_left_run]|].
pose proof(branch_run _ empty_sender_call Skip b _ G)as Edge;destruct(bool_decide(flag=n2w 0))eqn:V;[apply bool_decide_spec in V;contradiction|exact Edge]. }
pose proof(reached_trans _ _ _ _ _ _ Out E)as Root.
pose proof(declaration_base _ _ _ D)as Base.
split.
- apply(AtFrame mid t Result).
exact(returning_empty_account_catalog start b mid bs pl rows count bo arr tx log buf cell directory floor M Base Root
(proj1 B)(proj2 B)Front Call).
- apply(Frames mid t Result).
pose proof(proj1 B)as(hp & os & fs & Ptr & Align & High & BsFit & TxFit & _).
destruct(returning_empty_account_heap_frame start b mid hp M Base Root Ptr Align High ltac:(lia) Call)as(top & Fr & _).
destruct Fr as[Hp Stop Al Span Block Tx Domain Byte Keep].
apply(Preserve b mid);[intros a Low Early;exact(Keep a ltac:(lia))|exact SeenB].
Qed.


End ActiveAccountLookup.
End Qz1568.

Module Qz1569.
Import Base.
Import panLang.
Import panSem.
Import Qz7e Qz191 Qz248 Qz5 Qz31f.
Section Prefix.
Variable mark:prog 64->bool.
Definition cut_image p q:=p=q \/ q=before_mark mark p.
Lemma cut_child {F} p q (s t:state 64 F) a:cut_image p q ->child_run q s a t ->
exists b,child_run p s b t /\cut_image b a.
Proof.
intros [->| ->] Step;[exists a;split;[exact Step|left;reflexivity]|].
destruct p;cbn [before_mark] in Step;
match type of Step with context[if ?cond then _ else _]=>destruct cond eqn:Test end;
try solve[inversion Step];try solve[exists a;split;[exact Step|left;reflexivity]].
all:inversion Step;subst;try first[
eexists;split;[eapply dec_run;eassumption || reflexivity|right;reflexivity]|
eexists;split;[apply seq_left_run|left;reflexivity]|
eexists;split;[eapply seq_right_run;eassumption|right;reflexivity]|
eexists;split;[eapply bound_run;eassumption|left;reflexivity]|
eexists;split;[eapply continuation_run;eassumption || reflexivity|right;reflexivity]].

Qed.
Lemma cut_call p q f args:cut_image p q ->calls_here q f args ->calls_here p f args.
Proof.
intros [->| ->] Call;[exact Call|];destruct p;cbn [before_mark] in Call;
match type of Call with context[if ?cond then _ else _]=>destruct cond end;exact Call || contradiction.
Qed.
Theorem reached_cut_call {F} root (start s:state 64 F) p u q f args:
reached root start p s ->reached (before_mark mark p) s q u ->calls_here q f args ->
exists site,reached root start site u /\calls_here site f args.
Proof.
intros Orig R.
assert(Images:exists site,reached root start site u /\cut_image site q).
{ induction R as[|a v b t At (site & Path & Rel) Step].
- exists p;split;[exact Orig|right;reflexivity].
- destruct(cut_child _ _ _ _ _ Rel Step)as(next & Edge & More).
exists next;split;[eapply reached_child;eassumption|exact More]. }
destruct Images as(site & Path & Rel);intro Call;exists site;split;[exact Path|exact(cut_call _ _ _ _ Rel Call)].
Qed.
End Prefix.
End Qz1569.

Module Qz156a.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz1568 Qz1134 Qz1521 Qz14f3 Qz14d5 Qzced Qz99a Qz99b Qz6b7 Qz2f5 Qzcef Qz147d Qzd56 Qz1569 Qz46b Qz1567 Qz1557 Qzae9 Qzc2c Qz1471 Qz437 Qz1566 Qz154e Qz1543 Qz1545 Qz14e9 Qz14e7 Qz14be Qzd62 Qzd6a Qz151c Qz14f2 Qz9ec Qzde3 Qz993 Qzde5 Qz9b7 Qz9ff Qz50 Qz684 Qza12 Qz146f Qz29d Qz22 Qz436 Qz9e3 Qz1544 Qze63 Qz60f Qz2a0 Qz5 Qz3 Qz19d Qz7e Qz1 Qz17 Qz1d Qz2ff Qz1a3.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.


Lemma output_storage_key_binding input ctxt s0 k out p s:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1d.entry_call start output_init out ->reached output_init out p s ->installed_key_address s.
Proof.
intros D start Out Site;assert(C:code start=guest_table)by exact(evaluate_decls_functions _ guestAst s0 D).
destruct output_init_after_tail as(Closed & Good & Bad).
destruct(reached_cut _ _ _ Closed _ _ _ _ C Good Bad Out)as(q & st & Mark & Visit & Tail).
pose proof(reached_selected tail_marker _ _ _ _ C Visit Mark)as In;rewrite unique_initialized_tail in In;destruct In as[<-|[]].
destruct(initialized_block_key_address input ctxt s0 k st D Visit)as(bs & B & Sk).
pose proof(reached_trans _ _ _ _ _ _ Tail Site)as Full.
pose proof(path_code _ _ C _ _ Visit)as Cs.
destruct initialized_tail_checked as(_ & _ & _ & _ & Stable & Keys & _).
exists bs;split.
- rewrite(proj2(reached_keeps_key _ _ (proj1 Qzcef.block_pointer_after_init) _ _ _ _ Cs
(proj2 Qzcef.block_pointer_after_init) Full));exact B.
- rewrite(proj2(reached_keeps_key _ _ Keys _ _ _ _ Cs Stable Full));exact Sk.
Qed.

Section ExternalCode.
Context (bs pl rows count bo arr tx log buf cell directory:word64)(floor:N).
Hypothesis CellFit:w2n cell+8<=w2n bs.
Hypothesis BufFit:w2n buf+64<=w2n tx.
Hypothesis KeyEarly:w2n(block_key_address bs)+64<=w2n arr+128.
Hypothesis ArrEnd:w2n arr+128<=w2n tx.
Local Abbreviation builder := (BuilderKeyBuffer buf).
Local Definition active_catalog {F}(s:state 64 F):=
active_block_transaction_tables s bs pl rows count bo arr tx log builder /\
withdrawal_scan_catalog s bs pl rows count bo arr tx log buf cell directory floor.
Local Abbreviation AtFrame := (active_catalog_at_frame bs pl rows count bo arr tx log buf cell directory floor).
Local Abbreviation code_body := (function_body guestFn_get_code).

Theorem output_active_catalog_get_code_and_words input ctxt s0 k out s t rv:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1d.entry_call start output_init out ->reached output_init out code_body s ->
active_catalog s ->evaluate(code_body,s)=(Some(panSem.Return rv),t) ->active_catalog t /\
(forall a,88<=w2n a ->w2n a+8<=w2n bs ->memory t a=memory s a).
Proof.
intros D start Out Site (Group & Catalog) Run.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M (reached_trans _ _ _ _ _ _ Out Site))as Ms.
destruct(output_storage_key_binding input ctxt s0 k out _ s D Out Site)as(owner & Bs & Sk).
pose proof Group as(h & old & fresh & Ptr & A & Max & BsEnd & TxEnd & B & _).
rewrite B in Bs;injection Bs as <-.
pose proof(initialized_output_storage_order input ctxt s0 k out _ s _ _ D Out Site B Sk)as KeyLow.
destruct Catalog as(hp & parts & records & zones & Dir & Snap & Ix & Floor & Bound & Regions).
pose proof Regions as(_ & _ & _ & _ & Code).
destruct(catalog_indexed_get_code s t hp directory parts records zones bs pl rows count bo arr tx log builder buf rv
Ms Dir Group Ix Snap Sk ltac:(lia) ltac:(lia) KeyEarly (proj1 Code)(proj2 Code)Run)
as(top & more & Grow & Growth & Final & New & Group' & Index' & _).
split.
2:{ intros a Low Early;exact(active_code_operand s t bs pl rows count bo arr tx log builder rv a Ms Group
Sk ltac:(lia) ltac:(lia) Run Low Early). }
split;[exact Group'|].
exists top,more,records,zones;split;[exact Final|split;[exact New|split;[exact Index'|split;[exact Floor|split;[lia|]]]]].
assert(Protect:forall b n,catalog_protected_region parts records zones b n ->catalog_protected_region more records zones b n).
{ intros b n ((p & size & Cover & L & R) & Separated);split;[exists p,size;split;[exact(proj1 Growth p size Cover)|lia]|exact Separated]. }
unfold withdrawal_scan_regions in *;destruct Regions as(A1 & A2 & A3 & A4 & A5).
exact(conj(Protect _ _ A1)(conj(Protect _ _ A2)(conj(Protect _ _ A3)(conj(Protect _ _ A4)(Protect _ _ A5))))).
Qed.

Theorem output_active_catalog_get_code input ctxt s0 k out s t rv:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1d.entry_call start output_init out ->reached output_init out code_body s ->
active_catalog s ->evaluate(code_body,s)=(Some(panSem.Return rv),t) ->active_catalog t.
Proof.
intros D start Out Site Catalog Run.
exact(proj1(output_active_catalog_get_code_and_words input ctxt s0 k out s t rv D Out Site Catalog Run)).
Qed.

Theorem output_active_catalog_ext_code_observe input ctxt s0 k out s t addr lower rv (observe:state 64 HostMemory.HostMemory->Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1d.entry_call start output_init out ->reached output_init out (function_body guestFn_ext_code_of)s ->
active_catalog s ->w2n bs<=floor ->w2n sponge_frontier<=w2n bs ->
sourceBase<=w2n addr ->w2n addr+20<=w2n bs ->has_word s(strlit "addr")addr ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
(forall x y,(forall a,88<=w2n a ->w2n a+8<=w2n bs ->memory y a=memory x a) ->observe x ->observe y) ->
observe s ->
(forall en last v,reached (function_body guestFn_ext_code_of) s after_block_read en ->active_catalog en ->lower<=clock last ->
evaluate(after_block_read,en)=(Some(panSem.Return v),last) ->observe en ->observe last) ->
evaluate(function_body guestFn_ext_code_of,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->active_catalog t /\observe t.
Proof.
intros D start Out Site C Bound Front Lo Near Addr U P Preserve Seen Witness Run Time.
assert(Frames:forall x y,state_frame y=state_frame x ->observe x ->observe y).
{ intros x y Same;apply Preserve;intros a _ _;exact(f_equal(fun z=>memory z a)Same). }
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M Out)as Mo.
pose proof(path_mapped _ _ _ _ Mo Site)as Ms.
destruct(binding_returns_with_clock _ _ _ _ _ _ _ _ _ _ (reached_root _ s) Run)
as(vs & pc & ls & rt & a & mid & last & Args & Look & Account & Get & Next & Rest & Exit & Cl).
assert(Fn:FLOOKUP guest_table(strlit "get_account")=Some([(strlit "addr",One)],(function_body guestFn_get_account,One)))by(vm_compute;reflexivity).
change(extra.OPT_MMAP(eval s)[Var Local(strlit "addr")]=Some vs)in Args;cbn[extra.OPT_MMAP eval]in Args;unfold has_word in Addr;rewrite Addr in Args;injection Args as <-.
unfold lookup_code in Look;rewrite(proj1 Ms),Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Get with evaluate(_,?st)=_=>set(account_entry:=st)in * end.
lazymatch type of Rest with evaluate(_,?st)=_=>set(b:=st)in * end.
assert(TimeMid:lower<=clock mid).
{ pose proof(evaluate_clock _ _ _ _ Rest)as Le;change(clock last<=clock mid)in Le;lia. }
destruct(output_active_catalog_account_observe bs pl rows count bo arr tx log buf cell directory floor CellFit BufFit ltac:(lia)
input ctxt s0 k out account_entry mid addr lower a observe D Out (reached_trans _ _ _ _ _ _ Site Account)
(AtFrame s account_entry eq_refl C) Bound Front Lo Near eq_refl U P Preserve (Frames s account_entry eq_refl Seen)
(fun en last v At=>Witness en last v(reached_trans _ _ _ _ _ _ Account At)) Get TimeMid)as(Mid & SeenMid).
destruct(binding_returns_with_clock _ _ _ _ _ _ _ _ _ _ Next Rest)
as(args & body & ls' & sh & v & post & last' & A & L & CodeSite & CodeRun & After & Ret & Exit' & _).
assert(Def:FLOOKUP guest_table(strlit "get_code")=Some([(strlit "code_hash",One);(strlit "addr",One)],(code_body,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(path_mapped _ _ _ _ Ms Next)as Mb.
unfold lookup_code in L;rewrite(proj1 Mb),Def in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of CodeRun with evaluate(_,?st)=_=>set(code_entry:=st)in * end.
destruct(output_active_catalog_get_code_and_words input ctxt s0 k out code_entry post v D Out
(reached_trans _ _ _ _ _ _ Site CodeSite) (AtFrame mid code_entry eq_refl Mid) CodeRun)as(Done & Words).
pose proof(Preserve code_entry post Words(Frames mid code_entry eq_refl SeenMid))as SeenPost.
pose proof(eq_trans Exit(eq_trans Exit'(direct_return_frame _ _ _ _ Ret)))as Final.
exact(conj(AtFrame post t Final Done)(Frames post t Final SeenPost)).
Qed.

Theorem output_active_catalog_ext_code input ctxt s0 k out s t addr lower rv:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1d.entry_call start output_init out ->reached output_init out (function_body guestFn_ext_code_of)s ->
active_catalog s ->w2n bs<=floor ->w2n sponge_frontier<=w2n bs ->
sourceBase<=w2n addr ->w2n addr+20<=w2n bs ->has_word s(strlit "addr")addr ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
evaluate(function_body guestFn_ext_code_of,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->active_catalog t.
Proof.
intros D start Out Site C Bound Front Lo Near Addr U P Run Time.
exact(proj1(output_active_catalog_ext_code_observe input ctxt s0 k out s t addr lower rv (fun _=>True)
D Out Site C Bound Front Lo Near Addr U P (fun _ _ _ H=>H) I (fun _ _ _ _ _ _ _ H=>H) Run Time)).
Qed.
End ExternalCode.
End Qz156a.

Module Qz156b.
Import Base Classical.
Import words.
Import panSem.
Import Parameters.
Import Qzcff Qz996 Qz1443 Qz1433 Qzd63 Qz162 Qz60f Qz9c4 Qz1d Qz17 Qz5 Qz3 Qz19d Qz7e.
Open Scope N_scope.
Local Opaque evaluate.

Theorem fresh_indexed_keeps_before_block {F}(start s t:state 64 F) lower bs pl rows n bo arr:
mapped start ->base_addr start=n2w sourceBase ->
reached Qz1d.entry_call start Qz996.fresh_tx_call s ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
lower<=clock s ->indexed_block_tables s bs pl rows n bo arr ->
evaluate(Qz996.fresh_tx_call,s)=(None,t) ->
forall a,88<=w2n a ->w2n a+8<=w2n bs ->memory t a=memory s a.
Proof.
intros M B At U P Time I Run a Low Early.
destruct(fresh_call_block_frame start s t lower M B At U P Time Run)as(base & H & _ & _ & _ & _ & Keep).
destruct I as(hp & log & buf & items & r & H' & _ & _ & _ & _ & _ & _ & _ & _ & Ranges & _).
assert(Top:w2n bs+80<=w2n hp)
by(exact(proj2(proj2(Ranges bs 80 (or_introl(conj eq_refl eq_refl)))))).
unfold heap_ptr_at in H,H';rewrite H in H';injection H' as <-.
exact(Keep a Low ltac:(lia)).
Qed.
End Qz156b.

Module Qz156c.
Import Base Classical.
Import words.
Import finite_map.
Import panSem panProps.
Import string.
Import mlstring.
Import Ast.
Import SourceSemantics Parameters.
Import Qz1113 Qzaea Qz5d6 Qz19b Qz9e3 Qzd0d Qzd19 Qz162 Qz4b Qzcfa Qz9b7 Qz2f5 ProtectedGlobal Qz1 Qz60f Qz22 Qz437 Qz50 Qz1a3 Qz1d Qz17 Qz5 Qz3 Qz19d Qz7e.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation body:=(function_body guestFn_process_unchecked_system_transaction).

Theorem system_witness_keeps_target input ctxt s0 k sys s t hp target lower rv:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1d.entry_call start body sys ->
reached body sys after_block_read s ->has_word sys(strlit "target")target ->
heap_ptr_at s hp ->w2n target+8<=w2n hp ->w2n hp<=w2n heap_limit ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
evaluate(after_block_read,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->
memory t target=memory s target.
Proof.
intros D start Sys At Target Hp Fit Top U P Run Time.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
destruct(actual_allocated_system_lookup_word start sys target M (declaration_base _ _ _ D) Sys Target)
as(post & nib & _ & Nib & Nlo & Sp & _ & Post & _).
pose proof(path_code _ _ (proj1 M) _ _ Sys)as Cs.
assert(Cp:code post=guest_table)by(rewrite <-(reached_code _ _ _ _ Post);exact Cs).
assert(N:FLOOKUP(globals s)nibble_key=Some(ValWord nib)).
{ rewrite(proj2(reached_keeps_key _ _ (proj1 nibble_key_checked) body sys after_block_read s Cs ltac:(vm_compute;reflexivity) At)),
(proj2(reached_keeps_key _ _ (proj1 nibble_key_checked) post_fork post _ _ Cp ltac:(vm_compute;reflexivity) Post)).
exact Nib. }
pose proof(reached_trans _ _ _ _ _ _ Sys At)as Root.
apply(witness_word_kept s t target rv (path_code _ _ (proj1 M) _ _ Root));[|exact Run].
exact(initialized_witness_word input ctxt s0 k s t hp nib target lower rv D Root Hp Top Fit N Nlo Sp U P Run Time).
Qed.
End Qz156c.

Module Qz156d.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import Parameters.
Import Qz9be Qzafc Qz1107 Qz9bc Qz9c0 Qz5d6 Qz890 Qz9e3 Qzaea Qz436 Qz50 Qz13e5 Qz19b Qzdfe Qz9ec Qz2f5 Qz1 Qz1d Qz17 Qz5 Qz3 Qz19d Qz7e Qz1a3.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst system_fork_return.
Local Abbreviation body:=(function_body guestFn_process_unchecked_system_transaction).

Example system_builder_key_checked:keeps_key builder_key after_builder_name body=true.
Proof. vm_compute;reflexivity. Qed.

Theorem system_builder_key_frame {F}(s t:state 64 F)p:
code s=guest_table ->reached body s p t ->
FLOOKUP(globals t)builder_key=FLOOKUP(globals s)builder_key.
Proof.
intros C At.
exact(proj2(reached_keeps_key _ _ (proj1 builder_key_checks) _ _ _ _ C system_builder_key_checked At)).
Qed.










Record system_builder_geometry {F}(s:state 64 F)(bs tx arr buf:word 64)(floor:N):Prop:={
system_builder_key: FLOOKUP(globals s)builder_key=Some(ValWord buf);
system_builder_storage_key: storage_key_order bs tx;
system_builder_storage_key_bound: w2n(block_key_address bs)+64<=w2n arr+128;
system_builder_buffer_order: w2n arr+128<=w2n buf;
system_builder_buffer_alignment: aligned 3 buf;
system_builder_buffer_bound: w2n buf+64<=w2n tx;
system_builder_floor: w2n arr+128<=floor
}.
End Qz156d.

Module Qz156e.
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
Import Qz1565 Qz156a Qz1567 Qz14f7 Qz154e Qzd6a Qzd62 Qz1113 Qzd05 Qz9b6 Qz996 Qze61 Qzc2c Qz156b Qz156c Qz7 Qz436 Qz29d Qz1d Qz5 Qz3 Qz7e Qz19d Qz17 Qz2ff Qz1a3 Qz2a0 Qz60f Qz1 Qz9ec Qz50 Qz22 Qz437 Qz147d Qzdfe Qz99a Qz9b7.
Import Qz156d.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation body := (function_body guestFn_process_unchecked_system_transaction).
Local Abbreviation ext_body := (function_body guestFn_ext_code_of).
Local Abbreviation ext_site := (DecCall(strlit "code")(Comb[One;One])(strlit "ext_code_of")
[Var Local(strlit "target")]system_ext_tail).

Theorem returning_system_catalog_after_ext_code_with_journal input ctxt s0 k out sys fin lower bs pl rows n bo arr cell rv:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1d.entry_call start output_init out ->reached output_init out body sys ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
lower<=clock fin ->evaluate(body,sys)=(Some(panSem.Return rv),fin) ->
prior_withdrawal_catalog sys bo arr pl rows n bs cell ->w2n cell+8<=w2n bs ->
exists ready last tx log buf directory floor,
FLOOKUP(globals sys)(strlit "journal")=Some(ValWord log) /\
reached body sys system_ext_tail ready /\
evaluate(system_ext_tail,ready)=(Some(panSem.Return rv),last) /\
state_frame fin=state_frame last /\clock fin=clock last /\
lower<=clock ready /\w2n sponge_frontier<=w2n bs /\storage_key_order bs tx /\w2n arr+128<=floor /\
w2n arr+128<=w2n buf /\aligned 3 buf /\w2n buf+64<=w2n tx /\
active_block_transaction_tables ready bs pl rows n bo arr tx log(BuilderKeyBuffer buf) /\
withdrawal_scan_catalog ready bs pl rows n bo arr tx log buf cell directory floor /\
system_builder_geometry sys bs tx arr buf floor /\
exists target,has_word sys(strlit "target")target /\sourceBase<=w2n target /\w2n target+24<=w2n bs /\memory ready target=memory sys target.
Proof.
intros D start Out Site U P Cut Run S CellFit.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(declaration_base _ _ _ D)as Base.
pose proof(reached_trans _ _ _ _ _ _ Out Site)as At.
destruct(returning_transaction_catalog_after_fresh_with_journal start sys fin true lower bo arr pl rows n bs cell rv
M Base U P Cut At Run S CellFit)as(mid & tx & log & buf & directory & floor & JournalName & Mid & Fresh & Rest & Time &
Prior & ArrFloor & Early & Al & BufFit & Group & Catalog & BufferName).
change(evaluate(ext_site,mid)=(Some(panSem.Return rv),fin))in Rest.
change(reached body sys ext_site mid)in Mid.
pose proof(path_mapped _ _ _ _ M (reached_trans _ _ _ _ _ _ At Mid))as Mm.
destruct(returning_ext_target mid fin rv (proj1 Mm) Rest)as(target & Target).
assert(Origin:has_word sys(strlit "target")target).
{ unfold has_word in *;rewrite(discard_call_locals _ _ _ _ Fresh)in Target;exact Target. }
destruct(initialized_system_target_before_block input ctxt s0 k sys target D At Origin)as(owner & Bs & Near).
pose proof(proj1(proj1 S))as Stored.
rewrite Stored in Bs;injection Bs as <-.
destruct(actual_allocated_system_lookup_word start sys target M Base At Origin)
as(prev & nib & Ordered & Nib & Nlo & Sp & _).
assert(Lo:sourceBase<=w2n target)
by(assert(sourceBase<=w2n sponge_frontier)by(vm_compute;discriminate);lia).
destruct(binding_returns_with_clock _ _ _ _ _ _ _ _ _ _ Mid Rest)
as(vs & pc & ls & rt & ev & post & last & Args & Look & Visit & Call & Next & Tail & Frame & Clock).
cbn[extra.OPT_MMAP eval]in Args;unfold has_word in Target;rewrite Target in Args;injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "ext_code_of")=Some([(strlit "addr",One)],(ext_body,Comb[One;One])))
by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 Mm),Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?st)=_=>set(ent:=st)in * end.
lazymatch type of Tail with evaluate(_,?st)=_=>set(ready:=st)in * end.
assert(Addr:has_word ent(strlit "addr")target)by reflexivity.
assert(PostTime:lower<=clock post).
{ pose proof(evaluate_clock _ _ _ _ Tail)as Le;change(clock last<=clock post)in Le;lia. }
destruct(output_storage_key_binding input ctxt s0 k out body sys D Out Site)as(owner & B & Sk).
rewrite Stored in B;injection B as <-.
pose proof(initialized_output_storage_order input ctxt s0 k out body sys _ _ D Out Site Stored Sk)as KeyLow.
pose proof Prior as(_ & _ & _ & h & dir & parts & records & zones & keybuf & top & _ & _ & _ & _ & _ & KeyEarly & _).
assert(TargetLow:88<=w2n target)by(assert(88<=sourceBase)by(vm_compute;discriminate);lia).
assert(FreshWord:memory mid target=memory sys target).
{ assert(FreshSite:reached Qz1d.entry_call start Qz996.fresh_tx_call sys).
{ pose proof At as FreshRoot;change(reached Qz1d.entry_call start(transaction_with_catalog true)sys)in FreshRoot.
rewrite checked_transaction_fresh_prefix in FreshRoot.
eapply reached_child;[exact FreshRoot|apply seq_left_run]. }
pose proof(evaluate_clock _ _ _ _ Fresh)as Earlier.
apply(fresh_indexed_keeps_before_block start sys mid lower bs pl rows n bo arr M Base FreshSite U P
ltac:(lia) (proj1(proj2(proj2 S))) Fresh).
- exact TargetLow.
- lia. }
assert(Observed:
(active_block_transaction_tables post bs pl rows n bo arr tx log(BuilderKeyBuffer buf) /\
withdrawal_scan_catalog post bs pl rows n bo arr tx log buf cell directory floor) /\memory post target=memory sys target).
{ refine(output_active_catalog_ext_code_observe bs pl rows n bo arr tx log buf cell directory floor CellFit BufFit KeyEarly ltac:(lia)
input ctxt s0 k out ent post target lower ev (fun st=>memory st target=memory sys target) D Out
(reached_trans _ _ _ _ _ _ Site Visit)
(active_catalog_at_frame bs pl rows n bo arr tx log buf cell directory floor mid ent eq_refl (conj Group Catalog))
ltac:(lia) ltac:(lia) Lo ltac:(lia) Addr U P
(fun x y Keep Seen=>eq_trans(Keep target TargetLow ltac:(lia)) Seen) FreshWord _ Call PostTime).
intros u finish res AtWitness (Tables & _) WTime Witness Seen.
pose proof Tables as(hp & os & fs & Hp & _ & High & BsFit & TxFit & _).
exact(eq_trans(system_witness_keeps_target input ctxt s0 k sys u finish hp target lower res
D At (reached_trans _ _ _ _ _ _ Visit AtWitness) Origin Hp ltac:(lia) High U P Witness WTime) Seen). }
destruct Observed as(Done & SeenPost).
exists ready,last,tx,log,buf,directory,floor;split;[exact JournalName|];split;[exact Next|split;[exact Tail|split;[exact Frame|split;[exact Clock|]]]].
assert(T:lower<=clock ready)by(pose proof(evaluate_clock _ _ _ _ Tail);lia).
assert(Front:w2n sponge_frontier<=w2n bs)by lia.
assert(Order:storage_key_order bs tx)by(unfold storage_key_order;lia).
destruct(active_catalog_at_frame bs pl rows n bo arr tx log buf cell directory floor post ready eq_refl Done)as(Tables & Final).
split;[exact T|].
split;[exact Front|].
split;[exact Order|].
split;[exact ArrFloor|].
split;[exact Early|].
split;[exact Al|].
split;[exact BufFit|].
split;[exact Tables|split;[exact Final|split]].
- constructor;assumption.
- exists target;exact(conj Origin(conj Lo(conj Near SeenPost))).
Qed.
End Qz156e.

Module Qz156f.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz156e Qz156a Qz14f7 Qz154e Qz1557 Qzd6a Qzd62 Qzd6b Qzd67 Qz13e7 Qzdfe Qz147d Qz29d Qz99a Qze68 Qze69 Qze6b Qze6c Qz516 Qz9b6 Qz4d1 Qz4be Qz1c8 Qz797 Qz1d Qz5 Qz3 Qz7e Qz19d Qz17 Qz2ff Qz1a3 Qz22 Qz2a0 Qz60f Qz1 Qz9ec Qz50 Qz162 Qz437 Qz436 Qz1551 Qz183 Qzdb Qz10f1 Qzce4 Qz4bf Qz1136.
Import Qz156d.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation body := (function_body guestFn_process_unchecked_system_transaction).

Example system_constructor_catalog_globals:
forallb(fun k=>tail_key_check k 6 path_after_ext system_ext_tail)
[strlit "bs";strlit "ts";strlit "bal_accounts";builder_index_name false]=true.
Proof. vm_compute;reflexivity. Qed.

Theorem returning_system_catalog_at_wrapper_before_with_journal input ctxt s0 k out sys fin lower bs pl rows n bo arr cell rv:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1d.entry_call start output_init out ->reached output_init out body sys ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
lower<=clock fin ->evaluate(body,sys)=(Some(panSem.Return rv),fin) ->
prior_withdrawal_catalog sys bo arr pl rows n bs cell ->w2n cell+8<=w2n bs ->
exists wrapper last msg tx log buf directory floor fence first,
FLOOKUP(globals sys)(strlit "journal")=Some(ValWord log) /\
reached body sys system_route wrapper /\
evaluate(system_route,wrapper)=(Some(panSem.Return rv),last) /\
state_frame fin=state_frame last /\clock fin=clock last /\
lower<=clock wrapper /\has_word wrapper(strlit "m")msg /\
w2n sponge_frontier<=w2n bs /\storage_key_order bs tx /\
w2n arr+128<=floor /\w2n arr+128<=w2n buf /\aligned 3 buf /\w2n buf+64<=w2n tx /\
active_block_transaction_tables wrapper bs pl rows n bo arr tx log(BuilderKeyBuffer buf) /\
active_message_tables wrapper bs pl rows n bo arr tx log(BuilderKeyBuffer buf) msg fence first /\
withdrawal_catalog_before wrapper bs pl rows n bo arr tx log buf cell directory floor(w2n fence) /\
leaf_table_slot wrapper msg 152 first /\
system_builder_geometry sys bs tx arr buf floor /\
exists target,has_word sys(strlit "target")target /\sourceBase<=w2n target /\w2n target+24<=w2n bs /\
gas_cell wrapper msg 24=Word target /\memory wrapper target=memory sys target.
Proof.
intros D start Out Site U P Cut Run S CellFit.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(declaration_base _ _ _ D)as Base.
pose proof(reached_trans _ _ _ _ _ _ Out Site)as At.
pose proof(path_mapped _ _ _ _ M At)as Ms.
destruct(returning_system_catalog_after_ext_code_with_journal input ctxt s0 k out sys fin lower bs pl rows n bo arr cell rv
D Out Site U P Cut Run S CellFit)
as(ready & extlast & tx & log & buf & directory & floor & JournalName & Ready & Ext & Exit & Cl & _ &
Front & KeyOrder & Floor & ArrBuf & Align & BufFit & Group & Catalog & Builder & target & Origin & TargetLow & TargetNear & TargetWord).
pose proof(path_mapped _ _ _ _ Ms Ready)as Mr.
destruct(follow_returning_tail path_after_ext system_ext_tail system_route ready extlast rv
returning_system_constructor_path Ext)as(wrapper & last & Route & Wrap & Frames & Times).
pose proof(route_reaches _ _ _ _ _ Route)as From.
pose proof(reached_trans _ _ _ _ _ _ Ready From)as W.
pose proof(reached_trans _ _ _ _ _ _ At W)as Full.
pose proof Group as(hp & old & fresh & Ptr & A & Hi & BsFit & TxFit & Bs & _).
destruct(environment_memory_at_wrapper sys ready wrapper hp Ms Mr Ptr Hi Ready Route)
as(msg & Name & LowMsg & (next & Hn & Span) & Keep).
pose proof(system_wrapper_heap_alignment start wrapper next M Base Full Hn)as Aln.
assert(Time:lower<=clock wrapper)by(pose proof(evaluate_clock _ _ _ _ Wrap);lia).
destruct(initialized_warm_pair input ctxt s0 k wrapper msg lower D Full U P Time Name)
as(first & ak & stop & P1 & P2 & BaseF & BeforeF & GapF & Cold & Storage).
pose proof(proj1 Storage)as Hs;unfold heap_ptr_at in Hs;rewrite Hn in Hs;injection Hs as <-.
assert(Dom:memaddrs wrapper=memaddrs ready)by exact(reached_domain _ _ _ _ From).
pose proof(Qz797.reached_byte_order _ _ _ _ From)as Byte.
assert(Keys:forall key,List.In key [strlit "bs";strlit "ts";strlit "bal_accounts";builder_index_name false] ->
FLOOKUP(globals wrapper)key=FLOOKUP(globals ready)key).
{ intros key In;pose proof system_constructor_catalog_globals as Reflected.
rewrite List.forallb_forall in Reflected.
exact(tail_key_check_sound _ _ _ _ _ _ _ (proj1 Mr)(Reflected key In)Route). }
pose proof(withdrawal_catalog_before_seed ready hp bs pl rows n bo arr tx log buf cell directory floor
(w2n hp) Catalog Ptr (N.le_refl _))as Before.
destruct(active_catalog_older_frame_before ready wrapper hp next bs pl rows n bo arr tx log buf cell directory floor
(w2n hp) Mr Group Before Ptr Hn Aln ltac:(lia) Dom Byte (fun a _ H=>Keep a H) Keys)as(WGroup & WCatalog).
pose proof(install_message_tables ready wrapper bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg hp first ak next
Group Ptr LowMsg Dom Byte Keep (Keys _ (or_introl eq_refl)) (Keys _ (or_intror(or_introl eq_refl)))
P1 P2 BaseF BeforeF GapF Cold Storage)as Active.
destruct(recover_relative_route _ _ _ _ body start sys wrapper system_prefix_to_out ltac:(vm_compute;reflexivity)
(proj1 M) At W)as(parent & Self & Path).
pose proof(system_body_same_entry sys parent (proj1 Ms) Self)as <-.
assert(Target:has_word wrapper(strlit "target")target).
{ unfold has_word;rewrite(lexical_slot _ _ _ _ (strlit "target") _ _ system_prefix_to_out
ltac:(vm_compute;reflexivity) (proj1 Ms) Path);exact Origin. }
pose proof(system_message_target_binding start wrapper msg target lower M Base Full U P Time Name Target)as Address.
exists wrapper,last,msg,tx,log,buf,directory,floor,hp,first;split;[exact JournalName|];split;[exact W|split;[exact Wrap|]].
split;[now rewrite Exit|split;[lia|split;[exact Time|split;[exact Name|split;[exact Front|]]]]].
split;[exact KeyOrder|split;[exact Floor|split;[exact ArrBuf|split;[exact Align|split;[exact BufFit|]]]]].
split;[exact WGroup|split;[exact Active|split;[exact WCatalog|split;[exact P1|split;[exact Builder|]]]]].
exists target;split;[exact Origin|split;[exact TargetLow|split;[exact TargetNear|split;[exact Address|]]]].
now rewrite Keep by lia.
Qed.

Theorem returning_system_catalog_at_wrapper_before input ctxt s0 k out sys fin lower bs pl rows n bo arr cell rv:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1d.entry_call start output_init out ->reached output_init out body sys ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
lower<=clock fin ->evaluate(body,sys)=(Some(panSem.Return rv),fin) ->
prior_withdrawal_catalog sys bo arr pl rows n bs cell ->w2n cell+8<=w2n bs ->
exists wrapper last msg tx log buf directory floor fence first,
reached body sys system_route wrapper /\
evaluate(system_route,wrapper)=(Some(panSem.Return rv),last) /\
state_frame fin=state_frame last /\clock fin=clock last /\
lower<=clock wrapper /\has_word wrapper(strlit "m")msg /\
w2n sponge_frontier<=w2n bs /\storage_key_order bs tx /\
w2n arr+128<=floor /\w2n arr+128<=w2n buf /\aligned 3 buf /\w2n buf+64<=w2n tx /\
active_block_transaction_tables wrapper bs pl rows n bo arr tx log(BuilderKeyBuffer buf) /\
active_message_tables wrapper bs pl rows n bo arr tx log(BuilderKeyBuffer buf) msg fence first /\
withdrawal_catalog_before wrapper bs pl rows n bo arr tx log buf cell directory floor(w2n fence) /\
leaf_table_slot wrapper msg 152 first /\
system_builder_geometry sys bs tx arr buf floor /\
exists target,has_word sys(strlit "target")target /\sourceBase<=w2n target /\w2n target+24<=w2n bs /\
gas_cell wrapper msg 24=Word target /\memory wrapper target=memory sys target.
Proof.
intros D start Out Site U P Cut Run S CellFit.
destruct(returning_system_catalog_at_wrapper_before_with_journal input ctxt s0 k out sys fin lower bs pl rows n bo arr cell rv D Out Site U P Cut Run S CellFit)
as(w_wrapper & w_last & w_msg & w_tx & w_log & w_buf & w_directory & w_floor & w_fence & w_first & _ & Result).
exists w_wrapper,w_last,w_msg,w_tx,w_log,w_buf,w_directory,w_floor,w_fence,w_first;exact Result.
Qed.
End Qz156f.

Module Qz1570.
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
Import Qz1563 Qzd77 Qzd68 Qz156f Qz1558 Qz14f7 Qz154e Qzd6b Qzd6a Qzd62 Qzd86 Qzdcb Qzdc9 Qze77 Qzdfe Qze75 Qz5f5 Qz4d1 Qz3a5 Qz2a3 Qz4d6 Qz5fa Qz4d0 Qzc2c Qz159 Qz436 Qz29d Qz60f Qz2a0 Qz50 Qz1 Qz5 Qz3 Qz7e Qz19d Qz17 Qz1d Qz2ff Qz1a3 Qz22 Qz437 Qzdb Qzde9 Qz46 Qz196 Qz9ff Qz1551 Qz183.
Import Qz156d.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation body := (function_body guestFn_process_unchecked_system_transaction).

Theorem returning_system_catalog_at_reserved_process_with_journal input ctxt s0 k out sys fin lower bs pl rows n bo arr cell rv:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1d.entry_call start output_init out ->reached output_init out body sys ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
lower<=clock fin ->evaluate(body,sys)=(Some(panSem.Return rv),fin) ->
prior_withdrawal_catalog sys bo arr pl rows n bs cell ->w2n cell+8<=w2n bs ->
exists process mid frame msg te wrapper returned before last packet tx log buf directory floor fence first,
FLOOKUP(globals sys)(strlit "journal")=Some(ValWord log) /\
reached body sys message_wrapper wrapper /\
evaluate(message_wrapper,wrapper)=(Some(panSem.Return(ValWord packet)),returned) /\
reached message_wrapper wrapper process_body process /\
evaluate(process_body,process)=(Some(panSem.Return(ValWord frame)),mid) /\
reached body sys system_incorporate_then_mark before /\
evaluate(system_incorporate_then_mark,before)=(Some(panSem.Return rv),last) /\
state_frame before=state_frame returned /\state_frame fin=state_frame last /\clock fin=clock last /\
lower<=clock mid /\
has_word before(strlit "out")packet /\has_word process(strlit "msg")msg /\empty_message process msg te /\
storage_key_order bs tx /\w2n sponge_frontier<=w2n bs /\
w2n arr+128<=floor /\w2n arr+128<=w2n buf /\aligned 3 buf /\w2n buf+64<=w2n tx /\
active_block_transaction_tables process bs pl rows n bo arr tx log(BuilderKeyBuffer buf) /\
active_message_tables process bs pl rows n bo arr tx log(BuilderKeyBuffer buf) msg fence first /\
system_recipient_inputs process msg bs /\
withdrawal_catalog_before process bs pl rows n bo arr tx log buf cell directory floor(w2n fence) /\
leaf_table_slot process msg 152 first /\
system_builder_geometry sys bs tx arr buf floor /\
(exists target,has_word sys(strlit "target")target /\gas_cell process msg 24=Word target /\memory process target=memory sys target) /\
exists stop,
let owns:=add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
message_tables_owning process bs tx msg fence first owns /\
(message_tables_owning mid bs tx msg fence first owns ->
withdrawal_catalog_before mid bs pl rows n bo arr tx log buf cell directory floor(w2n fence) ->
message_tables_owning returned bs tx msg fence first owns /\
withdrawal_catalog_before returned bs pl rows n bo arr tx log buf cell directory floor(w2n fence)).
Proof.
intros D start Out Site U P Cut Run S CellFit.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qz22.declaration_domain guestAst _ s0 D)]).
pose proof(declaration_base _ _ _ D)as Base.
pose proof(reached_trans _ _ _ _ _ _ Out Site)as At.
destruct(returning_system_catalog_at_wrapper_before_with_journal input ctxt s0 k out sys fin lower bs pl rows n bo arr cell rv
D Out Site U P Cut Run S CellFit)
as(call & end_ & msg & tx & log & buf & directory & floor & fence & first & JournalName &
CallSite & Wrap & Frame & Clock & Time & Msg & Front & Order & Floor & ArrBuf & Align & BufFit & G & Warm & C & First & Builder & target & Target & TargetLow & TargetNear & TargetWord & TargetRead).
pose proof(reached_trans _ _ _ _ _ _ At CallSite)as Full.
pose proof(path_mapped _ _ _ _ M Full)as Mw.
destruct(system_message_target start call msg lower M Base Full U P Time Msg)as(ptr & Lo & Region & Field).
destruct(system_message_authorization input ctxt s0 k call msg lower D Full U P Time Msg)
as(te & _ & Gap & Sized & Link & Zero).
pose proof G as(h & old & fresh & _ & _ & _ & _ & _ & Bs & _).
pose proof(initialized_system_recipient_inputs input ctxt s0 k call msg lower bs D Full U P Time Msg Bs)as Inputs.
rewrite <-(proj1 actual_system_out_bind),(proj2 actual_system_out_bind)in CallSite,Wrap.
destruct(binding_returns_with_clock _ _ _ _ _ _ _ _ _ _ CallSite Wrap)
as(vs & pc & ls & rt & val & returned & last & Args & Lookup & E & R & Post & Tail & Exit & Cl).
assert(EvalArgs:extra.OPT_MMAP(eval call)[Var Local(strlit "m")]=Some[ValWord msg])
by(cbn[extra.OPT_MMAP eval];unfold has_word in Msg;rewrite Msg;reflexivity).
rewrite EvalArgs in Args;injection Args as <-.
pose proof(returning_bind_shape _ _ _ _ _ _ _ _ _ _ _ _ _ Wrap EvalArgs Lookup R)as Shape.
unfold lookup_code in Lookup;rewrite(proj1 Mw),output_wrapper_decl in Lookup.
destruct(_ && _)%bool in Lookup;[injection Lookup as <- <- <-|discriminate Lookup].
destruct(shaped_one val Shape)as(packet & ->).
lazymatch type of R with evaluate(_,?st)=_=>set(wrapper:=st)in * end.
assert(Message:has_word wrapper(strlit "msg")msg)by reflexivity.
set(owns:=message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first).
destruct(ordinary_wrapper_packet_reservation wrapper returned msg ptr packet bs pl rows n bo arr tx log buf cell directory floor
fence first owns (fun _ _ Own=>Own) Mw Message Region Field Lo Warm
(withdrawal_catalog_before_same_frame call wrapper bs pl rows n bo arr tx log buf cell directory floor _ eq_refl C) R)
as(process & mid & frame & top & Process & Body & Name & Prefix & Reservation & Pc & Finish).
pose proof(frame_block_tables wrapper process bs pl rows n bo arr tx log(BuilderKeyBuffer buf)packet top G Prefix)as Pg.
pose proof(frame_message_tables wrapper process bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first packet top Warm Prefix)as W.
pose proof(message_before_frame wrapper process bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first packet top Warm Prefix)as Fit.
pose proof(system_recipient_inputs_frame wrapper process msg bs packet top Inputs Prefix Fit)as Recipients.
assert(FirstAtProcess:leaf_table_slot process msg 152 first).
{ destruct Prefix as [_ _ _ _ _ _ Domain _ Keep].
destruct First as [DomainOld CellOld];split;[now rewrite Domain|].
unfold gas_cell in *;rewrite Keep;[exact CellOld|].
rewrite frame_slot_offset by(pose proof(w2n_lt packet);lia);lia. }
assert(AtTarget:gas_cell process msg 24=Word target).
{ destruct Prefix as [_ _ _ _ _ _ _ _ Keep].
unfold gas_cell in *;rewrite Keep;[exact TargetWord|].
rewrite frame_slot_offset by(pose proof(w2n_lt packet);lia);lia. }
assert(AtTargetRead:memory process target=memory sys target).
{ destruct Prefix as [_ _ _ _ _ _ _ _ Keep].
pose proof Warm as(hp & os & fs & ws & _ & _ & _ & BsFit & TxFit & Fence & _).
now rewrite Keep by lia. }
assert(Empty:empty_message process msg te).
{ destruct Prefix as [_ _ _ _ _ _ _ _ Keep].
split;[exact Sized|split;[exact Gap|]].
split;unfold gas_cell in *;rewrite Keep;first[assumption|rewrite frame_slot_offset by(pose proof(w2n_lt packet);lia);lia]. }
rewrite system_tail_shape in Post,Tail.
destruct(returning_sequence panLang.Skip _ _ _ _ eq_refl Tail)as(before & Skip & Remaining).
pose proof(reached_child _ _ _ _ _ _ Post(seq_right_run _ _ _ _ Skip))as Next.
rewrite evaluate_eqn in Skip;injection Skip as <-.
assert(BodyTime:lower<=clock mid).
{ pose proof(reached_return_time _ _ _ _ Process)as T;rewrite R,Body in T;cbn[snd]in T.
pose proof(evaluate_clock _ _ _ _ Tail)as L;change(clock last<=clock returned)in L;lia. }
exists process,mid,frame,msg,te,wrapper,returned,
(set_var(strlit "out")(ValWord packet)(set_locals(locals call)returned)),last,packet,tx,log,buf,directory,floor,fence,first;split;[exact JournalName|].
assert(ExitFrame:state_frame fin=state_frame last)by(now rewrite Frame).
assert(ExitClock:clock fin=clock last)by lia.
split;[exact E|].
split;[exact R|].
split;[exact Process|].
split;[exact Body|].
split;[exact Next|].
split;[exact Remaining|].
split;[reflexivity|].
split;[exact ExitFrame|].
split;[exact ExitClock|].
split;[exact BodyTime|].
assert(TargetData:exists target,has_word sys(strlit "target")target /\gas_cell process msg 24=Word target /\
memory process target=memory sys target)by(exists target;exact(conj Target(conj AtTarget AtTargetRead))).
exact(conj(bind_same _ _ _)(conj Name(conj Empty(conj Order(conj Front(conj Floor
(conj ArrBuf(conj Align(conj BufFit(conj Pg(conj W(conj Recipients(conj Pc(conj FirstAtProcess
(conj Builder(conj TargetData(ex_intro _ top(conj Reservation Finish)))))))))))))))))).
Qed.

Theorem returning_system_catalog_at_reserved_process input ctxt s0 k out sys fin lower bs pl rows n bo arr cell rv:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1d.entry_call start output_init out ->reached output_init out body sys ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
lower<=clock fin ->evaluate(body,sys)=(Some(panSem.Return rv),fin) ->
prior_withdrawal_catalog sys bo arr pl rows n bs cell ->w2n cell+8<=w2n bs ->
exists process mid frame msg te wrapper returned before last packet tx log buf directory floor fence first,
reached body sys message_wrapper wrapper /\
evaluate(message_wrapper,wrapper)=(Some(panSem.Return(ValWord packet)),returned) /\
reached message_wrapper wrapper process_body process /\
evaluate(process_body,process)=(Some(panSem.Return(ValWord frame)),mid) /\
reached body sys system_incorporate_then_mark before /\
evaluate(system_incorporate_then_mark,before)=(Some(panSem.Return rv),last) /\
state_frame before=state_frame returned /\state_frame fin=state_frame last /\clock fin=clock last /\
lower<=clock mid /\
has_word before(strlit "out")packet /\has_word process(strlit "msg")msg /\empty_message process msg te /\
storage_key_order bs tx /\w2n sponge_frontier<=w2n bs /\
w2n arr+128<=floor /\w2n arr+128<=w2n buf /\aligned 3 buf /\w2n buf+64<=w2n tx /\
active_block_transaction_tables process bs pl rows n bo arr tx log(BuilderKeyBuffer buf) /\
active_message_tables process bs pl rows n bo arr tx log(BuilderKeyBuffer buf) msg fence first /\
system_recipient_inputs process msg bs /\
withdrawal_catalog_before process bs pl rows n bo arr tx log buf cell directory floor(w2n fence) /\
leaf_table_slot process msg 152 first /\
system_builder_geometry sys bs tx arr buf floor /\
(exists target,has_word sys(strlit "target")target /\gas_cell process msg 24=Word target /\memory process target=memory sys target) /\
exists stop,
let owns:=add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
message_tables_owning process bs tx msg fence first owns /\
(message_tables_owning mid bs tx msg fence first owns ->
withdrawal_catalog_before mid bs pl rows n bo arr tx log buf cell directory floor(w2n fence) ->
message_tables_owning returned bs tx msg fence first owns /\
withdrawal_catalog_before returned bs pl rows n bo arr tx log buf cell directory floor(w2n fence)).
Proof.
intros D start Out Site U P Cut Run S CellFit.
destruct(returning_system_catalog_at_reserved_process_with_journal input ctxt s0 k out sys fin lower bs pl rows n bo arr cell rv D Out Site U P Cut Run S CellFit)
as(w_process & w_mid & w_frame & w_msg & w_te & w_wrapper & w_returned & w_before & w_last & w_packet & w_tx & w_log & w_buf & w_directory & w_floor & w_fence & w_first & _ & Result).
exists w_process,w_mid,w_frame,w_msg,w_te,w_wrapper,w_returned,w_before,w_last,w_packet,w_tx,w_log,w_buf,w_directory,w_floor,w_fence,w_first;exact Result.
Qed.
End Qz1570.

Module Qz1571.
Import Qzd62.
Import Qz9ff.
Import Qza15.
Import Qz60f Qzb33 Qz46 Qzb34 Qzb1e.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz7e Qz19d Qz191 Qz5f9 Qz2f5 Qz5da Qz5fa Qz5f8 Qz634 Qz630 Qz5f5 Qz3a5 Qz4b8 Qz1 Qz40a Qz5d9 Qz5db ProtectedGlobal Qz6b7 Qz5f6 Qz2f4.
Open Scope N_scope.

Import Parameters.
Import Qz99a Qz99b Qz99c Qz46c Qz5f2 Qz9b3 Qz8c Qz1a2 Qz7 Qz51 Qz7f Qz17.
Import Qz1a3 Qz516 Qz46b Qz9b4 Qz9bf Qz9c8 Qz4da Qz4d9 Qz4bf Qz4be Qz1d Qz19b Qz162 Qz4b Qz31f Qz316.
Import SourceSemantics.
Import Qz2ff Qz22 Qz43a Qz9cc Qz6b5 Qz6af Qz6b1 Qz6b0 Qz183 Qz655 Qz46 Qz431 Qz1d Qz973.
Import Qz9b5 Qz9c3 Qz681.
Local Opaque guestAst guest_table.
Import Qz9c4.
Import lemmas.
Import Qz437 Qzdb Qz1 Qz63 Qz7f Qz46 Qz9e6 Qz9e5.
Import Qz9ed Qz9e4 Qz46b Qz99b Qz9e2 Qz46c Qz792 Qza00 Qz384 Qz9a8 Qz431 Qz2ff Qz1a2 Qz194 Qz51.
Import Qza09 Qza0a Qza0b Qza02.
Import Qzb18 Qzb19.
Import Qzb35 Qzb1a.
Import Qzb36 Qzb37 Qzb51 Qzb93 Qzbd0 Qzb52 Qzb90 Qzb8f Qz7fa Qza14 Qz436.
Import Qzbd1 Qzbd4.
Import Qz31c Qzc6d Qzc76 Qzc77.
Import Qzc78 Qzca2 Qzca3 Qzc98 Qz2a0.
Import Qzca4 Qzcaa Qzca8 Qzcab Qz5ea Qz8c.
Import Qzcce Qzccf Qzc9a Qzc86 Qzc83 Qz248 Qz2c8 Qz511 Qz516 Qzc6c Qz5f Qz2f5.
Import Qzcd0 Qz1c7 Qza01.
Import Qzcd3 Qzcd2 Qz29d Qzcd6 Qzcdb.
Import Qzcdc Qzd24 Qzd25 Qzd26 Qzd27 Qzd28.
Import Qzd4a Qzd48 Qzd46 Qzd4b.
Import Qzd5c Qzd5d Qzce4 Qzce6 Qzce5 Qz50.
Import Qz9ec Qzc2f.
Import Qzd5e Qzc30 Qz9fd Qzced Qzcda Qzd5f Qzd54 Qzd57.
Import Qzc2d Qz889 Qzd60 Qz5c4.
Import Qz9f7 Qz66e Qz9fc Qz66d Qz67b.
Import alignment.
Import Qzd63 Qzd65 Qz993.
Import Qzd66 Qzd6a Qzd75 Qz6b3.
Import Qzd76.
Import Qzd6b.
Import Qzd77.
Import Qz154 Qzd78 Qzdeb Qzd6c Qzdea Qz9fa Qz2bf Qzded Qz5d3 ProtectedGlobal Qz2f5.
Import Qzefd Qz67b Qzdec Qzd54 Qzd5c Qzd64 Qzd68.


Theorem runtime_selected_segments {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first o row tab:
let owns:=message_table_regions bs pl rows n bo arr tx log builder fence first in
runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->
List.In row(owner_rows o) ->gas_cell s(owner_record o bs tx msg)(record_offset row)=Word tab ->
exists hp r,heap_ptr_at s hp /\w2n hp<=w2n heap_limit /\table_address r=tab /\reusable_instance_ready s hp r /\
apart_from owns r /\forall b len,owns b len ->88<=w2n b /\24<=len /\w2n b+len<=w2n hp.
Proof.
intros owns (hp & old & fresh & warm & H & Al & Limit & BsFit & TxFit & Floor & Top & First & Bs & Ts & Block & Tx & Warm & Group & Unique & Bounds) Member Slot.
assert(Sel:exists pre item post,(old++fresh)++warm=pre++item::post /\represents_block_row s (owner_record o bs tx msg)row item).
{ destruct o;cbn[owner_rows]in Member;cbn[owner_record].
- destruct(row_binding_member _ _ _ _ _ Block Member)as(pre & item & post & -> & Binding).
exists pre,item,(post++(fresh++warm));split;[repeat rewrite <-app_assoc;reflexivity|exact Binding].
- destruct(row_binding_member _ _ _ _ _ Tx Member)as(pre & item & post & -> & Binding).
exists(old++pre),item,(post++warm);split;[repeat rewrite <-app_assoc;reflexivity|exact Binding].
- destruct(row_binding_member _ _ _ _ _ Warm Member)as(pre & item & post & -> & Binding).
exists((old++fresh)++pre),item,post;split;[repeat rewrite <-app_assoc;reflexivity|exact Binding]. }
destruct Sel as(pre & r & post & ListEq & Bind);pose proof Bind as((_ & Field) & Size & Str).
rewrite Slot in Field;injection Field as Addr. rewrite ListEq in Unique,Group.
assert(R:List.In r(pre++r::post))by(apply in_or_app;right;left;reflexivity).
destruct(proj1 Group r R)as(Ready & Sep).
exists hp,r;repeat first[assumption|split|congruence].
Qed.
End Qz1571.

Module Qz1572.
Import Qzd63 Qzdfd Qzd6b Qz67b.
Import Qz9ff.
Import Qza15.
Import Qz60f Qzb33 Qz46 Qzb34 Qzb1e.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz7e Qz19d Qz191 Qz5f9 Qz2f5 Qz5da Qz5fa Qz5f8 Qz634 Qz630 Qz5f5 Qz3a5 Qz4b8 Qz1 Qz40a Qz5d9 Qz5db ProtectedGlobal Qz6b7 Qz5f6 Qz2f4.
Open Scope N_scope.

Import Parameters.
Import Qz99a Qz99b Qz99c Qz46c Qz5f2 Qz9b3 Qz8c Qz1a2 Qz7 Qz51 Qz7f Qz17.
Import Qz1a3 Qz516 Qz46b Qz9b4 Qz9bf Qz9c8 Qz4da Qz4d9 Qz4bf Qz4be Qz1d Qz19b Qz162 Qz4b Qz31f Qz316.
Import SourceSemantics.
Import Qz2ff Qz22 Qz43a Qz9cc Qz6b5 Qz6af Qz6b1 Qz6b0 Qz183 Qz655 Qz46 Qz431 Qz1d Qz973.
Import Qz9b5 Qz9c3 Qz681.
Local Opaque guestAst guest_table.
Import Qz9c4.
Import lemmas.
Import Qz437 Qzdb Qz1 Qz63 Qz7f Qz46 Qz9e6 Qz9e5.
Import Qz9ed Qz9e4 Qz46b Qz99b Qz9e2 Qz46c Qz792 Qza00 Qz384 Qz9a8 Qz431 Qz2ff Qz1a2 Qz194 Qz51.
Import Qza09 Qza0a Qza0b Qza02.
Import Qzb18 Qzb19.
Import Qzb35 Qzb1a.
Import Qzb36 Qzb37 Qzb51 Qzb93 Qzbd0 Qzb52 Qzb90 Qzb8f Qz7fa Qza14 Qz436.
Import Qzbd1 Qzbd4.
Import Qz31c Qzc6d Qzc76 Qzc77.
Import Qzc78 Qzca2 Qzca3 Qzc98 Qz2a0.
Import Qzca4 Qzcaa Qzca8 Qzcab Qz5ea Qz8c.
Import Qzcce Qzccf Qzc9a Qzc86 Qzc83 Qz248 Qz2c8 Qz511 Qz516 Qzc6c Qz5f Qz2f5.
Import Qzcd0 Qz1c7 Qza01.
Import Qzcd3 Qzcd2 Qz29d Qzcd6 Qzcdb.
Import Qzcdc Qzd24 Qzd25 Qzd26 Qzd27 Qzd28.
Import Qzd4a Qzd48 Qzd46 Qzd4b.
Import Qzd5c Qzd5d Qzce4 Qzce6 Qzce5 Qz50.
Import Qz9ec Qzc2f.
Import Qzd5e Qzc30 Qz9fd Qzced Qzcda Qzd5f Qzd54 Qzd57.
Import Qzc2d Qz889 Qzd60 Qz5c4.
Import Qz9f7 Qz66e Qz9fc Qz66d Qz67b.
Import alignment.
Import Qzd64 Qzd63 Qzd65 Qz993.
Import Qzd66 Qzd6a Qzd75 Qz6b3.
Import Qzd82.
Import Qzde6 Qz43d Qz31f Qz31a Qz319 Qz1ad Qzc77 Qzd0d Qzd19 Qz9e3 Qz9b7 Qzd18.
Import alignment.
Import Qzde7.
Import Qzd77.
Import Qzdea Qzd6c.
Import Qz1445 Qze1d Qze58 Qz1446.
Import Qz1455 Qz1454 Qz1453 Qz13d7 Qzcfa Qz1456 Qzf80.
Import Qz1458 Qz1459 Qz145a Qz13e6 Qz13e7.
Import Qz145c Qz13e5.
Import Qz145d.
Import Qz9dc Qz65a Qz5f6 Qz5f7 Qz9ff Qz63b Qz154.
Import Qz145e Qz145f Qz973 Qz972 Qze55 Qzefd Qz634 Qz63d Qz5f9 Qz9e5.
Import Qzefa Qzc30 Qz1571.
Import Qze74 Qzdcf Qz2ff Qz5f Qze69 Qz3a5 Qzd87 Qz4d2 Qz4d5 Qzde9 Qz1425 Qz1c8.
Import Qzd95.
Import Qz155a Qz3a4.
Definition packet_apart_at {F}(s:state 64 F)bs bo out address:=
forall hp r,heap_ptr_at s hp ->retained_read_row s hp bo out bs r ->table_address r=address ->
forall b n,retained_read_regions bs r b n ->segment_apart b n out 96.
End Qz1572.

Module Qz1573.
Import Qzde9 Qz4b Qz46.
Import Qz162.
Import Qzdca.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz1 Qz7f Qz4c Qz4d Qz3c Qz60 Qz49 Qz6f Qz29f Qza5 Qz64 Qzdb.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qz63 Qz8c Qz19b Qz195.
Import Qz3a4 Qz2f7.
Import Qze6 Qz4cc Qz3a3 Qz3e.
Import Qz4cd Qz1a2 Qz51 Qz52.
Import Qz3a5 Qz4ce Qz321 Qz1a3 Qz191 Qz17 Qz2a3 Qz7e Qzca.
Local Opaque message_wrapper route_site frame_results evaluate guest_table guestAst.
Import Qz4cf Qz2b2 Qz131.
Import Qz196 Qze5.
Import Qz4d0 Qz6d7 Qz630 Qz9d3 Qz19d Qz9e0 Qz9df Qz1a3 Qz22 Qz60f Qz5f2 Qz2a3 Qz2c9 Qz2f7 Qz4b9 Qz50.
Import Parameters SourceSemantics.
Local Opaque guest_table guestAst evaluate.
Import Qzdc9 Qz9e1 Qzd87 Qz4ba Qz4be Qz4da Qzdb.
Import Qzd6a Qzde7 Qze69 Qz2a5 Qz2ff.
Definition opening_group_key(k:mlstring):=
tail_key_check k 4 [seq_second;seq_second;declaration_tail;declaration_tail] process_body &&
call_global_check k(preserves_key k 10)frame_open_body.
Definition opening_catalog_names:=map strlit ["bs";"ts";"heap_ptr";"bal_accounts";"bal_idx_accts"].
Example opening_catalog_names_kept:forallb opening_group_key opening_catalog_names=true.
Proof. vm_compute;reflexivity. Qed.
Example opening_group_keys:forallb opening_group_key(map strlit ["bs";"ts";"heap_ptr"])=true.
Proof. vm_compute;reflexivity. Qed.
Import Qz843 Qze8b Qze89 Qze8c Qzd6b Qzd91.
Import Qz437 Qz6d1 Qzeba Qz5f Qz9d6 Qzd95 Qzc2c Qz145e Qz1572.
Lemma process_heap_after_open input ctxt s0 k lower s t frame msg hp:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1d.entry_call start(lower+1) ->saved_pair_words Qz1d.entry_call start(lower+1) ->
reached Qz1d.entry_call start process_body s ->has_word s(strlit "msg")msg ->w2n msg+176<=scratchStart ->
heap_ptr_at s hp ->aligned 3 hp ->w2n hp<=w2n heap_limit ->
evaluate(process_body,s)=(Some(panSem.Return(ValWord frame)),t) ->lower<=clock t ->
exists after last,reached process_body s process_child_tail after /\evaluate(process_child_tail,after)=(Some(panSem.Return(ValWord frame)),last) /\
lower<=clock last /\state_frame t=state_frame last /\(exists rec,FLOOKUP(globals after)(strlit "cur_cont")=Some(ValWord rec) /\scratchStart<=w2n rec /\w2n rec+24<dimword 64) /\(has_word after(strlit "child")frame /\has_word after(strlit "msg")msg) /\opened_child_layout after frame /\captured_frame_packet after frame /\
gas_cell after frame 112=panSem.Word msg /\(forall a,w2n a<scratchStart ->memory after a=memory s a) /\table_heap_frame s after hp hp /\(forall key,List.In key opening_catalog_names ->FLOOKUP(globals after)key=FLOOKUP(globals s)key) /\((forall i,i=152 \/ i=160 ->exists tab,gas_cell s msg i=Word tab /\w2n tab+88<=scratchStart) ->message_warm_handle after frame msg).
Proof.
intros D start Prior Saved Site Msg Sized H Al Hi Run Time;rename frame into child.
assert(C:code start=guest_table)by exact(evaluate_decls_functions _ guestAst s0 D).
destruct(checked_prefix_path _ _ _ _ process_open_site _ _ _ _ _ (reached_root process_body s) Run)as(b & z & Path & At & _ & E).
destruct(caller_path_exit_memory _ _ _ _ _ Path _ _ E)as(post & Same & Data);rewrite Run in Same;injection Same as <-.
destruct(caller_path_exit_frame _ _ _ _ _ Path _ _ E)as(post2 & Same2 & Frame2);rewrite Run in Same2;injection Same2 as <-.
destruct(binding_returns_with_clock _ _ _ _ _ _ _ _ _ _ At E)as(vs & pc & ls & sh & v & mid & last & A & L & Reach & Body & TailSite & Exec & ReturnFrame & ReturnClock).
pose proof(reached_trans _ _ _ _ _ _ Site At)as Root;pose proof(path_code _ _ C _ _ Root)as Cb;pose proof(mapped_body _ _ _ _ _ _ _ _ _ Cb open_decl L)as ->.
destruct(shaped_one v (returning_bind_shape _ _ _ _ _ _ _ _ _ _ _ _ _ E A L Body))as(rv & ->).
lazymatch type of Exec with evaluate(_,?st)=_=>set(after:=st)in * end.
assert(Ptr:has_word after(strlit "child")rv)by(unfold after,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
pose proof(checked_return_sound 12(strlit "child") _ (proj2 child_return_checks) after last _ rv Ptr Exec)as Value;injection Value as <-.
assert(Tick:clock b<>0)by(pose proof(returning_binding_consumes_clock _ _ _ _ _ _ _ _ E);lia).
assert(Enter:Qz7e.entry_call b(strlit "frame_open")[Var Local(strlit "msg");Const(n2w 0)] frame_open_body ls sh)by(exists vs;auto).
pose proof(f_equal fst Data:memory t=memory z)as Exit;rewrite(bind_tail_memory _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ E A L Body Exec)in Exit.
pose proof(evaluate_clock _ _ _ _ Exec)as Tm.
pose proof(inner_exit_after_outer _ _ _ _ TailSite)as Clock;rewrite Run,Exec in Clock;cbn[snd]in Clock;assert(Tl:lower<=clock last)by lia.
destruct(opened_root_layout input ctxt s0 k b ls sh mid child lower D Prior Saved Root Enter Body ltac:(unfold after in Tm;exact(N.le_trans _ _ _ Tl Tm)))as(Packet & Layout).
destruct(process_message_open_prefix s b msg Path Msg)as(Bm & Mem).
destruct(opened_root_heap_words input ctxt s0 k b ls sh mid child lower D Prior Saved Root Enter Body ltac:(unfold after in Tm;exact(N.le_trans _ _ _ Tl Tm)) msg Bm Sized)as(Link & Heap).
assert(M:mapped start)by(split;[exact C|exact(declaration_domain guestAst _ s0 D)]).
assert(CurBound:exists rec,FLOOKUP(globals after)(strlit "cur_cont")=Some(ValWord rec) /\scratchStart<=w2n rec /\w2n rec+24<dimword 64).
{ set(e:=set_locals ls(dec_clock b))in *.
pose proof(reached_trans _ _ _ _ _ _ Site Reach)as AtOpen.
pose proof(opening_uses_clock e mid _ Body)as Spent.
pose proof(opening_entry_arenas start e (lower+1) M (declaration_base _ _ _ D) Prior Saved AtOpen ltac:(unfold after in Tm;cbn [set_var set_locals clock]in Tm;lia))as Arena.
destruct(open_preserves_arenas e mid _ (path_mapped _ _ _ _ M AtOpen) Arena Body Logic.I)as(h & fp & sp & (_ & _ & S) & _ & _ & Lo & Bound & ScratchHi & _).
pose proof(proj1(frame_open_record_order e mid _ Cb Body))as Same.
exists sp;split;[change(FLOOKUP(globals mid)(strlit "cur_cont")=Some(ValWord sp));rewrite Same;exact S|].
change scratchEnd with 2965299200 in ScratchHi;change(dimword 64)with 18446744073709551616;lia. }
pose proof(caller_follows_spine _ _ _ _ _ Path)as Steps;change(follows_route [seq_second;seq_second;declaration_tail;declaration_tail] process_body s root_open b)in Steps.
assert(Keys:forall key,List.In key opening_catalog_names ->FLOOKUP(globals after)key=FLOOKUP(globals s)key).
{ intros key I;pose proof opening_catalog_names_kept as Checks;rewrite forallb_forall in Checks;specialize(Checks key I);unfold opening_group_key in Checks;apply Bool.andb_true_iff in Checks as[Prefix Open].
change(FLOOKUP(globals mid)key=FLOOKUP(globals s)key);rewrite(full_globals_sound key _ (preserves_key_sound key 10) frame_open_body Open (set_locals ls(dec_clock b)) mid _ Cb Body).
exact(tail_key_check_sound _ _ _ _ _ _ _ (path_code _ _ C _ _ Site) Prefix Steps). }
assert(Name:has_word after(strlit "msg")msg)by(unfold after,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Bm).
exists after,last;split;[exact TailSite|split;[exact Exec|split;[exact Tl|split;[exact(eq_trans Frame2 ReturnFrame)|split;[exact CurBound|split;[exact(conj Ptr Name)|split;[exact Layout|split;[exact Packet|split;[exact Link|split;[|]]]]]]]]]].
{ intros a Low;change(memory mid a=memory s a);rewrite Heap by exact Low;rewrite Mem;reflexivity. }
pose proof(path_mapped _ _ _ _ M Site)as Ms;pose proof(path_mapped _ _ _ _ Ms TailSite)as Ma.
assert(Fr:table_heap_frame s after hp hp).
{ constructor;try assumption;try lia.
- unfold heap_ptr_at;rewrite Keys;[exact H|cbn;tauto].
- apply Keys;cbn;tauto.
- apply Keys;cbn;tauto.
- now rewrite(proj2 Ma),(proj2 Ms).
- clear -TailSite;induction TailSite;[reflexivity|];rewrite <-IHTailSite;destruct H;try reflexivity;try match goal with E:evaluate(_,_) = (_,_) |- _=>exact(proj1(proj2(proj2(evaluate_invariants _ _ _ _ E))))end.
- intros a Roof;change(memory mid a=memory s a);rewrite Heap;[apply (f_equal (fun mem=>mem a)Mem)|change(w2n hp<=scratchStart)in Hi;lia]. }
split;[exact Fr|split;[exact Keys|]].
intros Handles.
destruct(Handles 152(or_introl eq_refl))as(tab & Addr & FitTab).
assert(Tabs:forall i,i=152 \/i=160 ->w2n(load_table(memory b)msg i)+32<=scratchStart).
{ intros i I;destruct(Handles i I)as(q & Slot & Fit);unfold load_table;rewrite Mem;unfold gas_cell in Slot;rewrite Slot;change(w2n q+32<=scratchStart);lia. }
assert(Slot:gas_cell b msg 152=Word tab)by(unfold gas_cell;rewrite Mem;exact Addr).
exact(opened_message_warm_handle input ctxt s0 k b ls sh mid child lower D Prior Saved Root Enter Body ltac:(unfold after in Tm;exact(N.le_trans _ _ _ Tl Tm)) msg tab Sized Bm Slot Tabs).
Qed.
Lemma active_process_open_read_frame_and_globals input ctxt s0 k lower s t frame msg te bs pl rows n bo arr tx log builder:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1d.entry_call start(lower+1) ->saved_pair_words Qz1d.entry_call start(lower+1) ->
reached Qz1d.entry_call start process_body s ->has_word s(strlit "msg")msg ->empty_message s msg te ->
active_block_transaction_tables s bs pl rows n bo arr tx log builder ->
evaluate(process_body,s)=(Some(panSem.Return(ValWord frame)),t) ->lower<=clock t ->
exists after last,reached process_body s process_child_tail after /\evaluate(process_child_tail,after)=(Some(panSem.Return(ValWord frame)),last) /\
state_frame t=state_frame last /\(exists rec,FLOOKUP(globals after)(strlit "cur_cont")=Some(ValWord rec) /\scratchStart<=w2n rec /\w2n rec+24<dimword 64) /\(has_word after(strlit "child")frame /\has_word after(strlit "msg")msg) /\opened_child_layout after frame /\captured_frame_packet after frame /\
gas_cell after frame 112=panSem.Word msg /\empty_message after msg te /\active_block_transaction_tables after bs pl rows n bo arr tx log builder /\exists hp,table_heap_frame s after hp hp /\(forall key,List.In key opening_catalog_names ->FLOOKUP(globals after)key=FLOOKUP(globals s)key) /\forall fence first,active_message_tables s bs pl rows n bo arr tx log builder msg fence first ->message_warm_handle after frame msg.
Proof.
intros D start Prior Saved Site Msg Fields G Run Time.
pose proof G as(hp & old & fresh & H & Al & Hi & _).
destruct(process_heap_after_open input ctxt s0 k lower s t frame msg hp D Prior Saved Site Msg (proj1 Fields) H Al Hi Run Time)
as(after & last & At & Ev & Cut & Exit & Cur & Names & Layout & Packet & Link & Keep & Fr & Keys & Handles).
assert(Env:empty_message after msg te).
{ destruct Fields as(Sized & OrderEnv & Cell & Zero);split;[exact Sized|split;[exact OrderEnv|]].
split;unfold gas_cell;rewrite Keep;[exact Cell|rewrite frame_slot_offset by(unfold scratchStart in Sized;change(dimword 64)with 18446744073709551616;lia);lia|exact Zero|rewrite frame_slot_offset by(pose proof(w2n_lt msg);lia);lia]. }
exists after,last;split;[exact At|split;[exact Ev|split;[exact Exit|split;[exact Cur|split;[exact Names|split;[exact Layout|split;[exact Packet|split;[exact Link|split;[exact Env|]]]]]]]]].
split;[exact(frame_block_tables s after bs pl rows n bo arr tx log builder hp hp G Fr)|].
exists hp;split;[exact Fr|split;[exact Keys|intros fence first Warm;apply Handles;exact(message_access_handles s bs tx msg fence first _ Warm)]].
Qed.
End Qz1573.

Module Qz1574.
Import Base Classical.
Import words.
Import finite_map.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz1573 Qz154e Qze9c Qz155d Qzd77 Qzeb7 Qzd6a Qzd62 Qz1557 Qz1551 Qz183 Qz46 Qzd6b Qz162 Qzde9 Qze89 Qz9e0 Qz9e1 Qz9df Qzdc9 Qz4b9 Qz2a3 Qze77 Qz13e7 Qz60f Qz2a0 Qz50 Qz1 Qzdb Qz22 Qz5 Qz3 Qz7e Qz19d Qz17 Qz1d Qz2ff Qz1a3.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Theorem process_open_before_message input ctxt s0 k lower s t frame msg te bs pl rows n bo arr tx log buf cell directory floor fence first ceiling owns:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1d.entry_call start(lower+1) ->saved_pair_words Qz1d.entry_call start(lower+1) ->
(forall b len,message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->
reached Qz1d.entry_call start process_body s ->has_word s(strlit "msg")msg ->empty_message s msg te ->
message_tables_owning s bs tx msg fence first owns ->
system_recipient_inputs s msg bs ->
withdrawal_catalog_before s bs pl rows n bo arr tx log buf cell directory floor ceiling ->
evaluate(process_body,s)=(Some(panSem.Return(ValWord frame)),t) ->lower<=clock t ->
exists after last,
reached process_body s process_child_tail after /\evaluate(process_child_tail,after)=(Some(panSem.Return(ValWord frame)),last) /\
state_frame t=state_frame last /\
(exists rec,FLOOKUP(globals after)(strlit "cur_cont")=Some(ValWord rec) /\scratchStart<=w2n rec /\w2n rec+24<dimword 64) /\
has_word after(strlit "child")frame /\has_word after(strlit "msg")msg /\
opened_child_layout after frame /\captured_frame_packet after frame /\gas_cell after frame 112=panSem.Word msg /\
empty_message after msg te /\message_warm_handle after frame msg /\system_recipient_inputs after msg bs /\
active_block_transaction_tables after bs pl rows n bo arr tx log(BuilderKeyBuffer buf) /\
message_tables_owning after bs tx msg fence first owns /\
withdrawal_catalog_before after bs pl rows n bo arr tx log buf cell directory floor ceiling /\
(leaf_table_slot s msg 152 first ->leaf_table_slot after msg 152 first) /\
(forall i,i<=168 ->gas_cell after msg i=gas_cell s msg i) /\
(forall a,w2n a+8<=w2n msg ->memory after a=memory s a).
Proof.
intros D start U P Cover Site Name Empty Tables Recipient Catalog Run Time.
pose proof(message_group_block_rows s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first owns Cover Tables)as Group.
pose proof(narrow_message_tables s bs tx msg fence first owns _ Cover Tables)as Warm.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qz22.declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M Site)as Ms.
destruct(active_process_open_read_frame_and_globals input ctxt s0 k lower s t frame msg te bs pl rows n bo arr tx log
(BuilderKeyBuffer buf) D U P Site Name Empty Group Run Time)
as(after & last & At & Body & Exit & Cur & (Child & Message) & Layout & Packet & Field & Env & Active & hp & Frame & Keys & Handles).
pose proof(message_before_frame s after bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first hp hp Warm Frame)as Fit.
pose proof(system_recipient_inputs_frame s after msg bs hp hp Recipient Frame Fit)as Recipients.
assert(Account:FLOOKUP(globals after)(strlit "bal_accounts")=FLOOKUP(globals s)(strlit "bal_accounts"))by(apply Keys;cbn;tauto).
assert(Index:FLOOKUP(globals after)(builder_index_name false)=FLOOKUP(globals s)(builder_index_name false))
by(apply Keys;cbn;tauto).
pose proof(owned_catalog_heap_frame_before s after hp hp bs pl rows n bo arr tx log buf cell directory floor
msg fence first ceiling owns Cover Ms Tables Catalog Frame Account Index) as Owned.
destruct Frame as [Hp Top Align Span _ _ Domain Byte Keep].
assert(FirstAtChild:leaf_table_slot s msg 152 first ->leaf_table_slot after msg 152 first).
{ intros [MappedSlot W];split;[now rewrite Domain|].
unfold gas_cell in *;rewrite Keep;[exact W|].
rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia. }
destruct Owned as(WarmAfter & Final).
assert(MessageFields:forall i,i<=168 ->gas_cell after msg i=gas_cell s msg i).
{ intros i Offset;unfold gas_cell;apply Keep.
rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia. }
assert(BeforeBlock:forall a,w2n a+8<=w2n msg ->memory after a=memory s a).
{ intros a Early;apply Keep;lia. }
exists after,last;split;[exact At|split;[exact Body|split;[exact Exit|split;[exact Cur|]]]].
exact(conj Child(conj Message(conj Layout(conj Packet(conj Field(conj Env(conj(Handles fence first Warm)
(conj Recipients(conj Active(conj WarmAfter(conj Final(conj FirstAtChild(conj MessageFields BeforeBlock))))))))))))).
Qed.

Theorem process_open_preserves_owned_before input ctxt s0 k lower s t frame msg te bs pl rows n bo arr tx log buf cell directory floor fence first ceiling owns:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1d.entry_call start(lower+1) ->saved_pair_words Qz1d.entry_call start(lower+1) ->
(forall b len,message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->
reached Qz1d.entry_call start process_body s ->has_word s(strlit "msg")msg ->empty_message s msg te ->
message_tables_owning s bs tx msg fence first owns ->
system_recipient_inputs s msg bs ->
withdrawal_catalog_before s bs pl rows n bo arr tx log buf cell directory floor ceiling ->
evaluate(process_body,s)=(Some(panSem.Return(ValWord frame)),t) ->lower<=clock t ->
exists after last,
reached process_body s process_child_tail after /\evaluate(process_child_tail,after)=(Some(panSem.Return(ValWord frame)),last) /\
state_frame t=state_frame last /\
(exists rec,FLOOKUP(globals after)(strlit "cur_cont")=Some(ValWord rec) /\scratchStart<=w2n rec /\w2n rec+24<dimword 64) /\
has_word after(strlit "child")frame /\has_word after(strlit "msg")msg /\
opened_child_layout after frame /\captured_frame_packet after frame /\gas_cell after frame 112=panSem.Word msg /\
empty_message after msg te /\message_warm_handle after frame msg /\system_recipient_inputs after msg bs /\
active_block_transaction_tables after bs pl rows n bo arr tx log(BuilderKeyBuffer buf) /\
message_tables_owning after bs tx msg fence first owns /\
withdrawal_catalog_before after bs pl rows n bo arr tx log buf cell directory floor ceiling /\
(leaf_table_slot s msg 152 first ->leaf_table_slot after msg 152 first) /\
(forall i,i<=168 ->gas_cell after msg i=gas_cell s msg i) /\
(forall a,w2n a+8<=w2n bs ->memory after a=memory s a).
Proof.
intros D start U P Cover Site Name Empty Tables Recipient Catalog Run Time.
destruct(process_open_before_message input ctxt s0 k lower s t frame msg te bs pl rows n bo arr tx log buf cell directory floor fence first ceiling owns
D U P Cover Site Name Empty Tables Recipient Catalog Run Time)as(after & last & At & E & Exit & Cur & Child & Msg & Layout & Packet & Slot & Env & Handle & Inputs & Group & Warm & Scans & Leaf & Fields & Keep).
exists after,last;split;[exact At|split;[exact E|split;[exact Exit|split;[exact Cur|]]]].
refine(conj Child(conj Msg(conj Layout(conj Packet(conj Slot(conj Env(conj Handle(conj Inputs(conj Group(conj Warm(conj Scans(conj Leaf(conj Fields _))))))))))))).
destruct Tables as(hp & os & fs & ws & _ & _ & _ & L & R & Fence & _);intros a Bound;apply Keep;lia.
Qed.
End Qz1574.

Module Qz1575.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Qz154e Qz155d Qz1562 Qzd77 Qzeb7 Qz13e7 Qzd6a Qzd62 Qz1557 Qz1551 Qz183 Qz1567 Qzd6b Qzde9 Qze89 Qz9e0 Qzdc9 Qz4c6 Qze7a Qz4b9 Qz2a3 Qze77 Qzebc Qze8e Qz2e4 Qzebd Qz390 Qz2a5 Qz38f Qz4ab Qzd8a Qz51 Qz797 Qz1c8 Qz162 Qzdb Qz5 Qz3 Qz7e Qz19d Qz17 Qz1d Qz2ff Qz1a3 Qz50.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Theorem system_prepare_dispatch_with_outcome {F}(s t:state 64 F)child msg te bs pl rows n bo arr tx log buf cell directory floor fence first ceiling owns:
mapped s ->opened_child_layout s child ->gas_cell s child 112=Word msg ->empty_message s msg te ->
system_recipient_inputs s msg bs ->message_warm_handle s child msg ->
(forall b len,message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->
message_tables_owning s bs tx msg fence first owns ->
withdrawal_catalog_before s bs pl rows n bo arr tx log buf cell directory floor ceiling ->
evaluate(process_child_tail,s)=(Some(panSem.Return(ValWord child)),t) ->
journal_child_exit false s s t (ValWord child) \/
exists raised dispatch ended val finish,
(reached process_child_tail s dispatch_body dispatch /\
evaluate(dispatch_body,dispatch)=(preparation_outcome raised val,ended) /\state_frame finish=state_frame ended /\
journal_child_exit raised s finish t (ValWord child) /\
FLOOKUP(globals dispatch)(strlit "ev")=Some(ValWord child) /\gas_cell dispatch child 112=Word msg /\
system_recipient_inputs dispatch msg bs /\message_warm_handle dispatch child msg /\
active_block_transaction_tables dispatch bs pl rows n bo arr tx log(BuilderKeyBuffer buf) /\
message_tables_owning dispatch bs tx msg fence first owns /\
withdrawal_catalog_before dispatch bs pl rows n bo arr tx log buf cell directory floor ceiling /\
(leaf_table_slot s msg 152 first ->leaf_table_slot dispatch msg 152 first) /\
active_child finish child /\
FLOOKUP(globals finish)(strlit "journal_n")=FLOOKUP(globals s)(strlit "journal_n") /\
(exists depth,reached process_child_tail s preparation s /\
reached preparation s depth_prepare depth /\memory_globals depth=memory_globals s /\
reached depth_prepare depth dispatch_body dispatch /\state_frame dispatch=state_frame depth)) /\
(raised=true ->evaluate(preparation,s)=(Some(panSem.Return(ValWord child)),t)).
Proof.
intros M (Rec & Ev & _) Link (Size & Gap & Env & Zero) Inputs Handle Cover Warm C Run.
destruct(journal_child_preparation_path_with_outcome s t (ValWord child)(proj1 M) Run)
as[Skip|(raised & depth & finish & rv & Prep & Visit & Eq & PrepRun & Exit & Outcome)];[now left|right].
pose proof(reached_trans _ _ _ _ _ _ Prep Visit)as Depth.
pose proof(path_mapped _ _ _ _ M Depth)as Md.
pose proof(f_equal fst Eq:memory depth=memory s)as Mem.
pose proof(f_equal snd Eq:globals depth=globals s)as Globals.
assert(Dom:memaddrs depth(child+n2w 112)%w)by(apply(scalar_frame_access depth child 112 Md Rec);[lia|reflexivity]).
assert(Ed:FLOOKUP(globals depth)(strlit "ev")=Some(ValWord child))by(now rewrite Globals).
assert(L:gas_cell depth child 112=Word msg)by(unfold gas_cell;now rewrite Mem).
assert(E:gas_cell depth msg 8=Word te)by(unfold gas_cell;now rewrite Mem).
assert(Z:gas_cell depth te 152=Word(n2w 0))by(unfold gas_cell;now rewrite Mem).
destruct(empty_depth_finished_dispatch raised depth finish child msg te rv (proj1 Md) Ed Dom L E Z PrepRun)
as(dispatch & ended & val & At & Frame & Eval & End).
pose proof Warm as(hp & old & fresh & warm & Ptr & Align & Hi & _).
assert(Top:heap_ptr_at depth hp)by(unfold heap_ptr_at;now rewrite Globals).
pose proof(reached_domain _ _ _ _ Depth)as Domain.
pose proof(Qz797.reached_byte_order _ _ _ _ Depth)as Byte.
assert(Fr:table_heap_frame s depth hp hp).
{ constructor.
- exact Ptr.
- exact Top.
- exact Align.
- exact(conj(N.le_refl _)Hi).
- now rewrite Globals.
- now rewrite Globals.
- exact Domain.
- exact Byte.
- intros;now rewrite Mem. }
pose proof(owned_catalog_heap_frame_before s depth hp hp bs pl rows n bo arr tx log buf cell directory floor
msg fence first ceiling owns Cover M Warm C Fr
(f_equal(fun g=>FLOOKUP g(strlit "bal_accounts"))Globals)
(f_equal(fun g=>FLOOKUP g(builder_index_name false))Globals))as Kept.
destruct(@catalog_message_before_at_frame F bs pl rows n bo arr tx log buf cell directory msg fence first floor owns
ceiling depth dispatch Frame Kept)as(WarmE & Bound).
pose proof(message_group_block_rows dispatch bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first owns Cover WarmE)as Active.
assert(Ready:system_recipient_inputs dispatch msg bs).
{ change(system_recipient_inputs(state_frame dispatch)msg bs);rewrite Frame;change(system_recipient_inputs depth msg bs).
unfold system_recipient_inputs,gas_cell in *;now rewrite Mem. }
assert(WarmHandle:message_warm_handle dispatch child msg).
{ change(message_warm_handle(state_frame dispatch)child msg);rewrite Frame;change(message_warm_handle depth child msg).
unfold message_warm_handle,gas_cell in *;now rewrite Globals,Mem. }
assert(De:FLOOKUP(globals dispatch)(strlit "ev")=Some(ValWord child))
by(change(FLOOKUP(globals(state_frame dispatch))(strlit "ev")=Some(ValWord child));rewrite Frame;assumption).
assert(Dl:gas_cell dispatch child 112=Word msg)by(change(gas_cell(state_frame dispatch)child 112=Word msg);now rewrite Frame).
assert(FirstAtDispatch:leaf_table_slot s msg 152 first ->leaf_table_slot dispatch msg 152 first).
{ intros Slot;change(leaf_table_slot(state_frame dispatch)msg 152 first);rewrite Frame.
change(leaf_table_slot depth msg 152 first).
destruct Slot as [D F'];split;[now rewrite Domain|unfold gas_cell in *;now rewrite Mem]. }
assert(ChildFinish:active_child finish child).
{ unfold active_child.
rewrite(full_globals_sound _ _ (@checked_keys_sound F _) _ (proj1 depth_frame_keys) depth finish _ (proj1 Md) PrepRun);exact Ed. }
assert(DepthSlots:handler_frame_cells child).
{ apply constructor_cells;rewrite <-(proj2 Md);apply(scalar_frame_access depth child _ Md Rec);[lia|reflexivity|lia|reflexivity]. }
assert(Journal:FLOOKUP(globals finish)(strlit "journal_n")=FLOOKUP(globals s)(strlit "journal_n")).
{ rewrite <-Globals;apply(empty_depth_keeps_journal depth finish child msg te _ Md Ed Rec DepthSlots L Size E Z PrepRun).
destruct raised;reflexivity. }
exists raised,dispatch,ended,val,finish;split;[|exact Outcome].
split;[exact(reached_trans _ _ _ _ _ _ Depth At)|].
split;[exact Eval|].
split;[exact End|].
split;[exact Exit|].
split;[exact De|].
split;[exact Dl|].
split;[exact Ready|].
split;[exact WarmHandle|].
split;[exact Active|split;[exact WarmE|split;[exact Bound|split;[exact FirstAtDispatch|]]]].
split;[exact ChildFinish|split;[exact Journal|exists depth;exact(conj Prep(conj Visit(conj Eq(conj At Frame)))) ]].
Qed.
End Qz1575.

Module Qz1576.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Qz154e Qz155d Qz1562 Qzd77 Qzeb7 Qz13e7 Qzd6a Qzd62 Qz1557 Qz1551 Qz183 Qz1567 Qzd6b Qzde9 Qze89 Qz9e0 Qzdc9 Qz4c6 Qze7a Qz4b9 Qz2a3 Qze77 Qzebc Qze8e Qz2e4 Qzebd Qz390 Qz2a5 Qz38f Qz4ab Qzd8a Qz51 Qz797 Qz1c8 Qz162 Qzdb Qz5 Qz3 Qz7e Qz19d Qz17 Qz1d Qz2ff Qz1a3 Qz50.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import Qz1575.
Theorem system_prepare_dispatch_with_owned_catalog_before {F}(s t:state 64 F)child msg te bs pl rows n bo arr tx log buf cell directory floor fence first ceiling owns:
mapped s ->opened_child_layout s child ->gas_cell s child 112=Word msg ->empty_message s msg te ->
system_recipient_inputs s msg bs ->message_warm_handle s child msg ->
(forall b len,message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->
message_tables_owning s bs tx msg fence first owns ->
withdrawal_catalog_before s bs pl rows n bo arr tx log buf cell directory floor ceiling ->
evaluate(process_child_tail,s)=(Some(panSem.Return(ValWord child)),t) ->
journal_child_exit false s s t (ValWord child) \/
exists raised dispatch ended val finish,
reached process_child_tail s dispatch_body dispatch /\
evaluate(dispatch_body,dispatch)=(preparation_outcome raised val,ended) /\state_frame finish=state_frame ended /\
journal_child_exit raised s finish t (ValWord child) /\
FLOOKUP(globals dispatch)(strlit "ev")=Some(ValWord child) /\gas_cell dispatch child 112=Word msg /\
system_recipient_inputs dispatch msg bs /\message_warm_handle dispatch child msg /\
active_block_transaction_tables dispatch bs pl rows n bo arr tx log(BuilderKeyBuffer buf) /\
message_tables_owning dispatch bs tx msg fence first owns /\
withdrawal_catalog_before dispatch bs pl rows n bo arr tx log buf cell directory floor ceiling /\
(leaf_table_slot s msg 152 first ->leaf_table_slot dispatch msg 152 first) /\
active_child finish child /\
FLOOKUP(globals finish)(strlit "journal_n")=FLOOKUP(globals s)(strlit "journal_n") /\
(exists depth,reached process_child_tail s preparation s /\
reached preparation s depth_prepare depth /\memory_globals depth=memory_globals s /\
reached depth_prepare depth dispatch_body dispatch /\state_frame dispatch=state_frame depth).
Proof.
intros M Layout Link Empty Inputs Handle Cover Warm Catalog Run.
destruct(system_prepare_dispatch_with_outcome s t child msg te bs pl rows n bo arr tx log buf cell directory floor fence first ceiling owns
M Layout Link Empty Inputs Handle Cover Warm Catalog Run)as[Skip|(raised & dispatch & ended & val & finish & Facts & Outcome)].
- now left.
- right;exists raised,dispatch,ended,val,finish;exact Facts.
Qed.
End Qz1576.

Module Qz1577.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Qz1562 Qzd6b Qzd62 Qz993 Qz9ec Qzde5 Qz9b7 Qzcfa Qz2a0 Qz9ff Qz50 Qz7 Qz5 Qz3 Qz19d Qz7e Qz1 Qz17 Qz1d Qz2ff Qz1a3.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation opt:=(function_body guestFn_get_account_optional).

Section OwnedAccountLookup.
Context {F:Type}(bs pl rows count bo arr tx log buf cell directory msg fence first:word 64)(floor:N).
Variable owns:word 64->N->Prop.
Hypothesis Cover:forall b len,message_table_regions bs pl rows count bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len.
Hypothesis CellFit:w2n cell+8<=w2n bs.
Hypothesis BufFit:w2n buf+64<=w2n tx.
Hypothesis KeyFit:w2n(block_key_address bs)+52<=w2n tx.
Lemma owned_catalog_optional_observer(Catalog:state 64 F->Prop)
(AtFrame:forall s t,state_frame t=state_frame s ->Catalog s ->Catalog t)
(TransactionMark:forall s t addr,mapped s ->Catalog s ->query_owned owns addr ->has_word s(strlit "addr")addr ->
evaluate(mark_read_call 8 "addr",s)=(None,t) ->Catalog t)
(BlockMark:forall s t addr ret,mapped s ->Catalog s ->query_owned owns addr ->has_word s(strlit "addr")addr ->
evaluate(function_body guestFn_record_pre_state_read,s)=(Some(panSem.Return ret),t) ->Catalog t)
(s t:state 64 F) addr rv:
mapped s ->Catalog s ->query_owned owns addr ->has_word s(strlit "addr")addr ->
(forall en last v,reached opt s after_block_read en ->Catalog en ->
evaluate(after_block_read,en)=(Some(panSem.Return v),last) ->clock t<=clock last ->Catalog last) ->
evaluate(opt,s)=(Some(panSem.Return rv),t) ->Catalog t.
Proof.
intros M W Ticket A Witness Run.
destruct(returning_sequence(mark_read_call 8 "addr") _ s t rv eq_refl Run)as(u & Mark & Tail).
pose proof(TransactionMark s u addr M W Ticket A Mark)as U.
assert(Au:has_word u(strlit "addr")addr)by(unfold has_word;rewrite(discard_call_locals _ _ _ _ Mark);exact A).
assert(Here:reached opt s (after_account_mark opt)u)by(eapply reached_child;[constructor 1|apply seq_right_run;exact Mark]).
pose proof(mapped_preserved _ _ _ _ Mark M)as Mu.
destruct(optional_tail_reached_or_mark _ _ _ _ addr rv Here(proj1 Mu)Au Tail)as[Frame|(m & z & fin & v & Frame & Key & Again & Block & Rest & Final)].
- exact(AtFrame u t Frame U).
- assert(Mm:mapped m)by(change(mapped(state_frame m));rewrite Frame;exact Mu).
pose proof(TransactionMark m z addr Mm (AtFrame u m Frame U) Ticket Key Again)as Zt.
assert(Az:has_word z(strlit "addr")addr)by(unfold has_word;rewrite(discard_call_locals _ _ _ _ Again);exact Key).
pose proof(mapped_preserved _ _ _ _ Again Mm)as Mz.
destruct(block_lookup_frame_reached_read _ _ _ _ addr v Block(proj1 Mz)Az Rest)as[Same|(en & f & before & last & r & Site & Entry & Ae & Record & Exit & Ab & Visit & End & Last)].
+ exact(AtFrame z t (eq_trans Final Same)Zt).
+ assert(Me:mapped en)by(change(mapped(state_frame en));rewrite Entry;exact Mz).
pose proof(BlockMark en f addr r Me (AtFrame z en Entry Zt) Ticket Ae Record)as Ft.
pose proof(reached_return_time _ _ _ _ Visit)as Time;rewrite Run,End in Time.
exact(AtFrame last t (eq_trans Final Last)(Witness before last v Visit(AtFrame f before Exit Ft)End Time)).
Qed.




Theorem owned_catalog_optional_account_before ceiling(s t:state 64 F) addr rv:
mapped s ->catalog_message_before bs pl rows count bo arr tx log buf cell directory msg fence first floor owns ceiling s ->query_owned owns addr ->has_word s(strlit "addr")addr ->
(forall en last v,reached opt s after_block_read en ->catalog_message_before bs pl rows count bo arr tx log buf cell directory msg fence first floor owns ceiling en ->
evaluate(after_block_read,en)=(Some(panSem.Return v),last) ->clock t<=clock last ->catalog_message_before bs pl rows count bo arr tx log buf cell directory msg fence first floor owns ceiling last) ->
evaluate(opt,s)=(Some(panSem.Return rv),t) ->catalog_message_before bs pl rows count bo arr tx log buf cell directory msg fence first floor owns ceiling t.
Proof.
exact(owned_catalog_optional_observer (catalog_message_before bs pl rows count bo arr tx log buf cell directory msg fence first floor owns ceiling)
(catalog_message_before_at_frame bs pl rows count bo arr tx log buf cell directory msg fence first floor owns ceiling)
(owned_catalog_mark_transaction_before bs pl rows count bo arr tx log buf cell directory msg fence first floor owns Cover CellFit BufFit KeyFit ceiling)
(owned_catalog_mark_block_before bs pl rows count bo arr tx log buf cell directory msg fence first floor owns Cover CellFit BufFit KeyFit ceiling)
s t addr rv).
Qed.

End OwnedAccountLookup.
End Qz1577.

Module Qz1578.
Import Base Classical.
Import words.
Import finite_map.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz1543 Qz1545 Qz154e Qz1551 Qz1550 Qz14e9 Qz14e7 Qz14be Qz14f2 Qz151c Qz13e7 Qzd6a Qzd62 Qz9fd Qz67b Qz9f7 Qz162 Qz4b Qz9e3 Qzd0d Qzd19 Qz9b7 Qz1544 Qze63 Qz436 Qz22 Qz60f Qz2a0 Qz5 Qz3 Qz19d Qz7e Qz1 Qz17 Qz1d Qz2ff Qz1a3 Qz2f5.

Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Theorem returning_catalog_witness_before input ctxt s0 k en last lower bs pl rows n bo arr tx log buf cell directory floor ceiling nib rv:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1d.entry_call start after_block_read en ->
FLOOKUP(globals en)nibble_key=Some(ValWord nib) ->w2n nib+64<=w2n bs ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
active_block_transaction_tables en bs pl rows n bo arr tx log(BuilderKeyBuffer buf) ->
w2n sponge_frontier<=w2n bs ->w2n bs<=floor ->
withdrawal_catalog_before en bs pl rows n bo arr tx log buf cell directory floor ceiling ->
evaluate(after_block_read,en)=(Some(panSem.Return rv),last) ->lower<=clock last ->
withdrawal_catalog_before last bs pl rows n bo arr tx log buf cell directory floor ceiling.
Proof.
intros D start At Nib Nlo U P G Front Floor C Run Time.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qz22.declaration_domain guestAst _ s0 D)]).
pose proof(path_code _ _ (proj1 M) _ _ At)as Code.
destruct C as(hp & parts & records & zones & Dir & Snap & Ix & Address & Bound & Regions & Reads).
pose proof G as(h & old & fresh & Ptr & _ & Hi & _).
unfold heap_ptr_at in Ptr;rewrite(proj1 Dir)in Ptr;injection Ptr as <-.
assert(Geo:forall b len,directory_read_piece en hp directory parts records zones b len ->
w2n nib+64<=w2n b /\w2n sponge_frontier<=w2n b).
{ intros b len Piece.
pose proof(catalog_read_piece_floor en hp directory parts records zones floor
(proj2(proj2(proj2(proj2(proj2 Dir))))) Address b len Piece);lia. }
destruct(catalog_account_witness input ctxt s0 k en last lower hp directory parts records zones bs pl rows n bo arr tx log
(BuilderKeyBuffer buf) nib rv D At Nib Nlo U P G Front Dir Snap Geo Run Time)
as(top & Span & Final & Snapshot & _).
pose proof(catalog_index_witness_return input ctxt s0 k en last lower bs pl rows n bo arr tx log (BuilderKeyBuffer buf)
nib rv buf parts records zones D At Nib Nlo U P G Ix Front Run Time)as Index.
assert(Keep:forall a,w2n nib+64<=w2n a ->w2n sponge_frontier<=w2n a ->w2n a+8<=w2n hp ->memory last a=memory en a).
{ intros a A B Top;apply(witness_word_kept en last a rv Code);[|exact Run].
exact(initialized_witness_word input ctxt s0 k en last hp nib a lower rv D At (proj1 Dir) Hi Top Nib A B U P Run Time). }
assert(DirKeep:forall b len,directory_read_piece en hp directory parts records zones b len ->
forall a,contained_word b len a ->memory last a=memory en a).
{ intros b len Piece a (Lo & End).
destruct(Geo b len Piece)as(Nibble & Sponge).
pose proof(directory_piece_bounds en hp directory parts records zones Dir b len Piece)as(_ & _ & Cap).
apply Keep;lia. }
exists top,parts,records,zones;split;[exact Final|split;[exact Snapshot|split;[exact Index|]]].
split;[exact Address|split;[lia|split;[exact Regions|]]].
destruct Snap as(os & fs & Bs & Tx & Group & _).
destruct(Ix hp os fs (proj1 Dir) Bs Tx Group)as(item & Name & _ & _ & Ready & Apart & _).
assert(SameName:FLOOKUP(globals last)(builder_index_name false)=FLOOKUP(globals en)(builder_index_name false)).
{ exact(run_keeps_key _ _ (proj1 witness_preserves_index)(after_block_read,en) Code
(proj2 witness_preserves_index) _ _ Run). }
apply(catalog_reads_before_frame en last hp top directory parts parts records zones ceiling item
Dir Reads DirKeep Name SameName Ready).
pose proof Ready as(Base & Width & Wide & Content).
destruct(evaluate_invariants _ _ _ _ Run)as(Domain & _ & Byte & _).
split;[exact Base|split;[exact Width|split;[exact Wide|]]].
apply(table_contents_frame en last hp top _ _ _ (table_lanes item) _ Content Span Width eq_refl Domain Byte).
intros b len a Seg (Lo & End).
pose proof(table_contents_segments _ _ _ _ _ _ Content Base Wide b len Seg)as(Begin & _ & Cap).
pose proof(Apart (n2w 88)(w2n bs+80-88)b len (or_introl(conj eq_refl eq_refl)) Seg)as Away.
unfold segment_apart in Away;change(w2n(n2w 88:word 64))with 88 in Away.
destruct Away;apply Keep;unfold sourceBase in Base;lia.
Qed.
End Qz1578.

Module Qz1579.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz1562 Qz1577 Qz1578 Qzd6b Qzeb7 Qze90 Qz154e Qz1543 Qz1545 Qz14e9 Qz14e7 Qz14be Qzd62 Qzd6a Qz151c Qz14f2 Qz9ec Qz9b7 Qz146f Qz29d Qz22 Qz436 Qz9e3 Qz60f Qz2a0 Qz5 Qz3 Qz19d Qz7e Qz1 Qz17 Qz1d Qz2ff Qz1a3.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation opt:=(function_body guestFn_get_account_optional).
Local Abbreviation sys_body:=(function_body guestFn_process_unchecked_system_transaction).

Theorem system_owned_catalog_optional_before input ctxt s0 k out sys s t addr lower rv
bs pl rows count bo arr tx log buf cell directory msg fence first floor owns ceiling:
(forall b len,message_table_regions bs pl rows count bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->
w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(block_key_address bs)+52<=w2n tx ->
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1d.entry_call start output_init out ->reached output_init out opt s ->
reached Qz1d.entry_call start sys_body sys ->reached sys_body sys opt s ->
catalog_message_before bs pl rows count bo arr tx log buf cell directory msg fence first floor owns ceiling s ->w2n bs<=floor ->w2n sponge_frontier<=w2n bs ->
query_owned owns addr ->has_word s(strlit "addr")addr ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
evaluate(opt,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->catalog_message_before bs pl rows count bo arr tx log buf cell directory msg fence first floor owns ceiling t.
Proof.
intros Cover CellFit BufFit KeyFit D start Out Site Sys Path St CatalogFloor Front Query A U P Run Time.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qz22.declaration_domain guestAst _ s0 D)]).
refine(owned_catalog_optional_account_before bs pl rows count bo arr tx log buf cell directory msg fence first floor owns Cover CellFit BufFit KeyFit ceiling
s t addr rv (path_mapped _ _ _ _ M (reached_trans _ _ _ _ _ _ Out Site)) St Query A _ Run).
intros en last v Here (Warm & Catalog) End Ct.
pose proof(message_group_block_rows en bs pl rows count bo arr tx log(BuilderKeyBuffer buf)msg fence first owns Cover Warm)as Group.
pose proof(reached_trans _ _ _ _ _ _ Out(reached_trans _ _ _ _ _ _ Site Here))as Visit.
destruct(output_nibble_order input ctxt s0 k out _ en D Out(reached_trans _ _ _ _ _ _ Site Here))as(owner & nib & B & Nib & Above).
pose proof Group as(h & old & fresh & H & Al & Size & _ & _ & Bs & _);rewrite Bs in B;injection B as <-.
assert(Ct':lower<=clock last)by(lia).
split.
- exact(owned_message_witness_return input ctxt s0 k sys en last lower bs pl rows count bo arr tx log(BuilderKeyBuffer buf)
msg fence first owns Cover v D Sys (reached_trans _ _ _ _ _ _ Path Here) U P Warm Front End Ct').
- exact(returning_catalog_witness_before input ctxt s0 k en last lower bs pl rows count bo arr tx log buf cell directory floor
ceiling nib v D Visit Nib Above U P Group Front CatalogFloor Catalog End Ct').
Qed.
End Qz1579.

Module Qz157a.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz1579 Qz1562 Qz1557 Qzae9 Qzc2c Qz1471 Qz437 Qz154e Qzd6b Qzde8 Qzde9 Qzeb7 Qzd62 Qzd6a Qz9ec Qz29d Qz22 Qz436 Qz60 Qz50 Qza12 Qz60f Qz2a0 Qz5 Qz3 Qz19d Qz7e Qz1 Qz17 Qz1d Qz2ff Qz1a3.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation sys_body:=(function_body guestFn_process_unchecked_system_transaction).

Theorem system_owned_catalog_account_before input ctxt s0 k out sys s t addr lower rv
bs pl rows count bo arr tx log buf cell directory msg fence first floor owns ceiling:
(forall b len,message_table_regions bs pl rows count bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->
w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(block_key_address bs)+52<=w2n tx ->
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1d.entry_call start output_init out ->reached output_init out sys_body sys ->
reached sys_body sys (function_body guestFn_get_account)s ->
catalog_message_before bs pl rows count bo arr tx log buf cell directory msg fence first floor owns ceiling s ->w2n bs<=floor ->w2n sponge_frontier<=w2n bs ->
query_owned owns addr ->has_word s(strlit "addr")addr ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
evaluate(function_body guestFn_get_account,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->catalog_message_before bs pl rows count bo arr tx log buf cell directory msg fence first floor owns ceiling t.
Proof.
intros Cover CellFit BufFit KeyFit D start Out Sys Site W CatalogFloor Front Query A U P Run Time.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qz22.declaration_domain guestAst _ s0 D)]).
pose proof(reached_trans _ _ _ _ _ _ Out Sys)as SysRoot.
pose proof(path_mapped _ _ _ _ M (reached_trans _ _ _ _ _ _ SysRoot Site))as Ms.
set(Catalog:=catalog_message_before bs pl rows count bo arr tx log buf cell directory msg fence first floor owns ceiling)in *.
pose proof(@catalog_message_before_at_frame HostMemory.HostMemory bs pl rows count bo arr tx log buf cell directory msg fence first floor owns ceiling)as AtFrame.
rewrite get_account_shape in Run,Site.
destruct(binding_returns_with_clock _ _ _ _ _ _ _ _ _ _ Site Run)as(vs & pc & ls & rt & v & z & fin & Args & L & Here & Get & Next & Rest & Exit & Cl).
change(extra.OPT_MMAP(eval s)[Var Local(strlit "addr")]=Some vs)in Args;cbn[extra.OPT_MMAP eval]in Args;unfold has_word in A;rewrite A in Args;injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "get_account_optional")=Some([(strlit "addr",One)],(function_body guestFn_get_account_optional,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Ms),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Get with evaluate(_,?st)=_=>set(en:=st)in * end.
lazymatch type of Rest with evaluate(_,?st)=_=>set(b:=st)in * end.
assert(Z:Catalog z).
{ apply(system_owned_catalog_optional_before input ctxt s0 k out sys en z addr lower v bs pl rows count bo arr tx log buf cell directory msg fence first floor owns ceiling
Cover CellFit BufFit KeyFit D Out (reached_trans _ _ _ _ _ _ Sys Here) SysRoot Here (AtFrame s en eq_refl W)
CatalogFloor Front Query eq_refl U P Get).
pose proof(evaluate_clock _ _ _ _ Rest)as Le;change(clock fin<=clock z)in Le;lia. }
pose proof(AtFrame z b eq_refl Z)as B.
destruct(returning_sequence (If empty_sender_test empty_sender_call Skip) _ b fin rv eq_refl Rest)as(mid & Test & End).
apply(AtFrame mid t (eq_trans Exit(direct_return_frame _ _ _ _ End))).
destruct(if_or_skip _ _ _ _ Test)as[(flag & G & Nonzero & Call)| ->];[|exact B].
assert(E:reached sys_body sys empty_sender_call b).
{ eapply reached_child;[eapply reached_child;[exact Next|apply seq_left_run]|].
pose proof(branch_run _ empty_sender_call Skip b _ G)as Edge;destruct(bool_decide(flag=n2w 0))eqn:V;[apply bool_decide_spec in V;contradiction|exact Edge]. }
pose proof(proj1 B)as Warm.
pose proof(path_mapped _ _ _ _ M (reached_trans _ _ _ _ _ _ SysRoot E))as Mb.
pose proof(message_group_block_rows b bs pl rows count bo arr tx log(BuilderKeyBuffer buf)msg fence first owns Cover Warm)as Group.
pose proof Group as(hp & old & fresh & Ptr & Align & Hi & BsFit & TxFit & _).
destruct(returning_empty_account_heap_frame start b mid hp M (declaration_base _ _ _ D)
(reached_trans _ _ _ _ _ _ SysRoot E) Ptr Align Hi ltac:(lia) Call)
as(top & [Hp Top AlignStop Span Bg Tg Dom Byte Keep] & Keys).
split.
- exact(owned_message_tables_frame b mid bs tx msg fence first owns hp top Warm Hp Top AlignStop Span Bg Tg Dom Byte Keep).
- exact(proj2(active_catalog_older_frame_before b mid hp top bs pl rows count bo arr tx log buf cell directory floor ceiling
Mb Group (proj2 B) Hp Top AlignStop Span Dom Byte (fun a _ H=>Keep a H) Keys)).
Qed.
End Qz157a.

Module Qz157b.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import Qz1566 Qz1551 Qz1560 Qzd6a Qz9fd Qzd62 Qzd82 Qz9ec Qzdf9 Qzd66 Qzd64 Qzd63 Qz889 Qzc30 Qz6b0 Qz6b5 Qz162 Qz66d Qz67b Qz993 Qz994 Qz183 Qz50 Qzdb Qz1 Qz5 Qz3 Qz7e Qz19d Qz17 Qz1d.

Open Scope N_scope.
Local Opaque evaluate guest_table.

Theorem catalog_code_mark_before {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell directory floor ceiling:
let builder:=BuilderKeyBuffer buf in
let addr:=block_key_address bs in
mapped s ->active_block_transaction_tables s bs pl rows n bo arr tx log builder ->
withdrawal_catalog_before s bs pl rows n bo arr tx log buf cell directory floor ceiling ->
w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n addr+64<=w2n tx ->
has_word s(strlit "k")addr ->evaluate(mark_read_call 40 "k",s)=(None,t) ->
active_block_transaction_tables t bs pl rows n bo arr tx log builder /\
withdrawal_catalog_before t bs pl rows n bo arr tx log buf cell directory floor ceiling.
Proof.
intros builder addr M Group Catalog Cell Buf Key Addr Run.
pose proof Group as(hp & old & fresh & Ptr & A & Limit & BsEnd & TxEnd & Bs & Ts & Bl & Tr & _).
set(row:=Build_record_table 40 52 56 8).
assert(Member:List.In row tx_rows)by(unfold row,tx_rows;cbn[List.In];tauto).
destruct(row_binding_member s tx tx_rows fresh row Tr Member)as(pre & item & post & Cut & (Slot & _)).
destruct(returning_mark_read s t 40 "k" tx (table_address item) addr (proj1 M) Ts Slot Addr Run)
as(en & fin & rv & T & K & V & Entry & Body & Exit).
assert(Ge:active_block_transaction_tables en bs pl rows n bo arr tx log builder)
by(change(active_block_transaction_tables(state_frame en)bs pl rows n bo arr tx log builder);rewrite Entry;exact Group).
assert(Se:gas_cell en tx(record_offset row)=Word(table_address item))
by(change(gas_cell(state_frame en)tx(record_offset row)=Word(table_address item));rewrite Entry;exact(proj2 Slot)).
assert(Me:mapped en)by(change(mapped(state_frame en));rewrite Entry;exact M).
assert(Fit:w2n addr+record_key_size row<=dimword 64).
{ change(w2n addr+52<=dimword 64);pose proof(w2n_lt tx);lia. }
set(owns:=plus_tx_record(withdrawal_block_regions bs pl rows n log bo arr builder tx)tx).
assert(Query:forall a,query_words addr(record_key_size row)a ->exists b len,owns b len /\contained_word b len a).
{ intros a(j & J & ->);change(j<52)in J;exists addr,64;split;[apply active_key_region|].
unfold contained_word;rewrite(query_cell_address addr 52 j ltac:(pose proof(w2n_lt tx);lia) J).
assert(Al:aligned 3 addr)by(apply aligned_align);apply aligned_w2n in Al;change(w2n addr mod 8=0)in Al.
pose proof(N.div_mod(w2n addr)8 ltac:(discriminate));lia. }
pose proof(withdrawal_catalog_before_same_frame s en bs pl rows n bo arr tx log buf cell directory floor ceiling Entry Catalog)as Before.
pose proof(proj1(active_record_set en fin bs pl rows n bo arr tx log builder false row _ addr (n2w 1) rv
Ge Member Se Me T K V Fit Query Body))as Updated.
destruct(withdrawal_catalog_owned_record_set_before en fin bs pl rows n bo arr tx log buf cell directory floor
false row (table_address item) addr(n2w 1)rv (fun _ _=>False) ceiling Ge Before Cell Buf ltac:(change(w2n addr+52<=w2n tx);lia)
Member Se Me T K V Fit
ltac:(intros h os fs Bo Tx All a Q;destruct(Query a Q)as(b & len & R & W);exists b,len;exact(conj(or_introl R)W))
ltac:(intros;contradiction) ltac:(intros h os fs H Bo Tx All r I b l c k FalsePiece;contradiction) Body)as(Final & _).
split.
- change(active_block_transaction_tables(state_frame t)bs pl rows n bo arr tx log builder);now rewrite Exit.
- exact(withdrawal_catalog_before_same_frame fin t bs pl rows n bo arr tx log buf cell directory floor ceiling Exit Final).
Qed.
End Qz157b.

Module Qz157c.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz1513 Qz156a Qz157b Qz14ef Qz151d Qz14f2 Qz154e Qz1550 Qz1551 Qz14e7 Qz14be Qz151c Qz13e7 Qz14f3 Qzdf9 Qzd6a Qzd62 Qz9ec Qzc2d Qz9f7 Qz9fd Qz67b Qza4 Qz162 Qz147d Qz29d Qz22 Qz51 Qz5 Qz3 Qz7e Qz19d Qz1 Qz17 Qz1d Qz2ff Qz1a3.

Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Lemma active_catalog_storage_key_before {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell directory floor ceiling:
let builder:=BuilderKeyBuffer buf in
let key:=block_key_address bs in
mapped s ->active_block_transaction_tables s bs pl rows n bo arr tx log builder ->
withdrawal_catalog_before s bs pl rows n bo arr tx log buf cell directory floor ceiling ->
w2n bs+80<=w2n key ->w2n key+64<=w2n tx ->w2n key+64<=w2n arr+128 ->
globals t=globals s ->memaddrs t=memaddrs s ->be t=be s ->unchanged_around_bytes s t(w2n key)52 ->
active_block_transaction_tables t bs pl rows n bo arr tx log builder /\
withdrawal_catalog_before t bs pl rows n bo arr tx log buf cell directory floor ceiling.
Proof.
intros builder key M Group (hp & parts & records & zones & Dir & Snap & Ix & Floor & Bound & Regions & Reads)
Low End Early Globals Domain Byte Around.
pose proof Group as(h & old & fresh & Ptr & _ & _ & _ & TxFit & _).
unfold heap_ptr_at in Ptr;rewrite(proj1 Dir)in Ptr;injection Ptr as <-.
pose proof Regions as(_ & _ & _ & _ & Covered & Disjoint).
assert(DirKeep:forall b len,directory_read_piece s hp directory parts records zones b len ->
forall a,contained_word b len a ->memory t a=memory s a).
{ intros b len D a (L & H).
pose proof(catalog_pieces_apart s hp directory parts records zones key 52
(proj2(proj2(proj2(proj2(proj2 Dir))))) Covered (proj1 Disjoint) (proj2 Disjoint) b len D)as Away.
apply Around;destruct Away;lia. }
split;[exact(active_storage_key_frame s t bs pl rows n bo arr tx log builder Group Low End Globals Domain Byte Around)|].
exists hp,parts,records,zones;split.
- exact(catalog_directory_storage_key_frame s t hp directory parts records zones key M Dir Globals Domain Byte Around Covered Disjoint).
- split;[exact(catalog_snapshot_frame s t hp bs pl rows n bo arr tx log builder parts records zones Snap Low End TxFit Domain Byte Around)|].
split;[exact(separated_storage_key_index_frame s t bs pl rows n bo arr tx log builder buf parts records zones Low End Early Group Ix Globals Domain Byte Around)|].
split;[exact Floor|split;[exact Bound|split;[exact Regions|]]].
destruct Snap as(os & fs & Bs & Tx & Full & _).
destruct(Ix hp os fs (proj1 Dir) Bs Tx Full)as(item & Name & _ & Order & Ready & _).
refine(catalog_reads_before_frame s t hp hp directory parts parts records zones ceiling item
Dir Reads DirKeep Name ltac:(now rewrite Globals) Ready _).
pose proof Ready as(Base & Width & Wide & Content).
split;[exact Base|split;[exact Width|split;[exact Wide|]]].
apply(table_contents_frame s t hp hp _ _ _ (table_lanes item) _ Content (N.le_refl _) Width eq_refl Domain Byte).
intros b len a Seg (Lo & Hi);pose proof(instance_span s hp item b len Ready Seg)as(L & H).
apply Around;right;lia.
Qed.

Theorem output_active_catalog_get_code_before input ctxt s0 k out s t rv
bs pl rows n bo arr tx log buf cell directory floor ceiling:
w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(block_key_address bs)+64<=w2n arr+128 ->w2n arr+128<=w2n tx ->
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1d.entry_call start output_init out ->reached output_init out (function_body guestFn_get_code)s ->
active_block_transaction_tables s bs pl rows n bo arr tx log(BuilderKeyBuffer buf) ->
withdrawal_catalog_before s bs pl rows n bo arr tx log buf cell directory floor ceiling ->
evaluate(function_body guestFn_get_code,s)=(Some(panSem.Return rv),t) ->
active_block_transaction_tables t bs pl rows n bo arr tx log(BuilderKeyBuffer buf) /\
withdrawal_catalog_before t bs pl rows n bo arr tx log buf cell directory floor ceiling.
Proof.
intros Cell Buf Early End D start Out Site Group Catalog Run.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qz22.declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M (reached_trans _ _ _ _ _ _ Out Site))as Ms.
destruct(output_storage_key_binding input ctxt s0 k out _ s D Out Site)as(owner & Bs & Sk).
pose proof Group as(h & old & fresh & Ptr & A & Max & BsEnd & TxEnd & B & _).
rewrite B in Bs;injection Bs as <-.
pose proof(initialized_output_storage_order input ctxt s0 k out _ s _ _ D Out Site B Sk)as KeyLow.
assert(Fit:w2n(block_key_address bs)+52<=dimword 64)by(pose proof(w2n_lt tx);lia).
destruct(get_code_storage_key_transition s t (block_key_address bs) rv Ms Sk Fit Run)
as[(Data & Domain & Byte)|(u & mid & At & Key & Globals & Domain & Byte & Around & Mark & Final & DomainFinal & ByteFinal)].
- exact(active_catalog_storage_key_before s t bs pl rows n bo arr tx log buf cell directory floor ceiling
Ms Group Catalog ltac:(lia) ltac:(lia) Early (f_equal snd Data) Domain Byte (fun a _=>f_equal(fun m=>m a)(f_equal fst Data))).
- destruct(active_catalog_storage_key_before s u bs pl rows n bo arr tx log buf cell directory floor ceiling
Ms Group Catalog ltac:(lia) ltac:(lia) Early Globals Domain Byte Around)as(Gr & Before).
pose proof(path_mapped _ _ _ _ Ms At)as Mu.
destruct(catalog_code_mark_before u mid bs pl rows n bo arr tx log buf cell directory floor ceiling
Mu Gr Before Cell Buf ltac:(lia) Key Mark)as(Marked & Done).
pose proof(mapped_preserved _ _ _ _ Mark Mu)as Mm.
exact(active_catalog_storage_key_before mid t bs pl rows n bo arr tx log buf cell directory floor ceiling
Mm Marked Done ltac:(lia) ltac:(lia) Early (f_equal snd Final) DomainFinal ByteFinal (fun a _=>f_equal(fun m=>m a)(f_equal fst Final))).
Qed.
End Qz157c.

Module Qz157d.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz157a Qz1562 Qz157c Qz1551 Qzea8 Qz154e Qzd6b Qzdfe Qzeb8 Qz4c6 Qzeb7 Qzd62 Qz9ec Qz29d Qz22 Qz436 Qzc2c Qza12 Qz50 Qz60f Qz2a0 Qz5 Qz3 Qz19d Qz7e Qz1 Qz17 Qz1d Qz2ff Qz1a3.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation sys_body:=(function_body guestFn_process_unchecked_system_transaction).
Local Abbreviation ext:=(function_body guestFn_ext_code_of).
Local Abbreviation code_body:=(function_body guestFn_get_code).

Theorem system_owned_catalog_ext_code_before input ctxt s0 k out sys dispatch s t addr lower rv
bs pl rows count bo arr tx log buf cell directory msg fence first floor owns ceiling:
(forall b len,message_table_regions bs pl rows count bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->
w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(block_key_address bs)+64<=w2n arr+128 ->w2n arr+128<=w2n tx ->
storage_key_order bs tx ->
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1d.entry_call start output_init out ->reached output_init out sys_body sys ->
reached sys_body sys dispatch_body dispatch ->reached dispatch_body dispatch ext s ->
lower<=clock(snd(evaluate(sys_body,sys))) ->
catalog_message_before bs pl rows count bo arr tx log buf cell directory msg fence first floor owns ceiling s ->w2n bs<=floor ->w2n sponge_frontier<=w2n bs ->
query_owned owns addr ->has_word s(strlit "addr")addr ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
evaluate(ext,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->catalog_message_before bs pl rows count bo arr tx log buf cell directory msg fence first floor owns ceiling t /\
(forall a,dispatch_recipient_word dispatch msg a ->memory t a=memory s a).
Proof.
intros Cover CellFit BufFit KeyEarly ArrEnd Order D start Out Sys Scope Site SysTime C Bound Front Query Addr U P Run Time.
pose proof(reached_trans _ _ _ _ _ _ Sys Scope)as DispatchOut.
pose proof(reached_trans _ _ _ _ _ _ Out Sys)as SysRoot.
pose proof(reached_trans _ _ _ _ _ _ Scope Site)as Entry.
set(Catalog:=catalog_message_before bs pl rows count bo arr tx log buf cell directory msg fence first floor owns ceiling)in *.
pose proof(@catalog_message_before_at_frame HostMemory.HostMemory bs pl rows count bo arr tx log buf cell directory msg fence first floor owns ceiling)as AtFrame.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qz22.declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M Out)as Mo.
pose proof(path_mapped _ _ _ _ Mo (reached_trans _ _ _ _ _ _ DispatchOut Site))as Ms.
destruct(binding_returns_with_clock _ _ _ _ _ _ _ _ _ _ Entry Run)
as(vs & pc & ls & rt & a & mid & last & Args & Look & Account & Get & Next & Rest & Exit & Cl).
assert(Fn:FLOOKUP guest_table(strlit "get_account")=Some([(strlit "addr",One)],(function_body guestFn_get_account,One)))by(vm_compute;reflexivity).
change(extra.OPT_MMAP(eval s)[Var Local(strlit "addr")]=Some vs)in Args;cbn[extra.OPT_MMAP eval]in Args;unfold has_word in Addr;rewrite Addr in Args;injection Args as <-.
unfold lookup_code in Look;rewrite(proj1 Ms),Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Get with evaluate(_,?st)=_=>set(account_entry:=st)in * end.
lazymatch type of Rest with evaluate(_,?st)=_=>set(b:=st)in * end.
assert(Mid:Catalog mid).
{ apply(system_owned_catalog_account_before input ctxt s0 k out sys account_entry mid addr lower a
bs pl rows count bo arr tx log buf cell directory msg fence first floor owns ceiling
Cover CellFit BufFit ltac:(lia) D Out Sys Account (AtFrame s account_entry eq_refl C)
Bound Front Query eq_refl U P Get).
pose proof(evaluate_clock _ _ _ _ Rest)as Le;change(clock last<=clock mid)in Le;lia. }
destruct(binding_returns_with_clock _ _ _ _ _ _ _ _ _ _ Next Rest)
as(args & body & ls' & sh & v & post & last' & A & L & CodeSite & CodeRun & After & Ret & Exit' & _).
assert(Def:FLOOKUP guest_table(strlit "get_code")=Some([(strlit "code_hash",One);(strlit "addr",One)],(code_body,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(path_mapped _ _ _ _ Mo (reached_trans _ _ _ _ _ _ Sys Next))as Mb.
unfold lookup_code in L;rewrite(proj1 Mb),Def in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of CodeRun with evaluate(_,?st)=_=>set(code_entry:=st)in * end.
pose proof(AtFrame mid code_entry eq_refl Mid)as(Warm & Cc).
pose proof(message_group_block_rows code_entry bs pl rows count bo arr tx log(BuilderKeyBuffer buf)msg fence first owns Cover Warm)as Active.
pose proof(output_active_catalog_get_code_before input ctxt s0 k out code_entry post v
bs pl rows count bo arr tx log buf cell directory floor ceiling CellFit BufFit KeyEarly ArrEnd
D Out (reached_trans _ _ _ _ _ _ Sys CodeSite) Active Cc CodeRun)as Done.
destruct Query as(Fit & Words).
pose proof(dispatch_ext_code_words input ctxt s0 k sys dispatch s t addr rv lower bs pl rows count bo arr tx log
(BuilderKeyBuffer buf)msg fence first owns Cover D SysRoot Scope Site U P SysTime (proj1 C) Order Front Addr Fit Words Run)as(WarmT & Keep).
split;[split;[exact WarmT|]|exact Keep].
exact(withdrawal_catalog_before_same_frame post t bs pl rows count bo arr tx log buf cell directory floor ceiling
(eq_trans Exit(eq_trans Exit'(direct_return_frame _ _ _ _ Ret)))(proj2 Done)).
Qed.
End Qz157d.

Module Qz157e.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz156a Qz1567 Qz154e Qzd6a Qzd62 Qze77 Qze8f Qz4c6 Qze7a Qzdd4 Qze7e Qz9b6 Qze5 Qz183 Qz2e4 Qz29d Qz436 Qz9ec Qzdb Qz50 Qz2a0 Qz60f Qz9ff Qz22 Qz1 Qz5 Qz3 Qz7e Qz19d Qz17 Qz1d Qz2ff Qz1a3 Qzd6b Qzea8 Qz157d Qz1562 Qzeb7 Qz1551 Qz46 Qz941 Qze89 Qz6de Qz4c8 Qz352 Qz2f5 Qzd77 Qzdfe Qzd64 Qz1c8 Qzd75 Qz66d Qz67b Qzd66.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation ext := (function_body guestFn_ext_code_of).
Definition after_dispatch_recipient_code:=local_tail recipient_code_site.

Theorem system_dispatch_recipient_owned_catalog input ctxt s0 k out sys s t raised rv child msg lower bs pl rows n bo arr tx log buf cell directory floor fence first owns:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1d.entry_call start output_init out ->reached output_init out dispatch_body s ->
reached output_init out (function_body guestFn_process_unchecked_system_transaction)sys ->
reached (function_body guestFn_process_unchecked_system_transaction)sys dispatch_body s ->
lower<=clock(snd(evaluate(function_body guestFn_process_unchecked_system_transaction,sys))) ->
frame_record child ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord child) ->gas_cell s child 112=Word msg ->
system_recipient_inputs s msg bs ->message_warm_handle s child msg ->dispatch_order s(child+n2w 168)%w ->
storage_key_order bs tx ->w2n bs<=floor ->w2n sponge_frontier<=w2n bs ->w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->
w2n(block_key_address bs)+64<=w2n arr+128 ->w2n arr+128<=w2n tx ->
(forall b len,message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->
message_tables_owning s bs tx msg fence first owns ->
withdrawal_catalog_before s bs pl rows n bo arr tx log buf cell directory floor(w2n fence) ->leaf_table_slot s msg 152 first ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
evaluate(dispatch_body,s)=(preparation_outcome raised rv,t) ->lower<=clock t ->
exists post last code_value,
reached dispatch_body s after_dispatch_recipient_code post /\
evaluate(after_dispatch_recipient_code,post)=(preparation_outcome raised rv,last) /\state_frame t=state_frame last /\
has_word post(strlit "msg")msg /\FLOOKUP(locals post)(strlit "rcode")=Some code_value /\
active_block_transaction_tables post bs pl rows n bo arr tx log(BuilderKeyBuffer buf) /\
withdrawal_catalog_before post bs pl rows n bo arr tx log buf cell directory floor(w2n fence) /\
leaf_table_slot post msg 152 first /\message_warm_handle post child msg /\
message_tables_owning post bs tx msg fence first owns.
Proof.
intros D start Out Site Sys Dispatch SystemTime Fr Ev Link Inputs Handle SlotOrder Order Base Front CellFit BufFit KeyEarly ArrEnd Cover Warm C First U P Run Time.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qz22.declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M (reached_trans _ _ _ _ _ _ Out Site))as Ms.
assert(Slot:leaf_table_slot s child 112 msg)by(split;[apply(scalar_frame_access s child 112 Ms Fr);[lia|reflexivity]|exact Link]).
destruct(finished_system_recipient_site raised _ _ s t child msg rv (reached_root _ _) (proj1 Ms)
Ev Slot (system_recipient_dispatch_inputs s msg bs Inputs) Run)
as(call & end_ & target & Here & Same & Key & Match & Msg & Exit & R).
pose proof Inputs as(ptr & Lo & Hi & Word & _);rewrite Word in Match;injection Match as <-.
pose proof(path_mapped _ _ _ _ Ms Here)as Mc.
assert(Fn:FLOOKUP(code call)(strlit "ext_code_of")=Some([(strlit "addr",One)],(ext,Comb[One;One])))
by(rewrite(proj1 Mc);vm_compute;reflexivity).
change(evaluate(DecCall(strlit "rcode")(Comb[One;One])(strlit "ext_code_of")[Var Local(strlit "recipient")]
after_dispatch_recipient_code,call)=(preparation_outcome raised rv,end_))in R.
destruct(unary_finished_with_continuation raised dispatch_body s call end_ _ _ _ _ _ _ _ ptr rv
(proj1 Mc) (no_dispatch_nonfee_error (strlit "ext_code_of") eq_refl) Here Fn Key R)
as(ent & ef & val & post & last & Visit & Addr & En & Call & Next & Tail & Frame & End & Code & Names).
assert(Cut:lower<=clock ef).
{ pose proof(reached_return_time _ _ _ _ Visit)as H;rewrite Run,Call in H;cbn[snd]in H;lia. }
assert(Message:has_word post(strlit "msg")msg)by(unfold has_word;rewrite Names;[exact Msg|discriminate]).
exists post,last,val;split;[exact Next|split;[exact Tail|split;[now rewrite Exit|split;[exact Message|split;[exact Code|]]]]].
assert(Operand:message_tables_owning ent bs tx msg fence first owns).
{ change(message_tables_owning(state_frame ent)bs tx msg fence first owns);rewrite En,Same;exact Warm. }
pose proof Warm as(hp & old & fresh & warm & _ & _ & _ & BsFit & _).
assert(Query:forall a,query_words ptr 20 a ->exists b len,owns b len /\contained_word b len a).
{ intros a A;destruct(preblock_query_covered bs pl rows n log bo arr (BuilderKeyBuffer buf)tx ptr 20
ltac:(unfold sourceBase in Lo;lia) ltac:(lia) ltac:(pose proof(w2n_lt tx);lia) a A)as(b & len & Region & W).
exists b,len;exact(conj(Cover b len(or_introl Region))W). }
assert(Before:withdrawal_catalog_before ent bs pl rows n bo arr tx log buf cell directory floor(w2n fence)).
{ exact(withdrawal_catalog_before_same_frame s ent bs pl rows n bo arr tx log buf cell directory floor (w2n fence)
(eq_trans En Same) C). }
assert(CopyFit:w2n ptr+20<=dimword 64)by(pose proof(w2n_lt bs);lia).
destruct(system_owned_catalog_ext_code_before input ctxt s0 k out sys s ent ef ptr lower val
bs pl rows n bo arr tx log buf cell directory msg fence first floor owns (w2n fence)
Cover CellFit BufFit KeyEarly ArrEnd Order D Out Sys Dispatch Visit SystemTime
(conj Operand Before) Base Front (conj CopyFit Query) Addr U P Call Cut)
as((WarmEnd & Catalog) & Keep).
assert(FinalTables:message_tables_owning post bs tx msg fence first owns).
{ change(message_tables_owning(state_frame post)bs tx msg fence first owns);now rewrite Frame. }
split;[exact(message_group_block_rows post bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first owns Cover FinalTables)|].
split;[exact(withdrawal_catalog_before_same_frame ef post bs pl rows n bo arr tx log buf cell directory floor (w2n fence) Frame Catalog)|].
assert(Observed:forall a,dispatch_recipient_word s msg a ->memory post a=memory s a).
{ intros a A;change(memory(state_frame post)a=memory s a);rewrite Frame;change(memory ef a=memory s a).
rewrite(Keep a A);change(memory(state_frame ent)a=memory s a);now rewrite En,Same. }
split.
- destruct First as[Domain Value];split.
+ now rewrite(reached_domain _ _ _ _ Next).
+ unfold gas_cell in *;rewrite Observed;[exact Value|left;unfold contained_word].
pose proof Warm as(h & os & fs & ws & _ & _ & _ & _ & _ & _ & Room & _).
rewrite frame_slot_offset by(pose proof(w2n_lt first);lia);lia.
- split;[|exact FinalTables].
destruct Handle as(tab & _ & WarmChild & WarmMessage).
exists tab;split.
+ rewrite(proj2(reached_keeps_key _ _ (proj1 active_writer_table) _ s _ _ (proj1 Ms) dispatch_keeps_ev Next));exact Ev.
+ split;unfold gas_cell in *;rewrite Observed;try assumption.
* right;split;[|exact SlotOrder].
destruct(frame_record_room child Fr)as(High & Low);change scratchEnd with 2965299200 in High.
rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia.
* left;unfold contained_word.
pose proof Warm as(h & os & fs & ws & _ & _ & _ & _ & _ & _ & Room & _).
rewrite frame_slot_offset by(pose proof(w2n_lt first);lia);lia.
Qed.
End Qz157e.

Module Qz157f.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Parameters.
Import Qze96 Qze83 Qz1557 Qzd6a Qz1551 Qz154e Qzd62 Qze5 Qz46 Qz49 Qz162 Qz4b Qz17 Qz1d Qz5 Qz7e Qz19d.
Open Scope N_scope.
Local Opaque evaluate.

Theorem returning_delegation_fee_catalog_before {F}(s t:state 64 F) child fee bs pl rows n bo arr tx log buf cell directory floor ceiling:
mapped s ->frame_record child ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord child) ->
active_block_transaction_tables s bs pl rows n bo arr tx log(BuilderKeyBuffer buf) ->
withdrawal_catalog_before s bs pl rows n bo arr tx log buf cell directory floor ceiling ->
evaluate(fee_for fee,s)=(None,t) ->
active_block_transaction_tables t bs pl rows n bo arr tx log(BuilderKeyBuffer buf) /\
withdrawal_catalog_before t bs pl rows n bo arr tx log buf cell directory floor ceiling.
Proof.
intros M Fr Ev G C Run.
destruct(returning_delegation_fee s t child fee M Ev Run)as(_ & Globals & Words).
pose proof G as(hp & old & fresh & Ptr & A & Limit & _).
assert(Top:heap_ptr_at t hp)by(unfold heap_ptr_at;now rewrite Globals).
destruct(evaluate_invariants _ _ _ _ Run)as(Domain & _ & Byte & _).
refine(active_catalog_older_frame_before s t hp hp bs pl rows n bo arr tx log buf cell directory floor ceiling
M G C Ptr Top A (conj(N.le_refl _)Limit) Domain Byte _ ltac:(intros;now rewrite Globals)).
intros a _ Bound;change(w2n hp<=scratchStart)in Limit.
apply Words;intro Eq;apply(f_equal w2n)in Eq;pose proof(proj1 Fr)as Below;
pose proof(proj1(proj2 Fr))as FrameEnd;change scratchEnd with 2965299200 in FrameEnd;
rewrite frame_slot_offset in Eq by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
End Qz157f.
