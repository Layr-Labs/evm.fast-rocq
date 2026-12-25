From Candidate Require Import ProofBatch0000 ProofBatch0002 ProofBatch0003 ProofBatch0009 ProofBatch0016 ProofBatch0004 ProofBatch0010 ProofBatch0006 ProofBatch0005 ProofBatch0017 ProofBatch0007 ProofBatch0021 ProofBatch0008 ProofBatch0023 ProofBatch0012 ProofBatch0013 ProofBatch0014 ProofBatch0015 ProofBatch0001 ProofBatch0011 ProofBatch0022.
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
From Galette.HOL.src.list.src Require list.
From Galette.cakeml.semantics.ffi Require ffi.

Module Qz300.
Import Base.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz3 Qz5 Qz1 Qz40 Qz64 Qz137 Qz122 Qz135 Qz136 Qz138 Qz139.
Open Scope N_scope.
Import Ast.
Import Qz219 Qz81 Qz146 Qz21f Qz145 Qzc7 Qzb7.
Import Qz221 Qz21a Qz7f Qz10 Qzc Qz18.
Import Qze0 Qz40 Qz2a7.
Import extra.
Import Qz2a8 Qz42 Qzb3 Qzb6.
Import Qz2a9 Qz21e Qz146 Qz21a Qz21f Qz134 Qz129 Qzfe Qz11c Qz12d.
Import Qz2ae Qz82 Qz56 Qz41 Qz125 Qz12a Qzdb Qz128 Qzdd Qz109 Qz68 Qz12c.
Import lemmas.
Import Qz2f8 Qz2f9.
Import Qz2fa.
Import alignment.
Import Qz2fb Qz2fd Qz2fa.
Import Qz2fe.
Import alignment.
Import Qz2ff Qz2f6 Qz2f5.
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
End Qz300.

Module Qz301.
Import Base.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz3 Qz5 Qz1 Qz40 Qz64 Qz137 Qz122 Qz135 Qz136 Qz138 Qz139.
Open Scope N_scope.
Import Ast.
Import Qz219 Qz81 Qz146 Qz21f Qz145 Qzc7 Qzb7.
Import Qz221 Qz21a Qz7f Qz10 Qzc Qz18.
Import Qze0 Qz40 Qz2a7.
Import extra.
Import Qz2a8 Qzfc Qz11.
Import Qz2fc Qz2ac Qz18 Qz7f.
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
End Qz301.

Module Qz302.
Import Base.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz3 Qz5 Qz1 Qz40 Qz64 Qz137 Qz122 Qz135 Qz136 Qz138 Qz139.
Open Scope N_scope.
Import Ast.
Import Qz219 Qz81 Qz146 Qz21f Qz145 Qzc7 Qzb7.
Import Qz221 Qz21a Qz7f Qz10 Qzc Qz18.
Import Qze0 Qz40 Qz2a7.
Import extra.
Import Qz2a8 Qz42 Qzb3 Qzb6.
Import Qz2a9 Qz21e Qz146 Qz21a Qz21f Qz134 Qz129 Qzfe Qz11c Qz12d.
Import Qz2ae Qz82 Qz56 Qz41 Qz125 Qz12a Qzdb Qz128 Qzdd Qz109 Qz68 Qz12c.
Import lemmas.
Import Qz2f8 Qz2f9.
Import Qz2fa.
Import alignment.
Import Qz2fb Qz2fd Qz2fa.
Import Qz2fe.
Import alignment.
Import Qz2ff Qz2fc Qzfc Qz2ad Qz80 Qz11.




Definition inverse_driver_mark (p:prog 64):=match p with Seq (While (Const _) _) _=>true|_=>false end.
Definition inverse_driver:=match normal_tail inverse_driver_mark (strlit "unused") Qz2ad.inverse_body with Some p=>p|None=>panLang.Skip end.
Definition inverse_finish:=match inverse_driver with Seq _ q=>q|_=>panLang.Skip end.
Example driver_shape:inverse_driver=Seq euclid_outer inverse_finish.
Proof. reflexivity. Qed.
Example driver_path:normal_tail inverse_driver_mark (strlit "unused") Qz2ad.inverse_body=Some inverse_driver.
Proof. reflexivity. Qed.
Abbreviation init_quote:=(normal_quote(normal_lookup scalar_table)(before_mark inverse_driver_mark Qz2ad.inverse_body)).
Abbreviation finish_quote:=(counted_quote(normal_lookup scalar_table) 2 inverse_finish).
Definition init_cost:=14187748937359.
Definition finish_cost:=6125082604576892342248509215993836814691.
Example init_finish_prices:(init_quote,finish_quote)=(Some init_cost,Some finish_cost).
Proof. vm_compute;reflexivity. Qed.
Local Opaque euclid_outer inverse_finish source_work evaluate normal_lookup scalar_table.


Import Qz301.
End Qz302.

Module Qz303.
Import Base.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz3 Qz5 Qz1 Qz40 Qz64 Qz137 Qz122 Qz135 Qz136 Qz138 Qz139.
Open Scope N_scope.
Import Ast.
Import Qz219 Qz81 Qz146 Qz21f Qz145 Qzc7 Qzb7.
Import Qz221 Qz21a Qz7f Qz10 Qzc Qz18.
Import Qze0 Qz40 Qz2a7.
Import extra.
Import Qz2a8 Qz42 Qzb3 Qzb6.
Import Qz2a9 Qz21e Qz146 Qz21a Qz21f Qz134 Qz129 Qzfe Qz11c Qz12d.
Import Qz2ae Qz82 Qz56 Qz41 Qz125 Qz12a Qzdb Qz128 Qzdd Qz109 Qz68 Qz12c.
Import lemmas.
Import Qz2f8 Qz2f9.
Import Qz2fa.
Import alignment.
Import Qz2fb Qz2fd Qz2fa.
Import Qz2fe.
Import alignment.
Import Qz2ff Qz2f6 Qz2f5.
Import Parameters.
Import Qz302 Qz63 Qz197 Qz300 Qz301.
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
End Qz303.

Module Qz304.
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
Import Qz1c0 Qz1a Qzfd Qz8c Qz4a Qz8f.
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






Import Qz4d Qz65 Qza1.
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
End Qz304.

Module Qz305.
Import Base.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz3 Qz5 Qz1 Qz40 Qz64 Qz137 Qz122 Qz135 Qz136 Qz138 Qz139.
Open Scope N_scope.
Import Ast.
Import Qz219 Qz81 Qz146 Qz21f Qz145 Qzc7 Qzb7.
Import Qz221 Qz21a Qz7f Qz10 Qzc Qz18.
Import Qze0 Qz40 Qz2a7.
Import extra.
Import Qz2a8 Qz42 Qzb3 Qzb6.
Import Qz2a9 Qz21e Qz146 Qz21a Qz21f Qz134 Qz129 Qzfe Qz11c Qz12d.
Import Qz2ae Qz82 Qz56 Qz41 Qz125 Qz12a Qzdb Qz128 Qzdd Qz109 Qz68 Qz12c.
Import lemmas.
Import Qz134 Qz2f6 Qz68 Qz122 Qz115 Qzd6 Qzfe Qz50.
Local Opaque evaluate.
Import Qz1c0 Qz2f7 Qz2f5 Qz300 Qz1bf Qz302 Qz303 Qz8f Qz4a Qza1.
Import alignment.
Import Qz304 Qzfd Qz9d.
Import Qz1ee Qz2ad Qz80 Qz1dc Qz26 Qz2 Qz6 Qz2a Qz8c Qz1d5 Qz2c Qz13a.








Definition paid_pair_limit:=5881.
End Qz305.

Module Qz306.
Import Base.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz3 Qz5 Qz1 Qz40 Qz64 Qz137 Qz122 Qz135 Qz136 Qz138 Qz139.
Open Scope N_scope.
Import Ast.
Import Qz219 Qz81 Qz146 Qz21f Qz145 Qzc7 Qzb7.
Import Qz221 Qz21a Qz7f Qz10 Qzc Qz18.
Import Qze0 Qz40 Qz2a7.
Import extra.
Import Qz2a8 Qz42 Qzb3 Qzb6.
Import Qz2a9 Qz21e Qz146 Qz21a Qz21f Qz134 Qz129 Qzfe Qz11c Qz12d.
Import Qz2ae Qz82 Qz56 Qz41 Qz125 Qz12a Qzdb Qz128 Qzdd Qz109 Qz68 Qz12c.
Import lemmas.
Import Qz134 Qz2f6 Qz68 Qz122 Qz115 Qzd6 Qzfe Qz50.
Local Opaque evaluate.
Import Qz1c0 Qz2f7 Qz2f5 Qz300 Qz1bf Qz302 Qz303 Qz8f Qz4a Qza1.
Import alignment.
Import Qz304 Qzfd Qz9d.
Import Qz1ee Qz2ad Qz80 Qz1dc Qz26 Qz2 Qz6 Qz2a Qz8c Qz1d5 Qz2c Qz13a.
Import Qz305.
Definition pre_pair:=function_body guestFn_pre_alt_bn128_pairing_check.
Definition bind_result:=match pre_pair with Dec _ _ _ (Dec _ _ _ (DecCall _ _ _ _ (Seq _ (Seq _ p))))=>p|_=>panLang.Skip end.
Definition length_guard:=match pre_pair with Dec _ _ _ (Dec _ _ _ (DecCall _ _ _ _ (Seq _ (Seq p _))))=>p|_=>panLang.Skip end.
End Qz306.

Module Qz307.
Import Base.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz3 Qz5 Qz1 Qz40 Qz64 Qz137 Qz122 Qz135 Qz136 Qz138 Qz139.
Open Scope N_scope.
Import Ast.
Import Qz219 Qz81 Qz146 Qz21f Qz145 Qzc7 Qzb7.
Import Qz221 Qz21a Qz7f Qz10 Qzc Qz18.
Import Qze0 Qz40 Qz2a7.
Import extra.
Import Qz2a8 Qz42 Qzb3 Qzb6.
Import Qz2a9 Qz21e Qz146 Qz21a Qz21f Qz134 Qz129 Qzfe Qz11c Qz12d.
Import Qz2ae Qz82 Qz56 Qz41 Qz125 Qz12a Qzdb Qz128 Qzdd Qz109 Qz68 Qz12c.
Import lemmas.
Import Qz134 Qz2f6 Qz68 Qz122 Qz115 Qzd6 Qzfe Qz50.
Local Opaque evaluate.
Import Qz1c0 Qz2f7 Qz2f5 Qz300 Qz1bf Qz302 Qz303 Qz8f Qz4a Qza1.
Import alignment.
Import Qz304 Qzfd Qz9d.
Import Qz1ee Qz2ad Qz80 Qz1dc Qz26 Qz2 Qz6 Qz2a Qz8c Qz1d5 Qz2c Qz13a.
Import Qz305.
Definition pairing_check:=function_body guestFn_bn254_pairing_check.
Definition pair_body:=match first_while pairing_check with Some(While _ p)=>p|_=>panLang.Skip end.
Definition pair_guard:=Cmp asm.Lower (Var Local(strlit "i")) (Var Local(strlit "n_pairs")):exp 64.
Definition pair_loop:=While pair_guard pair_body.




Abbreviation iteration_quote:=(normal_quote(normal_lookup scalar_table) pair_body).
Import Qzfc Qz2fc Qz301.
Definition pair_iteration_cost:=1309720288254072318578631282303176487215519498.
Definition pair_driver_mark (p:prog 64):=match p with Seq(While _ _) _=>true|_=>false end.
Definition pair_driver:=match normal_tail pair_driver_mark (strlit "n_pairs") pairing_check with Some p=>p|None=>panLang.Skip end.
Definition pair_finish:=match pair_driver with Seq _ q=>q|_=>panLang.Skip end.






Abbreviation prefix_quote:=(normal_quote(normal_lookup scalar_table)(before_mark pair_driver_mark pairing_check)).
Abbreviation finish_quote:=(normal_quote(normal_lookup(inverse_table Qz2ad.inverse_cost))pair_finish).
Import Qzb5 Qz12.
Definition pair_prefix_cost:=5180919557135.
Definition pair_finish_cost:=7094887353231421776903066116751113958866061.


Example checked_prefix:prefix_quote=Some pair_prefix_cost.
Proof. vm_compute;reflexivity. Qed.


Definition pair_loop_cost_at count:=statement_steps pair_loop+(statement_steps pair_loop+pair_iteration_cost)*count.


Definition pair_check_cost_at count:=pair_prefix_cost+pair_loop_cost_at count+pair_finish_cost.
Definition paid_check_cost:=pair_check_cost_at paid_pair_limit.







Local Opaque pair_body statement_steps normal_lookup scalar_table source_work ranked_fine_work.


Local Opaque pair_loop pair_finish evaluate source_work.
End Qz307.

Module Qz308.
Import Base.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz3 Qz5 Qz1 Qz40 Qz64 Qz137 Qz122 Qz135 Qz136 Qz138 Qz139.
Open Scope N_scope.
Import Ast.
Import Qz219 Qz81 Qz146 Qz21f Qz145 Qzc7 Qzb7.
Import Qz221 Qz21a Qz7f Qz10 Qzc Qz18.
Import Qze0 Qz40 Qz2a7.
Import extra.
Import Qz2a8 Qz42 Qzb3 Qzb6.
Import Qz2a9 Qz21e Qz146 Qz21a Qz21f Qz134 Qz129 Qzfe Qz11c Qz12d.
Import Qz2ae Qz82 Qz56 Qz41 Qz125 Qz12a Qzdb Qz128 Qzdd Qz109 Qz68 Qz12c.
Import lemmas.
Import Qz134 Qz2f6 Qz68 Qz122 Qz115 Qzd6 Qzfe Qz50.
Local Opaque evaluate.
Import Qz1c0 Qz2f7 Qz2f5 Qz300 Qz1bf Qz302 Qz303 Qz8f Qz4a Qza1.
Import alignment.
Import Qz304 Qzfd Qz9d.
Import Qz1ee Qz2ad Qz80 Qz1dc Qz26 Qz2 Qz6 Qz2a Qz8c Qz1d5 Qz2c Qz13a.
Import Qz307 Qz305 Qz1d6 Qz1ed Qz1d7.
Definition paid_pair_table:=(inverse_table Qz2ad.inverse_cost) |+ (strlit "bn254_pairing_check",paid_check_cost).
Definition paid_pre_table:=add_counted_call paid_pair_table (strlit "pre_alt_bn128_pairing_check").
Abbreviation paid_dispatch_quote:=(import_quote modexp_table paid_pre_table (strlit "pre_alt_bn128_pairing_check") pre_body).
Import Qz306 Qz63.
Definition paid_dispatch_cost:=39809379277935734712148267198675288452418250709401114605982490.










Local Opaque normal_lookup guest_table paid_check_cost paid_pair_table paid_pre_table paid_dispatch_cost.


Import Qz1d9 Qz218 Qz1d8.
Import GasLimit.
End Qz308.

Module Qz309.
Import Base.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qze0 Qz81 Qz305 Qz306 Qz308 Qz8c Qz5 Qz1 Qz18 Qz145.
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

Import Qze3 Qz2c.
End Qz309.

Module Qz30a.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import asm.
Import panLang.
Import panSem panProps.
Import Qz1 Qz2 Qzb Qz18 Qz20 Qz27 Qz21 Qz26 Qz28.
Open Scope N_scope.

Import Parameters SourceSemantics.
Import string.
Import mlstring.
Import Qz5 Qz3 Qz0.
Import Ast.

Import Qz13 Qz7 Qz8 Qza Qz9 Qz25 Qzb.
Import Qz43 Qz2ab Qz64 Qz44 Qz1c Qz40 Qz4d.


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

Import Qzdf.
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

Import Qzc Qz10 Qz12 Qz171.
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

Import Qzbc Qzbb Qzcb Qz107 Qzb5 Qz80 Qz7f.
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
End Qz30a.

Module Qz30b.
Import Base.
Import words.
Import lemmas.
Import Qz115.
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
End Qz30b.

Module Qz30c.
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
Import Qz30a Qz30b Qz3 Qz1 Qz13 Qzd6 Qz64 Qz5 Qz115 Qz2ab.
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
intros Q I Bits;cbn [q_update eval Qz2ab.local_arg Qz7.local_arg extra.OPT_MMAP];rewrite Q,I.
assert(Lt:(dimindex 64<=?w2n i)=false) by (apply N.leb_gt;exact Bits).
cbn [ValWord wordLang.word_sh];unfold wordLang.word_sh;rewrite Lt,Bool.andb_false_r.
change (Some(ValWord(word_or q (word_or (word_lsl(n2w 1)(w2n i))(n2w 0))))=Some(ValWord(n2w(N.lor(w2n q)(2^w2n i))))).
rewrite or_zero_64,word_lsl_n2w;change(dimindex 64-1) with 63;destruct(N.ltb_spec 63 (w2n i));[lia|].
unfold word_or;rewrite w2n_n2w,N.mul_1_l,N.mod_small;[reflexivity|change(2^w2n i<2^64);apply N.pow_lt_mono_r;lia].
Qed.
End Qz30c.

Module Qz30d.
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
Import Qz30a Qz30b Qz3 Qz1 Qz13 Qzd6 Qz64 Qz5 Qz115 Qz2ab.
Open Scope N_scope.

Import Qz30c Qz1c Qz40.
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
rewrite evaluate_eqn in Branch;cbn [reduce_remainder evaluate_body eval Qz2ab.local_arg] in Branch;rewrite Zr,Zb in Branch.
cbn [ValWord word_cmp] in Branch.
rewrite word_lo_w2n in Branch;change(w2n(n2w 192:word 64)) with 192 in Branch.
rewrite w2n_n2w,N.mod_small in Branch by exact Fit.
destruct (v<?192) eqn:Less;try rewrite Less in Step.
- change(evaluate(panLang.Skip,z)=(None,t)) in Branch;rewrite evaluate_eqn in Branch;cbn [evaluate_body] in Branch;injection Branch as <-.
exists jw,q,(n2w v);repeat split;try (unfold z,u;slots);try exact J.
rewrite w2n_n2w,N.mod_small by exact Fit;exact Step.
- destruct(seq_done _ _ _ _ Branch) as (y & Sub & Write).
destruct(assignment_state _ _ _ _ Sub) as (rv & V & ->).
cbn [eval Qz2ab.local_arg extra.OPT_MMAP] in V;rewrite Zr,Zb in V;injection V as <-.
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
End Qz30d.

Module Qz30e.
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
Import Qz30a Qz30b Qz3 Qz1 Qz13 Qzd6 Qz64 Qz5 Qz115 Qz2ab.
Open Scope N_scope.

Import Qz30c Qz1c Qz40.
Import Qz30d Qzdf Qz4d.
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
End Qz30e.

Module Qz30f.
Import Base.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qze0 Qz81 Qz305 Qz306 Qz308 Qz8c Qz5 Qz1 Qz18 Qz145.
Open Scope N_scope.

Import Qz30e Qz30b Qz309 Qz1 Qz3 Qz18 Qz2c Qze3.
Import extra.


Example udivmod_declaration:FLOOKUP guest_table(strlit "udivmod")=
Some([(strlit "a",One);(strlit "b",One)],(function_body guestFn_udivmod,Comb[One;One])).
Proof. vm_compute;reflexivity. Qed.
Local Opaque guest_table evaluate.
Import Qz55 Qz56.





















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
Import Qz2ac.
End Qz30f.

Module Qz310.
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
Import Qzd0 Qz8f.
Local Opaque evaluate.
Import Qz55 Qzea Qze8 Qze9 Qza1.
Import Qzee Qz47.
Import Qz106 Qzcd Qzb5.
Import Qzcf.
Import Qz11 Qzb Qz124 Qzed Qz2c Qzcb.

Import Qz13a.
Fixpoint selected_leaf idx p (plan:pre_plan p):option(mlstring*N):=
match plan with
|Last _=>None
|Arm i name tail rest=>if word_cmp Equal idx i then Some(name,5)
else option_map (fun '(f,n)=>(f,6+n)) (selected_leaf idx tail rest)
end.





Import Qzb6 Qz147.







Fixpoint route_max leaf fallback p (plan:pre_plan p):option N:=match plan with
|Last q=>fallback q
|Arm i name tail rest=>prefix_grade 5 (both_cost N.max (leaf name) (prefix_grade 1 (route_max leaf fallback tail rest)))
end.
End Qz310.

Module Qz311.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Qz10 Qz11 Qzc Qzb Qz3 Qz5 Qz18 Qz7f Qz12.
Open Scope N_scope.

Import Qz63 Qzcb Qz80.
Import Qzcc.
Import Qz81.



Import Qz309 Qz306 Qz308 Qz2a8 Qzfc Qz301 Qz307 Qz2ad Qz145 Qze0 Qzc7 Qzb7.
Definition payment_prefix:=before_mark checker_binding pre_pair.


Import Qz305.
Definition payment_prefix_cost:=2360.
Definition post_check_cost:=2590459777903.
Example prefix_price:normal_quote(normal_lookup scalar_table) payment_prefix=Some payment_prefix_cost.
Proof. vm_compute;reflexivity. Qed.




Definition wrapper_cost:=payment_prefix_cost + statement_steps bind_result + paid_check_cost + post_check_cost - 1.









Import Qz1ee Qz1ed Qz1d7 Qz1d6 Qz302 Qz13a.
Import Ast.








Local Opaque pre_body wrapper_cost modexp_table normal_lookup guest_table paid_dispatch_cost.






Import Qz1d9 Qz2c Qz1d5 Qz1 Qz1d8.



Import Qz30f.







Import Qz149 Qzde Qzd1 Qzf6 Qzd4 Qz8c MessageFields.
Import Classical.







Import Qz310.
End Qz311.

Module Qz312.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qz5 Qz3 Qz1 Qz8c Qzd4 Qz55 Qz18 Qz306 Qz305 Qz8f Qze0 Qz309 Qza1 Qzed Qz4d Qz81 Qzec.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Lemma loaded_address {F} (s:state 64 F) e addr v:
eval s e=Some(ValWord addr) ->eval s (panLang.Load One e)=Some v ->memaddrs s addr.
Proof.
intros A V;cbn [eval] in V;rewrite A in V;cbn [ValWord mem_load mem_load_f is_wf_shape] in V.
destruct(classical_dec _) as [D|];[exact D|discriminate].
Qed.




Import Qz311 Qz30f Qz149 Qz2ac.
End Qz312.

Module Qz313.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz81 Qze1 Qz1.
Open Scope N_scope.
Import Qz2da.
Import Qz42.
Import Qz2db.
Import asm.
Import Qz2dc Qz2dd Qz197.
Import Qz2de Qz2f2.
Import Qz2f3 Qz1e.
Import Qz2f4 Qz5c Qzd4 Qz312.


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
End Qz313.

Module Qz314.
Import Base Classical.
Import panLang.
Import panSem panProps.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import Qz2ef Qz18d Qz10 Qzc Qz1 Qz5.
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
End Qz314.

Module Qz315.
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
Import Qz2b7 Qz2b8.
Import Qz18.
Import Qz63 Qz4f.
Import Parameters.
Import Qz197.
Import Qz2df Qz2e0 Qz2e1.

Import Qz314.
Inductive mark_source:=local_mark (key:mlstring)|record_mark (key:mlstring)(offset:N).
Definition mark_arg a:exp 64:=match a with local_mark k=>Var Local k |record_mark k off=>panLang.Load One(increment k(n2w off)) end.
Definition saved_mark {F} (s:state 64 F) a (w:word 64):=match a with
|local_mark k=>has_word s k w
|record_mark k off=>exists base,has_word s k base /\memory s(base+n2w off)%w=panSem.Word w end.
End Qz315.

Module Qz316.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz81 Qze1 Qz1.
Open Scope N_scope.
Import Qz2da.
Import Qz42.
Import Qz2db.
Import asm.
Import Qz2dc Qz2dd Qz197.
Import Qz2de Qz2f2.
Import Qz2f3 Qz1e.
Import Qz313 Qz314 Qz315.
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
End Qz316.

Module Qz317.
Import Base Classical.
Import string.
Import mlstring.
Import panLang.
Import Ast.
Import Qz5 Qz42 Qz316.

Definition output_call key f:bool:=
bool_decide(key=strlit "out") && bool_decide(f=strlit "process_message_call").
Definition output_release (p:prog 64):bool:=
match preceding_pair p with Some system_pair|Some transaction_pair=>true|_=>false end.
Definition keep_output key flag:=negb(bool_decide(key=strlit "out")) && flag.
Definition output_after_call key f flag:=output_call key f || keep_output key flag.
Definition output_after_stmt p flag:=framed(strlit "out")p && flag.

Fixpoint output_flow (flag:bool) (p:prog 64):bool:=
(negb(output_release p) || flag) &&
match p with
|Seq a b=>output_flow flag a && output_flow (output_after_stmt a flag)b
|If _ a b=>output_flow flag a && output_flow flag b
|While _ b=>output_flow (output_after_stmt b flag)b
|Dec key _ _ b=>output_flow (keep_output key flag)b
|DecCall key _ f _ b=>output_flow (output_after_call key f flag)b
|Call(Some(_,Some(_,(_,h)))) _ _=>output_flow false h
|_=>true end.

Example output_flows_checked:forallb(fun d=>output_flow false (fst(snd(snd d))))(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
End Qz317.

Module Qz318.
Import Base Classical.
Import extra.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qz5 Qz3 Qz81 Qze1.

Section Exclusion.
Variable marked:prog 64->bool.
Variable allowed:funname->bool.
Fixpoint excludes_site (p:prog 64):bool:=negb(marked p) &&
match p with
|Seq a b|If _ a b=>excludes_site a && excludes_site b
|While _ b|Dec _ _ _ b=>excludes_site b
|DecCall _ _ f _ b=>allowed f && excludes_site b
|Call (Some(_,Some(_,(_,b)))) f _=>allowed f && excludes_site b
|Call _ f _=>allowed f
|_=>true end.
Definition excluded_entry (item:funname*(list(varname*shape)*(prog 64*shape))):=
negb(allowed(fst item)) || excludes_site(fst(snd(snd item))).
Lemma table_entry_ok fs f ps body sh:
forallb excluded_entry fs=true ->FLOOKUP(FUPDATE_LIST FEMPTY fs) f=Some(ps,(body,sh)) ->
allowed f=true ->excludes_site body=true.
Proof.
intros Closed D A;rewrite FLOOKUP_FUPDATE_LIST in D.
destruct(ALOOKUP _ _) as [v|] eqn:H;[|discriminate];injection D as ->.
apply ALOOKUP_In in H;apply List.in_rev in H.
rewrite forallb_forall in Closed;specialize(Closed _ H).
unfold excluded_entry in Closed;cbn [fst snd] in Closed;rewrite A in Closed;exact Closed.
Qed.
Hypothesis table_closed:forallb excluded_entry(functions guestAst)=true.
Lemma guest_excluded f ps body sh:FLOOKUP guest_table f=Some(ps,(body,sh)) ->
allowed f=true ->excludes_site body=true.
Proof. exact(table_entry_ok (functions guestAst) f ps body sh table_closed). Qed.
Local Opaque guestAst guest_table.
Lemma excluded_body {F} (s:state 64 F) f args b ls rt:
code s=guest_table -> entry_call s f args b ls rt ->allowed f=true ->excludes_site b=true.
Proof.
intros C (vs & _ & L & _) A;unfold lookup_code in L;rewrite C in L.
destruct(FLOOKUP guest_table f) as [[ps [body sh]]|] eqn:D;[|discriminate L].
destruct(_ && _)%bool in L;[injection L as <- _ _|discriminate L].
exact(guest_excluded f ps body sh D A).
Qed.
Local Opaque guest_table.
Lemma exclusion_step {F} p (s:state 64 F) q u:code s=guest_table ->
child_run p s q u ->excludes_site p=true ->excludes_site q=true.
Proof.
intros C Step;destruct Step;cbn [excludes_site];intros Q;
try exact Q;apply andb_true_iff in Q as [_ Q];try exact Q.
- apply andb_true_iff in Q;tauto.
- apply andb_true_iff in Q;tauto.
- apply andb_true_iff in Q;destruct(negb _);tauto.
- eapply excluded_body;[exact C|eassumption|].
destruct kind as [[dst [[tag [k h]]|]]|];try exact Q;apply andb_true_iff in Q;tauto.
- eapply excluded_body;[exact C|eassumption|];apply andb_true_iff in Q;tauto.
- apply andb_true_iff in Q;tauto.
- apply andb_true_iff in Q;tauto.
Qed.
Theorem excluded_reach {F} root (start:state 64 F) q u:code start=guest_table ->
excludes_site root=true ->reached root start q u ->marked q=false.
Proof.
intros C Root R;assert(Q:excludes_site q=true).
{ induction R;[exact Root|eapply exclusion_step;[exact(path_code _ _ C _ _ R)|exact H|exact IHR]]. }
destruct q;cbn [excludes_site] in Q;apply andb_true_iff in Q as [Q _];apply Bool.negb_true_iff;exact Q.
Qed.
End Exclusion.
Definition state_init_mark (p:prog 64):=match p with
|Seq (Call (Some(Some(Global,k),None)) f _) _=>bool_decide(k=strlit "ws") && bool_decide(f=strlit "alloc")
|_=>false end.
Definition state_init_callers:=map strlit ["main";"verify_stateless_new_payload";"attempt_l7";"attempt_l6";"attempt_l5";"attempt_l4";"attempt_l3";"attempt_l2";"attempt_l1";"run_attempt";"state_init"].
Definition outside_state_init f:=negb(existsb(fun k=>bool_decide(f=k))state_init_callers).
Example state_init_signature:state_init_mark(function_body guestFn_state_init)=true.
Proof. reflexivity. Qed.
Example state_init_exclusions:forallb(excluded_entry state_init_mark outside_state_init)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
End Qz318.

Module Qz319.
Import Base Classical.
Import words.
Import list.
Import extra.
Import finite_map alist.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz81 Qz17a Qze1 Qz17b ProtectedGlobal.
Import string.
Open Scope N_scope.


Import Qz17c Qz2f2.
Definition heap_resumes {a} (r:option(result a)):=match r with Some Error|Some TimeOut|Some(FinalFFI _)=>False|_=>True end.
Definition heap_post {F} lower (p:prog 64)(s:state 64 F):=forall r t,evaluate(p,s)=(r,t) ->
heap_resumes r ->lower<=clock t ->heap_in_range s ->heap_in_range t.
Definition heap_child_posts {F} lower p (s:state 64 F):=forall q u,child_run p s q u ->heap_post lower q u.
Definition writes_other_heap p:=keeps_key (strlit "heap_ptr")(fun _=>true)p.
Lemma same_heap_range {F} (s t:state 64 F):FLOOKUP(globals t)(strlit "heap_ptr")=FLOOKUP(globals s)(strlit "heap_ptr") ->
heap_in_range s ->heap_in_range t.
Proof. intros E (hp & H & B);exists hp;rewrite E;auto. Qed.
Lemma heap_destination {F} kind k v (s:state 64 F):destination_ok(strlit "heap_ptr")(Some(kind,k))=true ->
heap_in_range s ->heap_in_range(set_kvar kind k v s).
Proof.
destruct kind;[exact(fun _ H=>H)|];cbn [destination_ok];intro Ne;apply bool_decide_spec in Ne.
apply same_heap_range;cbn [set_kvar set_global set_globals globals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence.
Qed.
Local Opaque evaluate guest_table heap_in_range.
Theorem heap_call_post {F} lower kind f args (s:state 64 F):
writes_other_heap(Call kind f args)=true ->heap_child_posts lower (Call kind f args)s ->
heap_post lower (Call kind f args)s.
Proof.
intros Q Children r t E Ok Lower Range;rewrite evaluate_eqn in E;cbn [evaluate_body] in E.
destruct(OPT_MMAP _ _) as [vs|] eqn:A;[|injection E as <- <-;contradiction].
destruct(lookup_code _ _ _) as [[b [ls sh]]|] eqn:L;[|injection E as <- <-;contradiction].
destruct(clock s=?0) eqn:C;[injection E as <- <-;contradiction|apply N.eqb_neq in C];rewrite fix_clock_evaluate in E.
assert(Entry:entry_call s f args b ls sh) by(exists vs;auto).
destruct(evaluate(b,_)) as [o u] eqn:Body.
pose proof(Children _ _ (called_run kind _ _ _ _ _ _ Entry) o u Body) as Child.
destruct o as [[| | | |v|tag ex|event]|];try solve[injection E as <- <-;contradiction].
- destruct(negb _) in E;[injection E as <- <-;contradiction|].
destruct kind as [[[[k key]|] h]|];try solve[injection E as <- <-;exact(Child I Lower Range)].
destruct(is_valid_value _ _ _ _) in E;injection E as <- <-;[|contradiction].
apply heap_destination;[unfold writes_other_heap in Q;change((true && (destination_ok (strlit "heap_ptr")(Some(k,key)) && match h with Some(_,(_,b0))=>writes_other_heap b0|None=>true end))%bool=true) in Q;apply andb_true_iff in Q as [_ Rest];apply andb_true_iff in Rest;tauto|].
destruct k;exact(Child I Lower Range).
- destruct kind as [[dst [[label [binding handler]]|]]|];try solve[injection E as <- <-;exact(Child I Lower Range)].
destruct(bool_decide(tag=label)) eqn:Tag;[apply bool_decide_spec in Tag;subst label|injection E as <- <-;exact(Child I Lower Range)].
destruct(FLOOKUP(eshapes s)tag) as [shape|] eqn:Sh;[|injection E as <- <-;contradiction].
destruct(_ && _)%bool eqn:H in E;[|injection E as <- <-;contradiction].
apply andb_true_iff in H as [T V];apply bool_decide_spec in T.
refine(Children _ _ (handler_run _ _ _ _ _ _ _ _ _ _ _ _ _ Entry Body Sh T V) _ _ E Ok Lower _).
apply(Child I);[|exact Range];pose proof(evaluate_clock _ _ _ _ E) as Bound;change(clock t<=clock u) in Bound;lia.
Qed.
Theorem heap_binding_post {F} lower key shape f args q (s:state 64 F):
heap_child_posts lower (DecCall key shape f args q)s ->heap_post lower (DecCall key shape f args q)s.
Proof.
intros Children r t E Ok Lower Range;rewrite evaluate_eqn in E;cbn [evaluate_body] in E.
destruct(OPT_MMAP _ _) as [vs|] eqn:A;[|injection E as <- <-;contradiction].
destruct(lookup_code _ _ _) as [[b [ls sh]]|] eqn:L;[|injection E as <- <-;contradiction].
destruct(clock s=?0) eqn:C;[injection E as <- <-;contradiction|apply N.eqb_neq in C];rewrite fix_clock_evaluate in E.
assert(Entry:entry_call s f args b ls sh) by(exists vs;auto).
destruct(evaluate(b,_)) as [o u] eqn:Body.
pose proof(Children _ _ (bound_run key shape _ _ q _ _ _ _ Entry) o u Body) as Child.
destruct o as [[| | | |v|tag ex|event]|];try solve[injection E as <- <-;contradiction|injection E as <- <-;exact(Child I Lower Range)].
destruct(_ && _)%bool eqn:H;[|injection E as <- <-;contradiction].
apply andb_true_iff in H as [S T];apply bool_decide_spec in S,T.
destruct(evaluate(q,_)) as [res z] eqn:Tail;injection E as <- <-.
refine(Children _ _ (continuation_run _ _ _ _ _ _ _ _ _ _ _ Entry Body S T) _ _ Tail Ok Lower _).
apply(Child I);[|exact Range];pose proof(evaluate_clock _ _ _ _ Tail) as Bound;change(clock z<=clock u) in Bound.
change(lower<=clock z) in Lower;lia.
Qed.
End Qz319.

Module Qz31a.
Import Base Classical.
Import words.
Import list.
Import extra.
Import finite_map alist.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz81 Qz17a Qze1 Qz17b ProtectedGlobal.
Import string.
Open Scope N_scope.


Import Qz17c Qz2f2.
Import Qz319.
Lemma no_callees_checked k:forallb(entry_ok k(fun _=>false))(functions guestAst)=true.
Proof. apply forallb_forall;intros item In;reflexivity. Qed.
Local Opaque guest_table evaluate.
Lemma elementary_heap_post {F} lower p (s:state 64 F):
code s=guest_table ->keeps_key(strlit "heap_ptr")(fun _=>false)p=true ->heap_post lower p s.
Proof. intros C Q r t E _ _;apply same_heap_range;exact(run_keeps_key _ _ (no_callees_checked _) (p,s) C Q _ _ E). Qed.
Theorem heap_step_post {F} lower p (s:state 64 F):
code s=guest_table ->writes_other_heap p=true ->heap_child_posts lower p s ->heap_post lower p s.
Proof.
intros C Q Children;destruct p;try solve[apply elementary_heap_post;[exact C|exact Q]|apply heap_call_post;assumption|apply heap_binding_post;exact Children].
all:intros r t E Ok Low Range;rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite ?fix_clock_evaluate in E.
- destruct(eval s e) as [val|] eqn:V;[|injection E as <- <-;contradiction].
destruct(bool_decide _) eqn:Sh;[apply bool_decide_spec in Sh|injection E as <- <-;contradiction].
destruct(evaluate(p,_)) as [res u] eqn:B;injection E as <- <-.
exact(Children _ _ (dec_run _ _ _ _ _ _ V Sh) _ _ B Ok Low Range).
- destruct(evaluate(p1,s)) as [[x|] u] eqn:B.
+ injection E as <- <-;exact(Children _ _ (seq_left_run p1 p2 s) _ _ B Ok Low Range).
+ refine(Children _ _ (seq_right_run _ _ _ _ B) _ _ E Ok Low _).
pose proof(evaluate_clock _ _ _ _ E);exact(Children _ _ (seq_left_run p1 p2 s) _ _ B I ltac:(lia) Range).
- destruct(eval s e) as [[[w]| | ]|] eqn:G;try solve[injection E as <- <-;contradiction].
pose proof(branch_run _ p1 p2 _ _ G) as Edge;destruct(negb _);exact(Children _ _ Edge _ _ E Ok Low Range).
- destruct(eval s e) as [[[w]| | ]|] eqn:G;try solve[injection E as <- <-;contradiction].
destruct(negb _) eqn:Z;[|injection E as <- <-;exact Range];apply Bool.negb_true_iff in Z.
assert(Nz:w<>n2w 0) by (intro Eq;apply (proj2(bool_decide_spec _)) in Eq;congruence).
destruct(clock s=?0) eqn:K;[injection E as <- <-;contradiction|apply N.eqb_neq in K].
destruct(evaluate(p,dec_clock s)) as [exit u] eqn:B;pose proof(Children _ _ (while_body_run _ _ _ _ G Nz K) exit u B) as Body.
destruct exit as [[| | | |v|tag ex|event]|];try solve[injection E as <- <-;contradiction|injection E as <- <-;exact(Body I Low Range)].
all: refine(Children _ _ (while_next_run _ _ _ _ _ _ G Nz K B ltac:(auto)) _ _ E Ok Low _);
pose proof(evaluate_clock _ _ _ _ E);apply Body;[exact I|lia|exact Range].
Qed.
End Qz31a.

Module Qz31b.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz81 Qze1 Qz1.
Open Scope N_scope.
Import Qz2da.
Import Qz42.
Import Qz197 Qz2db Qz2f0 Qz1e.
Import Qz2f1 Qz2f2 Qz17b.
Lemma child_clock_bound {F} p (s:state 64 F) q u:child_run p s q u ->clock u<=clock s.
Proof.
intro Step;pose proof(child_decreases _ _ _ _ Step);unfold eval_lt in *;cbn [fst snd] in *;lia.
Qed.
Lemma path_clock_bound {F} root (start:state 64 F) p s:reached root start p s ->clock s<=clock start.
Proof. intro Path;induction Path;[lia|eapply N.le_trans;[apply(child_clock_bound _ _ _ _ H)|assumption]]. Qed.
Section Induction.
Context {F:Type} (root:prog 64) (start:state 64 F).
Definition heap_release_call (p:prog 64) args:=match p with
|Call _ f xs|DecCall _ _ f xs _=>f=strlit "heap_release" /\xs=args|_=>False end.
Definition releases_in_range_from lower:=forall p s args b ls sh w,
reached root start p s ->heap_release_call p args ->lower<=clock s ->
Qz81.entry_call s(strlit "heap_release")args b ls sh ->
has_word(set_locals ls(dec_clock s))(strlit "m")w ->valid_heap_mark w.
Definition heap_at_captures_from lower:=forall k sh tail s,
reached root start(DecCall k sh(strlit "heap_mark")[] tail)s ->lower<=clock s ->heap_in_range s.
Lemma release_follows_capture lower:code start=guest_table ->check_marks [] root=true ->
heap_at_captures_from(lower+1) ->releases_in_range_from lower.
Proof.
intros C Check Capt p s args b ls sh w Path Release Le Entry Word.
assert(Old:captured_before root start(clock s)(ValWord w)).
{ destruct p;cbn [heap_release_call] in Release;try contradiction;destruct Release as [-> ->].
- eapply reached_release_argument;eassumption.
- eapply reached_bound_release_argument;eassumption. }
apply(heap_capture_valid root start s w);[|exact Old];intros st k sh0 tail Site Before;eapply Capt;[exact Site|lia].
Qed.
Theorem all_release_values_valid:
code start=guest_table ->check_marks [] root=true ->
(forall lower,releases_in_range_from lower ->heap_at_captures_from lower) ->
releases_in_range_from 0.
Proof.
intros C Check Propagate.
assert(R:forall fuel lower,clock start<lower+fuel ->releases_in_range_from lower).
{ induction fuel as [fuel IH] using (well_founded_induction N.lt_wf_0).
intros lower Bound;destruct(N.eq_dec fuel 0) as [->|Pos].
- intros p s args b ls sh w Site Rel Le;pose proof(path_clock_bound _ _ _ _ Site);lia.
- apply(release_follows_capture lower C Check);apply Propagate.
apply(IH (fuel-1) ltac:(lia) (lower+1));lia. }
apply(R (clock start+1) 0);lia.
Qed.
End Induction.
End Qz31b.

Module Qz31c.
Import Base Classical.
Import words.
Import list.
Import extra.
Import finite_map alist.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz81 Qz17a Qze1 Qz17b ProtectedGlobal.
Import string.
Import Parameters.
Open Scope N_scope.


Import Qz17c Qz2f2.
Import Qz3 Qz319 Qz2ef Qz2df.
Fixpoint writer_exit_check (normal:bool) (p:prog 64):bool:=match p with
|panLang.Skip|Assign _ _ _|Call(Some(None,None)) _ _=>normal
|panLang.Return _=>true
|Seq a b=>writer_exit_check true a &&writer_exit_check normal b
|Dec _ _ _ b=>writer_exit_check normal b
|If _ a b=>writer_exit_check normal a &&writer_exit_check normal b
|_=>false end.
Definition allowed_exit {a} normal (r:option(result a)):=match r with
|None=>normal=true|Some panSem.Break|Some panSem.Continue=>False|_=>True end.
Local Opaque evaluate guest_table.
Lemma writer_exit_sound {F} p:forall normal,writer_exit_check normal p=true ->forall(s t:state 64 F) r,
evaluate(p,s)=(r,t) ->allowed_exit normal r.
Proof.
induction p;intros ok Q st t r Run;cbn [writer_exit_check] in Q;try discriminate Q;
rewrite evaluate_eqn in Run;cbn [evaluate_body] in Run;rewrite ?fix_clock_evaluate in Run.
- injection Run as <- <-;exact Q.
- destruct(eval st e) as [val|];[|injection Run as <- <-;exact I];destruct(bool_decide _);[|injection Run as <- <-;exact I].
destruct(evaluate(p,_)) as [res u] eqn:B;injection Run as <- <-;exact(IHp _ Q _ _ _ B).
- destruct(eval st e);[destruct(is_valid_value _ _ _ _)|];injection Run as <- <-;exact Q || exact I.
- apply andb_true_iff in Q as [A B];destruct(evaluate(p1,st)) as [[x|] u] eqn:L.
+ injection Run as <- <-;pose proof(IHp1 _ A _ _ _ L) as H;destruct x;exact H.
+ exact(IHp2 _ B _ _ _ Run).
- apply andb_true_iff in Q as [A B];destruct(eval st e) as [[[w]| | ]|];try solve[injection Run as <- <-;exact I].
destruct(negb _);[exact(IHp1 _ A _ _ _ Run)|exact(IHp2 _ B _ _ _ Run)].
- destruct o as [[[dest|][handler|]]|];try discriminate Q.
destruct(OPT_MMAP _ _);[|injection Run as <- <-;exact I];destruct(lookup_code _ _ _) as [[b [ls sh]]|];[|injection Run as <- <-;exact I].
destruct(clock st=?0);[injection Run as <- <-;exact I|];rewrite fix_clock_evaluate in Run.
destruct(evaluate(b,_)) as [[x|] u];[destruct x|];try destruct(negb _) in Run;injection Run as <- <-;exact Q || exact I.
- destruct(eval st e);[destruct(_<=?_)|];injection Run as <- <-;exact I.
Qed.
Lemma writer_exits f ps p sh:List.In f heap_writers ->FLOOKUP guest_table f=Some(ps,(p,sh)) ->writer_exit_check false p=true.
Proof.
intro Listed;cbn [heap_writers List.map List.In] in Listed;destruct Listed as [<-|[<-|[<-|[]]]].
all: lazymatch goal with |- FLOOKUP guest_table ?name = _ -> _ =>
let b:=match name with strlit "mem_init"=>constr:(guestFn_mem_init)|strlit "alloc"=>constr:(guestFn_alloc)|_=>constr:(guestFn_heap_release) end in
let D:=fresh "D" in assert(D:exists ps rt,FLOOKUP guest_table name=Some(ps,(function_body b,rt))) by
(eexists;exists One;vm_compute;reflexivity);destruct D as (params0 & rt0 & D);rewrite D;intros [= <- <- <-];reflexivity end.
Qed.
Lemma writer_heap_post {F} lower f args b ls sh (s:state 64 F):
List.In f heap_writers ->lookup_code guest_table f args=Some(b,(ls,sh)) ->code s=guest_table ->base_addr s=n2w sourceBase ->
(lower<=clock s ->f=strlit "heap_release" ->forall w,FLOOKUP ls(strlit "m")=Some(ValWord w) ->Qz197.valid_heap_mark w) ->
heap_post lower b(set_locals ls s).
Proof.
intros In Lookup C Base Marks r t E Ok Low Range;pose proof Lookup as L;unfold lookup_code in L.
destruct(FLOOKUP guest_table f) as [[ps [body rt]]|] eqn:D;[|discriminate].
destruct(_ && _)%bool in L;[injection L as <- _ _|discriminate].
pose proof(writer_exit_sound body false (writer_exits f ps body rt In D) _ _ _ E) as Exits.
destruct r as [[| | | |v|tag val|ev]|];try contradiction;try discriminate Exits.
- refine(heap_writer_return s t f args body ls sh v In Lookup C Base Range (Marks _) E).
pose proof(evaluate_clock _ _ _ _ E) as Bound;change(clock t<=clock s) in Bound;lia.
- exact(heap_exception_range (set_locals ls s)t f ps body rt tag val In D C Range E).
Qed.
End Qz31c.

Module Qz31d.
Import Base Classical.
Import panLang.
Import panSem panProps.
Import ffi.
Import Ast.
Import finite_map.
Import string.
Import mlstring.
Import alist.
Import Qz17c Qz5 Qz17a Qz3.
Open Scope N_scope.
Definition arena_writers k:=map fst (filter (fun item=>negb(keeps_key k (fun _=>true) (fst(snd(snd item))))) (functions guestAst)).
Example writer_lists:
(arena_writers(strlit "heap_ptr"),arena_writers(strlit "frame_mem_ptr"),arena_writers(strlit "scratch_ptr"))=
(map strlit ["mem_init";"alloc";"heap_release"],map strlit ["mem_init";"frame_mem_alloc";"frame_mem_release"],
map strlit ["mem_init";"scratch_alloc";"scratch_release"]).
Proof. vm_compute;reflexivity. Qed.
Local Opaque guestAst.
Lemma direct_writer_or_keeps k f ps body rt:
FLOOKUP guest_table f=Some(ps,(body,rt)) ->List.In f(arena_writers k) \/keeps_key k (fun _=>true) body=true.
Proof.
intro L;destruct(keeps_key k (fun _=>true) body) eqn:K;[right;reflexivity|left].
unfold arena_writers;apply in_map_iff;exists(f,(ps,(body,rt)));split;[reflexivity|apply filter_In;split;[|cbn [fst snd];rewrite K;reflexivity]].
unfold guest_table in L;rewrite FLOOKUP_FUPDATE_LIST in L;destruct(alist.ALOOKUP _ _) as [x|] eqn:A;[|discriminate].
injection L as ->;apply alist.ALOOKUP_In in A;apply List.in_rev in A;exact A.
Qed.
End Qz31d.

Module Qz31e.
Import Base Classical.
Import words.
Import list.
Import extra.
Import finite_map alist.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz81 Qz17a Qze1 Qz17b ProtectedGlobal.
Import string.
Open Scope N_scope.


Import Qz17c Qz2f2.
Import Parameters.
Import Qz319 Qz31a Qz31b Qz31c Qz31d.
Definition calls_here (p:prog 64) f args:=match p with
|Call _ g xs|DecCall _ _ g xs _=>g=f /\xs=args|_=>False end.
Definition enters_heap_writer {F} p (s:state 64 F) q u:=exists f args ls sh,
List.In f heap_writers /\calls_here p f args /\entry_call s f args q ls sh /\u=set_locals ls(dec_clock s).
Local Opaque guest_table evaluate arena_writers.
Lemma heap_function_class f ps q rt:FLOOKUP guest_table f=Some(ps,(q,rt)) ->
List.In f heap_writers \/writes_other_heap q=true.
Proof.
intro D;destruct(direct_writer_or_keeps (strlit "heap_ptr") f ps q rt D) as [Writer|Safe];[left|right;exact Safe].
pose proof(f_equal (fun z=>fst(fst z)) writer_lists) as H;cbn [fst] in H;rewrite H in Writer;exact Writer.
Qed.
Lemma heap_call_class {F} p (s:state 64 F) q f args ls sh:
calls_here p f args ->entry_call s f args q ls sh ->code s=guest_table ->
writes_other_heap q=true \/enters_heap_writer p s q(set_locals ls(dec_clock s)).
Proof.
intros Here Enter C;pose proof Enter as (vs & _ & L & _);unfold lookup_code in L;rewrite C in L.
destruct(FLOOKUP guest_table f) as [[ps [body rt]]|] eqn:D;[|discriminate];destruct(_ && _)%bool in L;[injection L as <- _ _|discriminate].
destruct(heap_function_class _ _ _ _ D) as [Writer|Normal];[right;exists f,args,ls,sh;auto|auto].
Qed.
Lemma heap_child_class {F} p (s:state 64 F) q u:child_run p s q u ->code s=guest_table ->writes_other_heap p=true ->
writes_other_heap q=true \/enters_heap_writer p s q u.
Proof.
intros Edge C Q;destruct Edge;try solve[left;exact Q];cbn [writes_other_heap keeps_key] in Q.
all:try solve[left;apply andb_true_iff in Q;tauto|left;apply andb_true_iff in Q;destruct(negb _);tauto].
- eapply heap_call_class;[split;reflexivity|exact H|exact C].
- eapply heap_call_class;[split;reflexivity|exact H|exact C].
- left;apply andb_true_iff in Q as [_ Rest];apply andb_true_iff in Rest;tauto.
Qed.
Lemma path_base_address {F} root (start:state 64 F) p s:reached root start p s ->base_addr s=base_addr start.
Proof.
intro Path;induction Path;[reflexivity|];rewrite <-IHPath;destruct H;try reflexivity.
all:match goal with R:evaluate(_,_) = (_,_) |- _=>exact(proj1(proj2(proj2(proj2(proj2(evaluate_invariants _ _ _ _ R)))))) end.
Qed.
Section Post.
Context {F:Type} (root:prog 64) (start:state 64 F) (lower:N).
Hypothesis C:code start=guest_table.
Hypothesis Base:base_addr start=n2w sourceBase.
Hypothesis Releases:releases_in_range_from root start lower.
Lemma reached_writer_post p s q u:reached root start p s ->enters_heap_writer p s q u ->heap_post lower q u.
Proof.
intros Site (f & args & ls & sh & In & Here & (vs & Args & L & Clock) & ->).
pose proof(path_code _ _ C _ _ Site) as Code;pose proof L as Lookup;rewrite Code in Lookup.
refine(writer_heap_post lower f vs q ls sh (dec_clock s) In Lookup Code (eq_trans(path_base_address _ _ _ _ Site) Base) _).
intros Low -> w M;refine(Releases p s args q ls sh w Site _ _ _ M).
- destruct p;exact Here.
- change(lower<=clock s-1) in Low;lia.
- exists vs;auto.
Qed.
Theorem heap_run_post x:reached root start (fst x)(snd x) ->writes_other_heap(fst x)=true ->heap_post lower(fst x)(snd x).
Proof.
induction x as [[p s] IH] using(well_founded_induction eval_lt_wf);cbn [fst snd].
intros Site Normal;pose proof(path_code _ _ C _ _ Site) as Code;apply(heap_step_post lower p s Code Normal).
intros q u Edge;destruct(heap_child_class p s q u Edge Code Normal) as [Safe|W].
- exact(IH(q,u)(child_decreases _ _ _ _ Edge)(reached_child _ _ _ _ _ _ Site Edge) Safe).
- exact(reached_writer_post _ _ _ _ Site W).
Qed.
End Post.
End Qz31e.

Module Qz31f.
Import Base Classical.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qz5 Qz3 Qz81 Qze1 Qz318 Qz31e.

Section incoming.
Variable marked:prog 64->bool.
Variable allowed_parent:prog 64->bool.
Variable allowed_call:funname->bool.
Definition immediate_mark(p:prog 64):bool:=match p with
|Seq a b|If _ a b=>marked a || marked b
|Dec _ _ _ a|DecCall _ _ _ _ a=>marked a
|While _ a=>marked a || marked p
|Call (Some(_,Some(_,(_,a)))) _ _=>marked a
|_=>false end.
Definition disallowed_parent(p:prog 64):=immediate_mark p &&negb(allowed_parent p).
Definition declaration_origin(d:funname*(list(varname*shape)*(prog 64*shape))):=
negb(marked(fst(snd(snd d)))) || allowed_call(fst d).
Hypothesis declarations:forallb declaration_origin(functions guestAst)=true.
Hypothesis parents:forallb(excluded_entry disallowed_parent(fun _=>true))(functions guestAst)=true.
Lemma table_origin fs f ps q sh:forallb declaration_origin fs=true ->
FLOOKUP(FUPDATE_LIST FEMPTY fs) f=Some(ps,(q,sh)) ->marked q=true ->allowed_call f=true.
Proof.
intros Checks D B;rewrite FLOOKUP_FUPDATE_LIST in D;destruct(ALOOKUP _ _) as[v|] eqn:V;[|discriminate D];injection D as ->.
apply ALOOKUP_In in V;apply List.in_rev in V;rewrite forallb_forall in Checks;specialize(Checks _ V).
unfold declaration_origin in Checks;cbn [fst snd] in Checks;rewrite B in Checks;exact Checks.
Qed.
Lemma installed_origin f ps q sh:FLOOKUP guest_table f=Some(ps,(q,sh)) ->marked q=true ->allowed_call f=true.
Proof. exact(table_origin (functions guestAst) f ps q sh declarations). Qed.
Local Opaque guestAst guest_table.
Lemma marked_call_origin {F} (s:state 64 F) f args b ls rt:code s=guest_table ->
entry_call s f args b ls rt ->marked b=true ->allowed_call f=true.
Proof.
intros C (vs & A & L & Tick) B;unfold lookup_code in L;rewrite C in L.
destruct(FLOOKUP guest_table f) as[[ps [q sh]]|] eqn:D;[|discriminate L];destruct(_ && _)%bool in L;[injection L as <- _ _|discriminate L].
exact(installed_origin f ps q sh D B).
Qed.
Local Opaque guest_table.
Theorem reached_incoming {F} root(start s:state 64 F) q:
code start=guest_table ->excludes_site disallowed_parent(fun _=>true)root=true ->marked root=false ->
reached root start q s ->marked q=true ->
exists p u,reached root start p u /\child_run p u q s /\
(allowed_parent p=true \/exists f args ls rt,allowed_call f=true /\calls_here p f args /\
entry_call u f args q ls rt /\s=set_locals ls(dec_clock u)).
Proof.
intros C Good Off R M;inversion R as[|p u q' v At Edge];subst;[congruence|].
exists p,u;split;[exact At|split;[exact Edge|]].
pose proof(excluded_reach _ _ parents root start p u C Good At) as Safe.
assert(Parent:immediate_mark p=true ->allowed_parent p=true).
{ intro K;unfold disallowed_parent in Safe;rewrite K in Safe;destruct(allowed_parent p);[reflexivity|discriminate Safe]. }
pose proof(path_code _ _ C _ _ At) as Cu.
destruct Edge;try solve[left;apply Parent;exact M].
- left;apply Parent;cbn [immediate_mark];rewrite M;reflexivity.
- left;apply Parent;cbn [immediate_mark];rewrite M;apply orb_true_r.
- left;apply Parent;cbn [immediate_mark];destruct(negb _) in M;rewrite M;[reflexivity|apply orb_true_r].
- right;exists f,args,ls,rt;split;[eapply marked_call_origin;eassumption|split;[split;reflexivity|auto]].
- right;exists f,args,ls,rt;split;[eapply marked_call_origin;eassumption|split;[split;reflexivity|auto]].
- left;apply Parent;cbn [immediate_mark];rewrite M;reflexivity.
- left;apply Parent;cbn [immediate_mark];rewrite M;apply orb_true_r.
Qed.
End incoming.
End Qz31f.
