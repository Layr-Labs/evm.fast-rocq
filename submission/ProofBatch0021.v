From Candidate Require Import ProofBatch0000 ProofBatch0005 ProofBatch0014 ProofBatch0017 ProofBatch0018 ProofBatch0019 ProofBatch0016 ProofBatch0020 ProofBatch0003 ProofBatch0004 ProofBatch0007 ProofBatch0008 ProofBatch0010 ProofBatch0011 ProofBatch0012 ProofBatch0009 ProofBatch0015 ProofBatch0013 ProofBatch0001 ProofBatch0006.
From Galette Require Base Classical.
From Galette.cakeml.pancake Require panLang.
From Galette.cakeml.pancake.semantics Require panSem panProps.
From Galette.cakeml.semantics.ffi Require ffi.
From InitE.InitE Require Challenge SourceSemantics NatE SubmissionModel Observations Parameters.
From InitE.Guest Require Ast GasLimit HostMemory.
From InitE.Baseline Require Submission.
From Galette.HOL.src.string Require string.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.HOL.src.finite_maps Require finite_map.
From Galette.HOL.src.n_bit Require words alignment.
From Galette.HOL.src.n_bit.words Require lemmas.
From Galette.cakeml.compiler.encoders.asm Require asm.
From Galette.HOL.src.list.src.list Require extra.
From Galette.HOL.src.list.src Require list.
From Galette.cakeml.compiler.backend.semantics Require targetSem.
From Galette.cakeml.compiler.backend.proofs Require stack_removeProof.

Module QuY.
Import Base Classical.
Import panLang.
Import panSem.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit.
Import Submission.
Import QoZ QG QT QQ Qax QJ QS8 Qxl QE4 QzI QKW.
Open Scope N_scope.
Import string.
Import mlstring.
Import finite_map.
Import QGP QwY Qb4 QEJ QtM QWv QJz QN.
Import QHV QrV Qr4 QHW.
Definition remaining_prices message merge access_list state_root (f:mlstring):=
if bool_decide(f=strlit "process_unchecked_system_transaction") then raw_work message merge
else if bool_decide(f=strlit "process_withdrawals") then withdrawals_fixed+merge
else if bool_decide(f=strlit "process_general_purpose_requests") then general_work message merge
else if bool_decide(f=strlit "build_block_access_list_rlp") then access_list
else if bool_decide(f=strlit "validate_block_access_list_gas_limit") then access_check_price
else state_root.
End QuY.

Module QY8.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import panLang.
Import panSem panProps.
Import QU QR9 QgB.
Open Scope N_scope.

Import Qd0 QaM.
Lemma while_no_continue {F} g p (s t:state 64 F):evaluate(While g p,s)<>(Some panSem.Continue,t).
Proof.
remember(clock s) as n eqn:C;revert s C;induction n as [n IH] using(well_founded_induction N.lt_wf_0).
intros s -> E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite fix_clock_evaluate in E.
destruct(eval s g) as [[[w]|fs|nm fs]|];try discriminate E.
destruct(negb _);[|discriminate E];destruct(clock s=?0) eqn:Zero;[discriminate E|].
destruct(evaluate(p,dec_clock s)) as [[r|] u] eqn:B;[destruct r|];try discriminate E.
all:pose proof(evaluate_clock _ _ _ _ B) as Bound;cbn [clock dec_clock set_clock] in Bound;
apply N.eqb_neq in Zero;exact(IH (clock u) ltac:(lia) u eq_refl E).
Qed.
Fixpoint framed_stride key (p:prog 64) : option N :=
match p with
| Seq a b=>match framed_stride key a,framed_stride key b with Some x,Some y=>Some(x+y)|_,_=>None end
| If _ a b=>match framed_stride key a,framed_stride key b with
| Some x,Some y=>if x=?y then Some x else None | _,_=>None end
| Dec name _ _ q | DecCall name _ _ _ q=>if decide (key=name) then None else framed_stride key q
| Call (Some(Some(Local,name),None)) _ _=>if decide (key=name) then None else Some 0
| Call (Some(None,None)) _ _=>Some 0
| Call _ _ _=>None
| While _ b=>if QaM.framed key b then Some 0 else None
| _=>counter_effect key p end.
Lemma framed_stride_sound {F} key p d : framed_stride key p=Some d ->
@acts F key p (fun w=>(w+n2w d)%w).
Proof.
revert d;induction p;intros d C;try solve [apply acts_checked;exact C].
- cbn [framed_stride] in C;destruct (decide (key=m));[discriminate C|];apply acts_decl;auto.
- cbn [framed_stride] in C;destruct (framed_stride key p1) as [n|] eqn:A,
(framed_stride key p2) as [k|] eqn:B;try discriminate C;injection C as <-.
set (f:=fun w:word 64=>(w+n2w n)%w);set (g:=fun w:word 64=>(w+n2w k)%w).
replace (fun w:word 64=>(w+n2w(n+k))%w) with (fun w=>g(f w)) by
(apply functional_extensionality;intro w;unfold f,g;rewrite <- word_add_n2w,WORD_ADD_ASSOC;reflexivity).
apply acts_seq;[apply IHp1|apply IHp2];reflexivity.
- cbn [framed_stride] in C;destruct (framed_stride key p1) as [n|],(framed_stride key p2) as [k|];try discriminate C.
destruct (N.eqb_spec n k) as [<-|];[|discriminate C];injection C as <-;apply acts_if;[apply IHp1|apply IHp2];reflexivity.
- cbn [framed_stride] in C;destruct (QaM.framed key p) eqn:B;[|discriminate];injection C as <-.
intros s w W;rewrite (proj1 WORD_ADD_0);destruct(evaluate(While e p,s)) as [[r|] t] eqn:E;[destruct r|];try exact I.
+ exact(while_no_continue _ _ s t E).
+ change (has_word t key w);unfold has_word;rewrite (while_keeps_slot _ e _ (framed_sound key p B) s t None E I);exact W.
- destruct o as [[[[kind name]|][handler|]]|];try destruct kind;try discriminate C.
+ cbn [framed_stride] in C;destruct (decide (key=name));[discriminate C|].
injection C as <-. intros st w W;rewrite (proj1 WORD_ADD_0);exact (assigned_call_keeps _ _ _ _ n st w W).
+ apply acts_checked;exact C.
- cbn [framed_stride] in C;destruct (decide (key=m));[discriminate C|];apply bound_call_acts;auto.
Qed.
End QY8.

Module QPy.
Import Base.
Import words.
Import lemmas.
Import asm.
Import panLang.
Import panSem.
Import Qhm QU QdQ Qd0 Qyi QaYK Qa0a QcG QQ QdG QaO QaF Qq1.
Open Scope N_scope.

Import QJ QyH.
Import QY8.
Definition framed_iteration (g:exp 64) body b:=
let price key limit:=if limit <? dimword 64 then match framed_stride key body with
| Some 1=>Some ((statement_steps (While g body)+b)*limit) | _=>None end else None in
match g with Cmp Lower (Var Local key) rhs=>price key (literal_limit rhs)
| Cmp Less (Var Local key) rhs=>price key (signed_limit rhs) | _=>None end.
Fixpoint framed_extra callee depth g b:option N:=match depth with O=>loop_extra_price statement_steps g b
| S d=>match normal_quote_using (framed_extra callee d) callee b with
| Some n=>framed_iteration g b n|None=>None end end.
Definition framed_quote callee depth:=normal_quote_using (framed_extra callee depth) callee.
Lemma framed_unit_work {F} (valid:prog 64 -> state 64 F -> Prop) project key guard body limit price
(step:forall s q u,mapped s -> valid (While guard body) s -> child_run (While guard body) s q u -> valid q u)
(next:forall w:word 64,project w<limit -> project (w+n2w 1)%w=project w+1)
(taken:forall (s:state 64 F) v,mapped s -> valid (While guard body) s -> eval s guard=Some(ValWord v) -> v<>n2w 0 ->
exists w,has_word s key w /\ project w<limit)
(stride:framed_stride key body=Some 1)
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
pose proof (framed_stride_sound _ _ _ stride (dec_clock st) w word) as delta;rewrite run in delta.
unfold rank;rewrite (ordered_index_word _ _ _ _ word).
destruct res as [res|];[destruct res|];try solve [lia|contradiction].
exists (limit-project (w+n2w 1)%w);rewrite next by exact lt;split;[lia|].
split;[eapply step;[exact Map|exact Here|eapply while_next_run;[exact G|exact nz|lia|exact run|auto]]|].
split;[exact (mapped_preserved _ _ _ _ run Map)|rewrite (ordered_index_word _ _ _ _ delta),next by exact lt;reflexivity].
Qed.
Lemma framed_iteration_price {F} (valid:prog 64 -> state 64 F -> Prop) g body b extra
(step:forall s q u,mapped s -> valid (While g body) s -> child_run (While g body) s q u -> valid q u) :
framed_iteration g body b=Some extra -> contextual_budget valid body b ->
contextual_budget valid (While g body) (statement_steps (While g body)+extra).
Proof.
intros Q B. destruct g;try discriminate Q;destruct c;try discriminate Q;destruct g1;try discriminate Q;destruct v;try discriminate Q.
all:cbn [framed_iteration] in Q;match type of Q with context [?l <? ?u]=>destruct (N.ltb_spec l u) as [safe|] end;[|discriminate Q];
destruct (framed_stride _ _) as [[|[x|x|]]|] eqn:S;try discriminate Q;injection Q as <-.
- eapply (framed_unit_work valid w2n);[exact step| | |exact S|exact B].
+ intros;unfold word_add;rewrite !w2n_n2w;change (1 mod dimword 64) with 1;rewrite N.mod_small;lia.
+ intros st v _ _ G nz;destruct (lower_true _ _ _ _ G nz) as (w & upper & word & U & L).
exists w;split;[exact word|pose proof (literal_limit_sound _ _ _ U);lia].
- eapply (framed_unit_work valid signed_index);[exact step| | |exact S|exact B].
+ intros;apply (signed_index_step _ 1 (signed_limit g2));lia.
+ intros;eapply signed_guard_taken;eassumption.
Qed.

Lemma reached_framed_quote {F} root (start:state 64 F) callee d :
reached_env root start callee -> forall p n,framed_quote callee d p=Some n -> reached_budget root start p n.
Proof.
intros env;induction d as [|d IH].
- intros p n;apply reached_quote_sound;[exact env|apply default_loops].
- intros p n;apply reached_quote_with_loops;[exact env|].
revert p;fix rec 1;intro p;destruct p;cbn [reached_loops];try exact Logic.I;try solve [split;apply rec|apply rec].
+ intros extra E;cbn [framed_extra] in E.
destruct (normal_quote_using _ _ p) as [price|] eqn:P in E;[|discriminate].
eapply (framed_iteration_price (reached root start));[intros;eapply reached_child;eassumption|exact E|exact (IH p price P)].
+ destruct o as [[dst [[tag [key h]]|]]|];try exact Logic.I;apply rec.
Qed.
End QPy.

Module QcsO.
Import Base.
Import words.
Import lemmas.
Import asm.
Import panLang.
Import panSem.
Import Qhm QU QdQ Qd0 Qyi QaYK Qa0a QcG QQ QdG QaO QaF Qq1.
Open Scope N_scope.

Import QJ QyH.
Import QY8.
Import QPy.
Import mlstring.
Definition limit_counter:=mlstring->exp 64->option N.
Definition capped_iteration (limits:limit_counter) (g:exp 64) (body:prog 64) b:=
match g with Cmp Less (Var Local key) upper=>
match limits key upper,framed_stride key body with
|Some cap,Some 1=>if cap <? dimword 64 then Some((statement_steps(While g body)+b)*cap) else None
|_,_=>None end|_=>None end.
Fixpoint capped_extra limits callee depth g b:option N:=match depth with O=>None
| S d=>match normal_quote_using (capped_extra limits callee d) callee b with
|Some n=>capped_iteration limits g b n|None=>None end end.


Definition counter_range {F} root (start:state 64 F) (limits:limit_counter) (g:exp 64) (body:prog 64):=
forall key upper cap,g=Cmp Less (Var Local key) upper ->limits key upper=Some cap ->
forall s v,mapped s ->reached root start (While g body) s ->eval s g=Some(ValWord v) ->v<>n2w 0 ->
exists w,has_word s key w /\ w2n w<cap.
Fixpoint counter_ranges {F} root (start:state 64 F) limits (p:prog 64):Prop:=match p with
| While g b=>counter_range root start limits g b /\counter_ranges root start limits b
| Seq a b|If _ a b=>counter_ranges root start limits a /\counter_ranges root start limits b
| Dec _ _ _ b|DecCall _ _ _ _ b|Call(Some(_,Some(_,(_,b)))) _ _=>counter_ranges root start limits b
|_=>True end.
End QcsO.

Module QasC.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import asm.
Import Ast.
Import panProps.
Import Qa1 QU QT QdG Qxp Qf4 QaF QQ QN Qhm QgF Qm5 QIs QL6 QcG Qm3 Qlm QQf QdQ Qq1 QgT QaO.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import extra.
Import SourceSemantics Parameters.
Import Qalw Qaf7 QagQ Q1u Qal1 QFq Qgz QtW.
Import Qly.
Import Qaie Qhx QrR Qq0 QagP.
Import list.

Import Qhg Qvi Qfn Qly QJ.
Import QJY QPX QyH.
Import QKW QvQ QrA QbV.
Import QzI Qal2 QJz QwY.
Import Qaoy.
Import QrV QIW.
Import Qr4 Q07.
Definition root_helpers:=List.map strlit ["htab_copy";"ws_storage_root_of";"u256_limb";"u256_to_be_min";"rlp_be_len";"rlp_put_be";"rlp_write_header";"rlp_encode_bytes";"rlp_encode_word";"encode_account";"cache_get_root"].
Definition root_table:=fold_left add_counted_call root_helpers ether_table.
Definition root_basis f:=match normal_lookup root_table f with Some n=>Some n|None=>normal_lookup validation_prices f end.
Definition account_quote:=normal_quote root_basis (function_body guestFn_encode_account).
Definition root_lookup f:=if bool_decide(f=strlit "encode_account") then account_quote else root_basis f.
Definition state_calls (u d w:N) f:=
if bool_decide(f=strlit "mpt_set") then Some u else
if bool_decide(f=strlit "mpt_root") then Some d else
if bool_decide(f=strlit "mpt_from_witness") then Some w else root_lookup f.
Import QPy.
Import QcsO.










Import QrL.
Local Opaque ether_table validation_prices.
Lemma root_table_sound {F}:@normal_env F (normal_lookup root_table).
Proof.
unfold root_table;refine(fold_selected add_counted_call (fun m=>@normal_env F (normal_lookup m)) root_helpers _ root_helpers ether_table (fun b H=>H) ether_lookup_sound).
intros m f Env _;unfold add_counted_call;destruct(FLOOKUP guest_table f) as [[ps [b sh]]|] eqn:D;[|exact Env].
destruct(counted_quote _ _ _) as [j|] eqn:Q;[|exact Env].
exact(put_body_bound m f ps b sh j Env D (counted_quote_sound _ 2 Env b j Q)).
Qed.
Lemma root_basis_sound {F}:@normal_env F root_basis.
Proof.
intros f ps p sh n D;unfold root_basis;destruct(normal_lookup root_table f) eqn:H;[intros [= <-];exact(root_table_sound _ _ _ _ _ D H)|exact(validation_prices_sound _ _ _ _ _ D)].
Qed.
Local Opaque root_basis.
Lemma root_lookup_sound {F}:@normal_env F root_lookup.
Proof.
intros f ps p sh n D;unfold root_lookup;destruct(bool_decide _) eqn:E;[|exact(root_basis_sound _ _ _ _ _ D)].
apply bool_decide_spec in E;subst;intro Q;assert(Work:@fine_budget F statement_steps (function_body guestFn_encode_account) n) by(exact(normal_quote_sound root_basis root_basis_sound _ n Q)).
use_decl D "encode_account" guestFn_encode_account [(strlit "nonce",One);(strlit "balance",Comb[One;One;One;One]);(strlit "storage_root",One);(strlit "code_hash",One);(strlit "out",One)] One Work.
Qed.
Local Opaque root_lookup.
End QasC.

Module QA7.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import asm.
Import Ast.
Import panProps.
Import Qa1 QU QT QdG Qxp Qf4 QaF QQ QN Qhm QgF Qm5 QIs QL6 QcG Qm3 Qlm QQf QdQ Qq1 QgT QaO.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import extra.
Import SourceSemantics Parameters.
Import Qalw Qaf7 QrR QagQ Q1u Qal1 QFq Qgz QtW.
Import QJ QW4 Qly QaLK.
Import ffi.
Import GasLimit HostMemory.
Import Challenge NatE SubmissionModel Observations.
Import Submission.
Import targetSem.
Import Qhg QbTZ QNZ QaYM QN0 QG Qak QS8 QoZ.
Import Qxl QJY.
Import Qbxx Qax QcsG Qaie.
Import list.
Import QKW QasC QrV.
Lemma reached_arena_segment {F} root (start:state 64 F) name args body sh ticks:
FLOOKUP guest_table name=Some(args,(body,sh)) ->ALL_DISTINCT(List.map fst args)=true ->
@arena_callee F name ticks ->
(forall s,reached root start body s -> mapped s ->guest_arenas s) ->
reached_budget root start body (segment_price body ticks).
Proof.
intros D Dist Paid Layout s r t k Site M E Nt W.
set(vs:=List.map(fun arg:mlstring*shape=>shape_argument(snd arg))args).
assert(L:lookup_code guest_table name vs=Some(body,(FEMPTY |++ ZIP(List.map fst args,vs),sh))).
{ unfold lookup_code;rewrite D,Dist.
match goal with |-context[bool_decide ?P]=>assert(B:bool_decide P=true) by
(apply bool_decide_spec;unfold vs;clear;induction args;constructor;auto;symmetry;apply shape_argument_ok);rewrite B end;reflexivity. }
pose proof(Paid vs _ _ sh L s r t M (fun _=>Layout s Site M) E Nt) as T.
pose proof(source_segment_bound body s k (proj1(guest_segment_lookup _ _ _ _ D)) (proj1 M) W) as B.
rewrite E in B;cbn [snd] in B;unfold segment_price;lia.
Qed.
Definition witness_decode_work:=segment_price (function_body guestFn_decode_witness_to_mpt)
(ordered_function_ticks (strlit "decode_witness_to_mpt")).
Definition from_witness_calls f:=if bool_decide(f=strlit "decode_witness_to_mpt") then Some witness_decode_work else trie_fixed f.
Definition from_witness_quote:=normal_quote from_witness_calls (function_body guestFn_mpt_from_witness).
Definition from_witness_work:=29856989740528143166085383970818076481050440906619598180584523609119833.
Example from_witness_checked:from_witness_quote=Some from_witness_work.
Proof. vm_compute;reflexivity. Qed.
Local Opaque trie_fixed.
Theorem reached_witness_root {F} root (start:state 64 F):
(forall s,reached root start (function_body guestFn_decode_witness_to_mpt) s ->mapped s ->guest_arenas s) ->
reached_budget root start (function_body guestFn_mpt_from_witness) from_witness_work.
Proof.
intro Layout;refine(reached_quote_sound root start _ from_witness_calls _ _ _ (default_loops _) from_witness_checked).
intros f ps p sh n D;unfold from_witness_calls;destruct(bool_decide _) eqn:E.
- apply bool_decide_spec in E;subst f. intro P;apply (f_equal (fun x:option N=>match x with Some v=>v|None=>0 end)) in P;cbn beta iota in P;subst n.
assert(Decl:FLOOKUP guest_table(strlit "decode_witness_to_mpt")=Some([(strlit "db",One);(strlit "root_hash",One)],(function_body guestFn_decode_witness_to_mpt,One))) by(vm_compute;reflexivity).
rewrite Decl in D;injection D as _ <- _.
exact(reached_arena_segment root start (strlit "decode_witness_to_mpt") [(strlit "db",One);(strlit "root_hash",One)]
(function_body guestFn_decode_witness_to_mpt) One (ordered_function_ticks(strlit "decode_witness_to_mpt")) Decl eq_refl (@ordered_trie_price F) Layout).
- intros V;apply everywhere_reached;exact(@trie_fixed_sound F f ps p sh n D V).
Qed.


Import QcsO.
Definition layout_root_work:=128277744259533510708656699793290913515729684217665829217322936570491410600141210.
End QA7.

Module QcJr.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import QN QU QQ Qax Qae Qat Qagu Qnt Qau QGH QpE QaJG QaAC.
Open Scope N_scope.
Local Opaque guest_table evaluate.

Import asm.
Import QT QaKj Qaj QZ QaI QaC QZj QaAe QZv.
Import Ast.
Import Parameters.
Import QaT Qaj7 QaBw QayQ.
Import QaCw QbQ QaI0 Qbbr QaNF QaBX QeR Qax8 Q2T QaxJ Qli Qaid QaZ QfG.
Import QaEc QcG QaF QaO QrR QdG QgF.
Section RowPrice.
Context {F:Type}.
Variable price:N.
Hypothesis Paid:@fine_budget F statement_steps (snd witness_loop) price.
Definition scan_cost_from_row n := statement_steps witness_scan + (statement_steps witness_scan+price)*n.

Theorem ranked_scan_from_row (s:state 64 F) rank :
witness_ranked s rank -> forall r t k,evaluate(witness_scan,s)=(r,t) -> r<>Some TimeOut ->
source_work statement_steps witness_scan s=Some k -> k<=scan_cost_from_row rank.
Proof.
intros Start r t k E Nt W. refine (ranked_fine_work statement_steps _ _ witness_ranked price _ rank s r t Start E Nt k W).
intros z n v res u I Guard NZ Clock Body Good.
destruct I as [(-> & Stopped)|(hp & fp & sp & root & frames & mode & Config & ->)].
- change (eval z (Cmp NotEqual (Var Local go_key) (panLang.Const(n2w 0)))=Some(ValWord v)) in Guard.
cbn [eval] in Guard;rewrite Stopped in Guard;injection Guard as <-;contradiction.
- split.
+ intros j J. exact (Paid (dec_clock z) res u j (proj1 Config) Body Good J).
+ destruct res as [exit|].
* destruct exit;try (unfold decoder_rank;lia);exfalso;exact (witness_no_continue _ _ Body).
* exact (witness_body_progress (dec_clock z) u hp fp sp root frames mode Config Body).
Qed.
Theorem ordered_scan_from_row (s:state 64 F) hp fp sp :
mapped s -> arena_pointers s hp fp sp -> ordered_arenas hp fp sp ->
after_declarations s (function_body guestFn__decode_witness_node_body) (fun u=>forall r t k,evaluate(witness_scan,u)=(r,t) -> r<>Some TimeOut -> source_work statement_steps witness_scan u=Some k -> k<=scan_cost_from_row (scratchEnd-scratchStart+2)).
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
intros r t k E Nt W;pose proof (ranked_scan_from_row entry _ Rank r t k E Nt W) as Price.
assert (Bound:decoder_rank (w2n sp-w2n fp) [] 1 <= scratchEnd-scratchStart+2).
{ unfold decoder_rank;cbn [chain_work];destruct O as (_ & _ & Low & Ord & High & _);lia. }
eapply N.le_trans;[exact Price|];unfold scan_cost_from_row;apply N.add_le_mono_l,N.mul_le_mono_l,Bound.
Qed.


End RowPrice.
End QcJr.

Module QcsP.
Import Base.
Import string.
Import mlstring.
Import QWv QrR QgF QagQ Qbuk Q2T QyH QdG QcG QaF.
Open Scope N_scope.
Definition witness_length_callers:=length_callers++map strlit ["_decode_step";"_resolve_step"].
Definition witness_length_table:=fold_left reprice_traversal witness_length_callers (install_length (affine_prices 2)).
Lemma witness_length_env {F}:@normal_env F (normal_lookup witness_length_table).
Proof.
apply(fold_selected reprice_traversal (fun m=>@normal_env F (normal_lookup m)) witness_length_callers);
[intros;apply reprice_traversal_sound;assumption|intros;assumption|apply install_length_sound,affine_prices_sound].
Qed.
Definition byte_witness_quote:=normal_quote (normal_lookup witness_length_table) (snd witness_loop).
Definition byte_witness_row:=5334572230366779640103550790730713866209484616862376.
Example checked_byte_witness:byte_witness_quote=Some byte_witness_row.
Proof. vm_compute;reflexivity. Qed.
Local Opaque witness_length_table normal_lookup normal_quote byte_witness_row.
Lemma byte_witness_row_sound {F}:@fine_budget F statement_steps (snd witness_loop) byte_witness_row.
Proof. exact(@normal_quote_sound F (normal_lookup witness_length_table) (@witness_length_env F) (snd witness_loop) byte_witness_row checked_byte_witness). Qed.

Import words.
Import panLang.
Import panSem.
Import Ast.
Import Parameters.
Import QcJr Qf4 QT Qax Qaid QQ QtW QaO QOx.
Definition decoder_from_row price:=declaration_work (function_body guestFn__decode_witness_node_body)
(1+scan_cost_from_row price (scratchEnd-scratchStart+2)+(1+operand_steps (Var Local (strlit "result")))).
Lemma decoder_from_row_sound {F} price (s:state 64 F) hp fp sp:
@fine_budget F statement_steps (snd witness_loop) price ->
mapped s ->arena_pointers s hp fp sp ->ordered_arenas hp fp sp ->
Qf4.work_at s (function_body guestFn__decode_witness_node_body) (decoder_from_row price).
Proof.
intros Paid M P O;apply declaration_work_sound.
eapply after_declarations_mono;[|exact(ordered_scan_from_row price Paid s hp fp sp M P O)].
intros u bound r t k;exact(fine_then_return witness_scan (Var Local(strlit "result")) u t r k _ bound).
Qed.
Definition byte_witness_body:=66731156260092894739068376101697575665193558036470247822701.
Example checked_witness_body:decoder_from_row byte_witness_row=byte_witness_body.
Proof. vm_compute;reflexivity. Qed.
Theorem byte_witness_body_sound {F} (s:state 64 F) hp fp sp:
mapped s ->arena_pointers s hp fp sp ->ordered_arenas hp fp sp ->
Qf4.work_at s (function_body guestFn__decode_witness_node_body) byte_witness_body.
Proof. rewrite <-checked_witness_body;apply decoder_from_row_sound,byte_witness_row_sound. Qed.
End QcsP.

Module QcJs.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import QaO QgT QaF Qhm QT QN QQ QcG Qq1.
Open Scope N_scope.

Import Qax Qf4 QdG.
Import Q1u.
Import Ast.
Import QL6 QgF QtW QOx.
Section Decoder.
Context {F:Type} (body_price:N).
Hypothesis Decoder:forall (s:state 64 F) hp fp sp,mapped s ->arena_pointers s hp fp sp ->ordered_arenas hp fp sp ->
work_at s (function_body guestFn__decode_witness_node_body) body_price.
Definition priced_mpt := 2+(2+(1+(4+(body_price+mpt_handler_work))+2)).
Lemma ordered_priced_mpt (s:state 64 F) hp fp sp :
mapped s -> arena_pointers s hp fp sp -> ordered_arenas hp fp sp ->
work_at s (function_body guestFn__decode_witness_node_mpt) priced_mpt.
Proof.
intros M P O r t k E ok W;unfold priced_mpt.
refine (fine_decl_at _ _ _ _ _ _ _ _ _ _ E ok W);intros e V u o h U G H.
refine (fine_decl_at _ _ _ _ _ _ _ _ _ _ U G H);intros nd V' z res j Z G' J.
refine (fine_then_return _ _ _ _ _ _ _ _ Z G' J).
intros res' z' j';apply handled_call_work.
- exact M.
- intros ps p sh ls L.
assert (D:FLOOKUP guest_table (strlit "_decode_witness_node_body")=Some ([(strlit "db",One);(strlit "p",One);(strlit "n",One)],(function_body guestFn__decode_witness_node_body,One))) by (vm_compute;reflexivity).
rewrite D in L;injection L as _ <- _. match goal with |- work_at ?entry _ _ => exact (Decoder entry hp fp sp M P O) end.
- exact (normal_quote_sound (normal_lookup release_table) release_table_sound (release_handler (strlit "MptErr")) mpt_handler_work handler_quote).
Qed.
Definition priced_node := 1+(2+(2+(2+(1+((5+(priced_mpt+10))+10))))).

Lemma ordered_priced_node (s:state 64 F) : mapped s -> guest_arenas s ->
work_at s (function_body guestFn__decode_witness_node) priced_node.
Proof.
intros M A. unfold priced_node.
cbn [function_body guestFn__decode_witness_node body].
match goal with |- work_at _ (DecCall ?key ?sh ?f ?args ?q) _ => refine (declaration_call_work_at key sh f args q 2 (2+(2+(1+((5+(priced_mpt+10))+10)))) s (@guest_arenas F) _ _ _) end;[exact M| |].
- intros ps p ret ls L.
assert (D:FLOOKUP guest_table (strlit "scratch_mark")=Some([], (function_body guestFn_scratch_mark,One))) by (vm_compute;reflexivity).
rewrite D in L;injection L as _ <- _;cbn zeta;split.
+ intros r t k;exact (normal_quote_sound (normal_lookup release_table) release_table_sound (function_body guestFn_scratch_mark) 2 eq_refl (set_locals ls (dec_clock s)) r t k M).
+ intros v u E;rewrite evaluate_eqn in E;cbn [function_body guestFn_scratch_mark body evaluate_body] in E.
destruct (eval _ _);[destruct (_<=?_)|];injection E as _ <-;exact A.
- intros u ls Mu (hp & fp & sp & P & O) r t k E ok W.
refine (fine_decl_at _ _ _ _ _ _ _ _ _ _ E ok W);intros e V z o h U G H.
refine (fine_decl_at _ _ _ _ _ _ _ _ _ _ U G H);intros nd V' z' o' j Z G' J.
lazymatch type of Z with evaluate (Seq ?p ?q,?entry)=_ => eapply (sequence_work_at p q (5+(priced_mpt+10)) 10 entry) end;[exact Mu| | |exact Z|exact G'|exact J].
+ apply handled_call_work;[exact Mu| |].
* intros ps p sh ls' L.
assert (D:FLOOKUP guest_table (strlit "_decode_witness_node_mpt")=Some ([(strlit "db",One);(strlit "p",One);(strlit "n",One);(strlit "mark",One)],(function_body guestFn__decode_witness_node_mpt,One))) by (vm_compute;reflexivity).
rewrite D in L;injection L as _ <- _. match goal with |- work_at ?entry _ _ => exact (ordered_priced_mpt entry hp fp sp Mu P O) end.
* apply (normal_quote_sound (normal_lookup release_table) release_table_sound (release_handler (strlit "RlpErr")) 10);vm_compute;reflexivity.
+ apply (normal_quote_sound (normal_lookup release_table) release_table_sound release_return 10);vm_compute;reflexivity.
Qed.

End Decoder.
End QcJs.

Module QbOn.
Import Base.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import Ast.
Import QcsP QcJs QU4 Qa2D Qa1p Qy8 QgF QdG Qaid Qf4 Qax QT QN.
Open Scope N_scope.
Local Opaque guest_table.
Definition ordered_body_key (f:mlstring):=match FLOOKUP guest_table f with Some(_,(p,_))=>Some p|None=>None end.
Lemma body_callee {F} f p n:ordered_body_key f=Some p ->@ordered_price F p n ->@ordered_callee F f n.
Proof. intros Fn Price ps body sh D;unfold ordered_body_key in Fn;rewrite D in Fn;injection Fn as ->;exact Price. Qed.
Definition updated_public_quote ordinary price:=
ordered_quote ordinary (put_ordered ordinary (strlit "_decode_witness_node") price) lookup_effects
(Bind (Sequence Plain (Bind (Sequence Plain LastBind)))) (function_body guestFn_decode_witness_to_mpt).
Definition updated_storage_quote ordinary price:=
ordered_quote ordinary (put_ordered ordinary (strlit "decode_witness_to_mpt") price) lookup_effects
(Bind (Sequence Plain LastBind)) (drop_declarations storage_body).
Definition updated_read_quote ordinary price:=
ordered_quote ordinary (put_ordered ordinary (strlit "ws_storage_trie") price) storage_read_effects
(Bind (Bind (Sequence Plain LastBind))) (function_body guestFn_ws_get_storage).
Import QWv QagQ.
Definition account_callers:=map strlit ["decode_account_from_leaf";"ws_get_account_optional";"ws_storage_root_of";
"get_pre_state_account_optional";"get_pre_tx_account";"idx_start_account"].
Definition account_price_table:=fold_left reprice_traversal account_callers witness_length_table.
Lemma account_env {F}:@normal_env F (normal_lookup account_price_table).
Proof.
apply(fold_selected reprice_traversal (fun m=>@normal_env F (normal_lookup m)) account_callers);
[intros;apply reprice_traversal_sound;assumption|intros;assumption|apply witness_length_env].
Qed.
Definition mapped_storage_prices:=
let ordinary:=normal_lookup account_price_table in
match updated_public_quote ordinary (priced_node byte_witness_body) with
|Some public=>match updated_storage_quote ordinary public with
|Some inner=>match updated_read_quote ordinary (declaration_work storage_body inner) with
|Some rd=>Some(public,inner,rd)|None=>None end|None=>None end|None=>None end.

Local Opaque account_price_table witness_length_table normal_lookup
declaration_work priced_node byte_witness_body.
Theorem mapped_storage_read_sound {F} pub inner rd:mapped_storage_prices=Some(pub,inner,rd) ->
@ordered_price F (function_body guestFn_ws_get_storage) rd.
Proof.
unfold mapped_storage_prices.
destruct(updated_public_quote _ _) as [a|] eqn:Pub;[|discriminate].
destruct(updated_storage_quote _ _) as [b|] eqn:Storage;[|discriminate].
destruct(updated_read_quote _ _) as [c|] eqn:Read;[|discriminate];intros [= <- <- <-].
assert(Node:@ordered_callee F (strlit "_decode_witness_node") (priced_node byte_witness_body)).
{ apply(body_callee _ (function_body guestFn__decode_witness_node));[vm_compute;reflexivity|].
exact(@ordered_priced_node F byte_witness_body (@byte_witness_body_sound F)). }
assert(Public:@ordered_callee F (strlit "decode_witness_to_mpt") a).
{ apply(body_callee _ (function_body guestFn_decode_witness_to_mpt));[vm_compute;reflexivity|].
exact(ordered_quote_sound _ _ _ (@account_env F) (put_ordered_sound _ _ _ (@account_env F) Node)
lookup_effects_sound _ _ _ Pub). }
assert(Trie:@ordered_callee F (strlit "ws_storage_trie") (declaration_work storage_body b)).
{ apply(body_callee _ storage_body);[vm_compute;reflexivity|];apply before_ordered_declarations.
exact(ordered_quote_sound _ _ _ (@account_env F) (put_ordered_sound _ _ _ (@account_env F) Public)
lookup_effects_sound _ _ _ Storage). }
exact(ordered_quote_sound _ _ _ (@account_env F) (put_ordered_sound _ _ _ (@account_env F) Trie)
storage_read_effects_sound _ _ _ Read).
Qed.
End QbOn.

Module QcJt.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import QaO QgT QaF Qhm QT QN QQ QcG Qq1.
Open Scope N_scope.

Import Qax Qf4 QdG.
Import Q1u.
Import Ast.
Import QL6 QbV QrR QgF.
Import QU4 Qaid QtW.
Local Opaque guest_table.
Import Qa2D Qy8.
Import Qa1p.
Import QDl.
Definition pre_storage_overhead := 19906518464874900118980764669613737840758.
Lemma pre_storage_path : runtime_path "ws_get_storage" 0 guestFn_get_pre_tx_storage=Some pre_storage_overhead.
Proof. vm_compute;reflexivity. Qed.
Definition pre_storage_work := pre_storage_overhead+storage_read_work.
End QcJt.

Module QaK3.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import QaO QgT QaF Qhm QT QN QQ QcG Qq1.
Open Scope N_scope.

Import Qax Qf4 QdG.
Import Q1u.
Import Ast.
Import QL6 QbV QrR QgF.
Import QU4 Qaid QtW.
Local Opaque guest_table.
Import Qa2D Qy8.
Import Qa1p.
Import QDl.
Import QcJt.
Definition index_effects := add_arena_routine (add_arena_routine runtime_effects (strlit "st_le32")) (strlit "st_le64").
Definition storage_index_quote := path_price (normal_lookup (affine_prices 2)) index_effects (strlit "get_pre_tx_storage") 0 (function_body guestFn_idx_start_storage).
Definition storage_index_overhead := 19906518464874900118187554684646653322836.
Example checked_index_quote : storage_index_quote=Some storage_index_overhead.
Proof. vm_compute;reflexivity. Qed.
Lemma index_effects_sound {F} : @arena_env F index_effects.
Proof. apply extend_arena_env,extend_arena_env,runtime_effects_sound. Qed.
Definition storage_index_work := storage_index_overhead+pre_storage_work.
End QaK3.

Module Qb0h.
Import Base.
Import string.
Import finite_map.
Import mlstring.
Import Ast.
Import QbOn QaK3 QcJt QDl QU4 Qa2D Qy8 Qa1p QcsP QrR QgF QT QN.
Open Scope N_scope.
Definition mapped_read_price:=66731173110567081228068151496003115873348566579585942645787.
Example checked_storage_path:mapped_storage_prices=Some
(66731156260092894739068376101697575665986768045668094570380,
66731156260092894758974894566572475784174322715011108590394,mapped_read_price).
Proof. vm_compute;reflexivity. Qed.
Local Opaque mapped_read_price guest_table affine_prices path_price normal_lookup.
Lemma mapped_world_read {F}:@ordered_callee F (strlit "ws_get_storage") mapped_read_price.
Proof.
apply(body_callee _ (function_body guestFn_ws_get_storage));[vm_compute;reflexivity|].
exact(@mapped_storage_read_sound F _ _ _ checked_storage_path).
Qed.
Definition mapped_index_price:=storage_index_overhead+(pre_storage_overhead+mapped_read_price).
Lemma mapped_index_callable {F}:@ordered_callee F (strlit "idx_start_storage") mapped_index_price.
Proof.
assert(Pre:@ordered_callee F (strlit "get_pre_tx_storage") (pre_storage_overhead+mapped_read_price)).
{ apply(body_callee _ (function_body guestFn_get_pre_tx_storage));[vm_compute;reflexivity|].
exact(runtime_offset _ _ _ _ (@mapped_world_read F) pre_storage_path). }
apply(body_callee _ (function_body guestFn_idx_start_storage));[vm_compute;reflexivity|].
apply(path_price_sound _ _ _ _ (affine_prices_sound 2) index_effects_sound Pre).
exact(path_price_offset _ _ _ _ _ checked_index_quote _).
Qed.
End Qb0h.

Module Qa9O.
Import Base Classical.
Import words.
Import lemmas.
Import string.
Import finite_map.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters SourceSemantics.
Import QbiQ QR9 QU Qgu QOo QTr QaM QcG QQ QT QdQ QN QkS QaB QyH QdG QaF QaO.
Open Scope N_scope.

Definition encoder_probe {F} base key scale off b:=forall (s u:state 64 F),
mapped s -> evaluate(b,s)=(None,u) -> exists p i,has_word s base p /\ has_word s key i /\
sourceBase<=w2n(indexed_word p i scale+n2w off)%w<heapEnd.

Lemma encoder_window {F} base key scale off g b price:
0<scale<=32 -> (forall (s:state 64 F) v,eval s g=Some(ValWord v) -> v<>n2w 0 -> exists i,has_word s key i) -> framed base b=true -> @acts F key b (fun w=>(w+n2w 1)%w) ->
@encoder_probe F base key scale off b -> @fine_budget F statement_steps b price ->
let loop:=While g b in @fine_budget F statement_steps loop
(statement_steps loop+(statement_steps loop+price)*window_budget scale).
Proof.
intros Range Guard Frame Step Probe Price loop s r t k M E Good W.
set(rank:=fun st:state 64 F=>1+match eval st (indexed_address base key scale) with
|Some(Val(Word w))=>arena_rank (w+n2w off)%w scale|_=>0 end).
assert (K:k<=statement_steps loop+(statement_steps loop+price)*rank s).
{ eapply (ranked_fine_work statement_steps g b (fun st n=>mapped st /\ n=rank st) price);
[|split;[exact M|reflexivity]|exact E|exact Good|exact W].
intros st j v res u [Map ->] G nz fuel Run Ok;split;[intros h H;exact(Price (dec_clock st) res u h Map Run Ok H)|].
destruct res as [res|];[destruct res|];try solve [unfold rank;lia].
- exfalso;destruct(Guard st v G nz) as (i & I);pose proof(Step (dec_clock st) i I) as No;rewrite Run in No;exact No.
- destruct(Probe (dec_clock st) u Map Run) as (p & i & P & I & Bounds).
pose proof(Step (dec_clock st) i I) as Inc;rewrite Run in Inc.
assert (Pu:has_word u base p) by (unfold has_word;rewrite(framed_sound _ _ Frame _ _ _ Run Logic.I);exact P).
exists(rank u);split;[|split;[exact(mapped_preserved _ _ _ _ Run Map)|reflexivity]].
unfold rank;rewrite(indexed_eval u _ _ _ _ scale Pu Inc),(indexed_eval st _ _ _ _ scale P I),indexed_addr_advance.
change (1+arena_rank ((indexed_word p i scale+n2w(1*scale))+n2w off)%w scale<1+arena_rank (indexed_word p i scale+n2w off)%w scale).
rewrite N.mul_1_l,<-WORD_ADD_ASSOC,(WORD_ADD_COMM (n2w scale)),WORD_ADD_ASSOC.
apply N.add_lt_mono_l,arena_rank_decreases;assumption. }
eapply N.le_trans;[exact K|];apply N.add_le_mono_l,N.mul_le_mono_l.
unfold rank,window_budget;destruct(eval s _) as [[[w]| | ]|];try lia;unfold arena_rank.
apply N.add_le_mono_l,N.Div0.div_le_mono;lia.
Qed.

Import QfG QbM Qbf Qgb QgB.

Definition log_encoding_body:=snd(product_outer guestFn_encode_logs).
Definition access_encoding_body:=snd(product_outer guestFn_tx_put_access_list).

Lemma log_encoder_probe {F}:@encoder_probe F (strlit "p") (strlit "i") 8 0 log_encoding_body.
Proof.
intros s u M E;destruct(head_read_active log_encoding_body (indexed_address (strlit "p") (strlit "i") 8) false _ _ _ eq_refl E (or_introl eq_refl)) as (v & V).
destruct(loaded_inside _ _ s _ (proj2 M) V) as (w & A & B).
destruct(indexed_inputs _ _ _ _ _ A) as (p & i & P & I & Eq);injection Eq as ->.
exists p,i;rewrite (proj1 WORD_ADD_0);auto.
Qed.
Lemma access_encoder_probe {F}:@encoder_probe F (strlit "recs") (strlit "i") 24 16 access_encoding_body.
Proof.
intros s u M E;destruct(normal_decl _ _ _ _ _ _ E) as (rec & t & A & Tail & _).
destruct(indexed_inputs s (strlit "recs") (strlit "i") 24 _ A) as (p & i & P & I & ->).
destruct(normal_decl _ _ _ _ _ _ Tail) as (v & z & V & _).
set(entry:=set_var (strlit "rec")(ValWord(indexed_word p i 24)) s) in *.
assert (Rec:has_word entry (strlit "rec") (indexed_word p i 24)) by
(unfold entry,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(loaded_inside false (increment (strlit "rec")(n2w 16)) entry v (proj2 M) V) as (w & Addr & Bounds).
rewrite(increment_eval entry _ _ (n2w 16) Rec) in Addr;injection Addr as <-;exists p,i;auto.
Qed.
Lemma log_encoder_stride {F}:@acts F (strlit "i") log_encoding_body (fun w=>(w+n2w 1)%w).
Proof. unfold log_encoding_body;cbn [product_outer first_loop function_body guestFn_encode_logs body snd];counter_tail. Qed.
Lemma access_encoder_stride {F}:@acts F (strlit "i") access_encoding_body (fun w=>(w+n2w 1)%w).
Proof. unfold access_encoding_body;cbn [product_outer first_loop function_body guestFn_tx_put_access_list body snd];counter_tail. Qed.

Definition encoding_extra scale c (g:exp 64) b:=option_map
(fun n=>(statement_steps(While g b)+n)*window_budget scale) (counted_quote c 1 b).
Definition encoding_quote scale c:=normal_quote_using (encoding_extra scale c) c.

Lemma encoding_extra_sound {F} name key scale off g b c :
@normal_env F c -> 0<scale<=32 ->
(forall (s:state 64 F) v,eval s g=Some(ValWord v) -> v<>n2w 0 -> exists i,has_word s key i) ->
framed name b=true -> @acts F key b (fun w=>(w+n2w 1)%w) -> @encoder_probe F name key scale off b ->
@loop_obligations (encoding_extra scale c) F (While g b).
Proof.
intros Env R G Fr Step Probe extra Q;unfold encoding_extra in Q.
destruct(counted_quote c 1 b) as [n|] eqn:L;[|discriminate Q].
injection Q as <-;exact(encoder_window _ _ _ _ _ _ _ R G Fr Step Probe (counted_quote_sound _ 1 Env _ _ L)).
Qed.

Lemma access_encoding_quote {F} c n : @normal_env F c ->
encoding_quote 24 c (function_body guestFn_tx_put_access_list)=Some n ->
@fine_budget F statement_steps (function_body guestFn_tx_put_access_list) n.
Proof.
intros Env Q;refine(normal_quote_using_sound _ _ Env _ _ _ Q).
unfold function_body;cbn [guestFn_tx_put_access_list body loop_obligations];repeat split.
apply(encoding_extra_sound (strlit "recs") (strlit "i") 24 16 _ access_encoding_body c Env);
[split;reflexivity || discriminate| |reflexivity|apply access_encoder_stride|apply access_encoder_probe].
intros s v G NZ;destruct(lower_true _ _ _ _ G NZ) as (i & limit & I & _);exists i;exact I.
Qed.
Lemma log_encoding_quote {F} c n : @normal_env F c ->
encoding_quote 8 c (function_body guestFn_encode_logs)=Some n ->
@fine_budget F statement_steps (function_body guestFn_encode_logs) n.
Proof.
intros Env Q;refine(normal_quote_using_sound _ _ Env _ _ _ Q).
unfold function_body;cbn [guestFn_encode_logs body loop_obligations];repeat split.
apply(encoding_extra_sound (strlit "p") (strlit "i") 8 0 _ log_encoding_body c Env);
[split;reflexivity || discriminate| |reflexivity|apply log_encoder_stride|apply log_encoder_probe].
intros s v G NZ;destruct(signed_guard_taken _ _ _ _ G NZ) as (i & I & _);exists i;exact I.
Qed.
End Qa9O.

Module QbT3.
Import Base.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import Ast.
Import Qa9O QrR QgF Qhm QdG QrL QbV QN QT QaF QcG.
Open Scope N_scope.
Definition encoding_helpers:=map strlit [
"logs_encoded_bound";"trap_with";"alloc";"rlp_be_len";"rlp_put_be";
"rlp_encode_word";"memzero";"heap_mark";"keccak_f1600";"keccak_absorb_block";
"memcpy";"keccak256";"heap_release";"add_to_bloom";"logs_bloom";
"rlp_write_header";"rlp_encode_bytes";"rlp_header_len";"rlp_list_header_len";"rlp_encode_list_header";
"rlp_finish_list";"access_list_payload_len";"bit_length64";"u256_bit_length";"u256_byte_length";
"tx_u256_encoded_len";"rlp_word_encoded_len";"auth_payload_len";"auth_list_payload_len";"tx_encode_bound";
"u256_limb";"u256_to_be_min";"tx_put_u256";"tx_put_to";"tx_put_blob_hashes";
"tx_put_authorizations"].
Definition encoding_base:=fold_left add_with_ticks encoding_helpers (affine_prices 1).
Definition install_encoding (table:summary_map) f d width:=match encoding_quote width (normal_lookup table) (function_body d) with
|Some n=>table |+ (strlit f,n)|None=>table end.
Definition log_table:=install_encoding encoding_base "encode_logs" guestFn_encode_logs 8.
Definition encoding_seed:=install_encoding log_table
"tx_put_access_list" guestFn_tx_put_access_list 24.
Definition encoding_wrappers:=map strlit ["encode_receipt";"tx_encode_generic";"encode_transaction"].
Definition encoding_table:=fold_left add_with_ticks encoding_wrappers encoding_seed.

Lemma encoding_base_sound {F}:@normal_env F (normal_lookup encoding_base).
Proof. apply (fold_property add_with_ticks (fun m=>@normal_env F (normal_lookup m)) (@add_with_ticks_sound F)),affine_prices_sound. Qed.
Lemma install_encoding_sound {F} table f d width ps sh :
@normal_env F (normal_lookup table) -> FLOOKUP guest_table (strlit f)=Some(ps,(function_body d,sh)) ->
(forall n,encoding_quote width (normal_lookup table) (function_body d)=Some n ->
@fine_budget F statement_steps (function_body d) n) ->
@normal_env F (normal_lookup(install_encoding table f d width)).
Proof.
intros Env Decl Bound;unfold install_encoding;destruct(encoding_quote _ _ _) as [n|] eqn:Price;[|exact Env].
exact(put_body_bound _ _ _ _ _ _ Env Decl (Bound n eq_refl)).
Qed.
Definition log_decl : FLOOKUP guest_table (strlit "encode_logs")=
Some([(strlit "dst",One);(strlit "logs",One)],(function_body guestFn_encode_logs,One)).
Proof. vm_compute;reflexivity. Qed.
Definition access_decl : FLOOKUP guest_table (strlit "tx_put_access_list")=
Some([(strlit "dst",One);(strlit "recs",One);(strlit "n",One)],(function_body guestFn_tx_put_access_list,One)).
Proof. vm_compute;reflexivity. Qed.
Definition log_table_sound {F}:@normal_env F (normal_lookup log_table):=
@install_encoding_sound F encoding_base "encode_logs" guestFn_encode_logs 8 _ _ (@encoding_base_sound F) log_decl
(fun n=>log_encoding_quote _ n (@encoding_base_sound F)).
Definition encoding_seed_sound {F}:@normal_env F (normal_lookup encoding_seed):=
@install_encoding_sound F log_table "tx_put_access_list" guestFn_tx_put_access_list 24 _ _ (@log_table_sound F) access_decl
(fun n=>access_encoding_quote _ n (@log_table_sound F)).
Definition encoding_table_sound {F}:@normal_env F (normal_lookup encoding_table):=
fold_property add_with_ticks (fun m=>@normal_env F (normal_lookup m)) (@add_with_ticks_sound F)
encoding_wrappers encoding_seed (@encoding_seed_sound F).
Definition receipt_price:=370039900350725829074299542736655584117228283399293201755731620083791.
Definition transaction_encoding_price:=8379371279692469871749504969089240480138718271064.
Example reflected_encoding_prices:(let m:=encoding_table in map (normal_lookup m)
(map strlit ["encode_receipt";"encode_transaction"]))=[Some receipt_price;Some transaction_encoding_price].
Proof. vm_compute;reflexivity. Qed.
Local Opaque encoding_table normal_lookup.
Lemma receipt_budget {F}:@fine_budget F statement_steps (function_body guestFn_encode_receipt) receipt_price.
Proof.
eapply (@encoding_table_sound F (strlit "encode_receipt") [(strlit "tx_type",One);(strlit "succeeded",One);(strlit "cumulative_gas",One);(strlit "logs",One)] _ (Comb[One;One]) receipt_price);[vm_compute;reflexivity|].
exact (f_equal (fun xs=>List.hd None xs) reflected_encoding_prices).
Qed.
End QbT3.

Module Qasf.
Import Base.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import Ast.
Import QbT3 QbTY QrR QgF QdG Qhm QrL QaF QcG QbV QT QN.
Open Scope N_scope.
Import QyH.
Import QaK3 QJ Q07.
Definition builder_helpers := map strlit ["htab_item";"st_le32";"st_le64";"memcpy";"htab_find_leaf";"memeq";
"htab_get";"trap_with";"alloc";"htab_grow";"htab_new_node";"htab_new_leaf";
"htab_first_diff";"htab_new_internal";"htab_set";"record_pre_state_read";"heap_mark";"memzero";
"keccak_f1600";"keccak_absorb_block";"keccak256";"key_to_nibbles";"mpt_fail";"trie_walk";
"trie_lookup";"heap_release";"ws_account_leaf";"rlp_fail";"rlp_read_length";"rlp_item_header";
"scratch_mark";"scratch_release";"rlp_validate_items";"rlp_item_total";"rlp_list_count";"rlp_item_total_unchecked";
"rlp_list_to_slices";"rlp_item";"decode_account_from_leaf";"ws_get_account_optional";"get_pre_tx_account";"idx_start_account";
"u256_eq";"htab_new";"lst_new";"bal_ensure_account";"lst_push";"lst_upsert_idx";
"add_balance_change";"bal_list_remove_idx";"bal_remove_change";"add_nonce_change";"sk_make";"nodedb_lookup";
"ws_get_code";"get_code";"add_code_change";"add_storage_write";"htab_del";"remove_storage_write"].
Definition builder_table := fold_left add_with_ticks builder_helpers (affine_prices 2).
Definition builder_calls f := if decide (f=strlit "idx_start_storage") then Some storage_index_work else normal_lookup builder_table f.
Definition builder_quote := counted_quote builder_calls 2 (function_body guestFn_update_builder_from_tx).
Import panSem.
Import Qax QU4 QQ.
Definition builder_work := 13466609398749234128129069229985577902073243865605993752136188641582344820794635952624760536883848892487390.
Example checked_builder_work : builder_quote=Some builder_work.
Proof. vm_compute;reflexivity. Qed.
Local Opaque guest_table counted_quote normal_lookup builder_table builder_work storage_index_work.
Definition builder_table_sound {F}:@normal_env F (normal_lookup builder_table):=
fold_property add_with_ticks (fun m=>@normal_env F (normal_lookup m)) (@add_with_ticks_sound F)
builder_helpers (affine_prices 2) (@affine_prices_sound F 2).
End Qasf.

Module Qph.
Import Base.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qbu Qaa QaL QJ Qao Q0f QeC Qa5 Qbs QT QN QaF QaO QgT QfG Qcs Qgz QQ.
Open Scope N_scope.
Definition merge_call:prog 64:=Call (Some(None,None)) (strlit "incorporate_tx_into_block") [].
Definition merge_body:=function_body guestFn_incorporate_tx_into_block.
Definition merge_mark (p:prog 64):=match p with Seq (Call _ f _) _=>bool_decide(f=strlit "incorporate_tx_into_block")|_=>false end.
Definition after_merge:=match prefix_target merge_mark [] gross_decl with Some(Seq _ b)=>b|_=>Skip end.
Definition before_merge:=before_mark merge_mark gross_decl.
Example merge_path:prefix_target merge_mark [] gross_decl=Some(Seq merge_call after_merge).
Proof. reflexivity. Qed.

Definition merge_from {F} (settlement entry:state 64 F):=reached gross_decl settlement merge_body entry /\ exists caller,
caller_path merge_mark (Seq merge_call after_merge) caller gross_decl settlement /\
globals entry=globals caller.

Lemma completed_merge_call {F} (s t:state 64 F) k :
mapped s -> evaluate(merge_call,s)=(None,t) -> source_work statement_steps merge_call s=Some k ->
exists (entry z:state 64 F) ret j,mapped entry /\
evaluate(merge_body,entry)=(Some(panSem.Return ret),z) /\ source_work statement_steps merge_body entry=Some j /\ globals entry=globals s /\ reached merge_call s merge_body entry /\ k=1+j.
Proof.
intros M E W;assert (Fn:FLOOKUP guest_table(strlit "incorporate_tx_into_block")=Some([],(merge_body,One))) by (vm_compute;reflexivity).
unfold merge_call in E,W;rewrite evaluate_eqn in E;cbn [evaluate_body extra.OPT_MMAP] in E.
rewrite source_work_unfold in W;cbn [work_layer] in W;unfold call_work in W;cbn [extra.OPT_MMAP] in W.
unfold lookup_code in E,W;rewrite (proj1 M),Fn in E,W;cbn [list.ALL_DISTINCT list.ZIP list.LENGTH List.map fst snd] in E,W.
lazymatch type of E with context[bool_decide ?P]=>assert (Ok:bool_decide P=true) by (apply bool_decide_spec;constructor);rewrite Ok in E,W end;cbn [andb] in E,W.
destruct(clock s=?0) eqn:Clock;[discriminate E|];rewrite fix_clock_evaluate in E.
lazymatch type of E with context[evaluate(_,?entry)]=>set(start:=entry) in * end.
destruct(evaluate(merge_body,start)) as [[r|] z] eqn:B;[destruct r|];try discriminate E.
destruct(source_work_total statement_steps merge_body start) as (j & J);rewrite J in W.
assert (Enter:entry_call s (strlit "incorporate_tx_into_block") [] merge_body FEMPTY One).
{ exists [];split;[reflexivity|split;[unfold lookup_code;rewrite (proj1 M),Fn;cbn [list.ALL_DISTINCT list.ZIP list.LENGTH List.map fst snd];rewrite Ok;reflexivity|apply N.eqb_neq,Clock]]. }
assert (R:reached merge_call s merge_body start) by (eapply reached_child;[apply reached_root|exact (called_run _ _ _ _ _ _ _ Enter)]).
exists start,z,v,j;split;[exact M|];split;[exact B|];split;[exact J|];split;[reflexivity|];split;[exact R|];injection W as <-;change (1+(j+0)=1+j);lia.
Qed.
Theorem transaction_merge_work {F} (s t:state 64 F) ret k :
mapped s -> evaluate(gross_decl,s)=(Some(panSem.Return ret),t) -> source_work statement_steps gross_decl s=Some k ->
exists (cut entry done_ tail last:state 64 F) result pre merge post,
evaluate(before_merge,s)=(None,cut) /\ source_work statement_steps before_merge s=Some pre /\
mapped entry /\ evaluate(merge_body,entry)=(Some(panSem.Return result),done_) /\ source_work statement_steps merge_body entry=Some merge /\
mapped tail /\ evaluate(after_merge,tail)=(Some(panSem.Return ret),last) /\ source_work statement_steps after_merge tail=Some post /\
merge_from s entry /\ k=pre+1+merge+post.
Proof.
intros M Run W;destruct(checked_prefix_path _ _ _ _ merge_path _ _ _ _ _ (reached_root _ s) Run)
as (caller & last & Path & R & _ & E).
destruct(source_work_total statement_steps (Seq merge_call after_merge) caller) as (suffix & S).
destruct(prefix_work_split _ _ _ _ _ Path k suffix W S) as (cut & pre & Cut & Pre & Sum).
assert (Mc:mapped caller) by (split;[rewrite(reached_code _ _ _ _ R);exact(proj1 M)|rewrite(reached_domain _ _ _ _ R);exact(proj2 M)]).
destruct(returned_seq_grade merge_call after_merge caller last ret suffix
(fun a b v Run=>falls_through_sound merge_call eq_refl a b _ Run) E S)
as (tail & j & h & Call & J & End & H & Eq).
destruct(completed_merge_call _ _ _ Mc Call J) as (entry & z & result & m & Me & B & Cost & Gl & RM & ->).
assert (Origin:merge_from s entry) by (split;[eapply Qaa.reached_trans;[eapply reached_child;[exact R|apply seq_left_run]|exact RM]|exists caller;auto]).
exists cut,entry,z,tail,last,result,pre,m,h;repeat first [assumption|exact (mapped_preserved _ _ _ _ Call Mc)|split];lia.
Qed.
End Qph.

Module Q0g.
Import Base.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import Ast.
Import QbT3 QbTY QrR QgF QdG Qhm QrL QaF QcG QbV QT QN.
Open Scope N_scope.
Definition recovery_cost:=261336857795280741362244793799120674793211.
Definition sender_seed:=encoding_table |+ (strlit "secp256k1_recover",recovery_cost).
Definition sender_helpers:=map strlit ["tx_signing_hash_mode";"signing_hash_pre155";"signing_hash_155";"signing_hash_2930";
"signing_hash_1559";"signing_hash_4844";"signing_hash_7702";"signature_recovery_parameters";"recover_transaction_public_key";
"sender_address_from_public_key";"recover_sender_with_chain_id"].
Definition sender_table:=fold_left add_with_ticks sender_helpers sender_seed.

Example recovery_lookup:normal_lookup recovery_table (strlit "secp256k1_recover")=Some recovery_cost.
Proof. vm_compute;reflexivity. Qed.
Lemma import_price {F} (m donor:summary_map) key value :
@normal_env F (normal_lookup m) -> @normal_env F (normal_lookup donor) -> normal_lookup donor key=Some value ->
@normal_env F (normal_lookup (m |+ (key,value))).
Proof.
intros M D V f ps p sh n Decl Q;unfold normal_lookup in Q;rewrite FLOOKUP_UPDATE in Q.
destruct(decide _) as [->|];[injection Q as <-;exact(D _ _ _ _ _ Decl V)|exact(M _ _ _ _ _ Decl Q)].
Qed.
Definition sender_seed_sound {F}:@normal_env F (normal_lookup sender_seed):=
@import_price F encoding_table recovery_table (strlit "secp256k1_recover") recovery_cost
(@encoding_table_sound F) (@recovery_table_sound F) recovery_lookup.
Definition sender_table_sound {F}:@normal_env F (normal_lookup sender_table):=
fold_property add_with_ticks (fun m=>@normal_env F (normal_lookup m)) (@add_with_ticks_sound F)
sender_helpers sender_seed (@sender_seed_sound F).
End Q0g.

Module QZw.
Import Base.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QeC Qph Q0g QJy QgF QyH QdG Qhm Qao Q0f Qb4 Qbs QQ QaF QaO QT Qa5 QJ.
Open Scope N_scope.
Definition helper_lookup (first second:summary_map) f:=match normal_lookup first f with
|Some n=>Some n|None=>normal_lookup second f end.



Definition prepare_price:=28116707968251753412722821994031952502502221301507882013254952.
Definition settle_price:=105255009181132128823045249672994747969344837156524801492451429387648609943807322.
Definition transaction_overhead:=prepare_price+settle_price+32.


Lemma helper_lookup_sound {F} a b:@normal_env F (normal_lookup a) -> @normal_env F (normal_lookup b) ->
@normal_env F (helper_lookup a b).
Proof. intros A B f ps p sh n D Q;unfold helper_lookup in Q;destruct(normal_lookup a f) eqn:L;
[injection Q as <-;exact(A _ _ _ _ _ D L)|exact(B _ _ _ _ _ D Q)]. Qed.
Local Opaque sender_table hash_precompile_table normal_lookup.
Definition tx_helpers_sound {F}:=@helper_lookup_sound F _ _ (@sender_table_sound F) (@hash_precompile_sound F).
Import QcG QU QY.







Definition message_and_merge_at {F} (s:state 64 F) (message merge:N):Prop:=
exists (entry done_ settlement combine final:state 64 F) out gas left bank result,
reached tx_body s (function_body guestFn_process_message_call) entry /\ mapped entry /\ evaluate(function_body guestFn_process_message_call,entry)=(Some(panSem.Return(ValWord out)),done_) /\
source_work statement_steps (function_body guestFn_process_message_call) entry=Some message /\
has_word settlement (strlit "gas") gas /\ gas_cell done_ out 0=panSem.Word left /\
gas_cell done_ out 56=panSem.Word bank /\ eval settlement gross_used=Some(ValWord(gas-left-bank)%w) /\
reached tx_body s gross_decl settlement /\ globals settlement=globals done_ /\ merge_from settlement combine /\ mapped settlement /\ mapped combine /\ evaluate(merge_body,combine)=(Some(panSem.Return result),final) /\ source_work statement_steps merge_body combine=Some merge.

Definition message_and_merge {F} message merge := exists s:state 64 F,message_and_merge_at s message merge.
End QZw.

Module Qbc0.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import QaO QgT QaF Qhm QT QN QQ QcG Qq1.
Open Scope N_scope.

Import Qax Qf4 QdG.
Import Q1u.
Import Ast.
Import QL6 QbV QrR QgF.
Import QU4 Qaid QtW.
Local Opaque guest_table.
Import Qa2D Qy8.
Import Qa1p.
Import QDl.
Import QJ.
Lemma checked_child_arenas {F} allow p (s:state 64 F) q u :
@arena_env F allow -> arena_check allow p=true -> mapped s -> guest_arenas s ->
child_run p s q u -> guest_arenas u.
Proof.
intros Env Check M A Child;destruct Child;try exact A.
- cbn [arena_check] in Check;apply Bool.andb_true_iff in Check as [Left Right].
eapply (arena_check_sound _ Env _ Left);[exact M|exact A|eassumption|exact I].
- cbn [arena_check] in Check. eapply (arena_check_sound _ Env _ Check (dec_clock s));[exact M|exact A|eassumption|].
destruct H3 as [->| ->];exact I.
- destruct dst as [[kind name]|];discriminate Check.
- cbn [arena_check] in Check;apply Bool.andb_true_iff in Check as [Head Tail].
destruct H as (vs & Args & Lookup & Clock);rewrite (proj1 M) in Lookup.
exact (Env _ Head _ _ _ _ Lookup (dec_clock s) u val M A H0).
Qed.
End Qbc0.

Module QaMX.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import QaO QgT QaF Qhm QT QN QQ QcG Qq1.
Open Scope N_scope.

Import Qax Qf4 QdG.
Import Q1u.
Import Ast.
Import QL6 QbV QrR QgF.
Import QU4 Qaid QtW.
Local Opaque guest_table.
Import Qa2D Qy8.
Import Qa1p.
Import QDl.
Import QJ Q07 Qbc0 QyH.
Section OrderedCounter.
Context {F:Type}.
Variable allow:mlstring->bool.
Hypothesis effects:@arena_env F allow.
Definition ordered_entry (_:prog 64) (s:state 64 F) := guest_arenas s.
Lemma ordered_checks (valid:prog 64->state 64 F->Prop) loop
(loops:forall g b,arena_check allow b=true -> forall extra,loop g b=Some extra ->
contextual_budget valid (While g b) (statement_steps (While g b)+extra)):
forall p,arena_check allow p=true -> context_checks valid (arena_check allow) loop p.
Proof.
fix IH 1;intros p Safe;destruct p;split;try exact Safe;cbn [arena_check] in Safe;try exact I;
try solve [apply IH,Safe|apply Bool.andb_true_iff in Safe as [L R];split;apply IH;assumption|
apply Bool.andb_true_iff in Safe as [L R];apply IH,R|apply loops,Safe].
destruct o as [[dst [[tag [key h]]|]]|];try exact I;destruct dst as [[kind slot]|];discriminate Safe.
Qed.
Lemma ordered_counted_quote callee d :
contextual_env ordered_entry callee -> forall p n,arena_check allow p=true ->
counted_quote callee d p=Some n -> @ordered_price F p n.
Proof.
intros env;induction d as [|d IH];intros p n Safe Q s M A r t k E ok W.
all:eapply (@contextual_quote F ordered_entry (arena_check allow) _ _ _ env p n _ Q s r t k A M E ok W).
Unshelve.
all:try exact (fun p s q u=>@checked_child_arenas F allow p s q u effects).
all:apply ordered_checks;[|exact Safe].
- intros g b H extra Price st res u j _ Map Run Good Work.
exact (checked_loop_price _ _ _ _ st j Price (proj1 Map) Work).
- intros g b H extra Price;cbn [counted_loop_extra] in Price.
destruct (normal_quote_using _ _ b) as [v|] eqn:B in Price;[|discriminate].
eapply (context_iteration_price ordered_entry);[|exact Price|].
+ intros st q u Map Order Step;exact (@checked_child_arenas F allow (While g b) st q u effects H Map Order Step).
+ intros st res u j Order Map;exact (IH _ _ H B st Map Order res u j).
Qed.
End OrderedCounter.
End QaMX.

Module QzC.
Import Base.
Import words.
Import lemmas.
Import asm.
Import panLang.
Import panSem.
Import Qhm QU QdQ Qd0 Qyi QaYK Qa0a QcG QQ QdG QaO QaF Qq1.
Open Scope N_scope.

Import QJ Q07 QyH.
Import string.
Import mlstring.
Definition scan_keys (g:exp 64) := match g with
| Cmp Less (Var Local i) (Var Local upper)=>Some(i,upper)
| _=>None end.
Fixpoint scan_extra (limit:mlstring->mlstring->option N) callee depth g b : option N :=
match depth with
| O=>None
| S d=>match scan_keys g,normal_quote_using (scan_extra limit callee d) callee b with
| Some(i,upper),Some n=>match limit i upper,nested_stride i b with
| Some cap,Some 1=>if cap <? dimword 64 then Some((statement_steps(While g b)+n)*cap) else None
| _,_=>None end
| _,_=>None end end.
Definition scan_quote limit callee depth := normal_quote_using (scan_extra limit callee depth) callee.
Definition scan_range {F} (valid:prog 64->state 64 F->Prop) limit g b :=forall i upper cap,
scan_keys g=Some(i,upper) -> limit i upper=Some cap -> forall s v,
mapped s -> valid (While g b) s -> eval s g=Some(ValWord v) -> v<>n2w 0 ->
exists w,has_word s i w /\ w2n w<cap.



Import QaMX Qbc0 Qax QbV.
Definition reached_ordered {F} root (start:state 64 F) p s:=reached root start p s /\ guest_arenas s.
Fixpoint program_ranges {F} (valid:prog 64 -> state 64 F -> Prop) limit (p:prog 64) : Prop :=
match p with
| While g b=>scan_range valid limit g b /\ program_ranges valid limit b
| Seq a b|If _ a b=>program_ranges valid limit a /\ program_ranges valid limit b
| Dec _ _ _ b|DecCall _ _ _ _ b|panLang.Call (Some(_,Some(_,(_,b)))) _ _=>program_ranges valid limit b
| _=>True end.
End QzC.

Module Qbq1.
Import Base.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import Ast.
Import QbT3 QbTY QrR QgF QdG Qhm QrL QaF QcG QbV QT QN.
Open Scope N_scope.
Import QyH.
Import QaK3 QJ Q07.
Import Qb0c QGd QDl Qasf.
Definition incorporation_effects := fold_left add_marked_routine
(builder_helpers++map strlit ["get_pre_tx_storage";"idx_start_storage";"update_builder_from_tx";
"htab_union_into";"merge_tx_into_block"]) sstore_effects.
Lemma incorporation_effects_sound {F} : @arena_env F incorporation_effects.
Proof. exact (@fold_marked_env F _ _ (@sstore_effects_sound F)). Qed.
Example incorporation_arena_checks :
(arena_check incorporation_effects (function_body guestFn_update_builder_from_tx),
arena_check incorporation_effects (function_body guestFn_incorporate_tx_into_block))=(true,true).
Proof. vm_compute;reflexivity. Qed.
End Qbq1.

Module QakC.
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
Import Qa1 QR9 QcG QgF QQ Qhx QaF QaO QT QU QtW Qxp QaB QN QTr QaI Qf4.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import QgB QBC Qyi QbB QaT QdQ.
Import QaA2 QMF QfW Qba.
Import QrC Qpu Qas8 QcE QcS Qad QaD Qat QaC QaM Qac.
Import QRA QlB Qae Qaj Qft Qkl QY.
Import QaEU QaUe QkD QanL QdG Qm5 Qjt QgT.
Import QEW Qdt Qhf QqM Qpz Qi1 Qgz Qj2.
Import QbqZ QcP Qdw QlC Qfi.
Import QaZ Qcs Qaq.
Import Qpw Qa8 QgY Qa6.
Import QhI Qa1o.
Import QbJA QZ Qc0.
Import QEI QkS.
Import Parameters SourceSemantics.
Definition layout_capacity stride := (2952790016-2701131776-88)/(stride+40)-1.
Lemma layout_capacity_bound {F} (s:state 64 F) tab keys nodes order pos size stride cap:
mapped s -> insertion_table_layout s tab keys nodes order pos size stride cap ->
cap<=layout_capacity stride /\ w2n pos<=layout_capacity stride.
Proof.
intros (_ & Dom) ((A & B & C) & D & E & Pos & _ & (Valid & _) & _).
rewrite (proj1 WORD_ADD_0),Dom in Valid;destruct (ordinary_cell _ Valid) as [Low _].
change (2701131776<=w2n tab) in Low;change (w2n order+(cap+1)*8<=2952790016) in C.
assert (Fits:(cap+1)*(stride+40)<=2952790016-2701131776-88) by nia.
assert (Q:cap+1<=(2952790016-2701131776-88)/(stride+40)).
{ apply N.div_le_lower_bound;[lia|rewrite N.mul_comm;exact Fits]. }
unfold layout_capacity;lia.
Qed.
End QakC.

Module QRX.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import QaO QgT QaF Qhm QT QN QQ QcG Qq1.
Open Scope N_scope.

Import Qax Qf4 QdG.
Import Q1u.
Import Ast.
Import QL6 QbV QrR QgF.
Import QU4 Qaid QtW.
Local Opaque guest_table.
Import Qa2D Qy8.
Import Qa1p.
Import QDl.
Import QzC QakC Qasf.
Definition builder_limits (outer inner:N) i upper :=
if decide ((i,upper)=(strlit "i",strlit "cap")) then Some outer else
if decide ((i,upper)=(strlit "j",strlit "icap")) then Some inner else None.
Definition bounded_builder_quote outer inner :=
scan_quote (builder_limits outer inner) builder_calls 2 (function_body guestFn_update_builder_from_tx).


Import Qbq1 QaK3 QJ.


Local Opaque scan_quote program_ranges guest_table builder_table normal_lookup storage_index_work arena_check incorporation_effects.


Definition layout_builder_work:=543911243972329305311567121819378407443896819840524141007344080031659094824853110.
End QRX.

Module QXA.
Import Base.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import Qb0h QbOn Qasf QZw QzC Qbq1 QRX QgF QJ QQ QU4 QT QaF QdG.
Open Scope N_scope.
Definition builder_ordinary:=helper_lookup account_price_table builder_table.
Definition mapped_builder_calls:=Qa2D.put_ordered builder_ordinary (strlit "idx_start_storage") mapped_index_price.


Local Opaque account_price_table builder_table mapped_index_price.


Definition full_table_builder_price:=293486803080831472088749006331653570459802966806224825713756573228073000.
End QXA.

Module QSm.
Import Base.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import Ast.
Import QbT3 QbTY QrR QgF QdG Qhm QrL QaF QcG QbV QT QN.
Open Scope N_scope.
Import QyH.
Definition merge_helpers := map strlit ["htab_new";"htab_item";"htab_union_into"].
Definition merge_prices := fold_left add_with_ticks merge_helpers (affine_prices 2).
Definition merge_quote := counted_quote (normal_lookup merge_prices) 2 (function_body guestFn_merge_tx_into_block).
Definition block_merge_work := 6773837220382997435376652345478208597461006057695486526214165273378887374388769.
Example block_merge_quote : merge_quote=Some block_merge_work.
Proof. vm_compute;reflexivity. Qed.
Local Opaque merge_prices affine_prices add_with_ticks normal_lookup counted_quote.
Definition merge_prices_sound {F}:@normal_env F (normal_lookup merge_prices):=
fold_property add_with_ticks (fun m=>@normal_env F (normal_lookup m)) (@add_with_ticks_sound F)
merge_helpers (affine_prices 2) (@affine_prices_sound F 2).
Theorem block_merge_budget {F}:@fine_budget F statement_steps (function_body guestFn_merge_tx_into_block) block_merge_work.
Proof. exact (@counted_quote_sound F (normal_lookup merge_prices) 2 (@merge_prices_sound F) (function_body guestFn_merge_tx_into_block) block_merge_work block_merge_quote). Qed.
End QSm.

Module QYE.
Import Base Classical.
Import panLang.
Import panSem.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit.
Import Submission.
Import QoZ QG QT QQ Qax QJ QS8 Qxl QE4 QzI QKW.
Open Scope N_scope.
Import string.
Import mlstring.
Import finite_map.
Import QGP QwY Qb4 QEJ QtM QWv QJz QN.
Import QHV QrV Qr4 QHW.
Import QuY QA7.
Import QXA QRX QSm QzC Qph.
Definition full_incorporation_work:=6+full_table_builder_price+block_merge_work.
End QYE.

Module Qyj.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import asm.
Import Ast.
Import panProps.
Import Qa1 QU QT QdG Qxp Qf4 QaF QQ QN Qhm QgF Qm5 QIs QL6 QcG Qm3 Qlm QQf QdQ Qq1 QgT QaO.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import extra.
Import SourceSemantics Parameters.
Import Qalw Qaf7 QagQ Q1u Qal1 QFq Qgz QtW.
Import Qly.
Import Qaie Qhx QrR Qq0 QagP.
Import list.

Import Qhg Qvi Qfn Qly QJ.
Import QJY QPX QyH.
Import QKW QvQ QrA QbV.
Import QzI Qal2 QJz QwY.
Import Qaoy.
Import QrV QIW.
Import Qr4 Q07.
Import QasC QcsO QPy.
Definition bal_helpers:=List.map strlit ["lst_new";"bal_ensure_account";"add_storage_read";"add_touched_account";"htab_keys";"u256_from_be";"bal_sort_gt"].
Definition bal_table:=fold_left add_counted_call bal_helpers ether_table.
Definition bal_fixed f:=match normal_lookup bal_table f with Some n=>Some n|None=>root_basis f end.
Definition bal_sort_calls (sort:N) f:=if bool_decide(f=strlit "sort_elems") then Some sort else bal_fixed f.
Definition bal_keys_quote sort:=normal_quote(bal_sort_calls sort)(function_body guestFn_sorted_keys32).
Definition bal_key_calls sort f:=if bool_decide(f=strlit "sorted_keys32") then bal_keys_quote sort else bal_sort_calls sort f.
Definition bal_account_quote sort:=framed_quote(bal_key_calls sort) 2 (function_body guestFn_bal_encode_account).
Definition bal_calls sort f:=if bool_decide(f=strlit "bal_encode_account") then bal_account_quote sort else bal_key_calls sort f.
Definition bal_quote sort:=framed_quote(bal_calls sort) 2 (function_body guestFn_build_block_access_list_rlp).






Import QrL.
Local Opaque ether_table root_basis.
Lemma bal_table_sound {F}:@normal_env F (normal_lookup bal_table).
Proof.
unfold bal_table;refine(fold_selected add_counted_call (fun m=>@normal_env F (normal_lookup m)) bal_helpers _ bal_helpers ether_table (fun b H=>H) ether_lookup_sound).
intros m f Env _;unfold add_counted_call;destruct(FLOOKUP guest_table f) as [[ps [b sh]]|] eqn:D;[|exact Env].
destruct(counted_quote _ _ _) as [j|] eqn:Q;[|exact Env].
exact(put_body_bound m f ps b sh j Env D (counted_quote_sound _ 2 Env b j Q)).
Qed.
Lemma bal_fixed_sound {F}:@normal_env F bal_fixed.
Proof.
intros f ps p sh n D;unfold bal_fixed;destruct(normal_lookup bal_table f) eqn:B;[intros [= <-];exact(bal_table_sound _ _ _ _ _ D B)|exact(root_basis_sound _ _ _ _ _ D)].
Qed.
Local Opaque bal_fixed.
Lemma reached_override {F} root (start:state 64 F) rest name ps p sh quote:
reached_env root start rest -> FLOOKUP guest_table name=Some(ps,(p,sh)) ->
(forall n,quote=Some n ->reached_budget root start p n) ->
reached_env root start (fun f=>if bool_decide(f=name) then quote else rest f).
Proof.
intros Env Decl Body f args b ret n D;destruct(bool_decide(f=name)) eqn:C;[|exact(Env _ _ _ _ _ D)].
apply bool_decide_spec in C;subst f;rewrite Decl in D;injection D as _ <- _;exact(Body _).
Qed.
Theorem access_encoding_price {F} root (start:state 64 F) sort n:
reached_budget root start (function_body guestFn_sort_elems) sort -> bal_quote sort=Some n ->
reached_budget root start (function_body guestFn_build_block_access_list_rlp) n.
Proof.
intros Sort Q.
assert(E:reached_env root start (bal_sort_calls sort)).
{ unfold bal_sort_calls;refine(reached_override root start bal_fixed (strlit "sort_elems")
[(strlit "p",One);(strlit "n",One);(strlit "esz",One);(strlit "kind",One);(strlit "tmp",One)]
(function_body guestFn_sort_elems) One _ _ _ _).
- intros f ps p sh k D P;apply everywhere_reached;exact(bal_fixed_sound _ _ _ _ _ D P).
- vm_compute;reflexivity.
- intros k [= <-];exact Sort. }
assert(K:reached_env root start (bal_key_calls sort)).
{ unfold bal_key_calls;refine(reached_override root start _ (strlit "sorted_keys32") [(strlit "t",One);(strlit "tmp",One)]
(function_body guestFn_sorted_keys32) (Comb [One;One]) _ E _ _).
- vm_compute;reflexivity.
- intros k P;exact(reached_quote_sound root start _ _ E _ _ (default_loops _) P). }
assert(A:reached_env root start (bal_calls sort)).
{ unfold bal_calls;refine(reached_override root start _ (strlit "bal_encode_account") [(strlit "dst",One);(strlit "addr",One);(strlit "ad",One);(strlit "tmp",One)]
(function_body guestFn_bal_encode_account) One _ K _ _).
- vm_compute;reflexivity.
- intros k P;exact(reached_framed_quote root start _ 2 K _ _ P). }
exact(reached_framed_quote root start _ 2 A _ _ Q).
Qed.
End Qyj.

Module QcJu.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import QbV QJy QbJB QrR QrL Qhm QdG QgF QN QT QcG QQ QaF QaO.
Open Scope N_scope.
Definition ready_seed:=hash_precompile_table |+ (strlit "compute_jumpdests",jumpdest_work).
Definition prep_helpers:=List.map strlit ["get_pre_state_account";"acct_is_empty";"is_account_alive";"get_delegated_code_address"].
Definition ready_table:=List.fold_left add_with_ticks prep_helpers ready_seed.
Definition dispatch_prep_quote:=normal_quote (normal_lookup ready_table) (function_body guestFn_prepare_dispatch).
Definition dispatch_prep_price:=19885858311591827617579760673718272046076810437319864443564883.
Example checked_dispatch_prep:dispatch_prep_quote=Some dispatch_prep_price.
Proof. vm_compute;reflexivity. Qed.
Local Opaque hash_precompile_table normal_lookup add_with_ticks.
Lemma ready_table_sound {F}:@normal_env F (normal_lookup ready_table).
Proof.
assert(JD:FLOOKUP guest_table (strlit "compute_jumpdests")=Some([(strlit "code",panLang.One);(strlit "n",panLang.One)],(function_body guestFn_compute_jumpdests,panLang.One))) by (vm_compute;reflexivity).
pose proof(@put_body_bound F _ _ _ _ _ _ hash_precompile_sound JD jumpdest_work_sound) as Seed.
exact(fold_property add_with_ticks (fun t=>@normal_env F (normal_lookup t)) (@add_with_ticks_sound F) prep_helpers ready_seed Seed).
Qed.
Theorem dispatch_prep_bound {F}:@fine_budget F statement_steps (function_body guestFn_prepare_dispatch) dispatch_prep_price.
Proof. exact(@normal_quote_sound F (normal_lookup ready_table) ready_table_sound _ _ checked_dispatch_prep). Qed.
End QcJu.

Module Qbof.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import asm.
Import panLang.
Import panSem panProps.
Import QU QdQ Qhm QQ Qhx Qq0 QtE Qd0 Qli.
Open Scope N_scope.

Import Parameters SourceSemantics.
Import QkS QTr QaB.
Import Qgu QrA.

Import QaM QOo.
Import QZ QRr QcG QaF QaO.
Import string.
Import mlstring.
Import Ast.
Import QRr QcG QaF QaO QZ0 QT Qyi.
Definition auth_loop:=match QZ0.first_while (function_body guestFn_set_delegation) with
| Some (g,b)=>While g b|None=>Skip end.
Definition auth_item:=match auth_loop with While _ b=>b|_=>Skip end.
Definition auth_address:=indexed_address(strlit "auths")(strlit "i")120.
Local Opaque evaluate.
Lemma auth_item_mapped {F} (s t:state 64 F):mapped s ->evaluate(auth_item,s)=(None,t) ->
exists w,eval s auth_address=Some(ValWord w) /\ sourceBase<=w2n w<heapEnd.
Proof.
intros M E;destruct(normal_decl _ _ _ _ _ _ E) as (v & u & A & Next & _).
change(eval s auth_address=Some v) in A.
destruct(indexed_inputs s (strlit "auths") (strlit "i") 120 v A) as (p & i & P & I & ->).
destruct(normal_decl _ _ _ _ _ _ Next) as (z & u1 & _ & Next1 & _).
destruct(normal_decl _ _ _ _ _ _ Next1) as (cid & u2 & Read & _).
exists(indexed_word p i 120);split;[exact A|].
cbn [eval is_wf_shape extra.OPT_MMAP set_var set_locals locals] in Read;rewrite !FLOOKUP_UPDATE in Read.
cbn in Read;rewrite ?(proj1 WORD_ADD_0) in Read;unfold mem_load in Read;cbn [mem_load_f] in Read.
destruct(classical_dec _) as [D|] in Read;[|discriminate Read].
change(memaddrs s (indexed_word p i 120)) in D;rewrite(proj2 M) in D;destruct(ordinary_cell _ D);lia.
Qed.
Lemma auth_rank_decreases w:sourceBase<=w2n w<heapEnd ->
arena_rank(w+n2w 120)%w 120<arena_rank w 120.
Proof.
intro Room;unfold arena_rank;rewrite frame_slot_offset by (change(dimword 64) with 18446744073709551616;change(2701131776<=w2n w<33806089704) in Room;lia).
rewrite !N.max_r by lia;lia.
Qed.
Lemma auth_window {F} price:@fine_budget F statement_steps auth_item price ->
@fine_budget F statement_steps auth_loop
(statement_steps auth_loop+(statement_steps auth_loop+price)*window_budget 120).
Proof.
intros Price s r t k M E Good W.
set(rank:=fun st:state 64 F=>1+match eval st auth_address with Some(Val(Word w))=>arena_rank w 120|_=>0 end).
set(g:=Cmp Less (Var Local(strlit "i")) (Var Local(strlit "n")):exp 64).
change (evaluate(While g auth_item,s)=(r,t)) in E;change(source_work statement_steps (While g auth_item)s=Some k) in W.
assert(C:k<=statement_steps auth_loop+(statement_steps auth_loop+price)*rank s).
{ eapply(ranked_fine_work statement_steps g auth_item (fun st n=>mapped st /\ n=rank st) price);
[|exact(conj M eq_refl)|exact E|exact Good|exact W].
intros st n v res u [Map ->] G NZ Cl Run Ok;split;[intros h H;exact(Price (dec_clock st) _ _ h Map Run Ok H)|].
destruct(signed_guard_taken _ _ _ _ G NZ) as (i & I & Rng).
pose proof(nested_stride_sound (strlit "i") auth_item 1 eq_refl (dec_clock st) i I) as Delta;rewrite Run in Delta.
destruct res as [rr|];[destruct rr|];try solve[unfold rank;lia|contradiction].
destruct(auth_item_mapped (dec_clock st) u Map Run) as (w & A & Room).
destruct(indexed_inputs (dec_clock st) (strlit "auths") (strlit "i") 120 _ A) as (p & idx & P & Ix & Eq);injection Eq as ->.
change(has_word st (strlit "i") idx) in Ix;unfold has_word in Ix;rewrite I in Ix;injection Ix as <-.
pose proof(nested_stride_sound (strlit "auths") auth_item 0 eq_refl (dec_clock st) p P) as Same;rewrite Run,(proj1 WORD_ADD_0) in Same.
exists(rank u);split;[|split;[exact(mapped_preserved _ _ _ _ Run Map)|reflexivity]].
unfold rank,auth_address;rewrite(indexed_eval u _ _ _ _ 120 Same Delta),indexed_addr_advance.
change(1*120) with 120;unfold dec_clock in A;rewrite eval_set_clock in A;unfold auth_address in A;rewrite A;apply N.add_lt_mono_l,auth_rank_decreases,Room. }
eapply N.le_trans;[exact C|];apply N.add_le_mono_l,N.mul_le_mono_l;unfold rank,window_budget.
destruct(eval s _) as [[[w]| |]|];try lia;unfold arena_rank;apply N.add_le_mono_l,N.Div0.div_le_mono;lia.
Qed.




 
End Qbof.

Module Qbog.
Import Base.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import Ast.
Import QcJu Qbof Q0g QbV Qhm QgF QrR QrL QdG QN QT QcG QaF QaO QkS.
Open Scope N_scope.
Definition recovery_price:=261336857797455640426627111701187798234936.
Example recover_authority_quote:normal_quote(normal_lookup sender_table)(function_body guestFn_recover_authority)=Some recovery_price.
Proof. vm_compute;reflexivity. Qed.
Definition auth_seed:=ready_table |+ (strlit "recover_authority",recovery_price).
Definition auth_helpers:=List.map strlit ["is_valid_delegation";"validate_authorization_checks";"account_exists";"set_code";"increment_nonce"].
Definition auth_table:=fold_left add_with_ticks auth_helpers auth_seed.
Local Opaque normal_lookup ready_table sender_table add_with_ticks.
Lemma auth_env {F}:@normal_env F (normal_lookup auth_table).
Proof.
assert(Fn:FLOOKUP guest_table(strlit "recover_authority")=Some([(strlit "auth",One)],(function_body guestFn_recover_authority,One))) by (vm_compute;reflexivity).
pose proof(@normal_quote_sound F _ sender_table_sound _ _ recover_authority_quote) as R.
pose proof(@put_body_bound F _ _ _ _ _ _ ready_table_sound Fn R) as S.
exact(fold_property add_with_ticks (fun t=>@normal_env F (normal_lookup t)) (@add_with_ticks_sound F) auth_helpers auth_seed S).
Qed.
Definition item_quote:=normal_quote(normal_lookup auth_table)auth_item.
Definition authorization_extra (price:N) (g:exp 64) (b:prog 64):=Some((statement_steps (While g b)+price)*window_budget 120).
Definition delegation_quote price:=normal_quote_using (authorization_extra price)(normal_lookup auth_table)(function_body guestFn_set_delegation).
Definition item_price:=25591743792530026171871010946008750840926254800628651894652906.
Definition delegation_price:=6633584315506222343477922255396674188764548999776063479588905761232936.
Example checked_authorizations:(item_quote,delegation_quote item_price)=(Some item_price,Some delegation_price).
Proof. vm_compute;reflexivity. Qed.
Theorem delegation_budget {F}:@fine_budget F statement_steps (function_body guestFn_set_delegation) delegation_price.
Proof.
pose proof(f_equal fst checked_authorizations) as Quote;change(item_quote=Some item_price) in Quote.
pose proof(@normal_quote_sound F (normal_lookup auth_table) auth_env auth_item item_price Quote) as Item.
refine(@normal_quote_using_sound _ _ _ auth_env _ _ _ (f_equal snd checked_authorizations)).
unfold function_body;cbn [guestFn_set_delegation body loop_obligations].
repeat split;intros extra [= <-];exact(auth_window item_price Item).
Qed.
End Qbog.
