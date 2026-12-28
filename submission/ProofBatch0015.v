From Candidate Require Import ProofBatch0000 ProofBatch0004 ProofBatch0006 ProofBatch0014 ProofBatch0011 ProofBatch0005 ProofBatch0007 ProofBatch0009 ProofBatch0013 ProofBatch0012 ProofBatch0003 ProofBatch0008 ProofBatch0001 ProofBatch0010.
From Galette Require Base Classical.
From Galette.HOL.src.n_bit Require words alignment.
From Galette.HOL.src.n_bit.words Require lemmas.
From Galette.HOL.src.finite_maps Require finite_map.
From Galette.HOL.src.string Require string.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.cakeml.compiler.encoders.asm Require asm.
From Galette.cakeml.pancake Require panLang.
From Galette.cakeml.pancake.semantics Require panSem panProps.
From InitE.Guest Require Ast GasLimit HostMemory.
From InitE.InitE Require SourceSemantics Parameters.
From Galette.HOL.src.list.src Require list.
From Galette.HOL.src.coretypes Require option.
From Galette.cakeml.compiler.backend Require wordLang.
From Galette.cakeml.semantics.ffi Require ffi.
From Galette.cakeml.semantics.proofs Require semanticsProps.
From Galette.HOL.src.list.src.list Require extra.

Module QlB.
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
Import QU QaI QaC QgX QT.
Open Scope N_scope.

Definition fixed_offset (base:mlstring) (a:exp 64) : option N :=
match a with
|Var Local k=>if decide(k=base) then Some 0 else None
|Op Add [Var Local k;Const w]=>if decide(k=base) then Some(w2n w) else None
| _=>None end.
Lemma fixed_address {F} key a off (s:state 64 F) base :
fixed_offset key a=Some off -> has_word s key base -> eval s a=Some(ValWord(base+n2w off)%w).
Proof.
destruct a;cbn [fixed_offset];try discriminate.
- destruct v;try discriminate;destruct (decide _) as [->|];[|discriminate];intros [= <-] K;rewrite (proj1 WORD_ADD_0);exact K.
- destruct b;try discriminate;destruct l as [|x [|y rest]];try discriminate;destruct x;try discriminate;destruct v;try discriminate;destruct y;try discriminate;destruct rest;try discriminate.
destruct (decide _) as [->|];[|discriminate];intros [= <-] K;rewrite n2w_w2n;apply increment_eval,K.
Qed.

Definition scalar_rhs (e:exp 64) :=
match e with Op _ _|panLang.Shift _ _ _|Const _=>true|_=>false end.
Lemma scalar_rhs_value {F} e (s:state 64 F) v :
scalar_rhs e=true -> eval s e=Some v -> exists w,v=ValWord w.
Proof.
destruct e;cbn [scalar_rhs];try discriminate;intros _ E.
- injection E as <-;eauto.
- eapply op_returns_word;exact E.
- cbn [eval] in E;destruct (eval s e1) as [[[a]| | ]|],(eval s e2) as [[[b]| | ]|];try discriminate.
destruct (wordLang.word_sh _ _ _) in E;[injection E as <-;eauto|discriminate].
Qed.

 
Fixpoint fixed_stores (base:mlstring) (p:prog 64) : option (list N) :=
match p with
|Seq (Store a e) b=>match fixed_offset base a,fixed_stores base b with
|Some off,Some rest=>if scalar_rhs e then Some(off::rest) else None |_,_=>None end
|panLang.Return _=>Some [] | _=>None end.
Lemma fixed_stores_sound {F} key p offsets :
fixed_stores key p=Some offsets -> forall (s t:state 64 F) base addr r,
has_word s key base -> (forall i,List.In i offsets -> addr<>(base+n2w i)%w) ->
evaluate(p,s)=(r,t) -> memory t addr=memory s addr.
Proof.
revert offsets;induction p;intros offsets Q st t base addr r K Out E;try discriminate Q.
- destruct p1;try discriminate Q;cbn [fixed_stores] in Q.
destruct (fixed_offset key e) as [off|] eqn:A;[|discriminate].
destruct (fixed_stores key p2) as [rest|] eqn:Tail;[|discriminate].
destruct (scalar_rhs e0) eqn:S;[|discriminate];injection Q as <-.
rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite fix_clock_evaluate in E.
destruct (evaluate(Store e e0,st)) as [res u] eqn:B.
assert (Frame:locals u=locals st /\ memory u addr=memory st addr).
{ rewrite evaluate_eqn in B;cbn [evaluate_body] in B;rewrite (fixed_address _ _ _ _ _ A K) in B.
destruct (eval st e0) as [v|] eqn:V;[|injection B as <- <-;auto].
destruct (scalar_rhs_value _ _ _ S V) as [w ->];cbn [ValWord flatten mem_stores] in B;unfold mem_store in B.
destruct (classical_dec _);[|injection B as <- <-;auto];injection B as <- <-;split;[reflexivity|].
cbn [set_memory memory];rewrite combin.APPLY_UPDATE_THM;destruct (decide _) as [Eq|];[exfalso;exact (Out off (or_introl eq_refl) (eq_sym Eq))|reflexivity]. }
destruct Frame as (Loc & M);destruct res;[injection E as <- <-;exact M|].
rewrite (IHp2 rest eq_refl u t base addr r);[exact M|unfold has_word;rewrite Loc;exact K|intros i In;apply Out;right;exact In|exact E].
- rewrite evaluate_eqn in E;cbn [evaluate_body] in E;destruct (eval st e);[destruct (_<=?_)|];injection E as <- <-;reflexivity.
Qed.
Example digit_offsets : fixed_stores (strlit "p") (function_body guestFn_u256_to_digits)=Some [0;8;16;24;32;40;48;56].
Proof. reflexivity. Qed.

Import Qgr QlI.
Definition digit_clear key (n:N) : prog 64 :=
While (Cmp Lower (Var Local (strlit "i")) (Const(n2w n)))
(Seq (Store (indexed_address key (strlit "i") 8) (Const(n2w 0)))
(Assign Local (strlit "i") (increment (strlit "i") (n2w 1)))).

Lemma clear_digits_memory {F} key n (s t:state 64 F) addr r :
key<>strlit "i" -> n<dimword 64 ->
(forall base i,has_word s key base -> w2n i<n -> addr<>indexed_word base i 8) ->
evaluate(digit_clear key n,s)=(r,t) -> memory t addr=memory s addr.
Proof.
intros Different Small;unfold digit_clear;remember (clock s) as fuel;revert s Heqfuel.
induction fuel as [fuel IH] using (well_founded_induction N.lt_wf_0);intros st -> Safe Run.
rewrite evaluate_eqn in Run;cbn [evaluate_body] in Run;rewrite fix_clock_evaluate in Run.
destruct (eval st (Cmp _ _ _)) as [[[w]| | ]|] eqn:G;try solve [injection Run as <- <-;reflexivity].
destruct (negb _) eqn:Z;[|injection Run as <- <-;reflexivity].
destruct (clock st=?0) eqn:C;[injection Run as <- <-;reflexivity|apply N.eqb_neq in C].
destruct (evaluate(Seq _ _,dec_clock st)) as [o u] eqn:B.
pose proof (evaluate_clock _ _ _ _ B) as Time;change (clock u<=clock st-1) in Time.
assert (Facts:memory u addr=memory st addr /\ FLOOKUP(locals u)key=FLOOKUP(locals st)key).
{ rewrite evaluate_eqn in B;cbn [evaluate_body] in B;rewrite fix_clock_evaluate in B.
rewrite (evaluate_eqn (Store _ _)) in B;cbn [evaluate_body] in B.
destruct (eval (dec_clock st) (indexed_address key (strlit "i") 8)) as [a|] eqn:A;[|injection B as <- <-;auto].
destruct (indexed_inputs _ _ _ _ _ A) as (base & i & Base & Id & ->).
assert (Less:w2n i<n).
{ cbn [eval] in G;rewrite Id in G;cbn [ValWord word_cmp] in G;rewrite word_lo_w2n,w2n_n2w,N.mod_small in G by exact Small.
destruct (N.ltb_spec (w2n i) n);[assumption|injection G as <-;discriminate Z]. }
cbn [eval ValWord flatten mem_stores] in B;unfold mem_store in B.
destruct (classical_dec _) in B;[|injection B as <- <-;auto].
rewrite evaluate_eqn in B;cbn [evaluate_body] in B.
destruct (eval _ (increment _ _));[destruct (is_valid_value _ _ _ _)|];injection B as <- <-;
split;cbn [set_var set_locals locals set_memory set_clock dec_clock memory];try reflexivity.
all:try solve [rewrite FLOOKUP_UPDATE;destruct (decide _);congruence].
all:rewrite combin.APPLY_UPDATE_THM;destruct (decide _) as [Eq|];[exfalso;exact (Safe _ _ Base Less (eq_sym Eq))|reflexivity]. }
destruct Facts as (Mem & Slot);destruct o as [[]|];try solve [injection Run as <- <-;exact Mem].
all:refine (eq_trans (IH (clock u) ltac:(lia) u eq_refl _ Run) Mem);
intros base i Base Lt;apply Safe;[unfold has_word in *;rewrite <-Slot;exact Base|exact Lt].
Qed.
End QlB.

Module QoH.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem.
Import Ast.
Import QT QN QJ Qaf Qf8 Qag Qce Qno Qjj QlB QU Qgr QbW.
Open Scope N_scope.

Inductive template :=
| literal (n:N) | local (k:mlstring) | plus (a b:template) | product (a b:template) | lower (a b:template).
Fixpoint expression (pat:template) : exp 64 := match pat with
| literal n=>Const(n2w n) |local k=>Var Local k
|plus a b=>Op Add [expression a;expression b] |product a b=>Panop Mul [expression a;expression b]
|lower a b=>Cmp Lower (expression a) (expression b) end.
Fixpoint matches (pat:template) (e:exp 64) :=match pat,e with
|literal n,Const w=>bool_decide(w=n2w n) |local k,Var Local x=>bool_decide(x=k)
|plus a b,Op Add [x;y]|product a b,Panop Mul [x;y]|lower a b,Cmp Lower x y=>matches a x && matches b y
|_,_=>false end.
Lemma matches_sound pat e:matches pat e=true -> e=expression pat.
Proof.
revert e;induction pat;intros e;destruct e;cbn [matches];try discriminate.
- intro H;apply bool_decide_spec in H;subst;reflexivity.
- destruct v;try discriminate;intro H;apply bool_decide_spec in H;subst;reflexivity.
- destruct b;try discriminate;destruct l as [|x [|y [|z l]]];try discriminate.
intros H;apply Bool.andb_true_iff in H as [A B];rewrite (IHpat1 _ A),(IHpat2 _ B);reflexivity.
- destruct p;try discriminate;destruct l as [|x [|y [|z l]]];try discriminate.
intros H;apply Bool.andb_true_iff in H as [A B];rewrite (IHpat1 _ A),(IHpat2 _ B);reflexivity.
- destruct c;try discriminate;intros H;apply Bool.andb_true_iff in H as [A B];rewrite (IHpat1 _ A),(IHpat2 _ B);reflexivity.
Qed.
Definition clear_base b := strlit(if b:bool then "q" else "r").
Definition clear_count b : N := if b:bool then 16 else 8.
Definition is_clear b (p:prog 64) := let i:=local(strlit "i") in match p with
|While g (Seq (Store a e) (Assign Local k next))=>
matches (lower i (literal(clear_count b))) g && matches (plus (local(clear_base b)) (product i (literal 8))) a &&
matches (literal 0) e && bool_decide(k=strlit "i") && matches (plus i (literal 1)) next
| _=>false end.


Definition clear_case p:=if is_clear true p then Some true else if is_clear false p then Some false else None.
Definition clear_site p:=match clear_case p with Some _=>true|_=>false end.



Definition named (a b:mlstring):=bool_decide(a=b).









Local Opaque function_body evaluate guest_table.
Lemma lookup_body f ps body sh (vs:list(panSem.v 64)) p ls rt :
FLOOKUP guest_table f=Some(ps,(body,sh)) -> lookup_code guest_table f vs=Some(p,(ls,rt)) -> p=body.
Proof. intros D L;unfold lookup_code in L;rewrite D in L;destruct (_ && _)%bool in L;congruence. Qed.
Definition index_product i := product i (literal 8).
Definition sym k := local (strlit k).
Definition indexed k i := plus (sym k) (index_product i).
Definition division_destinations :=
[indexed "q" (sym "j");sym "r";indexed "vn" (sym "i");sym "vn";indexed "un" (sym "m");
indexed "un" (sym "i");sym "un";indexed "un" (plus (sym "i") (sym "j"));
indexed "un" (plus (sym "j") (sym "n"));indexed "r" (sym "i")].
Definition division_write (a e:exp 64) := existsb (fun pat=>matches pat a) division_destinations.








Section Blob.
Context {F:Type} (root:prog 64) (start:state 64 F) (addr:word 64).
Hypothesis Code:code start=guest_table.










End Blob.
End QoH.

Module Qc9v.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qaf QT QN Qac Qag Qf8 QoH QJ.
Open Scope N_scope.



Definition gas_field_writers f := existsb (fun k=>bool_decide(f=strlit k))
["get_account";"get_code";"calculate_blob_gas_price"].










 
End Qc9v.

Module Qao.
Import Base.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem.
Import Ast.
Import Qgg Qcy QaL Qa5 QU QJ QT QN Qcp Q0x Qhj Q0y Qag QY Qaf Qc9v.
Open Scope N_scope.
Definition tx_body:=function_body guestFn_process_transaction.
Definition after_check:=match find_binding (strlit "price") tx_body with
|Some(DecCall _ _ _ _ b)=>b | _=>Skip end.


Definition after_gas:=match declaration_named (strlit "gas") after_check with
|Some(Dec _ _ _ b)=>b | _=>Skip end.
Definition tx_args: list(exp 64):=[loc "tx";loc "sender"].
Definition admission_binding:=DecCall (strlit "price") (Comb [One;One;One;One]) (strlit "check_transaction") tx_args after_check.
Definition intrinsic_add:=Op Add [RField 0 (loc "intrinsic");RField 1 (loc "intrinsic")].
Definition charge_binding:=DecCall (strlit "intrinsic") (Comb[One;One;One]) (strlit "validate_transaction") tx_args
(Seq Skip (Dec (strlit "intrinsic_gas") One intrinsic_add admission_binding)).
Definition binding_name k (p:prog 64):= match p with DecCall x _ _ _ _ =>bool_decide(x=strlit k)|_=>false end.
Definition decl_name k (p:prog 64):= match p with Dec x _ _ _=>bool_decide(x=strlit k)|_=>false end.






Lemma mapped_body {F} (s:state 64 F) name (args:list(panSem.v 64)) ps body proto b ls rt :
code s=guest_table -> FLOOKUP guest_table name=Some(ps,(body,proto)) ->
lookup_code (code s) name args=Some(b,(ls,rt)) -> b=body.
Proof. intros C Fn L;unfold lookup_code in L;rewrite C,Fn in L;destruct (_ && _)%bool in L;congruence. Qed.



Definition transaction_reads {F} root (start validation admission debit:state 64 F) checked gas :=
eval admission tx_gas_load=Some(ValWord checked) /\
exists tx,has_word validation (strlit "tx") tx /\ has_word admission (strlit "tx") tx /\
has_word debit (strlit "tx") tx /\ gas_cell admission tx 144=panSem.Word checked /\
gas_cell debit tx 144=panSem.Word gas /\
(cell_calls root start (tx+n2w 144)%w gas_field_writers -> checked=gas).

 



Lemma returning_launch_gas {F} root (start launch t:state 64 F) gas i tail ret :
code launch=guest_table -> reached root start (split_launch tail) launch ->
has_word launch (strlit "gas") gas -> has_word launch (strlit "intrinsic_gas") i ->
eval launch (RField 0 (loc "intrinsic"))=Some(ValWord i) ->
evaluate(split_launch tail,launch)=(Some(panSem.Return ret),t) ->
exists u last,reached root start tail u /\ has_word u (strlit "gas") gas /\ has_word u (strlit "mgas") (regular_start gas i i) /\
has_word u (strlit "reservoir") (bank_start gas i i) /\ evaluate(tail,u)=(Some(panSem.Return ret),last).
Proof.
intros C R G I Field Run.
destruct (returning_declaration _ _ _ _ _ _ _ _ _ R Run) as (exec & l1 & E & _ & D1 & B1).
cbn [sub loc eval extra.OPT_MMAP] in E;rewrite G,I in E;injection E as <-.
destruct (returning_declaration _ _ _ _ _ _ _ _ _ D1 B1) as (budget & l2 & V & _ & D2 & B2).
cbn [sub loc eval extra.OPT_MMAP set_var set_locals locals] in V;rewrite FLOOKUP_UPDATE in V.
destruct (decide(strlit "execution_gas"=strlit "intrinsic")) as [Bad|] in V;[discriminate Bad|]. cbn [eval loc] in Field;rewrite Field in V;injection V as <-.
destruct (returning_binding _ _ _ _ _ _ _ _ _ _ D2 B2) as (vs & pc & ls & sh & val & z & l3 & A & L & _ & Min & D3 & B3).
cbn [loc eval extra.OPT_MMAP set_var set_locals locals] in A;rewrite !FLOOKUP_UPDATE in A;injection A as <-.
cbn [set_var set_locals code] in L;rewrite C in L.
lazymatch type of Min with evaluate(_,set_locals _ ?st)=_ =>pose proof (guest_select true _ _ _ _ _ st _ _ L Min) as -> end.
destruct (returning_declaration _ _ _ _ _ _ _ _ _ D3 B3) as (bank & last & BV & _ & DT & BT).
cbn [sub loc eval extra.OPT_MMAP set_var set_locals locals] in BV;rewrite !FLOOKUP_UPDATE in BV;injection BV as <-.
lazymatch type of DT with reached _ _ _ ?u=>exists u,last end.
split;[exact DT|];split;[|split;[|split;[|exact BT]]];unfold has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;first [exact G|reflexivity].
Qed.
Lemma returning_launch {F} root (start launch t:state 64 F) gas i tail ret :
code launch=guest_table -> reached root start (split_launch tail) launch ->
has_word launch (strlit "gas") gas -> has_word launch (strlit "intrinsic_gas") i ->
eval launch (RField 0 (loc "intrinsic"))=Some(ValWord i) ->
evaluate(split_launch tail,launch)=(Some(panSem.Return ret),t) ->
exists u last,reached root start tail u /\ has_word u (strlit "mgas") (regular_start gas i i) /\
has_word u (strlit "reservoir") (bank_start gas i i) /\ evaluate(tail,u)=(Some(panSem.Return ret),last).
Proof.
intros C R G I V E;destruct(returning_launch_gas _ _ _ _ _ _ _ _ C R G I V E)
as (u & last & Site & _ & Reg & Bank & Run);exists u,last;auto.
Qed.
End Qao.

Module Qaa.
Import Base.
Import panSem.
Import QJ.
Lemma reached_trans {F} root (start:state 64 F) p s q t :
reached root start p s -> reached p s q t -> reached root start q t.
Proof. intros Head Tail;induction Tail;[exact Head|eapply reached_child;eassumption]. Qed.
End Qaa.

Module QhG.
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
Import Qa9 QGU QT Qat QU QZ Qau Qaq QaB QN QQ Qdk Qaj QaC QaI Qba.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Definition local_offset_expr key k:exp 64 :=
if k=?0 then Var Local key else Op Add [Var Local key;Const(n2w k)].
Lemma local_offset_value {F} (s:state 64 F) key k p:
has_word s key p -> eval s (local_offset_expr key k)=Some(ValWord(p+n2w k)%w).
Proof.
intros P;unfold local_offset_expr;destruct (N.eqb_spec k 0) as [->|_].
- rewrite (proj1 WORD_ADD_0);exact P.
- cbn [eval extra.OPT_MMAP];rewrite P;change (Some(ValWord(p+(n2w k+n2w 0))%w)=Some(ValWord(p+n2w k)%w));rewrite (proj1 WORD_ADD_0);reflexivity.
Qed.
Definition writes_in {F} (s t:state 64 F) base size:=
globals t=globals s /\ unchanged_around_bytes s t base size.
Lemma byte_then_return {F} (s t:state 64 F) key off p dst value tail ret base size:
dst=local_offset_expr key off -> has_word s key p -> w2n p+off<dimword 64 ->
base<=w2n p+off<base+size ->
(forall u:state 64 F,has_word u key p -> evaluate(tail,u)=(Some(panSem.Return ret),t) ->
writes_in u t base size) ->
evaluate(Seq(StoreByte dst value)tail,s)=(Some(panSem.Return ret),t) ->
writes_in s t base size.
Proof.
intros -> P Fit In IH E.
destruct (seq_return_after _ _ _ _ _ (fun a b v R=>byte_assign_exit (StoreByte (local_offset_expr key off) value) eq_refl a b _ R) E) as (u & Write & End).
assert (R:base<=w2n(p+n2w off)%w<base+size) by (rewrite frame_slot_offset by lia;exact In).
destruct (byte_write_range _ _ s u _ _ _ (local_offset_value _ _ _ _ P) R Write) as (L & G & Outside).
assert (Pu:has_word u key p) by (unfold has_word;rewrite L;exact P).
destruct (IH u Pu End) as (Gt & Ot);split;[congruence|intros a A;rewrite Ot by exact A;exact (Outside a A)].
Qed.
Lemma return_writes_in {F} (s t:state 64 F) e ret base size:
evaluate(panLang.Return e,s)=(Some(panSem.Return ret),t) -> writes_in s t base size.
Proof.
rewrite evaluate_eqn;cbn [evaluate_body];destruct (eval s e);try discriminate;destruct (_<=?_);try discriminate.
intros [= <- <-];split;[reflexivity|intros a A;reflexivity].
Qed.
Lemma st_be32_writes {F} (s t:state 64 F) p ret base size:
has_word s (strlit "p") p -> w2n p+4<=dimword 64 ->
base<=w2n p -> w2n p+4<=base+size ->
evaluate(function_body guestFn_st_be32,s)=(Some(panSem.Return ret),t) -> writes_in s t base size.
Proof.
intros P Fit Lo Hi;unfold function_body;cbn [guestFn_st_be32 body].
eapply (byte_then_return _ _ _ 0 _ _ _ _ _ _ _ eq_refl P);[lia|lia|intros u P1].
eapply (byte_then_return _ _ _ 1 _ _ _ _ _ _ _ eq_refl P1);[lia|lia|intros v P2].
eapply (byte_then_return _ _ _ 2 _ _ _ _ _ _ _ eq_refl P2);[lia|lia|intros w P3].
eapply (byte_then_return _ _ _ 3 _ _ _ _ _ _ _ eq_refl P3);[lia|lia|intros z P4].
apply return_writes_in.
Qed.

Import Qac QkN QgX Qcu.
Lemma bswap64_frame {F}:@preserves_frame F (function_body guestFn_bswap64).
Proof.
assert (Env:@observed_env F _ (fun s=>s) (fun _=>false)) by (intros f Bad;discriminate Bad).
exact (@read_only_observation F _ (fun s=>s) (fun _=>false) Env (function_body guestFn_bswap64) eq_refl).
Qed.
Lemma bswap64_word {F} (s t:state 64 F) ret:
evaluate(function_body guestFn_bswap64,s)=(Some(panSem.Return ret),t) -> exists w,ret=ValWord w.
Proof.
intro Run;do 2 (lazymatch type of Run with evaluate(?p,_) = _ =>
let E:=fresh in pose proof Run as E;cbv [function_body guestFn_bswap64 body] in E;
lazymatch type of E with evaluate(Seq ?a _,_)=_ =>
destruct (seq_return_after _ _ _ _ _ (fun st en v H=>falls_through_sound a eq_refl st en _ H) E) as (? & _ & Run');clear E Run;rename Run' into Run end end).
rewrite evaluate_eqn in Run;cbn [evaluate_body] in Run;destruct (eval _ _) as [v|] eqn:V;try discriminate Run.
destruct (_<=?_);try discriminate Run;injection Run as <- _;exact(op_returns_word _ _ _ _ V).
Qed.

Lemma call_store_range {F} f body (s t:state 64 F) dst value tail ret p base size:
FLOOKUP guest_table f=Some([(strlit "p",One);(strlit "v",One)],(body,One)) ->
code s=guest_table -> eval s dst=Some(ValWord p) ->
(forall (u z:state 64 F) rv,code u=guest_table -> has_word u (strlit "p") p ->
evaluate(body,u)=(Some(panSem.Return rv),z) -> writes_in u z base size) ->
evaluate(Seq (Call(Some(None,None))f [dst;value]) tail,s)=(Some(panSem.Return ret),t) ->
exists u,locals u=locals s /\ code u=guest_table /\ writes_in s u base size /\
evaluate(tail,u)=(Some(panSem.Return ret),t).
Proof.
intros Fn Code D Price E.
destruct (call_then_return _ _ _ _ _ _ E) as (vs & pc & ls & sh & rv & z & Args & L & Call & Run).
cbn [extra.OPT_MMAP] in Args;rewrite D in Args;destruct (eval s value);try discriminate Args;injection Args as <-.
unfold lookup_code in L;rewrite Code,Fn in L;destruct (_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Call with evaluate(_,?entry)=_=>pose proof(Price entry z rv Code eq_refl Call) as Effect end.
exists (set_locals(locals s) z);split;[reflexivity|split;[|split;[exact Effect|exact Run]]].
change (code z=guest_table);rewrite (evaluate_code_invariant _ _ _ _ Call);exact Code.
Qed.
Lemma writes_in_trans {F} (s u t:state 64 F) base size:
writes_in s u base size -> writes_in u t base size -> writes_in s t base size.
Proof. intros (G & U) (G' & T);split;[congruence|intros a R;rewrite T by exact R;exact(U a R)]. Qed.
Lemma store32_lookup:FLOOKUP guest_table(strlit "st_be32")=Some([(strlit "p",One);(strlit "v",One)],(function_body guestFn_st_be32,One)).
Proof. vm_compute;reflexivity. Qed.
Definition aligned_store64:prog 64:=DecCall (strlit "w") One (strlit "bswap64") [Var Local(strlit "v")]
(Seq (Store (Var Local(strlit "p")) (Var Local(strlit "w"))) (panLang.Return(Const(n2w 0)))).
Lemma aligned_store64_writes {F} (s t:state 64 F) p ret base size:
code s=guest_table -> has_word s (strlit "p") p -> base<=w2n p -> w2n p+8<=base+size ->
evaluate(aligned_store64,s)=(Some(panSem.Return ret),t) -> writes_in s t base size.
Proof.
intros Code P Lo Hi E.
destruct (returned_bind_state _ _ _ _ _ _ _ _ E) as (vs & b & ls & sh & rv & z & u & _ & L & Call & Run & ->).
assert (Fn:FLOOKUP guest_table(strlit "bswap64")=Some([(strlit "x",One)],(function_body guestFn_bswap64,One))) by (vm_compute;reflexivity).
unfold lookup_code in L;rewrite Code,Fn in L;destruct (_ && _)%bool in L;[injection L as <- _ <-|discriminate L].
destruct (bswap64_word _ _ _ Call) as (w & ->).
pose proof(bswap64_frame (set_locals ls (dec_clock s)) _ _ Code Call) as Frame.
destruct (return_after_store _ _ _ _ _ _ Run) as (v & Write & End).
lazymatch type of Write with evaluate(_,?st)=_=>set (st0:=st) in * end.
assert (Base:has_word st0 (strlit "p") p) by (unfold st0,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact P).
assert (Val:has_word st0 (strlit "w") w) by apply bind_same.
destruct (stored_word st0 v (Var Local(strlit "p")) (Var Local(strlit "w")) p w Base Val Write) as (_ & _ & Other).
destruct (store_keeps_bindings _ _ _ _ Write) as (_ & G).
destruct (return_writes_in _ _ _ _ base size End) as (Gu & Ou).
assert (Gz:globals z=globals s) by exact (f_equal (@globals 64 F) Frame).
assert (Mz:memory z=memory s) by exact (f_equal (@memory 64 F) Frame).
split;[change (globals u=globals s);change (globals v=globals z) in G;congruence|].
intros a A;change (memory u a=memory s a);rewrite Ou by exact A;rewrite Other by (intro Eq;subst a;lia).
change (memory z a=memory s a);rewrite Mz;reflexivity.
Qed.

Lemma return_binding_exits {F} key sh f es a b v (s t:state 64 F):
evaluate(DecCall key sh f es (Seq (Store a b) (panLang.Return v)),s)<>(None,t).
Proof.
rewrite evaluate_eqn;cbn [evaluate_body];destruct (extra.OPT_MMAP _ _);try discriminate;
destruct (lookup_code _ _ _) as [[pc [ls rt]]|];try discriminate;destruct (clock s=?0);try discriminate.
rewrite fix_clock_evaluate;destruct (evaluate(pc,_)) as [[r|] z];[destruct r|];try discriminate.
destruct (_ && _)%bool;try discriminate;rewrite (evaluate_eqn (Seq _ _));cbn [evaluate_body];rewrite fix_clock_evaluate.
destruct (evaluate(Store a b,_)) as [[r|] z'];try discriminate.
rewrite (evaluate_eqn (panLang.Return _));cbn [evaluate_body];destruct (eval _ _);try discriminate;destruct (_<=?_);discriminate.
Qed.
Lemma st_be64_writes {F} (s t:state 64 F) p ret base size:
code s=guest_table -> has_word s (strlit "p") p -> w2n p+8<=dimword 64 ->
base<=w2n p -> w2n p+8<=base+size ->
evaluate(function_body guestFn_st_be64,s)=(Some(panSem.Return ret),t) -> writes_in s t base size.
Proof.
intros Code P Fit Lo Hi Run.
cbv [function_body guestFn_st_be64 body] in Run;fold aligned_store64 in Run.
rewrite evaluate_eqn in Run;cbn [evaluate_body] in Run;rewrite fix_clock_evaluate,(evaluate_eqn (If _ _ _)) in Run;cbn [evaluate_body] in Run.
lazymatch type of Run with context [eval s ?g]=>destruct (eval s g) as [[[v]| | ]|] in Run end;try discriminate Run.
destruct (negb _) in Run.
- destruct (evaluate(aligned_store64,s)) as [[r|] z] eqn:Aligned in Run.
+ injection Run as -> ->;exact (aligned_store64_writes _ _ _ _ _ _ Code P Lo Hi Aligned).
+ exfalso;exact (return_binding_exits _ _ _ _ _ _ _ _ _ Aligned).
- rewrite (evaluate_eqn panLang.Skip) in Run;cbn [evaluate_body] in Run.
destruct (call_store_range _ _ s t (Var Local(strlit "p")) _ _ _ p base size store32_lookup Code P
(fun u z rv _ Pu B=>st_be32_writes u z p rv base size Pu ltac:(lia) Lo ltac:(lia) B) Run)
as (u & Lu & Cu & W & Tail).
assert (Pu:has_word u (strlit "p") p) by (unfold has_word;rewrite Lu;exact P).
pose proof(local_offset_value u (strlit "p") 4 p Pu) as A.
assert (Off:w2n(p+n2w 4)%w=w2n p+4) by (apply frame_slot_offset;lia).
destruct (call_store_range _ _ _ _ _ _ _ _ (p+n2w 4)%w base size store32_lookup Cu A
(fun v z rv _ Pv B=>st_be32_writes v z _ rv base size Pv ltac:(lia) ltac:(lia) ltac:(lia) B) Tail)
as (v' & _ & _ & V & End).
exact (writes_in_trans _ _ _ _ _ W (writes_in_trans _ _ _ _ _ V (return_writes_in _ _ _ _ _ _ End))).
Qed.
End QhG.

Module QtG.
Import Base Classical.
Import finite_map.
Import panLang.
Import panSem.
Import QN Qq8 QdD QaF QaN QQ.
Import SourceSemantics.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Definition binding_reaches {F} (s cont:state 64 F) key f es :=
exists vs b ls sh val z,extra.OPT_MMAP(eval s) es=Some vs /\
lookup_code(code s) f vs=Some(b,(ls,sh)) /\ evaluate(b,set_locals ls (dec_clock s))=(Some(panSem.Return val),z) /\
cont=set_var key val (set_locals(locals s) z).


Lemma binding_preserves_mapping {F} (s cont:state 64 F) key f es:
mapped s -> binding_reaches s cont key f es -> mapped cont.
Proof.
intros M (vs & b & ls & sh & val & z & Args & Lookup & Call & ->).
exact (mapped_preserved _ (set_locals ls (dec_clock s)) _ _ Call M).
Qed.
End QtG.

Module QhH.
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
Import Qa1 QSE QcE Qgw QQ Qhv QaF QaN QT QU Qtv Qw3 QaB QN QSD QaI Qfz.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qgz QB4 Qxz QbA QaU QdQ.
Import QaBk QNA QfT Qba.
Import QrN QpD Qatn QcF QcV Qad QaD Qat QaC QaM Qac.
Import QSg QlF Qae Qaj Qfv Qkw QY.
Import QaFi QaUq QkN Qai5 QdD Qm4 Qje QgH.
Import QFn Qdt Qhj Qq8 QpI Qi6 QgE Qkb.
Import Qbpi QcS QdA QlJ Qfo.
Import QaZ Qcu Qaq.
Import QpE Qa9 QgX QZ Qc7 Qa8.
Lemma charge_gas_frame {F} (s t:state 64 F) ev ret:
FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->
evaluate(function_body guestFn_charge_gas,s)=(Some(panSem.Return ret),t) ->
globals t=globals s /\ forall a,a<>(ev+n2w 64)%w -> a<>(ev+n2w 184)%w -> memory t a=memory s a.
Proof.
intros Ev E;destruct (returned_decl _ _ _ _ _ _ _ E) as (gl & fin & _ & Run & ->).
lazymatch type of Run with evaluate(_,?st)=_=>set (entry:=st) in * end.
destruct (after_raise_guard _ _ _ _ _ _ _ Run) as (_ & Stores).
destruct (return_after_store _ _ _ _ _ _ Stores) as (x & Put & Tail).
destruct (stored_value _ _ _ _ Put) as (val & Diff);destruct (op_returns_word _ _ _ _ Diff) as (v & ->).
destruct (stored_word _ _ _ _ _ _ (gas_address_eval entry _ ev 64 Ev) Diff Put) as (_ & _ & Other1).
pose proof (proj2(store_keeps_bindings _ _ _ _ Put)) as G1.
destruct (return_after_store _ _ _ _ _ _ Tail) as (y & Put2 & End).
destruct (stored_value _ _ _ _ Put2) as (val & Sum);destruct (op_returns_word _ _ _ _ Sum) as (v2 & ->).
assert (Ex:FLOOKUP(globals x)(strlit "ev")=Some(ValWord ev)) by (rewrite G1;exact Ev).
destruct (stored_word _ _ _ _ _ _ (gas_address_eval x _ ev 184 Ex) Sum Put2) as (_ & _ & Other2).
pose proof (proj2(store_keeps_bindings _ _ _ _ Put2)) as G2.
rewrite evaluate_eqn in End;cbn [evaluate_body eval] in End;destruct (_<=?_) in End;try discriminate End;injection End as _ <-.
split;[change (globals y=globals entry);congruence|intros a D1 D2;change (memory y a=memory entry a);rewrite Other2,Other1 by assumption;reflexivity].
Qed.





Lemma access_cost_alternatives {F} (s t:state 64 F) v:
evaluate(function_body guestFn_access_gas_cost,s)=(Some(panSem.Return v),t) ->
v=ValWord(n2w 100) \/ v=ValWord(n2w 3000).
Proof.
intro E;destruct (returned_bind_state _ _ _ _ _ _ _ _ E) as (vs & b & ls & sh & rv & z & fin & _ & _ & _ & Run & _).
rewrite evaluate_eqn in Run;cbn [evaluate_body] in Run;rewrite fix_clock_evaluate,(evaluate_eqn (If _ _ _)) in Run;cbn [evaluate_body] in Run.
lazymatch type of Run with context[eval ?st ?g]=>destruct (eval st g) as [[[w]| | ]|] in Run end;try discriminate Run;destruct (negb _) in Run.
- rewrite (evaluate_eqn (panLang.Return _)) in Run;cbn [evaluate_body eval] in Run;destruct (_<=?_) in Run;try discriminate Run;injection Run as <- _;auto.
- rewrite (evaluate_eqn panLang.Skip) in Run;cbn [evaluate_body] in Run;rewrite evaluate_eqn in Run;cbn [evaluate_body eval] in Run;destruct (_<=?_) in Run;try discriminate Run;injection Run as <- _;auto.
Qed.





Lemma observed_guest_body {F} f params d sh:
FLOOKUP guest_table f=Some(params,(function_body d,sh)) ->
@preserves_frame F (function_body d) -> @observed_call F _ (fun s=>s) f.
Proof.
intros Fn Pure vs b ls rt L;unfold lookup_code in L;rewrite Fn in L;destruct (_ && _)%bool in L;[injection L as <- _ <-|discriminate L];exact Pure.
Qed.
End QhH.

Module QbCt.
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
Import Qa1 QSE QcE Qgw QQ Qhv QaF QaN QT QU Qtv Qw3 QaB QN QSD QaI Qfz.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qgz QB4 Qxz QbA QaU QdQ.
Import QaBk QNA QfT Qba.
Import QrN QpD Qatn QcF QcV Qad QaD Qat QaC QaM Qac.
Import QSg QlF Qae Qaj Qfv Qkw QY.
Import QaFi QaUq QkN Qai5 QdD Qm4 Qje QgH.
Import QFn Qdt Qhj Qq8 QpI Qi6 QgE Qkb.
Import Qbpi QcS QdA QlJ Qfo.
Import QaZ Qcu Qaq.
Import QpE Qa9 QgX QZ Qc7 Qa8.
Import QhH Qa1k.
Definition has_compare_call:=DecCall (strlit "eq") One (strlit "memeq")
[existing_key_address;Var Local(strlit "key");Var Local(strlit "klen")] (panLang.Return(Var Local(strlit "eq"))).
Definition has_compare_arm:=Dec (strlit "klen") One (table_arg 0) (Dec (strlit "stride") One (table_arg 8)
(Dec (strlit "keys") One (table_arg 32) has_compare_call)).
Definition has_tail:=Seq (If no_leaf (panLang.Return(Const(n2w 0))) panLang.Skip) has_compare_arm.
Lemma has_shape:function_body guestFn_htab_has=DecCall(strlit "leaf") One (strlit "htab_find_leaf")
[Var Local(strlit "t");Var Local(strlit "key")] has_tail.
Proof. reflexivity. Qed.
Lemma has_compare_work {F} (s t:state 64 F) tab size ret k price:
mapped s -> has_word s (strlit "t") tab -> leaf_table_slot s tab 0 (n2w size) -> size+32<dimword 64 ->
compare_length_price size=Some price ->
evaluate(has_compare_arm,s)=(Some(panSem.Return ret),t) ->
source_work statement_steps has_compare_arm s=Some k -> k<=25+price.
Proof.
intros M T (D & Len) Fit P E W.
destruct (returned_decl_grade _ _ _ _ _ _ _ _ E W) as (v & a & j & Read & Run & J & ->).
rewrite (header_read_at _ _ _ _ T D Len) in Read;injection Read as <-.
destruct (returned_decl_grade _ _ _ _ _ _ _ _ Run J) as (stride & b & h & _ & Body & H & ->).
destruct (returned_decl_grade _ _ _ _ _ _ _ _ Body H) as (keys & c & g & _ & End & G & ->).
lazymatch type of End with evaluate(_,?st)=_=>set (pre:=st) in * end.
assert (Size:eval pre (Var Local(strlit "klen"))=Some(ValWord(n2w size))) by (unfold pre;cbn [eval set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
destruct (returned_bind_grade _ _ _ _ _ _ _ _ _ End G) as (vs & fn & ls & sh & rv & z & fin & n & m & Args & L & Call & Cost & Last & LastCost & ->).
cbn [extra.OPT_MMAP] in Args;rewrite Size in Args;destruct (eval pre existing_key_address),(eval pre (Var Local(strlit "key")));try discriminate Args;injection Args as <-.
assert (Fn:FLOOKUP guest_table (strlit "memeq")=Some([(strlit "a",One);(strlit "b",One);(strlit "n",One)],(function_body guestFn_memeq,One))) by (vm_compute;reflexivity).
unfold lookup_code in L;change (code pre) with (code s) in L;rewrite (proj1 M),Fn in L;destruct (_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Call with evaluate(_,?st)=_=>pose proof(compare_length_bound st size price n P eq_refl Fit Cost) end.
rewrite source_work_unfold in LastCost;injection LastCost as <-;change (5+(5+(5+(8+(n+2))))<=25+price);lia.
Qed.
Lemma has_tail_work {F} (s t:state 64 F) tab size ret k price:
mapped s -> has_word s (strlit "t") tab -> leaf_table_slot s tab 0 (n2w size) -> size+32<dimword 64 ->
compare_length_price size=Some price -> evaluate(has_tail,s)=(Some(panSem.Return ret),t) ->
source_work statement_steps has_tail s=Some k -> k<=31+price.
Proof.
intros M T L Fit P E W;unfold has_tail in E,W;rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite fix_clock_evaluate,(evaluate_eqn (If _ _ _)) in E;cbn [evaluate_body] in E.
rewrite source_work_unfold in W;cbn [work_layer] in W;rewrite (evaluate_eqn (If _ _ _)) in W;cbn [evaluate_body] in W.
destruct (eval s no_leaf) as [[[w]| | ]|] in E,W;try discriminate E;destruct (negb _) in E,W.
- rewrite (evaluate_eqn (panLang.Return _)) in W;cbn [evaluate_body eval] in W;destruct (_<=?_) in W;injection W as <-;change (7<=31+price);lia.
- rewrite (evaluate_eqn panLang.Skip) in E,W;cbn [evaluate_body] in E,W;rewrite <-source_work_unfold in W.
destruct (source_work_total statement_steps has_compare_arm s) as (j & J);rewrite J in W;injection W as <-.
pose proof(has_compare_work s t tab size ret j price M T L Fit P E J);change (1+(5+j)<=31+price);lia.
Qed.
Definition membership_price size root:=option_map (fun p=>3+lookup_table_price root (size*8)+(31+p)) (compare_length_price size).
End QbCt.

Module QE2.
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
Import Qa1 QSE QcE Qgw QQ Qhv QaF QaN QT QU Qtv Qw3 QaB QN QSD QaI Qfz.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qgz QB4 Qxz QbA QaU QdQ.
Import QaBk QNA QfT Qba.
Import QrN QpD Qatn QcF QcV Qad QaD Qat QaC QaM Qac.
Import QSg QlF Qae Qaj Qfv Qkw QY.
Import QaFi QaUq QkN Qai5 QdD Qm4 Qje QgH.
Import QFn Qdt Qhj Qq8 QpI Qi6 QgE Qkb.
Import Qbpi QcS QdA QlJ Qfo.
Import QaZ Qcu Qaq.
Import QpE Qa9 QgX Qa8.
Import QhH Qa1k.
Import QbCt QZ Qc7.














Import GasLimit.
 
Inductive access_debits (rate:N):N -> N -> N -> N -> Prop :=
| access_end available:access_debits rate available available 0 0
| access_paid available before after remaining work rest cold cost:
before<=available -> (cost=100 \/ cost=3000) -> after+cost=before ->
work<=rate*cost -> access_debits rate after remaining rest cold ->
access_debits rate available remaining (work+rest) ((if cost=?3000 then 1 else 0)+cold)
| access_burn available remaining:remaining<=available -> access_debits rate available remaining 0 0
| access_split a b x y m n p q:
access_debits rate a x m p -> access_debits rate b y n q ->
access_debits rate (a+b) (x+y) (m+n) (p+q).
End QE2.

Module QeK.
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
Import Qa1 QSE QcE Qgw QQ Qhv QaF QaN QT QU Qtv Qw3 QaB QN QSD QaI Qfz.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qgz QB4 Qxz QbA QaU QdQ.
Import QaBk QNA QfT Qba.
Import QrN QpD Qatn QcF QcV Qad QaD Qat QaC QaM Qac.
Import QSg QlF Qae Qaj Qfv Qkw QY.
Import QaFi QaUq QkN Qai5 QdD Qm4 Qje QgH.
Import QFn Qdt Qhj Qq8 QpI Qi6 QgE Qkb.
Import Qbpi QcS QdA QlJ Qfo.
Import QaZ Qcu Qaq.
Import QpE Qa9 QgX Qa8.
Import QhH Qa1k.
Import QbCt QZ Qc7.
Import QE2 Qkv.
Import Parameters SourceSemantics.
Lemma stack_pop_frame {F} (s t:state 64 F) ev sp ret:
FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->
eval s (gas_load(strlit "ev")16)=Some(ValWord sp) ->
evaluate(function_body guestFn_stack_pop,s)=(Some(panSem.Return ret),t) ->
globals t=globals s /\ gas_cell t ev 16=panSem.Word(sp-n2w 1)%w /\
forall x,x<>(ev+n2w 16)%w -> memory t x=memory s x.
Proof.
intros Ev Stack E.
destruct (returned_decl _ _ _ _ _ _ _ E) as (v & fin & Read & Body & ->).
change (eval s (gas_load(strlit "ev")16)=Some v) in Read;rewrite Stack in Read;injection Read as <-.
set (entry:=set_var(strlit "sp")(ValWord sp) s) in *.
destruct (after_raise_guard _ _ _ _ _ _ _ Body) as (_ & Run).
rewrite evaluate_eqn in Run;cbn [evaluate_body] in Run;rewrite fix_clock_evaluate in Run.
assert (Sp:has_word entry (strlit "sp") sp) by apply bind_same.
assert (Sub:eval entry (Op Sub [Var Local(strlit "sp");Const(n2w 1)])=Some(ValWord(sp-n2w 1)%w))
by (cbn [eval extra.OPT_MMAP];rewrite Sp;reflexivity).
rewrite (evaluate_eqn (Assign _ _ _)) in Run;cbn [evaluate_body] in Run;rewrite Sub in Run.
destruct (is_valid_value _ _ _ _) in Run;[|discriminate Run].
destruct (return_after_store _ _ _ _ _ _ Run) as (u & Write & End).
pose proof(store_keeps_bindings _ _ _ _ Write) as (_ & Gl).
lazymatch type of Write with evaluate(_,?st)=_=>set (mid:=st) in * end.
assert (Nsp:eval mid (Var Local(strlit "sp"))=Some(ValWord(sp-n2w 1)%w)) by apply bind_same.
destruct (stored_word _ _ _ _ _ _ (gas_address_eval mid _ ev 16 Ev) Nsp Write) as (_ & Slot & Other).
rewrite evaluate_eqn in End;cbn [evaluate_body] in End.
destruct (eval u _) as [r|];try discriminate End;destruct (_<=?_);try discriminate End;injection End as <- <-.
split;[exact Gl|split;[exact Slot|exact Other]].
Qed.

Import QtG.
End QeK.

Module QQl.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QtG QE2 Qgz QQ QdD QT QaF QaN Qaj QY QaD.
Open Scope N_scope.
Local Opaque evaluate.
Definition balance_tail:=site [nested;nested;nested;right_seq;right_seq] (function_body guestFn_op_balance).
End QQl.

Module QbPD.
Import Base.
Import words.
Import lemmas.
Import finite_map.
Import list.
Import option.
Import mlstring.
Import asm.

Import panLang.
Import panSem.
Import Qje.
Open Scope N_scope.

Import QU.

Import QdQ.
Import Ast.
Import string.

Import panProps.
Import QT QN Qxz Qmo.

Import Qa1.
Import Qsx.


Import Qk2 QmS Qg3.
Local Opaque guest_table guestAst.



Import Qa3G QQ Qalv QaZ.
Import QaUo QG.
Import SourceSemantics.
Import HostMemory.
Import Qafl.
Import ffi.
Import semanticsProps.
Local Opaque guest_table guestAst main_body startup_tree.

Import Qhv.
Import QaF QbA QtF.

Import Qa43 Qak.

Import QVP Qgz.

Import QNA QDM.
Definition pair_load_result {F} cursor parent old (s:state 64 F) r t :=
clock t=clock s /\ (repeats_loop r=true -> exists addr,memaddrs s addr /\
t=assign_pair cursor parent (ValWord old) (panSem.Val(memory s addr)) s).
Lemma remember_loaded_choice {F} cursor parent g l h (s : state 64 F) r t old : has_word s cursor old ->
evaluate (Seq (Assign Local parent (Var Local cursor)) (If g (Assign Local cursor (panLang.Load One l)) (Assign Local cursor (panLang.Load One h))),s)=(r,t) ->
pair_load_result cursor parent old s r t.
Proof.
intro W. rewrite evaluate_eqn; cbn [evaluate_body]; rewrite fix_clock_evaluate.
rewrite (evaluate_eqn (Assign _ _ _)); cbn [evaluate_body eval]; rewrite W.
destruct (is_valid_value _ _ _ _); [|intro E; injection E as <- <-; split; [reflexivity|discriminate]].
intro E. exact (loaded_choice _ _ _ _ _ _ _ E).
Qed.

Lemma insert_loaded_effect {F} (s : state 64 F) r t old : has_word s (strlit "n") old ->
evaluate (insert_body,s)=(r,t) -> pair_load_result (strlit "n") (strlit "p") old s r t.
Proof.
intro W. let literal := eval cbv [insert_body insert_loop insert_path site function_body guestFn_htab_set panLang.body] in insert_body in change insert_body with literal.
rewrite evaluate_eqn; cbn [evaluate_body].
match goal with |- context [match eval s ?e with _ => _ end] => destruct (eval s e) as [v|] end;
[|intros E; injection E as <- <-; split; [reflexivity|discriminate]].
destruct (bool_decide _); [|intros E; injection E as <- <-; split; [reflexivity|discriminate]].
match goal with |- context [evaluate (Seq ?first ?second,?st)] =>
set (inner := st); destruct (evaluate (Seq first second,inner)) as [o u] eqn:S end.
intros E; injection E as <- <-. rewrite evaluate_eqn in S; cbn [evaluate_body] in S; rewrite fix_clock_evaluate in S.
match type of S with context [evaluate (If ?g panLang.Break panLang.Skip,inner)] =>
rewrite (evaluate_eqn (If g panLang.Break panLang.Skip)) in S; cbn [evaluate_body] in S;
destruct (eval inner g) as [[[w]|xs|nm xs]|] end;
try solve [injection S as <- <-; split; [reflexivity|discriminate]].
destruct (negb _).
- rewrite evaluate_eqn in S; cbn [evaluate_body] in S; injection S as <- <-; split; [reflexivity|discriminate].
- rewrite (evaluate_eqn panLang.Skip) in S; cbn [evaluate_body] in S.
assert (I : has_word inner (strlit "n") old).
{ unfold has_word,inner; cbn [set_locals locals]; rewrite FLOOKUP_UPDATE; exact W. }
apply (remember_loaded_choice _ _ _ _ _ _ _ _ old I) in S. destruct S as [C U]; split; [exact C|].
intro repeat; destruct (U repeat) as (addr & D & ->). exists addr;split;[exact D|apply restore_after_two;discriminate].
Qed.

Lemma insert_loaded_advance {F} (s:state 64 F) r t : evaluate(insert_loop,s)=(r,t) ->
clock s<=1+clock t \/ exists old addr,has_word s (strlit "n") old /\ memaddrs s addr /\ 0<clock s /\
evaluate(insert_loop,assign_pair (strlit "n") (strlit "p") (ValWord old) (panSem.Val(memory s addr)) (dec_clock s))=(r,t).
Proof.
rewrite insert_shape;intro Run.
destruct (FLOOKUP (locals s) (strlit "n")) as [[[old]|fs|nm fs]|] eqn:W.
2-4: rewrite bad_cursor in Run;[injection Run as <- <-;left;lia|intros w H;unfold ValWord in H;congruence].
rewrite evaluate_eqn in Run;cbn [evaluate_body] in Run.
destruct (eval s (cursor_guard (strlit "n"))) as [[[v]|fs|nm fs]|] eqn:G;try (injection Run as <- <-;left;lia).
destruct (negb _) in Run;[|injection Run as <- <-;left;lia].
destruct (clock s=?0) eqn:C in Run;[apply N.eqb_eq in C;left;lia|apply N.eqb_neq in C].
rewrite fix_clock_evaluate in Run;destruct (evaluate(insert_body,dec_clock s)) as [o u] eqn:B in Run.
destruct (insert_loaded_effect (dec_clock s) o u old W B) as (Cl & Next);cbn [clock dec_clock set_clock] in Cl.
destruct (repeats_loop o) eqn:A.
- destruct (Next eq_refl) as (addr & Dom & ->);right;exists old,addr;split;[exact W|split;[exact Dom|split;[lia|]]].
destruct o as [exit|];[destruct exit|];try discriminate A;exact Run.
- destruct o as [exit|];[destruct exit|];try discriminate A;injection Run as <- <-;left;lia.
Qed.
Definition origin_count:=1+mapped_cells.
Definition origin_value {F} (s:state 64 F) i :=
if i=?0 then match FLOOKUP (locals s) (strlit "n") with Some v=>v|None=>ValWord(n2w 0) end
else panSem.Val(memory s (mapped_cell (i-1))).
Definition insert_frame {F} (s:state 64 F) i:=if i=?0 then s else
assign_pair (strlit "n") (strlit "p") (origin_value s (i/origin_count)) (origin_value s (i mod origin_count)) s.
Lemma insert_frame_current {F} (s:state 64 F) i old :
has_word (insert_frame s i) (strlit "n") old -> origin_value s (i mod origin_count)=ValWord old.
Proof.
unfold insert_frame;destruct (N.eqb_spec i 0) as [->|NZ].
- intro W;change (match FLOOKUP (locals s) (strlit "n") with Some v=>v|None=>ValWord(n2w 0) end=ValWord old);rewrite W;reflexivity.
- unfold assign_pair,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;intros [= Eq];exact Eq.
Qed.
Definition origin_pair p n:=n+p*origin_count.
Lemma insert_frame_pair {F} (s:state 64 F) p j : j<mapped_cells ->
insert_frame s (origin_pair p (1+j))=
assign_pair (strlit "n") (strlit "p") (origin_value s p) (panSem.Val(memory s (mapped_cell j))) s.
Proof.
intro Small;unfold insert_frame,origin_pair;assert (NZ:origin_count<>0) by discriminate.
replace (1+j+p*origin_count=?0) with false by (symmetry;apply N.eqb_neq;lia).
rewrite N.div_add,N.Div0.mod_add by exact NZ;rewrite N.div_small,N.mod_small by (unfold origin_count;lia).
rewrite N.add_0_l;unfold origin_value at 2;replace (1+j=?0) with false by (symmetry;apply N.eqb_neq;lia).
replace (1+j-1) with j by lia;reflexivity.
Qed.
Definition insert_cell_ticks:=1+origin_count*origin_count.
Theorem insert_cell_loop {F}:@terminating_budget F insert_loop insert_cell_ticks.
Proof.
intros s r t M Run Good.
assert (adv:forall i k o u,i<origin_count*origin_count -> evaluate(insert_loop,set_clock k (insert_frame s i))=(o,u) ->
o<>Some TimeOut -> k<=1+clock u \/ exists j,j<origin_count*origin_count /\ 0<k /\ evaluate(insert_loop,set_clock (k-1) (insert_frame s j))=(o,u)).
{ intros i k o u _ E _;destruct (insert_loaded_advance _ _ _ E) as [Stop|(old & addr & Old & Dom & Pos & Next)];[left;exact Stop|].
pose proof (insert_frame_current s i old Old) as Decode.
assert (D:ordinaryDomain addr).
{ change (memaddrs (insert_frame s i) addr) in Dom;unfold insert_frame in Dom;destruct (i=?0);change (memaddrs s addr) in Dom;rewrite (proj2 M) in Dom;exact Dom. }
destruct (mapped_index _ D) as (j & Fit & ->).
right;exists (origin_pair (i mod origin_count) (1+j));split.
- pose proof (N.mod_lt i origin_count ltac:(discriminate)).
assert (1+j<origin_count) by (unfold origin_count;lia);unfold origin_pair;nia.
- split;[exact Pos|];rewrite insert_frame_pair by exact Fit;rewrite Decode.
unfold insert_frame in Next;destruct (i=?0);[exact Next|].
rewrite pair_shadow in Next;exact Next. }
eapply (indexed_walk_cost insert_loop (insert_frame s) (origin_count*origin_count) adv (clock s) 0);
[unfold origin_count,mapped_cells;lia| |exact Good].
change (evaluate(insert_loop,set_clock (clock s) s)=(r,t));replace (set_clock (clock s) s) with s by (destruct s;reflexivity);exact Run.
Qed.

Import Qgw QdD QcE QaN Qfv.
Definition insert_cell_extra (_:exp 64) (_:prog 64):=Some (46*insert_cell_ticks).
Lemma insert_cell_checked {F}:@loop_obligations insert_cell_extra F (function_body guestFn_htab_set).
Proof.
cbn [function_body guestFn_htab_set body loop_obligations];repeat split;intros extra H;injection H as <-.
change (@fine_budget F statement_steps insert_loop (4+46*insert_cell_ticks)).
intros s r t k M E good W.
destruct (loop_work_bound statement_steps (cursor_guard (strlit "n")) insert_body 42 (proj2 insert_prices) s) as (j & Loop & Bound).
pose proof (source_work_loop _ _ _ _ _ Loop) as Work.
change (source_work statement_steps insert_loop s=Some j) in Work;rewrite W in Work;injection Work as <-.
rewrite <- insert_shape in Bound;rewrite (proj1 insert_prices),E in Bound;cbn [snd] in Bound;pose proof (insert_cell_loop s r t M E good);lia.
Qed.
End QbPD.

Module QPV.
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
Import QT QN QDN QQ QcE QaF Qg3 QgH QdD QLI Qtv Qfz QaN.
Open Scope N_scope.
Definition literal_scan_site (p:prog 64):option N:=
let price b r (w:word 64):= if w2n w+32 <? dimword 64 then Some(statement_steps p+scan_steps b r (w2n w)) else None in
match p with
|panLang.Call (Some(None,None)) f [dst;len]=>match len with panLang.Const n=>if bool_decide(f=strlit "memzero") then price 36 65 n else None|_=>None end
|panLang.Call (Some(None,None)) f [dst;src;len]=>match len with panLang.Const n=>if bool_decide(f=strlit "memcpy") then price 38 96 n else None|_=>None end
|_=>None end.
Lemma literal_scan_site_sound {F} p n:literal_scan_site p=Some n -> @fine_budget F statement_steps p n.
Proof.
destruct p;try discriminate;destruct o as [[dst handler]|];try discriminate;destruct dst;try discriminate;destruct handler;try discriminate.
destruct l as [|a [|b [|c [|d rest]]]];try discriminate.
- destruct b;try discriminate;cbn [literal_scan_site];destruct (bool_decide (m=strlit "memzero")) eqn:Name;try discriminate;apply bool_decide_spec in Name;subst m.
destruct (N.ltb_spec (w2n w+32) (dimword 64));try discriminate;intros [= <-] s r t k M;apply (clear_call_steps s a (panLang.Const w) (w2n w) M);[cbn [eval];rewrite n2w_w2n;reflexivity|assumption].
- destruct c;try discriminate;cbn [literal_scan_site];destruct (bool_decide (m=strlit "memcpy")) eqn:Name;try discriminate;apply bool_decide_spec in Name;subst m.
destruct (N.ltb_spec (w2n w+32) (dimword 64));try discriminate;intros [= <-] s r t k M;apply (copy_call_steps s a b (panLang.Const w) (w2n w) M);[cbn [eval];rewrite n2w_w2n;reflexivity|assumption].
Qed.
Fixpoint scan_site_quote (callee:mlstring->option N) (p:prog 64) : option N:=
match p with
|Seq a b=>prefix_grade 1 (sum_grades (scan_site_quote callee a) (scan_site_quote callee b))
|If g a b=>prefix_grade (statement_steps p) (both_cost N.max (scan_site_quote callee a) (scan_site_quote callee b))
|Dec _ _ e q=>prefix_grade (1+operand_steps e) (scan_site_quote callee q)
|DecCall _ _ f _ q=>prefix_grade (statement_steps p) (sum_grades (callee f) (scan_site_quote callee q))
|_=>match literal_scan_site p with Some n=>Some n|None=>normal_quote callee p end end.
Theorem scan_site_quote_sound {F} callee : @normal_env F callee -> forall p n,scan_site_quote callee p=Some n ->
@fine_budget F statement_steps p n.
Proof.
intros Env;fix IH 1;intros p n Q;destruct p;cbn [scan_site_quote] in Q.
all:try solve [first [eapply (normal_quote_sound _ Env);exact Q|
lazymatch type of Q with context [match literal_scan_site ?p with _=>_ end] =>
destruct (literal_scan_site p) eqn:Lit;[injection Q as <-;apply literal_scan_site_sound,Lit|eapply (normal_quote_sound _ Env);exact Q] end]].
- destruct (scan_site_quote callee p) as [b|] eqn:B;try discriminate Q;injection Q as <-.
intros st r t k M E Nt W;refine (fine_decl_at _ _ _ _ _ _ _ _ _ _ E Nt W).
intros v _ u o h;exact (IH _ _ B (set_var m v st) o u h M).
- destruct (scan_site_quote callee p1) as [a|] eqn:A,(scan_site_quote callee p2) as [b|] eqn:B;try discriminate Q;injection Q as <-.
intros st r t k M;apply (sequence_work_at _ _ a b st M (fun r u k=>IH _ _ A st r u k M) (IH _ _ B)).
- destruct (scan_site_quote callee p1) as [a|] eqn:A,(scan_site_quote callee p2) as [b|] eqn:B;try discriminate Q;injection Q as <-.
intros st r t k M E Nt W;rewrite source_work_unfold in W;cbn [work_layer] in W.
rewrite evaluate_eqn in E;cbn [evaluate_body] in E;destruct (eval st e) as [[[w]| | ]|];try solve [injection W as <-;lia].
destruct (negb _);rewrite <-source_work_unfold in W;
lazymatch type of E with evaluate(?q,st)=_=>destruct (source_work_total statement_steps q st) as [h H];rewrite H in W end;
first [pose proof (IH _ _ A st r t h M E Nt H)|pose proof (IH _ _ B st r t h M E Nt H)];injection W as <-;lia.
- destruct (callee m0) as [a|] eqn:A,(scan_site_quote callee p) as [b|] eqn:B;try discriminate Q;injection Q as <-.
intros st r t k M;apply (declaration_call_work_at _ _ _ _ _ a b st (fun _=>True) M).
+ intros ps body ret ls L;split;[intros o u h;exact (Env _ _ _ _ _ L A (set_locals ls (dec_clock st)) o u h M)|auto].
+ intros u ls Mu _ o z h;exact (IH _ _ B (set_locals ls u) o z h Mu).
Qed.
End QPV.

Module Qcum.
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
Import QT QN QU Qk2 Qnj QQ QBN Qy9 QaZ Qa1 QmS Qmo Qgz.
Import asm.
Import panLang.
Open Scope N_scope.

Import QEA Qlj Qhv QtF QqU Qrv Qu3 QbW.

Import QvI QcE QrC QrV Qgw QaF QaN QdD.
Import QaU Qat Qfn Qaj QaC.
Import QaI Qa8.
Import Qdf Qau.
Local Opaque evaluate.
Import Qag Qlk QaGh QU2 Qdk QhS.
Import QbhV Q1r.
Import QJV QLI Qtv.
Import QrC.


Definition frame_wrapper_names := List.map strlit ["generic_call";"generic_create";"op_call";"op_callcode";"op_delegatecall";"op_staticcall";"op_create";"op_create2"].


Local Opaque hash_precompile_table normal_lookup.




 
End Qcum.

Module QUT.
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

Import Qay Qfz QdD.
Import Q0o.
Import Ast.
Import QLI QbW QrV Qgw.
Definition lookup_effects := fold_left add_arena_routine
(List.map strlit ["memeq";"htab_find_leaf";"htab_get";"nodedb_lookup";"mpt_fail"]) (fun _=>false).
Lemma lookup_effects_sound {F} : @arena_env F lookup_effects.
Proof. apply fold_arena_env;intros f H;discriminate H. Qed.
Definition ordered_price {F} p n := forall s:state 64 F,mapped s -> guest_arenas s -> work_at s p n.
Definition ordered_callee {F} name n := forall args p sh,
FLOOKUP guest_table name=Some(args,(p,sh)) -> @ordered_price F p n.
Lemma budget_ordered {F} p n : @fine_budget F statement_steps p n -> @ordered_price F p n.
Proof. intros paid s M A r t k;exact (paid s r t k M). Qed.
Lemma ordered_seq {F} p q a b : @ordered_price F p a -> @arena_effect F p ->
@ordered_price F q b -> @ordered_price F (Seq p q) (1+(a+b)).
Proof.
intros left keep right s M A r t k E good W.
rewrite source_work_unfold in W;cbn [work_layer] in W.
rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite fix_clock_evaluate in E.
destruct (evaluate(p,s)) as [[z|] u] eqn:L;rewrite <-?source_work_unfold in W;
destruct (source_work_total statement_steps p s) as [j J];rewrite J in W.
- injection E as <- <-;pose proof (left s M A _ _ _ L good J);injection W as <-;change (1+j<=1+(a+b));lia.
- destruct (source_work_total statement_steps q u) as [h H];rewrite H in W.
pose proof (left s M A _ _ _ L ltac:(discriminate) J).
pose proof (right u (mapped_preserved _ _ _ _ L M) (keep s u None M A L I) _ _ _ E good H).
injection W as <-;change (1+(j+h)<=1+(a+b));lia.
Qed.
Lemma ordered_decl {F} f key sh args q a b : @ordered_callee F f a ->
(forall params body ret,FLOOKUP guest_table f=Some(params,(body,ret)) -> @arena_effect F body) ->
@ordered_price F q b -> @ordered_price F (DecCall key sh f args q) (statement_steps (DecCall key sh f args q)+(a+b)).
Proof.
intros paid keep tail s M A;apply (declaration_call_work_at _ _ _ _ _ a b s (@guest_arenas F));[exact M| |].
- intros ps p ret ls L;split;[exact (paid _ _ _ L (set_locals ls (dec_clock s)) M A)|].
intros v u R;exact (keep _ _ _ L (set_locals ls (dec_clock s)) u _ M A R I).
- intros u ls Mu Au;exact (tail (set_locals ls u) Mu Au).
Qed.
Lemma ordered_decl_final {F} f key sh args q a b : @ordered_callee F f a ->
@fine_budget F statement_steps q b -> @ordered_price F (DecCall key sh f args q) (statement_steps (DecCall key sh f args q)+(a+b)).
Proof.
intros paid tail s M A;apply (declaration_call_work_at _ _ _ _ _ a b s (fun _=>True));[exact M| |].
- intros ps p ret ls L;split;[exact (paid _ _ _ L (set_locals ls (dec_clock s)) M A)|auto].
- intros u ls Mu _ r t k;exact (tail (set_locals ls u) r t k Mu).
Qed.

Lemma node_callable {F} : @ordered_callee F (strlit "_decode_witness_node") node_work.
Proof.
intros ps p sh L.
assert (D:FLOOKUP guest_table (strlit "_decode_witness_node")=Some ([(strlit "db",One);(strlit "p",One);(strlit "n",One)],(function_body guestFn__decode_witness_node,One))) by (vm_compute;reflexivity).
rewrite D in L;injection L as _ <- _;intros s M A;exact (ordered_node_work s M A).
Qed.

Local Opaque guest_table.
Definition call_keeps allow f := match FLOOKUP guest_table f return bool with
| Some(_,(p,_))=>arena_check allow p | None=>false end.
Lemma call_keeps_sound {F} allow : @arena_env F allow -> forall f,call_keeps allow f=true ->
forall ps p sh,FLOOKUP guest_table f=Some(ps,(p,sh)) -> @arena_effect F p.
Proof. intros env f K ps p sh L;unfold call_keeps in K;rewrite L in K;exact (arena_check_sound _ env p K). Qed.

Inductive order_plan := Plain | Sequence (l r:order_plan) | Bind (tail:order_plan) | LastBind.
Section Checker.
Variable ordinary conditional : mlstring->option N.
Variable allow : mlstring->bool.
Fixpoint ordered_quote (plan:order_plan) (p:prog 64) : option N :=
match plan,p with
| Plain,_=>normal_quote ordinary p
| Sequence l r,Seq x y=>if arena_check allow x then prefix_grade 1 (sum_grades (ordered_quote l x) (ordered_quote r y)) else None
| Bind rest,DecCall _ _ f _ q=>if call_keeps allow f then prefix_grade (statement_steps p) (sum_grades (conditional f) (ordered_quote rest q)) else None
| LastBind,DecCall _ _ f _ q=>prefix_grade (statement_steps p) (sum_grades (conditional f) (normal_quote ordinary q))
| _,_=>None end.
Local Opaque call_keeps arena_check normal_quote.
Lemma ordered_quote_sound {F} :
@normal_env F ordinary -> (forall f n,conditional f=Some n -> @ordered_callee F f n) ->
@arena_env F allow -> forall plan p n,ordered_quote plan p=Some n -> @ordered_price F p n.
Proof.
intros env calls effects plan;induction plan as [|l IHl r IHr|tail IH|];intros p n Q.
- exact (budget_ordered _ _ (normal_quote_sound _ env p n Q)).
- destruct p;cbn [ordered_quote] in Q;try lazymatch type of Q with None=Some _=>discriminate Q end.
destruct (arena_check allow p1) eqn:K;[|discriminate Q].
destruct (ordered_quote l p1) eqn:L,(ordered_quote r p2) eqn:R;try discriminate Q.
injection Q as <-;apply ordered_seq;[apply IHl,L|exact (arena_check_sound _ effects _ K)|apply IHr,R].
- destruct p;cbn [ordered_quote] in Q;try lazymatch type of Q with None=Some _=>discriminate Q end.
destruct (call_keeps allow m0) eqn:K;[|discriminate Q].
destruct (conditional m0) eqn:C,(ordered_quote tail p) eqn:T;try discriminate Q.
injection Q as <-;apply ordered_decl;[apply calls,C|exact (call_keeps_sound _ effects _ K)|apply IH,T].
- destruct p;cbn [ordered_quote] in Q;try lazymatch type of Q with None=Some _=>discriminate Q end.
destruct (conditional m0) eqn:C,(normal_quote ordinary p) eqn:T;try discriminate Q.
injection Q as <-;apply ordered_decl_final;[apply calls,C|exact (normal_quote_sound _ env _ _ T)].
Qed.
End Checker.
Local Opaque node_work.
Definition with_node ordinary f := if decide (f=strlit "_decode_witness_node") then Some node_work else ordinary f.
Lemma with_node_sound {F} ordinary : @normal_env F ordinary -> forall f n,with_node ordinary f=Some n -> @ordered_callee F f n.
Proof.
intros env f n;unfold with_node;destruct (decide _) as [->|diff].
- intros eq.
pose proof (f_equal (fun x:option N=>match x with Some v=>v|None=>0 end) eq) as same.
change (node_work=n) in same.
subst n.
exact (@node_callable F).
- intros cost ps p sh L;apply budget_ordered;exact (env _ _ _ _ _ L cost).
Qed.
Definition public_decoder_quote :=
let ordinary:=normal_lookup (affine_prices 2) in
ordered_quote ordinary (with_node ordinary) lookup_effects
(Bind (Sequence Plain (Bind (Sequence Plain LastBind)))) (function_body guestFn_decode_witness_to_mpt).
Definition public_decoder_work := match public_decoder_quote with Some n=>n|None=>0 end.
Example public_decoder_priced : public_decoder_quote=Some public_decoder_work.
Proof. vm_compute;reflexivity. Qed.
Local Opaque affine_prices public_decoder_work.
Theorem ordered_public_decoder {F} : @ordered_price F (function_body guestFn_decode_witness_to_mpt) public_decoder_work.
Proof.
exact (ordered_quote_sound _ _ _ (affine_prices_sound 2) (with_node_sound _ (affine_prices_sound 2)) lookup_effects_sound
(Bind (Sequence Plain (Bind (Sequence Plain LastBind)))) _ _ public_decoder_priced).
Qed.
End QUT.

Module Qa3I.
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

Import Qay Qfz QdD.
Import Q0o.
Import Ast.
Import QLI QbW QrV Qgw.
Import QUT Qajj Qtv.
Local Opaque guest_table.
Lemma before_ordered_declarations {F} p n :
@ordered_price F (drop_declarations p) n -> @ordered_price F p (declaration_work p n).
Proof.
revert p;fix IH 1;intros p paid s M A;destruct p;try exact (paid s M A).
cbn [declaration_work];intros r t k E ok W.
eapply fine_decl_at;[|exact E|exact ok|exact W].
intros v V u o h;match goal with |- evaluate(_,?entry)=_ -> _ => exact (IH p paid entry M A o u h) end.
Qed.
Definition put_ordered (ordinary:mlstring->option N) f n name := if decide (name=f) then Some n else ordinary name.
Lemma put_ordered_sound {F} ordinary f n : @normal_env F ordinary -> @ordered_callee F f n ->
forall name k,put_ordered ordinary f n name=Some k -> @ordered_callee F name k.
Proof.
intros env paid name k;unfold put_ordered;destruct (decide _) as [->|diff].
- intros eq;injection eq as <-;exact paid.
- intros cost ps p sh L;apply budget_ordered;exact (env _ _ _ _ _ L cost).
Qed.


Definition storage_body := function_body guestFn_ws_storage_trie.
Definition storage_quote :=
let ordinary:=normal_lookup (affine_prices 2) in
ordered_quote ordinary (put_ordered ordinary (strlit "decode_witness_to_mpt") public_decoder_work) lookup_effects
(Bind (Sequence Plain LastBind)) (drop_declarations storage_body).
Definition storage_inner_work := match storage_quote with Some n=>n|None=>0 end.


Definition storage_trie_work := declaration_work storage_body storage_inner_work.
Local Opaque affine_prices public_decoder_work storage_inner_work.
End Qa3I.

Module Qc2.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Ast.
Import QN QT QU Qay.
Open Scope N_scope.

Definition valid_heap_mark (w:word 64) :=
sourceBase <= w2n w /\ w2n w <= scratchStart /\ aligned 3 w.

Lemma heap_mark_entry : FLOOKUP guest_table (strlit "heap_mark") =
Some ([],(function_body guestFn_heap_mark,One)).
Proof. vm_compute; reflexivity. Qed.
Lemma heap_release_entry : FLOOKUP guest_table (strlit "heap_release") =
Some ([(strlit "m",One)],(function_body guestFn_heap_release,One)).
Proof. vm_compute; reflexivity. Qed.
Local Opaque guest_table evaluate.

Lemma mark_arenas {F} pc ls sh (s t:state 64 F) value :
lookup_code guest_table (strlit "heap_mark") []=Some(pc,(ls,sh)) ->
guest_arenas s -> evaluate(pc,set_locals ls s)=(Some(panSem.Return value),t) ->
guest_arenas t /\ exists w,value=ValWord w /\ valid_heap_mark w.
Proof.
intros L (hp & fp & sp & P & O) E;unfold lookup_code in L;rewrite heap_mark_entry in L;
destruct (_ && _)%bool;[injection L as <- <- <-|discriminate].
unfold function_body in E;cbn [guestFn_heap_mark body] in E;rewrite evaluate_eqn in E;
cbn [evaluate_body eval lookup_kvar set_locals globals] in E;rewrite (proj1 P) in E;
destruct (_<=?_);[injection E as <- <-|discriminate].
split;[exists hp,fp,sp;auto|exists hp;split;[reflexivity|]].
unfold valid_heap_mark,ordered_arenas in *;tauto.
Qed.

Lemma release_arenas {F} pc ls sh (s t:state 64 F) w value :
lookup_code guest_table (strlit "heap_release") [ValWord w]=Some(pc,(ls,sh)) ->
valid_heap_mark w -> guest_arenas s ->
evaluate(pc,set_locals ls s)=(Some(panSem.Return value),t) -> guest_arenas t.
Proof.
intros L W (hp & fp & sp & P & O) E;unfold lookup_code in L;rewrite heap_release_entry in L;
destruct (_ && _)%bool;[injection L as <- <- <-|discriminate].
unfold function_body in E;cbn [guestFn_heap_release body] in E;rewrite evaluate_eqn in E;
cbn [evaluate_body] in E;rewrite fix_clock_evaluate in E;
rewrite (evaluate_eqn (Assign _ _ _)) in E;cbn [evaluate_body eval lookup_kvar] in E.
match type of E with context [match ?x with None=>_ | Some _=>_ end] =>
assert (Arg:x=Some(ValWord w)) by
(change (FLOOKUP (FEMPTY |+ (strlit "m",ValWord w)) (strlit "m")=Some(ValWord w));
rewrite FLOOKUP_UPDATE;reflexivity);rewrite Arg in E end.
destruct (is_valid_value _ _ _ _);[|discriminate].
rewrite evaluate_eqn in E;cbn [evaluate_body eval] in E;destruct (_<=?_);[injection E as _ <-|discriminate].
exists w,fp,sp;split.
- unfold arena_pointers;cbn [empty_locals set_locals set_kvar set_global set_globals globals];
rewrite !FLOOKUP_UPDATE;repeat split;apply P || reflexivity.
- unfold valid_heap_mark,ordered_arenas in *;tauto.
Qed.
End Qc2.

Module Qc9w.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Qc2 QN QQ Qay QU QbW QaM QiV.
Local Opaque guest_table evaluate.
Open Scope N_scope.

Definition saved_marks {F} (keys:list mlstring) (s:state 64 F) :=
forall key,In key keys -> exists w,has_word s key w /\ valid_heap_mark w.
Definition marked_effect {F} keys p := forall (s t:state 64 F) r,
mapped s -> guest_arenas s -> saved_marks keys s ->
evaluate(p,s)=(r,t) -> successful r -> guest_arenas t.

Lemma release_saved_mark {F} keys key : In key keys ->
@marked_effect F keys (panLang.Call (Some(None,None)) (strlit "heap_release") [Var Local key]).
Proof.
intros member s t r M A Saved E Ok;destruct (Saved key member) as (w & W & Valid).
rewrite evaluate_eqn in E;cbn [evaluate_body extra.OPT_MMAP eval] in E;rewrite W in E;cbn [option.OPTION_BIND] in E.
rewrite (proj1 M) in E;destruct (lookup_code _ _ _) as [[pc [ls sh]]|] eqn:L;[|injection E as <- <-;exact A].
destruct (clock s=?0);[injection E as <- <-;exact A|];rewrite fix_clock_evaluate in E.
destruct (evaluate(pc,_)) as [[exit|] u] eqn:B;[destruct exit|];try solve [injection E as <- <-;contradiction].
pose proof (release_arenas _ _ _ (dec_clock s) _ _ _ L Valid A B) as Post.
destruct (negb _);injection E as <- <-;exact Post.
Qed.

Lemma add_saved_mark {F} keys key w (s u:state 64 F) : saved_marks keys s -> valid_heap_mark w ->
saved_marks (key::keys) (set_var key (ValWord w) (set_locals (locals s) u)).
Proof.
intros Saved V name Member;unfold has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE.
destruct (decide _) as [Eq|Neq];[exists w;auto|];destruct Member as [Eq|I];[congruence|exact (Saved name I)].
Qed.

Lemma bind_heap_mark {F} keys key shape tail :
@marked_effect F (key::keys) tail ->
@marked_effect F keys (DecCall key shape (strlit "heap_mark") [] tail).
Proof.
intros P s t r M A Saved E Ok;rewrite evaluate_eqn in E;cbn [evaluate_body extra.OPT_MMAP] in E.
rewrite (proj1 M) in E;destruct (lookup_code _ _ _) as [[pc [ls sh]]|] eqn:L;[|injection E as <- <-;exact A].
destruct (clock s=?0);[injection E as <- <-;exact A|];rewrite fix_clock_evaluate in E.
destruct (evaluate(pc,_)) as [[exit|] u] eqn:B;[destruct exit|];try solve [injection E as <- <-;contradiction].
destruct (_ && _)%bool;[|injection E as <- <-;contradiction].
destruct (evaluate(tail,_)) as [ret z] eqn:T;injection E as <- <-.
destruct (mark_arenas _ _ _ (dec_clock s) _ _ L A B) as (Au & w & -> & V).
match type of T with evaluate(_,?start)=_ => exact (P start _ _ (mapped_preserved _ _ _ _ B M) Au (add_saved_mark _ _ _ s u Saved V) T Ok) end.
Qed.
End Qc9w.

Module QGj.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Qc9w Qc2 QN QQ Qay QU QbW QaM QiV.
Local Opaque guest_table evaluate.
Open Scope N_scope.

Definition unshadowed key keys := filter (fun k:mlstring=>bool_decide (k<>key)) keys.
Lemma save_others {F} keys key value (s u:state 64 F) :
saved_marks keys s -> saved_marks (unshadowed key keys) (set_var key value (set_locals (locals s) u)).
Proof.
intros S k H;apply filter_In in H as [I D];apply bool_decide_spec in D;destruct (S k I) as (w & At & V);
exists w;split;[|exact V];unfold has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;
destruct (decide _);congruence.
Qed.

Fixpoint checkpoint_slot key (p:prog 64) :=
match p with
| StoreByte _ _|Store32 _ _=>true
| Seq a b=>checkpoint_slot key a && checkpoint_slot key b
| Dec _ _ _ b | While _ b=>checkpoint_slot key b
| _=>QaM.framed key p end.

Lemma checkpoint_slot_sound {F} key p : checkpoint_slot key p=true -> @keeps_slot F key p.
Proof.
induction p;cbn [checkpoint_slot];try apply framed_sound;try (intro C;apply while_keeps_slot,IHp,C).
all: intros C st t r E R;rewrite evaluate_eqn in E;cbn [evaluate_body] in E.
- destruct (eval st e) as [val|];[|injection E as <- <-;contradiction];destruct (bool_decide _);[|injection E as <- <-;contradiction].
destruct (evaluate(p,_)) as [res u] eqn:B;injection E as <- <-.
eapply (restored_slot key m st u);[exact (IHp C _ _ _ B R)|].
intros D;cbn [set_locals locals];rewrite FLOOKUP_UPDATE;destruct (decide _);congruence.
- repeat first [solve [injection E as <- <-;reflexivity]|match type of E with context [match ?v with _=>_ end]=>destruct v end].
- repeat first [solve [injection E as <- <-;reflexivity]|match type of E with context [match ?v with _=>_ end]=>destruct v end].
- rewrite fix_clock_evaluate in E;apply Bool.andb_true_iff in C as [Ca Cb];destruct (evaluate(p1,st)) as [[res|] u] eqn:B.
+ injection E as <- <-;exact (IHp1 Ca st _ _ B R).
+ rewrite (IHp2 Cb u _ _ E R);exact (IHp1 Ca st _ _ B I).
Qed.

Definition surviving_marks keys p := filter (fun k=>checkpoint_slot k p) keys.
Lemma saved_after {F} keys p (s u:state 64 F) :
saved_marks keys s -> evaluate(p,s)=(None,u) -> saved_marks (surviving_marks keys p) u.
Proof.
intros S E k H;apply filter_In in H as [I K];destruct (S k I) as (w & At & V);
exists w;split;[unfold has_word;rewrite (checkpoint_slot_sound k p K s u None E Logic.I);exact At|exact V].
Qed.

Definition release_check keys (p:prog 64) :=
match p with panLang.Call (Some(None,None)) f [Var Local key] =>
bool_decide (f=strlit "heap_release") && existsb (fun k=>bool_decide(k=key)) keys
| _=>false end.
Lemma release_check_sound {F} keys p : release_check keys p=true -> @marked_effect F keys p.
Proof.
destruct p;try discriminate;destruct o as [[[[kind slot]|][handler|]]|];try discriminate;
destruct l as [|e [|e2 rest]];try discriminate;destruct e;try discriminate;destruct v;try discriminate;
cbn [release_check];intros C;apply Bool.andb_true_iff in C as [Name Member];
apply bool_decide_spec in Name;subst;apply release_saved_mark;apply existsb_exists in Member as [k [I Eq]];
apply bool_decide_spec in Eq;subst;exact I.
Qed.

Definition mark_invocation (f:mlstring) (args:list (exp 64)) :=
match args with []=>bool_decide(f=strlit "heap_mark") | _=>false end.
Lemma mark_invocation_valid f args : mark_invocation f args=true -> f=strlit "heap_mark" /\ args=[].
Proof. destruct args;[cbn [mark_invocation];intros C;apply bool_decide_spec in C;auto|discriminate]. Qed.

Fixpoint marked_check allow keys (p:prog 64) :=
match p with
| Seq a b=>marked_check allow keys a && marked_check allow (surviving_marks keys a) b
| If _ a b=>marked_check allow keys a && marked_check allow keys b
| Dec key _ _ tail=>marked_check allow (unshadowed key keys) tail
| DecCall key _ f args tail=>
if mark_invocation f args then marked_check allow (key::keys) tail
else allow f && marked_check allow (unshadowed key keys) tail
| _=>arena_check allow p || release_check keys p end.

Lemma marked_check_sound {F} allow : @arena_env F allow -> forall p keys,
marked_check allow keys p=true -> @marked_effect F keys p.
Proof.
intros Env p;induction p;intros keys;cbn [marked_check];
try solve [intros C;apply Bool.orb_true_iff in C as [C|C];
[intros st0 t r M A _;apply (arena_check_sound allow Env _ C st0 t r M A)|apply release_check_sound,C]].
- intros C st0 t r M A S E Ok;rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite ?fix_clock_evaluate in E.
destruct (eval st0 e);[|injection E as <- <-;exact A];destruct (bool_decide _);[|injection E as <- <-;exact A].
destruct (evaluate(p,_)) as [o u] eqn:B;injection E as <- <-.
match type of B with evaluate(_,?st)=_=>exact (IHp _ C st _ _ M A (save_others _ _ _ st0 st0 S) B Ok) end.
- intros C st0 t r M A S E Ok;apply Bool.andb_true_iff in C as [Ca Cb];
rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite fix_clock_evaluate in E;
destruct (evaluate(p1,st0)) as [[res|] u] eqn:B;[injection E as <- <-;exact (IHp1 _ Ca _ _ _ M A S B Ok)|].
exact (IHp2 _ Cb _ _ _ (mapped_preserved _ _ _ _ B M) (IHp1 _ Ca _ _ _ M A S B I) (saved_after _ _ _ _ S B) E Ok).
- intros C st0 t r M A S E Ok;apply Bool.andb_true_iff in C as [Ca Cb];rewrite evaluate_eqn in E;cbn [evaluate_body] in E.
destruct (eval st0 e) as [[[w]| | ]|];try solve [injection E as <- <-;exact A].
destruct (negb _);[exact (IHp1 _ Ca _ _ _ M A S E Ok)|exact (IHp2 _ Cb _ _ _ M A S E Ok)].
- destruct (mark_invocation _ _) eqn:IsMark;[apply mark_invocation_valid in IsMark as [-> ->];intros C;apply bind_heap_mark,IHp,C|].
intros C st0 t r M A S E Ok;apply Bool.andb_true_iff in C as [Call Tail];rewrite evaluate_eqn in E;cbn [evaluate_body] in E.
destruct (extra.OPT_MMAP _ _);[|injection E as <- <-;exact A];rewrite (proj1 M) in E.
destruct (lookup_code _ _ _) as [[pc [ls sh]]|] eqn:L;[|injection E as <- <-;exact A].
destruct (clock st0=?0);[injection E as <- <-;exact A|];rewrite fix_clock_evaluate in E.
destruct (evaluate(pc,_)) as [[exit|] u] eqn:B;[destruct exit|];try solve [injection E as <- <-;contradiction].
destruct (_ && _)%bool;[|injection E as <- <-;contradiction];destruct (evaluate(p,_)) as [o z] eqn:T;injection E as <- <-.
match type of T with evaluate(_,?st)=_=>exact (IHp _ Tail st _ _ (mapped_preserved _ _ _ _ B M)
(Env _ Call _ _ _ _ L (dec_clock st0) _ _ M A B) (save_others _ _ _ st0 u S) T Ok) end.
Qed.

Definition add_marked_routine (allow:mlstring->bool) f :=
match FLOOKUP guest_table f with
| Some (_,(p,_))=>if marked_check allow [] p then fun name=>if decide (name=f) then true else allow name else allow
| None=>allow end.
Lemma extend_marked_env {F} allow f : @arena_env F allow -> @arena_env F (add_marked_routine allow f).
Proof.
intros Env;unfold add_marked_routine;destruct (FLOOKUP guest_table f) as [[args [body sh]]|] eqn:D;[|exact Env].
destruct (marked_check allow [] body) eqn:Check;[|exact Env].
intros name;destruct (decide (name=f)) as [->|];[|apply Env].
intros _ vs p ls rt L s t v M A E;unfold lookup_code in L;rewrite D in L;destruct (_ && _)%bool;[injection L as <- <- <-|discriminate].
match type of E with evaluate(_,?st)=_=>exact (marked_check_sound allow Env body [] Check st t _ M A (fun k I=>False_rect _ I) E I) end.
Qed.
Definition fold_marked_env {F} := fold_property add_marked_routine (@arena_env F) (@extend_marked_env F).
End QGj.

Module Q2a.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem.
Import Qjj QT QbW Qae QgQ Qay Qat QN QQ QpG.
Open Scope N_scope.

Lemma alloc_arena_call {F} : @arena_call_effect F (strlit "alloc").
Proof.
intros vs p ls sh L s t v M (hp & fp & sp & Ptr & Ord) E.
pose proof L as K;unfold lookup_code in K;rewrite alloc_lookup_fields in K.
destruct (_ && _)%bool eqn:B;[|discriminate K].
apply Bool.andb_true_iff in B as [_ R];apply bool_decide_spec in R.
inversion R as [|? a ? rest A R1];subst;clear R;inversion R1;subst;clear R1.
destruct a as [[size]| | ];try discriminate A.
destruct (alloc_array_call size _ _ _ s t hp fp sp v (proj1 M) Ptr Ord L E) as (_ & _ & P & O & _);exists (heap_next hp size),fp,sp;split;assumption.
Qed.
Lemma arena_frame_call {F} f : @frame_call F f -> @arena_call_effect F f.
Proof.
intros Fr vs p ls sh L s t v M (hp & fp & sp & P & O) E.
assert (Start:framed s (set_locals ls s) hp fp sp) by
(split;[exact M|split;[exact O|split;[exact P|split;repeat split;intros;reflexivity]]]).
destruct (Fr _ _ _ _ L s _ _ _ _ _ _ Start E) as (_ & Ot & Pt & _);exists hp,fp,sp;auto.
Qed.
Definition arena_primitives (f:mlstring) :=
bool_decide (f=strlit "alloc" \/ f=strlit "rlp_item" \/ f=strlit "rlp_validate_items" \/ f=strlit "trap_with").
Lemma primitive_arena_env {F} : @arena_env F arena_primitives.
Proof.
intros f H;apply bool_decide_spec in H;destruct H as [->|[->|[->| ->]]].
- apply alloc_arena_call.
- apply arena_frame_call,item_framed.
- apply arena_frame_call,validator_framed_call.
- intros args pc ls rt L s t v M A E;unfold lookup_code in L;rewrite trap_lookup in L;destruct (_ && _)%bool;[injection L as <- <- <-|discriminate L].
exfalso;exact (trap_excludes_return _ _ _ E).
Qed.
Definition setup_arena_env := fold_left add_arena_routine
(map strlit ["hdr_bytes_field";"hdr_raw_field";"hdr_uint_field";"bswap64";"u256_from_be";"hdr_u256_field";"hdr_word_field";"rlp_fail";"rlp_decode_fully";"rlp_read_length";"rlp_item_total_unchecked";"rlp_item_header";"rlp_item_total";"rlp_list_count";"rlp_list_to_slices";"decode_header";"keccak_f1600";"keccak_absorb_block";"memcpy";"memzero";"keccak256";"memeq";"validate_headers";"htab_new";"htab_find_leaf";"htab_first_diff";"htab_grow";"htab_new_node";"htab_new_internal";"htab_new_leaf";"htab_set";"nodedb_build";"trap_with";"udivmod";"udiv";"check_gas_limit"]) arena_primitives.
Lemma setup_arena_checked {F} : @arena_env F setup_arena_env.
Proof. exact (@fold_arena_env F _ _ (@primitive_arena_env F)). Qed.
Lemma headers_preserve_arenas {F} : @arena_call_effect F (strlit "validate_headers").
Proof. apply setup_arena_checked;vm_compute;reflexivity. Qed.
Lemma database_preserves_arenas {F} : @arena_call_effect F (strlit "nodedb_build").
Proof. apply setup_arena_checked;vm_compute;reflexivity. Qed.
Lemma gas_limit_preserves_arenas {F} : @arena_call_effect F (strlit "check_gas_limit").
Proof. apply setup_arena_checked;vm_compute;reflexivity. Qed.
End Q2a.

Module Qzq.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QQ Qay QcD QMd QiV QG4 QaU Qat QU.
Open Scope N_scope.
Import Qau Qag Qce QZ3.
Local Opaque guest_table evaluate.

Import QpG QanZ Q1r QVh QaoE Q3s Qe2 QZ QaqK QaB Q3F.

Import Qag5 QaxB Qae QZR.
Import Qnk QbW QGj Q2a QaU QUT Qajj.
Definition account_arena_deps := fold_left add_marked_routine
(List.map strlit ["mpt_fail";"key_to_nibbles";"trie_walk";"trie_lookup";"ws_account_leaf"]) setup_arena_env.
Lemma account_deps_sound {F} : @arena_env F account_arena_deps.
Proof. exact (@fold_marked_env F _ _ (@setup_arena_checked F)). Qed.


Definition account_tail := match drop_declarations (function_body guestFn_decode_account_from_leaf) with
| Seq _ tail=>tail|_=>panLang.Skip end.
Lemma account_tail_preserves {F} : @arena_effect F account_tail.
Proof. apply (arena_check_sound _ account_deps_sound);vm_compute;reflexivity. Qed.
Definition catch_rlp_code cost dst f args := Call (Some(Some(Local,dst),Some(strlit "RlpErr",(strlit "e",
Call (Some(None,None)) (strlit "mpt_fail") [panLang.Const(n2w cost)])))) f args : prog 64.
Lemma after_caught_rlp_code {F} cost dst f args tail (s t:state 64 F) out :
code s=guest_table ->
evaluate(Seq (catch_rlp_code cost dst f args) tail,s)=(Some(panSem.Return out),t) ->
exists vs pc ls rt v z, extra.OPT_MMAP (eval s) args=Some vs /\
lookup_code guest_table f vs=Some(pc,(ls,rt)) /\
evaluate(pc,set_locals ls (dec_clock s))=(Some(panSem.Return v),z) /\
evaluate(tail,set_var dst v (set_locals (locals s) z))=(Some(panSem.Return out),t).
Proof.
intros C E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite fix_clock_evaluate in E.
unfold catch_rlp_code in E;rewrite (evaluate_eqn (Call _ _ _)) in E;cbn [evaluate_body] in E.
destruct (extra.OPT_MMAP _ _) as [vs|] eqn:A;[|discriminate E].
rewrite C in E;destruct (lookup_code _ _ _) as [[pc [ls rt]]|] eqn:L;[|discriminate E].
destruct (clock s=?0);[discriminate E|];rewrite fix_clock_evaluate in E.
destruct (evaluate(pc,_)) as [[res|] z] eqn:R;[destruct res|];try discriminate E.
- destruct (negb _);[discriminate E|];destruct (is_valid_value _ _ _ _);[|discriminate E].
exists vs,pc,ls,rt,v,z;auto.
- destruct (bool_decide _);[destruct (FLOOKUP _ _)|];try discriminate E.
destruct (_ && _)%bool;[|discriminate E].
match type of E with context [evaluate(Call _ _ _,?entry)]=>set (handler:=entry) in * end.
destruct (evaluate(Call _ _ _,handler)) as [[r|] u] eqn:H;[injection E as -> ->|].
all:exfalso;exact (mpt_fail_cannot_finish handler _ _ _ (eq_trans (evaluate_code_invariant _ _ _ _ R) C) H I).
Qed.


Lemma account_decode_preserves {F} : @arena_call_effect F (strlit "decode_account_from_leaf").
Proof.
intros vs p ls sh L s t v M A E.
assert (D:FLOOKUP guest_table (strlit "decode_account_from_leaf")=Some ([(strlit "p",One);(strlit "n",One);(strlit "acct_out",One)],(function_body guestFn_decode_account_from_leaf,One))) by (vm_compute;reflexivity).
unfold lookup_code in L;rewrite D in L;destruct (_ && _)%bool;[injection L as <- <- <-|discriminate L].
destruct (returned_decl _ _ _ _ _ _ _ E) as (it & u & _ & R & ->).
destruct (returned_decl _ _ _ _ _ _ _ R) as (err & z & _ & T & ->).
match type of T with evaluate(_,?entry)=_ =>
destruct (after_caught_rlp_code 20 (strlit "it") (strlit "rlp_decode_fully") _ account_tail entry z v (proj1 M) T)
as (args & pc & locals & rt & item & out & _ & found & call & tail);
assert (kept:guest_arenas out) by
(exact (account_deps_sound (strlit "rlp_decode_fully") ltac:(vm_compute;reflexivity) args pc locals rt found (dec_clock entry) out item M A call)) end.
match type of tail with evaluate(_,?entry)=_=>exact (account_tail_preserves entry z _ (mapped_preserved _ _ _ _ call M) kept tail I) end.
Qed.

Definition with_account_decoder name :=
if decide (name=strlit "decode_account_from_leaf") then true else account_arena_deps name.
Lemma with_account_decoder_sound {F} : @arena_env F with_account_decoder.
Proof.
intros f;unfold with_account_decoder;destruct (decide _) as [->|diff];[intros _;exact account_decode_preserves|apply account_deps_sound].
Qed.
Definition storage_read_effects := add_arena_routine with_account_decoder (strlit "ws_get_account_optional").
Lemma storage_read_effects_sound {F} : @arena_env F storage_read_effects.
Proof. apply extend_arena_env,with_account_decoder_sound. Qed.
End Qzq.

Module Qa2z.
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

Import Qay Qfz QdD.
Import Q0o.
Import Ast.
Import QLI QbW QrV Qgw.
Import QUT Qajj Qtv.
Local Opaque guest_table.
Import Qa3I Qzq.


Definition storage_read_quote :=
let ordinary:=normal_lookup (affine_prices 2) in
ordered_quote ordinary (put_ordered ordinary (strlit "ws_storage_trie") storage_trie_work)
storage_read_effects (Bind (Bind (Sequence Plain LastBind))) (function_body guestFn_ws_get_storage).
Definition storage_read_work := match storage_read_quote with Some n=>n|None=>0 end.


Local Opaque affine_prices storage_read_work storage_trie_work.
End Qa2z.

Module QDj.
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

Import Qay Qfz QdD.
Import Q0o.
Import Ast.
Import QLI QbW QrV Qgw.
Import QUT Qajj Qtv.
Local Opaque guest_table.
Import Qa3I Qzq.
Import Qa2z.
Section PathPrice.
Variable ordinary prefixes : mlstring->option N.
Variable allow : mlstring->bool.
Variable target : mlstring.
Variable target_price : N.
Fixpoint priced_path (p:prog 64) : option N :=
match p with
| Dec _ _ _ q=>prefix_grade (statement_steps p) (priced_path q)
| Seq x y=>if arena_check allow x then prefix_grade 1 (sum_grades (normal_quote ordinary x) (priced_path y)) else None
| DecCall _ _ f _ q=>if decide (f=target) then prefix_grade (statement_steps p) (sum_grades (Some target_price) (normal_quote ordinary q))
else if call_keeps allow f then prefix_grade (statement_steps p) (sum_grades (prefixes f) (priced_path q)) else None
| _=>None end.
Local Opaque normal_quote call_keeps arena_check.
Lemma priced_path_sound {F} : @normal_env F ordinary -> (forall f n,prefixes f=Some n -> @ordered_callee F f n) -> @arena_env F allow -> @ordered_callee F target target_price ->
forall p n,priced_path p=Some n -> @ordered_price F p n.
Proof.
intros env prefix_cost effects call;fix IH 1;intros p n;destruct p;cbn [priced_path];intros Q;try lazymatch type of Q with None=Some _=>discriminate Q end.
- destruct (priced_path p) as [b|] eqn:B;[|discriminate Q];injection Q as <-.
intros st M A r t k E ok W;eapply fine_decl_at;[|exact E|exact ok|exact W].
intros v V u o h;match goal with |- evaluate(_,?entry)=_ -> _ => exact (IH p b B entry M A o u h) end.
- destruct (arena_check allow p1) eqn:K;[|discriminate Q].
destruct (normal_quote ordinary p1) eqn:L,(priced_path p2) eqn:R;try discriminate Q.
injection Q as <-;apply ordered_seq;[apply budget_ordered;exact (normal_quote_sound _ env _ _ L)|exact (arena_check_sound _ effects _ K)|exact (IH _ _ R)].
- destruct (decide _) as [->|diff].
+ destruct (normal_quote ordinary p) eqn:T;[|discriminate Q];injection Q as <-;apply ordered_decl_final;[exact call|exact (normal_quote_sound _ env _ _ T)].
+ destruct (call_keeps allow m0) eqn:K;[|discriminate Q].
destruct (prefixes m0) eqn:C,(priced_path p) eqn:T;try discriminate Q.
injection Q as <-;apply ordered_decl;[|exact (call_keeps_sound _ effects _ K)|exact (IH _ _ T)].
exact (prefix_cost _ _ C).
Qed.
End PathPrice.
Definition path_price ordinary := priced_path ordinary ordinary.
Lemma path_price_sound {F} ordinary allow target price : @normal_env F ordinary -> @arena_env F allow ->
@ordered_callee F target price -> forall p n,path_price ordinary allow target price p=Some n -> @ordered_price F p n.
Proof.
intros env;apply priced_path_sound;[exact env|].
intros f n C ps body ret L;apply budget_ordered;exact (env _ _ _ _ _ L C).
Qed.

Definition runtime_effects := fold_left add_arena_routine
(List.map strlit ["htab_get";"htab_has";"sk_make";"stor_lookup";"record_pre_state_read";"stack_pop";"st_be32";"st_be64";"u256_to_be32";"is_warm_storage_key";"charge_gas";"warm_storage_key"])
storage_read_effects.
Lemma runtime_effects_sound {F} : @arena_env F runtime_effects.
Proof. exact (@fold_arena_env F _ _ (@storage_read_effects_sound F)). Qed.
Definition runtime_path target price body := path_price (normal_lookup (affine_prices 2)) runtime_effects (strlit target) price (function_body body).
Lemma runtime_path_sound {F} target price decl n : @ordered_callee F (strlit target) price ->
runtime_path target price decl=Some n -> @ordered_price F (function_body decl) n.
Proof. exact (fun call=>path_price_sound _ _ _ _ (affine_prices_sound 2) runtime_effects_sound call _ _). Qed.



Lemma path_price_offset ordinary allow target : forall p n,path_price ordinary allow target 0 p=Some n ->
forall base,path_price ordinary allow target base p=Some(n+base).
Proof.
fix IH 1;intros p n;destruct p;cbn [path_price priced_path];fold (path_price ordinary allow target 0) in *;intros Q;try lazymatch type of Q with None=Some _=>discriminate Q end.
- destruct (path_price ordinary allow target 0 p) as [b|] eqn:B;[|discriminate Q];injection Q as <-.
intros base;rewrite (IH _ _ B base);unfold prefix_grade;cbn [option_map];f_equal;lia.
- destruct (arena_check allow p1);[|discriminate Q].
destruct (normal_quote ordinary p1) as [x|] eqn:L,(path_price ordinary allow target 0 p2) as [y|] eqn:R;try discriminate Q.
injection Q as <-;intros base;rewrite (IH _ _ R base);change (Some (1+(x+(y+base)))=Some ((1+(x+y))+base));f_equal;lia.
- destruct (decide _).
+ destruct (normal_quote ordinary p);[|discriminate Q];injection Q as <-;intros base;unfold prefix_grade,sum_grades,both_cost;cbn [option_map];f_equal;lia.
+ destruct (call_keeps allow m0);[|discriminate Q].
destruct (ordinary m0) eqn:L,(path_price ordinary allow target 0 p) eqn:R;try discriminate Q.
injection Q as <-;intros base;rewrite (IH _ _ R base);unfold prefix_grade,sum_grades,both_cost;cbn [option_map];f_equal;lia.
Qed.



Definition current_overhead := 39813036929749800237961529346879295332800.
Definition original_overhead := 19906518464874900119773974669884461661472.
Definition sload_overhead := 19906518464874900118187554688472563149195.


Local Opaque path_price affine_prices storage_read_work.






Lemma runtime_offset {F} target price decl n : @ordered_callee F (strlit target) price ->
runtime_path target 0 decl=Some n -> @ordered_price F (function_body decl) (n+price).
Proof.
intros call P;apply (runtime_path_sound _ _ _ _ call);exact (path_price_offset _ _ _ _ _ P price).
Qed.
Definition current_work := current_overhead+storage_read_work.
Definition sload_work := sload_overhead+current_work.
End QDj.

Module Qb1J.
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

Import Qay Qfz QdD.
Import Q0o.
Import Ast.
Import QLI QbW QrV Qgw.
Import QUT Qajj Qtv.
Local Opaque guest_table.
Import Qa3I.
Import QDj Qh0 Qzq QGj.
Definition node_effects name :=
if decide (name=strlit "_decode_witness_node") then true else runtime_effects name.
Lemma node_effects_sound {F} : @arena_env F node_effects.
Proof.
intros f;unfold node_effects;destruct (decide _) as [->|diff];[intros _|apply runtime_effects_sound].
intros vs p ls sh L s t v M (hp & fp & sp & P & O) Run.
assert (D:FLOOKUP guest_table (strlit "_decode_witness_node")=Some ([(strlit "db",One);(strlit "p",One);(strlit "n",One)],(function_body guestFn__decode_witness_node,One))) by (vm_compute;reflexivity).
unfold lookup_code in L;rewrite D in L;destruct (_ && _)%bool;[injection L as <- <- <-|discriminate L].
match type of Run with evaluate(_,?entry)=_=>destruct (witness_node_restores entry t hp fp sp v M P O Run) as (next & Pt & Ot);exists next,fp,sp;auto end.
Qed.
Definition sstore_effects := fold_left add_marked_routine
(List.map strlit ["max";"check_gas";"require_not_static";"nodedb_lookup";"decode_witness_to_mpt";
"ws_storage_root_of";"ws_storage_trie";"ws_get_storage";"get_storage_original"]) node_effects.
Lemma sstore_effects_sound {F} : @arena_env F sstore_effects.
Proof. exact (@fold_marked_env F _ _ (@node_effects_sound F)). Qed.
End Qb1J.

Module QcLx.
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

Import QrV Qgw.



Definition unresolved_bytes : list nat := [84;85;240;241;242;244;245;250]%nat.
Definition access_cap (op:N) :=
if List.existsb (Nat.eqb (N.to_nat op)) pending_normal_bytes then 25591743792530026171549954532815583050611813178151722666355822
else normal_byte_cap op.
Definition access_check m b :=
match normal_dispatch_price m (N.of_nat b) with
|Some n=>n<=?access_cap (N.of_nat b)|None=>List.existsb (Nat.eqb b) unresolved_bytes end.
End QcLx.

Module Qc9x.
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

Import Qay Qfz QdD.
Import Q0o.
Import Ast.
Import QLI QbW QrV Qgw.
Import QUT Qajj Qtv.
Local Opaque guest_table.
Import Qa3I Qzq.
Import QDj QU QhS QbO QOZ.


Definition sload_dispatch_work := 117+(1+(1+sload_work)+2).





Import QcLx.
Definition storage_pending := [85;240;241;242;244;245;250]%nat.
Definition storage_byte_cost op := if N.eqb op 84 then sload_dispatch_work else access_cap op.
End Qc9x.

Module Qcun.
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

Import Qay Qfz QdD.
Import Q0o.
Import Ast.
Import QLI QbW QrV Qgw.
Import QUT Qajj Qtv.
Local Opaque guest_table.
Import Qa3I Qzq.
Import Qa2z QDj Qb1J Qc9x QhS QbO QcLx QU.
Definition original_work := original_overhead+storage_read_work.


Definition write_path orig current :=
let ord:=normal_lookup (affine_prices 2) in
priced_path ord (put_ordered ord (strlit "get_storage_original") orig) sstore_effects
(strlit "get_storage") current (function_body guestFn_op_sstore).
Definition sstore_work := 4971464577897956904444706464591755261814671496012380777873193+original_work+current_work.


Local Opaque affine_prices original_work current_work sstore_work.


Definition sstore_dispatch_work := 123+(1+(1+sstore_work)+2).




Definition frame_bytes := [240;241;242;244;245;250]%nat.
Definition state_byte_cost op := if N.eqb op 85 then sstore_dispatch_work else storage_byte_cost op.
End Qcun.

Module QcLy.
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
Import QT QN QU Qk2 Qnj QQ QBN Qy9 QaZ Qa1 QmS Qmo Qgz.
Import asm.
Import panLang.
Open Scope N_scope.

Import QEA Qlj Qhv QtF QqU Qrv Qu3 QbW.

Import QvI QcE QrC QrV Qgw QaF QaN QdD.
Import QaU Qat Qfn Qaj QaC.
Import QaI Qa8.
Import Qdf Qau.
Local Opaque evaluate.
Import Qag Qlk QaGh QU2 Qdk QhS.
Import QbhV Q1r.
Import QJV QLI Qtv.
Import QrC.
Import Qay Qcum QbO Qcun Qfz QbW.
Definition inner_frame_calls := List.map strlit ["frame_new";"frame_open";"frame_exception";"frame_prologue";"frame_start";"start_child"].
Definition inner_seed j p:=hash_precompile_table |+ (strlit "compute_jumpdests",j) |+ (strlit "run_precompile",p).
Definition all_frame_prices j p:=List.fold_left add_with_ticks (inner_frame_calls++frame_wrapper_names) (inner_seed j p).
Local Opaque hash_precompile_table normal_lookup.


Definition every_byte_quote table op := if List.existsb (Nat.eqb (N.to_nat op)) frame_bytes then normal_dispatch_price table op else Some (state_byte_cost op).


Definition complete_byte_prices j p:=let table:=all_frame_prices j p in List.map (fun op=>every_byte_quote table (N.of_nat op)) opcode_bytes.
Fixpoint maximum_price (qs:list (option N)) : option N:=match qs with
| []=>Some 0 | Some q::tail=>option_map (N.max q) (maximum_price tail) | None::_=>None end.
Definition complete_cap j p:= maximum_price (complete_byte_prices j p).
End QcLy.

Module Qb1K.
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
Import QT QN QU Qk2 Qnj QQ QBN Qy9 QaZ Qa1 QmS Qmo Qgz.
Import asm.
Import panLang.
Open Scope N_scope.

Import QEA Qlj Qhv QtF QqU Qrv Qu3 QbW.

Import QvI QcE QrC QrV Qgw QaF QaN QdD.
Import QaU Qat Qfn Qaj QaC.
Import QaI Qa8.
Import Qdf Qau.
Local Opaque evaluate.
Import QbQ QaB Qgr Qa8 QaGh.
Definition jd_loop := match function_body guestFn_compute_jumpdests with
| DecCall _ _ _ _ (Seq _ (Dec _ _ _ (Seq p _)))=>p|_=>panLang.Skip end.
Definition jd_body := match jd_loop with While _ p=>p | _=>panLang.Skip end.
Definition jd_choice := match jd_body with Dec _ _ _ (Dec _ _ _ (Seq p _))=>p|_=>panLang.Skip end.
Definition jd_guard := match jd_choice with If _ _ (If g _ _)=>g | _=>panLang.Const(n2w 0) end.
Definition jd_width := match jd_choice with If _ _ (If _ (Assign _ _ e) _)=>e | _=>panLang.Const(n2w 0) end.
Definition adv_key:=strlit "adv".
Definition adv_ok {F} (s:state 64 F) := exists w,has_word s adv_key w /\ 1<=w2n w<=33.
Definition preserves_adv {F} p := forall (s t:state 64 F),adv_ok s -> evaluate(p,s)=(None,t) -> adv_ok t.
Lemma adv_unchanged {F} p : counter_effect adv_key p=Some 0 -> @preserves_adv F p.
Proof.
intros delta s t (w & V & B) E;pose proof (counter_effect_sound _ _ _ delta s w V) as Stay;rewrite E,(proj1 WORD_ADD_0) in Stay;exists w;auto.
Qed.
Lemma adv_literal {F} (w:word 64) : 1<=w2n w<=33 -> @preserves_adv F (Assign Local adv_key (panLang.Const w)).
Proof.
intros bound s t _ E;destruct (assignment_state _ _ _ _ E) as (v & [= <-] & ->).
exists w;split;[unfold adv_key;msg_locals|exact bound].
Qed.
Lemma adv_sequence {F} p q : @preserves_adv F p -> @preserves_adv F q -> @preserves_adv F (Seq p q).
Proof. intros P Q s t A E;destruct (seq_done _ _ _ _ E) as (u & L & R);exact (Q u t (P s u A L) R). Qed.
Lemma adv_branch {F} g p q : @preserves_adv F p -> @preserves_adv F q -> @preserves_adv F (If g p q).
Proof.
intros P Q s t A E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E;destruct (eval s g) as [[[w]| | ]|];try discriminate E;destruct (negb _);[exact (P s t A E)|exact (Q s t A E)].
Qed.
Lemma adv_decl {F} key sh e p : key<>adv_key -> @preserves_adv F p -> @preserves_adv F (Dec key sh e p).
Proof.
intros diff P s t (w & V & B) E;destruct (normal_decl _ _ _ _ _ _ E) as (v & u & _ & Body & ->).
assert (A:adv_ok (set_var key v s)) by (exists w;split;[unfold has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct (decide _);congruence|exact B]).
destruct (P _ _ A Body) as (w' & W & Bound);exists w';split;[eapply leave_word;eassumption|exact Bound].
Qed.
Ltac jd_constants :=
first [apply adv_unchanged;reflexivity|apply adv_literal;vm_compute;split;discriminate|
apply adv_branch;jd_constants|apply adv_sequence;jd_constants|apply adv_decl;[discriminate|jd_constants]].
Definition jd_lookahead:=match jd_choice with If _ _ (If _ _ p)=>p|_=>panLang.Skip end.
Lemma lookahead_width {F} : @preserves_adv F jd_lookahead.
Proof. unfold jd_lookahead,jd_choice,jd_body,jd_loop;cbn [function_body guestFn_compute_jumpdests body];jd_constants. Qed.

Lemma push_width {F} (s:state 64 F) op flag :
has_word s (strlit "op") op -> eval s jd_guard=Some(ValWord flag) -> flag<>n2w 0 ->
exists w,eval s jd_width=Some(ValWord w) /\ 1<=w2n w<=33.
Proof.
intros Op G NZ;cbn [jd_guard jd_choice jd_body jd_loop function_body guestFn_compute_jumpdests body eval extra.OPT_MMAP] in G;rewrite !Op in G;cbn [ValWord] in G.
destruct (word_cmp NotLower op (n2w 96)) eqn:L,(word_cmp NotLower (n2w 127) op) eqn:H;
change (Some(ValWord(n2w 0))=Some(ValWord flag)) in G || change (Some(ValWord(n2w 1))=Some(ValWord flag)) in G;
injection G as <-;try solve [exfalso;apply NZ;reflexivity].
change (negb(word_lo op (n2w 96))=true) in L;change (negb(word_lo (n2w 127) op)=true) in H.
rewrite word_lo_w2n in L,H;change (w2n(n2w 96:word 64)) with 96 in L;change (w2n(n2w 127:word 64)) with 127 in H.
apply Bool.negb_true_iff,N.ltb_ge in L;apply Bool.negb_true_iff,N.ltb_ge in H.
exists ((op-n2w 96)+n2w 2)%w;split.
- cbn [jd_width jd_choice jd_body jd_loop function_body guestFn_compute_jumpdests body eval extra.OPT_MMAP];rewrite Op.
change (Some(ValWord((op-n2w 96)+(n2w 2+n2w 0))%w)=Some(ValWord((op-n2w 96)+n2w 2)%w));rewrite (proj1 WORD_ADD_0);reflexivity.
- unfold word_add;rewrite w2n_n2w,word_sub_w2n by (apply WORD_LS;exact L).
change (1<=(w2n op-96+2) mod 18446744073709551616<=33);rewrite N.mod_small by lia;lia.
Qed.
Lemma jd_choice_width {F} (s t:state 64 F) op : has_word s (strlit "op") op -> adv_ok s ->
evaluate(jd_choice,s)=(None,t) -> adv_ok t.
Proof.
intros O A E;set (first:=match jd_choice with If g _ _=>g|_=>panLang.Const(n2w 0) end).
set (mark:=match jd_choice with If _ p _=>p|_=>panLang.Skip end).
change (evaluate(If first mark (If jd_guard (Assign Local adv_key jd_width) jd_lookahead),s)=(None,t)) in E.
rewrite evaluate_eqn in E;cbn [evaluate_body] in E;destruct (eval s first) as [[[v]| | ]|];try discriminate E.
destruct (negb _);[exact (adv_unchanged mark eq_refl s t A E)|].
rewrite evaluate_eqn in E;cbn [evaluate_body] in E;destruct (eval s jd_guard) as [[[flag]| | ]|] eqn:G;try discriminate E.
destruct (bool_decide (flag=n2w 0)) eqn:Z;[exact (lookahead_width s t A E)|].
assert (NZ:flag<>n2w 0) by (intro eq;apply (proj2 (bool_decide_spec _)) in eq;congruence).
destruct (push_width s op flag O G NZ) as (w & W & Bound).
destruct (assignment_state _ _ _ _ E) as (val & V & ->);rewrite W in V;injection V as <-.
exists w;split;[unfold adv_key;msg_locals|exact Bound].
Qed.
End Qb1K.

Module QbKS.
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
Import QT QN QU Qk2 Qnj QQ QBN Qy9 QaZ Qa1 QmS Qmo Qgz.
Import asm.
Import panLang.
Open Scope N_scope.

Import QEA Qlj Qhv QtF QqU Qrv Qu3 QbW.

Import QvI QcE QrC QrV Qgw QaF QaN QdD.
Import QaU Qat Qfn Qaj QaC.
Import QaI Qa8.
Import Qdf Qau.
Local Opaque evaluate.
Import QbQ QaB Qgr Qa8 QaGh.
Import Qb1K QhC Qhi.
Definition jd_addr : exp 64:=Op Add [Var Local (strlit "code");Var Local (strlit "pc")].
Definition jd_rank {F} (s:state 64 F) := match eval s jd_addr with
| Some(Val(Word w))=>heapEnd-N.max sourceBase (w2n w)|_=>0 end.
Lemma jd_advance {F} (s t:state 64 F) : mapped s -> evaluate(jd_body,s)=(None,t) -> jd_rank t<jd_rank s.
Proof.
intros M E;destruct (normal_decl _ _ _ _ _ _ E) as (byte & u & Read & Inner & ->).
change (eval s (LoadByte jd_addr)=Some byte) in Read.
destruct (loaded_inside true jd_addr s byte (proj2 M) Read) as (addr & Addr & [Low High]).
destruct (addition_inputs _ _ _ _ Addr) as (base & idx & Base & Idx & Eq);injection Eq as ->.
cbn [eval] in Read;rewrite Addr in Read;cbn [ValWord] in Read;destruct (mem_load_byte _ _ _ _);try discriminate Read;injection Read as <-.
match type of Inner with evaluate(_,?u0)=_=>set (opst:=u0) in * end.
destruct (normal_decl _ _ _ _ _ _ Inner) as (init & final & [= <-] & Run & ->).
match type of Run with evaluate(_,?u0)=_=>set (entry:=u0) in * end.
destruct (seq_done _ _ _ _ Run) as (mid & Choice & Inc).
change (evaluate(jd_choice,entry)=(None,mid)) in Choice.
assert (O:exists op,has_word entry (strlit "op") op) by (unfold entry,opst,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;eexists;reflexivity).
destruct O as [op O].
assert (A:adv_ok entry) by (exists (n2w 1);split;[unfold entry,opst,adv_key;msg_locals|change (1<=1<=33);lia]).
destruct (jd_choice_width entry mid op O A Choice) as (d & D & Small).
change (has_word s (strlit "pc") idx) in Idx;change (has_word s (strlit "code") base) in Base.
assert (I:has_word entry (strlit "pc") idx) by (unfold entry,opst;msg_locals).
pose proof (counter_effect_sound (strlit "pc") jd_choice 0 eq_refl entry idx I) as Same;rewrite Choice,(proj1 WORD_ADD_0) in Same.
destruct (assignment_state _ _ _ _ Inc) as (next & Val & ->).
pose proof (sum_of_loads mid (Var Local (strlit "pc")) (Var Local adv_key) idx d Same D) as Sum.
unfold adv_key in Sum;rewrite Sum in Val;injection Val as <-.
set (endst:=set_var (strlit "pc") (ValWord(idx+d)%w) mid).
assert (Pc:has_word (leave_local s (leave_local opst endst (strlit "adv")) (strlit "op")) (strlit "pc") (idx+d)%w).
{ apply leave_word;[discriminate|apply leave_word;[discriminate|unfold endst;msg_locals]]. }
pose proof (counter_effect_sound (strlit "code") jd_body 0 eq_refl s base Base) as Stay.
rewrite E,(proj1 WORD_ADD_0) in Stay;fold endst in Stay.
unfold jd_rank;rewrite Addr;unfold jd_addr;rewrite (sum_of_loads _ (Var Local (strlit "code")) (Var Local (strlit "pc")) base (idx+d)%w Stay Pc).
cbn [ValWord];rewrite WORD_ADD_ASSOC;unfold word_add at 1;rewrite w2n_n2w.
rewrite N.mod_small by (change (dimword 64) with 18446744073709551616;change heapEnd with 33806089704 in High;lia).
rewrite !N.max_r by lia;lia.
Qed.

Definition jd_limit := 1+(heapEnd-sourceBase).
Definition jd_extra callee (g:exp 64) (p:prog 64) :=option_map
(fun cost=>(statement_steps (While g p)+cost)*jd_limit) (normal_quote callee p).
Definition jd_test := Cmp Lower (Var Local (strlit "pc")) (Var Local (strlit "n")) : exp 64.
Lemma jd_costed_loop {F} price : @fine_budget F statement_steps jd_body price ->
let d:=statement_steps jd_loop in @fine_budget F statement_steps jd_loop (d+(d+price)*jd_limit).
Proof.
intros paid d s r t k M E ok W.
eapply N.le_trans with (m:=d+(d+price)*(1+jd_rank s)).
- eapply (ranked_fine_work statement_steps jd_test jd_body (fun st n=>mapped st /\ n=1+jd_rank st) price);
[|exact (conj M eq_refl)|exact E|exact ok|exact W].
intros st j v res u [Map ->] _ _ _ Run Good;split;[intros h;exact (paid (dec_clock st) res u h Map Run Good)|].
destruct res as [exit|];[destruct exit|];try lia.
+ exfalso;exact (no_continue_checked jd_body eq_refl _ _ Run).
+ exists (1+jd_rank u);split;[|split;[exact (mapped_preserved _ _ _ _ Run Map)|reflexivity]].
pose proof (jd_advance (dec_clock st) u Map Run) as Lt;change (jd_rank (dec_clock st)) with (jd_rank st) in Lt;lia.
- apply N.add_le_mono_l,N.mul_le_mono_l,N.add_le_mono_l;unfold jd_rank.
destruct (eval s jd_addr) as [[[w]| | ]|];try apply N.le_0_l;apply N.sub_le_mono_l,N.le_max_l.
Qed.
Lemma jd_obligations {F} c : @normal_env F c -> @loop_obligations (jd_extra c) F (function_body guestFn_compute_jumpdests).
Proof.
intros env;cbn [function_body guestFn_compute_jumpdests body loop_obligations];repeat split.
intros n Q;change (jd_extra c jd_test jd_body=Some n) in Q;unfold jd_extra in Q.
destruct (normal_quote c jd_body) as [price|] eqn:P;[|discriminate Q];injection Q as <-.
exact (jd_costed_loop price (@normal_quote_sound F c env jd_body price P)).
Qed.
Import QJV.
Definition jumpdest_quote := normal_quote_using (jd_extra (normal_lookup hash_precompile_table)) (normal_lookup hash_precompile_table) (function_body guestFn_compute_jumpdests).
Lemma jumpdest_quote_sound {F} n : jumpdest_quote=Some n -> @fine_budget F statement_steps (function_body guestFn_compute_jumpdests) n.
Proof. exact (@normal_quote_using_sound F (jd_extra (normal_lookup hash_precompile_table)) (normal_lookup hash_precompile_table) hash_precompile_sound _ n (jd_obligations _ hash_precompile_sound)). Qed.
Definition jumpdest_work:=5856480360445.
Example checked_jumpdest_quote : jumpdest_quote=Some jumpdest_work.
Proof. vm_compute;reflexivity. Qed.
Theorem jumpdest_work_sound {F} : @fine_budget F statement_steps (function_body guestFn_compute_jumpdests) jumpdest_work.
Proof. exact (@jumpdest_quote_sound F jumpdest_work checked_jumpdest_quote). Qed.
End QbKS.

Module Qc9y.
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
Import QT QN QU Qk2 Qnj QQ QBN Qy9 QaZ Qa1 QmS Qmo Qgz.
Import asm.
Import panLang.
Open Scope N_scope.

Import QEA Qlj Qhv QtF QqU Qrv Qu3 QbW.

Import QvI QcE QrC QrV Qgw QaF QaN QdD.
Import QaU Qat Qfn Qaj QaC.
Import QaI Qa8.
Import Qdf Qau.
Local Opaque evaluate.
Import Qag Qlk QaGh QU2 Qdk QhS.
Import QbhV Q1r.
Import QJV QLI Qtv.
Import QrC.
Import Qay Qcum QbO Qcun Qfz QbW.
Import QcLy QbKS.
Definition dispatch_quote p := complete_cap jumpdest_work p.
End Qc9y.
