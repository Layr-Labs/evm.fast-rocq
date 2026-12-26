From Candidate Require Import ProofBatch0002 ProofBatch0001 ProofBatch0000.
From Galette Require Base Classical.
From Stdlib Require Setoid ZArith NArith List Bool Lia FMapPositive.
From Galette.HOL.src.num.theories Require arithmetic.
From Galette.HOL.src.list.src Require list rich_list.
From Galette.HOL.src.list.src.list Require extra list_to_set.
From Galette.HOL.src.coretypes Require option pair.
From Galette.HOL.src.combin Require combin.
From Galette.HOL.src.n_bit Require words alignment byte bitstring.
From Galette.HOL.src.n_bit.words Require lemmas.
From Galette.HOL.src.pred_set.src Require pred_set.
From Galette.HOL.examples.machine_code.hoare_triple Require set_sep.
From Galette.HOL.src.finite_maps Require finite_map alist sptree.
From Galette.HOL.src.coalgebras Require llist.
From Galette.HOL.examples.pl_semantics.lprefix_lub Require lprefix_lub.
From Galette.HOL.src.floating_point Require binary_ieee machine_ieee.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.cakeml.misc Require misc.
From Galette.cakeml.semantics.ffi Require ffi.
From Galette.cakeml.semantics Require fpSem.
From Galette.cakeml.compiler.encoders.asm Require asm asmSem.
From Galette.cakeml.compiler.backend Require backend_common labLang stack_to_lab stackLang wordLang stack_alloc stack_remove stack_names stack_rawcall data_to_word bvl_to_bvi word_to_stack backend.
From Galette.cakeml.compiler.backend.semantics Require labSem labProps wordSem targetSem backendProps stackSem stackProps.
From Galette.cakeml.compiler.backend.proofs Require stack_allocProof stack_removeProof stack_namesProof stack_rawcallProof word_gcFunctions lab_filterProof stack_to_labProof.
From InitE.Compilation Require StackNames FrontendCrep FrontendLoops FrontendWords WordPipeline CompilerConfig Stack RawCalls StackAllocation StackRemoval.
From Galette.cakeml.compiler.backend.proofs.word_to_stackProof Require gc state_rel comp_semantics.
From Galette.cakeml.pancake Require pan_common crepLang loopLang crep_to_loop crep_arith loop_to_word panLang.
From Galette.cakeml.pancake.semantics Require panSem crepSem crepProps pan_commonProps loopSem loopProps panProps.
From Galette.cakeml.pancake.proofs Require loop_liveProof crep_arithProof crep_to_loopProof pan_to_wordProof loop_to_wordProof pan_globalsProof.
From Galette.HOL.src.string Require string.
From Galette.cakeml.compiler.encoders.riscv Require riscv_target.
From InitE.InitE Require SourceSemantics SourceDeclarations BaselineCompiler Parameters.
From InitE.Guest Require HostMemory Ast.
From Galette.cakeml.compiler.backend.semantics.wordProps Require consts.
From Galette.cakeml.semantics.proofs Require semanticsProps.

Module Qz60.
Import Base Classical.
Import Setoid.
Import arithmetic.
Import list rich_list.
Import extra list_to_set.
Import option pair.
Import combin.
Import words alignment byte.
Import lemmas.
Import pred_set.
Import set_sep.
Import finite_map alist sptree.
Import llist.
Import lprefix_lub.
Import binary_ieee machine_ieee.
Import mlstring.
Import misc.
Import ffi.

Import asm.

Import backend_common labLang.
Import labSem labProps.
Import stack_to_lab.
Import stackLang.


Import stackSem stackProps.


Import wordLang (word_loc, Word, Loc).
Import wordSem (buffer, buffer_flush, buffer_write, mem_load_byte_aux,
mem_store_byte_aux, mem_load_32, mem_store_32, write_bytearray).
Open Scope N_scope.


Import stack_to_labProof.
Open Scope N_scope.
Import Qz4e Qz4f.
Import ZArith.
Import Qz5f.

(** Price rules of the flattened Stack language.  A cost counts Lab
    instructions beyond the ones paid by the Stack clock, minus R for each
    Stack clock tick. *)
Definition only_return z := mk_price None (Some z) None None [] [].
Definition only_raise z := mk_price None None (Some z) None [] [].
Definition only_halt z := mk_price None None None (Some z) [] [].
Definition at_level (k:N) z := List.repeat (@None Z) (N.to_nat k) ++ [Some z].
Definition only_break k z := mk_price None None None None (at_level k z) [].
Definition only_continue k z := mk_price None None None None [] (at_level k z).
Definition next_plus d P := mk_price (zshift d (p_next P)) (p_return P) (p_raise P) (p_halt P)
(p_break P) (p_continue P).

(** The flag that flatten returns: no fall-through. *)
Fixpoint noret {a} (p:prog a) : bool := match p with
| stackLang.Halt _ | Raise _ | Return _ | stackLang.Break _ | stackLang.Continue _
| RawCall _ | Call None _ _ => true
| Seq x y=>noret x || noret y
| If _ _ _ x y=>noret x && noret y
| Call (Some(q,_)) _ None=>noret q
| Call (Some(q,_)) _ (Some(h,_))=>noret q && noret h
| _=>false end%bool.

(** One conditional jump for both branches.  The second branch needs a jump
    over the first when neither is empty and both can fall through. *)
Definition if_rule {a} (x y:prog a) P Q :=
if (is_Skip x && is_Skip y)%bool then pmax P Q else
pmax (pshift 1 P) (pshift 1 (if (is_Skip x || is_Skip y || noret x || noret y)%bool then Q else next_plus 1 Q)).

(** A round of the loop ends with a clock tick, so it must cost at most R. *)
Definition loop_rule (R:Z) B : option price :=
let ok := match zmax (p_next B) (level (p_continue B) 0) with Some d=>(d<=?R)%Z | None=>true end in
if ok then Some (mk_price (level (p_break B) 0) (p_return B) (p_raise B) (p_halt B)
(List.tl (p_break B)) (List.tl (p_continue B))) else None.

(** F is the price of the callee's body, after the tick of the call. *)
Definition tail_rule (R:Z) F := mk_price None (zshift (-R) (p_return F)) (zshift (-R) (p_raise F))
(zshift (-R) (p_halt F)) [] [].
Definition lower_rule R F := pmax (only_next 1) (tail_rule R F).
Definition after (d:option Z) Q := match d with Some z=>pshift z Q | None=>nothing end.
Definition call_rule (R:Z) F Q (H:option price) :=
let E := zshift (1-R) in
let ends := mk_price None None (match H with None=>E (p_raise F) | Some _=>None end) (E (p_halt F)) [] [] in
pmax ends (match H with
| None=>after (E (p_return F)) Q
| Some K=>pmax (after (E (p_return F)) (next_plus 1 Q)) (after (E (p_raise F)) K) end).

(** Signatures: whole function bodies, the part after the first Seq for
    RawCall, and one price for every target of a jump through a register. *)
Record table := mk_table { whole : N -> option price; raw : N -> option price; any : option price }.
Definition target (T:table) (d:(N+N)%type) := match d with inl i=>whole T i | inr _=>any T end.
Definition bind {A B} (x:option A) (f:A->option B) := match x with Some a=>f a | None=>None end.

Fixpoint cost {a} (R:Z) (T:table) (p:prog a) : option price := match p with
| Skip=>Some (only_next 0)
| stackLang.Inst _ | stackLang.LocValue _ _ _ | CodeBufferWrite _ _=>Some (only_next 1)
| Tick=>Some (only_next (-R))
| ShMemOp _ _ _=>Some (mk_price (Some (-R)%Z) None None (Some 0%Z) [] [])
| FFI _ _ _ _ _ _=>Some (mk_price (Some 2%Z) None None (Some 2%Z) [] [])
| stackLang.Halt _=>Some (only_halt 1)
| Return _=>Some (only_return 1)
| Raise _=>Some (only_raise 1)
| stackLang.Break k=>Some (only_break k 1)
| stackLang.Continue k=>Some (only_continue k 0)
| Seq x y=>bind (cost R T x) (fun P=>bind (cost R T y) (fun Q=>Some (pthen P Q)))
| If _ _ _ x y=>bind (cost R T x) (fun P=>bind (cost R T y) (fun Q=>Some (if_rule x y P Q)))
| Loop x=>bind (cost R T x) (loop_rule R)
| Call None d None=>bind (target T d) (fun F=>Some (tail_rule R F))
| Call None _ (Some _)=>None
| RawCall i=>bind (raw T i) (fun F=>Some (tail_rule R F))
| JumpLower _ _ i=>bind (whole T i) (fun F=>Some (lower_rule R F))
| Call (Some(q,_)) d h=>bind (target T d) (fun F=>bind (cost R T q) (fun Q=>
match h with None=>Some (call_rule R F Q None)
| Some(k,_)=>bind (cost R T k) (fun K=>Some (call_rule R F Q (Some K))) end))
| _=>None end.

(** What a checked table means for one function. *)
Definition covers {a} R T i (p:prog a) :=
(exists C P,cost R T p=Some C /\ whole T i=Some P /\ ple C P /\ (forall A,any T=Some A -> ple P A)) /\
(forall x y F,p=Seq x y -> raw T i=Some F -> exists C,cost R T y=Some C /\ ple C F).

Definition credited_state {a c F} R T (s:stackSem.state a c F) :=
(forall i p,lookup i (code s)=Some p -> covers R T i p) /\
(forall n,FST(SND(compile_oracle s n))=[]).
End Qz60.

Module Qz61.
Import ZArith NArith List Bool Lia.
Import Base.
Import stackLang stack_to_lab.
Import Qz5f Qz60.
Import ListNotations.
Open Scope Z_scope.

(** * One entry *)
Lemma zle_refl x : zle x x.
Proof. destruct x; cbn; [lia|exact I]. Qed.
Lemma zle_trans x y z : zle x y -> zle y z -> zle x z.
Proof. destruct x,y,z; cbn; try tauto; lia. Qed.















(** * Levels of break and continue *)






Lemma level_tl x k : level (List.tl x) k=level x (N.succ k).
Proof.
unfold level; rewrite N2Nat.inj_succ; destruct x; [destruct (N.to_nat k)|]; reflexivity.
Qed.



(** * Prices *)
Lemma ple_refl P : ple P P.
Proof. repeat split; intros; apply zle_refl. Qed.
Lemma ple_trans P Q S : ple P Q -> ple Q S -> ple P S.
Proof.
intros (A & B & C & D & E & F) (A' & B' & C' & D' & E' & F').
repeat split; intros; eapply zle_trans; eauto.
Qed.

























(** * Rules *)




(** A smaller body passes whenever a larger one does. *)








Definition ole (x y:option price) := match x,y with
| None,None=>True | Some P,Some Q=>ple P Q | _,_=>False end.



(** * Tables: T prices everything that U prices, and no higher *)








Lemma bind_some {A B} (x:option A) (f:A->option B) b : bind x f=Some b -> exists a,x=Some a /\ f a=Some b.
Proof. destruct x as [a|]; cbn; [exists a; auto|discriminate]. Qed.


Ltac exact_cost := intros D E; exists D; split; [exact E|apply ple_refl].
End Qz61.

Module Qz62.
Import ZArith NArith List Bool Lia FMapPositive.
Import Base.
Import alist sptree.
Import stackLang.
Import Qz5f Qz60 Qz61.
Import ListNotations.
Open Scope Z_scope.

(** * Deciding the order *)
Definition zleb (x y:option Z) := match x,y with
| None,_=>true | Some a,Some b=>a<=?b | Some _,None=>false end.
Fixpoint lleb (x y:list (option Z)) := match x,y with
| [],_=>true | a::x,[]=>zleb a None && lleb x [] | a::x,b::y=>zleb a b && lleb x y end%bool.
Definition pleb P Q := (zleb (p_next P) (p_next Q) && zleb (p_return P) (p_return Q) &&
zleb (p_raise P) (p_raise Q) && zleb (p_halt P) (p_halt Q) &&
lleb (p_break P) (p_break Q) && lleb (p_continue P) (p_continue Q))%bool.

Lemma zleb_ok x y : zleb x y=true <-> zle x y.
Proof.
destruct x,y; cbn; try (split; [intros _; exact I|reflexivity]); [apply Z.leb_le|].
split; [discriminate|contradiction].
Qed.
Lemma lleb_ok x y : lleb x y=true <-> forall k,zle (level x k) (level y k).
Proof.
assert (nat_form:lleb x y=true <-> forall n,zle (List.nth n x None) (List.nth n y None)).
{ induction x as [|a x IH] in y|-*.
- split; [|reflexivity]; intros _ n; destruct n; exact I.
- destruct y as [|b y]; cbn [lleb]; rewrite andb_true_iff, zleb_ok, IH; split.
+ intros (A & B) n; destruct n as [|n]; [exact A|].
specialize (B n); destruct n; exact B.
+ intros H; split; [exact (H 0%nat)|]; intros n; specialize (H (S n)); destruct n; exact H.
+ intros (A & B) n; destruct n as [|n]; [exact A|exact (B n)].
+ intros H; split; [exact (H 0%nat)|]; intros n; exact (H (S n)). }
rewrite nat_form; unfold level; split; intros H n; [apply H|].
specialize (H (N.of_nat n)); rewrite Nat2N.id in H; exact H.
Qed.
Lemma pleb_ok P Q : pleb P Q=true <-> ple P Q.
Proof. unfold pleb, ple; rewrite !andb_true_iff, !zleb_ok, !lleb_ok; tauto. Qed.
Lemma pleb_sound P Q : pleb P Q=true -> ple P Q.
Proof. apply pleb_ok. Qed.

(** * Table data
    One row for each function: number, price of the whole body and, if some
    RawCall enters it, the price of the part after its first Seq. *)
Definition row := (N*price*option price)%type.
Record table_data := mk_data { rows : list row; any_price : option price }.
(** Price of a body with the given return, raise and halt entries. *)
Definition body r x h := mk_price None r x h [] [].

Definition index := PositiveMap.t (price*option price).
Definition index_of (l:list row) : index :=
List.fold_right (fun '(i,P,F) m=>PositiveMap.add (N.succ_pos i) (P,F) m) (PositiveMap.empty _) l.
Definition table_of (d:table_data) : table :=
let m := index_of (rows d) in
mk_table (fun i=>match PositiveMap.find (N.succ_pos i) m with Some(P,_)=>Some P | None=>None end)
(fun i=>match PositiveMap.find (N.succ_pos i) m with Some(_,F)=>F | None=>None end) (any_price d).

(** * The check of one function *)
Definition below (x y:option price) := match x,y with Some C,Some P=>pleb C P | _,_=>false end.
Definition under_any (x y:option price) := match x,y with
| Some P,Some A=>pleb P A | Some _,None=>true | None,_=>false end.
Definition check_raw {a} R T (F:option price) (p:prog a) := match F,p with
| Some F,Seq _ y=>below (cost R T y) (Some F) | _,_=>true end.
Definition check_one {a} R T (f:N*prog a) : bool := let '(i,p) := f in
(below (cost R T p) (whole T i) && under_any (whole T i) (any T) && check_raw R T (raw T i) p)%bool.
Definition check_table {a} R (d:table_data) (ds:list (N*prog a)) : bool :=
let T := table_of d in List.forallb (check_one R T) ds.

Lemma below_sound x y : below x y=true -> exists C P,x=Some C /\ y=Some P /\ ple C P.
Proof.
destruct x as [C|],y as [P|]; cbn; try discriminate.
intros H; exists C,P; auto using pleb_sound.
Qed.




(** Lists checked in parts, in separate files if need be. *)



(** Functions that fail, to correct generated data. *)



(** * Small programs *)
Section Tests.
Let t : prog 64 := Tick.
Let sk : prog 64 := Skip.
Let loop : prog 64 := Loop (Seq t (stackLang.Continue 0)).
Let far : prog 64 := Loop (Loop (stackLang.Break 1)).
Let f0 : prog 64 := Seq (stackLang.LocValue 1 2 3) (Return 0).
Let f1 : prog 64 := Seq t (Call (Some(sk,(0,(1,1)))) (inl 0) None)%N.
Let f2 : prog 64 := Seq f1 (RawCall 0)%N.
Let f3 : prog 64 := Call None (inr 5)%N None.
Let ds := [(0,f0);(1,Seq f1 (Return 0));(2,f2);(3,f3)]%N.
Let ret z := body (Some z) None None.
Let good := mk_data [(0%N,ret 2,Some (ret 1));(1%N,ret (-6),None);(2%N,ret (-11),None);(3%N,ret 3,None)] (Some (ret 8)).




(** One entry too low (twice), a missing row, a raw price too low, no raw price, any too low, no any. *)
Let bad l A := check_table 5 (mk_data l A) ds.


Example loops : cost 5 (table_of good) loop=Some nothing /\ cost (-6) (table_of good) loop=None /\
cost 5 (table_of good) far=Some (only_next 1).
Proof. vm_compute; repeat split; reflexivity. Qed.


End Tests.
End Qz62.

Module Qz63.
Import Base Classical.
Import Setoid.
Import arithmetic.
Import list rich_list.
Import extra list_to_set.
Import option pair.
Import combin.
Import words alignment byte.
Import lemmas.
Import pred_set.
Import set_sep.
Import finite_map alist sptree.
Import llist.
Import lprefix_lub.
Import binary_ieee machine_ieee.
Import mlstring.
Import misc.
Import ffi.

Import asm.

Import backend_common labLang.
Import labSem labProps.
Import stack_to_lab.
Import stackLang.


Import stackSem stackProps.


Import wordLang (word_loc, Word, Loc).
Import wordSem (buffer, buffer_flush, buffer_write, mem_load_byte_aux,
mem_store_byte_aux, mem_load_32, mem_store_32, write_bytearray).
Open Scope N_scope.


Import stack_to_labProof.
Open Scope N_scope.
Import Qz4e Qz4f Qz5f Qz60.
Import ZArith.
Open Scope N_scope.

(** How the prices of an outcome follow the operations on prices. *)
Lemma level_lmax x y k : level (lmax x y) k=zmax (level x k) (level y k).
Proof.
unfold level. generalize (N.to_nat k); clear k; intros k. revert y k.
induction x as [|u x IH]; intros [|v y] [|k]; cbn; try reflexivity;
try (destruct u; reflexivity); try (destruct v; reflexivity); try apply IH.
all: match goal with |- context [List.nth ?i ?m None]=>destruct (List.nth i m None); reflexivity end.
Qed.
Lemma level_map_shift d x k : level (List.map (zshift d) x) k=zshift d (level x k).
Proof.
unfold level. generalize (N.to_nat k); clear k; intros k. revert k.
induction x as [|u x IH]; intros [|k]; cbn; try reflexivity. apply IH.
Qed.
Lemma level_at_same k z : level (at_level k z) k=Some z.
Proof. unfold level,at_level. induction (N.to_nat k); [reflexivity|exact IHn]. Qed.

Lemma charge_pmax {a} P Q (r:option (result a)) : charge (pmax P Q) r=zmax (charge P r) (charge Q r).
Proof. destruct r as [[]|]; try reflexivity; apply level_lmax. Qed.
Lemma charge_pshift {a} d P (r:option (result a)) : charge (pshift d P) r=zshift d (charge P r).
Proof. destruct r as [[]|]; try reflexivity; apply level_map_shift. Qed.
Lemma zmax_left x y b : x=Some b -> exists d,zmax x y=Some d /\ (b<=d)%Z.
Proof. intros ->. destruct y as [e|]; eexists; (split; [reflexivity|lia]). Qed.
Lemma zmax_right x y b : y=Some b -> exists d,zmax x y=Some d /\ (b<=d)%Z.
Proof. intros ->. destruct x as [e|]; eexists; (split; [reflexivity|lia]). Qed.

Lemma charge_left {a} P Q (r:option (result a)) b : charge P r=Some b ->
exists d,charge (pmax P Q) r=Some d /\ (b<=d)%Z.
Proof. rewrite charge_pmax. apply zmax_left. Qed.
Lemma charge_right {a} P Q (r:option (result a)) b : charge Q r=Some b ->
exists d,charge (pmax P Q) r=Some d /\ (b<=d)%Z.
Proof. rewrite charge_pmax. apply zmax_right. Qed.
Lemma charge_no_next {a} P (x:result a) : charge (no_next P) (Some x)=charge P (Some x).
Proof. destruct x; reflexivity. Qed.
Lemma charge_next_plus {a} z P (r:option (result a)) b : charge P r=Some b ->
charge (next_plus z P) r=Some (match r with None=>z+b | Some _=>b end)%Z.
Proof. destruct r as [[]|]; cbn; intros E; rewrite ?E; try reflexivity; exact E. Qed.

Lemma charge_then_stop {a} P Q (x:result a) b : charge P (Some x)=Some b ->
exists d,charge (pthen P Q) (Some x)=Some d /\ (b<=d)%Z.
Proof.
intros E. unfold pthen. destruct (p_next P); [|exists b; split; [exact E|lia]].
apply charge_left. rewrite charge_no_next. exact E.
Qed.
Lemma charge_then_next {a} P Q (r:option (result a)) b e : p_next P=Some b -> charge Q r=Some e ->
exists d,charge (pthen P Q) r=Some d /\ (b+e<=d)%Z.
Proof.
intros E F. unfold pthen. rewrite E. apply charge_right. rewrite charge_pshift,F. reflexivity.
Qed.

Lemma charge_if_left {a} (x y:prog a) P Q (r:option (result a)) b : (is_Skip x && is_Skip y)%bool=false ->
charge P r=Some b -> exists d,charge (if_rule x y P Q) r=Some d /\ (1+b<=d)%Z.
Proof. intros S E. unfold if_rule. rewrite S. apply charge_left. rewrite charge_pshift,E. reflexivity. Qed.
Lemma charge_if_right {a} (x y:prog a) P Q (r:option (result a)) b : (is_Skip x && is_Skip y)%bool=false ->
charge Q r=Some b -> exists d,charge (if_rule x y P Q) r=Some d /\ (1+b<=d)%Z /\
((is_Skip x || is_Skip y || noret x || noret y)%bool=false -> r=None -> (2+b<=d)%Z).
Proof.
intros S E. unfold if_rule. rewrite S.
destruct (is_Skip x || is_Skip y || noret x || noret y)%bool.
- destruct (charge_right (pshift 1 P) (pshift 1 Q) r (1+b)) as (d & D & le);
[rewrite charge_pshift,E; reflexivity|]. exists d. split; [exact D|split; [exact le|discriminate]].
- destruct (charge_right (pshift 1 P) (pshift 1 (next_plus 1 Q)) r (1+match r with None=>1+b | Some _=>b end)) as (d & D & le);
[rewrite charge_pshift,(charge_next_plus _ _ _ _ E); reflexivity|].
exists d. split; [exact D|]. split; [destruct r; lia|intros _ ->; lia].
Qed.

(** flatten returns exactly this flag. *)
Theorem flatten_noret {a} (p:prog a) : forall t n l cs bs,
FST (SND (flatten t p n l cs bs))=noret p.
Proof.
induction p as [ret dest h Hr Hh|p1 p2 IH1 IH2|c0 r ri p1 p2 IH1 IH2|p IH|p Hp]
using prog_nested_ind; intros t n l cs bs; cbn [flatten noret].
- destruct ret as [[p1 [lr [l1 l2]]]|]; [|reflexivity]. specialize (Hr p1 _ eq_refl).
specialize (Hr false n l cs bs). destruct (flatten false p1 n l cs bs) as [xs [nr1 m1]].
cbn in Hr. destruct h as [[p2 [k1 k2]]|]; [|exact Hr].
specialize (Hh p2 _ eq_refl false n m1 cs bs). destruct (flatten false p2 n m1 cs bs) as [ys [nr2 m2]].
cbn in Hh |- *. rewrite Hr,Hh. reflexivity.
- specialize (IH1 false n l cs bs). destruct (flatten false p1 n l cs bs) as [xs [nr1 m1]].
specialize (IH2 false n m1 cs bs). destruct (flatten false p2 n m1 cs bs) as [ys [nr2 m2]].
cbn in IH1,IH2. subst. destruct t; reflexivity.
- specialize (IH1 false n l cs bs). destruct (flatten false p1 n l cs bs) as [xs [nr1 m1]].
specialize (IH2 false n m1 cs bs). destruct (flatten false p2 n m1 cs bs) as [ys [nr2 m2]].
cbn in IH1,IH2. destruct (is_Skip p1) eqn:S1.
{ apply is_Skip_true in S1. subst p1. cbn [noret]. destruct (is_Skip p2); reflexivity. }
destruct (is_Skip p2) eqn:S2.
{ apply is_Skip_true in S2. subst p2. cbn [noret]. rewrite Bool.andb_false_r. reflexivity. }
subst. destruct (noret p1),(noret p2); reflexivity.
- destruct (flatten false p n (l+2) (l::cs) (l+1::bs)) as [xs [nr1 m1]]. reflexivity.
- destruct p; try reflexivity; contradiction Hp.
Qed.
End Qz63.

Module Qz64.
Import Base Classical.
Import Setoid.
Import arithmetic.
Import list rich_list.
Import extra list_to_set.
Import option pair.
Import combin.
Import words alignment byte.
Import lemmas.
Import pred_set.
Import set_sep.
Import finite_map alist sptree.
Import llist.
Import lprefix_lub.
Import binary_ieee machine_ieee.
Import mlstring.
Import misc.
Import ffi.

Import asm.

Import backend_common labLang.
Import labSem labProps.
Import stack_to_lab.
Import stackLang.


Import stackSem stackProps.


Import wordLang (word_loc, Word, Loc).
Import wordSem (buffer, buffer_flush, buffer_write, mem_load_byte_aux,
mem_store_byte_aux, mem_load_32, mem_store_32, write_bytearray).
Open Scope N_scope.


Import stack_to_labProof.
Open Scope N_scope.
Import Qz4e Qz4f Qz5f Qz60 Qz63.
Import ZArith.
Open Scope N_scope.

Section Blocks.
Context {a : N} {c ffi_t : Type}.
Implicit Types (s : stackSem.state a c ffi_t) (t : labSem.state a c ffi_t).
Ltac ci_norm_in H :=
rewrite ?append_Append, ?append_List, <- ?app_assoc in H; cbn [app] in H.

Ltac ci_split :=
repeat match goal with
| H : code_installed _ (append _) _ |- _ => progress ci_norm_in H
| H : code_installed _ (_ ++ _) _ |- _ =>
let H1 := fresh "Hci" in let H2 := fresh "Hci" in
apply code_installed_append_imp in H; destruct H as [H1 H2]
| H : code_installed _ (_ :: _) _ |- _ =>
let H1 := fresh "Hci" in let H2 := fresh "Hci" in
cbn [code_installed is_Label] in H; rewrite ?not_is_Label_compile_jump in H; cbn beta iota in H;
lazymatch type of H with _ /\ _ => destruct H as [H1 H2] end
| H : code_installed _ [] _ |- _ => clear H
| H : ?A /\ ?B |- _ =>
lazymatch A with
| context [code_installed] => destruct H
| context [asm_fetch_aux] => destruct H
| context [loc_to_pc] => destruct H
end
end.

Ltac lab_cbn :=
cbn [labSem.regs labSem.fp_regs mem mem_domain shared_mem_domain pc labSem.be labSem.ffi
io_regs cc_regs io_fp_regs cc_fp_regs labSem.code labSem.compile labSem.compile_oracle
labSem.code_buffer labSem.clock failed ptr_reg len_reg ptr2_reg len2_reg link_reg
labSem.set_regs labSem.set_fp_regs set_mem set_mem_domain set_shared_mem_domain set_pc
labSem.set_be labSem.set_ffi set_io_regs set_cc_regs set_io_fp_regs set_cc_fp_regs
labSem.set_code labSem.set_compile labSem.set_compile_oracle labSem.set_code_buffer
labSem.set_clock set_failed set_ptr_reg set_len_reg set_ptr2_reg set_len2_reg set_link_reg
upd_pc upd_reg upd_mem upd_fp_reg labSem.dec_clock inc_pc labSem.assert] in *.

Ltac sr_destruct H :=
let Hregs := fresh "Hregs" in let Hfp := fresh "Hfp" in let Hmem := fresh "Hmem" in
let Hmd := fresh "Hmd" in let Hsmd := fresh "Hsmd" in let Hbe := fresh "Hbe" in
let Hffi := fresh "Hffi" in let Hclk := fresh "Hclk" in let Hcode := fresh "Hcode" in
let Hdom := fresh "Hdom" in let Hsok := fresh "Hsok" in let Hfail := fresh "Hfail" in
let Hl1 := fresh "Hl1" in let Hl2 := fresh "Hl2" in let Hl3 := fresh "Hl3" in
let Hl4 := fresh "Hl4" in let Hlsr := fresh "Hlsr" in let Hio := fresh "Hio" in
let Hcc := fresh "Hcc" in let Hal := fresh "Hal" in let Hsal := fresh "Hsal" in
let Hcb := fresh "Hcb" in let Hcomp := fresh "Hcomp" in let Hco := fresh "Hco" in
let Hcos := fresh "Hcos" in let Hus := fresh "Hus" in let Hust := fresh "Hust" in
let Hua := fresh "Hua" in let Hgd := fresh "Hgd" in
destruct H as (Hregs & Hfp & Hmem & Hmd & Hsmd & Hbe & Hffi & Hclk & Hcode & Hdom & Hsok &
Hfail & Hl1 & Hl2 & Hl3 & Hl4 & Hlsr & Hio & Hcc & Hal & Hsal & Hcb & Hcomp &
Hco & Hcos & Hus & Hust & Hua & Hgd).

Ltac sr_split :=
unfold state_rel; lab_cbn; stk_fields;
repeat (match goal with |- _ /\ _ => split end).

Ltac post_split :=
refine (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ _))))))).

Ltac fc_intro :=
let t := fresh "t" in let r := fresh "r" in let s2 := fresh "s2" in let n := fresh "n" in
let l := fresh "l" in let cs := fresh "cs" in let bs := fresh "bs" in let t1 := fresh "t1" in
intros t r s2 n l cs bs t1 He Hr Hs Hca Hci Hev; cbn [fst snd] in *.

Ltac fl_norm H := cbn [flatten FST SND fst snd] in H; rewrite ?append_Append, ?append_List in H.

Ltac len_tac :=
timeout 20 (repeat (progress (rewrite ?LENGTH_FILTER_app; cbn [List.filter is_Label negb LENGTH app];
rewrite ?not_is_Label_compile_jump)); lia).

Ltac ci_at :=
cbn [pc upd_pc set_pc labSem.code FST fst];
match goal with
| |- code_installed ?P ?L ?C =>
match goal with H : code_installed ?Q L C |- _ => replace P with Q by (cbn; lia); exact H end
end.


(** Decide which outcomes a leaf can have. *)
Ltac outcomes :=
let r := fresh "r" in let u := fresh "u" in let E := fresh "E" in
intros r u E ? ?; rewrite evaluate_eqn in E; cbn [evaluate_body] in E;
repeat match type of E with context [match ?x with _=>_ end]=>destruct x end;
injection E as <- <-; try congruence.

Lemma credited_Skip R s : (0<=R)%Z -> credited R (only_next 0) (Skip,s).
Proof.
intros pos. apply (credited_flat R _ 0); [exact pos|apply flat_Skip|]. outcomes.
all: exists 0%Z; (split; [reflexivity|lia]).
Qed.
Lemma credited_Inst R i s : (0<=R)%Z -> credited R (only_next 1) (stackLang.Inst i,s).
Proof.
intros pos. apply (credited_flat R _ 1); [exact pos|apply flat_Inst|]. outcomes.
all: exists 1%Z; (split; [reflexivity|lia]).
Qed.
Lemma credited_LocValue R r l1 l2 s : (0<=R)%Z -> credited R (only_next 1) (stackLang.LocValue r l1 l2,s).
Proof.
intros pos. apply (credited_flat R _ 1); [exact pos|apply flat_LocValue|]. outcomes.
all: exists 1%Z; (split; [reflexivity|lia]).
Qed.
Lemma credited_CodeBufferWrite R r1 r2 s : (0<=R)%Z -> credited R (only_next 1) (CodeBufferWrite r1 r2,s).
Proof.
intros pos. apply (credited_flat R _ 1); [exact pos|apply flat_CodeBufferWrite|]. outcomes.
all: exists 1%Z; (split; [reflexivity|lia]).
Qed.
Lemma credited_FFI R i p1 l1 p2 l2 ret s : (0<=R)%Z -> credited R (mk_price (Some 2%Z) None None (Some 2%Z) [] []) (FFI i p1 l1 p2 l2 ret,s).
Proof.
intros pos. apply (credited_flat R _ 2); [exact pos|apply flat_FFI|]. outcomes.
all: exists 2%Z; (split; [reflexivity|lia]).
Qed.
Lemma credited_Halt R v s : (0<=R)%Z -> credited R (only_halt 1) (stackLang.Halt v,s).
Proof.
intros pos. apply (credited_flat R _ 1); [exact pos|apply flat_Halt|]. outcomes.
all: exists 1%Z; (split; [reflexivity|lia]).
Qed.
Lemma credited_Return R v s : (0<=R)%Z -> credited R (only_return 1) (Return v,s).
Proof.
intros pos. apply (credited_flat R _ 1); [exact pos|apply flat_Return|]. outcomes.
all: exists 1%Z; (split; [reflexivity|lia]).
Qed.
Lemma credited_Raise R v s : (0<=R)%Z -> credited R (only_raise 1) (Raise v,s).
Proof.
intros pos. apply (credited_flat R _ 1); [exact pos|apply flat_Raise|]. outcomes.
all: exists 1%Z; (split; [reflexivity|lia]).
Qed.
Lemma credited_Break R k s : (0<=R)%Z -> credited R (only_break k 1) (stackLang.Break k,s).
Proof.
intros pos. apply (credited_flat R _ 1); [exact pos|apply flat_Break|]. outcomes.
all: exists 1%Z; (split; [apply level_at_same|lia]).
Qed.
Lemma credited_Continue R k s : (0<=R)%Z -> credited R (only_continue k 0) (stackLang.Continue k,s).
Proof.
intros pos. apply (credited_flat R _ 0); [exact pos|apply flat_Continue|]. outcomes.
all: exists 0%Z; (split; [apply level_at_same|lia]).
Qed.

(** The clock tick itself pays for the Lab instruction and leaves R. *)
Lemma credited_Tick R s : credited R (only_next (-R)) (Tick,s).
Proof.
intros t r s2 n l cs bs t1 He Hr Hto Hs Hca Hci Hev; cbn [fst snd] in *.
rewrite evaluate_eqn in He. cbn [evaluate_body] in He.
fl_norm Hci. ci_split. pose proof (sr_clock _ _ Hs) as Hc. pose proof (sr_failed _ _ Hs) as Hf.
destruct (clock s =? 0) eqn:Ec; injection He as <- <-; [congruence|].
apply N.eqb_neq in Ec. exists (-R)%Z, 0, (inc_pc (labSem.dec_clock t1)). split; [reflexivity|].
split; [unfold spent; cbn [clock dec_clock set_clock]; replace (Z.of_N (clock s)-Z.of_N (clock s-1))%Z with 1%Z by lia; lia|].
split; [intros nz; exfalso; apply nz; reflexivity|]. unfold fc_post.
cbn [halt_view OPTION_MAP]. post_split; try reflexivity; try apply isPREFIX_REFL.
- intros ck1. rewrite (lev_inst _ asm.Skip [] 0); [|cbn; lia|eassumption].
cbn [asm_inst failed labSem.set_clock]. rewrite Hf. rewrite linc_pc_clock.
change (labSem.set_clock (labSem.clock (inc_pc (labSem.dec_clock t1)) + ck1) (inc_pc (labSem.dec_clock t1)))
with (labSem.set_clock (labSem.clock t1 - 1 + ck1) (inc_pc t1)).
f_equal. f_equal. lia.
- split; [cbn; lia|]. apply (state_rel_with_pc (pc t1 + 1)), state_rel_dec_clock, Hs.
Qed.

(** A shared memory access that returns ticks the clock once. *)
Lemma credited_ShMemOp R op r0 ad0 s : (0<=R)%Z ->
credited R (mk_price (Some (-R)%Z) None None (Some 0%Z) [] []) (ShMemOp op r0 ad0,s).
Proof.
intros pos t r s2 n l cs bs t1 He Hr Hto Hs Hca Hci Hev; cbn [fst snd] in *.
pose proof (evaluate_clock _ _ _ _ He) as less. destruct ad0 as [ad w]. rewrite evaluate_eqn in He. cbn [evaluate_body] in He.
rewrite word_exp_addr in He.
destruct (FLOOKUP (regs s) ad) as [[v|]|] eqn:Ead; try (injection He as <- <-; congruence).
fl_norm Hci. ci_split. pose proof (sr_clock _ _ Hs) as Hc.
destruct (clock s =? 0) eqn:Ec0; [injection He as <- <-; congruence|].
apply N.eqb_neq in Ec0. pose proof (shm_sim op r0 ad w v s t1 r s2 Hs Ead He Hr) as Hok.
unfold shm_ok in Hok. destruct r as [x|].
- destruct x; try contradiction. destruct Hok as [Hsh Hf].
exists 0%Z, 0, t1. split; [reflexivity|]. split; [unfold spent; nia|]. split; [intros _; lia|]. cbn [fc_post halt_view]. split.
+ rewrite N.add_0_r, lset_clock_same. rewrite (lev_shm _ op r0 (Addr ad w) [] 0); [|lia|eassumption].
rewrite Hsh. reflexivity.
+ rewrite Hf. sr_destruct Hs. exact Hffi.
- destruct Hok as (f & l' & t' & Hsh & Hsr & Hpc & Hcd & Hck & R1 & R2 & R3 & R4 & R5).
assert (Hc2 : labSem.clock t'=clock s2) by exact (sr_clock _ _ Hsr).
exists (-R)%Z, 0, (set_io_fp_regs (shift_seq 1 (io_fp_regs t')) (set_io_regs (shift_seq 1 (io_regs t')) t')).
split; [reflexivity|]. split; [unfold spent; replace (Z.of_N (clock s)-Z.of_N (clock s2))%Z with 1%Z by lia; lia|].
split; [intros bad; contradiction bad; reflexivity|].
cbn [fc_post halt_view OPTION_MAP]. post_split; try assumption.
+ intros ck1. rewrite (lev_shm _ op r0 (Addr ad w) [] 0); [|cbn; lia|eassumption].
rewrite share_mem_op_set_clock, Hsh. cbn beta iota. rewrite lset_io_clock.
cbn [io_fp_regs io_regs labSem.set_clock].
change (labSem.clock (set_io_fp_regs (shift_seq 1 (io_fp_regs t')) (set_io_regs (shift_seq 1 (io_regs t')) t')))
with (labSem.clock t').
f_equal. f_equal. lia.
+ cbn. rewrite Hcd. apply isPREFIX_REFL.
+ split; [|exact Hsr]. cbn [pc set_io_fp_regs set_io_regs]. rewrite Hpc. cbn. lia.
Qed.

Definition leaf (p:prog a) : bool := match p with
| Skip | stackLang.Inst _ | stackLang.LocValue _ _ _ | CodeBufferWrite _ _ | Tick | ShMemOp _ _ _
| FFI _ _ _ _ _ _ | stackLang.Halt _ | Return _ | Raise _ | stackLang.Break _ | stackLang.Continue _=>true
| _=>false end.
Theorem credited_leaf R T p P s : (0<=R)%Z -> leaf p=true -> cost R T p=Some P -> credited R P (p,s).
Proof.
intros pos L E. destruct p; cbn [leaf] in L; try discriminate L; cbn [cost] in E; injection E as <-;
first [apply credited_Skip|apply credited_Inst|apply credited_LocValue|apply credited_CodeBufferWrite
|apply credited_Tick|apply credited_ShMemOp|apply credited_FFI|apply credited_Halt|apply credited_Return
|apply credited_Raise|apply credited_Break|apply credited_Continue]; exact pos.
Qed.
End Blocks.
End Qz64.

Module Qz65.
Import Base Classical.
Import Setoid.
Import arithmetic.
Import list rich_list.
Import extra list_to_set.
Import option pair.
Import combin.
Import words alignment byte.
Import lemmas.
Import pred_set.
Import set_sep.
Import finite_map alist sptree.
Import llist.
Import lprefix_lub.
Import binary_ieee machine_ieee.
Import mlstring.
Import misc.
Import ffi.

Import asm.

Import backend_common labLang.
Import labSem labProps.
Import stack_to_lab.
Import stackLang.


Import stackSem stackProps.


Import wordLang (word_loc, Word, Loc).
Import wordSem (buffer, buffer_flush, buffer_write, mem_load_byte_aux,
mem_store_byte_aux, mem_load_32, mem_store_32, write_bytearray).
Open Scope N_scope.


Import stack_to_labProof.
Open Scope N_scope.
Import Qz4e Qz4f Qz5f Qz60 Qz63.
Import ZArith.
Open Scope N_scope.

Section Sequence.
Context {a : N} {c ffi_t : Type}.
Implicit Types (s : stackSem.state a c ffi_t) (t : labSem.state a c ffi_t).
Ltac ci_norm_in H :=
rewrite ?append_Append, ?append_List, <- ?app_assoc in H; cbn [app] in H.

Ltac ci_split :=
repeat match goal with
| H : code_installed _ (append _) _ |- _ => progress ci_norm_in H
| H : code_installed _ (_ ++ _) _ |- _ =>
let H1 := fresh "Hci" in let H2 := fresh "Hci" in
apply code_installed_append_imp in H; destruct H as [H1 H2]
| H : code_installed _ (_ :: _) _ |- _ =>
let H1 := fresh "Hci" in let H2 := fresh "Hci" in
cbn [code_installed is_Label] in H; rewrite ?not_is_Label_compile_jump in H; cbn beta iota in H;
lazymatch type of H with _ /\ _ => destruct H as [H1 H2] end
| H : code_installed _ [] _ |- _ => clear H
| H : ?A /\ ?B |- _ =>
lazymatch A with
| context [code_installed] => destruct H
| context [asm_fetch_aux] => destruct H
| context [loc_to_pc] => destruct H
end
end.

Ltac lab_cbn :=
cbn [labSem.regs labSem.fp_regs mem mem_domain shared_mem_domain pc labSem.be labSem.ffi
io_regs cc_regs io_fp_regs cc_fp_regs labSem.code labSem.compile labSem.compile_oracle
labSem.code_buffer labSem.clock failed ptr_reg len_reg ptr2_reg len2_reg link_reg
labSem.set_regs labSem.set_fp_regs set_mem set_mem_domain set_shared_mem_domain set_pc
labSem.set_be labSem.set_ffi set_io_regs set_cc_regs set_io_fp_regs set_cc_fp_regs
labSem.set_code labSem.set_compile labSem.set_compile_oracle labSem.set_code_buffer
labSem.set_clock set_failed set_ptr_reg set_len_reg set_ptr2_reg set_len2_reg set_link_reg
upd_pc upd_reg upd_mem upd_fp_reg labSem.dec_clock inc_pc labSem.assert] in *.

Ltac sr_destruct H :=
let Hregs := fresh "Hregs" in let Hfp := fresh "Hfp" in let Hmem := fresh "Hmem" in
let Hmd := fresh "Hmd" in let Hsmd := fresh "Hsmd" in let Hbe := fresh "Hbe" in
let Hffi := fresh "Hffi" in let Hclk := fresh "Hclk" in let Hcode := fresh "Hcode" in
let Hdom := fresh "Hdom" in let Hsok := fresh "Hsok" in let Hfail := fresh "Hfail" in
let Hl1 := fresh "Hl1" in let Hl2 := fresh "Hl2" in let Hl3 := fresh "Hl3" in
let Hl4 := fresh "Hl4" in let Hlsr := fresh "Hlsr" in let Hio := fresh "Hio" in
let Hcc := fresh "Hcc" in let Hal := fresh "Hal" in let Hsal := fresh "Hsal" in
let Hcb := fresh "Hcb" in let Hcomp := fresh "Hcomp" in let Hco := fresh "Hco" in
let Hcos := fresh "Hcos" in let Hus := fresh "Hus" in let Hust := fresh "Hust" in
let Hua := fresh "Hua" in let Hgd := fresh "Hgd" in
destruct H as (Hregs & Hfp & Hmem & Hmd & Hsmd & Hbe & Hffi & Hclk & Hcode & Hdom & Hsok &
Hfail & Hl1 & Hl2 & Hl3 & Hl4 & Hlsr & Hio & Hcc & Hal & Hsal & Hcb & Hcomp &
Hco & Hcos & Hus & Hust & Hua & Hgd).

Ltac sr_split :=
unfold state_rel; lab_cbn; stk_fields;
repeat (match goal with |- _ /\ _ => split end).

Ltac post_split :=
refine (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ _))))))).

Ltac fc_intro :=
let t := fresh "t" in let r := fresh "r" in let s2 := fresh "s2" in let n := fresh "n" in
let l := fresh "l" in let cs := fresh "cs" in let bs := fresh "bs" in let t1 := fresh "t1" in
intros t r s2 n l cs bs t1 He Hr Hs Hca Hci Hev; cbn [fst snd] in *.

Ltac fl_norm H := cbn [flatten FST SND fst snd] in H; rewrite ?append_Append, ?append_List in H.

Ltac len_tac :=
timeout 20 (repeat (progress (rewrite ?LENGTH_FILTER_app; cbn [List.filter is_Label negb LENGTH app];
rewrite ?not_is_Label_compile_jump)); lia).

Ltac ci_at :=
cbn [pc upd_pc set_pc labSem.code FST fst];
match goal with
| |- code_installed ?P ?L ?C =>
match goal with H : code_installed ?Q L C |- _ => replace P with Q by (cbn; lia); exact H end
end.

Theorem credited_seq R P Q c1 c2 s : credited R P (c1,s) ->
(forall u, evaluate(c1,s)=(None,u) -> credited R Q (c2,u)) -> credited R (pthen P Q) (Seq c1 c2,s).
Proof.
intros first second. intros t r s2 n l cs bs t1 He Hr Hto Hs Hca Hci Hev; cbn [fst snd] in *.
rewrite evaluate_eqn in He. cbn [evaluate_body] in He.
rewrite fix_clock_evaluate in He.
destruct (evaluate (c1, s)) as [res1 s1] eqn:E1.
cbn [call_args] in Hca. apply Bool.andb_true_iff in Hca as [Hca1 Hca2].
cbn [flatten] in Hci.
destruct (flatten false c1 n l cs bs) as [xs [nr1 m1]] eqn:F1.
destruct (flatten false c2 n m1 cs bs) as [ys [nr2 m2]] eqn:F2.
assert (Hci1 : code_installed (pc t1) (append xs) (labSem.code t1) /\
code_installed (pc t1 + LENGTH (FILTER (negb ∘ is_Label) (append xs))) (append ys) (labSem.code t1) /\
LENGTH (FILTER (negb ∘ is_Label) (append (FST (if t then
(Append (Append xs (List [Label n 1 0])) ys, (nr1 || nr2, m2))
else (Append xs ys, (nr1 || nr2, m2)))))) =
LENGTH (FILTER (negb ∘ is_Label) (append xs)) + LENGTH (FILTER (negb ∘ is_Label) (append ys))).
{ destruct t; cbn [FST fst] in Hci |- *; rewrite ?append_Append, ?append_List in Hci |- *;
rewrite <- ?app_assoc in Hci |- *; cbn [app] in Hci |- *;
apply code_installed_append_imp in Hci as [Hx Hy]; (split; [exact Hx|]);
[cbn [code_installed is_Label] in Hy; destruct Hy as [_ Hy]|];
(split; [exact Hy|]); rewrite LENGTH_FILTER_app; [rewrite LENGTH_FILTER_cons_lab by reflexivity|]; reflexivity. }
destruct Hci1 as (Hx & Hy & Hlen).
destruct res1 as [x|].
- injection He as <- <-.
destruct (first false (SOME x) s1 n l cs bs t1 E1 Hr Hto Hs Hca1 ltac:(cbn [fst snd]; rewrite F1; exact Hx) Hev)
as (b1 & ck & t2 & price1 & B & remain & Hp).
destruct (charge_then_stop P Q x b1 price1) as (d & price & le).
exists d, ck, t2. split; [exact price|]. split; [cbn [snd] in B; lia|]. split; [exact remain|]. cbn [fst snd] in Hp. rewrite F1 in Hp. eapply post_lines; [discriminate|exact Hp].
- destruct (first false NONE s1 n l cs bs t1 E1 ltac:(discriminate) ltac:(discriminate) Hs Hca1 ltac:(cbn [fst snd]; rewrite F1; exact Hx) Hev)
as (b1 & ck & t2 & price1 & B & remain & Hp1).
cbn [fst snd] in Hp1. rewrite F1 in Hp1. cbn [FST fst] in Hp1. pose proof Hp1 as Hp1'.
cbn [fc_post halt_view OPTION_MAP] in Hp1'.
destruct Hp1' as (_ & F1' & F2' & F3' & F4' & F5' & Hpre & Hpc & Hs1).
assert (Hci2 : code_installed (pc t2) (append ys) (labSem.code t2)).
{ rewrite Hpc. exact (code_installed_isPREFIX _ _ _ _ (conj Hy Hpre)). }
assert (Hev2 : EVERY (fun k => IS_SOME (loc_to_pc n k (labSem.code t2))) (cs ++ bs ++ [0])).
{ exact (every_is_some_loc_to_pc_prefix n _ _ _ (conj Hev Hpre)). }
rewrite <- F1', <- F2', <- F3', <- F4', <- F5' in Hca2.
destruct (second s1 eq_refl false r s2 n m1 cs bs t2 He Hr Hto Hs1 Hca2 ltac:(cbn [fst snd]; rewrite F2; exact Hci2) Hev2)
as (b2 & ck' & t3 & price2 & B2 & remain2 & Hp2).
cbn [fst snd] in Hp2. rewrite F2 in Hp2. cbn [FST fst] in Hp2.
destruct (charge_then_next P Q r b1 b2 price1 price2) as (d & price & le).
exists d, (ck + ck'), t3. split; [exact price|]. split; [cbn [snd] in B,B2; unfold spent in *; lia|]. split; [exact remain2|]. eapply post_trans; [exact Hp1|exact Hp2|]. cbn [fst flatten]. rewrite F1, F2. exact Hlen.
Qed.
End Sequence.
End Qz65.

Module Qz66.
Import Base Classical.
Import Setoid.
Import arithmetic.
Import list rich_list.
Import extra list_to_set.
Import option pair.
Import combin.
Import words alignment byte.
Import lemmas.
Import pred_set.
Import set_sep.
Import finite_map alist sptree.
Import llist.
Import lprefix_lub.
Import binary_ieee machine_ieee.
Import mlstring.
Import misc.
Import ffi.

Import asm.

Import backend_common labLang.
Import labSem labProps.
Import stack_to_lab.
Import stackLang.


Import stackSem stackProps.


Import wordLang (word_loc, Word, Loc).
Import wordSem (buffer, buffer_flush, buffer_write, mem_load_byte_aux,
mem_store_byte_aux, mem_load_32, mem_store_32, write_bytearray).
Open Scope N_scope.


Import stack_to_labProof.
Open Scope N_scope.
Import Qz4e Qz4f Qz5f Qz60 Qz63.
Import ZArith.
Open Scope N_scope.

Section Conditional.
Context {a : N} {c ffi_t : Type}.
Implicit Types (s : stackSem.state a c ffi_t) (t : labSem.state a c ffi_t).
Ltac ci_norm_in H :=
rewrite ?append_Append, ?append_List, <- ?app_assoc in H; cbn [app] in H.

Ltac ci_split :=
repeat match goal with
| H : code_installed _ (append _) _ |- _ => progress ci_norm_in H
| H : code_installed _ (_ ++ _) _ |- _ =>
let H1 := fresh "Hci" in let H2 := fresh "Hci" in
apply code_installed_append_imp in H; destruct H as [H1 H2]
| H : code_installed _ (_ :: _) _ |- _ =>
let H1 := fresh "Hci" in let H2 := fresh "Hci" in
cbn [code_installed is_Label] in H; rewrite ?not_is_Label_compile_jump in H; cbn beta iota in H;
lazymatch type of H with _ /\ _ => destruct H as [H1 H2] end
| H : code_installed _ [] _ |- _ => clear H
| H : ?A /\ ?B |- _ =>
lazymatch A with
| context [code_installed] => destruct H
| context [asm_fetch_aux] => destruct H
| context [loc_to_pc] => destruct H
end
end.

Ltac lab_cbn :=
cbn [labSem.regs labSem.fp_regs mem mem_domain shared_mem_domain pc labSem.be labSem.ffi
io_regs cc_regs io_fp_regs cc_fp_regs labSem.code labSem.compile labSem.compile_oracle
labSem.code_buffer labSem.clock failed ptr_reg len_reg ptr2_reg len2_reg link_reg
labSem.set_regs labSem.set_fp_regs set_mem set_mem_domain set_shared_mem_domain set_pc
labSem.set_be labSem.set_ffi set_io_regs set_cc_regs set_io_fp_regs set_cc_fp_regs
labSem.set_code labSem.set_compile labSem.set_compile_oracle labSem.set_code_buffer
labSem.set_clock set_failed set_ptr_reg set_len_reg set_ptr2_reg set_len2_reg set_link_reg
upd_pc upd_reg upd_mem upd_fp_reg labSem.dec_clock inc_pc labSem.assert] in *.

Ltac sr_destruct H :=
let Hregs := fresh "Hregs" in let Hfp := fresh "Hfp" in let Hmem := fresh "Hmem" in
let Hmd := fresh "Hmd" in let Hsmd := fresh "Hsmd" in let Hbe := fresh "Hbe" in
let Hffi := fresh "Hffi" in let Hclk := fresh "Hclk" in let Hcode := fresh "Hcode" in
let Hdom := fresh "Hdom" in let Hsok := fresh "Hsok" in let Hfail := fresh "Hfail" in
let Hl1 := fresh "Hl1" in let Hl2 := fresh "Hl2" in let Hl3 := fresh "Hl3" in
let Hl4 := fresh "Hl4" in let Hlsr := fresh "Hlsr" in let Hio := fresh "Hio" in
let Hcc := fresh "Hcc" in let Hal := fresh "Hal" in let Hsal := fresh "Hsal" in
let Hcb := fresh "Hcb" in let Hcomp := fresh "Hcomp" in let Hco := fresh "Hco" in
let Hcos := fresh "Hcos" in let Hus := fresh "Hus" in let Hust := fresh "Hust" in
let Hua := fresh "Hua" in let Hgd := fresh "Hgd" in
destruct H as (Hregs & Hfp & Hmem & Hmd & Hsmd & Hbe & Hffi & Hclk & Hcode & Hdom & Hsok &
Hfail & Hl1 & Hl2 & Hl3 & Hl4 & Hlsr & Hio & Hcc & Hal & Hsal & Hcb & Hcomp &
Hco & Hcos & Hus & Hust & Hua & Hgd).

Ltac sr_split :=
unfold state_rel; lab_cbn; stk_fields;
repeat (match goal with |- _ /\ _ => split end).

Ltac post_split :=
refine (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ _))))))).

Ltac fc_intro :=
let t := fresh "t" in let r := fresh "r" in let s2 := fresh "s2" in let n := fresh "n" in
let l := fresh "l" in let cs := fresh "cs" in let bs := fresh "bs" in let t1 := fresh "t1" in
intros t r s2 n l cs bs t1 He Hr Hs Hca Hci Hev; cbn [fst snd] in *.

Ltac fl_norm H := cbn [flatten FST SND fst snd] in H; rewrite ?append_Append, ?append_List in H.

Ltac len_tac :=
timeout 20 (repeat (progress (rewrite ?LENGTH_FILTER_app; cbn [List.filter is_Label negb LENGTH app];
rewrite ?not_is_Label_compile_jump)); lia).

Ltac ci_at :=
cbn [pc upd_pc set_pc labSem.code FST fst];
match goal with
| |- code_installed ?P ?L ?C =>
match goal with H : code_installed ?Q L C |- _ => replace P with Q by (cbn; lia); exact H end
end.

Lemma skip_price R P p s t1 n cs bs : credited R P (p,s) -> state_rel s t1 ->
EVERY (fun k => IS_SOME (loc_to_pc n k (labSem.code t1))) (cs ++ bs ++ [0]) ->
is_Skip p=true -> exists e,p_next P=Some e /\ (0<=e)%Z.
Proof.
intros H Hs Hev S. apply is_Skip_true in S. subst p.
destruct (H false None s n 0 cs bs t1 (evaluate_Skip s) ltac:(discriminate) ltac:(discriminate) Hs eq_refl Logic.I Hev)
as (e & ck & t2 & E & le & _). exists e. split; [exact E|]. unfold spent in le. cbn [snd] in le. lia.
Qed.

Theorem credited_if R P Q cmp r1 ri c1 c2 s : credited R P (c1,s) -> credited R Q (c2,s) ->
credited R (if_rule c1 c2 P Q) (If cmp r1 ri c1 c2,s).
Proof.
intros first second. intros t r s2 n l cs bs t1 He Hr Hto Hs Hca Hci Hev; cbn [fst snd] in *.
rewrite evaluate_eqn in He. cbn [evaluate_body] in He.
destruct (get_var r1 s) as [x|] eqn:Ex; [|injection He as <- <-; congruence].
destruct (get_var_imm ri s) as [y|] eqn:Ey; [|injection He as <- <-; congruence].
destruct (wordSem.word_cmp cmp x y) as [b|] eqn:Eb; [|injection He as <- <-; congruence].
assert (Rx : read_reg r1 t1 = x) by (unfold get_var in Ex; exact (sr_regs _ _ _ _ Hs Ex)).
assert (Ry : reg_imm ri t1 = y) by exact (state_rel_get_var_imm _ _ _ _ (conj Hs Ey)).
assert (Ecmp : wordSem.word_cmp cmp (read_reg r1 t1) (reg_imm ri t1) = SOME b) by (rewrite Rx, Ry; exact Eb).
assert (Encmp : wordSem.word_cmp (negate cmp) (read_reg r1 t1) (reg_imm ri t1) = SOME (negb b))
by (rewrite word_cmp_negate, Ecmp; reflexivity).
cbn [call_args] in Hca. apply Bool.andb_true_iff in Hca as [Hca1 Hca2].
cbn [fst flatten] in Hci |- *.
destruct (flatten false c1 n l cs bs) as [xs [nr1 m1]] eqn:F1.
destruct (flatten false c2 n m1 cs bs) as [ys [nr2 m2]] eqn:F2.
pose proof (flatten_noret c1 false n l cs bs) as flag1. rewrite F1 in flag1. cbn [FST SND fst snd] in flag1.
pose proof (flatten_noret c2 false n m1 cs bs) as flag2. rewrite F2 in flag2. cbn [FST SND fst snd] in flag2.
pose proof (skip_price R P c1 s t1 n cs bs first Hs Hev) as skip1.
pose proof (skip_price R Q c2 s t1 n cs bs second Hs Hev) as skip2.
assert (IH1 : forall t1', state_rel s t1' -> link_reg t1' = link_reg t1 -> len_reg t1' = len_reg t1 ->
ptr_reg t1' = ptr_reg t1 -> len2_reg t1' = len2_reg t1 -> ptr2_reg t1' = ptr2_reg t1 ->
code_installed (pc t1') (append xs) (labSem.code t1') ->
EVERY (fun k => IS_SOME (loc_to_pc n k (labSem.code t1'))) (cs ++ bs ++ [0]) ->
evaluate (c1, s) = (r, s2) ->
exists d ck t2, ((is_Skip c1 && is_Skip c2)%bool=false -> charge (if_rule c1 c2 P Q) r=Some d) /\ (1+Z.of_N ck<=d+R*spent s s2)%Z /\ (halt_view r <> None -> clock s2 <= labSem.clock t2) /\ fc_post r s2 t1' t2 ck (append xs) n cs bs).
{ intros t1' Hs' L1 L2 L3 L4 L5 Hc' Hv' Hev1.
destruct (first false r s2 n l cs bs t1' Hev1 Hr Hto Hs'
ltac:(cbn [fst]; rewrite L1, L2, L3, L4, L5; exact Hca1)
ltac:(cbn [fst]; rewrite F1; exact Hc') Hv') as (e & ck & t2 & price & bound & remaining & Hp).
cbn [fst] in Hp. cbn [snd] in bound. rewrite F1 in Hp.
destruct (is_Skip c1 && is_Skip c2)%bool eqn:both.
{ exists (1+e)%Z,ck,t2. split; [discriminate|]. split; [lia|]. auto. }
destruct (charge_if_left c1 c2 P Q r e both price) as (d & D & le).
exists d,ck,t2. split; [auto|]. split; [lia|]. auto. }
assert (IH2 : forall t1', state_rel s t1' -> link_reg t1' = link_reg t1 -> len_reg t1' = len_reg t1 ->
ptr_reg t1' = ptr_reg t1 -> len2_reg t1' = len2_reg t1 -> ptr2_reg t1' = ptr2_reg t1 ->
code_installed (pc t1') (append ys) (labSem.code t1') ->
EVERY (fun k => IS_SOME (loc_to_pc n k (labSem.code t1'))) (cs ++ bs ++ [0]) ->
evaluate (c2, s) = (r, s2) ->
exists d ck t2, ((is_Skip c1 && is_Skip c2)%bool=false -> charge (if_rule c1 c2 P Q) r=Some d) /\ (1+Z.of_N ck<=d+R*spent s s2)%Z /\
((is_Skip c1 || is_Skip c2 || noret c1 || noret c2)%bool=false -> r=None -> (2+Z.of_N ck<=d+R*spent s s2)%Z) /\ (halt_view r <> None -> clock s2 <= labSem.clock t2) /\ fc_post r s2 t1' t2 ck (append ys) n cs bs).
{ intros t1' Hs' L1 L2 L3 L4 L5 Hc' Hv' Hev1.
destruct (second false r s2 n m1 cs bs t1' Hev1 Hr Hto Hs'
ltac:(cbn [fst]; rewrite L1, L2, L3, L4, L5; exact Hca2)
ltac:(cbn [fst]; rewrite F2; exact Hc') Hv') as (e & ck & t2 & price & bound & remaining & Hp).
cbn [fst] in Hp. cbn [snd] in bound. rewrite F2 in Hp.
destruct (is_Skip c1 && is_Skip c2)%bool eqn:both.
{ exists (1+e)%Z,ck,t2. split; [discriminate|]. split; [lia|].
split; [apply Bool.andb_true_iff in both as [-> _]; discriminate|]. auto. }
destruct (charge_if_right c1 c2 P Q r e both price) as (d & D & le & more).
exists d,ck,t2. split; [auto|]. split; [lia|]. split; [intros X Y; specialize (more X Y); lia|]. auto. }
clear first second.
destruct (is_Skip c1) eqn:S1, (is_Skip c2) eqn:S2; cbn [andb FST fst] in Hci |- *.
- (* both Skip *)
apply is_Skip_true in S1, S2; subst c1 c2.
destruct b; rewrite evaluate_Skip in He; injection He as <- <-.
all: destruct (skip1 eq_refl) as (e1 & X1 & Y1), (skip2 eq_refl) as (e2 & X2 & Y2).
all: exists (Z.max e1 e2), 0, t1; split; [cbn; rewrite X1, X2; reflexivity|]; split; [unfold spent; lia|]; split; [intros bad; contradiction bad; reflexivity|]; rewrite append_List; exact (post_refl _ _ _ _ _ Hs).
- (* c1 = Skip *)
apply is_Skip_true in S1; subst c1.
rewrite ?append_Append, ?append_List in Hci |- *. rewrite <- ?app_assoc in Hci |- *. cbn [app] in Hci |- *.
ci_split. destruct b.
+ rewrite evaluate_Skip in He; injection He as <- <-.
destruct (skip1 eq_refl) as (e & X & Y).
destruct (charge_if_left (a:=a) Skip c2 P Q None e S2 X) as (d & D & le).
exists d, (1 + 0), (upd_pc (pc t1 + 1 + LENGTH (FILTER (negb ∘ is_Label) (append ys))) t1). split; [exact D|]. split; [unfold spent; lia|]. split; [intros bad; contradiction bad; reflexivity|].
eapply post_jump_sub.
* eapply jc_taken; [eassumption|exact Ecmp|]. eassumption.
* apply post_refl, state_rel_with_pc, Hs.
* len_tac.
+ destruct (IH2 (upd_pc (pc t1 + 1) t1) (state_rel_with_pc _ _ _ Hs)
eq_refl eq_refl eq_refl eq_refl eq_refl ltac:(ci_at) Hev He) as (d & ck & t2 & price & bound & more & remaining & Hp).
exists d, (1 + ck), t2. split; [apply price; first [reflexivity|assumption|rewrite ?S1,?S2; reflexivity]|]. split; [lia|]. split; [exact remaining|]. eapply post_jump_sub.
* eapply jc_not_taken; [eassumption|exact Ecmp].
* exact Hp.
* cbn [pc upd_pc set_pc]. len_tac.
- (* c2 = Skip *)
apply is_Skip_true in S2; subst c2.
rewrite ?append_Append, ?append_List in Hci |- *. rewrite <- ?app_assoc in Hci |- *. cbn [app] in Hci |- *.
ci_split. destruct b.
+ destruct (IH1 (upd_pc (pc t1 + 1) t1) (state_rel_with_pc _ _ _ Hs)
eq_refl eq_refl eq_refl eq_refl eq_refl ltac:(ci_at) Hev He) as (d & ck & t2 & price & bound & remaining & Hp).
exists d, (1 + ck), t2. split; [apply price; first [reflexivity|assumption|rewrite ?S1,?S2; reflexivity]|]. split; [lia|]. split; [exact remaining|]. eapply post_jump_sub.
* eapply jc_not_taken; [eassumption|exact Encmp].
* exact Hp.
* cbn [pc upd_pc set_pc]. len_tac.
+ rewrite evaluate_Skip in He; injection He as <- <-.
destruct (skip2 eq_refl) as (e & X & Y).
destruct (charge_if_right (a:=a) c1 Skip P Q None e ltac:(rewrite S1; reflexivity) X) as (d & D & le & _).
exists d, (1 + 0), (upd_pc (pc t1 + 1 + LENGTH (FILTER (negb ∘ is_Label) (append xs))) t1). split; [exact D|]. split; [unfold spent; lia|]. split; [intros bad; contradiction bad; reflexivity|].
eapply post_jump_sub.
* eapply jc_taken; [eassumption|exact Encmp|]. eassumption.
* apply post_refl, state_rel_with_pc, Hs.
* len_tac.
- (* neither is Skip *)
pose proof (@no_ret_correct a c ffi_t false c1 n l cs bs) as NR1. rewrite F1 in NR1. cbn [FST SND fst snd] in NR1.
pose proof (@no_ret_correct a c ffi_t false c2 n m1 cs bs) as NR2. rewrite F2 in NR2. cbn [FST SND fst snd] in NR2.
destruct nr1; [|destruct nr2]; cbn [FST fst] in Hci |- *;
rewrite ?append_Append, ?append_List in Hci |- *; rewrite <- ?app_assoc in Hci |- *; cbn [app] in Hci |- *;
ci_split.
+ (* nr1 *) destruct b.
* assert (Hrn : r <> NONE) by (intros ->; specialize (NR1 eq_refl s); rewrite He in NR1; discriminate).
destruct (IH1 (upd_pc (pc t1 + 1) t1) (state_rel_with_pc _ _ _ Hs)
eq_refl eq_refl eq_refl eq_refl eq_refl ltac:(ci_at) Hev He) as (d & ck & t2 & price & bound & remaining & Hp).
exists d, (1 + ck), t2. split; [apply price; first [reflexivity|assumption|rewrite ?S1,?S2; reflexivity]|]. split; [lia|]. split; [exact remaining|]. eapply post_jump_sub.
-- eapply jc_not_taken; [eassumption|exact Encmp].
-- apply (post_lines _ _ _ _ _ (append xs) (append xs ++ Label n m2 0 :: append ys)); [exact Hrn|exact Hp].
-- cbn [pc upd_pc set_pc]. len_tac.
* destruct (IH2 (upd_pc (pc t1 + 1 + LENGTH (FILTER (negb ∘ is_Label) (append xs))) t1)
(state_rel_with_pc _ _ _ Hs)
eq_refl eq_refl eq_refl eq_refl eq_refl ltac:(ci_at) Hev He) as (d & ck & t2 & price & bound & more & remaining & Hp).
exists d, (1 + ck), t2. split; [apply price; first [reflexivity|assumption|rewrite ?S1,?S2; reflexivity]|]. split; [lia|]. split; [exact remaining|]. eapply post_jump_sub.
-- eapply jc_taken; [eassumption|exact Encmp|]. eassumption.
-- exact Hp.
-- len_tac.
+ (* nr2 *) destruct b.
* destruct (IH1 (upd_pc (pc t1 + 1 + LENGTH (FILTER (negb ∘ is_Label) (append ys))) t1)
(state_rel_with_pc _ _ _ Hs)
eq_refl eq_refl eq_refl eq_refl eq_refl ltac:(ci_at) Hev He) as (d & ck & t2 & price & bound & remaining & Hp).
exists d, (1 + ck), t2. split; [apply price; first [reflexivity|assumption|rewrite ?S1,?S2; reflexivity]|]. split; [lia|]. split; [exact remaining|]. eapply post_jump_sub.
-- eapply jc_taken; [eassumption|exact Ecmp|]. eassumption.
-- exact Hp.
-- len_tac.
* assert (Hrn : r <> NONE) by (intros ->; specialize (NR2 eq_refl s); rewrite He in NR2; discriminate).
destruct (IH2 (upd_pc (pc t1 + 1) t1) (state_rel_with_pc _ _ _ Hs)
eq_refl eq_refl eq_refl eq_refl eq_refl ltac:(ci_at) Hev He) as (d & ck & t2 & price & bound & more & remaining & Hp).
exists d, (1 + ck), t2. split; [apply price; first [reflexivity|assumption|rewrite ?S1,?S2; reflexivity]|]. split; [lia|]. split; [exact remaining|]. eapply post_jump_sub.
-- eapply jc_not_taken; [eassumption|exact Ecmp].
-- apply (post_lines _ _ _ _ _ (append ys) (append ys ++ Label n m2 0 :: append xs)); [exact Hrn|exact Hp].
-- cbn [pc upd_pc set_pc]. len_tac.
+ (* general *) destruct b.
* destruct (IH1 (upd_pc (pc t1 + 1 + LENGTH (FILTER (negb ∘ is_Label) (append ys)) + 1) t1)
(state_rel_with_pc _ _ _ Hs)
eq_refl eq_refl eq_refl eq_refl eq_refl ltac:(ci_at) Hev He) as (d & ck & t2 & price & bound & remaining & Hp).
exists d, (1 + ck), t2. split; [apply price; first [reflexivity|assumption|rewrite ?S1,?S2; reflexivity]|]. split; [lia|]. split; [exact remaining|]. eapply post_jump_sub.
-- eapply jc_taken; [eassumption|exact Ecmp|]. eassumption.
-- exact Hp.
-- len_tac.
* destruct (IH2 (upd_pc (pc t1 + 1) t1) (state_rel_with_pc _ _ _ Hs)
eq_refl eq_refl eq_refl eq_refl eq_refl ltac:(ci_at) Hev He) as (d & ck & t2 & price & bound & more & remaining & Hp).
destruct r as [r'|].
-- exists d, (1 + ck), t2. split; [apply price; first [reflexivity|assumption|rewrite ?S1,?S2; reflexivity]|]. split; [lia|]. split; [exact remaining|]. eapply post_jump_sub.
++ eapply jc_not_taken; [eassumption|exact Ecmp].
++ apply (post_lines _ _ _ _ _ (append ys) (append ys ++ LabAsm (Jump (Lab n (m2 + 1))) (n2w 0) [] 0 ::
Label n m2 0 :: append xs ++ [Label n (m2 + 1) 0])); [discriminate|exact Hp].
++ cbn [pc upd_pc set_pc]. len_tac.
-- pose proof Hp as Hp'. cbn [fc_post halt_view OPTION_MAP] in Hp'.
destruct Hp' as (_ & _ & _ & _ & _ & _ & Hpre & Hpc & Hs2).
cbn [pc upd_pc set_pc] in Hpc. cbn [labSem.code upd_pc set_pc] in Hpre.
match goal with
| Hj : asm_fetch_aux _ _ = SOME (LabAsm (Jump (Lab n (m2 + 1))) _ _ _),
Hl : loc_to_pc n (m2 + 1) _ = SOME ?E |- _ =>
pose proof (afa_isPREFIX _ _ _ _ (conj Hj Hpre)) as Hj';
pose proof (loc_to_pc_isPREFIX _ _ _ _ _ (conj Hl Hpre)) as Hl';
exists d, (1 + (ck + (1 + 0))), (upd_pc E t2)
end.
split; [apply price; reflexivity|]. split; [specialize (more ltac:(rewrite <- flag1, <- flag2; reflexivity) eq_refl); lia|]. split; [intros bad; contradiction bad; reflexivity|].
set (JT := LabAsm (Jump (Lab n (m2 + 1))) (n2w 0) [] 0 :: Label n m2 0 ::
append xs ++ [Label n (m2 + 1) 0]).
eapply (post_jump_sub _ _ _ _ _ _ (append ys ++ JT)).
++ eapply jc_not_taken; [eassumption|exact Ecmp].
++ eapply (post_trans _ _ _ _ _ _ _ _ (append ys) JT (append ys ++ JT)); [exact Hp| |].
** eapply (post_jump_sub _ _ _ _ _ _ [] JT).
--- eapply jump_taken; [|exact Hl']. unfold asm_fetch. rewrite Hpc. exact Hj'.
--- apply post_refl, state_rel_with_pc, Hs2.
--- rewrite Hpc. subst JT. len_tac.
** rewrite LENGTH_FILTER_app. reflexivity.
++ subst JT. cbn [pc upd_pc set_pc]. len_tac.
Qed.


End Conditional.
End Qz66.

Module Qz67.
Import Base Classical.
Import Setoid.
Import arithmetic.
Import list rich_list.
Import extra list_to_set.
Import option pair.
Import combin.
Import words alignment byte.
Import lemmas.
Import pred_set.
Import set_sep.
Import finite_map alist sptree.
Import llist.
Import lprefix_lub.
Import binary_ieee machine_ieee.
Import mlstring.
Import misc.
Import ffi.

Import asm.

Import backend_common labLang.
Import labSem labProps.
Import stack_to_lab.
Import stackLang.


Import stackSem stackProps.


Import wordLang (word_loc, Word, Loc).
Import wordSem (buffer, buffer_flush, buffer_write, mem_load_byte_aux,
mem_store_byte_aux, mem_load_32, mem_store_32, write_bytearray).
Open Scope N_scope.


Import stack_to_labProof.
Open Scope N_scope.
Import Qz4e Qz4f.
Import ZArith.
Import Qz60.
Import Qz5f.
Section CreditedLoop.
Context {a : N} {c ffi_t : Type}.
Implicit Types (s : stackSem.state a c ffi_t) (t : labSem.state a c ffi_t).
Ltac ci_norm_in H :=
rewrite ?append_Append, ?append_List, <- ?app_assoc in H; cbn [app] in H.

Ltac ci_split :=
repeat match goal with
| H : code_installed _ (append _) _ |- _ => progress ci_norm_in H
| H : code_installed _ (_ ++ _) _ |- _ =>
let H1 := fresh "Hci" in let H2 := fresh "Hci" in
apply code_installed_append_imp in H; destruct H as [H1 H2]
| H : code_installed _ (_ :: _) _ |- _ =>
let H1 := fresh "Hci" in let H2 := fresh "Hci" in
cbn [code_installed is_Label] in H; rewrite ?not_is_Label_compile_jump in H; cbn beta iota in H;
lazymatch type of H with _ /\ _ => destruct H as [H1 H2] end
| H : code_installed _ [] _ |- _ => clear H
| H : ?A /\ ?B |- _ =>
lazymatch A with
| context [code_installed] => destruct H
| context [asm_fetch_aux] => destruct H
| context [loc_to_pc] => destruct H
end
end.

Ltac lab_cbn :=
cbn [labSem.regs labSem.fp_regs mem mem_domain shared_mem_domain pc labSem.be labSem.ffi
io_regs cc_regs io_fp_regs cc_fp_regs labSem.code labSem.compile labSem.compile_oracle
labSem.code_buffer labSem.clock failed ptr_reg len_reg ptr2_reg len2_reg link_reg
labSem.set_regs labSem.set_fp_regs set_mem set_mem_domain set_shared_mem_domain set_pc
labSem.set_be labSem.set_ffi set_io_regs set_cc_regs set_io_fp_regs set_cc_fp_regs
labSem.set_code labSem.set_compile labSem.set_compile_oracle labSem.set_code_buffer
labSem.set_clock set_failed set_ptr_reg set_len_reg set_ptr2_reg set_len2_reg set_link_reg
upd_pc upd_reg upd_mem upd_fp_reg labSem.dec_clock inc_pc labSem.assert] in *.

Ltac sr_destruct H :=
let Hregs := fresh "Hregs" in let Hfp := fresh "Hfp" in let Hmem := fresh "Hmem" in
let Hmd := fresh "Hmd" in let Hsmd := fresh "Hsmd" in let Hbe := fresh "Hbe" in
let Hffi := fresh "Hffi" in let Hclk := fresh "Hclk" in let Hcode := fresh "Hcode" in
let Hdom := fresh "Hdom" in let Hsok := fresh "Hsok" in let Hfail := fresh "Hfail" in
let Hl1 := fresh "Hl1" in let Hl2 := fresh "Hl2" in let Hl3 := fresh "Hl3" in
let Hl4 := fresh "Hl4" in let Hlsr := fresh "Hlsr" in let Hio := fresh "Hio" in
let Hcc := fresh "Hcc" in let Hal := fresh "Hal" in let Hsal := fresh "Hsal" in
let Hcb := fresh "Hcb" in let Hcomp := fresh "Hcomp" in let Hco := fresh "Hco" in
let Hcos := fresh "Hcos" in let Hus := fresh "Hus" in let Hust := fresh "Hust" in
let Hua := fresh "Hua" in let Hgd := fresh "Hgd" in
destruct H as (Hregs & Hfp & Hmem & Hmd & Hsmd & Hbe & Hffi & Hclk & Hcode & Hdom & Hsok &
Hfail & Hl1 & Hl2 & Hl3 & Hl4 & Hlsr & Hio & Hcc & Hal & Hsal & Hcb & Hcomp &
Hco & Hcos & Hus & Hust & Hua & Hgd).

Ltac sr_split :=
unfold state_rel; lab_cbn; stk_fields;
repeat (match goal with |- _ /\ _ => split end).

Ltac post_split :=
refine (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ _))))))).

Ltac fc_intro :=
let t := fresh "t" in let r := fresh "r" in let s2 := fresh "s2" in let n := fresh "n" in
let l := fresh "l" in let cs := fresh "cs" in let bs := fresh "bs" in let t1 := fresh "t1" in
intros t r s2 n l cs bs t1 He Hr Ht Hs Hca Hci Hev; cbn [fst snd] in *.

Ltac fl_norm H := cbn [flatten FST SND fst snd] in H; rewrite ?append_Append, ?append_List in H.

Ltac len_tac :=
timeout 20 (repeat (progress (rewrite ?LENGTH_FILTER_app; cbn [List.filter is_Label negb LENGTH app];
rewrite ?not_is_Label_compile_jump)); lia).

Ltac ci_at :=
cbn [pc upd_pc set_pc labSem.code FST fst];
match goal with
| |- code_installed ?P ?L ?C =>
match goal with H : code_installed ?Q L C |- _ => replace P with Q by (cbn; lia); exact H end
end.

(** Outcomes that start another round cost at most R, the price of its tick. *)
Lemma loop_round R B P (res:option (result a)) d : loop_rule R B=Some P ->
cont_loop res=true -> charge B res=Some d -> (d<=R)%Z.
Proof.
unfold loop_rule. intros rule more E. apply cont_loop_IMP in more.
destruct (p_next B) as [x|] eqn:X, (level (p_continue B) 0) as [y|] eqn:Y; cbn [zmax] in rule;
match type of rule with
| (if (?q<=?R)%Z then _ else _)=_ => destruct (Z.leb_spec q R); [clear rule|discriminate rule]
| _ => idtac end;
destruct more as [->| ->]; cbn [charge] in E; rewrite ?X, ?Y in E; try discriminate E;
injection E as <-; lia.
Qed.

Lemma level_tl l k : k<>0 -> level (List.tl l) (k-1)=level l k.
Proof.
intros nz. unfold level. replace (N.to_nat k) with (Datatypes.S (N.to_nat (k-1))) by lia.
destruct l; [destruct (N.to_nat (k-1)); reflexivity|reflexivity].
Qed.

(** Leaving the loop drops one level of breaks and continues. *)
Lemma loop_exit R B P (res:option (result a)) : loop_rule R B=Some P ->
cont_loop res=false -> charge P (exit_loop res)=charge B res.
Proof.
intros rule stop.
assert (E:P=mk_price (level (p_break B) 0) (p_return B) (p_raise B) (p_halt B)
(List.tl (p_break B)) (List.tl (p_continue B)))
by (unfold loop_rule in rule; cbv zeta in rule;
match type of rule with (if ?q then _ else _)=_ => destruct q end; congruence).
subst P. clear rule. destruct res as [x|]; [|discriminate stop].
destruct x as [w|w|k|k|w| |f|]; cbn [exit_loop cont_loop] in stop|-*; try reflexivity.
- destruct (N.eqb_spec k 0) as [->|nz]; [reflexivity|]. exact (level_tl _ _ nz).
- apply N.eqb_neq in stop. exact (level_tl _ _ stop).
Qed.

(** One round: no assumption on the sign of R is needed. *)
Lemma credited_loop R B P c1 s :
loop_rule R B=Some P -> credited R B (c1,s) ->
(forall res u, evaluate(c1,s)=(res,u) -> cont_loop res=true -> clock u<>0 ->
credited R P (Loop c1,dec_clock u)) -> credited R P (Loop c1,s).
Proof.
intros rule body_price IH. rename B into inner. fc_intro.
rewrite evaluate_eqn in He. cbn [evaluate_body] in He.
rewrite fix_clock_evaluate in He. unfold STOP in He.
destruct (evaluate (c1, s)) as [res s1] eqn:E1.
cbn [call_args] in Hca.
cbn [flatten] in Hci |- *.
destruct (flatten false c1 n (l + 2) (l :: cs) ((l + 1) :: bs)) as [xs [nr1 m1]] eqn:F1.
cbn [FST fst] in Hci |- *. rewrite ?append_Append, ?append_List in Hci |- *.
rewrite <- ?app_assoc in Hci |- *. cbn [app] in Hci |- *.
assert (Hci_all : True -> code_installed (pc t1) (Label n l 0 :: append xs ++
[LabAsm (Jump (Lab n l)) (n2w 0) [] 0; Label n (l + 1) 0]) (labSem.code t1)) by (intros _; exact Hci).
ci_split.
match goal with
| H1 : loc_to_pc n l _ = SOME ?P1, H2 : loc_to_pc n (l + 1) _ = SOME ?P2 |- _ =>
rename H1 into Ll; rename H2 into Ll1
end.
assert (Hev1 : EVERY (fun k => IS_SOME (loc_to_pc n k (labSem.code t1))) ((l :: cs) ++ ((l + 1) :: bs) ++ [0])).
{ unfold is_true in *. rewrite EVERY_Forall in Hev |- *. cbn [app]. constructor; [rewrite Ll; reflexivity|].
apply Forall_app in Hev as [Hc Hbs]. apply Forall_app; split; [exact Hc|].
constructor; [rewrite Ll1; reflexivity|exact Hbs]. }
destruct (body_price false res s1 n (l + 2) (l :: cs) ((l + 1) :: bs) t1 E1
ltac:(intros ->; destruct (cont_loop (SOME Error)) eqn:X; [discriminate X|];
injection He as <- <-; exact (Hr eq_refl))
ltac:(intros ->; cbn [cont_loop exit_loop] in He; injection He as <- <-; exact (Ht eq_refl))
Hs Hca ltac:(cbn [fst]; rewrite F1; ci_at) Hev1) as (d & ck & t2 & paid & bound & remain & Hp). cbn [snd] in bound.

cbn [fst] in Hp. rewrite F1 in Hp. cbn [FST fst] in Hp.
match goal with
| H : asm_fetch_aux _ _ = SOME (LabAsm (Jump (Lab n l)) _ _ _) |- _ => rename H into Hjmp
end.
destruct (cont_loop res) eqn:Ecl.
- (* the loop continues *)
assert (J : (forall ck1, labSem.evaluate (labSem.set_clock (labSem.clock t1 + ck + ck1) t1) =
labSem.evaluate (labSem.set_clock (labSem.clock t2 + ck1) t2)) /\
len_reg t2 = len_reg t1 /\ ptr_reg t2 = ptr_reg t1 /\ len2_reg t2 = len2_reg t1 /\
ptr2_reg t2 = ptr2_reg t1 /\ link_reg t2 = link_reg t1 /\
isPREFIX (labSem.code t1) (labSem.code t2) /\ state_rel s1 t2 /\
asm_fetch_aux (pc t2) (labSem.code t2) = SOME (LabAsm (Jump (Lab n l)) (n2w 0) [] 0)).
{ apply cont_loop_IMP in Ecl. destruct Ecl as [->| ->].
- cbn [fc_post halt_view OPTION_MAP] in Hp. destruct Hp as (A & B & C & D & E & F & G & Hpc & Hs1).
repeat (split; [assumption|]).
rewrite Hpc. exact (afa_isPREFIX _ _ _ _ (conj Hjmp G)).
- cbn [fc_post halt_view OPTION_MAP result_view] in Hp. rewrite find_lab_cons_0 in Hp.
destruct Hp as (A & B & C & D & E & F & G & Hs1 & Hj). cbn [code_installed is_Label] in Hj.
repeat (split; [assumption|]). exact (proj1 Hj). }
destruct J as (Hev2 & R1 & R2 & R3 & R4 & R5 & Hpre & Hs1 & Hj).
pose proof (sr_clock _ _ Hs1) as Hc2.
destruct (clock s1 =? 0) eqn:Ec0.
+ injection He as <- <-. exfalso; exact (Ht eq_refl).
+ apply N.eqb_neq in Ec0.
specialize (IH res s1 eq_refl Ecl Ec0).
pose proof (loop_round _ _ _ _ _ rule Ecl paid) as cheap.
set (t1' := upd_pc (pc t1) (labSem.dec_clock t2)).
assert (Hs1' : state_rel (dec_clock s1) t1') by (apply state_rel_with_pc, state_rel_dec_clock, Hs1).
assert (Ll' : loc_to_pc n l (labSem.code t2) = SOME (pc t1)) by exact (loc_to_pc_isPREFIX _ _ _ _ _ (conj Ll Hpre)).
destruct (IH false r s2 n l cs bs t1' He Hr Ht Hs1'
ltac:(cbn [fst call_args]; subst t1'; cbn [upd_pc set_pc labSem.dec_clock labSem.set_clock
ptr_reg len_reg ptr2_reg len2_reg link_reg]; rewrite R1, R2, R3, R4, R5; exact Hca)
ltac:(cbn [fst flatten]; rewrite F1; cbn [FST fst]; rewrite ?append_Append, ?append_List;
rewrite <- ?app_assoc; cbn [app]; subst t1'; cbn [pc upd_pc set_pc labSem.code labSem.dec_clock labSem.set_clock];
exact (code_installed_isPREFIX _ _ _ _ (conj (Hci_all Logic.I) Hpre)))
ltac:(subst t1'; exact (every_is_some_loc_to_pc_prefix _ _ _ _ (conj Hev Hpre))))
as (e & ck3 & t3 & paid3 & bound3 & remain3 & Hp3).
cbn [fst flatten] in Hp3. rewrite F1 in Hp3. cbn [FST fst] in Hp3.
rewrite ?append_Append, ?append_List in Hp3. rewrite <- ?app_assoc in Hp3. cbn [app] in Hp3.
exists e, (ck + ck3), t3. split; [exact paid3|]. split;
[clear - cheap bound bound3 Ec0; cbn [fst snd] in bound3; unfold spent in *;
change (clock (dec_clock s1)) with (clock s1-1) in bound3;
rewrite N2Z.inj_sub in bound3 by lia; rewrite N2Z.inj_add; change (Z.of_N 1) with 1%Z in bound3; lia|]. split; [exact remain3|].
apply (post_step _ _ _ t1' _ _ _ _ (Label n l 0 :: append xs ++
[LabAsm (Jump (Lab n l)) (n2w 0) [] 0; Label n (l + 1) 0]) _ _ _); [| exact Hp3 | | | | | | |].
* intros K. rewrite Hev2. subst t1'. apply (jump_taken0 t2 n l (n2w 0) [] 0); [lia|exact Hj|exact Ll'].
* exact R1.
* exact R2.
* exact R3.
* exact R4.
* exact R5.
* exact Hpre.
* reflexivity.
- (* the loop exits *)
injection He as <- <-.
pose proof (eq_trans (loop_exit _ _ _ _ rule Ecl) paid) as due.
destruct res as [x|]; [|discriminate Ecl].
destruct x as [w|w|k|k|w| |f|]; cbn [exit_loop cont_loop] in Ecl, due |- *.
+ exists d, ck, t2. split; [exact due|]. split; [exact bound|]. split; [first [exact remain|intros bad; contradiction bad; reflexivity]|]. apply (fun H1 H2 H3 H4 => post_view _ _ _ _ _ _ _ _ _ _ _ _ _ H1 H2 H3 H4 Hp); [discriminate|discriminate|reflexivity|]. reflexivity.
+ exists d, ck, t2. split; [exact due|]. split; [exact bound|]. split; [first [exact remain|intros bad; contradiction bad; reflexivity]|]. apply (fun H1 H2 H3 H4 => post_view _ _ _ _ _ _ _ _ _ _ _ _ _ H1 H2 H3 H4 Hp); [discriminate|discriminate|reflexivity|]. reflexivity.
+ destruct (k =? 0) eqn:Ek.
* apply N.eqb_eq in Ek; subst k. exists d, ck, t2. split; [exact due|]. split; [exact bound|]. split; [first [exact remain|intros bad; contradiction bad; reflexivity]|].
cbn [fc_post halt_view OPTION_MAP result_view] in Hp |- *.
rewrite find_lab_cons_0 in Hp. destruct Hp as (A & B & C & D & E & F & G & _ & Hw).
pose proof (loc_to_pc_isPREFIX _ _ _ _ _ (conj Ll1 G)) as Ll1'.
destruct (Hw _ Ll1') as [Hw1 Hw2].
post_split; try assumption. split; [|exact Hw2]. rewrite <- Hw1. len_tac.
* exists d, ck, t2. split; [exact due|]. split; [exact bound|]. split; [first [exact remain|intros bad; contradiction bad; reflexivity]|]. apply (fun H1 H2 H3 H4 => post_view _ _ _ _ _ _ _ _ _ _ _ _ _ H1 H2 H3 H4 Hp); [discriminate|discriminate|reflexivity|].
cbn [OPTION_MAP result_view]. f_equal. f_equal.
apply N.eqb_neq in Ek. replace k with ((k - 1) + 1) at 2 by lia. rewrite find_lab_cons_S. reflexivity.
+ apply N.eqb_neq in Ecl.
exists d, ck, t2. split; [exact due|]. split; [exact bound|]. split; [first [exact remain|intros bad; contradiction bad; reflexivity]|]. apply (fun H1 H2 H3 H4 => post_view _ _ _ _ _ _ _ _ _ _ _ _ _ H1 H2 H3 H4 Hp); [discriminate|discriminate|reflexivity|].
cbn [OPTION_MAP result_view]. f_equal. f_equal.
replace k with ((k - 1) + 1) at 2 by lia. rewrite find_lab_cons_S. reflexivity.
+ exists d, ck, t2. split; [exact due|]. split; [exact bound|]. split; [first [exact remain|intros bad; contradiction bad; reflexivity]|]. apply (fun H1 H2 H3 H4 => post_view _ _ _ _ _ _ _ _ _ _ _ _ _ H1 H2 H3 H4 Hp); [discriminate|discriminate|reflexivity|]. reflexivity.
+ exists d, ck, t2. split; [exact due|]. split; [exact bound|]. split; [first [exact remain|intros bad; contradiction bad; reflexivity]|]. apply (fun H1 H2 H3 H4 => post_view _ _ _ _ _ _ _ _ _ _ _ _ _ H1 H2 H3 H4 Hp); [discriminate|discriminate|reflexivity|]. reflexivity.
+ exists d, ck, t2. split; [exact due|]. split; [exact bound|]. split; [first [exact remain|intros bad; contradiction bad; reflexivity]|]. apply (fun H1 H2 H3 H4 => post_view _ _ _ _ _ _ _ _ _ _ _ _ _ H1 H2 H3 H4 Hp); [discriminate|discriminate|reflexivity|]. reflexivity.
+ exfalso; exact (Hr eq_refl).
Qed.

(** The whole loop, from an invariant of its rounds. *)


End CreditedLoop.
End Qz67.

Module Qz68.
Import Base Classical.
Import Setoid.
Import arithmetic.
Import list rich_list.
Import extra list_to_set.
Import option pair.
Import combin.
Import words alignment byte.
Import lemmas.
Import pred_set.
Import set_sep.
Import finite_map alist sptree.
Import llist.
Import lprefix_lub.
Import binary_ieee machine_ieee.
Import mlstring.
Import misc.
Import ffi.

Import asm.

Import backend_common labLang.
Import labSem labProps.
Import stack_to_lab.
Import stackLang.


Import stackSem stackProps.


Import wordLang (word_loc, Word, Loc).
Import wordSem (buffer, buffer_flush, buffer_write, mem_load_byte_aux,
mem_store_byte_aux, mem_load_32, mem_store_32, write_bytearray).
Open Scope N_scope.


Import stack_to_labProof.
Open Scope N_scope.
Import Qz4e Qz4f Qz5f Qz60.
Import ZArith.

(** Tail calls.  The clock tick of the call pays R Lab ticks, so the price of
    the callee's body is lowered by R.  A body that falls through, breaks or
    continues is an error of the call. *)
Lemma lower_charge {a} R F (r:option (result a)) : bad_fun_return r=false ->
charge (lower_rule R F) r=charge (tail_rule R F) r.
Proof.
assert (none : forall x,zmax None x=x) by (intros [x|]; reflexivity).
destruct r as [[]|]; intros E; try discriminate E; try reflexivity; apply none.
Qed.
Lemma tail_charge {a} R F (r:option (result a)) b : bad_fun_return r=false ->
charge F r=Some b -> charge (tail_rule R F) r=Some (-R+b)%Z.
Proof. destruct r as [[]|]; cbn; try discriminate; intros _ ->; reflexivity. Qed.

Section TailCalls.
Context {a : N} {c ffi_t : Type}.
Implicit Types (s : stackSem.state a c ffi_t) (t : labSem.state a c ffi_t).
Ltac ci_norm_in H :=
rewrite ?append_Append, ?append_List, <- ?app_assoc in H; cbn [app] in H.

Ltac ci_split :=
repeat match goal with
| H : code_installed _ (append _) _ |- _ => progress ci_norm_in H
| H : code_installed _ (_ ++ _) _ |- _ =>
let H1 := fresh "Hci" in let H2 := fresh "Hci" in
apply code_installed_append_imp in H; destruct H as [H1 H2]
| H : code_installed _ (_ :: _) _ |- _ =>
let H1 := fresh "Hci" in let H2 := fresh "Hci" in
cbn [code_installed is_Label] in H; rewrite ?not_is_Label_compile_jump in H; cbn beta iota in H;
lazymatch type of H with _ /\ _ => destruct H as [H1 H2] end
| H : code_installed _ [] _ |- _ => clear H
| H : ?A /\ ?B |- _ =>
lazymatch A with
| context [code_installed] => destruct H
| context [asm_fetch_aux] => destruct H
| context [loc_to_pc] => destruct H
end
end.

Ltac lab_cbn :=
cbn [labSem.regs labSem.fp_regs mem mem_domain shared_mem_domain pc labSem.be labSem.ffi
io_regs cc_regs io_fp_regs cc_fp_regs labSem.code labSem.compile labSem.compile_oracle
labSem.code_buffer labSem.clock failed ptr_reg len_reg ptr2_reg len2_reg link_reg
labSem.set_regs labSem.set_fp_regs set_mem set_mem_domain set_shared_mem_domain set_pc
labSem.set_be labSem.set_ffi set_io_regs set_cc_regs set_io_fp_regs set_cc_fp_regs
labSem.set_code labSem.set_compile labSem.set_compile_oracle labSem.set_code_buffer
labSem.set_clock set_failed set_ptr_reg set_len_reg set_ptr2_reg set_len2_reg set_link_reg
upd_pc upd_reg upd_mem upd_fp_reg labSem.dec_clock inc_pc labSem.assert] in *.

Ltac sr_destruct H :=
let Hregs := fresh "Hregs" in let Hfp := fresh "Hfp" in let Hmem := fresh "Hmem" in
let Hmd := fresh "Hmd" in let Hsmd := fresh "Hsmd" in let Hbe := fresh "Hbe" in
let Hffi := fresh "Hffi" in let Hclk := fresh "Hclk" in let Hcode := fresh "Hcode" in
let Hdom := fresh "Hdom" in let Hsok := fresh "Hsok" in let Hfail := fresh "Hfail" in
let Hl1 := fresh "Hl1" in let Hl2 := fresh "Hl2" in let Hl3 := fresh "Hl3" in
let Hl4 := fresh "Hl4" in let Hlsr := fresh "Hlsr" in let Hio := fresh "Hio" in
let Hcc := fresh "Hcc" in let Hal := fresh "Hal" in let Hsal := fresh "Hsal" in
let Hcb := fresh "Hcb" in let Hcomp := fresh "Hcomp" in let Hco := fresh "Hco" in
let Hcos := fresh "Hcos" in let Hus := fresh "Hus" in let Hust := fresh "Hust" in
let Hua := fresh "Hua" in let Hgd := fresh "Hgd" in
destruct H as (Hregs & Hfp & Hmem & Hmd & Hsmd & Hbe & Hffi & Hclk & Hcode & Hdom & Hsok &
Hfail & Hl1 & Hl2 & Hl3 & Hl4 & Hlsr & Hio & Hcc & Hal & Hsal & Hcb & Hcomp &
Hco & Hcos & Hus & Hust & Hua & Hgd).

Ltac sr_split :=
unfold state_rel; lab_cbn; stk_fields;
repeat (match goal with |- _ /\ _ => split end).

Ltac post_split :=
refine (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ _))))))).

Ltac fc_intro :=
let t := fresh "t" in let r := fresh "r" in let s2 := fresh "s2" in let n := fresh "n" in
let l := fresh "l" in let cs := fresh "cs" in let bs := fresh "bs" in let t1 := fresh "t1" in
intros t r s2 n l cs bs t1 He Hr Hs Hca Hci Hev; cbn [fst snd] in *.

Ltac fl_norm H := cbn [flatten FST SND fst snd] in H; rewrite ?append_Append, ?append_List in H.

Ltac len_tac :=
timeout 20 (repeat (progress (rewrite ?LENGTH_FILTER_app; cbn [List.filter is_Label negb LENGTH app];
rewrite ?not_is_Label_compile_jump)); lia).

Ltac ci_at :=
cbn [pc upd_pc set_pc labSem.code FST fst];
match goal with
| |- code_installed ?P ?L ?C =>
match goal with H : code_installed ?Q L C |- _ => replace P with Q by (cbn; lia); exact H end
end.


Lemma spent_tick s u : clock s<>0 -> spent s u=(1+spent (dec_clock s) u)%Z.
Proof. intros nz. unfold spent. change (clock (dec_clock s)) with (clock s-1). lia. Qed.

Lemma credited_tail_post R F s res s' t1 t1' (L L':list (line a)) n cs bs n' cs' bs' :
bad_fun_return res=false -> clock s<>0 ->
(forall K, labSem.evaluate (labSem.set_clock (labSem.clock t1 + 0 + K) t1) =
labSem.evaluate (labSem.set_clock (labSem.clock t1' + K) t1')) ->
len_reg t1'=len_reg t1 -> ptr_reg t1'=ptr_reg t1 -> len2_reg t1'=len2_reg t1 ->
ptr2_reg t1'=ptr2_reg t1 -> link_reg t1'=link_reg t1 ->
isPREFIX (labSem.code t1) (labSem.code t1') ->
(exists b ck t2, charge F res=Some b /\ (Z.of_N ck<=b+R*spent (dec_clock s) s')%Z /\
(halt_view res<>None -> clock s'<=labSem.clock t2) /\ fc_post res s' t1' t2 ck L' n' cs' bs') ->
exists b ck t2, charge (tail_rule R F) res=Some b /\ (Z.of_N ck<=b+R*spent s s')%Z /\
(halt_view res<>None -> clock s'<=labSem.clock t2) /\ fc_post res s' t1 t2 ck L n cs bs.
Proof.
intros Hb nz Hstep E1 E2 E3 E4 E5 Hpre (b & ck & t2 & Ch & bound & remain & Hp).
destruct (priced_tail_post ck res s' t1 t1' 0 L L' n cs bs n' cs' bs' Hb Hstep E1 E2 E3 E4 E5 Hpre)
as (ck' & t3 & le & rest).
{ exists ck,t2. split;[lia|split;[exact remain|exact Hp]]. }
exists (-R+b)%Z,ck',t3. split;[exact (tail_charge _ _ _ _ Hb Ch)|]. split;[|exact rest].
rewrite (spent_tick _ _ nz), Z.mul_add_distr_l. lia.
Qed.

Theorem credited_Call_none R dest F s :
(forall p,find_code dest (regs s) (code s)=Some p -> clock s<>0 -> credited R F (p,dec_clock s)) ->
credited R (tail_rule R F) (Call None dest None,s).
Proof.
intros IH. intros t r s2 n l cs bs t1 He Hr Hto Hs Hca Hci Hev; cbn [fst snd] in *. rewrite evaluate_eqn in He. cbn [evaluate_body] in He.
destruct (find_code dest (regs s) (code s)) as [prog0|] eqn:Ef; [|injection He as <- <-; congruence].
replace (negb (bool_decide (@NONE (prog a * (N * N)) = NONE))) with false in He
by (symmetry; apply Bool.negb_false_iff, bool_decide_spec; reflexivity).
pose proof (sr_clock _ _ Hs) as Hc.
fl_norm Hci. ci_split.
destruct (clock s =? 0) eqn:Ec0.
- injection He as <- <-. congruence.
- apply N.eqb_neq in Ec0. rewrite fix_clock_evaluate in He.
destruct (evaluate (prog0, dec_clock s)) as [res s'] eqn:Ep.
destruct (bad_fun_return res) eqn:Eb; injection He as <- <-; [congruence|].
destruct (call_jump s t1 dest (regs s) prog0 Hs ltac:(lia) (fun _ _ => eq_refl) Ef ltac:(eassumption))
as (loc & pc0 & El & Hl & Hstep).
destruct (sr_code _ _ _ _ Hs El) as (Hca0 & pc0' & Hcp0 & Hl0). rewrite Hl in Hl0. injection Hl0 as <-.

set (t1' := upd_pc pc0 (labSem.dec_clock t1)).
apply (credited_tail_post R F s _ _ t1 t1' _ (append (FST (flatten true prog0 loc (stack_alloc.next_lab prog0 2) [] []))) _ _ _ loc [] [] Eb Ec0); try reflexivity; try apply isPREFIX_REFL.
+ intros K. rewrite N.add_0_r. apply Hstep.
+ specialize (IH _ eq_refl Ec0). exact (IH true res s' loc (stack_alloc.next_lab prog0 2) [] [] t1' Ep Hr Hto
ltac:(subst t1'; apply state_rel_with_pc, state_rel_dec_clock, Hs) Hca0 Hcp0
ltac:(subst t1'; cbn; rewrite Hl; reflexivity)).
Qed.

Theorem credited_RawCall R i F s :
(forall x y,lookup i (code s)=Some (Seq x y) -> clock s<>0 -> credited R F (y,dec_clock s)) ->
credited R (tail_rule R F) (RawCall i,s).
Proof.
intros IH. intros t r s2 n l cs bs t1 He Hr Hto Hs Hca Hci Hev; cbn [fst snd] in *. rewrite evaluate_eqn in He. cbn [evaluate_body] in He.
destruct (lookup i (code s)) as [prog0|] eqn:El; [|injection He as <- <-; congruence].
destruct prog0 as [| | | | | | p1 body | | | | | | | | | | | | | | | | | | | | | | | | | | | ];
cbn [dest_Seq] in He; try (injection He as <- <-; congruence).
pose proof (sr_clock _ _ Hs) as Hc.
fl_norm Hci. ci_split.
destruct (clock s =? 0) eqn:Ec0.
- injection He as <- <-. congruence.
- apply N.eqb_neq in Ec0.
destruct (evaluate (body, dec_clock s)) as [res s'] eqn:Ep.
destruct (bad_fun_return res) eqn:Eb; injection He as <- <-; [congruence|].
destruct (sr_code _ _ _ _ Hs El) as (Hca0 & pc0 & Hcp0 & Hl0).
cbn [call_args] in Hca0. apply Bool.andb_true_iff in Hca0 as [_ Hcab].
cbn [flatten] in Hcp0.
destruct (flatten false p1 i (stack_alloc.next_lab (Seq p1 body) 2) [] []) as [xs [nr1 m1]] eqn:F1.
destruct (flatten false body i m1 [] []) as [ys [nr2 m2]] eqn:F2.
cbn [FST fst] in Hcp0. rewrite ?append_Append, ?append_List in Hcp0.
rewrite <- ?app_assoc in Hcp0. cbn [app] in Hcp0.
apply code_installed_append_imp in Hcp0 as [_ Hcp0]. cbn [code_installed is_Label] in Hcp0.
destruct Hcp0 as [Hl1 Hcy].

set (P1 := pc0 + LENGTH (FILTER (negb ∘ is_Label) (append xs))).
set (t1' := upd_pc P1 (labSem.dec_clock t1)).
apply (credited_tail_post R F s _ _ t1 t1' _ (append ys) _ _ _ i [] [] Eb Ec0); try reflexivity; try apply isPREFIX_REFL.
+ intros K. rewrite N.add_0_r. subst t1'.
apply (jump_taken0 _ i 1 (n2w 0) [] 0); [lia|eassumption|exact Hl1].
+ specialize (IH _ _ eq_refl Ec0). destruct (IH false res s' i m1 [] [] t1' Ep Hr Hto
ltac:(subst t1'; apply state_rel_with_pc, state_rel_dec_clock, Hs) Hcab
ltac:(cbn [fst]; rewrite F2; exact Hcy)
ltac:(subst t1'; cbn; rewrite Hl0; reflexivity)) as (b & ck & t2 & Ch & bound & remain & Hp).
cbn [fst] in Hp. rewrite F2 in Hp. exists b,ck,t2; auto.
Qed.

Theorem credited_JumpLower R r1 r2 i F s :
(forall p,lookup i (code s)=Some p -> clock s<>0 -> credited R F (p,dec_clock s)) ->
credited R (lower_rule R F) (JumpLower r1 r2 i,s).
Proof.
intros IH. intros t r s2 n l cs bs t1 He Hr Hto Hs Hca Hci Hev; cbn [fst snd] in *. rewrite evaluate_eqn in He. cbn [evaluate_body] in He. unfold get_var in He.
destruct (FLOOKUP (regs s) r1) as [[x|]|] eqn:E1; try (injection He as <- <-; congruence).
destruct (FLOOKUP (regs s) r2) as [[y|]|] eqn:E2; try (injection He as <- <-; congruence).
pose proof (sr_regs _ _ _ _ Hs E1) as R1. pose proof (sr_regs _ _ _ _ Hs E2) as R2.
fl_norm Hci. ci_split.
destruct (asm.word_cmp Lower x y) eqn:Elw.
- cbn [find_code] in He. destruct (lookup i (code s)) as [prog0|] eqn:El; [|injection He as <- <-; congruence].
pose proof (sr_clock _ _ Hs) as Hc.
destruct (clock s =? 0) eqn:Ec0.
+ injection He as <- <-. congruence.
+ apply N.eqb_neq in Ec0.
destruct (evaluate (prog0, dec_clock s)) as [res s'] eqn:Ep.
destruct (bad_fun_return res) eqn:Eb; injection He as <- <-; [congruence|].
destruct (sr_code _ _ _ _ Hs El) as (Hca0 & pc0 & Hcp0 & Hl0).

set (t1' := upd_pc pc0 (labSem.dec_clock t1)).
rewrite (lower_charge R F res Eb).
apply (credited_tail_post R F s _ _ t1 t1' _ (append (FST (flatten true prog0 i (stack_alloc.next_lab prog0 2) [] []))) _ _ _ i [] [] Eb Ec0); try reflexivity; try apply isPREFIX_REFL.
* intros K. rewrite N.add_0_r. subst t1'.
apply (jc_taken0 _ Lower r1 (Reg r2) i 0 (n2w 0) [] 0); [lia|eassumption| |exact Hl0].
cbn [reg_imm]. rewrite R1, R2, word_cmp_Word, Elw. reflexivity.
* specialize (IH _ eq_refl Ec0). exact (IH true res s' i (stack_alloc.next_lab prog0 2) [] [] t1' Ep Hr Hto
ltac:(subst t1'; apply state_rel_with_pc, state_rel_dec_clock, Hs) Hca0 Hcp0
ltac:(subst t1'; cbn; rewrite Hl0; reflexivity)).
- injection He as <- <-.
exists 1%Z, (1 + 0), (upd_pc (pc t1 + 1) t1). split; [reflexivity|]. split; [unfold spent; lia|]. split; [intros bad; contradiction bad; reflexivity|]. eapply post_jump_sub.
+ eapply jc_not_taken; [eassumption|]. cbn [reg_imm]. rewrite R1, R2, word_cmp_Word, Elw. reflexivity.
+ apply post_refl, state_rel_with_pc, Hs.
+ cbn. lia.
Qed.
End TailCalls.
End Qz68.

Module Qz69.
Import Base Classical.
Import Setoid.
Import arithmetic.
Import list rich_list.
Import extra list_to_set.
Import option pair.
Import combin.
Import words alignment byte.
Import lemmas.
Import pred_set.
Import set_sep.
Import finite_map alist sptree.
Import llist.
Import lprefix_lub.
Import binary_ieee machine_ieee.
Import mlstring.
Import misc.
Import ffi.

Import asm.

Import backend_common labLang.
Import labSem labProps.
Import stack_to_lab.
Import stackLang.


Import stackSem stackProps.


Import wordLang (word_loc, Word, Loc).
Import wordSem (buffer, buffer_flush, buffer_write, mem_load_byte_aux,
mem_store_byte_aux, mem_load_32, mem_store_32, write_bytearray).
Open Scope N_scope.


Import stack_to_labProof.
Open Scope N_scope.
Import ZArith.
Import Qz4e Qz4f Qz5f Qz60.

(** The price of a call bounds each way through it.  The callee is entered
    after one Lab instruction beyond the tick of the call, hence 1-R. *)
Lemma level_lmax x : forall y k,level (lmax x y) k=zmax (level x k) (level y k).
Proof.
unfold level. induction x as [|u x IH]; intros [|v y] k; cbn [lmax].
- destruct (N.to_nat k); reflexivity.
- replace (List.nth (N.to_nat k) (@nil (option Z)) None) with (@None Z) by (destruct (N.to_nat k); reflexivity).
destruct (List.nth _ (v::y) None); reflexivity.
- replace (List.nth (N.to_nat k) (@nil (option Z)) None) with (@None Z) by (destruct (N.to_nat k); reflexivity).
destruct (List.nth _ (u::x) None); reflexivity.
- destruct (N.to_nat k) as [|m] eqn:E; [reflexivity|]. cbn [List.nth].
specialize (IH y (N.of_nat m)). rewrite Nat2N.id in IH. exact IH.
Qed.
Lemma level_pshift d l k : level (List.map (zshift d) l) k=zshift d (level l k).
Proof. unfold level. exact (List.map_nth (zshift d) l None (N.to_nat k)). Qed.
Lemma charge_pmax {a} P Q (r:option (result a)) : charge (pmax P Q) r=zmax (charge P r) (charge Q r).
Proof. destruct r as [[]|]; cbn [charge pmax p_next p_return p_raise p_halt p_break p_continue]; try reflexivity; apply level_lmax. Qed.
Lemma charge_pshift {a} d P (r:option (result a)) : charge (pshift d P) r=zshift d (charge P r).
Proof. destruct r as [[]|]; cbn [charge pshift p_next p_return p_raise p_halt p_break p_continue]; try reflexivity; apply level_pshift. Qed.
Lemma zmax_left x y b : x=Some b -> exists e,zmax x y=Some e /\ (b<=e)%Z.
Proof. intros ->. destruct y as [d|]; [exists (Z.max b d)|exists b]; split; try reflexivity; lia. Qed.
Lemma zmax_right x y b : y=Some b -> exists e,zmax x y=Some e /\ (b<=e)%Z.
Proof. intros ->. destruct x as [d|]; [exists (Z.max d b)|exists b]; split; try reflexivity; lia. Qed.

Lemma call_rule_return {a} R F Q (r:option (result a)) b d : p_return F=Some b -> charge Q r=Some d ->
exists e,charge (call_rule R F Q None) r=Some e /\ (1-R+b+d<=e)%Z.
Proof.
intros EF EQ. unfold call_rule. cbv zeta. rewrite EF. cbn [zshift option_map after].
rewrite charge_pmax, charge_pshift, EQ. apply zmax_right. reflexivity.
Qed.
(** With a handler a normal end of the return code jumps over the handler. *)
Definition jump_over {a} (r:option (result a)) : Z := match r with None=>1 | Some _=>0 end.
Lemma call_rule_return_handled {a} R F Q K (r:option (result a)) b d : p_return F=Some b -> charge Q r=Some d ->
exists e,charge (call_rule R F Q (Some K)) r=Some e /\ (1-R+b+d+jump_over r<=e)%Z.
Proof.
intros EF EQ. unfold call_rule. cbv zeta. rewrite EF. cbn [zshift option_map after].
assert (EN:charge (next_plus 1 Q) r=Some (jump_over r+d)%Z).
{ destruct r as [x|]; [destruct x; cbn [charge next_plus jump_over p_return p_raise p_halt p_break p_continue] in *; rewrite ?Z.add_0_l; exact EQ|].
cbn [charge next_plus jump_over p_next] in *. rewrite EQ. reflexivity. }
rewrite !charge_pmax, !charge_pshift, EN.
match goal with |- context [zmax ?u (zmax (zshift ?x (Some ?y)) ?v)] =>
destruct (zmax_left (zshift x (Some y)) v _ eq_refl) as (e & -> & big);
destruct (zmax_right u (Some e) _ eq_refl) as (e' & E' & big') end.
exists e'. split; [exact E'|lia].
Qed.
Lemma call_rule_raise_handled {a} R F Q K (r:option (result a)) b d : p_raise F=Some b -> charge K r=Some d ->
exists e,charge (call_rule R F Q (Some K)) r=Some e /\ (1-R+b+d<=e)%Z.
Proof.
intros EF EQ. unfold call_rule. cbv zeta. rewrite EF. cbn [zshift option_map after].
rewrite !charge_pmax, !charge_pshift, EQ.
match goal with |- context [zmax ?u (zmax ?v (zshift ?x (Some d)))] =>
destruct (zmax_right v (zshift x (Some d)) _ eq_refl) as (e & -> & big);
destruct (zmax_right u (Some e) _ eq_refl) as (e' & E' & big') end.
exists e'. split; [exact E'|lia].
Qed.
Lemma call_rule_raise {a} R F Q (w:word_loc a) b : p_raise F=Some b ->
exists e,charge (call_rule R F Q None) (Some (Exception w))=Some e /\ (1-R+b<=e)%Z.
Proof. intros EF. unfold call_rule. cbv zeta. rewrite charge_pmax. apply zmax_left. cbn [charge p_raise]. rewrite EF. reflexivity. Qed.
Lemma call_rule_halt {a} R F Q H (r:option (result a)) b : halt_view r<>None -> charge F r=Some b -> r<>Some TimeOut ->
exists e,charge (call_rule R F Q H) r=Some e /\ (1-R+b<=e)%Z.
Proof.
intros view EF T. unfold call_rule. cbv zeta. rewrite charge_pmax. apply zmax_left.
destruct r as [[]|]; try congruence; try (contradiction view; reflexivity);
cbn [charge p_halt] in EF|-*; rewrite EF; reflexivity.
Qed.
Section AmortizedFlatten.
Context {a : N} {c ffi_t : Type}.
Implicit Types (s : stackSem.state a c ffi_t) (t : labSem.state a c ffi_t).
Ltac ci_norm_in H :=
rewrite ?append_Append, ?append_List, <- ?app_assoc in H; cbn [app] in H.

Ltac ci_split :=
repeat match goal with
| H : code_installed _ (append _) _ |- _ => progress ci_norm_in H
| H : code_installed _ (_ ++ _) _ |- _ =>
let H1 := fresh "Hci" in let H2 := fresh "Hci" in
apply code_installed_append_imp in H; destruct H as [H1 H2]
| H : code_installed _ (_ :: _) _ |- _ =>
let H1 := fresh "Hci" in let H2 := fresh "Hci" in
cbn [code_installed is_Label] in H; rewrite ?not_is_Label_compile_jump in H; cbn beta iota in H;
lazymatch type of H with _ /\ _ => destruct H as [H1 H2] end
| H : code_installed _ [] _ |- _ => clear H
| H : ?A /\ ?B |- _ =>
lazymatch A with
| context [code_installed] => destruct H
| context [asm_fetch_aux] => destruct H
| context [loc_to_pc] => destruct H
end
end.

Ltac lab_cbn :=
cbn [labSem.regs labSem.fp_regs mem mem_domain shared_mem_domain pc labSem.be labSem.ffi
io_regs cc_regs io_fp_regs cc_fp_regs labSem.code labSem.compile labSem.compile_oracle
labSem.code_buffer labSem.clock failed ptr_reg len_reg ptr2_reg len2_reg link_reg
labSem.set_regs labSem.set_fp_regs set_mem set_mem_domain set_shared_mem_domain set_pc
labSem.set_be labSem.set_ffi set_io_regs set_cc_regs set_io_fp_regs set_cc_fp_regs
labSem.set_code labSem.set_compile labSem.set_compile_oracle labSem.set_code_buffer
labSem.set_clock set_failed set_ptr_reg set_len_reg set_ptr2_reg set_len2_reg set_link_reg
upd_pc upd_reg upd_mem upd_fp_reg labSem.dec_clock inc_pc labSem.assert] in *.

Ltac sr_destruct H :=
let Hregs := fresh "Hregs" in let Hfp := fresh "Hfp" in let Hmem := fresh "Hmem" in
let Hmd := fresh "Hmd" in let Hsmd := fresh "Hsmd" in let Hbe := fresh "Hbe" in
let Hffi := fresh "Hffi" in let Hclk := fresh "Hclk" in let Hcode := fresh "Hcode" in
let Hdom := fresh "Hdom" in let Hsok := fresh "Hsok" in let Hfail := fresh "Hfail" in
let Hl1 := fresh "Hl1" in let Hl2 := fresh "Hl2" in let Hl3 := fresh "Hl3" in
let Hl4 := fresh "Hl4" in let Hlsr := fresh "Hlsr" in let Hio := fresh "Hio" in
let Hcc := fresh "Hcc" in let Hal := fresh "Hal" in let Hsal := fresh "Hsal" in
let Hcb := fresh "Hcb" in let Hcomp := fresh "Hcomp" in let Hco := fresh "Hco" in
let Hcos := fresh "Hcos" in let Hus := fresh "Hus" in let Hust := fresh "Hust" in
let Hua := fresh "Hua" in let Hgd := fresh "Hgd" in
destruct H as (Hregs & Hfp & Hmem & Hmd & Hsmd & Hbe & Hffi & Hclk & Hcode & Hdom & Hsok &
Hfail & Hl1 & Hl2 & Hl3 & Hl4 & Hlsr & Hio & Hcc & Hal & Hsal & Hcb & Hcomp &
Hco & Hcos & Hus & Hust & Hua & Hgd).

Ltac sr_split :=
unfold state_rel; lab_cbn; stk_fields;
repeat (match goal with |- _ /\ _ => split end).

Ltac post_split :=
refine (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ _))))))).

Ltac fc_intro :=
let t := fresh "t" in let r := fresh "r" in let s2 := fresh "s2" in let n := fresh "n" in
let l := fresh "l" in let cs := fresh "cs" in let bs := fresh "bs" in let t1 := fresh "t1" in
intros t r s2 n l cs bs t1 He Hr Hs Hca Hci Hev; cbn [fst snd] in *.

Ltac fl_norm H := cbn [flatten FST SND fst snd] in H; rewrite ?append_Append, ?append_List in H.

Ltac len_tac :=
timeout 20 (repeat (progress (rewrite ?LENGTH_FILTER_app; cbn [List.filter is_Label negb LENGTH app];
rewrite ?not_is_Label_compile_jump)); lia).

Ltac ci_at :=
cbn [pc upd_pc set_pc labSem.code FST fst];
match goal with
| |- code_installed ?P ?L ?C =>
match goal with H : code_installed ?Q L C |- _ => replace P with Q by (cbn; lia); exact H end
end.

Lemma spent_call (s s1 u z : stackSem.state a c ffi_t) : clock s<>0 -> clock s1=clock s-1 ->
spent s z=(1+spent s1 u+spent u z)%Z.
Proof. unfold spent. lia. Qed.

(** A returning call: only the exits of the callee that reach the return code
    or the handler need a price there. *)
Theorem credited_returning_call_at ret_handler lr l1 l2 dest handler R F Q HK s :
(handler=None <-> HK=None) ->
(forall p, find_code dest (regs s \\ lr) (code s) = Some p -> clock s<>0 ->
credited R F (p,dec_clock (set_var lr (Loc l1 l2) s))) ->
(forall p u, find_code dest (regs s \\ lr) (code s) = Some p -> clock s<>0 ->
evaluate(p,dec_clock (set_var lr (Loc l1 l2) s)) = (Some (Result (Loc l1 l2)),u) -> credited R Q (ret_handler,u)) ->
(forall h k1 k2 K, handler = Some (h,(k1,k2)) -> HK=Some K ->
forall p u, find_code dest (regs s \\ lr) (code s) = Some p -> clock s<>0 ->
evaluate(p,dec_clock (set_var lr (Loc l1 l2) s)) = (Some (Exception (Loc k1 k2)),u) -> credited R K (h,u)) ->
credited R (call_rule R F Q HK) (Call (Some (ret_handler,(lr,(l1,l2)))) dest handler,s).
Proof.
intros same callee normal exceptional. intros t r s2 n l cs bs t1 He Hr Ht Hs Hca Hci Hev; cbn [fst snd] in *.
rewrite evaluate_eqn in He. cbn [evaluate_body] in He.
destruct (find_code dest (regs s \\ lr) (code s)) as [prog0|] eqn:Ef; [|injection He as <- <-; congruence].
pose proof (sr_clock _ _ Hs) as Hc.
cbn [call_args] in Hca. apply Bool.andb_true_iff in Hca as [Hca Hcah].
apply Bool.andb_true_iff in Hca as [Hcar Hlr]. apply bool_decide_spec in Hlr. subst lr.
cbn [fst flatten] in Hci |- *.
destruct (flatten false ret_handler n l cs bs) as [xs [nr1 m1]] eqn:F1.
assert (Hci_pre : True -> code_installed (pc t1)
([LabAsm (labLang.LocValue (link_reg t1) (Lab l1 l2)) (n2w 0) [] 0; compile_jump dest; Label l1 l2 0]
++ append xs) (labSem.code t1)).
{ intros _. destruct handler as [[p2 [k1 k2]]|].
- destruct (flatten false p2 n m1 cs bs) as [ys [nr2 m2]]. cbn [FST fst] in Hci.
rewrite !append_Append, !append_List in Hci. apply code_installed_append_imp in Hci as [Hci _].
exact Hci.
- cbn [FST fst] in Hci. rewrite !append_Append, !append_List in Hci. exact Hci. }
pose proof (Hci_pre Logic.I) as Hcp. cbn [app] in Hcp. rename Hci into HciAll. revert HciAll. ci_split. intros HciAll.
destruct (clock s =? 0) eqn:Ec0.
{ injection He as <- <-. congruence. }
apply N.eqb_neq in Ec0. rewrite fix_clock_evaluate in He.
set (s' := set_var (link_reg t1) (Loc l1 l2) s).
set (ta := inc_pc (upd_reg (link_reg t1) (Loc l1 l2) t1)).
assert (Hsa : state_rel s' ta) by (apply (state_rel_with_pc (pc t1 + 1)), set_var_upd_reg, Hs).
assert (Ef' : find_code dest (regs s') (code s') = SOME prog0).
{ destruct dest as [d|rr]; [exact Ef|]. cbn [find_code] in Ef |- *. rewrite DOMSUB_FLOOKUP_THM in Ef.
destruct (decide (link_reg t1 = rr)) as [E|Hne]; [discriminate Ef|].
subst s'. unfold set_var. cbn [regs set_regs code]. rewrite FLOOKUP_UPDATE.
destruct (decide (link_reg t1 = rr)); [contradiction|exact Ef]. }
match goal with Hl : loc_to_pc l1 l2 (labSem.code t1) = SOME ?P |- _ => rename Hl into Hll end.
destruct (call_jump s' ta dest (regs s') prog0 Hsa ltac:(subst ta; cbn; lia) (fun _ _ => eq_refl) Ef'
ltac:(subst ta; cbn [pc inc_pc set_pc upd_reg labSem.set_regs labSem.code]; eassumption))
as (loc & pc0 & El & Hl0 & Hstep).
assert (Hl0t : loc_to_pc loc 0 (labSem.code t1) = SOME pc0) by exact Hl0.
set (t1' := upd_pc pc0 (labSem.dec_clock ta)).
assert (Hpre_sim : forall K, labSem.evaluate (labSem.set_clock (labSem.clock t1 + 1 + K) t1) =
labSem.evaluate (labSem.set_clock (labSem.clock t1' + K) t1')).
{ intros K. rewrite (lev_locvalue _ (link_reg t1) l1 l2 (n2w 0) [] 0); [|cbn; lia|eassumption].
cbn [labSem.code labSem.set_clock]. rewrite Hll, lupd_reg_clock, linc_pc_clock.
replace (labSem.clock t1 + 1 + K - 1) with (labSem.clock ta + K) by (subst ta; cbn; lia).
exact (Hstep K). }
assert (Hs1' : state_rel (dec_clock s') t1') by (apply state_rel_with_pc, state_rel_dec_clock, Hsa).
destruct (sr_code _ _ _ _ Hsa El) as (Hca0 & pc0' & Hcp0 & Hl0'). rewrite Hl0 in Hl0'. injection Hl0' as <-.
destruct (evaluate (prog0, dec_clock s')) as [res sP] eqn:Ep.
assert (total:forall z,spent s z=(1+spent (dec_clock s') sP+spent sP z)%Z) by (intros z; apply spent_call; [exact Ec0|reflexivity]).
assert (HPa : res <> SOME Error -> res <> SOME TimeOut -> exists b ck t2, charge F res=Some b /\ (Z.of_N ck<=b+R*spent (dec_clock s') sP)%Z /\ (halt_view res <> None -> clock sP <= labSem.clock t2) /\ fc_post res sP t1' t2 ck
(append (FST (flatten true prog0 loc (stack_alloc.next_lab prog0 2) [] []))) loc [] []).
{ intros Hre Hrt. specialize (callee _ eq_refl Ec0). fold s' in callee.
exact (callee true res sP loc (stack_alloc.next_lab prog0 2) [] [] t1' Ep Hre Hrt Hs1'
ltac:(subst t1' ta; exact Hca0) ltac:(subst t1' ta; exact Hcp0)
ltac:(subst t1' ta; cbn; rewrite Hl0t; reflexivity)). }
assert (T : len_reg t1' = len_reg t1 /\ ptr_reg t1' = ptr_reg t1 /\ len2_reg t1' = len2_reg t1 /\
ptr2_reg t1' = ptr2_reg t1 /\ link_reg t1' = link_reg t1 /\ labSem.code t1' = labSem.code t1)
by (subst t1' ta; repeat split).
destruct T as (T1 & T2 & T3 & T4 & T5 & T6).
(* the facts about the handler part of the code *)
assert (Hhd : forall p2 k1 k2 ys nr2 m2, handler = SOME (p2, (k1, k2)) ->
flatten false p2 n m1 cs bs = (ys, (nr2, m2)) ->
asm_fetch_aux (pc t1 + 1 + 1 + LENGTH (FILTER (negb ∘ is_Label) (append xs))) (labSem.code t1) =
SOME (LabAsm (Jump (Lab n m2)) (n2w 0) [] 0) /\
loc_to_pc k1 k2 (labSem.code t1) =
SOME (pc t1 + 1 + 1 + LENGTH (FILTER (negb ∘ is_Label) (append xs)) + 1) /\
code_installed (pc t1 + 1 + 1 + LENGTH (FILTER (negb ∘ is_Label) (append xs)) + 1)
(append ys) (labSem.code t1) /\
loc_to_pc n m2 (labSem.code t1) =
SOME (pc t1 + 1 + 1 + LENGTH (FILTER (negb ∘ is_Label) (append xs)) + 1 +
LENGTH (FILTER (negb ∘ is_Label) (append ys)))).
{ intros p2 k1 k2 ys nr2 m2 -> F2. clear -HciAll F2. rewrite F2 in HciAll. cbn [FST fst] in HciAll.
rewrite ?append_Append, ?append_List in HciAll. rewrite <- ?app_assoc in HciAll. cbn [app] in HciAll.
ci_split. repeat split; assumption. }
change (evaluate (prog0, dec_clock (set_var (link_reg t1) (Loc l1 l2) s))) with (evaluate (prog0, dec_clock s')) in He.
rewrite Ep in He. cbn beta iota zeta in He.
destruct res as [x|]; [|injection He as <- <-; congruence].
destruct x as [w|w|k|k|w| |f|].
- (* Result *)
destruct (negb (bool_decide (w = Loc l1 l2))) eqn:Ew; [injection He as <- <-; congruence|].
apply Bool.negb_false_iff, bool_decide_spec in Ew. subst w.
destruct (HPa ltac:(discriminate) ltac:(discriminate)) as (bP & ckP & tP & chargeP & bp & remainP & HpP). cbn [charge] in chargeP.
cbn [fc_post halt_view OPTION_MAP result_view] in HpP.
destruct HpP as (HevP & P1 & P2 & P3 & P4 & P5 & HpreP & _ & HwP).
rewrite T6 in HpreP. rewrite T1 in P1. rewrite T2 in P2. rewrite T3 in P3. rewrite T4 in P4. rewrite T5 in P5.
pose proof (loc_to_pc_isPREFIX _ _ _ _ _ (conj Hll HpreP)) as HllP.
destruct (HwP _ HllP) as [HpcP HsP].
assert (HsimP : forall K, labSem.evaluate (labSem.set_clock (labSem.clock t1 + (1 + ckP) + K) t1) =
labSem.evaluate (labSem.set_clock (labSem.clock tP + K) tP)).
{ intros K. replace (labSem.clock t1 + (1 + ckP) + K) with (labSem.clock t1 + 1 + (ckP + K)) by lia.
rewrite Hpre_sim, N.add_assoc. apply HevP. }
specialize (normal _ _ eq_refl Ec0 Ep).
destruct (normal false r s2 n l cs bs tP He Hr Ht HsP
ltac:(cbn [fst]; rewrite P1, P2, P3, P4, P5; exact Hcar)
ltac:(cbn [fst]; rewrite F1; cbn [FST fst]; rewrite <- HpcP;
exact (code_installed_isPREFIX _ _ _ _ (conj H1 HpreP)))
(every_is_some_loc_to_pc_prefix _ _ _ _ (conj Hev HpreP))) as (bR & ckR & tR & chargeR & boundR & remainR & HpR).
cbn [fst] in HpR. rewrite F1 in HpR. cbn [FST fst] in HpR.
cbn [snd] in boundR. rewrite total.
destruct handler as [[p2 [k1 k2]]|].
+ destruct HK as [K|]; [|discriminate (proj2 same eq_refl)].
destruct (call_rule_return_handled R F Q K r bP bR chargeP chargeR) as (e & chargeE & big).
destruct (flatten false p2 n m1 cs bs) as [ys [nr2 m2]] eqn:F2.
destruct (Hhd p2 k1 k2 ys nr2 m2 eq_refl F2) as (Hj & Hlk & Hcy & Hlm).
cbn [FST fst]. rewrite ?append_Append, ?append_List. rewrite <- ?app_assoc. cbn [app].
set (TAIL := LabAsm (Jump (Lab n m2)) (n2w 0) [] 0 :: Label k1 k2 0 :: append ys ++ [Label n m2 0]).
destruct r as [r'|].
* exists e, ((1 + ckP) + ckR), tR. split; [exact chargeE|]. split; [cbn [jump_over] in *; lia|]. split; [exact remainR|].
apply (post_step _ _ t1 tP _ _ (1 + ckP) _ (append xs ++ TAIL) _ _ _ HsimP); try congruence; try exact HpreP.
-- apply (post_lines _ _ _ _ _ (append xs)); [discriminate|exact HpR].
-- rewrite <- HpcP. subst TAIL. len_tac.
* pose proof HpR as HpR'. cbn [fc_post halt_view OPTION_MAP] in HpR'.
destruct HpR' as (_ & _ & _ & _ & _ & _ & HpreR & HpcR & HsR).
pose proof (isPREFIX_trans' _ _ _ HpreP HpreR) as Hpre1R.
pose proof (afa_isPREFIX _ _ _ _ (conj Hj Hpre1R)) as Hj'.
pose proof (loc_to_pc_isPREFIX _ _ _ _ _ (conj Hlm Hpre1R)) as Hlm'.
exists e, ((1 + ckP) + (ckR + (1 + 0))),
(upd_pc (pc t1 + 1 + 1 + LENGTH (FILTER (negb ∘ is_Label) (append xs)) + 1 +
LENGTH (FILTER (negb ∘ is_Label) (append ys))) tR). split; [exact chargeE|]. split; [cbn [jump_over] in *; lia|]. split; [intros bad; contradiction bad; reflexivity|].
apply (post_step _ _ t1 tP _ _ (1 + ckP) _ (append xs ++ TAIL) _ _ _ HsimP); try congruence; try exact HpreP.
-- eapply (post_trans _ _ _ _ _ _ _ _ (append xs) TAIL (append xs ++ TAIL)); [exact HpR| |].
++ eapply (post_jump_sub _ _ _ _ _ _ [] TAIL).
** eapply jump_taken; [|exact Hlm']. unfold asm_fetch. rewrite HpcR, <- HpcP. exact Hj'.
** apply post_refl, state_rel_with_pc, HsR.
** rewrite HpcR, <- HpcP. subst TAIL. len_tac.
++ rewrite LENGTH_FILTER_app. reflexivity.
-- rewrite <- HpcP. len_tac.
+ destruct HK as [K|]; [discriminate (proj1 same eq_refl)|].
destruct (call_rule_return R F Q r bP bR chargeP chargeR) as (e & chargeE & big).
exists e, ((1 + ckP) + ckR), tR. split; [exact chargeE|]. split; [cbn [jump_over] in *; lia|]. split; [exact remainR|]. cbn [FST fst]. rewrite ?append_Append, ?append_List. cbn [app].
apply (post_step _ _ t1 tP _ _ (1 + ckP) _ (append xs) _ _ _ HsimP HpR); try congruence; try exact HpreP.
* rewrite <- HpcP. len_tac.
- (* Exception *)
destruct handler as [[p2 [k1 k2]]|].
+ destruct (negb (bool_decide (w = Loc k1 k2))) eqn:Ew; [injection He as <- <-; congruence|].
apply Bool.negb_false_iff, bool_decide_spec in Ew. subst w.
destruct (HPa ltac:(discriminate) ltac:(discriminate)) as (bP & ckP & tP & chargeP & bp & remainP & HpP). cbn [charge] in chargeP.
cbn [fc_post halt_view OPTION_MAP result_view] in HpP.
destruct HpP as (HevP & P1 & P2 & P3 & P4 & P5 & HpreP & _ & HwP).
rewrite T6 in HpreP. rewrite T1 in P1. rewrite T2 in P2. rewrite T3 in P3. rewrite T4 in P4. rewrite T5 in P5.
destruct (flatten false p2 n m1 cs bs) as [ys [nr2 m2]] eqn:F2.
destruct (Hhd p2 k1 k2 ys nr2 m2 eq_refl F2) as (Hj & Hlk & Hcy & Hlm).
pose proof (loc_to_pc_isPREFIX _ _ _ _ _ (conj Hlk HpreP)) as HlkP.
destruct (HwP _ HlkP) as [HpcP HsP].
assert (HsimP : forall K, labSem.evaluate (labSem.set_clock (labSem.clock t1 + (1 + ckP) + K) t1) =
labSem.evaluate (labSem.set_clock (labSem.clock tP + K) tP)).
{ intros K. replace (labSem.clock t1 + (1 + ckP) + K) with (labSem.clock t1 + 1 + (ckP + K)) by lia.
rewrite Hpre_sim, N.add_assoc. apply HevP. }
cbn [call_args] in Hcah.
destruct HK as [K|]; [|discriminate (proj2 same eq_refl)].
specialize (exceptional p2 k1 k2 K eq_refl eq_refl _ _ eq_refl Ec0 Ep).
destruct (exceptional false r s2 n m1 cs bs tP He Hr Ht HsP
ltac:(cbn [fst]; rewrite P1, P2, P3, P4, P5; exact Hcah)
ltac:(cbn [fst]; rewrite F2; cbn [FST fst]; rewrite <- HpcP;
exact (code_installed_isPREFIX _ _ _ _ (conj Hcy HpreP)))
(every_is_some_loc_to_pc_prefix _ _ _ _ (conj Hev HpreP))) as (bH & ckH & tH & chargeH & boundH & remainH & HpH).
cbn [fst] in HpH. rewrite F2 in HpH. cbn [FST fst] in HpH.
cbn [snd] in boundH. rewrite total.
destruct (call_rule_raise_handled R F Q K r bP bH chargeP chargeH) as (e & chargeE & big).
exists e, ((1 + ckP) + ckH), tH. split; [exact chargeE|]. split; [cbn [jump_over] in *; lia|]. split; [exact remainH|]. cbn [FST fst].
rewrite ?append_Append, ?append_List. rewrite <- ?app_assoc. cbn [app].
apply (post_step _ _ t1 tP _ _ (1 + ckP) _ (append ys) _ _ _ HsimP HpH); try congruence; try exact HpreP.
* rewrite <- HpcP. len_tac.
+ injection He as <- <-.
destruct (HPa ltac:(discriminate) ltac:(discriminate)) as (bP & ckP & tP & chargeP & bp & remainP & HpP).
destruct HK as [K|]; [discriminate (proj1 same eq_refl)|]. destruct (call_rule_raise R F Q w bP chargeP) as (e & chargeE & big).
destruct (priced_tail_post ckP (Some (Exception w)) sP t1 t1' 1 (append (FST (flatten t (Call (Some (ret_handler, (link_reg t1, (l1, l2)))) dest None) n l cs bs)))
_ n cs bs _ _ _ eq_refl Hpre_sim T1 T2 T3 T4 T5 ltac:(rewrite T6; apply isPREFIX_REFL)
(ex_intro _ ckP (ex_intro _ tP (conj (N.le_refl ckP) (conj remainP HpP))))) as (ck & t2 & le & remain & post).
exists e,ck,t2. split; [exact chargeE|]. split; [rewrite total; unfold spent in *; lia|]. split; [exact remain|].
cbn [fst flatten] in post. rewrite F1 in post. exact post.
- injection He as <- <-; congruence.
- injection He as <- <-; congruence.
- injection He as <- <-.
destruct (HPa ltac:(discriminate) ltac:(discriminate)) as (bP & ckP & tP & chargeP & bp & remainP & HpP).
destruct (call_rule_halt R F Q HK (Some (stackSem.Halt w)) bP ltac:(discriminate) chargeP ltac:(discriminate)) as (e & chargeE & big).
destruct (priced_tail_post ckP (Some (stackSem.Halt w)) sP t1 t1' 1 (append (FST (flatten t (Call (Some (ret_handler, (link_reg t1, (l1, l2)))) dest handler) n l cs bs)))
_ n cs bs _ _ _ eq_refl Hpre_sim T1 T2 T3 T4 T5 ltac:(rewrite T6; apply isPREFIX_REFL)
(ex_intro _ ckP (ex_intro _ tP (conj (N.le_refl ckP) (conj remainP HpP))))) as (ck & t2 & le & remain & post).
exists e,ck,t2. split; [exact chargeE|]. split; [rewrite total; unfold spent in *; lia|]. split; [exact remain|].
cbn [fst flatten] in post. rewrite F1 in post. exact post.
- injection He as <- <-; congruence.
- injection He as <- <-.
destruct (HPa ltac:(discriminate) ltac:(discriminate)) as (bP & ckP & tP & chargeP & bp & remainP & HpP).
destruct (call_rule_halt R F Q HK (Some (FinalFFI f)) bP ltac:(discriminate) chargeP ltac:(discriminate)) as (e & chargeE & big).
destruct (priced_tail_post ckP (Some (FinalFFI f)) sP t1 t1' 1 (append (FST (flatten t (Call (Some (ret_handler, (link_reg t1, (l1, l2)))) dest handler) n l cs bs)))
_ n cs bs _ _ _ eq_refl Hpre_sim T1 T2 T3 T4 T5 ltac:(rewrite T6; apply isPREFIX_REFL)
(ex_intro _ ckP (ex_intro _ tP (conj (N.le_refl ckP) (conj remainP HpP))))) as (ck & t2 & le & remain & post).
exists e,ck,t2. split; [exact chargeE|]. split; [rewrite total; unfold spent in *; lia|]. split; [exact remain|].
cbn [fst flatten] in post. rewrite F1 in post. exact post.
- injection He as <- <-; congruence.
Qed.




(** The form that the soundness induction asks for. *)
Theorem credited_call_step R q lr l1 l2 dest h F Q HK s :
(forall p,find_code dest (regs s \\ lr) (code s)=Some p -> clock s<>0 ->
credited R F (p,dec_clock (set_var lr (Loc l1 l2) s))) ->
(forall p res u,find_code dest (regs s \\ lr) (code s)=Some p -> clock s<>0 ->
evaluate(p,dec_clock (set_var lr (Loc l1 l2) s))=(res,u) -> credited R Q (q,u)) ->
match h,HK with
| None,None=>True
| Some(k,(k1,k2)),Some K=>forall p res u,find_code dest (regs s \\ lr) (code s)=Some p -> clock s<>0 ->
evaluate(p,dec_clock (set_var lr (Loc l1 l2) s))=(res,u) -> credited R K (k,u)
| _,_=>False end ->
credited R (call_rule R F Q HK) (Call (Some(q,(lr,(l1,l2)))) dest h,s).
Proof.
intros callee normal exceptional. apply credited_returning_call_at.
- destruct h as [(k & k1 & k2)|], HK as [K|]; try contradiction exceptional; split; congruence.
- exact callee.
- intros p u E C0 V. exact (normal p _ u E C0 V).
- intros k k1 k2 K -> -> p u E C0 V. exact (exceptional p _ u E C0 V).
Qed.
End AmortizedFlatten.
End Qz69.

Module Qz6a.
Import Base Classical.
Import Setoid.
Import arithmetic.
Import list rich_list.
Import extra list_to_set.
Import option pair.
Import combin.
Import words alignment byte.
Import lemmas.
Import pred_set.
Import set_sep.
Import finite_map alist sptree.
Import llist.
Import lprefix_lub.
Import binary_ieee machine_ieee.
Import mlstring.
Import misc.
Import ffi.

Import asm.

Import backend_common labLang.
Import labSem labProps.
Import stack_to_lab.
Import stackLang.


Import stackSem stackProps.


Import wordLang (word_loc, Word, Loc).
Import wordSem (buffer, buffer_flush, buffer_write, mem_load_byte_aux,
mem_store_byte_aux, mem_load_32, mem_store_32, write_bytearray).
Open Scope N_scope.


Import stack_to_labProof.
Open Scope N_scope.
Import ZArith.
Import Qz4e Qz4f Qz50 Qz51 Qz52 Qz53.
Import Qz64 Qz65 Qz66 Qz67 Qz68 Qz69.
Import Qz60 Qz5f.

Lemma zle_refl x : zle x x.
Proof. destruct x; cbn; [lia|exact Logic.I]. Qed.
Lemma zle_trans x y z : zle x y -> zle y z -> zle x z.
Proof. destruct x,y,z; cbn; try tauto; lia. Qed.
Lemma ple_refl P : ple P P.
Proof. repeat split; intros; apply zle_refl. Qed.
Lemma ple_trans P Q S1 : ple P Q -> ple Q S1 -> ple P S1.
Proof.
intros (A1 & A2 & A3 & A4 & A5 & A6) (B1 & B2 & B3 & B4 & B5 & B6).
repeat split; intros; eapply zle_trans; eauto.
Qed.
Lemma bind_some {A B} (x:option A) (f:A->option B) y : bind x f=Some y -> exists v,x=Some v /\ f v=Some y.
Proof. destruct x as [v|]; cbn; intro H; [exists v; auto|discriminate H]. Qed.

Section CoveredState.
Context {a : N} {c ffi_t : Type}.
Implicit Types (s : stackSem.state a c ffi_t).
Variables (R:Z) (T:table).

(** Installed code and the empty compile oracle survive a run. *)
Lemma credited_state_step p s r u : evaluate(p,s)=(r,u) -> credited_state R T s -> credited_state R T u.
Proof.
intros E [C O]. destruct (evaluate_code_bitmaps p s r u E) as (k & Eo & Ec & _).
split.
- intros n q L; rewrite Ec in L; apply stack_allocProof.lookup_FOLDL_union_IMP in L as [L|(tab & M & L)]; [exact (C n q L)|].
apply in_map_iff in M as (x & <- & M); apply In_GENLIST_iff in M as (i & bound & ->).
cbn in L; rewrite O in L; discriminate.
- intro i; rewrite Eo; unfold shift_seq; apply O.
Qed.
(** The body found at a label or through a register is within the price of the target. *)
Lemma whole_covered s i p F : credited_state R T s -> lookup i (code s)=Some p -> whole T i=Some F ->
exists C,cost R T p=Some C /\ ple C F.
Proof.
intros [K _] L W. destruct (K i p L) as [(C & P & E & W' & le & _) _].
rewrite W in W'; injection W' as <-. exists C; auto.
Qed.
Lemma any_covered s i p F : credited_state R T s -> lookup i (code s)=Some p -> any T=Some F ->
exists C,cost R T p=Some C /\ ple C F.
Proof.
intros [K _] L W. destruct (K i p L) as [(C & P & E & W' & le & up) _].
exists C; split;[exact E|exact (ple_trans _ _ _ le (up F W))].
Qed.
Lemma raw_covered s i x y F : credited_state R T s -> lookup i (code s)=Some (Seq x y) -> raw T i=Some F ->
exists C,cost R T y=Some C /\ ple C F.
Proof. intros [K _] L W. exact (proj2 (K i _ L) x y F eq_refl W). Qed.
Lemma target_covered s (regs:fmap N (word_loc a)) (dest:(N+N)%type) p F : credited_state R T s ->
find_code dest regs (code s)=Some p -> target T dest=Some F -> exists C,cost R T p=Some C /\ ple C F.
Proof.
intros K. destruct dest as [i|reg]; cbn [find_code target]; [apply whole_covered; exact K|].
destruct (FLOOKUP regs reg) as [[|loc k]|]; try discriminate.
destruct (k=?0); [apply any_covered; exact K|discriminate].
Qed.
End CoveredState.

Section Induction.
Context {a : N} {c ffi_t : Type}.
Implicit Types (s : stackSem.state a c ffi_t).
Variables (R:Z) (T:table).
Hypothesis pos : (0<=R)%Z.

Definition compound (p:prog a) : bool := match p with
| Seq _ _ | If _ _ _ _ _ | Loop _ | Call _ _ _ | RawCall _ | JumpLower _ _ _=>true | _=>false end.

Hypothesis leaf : forall p s P, compound p=false -> cost R T p=Some P -> credited R P (p,s).
Hypothesis seq : forall c1 c2 P Q s, credited R P (c1,s) ->
(forall u,evaluate(c1,s)=(None,u) -> credited R Q (c2,u)) -> credited R (pthen P Q) (Seq c1 c2,s).
Hypothesis cond : forall cmp r1 ri c1 c2 P Q s, credited R P (c1,s) -> credited R Q (c2,s) ->
credited R (if_rule c1 c2 P Q) (If cmp r1 ri c1 c2,s).
Hypothesis loop : forall c1 B P s, loop_rule R B=Some P -> credited R B (c1,s) ->
(forall res u,evaluate(c1,s)=(res,u) -> cont_loop res=true -> clock u<>0 -> credited R P (Loop c1,dec_clock u)) ->
credited R P (Loop c1,s).
Hypothesis tail : forall dest F s,
(forall p,find_code dest (regs s) (code s)=Some p -> clock s<>0 -> credited R F (p,dec_clock s)) ->
credited R (tail_rule R F) (Call None dest None,s).
Hypothesis rawc : forall dest F s,
(forall x y,lookup dest (code s)=Some (Seq x y) -> clock s<>0 -> credited R F (y,dec_clock s)) ->
credited R (tail_rule R F) (RawCall dest,s).
Hypothesis lower : forall r1 r2 dest F s,
(forall p,lookup dest (code s)=Some p -> clock s<>0 -> credited R F (p,dec_clock s)) ->
credited R (lower_rule R F) (JumpLower r1 r2 dest,s).
Hypothesis call : forall q lr l1 l2 dest h F Q H s,
(forall p,find_code dest (regs s \\ lr) (code s)=Some p -> clock s<>0 ->
credited R F (p,dec_clock (set_var lr (Loc l1 l2) s))) ->
(forall p res u,find_code dest (regs s \\ lr) (code s)=Some p -> clock s<>0 ->
evaluate(p,dec_clock (set_var lr (Loc l1 l2) s))=(res,u) -> credited R Q (q,u)) ->
match h,H with
| None,None=>True
| Some(k,(k1,k2)),Some K=>forall p res u,find_code dest (regs s \\ lr) (code s)=Some p -> clock s<>0 ->
evaluate(p,dec_clock (set_var lr (Loc l1 l2) s))=(res,u) -> credited R K (k,u)
| _,_=>False end ->
credited R (call_rule R F Q H) (Call (Some(q,(lr,(l1,l2)))) dest h,s).

Theorem cost_sound_from : forall (x:prog a*stackSem.state a c ffi_t) C,
cost R T (fst x)=Some C -> credited_state R T (snd x) -> credited R C x.
Proof.
intros x; induction x as [[p s] IH] using (well_founded_induction eval_lt_wf).
intros C E K; cbn [fst snd] in *.
assert (short : forall (q:prog a) (u:stackSem.state a c ffi_t) D, clock u <= clock s -> (psize q < psize p)%nat ->
cost R T q=Some D -> credited_state R T u -> credited R D (q,u)).
{ intros q u D le S. apply (IH (q,u)). destruct (N.eq_dec (clock u) (clock s)); [right;split;assumption|left;cbn;lia]. }
assert (early : forall (q:prog a) (u:stackSem.state a c ffi_t) D F, clock u < clock s ->
cost R T q=Some D -> ple D F -> credited_state R T u -> credited R F (q,u)).
{ intros q u D F lt D' le U. apply (credited_mono R D F); [exact le|]. apply (IH (q,u));[left;exact lt|exact D'|exact U]. }
clear IH. destruct p; try (apply leaf; [reflexivity|exact E]).
all: cbn [cost] in E.
- match type of E with context [target T ?d]=>set (dest:=d) in * end.
destruct o as [[q [lr [l1 l2]]]|].
+ apply bind_some in E as (F & EF & E). apply bind_some in E as (Q & EQ & E).
assert (after_call : forall (p:prog a) res (u:stackSem.state a c ffi_t) (q':prog a) D, cost R T q'=Some D -> clock s<>0 ->
evaluate(p,dec_clock (set_var lr (Loc l1 l2) s))=(res,u) -> credited R D (q',u)).
{ intros p res u q' D ED nz Ev. eapply early; [|exact ED|apply ple_refl|eapply credited_state_step;[exact Ev|exact K]].
pose proof (evaluate_clock _ _ _ _ Ev) as le; cbn [set_var set_regs dec_clock set_clock clock] in le; lia. }
assert (body : forall p,find_code dest (regs s \\ lr) (code s)=Some p -> clock s<>0 ->
credited R F (p,dec_clock (set_var lr (Loc l1 l2) s))).
{ intros p L nz. destruct (target_covered _ _ _ _ _ _ _ K L EF) as (D & ED & le).
eapply early; [cbn [set_var set_regs dec_clock set_clock clock];lia|exact ED|exact le|exact K]. }
destruct o0 as [[h [k1 k2]]|].
* apply bind_some in E as (H & EH & E). injection E as <-.
apply call; [exact body|intros;eapply after_call;eassumption|intros;eapply after_call;eassumption].
* injection E as <-. apply call; [exact body|intros;eapply after_call;eassumption|exact Logic.I].
+ destruct o0; [discriminate E|]. apply bind_some in E as (F & EF & E). injection E as <-. apply tail.
intros p L nz. destruct (target_covered _ _ _ _ _ _ _ K L EF) as (D & ED & le).
eapply early;[cbn [dec_clock set_clock clock];lia|exact ED|exact le|exact K].
- apply bind_some in E as (P & EP & E). apply bind_some in E as (Q & EQ & E). injection E as <-. apply seq.
+ eapply short; [lia|cbn;lia|exact EP|exact K].
+ intros u Ev. eapply short; [eapply evaluate_clock;exact Ev|cbn;lia|exact EQ|eapply credited_state_step;eassumption].
- apply bind_some in E as (P & EP & E). apply bind_some in E as (Q & EQ & E). injection E as <-. apply cond;
eapply short; [lia|cbn;lia|exact EP|exact K|lia|cbn;lia|exact EQ|exact K].
- pose proof E as whole_loop. apply bind_some in E as (B & EB & E). apply (loop _ B); [exact E|eapply short; [lia|cbn;lia|exact EB|exact K]|].
intros res u Ev cont nz. eapply early; [pose proof (evaluate_clock _ _ _ _ Ev);cbn [dec_clock set_clock clock];lia|exact whole_loop|apply ple_refl|].
change (credited_state R T u); eapply credited_state_step;eassumption.
- apply bind_some in E as (F & EF & E). injection E as <-. apply lower.
intros p L nz. destruct (whole_covered _ _ _ _ _ _ K L EF) as (D & ED & le).
eapply early;[cbn [dec_clock set_clock clock];lia|exact ED|exact le|exact K].
- apply bind_some in E as (F & EF & E). injection E as <-. apply rawc.
intros x y L nz. destruct (raw_covered _ _ _ _ _ _ _ K L EF) as (D & ED & le).
eapply early;[cbn [dec_clock set_clock clock];lia|exact ED|exact le|exact K].
Qed.
End Induction.

(** A priced program obeys its price at every outcome, for any code whose table is checked. *)
Theorem cost_sound {a c ffi_t} R T : (0<=R)%Z -> forall (x:prog a*stackSem.state a c ffi_t) C,
cost R T (fst x)=Some C -> credited_state R T (snd x) -> credited R C x.
Proof.
intro pos. apply cost_sound_from.
- intros p s P N E. apply (credited_leaf R T); [exact pos| |exact E].
destruct p; try reflexivity; try discriminate N; discriminate E.
- intros; apply credited_seq; assumption.
- intros; apply credited_if; assumption.
- intros c1 B P s; apply credited_loop.
- intros; apply credited_Call_none; assumption.
- intros; apply credited_RawCall; assumption.
- intros; apply credited_JumpLower; assumption.
- intros; apply credited_call_step; assumption.
Qed.
End Qz6a.

Module Qz6b.
Import Base Classical.
Import Setoid.
Import arithmetic.
Import list rich_list.
Import extra list_to_set.
Import option pair.
Import combin.
Import words alignment byte.
Import lemmas.
Import pred_set.
Import set_sep.
Import finite_map alist sptree.
Import llist.
Import lprefix_lub.
Import binary_ieee machine_ieee.
Import mlstring.
Import misc.
Import ffi.

Import asm.

Import backend_common labLang.
Import labSem labProps.
Import stack_to_lab.
Import stackLang.


Import stackSem stackProps.


Import wordLang (word_loc, Word, Loc).
Import wordSem (buffer, buffer_flush, buffer_write, mem_load_byte_aux,
mem_store_byte_aux, mem_load_32, mem_store_32, write_bytearray).
Open Scope N_scope.


Import stack_to_labProof.
Open Scope N_scope.
Import Qz4e Qz4f Qz5f Qz60 Qz6a.
Import ZArith.

(** The whole run enters [start] by a tail call.  It halts there, or it
    returns to [stub], which halts.  B covers what the clock does not pay.
    The first clock tick pays 1+R. *)
Definition entry_ok (R:N) (T:table) (start stub B:N) : bool := match whole T start with
| None=>false
| Some P=>(match p_halt P with None=>true | Some h=>(h<=?Z.of_N B+Z.of_N R+1)%Z end &&
match p_return P with None=>true | Some b=>
match whole T stub with None=>false | Some Q=>
match p_halt Q with None=>true | Some d=>(b+d<=?Z.of_N B+Z.of_N R+1)%Z end end end)%bool end.

Section Entry.
Context {a : N} {c ffi_t : Type}.
Implicit Types (s : stackSem.state a c ffi_t) (t : labSem.state a c ffi_t).

Variable (R:N) (T:table).
Hypothesis sound : forall p s C,credited_state (Z.of_N R) T s -> cost (Z.of_N R) T p=Some C ->
credited (Z.of_N R) C (p,s).






End Entry.
End Qz6b.

Module Qz6c.
Import Base Classical.
Import Setoid.
Import arithmetic.
Import list rich_list.
Import extra list_to_set.
Import option pair.
Import combin.
Import words alignment byte.
Import lemmas.
Import pred_set.
Import set_sep.
Import finite_map alist sptree.
Import llist.
Import lprefix_lub.
Import binary_ieee machine_ieee.
Import mlstring.
Import misc.
Import ffi.

Import asm.

Import backend_common labLang.
Import labSem labProps.
Import stack_to_lab.
Import stackLang.


Import stackSem stackProps.


Import wordLang (word_loc, Word, Loc).
Import wordSem (buffer, buffer_flush, buffer_write, mem_load_byte_aux,
mem_store_byte_aux, mem_load_32, mem_store_32, write_bytearray).
Open Scope N_scope.


Import stack_to_labProof.
Open Scope N_scope.
Import Qz4e Qz4f Qz5f Qz60 Qz6a Qz62 Qz6b.
Import ZArith FMapPositive.

(** The entry condition on the literal table.  The run may return to any
    listed function that halts, so B covers all of their halt entries. *)



Lemma whole_listed d i P : whole (table_of d) i=Some P -> exists F,List.In (i,P,F) (rows d).
Proof.
unfold table_of, index_of; cbn [whole]. induction (rows d) as [|[[j Q] G] l IH]; cbn [List.fold_right].
- rewrite PositiveMap.gempty. discriminate.
- destruct (N.eq_dec i j) as [->|ne].
+ rewrite PositiveMap.gss. intros E. injection E as <-. exists G. left. reflexivity.
+ rewrite PositiveMap.gso by (intros E; apply ne; apply (f_equal N.pos) in E; rewrite !N.succ_pos_spec in E; lia).
intros E. destruct (IH E) as [F M]. exists F. right. exact M.
Qed.



Section EntryAll.
Context {a : N} {c ffi_t : Type}.
Variable (R:N) (d:table_data).

Lemma sound p (s:stackSem.state a c ffi_t) C : credited_state (Z.of_N R) (table_of d) s ->
cost (Z.of_N R) (table_of d) p=Some C -> credited (Z.of_N R) C (p,s).
Proof. intros K E. exact (cost_sound (Z.of_N R) (table_of d) (N2Z.is_nonneg R) (p,s) C E K). Qed.



(** What a guest instance uses: two computations on the literal table. *)


End EntryAll.

(** The condition computes; the base below is the least one for R=5. *)
End Qz6c.

Module Qz6d.
Import Base Classical.
Import Setoid.
Import arithmetic.
Import list rich_list.
Import extra list_to_set.
Import option pair.
Import combin.
Import words alignment byte.
Import lemmas.
Import pred_set.
Import set_sep.
Import finite_map alist sptree.
Import llist.
Import lprefix_lub.
Import binary_ieee machine_ieee.
Import mlstring.
Import misc.
Import ffi.

Import asm.

Import backend_common labLang.
Import labSem labProps.
Import stack_to_lab.
Import stackLang.


Import stackSem stackProps.


Import wordLang (word_loc, Word, Loc).
Import wordSem (buffer, buffer_flush, buffer_write, mem_load_byte_aux,
mem_store_byte_aux, mem_load_32, mem_store_32, write_bytearray).
Open Scope N_scope.


Import stack_to_labProof.
Open Scope N_scope.
Import Qz4e Qz4f Qz50 Qz51 Qz52 Qz53 Qz54.
Import Qz55.

Import Qz2e.

Import Qz56.


Import Qz62 Qz6c Qz5e.
Import ZArith.
Local Opaque StackNames.renamed.

(** The entry of the guest for any table of signatures that passes the two
    computations.  Both are facts about literals: prove them as standalone
    lemmas with the vm cast and pass the names. *)



(** The guest: 1845 Lab instructions for each Stack clock tick, none more. *)
End Qz6d.

Module Qz6e.
Import Base Classical.
Import arithmetic.
Import list rich_list.
Import extra list_to_set.
Import option pair.
Import combin.
Import words alignment byte bitstring.
Import pred_set.
Import finite_map alist sptree.
Import llist.
Import lprefix_lub.
Import mlstring.
Import misc.
Import ffi.
Import asm.

Import wordLang(word_loc(..)).
Import pan_common crepLang loopLang crep_to_loop.

Import pan_commonProps loopSem loopProps.

Open Scope N_scope.

Import crep_to_loopProof.

Import Qz1.

Import Qz2.
Import Qz9 Qz2a Qz25 Qz15 Qz26.
Import string.
Import crep_arith.
Import crep_arithProof pan_to_wordProof.
Import riscv_target.
Import SourceSemantics SourceDeclarations.
Import HostMemory.
Import FrontendCrep FrontendLoops.
Open Scope hol_string_scope.
Import Qz2d Qz2b.



Import FrontendWords.
Import Qz2e Qz2f.
Import WordPipeline CompilerConfig.
Import consts.
Import BaselineCompiler.
Import Qz30 Qz3a.



Import Qz3b Qz3c.

Import stackSem.
Import Qz3d Qz3f Qz3e ExactAllocation.

Import Qz41 Qz49 Qz4a AllocationInit Qz4c.



Import Qz4d Qz58.



Import Qz59.
Import Qz5d Qz5e Qz6d.
(** Stack clock for each unit of optimized Word fuel, as renamed_run_word of
    IRBackend states it.  When that bound changes, this line changes. *)
Definition word_factor := 6.

(** The Stack to Lab step at any rate after the frontend of IRBackend. *)
End Qz6e.

Module Qz6f.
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
Import Qza.
Open Scope N_scope.

Import Qzb.

Import Qzc.
Import Ast.
Import string.

Import panProps.
Import Qzd Qzf Qz10 Qze.

Import Qz11.
Import Qz12.


Import Qz14 Qz13 Qz16.
Local Opaque guest_table guestAst.



(** A step visits a source statement or an expression node. Each expression
    operand is charged even on a path that faults during operand evaluation. *)
Fixpoint operand_steps (e : exp 64) : N :=
let sum xs := fold_right (fun x k => operand_steps x + k) 0 xs in
match e with
| panLang.RStruct xs | Op _ xs | Panop _ xs => 1+sum xs
| panLang.NStruct _ fields => 1+fold_right (fun field k => operand_steps (snd field)+k) 0 fields
| RField _ x | NField _ x | panLang.Load _ x | Load32 x | LoadByte x => 1+operand_steps x
| Cmp _ x y | panLang.Shift _ x y => 1+operand_steps x+operand_steps y
| _ => 1 end.

Definition statement_steps (p : prog 64) : N := 1+match p with
| Dec _ _ e _ | Assign _ _ e | If e _ _ | While e _ | Raise _ e | panLang.Return e
| ShMemLoad _ _ _ e => operand_steps e
| Store e v | Store32 e v | StoreByte e v | ShMemStore _ e v => operand_steps e+operand_steps v
| Primitive _ _ xs | Call _ _ xs | DecCall _ _ _ xs _ =>
fold_right (fun x k => operand_steps x+k) 0 xs
| ExtCall _ x y z t => operand_steps x+operand_steps y+operand_steps z+operand_steps t
| _ => 0 end.

Definition sum_grades l r := both_cost N.add l r.
Definition prefix_grade n := option_map (N.add n).
Fixpoint block_bound (charge : prog 64 -> N) (p : prog 64) : option N :=
prefix_grade (charge p) (match p with
| Dec _ _ _ q => block_bound charge q
| Seq x y => sum_grades (block_bound charge x) (block_bound charge y)
| If _ x y => both_cost N.max (block_bound charge x) (block_bound charge y)
| While _ _ | Call _ _ _ | DecCall _ _ _ _ _ => None
| _ => Some 0 end).

(** The dynamic grade follows the same branch, declaration, and sequencing
    decisions as panSem.evaluate. The local charge is a parameter so this
    rule can also be instantiated with costs for a compiler pass. *)
Fixpoint block_run {F} (charge : prog 64 -> N) (p : prog 64) (s : state 64 F) : option N :=
prefix_grade (charge p) (match p with
| Dec x sh e q => match eval s e with
| Some v => if bool_decide (sh=shape_of v) then block_run charge q (set_locals (locals s |+ (x,v)) s) else Some 0
| None => Some 0 end
| Seq x y => match evaluate (x,s) with
| (None,t) => sum_grades (block_run charge x s) (block_run charge y t)
| _ => block_run charge x s end
| If e x y => match eval s e with
| Some (Val (Word w)) => if negb (bool_decide (w=n2w 0)) then block_run charge x s else block_run charge y s
| _ => Some 0 end
| While _ _ | Call _ _ _ | DecCall _ _ _ _ _ => None
| _ => Some 0 end).

Theorem block_bound_sound {F} charge p n :
block_bound charge p = Some n -> forall s : state 64 F,
exists k, block_run charge p s = Some k /\ k <= n.
Proof.
revert n. induction p; try rename n into fname; intros n H st; cbn [block_bound prefix_grade] in H; try discriminate H;
cbn [block_run prefix_grade]; try solve [injection H as <-; eexists; split; [reflexivity|lia]].
- destruct (block_bound charge p) as [subcost|] eqn:B; [|discriminate H]; injection H as <-.
destruct (eval st e) as [value|]; [destruct (bool_decide _)|]; try (eexists; split; [reflexivity|lia]).
destruct (IHp _ eq_refl (set_locals (locals st |+ (m,value)) st)) as [k [-> le]].
eexists; split; [reflexivity|lia].
- destruct (block_bound charge p1) as [a|], (block_bound charge p2) as [b|]; try discriminate H.
injection H as <-. destruct (IHp1 _ eq_refl st) as [x [X le]].
destruct (evaluate (p1,st)) as [[r|] t]; rewrite X; [eexists; split; [reflexivity|lia]|].
destruct (IHp2 _ eq_refl t) as [y [-> ly]]. eexists; split; [reflexivity|lia].
- destruct (block_bound charge p1) as [a|], (block_bound charge p2) as [b|]; try discriminate H.
injection H as <-. destruct (eval st e) as [[[w]|fs|nm fs]|]; try (eexists; split; [reflexivity|lia]).
destruct (negb _); [destruct (IHp1 _ eq_refl st) as [k [-> L]]|destruct (IHp2 _ eq_refl st) as [k [-> L]]];
eexists; split; [reflexivity|lia|reflexivity|lia].
Qed.
End Qz6f.

Module Qz70.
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
Import Qza.
Open Scope N_scope.

Import Qzb.

Import Qzc.
Import Ast.
Import string.

Import panProps.
Import Qzd Qzf Qz10 Qze.

Import Qz11.
Import Qz12.


Import Qz14 Qz13 Qz16.
Local Opaque guest_table guestAst.



Import Qz6f Qz19.

Definition enters_loop {F} g (s : state 64 F) :=
match eval s g with
| Some (Val (Word w)) => negb (bool_decide (w=n2w 0)) && negb (clock s =? 0)
| _ => false end.
Definition repeats_loop (r : option (panSem.result 64)) :=
match r with None | Some panSem.Continue => true | _ => false end.

Inductive loop_work {F} (charge : prog 64 -> N) g b : state 64 F -> N -> Prop :=
| work_guard s : enters_loop g s = false -> loop_work charge g b s (charge (While g b))
| work_exit s r t k : enters_loop g s = true ->
evaluate (b,dec_clock s) = (r,t) -> block_run charge b (dec_clock s) = Some k ->
repeats_loop r = false -> loop_work charge g b s (charge (While g b)+k)
| work_next s r t k n : enters_loop g s = true ->
evaluate (b,dec_clock s) = (r,t) -> block_run charge b (dec_clock s) = Some k ->
repeats_loop r = true -> loop_work charge g b t n -> loop_work charge g b s (charge (While g b)+k+n).

Theorem loop_work_bound {F} charge g b price : block_bound charge b = Some price ->
forall s : state 64 F, let gc := charge (While g b) in
exists k, loop_work charge g b s k /\
k <= gc+(gc+price)*(clock s-clock (snd (evaluate (While g b,s)))).
Proof.
intros bound s. cbv zeta. remember (clock s) as ticks eqn:R. revert s R.
induction ticks as [ticks IH] using (well_founded_induction N.lt_wf_0).
intros s ->.
destruct (enters_loop g s) eqn:enter.
2: eexists; split; [apply work_guard; exact enter|nia].
pose proof enter as guard. unfold enters_loop in guard.
destruct (eval s g) as [[[w]|fs|nm fs]|] eqn:G; try discriminate guard.
apply Bool.andb_true_iff in guard as [take clk]. apply Bool.negb_true_iff in clk. apply N.eqb_neq in clk.
destruct (block_bound_sound _ _ _ bound (dec_clock s)) as [k [K small]].
destruct (evaluate (b,dec_clock s)) as [r t] eqn:E.
pose proof (evaluate_clock _ _ _ _ E) as B. cbn [clock dec_clock set_clock] in B.
assert (step : clock t < clock s) by lia.
assert (unroll : evaluate (While g b,s) =
match r with None | Some panSem.Continue => evaluate (While g b,t)
| Some panSem.Break => (None,t) | _ => (r,t) end).
{ rewrite (evaluate_eqn (While g b)); cbn [evaluate_body]. rewrite G,take.
apply N.eqb_neq in clk. rewrite clk,fix_clock_evaluate,E. reflexivity. }
destruct (repeats_loop r) eqn:repeat.
- destruct (IH (clock t) step t eq_refl) as [n [work N]].
eexists; split; [eapply work_next; eassumption|]. rewrite unroll.
assert (final_le : clock (snd (evaluate (While g b,t))) <= clock t).
{ destruct (evaluate (While g b,t)) as [o u] eqn:ev. exact (evaluate_clock _ _ _ _ ev). }
destruct r as [res|]; [destruct res|]; try discriminate repeat; cbn [snd]; nia.
- eexists; split; [eapply work_exit; eassumption|]. rewrite unroll.
destruct r as [res|]; [destruct res|]; try discriminate repeat; cbn [snd]; nia.
Qed.




Definition copy_guard : exp 64 := Cmp Lower (Var Local (strlit "i")) (Var Local (strlit "len")).
End Qz70.

Module Qz71.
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
Import Qza.
Open Scope N_scope.

Import Qzb.

Import Qzc.
Import Ast.
Import string.

Import panProps.
Import Qzd Qzf Qz10 Qze.

Import Qz11.
Import Qz12.


Import Qz14 Qz13 Qz16.
Local Opaque guest_table guestAst.



Import Qz1b Qz1e Qz23 Qz22.
Import Qz1a Qz15.
Import SourceSemantics.
Import HostMemory.
Import Qz24.
Import ffi.
Import semanticsProps.
Local Opaque guest_table guestAst main_body startup_tree.

Import Qz25.
Lemma term_seq {F} p q m n : @terminating_budget F p m -> @terminating_budget F q n ->
@terminating_budget F (Seq p q) (m+n).
Proof.
intros P Q s r t M E good. rewrite evaluate_eqn in E; cbn [evaluate_body] in E; rewrite fix_clock_evaluate in E.
destruct (evaluate (p,s)) as [[v|] u] eqn:L.
- injection E as <- <-. specialize (P _ _ _ M L good); lia.
- specialize (P _ _ _ M L ltac:(discriminate)).
specialize (Q _ _ _ (mapped_preserved _ _ _ _ L M) E good). lia.
Qed.
Lemma term_decl {F} key sh e p n : @terminating_budget F p n -> @terminating_budget F (Dec key sh e p) n.
Proof.
intros P s r t M E good. rewrite evaluate_eqn in E; cbn [evaluate_body] in E.
destruct (eval s e); [|injection E as <- <-; lia]. destruct (bool_decide _); [|injection E as <- <-; lia].
destruct (evaluate (p,_)) as [o u] eqn:L. injection E as <- <-. match type of L with evaluate (_,?entry) = _ => exact (P entry _ _ M L good) end.
Qed.
Lemma term_checked_callee {F} f params body ret n :
FLOOKUP guest_table f = Some (params,(body,ret)) -> @terminating_budget F body n ->
@terminating_callee F f n.
Proof. intros decl B args p ls sh E. unfold lookup_code in E; rewrite decl in E. destruct (_ && _)%bool;
[injection E as <- <- <-; exact B|discriminate E]. Qed.
Lemma term_bind {F} key shape f args tail m n :
@terminating_callee F f m -> @terminating_budget F tail n -> @terminating_budget F (DecCall key shape f args tail) (1+m+n).
Proof.
intros P Q s r t M E good. rewrite evaluate_eqn in E; cbn [evaluate_body] in E.
destruct (extra.OPT_MMAP _ _) as [vs|]; [|injection E as <- <-; lia].
rewrite (proj1 M) in E. destruct (lookup_code _ _ _) as [[p [ls sh]]|] eqn:L; [|injection E as <- <-; lia].
destruct (clock s =? 0) eqn:Z; [apply N.eqb_eq in Z; lia|]. apply N.eqb_neq in Z. rewrite fix_clock_evaluate in E.
destruct (evaluate (p,set_locals ls (dec_clock s))) as [o u] eqn:A.
assert (callee_ok : o<>Some panSem.TimeOut) by (intros ->; injection E as <- _; contradiction).
specialize (P _ _ _ _ L (set_locals ls (dec_clock s)) _ _ M A callee_ok). cbn [clock set_locals dec_clock set_clock] in P.
destruct o as [res|]; [|injection E as <- <-; lia].
destruct res; try solve [injection E as <- <-; cbn [clock empty_locals set_locals]; lia].
destruct (_ && _)%bool; [|injection E as <- <-; lia].
match type of E with context [evaluate (tail,?u')] => destruct (evaluate (tail,u')) as [ret st] eqn:B end.
injection E as <- <-. match type of B with evaluate (_,?entry) = _ => specialize (Q entry _ _ (mapped_preserved _ _ _ _ A M) B good) end.
cbn [clock set_var set_locals] in *; lia.
Qed.
Lemma term_simple_call {F} typ f args m :
(match typ with Some (_,Some _) => False | _ => True end) ->
@terminating_callee F f m -> @terminating_budget F (Call typ f args) (1+m).
Proof.
intros plain P s r t M E good. rewrite evaluate_eqn in E; cbn [evaluate_body] in E.
destruct (extra.OPT_MMAP _ _) as [vs|]; [|injection E as <- <-; lia].
rewrite (proj1 M) in E. destruct (lookup_code _ _ _) as [[p [ls sh]]|] eqn:L; [|injection E as <- <-; lia].
destruct (clock s =? 0) eqn:Z; [apply N.eqb_eq in Z; lia|]. apply N.eqb_neq in Z. rewrite fix_clock_evaluate in E.
destruct (evaluate (p,set_locals ls (dec_clock s))) as [o u] eqn:A.
assert (callee_ok : o<>Some panSem.TimeOut) by (intros ->; injection E as <- _; contradiction).
specialize (P _ _ _ _ L (set_locals ls (dec_clock s)) _ _ M A callee_ok). cbn [clock set_locals dec_clock set_clock] in P.
destruct typ as [[dest [handler|]]|]; try contradiction; destruct o as [res|]; try destruct res;
repeat match type of E with context [match ?x with _ => _ end] => destruct x end;
injection E as <- <-; try match goal with |- context [set_kvar ?kind _ _ _] => destruct kind end; cbn [clock empty_locals set_kvar set_var set_global upd_locals set_locals set_globals]; lia.
Qed.
Lemma term_caught {F} dest tag slot handler f args m n : @terminating_callee F f m ->
@terminating_budget F handler n ->
@terminating_budget F (Call (Some (dest,Some (tag,(slot,handler)))) f args) (1+m+n).
Proof.
intros P H s r t M E good. rewrite evaluate_eqn in E; cbn [evaluate_body] in E.
destruct (extra.OPT_MMAP _ _) as [vs|]; [|injection E as <- <-; lia].
rewrite (proj1 M) in E. destruct (lookup_code _ _ _) as [[p [ls sh]]|] eqn:L; [|injection E as <- <-; lia].
destruct (clock s =? 0) eqn:Z; [apply N.eqb_eq in Z; lia|]. apply N.eqb_neq in Z. rewrite fix_clock_evaluate in E.
destruct (evaluate (p,set_locals ls (dec_clock s))) as [o u] eqn:A.
assert (callee_ok : o<>Some panSem.TimeOut) by (intros ->; injection E as <- _; contradiction).
specialize (P _ _ _ _ L (set_locals ls (dec_clock s)) _ _ M A callee_ok). cbn [clock set_locals dec_clock set_clock] in P.
destruct o as [res|]; [destruct res|]; try solve [injection E as <- <-; cbn [clock empty_locals set_locals]; lia].
- destruct (negb _); [injection E as <- <-; lia|]. destruct dest as [[kind key]|]; [|injection E as <- <-; cbn [clock set_locals]; lia].
destruct (is_valid_value _ _ _ _); [destruct kind|]; injection E as <- <-; cbn [clock set_kvar set_var set_global upd_locals set_locals set_globals]; lia.
- destruct (bool_decide _); [|injection E as <- <-; cbn [clock empty_locals set_locals]; lia].
destruct (FLOOKUP _ _) as [shape|]; [|injection E as <- <-; lia]. destruct (_ && _)%bool; [|injection E as <- <-; lia].
match type of E with context [evaluate (handler,?u')] => specialize (H u' _ _ (mapped_preserved _ _ _ _ A M) E good) end.
cbn [clock set_var set_locals upd_locals] in H; lia.
Qed.
Lemma terminating_from_callee {F} f n : @mapped_callee F f n -> @terminating_callee F f n.
Proof. intros C vs p ls sh E; apply terminating_of_mapped; exact (C _ _ _ _ E). Qed.
End Qz71.

Module Qz72.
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
Import Qza.
Open Scope N_scope.

Import Qzb.

Import Qzc.
Import Ast.
Import string.

Import panProps.
Import Qzd Qzf Qz10 Qze.

Import Qz11.
Import Qz12.


Import Qz14 Qz13 Qz16.
Local Opaque guest_table guestAst.



Import Qz1b Qz1e Qz23 Qz22.
Import Qz1a Qz15.
Import SourceSemantics.
Import HostMemory.
Import Qz24.
Import ffi.
Import semanticsProps.
Local Opaque guest_table guestAst main_body startup_tree.

Import Qz25.
Import Qz6f Qz70 Qz71.

Import List.
Import ListNotations.

(** A read-only walk is described by an index and a fixed frame.  A
    successful walk cannot revisit an index with a smaller remaining clock. *)
Section BoundedWalk.
Context {F : Type} (p : prog 64) (frame : N -> state 64 F) (size : N).
Local Definition visit i k := evaluate (p,set_clock k (frame i)).
Variable (advance : forall i k r t, i < size -> visit i k = (r,t) ->
r <> Some panSem.TimeOut ->
k <= 1+clock t \/ exists j, j < size /\ 0 < k /\ visit j (k-1) = (r,t)).

Lemma distinct_visits k i r t : i<size -> visit i k=(r,t) -> r<>Some panSem.TimeOut ->
exists path : list N, List.NoDup path /\
(forall j, List.In j path -> j<size /\ exists h, h<=k /\ visit j h=(r,t)) /\
k<=1+N.of_nat (List.length path)+clock t.
Proof.
revert i. induction k as [k IH] using (well_founded_induction N.lt_wf_0).
intros i small run good. destruct (advance i k r t small run good) as [stop|(j & fit & pos & next)].
- exists []; split; [constructor|]. split; [intros x H; inversion H|exact stop].
- destruct (IH (k-1) ltac:(lia) j fit next good) as (xs & unique & seen & cost).
exists (i::xs); split.
+ constructor; [|exact unique]. intro repeat. destruct (seen i repeat) as [_ (h & earlier & again)].
apply good. eapply (clock_cycle p (set_clock k (frame i)) h r t); [cbn; lia|exact run|exact again].
+ split.
* intros x [<-|in_xs]; [split; [exact small|exists k; split; [lia|exact run]]|].
destruct (seen x in_xs) as [fitx (h & earlier & again)]. split; [exact fitx|exists h; split; [lia|exact again]].
* cbn [List.length]; rewrite Nat2N.inj_succ; lia.
Qed.

Theorem indexed_walk_cost k i r t : i<size -> visit i k=(r,t) -> r<>Some panSem.TimeOut ->
k<=1+size+clock t.
Proof.
intros small run good. destruct (distinct_visits k i r t small run good) as (xs & unique & seen & cost).
set (all := List.map N.of_nat (List.seq 0 (N.to_nat size))).
assert (inc : List.incl xs all).
{ intros j present. destruct (seen j present) as [fit _]. unfold all.
apply List.in_map_iff; exists (N.to_nat j); split; [apply N2Nat.id|].
apply List.in_seq. lia. }
pose proof (List.NoDup_incl_length unique inc) as count.
unfold all in count; rewrite List.length_map,List.length_seq in count; lia.
Qed.
End BoundedWalk.
End Qz72.

Module Qz73.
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
Import Qza.
Open Scope N_scope.

Import Qzb.

Import Qzc.
Import Ast.
Import string.

Import panProps.
Import Qzd Qzf Qz10 Qze.

Import Qz11.
Import Qz12.


Import Qz14 Qz13 Qz16.
Local Opaque guest_table guestAst.



Import Qz1b Qz1e Qz23 Qz22.
Import Qz1a Qz15.
Import SourceSemantics.
Import HostMemory.
Import Qz24.
Import ffi.
Import semanticsProps.
Local Opaque guest_table guestAst main_body startup_tree.

Import Qz25.
Import Qz6f Qz70 Qz71.

Import Qz72 Qz26.

Definition term_sound {F} (m : summary_map) :=
forall f b, FLOOKUP m f = Some b -> @terminating_callee F f b.

Theorem term_counter {F} (project : word 64 -> N) i g body limit b n
(next_index : forall w stride, project w < limit -> limit+(stride-1)<dimword 64 ->
project (w+n2w stride)%w = project w+stride)
(taken : forall (s : state 64 F) w, eval s g=Some (ValWord w) -> w<>n2w 0 ->
exists idx, has_word s i idx /\ project idx<limit) :
@terminating_budget F body b -> counter_price i limit body b=Some n -> @terminating_budget F (While g body) n.
Proof.
intros B check. unfold counter_price in check. destruct (counter_effect i body) as [stride|] eqn:D; [|discriminate check].
destruct (N.ltb_spec 0 stride); [|discriminate check]. destruct (N.ltb_spec (limit+(stride-1)) (dimword 64)); [|discriminate check].
injection check as <-. intros s r t M E good.
assert (bound : forall (s : state 64 F), mapped s -> evaluate (While g body,s)=(r,t) ->
clock s<=(1+b)*visits limit stride (ordered_index project s i)+clock t).
{ intro st. remember (visits limit stride (ordered_index project st i)) as rank eqn:R; revert st R.
induction rank as [rank IH] using (well_founded_induction N.lt_wf_0).
intros st R mapped_st run. rewrite evaluate_eqn in run; cbn [evaluate_body] in run; rewrite fix_clock_evaluate in run.
destruct (eval st g) as [[[v]|xs|nm xs]|] eqn:G; try solve [injection run as <- <-; lia].
destruct (bool_decide (v=n2w 0)) eqn:Z; cbn [negb] in run; [injection run as <- <-; lia|].
destruct (clock st =? 0) eqn:C; [apply N.eqb_eq in C; lia|]. apply N.eqb_neq in C.
destruct (taken _ _ G ltac:(intro zero; apply (proj2 (bool_decide_spec _)) in zero; congruence)) as [idx [V L]].
rewrite (ordered_index_word project _ _ _ V),visits_successor in R by assumption.
destruct (evaluate (body,dec_clock st)) as [o u] eqn:A.
assert (ok : o<>Some panSem.TimeOut) by (intros ->; injection run as <- _; contradiction).
pose proof (B (dec_clock st) o u mapped_st A ok) as cost. cbn [clock dec_clock set_clock] in cost.
pose proof (counter_effect_sound i body stride D (dec_clock st) idx V) as delta. rewrite A in delta.
destruct o as [res|]; [destruct res; cbn [effect_post] in delta; try contradiction; injection run as <- <-; nia|].
pose proof (ordered_index_word project _ _ _ delta) as J. rewrite next_index in J by assumption.
specialize (IH (visits limit stride (ordered_index project u i)) ltac:(rewrite J; lia) u eq_refl
(mapped_preserved _ _ _ _ A mapped_st) run). rewrite J in IH. nia. }
eapply N.le_trans; [exact (bound _ M E)|]. apply N.add_le_mono_r,N.mul_le_mono_l.
unfold visits; apply N.Div0.div_le_mono; lia.
Qed.

Lemma term_unsigned {F} i rhs body b n :
@terminating_budget F body b -> counter_price i (literal_limit rhs) body b=Some n ->
@terminating_budget F (While (Cmp Lower (Var Local i) rhs) body) n.
Proof.
apply (term_counter w2n).
- intros w stride lt safe. unfold word_add. rewrite !w2n_n2w.
rewrite (N.mod_small stride (dimword 64)) by lia. rewrite N.mod_small by lia; reflexivity.
- intros st w G nz. destruct (lower_true _ _ _ _ G nz) as [idx [upper [V [U L]]]].
exists idx; split; [exact V|pose proof (literal_limit_sound _ _ _ U); lia].
Qed.
Lemma term_signed {F} i rhs body b n :
@terminating_budget F body b -> counter_price i (signed_limit rhs) body b=Some n ->
@terminating_budget F (While (Cmp Less (Var Local i) rhs) body) n.
Proof.
apply (term_counter signed_index); [intros w stride lt safe; exact (signed_index_step w stride _ lt safe)|].
intros st w; apply signed_guard_taken.
Qed.
Lemma term_test {F} g l h x y : @terminating_budget F l x -> @terminating_budget F h y ->
@terminating_budget F (If g l h) (N.max x y).
Proof.
intros L H s r t M E good. rewrite evaluate_eqn in E; cbn [evaluate_body] in E.
destruct (eval s g) as [[[v]|xs|nm xs]|]; try solve [injection E as <- <-; lia].
destruct (negb _); [specialize (L _ _ _ M E good)|specialize (H _ _ _ M E good)]; lia.
Qed.
Local Opaque init_rule source_cost.
Theorem term_summarize {F} m (sound : @term_sound F m) p n :
summarize m p = Some n -> @terminating_budget F p n.
Proof.
revert p n. fix IH 1. intros p bound check. destruct p; cbn [summarize] in check.
all: match type of check with context [init_rule ?q] =>
destruct (init_rule q) as [special|] eqn:price; [injection check as <-; apply terminating_of_mapped; intros st C; exact (init_rule_sound _ _ price st (proj1 C))|] end.
all: try solve [apply terminating_of_mapped; intros s _; exact (source_cost_sound _ _ check s)].
- apply term_decl, IH; exact check.
- destruct (summarize m p1) as [x|] eqn:X; [|discriminate check].
destruct (summarize m p2) as [y|] eqn:Y; [|discriminate check].
injection check as <-; apply term_seq; [apply IH; exact X|apply IH; exact Y].
- destruct (summarize m p1) as [x|] eqn:X; [|discriminate check].
destruct (summarize m p2) as [y|] eqn:Y; [|discriminate check].
injection check as <-; apply term_test; [apply IH; exact X|apply IH; exact Y].
- destruct e; try discriminate check. destruct c; try discriminate check;
destruct e1; try discriminate check; destruct v; try discriminate check;
destruct (summarize m p) as [b|] eqn:B; try discriminate check.
all: first [eapply term_signed|eapply term_unsigned]; [apply IH; exact B|exact check].
- destruct (FLOOKUP m m0) as [b|] eqn:B.
+ destruct o as [[dest [[tag [slot h]]|]]|].
* destruct (summarize m h) as [k|] eqn:K; [|discriminate check].
injection check as <-. apply term_caught; [exact (sound _ _ B)|].
apply IH; exact K.
* injection check as <-. apply term_simple_call; [exact Logic.I|exact (sound _ _ B)].
* injection check as <-. apply term_simple_call; [exact Logic.I|exact (sound _ _ B)].
+ destruct o as [[dest [[tag [slot h]]|]]|]; discriminate check.
- match type of check with context [FLOOKUP m ?called] => destruct (FLOOKUP m called) as [b|] eqn:B end; [|discriminate check].
destruct (summarize m p) as [k|] eqn:K; [|discriminate check]. injection check as <-.
apply term_bind; [exact (sound _ _ B)|apply IH; exact K].
Qed.

Lemma term_add {F} m f : @term_sound F m -> @term_sound F (add_summary m f).
Proof.
intro S. unfold add_summary. destruct (FLOOKUP m f); [exact S|].
destruct (FLOOKUP guest_table f) as [[params [body ret]]|] eqn:L; [|exact S].
destruct (summarize m body) eqn:B; [|exact S]. intros g price E. rewrite FLOOKUP_UPDATE in E.
destruct (decide _) as [->|other].
- injection E as <-. exact (term_checked_callee _ _ _ _ _ L (term_summarize _ S _ _ B)).
- exact (S _ _ E).
Qed.

Lemma term_pass {F} ds m : @term_sound F m -> @term_sound F (summary_pass m ds).
Proof.
revert m; induction ds as [|d ds IH]; intros m S; [exact S|].
apply IH; destruct d; try exact S. apply term_add; exact S.
Qed.

Lemma put_term {F} (m : summary_map) f n :
@term_sound F m -> @terminating_callee F f n -> @term_sound F (m |+ (f,n)).
Proof.
intros S P g k E. rewrite FLOOKUP_UPDATE in E. destruct (decide _) as [->|neq].
- injection E as <-; exact P.
- exact (S _ _ E).
Qed.
Lemma term_sound_from_mapped {F} m : @mapped_sound F m -> @term_sound F m.
Proof. intros S f b E; apply terminating_from_callee; exact (S f b E). Qed.
End Qz73.

Module Qz74.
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
Import Qza.
Open Scope N_scope.

Import Qzb.

Import Qzc.
Import Ast.
Import string.

Import panProps.
Import Qzd Qzf Qz10 Qze.

Import Qz11.
Import Qz12.


Import Qz14 Qz13.
Local Opaque guest_table guestAst.


Import Classical.
Import alignment.

Import SourceSemantics Parameters.
Import Qz1c Qz20 Qz1e Qz16.
Definition read_address := Op Add [local_arg "a";local_arg "i"].
Definition probe (byte : bool) := if byte then LoadByte read_address else panLang.Load One read_address.
Definition compare_head byte rhs yes no := If (Cmp NotEqual (probe byte) rhs) yes no.
Lemma read_address_value {F} (s : state 64 F) v : eval s read_address = Some v ->
exists base idx, has_word s (strlit "a") base /\ has_word s (strlit "i") idx /\ v=ValWord (base+idx)%w.
Proof.
cbn [read_address local_arg eval extra.OPT_MMAP].
destruct (FLOOKUP (locals s) (strlit "a")) as [[[base]|fs|nm fs]|] eqn:B,
(FLOOKUP (locals s) (strlit "i")) as [[[idx]|gs|nm' gs]|] eqn:I; try discriminate.
intro E. change (Some (ValWord (base+(idx+n2w 0))%w) = Some v) in E. rewrite (proj1 WORD_ADD_0) in E.
injection E as <-. exists base,idx; repeat split; assumption.
Qed.
Lemma read_words_value {F} (s : state 64 F) base idx :
has_word s (strlit "a") base -> has_word s (strlit "i") idx -> eval s read_address = Some (ValWord (base+idx)%w).
Proof. intros B I. cbn [read_address local_arg eval extra.OPT_MMAP]. rewrite B,I.
change (Some (ValWord (base+(idx+n2w 0))%w) = Some (ValWord (base+idx)%w)).
now rewrite (proj1 WORD_ADD_0).
Qed.
Lemma probe_address {F} byte (s : state 64 F) v :
memaddrs s = ordinaryDomain -> eval s (probe byte) = Some v ->
exists w, eval s read_address = Some (ValWord w) /\ writable_base w.
Proof.
intros M. destruct byte; cbn [probe eval is_wf_shape];
destruct (eval s read_address) as [[[w]|fs|nm fs]|] eqn:A; try discriminate.
- unfold mem_load_byte. destruct (memory s (byte_align w)).
destruct (classical_dec _) as [D|]; [|discriminate]. intros _.
exists w; split; [reflexivity|]. apply ordinary_byte; now rewrite <- M.
- unfold mem_load; cbn [mem_load_f]. destruct (classical_dec _) as [D|]; [|discriminate].
intro E. exists w; split; [reflexivity|]. rewrite M in D. destruct (ordinary_cell _ D); unfold writable_base; lia.
Qed.

Definition read_rank {F} (s : state 64 F) d := match eval s read_address with
| Some (Val (Word w)) => arena_rank w d | _ => 0 end.
Lemma checked_read_body {F} byte rhs yes no rest d (s t : state 64 F) r :
let body := Seq (compare_head byte rhs yes no) rest in
counter_effect (strlit "a") body = Some 0 -> counter_effect (strlit "i") body = Some d ->
0<d<=32 -> memaddrs s=ordinaryDomain -> evaluate (body,s)=(r,t) ->
(r=None \/ r=Some panSem.Continue) -> r=None /\ read_rank t d < read_rank s d.
Proof.
intros body frame delta small M E active.
assert (success : exists v, eval s (probe byte) = Some v).
{ unfold body in E; rewrite evaluate_eqn in E; cbn [evaluate_body] in E; rewrite fix_clock_evaluate in E.
rewrite (evaluate_eqn (compare_head _ _ _ _)) in E; cbn [compare_head evaluate_body eval] in E.
destruct (eval s (probe byte)) as [v|] eqn:P; [eauto|].
destruct active as [->| ->]; discriminate E. }
destruct success as [v V]; destruct (probe_address _ _ _ M V) as [w [A ok]].
destruct (read_address_value _ _ A) as [base [idx [B [I eq]]]]. injection eq as ->.
pose proof (counter_effect_sound _ _ _ delta s idx I) as J. rewrite E in J.
destruct active as [->| ->]; [|contradiction]. split; [reflexivity|].
pose proof (counter_effect_sound _ _ _ frame s base B) as K. rewrite E,(proj1 WORD_ADD_0) in K.
unfold read_rank; rewrite (read_words_value _ _ _ B I),(read_words_value _ _ _ K J),WORD_ADD_ASSOC.
now apply arena_rank_decreases.
Qed.

Definition read_checked d body :=
match body with
| Seq (If (Cmp NotEqual (panLang.Load One addr) rhs) l r) q
| Seq (If (Cmp NotEqual (LoadByte addr) rhs) l r) q => addr=read_address
| _ => False end /\ counter_effect (strlit "a") body = Some 0 /\
counter_effect (strlit "i") body = Some d /\ 0<d<=32 /\ source_cost body=Some 0.
Lemma read_progress {F} body d (s t : state 64 F) r : read_checked d body ->
memaddrs s = ordinaryDomain -> evaluate (body,s)=(r,t) -> (r=None \/ r=Some panSem.Continue) ->
r=None /\ read_rank t d < read_rank s d.
Proof.
intros [head [frame [delta [small free]]]]. destruct body; try contradiction.
destruct body1; try contradiction. destruct e; try contradiction. destruct c; try contradiction.
destruct e1; try contradiction.
- destruct s0; try contradiction. subst. exact (checked_read_body false _ _ _ _ d s t r frame delta small).
- subst. exact (checked_read_body true _ _ _ _ d s t r frame delta small).
Qed.
Theorem read_loop_window {F} g body d : read_checked d body -> @arena_budget F (While g body) (window_budget d).
Proof.
intros check s domain.
assert (cost : forall (s : state 64 F), memaddrs s=ordinaryDomain ->
clock s <= 1+read_rank s d + clock (snd (evaluate (While g body,s)))).
{ intros u. remember (read_rank u d) as n eqn:R; revert u R.
induction n as [n IH] using (well_founded_induction N.lt_wf_0).
intros u -> D. rewrite evaluate_eqn; cbn [evaluate_body]; rewrite fix_clock_evaluate.
destruct (eval u g) as [[[w]|fs|nm fs]|]; try (cbn [snd]; lia).
destruct (negb _); [|cbn [snd]; lia]. destruct (clock u =? 0) eqn:clk; [apply N.eqb_eq in clk; lia|].
apply N.eqb_neq in clk. pose proof (source_cost_sound body 0 (proj2 (proj2 (proj2 (proj2 check)))) (dec_clock u)) as B.
destruct (evaluate (body,dec_clock u)) as [[r|] t] eqn:E; cbn [snd clock dec_clock set_clock] in B.
- destruct r; try (cbn [snd]; lia).
destruct (read_progress _ _ (dec_clock u) _ _ check D E (or_intror eq_refl)) as [X _]; discriminate X.
- destruct (read_progress _ _ (dec_clock u) _ _ check D E (or_introl eq_refl)) as [_ step].
change (read_rank (dec_clock u) d) with (read_rank u d) in step.
specialize (IH _ step t eq_refl (eq_trans (proj1 (evaluate_invariants _ _ _ _ E)) D)). lia. }
eapply N.le_trans; [exact (cost _ domain)|]. apply N.add_le_mono_r,N.add_le_mono_l.
unfold read_rank. destruct (eval s read_address) as [[[w]|fs|nm fs]|]; try lia. unfold arena_rank.
apply N.Div0.div_le_mono; lia.
Qed.
Fixpoint compare_tree p : option N := match p with
| Dec _ _ _ b => compare_tree b
| Seq l r => both_cost N.add (compare_tree l) (compare_tree r)
| If _ l r => both_cost N.max (compare_tree l) (compare_tree r)
| While _ body => option_map window_budget (counter_effect (strlit "i") body)
| _ => source_cost p end.
Fixpoint compare_checks (p : prog 64) : Prop := match p with
| Dec _ _ _ b => compare_checks b
| Seq l r | If _ l r => compare_checks l /\ compare_checks r
| While _ b => match counter_effect (strlit "i") b with Some d => read_checked d b | None => False end
| _ => True end.
Lemma compare_tree_sound {F} p n : compare_checks p -> compare_tree p = Some n -> @mapped_budget F p n.
Proof.
revert n; induction p; intros n checks price; cbn [compare_tree] in price;
try solve [match goal with |- mapped_budget ?p _ => intros st M; exact (source_cost_sound p _ price st) end].
- apply mapped_decl,IHp; assumption.
- destruct checks as [L R]. destruct (compare_tree p1) as [a|] eqn:A, (compare_tree p2) as [b|] eqn:B; try discriminate price.
injection price as <-. apply mapped_seq; [apply IHp1|apply IHp2]; auto.
- destruct checks as [L R]. destruct (compare_tree p1) as [a|] eqn:A, (compare_tree p2) as [b|] eqn:B; try discriminate price.
injection price as <-. apply mapped_test; [apply IHp1|apply IHp2]; auto.
- cbn [compare_checks] in checks. destruct (counter_effect _ p) as [d|] eqn:D; try discriminate price.
injection price as <-; intros s M; exact (read_loop_window e p d checks s (proj2 M)).
Qed.
Definition memeq := function_body guestFn_memeq.
Example memeq_checks : compare_checks memeq.
Proof. vm_compute; repeat split; discriminate || reflexivity. Qed.
Example memeq_price : compare_tree memeq = Some 39853227350.
Proof. vm_compute; reflexivity. Qed.
Local Transparent guest_table guestAst.
Example memeq_decl : FLOOKUP guest_table (strlit "memeq") =
Some ([(strlit "a",One);(strlit "b",One);(strlit "n",One)],(memeq,One)).
Proof. vm_compute; reflexivity. Qed.
Theorem memeq_cost {F} : @mapped_callee F (strlit "memeq") 39853227350.
Proof. exact (checked_mapped_callee _ _ _ _ _ memeq_decl (compare_tree_sound _ _ memeq_checks memeq_price)). Qed.
End Qz74.

Module Qz75.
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
Import Qza.
Open Scope N_scope.

Import Qzb.

Import Qzc.
Import Ast.
Import string.

Import panProps.
Import Qzd Qzf Qz10 Qze.

Import Qz11.
Import Qz12.


Import Qz14 Qz13 Qz16.
Local Opaque guest_table guestAst.



Import Qz1b Qz1e Qz23 Qz22.
Import Qz1a Qz15.
Import SourceSemantics.
Import HostMemory.
Import Qz24.
Import ffi.
Import semanticsProps.
Local Opaque guest_table guestAst main_body startup_tree.

Import Qz25.
Import Qz6f Qz70 Qz71.

Import Qz72 Qz26.

Import Qz1f Qz74 Qz1c Qz18.
Definition acts {F} key (p : prog 64) (f : word 64 -> word 64) :=
forall (s : state 64 F) w, has_word s key w -> let '(r,t) := evaluate (p,s) in effect_post key (f w) r t.
Lemma acts_checked {F} key p d : counter_effect key p=Some d ->
@acts F key p (fun w => (w+n2w d)%w).
Proof. exact (counter_effect_sound key p d). Qed.
Lemma acts_keep {F} key p : counter_effect key p=Some 0 -> @acts F key p (fun w => w).
Proof. intros C s w W. pose proof (counter_effect_sound key p _ C s w W) as H.
now rewrite (proj1 WORD_ADD_0) in H. Qed.
Lemma acts_decl {F} key name sh e p f : key<>name -> @acts F key p f ->
@acts F key (Dec name sh e p) f.
Proof.
intros diff A s w W. rewrite evaluate_eqn; cbn [evaluate_body].
destruct (eval s e) as [v|]; [|exact Logic.I]. destruct (bool_decide _); [|exact Logic.I].
set (entry := set_locals _ s). assert (V : has_word entry key w).
{ unfold entry,has_word; cbn [locals set_locals]; rewrite FLOOKUP_UPDATE; destruct (decide _); congruence. }
specialize (A entry w V). destruct (evaluate (p,entry)) as [[r|] t]; [destruct r; exact Logic.I || contradiction|].
unfold effect_post,has_word in *; cbn [locals set_locals]. rewrite FLOOKUP_pan_res_var_thm. destruct (decide _); congruence.
Qed.
Lemma acts_seq {F} key p q f h : @acts F key p f -> @acts F key q h ->
@acts F key (Seq p q) (fun w => h (f w)).
Proof.
intros P Q s w W. rewrite evaluate_eqn; cbn [evaluate_body]; rewrite fix_clock_evaluate.
specialize (P _ _ W). destruct (evaluate (p,s)) as [[r|] t]; [destruct r; exact Logic.I || contradiction|exact (Q _ _ P)].
Qed.
Lemma acts_if {F} key g p q f : @acts F key p f -> @acts F key q f -> @acts F key (If g p q) f.
Proof.
intros P Q s w W. rewrite evaluate_eqn; cbn [evaluate_body].
destruct (eval s g) as [[[u]|xs|nm xs]|]; try exact Logic.I. destruct (negb _); [exact (P _ _ W)|exact (Q _ _ W)].
Qed.
Definition diff_guard := Cmp Lower (local_arg "i") (local_arg "key_len").
Definition diff_body := scan_body guestFn_htab_first_diff.
Definition bit_guard := Cmp Less (local_arg "j") (Const (n2w 8)).
Definition bit_body := match first_loop diff_body with Some (_,p) => p | _ => panLang.Skip end.
Definition byte_diff := Op Xor [probe true; LoadByte (Op Add [local_arg "b";local_arg "i"])].
Definition branch_guard := Cmp NotEqual (local_arg "x") (Const (n2w 0)).
Definition bit_search := Dec (strlit "j") One (Const (n2w 0)) (While bit_guard bit_body).
Definition advance_byte := Assign Local (strlit "i") (increment (strlit "i") (n2w 1)).
Example diff_structure : diff_body = Dec (strlit "x") One byte_diff
(Seq (If branch_guard bit_search panLang.Skip) advance_byte).
Proof. reflexivity. Qed.
Lemma bit_no_break {F} (s t : state 64 F) : evaluate (bit_body,s)<>(Some panSem.Break,t).
Proof.
intro E. let literal := eval cbv [bit_body first_loop diff_body scan_body guestFn_htab_first_diff panLang.body] in bit_body in change bit_body with literal in E.
rewrite evaluate_eqn in E; cbn [evaluate_body] in E; rewrite fix_clock_evaluate in E.
match type of E with context [evaluate (If ?g ?yes ?no,s)] => rewrite (evaluate_eqn (If g yes no)) in E;
cbn [evaluate_body] in E; destruct (eval s g) as [[[v]|xs|nm xs]|] end; try discriminate E.
destruct (negb _); [rewrite (evaluate_eqn (panLang.Return _)) in E; cbn [evaluate_body] in E;
destruct (eval s _); [destruct (_ <=? _)|]; discriminate E|].
rewrite (evaluate_eqn panLang.Skip) in E; cbn [evaluate_body] in E.
rewrite evaluate_eqn in E; cbn [evaluate_body] in E; destruct (eval s _); [destruct (is_valid_value _ _ _ _)|]; discriminate E.
Qed.
Lemma bit_framed {F} key : key<>strlit "j" -> counter_effect key bit_body=Some 0 ->
@acts F key bit_search (fun w => w).
Proof. intros diff stable; apply acts_decl; [exact diff|]. exact (loop_local_frame key bit_guard bit_body stable bit_no_break). Qed.
Lemma diff_effect {F} key f : key<>strlit "x" -> key<>strlit "j" -> counter_effect key bit_body=Some 0 ->
@acts F key advance_byte f -> @acts F key diff_body f.
Proof.
intros dx dj stable advance. rewrite diff_structure; apply acts_decl; [exact dx|].
apply (acts_seq key _ _ (fun w=>w) f); [apply acts_if; [apply bit_framed; assumption|apply acts_keep; reflexivity]|exact advance].
Qed.
Lemma bit_budget {F} : @mapped_budget F bit_search 8.
Proof.
intros s M. unfold bit_search. apply dec_word_budget with (w:=n2w 0); [reflexivity|]. cbv zeta.
set (entry := set_locals _ s).
assert (I : current_index entry (strlit "j")=0).
{ apply (index_of_word entry _ (n2w 0)); unfold has_word,entry; cbn [locals set_locals]; rewrite FLOOKUP_UPDATE; reflexivity. }
pose proof (signed_literal_loop (strlit "j") (n2w 8) bit_body 1 0 eq_refl eq_refl
ltac:(vm_compute; reflexivity) ltac:(vm_compute; reflexivity) entry ltac:(rewrite I; vm_compute; reflexivity)) as B.
rewrite I in B; exact B.
Qed.
Lemma diff_byte_budget {F} : @mapped_budget F diff_body 8.
Proof.
rewrite diff_structure; apply mapped_decl. change 8 with (N.max 8 0+0).
apply mapped_seq; [apply mapped_test; [exact bit_budget|]|]; apply mapped_from_guest,free_body; reflexivity.
Qed.
Lemma diff_byte_progress {F} (s t : state 64 F) r : memaddrs s=ordinaryDomain ->
evaluate (diff_body,s)=(r,t) -> (r=None \/ r=Some panSem.Continue) ->
r=None /\ read_rank t 1<read_rank s 1.
Proof.
intros D run active.
assert (success : exists v, eval s (probe true)=Some v).
{ rewrite diff_structure,evaluate_eqn in run; cbn [evaluate_body] in run.
change (eval s byte_diff) with (eval s (Op Xor [probe true; LoadByte (Op Add [local_arg "b";local_arg "i"])])) in run.
cbn [eval extra.OPT_MMAP] in run.
destruct (eval s (probe true)) as [v|] eqn:R; [eauto|]. destruct active as [->| ->]; discriminate run. }
destruct success as [v P]. destruct (probe_address true s v D P) as [addr [A ok]].
destruct (read_address_value _ _ A) as (base & idx & V & I & W). injection W as ->.
pose proof (diff_effect (F:=F) (strlit "a") (fun w=>w) ltac:(discriminate) ltac:(discriminate) eq_refl
(acts_keep (strlit "a") advance_byte eq_refl) s base V) as K.
pose proof (diff_effect (F:=F) (strlit "i") (fun w=>(w+n2w 1)%w) ltac:(discriminate) ltac:(discriminate) eq_refl
(acts_checked (strlit "i") advance_byte 1 eq_refl) s idx I) as J.
rewrite run in K,J. destruct active as [->| ->]; [|contradiction]. split; [reflexivity|].
unfold read_rank. rewrite (read_words_value _ _ _ V I),(read_words_value _ _ _ K J),WORD_ADD_ASSOC.
apply arena_rank_decreases; [lia|exact ok].
Qed.

Definition diff_ticks := 9*window_budget 1.
Theorem diff_loop_budget {F} : @mapped_budget F (While diff_guard diff_body) diff_ticks.
Proof.
intros s M. assert (by_rank : forall st : state 64 F, mapped st ->
clock st<=9*(1+read_rank st 1)+clock (snd (evaluate (While diff_guard diff_body,st)))).
{ intro st. remember (read_rank st 1) as n eqn:R; revert st R. induction n as [n IH] using (well_founded_induction N.lt_wf_0).
intros st -> dom. rewrite evaluate_eqn; cbn [evaluate_body]; rewrite fix_clock_evaluate.
destruct (eval st diff_guard) as [[[w]|xs|nm xs]|]; try (cbn [snd]; lia).
destruct (negb _); [|cbn [snd]; lia]. destruct (clock st =? 0) eqn:C; [apply N.eqb_eq in C; lia|]. apply N.eqb_neq in C.
pose proof (diff_byte_budget (dec_clock st) dom) as B.
destruct (evaluate (diff_body,dec_clock st)) as [[o|] t] eqn:A; cbn [clock dec_clock set_clock snd] in B.
- destruct o; try solve [cbn [snd]; lia]. destruct (diff_byte_progress (dec_clock st) _ _ (proj2 dom) A (or_intror eq_refl)) as [bad _]; discriminate bad.
- destruct (diff_byte_progress (dec_clock st) _ _ (proj2 dom) A (or_introl eq_refl)) as [_ less].
change (read_rank (dec_clock st) 1) with (read_rank st 1) in less.
specialize (IH _ less t eq_refl (mapped_preserved _ _ _ _ A dom)); lia. }
eapply N.le_trans; [exact (by_rank _ M)|]. apply N.add_le_mono_r,N.mul_le_mono_l. unfold window_budget,read_rank.
destruct (eval s read_address) as [[[w]|xs|nm xs]|]; try lia. unfold arena_rank; rewrite !N.div_1_r; lia.
Qed.
Theorem first_diff_cost {F} : @mapped_budget F (function_body guestFn_htab_first_diff) diff_ticks.
Proof.
apply mapped_decl. replace diff_ticks with (diff_ticks+0) by lia.
apply mapped_seq; [exact diff_loop_budget|apply mapped_from_guest,free_body; reflexivity].
Qed.
End Qz75.

Module Qz76.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import panLang.
Import panSem panProps.
Import Qzb Qz75 Qz1f.
Open Scope N_scope.

Fixpoint break_free (p:prog 64) : bool :=
match p with
| Assign _ _ _ | panLang.Skip | Store _ _ | panLang.Return _ | Raise _ _ | Call (Some (None,None)) _ _=>true
| Seq a b | If _ a b=>break_free a && break_free b
| Dec _ _ _ b | DecCall _ _ _ _ b=>break_free b
| _=>false end.
Lemma break_free_sound {F} p : break_free p=true -> forall s t:state 64 F,
evaluate(p,s)<>(Some panSem.Break,t).
Proof.
induction p;intros ok st t E;try discriminate ok;rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite ?fix_clock_evaluate in E.
- discriminate E.
- destruct (eval st e);[|discriminate E];destruct (bool_decide _);[|discriminate E].
destruct (evaluate(p,_)) as [r u] eqn:B;injection E as -> _;exact (IHp ok _ _ B).
- destruct (eval st e);[destruct (is_valid_value _ _ _ _)|];discriminate E.
- destruct (eval st e) as [[[w]|fs|nm fs]|],(eval st e0);try discriminate E;destruct (mem_stores _ _ _ _);discriminate E.
- apply Bool.andb_true_iff in ok as [A B];destruct (evaluate(p1,st)) as [[r|] u] eqn:U.
+ injection E as -> ->;exact (IHp1 A _ _ U).
+ exact (IHp2 B _ _ E).
- apply Bool.andb_true_iff in ok as [A B];destruct (eval st e) as [[[w]|fs|nm fs]|];try discriminate E.
destruct (negb _);[exact (IHp1 A _ _ E)|exact (IHp2 B _ _ E)].
- destruct o as [[[dest|][handler|]]|];try discriminate ok.
destruct (extra.OPT_MMAP _ _);[|discriminate E];destruct (lookup_code _ _ _) as [[b [ls sh]]|];[|discriminate E].
destruct (clock st=?0);[discriminate E|];rewrite fix_clock_evaluate in E.
destruct (evaluate(b,_)) as [[r|] u];[destruct r|];try discriminate E;destruct (negb _);discriminate E.
- destruct (extra.OPT_MMAP _ _);[|discriminate E];destruct (lookup_code _ _ _) as [[b [ls sh]]|];[|discriminate E].
destruct (clock st=?0);[discriminate E|];rewrite fix_clock_evaluate in E.
destruct (evaluate(b,_)) as [[r|] u];[destruct r|];try discriminate E.
destruct (_ && _)%bool;[|discriminate E];destruct (evaluate(p,_)) as [r z] eqn:B;injection E as -> _;exact (IHp ok _ _ B).
- destruct (FLOOKUP _ _),(eval st e);try discriminate E;destruct (_ && _)%bool;discriminate E.
- destruct (eval st e);[destruct (_<=?_)|];discriminate E.
Qed.

Lemma assigned_call_keeps {F} key dst fn args : key<>dst ->
@acts F key (Call (Some(Some(Local,dst),None)) fn args) (fun w=>w).
Proof.
intros diff s w W;rewrite evaluate_eqn;cbn [evaluate_body].
destruct (extra.OPT_MMAP _ _);[|exact Logic.I];destruct (lookup_code _ _ _) as [[b [ls sh]]|];[|exact Logic.I].
destruct (clock s=?0);[exact Logic.I|];rewrite fix_clock_evaluate.
destruct (evaluate(b,_)) as [[r|] u];[destruct r|];try exact Logic.I.
destruct (negb _);[exact Logic.I|];destruct (is_valid_value _ _ _ _);[|exact Logic.I].
unfold effect_post,has_word;cbn [locals set_kvar set_var set_locals];rewrite FLOOKUP_UPDATE;destruct (decide _);congruence.
Qed.
Lemma bound_call_acts {F} key dst sh fn args p f : key<>dst -> @acts F key p f ->
@acts F key (DecCall dst sh fn args p) f.
Proof.
intros diff A s w W;rewrite evaluate_eqn;cbn [evaluate_body].
destruct (extra.OPT_MMAP _ _);[|exact Logic.I];destruct (lookup_code _ _ _) as [[b [ls rt]]|];[|exact Logic.I].
destruct (clock s=?0);[exact Logic.I|];rewrite fix_clock_evaluate.
destruct (evaluate(b,_)) as [[r|] u];[destruct r|];try exact Logic.I.
destruct (_ && _)%bool;[|exact Logic.I]. set (entry:=set_var _ _ _).
assert (V:has_word entry key w) by (unfold entry,has_word;cbn [locals set_var set_locals];rewrite FLOOKUP_UPDATE;destruct (decide _);congruence).
specialize (A entry w V). destruct (evaluate(p,entry)) as [[r|] z];[destruct r;exact A|].
unfold effect_post,has_word in *;cbn [locals set_locals];rewrite FLOOKUP_pan_res_var_thm;destruct (decide _);congruence.
Qed.

Fixpoint nested_stride key (p:prog 64) : option N :=
match p with
| Seq a b=>match nested_stride key a,nested_stride key b with Some x,Some y=>Some(x+y)|_,_=>None end
| If _ a b=>match nested_stride key a,nested_stride key b with
| Some x,Some y=>if x=?y then Some x else None | _,_=>None end
| Dec name _ _ q | DecCall name _ _ _ q=>if decide (key=name) then None else nested_stride key q
| Call (Some(Some(Local,name),None)) _ _=>if decide (key=name) then None else Some 0
| Call (Some(None,None)) _ _=>Some 0
| Call _ _ _=>None
| While _ b=>if break_free b then match counter_effect key b with Some 0=>Some 0|_=>None end else None
| _=>counter_effect key p end.
Lemma nested_stride_sound {F} key p d : nested_stride key p=Some d ->
@acts F key p (fun w=>(w+n2w d)%w).
Proof.
revert d;induction p;intros d C;try solve [apply acts_checked;exact C].
- cbn [nested_stride] in C;destruct (decide (key=m));[discriminate C|];apply acts_decl;auto.
- cbn [nested_stride] in C;destruct (nested_stride key p1) as [n|] eqn:A,
(nested_stride key p2) as [k|] eqn:B;try discriminate C;injection C as <-.
set (f:=fun w:word 64=>(w+n2w n)%w);set (g:=fun w:word 64=>(w+n2w k)%w).
replace (fun w:word 64=>(w+n2w(n+k))%w) with (fun w=>g(f w)) by
(apply functional_extensionality;intro w;unfold f,g;rewrite <- word_add_n2w,WORD_ADD_ASSOC;reflexivity).
apply acts_seq;[apply IHp1|apply IHp2];reflexivity.
- cbn [nested_stride] in C;destruct (nested_stride key p1) as [n|],(nested_stride key p2) as [k|];try discriminate C.
destruct (N.eqb_spec n k) as [<-|];[|discriminate C];injection C as <-;apply acts_if;[apply IHp1|apply IHp2];reflexivity.
- cbn [nested_stride] in C;destruct (break_free p) eqn:B;[|discriminate C];
destruct (counter_effect key p) as [[|k]|] eqn:A;try discriminate C;injection C as <-.
replace (fun w:word 64=>(w+n2w 0)%w) with (fun w:word 64=>w) by
(apply functional_extensionality;intro;rewrite (proj1 WORD_ADD_0);reflexivity).
exact (loop_local_frame key e p A (break_free_sound p B)).
- destruct o as [[[[kind name]|][handler|]]|];try destruct kind;try discriminate C.
+ cbn [nested_stride] in C;destruct (decide (key=name));[discriminate C|].
injection C as <-. intros st w W;rewrite (proj1 WORD_ADD_0);exact (assigned_call_keeps _ _ _ _ n st w W).
+ apply acts_checked;exact C.
- cbn [nested_stride] in C;destruct (decide (key=m));[discriminate C|];apply bound_call_acts;auto.
Qed.
End Qz76.

Module Qz77.
Import Base Classical.
Import words.
Import panLang.
Import panSem panProps.
Open Scope N_scope.

(** The rank may depend on a logical witness such as a saved stack of parser
    frames. Each iteration has a uniform charge, including its back edge. *)
Lemma ranked_while {F} g body (inv:state 64 F -> N -> Prop) charge
(step:forall s n v r u, inv s n -> eval s g=Some(ValWord v) -> v<>n2w 0 -> 0<clock s ->
evaluate (body,dec_clock s)=(r,u) -> r<>Some TimeOut ->
clock s<=charge+clock u /\
match r with
| None | Some panSem.Continue => exists m,m<n /\ inv u m
| _ => 0<n end) :
forall n s r t, inv s n -> evaluate (While g body,s)=(r,t) -> r<>Some TimeOut ->
clock s<=charge*n+clock t.
Proof.
induction n as [n IH] using (well_founded_induction N.lt_wf_0).
intros s r t I E good.
rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite fix_clock_evaluate in E.
destruct (eval s g) as [[[v]|fs|nm fs]|] eqn:G;try solve [injection E as <- <-;lia].
destruct (bool_decide (v=n2w 0)) eqn:Z;cbn [negb] in E;[injection E as <- <-;lia|].
destruct (clock s=?0) eqn:C;[apply N.eqb_eq in C;lia|apply N.eqb_neq in C].
destruct (evaluate(body,dec_clock s)) as [res u] eqn:B.
assert (nt:res<>Some TimeOut) by (intros ->;injection E as <- _;contradiction).
destruct (step s n v res u I G ltac:(intro e;apply (proj2 (bool_decide_spec _)) in e;congruence) ltac:(lia) B nt) as [spent next].
destruct res as [res|];[destruct res|];try solve [injection E as <- <-;nia].
all: destruct next as (m & smaller & next);pose proof (IH _ smaller u r t next E good);nia.
Qed.
End Qz77.

Module Qz78.
Import Base.
Import words.
Import lemmas.
Open Scope N_scope.

(** A successfully decoded item occupies a nonempty prefix of the remaining input. *)
Definition fits_item (remaining header payload : word 64) :=
0 < w2n header + w2n payload /\ w2n header + w2n payload <= w2n remaining.

Lemma single_byte_fits (remaining:word 64) : remaining <> n2w 0 ->
fits_item remaining (n2w 0) (n2w 1).
Proof.
intro nz;unfold fits_item. change (0<1 /\ 1<=w2n remaining).
destruct (w2n remaining) eqn:E;[exfalso;apply nz;rewrite <-(n2w_w2n remaining),E;reflexivity|lia].
Qed.
Lemma long_item_fits (remaining width payload:word 64) :
remaining <> n2w 0 ->
w2n width <= w2n (remaining-n2w 1)%w ->
w2n payload <= w2n (remaining-n2w 1-width)%w ->
fits_item remaining (n2w 1+width)%w payload.
Proof.
intros nz Hwidth Hpayload. pose proof (single_byte_fits remaining nz) as H.
change (0<1 /\ 1<=w2n remaining) in H.
assert (D:w2n (remaining-n2w 1)%w=w2n remaining-1).
{ rewrite word_sub_w2n;[reflexivity|apply WORD_LS;exact (proj2 H)]. }
rewrite word_sub_w2n in Hpayload by (apply WORD_LS;exact Hwidth).
rewrite D in Hwidth,Hpayload. unfold fits_item,word_add;rewrite w2n_n2w.
change (w2n (n2w 1:word 64)) with 1.
rewrite N.mod_small by (pose proof (w2n_lt remaining);lia);lia.
Qed.
Lemma short_item_fits (remaining payload:word 64) :
remaining<>n2w 0 -> w2n payload<=w2n (remaining-n2w 1)%w -> fits_item remaining (n2w 1) payload.
Proof. intros nz bound. pose proof (long_item_fits remaining (n2w 0) payload nz) as H.
rewrite WORD_SUB_RZERO in H;apply H;[apply N.le_0_l|exact bound]. Qed.
End Qz78.

Module Qz79.
Import Base Classical.
Import words.
Import lemmas.
Import list.

Import panSem.
Import Qz78.
Open Scope N_scope.
Definition cursor_offset (base x:word 64) := w2n (x-base)%w.
Lemma cursor_advance base start finish (d:word 64) :
cursor_offset base start<=cursor_offset base finish -> w2n d<=w2n (finish-start)%w ->
cursor_offset base (start+d)%w=cursor_offset base start+w2n d.
Proof.
unfold cursor_offset;intros Le D.
replace (finish-start)%w with ((finish-base)-(start-base))%w in D by stack_removeProof.wring.
rewrite word_sub_w2n in D by (apply WORD_LS;exact Le).
rewrite WORD_ADD_SUB_SYM. unfold word_add at 1;rewrite w2n_n2w,N.mod_small;[reflexivity|].
pose proof (w2n_lt (finish-base)%w);lia.
Qed.
Definition parser_rank remaining depth := 1+2*remaining+depth.
Lemma item_offsets base pos finish h b : cursor_offset base pos<=cursor_offset base finish ->
fits_item (finish-pos)%w h b ->
let payload:=(pos+h)%w in let after:=(payload+b)%w in
cursor_offset base payload=cursor_offset base pos+w2n h /\
cursor_offset base after=cursor_offset base pos+w2n h+w2n b /\ cursor_offset base after<=cursor_offset base finish.
Proof.
intros Le [positive fits] payload after.
assert (H:cursor_offset base payload=cursor_offset base pos+w2n h) by (apply (cursor_advance base pos finish h);[exact Le|lia]).
assert (HB: w2n (h+b)%w=w2n h+w2n b).
{ unfold word_add;rewrite w2n_n2w,N.mod_small;[reflexivity|pose proof (w2n_lt (finish-pos)%w);lia]. }
unfold after,payload;rewrite <- WORD_ADD_ASSOC. split;[exact H|].
rewrite (cursor_advance _ _ _ _ Le) by (rewrite HB;exact fits).
rewrite HB. unfold cursor_offset in Le|-*.
replace (finish-pos)%w with ((finish-base)-(pos-base))%w in fits by stack_removeProof.wring.
rewrite word_sub_w2n in fits by (apply WORD_LS;exact Le);lia.
Qed.

(** Each saved frame records the parser position at which its parent resumes,
    the parent end, and the link to the previous frame. *)
Fixpoint frames (mem:word 64->word_lab 64) (floor:N) (base:word 64) (limit:N)
(top finish:word 64) (ends:list (word 64)) : Prop :=
match ends with
| []=>top=n2w 0 /\ cursor_offset base finish<=limit
| outer::rest=>top<>n2w 0 /\ floor<=w2n top /\ floor<=w2n (top+n2w 8)%w /\ floor<=w2n (top+n2w 16)%w /\
mem top=Word finish /\ mem (top+n2w 8)%w=Word outer /\
cursor_offset base finish<=cursor_offset base outer /\
exists prev, mem (top+n2w 16)%w=Word prev /\ frames mem floor base limit prev outer rest
end.
Lemma frames_end_le mem floor base limit top finish ends : frames mem floor base limit top finish ends ->
cursor_offset base finish<=limit.
Proof. revert top finish;induction ends as [|outer rest IH];intros top finish H;cbn [frames] in H.
- exact (proj2 H).
- destruct H as (_ & _ & _ & _ & _ & _ & le & prev & _ & T). exact (N.le_trans _ _ _ le (IH _ _ T)).
Qed.
Lemma protect_frames mem mem' floor newfloor base limit top finish ends :
newfloor<=floor -> (forall a,floor<=w2n a -> mem' a=mem a) ->
frames mem floor base limit top finish ends -> frames mem' newfloor base limit top finish ends.
Proof.
intros F same;revert top finish;induction ends as [|outer rest IH];intros top finish H;[exact H|].
destruct H as (T & S0 & S8 & S16 & E0 & E8 & L & prev & E16 & chain).
cbn [frames];rewrite (same _ S0),(same _ S8),(same _ S16).
repeat split;try assumption;try lia. exists prev;split;[exact E16|apply IH,chain].
Qed.
Lemma descend_or_skip_rank base pos finish limit depth h b flag :
cursor_offset base pos<=cursor_offset base finish -> cursor_offset base finish<=limit ->
fits_item (finish-pos)%w h b -> (flag=n2w 0 \/ 0<w2n h) ->
let payload:=(pos+h)%w in let after:=(payload+b)%w in
parser_rank (limit-cursor_offset base after) depth < parser_rank (limit-cursor_offset base pos) depth /\
(flag<>(n2w 0:word 64) -> parser_rank (limit-cursor_offset base payload) (1+depth) <
parser_rank (limit-cursor_offset base pos) depth).
Proof.
intros L U fit tagged payload after. destruct (item_offsets _ _ _ _ _ L fit) as (P & A & End).
fold payload in P,A,End;fold after in A,End. unfold fits_item in fit;unfold parser_rank;split;[lia|intros nz;destruct tagged;[contradiction|lia]].
Qed.
End Qz79.

Module Qz7a.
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
Import Qza.
Open Scope N_scope.

Import Qzb.

Import Qzc.
Import Ast.
Import string.

Import panProps.
Import Qzd Qzf Qz10 Qze.

Import Qz11.
Import Qz12.


Import Qz14 Qz13 Qz16.
Local Opaque guest_table guestAst.



Import Qz1b Qz1e Qz23 Qz22.
Import Qz1a Qz15.
Import SourceSemantics.
Import HostMemory.
Import Qz24.
Import ffi.
Import semanticsProps.
Local Opaque guest_table guestAst main_body startup_tree.

Import Qz25.
Import Qz6f Qz70 Qz71.

Import Qz72 Qz26.

Definition cursor_guard key : exp 64 := Cmp NotEqual (Var Local key) (Const (n2w 0)).
Definition leaf_body := match function_body guestFn_htab_find_leaf with
| Dec _ _ _ (Dec _ _ _ (Dec _ _ _ (Seq (While _ b) _))) => b
| _ => panLang.Skip end.
Definition leaf_loop := While (cursor_guard (strlit "n")) leaf_body.

Lemma restore_after_assignment {F} tmp key value new (s : state 64 F) : tmp<>key ->
let inner := set_var key new (set_var tmp value s) in
set_locals (res_var (locals inner) (tmp,FLOOKUP (locals s) tmp)) inner = set_var key new s.
Proof.
intros different. cbv zeta.
assert (M : forall lc, res_var ((lc |+ (tmp,value)) |+ (key,new)) (tmp,FLOOKUP lc tmp) = lc |+ (key,new)).
{ intro lc. apply fmap_eq_flookup; intro x. rewrite FLOOKUP_pan_res_var_thm.
repeat rewrite FLOOKUP_UPDATE. repeat destruct (decide _); congruence. }
cbn [set_var upd_locals locals set_locals]; rewrite M; destruct s; reflexivity.
Qed.

Definition cursor_result {F} key (s : state 64 F) r t := clock t=clock s /\
(repeats_loop r=true -> exists v, t=set_var key v s).

Lemma cursor_assignment {F} key e (s : state 64 F) r t :
evaluate (Assign Local key e,s)=(r,t) -> cursor_result key s r t.
Proof.
rewrite evaluate_eqn; cbn [evaluate_body]; destruct (eval s e) as [v|]; [destruct (is_valid_value _ _ _ _)|];
intros E; injection E as <- <-; split; try reflexivity; try discriminate; eauto.
Qed.
Lemma cursor_choice {F} key g l h (s : state 64 F) r t :
evaluate (If g (Assign Local key l) (Assign Local key h),s)=(r,t) -> cursor_result key s r t.
Proof.
rewrite evaluate_eqn; cbn [evaluate_body]. destruct (eval s g) as [[[w]|fs|nm fs]|]; try solve
[intros E; injection E as <- <-; split; [reflexivity|discriminate]].
destruct (negb _); apply cursor_assignment.
Qed.
Lemma leaf_body_effect {F} (s : state 64 F) r t : evaluate (leaf_body,s)=(r,t) ->
cursor_result (strlit "n") s r t.
Proof.
unfold leaf_body,function_body,guestFn_htab_find_leaf; cbn [panLang.body].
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
apply cursor_choice in S. destruct S as [C U]; split; [exact C|]. intro repeat.
destruct (U repeat) as [new ->]. exists new. apply restore_after_assignment; discriminate.
Qed.

Lemma bad_cursor {F} key b (s : state 64 F) :
(forall w, FLOOKUP (locals s) key <> Some (ValWord w)) ->
evaluate (While (cursor_guard key) b,s)=(Some panSem.Error,s).
Proof.
intro bad. rewrite evaluate_eqn; cbn [evaluate_body cursor_guard eval lookup_kvar].
destruct (FLOOKUP (locals s) key) as [[[w]|xs|nm xs]|] eqn:L; try reflexivity.
exfalso; exact (bad w eq_refl).
Qed.

Lemma cursor_advance {F} key b
(effect : forall (s : state 64 F) r t, evaluate (b,s)=(r,t) -> cursor_result key s r t)
(s : state 64 F) r t : evaluate (While (cursor_guard key) b,s)=(r,t) ->
clock s<=1+clock t \/ exists w, 0<clock s /\
evaluate (While (cursor_guard key) b,set_var key (ValWord w) (dec_clock s))=(r,t).
Proof.
intro run. rewrite evaluate_eqn in run; cbn [evaluate_body] in run.
destruct (eval s (cursor_guard key)) as [[[v]|fs|nm fs]|]; try (injection run as <- <-; left; lia).
destruct (negb _); [|injection run as <- <-; left; lia].
destruct (clock s =? 0) eqn:C; [apply N.eqb_eq in C; left; lia|]. apply N.eqb_neq in C.
rewrite fix_clock_evaluate in run. destruct (evaluate (b,dec_clock s)) as [o u] eqn:A.
destruct (effect _ _ _ A) as [saved update]. cbn [clock dec_clock set_clock] in saved.
destruct (repeats_loop o) eqn:again.
2: { destruct o as [res|]; [destruct res|]; try discriminate again; injection run as <- <-; left; lia. }
assert (next : evaluate (While (cursor_guard key) b,u)=(r,t)).
{ destruct o as [res|]; [destruct res|]; try discriminate again; exact run. }
destruct (update eq_refl) as [val U]. destruct val as [[w]|xs|nm xs].
1: right; exists w; split; [lia|subst u; exact next].
all: subst u; rewrite bad_cursor in next;
[injection next as <- <-; left; lia|intros w H; cbn [set_var locals set_locals] in H; rewrite FLOOKUP_UPDATE in H; destruct (decide _) in H; unfold ValWord in H; congruence].
Qed.

Theorem cursor_walk_cost {F} key b
(effect : forall (s : state 64 F) r t, evaluate (b,s)=(r,t) -> cursor_result key s r t)
: @terminating_budget F (While (cursor_guard key) b) (1+dimword 64).
Proof.
intros s r t _ run good.
destruct (FLOOKUP (locals s) key) as [[[w]|xs|nm xs]|] eqn:L.
2-4: rewrite bad_cursor in run; [injection run as <- <-; lia|intros w H; unfold ValWord in H; congruence].
set (frame := fun i : N => set_var key (ValWord (n2w i)) s).
assert (adv : forall i k r' t', i<dimword 64 -> evaluate (While (cursor_guard key) b,set_clock k (frame i))=(r',t') ->
r'<>Some panSem.TimeOut -> k<=1+clock t' \/ exists j, j<dimword 64 /\ 0<k /\ evaluate (While (cursor_guard key) b,set_clock (k-1) (frame j))=(r',t')).
{ intros i k o u _ E _.
destruct (cursor_advance _ _ effect _ _ _ E) as [ex|(new & pos & next)]; [left; exact ex|].
right. exists (w2n new); split; [apply w2n_lt|]. split; [exact pos|].
unfold frame; rewrite n2w_w2n. unfold frame in next.
unfold set_var in next; cbn [dec_clock set_clock clock set_locals locals] in next. rewrite FUPDATE_EQ in next. exact next. }
eapply (indexed_walk_cost (While (cursor_guard key) b) frame (dimword 64) adv (clock s) (w2n w));
[apply w2n_lt| |exact good].
change (evaluate (While (cursor_guard key) b,set_clock (clock s) (frame (w2n w)))=(r,t)).
unfold frame. rewrite n2w_w2n,(update_same_local s key w L).
replace (set_clock (clock s) s) with s by (destruct s; reflexivity); exact run.
Qed.
Definition leaf_ticks := 1+dimword 64.
Theorem leaf_budget {F} : @terminating_budget F (function_body guestFn_htab_find_leaf) leaf_ticks.
Proof.
apply term_decl,term_decl,term_decl. replace leaf_ticks with (leaf_ticks+0) by lia.
apply term_seq; [exact (cursor_walk_cost _ _ leaf_body_effect)|].
apply terminating_of_mapped,mapped_from_guest,free_body; reflexivity.
Qed.
End Qz7a.

Module Qz7b.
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
Import Qza.
Open Scope N_scope.

Import Qzb.

Import Qzc.
Import Ast.
Import string.

Import panProps.
Import Qzd Qzf Qz10 Qze.

Import Qz11.
Import Qz12.


Import Qz14 Qz13.
Local Opaque guest_table guestAst.


Import Classical.
Import alignment.

Import SourceSemantics Parameters.
Import Qz1c Qz20 Qz1e.
Import Qz21 Qz22.
Definition load_kind byte (e : exp 64) := if byte : bool then LoadByte e else panLang.Load One e.
Lemma out_of_range_load {F} byte (s : state 64 F) addr w :
memaddrs s=ordinaryDomain -> eval s addr=Some (ValWord w) -> ~writable_base w ->
eval s (load_kind byte addr)=None.
Proof.
intros D A outside. destruct byte; cbn [load_kind eval is_wf_shape]; rewrite A; cbn [ValWord].
- unfold mem_load_byte; destruct (memory s (byte_align w)); destruct (classical_dec (pred_set.IN (byte_align w) (memaddrs s))) as [inside|];
[exfalso; apply outside,ordinary_byte; now rewrite <- D|reflexivity].
- unfold mem_load; cbn [mem_load_f]. destruct (classical_dec (pred_set.IN w (memaddrs s))) as [inside|]; [|reflexivity].
exfalso; apply outside; rewrite D in inside; destruct (ordinary_cell _ inside); unfold writable_base; lia.
Qed.
Lemma failed_operand {F} (s : state 64 F) op xs e :
In e xs -> eval s e=None -> eval s (Op op xs)=None.
Proof.
intros member fail. assert (M : extra.OPT_MMAP (eval s) xs = None).
{ induction xs as [|x xs IH]; [contradiction|]. destruct member as [<-|member].
- cbn [extra.OPT_MMAP]; now rewrite fail.
- cbn [extra.OPT_MMAP]; rewrite (IH member); destruct (eval s x); reflexivity. }
cbn [eval]; rewrite M; reflexivity.
Qed.
Lemma store_before_fault {F} (s : state 64 F) dst rhs rest :
eval s rhs=None -> evaluate (Seq (Store dst rhs) rest,s)=(Some panSem.Error,s).
Proof.
intro bad. rewrite (evaluate_eqn (Seq _ _)); cbn [evaluate_body]; rewrite fix_clock_evaluate.
rewrite (evaluate_eqn (Store _ _)); cbn [evaluate_body]; rewrite bad.
destruct (eval s dst) as [[[w]|fs|nm fs]|]; reflexivity.
Qed.
Definition absorb := function_body guestFn_keccak_absorb_block.
Definition absorb_parts := match absorb with Dec _ _ _ (Seq (If g (While _ x) (While _ y)) finish)
=> (g,x,y,finish) | _ => (Const (n2w 0),panLang.Skip,panLang.Skip,panLang.Skip) end.
Definition absorb_test := fst (fst (fst absorb_parts)).
Definition aligned_step := snd (fst (fst absorb_parts)).
Definition unaligned_step := snd (fst absorb_parts).
Definition absorb_end := snd absorb_parts.
Definition block_ptr : exp 64 := Op Add [local_arg "blk";local_arg "i"].
Definition absorb_guard : exp 64 := Cmp Less (local_arg "i") (Const (n2w 136)).
Lemma indexed_pointer {F} (s : state 64 F) nm x i :
has_word s (strlit nm) x -> has_word s (strlit "i") i ->
eval s (Op Add [local_arg nm;local_arg "i"]) = Some (ValWord (x+i)%w).
Proof.
intros X I. cbn [eval local_arg extra.OPT_MMAP]. rewrite X,I.
change (Some (ValWord (x+(i+n2w 0))%w)=Some (ValWord (x+i)%w)).
now rewrite (proj1 WORD_ADD_0).
Qed.
Lemma first_absorb_fails {F} (s : state 64 F) w :
memaddrs s=ordinaryDomain -> has_word s (strlit "blk") w -> has_word s (strlit "i") (n2w 0) ->
~writable_base w -> evaluate (aligned_step,s)=(Some panSem.Error,s) /\
evaluate (unaligned_step,s)=(Some panSem.Error,s).
Proof.
intros D B I bad. pose proof (indexed_pointer s "blk" _ _ B I) as A. rewrite (proj1 WORD_ADD_0) in A.
split; apply store_before_fault.
- eapply failed_operand with (e:=panLang.Load One block_ptr); [cbn [In]; auto|].
exact (out_of_range_load false s _ w D A bad).
- match goal with |- eval _ (Op _ [_;?right]) = None => eapply failed_operand with (e:=right) end; [cbn [In]; auto|].
eapply failed_operand with (e:=LoadByte block_ptr); [cbn [In]; auto|]. exact (out_of_range_load true s _ w D A bad).
Qed.
Lemma first_iteration_fails {F} (s : state 64 F) body : has_word s (strlit "i") (n2w 0) ->
evaluate (body,dec_clock s)=(Some panSem.Error,dec_clock s) -> fails s (While absorb_guard body).
Proof.
intros I B. unfold fails. rewrite evaluate_eqn; cbn [evaluate_body]; rewrite fix_clock_evaluate.
assert (G : eval s absorb_guard = Some (ValWord (n2w 1))) by (cbn [absorb_guard local_arg eval]; rewrite I; reflexivity).
rewrite G. change (negb (bool_decide ((n2w 1 : word 64)=n2w 0))) with true.
destruct (clock s =? 0); [exact Logic.I|]. rewrite B; exact Logic.I.
Qed.
Theorem absorb_requires_input {F} (s : state 64 F) w : memaddrs s=ordinaryDomain ->
has_word s (strlit "blk") w -> ~writable_base w -> fails s absorb.
Proof.
intros D B bad. change absorb with (Dec (strlit "i") One (Const (n2w 0))
(Seq (If absorb_test (While absorb_guard aligned_step) (While absorb_guard unaligned_step)) absorb_end)).
unfold fails; rewrite evaluate_eqn; cbn [evaluate_body eval]; destruct (bool_decide _); [|exact Logic.I].
set (entry := set_locals _ s). assert (I : has_word entry (strlit "i") (n2w 0)) by reflexivity.
assert (V : has_word entry (strlit "blk") w) by (unfold has_word,entry; cbn [locals set_locals]; rewrite FLOOKUP_UPDATE; exact B).
destruct (first_absorb_fails (dec_clock entry) w D V I bad) as [X Y].
assert (failed_if : fails entry (If absorb_test (While absorb_guard aligned_step) (While absorb_guard unaligned_step))).
{ unfold fails; rewrite evaluate_eqn; cbn [evaluate_body].
destruct (eval entry absorb_test) as [[[b]|fs|nm fs]|]; try exact Logic.I.
destruct (negb _); [exact (first_iteration_fails entry _ I X)|exact (first_iteration_fails entry _ I Y)]. }
pose proof (fail_sequence _ absorb_end entry failed_if) as fail. unfold fails in fail.
destruct (evaluate (Seq _ absorb_end,entry)) as [[r|] t]; [destruct r|]; exact Logic.I || contradiction.
Qed.

Lemma absorb_call_pointer {F} (s t : state 64 F) stp addr w : mapped s ->
eval s addr=Some (ValWord w) ->
evaluate (discard "keccak_absorb_block" [stp;addr],s)=(None,t) -> writable_base w.
Proof.
intros M V E. destruct (Classical_Prop.classic (writable_base w)) as [ok|bad]; [exact ok|exfalso].
unfold discard in E; rewrite evaluate_eqn in E; cbn [evaluate_body extra.OPT_MMAP] in E.
rewrite V in E; destruct (eval s stp); try discriminate E. cbn [option.OPTION_BIND] in E.
unfold lookup_code in E. rewrite (proj1 M),absorption_lookup in E.
destruct (_ && _)%bool; [|discriminate E]. destruct (clock s =? 0); [discriminate E|].
rewrite fix_clock_evaluate in E. match type of E with context [evaluate (absorption,?entry)] =>
pose proof (absorb_requires_input entry w (proj2 M) eq_refl bad) as failed_call; unfold fails in failed_call;
change absorb with absorption in failed_call; destruct (evaluate (absorption,entry)) as [[r|] st];
[destruct r|]; discriminate E || contradiction end.
Qed.
End Qz7b.

Module Qz7c.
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
Import Qza.
Open Scope N_scope.

Import Qzb.

Import Qzc.
Import Ast.
Import string.

Import panProps.
Import Qzd Qzf Qz10 Qze.

Import Qz11.
Import Qz12.


Import Qz14 Qz13.
Local Opaque guest_table guestAst.


Import Classical.
Import alignment.

Import SourceSemantics Parameters.
Import Qz1c Qz20 Qz1e.
Import Qz21 Qz22.
Import Qz7b.
Definition hash_ptr : exp 64 := Op Add [local_arg "p";local_arg "i"].
Definition hash_step := snd (fst hash_parts).
Definition hash_rank {F} (s : state 64 F) := match eval s hash_ptr with
| Some (Val (Word w)) => arena_rank w 136 | _ => 0 end.
Lemma hash_rank_succ w : writable_base w ->
arena_rank (w+n2w 136)%w 136 < arena_rank w 136.
Proof.
intro H; unfold writable_base in H. unfold arena_rank,word_add; rewrite w2n_n2w.
change (w2n (n2w 136 : word 64)) with 136. rewrite N.mod_small by (change (w2n w+136<18446744073709551616); change (2701131776<=w2n w<33806089704) in H; lia).
rewrite !N.max_r by lia. destruct (N.leb_spec (w2n w+136) heapEnd).
- replace (heapEnd-w2n w+(136-1)) with ((heapEnd-(w2n w+136)+(136-1))+1*136) by lia. rewrite N.div_add by lia; lia.
- replace (heapEnd-(w2n w+136)) with 0 by lia. change (0 < (heapEnd-w2n w+135)/136). apply N.div_str_pos; lia.
Qed.
Lemma hash_step_progress {F} (s t : state 64 F) : mapped s -> evaluate (hash_step,s)=(None,t) ->
hash_rank t < hash_rank s.
Proof.
intros M E.
change hash_step with (Seq (discard "keccak_absorb_block" [local_arg "stp";hash_ptr])
(Assign Local (strlit "i") (increment (strlit "i") (n2w 136)))) in E.
destruct (seq_done _ _ _ _ E) as [u [call next]].
destruct (discard_done _ _ _ _ call) as [_ [vs args]]; cbn [extra.OPT_MMAP] in args.
destruct (eval s (local_arg "stp")), (eval s hash_ptr) as [actual|] eqn:ptr; try discriminate args.
cbn [hash_ptr local_arg eval extra.OPT_MMAP] in ptr.
destruct (FLOOKUP (locals s) (strlit "p")) as [[[base]|fs|nm fs]|] eqn:B,
(FLOOKUP (locals s) (strlit "i")) as [[[idx]|gs|nm' gs]|] eqn:I; try discriminate ptr.
pose proof (indexed_pointer s "p" base idx B I) as A.
pose proof (absorb_call_pointer s u (local_arg "stp") hash_ptr _ M A call) as ok.
pose proof (counter_effect_sound (strlit "p") hash_step 0 eq_refl s base B) as K.
pose proof (counter_effect_sound (strlit "i") hash_step 136 eq_refl s idx I) as S.
change (evaluate (hash_step,s)=(None,t)) in E. rewrite E,(proj1 WORD_ADD_0) in K; rewrite E in S.
unfold hash_rank,hash_ptr; rewrite A,(indexed_pointer _ _ _ _ K S),WORD_ADD_ASSOC. apply hash_rank_succ; exact ok.
Qed.
Definition hash_window := 44*window_budget 136.
Theorem full_blocks_window {F} : @mapped_budget F full_block_loop hash_window.
Proof.
intros s M. assert (bound : forall t : state 64 F, mapped t ->
clock t <= (1+hash_rank t)*44+clock (snd (evaluate (full_block_loop,t)))).
{ intro t. remember (hash_rank t) as n eqn:R; revert t R.
induction n as [n IH] using (well_founded_induction N.lt_wf_0).
intros t -> T. unfold full_block_loop; fold hash_step. rewrite evaluate_eqn; cbn [evaluate_body]; rewrite fix_clock_evaluate.
destruct (eval t _) as [[[w]|fs|nm fs]|]; try (cbn [snd]; lia).
destruct (negb _); [|cbn [snd]; lia]. destruct (clock t =? 0) eqn:Z; [apply N.eqb_eq in Z; lia|]. apply N.eqb_neq in Z.
pose proof (startup_tree_sound 32 hash_step 43 eq_refl (dec_clock t) (proj1 T)) as B.
destruct (evaluate (hash_step,dec_clock t)) as [[r|] u] eqn:E; cbn [snd clock dec_clock set_clock] in B.
- destruct r; try (cbn [snd]; lia). exfalso; exact (no_continue hash_step eq_refl _ _ E).
- pose proof (hash_step_progress (dec_clock t) u T E) as progress. change (hash_rank (dec_clock t)) with (hash_rank t) in progress.
specialize (IH _ progress u eq_refl (mapped_preserved _ _ _ _ E T)).
unfold full_block_loop in IH; fold hash_step in IH. lia. }
eapply N.le_trans; [exact (bound _ M)|]. apply N.add_le_mono_r. unfold hash_window; rewrite (N.mul_comm 44 (window_budget 136)).
apply N.mul_le_mono_r. unfold window_budget; apply N.add_le_mono_l. unfold hash_rank.
destruct (eval s hash_ptr) as [[[w]|fs|nm fs]|]; try lia; unfold arena_rank; apply N.Div0.div_le_mono; lia.
Qed.

Import Qz1f.
Definition keccak_path := [nested;right_seq;nested;left_seq].
Example actual_hash_site : site keccak_path hash_body = full_block_loop.
Proof. reflexivity. Qed.
Definition keccak_price := surround_price memory_table keccak_path hash_body hash_window.
Example keccak_checked : keccak_price = Some 49916596231.
Proof. vm_compute; reflexivity. Qed.
Local Transparent guest_table guestAst.
Example keccak_decl : FLOOKUP guest_table (strlit "keccak256") =
Some ([(strlit "p",One);(strlit "n",One);(strlit "out",One)],(hash_body,One)).
Proof. vm_compute; reflexivity. Qed.
Local Opaque guest_table guestAst memory_table hash_body.
Theorem keccak_callee {F} : @mapped_callee F (strlit "keccak256") 49916596231.
Proof.
eapply checked_mapped_callee; [exact keccak_decl|]. eapply (surround_sound memory_table keccak_path hash_body hash_window _ memory_table_sound).
- rewrite actual_hash_site. exact full_blocks_window.
- exact keccak_checked.
Qed.
End Qz7c.

Module Qz7d.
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
Import Qza.
Open Scope N_scope.

Import Qzb.

Import Qzc.
Import Ast.
Import string.

Import panProps.
Import Qzd Qzf Qz10 Qze.

Import Qz11.
Import Qz12.


Import Qz14 Qz13 Qz16.
Local Opaque guest_table guestAst.



Import Qz1b Qz1e Qz23 Qz22.
Import Qz24 Qz7c Qz74.
Definition block_seed := hash_table |+ (strlit "keccak256",49916596231) |+ (strlit "memeq",39853227350).
Definition block_table := summary_pass (summary_pass (summary_pass block_seed guestAst) guestAst) guestAst.
Theorem block_table_sound {F} : @mapped_sound F block_table.
Proof. apply mapped_pass,mapped_pass,mapped_pass,put_mapped; [apply put_mapped; [exact hash_table_sound|exact keccak_callee]|exact memeq_cost]. Qed.
End Qz7d.

Module Qz7e.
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
Import Qza.
Open Scope N_scope.

Import Qzb.

Import Qzc.
Import Ast.
Import string.

Import panProps.
Import Qzd Qzf Qz10 Qze.

Import Qz11.
Import Qz12.


Import Qz14 Qz13 Qz16.
Local Opaque guest_table guestAst.



Import Qz1b Qz1e Qz23 Qz22.
Import Qz1a Qz15.
Import SourceSemantics.
Import HostMemory.
Import Qz24.
Import ffi.
Import semanticsProps.
Local Opaque guest_table guestAst main_body startup_tree.

Import Qz25.
Import Qz6f Qz70 Qz71.









Definition db_tail := match function_body guestFn_nodedb_build with
| Dec _ _ _ (Seq _ tail) => tail | _ => panLang.Skip end.
Lemma db_with_tail {F} n : @terminating_budget F db_tail n ->
@terminating_budget F (function_body guestFn_nodedb_build) (62+n).
Proof.
intros tail s r t M E good.
change (evaluate (Dec (strlit "cap") One (Const (n2w 4)) (Seq db_capacity db_tail),s)=(r,t)) in E.
rewrite evaluate_eqn in E; cbn [evaluate_body eval] in E.
set (start := set_locals (locals s |+ (strlit "cap",ValWord (n2w 4))) s).
assert (V : has_word start (strlit "cap") (n2w 4)).
{ unfold has_word,start; cbn [set_locals locals]; rewrite FLOOKUP_UPDATE; destruct (decide _); congruence. }
destruct (bool_decide _) in E; [|injection E as <- <-; lia].
change ((let '(o,u) := evaluate (Seq db_capacity db_tail,start) in (o,set_locals (res_var (locals u) (strlit "cap", FLOOKUP (locals s) (strlit "cap"))) u))=(r,t)) in E.
destruct (evaluate (Seq db_capacity db_tail,start)) as [o u] eqn:A. injection E as <- <-.
rewrite evaluate_eqn in A; cbn [evaluate_body] in A; rewrite fix_clock_evaluate in A.
destruct (evaluate (db_capacity,start)) as [[v|] a] eqn:L.
- injection A as <- <-. pose proof (db_capacity_cost start _ _ V L good) as B.
cbn [clock set_locals] in *; unfold start in B; cbn [clock set_locals] in B; lia.
- pose proof (db_capacity_cost start _ _ V L ltac:(discriminate)) as B.
specialize (tail a _ _ (mapped_preserved _ _ _ _ L M) A good).
unfold start in B; cbn [clock set_locals] in *; lia.
Qed.
End Qz7e.

Module Qz7f.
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
Import Qza.
Open Scope N_scope.

Import Qzb.

Import Qzc.
Import Ast.
Import string.

Import panProps.
Import Qzd Qzf Qz10 Qze.

Import Qz11.
Import Qz12.


Import Qz14 Qz13 Qz16.
Local Opaque guest_table guestAst.



Import Qz1b Qz1e Qz23 Qz22.
Import Qz1a Qz15.
Import SourceSemantics.
Import HostMemory.
Import Qz24.
Import ffi.
Import semanticsProps.
Local Opaque guest_table guestAst main_body startup_tree.

Import Qz25.
Import Qz6f Qz70 Qz71.

Import Qz72 Qz26.

Import Qz7a Qz1f.

Definition insert_path := [nested;nested;nested;nested;right_seq;nested;right_seq;nested;nested;nested;nested;left_seq].
Definition insert_loop := site insert_path (function_body guestFn_htab_set).
Definition insert_body := match insert_loop with While _ b => b | _ => panLang.Skip end.
Example insert_shape : insert_loop=While (cursor_guard (strlit "n")) insert_body.
Proof. reflexivity. Qed.

Definition pair_result {F} cursor parent old (s : state 64 F) r t :=
clock t=clock s /\ (repeats_loop r=true -> exists new,
t=set_var cursor new (set_var parent (ValWord old) s)).

Lemma restore_after_two {F} tmp parent key v a b (s : state 64 F) :
tmp<>parent -> tmp<>key ->
let inner := set_var key b (set_var parent a (set_var tmp v s)) in
set_locals (res_var (locals inner) (tmp,FLOOKUP (locals s) tmp)) inner =
set_var key b (set_var parent a s).
Proof.
intros d1 d2; cbv zeta.
assert (M : forall lc, res_var (((lc |+ (tmp,v)) |+ (parent,a)) |+ (key,b)) (tmp,FLOOKUP lc tmp) =
(lc |+ (parent,a)) |+ (key,b)).
{ intro lc; apply fmap_eq_flookup; intro x. rewrite FLOOKUP_pan_res_var_thm.
repeat rewrite FLOOKUP_UPDATE; repeat destruct (decide _); congruence. }
cbn [set_var upd_locals locals set_locals]; rewrite M; destruct s; reflexivity.
Qed.

Lemma remember_choice {F} cursor parent g l h (s : state 64 F) r t old : has_word s cursor old ->
evaluate (Seq (Assign Local parent (Var Local cursor)) (If g (Assign Local cursor l) (Assign Local cursor h)),s)=(r,t) ->
pair_result cursor parent old s r t.
Proof.
intro W. rewrite evaluate_eqn; cbn [evaluate_body]; rewrite fix_clock_evaluate.
rewrite (evaluate_eqn (Assign _ _ _)); cbn [evaluate_body eval]; rewrite W.
destruct (is_valid_value _ _ _ _); [|intro E; injection E as <- <-; split; [reflexivity|discriminate]].
intro E. exact (cursor_choice _ _ _ _ _ _ _ E).
Qed.

Lemma insert_effect {F} (s : state 64 F) r t old : has_word s (strlit "n") old ->
evaluate (insert_body,s)=(r,t) -> pair_result (strlit "n") (strlit "p") old s r t.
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
apply (remember_choice _ _ _ _ _ _ _ _ old I) in S. destruct S as [C U]; split; [exact C|].
intro repeat; destruct (U repeat) as [new ->]. exists new. apply restore_after_two; discriminate.
Qed.
Lemma pair_advance {F} key parent b
(effect : forall (s : state 64 F) r t old, has_word s key old -> evaluate (b,s)=(r,t) -> pair_result key parent old s r t)
(s : state 64 F) r t : evaluate (While (cursor_guard key) b,s)=(r,t) ->
clock s<=1+clock t \/ exists old w, 0<clock s /\
evaluate (While (cursor_guard key) b,set_var key (ValWord w) (set_var parent (ValWord old) (dec_clock s)))=(r,t).
Proof.
intro run. destruct (FLOOKUP (locals s) key) as [[[old]|xs|nm xs]|] eqn:W.
2-4: rewrite bad_cursor in run; [injection run as <- <-; left; lia|intros w H; unfold ValWord in H; congruence].
rewrite evaluate_eqn in run; cbn [evaluate_body] in run.
destruct (eval s (cursor_guard key)) as [[[v]|fs|nm fs]|]; try (injection run as <- <-; left; lia).
destruct (negb _); [|injection run as <- <-; left; lia].
destruct (clock s =? 0) eqn:C; [apply N.eqb_eq in C; left; lia|]. apply N.eqb_neq in C.
rewrite fix_clock_evaluate in run. destruct (evaluate (b,dec_clock s)) as [o u] eqn:A.
destruct (effect (dec_clock s) _ _ old W A) as [saved update]. cbn [clock dec_clock set_clock] in saved.
destruct (repeats_loop o) eqn:again.
2: { destruct o as [res|]; [destruct res|]; try discriminate again; injection run as <- <-; left; lia. }
assert (next : evaluate (While (cursor_guard key) b,u)=(r,t)).
{ destruct o as [res|]; [destruct res|]; try discriminate again; exact run. }
destruct (update eq_refl) as [val U]. destruct val as [[w]|xs|nm xs].
1: right; exists old,w; split; [lia|subst u; exact next].
all: subst u; rewrite bad_cursor in next;
[injection next as <- <-; left; lia|intros w H; cbn [set_var locals set_locals] in H; rewrite FLOOKUP_UPDATE in H; destruct (decide _) in H; unfold ValWord in H; congruence].
Qed.


Definition word_pair (a b : word 64) := w2n b + w2n a*dimword 64.
Definition pair_size := dimword 64*dimword 64.
Lemma pair_range a b : word_pair a b < pair_size.
Proof. unfold word_pair,pair_size. pose proof (w2n_lt a); pose proof (w2n_lt b); nia. Qed.
Lemma pair_high a b : n2w (word_pair a b / dimword 64)=a.
Proof.
unfold word_pair. rewrite N.div_add by discriminate.
rewrite N.div_small by apply w2n_lt. cbn [N.add]; apply n2w_w2n.
Qed.
Lemma pair_low a b : n2w (word_pair a b mod dimword 64)=b.
Proof. unfold word_pair. rewrite N.Div0.mod_add,N.mod_small by apply w2n_lt. apply n2w_w2n. Qed.
Definition assign_pair {F} key parent a b (s : state 64 F) := set_var key b (set_var parent a s).
Lemma pair_shadow {F} key parent a b c d k (s : state 64 F) :
assign_pair key parent c d (dec_clock (set_clock k (assign_pair key parent a b s))) =
set_clock (k-1) (assign_pair key parent c d s).
Proof.
assert (M : forall lc, (((lc |+ (parent,a)) |+ (key,b)) |+ (parent,c)) |+ (key,d) =
(lc |+ (parent,c)) |+ (key,d)).
{ intro lc; apply fmap_eq_flookup; intro x. repeat rewrite FLOOKUP_UPDATE.
repeat destruct (decide _); congruence. }
unfold assign_pair,set_var.
destruct s; cbn [panSem.locals set_locals dec_clock set_clock panSem.clock]; unfold set_clock,set_locals; cbn; rewrite M; reflexivity.
Qed.
Definition insert_ticks := 2+pair_size.
Theorem insert_loop_budget {F} : @terminating_budget F insert_loop insert_ticks.
Proof.
rewrite insert_shape. intros s r t _ run good.
set (walk := While (cursor_guard (strlit "n")) insert_body).
set (frame := fun i => assign_pair (strlit "n") (strlit "p")
(ValWord (n2w (i/dimword 64))) (ValWord (n2w (i mod dimword 64))) s).
assert (decode : forall a b, frame (word_pair a b)=assign_pair (strlit "n") (strlit "p") (ValWord a) (ValWord b) s).
{ intros a b; unfold frame; now rewrite pair_high,pair_low. }
assert (adv : forall i k o u, i<pair_size -> evaluate (walk,set_clock k (frame i))=(o,u) ->
o<>Some panSem.TimeOut -> k<=1+clock u \/ exists j, j<pair_size /\ 0<k /\ evaluate (walk,set_clock (k-1) (frame j))=(o,u)).
{ intros i k o u _ E _. destruct (pair_advance _ _ _ insert_effect _ _ _ E) as [stop|(old & new & pos & next)].
- left; exact stop.
- right; exists (word_pair old new); split; [apply pair_range|]. split; [exact pos|].
rewrite decode. fold walk in next. change (evaluate (walk,assign_pair (strlit "n") (strlit "p") (ValWord old) (ValWord new) (dec_clock (set_clock k (frame i))))=(o,u)) in next.
unfold frame in next; rewrite pair_shadow in next; exact next. }
destruct (pair_advance _ _ _ insert_effect _ _ _ run) as [stop|(old & new & pos & next)].
- unfold insert_ticks; lia.
- fold walk in next. change (evaluate (walk,set_clock (clock s-1) (assign_pair (strlit "n") (strlit "p") (ValWord old) (ValWord new) s))=(r,t)) in next.
rewrite <- decode in next. pose proof (indexed_walk_cost walk frame pair_size adv (clock s-1) (word_pair old new)
r t (pair_range old new) next good) as bound. unfold insert_ticks; lia.
Qed.
Example insert_prices : statement_steps insert_loop=4 /\ block_bound statement_steps insert_body=Some 42.
Proof. vm_compute; split; reflexivity. Qed.
Theorem insert_loop_steps {F} (s : state 64 F) r t : mapped s -> evaluate (insert_loop,s)=(r,t) ->
r<>Some panSem.TimeOut ->
exists k, loop_work statement_steps (cursor_guard (strlit "n")) insert_body s k /\ k<=4+46*insert_ticks.
Proof.
intros M E good. destruct (loop_work_bound statement_steps (cursor_guard (strlit "n")) insert_body 42
(proj2 insert_prices) s) as [k [work B]]. rewrite <- insert_shape in B.
rewrite (proj1 insert_prices),E in B. cbn [snd] in B. pose proof (insert_loop_budget s r t M E good).
exists k; split; [exact work|lia].
Qed.
End Qz7f.
