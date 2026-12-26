From Candidate Require Import ProofBatch0008 ProofBatch0000 ProofBatch0003 ProofBatch0005 ProofBatch0001 ProofBatch0007 ProofBatch0004 ProofBatch0006.
From Galette Require Base Classical.
From Galette.HOL.src.n_bit Require words byte alignment.
From Galette.HOL.src.n_bit.words Require lemmas.
From Galette.HOL.src.list.src Require list rich_list.
From InitE.Guest Require GasLimit HostMemory Ast.
From InitE.InitE Require Parameters SourceSemantics.
From Galette.cakeml.pancake.semantics Require panSem panProps.
From Galette.HOL.src.string Require string.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.HOL.src.finite_maps Require finite_map alist.
From Galette.cakeml.compiler.encoders.asm Require asm.
From Galette.cakeml.pancake Require panLang.
From Galette.cakeml.semantics.ffi Require ffi.
From Galette.HOL.src.list.src.list Require extra.
From Galette.cakeml.compiler.backend Require backend_common.
From Galette.cakeml.pancake.proofs Require pan_globalsProof.
From Galette.cakeml.semantics Require ast.

Module Qz120.
Import Base Classical.
Import words byte alignment.
Import lemmas.
Import list rich_list.
Import GasLimit HostMemory.
Import Parameters.
Import panSem.
Import Qz11e Qz11d Qzb.
Import string.
Import mlstring.
Import Qz11c.
Open Scope N_scope.

Lemma input_octet_lane input k j : j<8 ->
get_byte (n2w j) (word_of_bytes false (n2w 0:word 64)
(host_octets input k (COUNT_LIST 8))) false = nthN (k+j) input (n2w 0).
Proof.
intro J;rewrite get_byte_word_of_bytes_le by (change (8<=64 /\ j<8);lia).
assert (cases:j=0 \/ j=1 \/ j=2 \/ j=3 \/ j=4 \/ j=5 \/ j=6 \/ j=7) by lia.
repeat destruct cases as [->|cases];try subst j;reflexivity.
Qed.

Theorem copied_word_byte {F} (s:state 64 F) input k (dst:word 64) j :
aligned 3 dst=true -> memaddrs s dst -> be s=false -> j<8 ->
memory s dst=Word (word_of_bytes false (n2w 0) (host_octets input k (COUNT_LIST 8))) ->
mem_load_byte (memory s) (memaddrs s) (be s) (dst+n2w j)%w=
Some(nthN (k+j) input (n2w 0)).
Proof.
intros Aligned Mapped Endian J Stored.
assert (Small:w2n (n2w j:word 64)=j) by (rewrite w2n_n2w;apply N.mod_small;change (j<18446744073709551616);lia).
assert (Base:byte_align (dst+n2w j)%w=dst).
{ apply (align_add_aligned 3);rewrite Small;auto. }
unfold mem_load_byte;rewrite Base,Stored,Endian.
destruct (classical_dec _) as [|Bad];[|contradiction].
rewrite <- (input_octet_lane input k j J);f_equal;unfold get_byte;f_equal;f_equal.
unfold byte_index,word_add;rewrite w2n_n2w,Small;change (8*((w2n dst+j) mod 18446744073709551616 mod 8)=8*(j mod 8)).
apply aligned_iff in Aligned;change (w2n dst mod 8=0) in Aligned.
pose proof (w2n_lt dst) as Bound;change (w2n dst<18446744073709551616) in Bound.
assert (Room:w2n dst+j<18446744073709551616) by lia.
rewrite (N.mod_small _ _ Room),N.Div0.add_mod,Aligned,N.add_0_l,N.Div0.mod_mod;reflexivity.
Qed.

Definition copied_input_words {F} (s:state 64 F) base input bytes :=
forall k, k mod 8=0 -> k<bytes ->
let dst:=(base+n2w k)%w in
aligned 3 dst=true /\ memaddrs s dst /\
memory s dst=Word (word_of_bytes false (n2w 0) (host_octets input k (COUNT_LIST 8))).

Lemma copied_words_cover_input {F} (s:state 64 F) base input bytes :
copied_input_words s base input bytes -> be s=false ->
inputStart+16+bytes<=inputEnd -> host_copy s base input bytes.
Proof.
intros Words Endian Room i Inside.
set (k:=i/8*8);set (j:=i mod 8).
assert (Split:i=k+j) by (unfold k,j;pose proof (N.div_mod i 8 ltac:(discriminate));lia).
assert (Lane:j<8) by (apply N.mod_lt;discriminate).
destruct (Words k ltac:(unfold k;apply N.Div0.mod_mul) ltac:(lia)) as (Aligned & Mapped & Stored).
pose proof (copied_word_byte s input k (base+n2w k)%w j Aligned Mapped Endian Lane Stored) as Byte.
rewrite <-WORD_ADD_ASSOC,word_add_n2w,<-Split in Byte.
rewrite Byte,host_input_byte_at by lia;reflexivity.
Qed.
End Qz120.

Module Qz121.
Import Base Classical.
Import words byte alignment.
Import rich_list.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import ffi.
Import HostMemory GasLimit.
Import Parameters SourceSemantics.
Import Qz76 Qz19 Qzb Qz11f Qz120 Qz11e Qzb4 Qz11c Qz11d.
Open Scope N_scope.

Definition copy_guard : exp 64 := Cmp Lower (Var Local (strlit "i")) (Var Local (strlit "len")).
Lemma copy_guard_test {F} (s:state 64 F) k len :
has_word s (strlit "i") (n2w k) -> has_word s (strlit "len") (n2w len) ->
k<dimword 64 -> len<dimword 64 ->
eval s copy_guard=Some(ValWord(if k<?len then n2w 1 else n2w 0)).
Proof.
intros I L K N;unfold copy_guard;cbn [eval];rewrite I,L;cbn [ValWord word_cmp].
rewrite word_lo_w2n,!w2n_n2w,!N.mod_small by assumption;reflexivity.
Qed.

Lemma copy_step_no_break {F} (s t:state 64 F) : evaluate(copy_step,s)<>(Some panSem.Break,t).
Proof.
unfold copy_step,copy_tail,blob,Qzd.function_body;cbn [Ast.guestFn_input_blob body].
rewrite evaluate_eqn;cbn [evaluate_body];rewrite fix_clock_evaluate.
match goal with |- context [evaluate (?p,s)]=>rewrite (evaluate_eqn p s) end.
cbn [evaluate_body];unfold sh_mem_load;cbn [nb_op N.eqb].
destruct (eval s _) as [[[addr]| | ]|];try discriminate.
destruct (lookup_kvar _ _ _) as [[[w]| | ]|];try discriminate.
destruct (classical_dec _);try discriminate;destruct (call_FFI _ _ _ _);try discriminate.
apply Qz76.break_free_sound;reflexivity.
Qed.

Lemma extend_copy input base k (s t:state 64 HostMemory) :
k mod 8=0 -> k+8<dimword 64 ->
aligned 3 (base+n2w k)%w=true -> memaddrs t=memaddrs s ->
copied_input_words s base input k ->
memory t (base+n2w k)%w=Word(word_of_bytes false (n2w 0) (host_octets input k (rich_list.COUNT_LIST 8))) ->
(forall other,other<>(base+n2w k)%w -> memory t other=memory s other) ->
memaddrs t (base+n2w k)%w -> copied_input_words t base input (k+8).
Proof.
intros K Size A Dom Prev Written Other Valid j Al LT.
destruct (N.eq_dec j k) as [->|Diff];[repeat split;assumption|].
assert (Before:j<k) by lia.
destruct (Prev j Al Before) as (Align & In & Word).
split;[exact Align|]. split;[rewrite Dom;exact In|].
rewrite Other;[exact Word|]. intro Eq;apply Diff,(proj1 (offset_equal base j k ltac:(lia) ltac:(lia)));exact Eq.
Qed.

Theorem completed_copy_state input base len (s t:state 64 HostMemory) :
aligned 3 base=true -> inputStart+16+len<=inputEnd ->
forall k old, k mod 8=0 -> k<=len+7 ->
has_word s (strlit "i") (n2w k) -> has_word s (strlit "len") (n2w len) ->
has_word s (strlit "p") base -> has_word s (strlit "w") old ->
ffi_state_oracle (panSem.ffi s)=sourceOracle ->
ffi_state_ffi_state (panSem.ffi s)=guestHostMemory input ->
sh_memaddrs s=sharedDomain -> copied_input_words s base input k ->
evaluate(While copy_guard copy_step,s)=(None,t) ->
has_word t (strlit "p") base /\ has_word t (strlit "len") (n2w len) /\ copied_input_words t base input len.
Proof.
intros Align Cap;change (1073741840+len<=1207959552) in Cap;revert s t.
enough (Loop:forall rem k, rem=len+7-k -> forall (s t:state 64 HostMemory) old,
k mod 8=0 -> k<=len+7 ->
has_word s (strlit "i") (n2w k) -> has_word s (strlit "len") (n2w len) ->
has_word s (strlit "p") base -> has_word s (strlit "w") old ->
ffi_state_oracle (panSem.ffi s)=sourceOracle ->
ffi_state_ffi_state (panSem.ffi s)=guestHostMemory input ->
sh_memaddrs s=sharedDomain -> copied_input_words s base input k ->
evaluate(While copy_guard copy_step,s)=(None,t) -> has_word t (strlit "p") base /\ has_word t (strlit "len") (n2w len) /\ copied_input_words t base input len)
by (intros s t k old;exact (Loop _ k eq_refl s t old)).
induction rem as [rem IH] using (well_founded_induction N.lt_wf_0).
intros k -> s t old K Range I L P W Oracle Host Shared Prev Run.
rewrite evaluate_eqn in Run;cbn [evaluate_body] in Run;rewrite fix_clock_evaluate in Run.
assert (Small:k+8<dimword 64) by (change (k+8<18446744073709551616);lia).
rewrite (copy_guard_test s k len I L ltac:(lia) ltac:(change (len<18446744073709551616);lia)) in Run.
destruct (N.ltb_spec k len) as [More|Done].
2:{ change (negb (bool_decide (n2w 0=(n2w 0:word 64)))) with false in Run.
injection Run as <-;split;[exact P|split;[exact L|]];intros j Al J;apply Prev;[assumption|lia]. }
change (negb (bool_decide (n2w 1=(n2w 0:word 64)))) with true in Run.
destruct (clock s=?0);[discriminate Run|].
destruct (evaluate(copy_step,dec_clock s)) as [[r|] mid] eqn:Step.
- destruct r;try discriminate Run.
+ exfalso;exact (copy_step_no_break _ _ Step).
+ exfalso;pose proof (counter_effect_sound (strlit "i") copy_step 8 eq_refl (dec_clock s) _ I) as Post.
rewrite Step in Post;exact Post.
- assert (Room:inputStart+16+k+8<=inputEnd) by (change (1073741840+k+8<=1207959552);lia).
assert (Mapped:sh_memaddrs s (n2w(inputStart+16+k))).
{ rewrite Shared;split.
- apply MOD_0_aligned;change ((1073741840+k) mod 8=0);lia.
- left;rewrite w2n_n2w,N.mod_small;change (1073741824<=1073741840+k<1207959552) ||
change (1073741840+k<18446744073709551616);lia. }
destruct (input_copy_iteration input k base old (dec_clock s) mid I P W Oracle Host Mapped Room Step)
as (Written & Others & Valid & Host' & Loc).
destruct (evaluate_invariants _ _ _ _ Step) as (Dom & Sh & _ & _ & _ & _ & _ & Oracle').
eapply (IH (len+7-(k+8)) ltac:(lia) (k+8) eq_refl mid t
(word_of_bytes false (n2w 0) (host_octets input k (rich_list.COUNT_LIST 8)))).
+ lia.
+ lia.
+ unfold has_word;rewrite Loc,FLOOKUP_UPDATE;reflexivity.
+ unfold has_word;rewrite Loc,!FLOOKUP_UPDATE;exact L.
+ unfold has_word;rewrite Loc,!FLOOKUP_UPDATE;exact P.
+ unfold has_word;rewrite Loc,!FLOOKUP_UPDATE;reflexivity.
+ rewrite Oracle';exact Oracle.
+ exact Host'.
+ rewrite Sh;exact Shared.
+ eapply (extend_copy input base k (dec_clock s) mid);try eassumption.
apply (proj1 (aligned_add_sub_cor 3 base (n2w k) (conj Align (MOD_0_aligned k 3 K)))).
+ exact Run.
Qed.
End Qz121.

Module Qz122.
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
Import Qzd Qzf Qzb Qz14 Qz20 Qz1e Qz7b Qz7c Qz22 Qz11 Qz13 Qze Qz1f.
Import asm.
Import panLang.
Open Scope N_scope.

Import Qzee Qz77 Qz25 Qz71 Qz73 Qz8d Qz84 Qzed.

Definition sha_body := function_body guestFn_sha256.
Definition sha_step := Seq (discard "sha256_block" [Var Global (strlit "sha_st");hash_ptr])
(Assign Local (strlit "i") (increment (strlit "i") (n2w 64))).
Definition sha_rank {F} (s:state 64 F) :=
match eval s hash_ptr with Some(Val(Word w))=>heapEnd-w2n w | _=>0 end.
Local Opaque guest_table evaluate.
Lemma sha_progress {F} (s t:state 64 F) : mapped s -> evaluate(sha_step,s)=(None,t) ->
sha_rank t<sha_rank s.
Proof.
intros M E;pose proof E as Run;unfold sha_step in E;destruct (seq_done _ _ _ _ E) as (u & C & S).
destruct (discard_done _ _ _ _ C) as [_ [vs args]];cbn [extra.OPT_MMAP] in args.
destruct (eval s (Var Global (strlit "sha_st"))),(eval s hash_ptr) as [actual|] eqn:ptr;try discriminate args.
cbn [hash_ptr local_arg eval extra.OPT_MMAP] in ptr.
destruct (FLOOKUP (locals s) (strlit "p")) as [[[base]|fs|nm fs]|] eqn:B,
(FLOOKUP (locals s) (strlit "i")) as [[[idx]|gs|nm' gs]|] eqn:I;try discriminate ptr.
pose proof (indexed_pointer s "p" base idx B I) as A.
pose proof (sha_call_reads s u _ hash_ptr _ M A C) as Valid.
pose proof (counter_effect_sound (strlit "p") sha_step 0 eq_refl s base B) as K.
pose proof (counter_effect_sound (strlit "i") sha_step 64 eq_refl s idx I) as Inc.
rewrite Run,(proj1 WORD_ADD_0) in K;rewrite Run in Inc.
unfold sha_rank,hash_ptr;rewrite A,(indexed_pointer _ _ _ _ K Inc),WORD_ADD_ASSOC.
cbn [ValWord];unfold writable_base in Valid;unfold word_add at 1;rewrite w2n_n2w;
change (w2n (n2w 64:word 64)) with 64;rewrite N.mod_small;
change heapEnd with 33806089704 in *;change (dimword 64) with 18446744073709551616;lia.
Qed.

Definition sha_prices := fold_left add_nested (map strlit
["sha256_state_init";"sha256_block";"bswap64";"st_be32";"st_be64";"sha256_finish"]) header_costs.
Lemma sha_prices_sound {F}: @term_sound F sha_prices.
Proof. exact (fold_property add_nested (@term_sound F) (@add_nested_sound F) _ _ (@header_costs_sound F)). Qed.
Lemma sha_step_price {F} : @terminating_budget F sha_step 1.
Proof. apply (nested_quote_sound sha_prices sha_prices_sound);vm_compute;reflexivity. Qed.

Definition sha_window := 2*(1+heapEnd).
Lemma sha_loop_price {F} g : @terminating_budget F (While g sha_step) sha_window.
Proof.
intros s r t M E Ok.
set (inv:=fun (st:state 64 F) n=>mapped st /\ n=1+sha_rank st).
assert (Bound:clock s<=2*(1+sha_rank s)+clock t).
{ eapply (ranked_while g sha_step inv 2);[|split;auto|exact E|exact Ok].
intros st n v ret u [T ->] guard nz pos Run Good;split.
- pose proof (sha_step_price (dec_clock st) _ _ T Run Good) as Price;cbn [dec_clock clock set_clock] in Price;lia.
- destruct ret as [exit|];[destruct exit|];try lia.
+ exfalso;exact (no_continue sha_step eq_refl _ _ Run).
+ exists (1+sha_rank u);split;[|split;[exact (mapped_preserved _ _ _ _ Run T)|reflexivity]].
pose proof (sha_progress (dec_clock st) u T Run) as Smaller;change (sha_rank (dec_clock st)) with (sha_rank st) in Smaller;lia. }
assert (Cap:sha_rank s<=heapEnd) by
(unfold sha_rank;destruct (eval s hash_ptr) as [[[w]| | ]|];lia).
unfold sha_window;lia.
Qed.

Definition sha_ticks := 18446744181174958418.
Theorem sha_budget {F} : @terminating_callee F (strlit "sha256") sha_ticks.
Proof.
apply (term_checked_callee _ [(strlit "p",One);(strlit "len",One);(strlit "out",One)] sha_body One);
[vm_compute;reflexivity|].
assert (weaken:forall p n m,@terminating_budget F p n -> n<=m -> @terminating_budget F p m)
by (intros p n m P L s r t M E G;pose proof (P s r t M E G);lia).
eapply weaken;[|shelve].
unfold sha_body,function_body;cbn [guestFn_sha256 body].
Ltac sha_quote := match goal with |- @terminating_budget _ ?p _ =>
let q:=eval vm_compute in (nested_quote sha_prices p) in
lazymatch q with Some ?k=>exact (nested_quote_sound sha_prices sha_prices_sound p k ltac:(vm_compute;reflexivity)) end end.
apply term_seq;[sha_quote|];apply term_decl,term_seq;[apply sha_loop_price|sha_quote].
Unshelve. apply N.le_refl.
Qed.
End Qz122.

Module Qz123.
Import Base.
Import words.
Import lemmas.
Import asm.
Import panLang.
Import panSem.
Import Qz16 Qzb Qzc Qz76 Qz10 Qz8c Qzf8 Qzf6 Qz1e Qzfc Qzeb Qz6f Qzf7.
Open Scope N_scope.
Import mlstring.
Import finite_map.
Import string.
Import Qz17 Qz117 Qz116 Qzf Qzd.
Import Ast.
Open Scope N_scope.
Import Qz8e.
Definition positive_guard key := Cmp Lower (panLang.Const (n2w 0)) (Var Local key) : exp 64.
Lemma positive_guard_taken {F} key (s:state 64 F) v :
eval s (positive_guard key)=Some(ValWord v) -> v<>n2w 0 -> exists w,has_word s key w /\ 0<w2n w.
Proof.
unfold positive_guard;cbn [eval];destruct (FLOOKUP (locals s) key) as [[[w]| | ]|] eqn:W;try discriminate.
cbn [ValWord word_cmp];rewrite word_lo_w2n;change (w2n (n2w 0:word 64)) with 0.
destruct (N.ltb_spec 0 (w2n w));intros [= <-] NZ;[exists w;auto|contradiction].
Qed.
Lemma decrement_then_frame {F} key rest (s t:state 64 F) w r :
has_word s key w -> framed key rest=true ->
evaluate(Seq (subtract_one key) rest,s)=(r,t) -> resumes r -> has_word t key (w-n2w 1)%w.
Proof.
intros V keep E ok;rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite fix_clock_evaluate in E.
rewrite (evaluate_eqn (subtract_one key)) in E;cbn [subtract_one evaluate_body] in E.
assert (A:eval s (Op Sub [Var Local key;panLang.Const (n2w 1)])=Some(ValWord(w-n2w 1)%w)) by (cbn [eval extra.OPT_MMAP];rewrite V;reflexivity).
rewrite A in E;destruct (is_valid_value _ _ _ _);[|injection E as <- _;contradiction].
change (FLOOKUP (locals t) key=Some(ValWord(w-n2w 1)%w)).
rewrite (framed_sound _ _ keep _ _ _ E ok);cbn [set_kvar set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct (decide _);congruence.
Qed.
Lemma countdown_fine {F} key rest b : framed key rest=true ->
let body:=Seq (subtract_one key) rest in @fine_budget F statement_steps body b ->
let p:=While (positive_guard key) body in forall (s:state 64 F) r t k,mapped s ->
evaluate(p,s)=(r,t) -> r<>Some TimeOut -> source_work statement_steps p s=Some k ->
k<=statement_steps p+(statement_steps p+b)*ordered_index w2n s key.
Proof.
intros keep body paid p s r t k M E good W.
eapply (ranked_fine_work statement_steps _ _ (fun st j=>mapped st /\ j=ordered_index w2n st key) b);
[|exact (conj M eq_refl)|exact E|exact good|exact W].
intros st j v res u [Map ->] G nz _ run ok;split.
- intros h H;exact (paid (dec_clock st) res u h Map run ok H).
- destruct (positive_guard_taken _ _ _ G nz) as (w & local & pos).
rewrite (ordered_index_word _ _ _ _ local).
assert (pred:w2n (w-n2w 1)%w=w2n w-1) by (rewrite word_sub_w2n;[reflexivity|rewrite word_ls_w2n;change ((1<=?w2n w)=true);apply N.leb_le;lia]).
destruct res as [exit|];[destruct exit|];try exact pos.
all:pose proof (decrement_then_frame key rest (dec_clock st) u w _ local keep run I) as step;
exists (w2n w-1);split;[lia|split;[exact (mapped_preserved _ _ _ _ run Map)|rewrite (ordered_index_word _ _ _ _ step);lia]].
Qed.

Definition guard_key (g:exp 64) :=
match g with Cmp Lower (panLang.Const w) (Var Local k)=>if decide (w=n2w 0) then Some k else None|_=>None end.
Definition down_head (key:mlstring) (p:prog 64) :=
match p with Assign Local dst (Op Sub [Var Local src;panLang.Const w])=>
bool_decide (dst=key /\ src=key /\ w=n2w 1) | _=>false end.
Lemma guard_key_sound g k : guard_key g=Some k -> g=positive_guard k.
Proof.
unfold guard_key;repeat match goal with |- context [match ?x with _=>_ end] => destruct x;try discriminate end;intros [= <-];subst;reflexivity.
Qed.
Lemma down_head_sound k p : down_head k p=true -> p=subtract_one k.
Proof.
unfold down_head;repeat match goal with |- context [match ?x with _=>_ end] => destruct x;try discriminate end.
intros H;apply bool_decide_spec in H as [-> [-> ->]];reflexivity.
Qed.
Definition down_extra callee (g:exp 64) (p:prog 64) : option N :=
match guard_key g,p with
| Some k,Seq head rest=>if down_head k head then
if framed k rest then option_map (fun b=>(statement_steps (While g p)+b)*(dimword 64-1)) (normal_quote callee p) else None else None
| _,_=>None end.
Local Opaque framed normal_quote guard_key down_head.
Lemma down_extra_sound {F} callee : @normal_env F callee -> forall g p n,
down_extra callee g p=Some n -> @fine_budget F statement_steps (While g p) (statement_steps (While g p)+n).
Proof.
intros env g p n;unfold down_extra;destruct (guard_key g) as [k|] eqn:G;[|discriminate].
destruct p;try discriminate;destruct (down_head k p1) eqn:D;[|discriminate].
destruct (framed k p2) eqn:C;[|discriminate].
apply guard_key_sound in G;apply down_head_sound in D;subst.
destruct (normal_quote _ _) as [b|] eqn:B;[|discriminate].
intros [= <-] s r t j M E good W.
pose proof (countdown_fine k p2 b C (normal_quote_sound _ env _ _ B) s r t j M E good W) as Pay.
apply (N.le_trans _ _ _ Pay);apply N.add_le_mono_l,N.mul_le_mono_l;unfold ordered_index.
destruct (FLOOKUP _ _) as [[[w]| | ]|];try apply N.le_0_l;pose proof (w2n_lt w) as LT;change (w2n w<18446744073709551616) in LT;lia.
Qed.
Definition down_quote callee := normal_quote_using (down_extra callee) callee.
Lemma down_quote_sound {F} callee : @normal_env F callee -> forall p n,down_quote callee p=Some n -> @fine_budget F statement_steps p n.
Proof.
intros env p n;apply normal_quote_using_sound;[exact env|].
revert p;fix IH 1;intros p;destruct p;cbn [loop_obligations];try exact I;try solve [split;apply IH|apply IH].
- apply down_extra_sound,env.
- destruct o as [[dst [[tag [key h]]|]]|];try exact I;apply IH.
Qed.

Definition crypto_down_names := List.map strlit ["fp_pow";"bls_fp_pow";"fp2_pow";"fp12_pow_absx";"g1_mul";"g2_mul";"pair_miller_loop";"fq_mul_small"].
Definition quote_down_name table name := match FLOOKUP guest_table name with Some(_,(p,_))=>down_quote (normal_lookup table) p | None=>None end.





Definition add_down table name := match quote_down_name table name return summary_map with
|Some n=>table |+ (name,n)|None=>table end.
Local Opaque guest_table down_quote.
Lemma add_down_sound {F} m name : @normal_env F (normal_lookup m) -> @normal_env F (normal_lookup (add_down m name)).
Proof.
intros env;unfold add_down,quote_down_name;destruct (FLOOKUP guest_table name) as [[args [p sh]]|] eqn:L;[|exact env].
destruct (down_quote (normal_lookup m) p) as [n|] eqn:Q;[|exact env].
intros f ps body ret price D C;unfold normal_lookup in C;rewrite FLOOKUP_UPDATE in C;destruct (decide _) as [->|diff].
- rewrite L in D;injection D as _ <- _;injection C as <-;exact (down_quote_sound _ env _ _ Q).
- exact (env _ _ _ _ _ D C).
Qed.
Import Qzed.
Local Opaque affine_prices add_down.
Definition crypto_prices := List.fold_left add_down crypto_down_names (affine_prices 2).
Lemma crypto_prices_sound {F} : @normal_env F (normal_lookup crypto_prices).
Proof.
exact (fold_property add_down (fun m=>@normal_env F (normal_lookup m)) (@add_down_sound F) crypto_down_names (affine_prices 2) (affine_prices_sound 2)).
Qed.
End Qz123.

Module Qz124.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Qzeb Qzec Qz6f Qz16 Qzd Qzf Qz1e Qzf6 Qzf7.
Open Scope N_scope.

Import Qzaf Qz119 Qzfc.
Lemma handled_call_work {F} dst tag key h f args price handler (s:state 64 F) :
mapped s ->
(forall params p ret ls, FLOOKUP guest_table f=Some(params,(p,ret)) ->
work_at (set_locals ls (dec_clock s)) p price) ->
@fine_budget F statement_steps h handler ->
work_at s (panLang.Call (Some(dst,Some(tag,(key,h)))) f args)
(statement_steps (panLang.Call (Some(dst,Some(tag,(key,h)))) f args)+(price+handler)).
Proof.
intros M paid catch r t k E good W;rewrite source_work_unfold in W;cbn [work_layer] in W;unfold call_work in W.
rewrite evaluate_eqn in E;cbn [evaluate_body] in E.
destruct (OPT_MMAP _ _) as [vs|];[|injection W as <-;lia].
unfold lookup_code in W,E;rewrite (proj1 M) in W,E.
destruct (FLOOKUP guest_table f) as [[ps [body ret]]|] eqn:L;[|injection W as <-;lia].
destruct (andb _ _);[|injection W as <-;lia];destruct (clock s=?0);[injection W as <-;lia|].
rewrite ?fix_clock_evaluate in E.
lazymatch type of W with context [evaluate (?callee_body,?entry)] =>
destruct (evaluate(callee_body,entry)) as [res u] eqn:R;
assert (ok:res<>Some TimeOut) by (intros ->;injection E as <- _;contradiction);
destruct (source_work_total statement_steps callee_body entry) as [j J];rewrite J in W;
pose proof (paid ps body ret _ eq_refl res u j R ok J) as body_bound;
pose proof (mapped_preserved _ _ _ _ R (M:mapped entry)) as mid end.
destruct res as [res|];[destruct res|];cbn beta iota in W;try solve [injection W as <-;lia].
destruct (bool_decide (m=tag));[destruct (FLOOKUP (eshapes s) m) as [sh|];[destruct (bool_decide (shape_of v=sh) && is_valid_value s Local key v)|]|];try solve [injection W as <-;lia].
match type of W with context [source_work _ h ?entry] =>
destruct (source_work_total statement_steps h entry) as [z H];rewrite H in W;
pose proof (catch entry _ _ _ mid E good H) end. injection W as <-;lia.
Qed.

Import Ast.
Import Qz105 Qz104 Qz116.
Definition release_handler (err:mlstring) : prog 64 :=
Seq (panLang.Call (Some(None,None)) (strlit "scratch_release") [Var Local (strlit "mark")])
(Raise err (Var Local (strlit "e"))).
Definition release_table := add_normal FEMPTY (strlit "scratch_release").
Lemma release_table_sound {F} : @normal_env F (normal_lookup release_table).
Proof. apply add_normal_sound;exact normal_seed_sound. Qed.
Definition mpt_handler_work := 10.
Lemma handler_quote : normal_quote (normal_lookup release_table) (release_handler (strlit "MptErr"))=Some mpt_handler_work.
Proof. vm_compute;reflexivity. Qed.
Local Opaque normal_quote mpt_handler_work decoder_work.
Definition mpt_work := 2+(2+(1+(4+(decoder_work+mpt_handler_work))+2)).
Lemma ordered_mpt_work {F} (s:state 64 F) hp fp sp :
mapped s -> arena_pointers s hp fp sp -> ordered_arenas hp fp sp ->
work_at s (function_body guestFn__decode_witness_node_mpt) mpt_work.
Proof.
intros M P O r t k E ok W;unfold mpt_work.
refine (fine_decl_at _ _ _ _ _ _ _ _ _ _ E ok W);intros e V u o h U G H.
refine (fine_decl_at _ _ _ _ _ _ _ _ _ _ U G H);intros nd V' z res j Z G' J.
refine (fine_then_return _ _ _ _ _ _ _ _ Z G' J).
intros res' z' j';apply handled_call_work.
- exact M.
- intros ps p sh ls L.
assert (D:FLOOKUP guest_table (strlit "_decode_witness_node_body")=Some ([(strlit "db",One);(strlit "p",One);(strlit "n",One)],(function_body guestFn__decode_witness_node_body,One))) by (vm_compute;reflexivity).
rewrite D in L;injection L as _ <- _. match goal with |- work_at ?entry _ _ => exact (ordered_decoder_work entry hp fp sp M P O) end.
- exact (normal_quote_sound (normal_lookup release_table) release_table_sound (release_handler (strlit "MptErr")) mpt_handler_work handler_quote).
Qed.
End Qz124.

Module Qz125.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Qzeb Qzec Qz6f Qz16 Qzd Qzf Qz1e Qzf6 Qzf7.
Open Scope N_scope.

Import Qzaf Qz119 Qzfc.
Import Qz124.
Lemma sequence_work_at {F} p q a b (s:state 64 F) :
mapped s -> work_at s p a -> @fine_budget F statement_steps q b ->
work_at s (Seq p q) (1+(a+b)).
Proof.
intros M left right r t k E good W.
rewrite source_work_unfold in W;cbn [work_layer] in W.
rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite fix_clock_evaluate in E.
destruct (evaluate(p,s)) as [[z|] u] eqn:L;rewrite <-?source_work_unfold in W;
destruct (source_work_total statement_steps p s) as [j J];rewrite J in W.
- injection E as <- <-;pose proof (left _ _ _ L good J);injection W as <-;change (1+j<=1+(a+b));lia.
- destruct (source_work_total statement_steps q u) as [h H];rewrite H in W.
pose proof (left _ _ _ L ltac:(discriminate) J).
pose proof (right u _ _ _ (mapped_preserved _ _ _ _ L M) E good H).
injection W as <-;change (1+(j+h)<=1+(a+b));lia.
Qed.

Lemma declaration_call_work_at {F} key sh f args tail a b (s:state 64 F) (post:state 64 F -> Prop) :
mapped s ->
(forall params body ret ls, FLOOKUP guest_table f=Some(params,(body,ret)) ->
let entry:=set_locals ls (dec_clock s) in work_at entry body a /\
forall v u,evaluate(body,entry)=(Some(panSem.Return v),u) -> post u) ->
(forall (u:state 64 F) ls, mapped u -> post u -> work_at (set_locals ls u) tail b) ->
work_at s (DecCall key sh f args tail) (statement_steps (DecCall key sh f args tail)+(a+b)).
Proof.
intros M call cont r t k E good W.
rewrite source_work_unfold in W;cbn [work_layer] in W;unfold call_work in W.
rewrite evaluate_eqn in E;cbn [evaluate_body] in E.
destruct (OPT_MMAP _ _) as [vs|];[|injection W as <-;lia].
unfold lookup_code in W,E;rewrite (proj1 M) in W,E.
destruct (FLOOKUP guest_table f) as [[ps [body ret]]|] eqn:L;[|injection W as <-;lia].
destruct (andb _ _);[|injection W as <-;lia];destruct (clock s=?0);[injection W as <-;lia|].
rewrite ?fix_clock_evaluate in E.
lazymatch type of W with context [evaluate (?callee_body,?entry)] =>
destruct (evaluate(callee_body,entry)) as [res u] eqn:R;
assert (ok:res<>Some TimeOut) by (intros ->;injection E as <- _;contradiction);
destruct (source_work_total statement_steps callee_body entry) as [j J];rewrite J in W;
lazymatch entry with set_locals ?ls _ => destruct (call ps body ret ls eq_refl) as [paid returns] end;
pose proof (paid res u j R ok J) as body_bound;
pose proof (mapped_preserved _ _ _ _ R (M:mapped entry)) as mid end.
destruct res as [res|];[destruct res|];cbn beta iota in W;try solve [injection W as <-;lia].
destruct (andb _ _);[|injection W as <-;lia].
match type of W with context [source_work _ tail ?entry] =>
destruct (source_work_total statement_steps tail entry) as [z H];rewrite H in W;
destruct (evaluate(tail,entry)) as [o final] eqn:T;injection E as <- _;
pose proof (cont u _ mid (returns _ _ R) o final z T good H) end.
injection W as <-;lia.
Qed.

Import Ast.
Import Qz116 Qz104.
Definition release_return : prog 64 :=
Seq (panLang.Call (Some(None,None)) (strlit "scratch_release") [Var Local (strlit "mark")])
(panLang.Return (Var Local (strlit "nd"))).
Definition node_work := 1+(2+(2+(2+(1+((5+(mpt_work+10))+10))))).
Local Opaque decoder_work mpt_work.
Lemma ordered_node_work {F} (s:state 64 F) : mapped s -> guest_arenas s ->
work_at s (function_body guestFn__decode_witness_node) node_work.
Proof.
intros M A. unfold node_work.
cbn [function_body guestFn__decode_witness_node body].
match goal with |- work_at _ (DecCall ?key ?sh ?f ?args ?q) _ => refine (declaration_call_work_at key sh f args q 2 (2+(2+(1+((5+(mpt_work+10))+10)))) s (@guest_arenas F) _ _ _) end;[exact M| |].
- intros ps p ret ls L.
assert (D:FLOOKUP guest_table (strlit "scratch_mark")=Some([], (function_body guestFn_scratch_mark,One))) by (vm_compute;reflexivity).
rewrite D in L;injection L as _ <- _;cbn zeta;split.
+ intros r t k;exact (normal_quote_sound (normal_lookup release_table) release_table_sound (function_body guestFn_scratch_mark) 2 eq_refl (set_locals ls (dec_clock s)) r t k M).
+ intros v u E;rewrite evaluate_eqn in E;cbn [function_body guestFn_scratch_mark body evaluate_body] in E.
destruct (eval _ _);[destruct (_<=?_)|];injection E as _ <-;exact A.
- intros u ls Mu (hp & fp & sp & P & O) r t k E ok W.
refine (fine_decl_at _ _ _ _ _ _ _ _ _ _ E ok W);intros e V z o h U G H.
refine (fine_decl_at _ _ _ _ _ _ _ _ _ _ U G H);intros nd V' z' o' j Z G' J.
lazymatch type of Z with evaluate (Seq ?p ?q,?entry)=_ => eapply (sequence_work_at p q (5+(mpt_work+10)) 10 entry) end;[exact Mu| | |exact Z|exact G'|exact J].
+ apply handled_call_work;[exact Mu| |].
* intros ps p sh ls' L.
assert (D:FLOOKUP guest_table (strlit "_decode_witness_node_mpt")=Some ([(strlit "db",One);(strlit "p",One);(strlit "n",One);(strlit "mark",One)],(function_body guestFn__decode_witness_node_mpt,One))) by (vm_compute;reflexivity).
rewrite D in L;injection L as _ <- _. match goal with |- work_at ?entry _ _ => exact (ordered_mpt_work entry hp fp sp Mu P O) end.
* apply (normal_quote_sound (normal_lookup release_table) release_table_sound (release_handler (strlit "RlpErr")) 10);vm_compute;reflexivity.
+ apply (normal_quote_sound (normal_lookup release_table) release_table_sound release_return 10);vm_compute;reflexivity.
Qed.
End Qz125.

Module Qz126.
Import Base.
Import words.
Import lemmas.
Import asm.
Import panLang.
Import panSem.
Import Qz16 Qzb Qzc Qz76 Qz10 Qz8c Qzf8 Qzf6 Qz1e Qzfc Qzeb Qz6f Qzf7.
Open Scope N_scope.
Import mlstring.
Import finite_map.
Import string.
Import Qz17 Qz117 Qz116 Qzf Qzd.
Import Ast.
Open Scope N_scope.
Import Qz123 Qz104 Qz125 Qz8e.
Lemma literal_down_work {F} key sh w rest tail b c :
framed key rest=true ->
let body:=Seq (subtract_one key) rest in let loop:=While (positive_guard key) body in
@fine_budget F statement_steps body b -> @fine_budget F statement_steps tail c ->
@fine_budget F statement_steps (Dec key sh (panLang.Const w) (Seq loop tail)) (2+(1+((4+(4+b)*w2n w)+c))).
Proof.
intros frame body loop paid after s r t k M E good W.
refine (fine_decl_at key sh (panLang.Const w) (Seq loop tail) s t r k (1+((4+(4+b)*w2n w)+c)) _ E good W);intros v [= <-] u o h.
set (entry:=set_var key (ValWord w) s).
apply (sequence_work_at loop tail (4+(4+b)*w2n w) c entry M);[|exact after].
intros result final j R nt J.
pose proof (countdown_fine key rest b frame paid entry result final j M R nt J) as Cost.
assert (local:has_word entry key w) by (unfold entry,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct (decide _);congruence).
rewrite (ordered_index_word _ _ _ _ local) in Cost;exact Cost.
Qed.
Definition fp_power_body := match function_body guestFn_fp_pow with
| Dec _ _ _ (Dec _ _ _ (Dec _ _ _ (Seq (While _ b) _)))=>b|_=>panLang.Skip end.
Lemma fp_iteration_cost : normal_quote (normal_lookup (affine_prices 2)) fp_power_body=Some 4189.
Proof. vm_compute;reflexivity. Qed.
Local Opaque normal_quote affine_prices.
Theorem fp_power_256 {F} : @fine_budget F statement_steps (function_body guestFn_fp_pow) 1073425.
Proof.
intros s r t k M E good W.
change 1073425 with (6+(2+(2+(1+((4+(4+4189)*256)+2))))).
refine (fine_decl_at _ _ _ _ _ _ _ _ _ _ E good W);intros acc Init u o h U ok H.
refine (fine_decl_at _ _ _ _ _ _ _ _ _ _ U ok H);intros start Start z res j Run good' J.
match type of Run with evaluate(Dec ?key ?sh (panLang.Const ?w) (Seq (While _ (Seq _ ?rest)) ?tail),?entry)=_ =>
refine (literal_down_work key sh w rest tail 4189 2 _ _ _ entry res z j M Run good' J) end.
- vm_compute;reflexivity.
- exact (normal_quote_sound (normal_lookup (affine_prices 2)) (affine_prices_sound 2) fp_power_body 4189 fp_iteration_cost).
- apply (normal_quote_sound (normal_lookup (affine_prices 2)) (affine_prices_sound 2));vm_compute;reflexivity.
Qed.
End Qz126.

Module Qz127.
Import Base.
Import words.
Import lemmas.
Import asm.
Import panLang.
Import panSem.
Import Qz16 Qzb Qzc Qz76 Qz10 Qz8c Qzf8 Qzf6 Qz1e Qzfc Qzeb Qz6f Qzf7.
Open Scope N_scope.
Import mlstring.
Import finite_map.
Import string.
Import Qz17 Qz117 Qz116 Qzf Qzd.
Import Ast.
Open Scope N_scope.
Import Qz123 Qz104 Qz125 Qz8e.
Import Qz126 Qz10a Qzed.
Local Opaque guest_table.
Lemma put_body_bound {F} table f args p sh n :
@normal_env F (normal_lookup table) -> FLOOKUP guest_table f=Some(args,(p,sh)) -> @fine_budget F statement_steps p n ->
@normal_env F (normal_lookup (table |+ (f,n))).
Proof.
intros env found paid g params body ret k D C;unfold normal_lookup in C;rewrite FLOOKUP_UPDATE in C.
destruct (decide _) as [->|diff];[rewrite found in D;injection D as _ <- _;injection C as <-;exact paid|exact (env _ _ _ _ _ D C)].
Qed.
Definition crypto_seed := crypto_prices |+ (strlit "div64by32",1135) |+ (strlit "fp_pow",1073425).
Lemma crypto_seed_sound {F} : @normal_env F (normal_lookup crypto_seed).
Proof.
unfold crypto_seed;apply (put_body_bound _ _ [(strlit "a",Comb [One;One;One;One]);(strlit "e",Comb [One;One;One;One])] (function_body guestFn_fp_pow) (Comb [One;One;One;One]) _).
- apply (put_body_bound _ _ [(strlit "hi",One);(strlit "lo",One);(strlit "d",One)] (function_body guestFn_div64by32) (Comb [One;One]) _);[exact crypto_prices_sound|vm_compute;reflexivity|].
apply (div_digit_seed_sound (strlit "div64by32") [(strlit "hi",One);(strlit "lo",One);(strlit "d",One)] _ (Comb [One;One]) 1135);vm_compute;reflexivity.
- vm_compute;reflexivity.
- exact fp_power_256.
Qed.
Definition crypto_callers := List.map strlit ["fp_sqrt";"secp256k1_decompress_r";"fp12_exp_x";"g1_subgroup_check";"g2_subgroup_check"].
Definition crypto_caller_prices := List.fold_left add_with_ticks crypto_callers crypto_seed.
Lemma crypto_callers_sound {F} : @normal_env F (normal_lookup crypto_caller_prices).
Proof.
exact (fold_property add_with_ticks (fun t=>@normal_env F (normal_lookup t)) (@add_with_ticks_sound F) crypto_callers crypto_seed crypto_seed_sound).
Qed.
End Qz127.

Module Qz128.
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
Import Qzd Qzf Qzb Qz14 Qz20 Qz1e Qz7b Qz7c Qz22 Qz11 Qz13 Qze Qz1f.
Import asm.
Import panLang.
Open Scope N_scope.

Import Qzee Qz77 Qz25 Qz71 Qz73 Qz8d Qz84 Qzed.

Import Qz122 Qzf6 Qz127 Qz117 Qz116 Qz6f Qzeb Qzfc.
Import Qz99 Qzb0 Qza8 Qzc4 Qz9c.
Local Opaque evaluate guest_table.
Lemma returned_expression {F} (s t:state 64 F) e v :
evaluate(panLang.Return e,s)=(Some(panSem.Return v),t) -> eval s e=Some v.
Proof.
rewrite evaluate_eqn;cbn [evaluate_body];destruct (eval s e);[destruct (_<=?_)|];intro E;try discriminate E;injection E as -> _;reflexivity.
Qed.
Lemma guard_return {F} (s t:state 64 F) g e p w v :
eval s g=Some(ValWord w) -> evaluate(Seq (If g (panLang.Return e) panLang.Skip) p,s)=(Some(panSem.Return v),t) ->
if bool_decide (w=n2w 0) then evaluate(p,s)=(Some(panSem.Return v),t) else eval s e=Some v.
Proof.
intros G E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite fix_clock_evaluate in E.
rewrite (evaluate_eqn (If _ _ _)) in E;cbn [evaluate_body] in E;rewrite G in E;cbn [ValWord] in E.
destruct (bool_decide _);[rewrite (evaluate_eqn panLang.Skip) in E;exact E|].
rewrite (evaluate_eqn (panLang.Return _)) in E;cbn [evaluate_body] in E;destruct (eval s e);[destruct (_<=?_)|];try discriminate E;injection E as -> _;reflexivity.
Qed.
Lemma sat_lower {F} (s t:state 64 F) x out : has_word s (strlit "a") x ->
evaluate(function_body guestFn_add_sat,s)=(Some(panSem.Return out),t) ->
exists z,out=ValWord z /\ w2n x<=w2n z.
Proof.
intros X E;destruct (returned_decl _ _ _ _ _ _ _ E) as (sum & u & Val & Run & _).
destruct (addition_inputs _ _ _ _ Val) as (a & b & V & _ & ->).
change (FLOOKUP (locals s) (strlit "a")=Some(ValWord a)) in V;rewrite X in V;injection V as <-.
set (st:=set_var (strlit "s") (ValWord(x+b)%w) s) in *.
assert (A:has_word st (strlit "a") x) by (unfold st,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact X).
assert (S:has_word st (strlit "s") (x+b)%w) by (unfold st,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert (G:eval st (Cmp Lower (Var Local (strlit "s")) (Var Local (strlit "a")))=
Some(ValWord(if w2n (x+b)%w <? w2n x then n2w 1 else n2w 0))) by
(cbn [eval];rewrite S,A;cbn [ValWord word_cmp];rewrite word_lo_w2n;reflexivity).
pose proof (guard_return _ _ _ _ _ _ _ G Run) as branch;destruct (N.ltb_spec (w2n(x+b)%w) (w2n x)).
- change (Some(ValWord(n2w 18446744073709551615))=Some out) in branch;injection branch as <-.
eexists;split;[reflexivity|pose proof (w2n_lt x) as Bound;change (w2n x<18446744073709551616) in Bound;change (w2n x<=18446744073709551615);lia].
- change (evaluate(panLang.Return (Var Local (strlit "s")),st)=(Some(panSem.Return out),u)) in branch.
apply returned_expression in branch;change (FLOOKUP (locals st) (strlit "s")=Some out) in branch;rewrite S in branch;injection branch as <-;eauto.
Qed.

Lemma ceil32_lower {F} (s t:state 64 F) x out : code s=guest_table -> has_word s (strlit "v") x ->
evaluate(function_body guestFn_ceil32,s)=(Some(panSem.Return out),t) ->
exists z,out=ValWord z /\ w2n x<=w2n z.
Proof.
intros C X E;destruct (returned_decl _ _ _ _ _ _ _ E) as (rem & u & Val & Run & _).
cbn [eval extra.OPT_MMAP] in Val;rewrite X in Val;injection Val as <-.
match type of Run with evaluate(_,?entry)=_=>set (st:=entry) in * end.
assert (A:has_word st (strlit "v") x) by (unfold st,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact X).
assert (R:exists w,has_word st (strlit "r") w) by (unfold st,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;eexists;reflexivity).
destruct R as [w R]. assert (G:eval st (Cmp Equal (Var Local (strlit "r")) (panLang.Const(n2w 0)))=Some(ValWord(if bool_decide(w=n2w 0) then n2w 1 else n2w 0)))
by (cbn [eval];rewrite R;reflexivity).
pose proof (guard_return _ _ _ _ _ _ _ G Run) as tail;destruct (bool_decide (w=n2w 0)).
- change (FLOOKUP (locals st) (strlit "v")=Some out) in tail;rewrite A in tail;injection tail as <-;exists x;split;reflexivity.
- cbn [bool_decide] in tail.
destruct (returned_bind_state _ _ _ _ _ _ _ _ tail) as (args & pc & ls & rt & val & mid & z & Args & L & Call & Return & _).
cbn [extra.OPT_MMAP eval] in Args;rewrite A,R in Args;injection Args as <-.
assert (D:FLOOKUP guest_table (strlit "add_sat")=Some ([(strlit "a",One);(strlit "b",One)],(function_body guestFn_add_sat,One))) by (vm_compute;reflexivity).
unfold lookup_code in L;change (code st) with (code s) in L;rewrite C,D in L;destruct (_ && _)%bool;[injection L as <- <- <-|discriminate L].
match type of Call with evaluate(_,?entry)=_=>destruct (sat_lower entry mid x val ltac:(unfold has_word;vm_compute;reflexivity) Call) as (next & -> & bound) end.
apply returned_expression in Return;cbn [eval set_var set_locals locals] in Return;rewrite FLOOKUP_UPDATE in Return;injection Return as <-;eauto.
Qed.
Lemma words_length {F} (s t:state 64 F) x out : code s=guest_table -> has_word s (strlit "n") x ->
evaluate(function_body guestFn_words_of,s)=(Some(panSem.Return out),t) ->
exists w,out=ValWord w /\ w2n x<=32*w2n w+31 /\ w2n w<=576460752303423487.
Proof.
intros C X E;destruct (returned_bind_state _ _ _ _ _ _ _ _ E) as (args & pc & ls & rt & val & mid & z & Args & L & Call & Return & _).
cbn [extra.OPT_MMAP eval] in Args;rewrite X in Args;injection Args as <-.
assert (D:FLOOKUP guest_table (strlit "ceil32")=Some ([(strlit "v",One)],(function_body guestFn_ceil32,One))) by (vm_compute;reflexivity).
unfold lookup_code in L;rewrite C,D in L;destruct (_ && _)%bool;[injection L as <- <- <-|discriminate L].
match type of Call with evaluate(_,?entry)=_=>destruct (ceil32_lower entry mid x val C ltac:(unfold has_word;vm_compute;reflexivity) Call) as (ceil & -> & bound) end.
apply returned_expression in Return;cbn [eval set_var set_locals locals] in Return;rewrite FLOOKUP_UPDATE in Return.
change (Some(ValWord(word_lsr ceil 5))=Some out) in Return;injection Return as <-.
exists (word_lsr ceil 5);split;[reflexivity|];rewrite w2n_lsr;change (2^5) with 32.
pose proof (N.div_mod (w2n ceil) 32 ltac:(discriminate));pose proof (N.mod_lt (w2n ceil) 32 ltac:(discriminate)).
pose proof (w2n_lt ceil) as top;change (w2n ceil<18446744073709551616) in top;lia.
Qed.
End Qz128.

Module Qz129.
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
Import Qzd Qzf Qzb Qz14 Qz20 Qz1e Qz7b Qz7c Qz22 Qz11 Qz13 Qze Qz1f.
Import asm.
Import panLang.
Open Scope N_scope.

Import Qzee Qz77 Qz25 Qz71 Qz73 Qz8d Qz84 Qzed.

Import Qz122 Qzf6 Qz127 Qz117 Qz116 Qz6f Qzeb Qzfc.
Import Qz99 Qzb0 Qza8 Qzc4 Qz9c.
Import Qz9d Qzb4.
Local Opaque evaluate.
Lemma sum_of_loads {F} (s:state 64 F) x y a b :
eval s x=Some(ValWord a) -> eval s y=Some(ValWord b) ->
eval s (Op Add [x;y])=Some(ValWord(a+b)%w).
Proof.
intros X Y;cbn [eval extra.OPT_MMAP];rewrite X,Y.
change (Some(ValWord(a+(b+n2w 0))%w)=Some(ValWord(a+b)%w));rewrite (proj1 WORD_ADD_0);reflexivity.
Qed.
Ltac frame_offsets := let H:=fresh "same_offset" in intro H;lazymatch type of H with (?p+n2w ?x)%w=(?p+n2w ?y)%w=>let B:=fresh "bad" in pose proof (proj1 (offset_equal p x y ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity)) H) as B;discriminate B end.
Theorem frame_halt_balance {F} (s t:state 64 F) ev spent left err ret :
FLOOKUP (globals s) (strlit "ev")=Some(ValWord ev) -> has_word s (strlit "err") err ->
eval s (gas_load (strlit "ev") 184)=Some(ValWord spent) ->
eval s (gas_load (strlit "ev") 64)=Some(ValWord left) ->
evaluate(function_body guestFn_frame_halt,s)=(Some(panSem.Return ret),t) ->
memory t (ev+n2w 64)%w=panSem.Word(n2w 0) /\
memory t (ev+n2w 184)%w=panSem.Word(spent+left)%w /\
memory t (ev+n2w 160)%w=panSem.Word err.
Proof.
intros Ev Err Spent Left Run.
destruct (return_after_store _ _ _ _ _ _ Run) as (u & Burn & Tail).
destruct (return_after_store _ _ _ _ _ _ Tail) as (v & Clear & Tail').
destruct (return_after_store _ _ _ _ _ _ Tail') as (z & Flag & End).
rewrite evaluate_eqn in End;cbn [evaluate_body eval] in End;destruct (_<=?_);[injection End as <- <-|discriminate End].
pose proof (gas_address_eval s _ ev 184 Ev) as A.
destruct (stored_word _ _ _ _ _ _ A (sum_of_loads s _ _ _ _ Spent Left) Burn) as (_ & Charged & _).
destruct (store_keeps_bindings _ _ _ _ Burn) as (Lu & Gu).
assert (Eu:FLOOKUP (globals u) (strlit "ev")=Some(ValWord ev)) by (rewrite Gu;exact Ev).
destruct (stored_word _ _ _ _ _ _ (gas_address_eval u _ ev 64 Eu) (eq_refl:eval u (panLang.Const(n2w 0))=_) Clear) as (_ & Zero & Other).
destruct (store_keeps_bindings _ _ _ _ Clear) as (Lv & Gv).
assert (Evv:FLOOKUP (globals v) (strlit "ev")=Some(ValWord ev)) by (rewrite Gv;exact Eu).
assert (Er:eval v (Var Local (strlit "err"))=Some(ValWord err)) by (cbn [eval];rewrite Lv,Lu;exact Err).
destruct (stored_word _ _ _ _ _ _ (gas_address_eval v _ ev 160 Evv) Er Flag) as (_ & Error & Rest).
change (memory z (ev+n2w 64)%w=panSem.Word(n2w 0) /\ memory z (ev+n2w 184)%w=panSem.Word(spent+left)%w /\ memory z (ev+n2w 160)%w=panSem.Word err).
split;[rewrite Rest;[exact Zero|frame_offsets]|split;[rewrite Rest,Other;[exact Charged|frame_offsets|frame_offsets]|exact Error]].
Qed.
End Qz129.

Module Qz12a.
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
Import Qzd Qzf Qzb Qz14 Qz20 Qz1e Qz7b Qz7c Qz22 Qz11 Qz13 Qze Qz1f.
Import asm.
Import panLang.
Open Scope N_scope.

Import Qzee Qz77 Qz25 Qz71 Qz73 Qz8d Qz84 Qzed.

Import Qz122 Qzf6 Qz127 Qz117 Qz116 Qz6f Qzeb Qzfc.
Import Qz99 Qzb0 Qza8 Qzc4 Qz9c.
Import Qz9d Qzb4.
Import Qz129.
Local Opaque evaluate.
Definition child_gas_load offset : exp 64 := panLang.Load One (Op Add [Var Local (strlit "child");panLang.Const(n2w offset)]).
Lemma sum_store_frame {F} (s t:state 64 F) e a b addr :
eval s e=Some(ValWord addr) -> evaluate(Store e (Op Add [a;b]),s)=(None,t) ->
forall x,x<>addr -> memory t x=memory s x.
Proof.
intros A E;destruct (stored_value _ _ _ _ E) as (v & V).
destruct (addition_inputs _ _ _ _ V) as (l & r & _ & _ & ->).
exact (proj2 (proj2 (stored_word _ _ _ _ _ _ A V E))).
Qed.
End Qz12a.

Module Qz12b.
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
Import Qzd Qzf Qzb Qz14 Qz20 Qz1e Qz7b Qz7c Qz22 Qz11 Qz13 Qze Qz1f.
Import asm.
Import panLang.
Open Scope N_scope.

Import Qzee Qz77 Qz25 Qz71 Qz73 Qz8d Qz84 Qzed.

Import Qz122 Qzf6 Qz127 Qz117 Qz116 Qz6f Qzeb Qzfc.
Import Qz99 Qzb0 Qza8 Qzc4 Qz9c.
Import Qz9d Qzb4.
Import Qz129.
Local Opaque evaluate.
Import Qz12a.


Definition repay_key := strlit "rep".
Definition frame_slot := gas_load (strlit "ev").
Definition repay_value : exp 64 := Var Local repay_key.
Definition adjust_slot offset op : prog 64 :=
Store (gas_addr (strlit "ev") offset) (Op op [frame_slot offset;repay_value]).
Definition repay_stores (tail:prog 64) :=
Seq (adjust_slot 64 Add) (Seq (adjust_slot 72 Sub) (Seq (adjust_slot 192 Sub) tail)).
Definition repay_region tail : prog 64 :=
Dec repay_key One (frame_slot 72)
(Seq (If (Cmp Lower (frame_slot 192) repay_value)
(Assign Local repay_key (frame_slot 192)) panLang.Skip) (repay_stores tail)).
Definition after_repayment :=
match function_body guestFn_incorporate_child_on_success with
| Seq _ (Seq _ (Dec _ _ _ (Seq _ (Seq _ (Seq _ (Seq _ tail))))))=>tail
| _=>panLang.Skip end.



Lemma other_slot_load {F} (s t:state 64 F) ev a e target offset w :
FLOOKUP (globals s) (strlit "ev")=Some(ValWord ev) ->
eval s a=Some(ValWord target) -> eval s (frame_slot offset)=Some(ValWord w) ->
evaluate(Store a e,s)=(None,t) -> (ev+n2w offset)%w<>target ->
(exists v,eval s e=Some(ValWord v)) ->
eval t (frame_slot offset)=Some(ValWord w).
Proof.
intros Ev A ReadSlot Store Dist (v & V).
pose proof (proj2 (proj2 (stored_word _ _ _ _ _ _ A V Store)) _ Dist) as Same.
destruct (store_keeps_bindings _ _ _ _ Store) as (_ & Gl).
assert (Et:FLOOKUP (globals t) (strlit "ev")=Some(ValWord ev)) by (rewrite Gl;exact Ev).
unfold frame_slot,gas_load in *;cbn [eval] in ReadSlot |- *.
rewrite (gas_address_eval s _ _ _ Ev) in ReadSlot;rewrite (gas_address_eval t _ _ _ Et).
rewrite evaluate_eqn in Store;cbn [evaluate_body] in Store;rewrite A,V in Store.
cbn [ValWord] in Store;lazymatch type of Store with context [mem_stores ?a ?b ?c ?d]=>destruct (mem_stores a b c d) as [m|] end;try discriminate Store;cbn [ValWord] in Store;injection Store as <-.
cbn [set_memory structs memaddrs memory] in Same |- *.
unfold mem_load in ReadSlot |- *;cbn [ValWord mem_load_f set_memory structs memaddrs memory] in ReadSlot |- *;rewrite Same;exact ReadSlot.
Qed.
End Qz12b.

Module Qz12c.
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
Import Qzd Qzf Qzb Qz14 Qz20 Qz1e Qz7b Qz7c Qz22 Qz11 Qz13 Qze Qz1f.
Import asm.
Import panLang.
Open Scope N_scope.

Import Qzee Qz77 Qz25 Qz71 Qz73 Qz8d Qz84 Qzed.

Import Qz122 Qzf6 Qz127 Qz117 Qz116 Qz6f Qzeb Qzfc.
Import Qz99 Qzb0 Qza8 Qzc4 Qz9c.
Import Qz9d Qzb4.
Import Qz129.
Local Opaque evaluate.
Import Qz12a.


Import Qz12b.

Definition gas_cell {F} (s:state 64 F) base offset := memory s (base+n2w offset)%w.
Definition merge_slot offset :=
Store (gas_addr (strlit "ev") offset) (Op Add [frame_slot offset;child_gas_load offset]).
Lemma read_cell_word {F} (s:state 64 F) addr p w :
eval s addr=Some(ValWord p) -> eval s (panLang.Load One addr)=Some(ValWord w) ->
memory s p=panSem.Word w.
Proof.
intros A E;cbn [eval] in E;rewrite A in E;cbn [ValWord mem_load mem_load_f] in E.
destruct (is_wf_shape _ _) in E;try discriminate E;destruct (classical_dec _) in E;try discriminate E.
injection E;auto.
Qed.
Lemma merge_slot_effect {F} (s t:state 64 F) ev child offset :
FLOOKUP (globals s) (strlit "ev")=Some(ValWord ev) -> has_word s (strlit "child") child ->
evaluate(merge_slot offset,s)=(None,t) ->
exists a b,gas_cell s ev offset=panSem.Word a /\ gas_cell s child offset=panSem.Word b /\
gas_cell t ev offset=panSem.Word(a+b)%w /\
(forall x,x<>(ev+n2w offset)%w -> memory t x=memory s x).
Proof.
intros Ev Child Run.
pose proof (gas_address_eval s _ ev offset Ev) as P.
pose proof (Qzb.increment_eval s _ _ (n2w offset) Child) as Q.
destruct (stored_value _ _ _ _ Run) as (v & V).
destruct (addition_inputs _ _ _ _ V) as (a & b & A & B & ->).
exists a,b;split;[exact (read_cell_word _ _ _ _ P A)|].
split;[exact (read_cell_word _ _ _ _ Q B)|].
exact (proj2 (stored_word _ _ _ _ _ _ P V Run)).
Qed.

Definition merge_offsets : list N := [64;72;184].
Definition separate_child (ev child:word 64) :=
forall i j,List.In i merge_offsets -> List.In j merge_offsets ->
(child+n2w i)%w<>(ev+n2w j)%w.

Theorem child_return_cells {F} (s t:state 64 F) ev child ret :
FLOOKUP (globals s) (strlit "ev")=Some(ValWord ev) -> has_word s (strlit "child") child ->
separate_child ev child ->
evaluate(function_body guestFn_incorporate_child_on_error,s)=(Some(panSem.Return ret),t) ->
globals t=globals s /\
(forall i,List.In i merge_offsets -> exists a b,
gas_cell s ev i=panSem.Word a /\ gas_cell s child i=panSem.Word b /\
gas_cell t ev i=panSem.Word(a+b)%w) /\
(forall x,(forall i,List.In i merge_offsets -> x<>(ev+n2w i)%w) -> memory t x=memory s x).
Proof.
intros Ev Child Sep Run.
destruct (return_after_store _ _ _ _ _ _ Run) as (u & R & Tail).
destruct (return_after_store _ _ _ _ _ _ Tail) as (v & B & Tail').
destruct (return_after_store _ _ _ _ _ _ Tail') as (z & A & End).
rewrite evaluate_eqn in End;cbn [evaluate_body eval] in End;destruct (_<=?_);[injection End as <- <-|discriminate End].
destruct (store_keeps_bindings _ _ _ _ R) as (Lu & Gu).
destruct (store_keeps_bindings _ _ _ _ B) as (Lv & Gv).
assert (Eu:FLOOKUP (globals u) (strlit "ev")=Some(ValWord ev)) by (rewrite Gu;exact Ev).
assert (Cu:has_word u (strlit "child") child) by (unfold has_word;rewrite Lu;exact Child).
assert (Ev':FLOOKUP (globals v) (strlit "ev")=Some(ValWord ev)) by (rewrite Gv;exact Eu).
assert (Cv:has_word v (strlit "child") child) by (unfold has_word;rewrite Lv;exact Cu).
destruct (merge_slot_effect _ _ _ _ 64 Ev Child R) as (r & r' & R0 & R1 & R2 & O0).
destruct (merge_slot_effect _ _ _ _ 72 Eu Cu B) as (b & b' & B0 & B1 & B2 & O1).
destruct (merge_slot_effect _ _ _ _ 184 Ev' Cv A) as (a & a' & A0 & A1 & A2 & O2).
change (memory (empty_locals z)) with (memory z).
destruct (store_keeps_bindings _ _ _ _ A) as (_ & Gz).
split;[change (globals z=globals s);congruence|].
unfold gas_cell in *;cbn [empty_locals memory set_locals].
split.
- intros i [<-|[<-|[<-|[]]]].
+ exists r,r';rewrite O2,O1 by frame_offsets;auto.
+ exists b,b';rewrite O0 in B0 by frame_offsets;rewrite O0 in B1 by (apply Sep;cbn;auto).
rewrite O2 by frame_offsets;auto.
+ exists a,a';rewrite O1,O0 in A0 by frame_offsets;rewrite O1,O0 in A1 by (apply Sep;cbn;auto);auto.
- intros x Outside;rewrite O2,O1,O0 by (apply Outside;cbn;auto);reflexivity.
Qed.

Definition child_merge_call : prog 64 :=
Call (Some(None,None)) (strlit "incorporate_child_on_error") [Var Local (strlit "child")].
Example success_merge_site : function_body guestFn_incorporate_child_on_success=
Seq child_merge_call (Seq (merge_slot 192) (repay_region after_repayment)).
Proof. reflexivity. Qed.
End Qz12c.

Module Qz12d.
Import Base.
Open Scope N_scope.

(** Both binary inverse routines halve even operands until both are odd,
    then subtract the smaller from the larger. The low bit pays for an
    odd subtraction even if the difference has the same bit length. *)
Definition inverse_operand_rank (x:N) := 2*N.log2 x + (if N.odd x then 1 else 0).
Definition inverse_rank u v := inverse_operand_rank u + inverse_operand_rank v.

Lemma positive_even_half x : 0<x -> N.even x=true ->
inverse_operand_rank (N.div2 x)<inverse_operand_rank x.
Proof.
intros P E;destruct x as [|[p|p|]];try discriminate;try lia.
change (inverse_operand_rank (N.pos p)<inverse_operand_rank (2*N.pos p)).
unfold inverse_operand_rank;rewrite N.log2_double by lia.
destruct (N.odd (N.pos p)),(N.odd (2*N.pos p));lia.
Qed.

Lemma odd_difference_rank x y : y<=x -> N.odd x=true -> N.odd y=true ->
inverse_operand_rank (x-y)<inverse_operand_rank x.
Proof.
intros Le X Y. unfold inverse_operand_rank.
rewrite N.odd_sub by exact Le. rewrite X,Y;cbn [xorb].
pose proof (N.log2_le_mono (x-y) x ltac:(lia));lia.
Qed.

Inductive inverse_step : (N*N)%type -> (N*N)%type -> Prop :=
| half_left u v : 0<u -> N.even u=true -> inverse_step (u,v) (N.div2 u,v)
| half_right u v : 0<v -> N.even v=true -> inverse_step (u,v) (u,N.div2 v)
| subtract_left u v : v<=u -> N.odd u=true -> N.odd v=true -> inverse_step (u,v) (u-v,v)
| subtract_right u v : u<v -> N.odd u=true -> N.odd v=true -> inverse_step (u,v) (u,v-u).




Lemma inverse_width_rank bits u v : 0<bits -> u<2^bits -> v<2^bits ->
inverse_rank u v <= 4*bits-2.
Proof.
intros P U V.
assert (B:forall x,x<2^bits -> N.log2 x<bits).
{ intros [|p] H;[exact P|apply N.log2_lt_pow2;lia]. }
pose proof (B u U) as A. assert (C:N.log2 v<bits) by (apply B;exact V).
unfold inverse_rank,inverse_operand_rank;destruct (N.odd u),(N.odd v);lia.
Qed.

Inductive inverse_trace : (N*N)%type -> N -> (N*N)%type -> Prop :=
| inverse_stop a : inverse_trace a 0 a
| inverse_more a b c n : inverse_step a b -> inverse_trace b n c -> inverse_trace a (N.succ n) c.
End Qz12d.

Module Qz12e.
Import Base.
Import words.
Import lemmas.
Open Scope N_scope.

Lemma join_shifted_bits low high bits : low<2^bits ->
N.lor low (high*2^bits)=low+high*2^bits.
Proof.
intro L;assert (D:N.land low (high*2^bits)=0).
{ apply N.bits_inj;intro i;rewrite N.land_spec,N.bits_0.
destruct (N.lt_ge_cases i bits) as [I|I].
- rewrite N.mul_pow2_bits_low by exact I;apply Bool.andb_false_r.
- rewrite <-(N.mod_small low (2^bits) L) at 1.
rewrite N.mod_pow2_bits_high by exact I;reflexivity. }
rewrite <-N.lxor_lor by exact D;symmetry;apply N.add_nocarry_lxor,D.
Qed.
Definition half_word (lo hi:word 64) := word_or (word_lsr lo 1) (word_lsl hi 63).
Lemma half_word_value lo hi : w2n (half_word lo hi)=w2n lo/2 + (w2n hi mod 2)*2^63.
Proof.
unfold half_word,word_or;rewrite w2n_n2w,w2n_lsr.
assert (H:w2n (word_lsl hi 63)=(w2n hi mod 2)*2^63).
{ change (w2n (n2w (w2n hi * 2^63):word 64)=(w2n hi mod 2)*2^63);rewrite w2n_n2w.
change ((w2n hi*2^63) mod (2*2^63)=(w2n hi mod 2)*2^63);apply N.mul_mod_distr_r;discriminate. }
rewrite H;change (N.lor (w2n lo/2) ((w2n hi mod 2)*2^63) mod (2^64)=w2n lo/2+(w2n hi mod 2)*2^63).
assert (S:w2n lo/2<2^63) by (apply N.div_lt_upper_bound;[discriminate|exact (w2n_lt lo)]).
rewrite join_shifted_bits by exact S;apply N.mod_small.
pose proof (N.mod_lt (w2n hi) 2 ltac:(discriminate)).
change (w2n lo/2<9223372036854775808) in S.
change (w2n lo/2 + w2n hi mod 2 * 9223372036854775808 < 18446744073709551616);lia.
Qed.

Fixpoint limbs_value (xs:list (word 64)) : N :=
match xs with []=>0 | x::rest=>w2n x+18446744073709551616*limbs_value rest end.
Fixpoint half_limbs (xs:list (word 64)) : list (word 64) :=
match xs with
| []=>[]
| x::rest=>(match rest with []=>word_lsr x 1 | y::_=>half_word x y end)::half_limbs rest
end.
Lemma half_limbs_value xs : limbs_value (half_limbs xs)=N.div2 (limbs_value xs).
Proof.
rewrite N.div2_div;induction xs as [|x xs IH];[reflexivity|].
destruct xs as [|y ys].
- change (w2n (word_lsr x 1)+0=(w2n x+0)/2);rewrite w2n_lsr,!N.add_0_r;reflexivity.
- change (w2n (half_word x y)+18446744073709551616*limbs_value(half_limbs (y::ys))=
(w2n x+18446744073709551616*limbs_value (y::ys))/2).
rewrite IH,half_word_value.
set (z:=limbs_value (y::ys)).
assert (R:z mod 2=w2n y mod 2).
{ unfold z;cbn [limbs_value];replace (18446744073709551616*limbs_value ys) with
((9223372036854775808*limbs_value ys)*2) by ring;apply N.mod_add;discriminate. }
rewrite <-R.
replace (18446744073709551616*z) with ((9223372036854775808*z)*2) by ring.
rewrite N.div_add by discriminate. pose proof (N.div_mod z 2 ltac:(discriminate)).
change (w2n x/2 + z mod 2*9223372036854775808 + 18446744073709551616*(z/2)=
w2n x/2+9223372036854775808*z);lia.
Qed.

Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzd.
Definition bls_shift_expression : exp 64 :=
match function_body guestFn_bls_fp_shr1 with panLang.Return e=>e|_=>panLang.Const(n2w 0) end.
Lemma or_zero_64 (w:word 64) : word_or w (n2w 0)=w.
Proof. unfold word_or;change (n2w (N.lor (w2n w) 0)=w);rewrite N.lor_0_r,n2w_w2n;reflexivity. Qed.
Lemma shifted_pair x y : word_or (word_lsr x 1) (word_or (word_lsl y 63) (n2w 0))=half_word x y.
Proof. rewrite or_zero_64;reflexivity. Qed.
Lemma guest_bls_shift {F} (s:state 64 F) a b c d e f :
FLOOKUP (locals s) (strlit "x")=Some(panSem.RStruct (List.map ValWord [a;b;c;d;e;f])) ->
eval s bls_shift_expression=Some(panSem.RStruct (List.map ValWord (half_limbs [a;b;c;d;e;f]))).
Proof.
intro X;cbn [bls_shift_expression function_body guestFn_bls_fp_shr1 body eval extra.OPT_MMAP];rewrite X.
change (Some(panSem.RStruct (List.map ValWord [word_or (word_lsr a 1) (word_or (word_lsl b 63) (n2w 0));word_or (word_lsr b 1) (word_or (word_lsl c 63) (n2w 0));word_or (word_lsr c 1) (word_or (word_lsl d 63) (n2w 0));word_or (word_lsr d 1) (word_or (word_lsl e 63) (n2w 0));word_or (word_lsr e 1) (word_or (word_lsl f 63) (n2w 0));word_lsr f 1]))=Some(panSem.RStruct (List.map ValWord (half_limbs [a;b;c;d;e;f])))).
rewrite !shifted_pair;reflexivity.
Qed.

Import Qz12d.
End Qz12e.

Module Qz12f.
Import Base.
Import words.
Import backend_common.
Import Qz12e Qz12d.
Open Scope N_scope.
Definition radix : N := 18446744073709551616.
Definition complement_limb (y:word 64) := word_xor y (word_sub (n2w 0) (n2w 1)).
Lemma complement_value y : w2n (complement_limb y)=radix-1-w2n y.
Proof.
unfold complement_limb,word_xor;rewrite w2n_n2w.
change ((N.lnot (w2n y) 64) mod radix=radix-1-w2n y).
assert (L:N.log2 (w2n y)<64).
{ destruct (N.eq_dec (w2n y) 0) as [->|P];[reflexivity|].
apply N.log2_lt_pow2;[lia|exact (w2n_lt y)]. }
rewrite N.lnot_sub_low by exact L.
change ((radix-1-w2n y) mod radix=radix-1-w2n y);apply N.mod_small;unfold radix;lia.
Qed.
Definition subtract_limb (a b c:word 64) :=word_add_carry a (complement_limb b) c.
Lemma subtract_limb_balance a b c r k : w2n c<=1 -> subtract_limb a b c=(r,k) ->
w2n k<=1 /\ w2n r+radix*w2n k+w2n b+1=w2n a+radix+w2n c.
Proof.
intros small;unfold subtract_limb,word_add_carry;rewrite complement_value.
assert (cin:(if decide(c=n2w 0) then 0 else 1)=w2n c).
{ destruct (decide(c=n2w 0)) as [->|D];[reflexivity|].
assert (w2n c<>0) by (intro Z;apply D;apply word_eq_w2n;exact Z);lia. }
rewrite cin. set (s:=w2n a+(radix-1-w2n b)+w2n c).
assert (A:w2n a<radix) by exact (w2n_lt a).
assert (B:w2n b<radix) by exact (w2n_lt b).
change (dimword 64) with radix.
destruct (radix<=?s) eqn:D;intros [= <- <-].
- apply N.leb_le in D;change (1<=1 /\ w2n (n2w s:word 64)+radix*1+w2n b+1=w2n a+radix+w2n c).
rewrite w2n_n2w;change (dimword 64) with radix.
replace (s mod radix) with (s-radix).
+ unfold s in *;split;lia.
+ apply N.mod_unique with (q:=1);unfold s,radix in *;lia.
- apply N.leb_gt in D;change (0<=1 /\ w2n (n2w s:word 64)+radix*0+w2n b+1=w2n a+radix+w2n c).
rewrite w2n_n2w,N.mod_small by exact D;unfold s in *;split;lia.
Qed.

Inductive subtraction_chain : list (word 64) -> list (word 64) -> word 64 ->
list (word 64) -> word 64 -> Prop :=
| chain_end c : subtraction_chain [] [] c [] c
| chain_limb a b c r k xs ys rs final :
subtract_limb a b c=(r,k) -> subtraction_chain xs ys k rs final ->
subtraction_chain (a::xs) (b::ys) c (r::rs) final.
Fixpoint limb_modulus (xs:list (word 64)) := match xs with []=>1 | _::rest=>radix*limb_modulus rest end.
Lemma limbs_below_modulus xs : limbs_value xs<limb_modulus xs.
Proof.
induction xs as [|x xs IH];[reflexivity|].
change (w2n x+radix*limbs_value xs<radix*limb_modulus xs).
pose proof (w2n_lt x) as X;change (w2n x<radix) in X;unfold radix in *;lia.
Qed.
Lemma chain_balance xs ys c rs f : subtraction_chain xs ys c rs f -> w2n c<=1 ->
w2n f<=1 /\ limb_modulus rs=limb_modulus xs /\
limbs_value rs+limb_modulus xs*w2n f+limbs_value ys+1=limbs_value xs+limb_modulus xs+w2n c.
Proof.
intro run;induction run;intro C.
- cbn [limbs_value limb_modulus];repeat split;lia.
- destruct (subtract_limb_balance _ _ _ _ _ C H) as [K L].
destruct (IHrun K) as [F [M T]];split;[exact F|];split;[cbn [limb_modulus];rewrite M;reflexivity|].
cbn [limbs_value limb_modulus];change 18446744073709551616 with radix.
pose proof (f_equal (N.mul radix) T) as S;rewrite !N.mul_add_distr_l in S.
rewrite N.mul_assoc in S;lia.
Qed.
Theorem ordered_subtraction xs ys rs f :
subtraction_chain xs ys (n2w 1) rs f -> limbs_value ys<=limbs_value xs ->
limbs_value rs=limbs_value xs-limbs_value ys /\ w2n f=1.
Proof.
intros Run Le;destruct (chain_balance _ _ _ _ _ Run ltac:(reflexivity)) as [F [M Eq]].
change (w2n (n2w 1:word 64)) with 1 in Eq.
pose proof (limbs_below_modulus rs);rewrite M in H.
destruct (N.eq_dec (w2n f) 0) as [Z|Z];[rewrite Z,N.mul_0_r in Eq;lia|].
assert (w2n f=1) as O by lia;rewrite O,N.mul_1_r in Eq;split;lia.
Qed.
End Qz12f.

Module Qz130.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import backend_common.
Import Ast.
Import Qzd Qz12e Qz12f.
Open Scope N_scope.

(** Arithmetic primitives in these routines have a fresh local destination
    and tail position under its declaration. Only the return value escapes
    the local scopes. *)
Fixpoint row_result {F} (p:prog 64) (s:state 64 F) : option (v 64) :=
match p with
| Dec x _ initial (Seq (Primitive y op es) rest) =>
match eval s initial with
| None=>None
| Some init=>
let entry:=set_var x init s in
match extra.OPT_MMAP (eval entry) es with
| None=>None
| Some args=>match pan_primop op args with
| None=>None | Some out=>row_result rest (set_var y out entry) end
end
end
| panLang.Return e=>eval s e
| _=>None
end.
(** Require exactly the statement shapes interpreted above. *)
Fixpoint row_program (p:prog 64) := match p with
| Dec _ _ _ (Seq (Primitive _ _ _) rest)=>row_program rest
| panLang.Return _=>true | _=>false end.
Lemma row_result_sound {F} p : row_program p=true ->
forall (s t:state 64 F) w,evaluate(p,s)=(Some(panSem.Return w),t) ->
row_result p s=Some w.
Proof.
revert p;fix IH 1;intro p;destruct p;try discriminate;intros Rows st t w E.
- destruct p;try discriminate Rows;destruct p1;try discriminate Rows.
rewrite evaluate_eqn in E;cbn [evaluate_body] in E.
destruct (eval st e) as [init|] eqn:I;[|discriminate E].
destruct (bool_decide _) eqn:Sh;[|discriminate E].
set (entry:=set_var m init st).
change (set_locals (locals st |+ (m,init)) st) with entry in E.
destruct (evaluate (Seq (Primitive m0 p l) p2,entry)) as [r u] eqn:R in E;injection E as Rw _;subst r.
rewrite evaluate_eqn in R;cbn [evaluate_body] in R;rewrite fix_clock_evaluate in R.
rewrite (evaluate_eqn (Primitive _ _ _)) in R;cbn [evaluate_body] in R.
destruct (extra.OPT_MMAP (eval entry) _) as [args|] eqn:A;[|discriminate R].
destruct (pan_primop _ args) as [out|] eqn:O;[|discriminate R].
destruct (is_valid_value _ _ _ _) eqn:Valid;[|discriminate R].
cbn [row_result];rewrite I;fold entry;rewrite A,O.
exact (IH p2 Rows _ _ _ R).
- rewrite evaluate_eqn in E;cbn [evaluate_body] in E.
destruct (eval st e) as [v0|] eqn:V;[|discriminate E].
destruct (_<=?_) in E;[injection E as <- _;exact V|discriminate E].
Qed.

Import asm.
Definition zero_pair : exp 64 :=panLang.RStruct [panLang.Const (n2w 0);panLang.Const(n2w 0)].
Definition word_pair (a b:word 64) :=panSem.RStruct [ValWord a;ValWord b].
Definition row_post {F} (s:state 64 F) key r k :=
set_var key (word_pair r k) (set_var key (word_pair (n2w 0) (n2w 0)) s).
Definition flip_word (e:exp 64) := Op Xor [e;Op Sub [panLang.Const(n2w 0);panLang.Const(n2w 1)]].
Lemma xor_zero_64 (w:word 64) : word_xor w (n2w 0)=w.
Proof. unfold word_xor;change (n2w (N.lxor (w2n w) 0)=w);rewrite N.lxor_0_r,n2w_w2n;reflexivity. Qed.
Lemma eval_flip {F} (s:state 64 F) e w : eval s e=Some(ValWord w) ->
eval s (flip_word e)=Some(ValWord(complement_limb w)).
Proof.
intro W;cbn [flip_word eval extra.OPT_MMAP];rewrite W.
change (Some(ValWord(word_xor w (word_xor (word_sub (n2w 0) (n2w 1)) (n2w 0))))=Some(ValWord(complement_limb w))).
rewrite xor_zero_64;reflexivity.
Qed.
Lemma reflect_row {F} (s:state 64 F) key a b ci rest x y c r k :
let entry:=set_var key (word_pair (n2w 0) (n2w 0)) s in
eval entry a=Some(ValWord x) -> eval entry b=Some(ValWord y) ->
eval entry ci=Some(ValWord c) -> subtract_limb x y c=(r,k) ->
row_result (Dec key (Comb [One;One]) zero_pair
(Seq (Primitive key panLang.AddCarry [a;flip_word b;ci]) rest)) s=
row_result rest (row_post s key r k).
Proof.
intros entry A B C D;cbn [row_result].
change (eval s zero_pair) with (Some (word_pair (n2w 0) (n2w 0))).
cbn iota;fold entry;cbn [extra.OPT_MMAP];rewrite A,(eval_flip _ _ _ B),C.
destruct (subtract_limb x y c) as [u v] eqn:V;injection D as <- <-.
unfold subtract_limb in V.
change (match (let '(lo,hi):=word_add_carry x (complement_limb y) c in Some (word_pair lo hi)) with
| Some z=>row_result rest (set_var key z entry)|None=>None end=row_result rest (row_post s key u v)).
rewrite V;reflexivity.
Qed.

Ltac row_field :=
cbn [eval row_post set_var set_locals locals];
rewrite ?FLOOKUP_UPDATE; repeat match goal with
| H:FLOOKUP (locals _) _=Some _ |- _=>progress rewrite ?H
end; reflexivity.

Theorem u256_sub_chain {F} (s t:state 64 F) a0 a1 a2 a3 b0 b1 b2 b3 w :
FLOOKUP (locals s) (strlit "a")=Some(panSem.RStruct(List.map ValWord [a0;a1;a2;a3])) ->
FLOOKUP (locals s) (strlit "b")=Some(panSem.RStruct(List.map ValWord [b0;b1;b2;b3])) ->
evaluate(function_body guestFn_u256_sub,s)=(Some(panSem.Return w),t) ->
exists rs k,subtraction_chain [a0;a1;a2;a3] [b0;b1;b2;b3] (n2w 1) rs k /\
w=panSem.RStruct(List.map ValWord rs).
Proof.
intros A B E;pose proof (row_result_sound (function_body guestFn_u256_sub) eq_refl s t w E) as Q.
destruct (subtract_limb a0 b0 (n2w 1)) as [r0 k0] eqn:L0.
destruct (subtract_limb a1 b1 k0) as [r1 k1] eqn:L1.
destruct (subtract_limb a2 b2 k1) as [r2 k2] eqn:L2.
destruct (subtract_limb a3 b3 k2) as [r3 k3] eqn:L3.
exists [r0;r1;r2;r3],k3;split.
- repeat first [apply chain_end|eapply chain_limb;[eassumption|]].
- cbn [function_body guestFn_u256_sub body] in Q;fold zero_pair in Q.
fold (flip_word (RField 0 (Var Local (strlit "b")))) in Q.
fold (flip_word (RField 1 (Var Local (strlit "b")))) in Q.
fold (flip_word (RField 2 (Var Local (strlit "b")))) in Q.
fold (flip_word (RField 3 (Var Local (strlit "b")))) in Q.
erewrite (reflect_row _ _ _ _ _ _ a0 b0 (n2w 1) r0 k0) in Q;[|row_field|row_field|row_field|exact L0].
erewrite (reflect_row _ _ _ _ _ _ a1 b1 k0 r1 k1) in Q;[|row_field|row_field|row_field|exact L1].
erewrite (reflect_row _ _ _ _ _ _ a2 b2 k1 r2 k2) in Q;[|row_field|row_field|row_field|exact L2].
erewrite (reflect_row _ _ _ _ _ _ a3 b3 k2 r3 k3) in Q;[|row_field|row_field|row_field|exact L3].
cbn [row_result eval extra.OPT_MMAP row_post set_var set_locals locals] in Q;
rewrite !FLOOKUP_UPDATE in Q;injection Q as <-;reflexivity.
Qed.

Theorem bls_fp_sub_raw_chain {F} (s t:state 64 F) a0 a1 a2 a3 a4 a5 b0 b1 b2 b3 b4 b5 w :
FLOOKUP (locals s) (strlit "a")=Some(panSem.RStruct(List.map ValWord [a0;a1;a2;a3;a4;a5])) ->
FLOOKUP (locals s) (strlit "b")=Some(panSem.RStruct(List.map ValWord [b0;b1;b2;b3;b4;b5])) ->
evaluate(function_body guestFn_bls_fp_sub_raw,s)=(Some(panSem.Return w),t) ->
exists rs k,subtraction_chain [a0;a1;a2;a3;a4;a5] [b0;b1;b2;b3;b4;b5] (n2w 1) rs k /\
w=panSem.RStruct(List.map ValWord (rs++[k])).
Proof.
intros A B E;pose proof (row_result_sound (function_body guestFn_bls_fp_sub_raw) eq_refl s t w E) as Q.
destruct (subtract_limb a0 b0 (n2w 1)) as [r0 k0] eqn:L0.
destruct (subtract_limb a1 b1 k0) as [r1 k1] eqn:L1.
destruct (subtract_limb a2 b2 k1) as [r2 k2] eqn:L2.
destruct (subtract_limb a3 b3 k2) as [r3 k3] eqn:L3.
destruct (subtract_limb a4 b4 k3) as [r4 k4] eqn:L4.
destruct (subtract_limb a5 b5 k4) as [r5 k5] eqn:L5.
exists [r0;r1;r2;r3;r4;r5],k5;split.
- repeat first [apply chain_end|eapply chain_limb;[eassumption|]].
- cbn [function_body guestFn_bls_fp_sub_raw body] in Q;fold zero_pair in Q.
fold (flip_word (RField 0 (Var Local (strlit "b")))) in Q.
fold (flip_word (RField 1 (Var Local (strlit "b")))) in Q.
fold (flip_word (RField 2 (Var Local (strlit "b")))) in Q.
fold (flip_word (RField 3 (Var Local (strlit "b")))) in Q.
fold (flip_word (RField 4 (Var Local (strlit "b")))) in Q.
fold (flip_word (RField 5 (Var Local (strlit "b")))) in Q.
erewrite (reflect_row _ _ _ _ _ _ a0 b0 (n2w 1) r0 k0) in Q;[|row_field|row_field|row_field|exact L0].
erewrite (reflect_row _ _ _ _ _ _ a1 b1 k0 r1 k1) in Q;[|row_field|row_field|row_field|exact L1].
erewrite (reflect_row _ _ _ _ _ _ a2 b2 k1 r2 k2) in Q;[|row_field|row_field|row_field|exact L2].
erewrite (reflect_row _ _ _ _ _ _ a3 b3 k2 r3 k3) in Q;[|row_field|row_field|row_field|exact L3].
erewrite (reflect_row _ _ _ _ _ _ a4 b4 k3 r4 k4) in Q;[|row_field|row_field|row_field|exact L4].
erewrite (reflect_row _ _ _ _ _ _ a5 b5 k4 r5 k5) in Q;[|row_field|row_field|row_field|exact L5].
cbn [row_result eval extra.OPT_MMAP row_post set_var set_locals locals] in Q;
rewrite !FLOOKUP_UPDATE in Q;injection Q as <-;reflexivity.
Qed.

Theorem u256_sub_ordered {F} (s t:state 64 F) a0 a1 a2 a3 b0 b1 b2 b3 w :
let xs:=[a0;a1;a2;a3] in let ys:=[b0;b1;b2;b3] in
FLOOKUP (locals s) (strlit "a")=Some(panSem.RStruct(List.map ValWord xs)) ->
FLOOKUP (locals s) (strlit "b")=Some(panSem.RStruct(List.map ValWord ys)) ->
evaluate(function_body guestFn_u256_sub,s)=(Some(panSem.Return w),t) ->
limbs_value ys<=limbs_value xs -> exists rs,
w=panSem.RStruct(List.map ValWord rs) /\ limbs_value rs=limbs_value xs-limbs_value ys.
Proof.
intros xs ys A B E order;destruct (u256_sub_chain s t a0 a1 a2 a3 b0 b1 b2 b3 w A B E)
as (rs & k & chain & out).
destruct (ordered_subtraction _ _ _ _ chain order) as [diff carry].

exists rs;split;assumption.
Qed.
End Qz130.

Module Qz131.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import backend_common.
Import Ast.
Import Qzd Qz12e Qz12f.
Open Scope N_scope.


Import asm.
Import Qz12d Qzf6 Qzeb Qz6f Qz1e Qz22 Qzed Qz1f Qzf3 Qzfc Qz116 Qz119.
Definition digit_expr key n : exp 64 :=RField n (Var Local key).
Definition shr_digit key n : exp 64 :=panLang.Shift ast.Lsr (digit_expr key n) (panLang.Const(n2w 1)).
Definition mixed_digit key n : exp 64 := Op Or [shr_digit key n;
panLang.Shift ast.Lsl (digit_expr key (N.succ n)) (panLang.Const(n2w 63))].
Definition shift_four key :=panLang.RStruct [mixed_digit key 0;mixed_digit key 1;mixed_digit key 2;shr_digit key 3].
Definition half_guard key : exp 64 :=Cmp Equal (Op And [digit_expr key 0;panLang.Const(n2w 1)]) (panLang.Const(n2w 0)).
Definition half_body key aux :=Seq (Assign Local key (shift_four key))
(panLang.Call (Some(Some(Local,aux),None)) (strlit "mod_half") [Var Local aux;Var Local (strlit "m")]).




Definition holds_limbs {F} (s:state 64 F) key xs := FLOOKUP (locals s) key=Some(panSem.RStruct(List.map ValWord xs)).
Lemma shift_four_value {F} (s:state 64 F) key a b c d :
holds_limbs s key [a;b;c;d] ->
eval s (shift_four key)=Some(panSem.RStruct(List.map ValWord (half_limbs [a;b;c;d]))).
Proof.
unfold holds_limbs;intro H;cbn [shift_four mixed_digit shr_digit digit_expr eval extra.OPT_MMAP];rewrite H.
change (Some(panSem.RStruct(List.map ValWord [word_or (word_lsr a 1) (word_or (word_lsl b 63) (n2w 0));
word_or (word_lsr b 1) (word_or (word_lsl c 63) (n2w 0));word_or (word_lsr c 1) (word_or (word_lsl d 63) (n2w 0));word_lsr d 1]))=
Some(panSem.RStruct(List.map ValWord(half_limbs [a;b;c;d])))).
rewrite !shifted_pair;reflexivity.
Qed.
Lemma active_not_one {F} (s:state 64 F) key a b c d w :
holds_limbs s key [a;b;c;d] -> eval s (half_guard key)=Some(ValWord w) -> w<>n2w 0 ->
limbs_value [a;b;c;d]<>1.
Proof.
intros H G NZ One;change (w2n a+radix*limbs_value [b;c;d]=1) in One.
assert (U:w2n a=1) by (unfold radix in One;lia).
assert (a=n2w 1) as -> by (apply word_eq_w2n;exact U).
unfold holds_limbs in H;cbn [half_guard digit_expr eval extra.OPT_MMAP] in G;rewrite H in G.
change (Some(ValWord(n2w 0))=Some(ValWord w)) in G;injection G as Eq;apply NZ;symmetry;exact Eq.
Qed.
Local Opaque evaluate.
Lemma call_preserves_limbs {F} (s t:state 64 F) key dst xs fn es r : key<>dst ->
holds_limbs s key xs -> evaluate(panLang.Call (Some(Some(Local,dst),None)) fn es,s)=(r,t) ->
r=None \/ r=Some panSem.Continue -> holds_limbs t key xs /\ r=None.
Proof.
intros D H E [->| ->];rewrite evaluate_eqn in E;cbn [evaluate_body] in E;
destruct (extra.OPT_MMAP _ _);try discriminate E;destruct (lookup_code _ _ _) as [[p [ls sh]]|];try discriminate E;
destruct (clock s=?0);try discriminate E;rewrite fix_clock_evaluate in E;
destruct (evaluate(p,_)) as [[r|] u];try destruct r;try discriminate E;
destruct (negb _) eqn:Check;try discriminate E;destruct (is_valid_value _ _ _ _) eqn:Valid;try discriminate E.
injection E as <-;split;[|reflexivity];unfold holds_limbs;cbn [set_kvar set_var set_locals locals];
rewrite FLOOKUP_UPDATE;destruct (decide _);congruence || exact H.
Qed.
Lemma half_back {F} (s t:state 64 F) key aux a b c d r :
key<>aux -> holds_limbs s key [a;b;c;d] -> evaluate(half_body key aux,s)=(r,t) ->
r=None \/ r=Some panSem.Continue -> holds_limbs t key (half_limbs [a;b;c;d]).
Proof.
intros D H E back;unfold half_body in E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite fix_clock_evaluate in E.
rewrite (evaluate_eqn (Assign _ _ _)) in E;cbn [evaluate_body] in E.
rewrite (shift_four_value _ _ _ _ _ _ H) in E.
destruct (is_valid_value _ _ _ _) eqn:V;[|destruct back as [->| ->];discriminate E].
eapply (fun K=>proj1 (call_preserves_limbs _ _ _ _ _ _ _ _ D K E back)).
unfold holds_limbs;cbn [set_kvar set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct (decide _);congruence.
Qed.
Lemma half_log_decreases x : 1<x -> 0<N.div2 x /\ N.log2 (N.div2 x)<N.log2 x.
Proof.
destruct x as [|[p|p|]];intros P;try solve [inversion P].
- change (0<N.pos p /\ N.log2 (N.pos p)<N.log2 (2*N.pos p+1)).
rewrite N.log2_succ_double by lia;lia.
- change (0<N.pos p /\ N.log2 (N.pos p)<N.log2 (2*N.pos p)).
rewrite N.log2_double by lia;lia.
Qed.
Definition shift_inv {F} key (s:state 64 F) n := mapped s /\
exists a b c d,holds_limbs s key [a;b;c;d] /\ 0<limbs_value [a;b;c;d] /\
n=N.log2(limbs_value [a;b;c;d]).
Definition half_loop key aux :=While (half_guard key) (half_body key aux).
Lemma shift_positive_work {F} key aux price : key<>aux ->
@fine_budget F statement_steps (half_body key aux) price ->
forall (s:state 64 F) r t k n,shift_inv key s n -> evaluate(half_loop key aux,s)=(r,t) -> r<>Some TimeOut ->
source_work statement_steps (half_loop key aux) s=Some k ->
k<=statement_steps (half_loop key aux)+(statement_steps (half_loop key aux)+price)*n.
Proof.
intros D Cost s r t k n I E nt W.
apply (ranked_fine_work statement_steps (half_guard key) (half_body key aux) (@shift_inv F key) price)
with (s:=s)(r:=r)(t:=t);try assumption.
intros st z v o u (M & a & b & c & d & A & P & ->) G NZ Clock B ok.
split;[intros j J;exact (Cost (dec_clock st) _ _ _ M B ok J)|].
pose proof (active_not_one _ _ _ _ _ _ _ A G NZ) as NotOne.
destruct (half_log_decreases (limbs_value [a;b;c;d]) ltac:(lia)) as [Pos Less].
assert (step:o=None \/ o=Some panSem.Continue ->
exists n,n<N.log2(limbs_value [a;b;c;d]) /\ shift_inv key u n).
{ intro back;pose proof (half_back (dec_clock st) u key aux a b c d o D A B back) as post.
exists (N.log2 (N.div2 (limbs_value [a;b;c;d])));split;[lia|].
split;[exact (mapped_preserved _ _ _ _ B M)|].
exists (half_word a b),(half_word b c),(half_word c d),(word_lsr d 1).
split;[exact post|].
change (0<limbs_value(half_limbs [a;b;c;d]) /\
N.log2 (N.div2(limbs_value [a;b;c;d]))=N.log2(limbs_value(half_limbs [a;b;c;d]))).
rewrite half_limbs_value;auto. }
destruct o as [o|];[destruct o|];try (apply step;auto);lia.
Qed.

Import Qz117.
Definition half_helpers := [strlit "u256_add_carry";strlit "mod_half"].
Definition half_table := List.fold_left add_with_ticks half_helpers FEMPTY.
Lemma half_table_sound {F} : @normal_env F (normal_lookup half_table).
Proof.
apply (fold_property add_with_ticks (fun t=>@normal_env F (normal_lookup t)) (@add_with_ticks_sound F)).
intros f args p ret n L Q;unfold normal_lookup in Q;rewrite FLOOKUP_EMPTY in Q;exact (@normal_seed_sound F _ _ _ _ _ L Q).
Qed.
Local Opaque half_table.
Definition half_quote key aux :=
option_map (fun body=>let g:=statement_steps (half_loop key aux) in g+(g+body)*255)
(normal_quote (normal_lookup half_table) (half_body key aux)).
Theorem half_quote_sound {F} key aux price : key<>aux -> half_quote key aux=Some price ->
forall (s:state 64 F) a b c d,mapped s -> holds_limbs s key [a;b;c;d] ->
0<limbs_value [a;b;c;d] -> work_at s (half_loop key aux) price.
Proof.
intros D Q s a b c d M A P r t k E nt W;unfold half_quote in Q.
destruct (normal_quote _ _) as [cost|] eqn:C;[|discriminate Q];injection Q as <-.
pose proof (limbs_below_modulus [a;b;c;d]) as V;change (limbs_value [a;b;c;d]<2^256) in V.
apply (proj1 (N.log2_lt_pow2 _ _ P)) in V.
apply N.le_trans with (m:=statement_steps (half_loop key aux)+
(statement_steps (half_loop key aux)+cost)*(N.log2(limbs_value [a;b;c;d]))).
- eapply (@shift_positive_work F _ _ _ D (@normal_quote_sound F _ half_table_sound _ _ C) s r t k);try assumption.
split;[exact M|];exists a,b,c,d;auto.
- set (g:=statement_steps (half_loop key aux)).
change (g+(g+cost)*(N.log2(limbs_value [a;b;c;d]))<=g+(g+cost)*255).
apply N.add_le_mono_l,N.mul_le_mono_l;lia.
Qed.
End Qz131.

Module Qz132.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import backend_common.
Import Ast.
Import Qzd Qz12e Qz12f.
Open Scope N_scope.

Import Qz130 Qz131.
Definition packed (xs:list (word 64)) :=panSem.RStruct(List.map ValWord xs).
Local Opaque evaluate.
Lemma add_row {F} (s:state 64 F) key a b ci rest x y c r k :
let entry:=set_var key (word_pair (n2w 0) (n2w 0)) s in
eval entry a=Some(ValWord x) -> eval entry b=Some(ValWord y) -> eval entry ci=Some(ValWord c) ->
word_add_carry x y c=(r,k) ->
fst(evaluate(Dec key (Comb [One;One]) zero_pair
(Seq (Primitive key panLang.AddCarry [a;b;ci]) rest),s))=
fst(evaluate(rest,row_post s key r k)).
Proof.
intros entry A B C D;rewrite evaluate_eqn;cbn [evaluate_body].
change (eval s zero_pair) with (Some (word_pair (n2w 0) (n2w 0))).
cbn iota;match goal with |- context [bool_decide ?P]=>assert (Sh:bool_decide P=true) by (apply bool_decide_spec;reflexivity);rewrite Sh end.
change (set_locals (locals s |+ (key,word_pair (n2w 0)(n2w 0))) s) with entry.
rewrite (evaluate_eqn (Seq _ _));cbn [evaluate_body];rewrite fix_clock_evaluate.
rewrite (evaluate_eqn (Primitive _ _ _));cbn [evaluate_body extra.OPT_MMAP];rewrite A,B,C;cbn [option.OPTION_BIND].
change (pan_primop panLang.AddCarry [ValWord x;ValWord y;ValWord c]) with
(let '(lo,hi):=word_add_carry x y c in Some(word_pair lo hi));rewrite D.
assert (V:is_valid_value entry Local key (word_pair r k)=true).
{ unfold entry,is_valid_value;cbn [lookup_kvar set_var set_locals locals];
rewrite FLOOKUP_UPDATE;destruct (decide _);[apply bool_decide_spec;reflexivity|contradiction]. }
rewrite V;change (set_var key (word_pair r k) entry) with (row_post s key r k).
destruct (evaluate(rest,row_post s key r k));reflexivity.
Qed.
Theorem add_carry_returns {F} (s:state 64 F) a0 a1 a2 a3 b0 b1 b2 b3 :
holds_limbs s (strlit "a") [a0;a1;a2;a3] -> holds_limbs s (strlit "b") [b0;b1;b2;b3] ->
exists r0 r1 r2 r3 k,fst(evaluate(function_body guestFn_u256_add_carry,s))=
Some(panSem.Return(packed [r0;r1;r2;r3;k])).
Proof.
unfold holds_limbs;intros A B.
destruct (word_add_carry a0 b0 (n2w 0)) as [r0 k0] eqn:L0.
destruct (word_add_carry a1 b1 k0) as [r1 k1] eqn:L1.
destruct (word_add_carry a2 b2 k1) as [r2 k2] eqn:L2.
destruct (word_add_carry a3 b3 k2) as [r3 k3] eqn:L3.
exists r0,r1,r2,r3,k3;cbn [function_body guestFn_u256_add_carry body];fold zero_pair.
erewrite (add_row _ _ _ _ _ _ a0 b0 (n2w 0) r0 k0);[|row_field|row_field|row_field|exact L0].
erewrite (add_row _ _ _ _ _ _ a1 b1 k0 r1 k1);[|row_field|row_field|row_field|exact L1].
erewrite (add_row _ _ _ _ _ _ a2 b2 k1 r2 k2);[|row_field|row_field|row_field|exact L2].
erewrite (add_row _ _ _ _ _ _ a3 b3 k2 r3 k3);[|row_field|row_field|row_field|exact L3].
rewrite evaluate_eqn;cbn [evaluate_body eval extra.OPT_MMAP row_post set_var set_locals locals];
rewrite !FLOOKUP_UPDATE;reflexivity.
Qed.
End Qz132.

Module Qz133.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import backend_common.
Import Ast.
Import SourceSemantics.
Import Qzd Qz12e Qz12f.
Open Scope N_scope.

Import asm.
Import Qz130 Qz131 Qz132 Qzf Qz1e.
Definition quad a b c d:=packed [a;b;c;d].
Definition quad_shape :=Comb [One;One;One;One].
Definition five_shape :=Comb [One;One;One;One;One].
Definition pair_args (x y:mlstring) (a b:v 64) := FEMPTY |+ (x,a) |+ (y,b).
Local Opaque guest_table evaluate.
Lemma lookup_quads progname x y p sh a b c d e f g h : x<>y ->
FLOOKUP guest_table progname=Some([(x,quad_shape);(y,quad_shape)],(p,sh)) ->
lookup_code guest_table progname [quad a b c d;quad e f g h]=
Some(p,(pair_args x y (quad a b c d)(quad e f g h),sh)).
Proof.
intros D L;unfold lookup_code;rewrite L.
match goal with |- context [bool_decide ?P]=>assert (Q:bool_decide P=true) by (apply bool_decide_spec;repeat constructor);rewrite Q end.
destruct (list.ALL_DISTINCT _) eqn:T;[reflexivity|].
exfalso;cbn [list.ALL_DISTINCT list.MAP List.map fst list.MEM] in T.
assert (Q0:bool_decide(x=y)=false) by (unfold bool_decide;destruct (decide _);congruence).
rewrite Q0 in T;discriminate.
Qed.
Definition five_shift key :=panLang.RStruct [mixed_digit key 0;mixed_digit key 1;mixed_digit key 2;mixed_digit key 3].
Lemma five_shift_value {F} (s:state 64 F) key a b c d k :
holds_limbs s key [a;b;c;d;k] -> eval s (five_shift key)=
Some(quad (half_word a b)(half_word b c)(half_word c d)(half_word d k)).
Proof.
unfold holds_limbs;intro H;cbn [five_shift mixed_digit shr_digit digit_expr eval extra.OPT_MMAP];rewrite H.
change (Some(quad (word_or (word_lsr a 1)(word_or (word_lsl b 63)(n2w 0)))
(word_or (word_lsr b 1)(word_or (word_lsl c 63)(n2w 0)))
(word_or (word_lsr c 1)(word_or (word_lsl d 63)(n2w 0)))
(word_or (word_lsr d 1)(word_or (word_lsl k 63)(n2w 0))))=
Some(quad (half_word a b)(half_word b c)(half_word c d)(half_word d k))).
rewrite !shifted_pair;reflexivity.
Qed.
Definition quad_or_timeout (res:option (result 64)) :=
res=Some TimeOut \/ exists a b c d,res=Some(panSem.Return(quad a b c d)).
Definition half_tail:=match function_body guestFn_mod_half with Seq _ tail=>tail|_=>panLang.Skip end.
Lemma add_carry_decl : FLOOKUP guest_table (strlit "u256_add_carry")=
Some([(strlit "a",quad_shape);(strlit "b",quad_shape)],(function_body guestFn_u256_add_carry,five_shape)).
Proof. vm_compute;reflexivity. Qed.

Lemma half_tail_total {F} (s:state 64 F) a b c d e f g h :
code s=guest_table -> holds_limbs s (strlit "x") [a;b;c;d] ->
holds_limbs s (strlit "m") [e;f;g;h] ->
quad_or_timeout (fst(evaluate(half_tail,s))).
Proof.
intros C X M;unfold holds_limbs in X,M.
change (FLOOKUP (locals s) (strlit "x")=Some(quad a b c d)) in X;
change (FLOOKUP (locals s) (strlit "m")=Some(quad e f g h)) in M.
unfold half_tail;cbn [function_body guestFn_mod_half body];fold (five_shift (strlit "s")).
rewrite evaluate_eqn;cbn [evaluate_body eval extra.OPT_MMAP];rewrite X,M,C.
cbn [option.OPTION_BIND];rewrite (lookup_quads (strlit "u256_add_carry") (strlit "a") (strlit "b") (function_body guestFn_u256_add_carry) five_shape a b c d e f g h ltac:(discriminate) add_carry_decl).
destruct (clock s=?0);[left;reflexivity|];rewrite fix_clock_evaluate.
set (entry:=set_locals (pair_args (strlit "a") (strlit "b") (quad a b c d) (quad e f g h)) (dec_clock s)).
assert (A:holds_limbs entry (strlit "a") [a;b;c;d]) by
(unfold entry,holds_limbs,pair_args;cbn [locals set_locals];rewrite !FLOOKUP_UPDATE;reflexivity).
assert (B:holds_limbs entry (strlit "b") [e;f;g;h]) by
(unfold entry,holds_limbs,pair_args;cbn [locals set_locals];rewrite !FLOOKUP_UPDATE;reflexivity).
destruct (add_carry_returns entry _ _ _ _ _ _ _ _ A B) as (r0 & r1 & r2 & r3 & k & R).
destruct (evaluate(function_body guestFn_u256_add_carry,entry)) as [ret u];cbn [fst] in R;subst ret.
match goal with |- context[andb ?x ?y]=>change x with (bool_decide(five_shape=five_shape));
change y with (bool_decide(five_shape=five_shape)) end.
assert (Shape:bool_decide(five_shape=five_shape)=true) by (apply bool_decide_spec;reflexivity).
rewrite Shape;cbn [andb].
set (st:=set_var (strlit "s") (packed [r0;r1;r2;r3;k]) (set_locals (locals s) u)).
assert (S:holds_limbs st (strlit "s") [r0;r1;r2;r3;k]) by
(unfold holds_limbs,st;cbn [locals set_var set_locals];rewrite FLOOKUP_UPDATE;reflexivity).
rewrite (evaluate_eqn (panLang.Return _));cbn [evaluate_body];match goal with |- context[eval st ?body]=>change body with (five_shift (strlit "s")) end;
rewrite (five_shift_value _ _ _ _ _ _ _ S).
right;eexists _,_,_,_;reflexivity.
Qed.

Theorem mod_half_total {F} (s:state 64 F) a b c d e f g h :
code s=guest_table -> holds_limbs s (strlit "x") [a;b;c;d] ->
holds_limbs s (strlit "m") [e;f;g;h] ->
quad_or_timeout (fst(evaluate(function_body guestFn_mod_half,s))).
Proof.
intros C X M.
change (quad_or_timeout (fst(evaluate(Seq
(If (half_guard(strlit "x")) (panLang.Return(shift_four(strlit "x"))) panLang.Skip) half_tail,s)))).
rewrite evaluate_eqn;cbn [evaluate_body];rewrite fix_clock_evaluate.
rewrite (evaluate_eqn (If _ _ _));cbn [evaluate_body].
assert (G:exists w,eval s (half_guard(strlit "x"))=Some(ValWord w)).
{ unfold holds_limbs in X;cbn [half_guard digit_expr eval extra.OPT_MMAP];rewrite X;eexists;reflexivity. }
destruct G as [w G];rewrite G;cbn [ValWord].
destruct (negb _) eqn:T.
- rewrite (evaluate_eqn (panLang.Return _));cbn [evaluate_body];rewrite (shift_four_value _ _ _ _ _ _ X).
right;eexists _,_,_,_;reflexivity.
- rewrite (evaluate_eqn panLang.Skip);exact (half_tail_total s _ _ _ _ _ _ _ _ C X M).
Qed.
End Qz133.

Module Qz134.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import backend_common.
Import Ast.
Import SourceSemantics.
Import Qzd Qz12e Qz12f.
Open Scope N_scope.

Import asm.
Import Qz130 Qz131 Qz132 Qzf Qz1e.
Import Qz133 Qz119.
Definition has_quad {F} (s:state 64 F) k:=exists a b c d,holds_limbs s k [a;b;c;d].
Definition zero_words:list(word 64) := [n2w 0;n2w 0;n2w 0;n2w 0].
Definition zero_halving {F} (s:state 64 F) key aux := code s=guest_table /\ holds_limbs s key zero_words /\
has_quad s aux /\ has_quad s (strlit "m").
Definition set_half aux : prog 64 := panLang.Call (Some(Some(Local,aux),None)) (strlit "mod_half")
[Var Local aux;Var Local(strlit "m")].
Lemma half_decl : FLOOKUP guest_table (strlit "mod_half")=Some([(strlit "x",quad_shape);(strlit "m",quad_shape)],
(function_body guestFn_mod_half,quad_shape)).
Proof. vm_compute;reflexivity. Qed.
Local Opaque guest_table evaluate.
Lemma set_half_normal {F} (s:state 64 F) aux r t :
code s=guest_table -> has_quad s aux -> has_quad s (strlit "m") ->
evaluate(set_half aux,s)=(r,t) -> r<>Some TimeOut ->
r=None /\ has_quad t aux /\ (forall name,name<>aux -> FLOOKUP (locals t) name=FLOOKUP (locals s) name).
Proof.
intros C (a & b & c & d & A) (e & f & g & h & M) E ok.
unfold holds_limbs in A,M;change (FLOOKUP (locals s) aux=Some(quad a b c d)) in A;
change (FLOOKUP (locals s)(strlit "m")=Some(quad e f g h)) in M.
unfold set_half in E;rewrite evaluate_eqn in E;cbn [evaluate_body eval extra.OPT_MMAP] in E;rewrite A,M,C in E.
cbn [option.OPTION_BIND] in E;rewrite (lookup_quads (strlit "mod_half") (strlit "x") (strlit "m")
(function_body guestFn_mod_half) quad_shape a b c d e f g h ltac:(discriminate) half_decl) in E.
destruct (clock s=?0);[injection E as <- <-;contradiction|];rewrite fix_clock_evaluate in E.
set (entry:=set_locals (pair_args (strlit "x") (strlit "m") (quad a b c d) (quad e f g h)) (dec_clock s)) in *.
assert (X:holds_limbs entry (strlit "x") [a;b;c;d]) by
(unfold entry,holds_limbs,pair_args;cbn [locals set_locals];rewrite !FLOOKUP_UPDATE;reflexivity).
assert (Y:holds_limbs entry (strlit "m") [e;f;g;h]) by
(unfold entry,holds_limbs,pair_args;cbn [locals set_locals];rewrite !FLOOKUP_UPDATE;reflexivity).
pose proof (mod_half_total entry _ _ _ _ _ _ _ _ C X Y) as T.
destruct (evaluate(function_body guestFn_mod_half,entry)) as [out u];cbn [fst] in T.
destruct T as [->|(i & j & k & l & ->)];[injection E as <- <-;contradiction|].
assert (Sh:bool_decide(shape_of (quad i j k l)=quad_shape)=true) by (apply bool_decide_spec;reflexivity).
assert (V:is_valid_value s Local aux (quad i j k l)=true).
{ unfold is_valid_value;cbn [lookup_kvar];rewrite A;apply bool_decide_spec;reflexivity. }
rewrite Sh,V in E;injection E as <- <-;split;[reflexivity|];split.
- exists i,j,k,l;unfold holds_limbs;cbn [locals set_kvar set_var set_locals];rewrite FLOOKUP_UPDATE;destruct (decide _);congruence || reflexivity.
- intros name D;cbn [locals set_kvar set_var set_locals];rewrite FLOOKUP_UPDATE;destruct (decide _);congruence.
Qed.

Lemma zero_guard {F} (s:state 64 F) key : holds_limbs s key zero_words ->
eval s (half_guard key)=Some(ValWord(n2w 1)).
Proof. unfold holds_limbs;intro Z;cbn [half_guard digit_expr eval extra.OPT_MMAP];rewrite Z;reflexivity. Qed.
Lemma zero_shift {F} (s:state 64 F) key : holds_limbs s key zero_words ->
evaluate(Assign Local key (shift_four key),s)=(None,s).
Proof.
intro Z;rewrite evaluate_eqn;cbn [evaluate_body];rewrite (shift_four_value _ _ _ _ _ _ Z).
change (half_limbs zero_words) with zero_words.
assert (V:is_valid_value s Local key (packed zero_words)=true).
{ unfold is_valid_value;cbn [lookup_kvar];unfold holds_limbs in Z;rewrite Z;apply bool_decide_spec;reflexivity. }
change ((if is_valid_value s Local key (packed zero_words) then (None,set_var key (packed zero_words) s)
else (Some (@Error 64),s))=(None,s)).
rewrite V;unfold set_var.
assert (L:locals s |+ (key,packed zero_words)=locals s).
{ apply fmap_ext;intro x;rewrite FLOOKUP_UPDATE;destruct (decide _) as [->|D];[symmetry;exact Z|reflexivity]. }
rewrite L;destruct s;reflexivity.
Qed.
Lemma zero_body_keeps {F} (s t:state 64 F) key aux r : key<>aux -> strlit "m"<>aux ->
zero_halving s key aux -> evaluate(half_body key aux,s)=(r,t) -> r<>Some TimeOut ->
r=None /\ zero_halving t key aux.
Proof.
intros D DM (C & Z & A & M) E nt;pose proof (evaluate_code_invariant _ _ _ _ E) as Code.
unfold half_body in E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite fix_clock_evaluate,(zero_shift _ _ Z) in E.
destruct (set_half_normal s aux r t C A M E nt) as [-> [A' Keep]].
split;[reflexivity|];split;[congruence|];split.
- unfold holds_limbs;rewrite Keep by exact D;exact Z.
- split;[exact A'|];destruct M as (a & b & c & d & M);exists a,b,c,d;unfold holds_limbs;rewrite Keep by exact DM;exact M.
Qed.
Theorem zero_loop_timeout {F} key aux (s:state 64 F) : key<>aux -> strlit "m"<>aux ->
zero_halving s key aux -> fst(evaluate(half_loop key aux,s))=Some TimeOut.
Proof.
intros D DM;remember (clock s) as n eqn:N;revert s N.
induction n as [n IH] using (well_founded_induction N.lt_wf_0);intros s Eq I.
unfold half_loop;rewrite evaluate_eqn;cbn [evaluate_body];rewrite (zero_guard _ _ (proj1(proj2 I))).
cbn [ValWord bool_decide negb];destruct (clock s=?0) eqn:Clock;[reflexivity|].
apply N.eqb_neq in Clock;rewrite fix_clock_evaluate.
destruct (evaluate(half_body key aux,dec_clock s)) as [r u] eqn:Body.
destruct (classical_dec (r=Some TimeOut)) as [->|nt];[reflexivity|].
destruct (zero_body_keeps (dec_clock s) u _ _ r D DM I Body nt) as [-> J].
pose proof (evaluate_clock _ _ _ _ Body) as Bound;cbn [dec_clock set_clock clock] in Bound.
apply (IH (clock u) ltac:(lia) u eq_refl J).
Qed.

Lemma zero_quad_digits (a b c d:word 64) : limbs_value [a;b;c;d]=0 -> [a;b;c;d]=zero_words.
Proof.
cbn [limbs_value];intro Z;unfold zero_words;repeat f_equal;apply word_eq_w2n;match goal with |- w2n ?w = _ => change (w2n w=0);lia end.
Qed.
Theorem typed_half_quote_sound {F} key aux price : key<>aux -> strlit "m"<>aux ->
half_quote key aux=Some price -> forall (s:state 64 F),mapped s -> has_quad s key ->
has_quad s aux -> has_quad s (strlit "m") -> work_at s (half_loop key aux) price.
Proof.
intros D DM Q s M (a & b & c & d & H) A Mod.
destruct (N.eq_dec (limbs_value [a;b;c;d]) 0) as [Z|P].
- rewrite (zero_quad_digits _ _ _ _ Z) in H.
pose proof (zero_loop_timeout key aux s D DM (conj (proj1 M) (conj H (conj A Mod)))) as Timeout.
intros r t k E nt _;rewrite E in Timeout;contradiction.
- exact (@half_quote_sound F key aux price D Q s a b c d M H ltac:(lia)).
Qed.
End Qz134.

Module Qz135.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import backend_common.
Import Ast.
Import SourceSemantics.
Import Qzd Qz12e Qz12f.
Open Scope N_scope.

Import asm.
Import Qz130 Qz131 Qz132 Qzf Qz1e.
Import Qz133 Qz134.
Definition is_quad (v0:v 64):=exists a b c d,v0=quad a b c d.
Local Opaque evaluate guest_table.
Lemma returned_row {F} (s:state 64 F) name es rest w :
row_result (Dec name (Comb [One;One]) zero_pair (Seq (Primitive name panLang.AddCarry es) rest)) s=Some w ->
exists lo hi,row_result rest (row_post s name lo hi)=Some w.
Proof.
cbn [row_result];change (eval s zero_pair) with (Some (word_pair (n2w 0)(n2w 0)));cbn iota.
destruct (extra.OPT_MMAP _ es) as [args|];[|discriminate].
cbn [pan_primop];destruct (_ && _)%bool;[|discriminate].
destruct (word_add_carry _ _ _) as [lo hi];intros R;exists lo,hi;exact R.
Qed.
Ltac quad_rows d s t w E :=
let Q:=fresh "Q" in pose proof (row_result_sound (function_body d) eq_refl s t w E) as Q;
cbn [function_body d body] in Q;fold zero_pair in Q;
do 4 (let lo:=fresh "lo" in let hi:=fresh "hi" in apply returned_row in Q;destruct Q as (lo & hi & Q));
cbn [row_result eval extra.OPT_MMAP row_post set_var set_locals locals] in Q;
rewrite !FLOOKUP_UPDATE in Q;injection Q as <-;eexists _,_,_,_;reflexivity.
Lemma add_returns_quad {F} (s t:state 64 F) w : evaluate(function_body guestFn_u256_add,s)=(Some(panSem.Return w),t) -> is_quad w.
Proof. intro E;quad_rows guestFn_u256_add s t w E. Qed.
Lemma sub_returns_quad {F} (s t:state 64 F) w : evaluate(function_body guestFn_u256_sub,s)=(Some(panSem.Return w),t) -> is_quad w.
Proof. intro E;quad_rows guestFn_u256_sub s t w E. Qed.

Definition returns_quad {F} fn :=forall (args:list(v 64)) p ls sh,
lookup_code guest_table fn args=Some(p,(ls,sh)) ->
forall (s t:state 64 F) w,code s=guest_table ->
evaluate(p,s)=(Some(panSem.Return w),t) -> is_quad w.
Lemma locate_quad {F} fn params p sh : FLOOKUP guest_table fn=Some(params,(p,sh)) ->
(forall (s t:state 64 F) w,code s=guest_table -> evaluate(p,s)=(Some(panSem.Return w),t) -> is_quad w) ->
@returns_quad F fn.
Proof.
intros D P args q ls ret L;unfold lookup_code in L;rewrite D in L;destruct (_ && _)%bool in L;[injection L as <- _ <-;exact P|discriminate L].
Qed.
Lemma add_quad {F} : @returns_quad F (strlit "u256_add").
Proof.
eapply locate_quad with (p:=function_body guestFn_u256_add)(params:=[(strlit "a",quad_shape);(strlit "b",quad_shape)])(sh:=quad_shape);
[vm_compute;reflexivity|intros; eapply add_returns_quad;eassumption].
Qed.
Lemma sub_quad {F} : @returns_quad F (strlit "u256_sub").
Proof.
eapply locate_quad with (p:=function_body guestFn_u256_sub)(params:=[(strlit "a",quad_shape);(strlit "b",quad_shape)])(sh:=quad_shape);
[vm_compute;reflexivity|intros; eapply sub_returns_quad;eassumption].
Qed.

Lemma updated_local {F} (s t:state 64 F) key f es :
evaluate(panLang.Call (Some(Some(Local,key),None)) f es,s)=(None,t) ->
exists args p ls sh ret u,extra.OPT_MMAP (eval s) es=Some args /\
lookup_code (code s) f args=Some(p,(ls,sh)) /\
evaluate(p,set_locals ls (dec_clock s))=(Some(panSem.Return ret),u) /\
locals t=(locals s |+ (key,ret)).
Proof.
intro E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E.
destruct (extra.OPT_MMAP _ es) as [args|] eqn:A;[|discriminate E].
destruct (lookup_code _ _ _) as [[p [ls sh]]|] eqn:L;[|discriminate E].
destruct (clock s=?0);[discriminate E|];rewrite fix_clock_evaluate in E.
destruct (evaluate(p,_)) as [[r|] u] eqn:B;[destruct r|];try discriminate E.
destruct (negb _);[discriminate E|];destruct (is_valid_value _ _ _ _);[|discriminate E].
injection E as <-;do 6 eexists;repeat split;eassumption || reflexivity.
Qed.
Lemma quad_assigned {F} (s t:state 64 F) key fn es : @returns_quad F fn -> code s=guest_table ->
evaluate(panLang.Call (Some(Some(Local,key),None)) fn es,s)=(None,t) -> has_quad t key.
Proof.
intros P C E;destruct (updated_local _ _ _ _ _ E) as (args & p & ls & sh & ret & u & A & L & B & Loc).
rewrite C in L;destruct (P _ _ _ _ L (set_locals ls (dec_clock s)) u ret C B) as (a & b & c & d & ->).
exists a,b,c,d;unfold holds_limbs;rewrite Loc,FLOOKUP_UPDATE;destruct (decide _);congruence || reflexivity.
Qed.
Lemma scoped_call {F} (s t:state 64 F) key shape f es tail r :
r=None \/ (exists w,r=Some(panSem.Return w)) ->
evaluate(DecCall key shape f es tail,s)=(r,t) ->
exists args p ls sh ret u v,extra.OPT_MMAP (eval s) es=Some args /\
lookup_code (code s) f args=Some(p,(ls,sh)) /\
evaluate(p,set_locals ls (dec_clock s))=(Some(panSem.Return ret),u) /\
evaluate(tail,set_var key ret (set_locals (locals s) u))=(r,v) /\
locals t=res_var (locals v) (key,FLOOKUP (locals s) key).
Proof.
intros R E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E.
Ltac wrong R E := destruct R as [->|[? ->]];discriminate E.
destruct (extra.OPT_MMAP _ es) as [args|] eqn:A;[|wrong R E].
destruct (lookup_code _ _ _) as [[p [ls sh]]|] eqn:L;[|wrong R E].
destruct (clock s=?0);[wrong R E|];rewrite fix_clock_evaluate in E.
destruct (evaluate(p,_)) as [[res|] u] eqn:B;[destruct res|];try solve [wrong R E].
destruct (_ && _)%bool;[|wrong R E];destruct (evaluate(tail,_)) as [out last] eqn:T;
injection E as -> <-;do 7 eexists;repeat split;eassumption || reflexivity.
Qed.

Lemma assigned_no_control {F} (s t:state 64 F) dst fn es r :
evaluate(panLang.Call(Some(Some(Local,dst),None))fn es,s)=(Some r,t) ->
match r with panSem.Return _|panSem.Break|panSem.Continue=>False|_=>True end.
Proof.
rewrite evaluate_eqn;cbn [evaluate_body].
destruct (extra.OPT_MMAP _ _);[destruct (lookup_code _ _ _) as [[p [ls sh]]|]|];
try (intros [= <- _];exact I).
destruct (clock s=?0);[intros [= <- _];exact I|];rewrite fix_clock_evaluate.
destruct (evaluate(p,_)) as [[out|] u];try destruct out;try (intros [= <- _];exact I).
destruct (negb _);[intros [= <- _];exact I|];destruct (is_valid_value _ _ _ _);[discriminate|intros [= <- _];exact I].
Qed.
Lemma mod_sub_quad {F} : @returns_quad F (strlit "mod_sub").
Proof.
eapply locate_quad with (p:=function_body guestFn_mod_sub)
(params:=[(strlit "x",quad_shape);(strlit "y",quad_shape);(strlit "m",quad_shape)])(sh:=quad_shape).
{ vm_compute;reflexivity. }
intros s t w Code Run;cbn [function_body guestFn_mod_sub body] in Run.
destruct (scoped_call _ _ _ _ _ _ _ _ (or_intror (ex_intro _ w eq_refl)) Run)
as (args & cmp & ls & sh & lt0 & u & end0 & A & L & Compare & Tail & Loc).
pose proof (eq_trans (evaluate_code_invariant _ _ _ _ Compare) Code) as Cu.
destruct (scoped_call _ _ _ _ _ _ _ _ (or_intror (ex_intro _ w eq_refl)) Tail)
as (args2 & subp & ls2 & sh2 & diff & v0 & end2 & A2 & L2 & Sub & Finish & Loc2).
match type of Sub with evaluate(?p,set_locals ?ls (dec_clock ?st))=_ =>
match goal with L:lookup_code (code st) (strlit "u256_sub") _=Some(p,_) |- _ =>
change (code st) with (code u) in L;rewrite Cu in L;
destruct (@sub_quad F _ _ _ _ L (set_locals ls (dec_clock st)) _ _ Cu Sub)
as (a & b & c & d & ->) end end.
pose proof (eq_trans (evaluate_code_invariant _ _ _ _ Sub) Cu) as Cv.
rewrite evaluate_eqn in Finish;cbn [evaluate_body] in Finish;rewrite fix_clock_evaluate in Finish.
match type of Finish with context[evaluate(If _ _ _,?st)]=>set (entry:=st) in * end.
assert (D:has_quad entry (strlit "d")) by
(exists a,b,c,d;unfold holds_limbs,entry;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
rewrite (evaluate_eqn (If _ _ _)) in Finish;cbn [evaluate_body] in Finish.
destruct (eval entry _) as [[[z]|vs|nm vs]|];try discriminate Finish.
assert (Ret:forall st:state 64 F,has_quad st (strlit "d") ->
forall t,evaluate(panLang.Return(Var Local(strlit "d")),st)=(Some(panSem.Return w),t) -> is_quad w).
{ intros st (i & j & k & l & H) last E;rewrite evaluate_eqn in E;cbn [evaluate_body eval] in E;
unfold holds_limbs in H;rewrite H in E;destruct (_<=?_) in E;[injection E as <- _;eexists _,_,_,_;reflexivity|discriminate E]. }
destruct (negb _) eqn:G in Finish.
- destruct (evaluate(panLang.Call _ _ _,entry)) as [[r|] last] eqn:C.
+ injection Finish as -> _;exact (False_rect _ (assigned_no_control _ _ _ _ _ _ C)).
+ exact (Ret _ (quad_assigned entry last _ _ _ add_quad Cv C) _ Finish).
- rewrite (evaluate_eqn panLang.Skip) in Finish;exact (Ret entry D _ Finish).
Qed.
End Qz135.

Module Qz136.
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
Import Qzd Qzf Qzb Qz14 Qz20 Qz1e Qz7b Qz7c Qz22 Qz11 Qz13 Qze Qz1f.
Import asm.
Import panLang.
Open Scope N_scope.

Import Qzee Qz77 Qz25 Qz71 Qz73 Qz8d Qz84 Qzed.

Import Qz122 Qzf6 Qz127 Qz117 Qz116 Qz6f Qzeb Qzfc.
Import Qz99 Qzb0 Qza8 Qzc4 Qz9c.
Import Qz9d Qzb4.
Import Qz129.
Local Opaque evaluate.
Import Qz12a.


Import Qz12b.

Import Qz12c Qz96 Qz9a Qzaf Qzd7 Qz135 Qz8e Qzbf.
Import alignment.
Local Opaque guest_table.

(** Check a straight-line frame constructor that returns one of its locals. *)
Definition frame_statement (p:prog 64) :=
match p with Assign Global _ _ | Store _ _ | Call (Some(_,None)) _ _=>true | _=>false end.
Fixpoint returns_binding key (p:prog 64) :=
match p with
| panLang.Return (Var Local x)=>bool_decide(x=key)
| Seq a b=>frame_statement a && framed key a && returns_binding key b
| DecCall x _ _ _ b=>negb(bool_decide(x=key)) && returns_binding key b
| _=>false end.
Lemma frame_statement_exit {F} p : frame_statement p=true -> forall (s t:state 64 F) v,
evaluate(p,s)<>(Some(panSem.Return v),t).
Proof.
destruct p;intros C st t ret E;try discriminate C.
- destruct v;try discriminate C;exact (ordinary_code_sound (Assign _ _ _) eq_refl _ _ _ E).
- exact (ordinary_code_sound (Store _ _) eq_refl _ _ _ E).
- destruct o as [[dst handler]|];try discriminate C.
destruct handler;try discriminate C.
rewrite evaluate_eqn in E;cbn [evaluate_body] in E.
destruct (extra.OPT_MMAP _ _) in E;try discriminate E;destruct (lookup_code _ _ _) as [[q [ls sh]]|] in E;try discriminate E.
destruct (clock st=?0) in E;try discriminate E;rewrite fix_clock_evaluate in E.
destruct (evaluate(q,_)) as [[r|] z] in E;try discriminate E;destruct r;try discriminate E;destruct (negb _) in E;try discriminate E.
destruct dst as [[k name]|];try discriminate E;destruct (is_valid_value _ _ _ _) in E;discriminate E.
Qed.
Lemma returns_binding_sound {F} key p : returns_binding key p=true -> forall (s t:state 64 F) w ret,
has_word s key w -> evaluate(p,s)=(Some(panSem.Return ret),t) -> ret=ValWord w.
Proof.
induction p;cbn [returns_binding];intros Check st t w ret K E;try discriminate Check.
- apply Bool.andb_true_iff in Check as [C Tail];apply Bool.andb_true_iff in C as [A Fr].
rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite fix_clock_evaluate in E.
destruct (evaluate(p1,st)) as [[r|] u] eqn:First.
+ injection E as -> ->;exfalso;exact (frame_statement_exit _ A _ _ _ First).
+ eapply IHp2;[exact Tail| |exact E];unfold has_word;rewrite (framed_sound _ _ Fr _ _ _ First Logic.I);exact K.
- apply Bool.andb_true_iff in Check as [Diff T].
destruct (scoped_call _ _ _ _ _ _ _ _ (or_intror(ex_intro _ ret eq_refl)) E)
as (vs & pc & ls & sh & val & u & z & _ & _ & _ & Body & _).
eapply IHp;[exact T| |exact Body];unfold has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE.
destruct (decide _) as [Eq|];[subst;match type of Diff with context [bool_decide ?P]=>assert (Yes:bool_decide P=true) by (apply bool_decide_spec;reflexivity);rewrite Yes in Diff end;discriminate|exact K].
- destruct e;try discriminate Check;destruct v;try discriminate Check.
apply bool_decide_spec in Check;subst;rewrite evaluate_eqn in E;cbn [evaluate_body eval] in E;rewrite K in E.
destruct (_<=?_) in E;[injection E as <-;reflexivity|discriminate E].
Qed.
Definition frame_constructor_tail :=
match function_body guestFn_frame_new with DecCall _ _ _ _ (DecCall _ _ _ _ (DecCall _ _ _ _ tail))=>tail
| _=>panLang.Skip end.
Example frame_constructor_returns_allocation : returns_binding (strlit "e") frame_constructor_tail=true.
Proof. vm_compute;reflexivity. Qed.

Definition frame_record (p:word 64) :=
scratchStart<=w2n p /\ w2n p+280<=scratchEnd /\ aligned 3 p=true.
Lemma records_separate parent child : frame_record parent -> frame_record child ->
w2n child+280<=w2n parent -> separate_child parent child.
Proof.
intros (_ & Hi & _) (_ & Hc & _) Gap i j I J;intro Eq.
assert (i<280 /\ j<280) by (destruct I as [<-|[<-|[<-|[]]]];destruct J as [<-|[<-|[<-|[]]]];split;lia).
change (w2n parent+280<=2965299200) in Hi;change (w2n child+280<=2965299200) in Hc.
apply (f_equal w2n) in Eq;rewrite !frame_slot_offset in Eq by (change (dimword 64) with 18446744073709551616;lia);lia.
Qed.
Lemma mark_binding_return {F} name global pc ls sh (s t:state 64 F) ptr v :
FLOOKUP (code s) name=Some([],(panLang.Return(Var Global global),One)) ->
FLOOKUP (globals s) global=Some(ValWord ptr) ->
lookup_code (code s) name []=Some(pc,(ls,sh)) ->
evaluate(pc,set_locals ls (dec_clock s))=(Some(panSem.Return v),t) ->
globals t=globals s /\ code t=code s /\ v=ValWord ptr.
Proof.
intros Fn G L E;unfold lookup_code in L;rewrite Fn in L;destruct (_ && _)%bool in L;[|discriminate L];injection L as <- <- <-.
rewrite evaluate_eqn in E;cbn [evaluate_body eval lookup_kvar set_locals globals dec_clock set_clock] in E;rewrite G in E.
destruct (_<=?_) in E;[injection E as <- <-;auto|discriminate E].
Qed.
Theorem frame_new_record {F} (s t:state 64 F) fp sp ret :
code s=guest_table ->
FLOOKUP (globals s) (strlit "frame_mem_ptr")=Some(ValWord fp) ->
FLOOKUP (globals s) (strlit "scratch_ptr")=Some(ValWord sp) ->
scratchStart<=w2n fp -> w2n fp<=w2n sp -> w2n sp<=scratchEnd ->
evaluate(function_body guestFn_frame_new,s)=(Some(panSem.Return ret),t) ->
exists child,ret=ValWord child /\ frame_record child /\ w2n child+280<=w2n sp.
Proof.
intros C Fp Sp Low Order Hi E.
assert (SM:FLOOKUP guest_table (strlit "scratch_mark")=Some([],(panLang.Return(Var Global(strlit "scratch_ptr")),One))) by (vm_compute;reflexivity).
assert (FM:FLOOKUP guest_table (strlit "frame_mem_mark")=Some([],(panLang.Return(Var Global(strlit "frame_mem_ptr")),One))) by (vm_compute;reflexivity).
destruct (scoped_call _ _ _ _ _ _ _ _ (or_intror(ex_intro _ ret eq_refl)) E) as
(vs & pc & ls & sh & m & u & last & Args & Look & M & Tail & _).
injection Args as <-;rewrite <-C in SM.
destruct (mark_binding_return _ _ _ _ _ _ _ _ _ SM Sp Look M) as (Gu & Cu & ->).
destruct (scoped_call _ _ _ _ _ _ _ _ (or_intror(ex_intro _ ret eq_refl)) Tail) as
(vs & pc' & ls' & sh' & m & v & last' & Args & Look' & M' & Tail' & _).
injection Args as <-.

rewrite <-C,<-Cu in FM;rewrite <-Gu in Fp.
destruct (mark_binding_return _ _ _ _ _ _ _ _ _ FM Fp Look' M') as (Gv & Cv & ->).
destruct (scoped_call _ _ _ _ _ _ _ _ (or_intror(ex_intro _ ret eq_refl)) Tail') as
(vs & pc'' & ls'' & sh'' & e & z & last'' & Args & Look'' & Alloc & Rest & _).
injection Args as <-.
unfold lookup_code in Look'';change (code (set_var _ _ _)) with (code v) in Look'';rewrite Cv,Cu,C,scratch_lookup_sized in Look''.
destruct (_ && _)%bool in Look'';[|discriminate Look''];injection Look'' as <- <- <-.
apply (scratch_sized_return (n2w 280) _ _ _) in Alloc;[|exact (eq_trans Cv (eq_trans Cu C))|reflexivity].
destruct Alloc as (p & low & S0 & F0 & Above & Room & -> & _).
cbn [set_var set_locals globals dec_clock set_clock] in S0,F0;rewrite Gv,Gu in S0;rewrite Gv in F0;rewrite Sp in S0;rewrite Fp in F0;injection S0 as <-;injection F0 as <-.
specialize (Room Order);change (w2n(scratch_base (n2w 280) sp)+280<=w2n sp) in Room.
exists (scratch_base (n2w 280) sp);split.
- eapply (returns_binding_sound _ _ frame_constructor_returns_allocation);[|exact Rest].
unfold has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
- split;[|exact Room];split;[lia|split;[lia|]].
unfold scratch_base;change (n2w 0-n2w 8:word 64)%w with ((UINT_MAXw:word 64) << 3)%w;rewrite <-align_bitwise_and;apply aligned_align.
Qed.


Lemma frame_gas_slot_access {F} (s:state 64 F) parent :
mapped s -> frame_record parent ->
forall i,List.In i [64;72;192] -> memaddrs s (parent+n2w i)%w.
Proof.
intros [_ D] (Low & Hi & Al) i I;rewrite D.
assert (Bounds:i<=192 /\ i mod 8=0) by (destruct I as [<-|[<-|[<-|[]]]];split;vm_compute;congruence).
change (2952790016<=w2n parent) in Low;change (w2n parent+280<=2965299200) in Hi.
apply aligned_iff in Al;change (w2n parent mod 8=0) in Al.
pose proof (frame_slot_offset parent i ltac:(change (dimword 64) with 18446744073709551616;lia)) as Addr.
unfold ordinaryDomain;apply pan_globalsProof.in_addresses;exists ((w2n parent+i-sourceBase)/8);split.
- change ((parent+n2w i)%w=(n2w sourceBase+n2w ((w2n parent+i-sourceBase)/8)*n2w 8)%w).
rewrite word_mul_n2w,word_add_n2w;rewrite <-(n2w_w2n (parent+n2w i)%w) at 1;rewrite Addr;f_equal;unfold sourceBase;lia.
- change ((w2n parent+i-2701131776)/8<3888119741);lia.
Qed.

Definition frame_open_tail:=match function_body guestFn_frame_open with
| Dec _ _ _ (DecCall _ _ _ _ tail)=>tail | _=>panLang.Skip end.
Example checked_open_return:returns_binding (strlit "child") frame_open_tail=true.
Proof. vm_compute;reflexivity. Qed.
Theorem frame_open_separation {F} (s t:state 64 F) parent fp sp ret :
code s=guest_table -> FLOOKUP (globals s) (strlit "ev")=Some(ValWord parent) ->
FLOOKUP (globals s) (strlit "frame_mem_ptr")=Some(ValWord fp) ->
FLOOKUP (globals s) (strlit "scratch_ptr")=Some(ValWord sp) ->
scratchStart<=w2n fp -> w2n fp<=w2n sp -> w2n sp<=w2n parent ->
frame_record parent -> evaluate(function_body guestFn_frame_open,s)=(Some(panSem.Return ret),t) ->
exists child,ret=ValWord child /\ frame_record child /\ w2n child+280<=w2n sp /\ separate_child parent child.
Proof.
intros C Ev Fp Sp Low Order Live Parent E.
destruct (returned_decl _ _ _ _ _ _ _ E) as (pv & last & P & Body & _).
change (FLOOKUP (globals s) (strlit "ev")=Some pv) in P;rewrite Ev in P;injection P as <-.
destruct (scoped_call _ _ _ _ _ _ _ _ (or_intror(ex_intro _ ret eq_refl)) Body)
as (vs & p & ls & sh & value & u & z & Args & Look & New & Tail & _).
assert (Fn:FLOOKUP guest_table (strlit "frame_new")=Some([(strlit "msg",One)],(function_body guestFn_frame_new,One))) by (vm_compute;reflexivity).
unfold lookup_code in Look;cbn [set_var set_locals code] in Look;rewrite C,Fn in Look;destruct (_ && _)%bool in Look;[|discriminate Look];injection Look as <- <- <-.
assert (Hi:w2n sp<=scratchEnd) by (destruct Parent as (_ & Cap & _);lia).
lazymatch type of New with evaluate(_,?st)=_=>set (entry:=st) in New end.
destruct (frame_new_record entry u fp sp value C Fp Sp Low Order Hi New) as (child & -> & Record & Gap).
exists child;split.
- eapply (returns_binding_sound _ _ checked_open_return);[|exact Tail];unfold has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
- split;[exact Record|split;[exact Gap|apply records_separate;try assumption;lia]].
Qed.
End Qz136.

Module Qz137.
Import Base.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzb Qzd Qzf Qz128 Qzb0 Qz99.
Import Qz136.
Open Scope N_scope.

(** Declarations and call bindings propagate only the continuation's return.
    A loop may return a value from any iteration. *)
Fixpoint all_returns (test:exp 64->bool) (p:prog 64) :=
match p with
| panLang.Return e=>test e
| Dec _ _ _ b|DecCall _ _ _ _ b|While _ b=>all_returns test b
| If _ a b|Seq a b=>all_returns test a && all_returns test b
| Assign _ _ _|Store _ _|Call (Some(_,None)) _ _|Raise _ _|Skip=>true
| _=>false end.
Definition return_spec {F} (post:panSem.v 64->Prop) (p:prog 64) :=
forall (s t:state 64 F) v,evaluate(p,s)=(Some(panSem.Return v),t) -> post v.
Lemma while_return_spec {F} post g b : @return_spec F post b -> @return_spec F post (While g b).
Proof.
intros Body st;remember (clock st) as fuel;revert st Heqfuel.
induction fuel as [fuel IH] using (well_founded_induction N.lt_wf_0).
intros s -> t v E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite fix_clock_evaluate in E.
destruct (eval s g) as [[[w]| | ]|];try discriminate E;destruct (negb _);[|discriminate E].
destruct (clock s=?0) eqn:Z;[discriminate E|apply N.eqb_neq in Z].
destruct (evaluate(b,dec_clock s)) as [r u] eqn:B.
pose proof (evaluate_clock _ _ _ _ B) as K;cbn [clock dec_clock set_clock] in K.
destruct r as [[]|];try discriminate E;
first [exact (IH (clock u) ltac:(lia) u eq_refl t v E)|injection E as -> ->;eapply Body;exact B].
Qed.
Lemma all_returns_sound {F} test post :
(forall e,test e=true -> forall (s:state 64 F) v,eval s e=Some v -> post v) ->
forall p,all_returns test p=true -> @return_spec F post p.
Proof.
intros Good p;induction p;cbn [all_returns];intros Q;try discriminate Q;
try solve [apply while_return_spec,IHp,Q].
all:intros st t ret E.
- rewrite evaluate_eqn in E;discriminate.
- destruct (returned_decl _ _ _ _ _ _ _ E) as (val & u & _ & Body & _);eapply IHp; eassumption.
- rewrite evaluate_eqn in E;cbn [evaluate_body] in E;destruct (eval _ _) in E;try discriminate;destruct (is_valid_value _ _ _ _) in E;discriminate.
- exfalso;exact (frame_statement_exit (Store _ _) eq_refl _ _ _ E).
- apply Bool.andb_true_iff in Q as [A B];rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite fix_clock_evaluate in E.
destruct (evaluate(p1,st)) as [[r|] u] eqn:L;[injection E as -> ->;eapply IHp1|eapply IHp2];eassumption.
- apply Bool.andb_true_iff in Q as [A B];rewrite evaluate_eqn in E;cbn [evaluate_body] in E.
destruct (eval st e) as [[[w]| | ]|];try discriminate;destruct (negb _) in E;[eapply IHp1|eapply IHp2];eassumption.
- destruct o as [[dest [handler|]]|];try discriminate Q;exfalso;exact (frame_statement_exit (Call (Some(dest,None)) _ _) eq_refl _ _ _ E).
- destruct (returned_bind_state _ _ _ _ _ _ _ _ E) as (vs & pc & ls & sh & val & z & u & _ & _ & _ & Body & _);eapply IHp;eassumption.
- rewrite evaluate_eqn in E;cbn [evaluate_body] in E;destruct (FLOOKUP _ _),(eval st e);try discriminate;destruct (_ && _)%bool;discriminate.
- apply (Good _ Q st);apply returned_expression in E;exact E.
Qed.

Definition zero_middle e :=
match e:exp 64 with panLang.RStruct [_;Const w;_]=>bool_decide(w=n2w 0) | _=>false end.
Theorem intrinsic_state_zero {F} : @return_spec F
(fun v=>exists a b,v=panSem.RStruct [a;ValWord(n2w 0);b]) (function_body guestFn_calculate_intrinsic_cost).
Proof.
eapply (all_returns_sound zero_middle);[|reflexivity].
intros e Q s v E;destruct e;try discriminate Q.
destruct l as [|a l];[discriminate|];destruct l as [|m l];[discriminate|].
destruct m;try discriminate Q.
destruct l as [|b [|c rest]];try discriminate Q.
cbn [zero_middle] in Q;apply bool_decide_spec in Q;subst.
cbn [eval extra.OPT_MMAP] in E;destruct (eval s a),(eval s b);try discriminate;injection E as <-;eauto.
Qed.

Import Qzc4 Qz98 Qza8 Qz101 Qzed Qza2 Qza1.
Definition intrinsic_reads := fold_left read_grant (map strlit
["count_tokens_in_data";"u256_is_zero";"memeq";"calculate_intrinsic_cost"]) no_reads.
Lemma intrinsic_reads_sound {F} : @preserves_call F (strlit "calculate_intrinsic_cost").
Proof.
assert (Env:@read_env F intrinsic_reads) by
(exact (fold_property read_grant (@read_env F) (@read_grant_sound F) _ _ (@no_reads_sound F))).
apply Env;vm_compute;reflexivity.
Qed.
Lemma optional_guard {F} test g tag arg q (s t:state 64 F) v :
evaluate(Seq (If test (If g (Raise tag arg) Skip) Skip) q,s)=(Some(panSem.Return v),t) ->
evaluate(q,s)=(Some(panSem.Return v),t).
Proof.
rewrite evaluate_eqn;cbn [evaluate_body];rewrite fix_clock_evaluate,(evaluate_eqn (If test _ _));
cbn [evaluate_body];destruct (eval s test) as [[[x]| | ]|];try discriminate.
destruct (negb _);[|rewrite (evaluate_eqn Skip);auto].
rewrite (evaluate_eqn (If g _ _));cbn [evaluate_body];destruct (eval s g) as [[[y]| | ]|];try discriminate.
destruct (negb _);[|rewrite (evaluate_eqn Skip);auto].
rewrite (evaluate_eqn (Raise _ _));cbn [evaluate_body];destruct (FLOOKUP _ _),(eval s arg);try discriminate;destruct (_ && _)%bool;discriminate.
Qed.

Definition intrinsic_tuple (regular floor:word 64) :=
panSem.RStruct [ValWord regular;ValWord(n2w 0);ValWord floor].
Theorem validate_gas_terms {F} (s t:state 64 F) ret :
code s=guest_table ->
evaluate(function_body guestFn_validate_transaction,s)=(Some(panSem.Return ret),t) ->
exists gas regular floor,
eval s (panLang.Load One (increment (strlit "tx") (n2w 144)))=Some(ValWord gas) /\
ret=intrinsic_tuple regular floor /\ w2n gas<=4294967295 /\
w2n regular<=N.min (w2n gas) 16777216 /\ w2n floor<=N.min (w2n gas) 16777216.
Proof.
intros C E.
destruct (returned_bind_state _ _ _ _ _ _ _ _ E) as (args & p & ls & sh & ic & z & last & _ & L & Call & Body & _).
assert (D:FLOOKUP guest_table (strlit "calculate_intrinsic_cost")=Some
([(strlit "tx",One);(strlit "sender",One)],(function_body guestFn_calculate_intrinsic_cost,Comb[One;One;One])))
by (vm_compute;reflexivity).
rewrite C in L;pose proof (intrinsic_reads_sound _ _ _ _ L (set_locals ls (dec_clock s)) _ _ C Call) as Frame;
unfold memory_globals in Frame;injection Frame as M _.
pose proof (proj1 (evaluate_invariants _ _ _ _ Call)) as Dom.
unfold lookup_code in L;rewrite D in L;destruct (_ && _)%bool in L;[injection L as <- _ <-|discriminate L].
destruct (intrinsic_state_zero _ _ _ Call) as (a & b & ->).
destruct (returned_decl _ _ _ _ _ _ _ Body) as (gv & last1 & Read & Guards & _).
destruct (after_raise_guard _ _ _ _ _ _ _ Guards) as (Gas & I).
destruct (after_raise_guard _ _ _ _ _ _ _ I) as (Intrinsic & J).
destruct (after_raise_guard _ _ _ _ _ _ _ J) as (Floor & K).
apply optional_guard in K.
destruct (after_raise_guard _ _ _ _ _ _ _ K) as (LimitI & K1).
destruct (after_raise_guard _ _ _ _ _ _ _ K1) as (LimitF & K2).
destruct (cmp_lower_false _ _ _ Gas) as (maxgas & gas & [= <-] & G & Bg).
destruct (cmp_lower_false _ _ _ LimitI) as (mi & regular & [= <-] & Reg & Br).
destruct (cmp_lower_false _ _ _ LimitF) as (mf & floor & [= <-] & Fl & Bf).
cbn [eval set_var set_locals locals] in G,Reg,Fl;rewrite !FLOOKUP_UPDATE in G,Reg,Fl.
injection G as ->;injection Reg as ->;injection Fl as ->.
destruct (cmp_lower_false _ _ _ Intrinsic) as (g1 & sum & G1 & Sum & SI).
destruct (cmp_lower_false _ _ _ Floor) as (g2 & fl & G2 & F2 & FI).
cbn [eval extra.OPT_MMAP set_var set_locals locals] in G1,Sum,G2,F2;
rewrite !FLOOKUP_UPDATE in G1,Sum,G2,F2;injection G1 as <-;injection G2 as <-;injection F2 as <-.
change (Some(ValWord(regular+(n2w 0+n2w 0))%w)=Some(ValWord sum)) in Sum.
rewrite !(proj1 WORD_ADD_0) in Sum;injection Sum as <-.
destruct (returned_decl _ _ _ _ _ _ _ K2) as (nonce & u & _ & N & _).
destruct (returned_bind_state _ _ _ _ _ _ _ _ N) as (vs & pc & lc & rt & fits & uz & endst & _ & _ & _ & Checks & _).
destruct (after_raise_guard _ _ _ _ _ _ _ Checks) as (_ & N1).
destruct (after_raise_guard _ _ _ _ _ _ _ N1) as (_ & End).
apply returned_expression in End;cbn [eval locals set_var set_locals] in End;rewrite !FLOOKUP_UPDATE in End;injection End as <-.
exists gas,regular,floor;split.
{ unfold increment;cbn [eval extra.OPT_MMAP set_var set_locals locals memory memaddrs structs mem_load mem_load_f is_wf_shape] in Read|-*.
rewrite FLOOKUP_UPDATE in Read;change (memaddrs z=memaddrs s) in Dom;rewrite Dom,M in Read;exact Read. }
change (w2n gas<=4294967295) in Bg;change (w2n regular<=16777216) in Br;change (w2n floor<=16777216) in Bf.
split;[reflexivity|lia].
Qed.
End Qz137.

Module Qz138.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map alist.
Import list.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import ffi.
Import Ast HostMemory GasLimit.
Import Parameters SourceSemantics.
Import Qz11a Qz121 Qz19 Qz120 Qzb Qz99 Qzc7 Qz137 Qzbf Qz9b Qzd Qzf Qzb0.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz22.
Definition copy_limit:N:=inputEnd-(inputStart+16).
Lemma copy_edge_unmapped:~sharedDomain(n2w inputEnd).
Proof. intros [_ [A|B]];change(1073741824<=1207959552<1207959552) in A || change(2688614400<=1207959552<outputEnd) in B;lia. Qed.
Lemma copy_at_edge_fails {F} (s t:state 64 F):
sh_memaddrs s=sharedDomain ->has_word s(strlit "i")(n2w copy_limit) ->
evaluate(copy_step,s)<>(None,t).
Proof.
intros Domain I E;destruct(seq_done _ _ _ _ E) as (u & Read & _).
rewrite evaluate_eqn in Read;cbn [evaluate_body eval extra.OPT_MMAP lookup_kvar] in Read;rewrite I in Read.
destruct(FLOOKUP(locals s)(strlit "w")) as [[[w]| |]|];try discriminate Read.
change(sh_mem_load Local(strlit "w")(n2w inputEnd) 0 s=(None,u)) in Read.
unfold sh_mem_load in Read;cbn [N.eqb] in Read;destruct(classical_dec _) as [In|];[|discriminate Read].
apply copy_edge_unmapped;rewrite <-Domain;exact In.
Qed.
Theorem completed_copy_fits {F} (s t:state 64 F) len:
sh_memaddrs s=sharedDomain ->has_word s(strlit "len")len ->has_word s(strlit "i")(n2w 0) ->
evaluate(While copy_guard copy_step,s)=(None,t) ->w2n len<=copy_limit.
Proof.
intros D L I Run;destruct(N.le_gt_cases (w2n len) copy_limit) as [Fit|Big];[exact Fit|exfalso].
assert(Impossible:forall fuel k (a b:state 64 F),clock a=fuel ->k mod 8=0 ->k<=copy_limit ->
sh_memaddrs a=sharedDomain ->has_word a(strlit "len")len ->has_word a(strlit "i")(n2w k) ->
evaluate(While copy_guard copy_step,a)<>(None,b)).
{ intro fuel;induction fuel as [fuel IH] using(well_founded_induction N.lt_wf_0).
intros k a b <- Al Range Dom Len Id Loop.
assert(Small:k<dimword 64) by (change(k<=134217712) in Range;change(k<18446744073709551616);lia).
assert(Lw:has_word a(strlit "len")(n2w(w2n len))) by (rewrite n2w_w2n;exact Len).
rewrite evaluate_eqn in Loop;cbn [evaluate_body] in Loop;rewrite fix_clock_evaluate,
(copy_guard_test _ _ _ Id Lw Small (w2n_lt len)) in Loop.
destruct(N.ltb_spec k (w2n len));[|lia];change(negb(bool_decide(n2w 1=n2w 0:>word 64))) with true in Loop.
destruct(clock a=?0) eqn:F0;[discriminate Loop|apply N.eqb_neq in F0].
destruct(evaluate(copy_step,dec_clock a)) as [[r|] mid] eqn:Step.
- destruct r;try discriminate Loop;[exact(copy_step_no_break _ _ Step)|].
pose proof(counter_effect_sound (strlit "i") copy_step 8 eq_refl (dec_clock a) _ Id) as P;rewrite Step in P;exact P.
- destruct(N.eq_dec k copy_limit) as [->|Ne];[exact(copy_at_edge_fails (dec_clock a) mid Dom Id Step)|].
pose proof(counter_effect_sound (strlit "i") copy_step 8 eq_refl (dec_clock a) _ Id) as Next.
pose proof(counter_effect_sound (strlit "len") copy_step 0 eq_refl (dec_clock a) _ Len) as Same.
rewrite Step,word_add_n2w in Next;rewrite Step,(proj1 WORD_ADD_0) in Same.
pose proof(evaluate_clock _ _ _ _ Step) as Fuel;cbn [dec_clock set_clock clock] in Fuel.
destruct(evaluate_invariants _ _ _ _ Step) as (_ & Sh & _).
refine(IH (clock mid) ltac:(lia) (k+8) mid b eq_refl ltac:(lia) _ (eq_trans Sh Dom) Same Next Loop).
change(k<=134217712) in Range;change(k<>134217712) in Ne;change(k+8<=134217712);lia. }
exact(Impossible (clock s) 0 s t eq_refl eq_refl (N.le_0_l _) D L I Run).
Qed.
End Qz138.

Module Qz139.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map alist.
Import list.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import ffi.
Import Ast HostMemory GasLimit.
Import Parameters SourceSemantics.
Import Qz138 Qz11a Qz121 Qz19 Qz120 Qzb Qz99 Qzc7 Qz137 Qzbf Qz9b Qzd Qzf Qzb0.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Lemma shared_read_no_return {F} vk key e (s t:state 64 F) ret:
evaluate(ShMemLoad OpW vk key e,s)<>(Some(panSem.Return ret),t).
Proof.
rewrite evaluate_eqn;cbn [evaluate_body].
destruct(eval s e) as [[[addr]| |]|];try discriminate.
destruct(lookup_kvar vk key s) as [[[w]| |]|];try discriminate.
unfold sh_mem_load;cbn [nb_op N.eqb];destruct(classical_dec _);[destruct(call_FFI _ _ _ _)|];discriminate.
Qed.
Lemma copy_step_no_return {F} (s t:state 64 F) ret:evaluate(copy_step,s)<>(Some(panSem.Return ret),t).
Proof.
intro E;destruct(seq_return_after _ _ s t ret (shared_read_no_return _ _ _) E) as (z & _ & Tail).
lazymatch type of Tail with evaluate(?p,_)=_=>exact(ordinary_code_sound p eq_refl z t _ Tail) end.
Qed.
Definition guest_input_length (input:InputBlob):=w2n(n2w(LENGTH input):word64).
Lemma input_tail_result input base (s t:state 64 HostMemory) ret:
aligned 3 base=true ->
has_word s(strlit "len")(n2w(LENGTH input)) ->has_word s(strlit "p")base ->
ffi_state_oracle(panSem.ffi s)=sourceOracle ->ffi_state_ffi_state(panSem.ffi s)=guestHostMemory input ->
sh_memaddrs s=sharedDomain ->evaluate(copy_tail,s)=(Some(panSem.Return ret),t) ->
ret=panSem.RStruct[ValWord base;ValWord(n2w(LENGTH input))] /\guest_input_length input<=copy_limit /\ copied_input_words t base input (guest_input_length input).
Proof.
intros Al Len Ptr Oracle Host Domain E.
destruct(returned_decl _ _ _ _ _ _ _ E) as (i & ti & [= <-] & Ei & ->).
destruct(returned_decl _ _ _ _ _ _ _ Ei) as (w & tw & [= <-] & Ew & ->).
lazymatch type of Ew with evaluate(_,?a)=_=>set(entry:=a) in * end.
assert(No:@return_spec HostMemory (fun _=>False) (While copy_guard copy_step)) by (apply while_return_spec;exact copy_step_no_return).
destruct(seq_return_after (While copy_guard copy_step) copy_ret entry tw ret No Ew) as (z & Loop & End).
assert(I:has_word entry(strlit "i")(n2w 0) /\has_word entry(strlit "w")(n2w 0) /\
has_word entry(strlit "len")(n2w(LENGTH input)) /\has_word entry(strlit "p")base).
{ unfold entry,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;repeat split;auto. }
destruct I as (I & W & L & P).
pose proof(completed_copy_fits entry z _ Domain L I Loop) as Fit.
assert(Cap:inputStart+16+guest_input_length input<=inputEnd) by (change(guest_input_length input<=134217712) in Fit;change(1073741840+guest_input_length input<=1207959552);lia).
assert(Length:has_word entry(strlit "len")(n2w(guest_input_length input))) by (unfold guest_input_length;rewrite n2w_w2n;exact L).
destruct(completed_copy_state input base _ entry z Al Cap 0 _ eq_refl ltac:(lia) I Length P W Oracle Host Domain ltac:(intros j _ J;lia) Loop) as (Pz & Lz & Copy).
rewrite evaluate_eqn in End;cbn [evaluate_body copy_ret copy_tail blob function_body guestFn_input_blob body eval extra.OPT_MMAP] in End.
unfold guest_input_length in Lz;rewrite n2w_w2n in Lz;rewrite Pz,Lz in End;cbn [option.OPTION_BIND Basics.compose] in End;destruct(_<=?_) in End;[injection End as <- <-|discriminate End].
split;[reflexivity|split;assumption].
Qed.
Lemma alloc_return_ffi {F} (s t:state 64 F) ret:
code s=guest_table ->evaluate(function_body guestFn_alloc,s)=(Some(panSem.Return ret),t) ->panSem.ffi t=panSem.ffi s.
Proof.
intros C E;destruct(returned_decl _ _ _ _ _ _ _ E) as (p & u & _ & A & ->).
apply after_trap_guard in A;[destruct A as [_ D]|exact C].
destruct(returned_decl _ _ _ _ _ _ _ D) as (q & last & _ & B & ->).
apply after_trap_guard in B;[destruct B as [_ End]|exact C].
rewrite evaluate_eqn in End;cbn [evaluate_body] in End;rewrite fix_clock_evaluate in End.
rewrite(evaluate_eqn(Assign _ _ _)) in End;cbn [evaluate_body] in End;destruct(eval _ _) in End;[|discriminate End].
destruct(is_valid_value _ _ _ _) in End;[|discriminate End];rewrite evaluate_eqn in End;cbn [evaluate_body] in End.
destruct(eval _ _) in End;[|discriminate End];destruct(_<=?_) in End;[injection End as _ <-;reflexivity|discriminate End].
Qed.

Lemma length_domain:sharedDomain(n2w(inputStart+8)).
Proof. split;[reflexivity|left;change(1073741824<=1073741832<1207959552);lia]. Qed.
Theorem returned_input_blob input base (s t:state 64 HostMemory) ret:
code s=guest_table ->FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord base) ->
aligned 3 base=true ->
ffi_state_oracle(panSem.ffi s)=sourceOracle ->ffi_state_ffi_state(panSem.ffi s)=guestHostMemory input ->
sh_memaddrs s=sharedDomain ->evaluate(blob,s)=(Some(panSem.Return ret),t) ->
ret=panSem.RStruct[ValWord base;ValWord(n2w(LENGTH input))] /\ guest_input_length input<=copy_limit /\ copied_input_words t base input (guest_input_length input).
Proof.
intros C Hp Align Oracle Host Domain E.
destruct(returned_decl _ _ _ _ _ _ _ E) as (len & fin & [= <-] & Main & ->).
lazymatch type of Main with evaluate(_,?a)=_=>set(start:=a) in * end.
destruct(seq_return_after _ _ start fin ret (shared_read_no_return _ _ _) Main) as (u & LengthRead & Guard).
assert(D:sh_memaddrs start (n2w(inputStart+8))) by (change(sh_memaddrs s(n2w(inputStart+8)));rewrite Domain;exact length_domain).
destruct(host_length_load input Local (strlit "len") start Oracle Host D) as (read & Read & ->).
rewrite evaluate_eqn in LengthRead;cbn [evaluate_body eval lookup_kvar] in LengthRead.
assert(Z:has_word start(strlit "len")(n2w 0)) by (unfold start,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
rewrite Z in LengthRead;change(sh_mem_load Local (strlit "len") (n2w(inputStart+8)) 0 start=(None,u)) in LengthRead;rewrite Read in LengthRead;injection LengthRead as <-.
lazymatch type of Guard with evaluate(_,?a)=_=>set(after:=a) in * end.
apply after_trap_guard in Guard;[destruct Guard as [_ Bind]|exact C].
destruct(returned_bind_state _ _ _ _ _ _ _ _ Bind) as (vs & pc & ls & sh & val & mid & last & Args & L & Run & Tail & ->).
assert(Len:has_word after(strlit "len")(n2w(LENGTH input))) by (unfold after,has_word;cbn [set_ffi set_kvar set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
change(extra.OPT_MMAP(eval after)[increment(strlit "len")(n2w 8)]=Some vs) in Args;cbn [extra.OPT_MMAP] in Args;rewrite(increment_eval after _ _ (n2w 8) Len) in Args;injection Args as <-.
unfold lookup_code in L;rewrite (C:code after=guest_table),alloc_lookup_fields in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Run with evaluate(_,?a)=_=>set(entry:=a) in * end.
assert(Narg:has_word entry(strlit "n")(n2w(LENGTH input)+n2w 8)%w) by (unfold entry,has_word;cbn [set_locals locals ZIP MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
destruct(heap_alloc_return entry mid _ _ C Narg Run) as (p & At & _ & _ & -> & _).
change(FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord p)) in At;rewrite Hp in At;injection At as <-.
pose proof(alloc_return_ffi entry mid _ C Run) as Ffi.
destruct(evaluate_invariants _ _ _ _ Run) as (_ & Shared & _).
lazymatch type of Tail with evaluate(_,?a)=_=>set(cont:=a) in * end.
refine(input_tail_result input base cont last ret Align _ _ _ _ _ Tail).
- unfold cont,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Len.
- unfold cont,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
- change(panSem.ffi cont) with (panSem.ffi mid);rewrite Ffi;reflexivity.
- change(panSem.ffi cont) with (panSem.ffi mid);rewrite Ffi;reflexivity.
- change(sh_memaddrs cont) with (sh_memaddrs mid);rewrite Shared;exact Domain.
Qed.

Import Qz11e Qz11d.
Corollary returned_input_bytes input base (s t:state 64 HostMemory) ret:
code s=guest_table ->FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord base) ->
aligned 3 base=true ->be s=false ->ffi_state_oracle(panSem.ffi s)=sourceOracle ->
ffi_state_ffi_state(panSem.ffi s)=guestHostMemory input ->sh_memaddrs s=sharedDomain ->
evaluate(blob,s)=(Some(panSem.Return ret),t) ->
ret=panSem.RStruct[ValWord base;ValWord(n2w(LENGTH input))] /\input_window t base input 0 (guest_input_length input).
Proof.
intros C Hp Al BE Oracle Host Dom Run;destruct(returned_input_blob input base s t ret C Hp Al Oracle Host Dom Run) as (Result & Size & Words).
assert(Cap:inputStart+16+guest_input_length input<=inputEnd) by (change(guest_input_length input<=134217712) in Size;change(1073741840+guest_input_length input<=1207959552);lia).
destruct(evaluate_invariants _ _ _ _ Run) as (_ & _ & Endian & _).
pose proof(copied_words_cover_input t base input _ Words (eq_trans Endian BE) Cap) as Bytes.
split;[exact Result|intros k K;rewrite Bytes by exact K;apply host_input_byte_at;lia].
Qed.
End Qz139.

Module Qz13a.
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
Import Qzd Qzf Qzb Qz14 Qz20 Qz1e Qz7b Qz7c Qz22 Qz11 Qz13 Qze Qz1f.
Import asm.
Import panLang.
Open Scope N_scope.

Import Qzee Qz77 Qz25 Qz71 Qz73 Qz8d Qz84 Qzed.

Import Qz122 Qzf6 Qz127 Qz117 Qz116 Qz6f Qzeb Qzfc.
Import Qz99 Qzb0 Qza8 Qzc4 Qz9c.
Import Qz9d Qzb4.
Import Qz129.
Local Opaque evaluate.

Lemma copy_slot_other {F} (s t:state 64 F) a p addr :
eval s a=Some(ValWord addr) -> evaluate(Store a (panLang.Load One p),s)=(None,t) ->
forall x,x<>addr -> memory t x=memory s x.
Proof.
intros A E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite A in E.
cbn [eval] in E;destruct (eval s p) as [[[src]|fs|nm fs]|];try discriminate E.
unfold mem_load in E;cbn [mem_load_f] in E;destruct (classical_dec _) in E;try discriminate E.
destruct (is_wf_shape (structs s) One) in E;try discriminate E;cbn [ValWord flatten mem_stores] in E;unfold mem_store in E;destruct (classical_dec _) in E;try discriminate E.
injection E as <-;intros x diff;cbn [memory set_memory];rewrite combin.APPLY_UPDATE_THM;destruct (decide _);congruence.
Qed.
End Qz13a.

Module Qz13b.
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
Definition copy_address k:exp 64:=Op Add ([Var Local(strlit "dst");Var Local(strlit "i")]++
if k=?0 then [] else [Const(n2w k)]).
Lemma copy_address_eval {F} (s:state 64 F) dst x k :
has_word s (strlit "dst") dst -> has_word s (strlit "i") (n2w x) ->
eval s (copy_address k)=Some(ValWord(dst+n2w(x+k))%w).
Proof.
intros D X;unfold copy_address;destruct (N.eqb_spec k 0) as [->|Nz];cbn [eval extra.OPT_MMAP app];rewrite D,X.
- change (Some(ValWord(dst+(n2w x+n2w 0))%w)=Some(ValWord(dst+n2w(x+0))%w));rewrite (proj1 WORD_ADD_0),N.add_0_r;reflexivity.
- change (Some(ValWord(dst+(n2w x+(n2w k+n2w 0)))%w)=Some(ValWord(dst+n2w(x+k))%w));rewrite (proj1 WORD_ADD_0),word_add_n2w;reflexivity.
Qed.
Definition copy_store byte k src:prog 64:=if byte:bool then StoreByte (copy_address k) src else Store (copy_address k) (panLang.Load One src).
Inductive copy_block (d:N):prog 64->Prop:=
| copy_advance:copy_block d (Assign Local (strlit "i") (increment (strlit "i") (n2w d)))
| copy_write byte k src tail:k<d -> copy_block d tail -> copy_block d (Seq(copy_store byte k src) tail).
Lemma copy_block_writes {F} d p:copy_block d p -> forall (s t:state 64 F) dst x size,
has_word s (strlit "dst") dst -> has_word s (strlit "i") (n2w x) -> x+d<=size ->
w2n dst+size<=dimword 64 -> evaluate(p,s)=(None,t) -> unchanged_around_bytes s t (w2n dst) size.
Proof.
induction 1;intros s t dst x size D X Bound Fit E.
- destruct (assignment_state _ _ _ _ E) as (? & _ & ->);intros a R;reflexivity.
- destruct (seq_done _ _ _ _ E) as (u & Put & Tail).
pose proof (copy_address_eval s dst x k D X) as A.
assert (Inside:w2n dst<=w2n(dst+n2w(x+k))%w<w2n dst+size) by (rewrite frame_slot_offset by lia;lia).
assert (Post:locals u=locals s /\ unchanged_around_bytes s u (w2n dst) size).
{ destruct byte;cbn [copy_store] in Put.
- destruct (byte_write_range _ _ _ _ _ _ _ A Inside Put) as (L & _ & O);auto.
- split;[exact(proj1(store_keeps_bindings _ _ _ _ Put))|intros a R].
apply (copy_slot_other _ _ _ _ _ A Put);intros ->;lia. }
destruct Post as (L & O);assert (Du:has_word u (strlit "dst") dst) by (unfold has_word;rewrite L;exact D).
assert (Xu:has_word u (strlit "i") (n2w x)) by (unfold has_word;rewrite L;exact X).
intros a Range;rewrite (IHcopy_block _ _ _ _ _ Du Xu Bound Fit Tail a Range);exact(O a Range).
Qed.
Ltac check_copy_block:=first [apply copy_advance|
lazymatch goal with |-copy_block _ (Seq (StoreByte (Op _ [_;_;Const(n2w ?k)]) _) _)=>apply (copy_write _ true k)
| |-copy_block _ (Seq (StoreByte _ _) _)=>apply (copy_write _ true 0)
| |-copy_block _ (Seq (Store (Op _ [_;_;Const(n2w ?k)]) _) _)=>apply (copy_write _ false k)
| |-copy_block _ (Seq (Store _ _) _)=>apply (copy_write _ false 0) end;[lia|check_copy_block]].
Definition copy_cursor {F} (s:state 64 F) dst size:=exists x,x<=size /\ cursor s (strlit "i") (strlit "n") x size /\ has_word s (strlit "dst") dst.
Definition copy_segment {F} dst size (p:prog 64):=forall s t:state 64 F,copy_cursor s dst size ->
evaluate(p,s)=(None,t) -> copy_cursor t dst size /\ unchanged_around_bytes s t (w2n dst) size.
Lemma copy_loop_segment {F} dst size full d p :
copy_block d p -> store_body p=true -> counter_effect (strlit "i") p=Some d ->
counter_effect (strlit "dst") p=Some 0 -> counter_effect (strlit "n") p=Some 0 ->
0<d -> (full=false -> d=1) -> size+d<dimword 64 -> w2n dst+size<=dimword 64 ->
@copy_segment F dst size (While (chunk_guard (strlit "i") (strlit "n") d full) p).
Proof.
intros Shape Ordinary Step Out Len Pos Unit Fits Cap s t (x & Bound & Cur & D).
remember (size-x) as rem;revert x Heqrem s t Bound Cur D.
induction rem as [rem IH] using (well_founded_induction N.lt_wf_0).
intros x -> s t Bound Cur D E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E.
rewrite (chunk_guard_eval _ _ _ _ full x size Cur Bound Fits Unit) in E.
destruct (N.leb_spec (x+d) size) as [Go|Done].
2:{ injection E as <-;split;[exists x;auto|intros a R;reflexivity]. }
destruct (clock s=?0);[discriminate E|];rewrite fix_clock_evaluate in E.
destruct (evaluate(p,dec_clock s)) as [[r|] u] eqn:B.
{ pose proof (stores_finish p (dec_clock s) Ordinary) as R;rewrite B in R;destruct r;contradiction || discriminate E. }
destruct Cur as [I Narg];pose proof (copy_block_writes d p Shape (dec_clock s) u dst x size D I Go Cap B) as Mem.
pose proof (counter_effect_sound _ _ _ Step (dec_clock s) _ I) as I';rewrite B in I';cbn [effect_post] in I';rewrite word_add_n2w in I'.
pose proof (counter_effect_sound _ _ _ Out (dec_clock s) _ D) as D';rewrite B in D';cbn [effect_post] in D';rewrite (proj1 WORD_ADD_0) in D'.
pose proof (counter_effect_sound _ _ _ Len (dec_clock s) _ Narg) as N';rewrite B in N';cbn [effect_post] in N';rewrite (proj1 WORD_ADD_0) in N'.
destruct (IH (size-(x+d)) ltac:(lia) (x+d) eq_refl u t Go (conj I' N') D' E) as (C & M).
split;[exact C|intros a R;rewrite M by exact R;exact(Mem a R)].
Qed.
Definition cannot_return {F} p:=forall (s t:state 64 F) v,evaluate(p,s)<>(Some(panSem.Return v),t).
Lemma copy_loop_no_return {F} g p:store_body p=true -> @cannot_return F (While g p).
Proof.
intros Shape s t value;remember (clock s) as fuel;revert s Heqfuel;induction fuel as [fuel IH] using (well_founded_induction N.lt_wf_0).
intros s -> E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite fix_clock_evaluate in E.
destruct (eval s g) as [[[w]| | ]|];try discriminate E;destruct (negb _);[|discriminate E].
destruct (clock s=?0) eqn:Z;[discriminate E|apply N.eqb_neq in Z].
destruct (evaluate(p,dec_clock s)) as [[r|] u] eqn:B.
- pose proof (stores_finish p (dec_clock s) Shape) as R;rewrite B in R;destruct r;contradiction || discriminate E.
- pose proof (evaluate_clock _ _ _ _ B) as K;cbn [clock dec_clock set_clock] in K;exact (IH (clock u) ltac:(lia) u eq_refl E).
Qed.
Definition copy_prefix {F} dst size p:=@cannot_return F p /\ @copy_segment F dst size p.
Lemma copy_prefix_seq {F} dst size p q:@copy_prefix F dst size p -> @copy_prefix F dst size q ->
@copy_prefix F dst size (Seq p q).
Proof.
intros (Np & P) (Nq & Q);split.
- intros s t v E;destruct (seq_return_after _ _ _ _ _ Np E) as (u & _ & R);exact(Nq _ _ _ R).
- intros s t C E;destruct (seq_done _ _ _ _ E) as (u & A & B).
destruct (P _ _ C A) as (Cu & O);destruct (Q _ _ Cu B) as (Ct & O');split;[exact Ct|intros a R;rewrite O',O by exact R;reflexivity].
Qed.
Lemma copy_prefix_if {F} dst size e p:@copy_prefix F dst size p -> @copy_prefix F dst size (If e p panLang.Skip).
Proof.
intros (N & P);split.
- intros s t v E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E.
destruct (eval s e) as [[[w]| | ]|];try discriminate E;destruct (negb _);[exact(N _ _ _ E)|rewrite evaluate_eqn in E;discriminate E].
- intros s t C E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E.
destruct (eval s e) as [[[w]| | ]|];try discriminate E;destruct (negb _);[exact(P _ _ C E)|rewrite evaluate_eqn in E;injection E as <-;split;[exact C|intros a R;reflexivity]].
Qed.
Lemma copy_prefix_tail {F} dst size p q:@copy_prefix F dst size p ->
(forall (s t:state 64 F) v,copy_cursor s dst size -> evaluate(q,s)=(Some(panSem.Return v),t) -> unchanged_around_bytes s t (w2n dst) size) ->
forall (s t:state 64 F) v,copy_cursor s dst size -> evaluate(Seq p q,s)=(Some(panSem.Return v),t) -> unchanged_around_bytes s t (w2n dst) size.
Proof.
intros (N & P) Q s t v C E;destruct (seq_return_after _ _ _ _ _ N E) as (u & A & B).
destruct (P _ _ C A) as (Cu & O);intros a R;rewrite (Q _ _ _ Cu B a R);exact(O a R).
Qed.
Lemma copied_range {F} (s t:state 64 F) dst size ret :
has_word s (strlit "dst") dst -> has_word s (strlit "n") (n2w size) ->
size+32<dimword 64 -> w2n dst+size<=dimword 64 ->
evaluate(function_body guestFn_memcpy,s)=(Some(panSem.Return ret),t) ->
unchanged_around_bytes s t (w2n dst) size.
Proof.
intros D Len Fit Room E;destruct (returned_decl _ _ _ _ _ _ _ E) as (zero & last & [= <-] & Run & ->).
set (start:=set_var (strlit "i") (ValWord(n2w 0)) s) in Run.
assert (C:copy_cursor start dst size) by (exists 0;split;[lia|];unfold cursor,start,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto).
change (unchanged_around_bytes start last (w2n dst) size).
eapply (copy_prefix_tail dst size);[| |exact C|exact Run].
2:{ apply copy_prefix_tail;[|apply copy_prefix_tail;[|intros st en v _ R;rewrite (return_zero_state _ _ _ R);intros a H;reflexivity]].
all:split;[apply copy_loop_no_return;reflexivity|].
all:first [apply (copy_loop_segment dst size true 8)|apply (copy_loop_segment dst size false 1)];
[check_copy_block|reflexivity|reflexivity|reflexivity|reflexivity|lia|discriminate || reflexivity|lia|exact Room]. }
apply copy_prefix_if,copy_prefix_seq.
all:split;[apply copy_loop_no_return;reflexivity|].
all:first [apply (copy_loop_segment dst size true 32)|apply (copy_loop_segment dst size true 8)];
[check_copy_block|reflexivity|reflexivity|reflexivity|reflexivity|lia|discriminate|lia|exact Room].
Qed.
End Qz13b.

Module Qz13c.
Import Base.
Import words.
Import string.
Import mlstring.
Import asm.
Import ast.
Import panLang.
Import Ast.
Import Qzd.
Open Scope N_scope.
Definition base32:N:=2^32.
Definition bn_digits:list N:=[3632069959;1008765974;1752287885;2541841041;2172737629;3092268470;3778125865;811880050].
Definition bn_prime :N:=List.fold_right (fun x r=>x+base32*r) 0 bn_digits.
Definition correction_factor:N:=3834012553.


Definition reg (name:string):exp 64:=Var Local(strlit name).
Definition literal n:exp 64:=panLang.Const(n2w n).
Definition low32 x:=Op And [x;literal (base32-1)].
Definition high32 x:=panLang.Shift Lsr x (literal 32).
Definition product32 x y:=Panop Mul [x;y]:exp 64.
Definition assign (name:string) e:=Assign Local(strlit name) e:prog 64.
Definition input_a:=["a0";"a1";"a2";"a3";"a4";"a5";"a6";"a7"].
Definition input_b:=["b0";"b1";"b2";"b3";"b4";"b5";"b6";"b7"].
Definition factors:=["m0";"m1";"m2";"m3";"m4";"m5";"m6";"m7"].
Definition outputs:=["u0";"u1";"u2";"u3";"u4";"u5";"u6"].
Definition digit_name (xs:list string) i:=List.nth i xs "".
Definition add_product x y: list(prog 64):=
[assign "pr" (product32 x y);assign "L" (Op Add [reg "L";low32(reg "pr")]);
assign "H" (Op Add [reg "H";high32(reg "pr")])].
Definition diagonal (col:nat) (eligible:nat->nat->bool) (term:nat->nat->list(prog 64)):=
List.flat_map (fun i=>let j:=(col-i)%nat in if (Nat.leb i col && Nat.ltb j 8 && eligible i j)%bool then term i j else []) (List.seq 0 8).
Definition products_at col:=diagonal col (fun _ _=>true)
(fun i j=>add_product (reg(digit_name input_a i)) (reg(digit_name input_b j))).
Definition corrections_at col:=diagonal col (fun _ j=>negb(Nat.eqb j 0))
(fun i j=>add_product (reg(digit_name factors i)) (literal(List.nth j bn_digits 0))).
Definition finish_low col:=let m:=digit_name factors col in
[assign "dg" (low32(reg "col"));assign m (low32(product32 (reg "dg") (literal correction_factor)));
assign "pr" (product32 (reg m) (literal 3632069959));assign "col2" (Op Add [reg "dg";low32(reg "pr")]);
assign "c" (Op Add [high32(reg "col");reg "H";high32(reg "col2");high32(reg "pr")])].
Definition finish_high col:=
[assign (digit_name outputs (col-8)%nat) (low32(reg "col"));assign "c" (Op Add [high32(reg "col");reg "H"])].
Definition column_code col:=products_at col ++ corrections_at col ++ [assign "col" (Op Add [reg "L";reg "c"])] ++
(if Nat.ltb col 8 then finish_low col else finish_high col) ++ [assign "L" (literal 0);assign "H" (literal 0)].
Fixpoint assignment_tail (p:prog 64):prog 64:=match p with Seq (Assign Local _ _) tail=>assignment_tail tail|_=>p end.
Fixpoint after_inputs (p:prog 64):prog 64:=match p with Dec _ _ _ tail=>after_inputs tail|_=>p end.
Definition accumulator:=after_inputs(function_body guestFn_fq_mul).
Definition output_reduction:=assignment_tail accumulator.
Theorem guest_montgomery_columns :
accumulator=List.fold_right (@Seq 64) output_reduction (List.flat_map column_code (List.seq 0 15)).
Proof. vm_compute;reflexivity. Qed.
End Qz13c.

Module Qz13d.
Import Base.
Import Qz13c.
Import panLang.
Open Scope N_scope.
Definition low_digit x:=x mod base32.
Definition high_digit x:=x/base32.
Definition cancelling_digit x:=low_digit (low_digit x*correction_factor).
Definition correction_product x:=cancelling_digit x*3632069959.
Lemma split_digit x : x=low_digit x+base32*high_digit x.
Proof. unfold low_digit,high_digit;pose proof (N.div_mod x base32 ltac:(discriminate));lia. Qed.
Lemma low_digit_bound x : low_digit x<base32.
Proof. apply N.mod_lt;discriminate. Qed.
Lemma correction_cancels x : low_digit(low_digit x+low_digit(correction_product x))=0.
Proof.
unfold low_digit,correction_product,cancelling_digit,low_digit.
set (d:=x mod base32).
rewrite (N.Div0.mul_mod_idemp_l (d*correction_factor) 3632069959 base32).
rewrite N.Div0.add_mod_idemp_r.
replace (d+d*correction_factor*3632069959) with (d*(1+3632069959*correction_factor)) by ring.
rewrite (N.Div0.mul_mod d (1+3632069959*correction_factor) base32).
change ((1+3632069959*correction_factor) mod base32) with 0;rewrite N.mul_0_r;reflexivity.
Qed.
Definition carry_low l h carry:=
let col:=l+carry in let pr:=correction_product col in
high_digit col+h+high_digit(low_digit col+low_digit pr)+high_digit pr.
Definition carry_high l h carry:=high_digit(l+carry)+h.
Lemma low_column_balance l h carry :
l+base32*h+carry+correction_product(l+carry)=base32*carry_low l h carry.
Proof.
set (col:=l+carry);pose proof (split_digit col);pose proof (split_digit (correction_product col));
pose proof (split_digit (low_digit col+low_digit(correction_product col))) as S.
rewrite correction_cancels in S;unfold carry_low;fold col;unfold base32 in *;lia.
Qed.
Lemma high_column_balance l h carry :
l+base32*h+carry=low_digit(l+carry)+base32*carry_high l h carry.
Proof. pose proof(split_digit(l+carry));unfold carry_high,base32 in *;lia. Qed.
Fixpoint column_parts (products:list N):N*N:=
match products with []=>(0,0)|p::ps=>let '(l,h):=column_parts ps in (low_digit p+l,high_digit p+h) end.
Lemma column_parts_balance ps : let '(l,h):=column_parts ps in
List.fold_right N.add 0 ps=l+base32*h.
Proof.
induction ps as [|p ps IH];[reflexivity|];cbn [column_parts List.fold_right];destruct (column_parts ps) as [l h].
pose proof(split_digit p);unfold base32 in *;lia.
Qed.
Lemma column_parts_bounds ps : List.Forall (fun x=>x<base32*base32) ps ->
let '(l,h):=column_parts ps in let n:=N.of_nat(List.length ps) in l<=n*(base32-1) /\ h<=n*(base32-1).
Proof.
intro H;induction H as [|p ps P _ IH];[split;reflexivity|];cbn [column_parts List.length];destruct (column_parts ps) as [l h].
rewrite Nat2N.inj_succ;destruct IH;pose proof(low_digit_bound p).
assert (high_digit p<base32) by (apply N.div_lt_upper_bound;[discriminate|exact P]).
unfold base32 in *;lia.
Qed.
(** There are at most eight input products and seven old correction products. *)
Lemma carry_register_bounds l h carry :
l<=15*(base32-1) -> h<=15*(base32-1) -> carry<32*base32 ->
let col:=l+carry in let pr:=correction_product col in
col<base32*base32 /\ pr<base32*base32 /\ low_digit col+low_digit pr<base32*base32 /\
carry_low l h carry<32*base32 /\ carry_high l h carry<32*base32.
Proof.
intros L H C col pr.
assert (P:pr<base32*base32).
{ unfold pr,correction_product,cancelling_digit;pose proof(low_digit_bound (low_digit col*correction_factor));unfold base32 in *;lia. }
pose proof(low_digit_bound col) as D;pose proof(low_digit_bound pr) as R.
assert (Col:col<47*base32) by (unfold col,base32 in *;lia).
assert (Ch:high_digit col<47) by (apply N.div_lt_upper_bound;[discriminate|rewrite N.mul_comm;exact Col]).
assert (Ph:high_digit pr<base32) by (apply N.div_lt_upper_bound;[discriminate|exact P]).
assert (Dh:high_digit (low_digit col+low_digit pr)<2) by (apply N.div_lt_upper_bound;[discriminate|unfold base32 in *;lia]).
unfold carry_low,carry_high;fold col pr;unfold base32 in *;repeat split;lia.
Qed.
End Qz13d.

Module Qz13e.
Import Base.
Open Scope N_scope.

(** [m] is the limb modulus and [p] the field prime. If one correction
    leaves the carry unchanged, it moves the residue across the threshold
    that forces a carry or borrow on the following correction. *)
Definition add_phase m p r := if r <? m-p then 1 else 0.
Definition sub_phase p r := if r <? p then 0 else 1.

Lemma add_correction_decreases m p r r' carry debt :
0<p -> p<m -> m<=2*p -> r<m -> r'<m -> carry<=1 -> 0<debt ->
r+p=r'+carry*m ->
2*(debt-carry)+add_phase m p r' < 2*debt+add_phase m p r.
Proof.
intros P M Half R R' C D Eqn.
destruct carry as [|[x|x|]];try lia.
- change (r+p=r'+0) in Eqn;unfold add_phase.
destruct (N.ltb_spec r (m-p)),(N.ltb_spec r' (m-p));lia.
- unfold add_phase;destruct (r <? m-p),(r' <? m-p);lia.
Qed.

Lemma sub_correction_decreases m p r r' borrow excess :
0<p -> p<m -> m<=2*p -> r<m -> r'<m -> borrow<=1 -> 0<excess ->
r+borrow*m=r'+p ->
2*(excess-borrow)+sub_phase p r' < 2*excess+sub_phase p r.
Proof.
intros P M Half R R' B E Eqn.
destruct borrow as [|[x|x|]];try lia.
- change (r+0=r'+p) in Eqn;unfold sub_phase.
destruct (N.ltb_spec r p),(N.ltb_spec r' p);lia.
- unfold sub_phase;destruct (r <? p),(r' <? p);lia.
Qed.

Import words.
Import string.
Import mlstring.
Import Qz131.
Import panSem.
Import Ast.
Import Qz12e Qz12f Qz130 Qz132 Qzd.
Definition p256_limbs : list (word 64) :=
[n2w 18446744073709551615;n2w 4294967295;n2w 0;n2w 18446744069414584321].
Definition p256_modulus:=limbs_value p256_limbs.
Definition quad_modulus:=2^256.
Lemma p256_range : 0<p256_modulus /\ p256_modulus<quad_modulus /\ quad_modulus<=2*p256_modulus.
Proof. vm_compute;intuition congruence. Qed.
Theorem p256_sub_rank {F} (s t:state 64 F) a b c d ret excess :
let xs:=[a;b;c;d] in
holds_limbs s (strlit "a") xs -> holds_limbs s (strlit "b") p256_limbs ->
evaluate(function_body guestFn_u256_sub,s)=(Some(panSem.Return ret),t) ->
0<excess -> exists rs,ret=packed rs /\
let r:=limbs_value xs in let next:=limbs_value rs in
let borrow:=if r <? p256_modulus then 1 else 0 in
2*(excess-borrow)+sub_phase p256_modulus next < 2*excess+sub_phase p256_modulus r.
Proof.
intros xs A B Run E;unfold p256_limbs in B.
destruct (u256_sub_chain s t a b c d _ _ _ _ ret A B Run) as (rs & k & chain & out).
exists rs;split;[exact out|].
destruct (chain_balance _ _ _ _ _ chain ltac:(reflexivity)) as (K & Mod & Bal).
change (limb_modulus rs=quad_modulus) in Mod.
change (limbs_value rs+quad_modulus*w2n k+p256_modulus+1=limbs_value xs+quad_modulus+1) in Bal.
pose proof (limbs_below_modulus rs) as Next;rewrite Mod in Next.
assert (Start:limbs_value xs<quad_modulus) by exact (limbs_below_modulus xs).
destruct p256_range as (P & M & Half).
apply sub_correction_decreases with (m:=quad_modulus);try assumption.
- destruct (_ <? _);lia.
- destruct (N.ltb_spec (limbs_value xs) p256_modulus);destruct (N.eq_dec (w2n k) 0) as [Z|Z];
first [rewrite Z,N.mul_0_r in Bal;lia|assert (One:w2n k=1) by lia;rewrite One,N.mul_1_r in Bal;lia].
Qed.
End Qz13e.

Module Qz13f.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import backend_common.
Import Ast.
Import Qzd Qz12e Qz12f.
Open Scope N_scope.

Import lemmas.
Import asm.
Definition cmp_bit (b:bool):word 64 := if b then n2w 1 else n2w 0.
Definition bit_return (b:bool) : prog 64 :=panLang.Return (panLang.Const(cmp_bit b)).
Definition low_body (a b:exp 64) := Seq (If (Cmp Lower a b) (bit_return true) panLang.Skip) (bit_return false).
Definition high_body (a b:exp 64) rest :=Seq (If (Cmp NotEqual a b) (low_body a b) panLang.Skip) rest.
Local Opaque evaluate.
Lemma low_result {F} (s:state 64 F) a b x y :
eval s a=Some(ValWord x) -> eval s b=Some(ValWord y) ->
evaluate(low_body a b,s)=(Some(panSem.Return(ValWord(cmp_bit (w2n x<?w2n y)))),empty_locals s).
Proof.
intros A B;unfold low_body;rewrite evaluate_eqn;cbn [evaluate_body];rewrite fix_clock_evaluate.
rewrite (evaluate_eqn (If _ _ _));cbn [evaluate_body eval];rewrite A,B.
cbn [ValWord word_cmp];rewrite word_lo_w2n;destruct (w2n x<?w2n y);
cbn [bool_decide negb];unfold bit_return;rewrite ?(evaluate_eqn panLang.Skip),!(evaluate_eqn (panLang.Return _));reflexivity.
Qed.
Lemma high_result {F} (s:state 64 F) a b rest x y :
eval s a=Some(ValWord x) -> eval s b=Some(ValWord y) ->
evaluate(high_body a b rest,s)=if decide(x=y) then evaluate(rest,s)
else (Some(panSem.Return(ValWord(cmp_bit(w2n x<?w2n y)))),empty_locals s).
Proof.
intros A B;unfold high_body;rewrite evaluate_eqn;cbn [evaluate_body];rewrite fix_clock_evaluate.
rewrite (evaluate_eqn (If _ _ _));cbn [evaluate_body eval];rewrite A,B.
cbn [word_cmp ValWord];unfold bool_decide;destruct (decide(x=y));
cbn [bool_decide negb];[rewrite (evaluate_eqn panLang.Skip)|rewrite (low_result _ _ _ _ _ A B)];reflexivity.
Qed.
Definition compare_high (x y:word 64) (low:bool) := if decide(x=y) then low else w2n x<?w2n y.
Lemma compare_row {F} (s:state 64 F) a b rest x y low :
eval s a=Some(ValWord x) -> eval s b=Some(ValWord y) ->
evaluate(rest,s)=(Some(panSem.Return(ValWord(cmp_bit low))),empty_locals s) ->
evaluate(high_body a b rest,s)=(Some(panSem.Return(ValWord(cmp_bit(compare_high x y low)))),empty_locals s).
Proof. intros A B R;rewrite (high_result _ _ _ _ _ _ A B);unfold compare_high;destruct (decide _);assumption || reflexivity. Qed.
Lemma value_snoc xs x : limbs_value (xs++[x])=limbs_value xs+limb_modulus xs*w2n x.
Proof.
induction xs;cbn [List.app limbs_value limb_modulus];[lia|rewrite IHxs;unfold radix;ring].
Qed.
Lemma modulus_length xs ys : List.length xs=List.length ys -> limb_modulus xs=limb_modulus ys.
Proof. revert ys;induction xs;intros [|y ys] L;try discriminate;[reflexivity|cbn [limb_modulus];rewrite (IHxs ys);congruence || now injection L]. Qed.
Lemma snoc_order xs ys x y : List.length xs=List.length ys ->
(limbs_value(xs++[x])<?limbs_value(ys++[y]))=
compare_high x y (limbs_value xs<?limbs_value ys).
Proof.
intro len;rewrite !value_snoc,<- (modulus_length _ _ len).
pose proof (limbs_below_modulus xs) as X;pose proof (limbs_below_modulus ys) as Y.
rewrite <- (modulus_length _ _ len) in Y;unfold compare_high.
destruct (decide(x=y)) as [->|D];[apply Bool.eq_true_iff_eq;rewrite !N.ltb_lt;lia|].
assert (w2n x<>w2n y) by (intro Eq;apply D,word_eq_w2n,Eq).
apply Bool.eq_true_iff_eq;rewrite !N.ltb_lt.
set (m:=limb_modulus xs) in *.
destruct (N.lt_ge_cases (w2n x) (w2n y)).
- assert (Hle:w2n x+1<=w2n y) by lia;pose proof (N.mul_le_mono_l _ _ m Hle);nia.
- assert (Hle:w2n y+1<=w2n x) by lia;pose proof (N.mul_le_mono_l _ _ m Hle);nia.
Qed.

Lemma singleton_order (x y:word 64) :
(limbs_value [x]<?limbs_value [y])=(w2n x<?w2n y).
Proof. cbn [limbs_value];rewrite !N.add_0_r;reflexivity. Qed.
Ltac read_compare_field A B := cbn [eval];rewrite ?A,?B;reflexivity.

Theorem u256_lt_value {F} (s:state 64 F) a0 a1 a2 a3 b0 b1 b2 b3 :
FLOOKUP (locals s) (strlit "a")=Some(panSem.RStruct(List.map ValWord [a0;a1;a2;a3])) ->
FLOOKUP (locals s) (strlit "b")=Some(panSem.RStruct(List.map ValWord [b0;b1;b2;b3])) ->
evaluate(function_body guestFn_u256_lt,s)=
(Some(panSem.Return(ValWord(cmp_bit(limbs_value [a0;a1;a2;a3]<?limbs_value [b0;b1;b2;b3])))),empty_locals s).
Proof.
intros A B;cbn [function_body guestFn_u256_lt body].
pose proof (snoc_order [a0;a1;a2] [b0;b1;b2] a3 b3 eq_refl) as H;cbn [List.app] in H;rewrite H;clear H.
apply compare_row;[read_compare_field A B|read_compare_field A B|].
pose proof (snoc_order [a0;a1] [b0;b1] a2 b2 eq_refl) as H;cbn [List.app] in H;rewrite H;clear H.
apply compare_row;[read_compare_field A B|read_compare_field A B|].
pose proof (snoc_order [a0] [b0] a1 b1 eq_refl) as H;cbn [List.app] in H;rewrite H;clear H.
apply compare_row;[read_compare_field A B|read_compare_field A B|].
rewrite singleton_order;apply low_result;read_compare_field A B.
Qed.

Theorem bls_fp_lt_raw_value {F} (s:state 64 F) a0 a1 a2 a3 a4 a5 b0 b1 b2 b3 b4 b5 :
FLOOKUP (locals s) (strlit "a")=Some(panSem.RStruct(List.map ValWord [a0;a1;a2;a3;a4;a5])) ->
FLOOKUP (locals s) (strlit "b")=Some(panSem.RStruct(List.map ValWord [b0;b1;b2;b3;b4;b5])) ->
evaluate(function_body guestFn_bls_fp_lt_raw,s)=
(Some(panSem.Return(ValWord(cmp_bit(limbs_value [a0;a1;a2;a3;a4;a5]<?limbs_value [b0;b1;b2;b3;b4;b5])))),empty_locals s).
Proof.
intros A B;cbn [function_body guestFn_bls_fp_lt_raw body].
pose proof (snoc_order [a0;a1;a2;a3;a4] [b0;b1;b2;b3;b4] a5 b5 eq_refl) as H;cbn [List.app] in H;rewrite H;clear H.
apply compare_row;[read_compare_field A B|read_compare_field A B|].
pose proof (snoc_order [a0;a1;a2;a3] [b0;b1;b2;b3] a4 b4 eq_refl) as H;cbn [List.app] in H;rewrite H;clear H.
apply compare_row;[read_compare_field A B|read_compare_field A B|].
pose proof (snoc_order [a0;a1;a2] [b0;b1;b2] a3 b3 eq_refl) as H;cbn [List.app] in H;rewrite H;clear H.
apply compare_row;[read_compare_field A B|read_compare_field A B|].
pose proof (snoc_order [a0;a1] [b0;b1] a2 b2 eq_refl) as H;cbn [List.app] in H;rewrite H;clear H.
apply compare_row;[read_compare_field A B|read_compare_field A B|].
pose proof (snoc_order [a0] [b0] a1 b1 eq_refl) as H;cbn [List.app] in H;rewrite H;clear H.
apply compare_row;[read_compare_field A B|read_compare_field A B|].
rewrite singleton_order;apply low_result;read_compare_field A B.
Qed.
End Qz13f.
