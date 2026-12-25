From Candidate Require Import ProofBatch0000 ProofBatch0001.
From Galette Require Base Classical.
From Galette.HOL.src.n_bit Require words alignment.
From Galette.HOL.src.n_bit.words Require lemmas.
From Galette.HOL.src.finite_maps Require finite_map.
From Galette.HOL.src.string Require string.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.cakeml.compiler.encoders.asm Require asm.
From Galette.cakeml.pancake Require panLang.
From Galette.cakeml.pancake.semantics Require panSem panProps.
From InitE.Guest Require Ast HostMemory.
From InitE.InitE Require Parameters SourceSemantics.
From Galette.cakeml.compiler.backend.proofs Require stack_removeProof.
From Galette.HOL.src.list.src Require list.
From Galette.HOL.src.coretypes Require option.
From Galette.cakeml.compiler.backend Require wordLang.
From Galette.cakeml.semantics.ffi Require ffi.
From Galette.cakeml.semantics.proofs Require semanticsProps.
From Galette.HOL.src.list.src.list Require extra.

Module Qz40.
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
Import Qz1.
Open Scope N_scope.

Import Qz3f.
Definition leave_local {F} (s t:state 64 F) key :=
set_locals (res_var (locals t) (key,FLOOKUP (locals s) key)) t.

Lemma normal_decl {F} name sh e p (s t:state 64 F) :
evaluate(Dec name sh e p,s)=(None,t) ->
exists v u,eval s e=Some v /\ evaluate(p,set_var name v s)=(None,u) /\ t=leave_local s u name.
Proof.
rewrite evaluate_eqn;cbn [evaluate_body]. destruct (eval s e) as [v|];[|discriminate].
destruct (bool_decide _);[|discriminate]. destruct (evaluate(p,_)) as [r u] eqn:B.
intros [= -> <-];exists v,u;auto.
Qed.

Lemma normal_bind {F} name sh f es p (s t:state 64 F) :
evaluate(DecCall name sh f es p,s)=(None,t) ->
exists vs b ls rt val z u, extra.OPT_MMAP (eval s) es=Some vs /\
lookup_code (code s) f vs=Some(b,(ls,rt)) /\
evaluate(b,set_locals ls (dec_clock s))=(Some(panSem.Return val),z) /\
evaluate(p,set_var name val (set_locals (locals s) z))=(None,u) /\ t=leave_local s u name.
Proof.
rewrite evaluate_eqn;cbn [evaluate_body].
destruct (extra.OPT_MMAP _ _) as [vs|] eqn:Args;[|discriminate].
destruct (lookup_code _ _ _) as [[b [ls rt]]|] eqn:Look;[|discriminate].
destruct (clock s=?0);[discriminate|];rewrite fix_clock_evaluate.
destruct (evaluate(b,_)) as [[r|] z] eqn:B;[destruct r|];try discriminate.
destruct (_ && _)%bool;[|discriminate]. destruct (evaluate(p,_)) as [r u] eqn:U.
intros [= -> <-];exists vs,b,ls,rt,v,z,u;repeat split;assumption || reflexivity.
Qed.

Definition parser_temp key := key<>strlit "pos" /\ key<>strlit "end" /\ key<>strlit "top".
Lemma leave_word {F} (s t:state 64 F) key name w : key<>name ->
has_word t name w -> has_word (leave_local s t key) name w.
Proof.
intros D W;unfold leave_local,has_word;cbn [set_locals locals];unfold res_var.
destruct (FLOOKUP (locals s) key);rewrite FLOOKUP_UPDATE || rewrite DOMSUB_FLOOKUP_THM;
destruct (decide _);congruence.
Qed.
Lemma leave_running {F} (s t:state 64 F) key base limit pos finish top floor ends :
parser_temp key -> running_parser t base limit pos finish top floor ends ->
running_parser (leave_local s t key) base limit pos finish top floor ends.
Proof.
intros (A & B & C) (P & E & T & H);split;[apply leave_word;assumption|].
split;[apply leave_word;assumption|split;[apply leave_word;assumption|exact H]].
Qed.
End Qz40.

Module Qz41.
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
Import Qz16 Qz24 Qz40.
Definition indexed_address base key scale : exp 64 := Op Add [Var Local base;
if scale=?1 then Var Local key else Panop Mul [Var Local key;Const(n2w scale)]].
Lemma right_one (w:word 64) : (w*n2w 1)%w=w.
Proof. exact (proj1 (proj2 (proj2 (proj2 (WORD_MULT_CLAUSES w w))))). Qed.
Definition indexed_word (p i:word 64) scale := (p+i*n2w scale)%w.
Lemma indexed_eval {F} (s:state 64 F) base key p i scale :
has_word s base p -> has_word s key i ->
eval s (indexed_address base key scale)=Some(ValWord (indexed_word p i scale)).
Proof.
intros P I;unfold indexed_address,indexed_word;destruct (N.eqb_spec scale 1) as [->|].
- cbn [eval extra.OPT_MMAP];rewrite P,I. change (Some(ValWord(p+(i+n2w 0))%w)=Some(ValWord(p+i*n2w 1)%w)).
rewrite (proj1 WORD_ADD_0),right_one;reflexivity.
- cbn [eval extra.OPT_MMAP];rewrite P,I. change (Some(ValWord(p+((i*n2w scale)+n2w 0))%w)=Some(ValWord(p+i*n2w scale)%w)).
rewrite (proj1 WORD_ADD_0);reflexivity.
Qed.
Lemma indexed_inputs {F} (s:state 64 F) base key scale v :
eval s (indexed_address base key scale)=Some v ->
exists p i,has_word s base p /\ has_word s key i /\ v=ValWord(indexed_word p i scale).
Proof.
unfold indexed_address;destruct (N.eqb_spec scale 1) as [->|nz];cbn [eval extra.OPT_MMAP];
destruct (FLOOKUP (locals s) base) as [[[p]|fs|nm fs]|] eqn:P,
(FLOOKUP (locals s) key) as [[[i]|xs|nx xs]|] eqn:I;try discriminate.
- intro H;change (Some(ValWord(p+(i+n2w 0))%w)=Some v) in H;injection H as <-.
exists p,i;split;[exact P|split;[exact I|unfold indexed_word;rewrite (proj1 WORD_ADD_0),right_one;reflexivity]].
- intro H;change (Some(ValWord(p+((i*n2w scale)+n2w 0))%w)=Some v) in H;injection H as <-.
exists p,i;split;[exact P|split;[exact I|unfold indexed_word;rewrite (proj1 WORD_ADD_0);reflexivity]].
Qed.

Definition access_load (byte:bool) a : exp 64 := if byte then LoadByte a else panLang.Load One a.
Lemma loaded_inside {F} byte a (s:state 64 F) v :
memaddrs s=ordinaryDomain -> eval s (access_load byte a)=Some v ->
exists w,eval s a=Some(ValWord w) /\ sourceBase<=w2n w<heapEnd.
Proof.
intros M;destruct byte;cbn [access_load eval is_wf_shape];destruct (eval s a) as [[[w]|xs|nm xs]|];try discriminate.
- unfold mem_load_byte;destruct (memory s (byte_align w));destruct (classical_dec _) as [D|];[|discriminate].
intros _;exists w;split;[reflexivity|apply ordinary_byte;now rewrite <-M].
- unfold mem_load;cbn [mem_load_f];destruct (classical_dec _) as [D|];[|discriminate].
intro;exists w;split;[reflexivity|rewrite M in D;destruct (ordinary_cell _ D);lia].
Qed.
End Qz41.

Module Qz42.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import panLang.
Import panSem panProps.
Import Qz1 Qz25 Qz19.
Open Scope N_scope.


Definition resumes (r:option (result 64)) := match r with
| None | Some panSem.Break | Some panSem.Continue=>True | _=>False end.
Definition keeps_slot {F} key (p:prog 64) := forall (s t:state 64 F) r,
evaluate(p,s)=(r,t) -> resumes r -> FLOOKUP (locals t) key=FLOOKUP (locals s) key.
Lemma while_keeps_slot {F} key g b : @keeps_slot F key b -> @keeps_slot F key (While g b).
Proof.
intros body s;remember (clock s) as k;revert s Heqk;induction k as [k IH] using (well_founded_induction N.lt_wf_0).
intros s -> t r E ok;rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite fix_clock_evaluate in E.
destruct (eval s g) as [[[w]|xs|nm xs]|];try solve [injection E as <- <-;reflexivity].
destruct (negb _);[|injection E as <- <-;reflexivity].
destruct (clock s=?0) eqn:C;[injection E as <- <-;contradiction|apply N.eqb_neq in C].
destruct (evaluate(b,dec_clock s)) as [o u] eqn:B;pose proof (evaluate_clock _ _ _ _ B) as spent;cbn [clock set_clock dec_clock] in spent.
destruct o as [res|];[destruct res|];try solve [injection E as <- <-;contradiction].
all: first [injection E as <- <-;exact (body _ _ _ B Logic.I)|
rewrite (IH (clock u) ltac:(lia) u eq_refl t r E ok);exact (body _ _ _ B Logic.I)].
Qed.
Fixpoint framed key (p:prog 64) : bool :=
match p with
| Assign Local name _=>negb(bool_decide(key=name))
| Dec _ _ _ b | DecCall _ _ _ _ b | While _ b=>framed key b
| Seq a b | If _ a b=>framed key a && framed key b
| Call (Some(None,None)) _ _=>true
| Call (Some(Some(Local,name),None)) _ _=>negb(bool_decide(key=name))
| panLang.Return _ | Raise _ _ | panLang.Skip | Store _ _ | Assign Global _ _=>true
| _=>false end.
Lemma restored_slot {F} key name (s u t:state 64 F) :
FLOOKUP (locals u) key=FLOOKUP (locals t) key ->
(key<>name -> FLOOKUP (locals t) key=FLOOKUP (locals s) key) ->
FLOOKUP (res_var (locals u) (name,FLOOKUP (locals s) name)) key=FLOOKUP (locals s) key.
Proof. intros E same;rewrite FLOOKUP_pan_res_var_thm;destruct (decide _) as [->|D];[reflexivity|rewrite E;apply same,D]. Qed.
Lemma framed_sound {F} key p : framed key p=true -> @keeps_slot F key p.
Proof.
induction p;intro C;try discriminate C;try solve [apply while_keeps_slot,IHp,C].
all: intros st t r E ok;rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite ?fix_clock_evaluate in E.
- injection E as <- <-;reflexivity.
- destruct (eval st e) as [val|];[|injection E as <- <-;contradiction];destruct (bool_decide _);[|injection E as <- <-;contradiction].
destruct (evaluate(p,_)) as [res u] eqn:B;injection E as <- <-.
eapply (restored_slot key m st u);[exact (IHp C _ _ _ B ok)|].
intros D;cbn [set_locals locals];rewrite FLOOKUP_UPDATE;destruct (decide _);congruence.
- destruct (eval st e);[|injection E as <- <-;contradiction];destruct (is_valid_value _ _ _ _);[|injection E as <- <-;contradiction].
injection E as <- <-;destruct v;[|reflexivity];cbn [framed] in C;cbn [set_kvar set_var set_locals locals].
rewrite FLOOKUP_UPDATE;destruct (decide _) as [->|];[cbn [framed] in C;match type of C with context [bool_decide ?P]=>assert (T:bool_decide P=true) by (apply bool_decide_spec;reflexivity);rewrite T in C end;discriminate C|reflexivity].
- destruct (eval st e) as [[[w]|xs|nm xs]|],(eval st e0);try solve [injection E as <- <-;contradiction].
destruct (mem_stores _ _ _ _);injection E as <- <-;reflexivity.
- apply Bool.andb_true_iff in C as [A B];destruct (evaluate(p1,st)) as [[res|] u] eqn:U.
+ injection E as <- <-;exact (IHp1 A _ _ _ U ok).
+ rewrite (IHp2 B _ _ _ E ok);exact (IHp1 A _ _ _ U Logic.I).
- apply Bool.andb_true_iff in C as [A B];destruct (eval st e) as [[[w]|xs|nm xs]|];try solve [injection E as <- <-;contradiction].
destruct (negb _);[exact (IHp1 A _ _ _ E ok)|exact (IHp2 B _ _ _ E ok)].
- destruct o as [[[[kind name]|][handler|]]|];try destruct kind;try discriminate C.
all: destruct (extra.OPT_MMAP _ _);[|injection E as <- <-;contradiction];destruct (lookup_code _ _ _) as [[b [ls sh]]|];[|injection E as <- <-;contradiction];
destruct (clock st=?0);[injection E as <- <-;contradiction|];rewrite fix_clock_evaluate in E;
destruct (evaluate(b,_)) as [[res|] u];[destruct res|];try solve [injection E as <- <-;contradiction];
destruct (negb _);[injection E as <- <-;contradiction|].
+ destruct (is_valid_value _ _ _ _);[|injection E as <- <-;contradiction];injection E as <- <-.
cbn [set_kvar set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct (decide _) as [->|];[cbn [framed] in C;match type of C with context [bool_decide ?P]=>assert (T:bool_decide P=true) by (apply bool_decide_spec;reflexivity);rewrite T in C end;discriminate C|reflexivity].
+ injection E as <- <-;reflexivity.
- destruct (extra.OPT_MMAP _ _);[|injection E as <- <-;contradiction];destruct (lookup_code _ _ _) as [[b [ls sh]]|];[|injection E as <- <-;contradiction].
destruct (clock st=?0);[injection E as <- <-;contradiction|];rewrite fix_clock_evaluate in E.
destruct (evaluate(b,_)) as [[res|] z];[destruct res|];try solve [injection E as <- <-;contradiction].
destruct (_ && _)%bool;[|injection E as <- <-;contradiction];destruct (evaluate(p,_)) as [o u] eqn:U;injection E as <- <-.
eapply (restored_slot key m st u);[exact (IHp C _ _ _ U ok)|].
intros D;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct (decide _);congruence.
- destruct (FLOOKUP _ _),(eval st e);try solve [injection E as <- <-;contradiction];destruct (_ && _)%bool;injection E as <- <-;contradiction.
- destruct (eval st e);[destruct (_<=?_)|];injection E as <- <-;contradiction.
Qed.
End Qz42.

Module Qz43.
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
Definition division32_tail := match function_body guestFn_div64by32 with
| Dec _ _ _ (Dec _ _ _ (Dec _ _ _ (Seq (While _ (Seq _ p)) _)))=>p | _=>panLang.Skip end.
Definition division32_result := match function_body guestFn_div64by32 with
| Dec _ _ _ (Dec _ _ _ (Dec _ _ _ (Seq _ p)))=>p | _=>panLang.Skip end.
Lemma division32_price {F} : @guest_budget F (function_body guestFn_div64by32) 32.
Proof.
set (i:=strlit "i").
change (function_body guestFn_div64by32) with (Dec (strlit "q") One (Const(n2w 0))
(Dec (strlit "r") One (Var Local (strlit "hi"))
(Dec i One (Const(n2w 32)) (Seq (While (countdown_guard i) (Seq (subtract_one i) division32_tail)) division32_result)))).
apply declaration_budget,declaration_budget;intros s C;apply dec_word_budget with (w:=n2w 32);[reflexivity|].
cbv zeta;set (entry:=set_locals _ s);apply (seq_budget_at _ _ entry 32 0).
- exact (countdown_cost i division32_tail 0 eq_refl eq_refl entry (n2w 32)
ltac:(unfold has_word,entry;cbn [locals set_locals];rewrite FLOOKUP_UPDATE;reflexivity)).
- intros t _;exact (source_cost_sound division32_result 0 eq_refl t).
Qed.
Lemma division32_callee {F} : @terminating_callee F (strlit "div64by32") 32.
Proof.
eapply (term_checked_callee _ [(strlit "hi",One);(strlit "lo",One);(strlit "d",One)] (function_body guestFn_div64by32) (Comb [One;One])).
- vm_compute;reflexivity.
- apply terminating_of_mapped;intros s M;exact (division32_price s (proj1 M)).
Qed.

Definition digits_step := match function_body guestFn_digits_len with Seq (While _ b) _=>b|_=>panLang.Skip end.
Definition digits_head := match digits_step with Seq a _=>a|_=>panLang.Skip end.
Definition positive_guard key := Cmp Lower (Const (n2w 0)) (Var Local key):exp 64.
Lemma positive_guard_word {F} (s:state 64 F) key val :
eval s (positive_guard key)=Some(ValWord val) -> val<>n2w 0 -> exists w,has_word s key w /\ 0<w2n w.
Proof.
cbn [positive_guard eval];destruct (FLOOKUP (locals s) key) as [[[w]|xs|nm xs]|] eqn:W;try discriminate.
cbn [ValWord word_cmp];rewrite word_lo_w2n;change (w2n (n2w 0:word 64)) with 0.
destruct (N.ltb_spec 0 (w2n w));[intros;exists w;split;[exact W|assumption]|intros E nz;injection E as <-;contradiction].
Qed.
Lemma digits_effect {F} : @acts F (strlit "n") digits_step (fun w=>(w-n2w 1)%w).
Proof.
change digits_step with (Seq digits_head (subtract_one (strlit "n"))).
apply (acts_seq _ _ _ (fun w=>w) (fun w=>(w-n2w 1)%w));[apply acts_keep;reflexivity|].
intros s w W;rewrite evaluate_eqn;cbn [subtract_one evaluate_body eval extra.OPT_MMAP];rewrite W.
change (let '(r,t):=if is_valid_value s Local (strlit "n") (ValWord(w-n2w 1)%w) then
(None,set_var (strlit "n") (ValWord(w-n2w 1)%w) s) else (Some Error,s) in effect_post (strlit "n") (w-n2w 1)%w r t).
destruct (is_valid_value _ _ _ _);[unfold effect_post,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity|exact Logic.I].
Qed.
Lemma digits_scan {F} (s t:state 64 F) r : evaluate(While (positive_guard (strlit "n")) digits_step,s)=(r,t) ->
r<>Some TimeOut -> clock s<=ordered_index w2n s (strlit "n")+clock t.
Proof.
intros E nt. set (rank:=fun st:state 64 F=>ordered_index w2n st (strlit "n")).
assert (B:clock s<=1*rank s+clock t).
{ eapply (ranked_while _ _ (fun st k=>k=rank st) 1);[|reflexivity|exact E|exact nt].
intros st k val res u -> G nz clk R good.
destruct (positive_guard_word _ _ _ G nz) as (w & W & pos).
pose proof (source_cost_sound digits_step 0 eq_refl (dec_clock st)) as spent;rewrite R in spent.
split;[cbn [snd clock set_clock dec_clock] in spent;lia|].
unfold rank;rewrite (ordered_index_word w2n _ _ _ W).
pose proof (digits_effect (dec_clock st) w W) as delta;rewrite R in delta.
destruct res as [res|];[destruct res|];try solve [exact pos|contradiction].
exists (rank u);split;[|reflexivity]. unfold rank;rewrite (ordered_index_word w2n _ _ _ delta).
rewrite word_sub_w2n;[change (w2n (n2w 1:word 64)) with 1;lia|apply WORD_LS;exact pos || (change (1<=w2n w);lia)]. }
unfold rank in B;lia.
Qed.
Lemma digits_len_callee {F} : @terminating_callee F (strlit "digits_len") (dimword 64-1).
Proof.
eapply (term_checked_callee _ [(strlit "p",One);(strlit "n",One)] (function_body guestFn_digits_len) One).
- vm_compute;reflexivity.
- change (function_body guestFn_digits_len) with (Seq (While (positive_guard (strlit "n")) digits_step) (panLang.Return (Const (n2w 0)))).
rewrite <- (N.add_0_r (dimword 64-1));apply term_seq.
+ intros s r t M E nt;pose proof (digits_scan _ _ _ E nt) as B.
unfold ordered_index in B;destruct (FLOOKUP _ _) as [[[w]|fs|nm fs]|];try lia;pose proof (w2n_lt w);lia.
+ intros s r t M E _;rewrite evaluate_eqn in E;cbn [evaluate_body eval] in E;injection E as <- <-;apply N.le_refl.
Qed.
End Qz43.

Module Qz44.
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
Import Qz16 Qz24 Qz40.
Import Qz41 Qz38.

Import string.
Import mlstring.
Import Qz5 Qz3 Qz0.
Import Ast.

Import Qz13 Qz7 Qz8 Qza Qz9 Qz25 Qzb.
Import Qz42 Qz43 Qz19.
Lemma subtract_state {F} key (s:state 64 F) w :
has_word s key w -> let '(r,t):=evaluate (subtract_one key,s) in
match r with None=>has_word t key (w-n2w 1)%w|Some panSem.Continue=>False|Some panSem.Break=>False|_=>True end.
Proof.
intros W;rewrite evaluate_eqn;cbn [subtract_one evaluate_body eval extra.OPT_MMAP];rewrite W.
change (let '(r,t):=if is_valid_value s Local key (ValWord(w-n2w 1)%w) then
(None,set_var key (ValWord(w-n2w 1)%w) s) else (Some (@Error 64),s) in
match r with None=>has_word t key (w-n2w 1)%w|Some panSem.Continue=>False|Some panSem.Break=>False|_=>True end).
destruct (is_valid_value _ _ _ _);[unfold has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct (decide _);congruence|exact Logic.I].
Qed.
Lemma countdown_running {F} key rest (s t:state 64 F) w r :
framed key rest=true -> has_word s key w ->
evaluate(Seq (subtract_one key) rest,s)=(r,t) -> (r=None \/ r=Some panSem.Continue) -> has_word t key (w-n2w 1)%w.
Proof.
intros frame W E active;rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite fix_clock_evaluate in E.
pose proof (subtract_state key s w W) as sub;destruct (evaluate(subtract_one key,s)) as [[res|] u] eqn:U.
- injection E as Er Et;rewrite <- Er in active;destruct active as [bad|bad];[discriminate bad|injection bad as ->;contradiction].
- unfold has_word;rewrite (framed_sound _ _ frame u t r E ltac:(destruct active as [->| ->];exact Logic.I));exact sub.
Qed.
Theorem countdown_at {F} key rest b (s t:state 64 F) r :
framed key rest=true -> @terminating_budget F (Seq (subtract_one key) rest) b ->
mapped s -> evaluate(While (positive_guard key) (Seq (subtract_one key) rest),s)=(r,t) ->
r<>Some TimeOut -> clock s<=(1+b)*ordered_index w2n s key+clock t.
Proof.
intros frame cost Map E nt; eapply (ranked_while _ _ (fun st k=>mapped st /\ k=ordered_index w2n st key) (1+b));
[|split;[exact Map|reflexivity]|exact E|exact nt].
intros st k v res u [M ->] G nz clk B good;destruct (positive_guard_word _ _ _ G nz) as (w & W & positive).
pose proof (cost (dec_clock st) _ _ M B good) as spent;rewrite (ordered_index_word _ _ _ _ W).
split;[cbn [clock set_clock dec_clock] in spent;lia|].
destruct res as [res|];[destruct res|];try exact positive.
all:pose proof (countdown_running key rest (dec_clock st) u w _ frame W B ltac:(auto)) as post;
exists (ordered_index w2n u key);split;[rewrite (ordered_index_word _ _ _ _ post),word_sub_w2n;
[change (w2n(n2w 1:word 64)) with 1;lia|apply WORD_LS;change (1<=w2n w);lia]|split;[exact (mapped_preserved _ _ _ _ B M)|reflexivity]].
Qed.
Theorem countdown_budget {F} key rest b : framed key rest=true ->
@terminating_budget F (Seq (subtract_one key) rest) b ->
@terminating_budget F (While (positive_guard key) (Seq (subtract_one key) rest)) ((1+b)*(dimword 64-1)).
Proof.
intros frame price s r t M E nt;pose proof (countdown_at key rest b s t r frame price M E nt) as B.
eapply N.le_trans;[exact B|];apply N.add_le_mono_r,N.mul_le_mono_l.
unfold ordered_index;destruct (FLOOKUP _ _) as [[[w]|xs|nm xs]|];try lia;pose proof (w2n_lt w);lia.
Qed.

Definition short_division_loop := match first_loop (function_body guestFn_divmnu) with
| Some(g,b)=>While g b|None=>panLang.Skip end.
Definition short_division_rest := match short_division_loop with While _ (Seq _ q)=>q|_=>panLang.Skip end.
Definition single_digit_prices := FEMPTY |+ (strlit "div64by32",32).
Lemma single_digit_sound {F} : @term_sound F single_digit_prices.
Proof. unfold single_digit_prices;apply (@put_term F FEMPTY (strlit "div64by32") 32).
- intros f b L;change (None=Some b) in L;discriminate L.
- exact (@division32_callee F).
Qed.
End Qz44.

Module Qz45.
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
Import Qz0.
Open Scope N_scope.

Import Qz1.

Import Qz2.
Import Ast.
Import string.

Import panProps.
Import Qz3 Qz5 Qz6 Qz4.

Import Qz7.
Import Qz8.


Import Qza Qz9 Qzb.
Local Opaque guest_table guestAst.



Import Qz15 Qz18 Qz1d Qz1c.
Import Qz14 Qz1e.
Import SourceSemantics.
Import HostMemory.
Import Qz1f.
Import ffi.
Import semanticsProps.
Local Opaque guest_table guestAst main_body startup_tree.

Import Qz20.
Import Qzc Qzf Qz21.

Import Qz22 Qz23.

Import Qz27 Qz2d Qz30 Qz31.
Import Qz25 Qz32 Qz33 Qz19.
Import Qz34 Qz13.
Local Transparent guest_table guestAst.
Import Qz37.
Import Qz3c.
Definition count_guard := Cmp Lower (Var Local (strlit "off")) (Var Local (strlit "len")) : exp 64.
Definition count_body := match function_body guestFn_rlp_list_count with
| Dec _ _ _ (Dec _ _ _ (Seq (While _ body) _))=>body|_=>panLang.Skip end.
Definition count_offset {F} (s:state 64 F) := ordered_index w2n s (strlit "off").
Definition count_advances {F} := forall (s u:state 64 F) v r,
mapped s -> eval s count_guard=Some(ValWord v) -> v<>n2w 0 ->
evaluate(count_body,dec_clock s)=(r,u) -> r=None \/ r=Some panSem.Continue ->
count_offset s<count_offset u.
Lemma count_offset_bounded {F} (s:state 64 F) : count_offset s<dimword 64.
Proof. unfold count_offset,ordered_index;destruct (FLOOKUP _ _) as [[[w]|a|x a]|];try apply w2n_lt;vm_compute;reflexivity. Qed.
Theorem rlp_count_from_progress {F} cost :
@terminating_callee F (strlit "rlp_item_total") cost -> @count_advances F ->
@terminating_callee F (strlit "rlp_list_count") ((2+cost)*dimword 64).
Proof.
intros Total Advance. eapply (term_checked_callee _ [(strlit "p",One);(strlit "len",One)] (function_body guestFn_rlp_list_count) One).
- unfold guest_table;vm_compute;reflexivity.
- unfold function_body;cbn [guestFn_rlp_list_count body]. apply term_decl,term_decl.
replace ((2+cost)*dimword 64) with ((2+cost)*dimword 64+0) by lia.
apply term_seq;[|apply terminating_of_mapped;intros st _;apply source_cost_sound;reflexivity].
change (@terminating_budget F (While count_guard count_body) ((2+cost)*dimword 64)).
assert (Body:@terminating_budget F count_body (1+cost)).
{ replace (1+cost) with (1+cost+0) by lia. unfold count_body,function_body;cbn [guestFn_rlp_list_count body].
apply term_bind;[exact Total|apply terminating_of_mapped;intros st _;apply source_cost_sound;reflexivity]. }
intros s r t M E good. set (fuel:=fun st:state 64 F=>(2+cost)*(dimword 64-count_offset st)).
enough (B:clock s<=fuel s+clock t) by (unfold fuel in B;nia).
eapply (potential_while count_guard count_body mapped fuel);[|exact M|exact E|exact good].
intros st v o u P G nz pos exec nt.
pose proof (Body (dec_clock st) o u P exec nt) as B;cbn [clock dec_clock set_clock] in B.
assert (nonzero:0<dimword 64-count_offset st) by (pose proof (count_offset_bounded st);lia).
unfold fuel. destruct o as [res|];[destruct res|];try solve [nia].
all: split;[exact (mapped_preserved _ _ _ _ exec P)|];
pose proof (Advance _ _ _ _ P G nz exec ltac:(auto)) as grows;pose proof (count_offset_bounded u);split;nia.
Qed.
End Qz45.

Module Qz46.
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
Import Qz0.
Open Scope N_scope.

Import Qz1.

Import Qz2.
Import Ast.
Import string.

Import panProps.
Import Qz3 Qz5 Qz6 Qz4.

Import Qz7.
Import Qz8.


Import Qza Qz9 Qzb.
Local Opaque guest_table guestAst.



Import Qz15 Qz18 Qz1d Qz1c.
Import Qz14 Qz1e.
Import SourceSemantics.
Import HostMemory.
Import Qz1f.
Import ffi.
Import semanticsProps.
Local Opaque guest_table guestAst main_body startup_tree.

Import Qz20.
Import Qzc Qzf Qz21.

Import Qz22 Qz23.

Import Qz27 Qz2d Qz30 Qz31.
Import Qz25 Qz32 Qz33 Qz19.
Import Qz34 Qz13.
Local Transparent guest_table guestAst.
Import Qz37.
Import Qz3c.
Import Qz45 Qz39.
Local Abbreviation off := (strlit "off").
Local Abbreviation total := (strlit "total").
Local Abbreviation count_name := (strlit "count").
Definition count_tail : prog 64 := Seq
(Assign Local off (Op Add [Var Local off;Var Local total]))
(Assign Local count_name (Op Add [Var Local count_name;Const(n2w 1)])).
Lemma plus_vars {F} (s:state 64 F) i j x y :
has_word s i x -> has_word s j y -> eval s (Op Add [Var Local i;Var Local j])=Some(ValWord(x+y)%w).
Proof. intros X Y;cbn [eval extra.OPT_MMAP];rewrite X,Y.
change (Some (ValWord (x+(y+n2w 0))%w)=Some(ValWord(x+y)%w));rewrite (proj1 WORD_ADD_0);reflexivity. Qed.
Lemma count_tail_updates {F} (s t:state 64 F) x y r :
has_word s off x -> has_word s total y -> evaluate(count_tail,s)=(r,t) ->
r=None \/ r=Some panSem.Continue -> has_word t off (x+y)%w.
Proof.
intros X Y E ok. unfold count_tail in E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite fix_clock_evaluate in E.
rewrite (evaluate_eqn (Assign _ _ _)) in E;cbn [evaluate_body] in E;rewrite (plus_vars _ _ _ _ _ X Y) in E.
destruct (is_valid_value _ _ _ _) eqn:V;[|injection E as <- <-;intuition discriminate].
rewrite evaluate_eqn in E;cbn [evaluate_body] in E.
match type of E with context [match ?e with Some _=>_ | None=>_ end] => destruct e end;[match type of E with context [if ?b then _ else _]=>destruct b end|];injection E as <- <-;try solve [intuition discriminate].
unfold has_word;cbn [set_kvar set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity.
Qed.
Lemma restore_total_offset {F} (s:state 64 F) old x :
has_word s off x -> has_word (set_locals (res_var (locals s) (total,old)) s) off x.
Proof. intro H;unfold has_word;cbn [set_locals locals res_var];destruct old.
- rewrite FLOOKUP_UPDATE;exact H.
- rewrite DOMSUB_FLOOKUP_NEQ;[exact H|discriminate].
Qed.
Definition rlp_total_contract {F} := forall paddr rem pc ls sh (s t:state 64 F) value,
mapped s -> lookup_code guest_table (strlit "rlp_item_total") [paddr;ValWord rem]=Some(pc,(ls,sh)) ->
evaluate(pc,set_locals ls s)=(Some (panSem.Return value),t) ->
exists w,value=ValWord w /\ 0<w2n w /\ w2n w<=w2n rem.
Lemma rlp_total_advances {F} : @rlp_total_contract F -> @count_advances F.
Proof.
intros Total s u v r M G nz E ok.
destruct (lower_true s off (Var Local (strlit "len")) v G nz) as (x & len & X & L & lt).
change (FLOOKUP (locals s) (strlit "len")=Some(ValWord len)) in L.
set (st:=dec_clock s).
change (evaluate (DecCall total One (strlit "rlp_item_total")
[Op Add [Var Local (strlit "p");Var Local off];Op Sub [Var Local (strlit "len");Var Local off]] count_tail,st)=(r,u)) in E.
assert (sub:eval st (Op Sub [Var Local (strlit "len");Var Local off])=Some(ValWord(len-x)%w)).
{ cbn [eval extra.OPT_MMAP];unfold st;cbn [dec_clock set_clock locals];rewrite L,X;reflexivity. }
rewrite evaluate_eqn in E;cbn [evaluate_body] in E.
cbn [extra.OPT_MMAP] in E;rewrite sub in E.
destruct (eval st (Op Add _)) as [addr|] eqn:addrE;[|injection E as <- <-;intuition discriminate].
change (code st) with (code s) in E;rewrite (proj1 M) in E.
cbn [OPTION_BIND] in E. destruct (lookup_code guest_table (strlit "rlp_item_total") [addr;ValWord(len-x)%w]) as [[pc [ls sh]]|] eqn:lookup;[|injection E as <- <-;intuition discriminate].
destruct (clock st=?0);[injection E as <- <-;intuition discriminate|].
rewrite fix_clock_evaluate in E.
destruct (evaluate (pc,set_locals ls (dec_clock st))) as [[res|] endst] eqn:run;
[destruct res|];try solve [injection E as <- <-;intuition discriminate].
match type of run with context [panSem.Return ?ret] =>
destruct (Total addr (len-x)%w pc ls sh (dec_clock st) endst ret M lookup run) as (w & -> & pos & B) end.
match type of E with context [if ?b then _ else _]=>destruct b end;[|injection E as <- <-;intuition discriminate].
match type of E with context [evaluate(count_tail,?entry)]=>set (t:=entry) in *;destruct (evaluate(count_tail,t)) as [res z] eqn:tail end.
injection E as <- <-.
assert (X':has_word t off x) by (unfold t,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact X).
assert (T':has_word t total w) by (unfold t,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
pose proof (count_tail_updates _ _ _ _ _ X' T' tail ok) as post.
change (count_offset s<count_offset (set_locals (res_var (locals z) (total,FLOOKUP (locals st) total)) z)). unfold count_offset;rewrite (ordered_index_word _ _ _ _ X),(ordered_index_word w2n _ _ _ (restore_total_offset z (FLOOKUP (locals st) total) _ post)).
rewrite word_sub_w2n in B by (apply WORD_LS;lia).
unfold word_add;rewrite w2n_n2w,N.mod_small by (pose proof (w2n_lt len);lia);lia.
Qed.
End Qz46.

Module Qz47.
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
Import Qz0.
Open Scope N_scope.

Import Qz1.

Import Qz2.
Import Ast.
Import string.

Import panProps.
Import Qz3 Qz5 Qz6 Qz4.

Import Qz7.
Import Qz8.


Import Qza Qz9 Qzb.
Local Opaque guest_table guestAst.



Import Qz15 Qz18 Qz1d Qz1c.
Import Qz14 Qz1e.
Import SourceSemantics.
Import HostMemory.
Import Qz1f.
Import ffi.
Import semanticsProps.
Local Opaque guest_table guestAst main_body startup_tree.

Import Qz20.
Import Qzc Qzf Qz21.

Import Qz22 Qz23.

Import Qz27 Qz2d Qz30 Qz31.
Import Qz25 Qz32 Qz33 Qz19.
Import Qz34 Qz13.
Local Transparent guest_table guestAst.
Import Qz37.
Import Qz3c.
Import Qz45 Qz39.
Import Qz46.
Lemma rlp_fail_lookup : FLOOKUP guest_table (strlit "rlp_fail")=
Some ([(strlit "code",One)],(function_body guestFn_rlp_fail,One)).
Proof. vm_compute;reflexivity. Qed.
Local Opaque guest_table.
Lemma raise_no_return {F} tag e tail (s t:state 64 F) value :
evaluate (Seq (Raise tag e) tail,s)<>(Some(panSem.Return value),t).
Proof.
rewrite evaluate_eqn;cbn [evaluate_body];rewrite fix_clock_evaluate.
rewrite (evaluate_eqn (Raise _ _));cbn [evaluate_body]. destruct (FLOOKUP (eshapes s) tag), (eval s e);try discriminate;destruct (_ && _)%bool;discriminate.
Qed.
Lemma rlp_fail_no_success {F} args (s t:state 64 F) r :
code s=guest_table -> evaluate(Call (Some(None,None)) (strlit "rlp_fail") args,s)=(r,t) ->
match r with None|Some(panSem.Return _)=>False|_=>True end.
Proof.
intros C;rewrite evaluate_eqn;cbn [evaluate_body].
destruct (extra.OPT_MMAP _ _) as [vs|];[|intros [= <- <-];exact Logic.I].
rewrite C;unfold lookup_code;rewrite rlp_fail_lookup;destruct (_ && _)%bool;[|intros [= <- <-];exact Logic.I].
destruct (clock s=?0);[intros [= <- <-];exact Logic.I|];rewrite fix_clock_evaluate.
destruct (evaluate _) as [[res|] u] eqn:B;[destruct res|];try solve [intros [= <- <-];exact Logic.I].
exfalso;eapply raise_no_return;exact B.
Qed.
Lemma after_rlp_guard {F} g args tail (s t:state 64 F) value :
code s=guest_table ->
evaluate(Seq (If g (Call (Some(None,None)) (strlit "rlp_fail") args) panLang.Skip) tail,s)=(Some(panSem.Return value),t) ->
eval s g=Some(ValWord(n2w 0)) /\ evaluate(tail,s)=(Some(panSem.Return value),t).
Proof.
intros C E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite fix_clock_evaluate in E.
rewrite (evaluate_eqn (If _ _ _)) in E;cbn [evaluate_body] in E.
destruct (eval s g) as [[[w]|fs|n fs]|] eqn:G;[|discriminate|discriminate|discriminate].
destruct (bool_decide (w=n2w 0)) eqn:Z;cbn [negb] in E.
- apply bool_decide_spec in Z;subst w;rewrite (evaluate_eqn panLang.Skip) in E;split;[reflexivity|exact E].
- destruct (evaluate(Call _ _ _,s)) as [r u] eqn:B;pose proof (rlp_fail_no_success _ _ _ _ C B) as bad.
destruct r as [res|];[destruct res|];try contradiction;discriminate.
Qed.
End Qz47.

Module Qz48.
Import Base Classical.
Import words.
Import panLang.
Import panSem panProps.
Import finite_map.
Import string.
Import mlstring.
Import Qz5 Qz47.
Open Scope N_scope.

Definition checks {F} (s:state 64 F) p (fall:state 64 F->Prop) (ret:panSem.v 64->Prop) :=
forall r t,evaluate(p,s)=(r,t) -> match r with None=>fall t | Some(panSem.Return v)=>ret v | _=>True end.
Lemma checks_seq {F} s p q fall ret : @checks F s p (fun u=>checks u q fall ret) ret -> checks s (Seq p q) fall ret.
Proof. intros P r t E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite fix_clock_evaluate in E.
destruct (evaluate(p,s)) as [o u] eqn:U;specialize (P _ _ U);destruct o;[injection E as <- <-;exact P|exact (P _ _ E)]. Qed.
Lemma checks_if {F} (s:state 64 F) g p q fall ret :
(forall w,eval s g=Some(ValWord w) -> w<>n2w 0 -> checks s p fall ret) ->
(eval s g=Some(ValWord(n2w 0)) -> checks s q fall ret) -> checks s (If g p q) fall ret.
Proof. intros P Q r t E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E.
destruct (eval s g) as [[[w]|fs|nm fs]|] eqn:G;[|injection E as <- <-;exact Logic.I|injection E as <- <-;exact Logic.I|injection E as <- <-;exact Logic.I].
destruct (bool_decide (w=n2w 0)) eqn:Z;cbn [negb] in E.
- apply bool_decide_spec in Z;subst w;exact (Q eq_refl _ _ E).
- refine (P w eq_refl _ _ _ E);intro eq;apply (proj2 (bool_decide_spec _)) in eq;congruence.
Qed.
Lemma checks_skip {F} (s:state 64 F) (fall:state 64 F->Prop) (ret:panSem.v 64->Prop) : fall s -> checks s panLang.Skip fall ret.
Proof. intros P r t E;rewrite evaluate_eqn in E;injection E as <- <-;exact P. Qed.
Lemma checks_fail {F} (s:state 64 F) args fall ret : code s=guest_table ->
checks s (Call (Some(None,None)) (strlit "rlp_fail") args) fall ret.
Proof. intros C r t E;pose proof (rlp_fail_no_success _ _ _ _ C E);destruct r as [[| | | |v| |]|];contradiction || exact Logic.I. Qed.
Lemma checks_ret {F} (s:state 64 F) e fall (ret:panSem.v 64->Prop) :
(forall v,eval s e=Some v -> ret v) -> checks s (panLang.Return e) fall ret.
Proof. intros P r t E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E.
destruct (eval s e);[destruct (_<=?_)|];injection E as <- <-;auto. Qed.
Lemma checks_dec {F} (s:state 64 F) name sh e p (fall:state 64 F->Prop) ret :
(forall v,eval s e=Some v ->
checks (set_var name v s) p
(fun t=>fall (set_locals (res_var (locals t) (name,FLOOKUP (locals s) name)) t)) ret) ->
checks s (Dec name sh e p) fall ret.
Proof. intros P r t E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E.
destruct (eval s e) as [v|];[|injection E as <- <-;exact Logic.I].
destruct (bool_decide _);[|injection E as <- <-;exact Logic.I].
destruct (evaluate(p,_)) as [o u] eqn:B. injection E as <- <-.
specialize (P v eq_refl _ _ B);destruct o;exact P.
Qed.
Lemma checks_bind {F} (s:state 64 F) name sh f args p (fall:state 64 F->Prop) ret :
(forall v z, code z=code s -> checks (set_var name v (set_locals (locals s) z)) p
(fun t=>fall (set_locals (res_var (locals t) (name,FLOOKUP (locals s) name)) t)) ret) ->
checks s (DecCall name sh f args p) fall ret.
Proof. intros P r t E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E.
destruct (extra.OPT_MMAP _ _) as [vs|];[|injection E as <- <-;exact Logic.I].
destruct (lookup_code _ _ _) as [[q [ls rt]]|];[|injection E as <- <-;exact Logic.I].
destruct (clock s=?0);[injection E as <- <-;exact Logic.I|]. rewrite fix_clock_evaluate in E.
destruct (evaluate(q,_)) as [[res|] z] eqn:B;[destruct res|];try solve [injection E as <- <-;exact Logic.I].
destruct (_ && _)%bool;[|injection E as <- <-;exact Logic.I].
destruct (evaluate(p,_)) as [o u] eqn:U;injection E as <- <-.
specialize (P _ _ (evaluate_code_invariant _ _ _ _ B) _ _ U);destruct o;exact P.
Qed.
End Qz48.

Module Qz49.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz48.
Open Scope N_scope.
Definition excludes_return {F} p := forall (s t:state 64 F) v, evaluate(p,s)<>(Some(panSem.Return v),t).
Lemma excludes_seq {F} p q : @excludes_return F p -> @excludes_return F q -> @excludes_return F (Seq p q).
Proof. intros P Q s t v E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite fix_clock_evaluate in E.
destruct (evaluate(p,s)) as [[r|] u] eqn:B;[injection E as -> ->;exact (P _ _ _ B)|exact (Q _ _ _ E)]. Qed.
Lemma excludes_raise {F} tag e : @excludes_return F (Raise tag e).
Proof. intros s t v E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E.
destruct (FLOOKUP _ _),(eval s e);try discriminate;destruct (_ && _)%bool;discriminate. Qed.
Ltac case_evals H := repeat match type of H with context [eval ?s ?e] =>
destruct (eval s e) as [[[?w]|?fs|?n ?fs]|];try discriminate H end.
Lemma excludes_shared_store {F} op a v : @excludes_return F (ShMemStore op a v).
Proof. intros s t x E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E;case_evals E.
unfold sh_mem_store in E;repeat match type of E with context [if ?b then _ else _]=>destruct b;try discriminate E end;
destruct (ffi.call_FFI _ _ _ _);discriminate.
Qed.
Lemma excludes_external_call {F} f a b c d : @excludes_return F (ExtCall f a b c d).
Proof. intros s t x E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E;case_evals E.
repeat match type of E with context [match ?v with Some _ => _ | None => _ end]=>destruct v;try discriminate E end.
destruct (ffi.call_FFI _ _ _ _);discriminate.
Qed.
Lemma trap_lookup : FLOOKUP guest_table (strlit "trap_with")=
Some ([(strlit "code",One)],(function_body guestFn_trap_with,One)).
Proof. vm_compute;reflexivity. Qed.
Lemma trap_excludes_return {F} : @excludes_return F (function_body guestFn_trap_with).
Proof. unfold function_body;cbn [guestFn_trap_with body];repeat apply excludes_seq;
apply excludes_raise || apply excludes_external_call || apply excludes_shared_store. Qed.
Local Opaque guest_table evaluate.
Lemma trap_no_success {F} (s t:state 64 F) args r : code s=guest_table ->
evaluate(Call (Some(None,None)) (strlit "trap_with") args,s)=(r,t) ->
match r with None|Some(panSem.Return _)=>False|_=>True end.
Proof.
intros C;rewrite evaluate_eqn;cbn [evaluate_body].
destruct (extra.OPT_MMAP _ _) as [vs|];[|intros [= <- <-];exact Logic.I].
rewrite C;unfold lookup_code;rewrite trap_lookup;destruct (_ && _)%bool;[|intros [= <- <-];exact Logic.I].
destruct (clock s=?0);[intros [= <- <-];exact Logic.I|];rewrite fix_clock_evaluate.
destruct (evaluate _) as [[res|] u] eqn:B;[destruct res|];try solve [intros [= <- <-];exact Logic.I].
exfalso;exact (trap_excludes_return _ _ _ B).
Qed.
End Qz49.

Module Qz4a.
Import Base Classical.
Import words.
Import lemmas.
Import Qz39 Qz3a.
Open Scope N_scope.

Definition allocate_frame (p:word 64) :=
word_and (p-n2w 24)%w (n2w 0-n2w 8)%w.
Lemma allocate_frame_below p (lower:word 64) :
w2n lower<=w2n p -> 24<=w2n (p-lower)%w ->
w2n (allocate_frame p)+24<=w2n p.
Proof.
intros L space. rewrite word_sub_w2n in space by (apply WORD_LS;assumption).
assert (sz:w2n (n2w 24:word 64)=24) by reflexivity.
assert (lt24:w2n (n2w 24:word 64)<=w2n p) by lia.
unfold allocate_frame,word_and;rewrite w2n_n2w,N.mod_small by
(eapply N.le_lt_trans;[apply N.land_le_l|apply w2n_lt]).
pose proof (N.land_le_l (w2n (p-n2w 24)%w) (w2n (n2w 0-n2w 8:word 64)%w)).
rewrite word_sub_w2n in * by (apply WORD_LS;assumption). lia.
Qed.
Lemma frame_slot_offset (q:word 64) i : w2n q+i<dimword 64 ->
w2n (q+n2w i)%w=w2n q+i.
Proof. intros B;unfold word_add;rewrite !w2n_n2w;rewrite (N.mod_small i) by lia.
rewrite N.mod_small;lia. Qed.
Lemma install_frame mem mem' floor base limit top outer ends q finish :
frames mem floor base limit top outer ends ->
q<>n2w 0 -> w2n q+16<dimword 64 ->
(ends<>[] -> w2n q+16<floor) ->
(forall a, a<>q -> a<>(q+n2w 8)%w -> a<>(q+n2w 16)%w -> mem' a=mem a) ->
mem' q=panSem.Word finish -> mem' (q+n2w 8)%w=panSem.Word outer ->
mem' (q+n2w 16)%w=panSem.Word top ->
cursor_offset base finish<=cursor_offset base outer ->
frames mem' (w2n q) base limit q finish (outer::ends).
Proof.
intros chain nz room below same M0 M8 M16 order.
assert (S8:w2n (q+n2w 8)%w=w2n q+8) by (apply frame_slot_offset;lia).
assert (S16:w2n (q+n2w 16)%w=w2n q+16) by (apply frame_slot_offset;lia).
cbn [frames];repeat split;try assumption;try lia. exists top;split;[exact M16|].
destruct ends as [|e rest];[exact chain|].
assert (sep:w2n q+16<floor) by (apply below;discriminate).
apply (protect_frames mem mem' floor (w2n q) base limit top outer (e::rest));[lia| |exact chain].
intros a A;apply same;intro E;subst a;lia.
Qed.
End Qz4a.

Module Qz4b.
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
Import Qz0.
Open Scope N_scope.

Import Qz1.

Import Qz2.
Import Ast.
Import string.

Import panProps.
Import Qz3 Qz5 Qz6 Qz4.

Import Qz7.
Import Qz8.


Import Qza Qz9 Qzb.
Local Opaque guest_table guestAst.



Import Qz15 Qz18 Qz1d Qz1c.
Import Qz14 Qz1e.
Import SourceSemantics.
Import HostMemory.
Import Qz1f.
Import ffi.
Import semanticsProps.
Local Opaque guest_table guestAst main_body startup_tree.

Import Qz20.
Import Qzc Qzf Qz21.

Import Qz22 Qz23.

Import Qz27 Qz2d Qz30 Qz31.
Import Qz25 Qz32 Qz33 Qz19.
Import Qz34 Qz13.
Local Transparent guest_table guestAst.
Import Qz37.
Import Qz3c.
Import Qz45 Qz39.
Import Qz46.
Local Abbreviation h := (strlit "h").
Definition header_value (a b flag:word 64) : panSem.v 64 := RStruct [ValWord a;ValWord b;ValWord flag].
Definition header_contract {F} := forall addr rem pc ls sh (s u:state 64 F) value,
mapped s -> lookup_code guest_table (strlit "rlp_item_header") [addr;ValWord rem]=Some(pc,(ls,sh)) ->
evaluate(pc,set_locals ls s)=(Some(panSem.Return value),u) ->
exists a b flag,value=header_value a b flag /\ fits_item rem a b.
Lemma ignore_call_result {a F} (s t:state a F) f args r :
evaluate(Call (Some(None,None)) f args,s)=(r,t) ->
match r with None=>locals t=locals s|Some(panSem.Return _)=>False|_=>True end.
Proof.
rewrite evaluate_eqn;cbn [evaluate_body].
destruct (extra.OPT_MMAP _ _) as [vs|];[|intros [= <- <-];exact Logic.I]. destruct (lookup_code _ _ _) as [[p [ls sh]]|];[|intros [= <- <-];exact Logic.I].
destruct (clock s=?0);[intros [= <- <-];exact Logic.I|]. rewrite fix_clock_evaluate.
destruct (evaluate(p,_)) as [[res|] u];[destruct res|];try (intros [= <- <-];exact Logic.I).
destruct (negb _);intros [= <- <-];simpl;auto.
Qed.
Lemma optional_call_result {F} (s t:state 64 F) g f args r :
evaluate(If g (Call (Some(None,None)) f args) panLang.Skip,s)=(r,t) ->
match r with None=>locals t=locals s|Some(panSem.Return _)=>False|_=>True end.
Proof. rewrite evaluate_eqn;cbn [evaluate_body];destruct (eval s g) as [[[w]|fs|n fs]|];try (intros [= <- <-];exact Logic.I).
destruct (negb _);[apply ignore_call_result|rewrite evaluate_eqn;cbn [evaluate_body];intros [= <- <-];reflexivity].
Qed.
Definition total_tail := match function_body guestFn_rlp_item_total with DecCall _ _ _ _ tail=>tail|_=>panLang.Skip end.
Lemma total_tail_returns {F} (s u:state 64 F) a b flag v :
FLOOKUP (locals s) h=Some(header_value a b flag) ->
evaluate(total_tail,s)=(Some(panSem.Return v),u) -> v=ValWord(a+b)%w.
Proof.
intros H E;unfold total_tail,function_body in E;cbn [guestFn_rlp_item_total body] in E.
rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite fix_clock_evaluate in E.
match type of E with context [evaluate(If ?g (Call _ ?f ?args) _,s)] =>
destruct (evaluate(If g (Call (Some(None,None)) f args) panLang.Skip,s)) as [r t] eqn:branch;
pose proof (optional_call_result _ _ _ _ _ _ branch) as post end.
destruct r as [res|];[destruct res;injection E as <- <- || discriminate;contradiction|].
rewrite evaluate_eqn in E;cbn [evaluate_body eval extra.OPT_MMAP] in E;rewrite post,H in E.
cbn [header_value] in E.
change ((if size_of_sh_with_ctxt (structs t) One <=? 32 then (Some(panSem.Return (ValWord(a+(b+n2w 0))%w)),empty_locals t) else (Some Error,t))=(Some(panSem.Return v),u)) in E.
destruct (_ <=? _) in E;[injection E as <- _;rewrite (proj1 WORD_ADD_0);reflexivity|discriminate].
Qed.
Lemma total_lookup : FLOOKUP guest_table (strlit "rlp_item_total")=
Some ([(strlit "p",One);(strlit "len",One)],(function_body guestFn_rlp_item_total,One)).
Proof. vm_compute;reflexivity. Qed.
Local Opaque guest_table.
Theorem total_from_header {F} : @header_contract F -> @rlp_total_contract F.
Proof.
intros Header addr rem pc ls sh s u value M L E. unfold lookup_code in L;rewrite total_lookup in L.
destruct (_ && _)%bool;[injection L as <- <- <-|discriminate].
set (entry:=set_locals _ s) in E.
assert (args:extra.OPT_MMAP (eval entry) [Var Local (strlit "p");Var Local (strlit "len")]=Some[addr;ValWord rem]).
{ cbn [eval extra.OPT_MMAP]. unfold entry;cbn [set_locals locals].
change (extra.OPT_MMAP (eval (set_locals (FEMPTY |+ (strlit "p",addr) |+ (strlit "len",ValWord rem)) s)) [Var Local (strlit "p");Var Local (strlit "len")]=Some[addr;ValWord rem]).
cbn [eval extra.OPT_MMAP set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity. }
change (evaluate (DecCall h (Comb[One;One;One]) (strlit "rlp_item_header")
[Var Local (strlit "p");Var Local (strlit "len")] total_tail,entry)=(Some(panSem.Return value),u)) in E.
rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite args in E.
change (code entry) with (code s) in E;rewrite (proj1 M) in E.
destruct (lookup_code _ _ _) as [[q [lc rt]]|] eqn:L;[|discriminate].
destruct (clock entry=?0);[discriminate|]. rewrite fix_clock_evaluate in E.
destruct (evaluate(q,set_locals lc (dec_clock entry))) as [[res|] z] eqn:run;[destruct res|discriminate];[discriminate|discriminate|discriminate|discriminate| |discriminate|discriminate].
match type of run with context [panSem.Return ?v] =>
destruct (Header addr rem q lc rt (dec_clock entry) z v M L run) as (a & b & flag & -> & fit) end.
destruct (_ && _)%bool;[|discriminate].
match type of E with context [evaluate(total_tail,?t)]=>set (st:=t) in *;destruct (evaluate(total_tail,st)) as [r tail_end] eqn:tail end.
injection E as -> _. assert (H:FLOOKUP (locals st) h=Some(header_value a b flag)).
{ unfold st;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity. }
exists (a+b)%w;split;[exact (total_tail_returns _ _ _ _ _ _ H tail)|].
destruct fit as [P B]. unfold word_add;rewrite w2n_n2w,N.mod_small by (pose proof (w2n_lt rem);lia);auto.
Qed.
End Qz4b.

Module Qz4c.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import option.
Import mlstring.
Import asm.
Import panLang.
Import panSem.
Import Ast.
Import Qz3 Qz5 Qz1 Qz39 Qz4b Qz46 Qz45 Qz48.
Open Scope N_scope.
Definition good_header rem v := exists a b flag,v=header_value a b flag /\ fits_item rem a b /\ (flag=n2w 0 \/ 0<w2n a).
Lemma length_prefix_positive (rem width:word 64) : rem<>n2w 0 ->
w2n width<=w2n (rem-n2w 1)%w -> 0<w2n (n2w 1+width)%w.
Proof. intros nz B;pose proof (single_byte_fits rem nz) as K;change (0<1 /\ 1<=w2n rem) in K.
rewrite word_sub_w2n in B by (apply WORD_LS;exact (proj2 K)).
change (w2n (n2w 1:word 64)) with 1 in B.
unfold word_add;rewrite w2n_n2w;change (w2n (n2w 1:word 64)) with 1.
pose proof (w2n_lt rem);rewrite N.mod_small by lia;lia.
Qed.
Lemma cmp_lower_false {F} (s:state 64 F) l r :
eval s (Cmp Lower l r)=Some(ValWord(n2w 0)) ->
exists x y,eval s l=Some(ValWord x) /\ eval s r=Some(ValWord y) /\ w2n y<=w2n x.
Proof. cbn [eval];destruct (eval s l) as [[[x]|fs|n fs]|], (eval s r) as [[[y]|ys|m ys]|];try discriminate.
cbn [word_cmp];rewrite word_lo_w2n;destruct (w2n x <? w2n y) eqn:O;[discriminate|];intro;exists x,y;apply N.ltb_ge in O;auto.
Qed.
Lemma cmp_zero_false {F} (s:state 64 F) e x :
eval s e=Some(ValWord x) -> eval s (Cmp Equal e (Const(n2w 0)))=Some(ValWord(n2w 0)) -> x<>n2w 0.
Proof. intros V;cbn [eval];rewrite V;intros E ->;discriminate. Qed.
Lemma check_header_body {F} (s:state 64 F) rem :
code s=guest_table -> has_word s (strlit "len") rem ->
checks s (function_body guestFn_rlp_item_header) (fun _=>False) (good_header rem).
Proof.
intros C Len;unfold function_body;cbn [guestFn_rlp_item_header body].
Ltac descend :=
cbv beta; lazymatch goal with
| |- checks _ (Seq _ _) _ _=>apply checks_seq;descend
| |- checks _ (If _ _ _) _ _=>apply checks_if;[intros ? ? ?|intro];descend
| |- checks _ (Dec _ _ _ _) _ _=>apply checks_dec;intros ? ?;descend
| |- checks _ (DecCall _ _ _ _ _) _ _=>apply checks_bind;intros ? ? ?;descend
| |- checks _ (Call _ _ _) _ _=>apply checks_fail;cbn [set_var set_locals code] in *;congruence
| |- checks _ panLang.Skip _ _=>apply checks_skip;descend
| |- checks _ (panLang.Return _) _ _=>apply checks_ret;intros result Val
end.
descend.
all: assert (Nonzero:rem<>n2w 0) by (exact (cmp_zero_false s (Var Local (strlit "len")) rem Len H)).
all: repeat match goal with
| G:eval _ (Cmp Lower (Op Sub _) (Var Local _))=Some(ValWord(n2w 0)) |- _ =>
let x:=fresh "available" in let y:=fresh "size" in let X:=fresh "Avail" in let Y:=fresh "Size" in let B:=fresh "Bound" in
destruct (cmp_lower_false _ _ _ G) as (x & y & X & Y & B);clear G
end.
all: unfold has_word in Len.
Ltac local_evals Len E := cbn [eval extra.OPT_MMAP set_var set_locals locals] in E;repeat rewrite FLOOKUP_UPDATE in E;repeat match type of E with context [decide (?x = ?y)]=>destruct (decide (x=y)) in E;try congruence end;try rewrite Len in E;cbn [OPTION_BIND] in E.
all: repeat match goal with G:eval _ (Var Local _) = Some(ValWord _) |- _=>local_evals Len G end.
all: repeat match goal with G:Some ?v=Some (ValWord ?w) |- _=>is_var v;injection G as -> end.
all: repeat match goal with G:eval _ (Op Sub _) = Some(ValWord _) |- _=>local_evals Len G end.
all: local_evals Len Val.
all: repeat match goal with
| G:_=Some(ValWord ?available) |- _=>is_var available;
first [change (Some(ValWord(rem-n2w 1)%w)=Some(ValWord available)) in G;injection G as <-
|match goal with D:w2n ?width<=_ |- _=>change (Some(ValWord(rem-n2w 1-width)%w)=Some(ValWord available)) in G;injection G as <- end]
end.
all: first [
change (Some(header_value (n2w 0) (n2w 1) (n2w 0))=Some result) in Val;injection Val as <-;
exists (n2w 0),(n2w 1),(n2w 0);split;[reflexivity|split;[apply single_byte_fits,Nonzero|left;reflexivity]]
|match goal with B:w2n ?size <= _ |- _ =>
first [change (Some(header_value (n2w 1) size (n2w 0))=Some result) in Val
|change (Some(header_value (n2w 1) size (n2w 1))=Some result) in Val];
injection Val as <-;do 3 eexists;split;[reflexivity|split;[apply short_item_fits;assumption|right;reflexivity]] end
|match goal with B:w2n ?size<=_,W:w2n ?width<=_ |- _ =>
first [change (Some(header_value (n2w 1+(width+n2w 0))%w size (n2w 0))=Some result) in Val
|change (Some(header_value (n2w 1+(width+n2w 0))%w size (n2w 1))=Some result) in Val];
injection Val as <-;rewrite (proj1 WORD_ADD_0);do 3 eexists;split;[reflexivity|split;[apply long_item_fits;assumption|right;exact (length_prefix_positive rem width Nonzero W)]] end].
Qed.

Lemma header_lookup : FLOOKUP guest_table (strlit "rlp_item_header")=
Some ([(strlit "p",One);(strlit "len",One)],(function_body guestFn_rlp_item_header,Comb [One;One;One])).
Proof. vm_compute;reflexivity. Qed.
Local Opaque guest_table.
Theorem guest_header_result {F} : forall addr rem pc ls sh (s u:state 64 F) value,
Qz18.mapped s -> lookup_code guest_table (strlit "rlp_item_header") [addr;ValWord rem]=Some(pc,(ls,sh)) ->
evaluate(pc,set_locals ls s)=(Some(panSem.Return value),u) -> good_header rem value.
Proof.
intros addr rem pc ls sh s u v M L E. unfold lookup_code in L;rewrite header_lookup in L.
destruct (_ && _)%bool;[injection L as <- <- <-|discriminate].
match type of E with evaluate (_,?t)=_=>set (entry:=t) in * end.
assert (V:has_word entry (strlit "len") rem).
{ change (FLOOKUP (FEMPTY |+ (strlit "p",addr) |+ (strlit "len",ValWord rem)) (strlit "len")=Some(ValWord rem));rewrite FLOOKUP_UPDATE;reflexivity. }
exact (check_header_body entry rem (proj1 M) V _ _ E).
Qed.
Theorem header_returns_fitting_item {F} : @header_contract F.
Proof. intros a l pc ls sh s u v M L E;destruct (guest_header_result a l pc ls sh s u v M L E) as (x & y & z & V & B & _);exists x,y,z;auto. Qed.
Theorem guest_count_advances {F} : @count_advances F.
Proof. apply rlp_total_advances,total_from_header,header_returns_fitting_item. Qed.
End Qz4c.

Module Qz4d.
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
Import Qz49 Qz4a Qz1 Qz4c Qz3 Qz5.
Open Scope N_scope.

Lemma returned_decl {F} name sh e p (s t:state 64 F) value :
evaluate(Dec name sh e p,s)=(Some(panSem.Return value),t) ->
exists v u,eval s e=Some v /\ evaluate(p,set_var name v s)=(Some(panSem.Return value),u) /\
t=set_locals (res_var (locals u) (name,FLOOKUP (locals s) name)) u.
Proof.
rewrite evaluate_eqn;cbn [evaluate_body]. destruct (eval s e) as [v|];[|discriminate].
destruct (bool_decide _);[|discriminate]. destruct (evaluate(p,_)) as [r u] eqn:B.
intros [= -> <-];exists v,u;auto.
Qed.

Local Opaque guest_table evaluate.
Lemma after_trap_guard {F} g args tail (s t:state 64 F) value :
code s=guest_table ->
evaluate(Seq (If g (Call (Some(None,None)) (strlit "trap_with") args) panLang.Skip) tail,s)=(Some(panSem.Return value),t) ->
eval s g=Some(ValWord(n2w 0)) /\ evaluate(tail,s)=(Some(panSem.Return value),t).
Proof.
intros C E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite fix_clock_evaluate in E.
rewrite (evaluate_eqn (If _ _ _)) in E;cbn [evaluate_body] in E.
destruct (eval s g) as [[[w]|fs|n fs]|] eqn:G;try discriminate E.
destruct (bool_decide (w=n2w 0)) eqn:Z;cbn [negb] in E.
- apply bool_decide_spec in Z;subst w;rewrite (evaluate_eqn panLang.Skip) in E;split;[reflexivity|exact E].
- destruct (evaluate(Call _ _ _,s)) as [r u] eqn:B;pose proof (trap_no_success _ _ _ _ C B) as bad.
destruct r as [res|];[destruct res|];try contradiction;discriminate E.
Qed.

Lemma scratch_update_return {F} (s t:state 64 F) q value :
has_word s (strlit "q") q ->
evaluate(Seq (Assign Global (strlit "scratch_ptr") (Var Local (strlit "q")))
(panLang.Return (Var Local (strlit "q"))),s)=(Some(panSem.Return value),t) ->
value=ValWord q /\ memory t=memory s /\ globals t=globals s |+ (strlit "scratch_ptr",ValWord q).
Proof.
intros Q E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite fix_clock_evaluate in E.
rewrite (evaluate_eqn (Assign _ _ _)) in E;cbn [evaluate_body eval] in E;rewrite Q in E.
destruct (is_valid_value _ _ _ _);[|discriminate E].
rewrite (evaluate_eqn (panLang.Return _)) in E;cbn [evaluate_body eval set_kvar set_global globals locals set_globals] in E.
rewrite Q in E;destruct (_<=?_) in E;[injection E as <- <-;auto|discriminate E].
Qed.

Lemma subtract_inputs {F} (s:state 64 F) x y z :
eval s (Op Sub [x;y])=Some(ValWord z) ->
exists a b,eval s x=Some(ValWord a) /\ eval s y=Some(ValWord b) /\ z=(a-b)%w.
Proof.
cbn [eval extra.OPT_MMAP];destruct (eval s x) as [[[a]|xs|nm xs]|],
(eval s y) as [[[b]|ys|nm' ys]|];try discriminate.
intros [= <-];exists a,b;auto.
Qed.

Theorem scratch_frame_return {F} (s t:state 64 F) value :
code s=guest_table -> has_word s (strlit "n") (n2w 24) ->
evaluate(function_body guestFn_scratch_alloc,s)=(Some(panSem.Return value),t) ->
exists p low, let q:=allocate_frame p in
FLOOKUP (globals s) (strlit "scratch_ptr")=Some(ValWord p) /\
FLOOKUP (globals s) (strlit "frame_mem_ptr")=Some(ValWord low) /\
w2n low<=w2n q /\ (w2n low<=w2n p -> w2n q+24<=w2n p) /\
value=ValWord q /\ memory t=memory s /\ globals t=globals s |+ (strlit "scratch_ptr",ValWord q).
Proof.
intros Table Narg E;unfold function_body in E;cbn [guestFn_scratch_alloc body] in E.
destruct (returned_decl _ _ _ _ _ _ _ E) as (pv & u & P0 & U & ->).
apply after_trap_guard in U;[|exact Table];destruct U as [first D].
destruct (cmp_lower_false _ _ _ first) as (avail & size & Diff & Size & space).
destruct (subtract_inputs _ _ _ _ Diff) as (p & low & P & Low & ->).
cbn [eval set_var set_locals locals] in P,Size;rewrite FLOOKUP_UPDATE in P,Size.
change (Some pv=Some(ValWord p)) in P;injection P as ->.
change (FLOOKUP (locals s) (strlit "n")=Some(ValWord size)) in Size.
rewrite Narg in Size;injection Size as <-.
destruct (returned_decl _ _ _ _ _ _ _ D) as (qv & v & Q & V & ->).
cbn [eval extra.OPT_MMAP set_var set_locals locals] in Q.
rewrite !FLOOKUP_UPDATE in Q.
cbn in Q;rewrite Narg in Q.
change (Some(ValWord (allocate_frame p))=Some qv) in Q;injection Q as <-.
apply after_trap_guard in V;[|exact Table];destruct V as [second R].
destruct (cmp_lower_false _ _ _ second) as (q & low' & Qv & L' & guard).
cbn [eval set_var set_locals locals] in Qv;rewrite FLOOKUP_UPDATE in Qv.
change (Some(ValWord(allocate_frame p))=Some(ValWord q)) in Qv;injection Qv as <-.
change (FLOOKUP (globals s) (strlit "frame_mem_ptr")=Some(ValWord low)) in Low.
change (FLOOKUP (globals s) (strlit "frame_mem_ptr")=Some(ValWord low')) in L';rewrite Low in L';injection L' as <-.
apply (scratch_update_return _ _ (allocate_frame p) _) in R.
- exists p,low;cbn zeta;split;[exact P0|split;[exact Low|split;[exact guard|split;[|exact R]]]].
intro lp;apply (allocate_frame_below _ low lp);exact space.
- unfold has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
Qed.
End Qz4d.

Module Qz4e.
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
Import Qz49 Qz4a Qz1 Qz4c Qz3 Qz5.
Open Scope N_scope.

Import Qz4d.

Definition scratch_base (bytes p:word 64) := word_and (p-bytes)%w (n2w 0-n2w 8)%w.
Lemma scratch_base_decreases bytes p low : w2n low<=w2n p -> w2n bytes<=w2n(p-low)%w ->
w2n (scratch_base bytes p)+w2n bytes<=w2n p.
Proof.
intros L space;rewrite word_sub_w2n in space by (apply WORD_LS;assumption).
unfold scratch_base,word_and;rewrite w2n_n2w,N.mod_small by
(eapply N.le_lt_trans;[apply N.land_le_l|apply w2n_lt]).
pose proof (N.land_le_l (w2n(p-bytes)%w) (w2n (n2w 0-n2w 8:word 64)%w)) as B.
rewrite word_sub_w2n in * by (apply WORD_LS;lia);lia.
Qed.
Theorem scratch_sized_return {F} (bytes:word 64) (s t:state 64 F) value :
code s=guest_table -> has_word s (strlit "n") bytes ->
evaluate(function_body guestFn_scratch_alloc,s)=(Some(panSem.Return value),t) ->
exists p low, let q:=scratch_base bytes p in
FLOOKUP (globals s) (strlit "scratch_ptr")=Some(ValWord p) /\
FLOOKUP (globals s) (strlit "frame_mem_ptr")=Some(ValWord low) /\
w2n low<=w2n q /\ (w2n low<=w2n p -> w2n q+w2n bytes<=w2n p) /\
value=ValWord q /\ memory t=memory s /\ globals t=globals s |+ (strlit "scratch_ptr",ValWord q).
Proof.
intros Table Narg E;unfold function_body in E;cbn [guestFn_scratch_alloc body] in E.
destruct (returned_decl _ _ _ _ _ _ _ E) as (pv & u & P0 & U & ->).
apply after_trap_guard in U;[|exact Table];destruct U as [first D].
destruct (cmp_lower_false _ _ _ first) as (avail & size & Diff & Size & space).
destruct (subtract_inputs _ _ _ _ Diff) as (p & low & P & Low & ->).
cbn [eval set_var set_locals locals] in P,Size;rewrite FLOOKUP_UPDATE in P,Size.
change (Some pv=Some(ValWord p)) in P;injection P as ->.
change (FLOOKUP (locals s) (strlit "n")=Some(ValWord size)) in Size.
rewrite Narg in Size;injection Size as <-.
destruct (returned_decl _ _ _ _ _ _ _ D) as (qv & v & Q & V & ->).
cbn [eval extra.OPT_MMAP set_var set_locals locals] in Q.
rewrite !FLOOKUP_UPDATE in Q.
cbn in Q;rewrite Narg in Q.
change (Some(ValWord (scratch_base bytes p))=Some qv) in Q;injection Q as <-.
apply after_trap_guard in V;[|exact Table];destruct V as [second R].
destruct (cmp_lower_false _ _ _ second) as (q & low' & Qv & L' & guard).
cbn [eval set_var set_locals locals] in Qv;rewrite FLOOKUP_UPDATE in Qv.
change (Some(ValWord(scratch_base bytes p))=Some(ValWord q)) in Qv;injection Qv as <-.
change (FLOOKUP (globals s) (strlit "frame_mem_ptr")=Some(ValWord low)) in Low.
change (FLOOKUP (globals s) (strlit "frame_mem_ptr")=Some(ValWord low')) in L';rewrite Low in L';injection L' as <-.
apply (scratch_update_return _ _ (scratch_base bytes p) _) in R.
- exists p,low;cbn zeta;split;[exact P0|split;[exact Low|split;[exact guard|split;[|exact R]]]].
intro lp;apply (scratch_base_decreases bytes p low lp);exact space.
- unfold has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
Qed.

Lemma scratch_lookup_sized : FLOOKUP guest_table (strlit "scratch_alloc") =
Some ([(strlit "n",One)],(function_body guestFn_scratch_alloc,One)).
Proof. vm_compute;reflexivity. Qed.

Lemma guest_witness_allocation {F} pc ls sh (s t:state 64 F) value :
code s=guest_table ->
lookup_code guest_table (strlit "scratch_alloc") [ValWord(n2w 88)]=Some(pc,(ls,sh)) ->
evaluate(pc,set_locals ls s)=(Some(panSem.Return value),t) ->
exists p low q,
FLOOKUP (globals s) (strlit "scratch_ptr")=Some(ValWord p) /\
FLOOKUP (globals s) (strlit "frame_mem_ptr")=Some(ValWord low) /\
w2n low<=w2n q /\ (w2n low<=w2n p -> w2n q+88<=w2n p) /\
value=ValWord q /\ memory t=memory s /\ globals t=globals s |+ (strlit "scratch_ptr",ValWord q).
Proof.
intros C L E;unfold lookup_code in L;rewrite scratch_lookup_sized in L;destruct (_ && _)%bool;[|discriminate];injection L as <- <- <-.
apply (scratch_sized_return (n2w 88) _ _ _) in E;[|exact C|unfold has_word;change (FLOOKUP (FEMPTY |+ (strlit "n",ValWord(n2w 88:word 64))) (strlit "n")=Some(ValWord(n2w 88)));rewrite FLOOKUP_UPDATE;reflexivity].
destruct E as (p & low & H);exists p,low,(scratch_base (n2w 88) p);exact H.
Qed.
End Qz4e.

Module Qz4f.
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
Import Qz49 Qz4a Qz1 Qz4c Qz3 Qz5.
Open Scope N_scope.

Import Qz4d.

Import alignment.
Definition heap_limit : word 64 := n2w 2952790016.
Definition heap_next (p n:word 64) := align 3 (p+(n+n2w 7))%w.
Lemma heap_next_room p n : w2n p<=w2n heap_limit -> w2n n<=w2n (heap_limit-p)%w ->
w2n p+w2n n<=w2n (heap_next p n).
Proof.
intros P Narg;rewrite word_sub_w2n in Narg by (apply WORD_LS;assumption).
change (w2n heap_limit) with 2952790016 in *;unfold heap_next;rewrite w2n_align.
unfold word_add;rewrite !w2n_n2w;change (w2n(n2w 7:word 64)) with 7;change (dimword 64) with 18446744073709551616.
rewrite !N.mod_small by lia;change (2^3) with 8;pose proof (N.div_mod (w2n p+(w2n n+7)) 8 ltac:(discriminate));pose proof (N.mod_lt (w2n p+(w2n n+7)) 8 ltac:(discriminate));lia.
Qed.
Lemma heap_finish {F} (s t:state 64 F) p q value :
has_word s (strlit "p") p -> has_word s (strlit "q") q ->
evaluate(Seq (Assign Global (strlit "heap_ptr") (Var Local (strlit "q")))
(panLang.Return (Var Local (strlit "p"))),s)=(Some(panSem.Return value),t) ->
value=ValWord p /\ memory t=memory s /\ globals t=globals s |+ (strlit "heap_ptr",ValWord q).
Proof.
intros P Q E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite fix_clock_evaluate in E.
rewrite (evaluate_eqn (Assign _ _ _)) in E;cbn [evaluate_body eval] in E;rewrite Q in E.
destruct (is_valid_value _ _ _ _);[|discriminate E].
rewrite (evaluate_eqn (panLang.Return _)) in E;cbn [evaluate_body eval set_kvar set_global globals locals set_globals] in E.
rewrite P in E;destruct (_<=?_) in E;[injection E as <- <-;auto|discriminate E].
Qed.
Lemma heap_alloc_return {F} (s t:state 64 F) bytes value :
code s=guest_table -> has_word s (strlit "n") bytes ->
evaluate(function_body guestFn_alloc,s)=(Some(panSem.Return value),t) ->
exists p, let q:=heap_next p bytes in
FLOOKUP (globals s) (strlit "heap_ptr")=Some(ValWord p) /\
(w2n p<=w2n heap_limit -> w2n p+w2n bytes<=w2n q) /\ w2n q<=w2n heap_limit /\
value=ValWord p /\ memory t=memory s /\ globals t=globals s |+ (strlit "heap_ptr",ValWord q).
Proof.
intros C Narg E;unfold function_body in E;cbn [guestFn_alloc body] in E.
destruct (returned_decl _ _ _ _ _ _ _ E) as (pv & u & P0 & U & ->).
apply after_trap_guard in U;[|exact C];destruct U as [first D].
destruct (cmp_lower_false _ _ _ first) as (avail & n & Diff & Size & space).
destruct (subtract_inputs _ _ _ _ Diff) as (lim & p & Lim & P & ->).
injection Lim as <-;cbn [eval set_var set_locals locals] in P,Size;rewrite FLOOKUP_UPDATE in P,Size.
change (Some pv=Some(ValWord p)) in P;injection P as ->.
change (FLOOKUP (locals s) (strlit "n")=Some(ValWord n)) in Size;rewrite Narg in Size;injection Size as <-.
destruct (returned_decl _ _ _ _ _ _ _ D) as (qv & v & Q & V & ->).
cbn [eval extra.OPT_MMAP set_var set_locals locals] in Q;rewrite !FLOOKUP_UPDATE in Q;cbn in Q;rewrite Narg in Q.
assert (qv=ValWord(heap_next p bytes)).
{ unfold heap_next;rewrite align_bitwise_and;injection Q as <-;reflexivity. }
subst qv;apply after_trap_guard in V;[|exact C];destruct V as [second R].
destruct (cmp_lower_false _ _ _ second) as (upper & next & Ub & Next & order);injection Ub as <-.
cbn [eval set_var set_locals locals] in Next;rewrite FLOOKUP_UPDATE in Next;injection Next as <-.
exists p;cbn zeta;split;[exact P0|split;[intro safe;apply heap_next_room;assumption|split;[exact order|]]].
apply (heap_finish _ _ p (heap_next p bytes) _) in R;[exact R| |];unfold has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity.
Qed.
End Qz4f.

Module Qz50.
Import Base Classical.
Import words.
Import lemmas.
Import panLang.
Import panSem.
Import SourceSemantics.
Import Qz4a Qz3a Qz16.
Open Scope N_scope.

Lemma stored_word {F} (s t:state 64 F) a e addr w :
eval s a=Some (ValWord addr) -> eval s e=Some (ValWord w) ->
evaluate(Store a e,s)=(None,t) ->
memaddrs s addr /\ memory t addr=Word w /\
(forall x,x<>addr -> memory t x=memory s x).
Proof.
intros A W E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite A,W in E.
cbn [ValWord flatten mem_stores] in E;unfold mem_store in E.
destruct (classical_dec (pred_set.IN addr (memaddrs s))) as [inside|];[|discriminate E].
injection E as <-. split;[exact inside|]. cbn [memory set_memory].
split;[rewrite combin.APPLY_UPDATE_THM;destruct (decide _);congruence|].
intros x X;rewrite combin.APPLY_UPDATE_THM;destruct (decide _);congruence.
Qed.

Lemma stored_frame {F} (s u v t:state 64 F) a0 a8 a16 v0 v8 v16
q finish outer top floor base limit ends :
memaddrs s=ordinaryDomain ->
frames (memory s) floor base limit top outer ends ->
(ends<>[] -> w2n q+16<floor) ->
cursor_offset base finish<=cursor_offset base outer ->
eval s a0=Some(ValWord q) -> eval s v0=Some(ValWord finish) ->
evaluate(Store a0 v0,s)=(None,u) ->
eval u a8=Some(ValWord (q+n2w 8)%w) -> eval u v8=Some(ValWord outer) ->
evaluate(Store a8 v8,u)=(None,v) ->
eval v a16=Some(ValWord (q+n2w 16)%w) -> eval v v16=Some(ValWord top) ->
evaluate(Store a16 v16,v)=(None,t) ->
frames (memory t) (w2n q) base limit q finish (outer::ends).
Proof.
intros dom chain sep order A0 V0 E0 A8 V8 E8 A16 V16 E16.
destruct (stored_word _ _ _ _ _ _ A0 V0 E0) as [in0 [M0 U0]].
destruct (stored_word _ _ _ _ _ _ A8 V8 E8) as [_ [M8 U8]].
destruct (stored_word _ _ _ _ _ _ A16 V16 E16) as [_ [M16 U16]].
rewrite dom in in0. destruct (ordinary_cell _ in0) as [lo hi].
change (2701131776<=w2n q) in lo. change (w2n q+8<=33806089704) in hi.
assert (room:w2n q+16<dimword 64) by (change (w2n q+16<18446744073709551616);lia).
assert (S8:w2n (q+n2w 8)%w=w2n q+8) by (apply frame_slot_offset;lia).
assert (S16:w2n (q+n2w 16)%w=w2n q+16) by (apply frame_slot_offset;lia).
assert (D08:q<>(q+n2w 8)%w) by (intros E;apply (f_equal w2n) in E;lia).
assert (D016:q<>(q+n2w 16)%w) by (intros E;apply (f_equal w2n) in E;lia).
assert (D816:(q+n2w 8)%w<>(q+n2w 16)%w) by (intros E;apply (f_equal w2n) in E;lia).
apply (install_frame _ _ _ _ _ _ _ _ _ _ chain);try assumption.
- intro Z;subst q;discriminate lo || (change (2701131776<=0) in lo;lia).
- intros x X Y Z;rewrite U16,U8,U0 by assumption;reflexivity.
- rewrite U16,U8 by assumption;exact M0.
- rewrite U16 by assumption;exact M8.
Qed.
End Qz50.

Module Qz51.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import SourceSemantics.
Import Qz1 Qz3a Qz50 Qz3f Qz1c Qz3d.
Open Scope N_scope.

Definition local_word name : exp 64 := Var Local (strlit name).
Definition save_frame := Seq (Store (local_word "rec") (local_word "after"))
(Seq (Store (increment (strlit "rec") (n2w 8)) (local_word "end"))
(Seq (Store (increment (strlit "rec") (n2w 16)) (local_word "top"))
(Seq (Assign Local (strlit "top") (local_word "rec"))
(Seq (Assign Local (strlit "pos") (local_word "payload"))
(Assign Local (strlit "end") (local_word "after")))))).



Lemma store_keeps_bindings {F} (s t:state 64 F) a e :
evaluate(Store a e,s)=(None,t) -> locals t=locals s /\ globals t=globals s.
Proof.
rewrite evaluate_eqn;cbn [evaluate_body].
destruct (eval s a) as [[[w]|fs|nm fs]|],(eval s e) as [val|];try discriminate.
destruct (mem_stores _ _ _ _);[intros [= <-];auto|discriminate].
Qed.
Lemma assign_from_word {F} (s t:state 64 F) dst src w :
has_word s src w ->
evaluate(Assign Local dst (Var Local src),s)=(None,t) ->
t=set_var dst (ValWord w) s.
Proof.
intros H E;rewrite evaluate_eqn in E;cbn [evaluate_body eval] in E;rewrite H in E.
destruct (is_valid_value _ _ _ _);[injection E as <-;reflexivity|discriminate E].
Qed.

Theorem save_frame_state {F} (s t:state 64 F) q payload after finish top floor base limit ends :
memaddrs s=ordinaryDomain -> frames (memory s) floor base limit top finish ends ->
(ends<>[] -> w2n q+16<floor) -> stack_floor s (w2n q) ->
cursor_offset base payload<=cursor_offset base after ->
cursor_offset base after<=cursor_offset base finish ->
has_word s (strlit "rec") q -> has_word s (strlit "after") after ->
has_word s (strlit "end") finish -> has_word s (strlit "top") top ->
has_word s (strlit "payload") payload ->
evaluate(save_frame,s)=(None,t) ->
running_parser t base limit payload after q (w2n q) (finish::ends).
Proof.
intros D Fm gap Fl PA AF Q A E T P B.
destruct (seq_done _ _ _ _ B) as (s1 & W0 & B1).
destruct (seq_done _ _ _ _ B1) as (s2 & W8 & B2).
destruct (seq_done _ _ _ _ B2) as (s3 & W16 & B3).
destruct (seq_done _ _ _ _ B3) as (s4 & Top & B4).
destruct (seq_done _ _ _ _ B4) as (s5 & Pos & End).
destruct (store_keeps_bindings _ _ _ _ W0) as [L1 G1].
destruct (store_keeps_bindings _ _ _ _ W8) as [L2 G2].
destruct (store_keeps_bindings _ _ _ _ W16) as [L3 G3].
assert (S:frames (memory s3) (w2n q) base limit q after (finish::ends)).
{ eapply (stored_frame s s1 s2 s3 (local_word "rec") (increment (strlit "rec") (n2w 8)) (increment (strlit "rec") (n2w 16)) (local_word "after") (local_word "end") (local_word "top"));try eassumption;try exact Q;try exact A.
- apply increment_eval;unfold has_word;rewrite L1;exact Q.
- change (has_word s1 (strlit "end") finish);unfold has_word;rewrite L1;exact E.
- apply increment_eval;unfold has_word;rewrite L2,L1;exact Q.
- change (has_word s2 (strlit "top") top);unfold has_word;rewrite L2,L1;exact T. }
apply (assign_from_word _ _ _ _ q) in Top;[subst s4|unfold has_word;rewrite L3,L2,L1;exact Q].
apply (assign_from_word _ _ _ _ payload) in Pos;[subst s5|unfold has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE,L3,L2,L1;exact P].
apply (assign_from_word _ _ _ _ after) in End;[subst t|unfold has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE,L3,L2,L1;exact A].
unfold running_parser,has_word;cbn [locals set_var set_locals];rewrite !FLOOKUP_UPDATE.
split;[reflexivity|split;[reflexivity|split;[reflexivity|split;[exact PA|split;[exact S|]]]]]. intros _. unfold stack_floor in *.
cbn [set_var set_locals globals];rewrite G3,G2,G1;exact Fl.
Qed.
End Qz51.

Module Qz52.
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
Import Qz49 Qz4a Qz1 Qz4c Qz3 Qz5.
Open Scope N_scope.

Import Qz3f.
Import Qz51 Qz4d Qz40 Qz3a Qz18.
Definition allocate_and_save := DecCall (strlit "rec") One (strlit "scratch_alloc") [Const(n2w 24)] save_frame.
Lemma scratch_lookup : FLOOKUP guest_table (strlit "scratch_alloc")=
Some ([(strlit "n",One)],(function_body guestFn_scratch_alloc,One)).
Proof. vm_compute;reflexivity. Qed.
Local Opaque guest_table evaluate.
Theorem allocate_and_save_state {F} (s t:state 64 F) base limit pos finish top floor ends payload after :
mapped s -> running_parser s base limit pos finish top floor ends ->
has_word s (strlit "payload") payload -> has_word s (strlit "after") after ->
cursor_offset base payload<=cursor_offset base after ->
cursor_offset base after<=cursor_offset base finish ->
evaluate(allocate_and_save,s)=(None,t) ->
exists q,running_parser t base limit payload after q (w2n q) (finish::ends).
Proof.
intros M (Pos & End & Top & ord & chain & Floor) Payload After PA AF E.
destruct (normal_bind _ _ _ _ _ _ _ E) as (vs & b & ls & sh & ret & z & u & Args & Look & B & U & ->).
change (Some [ValWord (n2w 24)]=Some vs) in Args;injection Args as <-.
rewrite (proj1 M) in Look;unfold lookup_code in Look;rewrite scratch_lookup in Look.
destruct (_ && _)%bool;[injection Look as <- <- <-|discriminate Look].
match type of B with evaluate(_,?s)=_=>set (entry:=s) in B end.
assert (Narg:has_word entry (strlit "n") (n2w 24)).
{ change (FLOOKUP (FEMPTY |+ (strlit "n",ValWord(n2w 24:word 64))) (strlit "n")=Some(ValWord(n2w 24:word 64)));rewrite FLOOKUP_UPDATE;reflexivity. }
pose proof (scratch_frame_return entry z ret (proj1 M) Narg B) as
(p & low & Ptr & Low & safe & space & -> & Mem & Globals).
set (q:=allocate_frame p) in *.
assert (sep:ends<>[] -> w2n q+16<floor).
{ intro nonempty;destruct (Floor nonempty) as (ptr & lower & Hp & Hl & Eq & Le).
cbn [entry globals set_locals dec_clock set_clock] in Ptr,Low;rewrite Hp in Ptr;injection Ptr as ->.
rewrite Hl in Low;injection Low as ->. specialize (space ltac:(lia));lia. }
exists q;apply leave_running;[repeat split;discriminate|].
match type of U with evaluate(_,?s)=_=>set (start:=s) in U end.
assert (Dom:mapped z) by (eapply mapped_preserved;[exact B|exact M]).
apply (save_frame_state start u q payload after finish top floor base limit ends);try assumption.
- exact (proj2 Dom).
- change (frames (memory z) floor base limit top finish ends);rewrite Mem;exact chain.
- exists q,low;cbn [start globals set_var set_locals];rewrite Globals.
cbn [entry globals set_locals dec_clock set_clock];rewrite !FLOOKUP_UPDATE;auto.
- unfold has_word,start;cbn [set_locals set_var locals];rewrite FLOOKUP_UPDATE;reflexivity.
Qed.
End Qz52.

Module Qz53.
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
Import Qz49 Qz4a Qz1 Qz4c Qz3 Qz5.
Open Scope N_scope.

Import Qz3f.
Import Qz51 Qz4d Qz40 Qz3a Qz18.
Import Qz52 Qz4b Qz39.
Definition enter_or_advance := If (Cmp NotEqual (RField 2 (local_word "h")) (Const(n2w 0)))
allocate_and_save (Assign Local (strlit "pos") (local_word "after")).


Theorem decision_descends {F} (s t:state 64 F) base limit pos finish top floor ends h b flag :
mapped s -> running_parser s base limit pos finish top floor ends ->
FLOOKUP (locals s) (strlit "h")=Some(header_value h b flag) ->
has_word s (strlit "payload") (pos+h)%w -> has_word s (strlit "after") (pos+h+b)%w ->
fits_item (finish-pos)%w h b -> (flag=n2w 0 \/ 0<w2n h) ->
evaluate(enter_or_advance,s)=(None,t) ->
exists pos' finish' top' floor' ends',
running_parser t base limit pos' finish' top' floor' ends' /\
live_rank base limit pos' ends'<live_rank base limit pos ends.
Proof.
intros M I H P A fit tagged E.
destruct I as (Pos & End & Top & L & stack & Floor).
pose proof (frames_end_le _ _ _ _ _ _ _ stack) as U.
destruct (descend_or_skip_rank _ _ _ _ (N.of_nat (List.length ends)) _ _ _ L U fit tagged) as [skip push].
destruct (item_offsets _ _ _ _ _ L fit) as (o1 & o2 & o3).
rewrite (evaluate_eqn enter_or_advance) in E;cbn [enter_or_advance evaluate_body eval local_word] in E;rewrite H in E.
change ((if negb (bool_decide ((if negb (bool_decide (flag=n2w 0)) then n2w 1 else n2w 0:word 64)=n2w 0))
then evaluate(allocate_and_save,s) else evaluate(Assign Local (strlit "pos") (local_word "after"),s))=(None,t)) in E.
destruct (bool_decide (flag=n2w 0)) eqn:Z.
- change (evaluate(Assign Local (strlit "pos") (local_word "after"),s)=(None,t)) in E.
apply (assign_from_word _ _ _ _ _ A) in E;subst t.
exists (pos+h+b)%w,finish,top,floor,ends;split;[|exact skip].
unfold running_parser,has_word;cbn [locals set_var set_locals];rewrite !FLOOKUP_UPDATE.
repeat split;try reflexivity;assumption.
- assert (nz:flag<>n2w 0) by (intros ->;discriminate Z).
change (evaluate(allocate_and_save,s)=(None,t)) in E.
destruct (allocate_and_save_state s t base limit pos finish top floor ends _ _ M ltac:(unfold running_parser;auto 8) P A ltac:(lia) o3 E) as [q I].
exists (pos+h)%w,(pos+h+b)%w,q,(w2n q),(finish::ends);split;[exact I|].
unfold live_rank;cbn [List.length];rewrite Nat2N.inj_succ.
specialize (push nz);unfold parser_rank in *;lia.
Qed.
End Qz53.

Module Qz54.
Import Base Classical.
Import string.
Import finite_map.
Import words.

Import mlstring.
Import panLang.
Import panSem panProps.
Import Qz5.
Open Scope N_scope.

Fixpoint read_only allow (p:prog 64) : bool :=
match p with
| Skip | Assign Local _ _ | panLang.Return _ | Raise _ _ =>true
| Seq p q | If _ p q=>read_only allow p && read_only allow q
| While _ p | Dec _ _ _ p=>read_only allow p
| Call (Some(None,None)) f _=>allow f
| DecCall _ _ f _ p=>allow f && read_only allow p
| _=>false end.

Definition state_frame {F} (s:state 64 F) := set_clock 0 (set_locals FEMPTY s).
Section Observation.
Context {F Obs:Type} (observe:state 64 F->Obs).
Definition preserves_observation p := forall (s t:state 64 F) r,code s=guest_table ->
evaluate(p,s)=(r,t) -> observe (state_frame t)=observe (state_frame s).
Definition observed_call f := forall (vs:list (v 64)) p ls sh,
lookup_code guest_table f vs=Some(p,(ls,sh)) -> preserves_observation p.
Definition observed_env (allow:mlstring->bool) := forall f,allow f=true -> observed_call f.
Lemma while_preserves_observation g body : preserves_observation body -> preserves_observation (While g body).
Proof.
intros P s;remember (clock s) as fuel eqn:rank;revert s rank.
induction fuel as [fuel IH] using (well_founded_induction N.lt_wf_0).
intros s rank t r C E;subst fuel.
rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite fix_clock_evaluate in E.
destruct (eval s g) as [[[w]|fs|n fs]|];[|injection E as <- <-;reflexivity|injection E as <- <-;reflexivity|injection E as <- <-;reflexivity].
destruct (negb _);[|injection E as <- <-;reflexivity].
destruct (clock s=?0) eqn:Z;[injection E as <- <-;reflexivity|apply N.eqb_neq in Z].
destruct (evaluate(body,dec_clock s)) as [o u] eqn:B.
pose proof (P (dec_clock s) _ _ C B) as Data.
assert (Sm:clock u<clock s) by (pose proof (evaluate_clock _ _ _ _ B) as T;cbn [clock dec_clock set_clock] in T;lia).
pose proof (evaluate_code_invariant _ _ _ _ B) as CU.
destruct o as [res|];[destruct res|];try solve [injection E as <- <-;exact Data].
all:rewrite (IH _ Sm u eq_refl t r (eq_trans CU C) E);exact Data.
Qed.
Ltac readonly_exit E := injection E as <- <-;reflexivity.
Local Opaque guest_table evaluate.
Theorem read_only_observation allow (env:observed_env allow) p : read_only allow p=true -> preserves_observation p.
Proof.
induction p.
all: cbn [read_only].
all: try solve [match goal with |- false=true -> _ => intros bad;discriminate bad end].
- intros _ start final result0 C E;rewrite evaluate_eqn in E;readonly_exit E.
- intros A start final result0 C E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E.
destruct (eval start e);[destruct (bool_decide _)|];try solve [readonly_exit E].
destruct (evaluate(p,_)) as [o u] eqn:B;injection E as <- <-;exact (IHp A (set_locals _ start) _ _ C B).
- destruct v;[|intro bad;discriminate bad];intros _ start final result0 C E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E.
destruct (eval start e);[destruct (is_valid_value _ _ _ _)|];readonly_exit E.
- intros A start final result0 C E;apply andb_true_iff in A as [P Q];rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite fix_clock_evaluate in E.
destruct (evaluate(p1,start)) as [o u] eqn:B;pose proof (IHp1 P _ _ _ C B) as D;destruct o;[injection E as <- <-;exact D|].
rewrite (IHp2 Q _ _ _ (eq_trans (evaluate_code_invariant _ _ _ _ B) C) E);exact D.
- intros A start final result0 C E;apply andb_true_iff in A as [P Q];rewrite evaluate_eqn in E;cbn [evaluate_body] in E.
destruct (eval start e) as [[[w]|fs|n fs]|];try solve [readonly_exit E].
destruct (negb _);[exact (IHp1 P _ _ _ C E)|exact (IHp2 Q _ _ _ C E)].
- intro A;apply while_preserves_observation,IHp,A.
- destruct o as [[[dest|] [handler|]]|];try solve [intro bad;discriminate bad].
intros A start final result0 C E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E.
destruct (extra.OPT_MMAP _ _) as [vs|];[|readonly_exit E].
rewrite C in E;destruct (lookup_code _ _ _) as [[b [ls sh]]|] eqn:L;[|readonly_exit E].
destruct (clock start=?0);[readonly_exit E|]. rewrite fix_clock_evaluate in E.
destruct (evaluate(b,_)) as [o u] eqn:B;pose proof (env _ A _ _ _ _ L (set_locals ls (dec_clock start)) _ _ C B) as D.
destruct o as [res|];[destruct res|];try solve [injection E as <- <-;exact D].
destruct (negb _);injection E as <- <-;exact D.
- intros A start final result0 C E;apply andb_true_iff in A as [P Q];rewrite evaluate_eqn in E;cbn [evaluate_body] in E.
destruct (extra.OPT_MMAP _ _) as [vs|];[|readonly_exit E].
rewrite C in E;destruct (lookup_code _ _ _) as [[b [ls sh]]|] eqn:L;[|readonly_exit E].
destruct (clock start=?0);[readonly_exit E|]. rewrite fix_clock_evaluate in E.
destruct (evaluate(b,_)) as [o u] eqn:B;pose proof (env _ P _ _ _ _ L (set_locals ls (dec_clock start)) _ _ C B) as D.
destruct o as [res|];[destruct res|];try solve [injection E as <- <-;exact D].
destruct (_ && _)%bool;[|injection E as <- <-;exact D].
destruct (evaluate(p,_)) as [z y] eqn:Y;injection E as <- <-.
pose proof (IHp Q (set_var m v (set_locals (locals start) u)) _ _ (eq_trans (evaluate_code_invariant _ _ _ _ B) C) Y) as D2.
exact (eq_trans D2 D).
- intros _ start final result0 C E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E.
destruct (FLOOKUP (eshapes start) _),(eval start e);try solve [readonly_exit E];destruct (_ && _)%bool;readonly_exit E.
- intros _ start final result0 C E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E.
destruct (eval start e);[destruct (_<=?_)|];readonly_exit E.
Qed.
End Observation.
End Qz54.

Module Qz55.
Import Base Classical.
Import string.
Import finite_map.
Import words.

Import mlstring.
Import panLang.
Import panSem panProps.
Import Qz5.
Open Scope N_scope.


Definition read_only := Qz54.read_only.
Definition memory_globals {F} (s:state 64 F) := (memory s,globals s).
Definition preserves_data {F} p := forall (s t:state 64 F) r,code s=guest_table ->
evaluate(p,s)=(r,t) -> memory_globals t=memory_globals s.
Definition preserves_call {F} f := forall (vs:list (v 64)) p ls sh,
lookup_code guest_table f vs=Some(p,(ls,sh)) -> @preserves_data F p.
Definition read_env {F} (allow:mlstring->bool) := forall f,allow f=true -> @preserves_call F f.


Lemma while_preserves_data {F} g body : @preserves_data F body -> @preserves_data F (While g body).
Proof. exact (@Qz54.while_preserves_observation F _ memory_globals g body). Qed.
Theorem read_only_sound {F} allow (env:@read_env F allow) p : read_only allow p=true -> @preserves_data F p.
Proof. exact (@Qz54.read_only_observation F _ memory_globals allow env p). Qed.
End Qz55.

Module Qz56.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import option.
Import mlstring.
Import asm.
Import panLang.
Import panSem.
Import Ast.
Import Qz3 Qz5 Qz1 Qz39 Qz4b Qz46 Qz45 Qz48.
Open Scope N_scope.
Import Qz55 Qz47 Qz4c.
Local Opaque guest_table evaluate.
Lemma read_only_entry {F} allow f args b shape :
FLOOKUP guest_table f=Some(args,(b,shape)) -> @read_env F allow ->
read_only allow b=true -> @preserves_call F f.
Proof. intros L Env Price vs p ls sh Look. unfold lookup_code in Look;rewrite L in Look.
destruct (_ && _)%bool;[injection Look as <- <- <-|discriminate Look].
apply (read_only_sound _ Env _ Price).
Qed.
Definition grant f (allow:mlstring->bool) g := if decide (f=g) then true else allow g.
Lemma grant_sound {F} allow f : @read_env F allow -> @preserves_call F f -> @read_env F (grant f allow).
Proof. intros A B g;unfold grant;destruct (decide _) as [<-|];auto. Qed.
Definition no_reads (_:mlstring):=false.
Lemma no_reads_sound {F} : @read_env F no_reads.
Proof. intros f bad;discriminate bad. Qed.
Definition rlp_fail_env := grant (strlit "rlp_fail") no_reads.
Lemma rlp_fail_read_only {F} : @read_env F rlp_fail_env.
Proof. apply grant_sound;[apply no_reads_sound|]. eapply (read_only_entry no_reads);[exact rlp_fail_lookup|apply no_reads_sound|reflexivity]. Qed.
Lemma read_length_lookup : FLOOKUP guest_table (strlit "rlp_read_length")=
Some ([(strlit "p",One);(strlit "n",One)],(function_body guestFn_rlp_read_length,One)).
Proof. vm_compute;reflexivity. Qed.
Definition rlp_length_env:=grant (strlit "rlp_read_length") rlp_fail_env.
Lemma rlp_length_read_only {F} : @read_env F rlp_length_env.
Proof. apply grant_sound;[apply rlp_fail_read_only|]. eapply (read_only_entry rlp_fail_env);[exact read_length_lookup|apply rlp_fail_read_only|vm_compute;reflexivity]. Qed.
Theorem rlp_header_preserves_memory_and_globals {F} : @preserves_call F (strlit "rlp_item_header").
Proof. eapply (read_only_entry rlp_length_env);[exact header_lookup|apply rlp_length_read_only|vm_compute;reflexivity]. Qed.
End Qz56.

Module Qz57.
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
Import Qz49 Qz4a Qz1 Qz4c Qz3 Qz5.
Open Scope N_scope.

Import Qz3f.
Import Qz51 Qz4d Qz40 Qz3a Qz18.
Import Qz52 Qz4b Qz39.
Import Qz53 Qz3d Qz56 Qz55.
Definition consume_item := match snd validator_loop with If _ _ p=>p | _=>panLang.Skip end.
Definition payload_expr := Op Add [local_word "pos";RField 0 (local_word "h")].
Definition after_expr := Op Add [local_word "payload";RField 1 (local_word "h")].
Lemma consume_shape : consume_item=DecCall (strlit "h") (Comb [One;One;One]) (strlit "rlp_item_header")
[local_word "pos";Op Sub [local_word "end";local_word "pos"]]
(Dec (strlit "payload") One payload_expr (Dec (strlit "after") One after_expr enter_or_advance)).
Proof. reflexivity. Qed.
Local Opaque guest_table evaluate.
Theorem consume_descends {F} (s t:state 64 F) base limit pos finish top floor ends :
mapped s -> running_parser s base limit pos finish top floor ends ->
evaluate(consume_item,s)=(None,t) ->
exists n,n<live_rank base limit pos ends /\ parser_invariant base limit t n.
Proof.
intros M (Pos & End & Top & ord & chain & Floor) E;rewrite consume_shape in E.
destruct (normal_bind _ _ _ _ _ _ _ E) as (vs & b & ls & sh & ret & z & u & Args & Look & B & U & ->).
cbn [extra.OPT_MMAP eval local_word] in Args;rewrite Pos,End,Pos in Args.
change (Some [ValWord pos;ValWord(finish-pos)%w]=Some vs) in Args;injection Args as <-.
rewrite (proj1 M) in Look.
destruct (guest_header_result _ _ _ _ _ (dec_clock s) _ _ M Look B) as (h & len & flag & -> & fit & tagged).
pose proof (rlp_header_preserves_memory_and_globals _ _ _ _ Look (set_locals ls (dec_clock s)) z _ (proj1 M) B) as keep.
unfold memory_globals in keep;injection keep as Mem Globals.
assert (Mz:mapped z) by (eapply mapped_preserved;[exact B|exact M]).
set (s1:=set_var (strlit "h") (header_value h len flag) (set_locals (locals s) z)) in *.
destruct (normal_decl _ _ _ _ _ _ U) as (pval & v & Vp & V & ->).
cbn [s1 payload_expr local_word eval set_var set_locals locals extra.OPT_MMAP] in Vp;rewrite !FLOOKUP_UPDATE in Vp.
cbn in Vp;rewrite Pos in Vp.
change (Some(ValWord (pos+(h+n2w 0))%w)=Some pval) in Vp;rewrite (proj1 WORD_ADD_0) in Vp;injection Vp as <-.
set (s2:=set_var (strlit "payload") (ValWord(pos+h)%w) s1) in *.
destruct (normal_decl _ _ _ _ _ _ V) as (aval & y & Va & Y & ->).
cbn [s2 s1 after_expr local_word eval set_var set_locals locals extra.OPT_MMAP] in Va;rewrite !FLOOKUP_UPDATE in Va.
change (Some(ValWord ((pos+h)+(len+n2w 0))%w)=Some aval) in Va;rewrite (proj1 WORD_ADD_0) in Va;injection Va as <-.
set (s3:=set_var (strlit "after") (ValWord(pos+h+len)%w) s2) in *.
assert (I:running_parser s3 base limit pos finish top floor ends).
{ unfold running_parser,has_word;cbn [s3 s2 s1 set_var set_locals locals];rewrite !FLOOKUP_UPDATE.
split;[exact Pos|split;[exact End|split;[exact Top|split;[exact ord|]]]].
cbn [s3 s2 s1 set_var set_locals memory];rewrite Mem;split;[exact chain|].
intros ne;specialize (Floor ne);unfold stack_floor in *;cbn [s3 s2 s1 set_var set_locals globals];rewrite Globals;exact Floor. }
destruct (decision_descends s3 y base limit pos finish top floor ends h len flag Mz I eq_refl eq_refl eq_refl fit tagged Y)
as (pos' & end' & top' & floor' & ends' & post & decrease).
exists (live_rank base limit pos' ends');split;[exact decrease|right].
exists pos',end',top',floor',ends';split;[|reflexivity].
repeat (apply leave_running;[repeat split;discriminate|]);exact post.
Qed.
End Qz57.

Module Qz58.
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
Import Qz49 Qz4a Qz1 Qz4c Qz3 Qz5.
Open Scope N_scope.

Import Qz3f.
Import Qz51 Qz4d Qz40 Qz3a Qz18.
Import Qz52 Qz4b Qz39.
Import Qz53 Qz3d Qz56 Qz55.
Import Qz57 Qz28.
Fixpoint falls_without_continue (p:prog 64) : bool :=
match p with
| Dec _ _ _ q | DecCall _ _ _ _ q=>falls_without_continue q
| Seq a b | If _ a b=>falls_without_continue a && falls_without_continue b
| Assign _ _ _ | Store _ _=>true
| _=>false end.
Lemma falls_without_continue_sound {F} p : falls_without_continue p=true ->
forall (s t:state 64 F),evaluate(p,s)<>(Some panSem.Continue,t).
Proof.
induction p;intros ok st t E;try discriminate ok;rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite ?fix_clock_evaluate in E.
- destruct (eval st e);[|discriminate E];destruct (bool_decide _);[|discriminate E].
destruct (evaluate(p,_)) as [r u] eqn:B;injection E as -> _;exact (IHp ok _ _ B).
- destruct (eval st e);[destruct (is_valid_value _ _ _ _)|];discriminate E.
- destruct (eval st e) as [[[w]|fs|nm fs]|], (eval st e0);try discriminate E;destruct (mem_stores _ _ _ _);discriminate E.
- apply Bool.andb_true_iff in ok as [A B];destruct (evaluate(p1,st)) as [[r|] u] eqn:U.
+ injection E as -> ->;exact (IHp1 A _ _ U).
+ exact (IHp2 B _ _ E).
- apply Bool.andb_true_iff in ok as [A B];destruct (eval st e) as [[[w]|fs|nm fs]|];try discriminate E.
destruct (negb _);[exact (IHp1 A _ _ E)|exact (IHp2 B _ _ E)].
- destruct (extra.OPT_MMAP _ _);[|discriminate E];destruct (lookup_code _ _ _) as [[b [ls sh]]|];[|discriminate E].
destruct (clock st=?0);[discriminate E|];rewrite fix_clock_evaluate in E;destruct (evaluate(b,_)) as [[r|] u] eqn:B;[destruct r|];try discriminate E.
destruct (_ && _)%bool;[|discriminate E];destruct (evaluate(p,_)) as [r z] eqn:U;injection E as -> _;exact (IHp ok _ _ U).
Qed.
Lemma validator_body_shape : snd validator_loop =
If (Cmp Equal (local_word "pos") (local_word "end")) complete_item consume_item.
Proof. reflexivity. Qed.
Lemma live_body_descends {F} (s t:state 64 F) base limit pos finish top floor ends :
mapped s -> running_parser s base limit pos finish top floor ends -> evaluate(snd validator_loop,s)=(None,t) ->
exists n,n<live_rank base limit pos ends /\ parser_invariant base limit t n.
Proof.
intros M I E;rewrite validator_body_shape,evaluate_eqn in E;cbn [evaluate_body eval local_word] in E.
destruct I as [P [End rest]];rewrite P,End in E;cbn [ValWord word_cmp] in E.
destruct (bool_decide (pos=finish)) eqn:Z.
- apply bool_decide_spec in Z;apply (finish_preserves_parser s t base limit pos finish top floor ends);auto.
unfold running_parser;auto.
- apply (consume_descends s t base limit pos finish top floor ends);auto. unfold running_parser;auto.
Qed.

Definition validator_charge := 1+validator_iteration_ticks.
Lemma validator_guard : fst validator_loop=Cmp NotEqual (local_word "go") (Const (n2w 0)).
Proof. reflexivity. Qed.
Theorem validator_loop_bound {F} base limit n (s t:state 64 F) r :
mapped s -> parser_invariant base limit s n ->
evaluate(While (fst validator_loop) (snd validator_loop),s)=(r,t) ->
r<>Some TimeOut -> clock s<=validator_charge*n+clock t.
Proof.
intros M Inv E good. eapply (ranked_while _ _ (fun s n=>mapped s /\ parser_invariant base limit s n) validator_charge);
[|split;assumption|exact E|exact good].
intros st k w res u [Map I] G nz clk B nt.
pose proof (validator_iteration_sound (dec_clock st) res u Map B nt) as spent.
split;[cbn [dec_clock set_clock clock] in spent;unfold validator_charge;lia|].
destruct I as [[Go _]|(pos & finish & top & floor & ends & Run & ->)].
- rewrite validator_guard in G;cbn [eval local_word] in G;rewrite Go in G.
change (Some(ValWord(n2w 0:word 64))=Some(ValWord w)) in G;injection G as <-;contradiction.
- destruct res as [res|];[destruct res|];try solve [unfold live_rank,parser_rank;lia].
+ exfalso;exact (falls_without_continue_sound (snd validator_loop) eq_refl _ _ B).
+ destruct (live_body_descends (dec_clock st) u base limit pos finish top floor ends Map Run B) as (m & lt & post).
exists m;split;[exact lt|split;[eapply mapped_preserved;[exact B|exact Map]|exact post]].
Qed.
End Qz58.

Module Qz59.
Import Base.
Import finite_map.
Import panLang.
Import Qz5 Qz0 Qz1 Qz8 Qzb.
Open Scope N_scope.

Definition present {A} (v:option A) := match v with Some _=>true|None=>false end.
Definition same_entries (m t:summary_map) := forall f,present (FLOOKUP m f)=present (FLOOKUP t f).
Lemma both_present op l r : present (both_cost op l r)=andb (present l) (present r).
Proof. destruct l,r;reflexivity. Qed.
Lemma price_present i limit body b b' : present (counter_price i limit body b)=present (counter_price i limit body b').
Proof. unfold counter_price;destruct (counter_effect i body);[destruct (_ && _)%bool|];reflexivity. Qed.
Lemma map_price_present f (v:option N) : present (option_map (N.add f) v)=present v.
Proof. destruct v;reflexivity. Qed.
Lemma loop_present i lim body x y : present x=present y ->
present (match x with Some b=>counter_price i lim body b|None=>None end)=
present (match y with Some b=>counter_price i lim body b|None=>None end).
Proof. destruct x,y;try discriminate;intro;[apply price_present|reflexivity]. Qed.
Local Opaque init_rule source_cost.
Theorem summarize_present m t : same_entries m t -> forall p,present (summarize m p)=present (summarize t p).
Proof.
intros eq;fix IH 1;intro p;destruct p;cbn [summarize];
match goal with |- context [init_rule ?x] => destruct (init_rule x);[reflexivity|] end;
try reflexivity;try apply IH;try solve [rewrite !both_present,!IH;reflexivity].
- destruct e;try reflexivity;destruct c;try reflexivity;destruct e1;try reflexivity;destruct v;try reflexivity;apply loop_present,IH.
- destruct o as [[dest [[tag [slot h]]|]]|];try solve [rewrite !map_price_present;apply eq].
rewrite !both_present,(IH h),eq;reflexivity.
- rewrite !both_present,(IH p),eq;reflexivity.
Qed.
Lemma update_present m t key a b : same_entries m t -> same_entries (m |+ (key,a)) (t |+ (key,b)).
Proof. intros eq f;rewrite !FLOOKUP_UPDATE;destruct (decide _);[reflexivity|apply eq]. Qed.
Lemma add_present f m t : same_entries m t -> same_entries (add_summary m f) (add_summary t f).
Proof.
intros eq;unfold add_summary. pose proof (eq f) as E;destruct (FLOOKUP m f),(FLOOKUP t f);try discriminate;try exact eq.
destruct (FLOOKUP guest_table f) as [[ps [p sh]]|];[|exact eq].
pose proof (summarize_present _ _ eq p) as H;destruct (summarize m p),(summarize t p);try discriminate;[apply update_present|];exact eq.
Qed.
Lemma fold_present fs m t : same_entries m t -> same_entries (fold_left add_summary fs m) (fold_left add_summary fs t).
Proof. revert m t;induction fs;intros m t E;[exact E|apply IHfs,add_present,E]. Qed.
End Qz59.

Module Qz5a.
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
Import Qz0.
Open Scope N_scope.

Import Qz1.

Import Qz2.
Import Ast.
Import string.

Import panProps.
Import Qz3 Qz5 Qz6 Qz4.

Import Qz7.
Import Qz8.


Import Qza Qz9 Qzb.
Local Opaque guest_table guestAst.



Import Qz15 Qz18 Qz1d Qz1c.
Import Qz14 Qz1e.
Import SourceSemantics.
Import HostMemory.
Import Qz1f.
Import ffi.
Import semanticsProps.
Local Opaque guest_table guestAst main_body startup_tree.

Import Qz20.
Import Qzc Qzf Qz21.

Import Qz22 Qz23.

Import Qz27 Qz2d Qz30 Qz31.
Import Qz25 Qz32 Qz33 Qz19.
Import Qz34 Qz13.
Local Transparent guest_table guestAst.
Import Qz37.
Import Qz59.
Definition validation_dependencies := List.map strlit ["trap_with";"alloc";"rlp_fail";"rlp_read_length";"rlp_item";"rlp_decode_fully";"rlp_item_total_unchecked";"rlp_list_to_slices";"hdr_bytes_field";"hdr_uint_field";"bswap64";"u256_from_be";"hdr_u256_field";"hdr_word_field";"hdr_raw_field";"decode_header";"memzero";"keccak_f1600";"keccak_absorb_block";"memcpy";"keccak256";"memeq";"validate_headers"].
Definition validation_table list_count := fold_left add_summary validation_dependencies (header_costs |+ (strlit "rlp_list_count",list_count)).
Lemma validation_table_sound {F} list_count : @terminating_callee F (strlit "rlp_list_count") list_count -> @term_sound F (validation_table list_count).
Proof.
intro C;unfold validation_table. assert (seed:@term_sound F (header_costs |+ (strlit "rlp_list_count",list_count))) by (apply put_term;[exact header_costs_sound|exact C]).
generalize seed;generalize (header_costs |+ (strlit "rlp_list_count",list_count)).
induction validation_dependencies as [|f fs IH];intros m sound;cbn [fold_left];[exact sound|apply IH,term_add,sound].
Qed.
Definition header_validation_quote list_count := FLOOKUP (validation_table list_count) (strlit "validate_headers").
Lemma validation_has_quote list_count : exists n,header_validation_quote list_count=Some n.
Proof.
assert (Q:present (header_validation_quote list_count)=true).
{ transitivity (present (header_validation_quote 0)).
- exact (fold_present validation_dependencies _ _ (update_present header_costs header_costs (strlit "rlp_list_count") list_count 0 (fun f=>eq_refl)) (strlit "validate_headers")).
- vm_compute;reflexivity. }
destruct (header_validation_quote list_count);[eauto|discriminate].
Qed.
Local Opaque validation_table.
Theorem header_validation_priced {F} list_count :
@terminating_callee F (strlit "rlp_list_count") list_count ->
exists n,header_validation_quote list_count=Some n /\ @terminating_callee F (strlit "validate_headers") n.
Proof.
intro C;destruct (validation_has_quote list_count) as [n E];exists n;split;[exact E|exact (validation_table_sound list_count C (strlit "validate_headers") n E)].
Qed.
End Qz5a.

Module Qz5b.
Import Base.
Import string.
Import finite_map.
Import mlstring.
Import Qzb Qz20 Qz27 Qz5a Qz59 Qz3b Qz45 Qz4c.
Open Scope N_scope.
Open Scope hol_string_scope.

Definition rlp_validation_calls := List.map strlit ["scratch_mark";"scratch_release";"rlp_validate_items";"rlp_item_total"].
Definition rlp_item_prices body_ticks := fold_left add_summary rlp_validation_calls
(rlp_parse_seed |+ (strlit "_rlp_validate_items_body",body_ticks)).
Lemma rlp_item_prices_sound {F} body_ticks :
@terminating_callee F (strlit "_rlp_validate_items_body") body_ticks ->
@term_sound F (rlp_item_prices body_ticks).
Proof. intro C;unfold rlp_item_prices,rlp_validation_calls;cbn [List.map fold_left].
apply term_add,term_add,term_add,term_add,put_term;[apply rlp_header_cost_table|exact C]. Qed.
Lemma item_price_exists body_ticks : exists item_ticks,FLOOKUP (rlp_item_prices body_ticks) (strlit "rlp_item_total")=Some item_ticks.
Proof.
assert (P:present (FLOOKUP (rlp_item_prices body_ticks) (strlit "rlp_item_total"))=true).
{ transitivity (present (FLOOKUP (rlp_item_prices 0) (strlit "rlp_item_total"))).
- exact (fold_present rlp_validation_calls _ _ (update_present rlp_parse_seed rlp_parse_seed _ body_ticks 0 (fun f=>eq_refl)) (strlit "rlp_item_total")).
- vm_compute;reflexivity. }
destruct (FLOOKUP _ _);[eauto|discriminate].
Qed.
Definition validate_headers_price body_ticks :=
match FLOOKUP (rlp_item_prices body_ticks) (strlit "rlp_item_total") with
| Some i=>header_validation_quote ((2+i)*18446744073709551616)
| None=>None end.
Local Opaque rlp_item_prices.
Theorem validate_headers_from_parser {F} body_ticks :
@terminating_callee F (strlit "_rlp_validate_items_body") body_ticks ->
exists n,validate_headers_price body_ticks=Some n /\ @terminating_callee F (strlit "validate_headers") n.
Proof.
intro Body;destruct (item_price_exists body_ticks) as [i E].
pose proof (rlp_item_prices_sound body_ticks Body _ _ E) as Item.
pose proof (rlp_count_from_progress i Item guest_count_advances) as Count.
unfold validate_headers_price;rewrite E;apply header_validation_priced,Count.
Qed.
End Qz5b.

Module Qz5c.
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
Import Qz49 Qz4a Qz1 Qz4c Qz3 Qz5.
Open Scope N_scope.

Import Qz3f.
Import Qz51 Qz4d Qz40 Qz3a Qz18.
Import Qz52 Qz4b Qz39.
Import Qz53 Qz3d Qz56 Qz55.
Import Qz57 Qz28.
Import Qz58 Qz20 Qz21 Qz5b.
Definition loop_source_limit := 18446744073709551615.
Definition validator_body_ticks := validator_charge*(1+2*loop_source_limit).
Lemma decl_at {F} name sh e p (s t:state 64 F) r n :
(forall v,eval s e=Some v -> forall u o,evaluate(p,set_var name v s)=(o,u) ->
o<>Some TimeOut -> clock s<=n+clock u) ->
evaluate(Dec name sh e p,s)=(r,t) -> r<>Some TimeOut -> clock s<=n+clock t.
Proof.
intros Next E good;rewrite evaluate_eqn in E;cbn [evaluate_body] in E.
destruct (eval s e) as [v|];[|injection E as <- <-;lia].
destruct (bool_decide _);[|injection E as <- <-;lia]. destruct (evaluate (p,_)) as [o u] eqn:L.
injection E as <- <-;exact (Next v eq_refl _ _ L good).
Qed.
Lemma addition_inputs {F} (s:state 64 F) x y val : eval s (Op Add [x;y])=Some val ->
exists a b,eval s x=Some(ValWord a) /\ eval s y=Some(ValWord b) /\ val=ValWord(a+b)%w.
Proof.
cbn [eval extra.OPT_MMAP];destruct (eval s x) as [[[a]|xs|nm xs]|],(eval s y) as [[[b]|ys|nm' ys]|];try discriminate.
intro H;change (Some(ValWord(a+(b+n2w 0))%w)=Some val) in H;rewrite (proj1 WORD_ADD_0) in H.
injection H as <-;exists a,b;auto.
Qed.
Lemma validator_entry_shape : function_body guestFn__rlp_validate_items_body=
Dec (strlit "top") One (Const(n2w 0)) (Dec (strlit "pos") One (local_word "p")
(Dec (strlit "end") One (Op Add [local_word "p";local_word "len"])
(Dec (strlit "go") One (Const(n2w 1)) (Seq (While (fst validator_loop) (snd validator_loop)) (panLang.Return (Const(n2w 0))))))).
Proof. reflexivity. Qed.
Lemma validator_budget {F} : @terminating_budget F (function_body guestFn__rlp_validate_items_body) validator_body_ticks.
Proof.
intros s r t M E nt;rewrite validator_entry_shape in E.
eapply decl_at;[|exact E|exact nt];intros top T u o U good;injection T as <-.
refine (decl_at _ _ _ _ _ _ _ _ _ U good);intros pos P v r' V good'.
refine (decl_at _ _ _ _ _ _ _ _ _ V good');intros finish End y ry Y gy.
destruct (addition_inputs _ _ _ _ End) as (base & len & Base & Len & ->).
cbn [local_word eval set_var set_locals locals] in P,Base;rewrite !FLOOKUP_UPDATE in P,Base.
change (FLOOKUP (locals s) (strlit "p")=Some pos) in P.
change (FLOOKUP (locals s) (strlit "p")=Some(ValWord base)) in Base;rewrite Base in P;injection P as <-.
refine (decl_at _ _ _ _ _ _ _ _ _ Y gy);intros go Go z rz Z gz;injection Go as <-.
match type of Z with evaluate(_,?st)=_ => set (entry:=st) in * end.
set (limit:=cursor_offset base (base+len)%w).
assert (off:cursor_offset base base=0) by (unfold cursor_offset;rewrite WORD_SUB_REFL;reflexivity).
assert (ranked:parser_invariant base limit entry (live_rank base limit base [])).
{ right;exists base,(base+len)%w,(n2w 0),0,([]:list (word 64));split;[|reflexivity].
unfold running_parser,has_word;cbn [entry set_locals set_var locals];rewrite !FLOOKUP_UPDATE.
split;[reflexivity|split;[reflexivity|split;[reflexivity|]]].
rewrite off;split;[lia|split;[split;[reflexivity|unfold limit;lia]|contradiction]]. }
rewrite evaluate_eqn in Z;cbn [evaluate_body] in Z;rewrite fix_clock_evaluate in Z.
destruct (evaluate(While (fst validator_loop) (snd validator_loop),entry)) as [res st] eqn:L.
assert (ng:res<>Some TimeOut) by (intros ->;injection Z as <- _;contradiction).
pose proof (validator_loop_bound base limit _ entry st res M ranked L ng) as spent.
assert (upper:live_rank base limit base []<=1+2*loop_source_limit).
{ unfold live_rank,parser_rank;rewrite off;unfold limit,cursor_offset,loop_source_limit.
pose proof (w2n_lt ((base+len)-base)%w) as lt;change (w2n ((base+len)-base)%w<18446744073709551616) in lt;cbn [List.length];lia. }
assert (budget:clock entry<=validator_body_ticks+clock st).
{ unfold validator_body_ticks;pose proof (N.mul_le_mono_l _ _ validator_charge upper);lia. }
destruct res;[injection Z as <- <-;exact budget|].
rewrite evaluate_eqn in Z;cbn [evaluate_body eval] in Z;destruct (_<=?_) in Z;injection Z as <- <-;exact budget.
Qed.

Lemma validator_body_callee {F} : @terminating_callee F (strlit "_rlp_validate_items_body") validator_body_ticks.
Proof.
eapply (term_checked_callee _ [(strlit "p",One);(strlit "len",One)] (function_body guestFn__rlp_validate_items_body) One);
[vm_compute;reflexivity|apply validator_budget].
Qed.

Definition validate_headers_ticks := 26400596346108092567320582752962840457653267407799792201514281607723417508589781.
Lemma validate_headers_reflects : validate_headers_price validator_body_ticks=Some validate_headers_ticks.
Proof. vm_compute;reflexivity. Qed.
Theorem validate_headers_budget {F} : @terminating_callee F (strlit "validate_headers") validate_headers_ticks.
Proof.
destruct (validate_headers_from_parser validator_body_ticks (@validator_body_callee F)) as (n & price & cost).
rewrite validate_headers_reflects in price;injection price as <-;exact cost.
Qed.
End Qz5c.

Module Qz5d.
Import Base.
Import string.
Import finite_map.
Import mlstring.
Import Qz5c Qz5b Qz4c Qz45 Qzb Qz20 Qz27.
Open Scope N_scope.
Definition certified_rlp_prices := rlp_item_prices validator_body_ticks.
Definition lookup_ticks m (f:mlstring) := match FLOOKUP m f with Some n=>n|None=>0:N end.
Definition item_ticks := lookup_ticks certified_rlp_prices (strlit "rlp_item_total").
Definition count_ticks := (2+item_ticks)*18446744073709551616.
Lemma certified_item_ticks : FLOOKUP certified_rlp_prices (strlit "rlp_item_total")=Some item_ticks.
Proof. unfold item_ticks,lookup_ticks,certified_rlp_prices;destruct (item_price_exists validator_body_ticks) as [n E];rewrite E;reflexivity. Qed.
Lemma certified_item_table {F} : @term_sound F certified_rlp_prices.
Proof. exact (rlp_item_prices_sound validator_body_ticks validator_body_callee). Qed.
Definition certified_count_table := certified_rlp_prices |+ (strlit "rlp_list_count",count_ticks).
Lemma certified_count_prices {F} : @term_sound F certified_count_table.
Proof. apply put_term;[apply certified_item_table|]. apply rlp_count_from_progress;[exact (certified_item_table _ _ certified_item_ticks)|apply guest_count_advances]. Qed.
Definition transaction_dependencies := List.map strlit ["rlp_item";"rlp_decode_fully";"rlp_item_total_unchecked";"rlp_list_to_slices";"tx_scalar_item";"tx_scalar_word";"bswap64";"u256_from_be";"tx_scalar_u256";"tx_fixed_bytes";"tx_to_item";"tx_bytes_item";"tx_list_item";"memcpy";"decode_blob_hashes";"tx_is_blob";"memeq"].
Definition tx_prices := fold_left add_summary transaction_dependencies certified_count_table.
End Qz5d.

Module Qz5e.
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
Import Qz16 Qz24 Qz40.
Import Qz41 Qz38.

Definition head_read (p:prog 64) := match p with
| Dec _ _ (LoadByte a) _ | DecCall _ _ _ (LoadByte a::_) _=>Some(true,a)
| Dec _ _ (panLang.Load One a) _ | DecCall _ _ _ ((panLang.Load One a)::_) _=>Some(false,a)
| _=>None end.
Lemma head_read_active {F} p a byte (s t:state 64 F) r : head_read p=Some(byte,a) ->
evaluate(p,s)=(r,t) -> (r=None \/ r=Some panSem.Continue) -> exists v,eval s (access_load byte a)=Some v.
Proof.
destruct p;try discriminate.
- destruct e;try discriminate;try (destruct s1;try discriminate);intros [= <- <-] E active;
rewrite evaluate_eqn in E;cbn [evaluate_body] in E.
all: match type of E with context [eval ?st ?e]=>destruct (eval st e) eqn:V;
[eexists;exact V|destruct active as [->| ->];discriminate E] end.
- destruct l as [|e es];[discriminate|];destruct e;try discriminate;try (destruct s1;try discriminate);
intros [= <- <-] E active;rewrite evaluate_eqn in E;cbn [evaluate_body extra.OPT_MMAP] in E.
all: match type of E with context [eval ?st ?e]=>destruct (eval st e) eqn:V;
[eexists;exact V|destruct active as [->| ->];discriminate E] end.
Qed.

Definition index_rank {F} base key scale stride (s:state 64 F) :=
match eval s (indexed_address base key scale) with Some(Val(Word w))=>arena_rank w (stride*scale)|_=>0 end.
Lemma indexed_addr_advance p i scale stride :
indexed_word p (i+n2w stride)%w scale = (indexed_word p i scale+n2w (stride*scale))%w.
Proof. unfold indexed_word;rewrite <- word_mul_n2w;stack_removeProof.wring. Qed.

Lemma indexed_window {F} guard body base key scale stride byte b :
head_read body=Some(byte,indexed_address base key scale) ->
nested_stride base body=Some 0 -> nested_stride key body=Some stride ->
0<stride*scale<=32 -> @terminating_budget F body b ->
@terminating_budget F (While guard body) ((1+b)*window_budget (stride*scale)).
Proof.
intros read base_fixed step range price s r t M E good.
set (rank:=fun st:state 64 F=>1+index_rank base key scale stride st).
assert (bound:clock s<=(1+b)*rank s+clock t).
{ eapply (ranked_while _ _ (fun st k=>mapped st /\ k=rank st) (1+b));
[|split;[exact M|reflexivity]|exact E|exact good].
intros st k v res u [Map ->] G nz clk B nt.
pose proof (price (dec_clock st) res u Map B nt) as spent.
split;[cbn [clock dec_clock set_clock] in spent;lia|].
destruct res as [res|];[destruct res|];try solve [unfold rank;lia].
all: destruct (head_read_active _ _ _ _ _ _ read B ltac:(auto)) as [val V];
destruct (loaded_inside _ _ (dec_clock st) _ (proj2 Map) V) as (w & A & inside);
destruct (indexed_inputs _ _ _ _ _ A) as (p & i & P & I & Eq);injection Eq as ->.
- pose proof (nested_stride_sound _ _ _ step (dec_clock st) i I) as delta;rewrite B in delta;exact (False_ind _ delta).
- pose proof (nested_stride_sound _ _ _ base_fixed (dec_clock st) p P) as p';rewrite B,(proj1 WORD_ADD_0) in p'.
pose proof (nested_stride_sound _ _ _ step (dec_clock st) i I) as i';rewrite B in i'.
exists (rank u);split;[|split;[exact (mapped_preserved _ _ _ _ B Map)|reflexivity]].
unfold rank,index_rank;rewrite (indexed_eval _ _ _ _ _ scale p' i'),indexed_addr_advance.
unfold dec_clock in A;rewrite eval_set_clock in A.
rewrite A;cbn [ValWord];apply N.add_lt_mono_l,arena_rank_decreases;assumption.
}
unfold rank,index_rank in bound. eapply N.le_trans;[exact bound|];apply N.add_le_mono_r,N.mul_le_mono_l.
unfold window_budget;destruct (eval s _) as [[[w]|fs|nm fs]|];try lia.
unfold arena_rank;apply N.add_le_mono_l,N.Div0.div_le_mono;lia.
Qed.
End Qz5e.

Module Qz5f.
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
Import Qz16 Qz24 Qz40.
Import Qz41 Qz38.

Import string.
Import mlstring.
Import Qz5e Qz5 Qz3 Qz0.
Import Ast.

Definition nibble_ticks := (1+0)*window_budget 4+((1+0)*window_budget 1+0).
Lemma key_to_nibbles_budget {F} : @terminating_callee F (strlit "key_to_nibbles") nibble_ticks.
Proof.
eapply (term_checked_callee _ [(strlit "key",One);(strlit "n",One);(strlit "out",One)] (function_body guestFn_key_to_nibbles) One).
- vm_compute;reflexivity.
- unfold function_body;cbn [guestFn_key_to_nibbles body];unfold nibble_ticks.
apply term_decl,term_seq;[|apply term_seq].
+ apply (indexed_window _ _ (strlit "key") (strlit "i") 1 4 true 0);try reflexivity;
try solve [split;reflexivity || discriminate].
intros st r t M E _;match type of E with evaluate(?p,_)=_=>pose proof (source_cost_sound p 0 eq_refl st) as bound end;rewrite E in bound;exact bound.
+ apply (indexed_window _ _ (strlit "key") (strlit "i") 1 1 true 0);try reflexivity;
try solve [split;reflexivity || discriminate].
intros st r t M E _;match type of E with evaluate(?p,_)=_=>pose proof (source_cost_sound p 0 eq_refl st) as bound end;rewrite E in bound;exact bound.
+ intros st r t M E _;rewrite evaluate_eqn in E;cbn [evaluate_body eval] in E;injection E as <- <-;apply N.le_refl.
Qed.
End Qz5f.
