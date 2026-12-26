From Candidate Require Import ProofBatch0000 ProofBatch0003 ProofBatch0004 ProofBatch0001.
From Galette Require Base Classical.
From Galette.HOL.src.string Require string.
From Galette.HOL.src.finite_maps Require finite_map.
From Galette.HOL.src.n_bit Require words alignment.
From Galette.HOL.src.list.src.list Require extra.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.cakeml.pancake Require panLang.
From Galette.cakeml.pancake.semantics Require panSem panProps.
From Galette.HOL.src.n_bit.words Require lemmas.
From Galette.HOL.src.coretypes Require option.
From Galette.cakeml.compiler.encoders.asm Require asm.
From InitE.Guest Require Ast HostMemory.
From Galette.HOL.src.list.src Require list.
From Galette.cakeml.compiler.backend Require wordLang.
From InitE.InitE Require SourceSemantics Parameters.
From Galette.cakeml.semantics.ffi Require ffi.
From Galette.cakeml.semantics.proofs Require semanticsProps.
From Galette.cakeml.compiler.backend.proofs Require stack_removeProof.
From Galette.cakeml.semantics Require ast.

Module Qza0.
Import Base Classical.
Import string.
Import finite_map.
Import words.

Import mlstring.
Import panLang.
Import panSem panProps.
Import Qzf.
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
End Qza0.

Module Qza1.
Import Base Classical.
Import string.
Import finite_map.
Import words.

Import mlstring.
Import panLang.
Import panSem panProps.
Import Qzf.
Open Scope N_scope.


Definition read_only := Qza0.read_only.
Definition memory_globals {F} (s:state 64 F) := (memory s,globals s).
Definition preserves_data {F} p := forall (s t:state 64 F) r,code s=guest_table ->
evaluate(p,s)=(r,t) -> memory_globals t=memory_globals s.
Definition preserves_call {F} f := forall (vs:list (v 64)) p ls sh,
lookup_code guest_table f vs=Some(p,(ls,sh)) -> @preserves_data F p.
Definition read_env {F} (allow:mlstring->bool) := forall f,allow f=true -> @preserves_call F f.


Lemma while_preserves_data {F} g body : @preserves_data F body -> @preserves_data F (While g body).
Proof. exact (@Qza0.while_preserves_observation F _ memory_globals g body). Qed.
Theorem read_only_sound {F} allow (env:@read_env F allow) p : read_only allow p=true -> @preserves_data F p.
Proof. exact (@Qza0.read_only_observation F _ memory_globals allow env p). Qed.
End Qza1.

Module Qza2.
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
Import Qzd Qzf Qzb Qz78 Qz97 Qz92 Qz91 Qz94.
Open Scope N_scope.
Import Qza1 Qz93 Qz98.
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
End Qza2.

Module Qza3.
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
Import Qz95 Qz96 Qzb Qz98 Qzd Qzf.
Open Scope N_scope.

Import Qz89.
Import Qz9d Qz99 Qz8a Qz79 Qz1e.
Import Qz9e Qz97 Qz78.
Import Qz9f Qz87 Qza2 Qza1.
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
End Qza3.

Module Qza4.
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
Import Qz95 Qz96 Qzb Qz98 Qzd Qzf.
Open Scope N_scope.

Import Qz89.
Import Qz9d Qz99 Qz8a Qz79 Qz1e.
Import Qz9e Qz97 Qz78.
Import Qz9f Qz87 Qza2 Qza1.
Import Qza3 Qz77.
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
End Qza4.

Module Qza5.
Import Base.
Import finite_map.
Import panLang.
Import Qzf Qza Qzb Qz12 Qz16.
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
End Qza5.

Module Qza6.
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

Import Qz73 Qz7a Qz7d Qz7e.
Import Qz75 Qz7f Qz80 Qz1f.
Import Qz81 Qz17.
Local Transparent guest_table guestAst.
Import Qz84.
Import Qza5.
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
End Qza6.

Module Qza7.
Import Base.
Import string.
Import finite_map.
Import mlstring.
Import Qz16 Qz25 Qz73 Qza6 Qza5 Qz85 Qz91 Qz98.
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
End Qza7.

Module Qza8.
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
Import Qz95 Qz96 Qzb Qz98 Qzd Qzf.
Open Scope N_scope.

Import Qz89.
Import Qz9d Qz99 Qz8a Qz79 Qz1e.
Import Qz9e Qz97 Qz78.
Import Qz9f Qz87 Qza2 Qza1.
Import Qza3 Qz77.
Import Qza4 Qz25 Qz71 Qza7.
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
End Qza8.

Module Qza9.
Import Base.
Import string.
Import finite_map.
Import mlstring.
Import Qza8 Qza7 Qz98 Qz91 Qz16 Qz25 Qz73.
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
End Qza9.

Module Qzaa.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import asm.
Import panLang.
Import panSem panProps.
Import Qzb Qzc Qz16 Qz1e Qz25 Qz73 Qz71 Qz76 Qz77.
Open Scope N_scope.

Import Parameters SourceSemantics.
Import Qz1c Qz74 Qz8a.
Import Qz8b Qz8d.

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
End Qzaa.

Module Qzab.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import asm.
Import panLang.
Import panSem panProps.
Import Qzb Qzc Qz16 Qz1e Qz25 Qz73 Qz71 Qz76 Qz77.
Open Scope N_scope.

Import Parameters SourceSemantics.
Import Qz1c Qz74 Qz8a.
Import Qz8b Qz8d.

Import string.
Import mlstring.
Import Qzaa Qzf Qzd Qza.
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
End Qzab.

Module Qzac.
Import Base.
Import string.
Import finite_map.
Import mlstring.
Import Qza8 Qza7 Qz98 Qz91 Qz16 Qz25 Qz73.
Open Scope N_scope.
Import Qz8d Qza9.
Import Qzab.
Definition witness_step_names:=List.map strlit ["trap_with";"alloc";"memeq";"htab_find_leaf";"htab_get";"nodedb_lookup";"mpt_fail";"scratch_mark";"scratch_release";"rlp_fail";"rlp_read_length";"rlp_item_header";"scratch_alloc";"_rlp_validate_items_body";"rlp_validate_items";"rlp_item_total";"rlp_list_count";"rlp_item";"rlp_decode_fully";"rlp_item_total_unchecked";"rlp_list_to_slices";"compact_to_nibbles";"node_new_leaf";"memzero";"node_new_branch";"_decode_step";"node_new_hashed";"_resolve_step";"node_new_ext";"memcpy";"htab_new"].
Definition witness_steps:=fold_left add_nested witness_step_names (certified_count_table |+ (strlit "key_to_nibbles",nibble_ticks)).
Lemma witness_steps_sound {F} : @term_sound F witness_steps.
Proof. unfold witness_steps;assert (S:@term_sound F (certified_count_table |+ (strlit "key_to_nibbles",nibble_ticks))) by
(apply put_term;[apply certified_count_prices|apply key_to_nibbles_budget]).
generalize S;generalize (certified_count_table |+ (strlit "key_to_nibbles",nibble_ticks)).
induction witness_step_names as [|f fs IH];intros m A;cbn [fold_left];[exact A|apply IH,add_nested_sound,A].
Qed.

Import Qzf Qzd.
Import Ast.
Import panLang.
Definition witness_loop := match function_body guestFn__decode_witness_node_body with
| Dec _ _ _ (Dec _ _ _ (Dec _ _ _ (Dec _ _ _ (Dec _ _ _ (Dec _ _ _ (Dec _ _ _ (Seq (While g b) _)))))))=>(g,b)
| _=>(Const (words.n2w 0),panLang.Skip) end.

Definition witness_iteration_ticks := 175758848590827061469069871910839890882610813806793795304902.
Lemma witness_iteration_reflects : nested_quote witness_steps (snd witness_loop)=Some witness_iteration_ticks.
Proof. vm_compute;reflexivity. Qed.
Theorem witness_iteration_budget {F} : @terminating_budget F (snd witness_loop) witness_iteration_ticks.
Proof. exact (nested_quote_sound witness_steps (@witness_steps_sound F) _ _ witness_iteration_reflects). Qed.
End Qzac.

Module Qzad.
Import Base.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import Ast.
Import panSem panProps.
Import Qz1e.
Import Qzac Qz71 Qz25 Qz73 Qz8d Qzd Qzf.
Open Scope N_scope.
Definition witness_scan := While (fst witness_loop) (snd witness_loop).


Definition budget_at {F} (s:state 64 F) p b := forall r t,
evaluate(p,s)=(r,t) -> r<>Some TimeOut -> clock s<=b+clock t.

Fixpoint after_declarations {F} (s:state 64 F) (p:prog 64) (at_body:state 64 F->Prop) : Prop :=
match p with
| Dec key _ e q=>forall v,eval s e=Some v -> after_declarations (set_var key v s) q at_body
| _=>at_body s end.
Fixpoint drop_declarations (p:prog 64) := match p with Dec _ _ _ q=>drop_declarations q|_=>p end.
Lemma declaration_entry_budget {F} p (s:state 64 F) b :
after_declarations s p (fun u=>budget_at u (drop_declarations p) b) -> budget_at s p b.
Proof.
revert p s;fix IH 1;intros p s;destruct p;try exact (fun H=>H).
cbn [after_declarations drop_declarations];intros H r t E nt;rewrite evaluate_eqn in E;cbn [evaluate_body] in E.
destruct (eval s e) as [v|] eqn:V;[|injection E as <- <-;lia];destruct (bool_decide _);[|injection E as <- <-;lia].
destruct (evaluate(p,_)) as [o u] eqn:L;injection E as <- <-;exact (IH p _ (H v eq_refl) _ _ L nt).
Qed.
Lemma after_declarations_mono {F} p (s:state 64 F) (P Q:state 64 F->Prop) :
(forall u,P u -> Q u) -> after_declarations s p P -> after_declarations s p Q.
Proof. revert p s;fix IH 1;intros p s mono;destruct p;try exact (mono s).
cbn [after_declarations];intros H v V;exact (IH p _ mono (H v V)).
Qed.




Definition init_dependencies := List.map strlit ["_decode_witness_node_mpt";"_decode_witness_node";"decode_witness_to_mpt";"state_init"].
End Qzad.

Module Qzae.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import asm.
Import panLang.
Import panSem panProps.
Import Qzb Qzc Qz16 Qz1e Qz25 Qz73 Qz71 Qz76 Qz77.
Open Scope N_scope.

Import Parameters SourceSemantics.
Import Qz1c Qz74 Qz8a.
Import Qz8b Qz8d.

Import string.
Import mlstring.
Import Qzf Qzd Qza.
Import Ast.

Import Qz17 Qz11 Qz12 Qz14 Qz13 Qz75 Qz16.
Import Qz8e Qz8f Qz1f.
Import Qz90 Qz22 Qz8a.
Import Qzad Qzac Qz9a Qz96.
Inductive witness_frame := ExtensionFrame | BranchFrame (slot:N).
Definition frame_work f := match f with ExtensionFrame=>1 | BranchFrame i=>3*(15-i)+1 end.
Fixpoint chain_work (fs:list witness_frame) := match fs with []=>0|f::rest=>frame_work f+chain_work rest end.
Definition frame_fields (mem:word 64->word_lab 64) (p:word 64) f :=
match f with
| ExtensionFrame=>mem (p+n2w 8)%w=panSem.Word(n2w 1)
| BranchFrame i=>i<16 /\ mem (p+n2w 8)%w=panSem.Word(n2w 2) /\ mem (p+n2w 32)%w=panSem.Word(n2w i)
end.
Fixpoint witness_chain (mem:word 64->word_lab 64) lo hi (top:word 64) fs : Prop :=
match fs with
| []=>top=n2w 0
| f::rest=>top<>n2w 0 /\ lo<=w2n top /\ w2n top+88<=hi /\ frame_fields mem top f /\
exists prev,mem top=panSem.Word prev /\ witness_chain mem (w2n top+88) hi prev rest
end.


Lemma witness_chain_protected fs mem mem' lo lo' hi top :
lo'<=lo -> hi<=dimword 64 ->
(forall a,lo<=w2n a<hi -> mem' a=mem a) ->
witness_chain mem lo hi top fs -> witness_chain mem' lo' hi top fs.
Proof.
revert top lo lo';induction fs as [|f fs IH];intros top lo lo' lower limit same chain;[exact chain|].
destruct chain as (nz & L & U & fields & prev & link & rest).
assert (off:forall i,i<88 -> w2n (top+n2w i)%w=w2n top+i) by (intros i lt;apply frame_slot_offset;lia).
cbn [witness_chain];split;[exact nz|split;[lia|split;[exact U|split]]].
- destruct f;cbn [frame_fields] in *;rewrite (same (top+n2w 8)%w) by (rewrite off by lia;lia);[exact fields|].
rewrite (same (top+n2w 32)%w) by (rewrite off by lia;lia);exact fields.
- exists prev;split;[rewrite same by lia;exact link|].
apply (IH prev (w2n top+88));try assumption;try lia;intros a bounds;apply same;lia.
Qed.
Definition decoder_rank free fs mode := free+chain_work fs+mode+1.
Lemma decoder_push p q floor fs f :
floor<=q -> q+88<=p ->
decoder_rank (q-floor) (f::fs) 2 < decoder_rank (p-floor) fs 1.
Proof. unfold decoder_rank;cbn [chain_work];destruct f;cbn [frame_work];lia. Qed.
Lemma decoder_branch_advance free fs i : i<15 ->
decoder_rank free (BranchFrame (i+1)::fs) 2 < decoder_rank free (BranchFrame i::fs) 0.
Proof. unfold decoder_rank;cbn [chain_work frame_work];lia. Qed.
Lemma decoder_pop free fs f :
decoder_rank free fs 0<decoder_rank free (f::fs) 0.
Proof. unfold decoder_rank;cbn [chain_work];destruct f;cbn [frame_work];lia. Qed.
End Qzae.

Module Qzaf.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import asm.
Import panLang.
Import panSem panProps.
Import Qzb Qzc Qz16 Qz1e Qz25 Qz73 Qz71 Qz76 Qz77.
Open Scope N_scope.

Import Parameters SourceSemantics.
Import Qz1c Qz74 Qz8a.
Import Qz8b Qz8d.

Import string.
Import mlstring.
Import Qzf Qzd Qza.
Import Ast.

Import Qz17 Qz11 Qz12 Qz14 Qz13 Qz75 Qz16.
Import Qz8e Qz8f Qz1f.
Import Qz90 Qz22 Qz8a.
Import Qz9a Qz9b Qzae.
Definition arena_pointers {F} (s:state 64 F) (hp fp sp:word 64) :=
FLOOKUP (globals s) (strlit "heap_ptr")=Some(ValWord hp) /\
FLOOKUP (globals s) (strlit "frame_mem_ptr")=Some(ValWord fp) /\
FLOOKUP (globals s) (strlit "scratch_ptr")=Some(ValWord sp).
Definition ordered_arenas (hp fp sp:word 64) :=
sourceBase<=w2n hp /\ w2n hp<=scratchStart /\ scratchStart<=w2n fp /\ w2n fp<=w2n sp /\ w2n sp<=scratchEnd /\
aligned 3 hp /\ aligned 3 fp /\ aligned 3 sp.
Definition guest_arenas {F} (s:state 64 F) := exists hp fp sp,arena_pointers s hp fp sp /\ ordered_arenas hp fp sp.
Lemma init_arenas {F} (s t:state 64 F) value : base_addr s=n2w sourceBase ->
evaluate(function_body guestFn_mem_init,s)=(Some(panSem.Return value),t) -> guest_arenas t.
Proof.
intros base E;unfold function_body in E;cbn [guestFn_mem_init body] in E.
do 3 (rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite fix_clock_evaluate in E;
rewrite (evaluate_eqn (Assign _ _ _)) in E;cbn [evaluate_body eval] in E;
match type of E with context [if ?c then _ else _]=>destruct c end;[|discriminate]).
rewrite evaluate_eqn in E;cbn [evaluate_body eval] in E;destruct (_<=?_) in E;[injection E as _ <-|discriminate].
exists (base_addr s),(n2w scratchStart),(n2w scratchEnd);split.
- unfold arena_pointers;cbn [empty_locals set_kvar set_locals set_global set_globals globals];rewrite !FLOOKUP_UPDATE;repeat split;reflexivity.
- rewrite base;unfold ordered_arenas;vm_compute;repeat split;discriminate || reflexivity.
Qed.
Lemma heap_preserves_arenas {F} (s t:state 64 F) n value :
guest_arenas s -> code s=guest_table -> has_word s (strlit "n") n ->
evaluate(function_body guestFn_alloc,s)=(Some(panSem.Return value),t) -> guest_arenas t.
Proof.
intros (hp & fp & sp & [Hp [Fp Sp]] & low & cap & floor & order & endsp & Ah & Af & As0) C arg E.
destruct (heap_alloc_return s t n value C arg E) as (p & Hp' & room & ceiling & ret & mem & G);rewrite Hp in Hp';injection Hp' as <-.
exists (heap_next hp n),fp,sp;split.
- unfold arena_pointers;rewrite G,!FLOOKUP_UPDATE;repeat split;assumption || reflexivity.
- specialize (room cap);unfold ordered_arenas;change (w2n heap_limit) with scratchStart in ceiling;repeat split;try assumption;try lia;apply aligned_align.
Qed.
Lemma scratch_preserves_arenas {F} (s t:state 64 F) n value :
guest_arenas s -> code s=guest_table -> has_word s (strlit "n") n ->
evaluate(function_body guestFn_scratch_alloc,s)=(Some(panSem.Return value),t) -> guest_arenas t.
Proof.
intros (hp & fp & sp & [Hp [Fp Sp]] & low & cap & floor & order & endsp & Ah & Af & As0) C arg E.
destruct (scratch_sized_return n s t value C arg E) as (p & f & Sp' & Fp' & above & room & ret & mem & G);rewrite Sp in Sp';rewrite Fp in Fp';injection Sp' as <-;injection Fp' as <-.
exists hp,fp,(scratch_base n sp);split.
- unfold arena_pointers;rewrite G,!FLOOKUP_UPDATE;repeat split;assumption || reflexivity.
- specialize (room order);unfold ordered_arenas;repeat split;try assumption;try lia.
unfold scratch_base;change (n2w 0-n2w 8:word 64)%w with ((UINT_MAXw:word 64) << 3)%w;rewrite <- align_bitwise_and;apply aligned_align.
Qed.
End Qzaf.

Module Qzb0.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import asm.
Import panLang.
Import panSem panProps.
Import Qzb Qzc Qz16 Qz1e Qz25 Qz73 Qz71 Qz76 Qz77.
Open Scope N_scope.

Import Parameters SourceSemantics.
Import Qz1c Qz74 Qz8a.
Import Qz8b Qz8d.

Import string.
Import mlstring.
Import Qzf Qzd Qza.
Import Ast.

Import Qz17 Qz11 Qz12 Qz14 Qz13 Qz75 Qz16.
Import Qz8e Qz8f Qz1f.
Import Qz90 Qz22 Qz8a.
Import Qz9b Qz96.
Definition scalar_field (names:list decname) (e:exp 64) :=
match e with Const _=>true | Var Local x=>List.existsb (fun k=>bool_decide(k=x)) names | _=>false end.
Definition scalar_bindings {F} names (s:state 64 F) := forall k,List.In k names -> exists w,FLOOKUP (locals s) k=Some(Val w).
Lemma scalar_value {F} names e (s:state 64 F) :
scalar_field names e=true -> scalar_bindings names s -> exists w,eval s e=Some(Val w).
Proof.
destruct e;cbn [scalar_field];try discriminate.
- intros;exists (panSem.Word w);reflexivity.
- destruct v;[|discriminate];intros M V;apply List.existsb_exists in M as [k [inside eq]].
apply bool_decide_spec in eq;subst;eapply V;exact inside.
Qed.
Fixpoint init_fields key names size (p:prog 64) :=
match p with
| Seq (Store (Op Add [Var Local k;Const off]) e) tail=>
bool_decide(k=key) && (w2n off+8<=?size) && scalar_field names e && init_fields key names size tail
| panLang.Return (Var Local k)=>bool_decide(k=key)
| _=>false end.
Lemma single_store_tail {F} a e tail (s t:state 64 F) addr w value :
eval s a=Some(ValWord addr) -> eval s e=Some(Val w) ->
evaluate(Seq (Store a e) tail,s)=(Some(panSem.Return value),t) ->
exists u, locals u=locals s /\ globals u=globals s /\
(forall x,x<>addr -> memory u x=memory s x) /\ evaluate(tail,u)=(Some(panSem.Return value),t).
Proof.
intros A V E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite fix_clock_evaluate in E.
rewrite (evaluate_eqn (Store _ _)) in E;cbn [evaluate_body] in E;rewrite A,V in E.
cbn [ValWord flatten mem_stores] in E;unfold mem_store in E;destruct (classical_dec (pred_set.IN addr (memaddrs s))) eqn:B;[|discriminate].
exists (set_memory (combin.UPDATE addr w (memory s)) s);split;[reflexivity|split;[reflexivity|split;[|exact E]]];intros x X;cbn [memory set_memory];rewrite combin.APPLY_UPDATE_THM;destruct (decide _);congruence.
Qed.
Definition outside_allocation (base:word 64) size (addr:word 64) := w2n addr<w2n base \/ w2n base+size<=w2n addr.
Lemma init_fields_effect {F} key names size p :
init_fields key names size p=true -> forall (s t:state 64 F) base value,
has_word s key base -> scalar_bindings names s -> w2n base+size<=dimword 64 ->
evaluate(p,s)=(Some(panSem.Return value),t) ->
value=ValWord base /\ globals t=globals s /\ (forall x,outside_allocation base size x -> memory t x=memory s x).
Proof.
revert p;fix IH 1;intros p check s t base value W S room E;destruct p;cbn [init_fields] in check;try discriminate.
- destruct p1;try discriminate;destruct e;try discriminate;destruct b;try discriminate.
destruct l as [|ea [|eb [|ec rest]]];try discriminate;destruct ea;try discriminate;destruct v;try discriminate;destruct eb;try discriminate.
repeat rewrite Bool.andb_true_iff in check;destruct check as [[[name offset] scalar] more];apply bool_decide_spec in name;subst.
apply N.leb_le in offset;destruct (scalar_value _ _ _ scalar S) as (v & V).
assert (addr:eval s (Op Add [Var Local key;Const w])=Some(ValWord(base+w)%w)).
{ cbn [eval extra.OPT_MMAP];rewrite W;change (Some(ValWord(base+(w+n2w 0))%w)=Some(ValWord(base+w)%w));rewrite (proj1 WORD_ADD_0);reflexivity. }
destruct (single_store_tail _ _ _ _ _ _ _ _ addr V E) as (u & Lu & Gu & mem & R).
assert (Wu:has_word u key base) by (unfold has_word;rewrite Lu;exact W).
assert (Su:scalar_bindings names u) by (intros k K;rewrite Lu;apply S,K).
destruct (IH _ more u t base value Wu Su room R) as (-> & G & M);split;[reflexivity|split;[congruence|]].
intros x O;rewrite (M _ O);apply mem;intros ->;unfold outside_allocation in O.
assert (P:w2n(base+w)%w=w2n base+w2n w) by (unfold word_add;rewrite w2n_n2w,N.mod_small;lia);lia.
- destruct e;try discriminate;destruct v;try discriminate;apply bool_decide_spec in check;subst.
rewrite evaluate_eqn in E;cbn [evaluate_body eval] in E;rewrite W in E;destruct (_<=?_);[injection E as <- <-;repeat split|discriminate].
Qed.

Lemma returned_bind_state {F} name sh f es p (s t:state 64 F) out :
evaluate(DecCall name sh f es p,s)=(Some(panSem.Return out),t) ->
exists vs b ls rt val z u, extra.OPT_MMAP (eval s) es=Some vs /\
lookup_code (code s) f vs=Some(b,(ls,rt)) /\
evaluate(b,set_locals ls (dec_clock s))=(Some(panSem.Return val),z) /\
evaluate(p,set_var name val (set_locals (locals s) z))=(Some(panSem.Return out),u) /\ t=leave_local s u name.
Proof.
rewrite evaluate_eqn;cbn [evaluate_body].
destruct (extra.OPT_MMAP _ _) as [vs|] eqn:Args;[|discriminate].
destruct (lookup_code _ _ _) as [[b [ls rt]]|] eqn:Look;[|discriminate].
destruct (clock s=?0);[discriminate|];rewrite fix_clock_evaluate.
destruct (evaluate(b,_)) as [[r|] z] eqn:B;[destruct r|];try discriminate.
destruct (_ && _)%bool;[|discriminate]. destruct (evaluate(p,_)) as [r u] eqn:U.
intros [= -> <-];exists vs,b,ls,rt,v,z,u;repeat split;assumption || reflexivity.
Qed.

Lemma alloc_lookup_fields : FLOOKUP guest_table (strlit "alloc")=Some ([(strlit "n",One)],(function_body guestFn_alloc,One)).
Proof. vm_compute;reflexivity. Qed.
Local Opaque guest_table.
Definition fresh_node {F} (s t:state 64 F) base size value :=
value=ValWord base /\ w2n base+size<=w2n (heap_next base (n2w size)) /\
w2n (heap_next base (n2w size))<=w2n heap_limit /\
globals t=globals s |+ (strlit "heap_ptr",ValWord(heap_next base (n2w size))) /\
forall x,outside_allocation base size x -> memory t x=memory s x.
Lemma fresh_fields {F} key names size p :
~List.In key names -> size<dimword 64 -> init_fields key names size p=true ->
forall (s t:state 64 F) base value, code s=guest_table ->
FLOOKUP (globals s) (strlit "heap_ptr")=Some(ValWord base) -> w2n base<=w2n heap_limit ->
scalar_bindings names s ->
evaluate(DecCall key One (strlit "alloc") [Const(n2w size)] p,s)=(Some(panSem.Return value),t) ->
fresh_node s t base size value.
Proof.
intros new small checks s t base value C H safe S E.
destruct (returned_bind_state _ _ _ _ _ _ _ _ E) as (vs & pc & ls & sh & ptr & u & v & args & L & init & fields & ->).
cbn [extra.OPT_MMAP eval] in args;injection args as <-;unfold lookup_code in L;rewrite C,alloc_lookup_fields in L;destruct (_ && _)%bool;[injection L as <- <- <-|discriminate].
apply (heap_alloc_return _ _ (n2w size) _) in init;[|exact C|unfold has_word;change (FLOOKUP (FEMPTY |+ (strlit "n",ValWord(n2w size:word 64))) (strlit "n")=Some(ValWord(n2w size)));rewrite FLOOKUP_UPDATE;reflexivity].
destruct init as (p0 & start & room & ceiling & -> & mem & glob).
change (FLOOKUP (globals s) (strlit "heap_ptr")=Some(ValWord p0)) in start;rewrite H in start;injection start as <-.
specialize (room safe);rewrite w2n_n2w,N.mod_small in room by exact small.
set (entry:=set_var key (ValWord base) (set_locals (locals s) u)) in fields.
assert (W:has_word entry key base) by (unfold has_word,entry;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct (decide _);congruence).
assert (V:scalar_bindings names entry).
{ intros k K;unfold entry;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct (decide _) as [eq|];[subst;contradiction|exact (S _ K)]. }
pose proof (w2n_lt heap_limit) as cap.
destruct (init_fields_effect _ _ _ _ checks entry v base value W V ltac:(lia) fields) as (-> & G & M).
unfold fresh_node;repeat split;try assumption.
- change (globals v=globals s |+ (strlit "heap_ptr",ValWord(heap_next base (n2w size))));rewrite G;exact glob.
- intros x outside;change (memory v x=memory s x);rewrite (M x outside);change (memory u x=memory s x);rewrite mem;reflexivity.
Qed.
Definition node_tail (d:decl 64) := match function_body d with DecCall _ _ _ _ p=>p|_=>panLang.Skip end.
Lemma hashed_fresh {F} (s t:state 64 F) base value : code s=guest_table ->
FLOOKUP (globals s) (strlit "heap_ptr")=Some(ValWord base) -> w2n base<=w2n heap_limit ->
scalar_bindings [strlit "hash"] s -> evaluate(function_body guestFn_node_new_hashed,s)=(Some(panSem.Return value),t) ->
fresh_node s t base 32 value.
Proof. apply (fresh_fields (strlit "nd") [strlit "hash"] 32 (node_tail guestFn_node_new_hashed));[intros [bad|bad];discriminate || contradiction|vm_compute;reflexivity|reflexivity]. Qed.
Lemma leaf_fresh {F} (s t:state 64 F) base value : code s=guest_table ->
FLOOKUP (globals s) (strlit "heap_ptr")=Some(ValWord base) -> w2n base<=w2n heap_limit ->
scalar_bindings (List.map strlit ["nib";"nlen";"vptr";"vlen"]) s ->
evaluate(function_body guestFn_node_new_leaf,s)=(Some(panSem.Return value),t) -> fresh_node s t base 64 value.
Proof. apply (fresh_fields (strlit "nd") _ 64 (node_tail guestFn_node_new_leaf));[cbn;intuition discriminate|vm_compute;reflexivity|reflexivity]. Qed.
Lemma extension_fresh {F} (s t:state 64 F) base value : code s=guest_table ->
FLOOKUP (globals s) (strlit "heap_ptr")=Some(ValWord base) -> w2n base<=w2n heap_limit ->
scalar_bindings (List.map strlit ["nib";"nlen";"child"]) s ->
evaluate(function_body guestFn_node_new_ext,s)=(Some(panSem.Return value),t) -> fresh_node s t base 56 value.
Proof. apply (fresh_fields (strlit "nd") _ 56 (node_tail guestFn_node_new_ext));[cbn;intuition discriminate|vm_compute;reflexivity|reflexivity]. Qed.


Import Qzae.
Theorem fresh_node_keeps_witness_chain {F} (s t:state 64 F) base size value lo hi top fs :
fresh_node s t base size value -> w2n heap_limit<=lo -> hi<=dimword 64 ->
witness_chain (memory s) lo hi top fs -> witness_chain (memory t) lo hi top fs.
Proof.
intros (_ & allocated & ceiling & _ & outside) floor limit chain.
apply (witness_chain_protected fs (memory s) (memory t) lo lo hi top);try assumption;try lia.
intros a range;apply outside;right;lia.
Qed.
End Qzb0.

Module Qzb1.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import asm.
Import panLang.
Import panSem panProps.
Import Qzb Qzc Qz16 Qz1e Qz25 Qz73 Qz71 Qz76 Qz77.
Open Scope N_scope.

Import Parameters SourceSemantics.
Import Qz1c Qz74 Qz8a.
Import Qz8b Qz8d.

Import string.
Import mlstring.
Import Qzf Qzd Qza.
Import Ast.

Import Qz17 Qz11 Qz12 Qz14 Qz13 Qz75 Qz16.
Import Qz8e Qz8f Qz1f.
Import Qz90 Qz22 Qz8a.
Definition aga := strlit "again".
Definition qhat := strlit "qhat".
Definition again_guard : exp 64 := Cmp Equal (Var Local aga) (Const(n2w 1)).
Definition again_body (outer lhs:exp 64) rhs change_r :=
Seq (Assign Local aga (Const(n2w 0)))
(If outer (If (Cmp Lower lhs (Panop Mul [Var Local qhat;Var Local rhs]))
(Seq (subtract_one qhat) (Seq (Assign Local (strlit "rhat") change_r) (Assign Local aga (Const(n2w 1))))) panLang.Skip) panLang.Skip).
Definition again_rank {F} (s:state 64 F) :=
if bool_decide (FLOOKUP (locals s) aga=Some(ValWord(n2w 1))) then 1+ordered_index w2n s qhat else 0.
Lemma assignment_state {F} dst e (s t:state 64 F) :
evaluate(Assign Local dst e,s)=(None,t) -> exists v,eval s e=Some v /\ t=set_var dst v s.
Proof. rewrite evaluate_eqn;cbn [evaluate_body];destruct (eval s e);[|discriminate];destruct (is_valid_value _ _ _ _);[intros [= <-];eauto|discriminate]. Qed.
Lemma if_or_skip {F} g p (s t:state 64 F) : evaluate(If g p panLang.Skip,s)=(None,t) ->
(exists w,eval s g=Some(ValWord w) /\ w<>n2w 0 /\ evaluate(p,s)=(None,t)) \/ t=s.
Proof. rewrite evaluate_eqn;cbn [evaluate_body];destruct (eval s g) as [[[w]|xs|nm xs]|];try discriminate.
destruct (bool_decide (w=n2w 0)) eqn:Z;cbn [negb];[rewrite evaluate_eqn;intros [= <-];auto|].
intro E;left;exists w;split;[reflexivity|split;[intros ->;pose proof (proj2 (bool_decide_spec _) (eq_refl (n2w 0:word 64)));congruence|exact E]].
Qed.
Lemma qhat_positive {F} lhs rhs (s:state 64 F) out :
eval s (Cmp Lower lhs (Panop Mul [Var Local qhat;Var Local rhs]))=Some(ValWord out) ->
out<>n2w 0 -> exists w,has_word s qhat w /\ 0<w2n w.
Proof.
cbn [eval extra.OPT_MMAP];destruct (eval s lhs) as [[[l]|xs|nm xs]|],
(FLOOKUP (locals s) qhat) as [[[q]|qs|nm' qs]|] eqn:Q,
(FLOOKUP (locals s) rhs) as [[[v]|vs|n vs]|];try discriminate.
intros H nz;change (Some(ValWord(if word_cmp Lower l (q*v)%w then n2w 1 else n2w 0))=Some(ValWord out)) in H.
cbn [word_cmp] in H;rewrite word_lo_w2n in H;destruct (N.ltb_spec (w2n l) (w2n(q*v)%w));[|injection H as <-;contradiction].
exists q;split;[exact Q|]. destruct (N.eqb_spec (w2n q) 0);[|lia].
assert (q=n2w 0) by (apply word_eq_w2n;assumption);subst q;rewrite (proj1 (WORD_MULT_CLAUSES v v)) in *;change (w2n(n2w 0:word 64)) with 0 in *;lia.
Qed.

Lemma again_guard_active {F} (s:state 64 F) v :
eval s again_guard=Some(ValWord v) -> v<>n2w 0 -> has_word s aga (n2w 1).
Proof.
cbn [again_guard eval];destruct (FLOOKUP (locals s) aga) as [[[w]|xs|nm xs]|] eqn:W;try discriminate.
change (Some(ValWord(if word_cmp Equal w (n2w 1) then n2w 1 else n2w 0))=Some(ValWord v) -> v<>n2w 0 -> has_word s aga (n2w 1)).
cbn [word_cmp];destruct (bool_decide (w=n2w 1)) eqn:E;[apply bool_decide_spec in E;subst w;auto|intros [= <-] H;contradiction].
Qed.
Lemma again_decreases {F} outer lhs rhs ch (s t:state 64 F):
has_word s aga (n2w 1) -> evaluate(again_body outer lhs rhs ch,s)=(None,t) ->
again_rank t<again_rank s.
Proof.
intros active B;unfold again_rank;rewrite (proj2 (bool_decide_spec _) active).
destruct (seq_done _ _ _ _ B) as (m & first & rest).
destruct (assignment_state _ _ _ _ first) as (v & [= <-] & ->).
set (u:=set_var aga (ValWord(n2w 0)) s) in *.
assert (off:bool_decide (FLOOKUP (locals u) aga=Some(ValWord(n2w 1)))=false).
{ apply Bool.not_true_is_false;rewrite bool_decide_spec;unfold u;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct (decide _) as [_|bad];[intros [= H];apply (f_equal (@w2n 64)) in H;discriminate|contradiction]. }
destruct (if_or_skip _ _ _ _ rest) as [(v & _ & _ & inner)| ->];[|rewrite off;lia].
destruct (if_or_skip _ _ _ _ inner) as [(v' & cmp & nz & sub)| ->];[|rewrite off;lia].
destruct (qhat_positive _ _ _ _ cmp nz) as (w & W & pos).
assert (W0:has_word s qhat w).
{ unfold has_word,u in W;cbn [set_var set_locals locals] in W;rewrite FLOOKUP_UPDATE in W;destruct (decide _) in W;[discriminate|exact W]. }
pose proof (countdown_running qhat (Seq (Assign Local (strlit "rhat") ch) (Assign Local aga (Const(n2w 1)))) u t w None eq_refl W sub (or_introl eq_refl)) as post.
rewrite (ordered_index_word _ _ _ _ post),(ordered_index_word _ _ _ _ W0),word_sub_w2n;
[change (w2n(n2w 1:word 64)) with 1;destruct (bool_decide (FLOOKUP (locals t) aga=Some(ValWord(n2w 1))));lia|apply WORD_LS;change (1<=w2n w);lia].
Qed.

Lemma correction_bound {F} outer lhs rhs ch (s t:state 64 F) r :
mapped s -> evaluate(While again_guard (again_body outer lhs rhs ch),s)=(r,t) -> r<>Some TimeOut ->
clock s<=1*again_rank s+clock t.
Proof.
intros M E good;eapply (ranked_while _ _ (fun st k=>mapped st /\ k=again_rank st) 1);
[|split;[exact M|reflexivity]|exact E|exact good].
intros st k v res u [Map ->] G nz clk B nt.
pose proof (again_guard_active _ _ G nz) as active.
assert (cost:@terminating_budget F (again_body outer lhs rhs ch) 0).
{ apply (term_summarize single_digit_prices single_digit_sound);reflexivity. }
pose proof (cost (dec_clock st) _ _ Map B nt) as spent.
split;[cbn [clock dec_clock set_clock] in spent;lia|].
assert (pos:0<again_rank st) by (unfold again_rank;rewrite (proj2 (bool_decide_spec _) active);lia).
destruct res as [res|];[destruct res|];try exact pos.
- exfalso;exact (no_continue (again_body outer lhs rhs ch) eq_refl _ _ B).
- exists (again_rank u);split;[exact (again_decreases _ _ _ _ (dec_clock st) _ active B)|split;[exact (mapped_preserved _ _ _ _ B Map)|reflexivity]].
Qed.

Fixpoint correction_site (p:prog 64) : option (prog 64) :=
match p with
| While (Cmp Equal (Var Local name) (Const w)) b =>
if bool_decide (name=aga) then Some p else correction_site b
| While _ b | Dec _ _ _ b | DecCall _ _ _ _ b => correction_site b
| Seq a b | If _ a b => match correction_site a with Some q=>Some q|None=>correction_site b end
| _ => None end.
Definition divmnu_correction := match correction_site (function_body guestFn_divmnu) with
|Some p=>p|None=>panLang.Skip end.
Lemma divmnu_correction_bound {F} (s t:state 64 F) r :
mapped s -> evaluate(divmnu_correction,s)=(r,t) -> r<>Some TimeOut ->
clock s<=1*again_rank s+clock t.
Proof.
apply (correction_bound
(Cmp Lower (Var Local (strlit "rhat")) (Const(n2w 4294967296)))
(Op Or [panLang.Shift ast.Lsl (Var Local (strlit "rhat")) (Const(n2w 32));Var Local (strlit "ujn2")])
(strlit "vsec") (Op Add [Var Local (strlit "rhat");Var Local (strlit "vtop")])).
Qed.
End Qzb1.

Module Qzb2.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import asm.
Import panLang.
Import panSem panProps.
Import Qzb Qzc Qz16 Qz1e Qz25 Qz73 Qz71 Qz76 Qz77.
Open Scope N_scope.

Import Parameters SourceSemantics.
Import Qz1c Qz74 Qz8a.
Import Qz8b Qz8d.

Import string.
Import mlstring.
Import Qzf Qzd Qza.
Import Ast.

Import Qz17 Qz11 Qz12 Qz14 Qz13 Qz75 Qz16.
Import Qz8e Qz8f Qz1f.
Import Qz90 Qz22 Qz8a.
Import Qzae Qzac Qzad Qzb1.
Definition empty_mode := strlit "mode".
Definition top_key := strlit "top".
Definition go_key := strlit "go".
Lemma branch_guard {F} (s:state 64 F) k w v :
has_word s k w -> eval s (Cmp Equal (Var Local k) (Const v)) =
Some(ValWord(if bool_decide (w=v) then n2w 1 else n2w 0)).
Proof. intros H;cbn [eval];rewrite H;reflexivity. Qed.
Lemma take_false {F} g p q (s:state 64 F) :
eval s g=Some(ValWord(n2w 0)) -> evaluate(If g p q,s)=evaluate(q,s).
Proof. intros G;rewrite (evaluate_eqn (If _ _ _));cbn [evaluate_body];rewrite G;reflexivity. Qed.
Lemma take_true {F} g p q (s:state 64 F) :
eval s g=Some(ValWord(n2w 1)) -> evaluate(If g p q,s)=evaluate(p,s).
Proof. intros G;rewrite (evaluate_eqn (If _ _ _));cbn [evaluate_body];rewrite G;reflexivity. Qed.
Lemma empty_witness_body {F} (s:state 64 F) :
has_word s empty_mode (n2w 0) -> has_word s top_key (n2w 0) ->
evaluate(snd witness_loop,s)=evaluate(Assign Local go_key (Const(n2w 0)),s).
Proof.
intros M T;cbv [witness_loop snd function_body guestFn__decode_witness_node_body body].
etransitivity;[apply take_false;rewrite (branch_guard _ _ _ _ M);reflexivity|].
etransitivity;[apply take_false;rewrite (branch_guard _ _ _ _ M);reflexivity|].
apply take_true;rewrite (branch_guard _ _ _ _ T);reflexivity.
Qed.
Lemma stopped_witness {F} (s:state 64 F) : has_word s go_key (n2w 0) ->
evaluate(witness_scan,s)=(None,s).
Proof.
intros H;unfold witness_scan;rewrite evaluate_eqn;cbn [evaluate_body].
change (eval s (fst witness_loop)) with (eval s (Cmp NotEqual (Var Local go_key) (Const(n2w 0)))).
cbn [eval];rewrite H;reflexivity.
Qed.
End Qzb2.

Module Qzb3.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import asm.
Import panLang.
Import panSem panProps.
Import Qzb Qzc Qz16 Qz1e Qz25 Qz73 Qz71 Qz76 Qz77.
Open Scope N_scope.

Import Parameters SourceSemantics.
Import Qz1c Qz74 Qz8a.
Import Qz8b Qz8d.

Import string.
Import mlstring.
Import Qzf Qzd Qza.
Import Ast.

Import Qz17 Qz11 Qz12 Qz14 Qz13 Qz75 Qz16.
Import Qz8e Qz8f Qz1f.
Import Qz90 Qz22 Qz8a.
Import Qzac Qzae Qz96 Qz9c Qz9d Qzb2 Qzb1.
Definition pushed_pointer : exp 64 := RField 1 (Var Local (strlit "d")).
Definition install_witness := match snd witness_loop with
| If _ (DecCall _ _ _ _ (If _ _ p)) _=>p|_=>panLang.Skip end.
Lemma link_witness {F} (s t:state 64 F) addr rhs q top lo hi fs f :
eval s addr=Some(ValWord q) -> eval s rhs=Some(ValWord top) -> q<>n2w 0 ->
w2n q+88<=lo -> lo<=hi -> hi<=dimword 64 ->
frame_fields (memory s) q f -> witness_chain (memory s) lo hi top fs ->
evaluate(Store addr rhs,s)=(None,t) -> witness_chain (memory t) (w2n q) hi q (f::fs).
Proof.
intros A V nz before valid bound fields chain E.
destruct (stored_word _ _ _ _ _ _ A V E) as (_ & link & other).
assert (sep:forall i,0<i<88 -> (q+n2w i)%w<>q).
{ intros i range eq;apply (f_equal w2n) in eq;rewrite frame_slot_offset in eq by lia;lia. }
cbn [witness_chain];split;[exact nz|split;[lia|split;[lia|split]]].
- destruct f;cbn [frame_fields] in *;rewrite other by (apply sep;lia);[exact fields|].
rewrite (other (q+n2w 32)%w) by (apply sep;lia);exact fields.
- exists top;split;[exact link|];apply (witness_chain_protected fs (memory s) (memory t) lo);try assumption.
intros a range;apply other;intros ->;lia.
Qed.
Definition first_slot f : word 64 := match f with ExtensionFrame=>n2w 1|BranchFrame _=>n2w 0 end.
Lemma select_slot {F} (s t:state 64 F) q f : has_word s top_key q -> frame_fields (memory s) q f ->
evaluate(If (Cmp Equal (panLang.Load One (increment top_key (n2w 8))) (Const(n2w 1)))
(Assign Local (strlit "slot") (Const(n2w 1))) (Assign Local (strlit "slot") (Const(n2w 0))),s)=(None,t) ->
t=set_var (strlit "slot") (ValWord(first_slot f)) s.
Proof.
intros W K E;rewrite evaluate_eqn in E;cbn [evaluate_body eval] in E.
change (eval s (increment top_key (n2w 8))) with (eval s (increment top_key (n2w 8))) in E.
rewrite (increment_eval _ _ _ _ W) in E;cbn [ValWord mem_load mem_load_f] in E.
destruct (classical_dec (pred_set.IN (q+n2w 8)%w (memaddrs s)));[|discriminate E].
destruct f;cbn [frame_fields] in K;[rewrite K in E|destruct K as (_ & kind & _);rewrite kind in E].
change (evaluate(Assign Local (strlit "slot") (Const(n2w 1)),s)=(None,t)) in E.
2:change (evaluate(Assign Local (strlit "slot") (Const(n2w 0)),s)=(None,t)) in E.
all:
destruct (assignment_state _ _ _ _ E) as (v & [= <-] & ->);reflexivity.
Qed.

Theorem install_witness_state {F} (s t:state 64 F) tag q top floor lo hi fs f :
FLOOKUP (locals s) (strlit "d")=Some(panSem.RStruct [tag;ValWord q]) ->
has_word s top_key top -> q<>n2w 0 -> floor<=w2n q -> w2n q+88<=lo -> lo<=hi -> hi<=dimword 64 ->
frame_fields (memory s) q f -> witness_chain (memory s) lo hi top fs ->
evaluate(install_witness,s)=(None,t) ->
witness_chain (memory t) (w2n q) hi q (f::fs) /\
has_word t top_key q /\ has_word t empty_mode (n2w 2) /\ has_word t (strlit "slot") (first_slot f) /\
globals t=globals s /\ decoder_rank (w2n q-floor) (f::fs) 2 < decoder_rank (lo-floor) fs 1.
Proof.
intros D T nz floor_le before valid limit fields chain E.
destruct (seq_done _ _ _ _ E) as (u & link & U);destruct (seq_done _ _ _ _ U) as (v & top_set & V);
destruct (seq_done _ _ _ _ V) as (z & choose & mode_set).
assert (A:eval s (Op Add [pushed_pointer;Const(n2w 0)])=Some(ValWord q)).
{ cbn [pushed_pointer eval extra.OPT_MMAP];rewrite D;change (Some(ValWord(q+n2w 0)%w)=Some(ValWord q));rewrite (proj1 WORD_ADD_0);reflexivity. }
pose proof (link_witness s u _ (Var Local top_key) q top lo hi fs f A T nz before valid limit fields chain link) as extended.
destruct (store_keeps_bindings _ _ _ _ link) as (L & G).
destruct (assignment_state _ _ _ _ top_set) as (p & P & ->).
cbn [eval] in P;rewrite L,D in P;injection P as <-.
set (entry:=set_var _ _ u) in choose.
assert (new_top:has_word entry top_key q) by (unfold has_word,entry;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert (new_fields:frame_fields (memory entry) q f) by exact (proj1 (proj2 (proj2 (proj2 extended)))).
pose proof (select_slot entry z q f new_top new_fields choose) as ->.
destruct (assignment_state _ _ _ _ mode_set) as (v & [= <-] & ->).
split;[exact extended|];unfold has_word,entry,empty_mode,top_key;cbn [set_var set_locals locals globals];rewrite !FLOOKUP_UPDATE;repeat split;try reflexivity;try exact G;apply decoder_push;assumption.
Qed.
End Qzb3.

Module Qzb4.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import asm.
Import panLang.
Import panSem panProps.
Import Qzb Qzc Qz16 Qz1e Qz25 Qz73 Qz71 Qz76 Qz77.
Open Scope N_scope.

Import Parameters SourceSemantics.
Import Qz1c Qz74 Qz8a.
Import Qz8b Qz8d.

Import string.
Import mlstring.
Import Qzf Qzd Qza.
Import Ast.

Import Qz17 Qz11 Qz12 Qz14 Qz13 Qz75 Qz16.
Import Qz8e Qz8f Qz1f.
Import Qz90 Qz22 Qz8a.
Import Qzac Qzae Qz9c Qz9d Qzb0 Qz96.
Fixpoint allocation_tail (key:decname) (p:prog 64) : option (prog 64) :=
match p with
| DecCall dst _ fn _ tail=>if bool_decide(dst=key /\ fn=strlit "scratch_alloc") then Some tail else allocation_tail key tail
| Dec _ _ _ q=>allocation_tail key q
| Seq a b|If _ a b=>match allocation_tail key a with Some q=>Some q|None=>allocation_tail key b end
| _=>None end.
Definition frame_init key := match allocation_tail key (function_body guestFn__decode_step) with Some p=>p|None=>panLang.Skip end.
Definition field_writes := list (N*word 64).
Fixpoint store_trace {F} (s:state 64 F) base result (writes:field_writes) (p:prog 64) : Prop :=
match writes,p with
| [],panLang.Return e=>forall u:state 64 F,locals u=locals s -> eval u e=Some result
| (i,w)::rest,Seq (Store a e) tail=>
(forall u:state 64 F,locals u=locals s -> eval u a=Some(ValWord(base+n2w i)%w) /\ eval u e=Some(ValWord w)) /\
store_trace s base result rest tail
| _,_=>False end.
Fixpoint written_value base (writes:field_writes) (a:word 64) (old:word_lab 64) :=
match writes with
| []=>old
| (i,w)::rest=>written_value base rest a (if decide (a=(base+n2w i)%w) then panSem.Word w else old)
end.
Lemma store_trace_sound {F} (orig s t:state 64 F) base result writes p v :
locals s=locals orig -> store_trace orig base result writes p ->
evaluate(p,s)=(Some(panSem.Return v),t) ->
v=result /\ globals t=globals s /\ forall a,memory t a=written_value base writes a (memory s a).
Proof.
revert p s;induction writes as [|[i w] rest IH];intros p s L;destruct p;cbn [store_trace];try contradiction.
- intros V E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite (V _ L) in E;destruct (_<=?_) in E;[injection E as <- <-;auto|discriminate].
- destruct p1;try contradiction;intros [values trace] E;destruct (values _ L) as [addr value].
rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite fix_clock_evaluate in E.
rewrite (evaluate_eqn (Store _ _)) in E;cbn [evaluate_body] in E;rewrite addr,value in E.
cbn [ValWord flatten mem_stores] in E;unfold mem_store in E;destruct (classical_dec (pred_set.IN (base+n2w i)%w (memaddrs s)));[|discriminate].
destruct (IH p2 (set_memory (combin.UPDATE (base+n2w i)%w (panSem.Word w) (memory s)) s) L trace E) as (-> & G & M);split;[reflexivity|split;[exact G|]].
intro a;rewrite (M a);cbn [written_value set_memory memory];rewrite combin.APPLY_UPDATE_THM;destruct (decide _), (decide _);congruence.
Qed.
Lemma offset_equal (base:word 64) x y : x<dimword 64 -> y<dimword 64 ->
(base+n2w x)%w=(base+n2w y)%w <-> x=y.
Proof.
intros X Y;split;[intro E|intros ->;reflexivity].
assert (n2w x=n2w y:>word 64) by (replace (n2w x:word 64) with ((base+n2w x)-base)%w by stack_removeProof.wring;
rewrite E;stack_removeProof.wring).
apply (f_equal w2n) in H;rewrite !w2n_n2w,!N.mod_small in H by assumption;exact H.
Qed.
Fixpoint offset_value (writes:field_writes) i (old:word_lab 64) :=
match writes with []=>old | (j,w)::rest=>offset_value rest i (if i=?j then panSem.Word w else old) end.
Lemma read_written_offset writes base i old : i<dimword 64 -> List.Forall (fun x:N*word 64=>fst x<dimword 64) writes ->
written_value base writes (base+n2w i)%w old=offset_value writes i old.
Proof.
intros I H;revert old;induction H as [|[j w] rest J R IH];intros old;[reflexivity|].
cbn [written_value offset_value];rewrite IH;destruct (decide _) as [eq|ne],(N.eqb_spec i j);try reflexivity.
- apply offset_equal in eq;assumption || contradiction.
- subst;contradiction.
Qed.

Definition built_record (q:word 64) : panSem.v 64 := panSem.RStruct [ValWord(n2w 1);ValWord q].
Definition branch_writes br arr p n : field_writes := [(8,n2w 2);(16,br);(24,arr);(32,n2w 0);(40,n2w 0);(48,p);(56,n)].
Definition extension_writes arr p n np nl : field_writes := [(8,n2w 1);(24,arr);(48,p);(56,n);(64,np);(72,nl)].
Ltac trace_field :=
intros u L;cbn [eval extra.OPT_MMAP];rewrite L;
repeat match goal with H:FLOOKUP _ _=Some _ |- context [FLOOKUP ?ls ?k]=>progress rewrite H end;
try split;reflexivity.
Lemma branch_trace {F} (s:state 64 F) q br arr p n :
has_word s (strlit "rec2") q -> has_word s (strlit "br") br -> has_word s (strlit "arr") arr ->
has_word s (strlit "p") p -> has_word s (strlit "n") n ->
store_trace s q (built_record q) (branch_writes br arr p n) (frame_init (strlit "rec2")).
Proof.
unfold has_word;intros Q B A P Narg;
cbv [frame_init allocation_tail function_body guestFn__decode_step body branch_writes store_trace];
repeat (split;[trace_field|]);trace_field.
Qed.
Lemma extension_trace {F} (s:state 64 F) q arr p n np nl flag :
has_word s (strlit "rec") q -> has_word s (strlit "arr") arr -> has_word s (strlit "p") p ->
has_word s (strlit "n") n -> FLOOKUP (locals s) (strlit "cn")=Some(panSem.RStruct [ValWord np;ValWord nl;flag]) ->
store_trace s q (built_record q) (extension_writes arr p n np nl) (frame_init (strlit "rec")).
Proof.
unfold has_word;intros Q A P Narg CN;
cbv [frame_init allocation_tail function_body guestFn__decode_step body extension_writes store_trace];
repeat (split;[trace_field|]);trace_field.
Qed.

Lemma written_outside ws q a old :
List.Forall (fun x:N*word 64=>fst x<88) ws -> w2n q+88<=dimword 64 -> outside_allocation q 88 a ->
written_value q ws a old=old.
Proof.
intros fields room O;revert old;induction fields as [|[i w] rest bound next IH];intros old;[reflexivity|].
cbn [written_value];rewrite IH;destruct (decide _) as [->|];[|reflexivity].
unfold outside_allocation in O;cbn [fst] in bound;rewrite frame_slot_offset in O by lia;lia.
Qed.
Definition record_ready {F} (s t:state 64 F) q value f :=
value=built_record q /\ globals t=globals s /\ frame_fields (memory t) q f /\
forall a,outside_allocation q 88 a -> memory t a=memory s a.
Lemma traced_record_ready {F} (s t:state 64 F) q value f ws program :
store_trace s q (built_record q) ws program -> List.Forall (fun x:N*word 64=>fst x<88) ws ->
(forall old,offset_value ws 8 old=panSem.Word(match f with ExtensionFrame=>n2w 1|BranchFrame _=>n2w 2 end)) ->
(match f with ExtensionFrame=>True|BranchFrame i=>i<16 /\ forall old,offset_value ws 32 old=panSem.Word(n2w i) end) ->
w2n q+88<=dimword 64 -> evaluate(program,s)=(Some(panSem.Return value),t) -> record_ready s t q value f.
Proof.
intros trace small kind index room E;destruct (store_trace_sound _ _ _ _ _ _ _ _ eq_refl trace E) as (-> & G & M).
assert (fit:List.Forall (fun x:N*word 64=>fst x<dimword 64) ws).
{ eapply List.Forall_impl;[|exact small];intros x H;exact (N.lt_trans (fst x) 88 (dimword 64) H ltac:(vm_compute;reflexivity)). }
assert (K:memory t (q+n2w 8)%w=panSem.Word(match f with ExtensionFrame=>n2w 1|BranchFrame _=>n2w 2 end)).
{ rewrite M,read_written_offset;[apply kind|vm_compute;reflexivity|exact fit]. }
split;[reflexivity|split;[exact G|split]].
- destruct f;[exact K|];destruct index as [bound index];split;[exact bound|split;[exact K|]].
rewrite M,read_written_offset;[apply index|vm_compute;reflexivity|exact fit].
- intros a O;rewrite M;apply written_outside;assumption.
Qed.
Theorem initialized_branch_record {F} (s t:state 64 F) q br arr p n v :
has_word s (strlit "rec2") q -> has_word s (strlit "br") br -> has_word s (strlit "arr") arr ->
has_word s (strlit "p") p -> has_word s (strlit "n") n -> w2n q+88<=dimword 64 ->
evaluate(frame_init (strlit "rec2"),s)=(Some(panSem.Return v),t) -> record_ready s t q v (BranchFrame 0).
Proof.
intros Q B A P Narg;apply (traced_record_ready _ _ _ _ _ _ _ (branch_trace _ _ _ _ _ _ Q B A P Narg));
[repeat constructor|reflexivity|split;[vm_compute;reflexivity|reflexivity]].
Qed.
Theorem initialized_extension_record {F} (s t:state 64 F) q arr p n np nl flag v :
has_word s (strlit "rec") q -> has_word s (strlit "arr") arr -> has_word s (strlit "p") p ->
has_word s (strlit "n") n -> FLOOKUP (locals s) (strlit "cn")=Some(panSem.RStruct [ValWord np;ValWord nl;flag]) ->
w2n q+88<=dimword 64 -> evaluate(frame_init (strlit "rec"),s)=(Some(panSem.Return v),t) -> record_ready s t q v ExtensionFrame.
Proof.
intros Q A P Narg CN;apply (traced_record_ready _ _ _ _ _ _ _ (extension_trace _ _ _ _ _ _ _ _ Q A P Narg CN));
[repeat constructor|reflexivity|exact Logic.I].
Qed.
End Qzb4.

Module Qzb5.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import asm.
Import panLang.
Import panSem panProps.
Import Qzb Qzc Qz16 Qz1e Qz25 Qz73 Qz71 Qz76 Qz77.
Open Scope N_scope.

Import Parameters SourceSemantics.
Import Qz1c Qz74 Qz8a.
Import Qz8b Qz8d.

Import string.
Import mlstring.
Import Qzf Qzd Qza.
Import Ast.

Import Qz17 Qz11 Qz12 Qz14 Qz13 Qz75 Qz16.
Import Qz8e Qz8f Qz1f.
Import Qz90 Qz22 Qz8a.
Import Qzac Qzae Qzb3 Qz96 Qz9c Qz9d Qzb2 Qzb1.
Import Qz92 Qzb4.
Definition slice_write_body :=
match function_body guestFn_rlp_list_to_slices with
| DecCall _ _ _ _ (DecCall _ _ _ _ (Dec _ _ _ (Dec _ _ _ (Seq (While _ (DecCall _ _ _ _ p)) _))))=>p
| _=>panLang.Skip end.
Definition slice_address (arr i:word 64) := indexed_word arr i 16.
Definition descriptor {F} (s:state 64 F) arr i start len :=
memory s (slice_address arr i)=panSem.Word start /\ memory s (slice_address arr i+n2w 8)%w=panSem.Word len.
Lemma slice_write_body_effect {F} (s t:state 64 F) arr i p off len :
has_word s (strlit "arr") arr -> has_word s (strlit "i") i ->
has_word s (strlit "p") p -> has_word s (strlit "off") off -> has_word s (strlit "total") len ->
evaluate(slice_write_body,s)=(None,t) ->
descriptor t arr i (p+off)%w len /\
has_word t (strlit "off") (off+len)%w /\ has_word t (strlit "i") (i+n2w 1)%w /\ globals t=globals s /\
forall a,a<>slice_address arr i -> a<>(slice_address arr i+n2w 8)%w -> memory t a=memory s a.
Proof.
intros Arr I P O Len E.
destruct (seq_done _ _ _ _ E) as (u & W1 & Next).
destruct (seq_done _ _ _ _ Next) as (z & W2 & Tail).
destruct (seq_done _ _ _ _ Tail) as (v & Off & Inc).
destruct (store_keeps_bindings _ _ _ _ W1) as (Lu & Gu).
destruct (store_keeps_bindings _ _ _ _ W2) as (Lz & Gz).
pose proof (indexed_eval _ _ _ _ _ 16 Arr I) as Addr.
pose proof (plus_vars _ _ _ _ _ P O) as Src.
destruct (stored_word _ _ _ _ _ _ Addr Src W1) as (_ & First & Other1).
assert (Addr8:eval u (Op Add [Var Local (strlit "arr");Panop Mul [Var Local (strlit "i");Const(n2w 16)];Const(n2w 8)])=Some(ValWord(slice_address arr i+n2w 8)%w)).
{ cbn [eval extra.OPT_MMAP];rewrite Lu,Arr,I;unfold slice_address,indexed_word.
change (Some(ValWord(arr+(i*n2w 16+(n2w 8+n2w 0)))%w)=Some(ValWord((arr+i*n2w 16)+n2w 8)%w)).
rewrite (proj1 WORD_ADD_0),WORD_ADD_ASSOC;reflexivity. }
assert (T:has_word u (strlit "total") len) by (unfold has_word;rewrite Lu;exact Len).
destruct (stored_word _ _ _ (Var Local (strlit "total")) _ _ Addr8 T W2) as (_ & Second & Other2).
assert (Oz:has_word z (strlit "off") off) by (unfold has_word;rewrite Lz,Lu;exact O).
assert (Tz:has_word z (strlit "total") len) by (unfold has_word;rewrite Lz;exact T).
destruct (assignment_state _ _ _ _ Off) as (val & Eval & ->);rewrite (plus_vars _ _ _ _ _ Oz Tz) in Eval;injection Eval as <-.
assert (Iv:has_word (set_var (strlit "off") (ValWord(off+len)%w) z) (strlit "i") i).
{ unfold has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE,Lz,Lu;exact I. }
destruct (assignment_state _ _ _ _ Inc) as (val & Eval & ->);change (eval (set_var (strlit "off") (ValWord(off+len)%w) z) (increment (strlit "i") (n2w 1))=Some val) in Eval;rewrite (increment_eval _ _ _ (n2w 1) Iv) in Eval;injection Eval as <-.
assert (distinct:slice_address arr i<>(slice_address arr i+n2w 8)%w).
{ intro H;assert (bad:0=8) by (apply (proj1 (offset_equal (slice_address arr i) 0 8 ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity)));rewrite (proj1 WORD_ADD_0);exact H);discriminate. }
unfold descriptor,has_word;cbn [set_var set_locals locals memory globals];rewrite !FLOOKUP_UPDATE.
repeat split;try reflexivity;try exact Second;try congruence.
- rewrite Other2 by exact distinct;exact First.
- intros a D1 D2;rewrite Other2,Other1 by assumption;reflexivity.
Qed.

Definition bounded_descriptors {F} (s:state 64 F) arr (count lo hi:N) :=
forall j,j<count -> exists p n,descriptor s arr (n2w j) p n /\
lo<=w2n p /\ 0<w2n n /\ w2n p+w2n n<=hi.

Lemma descriptor_offset arr j k :
slice_address arr (n2w j)=(arr+n2w (j*16))%w /\
(slice_address arr (n2w j)+n2w k)%w=(arr+n2w (j*16+k))%w.
Proof.
unfold slice_address,indexed_word;rewrite word_mul_n2w;split;[reflexivity|].
rewrite <-WORD_ADD_ASSOC,word_add_n2w;reflexivity.
Qed.

Theorem extend_bounded_descriptors {F} (s t:state 64 F) arr i p off len lo hi :
bounded_descriptors s arr i lo hi ->
(i+1)*16<=dimword 64 -> hi<dimword 64 -> lo<=w2n p -> 0<w2n len ->
w2n p+w2n off+w2n len<=hi ->
has_word s (strlit "arr") arr -> has_word s (strlit "i") (n2w i) ->
has_word s (strlit "p") p -> has_word s (strlit "off") off -> has_word s (strlit "total") len ->
evaluate(slice_write_body,s)=(None,t) -> bounded_descriptors t arr (i+1) lo hi.
Proof.
intros prefix capacity cap low nz upper A I P O L E.
destruct (slice_write_body_effect _ _ _ _ _ _ _ A I P O L E) as (written & _ & _ & _ & untouched).
intros j lt;destruct (N.eq_dec j i) as [->|ne].
- exists (p+off)%w,len;split;[exact written|];unfold word_add;rewrite w2n_n2w,N.mod_small by lia;lia.
- destruct (prefix j ltac:(lia)) as (src & size & [addr length] & bounds).
exists src,size;split;[|exact bounds];unfold descriptor.
split;rewrite untouched;try assumption;
rewrite ?(proj2 (descriptor_offset arr j 8)),?(proj2 (descriptor_offset arr i 8)),
?(proj1 (descriptor_offset arr j 8)),?(proj1 (descriptor_offset arr i 8));
intro EQ;apply offset_equal in EQ;lia.
Qed.
End Qzb5.

Module Qzb6.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import asm.
Import panLang.
Import panSem panProps.
Import Qzb Qzc Qz16 Qz1e Qz25 Qz73 Qz71 Qz76 Qz77.
Open Scope N_scope.

Import Parameters SourceSemantics.
Import Qz1c Qz74 Qz8a.
Import Qz8b Qz8d.

Import string.
Import mlstring.
Import Qzf Qzd Qza.
Import Ast.

Import Qz17 Qz11 Qz12 Qz14 Qz13 Qz75 Qz16.
Import Qz8e Qz8f Qz1f.
Import Qz90 Qz22 Qz8a.
Import Qzac Qzae Qzb3 Qz96 Qz9c Qz9d Qzb2 Qzb1.
Import Qz92 Qzb4.
Import option.
Import Qzb5 Qza1 Qza2.
Definition slice_iteration :=
match function_body guestFn_rlp_list_to_slices with
| DecCall _ _ _ _ (DecCall _ _ _ _ (Dec _ _ _ (Dec _ _ _ (Seq (While _ p) _))))=>p
| _=>panLang.Skip end.

Lemma unchecked_lookup : FLOOKUP guest_table (strlit "rlp_item_total_unchecked")=
Some ([(strlit "p",One)],(function_body guestFn_rlp_item_total_unchecked,One)).
Proof. vm_compute;reflexivity. Qed.
Local Opaque guest_table evaluate slice_write_body.
Lemma unchecked_preserves {F} : @preserves_call F (strlit "rlp_item_total_unchecked").
Proof. eapply (read_only_entry rlp_length_env);[exact unchecked_lookup|apply rlp_length_read_only|vm_compute;reflexivity]. Qed.

Definition reads_total {F} (s:state 64 F) addr len :=
forall pc ls rt v z,lookup_code guest_table (strlit "rlp_item_total_unchecked") [ValWord addr]=Some(pc,(ls,rt)) ->
evaluate(pc,set_locals ls (dec_clock s))=(Some(panSem.Return v),z) -> v=ValWord len.

Theorem slice_iteration_effect {F} (s t:state 64 F) arr i p off len lo hi :
code s=guest_table -> reads_total s (p+off)%w len ->
bounded_descriptors s arr i lo hi -> (i+1)*16<=dimword 64 ->
hi<dimword 64 -> lo<=w2n p -> 0<w2n len -> w2n p+w2n off+w2n len<=hi ->
has_word s (strlit "arr") arr -> has_word s (strlit "i") (n2w i) ->
has_word s (strlit "p") p -> has_word s (strlit "off") off ->
evaluate(slice_iteration,s)=(None,t) ->
bounded_descriptors t arr (i+1) lo hi /\ has_word t (strlit "off") (off+len)%w /\
has_word t (strlit "i") (n2w i+n2w 1)%w /\ globals t=globals s /\
(forall a,a<>slice_address arr (n2w i) -> a<>(slice_address arr (n2w i)+n2w 8)%w -> memory t a=memory s a).
Proof.
intros C Read Prefix Capacity Cap Base Positive End A I P O E.
change (evaluate(DecCall (strlit "total") One (strlit "rlp_item_total_unchecked")
[Op Add [Var Local (strlit "p");Var Local (strlit "off")]] slice_write_body,s)=(None,t)) in E.
rewrite evaluate_eqn in E;cbn [evaluate_body extra.OPT_MMAP] in E.
rewrite (plus_vars _ _ _ _ _ P O),C in E;cbn [OPTION_BIND] in E.
destruct (lookup_code _ _ _) as [[pc [ls rt]]|] eqn:L;[|discriminate].
destruct (clock s=?0);[discriminate|];rewrite fix_clock_evaluate in E.
destruct (evaluate(pc,_)) as [[res|] z] eqn:B;[destruct res|];try discriminate E.
match type of B with context [panSem.Return ?v]=>pose proof (unchecked_preserves _ _ _ _ L (set_locals ls (dec_clock s)) z _ C B) as MG;
rewrite (Read _ _ _ _ _ L B) in E end.
destruct (_ && _)%bool;[|discriminate].
match type of E with context [evaluate(slice_write_body,?u)]=>set (entry:=u) in * end.
destruct (evaluate(slice_write_body,entry)) as [r u] eqn:W;injection E as -> <-.
unfold memory_globals in MG;injection MG as Mem Glob.
assert (M:memory entry=memory s) by exact Mem.
assert (G:globals entry=globals s) by exact Glob.
assert (AE:has_word entry (strlit "arr") arr) by (unfold entry,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact A).
assert (IE:has_word entry (strlit "i") (n2w i)) by (unfold entry,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact I).
assert (PE:has_word entry (strlit "p") p) by (unfold entry,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact P).
assert (OE:has_word entry (strlit "off") off) by (unfold entry,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact O).
assert (TE:has_word entry (strlit "total") len) by (unfold entry,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert (Prev:bounded_descriptors entry arr i lo hi) by (unfold bounded_descriptors,descriptor in *;rewrite M;exact Prefix).
pose proof (extend_bounded_descriptors _ _ _ _ _ _ _ _ _ Prev Capacity Cap Base Positive End AE IE PE OE TE W) as Next.
destruct (slice_write_body_effect _ _ _ _ _ _ _ AE IE PE OE TE W) as (_ & Off & Index & Globals & Other).
split;[exact Next|];unfold has_word;cbn [set_locals locals globals];repeat split;try congruence.
3: { intros a D1 D2;change (memory u a=memory s a);rewrite Other by assumption;rewrite M;reflexivity. }
all: destruct (FLOOKUP (locals s) (strlit "total"));[rewrite FLOOKUP_UPDATE|rewrite DOMSUB_FLOOKUP_NEQ by discriminate];assumption.
Qed.
End Qzb6.

Module Qzb7.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import option.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzd Qzf Qzb Qz78 Qz97 Qz92 Qz91 Qz94.
Open Scope N_scope.
Import Qz98.
Lemma checks_standalone {F} (s:state 64 F) f args (fall:state 64 F->Prop) ret :
(forall u:state 64 F,code u=code s -> fall (set_locals (locals s) u)) ->
checks s (Call (Some(None,None)) f args) fall ret.
Proof.
intros H r t E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E.
destruct (extra.OPT_MMAP _ _);[|injection E as <- <-;exact Logic.I].
destruct (lookup_code _ _ _) as [[b [ls sh]]|];[|injection E as <- <-;exact Logic.I].
destruct (clock s=?0);[injection E as <- <-;exact Logic.I|];rewrite fix_clock_evaluate in E.
destruct (evaluate(b,_)) as [[res|] z] eqn:B;[destruct res|];try (injection E as <- <-;exact Logic.I).
destruct (negb _);[injection E as <- <-;exact Logic.I|injection E as <- <-;apply H;exact (evaluate_code_invariant _ _ _ _ B)].
Qed.
Definition item_slice (start rem:word 64) (v:panSem.v 64) := exists h n flag,
v=panSem.RStruct [ValWord flag;ValWord(start+h)%w;ValWord n;ValWord(h+n)%w] /\ fits_item rem h n /\ (flag=n2w 0 \/ 0<w2n h).
Lemma item_slice_body {F} (s:state 64 F) start rem :
code s=guest_table -> has_word s (strlit "p") start -> has_word s (strlit "len") rem ->
checks s (function_body guestFn_rlp_item) (fun _=>False) (item_slice start rem).
Proof.
intros C Src Len;unfold function_body;cbn [guestFn_rlp_item body].
Ltac item_descend :=
cbv beta; lazymatch goal with
| |- checks _ (Seq _ _) _ _=>apply checks_seq;item_descend
| |- checks _ (If _ _ _) _ _=>apply checks_if;[intros ? ? ?|intro];item_descend
| |- checks _ (Dec _ _ _ _) _ _=>apply checks_dec;intros ? ?;item_descend
| |- checks _ (DecCall _ _ _ _ _) _ _=>apply checks_bind;intros ? ? ?;item_descend
| |- checks _ (Call _ _ _) _ _=>first [apply checks_fail;cbn [set_var set_locals code] in *;congruence|apply checks_standalone;intros ? ?;item_descend]
| |- checks _ panLang.Skip _ _=>apply checks_skip;item_descend
| |- checks _ (panLang.Return _) _ _=>apply checks_ret;intros result Val
end.
item_descend.
all: assert (Nonzero:rem<>n2w 0) by (exact (cmp_zero_false s (Var Local (strlit "len")) rem Len H)).
all: repeat match goal with
| G:eval _ (Cmp Lower (Op Sub _) (Var Local _))=Some(ValWord(n2w 0)) |- _ =>
let x:=fresh "available" in let y:=fresh "size" in let X:=fresh "Avail" in let Y:=fresh "Size" in let B:=fresh "Bound" in
destruct (cmp_lower_false _ _ _ G) as (x & y & X & Y & B);clear G
end.
all: unfold has_word in Len,Src.
Ltac item_evals Len Src E := cbn [eval extra.OPT_MMAP set_var set_locals locals] in E;repeat rewrite FLOOKUP_UPDATE in E;repeat match type of E with context [decide (?x = ?y)]=>destruct (decide (x=y)) in E;try congruence end;try rewrite Len in E;try rewrite Src in E;cbn [OPTION_BIND] in E.
all: repeat match goal with G:eval _ (Var Local _) = Some(ValWord _) |- _=>item_evals Len Src G end.
all: repeat match goal with G:Some ?v=Some (ValWord ?w) |- _=>is_var v;injection G as -> end.
all: repeat match goal with G:eval _ (Op Sub _) = Some(ValWord _) |- _=>item_evals Len Src G end.
all: item_evals Len Src Val.
all: repeat match goal with
| G:_=Some(ValWord ?available) |- _=>is_var available;
first [change (Some(ValWord(rem-n2w 1)%w)=Some(ValWord available)) in G;injection G as <-
|match goal with D:w2n ?width<=_ |- _=>change (Some(ValWord(rem-n2w 1-width)%w)=Some(ValWord available)) in G;injection G as <- end]
end.
all: cbn [OPTION_BIND ] in Val.
all: injection Val as <-.
all: unfold item_slice.
all: cbn [OPTION_BIND];repeat rewrite (proj1 WORD_ADD_0).
all: match goal with
| |- exists _ _ _, RStruct [_;ValWord ?ptr;_;_]=_ /\ _ =>
is_var ptr;exists (n2w 0),(n2w 1),(n2w 0);split;[rewrite (proj1 WORD_ADD_0);reflexivity|split;[apply single_byte_fits;assumption|left;reflexivity]]
| |- exists _ _ _, RStruct [ValWord ?flag;ValWord (?ptr + (n2w 1+?width))%w;ValWord ?size;_]=_ /\ _ =>
exists (n2w 1+width)%w,size,flag;split;[rewrite (WORD_ADD_ASSOC (n2w 1) width size);reflexivity|split;[apply long_item_fits;assumption|right;apply (length_prefix_positive rem width);assumption]]
| |- exists _ _ _, RStruct [ValWord ?flag;_;ValWord ?size;_]=_ /\ _ =>
exists (n2w 1),size,flag;split;[reflexivity|split;[apply short_item_fits;assumption|right;reflexivity]]
end.
Qed.

Lemma item_lookup : FLOOKUP guest_table (strlit "rlp_item")=
Some ([(strlit "p",One);(strlit "len",One)],(function_body guestFn_rlp_item,Comb [One;One;One;One])).
Proof. vm_compute;reflexivity. Qed.
Local Opaque guest_table.
Theorem guest_item_slice {F} start rem pc ls sh (s u:state 64 F) value :
Qz1e.mapped s ->
lookup_code guest_table (strlit "rlp_item") [ValWord start;ValWord rem]=Some(pc,(ls,sh)) ->
evaluate(pc,set_locals ls s)=(Some(panSem.Return value),u) -> item_slice start rem value.
Proof.
intros M L E;unfold lookup_code in L;rewrite item_lookup in L.
destruct (_ && _)%bool;[injection L as <- <- <-|discriminate].
match type of E with evaluate (_,?t)=_=>set (entry:=t) in * end.
refine (item_slice_body entry start rem (proj1 M) _ _ _ _ E);
unfold entry;
unfold has_word;cbn [set_locals locals];repeat rewrite FLOOKUP_UPDATE;reflexivity.
Qed.

Theorem item_slice_contained start rem v ceiling :
item_slice start rem v -> w2n start+w2n rem<=ceiling -> ceiling<dimword 64 ->
exists flag addr size total,
v=RStruct [ValWord flag;ValWord addr;ValWord size;ValWord total] /\
w2n start<=w2n addr /\ w2n addr+w2n size=w2n start+w2n total /\
0<w2n total /\ w2n total<=w2n rem /\ w2n addr+w2n size<=ceiling.
Proof.
intros (h & n & flag & -> & [Pos Fits] & Tag) End Limit.
exists flag,(start+h)%w,n,(h+n)%w;split;[reflexivity|].
unfold word_add;repeat rewrite w2n_n2w;repeat rewrite N.mod_small by lia;lia.
Qed.
End Qzb7.

Module Qzb8.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import option.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzd Qzf Qzb Qz78 Qz97 Qz92 Qz91 Qz94.
Open Scope N_scope.
Import Qz98.
Import Qzb7 Qz1e.
Local Opaque guest_table.

Lemma checks_bind_value {F} (s:state 64 F) name sh f args p (fall:state 64 F->Prop) ret :
(forall vs q ls rt v z, extra.OPT_MMAP (eval s) args=Some vs ->
lookup_code (code s) f vs=Some(q,(ls,rt)) ->
evaluate(q,set_locals ls (dec_clock s))=(Some(panSem.Return v),z) ->
checks (set_var name v (set_locals (locals s) z)) p
(fun t=>fall (set_locals (res_var (locals t) (name,FLOOKUP (locals s) name)) t)) ret) ->
checks s (DecCall name sh f args p) fall ret.
Proof.
intros P r t E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E.
destruct (extra.OPT_MMAP _ _) as [vs|] eqn:A;[|injection E as <- <-;exact Logic.I].
destruct (lookup_code _ _ _) as [[q [ls rt]]|] eqn:L;[|injection E as <- <-;exact Logic.I].
destruct (clock s=?0);[injection E as <- <-;exact Logic.I|]. rewrite fix_clock_evaluate in E.
destruct (evaluate(q,_)) as [[res|] z] eqn:B;[destruct res|];try solve [injection E as <- <-;exact Logic.I].
destruct (_ && _)%bool;[|injection E as <- <-;exact Logic.I].
destruct (evaluate(p,_)) as [o u] eqn:U;injection E as <- <-.
specialize (P _ _ _ _ _ _ eq_refl L B _ _ U);destruct o;exact P.
Qed.

Definition full_slice (start rem:word 64) (v:panSem.v 64) :=
exists h n flag, v=RStruct [ValWord flag;ValWord(start+h)%w;ValWord n;ValWord rem] /\
fits_item rem h n /\ (h+n)%w=rem /\ (flag=n2w 0 \/ 0<w2n h).

Lemma full_slice_body {F} (s:state 64 F) start rem :
mapped s -> has_word s (strlit "p") start -> has_word s (strlit "len") rem ->
checks s (function_body guestFn_rlp_decode_fully) (fun _=>False) (full_slice start rem).
Proof.
intros M P L. unfold function_body;cbn [guestFn_rlp_decode_fully body].
apply checks_bind_value;intros vs pc ls rt v z A K B.
cbn [extra.OPT_MMAP] in A;change (eval s (Var Local (strlit "p"))=Some(ValWord start)) in P;
change (eval s (Var Local (strlit "len"))=Some(ValWord rem)) in L.
rewrite P,L in A;injection A as <-.
rewrite (proj1 M) in K.
destruct (guest_item_slice start rem pc ls rt (dec_clock s) z v M K B) as (h & n & flag & -> & Fits & Tag).
apply checks_seq,checks_if.
- intros;apply checks_fail;exact (eq_trans (evaluate_code_invariant _ _ _ _ B) (proj1 M)).
- intro G;apply checks_skip,checks_ret;intros result R.
cbn [eval set_var set_locals locals] in R,G;repeat rewrite FLOOKUP_UPDATE in R,G.
cbn [OPTION_BIND] in R,G;injection R as <-.
unfold has_word in *;cbn [eval] in L;repeat match type of G with context [decide (?x = ?y)]=>destruct (decide (x=y)) in G;try congruence end;try rewrite L in G.
cbn [OPTION_BIND word_cmp] in G.
rewrite FLOOKUP_UPDATE in G;destruct (decide (strlit "it"=strlit "len"));[discriminate|].
rewrite L in G;change (Some (ValWord (if negb (bool_decide ((h+n)%w=rem)) then n2w 1 else n2w 0))=Some(ValWord(n2w 0:word 64))) in G.
destruct (bool_decide ((h+n)%w=rem)) eqn:D;[|discriminate].
apply bool_decide_spec in D;exists h,n,flag;rewrite D;auto.
Qed.
Lemma full_lookup : FLOOKUP guest_table (strlit "rlp_decode_fully")=
Some ([(strlit "p",One);(strlit "len",One)],(function_body guestFn_rlp_decode_fully,Comb [One;One;One;One])).
Proof. vm_compute;reflexivity. Qed.
Local Opaque guest_table.
Theorem guest_full_slice {F} start rem pc ls sh (s u:state 64 F) value :
Qz1e.mapped s ->
lookup_code guest_table (strlit "rlp_decode_fully") [ValWord start;ValWord rem]=Some(pc,(ls,sh)) ->
evaluate(pc,set_locals ls s)=(Some(panSem.Return value),u) -> full_slice start rem value.
Proof.
intros M L E;unfold lookup_code in L;rewrite full_lookup in L.
destruct (_ && _)%bool;[injection L as <- <- <-|discriminate].
match type of E with evaluate (_,?t)=_=>set (entry:=t) in * end.
refine (full_slice_body entry start rem M _ _ _ _ E);
unfold entry;
unfold has_word;cbn [set_locals locals];repeat rewrite FLOOKUP_UPDATE;reflexivity.
Qed.

Theorem full_slice_endpoint start rem v :
full_slice start rem v -> w2n start+w2n rem<dimword 64 ->
exists flag addr size,
v=RStruct [ValWord flag;ValWord addr;ValWord size;ValWord rem] /\
w2n start<=w2n addr /\ w2n addr+w2n size=w2n start+w2n rem.
Proof.
intros (h & n & flag & -> & [Pos Fits] & Eq & Tag) End.
assert (Exact:w2n h+w2n n=w2n rem).
{ rewrite <-Eq;unfold word_add;rewrite w2n_n2w,N.mod_small by lia;reflexivity. }
exists flag,(start+h)%w,n;split;[reflexivity|].
unfold word_add;rewrite w2n_n2w,N.mod_small by lia;lia.
Qed.
End Qzb8.

Module Qzb9.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import option.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzd Qzf Qzb Qz78 Qz97 Qz92 Qz91 Qz94.
Open Scope N_scope.
Import Qz98.
Import Qzb6 Qzb8 Qzb7.


Definition short_total (b:word 64) : option (word 64) :=
if word_cmp Lower b (n2w 128) then Some(n2w 1)
else if word_cmp NotLower (n2w 183) b then Some(n2w 1+(b-n2w 128))%w
else if word_cmp NotLower (n2w 191) b then None
else if word_cmp NotLower (n2w 247) b then Some(n2w 1+(b-n2w 192))%w
else None.

Ltac walk_short :=
cbv beta;lazymatch goal with
| |- checks _ (Seq _ _) _ _=>apply checks_seq;walk_short
| |- checks _ (If _ _ _) _ _=>apply checks_if;[intros ? ? ?|intro];walk_short
| |- checks _ (Dec _ _ _ _) _ _=>apply checks_dec;intros ? ?;walk_short
| |- checks _ (DecCall _ _ _ _ _) _ _=>apply checks_bind;intros ? ? ?;walk_short
| |- checks _ (Call _ _ _) _ _=>apply checks_fail;cbn [set_var set_locals code] in *;congruence
| |- checks _ panLang.Skip _ _=>apply checks_skip;walk_short
| |- checks _ (panLang.Return _) _ _=>apply checks_ret;intros result Val
end.
Ltac short_guards B :=
repeat match goal with
| G:eval _ (LoadByte (Var Local (strlit "p")))=Some ?v |- _=>is_var v;rewrite B in G;injection G as <-
end;
repeat match goal with
| G:eval _ (Cmp _ (Var Local (strlit "b")) (Const _))=_ |- _=>cbn [eval set_var set_locals locals] in G;rewrite FLOOKUP_UPDATE in G;cbn [OPTION_BIND ValWord] in G;destruct (decide (strlit "b"=strlit "b")) in G;[|contradiction];cbn [ValWord] in G
| G:eval _ (Cmp _ (Const _) (Var Local (strlit "b"))) =_ |- _=>cbn [eval set_var set_locals locals] in G;rewrite FLOOKUP_UPDATE in G;cbn [OPTION_BIND ValWord] in G;destruct (decide (strlit "b"=strlit "b")) in G;[|contradiction];cbn [ValWord] in G
end.
Ltac classify_short S :=
unfold short_total in S;
repeat match type of S with context [if ?c then _ else _]=>destruct c eqn:? in *;cbn [OPTION_BIND] in *;try discriminate S end;
try congruence.
Lemma unchecked_short_body {F} (s:state 64 F) b len :
eval s (LoadByte (Var Local (strlit "p")))=Some(ValWord b) -> short_total b=Some len ->
checks s (function_body guestFn_rlp_item_total_unchecked) (fun _=>False) (fun v=>v=ValWord len).
Proof.
intros B S;unfold function_body;cbn [guestFn_rlp_item_total_unchecked body];walk_short.
all: short_guards B.
all: classify_short S.
all: injection S as <-;cbn [eval extra.OPT_MMAP set_var set_locals locals] in Val;try rewrite FLOOKUP_UPDATE in Val;try (destruct (decide (strlit "b"=strlit "b")) in Val;[|contradiction]);cbn [OPTION_BIND ValWord] in Val;try congruence.
all: repeat match goal with G:Some(ValWord ?x)=Some(ValWord ?y) |- _=>first [discriminate G|is_var y;injection G as <-;try contradiction|clear G] end.
all: try (injection Val as <-;do 2 f_equal;stack_removeProof.wring).
all: match goal with |- ?res=ValWord(n2w 1+(?byte-n2w ?k))%w =>
change (Some(ValWord((n2w 1+(byte+n2w 0))-n2w k)%w)=Some res) in Val;
injection Val as <-;f_equal;stack_removeProof.wring end.
Qed.

Definition header_total_is len (v:panSem.v 64) := exists h n tag,
v=header_value h n tag /\ (h+n)%w=len.
Lemma checked_short_body {F} (s:state 64 F) b len :
code s=guest_table -> eval s (LoadByte (Var Local (strlit "p")))=Some(ValWord b) ->
short_total b=Some len ->
checks s (function_body guestFn_rlp_item_header) (fun _=>False) (header_total_is len).
Proof.
intros C B S;unfold function_body;cbn [guestFn_rlp_item_header body];walk_short.
all: short_guards B;classify_short S.
all: repeat match goal with G:Some(ValWord ?x)=Some(ValWord ?y) |- _=>first [discriminate G|is_var y;injection G as <-;try contradiction|clear G] end.
all: injection S as <-.
all: repeat match goal with G:eval _ (Op Sub [Var Local (strlit "b");Const(n2w ?k)])=Some ?v |- _=>
cbn [eval extra.OPT_MMAP set_var set_locals locals] in G;rewrite FLOOKUP_UPDATE in G;
destruct (decide (strlit "b"=strlit "b")) in G;[|contradiction];
change (Some(ValWord(b-n2w k)%w)=Some v) in G;injection G as <- end.
all: cbn [eval extra.OPT_MMAP set_var set_locals locals] in Val;repeat rewrite FLOOKUP_UPDATE in Val;
repeat match type of Val with context [decide (?x = ?y)]=>destruct (decide (x=y)) in Val;try congruence end;
injection Val as <-;do 3 eexists;split;reflexivity.
Qed.

Definition prefix_byte {F} (s:state 64 F) addr (b:word 64) :=
exists byte,mem_load_byte (memory s) (memaddrs s) (be s) addr=Some byte /\ b=w2w byte.
Lemma prefix_load {F} (s:state 64 F) addr b : has_word s (strlit "p") addr ->
prefix_byte s addr b -> eval s (LoadByte (Var Local (strlit "p")))=Some(ValWord b).
Proof. intros P (x & H & ->);cbn [eval];rewrite P;cbn [ValWord];rewrite H;reflexivity. Qed.
Local Opaque guest_table.
Theorem reads_short_total {F} (s:state 64 F) addr b len :
prefix_byte s addr b -> short_total b=Some len -> reads_total s addr len.
Proof.
intros Byte Short pc ls rt v z L E;unfold lookup_code in L;rewrite unchecked_lookup in L.
destruct (_ && _)%bool;[injection L as <- <- <-|discriminate].
match type of E with evaluate (_,?st)=_=>set (entry:=st) in * end.
refine (unchecked_short_body entry b len (prefix_load entry addr b _ Byte) Short _ _ E).
change (FLOOKUP (FEMPTY |+ (strlit "p",ValWord addr)) (strlit "p")=Some(ValWord addr));rewrite FLOOKUP_UPDATE;reflexivity.
Qed.

Theorem header_short_total {F} (s z:state 64 F) addr rem b len pc ls rt v :
code s=guest_table -> prefix_byte s addr b -> short_total b=Some len ->
lookup_code guest_table (strlit "rlp_item_header") [ValWord addr;ValWord rem]=Some(pc,(ls,rt)) ->
evaluate(pc,set_locals ls s)=(Some(panSem.Return v),z) -> header_total_is len v.
Proof.
intros C Byte Short L E;unfold lookup_code in L;rewrite header_lookup in L.
destruct (_ && _)%bool;[injection L as <- <- <-|discriminate].
match type of E with evaluate (_,?st)=_=>set (entry:=st) in * end.
refine (checked_short_body entry b len C (prefix_load entry addr b _ Byte) Short _ _ E).
change (FLOOKUP (FEMPTY |+ (strlit "p",ValWord addr) |+ (strlit "len",ValWord rem)) (strlit "p")=Some(ValWord addr));repeat rewrite FLOOKUP_UPDATE;reflexivity.
Qed.

Local Abbreviation h := (strlit "h").
Theorem checked_item_short_total {F} (s u:state 64 F) addr rem b len pc ls sh value :
code s=guest_table -> prefix_byte s addr b -> short_total b=Some len ->
lookup_code guest_table (strlit "rlp_item_total") [ValWord addr;ValWord rem]=Some(pc,(ls,sh)) ->
evaluate(pc,set_locals ls s)=(Some(panSem.Return value),u) -> value=ValWord len.
Proof.
intros C Byte Short L E. unfold lookup_code in L;rewrite total_lookup in L.
destruct (_ && _)%bool;[injection L as <- <- <-|discriminate].
set (entry:=set_locals _ s) in E.
assert (args:extra.OPT_MMAP (eval entry) [Var Local (strlit "p");Var Local (strlit "len")]=Some[ValWord addr;ValWord rem]).
{ cbn [eval extra.OPT_MMAP]. unfold entry;cbn [set_locals locals].
change (extra.OPT_MMAP (eval (set_locals (FEMPTY |+ (strlit "p",ValWord addr) |+ (strlit "len",ValWord rem)) s)) [Var Local (strlit "p");Var Local (strlit "len")]=Some[ValWord addr;ValWord rem]).
cbn [eval extra.OPT_MMAP set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity. }
change (evaluate (DecCall h (Comb[One;One;One]) (strlit "rlp_item_header")
[Var Local (strlit "p");Var Local (strlit "len")] total_tail,entry)=(Some(panSem.Return value),u)) in E.
rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite args in E.
change (code entry) with (code s) in E;rewrite C in E.
destruct (lookup_code _ _ _) as [[q [lc rt]]|] eqn:L;[|discriminate].
destruct (clock entry=?0);[discriminate|]. rewrite fix_clock_evaluate in E.
destruct (evaluate(q,set_locals lc (dec_clock entry))) as [[res|] z] eqn:run;[destruct res|discriminate];[discriminate|discriminate|discriminate|discriminate| |discriminate|discriminate].
match type of run with context [panSem.Return ?v] =>
destruct (header_short_total (dec_clock entry) z addr rem b len q lc rt v C Byte Short L run) as (hsize & payload & flag & -> & price) end.
destruct (_ && _)%bool;[|discriminate].
match type of E with context [evaluate(total_tail,?t)]=>set (st:=t) in *;destruct (evaluate(total_tail,st)) as [r tail_end] eqn:tail end.
injection E as -> _. assert (H:FLOOKUP (locals st) h=Some(header_value hsize payload flag)).
{ unfold st;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity. }
rewrite <-price;exact (total_tail_returns _ _ _ _ _ _ H tail).
Qed.

Theorem checked_short_replay {F} (s finished replay:state 64 F) addr rem b len pc ls rt value :
Qz1e.mapped s -> prefix_byte s addr b -> prefix_byte replay addr b ->
short_total b=Some len ->
lookup_code guest_table (strlit "rlp_item_total") [ValWord addr;ValWord rem]=Some(pc,(ls,rt)) ->
evaluate(pc,set_locals ls s)=(Some(panSem.Return value),finished) ->
value=ValWord len /\ reads_total replay addr len /\ 0<w2n len /\ w2n len<=w2n rem.
Proof.
intros M Byte Again Short L E.
pose proof (checked_item_short_total s finished addr rem b len pc ls rt value (proj1 M) Byte Short L E) as V.
destruct (total_from_header header_returns_fitting_item (ValWord addr) rem pc ls rt s finished value M L E) as (n & N & Bounds).
rewrite V in N;injection N as <-;split;[exact V|split;[apply (reads_short_total replay addr b len Again Short)|exact Bounds]].
Qed.
End Qzb9.

Module Qzba.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import option.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzd Qzf Qzb Qz78 Qz97 Qz92 Qz91 Qz94.
Open Scope N_scope.
Import Qz98.
Import Qzb6 Qzb8 Qzb7.



Import Qzb9 Qzb1 Qzc Qz8e Qza2.
Definition length_loop := match function_body guestFn_rlp_read_length with
| Seq _ (Dec _ _ _ (Dec _ _ _ (Seq (While g body) _)))=>(g,body)
| _=>(Const(n2w 0),panLang.Skip) end.
Definition append_byte (acc byte:word 64) := word_or (word_lsl acc 8) byte.
Definition acc_key := strlit "v".
Definition idx_key := strlit "i".
Definition next_acc (sindex:word 64) := (sindex+n2w 1)%w.
Fixpoint length_bytes {F} (s:state 64 F) p i bs :=
match bs with nil=>True|b::rest=>prefix_byte s (p+i)%w b /\ length_bytes s p (next_acc i) rest end.
Lemma length_bytes_data {F} (s t:state 64 F) p i bs :
memory t=memory s -> memaddrs t=memaddrs s -> be t=be s ->
length_bytes s p i bs -> length_bytes t p i bs.
Proof.
intros M D B;revert i;induction bs as [|b bs IH];intros i;cbn [length_bytes];auto.
intros [(byte & Byte & ->) Rest];split;[exists byte;rewrite M,D,B;auto|apply IH,Rest].
Qed.
Definition byte_update (i acc byte:word 64) {F} (s:state 64 F) :=
set_var idx_key (ValWord(next_acc i)) (set_var acc_key (ValWord(append_byte acc byte)) s).
Lemma length_step {F} (s t:state 64 F) p i acc byte r :
has_word s (strlit "p") p -> has_word s idx_key i -> has_word s acc_key acc ->
prefix_byte s (p+i)%w byte ->
evaluate(snd length_loop,s)=(r,t) ->
(r=None /\ t=byte_update i acc byte s) \/ r=Some Error.
Proof.
intros P I V (raw & Byte & ->) E.
change (evaluate(Seq (Assign Local acc_key (Op Or [panLang.Shift ast.Lsl (Var Local acc_key) (Const(n2w 8));
LoadByte(Op Add [Var Local (strlit "p");Var Local idx_key])])) (Assign Local idx_key (Qzb.increment idx_key (n2w 1))),s)=(r,t)) in E.
rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite fix_clock_evaluate in E.
assert (A:eval s (LoadByte(Op Add [Var Local (strlit "p");Var Local idx_key]))=Some(ValWord(w2w raw))).
{ change (match eval s (Op Add [Var Local (strlit "p");Var Local idx_key]) with Some(panSem.Val (Word w))=>match mem_load_byte (memory s) (memaddrs s) (be s) w with Some x=>Some(ValWord(w2w x:word 64))|_=>None end|_=>None end=Some(ValWord(w2w raw)));rewrite (plus_vars _ _ _ _ _ P I);cbn [ValWord];rewrite Byte;reflexivity. }
assert (W:eval s (Op Or [panLang.Shift ast.Lsl (Var Local acc_key) (Const(n2w 8));
LoadByte(Op Add [Var Local (strlit "p");Var Local idx_key])])=Some(ValWord(append_byte acc (w2w raw)))).
{ assert (Shift:eval s (panLang.Shift ast.Lsl (Var Local acc_key) (Const(n2w 8)))=Some(ValWord(word_lsl acc 8))).
{ cbn [eval];rewrite V;reflexivity. }
remember (panLang.Shift ast.Lsl (Var Local acc_key) (Const(n2w 8))) as sh.
remember (LoadByte(Op Add [Var Local (strlit "p");Var Local idx_key])) as ld.
cbn [eval extra.OPT_MMAP];rewrite Shift,A.
change (Some(ValWord(word_or (word_lsl acc 8) (word_or (w2w raw) (n2w 0))))=Some(ValWord(append_byte acc (w2w raw)))).
rewrite (proj1 (proj2 (proj2 (proj2 (WORD_OR_CLAUSES _)))));reflexivity. }
rewrite (evaluate_eqn (Assign _ _ _)) in E;cbn [evaluate_body] in E;rewrite W in E.
destruct (is_valid_value _ _ _ _);[|injection E as <- <-;right;reflexivity].
set (u:=set_var acc_key (ValWord(append_byte acc (w2w raw))) s).
assert (Iu:has_word u idx_key i) by (unfold u,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact I).
rewrite evaluate_eqn in E;cbn [evaluate_body] in E.
change (eval _ (Qzb.increment idx_key (n2w 1))) with (eval u (Qzb.increment idx_key (n2w 1))) in E.
rewrite (Qzb.increment_eval _ _ _ _ Iu) in E.
destruct (is_valid_value _ _ _ _);injection E as <- <-;[left;auto|right;reflexivity].
Qed.

Lemma length_fold_loop {F} bs (s:state 64 F) p i acc limit :
has_word s (strlit "p") p -> has_word s idx_key i -> has_word s acc_key acc -> has_word s (strlit "n") limit ->
w2n i+N.of_nat(List.length bs)=w2n limit ->
length_bytes s p i bs ->
checks s (While (fst length_loop) (snd length_loop))
(fun t=>has_word t acc_key (fold_left append_byte bs acc)) (fun _=>False).
Proof.
revert s i acc;induction bs as [|b rest IH];intros s i acc P I V L Bound Bytes r t E;
change (fst length_loop) with (Cmp Lower (Var Local idx_key) (Var Local (strlit "n")):exp 64) in E;
rewrite evaluate_eqn in E;cbn [evaluate_body] in E;
assert (G: eval s (Cmp Lower (Var Local idx_key) (Var Local (strlit "n")))=Some(ValWord(if w2n i <? w2n limit then n2w 1 else n2w 0))) by
(cbn [eval];rewrite I,L;cbn [ValWord word_cmp];rewrite word_lo_w2n;reflexivity);
rewrite G in E.
- assert (D:(w2n i <? w2n limit)=false) by (apply N.ltb_ge;cbn in Bound;lia).
rewrite D in E;change ((None,s)=(r,t)) in E;injection E as <- <-;exact V.
- change (w2n i+N.of_nat(Datatypes.S(List.length rest))=w2n limit) in Bound.
rewrite Nat2N.inj_succ in Bound.
assert (D:(w2n i <? w2n limit)=true) by (apply N.ltb_lt;lia).
rewrite D in E;cbn [ValWord] in E.
destruct (clock s=?0);[injection E as <- <-;exact Logic.I|];rewrite fix_clock_evaluate in E.
destruct (evaluate(snd length_loop,dec_clock s)) as [out u] eqn:Step.
destruct Bytes as [Byte Rest].
destruct (length_step (dec_clock s) u p i acc b out P I V Byte Step) as [[-> ->]| ->];[|injection E as <- <-;exact Logic.I].
eapply (IH _ (next_acc i) (append_byte acc b));[| | | | | |exact E].
+ unfold has_word;cbn [byte_update set_var set_locals locals dec_clock set_clock];rewrite !FLOOKUP_UPDATE;exact P.
+ unfold has_word;cbn [byte_update set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
+ unfold has_word;cbn [byte_update set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity.
+ unfold has_word;cbn [byte_update set_var set_locals locals dec_clock set_clock];rewrite !FLOOKUP_UPDATE;exact L.
+ unfold next_acc,word_add;rewrite w2n_n2w;change (w2n (n2w 1:word 64)) with 1.
rewrite N.mod_small by (pose proof (w2n_lt limit);lia);lia.
+ eapply (length_bytes_data s);[reflexivity|reflexivity|reflexivity|exact Rest].
Qed.

Lemma read_length_fold_body {F} (s:state 64 F) p width bs :
code s=guest_table -> has_word s (strlit "p") p -> has_word s (strlit "n") width ->
N.of_nat(List.length bs)=w2n width -> length_bytes s p (n2w 0) bs ->
checks s (function_body guestFn_rlp_read_length) (fun _=>False)
(fun v=>v=ValWord(fold_left append_byte bs (n2w 0))).
Proof.
intros C P Narg Width Bytes;unfold function_body;cbn [guestFn_rlp_read_length body].
apply checks_seq,checks_if;[intros;apply checks_fail,C|intro;apply checks_skip].
apply checks_dec;intros acc [= <-];apply checks_dec;intros i [= <-];apply checks_seq.
set (entry:=set_var _ _ (set_var _ _ s)).
pose proof (length_fold_loop bs entry p (n2w 0) (n2w 0) width) as Loop.
assert (W:has_word entry (strlit "p") p /\ has_word entry idx_key (n2w 0) /\
has_word entry acc_key (n2w 0) /\ has_word entry (strlit "n") width).
{ unfold entry,has_word,idx_key,acc_key;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto. }
destruct W as (Pe & Ie & Ve & Ne).
specialize (Loop Pe Ie Ve Ne Width (length_bytes_data s entry _ _ _ eq_refl eq_refl eq_refl Bytes)).
intros r t E;specialize (Loop _ _ E);destruct r as [res|];[destruct res;try exact Logic.I;contradiction|].
apply checks_ret;intros v R;change (FLOOKUP (locals t) acc_key=Some v) in R;rewrite Loop in R;injection R as <-;reflexivity.
Qed.

Local Opaque guest_table.
Theorem read_length_fold {F} (s t:state 64 F) p width bs pc ls sh v :
code s=guest_table -> N.of_nat(List.length bs)=w2n width -> length_bytes s p (n2w 0) bs ->
lookup_code guest_table (strlit "rlp_read_length") [ValWord p;ValWord width]=Some(pc,(ls,sh)) ->
evaluate(pc,set_locals ls s)=(Some(panSem.Return v),t) -> v=ValWord(fold_left append_byte bs (n2w 0)).
Proof.
intros C Width Bytes L E;unfold lookup_code in L;rewrite read_length_lookup in L.
destruct (_ && _)%bool;[injection L as <- <- <-|discriminate].
match type of E with evaluate (_,?st)=_=>set (entry:=st) in * end.
refine (read_length_fold_body entry p width bs C _ _ Width (length_bytes_data s entry _ _ _ eq_refl eq_refl eq_refl Bytes) _ _ E).
- change (FLOOKUP (FEMPTY |+ (strlit "p",ValWord p) |+ (strlit "n",ValWord width)) (strlit "p")=Some(ValWord p));rewrite !FLOOKUP_UPDATE;reflexivity.
- change (FLOOKUP (FEMPTY |+ (strlit "p",ValWord p) |+ (strlit "n",ValWord width)) (strlit "n")=Some(ValWord width));rewrite FLOOKUP_UPDATE;reflexivity.
Qed.
End Qzba.

Module Qzbb.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import option.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzd Qzf Qzb Qz78 Qz97 Qz92 Qz91 Qz94.
Open Scope N_scope.
Import Qz98.
Import Qzb6 Qzb8 Qzb7.


Import Qzb9 Qzba.
Definition long_width (b:word 64) :=
if word_cmp Lower b (n2w 128) then None
else if word_cmp NotLower (n2w 183) b then None
else if word_cmp NotLower (n2w 191) b then Some(b-n2w 183)%w
else if word_cmp NotLower (n2w 247) b then None
else Some(b-n2w 247)%w.
Definition long_total width bs := ((n2w 1+width)+fold_left append_byte bs (n2w 0))%w.
Ltac walk_long :=
cbv beta;lazymatch goal with
| |- checks _ (Seq _ _) _ _=>apply checks_seq;walk_long
| |- checks _ (If _ _ _) _ _=>apply checks_if;[intros ? ? ?|intro];walk_long
| |- checks _ (Dec _ _ _ _) _ _=>apply checks_dec;intros ? ?;walk_long
| |- checks _ (DecCall _ _ _ _ _) _ _=>apply checks_bind_value;intros vs pc ls rt vread z Args Look Run;pose proof (evaluate_code_invariant _ _ _ _ Run) as Code;walk_long
| |- checks _ (Call _ _ _) _ _=>apply checks_fail;cbn [set_var set_locals dec_clock set_clock code] in *;congruence
| |- checks _ panLang.Skip _ _=>apply checks_skip;walk_long
| |- checks _ (panLang.Return _) _ _=>apply checks_ret;intros result Val
end.
Ltac long_branch B Width :=
short_guards B;unfold long_width in Width;
repeat match type of Width with context [if ?c then _ else _]=>destruct c eqn:? in *;cbn [OPTION_BIND] in *;try discriminate Width end;
repeat match goal with G:Some(ValWord ?x)=Some(ValWord ?y) |- _=>first [discriminate G|is_var y;injection G as <-;try contradiction|clear G] end;
injection Width as <-.
Ltac simplify_width byte :=
repeat match goal with G:eval _ (Op Sub [Var Local (strlit "b");Const(n2w ?k)])=Some ?v |- _=>
cbn [eval extra.OPT_MMAP set_var set_locals locals] in G;rewrite FLOOKUP_UPDATE in G;
destruct (decide (strlit "b"=strlit "b")) in G;[|contradiction];
change (Some(ValWord(byte-n2w k)%w)=Some v) in G;injection G as <- end.
Ltac simplify_locals H :=
cbn [eval extra.OPT_MMAP set_var set_locals locals] in H;repeat rewrite FLOOKUP_UPDATE in H;
repeat match type of H with context [decide (?x = ?y)]=>destruct (decide (x=y)) in H;try congruence end.

Ltac read_long_call B Width b Args P Size p vs Run z bs pc ls rt vread C s Bytes Look :=
long_branch B Width;simplify_width b;simplify_locals Args;rewrite P in Args;
match type of Size with _=w2n ?w=>
change (Some[ValWord(p+(n2w 1+n2w 0))%w;ValWord w]=Some vs) in Args;
rewrite (proj1 WORD_ADD_0) in Args;injection Args as <-;
match type of Run with evaluate(_,set_locals _ ?entry)=_ =>
pose proof (read_length_fold entry z (p+n2w 1)%w w bs pc ls rt vread C Size
(length_bytes_data s entry _ _ _ eq_refl eq_refl eq_refl Bytes) ltac:(rewrite <-C;exact Look) Run) as V end end.

Lemma unchecked_long_body {F} (s:state 64 F) p b width bs :
code s=guest_table -> has_word s (strlit "p") p -> prefix_byte s p b -> long_width b=Some width ->
N.of_nat(List.length bs)=w2n width -> length_bytes s (p+n2w 1)%w (n2w 0) bs ->
checks s (function_body guestFn_rlp_item_total_unchecked) (fun _=>False) (fun v=>v=ValWord(long_total width bs)).
Proof.
intros C P Prefix Width Size Bytes;pose proof (prefix_load _ _ _ P Prefix) as B.
unfold function_body;cbn [guestFn_rlp_item_total_unchecked body];walk_long.
all: read_long_call B Width b Args P Size p vs Run z bs pc ls rt vread C s Bytes Look.
all: subst vread;simplify_locals Val;injection Val as <-;unfold long_total;f_equal;stack_removeProof.wring.
Qed.
Lemma checked_long_body {F} (s:state 64 F) p b width bs :
code s=guest_table -> has_word s (strlit "p") p -> prefix_byte s p b -> long_width b=Some width ->
N.of_nat(List.length bs)=w2n width -> length_bytes s (p+n2w 1)%w (n2w 0) bs ->
checks s (function_body guestFn_rlp_item_header) (fun _=>False) (header_total_is (long_total width bs)).
Proof.
intros C P Prefix Width Size Bytes;pose proof (prefix_load _ _ _ P Prefix) as B.
unfold function_body;cbn [guestFn_rlp_item_header body];walk_long.
all: read_long_call B Width b Args P Size p vs Run z bs pc ls rt vread C s Bytes Look.
all: subst vread;simplify_locals Val;injection Val as <-;do 3 eexists;split;[reflexivity|unfold long_total;stack_removeProof.wring].
Qed.

Local Opaque guest_table.
Theorem reads_long_total {F} (s:state 64 F) addr b width bs :
code s=guest_table -> prefix_byte s addr b -> long_width b=Some width ->
N.of_nat(List.length bs)=w2n width -> length_bytes s (addr+n2w 1)%w (n2w 0) bs ->
reads_total s addr (long_total width bs).
Proof.
intros C Byte Width Size Bytes pc ls rt v z L E;unfold lookup_code in L;rewrite unchecked_lookup in L.
destruct (_ && _)%bool;[injection L as <- <- <-|discriminate].
match type of E with evaluate (_,?st)=_=>set (entry:=st) in * end.
refine (unchecked_long_body entry addr b width bs C _ Byte Width Size (length_bytes_data s entry _ _ _ eq_refl eq_refl eq_refl Bytes) _ _ E).
change (FLOOKUP (FEMPTY |+ (strlit "p",ValWord addr)) (strlit "p")=Some(ValWord addr));rewrite FLOOKUP_UPDATE;reflexivity.
Qed.

Theorem header_long_total {F} (s z:state 64 F) addr rem b width bs pc ls rt v :
code s=guest_table -> prefix_byte s addr b -> long_width b=Some width ->
N.of_nat(List.length bs)=w2n width -> length_bytes s (addr+n2w 1)%w (n2w 0) bs ->
lookup_code guest_table (strlit "rlp_item_header") [ValWord addr;ValWord rem]=Some(pc,(ls,rt)) ->
evaluate(pc,set_locals ls s)=(Some(panSem.Return v),z) -> header_total_is (long_total width bs) v.
Proof.
intros C Byte Width Size Bytes L E;unfold lookup_code in L;rewrite header_lookup in L.
destruct (_ && _)%bool;[injection L as <- <- <-|discriminate].
match type of E with evaluate (_,?st)=_=>set (entry:=st) in * end.
refine (checked_long_body entry addr b width bs C _ Byte Width Size (length_bytes_data s entry _ _ _ eq_refl eq_refl eq_refl Bytes) _ _ E).
change (FLOOKUP (FEMPTY |+ (strlit "p",ValWord addr) |+ (strlit "len",ValWord rem)) (strlit "p")=Some(ValWord addr));repeat rewrite FLOOKUP_UPDATE;reflexivity.
Qed.
Local Abbreviation h := (strlit "h").
Theorem checked_item_long_total {F} (s u:state 64 F) addr rem b width bs pc ls sh value :
code s=guest_table -> prefix_byte s addr b -> long_width b=Some width -> N.of_nat(List.length bs)=w2n width -> length_bytes s (addr+n2w 1)%w (n2w 0) bs ->
lookup_code guest_table (strlit "rlp_item_total") [ValWord addr;ValWord rem]=Some(pc,(ls,sh)) ->
evaluate(pc,set_locals ls s)=(Some(panSem.Return value),u) -> value=ValWord(long_total width bs).
Proof.
intros C Byte Width Size Bytes L E. unfold lookup_code in L;rewrite total_lookup in L.
destruct (_ && _)%bool;[injection L as <- <- <-|discriminate].
set (entry:=set_locals _ s) in E.
assert (args:extra.OPT_MMAP (eval entry) [Var Local (strlit "p");Var Local (strlit "len")]=Some[ValWord addr;ValWord rem]).
{ cbn [eval extra.OPT_MMAP]. unfold entry;cbn [set_locals locals].
change (extra.OPT_MMAP (eval (set_locals (FEMPTY |+ (strlit "p",ValWord addr) |+ (strlit "len",ValWord rem)) s)) [Var Local (strlit "p");Var Local (strlit "len")]=Some[ValWord addr;ValWord rem]).
cbn [eval extra.OPT_MMAP set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity. }
change (evaluate (DecCall h (Comb[One;One;One]) (strlit "rlp_item_header")
[Var Local (strlit "p");Var Local (strlit "len")] total_tail,entry)=(Some(panSem.Return value),u)) in E.
rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite args in E.
change (code entry) with (code s) in E;rewrite C in E.
destruct (lookup_code _ _ _) as [[q [lc rt]]|] eqn:L;[|discriminate].
destruct (clock entry=?0);[discriminate|]. rewrite fix_clock_evaluate in E.
destruct (evaluate(q,set_locals lc (dec_clock entry))) as [[res|] z] eqn:run;[destruct res|discriminate];[discriminate|discriminate|discriminate|discriminate| |discriminate|discriminate].
match type of run with context [panSem.Return ?v] =>
destruct (header_long_total (dec_clock entry) z addr rem b width bs q lc rt v C Byte Width Size (length_bytes_data s (dec_clock entry) _ _ _ eq_refl eq_refl eq_refl Bytes) L run) as (hsize & payload & flag & -> & price) end.
destruct (_ && _)%bool;[|discriminate].
match type of E with context [evaluate(total_tail,?t)]=>set (st:=t) in *;destruct (evaluate(total_tail,st)) as [r tail_end] eqn:tail end.
injection E as -> _. assert (H:FLOOKUP (locals st) h=Some(header_value hsize payload flag)).
{ unfold st;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity. }
rewrite <-price;exact (total_tail_returns _ _ _ _ _ _ H tail).
Qed.


Inductive item_encoding := ShortItem (byte:word 64) | LongItem (byte width:word 64) (length_octets:list (word 64)).
Definition observes_encoding {F} (s:state 64 F) addr e len :=
match e with
| ShortItem b=>prefix_byte s addr b /\ short_total b=Some len
| LongItem b w bs=>prefix_byte s addr b /\ long_width b=Some w /\
N.of_nat(List.length bs)=w2n w /\ length_bytes s (addr+n2w 1)%w (n2w 0) bs /\ len=long_total w bs
end.
Theorem encoded_length_replay {F} (s finished replay:state 64 F) addr rem e len pc ls rt value :
Qz1e.mapped s -> code replay=guest_table ->
observes_encoding s addr e len -> observes_encoding replay addr e len ->
lookup_code guest_table (strlit "rlp_item_total") [ValWord addr;ValWord rem]=Some(pc,(ls,rt)) ->
evaluate(pc,set_locals ls s)=(Some(panSem.Return value),finished) ->
value=ValWord len /\ reads_total replay addr len /\ 0<w2n len /\ w2n len<=w2n rem.
Proof.
intros M C;destruct e as [b|b w bs].
- intros [Byte Short] [Again _];apply (checked_short_replay s finished replay addr rem b len pc ls rt value M Byte Again Short).
- intros (Byte & Width & Size & Bytes & ->) (Again & _ & _ & More & _) L E.
pose proof (checked_item_long_total s finished addr rem b w bs pc ls rt value (proj1 M) Byte Width Size Bytes L E) as V.
destruct (total_from_header header_returns_fitting_item (ValWord addr) rem pc ls rt s finished value M L E) as (n & N & Bounds).
rewrite V in N;injection N as <-;split;[exact V|split;[apply (reads_long_total replay addr b w bs C Again Width Size More)|exact Bounds]].
Qed.
End Qzbb.

Module Qzbc.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import option.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzd Qzf Qzb Qz78 Qz97 Qz92 Qz91 Qz94.
Open Scope N_scope.
Import Qz98.
Import Qzb6 Qzb8 Qzb7.


Import Qzb9 Qzba.
Import alignment.
Import Qzbb Qzb5.
Definition unchanged_below {F} (s t:state 64 F) hi :=
memaddrs t=memaddrs s /\ be t=be s /\ forall a,w2n a<hi -> memory t a=memory s a.
Definition header_bytes (e:item_encoding) :=
match e with ShortItem _=>1 | LongItem _ _ bytes=>1+N.of_nat(List.length bytes) end.
Lemma prefix_byte_below {F} (s t:state 64 F) hi addr b :
unchanged_below s t hi -> w2n addr<hi -> prefix_byte s addr b -> prefix_byte t addr b.
Proof.
intros (D & B & M) Inside (raw & Byte & ->);exists raw;split;[|reflexivity].
unfold mem_load_byte in *;rewrite M,D,B;[exact Byte|].
unfold byte_align;rewrite w2n_align;change ((w2n addr/8)*8<hi);lia.
Qed.
Lemma bytes_below {F} (s t:state 64 F) hi p i bs :
unchanged_below s t hi -> hi<dimword 64 ->
w2n p+w2n i+N.of_nat(List.length bs)<=hi ->
length_bytes s p i bs -> length_bytes t p i bs.
Proof.
intros Keep Cap;revert i;induction bs as [|b bs IH];intros i Bound Bytes;[exact Logic.I|].
change (w2n p+w2n i+N.of_nat(Datatypes.S(List.length bs))<=hi) in Bound.
rewrite Nat2N.inj_succ in Bound;destruct Bytes as [Byte Rest];split.
- apply (prefix_byte_below s t hi _ _ Keep);[unfold word_add;rewrite w2n_n2w,N.mod_small by lia;lia|exact Byte].
- apply IH;[|exact Rest];unfold next_acc,word_add;rewrite w2n_n2w;change (w2n (n2w 1:word 64)) with 1;rewrite N.mod_small by lia;lia.
Qed.
Lemma encoding_below {F} (s t:state 64 F) hi addr e len :
unchanged_below s t hi -> hi<dimword 64 -> w2n addr+header_bytes e<=hi ->
observes_encoding s addr e len -> observes_encoding t addr e len.
Proof.
intros Keep Cap;destruct e;cbn [header_bytes observes_encoding];intros Bound.
- intros [Byte S];split;[eapply prefix_byte_below;[exact Keep|lia|exact Byte]|exact S].
- intros (Byte & W & Size & Bytes & Eq);split;[eapply prefix_byte_below;[exact Keep|lia|exact Byte]|].
repeat split;try assumption;eapply (bytes_below s t hi);try assumption.
unfold word_add;rewrite w2n_n2w;change (w2n (n2w 1:word 64)) with 1;change (w2n (n2w 0:word 64)) with 0;rewrite N.mod_small by lia;lia.
Qed.
End Qzbc.

Module Qzbd.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import option.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzd Qzf Qzb Qz78 Qz97 Qz92 Qz91 Qz94.
Open Scope N_scope.
Import Qz98.
Import Qzb6 Qzb8 Qzb7.



Import Qzb9 Qzb1 Qzc Qz8e Qza2.
Import Qzba.
Fixpoint collect_length {F} (s:state 64 F) p i (n:nat) : option (list (word 64)) :=
match n with O=>Some [] | Datatypes.S k=>
match mem_load_byte (memory s) (memaddrs s) (be s) (p+i)%w,collect_length s p (next_acc i) k with
| Some b,Some bs=>Some(w2w b::bs)|_,_=>None end end.
Lemma collected_length {F} (s:state 64 F) p i n bs :
collect_length s p i n=Some bs -> length_bytes s p i bs /\ List.length bs=n.
Proof.
revert i bs;induction n as [|k IH];intros i bs;cbn [collect_length].
- intros [= <-];split;[exact Logic.I|reflexivity].
- destruct (mem_load_byte _ _ _ _) as [b|] eqn:B;[|discriminate].
destruct (collect_length _ _ _ _) as [xs|] eqn:Rest;[|discriminate].
intros [= <-];destruct (IH _ _ Rest) as (R & Size).
split;[split;[exists b;auto|exact R]|cbn;congruence].
Qed.
Lemma collect_data {F} (s t:state 64 F) p i n :
memory t=memory s -> memaddrs t=memaddrs s -> be t=be s ->
collect_length t p i n=collect_length s p i n.
Proof.
intros M D B;revert i;induction n as [|k IH];intros i;cbn [collect_length];[reflexivity|rewrite M,D,B,IH;reflexivity].
Qed.
Lemma missing_length_byte {F} (s:state 64 F) p i acc :
has_word s (strlit "p") p -> has_word s idx_key i -> has_word s acc_key acc ->
mem_load_byte (memory s) (memaddrs s) (be s) (p+i)%w=None ->
fst (evaluate(snd length_loop,s))=Some Error.
Proof.
intros P I V Missing.
change (snd length_loop) with (Seq (Assign Local acc_key (Op Or [panLang.Shift ast.Lsl (Var Local acc_key) (Const(n2w 8));LoadByte(Op Add [Var Local (strlit "p");Var Local idx_key])])) (Assign Local idx_key (Qzb.increment idx_key (n2w 1)))).
assert (A:eval s (LoadByte(Op Add [Var Local (strlit "p");Var Local idx_key]))=None).
{ change (match eval s (Op Add [Var Local (strlit "p");Var Local idx_key]) with Some(panSem.Val (Word w))=>match mem_load_byte (memory s) (memaddrs s) (be s) w with Some x=>Some(ValWord(w2w x:word 64))|_=>None end|_=>None end=None);rewrite (plus_vars _ _ _ _ _ P I);cbn [ValWord];rewrite Missing;reflexivity. }
rewrite evaluate_eqn;cbn [evaluate_body];rewrite fix_clock_evaluate,(evaluate_eqn (Assign _ _ _));cbn [evaluate_body].
remember (LoadByte(Op Add [Var Local (strlit "p");Var Local idx_key])) as ld.
cbn [eval extra.OPT_MMAP];rewrite A,V;reflexivity.
Qed.

Lemma unreadable_length_loop {F} k (s:state 64 F) p i acc limit :
has_word s (strlit "p") p -> has_word s idx_key i -> has_word s acc_key acc -> has_word s (strlit "n") limit ->
w2n i+N.of_nat k=w2n limit -> collect_length s p i k=None ->
checks s (While (fst length_loop) (snd length_loop)) (fun _=>False) (fun _=>False).
Proof.
revert s i acc;induction k as [|k IH];intros s i acc P I V L Bound Missing;[discriminate Missing|].
intros r t E;rewrite Nat2N.inj_succ in Bound.
rewrite evaluate_eqn in E;cbn [evaluate_body] in E.
assert (G:eval s (fst length_loop)=Some(ValWord(n2w 1))).
{ change (fst length_loop) with (Cmp Lower (Var Local idx_key) (Var Local (strlit "n")):exp 64).
cbn [eval];rewrite I,L;cbn [ValWord word_cmp];rewrite word_lo_w2n.
destruct (N.ltb_spec (w2n i) (w2n limit));[reflexivity|lia]. }
rewrite G in E;destruct (clock s=?0);[injection E as <- <-;exact Logic.I|];rewrite fix_clock_evaluate in E.
destruct (evaluate(snd length_loop,dec_clock s)) as [out u] eqn:Step.
cbn [collect_length] in Missing.
destruct (mem_load_byte _ _ _ _) as [b|] eqn:B.
- assert (Byte:prefix_byte (dec_clock s) (p+i)%w (w2w b)) by (exists b;auto).
destruct (length_step (dec_clock s) _ p i acc _ _ P I V Byte Step) as [[-> ->]| ->];[|injection E as <- <-;exact Logic.I].
destruct (collect_length s p (next_acc i) k) eqn:Tail;[discriminate|].
eapply (IH _ (next_acc i) (append_byte acc (w2w b)));[| | | | | |exact E].
+ unfold has_word;cbn [byte_update set_var set_locals locals dec_clock set_clock];rewrite !FLOOKUP_UPDATE;exact P.
+ unfold has_word;cbn [byte_update set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
+ unfold has_word;cbn [byte_update set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity.
+ unfold has_word;cbn [byte_update set_var set_locals locals dec_clock set_clock];rewrite !FLOOKUP_UPDATE;exact L.
+ unfold next_acc,word_add;rewrite w2n_n2w;change (w2n (n2w 1:word 64)) with 1.
rewrite N.mod_small by (pose proof (w2n_lt limit);lia);lia.
+ match goal with |- collect_length ?u _ _ _=_=>rewrite (collect_data s u p (next_acc i) k eq_refl eq_refl eq_refl);exact Tail end.
- pose proof (missing_length_byte (dec_clock s) p i acc P I V B) as Err.
rewrite Step in Err;cbn in Err;subst out;injection E as <- <-;exact Logic.I.
Qed.
Lemma unreadable_length_body {F} (s:state 64 F) p width k :
code s=guest_table -> has_word s (strlit "p") p -> has_word s (strlit "n") width ->
N.of_nat k=w2n width -> collect_length s p (n2w 0) k=None ->
checks s (function_body guestFn_rlp_read_length) (fun _=>False)
(fun _=>False).
Proof.
intros C P Narg Width Bytes;unfold function_body;cbn [guestFn_rlp_read_length body].
apply checks_seq,checks_if;[intros;apply checks_fail,C|intro;apply checks_skip].
apply checks_dec;intros acc [= <-];apply checks_dec;intros i [= <-];apply checks_seq.
set (entry:=set_var _ _ (set_var _ _ s)).
pose proof (unreadable_length_loop k entry p (n2w 0) (n2w 0) width) as Loop.
assert (W:has_word entry (strlit "p") p /\ has_word entry idx_key (n2w 0) /\
has_word entry acc_key (n2w 0) /\ has_word entry (strlit "n") width).
{ unfold entry,has_word,idx_key,acc_key;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto. }
destruct W as (Pe & Ie & Ve & Ne).
specialize (Loop Pe Ie Ve Ne Width ltac:(rewrite (collect_data s entry _ _ _ eq_refl eq_refl eq_refl);exact Bytes)).
intros r t E;specialize (Loop _ _ E);destruct r as [res|];[destruct res|];try exact Logic.I;contradiction.
Qed.


Local Opaque guest_table.
Theorem read_length_observation {F} (s t:state 64 F) p width pc ls sh v :
code s=guest_table ->
lookup_code guest_table (strlit "rlp_read_length") [ValWord p;ValWord width]=Some(pc,(ls,sh)) ->
evaluate(pc,set_locals ls s)=(Some(panSem.Return v),t) ->
exists bs, N.of_nat(List.length bs)=w2n width /\ length_bytes s p (n2w 0) bs /\ v=ValWord(fold_left append_byte bs (n2w 0)).
Proof.
intros C L E;destruct (collect_length s p (n2w 0) (N.to_nat(w2n width))) as [bs|] eqn:Collect.
- destruct (collected_length _ _ _ _ _ Collect) as (Bytes & Size).
assert (W:N.of_nat(List.length bs)=w2n width) by (rewrite Size,N2Nat.id;reflexivity).
exists bs;split;[exact W|split;[exact Bytes|exact (read_length_fold s t p width bs pc ls sh v C W Bytes L E)]].
- unfold lookup_code in L;rewrite read_length_lookup in L.
destruct (_ && _)%bool;[injection L as <- <- <-|discriminate].
match type of E with evaluate (_,?st)=_=>set (entry:=st) in * end.
exfalso;refine (unreadable_length_body entry p width (N.to_nat(w2n width)) C _ _ (N2Nat.id _) _ _ _ E).
+ change (FLOOKUP (FEMPTY |+ (strlit "p",ValWord p) |+ (strlit "n",ValWord width)) (strlit "p")=Some(ValWord p));rewrite !FLOOKUP_UPDATE;reflexivity.
+ change (FLOOKUP (FEMPTY |+ (strlit "p",ValWord p) |+ (strlit "n",ValWord width)) (strlit "n")=Some(ValWord width));rewrite FLOOKUP_UPDATE;reflexivity.
+ rewrite (collect_data s entry _ _ _ eq_refl eq_refl eq_refl);exact Collect.
Qed.
End Qzbd.

Module Qzbe.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import option.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzd Qzf Qzb Qz78 Qz97 Qz92 Qz91 Qz94.
Open Scope N_scope.
Import Qz98.
Import Qzb6 Qzb8 Qzb7.


Import Qzb9 Qzba.
Import Qzbb Qzbd Qzbc.
Local Opaque guest_table.
Definition observed_header {F} (s:state 64 F) p width v :=
exists bs, N.of_nat(List.length bs)=w2n width /\ length_bytes s (p+n2w 1)%w (n2w 0) bs /\
exists tag,v=header_value (n2w 1+width)%w (fold_left append_byte bs (n2w 0)) tag.
Lemma observe_long_header_body {F} (s:state 64 F) p b width :
code s=guest_table -> has_word s (strlit "p") p -> prefix_byte s p b -> long_width b=Some width ->
checks s (function_body guestFn_rlp_item_header) (fun _=>False) (observed_header s p width).
Proof.
intros C P Prefix Width;pose proof (prefix_load _ _ _ P Prefix) as B.
unfold function_body;cbn [guestFn_rlp_item_header body];walk_long.
all: long_branch B Width;simplify_width b;simplify_locals Args;rewrite P in Args.
all: match goal with |- observed_header _ _ ?w _=>
change (Some[ValWord(p+(n2w 1+n2w 0))%w;ValWord w]=Some vs) in Args;
rewrite (proj1 WORD_ADD_0) in Args;injection Args as <-;
match type of Run with evaluate(_,set_locals _ ?entry)=_ =>
destruct (read_length_observation entry z (p+n2w 1)%w w pc ls rt vread C ltac:(rewrite <-C;exact Look) Run)
as (bs & Size & Bytes & ->);
exists bs;split;[exact Size|split;[exact (length_bytes_data entry s _ _ _ eq_refl eq_refl eq_refl Bytes)|]] end end.
all: simplify_locals Val;injection Val as <-;rewrite (proj1 WORD_ADD_0);eexists;reflexivity.
Qed.
Lemma header_needs_prefix {F} (s:state 64 F) :
code s=guest_table -> eval s (LoadByte (Var Local (strlit "p")))=None ->
checks s (function_body guestFn_rlp_item_header) (fun _=>False) (fun _=>False).
Proof.
intros C Missing;unfold function_body;cbn [guestFn_rlp_item_header body].
apply checks_seq,checks_if;[intros;apply checks_fail,C|intro;apply checks_skip,checks_dec;intros v Read;congruence].
Qed.
Lemma prefix_classifies b : (exists len,short_total b=Some len) \/ (exists width,long_width b=Some width).
Proof. unfold short_total,long_width;repeat match goal with |- context [if ?c then _ else _]=>destruct c end;eauto. Qed.
Lemma long_header_size b width : long_width b=Some width ->
w2n (n2w 1+width)%w=1+w2n width.
Proof.
unfold long_width,word_cmp;repeat rewrite word_lo_w2n.
repeat match goal with |- context [if ?c then _ else _]=>destruct c eqn:? end;try discriminate.
all: intros [= <-];unfold word_add;rewrite w2n_n2w;change (w2n (n2w 1:word 64)) with 1.
all: repeat match goal with G:negb _=false |- _=>apply negb_false_iff in G end.
all: repeat match goal with G:(_ <? _)=true |- _=>apply N.ltb_lt in G end.
all: match goal with |- context [w2n (?x-n2w ?k)%w]=>rewrite word_sub_w2n by (apply WORD_LS;change (w2n (n2w k:word 64)) with k in *;lia);change (w2n(n2w k:word 64)) with k in * end.
all: rewrite N.mod_small by (pose proof (w2n_lt b);lia);reflexivity.
Qed.
Theorem header_observation {F} (s z:state 64 F) p rem pc ls rt v :
Qz1e.mapped s ->
lookup_code guest_table (strlit "rlp_item_header") [ValWord p;ValWord rem]=Some(pc,(ls,rt)) ->
evaluate(pc,set_locals ls s)=(Some(panSem.Return v),z) ->
exists e len,observes_encoding s p e len /\ header_total_is len v /\ Qzbc.header_bytes e<=w2n rem.
Proof.
intros M L E;pose proof (proj1 M) as C;destruct (guest_header_result (ValWord p) rem pc ls rt s z v M L E) as (head & payload & flag & V & Fit & Tag);unfold lookup_code in L;rewrite header_lookup in L.
destruct (_ && _)%bool;[injection L as <- <- <-|discriminate L].
match type of E with evaluate (_,?st)=_=>set (entry:=st) in * end.
assert (P:has_word entry (strlit "p") p).
{ change (FLOOKUP (FEMPTY |+ (strlit "p",ValWord p) |+ (strlit "len",ValWord rem)) (strlit "p")=Some(ValWord p));rewrite !FLOOKUP_UPDATE;reflexivity. }
destruct (mem_load_byte (memory s) (memaddrs s) (be s) p) as [byte|] eqn:Read.
- assert (B:prefix_byte s p (w2w byte)) by (exists byte;auto).
destruct (prefix_classifies (w2w byte)) as [(len & Short)|(width & Long)].
+ exists (ShortItem (w2w byte)),len;split;[split;assumption|split;[exact (checked_short_body entry _ _ C (prefix_load entry p _ P B) Short _ _ E)|cbn [header_bytes];unfold fits_item in Fit;lia]].
+ destruct (observe_long_header_body entry p (w2w byte) width C P B Long _ _ E) as (bs & Size & Bytes & tag & H).
exists (LongItem (w2w byte) width bs),(long_total width bs);split.
* repeat split;try assumption;exact (length_bytes_data entry s _ _ _ eq_refl eq_refl eq_refl Bytes).
* split;[do 3 eexists;split;[exact H|reflexivity]|].
rewrite H in V;injection V as <- <- <-;unfold fits_item in Fit;cbn [header_bytes];rewrite Size;rewrite (long_header_size _ _ Long) in Fit;lia.
- exfalso;refine (header_needs_prefix entry C _ _ _ E).
cbn [eval];rewrite P;cbn [ValWord];change (mem_load_byte (memory s) (memaddrs s) (be s) p) with (mem_load_byte (memory entry) (memaddrs entry) (be entry) p) in Read;rewrite Read;reflexivity.
Qed.
Local Abbreviation h := (strlit "h").
Theorem observed_checked_item {F} (s u:state 64 F) addr rem pc ls sh value :
Qz1e.mapped s ->
lookup_code guest_table (strlit "rlp_item_total") [ValWord addr;ValWord rem]=Some(pc,(ls,sh)) ->
evaluate(pc,set_locals ls s)=(Some(panSem.Return value),u) -> exists e len, observes_encoding s addr e len /\ header_bytes e<=w2n rem /\ value=ValWord len.
Proof.
intros M L E;pose proof (proj1 M) as C. unfold lookup_code in L;rewrite total_lookup in L.
destruct (_ && _)%bool;[injection L as <- <- <-|discriminate L].
set (entry:=set_locals _ s) in E.
assert (args:extra.OPT_MMAP (eval entry) [Var Local (strlit "p");Var Local (strlit "len")]=Some[ValWord addr;ValWord rem]).
{ cbn [eval extra.OPT_MMAP]. unfold entry;cbn [set_locals locals].
change (extra.OPT_MMAP (eval (set_locals (FEMPTY |+ (strlit "p",ValWord addr) |+ (strlit "len",ValWord rem)) s)) [Var Local (strlit "p");Var Local (strlit "len")]=Some[ValWord addr;ValWord rem]).
cbn [eval extra.OPT_MMAP set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity. }
change (evaluate (DecCall h (Comb[One;One;One]) (strlit "rlp_item_header")
[Var Local (strlit "p");Var Local (strlit "len")] total_tail,entry)=(Some(panSem.Return value),u)) in E.
rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite args in E.
change (code entry) with (code s) in E;rewrite C in E.
destruct (lookup_code _ _ _) as [[q [lc rt]]|] eqn:L;[|discriminate E].
destruct (clock entry=?0);[discriminate E|]. rewrite fix_clock_evaluate in E.
destruct (evaluate(q,set_locals lc (dec_clock entry))) as [[res|] z] eqn:run;[destruct res|discriminate E];[discriminate E|discriminate E|discriminate E|discriminate E| |discriminate E|discriminate E].
match type of run with context [panSem.Return ?v] =>
destruct (header_observation (dec_clock entry) z addr rem q lc rt v M L run) as (enc & len & Seen & (hsize & payload & flag & -> & price) & Bound) end.
destruct (_ && _)%bool;[|discriminate E].
match type of E with context [evaluate(total_tail,?t)]=>set (st:=t) in *;destruct (evaluate(total_tail,st)) as [r tail_end] eqn:tail end.
injection E as -> _. assert (H:FLOOKUP (locals st) h=Some(header_value hsize payload flag)).
{ unfold st;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity. }
exists enc,len;split;[|split;[exact Bound|rewrite <-price;exact (total_tail_returns _ _ _ _ _ _ H tail)]].
destruct enc as [b|b width bs];[exact Seen|].
destruct Seen as (Byte & Width & Size & Bytes & ->);repeat split;try assumption;exact (length_bytes_data (dec_clock entry) s _ _ _ eq_refl eq_refl eq_refl Bytes).
Qed.
End Qzbe.

Module Qzbf.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import asm.
Import panLang.
Import panSem panProps.
Import Qzb Qzc Qz16 Qz1e Qz25 Qz73 Qz71 Qz76 Qz77.
Open Scope N_scope.

Import Parameters SourceSemantics.
Import Qz1c Qz74 Qz8a.
Import Qz8b Qz8d.

Import string.
Import mlstring.
Import Qzf Qzd Qza.
Import Ast.

Import Qz17 Qz11 Qz12 Qz14 Qz13 Qz75 Qz16.
Import Qz8e Qz8f Qz1f.
Import Qz90 Qz22 Qz8a.
Import Qzac Qzae Qzb3 Qz96 Qz9c Qz9d Qzb2 Qzb1.
Import Qz92 Qzb4.
Import option.
Import Qzb5 Qza1 Qza2.
Import Qz94 Qzb6 Qzbc Qzbb Qzbe.
Definition ordinary_exit (r:option (result 64)) :=
match r with Some panSem.Break|Some panSem.Continue|Some(panSem.Return _)=>False|_=>True end.
Fixpoint ordinary_code (p:prog 64) :=
match p with Seq l r=>ordinary_code l && ordinary_code r
| DecCall _ _ _ _ body=>ordinary_code body
| Assign _ _ _ | Store _ _=>true | _=>false end.
Lemma ordinary_code_sound {F} p : ordinary_code p=true -> forall (s t:state 64 F) r,
evaluate(p,s)=(r,t) -> ordinary_exit r.
Proof.
induction p;cbn [ordinary_code];intros Q st t r E;try discriminate Q;
rewrite evaluate_eqn in E;cbn [evaluate_body] in E.
- destruct (eval st e);[destruct (is_valid_value _ _ _ _)|];injection E as <- <-;exact Logic.I.
- destruct (eval st e) as [[[w]|fs|nm fs]|],(eval st e0);try solve [injection E as <- <-;exact Logic.I].
destruct (mem_stores _ _ _ _);injection E as <- <-;exact Logic.I.
- apply Bool.andb_true_iff in Q as [A B];rewrite fix_clock_evaluate in E.
destruct (evaluate(p1,st)) as [o u] eqn:L;destruct o;[injection E as <- <-;exact (IHp1 A _ _ _ L)|exact (IHp2 B _ _ _ E)].
- destruct (extra.OPT_MMAP _ _);[|injection E as <- <-;exact Logic.I];destruct (lookup_code _ _ _) as [[pc [ls sh]]|];[|injection E as <- <-;exact Logic.I].
destruct (clock st=?0);[injection E as <- <-;exact Logic.I|];rewrite fix_clock_evaluate in E.
destruct (evaluate(pc,_)) as [[out|] u];[destruct out|];try solve [injection E as <- <-;exact Logic.I].
destruct (_ && _)%bool;[|injection E as <- <-;exact Logic.I];destruct (evaluate(p,_)) as [o z] eqn:B;injection E as <- <-;exact (IHp Q _ _ _ B).

Qed.
Definition slices_loop := While (Cmp Lower (Var Local (strlit "i")) (Var Local (strlit "count"))) slice_iteration.
Inductive item_layout {F} (original:state 64 F) (p:word 64) (size:N) : N -> nat -> Prop :=
| layout_end : item_layout original p size size O
| layout_item off len enc n :
observes_encoding original (p+n2w off)%w enc len -> off+header_bytes enc<=size ->
0<w2n len -> off+w2n len<=size ->
item_layout original p size (off+w2n len) n -> item_layout original p size off (Datatypes.S n).

Lemma reads_encoding {F} (s:state 64 F) addr enc len :
code s=guest_table -> observes_encoding s addr enc len -> reads_total s addr len.
Proof. intros C;destruct enc as [b|b width bs].
- intros [B Short];exact (Qzb9.reads_short_total _ _ _ _ B Short).
- intros (B & Width & Size & Bytes & ->);exact (reads_long_total _ _ _ _ _ C B Width Size Bytes).
Qed.
Lemma descriptor_memory {F} (original s t:state 64 F) arr i hi :
unchanged_below original s hi -> hi<=w2n arr -> w2n arr+(i+1)*16<=dimword 64 ->
evaluate(slice_iteration,s)=(None,t) ->
(forall a,a<>slice_address arr (n2w i) -> a<>(slice_address arr (n2w i)+n2w 8)%w -> memory t a=memory s a) ->
unchanged_below original t hi.
Proof.
intros (D & B & Memory) Sep Space E Other;destruct (evaluate_invariants _ _ _ _ E) as (D' & _ & B' & _).
split;[congruence|split;[congruence|]];intros a Below.
assert (Slot:w2n (slice_address arr (n2w i))=w2n arr+i*16).
{ rewrite (proj1 (descriptor_offset arr i 8));unfold word_add;rewrite !w2n_n2w;rewrite (N.mod_small (i*16) (dimword 64)) by lia;rewrite N.mod_small by lia;reflexivity. }
assert (Size:w2n (slice_address arr (n2w i)+n2w 8)%w=w2n arr+i*16+8).
{ rewrite (proj2 (descriptor_offset arr i 8));unfold word_add;rewrite !w2n_n2w;rewrite (N.mod_small (i*16+8) (dimword 64)) by lia;rewrite N.mod_small by lia;lia. }
rewrite Other;[apply Memory,Below|intro Eq;subst a;lia|intro Eq;subst a;lia].
Qed.
Theorem descriptor_loop_layout {F} (original:state 64 F) p size off n :
item_layout original p size off n ->
forall (s:state 64 F) arr i count lo hi,
code s=guest_table -> unchanged_below original s hi -> bounded_descriptors s arr i lo hi ->
lo<=w2n p -> w2n p+size<=hi -> hi<dimword 64 -> hi<=w2n arr ->
w2n arr+count*16<=dimword 64 -> i+N.of_nat n=count ->
has_word s (strlit "arr") arr -> has_word s (strlit "p") p ->
has_word s (strlit "i") (n2w i) -> has_word s (strlit "off") (n2w off) -> has_word s (strlit "count") (n2w count) ->
checks s slices_loop (fun t=>bounded_descriptors t arr count lo hi /\ unchanged_below original t hi /\ globals t=globals s) (fun _=>False).
Proof.
intro Trace;induction Trace as [|off len enc n Seen Head Pos Fit Tail IH];intros s arr i count lo hi C Mem Prev Base End Cap Sep Space Count A P I O N r t E;
unfold slices_loop in E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E;
assert (G:eval s (Cmp Lower (Var Local (strlit "i")) (Var Local (strlit "count")))=Some(ValWord(if i <? count then n2w 1 else n2w 0))) by
(cbn [eval];rewrite I,N;cbn [ValWord word_cmp];rewrite word_lo_w2n,!w2n_n2w,!N.mod_small by (cbn in Count;lia);reflexivity);
rewrite G in E.
- cbn in Count;assert (Eq:i=count) by lia;rewrite <-Eq in E;rewrite <-Eq;rewrite N.ltb_irrefl in E;injection E as <- <-;auto.
- rewrite Nat2N.inj_succ in Count;assert (D:(i <? count)=true) by (apply N.ltb_lt;lia).
rewrite D in E;destruct (clock s=?0);[injection E as <- <-;exact Logic.I|];rewrite fix_clock_evaluate in E.
destruct (evaluate(slice_iteration,dec_clock s)) as [out u] eqn:Step.
pose proof (ordinary_code_sound slice_iteration eq_refl _ _ _ Step) as Ordinary.
destruct out as [res|];[destruct res;try contradiction;injection E as <- <-;exact Logic.I|].
assert (Off:w2n(n2w off:word 64)=off) by (rewrite w2n_n2w,N.mod_small;lia).
assert (Addr:w2n(p+n2w off)%w=w2n p+off) by (unfold word_add;rewrite w2n_n2w,Off,N.mod_small by lia;reflexivity).
assert (Ready:reads_total (dec_clock s) (p+n2w off)%w len) by
(apply (reads_encoding (dec_clock s) _ enc _ C);apply (encoding_below original (dec_clock s) hi (p+n2w off)%w enc len Mem Cap ltac:(lia) Seen)).
destruct (slice_iteration_effect (dec_clock s) u arr i p (n2w off) len lo hi C Ready Prev ltac:(lia) Cap Base Pos ltac:(lia) A I P O Step)
as (Next & O' & I' & Globals & Other).
assert (Keep:unchanged_below original u hi) by (apply (descriptor_memory original (dec_clock s) u arr i hi Mem Sep ltac:(lia) Step Other)).
rewrite word_add_n2w in I';replace len with (n2w(w2n len):word 64) in O' by apply n2w_w2n;rewrite word_add_n2w in O'.
assert (Stable:forall key,framed key slice_iteration=true -> FLOOKUP (locals u) key=FLOOKUP (locals s) key)
by (intros key Fm;exact (framed_sound key _ Fm _ _ _ Step Logic.I)).
assert (Au:has_word u (strlit "arr") arr) by (unfold has_word;rewrite Stable by reflexivity;exact A).
assert (Pu:has_word u (strlit "p") p) by (unfold has_word;rewrite Stable by reflexivity;exact P).
assert (Nu:has_word u (strlit "count") (n2w count)) by (unfold has_word;rewrite Stable by reflexivity;exact N).
pose proof (IH u arr (i+1) count lo hi (eq_trans (evaluate_code_invariant _ _ _ _ Step) C) Keep Next Base End Cap Sep Space ltac:(lia) Au Pu I' O' Nu _ _ E) as Done.
destruct r as [res|];[exact Done|];destruct Done as (Descriptors & Final & Gl);split;[exact Descriptors|split;[exact Final|exact (eq_trans Gl Globals)]].
Qed.
End Qzbf.
