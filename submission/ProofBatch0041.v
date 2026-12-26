From Candidate Require Import ProofBatch0000 ProofBatch0014 ProofBatch0040 ProofBatch0024 ProofBatch0008 ProofBatch0023 ProofBatch0007 ProofBatch0005 ProofBatch0003 ProofBatch0010 ProofBatch0004 ProofBatch0001 ProofBatch0006 ProofBatch0009 ProofBatch0030 ProofBatch0031 ProofBatch0016 ProofBatch0012 ProofBatch0011 ProofBatch0029 ProofBatch0013 ProofBatch0026 ProofBatch0020 ProofBatch0015 ProofBatch0017 ProofBatch0018 ProofBatch0019 ProofBatch0039 ProofBatch0035 ProofBatch0022 ProofBatch0032 ProofBatch0028 ProofBatch0025 ProofBatch0034 ProofBatch0033 ProofBatch0038 ProofBatch0036 ProofBatch0021 ProofBatch0027 ProofBatch0037.
From Galette Require Base Classical.
From Galette.HOL.src.n_bit Require words alignment byte.
From Galette.HOL.src.finite_maps Require finite_map alist.
From Galette.HOL.src.list.src.list Require extra.
From Galette.HOL.src.string Require string.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.cakeml.pancake Require panLang.
From Galette.cakeml.pancake.semantics Require panSem panProps.
From InitE.Guest Require Ast GasLimit HostMemory.
From Galette.HOL.src.n_bit.words Require lemmas.
From Galette.cakeml.compiler.encoders.asm Require asm.
From Galette.HOL.src.list.src Require list.
From Stdlib Require List FunctionalExtensionality.
From InitE.InitE Require Parameters SourceSemantics Challenge NatE SubmissionModel Observations.
From Galette.cakeml.semantics.ffi Require ffi.
From InitE.Baseline Require Submission.
From Galette.cakeml.compiler.backend.semantics Require targetSem.
From Galette.HOL.src.coretypes Require option.
From Galette.cakeml.compiler.backend.proofs Require stack_removeProof.
From Galette.cakeml.pancake.proofs Require pan_globalsProof.

Module Qz700.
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
Import Qz6f9.
Import Qz6fa Qz305 Qz6fb.
Definition key_holds {F} tag (s:state 64 F):Prop:=match tag with
|Unknown=>True|Bytes=>exists w,has_word s(strlit "klen")w /\w2n w<=32
|Nibbles=>exists ptr n,FLOOKUP(locals s)(strlit "nk")=Some(panSem.RStruct[ptr;ValWord n]) /\w2n n<=64
|InsertEntry=>exists n,has_word s(strlit "klen")n /\has_word s(strlit "level")(n2w 0) /\w2n n<=64 end.
Local Opaque guest_table evaluate.
Lemma checked_nibble_binding {F} (s u:state 64 F) tag key f args b ls sh v:
code s=guest_table ->key_holds tag s ->entry_call s f args b ls sh ->
evaluate(b,set_locals ls(dec_clock s))=(Some(panSem.Return v),u) ->
key_holds (after_binding tag key f args)(set_var key v(set_locals(locals s)u)).
Proof.
intros C K (vs & Args & Look & _) E;destruct tag;cbn [after_binding];try exact I.
destruct(_ && _)%bool eqn:Check;[|exact I].
apply andb_true_iff in Check as [Mark As];apply andb_true_iff in Mark as [Key Fn].
apply bool_decide_spec in Key,Fn;apply same_args_sound in As;subst key f args.
destruct K as (len & L & Small);cbn [nibble_args List.map OPT_MMAP eval] in Args;rewrite L in Args.
destruct(FLOOKUP(locals s)(strlit "m")) as [m|],(FLOOKUP(locals s)(strlit "key")) as [k|];try discriminate Args;injection Args as <-.
assert(D:FLOOKUP guest_table(strlit "mpt_nibble_key")=Some([(strlit "m",One);(strlit "key",One);(strlit "klen",One)],
(function_body guestFn_mpt_nibble_key,Comb[One;One]))) by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite C,D in Look;lazymatch type of Look with (if ?ok then _ else _)=_=>destruct ok in Look end;[|discriminate Look].
injection Look as B Ls Sh;subst b ls sh.
lazymatch type of E with evaluate(_,?st)=_=>set(entry:=st) in * end.
assert(B:has_word entry(strlit "klen")len) by(unfold entry,has_word;cbn [locals set_locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
destruct(short_key_nibbles entry u len v B Small E) as (ptr & n & -> & Bound).
exists ptr,n;split;[cbn [locals set_var set_locals];rewrite FLOOKUP_UPDATE;reflexivity|exact Bound].
Qed.
Lemma declared_key_holds {F} (s:state 64 F) tag key val:key_holds tag s ->
key_holds(after_decl tag key)(set_var key val s).
Proof.
destruct tag;cbn [after_decl];try exact(fun _=>I).
intros (ptr & n & P & B);destruct(bool_decide _) eqn:K;[exact I|].
exists ptr,n;split;[|exact B];cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE.
destruct(decide _) as [Eq|Ne];[subst key;assert(T:bool_decide(strlit "nk"=strlit "nk")=true) by(apply bool_decide_spec;reflexivity);congruence|exact P].
Qed.
End Qz700.

Module Qz701.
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
Import Qz6f9.
Import Qz6fa Qz305 Qz6fb.
Import Qz15 Qz6ff Qz700 Qz302 Qz304 Qz119 Qz1e.
Local Opaque evaluate.
Lemma key_function_checked f ps b sh:FLOOKUP guest_table f=Some(ps,(b,sh)) ->check_keys(for_callee f)b=true.
Proof.
change(FLOOKUP(FUPDATE_LIST FEMPTY(functions guestAst)) f=Some(ps,(b,sh)) ->check_keys(for_callee f)b=true).
rewrite FLOOKUP_FUPDATE_LIST;destruct(ALOOKUP _ _) as [v|] eqn:L;[|discriminate].
intros [= ->];apply ALOOKUP_In in L;apply List.in_rev in L;pose proof guest_keys_checked as A.
rewrite forallb_forall in A;exact(A _ L).
Qed.
Local Opaque guest_table.
Lemma key_callee_checked {F} (s:state 64 F) f args b ls sh:
code s=guest_table ->Qz1d0.entry_call s f args b ls sh ->check_keys(for_callee f)b=true.
Proof.
intros C (vs & _ & Look & _);unfold lookup_code in Look;rewrite C in Look.
destruct(FLOOKUP guest_table f) as [[ps [p rt]]|] eqn:D;[|discriminate Look].
lazymatch type of Look with (if ?ok then _ else _)=_=>destruct ok in Look end;[|discriminate Look].
injection Look as <- _ _;exact(key_function_checked _ _ _ _ D).
Qed.
Lemma key_callee_state {F} (start s:state 64 F) tag kind f args b ls sh:
code start=guest_table ->reached Qz15.entry_call start(Call kind f args)s ->
key_holds tag s ->allow_insert tag f args=true ->Qz1d0.entry_call s f args b ls sh ->
key_holds(for_callee f)(set_locals ls(dec_clock s)).
Proof.
intros C Site K Ok Args;unfold for_callee;destruct(bool_decide(f=strlit "mpt_set")) eqn:S.
- apply bool_decide_spec in S;subst f;exact(installed_setter_arguments start s kind args b ls sh C Site Args).
- destruct(bool_decide(f=strlit "_mpt_insert_node")) eqn:I;[|exact Logic.I].
apply bool_decide_spec in I;subst f;unfold allow_insert in Ok.
change(match tag with Nibbles=>same_args args set_insert_args|_=>false end=true) in Ok.
destruct tag;try discriminate Ok;apply same_args_sound in Ok;subst args.
destruct K as (ptr & n & P & Size);destruct(set_insert_arguments s ptr n b ls sh P Args (path_code _ _ C _ _ Site)) as (_ & Len & Zero).
exists n;auto.
Qed.
Definition reached_key_fact {F} p (s:state 64 F):=exists tag,check_keys tag p=true /\key_holds tag s.
Theorem installed_keys {F} (start:state 64 F) p s:code start=guest_table ->
reached Qz15.entry_call start p s ->reached_key_fact p s.
Proof.
intros C R;induction R.
- exists Unknown;split;reflexivity.
- destruct IHR as (tag & Syn & K).
pose proof(path_code _ _ C _ _ R) as Code.
destruct H;cbn [check_keys] in Syn;apply andb_true_iff in Syn as [_ Syn].
+ exists(after_decl tag x);split;[exact Syn|apply declared_key_holds;exact K].
+ exists tag;apply andb_true_iff in Syn;tauto.
+ exists Unknown;apply andb_true_iff in Syn;split;[tauto|exact I].
+ exists tag;destruct(negb _);apply andb_true_iff in Syn;tauto.
+ exists(for_callee f);split;[eapply key_callee_checked;eassumption|].
eapply(key_callee_state start s tag kind f args body ls rt C R K);[|exact H].
destruct kind as [[dst [[exc [key h]]|]]|];try exact Syn;apply andb_true_iff in Syn;tauto.
+ pose proof(key_callee_checked s f args body ls rt Code H) as Ch.
exists(for_callee f);split;[exact Ch|destruct(for_callee f);try discriminate Syn;exact I].
+ exists Unknown;exact(conj Syn I).
+ exists Unknown;exact(conj Syn I).
+ exists Unknown;apply andb_true_iff in Syn;split;[tauto|exact I].
+ exists(after_binding tag key f args);destruct(for_callee f);try discriminate Syn;split;[exact Syn|].
exact(checked_nibble_binding s u tag key f args body ls rt val Code K H H0).
Qed.
Theorem reached_short_insertion {F} (start s:state 64 F):code start=guest_table ->
reached Qz15.entry_call start (function_body guestFn__mpt_insert_node)s ->
key_holds InsertEntry s.
Proof.
intros C Site;destruct(installed_keys start _ s C Site) as (tag & Syn & K).
assert(Sound:forall p,check_keys tag p=true ->insertion_signature p=true ->match tag with InsertEntry=>true|_=>false end=true).
{ intros p Q Sig;destruct p;cbn [check_keys] in Q;apply andb_true_iff in Q as [Mark _];rewrite Sig in Mark;exact Mark. }
pose proof(Sound _ Syn body_marked) as Mark;destruct tag;try discriminate Mark;exact K.
Qed.
End Qz701.

Module Qz702.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qzf Qzd Qz2f4 Qzf5 Qz2f3 Qz2fd Qz302 Qzc Qzb Qz119 Qzad Qz105 Qz1e Qz1d0 Qz6f.
Open Scope N_scope.
Import Qz159 Qz9c Qz9d Qz22 Qz2f8 Qz2f7 Qzc7 Qz8e Qzb2.
Local Opaque evaluate.
Definition write_parent_link:=If (Cmp asm.Equal (Var Local(strlit "slot"))(Const(n2w 0)))
(Assign Local(strlit "result")(Var Local(strlit "r")))
(Store(Var Local(strlit "slot"))(Var Local(strlit "r"))):prog 64.
Definition rotate_cursor:=Seq(Assign Local(strlit "node")(Var Local(strlit "next_node")))
(Seq(Assign Local(strlit "slot")(Var Local(strlit "next_slot")))final_level_copy).
Example insertion_tail_shape:insert_tail=Seq write_parent_link rotate_cursor.
Proof. reflexivity. Qed.
Lemma parent_link_write {F} (s t:state 64 F) slot r:
has_word s(strlit "slot")slot ->has_word s(strlit "r")r ->
evaluate(write_parent_link,s)=(None,t) ->
forall a,memory t a=if bool_decide(slot<>n2w 0 /\a=slot) then panSem.Word r else memory s a.
Proof.
intros S R E;unfold write_parent_link in E;pose proof(branch_guard s _ slot (n2w 0) S) as G.
destruct(bool_decide(slot=n2w 0)) eqn:Test.
- apply bool_decide_spec in Test;subst slot;rewrite(take_true _ _ _ _ G) in E.
rewrite(assign_from_word _ _ _ _ _ R E);intro a;destruct(bool_decide _) eqn:A;[apply bool_decide_spec in A;tauto|reflexivity].
- assert(N:slot<>n2w 0) by(intro U;subst;discriminate Test).
rewrite(take_false _ _ _ _ G) in E.
destruct(stored_word s t (Var Local(strlit "slot"))(Var Local(strlit "r")) slot r S R E) as (_ & Hit & Rest);intro a;destruct(bool_decide(slot<>n2w 0 /\ a=slot)) eqn:A.
+ apply bool_decide_spec in A;destruct A as [_ ->];exact Hit.
+ apply Rest;intro Eq;assert(T:bool_decide(slot<>n2w 0 /\ a=slot)=true) by(apply bool_decide_spec;auto);congruence.
Qed.
Lemma rotate_memory {F} (s t:state 64 F):evaluate(rotate_cursor,s)=(None,t) ->memory t=memory s.
Proof.
intro E;destruct(sequence_normal _ _ _ _ E) as (u & A & Tail);destruct(sequence_normal _ _ _ _ Tail) as (v & B & C).
unfold final_level_copy in C;repeat match goal with
|H:evaluate(Assign Local _ _,_)=(None,_)|-_=>rewrite evaluate_eqn in H;cbn [evaluate_body] in H;
destruct(eval _ _) in H;[|discriminate H];destruct(is_valid_value _ _ _ _) in H;[injection H as <-|discriminate H]
end;reflexivity.
Qed.
Theorem insertion_tail_heap {F} (s t:state 64 F) slot r:
has_word s(strlit "slot")slot ->has_word s(strlit "r")r ->
evaluate(insert_tail,s)=(None,t) ->
forall a,memory t a=if bool_decide(slot<>n2w 0 /\ a=slot) then panSem.Word r else memory s a.
Proof.
intros S R E;rewrite insertion_tail_shape in E;destruct(sequence_normal _ _ _ _ E) as (u & A & B).
rewrite(rotate_memory _ _ B);exact(parent_link_write s u slot r S R A).
Qed.
End Qz702.

Module Qz703.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qzf Qzd Qz2f4 Qzf5 Qz2f3 Qz2fd Qz302 Qzc Qzb Qz119 Qzad Qz105 Qz1e Qz1d0 Qz6f.
Open Scope N_scope.
Import Qz159 Qz9c Qz9d Qz22 Qz2f8 Qz2f7 Qzc7 Qz8e Qzb2.
Import asm.
Import Qz2fb Qz702.
Local Opaque evaluate.
Definition child_setup addr delta:prog 64:=
Seq(Assign Local(strlit "r")(Var Local(strlit "node")))
(Seq(Assign Local(strlit "next_node")(panLang.Load One addr))
(Seq(Assign Local(strlit "next_slot")addr)(advance_by delta))).
Definition child_address branch:exp 64:=if branch:bool then
Op Add[Var Local(strlit "node");panLang.Const(n2w 32);Panop Mul[Var Local(strlit "idx");panLang.Const(n2w 8)]]
else Op Add[Var Local(strlit "node");panLang.Const(n2w 48)].
Example checked_child_setups:
extension_matched=child_setup(child_address false)(Var Local(strlit "pl")) /\
branch_descends=child_setup(child_address true)(panLang.Const(n2w 1)).
Proof. split;reflexivity. Qed.
Lemma read_child_pointer {F} (s:state 64 F) addr v:
eval s(panLang.Load One addr)=Some v ->
exists p w,eval s addr=Some(ValWord p) /\memory s p=panSem.Word w /\v=ValWord w.
Proof.
cbn [eval];destruct(eval s addr) as [[[p]| |]|] eqn:A;
destruct(is_wf_shape _ _) eqn:Sh;try discriminate.
cbn [ValWord mem_load mem_load_f];destruct(classical_dec _);[|discriminate].
destruct(memory s p) as [w] eqn:M;intros [= <-];exists p,w;auto.
Qed.
Lemma assigned_value {F} (s t:state 64 F) key e:
evaluate(Assign Local key e,s)=(None,t) ->exists v,eval s e=Some v /\t=set_var key v s.
Proof.
rewrite evaluate_eqn;cbn [evaluate_body];destruct(eval s e) as [v|];[|discriminate];destruct(is_valid_value _ _ _ _);[intros [= <-];eauto|discriminate].
Qed.
Lemma child_address_frame {F} (s:state 64 F) branch v:
eval(set_var(strlit "next_node")v s)(child_address branch)=eval s(child_address branch).
Proof. destruct branch;cbn [child_address eval extra.OPT_MMAP set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity. Qed.
Definition next_child_link {F} (s:state 64 F):=exists slot child,
has_word s(strlit "next_slot")slot /\has_word s(strlit "next_node")child /\memory s slot=panSem.Word child.
Theorem child_setup_link {F} branch delta (s t:state 64 F) node:
has_word s(strlit "node")node ->evaluate(child_setup(child_address branch)delta,s)=(None,t) ->
memory t=memory s /\has_word t(strlit "r")node /\next_child_link t.
Proof.
intros Node E;destruct(sequence_normal _ _ _ _ E) as (u & Save & Body).
destruct(sequence_normal _ _ _ _ Body) as (v & Fetch & Tail).
destruct(sequence_normal _ _ _ _ Tail) as (z & Slot & Advance).
destruct(sequence_normal _ _ _ _ Advance) as (y & Level & Go).
destruct(assigned_value _ _ _ _ Go) as (gv & _ & ->);destruct(assigned_value _ _ _ _ Level) as (lv & _ & ->).
destruct(assigned_value _ _ _ _ Slot) as (sv & Address & ->).
destruct(assigned_value _ _ _ _ Fetch) as (cv & Read & ->).
destruct(read_child_pointer _ _ _ Read) as (p & w & At & M & ->).
rewrite child_address_frame,At in Address;injection Address as <-.
rewrite(assign_from_word _ _ _ _ _ Node Save) in *.
split;[reflexivity|];split.
- unfold has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity.
- exists p,w;unfold has_word;cbn [set_var set_locals locals memory];rewrite !FLOOKUP_UPDATE;auto.
Qed.
End Qz703.

Module Qz704.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qzf Qzd Qz2f4 Qzf5 Qz2f3 Qz2fd Qz302 Qzc Qzb Qz119 Qzad Qz105 Qz1e Qz1d0 Qz6f.
Open Scope N_scope.
Import Qz159 Qz9c Qz9d Qz22 Qz2f8 Qz2f7 Qzc7 Qz8e Qzb2.
Import asm.
Import Qz2fb Qz702.
Local Opaque evaluate.
Import Qz703.
Definition cursor_link {F} (s:state 64 F):=exists slot node,has_word s(strlit "slot")slot /\
has_word s(strlit "node")node /\(slot<>n2w 0 ->memory s slot=panSem.Word node).
Lemma rotate_child {F} (s t:state 64 F) slot child:
has_word s(strlit "next_slot")slot ->has_word s(strlit "next_node")child ->
evaluate(rotate_cursor,s)=(None,t) ->has_word t(strlit "slot")slot /\has_word t(strlit "node")child.
Proof.
intros S N E;destruct(sequence_normal _ _ _ _ E) as (u & A & Tail).
destruct(sequence_normal _ _ _ _ Tail) as (v & B & C).
destruct(assigned_value _ _ _ _ C) as (lv & _ & ->).
rewrite(assign_from_word _ _ _ _ _ N A) in *.
assert(Su:has_word (set_var(strlit "node")(ValWord child)s)(strlit "next_slot")slot) by
(unfold has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact S).
rewrite(assign_from_word _ _ _ _ _ Su B).
unfold has_word;cbn [locals set_var set_locals];rewrite !FLOOKUP_UPDATE;split;reflexivity.
Qed.
End Qz704.

Module Qz705.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzf Qzd Qz2f4 Qzf5 Qz2f3 Qz2fd Qz302 Qzc Qzb Qz119 Qzad Qz105 Qz1e Qz1d0 Qz6f.
Open Scope N_scope.
Import Qz159 Qz9c Qz9d Qz22 Qz2f8 Qz2f7 Qzc7 Qz8e Qzb2.
Import asm.
Import Qz2fb Qz702.
Local Opaque evaluate.
Import Qz703 Qz704 Qz101 Qza1 Qz2f5 Qz8a Qz100.
Definition descent_effect {F} (s t:state 64 F) node:=
inactive(strlit "go")t \/ (memory t=memory s /\has_word t(strlit "r")node /\next_child_link t).
Definition descent_arm {F} p:=forall (s t:state 64 F) node, code s=guest_table ->
has_word s(strlit "node")node ->inactive(strlit "go")s ->evaluate(p,s)=(None,t) ->descent_effect s t node.
Definition descent_temp k:=k<>strlit "node" /\k<>strlit "go" /\k<>strlit "r" /\k<>strlit "next_slot" /\k<>strlit "next_node".
Lemma descent_arm_off {F} p:framed(strlit "go")p=true ->@descent_arm F p.
Proof.
intros Q s t node _ _ Off E;left;unfold inactive,has_word in *;rewrite(framed_sound _ _ Q s t None E I);exact Off.
Qed.
Lemma descent_arm_if {F} g a b:@descent_arm F a ->@descent_arm F b ->@descent_arm F (If g a b).
Proof.
intros A B s t node C N Off E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E.
destruct(eval s g) as [[[w]| |]|];try discriminate E;destruct(negb _) in E;[eapply A|eapply B];eassumption.
Qed.
Lemma descent_scope {F} k v (s z u:state 64 F) node:descent_temp k ->
memory z=memory s ->descent_effect(set_var k v(set_locals(locals s)z))u node ->descent_effect s(leave_local s u k)node.
Proof.
intros (_ & G & R & P & W) M [Off|(Heap & Saved & p & w & Ps & Ws & Cell)].
- left;eapply leave_word;[exact G|exact Off].
- right;split;[exact(eq_trans Heap M)|split;[exact(leave_word _ _ _ _ _ R Saved)|]].
exists p,w;split;[exact(leave_word _ _ _ _ _ P Ps)|split;[exact(leave_word _ _ _ _ _ W Ws)|exact Cell]].
Qed.
Lemma scoped_arm {F} k v p (s z u:state 64 F) node:
descent_temp k ->@descent_arm F p ->code z=guest_table ->memory z=memory s ->
has_word s(strlit "node")node ->inactive(strlit "go")s ->
evaluate(p,set_var k v(set_locals(locals s)z))=(None,u) ->descent_effect s (leave_local s u k) node.
Proof.
intros T P C M N Off E;apply(descent_scope k v s z u node T M);apply(P (set_var k v(set_locals(locals s)z)) u node C);[| |exact E];
destruct T as (D & G & _);unfold inactive,has_word in *;cbn [locals set_var set_locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence.
Qed.
Lemma descent_arm_dec {F} k sh e p:descent_temp k ->@descent_arm F p ->@descent_arm F (Dec k sh e p).
Proof.
intros T B s t node C N Off E;destruct(normal_decl _ _ _ _ _ _ E) as (v & u & _ & Run & ->).
apply(scoped_arm k v p s s u node T B C eq_refl N Off);destruct s;exact Run.
Qed.
Lemma descent_arm_read {F} k sh f args p:descent_temp k ->erase_read_env f=true ->@descent_arm F p ->
@descent_arm F (DecCall k sh f args p).
Proof.
intros T Read B s t node C N Off E;destruct(normal_bind _ _ _ _ _ _ _ E) as (vs & pc & ls & rt & v & z & u & _ & L & Run & Body & ->).
rewrite C in L;pose proof(erase_reads_sound _ Read vs pc ls rt L (set_locals ls(dec_clock s)) z _ C Run) as M.
apply(scoped_arm k v p s z u node T B (eq_trans(evaluate_code_invariant _ _ _ _ Run) C) (f_equal fst M) N Off Body).
Qed.
Theorem active_child_arms {F}:@descent_arm F insert_extension /\@descent_arm F insert_branch.
Proof.
split.
all:repeat first [solve[apply descent_arm_off;reflexivity]|apply descent_arm_if|apply descent_arm_dec;[repeat split;discriminate|]|
apply descent_arm_read;[repeat split;discriminate|vm_compute;reflexivity|]|
solve[intros s t node C N Off E;right;exact(child_setup_link false (Var Local(strlit "pl")) s t node N E)]|
solve[intros s t node C N Off E;right;exact(child_setup_link true (panLang.Const(n2w 1)) s t node N E)]].
Qed.
End Qz705.

Module Qz706.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Qz2f6 Qz2f4 Qz2f3 Qz1d1 Qz8e Qz8a Qz1d0 Qz159 Qz2f5 Qzc Qzb Qz100 Qzf5 Qzf.
Open Scope N_scope.
Import Ast.
Import Qzd Qz99 Qzc7 Qz8e Qz1d5 Qz1d2 Qz1d4 Qz128 Qzb0 Qz17.
Import list.
Import Qz2f9 Qzc4 Qz2f7.
Import Qz2fa Qz2f8 Qz22 Qzb2 Qz96.
Local Opaque evaluate guest_table.
Import Qz2fb Qz9d Qz70.
Import Qz2fc Qzb4 Qz9c Qzcb.
Definition invalidate_site:prog 64:=panLang.Call (Some(None,None))(strlit "node_invalidate")[Var Local(strlit "node")].
Example invalidate_lookup:FLOOKUP guest_table(strlit "node_invalidate")=Some
([(strlit "nd",One)],(function_body guestFn_node_invalidate,One)).
Proof. vm_compute;reflexivity. Qed.
Lemma invalidate_store {F} (s t:state 64 F) node i:
has_word s(strlit "nd")node ->
evaluate(panLang.Store(increment(strlit "nd")(n2w i))(panLang.Const(n2w 0)),s)=(None,t) ->
has_word t(strlit "nd")node /\ forall a,a<>(node+n2w i)%w ->memory t a=memory s a.
Proof.
intros Nd Run;destruct(stored_word s t _ (panLang.Const(n2w 0)) _ (n2w 0) (increment_eval _ _ _ _ Nd) eq_refl Run) as (_ & _ & Keep).
destruct(store_keeps_bindings _ _ _ _ Run) as (L & _);split;[unfold has_word;rewrite L;exact Nd|exact Keep].
Qed.
Theorem invalidate_footprint {F} (s t:state 64 F) node:
code s=guest_table ->has_word s(strlit "node")node ->
evaluate(invalidate_site,s)=(None,t) ->locals t=locals s /\
forall a,a<>(node+n2w 8)%w -> a<>(node+n2w 16)%w -> a<>(node+n2w 24)%w ->memory t a=memory s a.
Proof.
intros Code Node E;destruct(ordinary_call_exit _ _ _ _ _ E I) as (vs & pc & ls & rt & val & u & Args & L & Run & _ & ->).
split;[reflexivity|]. cbn [extra.OPT_MMAP eval] in Args;rewrite Node in Args;injection Args as <-.
unfold lookup_code in L;rewrite Code,invalidate_lookup in L;destruct (_ && _)%bool in L;[injection L as <- <- <-|discriminate].
lazymatch type of Run with evaluate(_,?st)=_=>set(entry:=st) in Run end.
assert(Nd:has_word entry(strlit "nd")node) by(unfold entry,has_word;cbn [set_locals locals ZIP MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
destruct(return_after_store _ _ _ _ _ _ Run) as (x & A & Tail).
destruct(return_after_store _ _ _ _ _ _ Tail) as (y & B & Rest).
destruct(return_after_store _ _ _ _ _ _ Rest) as (z & C & End).
destruct(invalidate_store entry x node 8 Nd A) as (Nx & M1).
destruct(invalidate_store x y node 16 Nx B) as (Ny & M2).
destruct(invalidate_store y z node 24 Ny C) as (_ & M3).
rewrite evaluate_eqn in End;cbn [evaluate_body eval] in End;destruct(_<=?_) in End;[injection End as _ <-|discriminate].
intros a D8 D16 D24;change(memory z a=memory s a);rewrite M3,M2,M1 by assumption;reflexivity.
Qed.
End Qz706.

Module Qz707.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Qz2f6 Qz2f4 Qz2f3 Qz1d1 Qz8e Qz8a Qz1d0 Qz159 Qz2f5 Qzc Qzb Qz100 Qzf5 Qzf.
Open Scope N_scope.
Import Ast.
Import Qzd Qz99 Qzc7 Qz8e Qz1d5 Qz1d2 Qz1d4 Qz128 Qzb0 Qz17.
Import list.
Import Qz2f9 Qzc4 Qz2f7.
Import Qz2fa Qz2f8 Qz22 Qzb2 Qz96.
Local Opaque evaluate guest_table.
Import Qz2fb Qz9d Qz70.
Import Qz2fc Qzb4 Qz9c Qzcb.
Import Qz706.
Definition cache_cell (node a:word 64):Prop:=
a=(node+n2w 8)%w \/ a=(node+n2w 16)%w \/ a=(node+n2w 24)%w.
Lemma cache_store_value {F} (s t:state 64 F) node i:
has_word s(strlit "nd")node ->
evaluate(panLang.Store(increment(strlit "nd")(n2w i))(panLang.Const(n2w 0)),s)=(None,t) ->
forall a,memory t a=if bool_decide(a=(node+n2w i)%w) then panSem.Word(n2w 0) else memory s a.
Proof.
intros Nd E;destruct(stored_word s t _ (panLang.Const(n2w 0)) _ (n2w 0) (increment_eval _ _ _ _ Nd) eq_refl E) as (_ & Hit & Miss).
intro a;destruct(bool_decide(a=(node+n2w i)%w)) eqn:K;[apply bool_decide_spec in K;subst;exact Hit|].
apply Miss;intro Eq;subst a;assert(B:bool_decide((node+n2w i)%w=(node+n2w i)%w)=true) by(apply bool_decide_spec;reflexivity);congruence.
Qed.
Theorem invalidate_cache_value {F} (s t:state 64 F) node:
code s=guest_table ->has_word s(strlit "node")node ->evaluate(invalidate_site,s)=(None,t) ->
forall a,memory t a=if bool_decide(cache_cell node a) then panSem.Word(n2w 0) else memory s a.
Proof.
intros Code Node E;destruct(ordinary_call_exit _ _ _ _ _ E I) as (vs & pc & ls & rt & val & u & Args & L & Run & _ & ->).
cbn [extra.OPT_MMAP eval] in Args;rewrite Node in Args;injection Args as <-.
unfold lookup_code in L;rewrite Code,invalidate_lookup in L;destruct (_ && _)%bool in L;[injection L as <- <- <-|discriminate].
lazymatch type of Run with evaluate(_,?st)=_=>set(entry:=st) in Run end.
assert(Nd:has_word entry(strlit "nd")node) by(unfold entry,has_word;cbn [set_locals locals ZIP MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
destruct(return_after_store _ _ _ _ _ _ Run) as (x & A & Tail).
destruct(return_after_store _ _ _ _ _ _ Tail) as (y & B & Rest).
destruct(return_after_store _ _ _ _ _ _ Rest) as (z & C & End).
destruct(invalidate_store entry x node 8 Nd A) as (Nx & M1).
destruct(invalidate_store x y node 16 Nx B) as (Ny & M2).
destruct(invalidate_store y z node 24 Ny C) as (_ & M3).
rewrite evaluate_eqn in End;cbn [evaluate_body eval] in End;destruct(_<=?_) in End;[injection End as _ <-|discriminate].
intro a;change(memory z a=if bool_decide(cache_cell node a) then panSem.Word(n2w 0) else memory s a);rewrite(cache_store_value y z node 24 Ny C a),(cache_store_value x y node 16 Nx B a),(cache_store_value entry x node 8 Nd A a).
unfold cache_cell;repeat match goal with |-context[if bool_decide ?P then _ else _]=>destruct(bool_decide P) eqn:? end;
try reflexivity;repeat match goal with H:bool_decide _=true|-_=>apply bool_decide_spec in H end;
repeat match goal with H:bool_decide ?P=false|-_=>assert(~P) by(intro V;apply (proj2(bool_decide_spec _)) in V;congruence);clear H end;tauto.
Qed.
End Qz707.

Module Qz708.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzf Qzd Qz2f4 Qzf5 Qz2f3 Qz2fd Qz302 Qzc Qzb Qz119 Qzad Qz105 Qz1e Qz1d0 Qz6f.
Open Scope N_scope.
Import Qz159 Qz9c Qz9d Qz22 Qz2f8 Qz2f7 Qzc7 Qz8e Qzb2.
Import asm.
Import Qz2fb Qz702.
Local Opaque evaluate.
Import Qz703 Qz704 Qz101 Qza1 Qz2f5 Qz8a Qz100.
Import Qz705 Qz707 Qz706 Qzcc.
Definition choice_cache_effect {F} (s t:state 64 F) node:=inactive(strlit "go")t \/
((forall a,memory t a=if bool_decide(cache_cell node a) then panSem.Word(n2w 0) else memory s a) /\
has_word t(strlit "r")node /\next_child_link t).
Theorem active_choice_cache {F} (s t:state 64 F) node:
code s=guest_table ->has_word s(strlit "node")node ->inactive(strlit "go")s ->
evaluate(insert_choice,s)=(None,t) ->choice_cache_effect s t node.
Proof.
intros Code N Off E;let p:=eval hnf in insert_choice in change(evaluate(p,s)=(None,t)) in E.
pose proof(branch_guard s _ node (n2w 0) N) as Guard;destruct(bool_decide(node=n2w 0)) eqn:Null.
- rewrite(take_true _ _ _ _ Guard) in E;left;unfold inactive,has_word in *;
lazymatch type of E with evaluate(?cmd,s)=_=>rewrite(framed_sound (strlit "go") cmd eq_refl s t None E I) end;exact Off.
- rewrite(take_false _ _ _ _ Guard) in E;destruct(normal_decl _ _ _ _ _ _ E) as (val & fin & _ & Run & ->).
set(entry:=set_var(strlit "k")val s) in *;destruct(sequence_normal _ _ _ _ Run) as (u & Check & Tail).
pose proof(mpt_fail_guard _ _ entry u Code Check) as ->;destruct(sequence_normal _ _ _ _ Tail) as (z & Inval & Choose).
assert(En:has_word entry(strlit "node")node) by(unfold entry,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact N).
destruct(invalidate_footprint entry z node Code En Inval) as [Loc _].
assert(Nz:has_word z(strlit "node")node) by(unfold has_word;rewrite Loc;exact En).
assert(Offz:inactive(strlit "go")z) by(unfold inactive,has_word;rewrite Loc;unfold entry;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Off).
assert(Arm:descent_effect z fin node).
{ lazymatch type of Choose with evaluate(?cmd,z)=_=>assert(B:@descent_arm F cmd) end.
{ apply descent_arm_if;[apply descent_arm_off;reflexivity|apply descent_arm_if;[exact(proj1 active_child_arms)|exact(proj2 active_child_arms)]]. }
exact(B z fin node (eq_trans(evaluate_code_invariant _ _ _ _ Inval) Code) Nz Offz Choose). }
destruct Arm as [Stop|(Mem & R & p & w & P & W & Cell)].
+ left;eapply leave_word;[discriminate|exact Stop].
+ right;split.
* intro a;change(memory fin a=if bool_decide(cache_cell node a) then panSem.Word(n2w 0) else memory s a);rewrite Mem;exact(invalidate_cache_value entry z node Code En Inval a).
* split;[eapply leave_word;[discriminate|exact R]|exists p,w;split;[eapply leave_word;[discriminate|exact P]|split;[eapply leave_word;[discriminate|exact W]|exact Cell]]].
Qed.
End Qz708.

Module Qz709.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qzf Qzd Qz2f4 Qzf5 Qz2f3 Qz2fd Qz302 Qzc Qzb Qz119 Qzad Qz105 Qz1e Qz1d0 Qz6f.
Open Scope N_scope.
Import Qz159 Qz9c Qz9d Qz22 Qz2f8 Qz2f7 Qzc7 Qz8e Qzb2.
Import asm.
Import Qz2fb Qz702.
Local Opaque evaluate.
Import Qz703.
Import Qz704 Qz707 Qz706.
Definition cursor_or_empty {F} (s:state 64 F):=cursor_link s \/ has_word s(strlit "node")(n2w 0).
Definition repaired_cache (slot node a:word 64):=cache_cell node a /\ ~(slot<>n2w 0 /\ a=slot).
Lemma cache_repair_tail {F} (s v t:state 64 F) node slot:
(slot<>n2w 0 ->memory s slot=panSem.Word node) ->
(forall a,memory v a=if bool_decide(cache_cell node a) then panSem.Word(n2w 0) else memory s a) ->
has_word v(strlit "slot")slot ->has_word v(strlit "r")node ->next_child_link v ->
evaluate(insert_tail,v)=(None,t) ->
cursor_or_empty t /\ forall a,memory t a=if bool_decide(repaired_cache slot node a) then panSem.Word(n2w 0) else memory s a.
Proof.
intros Link Cached S R (p & child & Ps & Cs & Read) Tail.
pose proof(insertion_tail_heap v t slot node S R Tail) as Write.
assert(Final:forall a,memory t a=if bool_decide(repaired_cache slot node a) then panSem.Word(n2w 0) else memory s a).
{ intro a;rewrite Write,Cached;unfold repaired_cache.
destruct(bool_decide(slot<>n2w 0 /\a=slot)) eqn:Hit;destruct(bool_decide(cache_cell node a)) eqn:Cache;
destruct(bool_decide(cache_cell node a /\ ~(slot<>n2w 0 /\ a=slot))) eqn:Both;try reflexivity;
repeat match goal with H:bool_decide _=true|-_=>apply bool_decide_spec in H end;
repeat match goal with H:bool_decide ?P=false|-_=>assert(~P) by(intro V;apply (proj2(bool_decide_spec _)) in V;congruence);clear H end;
try tauto;destruct Hit as [N ->];symmetry;apply Link,N. }
split;[|exact Final].
rewrite insertion_tail_shape in Tail;destruct(sequence_normal _ _ _ _ Tail) as (u & Parent & Rotate).
assert(U:has_word u(strlit "next_slot")p /\has_word u(strlit "next_node")child).
{ unfold has_word;rewrite(framed_sound (strlit "next_slot")write_parent_link eq_refl v u None Parent I),(framed_sound (strlit "next_node")write_parent_link eq_refl v u None Parent I);auto. }
destruct(rotate_child u t p child (proj1 U)(proj2 U) Rotate) as [P C].
destruct(decide(child=n2w 0)) as [->|Nonzero];[right;exact C|left].
exists p,child;split;[exact P|split;[exact C|intros Nz]].
rewrite(Cached p) in Read;destruct(bool_decide(cache_cell node p)) eqn:Cl;[injection Read as <-;contradiction|].
rewrite Final;destruct(bool_decide(repaired_cache slot node p)) eqn:H;[|exact Read].
apply bool_decide_spec in H as [H _];apply (proj2(bool_decide_spec _)) in H;congruence.
Qed.
End Qz709.

Module Qz70a.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzf Qzd Qz2f4 Qzf5 Qz2f3 Qz2fd Qz302 Qzc Qzb Qz119 Qzad Qz105 Qz1e Qz1d0 Qz6f.
Open Scope N_scope.
Import Qz159 Qz9c Qz9d Qz22 Qz2f8 Qz2f7 Qzc7 Qz8e Qzb2.
Import asm.
Import Qz2fb Qz702.
Local Opaque evaluate.
Import Qz703 Qz704 Qz101 Qza1 Qz2f5 Qz8a Qz100.
Import Qz705 Qz707 Qz706 Qzcc.
Import Qz708 Qz709.
Definition row_cache_effect {F} (s t:state 64 F):=inactive(strlit "go")t \/
(cursor_or_empty t /\exists node slot,has_word s(strlit "node")node /\has_word s(strlit "slot")slot /\
forall a,memory t a=if bool_decide(repaired_cache slot node a) then panSem.Word(n2w 0) else memory s a).
Definition cache_row {F} p:=forall (s t:state 64 F),code s=guest_table ->cursor_or_empty s ->
evaluate(p,s)=(None,t) ->row_cache_effect s t.
Definition cursor_temp k:=k<>strlit "node" /\k<>strlit "slot" /\k<>strlit "go".
Lemma decl_cursor {F} k val (s:state 64 F):cursor_temp k ->cursor_or_empty s ->cursor_or_empty(set_var k val s).
Proof.
intros(Dn & Ds & Dg) [(slot & node & S & N & Old)|Z];[left;exists slot,node|right];unfold has_word in *;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;repeat destruct(decide _);intuition congruence.
Qed.
Lemma leave_cursor {F} k (s t:state 64 F):cursor_temp k ->cursor_or_empty t ->cursor_or_empty(leave_local s t k).
Proof.
intros(Dn & Ds & _) [(slot & node & S & N & Old)|Z];[left;exists slot,node;split;[eapply leave_word;eassumption|split;[eapply leave_word;eassumption|exact Old]]|right;eapply leave_word;eassumption].
Qed.
Lemma cache_row_decl {F} k sh e p:cursor_temp k ->@cache_row F p ->@cache_row F(Dec k sh e p).
Proof.
intros Temp B s t C Cur E;destruct(normal_decl _ _ _ _ _ _ E) as (v & z & _ & Body & ->).
destruct(B (set_var k v s) z C (decl_cursor k v s Temp Cur) Body) as [Off|(Link & node & slot & N & S & Data)].
- left;eapply leave_word;[exact(proj2(proj2 Temp))|exact Off].
- right;split;[exact(leave_cursor k s z Temp Link)|exists node,slot].
destruct Temp as (Dn & Ds & _);unfold has_word in *;cbn [set_var set_locals locals] in N,S;rewrite FLOOKUP_UPDATE in N,S;repeat destruct(decide _) in *;intuition congruence.
Qed.
Lemma null_choice_stops {F} (s t:state 64 F):has_word s(strlit "node")(n2w 0) ->inactive(strlit "go")s ->
evaluate(insert_choice,s)=(None,t) ->inactive(strlit "go")t.
Proof.
intros N Off E;let p:=eval hnf in insert_choice in change(evaluate(p,s)=(None,t)) in E.
rewrite(take_true _ _ _ s (branch_guard s _ _ (n2w 0) N)) in E.
unfold inactive,has_word in *;lazymatch type of E with evaluate(?p,s)=_=>rewrite(framed_sound (strlit "go") p eq_refl s t None E I) end;exact Off.
Qed.
Theorem insert_row_cache {F}:@cache_row F insert_row.
Proof.
repeat(apply cache_row_decl;[repeat split;discriminate|]).
intros s t C Cur E;destruct(sequence_normal _ _ _ _ E) as (u & Reset & Rest).
destruct(sequence_normal _ _ _ _ Rest) as (v & Choice & Tail).
destruct(assigned_value _ _ _ _ Reset) as (zero & [= <-] & ->).
set(entry:=set_var(strlit "go")(ValWord(n2w 0))s) in *.
assert(Off:inactive(strlit "go")entry) by(unfold inactive,has_word,entry;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Stop:inactive(strlit "go")v ->row_cache_effect s t).
{ intro V;left;unfold inactive,has_word;rewrite(framed_sound (strlit "go")insert_tail eq_refl v t None Tail I);exact V. }
destruct Cur as [(slot & node & S & N & Old)|Z].
- assert(Nu:has_word entry(strlit "node")node) by(unfold entry,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact N).
destruct(active_choice_cache entry v node C Nu Off Choice) as [Done|(Mem & R & Child)];[apply Stop,Done|].
assert(Sv:has_word v(strlit "slot")slot).
{ unfold has_word;rewrite(framed_sound (strlit "slot")insert_choice eq_refl entry v None Choice I);unfold entry;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact S. }
destruct(cache_repair_tail s v t node slot Old Mem Sv R Child Tail) as [Link Data].
right;split;[exact Link|exists node,slot;auto].
- apply Stop;apply(null_choice_stops entry v);[unfold has_word,entry;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Z|exact Off|exact Choice].
Qed.
End Qz70a.

Module Qz70b.
Import Base Classical.
Import words.
Import lemmas.
Import panSem.
Import Qz3c6.
Open Scope N_scope.
Definition clears_only (m n:word_heap):=forall a,n a=m a \/ n a=Word(n2w 0).
Definition occupied (m:word_heap)(a:word 64):N:=if bool_decide(m a=Word(n2w 0)) then 0 else 1.
Lemma zero_word_decided:bool_decide(Word(n2w 0:word 64)=Word(n2w 0))=true.
Proof. apply bool_decide_spec;reflexivity. Qed.
Lemma occupied_le m n a:clears_only m n ->occupied n a<=occupied m a.
Proof.
intros H;unfold occupied;destruct(H a) as [->|Z];[reflexivity|rewrite Z,zero_word_decided;apply N.le_0_l].
Qed.
Lemma occupied_drop m n a:clears_only m n ->n a<>m a ->occupied n a<occupied m a.
Proof.
intros H Diff;destruct(H a) as [Eq|Z];[contradiction|].
unfold occupied;rewrite Z,zero_word_decided;destruct(bool_decide(m a=Word(n2w 0))) eqn:E.
- apply bool_decide_spec in E;congruence.
- reflexivity.
Qed.
Fixpoint occupied_prefix (size:nat)(m:word_heap):N:=match size with
|O=>0|S k=>occupied_prefix k m+occupied m(n2w(N.of_nat k)) end.
Lemma prefix_cap k m:occupied_prefix k m<=N.of_nat k.
Proof.
induction k;[reflexivity|];cbn [occupied_prefix];rewrite Nat2N.inj_succ;unfold occupied;destruct(bool_decide _);lia.
Qed.
Lemma prefix_mono k m n:clears_only m n ->occupied_prefix k n<=occupied_prefix k m.
Proof.
intros H;induction k;[reflexivity|];cbn [occupied_prefix];apply N.add_le_mono;[exact IHk|apply occupied_le,H].
Qed.
Lemma prefix_drop k m n:clears_only m n ->forall i,(i<k)%nat ->
n(n2w(N.of_nat i))<>m(n2w(N.of_nat i)) ->occupied_prefix k n<occupied_prefix k m.
Proof.
intros H;induction k as [|k IH];intros i Bound Diff;[lia|];cbn [occupied_prefix].
destruct(Nat.eq_dec i k) as [->|Ne].
- pose proof(prefix_mono k m n H);pose proof(occupied_drop m n _ H Diff);lia.
- specialize(IH i ltac:(lia) Diff);pose proof(occupied_le m n (n2w(N.of_nat k)) H);lia.
Qed.
Definition occupied_heap:=occupied_prefix(N.to_nat(dimword 64)).


Lemma nat_projection_lt a b:a<b ->(N.to_nat a<N.to_nat b)%nat.
Proof. lia. Qed.
End Qz70b.

Module Qz70c.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzf Qzd Qz2f4 Qzf5 Qz2f3 Qz2fd Qz302 Qzc Qzb Qz119 Qzad Qz105 Qz1e Qz1d0 Qz6f.
Open Scope N_scope.
Import Qz159 Qz9c Qz9d Qz22 Qz2f8 Qz2f7 Qzc7 Qz8e Qzb2.
Import asm.
Import Qz2fb Qz702.
Local Opaque evaluate.
Import Qz703 Qz704 Qz101 Qza1 Qz2f5 Qz8a Qz100.
Import Qz705 Qz707 Qz706 Qzcc.
Import Qz708 Qz709.
Import Qz70a Qz70b.


Local Opaque occupied_heap.
Definition changed_heap {F} (s t:state 64 F):=exists a,memory t a<>memory s a.
Theorem continuing_row_heap {F} (s t:state 64 F):
code s=guest_table ->cursor_or_empty s ->evaluate(insert_row,dec_clock s)=(None,t) ->
~inactive(strlit "go")t ->cursor_or_empty t /\clears_only(memory s)(memory t).
Proof.
intros Code Link E Active;destruct(insert_row_cache (dec_clock s) t Code Link E) as [Stop|(Next & node & slot & _ & _ & Foot)].
- contradiction.
- split;[exact Next|];intro a;rewrite Foot;destruct(bool_decide(repaired_cache slot node a));auto.
Qed.
Inductive continuing_insert_prefix {F} (s:state 64 F):state 64 F->N->Prop:=
| here_insert_prefix:continuing_insert_prefix s s 0
| extend_insert_prefix u t k:continuing_insert_prefix s u k ->
evaluate(insert_row,dec_clock u)=(None,t) ->~inactive(strlit "go")t ->
continuing_insert_prefix s t (k+if bool_decide(changed_heap u t) then 1 else 0).
End Qz70c.

Module Qz70d.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qzf Qzd Qz2f4 Qzf5 Qz2f3 Qz2fd Qz302 Qzc Qzb Qz119 Qzad Qz105 Qz1e Qz1d0 Qz6f.
Open Scope N_scope.
Import Qz159 Qz9c Qz9d Qz22 Qz2f8 Qz2f7 Qzc7 Qz8e Qzb2.
Import asm.
Import Qz2fb Qz702.
Local Opaque evaluate.
Import Qz3eb.
Definition changing_slots:=map strlit ["node";"slot";"level";"result";"go"].
Definition words_in {F} names (s:state 64 F):=forall key,List.In key names ->exists w,has_word s key w.
Fixpoint encode_slots {F} names (s:state 64 F):N:=match names with
|[]=>0|key::tail=>ordered_index w2n s key+dimword 64*encode_slots tail s end.
Definition bank_size (names:list mlstring):=dimword 64^N.of_nat(List.length names).
Lemma slot_bank_bound {F} names (s:state 64 F):encode_slots names s<bank_size names.
Proof.
unfold bank_size;induction names as [|a xs IH];[reflexivity|];cbn [List.length encode_slots];rewrite Nat2N.inj_succ,N.pow_succ_r'.
assert(B:ordered_index w2n s a<dimword 64).
{ unfold ordered_index;destruct(FLOOKUP(locals s)a) as [[[w]| |]|];try reflexivity;apply w2n_lt. }
change(dimword 64) with 18446744073709551616 in *;lia.
Qed.
Lemma bank_injection {F} names (s t:state 64 F):
words_in names s ->words_in names t ->encode_slots names s=encode_slots names t ->
forall k,List.In k names ->FLOOKUP(locals s)k=FLOOKUP(locals t)k.
Proof.
induction names as [|a xs IH];intros S T E k M;[inversion M|].
destruct(S a (or_introl eq_refl)) as (v & V);destruct(T a (or_introl eq_refl)) as (w & W).
cbn [encode_slots] in E;rewrite(ordered_index_word _ _ _ _ V),(ordered_index_word _ _ _ _ W) in E.
assert(C:encode_slots xs s=encode_slots xs t /\w2n v=w2n w).
{ pose proof(w2n_lt v);pose proof(w2n_lt w);change(dimword 64) with 18446744073709551616 in *;lia. }
destruct C as [Tail Word];destruct M as [<-|Inside].
- unfold has_word in V,W;rewrite V,W;apply(f_equal (@n2w 64)) in Word;rewrite !n2w_w2n in Word;congruence.
- eapply IH;[intros y Y;exact(S y(or_intror Y))|intros y Y;exact(T y(or_intror Y))|exact Tail|exact Inside].
Qed.
Lemma row_keeps_scalar_slots {F} names (s t:state 64 F):
words_in names s ->evaluate(insert_row,s)=(None,t) ->words_in names t.
Proof.
intros B E k H;destruct(B k H) as (w & W).
pose proof(shape_checked_sound k insert_row eq_refl s t None E I) as Sh.
unfold slot_shape in Sh;unfold has_word in *;rewrite W in Sh.
destruct(FLOOKUP(locals t)k) as [[[v]| |]|];try discriminate Sh;exists v;reflexivity.
Qed.
End Qz70d.

Module Qz70e.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzf Qzd Qz2f4 Qzf5 Qz2f3 Qz2fd Qz302 Qzc Qzb Qz119 Qzad Qz105 Qz1e Qz1d0 Qz6f.
Open Scope N_scope.
Import Qz159 Qz9c Qz9d Qz22 Qz2f8 Qz2f7 Qzc7 Qz8e Qzb2.
Import asm.
Import Qz2fb Qz702.
Local Opaque evaluate.
Import Qz3eb.
Import Qz70d Qzb0 Qz8a Qz2f5.
Definition writable (names:list mlstring) k:=existsb(fun x=>bool_decide(k=x))names.
Fixpoint writes_locals names (p:prog 64):bool:=match p with
|Dec k _ _ b|DecCall k _ _ _ b=>writes_locals(k::names)b
|Seq a b|If _ a b=>writes_locals names a && writes_locals names b
|Assign Local k _|panLang.Call(Some(Some(Local,k),None)) _ _=>writable names k
|panLang.Call(Some(None,None)) _ _|panLang.Store _ _|panLang.Skip|panLang.Return _=>true
|_=>false end.
Definition same_outside {F} names (s t:state 64 F):=forall k,~List.In k names ->
FLOOKUP(locals t)k=FLOOKUP(locals s)k.
Lemma outside_bind {F} names key (s z u:state 64 F) v:
same_outside(key::names)(set_var key v(set_locals(locals s)z))u ->
same_outside names s(leave_local s u key).
Proof.
intros H k D;destruct(decide(k=key)) as [->|Dif].
- unfold leave_local;cbn [set_locals locals];rewrite FLOOKUP_pan_res_var_thm;destruct(decide _);congruence.
- rewrite(leave_other_local s u key k ltac:(congruence)),H by (cbn;intuition congruence).
cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence.
Qed.
Lemma writable_distinct names k key:writable names key=true ->~List.In k names ->k<>key.
Proof.
intros H D ->;apply existsb_exists in H as (v & Inside & Eq);apply bool_decide_spec in Eq;congruence.
Qed.
Theorem writes_locals_sound {F} p:forall names,writes_locals names p=true ->forall (s t:state 64 F),
evaluate(p,s)=(None,t) ->same_outside names s t.
Proof.
induction p;intros names Q st fin E;cbn [writes_locals] in Q;try discriminate Q.
all:try solve[intros k D;lazymatch type of E with evaluate(?cmd,?initial)=(None,?last)=>exact(framed_sound k cmd eq_refl initial last None E I) end].
- destruct(normal_decl _ _ _ _ _ _ E) as(v & u & _ & Run & ->).
eapply(outside_bind names m st st u v);destruct st;exact(IHp _ Q _ _ Run).
- destruct v;try discriminate Q;intros k D;refine(framed_sound k (Assign Local m e) _ st fin None E I).
cbn [framed];apply Bool.negb_true_iff;destruct(bool_decide(k=m)) eqn:Eq;[|reflexivity].
apply bool_decide_spec in Eq;exfalso;exact(writable_distinct names k m Q D Eq).
- destruct(sequence_normal _ _ _ _ E) as(u & A & B);apply andb_true_iff in Q as [Qa Qb].
intros k D;rewrite(IHp2 _ Qb u fin B k D);apply(IHp1 _ Qa st u A k D).
- apply andb_true_iff in Q as [Qa Qb];rewrite evaluate_eqn in E;cbn [evaluate_body] in E.
destruct(eval st e) as [[[w]| |]|];try discriminate E;destruct(negb _) in E;[eapply IHp1|eapply IHp2];eassumption.
- destruct o as [[[[kind key]|][handler|]]|];try destruct kind;try discriminate Q.
all:intros k D;lazymatch type of E with evaluate(?cmd,?a)=(None,?b)=>refine(framed_sound k cmd _ a b None E I) end;cbn [framed];try reflexivity.
apply Bool.negb_true_iff;destruct(bool_decide(k=key)) eqn:Eq;[|reflexivity].
apply bool_decide_spec in Eq;exfalso;exact(writable_distinct names k key Q D Eq).
- destruct(normal_bind _ _ _ _ _ _ _ E) as (vs & b & ls & rt & val & z & u & _ & _ & _ & Run & ->).
exact(outside_bind names m st z u val (IHp _ Q _ _ Run)).
Qed.
Example row_writes_checked:writes_locals changing_slots insert_row=true.
Proof. reflexivity. Qed.
Lemma row_outside_slots {F} (s t:state 64 F):evaluate(insert_row,s)=(None,t) ->same_outside changing_slots s t.
Proof. apply(writes_locals_sound insert_row changing_slots row_writes_checked). Qed.
End Qz70e.

Module Qz70f.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzf Qzd Qz2f4 Qzf5 Qz2f3 Qz2fd Qz302 Qzc Qzb Qz119 Qzad Qz105 Qz1e Qz1d0 Qz6f.
Open Scope N_scope.
Import Qz159 Qz9c Qz9d Qz22 Qz2f8 Qz2f7 Qzc7 Qz8e Qzb2.
Import asm.
Import Qz2fb Qz702.
Local Opaque evaluate.
Import Qz703 Qz704 Qz2f5 Qz8a Qz100.
Import Qz705 Qz707 Qz706 Qzcc.
Import Qz708 Qz709.
Import Qzc4 Qza0 Qza1 Qza2 Qz101 Qzed.
Definition forget_heap {F} (s:state 64 F):=set_memory(fun _=>panSem.Word(n2w 0))s.
Definition insertion_ambient {F} (s:state 64 F):=forget_heap(Qza0.state_frame s).
Definition quiet_normal {F} p:=forall (s t:state 64 F),code s=guest_table ->evaluate(p,s)=(None,t) ->
insertion_ambient t=insertion_ambient s.
Local Opaque guest_table.
Definition min_only f:=bool_decide(f=strlit "min").
Lemma read_body_ambient {F} allow f ps p sh:
@observed_env F _ (@forget_heap F) allow ->FLOOKUP guest_table f=Some(ps,(p,sh)) ->
Qza1.read_only allow p=true ->@observed_call F _ (@forget_heap F) f.
Proof.
intros Env D Q vs b ls rt L;unfold lookup_code in L;rewrite D in L.
lazymatch type of L with (if ?ok then _ else _)=_=>destruct ok in L end;[|discriminate L].
injection L as <- _ _;exact(read_only_observation (@forget_heap F) allow Env p Q).
Qed.
Lemma min_ambient_env {F}:@observed_env F _ (@forget_heap F) min_only.
Proof.
intros f H;apply bool_decide_spec in H;subst f.
refine(read_body_ambient no_reads _ [(strlit "a",One);(strlit "b",One)] (function_body guestFn_min) One _ _ _).
- intros name X;discriminate X.
- vm_compute;reflexivity.
- reflexivity.
Qed.
Lemma prefix_ambient {F}:@observed_call F _ (@forget_heap F)(strlit "common_prefix_length").
Proof.
refine(read_body_ambient min_only _ [(strlit "a",One);(strlit "al",One);(strlit "b",One);(strlit "bl",One)] (function_body guestFn_common_prefix_length) One min_ambient_env _ _).
- vm_compute;reflexivity.
- reflexivity.
Qed.
Lemma readonly_quiet {F} p:Qza1.read_only no_reads p=true ->@quiet_normal F p.
Proof. intros Q s t Code E;exact(read_only_observation (@forget_heap F) no_reads (fun _ X=>False_rect _ (Bool.diff_false_true X)) _ Q s t None Code E). Qed.
Lemma quiet_store {F} a b:@quiet_normal F (panLang.Store a b).
Proof.
intros s t _ E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E.
destruct(eval s a) as [[[p]| |]|],(eval s b) as [v|];try discriminate E.
destruct(mem_stores _ _ _ _) in E;[injection E as <-;reflexivity|discriminate E].
Qed.
Lemma quiet_seq {F} p q:@quiet_normal F p ->@quiet_normal F q ->@quiet_normal F(Seq p q).
Proof.
intros P Q s t C E;destruct(sequence_normal _ _ _ _ E) as (u & A & B).
exact(eq_trans(Q u t (eq_trans(evaluate_code_invariant _ _ _ _ A)C) B)(P s u C A)).
Qed.
Lemma quiet_if {F} g p q:@quiet_normal F p ->@quiet_normal F q ->@quiet_normal F(If g p q).
Proof.
intros P Q s t C E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E;destruct(eval s g) as [[[w]| |]|];try discriminate E.
destruct(negb _) in E;[exact(P s t C E)|exact(Q s t C E)].
Qed.
Lemma quiet_invalidate {F}:@quiet_normal F invalidate_site.
Proof.
intros s t Code E;destruct(ordinary_call_exit _ _ _ _ _ E I) as (vs & b & ls & rt & val & u & _ & Look & Run & _ & ->).
unfold lookup_code in Look;rewrite Code,invalidate_lookup in Look.
lazymatch type of Look with (if ?ok then _ else _)=_=>destruct ok in Look end;[|discriminate Look].
injection Look as <- _ _;destruct(return_after_store _ _ _ _ _ _ Run) as (x & A & Tail).
destruct(return_after_store _ _ _ _ _ _ Tail) as (y & B & Rest).
destruct(return_after_store _ _ _ _ _ _ Rest) as (z & C & End).
rewrite evaluate_eqn in End;cbn [evaluate_body eval] in End;destruct(_<=?_) in End;[injection End as _ <-|discriminate End].
change(insertion_ambient z=insertion_ambient s).
rewrite(quiet_store _ _ y z (eq_trans(evaluate_code_invariant _ _ _ _ B)(eq_trans(evaluate_code_invariant _ _ _ _ A)Code)) C).
rewrite(quiet_store _ _ x y (eq_trans(evaluate_code_invariant _ _ _ _ A)Code) B).
exact(quiet_store _ _ (set_locals ls(dec_clock s)) x Code A).
Qed.
End Qz70f.

Module Qz710.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzf Qzd Qz2f4 Qzf5 Qz2f3 Qz2fd Qz302 Qzc Qzb Qz119 Qzad Qz105 Qz1e Qz1d0 Qz6f.
Open Scope N_scope.
Import Qz159 Qz9c Qz9d Qz22 Qz2f8 Qz2f7 Qzc7 Qz8e Qzb2.
Import asm.
Import Qz2fb Qz702.
Local Opaque evaluate.
Import Qz703 Qz704 Qz2f5 Qz8a Qz100.
Import Qz705 Qz707 Qz706 Qzcc.
Import Qz708 Qz709.
Import Qzc4 Qza0 Qza1 Qza2 Qz101 Qzed.
Import Qz70f.
Local Opaque guest_table evaluate.
Definition live_ambient {F} p:=forall (s t:state 64 F),code s=guest_table ->inactive(strlit "go")s ->
evaluate(p,s)=(None,t) ->inactive(strlit "go")t \/insertion_ambient t=insertion_ambient s.
Lemma quiet_live {F} p:@quiet_normal F p ->@live_ambient F p.
Proof. intros Q s t C _ E;right;exact(Q s t C E). Qed.
Lemma frozen_live {F} p:framed(strlit "go")p=true ->@live_ambient F p.
Proof. intros Q s t C Off E;left;unfold inactive,has_word in *;rewrite(framed_sound _ _ Q s t None E I);exact Off. Qed.
Lemma if_live {F} g p q:@live_ambient F p ->@live_ambient F q ->@live_ambient F(If g p q).
Proof.
intros P Q s t C Off E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E;destruct(eval s g) as [[[w]| |]|];try discriminate E.
destruct(negb _) in E;[exact(P s t C Off E)|exact(Q s t C Off E)].
Qed.
Lemma prefix_live {F} p q:framed(strlit "go")p=true ->@quiet_normal F p ->@live_ambient F q ->@live_ambient F(Seq p q).
Proof.
intros G P Q s t C Off E;destruct(sequence_normal _ _ _ _ E) as (u & A & B).
assert(U:inactive(strlit "go")u) by(unfold inactive,has_word;rewrite(framed_sound _ _ G s u None A I);exact Off).
destruct(Q u t (eq_trans(evaluate_code_invariant _ _ _ _ A) C) U B) as [Stop|Same];[auto|right;exact(eq_trans Same(P s u C A))].
Qed.
Lemma dec_live {F} k sh e p:k<>strlit "go" ->@live_ambient F p ->@live_ambient F(Dec k sh e p).
Proof.
intros D P s t C Off E;destruct(normal_decl _ _ _ _ _ _ E) as (v & u & _ & Run & ->).
assert(U:inactive(strlit "go")(set_var k v s)) by(unfold inactive,has_word in *;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence).
destruct(P (set_var k v s) u C U Run) as [Stop|Same];[left;eapply leave_word;eassumption|right;exact Same].
Qed.
Lemma prefix_call_live {F} k sh f args p:k<>strlit "go" ->@observed_call F _ (@forget_heap F) f ->
@live_ambient F p ->@live_ambient F(DecCall k sh f args p).
Proof.
intros D Read P s t C Off E;destruct(normal_bind _ _ _ _ _ _ _ E) as (vs & pc & ls & rt & v & z & u & _ & Look & Run & Body & ->).
rewrite C in Look;pose proof(Read vs pc ls rt Look (set_locals ls(dec_clock s)) z _ C Run) as Same.
set(entry:=set_var k v(set_locals(locals s)z)) in *.
assert(U:inactive(strlit "go")entry) by(unfold inactive,has_word,entry in *;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence).
destruct(P entry u (eq_trans(evaluate_code_invariant _ _ _ _ Run) C) U Body) as [Z|Pass].
- left;eapply leave_word;eassumption.
- right;exact(eq_trans Pass Same).
Qed.
Lemma quiet_fail_guard {F} g args:@quiet_normal F (If g (panLang.Call(Some(None,None))(strlit "mpt_fail")args) panLang.Skip).
Proof. intros s t C E;rewrite(mpt_fail_guard g args s t C E);reflexivity. Qed.
Theorem choice_live {F}:@live_ambient F insert_choice.
Proof.
repeat first [solve[apply frozen_live;reflexivity]|solve[apply quiet_live,readonly_quiet;reflexivity]|
apply if_live|apply dec_live;[discriminate|]|apply prefix_call_live;[discriminate|exact prefix_ambient|]|
apply prefix_live;[reflexivity|first[apply quiet_fail_guard|apply quiet_invalidate]|]].
Qed.
Lemma tail_quiet {F}:@quiet_normal F insert_tail.
Proof. rewrite insertion_tail_shape;apply quiet_seq;[apply quiet_if;[apply readonly_quiet;reflexivity|apply quiet_store]|apply readonly_quiet;reflexivity]. Qed.
Definition quiet_or_off {F} p:=forall (s t:state 64 F),code s=guest_table ->evaluate(p,s)=(None,t) ->
inactive(strlit "go")t \/insertion_ambient t=insertion_ambient s.
Lemma scope_quiet_or_off {F} k sh e p:k<>strlit "go" ->@quiet_or_off F p ->@quiet_or_off F(Dec k sh e p).
Proof.
intros D P s t C E;destruct(normal_decl _ _ _ _ _ _ E) as (v & u & _ & Body & ->).
destruct(P (set_var k v s) u C Body) as [Off|Same];[left;eapply leave_word;eassumption|right;exact Same].
Qed.
Theorem row_quiet_or_off {F}:@quiet_or_off F insert_row.
Proof.
repeat(apply scope_quiet_or_off;[discriminate|]);intros s t C E;destruct(sequence_normal _ _ _ _ E) as (u & Reset & Rest).
destruct(sequence_normal _ _ _ _ Rest) as (v & Choose & Tail).
destruct(assigned_value _ _ _ _ Reset) as (zero & [= <-] & ->).
set(entry:=set_var(strlit "go")(ValWord(n2w 0))s) in *.
assert(Off:inactive(strlit "go")entry) by(unfold inactive,has_word,entry;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(choice_live entry v C Off Choose) as [V|Same].
- left;unfold inactive,has_word;rewrite(framed_sound (strlit "go")insert_tail eq_refl v t None Tail I);exact V.
- right;exact(eq_trans(tail_quiet v t (eq_trans(evaluate_code_invariant _ _ _ _ Choose)C) Tail)Same).
Qed.
End Qz710.

Module Qz711.
Import Base.
Import words.
Import panLang.
Import panSem panProps.
Import Qz70.
Open Scope N_scope.
Local Opaque evaluate.
Lemma terminating_repeat_changes_state {F} p (s u t:state 64 F) r:
clock u<clock s ->evaluate(p,s)=(r,t) ->evaluate(p,u)=(r,t) ->r<>Some TimeOut ->
set_clock(clock s)u<>s.
Proof.
intros Less First Next Done Same.
pose proof(evaluate_add_clock_eq p u r t (clock s-clock u)(conj Next Done)) as Extra.
replace(clock u+(clock s-clock u)) with (clock s) in Extra by lia.
rewrite Same,First in Extra;injection Extra as Eq.
pose proof(f_equal (@clock 64 F) Eq) as C;cbn [clock set_clock] in C;lia.
Qed.
Theorem terminating_while_changes_state {F} g b (s u t:state 64 F) body_result r:
enters_loop g s=true ->evaluate(b,dec_clock s)=(body_result,u) ->repeats_loop body_result=true ->
evaluate(While g b,s)=(r,t) ->r<>Some TimeOut ->set_clock(clock s)u<>s.
Proof.
intros Guard Body Again Run Done;unfold enters_loop in Guard.
destruct(eval s g) as [[[w]|fs|nm fs]|] eqn:G;try discriminate Guard.
apply Bool.andb_true_iff in Guard as [Take Tick];apply Bool.negb_true_iff in Tick.
pose proof(evaluate_clock _ _ _ _ Body) as Smaller;cbn [clock dec_clock set_clock] in Smaller.
apply(terminating_repeat_changes_state (While g b) s u t r);[apply N.eqb_neq in Tick;lia|exact Run| |exact Done].
rewrite(evaluate_eqn(While g b)) in Run;cbn [evaluate_body] in Run;rewrite G,Take,Tick,fix_clock_evaluate,Body in Run.
destruct body_result as [result|];[destruct result|];try discriminate Again;exact Run.
Qed.
End Qz711.

Module Qz712.
Import Base Classical.
Import panLang.
Import panSem.
Import Qzeb Qz711.
Import List.
Import ListNotations.
Open Scope N_scope.
Section Walk.
Context {F X:Type} (p:prog 64) (charge:prog 64->N) (valid:state 64 F->Prop)
(phase index:state 64 F->N) (environment:state 64 F->X) (size terminal edge:N).
Hypothesis index_bound:forall s,valid s ->index s<size.
Hypothesis restore:forall s u,valid s ->valid u ->index s=index u ->environment s=environment u ->
set_clock(clock s)u=s.
Hypothesis advance:forall s r t k,valid s ->evaluate(p,s)=(r,t) ->r<>Some TimeOut ->
source_work charge p s=Some k ->
k<=terminal \/ exists u h,valid u /\clock u<clock s /\phase u<=phase s /\
(phase u=phase s ->environment u=environment s) /\
evaluate(p,u)=(r,t) /\source_work charge p u=Some h /\ k<=edge+h.
Definition visit_id (s:state 64 F):=phase s*size+index s.
Lemma equal_id s u:valid s ->valid u ->visit_id s=visit_id u ->phase s=phase u /\index s=index u.
Proof.
intros S U;unfold visit_id;pose proof(index_bound s S);pose proof(index_bound u U);intro E.
destruct(N.lt_trichotomy (phase s)(phase u)) as [L|[Eq|G]];[|subst;split;lia|].
all:exfalso;first [assert((phase s+1)*size<=phase u*size) by(apply N.mul_le_mono_r;lia)|
assert((phase u+1)*size<=phase s*size) by(apply N.mul_le_mono_r;lia)];nia.
Qed.
Theorem phased_fine_work s r t k:valid s ->evaluate(p,s)=(r,t) ->r<>Some TimeOut ->
source_work charge p s=Some k ->k<=terminal+edge*((1+phase s)*size).
Proof.
intros S Run Done Work.
assert(Trace:forall f st j,clock st=f ->valid st ->evaluate(p,st)=(r,t) ->source_work charge p st=Some j ->
exists path:list N,NoDup path /\(forall id,In id path ->exists u,valid u /\id=visit_id u /\
clock u<=f /\phase u<=phase st /\(phase u=phase st ->environment u=environment st) /\evaluate(p,u)=(r,t)) /\
j<=terminal+edge*N.of_nat(length path)).
{ induction f as [f IH] using (well_founded_induction N.lt_wf_0).
intros st j <- V E W;destruct(advance st r t j V E Done W) as [Stop|(u & h & Vu & Lt & Le & Env & EU & WU & Paid)].
- exists [];split;[constructor|split;[intros x H;inversion H|cbn;lia]].
- destruct(IH (clock u) Lt u h eq_refl Vu EU WU) as (xs & ND & Seen & Cost).
exists(visit_id st::xs);split.
+ constructor;[|exact ND];intro In0;destruct(Seen _ In0) as (z & Vz & Id & Cl & Ph & Same & EZ).
destruct(equal_id st z V Vz Id) as [P K].
apply(terminating_repeat_changes_state p st z t r ltac:(lia) E EZ Done).
apply(restore st z V Vz K);rewrite(Same ltac:(lia)),(Env ltac:(lia));reflexivity.
+ split.
* intros x [<-|Member];[exists st;repeat split;auto;lia|].
destruct(Seen x Member) as (z & Vz & Id & Cl & Ph & Same & EZ).
exists z;split;[exact Vz|split;[exact Id|split;[lia|split;[lia|split;[|exact EZ]]]]].
intro Eq;rewrite(Same ltac:(lia)),(Env ltac:(lia));reflexivity.
* cbn [length];rewrite Nat2N.inj_succ;nia. }
destruct(Trace (clock s) s k eq_refl S Run Work) as (xs & ND & Seen & Cost).
set(cap:=(1+phase s)*size).
assert(Incl:incl xs (List.map N.of_nat (seq 0 (N.to_nat cap)))).
{ intros x I;destruct(Seen x I) as (u & V & -> & _ & Le & _).
apply in_map_iff;exists(N.to_nat(visit_id u));split;[apply N2Nat.id|apply in_seq].
assert(visit_id u<cap) by(unfold visit_id,cap;pose proof(index_bound u V);pose proof(N.mul_le_mono_r _ _ size Le);nia);lia. }
pose proof(NoDup_incl_length ND Incl) as Count;rewrite length_map,length_seq in Count;unfold cap in Count;nia.
Qed.
End Walk.
End Qz712.

Module Qz713.
Import Base.
Import panLang.
Import panSem.
Import Qz72 Qz25 Qzeb.
Import List.
Import ListNotations.
Open Scope N_scope.

Import words.
Import panProps.
Import Qz70 Qzf6 Qz1e Qzec.
Import Qz712.
Theorem phased_while_fine {F X} charge g b (valid:state 64 F->Prop)
(phase index:state 64 F->N)(env:state 64 F->X) size price:
@fine_budget F charge b price ->(forall s,valid s ->mapped s) ->
(forall s,valid s ->index s<size) ->
(forall s u,valid s ->valid u ->index s=index u ->env s=env u ->set_clock(clock s)u=s) ->
(forall s r u,valid s ->0<clock s ->evaluate(b,dec_clock s)=(r,u) ->repeats_loop r=true ->
(valid u /\phase u<=phase s /\(phase u=phase s ->env u=env s)) \/ enters_loop g u=false) ->
forall s r t k,valid s ->evaluate(While g b,s)=(r,t) ->r<>Some TimeOut ->
source_work charge (While g b) s=Some k ->
k<=charge(While g b)+(charge(While g b)+price)*(1+(1+phase s)*size).
Proof.
intros cost Map Index Restore Step start r t k V Run NT Work;set(guard:=charge(While g b)).
assert(Bound:k<=guard+(guard+price)+(guard+price)*((1+phase start)*size)).
{ eapply(phased_fine_work (While g b) charge valid phase index env size (guard+(guard+price)) (guard+price) Index Restore);
[|exact V|exact Run|exact NT|exact Work].
intros s out st h small E good W.
rewrite source_work_unfold in W;cbn [work_layer] in W;unfold enters_loop in W.
rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite fix_clock_evaluate in E.
destruct (eval s g) as [[[v]|xs|nm xs]|];try solve [left;injection W as <-;unfold guard;lia].
destruct (bool_decide (v=n2w 0));cbn [negb andb] in W,E;[left;injection W as <-;unfold guard;lia|].
destruct (clock s=?0) eqn:Z;[left;injection W as <-;unfold guard;lia|apply N.eqb_neq in Z].
cbn [andb negb] in W. destruct (evaluate(b,dec_clock s)) as [res u] eqn:B.
assert (nt:res<>Some TimeOut) by (intros ->;injection E as <- _;contradiction).
destruct (source_work_total charge b (dec_clock s)) as [j J].
pose proof (cost (dec_clock s) _ _ _ (Map s small) B nt J) as cap.
rewrite <-source_work_unfold,J in W.
destruct (repeats_loop res) eqn:R.
2:{ left;injection W as <-;unfold guard;lia. }
assert (tail:evaluate(While g b,u)=(out,st)) by (destruct res as [res|];[destruct res|];try discriminate R;exact E).
destruct (source_work_total charge (While g b) u) as [a A];rewrite A in W;injection W as <-.
destruct(Step s res u small ltac:(lia) B R) as [(U & Le & Stable)|stop].
- right;exists u,a;pose proof(evaluate_clock _ _ _ _ B) as Less.
cbn [clock dec_clock set_clock] in Less.
split;[exact U|split;[lia|split;[exact Le|split;[exact Stable|split;[exact tail|split;[exact A|unfold guard;lia]]]]]].
- rewrite source_work_unfold in A;cbn [work_layer] in A;rewrite stop in A;injection A as <-;left;unfold guard;lia. }
unfold guard in *;nia.
Qed.
End Qz713.

Module Qz714.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzf Qzd Qz2f4 Qzf5 Qz2f3 Qz2fd Qz302 Qzc Qzb Qz119 Qzad Qz105 Qz1e Qz1d0 Qz6f.
Open Scope N_scope.
Import Qz159 Qz9c Qz9d Qz22 Qz2f8 Qz2f7 Qzc7 Qz8e Qzb2.
Import asm.
Import Qz2fb Qz702.
Local Opaque evaluate.
Import Qz703 Qz704 Qz101 Qza1 Qz2f5 Qz8a Qz100.
Import Qz705 Qz707 Qz706 Qzcc.
Import Qz708 Qz709.
Import Qz70c Qz70b Qz70e Qz70d Qz710 Qz70f Qz70a Qz713 Qza0 Qz102 Qz21f Qzf3 Qzeb Qz70.
Import FunctionalExtensionality.
Definition fallback_state {F} (entry s:state 64 F):=mapped s /\cursor_or_empty s /\
words_in changing_slots s /\same_outside changing_slots entry s.
Definition insertion_environment {F} (s:state 64 F):=(memory s,insertion_ambient s).
Lemma reconstruct_insert_state {F} (entry s u:state 64 F):
fallback_state entry s ->fallback_state entry u ->
encode_slots changing_slots s=encode_slots changing_slots u ->
insertion_environment s=insertion_environment u ->set_clock(clock s)u=s.
Proof.
intros (_ & _ & Ws & Fs) (_ & _ & Wu & Fu) Bank [= Mem Env].
assert(Loc:locals u=locals s).
{ apply fmap_eq_flookup;intro key;destruct(classical_dec(List.In key changing_slots)) as [In0|Out].
- symmetry;exact(bank_injection changing_slots s u Ws Wu Bank key In0).
- rewrite(Fs key Out),(Fu key Out);reflexivity. }
clear Ws Wu Fs Fu Bank;destruct s,u;cbn in *;subst;reflexivity.
Qed.
Definition insertion_fallback_iterations:=1+(1+dimword 64)*bank_size changing_slots.
Definition insertion_fallback_loop:=4+(4+segment_price insert_row insert_step_ticks)*insertion_fallback_iterations.
Lemma row_no_continue {F} (s t:state 64 F):evaluate(insert_row,s)<>(Some panSem.Continue,t).
Proof. exact(Qz102.no_continue_checked insert_row eq_refl s t). Qed.
Local Opaque occupied_heap bank_size encode_slots insert_row segment_price.
End Qz714.

Module Qz715.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzf Qzd Qz2f4 Qzf5 Qz2f3 Qz2fd Qz302 Qzc Qzb Qz119 Qzad Qz105 Qz1e Qz1d0 Qz6f.
Open Scope N_scope.
Import Qz159 Qz9c Qz9d Qz22 Qz2f8 Qz2f7 Qzc7 Qz8e Qzb2.
Import asm.
Import Qz2fb Qz702.
Local Opaque evaluate.
Import Qz703 Qz704 Qz101 Qza1 Qz2f5 Qz8a Qz100.
Import Qz705 Qz707 Qz706 Qzcc.
Import Qz708 Qz709.
Import Qz70c Qz70b Qz70e Qz70d Qz710 Qz70f Qz70a Qz713 Qza0 Qz102 Qz21f Qzf3 Qzeb Qz70.
Import FunctionalExtensionality.
Import Qz714 Qz304.
Definition fallback_entry_price:=declaration_work insertion_prologue
(1+insertion_fallback_loop+(1+operand_steps(Var Local(strlit "result"):exp 64))).
Local Opaque insertion_fallback_loop.
End Qz715.

Module Qz716.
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
Import Qz3b6 Qz102 Qz116 Qzfc Qz303 Qz284 Qzed Qz106 Qz298 Qzf2.
Import Qz15 Qz6ca Qz701 Qz302 Qz6f8.
Import Qz715.
Definition fallback_set_price:=Eval vm_compute in match normal_lookup
(insertion_wrapper_table fallback_entry_price)(strlit "mpt_set") with Some n=>n|None=>0 end.
End Qz716.

Module Qz717.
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
Import Qz11 Qzb Qzd Qzfc Qz145 Qz119 Qz6f Qz1e Qzf Qz16 Qz116 Qz175 Qz18d Qz125 Qzf6 Qz13 Qz14 Qz1eb Qzc Qzf7 Qzec Qzeb.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import extra.
Import SourceSemantics Parameters.
Import Qz20c Qz20d Qz117 Qz20b Qz124 Qz1c8 Qz1c7 Qz1ae Qz104.
Import Qz1d0 Qz212 Qz20e Qz21a.
Import ffi.
Import GasLimit HostMemory.
Import Challenge NatE SubmissionModel Observations.
Import Submission.
Import targetSem.
Import Qz21f Qz220 Qz21b Qz245 Qz223 Qz15 Qz26 Qz233 Qz0.
Import Qz246 Qz265.
Import Qz657.
Definition capped_phase_score si ph eb:=installed_attempt_score(capped_fixed_work+si+ph+eb).
End Qz717.

Module Qz718.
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
Import Qzf Qzd Qzb Qz17 Qz8f Qzb1 Qza8 Qz22 Qz9c Qzd5 Qzd4 Qz171 Qz128 Qz96 Qz99 Qzc7 Qzab Qz9b.
Open Scope N_scope.
Local Opaque evaluate.
Import Qz3d1 Qz82 Qz83 Qzf6 Qz6f Qzeb Qzfc Qz116 Qz126 Qz104 Qz119 Qzf7 Qz123 Qz125 Qzc Qz76 Qz10 Qzf8 Qz1e Qz117 Qz175.
Import Qz3d2 Qz145 Qz160 Qzec.
Import Qz3d3.
Local Opaque guest_table.
Lemma word_payload_price {F} (s:state 64 F) n:mapped s ->has_word s(strlit "ll")(n2w n) ->n<=8 ->
work_at s word_payload (1+(5+(1+((6+161)+4)))).
Proof.
intros M Len Small;apply(seq_after_work s word_prefix (Seq word_write word_result) 5 _).
- intros r t k;exact(@normal_quote_sound F no_prices empty_prices_sound word_prefix 5 eq_refl s r t k M).
- intros u E;assert(Mu:mapped u) by exact(mapped_preserved _ _ _ _ E M).
apply(sequence_work_at word_write word_result _ 4 u Mu);[|exact(@normal_quote_sound F no_prices empty_prices_sound word_result 4 eq_refl)].
apply(word_writer_site u n Mu);[pose proof(counter_effect_sound (strlit "ll") word_prefix 0 eq_refl s (n2w n) Len) as X;rewrite E in X;cbn [effect_post] in X;rewrite(proj1 WORD_ADD_0) in X;exact X|exact Small].
Qed.
Definition word_long_price:=2+(113+(1+(5+(1+((6+161)+4))))).
Lemma word_long_budget {F}:@fine_budget F statement_steps word_long word_long_price.
Proof.
intros s r t k M;apply(scoped_cost s (strlit "ll") One (strlit "rlp_be_len") [Var Local(strlit "w")] word_payload 113 _ M).
intros vs pc ls sh Args Look entry;cbn [OPT_MMAP] in Args;destruct(eval s (Var Local(strlit "w"))) as [arg|] in Args;[injection Args as <-|discriminate Args].
assert(D:FLOOKUP guest_table(strlit "rlp_be_len")=Some([(strlit "v",One)],(function_body guestFn_rlp_be_len,One))) by (vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),D in Look.
destruct(_ && _)%bool eqn:Accept in Look;[injection Look as <- L <-|discriminate Look].
apply Bool.andb_true_iff in Accept as [_ Types];apply bool_decide_spec in Types;inversion Types as [|? ? ? ? Shape Tail];subst.
destruct arg as [[w]| |];try discriminate Shape.
split;[intros o u j;exact(@length_price F entry o u j M)|intros ret u Run].
assert(V:has_word entry(strlit "v")w) by (unfold entry,has_word;cbn [set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
destruct(rlp_be_length_result entry u w ret V Run) as (len & -> & Small).
apply(word_payload_price _ len);[exact(mapped_preserved _ entry _ _ Run M)| |exact Small].
unfold has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
Qed.
Definition word_encoder_price:=1+(10+(1+(10+word_long_price))).
Theorem word_encoder_budget {F}:@fine_budget F statement_steps word_encoder word_encoder_price.
Proof.
intros s r t k M;apply(sequence_work_at (fst word_guards) (Seq(snd word_guards)word_long) 10 _ s M).
- intros o u j;exact(@normal_quote_sound F no_prices empty_prices_sound (fst word_guards) 10 eq_refl s o u j M).
- intros u o z j Mu;apply(sequence_work_at (snd word_guards) word_long 10 _ u Mu);[|apply word_long_budget].
intros res fin cost;exact(@normal_quote_sound F no_prices empty_prices_sound (snd word_guards) 10 eq_refl u res fin cost Mu).
Qed.
End Qz718.

Module Qz719.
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
Import Qz11 Qzb Qzd Qzfc Qz145 Qz119 Qz6f Qz1e Qzf Qz16 Qz116 Qz175 Qz18d Qz125 Qzf6 Qz13 Qz14 Qz1eb Qzc Qzf7 Qzec Qzeb.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import extra.
Import SourceSemantics Parameters.
Import Qz20c Qz20d Qz20b Qz124 Qz1c8 Qz1c7 Qz1ae Qz104.
Import Qz20e.
Import Qz21e Qz25 Qz117 Qz73 Qz24.
Import list.

Import Qz21f Qz84 Qza8 Qz20e Qz1d0.
Import Qz265 Qz269 Qz106.
Import Qz26a Qz718 Qz3d3.
Definition sized_trie_prices (update digest:N) f:=
if bool_decide(f=strlit "rlp_encode_word") then Some word_encoder_price else trie_prices_at update digest f.
Lemma sized_trie_prices_valid {F} root (s:state 64 F) update digest:
reached_budget root s (function_body guestFn_mpt_set) update ->
reached_budget root s (function_body guestFn_mpt_root) digest ->reached_env root s(sized_trie_prices update digest).
Proof.
intros U R f ps p sh n D;unfold sized_trie_prices;destruct(bool_decide(f=strlit "rlp_encode_word")) eqn:K.
- apply bool_decide_spec in K;subst f;intros [= <-].
assert(Fn:FLOOKUP guest_table(strlit "rlp_encode_word")=Some([(strlit "dst",One);(strlit "w",One)],(word_encoder,One))) by(vm_compute;reflexivity).
rewrite Fn in D;injection D as _ <- _;apply everywhere_reached,word_encoder_budget.
- exact(trie_reached_prices _ _ _ _ U R f ps p sh n D).
Qed.
Definition sized_trie_work update digest:=7776239615+1944059872*(340+update)+digest.
Definition sized_trie_quote update digest row:=normal_quote_using (trie_extra row) (sized_trie_prices update digest) (function_body guestFn_build_mpt_indexed).
Ltac reduce_sized_trie_calls update digest:=
change (sized_trie_prices update digest (strlit "heap_mark")) with (Some 2);
change (sized_trie_prices update digest (strlit "heap_release")) with (Some 5);
change (sized_trie_prices update digest (strlit "rlp_encode_word")) with (Some 315);
change (sized_trie_prices update digest (strlit "mpt_new")) with (Some 100);
change (sized_trie_prices update digest (strlit "mpt_set")) with (Some update);
change (sized_trie_prices update digest (strlit "mpt_root")) with (Some digest).
Lemma sized_trie_row_reflects update digest:normal_quote (sized_trie_prices update digest) trie_row=Some (340+update).
Proof.
unfold trie_row,trie_row_parts,function_body,normal_quote;cbn [guestFn_build_mpt_indexed body snd normal_quote_using].
reduce_sized_trie_calls update digest;cbn [prefix_grade sum_grades both_cost option_map].
f_equal;repeat match goal with |-context[statement_steps ?p]=>let n:=eval vm_compute in (statement_steps p) in change (statement_steps p) with n end;lia.
Qed.
Lemma sized_trie_quote_reflects update digest:sized_trie_quote update digest (340+update)=Some(sized_trie_work update digest).
Proof.
unfold sized_trie_quote,function_body;cbn [guestFn_build_mpt_indexed body normal_quote_using].
reduce_sized_trie_calls update digest;cbn [trie_extra prefix_grade sum_grades both_cost option_map].
f_equal;repeat match goal with |-context[statement_steps ?p]=>let n:=eval vm_compute in (statement_steps p) in change (statement_steps p) with n end;
rewrite trie_window_checked;unfold sized_trie_work;lia.
Qed.
End Qz719.

Module Qz71a.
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
Import Qz11 Qzb Qzd Qzfc Qz145 Qz119 Qz6f Qz1e Qzf Qz16 Qz116 Qz175 Qz18d Qz125 Qzf6 Qz13 Qz14 Qz1eb Qzc Qzf7 Qzec Qzeb.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import extra.
Import SourceSemantics Parameters.
Import Qz20c Qz20d Qz20b Qz124 Qz1c8 Qz1c7 Qz1ae Qz104.
Import Qz20e.
Import Qz21e Qz25 Qz117 Qz73 Qz24.
Import list.

Import Qz21f Qz84 Qza8 Qz20e Qz1d0.
Import Qz265 Qz269 Qz106.
Import Qz26a Qz718 Qz3d3.
Import Qz719.
Lemma indexed_loop_from_row {F} root (start:state 64 F) b:
reached_budget root start trie_row b ->
reached_loops root start (trie_extra b)(function_body guestFn_build_mpt_indexed).
Proof.
intro Row;unfold function_body;cbn [guestFn_build_mpt_indexed body reached_loops];split;[|repeat split].
intros extra H;unfold trie_extra in H;injection H as <-;exact(trie_rows_budget root start b Row).
Qed.
Local Opaque trie_row sized_trie_prices trie_extra trie_trip_limit guestFn_build_mpt_indexed.
Theorem sized_indexed_trie_budget {F} root (start:state 64 F) update digest:
reached_budget root start (function_body guestFn_mpt_set) update ->
reached_budget root start (function_body guestFn_mpt_root) digest ->
reached_budget root start (function_body guestFn_build_mpt_indexed)(sized_trie_work update digest).
Proof.
intros U R;pose proof(sized_trie_prices_valid _ _ _ _ U R) as Env.
apply(reached_quote_with_loops root start (trie_extra(340+update))(sized_trie_prices update digest) Env);
[apply indexed_loop_from_row;exact(reached_quote_sound root start _ _ Env trie_row _ (default_loops _) (sized_trie_row_reflects update digest))|exact(sized_trie_quote_reflects update digest)].
Qed.
End Qz71a.

Module Qz71b.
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
Import Qz11 Qzb Qzd Qzfc Qz145 Qz119 Qz6f Qz1e Qzf Qz16 Qz116 Qz175 Qz18d Qz125 Qzf6 Qz13 Qz14 Qz1eb Qzc Qzf7 Qzec Qzeb.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import extra.
Import SourceSemantics Parameters.
Import Qz20c Qz20d Qz20b Qz124 Qz1c8 Qz1c7 Qz1ae Qz104.
Import Qz20e.
Import Qz21e Qz25 Qz117 Qz73 Qz24.
Import list.

Import Qz21f Qz84 Qza8 Qz20e Qz1d0.
Import Qz265 Qz269 Qz106.
Import Qz26a Qz122 Qz8d Qzed.
Import Qz26c.
Lemma header_budget_from_indexed_trie {F} root (start:state 64 F) trie:
reached_budget root start (function_body guestFn_build_mpt_indexed) trie ->
reached_budget root start (function_body guestFn_payload_header) (header_fixed_work+2*trie).
Proof.
intro Indexed.
refine(reached_quote_sound root start withdrawal_loop (header_env trie) _ _ _ (withdrawal_checks _) (header_reflects trie)).
intros f ps p sh n D;unfold header_env;destruct(bool_decide(f=strlit "build_mpt_indexed")) eqn:C.
{ apply bool_decide_spec in C;subst;intros [= <-].
assert(L:FLOOKUP guest_table(strlit "build_mpt_indexed")=Some([(strlit "slice_arr",One);(strlit "n",One);(strlit "out",One)],(function_body guestFn_build_mpt_indexed,One))) by(vm_compute;reflexivity).
rewrite L in D;injection D as _ <- _;exact Indexed. }
intros Q;apply everywhere_reached;exact(@payload_fixed_sound F f ps p sh n D Q).
Qed.
End Qz71b.

Module Qz71c.
Import Base Classical.
Import panLang.
Import panSem.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit.
Import Submission.
Import Qz0 Qz15 Qzd Qz1e Qzaf Qz1d0 Qz233 Qz246 Qz268 Qz26c Qz26a.
Open Scope N_scope.
Import Qz6c1 Qz11d Qz11c.
Import Qz462 Qz717 Qz657 Qz139 Qz247 Qz245 Qz223 Qz21b.
Import Qz26 Qz719 Qz71a Qz71b.
Definition capped_header_block_score update digest block :=
capped_phase_score init_segment_work (header_fixed_work+2*sized_trie_work update digest) block.






Local Opaque header_fixed_work trie_fine_work sized_trie_work init_segment_work capped_fixed_work.
End Qz71c.

Module Qz71d.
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


Lemma normal_unwind_address {F}(s t:state 64 F):mapped s ->evaluate(erase_unwind,s)=(None,t) ->local_index s "top"<heapEnd.
Proof.
intros M E;rewrite unwind_code in E;destruct(normal_decl _ _ _ _ _ _ E) as(v & end_ & Read & _).
destruct(loaded_inside false (increment top_key(n2w 8)) s v (proj2 M) Read) as(addr & A & Range).
destruct(addition_inputs _ _ _ _ A) as(q & d & H & D & Eq);injection D as <-;injection Eq as ->.
unfold local_index;fold top_key;rewrite(ordered_index_word w2n s top_key q H).
change(2701131776<=w2n(q+n2w 8)%w<33806089704) in Range;change(w2n q<33806089704).
unfold word_add in Range;rewrite !w2n_n2w in Range;change(dimword 64) with 18446744073709551616 in Range.
change(8 mod 18446744073709551616) with 8 in Range;pose proof(w2n_lt q) as B;change(w2n q<18446744073709551616) in B.
destruct(N.lt_ge_cases(w2n q+8)18446744073709551616);[rewrite N.mod_small in Range by lia;lia|].
replace(w2n q+8) with ((w2n q+8-18446744073709551616)+1*18446744073709551616) in Range by lia.
rewrite N.Div0.mod_add,N.mod_small in Range by lia;lia.
Qed.
End Qz71d.

Module Qz71e.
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

Import Qz343 Qz1cc Qz1cb Qz76 Qz9b Qzb0 Qz1d4 Qz3bb Qz258 ProtectedGlobal Qzed.
Import Qz3be.
Import Qz3c0 Qz3bc Qzb4 Qz9d Qz9c Qz3c1.
Import Qzd6 Qzd7 Qzb5 Qzb6 Qzbf Qzaf Qzbc Qzaa Qzc7 Qzc6.
Import Qz3c2 Qz3c3 Qzc8 Qz1d6.
Import Qz3c4.
Import Qz3c5 Qz3c7 Qz3c9.
Import Qz3ca Qz3cb.
Import Qz3cc Qz1f1 Qz3cd Qz24e Qz348.
Import Qz3ce Qz208.
Import Qz3d0.
Import Qz3d3 Qz3d1 Qzd5 Qz3b0.
Import Qz3d6 Qz3d4 Qz3d5.
Import Qz18a Qz14a.
Import Qz13b Qz1b8.
Import Qz3d8 Qz3fa.
Import Qz402.
Lemma memcpy_unsigned_limit {F} (s t:state 64 F) dst len ret:mapped s ->
has_word s(strlit "dst")dst ->has_word s(strlit "n")len ->
evaluate(function_body guestFn_memcpy,s)=(Some(panSem.Return ret),t) ->w2n len<=heapEnd+31.
Proof.
intros M D Nn E;assert(B:copy_frontier dst<dimword 64).
{ unfold copy_frontier;apply N.max_lub_lt;[apply w2n_lt|vm_compute;reflexivity]. }
pose proof(completed_memcpy_length s t dst len ret M D Nn B E);unfold copy_frontier in *;lia.
Qed.
End Qz71e.

Module Qz71f.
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
Import Parameters.
Import Qzb0 Qzc7 Qz2c1 Qz19d Qz71e Qz1e3 Qzf Qz99 Qzb Qz9d Qz13b Qz3ab Qz1e Qz94 Qz11 Qzd Qz96.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Lemma normal_copy_length {F} (s t:state 64 F) dst src size len:mapped s ->
eval s size=Some(ValWord len) -> evaluate(copy_call dst src size,s)=(None,t) -> w2n len<=heapEnd+31.
Proof.
intros M Len E;destruct(ordinary_call_exit _ _ _ _ _ E Logic.I) as (vs & pc & ls & sh & val & z & Args & Look & Call & _ & ->).
change(OPT_MMAP(eval s)[dst;src;size]=Some vs) in Args.
cbn [OPT_MMAP] in Args;destruct(eval s dst) as [av|];[|discriminate Args];
destruct(eval s src) as [sv|];[|discriminate Args];rewrite Len in Args;injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "memcpy")=Some([(strlit "dst",One);(strlit "src",One);(strlit "n",One)],(function_body guestFn_memcpy,One))) by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_ && _)%bool eqn:Valid;[injection Look as <- <- <-|discriminate Look].
apply Bool.andb_true_iff in Valid as [_ Shape];apply bool_decide_spec in Shape.
assert(Sh:shape_of av=One) by(inversion Shape;subst;cbn in *;auto).
destruct av as [[dw]| |];try discriminate Sh.
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st) in * end.
apply(memcpy_unsigned_limit entry z dw len val M);[| |exact Call];unfold entry,has_word;cbn [set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity.
Qed.

Lemma concat_lengths {F} (s t:state 64 F) a b ret:mapped s ->
has_word s(strlit "al")a ->has_word s(strlit "bl")b ->
evaluate(function_body guestFn_nibbles_concat,s)=(Some(panSem.Return ret),t) ->
w2n a<=heapEnd+31 /\ w2n b<=heapEnd+31.
Proof.
intros M A B E;destruct(returned_bind_state _ _ _ _ _ _ _ _ E) as (vs & pc & ls & sh & h & mid & last & _ & _ & Alloc & Copies & ->).
lazymatch type of Copies with evaluate(_,?st)=_=>set(entry:=st) in * end.

destruct(returning_sequence (copy_call(named "out")(named "a")(named "al")) _ entry last ret eq_refl Copies) as (u & First & Tail).
destruct(returning_sequence (copy_call(add_locals "out" "al")(named "b")(named "bl")) _ u last ret eq_refl Tail) as (v & Second & _).
assert(Me:mapped entry) by exact(mapped_preserved _ _ _ _ Alloc M).
assert(L:locals u=locals entry) by exact(discard_call_locals _ _ _ _ First).
split.
- refine(normal_copy_length _ _ _ _ _ _ Me _ First);change(has_word entry(strlit "al")a).
unfold entry,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact A.
- refine(normal_copy_length _ _ _ _ _ _ (mapped_preserved _ _ _ _ First Me) _ Second);change(has_word u(strlit "bl")b).
unfold has_word;rewrite L;unfold entry;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact B.
Qed.
End Qz71f.

Module Qz720.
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
Import Qz3af Qz71f.
Theorem successful_delete_concat_frame {F} (s t:state 64 F) hp fp sp v :
mapped s -> arena_pointers s hp fp sp -> ordered_arenas hp fp sp ->
evaluate(concat_finish,s)=(Some(panSem.Return v),t) -> arena_after s t hp fp sp.
Proof.
intros M P O E;pose proof E as Path.
destruct(returned_bind_state _ _ _ _ _ _ _ _ Path) as (args & pc & ls & rt & buf & z & u & Args & L & Cat & Choose & End).
change(extra.OPT_MMAP (eval s) [named "seg";named "sl";panLang.Load One(increment(strlit "nc")(n2w 32));child_len]=Some args) in Args.
cbn [extra.OPT_MMAP] in Args.
destruct(eval s(named "seg")) as [ptr|];try discriminate Args;
destruct(eval s(named "sl")) as [leftlen|] eqn:A;try discriminate Args;
destruct(eval s(panLang.Load One _)) as [key|];try discriminate Args;
destruct(eval s child_len) as [length|] eqn:B;try discriminate Args;injection Args as <-.
assert(D:FLOOKUP guest_table(strlit "nibbles_concat")=Some
([(strlit "a",One);(strlit "al",One);(strlit "b",One);(strlit "bl",One)],(function_body guestFn_nibbles_concat,One))) by (vm_compute;reflexivity).

unfold lookup_code in L;rewrite (proj1 M),D in L;destruct(_ && _)%bool eqn:Valid;[injection L as <- <- <-|discriminate L].
apply Bool.andb_true_iff in Valid as [_ Shape];apply bool_decide_spec in Shape.
assert(Sh:shape_of length=One /\ shape_of leftlen=One).
{ repeat match goal with H:list.LIST_REL _ (_::_) _ |- _ =>inversion H;clear H;subst end;cbn in *;auto. }
destruct Sh as [Sh Sa];destruct length as [[bl]| |];try discriminate Sh;destruct leftlen as [[al]| |];try discriminate Sa.
lazymatch type of Cat with evaluate(_,?st)=_=>set(entry:=st) in Cat end.
assert(Lens:has_word entry(strlit "al")al /\ has_word entry(strlit "bl")bl)
by(unfold entry,has_word;cbn [set_locals locals];rewrite !FLOOKUP_FUPDATE_LIST;auto).
destruct Lens as [Al Bl];destruct(concat_lengths entry z _ _ buf M Al Bl Cat) as [BoundA Bound].
apply(delete_concat_arm s t hp fp sp (w2n al)(w2n bl) v (proj1 M) P O);[rewrite n2w_w2n;exact A|rewrite n2w_w2n;exact B| |exact E].
change(w2n al<=33806089704+31) in BoundA;change(w2n bl<=33806089704+31) in Bound;
change(w2n al+w2n bl+32<18446744073709551616);lia.
Qed.

Theorem mapped_extension_frame {F} (s t:state 64 F) hp fp sp node child v :
mapped s ->arena_pointers s hp fp sp ->ordered_arenas hp fp sp ->
has_word s(strlit "node")node ->has_word s(strlit "nc")child ->
(child<>n2w 0 ->memory s child=panSem.Word(n2w 3) -> w2n(node+n2w 48)%w<w2n fp) ->
evaluate(function_body guestFn__delete_ext_finish,s)=(Some(panSem.Return v),t) ->arena_after s t hp fp sp.
Proof.
intros M P O Node Child Slot E;destruct(decide(child=n2w 0)) as[->|NZ].
- destruct(delete_empty_child _ _ _ Child E) as(_ & Mem & G);exists hp;split;[lia|split;[unfold arena_pointers;rewrite G;exact P|split;[exact O|intros a _;rewrite Mem;reflexivity]]].
- destruct(decide(memory s child=panSem.Word(n2w 3))) as[Tag|Other].
+ destruct(delete_ext_branch_child _ _ _ _ _ Node Child NZ Tag E) as(_ & G & _ & Keep).
exists hp;split;[lia|split;[unfold arena_pointers;rewrite G;exact P|split;[exact O|]]].
intros a Above;apply Keep;specialize(Slot NZ Tag);intros ->;lia.
+ unfold function_body in E;cbn [guestFn__delete_ext_finish body] in E.
assert(G:eval s(Cmp Equal (Var Local(strlit "nc")) (panLang.Const(n2w 0)))=Some(ValWord(n2w 0))).
{ rewrite(branch_guard _ _ _ _ Child);destruct(bool_decide _) eqn:H;[apply bool_decide_spec in H;contradiction|reflexivity]. }
rewrite(skip_guard _ _ _ s G) in E;destruct(returned_decl _ _ _ _ _ _ _ E) as (ck & u & Read & Body & ->).
change(eval s(panLang.Load One(increment(strlit "nc")(n2w 0)))=Some ck) in Read;cbn [eval] in Read;rewrite(increment_eval _ _ _ _ Child) in Read.
cbn [ValWord mem_load mem_load_f is_wf_shape] in Read;destruct(classical_dec _) in Read;[|discriminate Read];rewrite(proj1 WORD_ADD_0) in Read;injection Read as <-.
set(entry:=set_var(strlit "ck")(Val(memory s child))s) in Body.
assert(K:FLOOKUP(locals entry)(strlit "ck")=Some(Val(memory s child))) by(unfold entry;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(memory s child) as[tag] eqn:Tag.
* assert(G3:eval entry(Cmp Equal(Var Local(strlit "ck"))(panLang.Const(n2w 3)))=Some(ValWord(n2w 0))).
{ rewrite(branch_guard _ _ _ _ K);destruct(bool_decide _) eqn:H;[apply bool_decide_spec in H;congruence|reflexivity]. }
rewrite(skip_guard _ _ _ entry G3) in Body;apply after_mpt_guard in Body;[|exact(proj1 M)].
exact(successful_delete_concat_frame entry u hp fp sp v M P O Body).
Qed.
End Qz720.

Module Qz721.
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
Import Qz3af Qz71f.
Theorem successful_collapse_concat_frame {F} (s t:state 64 F) hp fp sp v :
mapped s -> arena_pointers s hp fp sp -> ordered_arenas hp fp sp ->
evaluate(collapse_concat,s)=(Some(panSem.Return v),t) -> arena_after s t hp fp sp.
Proof.
intros M P O E;pose proof E as Path.
destruct(returned_bind_state _ _ _ _ _ _ _ _ Path) as (args & pc & ls & rt & buf & z & u & Args & L & Cat & Choose & End).
change(extra.OPT_MMAP (eval s) [named "nib";panLang.Const(n2w 1);panLang.Load One(increment(strlit "child")(n2w 32));collapse_child_len]=Some args) in Args.
cbn [extra.OPT_MMAP] in Args.
destruct(eval s(named "nib")) as [ptr|];try discriminate Args;
destruct(eval s(panLang.Load One _)) as [key|];try discriminate Args;
destruct(eval s collapse_child_len) as [length|] eqn:B;try discriminate Args;injection Args as <-.
assert(D:FLOOKUP guest_table(strlit "nibbles_concat")=Some
([(strlit "a",One);(strlit "al",One);(strlit "b",One);(strlit "bl",One)],(function_body guestFn_nibbles_concat,One))) by (vm_compute;reflexivity).

unfold lookup_code in L;rewrite (proj1 M),D in L;destruct(_ && _)%bool eqn:Valid;[injection L as <- <- <-|discriminate L].
apply Bool.andb_true_iff in Valid as [_ Shape];apply bool_decide_spec in Shape.
assert(Sh:shape_of length=One).
{ repeat match goal with H:list.LIST_REL _ (_::_) _ |- _ =>inversion H;clear H;subst end;cbn in *;auto. }
destruct length as [[bl]| |];try discriminate Sh.
lazymatch type of Cat with evaluate(_,?st)=_=>set(entry:=st) in Cat end.
assert(Lens:has_word entry(strlit "al")(n2w 1) /\ has_word entry(strlit "bl")bl)
by(unfold entry,has_word;cbn [set_locals locals];rewrite !FLOOKUP_FUPDATE_LIST;auto).
destruct Lens as [Al Bl];destruct(concat_lengths entry z _ _ buf M Al Bl Cat) as [_ Bound].
apply(collapse_concat_frame s t hp fp sp (w2n bl) v (proj1 M) P O);[rewrite n2w_w2n;exact B| |exact E].
change(w2n bl<=33806089704+31) in Bound;change(1+w2n bl+32<18446744073709551616);lia.
Qed.
End Qz721.

Module Qz722.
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
Import Qz1d0 Qzf3 Qzb Qzc Qz8e Qz9d Qzb1 Qz22 Qz3b1.
Import Qz3b2 Qza1 Qza2 Qz12c Qz343.
Import Qz3b0 Qz721 Qz3af Qz3b3.
Theorem mapped_alloc_frame {F} (s t:state 64 F) hp fp sp v :
mapped s -> arena_pointers s hp fp sp -> ordered_arenas hp fp sp ->
evaluate(collapse_alloc,s)=(Some(panSem.Return v),t) ->arena_after s t hp fp sp.
Proof.
intros M P O E;pose proof(proj1 M) as C.
destruct(returned_bind_state _ _ _ _ _ _ _ _ E) as (args & pc & ls & rt & nib & z & u & [= <-] & L & Alloc & Body & ->).
rewrite C in L;destruct(alloc_array_call _ _ _ _ (dec_clock s) z hp fp sp nib C P O L Alloc)
as (-> & Room & P1 & O1 & Mem).
change(w2n hp+8<=w2n(heap_next hp(n2w 8))) in Room.
set(h:=heap_next hp(n2w 8)) in *.
lazymatch type of Body with evaluate(_,?st)=_=>set(entry:=st) in Body end.
assert(Nib:has_word entry(strlit "nib")hp) by (unfold entry,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(after_byte_store _ _ _ _ _ _ Body) as (mid & Byte & Choose).
destruct(byte_write_range (named "nib") (named "idx") entry mid hp (w2n hp) 8 Nib ltac:(lia) Byte) as (Loc & G & Around).
assert(Cm:code mid=guest_table) by exact(eq_trans(evaluate_code_invariant _ _ _ _ Byte)(eq_trans(evaluate_code_invariant _ _ _ _ Alloc) C)).
assert(Pm:arena_pointers mid h fp sp) by (unfold arena_pointers;rewrite G;exact P1).
assert(Lift:arena_after mid u h fp sp ->arena_after s (leave_local s u (strlit "nib")) hp fp sp).
{ intros (next & Rise & P2 & O2 & High);exists next;split;[lia|split;[exact P2|split;[exact O2|]]].
intros a Above;change(memory u a=memory s a);rewrite High by exact Above;rewrite Around;
[change(memory z a=memory s a);rewrite Mem;reflexivity|right;destruct O1 as (_ & H1 & Fp & _);lia]. }
apply Lift.
lazymatch type of Choose with evaluate(Seq (If ?g ?p _) ?q,_) =_ =>
assert(Out:evaluate(p,mid)=(Some(panSem.Return v),u) \/
(eval mid g=Some(ValWord(n2w 0)) /\ evaluate(q,mid)=(Some(panSem.Return v),u))) end.
{ rewrite evaluate_eqn in Choose;cbn [evaluate_body] in Choose;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _)) in Choose;cbn [evaluate_body] in Choose.
destruct(eval mid _) as [[[w]| | ]|] eqn:Guard;try discriminate Choose.
destruct(negb _) eqn:T.
- destruct(evaluate(panLang.Call None _ _,mid)) as [[r|] z0] eqn:Run;[injection Choose as -> ->;left;reflexivity|].
exfalso;exact(tail_never_normal _ _ _ _ Run).
- apply Bool.negb_false_iff in T;apply bool_decide_spec in T;subst w;rewrite evaluate_eqn in Choose;auto. }
destruct Out as [Ext|(Guard & Cat)].
- destruct(tail_constructor_frame true _ mid u h fp sp v Cm Pm O1 Ext) as (next & _ & Rest);exists next;exact Rest.
- apply(successful_collapse_concat_frame mid u h fp sp v);[exact(mapped_preserved _ _ _ _ Byte (mapped_preserved _ _ _ _ Alloc M))|exact Pm|exact O1|exact Cat].
Qed.
Lemma mapped_one_child {F} (s t:state 64 F) hp fp sp v :
mapped s ->arena_pointers s hp fp sp ->ordered_arenas hp fp sp ->
evaluate(collapse_one,s)=(Some(panSem.Return v),t) ->arena_after s t hp fp sp.
Proof.
intros M P O E;destruct(returned_decl _ _ _ _ _ _ _ E) as (val & u & _ & R & ->).
destruct(returned_decl _ _ _ _ _ _ _ R) as (ck & y & _ & Run & ->).
apply after_mpt_guard in Run;[|exact(proj1 M)].
exact(mapped_alloc_frame (set_var(strlit "ck")ck(set_var(strlit "child")val s)) y hp fp sp v M P O Run).
Qed.
Theorem mapped_cases_frame {F} (s t:state 64 F) hp fp sp v :
mapped s ->arena_pointers s hp fp sp ->ordered_arenas hp fp sp ->
evaluate(collapse_cases,s)=(Some(panSem.Return v),t) ->arena_after s t hp fp sp.
Proof.
intros M P O E;pose proof(proj1 M) as C.
let body:=eval hnf in collapse_cases in change(evaluate(body,s)=(Some(panSem.Return v),t)) in E.
lazymatch type of E with evaluate(Seq(If _ ?p _) _,_)=_=>destruct(optional_exit _ p _ s t v eq_refl E) as [Leaf|Rest] end.
- apply after_mpt_guard in Leaf;[|exact C].
destruct(tail_constructor_frame false _ s t hp fp sp v C P O Leaf) as (next & _ & After);exists next;exact After.
- lazymatch type of Rest with evaluate(Seq(If _ ?p _) _,_)=_=>destruct(optional_exit _ p _ s t v eq_refl Rest) as [OneChild|Many] end.
+ exact(mapped_one_child s t hp fp sp v M P O OneChild).
+ apply return_local_state in Many;subst t;exists hp;split;[lia|split;[exact P|split;[exact O|intros a H;reflexivity]]].
Qed.

Theorem mapped_branch_frame {F} (s t:state 64 F) hp fp sp v :
mapped s ->arena_pointers s hp fp sp ->ordered_arenas hp fp sp ->
evaluate(function_body guestFn__collapse_branch,s)=(Some(panSem.Return v),t) ->
arena_after s t hp fp sp.
Proof.
intros M P O E;pose proof(proj1 M) as C.
destruct(returned_decl _ _ _ _ _ _ _ E) as (count & u & [= <-] & R1 & ->).
destruct(returned_decl _ _ _ _ _ _ _ R1) as (idx & z & [= <-] & R2 & ->).
destruct(returned_decl _ _ _ _ _ _ _ R2) as (i & y & [= <-] & R3 & ->).
lazymatch type of R3 with evaluate(_,?st)=_=>set(entry:=st) in R3 end.
lazymatch type of R3 with evaluate(Seq _ ?q,_) =_=>change(evaluate(Seq collapse_scan q,entry)=(Some(panSem.Return v),y)) in R3 end.
destruct(seq_return_after _ _ _ _ _ (fun a b w R=>ordinary_while scan_guard scan_piece (@falls_through_sound F scan_piece eq_refl) a b _ R) R3) as (mid & Scan & Cases).
pose proof(read_only_sound no_reads (@no_reads_sound F) collapse_scan eq_refl entry mid _ C Scan) as Data.
assert(Mem:memory mid=memory s) by exact(f_equal fst Data).
assert(Gl:globals mid=globals s) by exact(f_equal snd Data).
destruct(returned_decl _ _ _ _ _ _ _ Cases) as (vl & last & _ & Decide & ->).
set(start:=set_var(strlit "vl")vl mid) in Decide.
assert(Pf:arena_pointers start hp fp sp) by (unfold arena_pointers,start;cbn [set_var set_locals globals];rewrite Gl;exact P).
destruct(mapped_cases_frame start last hp fp sp v (mapped_preserved _ _ _ _ Scan M) Pf O Decide) as (next & Rise & P2 & O2 & High).
exists next;split;[exact Rise|split;[exact P2|split;[exact O2|]]];intros a A.
change(memory last a=memory s a);rewrite High by exact A;change(memory mid a=memory s a);rewrite Mem;reflexivity.
Qed.
End Qz722.

Module Qz723.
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
Import alignment.
Import Qz44b Qz44d Qz3c6 Qz422 Qz430.
Import HostMemory.
Import SourceSemantics.
Definition extension_geometry (node child hp st pad:word64):Prop:=
w2n hp<=w2n heap_limit /\w2n node+56<=w2n hp /\w2n child+32<=w2n hp /\
(w2n child+32<=w2n node \/w2n node+56<=w2n child) /\
aligned 3 st /\aligned 3 pad /\
w2n st+200<=N.min(w2n node)(w2n child) /\w2n pad+136<=N.min(w2n node)(w2n child).
Theorem extension_geometry_input {F} (s:state 64 F) node child hp st pad:
extension_geometry node child hp st pad ->memory s node=panSem.Word(n2w 2) ->
memory s(node+n2w 48)%w=panSem.Word child ->memaddrs s(node+n2w 48)%w ->
ordinaryDomain(child+n2w 16)%w ->w2n(theWord(memory s(child+n2w 16)%w))<=heapEnd ->
extension_input s node hp st pad.
Proof.
intros (Lim & Node & Child & Sep & As & Ap & St & Pad) Kind Field InDom ChDom Size.
pose proof(w2n_lt hp) as Fp;pose proof(w2n_lt heap_limit) as Fl.
assert(Addr:forall (p:word64) i,w2n p+i<dimword 64 ->i<dimword 64 ->w2n(p+n2w i)%w=w2n p+i).
{ intros p i Sum I;unfold word_add;rewrite !w2n_n2w;rewrite (N.mod_small i _ I);apply N.mod_small;exact Sum. }
assert(AddN:forall i,i<=48 ->w2n(node+n2w i)%w=w2n node+i) by(intros;apply Addr;lia).
assert(AddC:forall i,i<=24 ->w2n(child+n2w i)%w=w2n child+i) by(intros;apply Addr;lia).
set(frame:=saved_extension_cells(memory s)node child).
assert(InCell:forall a,cells frame a ->w2n a=w2n node+48 \/w2n a=w2n child \/w2n a=w2n child+16 \/w2n heap_limit<=w2n a).
{ intros a [[<-|[<-|[<-|[]]]]|High];[left;apply AddN;lia|auto|right;right;left;apply AddC;lia|auto]. }
exists child,(theWord(memory s child)),(theWord(memory s(child+n2w 16)%w)).
split;[exact Kind|split;[exact Node|split;[exact Field|split;[exact InDom|split;[apply identify_word|split;[apply identify_word|]]]]]].
split;[intros a [<-|[<-|[<-|[]]]];try rewrite AddN by lia;try rewrite AddC by lia;lia|].
split;[exact As|split;[exact Ap|split;[lia|split;[lia|]]]].
split;[intros a Live [Hi Lo];specialize(InCell a Live);lia|].
split;[intros a Live [Hi Lo];specialize(InCell a Live);lia|].
split;[intro H;split;[exact ChDom|split;[change heapEnd with 33806089704 in Size;change(dimword 64) with 18446744073709551616;lia|intro Bad;specialize(InCell _ Bad);rewrite AddC in InCell by lia;lia]]|].
split;intro Bad;specialize(InCell _ Bad);rewrite AddN in InCell by lia;lia.
Qed.
End Qz723.

Module Qz724.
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

Import Qz343 Qz1cc Qz1cb Qz76 Qz9b Qzb0 Qz1d4 Qz3bb Qz258 ProtectedGlobal Qzed.
Import Qz3be.
Import Qz3c0 Qz3bc Qzb4 Qz9d Qz9c Qz3c1.
Import Qzd6 Qzd7 Qzb5 Qzb6 Qzbf Qzaf Qzbc Qzaa Qzc7 Qzc6.
Import Qz3c2 Qz3c3 Qzc8 Qz1d6.
Import Qz3c4.
Import Qz3c5 Qz3c7 Qz3c9.
Import Qz3ca Qz3cb.
Import Qz3cc Qz1f1 Qz3cd Qz24e Qz348.
Import Qz3ce Qz208.
Import Qz3d0.
Import Qz3d3 Qz3d1 Qzd5 Qz3b0.
Import Qz3d6 Qz3d4 Qz3d5.
Import Qz18a Qz14a.
Import Qz13b Qz1b8.
Import Qz3d8 Qz3fa.
Import Qz8e Qz400 Qz3ff Qz3fc Qz3fd Qz3fe.
Local Opaque header_width.
Import Qz402.
Import Qz403 Qz401 Qz404.
Import Qz405.
Import Qz406 Qz3e2.
Import alignment.
Import Qz407.
Import Qz408 Qz40a Qz409 Qz3d4.
Import Qz40b.
Import Qz3df Qz3e3 Qz400.
Import Qz3e6.
Import Qz3ea Qz40d Qz40e.
Import Qz40f Qz3e7 Qz3e9 Qz3ec.
Import Qz410.
Import Qz411 Qz412 Qz413.
Import Qz416 Qz41b.
Import Qzb2 Qzf2 Qz419 Qzcb Qz384 Qz41c Qz41e Qz41d Qz3f3 Qz3f0 Qzf5 Qz3aa Qz3f4.
Import Qz40c Qz3e0 Qz3f5 Qz3ed Qz3f1 Qz414.
Import Qz41f Qz44d Qz451 Qz44f Qz44e Qz44b.
Import Qz3c6 Qz43a Qz41a Qz452 Qz442 Qz44a Qz3e5.
Definition published_packet {F} (s t:state 64 F) node:=exists buf bytes,
FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord buf) /\w2n buf+bytes<=w2n heap_limit /\
memory t(node+n2w 8)%w=panSem.Word buf /\memory t(node+n2w 16)%w=panSem.Word(n2w bytes) /\
forall a,w2n heap_limit<=w2n a ->memory t a=memory s a.
Lemma finish_data_effect {F} (s t:state 64 F) fr node ret:
mapped s ->has_word s(strlit "fr")fr ->has_word s(strlit "node")node ->finish_data s fr node ->
evaluate(function_body guestFn__node_rlp_finish,s)=(Some(panSem.Return ret),t) ->
ret=ValWord(n2w 0) /\published_packet s t node.
Proof.
intros Map Fr Node Info Run.
assert(Field:forall i w,memory s(node+n2w i)%w=panSem.Word w ->memaddrs s(node+n2w i)%w ->eval s(leaf_field i)=Some(ValWord w)).
{ intros i w Cell Dom;unfold leaf_field;cbn [eval];rewrite(increment_eval s _ _ _ Node);cbn [ValWord mem_load mem_load_f];destruct(classical_dec _);[rewrite Cell;reflexivity|contradiction]. }
destruct Info as [Leaf|[Ext|Branch]].
- destruct Leaf as (hp & payload & compact & clen & cf & value & vlen & vf & Hp & Fit & Tag & Pay & Comp & Cl & CF & VF & Ptr & Len & Pm & Lm & Sep & Before & CS & VS & PS & Sum).
destruct(finish_leaf_frame s t fr node hp payload compact clen cf value vlen vf ret Map Hp Fit Node Fr Tag Pay Comp Cl CF VF (Field 48 value Ptr Pm)(Field 56 vlen Len Lm) Sep Before CS VS PS Sum Run) as (Z & Cache & Count & Room & High).
split;[exact Z|exists hp,(header_width payload+w2n payload);exact(conj Hp(conj Room(conj Cache(conj Count High))))].
- destruct Ext as (hp & fp & sp & st & pad & compact & clen & cf & child & tag & len & P & Ord & StG & Pg & Kind & Pay & Comp & Len & First & Before & Ptr & Pm & Tag & Length & Outside & As & Ap & Rs & Rp & St & Pad & Digest & Small & Size & C8 & C16).
set(frame:=saved_extension_cells(memory s)node child).
assert(Obs:forall m,holds frame m ->m(node+n2w 48)%w=memory s(node+n2w 48)%w /\m child=panSem.Word tag /\m(child+n2w 16)%w=panSem.Word len).
{ intros m H;rewrite <-Tag,<-Length;repeat split;apply H;left;unfold extension_cells;cbn;auto. }
destruct(finish_extension_frame s t frame fr node hp fp sp st pad compact clen cf child tag len ret Map P Ord ltac:(intros a _;reflexivity) StG Pg Node Fr Kind Pay Comp Len First Before (Field 48 child Ptr Pm) Obs Outside As Ap Rs Rp St Pad Digest Small Size C8 C16 Run) as (Z & Cache & Count & Room & Saved).
split;[exact Z|eexists hp,_;split;[exact(proj1 P)|split;[exact Room|split;[exact Cache|split;[exact Count|intros;apply Saved;right;assumption]]]]].
- destruct Branch as (hp & fp & sp & st & pad & child & tag & len & value & vlen & vf & P & Ord & StG & Pg & Tag & Initial & Small & Ptr & Len & Pm & Lm & First & Below & Size & C8 & C16 & Table & Reads & As & Ap & Rs & Rp & St & Pad & Hash).
set(frame:=saved_branch_cells(memory s)node child tag value vlen).
destruct(finish_branch_frame s t frame fr node hp fp sp st pad child tag len value vlen vf ret Map P Ord StG Pg Node Fr Tag Initial Small (Field 160 value Ptr Pm)(Field 168 vlen Len Lm) First
ltac:(intros m H a Src;apply H;right;left;exact Src) (saved_branch_outside _ _ _ _ _ _ _ Below) ltac:(intros a _;reflexivity) Size C8 C16 Table
(saved_branch_reads _ _ _ _ _ _ _ Reads) As Ap Rs Rp St Pad Hash Run) as (Z & Cache & Count & Room & Saved).
split;[exact Z|eexists hp,_;split;[exact(proj1 P)|split;[exact Room|split;[exact Cache|split;[exact Count|intros;apply Saved;right;right;assumption]]]]].
Qed.
Theorem finish_call_packet {F} (s t:state 64 F) fr node:mapped s ->has_word s(strlit "top")fr ->has_word s(strlit "nd")node ->
finish_data s fr node ->evaluate(fill_finish_call,s)=(None,t) ->published_packet s t node.
Proof.
intros M Top Nd Data Call;destruct(ordinary_call_exit _ _ _ _ _ Call Logic.I) as (vs & pc & ls & rt & ret & z & Args & L & Run & _ & ->).
change(extra.OPT_MMAP(eval s)[Var Local(strlit "top");Var Local(strlit "nd")]=Some vs) in Args.
cbn [extra.OPT_MMAP eval] in Args;rewrite Top,Nd in Args;injection Args as <-.
change(lookup_code(code s)(strlit "_node_rlp_finish")[ValWord fr;ValWord node]=Some(pc,(ls,rt))) in L.
rewrite(proj1 M) in L;destruct(two_word_lookup _ _ _ _ _ _ _ _ _ _ finish_lookup_fields L) as [-> [-> ->]].
lazymatch type of Run with evaluate(_,?st)=_=>set(entry:=st) in Run end.
exact(proj2(finish_data_effect entry z fr node ret M eq_refl eq_refl Data Run)).
Qed.
End Qz724.

Module Qz725.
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

Import Qz343 Qz1cc Qz1cb Qz76 Qz9b Qzb0 Qz1d4 Qz3bb Qz258 ProtectedGlobal Qzed.
Import Qz3be.
Import Qz3c0 Qz3bc Qzb4 Qz9d Qz9c Qz3c1.
Import Qzd6 Qzd7 Qzb5 Qzb6 Qzbf Qzaf Qzbc Qzaa Qzc7 Qzc6.
Import Qz3c2 Qz3c3 Qzc8 Qz1d6.
Import Qz3c4.
Import Qz3c5 Qz3c7 Qz3c9.
Import Qz3ca Qz3cb.
Import Qz3cc Qz1f1 Qz3cd Qz24e Qz348.
Import Qz3ce Qz208.
Import Qz3d0.
Import Qz3d3 Qz3d1 Qzd5 Qz3b0.
Import Qz3d6 Qz3d4 Qz3d5.
Import Qz18a Qz14a.
Import Qz13b Qz1b8.
Import Qz3d8 Qz3fa.
Import Qz8e Qz400 Qz3ff Qz3fc Qz3fd Qz3fe.
Local Opaque header_width.
Import Qz402.
Import Qz403 Qz401 Qz404.
Import Qz405.
Import Qz406 Qz3e2.
Import alignment.
Import Qz407.
Import Qz408 Qz40a Qz409 Qz3d4.
Import Qz40b.
Import Qz3df Qz3e3 Qz400.
Import Qz3e6.
Import Qz3ea Qz40d Qz40e.
Import Qz40f Qz3e7 Qz3e9 Qz3ec.
Import Qz410.
Import Qz411 Qz412 Qz413.
Import Qz416 Qz41b.
Import Qzb2 Qzf2 Qz419 Qzcb Qz384 Qz41c Qz41e Qz41d Qz3f3 Qz3f0 Qzf5 Qz3aa Qz3f4.
Import Qz40c Qz3e0 Qz3f5 Qz3ed Qz3f1 Qz414.
Import Qz41f Qz44d Qz451 Qz44f Qz44e Qz44b.
Import Qz3c6 Qz43a Qz41a Qz452 Qz442 Qz44a Qz3e5.
Import Qz435.
Definition observe_both (left right:heap_assertion):heap_assertion.
Proof.
refine {|cells:=fun a=>cells left a \/cells right a;holds:=fun m=>holds left m /\holds right m|}.
intros before after Same (L & R);split;[eapply(holds_local left before after);[intros;apply Same;left;assumption|exact L]|eapply(holds_local right before after);[intros;apply Same;right;assumption|exact R]].
Defined.
Lemma combined_disjoint p q w:disjoint_cells(cells p)w ->disjoint_cells(cells q)w ->disjoint_cells(cells(observe_both p q))w.
Proof. intros P Q a [L|R];[exact(P a L)|exact(Q a R)]. Qed.
Lemma combined_outside p q buf:outside_packet p buf ->outside_packet q buf ->outside_packet(observe_both p q)buf.
Proof. intros P Q a [L|R];[exact(P a L)|exact(Q a R)]. Qed.
Lemma combined_excludes p q a:~cells p a ->~cells q a ->~cells(observe_both p q)a.
Proof. intros P Q [L|R];contradiction. Qed.
End Qz725.

Module Qz726.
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

Import Qz343 Qz1cc Qz1cb Qz76 Qz9b Qzb0 Qz1d4 Qz3bb Qz258 ProtectedGlobal Qzed.
Import Qz3be.
Import Qz3c0 Qz3bc Qzb4 Qz9d Qz9c Qz3c1.
Import Qzd6 Qzd7 Qzb5 Qzb6 Qzbf Qzaf Qzbc Qzaa Qzc7 Qzc6.
Import Qz3c2 Qz3c3 Qzc8 Qz1d6.
Import Qz3c4.
Import Qz3c5 Qz3c7 Qz3c9.
Import Qz3ca Qz3cb.
Import Qz3cc Qz1f1 Qz3cd Qz24e Qz348.
Import Qz3ce Qz208.
Import Qz3d0.
Import Qz3d3 Qz3d1 Qzd5 Qz3b0.
Import Qz3d6 Qz3d4 Qz3d5.
Import Qz18a Qz14a.
Import Qz13b Qz1b8.
Import Qz3d8 Qz3fa.
Import Qz8e Qz400 Qz3ff Qz3fc Qz3fd Qz3fe.
Local Opaque header_width.
Import Qz402.
Import Qz403 Qz401 Qz404.
Import Qz405.
Import Qz406 Qz3e2.
Import alignment.

Import Qz408 Qz40a Qz409 Qz3d4.
Import Qz40b.
Import Qz422 Qz11.
Import Qz429 Qz424 Qz3c6.
Import Qz2e9 Qz42a Qz423 Qz3e5.
Import Qz42b Qz42c.
Import Qz42d Qz42e Qzcc.
Import Qz42f Qz40c Qz3f6 Qzaf.
Import Qz430 Qz406 Qz407.
Import Qz404 Qzb.
Import Qz431 Qz22 Qz3ab Qz432.
Import Qz433.
Import SourceSemantics.
Import Qz434.
Import Qz435 Qz437.
Import Qz159 Qz438.
Import Qz439.

Import Qz43e Qz3f2.
Theorem leaf_packet_reservation {F} (s t:state 64 F) hp payload ret:
mapped s ->FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->w2n hp<=w2n heap_limit ->has_word s(strlit "payload")payload ->
w2n payload+9<dimword 64 ->evaluate(prepend_header,s)=(Some(panSem.Return ret),t) ->
let bytes:=header_width payload+w2n payload in exists entry fin:state 64 F,
evaluate(buffer_tail,entry)=(Some(panSem.Return ret),fin) /\memory t=memory fin /\
locals entry=(locals s |+ (strlit "hl",ValWord(n2w(header_width payload)))) |+ (strlit "buf",ValWord hp) /\
mapped entry /\w2n hp+bytes<=w2n heap_limit /\memory entry=memory s /\be entry=be s.
Proof.
intros Map Hp Fit Pay PS E bytes.
destruct(header_measure_entry s t payload ret Map Pay E) as (h & last & Fill & Out & Loc & Mh & G & MemH & BEh).
assert(Keys:has_word h(strlit "hl")(n2w(header_width payload)) /\has_word h(strlit "payload")payload).
{ unfold has_word;rewrite Loc,!FLOOKUP_UPDATE;auto. }
destruct Keys as (Hl & Payload).
destruct(returned_bind_state _ _ _ _ _ _ _ _ Fill) as (args & pc & ls & rt & rv & z & fin & A & L & Alloc & Run & Last).
assert(Add:eval h fill_bytes=Some(ValWord(n2w bytes))).
{ unfold fill_bytes;cbn [eval extra.OPT_MMAP];rewrite Hl,Payload.
change(Some(@ValWord 64(n2w(header_width payload)+(payload+n2w 0))%w)=Some(ValWord(n2w bytes)));
rewrite(proj1 WORD_ADD_0);rewrite <-(n2w_w2n payload) at 2;rewrite word_add_n2w;reflexivity. }
cbn [extra.OPT_MMAP] in A;rewrite Add in A;injection A as <-.
rewrite(proj1 Mh) in L.
pose proof(evaluate_invariants _ _ _ _ Alloc) as (_ & _ & BE & _).
pose proof(mapped_preserved _ _ _ _ Alloc Mh) as Mz.
destruct(unary_entry_value _ _ _ _ _ _ _ _ alloc_lookup_fields L) as (m & [= <-] & Key & ->).
destruct(heap_alloc_return (set_locals ls(dec_clock h)) z (n2w bytes) _ (proj1 Mh) Key Alloc) as (p & Gp & Room & Limit & -> & Mem & _).
change(FLOOKUP(globals h)(strlit "heap_ptr")=Some(ValWord p)) in Gp;rewrite G,Hp in Gp;injection Gp as <-.
specialize(Room Fit);assert(Small:bytes<dimword 64) by(unfold bytes;pose proof(header_width_bounds payload);lia).
rewrite w2n_n2w,N.mod_small in Room by exact Small.
lazymatch type of Run with evaluate(_,?st)=_=>set(entry:=st) in Run end.
exists entry,fin;split;[exact Run|split;[rewrite Out,Last;reflexivity|split;[unfold entry;cbn [set_var set_locals locals];rewrite Loc;reflexivity|split;[exact Mz|split;[lia|split;[exact(eq_trans Mem MemH)|exact(eq_trans BE BEh)]]]]]].
Qed.
End Qz726.

Module Qz727.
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

Import Qz343 Qz1cc Qz1cb Qz76 Qz9b Qzb0 Qz1d4 Qz3bb Qz258 ProtectedGlobal Qzed.
Import Qz3be.
Import Qz3c0 Qz3bc Qzb4 Qz9d Qz9c Qz3c1.
Import Qzd6 Qzd7 Qzb5 Qzb6 Qzbf Qzaf Qzbc Qzaa Qzc7 Qzc6.
Import Qz3c2 Qz3c3 Qzc8 Qz1d6.
Import Qz3c4.
Import Qz3c5 Qz3c7 Qz3c9.
Import Qz3ca Qz3cb.
Import Qz3cc Qz1f1 Qz3cd Qz24e Qz348.
Import Qz3ce Qz208.
Import Qz3d0.
Import Qz3d3 Qz3d1 Qzd5 Qz3b0.
Import Qz3d6 Qz3d4 Qz3d5.
Import Qz18a Qz14a.
Import Qz13b Qz1b8.
Import Qz3d8 Qz3fa.
Import Qz8e Qz400 Qz3ff Qz3fc Qz3fd Qz3fe.
Local Opaque header_width.
Import Qz402.
Import Qz403 Qz401 Qz404.
Import Qz405.
Import Qz406 Qz3e2.
Import alignment.

Import Qz408 Qz40a Qz409 Qz3d4.
Import Qz40b Qz726.
Import Qz422 Qz11.
Import Qz429 Qz424 Qz3c6.
Import Qz2e9 Qz42a Qz423 Qz3e5.
Import Qz42b Qz42c.
Import Qz42d Qz42e Qzcc.
Import Qz42f Qz40c Qz3f6 Qzaf.
Import Qz430 Qz406 Qz407.
Import Qz404 Qzb.
Import Qz431 Qz22 Qz3ab Qz432.
Import Qz433.
Import SourceSemantics.
Import Qz434.
Import Qz435 Qz437.
Import Qz159 Qz438.
Import Qz439.
Import Qz444.
Import Qz445 Qz446 Qz447 Qz3f2.
Import Qz40b.
Theorem protected_leaf_packet {F} (s t:state 64 F) frame node hp payload compact clen cf value vlen vf ret:
mapped s ->FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->w2n hp<=w2n heap_limit ->holds frame(memory s) ->
has_word s(strlit "node")node ->has_word s(strlit "k")(n2w 1) ->has_word s(strlit "payload")payload ->
has_word s(strlit "cbuf")compact ->has_word s(strlit "clen")clen ->
first_at s compact clen cf ->first_at s value vlen vf ->eval s(leaf_field 48)=Some(ValWord value) ->eval s(leaf_field 56)=Some(ValWord vlen) ->
(forall a,packet_sources node compact value clen vlen a ->w2n a+8<=w2n hp) ->
w2n payload=string_width clen cf+string_width vlen vf ->w2n payload+9<dimword 64 ->w2n clen+9<dimword 64 ->w2n vlen+9<dimword 64 ->
outside_packet frame hp ->~cells frame(node+n2w 8)%w ->~cells frame(node+n2w 16)%w ->evaluate(prepend_header,s)=(Some(panSem.Return ret),t) ->
holds frame(memory t).
Proof.
intros M Hp Fit Own Node Kind Pay C Cl CF VF V L Sep Sum Size CS VS Out C8 C16 E.
destruct(leaf_packet_reservation s t hp payload ret M Hp Fit Pay Size E) as
(entry & fin & Body & MemOut & Loc & Me & Limit & Mem & BE).
assert(K:has_word entry(strlit "node")node /\has_word entry(strlit "k")(n2w 1) /\has_word entry(strlit "buf")hp /\
has_word entry(strlit "hl")(n2w(header_width payload)) /\has_word entry(strlit "payload")payload /\has_word entry(strlit "cbuf")compact /\has_word entry(strlit "clen")clen).
{ unfold has_word;rewrite Loc,!FLOOKUP_UPDATE;auto 8. }
destruct K as (N & KindE & B & H & PayE & Ce & ClE).
assert(D:memaddrs entry=memaddrs s) by(rewrite(proj2 M),(proj2 Me);reflexivity).
assert(Field:forall i,eval entry(leaf_field i)=eval s(leaf_field i)) by(intro;apply(leaf_field_frame s entry node _ Node N D);rewrite Mem;reflexivity).
assert(First:forall ptr len raw,first_at s ptr len raw ->first_at entry ptr len raw) by(intros;apply(first_at_frame s entry _ _ _ D BE);[rewrite Mem;reflexivity|assumption]).
assert(Room:w2n hp+header_width payload+string_width clen cf+128<dimword 64)
by(change(w2n heap_limit) with 2952790016 in Limit;change(dimword 64) with 18446744073709551616;lia).
destruct(leaf_buffer_effect entry fin node hp payload compact clen cf value vlen vf ret Me N KindE B H PayE Ce ClE (First _ _ _ CF)(First _ _ _ VF)
(eq_trans(Field 48)V)(eq_trans(Field 56)L) Sep CS VS Room Body) as (_ & _ & _ & Keep).
rewrite MemOut;apply(holds_local frame (memory s)(memory fin));[|exact Own].
intros a Live;rewrite Keep;[rewrite Mem;reflexivity|congruence|congruence|specialize(Out a Live);lia].
Qed.
End Qz727.

Module Qz728.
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

Import Qz343 Qz1cc Qz1cb Qz76 Qz9b Qzb0 Qz1d4 Qz3bb Qz258 ProtectedGlobal Qzed.
Import Qz3be.
Import Qz3c0 Qz3bc Qzb4 Qz9d Qz9c Qz3c1.
Import Qzd6 Qzd7 Qzb5 Qzb6 Qzbf Qzaf Qzbc Qzaa Qzc7 Qzc6.
Import Qz3c2 Qz3c3 Qzc8 Qz1d6.
Import Qz3c4.
Import Qz3c5 Qz3c7 Qz3c9.
Import Qz3ca Qz3cb.
Import Qz3cc Qz1f1 Qz3cd Qz24e Qz348.
Import Qz3ce Qz208.
Import Qz3d0.
Import Qz3d3 Qz3d1 Qzd5 Qz3b0.
Import Qz3d6 Qz3d4 Qz3d5.
Import Qz18a Qz14a.
Import Qz13b Qz1b8.
Import Qz3d8 Qz3fa.
Import Qz8e Qz400 Qz3ff Qz3fc Qz3fd Qz3fe.
Local Opaque header_width.
Import Qz402.
Import Qz403 Qz401 Qz404.
Import Qz405.
Import Qz406 Qz3e2.
Import alignment.

Import Qz408 Qz40a Qz409 Qz3d4.
Import Qz40b Qz726.
Import Qz422 Qz11.
Import Qz429 Qz424 Qz3c6.
Import Qz2e9 Qz42a Qz423 Qz3e5.
Import Qz42b Qz42c.
Import Qz42d Qz42e Qzcc.
Import Qz42f Qz40c Qz3f6 Qzaf.
Import Qz430 Qz406 Qz407.
Import Qz404 Qzb.
Import Qz431 Qz22 Qz3ab Qz432.
Import Qz433.
Import SourceSemantics.
Import Qz434.
Import Qz435 Qz437.
Import Qz159 Qz438.
Import Qz439.
Import Qz444.
Import Qz445 Qz446 Qz447 Qz3f2.
Import Qz40b.
Import Qz41b Qz419 Qz727 Qz3e3 Qz3e1 Qz3e5.
Theorem leaf_finish_frame_rule {F} (s t:state 64 F) frame fr node hp ret:
mapped s ->FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->has_word s(strlit "node")node ->has_word s(strlit "fr")fr ->
finish_leaf_data s fr node ->holds frame(memory s) ->outside_packet frame hp ->~cells frame(node+n2w 8)%w ->~cells frame(node+n2w 16)%w ->
evaluate(function_body guestFn__node_rlp_finish,s)=(Some(panSem.Return ret),t) ->holds frame(memory t).
Proof.
intros Map Hp Node Fr (base & payload & compact & clen & cf & value & vlen & vf & Hb & Fit & Tag & Payload & Compact & Length & CF & VF & Ptr & Size & Pd & Ld & Sep & Before & CS & VS & PS & Sum) Own Outside C8 C16 Run.
rewrite Hp in Hb;injection Hb as <-.
assert(Fields:forall i w,memory s(node+n2w i)%w=panSem.Word w ->memaddrs s(node+n2w i)%w ->eval s(leaf_field i)=Some(ValWord w)).
{ intros i w Cell Dom;unfold leaf_field;cbn [eval];rewrite(increment_eval s _ _ _ Node);cbn [ValWord mem_load mem_load_f];destruct(classical_dec _);[rewrite Cell;reflexivity|contradiction]. }
destruct(returned_decl _ _ _ _ _ _ _ Run) as (k & u & Read & A & ->).
assert(Ek:k=ValWord(n2w 1)) by(apply(actual_frame_value s _ node 0 _ _ Node);[rewrite(proj1 WORD_ADD_0);exact Tag|exact Read]);subst k.
destruct(returned_decl _ _ _ _ _ _ _ A) as (pay & v & Rp & B & ->).
destruct(returned_decl _ _ _ _ _ _ _ B) as (buf & w & Rc & D & ->).
destruct(returned_decl _ _ _ _ _ _ _ D) as (len & last & Rl & E & ->).
assert(Vp:pay=ValWord payload).
{ lazymatch type of Rp with eval ?st _=_=>eapply(actual_frame_value st (strlit "fr") fr 40 payload pay);[|exact Payload|exact Rp] end.
unfold has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Fr. }
subst pay.
assert(Vb:buf=ValWord compact).
{ lazymatch type of Rc with eval ?st _=_=>eapply(actual_frame_value st (strlit "fr") fr 24 compact buf);[|exact Compact|exact Rc] end.
unfold has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Fr. }
subst buf.
assert(Vl:len=ValWord clen).
{ lazymatch type of Rl with eval ?st _=_=>eapply(actual_frame_value st (strlit "fr") fr 32 clen len);[|exact Length|exact Rl] end.
unfold has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Fr. }
subst len;lazymatch type of E with evaluate(_,?st)=_=>set(entry:=st) in E end.
change(evaluate(Seq(when_tag 2 extension_sizes)(Seq(when_tag 3 branch_sizes)prepend_header),entry)=(Some(panSem.Return ret),last)) in E.
destruct(seq_return_after _ _ _ _ _ (fun a b v R=>ordinary_or_raise_sound (when_tag 2 extension_sizes) eq_refl a b (Some(panSem.Return v)) R) E) as (mid & Ext & Later).
assert(Keys:has_word entry(strlit "node")node /\has_word entry(strlit "k")(n2w 1) /\has_word entry(strlit "payload")payload /\
has_word entry(strlit "cbuf")compact /\has_word entry(strlit "clen")clen).
{ unfold entry,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto 8. }
destruct Keys as (Ne & K & Pa & Co & Cl).
pose proof(skip_leaf_measure _ _ _ _ (or_introl eq_refl) K Ext) as ->.
destruct(seq_return_after _ _ _ _ _ (fun a b v R=>ordinary_or_raise_sound (when_tag 3 branch_sizes) eq_refl a b (Some(panSem.Return v)) R) Later) as (mid & Branch & Header).
pose proof(skip_leaf_measure _ _ _ _ (or_intror eq_refl) K Branch) as ->.
assert(Fi:forall i,eval entry(leaf_field i)=eval s(leaf_field i)) by(intro;apply(leaf_field_frame s entry node i Node Ne);reflexivity).
exact(protected_leaf_packet entry last frame node hp payload compact clen cf value vlen vf ret Map Hp Fit Own Ne K Pa Co Cl CF VF
(eq_trans(Fi 48)(Fields 48 value Ptr Pd))(eq_trans(Fi 56)(Fields 56 vlen Size Ld)) Sep Sum PS CS VS Outside C8 C16 Header).
Qed.
End Qz728.

Module Qz729.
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

Import Qz343 Qz1cc Qz1cb Qz76 Qz9b Qzb0 Qz1d4 Qz3bb Qz258 ProtectedGlobal Qzed.
Import Qz3be.
Import Qz3c0 Qz3bc Qzb4 Qz9d Qz9c Qz3c1.
Import Qzd6 Qzd7 Qzb5 Qzb6 Qzbf Qzaf Qzbc Qzaa Qzc7 Qzc6.
Import Qz3c2 Qz3c3 Qzc8 Qz1d6.
Import Qz3c4.
Import Qz3c5 Qz3c7 Qz3c9.
Import Qz3ca Qz3cb.
Import Qz3cc Qz1f1 Qz3cd Qz24e Qz348.
Import Qz3ce Qz208.
Import Qz3d0.
Import Qz3d3 Qz3d1 Qzd5 Qz3b0.
Import Qz3d6 Qz3d4 Qz3d5.
Import Qz18a Qz14a.
Import Qz13b Qz1b8.
Import Qz3d8 Qz3fa.
Import Qz8e Qz400 Qz3ff Qz3fc Qz3fd Qz3fe.
Local Opaque header_width.
Import Qz402.
Import Qz403 Qz401 Qz404.
Import Qz405.
Import Qz406 Qz3e2.
Import alignment.
Import Qz407.
Import Qz408 Qz40a Qz409 Qz3d4.
Import Qz40b.
Import Qz3df Qz3e3 Qz400.
Import Qz3e6.
Import Qz3ea Qz40d Qz40e.
Import Qz40f Qz3e7 Qz3e9 Qz3ec.
Import Qz410.
Import Qz411 Qz412 Qz413.
Import Qz416 Qz41b.
Import Qzb2 Qzf2 Qz419 Qzcb Qz384 Qz41c Qz41e Qz41d Qz3f3 Qz3f0 Qzf5 Qz3aa Qz3f4.
Import Qz40c Qz3e0 Qz3f5 Qz3ed Qz3f1 Qz414.
Import Qz41f Qz44d Qz451 Qz44f Qz44e Qz44b.
Import Qz3c6 Qz43a Qz41a Qz452 Qz442 Qz44a Qz3e5.
Import Qz434 Qz725 Qz728 Qz42a Qz422 Qz42f Qz430 Qz435.
Definition finish_child_slot (m:word_heap) node child:=
(m node=panSem.Word(n2w 2) /\m(node+n2w 48)%w=panSem.Word child) \/
(m node=panSem.Word(n2w 3) /\exists i,i<16 /\m(slot_address node i)=panSem.Word child).
Definition caller_finish_permission {F} (s:state 64 F) node frame:=
(forall hp,FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->outside_packet frame hp) /\
~cells frame(node+n2w 8)%w /\~cells frame(node+n2w 16)%w /\
(memory s node<>panSem.Word(n2w 1) ->forall st pad,
FLOOKUP(globals s)(strlit "keccak_st")=Some(ValWord st) ->FLOOKUP(globals s)(strlit "keccak_pad")=Some(ValWord pad) ->
disjoint_cells(cells frame)(overlaps_bytes(w2n st)200) /\disjoint_cells(cells frame)(overlaps_bytes(w2n pad)136)) /\
(forall child,finish_child_slot(memory s)node child ->needs_digest child(child_tag s child)(child_length s child) ->~cells frame(child+n2w 24)%w).
Theorem node_finish_frame_rule {F} (s t:state 64 F) node fr outer ret:
mapped s ->has_word s(strlit "fr")fr ->has_word s(strlit "node")node ->finish_data s fr node ->
caller_finish_permission s node outer ->holds outer(memory s) ->
evaluate(function_body guestFn__node_rlp_finish,s)=(Some(panSem.Return ret),t) ->holds outer(memory t).
Proof.
intros Map Fr Node Info (Outside & O8 & O16 & Scratch & ChildSlot) Own Run.
assert(Field:forall i w,memory s(node+n2w i)%w=panSem.Word w ->memaddrs s(node+n2w i)%w ->eval s(leaf_field i)=Some(ValWord w)).
{ intros i w Cell Dom;unfold leaf_field;cbn [eval];rewrite(increment_eval s _ _ _ Node);cbn [ValWord mem_load mem_load_f];destruct(classical_dec _);[rewrite Cell;reflexivity|contradiction]. }
destruct Info as [Leaf|[Ext|Branch]].
- pose proof Leaf as D;destruct D as (hp & payload & compact & clen & cf & value & vlen & vf & Hp & Rest).
exact(leaf_finish_frame_rule s t outer fr node hp ret Map Hp Node Fr Leaf Own (Outside _ Hp) O8 O16 Run).
- destruct Ext as (hp & fp & sp & st & pad & compact & clen & cf & child & tag & len & P & Ord & StG & Pg & Kind & Pay & Comp & Len & First & Before & Ptr & Pm & Tag & Length & Outside0 & As & Ap & Rs & Rp & St & Pad & Digest & Small & Size & C8 & C16).
set(frame:=saved_extension_cells(memory s)node child).
assert(Obs:forall m,holds frame m ->m(node+n2w 48)%w=memory s(node+n2w 48)%w /\m child=panSem.Word tag /\m(child+n2w 16)%w=panSem.Word len).
{ intros m H;rewrite <-Tag,<-Length;repeat split;apply H;left;unfold extension_cells;cbn;auto. }
assert(BaseOwn:holds frame(memory s)) by(intros a _;reflexivity).
destruct(Scratch ltac:(rewrite Kind;discriminate) st pad StG Pg) as (OS & OP).
assert(ChildSafe:needs_digest child tag len ->~cells outer(child+n2w 24)%w).
{ intros Need;apply(ChildSlot child (or_introl(conj Kind Ptr)));unfold child_tag,child_length;rewrite Tag,Length;exact Need. }
destruct(finish_extension_frame s t (observe_both frame outer) fr node hp fp sp st pad compact clen cf child tag len ret Map P Ord
(conj BaseOwn Own) StG Pg Node Fr Kind Pay Comp Len First Before (Field 48 child Ptr Pm)
ltac:(intros m [Base X];exact(Obs m Base)) (combined_outside _ _ _ Outside0 (Outside _ (proj1 P))) As Ap Rs Rp
(combined_disjoint _ _ _ St OS)(combined_disjoint _ _ _ Pad OP)
ltac:(intros Need;destruct(Digest Need) as (Dom & Safe & Sep);exact(conj Dom(conj Safe(combined_excludes _ _ _ Sep (ChildSafe Need)))))
Small Size (combined_excludes _ _ _ C8 O8)(combined_excludes _ _ _ C16 O16) Run) as (_ & _ & _ & _ & _ & Keep);exact Keep.
- destruct Branch as (hp & fp & sp & st & pad & child & tag & len & value & vlen & vf & P & Ord & StG & Pg & Tag & Initial & Small & Ptr & Len & Pm & Lm & First & Below & Size & C8 & C16 & Table & Reads & As & Ap & Rs & Rp & St & Pad & Hash).
set(frame:=saved_branch_cells(memory s)node child tag value vlen).
assert(BaseOwn:holds frame(memory s)) by(intros a _;reflexivity).
destruct(Scratch ltac:(rewrite Tag;discriminate) st pad StG Pg) as (OS & OP).
assert(SafeChild:forall i,i<16 ->needs_digest(child i)(tag i)(len i) ->~cells outer(child i+n2w 24)%w).
{ intros i I Need;destruct(Reads i I) as (PtrI & Fields);destruct Need as (N & T & Large).
destruct(Fields N) as (Tg & Ln);apply(ChildSlot _ (or_intror(conj Tag(ex_intro _ i(conj I PtrI))))).
unfold child_tag,child_length;rewrite Tg,(Ln T);exact(conj N(conj T Large)). }
destruct(finish_branch_frame s t (observe_both frame outer) fr node hp fp sp st pad child tag len value vlen vf ret
Map P Ord StG Pg Node Fr Tag Initial Small (Field 160 value Ptr Pm)(Field 168 vlen Len Lm) First
ltac:(intros m [H _] a Src;apply H;right;left;exact Src)
(combined_outside _ _ _ (saved_branch_outside _ _ _ _ _ _ _ Below) (Outside _ (proj1 P))) (conj BaseOwn Own)
Size (combined_excludes _ _ _ C8 O8)(combined_excludes _ _ _ C16 O16) Table
ltac:(intros m [H _];exact(saved_branch_reads _ _ _ _ _ _ _ Reads m H)) As Ap Rs Rp (combined_disjoint _ _ _ St OS)(combined_disjoint _ _ _ Pad OP)
ltac:(intros i I Need;destruct(Hash i I Need) as (Dom & Safe & Sep);exact(conj Dom(conj Safe(combined_excludes _ _ _ Sep (SafeChild i I Need)))))
Run) as (_ & _ & _ & _ & _ & Keep);exact Keep.
Qed.
End Qz729.

Module Qz72a.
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

Import Qz343 Qz1cc Qz1cb Qz76 Qz9b Qzb0 Qz1d4 Qz3bb Qz258 ProtectedGlobal Qzed.
Import Qz3be.
Import Qz3c0 Qz3bc Qzb4 Qz9d Qz9c Qz3c1.
Import Qzd6 Qzd7 Qzb5 Qzb6 Qzbf Qzaf Qzbc Qzaa Qzc7 Qzc6.
Import Qz3c2 Qz3c3 Qzc8 Qz1d6.
Import Qz3c4.
Import Qz3c5 Qz3c7 Qz3c9.
Import Qz3ca Qz3cb.
Import Qz3cc Qz1f1 Qz3cd Qz24e Qz348.
Import Qz3ce Qz208.
Import Qz3d0.
Import Qz3d3 Qz3d1 Qzd5 Qz3b0.
Import Qz3d6 Qz3d4 Qz3d5.
Import Qz18a Qz14a.
Import Qz13b Qz1b8.
Import Qz3d8 Qz3fa.
Import Qz8e Qz400 Qz3ff Qz3fc Qz3fd Qz3fe.
Local Opaque header_width.
Import Qz402.
Import Qz403 Qz401 Qz404.
Import Qz405.
Import Qz406 Qz3e2.
Import alignment.
Import Qz407.
Import Qz408 Qz40a Qz409 Qz3d4.
Import Qz40b.
Import Qz3df Qz3e3 Qz400.
Import Qz3e6.
Import Qz3ea Qz40d Qz40e.
Import Qz40f Qz3e7 Qz3e9 Qz3ec.
Import Qz410.
Import Qz411 Qz412 Qz413.
Import Qz416 Qz41b.
Import Qzb2 Qzf2 Qz419 Qzcb Qz384 Qz41c Qz41e Qz41d Qz41a Qz3f3 Qz3f0 Qzf5 Qz3aa Qz3f4.
Import Qz40c Qz3e0 Qz3f5 Qz3ed Qz3f1 Qz414.
Import Qz41f Qz44d Qz451 Qz44f Qz44e Qz44b.
Import Qz452.
Definition saved_compact {F} (s:state 64 F) (fr hp:word64)(extra:N):=
exists compact clen cf,memory s(fr+n2w 24)%w=panSem.Word compact /\memory s(fr+n2w 32)%w=panSem.Word clen /\
memory s(fr+n2w 40)%w=panSem.Word(n2w(string_width clen cf+extra)) /\first_at s compact clen cf /\
((n2w 0<+clen)%w=true ->w2n(byte_align compact)+8<=w2n hp) /\w2n clen<=heapEnd+2.
Definition saved_leaf {F} (s:state 64 F) fr hp node:=exists value vlen vf,
memory s(node+n2w 48)%w=panSem.Word value /\memory s(node+n2w 56)%w=panSem.Word vlen /\first_at s value vlen vf /\saved_compact s fr hp (string_width vlen vf).
Definition ready_node {F} (s:state 64 F) fr node:=exists hp fp sp,
arena_pointers s hp fp sp /\ordered_arenas hp fp sp /\
((leaf_input s hp node /\saved_leaf s fr hp node) \/exists st pad,
FLOOKUP(globals s)(strlit "keccak_st")=Some(ValWord st) /\FLOOKUP(globals s)(strlit "keccak_pad")=Some(ValWord pad) /\
((extension_input s node hp st pad /\saved_compact s fr hp 0) \/(branch_input s node hp st pad /\memory s(fr+n2w 40)%w=panSem.Word(n2w 0)))).
Lemma first_at_width_unique {F} (s:state 64 F) ptr len x y:first_at s ptr len x ->first_at s ptr len y ->x=y.
Proof. unfold first_at;destruct((n2w 0<+len)%w);unfold ValWord;congruence. Qed.
Theorem ready_finish_data {F} (s:state 64 F) fr node:ready_node s fr node ->finish_data s fr node.
Proof.
intros(hp & fp & sp & P & Ord & [((v & n & f & Kind & Bound & V & L & DV & DL & First & Below & VS) & (v' & n' & f' & V' & L' & First' & Saved))|(st & pad & Sg & Pg & [[Ext Compact]|[Branch Zero]])]).
- rewrite V in V';injection V' as <-;rewrite L in L';injection L' as <-.
pose proof(first_at_width_unique s v n f f' First First') as <-.
destruct Saved as (buf & clen & cf & Buf & Cl & Pay & CF & Low & CS).
set(count:=string_width clen cf+string_width n f).
assert(Small:count+9<dimword 64) by(unfold count;pose proof(width_room clen cf);pose proof(width_room n f);change heapEnd with 33806089704 in CS,VS;change(dimword 64) with 18446744073709551616;lia).
assert(C:w2n(n2w count:word64)=count) by(rewrite w2n_n2w,N.mod_small;[reflexivity|lia]).
left;exists hp,(n2w count),buf,clen,cf,v,n,f;split;[exact(proj1 P)|split;[exact(proj1(proj2 Ord))|split;[exact Kind|split;[exact Pay|split;[exact Buf|split;[exact Cl|]]]]]].
split;[exact CF|split;[exact First|split;[exact V|split;[exact L|split;[exact DV|split;[exact DL|split]]]]]].
+ intros a [[<-|[<-|[]]]|[[B ->]|[B ->]]];try(apply Low;exact B);try(apply Below;exact B);rewrite frame_slot_offset;pose proof(w2n_lt hp);lia.
+ rewrite C;change heapEnd with 33806089704 in CS,VS;change(dimword 64) with 18446744073709551616 in *;repeat split;lia.
- destruct Ext as (child & tag & len & K & Bound & Ptr & Pd & Tag & Len & Below & As & Ap & Rs & Rp & St & Pad & Digest & C8 & C16).
destruct Compact as (buf & clen & cf & Buf & Cl & Pay & CF & Low & CS);rewrite N.add_0_r in Pay.
right;left;exists hp,fp,sp,st,pad,buf,clen,cf,child,tag,len.
split;[exact P|split;[exact Ord|split;[exact Sg|split;[exact Pg|split;[exact K|split;[exact Pay|]]]]]].
split;[exact Buf|split;[exact Cl|split;[exact CF|split;[exact Low|split;[exact Ptr|split;[exact Pd|split;[exact Tag|split;[exact Len|split]]]]]]]].
+ intros a [Meta|High];[left;apply Below;exact Meta|right;exact High].
+ split;[exact As|split;[exact Ap|split;[exact Rs|split;[exact Rp|split;[exact St|split;[exact Pad|split;[exact Digest|]]]]]]].
pose proof(width_room clen cf);pose proof(ref_width_ceiling child tag len);change heapEnd with 33806089704 in CS;change(dimword 64) with 18446744073709551616;split;[lia|split;[lia|exact(conj C8 C16)]].
- right;right;exact(branch_cells_give_finish s fr node hp fp sp st pad P Ord Sg Pg Zero Branch).
Qed.
End Qz72a.

Module Qz72b.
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

Import Qz343 Qz1cc Qz1cb Qz76 Qz9b Qzb0 Qz1d4 Qz3bb Qz258 ProtectedGlobal Qzed.
Import Qz3be.
Import Qz3c0 Qz3bc Qzb4 Qz9d Qz9c Qz3c1.
Import Qzd6 Qzd7 Qzb5 Qzb6 Qzbf Qzaf Qzbc Qzaa Qzc7 Qzc6.
Import Qz3c2 Qz3c3 Qzc8 Qz1d6.
Import Qz3c4.
Import Qz3c5 Qz3c7 Qz3c9.
Import Qz3ca Qz3cb.
Import Qz3cc Qz1f1 Qz3cd Qz24e Qz348.
Import Qz3ce Qz208.
Import Qz3d0.
Import Qz3d3 Qz3d1 Qzd5 Qz3b0.
Import Qz3d6 Qz3d4 Qz3d5.
Import Qz18a Qz14a.
Import Qz13b Qz1b8.
Import Qz3d8 Qz3fa.
Import Qz8e Qz400 Qz3ff Qz3fc Qz3fd Qz3fe.
Local Opaque header_width.
Import Qz402.
Import Qz403 Qz401 Qz404.
Import Qz405.
Import Qz406 Qz3e2.
Import alignment.
Import Qz407.
Import Qz408 Qz40a Qz409 Qz3d4.
Import Qz40b.
Import Qz3df Qz3e3 Qz400.
Import Qz3e6.
Import Qz3ea Qz40d Qz40e.
Import Qz40f Qz3e7 Qz3e9 Qz3ec.
Import Qz410.
Import Qz411 Qz412 Qz413.
Import Qz416 Qz41b.
Import Qzb2 Qzf2 Qz419 Qzcb Qz384 Qz41c Qz41e Qz41d Qz41a Qz3f3 Qz3f0 Qzf5 Qz3aa Qz3f4.
Import Qz40c Qz3e0 Qz3f5 Qz3ed Qz3f1 Qz414.
Import Qz41f Qz44d Qz451 Qz44f Qz44e Qz44b.
Import Qz452.
Import Qz72a Qz3c6 Qz435.
Definition compact_observations (fr buf clen a:word64):=
In a[(fr+n2w 24)%w;(fr+n2w 32)%w;(fr+n2w 40)%w] \/((n2w 0<+clen)%w=true /\a=byte_align buf).
Definition compact_snapshot (m:word_heap)(fr buf clen:word64):heap_assertion.
Proof.
refine {|cells:=compact_observations fr buf clen;holds:=fun m'=>forall a,compact_observations fr buf clen a ->m' a=m a|}.
intros before after Equal Saved a Live;rewrite(Equal a Live);apply Saved;exact Live.
Defined.
Definition compact_bytes (m:word_heap)(fr:word64):=theWord(m(fr+n2w 24)%w).
Definition compact_length (m:word_heap)(fr:word64):=theWord(m(fr+n2w 32)%w).
Definition frame_snapshot (m:word_heap)(fr:word64):=compact_snapshot m fr(compact_bytes m fr)(compact_length m fr).
Theorem saved_compact_frame {F} (s t:state 64 F) fr hp next extra:
saved_compact s fr hp extra ->w2n hp<=w2n next ->memaddrs t=memaddrs s ->be t=be s ->
holds(frame_snapshot(memory s)fr)(memory t) ->saved_compact t fr next extra.
Proof.
intros(buf & n & f & Buf & Len & Pay & First & Low & Size) G D B Same.
unfold frame_snapshot,compact_bytes,compact_length in Same;rewrite Buf,Len in Same;cbn [theWord] in Same.
assert(Field:forall i,In i[24;32;40] ->memory t(fr+n2w i)%w=memory s(fr+n2w i)%w).
{ intros i [<-|[<-|[<-|[]]]];apply Same;left;cbn;auto. }
exists buf,n,f;rewrite(Field 24 ltac:(cbn;auto)),(Field 32 ltac:(cbn;auto)),(Field 40 ltac:(cbn;auto)).
split;[exact Buf|split;[exact Len|split;[exact Pay|split;[|split;[intros H;specialize(Low H);lia|exact Size]]]]].
destruct((n2w 0<+n)%w) eqn:Pos;[|unfold first_at in *;rewrite Pos in *;exact First].
apply(first_at_frame s t _ _ _ D B);[apply Same;right;auto|exact First].
Qed.
End Qz72b.

Module Qz72c.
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

Import Qz343 Qz1cc Qz1cb Qz76 Qz9b Qzb0 Qz1d4 Qz3bb Qz258 ProtectedGlobal Qzed.
Import Qz3be.
Import Qz3c0 Qz3bc Qzb4 Qz9d Qz9c Qz3c1.
Import Qzd6 Qzd7 Qzb5 Qzb6 Qzbf Qzaf Qzbc Qzaa Qzc7 Qzc6.
Import Qz3c2 Qz3c3 Qzc8 Qz1d6.
Import Qz3c4.
Import Qz3c5 Qz3c7 Qz3c9.
Import Qz3ca Qz3cb.
Import Qz3cc Qz1f1 Qz3cd Qz24e Qz348.
Import Qz3ce Qz208.
Import Qz3d0.
Import Qz3d3 Qz3d1 Qzd5 Qz3b0.
Import Qz3d6 Qz3d4 Qz3d5.
Import Qz18a Qz14a.
Import Qz13b Qz1b8.
Import Qz3d8 Qz3fa.
Import Qz8e Qz400 Qz3ff Qz3fc Qz3fd Qz3fe.
Local Opaque header_width.
Import Qz402.
Import Qz403 Qz401 Qz404.
Import Qz405.
Import Qz406 Qz3e2.
Import alignment.
Import Qz407.
Import Qz408 Qz40a Qz409 Qz3d4.
Import Qz40b.
Import Qz3df Qz3e3 Qz400.
Import Qz3e6.
Import Qz3ea Qz40d Qz40e.
Import Qz40f Qz3e7 Qz3e9 Qz3ec.
Import Qz410.
Import Qz411 Qz412 Qz413.
Import Qz416 Qz41b.
Import Qzb2 Qzf2 Qz419 Qzcb Qz384 Qz41c Qz41e Qz41d Qz3f3 Qz3f0 Qzf5 Qz3aa Qz3f4.
Import Qz40c Qz3e0 Qz3f5 Qz3ed Qz3f1 Qz414.
Import Qz41f Qz44d Qz451 Qz44f Qz44e Qz44b.
Import Qz3c6 Qz43a Qz41a Qz452 Qz442 Qz44a Qz3e5.
Import Qz434 Qz725 Qz728 Qz42a Qz422 Qz42f Qz430 Qz435.
Import Qz729 Qz72b Qz72a Qz432 Qz383 Qz382.


Theorem finish_call_frame_rule {F} (s t:state 64 F) fr node outer:
mapped s ->has_word s(strlit "top")fr ->has_word s(strlit "nd")node ->finish_data s fr node ->
caller_finish_permission s node outer ->holds outer(memory s) ->evaluate(fill_finish_call,s)=(None,t) ->holds outer(memory t).
Proof.
intros M Top Nd Data Perm Own Call;destruct(ordinary_call_exit _ _ _ _ _ Call Logic.I) as (vs & pc & ls & rt & ret & z & Args & L & Run & _ & ->).
change(extra.OPT_MMAP(eval s)[Var Local(strlit "top");Var Local(strlit "nd")]=Some vs) in Args.
cbn [extra.OPT_MMAP eval] in Args;rewrite Top,Nd in Args;injection Args as <-.
change(lookup_code(code s)(strlit "_node_rlp_finish")[ValWord fr;ValWord node]=Some(pc,(ls,rt))) in L.
rewrite(proj1 M) in L;destruct(two_word_lookup _ _ _ _ _ _ _ _ _ _ finish_lookup_fields L) as [-> [-> ->]].
lazymatch type of Run with evaluate(_,?st)=_=>set(entry:=st) in Run end.
exact(node_finish_frame_rule entry z node fr outer ret M eq_refl eq_refl Data Perm Own Run).
Qed.
End Qz72c.

Module Qz72d.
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

Import Qz343 Qz1cc Qz1cb Qz76 Qz9b Qzb0 Qz1d4 Qz3bb Qz258 ProtectedGlobal Qzed.
Import Qz3be.
Import Qz3c0 Qz3bc Qzb4 Qz9d Qz9c Qz3c1.
Import Qzd6 Qzd7 Qzb5 Qzb6 Qzbf Qzaf Qzbc Qzaa Qzc7 Qzc6.
Import Qz3c2 Qz3c3 Qzc8 Qz1d6.
Import Qz3c4.
Import Qz3c5 Qz3c7 Qz3c9.
Import Qz3ca Qz3cb.
Import Qz3cc Qz1f1 Qz3cd Qz24e Qz348.
Import Qz3ce Qz208.
Import Qz3d0.
Import Qz3d3 Qz3d1 Qzd5 Qz3b0.
Import Qz3d6 Qz3d4 Qz3d5.
Import Qz18a Qz14a.
Import Qz13b Qz1b8.
Import Qz3d8 Qz3fa.
Import Qz8e Qz400 Qz3ff Qz3fc Qz3fd Qz3fe.
Local Opaque header_width.
Import Qz402.
Import Qz403 Qz401 Qz404.
Import Qz405.
Import Qz406 Qz3e2.
Import alignment.
Import Qz407.
Import Qz408 Qz40a Qz409 Qz3d4.
Import Qz40b.
Import Qz3df Qz3e3 Qz400.
Import Qz3e6.
Import Qz3ea Qz40d Qz40e.
Import Qz40f Qz3e7 Qz3e9 Qz3ec.
Import Qz410.
Import Qz411 Qz412 Qz413.
Import Qz416 Qz41b.
Import Qzb2 Qzf2 Qz419 Qzcb Qz384 Qz41c Qz41e Qz41d Qz3f3 Qz3f0 Qzf5 Qz3aa Qz3f4.
Import Qz40c Qz3e0 Qz3f5 Qz3ed Qz3f1 Qz414.
Import Qz41f Qz44d Qz451 Qz44f Qz44e Qz44b.
Import Qz3c6 Qz43a Qz41a Qz452 Qz442 Qz44a Qz3e5.
Import Qz434 Qz725 Qz728 Qz42a Qz422 Qz42f Qz430 Qz435.
Import Qz729 Qz72b Qz72a Qz432 Qz383 Qz382.
Definition existing_finish_writes {F} (s:state 64 F) node (a:word64):=
a=(node+n2w 8)%w \/a=(node+n2w 16)%w \/
(memory s node<>panSem.Word(n2w 1) /\exists st pad,FLOOKUP(globals s)(strlit "keccak_st")=Some(ValWord st) /\
FLOOKUP(globals s)(strlit "keccak_pad")=Some(ValWord pad) /\(overlaps_bytes(w2n st)200 a \/overlaps_bytes(w2n pad)136 a)) \/
(exists child,finish_child_slot(memory s)node child /\needs_digest child(child_tag s child)(child_length s child) /\a=(child+n2w 24)%w).
Lemma finish_writes_permission {F} (s:state 64 F) node frame:
(forall hp,FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->outside_packet frame hp) ->
disjoint_cells(cells frame)(existing_finish_writes s node) ->caller_finish_permission s node frame.
Proof.
intros Outside Apart;split;[exact Outside|split;[intros Live;apply(Apart _ Live);left;reflexivity|split]].
- intros Live;apply(Apart _ Live);right;left;reflexivity.
- split.
+ intros K st pad S P;split;intros a Live Over;apply(Apart _ Live);right;right;left;split;try exact K;exists st,pad;auto 6.
+ intros child Slot Need Live;apply(Apart _ Live);right;right;right;exists child;auto.
Qed.
End Qz72d.

Module Qz72e.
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

Import Qz343 Qz1cc Qz1cb Qz76 Qz9b Qzb0 Qz1d4 Qz3bb Qz258 ProtectedGlobal Qzed.
Import Qz3be.
Import Qz3c0 Qz3bc Qzb4 Qz9d Qz9c Qz3c1.
Import Qzd6 Qzd7 Qzb5 Qzb6 Qzbf Qzaf Qzbc Qzaa Qzc7 Qzc6.
Import Qz3c2 Qz3c3 Qzc8 Qz1d6.
Import Qz3c4.
Import Qz3c5 Qz3c7 Qz3c9.
Import Qz3ca Qz3cb.
Import Qz3cc Qz1f1 Qz3cd Qz24e Qz348.
Import Qz3ce Qz208.
Import Qz3d0.
Import Qz3d3 Qz3d1 Qzd5 Qz3b0.
Import Qz3d6 Qz3d4 Qz3d5.
Import Qz18a Qz14a.
Import Qz13b Qz1b8.
Import Qz3d8 Qz3fa.
Import Qz8e Qz400 Qz3ff Qz3fc Qz3fd Qz3fe.
Local Opaque header_width.
Import Qz402.
Import Qz403 Qz401 Qz404.
Import Qz405.
Import Qz406 Qz3e2.
Import alignment.
Import Qz407.
Import Qz408 Qz40a Qz409 Qz3d4.
Import Qz40b.
Import Qz3df Qz3e3 Qz400.
Import Qz3e6.
Import Qz3ea Qz40d Qz40e.
Import Qz40f Qz3e7 Qz3e9 Qz3ec.
Import Qz410.
Import Qz411 Qz412 Qz413.
Import Qz416 Qz41b.
Import Qzb2 Qz419 Qzcb Qz41c Qz41e Qz3f3 Qz3f0 Qzf5 Qz3aa Qz3f4.
Import Qz40c Qz3e0 Qz3f5 Qz3ed Qz414.
Import Qz41f Qz44d Qz451 Qz44f Qz44e Qz44b.
Import Qz3c6 Qz43a Qz41a Qz452 Qz442 Qz44a Qz3e5.
Import Qz434 Qz725 Qz728 Qz42a Qz422 Qz42f Qz430 Qz435.
Import Qz729 Qz72b Qz72a Qz432 Qz383 Qz382.
Import Qz9a Qzc1 Qz3f6 Qz3f1 Qz41d Qz384 Qzff Qzf2 Qz2e9.
Example scratch_alloc_keeps_heap:call_global_check(strlit "heap_ptr")(preserves_key(strlit "heap_ptr")4)(function_body guestFn_scratch_alloc)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma walk_allocator_floor {F} low:@credit_env(allocated_through low) F walk_allocator.
Proof.
intros f Checked vs pc ls rt L s t value Map Floor Run;apply bool_decide_spec in Checked;destruct Checked as [->| ->].
- exact(allocator_heap_floor low (strlit "alloc") eq_refl vs pc ls rt L s t value Map Floor Run).
- destruct(unary_entry_value _ _ _ _ _ _ _ _ scratch_lookup_sized L) as (n & Args & Arg & ->).
destruct Floor as (hp & Hp & Bounds);exists hp;split;[|exact Bounds].
rewrite(full_globals_sound _ _ (preserves_key_sound _ 4) _ scratch_alloc_keeps_heap (set_locals ls s) t _ (proj1 Map) Run);exact Hp.
Qed.
Lemma walk_helper_floor {F} low:@credit_env(allocated_through low) F walk_helpers.
Proof. exact(fold_property add_arena_routine (@credit_env(allocated_through low) F)
(@extend_credit_env(allocated_through low)(unrelated_heap_floor low)F) fill_helpers walk_allocator (walk_allocator_floor low)). Qed.
Theorem walk_heap_monotone {F} p (s t:state 64 F) hp r:arena_check walk_helpers p=true ->mapped s ->
FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->w2n hp<=w2n heap_limit ->
evaluate(p,s)=(r,t) ->successful r ->exists next,FLOOKUP(globals t)(strlit "heap_ptr")=Some(ValWord next) /\w2n hp<=w2n next<=w2n heap_limit.
Proof.
intros Ch M Hp Fit E Ok;apply(credit_check_sound _ (unrelated_heap_floor(w2n hp)) _ (walk_helper_floor(w2n hp)) p Ch s t r M);[exists hp;exact(conj Hp(conj(N.le_refl _) Fit))|exact E|exact Ok].
Qed.
End Qz72e.

Module Qz72f.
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
Import alignment.
Import Qz44b Qz44d Qz3c6 Qz422 Qz430.
Import HostMemory.
Import SourceSemantics.
Import Qz41a Qz432 Qz383 Qz723 Qz724 Qz72c Qz72d Qz729 Qz72a Qz72e Qz42f Qz435.
Lemma finish_low_cell {F} (s t:state 64 F) fr child hp a:
mapped s ->has_word s(strlit "top")fr ->has_word s(strlit "nd")child ->finish_data s fr child ->
FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->w2n a+8<=w2n hp ->
~existing_finish_writes s child a ->evaluate(fill_finish_call,s)=(None,t) ->memory t a=memory s a.
Proof.
intros M Top Nd Data Hp Low Safe Run.
apply(finish_call_frame_rule s t fr child (word_points_to a(memory s a)) M Top Nd Data);[|reflexivity|exact Run].
apply finish_writes_permission.
- intros b B x ->;rewrite Hp in B;injection B as <-;left;exact Low.
- intros x ->;exact Safe.
Qed.
End Qz72f.

Module Qz730.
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
Import alignment.
Import Qz44b Qz44d Qz3c6 Qz422 Qz430.
Import HostMemory.
Import SourceSemantics.
Import Qz41a Qz432 Qz383 Qz723 Qz724 Qz72c Qz72d Qz729 Qz72a Qz72e Qz435.
Import Qz72f Qz41b Qz72b Qz3f5.

Import Qz5ee Qz434 Qz43a Qz439 Qz430 Qz42f.

Import Qz706.
Import list.
Theorem invalidate_node_words {F} (s t:state 64 F) node ret:
has_word s(strlit "nd")node ->evaluate(function_body guestFn_node_invalidate,s)=(Some(panSem.Return ret),t) ->
ret=ValWord(n2w 0) /\globals t=globals s /\
forall a,memory t a=if decide(In a[(node+n2w 8)%w;(node+n2w 16)%w;(node+n2w 24)%w]) then panSem.Word(n2w 0) else memory s a.
Proof.
intros Nd Run;destruct(return_after_store _ _ _ _ _ _ Run) as (x & A & T1).
destruct(return_after_store _ _ _ _ _ _ T1) as (y & B & T2).
destruct(return_after_store _ _ _ _ _ _ T2) as (z & C & End).
destruct(header_store s x _ node 8 (panLang.Const(n2w 0))(n2w 0) Nd eq_refl A) as (L1 & G1 & M1).
assert(Nx:has_word x(strlit "nd")node) by(unfold has_word;rewrite L1;exact Nd).
destruct(header_store x y _ node 16 (panLang.Const(n2w 0))(n2w 0) Nx eq_refl B) as (L2 & G2 & M2).
assert(Ny:has_word y(strlit "nd")node) by(unfold has_word;rewrite L2,L1;exact Nd).
destruct(header_store y z _ node 24 (panLang.Const(n2w 0))(n2w 0) Ny eq_refl C) as (L3 & G3 & M3).
rewrite evaluate_eqn in End;cbn [evaluate_body eval] in End;destruct(_<=?_) in End;[injection End as <- <-|discriminate].
split;[reflexivity|split;[change(globals z=globals s);congruence|]]. intro a;change(memory (empty_locals z) a) with(memory z a);rewrite M3,M2,M1.
repeat destruct(decide _);cbn [In] in *;intuition congruence.
Qed.
Theorem invalidate_call_words {F} (s t:state 64 F) node:
code s=guest_table ->has_word s(strlit "node")node ->evaluate(invalidate_site,s)=(None,t) ->
globals t=globals s /\
forall a,memory t a=if decide(In a[(node+n2w 8)%w;(node+n2w 16)%w;(node+n2w 24)%w]) then panSem.Word(n2w 0) else memory s a.
Proof.
intros Code Node E;destruct(ordinary_call_exit _ _ _ _ _ E Logic.I) as (vs & pc & ls & rt & val & u & Args & L & Run & _ & ->).
cbn [extra.OPT_MMAP eval] in Args;rewrite Node in Args;injection Args as <-.
unfold lookup_code in L;rewrite Code,invalidate_lookup in L;destruct (_ && _)%bool;[injection L as <- <- <-|discriminate].
lazymatch type of Run with evaluate(_,?st)=_=>set(entry:=st) in Run end.
assert(Nd:has_word entry(strlit "nd")node) by(unfold entry,has_word;cbn [set_locals locals ZIP MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
exact(proj2(invalidate_node_words entry u node val Nd Run)).
Qed.
End Qz730.

Module Qz731.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Qz3a9 Qz3a8 Qzb2 Qzb Qz9a Qzb4 Qz96 Qz8a Qzf Qz99 Qzb0.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qz3aa Qz730 Qz706 Qz8e Qz9d.
Import list.
Definition tracked_delete_stack {F}(s:state 64 F):=
has_word s top_key(n2w 0) \/exists sp fp q tail,
FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp) /\
FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord fp) /\w2n fp<=w2n sp /\
has_word s top_key q /\deletion_stack(memory s)(w2n sp)(q::tail).
End Qz731.

Module Qz732.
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
Import Qz1d0 Qzf3 Qzb Qzc Qz8e Qz9d Qzb1 Qz22 Qz3b1.
Import Qz3b2 Qza1 Qza2 Qz12c Qz343.
Import Qz3b3 Qz3b4 Qz112.
Import Qz720 Qz3b5 Qz722.
Theorem mapped_branch_finish {F} (s t:state 64 F) hp fp sp res:
mapped s ->arena_pointers s hp fp sp ->ordered_arenas hp fp sp ->has_word s(strlit "res")res ->
(forall a,eval s delete_child_addr=Some(ValWord a) ->w2n a<w2n fp) ->
evaluate(branch_finish,s)=(None,t) ->arena_after s t hp fp sp.
Proof.
intros M P O Res Slot E;destruct(seq_done _ _ _ _ E) as(mid & Write & Call).
destruct(eval s delete_child_addr) as[[[a]| |]|] eqn:A;try solve[unfold delete_child_store in Write;rewrite evaluate_eqn in Write;cbn [evaluate_body] in Write;rewrite A in Write;discriminate Write].
destruct(stored_word s mid delete_child_addr (named "res") a res A Res Write) as(_ & _ & Other).
destruct(store_keeps_bindings _ _ _ _ Write) as(_ & G).
destruct(assignment_call _ _ _ _ _ Call) as(args & pc & ls & sh & rv & z & Args & L & Run & ->).
assert(D:FLOOKUP guest_table(strlit "_collapse_branch")=Some([(strlit "node",One)],(function_body guestFn__collapse_branch,One))) by(vm_compute;reflexivity).
assert(Mm:mapped mid) by exact(mapped_preserved _ _ _ _ Write M).
unfold lookup_code in L;rewrite(proj1 Mm),D in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Run with evaluate(_,?st)=_=>set(entry:=st) in Run end.
assert(Pm:arena_pointers mid hp fp sp) by(unfold arena_pointers;rewrite G;exact P).
destruct(mapped_branch_frame entry z hp fp sp rv Mm Pm O Run) as(n & Rise & Pz & Oz & Above).
exists n;split;[exact Rise|split;[exact Pz|split;[exact Oz|]]].
intros x Range;change(memory z x=memory s x);rewrite Above by exact Range.
apply Other;specialize(Slot a eq_refl);intros ->;lia.
Qed.
Theorem mapped_ext_finish {F} (s t:state 64 F) node res hp fp sp :
mapped s ->arena_pointers s hp fp sp ->ordered_arenas hp fp sp ->
has_word s(strlit "fnode")node ->has_word s(strlit "res")res ->(res<>n2w 0 ->memory s res=panSem.Word(n2w 3) -> w2n(node+n2w 48)%w<w2n fp) ->
evaluate(ext_finish,s)=(None,t) ->arena_after s t hp fp sp.
Proof.
intros M P O N R Layout E;pose proof(proj1 M) as C.
destruct(assignment_call _ _ _ _ _ E) as (args & pc & ls & rt & rv & z & Args & L & Run & ->).
change(extra.OPT_MMAP(eval s)ext_args=Some args) in Args;unfold ext_args in Args;cbn [extra.OPT_MMAP] in Args.
change(eval s(named "fnode")=Some(ValWord node)) in N;change(eval s(named "res")=Some(ValWord res)) in R;rewrite N,R in Args.
destruct(eval s(panLang.Load One _)) as [seg|] eqn:Seg;try discriminate Args;destruct(eval s saved_slot) as [sl|] eqn:Len;try discriminate Args;injection Args as <-.
assert(D:FLOOKUP guest_table(strlit "_delete_ext_finish")=Some
([(strlit "node",One);(strlit "seg",One);(strlit "sl",One);(strlit "nc",One)],(function_body guestFn__delete_ext_finish,One))) by (vm_compute;reflexivity).
unfold lookup_code in L;rewrite C,D in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Run with evaluate(_,?st)=_=>set(entry:=st) in Run end.
assert(Ids:has_word entry(strlit "node")node /\ has_word entry(strlit "nc")res /\ FLOOKUP(locals entry)(strlit "sl")=Some sl)
by (unfold entry,has_word;cbn [set_locals locals];rewrite !FLOOKUP_FUPDATE_LIST;auto).
destruct Ids as (Nd & Ch & Vl).
exact(mapped_extension_frame entry z hp fp sp node res rv M P O Nd Ch Layout Run).
Qed.

Import Qz731.
Definition unwind_slots {F}(s:state 64 F)(fp:word 64):=
exists node res,has_word s(strlit "fnode")node /\has_word s(strlit "res")res /\
forall w,eval s frame_kind_guard=Some(ValWord w) -> if negb(bool_decide(w=n2w 0)) then
(res<>n2w 0 ->memory s res=panSem.Word(n2w 3) ->w2n(node+n2w 48)%w<w2n fp)
else (forall a,eval s delete_child_addr=Some(ValWord a) ->w2n a<w2n fp).
Theorem mapped_unwind_finish {F}(s t:state 64 F)hp fp sp:
mapped s ->arena_pointers s hp fp sp ->ordered_arenas hp fp sp ->unwind_slots s fp ->
evaluate(unwind_finish,s)=(None,t) ->arena_after s t hp fp sp.
Proof.
intros M P O (node & res & Nn & R & Cases) E;rewrite unwind_branches,evaluate_eqn in E;cbn [evaluate_body] in E.
destruct(eval s frame_kind_guard) as[[[w]| |]|] eqn:G;try discriminate E;specialize(Cases w eq_refl).
destruct(negb _);[exact(mapped_ext_finish _ _ _ _ _ _ _ M P O Nn R Cases E)|exact(mapped_branch_finish _ _ _ _ _ _ M P O R Cases E)].
Qed.
End Qz732.

Module Qz733.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Qz3a9 Qz3a8 Qzb2 Qzb Qz9a Qzb4 Qz96 Qz8a Qzf Qz99 Qzb0.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qz3aa Qz730 Qz706 Qz8e Qz9d.
Import list.
Import Qz731 Qz101 Qz102 Qza1 Qz22 Qz344 Qz385 Qz1d0 Qz1e3 Qz1d6 Qzc7 Qz171 Qz9c Qz1e Qz197.
Definition collapse_delete_site:prog 64:=panLang.Call(Some(Some(Local,strlit "res"),None))(strlit "_collapse_branch")[Var Local(strlit "node")].
End Qz733.

Module Qz734.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Qz3a9 Qz3a8 Qzb2 Qzb Qz9a Qzb4 Qz96 Qz8a Qzf Qz99 Qzb0.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qz3aa Qz730 Qz706 Qz8e Qz9d.
Import list.
Import Qz731 Qz101 Qz102 Qza1 Qz22 Qz344 Qz385 Qz1d0 Qz1e3 Qz1d6 Qzc7 Qz171 Qz9c Qz1e Qz197.
Import Qz733 Qz2c0 Qzc4 Qz1db.
Import Qzf3 Qz1f Qzd Qz99 Qz70.
Import Ast.
Lemma delete_byte_word {F}(s:state 64 F)e v:eval s (LoadByte e)=Some v ->exists w,v=ValWord w.
Proof.
cbn [eval];destruct(eval s e) as[[[ptr]| |]|];try discriminate;unfold mem_load_byte;
destruct(memory s _);destruct(classical_dec _);try discriminate;intros[= <-];eexists;reflexivity.
Qed.


Lemma erase_row_node {F}(s t:state 64 F):evaluate(erase_step,s)=(None,t) ->exists node,has_word s(strlit "node")node.
Proof.
rewrite erase_reset_site;intro E;destruct(seq_done _ _ _ _ E) as(u & Reset & Run).
unfold erase_tail in Run;cbn [erase_step outer_step first_loop function_body guestFn__mpt_delete_node_body body] in Run.
rewrite evaluate_eqn in Run;cbn [evaluate_body eval] in Run.
destruct(FLOOKUP(locals u)(strlit "node")) as [[[n]| |]|] eqn:N;try discriminate Run.
exists n;unfold has_word;lazymatch type of Reset with evaluate(?p,_)=_=>rewrite(framed_sound (strlit "node") p eq_refl _ _ _ Reset Logic.I) in N end;exact N.
Qed.
End Qz734.

Module Qz735.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Qz3a9 Qz3a8 Qzb2 Qzb Qz9a Qzb4 Qz96 Qz8a Qzf Qz99 Qzb0.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qz3aa Qz730 Qz706 Qz8e Qz9d.
Import list.
Import Qz731 Qz101 Qz102 Qza1 Qz22 Qz344 Qz385 Qz1d0 Qz1e3 Qz1d6 Qzc7 Qz171 Qz9c Qz1e Qz197.
Import Qz733 Qz2c0 Qzc4 Qz1db.
Import Qzf3 Qz1f Qzd Qz99 Qz70.
Import Ast.
Import Qz734 Qzaf Qz3ae Qz722 Qz112 Qz5cd Qza1 Qz483 Qz487 Qz488 Qz343 Qzbf.






Import Qzf5.
Definition delete_start {F}(s:state 64 F):=set_var(strlit "go")(ValWord(n2w 1))
(set_var(strlit "res")(ValWord(n2w 0))(set_var top_key(ValWord(n2w 0))s)).
Ltac enter_delete_prefix H :=
cbn [function_body guestFn__mpt_delete_node_body body] in H;
do 3 (lazymatch type of H with reached ?root ?start (Dec ?k ?sh (Const ?w) ?p) ?s =>
let Next:=fresh "Next" in pose proof(reached_child _ _ _ _ _ _ H (dec_run k sh (Const w) p s (ValWord w) eq_refl eq_refl)) as Next;clear H;rename Next into H end).
Theorem entered_delete_descent {F}root(start s:state 64 F):
reached root start (function_body guestFn__mpt_delete_node_body)s ->
reached root start (While descent_guard erase_step)(delete_start s) /\tracked_delete_stack(delete_start s).
Proof.
intro At;split.
- enter_delete_prefix At;eapply reached_child;[exact At|apply seq_left_run].
- left;unfold delete_start,has_word,top_key;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity.
Qed.
End Qz735.

Module Qz736.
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
Import Qzeb Qz385 Qz71d Qz732 Qz735 Qz731.
Fixpoint possible_pops(frames:list(word 64)):N:=match frames with
| []=>0 | q::tail=>if w2n q <? heapEnd then 1+possible_pops tail else 1 end.
Lemma frames_fit_domain m frames low:deletion_stack m low frames ->
possible_pops frames<=1+(heapEnd+39-low)/40.
Proof.
revert low;induction frames as[|q tail IH];intros low Stack;[cbn;lia|].
destruct Stack as(B & _ & _ & Rest);cbn [possible_pops];destruct(N.ltb_spec(w2n q)heapEnd);[|lia].
specialize(IH _ Rest);assert(Le:(heapEnd+39-(w2n q+40))/40+1<=(heapEnd+39-low)/40).
{ replace ((heapEnd+39-(w2n q+40))/40+1) with (((heapEnd+39-(w2n q+40))+1*40)/40) by(rewrite N.div_add;lia).
apply N.Div0.div_le_mono;lia. }
lia.
Qed.
Definition frame_count_limit:=Eval vm_compute in (1+(heapEnd+39)/40).
End Qz736.

Module Qz737.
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
Import Qz384 Qz1c Qz9c Qz96 Qz8e.
Import SourceSemantics Parameters.
Import lemmas.

Import Qz1df Qz2c1 Qz641 Qz9d.
Definition scratch_header_written key(p:prog 64):=match p with
| Seq(Store _ _)(Seq(Store _ _)(Seq(Store a (panLang.Const _)) _))=>
match fixed_offset key a with Some off=>off=?16|None=>false end|_=>false end.
Lemma mapped_scratch_header {F} key prog (s t:state 64 F) q:scratch_header_written key prog=true ->
has_word s key q ->mapped s ->evaluate(prog,s)=(None,t) ->w2n q<33806089704.
Proof.
destruct prog;try discriminate;destruct prog1;try discriminate;destruct prog2;try discriminate;
destruct prog2_1;try discriminate;destruct prog2_2;try discriminate;destruct prog2_2_1;try discriminate;
match goal with |-scratch_header_written _ (Seq _ (Seq _ (Seq(Store ?a ?v) _)))=_ ->_=>destruct v;try discriminate;
cbn [scratch_header_written];destruct(fixed_offset key a) as[off|] eqn:Off;[|discriminate] end.
intros Eq Base M E;apply N.eqb_eq in Eq;subst off.
destruct(sequence_normal _ _ _ _ E) as(u & S0 & R0);destruct(sequence_normal _ _ _ _ R0) as(v & S1 & R1);
destruct(sequence_normal _ _ _ _ R1) as(z & S2 & R2).
assert(B:has_word v key q) by(unfold has_word;rewrite(proj1(store_keeps_bindings _ _ _ _ S1)),(proj1(store_keeps_bindings _ _ _ _ S0));exact Base).
lazymatch type of S2 with evaluate(Store ?a (panLang.Const ?c),v)=_=>pose proof(proj1(stored_word v z a (panLang.Const c) _ c (fixed_address _ _ _ _ _ Off B) eq_refl S2)) as Inside end.
assert(Mv:mapped v) by exact(mapped_preserved _ _ _ _ S1 (mapped_preserved _ _ _ _ S0 M)).
rewrite(proj2 Mv) in Inside;destruct(ordinary_cell _ Inside) as [Lo Hi].
change(2701131776<=w2n(q+n2w 16)%w) in Lo;change(w2n(q+n2w 16)%w+8<=33806089704) in Hi.
unfold word_add in Lo,Hi;rewrite !w2n_n2w in Lo,Hi;change (dimword 64) with 18446744073709551616 in *.
change (16 mod 18446744073709551616) with 16 in *;pose proof(w2n_lt q) as Bound;change(dimword 64) with 18446744073709551616 in Bound.
destruct(N.lt_ge_cases (w2n q+16) 18446744073709551616) as [Small|Big];[rewrite N.mod_small in Hi by lia;lia|].
replace(w2n q+16) with ((w2n q+16-18446744073709551616)+1*18446744073709551616) in Lo by lia.
rewrite N.Div0.mod_add in Lo;rewrite N.mod_small in Lo by lia;lia.
Qed.
End Qz737.

Module Qz738.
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
Import Qz384 Qz1c Qz9c Qz96 Qz8e.
Import SourceSemantics Parameters.
Import lemmas.

Import Qz1df Qz2c1 Qz641 Qz9d.
Import Qz737 Qzfe.
Definition mapped_scratch_limit:=4225761215.
Lemma normal_scratch_frame_cap {F} allow key sh args q (s t:state 64 F):
@global_env F allow ->scratch_args args=true ->scratch_header_written key q=true ->
globals_check allow q=true ->mapped s ->evaluate(DecCall key sh(strlit "scratch_alloc")args q,s)=(None,t) ->
scratch_credit(globals t)<mapped_scratch_limit.
Proof.
intros Env Size Check Keep M E.
destruct(normal_bind _ _ _ _ _ _ _ E) as(vs & b & ls & rt & v & z & u & Args & L & Alloc & Run & ->).
destruct(scratch_args_sound _ _ _ Size Args) as(bytes & -> & W);rewrite(proj1 M) in L.
destruct(unary_entry_value _ _ _ _ _ _ _ _ scratch_lookup_sized L) as(w & [= <-] & Arg & ->).
destruct(scratch_sized_return bytes (set_locals ls(dec_clock s)) z v (proj1 M) Arg Alloc) as(p & low & P & Low & Above & _ & -> & _ & G).
lazymatch type of Run with evaluate(_,?st)=_=>set(entry:=st) in * end.
assert(Me:mapped entry) by exact(mapped_preserved _ _ _ _ Alloc M).
assert(B:has_word entry key(scratch_base bytes p)) by(unfold entry,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide(key=key));congruence).
pose proof(mapped_scratch_header key q entry u _ Check B Me Run) as Fits.
change(scratch_credit(globals u)<mapped_scratch_limit);rewrite(globals_check_sound _ Env _ Keep _ _ _ (proj1 Me) Run).
change(scratch_credit(globals z)<mapped_scratch_limit).
unfold scratch_credit,mapped_scratch_limit;rewrite G,!FLOOKUP_UPDATE.
change(FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord low)) in Low.
change ((match FLOOKUP(globals s)(strlit "frame_mem_ptr") with |Some(Val(Word f))=>if w2n f<=?w2n(scratch_base bytes p) then 1+(w2n(scratch_base bytes p)-w2n f)/8 else 2+dimword 64/8 |_=>2+dimword 64/8 end)<4225761215). rewrite Low;cbn [ValWord].
destruct(N.leb_spec (w2n low)(w2n(scratch_base bytes p)));lia.
Qed.
End Qz738.

Module Qz739.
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
Import Qz384 Qz1c Qz9c Qz96 Qz8e.
Import SourceSemantics Parameters.
Import lemmas.

Import Qz1df Qz2c1 Qz641 Qz9d.
Import Qz737 Qzfe.
Import Qz22 Qz738 Qz102 Qz101 Qz1e.
Fixpoint capped_after_reset allow key (p:prog 64) := match p with
| Seq a b=>Qz8e.framed key a && capped_after_reset allow key b
| If _ a b=>capped_after_reset allow key a && capped_after_reset allow key b
| Dec name _ _ b=>bool_decide(name<>key) && capped_after_reset allow key b
| DecCall name _ f args b=>if bool_decide(f=strlit "scratch_alloc") then
scratch_args args && scratch_header_written name b && globals_check allow b
else bool_decide(name<>key) && capped_after_reset allow key b
| _=>Qz8e.framed key p end.
Lemma capped_after_reset_sound {F} allow key:@global_env F allow ->forall p,capped_after_reset allow key p=true ->
forall (s t:state 64 F),mapped s ->inactive key s ->evaluate(p,s)=(None,t) ->
inactive key t \/scratch_credit(globals t)<mapped_scratch_limit.
Proof.
intros Env p;induction p;cbn [capped_after_reset];
try solve[intros C s t M I E;left;unfold inactive,has_word;rewrite(framed_sound key _ C s t None E Logic.I);exact I].
- intros C st t M I E;apply Bool.andb_true_iff in C as[D C];apply bool_decide_spec in D.
destruct(normal_decl _ _ _ _ _ _ E) as(v & u & _ & B & ->).
destruct(IHp C (set_var m v st) u M (local_binding_inactive _ _ _ st st D I) B) as[H|H];
[left;apply leave_inactive;assumption|right;exact H].
- intros C st t M I E;apply Bool.andb_true_iff in C as[Ca Cb];destruct(seq_done _ _ _ _ E) as(u & A & B).
refine(IHp2 Cb u t (mapped_preserved _ _ _ _ A M) _ B).
unfold inactive,has_word;rewrite(framed_sound key _ Ca _ _ _ A Logic.I);exact I.
- intros C st t M I E;apply Bool.andb_true_iff in C as[Ca Cb];rewrite evaluate_eqn in E;cbn [evaluate_body] in E;
destruct(eval st e) as [[[w]| |]|];try discriminate E;destruct(negb _);[exact(IHp1 Ca st t M I E)|exact(IHp2 Cb st t M I E)].
- intros C st t M I E;destruct(bool_decide _) eqn:Alloc.
+ apply bool_decide_spec in Alloc;subst;apply Bool.andb_true_iff in C as[B G];apply Bool.andb_true_iff in B as[Size Check].
right;eapply normal_scratch_frame_cap;eassumption.
+ apply Bool.andb_true_iff in C as[D Tail];apply bool_decide_spec in D.
destruct(normal_bind _ _ _ _ _ _ _ E) as(vs & pc & ls & rt & v & u & z & Args & L & Run & B & ->).
lazymatch type of B with evaluate(_,?entry)=_=>destruct(IHp Tail entry z (mapped_preserved _ _ _ _ Run M) (local_binding_inactive _ _ _ st u D I) B) as[H|H] end;
[left;apply leave_inactive;assumption|right;exact H].
Qed.
Example capped_erase_tail:capped_after_reset erase_global_env (strlit "go") erase_tail=true.
Proof. vm_compute;reflexivity. Qed.
Lemma mapped_erase_step {F}(s t:state 64 F):mapped s ->evaluate(erase_step,s)=(None,t) ->
inactive(strlit "go")t \/scratch_credit(globals t)<mapped_scratch_limit.
Proof.
intros M E;rewrite erase_reset_site in E;destruct(seq_done _ _ _ _ E) as(u & Reset & Tail).
rewrite evaluate_eqn in Reset;cbn [evaluate_body eval] in Reset;destruct(is_valid_value _ _ _ _);[injection Reset as <-|discriminate Reset].
lazymatch type of Tail with evaluate(_,?st)=_=>refine(capped_after_reset_sound _ _ (@erase_globals_sound F) _ capped_erase_tail st t M _ Tail) end.
unfold inactive,has_word;cbn [set_kvar set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
Qed.
End Qz739.

Module Qz73a.
Import Base.
Import words.
Import panLang.
Import panSem panProps.
Import Qzeb Qzec Qz70 Qz6f.
Open Scope N_scope.

Import Qz102 Qzf5 Qz1e Qzf6.
Import Qzf3 Qz25 Qz77.

Import Classical.
Import mlstring.
Import Qz739 Qz738 Qz100 Qzff Qz21f Qz2f4.
Definition capped_erase_rank {F}(s:state 64 F):=N.min mapped_scratch_limit(erase_credit s).
Lemma capped_erase_step {F}(s t:state 64 F)v r:mapped s ->eval s descent_guard=Some(ValWord v) ->v<>n2w 0 ->0<clock s ->
evaluate(erase_step,dec_clock s)=(r,t) ->r<>Some TimeOut ->
match r with None|Some panSem.Continue=>capped_erase_rank t<capped_erase_rank s|_=>0<capped_erase_rank s end.
Proof.
intros M G NZ P E Good;pose proof(erase_credit_step _ _ _ _ M G NZ P E Good) as Drop.
assert(L:0<mapped_scratch_limit) by reflexivity.
destruct r as[exit|];[destruct exit|];unfold capped_erase_rank;try lia.
- exfalso;exact(no_continue_checked erase_step eq_refl _ _ E).
- destruct(mapped_erase_step(dec_clock s)t M E) as[Stop|Bound];unfold erase_credit at 1;destruct(classical_dec _) as[Off|On];try contradiction;try lia.
unfold erase_credit at 1 in Drop;destruct(classical_dec _) as[Off|Ok];try contradiction;lia.
Qed.
Theorem mapped_erase_descent_work {F}:@fine_budget F statement_steps (While descent_guard erase_step)
(4+(4+segment_price erase_step erase_step_ticks)*mapped_scratch_limit).
Proof.
intros s r t k M E NT W.
eapply N.le_trans with(m:=4+(4+segment_price erase_step erase_step_ticks)*capped_erase_rank s).
- eapply(ranked_fine_work statement_steps descent_guard erase_step (fun u j=>mapped u /\j=capped_erase_rank u) _);
[|exact(conj M eq_refl)|exact E|exact NT|exact W].
intros u j v res z (Mu & ->) G NZ C Body Good;split;[intros i I;exact(erase_fine_row (dec_clock u) _ _ _ Mu Body Good I)|].
pose proof(capped_erase_step u z v res Mu G NZ C Body Good) as R.
destruct res as[exit|];[destruct exit|];try exact R.
all:exists(capped_erase_rank z);split;[exact R|split;[exact(mapped_preserved _ _ _ _ Body Mu)|reflexivity]].
- apply N.add_le_mono_l,N.mul_le_mono_l,N.le_min_l.
Qed.
End Qz73a.

Module Qz73b.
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
Import Qzeb Qz385 Qz71d Qz732 Qz735 Qz731.
Import Qz102 Qz736 Qz73a Qz738 Qz160 Qz650 Qz119 Qzec Qz733.
Definition counted_down:=4+(4+segment_price erase_step erase_step_ticks)*mapped_scratch_limit.
Definition counted_up:=4+(4+segment_price erase_unwind unwind_step_ticks)*frame_count_limit.
Definition counted_delete_price:=Eval vm_compute in (2+(2+(2+(1+(counted_down+(1+(counted_up+2))))))).


Local Opaque segment_price.
End Qz73b.

Module Qz73c.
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
Import Qz3b6 Qz102 Qz116 Qzfc Qz303 Qz284 Qzed Qz106 Qz298 Qzf2.
Import Qz15 Qz6ca Qz701 Qz302 Qz6f8.
Import Qz715.
Import Qz3e2.
Import Qz73b Qz736 Qz733 Qz2ef.
Definition counted_set_table:=fold_left add_counted_call trie_wrappers (trie_ops_table
|+ (strlit "_mpt_insert_node",fallback_entry_price) |+ (strlit "_mpt_delete_node_body",counted_delete_price)).
Definition counted_set_price:=Eval vm_compute in match normal_lookup counted_set_table(strlit "mpt_set") with Some n=>n|None=>0 end.
End Qz73c.

Module Qz73d.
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
Import Qz3e2.








Lemma finish_callee_decl:FLOOKUP guest_table(strlit "_node_rlp_finish")=Some
([(strlit "fr",One);(strlit "node",One)],(function_body guestFn__node_rlp_finish,One)).
Proof. vm_compute;reflexivity. Qed.
Local Opaque guest_table function_body.
End Qz73d.

Module Qz73e.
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
Import Qz73d Qz3e2.

Local Opaque evaluate.








Definition unit_fill_iterations:=1073392291.
End Qz73e.

Module Qz73f.
Import Base Classical.
Import panLang.
Import panSem panProps.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit.
Import Submission.
Import Qz0 Qz15 Qzd Qz1e Qzaf Qz1d0 Qz233 Qz246 Qz268 Qz26c Qz26a.
Open Scope N_scope.
Import Qz6c1 Qz11d Qz11c.
Import Qz462 Qz717 Qz657 Qz139 Qz247 Qz245 Qz223 Qz21b.
Import Qz26 Qz719 Qz71a Qz71b.
Import Qzf Qz71c Qz3a8.
Import Qz73c Qz736 Qz733.
Import Qz2f4 Qz73d Qz3e2 Qz6ca Qzf6 Qzfc Qz298 Qzed Qzf5 Qz2ff Qzf3 Qz3b6 Qz6f Qz284 Qz106 Qz303 Qz116 Qzf2.
Import Qz2f3 Qz21f.
Import Qz73e.
Import finite_map.
Import string.
Import mlstring.
Definition unit_fill_quote:=outer_quote trie_ops_table (loop_extra rlp_walk fill_step_ticks unit_fill_iterations) guestFn__node_rlp_fill.
Definition unit_fill_price:=Eval vm_compute in match unit_fill_quote with Some n=>n|None=>0 end.


Definition unit_root_table:=fold_left add_counted_call trie_wrappers(trie_ops_table |+ (strlit "_node_rlp_fill",unit_fill_price)).
Definition unit_root_price:=Eval vm_compute in match normal_lookup unit_root_table(strlit "mpt_root") with Some n=>n|None=>0 end.
Lemma unit_root_checked:normal_lookup unit_root_table(strlit "mpt_root")=Some unit_root_price.
Proof. vm_compute;reflexivity. Qed.


Local Opaque trie_ops_table segment_price guest_table panSem.evaluate.




Local Transparent guest_table panSem.evaluate.
End Qz73f.

Module Qz740.
Import Base.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzd Qzf Qzb Qz8a Qzb1 Qz17d Qz162 Qz17b Qz17c Qz17e Qz17f.
Open Scope N_scope.
Import Ast.
Import Qz212 Qz1d0 Qz18c Qz218 Qz18b Qz116 Qz106.
Import Qz21a Qz213 Qzf6 Qzeb Qz6f Qz1e.
Import Qz1d1 Qz8a Qz2ea.
Import extra.
Import Qz2eb Qz8e Qz102 Qz105.
Import Qz2ec Qz217 Qz18c Qz213 Qz218 Qz17a Qz16e Qz13c Qz159 Qz173.
Import Qz2f1 Qz163 Qza2 Qz8b Qz16a Qz16f Qz133 Qz16d Qz135 Qz147 Qzb4 Qz172.
Import lemmas.
Import Qz31b Qz31c.
Import Qz31d.
Import alignment.
Import Qz31e Qz320 Qz31d.
Import Qz321.
Import alignment.
Import Qz322 Qz31f Qz24e Qz2f0 Qzfc Qzec.
Import Qz4f5 Qz4ec Qz4f4 Qz325 Qz323 Qz326 Qz319 Qz318 Qzaf Qz324.
Lemma tick_full_workspace {F} (s:state 64 F) a b qb x y tmp:
full_workspace s a b qb x y tmp ->full_workspace (dec_clock s) a b qb x y tmp.
Proof. destruct 1;constructor;assumption. Qed.
Lemma full_installed_outer_work {F} (s t:state 64 F) r k:mapped s ->installed_full_workspace s ->
evaluate(euclid_outer,s)=(r,t) ->r<>Some TimeOut ->source_work statement_steps euclid_outer s=Some k ->k<=outer_cost.
Proof.
intros M Work E Good W.
set(inv:=fun (st:state 64 F)(n:N)=>mapped st /\installed_full_workspace st /\n=1+divisor_rank st).
assert(B:k<=statement_steps euclid_outer+(statement_steps euclid_outer+pass_cost)*(1+divisor_rank s)).
{ eapply(ranked_fine_work statement_steps euclid_guard euclid_pass inv pass_cost);[|exact(conj M(conj Work eq_refl))|exact E|exact Good|exact W].
intros st n w exit u [Map [(a & b & qb & x & y & tmp & Init) ->]] G NZ C Run NT.
pose proof(tick_full_workspace _ _ _ _ _ _ _ Init) as At.
assert(A:full_pass_arrays(dec_clock st)) by (apply full_workspace_arrays;exists a,b,qb,x,y,tmp;exact At).
split;[intros h H;exact(full_array_pass_work (dec_clock st) _ _ _ Map A Run NT H)|].
destruct exit as [[]|];try lia;try solve[exfalso;exact(pass_cont_free _ _ _ Run)].
exists(1+divisor_rank u);split.
- pose proof(full_array_pass_decreases (dec_clock st) _ _ Map A Run (or_introl eq_refl)) as Drop.
assert(Same:divisor_rank(dec_clock st)=divisor_rank st).
{ unfold divisor_rank;change(locals(dec_clock st)) with (locals st);destruct(FLOOKUP(locals st)(strlit "r1")) as [[[b0]|fs|nm fs]|];try reflexivity;apply rank_same_memory;reflexivity. }
rewrite Same in Drop;lia.
- split;[exact(mapped_preserved _ _ _ _ Run Map)|split;[exists b,a,qb,y,tmp,x;exact(full_workspace_after_pass (dec_clock st) u _ _ _ _ _ _ Map At Run)|reflexivity]]. }
unfold outer_cost;pose proof(divisor_rank_cap s);nia.
Qed.
Local Opaque euclid_outer inverse_finish source_work evaluate normal_lookup scalar_table.
Lemma full_installed_driver_work {F} (s t:state 64 F) r k:mapped s ->installed_full_workspace s ->
evaluate(inverse_driver,s)=(r,t) ->r<>Some TimeOut ->source_work statement_steps inverse_driver s=Some k ->
k<=1+outer_cost+finish_cost.
Proof.
intros M I E NT W;rewrite driver_shape in E,W;rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite fix_clock_evaluate in E.
rewrite source_work_unfold in W;cbn [work_layer] in W.
destruct(evaluate(euclid_outer,s)) as [[exit|] mid] eqn:Loop.
- injection E as R T;subst r t;destruct(source_work_total statement_steps euclid_outer s) as (j & J).
pose proof(full_installed_outer_work _ _ _ _ M I Loop NT J);rewrite <-!source_work_unfold,J in W;injection W as <-;change(1+j<=1+outer_cost+finish_cost);lia.
- destruct(source_work_total statement_steps euclid_outer s) as (j & J).
pose proof(full_installed_outer_work _ _ _ _ M I Loop ltac:(discriminate) J) as Outer.
destruct(source_work_total statement_steps inverse_finish mid) as (h & H).
pose proof(@counted_quote_sound F _ 2 scalar_table_sound _ _ (f_equal snd init_finish_prices) mid r t h
(mapped_preserved _ _ _ _ Loop M) E NT H).
rewrite <-!source_work_unfold,J,H in W;injection W as <-;change(1+(j+h)<=1+outer_cost+finish_cost);lia.
Qed.
Import Qz324.
Definition full_inverse_initialized {F} (s:state 64 F):=forall u,caller_path inverse_driver_mark inverse_driver u Qz2f0.inverse_body s ->installed_full_workspace u.
Theorem full_initialized_inverse_work {F} (s t:state 64 F) r k:
mapped s ->full_inverse_initialized s ->evaluate(Qz2f0.inverse_body,s)=(r,t) ->r<>Some TimeOut ->
source_work statement_steps Qz2f0.inverse_body s=Some k ->k<=inverse_cost.
Proof.
intros M Init E NT W;pose proof(observed_cut_price _ _ _ _ init_cost (1+outer_cost+finish_cost) s r t k driver_path
(@normal_quote_sound F _ scalar_table_sound _ _ (f_equal fst init_finish_prices)) ltac:(lia)
(fun u P Mu r' t' j=>full_installed_driver_work u t' r' j Mu (Init u P)) M E NT W) as Bound.
assert(Num:init_cost+(1+outer_cost+finish_cost)=inverse_cost+1) by (vm_compute;reflexivity);lia.
Qed.
Theorem allocated_full_workspace {F} (s:state 64 F) hp: mapped s ->inverse_space hp ->named_array_layout s hp ->
installed_full_workspace s.
Proof.
intros Map Space Layout;exists(array_base hp 0),(array_base hp 1),(array_base hp 4),(array_base hp 2),(array_base hp 3),(array_base hp 5).
constructor;try assumption.
all:try solve[exact(Layout _ 0%nat eq_refl)|exact(Layout _ 1%nat eq_refl)|exact(Layout _ 2%nat eq_refl)|exact(Layout _ 3%nat eq_refl)|exact(Layout _ 4%nat eq_refl)|exact(Layout _ 5%nat eq_refl)].
all:try solve[apply polynomial_region_access;[exact Map|apply inverse_region;[exact Space|lia]]].
all:try solve[exact(proj2(proj2(inverse_region hp 4 Space ltac:(lia))))].
all:unfold inverse_scratch;repeat first[split|solve[apply workspace_room;[exact Space|lia]]|solve[apply N.lt_le_incl,workspace_room;[exact Space|lia]]|solve[apply workspace_separated;[exact Space|lia|lia|lia]]].
Qed.
End Qz740.

Module Qz741.
Import Base.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzd Qzf Qzb Qz8a Qzb1 Qz17d Qz162 Qz17b Qz17c Qz17e Qz17f.
Open Scope N_scope.
Import Ast.
Import Qz212 Qz1d0 Qz18c Qz218 Qz18b Qz116 Qz106.
Import Qz21a Qz213 Qzf6 Qzeb Qz6f Qz1e.
Import Qz1d1 Qz8a Qz2ea.
Import extra.
Import Qz2eb Qz8e Qz102 Qz105.
Import Qz2ec Qz217 Qz18c Qz213 Qz218 Qz17a Qz16e Qz13c Qz159 Qz173.
Import Qz2f1 Qz163 Qza2 Qz8b Qz16a Qz16f Qz133 Qz16d Qz135 Qz147 Qzb4 Qz172.
Import lemmas.
Import Qz31b Qz31c.
Import Qz31d.
Import alignment.
Import Qz31e Qz320 Qz31d.
Import Qz321.
Import alignment.
Import Qz322 Qz31f Qz24e Qz2f0 Qzfc Qzec.
Import Qz4f5 Qz4ec Qz4f4 Qz325 Qz323 Qz318 Qzaf Qz324.
Import Qzb0 Qz9b Qz326 Qz319 Qz2ef Qz1ee.
Definition raw_next(hp:word 64):=heap_next hp (n2w 416).
Definition raw_base(hp:word 64)(i:nat):=Nat.iter i raw_next hp.
Fixpoint raw_bind hp i names (ls:fmap decname (v 64)):=match names with
|[]=>ls|key::rest=>raw_bind hp (S i) rest (ls |+ (key,ValWord(raw_base hp i))) end.
Lemma raw_alloc_call {F} (s t:state 64 F) pc ls sh v:
mapped s ->lookup_code(code s)(strlit "alloc")[ValWord(n2w 416)]=Some(pc,(ls,sh)) ->
evaluate(pc,set_locals ls(dec_clock s))=(Some(panSem.Return v),t) ->
exists hp,FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) /\v=ValWord hp /\
FLOOKUP(globals t)(strlit "heap_ptr")=Some(ValWord(raw_next hp)) /\w2n(raw_next hp)<=w2n heap_limit.
Proof.
intros M L E;unfold lookup_code in L;rewrite(proj1 M),alloc_lookup_fields in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of E with evaluate(_,?st)=_=>set(entry:=st) in E end.
destruct(heap_alloc_return entry t (n2w 416) v (proj1 M) eq_refl E) as (p & P & _ & Room & -> & _ & Global).
exists p;split;[exact P|split;[reflexivity|split;[rewrite Global,FLOOKUP_UPDATE;reflexivity|exact Room]]].
Qed.
Local Opaque inverse_driver guest_table evaluate.
Lemma raw_allocation_path {F} hp names i (s u:state 64 F) tail:
mapped s ->FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord(raw_base hp i)) ->
caller_path inverse_driver_mark inverse_driver u (alloc_prefix names tail) s ->
exists st,mapped st /\locals st=raw_bind hp i names (locals s) /\
(names<>[] ->w2n(raw_base hp (i+List.length names)%nat)<=w2n heap_limit) /\
caller_path inverse_driver_mark inverse_driver u tail st.
Proof.
revert i s;induction names as [|key rest IH];intros i s M Ptr P.
- exists s;split;[exact M|split;[reflexivity|split;[congruence|exact P]]].
- cbn [alloc_prefix] in P;rewrite driver_shape in P;inversion P;subst.
match goal with H:entry_call _ _ _ _ _ _|-_=>destruct H as (vs & Args & Look & _) end;injection Args as <-.
match goal with H:evaluate(_,_)=(Some(panSem.Return _),_)|-_=>
destruct(raw_alloc_call s _ _ _ _ _ M Look H) as (p & Key & -> & Updated & Room);
pose proof(mapped_preserved _ _ _ _ H (M:mapped(set_locals _ (dec_clock s)))) as Map end.
rewrite Ptr in Key;injection Key as <-.
match goal with T:caller_path _ _ _ (alloc_prefix rest tail) ?st|-_=>
rewrite <-driver_shape in T;destruct(IH (S i) st Map Updated T) as (z & Mz & Loc & Limit & End) end.
exists z;split;[exact Mz|split;[exact Loc|split;[|exact End]]].
intros _;cbn [List.length];rewrite Nat.add_succ_r,<-Nat.add_succ_l.
destruct rest;[cbn [List.length];rewrite Nat.add_0_r;exact Room|apply Limit;discriminate].
Qed.
End Qz741.

Module Qz742.
Import Base.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzd Qzf Qzb Qz8a Qzb1 Qz17d Qz162 Qz17b Qz17c Qz17e Qz17f.
Open Scope N_scope.
Import Ast.
Import Qz212 Qz1d0 Qz18c Qz218 Qz18b Qz116 Qz106.
Import Qz21a Qz213 Qzf6 Qzeb Qz6f Qz1e.
Import Qz1d1 Qz8a Qz2ea.
Import extra.
Import Qz2eb Qz8e Qz102 Qz105.
Import Qz2ec Qz217 Qz18c Qz213 Qz218 Qz17a Qz16e Qz13c Qz159 Qz173.
Import Qz2f1 Qz163 Qza2 Qz8b Qz16a Qz16f Qz133 Qz16d Qz135 Qz147 Qzb4 Qz172.
Import lemmas.
Import Qz31b Qz31c.
Import Qz31d.
Import alignment.
Import Qz31e Qz320 Qz31d.
Import Qz321.
Import alignment.
Import Qz322 Qz31f Qz24e Qz2f0 Qzfc Qzec.
Import Qz4f5 Qz4ec Qz4f4 Qz325 Qz323 Qz318 Qzaf Qz324.
Import Qzb0 Qz9b Qz326 Qz319 Qz2ef Qz1ee.
Import Qz741.
Lemma first_alloc_pointer {F} key keys body (s u:state 64 F):mapped s ->
caller_path inverse_driver_mark inverse_driver u (alloc_prefix(key::keys)body) s ->
exists hp,FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp).
Proof.
intros M P;cbn [alloc_prefix] in P;rewrite driver_shape in P;inversion P;subst.
match goal with H:entry_call _ _ _ _ _ _|-_=>destruct H as (vs & Args & Look & _) end;injection Args as <-.
match goal with H:evaluate(_,_)=(Some(panSem.Return _),_)|-_=>destruct(raw_alloc_call s _ _ _ _ _ M Look H) as (p & Ptr & _);eauto end.
Qed.
Theorem raw_inverse_workspace {F} (s u:state 64 F):mapped s ->
caller_path inverse_driver_mark inverse_driver u Qz2f0.inverse_body s ->
exists hp st ls,mapped st /\locals st=raw_bind hp 0 array_names ls /\
w2n(raw_base hp 6)<=w2n heap_limit /\caller_path inverse_driver_mark inverse_driver u initialized_body st.
Proof.
intros M P;change Qz2f0.inverse_body with (function_body guestFn_fq12_inv) in P;rewrite checked_allocation_prefix,driver_shape in P;inversion P;subst.
match goal with T:caller_path _ _ _ _ ?st|-_=>set(entry:=st) in T;rewrite <-driver_shape in T;rename T into Tail end.
assert(Map:mapped entry).
{ unfold entry;match goal with H:evaluate(_,?ent)=(Some(panSem.Return _),_)|-_=>exact(mapped_preserved _ ent _ _ H (M:mapped ent)) end. }
destruct(first_alloc_pointer (strlit "r0") (List.tl array_names) initialized_body entry u Map Tail) as (hp & Ptr).
destruct(raw_allocation_path hp array_names 0 entry u initialized_body Map Ptr Tail) as (st & Ms & Loc & Bound & Init).
exists hp,st,(locals entry);split;[exact Ms|split;[exact Loc|split;[exact(Bound ltac:(discriminate))|exact Init]]].
Qed.
End Qz742.

Module Qz743.
Import Base.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzd Qzf Qzb Qz8a Qzb1 Qz17d Qz162 Qz17b Qz17c Qz17e Qz17f.
Open Scope N_scope.
Import Ast.
Import Qz212 Qz1d0 Qz18c Qz218 Qz18b Qz116 Qz106.
Import Qz21a Qz213 Qzf6 Qzeb Qz6f Qz1e.
Import Qz1d1 Qz8a Qz2ea.
Import extra.
Import Qz2eb Qz8e Qz102 Qz105.
Import Qz2ec Qz217 Qz18c Qz213 Qz218 Qz17a Qz16e Qz13c Qz159 Qz173.
Import Qz2f1 Qz163 Qza2 Qz8b Qz16a Qz16f Qz133 Qz16d Qz135 Qz147 Qzb4 Qz172.
Import lemmas.
Import Qz31b Qz31c.
Import Qz31d.
Import alignment.
Import Qz31e Qz320 Qz31d.
Import Qz321.
Import alignment.
Import Qz322 Qz31f Qz24e Qz2f0 Qzfc Qzec.
Import Qz4f5 Qz4ec Qz4f4 Qz325 Qz323 Qz326 Qz319 Qz318 Qzaf Qz324.
Import Parameters SourceSemantics.

Import alignment.
Import Qz1c Qz4f6 Qz31a Qz162 Qz9d.
Import Qz740 Qz4f7 Qz742 Qz741 Qz9b Qz96.
Lemma raw_next_aligned p:aligned 3 (raw_next p)=true.
Proof. apply aligned_align. Qed.
Lemma raw_layout_value hp i:ordinaryDomain hp ->(i<=6)%nat ->
w2n(raw_base hp i)=w2n hp+416*N.of_nat i.
Proof.
intros Dom;induction i as [|i IH];intro Cap;[change(w2n hp=w2n hp+0);lia|].
rewrite Nat2N.inj_succ;change(raw_base hp (S i)) with(raw_next(raw_base hp i)).
pose proof(ordinary_cell hp Dom) as Bounds;change heapEnd with 33806089704 in Bounds.
assert(Prev:=IH ltac:(lia)).
assert(Al:aligned 3 (raw_base hp i)=true) by(destruct i;[exact(ordinary_aligned_cell hp Dom)|apply raw_next_aligned]).
apply aligned_iff in Al;change (w2n(raw_base hp i) mod 8=0) in Al.
unfold raw_next,heap_next;rewrite w2n_align;change(w2n(raw_base hp i+n2w 423)%w/8*8=w2n hp+416*N.succ(N.of_nat i)).
rewrite frame_slot_offset by(change(dimword 64) with 18446744073709551616;lia);lia.
Qed.
Lemma raw_layout_base hp i:ordinaryDomain hp ->(i<=6)%nat ->raw_base hp i=array_base hp (N.of_nat i).
Proof.
intros D Bound;pose proof(ordinary_cell hp D) as Room;change heapEnd with 33806089704 in Room.
rewrite <-(n2w_w2n(raw_base hp i)),<-(n2w_w2n(array_base hp (N.of_nat i))).
rewrite(raw_layout_value hp i D Bound),array_base_value by(change(dimword 64) with 18446744073709551616;lia);reflexivity.
Qed.
Lemma raw_workspace_layout {F} (s:state 64 F) hp ls:ordinaryDomain hp ->
locals s=raw_bind hp 0 array_names ls ->named_array_layout s hp.
Proof.
intros Dom L name idx Nth;unfold has_word;rewrite L.
do 6 (destruct idx as [|idx];[injection Nth as <-;cbn [array_names List.map raw_bind];rewrite !FLOOKUP_UPDATE;rewrite <-raw_layout_base by (exact Dom || lia);reflexivity|]).
destruct idx;discriminate Nth.
Qed.
Theorem mapped_inverse_work {F} (s t:state 64 F) r k:
mapped s -> evaluate(Qz2f0.inverse_body,s)=(r,t) ->r<>Some TimeOut ->
source_work statement_steps Qz2f0.inverse_body s=Some k ->k<=Qz2f0.inverse_cost.
Proof.
intros M E NT W;apply(full_initialized_inverse_work s t r k M);try assumption.
intros u Path;destruct(raw_inverse_workspace s u M Path) as (hp & st & ls & Map & Loc & Bound & Init).
assert(Ptr:has_word st(strlit "r0") hp) by(unfold has_word;rewrite Loc;cbn [raw_bind array_names List.map];rewrite !FLOOKUP_UPDATE;reflexivity).
pose proof(initialized_base_access st u hp Map Ptr Init) as Dom.
assert(Space:inverse_space hp).
{ split;[exact(proj1(ordinary_cell _ Dom))|split;[rewrite(raw_layout_value hp 6 Dom ltac:(lia)) in Bound;exact Bound|exact(ordinary_aligned_cell hp Dom)]]. }
refine(allocated_full_workspace u hp _ Space (layout_after_initialization st u hp (raw_workspace_layout st hp ls Dom Loc) Init)).
exact(Qz2ef.path_mapped _ _ _ _ Map (path_visits _ _ _ _ _ Init _ _ (reached_root initialized_body st))).
Qed.
End Qz743.

Module Qz744.
Import Base Classical.
Import panLang.
Import panSem.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit.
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
Import Qz2ad Qz2ac Qz144 Qz29d Qz1e2.
Import Qz116 Qz2c5 Qz1fc Qz285 Qz298.
Import Qz127 Qz16 Qzed Qz106 Qzfc Qz284 Qz326 Qz2f0 Qz318 Qzaf Qzb Qzf6.
Import alignment.
Import Qz6c2 Qz740.
Import Qz743.
Lemma mapped_frame_start_budget {F} root (start:state 64 F):reached_budget root start (function_body guestFn_frame_start) root_startup.
Proof.
refine(entry_quote_sound _ _ _ _ (bounded_inverse_dispatch_work root start _) startup_budget_checked).
intros s r t k Site M E NT W.
eapply N.le_trans;[exact(mapped_inverse_work s t r k M E NT W)|].
vm_compute;discriminate.
Qed.
Local Opaque depth_table root_startup driver_allowance guest_table function_body.
Theorem mapped_message_budget {F} root (start:state 64 F) driver price:
normal_lookup (message_table_at driver)(strlit "process_message_call")=Some price ->
reached_budget root start (function_body guestFn_run_frames) driver ->
reached_budget root start (function_body guestFn_process_message_call) price.
Proof.
intros Priced Driver.
assert(Base:reached_env root start (normal_lookup depth_table)).
{ intros f ps p sh n D Q;apply everywhere_reached;exact(depth_env _ _ _ _ _ D Q). }
assert(Decl:FLOOKUP guest_table(strlit "frame_open")=Some([(strlit "msg",One);(strlit "kind",One)],(function_body guestFn_frame_open,One))) by(vm_compute;reflexivity).
assert(Op:reached_budget root start (function_body guestFn_frame_open) 5856480364847).
{ apply everywhere_reached;exact(constructor_env _ _ _ _ _ Decl (f_equal snd checked_constructor_prices)). }
assert(St:FLOOKUP guest_table(strlit "frame_start")=Some([],(function_body guestFn_frame_start,One))) by(vm_compute;reflexivity).
assert(Dr:FLOOKUP guest_table(strlit "run_frames")=Some([],(function_body guestFn_run_frames,One))) by(vm_compute;reflexivity).
pose proof(reached_put root start _ _ _ _ _ _ Base Decl Op) as B.
pose proof(reached_put root start _ _ _ _ _ _ B St (mapped_frame_start_budget root start)) as C.
pose proof(reached_put root start _ _ _ _ _ _ C Dr Driver) as Seed.
assert(Table:reached_env root start (normal_lookup (message_table_at driver))).
{ unfold message_table_at;exact(fold_property add_counted_call (fun m=>reached_env root start(normal_lookup m)) (add_counted_reached root start) message_helpers (message_seed_at driver) Seed). }
assert(Wrapper:FLOOKUP guest_table(strlit "process_message_call")=Some([(strlit "msg",One)],(function_body guestFn_process_message_call,One))) by(vm_compute;reflexivity).
exact(Table _ _ _ _ _ Wrapper Priced).
Qed.
Import words.
Import lemmas.
Import Base Classical.
Import panLang.
Import panSem.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit.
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
Import Qz2ad Qz2ac Qz144 Qz29d Qz1e2.
Import Qz116 Qz2c5 Qz1fc Qz285 Qz298.
Import Qz6c2 Qz206 Qz207 Qz1a8 Qz1a9 Qzf6 Qzed Qz284 Qzfc Qz6f Qz16.
Import Qz6c3 Qz1ec Qz2dc Qz6c6 Qz267.
Import Qz6c7.
Local Opaque depth_table root_startup guest_table function_body witness_decode_work truncate_cost.
Theorem mapped_decoder_iteration_budget {F} root (start:state 64 F) decoder price:
decoder_frame_quote decoder=Some price ->
reached_budget root start (function_body guestFn_htab_truncate)(8+truncate_cost(2^64)) ->
reached_budget root start (function_body guestFn_decode_witness_to_mpt) decoder ->
reached_budget root start frame_iteration price.
Proof.
intros Checked Roll Decode.
assert(Base:reached_env root start (normal_lookup depth_table)).
{ intros f ps p sh n D Q;apply everywhere_reached;exact(depth_env _ _ _ _ _ D Q). }
assert(Decl:FLOOKUP guest_table(strlit "frame_open")=Some([(strlit "msg",One);(strlit "kind",One)],(function_body guestFn_frame_open,One))) by(vm_compute;reflexivity).
assert(Op:reached_budget root start (function_body guestFn_frame_open) 5856480364847).
{ apply everywhere_reached;exact(constructor_env _ _ _ _ _ Decl (f_equal snd checked_constructor_prices)). }
assert(St:FLOOKUP guest_table(strlit "frame_start")=Some([],(function_body guestFn_frame_start,One))) by(vm_compute;reflexivity).
assert(Dec:FLOOKUP guest_table(strlit "decode_witness_to_mpt")=Some([(strlit "db",One);(strlit "root_hash",One)],(function_body guestFn_decode_witness_to_mpt,One))) by(vm_compute;reflexivity).
assert(Tr:FLOOKUP guest_table(strlit "htab_truncate")=Some([(strlit "t",One);(strlit "n",One)],(function_body guestFn_htab_truncate,One))) by(vm_compute;reflexivity).
pose proof(reached_put root start _ _ _ _ _ _ Base Decl Op) as B.
pose proof(reached_put root start _ _ _ _ _ _ B St (mapped_frame_start_budget root start)) as C.
pose proof(reached_put root start _ _ _ _ _ _ C Dec Decode) as D.
pose proof(reached_put root start _ _ _ _ _ _ D Tr Roll) as Seed.
assert(Table:reached_env root start(normal_lookup(decoder_frame_table decoder))).
{ unfold decoder_frame_table;exact(fold_property add_counted_call (fun m=>reached_env root start(normal_lookup m)) (add_counted_reached root start) frame_helpers (decoder_frame_seed decoder) Seed). }
exact(reached_quote_sound root start _ _ Table _ _ (default_loops _) Checked).
Qed.

Lemma mapped_ordered_iteration_budget {F} root (start:state 64 F):
reached_budget root start (function_body guestFn_htab_truncate)(8+truncate_cost(2^64)) ->
(forall s,reached root start (function_body guestFn_decode_witness_to_mpt) s ->mapped s ->guest_arenas s) ->
reached_budget root start frame_iteration ordered_row.
Proof.
intros Roll Layout;apply(mapped_decoder_iteration_budget root start _ _ ordered_row_checked Roll).
intros s r t k Site M;exact(ordered_public_decoder s M (Layout s Site M) r t k).
Qed.
End Qz744.

Module Qz745.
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
Import Qz6d0 Qzb Qz6d1 Qz6c8 Qz2aa Qz6c4.
Import Qz6d7 Qz6d9 Qz1ec Qz35b Qz368.
Import Qz37a Qz6da Qz6db.
Import Qz6dc Qz6f7.
Import Qz1a8.
Import Qz302 Qz6f8 Qz716 Qz3e2.
Import Qz73f Qz73c Qz736 Qz733 Qz71c Qz717 Qz719 Qz71a.




Definition unit_state_root_quote:=full_root_calc counted_set_price unit_root_price from_witness_work.
Definition unit_state_root:=Eval vm_compute in match unit_state_root_quote with Some n=>n|None=>0 end.












Local Opaque sorted_bal_price capped_word_price unit_state_root counted_access_price full_root_calc transaction_cost incorporation_work capped_message_price.
End Qz745.

Module Qz746.
Import Base Classical.
Import panLang.
Import panSem panProps.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit.
Import Submission.
Import Qz0 Qz15 Qzd Qz1e Qzaf Qz1d0 Qz233 Qz246 Qz268 Qz26c Qz26a.
Open Scope N_scope.
Import Qz6c1 Qz11d Qz11c.
Import Qz462 Qz717 Qz657 Qz139 Qz247 Qz245 Qz223 Qz21b.
Import Qz26 Qz719 Qz71a Qz71b.
Import Qzf Qz71c Qz3a8.
Import Qz73c Qz736 Qz733.
Import Qz2f4 Qz73d Qz3e2 Qz6ca Qzf6 Qzfc Qz298 Qzed Qzf5 Qz2ff Qzf3 Qz3b6 Qz6f Qz284 Qz106 Qz303 Qz116 Qzf2.
Import Qz2f3 Qz21f.
Import Qz73e.
Import finite_map.
Import string.
Import mlstring.
Import Qz745 Qz73f.

Local Opaque trie_ops_table segment_price guest_table panSem.evaluate.




Local Transparent guest_table panSem.evaluate.
End Qz746.

Module Qz747.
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
Import Qz3a8 Qz732 Qz736 Qz1dd Qz733.
Definition trie_arena_site (p:prog 64):=heap_observer p ||match p with panLang.Call _ f _=>bool_decide(f=strlit "_collapse_branch")|Seq _ (Assign Local k (panLang.Load One _))=>bool_decide(k=strlit "top")|_=>false end.




Section Observer.
Context {F:Type}(root:prog 64)(start:state 64 F).
Hypothesis Code:code start=guest_table.
Hypothesis Base:base_addr start=n2w sourceBase.
Hypothesis Releases:release_sites root start.
Let Valid p (s:state 64 F):=directly_safe p /\guest_arenas s.
Let Closed p:=excludes_site trie_arena_site arena_family p=true.


End Observer.
Local Opaque guestAst guest_table evaluate.
End Qz747.

Module Qz748.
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
Definition window_rows processing:=(row_fixed+processing)*(1+transaction_capacity).
Lemma window_transaction_loop {F} root(start:state 64 F) processing:
reached_budget root start tx_body processing ->reached_budget root start tx_loop(4+window_rows processing).
Proof.
intros P s r t k At M E Good Work.
pose proof(Qz26d.priced_row root start processing P) as Price.
set(b:=26+mapped_decoder_price+processing) in *.
assert(B:k<=4+(4+b)*(1+transaction_rank s)).
{ eapply(ranked_fine_work statement_steps tx_guard tx_iteration
(fun st j=>mapped st /\reached root start tx_loop st /\j=1+transaction_rank st) b);
[|exact(conj M (conj At eq_refl))|exact E|exact Good|exact Work].
intros st j w res u (Map & Visit & ->) G Nz Tick Step NT.
assert(Row:reached root start tx_iteration(dec_clock st)) by(eapply reached_child;[exact Visit|eapply while_body_run;eassumption || lia]).
split;[intros h;exact(Price _ _ _ h Row Map Step NT)|].
destruct res as[exit|];[destruct exit|];try lia.
- exfalso;exact(no_continue_checked tx_iteration eq_refl _ _ Step).
- exists(1+transaction_rank u);split;[pose proof(transaction_rank_step st u (proj2 Map) Step);lia|].
split;[exact(mapped_preserved _ _ _ _ Step Map)|split;[|reflexivity]].
eapply reached_child;[exact Visit|eapply while_next_run;[exact G|exact Nz|lia|exact Step|auto]]. }
unfold window_rows;change (row_fixed+processing) with (4+b) || replace(row_fixed+processing) with (4+b) by(unfold b,row_fixed;lia).
pose proof(transaction_rank_cap s);nia.
Qed.
Definition window_block_sites update digest processing (other:mlstring->N) f:=
if bool_decide(f=loop_name) then window_rows processing else if bool_decide(f=strlit "build_mpt_indexed")
then sized_trie_work update digest else other f.










Local Opaque sorted_bal_price capped_word_price unit_state_root counted_access_price full_root_calc transaction_cost incorporation_work capped_message_price.
End Qz748.

Module Qz749.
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
Definition unwind_floor:=sourceBase-8.
Definition unwind_slots_left (address:N):=1+(heapEnd+39-N.max unwind_floor address)/40.
Definition unwind_pass_limit:=Eval vm_compute in unwind_slots_left 0.
End Qz749.

Module Qz74a.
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
Import Qz8b Qza8 Qz9d.
Import Qzeb Qz385 Qz71d Qz732 Qz735 Qz731.
Import Qz73a Qz738 Qz160 Qz650 Qz119 Qzec.
Import Qz73c Qz749.
Import Qz3b6 Qz102 Qz116 Qzfc Qz303 Qz284 Qzed Qz106 Qz298 Qzf2.
Import Qz15 Qz6ca Qz701 Qz302 Qz6f8.
Import Qz715.
Import Qz3e2.
Import Qz73b Qz736 Qz733 Qz2ef.
Definition transition_up:=4+(4+segment_price erase_unwind unwind_step_ticks)*unwind_pass_limit.
Definition transition_delete_price:=Eval vm_compute in (2+(2+(2+(1+(counted_down+(1+(transition_up+2))))))).
Local Opaque segment_price.
End Qz74a.

Module Qz74b.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzf Qzd Qz2f4 Qzf5 Qz2f3 Qz2fd Qz302 Qzc Qzb Qz119 Qzad Qz105 Qz1e Qz1d0 Qz6f.
Open Scope N_scope.
Import Qz159 Qz9c Qz9d Qz22 Qz2f8 Qz2f7 Qzc7 Qz8e Qzb2.
Import asm.
Import Qz2fb Qz702.
Local Opaque evaluate.
Import Qz703 Qz704 Qz101 Qza1 Qz2f5 Qz8a Qz100.
Import Qz705 Qz707 Qz706 Qzcc.
Import Qz708 Qz709.
Import Qz70c Qz70b Qz70e Qz70d Qz710 Qz70f Qz70a Qz713 Qza0 Qz102 Qz21f Qzf3 Qzeb Qz70.
Import FunctionalExtensionality.
Import Qz714 Qz304.
Import Qzf6 Qz701 Qz700.
Definition needs_node {F} p:=forall(s t:state 64 F),evaluate(p,s)=(None,t) ->
exists n,has_word s(strlit "node")n.
Lemma choice_needs_node {F}:@needs_node F insert_choice.
Proof.
intros s t E;let p:=eval hnf in insert_choice in change(evaluate(p,s)=(None,t)) in E.
rewrite evaluate_eqn in E;cbn [evaluate_body eval] in E.
destruct(FLOOKUP(locals s)(strlit "node")) as [[[n]| |]|] eqn:N;try discriminate E;exists n;exact N.
Qed.
Lemma decl_needs_node {F} k sh e p:k<>strlit "node" ->@needs_node F p ->@needs_node F(Dec k sh e p).
Proof.
intros Other P s t E;destruct(normal_decl _ _ _ _ _ _ E) as (val & z & _ & B & _).
destruct(P _ _ B) as (n & N);exists n;unfold has_word in *;cbn [set_var set_locals locals] in N;
rewrite FLOOKUP_UPDATE in N;destruct(decide _);congruence.
Qed.
Lemma row_needs_node {F}:@needs_node F insert_row.
Proof.
repeat(apply decl_needs_node;[discriminate|]).
intros s t E;destruct(sequence_normal _ _ _ _ E) as (u & Reset & Rest).
destruct(sequence_normal _ _ _ _ Rest) as (v & Choice & Tail).
destruct(choice_needs_node u v Choice) as (n & N);exists n;unfold has_word in *.
lazymatch type of Reset with evaluate(?p,s)=_=>rewrite(framed_sound (strlit "node") p eq_refl s u None Reset I) in N end;exact N.
Qed.
End Qz74b.

Module Qz74c.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Qz2f6 Qz2f4 Qz2f3 Qz1d1 Qz8e Qz8a Qz1d0 Qz159 Qz2f5 Qzc Qzb Qz100 Qzf5 Qzf.
Open Scope N_scope.
Import Qzb1.
Definition binary_go {F}(s:state 64 F):=has_word s(strlit "go")(n2w 0) \/has_word s(strlit "go")(n2w 1).
Definition flag_write (p:prog 64):bool:=match p with
|Assign Local key (panLang.Const w)=>bool_decide(key=strlit "go" /\(w=n2w 0 \/ w=n2w 1))|_=>false end.
Example insert_flag_writes:check_local_post flag_write [strlit "go"] insert_row=true.
Proof. vm_compute;reflexivity. Qed.
Lemma insert_flag_binary {F}(s t:state 64 F):binary_go s ->evaluate(insert_row,s)=(None,t) ->binary_go t.
Proof.
intros Old Run;refine(check_local_post_sound insert_row s [strlit "go"] binary_go _ flag_write _
insert_row insert_flag_writes s t (reached_root _ _) Run Old).
- intros a b S;unfold binary_go,has_word;rewrite(S _ (or_introl eq_refl));auto.
- intros p a b Mark Site E _;unfold flag_write in Mark.
repeat match type of Mark with context[match ?x with _=>_ end]=>destruct x;try discriminate Mark end.
apply bool_decide_spec in Mark as[-> [->| ->]];
destruct(assignment_state _ _ _ _ E) as(v & [= <-] & ->);
unfold binary_go,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;auto.
Qed.
End Qz74c.

Module Qz74d.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzf Qzd Qz2f4 Qzf5 Qz2f3 Qz2fd Qz302 Qzc Qzb Qz119 Qzad Qz105 Qz1e Qz1d0 Qz6f.
Open Scope N_scope.
Import Qz159 Qz9c Qz9d Qz22 Qz2f8 Qz2f7 Qzc7 Qz8e Qzb2.
Import asm.
Import Qz2fb Qz702.
Local Opaque evaluate.
Import Qz703 Qz704 Qz101 Qza1 Qz2f5 Qz8a Qz100.
Import Qz705 Qz707 Qz706 Qzcc.
Import Qz708 Qz709.
Import Qz70c Qz70b Qz70e Qz70d Qz710 Qz70f Qz70a Qz713 Qza0 Qz102 Qz21f Qzf3 Qzeb Qz70.
Import FunctionalExtensionality.
Import Qz8b Qz3b6 Qz71d.
Import Parameters.
Lemma insertion_choice_domain {F}(s t:state 64 F) node:
mapped s ->has_word s(strlit "node")node ->evaluate(insert_choice,s)=(None,t) ->w2n node<heapEnd.
Proof.
intros Map N E;let p:=eval hnf in insert_choice in change(evaluate(p,s)=(None,t)) in E.
pose proof(branch_guard s _ node (n2w 0) N) as Guard;destruct(bool_decide(node=n2w 0)) eqn:Null.
- apply bool_decide_spec in Null;subst;vm_compute;reflexivity.
- rewrite(take_false _ _ _ _ Guard) in E;destruct(normal_decl _ _ _ _ _ _ E) as(val & fin & Read & _).
destruct(loaded_inside false (increment(strlit "node")(n2w 0)) s val (proj2 Map) Read) as(addr & A & R).
rewrite(increment_eval _ _ _ _ N),(proj1 WORD_ADD_0) in A;injection A as <-;lia.
Qed.
Lemma returning_insert_node {F}(s t:state 64 F)node:
mapped s ->has_word s(strlit "node")node ->evaluate(insert_row,s)=(None,t) ->w2n node<heapEnd.
Proof.
intros Map N Run.
do 4 (destruct(normal_decl _ _ _ _ _ _ Run) as(?x & ?u & ?Read & Tail & _);clear Run;rename Tail into Run).
destruct(sequence_normal _ _ _ _ Run) as(v & Reset & Rest).
destruct(sequence_normal _ _ _ _ Rest) as(z & Choose & Last).
destruct(assigned_value _ _ _ _ Reset) as(zero & [= <-] & ->).
lazymatch type of Choose with evaluate(_,?st)=_=>apply(insertion_choice_domain st z node);[exact Map| |exact Choose] end.
unfold has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact N.
Qed.
Definition insert_cache_limit:=heapEnd+24.
Lemma changed_insert_address {F}(s t:state 64 F) a:
mapped s ->cursor_or_empty s ->evaluate(insert_row,s)=(None,t) ->~inactive(strlit "go")t ->
memory t a<>memory s a ->w2n a<insert_cache_limit.
Proof.
intros Map Cur Run On Changed;destruct(insert_row_cache s t (proj1 Map) Cur Run) as[Off|(_ & node & slot & N & S & Foot)];[contradiction|].
pose proof(returning_insert_node s t node Map N Run) as Bound.
rewrite Foot in Changed;destruct(bool_decide(repaired_cache slot node a)) eqn:Cell;[|contradiction].
apply bool_decide_spec in Cell;destruct Cell as[[->|[->| ->]] _];unfold insert_cache_limit,word_add;rewrite w2n_n2w;
change(heapEnd) with 33806089704 in *;change(dimword 64) with 18446744073709551616;
change(w2n(n2w 8:word 64)) with 8 || change(w2n(n2w 16:word 64)) with 16 || change(w2n(n2w 24:word 64)) with 24;
rewrite N.mod_small by lia;lia.
Qed.
End Qz74d.

Module Qz74e.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzf Qzd Qz2f4 Qzf5 Qz2f3 Qz2fd Qz302 Qzc Qzb Qz119 Qzad Qz105 Qz1e Qz1d0 Qz6f.
Open Scope N_scope.
Import Qz159 Qz9c Qz9d Qz22 Qz2f8 Qz2f7 Qzc7 Qz8e Qzb2.
Import asm.
Import Qz2fb Qz702.
Local Opaque evaluate.
Import Qz703 Qz704 Qz101 Qza1 Qz2f5 Qz8a Qz100.
Import Qz705 Qz707 Qz706 Qzcc.
Import Qz708 Qz709.
Import Qz70c Qz70b Qz70e Qz70d Qz710 Qz70f Qz70a Qz713 Qza0 Qz102 Qz21f Qzf3 Qzeb Qz70.
Import FunctionalExtensionality.

Definition packed_cursor (slot node:word 64):N:=
if bool_decide(slot=n2w 0) then w2n node
else if bool_decide(node=n2w 0) then dimword 64+w2n slot else 2*dimword 64+w2n slot.
Lemma packed_cursor_limit slot node:packed_cursor slot node<3*dimword 64.
Proof. unfold packed_cursor;pose proof(w2n_lt slot);pose proof(w2n_lt node);repeat destruct(bool_decide _);lia. Qed.
Lemma packed_cursor_inj m slot node slot' node':
(slot<>n2w 0 ->node<>n2w 0 ->m slot=panSem.Word node) ->
(slot'<>n2w 0 ->node'<>n2w 0 ->m slot'=panSem.Word node') ->
packed_cursor slot node=packed_cursor slot' node' ->slot=slot' /\node=node'.
Proof.
intros L R;unfold packed_cursor;pose proof(w2n_lt slot);pose proof(w2n_lt slot');pose proof(w2n_lt node);pose proof(w2n_lt node').
destruct(bool_decide(slot=n2w 0)) eqn:S0;destruct(bool_decide(slot'=n2w 0)) eqn:S1;
destruct(bool_decide(node=n2w 0)) eqn:N0;destruct(bool_decide(node'=n2w 0)) eqn:N1;
repeat match goal with H:bool_decide ?P=true |- _=>apply bool_decide_spec in H
|H:bool_decide ?P=false |- _=>let N:=fresh in assert(N:~P) by(intro K;pose proof(proj2(bool_decide_spec P) K);congruence);clear H end;
intro Equal;try lia;try solve[split;[congruence|apply w2n_11;lia]|split;[apply w2n_11;lia|congruence]].
assert(S:slot=slot') by(apply w2n_11;lia);subst slot';split;[reflexivity|].
assert(A:m slot=panSem.Word node) by auto;assert(B:m slot=panSem.Word node') by auto;congruence.
Qed.
Definition cursor_word {F}(s:state 64 F)k:word 64:=n2w(local_index s k).
Lemma cursor_word_ok {F}(s:state 64 F) k w:has_word s(strlit k)w ->cursor_word s k=w.
Proof. intro H;unfold cursor_word,local_index;rewrite(ordered_index_word w2n _ _ _ H),n2w_w2n;reflexivity. Qed.
Definition cursor_label {F}(s:state 64 F):=packed_cursor(cursor_word s "slot")(cursor_word s "node").
Definition cursor_registers:=map strlit ["level";"result"].
Definition cursor_radix:=3*dimword 64.
Definition insertion_label {F}(s:state 64 F):=cursor_label s+cursor_radix*encode_slots cursor_registers s.
Definition insertion_labels:=cursor_radix*bank_size cursor_registers.
Lemma insertion_label_bound {F}(s:state 64 F):insertion_label s<insertion_labels.
Proof.
unfold insertion_label,insertion_labels,cursor_radix,cursor_label;pose proof(packed_cursor_limit (cursor_word s "slot")(cursor_word s "node")).
pose proof(slot_bank_bound cursor_registers s);change(dimword 64) with 18446744073709551616 in *;lia.
Qed.
Lemma cursor_contents {F}(s:state 64 F):cursor_or_empty s ->
let p:=cursor_word s "slot" in let n:=cursor_word s "node" in
p<>n2w 0 -> n<>n2w 0 ->memory s p=panSem.Word n.
Proof.
intros [(p & n & P & N & H)|N];cbv zeta;rewrite(cursor_word_ok _ _ _ N).
- rewrite(cursor_word_ok _ _ _ P);auto.
- contradiction.
Qed.

Lemma insertion_label_recovers {F}(s u:state 64 F):
cursor_or_empty s ->cursor_or_empty u ->memory s=memory u ->
insertion_label s=insertion_label u ->
encode_slots(map strlit ["node";"slot";"level";"result"])s=
encode_slots(map strlit ["node";"slot";"level";"result"])u.
Proof.
intros S U Mem Eq;unfold insertion_label in Eq.
pose proof(packed_cursor_limit (cursor_word s "slot")(cursor_word s "node")) as L.
pose proof(packed_cursor_limit (cursor_word u "slot")(cursor_word u "node")) as R.
fold(cursor_label s) in L;fold(cursor_label u) in R;unfold cursor_radix in Eq.
change(dimword 64) with 18446744073709551616 in Eq,L,R.
assert(Reg:encode_slots cursor_registers s=encode_slots cursor_registers u) by lia.
assert(Label:cursor_label s=cursor_label u) by lia.
pose proof(cursor_contents s S) as Cs;pose proof(cursor_contents u U) as Cu;rewrite <-Mem in Cu.
destruct(packed_cursor_inj _ _ _ _ _ Cs Cu Label) as[Slot Node].
unfold cursor_word in Slot,Node;apply(f_equal w2n) in Slot,Node;rewrite !w2n_n2w in Slot,Node.
assert(Bnd:forall (st:state 64 F) key,local_index st key<dimword 64).
{ intros st key;unfold local_index,ordered_index;destruct(FLOOKUP(locals st)(strlit key)) as [[[w]| |]|];try reflexivity;apply w2n_lt. }
rewrite !N.mod_small in Slot,Node by apply Bnd.
change(local_index s "node"+dimword 64*(local_index s "slot"+dimword 64*encode_slots cursor_registers s)=
local_index u "node"+dimword 64*(local_index u "slot"+dimword 64*encode_slots cursor_registers u)).
rewrite Slot,Node,Reg;reflexivity.
Qed.
End Qz74e.

Module Qz74f.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzf Qzd Qz2f4 Qzf5 Qz2f3 Qz2fd Qz302 Qzc Qzb Qz119 Qzad Qz105 Qz1e Qz1d0 Qz6f.
Open Scope N_scope.
Import Qz159 Qz9c Qz9d Qz22 Qz2f8 Qz2f7 Qzc7 Qz8e Qzb2.
Import asm.
Import Qz2fb Qz702.
Local Opaque evaluate.
Import Qz703 Qz704 Qz101 Qza1 Qz2f5 Qz8a Qz100.
Import Qz705 Qz707 Qz706 Qzcc.
Import Qz708 Qz709.
Import Qz70c Qz70b Qz70e Qz70d Qz710 Qz70f Qz70a Qz713 Qza0 Qz102 Qz21f Qzf3 Qzeb Qz70.
Import FunctionalExtensionality.
Import Qz714 Qz74c Qz74d Qz74e.
Definition insertion_registers:=map strlit ["node";"slot";"level";"result"].
Lemma encode_slots_app {F}(s:state 64 F) xs ys:
encode_slots (xs++ys) s=encode_slots xs s+bank_size xs*encode_slots ys s.
Proof.
induction xs as[|x xs IH];[change(encode_slots ys s=0+1*encode_slots ys s);lia|].
cbn [List.app encode_slots];rewrite IH.
unfold bank_size;cbn [List.length];rewrite Nat2N.inj_succ,N.pow_succ_r';ring.
Qed.
Definition running_insert {F}(entry s:state 64 F):=fallback_state entry s /\has_word s(strlit "go")(n2w 1).
Lemma reconstruct_running_insert {F}(entry s u:state 64 F):
running_insert entry s ->running_insert entry u ->
encode_slots insertion_registers s=encode_slots insertion_registers u ->
insertion_environment s=insertion_environment u ->set_clock(clock s)u=s.
Proof.
intros [S Go] [U Go'] Index Env;apply(reconstruct_insert_state entry s u S U);[|exact Env].
change(encode_slots(insertion_registers++[strlit "go"])s=encode_slots(insertion_registers++[strlit "go"])u).
rewrite !encode_slots_app,Index;cbn [encode_slots];rewrite(ordered_index_word w2n _ _ _ Go),(ordered_index_word w2n _ _ _ Go');reflexivity.
Qed.
Definition running_insert_iterations:=1+(1+insert_cache_limit)*insertion_labels.
Definition running_insert_loop:=4+(4+segment_price insert_row insert_step_ticks)*running_insert_iterations.
Local Opaque insert_cache_limit occupied_prefix occupied_heap bank_size encode_slots insert_row segment_price.
Theorem running_insert_descent {F} (s:state 64 F):
mapped s ->cursor_or_empty s ->words_in changing_slots s ->has_word s(strlit "go")(n2w 1) ->
Qz119.work_at s (While descent_guard insert_row) running_insert_loop.
Proof.
intros M Cur Words Go r t k Run NT W.
assert(Init:running_insert s s) by exact(conj(conj M(conj Cur(conj Words(fun k _=>eq_refl))))Go).
pose proof(phased_while_fine statement_steps descent_guard insert_row (running_insert s)
(fun st=>occupied_prefix (N.to_nat insert_cache_limit)(memory st)) insertion_label insertion_environment
insertion_labels (segment_price insert_row insert_step_ticks) insert_fine_row
(fun st H=>proj1(proj1 H)) (fun st _=>insertion_label_bound st)
(fun a b Sa Sb Lab Env=>reconstruct_running_insert s a b Sa Sb
(insertion_label_recovers a b (proj1(proj2(proj1 Sa))) (proj1(proj2(proj1 Sb))) (f_equal fst Env) Lab) Env)) as Bound.
assert(Step:forall st res u,running_insert s st ->0<clock st ->
evaluate(insert_row,dec_clock st)=(res,u) ->repeats_loop res=true ->
(running_insert s u /\occupied_prefix (N.to_nat insert_cache_limit)(memory u)<=occupied_prefix (N.to_nat insert_cache_limit)(memory st) /\
(occupied_prefix (N.to_nat insert_cache_limit)(memory u)=occupied_prefix (N.to_nat insert_cache_limit)(memory st) ->insertion_environment u=insertion_environment st)) \/
enters_loop descent_guard u=false).
{ intros st res u [(Map & Link & Slots & Frame) Flag] _ E Repeats.
destruct res as [o|];[destruct o;try discriminate Repeats;exfalso;exact(row_no_continue _ _ E)|].
destruct(classical_dec(inactive(strlit "go")u)) as [Off|Live].
- right;unfold enters_loop;cbn [descent_guard run_guard eval];unfold inactive,has_word in Off;rewrite Off;reflexivity.
- left;destruct(continuing_row_heap st u (proj1 Map) Link E Live) as [Next Clear].
split.
+ split;[|destruct(insert_flag_binary (dec_clock st) u (or_intror Flag) E) as[Z|One];[contradiction|exact One]].
split;[exact(mapped_preserved _ _ _ _ E Map)|split;[exact Next|split;[exact(row_keeps_scalar_slots changing_slots (dec_clock st) u Slots E)|]]].
intros key Out;rewrite(row_outside_slots _ _ E key Out);exact(Frame key Out).
+ split;[exact(prefix_mono _ _ _ Clear)|intro Same].
assert(Heap:memory u=memory st).
{ apply functional_extensionality;intro a;destruct(decide(memory u a=memory st a)) as [Eq|Diff];[exact Eq|].
pose proof(changed_insert_address (dec_clock st) u a Map Link E Live Diff) as Inside.
pose proof(prefix_drop (N.to_nat insert_cache_limit) (memory st) (memory u) Clear (N.to_nat(w2n a))
(nat_projection_lt _ _ Inside) ltac:(rewrite N2Nat.id,n2w_w2n;exact Diff));lia. }
destruct(row_quiet_or_off (dec_clock st) u (proj1 Map) E) as [Stop|Unchanged];[contradiction|].
unfold insertion_environment;rewrite Heap,Unchanged;reflexivity. }
specialize(Bound Step s r t k Init Run NT W);unfold running_insert_loop,running_insert_iterations.
change(statement_steps(While descent_guard insert_row)) with 4 in Bound.
eapply N.le_trans;[exact Bound|];apply N.add_le_mono_l,N.mul_le_mono_l,N.add_le_mono_l,N.mul_le_mono_r,N.add_le_mono_l;pose proof(prefix_cap (N.to_nat insert_cache_limit)(memory s)) as Cap;rewrite N2Nat.id in Cap;exact Cap.
Qed.
End Qz74f.

Module Qz750.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzf Qzd Qz2f4 Qzf5 Qz2f3 Qz2fd Qz302 Qzc Qzb Qz119 Qzad Qz105 Qz1e Qz1d0 Qz6f.
Open Scope N_scope.
Import Qz159 Qz9c Qz9d Qz22 Qz2f8 Qz2f7 Qzc7 Qz8e Qzb2.
Import asm.
Import Qz2fb Qz702.
Local Opaque evaluate.
Import Qz703 Qz704 Qz101 Qza1 Qz2f5 Qz8a Qz100.
Import Qz705 Qz707 Qz706 Qzcc.
Import Qz708 Qz709.
Import Qz70c Qz70b Qz70e Qz70d Qz710 Qz70f Qz70a Qz713 Qza0 Qz102 Qz21f Qzf3 Qzeb Qz70.
Import FunctionalExtensionality.
Import Qz714 Qz304.
Import Qz74b Qz74f Qz715 Qz700 Qz701 Qz15.
Definition running_entry_price:=declaration_work insertion_prologue
(1+running_insert_loop+(1+operand_steps(Var Local(strlit "result"):exp 64))).
Local Opaque running_insert_loop.
Theorem running_entry_work {F} (s:state 64 F) node level:
mapped s ->has_word s(strlit "node") node ->has_word s(strlit "level")level ->
Qz119.work_at s (function_body guestFn__mpt_insert_node) running_entry_price.
Proof.
intros M Node Level;rewrite insertion_prologue_checked;apply declaration_work_sound.
cbn [insertion_prologue insert_decl insertion_tail after_declarations];intros x [= <-] y [= <-] z [= <-].
set(entry:=set_var(strlit "go")(ValWord(n2w 1))(set_var(strlit "slot")(ValWord(n2w 0))(set_var(strlit "result")(ValWord(n2w 0))s))).
assert(Scalars:words_in changing_slots entry).
{ intros key K;cbn [changing_slots List.map List.In] in K;destruct K as [<-|[<-|[<-|[<-|[<-|[]]]]]];
unfold has_word,entry;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;
first [exists node;exact Node|exists level;exact Level|eexists;reflexivity]. }
assert(Link:cursor_or_empty entry).
{ left;exists(n2w 0),node;unfold has_word,entry;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;
split;[reflexivity|split;[exact Node|congruence]]. }
intros r t k E NT W;refine(fine_then_return (While descent_guard insert_row) _ entry t r k _ _ E NT W).
apply(running_insert_descent entry M Link Scalars);unfold entry,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
Qed.
Import Qzf6.
Lemma invalid_node_budget {F} (s:state 64 F) iterations:1<=iterations ->
mapped s ->(~exists n,has_word s(strlit "node")n) ->
Qz119.work_at s (While descent_guard insert_row) (4+(4+segment_price insert_row insert_step_ticks)*iterations).
Proof.
intros One M Bad r t k E NT W;set(price:=segment_price insert_row insert_step_ticks).
assert(B:k<=statement_steps(While descent_guard insert_row)+(statement_steps(While descent_guard insert_row)+price)*1).
{ eapply(ranked_fine_work statement_steps descent_guard insert_row (fun st j=>st=s /\j=1) price);
[|split;reflexivity|exact E|exact NT|exact W].
intros st j x res u [-> ->] G NZ Pos B Ok;split;[intros h H;exact(insert_fine_row (dec_clock s) _ _ _ M B Ok H)|].
destruct res as [o|];[destruct o|];try reflexivity;exfalso;first[exact(row_no_continue _ _ B)|exact(Bad(row_needs_node (dec_clock s) u B))]. }
change(statement_steps(While descent_guard insert_row)) with 4 in B.
eapply N.le_trans;[exact B|];apply N.add_le_mono_l,N.mul_le_mono_l;exact One.
Qed.
Local Transparent running_insert_loop.
Lemma running_from_level {F} (s:state 64 F) level:
mapped s ->has_word s(strlit "level")level ->
Qz119.work_at s (function_body guestFn__mpt_insert_node) running_entry_price.
Proof.
intros M L;destruct(classical_dec(exists node,has_word s(strlit "node")node)) as [[n N]|Bad].
- exact(running_entry_work s n level M N L).
- rewrite insertion_prologue_checked;apply declaration_work_sound.
cbn [insertion_prologue insert_decl insertion_tail after_declarations];intros x [= <-] y [= <-] z [= <-].
intros r t k E NT W;eapply fine_then_return;[|exact E|exact NT|exact W].
apply(invalid_node_budget _ running_insert_iterations);[unfold running_insert_iterations;lia|exact M|];intros (n & N);apply Bad;exists n.
unfold has_word in *;cbn [set_var set_locals locals] in N;rewrite !FLOOKUP_UPDATE in N;exact N.
Qed.
Theorem installed_running_insert {F} (start:state 64 F):code start=guest_table ->
reached_budget Qz15.entry_call start (function_body guestFn__mpt_insert_node) running_entry_price.
Proof.
intros C s r t k Site M;destruct(reached_short_insertion start s C Site) as (n & K & Zero & Bound).
exact(running_from_level s (n2w 0) M Zero r t k).
Qed.
End Qz750.

Module Qz751.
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
Import Qz8b Qza8 Qz9d.
Import Qzeb Qz385 Qz71d Qz732 Qz735 Qz731.
Import Qz73a Qz738 Qz160 Qz650 Qz119 Qzec.
Import Qz73c Qz749.
Import Qz3b6 Qz102 Qz116 Qzfc Qz303 Qz284 Qzed Qz106 Qz298 Qzf2.
Import Qz15 Qz6ca Qz701 Qz302 Qz6f8.
Import Qz715.
Import Qz3e2.
Import Qz73b Qz736 Qz733 Qz2ef.
Import Qz74a Qz750.
Definition running_set_table:=fold_left add_counted_call trie_wrappers (trie_ops_table
|+ (strlit "_mpt_insert_node",running_entry_price) |+ (strlit "_mpt_delete_node_body",transition_delete_price)).
Definition running_set_price:=Eval vm_compute in match normal_lookup running_set_table(strlit "mpt_set") with Some n=>n|None=>0 end.
Lemma running_set_checked:normal_lookup running_set_table(strlit "mpt_set")=Some running_set_price.
Proof. vm_compute;reflexivity. Qed.
End Qz751.

Module Qz752.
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
Open Scope N_scope.
Local Opaque guest_table evaluate.
Import Qz192 Qz1f Qz12c Qz9c Qz171.
Import asm.
Import Qz193 Qz13a Qz9d Qz129.
Import Qz194 Qz8b.
Import Qz195.
Import Qz197.
Import Qz1a7.
Import Qz196 Qz1e Qzf6 Qz70 Qz6f Qzeb Qzbf.
Import Qz1a8 Qz1d0 Qz1a9.
Definition truncate_rank {F} (s:state 64 F):N:=1+match eval s(table_arg 24) with
|Some(Val(Word w))=>w2n w|_=>0 end.
Lemma truncate_rank_bound {F} (s:state 64 F):truncate_rank s<=2^64.
Proof.
unfold truncate_rank;destruct(eval s(table_arg 24)) as [[[w]| | ]|];try lia;pose proof(w2n_lt w);change (w2n w<2^64) in H;lia.
Qed.
Lemma truncate_guard_fields {F} (s:state 64 F) v:eval s truncate_guard=Some(ValWord v) ->v<>n2w 0 ->
exists tab saved current,has_word s(strlit "t")tab /\has_word s(strlit "n")saved /\
memaddrs s(tab+n2w 24)%w /\gas_cell s tab 24=Word current /\w2n saved<w2n current.
Proof.
intros G NZ;unfold truncate_guard in G;cbn [eval] in G.
destruct(FLOOKUP(locals s)(strlit "n")) as [[[saved]| | ]|] eqn:N;try discriminate G.
destruct(eval s(table_arg 24)) as [[[current]| | ]|] eqn:C;try discriminate G.
cbn [ValWord word_cmp] in G;rewrite word_lo_w2n in G;destruct(N.ltb_spec (w2n saved)(w2n current));[|injection G as <-;contradiction].
unfold table_arg in C;cbn [eval] in C.
destruct(FLOOKUP(locals s)(strlit "t")) as [[[tab]| | ]|] eqn:T.
all:try solve[unfold increment in C;cbn [eval extra.OPT_MMAP] in C;rewrite T in C;discriminate C].
rewrite(increment_eval s _ tab _ T) in C;cbn [mem_load mem_load_f ValWord is_wf_shape] in C.
destruct(classical_dec _) as [D|D];[|discriminate C].
destruct(memory s(tab+n2w 24)%w) eqn:Cell;injection C as <-.
exists tab,saved,w;repeat split;assumption.
Qed.
End Qz752.

Module Qz753.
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
Open Scope N_scope.
Local Opaque guest_table evaluate.
Import Qz192 Qz1f Qz12c Qz9c Qz171.
Import asm.
Import Qz193 Qz13a Qz9d Qz129.
Import Qz194 Qz8b.
Import Qz195.
Import Qz197.
Import Qz1a7.
Import Qz196 Qz1e Qzf6 Qz70 Qz6f Qzeb Qzbf.
Import Qz1a8 Qz1a9.
Import Qz752.
Import Qz1d0.
Definition rollback_loop_extra (_:exp 64)(_:prog 64):option N:=Some((7+5268402250320)*2^64).
End Qz753.

Module Qz754.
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
Open Scope N_scope.
Local Opaque guest_table evaluate.
Import Qz192 Qz1f Qz12c Qz9c Qz171.
Import asm.
Import Qz193 Qz13a Qz9d Qz129.
Import Qz194 Qz8b.
Import Qz195.
Import Qz197.
Import Qz1a7.
Import Qz196 Qz1e Qzf6 Qz70 Qz6f Qzeb Qzbf.
Import Qz1a8 Qz1d0 Qz1a9.
Import Qz752.
Import Qz1d1.
Lemma binding_return_frame {F} k sh f args q root (start s t:state 64 F) ret :
reached root start (DecCall k sh f args q) s ->
evaluate(DecCall k sh f args q,s)=(Some(panSem.Return ret),t) ->
exists vs b ls rt val z last,
extra.OPT_MMAP (eval s) args=Some vs /\ lookup_code (code s) f vs=Some(b,(ls,rt)) /\
reached root start b (set_locals ls (dec_clock s)) /\
evaluate(b,set_locals ls (dec_clock s))=(Some(panSem.Return val),z) /\
reached root start q (set_var k val (set_locals(locals s)z)) /\
evaluate(q,set_var k val (set_locals(locals s)z))=(Some(panSem.Return ret),last) /\ t=leave_local s last k.
Proof.
intros R E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E.
destruct (extra.OPT_MMAP _ _) as [vs|] eqn:A;[|discriminate].
destruct (lookup_code _ _ _) as [[b [ls rt]]|] eqn:L;[|discriminate].
destruct (clock s=?0) eqn:C;[discriminate|apply N.eqb_neq in C];rewrite fix_clock_evaluate in E.
destruct (evaluate(b,_)) as [[r|] z] eqn:Call;[destruct r|];try discriminate E.
destruct (_ && _)%bool eqn:Sh;[|discriminate];apply Bool.andb_true_iff in Sh as [S T];apply bool_decide_spec in S,T.
destruct (evaluate(q,_)) as [r last] eqn:Tail;injection E as -> <-.
assert (Entry:entry_call s f args b ls rt) by (exists vs;auto).
eexists vs,b,ls,rt,_,z,last;split;[reflexivity|];split;[exact L|].
split;[eapply reached_child;[exact R|eapply bound_run;exact Entry]|].
split;[exact Call|];split;[eapply reached_child;[exact R|eapply continuation_run;eassumption]|split;[exact Tail|reflexivity]].
Qed.
Lemma declaration_return_frame {F} k sh e q root (start s t:state 64 F) ret :
reached root start (Dec k sh e q) s -> evaluate(Dec k sh e q,s)=(Some(panSem.Return ret),t) ->
exists v last,eval s e=Some v /\ shape_of v=sh /\ reached root start q (set_var k v s) /\
evaluate(q,set_var k v s)=(Some(panSem.Return ret),last) /\ t=leave_local s last k.
Proof.
intros R E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E.
destruct (eval s e) as [v|] eqn:V;[|discriminate];destruct (bool_decide _) eqn:Sh;[apply bool_decide_spec in Sh|discriminate].
destruct (evaluate(q,_)) as [r last] eqn:Body;injection E as -> <-.
exists v,last;split;[reflexivity|];split;[symmetry;exact Sh|];split;[eapply reached_child;[exact R|apply dec_run;assumption]|split;[exact Body|reflexivity]].
Qed.
End Qz754.

Module Qz755.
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
Open Scope N_scope.
Local Opaque guest_table evaluate.
Import Qz192 Qz1f Qz12c Qz9c Qz171.
Import asm.
Import Qz193 Qz754 Qz1d0 Qz1d1.
Section Trace.
Context {F:Type} (root:prog 64)(start:state 64 F).
Definition reaches_count_site (p:prog 64):=forall (s t:state 64 F) tab,reached root start p s ->code s=guest_table ->
has_word s (strlit "t") tab -> evaluate(p,s)=(Some(panSem.Return(ValWord(n2w 1))),t) ->
exists u z,reached root start count_stage u /\has_word u (strlit "t") tab /\ state_frame u=state_frame s /\
evaluate(count_stage,u)=(Some(panSem.Return(ValWord(n2w 1))),z) /\ state_frame z=state_frame t.
Lemma count_site_dec k sh e q:k<>strlit "t" -> reaches_count_site q -> reaches_count_site (Dec k sh e q).
Proof.
intros Diff P s t tab Site C T E;destruct (declaration_return_frame _ _ _ _ _ _ _ _ _ Site E) as (v & last & _ & _ & R & Run & ->).
apply (P (set_var k v s) last tab R C);[unfold has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct (decide _);congruence || exact T|exact Run].
Qed.
Lemma count_site_bind k sh f es q args pc rt:k<>strlit "t" -> FLOOKUP guest_table f=Some(args,(pc,rt)) ->
@preserves_frame F pc -> reaches_count_site q -> reaches_count_site (DecCall k sh f es q).
Proof.
intros Diff D Pure P s t tab Site C T E;destruct (binding_return_frame _ _ _ _ _ _ _ _ _ _ Site E) as (vs & b & ls & shape & v & u & z & _ & L & _ & B & R & Run & ->).
unfold lookup_code in L;rewrite C,D in L;destruct (_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Run with evaluate(_,?st)=_=>set (entry:=st) in Run end.
assert (Te:has_word entry (strlit "t") tab) by (unfold entry,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct (decide _);congruence || exact T).
destruct (P entry z tab R (eq_trans (evaluate_code_invariant _ _ _ _ B) C) Te Run) as (v0 & z0 & Next & T0 & Fr & R0 & End).
exists v0,z0;split;[exact Next|];split;[exact T0|split;[lazymatch type of B with evaluate(_,?st)=_=>exact (eq_trans Fr (Pure st u _ C B)) end|auto]].
Qed.
Lemma count_site_guard g q:reaches_count_site q -> reaches_count_site
(Seq (If g (panLang.Return (panLang.Const(n2w 0))) panLang.Skip) q).
Proof.
intros P s t tab Site C T E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite fix_clock_evaluate,(evaluate_eqn (If _ _ _)) in E;cbn [evaluate_body] in E.
destruct (eval s g) as [[[w]|xs|nm xs]|] eqn:G;try discriminate E;destruct (negb _) eqn:Take in E.
- rewrite (evaluate_eqn (panLang.Return _)) in E;cbn [evaluate_body eval] in E;destruct (_<=?_) in E;discriminate E.
- rewrite (evaluate_eqn panLang.Skip) in E;refine(P _ _ _ _ C T E);eapply reached_child;[exact Site|apply seq_right_run];rewrite evaluate_eqn;cbn [evaluate_body];rewrite G,Take;rewrite evaluate_eqn;reflexivity.
Qed.
Lemma deletion_reaches_count_site :reaches_count_site (function_body guestFn_htab_del).
Proof.
apply count_site_dec;[discriminate|apply count_site_dec;[discriminate|]].
eapply count_site_bind;[discriminate| |exact leaf_preserves_frame|];[vm_compute;reflexivity|].
apply count_site_guard,count_site_dec;[discriminate|].
eapply count_site_bind;[discriminate| |exact comparison_preserves_frame|];[vm_compute;reflexivity|].
apply count_site_guard,count_site_dec;[discriminate|apply count_site_dec;[discriminate|]].
intros s t tab Site C T E;exists s,t;auto.
Qed.
End Trace.
End Qz755.

Module Qz756.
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
Open Scope N_scope.
Local Opaque guest_table evaluate.
Import Qz192 Qz1f Qz12c Qz9c Qz171.
Import asm.
Import Qz193 Qz755 Qz754 Qz1d0.
Theorem reached_deletion_count_write {F} root (initial s t:state 64 F) tab current:
reached root initial (function_body guestFn_htab_del) s ->code s=guest_table -> has_word s (strlit "t") tab -> memaddrs s (tab+n2w 24)%w ->
gas_cell s tab 24=panSem.Word current -> 0<w2n current ->
evaluate(function_body guestFn_htab_del,s)=(Some(panSem.Return(ValWord(n2w 1))),t) ->
exists (after last:state 64 F) next,reached root initial delete_links after /\gas_cell after tab 24=panSem.Word next /\ w2n next+1=w2n current /\
has_word after (strlit "t") tab /\ evaluate(delete_links,after)=(Some(panSem.Return(ValWord(n2w 1))),last) /\ memory last=memory t.
Proof.
intros Site C T Dom Old Pos E;destruct (deletion_reaches_count_site root initial _ _ _ Site C T E) as (u & z & Cu & Tu & Fu & Hit & Fz).
assert (Mu:memory u=memory s) by exact (frame_memory_eq _ _ Fu).
assert (Du:memaddrs u=memaddrs s) by exact (f_equal (@memaddrs 64 F) Fu).
assert (Read:eval u (table_arg 24)=Some(ValWord current)).
{ apply (table_count_read u tab current Tu);[rewrite Du;exact Dom|unfold gas_cell;rewrite Mu;exact Old]. }
rewrite count_site_shape in Hit,Cu;destruct(declaration_return_frame _ _ _ _ _ _ _ _ _ Cu Hit) as (next & z' & V & _ & Stage & Rest & ->).
cbn [count_rhs eval extra.OPT_MMAP] in V;rewrite Read in V;injection V as <-.
lazymatch type of Rest with evaluate(_,?st)=_=>set (start:=st) in Rest end.
assert (Keys:has_word start (strlit "count") (current-n2w 1)%w /\ has_word start (strlit "t") tab).
{ unfold start,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto. }
rewrite evaluate_eqn in Rest;cbn [evaluate_body] in Rest;rewrite fix_clock_evaluate in Rest.
destruct (evaluate(count_shuffle,start)) as [[r|] x] eqn:Sh in Rest.
{ injection Rest as -> ->;exact (False_ind _ (falls_through_sound count_shuffle eq_refl _ _ _ Sh)). }
assert (Kx:has_word x (strlit "count") (current-n2w 1)%w /\ has_word x (strlit "t") tab).
{ split;unfold has_word;[rewrite (framed_sound (strlit "count") count_shuffle eq_refl _ _ _ Sh Logic.I);exact (proj1 Keys)|
rewrite (framed_sound (strlit "t") count_shuffle eq_refl _ _ _ Sh Logic.I);exact (proj2 Keys)]. }
destruct (return_after_store _ _ _ _ _ _ Rest) as (y & Put & Run).
destruct (stored_word x y _ (Var Local (strlit "count")) _ _ (increment_eval x _ _ (n2w 24) (proj2 Kx)) (proj1 Kx) Put) as (_ & Stored & _).
exists y,z',(current-n2w 1)%w;split.
{ eapply reached_child;[eapply reached_child;[exact Stage|apply seq_right_run;exact Sh]|apply seq_right_run;exact Put]. }
split;[exact Stored|split].
- rewrite word_sub_w2n by (apply WORD_LS;change (1<=w2n current);lia);change (w2n current-1+1=w2n current);lia.
- split;[unfold has_word;rewrite (proj1 (Qz9d.store_keeps_bindings _ _ _ _ Put));exact (proj2 Kx)|split;[exact Run|exact (frame_memory_eq _ _ Fz)]].
Qed.
End Qz756.

Module Qz757.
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
Open Scope N_scope.
Local Opaque guest_table evaluate.
Import Qz192 Qz1f Qz12c Qz9c Qz171.
Import asm.
Import Qz193 Qz13a Qz9d Qz129.
Import Qz194 Qz8b.
Import Qz195.
Import Qz197.
Import Qz1a7.
Import Qz196 Qz1e Qzf6 Qz70 Qz6f Qzeb Qzbf.
Import Qz1a8 Qz1d0 Qz1a9.
Import Qz752.
Import Qz753 Qz385 Qz756 Qz711.


Definition count_at {F}(s:state 64 F) tab:=w2n(theWord(gas_cell s tab 24)).
End Qz757.

Module Qz758.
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
Open Scope N_scope.
Local Opaque guest_table evaluate.
Import Qz192 Qz1f Qz12c Qz9c Qz171.
Import asm.
Import Qz193 Qz13a Qz9d Qz129.
Import Qz194 Qz8b.
Import Qz195.
Import Qz197.
Import Qz1a7.
Import Qz196 Qz1e Qzf6 Qz70 Qz6f Qzeb Qzbf.
Import Qz1a8 Qz1d0 Qz1a9.
Import Qz752.
Import Qz753 Qz385 Qz756 Qz711.


Import Qz2c0 Qz3e5 Qz3d4 Qz3ab Qz530 Qz423 Qzb1 Qz8e Qz71e Qz348 Qz439 Qz40a Qz343.
Lemma empty_leaf_search {F}(s t:state 64 F) tab rv:has_word s(strlit "t")tab ->
memory s(tab+n2w 56)%w=Word(n2w 0) ->
evaluate(function_body guestFn_htab_find_leaf,s)=(Some(panSem.Return rv),t) ->rv=ValWord(n2w 0).
Proof.
intros Table Empty Run.
destruct(returned_decl _ _ _ _ _ _ _ Run) as(kb & z1 & _ & R1 & ->).
destruct(returned_decl _ _ _ _ _ _ _ R1) as(nodes & z2 & _ & R2 & ->).
destruct(returned_decl _ _ _ _ _ _ _ R2) as(n & last & Read & Body & ->).
lazymatch type of Read with eval ?st _=_=>set(entry:=st) in * end.
assert(T:has_word entry(strlit "t")tab) by(unfold entry,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Table).
destruct(scalar_load_word _ _ _ Read) as(w & ->).
pose proof(finish_field_word entry(strlit "t")tab 56(n2w 0) w T Empty Read) as ->.
lazymatch type of Body with evaluate(Seq (While ?g ?p) ?ret,?st)=_=>set(cur:=st) in *;
assert(Guard:eval cur g=Some(ValWord(n2w 0))) by reflexivity;
assert(Loop:evaluate(While g p,cur)=(None,cur)) by(rewrite evaluate_eqn;cbn [evaluate_body];rewrite Guard;reflexivity);
rewrite(evaluate_eqn(Seq _ _)) in Body;cbn [evaluate_body] in Body;rewrite fix_clock_evaluate,Loop in Body;
assert(Nn:has_word cur(strlit "n")(n2w 0)) by reflexivity end.
destruct(encoding_return cur last (Var Local(strlit "n")) (n2w 0) rv Nn Body) as [-> _];reflexivity.
Qed.

Import alist.
Lemma empty_delete_returns_zero {F}(s t:state 64 F) tab rv:code s=guest_table ->has_word s(strlit "t")tab ->
memory s(tab+n2w 56)%w=Word(n2w 0) ->
evaluate(function_body guestFn_htab_del,s)=(Some(panSem.Return rv),t) ->rv=ValWord(n2w 0).
Proof.
intros C Table Empty Run.
destruct(returned_decl _ _ _ _ _ _ _ Run) as(klen & z1 & _ & R1 & ->).
destruct(returned_decl _ _ _ _ _ _ _ R1) as(stride & z2 & _ & R2 & ->).
destruct(returned_bind_state _ _ _ _ _ _ _ _ R2) as(vs & pc & ls & rt & val & z & last & Args & L & Search & Tail & ->).
lazymatch type of Args with extra.OPT_MMAP(eval ?st)_=_=>set(entry:=st) in * end.
assert(T:has_word entry(strlit "t")tab) by(unfold entry,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Table).
cbn [extra.OPT_MMAP eval] in Args;rewrite T in Args;destruct(FLOOKUP(locals entry)(strlit "key")) as[key|];[|discriminate Args];injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "htab_find_leaf")=Some([(strlit "t",One);(strlit "key",One)],(function_body guestFn_htab_find_leaf,One))) by(vm_compute;reflexivity).
unfold lookup_code in L;change(code entry) with(code s) in L;rewrite C,Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Search with evaluate(_,?st)=_=>set(callee:=st) in Search end.
assert(Tc:has_word callee(strlit "t")tab) by(unfold callee,has_word;cbn [set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
pose proof(empty_leaf_search _ _ _ _ Tc Empty Search) as ->.
lazymatch type of Tail with evaluate(Seq(If ?g ?p _) ?q,?st)=_=>set(mid:=st) in *;
destruct(guarded_returns mid last g p q rv eq_refl Tail) as (w & G & End);
assert(One:eval mid g=Some(ValWord(n2w 1))) by reflexivity;rewrite One in G;injection G as <- end.
change(evaluate(panLang.Return(panLang.Const(n2w 0)),mid)=(Some(panSem.Return rv),last)) in End.
exact(proj1(encoding_return mid last (panLang.Const(n2w 0)) (n2w 0) rv eq_refl End)).
Qed.
End Qz758.

Module Qz759.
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
Open Scope N_scope.
Local Opaque guest_table evaluate.
Import Qz192 Qz1f Qz12c Qz9c Qz171.
Import asm.
Import Qz193 Qz13a Qz9d Qz129.
Import Qz194 Qz8b.
Import Qz195.
Import Qz197.
Import Qz1a7.
Import Qz196 Qz1e Qzf6 Qz70 Qz6f Qzeb Qzbf.
Import Qz1a8 Qz1d0 Qz1a9.
Import byte.
Fixpoint misses_store_words (slot addr:word 64)(xs:list(word_lab 64)):bool:=
match xs with []=>true|_::tl=>bool_decide(slot<>addr) && misses_store_words slot (addr+bytes_in_word)%w tl end.


Definition store_misses {F} (s:state 64 F) slot a e:=forall addr v,
eval s a=Some(ValWord addr) ->eval s e=Some v ->misses_store_words slot addr (flatten v)=true.
End Qz759.

Module Qz75a.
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
Open Scope N_scope.
Local Opaque guest_table evaluate.
Import Qz192 Qz1f Qz12c Qz9c Qz171.
Import asm.
Import Qz193 Qz13a Qz9d Qz129.
Import Qz194 Qz8b.
Import Qz195.
Import Qz197.
Import Qz1a7.
Import Qz196 Qz1e Qzf6 Qz70 Qz6f Qzeb Qzbf.
Import Qz1a8 Qz1d0 Qz1a9.
Import Qz759.
Fixpoint store_block (p:prog 64):bool:=
match p with
|Seq a b|If _ a b=>store_block a && store_block b
|Dec _ _ _ b=>store_block b
|panLang.Store _ _|panLang.Skip|Assign Local _ _|panLang.Return _=>true
|_=>false end.
End Qz75a.

Module Qz75b.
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
Open Scope N_scope.
Local Opaque guest_table evaluate.
Import Qz192 Qz1f Qz12c Qz9c Qz171.
Import asm.
Import Qz193 Qz13a Qz9d Qz129.
Import Qz194 Qz8b.
Import Qz195.
Import Qz197.
Import Qz1a7.
Import Qz196 Qz1e Qzf6 Qz70 Qz6f Qzeb Qzbf.
Import Qz1a8 Qz1d0 Qz1a9.
Import Qz759.
Import Qz75a Qz757.
Import byte.
Fixpoint bounded_store_words (slot addr:word 64)(limit:N)(xs:list(word_lab 64)):bool:=
match xs with []=>true|v::tl=>(negb(bool_decide(slot=addr)) || (w2n(theWord v)<=?limit)) &&
bounded_store_words slot(addr+bytes_in_word)%w limit tl end.
End Qz75b.

Module Qz75c.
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
Open Scope N_scope.
Local Opaque guest_table evaluate.
Import Qz192 Qz1f Qz12c Qz9c Qz171.
Import asm.
Import Qz193 Qz13a Qz9d Qz129.
Import Qz194 Qz8b.
Import Qz195.
Import Qz197.
Import Qz1a7.
Import Qz196 Qz1e Qzf6 Qz70 Qz6f Qzeb Qzbf.
Import Qz1a8 Qz1d0 Qz1a9.
Import Qz752.
Import Qz753 Qz385 Qz756 Qz711.


Import Qz757 Qz530 Qz75b Qz759.
Theorem root_repair_empty {F} (s t:state 64 F) tab leaf slot test value :
has_word s (strlit "t") tab -> has_word s (strlit "leaf") leaf ->
eval s freed_leaf=Some(ValWord slot) -> slot=(tab+n2w 24)%w ->
eval s root_test=Some(ValWord test) -> negb (bool_decide(test=n2w 0))=true ->
evaluate(delete_links,s)=(Some(panSem.Return value),t) ->
gas_cell t tab 56=Word(n2w 0).
Proof.
intros T L A D G Yes E.
change (evaluate(Seq (If root_test (panLang.Store (increment (strlit "t") (n2w 56)) (panLang.Const(n2w 0))) nonroot_repair) release_leaf,s)=(Some(panSem.Return value),t)) in E.
rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite fix_clock_evaluate,(evaluate_eqn (If _ _ _)) in E;cbn [evaluate_body] in E;rewrite G in E.
cbn [ValWord] in E;rewrite Yes in E.
destruct (evaluate(panLang.Store (increment (strlit "t") (n2w 56)) (panLang.Const(n2w 0)),s)) as [[r|] u] eqn:Put in E.
{ injection E as -> ->;exact (False_ind _ (falls_through_sound (panLang.Store (increment (strlit "t") (n2w 56)) (panLang.Const(n2w 0))) eq_refl _ _ _ Put)). }
destruct (store_keeps_bindings _ _ _ _ Put) as [Lu Gu].
assert (Tu:has_word u (strlit "t") tab) by (unfold has_word;rewrite Lu;exact T).
assert (Le:has_word u (strlit "leaf") leaf) by (unfold has_word;rewrite Lu;exact L).
assert (Au:eval u freed_leaf=Some(ValWord slot)) by (unfold freed_leaf in *;change (eval u (Op Add [Var Local (strlit "nodes");Panop Mul [Var Local (strlit "leaf");panLang.Const(n2w 32)];panLang.Const(n2w 0)])=Some(ValWord slot)) ;cbn [eval extra.OPT_MMAP] in *;rewrite Lu;exact A).
unfold gas_cell;rewrite (release_leaf_memory _ _ _ _ _ _ Tu Le Au E) by(subst slot;frame_offsets).
destruct (stored_word _ _ _ _ _ _ (increment_eval s _ _ (n2w 56) T) (eq_refl:eval s (panLang.Const(n2w 0))=_) Put) as (_ & Cell & _);exact Cell.
Qed.

Theorem root_repair_exit {F}(s t:state 64 F) tab test ret:has_word s(strlit "t")tab ->eval s root_test=Some(ValWord test) ->
test<>n2w 0 ->evaluate(delete_links,s)=(Some(panSem.Return ret),t) ->
gas_cell t tab 24=gas_cell s tab 24 \/gas_cell t tab 56=Word(n2w 0).
Proof.
intros T G Nz Run;destruct(successful_repair_inputs s t ret Run) as(nodes & leaf & _ & Nodes & Leaf & _).
assert(D:negb(bool_decide(test=n2w 0))=true) by(destruct(bool_decide(test=n2w 0)) eqn:B;[apply bool_decide_spec in B;contradiction|reflexivity]).
pose proof(node_field_eval s _ nodes leaf (n2w 0) Nodes Leaf) as Slot.
change(eval s freed_leaf=Some(ValWord(node_field_word nodes leaf(n2w 0)))) in Slot.
destruct(classical_dec((tab+n2w 24)%w=node_field_word nodes leaf(n2w 0))) as[Hit|Miss].
- right;eapply root_repair_empty;[exact T|exact Leaf|exact Slot|symmetry;exact Hit|exact G|exact D|exact Run].
- left;eapply root_repair_count;eassumption.
Qed.
End Qz75c.

Module Qz75d.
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
Open Scope N_scope.
Local Opaque guest_table evaluate.
Import Qz192 Qz1f Qz12c Qz9c Qz171.
Import asm.
Import Qz193 Qz13a Qz9d Qz129.
Import Qz194 Qz8b.
Import Qz195.
Import Qz197.
Import Qz1a7.
Import Qz196 Qz1e Qzf6 Qz70 Qz6f Qzeb Qzbf.
Import Qz1a8 Qz1d0 Qz1a9.
Import Qz752.
Import Qz753 Qz385 Qz756 Qz711.


Import Qz757 Qz758 Qz75b Qz75c Qz530.
Definition empty_table {F}(s:state 64 F):=exists tab,has_word s(strlit "t")tab /\gas_cell s tab 56=Word(n2w 0).
Definition rooted_rank {F}(s:state 64 F):N:=if classical_dec(empty_table s) then 1 else truncate_rank s.
Definition nonroot_repairs {F} root(start:state 64 F):=forall s after z tab next,
reached root start truncate_loop s ->mapped s ->enters_loop truncate_guard s=true ->
reached truncate_body(dec_clock s)delete_links after ->has_word after(strlit "t")tab ->
gas_cell after tab 24=Word next ->eval after root_test=Some(ValWord(n2w 0)) ->
evaluate(delete_links,after)=(Some(panSem.Return(ValWord(n2w 1))),z) ->
count_at z tab<=w2n next \/ gas_cell z tab 56=Word(n2w 0).
Theorem nonroot_decrease {F} root (start:state 64 F):nonroot_repairs root start ->forall s u r finish,
reached root start truncate_loop s ->mapped s ->enters_loop truncate_guard s=true ->evaluate(truncate_body,dec_clock s)=(None,u) ->evaluate(truncate_loop,s)=(r,finish) ->r<>Some TimeOut ->rooted_rank u<rooted_rank s.
Proof.
intros Protect s u r finish Site M On Body Loop Done.
pose proof On as Cond;unfold enters_loop in Cond;destruct(eval s truncate_guard) as [[[v]| | ]|] eqn:G;try discriminate Cond.
apply Bool.andb_true_iff in Cond as [NZ Tick];apply Bool.negb_true_iff in Tick;apply N.eqb_neq in Tick.
assert(Pos:v<>n2w 0) by(intro E;subst;discriminate NZ).
destruct(truncate_guard_fields s v G Pos) as (tab & saved & current & T & N & Dom & Cell & Above).

destruct(actual_reached_deletion truncate_body (dec_clock s) (dec_clock s) u (reached_root _ _) (proj1 M) Body) as (Loc & rv & Call & Fail).
assert(One:rv=ValWord(n2w 1)).
{ destruct(decide(rv=ValWord(n2w 1))) as [E|E];[exact E|exfalso];specialize(Fail E).
apply(terminating_while_changes_state truncate_guard truncate_body s u finish None r On Body eq_refl Loop Done).
rewrite Fail;destruct s;reflexivity. }
subst rv;destruct Call as (args & ls & sh & entry & last & RS & L & Fr & _ & Del & End & Arg).
pose proof(f_equal (@memory 64 F) Fr) as Me;change(memory entry=memory s) in Me.
pose proof(f_equal (@memaddrs 64 F) Fr) as De;change(memaddrs entry=memaddrs s) in De.
pose proof(f_equal (@code 64 F) Fr) as Ce;change(code entry=code s) in Ce.
assert(Nonempty:~empty_table s).
{ intros(tab' & T' & Zero);unfold has_word in T';rewrite T in T';injection T' as <-.
pose proof(empty_delete_returns_zero entry last tab _ (eq_trans Ce(proj1 M)) (Arg tab T)
ltac:(rewrite Me;exact Zero) Del) as Bad;discriminate Bad. }
unfold rooted_rank;destruct(classical_dec(empty_table s));[contradiction|].
destruct(classical_dec(empty_table u)) as[Empty|Live].
{ unfold truncate_rank;rewrite(table_count_read s tab current T Dom Cell);cbn [ValWord];lia. }
destruct(reached_deletion_count_write truncate_body (dec_clock s) entry last tab current RS (eq_trans Ce(proj1 M)) (Arg tab T)
ltac:(rewrite De;exact Dom) ltac:(unfold gas_cell;rewrite Me;exact Cell) ltac:(lia) Del)
as (after & z & next & Reach & Stored & Paid & Ta & Tail & Mem).
pose proof(f_equal (@memory 64 F) End) as EndMem;change(memory u=memory last) in EndMem.
assert(Tu:has_word u(strlit "t")tab) by(unfold has_word;rewrite Loc;exact T).
assert(NotZero:gas_cell z tab 56<>Word(n2w 0)).
{ intro H;apply Live;exists tab;split;[exact Tu|unfold gas_cell in *;rewrite EndMem,<-Mem;exact H]. }
destruct(successful_repair_inputs after z _ Tail) as(nodes & leaf & test & _ & _ & RootTest).
assert(Bound:count_at z tab<=w2n next).
{ destruct(classical_dec(test=n2w 0)) as[->|Different].
- destruct(Protect s after z tab next Site M On Reach Ta Stored RootTest Tail);tauto.
- destruct(root_repair_exit after z tab test _ Ta RootTest Different Tail) as[Same|Zero];[unfold count_at;rewrite Same,Stored;reflexivity|contradiction]. }
destruct(gas_cell z tab 24) as[actual] eqn:Final;unfold count_at in Bound;rewrite Final in Bound;cbn [theWord] in Bound.
assert(U:gas_cell u tab 24=Word actual) by(unfold gas_cell in *;rewrite EndMem,<-Mem;exact Final).
assert(Du:memaddrs u(tab+n2w 24)%w) by(rewrite(proj1(evaluate_invariants _ _ _ _ Body));exact Dom).
unfold truncate_rank;rewrite(table_count_read u tab actual Tu Du U),(table_count_read s tab current T Dom Cell);cbn [ValWord];lia.
Qed.
Theorem rooted_loop_budget {F} root (start:state 64 F):nonroot_repairs root start ->
reached_budget root start truncate_loop (truncate_cost (2^64)).
Proof.
intros Repairs s r t k Site M Run Done Work.
assert(B:k<=7+(7+5268402250320)*rooted_rank s).
{ eapply(ranked_fine_work statement_steps truncate_guard truncate_body
(fun st j=>reached root start truncate_loop st /\mapped st /\evaluate(truncate_loop,st)=(r,t) /\j=rooted_rank st) 5268402250320);
[|exact(conj Site(conj M(conj Run eq_refl)))|exact Run|exact Done|exact Work].
intros st j w res u (Reached & Map & Loop & ->) G NZ Tick Body OK;split.
- intros h H;exact(deletion_pass_bound (dec_clock st) res u h Map Body OK H).
- destruct res as [exit|];[destruct exit;try (unfold rooted_rank;destruct(classical_dec _);unfold truncate_rank;lia);exfalso;eapply truncate_never_continues;exact Body|].
assert(Zero:(clock st=?0)=false) by(apply N.eqb_neq;lia).
assert(Take:negb(bool_decide(w=n2w 0))=true) by(destruct(bool_decide(w=n2w 0)) eqn:X;[apply bool_decide_spec in X;contradiction|reflexivity]).
assert(On:enters_loop truncate_guard st=true) by(unfold enters_loop;rewrite G;cbn [ValWord];rewrite Take,Zero;reflexivity).
exists(rooted_rank u);split;[exact(nonroot_decrease root start Repairs st u r t Reached Map On Body Loop Done)|].
split;[eapply reached_child;[exact Reached|eapply while_next_run;[exact G|exact NZ|lia|exact Body|auto]]|].
split;[exact(mapped_preserved _ _ _ _ Body Map)|split;[|reflexivity]].
change(evaluate(While truncate_guard truncate_body,st)=(r,t)) in Loop;rewrite evaluate_eqn in Loop;cbn [evaluate_body] in Loop;rewrite G in Loop;cbn [ValWord] in Loop;rewrite Take,Zero,fix_clock_evaluate,Body in Loop;exact Loop. }
unfold truncate_cost;pose proof(truncate_rank_bound s);unfold rooted_rank in B;destruct(classical_dec _);lia.
Qed.
Theorem rooted_function_budget {F} root (start:state 64 F):
nonroot_repairs root start ->
reached_budget root start (function_body guestFn_htab_truncate)(8+truncate_cost(2^64)).
Proof.
intro D;apply(reached_quote_with_loops root start rollback_loop_extra (fun _=>None)).
- intros f ps p sh n L Q;discriminate Q.
- change ((forall extra,rollback_loop_extra truncate_guard truncate_body=Some extra ->reached_budget root start truncate_loop (7+extra)) /\True).
split;[intros extra [= <-];exact(rooted_loop_budget root start D)|exact I].
- vm_compute;reflexivity.
Qed.
End Qz75d.

Module Qz75e.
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
Open Scope N_scope.
Local Opaque guest_table evaluate.
Import Qz192 Qz1f Qz12c Qz9c Qz171.
Import asm.
Import Qz193 Qz13a Qz9d Qz129.
Import Qz194 Qz8b.
Import Qz195.
Import Qz197.
Import Qz1a7.
Import Qz196 Qz1e Qzf6 Qz70 Qz6f Qzeb Qzbf.
Import Qz1a8 Qz1d0 Qz1a9.
Import Qz526.
Import Qz159 Qz530 Qz52e Qz757 Qz2c0 Qz3e5.
Lemma return_scalar_rhs {F}(s t:state 64 F) a e r:evaluate(panLang.Store a e,s)=(None,t) ->
eval s a=Some(ValWord r) ->exists v,eval s e=Some v.
Proof.
intros E A;rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite A in E;
destruct(eval s e) as[v|];[exists v;reflexivity|discriminate E].
Qed.
End Qz75e.

Module Qz75f.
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
Open Scope N_scope.
Local Opaque guest_table evaluate.
Import Qz192 Qz1f Qz12c Qz9c Qz171.
Import asm.
Import Qz193 Qz13a Qz9d Qz129.
Import Qz194 Qz8b.
Import Qz195.
Import Qz197.
Import Qz1a7.
Import Qz196 Qz1e Qzf6 Qz70 Qz6f Qzeb Qzbf.
Import Qz1a8 Qz1d0 Qz1a9.
Import Qz757 Qz526 Qz75b Qz159.










Definition grandparent_choice:=match repair_writes with Seq _ (Seq p _)=>p|_=>panLang.Skip end.
End Qz75f.

Module Qz760.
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
Open Scope N_scope.
Local Opaque guest_table evaluate.
Import Qz192 Qz1f Qz12c Qz9c Qz171.
Import asm.
Import Qz193 Qz13a Qz9d Qz129.
Import Qz194 Qz8b.
Import Qz195.
Import Qz197.
Import Qz1a7.
Import Qz196 Qz1e Qzf6 Qz70 Qz6f Qzeb Qzbf.
Import Qz1a8 Qz1d0 Qz1a9.
Import Qz526.
Import Qz159 Qz530 Qz52e Qz757 Qz2c0 Qz3e5.
Import Qz75e Qz75f Qz423 Qz3d4.
Definition repair_memory:=word 64 ->word_lab 64.
Definition put_link (mem:repair_memory) addr (val:word 64):repair_memory:=combin.UPDATE addr (Word val) mem.
Lemma put_link_effect {F}(s t:state 64 F) a e addr val:
eval s a=Some(ValWord addr) ->eval s e=Some(ValWord val) ->evaluate(panLang.Store a e,s)=(None,t) ->
memory t=put_link(memory s)addr val.
Proof.
intros A V E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite A,V in E;
cbn [ValWord flatten mem_stores] in E;unfold mem_store in E;destruct(classical_dec _) in E;[injection E as <-;reflexivity|discriminate E].
Qed.
Definition relink_address (m:repair_memory)(tab nodes parent grand:word 64):=
if bool_decide(grand=n2w 0) then (tab+n2w 56)%w else
let left:=node_field_word nodes grand(n2w 8) in
if bool_decide(theWord(m left)=parent) then left else node_field_word nodes grand(n2w 16).
Lemma relink_effect {F}(s t:state 64 F) tab nodes parent grand sib:
has_word s(strlit "t")tab ->has_word s(strlit "nodes")nodes ->has_word s(strlit "p")parent ->
has_word s(strlit "g")grand ->has_word s(strlit "s")sib ->
evaluate(grandparent_choice,s)=(None,t) ->memory t=put_link(memory s)(relink_address(memory s)tab nodes parent grand)sib.
Proof.
intros T N P G S Run;let c:=eval hnf in grandparent_choice in change(evaluate(c,s)=(None,t)) in Run.
rewrite evaluate_eqn in Run;cbn [evaluate_body eval] in Run;rewrite G in Run;cbn [ValWord asm.word_cmp] in Run.
unfold relink_address;destruct(bool_decide(grand=n2w 0)) eqn:E.
- exact(put_link_effect s t _ _ _ _ (increment_eval _ _ _ (n2w 56) T) (S:eval s(Var Local(strlit "s"))=_) Run).
- lazymatch type of Run with context[If ?guard ?yes ?no]=>change(evaluate(If guard yes no,s)=(None,t)) in Run;
rewrite evaluate_eqn in Run;cbn [evaluate_body] in Run;destruct(eval s guard) as[[[w]| |]|] eqn:Read;try discriminate Run end.
lazymatch type of Read with eval _ (Cmp _ ?lhs _)=_=>change((match eval s lhs,FLOOKUP(locals s)(strlit "p") with Some(Val(Word x)),Some(Val(Word y))=>Some(ValWord(if bool_decide(x=y) then n2w 1 else n2w 0))|_,_=>None end)=Some(ValWord w)) in Read;destruct(eval s lhs) as[[[v]| |]|] eqn:Left;try discriminate Read end.
rewrite P in Read;cbn [ValWord asm.word_cmp] in Read.
pose proof(loaded_link s (strlit "g") nodes grand 8 (theWord(memory s(node_field_word nodes grand(n2w 8)))) _ N G
ltac:(unfold node_link;destruct(memory s _);reflexivity) Left) as Eq;injection Eq as ->.
destruct(bool_decide(theWord(memory s(node_field_word nodes grand(n2w 8)))=parent));injection Read as <-;
[exact(put_link_effect s t _ _ _ _ (node_field_eval s _ nodes grand (n2w 8) N G) (S:eval s(Var Local(strlit "s"))=_) Run)|
exact(put_link_effect s t _ _ _ _ (node_field_eval s _ nodes grand (n2w 16) N G) (S:eval s(Var Local(strlit "s"))=_) Run)].
Qed.
End Qz760.

Module Qz761.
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
Open Scope N_scope.
Local Opaque guest_table evaluate.
Import Qz192 Qz1f Qz12c Qz9c Qz171.
Import asm.
Import Qz193 Qz13a Qz9d Qz129.
Import Qz194 Qz8b.
Import Qz195.
Import Qz197.
Import Qz1a7.
Import Qz196 Qz1e Qzf6 Qz70 Qz6f Qzeb Qzbf.
Import Qz1a8 Qz1d0 Qz1a9.
Import Qz526.
Import Qz159 Qz530 Qz52e Qz757 Qz2c0 Qz3e5.
Import Qz760 Qz75e Qz75f.
Lemma copied_table_word {F}(s t:state 64 F) a addr tab off:
has_word s(strlit "t")tab ->eval s a=Some(ValWord addr) ->
evaluate(panLang.Store a(table_arg off),s)=(None,t) ->
memory t=put_link(memory s) addr(theWord(memory s(tab+n2w off)%w)).
Proof.
intros T A E;destruct(return_scalar_rhs _ _ _ _ _ E A) as(v & Read);destruct(scalar_load_word _ _ _ Read) as(w & ->).
assert(C:memory s(tab+n2w off)%w=Word(theWord(memory s(tab+n2w off)%w))) by(destruct(memory s _);reflexivity).
pose proof(finish_field_word s _ tab off _ w T C Read) as ->.
exact(put_link_effect s t _ _ _ _ A Read E).
Qed.
Definition relink_memory (m:repair_memory) tab nodes parent grand sibling:=
let m1:=put_link m(node_field_word nodes sibling(n2w 0))grand in
let m2:=put_link m1(relink_address m1 tab nodes parent grand)sibling in
let head:=(tab+n2w 72)%w in let m3:=put_link m2(node_field_word nodes parent(n2w 0))(theWord(m2 head)) in
put_link m3 head parent.
Theorem repair_writes_exact {F}(s t:state 64 F) tab nodes parent grand sibling:
has_word s(strlit "t")tab ->has_word s(strlit "nodes")nodes ->has_word s(strlit "p")parent ->has_word s(strlit "g")grand ->
has_word s(strlit "s")sibling ->evaluate(repair_writes,s)=(None,t) ->memory t=relink_memory(memory s)tab nodes parent grand sibling.
Proof.
intros T N P G S Run;destruct(sequence_normal _ _ _ _ Run) as(u & First & Body).
destruct(sequence_normal _ _ _ _ Body) as(v & Second & Next).
destruct(sequence_normal _ _ _ _ Next) as(z & Third & Last).
pose proof(put_link_effect _ _ _ _ _ _ (node_field_eval s _ nodes sibling(n2w 0) N S)(G:eval s(Var Local(strlit "g"))=_)First) as M1.
pose proof(proj1(store_keeps_bindings _ _ _ _ First)) as Lu.
assert(Lv:forall key,FLOOKUP(locals v)key=FLOOKUP(locals s)key).
{ intros key;lazymatch type of Second with evaluate(?cmd,_)=_=>rewrite(framed_sound key cmd eq_refl _ _ _ Second I),Lu;reflexivity end. }
assert(U:forall key w,has_word s key w ->has_word u key w) by(unfold has_word;intros;rewrite Lu;assumption).
pose proof(relink_effect u v tab nodes parent grand sibling (U _ _ T)(U _ _ N)(U _ _ P)(U _ _ G)(U _ _ S) Second) as M2.
assert(V:forall key w,has_word s key w ->has_word v key w) by(unfold has_word;intros;rewrite Lv;assumption).
pose proof(copied_table_word _ _ _ _ tab 72 (V _ _ T) (node_field_eval v _ nodes parent(n2w 0)(V _ _ N)(V _ _ P)) Third) as M3.
pose proof(proj1(store_keeps_bindings _ _ _ _ Third)) as Lz.
assert(Z:forall key w,has_word s key w ->has_word z key w) by(unfold has_word;intros;rewrite Lz,Lv;assumption).
pose proof(put_link_effect _ _ _ _ _ _ (increment_eval z _ tab(n2w 72)(Z _ _ T))(Z _ _ P:eval z(Var Local(strlit "p"))=_) Last) as M4.
rewrite M4,M3,M2,M1;reflexivity.
Qed.
End Qz761.

Module Qz762.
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
Open Scope N_scope.
Local Opaque guest_table evaluate.
Import Qz192 Qz1f Qz12c Qz9c Qz171.
Import asm.
Import Qz193 Qz13a Qz9d Qz129.
Import Qz194 Qz8b.
Import Qz195.
Import Qz197.
Import Qz1a7.
Import Qz196 Qz1e Qzf6 Qz70 Qz6f Qzeb Qzbf.
Import Qz1a8 Qz1d0 Qz1a9.
Import Qz526.
Import Qz159 Qz530 Qz757 Qz2c0 Qz3e5.
Import Qz761 Qz760 Qz75e Qz52e.
Definition free_leaf_memory(m:repair_memory)tab nodes leaf:=
let head:=(tab+n2w 72)%w in put_link(put_link m (node_field_word nodes leaf(n2w 0))(theWord(m head)))head leaf.
Lemma free_leaf_exact {F}(s t:state 64 F)tab nodes leaf ret:
has_word s(strlit "t")tab ->has_word s(strlit "nodes")nodes ->has_word s(strlit "leaf")leaf ->
evaluate(release_leaf,s)=(Some(panSem.Return ret),t) ->memory t=free_leaf_memory(memory s)tab nodes leaf.
Proof.
intros T N L Run;destruct(return_after_store _ _ _ _ _ _ Run) as(u & First & Rest).
destruct(return_after_store _ _ _ _ _ _ Rest) as(z & Second & End).
pose proof(copied_table_word s u _ _ tab 72 T (node_field_eval s _ nodes leaf(n2w 0) N L) First) as M1.
pose proof(proj1(store_keeps_bindings _ _ _ _ First)) as Lu.
assert(Tu:has_word u(strlit "t")tab) by(unfold has_word;rewrite Lu;exact T).
assert(Le:eval u(Var Local(strlit "leaf"))=Some(ValWord leaf)) by(cbn [eval];rewrite Lu;exact L).
pose proof(put_link_effect u z _ _ _ _ (increment_eval u _ tab(n2w 72)Tu) Le Second) as M2.
rewrite evaluate_eqn in End;cbn [evaluate_body eval] in End;destruct (_<=?_) in End;[injection End as _ <-|discriminate End].
change(memory z=free_leaf_memory(memory s)tab nodes leaf);rewrite M2,M1;reflexivity.
Qed.
Theorem nonroot_relink_exact {F} (s t:state 64 F) tab nodes leaf p g left right :
has_word s (strlit "t") tab -> has_word s (strlit "nodes") nodes -> has_word s (strlit "leaf") leaf ->
node_link s nodes leaf 0 p -> node_link s nodes p 0 g -> node_link s nodes p 8 left -> node_link s nodes p 16 right ->
evaluate(nonroot_repair,s)=(None,t) -> memory t=relink_memory(memory s)tab nodes p g (if bool_decide(left=leaf) then right else left).
Proof.
intros T B L Mp Mg Ml Mr E.
destruct (repair_reads _ _ _ _ _ _ _ B L Mp Mg Ml E) as (z & R & Mz).
set (pre:=sibling_entry s p g left) in R.
rewrite evaluate_eqn in R;cbn [evaluate_body] in R;rewrite fix_clock_evaluate in R.
destruct (evaluate(choose_sibling,pre)) as [[r|] u] eqn:U in R;[discriminate R|].
assert (B0:has_word pre (strlit "nodes") nodes) by (unfold pre,sibling_entry;repeat (apply bind_other;[discriminate|]);exact B).
assert (T0:has_word pre (strlit "t") tab) by (unfold pre,sibling_entry;repeat (apply bind_other;[discriminate|]);exact T).
assert (L0:has_word pre (strlit "leaf") leaf) by (unfold pre,sibling_entry;repeat (apply bind_other;[discriminate|]);exact L).
assert (P0:has_word pre (strlit "p") p) by (unfold pre,sibling_entry;repeat (apply bind_other;[discriminate|]);apply bind_same).
assert (G0:has_word pre (strlit "g") g) by (unfold pre,sibling_entry;apply bind_other;[discriminate|apply bind_same]).
assert (S0:has_word pre (strlit "s") left) by apply bind_same.
pose proof (sibling_choice _ _ _ _ _ _ _ B0 P0 L0 S0 Mr U) as ->.
destruct (bool_decide(left=leaf)).
- set (new:=set_var (strlit "s") (ValWord right) pre) in R.
rewrite <-Mz;apply(repair_writes_exact new z tab nodes p g right);try (apply bind_other;[discriminate|assumption]);[apply bind_same|exact R].
- rewrite <-Mz;exact(repair_writes_exact pre z tab nodes p g left T0 B0 P0 G0 S0 R).
Qed.

Definition after_nonroot_repair(m:repair_memory)tab nodes leaf:=
let index:=fun i off=>theWord(m(node_field_word nodes i(n2w off))) in
let parent:=index leaf 0 in let grand:=index parent 0 in let left:=index parent 8 in
let sibling:=if bool_decide(left=leaf) then index parent 16 else left in
free_leaf_memory(relink_memory m tab nodes parent grand sibling)tab nodes leaf.
Theorem nonroot_memory_exact {F}(s t:state 64 F) tab nodes leaf val:
has_word s(strlit "t")tab ->has_word s(strlit "nodes")nodes ->has_word s(strlit "leaf")leaf ->
eval s root_test=Some(ValWord(n2w 0)) ->evaluate(delete_links,s)=(Some(panSem.Return val),t) ->
memory t=after_nonroot_repair(memory s)tab nodes leaf.
Proof.
intros T B L Guard E;set(test:=n2w 0:word 64) in Guard;assert(No:negb(bool_decide(test=n2w 0))=false) by reflexivity.
change (evaluate(Seq (If root_test (panLang.Store (increment (strlit "t") (n2w 56)) (panLang.Const(n2w 0))) nonroot_repair) release_leaf,s)=(Some(panSem.Return val),t)) in E.
rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite fix_clock_evaluate,(evaluate_eqn (If _ _ _)) in E;cbn [evaluate_body] in E;rewrite Guard in E;cbn [ValWord] in E;rewrite No in E.
destruct (evaluate(nonroot_repair,s)) as [[r|] u] eqn:Rep in E.
{ injection E as -> ->;exact (False_ind _ (falls_through_sound nonroot_repair eq_refl _ _ _ Rep)). }
pose proof(nonroot_relink_exact _ _ tab nodes leaf _ _ _ _ T B L (node_word_link s nodes leaf 0)(node_word_link s nodes _ 0)(node_word_link s nodes _ 8)(node_word_link s nodes _ 16) Rep) as Mid.
assert (Tu:has_word u (strlit "t") tab) by (unfold has_word;rewrite (framed_sound (strlit "t") nonroot_repair eq_refl _ _ _ Rep Logic.I);exact T).
assert (Lu:has_word u (strlit "leaf") leaf) by (unfold has_word;rewrite (framed_sound (strlit "leaf") nonroot_repair eq_refl _ _ _ Rep Logic.I);exact L).
assert (Bu:has_word u (strlit "nodes") nodes) by (unfold has_word;rewrite (framed_sound (strlit "nodes") nonroot_repair eq_refl _ _ _ Rep Logic.I);exact B).
rewrite(free_leaf_exact u t tab nodes leaf val Tu Bu Lu E),Mid;reflexivity.
Qed.
End Qz762.

Module Qz763.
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
Open Scope N_scope.
Local Opaque guest_table evaluate.
Import Qz192 Qz1f Qz12c Qz9c Qz171.
Import asm.
Import Qz193 Qz13a Qz9d Qz129.
Import Qz194 Qz8b.
Import Qz195.
Import Qz197.
Import Qz1a7.
Import Qz196 Qz1e Qzf6 Qz70 Qz6f Qzeb Qzbf.
Import Qz1a8 Qz1d0 Qz1a9.
Import Qz526.
Import Qz159 Qz530 Qz757 Qz2c0 Qz3e5.
Import Qz761 Qz760 Qz75e Qz52e.
Import Qz762.
Lemma put_away(m:repair_memory) slot addr val:slot<>addr ->put_link m addr val slot=m slot.
Proof. intro D;unfold put_link;rewrite combin.APPLY_UPDATE_THM;destruct(decide _);congruence. Qed.
Lemma put_at(m:repair_memory) addr val:put_link m addr val addr=Word val.
Proof. unfold put_link;rewrite combin.APPLY_UPDATE_THM;destruct(decide _);congruence. Qed.
End Qz763.

Module Qz764.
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
Open Scope N_scope.
Local Opaque guest_table evaluate.
Import Qz192 Qz1f Qz12c Qz9c Qz171.
Import asm.
Import Qz193 Qz13a Qz9d Qz129.
Import Qz194 Qz8b.
Import Qz195.
Import Qz197.
Import Qz1a7.
Import Qz196 Qz1e Qzf6 Qz70 Qz6f Qzeb Qzbf.
Import Qz1a8 Qz1d0 Qz1a9.
Import Qz526.
Import Qz159 Qz530 Qz757 Qz2c0 Qz3e5.
Import Qz761 Qz760 Qz75e Qz52e.
Import Qz762.
Import Qz763.
Definition repair_parent(m:repair_memory) nodes leaf:=theWord(m(node_field_word nodes leaf(n2w 0))).
Definition repair_sibling(m:repair_memory)nodes leaf parent:=
let left:=theWord(m(node_field_word nodes parent(n2w 8))) in
if bool_decide(left=leaf) then theWord(m(node_field_word nodes parent(n2w 16))) else left.
End Qz764.

Module Qz765.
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
Open Scope N_scope.
Local Opaque guest_table evaluate.
Import Qz192 Qz1f Qz12c Qz9c Qz171.
Import asm.
Import Qz193 Qz13a Qz9d Qz129.
Import Qz194 Qz8b.
Import Qz195.
Import Qz197.
Import Qz1a7.
Import Qz196 Qz1e Qzf6 Qz70 Qz6f Qzeb Qzbf.
Import Qz1a8 Qz1d0 Qz1a9.
Import Qz526.
Import Qz159 Qz530 Qz757 Qz2c0 Qz3e5.
Import Qz761 Qz760 Qz75e Qz52e.
Import Qz762.
Import Qz763.
Import Qz764.
Section RepairValues.
Variable P:word 64 ->Prop.












End RepairValues.
End Qz765.

Module Qz766.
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
Open Scope N_scope.
Local Opaque guest_table evaluate.
Import Qz192 Qz1f Qz12c Qz9c Qz171.
Import asm.
Import Qz193 Qz13a Qz9d Qz129.
Import Qz194 Qz8b.
Import Qz195.
Import Qz197.
Import Qz1a7.
Import Qz196 Qz1e Qzf6 Qz70 Qz6f Qzeb Qzbf.
Import Qz1a8 Qz1d0 Qz1a9.
Import Qz526.
Import Qz159 Qz530 Qz757 Qz2c0 Qz3e5.
Import Qz761 Qz760 Qz75e Qz52e.
Import Qz762.
Import Qz763.
Import Qz764 Qz765.








Section Parents.
Variable P:word 64 ->Prop.






End Parents.
End Qz766.

Module Qz767.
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
Open Scope N_scope.
Local Opaque guest_table evaluate.
Import Qz192 Qz1f Qz12c Qz9c Qz171.
Import asm.
Import Qz193 Qz13a Qz9d Qz129.
Import Qz194 Qz8b.
Import Qz195.
Import Qz197.
Import Qz1a7.
Import Qz196 Qz1e Qzf6 Qz70 Qz6f Qzeb Qzbf.
Import Qz1a8 Qz1d0 Qz1a9.
Import Qz526.
Import Qz159 Qz530 Qz757 Qz2c0 Qz3e5.
Import Qz761 Qz760 Qz75e Qz52e.
Import Qz762.
Import Qz763.
Import Qz765 Qz764 Qz75c.
Theorem root_memory_exact {F}(s t:state 64 F) tab nodes leaf test ret:
has_word s(strlit "t")tab ->has_word s(strlit "nodes")nodes ->has_word s(strlit "leaf")leaf ->
eval s root_test=Some(ValWord test) ->negb(bool_decide(test=n2w 0))=true ->
evaluate(delete_links,s)=(Some(panSem.Return ret),t) ->
memory t=free_leaf_memory(put_link(memory s)(tab+n2w 56)%w(n2w 0)) tab nodes leaf.
Proof.
intros T B L G Yes E.
change (evaluate(Seq (If root_test (panLang.Store (increment (strlit "t") (n2w 56)) (panLang.Const(n2w 0))) nonroot_repair) release_leaf,s)=(Some(panSem.Return ret),t)) in E.
rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite fix_clock_evaluate,(evaluate_eqn (If _ _ _)) in E;cbn [evaluate_body] in E;rewrite G in E.
cbn [ValWord] in E;rewrite Yes in E.
destruct (evaluate(panLang.Store (increment (strlit "t") (n2w 56)) (panLang.Const(n2w 0)),s)) as [[r|] u] eqn:Put in E.
{ injection E as -> ->;exact (False_ind _ (falls_through_sound (panLang.Store (increment (strlit "t") (n2w 56)) (panLang.Const(n2w 0))) eq_refl _ _ _ Put)). }
destruct (store_keeps_bindings _ _ _ _ Put) as [Lu Gu].
assert (Tu:has_word u (strlit "t") tab) by (unfold has_word;rewrite Lu;exact T).
assert (Le:has_word u (strlit "leaf") leaf) by (unfold has_word;rewrite Lu;exact L).
assert(Bu:has_word u(strlit "nodes")nodes) by(unfold has_word;rewrite Lu;exact B).
rewrite(free_leaf_exact u t tab nodes leaf ret Tu Bu Le E).
rewrite(put_link_effect s u _ _ _ _ (increment_eval s _ tab (n2w 56) T) (eq_refl:eval s (panLang.Const(n2w 0))=Some(ValWord(n2w 0))) Put);reflexivity.
Qed.
End Qz767.

Module Qz768.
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
Open Scope N_scope.
Local Opaque guest_table evaluate.
Import Qz192 Qz1f Qz12c Qz9c Qz171.
Import asm.
Import Qz193 Qz13a Qz9d Qz129.
Import Qz194 Qz8b.
Import Qz195.
Import Qz197.
Import Qz1a7.
Import Qz196 Qz1e Qzf6 Qz70 Qz6f Qzeb Qzbf.
Import Qz1a8 Qz1d0 Qz1a9.
Import Qz526.
Import Qz159 Qz530 Qz757 Qz2c0 Qz3e5.
Import Qz761 Qz760 Qz75e Qz52e.
Import Qz762.
Import Qz763.
Import Qz764 Qz766 Qz52d Qz765 Qz1bd Qz19a Qz199 Qz529 Qz8e.
Definition shuffled_memory (m:repair_memory) nodes order pos last moved:=
if bool_decide(pos=last) then m else put_link(put_link m(order_slot order pos)moved)(node_field_word nodes moved(n2w 16))pos.
Theorem shuffle_memory_exact {F} (s t:state 64 F) tab nodes order pos last moved:
has_word s(strlit "t")tab -> has_word s(strlit "nodes")nodes -> has_word s(strlit "pos")pos ->
has_word s(strlit "count")last ->leaf_table_slot s tab 48 order ->
memory s(order_slot order last)=panSem.Word moved ->
evaluate(count_shuffle,s)=(None,t) ->
memory t=shuffled_memory(memory s)nodes order pos last moved.
Proof.
intros T B P C [D Ord] Old Run.
destruct(decide(pos=last)) as [->|Ne].
{ rewrite(last_position_skips_shuffle s last P C) in Run;injection Run as <-;unfold shuffled_memory;destruct(bool_decide(last=last)) eqn:Q;[reflexivity|assert(S:bool_decide(last=last)=true) by(apply bool_decide_spec;reflexivity);congruence]. }
rewrite shuffle_shape,evaluate_eqn in Run;cbn [evaluate_body eval] in Run;rewrite P,C in Run;cbn [ValWord word_cmp] in Run.
destruct(bool_decide(pos=last)) eqn:E;[apply bool_decide_spec in E;contradiction|].
change(evaluate(shuffle_arm,s)=(None,t)) in Run.
destruct(normal_decl _ _ _ _ _ _ Run) as (ptr & fin & Read & Next & ->).
change(eval s(table_arg 48)=Some ptr) in Read;rewrite(header_read_at _ _ _ _ T D Ord) in Read;injection Read as <-.
set(one:=set_var(strlit "order")(ValWord order)s) in *.
destruct(normal_decl _ _ _ _ _ _ Next) as (v & out & Read & Stores & ->).
assert(Co:has_word one(strlit "count")last) by(apply bind_other;[discriminate|exact C]).
change(eval one (panLang.Load One(order_index_expr(strlit "count")))=Some v) in Read.
cbn [eval] in Read;rewrite(order_index_eval one order _ last (bind_same _ _ _) Co) in Read.
cbn [ValWord mem_load mem_load_f is_wf_shape] in Read;destruct(classical_dec _) in Read;try discriminate Read.
change(memory one) with (memory s) in Read;rewrite Old in Read;injection Read as <-.
set(two:=set_var(strlit "moved")(ValWord moved)one) in *.
assert(O:has_word two(strlit "order")order) by(apply bind_other;[discriminate|apply bind_same]).
assert(P2:has_word two(strlit "pos")pos) by(repeat (apply bind_other;[discriminate|]);exact P).
assert(B2:has_word two(strlit "nodes")nodes) by(repeat (apply bind_other;[discriminate|]);exact B).
rewrite evaluate_eqn in Stores;cbn [shuffle_updates count_shuffle count_stage site function_body guestFn_htab_del panLang.body evaluate_body] in Stores;rewrite fix_clock_evaluate in Stores.
change (set_var(strlit "moved")(Val(Word moved))one) with two in Stores.
lazymatch type of Stores with context[evaluate(?q,two)]=>destruct(evaluate(q,two)) as [[rr|] u] eqn:First in Stores end;try discriminate Stores.
destruct(stored_word two u _ (Var Local(strlit "moved")) _ _ (order_index_eval two order _ pos O P2) (bind_same _ _ _) First) as (_ & Written & Rest).
pose proof(proj1(store_keeps_bindings _ _ _ _ First)) as L.
assert(Bu:has_word u(strlit "nodes")nodes) by(unfold has_word;rewrite L;exact B2).
assert(Mu:has_word u(strlit "moved")moved) by(unfold has_word;rewrite L;exact(bind_same one _ _)).
assert(Pu:has_word u(strlit "pos")pos) by(unfold has_word;rewrite L;exact P2).
destruct(stored_word u out _ (Var Local(strlit "pos")) _ _ (node_field_eval u _ _ _ (n2w 16) Bu Mu) Pu Stores) as (_ & Second & Frame).
unfold shuffled_memory;destruct(bool_decide(pos=last)) eqn:Q;[apply bool_decide_spec in Q;contradiction|].
change(memory out=put_link(put_link(memory s)(order_slot order pos)moved)(node_field_word nodes moved(n2w 16))pos).
apply functional_extensionality;intro x;destruct(decide(x=node_field_word nodes moved(n2w 16))) as[->|A];[rewrite put_at;exact Second|rewrite put_away,Frame by exact A].
destruct(decide(x=order_slot order pos)) as[->|B'];[rewrite put_at;exact Written|rewrite put_away,Rest by exact B';reflexivity].
Qed.
End Qz768.

Module Qz769.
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
Open Scope N_scope.
Local Opaque guest_table evaluate.
Import Qz192 Qz1f Qz12c Qz9c Qz171.
Import asm.
Import Qz193 Qz13a Qz9d Qz129.
Import Qz194 Qz8b.
Import Qz195.
Import Qz197.
Import Qz1a7.
Import Qz196 Qz1e Qzf6 Qz70 Qz6f Qzeb Qzbf.
Import Qz1a8 Qz1d0 Qz1a9.
Import Qz526.
Import Qz159 Qz530 Qz757 Qz2c0 Qz3e5.
Import Qz761 Qz760 Qz75e Qz52e.
Import Qz762.
Import Qz763.
Import Qz764 Qz766 Qz52d Qz765 Qz1bd Qz19a Qz199 Qz529 Qz8e.
Import Qz768.
Definition load_table(m:repair_memory)tab off:=theWord(m(tab+n2w off)%w).
Definition shuffled_from_input(m:repair_memory)tab nodes pos last:=
let order:=load_table m tab 48 in shuffled_memory m nodes order pos last(theWord(m(order_slot order last))).
Lemma known_header_domain {F}(s:state 64 F) tab off v:has_word s(strlit "t")tab ->
eval s(table_arg off)=Some v ->memaddrs s(tab+n2w off)%w.
Proof. intros T R;unfold table_arg in R;cbn [eval] in R;rewrite(increment_eval s _ tab (n2w off) T) in R.
cbn [ValWord mem_load mem_load_f is_wf_shape] in R;destruct(classical_dec _) in R;[assumption|discriminate].
Qed.
Lemma loaded_word (m:repair_memory) addr:m addr=Word(theWord(m addr)).
Proof. destruct(m addr);reflexivity. Qed.
Theorem shuffled_from_input_exact {F}(s t:state 64 F)tab nodes pos last:
has_word s(strlit "t")tab ->has_word s(strlit "nodes")nodes ->has_word s(strlit "pos")pos ->
has_word s(strlit "count")last ->evaluate(count_shuffle,s)=(None,t) ->
memory t=shuffled_from_input(memory s)tab nodes pos last.
Proof.
intros T B P C Run;unfold shuffled_from_input.
destruct(bool_decide(pos=last)) eqn:Same.
- apply bool_decide_spec in Same;subst pos;rewrite(last_position_skips_shuffle s last P C) in Run;injection Run as <-.
unfold shuffled_memory;destruct(bool_decide(last=last)) eqn:Q;[reflexivity|assert(S:bool_decide(last=last)=true) by(apply bool_decide_spec;reflexivity);congruence].
- assert(D:memaddrs s(tab+n2w 48)%w).
{ pose proof Run as Arm;rewrite shuffle_shape,evaluate_eqn in Arm;cbn [evaluate_body eval] in Arm;rewrite P,C in Arm;cbn [ValWord word_cmp] in Arm;rewrite Same in Arm.
change(evaluate(shuffle_arm,s)=(None,t)) in Arm;destruct(normal_decl _ _ _ _ _ _ Arm) as(v & u & Read & _).
exact(known_header_domain s tab 48 v T Read). }
apply(shuffle_memory_exact s t tab);try assumption;[split;[exact D|apply loaded_word]|apply loaded_word].
Qed.
End Qz769.

Module Qz76a.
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
Open Scope N_scope.
Local Opaque guest_table evaluate.
Import Qz192 Qz1f Qz12c Qz9c Qz171.
Import asm.
Import Qz193 Qz13a Qz9d Qz129.
Import Qz194 Qz8b.
Import Qz195.
Import Qz197.
Import Qz1a7.
Import Qz196 Qz1e Qzf6 Qz70 Qz6f Qzeb Qzbf.
Import Qz1a8 Qz1d0 Qz1a9.
Import Qz526.
Import Qz159 Qz530 Qz757 Qz2c0 Qz3e5.
Import Qz761 Qz760 Qz75e Qz52e.
Import Qz762.
Import Qz763.
Import Qz764 Qz766 Qz52d Qz765 Qz1bd Qz19a Qz199 Qz529 Qz8e.
Import Qz767 Qz768.
Import Qz769.
Definition after_delete_links(m:repair_memory)tab nodes leaf:=
if bool_decide(leaf=load_table m tab 56)
then free_leaf_memory(put_link m(tab+n2w 56)%w(n2w 0))tab nodes leaf else after_nonroot_repair m tab nodes leaf.
Lemma successful_root_test {F}(s:state 64 F) tab leaf test:has_word s(strlit "t")tab ->has_word s(strlit "leaf")leaf ->
eval s root_test=Some(ValWord test) ->
test=if bool_decide(leaf=load_table(memory s)tab 56) then n2w 1 else n2w 0.
Proof.
intros T L G;change(eval s (Cmp Equal (Var Local(strlit "leaf"))(table_arg 56))=Some(ValWord test)) in G.
cbn [eval] in G;rewrite L in G;unfold table_arg in G;cbn [eval] in G;rewrite(increment_eval s _ tab (n2w 56) T) in G.
cbn [ValWord mem_load mem_load_f is_wf_shape] in G;destruct(classical_dec _) in G;try discriminate.
unfold load_table;destruct(memory s (tab+n2w 56)%w) as[w];cbn [theWord word_cmp] in *;destruct(bool_decide(leaf=w));injection G as <-;reflexivity.
Qed.
Theorem delete_links_memory {F}(s t:state 64 F) tab nodes leaf ret:
has_word s(strlit "t")tab ->has_word s(strlit "nodes")nodes ->has_word s(strlit "leaf")leaf ->
evaluate(delete_links,s)=(Some(panSem.Return ret),t) ->memory t=after_delete_links(memory s)tab nodes leaf.
Proof.
intros T B L E;destruct(successful_repair_inputs _ _ _ E) as(_ & _ & test & _ & _ & G).
pose proof(successful_root_test s tab leaf test T L G) as R;unfold after_delete_links.
destruct(bool_decide(leaf=load_table(memory s)tab 56));subst test.
- exact(root_memory_exact s t _ _ _ _ _ T B L G eq_refl E).
- exact(nonroot_memory_exact s t _ _ _ _ T B L G E).
Qed.
End Qz76a.

Module Qz76b.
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
Open Scope N_scope.
Local Opaque guest_table evaluate.
Import Qz192 Qz1f Qz12c Qz9c Qz171.
Import asm.
Import Qz193 Qz13a Qz9d Qz129.
Import Qz194 Qz8b.
Import Qz195.
Import Qz197.
Import Qz1a7.
Import Qz196 Qz1e Qzf6 Qz70 Qz6f Qzeb Qzbf.
Import Qz1a8 Qz1d0 Qz1a9.
Import Qz526.
Import Qz159 Qz530 Qz757 Qz2c0 Qz3e5.
Import Qz761 Qz760 Qz75e Qz52e.
Import Qz762.
Import Qz763.
Import Qz764 Qz766 Qz52d Qz765 Qz1bd Qz19a Qz199 Qz529 Qz8e.
Import Qz76a Qz769.
Definition after_count_stage (m:repair_memory) tab nodes pos leaf:=
let last:=(load_table m tab 24-n2w 1)%w in
let shuffled:=shuffled_from_input m tab nodes pos last in
after_delete_links(put_link shuffled (tab+n2w 24)%w last)tab nodes leaf.
Theorem count_stage_memory {F}(s t:state 64 F) tab nodes pos leaf ret:
has_word s(strlit "t")tab ->has_word s(strlit "nodes")nodes ->has_word s(strlit "pos")pos ->has_word s(strlit "leaf")leaf ->
evaluate(count_stage,s)=(Some(panSem.Return ret),t) ->memory t=after_count_stage(memory s)tab nodes pos leaf.
Proof.
intros T B P L Run;rewrite count_site_shape in Run;destruct(returned_decl _ _ _ _ _ _ _ Run) as(next & finish & V & Rest & ->).
cbn [count_rhs eval extra.OPT_MMAP] in V.
destruct(eval s(table_arg 24)) as [value|] eqn:Read;[|discriminate V].
assert(D:memaddrs s(tab+n2w 24)%w) by exact(known_header_domain s tab 24 value T Read).
rewrite(header_read_at s tab 24 (load_table(memory s)tab 24) T D (loaded_word _ _)) in Read;injection Read as <-;injection V as <-.
set(last:=(load_table(memory s)tab 24-n2w 1)%w) in *;set(start:=set_var(strlit "count")(ValWord last)s) in *.
assert(C:has_word start(strlit "count")last) by apply bind_same.
assert(T0:has_word start(strlit "t")tab) by(apply bind_other;[discriminate|exact T]).
assert(B0:has_word start(strlit "nodes")nodes) by(apply bind_other;[discriminate|exact B]).
assert(P0:has_word start(strlit "pos")pos) by(apply bind_other;[discriminate|exact P]).
rewrite evaluate_eqn in Rest;cbn [evaluate_body] in Rest;rewrite fix_clock_evaluate in Rest.
destruct(evaluate(count_shuffle,start)) as[[r|] x] eqn:Sh in Rest.
{ injection Rest as -> ->;exact(False_ind _ (falls_through_sound count_shuffle eq_refl _ _ _ Sh)). }
pose proof(shuffled_from_input_exact _ _ _ _ _ _ T0 B0 P0 C Sh) as Mid.
assert(Cx:has_word x(strlit "count")last) by(unfold has_word;rewrite(framed_sound(strlit "count") count_shuffle eq_refl _ _ _ Sh I);exact C).
assert(Tx:has_word x(strlit "t")tab) by(unfold has_word;rewrite(framed_sound(strlit "t") count_shuffle eq_refl _ _ _ Sh I);exact T0).
destruct(return_after_store _ _ _ _ _ _ Rest) as(y & Put & Tail).
pose proof(put_link_effect x y _ (Var Local(strlit "count")) _ _ (increment_eval x _ tab (n2w 24) Tx) Cx Put) as Store.
pose proof(proj1(store_keeps_bindings _ _ _ _ Put)) as Ly.
assert(Ty:has_word y(strlit "t")tab) by(unfold has_word;rewrite Ly;exact Tx).
assert(By:has_word y(strlit "nodes")nodes) by(unfold has_word;rewrite Ly,(framed_sound(strlit "nodes") count_shuffle eq_refl _ _ _ Sh I);exact B0).
assert(Ly':has_word y(strlit "leaf")leaf) by(unfold has_word;rewrite Ly,(framed_sound(strlit "leaf") count_shuffle eq_refl _ _ _ Sh I);apply bind_other;[discriminate|exact L]).
change(memory finish=after_count_stage(memory s)tab nodes pos leaf).
rewrite(delete_links_memory _ _ _ _ _ _ Ty By Ly' Tail),Store,Mid;reflexivity.
Qed.
End Qz76b.

Module Qz76c.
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
Open Scope N_scope.
Local Opaque guest_table evaluate.
Import Qz192 Qz1f Qz12c Qz9c Qz171.
Import asm.
Import Qz193 Qz13a Qz9d Qz129.
Import Qz194 Qz8b.
Import Qz195.
Import Qz197.
Import Qz1a7.
Import Qz196 Qz1e Qzf6 Qz70 Qz6f Qzeb Qzbf.
Import Qz1a8 Qz1d0 Qz1a9.
Import Qz526.
Import Qz159 Qz530 Qz757 Qz2c0 Qz3e5.
Import Qz761 Qz760 Qz75e Qz52e.
Import Qz762.
Import Qz763.
Import Qz764 Qz766 Qz52d Qz765 Qz1bd Qz19a Qz199 Qz529 Qz8e.
Import Qz76a Qz769.
Import Qz76b.
Definition selected_delete(m:repair_memory)tab leaf:=
let nodes:=load_table m tab 40 in let pos:=theWord(m(node_field_word nodes leaf(n2w 16))) in
after_count_stage m tab nodes pos leaf.
Definition located_delete:=Dec(strlit "nodes")One(table_arg 40)
(Dec(strlit "pos") One(panLang.Load One(node_field_address(strlit "leaf")(n2w 16)))count_stage).
Lemma read_leaf_position {F}(s:state 64 F) nodes v:
has_word s(strlit "nodes")nodes ->
eval s(panLang.Load One(node_field_address(strlit "leaf")(n2w 16)))=Some v ->
exists leaf,has_word s(strlit "leaf")leaf /\ v=ValWord(theWord(memory s(node_field_word nodes leaf(n2w 16)))).
Proof.
intros B Read;destruct(FLOOKUP(locals s)(strlit "leaf")) as[[[leaf]| | ]|] eqn:L;
try solve[cbn [node_field_address eval extra.OPT_MMAP] in Read;rewrite B,L in Read;discriminate].
exists leaf;split;[exact L|];cbn [eval] in Read;rewrite(node_field_eval s _ nodes leaf (n2w 16) B L) in Read.
cbn [ValWord mem_load mem_load_f is_wf_shape] in Read;destruct(classical_dec _) in Read;try discriminate.
destruct(memory s(node_field_word nodes leaf(n2w 16)));injection Read as <-;reflexivity.
Qed.


Lemma located_delete_with_leaf {F}(s t:state 64 F) tab:code s=guest_table ->has_word s(strlit "t")tab ->
evaluate(located_delete,s)=(Some(panSem.Return(ValWord(n2w 1))),t) ->
exists leaf,has_word s(strlit "leaf")leaf /\ memory t=selected_delete(memory s)tab leaf.
Proof.
intros C T E;destruct(returned_decl _ _ _ _ _ _ _ E) as(ptr & a & Read & Body & ->).
assert(D:memaddrs s(tab+n2w 40)%w) by exact(known_header_domain s tab 40 ptr T Read).
set(nodes:=load_table(memory s)tab 40).
rewrite(header_read_at s tab 40 nodes T D (loaded_word _ _)) in Read;injection Read as <-.
set(u:=set_var(strlit "nodes")(ValWord nodes)s) in *.
destruct(returned_decl _ _ _ _ _ _ _ Body) as(pos & z & Slot & Tail & ->).
destruct(read_leaf_position u nodes pos (bind_same _ _ _) Slot) as(leaf & L & ->).
set(w:=theWord(memory u(node_field_word nodes leaf(n2w 16)))) in *;set(start:=set_var(strlit "pos")(ValWord w)u) in *.
exists leaf;split;[unfold u,has_word in L;cbn [set_var set_locals locals] in L;rewrite FLOOKUP_UPDATE in L;exact L|];change(memory z=selected_delete(memory s)tab leaf).
apply(count_stage_memory start z tab nodes w leaf (ValWord(n2w 1)));try exact Tail;first[apply bind_same|apply bind_other;[discriminate|first[apply bind_same|exact L|apply bind_other;[discriminate|exact T]]]].
Qed.
End Qz76c.

Module Qz76d.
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
Open Scope N_scope.
Local Opaque guest_table evaluate.
Import Qz192 Qz1f Qz12c Qz9c Qz171.
Import asm.
Import Qz193 Qz13a Qz9d Qz129.
Import Qz194 Qz8b.
Import Qz195.
Import Qz197.
Import Qz1a7.
Import Qz196 Qz1e Qzf6 Qz70 Qz6f Qzeb Qzbf.
Import Qz1a8 Qz1d0 Qz1a9.
Import Qz526.
Import Qz159 Qz530 Qz757 Qz2c0 Qz3e5.
Import Qz761 Qz760 Qz75e Qz52e.
Import Qz762.
Import Qz763.
Import Qz764 Qz766 Qz52d Qz765 Qz1bd Qz19a Qz199 Qz529 Qz8e.
Import Qz76a Qz769.
Import Qz76b.
Import Qz76c.
Import Qz52b Qz19f Qz1c1.
Theorem selected_lookup_memory {F}(s t:state 64 F) tab:code s=guest_table ->has_word s(strlit "t")tab ->
evaluate(function_body guestFn_htab_del,s)=(Some(panSem.Return(ValWord(n2w 1))),t) ->
exists (findst z:state 64 F) leaf,has_word findst(strlit "t")tab /\ state_frame findst=state_frame s /\leaf<>n2w 0 /\
evaluate(function_body guestFn_htab_find_leaf,findst)=(Some(panSem.Return(ValWord leaf)),z) /\memory t=selected_delete(memory s)tab leaf.
Proof.
intros Code T Run.
destruct(returned_decl _ _ _ _ _ _ _ Run) as (len & last1 & _ & R1 & ->).
destruct(returned_decl _ _ _ _ _ _ _ R1) as (stride & last2 & _ & R2 & ->).
lazymatch type of R2 with evaluate(_,?st)=_=>set(before:=st) in * end.
assert(Tb:has_word before(strlit "t")tab) by (unfold before,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact T).
destruct(returned_bind_state _ _ _ _ _ _ _ _ R2) as (vs & b & ls & rt & val & z & u & A & L & Call & Tail & ->).
cbn [extra.OPT_MMAP eval] in A;rewrite Tb in A;destruct(FLOOKUP(locals before)(strlit "key"));[injection A as <-|discriminate].
assert(Fn:FLOOKUP guest_table(strlit "htab_find_leaf")=Some([(strlit "t",One);(strlit "key",One)],(function_body guestFn_htab_find_leaf,One))) by (vm_compute;reflexivity).
unfold lookup_code in L;change(code before) with (code s) in L;rewrite Code,Fn in L;destruct(_ && _)%bool in L;[|discriminate L].
injection L as Bdy Env Shape;subst b ls rt.
lazymatch type of Call with evaluate(_,?st)=_=>set(findst:=st) in * end.
assert(W:exists i,val=ValWord i).
{ destruct val as[[i]|fs|lab fs];[exists i;reflexivity| |];
rewrite evaluate_eqn in Tail;cbn [evaluate_body] in Tail;rewrite fix_clock_evaluate,(evaluate_eqn (If _ _ _)) in Tail;cbn [evaluate_body eval set_var set_locals locals] in Tail;rewrite FLOOKUP_UPDATE in Tail;discriminate Tail. }
destruct W as[i ->].
pose proof(leaf_preserves_frame findst z _ Code Call) as F1.
assert(Nonzero:i<>n2w 0).
{ intro Zero;subst i.
lazymatch type of Tail with evaluate(_,?st)=_=>set(checked:=st) in Tail end.
assert(ReadZero:has_word checked(strlit "leaf")(n2w 0)) by apply bind_same.
rewrite evaluate_eqn in Tail;cbn [evaluate_body] in Tail;rewrite fix_clock_evaluate,(evaluate_eqn (If _ _ _)) in Tail.
cbn [evaluate_body eval] in Tail;rewrite ReadZero in Tail;cbn [ValWord word_cmp] in Tail.
change (negb(bool_decide((n2w 1:word 64)=n2w 0))) with true in Tail.
rewrite (evaluate_eqn (panLang.Return _)) in Tail;cbn [evaluate_body eval] in Tail;destruct(_<=?_) in Tail;discriminate Tail. }
apply passed_delete_guard in Tail.
destruct(returned_decl _ _ _ _ _ _ _ Tail) as (keys & last3 & _ & K & ->).
lazymatch type of K with evaluate(_,?st)=_=>set(keyed:=st) in * end.
assert(Tk:has_word keyed(strlit "t")tab) by (unfold keyed,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Tb).
assert(Ik:has_word keyed(strlit "leaf")i) by (unfold keyed,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
destruct(returned_bind_state _ _ _ _ _ _ _ _ K) as (args & body & env & shape & result & cmp & out & _ & Look & Compare & Body & ->).
assert(Fn2:FLOOKUP guest_table(strlit "memeq")=Some([(strlit "a",One);(strlit "b",One);(strlit "n",One)],(function_body guestFn_memeq,One))) by(vm_compute;reflexivity).
assert(Ck:code keyed=guest_table) by (change(code z=guest_table);rewrite(evaluate_code_invariant _ _ _ _ Call);exact Code).
unfold lookup_code in Look;rewrite Ck,Fn2 in Look;destruct(_ && _)%bool in Look;[|discriminate Look].
injection Look as Bdy Env Shape;subst body env shape.
lazymatch type of Compare with evaluate(_,?st)=_=>set(cmpentry:=st) in * end.
pose proof(comparison_preserves_frame cmpentry cmp _ Ck Compare) as F2.
apply passed_delete_guard in Body.
lazymatch type of Body with evaluate(_,?st)=_=>set(compared:=st) in * end.
assert(Fr:state_frame compared=state_frame s) by (change(state_frame cmp=state_frame s);rewrite F2;exact F1).
assert(Mem:memory compared=memory s) by exact(f_equal (@memory 64 F) Fr).
assert(Dom:memaddrs compared=memaddrs s) by exact(f_equal (@memaddrs 64 F) Fr).
assert(Tc:has_word compared(strlit "t")tab) by (apply bind_other;[discriminate|exact Tk]).
assert(Ic:has_word compared(strlit "leaf")i) by (apply bind_other;[discriminate|exact Ik]).
destruct(located_delete_with_leaf compared out tab (eq_trans(evaluate_code_invariant _ _ _ _ Compare) Ck) Tc Body) as(leaf & Got & Final).
unfold has_word in Got;rewrite Ic in Got;injection Got as <-.
exists findst,z,i;split;[reflexivity|split;[reflexivity|split;[exact Nonzero|split;[exact Call|]]]].
change(memory out=selected_delete(memory s)tab i);rewrite Mem in Final;exact Final.
Qed.
End Qz76d.

Module Qz76e.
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
Open Scope N_scope.
Local Opaque guest_table evaluate.
Import Qz192 Qz1f Qz12c Qz9c Qz171.
Import asm.
Import Qz193 Qz13a Qz9d Qz129.
Import Qz194 Qz8b.
Import Qz195.
Import Qz7a Qz196 Qz197 Qzf6 Qz116 Qz6f Qz70.
Import Qz198 Qz52e Qz534.
Lemma node_load_model {F}(s:state 64 F) nodes i key off:
has_word s(strlit "nodes")nodes ->has_word s key i ->
eval s(panLang.Load One(node_field_address key(n2w off)))=
if classical_dec(memaddrs s(node_field_word nodes i(n2w off))) then Some(ValWord(node_word s nodes i off))else None.
Proof.
intros B I;cbn [eval];rewrite(node_field_eval s key nodes i(n2w off) B I);cbn [ValWord mem_load mem_load_f is_wf_shape].
destruct(classical_dec _) as[Dom|Missing];try reflexivity.
unfold node_word;destruct(memory s _);reflexivity.
Qed.
Lemma leaf_tag_defined {F}(s t:state 64 F)nodes i r:
has_word s(strlit "nodes")nodes ->has_word s(strlit "n")i ->evaluate(leaf_body,s)=(r,t) ->r<>Some Error ->
valid_field s nodes i 24 (node_word s nodes i 24).
Proof.
intros B I Run Good;split;[apply node_word_link|].
pose proof(node_load_model s nodes i (strlit "n") 24 B I) as Read;destruct(classical_dec _) as[D|Missing];[exact D|].
unfold leaf_body,function_body,guestFn_htab_find_leaf in Run;cbn [panLang.body] in Run.
rewrite evaluate_eqn in Run;cbn [evaluate_body] in Run;unfold node_field_address in Read;rewrite Read in Run;injection Run as <- <-;contradiction.
Qed.
Lemma take_selected_child {F} (s t:state 64 F) nodes i off r:
has_word s(strlit "nodes")nodes ->has_word s(strlit "n")i ->
evaluate(Assign Local(strlit "n")(panLang.Load One(node_field_address(strlit "n")(n2w off))),s)=(r,t) ->
repeats_loop r=true -> t=set_var(strlit "n")(ValWord(node_word s nodes i off))s.
Proof. intros B I E Rep;pose proof(node_load_model s nodes i(strlit "n")off B I) as Read.
destruct(classical_dec _) in Read;[eapply take_child;eassumption|rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite Read in E;injection E as <- <-;discriminate Rep].
Qed.
Lemma actual_child_step {F}(s t:state 64 F) nodes i bits r:
has_word s(strlit "nodes")nodes ->has_word s(strlit "n")i ->has_word s(strlit "keybits")bits ->
evaluate(leaf_body,s)=(r,t) ->repeats_loop r=true ->
node_word s nodes i 24<>bits /\
(t=set_var(strlit "n")(ValWord(node_word s nodes i 8))s \/t=set_var(strlit "n")(ValWord(node_word s nodes i 16))s).
Proof.
intros B I Bits E Repeats;set(b:=node_word s nodes i 24) in *.
assert(Good:r<>Some Error) by(intro R;subst;discriminate Repeats).
destruct(leaf_tag_defined _ _ _ _ _ B I E Good) as[Val Dom].
pose proof (node_read s nodes i 24 _ b B I Val Dom) as Rb.
unfold leaf_body,function_body,guestFn_htab_find_leaf in E;cbn [panLang.body] in E.
rewrite evaluate_eqn in E;cbn [evaluate_body] in E;unfold node_field_address in Rb;rewrite Rb in E;cbn [shape_of ValWord] in E.
destruct (bool_decide _) in E;[|injection E as <- <-;discriminate Repeats].
set (u:=set_var (strlit "b") (ValWord b) s) in *.
lazymatch type of E with context [evaluate(Seq ?p ?q,?st)]=>destruct (evaluate(Seq p q,st)) as [res z] eqn:Body in E end.
injection E as -> <-;rewrite evaluate_eqn in Body;cbn [evaluate_body] in Body;rewrite fix_clock_evaluate,(evaluate_eqn (If _ _ _)) in Body;cbn [evaluate_body eval] in Body.
assert (Bu:has_word u (strlit "b") b) by apply bind_same.
assert (Ku:has_word u (strlit "keybits") bits) by (apply bind_other;[discriminate|exact Bits]).
change (set_locals (locals s |+ (strlit "b",ValWord b)) s) with u in Body;rewrite Bu,Ku in Body;cbn [ValWord word_cmp] in Body;destruct (bool_decide(b=bits)) eqn:Same.
- change (negb(bool_decide((n2w 1:word 64)=n2w 0))) with true in Body;rewrite (evaluate_eqn panLang.Break) in Body;cbn [evaluate_body] in Body.
injection Body as <- <-;discriminate Repeats.
- assert (Diff:b<>bits) by (intro Eq;apply (proj2(bool_decide_spec _)) in Eq;congruence).
split;[exact Diff|].
change (negb(bool_decide((n2w 0:word 64)=n2w 0))) with false in Body.
rewrite (evaluate_eqn panLang.Skip) in Body;cbn [evaluate_body] in Body.
rewrite evaluate_eqn in Body;cbn [evaluate_body] in Body.
assert (N:has_word u (strlit "nodes") nodes) by (apply bind_other;[discriminate|exact B]).
assert (J:has_word u (strlit "n") i) by (apply bind_other;[discriminate|exact I]).
destruct (eval u _) as [[[v]|xs|nm xs]|] in Body;try (injection Body as <- <-;discriminate Repeats).
destruct (negb _) in Body.
+ left;pose proof (take_selected_child u z nodes i 8 r N J Body Repeats) as ->;apply restore_after_assignment;discriminate.
+ right;pose proof (take_selected_child u z nodes i 16 r N J Body Repeats) as ->;apply restore_after_assignment;discriminate.
Qed.
End Qz76e.

Module Qz76f.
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
Open Scope N_scope.
Local Opaque guest_table evaluate.
Import Qz192 Qz1f Qz12c Qz9c Qz171.
Import asm.
Import Qz193 Qz13a Qz9d Qz129.
Import Qz194 Qz8b.
Import Qz195.
Import Qz7a Qz196 Qz197 Qzf6 Qz116 Qz6f Qz70.
Import Qz198 Qz52e Qz534.
Import Qz52a Qz76e Qz760.
Definition lookup_word(m:repair_memory) nodes i off:=theWord(m(node_field_word nodes i(n2w off))).
Fixpoint check_lookup_tree(depth:nat)(m:repair_memory)nodes bits (accept:word 64->bool)i:bool:=
if bool_decide(i=n2w 0) then true else
if bool_decide(lookup_word m nodes i 24=bits) then accept i else
match depth with O=>false | S d=>check_lookup_tree d m nodes bits accept(lookup_word m nodes i 8) &&
check_lookup_tree d m nodes bits accept(lookup_word m nodes i 16) end.
Lemma checked_leaf_loop {F}(s t:state 64 F) nodes bits accept depth i:
has_word s(strlit "nodes")nodes ->has_word s(strlit "keybits")bits ->has_word s(strlit "n")i ->
check_lookup_tree depth(memory s) nodes bits accept i=true ->evaluate(leaf_loop,s)=(None,t) ->
exists leaf,has_word t(strlit "n")leaf /\(leaf=n2w 0 \/accept leaf=true).
Proof.
remember(clock s) as fuel;revert s i depth Heqfuel;induction fuel as[fuel IH] using(well_founded_induction N.lt_wf_0).
intros s i depth -> B K I Check Run;change leaf_loop with(While(cursor_guard(strlit "n"))leaf_body) in Run.
rewrite evaluate_eqn in Run;cbn [evaluate_body] in Run;rewrite fix_clock_evaluate in Run.
cbn [cursor_guard eval] in Run;rewrite I in Run;cbn [ValWord word_cmp] in Run.
destruct(bool_decide(i=n2w 0)) eqn:Zero.
{ apply bool_decide_spec in Zero;subst i;injection Run as <-;exists(n2w 0);auto. }
change(negb(bool_decide((n2w 1:word 64)=n2w 0))) with true in Run.
destruct(clock s=?0) eqn:Z in Run;try discriminate Run;apply N.eqb_neq in Z.
destruct(evaluate(leaf_body,dec_clock s)) as[res u] eqn:E in Run.
assert(Repeat:repeats_loop res=true ->exists child d,has_word u(strlit "n")child /\has_word u(strlit "nodes")nodes /\has_word u(strlit "keybits")bits /\ check_lookup_tree d(memory u)nodes bits accept child=true).
{ intro Rep;destruct(actual_child_step (dec_clock s) u _ _ _ _ B I K E Rep) as(Diff & Link).
assert(Other:bool_decide(lookup_word(memory s)nodes i 24=bits)=false).
{ destruct(bool_decide(lookup_word(memory s)nodes i 24=bits)) eqn:Q;[apply bool_decide_spec in Q;exfalso;exact(Diff Q)|reflexivity]. }
destruct depth as[|d];cbn [check_lookup_tree] in Check;rewrite Zero,Other in Check;try discriminate Check.
apply Bool.andb_true_iff in Check as[L H];destruct Link as[->| ->].
all:lazymatch goal with |-context[set_var _ (ValWord ?child) _]=>exists child,d end.
all:split;[apply bind_same|split;[apply bind_other;[discriminate|exact B]|split;[apply bind_other;[discriminate|exact K]|first[exact L|exact H]]]]. }
assert(Step:clock u<clock s) by(pose proof(evaluate_clock _ _ _ _ E) as Cl;cbn [dec_clock set_clock clock] in Cl;lia).
destruct res as[r|];[destruct r|];try discriminate Run.
all:try solve[destruct(Repeat eq_refl) as(child & d & J & B' & K' & Ch);exact(IH _ Step u child d eq_refl B' K' J Ch Run)].
injection Run as <-;exists i;split;[unfold has_word;rewrite(leaf_break_binding _ _ (strlit "n") ltac:(discriminate) E);exact I|right].
pose proof(break_at_leaf_tag (dec_clock s) u _ _ _ _ B I K (leaf_tag_defined (dec_clock s) u _ _ _ B I E ltac:(discriminate)) E) as Same.
assert(At:bool_decide(lookup_word(memory s)nodes i 24=bits)=true) by(apply bool_decide_spec;exact Same).
destruct depth;cbn [check_lookup_tree] in Check;rewrite Zero,At in Check;exact Check.
Qed.
End Qz76f.

Module Qz770.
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
Open Scope N_scope.
Local Opaque guest_table evaluate.
Import Qz192 Qz1f Qz12c Qz9c Qz171.
Import asm.
Import Qz193 Qz13a Qz9d Qz129.
Import Qz194 Qz8b.
Import Qz195.
Import Qz7a Qz196 Qz197 Qzf6 Qz116 Qz6f Qz70.
Import Qz198 Qz52e Qz534.
Import Qz76f Qz769 Qz199 Qz1c1 Qz19f Qzc7 Qz1bd.
Lemma read_table_value {F}(s:state 64 F) tab off v:
has_word s(strlit "t")tab ->eval s(table_arg off)=Some v ->v=ValWord(load_table(memory s)tab off).
Proof.
intros T R;pose proof(known_header_domain _ _ _ _ T R) as D;rewrite(header_read_at s tab off _ T D (loaded_word _ _)) in R;injection R as <-;reflexivity.
Qed.
Definition check_table_leaves depth m tab accept:=
check_lookup_tree depth m (load_table m tab 40) ((load_table m tab 0)*n2w 8)%w accept(load_table m tab 56).
Theorem checked_table_lookup {F}(s t:state 64 F)tab ret depth accept:
has_word s(strlit "t")tab ->check_table_leaves depth(memory s)tab accept=true ->
evaluate(function_body guestFn_htab_find_leaf,s)=(Some(panSem.Return ret),t) ->
exists i,ret=ValWord i /\(i=n2w 0 \/accept i=true).
Proof.
intros T Check E;set(bytes:=load_table(memory s)tab 0);set(nodes:=load_table(memory s)tab 40);set(root:=load_table(memory s)tab 56).
destruct(returned_decl _ _ _ _ _ _ _ E) as(bits & last & Read & Body & ->).
change(eval s read_key_bits=Some bits) in Read;unfold read_key_bits in Read;cbn [eval extra.OPT_MMAP] in Read.
destruct(eval s(table_arg 0)) as[v|] eqn:V;[|discriminate Read].
pose proof(read_table_value _ _ _ _ T V) as ->;change(Some(ValWord(bytes*n2w 8)%w)=Some bits) in Read;injection Read as <-.
set(one:=set_var(strlit "keybits")(ValWord(bytes*n2w 8)%w)s) in *.
destruct(returned_decl _ _ _ _ _ _ _ Body) as(ptr & mid & Read & Tail & ->).
change(eval one(table_arg 40)=Some ptr) in Read;pose proof(read_table_value one tab 40 ptr ltac:(apply bind_other;[discriminate|exact T]) Read) as ->.
clear Read;change(load_table(memory one)tab 40) with nodes in *;set(two:=set_var(strlit "nodes")(ValWord nodes)one) in *.
destruct(returned_decl _ _ _ _ _ _ _ Tail) as(i & fin & Read & Run & ->).
change(eval two(table_arg 56)=Some i) in Read;pose proof(read_table_value two tab 56 i ltac:(repeat(apply bind_other;[discriminate|]);exact T) Read) as ->.
change(load_table(memory two)tab 56) with root in *;set(entry:=set_var(strlit "n")(ValWord root)two) in *.
destruct(seq_return_after leaf_loop (panLang.Return(Var Local(strlit "n"))) entry fin ret
ltac:(intros a b w R;exact(proj2(walk_preserves_sound (strlit "t") leaf_loop eq_refl a b _ R))) Run) as(u & Loop & End).
destruct(checked_leaf_loop entry u nodes (bytes*n2w 8)%w accept depth root
ltac:(apply bind_other;[discriminate|apply bind_same]) ltac:(apply bind_other;[discriminate|apply bind_other;[discriminate|apply bind_same]])
(bind_same _ _ _) Check Loop) as(leaf & L & Good).
rewrite evaluate_eqn in End;cbn [evaluate_body eval] in End;rewrite L in End;destruct(_<=?_) in End;[injection End as <- _;exists leaf;auto|discriminate End].
Qed.
End Qz770.

Module Qz771.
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
Open Scope N_scope.
Local Opaque guest_table evaluate.
Import Qz192 Qz1f Qz12c Qz9c Qz171.
Import asm.
Import Qz193 Qz13a Qz9d Qz129.
Import Qz194 Qz8b.
Import Qz195.
Import Qz197.
Import Qz1a7.
Import Qz196 Qz1e Qzf6 Qz70 Qz6f Qzeb Qzbf.
Import Qz1a8 Qz1d0 Qz1a9.
Import Qz752.
Import Qz753 Qz385 Qz756 Qz711.


Import Qz757 Qz758 Qz75b Qz75c Qz530.
Import Qz760 Qz75d Qz76d Qz76c Qz769.
Import Qz770.
Fixpoint check_rollback_run (passes depth:nat)(m:repair_memory)tab (saved:word 64):bool:=
if w2n(load_table m tab 24)<=? w2n saved then true else
match passes with O=>false | S remaining=>check_table_leaves depth m tab
(fun leaf=>check_rollback_run remaining depth(selected_delete m tab leaf)tab saved) end.
Lemma enabled_count {F}(s:state 64 F) tab saved v:
has_word s(strlit "t")tab ->has_word s(strlit "n")saved ->
eval s truncate_guard=Some(ValWord v) ->v<>n2w 0 ->
(w2n(load_table(memory s)tab 24)<=?w2n saved)=false.
Proof.
intros T N G NZ;destruct(truncate_guard_fields s v G NZ) as(tab' & n' & current & T' & N' & Dom & Cell & Above).
unfold has_word in T',N';rewrite T in T';rewrite N in N';injection T' as <-;injection N' as <-.
unfold load_table;unfold gas_cell in Cell;rewrite Cell;apply N.leb_gt;exact Above.
Qed.
Lemma checked_run_backedge {F}(s u finish:state 64 F) tab saved depth n r:
mapped s ->has_word s(strlit "t")tab ->has_word s(strlit "n")saved ->enters_loop truncate_guard s=true ->
evaluate(truncate_body,dec_clock s)=(None,u) ->evaluate(truncate_loop,s)=(r,finish) ->r<>Some TimeOut ->
check_table_leaves depth(memory s)tab(fun leaf=>check_rollback_run n depth(selected_delete(memory s)tab leaf)tab saved)=true ->
has_word u(strlit "t")tab /\has_word u(strlit "n")saved /\ check_rollback_run n depth(memory u)tab saved=true.
Proof.
intros M T N On Body Loop Done Checked.
destruct(actual_reached_deletion truncate_body (dec_clock s) (dec_clock s) u (reached_root _ _) (proj1 M) Body) as(Loc & rv & Call & Fail).
assert(One:rv=ValWord(n2w 1)).
{ destruct(decide(rv=ValWord(n2w 1))) as[E|E];[exact E|exfalso];specialize(Fail E).
apply(terminating_while_changes_state truncate_guard truncate_body s u finish None r On Body eq_refl Loop Done).
rewrite Fail;destruct s;reflexivity. }
subst rv;destruct Call as(args & ls & sh & entry & last & RS & C & Fr & _ & Del & End & Arg).
pose proof(f_equal (@memory 64 F) Fr) as Me;change(memory entry=memory s) in Me.
pose proof(f_equal (@code 64 F) Fr) as Ce;change(code entry=code s) in Ce.
destruct(selected_lookup_memory entry last tab (eq_trans Ce(proj1 M))(Arg tab T) Del) as(findst & z & leaf & Tf & Ff & NZ & Lookup & Result).
pose proof(f_equal (@memory 64 F) Ff:memory findst=memory entry) as Mf.
rewrite <-Me,<-Mf in Checked;destruct(checked_table_lookup _ _ _ _ depth _ Tf Checked Lookup) as(i & Val & Good);injection Val as <-.
destruct Good as[Z|Paid];[contradiction|];rewrite Mf in Paid;rewrite <-Result in Paid.
pose proof(f_equal (@memory 64 F) End) as Out;change(memory u=memory last) in Out.
split;[unfold has_word;rewrite Loc;exact T|split;[unfold has_word;rewrite Loc;exact N|rewrite Out;exact Paid]].
Qed.
Theorem replayed_truncate_cost {F}(s t:state 64 F)tab saved passes depth r k:
mapped s ->has_word s(strlit "t")tab ->has_word s(strlit "n")saved ->check_rollback_run passes depth(memory s)tab saved=true ->
evaluate(truncate_loop,s)=(r,t) ->r<>Some TimeOut ->source_work statement_steps truncate_loop s=Some k ->
k<=truncate_cost(N.of_nat passes).
Proof.
intros M T N Check Run Done Work;unfold truncate_cost.
eapply(ranked_fine_work statement_steps truncate_guard truncate_body
(fun st j=>mapped st /\has_word st(strlit "t")tab /\has_word st(strlit "n")saved /\evaluate(truncate_loop,st)=(r,t) /\
exists n,j=N.of_nat n /\check_rollback_run n depth(memory st)tab saved=true) 5268402250320);
[|exact(conj M(conj T(conj N(conj Run(ex_intro _ passes(conj eq_refl Check))))))|exact Run|exact Done|exact Work].
intros st j v res u (Map & Tb & Sv & Loop & n & -> & Check0) G NZ Tick Body OK.
pose proof(enabled_count st tab saved v Tb Sv G NZ) as Enabled;destruct n as[|n];cbn [check_rollback_run] in Check0;rewrite Enabled in Check0;try discriminate.
split;[intros h H;exact(deletion_pass_bound (dec_clock st) res u h Map Body OK H)|].
destruct res as[exit|];[destruct exit;try lia;exfalso;eapply truncate_never_continues;exact Body|].
assert(Zero:(clock st=?0)=false) by(apply N.eqb_neq;lia).
assert(Take:negb(bool_decide(v=n2w 0))=true) by(destruct(bool_decide(v=n2w 0)) eqn:X;[apply bool_decide_spec in X;contradiction|reflexivity]).
assert(On:enters_loop truncate_guard st=true) by(unfold enters_loop;rewrite G;cbn [ValWord];rewrite Take,Zero;reflexivity).
destruct(checked_run_backedge st u t tab saved depth n r Map Tb Sv On Body Loop Done Check0) as(Tu & Nu & Ch).
exists(N.of_nat n);split;[lia|split;[exact(mapped_preserved _ _ _ _ Body Map)|split;[exact Tu|split;[exact Nu|split;[|exists n;auto]]]]].
change(evaluate(While truncate_guard truncate_body,st)=(r,t)) in Loop;rewrite evaluate_eqn in Loop;cbn [evaluate_body] in Loop;
rewrite G in Loop;cbn [ValWord] in Loop;rewrite Take,Zero,fix_clock_evaluate,Body in Loop;exact Loop.
Qed.
End Qz771.

Module Qz772.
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
Open Scope N_scope.
Local Opaque guest_table evaluate.
Import Qz192 Qz1f Qz12c Qz9c Qz171.
Import asm.
Import Qz193 Qz13a Qz9d Qz129.
Import Qz194 Qz8b.
Import Qz195.
Import Qz7a Qz196 Qz197 Qzf6 Qz116 Qz6f Qz70.
Import Qz198 Qz52e Qz534.
Import Qz52a Qz76e Qz760.
Import Qz1e Qzeb Qz76f Qz770 Qz771 Qz769 Qz76c Qz1a8.
Fixpoint lookup_max (depth:nat)(m:repair_memory) nodes bits(visit:word 64->option nat)i:option nat:=
if bool_decide(i=n2w 0) then Some O else
if bool_decide(lookup_word m nodes i 24=bits) then visit i else
match depth with O=>None | S d=>
match lookup_max d m nodes bits visit(lookup_word m nodes i 8), lookup_max d m nodes bits visit(lookup_word m nodes i 16) with
|Some lo,Some hi=>Some(Nat.max lo hi) |_,_=>None end end.
Lemma lookup_max_sound depth m nodes bits visit accept:
forall i n budget,(forall leaf k,visit leaf=Some k ->(k<=budget)%nat ->accept leaf=true) ->
lookup_max depth m nodes bits visit i=Some n ->(n<=budget)%nat ->check_lookup_tree depth m nodes bits accept i=true.
Proof.
induction depth as[|d IH];intros i n budget Good Run Le;cbn [lookup_max] in Run;cbn [check_lookup_tree];
destruct(bool_decide(i=n2w 0));[reflexivity| |reflexivity|];destruct(bool_decide(lookup_word m nodes i 24=bits));try exact(Good i n Run Le);try discriminate Run.
destruct(lookup_max d m nodes bits visit(lookup_word m nodes i 8)) as[a|] eqn:A;[|discriminate Run].
destruct(lookup_max d m nodes bits visit(lookup_word m nodes i 16)) as[b|] eqn:B;[|discriminate Run].
injection Run as <-;apply Bool.andb_true_iff;split;[eapply IH;[exact Good|exact A|lia]|eapply IH;[exact Good|exact B|lia]].
Qed.
Fixpoint rollback_pass_bound (fuel depth:nat)(m:repair_memory)tab (saved:word 64):option nat:=
if w2n(load_table m tab 24)<=?w2n saved then Some O else
match fuel with O=>None |S remaining=>
option_map S(lookup_max depth m(load_table m tab 40)((load_table m tab 0)*n2w 8)%w
(fun leaf=>rollback_pass_bound remaining depth(selected_delete m tab leaf)tab saved)(load_table m tab 56)) end.
Lemma pass_bound_checked fuel depth:
forall m tab saved n budget,rollback_pass_bound fuel depth m tab saved=Some n ->(n<=budget)%nat ->
check_rollback_run budget depth m tab saved=true.
Proof.
induction fuel as[|fuel IH];intros m tab saved n budget Run Le;cbn [rollback_pass_bound] in Run;
destruct budget as[|budget];cbn [check_rollback_run];destruct(w2n(load_table m tab 24)<=?w2n saved);try reflexivity;try discriminate Run.
all:destruct(lookup_max depth m _ _ _ _) as[res|] eqn:Res;try discriminate Run;injection Run as <-;try lia.
unfold check_table_leaves;eapply(lookup_max_sound depth m _ _ _ _ _ res budget);[|exact Res|lia].
intros leaf k Recur K;exact(IH _ _ _ _ _ Recur K).
Qed.
End Qz772.

Module Qz773.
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
Section Observed.
Variable observer:prog 64->bool.
Hypothesis Excluded:forallb(excluded_entry observer arena_family)(functions guestAst)=true.
Context {F:Type}(root:prog 64)(start:state 64 F)(lower:N).
Hypothesis Code:code start=guest_table.
Hypothesis Base:base_addr start=n2w sourceBase.
Hypothesis Releases:releases_from root start lower.
Let Valid p (s:state 64 F):=directly_safe p /\(lower<=clock s ->guest_arenas s).
Let Closed p:=excludes_site observer arena_family p=true.


End Observed.
Definition frame_observer(p:prog 64):=match p with While (Cmp _ (Var Local k) _) _=>bool_decide(k=strlit "go")|_=>false end.
Example frame_loop_observed:frame_observer frame_loop=true. Proof. reflexivity. Qed.
Example frame_observer_writers:forallb(excluded_entry frame_observer arena_family)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Example init_excludes_frame:forallb(excluded_entry frame_observer init_only)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Local Opaque guestAst guest_table evaluate.
End Qz773.

Module Qz774.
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
Import Qz2dc Qz12c Qz18e Qz2e4.
Import Qz352 Qz760 Qz769.
Definition active_pointer {F}(s:state 64 F) key:option(word 64):=
match FLOOKUP(globals s)key with Some(Val(Word w))=>Some w|_=>None end.
Fixpoint read_frames (depth:nat)(m:repair_memory)(ev rec:word 64):option(list(word 64*word 64)):=
match depth with O=>None |S rest=>
if bool_decide(load_table m rec 16=n2w 0) then Some[(ev,rec)] else
option_map(cons(ev,rec))(read_frames rest m (theWord(m rec))(load_table m rec 8)) end.
Lemma read_frames_sound {F} depth(s:state 64 F) ev rec fs:
read_frames depth(memory s)ev rec=Some fs ->spill_chain s ev rec fs.
Proof.
revert ev rec fs;induction depth as[|depth IH];intros ev rec fs Run;cbn [read_frames] in Run;[discriminate Run|].
destruct(bool_decide(load_table(memory s)rec 16=n2w 0)) eqn:Root.
- injection Run as <-;constructor;apply bool_decide_spec in Root;unfold gas_cell;rewrite(loaded_word(memory s)(rec+n2w 16)%w);f_equal;exact Root.
- destruct(read_frames depth(memory s)(theWord(memory s rec))(load_table(memory s)rec 8)) as[tail|] eqn:Next;[|discriminate Run].
injection Run as <-;eapply(spill_child _ ev rec _ _ (load_table(memory s)rec 16)(load_table(memory s)rec 40)).
+ intro E;assert(Same:bool_decide(load_table(memory s)rec 16=n2w 0)=true) by(apply bool_decide_spec;exact E);congruence.
+ repeat split;apply loaded_word.
+ exact(IH _ _ _ Next).
Qed.
Lemma read_frames_complete {F}(s:state 64 F) ev rec fs:
spill_chain s ev rec fs ->forall depth,(length fs<=depth)%nat ->read_frames depth(memory s)ev rec=Some fs.
Proof.
intro Chain;induction Chain as[ev rec K|ev rec parent prev kind msg tail NZ Link Sub IH];intros depth Enough;
destruct depth as[|depth];cbn [List.length] in Enough;try lia;cbn [read_frames].
- unfold load_table,gas_cell in *;rewrite K;reflexivity.
- destruct Link as(P & R & K & M);unfold load_table,gas_cell in *;rewrite P,R,K;cbn [theWord].
destruct(bool_decide(kind=n2w 0)) eqn:Zero;[apply bool_decide_spec in Zero;contradiction|].
rewrite(IH depth ltac:(lia));reflexivity.
Qed.
Definition metered_weight(m:repair_memory)(f:word 64*word 64):=
w2n(load_table m(fst f)64)+w2n(load_table m(fst f)192)+1+
(if ((w2n(load_table m(snd f)32)=?0) &&negb(w2n(load_table m(fst f)104)=?0)) then 1 else 0).
Definition meter_value(m:repair_memory)fs:=List.fold_right(fun f n=>metered_weight m f+n) 0 fs.
Lemma measured_cell {F}(s:state 64 F)p off:w2n(load_table(memory s)p off)=cell_nat s p off.
Proof. unfold load_table,cell_nat,gas_cell;destruct(memory s _);reflexivity. Qed.
Lemma metered_value_eq {F}(s:state 64 F) fs:meter_value(memory s)fs=chain_weight s fs.
Proof. induction fs as[|f fs IH];[reflexivity|].
change(metered_weight(memory s) f+meter_value(memory s)fs=frame_weight s f+chain_weight s fs).
unfold metered_weight,frame_weight,runnable_bit;rewrite !measured_cell,IH;reflexivity. Qed.
Definition reflected_potential {F} depth(s:state 64 F):=
match active_pointer s(strlit "ev"),active_pointer s(strlit "cur_cont") with
|Some ev,Some rec=>option_map(meter_value(memory s))(read_frames depth(memory s)ev rec)|_,_=>None end.
Theorem reflected_potential_exact {F}(s:state 64 F)n:
gas_potential s n <->exists depth,reflected_potential depth s=Some n.
Proof.
split.
- intros(ev & rec & fs & E & R & Chain & ->);exists(length fs);unfold reflected_potential,active_pointer;rewrite E,R;cbn [ValWord].
rewrite(read_frames_complete _ _ _ _ Chain _ (Nat.le_refl _));cbn [option_map];rewrite metered_value_eq;reflexivity.
- intros(d & Run);unfold reflected_potential,active_pointer in Run.
destruct(FLOOKUP(globals s)(strlit "ev")) as[[[ev]| | ]|] eqn:E;try discriminate Run;
destruct(FLOOKUP(globals s)(strlit "cur_cont")) as[[[rec]| | ]|] eqn:R;try discriminate Run;
destruct(read_frames d(memory s)ev rec) as[fs|] eqn:Trace;try discriminate Run.
injection Run as <-;exists ev,rec,fs;split;[exact E|split;[exact R|split;[exact(read_frames_sound _ _ _ _ _ Trace)|apply metered_value_eq]]].
Qed.
End Qz774.

Module Qz775.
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
Import Qz774 Qz769 Qz352 Qz36b Qz2e6 Qz4c7 Qz357 Qz4fe Qz136 Qz2ce Qz36a Qz6e7.
Import alignment.
Import Parameters.
Definition check_chain_cells fs (test:word 64->bool):=List.forallb(fun f:word 64*word 64=>
List.forallb(fun off=>test(fst f+n2w off)%w)gas_offsets &&List.forallb(fun off=>test(snd f+n2w off)%w)record_offsets)fs.
Lemma chain_cells_exact fs test:check_chain_cells fs test=true <->chain_footprint fs(fun a=>test a=true).
Proof.
unfold check_chain_cells,chain_footprint,frame_footprint,protected_offsets;rewrite List.forallb_forall;split;intros H f In;specialize(H f In).
- apply Bool.andb_true_iff in H as[L R];split;intros off In';[exact(proj1(List.forallb_forall _ _) L off In')|exact(proj1(List.forallb_forall _ _) R off In')].
- apply Bool.andb_true_iff;destruct H as[L R];split;apply List.forallb_forall;assumption.
Qed.
Definition located_frame_check (ev rec:word 64) tail:=
let below:=w2n rec+104 in
(scratchStart<=?w2n ev) && (w2n ev+280<=?scratchEnd) &&aligned 3 ev &&(below<=?w2n ev) &&
check_chain_cells tail(fun a=>((w2n a<?w2n ev)||(w2n ev+280<=?w2n a)) && (below<=?w2n a)).
Lemma located_frame_exact ev rec tail:located_frame_check ev rec tail=true <->separated_records ev rec tail.
Proof.
unfold located_frame_check,separated_records,frame_record,outside_live_frame;rewrite !Bool.andb_true_iff,!N.leb_le,chain_cells_exact.
unfold chain_footprint,frame_footprint,protected_offsets;setoid_rewrite Bool.andb_true_iff;setoid_rewrite Bool.orb_true_iff;
setoid_rewrite N.ltb_lt;setoid_rewrite N.leb_le;tauto.
Qed.
Definition stack_region_check ev rec tail (base:word 64) cap:=
(w2n base+32*cap<?dimword 64) &&check_chain_cells((ev,rec)::tail)(fun a=> (w2n a<?w2n base)||(w2n base+32*cap<=?w2n a)).
Lemma stack_region_exact ev rec tail base cap:stack_region_check ev rec tail base cap=true <->operand_region ev rec tail base cap.
Proof.
unfold stack_region_check,operand_region,outside_interval;rewrite Bool.andb_true_iff,N.ltb_lt,chain_cells_exact;
unfold chain_footprint,frame_footprint,protected_offsets;setoid_rewrite Bool.orb_true_iff;setoid_rewrite N.ltb_lt;setoid_rewrite N.leb_le;reflexivity.
Qed.
Definition stack_check(m:Qz760.repair_memory) (scratch:word 64) ev rec tail:=
let base:=load_table m ev 8 in let sp:=load_table m ev 16 in let cap:=w2n(load_table m ev 232) in
stack_region_check ev rec tail base cap &&(w2n sp<=?cap)&&(0<?cap)&&(cap<=?1024)&&(w2n scratch<=?w2n rec).
Lemma stack_check_sound {F}(s:state 64 F) ev rec tail hp fp scratch:
arena_pointers s hp fp scratch ->ordered_arenas hp fp scratch ->stack_check(memory s)scratch ev rec tail=true ->operand_layout s ev rec tail.
Proof.
intros(_ & Fp & Sp) (_ & _ & _ & Order & _) H;unfold stack_check in H;rewrite !Bool.andb_true_iff,!N.leb_le,N.ltb_lt,stack_region_exact in H.
exists(load_table(memory s)ev 8),(load_table(memory s)ev 16),(load_table(memory s)ev 232).
destruct H as((((R & Bound) & Pos) & Cap) & Place);split;[exact R|split;[apply loaded_word|split;[apply loaded_word|split;[apply loaded_word|split;[exact Bound|split;[lia|]]]]]].
exists fp,scratch;auto.
Qed.
End Qz775.

Module Qz776.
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
Definition rollback_function_quote n:=8+truncate_cost(N.of_nat n).
Theorem replayed_rollback_function {F}(s t:state 64 F)tab saved depth r k n:
mapped s ->has_word s(strlit "t")tab ->has_word s(strlit "n")saved ->
check_rollback_run n depth(memory s)tab saved=true ->
evaluate(function_body guestFn_htab_truncate,s)=(r,t) ->r<>Some TimeOut ->
source_work statement_steps (function_body guestFn_htab_truncate)s=Some k ->k<=rollback_function_quote n.
Proof.
intros M T N Calc Run Done Work.
change(evaluate(Dec(strlit "stride") One(table_arg 8)(Seq truncate_loop(panLang.Return(panLang.Const(n2w 0)))),s)=(r,t)) in Run.
assert(A:forall v,eval s(table_arg 8)=Some v ->forall u o h,
evaluate(Seq truncate_loop(panLang.Return(panLang.Const(n2w 0))),set_var(strlit "stride") v s)=(o,u) -> o<>Some TimeOut ->
source_work statement_steps (Seq truncate_loop(panLang.Return(panLang.Const(n2w 0))))(set_var(strlit "stride")v s)=Some h ->
h<=1+truncate_cost(N.of_nat n)+(1+operand_steps (panLang.Const(n2w 0):exp 64))).
{ intros v V u o h;apply fine_then_return;intros exit last j;apply(replayed_truncate_cost (set_var(strlit "stride")v s)last tab saved n depth exit j M);
[apply bind_other;[discriminate|exact T]|apply bind_other;[discriminate|exact N]|exact Calc]. }
pose proof(fine_decl_at _ _ _ _ s t r k _ A Run Done Work) as Bound.
change(k<=5+(1+truncate_cost(N.of_nat n)+2)) in Bound;unfold rollback_function_quote;lia.
Qed.
Theorem computed_rollback_function {F}(s t:state 64 F)tab saved fuel depth r k n:
mapped s ->has_word s(strlit "t")tab ->has_word s(strlit "n")saved ->
rollback_pass_bound fuel depth(memory s)tab saved=Some n ->
evaluate(function_body guestFn_htab_truncate,s)=(r,t) ->r<>Some TimeOut ->
source_work statement_steps (function_body guestFn_htab_truncate)s=Some k ->k<=rollback_function_quote n.
Proof. intros M T N Calc;apply(replayed_rollback_function s t tab saved depth r k n M T N).
exact(pass_bound_checked _ _ _ _ _ _ _ Calc (Nat.le_refl _)). Qed.
End Qz776.

Module Qz777.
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
Definition frame_inputs {F}(s:state 64 F) depth ev rec tail:=
active_pointer s(strlit "ev")=Some ev /\active_pointer s(strlit "cur_cont")=Some rec /\
read_frames depth(memory s)ev rec=Some((ev,rec)::tail).
Lemma current_inputs {F}(s:state 64 F) ev rec tail:
current_chain s ev rec tail ->exists d,frame_inputs s d ev rec tail.
Proof.
intros(E & R & Chain);exists(length((ev,rec)::tail));unfold frame_inputs,active_pointer;rewrite E,R;split;[reflexivity|split;[reflexivity|]].
exact(read_frames_complete _ _ _ _ Chain _ (Nat.le_refl _)).
Qed.




Definition gas_drop_check {F} depth(s:state 64 F)n:=match reflected_potential depth s with Some m=>m<?n|None=>false end.
End Qz777.

Module Qz778.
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
Import Qz6fa Qz701 Qz3de Qz15 Qz3e2.
Import alist.
Definition marks_buffer (p:prog 64):=match p with
|DecCall k _ f [Op asm.Add[Var Local a;Var Local b]] _=> bool_decide(k=strlit "buf") && bool_decide(f=strlit "alloc") &&
bool_decide(a=strlit "hl") && bool_decide(b=strlit "payload")
|_=>false end.
Definition measures_header k f (args:list(exp 64)):=bool_decide(k=strlit "hl") && bool_decide(f=strlit "rlp_list_header_len") &&
same_args args [Var Local(strlit "payload")].
Fixpoint check_header fresh (p:prog 64):bool:=
(if marks_buffer p then fresh else true) &&
match p with
| Seq a b|If _ a b=>check_header false a && check_header false b
| While _ b|Dec _ _ _ b=>check_header false b
| DecCall k _ f args b=>check_header(measures_header k f args)b
| Call(Some(_,Some(_,(_,h)))) _ _=>check_header false h
| _=>true end.






Local Opaque guest_table.
End Qz778.

Module Qz779.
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
Import Qz6fa Qz701 Qz3de Qz15 Qz3e2.
Import alist.
Import Qz778 Qz1dd.
Local Opaque guest_table.








Definition payload_room {F} root (start:state 64 F):=forall s,reached root start fill_buffer s ->mapped s ->
forall n,has_word s(strlit "payload")n ->w2n n+9<dimword 64.
End Qz779.

Module Qz77a.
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
Import Qz6fa Qz701 Qz3de Qz15 Qz3e2.
Import alist.
Import Qz778 Qz1dd.
Local Opaque guest_table.
Import Qz779.
Import Qz1d1.
Fixpoint has_buffer (p:prog 64):bool:=marks_buffer p ||
match p with
|Dec _ _ _ b|DecCall _ _ _ _ b|While _ b|Call(Some(_,Some(_,(_,b)))) _ _=>has_buffer b
|Seq a b|If _ a b=>has_buffer a || has_buffer b
|_=>false end.
Fixpoint buffer_spine (p:prog 64):bool:=match p with
|Dec _ _ _ b=>buffer_spine b
|DecCall _ _ _ _ b=>(negb(marks_buffer p) || negb(has_buffer b)) && buffer_spine b
|Seq a b=>negb(has_buffer a) && buffer_spine b
|If _ a b=>negb(has_buffer a || has_buffer b)
|While _ b|Call(Some(_,Some(_,(_,b)))) _ _=>negb(has_buffer b)
|_=>true end.
Definition checked_spine_entry(d:funname*(list(varname*shape)*(prog 64*shape))):=
let p:=fst(snd(snd d)) in (negb(has_buffer p) || bool_decide(fst d=strlit "_node_rlp_finish")) && buffer_spine p.
Example guest_buffer_spines:forallb checked_spine_entry(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Local Transparent guest_table.
Lemma all_spines f ps b rt:FLOOKUP guest_table f=Some(ps,(b,rt)) ->
(negb(has_buffer b)||bool_decide(f=strlit "_node_rlp_finish")) && buffer_spine b=true.
Proof.
change(FLOOKUP(FUPDATE_LIST FEMPTY(functions guestAst)) f=Some(ps,(b,rt)) ->(negb(has_buffer b)||bool_decide(f=strlit "_node_rlp_finish")) && buffer_spine b=true).
rewrite FLOOKUP_FUPDATE_LIST;destruct(ALOOKUP _ _) as [v|] eqn:L;[|discriminate].
intros [= ->];apply ALOOKUP_In in L;apply List.in_rev in L;pose proof guest_buffer_spines as T.
rewrite forallb_forall in T;exact(T _ L).
Qed.
Lemma buffer_path_contains {F} (u:state 64 F) p s:caller_path marks_buffer fill_buffer u p s ->has_buffer p=true.
Proof.
induction 1;[reflexivity| | |];cbn [has_buffer];rewrite H;cbn;try assumption.
apply Bool.orb_true_iff;right;assumption.
Qed.
Definition buffer_path_post {F} (post:state 64 F->Prop) p s:=forall u,caller_path marks_buffer fill_buffer u p s ->post u.
Lemma clean_buffer_post {F} (post:state 64 F->Prop) p s:has_buffer p=false ->buffer_path_post post p s.
Proof. intros Missing u P;pose proof(buffer_path_contains u p s P);congruence. Qed.
Lemma clean_buffer_spine p:has_buffer p=false ->buffer_spine p=true.
Proof.
induction p;cbn [has_buffer buffer_spine];try reflexivity;
repeat match goal with |-context[match ?o with _=>_ end]=>destruct o as [o|] || destruct o end;
intros H;repeat rewrite Bool.orb_false_iff in H;intuition;repeat match goal with H:?x=false |-context[?x]=>rewrite H end;
cbn;auto.
Qed.
End Qz77a.

Module Qz77b.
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
Import Qz6fa Qz701 Qz3de Qz15 Qz3e2.
Import alist.
Import Qz778 Qz1dd.
Local Opaque guest_table.
Import Qz779.
Import Qz1d1.
Import Qz77a Qz73d.
Local Opaque guest_table.
Section Transfers.
Context {F:Type} (post:state 64 F->Prop) (start:state 64 F).
Hypothesis finish:forall st,reached Qz15.entry_call start (function_body guestFn__node_rlp_finish) st ->
buffer_path_post post (function_body guestFn__node_rlp_finish) st.
Definition spine_fact p s:=buffer_spine p=true /\buffer_path_post post p s.
Lemma off_spine p s:has_buffer p=false ->spine_fact p s.
Proof. intro H;exact(conj(clean_buffer_spine p H)(clean_buffer_post post p s H)). Qed.
Lemma enter_spine s f args b ls rt:code s=guest_table ->Qz1d0.entry_call s f args b ls rt ->
reached Qz15.entry_call start b(set_locals ls(dec_clock s)) ->spine_fact b(set_locals ls(dec_clock s)).
Proof.
intros C (vs & _ & L & _) R;unfold lookup_code in L;rewrite C in L.
destruct(FLOOKUP guest_table f) as [[ps [p sh]]|] eqn:D;[|discriminate L].
destruct(_ && _)%bool in L;[injection L as <- _ _|discriminate L];destruct(proj1(andb_true_iff _ _)(all_spines _ _ _ _ D)) as [Name Sp].
split;[exact Sp|destruct(has_buffer p) eqn:Has;[|exact(clean_buffer_post post _ _ Has)]].
cbn in Name;apply bool_decide_spec in Name;subst f;rewrite finish_callee_decl in D;injection D as _ <- _;apply finish,R.
Qed.
Theorem every_spine_post p s:code start=guest_table ->reached Qz15.entry_call start p s ->spine_fact p s.
Proof.
intros C R;induction R.
- apply off_spine;reflexivity.
- destruct IHR as [Sp Post];pose proof(path_code _ _ C _ _ R) as Code;destruct H;cbn [buffer_spine] in Sp.
+ split;[exact Sp|intros dest Path;apply(Post dest);eapply after_dec;[reflexivity|exact H|exact H0|exact Path]].
+ apply andb_true_iff in Sp as [No _];apply off_spine,Bool.negb_true_iff,No.
+ apply andb_true_iff in Sp as [_ S];split;[exact S|intros dest Path;apply(Post dest);eapply after_seq;[reflexivity|exact H|exact Path]].
+ apply Bool.negb_true_iff in Sp;apply Bool.orb_false_iff in Sp as [A B];destruct(negb _);apply off_spine;assumption.
+ eapply enter_spine;[exact Code|exact H|eapply reached_child;[exact R|eapply called_run;eassumption]].
+ eapply enter_spine;[exact Code|exact H|eapply reached_child;[exact R|eapply bound_run;eassumption]].
+ apply off_spine,Bool.negb_true_iff,Sp.
+ apply off_spine;cbn [has_buffer marks_buffer];apply Bool.negb_true_iff,Sp.
+ apply off_spine,Bool.negb_true_iff,Sp.
+ apply andb_true_iff in Sp as [Safe S];destruct(marks_buffer(DecCall key sh f args q)) eqn:Marked.
* cbn in Safe;apply off_spine,Bool.negb_true_iff,Safe.
* split;[exact S|intros dest Path;apply(Post dest);eapply after_bind;eassumption].
Qed.


End Transfers.
End Qz77b.

Module Qz77c.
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
Import Qz3df Qz3d6 Qza1.
Import Qz3e1 Qz3e2.
Import Qz3e3 Qz3f2 Qz2c0.
Import Qz778 Qz1dd Qz77b Qz77a Qz1d1.
Definition buffer_suffix {F} (dest:state 64 F):=caller_path marks_buffer fill_buffer dest.




Lemma header_payload {F} (dest s:state 64 F):buffer_suffix dest prepend_header s ->
FLOOKUP(locals dest)payload_key=FLOOKUP(locals s)payload_key.
Proof.
intro Path;inversion Path;subst.
match goal with H:caller_path _ _ _ fill_buffer _|-_=>inversion H;subst end.
- cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
- congruence || discriminate.
Qed.
End Qz77c.

Module Qz77d.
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
Import Qz3df Qz3d6 Qza1.
Import Qz3e1 Qz3e2.
Import Qz3e3 Qz3f2 Qz2c0.
Import Qz778 Qz1dd Qz77b Qz77a Qz1d1.
Import Qz77c Qz3e0 Qz3e7 Qz3e5.



Definition read_size_word {F}(s:state 64 F)(e:exp 64):option(word 64):=
match eval s e with Some(panSem.Val(panSem.Word w))=>Some w|_=>None end.


Lemma read_size_at {F}(s:state 64 F) e w:eval s e=Some(ValWord w) ->read_size_word s e=Some w.
Proof. intro E;unfold read_size_word;rewrite E;reflexivity. Qed.
End Qz77d.

Module Qz77e.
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
Import Qz3df Qz3d6 Qza1.
Import Qz3e1 Qz3e2.
Import Qz3e3 Qz3f2 Qz2c0.
Import Qz778 Qz1dd Qz77b Qz77a Qz1d1.
Import Qz77c.
Fixpoint finish_prefix_payload {F}(p:prog 64)(s:state 64 F):option(panSem.v 64):=
match p with
|Dec k _ e tail=>match eval s e with Some v=>finish_prefix_payload tail(set_var k v s)|None=>None end
|Seq first tail=>match evaluate(first,s) with (None,u)=>finish_prefix_payload tail u|_=>None end
|DecCall _ _ _ _ _=>FLOOKUP(locals s)payload_key
|_=>None end.
End Qz77e.

Module Qz77f.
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
Definition running_state_root_quote:=full_root_calc running_set_price unit_root_price from_witness_work.
Definition running_state_root:=Eval vm_compute in match running_state_root_quote with Some n=>n|None=>0 end.
Lemma running_state_root_checked:running_state_root_quote=Some running_state_root.
Proof. vm_compute;reflexivity. Qed.










Local Opaque sorted_bal_price capped_word_price unit_state_root counted_access_price full_root_calc transaction_cost incorporation_work capped_message_price.
End Qz77f.
