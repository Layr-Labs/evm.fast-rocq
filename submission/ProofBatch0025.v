From Candidate Require Import ProofBatch0000 ProofBatch0003 ProofBatch0012 ProofBatch0023 ProofBatch0024 ProofBatch0002 ProofBatch0013 ProofBatch0021 ProofBatch0006 ProofBatch0018 ProofBatch0004 ProofBatch0014 ProofBatch0001 ProofBatch0009 ProofBatch0005 ProofBatch0007 ProofBatch0010 ProofBatch0008 ProofBatch0020 ProofBatch0019.
From Galette Require Base Classical.
From Galette.HOL.src.finite_maps Require finite_map alist.
From Galette.HOL.src.string Require string.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.cakeml.pancake Require panLang.
From Galette.cakeml.pancake.semantics Require panSem panProps.
From InitE.Guest Require Ast GasLimit.
From Galette.HOL.src.n_bit Require words alignment.
From Galette.HOL.src.list.src.list Require extra.
From Galette.HOL.src.coretypes Require option.
From Galette.cakeml.compiler.encoders.asm Require asm.
From Galette.HOL.src.n_bit.words Require lemmas.
From Galette.cakeml.pancake.proofs Require pan_globalsProof.
From InitE.InitE Require Parameters SourceSemantics.
From Galette.cakeml.compiler.backend Require wordLang.
From Galette.cakeml.semantics Require ast.

Module Qz320.
Import Base Classical.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qz5 Qz3 Qz7e Qz19d Qz2f4 Qz31f.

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
End Qz320.

Module Qz321.
Import Base Classical.
Import words.
Import finite_map.
Import panLang.
Import panSem panProps.
Import Qz191 Qz7e Qz51.
Open Scope N_scope.
Local Opaque evaluate.
Lemma caller_path_exit_memory {F} mark target (u:state 64 F) p s:
caller_path mark target u p s ->forall r last,evaluate(target,u)=(r,last) ->
exists t,evaluate(p,s)=(r,t) /\memory_globals t=memory_globals last.
Proof.
induction 1;intros result last End.
- eauto.
- destruct(IHcaller_path _ _ End) as (t & Tail & Mem).
rewrite evaluate_eqn;cbn [evaluate_body];rewrite H0;destruct(bool_decide _) eqn:S;
[unfold set_var,upd_locals in Tail;rewrite Tail;eexists;split;[reflexivity|exact Mem]|match type of S with bool_decide ?P=false=>assert(Q:bool_decide P=true) by (apply bool_decide_spec;congruence);congruence end].
- destruct(IHcaller_path _ _ End) as (t & Tail & Mem).
rewrite evaluate_eqn;cbn [evaluate_body];rewrite fix_clock_evaluate,H0,Tail;eauto.
- destruct(IHcaller_path _ _ End) as (t & Tail & Mem).
destruct H0 as (vs & Args & Look & Cl).
rewrite evaluate_eqn;cbn [evaluate_body];rewrite Args,Look.
destruct(clock s=?0) eqn:C;[apply N.eqb_eq in C;contradiction|];rewrite fix_clock_evaluate,H1.
destruct(_ && _)%bool eqn:Shapes.
+ lazymatch goal with |- context[evaluate(q,?st)] =>change(evaluate(q,st)=(result,t)) in Tail end;rewrite Tail;eexists;split;[reflexivity|exact Mem].
+ apply Bool.andb_false_iff in Shapes;destruct Shapes as [Bad|Bad];match type of Bad with bool_decide ?P=false=>assert(Q:bool_decide P=true) by (apply bool_decide_spec;congruence);congruence end.
Qed.
End Qz321.

Module Qz322.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qz1a3 Qz2a3 Qz1bb Qz5 Qz3 Qzc Qz7b Qz7d Qzce Qzcf Qz17 Qz191 Qz248 Qz2a0 Qzb Qz10.
Open Scope N_scope.
Definition start_call:prog 64:=Call(Some(None,None))(strlit "frame_start")[].
Definition process_launch_tail:=Seq start_call driver_tail.
Example root_frame_launch_path:prefix_target(before_call "frame_start") [] prepared=Some process_launch_tail.
Proof. reflexivity. Qed.
Definition snapshot_prefix:=before_mark(before_call "frame_start") prepared.







Import panProps.
Import extra.
Import option.
Import Qz7e Qz19b Qz8c Qz1a2 Qz195 Qz11 Qz1c8.
Local Opaque guest_table evaluate source_work.









Import Qz321 Qz51.
End Qz322.

Module Qz323.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz7e Qz19d Qz1.
Open Scope N_scope.
Import Qz315.
Import Qz3e.
Import Qz316.
Import asm.
Inductive arena_kind:=ScratchMark|FrameMark.
Definition take_name a:=match a with ScratchMark=>strlit "scratch_mark"|FrameMark=>strlit "frame_mem_mark" end.
Definition restore_name a:=match a with ScratchMark=>strlit "scratch_release"|FrameMark=>strlit "frame_mem_release" end.
Definition mark_record_field a (key:mlstring) (off:word 64):=let n:=w2n off in
(bool_decide(key=strlit "out") && (n=?match a with ScratchMark=>80|FrameMark=>88 end)) ||
(bool_decide(key=strlit "rec") && (n=?match a with ScratchMark=>48|FrameMark=>56 end)) ||
(bool_decide(key=strlit "child") && (n=?match a with ScratchMark=>208|FrameMark=>224 end)).
Definition record_mark a (e:exp 64):=match e with
|panLang.Load One (Op Add [Var Local key;panLang.Const off])=>mark_record_field a key off|_=>false end.
Definition known_mark a (e:exp 64) names:=match e with
|Var Local k=>existsb(fun x=>bool_decide(x=k))names|_=>record_mark a e end.
Definition arena_release_args a f (args:list(exp 64)) names:=
if bool_decide(f=restore_name a) then match args with [e]=>known_mark a e names|_=>false end else true.
Definition slot_after_value a k e names:=if record_mark a e then k::names else erase_mark k names.
Definition slot_after_call a k f (args:list(exp 64)) names:=
if bool_decide(f=take_name a) then match args with []=>k::names|_=>erase_mark k names end else erase_mark k names.
Definition slot_destination k (d:option(varkind*varname)):=match d with Some(Local,x)=>negb(bool_decide(k=x))|_=>true end.
Fixpoint frame_slot k (p:prog 64):bool:=match p with
|Seq a b|If _ a b=>frame_slot k a &&frame_slot k b
|Dec _ _ _ q|DecCall _ _ _ _ q|While _ q=>frame_slot k q
|panLang.Call(Some(dst,Some(_, (x,h)))) _ _=>slot_destination k dst && negb(bool_decide(k=x)) && frame_slot k h
|_=>mark_preserved k p end.
Definition frame_survivors p (names:list mlstring):=filter(fun x=>frame_slot x p)names.
Definition forwards_mark a f:=match a with ScratchMark=>bool_decide(f=strlit "_decode_witness_node_mpt")|FrameMark=>false end.
Definition accepts_mark a f (args:list(exp 64)) names:=arena_release_args a f args names &&
if forwards_mark a f then match args with [_;_;_;e]=>known_mark a e names|_=>false end else true.
Fixpoint arena_sources a names (p:prog 64):bool:=match p with
|Seq l r=>arena_sources a names l &&arena_sources a(frame_survivors l names)r
|If _ l r=>arena_sources a names l &&arena_sources a names r
|While _ b=>arena_sources a(frame_survivors b names)b
|Dec k _ e b=>arena_sources a(slot_after_value a k e names)b
|DecCall k _ f args b=>accepts_mark a f args names &&arena_sources a(slot_after_call a k f args names)b
|panLang.Call(Some(_,Some(_, (k,b)))) f args=>accepts_mark a f args names &&arena_sources a(erase_mark k names)b
|panLang.Call _ f args=>accepts_mark a f args names
|_=>true end.
End Qz323.

Module Qz324.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz7e Qz19d Qz1.
Open Scope N_scope.
Import Qz315.
Import Qz3e.
Import Qz316.
Import asm.
Import Qz323.
Local Opaque evaluate.
Lemma slot_in_handler {F} k dst tag x h f args (s:state 64 F):
slot_destination k dst=true ->k<>x ->@keeps_slot F k h ->
forall res t,evaluate(panLang.Call(Some(dst,Some(tag,(x,h)))) f args,s)=(res,t) ->resumes res ->
FLOOKUP(locals t)k=FLOOKUP(locals s)k.
Proof.
intros Dest Other Keep res t R Ok;rewrite evaluate_eqn in R;cbn [evaluate_body] in R.
destruct(OPT_MMAP _ _);[|injection R as <- <-;contradiction];destruct(lookup_code _ _ _) as [[b [ls sh]]|];[|injection R as <- <-;contradiction].
destruct(clock s=?0);[injection R as <- <-;contradiction|];rewrite fix_clock_evaluate in R.
destruct(evaluate(b,_)) as [[v|] u];[destruct v|];try solve[injection R as <- <-;contradiction].
- destruct(negb _) in R;[injection R as <- <-;contradiction|];destruct dst as [[vk key]|];[|injection R as <- <-;reflexivity].
destruct(is_valid_value _ _ _ _) in R;injection R as <- <-;[|contradiction];destruct vk;[|reflexivity].
apply Bool.negb_true_iff in Dest;cbn [set_kvar set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _) as [E|N];[subst;rewrite(proj2(bool_decide_spec _) eq_refl) in Dest;discriminate|reflexivity].
- destruct(bool_decide _) in R;[|injection R as <- <-;contradiction].
destruct(FLOOKUP _ _) in R;[|injection R as <- <-;contradiction];destruct(_ && _)%bool in R;[|injection R as <- <-;contradiction].
rewrite(Keep _ _ _ R Ok);cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence.
Qed.
Lemma frame_slot_sound {F} key p:frame_slot key p=true ->@keeps_slot F key p.
Proof.
revert p;fix Rec 1;intro p;destruct p;intro Q;try solve[apply mark_preserved_sound;exact Q|apply while_keeps_slot,Rec,Q].
all:try lazymatch goal with |- keeps_slot _ (panLang.Call ?kind _ _)=>destruct kind as [[dst [[tag [binding handler]]|]]|];try solve[apply mark_preserved_sound;exact Q];
cbn [frame_slot] in Q;apply andb_true_iff in Q as [Pair H];apply andb_true_iff in Pair as [D N];
intros st t r E O;eapply(slot_in_handler key dst tag binding handler _ _ st);[exact D|apply Bool.negb_true_iff in N;intro Eq;apply(proj2(bool_decide_spec _)) in Eq;congruence|apply Rec;exact H|exact E|exact O] end.
all:intros st t r E ok;rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite ?fix_clock_evaluate in E.
- destruct (eval st e) as [val|];[|injection E as <- <-;contradiction];destruct (bool_decide _);[|injection E as <- <-;contradiction].
destruct (evaluate(p,_)) as [res u] eqn:B;injection E as <- <-.
eapply (restored_slot key m st u);[exact (Rec p Q _ _ _ B ok)|].
intros D;cbn [set_locals locals];rewrite FLOOKUP_UPDATE;destruct (decide _);congruence.
- apply andb_true_iff in Q as [A B];destruct(evaluate(p1,st)) as [[r1|] u] eqn:U.
+ injection E as <- <-;exact(Rec p1 A _ _ _ U ok).
+ rewrite(Rec p2 B _ _ _ E ok);exact(Rec p1 A _ _ _ U I).
- apply andb_true_iff in Q as [A B];destruct(eval st e) as [[[w]| | ]|];try solve[injection E as <- <-;contradiction].
destruct(negb _);[exact(Rec p1 A _ _ _ E ok)|exact(Rec p2 B _ _ _ E ok)].
- destruct (OPT_MMAP _ _);[|injection E as <- <-;contradiction];destruct(lookup_code _ _ _) as [[pc [ls sh]]|];[|injection E as <- <-;contradiction].
destruct(clock st=?0);[injection E as <- <-;contradiction|];rewrite fix_clock_evaluate in E.
destruct(evaluate(pc,_)) as [[exit|] u] eqn:B;[destruct exit|];try solve[injection E as <- <-;contradiction].
destruct(_ && _)%bool;[|injection E as <- <-;contradiction];destruct(evaluate(p,_)) as [o z] eqn:U;injection E as <- <-.
eapply(restored_slot key m st z);[exact(Rec p Q _ _ _ U ok)|].
intros D;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence.
Qed.
End Qz324.

Module Qz325.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz7e Qz19d Qz1.
Open Scope N_scope.
Import Qz315.
Import Qz3e.
Import Qz316.
Import asm.
Import Qz323 Qz324 Qz1ad.
Definition arena_global a:=match a with ScratchMark=>strlit "scratch_ptr"|FrameMark=>strlit "frame_mem_ptr" end.
Lemma mark_lookup a:FLOOKUP guest_table(take_name a)=Some([],(panLang.Return(Var Global(arena_global a)),One)).
Proof. destruct a;vm_compute;reflexivity. Qed.










Local Opaque evaluate guest_table.
Lemma mark_global_read {F} a f args b ls sh (s u:state 64 F) v:
f=take_name a ->args=[] ->code s=guest_table ->entry_call s f args b ls sh ->
evaluate(b,set_locals ls(dec_clock s))=(Some(panSem.Return v),u) ->FLOOKUP(globals s)(arena_global a)=Some v.
Proof.
intros -> -> C (vs & A & L & _) E;change(Some []=Some vs) in A;injection A as <-.
unfold lookup_code in L;rewrite C,mark_lookup in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate].
rewrite evaluate_eqn in E;cbn [evaluate_body eval lookup_kvar globals set_locals set_clock dec_clock] in E.
destruct(FLOOKUP(globals s)(arena_global a)) as [w|];[|discriminate E].
destruct(_<=?_) in E;[injection E as -> _;reflexivity|discriminate].
Qed.
End Qz325.

Module Qz326.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz7e Qz19d Qz1.
Open Scope N_scope.
Import Qz315.
Import Qz3e.
Import Qz316.
Import asm.
Import Qz323 Qz324 Qz1ad.
Import Qz325 Qz319.
Definition uses_mark_expr (p:prog 64) e:=match p with
|Dec _ _ rhs _=>rhs=e |panLang.Call _ _ args|DecCall _ _ _ args _=>List.In e args|_=>False end.
Inductive arena_origin {F} a root (start:state 64 F) v:Prop:=
|origin_capture k sh q s:reached root start(DecCall k sh(take_name a)[] q)s ->
FLOOKUP(globals s)(arena_global a)=Some v ->arena_origin a root start v
|origin_record p s e:reached root start p s ->uses_mark_expr p e ->record_mark a e=true ->
eval s e=Some v ->arena_origin a root start v.








Lemma select_fourth_mark {F} (s:state 64 F) x y z e b ls sh:
entry_call s(strlit "_decode_witness_node_mpt")[x;y;z;e] b ls sh ->code s=guest_table ->
exists val,eval s e=Some val /\FLOOKUP ls(strlit "mark")=Some val.
Proof.
intros (vs & A & L & _) C;cbn [OPT_MMAP] in A.
destruct(eval s x),(eval s y),(eval s z),(eval s e) eqn:E;try discriminate A;injection A as <-.
assert(D:FLOOKUP guest_table(strlit "_decode_witness_node_mpt")=Some([(strlit "db",One);(strlit "p",One);(strlit "n",One);(strlit "mark",One)],(function_body guestFn__decode_witness_node_mpt,One))) by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite C,D in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
eexists;split;[reflexivity|cbn [list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity].
Qed.
Local Opaque guest_table evaluate.
End Qz326.

Module Qz327.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz7e Qz19d Qz1.
Open Scope N_scope.
Import Qz315.
Import Qz3e.
Import Qz316.
Import asm.
Import Qz323 Qz324 Qz1ad.
Import Qz325 Qz319.
Import Qz326 Qz1d.
Local Opaque guestAst.




Local Opaque evaluate guest_table.
Section Sources.
Context {F:Type} (a:arena_kind) (root:prog 64) (start:state 64 F).
Variable Checked:arena_sources a [] root=true.
Variable Code:code start=guest_table.
Let Origin:=arena_origin a root start.


Definition release_in (p:prog 64) f args:=match p with
|panLang.Call _ g xs|DecCall _ _ g xs _=>g=f /\xs=args|_=>False end.
Lemma release_checked p f args names:release_in p f args ->arena_sources a names p=true ->arena_release_args a f args names=true.
Proof.
destruct p;cbn [release_in];try contradiction;intros [-> ->] H;cbn [arena_sources] in H.
- destruct o as [[dst [[tag [k h]]|]]|];try apply andb_true_iff in H as [H _];unfold accepts_mark in *;tauto || (apply andb_true_iff in H;tauto).
- apply andb_true_iff in H as [A _];unfold accepts_mark in A;apply andb_true_iff in A;tauto.
Qed.


End Sources.
End Qz327.

Module Qz328.
Import Base Classical.
Import words alignment.
Import lemmas.
Import panSem.

Import Parameters SourceSemantics.
Import Qz4b Qz5f Qz17 Qz46 Qz139 Qz133.
Open Scope N_scope.

Definition polynomial_region (p:word 64) :=
sourceBase<=w2n p /\ w2n p+416<=scratchStart /\ aligned 3 p=true.
Lemma heap_word_access (p:word 64) :
sourceBase<=w2n p -> w2n p<scratchStart -> aligned 3 p=true -> ordinaryDomain p.
Proof.
intros Low High Align;apply aligned_iff in Align;change (w2n p mod 8=0) in Align.
unfold ordinaryDomain;apply pan_globalsProof.in_addresses;exists ((w2n p-sourceBase)/8);split.
- change (p=(n2w sourceBase+n2w ((w2n p-sourceBase)/8)*n2w 8)%w).
rewrite word_mul_n2w,word_add_n2w;rewrite <-(n2w_w2n p) at 1;f_equal.
unfold sourceBase in *;lia.
- change ((w2n p-2701131776)/8<3888119741);change (w2n p<2952790016) in High;lia.
Qed.
Lemma polynomial_region_access {F} (s:state 64 F) p : mapped s -> polynomial_region p -> accessible_coefficients s p.
Proof.
intros [_ Dom] (Low & Room & A) j k J K;cbn zeta.
assert (Val:w2n(p+n2w(32*j+8*k))%w=w2n p+(32*j+8*k)).
{ apply frame_slot_offset;change (dimword 64) with 18446744073709551616;change (w2n p+416<=2952790016) in Room;lia. }
assert (Al:aligned 3 (p+n2w(32*j+8*k))%w=true).
{ apply aligned_iff in A;apply aligned_iff;rewrite Val;change ((w2n p+(32*j+8*k)) mod 8=0);change (w2n p mod 8=0) in A;lia. }
split;[exact Al|rewrite Dom;apply heap_word_access;try rewrite Val;lia || assumption].
Qed.
Definition array_base (hp:word 64) i :=(hp+n2w(416*i))%w.
Lemma next_polynomial_heap hp : aligned 3 hp=true -> w2n hp<=scratchStart ->
w2n(heap_next hp (n2w 416))=w2n hp+416.
Proof.
intros A B;apply aligned_iff in A;change (w2n hp mod 8=0) in A;change (w2n hp<=2952790016) in B.
unfold heap_next;rewrite w2n_align;change (w2n(hp+n2w 423)%w/8*8=w2n hp+416).
rewrite frame_slot_offset by (change (dimword 64) with 18446744073709551616;lia);lia.
Qed.
Lemma array_base_value hp i : w2n hp+416*i<dimword 64 -> w2n(array_base hp i)=w2n hp+416*i.
Proof. apply frame_slot_offset. Qed.
Definition inverse_space (hp:word 64) := sourceBase<=w2n hp /\ w2n hp+2496<=scratchStart /\ aligned 3 hp=true.
Lemma inverse_region hp i:inverse_space hp -> i<6 -> polynomial_region (array_base hp i).
Proof.
intros (Low & Cap & A) I;assert (Addr:w2n(array_base hp i)=w2n hp+416*i) by (apply array_base_value;change (w2n hp+2496<=2952790016) in Cap;change (dimword 64) with 18446744073709551616;lia).
split;[rewrite Addr;lia|split;[rewrite Addr;lia|]];apply aligned_iff;apply aligned_iff in A;rewrite Addr;change ((w2n hp+416*i) mod 8=0);change (w2n hp mod 8=0) in A;lia.
Qed.
End Qz328.

Module Qz329.
Import Base Classical.
Import words alignment.
Import lemmas.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import SourceSemantics Parameters.
Import Ast.
Import Qz3 Qz5 Qz328 Qza6 Qz5f Qz4b Qz1ad Qze4 Qz17 Qz1.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Definition array_names:=List.map strlit ["r0";"r1";"s0";"s1";"q";"tmp"].
Fixpoint alloc_prefix names (tail:prog 64) :=
match names with []=>tail | key::rest=>DecCall key One (strlit "alloc") [panLang.Const(n2w 416)] (alloc_prefix rest tail) end.
Definition initialized_body:=match function_body guestFn_fq12_inv with
|DecCall _ _ _ _ (DecCall _ _ _ _ (DecCall _ _ _ _ (DecCall _ _ _ _ (DecCall _ _ _ _ (DecCall _ _ _ _ (DecCall _ _ _ _ tail))))))=>tail
|_=>panLang.Skip end.
Example checked_allocation_prefix:function_body guestFn_fq12_inv=
DecCall(strlit "mark") One (strlit "heap_mark") [] (alloc_prefix array_names initialized_body).
Proof. reflexivity. Qed.
Fixpoint bind_arrays (hp:word 64) offset names (ls:fmap decname (v 64)) :=
match names with []=>ls|key::rest=>bind_arrays hp (offset+1) rest (ls |+ (key,ValWord(array_base hp offset))) end.
Definition named_array_layout {F} (s:state 64 F) hp :=
forall name idx,List.nth_error array_names idx=Some name -> has_word s name (array_base hp (N.of_nat idx)).







Lemma six_bindings {F} (s:state 64 F) hp ls :
locals s=bind_arrays hp 0 array_names ls -> named_array_layout s hp.
Proof.
intros L name idx H;unfold has_word;rewrite L;do 6 (destruct idx as [|idx];[injection H as <-;cbn [array_names List.map bind_arrays];rewrite !FLOOKUP_UPDATE;reflexivity|]).
destruct idx;discriminate H.
Qed.
End Qz329.

Module Qz32a.
Import Base.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz3 Qz5 Qz1 Qz3c Qz60 Qz13b Qz122 Qz139 Qz13a Qz13c Qz13d.
Open Scope N_scope.
Import Ast.
Import Qz1cd Qz7e Qz14a Qz1d4 Qz149 Qzce Qzbe.
Import Qz1d6 Qz1cf Qz7b Qz10 Qzc Qz17.
Import Qz191 Qz3c Qz2fa.
Import extra.
Import Qz2fb Qz3e Qzba Qzbd.
Import Qz2fc Qz1d3 Qz14a Qz1cf Qz1d4 Qz138 Qz12e Qz108 Qz105 Qz133.
Import Qz301 Qz123 Qz52 Qz3d Qz12a Qz12f Qze2 Qz12d Qze4 Qz102 Qz64 Qz132.
Import lemmas.
Import Qz138 Qz329 Qz64 Qz122 Qz80 Qzdd Qz108 Qz4c.
Local Opaque evaluate.


Definition modulus_address i:exp 64:=if i=?0 then Var Local(strlit "r0") else Op asm.Add [Var Local(strlit "r0");Const(n2w(32*i))].
Definition modulus_rhs a b c d:exp 64:=panLang.RStruct [Const(n2w a);Const(n2w b);Const(n2w c);Const(n2w d)].
Definition modulus_store i a b c d:prog 64:=Store (modulus_address i)(modulus_rhs a b c d).
Definition modulus_constants: list (N*N*N*N*N):=[
(0,5544790254283102953,13698472384431417117,4628036095437277618,2762764518496934255);
(6,10102850021236865696,15026249742141879542,2169086236411634456,2710440286313254821);
(12,15230403791020821917,754611498739239741,7381016538464732716,1011752739694698287)].






Fixpoint write_modulus cs (tail:prog 64):=match cs with []=>tail |(i,a,b,c,d)::rest=>Seq(modulus_store i a b c d)(write_modulus rest tail) end.
Definition after_constants:=match initialized_body with Seq _ (Seq _ (Seq _ (Seq _ tail)))=>tail|_=>panLang.Skip end.
Definition first_clear:=panLang.Call (Some(None,None))(strlit "memzero")[Var Local(strlit "r0");Const(n2w 416)]:prog 64.
Example actual_modulus_setup:initialized_body=Seq first_clear (write_modulus modulus_constants after_constants).
Proof. reflexivity. Qed.
End Qz32a.

Module Qz32b.
Import Base.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz3 Qz5 Qz1 Qz3c Qz60 Qz13b Qz122 Qz139 Qz13a Qz13c Qz13d.
Open Scope N_scope.
Import Ast.
Import Qz1cd Qz7e Qz14a Qz1d4 Qz149 Qzce Qzbe.
Import Qz1d6 Qz1cf Qz7b Qz10 Qzc Qz17.
Import Qz191 Qz3c Qz2fa.
Import extra.
Import Qz2fb Qz3e Qzba Qzbd.
Import Qz2fc Qz1d3 Qz14a Qz1cf Qz1d4 Qz138 Qz12e Qz108 Qz105 Qz133.
Import Qz301 Qz123 Qz52 Qz3d Qz12a Qz12f Qze2 Qz12d Qze4 Qz102 Qz64 Qz132.
Import lemmas.
Definition lead_expr:=panLang.Load quad_shape (indexed_address (strlit "r1")(strlit "d1") 32).
Definition inverse_bind:=DecCall (strlit "linv") quad_shape (strlit "fq_inv") [Var Local(strlit "lead")] reduce_then_rotate.
Definition read_lead:=Dec(strlit "lead") quad_shape lead_expr inverse_bind.
Example inverse_data:arithmetic_body(arithmetic_function 9)(function_body guestFn_fq_inv)=true.
Proof. vm_compute;reflexivity. Qed.
Definition before_lead {F} (s:state 64 F) n:=exists a b qb x y tmp lead v,
mapped s /\has_word s (strlit "r0") a /\has_word s (strlit "r1") b /\has_word s (strlit "q") qb /\
has_word s (strlit "d1")(n2w n) /\FLOOKUP(locals s)(strlit "d0")=Some v /\degree_certificate s a 13 v /\
n<13 /\0<lead<bn_prime /\slot_number s b n lead /\reduced_array s a /\reduced_array s b /\
accessible_coefficients s a /\array_disjoint a b /\array_disjoint qb a /\array_disjoint qb b /\
has_word s (strlit "s0") x /\has_word s (strlit "s1") y /\has_word s (strlit "tmp") tmp /\
w2n tmp+416<dimword 64 /\w2n a+416<dimword 64 /\separated_ranges tmp a.
Lemma marked_entry {F} mark target (u:state 64 F) p s:caller_path mark target u p s ->mark p=true ->s=u.
Proof. destruct 1;congruence. Qed.
Lemma actual_inverse_bind {F} (s u:state 64 F) n:
before_lead s n ->caller_path reduction_site_mark reduce_then_rotate u read_lead s ->rotation_inputs u n.
Proof.
intros (a & b & qb & x & y & tmp & lead & v & M & A & B & Q & D1 & D0 & Degree & N & Pos & Slot & Ra & Rb & Acc & AB & QA & QB & X & Y & Tmp & Tr & Ar & Sep) Path.
unfold read_lead in Path;inversion Path;subst.
unfold inverse_bind in H7;inversion H7;subst.
pose proof(marked_entry _ _ _ _ _ H14 eq_refl) as Same;subst u.
assert(Num:number v0 lead).
{ apply(loaded_slot s (indexed_address (strlit "r1")(strlit "d1") 32) b n lead v0);[rewrite(indexed_eval _ _ _ _ _ 32 B D1);unfold indexed_word;rewrite word_mul_n2w,N.mul_comm;reflexivity|exact Slot|exact H5]. }
destruct H9 as (vs & Args & Look & _);cbn [extra.OPT_MMAP eval set_var set_locals locals] in Args;rewrite FLOOKUP_UPDATE in Args;injection Args as <-.
pose proof(proj1 M) as Code.
assert(Decl:FLOOKUP guest_table(strlit "fq_inv")=Some([(strlit "a",quad_shape)],(function_body guestFn_fq_inv,quad_shape))) by (vm_compute;reflexivity).
unfold lookup_code in Look;change(code(set_var _ _ s)) with (code s) in Look;rewrite Code,Decl in Look;destruct(_ && _)%bool in Look;[injection Look as <- <-|discriminate Look].
lazymatch type of H11 with evaluate(_,?st)=_=>set (entry:=st) in H11 end.
assert(Answer:fq_inv_result lead v1) by (apply(fq_inv_answer entry mid lead v1 Code);[exists v0;split;[reflexivity|exact Num]|lia|exact H11]).
assert(Mem:memory mid=memory s) by (exact(f_equal fst (@arithmetic_body_sound F _ (arithmetic_functions_sound 9) _ inverse_data entry mid _ Code H11))).
set (u:=set_var(strlit "linv") v1 (set_locals(locals(set_var(strlit "lead") v0 s))mid)).
assert(Dom:memaddrs u=memaddrs s) by exact(proj1(evaluate_invariants _ _ _ _ H11)).
assert(UM:mapped u) by exact(mapped_preserved _ _ _ _ H11 (M:mapped entry)).
assert(Cells:forall base,same_coefficients s u base).
{ intros base j k J K;unfold coefficient_cell;change(memory u) with (memory mid);rewrite Mem;reflexivity. }
assert(Degree':degree_certificate u a 13 v).
{ unfold degree_certificate,zero_suffix,empty_slot,coefficient_cell in Degree|-*;change(memory u) with (memory mid);rewrite Mem;exact Degree. }
exists a,b,qb,x,y,tmp,lead,v1,v;split;[exact N|split;[lia|split;[exact Answer|split;[exact AB|split;[exact QA|split;[exact QB|]]]]]].
assert(Slots:forall key,key<>strlit "linv" ->key<>strlit "lead" ->FLOOKUP(locals u)key=FLOOKUP(locals s)key).
{ intros key I L;unfold u;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;repeat destruct(decide _);congruence. }
split.
- unfold division_context;split;[exact UM|];unfold has_word;repeat first [solve[unfold accessible_coefficients;rewrite Dom;exact Acc]|split|rewrite Slots by discriminate;assumption|exact eq_refl|exact (slot_memory s u b n lead Mem Slot)|apply(reduced_transfer s u _ (Cells _));assumption|unfold accessible_coefficients in *;rewrite Dom;exact Acc].
- split;[rewrite Slots by discriminate;exact D0|split;[exact Degree'|]].
unfold has_word;repeat first [split|rewrite Slots by discriminate;assumption|assumption].
Qed.
End Qz32b.

Module Qz32c.
Import Base.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz3 Qz5 Qz1 Qz3c Qz60 Qz13b Qz122 Qz139 Qz13a Qz13c Qz13d.
Open Scope N_scope.
Import Ast.
Import Qz1cd Qz7e Qz14a Qz1d4 Qz149 Qzce Qzbe.
Import Qz1d6 Qz1cf Qz7b Qz10 Qzc Qz17.
Import Qz191 Qz3c Qz2fa.
Import extra.
Import Qz2fb Qz3e Qzba Qzbd.
Import Qz2fc Qz1d3 Qz14a Qz1cf Qz1d4 Qz138 Qz12e Qz108 Qz105 Qz133.
Import Qz301 Qz123 Qz52 Qz3d Qz12a Qz12f Qze2 Qz12d Qze4 Qz102 Qz64 Qz132.
Import lemmas.
Import Qz32b Qz29a Qz63 Qz46 Qz8c Qz1b Qz130 Qz49.
Import alignment.
Definition clear_quotient:=panLang.Call (Some(None,None))(strlit "memzero")
[Var Local(strlit "q");panLang.Const(n2w 416)]:prog 64.
Definition clearing_lead:=Seq clear_quotient read_lead.
Definition clear_mark (p:prog 64):=match p with Seq (panLang.Call _ f _) (Dec key _ _ _)=>
bool_decide(f=strlit "memzero") && bool_decide(key=strlit "lead")|_=>false end.


Lemma quotient_clear_cells {F} (s t:state 64 F) qb :
code s=guest_table ->has_word s (strlit "q") qb ->aligned 3 qb -> w2n qb+416<=dimword 64 ->
evaluate(clear_quotient,s)=(None,t) ->locals t=locals s /\
forall base,w2n base+416<dimword 64 ->separated_ranges qb base ->same_coefficients s t base.
Proof.
intros C Q Align Room E;destruct(ordinary_call_exit _ _ _ _ _ E Logic.I)
as (vs & p & ls & sh & ret & mid & Args & Look & Body & _ & ->).
cbn [extra.OPT_MMAP eval] in Args;rewrite Q in Args;injection Args as <-.
destruct(clear_word_call s mid 416 qb p ls sh ret ltac:(vm_compute;reflexivity) eq_refl C Look Align Room Body) as (_ & Out).
split;[reflexivity|intros base Fit Sep j k J K;unfold coefficient_cell;apply Out].
unfold outside_allocation,separated_ranges in *;rewrite frame_slot_offset by lia;lia.
Qed.
Lemma degree_stable {F} (s t:state 64 F) base n v:n<=13 ->same_coefficients s t base ->
degree_certificate s base n v ->degree_certificate t base n v.
Proof.
intros Bound Cells [Neg|(d & Small & V & NZ & High)];[left;split;[exact(proj1 Neg)|exact(zero_transfer _ _ _ _ Cells (proj2 Neg))]|].
right;exists d;repeat split;try assumption;[|exact(zero_transfer _ _ _ _ Cells High)].
intros Empty;apply NZ;intros k K;rewrite <-(Cells d k ltac:(lia) K);exact(Empty k K).
Qed.
Lemma clearing_preserves_lead {F} (s t:state 64 F) n:
before_lead s n ->
(forall a b qb,has_word s (strlit "r0") a ->has_word s (strlit "r1") b ->has_word s (strlit "q") qb ->
aligned 3 qb /\w2n qb+416<=dimword 64 /\w2n b+416<dimword 64 /\separated_ranges qb a /\separated_ranges qb b) ->
evaluate(clear_quotient,s)=(None,t) ->before_lead t n.
Proof.
intros (a & b & qb & x & y & tmp & lead & v & M & A & B & Q & D1 & D0 & Degree & N & Pos & Slot & Ra & Rb & Acc & AB & QA & QB & X & Y & Tmp & Tr & Ar & Sep) Layout E.
destruct(Layout a b qb A B Q) as (Align & Room & Br & Sa & Sb).
destruct(quotient_clear_cells _ _ qb (proj1 M) Q Align Room E) as (Loc & Cells).
pose proof(Cells a Ar Sa) as Ca;pose proof(Cells b Br Sb) as Cb.
exists a,b,qb,x,y,tmp,lead,v;split;[exact(mapped_preserved _ _ _ _ E M)|].
unfold has_word in *;rewrite Loc.
repeat first [assumption|exact(degree_stable s t a 13 v ltac:(lia) Ca Degree)|exact(slot_cells_transfer s t b n lead (fun k K=>Cb n k N K) Slot)|exact(reduced_transfer s t a Ca Ra)|exact(reduced_transfer s t b Cb Rb)|
solve[unfold accessible_coefficients;rewrite(proj1(evaluate_invariants _ _ _ _ E));exact Acc]|split].
Qed.
Lemma clear_and_bind {F} (s u:state 64 F) n:before_lead s n ->
(forall a b qb,has_word s (strlit "r0") a ->has_word s (strlit "r1") b ->has_word s (strlit "q") qb ->
aligned 3 qb /\w2n qb+416<=dimword 64 /\w2n b+416<dimword 64 /\separated_ranges qb a /\separated_ranges qb b) ->
caller_path reduction_site_mark reduce_then_rotate u clearing_lead s ->rotation_inputs u n.
Proof.
intros Data Layout Path;unfold clearing_lead in Path;inversion Path;subst.
eapply actual_inverse_bind;[eapply clearing_preserves_lead;[exact Data|exact Layout|eassumption]|eassumption].
Qed.
End Qz32c.

Module Qz32d.
Import Base.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz3 Qz5 Qz1 Qz3c Qz60 Qz13b Qz122 Qz139 Qz13a Qz13c Qz13d.
Open Scope N_scope.
Import Ast.
Import Qz1cd Qz7e Qz14a Qz1d4 Qz149 Qzce Qzbe.
Import Qz1d6 Qz1cf Qz7b Qz10 Qzc Qz17.
Import Qz191 Qz3c Qz2fa.
Import extra.
Import Qz2fb Qz3e Qzba Qzbd.
Import Qz2fc Qz1d3 Qz14a Qz1cf Qz1d4 Qz138 Qz12e Qz108 Qz105 Qz133.
Import Qz301 Qz123 Qz52 Qz3d Qz12a Qz12f Qze2 Qz12d Qze4 Qz102 Qz64 Qz132.
Import lemmas.
Import Qz32b Qz32c.
Definition degree_bind key src q:=DecCall key One (strlit "fq_poly_deg")
[Var Local src;panLang.Const(n2w 13)] q:prog 64.
Local Opaque reduce_then_rotate guest_table function_body evaluate.
Lemma observed_degree_bind {F} key src q (s u:state 64 F) ptr:
mapped s ->has_word s src ptr ->accessible_coefficients s ptr ->
caller_path reduction_site_mark reduce_then_rotate u (degree_bind key src q) s ->
exists v st,caller_path reduction_site_mark reduce_then_rotate u q st /\
known_degree s ptr v /\memory st=memory s /\memaddrs st=memaddrs s /\
locals st=locals s |+ (key,v) /\ mapped st.
Proof.
intros M Ptr Acc Path;unfold degree_bind in Path;inversion Path;subst.
match goal with H:entry_call _ _ _ _ _ _|-_=>destruct H as (vs & Args & Look & _) end.
cbn [extra.OPT_MMAP eval] in Args;rewrite Ptr in Args;injection Args as <-.
assert(Decl:FLOOKUP guest_table(strlit "fq_poly_deg")=Some([(strlit "a",One);(strlit "n",One)],(function_body guestFn_fq_poly_deg,One))) by (vm_compute;reflexivity).
pose proof(proj1 M) as C;unfold lookup_code in Look;rewrite C,Decl in Look;destruct(_ && _)%bool in Look;[injection Look as <- <-|discriminate Look].
match goal with H:evaluate(_,?st)=(Some(panSem.Return ?v),?t)|-_=>set(entry:=st) in H;rename H into Body end.
match goal with H:caller_path _ _ _ q ?st|-_=>exists v,st;split;[exact H|] end.
split;[exact(fq_degree_exact entry mid ptr v C eq_refl eq_refl Acc Body)|].
split;[exact(f_equal fst (@arithmetic_body_sound F _ (arithmetic_functions_sound 2) (function_body guestFn_fq_poly_deg) ltac:(vm_compute;reflexivity) entry mid _ C Body))|].
split;[exact(proj1(evaluate_invariants _ _ _ _ Body))|split;[reflexivity|exact(mapped_preserved _ _ _ _ Body (M:mapped entry))]].
Qed.
Definition degree_guard:prog 64:=If (Cmp asm.NotLess (Const(n2w 0))(Var Local(strlit "d1"))) panLang.Break panLang.Skip.
Definition dividend_scan:=degree_bind (strlit "d0")(strlit "r0") clearing_lead.
Example pass_scan_shape:euclid_pass=degree_bind (strlit "d1")(strlit "r1")(Seq degree_guard dividend_scan).
Proof. reflexivity. Qed.
Lemma guard_rejects_empty {F} (s t:state 64 F):
has_word s (strlit "d1")(n2w 0-n2w 1)%w ->evaluate(degree_guard,s)<>(None,t).
Proof.
intros D Run;rewrite evaluate_eqn in Run;cbn [degree_guard evaluate_body eval] in Run;rewrite D in Run.
change(evaluate(panLang.Break,s)=(None,t)) in Run;rewrite evaluate_eqn in Run;discriminate Run.
Qed.
End Qz32d.

Module Qz32e.
Import Base.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz3 Qz5 Qz1 Qz3c Qz60 Qz13b Qz122 Qz139 Qz13a Qz13c Qz13d.
Open Scope N_scope.
Import Ast.
Import Qz1cd Qz7e Qz14a Qz1d4 Qz149 Qzce Qzbe.
Import Qz1d6 Qz1cf Qz7b Qz10 Qzc Qz17.
Import Qz191 Qz3c Qz2fa.
Import extra.
Import Qz2fb Qz3e Qzba Qzbd.
Import Qz2fc Qz1d3 Qz14a Qz1cf Qz1d4 Qz138 Qz12e Qz108 Qz105 Qz133.
Import Qz301 Qz123 Qz52 Qz3d Qz12a Qz12f Qze2 Qz12d Qze4 Qz102 Qz64 Qz132.
Import lemmas.
Import Qz32b Qz32c.
Import Qz32d.
Import alignment.
Definition pass_arrays {F} (s:state 64 F):=exists a b qb x y tmp,
has_word s (strlit "r0") a /\has_word s (strlit "r1") b /\has_word s (strlit "q") qb /\
has_word s (strlit "s0") x /\has_word s (strlit "s1") y /\has_word s (strlit "tmp") tmp /\
reduced_array s a /\reduced_array s b /\accessible_coefficients s a /\accessible_coefficients s b /\
aligned 3 qb /\w2n qb+416<=dimword 64 /\w2n a+416<dimword 64 /\w2n b+416<dimword 64 /\
w2n tmp+416<dimword 64 /\separated_ranges qb a /\separated_ranges qb b /\separated_ranges a b /\separated_ranges tmp a.
Local Opaque euclid_pass reduce_then_rotate clearing_lead dividend_scan guest_table evaluate.
Lemma guard_path {F} (s u:state 64 F):
caller_path reduction_site_mark reduce_then_rotate u (Seq degree_guard dividend_scan) s ->
evaluate(degree_guard,s)=(None,s) /\caller_path reduction_site_mark reduce_then_rotate u dividend_scan s.
Proof. intros P;inversion P;subst;pose proof(guarded_fallthrough degree_guard s mid eq_refl H2) as Eq;subst mid;auto. Qed.
Theorem pass_supplies_rotation {F} (s u:state 64 F):
mapped s ->pass_arrays s ->caller_path reduction_site_mark reduce_then_rotate u euclid_pass s ->
exists n,rotation_inputs u n.
Proof.
intros M (a & b & qb & x & y & tmp & A & B & Q & X & Y & T & Ra & Rb & Aa & Ab & Align & Rq & Ar & Br & Tr & Qa & Qb & Apart & Sep) Path.
rewrite pass_scan_shape in Path.
destruct(observed_degree_bind _ _ _ _ _ b M B Ab Path) as (d1 & s1 & Guard & Deg1 & Mem1 & Dom1 & Loc1 & M1).
destruct(guard_path _ _ Guard) as (G & Tail).
assert(Have1:FLOOKUP(locals s1)(strlit "d1")=Some d1) by (rewrite Loc1,FLOOKUP_UPDATE;reflexivity).
destruct Deg1 as [[Zero _]|(n & Small & -> & NZ & _)].
{ rewrite Zero in Have1;contradiction(guard_rejects_empty _ _ Have1 G). }
assert(A1:has_word s1 (strlit "r0") a) by (unfold has_word;rewrite Loc1,FLOOKUP_UPDATE;exact A).
assert(Ac1:accessible_coefficients s1 a) by (unfold accessible_coefficients;rewrite Dom1;exact Aa).
destruct(observed_degree_bind _ _ _ _ _ a M1 A1 Ac1 Tail) as (v & st & Rest & Degree & Mem & Dom & Loc & Map).
assert(Data:memory st=memory s) by congruence.
assert(Keys:forall k,k<>strlit "d1" ->k<>strlit "d0" ->FLOOKUP(locals st)k=FLOOKUP(locals s)k).
{ intros k K1 K0;rewrite Loc,Loc1,!FLOOKUP_UPDATE;repeat destruct(decide _);congruence. }
assert(Qst:has_word st (strlit "q") qb) by (unfold has_word;rewrite Keys by discriminate;exact Q).
assert(Ast:has_word st (strlit "r0") a) by (unfold has_word;rewrite Keys by discriminate;exact A).
assert(Bst:has_word st (strlit "r1") b) by (unfold has_word;rewrite Keys by discriminate;exact B).
exists n;eapply clear_and_bind;[| |exact Rest].
- destruct(Rb n Small) as (lead & Slot & L).
assert(Pos:0<lead) by (destruct(N.eq_dec lead 0);[exfalso;exact(NZ (proj2(numbered_slot_empty _ _ _ _ Slot) e))|lia]).
assert(Cells:forall base,same_coefficients s st base) by (intros base j k J K;unfold coefficient_cell;rewrite Data;reflexivity).
exists a,b,qb,x,y,tmp,lead,v;split;[exact Map|split;[exact Ast|split;[exact Bst|split;[exact Qst|]]]].
split;[unfold has_word;rewrite Loc,FLOOKUP_UPDATE;exact Have1|split;[rewrite Loc,FLOOKUP_UPDATE;reflexivity|]].
split;[exact(degree_stable s1 st a 13 v ltac:(lia) (fun j k J K=>ltac:(unfold coefficient_cell;rewrite Mem;reflexivity)) Degree)|].
assert(Access:accessible_coefficients st a) by (unfold accessible_coefficients;rewrite Dom,Dom1;exact Aa).
repeat first [assumption|exact(conj Pos L)|exact(slot_memory s st b n lead Data Slot)|exact(reduced_transfer s st a (Cells a) Ra)|exact(reduced_transfer s st b (Cells b) Rb)|
solve[apply array_disjoint_ranges;unfold separated_ranges in *;lia]|solve[unfold has_word;rewrite Keys by discriminate;assumption]|split].
- intros a' b' qb' A' B' Q';unfold has_word in Ast,Bst,Qst,A',B',Q';rewrite Ast in A';rewrite Bst in B';rewrite Qst in Q';injection A' as <-;injection B' as <-;injection Q' as <-;auto.
Qed.
End Qz32e.

Module Qz32f.
Import Base.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz3 Qz5 Qz1 Qz3c Qz60 Qz13b Qz122 Qz139 Qz13a Qz13c Qz13d.
Open Scope N_scope.
Import Ast.
Import Qz1cd Qz7e Qz14a Qz1d4 Qz149 Qzce Qzbe.
Import Qz1d6 Qz1cf Qz7b Qz10 Qzc Qz17.
Import Qz191 Qz3c Qz2fa.
Import extra.
Import Qz2fb Qz248 Qz11.
Local Opaque evaluate source_work.
Lemma path_result {F} mark target (u:state 64 F) p s:caller_path mark target u p s ->
forall r t,evaluate(p,s)=(r,t) ->exists last,evaluate(target,u)=(r,last).
Proof.
intro Path;induction Path;intros r t E;[eauto|..].
- rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite H0 in E.
assert(B:bool_decide(sh=shape_of v)=true) by (apply bool_decide_spec;exact H1);rewrite B in E.
destruct(evaluate(b,_)) as [res z] eqn:Run;injection E as -> _;exact(IHPath _ z eq_refl).
- rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite fix_clock_evaluate,H0 in E;exact(IHPath _ _ E).
- destruct H0 as (vs & Args & Look & Clock);apply N.eqb_neq in Clock.
rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite Args,Look,Clock,fix_clock_evaluate,H1 in E.
assert(B:bool_decide(shape_of v=sh) && bool_decide(shape_of v=rt)=true) by (apply Bool.andb_true_iff;split;apply bool_decide_spec;assumption).
rewrite B in E;destruct(evaluate(q,_)) as [res z] eqn:Run;injection E as -> _;exact(IHPath _ z eq_refl).
Qed.
Definition bypassed {F} mark p (s:state 64 F):=
evaluate(before_mark mark p,s)=evaluate(p,s) /\
source_work statement_steps (before_mark mark p) s=source_work statement_steps p s.
Local Ltac open_tail_evaluation :=
match goal with |- evaluate(?l,?st)=evaluate(?r,?st)=>
rewrite (evaluate_eqn l st),(evaluate_eqn r st);cbn [evaluate_body] end.
Local Ltac open_tail_work :=
match goal with |- source_work _ ?l ?st=source_work _ ?r ?st=>
rewrite (source_work_unfold _ l st),(source_work_unfold _ r st);cbn [work_layer] end.
Lemma cut_or_visit {F} mark key p target:normal_tail mark key p=Some target ->
forall (s:state 64 F),bypassed mark p s \/ exists u,caller_path mark target u p s.
Proof.
induction p;intros Q st;cbn [normal_tail] in Q;
match type of Q with context [if ?m then _ else _]=>destruct m eqn:Mark end;
try solve [injection Q as <-;right;exists st;apply at_mark;exact Mark];try discriminate Q.
- destruct(bool_decide _) eqn:K in Q;[discriminate Q|].
unfold bypassed;cbn [before_mark];rewrite Mark.
destruct(eval st e) as [v|] eqn:V.
2:{ left;split;[open_tail_evaluation;rewrite V|open_tail_work;rewrite V];reflexivity. }
destruct(bool_decide(s=shape_of v)) eqn:Sh.
2:{ left;split;[open_tail_evaluation;rewrite V,Sh|open_tail_work;rewrite V,Sh];reflexivity. }
destruct(IHp Q (set_var m v st)) as [[E W]|(u & Path)].
+ left;split;[open_tail_evaluation;rewrite V,Sh;unfold set_var in E;rewrite E|open_tail_work;rewrite V,Sh;unfold set_var in W;rewrite <-!source_work_unfold,W];reflexivity.
+ right;exists u;eapply after_dec;[exact Mark|exact V|exact(proj1(bool_decide_spec _) Sh)|exact Path].
- unfold bypassed;cbn [before_mark];rewrite Mark.
destruct(evaluate(p1,st)) as [[r|] z] eqn:A.
+ left;split;[open_tail_evaluation;rewrite !fix_clock_evaluate,A|open_tail_work;rewrite A];reflexivity.
+ destruct(IHp2 Q z) as [[E W]|(u & Path)].
* left;split;[open_tail_evaluation;rewrite !fix_clock_evaluate,A;exact E|open_tail_work;rewrite A,<-!source_work_unfold,W;reflexivity].
* right;exists u;eapply after_seq;eassumption.
- destruct(bool_decide _) eqn:K in Q;[discriminate Q|].
unfold bypassed;cbn [before_mark];rewrite Mark.
Local Ltac bind_bypass := left;split;[open_tail_evaluation|open_tail_work;unfold call_work];repeat first[rewrite fix_clock_evaluate|match goal with H:?x=_ |- context[?x]=>rewrite H end];reflexivity.
destruct(extra.OPT_MMAP (eval st) l) as [vs|] eqn:Args;[|bind_bypass].
destruct(lookup_code(code st)m0 vs) as [[b [ls rt]]|] eqn:Look;[|bind_bypass].
destruct(clock st=?0) eqn:Clock;[bind_bypass|].
destruct(evaluate(b,set_locals ls(dec_clock st))) as [[exit|] mid] eqn:Run;[destruct exit|];try solve[bind_bypass].
destruct(bool_decide(shape_of v=s) && bool_decide(shape_of v=rt)) eqn:Shapes;[|bind_bypass].
destruct(IHp Q (set_var m v (set_locals(locals st)mid))) as [[E W]|(u & Path)].
+ left;split;[open_tail_evaluation;rewrite Args,Look,Clock,!fix_clock_evaluate,Run,Shapes,E|open_tail_work;unfold call_work;rewrite Args,Look,Clock,Run,Shapes,W];reflexivity.
+ right;exists u;eapply after_bind;[exact Mark|exists vs;split;[exact Args|split;[exact Look|apply N.eqb_neq;exact Clock]]|exact Run|exact(proj1(bool_decide_spec _)(proj1(proj1(Bool.andb_true_iff _ _) Shapes)))|exact(proj1(bool_decide_spec _)(proj2(proj1(Bool.andb_true_iff _ _) Shapes)))|exact Path].
Qed.
End Qz32f.

Module Qz330.
Import Base.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz3 Qz5 Qz1 Qz3c Qz60 Qz13b Qz122 Qz139 Qz13a Qz13c Qz13d.
Open Scope N_scope.
Import Ast.
Import Qz1cd Qz7e Qz14a Qz1d4 Qz149 Qzce Qzbe.
Import Qz1d6 Qz1cf Qz7b Qz10 Qzc Qz17.
Import Qz191 Qz3c Qz2fa.
Import extra.
Import Qz2fb Qz3e Qzba Qzbd.
Import Qz2fc Qz1d3 Qz14a Qz1cf Qz1d4 Qz138 Qz12e Qz108 Qz105 Qz133.
Import Qz301 Qz123 Qz52 Qz3d Qz12a Qz12f Qze2 Qz12d Qze4 Qz102 Qz64 Qz132.
Import lemmas.
Import Qz32b Qz32c.
Import Qz32d.
Import alignment.
Import Qz32e Qz248 Qz7d.


Abbreviation before_pass_quote:=(normal_quote(normal_lookup scalar_table)(before_mark reduction_site_mark euclid_pass)).
Definition prefix_cost:=12250165209153784684497018429397116824927.
Example reflected_prefix:before_pass_quote=Some prefix_cost.
Proof. vm_compute;reflexivity. Qed.
Import Qz32f Qz1d5.
Local Opaque euclid_pass reduce_then_rotate normal_lookup scalar_table source_work evaluate.


Import Qz300.
End Qz330.

Module Qz331.
Import Base.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz3 Qz5 Qz1 Qz3c Qz60 Qz13b Qz122 Qz139 Qz13a Qz13c Qz13d.
Open Scope N_scope.
Import Ast.
Import Qz1cd Qz7e Qz14a Qz1d4 Qz149 Qzce Qzbe.
Import Qz1d6 Qz1cf Qz7b Qz10 Qzc Qz17.
Import Qz191 Qz3c Qz2fa.
Import extra.
Import Qz2fb Qz3e Qzba Qzbd.
Import Qz2fc Qz1d3 Qz14a Qz1cf Qz1d4 Qz138 Qz12e Qz108 Qz105 Qz133.
Import Qz301 Qz123 Qz52 Qz3d Qz12a Qz12f Qze2 Qz12d Qze4 Qz102 Qz64 Qz132.
Import lemmas.
Import Qz32b Qz32c.
Import Qz32d.
Import alignment.
Import Qz32e Qz330 Qz32d.
Lemma path_endpoint_unique {F} mark target (u v:state 64 F) p s:
caller_path mark target u p s ->caller_path mark target v p s ->u=v.
Proof.
intro P;revert v;induction P;intros last Other;inversion Other;subst;try congruence;try reflexivity.
all: repeat match goal with H:entry_call _ _ _ _ _ _|-_=>destruct H as (? & ? & ? & ?) end.
all: repeat match goal with H:?x=Some ?a,G:?x=Some ?b|-_=>rewrite H in G;injection G;clear G;intros;subst end.
all: repeat match goal with H:?x=(?a,?b),G:?x=(?c,?d)|-_=>rewrite H in G;injection G;clear G;intros;subst end.
all:eapply IHP;eassumption.
Qed.
Definition workspace_keys:=List.map strlit ["r0";"r1";"q";"s0";"s1";"tmp"].
Lemma workspace_select key:In key workspace_keys ->
normal_tail reduction_site_mark key euclid_pass=Some reduce_then_rotate /\incoming_slot reduction_site_mark key euclid_pass=true.
Proof. cbn [workspace_keys List.map In];intros [<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]];split;reflexivity. Qed.
Theorem pass_registers {F} (s t u last:state 64 F) key:
In key workspace_keys ->caller_path reduction_site_mark reduce_then_rotate u euclid_pass s ->
evaluate(euclid_pass,s)=(None,t) ->evaluate(reduce_then_rotate,u)=(None,last) ->
FLOOKUP(locals u)key=FLOOKUP(locals s)key /\FLOOKUP(locals t)key=FLOOKUP(locals last)key /\memory t=memory last.
Proof.
intros In Path E Run;destruct(workspace_select _ In) as (Shape & Good);split;[exact(incoming_slot_sound _ key _ _ _ _ Path Good)|].
destruct(normal_tail_run _ _ _ _ Shape _ _ _ _ (reached_root euclid_pass s) E) as (u' & last' & P & _ & R & Mem & Slots).
pose proof(path_endpoint_unique _ _ _ _ _ _ Path P) as Eq;subst u';rewrite Run in R;injection R as <-;auto.
Qed.
End Qz331.

Module Qz332.
Import Base.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz3 Qz5 Qz1 Qz3c Qz60 Qz13b Qz122 Qz139 Qz13a Qz13c Qz13d.
Open Scope N_scope.
Import Ast.
Import Qz1cd Qz7e Qz14a Qz1d4 Qz149 Qzce Qzbe.
Import Qz1d6 Qz1cf Qz7b Qz10 Qzc Qz17.
Import Qz191 Qz3c Qz2fa.
Import extra.
Import Qz2fb Qz3e Qzba Qzbd.
Import Qz2fc Qz1d3 Qz14a Qz1cf Qz1d4 Qz138 Qz12e Qz108 Qz105 Qz133.
Import Qz301 Qz123 Qz52 Qz3d Qz12a Qz12f Qze2 Qz12d Qze4 Qz102 Qz64 Qz132.
Import lemmas.
Import Qz32b Qz32c.
Import Qz32d.
Import alignment.
Import Qz32e Qz330 Qz32d.
Import Qz331.
Import alignment.
Definition inverse_scratch (a b x:word 64):=w2n x+416<dimword 64 /\separated_ranges x a /\separated_ranges x b.
Lemma scratch_swapped a b x:inverse_scratch a b x ->inverse_scratch b a x.
Proof. unfold inverse_scratch;tauto. Qed.
Record inverse_workspace {F} (s:state 64 F) (a b qb x y tmp:word 64):Prop:={
workspace_r0:has_word s (strlit "r0") a;workspace_r1:has_word s (strlit "r1") b;
workspace_q:has_word s (strlit "q") qb;workspace_s0:has_word s (strlit "s0") x;
workspace_s1:has_word s (strlit "s1") y;workspace_tmp:has_word s (strlit "tmp") tmp;
workspace_a_reduced:reduced_array s a;workspace_b_reduced:reduced_array s b;
workspace_a_read:accessible_coefficients s a;workspace_b_read:accessible_coefficients s b;
workspace_q_aligned:aligned 3 qb;workspace_q_limit:w2n qb+416<=dimword 64;
workspace_a_limit:w2n a+416<dimword 64;workspace_b_limit:w2n b+416<dimword 64;
workspace_q_a:separated_ranges qb a;workspace_q_b:separated_ranges qb b;workspace_a_b:separated_ranges a b;
workspace_s0_layout:inverse_scratch a b x;workspace_s1_layout:inverse_scratch a b y;workspace_tmp_layout:inverse_scratch a b tmp}.
Definition installed_workspace {F} (s:state 64 F):=exists a b qb x y tmp,inverse_workspace s a b qb x y tmp.
Lemma workspace_arrays {F} (s:state 64 F):installed_workspace s -> pass_arrays s.
Proof.
intros (a & b & qb & x & y & tmp & [A B Q X Y T Ra Rb Aa Ab Al Rq Ar Br Qa Qb AB Sx Sy [Tr [Sa Sb]]]).
exists a,b,qb,x,y,tmp;repeat first[assumption|split].
Qed.
Local Opaque euclid_pass reduce_then_rotate evaluate guest_table.
Lemma rotated_operands {F} (s t:state 64 F) a b qb x y tmp n:
rotation_inputs s n ->has_word s (strlit "r0") a ->has_word s (strlit "r1") b ->
has_word s (strlit "q") qb ->has_word s (strlit "s0") x ->has_word s (strlit "s1") y ->has_word s (strlit "tmp") tmp ->
w2n b+416<dimword 64 ->separated_ranges tmp b ->
evaluate(reduce_then_rotate,s)=(None,t) ->
has_word t (strlit "r0") b /\has_word t (strlit "r1") a /\has_word t (strlit "q") qb /\
has_word t (strlit "s0") y /\has_word t (strlit "s1") tmp /\has_word t (strlit "tmp") x /\
reduced_array t b /\reduced_array t a.
Proof.
intros (a' & b' & qb' & x' & y' & tmp' & lead & inv & v & N & L & Inv & AB & QA & QB & Ctx & D & Degree & X' & Y' & T' & Tr & Ar & Sa)
A B Q X Y T Br Sb Run.
destruct Ctx as (Map & A' & B' & Q' & Rest).
unfold has_word in A',B',Q',X',Y',T';rewrite A in A';rewrite B in B';rewrite Q in Q';rewrite X in X';rewrite Y in Y';rewrite T in T'.
injection A' as <-;injection B' as <-;injection Q' as <-;injection X' as <-;injection Y' as <-;injection T' as <-.
assert(Ctx:division_context s a b qb n lead inv) by exact(conj Map(conj A(conj B(conj Q Rest)))).
destruct(Qz1b.seq_done _ _ _ _ Run) as (mid & Div & Rot).
destruct(division_exit _ _ _ _ _ _ _ _ _ N L Inv AB QA QB Ctx D Degree Div)
as ((M & A1 & B1 & _ & _ & _ & _ & Ra & Rb & _) & _).
assert(P:has_word mid (strlit "s0") x /\has_word mid (strlit "s1") y /\has_word mid (strlit "tmp") tmp).
{ unfold has_word;repeat split;match goal with |-FLOOKUP _ ?key=_ =>rewrite(framed_sound key (While division_guard division_iteration) eq_refl _ _ _ Div Logic.I);assumption end. }
destruct P as (Xm & Ym & Tm).
destruct(euclid_rotation_result mid t a b x y tmp (proj1 M) A1 B1 Xm Ym Tm Tr Rot) as (At & Bt & Xt & Yt & Tt & Cells).
assert(Qt:has_word t (strlit "q") qb) by (unfold has_word;rewrite(framed_sound (strlit "q") reduce_then_rotate eq_refl _ _ _ Run Logic.I);exact Q).
repeat first [assumption|exact(stable_reduced_array mid t b (Cells b Br Sb) Rb)|exact(stable_reduced_array mid t a (Cells a Ar Sa) Ra)|split].
Qed.
Theorem workspace_after_pass {F} (s t:state 64 F) a b qb x y tmp:
mapped s ->inverse_workspace s a b qb x y tmp ->evaluate(euclid_pass,s)=(None,t) ->
inverse_workspace t b a qb y tmp x.
Proof.
intros M Workspace Run;assert(Arrays:pass_arrays s) by (apply workspace_arrays;exists a,b,qb,x,y,tmp;exact Workspace).
destruct Workspace as [A B Q X Y T Ra Rb Aa Ab Al Rq Ar Br Qa Qb AB Sx Sy St].
destruct(pass_rotation_run _ _ _ _ (reached_root euclid_pass s) Run) as (u & last & Path & _ & Rot & _).
destruct(pass_supplies_rotation _ _ M Arrays Path) as (n & Inputs).
assert(Registers:forall key,In key workspace_keys ->
FLOOKUP(locals u)key=FLOOKUP(locals s)key /\FLOOKUP(locals t)key=FLOOKUP(locals last)key /\memory t=memory last)
by (intros key In;exact(pass_registers s t u last key In Path Run Rot)).
assert(Enter:forall key w,In key workspace_keys ->has_word s key w ->has_word u key w)
by (intros key w In;unfold has_word;rewrite(proj1(Registers key In));trivial).
assert(Exit:forall key w,In key workspace_keys ->has_word last key w ->has_word t key w)
by (intros key w In;unfold has_word;rewrite(proj1(proj2(Registers key In)));trivial).
Ltac workspace_key := cbn [workspace_keys List.map In];auto 7.
destruct(rotated_operands u last a b qb x y tmp n Inputs
(Enter (strlit "r0") _ ltac:(workspace_key) A) (Enter (strlit "r1") _ ltac:(workspace_key) B) (Enter (strlit "q") _ ltac:(workspace_key) Q)
(Enter (strlit "s0") _ ltac:(workspace_key) X) (Enter (strlit "s1") _ ltac:(workspace_key) Y) (Enter (strlit "tmp") _ ltac:(workspace_key) T) Br (proj2(proj2 St)) Rot)
as (At & Bt & Qt & Xt & Yt & Tt & Rb' & Ra').
pose proof(proj2(proj2(Registers (strlit "r0") ltac:(workspace_key)))) as Mem.
assert(Cells:forall base,stable_coefficients last t base) by (intros base j k J K;unfold coefficient_cell;rewrite Mem;reflexivity).
pose proof(proj1(evaluate_invariants _ _ _ _ Run)) as Dom.
constructor;try assumption;try solve[eapply Exit;[workspace_key|assumption]].
- exact(stable_reduced_array last t b (Cells b) Rb').
- exact(stable_reduced_array last t a (Cells a) Ra').
- unfold accessible_coefficients;rewrite Dom;exact Ab.
- unfold accessible_coefficients;rewrite Dom;exact Aa.
- unfold separated_ranges in *;tauto.
- apply scratch_swapped;exact Sy.
- apply scratch_swapped;exact St.
- apply scratch_swapped;exact Sx.
Qed.
End Qz332.

Module Qz333.
Import Base.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz3 Qz5 Qz1 Qz3c Qz60 Qz13b Qz122 Qz139 Qz13a Qz13c Qz13d.
Open Scope N_scope.
Import Ast.
Import Qz1cd Qz7e Qz14a Qz1d4 Qz149 Qzce Qzbe.
Import Qz1d6 Qz1cf Qz7b Qz10 Qzc Qz17.
Import Qz191 Qz3c Qz2fa.
Import extra.
Import Qz2fb Qz3e Qzba Qzbd.
Import Qz2fc Qz1d3 Qz14a Qz1cf Qz1d4 Qz138 Qz12e Qz108 Qz105 Qz133.
Import Qz301 Qz123 Qz52 Qz3d Qz12a Qz12f Qze2 Qz12d Qze4 Qz102 Qz64 Qz132.
Import lemmas.
Import Qz32b Qz32c.
Import Qz32d.
Import alignment.
Import Qz32e Qz330 Qz32d.
Import Qz331.
Import alignment.
Import Qz332 Qz329 Qz328.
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
End Qz333.

Module Qz334.
Import Base.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz3 Qz5 Qz1 Qz3c Qz60 Qz13b Qz122 Qz139 Qz13a Qz13c Qz13d.
Open Scope N_scope.
Import Ast.
Import Qz1cd Qz7e Qz14a Qz1d4 Qz149 Qzce Qzbe.
Import Qz1d6 Qz1cf Qz7b Qz10 Qzc Qz17.
Import Qz191 Qz3c Qz2fa.
Import extra.
Import Qz2fb Qz248 Qz11.
Import Qz32f Qz2ff Qz17 Qz7b.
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
End Qz334.

Module Qz335.
Import Base.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz3 Qz5 Qz1 Qz3c Qz60 Qz13b Qz122 Qz139 Qz13a Qz13c Qz13d.
Open Scope N_scope.
Import Ast.
Import Qz1cd Qz7e Qz14a Qz1d4 Qz149 Qzce Qzbe.
Import Qz1d6 Qz1cf Qz7b Qz10 Qzc Qz17.
Import Qz191 Qz3c Qz2fa.
Import extra.
Import Qz2fb Qz3e Qzba Qzbd.
Import Qz2fc Qz1d3 Qz14a Qz1cf Qz1d4 Qz138 Qz12e Qz108 Qz105 Qz133.
Import Qz301 Qz123 Qz52 Qz3d Qz12a Qz12f Qze2 Qz12d Qze4 Qz102 Qz64 Qz132.
Import lemmas.
Import Qz32b Qz32c.
Import Qz32d.
Import alignment.
Import Qz32e Qz330 Qz32d.
Import Qz331.
Import alignment.
Import Qz332 Qz32f Qz248 Qz300 Qz7d Qz11.




Definition inverse_driver_mark (p:prog 64):=match p with Seq (While (Const _) _) _=>true|_=>false end.
Definition inverse_driver:=match normal_tail inverse_driver_mark (strlit "unused") Qz300.inverse_body with Some p=>p|None=>panLang.Skip end.
Definition inverse_finish:=match inverse_driver with Seq _ q=>q|_=>panLang.Skip end.
Example driver_shape:inverse_driver=Seq euclid_outer inverse_finish.
Proof. reflexivity. Qed.
Example driver_path:normal_tail inverse_driver_mark (strlit "unused") Qz300.inverse_body=Some inverse_driver.
Proof. reflexivity. Qed.
Abbreviation init_quote:=(normal_quote(normal_lookup scalar_table)(before_mark inverse_driver_mark Qz300.inverse_body)).
Abbreviation finish_quote:=(counted_quote(normal_lookup scalar_table) 2 inverse_finish).
Definition init_cost:=14187748937359.
Definition finish_cost:=6125082604576892342248509215993836814691.
Example init_finish_prices:(init_quote,finish_quote)=(Some init_cost,Some finish_cost).
Proof. vm_compute;reflexivity. Qed.
Local Opaque euclid_outer inverse_finish source_work evaluate normal_lookup scalar_table.


Import Qz334.
End Qz335.

Module Qz336.
Import Base.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz3 Qz5 Qz1 Qz3c Qz60 Qz13b Qz122 Qz139 Qz13a Qz13c Qz13d.
Open Scope N_scope.
Import Ast.
Import Qz1cd Qz7e Qz14a Qz1d4 Qz149 Qzce Qzbe.
Import Qz1d6 Qz1cf Qz7b Qz10 Qzc Qz17.
Import Qz191 Qz3c Qz2fa.
Import extra.
Import Qz2fb Qz3e Qzba Qzbd.
Import Qz2fc Qz1d3 Qz14a Qz1cf Qz1d4 Qz138 Qz12e Qz108 Qz105 Qz133.
Import Qz301 Qz123 Qz52 Qz3d Qz12a Qz12f Qze2 Qz12d Qze4 Qz102 Qz64 Qz132.
Import lemmas.
Import Qz32b Qz32c.
Import Qz32d.
Import alignment.
Import Qz32e Qz330 Qz32d.
Import Qz331.
Import alignment.
Import Qz332 Qz329 Qz328.
Import Parameters.
Import Qz335 Qz5f Qz1ad Qz333 Qz334.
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
End Qz336.

Module Qz337.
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
Import Qz3 Qz5 Qz1 Qza7 Qz29a Qz4d Qz4c Qz1b Qz60 Qz3c.
Open Scope N_scope.
Local Opaque evaluate.
Import Qz29b Qz19 Qz14f Qz7f Qz46 Qz8c.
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






Import Qz49 Qz61 Qza8.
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
End Qz337.

Module Qz338.
Import Base.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz3 Qz5 Qz1 Qz3c Qz60 Qz13b Qz122 Qz139 Qz13a Qz13c Qz13d.
Open Scope N_scope.
Import Ast.
Import Qz1cd Qz7e Qz14a Qz1d4 Qz149 Qzce Qzbe.
Import Qz1d6 Qz1cf Qz7b Qz10 Qzc Qz17.
Import Qz191 Qz3c Qz2fa.
Import extra.
Import Qz2fb Qz3e Qzba Qzbd.
Import Qz2fc Qz1d3 Qz14a Qz1cf Qz1d4 Qz138 Qz12e Qz108 Qz105 Qz133.
Import Qz301 Qz123 Qz52 Qz3d Qz12a Qz12f Qze2 Qz12d Qze4 Qz102 Qz64 Qz132.
Import lemmas.
Import Qz138 Qz329 Qz64 Qz122 Qz80 Qzdd Qz108 Qz4c.
Local Opaque evaluate.
Import Qz29b Qz32a Qz328 Qz333 Qz29a Qz335 Qz336 Qz8c Qz46 Qza8.
Import alignment.
Import Qz337 Qz14f Qza4.
Import Qz277 Qz300 Qz7d Qz265 Qz31 Qz2 Qz6 Qz8e Qz7f Qz25d Qz90 Qz13e.








Definition paid_pair_limit:=5881.
End Qz338.

Module Qz339.
Import Base.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz3 Qz5 Qz1 Qz3c Qz60 Qz13b Qz122 Qz139 Qz13a Qz13c Qz13d.
Open Scope N_scope.
Import Ast.
Import Qz1cd Qz7e Qz14a Qz1d4 Qz149 Qzce Qzbe.
Import Qz1d6 Qz1cf Qz7b Qz10 Qzc Qz17.
Import Qz191 Qz3c Qz2fa.
Import extra.
Import Qz2fb Qz3e Qzba Qzbd.
Import Qz2fc Qz1d3 Qz14a Qz1cf Qz1d4 Qz138 Qz12e Qz108 Qz105 Qz133.
Import Qz301 Qz123 Qz52 Qz3d Qz12a Qz12f Qze2 Qz12d Qze4 Qz102 Qz64 Qz132.
Import lemmas.
Import Qz138 Qz329 Qz64 Qz122 Qz80 Qzdd Qz108 Qz4c.
Local Opaque evaluate.
Import Qz29b Qz32a Qz328 Qz333 Qz29a Qz335 Qz336 Qz8c Qz46 Qza8.
Import alignment.
Import Qz337 Qz14f Qza4.
Import Qz277 Qz300 Qz7d Qz265 Qz31 Qz2 Qz6 Qz8e Qz7f Qz25d Qz90 Qz13e.
Import Qz338.
Definition pre_pair:=function_body guestFn_pre_alt_bn128_pairing_check.
Definition bind_result:=match pre_pair with Dec _ _ _ (Dec _ _ _ (DecCall _ _ _ _ (Seq _ (Seq _ p))))=>p|_=>panLang.Skip end.
Definition length_guard:=match pre_pair with Dec _ _ _ (Dec _ _ _ (DecCall _ _ _ _ (Seq _ (Seq p _))))=>p|_=>panLang.Skip end.
End Qz339.

Module Qz33a.
Import Base.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz3 Qz5 Qz1 Qz3c Qz60 Qz13b Qz122 Qz139 Qz13a Qz13c Qz13d.
Open Scope N_scope.
Import Ast.
Import Qz1cd Qz7e Qz14a Qz1d4 Qz149 Qzce Qzbe.
Import Qz1d6 Qz1cf Qz7b Qz10 Qzc Qz17.
Import Qz191 Qz3c Qz2fa.
Import extra.
Import Qz2fb Qz3e Qzba Qzbd.
Import Qz2fc Qz1d3 Qz14a Qz1cf Qz1d4 Qz138 Qz12e Qz108 Qz105 Qz133.
Import Qz301 Qz123 Qz52 Qz3d Qz12a Qz12f Qze2 Qz12d Qze4 Qz102 Qz64 Qz132.
Import lemmas.
Import Qz138 Qz329 Qz64 Qz122 Qz80 Qzdd Qz108 Qz4c.
Local Opaque evaluate.
Import Qz29b Qz32a Qz328 Qz333 Qz29a Qz335 Qz336 Qz8c Qz46 Qza8.
Import alignment.
Import Qz337 Qz14f Qza4.
Import Qz277 Qz300 Qz7d Qz265 Qz31 Qz2 Qz6 Qz8e Qz7f Qz25d Qz90 Qz13e.
Import Qz338.
Definition pairing_check:=function_body guestFn_bn254_pairing_check.
Definition pair_body:=match first_while pairing_check with Some(While _ p)=>p|_=>panLang.Skip end.
Definition pair_guard:=Cmp asm.Lower (Var Local(strlit "i")) (Var Local(strlit "n_pairs")):exp 64.
Definition pair_loop:=While pair_guard pair_body.




Abbreviation iteration_quote:=(normal_quote(normal_lookup scalar_table) pair_body).
Import Qz248 Qz32f Qz334.
Definition pair_iteration_cost:=1309720288254072318578631282303176487215519498.
Definition pair_driver_mark (p:prog 64):=match p with Seq(While _ _) _=>true|_=>false end.
Definition pair_driver:=match normal_tail pair_driver_mark (strlit "n_pairs") pairing_check with Some p=>p|None=>panLang.Skip end.
Definition pair_finish:=match pair_driver with Seq _ q=>q|_=>panLang.Skip end.






Abbreviation prefix_quote:=(normal_quote(normal_lookup scalar_table)(before_mark pair_driver_mark pairing_check)).
Abbreviation finish_quote:=(normal_quote(normal_lookup(inverse_table Qz300.inverse_cost))pair_finish).
Import Qzbc Qz7c.
Definition pair_prefix_cost:=5180919557135.
Definition pair_finish_cost:=7094887353231421776903066116751113958866061.


Example checked_prefix:prefix_quote=Some pair_prefix_cost.
Proof. vm_compute;reflexivity. Qed.


Definition pair_loop_cost_at count:=statement_steps pair_loop+(statement_steps pair_loop+pair_iteration_cost)*count.
Definition pair_loop_cost:=pair_loop_cost_at paid_pair_limit.
Definition pair_check_cost_at count:=pair_prefix_cost+pair_loop_cost_at count+pair_finish_cost.
Definition paid_check_cost:=pair_check_cost_at paid_pair_limit.







Local Opaque pair_body statement_steps normal_lookup scalar_table source_work ranked_fine_work.


Local Opaque pair_loop pair_finish evaluate source_work.
End Qz33a.

Module Qz33b.
Import Base.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz3 Qz5 Qz1 Qz3c Qz60 Qz13b Qz122 Qz139 Qz13a Qz13c Qz13d.
Open Scope N_scope.
Import Ast.
Import Qz1cd Qz7e Qz14a Qz1d4 Qz149 Qzce Qzbe.
Import Qz1d6 Qz1cf Qz7b Qz10 Qzc Qz17.
Import Qz191 Qz3c Qz2fa.
Import extra.
Import Qz2fb Qz3e Qzba Qzbd.
Import Qz2fc Qz1d3 Qz14a Qz1cf Qz1d4 Qz138 Qz12e Qz108 Qz105 Qz133.
Import Qz301 Qz123 Qz52 Qz3d Qz12a Qz12f Qze2 Qz12d Qze4 Qz102 Qz64 Qz132.
Import lemmas.
Import Qz138 Qz329 Qz64 Qz122 Qz80 Qzdd Qz108 Qz4c.
Local Opaque evaluate.
Import Qz29b Qz32a Qz328 Qz333 Qz29a Qz335 Qz336 Qz8c Qz46 Qza8.
Import alignment.
Import Qz337 Qz14f Qza4.
Import Qz277 Qz300 Qz7d Qz265 Qz31 Qz2 Qz6 Qz8e Qz7f Qz25d Qz90 Qz13e.
Import Qz33a Qz338 Qz263 Qz276 Qz264.
Definition paid_pair_table:=(inverse_table Qz300.inverse_cost) |+ (strlit "bn254_pairing_check",paid_check_cost).
Definition paid_pre_table:=add_counted_call paid_pair_table (strlit "pre_alt_bn128_pairing_check").
Abbreviation paid_dispatch_quote:=(import_quote modexp_table paid_pre_table (strlit "pre_alt_bn128_pairing_check") pre_body).
Import Qz339 Qz5f.
Definition paid_dispatch_cost:=39809379277935734712148267198675288452418250709401114605982490.










Local Opaque normal_lookup guest_table paid_check_cost paid_pair_table paid_pre_table paid_dispatch_cost.


Import Qz2a2 Qzf9 Qz2a1.
Import GasLimit.
End Qz33b.

Module Qz33c.
Import Base.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz191 Qz7e Qz338 Qz339 Qz33b Qz7f Qz5 Qz1 Qz17 Qz149.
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

Import Qz1a3 Qz90.
End Qz33c.

Module Qz33d.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import asm.
Import panLang.
Import panSem panProps.
Import Qz1 Qz2 Qzb Qz17 Qz1f Qz23 Qz20 Qz31 Qz32.
Open Scope N_scope.

Import Parameters SourceSemantics.
Import string.
Import mlstring.
Import Qz5 Qz3 Qz0.
Import Ast.

Import Qz13 Qz7 Qz8 Qza Qz9 Qz2a Qzb.
Import Qz3f Qz2fe Qz60 Qz40 Qz1b Qz3c Qz49.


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

Import Qze6.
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

Import Qzc Qz10 Qz7c Qz1a0.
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

Import Qzc3 Qzc2 Qzd2 Qzfe Qzbc Qz7d Qz7b.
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
End Qz33d.

Module Qz33e.
Import Base.
Import words.
Import lemmas.
Import Qz80.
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
End Qz33e.

Module Qz33f.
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
Import Qz33d Qz33e Qz3 Qz1 Qz13 Qzdd Qz60 Qz5 Qz80 Qz2fe.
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
intros Q I Bits;cbn [q_update eval Qz2fe.local_arg Qz7.local_arg extra.OPT_MMAP];rewrite Q,I.
assert(Lt:(dimindex 64<=?w2n i)=false) by (apply N.leb_gt;exact Bits).
cbn [ValWord wordLang.word_sh];unfold wordLang.word_sh;rewrite Lt,Bool.andb_false_r.
change (Some(ValWord(word_or q (word_or (word_lsl(n2w 1)(w2n i))(n2w 0))))=Some(ValWord(n2w(N.lor(w2n q)(2^w2n i))))).
rewrite or_zero_64,word_lsl_n2w;change(dimindex 64-1) with 63;destruct(N.ltb_spec 63 (w2n i));[lia|].
unfold word_or;rewrite w2n_n2w,N.mul_1_l,N.mod_small;[reflexivity|change(2^w2n i<2^64);apply N.pow_lt_mono_r;lia].
Qed.
End Qz33f.
