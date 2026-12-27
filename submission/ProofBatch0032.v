From Candidate Require Import ProofBatch0000 ProofBatch0014 ProofBatch0031 ProofBatch0024 ProofBatch0008 ProofBatch0004 ProofBatch0005 ProofBatch0028 ProofBatch0007 ProofBatch0023 ProofBatch0010 ProofBatch0029 ProofBatch0017 ProofBatch0003 ProofBatch0026 ProofBatch0006 ProofBatch0018 ProofBatch0009 ProofBatch0011 ProofBatch0001 ProofBatch0022 ProofBatch0030 ProofBatch0025 ProofBatch0015 ProofBatch0019 ProofBatch0016 ProofBatch0012 ProofBatch0013.
From Galette Require Base Classical.
From Galette.HOL.src.n_bit Require words alignment.
From Galette.HOL.src.finite_maps Require finite_map alist.
From Galette.HOL.src.list.src.list Require extra.
From Galette.HOL.src.string Require string.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.cakeml.pancake Require panLang.
From Galette.cakeml.pancake.semantics Require panSem panProps.
From InitE.Guest Require Ast.
From Galette.HOL.src.n_bit.words Require lemmas.
From Galette.cakeml.compiler.encoders.asm Require asm.
From InitE.InitE Require Parameters SourceSemantics.
From Galette.HOL.src.coretypes Require option.
From Galette.cakeml.compiler.backend.proofs Require stack_removeProof.

Module QaRq.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QU.
Open Scope N_scope.
Import QbT9.
Import QblG QpL QbUa.
Import QG Qb7y Qbup QaB0 QaOE Qf4 QQ.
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
code s=guest_table ->QJ.entry_call s f args b ls sh ->check_keys(for_callee f)b=true.
Proof.
intros C (vs & _ & Look & _);unfold lookup_code in Look;rewrite C in Look.
destruct(FLOOKUP guest_table f) as [[ps [p rt]]|] eqn:D;[|discriminate Look].
lazymatch type of Look with (if ?ok then _ else _)=_=>destruct ok in Look end;[|discriminate Look].
injection Look as <- _ _;exact(key_function_checked _ _ _ _ D).
Qed.
Lemma key_callee_state {F} (start s:state 64 F) tag kind f args b ls sh:
code start=guest_table ->reached QG.entry_call start(Call kind f args)s ->
key_holds tag s ->allow_insert tag f args=true ->QJ.entry_call s f args b ls sh ->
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
reached QG.entry_call start p s ->reached_key_fact p s.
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
reached QG.entry_call start (function_body guestFn__mpt_insert_node)s ->
key_holds InsertEntry s.
Proof.
intros C Site;destruct(installed_keys start _ s C Site) as (tag & Syn & K).
assert(Sound:forall p,check_keys tag p=true ->insertion_signature p=true ->match tag with InsertEntry=>true|_=>false end=true).
{ intros p Q Sig;destruct p;cbn [check_keys] in Q;apply andb_true_iff in Q as [Mark _];rewrite Sig in Mark;exact Mark. }
pose proof(Sound _ Syn body_marked) as Mark;destruct tag;try discriminate Mark;exact K.
Qed.
End QaRq.

Module Qa5m.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qae Qat QN QU.
Open Scope N_scope.
Import panLang.
Import QeU QkT QaT QgP QbP QdS QbV QQ.
Import QT.
Import Qhn QaB QjG Qiv Qig.
Import Qkm Qhc QJ QkQ QgJ Qk2 QjO Qi5 Qje Qhg QaF QcG.
Local Opaque evaluate.
Import Qg7 Qau QeC.
Import Ast.
Import QblG QaRq Qj5 QG Qabn.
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
End Qa5m.

Module Qbby.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qae Qat QN QU.
Open Scope N_scope.
Import panLang.
Import QeU QkT QaT QgP QbP QdS QbV QQ.
Import QT.
Import Qhn QaB QjG Qiv Qig.
Import Qkm Qhc QJ QkQ QgJ Qk2 QjO Qi5 Qje Qhg QaF QcG.
Local Opaque evaluate.
Import Qg7 Qau QeC.
Import Ast.
Import QblG QaRq Qj5 QG Qabn.
Import alist.
Import Qa5m Qaf.
Local Opaque guest_table.








Definition payload_room {F} root (start:state 64 F):=forall s,reached root start fill_buffer s ->mapped s ->
forall n,has_word s(strlit "payload")n ->w2n n+9<dimword 64.
End Qbby.

Module Qc7t.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qae Qat QN QU.
Open Scope N_scope.
Import panLang.
Import QeU QkT QaT QgP QbP QdS QbV QQ.
Import QT.
Import Qhn QaB QjG Qiv Qig.
Import Qkm Qhc QJ QkQ QgJ Qk2 QjO Qi5 Qje Qhg QaF QcG.
Local Opaque evaluate.
Import Qg7 Qau QeC.
Import Ast.
Import QblG QaRq Qj5 QG Qabn.
Import alist.
Import Qa5m Qaf.
Local Opaque guest_table.
Import Qbby.
Section HeaderPost.
Context {F:Type}.
Variable post:state 64 F->Prop.
Hypothesis installed:forall (s u:state 64 F) k f args b ls rt val,
code s=guest_table ->measures_header k f args=true ->QJ.entry_call s f args b ls rt ->
evaluate(b,set_locals ls(dec_clock s))=(Some(panSem.Return val),u) ->
post(set_var k val(set_locals(locals s)u)).






End HeaderPost.
End Qc7t.

Module QbgV.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qae Qat QN QU.
Open Scope N_scope.
Import panLang.
Import QeU QkT QaT QgP QbP QdS QbV QQ.
Import QT.
Import Qhn QaB QjG Qiv Qig.
Import Qkm Qhc QJ QkQ QgJ Qk2 QjO Qi5 Qje Qhg QaF QcG.
Local Opaque evaluate.
Import Qg7 Qau QeC.
Import Ast.
Import QblG QaRq Qj5 QG Qabn.
Import alist.
Import Qa5m Qaf.
Local Opaque guest_table.
Import Qbby.
Import Qc7t.
Import lemmas.




Lemma fill_add_word {F} (s:state 64 F) a b:has_word s(strlit "hl")a ->has_word s(strlit "payload")b ->
eval s fill_bytes=Some(ValWord(a+b)%w).
Proof. intros A B;unfold fill_bytes;cbn [eval extra.OPT_MMAP];rewrite A,B;
change(Some(@ValWord 64(a+(b+n2w 0))%w)=Some(ValWord(a+b)%w));rewrite(proj1 WORD_ADD_0);reflexivity. Qed.
End QbgV.

Module QaYO.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qae Qat QN QU.
Open Scope N_scope.
Import panLang.
Import QeU QkT QaT QgP QbP QdS QbV QQ.
Import QT.
Import Qhn QaB QjG Qiv Qig.
Import Qkm Qhc QJ QkQ QgJ Qk2 QjO Qi5 Qje Qhg QaF QcG.
Local Opaque evaluate.
Import Qg7 Qau QeC.
Import Ast.
Import Qabn QkU Qj5 QbgV.
Import lemmas.
Definition prepend_header:=DecCall(strlit "hl")One(strlit "rlp_list_header_len")[Var Local payload_key]fill_buffer.
End QaYO.

Module QauL.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qae Qat QN QU.
Open Scope N_scope.
Import panLang.
Import QeU QkT QaT QgP QbP QdS QbV QQ.
Import QT.
Import Qhn QaB QjG Qiv Qig.
Import Qkm Qhc QJ QkQ QgJ Qk2 QjO Qi5 Qje Qhg QaF QcG.
Local Opaque evaluate.
Import Qg7 Qau QeC.
Import Ast.
Import Qda Qgb Qj5.
Import lemmas.
Import QaM.
Import alist.
Import panProps.
Import QbQ QiY QlD Qkn QaI QeR QdQ.
Import asm.
Import QkU Qaj QaC Qaq Qa8.
Import Ql4 Qmv.
Import Qgt QaZ Qa1 Qig Qd0 Qci Qld QjD Qag Qjh.
Definition scan_choices:=match rlp_walk with Dec _ _ _ (Dec _ _ _ (Dec _ _ _ (Dec _ _ _ (Seq p _))))=>p|_=>panLang.Skip end.
Definition needs_readers:=[strlit "_node_needs_rlp"].
Lemma scan_readonly {F} p (s t:state 64 F) r:arithmetic_body (reader_env needs_readers) p=true ->
code s=guest_table ->evaluate(p,s)=(r,t) ->memory t=memory s.
Proof.
intros Q C E;refine(f_equal fst(arithmetic_body_sound _ (checked_readers_sound needs_readers _) p Q s t r C E));vm_compute;reflexivity.
Qed.
Lemma scan_returns_index {F} (s t:state 64 F):
evaluate(While child_guard child_step,s)=(None,t) ->exists i,has_word t(strlit "i")i.
Proof.
remember(clock s) as fuel eqn:Fuel;revert s t Fuel;induction fuel as [fuel IH] using(well_founded_induction N.lt_wf_0).
intros s t Fuel E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E.
destruct(eval s child_guard) as [[[w]| | ]|] eqn:G;try discriminate E.
destruct(negb(bool_decide(w=n2w 0))) eqn:Active.
- destruct(clock s=?0) eqn:Empty;[discriminate|apply N.eqb_neq in Empty];rewrite fix_clock_evaluate in E.
destruct(evaluate(child_step,dec_clock s)) as [[r|] mid] eqn:Step.
{ pose proof(ordinary_or_raise_sound child_step eq_refl _ _ _ Step) as Ordinary;destruct r;contradiction || discriminate E. }
pose proof(evaluate_clock _ _ _ _ Step) as Bound;cbn [clock dec_clock set_clock] in Bound.
exact(IH (clock mid) ltac:(lia) mid t eq_refl E).
- injection E as <-;unfold child_guard,truth_word,child_limit in G;cbn [local_arg eval extra.OPT_MMAP] in G.
destruct(FLOOKUP(locals s)(strlit "i")) as [[[i]| |]|] eqn:L;try discriminate G;exists i;exact L.
Qed.

Theorem scan_frame_cell {F} (s t:state 64 F) top a:
code s=guest_table ->has_word s(strlit "top")top ->a<>(top+n2w 16)%w ->
evaluate(scan_choices,s)=(None,t) ->memory t a=memory s a.
Proof.
intros Code Top Away E.
destruct(if_normal_side _ _ _ _ _ E) as [Ext|Other].
- destruct(if_normal_side _ _ _ _ _ Ext) as [Take|Skip];[|rewrite evaluate_eqn in Skip;cbn [evaluate_body] in Skip;injection Skip as <-;reflexivity].
destruct(seq_done _ _ _ _ Take) as (u & Store & Tail).
lazymatch type of Tail with evaluate(?p,_)=_=>rewrite(scan_readonly p u t None eq_refl (eq_trans(evaluate_code_invariant _ _ _ _ Store) Code) Tail) end.
exact(proj2(proj2(stored_word s u _ (panLang.Const(n2w 1)) _ (n2w 1) (increment_eval s _ top (n2w 16) Top) eq_refl Store)) a Away).
- destruct(if_normal_side _ _ _ _ _ Other) as [Take|Skip];[|rewrite evaluate_eqn in Skip;cbn [evaluate_body] in Skip;injection Skip as <-;reflexivity].
destruct(normal_decl _ _ _ _ _ _ Take) as (v & u & Read & Run & ->).
destruct(seq_done _ _ _ _ Run) as (mid & Loop & Store).
lazymatch type of Loop with evaluate(_,?st)=_=>set(entry:=st) in * end.
change(evaluate(While child_guard child_step,entry)=(None,mid)) in Loop.
destruct(scan_returns_index entry mid Loop) as (i & Idx).
assert(T:has_word mid(strlit "top")top).
{ unfold has_word;rewrite(framed_sound (strlit "top")(While child_guard child_step) eq_refl _ _ _ Loop I).
unfold entry;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Top. }
change(memory u a=memory s a);rewrite(proj2(proj2(stored_word mid u _ (Var Local(strlit "i")) _ i (increment_eval mid _ top (n2w 16) T) Idx Store)) a Away).
rewrite(scan_readonly (While child_guard child_step) entry mid None eq_refl Code Loop);reflexivity.
Qed.

Import Qeh QZ QaI.
End QauL.

Module QlJ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qae Qat QN QU.
Open Scope N_scope.
Import panLang.
Import QeU QkT QaT QgP QbP QdS QbV QQ.
Import QT.
Import Qhn QaB QjG Qiv Qig.
Import Qkm Qhc QJ QkQ QgJ Qk2 QjO Qi5 Qje Qhg QaF QcG.
Local Opaque evaluate.
Import Qg7 Qau QeC.
Import Ast.
Import Qda Qgb Qj5.
Import lemmas.
Import QaM.
Import alist.
Import panProps.
Import QbQ QiY QlD Qkn QaI QeR QdQ.
Import asm.
Import QkU QjD Qag.
Import Qmv Qabn.
Import Qld QaYO Qci.
Import Ql4.
Import QgB QaZ Qk5 Qme QauL QhA.
Lemma finish_lookup_fields:FLOOKUP guest_table(strlit "_node_rlp_finish")=Some([(strlit "fr",One);(strlit "node",One)],(function_body guestFn__node_rlp_finish,One)).
Proof. vm_compute;reflexivity. Qed.
Local Opaque guest_table.



Definition branch_select:=match scan_choices with If _ _ p=>p|_=>panLang.Skip end.
End QlJ.

Module Qlz.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qae Qat QN QU.
Open Scope N_scope.
Import panLang.
Import QeU QkT QaT QgP QbP QdS QbV QQ.
Import QT.
Import Qhn QaB QjG Qiv Qig.
Import Qkm Qhc QJ QkQ QgJ Qk2 QjO Qi5 Qje Qhg QaF QcG.
Local Opaque evaluate.
Import Qg7 Qau QeC.
Import Ast.
Import Qda Qgb Qj5.
Import lemmas.
Import QaM.
Import alist.
Import panProps.
Import QbQ QiY QlD Qkn QaI QeR QdQ.
Import asm.
Import QkU Qaj QaC Qaq Qa8.
Import Ql4 Qmv.
Import Qgt QaZ Qa1 Qig Qd0 Qci QjD Qag Qjh.
Import Qa6 QZ.
Import Qer QlY QlS Qld.
Import Parameters.
Import Qk5 Qmi Qmh QmW Qmk.
Import Qmr.
Local Opaque guest_table.
Import QlO Qmm QhJ.
Import QmI.
Local Opaque guest_table.
Import Ql8 ProtectedGlobal Qj0 Qeh QaW.
Import Qmo QlJ QhA.
Definition root_setup := match function_body guestFn__node_rlp_fill with
| DecCall _ _ _ _ (DecCall _ _ _ _ (Seq a (Seq b (Seq c (Seq d _))))) =>
Seq a (Seq b (Seq c d))
| _ => panLang.Skip end.

Example setup_keeps_scratch :
call_global_check (strlit "scratch_ptr") (preserves_key (strlit "scratch_ptr") 16) root_setup=true.
Proof. vm_compute;reflexivity. Qed.

Theorem packed_root_entry {F} (s t:state 64 F) fr node hp:
code s=guest_table ->has_word s(strlit "fr")fr ->has_word s(strlit "node")node ->
FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord fr) ->
FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->
w2n hp<=w2n heap_limit ->scratchStart<=w2n fr ->w2n fr+48<=scratchEnd ->
evaluate(root_setup,s)=(None,t) ->
packed_walk (set_var top_key (ValWord fr) t) fr [fr] /\
memory t(fr+n2w 8)%w=panSem.Word node /\has_word t(strlit "fr")fr.
Proof.
intros C Fr Node Sp Hp Fit Low Room Run.
pose proof(full_globals_sound _ _ (preserves_key_sound _ 16) root_setup setup_keeps_scratch s t _ C Run) as Scratch.
assert(FrT:has_word t(strlit "fr")fr) by(unfold has_word;rewrite(framed_sound (strlit "fr") root_setup eq_refl _ _ _ Run Logic.I);exact Fr).
destruct(seq_done _ _ _ _ Run) as (x & A & R1).
destruct(seq_done _ _ _ _ R1) as (y & B & R2).
destruct(seq_done _ _ _ _ R2) as (u & D & Call).
destruct(header_store s x _ fr 0 (panLang.Const(n2w 0)) (n2w 0) Fr eq_refl A) as (Lx & Gx & Mx).
assert(Fx:has_word x(strlit "fr")fr) by(unfold has_word;rewrite Lx;exact Fr).
assert(Nx:has_word x(strlit "node")node) by(unfold has_word;rewrite Lx;exact Node).
destruct(header_store x y _ fr 8 (Var Local(strlit "node")) node Fx Nx B) as (Ly & Gy & My).
assert(Fy:has_word y(strlit "fr")fr) by(unfold has_word;rewrite Ly,Lx;exact Fr).
destruct(header_store y u _ fr 16 (panLang.Const(n2w 0)) (n2w 0) Fy eq_refl D) as (Lu & Gu & Mu).
destruct(ordinary_call_exit _ _ _ _ _ Call Logic.I) as (vs & p & ls & sh & ret & z & Args & Look & Exec & _ & ->).
cbn [extra.OPT_MMAP eval] in Args;rewrite Lu,Ly,Lx,Fr,Node in Args;injection Args as <-.
assert(Cu:code u=guest_table) by(rewrite(evaluate_code_invariant _ _ _ _ D),(evaluate_code_invariant _ _ _ _ B),(evaluate_code_invariant _ _ _ _ A);exact C).
change(lookup_code(code u)(strlit "_node_rlp_begin")[ValWord fr;ValWord node]=Some(p,(ls,sh))) in Look.
unfold lookup_code in Look;rewrite Cu,begin_lookup_fields in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Exec with evaluate(_,?st)=_=>set(entry:=st) in * end.
assert(FE:has_word entry(strlit "fr")fr) by(unfold entry,has_word;cbn [set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(HE:FLOOKUP(globals entry)(strlit "heap_ptr")=Some(ValWord hp)) by(change(FLOOKUP(globals u)(strlit "heap_ptr")=Some(ValWord hp));rewrite Gu,Gy,Gx;exact Hp).
pose proof(begin_preserves_separated entry z hp fr ret Cu HE Fit FE Exec) as Rest.
assert(End:w2n fr+48<=dimword 64) by(unfold scratchEnd in Room;change(w2n fr+48<=18446744073709551616);lia).
assert(Lo:w2n heap_limit<=w2n fr) by(exact Low).
assert(Cells:forall off,off=0 \/off=8 ->memory z(fr+n2w off)%w=memory u(fr+n2w off)%w).
{ intros off Alt;apply Rest;try(unfold outside_compact_heap;right;rewrite frame_slot_offset by lia;lia);
intro Eq;apply(f_equal w2n) in Eq;rewrite !frame_slot_offset in Eq by lia;lia. }
assert(Sep:forall i j, i<48 ->j<48 ->i<>j ->(fr+n2w i)%w<>(fr+n2w j)%w).
{ intros i j I J N Eq;apply(f_equal w2n) in Eq;rewrite !frame_slot_offset in Eq by lia;lia. }
assert(Root:memory z fr=panSem.Word(n2w 0)).
{ rewrite <-((proj1 WORD_ADD_0) fr) at 1;rewrite Cells by auto;rewrite Mu,My,Mx.
destruct(decide _) as [Bad|_];[exfalso;exact(Sep 0 16 ltac:(lia) ltac:(lia) ltac:(lia) Bad)|].
destruct(decide _) as [Bad|_];[exfalso;exact(Sep 0 8 ltac:(lia) ltac:(lia) ltac:(lia) Bad)|].
destruct(decide _);congruence. }
assert(Child:memory z(fr+n2w 8)%w=panSem.Word node).
{ rewrite Cells by auto;rewrite Mu,My.
destruct(decide _) as [Bad|_];[exfalso;exact(Sep 8 16 ltac:(lia) ltac:(lia) ltac:(lia) Bad)|].
destruct(decide _);congruence. }
split;[|exact(conj Child FrT)].
split;[exact(eq_trans Scratch Sp)|split;[exact Low|split]].
- unfold has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
- split;[lia|split;[intro Eq;rewrite Eq in Low;change(2952790016<=0) in Low;lia|exact(conj Root Room)]].
Qed.
End Qlz.

Module QkZ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qae Qat QN QU.
Open Scope N_scope.
Import panLang.
Import QeU QkT QaT QgP QbP QdS QbV QQ.
Import QT.
Import Qhn QaB QjG Qiv Qig.
Import Qkm Qhc QJ QkQ QgJ Qk2 QjO Qi5 Qje Qhg QaF QcG.
Local Opaque evaluate.
Import Qg7 Qau QeC.
Import Ast.
Import Qda Qgb Qj5.
Import lemmas.
Import QaM.
Import alist.
Import panProps.
Import QbQ QiY QlD Qkn QaI QeR QdQ.
Import asm.
Import QkU Qaj QaC Qaq Qa8.
Import Ql4 Qmv.
Import Qgt QaZ Qa1 Qig Qd0 Qci QjD Qag Qjh.
Import Qa6 QZ.
Import Qer QlY QlS Qld.
Import Parameters.
Import Qk5 Qmi Qmh QmW Qmk.
Import Qmr.
Local Opaque guest_table.
Import QlO Qmm QhJ.
Import QmI.
Local Opaque guest_table.
Import Ql8 ProtectedGlobal Qj0 Qeh QaW.
Import Qmo QlJ QhA.
Import Qlz Qax Q2r.
Definition walk_allocator f:=bool_decide(f=strlit "alloc" \/ f=strlit "scratch_alloc").
Definition walk_helpers:=fold_left add_arena_routine fill_helpers walk_allocator.
Lemma walk_allocator_sound {F}:@arena_env F walk_allocator.
Proof.
intros f H;apply bool_decide_spec in H;destruct H as [->| ->];[apply alloc_arena_call|].
intros vs pc ls sh Look s t ret M Arenas Run.
destruct(unary_entry_value _ _ _ _ _ _ _ _ scratch_lookup_sized Look) as (n & _ & Arg & ->).
exact(scratch_preserves_arenas (set_locals ls s)t n ret Arenas (proj1 M) Arg Run).
Qed.
Lemma walk_helpers_sound {F}:@arena_env F walk_helpers.
Proof. exact (@fold_arena_env F _ _ (@walk_allocator_sound F)). Qed.
Example walk_arenas_checked:arena_check walk_helpers rlp_walk=true /\arena_check walk_helpers root_setup=true.
Proof. vm_compute;auto. Qed.
Theorem walk_keeps_arenas {F}:@arena_effect F rlp_walk.
Proof. exact(arena_check_sound _ walk_helpers_sound _ (proj1 walk_arenas_checked)). Qed.
Theorem root_setup_keeps_arenas {F}:@arena_effect F root_setup.
Proof. exact(arena_check_sound _ walk_helpers_sound _ (proj2 walk_arenas_checked)). Qed.
End QkZ.

Module QmC.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qae Qat QN QU.
Open Scope N_scope.
Import panLang.
Import QeU QkT QaT QgP QbP QdS QbV QQ.
Import QT.
Import Qhn QaB QjG Qiv Qig.
Import Qkm Qhc QJ QkQ QgJ Qk2 QjO Qi5 Qje Qhg QaF QcG.
Local Opaque evaluate.
Import Qg7 Qau QeC.
Import Ast.
Import Qda Qgb Qj5.
Import lemmas.
Import QaM.
Import alist.
Import panProps.
Import QbQ QiY QlD Qkn QaI QeR QdQ.
Import asm.
Import QkU Qaj QaC Qaq Qa8.
Import Ql4 Qmv.
Import Qgt QaZ Qa1 Qig Qd0 Qci QjD Qag Qjh.
Import Qa6 QZ.
Import Qer QlY QlS Qld.
Import Parameters.
Import Qk5 Qmi Qmh QmW Qmk.
Import Qmr.
Local Opaque guest_table.
Import QlO Qmm QhJ.
Import QmI.
Local Opaque guest_table.
Import Ql8 ProtectedGlobal Qj0 Qeh QaW.
Import Qmo QlJ QhA.
Import Qlz.
Definition root_begin_call:=match root_setup with Seq _ (Seq _ (Seq _ p))=>p|_=>panLang.Skip end.
Theorem initialized_node_operand {F} (s t:state 64 F):code s=guest_table ->
evaluate(root_begin_call,s)=(None,t) ->exists node,has_word s(strlit "node")node.
Proof.
intros C Call;destruct(ordinary_call_exit _ _ _ _ _ Call Logic.I) as
(vs & p & ls & rt & ret & z & Args & Look & Run & _).
change(extra.OPT_MMAP(eval s)[Var Local(strlit "fr");Var Local(strlit "node")]=Some vs) in Args.
cbn [extra.OPT_MMAP eval] in Args;destruct(FLOOKUP(locals s)(strlit "fr")) as [f|];[|discriminate].
destruct(FLOOKUP(locals s)(strlit "node")) as [n|] eqn:N;[|discriminate];injection Args as <-.
unfold lookup_code in Look;rewrite C,begin_lookup_fields in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate].
destruct(returned_decl _ _ _ _ _ _ _ Run) as (k & u & R & _).
lazymatch type of R with eval ?st _=_=>set(entry:=st) in R end.
assert(V:FLOOKUP(locals entry)(strlit "node")=Some n).
{ unfold entry;cbn [set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity. }
cbn [eval extra.OPT_MMAP] in R;rewrite V in R;destruct n as [[w]| |];try discriminate R.
exists w;exact N.
Qed.
End QmC.

Module QlV.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qae Qat QN QU.
Open Scope N_scope.
Import panLang.
Import QeU QkT QaT QgP QbP QdS QbV QQ.
Import QT.
Import Qhn QaB QjG Qiv Qig.
Import Qkm Qhc QJ QkQ QgJ Qk2 QjO Qi5 Qje Qhg QaF QcG.
Local Opaque evaluate.
Import Qg7 Qau QeC.
Import Ast.
Import Qda Qgb Qj5.
Import lemmas.
Import QaM.
Import alist.
Import panProps.
Import QbQ QiY QlD Qkn QaI QeR QdQ.
Import asm.
Import QkU Qaj QaC Qaq Qa8.
Import Ql4 Qmv.
Import Qgt QaZ Qa1 Qig Qd0 Qci QjD Qag Qjh.
Import Qa6 QZ.
Import Qer QlY QlS Qld.
Import Parameters.
Import Qk5 Qmi Qmh QmW Qmk.
Import Qmr.
Local Opaque guest_table.
Import QlO Qmm QhJ.
Import QmI.
Local Opaque guest_table.
Import Ql8 ProtectedGlobal Qj0 Qeh QaW.
Import Qmo QlJ QhA.
Import Qlz.
Local Lemma normal_sequence {F} a b (s u t:state 64 F):evaluate(a,s)=(None,u) ->evaluate(b,u)=(None,t) ->evaluate(Seq a b,s)=(None,t).
Proof. intros H B;rewrite evaluate_eqn;cbn [evaluate_body];rewrite fix_clock_evaluate,H;exact B. Qed.
Definition root_body:=match function_body guestFn__node_rlp_fill with
|DecCall _ _ _ _ (DecCall _ _ _ _ p)=>p|_=>panLang.Skip end.
Definition fill_loop_tail:=match root_body with
|Seq _ (Seq _ (Seq _ (Seq _ (Dec _ _ _ p))))=>p|_=>panLang.Skip end.




Import Qax.
End QlV.

Module Qnx.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qae Qat QN QU.
Open Scope N_scope.
Import panLang.
Import QeU QkT QaT QgP QbP QdS QbV QQ.
Import QT.
Import Qhn QaB QjG Qiv Qig.
Import Qkm Qhc QJ QkQ QgJ Qk2 QjO Qi5 Qje Qhg QaF QcG.
Local Opaque evaluate.
Import Qg7 Qau QeC.
Import Ast.
Import Qda Qgb Qj5.
Import lemmas.
Import QaM.
Import alist.
Import panProps.
Import QbQ QiY QlD Qkn QaI QeR QdQ.
Import asm.
Import QkU Qaj QaC Qaq Qa8.
Import Ql4 Qmv.
Import Qgt QaZ Qa1 Qig Qd0 Qci QjD Qag Qjh.
Import Qa6 QZ.
Import Qer QlY QlS Qld.
Import Parameters.
Import Qk5 Qmi Qmh QmW Qmk.
Import Qmr.
Local Opaque guest_table.
Import QlO Qmm QhJ.
Import QmI.
Local Opaque guest_table.
Import Ql8 ProtectedGlobal Qj0 Qeh QaW.
Import Qmo QlJ QhA.
Import QkZ Qlz QmC QlV QaL QjY Qmq Qax.
Definition marks_walk_tail (p:prog 64):=match p with
|Seq(While _ (Dec k _ _ _)) _=>bool_decide(k=strlit "nd")
|_=>false end.

Theorem first_fill_path {F} (s dest:state 64 F):
mapped s ->guest_arenas s ->
caller_path marks_walk_tail fill_loop_tail dest (function_body guestFn__node_rlp_fill) s ->
guest_arenas dest /\exists q node,packed_walk dest q [q] /\memory dest(q+n2w 8)%w=panSem.Word node.
Proof.
intros Map Arenas P;pose proof(proj1 Map) as C;pose proof Arenas as (hp & fp & sp & (Hp & Fp & Sp) & _ & Fit & Low & Order & High & _).
destruct(path_binding_result _ _ _ _ _ _ _ _ _ eq_refl P)
as (p & ls & sh & rv & u & (vs & [= <-] & L & _) & Mark & Tail).
rewrite C in L;destruct(mark_result _ _ _ s u sp rv L Sp Mark) as [-> ->].
destruct(path_binding_result _ _ _ _ _ _ _ _ _ eq_refl Tail)
as (pc & locals0 & rt & v & z & (vs & [= <-] & Look & _) & Alloc & Run).
unfold lookup_code in Look;change(code(set_var _ _ _)) with (code s) in Look;rewrite C,scratch_lookup_sized in Look.
destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
pose proof(evaluate_code_invariant _ _ _ _ Alloc) as Cz.
pose proof(mapped_preserved _ _ _ _ Alloc Map) as MapZ.
lazymatch type of Alloc with evaluate(_,?st)=_=>pose proof(scratch_preserves_arenas st z (n2w 48) _ Arenas C eq_refl Alloc) as ArenaZ end.
apply(scratch_sized_return (n2w 48) _ _ _) in Alloc;[|exact C|reflexivity].
destruct Alloc as (p0 & low & Gp & Gf & Above & Room & -> & Mem & Gl).
change(FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord p0)) in Gp;rewrite Sp in Gp;injection Gp as <-.
change(FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord low)) in Gf;rewrite Fp in Gf;injection Gf as <-.
set(q:=scratch_base(n2w 48)sp) in *;specialize(Room Order);change(w2n q+48<=w2n sp) in Room.
lazymatch type of Run with caller_path _ _ _ _ ?st=>set(entry:=st) in Run end.
assert(Q:has_word entry(strlit "fr")q).
{ unfold entry,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto. }
assert(S:FLOOKUP(globals entry)(strlit "scratch_ptr")=Some(ValWord q)).
{ change(FLOOKUP(globals z)(strlit "scratch_ptr")=Some(ValWord q));rewrite Gl,FLOOKUP_UPDATE;reflexivity. }
assert(H:FLOOKUP(globals entry)(strlit "heap_ptr")=Some(ValWord hp)).
{ change(FLOOKUP(globals z)(strlit "heap_ptr")=Some(ValWord hp));rewrite Gl,FLOOKUP_UPDATE;exact Hp. }

lazymatch type of Run with caller_path _ _ _ (Seq ?a ?b) _=>destruct(follow_sequence _ _ _ _ a b eq_refl Run) as (x & A & P1) end.
lazymatch type of P1 with caller_path _ _ _ (Seq ?a ?b) _=>destruct(follow_sequence _ _ _ _ a b eq_refl P1) as (y & B & P2) end.
lazymatch type of P2 with caller_path _ _ _ (Seq ?a ?b) _=>destruct(follow_sequence _ _ _ _ a b eq_refl P2) as (u & D & P3) end.
lazymatch type of P3 with caller_path _ _ _ (Seq ?a ?b) _=>destruct(follow_sequence _ _ _ _ a b eq_refl P3) as (last & Call & P4) end.
assert(Setup:evaluate(root_setup,entry)=(None,last)).
{ eapply QlV.normal_sequence;[exact A|eapply QlV.normal_sequence;[exact B|eapply QlV.normal_sequence;[exact D|exact Call]]]. }
pose proof(evaluate_code_invariant _ _ _ _ A) as Cx;pose proof(evaluate_code_invariant _ _ _ _ B) as Cy;pose proof(evaluate_code_invariant _ _ _ _ D) as Cu.
destruct(initialized_node_operand u last (eq_trans Cu(eq_trans Cy(eq_trans Cx(eq_trans Cz C)))) Call) as (node & Orig).
assert(Node:has_word entry(strlit "node")node).
{ unfold has_word in *;rewrite (proj1(store_keeps_bindings _ _ _ _ D)),(proj1(store_keeps_bindings _ _ _ _ B)),(proj1(store_keeps_bindings _ _ _ _ A)) in Orig;exact Orig. }
destruct(packed_root_entry entry last q node hp (eq_trans Cz C) Q Node S H Fit
ltac:(lia) ltac:(lia) Setup) as (Packed & Child & Fr).
pose proof(word_path_decl marks_walk_tail fill_loop_tail dest last top_key One (Var Local(strlit "fr")) fill_loop_tail q eq_refl Fr P4) as Final.
pose proof(marked_state marks_walk_tail fill_loop_tail _ _ eq_refl Final) as Eq.
subst dest;split;[exact(root_setup_keeps_arenas entry last None MapZ ArenaZ Setup Logic.I)|];exists q,node;exact(conj Packed Child).
Qed.
End Qnx.

Module QamF.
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
Import Qaj QN QT Qaa.
Open Scope N_scope.
Import Qda QEJ Qgb QaT QU QaL Qao Qa5 Qcy QJ QtM.
Local Opaque evaluate guest_table.
Import QaB QbQ QaZ QaA.
Import Q4p Q4q QkS QZD QZ QQ Qem Qag Qcc Qfn Ql0 QbV Qbs.
Import Qci Qgu QY Qcs.
Import Parameters SourceSemantics.

Import Qg7 QZ0 QRr Qd0 Qae Qat Qcp QgC QaW ProtectedGlobal QbV.
Import Q3b.
Import Q50 QSU Qa6 QaI QaC Q2C.
Import QgY QgO Qqx QSl QfG Qax QLF QOo Qau QGH.
Import Q13 QYF QpE Qbn.
Import Qk0.
Import Q6o Q5t Q7b.
Import QYG QacI.
Import QV6 Q2r QvW Qbu Qbh.
Import QkP Qb4.
Import Qjb.
Import QwZ QacJ Qa8 Qc9.
Import QjD Qes Qkp.
Import QamW Q6I.
Import QcP.
Import Qux QGn QcX.
Import QLZ Qyz.
Import QbgU.
Import QlC Qng.
Definition copy_frontier (dst:word 64):=N.max(w2n dst)(heapEnd+31).
Definition reached_copy_cursor {F} (s:state 64 F) (dst len:word 64):=
exists x,w2n dst+x<=copy_frontier dst /\has_word s(strlit "dst")dst /\has_word s(strlit "n")len /\has_word s(strlit "i")(n2w x).
Lemma bounded_copy_loop {F} g p d dst len:
writes_first p=true ->store_body p=true ->
counter_effect(strlit "i")p=Some d ->counter_effect(strlit "dst")p=Some 0 ->counter_effect(strlit "n")p=Some 0 ->
0<d<=32 ->copy_frontier dst<dimword 64 ->
forall (s t:state 64 F),mapped s ->reached_copy_cursor s dst len ->evaluate(While g p,s)=(None,t) ->
reached_copy_cursor t dst len /\eval t g=Some(ValWord(n2w 0)).
Proof.
intros Head Ordinary Step Dst Len Stride Fit s;remember(clock s) as fuel;revert s Heqfuel.
induction fuel as [fuel IH] using(well_founded_induction N.lt_wf_0);intros s -> t M Cursor E.
rewrite evaluate_eqn in E;cbn [evaluate_body] in E;destruct(eval s g) as [[[w]| |]|] eqn:Guard;try discriminate E.
destruct(negb _) eqn:Go;[|apply Bool.negb_false_iff in Go;apply bool_decide_spec in Go;subst w;injection E as <-;auto].
destruct(clock s=?0) eqn:Clock;[discriminate E|apply N.eqb_neq in Clock];rewrite fix_clock_evaluate in E.
destruct(evaluate(p,dec_clock s)) as [[r|] u] eqn:Body.
{ pose proof(stores_finish p (dec_clock s) Ordinary) as Done;rewrite Body in Done;destruct r;contradiction || discriminate E. }
destruct Cursor as (x & Limit & D & Nn & I).
destruct(first_store_address p (dec_clock s) u Head (proj2 M) Body) as (w' & A & Inside).
rewrite(dst_index_value (dec_clock s) dst (n2w x) D I) in A;injection A as <-;rewrite frame_slot_offset in Inside by lia.
assert(New:reached_copy_cursor u dst len).
{ exists(x+d);split;[unfold copy_frontier;lia|].
pose proof(counter_effect_sound _ p _ Dst (dec_clock s) _ D) as D';pose proof(counter_effect_sound _ p _ Len (dec_clock s) _ Nn) as N';pose proof(counter_effect_sound _ p _ Step (dec_clock s) _ I) as I'.
rewrite Body in D',N',I';cbn [effect_post] in D',N',I';rewrite(proj1 WORD_ADD_0) in D',N';rewrite word_add_n2w in I';auto. }
pose proof(evaluate_clock _ _ _ _ Body) as Fuel;change(clock u<=clock s-1) in Fuel.
exact(IH (clock u) ltac:(lia) u eq_refl t (mapped_preserved _ _ _ _ Body M) New E).
Qed.

Definition copy_stage {F} dst len p:=@cannot_return F p /\forall (s t:state 64 F),mapped s ->
reached_copy_cursor s dst len ->evaluate(p,s)=(None,t) ->reached_copy_cursor t dst len.
Lemma loop_stage {F} g p d dst len:writes_first p=true ->store_body p=true ->
counter_effect(strlit "i")p=Some d ->counter_effect(strlit "dst")p=Some 0 ->counter_effect(strlit "n")p=Some 0 ->
0<d<=32 ->copy_frontier dst<dimword 64 ->@copy_stage F dst len (While g p).
Proof.
intros H O I D Nn S Fit;split;[apply copy_loop_no_return,O|intros s t M C E;exact(proj1(bounded_copy_loop _ _ _ _ _ H O I D Nn S Fit _ _ M C E))].
Qed.
Lemma optional_copy_stages {F} dst len g p q:@copy_stage F dst len p ->@copy_stage F dst len q ->
@copy_stage F dst len (If g(Seq p q) Skip).
Proof.
intros (Np & P) (Nq & Q);split.
- intros s t v E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E;destruct(eval s g) as [[[w]| |]|];try discriminate E;destruct(negb _) in E;[|rewrite evaluate_eqn in E;discriminate E].
destruct(seq_return_after _ _ _ _ _ Np E) as (u & _ & B);exact(Nq _ _ _ B).
- intros s t M C E;destruct(if_or_skip _ _ _ _ E) as [(v & _ & _ & Both)| ->];[|exact C].
destruct(seq_done _ _ _ _ Both) as (u & A & B);exact(Q _ _ (mapped_preserved _ _ _ _ A M)(P _ _ M C A) B).
Qed.

Theorem completed_memcpy_length {F} (s t:state 64 F) dst len ret:
mapped s ->has_word s(strlit "dst")dst ->has_word s(strlit "n")len ->copy_frontier dst<dimword 64 ->
evaluate(function_body guestFn_memcpy,s)=(Some(panSem.Return ret),t) ->
w2n dst+w2n len<=copy_frontier dst.
Proof.
intros M D Len Fit E;change(function_body guestFn_memcpy) with (scan_program(strlit "i")(strlit "n")memcpy_parts) in E.
destruct(returned_decl _ _ _ _ _ _ _ E) as (zero & final & [= <-] & Body & ->).
set(start:=set_var(strlit "i")(ValWord(n2w 0))s) in *.
assert(C:reached_copy_cursor start dst len).
{ exists 0;split;[unfold copy_frontier;lia|unfold start,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto]. }
set(i:=strlit "i");set(n:=strlit "n").
assert(Wide:@copy_stage F dst len (If(alignment_test memcpy_parts)(Seq(chunk i n 32(wide_block memcpy_parts))(chunk i n 8(word_block memcpy_parts))) Skip)).
{ apply optional_copy_stages;[apply(loop_stage _ _ 32)|apply(loop_stage _ _ 8)];try reflexivity;try exact Fit;lia. }
destruct Wide as (No & Wide);destruct(seq_return_after _ _ _ _ _ No Body) as (u & Phase & Rest).
pose proof(Wide start u M C Phase) as Cu;pose proof(mapped_preserved _ start _ _ Phase M) as Mu.
assert(Bytes:@copy_stage F dst len (chunk i n 8(byte_block memcpy_parts))) by (apply(loop_stage _ _ 8);try reflexivity;try exact Fit;lia).
destruct Bytes as (NoByte & Bytes);destruct(seq_return_after _ _ _ _ _ NoByte Rest) as (z & Phase2 & Last).
pose proof(Bytes _ _ Mu Cu Phase2) as Cz;pose proof(mapped_preserved _ _ _ _ Phase2 Mu) as Mz.
destruct(seq_return_after _ _ _ _ _ (copy_loop_no_return _ (last_byte memcpy_parts) eq_refl) Last) as (v & LastLoop & _).
destruct(bounded_copy_loop (chunk_guard i n 1 false) (last_byte memcpy_parts) 1 dst len eq_refl eq_refl eq_refl eq_refl eq_refl ltac:(lia) Fit z v Mz Cz LastLoop)
as ((x & Bound & _ & Nv & Iv) & Exit).
change(eval v(Cmp asm.Lower(Var Local(strlit "i"))(Var Local(strlit "n")))=Some(ValWord(n2w 0))) in Exit;cbn [eval] in Exit;rewrite Iv,Nv in Exit;cbn [ValWord asm.word_cmp] in Exit;rewrite word_lo_w2n,w2n_n2w,N.mod_small in Exit by lia.
destruct(x <? w2n len) eqn:Less;[discriminate Exit|apply N.ltb_ge in Less;lia].
Qed.
End QamF.

Module QbUb.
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
Import QN QT QU QsE Qut QbQ Qfn QaZ QaC Qa8 QGC Qcs Qda QZ QaT Qau QaC6 Qae.
Open Scope N_scope.
Local Opaque evaluate.
Import QacJ QEi QbTV.
Fixpoint be_width (fuel:nat) (w:word 64):N:=match fuel with
|O=>0|S rest=>if bool_decide(w=n2w 0) then 0 else 1+be_width rest (word_lsr w 8) end.
Lemma exact_be_count {F} (fuel:nat):forall (s t:state 64 F) w n,
has_word s(strlit "v")w ->has_word s(strlit "n")(n2w n) ->w2n w<256^(N.of_nat fuel) ->
evaluate(be_len_loop,s)=(None,t) ->has_word t(strlit "n")(n2w(n+be_width fuel w)).
Proof.
induction fuel as [|fuel IH].
{ intros s t w n W Count B Run;assert(Z:w=n2w 0) by(apply word_eq_w2n;change (w2n w=0);change(w2n w<1) in B;lia);subst w.
unfold be_len_loop in Run;rewrite evaluate_eqn in Run;cbn [evaluate_body nonzero_guard eval] in Run;rewrite W in Run;change((@None (result 64),s)=(None,t)) in Run;injection Run as <-;cbn [be_width];rewrite N.add_0_r;exact Count. }
intros s t w n W Count Bound E;unfold be_len_loop in E;rewrite evaluate_eqn in E;cbn [evaluate_body nonzero_guard eval] in E;rewrite W in E;cbn [ValWord asm.word_cmp] in E.
destruct(bool_decide(w=n2w 0)) eqn:Z;cbn [negb] in E.
- change(negb(bool_decide((n2w 0:word 64)=n2w 0))) with false in E;injection E as <-;cbn [be_width];rewrite Z,N.add_0_r;exact Count.
- change(negb(bool_decide((n2w 1:word 64)=n2w 0))) with true in E.
assert(Nz:0<w2n w) by (destruct(N.eq_dec(w2n w)0) as [Q|];[assert(w=n2w 0) as Eq by (apply word_eq_w2n;exact Q);apply(proj2(bool_decide_spec _)) in Eq;congruence|lia]).
assert(Small:w2n(word_lsr w 8)<256^(N.of_nat fuel)).
{ rewrite w2n_lsr;apply N.Div0.div_lt_upper_bound;rewrite Nat2N.inj_succ,N.pow_succ_r' in Bound;exact Bound. }
destruct(clock s=?0);[discriminate E|];rewrite fix_clock_evaluate in E.
set(b:=Seq(shift_byte(strlit "v"))(be_tail guestFn_rlp_be_len)) in *.
destruct(evaluate(b,dec_clock s)) as [[r|] u] eqn:Body.
{ pose proof(byte_assign_exit b eq_refl _ _ _ Body);destruct r;contradiction || discriminate E. }
pose proof(shift_byte_step (strlit "v") (be_tail guestFn_rlp_be_len) (dec_clock s) w W eq_refl) as V;fold b in V;rewrite Body in V.
pose proof(counter_effect_sound (strlit "n") b 1 eq_refl (dec_clock s) (n2w n) Count) as Inc;rewrite Body in Inc;cbn [effect_post] in Inc;rewrite word_add_n2w in Inc.
cbn [be_width];rewrite Z,N.add_assoc;exact(IH u t _ (n+1) V Inc Small E).
Qed.

Local Opaque be_width.
Theorem exact_be_length {F} (s t:state 64 F) w ret:
has_word s(strlit "v")w ->evaluate(function_body guestFn_rlp_be_len,s)=(Some(panSem.Return ret),t) ->
ret=ValWord(n2w(be_width 8 w)).
Proof.
intros W E;destruct(returned_decl _ _ _ _ _ _ _ E) as (v & last & [= <-] & Run & ->).
destruct(seq_return_after _ _ _ _ _ (fun a b w=>byte_loop_no_return _ (Seq(shift_byte(strlit "v"))(be_tail guestFn_rlp_be_len)) a b w eq_refl) Run) as (u & Loop & Ret).
set(start:=set_var(strlit "n")(ValWord(n2w 0))s) in *.
assert(V:has_word start(strlit "v")w) by (unfold start,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact W).
assert(Nn:has_word start(strlit "n")(n2w 0)) by (unfold start,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
pose proof(exact_be_count 8 start u w 0 V Nn (w2n_lt w) Loop) as L;change(has_word u (strlit "n")(n2w(be_width 8 w))) in L;remember(be_width 8 w) as size in *.
rewrite evaluate_eqn in Ret;cbn [evaluate_body eval] in Ret;rewrite L in Ret;destruct(_ <=? _) in Ret;[injection Ret as -> _|discriminate Ret];reflexivity.
Qed.
End QbUb.

Module Q6p.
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
Import QN QT QU Qcy QQ Qes QL0 QLZ Qa8.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import QacJ Qat.
Import QbUb.
Local Opaque be_width.
Definition header_width (w:word 64):=if asm.word_cmp asm.NotLower (n2w 55) w then 1 else 1+be_width 8 w.
Lemma length_guard {F} (s:state 64 F) w:has_word s(strlit "n")w ->
eval s(Cmp asm.NotLower (Const(n2w 55))(loc "n"))=Some(ValWord(if asm.word_cmp asm.NotLower(n2w 55)w then n2w 1 else n2w 0)).
Proof. intro Nn;cbn [eval loc];rewrite Nn;reflexivity. Qed.
Lemma exact_header_length {F} (s t:state 64 F) len ret:
code s=guest_table ->has_word s(strlit "n")len ->
evaluate(function_body guestFn_rlp_header_len,s)=(Some(panSem.Return ret),t) ->
ret=ValWord(n2w(header_width len)).
Proof.
intros C Nn E;rewrite evaluate_eqn in E;cbn [function_body guestFn_rlp_header_len body evaluate_body] in E;
rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _)) in E;cbn [evaluate_body] in E.
lazymatch type of E with context[eval s ?guard]=>assert(G:eval s guard=Some(ValWord(if asm.word_cmp asm.NotLower(n2w 55)len then n2w 1 else n2w 0))) by exact(length_guard s len Nn);rewrite G in E end;unfold header_width;destruct(asm.word_cmp asm.NotLower (n2w 55) len);cbn [ValWord] in E.
- rewrite(evaluate_eqn(panLang.Return _)) in E;cbn [evaluate_body eval] in E;injection E as <- _;reflexivity.
- rewrite(evaluate_eqn Skip) in E;cbn [evaluate_body] in E.
destruct(returned_bind_state _ _ _ _ _ _ _ _ E) as (vs & pc & ls & rt & val & z & last & Args & L & Measure & End & _).
cbn [OPT_MMAP eval] in Args;rewrite Nn in Args;injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "rlp_be_len")=Some([(strlit "v",One)],(function_body guestFn_rlp_be_len,One))) by (vm_compute;reflexivity).
unfold lookup_code in L;rewrite C,Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Measure with evaluate(_,?st)=_=>set(entry:=st) in * end.
assert(V:has_word entry(strlit "v")len) by (unfold entry,has_word;cbn [set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
pose proof(exact_be_length entry z len val V Measure) as ->;set(n:=be_width 8 len) in *.
lazymatch type of End with evaluate(_,?st)=_=>set(resumed:=st) in * end.
assert(R:eval resumed(Op asm.Add[Const(n2w 1);loc "ll"])=Some(ValWord(n2w(1+n)))).
{ unfold resumed;cbn [eval OPT_MMAP loc set_var set_locals locals];rewrite FLOOKUP_UPDATE;change(Some(@ValWord 64 (n2w 1+(n2w n+n2w 0))%w)=Some(ValWord(n2w(1+n))));rewrite(proj1 WORD_ADD_0),word_add_n2w;reflexivity. }
exact(proj1(encoding_return _ _ _ _ _ R End)).
Qed.
Theorem exact_list_length {F} (s t:state 64 F) len ret:code s=guest_table ->has_word s(strlit "payload_len")len ->
evaluate(function_body guestFn_rlp_list_header_len,s)=(Some(panSem.Return ret),t) ->
ret=ValWord(n2w(header_width len)).
Proof.
intros C Nn E;rewrite evaluate_eqn in E;cbn [function_body guestFn_rlp_list_header_len body evaluate_body OPT_MMAP eval] in E;rewrite Nn in E;cbn [OPTION_BIND] in E.
assert(Fn:FLOOKUP guest_table(strlit "rlp_header_len")=Some([(strlit "n",One)],(function_body guestFn_rlp_header_len,One))) by (vm_compute;reflexivity).
unfold lookup_code in E;rewrite C,Fn in E;destruct(_ && _)%bool in E;[|discriminate E].
destruct(clock s=?0) in E;[discriminate E|];rewrite fix_clock_evaluate in E.
lazymatch type of E with context[evaluate(function_body _,?st)]=>set(entry:=st) in * end.
destruct(evaluate(function_body guestFn_rlp_header_len,entry)) as [[r|] u] eqn:Run in E;try destruct r;try discriminate E.
destruct(negb _) in E;[discriminate E|injection E as -> <-].
apply(exact_header_length entry u len ret C);[unfold entry,has_word;cbn [set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity|exact Run].
Qed.
End Q6p.

Module QapR.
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
Import Qaj QN QT Qaa.
Open Scope N_scope.
Import Qda QEJ Qgb QaT QU QaL Qao Qa5 Qcy QJ QtM.
Local Opaque evaluate guest_table.
Import QaB QbQ QaZ QaA.
Import Q4p Q4q QkS QZD QZ QQ Qem Qag Qcc Qfn Ql0 QbV Qbs.
Import Qci Qgu QY Qcs.
Import Parameters SourceSemantics.

Import Qg7 QZ0 QRr Qd0 Qae Qat Qcp QgC QaW ProtectedGlobal QbV.
Import Q3b.
Import Q50 QSU Qa6 QaI QaC Q2C.
Import QgY QgO Qqx QSl QfG Qax QLF QOo Qau QGH.
Import Q13 QYF QpE Qbn.
Import Qk0.
Import Q6o Q5t Q7b.
Import QYG QacI.
Import QV6 Q2r QvW Qbu Qbh.
Import QkP Qb4.
Import Qjb.
Import QwZ QacJ Qa8 Qc9.
Import QaM QbUb Q6p Qes.
Local Opaque be_width.
Lemma header_payload_result {F} prefix key (s t:state 64 F) n ret:
has_word s(strlit "ll")(n2w n) ->evaluate(sized_be_payload prefix key,s)=(Some(panSem.Return ret),t) ->ret=ValWord(n2w(1+n)).
Proof.
intros L E;destruct(after_byte_store _ _ _ _ _ _ E) as (u & Store & Rest).
destruct(returning_sequence (put_be_field key) word_result u t ret eq_refl Rest) as (z & Copy & Ret).
assert(Lz:has_word z(strlit "ll")(n2w n)).
{ unfold has_word;rewrite(framed_sound (strlit "ll") (put_be_field key) eq_refl _ _ _ Copy Logic.I).
rewrite evaluate_eqn in Store;cbn [evaluate_body] in Store;
repeat match type of Store with context[match ?v with _=>_ end]=>destruct v in Store;try discriminate Store end;
injection Store as <-;exact L. }
refine(proj1(encoding_return z t _ _ ret _ Ret)).
cbn [eval loc OPT_MMAP];rewrite Lz;change(Some(ValWord((n2w 1:word 64)+(n2w n+n2w 0))%w)=Some(ValWord(n2w(1+n))));rewrite(proj1 WORD_ADD_0),word_add_n2w;reflexivity.
Qed.
Lemma measured_be_result {F} prefix key (s t:state 64 F) w ret:
code s=guest_table ->has_word s key w ->
evaluate(measured_be_payload prefix key,s)=(Some(panSem.Return ret),t) ->ret=ValWord(n2w(1+be_width 8 w)).
Proof.
intros C W Long.
destruct(returned_bind_state _ _ _ _ _ _ _ _ Long) as (vs & pc & ls & sh & len & mid & last & Args & Look & Measure & Write & ->).
change(OPT_MMAP(eval s)[Var Local key]=Some vs) in Args;cbn [OPT_MMAP loc eval] in Args;rewrite W in Args;injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "rlp_be_len")=Some([(strlit "v",One)],(function_body guestFn_rlp_be_len,One))) by (vm_compute;reflexivity).
unfold lookup_code in Look;rewrite C,Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Measure with evaluate(_,?st)=_=>set(entry:=st) in * end.
assert(V:has_word entry(strlit "v")w) by (unfold entry,has_word;cbn [set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
pose proof(exact_be_length entry mid w len V Measure) as ->.
lazymatch type of Write with evaluate(_,?st)=_=>apply(header_payload_result prefix key st last (be_width 8 w) ret);[unfold has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity|exact Write] end.
Qed.
Theorem written_header_width {F} (s t:state 64 F) len ret:
code s=guest_table ->has_word s(strlit "n")len ->
evaluate(function_body guestFn_rlp_write_header,s)=(Some(panSem.Return ret),t) ->ret=ValWord(n2w(header_width len)).
Proof.
intros C Nn E;rewrite evaluate_eqn in E;cbn [function_body guestFn_rlp_write_header body evaluate_body] in E.
rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _)) in E;cbn [evaluate_body] in E.
lazymatch type of E with context[eval s ?g]=>assert(G:eval s g=Some(ValWord(if asm.word_cmp asm.NotLower(n2w 55)len then n2w 1 else n2w 0))) by exact(length_guard s len Nn);rewrite G in E end.
unfold header_width;destruct(asm.word_cmp asm.NotLower (n2w 55) len);cbn [ValWord] in E.
- change(negb(bool_decide(n2w 1=n2w 0:>word 64))) with true in E;cbn iota in E.
destruct(evaluate(Seq (StoreByte _ _) _,s)) as [[r|] u] eqn:Short;[injection E as -> ->|].
+ destruct(after_byte_store _ _ _ _ _ _ Short) as (z & _ & R);rewrite evaluate_eqn in R;cbn [evaluate_body eval] in R;injection R as <- _;reflexivity.
+ exfalso;destruct(QaZ.seq_done _ _ _ _ Short) as (z & _ & R);rewrite evaluate_eqn in R;cbn [evaluate_body eval] in R;discriminate R.
- change(negb(bool_decide(n2w 0=n2w 0:>word 64))) with false in E;cbn iota in E;rewrite(evaluate_eqn Skip) in E;cbn [evaluate_body] in E.
exact(measured_be_result (Op asm.Add[loc "base";Const(n2w 55);loc "ll"]) (strlit "n") s t len ret C Nn E).
Qed.
End QapR.

Module Q8Y.
Import alist.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import extra.
Import option.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QU QT QN Qes QacJ.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import lemmas.

Import Qa8 QapR Q6p QbUb Qj5.
Theorem exact_list_output {F} (s t:state 64 F) dst len ret:
code s=guest_table ->has_word s(strlit "dst")dst ->has_word s(strlit "payload_len")len ->w2n dst+9<=dimword 64 ->
evaluate(function_body guestFn_rlp_encode_list_header,s)=(Some(panSem.Return ret),t) ->
ret=ValWord(n2w(header_width len)) /\encoded_range s t dst ret.
Proof.
intros C D L Fit Tail.
change(evaluate(Call None(strlit "rlp_write_header")[Var Local(strlit "dst");Const(n2w 192);Var Local(strlit "payload_len")],s)=(Some(panSem.Return ret),t)) in Tail.
rewrite evaluate_eqn in Tail;cbn [evaluate_body OPT_MMAP eval] in Tail;rewrite D,L in Tail;cbn [OPTION_BIND] in Tail.
assert(Fn:FLOOKUP guest_table(strlit "rlp_write_header")=Some([(strlit "dst",One);(strlit "base",One);(strlit "n",One)],(function_body guestFn_rlp_write_header,One))) by (vm_compute;reflexivity).
unfold lookup_code in Tail;rewrite C,Fn in Tail;destruct(_ && _)%bool in Tail;[|discriminate Tail].
destruct(clock s=?0) in Tail;[discriminate Tail|];rewrite fix_clock_evaluate in Tail.
lazymatch type of Tail with context[evaluate(function_body _,?st)]=>set(entry:=st) in * end.
destruct(evaluate(function_body guestFn_rlp_write_header,entry)) as [[r|] z] eqn:Run in Tail;try destruct r;try discriminate Tail.
destruct(negb _) in Tail;[discriminate Tail|injection Tail as -> <-].
split;[apply(written_header_width entry z len ret C)|apply(rlp_header_output_range entry z dst len ret C)];try assumption;
unfold entry,has_word;cbn [set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity.
Qed.

Lemma be_width_bound fuel w:be_width fuel w<=N.of_nat fuel.
Proof. revert w;induction fuel as [|fuel IH];intro w;[reflexivity|cbn [be_width];rewrite Nat2N.inj_succ;destruct(bool_decide _);[lia|specialize(IH(word_lsr w 8));lia]]. Qed.
Lemma header_width_bounds len:1<=header_width len<=9.
Proof. unfold header_width;pose proof(be_width_bound 8 len);change(N.of_nat 8) with 8 in *;destruct(asm.word_cmp _ _ _);lia. Qed.
End Q8Y.

Module QapS.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qae Qat QN QU.
Open Scope N_scope.
Import panLang.
Import QeU QkT QaT QgP QbP QdS QbV QQ.
Import QT.
Import Qhn QaB QjG Qiv Qig.
Import Qkm Qhc QJ QkQ QgJ Qk2 QjO Qi5 Qje Qhg QaF QcG.
Local Opaque evaluate.
Import Qg7 Qau QeC.
Import Ast.
Import Qda Qgb Qj5.
Import lemmas.
Import QaM.
Import alist.
Import panProps.
Import QbUb Q6p Q8Y.
Definition bare_octet (n first:word 64):=bool_decide(n=n2w 1) && (first<+n2w 128)%w.
Definition string_width (n first:word 64):=if bare_octet n first then 1 else header_width n+w2n n.
Local Opaque header_width.
Lemma exact_bytes_measure {F} (s t:state 64 F) n first ret:
code s=guest_table ->has_word s(strlit "n")n ->has_word s(strlit "first_byte")first ->
evaluate(function_body guestFn_rlp_bytes_encoded_len,s)=(Some(panSem.Return ret),t) ->
ret=ValWord(n2w(string_width n first)).
Proof.
intros C Nn Fb E;let p:=eval hnf in (function_body guestFn_rlp_bytes_encoded_len) in change(evaluate(p,s)=(Some(panSem.Return ret),t)) in E.
rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _)) in E;cbn [evaluate_body] in E.
lazymatch type of E with context[eval s ?g]=>assert(G:eval s g=Some(ValWord(if bare_octet n first then n2w 1 else n2w 0))) by
(cbn [eval extra.OPT_MMAP];rewrite Nn,Fb;unfold bare_octet;cbn [ValWord asm.word_cmp];
destruct(bool_decide(n=n2w 1)),((first<+n2w 128)%w);reflexivity);rewrite G in E end.
unfold string_width;destruct(bare_octet n first);cbn [ValWord] in E.
- rewrite(evaluate_eqn(panLang.Return _)) in E;cbn [evaluate_body eval] in E;injection E as <- _;reflexivity.
- rewrite(evaluate_eqn Skip) in E;cbn [evaluate_body] in E.
destruct(returned_bind_state _ _ _ _ _ _ _ _ E) as (vs & b & ls & rt & val & z & u & Args & Look & Call & End & _).
cbn [extra.OPT_MMAP eval] in Args;rewrite Nn in Args;injection Args as <-.
assert(D:FLOOKUP guest_table(strlit "rlp_header_len")=Some([(strlit "n",One)],(function_body guestFn_rlp_header_len,One))) by(vm_compute;reflexivity).
rewrite C in Look;destruct(unary_entry_value _ _ _ _ _ _ _ _ D Look) as (v & [= <-] & Arg & ->).
pose proof(exact_header_length(set_locals ls(dec_clock s)) z n val C Arg Call) as ->;set(h:=header_width n) in *.
apply returned_expression in End;cbn [eval extra.OPT_MMAP set_var set_locals locals] in End;rewrite !FLOOKUP_UPDATE in End.
change(FLOOKUP(locals s)(strlit "n")=Some(ValWord n)) in Nn.
cbn in End;rewrite Nn in End;change(Some(@ValWord 64(n2w h+(n+n2w 0))%w)=Some ret) in End.
injection End as <-;rewrite(proj1 WORD_ADD_0),<-word_add_n2w,n2w_w2n;reflexivity.
Qed.
End QapS.

Module Qaiz.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qae Qat QN QU.
Open Scope N_scope.
Import panLang.
Import QeU QkT QaT QgP QbP QdS QbV QQ.
Import QT.
Import Qhn QaB QjG Qiv Qig.
Import Qkm Qhc QJ QkQ QgJ Qk2 QjO Qi5 Qje Qhg QaF QcG.
Local Opaque evaluate.
Import Qg7 Qau QeC.
Import Ast.
Import Qda Qgb Qj5.
Import lemmas.
Import QaM.
Import alist.
Import panProps.
Import QbUb Q6p Q8Y.
Import QapS QbQ QaZ.
Definition first_octet {F} (s:state 64 F) key (n first:word 64):=
if (n2w 0<+n)%w then eval s(LoadByte(Var Local key))=Some(ValWord first) else first=n2w 0.
Lemma measure_first_octet {F} (s mid:state 64 F) n first:
has_word s(strlit "n")n ->first_octet s(strlit "p")n first ->
let entry:=set_var(strlit "fb")(ValWord(n2w 0))s in
evaluate(If (Cmp asm.Lower (panLang.Const(n2w 0))(Var Local(strlit "n")))
(Assign Local(strlit "fb")(LoadByte(Var Local(strlit "p")))) Skip,entry)=(None,mid) ->
has_word mid(strlit "fb")first.
Proof.
intros Nn H entry Run;rewrite evaluate_eqn in Run;cbn [evaluate_body eval entry set_var set_locals locals] in Run;
rewrite FLOOKUP_UPDATE,Nn in Run;cbn [ValWord asm.word_cmp] in Run.
destruct(decide(strlit "fb"=strlit "n")) in Run;[discriminate|];cbn [ValWord] in Run.
unfold first_octet in H;destruct((n2w 0<+n)%w).
- change(evaluate(Assign Local(strlit "fb")(LoadByte(Var Local(strlit "p"))),entry)=(None,mid)) in Run.
destruct(assignment_state _ _ _ _ Run) as (v & Read & ->).
assert(R:eval entry(LoadByte(Var Local(strlit "p")))=Some(ValWord first)).
{ cbn [eval entry set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact H. }
rewrite R in Read;injection Read as <-;unfold has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
- change(evaluate(Skip,entry)=(None,mid)) in Run;rewrite evaluate_eqn in Run;cbn [evaluate_body] in Run;injection Run as <-.
subst first;unfold has_word,entry;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
Qed.
Theorem exact_value_measure {F} (s t:state 64 F) n first ret:
code s=guest_table ->has_word s(strlit "n")n ->first_octet s(strlit "p")n first ->
evaluate(function_body guestFn_rlp_value_encoded_len,s)=(Some(panSem.Return ret),t) ->
ret=ValWord(n2w(string_width n first)).
Proof.
intros C Nn First E;destruct(returned_decl _ _ _ _ _ _ _ E) as (fb & u & [= <-] & Body & _).
lazymatch type of Body with evaluate(Seq ?p _,?st)=_=>destruct(seq_return_after p _ _ _ _
(fun a b w R=>ordinary_or_raise_sound p eq_refl a b (Some(panSem.Return w)) R) Body) as (mid & A & End);
assert(Nm:has_word mid(strlit "n")n) by(unfold has_word;rewrite(framed_sound (strlit "n") p eq_refl st mid None A I);
cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Nn) end.
assert(Cm:code mid=guest_table) by exact(eq_trans(evaluate_code_invariant _ _ _ _ A) C).
rewrite evaluate_eqn in End;cbn [evaluate_body extra.OPT_MMAP eval] in End;rewrite Nm in End.
pose proof(measure_first_octet s mid n first Nn First A) as Fst;rewrite Fst in End;cbn [option.OPTION_BIND] in End.
assert(D:FLOOKUP guest_table(strlit "rlp_bytes_encoded_len")=Some([(strlit "first_byte",One);(strlit "n",One)],(function_body guestFn_rlp_bytes_encoded_len,One))) by(vm_compute;reflexivity).
unfold lookup_code in End;rewrite Cm,D in End;destruct(_ && _)%bool in End;[|discriminate End].
destruct(clock mid=?0) in End;[discriminate End|];rewrite fix_clock_evaluate in End.
lazymatch type of End with context[evaluate(function_body _,?st)]=>set(entry:=st) in * end.
destruct(evaluate(function_body guestFn_rlp_bytes_encoded_len,entry)) as [[r|] z] eqn:Call in End;try destruct r;try discriminate End.
destruct(negb _) in End;[discriminate End|injection End as -> _];apply(exact_bytes_measure entry z n first ret Cm);[| |exact Call].
all:
unfold entry,has_word;cbn [set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity.
Qed.
End Qaiz.

Module Qaqt.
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
Import Qaj QN QT Qaa.
Open Scope N_scope.
Import Qda QEJ Qgb QaT QU QaL Qao Qa5 Qcy QJ QtM.
Local Opaque evaluate guest_table.
Import QaB QbQ QaZ QaA.
Import Q4p Q4q QkS QZD QZ QQ Qem Qag Qcc Qfn Ql0 QbV Qbs.
Import Qci Qgu QY Qcs.
Import Parameters SourceSemantics.

Import Qg7 QZ0 QRr Qd0 Qae Qat Qcp QgC QaW ProtectedGlobal QbV.
Import Q3b.
Import Q50 QSU Qa6 QaI QaC Q2C.
Import QgY QgO Qqx QSl QfG Qax QLF QOo Qau QGH.
Import Q13 QYF QpE Qbn.
Import Qk0.
Import Q6o Q5t Q7b.
Import QYG QacI.
Import QV6 Q2r QvW Qbu Qbh.
Import QkP Qb4.
Import Qjb.
Import QwZ QacJ Qa8 Qc9.
Import QjD Qes Qkp.
Import QamW Q6I.
Import QlC QcP.
Import QGn QamF.
Import QaM Qaiz QapS Q6p QapR Q8Y.
Local Opaque header_width.
Lemma written_long_width {F} (s t:state 64 F) dst len ret:
code s=guest_table ->has_word s(strlit "dst")dst ->has_word s(strlit "n")len ->
evaluate(string_long,s)=(Some(panSem.Return ret),t) ->
ret=ValWord(n2w(header_width len+w2n len)).
Proof.
intros C D Len E;destruct(returned_bind_state _ _ _ _ _ _ _ _ E) as (vs & pc & ls & sh & h & mid & last & Args & Look & Header & Tail & ->).
cbn [OPT_MMAP eval] in Args;rewrite D,Len in Args;injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "rlp_write_header")=Some([(strlit "dst",One);(strlit "base",One);(strlit "n",One)],(function_body guestFn_rlp_write_header,One))) by (vm_compute;reflexivity).
unfold lookup_code in Look;rewrite C,Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Header with evaluate(_,?st)=_=>set(entry:=st) in * end.
assert(Base:has_word entry(strlit "dst")dst) by (unfold entry,has_word;cbn [set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(Nn:has_word entry(strlit "n")len) by (unfold entry,has_word;cbn [set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
pose proof(written_header_width entry mid len h C Nn Header) as ->;set(width:=header_width len) in *.
lazymatch type of Tail with evaluate(_,?st)=_=>set(bound:=st) in * end.
destruct(returning_sequence string_copy _ bound last ret eq_refl Tail) as (u & Copy & Ret).
assert(Db:has_word bound(strlit "dst")dst) by (unfold bound,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact D).
assert(Nb:has_word bound(strlit "n")len) by (unfold bound,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Len).
assert(Hb:has_word bound(strlit "h")(n2w width)) by (unfold bound,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(L:forall key,FLOOKUP(locals u)key=FLOOKUP(locals bound)key) by(intro key;apply(framed_sound key string_copy eq_refl _ _ _ Copy Logic.I)).
assert(V:eval u(Op asm.Add[loc "h";loc "n"])=Some(ValWord(n2w(width+w2n len)))).
{ cbn [eval loc OPT_MMAP];rewrite !L,Hb,Nb;change(Some(ValWord(n2w width+(len+n2w 0))%w)=Some(ValWord(n2w(width+w2n len))));rewrite(proj1 WORD_ADD_0),<-word_add_n2w,n2w_w2n;reflexivity. }
exact(proj1(encoding_return u last _ _ _ V Ret)).
Qed.



Theorem exact_string_width {F} (s t:state 64 F) dst len first ret:
code s=guest_table ->has_word s(strlit "dst")dst ->has_word s(strlit "n")len ->first_octet s(strlit "src")len first ->
evaluate(encode_bytes,s)=(Some(panSem.Return ret),t) ->ret=ValWord(n2w(string_width len first)).
Proof.
intros C D Len First E;rewrite evaluate_eqn in E;cbn [encode_bytes function_body guestFn_rlp_encode_bytes body evaluate_body] in E;rewrite fix_clock_evaluate in E.
rewrite(evaluate_eqn(If _ _ _)) in E;cbn [evaluate_body eval] in E;rewrite Len in E;cbn [ValWord asm.word_cmp] in E.
unfold string_width,bare_octet;destruct(bool_decide(len=n2w 1)) eqn:One.
2:{ change(negb(bool_decide(n2w 0=n2w 0:>word 64))) with false in E;cbn iota in E;rewrite(evaluate_eqn Skip) in E;exact(written_long_width s t dst len ret C D Len E). }
apply bool_decide_spec in One;subst len;change(eval s(LoadByte(Var Local(strlit "src")))=Some(ValWord first)) in First.
change(negb(bool_decide(n2w 1=n2w 0:>word 64))) with true in E;cbn iota in E.
rewrite(evaluate_eqn(Dec _ _ _ _)) in E;cbn [evaluate_body] in E;rewrite First in E;destruct(bool_decide _) in E;[|discriminate E].
set(bound:=set_locals(locals s |+ (strlit "b",ValWord first))s) in *.
rewrite(evaluate_eqn(If _ _ _)) in E;cbn [evaluate_body] in E.
lazymatch type of E with context[eval ?st ?g]=>assert(G:eval st g=Some(ValWord(if(first<+n2w 128)%w then n2w 1 else n2w 0))) by
(cbn [eval bound set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity);rewrite G in E end.
destruct((first<+n2w 128)%w);cbn [ValWord] in E.
- change(negb(bool_decide(n2w 1=n2w 0:>word 64))) with true in E;cbn iota in E.
lazymatch type of E with context[evaluate(?p,bound)]=>destruct(evaluate(p,bound)) as [[r|] u] eqn:Arm end.
+ injection E as -> <-;assert(Db:has_word bound(strlit "dst")dst) by(unfold bound,has_word;cbn [set_locals locals];rewrite FLOOKUP_UPDATE;exact D).
exact(proj1(return_single_byte _ _ _ _ _ Db Arm)).
+ destruct(seq_done _ _ _ _ Arm) as (z & _ & Impossible);rewrite evaluate_eqn in Impossible;discriminate Impossible.
- change(negb(bool_decide(n2w 0=n2w 0:>word 64))) with false in E;cbn iota in E;rewrite(evaluate_eqn Skip) in E;cbn [evaluate_body] in E.
lazymatch type of E with evaluate(_,?st)=_=>set(resumed:=st) in * end.
apply(written_long_width resumed t dst (n2w 1) ret C);[| |exact E].
all:unfold resumed,bound,has_word;cbn [set_var set_locals locals res_var];destruct(FLOOKUP(locals s)(strlit "b"));rewrite ?FLOOKUP_UPDATE,?DOMSUB_FLOOKUP_THM,?FLOOKUP_UPDATE;exact D || exact Len.
Qed.
End Qaqt.

Module QUa.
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
Import Qaj QN QT Qaa.
Open Scope N_scope.
Import Qda QEJ Qgb QaT QU QaL Qao Qa5 Qcy QJ QtM.
Local Opaque evaluate guest_table.
Import QaB QbQ QaZ QaA.
Import Q4p Q4q QkS QZD QZ QQ Qem Qag Qcc Qfn Ql0 QbV Qbs.
Import Qci Qgu QY Qcs.
Import Parameters SourceSemantics.

Import Qg7 QZ0 QRr Qd0 Qae Qat Qcp QgC QaW ProtectedGlobal QbV.
Import Q3b.
Import Q50 QSU Qa6 QaI QaC Q2C.
Import QgY QgO Qqx QSl QfG Qax QLF QOo Qau QGH.
Import Q13 QYF QpE Qbn.
Import Qk0.
Import Q6o Q5t Q7b.
Import QYG QacI.
Import QV6 Q2r QvW Qbu Qbh.
Import QkP Qb4.
Import Qjb.
Import QwZ QacJ Qa8 Qc9.
Import QjD Qes Qkp.
Import QamW Q6I.
Import QlC QcP.
Import QGn QamF.
Definition string_frontier (dst:word 64):=N.max(w2n dst+9)(heapEnd+31).
Lemma completed_string_copy {F} (s t:state 64 F) dst len h:
mapped s ->has_word s(strlit "dst")dst ->has_word s(strlit "h")(n2w h) ->
has_word s(strlit "n")len ->h<=9 ->w2n dst+128<dimword 64 ->
evaluate(string_copy,s)=(None,t) ->w2n dst+h+w2n len<=string_frontier dst /\locals t=locals s /\globals t=globals s /\unchanged_around_bytes s t (w2n dst+h)(w2n len).
Proof.
intros M D H Len Small Fit E;pose proof(proj1 M) as C;destruct(ordinary_call_exit _ _ _ _ _ E Logic.I) as (vs & pc & ls & sh & val & z & Args & Look & Call & _ & ->).
assert(A:eval s(Op asm.Add[loc "dst";loc "h"])=Some(ValWord(dst+n2w h)%w)) by
(cbn [eval loc OPT_MMAP];rewrite D,H;change(Some(ValWord(dst+(n2w h+n2w 0))%w)=Some(ValWord(dst+n2w h)%w));rewrite(proj1 WORD_ADD_0);reflexivity).
change(OPT_MMAP(eval s)[Op asm.Add[loc "dst";loc "h"];loc "src";loc "n"]=Some vs) in Args.
cbn [OPT_MMAP] in Args;rewrite A in Args;destruct(eval s(loc "src")) as [src|] in Args;[|discriminate Args].
change(eval s(loc "n")=Some(ValWord len)) in Len;rewrite Len in Args;injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "memcpy")=Some([(strlit "dst",One);(strlit "src",One);(strlit "n",One)],(function_body guestFn_memcpy,One))) by (vm_compute;reflexivity).
unfold lookup_code in Look;rewrite C,Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st) in * end.
assert(Base:has_word entry(strlit "dst")(dst+n2w h)%w) by (unfold entry,has_word;cbn [set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(Nn:has_word entry(strlit "n")(n2w(w2n len))) by (unfold entry,has_word;cbn [set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST,n2w_w2n;reflexivity).
assert(Start:w2n(dst+n2w h)%w=w2n dst+h) by (apply frame_slot_offset;lia).
assert(Physical:heapEnd+128<dimword 64) by (vm_compute;reflexivity).
assert(End:w2n(dst+n2w h)%w+w2n len<=copy_frontier(dst+n2w h)%w).
{ apply(completed_memcpy_length entry z _ len val M Base);[rewrite n2w_w2n in Nn;exact Nn|unfold copy_frontier;rewrite Start;lia|exact Call]. }
unfold copy_frontier in End;rewrite Start in End;split;[unfold string_frontier;lia|].
split;[reflexivity|split;[exact(memcpy_globals entry z _ C Call)|]].
rewrite <-Start;apply(copied_range entry z _ (w2n len) val Base Nn);[lia|rewrite Start;lia|exact Call].
Qed.
Lemma completed_string_long {F} (s t:state 64 F) dst len ret:
mapped s ->has_word s(strlit "dst")dst ->has_word s(strlit "n")len ->
w2n dst+128<dimword 64 ->evaluate(string_long,s)=(Some(panSem.Return ret),t) ->
exists k,1<=k /\w2n dst+k<=string_frontier dst /\ret=ValWord(n2w k) /\globals t=globals s /\unchanged_around_bytes s t (w2n dst) k.
Proof.
intros M D Len Fit E;pose proof(proj1 M) as C;destruct(returned_bind_state _ _ _ _ _ _ _ _ E) as (vs & pc & ls & sh & h & mid & last & Args & Look & Header & Tail & ->).
cbn [OPT_MMAP eval] in Args;rewrite D,Len in Args;injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "rlp_write_header")=Some([(strlit "dst",One);(strlit "base",One);(strlit "n",One)],(function_body guestFn_rlp_write_header,One))) by (vm_compute;reflexivity).
unfold lookup_code in Look;rewrite C,Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Header with evaluate(_,?st)=_=>set(entry:=st) in * end.
assert(Base:has_word entry(strlit "dst")dst) by (unfold entry,has_word;cbn [set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(Nn:has_word entry(strlit "n")len) by (unfold entry,has_word;cbn [set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
destruct(rlp_header_output_range entry mid dst len h C Base Nn ltac:(lia) Header) as (width & Small & -> & G & Prefix).
lazymatch type of Tail with evaluate(_,?st)=_=>set(bound:=st) in * end.
destruct(returning_sequence string_copy _ bound last ret eq_refl Tail) as (u & Copy & Ret).
assert(Db:has_word bound(strlit "dst")dst) by (unfold bound,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact D).
assert(Nb:has_word bound(strlit "n")len) by (unfold bound,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Len).
assert(Hb:has_word bound(strlit "h")(n2w width)) by (unfold bound,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Mb:mapped bound) by exact(mapped_preserved _ entry _ _ Header M).
destruct(completed_string_copy bound u dst len width Mb Db Hb Nb (proj2 Small) Fit Copy) as (End & L & G' & Bytes).
assert(V:eval u(Op asm.Add[loc "h";loc "n"])=Some(ValWord(n2w(width+w2n len)))).
{ cbn [eval loc OPT_MMAP];rewrite L,Hb,Nb;change(Some(ValWord(n2w width+(len+n2w 0))%w)=Some(ValWord(n2w(width+w2n len))));rewrite(proj1 WORD_ADD_0),<-word_add_n2w,n2w_w2n;reflexivity. }
destruct(encoding_return u last _ _ _ V Ret) as (-> & ->).
exists(width+w2n len);split;[lia|split;[lia|split;[reflexivity|split;[exact(eq_trans G' G)|]]]];intros a Outside;change(memory u a=memory s a);rewrite Bytes by (destruct Outside;[left|right];lia).
apply Prefix;destruct Outside;[left|right];lia.
Qed.


Theorem completed_bytes_output {F} (s t:state 64 F) dst len ret:
mapped s ->has_word s(strlit "dst")dst ->has_word s(strlit "n")len ->w2n dst+128<dimword 64 ->
evaluate(encode_bytes,s)=(Some(panSem.Return ret),t) ->
exists k,1<=k /\w2n dst+k<=string_frontier dst /\ret=ValWord(n2w k) /\globals t=globals s /\unchanged_around_bytes s t (w2n dst) k.
Proof.
intros M D Len Fit E;eapply(byte_string_cases s t dst len ret);[exact D|exact Len| | |exact E].
- intros (R & G & Mem);exists 1;split;[lia|split;[unfold string_frontier;lia|auto]].
- intros u Cu Dom Du Nu G Mem Run;assert(Mu:mapped u) by (split;[rewrite Cu;apply M|rewrite Dom;apply M]).
destruct(completed_string_long u t dst len ret Mu Du Nu Fit Run) as (k & Lo & Hi & R & Gu & Outside).
exists k;split;[exact Lo|split;[exact Hi|split;[exact R|split;[congruence|intros a H;rewrite <-Mem;exact(Outside a H)]]]].
Qed.
End QUa.

Module QaqK.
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
Import Qaj QN QT Qaa.
Open Scope N_scope.
Import Qda QEJ Qgb QaT QU QaL Qao Qa5 Qcy QJ QtM.
Local Opaque evaluate guest_table.
Import QaB QbQ QaZ QaA.
Import Q4p Q4q QkS QZD QZ QQ Qem Qag Qcc Qfn Ql0 QbV Qbs.
Import Qci Qgu QY Qcs.
Import Parameters SourceSemantics.

Import Qg7 QZ0 QRr Qd0 Qae Qat Qcp QgC QaW ProtectedGlobal QbV.
Import Q3b.
Import Q50 QSU Qa6 QaI QaC Q2C.
Import QgY QgO Qqx QSl QfG Qax QLF QOo Qau QGH.
Import Q13 QYF QpE Qbn.
Import Qk0.
Import Q6o Q5t Q7b.
Import QYG QacI.
Import QV6 Q2r QvW Qbu Qbh.
Import QkP Qb4.
Import Qjb.
Import QwZ QacJ Qa8 Qc9.
Import QjD Qes Qkp.
Import QamW Q6I.
Import QlC QcP.
Import QGn QamF.
Import QaM Qaiz QapS Q6p QapR Q8Y.
Local Opaque header_width.
Import Qaqt QUa.
Lemma completed_exact_footprint {F} (write written:state 64 F) dst len first emitted:
mapped write ->has_word write(strlit "dst")dst ->has_word write(strlit "n")len ->first_octet write(strlit "src")len first ->
w2n dst+128<dimword 64 ->w2n len+9<dimword 64 ->evaluate(encode_bytes,write)=(Some(panSem.Return emitted),written) ->
globals written=globals write /\unchanged_around_bytes write written (w2n dst)(string_width len first).
Proof.
intros Map D Nn First Fit Size Written.
destruct(completed_bytes_output write written dst len emitted Map D Nn Fit Written) as (k & _ & Cap & Ret & G & Area).
rewrite(exact_string_width write written dst len first emitted (proj1 Map) D Nn First Written) in Ret.
injection Ret as Eq;assert(Bk:k<dimword 64) by(unfold string_frontier in Cap;change heapEnd with 33806089704 in Cap;change(dimword 64) with 18446744073709551616 in *;lia).
assert(Bs:string_width len first<dimword 64) by(unfold string_width;destruct(bare_octet len first);[change(1<18446744073709551616);lia|pose proof(header_width_bounds len);lia]).
rewrite !N.mod_small in Eq by assumption;rewrite Eq;auto.
Qed.
End QaqK.

Module Qagv.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qae Qat QN QU.
Open Scope N_scope.
Import panLang.
Import QeU QkT QaT QgP QbP QdS QbV QQ.
Import QT.
Import Qhn QaB QjG Qiv Qig.
Import Qkm Qhc QJ QkQ QgJ Qk2 QjO Qi5 Qje Qhg QaF QcG.
Local Opaque evaluate.
Import Qg7 Qau QeC.
Import Ast.
Import Qda Qgb Qj5.
Import lemmas.
Import QaM.
Import alist.
Import panProps.
Import QbQ QiY QlD Qkn QaI QeR QdQ.
Import asm.
Import Qabn.
Definition offset_key:=strlit "off".


Definition reference_write_loop:=match fill_buffer with
|DecCall _ _ _ _ (Seq _ (Dec _ _ _ (Seq (If _ _ (Dec _ _ _ (Seq p _))) _)))=>p|_=>panLang.Skip end.
Definition write_guard:=Cmp Less(named "j")(panLang.Const(n2w 16)):exp 64.
Definition reference_write_step:=match reference_write_loop with While _ p=>p|_=>panLang.Skip end.
Lemma offset_add {F} (s t:state 64 F) key n m:has_word s offset_key(n2w n) ->has_word s key(n2w m) ->
evaluate(Assign Local offset_key(Op Add[Var Local offset_key;Var Local key]),s)=(None,t) ->
has_word t offset_key(n2w(n+m)).
Proof.
intros Nn Mm E;destruct(assignment_state _ _ _ _ E) as (v & A & ->).
cbn [eval extra.OPT_MMAP] in A;rewrite Nn,Mm in A.
change(Some(@ValWord 64(n2w n+(n2w m+n2w 0))%w)=Some v) in A;rewrite(proj1 WORD_ADD_0),word_add_n2w in A;injection A as <-.
unfold has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
Qed.
End Qagv.

Module Qaof.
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
Import Qaj QN QT Qaa.
Open Scope N_scope.
Import Qda QEJ Qgb QaT QU QaL Qao Qa5 Qcy QJ QtM.
Local Opaque evaluate guest_table.
Import QaB QbQ QaZ QaA.
Import Q4p Q4q QkS QZD QZ QQ Qem Qag Qcc Qfn Ql0 QbV Qbs.
Import Qci Qgu QY Qcs.
Import Parameters SourceSemantics.

Import Qg7 QZ0 QRr Qd0 Qae Qat Qcp QgC QaW ProtectedGlobal QbV.
Import Q3b.
Import Q50 QSU Qa6 QaI QaC Q2C.
Import QgY QgO Qqx QSl QfG Qax QLF QOo Qau QGH.
Import Q13 QYF QpE Qbn.
Import Qk0.
Import Q6o Q5t Q7b.
Import QYG QacI.
Import QV6 Q2r QvW Qbu Qbh.
Import QkP Qb4.
Import Qjb.
Import QwZ QacJ Qa8 Qc9.
Import QjD Qes Qkp.
Import QamW Q6I.
Import QlC QcP.
Import QGn QamF.
Import QaM Qaiz QapS Q6p QapR Q8Y.
Local Opaque header_width.
Import QUa.
Import QaqK Qaqt Qagv.
Definition first_at {F} (s:state 64 F) (src n first:word 64):=
if (n2w 0<+n)%w then eval s(LoadByte(panLang.Const src))=Some(ValWord first) else first=n2w 0.

Lemma encoding_binding {F} (s t:state 64 F) key dest source size tail dst ptr len first:
mapped s ->eval s dest=Some(ValWord dst) ->eval s source=Some(ValWord ptr) ->eval s size=Some(ValWord len) ->
first_at s ptr len first ->w2n dst+128<dimword 64 ->w2n len+9<dimword 64 ->
evaluate(DecCall key One(strlit "rlp_encode_bytes")[dest;source;size]tail,s)=(None,t) ->
exists write last,let width:=string_width len first in
evaluate(tail,write)=(None,last) /\t=leave_local s last key /\globals write=globals s /\
locals write=locals s |+ (key,ValWord(n2w width)) /\mapped write /\be write=be s /\
unchanged_around_bytes s write (w2n dst) width.
Proof.
intros Map D P Nn First Room Size Run.
destruct(normal_bind _ _ _ _ _ _ _ Run) as (vs & pc & ls & rt & v & z & last & A & L & Exec & Tail & End).
cbn [extra.OPT_MMAP] in A;rewrite D,P,Nn in A;injection A as <-.
assert(Fn:FLOOKUP guest_table(strlit "rlp_encode_bytes")=Some([(strlit "dst",One);(strlit "src",One);(strlit "n",One)],(encode_bytes,One))) by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Map),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Exec with evaluate(_,?st)=_=>set(entry:=st) in * end.
assert(Keys:has_word entry(strlit "dst")dst /\has_word entry(strlit "src")ptr /\has_word entry(strlit "n")len).
{ unfold entry,has_word;cbn [set_locals locals list.ZIP list.MAP List.map];rewrite !FLOOKUP_FUPDATE_LIST;repeat split;reflexivity. }
destruct Keys as (Dst & Src & Len).
assert(Obs:first_octet entry(strlit "src")len first).
{ unfold first_octet,first_at in *;destruct((n2w 0<+len)%w);[cbn [eval];rewrite Src|];exact First. }
pose proof(exact_string_width entry z dst len first v (proj1 Map) Dst Len Obs Exec) as ->.
destruct(completed_exact_footprint entry z dst len first _ Map Dst Len Obs Room Size Exec) as (G & Frame).
lazymatch type of Tail with evaluate(_,?st)=_=>exists st,last end.
exact(conj Tail(conj End(conj G(conj eq_refl(conj(mapped_preserved _ entry z _ Exec Map) (conj (proj1(proj2(proj2(evaluate_invariants _ _ _ _ Exec)))) Frame)))))).
Qed.
End Qaof.

Module Qah0.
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
Import Qaj QN QT Qaa.
Open Scope N_scope.
Import Qda QEJ Qgb QaT QU QaL Qao Qa5 Qcy QJ QtM.
Local Opaque evaluate guest_table.
Import QaB QbQ QaZ QaA.
Import Q4p Q4q QkS QZD QZ QQ Qem Qag Qcc Qfn Ql0 QbV Qbs.
Import Qci Qgu QY Qcs.
Import Parameters SourceSemantics.

Import Qg7 QZ0 QRr Qd0 Qae Qat Qcp QgC QaW ProtectedGlobal QbV.
Import Q3b.
Import Q50 QSU Qa6 QaI QaC Q2C.
Import QgY QgO Qqx QSl QfG Qax QLF QOo Qau QGH.
Import Q13 QYF QpE Qbn.
Import Qk0.
Import Q6o Q5t Q7b.
Import QYG QacI.
Import QV6 Q2r QvW Qbu Qbh.
Import QkP Qb4.
Import Qjb.
Import QwZ QacJ Qa8 Qc9.
Import QjD Qes Qkp.
Import QamW Q6I.
Import QlC QcP.
Import QGn QamF.
Import QaM Qaiz QapS Q6p QapR Q8Y.
Local Opaque header_width.
Import QUa.
Import QaqK Qaqt Qagv.
Import Qaof.
Definition fill_cursor:exp 64:=Op asm.Add [Var Local(strlit "buf");Var Local offset_key].
Definition advance_output key:prog 64:=Assign Local offset_key(Op asm.Add[Var Local offset_key;Var Local key]).
Definition emit_value key src len:=DecCall key One(strlit "rlp_encode_bytes")[fill_cursor;src;len](advance_output key).
Lemma cursor_value {F} (s:state 64 F) buf off:has_word s(strlit "buf")buf ->has_word s offset_key(n2w off) ->
eval s fill_cursor=Some(ValWord(buf+n2w off)%w).
Proof.
intros B O;cbn [fill_cursor eval extra.OPT_MMAP];rewrite B,O.
change(Some(@ValWord 64(buf+(n2w off+n2w 0))%w)=Some(ValWord(buf+n2w off)%w));rewrite(proj1 WORD_ADD_0);reflexivity.
Qed.
Theorem emit_value_interval {F} (s t:state 64 F) key source size buf off ptr len first:
key<>offset_key ->mapped s ->has_word s(strlit "buf")buf ->has_word s offset_key(n2w off) ->
eval s source=Some(ValWord ptr) ->eval s size=Some(ValWord len) ->first_at s ptr len first ->
w2n buf+off+128<dimword 64 ->w2n len+9<dimword 64 ->
evaluate(emit_value key source size,s)=(None,t) ->
has_word t offset_key(n2w(off+string_width len first)) /\globals t=globals s /\
unchanged_around_bytes s t (w2n buf+off)(string_width len first).
Proof.
intros K Map B O P Nn First Room Size Run.
assert(At:w2n(buf+n2w off)%w=w2n buf+off) by(apply frame_slot_offset;lia).
destruct(encoding_binding s t key fill_cursor source size (advance_output key) (buf+n2w off)%w ptr len first
Map (cursor_value s buf off B O) P Nn First ltac:(rewrite At;lia) Size Run)
as (st & fin & Adv & -> & G & L & _ & _ & Frame).
assert(Old:has_word st offset_key(n2w off)).
{ unfold has_word;rewrite L,FLOOKUP_UPDATE;destruct(decide _);congruence. }
assert(W:has_word st key(n2w(string_width len first))).
{ unfold has_word;rewrite L,FLOOKUP_UPDATE;destruct(decide _);congruence. }
pose proof(offset_add st fin key off (string_width len first) Old W Adv) as Updated.
destruct(assignment_state _ _ _ _ Adv) as (v & Read & ->).
split;[apply leave_word;assumption|split;[exact G|rewrite At in Frame;exact Frame]].
Qed.
End Qah0.

Module QaiA.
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
Import Qaj QN QT Qaa.
Open Scope N_scope.
Import Qda QEJ Qgb QaT QU QaL Qao Qa5 Qcy QJ QtM.
Local Opaque evaluate guest_table.
Import QaB QbQ QaZ QaA.
Import Q4p Q4q QkS QZD QZ QQ Qem Qag Qcc Qfn Ql0 QbV Qbs.
Import Qci Qgu QY Qcs.
Import Parameters SourceSemantics.

Import Qg7 QZ0 QRr Qd0 Qae Qat Qcp QgC QaW ProtectedGlobal QbV.
Import Q3b.
Import Q50 QSU Qa6 QaI QaC Q2C.
Import QgY QgO Qqx QSl QfG Qax QLF QOo Qau QGH.
Import Q13 QYF QpE Qbn.
Import Qk0.
Import Q6o Q5t Q7b.
Import QYG QacI.
Import QV6 Q2r QvW Qbu Qbh.
Import QkP Qb4.
Import Qjb.
Import QwZ QacJ Qa8 Qc9.
Import QjD Qes Qkp.
Import QamW Q6I.
Import QlC QcP.
Import QGn QamF.
Import QaM Qaiz QapS Q6p QapR Q8Y.
Local Opaque header_width.
Import QUa.
Import QaqK Qaqt Qagv.
Import Qaof.
Import Qah0 Qabn.
Import alignment.
Definition leaf_field n:exp 64:=panLang.Load One(increment(strlit "node")(n2w n)).
Definition leaf_value_output:=emit_value(strlit "w2")(leaf_field 48)(leaf_field 56).
Definition nonbranch_output:=match buffer_tail with
|Seq _ (Dec _ _ _ (Seq(If _ p _) _))=>p|_=>panLang.Skip end.
Definition after_compact:=match nonbranch_output with DecCall _ _ _ _ p=>p|_=>panLang.Skip end.


Lemma first_at_frame {F} (s t:state 64 F) ptr len first:memaddrs t=memaddrs s ->be t=be s ->
memory t(byte_align ptr)=memory s(byte_align ptr) ->
first_at s ptr len first ->first_at t ptr len first.
Proof.
intros D B M;unfold first_at;destruct((n2w 0<+len)%w);[|auto].
cbn [eval ValWord];unfold mem_load_byte;rewrite D,B,M;auto.
Qed.
Lemma leaf_field_frame {F} (s t:state 64 F) node slot:has_word s(strlit "node")node ->
has_word t(strlit "node")node ->memaddrs t=memaddrs s ->
memory t(node+n2w slot)%w=memory s(node+n2w slot)%w ->eval t(leaf_field slot)=eval s(leaf_field slot).
Proof.
intros N T D M;unfold leaf_field;cbn [eval is_wf_shape];rewrite (increment_eval _ _ _ _ N),(increment_eval _ _ _ _ T).
cbn [ValWord mem_load mem_load_f];rewrite D,M;reflexivity.
Qed.
End QaiA.

Module QasD.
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
Import Qaj QN QT Qaa.
Open Scope N_scope.
Import Qda QEJ Qgb QaT QU QaL Qao Qa5 Qcy QJ QtM.
Local Opaque evaluate guest_table.
Import QaB QbQ QaZ QaA.
Import Q4p Q4q QkS QZD QZ QQ Qem Qag Qcc Qfn Ql0 QbV Qbs.
Import Qci Qgu QY Qcs.
Import Parameters SourceSemantics.

Import Qg7 QZ0 QRr Qd0 Qae Qat Qcp QgC QaW ProtectedGlobal QbV.
Import Q3b.
Import Q50 QSU Qa6 QaI QaC Q2C.
Import QgY QgO Qqx QSl QfG Qax QLF QOo Qau QGH.
Import Q13 QYF QpE Qbn.
Import Qk0.
Import Q6o Q5t Q7b.
Import QYG QacI.
Import QV6 Q2r QvW Qbu Qbh.
Import QkP Qb4.
Import Qjb.
Import QwZ QacJ Qa8 Qc9.
Import QjD Qes Qkp.
Import QamW Q6I.
Import QlC QcP.
Import QGn QamF.
Import QaM Qaiz QapS Q6p QapR Q8Y.
Local Opaque header_width.
Import QUa.
Import QaqK Qaqt Qagv.
Import Qaof.
Import Qah0 Qabn.
Import alignment.
Import QaiA.
Theorem leaf_output_effect {F} (s t:state 64 F) node buf off compact clen cf value vlen vf:
mapped s ->has_word s(strlit "node")node ->has_word s(strlit "k")(n2w 1) ->
has_word s(strlit "buf")buf ->has_word s offset_key(n2w off) ->
has_word s(strlit "cbuf")compact ->has_word s(strlit "clen")clen ->
first_at s compact clen cf ->first_at s value vlen vf ->
eval s(leaf_field 48)=Some(ValWord value) ->eval s(leaf_field 56)=Some(ValWord vlen) ->
let start:=w2n buf+off in let key_size:=string_width clen cf in let val_size:=string_width vlen vf in
start+key_size+128<dimword 64 ->w2n clen+9<dimword 64 ->w2n vlen+9<dimword 64 ->
(forall a,In a [(node+n2w 48)%w;(node+n2w 56)%w] \/((n2w 0<+vlen)%w=true /\a=byte_align value) ->
w2n a+8<=start \/start+key_size<=w2n a) ->
evaluate(nonbranch_output,s)=(None,t) ->
has_word t offset_key(n2w(off+key_size+val_size)) /\globals t=globals s /\
unchanged_around_bytes s t start(key_size+val_size).
Proof.
intros Map Node Kind Buf Off Compact Length CFirst VFirst Ptr Size start ks vs Room CS VS Disjoint Run.
assert(KAt:w2n(buf+n2w off)%w=start) by(unfold start;apply frame_slot_offset;lia).
destruct(encoding_binding s t (strlit "w") fill_cursor (Var Local(strlit "cbuf")) (Var Local(strlit "clen"))
after_compact (buf+n2w off)%w compact clen cf Map (cursor_value _ _ _ Buf Off) Compact Length
CFirst ltac:(rewrite KAt;lia) CS Run) as (st & last & Tail & -> & G & L & Ms & Endian & Frame).
change(unchanged_around_bytes s st (w2n(buf+n2w off)%w) ks) in Frame;rewrite KAt in Frame.
destruct(seq_done _ _ _ _ Tail) as (mid & Adv & Choice).
assert(Old:has_word st offset_key(n2w off)) by(unfold has_word;rewrite L,FLOOKUP_UPDATE;exact Off).
assert(Emit:has_word st(strlit "w")(n2w ks)) by(unfold has_word;rewrite L,FLOOKUP_UPDATE;reflexivity).
pose proof(offset_add st mid (strlit "w") off ks Old Emit Adv) as New.
destruct(assignment_state _ _ _ _ Adv) as (v & _ & ->).
lazymatch type of Choice with evaluate(_,?mid)=_=>set(current:=mid) in * end.
assert(Keys:has_word current(strlit "k")(n2w 1) /\has_word current(strlit "buf")buf /\has_word current(strlit "node")node).
{ unfold current,has_word;cbn [set_var set_locals locals];rewrite L,!FLOOKUP_UPDATE;auto. }
destruct Keys as (K & B & N).
rewrite evaluate_eqn in Choice;cbn [evaluate_body eval] in Choice;rewrite K in Choice.
change(evaluate(leaf_value_output,current)=(None,last)) in Choice.
assert(D:memaddrs current=memaddrs s) by(exact(eq_trans(proj2 Ms)(eq_sym(proj2 Map)))).
assert(Fields:forall i,In i [48;56] ->eval current(leaf_field i)=eval s(leaf_field i)).
{ intros i I;apply(leaf_field_frame s current node i Node N D);apply Frame;apply Disjoint;left.
destruct I as [<-|[<-|[]]];cbn;auto. }
assert(First:first_at current value vlen vf).
{ destruct((n2w 0<+vlen)%w) eqn:Positive.
- apply(first_at_frame s current value vlen vf D Endian);[apply Frame,Disjoint;auto|exact VFirst].
- unfold first_at in *;rewrite Positive in *;exact VFirst. }
destruct(emit_value_interval current last (strlit "w2") (leaf_field 48)(leaf_field 56) buf (off+ks) value vlen vf
ltac:(discriminate) Ms B New (eq_trans(Fields 48 ltac:(cbn;auto)) Ptr) (eq_trans(Fields 56 ltac:(cbn;auto)) Size)
First ltac:(unfold start in Room;lia) VS Choice) as (Done & G2 & Far).
split;[apply leave_word;[discriminate|exact Done]|split;[change(globals last=globals s);exact(eq_trans G2 G)|]].
intros a Away;change(memory last a=memory s a);rewrite Far by(unfold start in Away;lia);apply Frame;lia.
Qed.
End QasD.

Module Qasi.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qae Qat QN QU.
Open Scope N_scope.
Import panLang.
Import QeU QkT QaT QgP QbP QdS QbV QQ.
Import QT.
Import Qhn QaB QjG Qiv Qig.
Import Qkm Qhc QJ QkQ QgJ Qk2 QjO Qi5 Qje Qhg QaF QcG.
Local Opaque evaluate.
Import Qg7 Qau QeC.
Import Ast.
Import Qda Qgb Qj5.
Import lemmas.
Import QaM.
Import alist.
Import panProps.
Import QbQ QiY QlD Qkn QaI QeR QdQ.
Import asm.
Import QkU Qaj QaC Qaq Qa8.
Import Ql4 Qmv.
Import Qgt QaZ Qa1 Qig Qd0 Qci QjD Qag Qjh.
Import Qa6 QZ.
Import Qer QlY QlS Qld.
Import Parameters.
Import Qk5 Qmi Qmh QmW Qmk.
Import Qmr.
Local Opaque guest_table.
Import QlO Qmm QhJ.
Import QmI.
Local Opaque guest_table.
Import Ql8 ProtectedGlobal Qj0 Qeh QaW.
Import Qmo QlJ QhA.
Import QaA Qes QaC Qabn QaI.
Definition publish_rlp:=match buffer_tail with Seq _ (Dec _ _ _ (Seq _ final))=>final|_=>panLang.Skip end.
Lemma publish_rlp_effect {F} (s t:state 64 F) node buf off ret:
has_word s (strlit "node")node ->has_word s(strlit "buf")buf ->has_word s(strlit "off")off ->
evaluate(publish_rlp,s)=(Some(panSem.Return ret),t) ->
ret=ValWord(n2w 0) /\memory t(node+n2w 8)%w=panSem.Word buf /\memory t(node+n2w 16)%w=panSem.Word off /\
(forall a,a<>(node+n2w 8)%w ->a<>(node+n2w 16)%w ->memory t a=memory s a).
Proof.
intros Node Buf Off E;change(evaluate(Seq(panLang.Store (increment(strlit "node")(n2w 8))(Var Local(strlit "buf")))
(Seq(panLang.Store (increment(strlit "node")(n2w 16))(Var Local(strlit "off")))(panLang.Return(panLang.Const(n2w 0)))),s)=(Some(panSem.Return ret),t)) in E.
destruct(returning_sequence (panLang.Store (increment(strlit "node")(n2w 8))(Var Local(strlit "buf"))) _ _ _ _ eq_refl E) as (u & Store & Tail).
destruct(returning_sequence (panLang.Store (increment(strlit "node")(n2w 16))(Var Local(strlit "off"))) _ _ _ _ eq_refl Tail) as (v & Write & End).
pose proof(proj1(store_keeps_bindings _ _ _ _ Store)) as Lu.
assert(Nu:has_word u(strlit "node")node) by(unfold has_word;rewrite Lu;exact Node).
assert(Ou:eval u(Var Local(strlit "off"))=Some(ValWord off)) by(cbn [eval];rewrite Lu;exact Off).
destruct(stored_word s u (increment(strlit "node")(n2w 8))(Var Local(strlit "buf")) _ buf (increment_eval _ _ _ _ Node) Buf Store) as (_ & Cached & Outside).
destruct(stored_word u v (increment(strlit "node")(n2w 16))(Var Local(strlit "off")) _ off (increment_eval _ _ _ _ Nu) Ou Write) as (_ & Size & Rest).
destruct(encoding_return v t (panLang.Const(n2w 0)) _ ret eq_refl End) as (-> & ->);split;[reflexivity|].
cbn [empty_locals set_locals memory].
split;[rewrite Rest;[exact Cached|intro Same;apply offset_equal in Same;change(dimword 64) with 18446744073709551616 in *;lia]|split;[exact Size|]].
intros a A B;rewrite Rest by exact B;apply Outside;exact A.
Qed.
End Qasi.

Module Qasj.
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
Import Qaj QN QT Qaa.
Open Scope N_scope.
Import Qda QEJ Qgb QaT QU QaL Qao Qa5 Qcy QJ QtM.
Local Opaque evaluate guest_table.
Import QaB QbQ QaZ QaA.
Import Q4p Q4q QkS QZD QZ QQ Qem Qag Qcc Qfn Ql0 QbV Qbs.
Import Qci Qgu QY Qcs.
Import Parameters SourceSemantics.

Import Qg7 QZ0 QRr Qd0 Qae Qat Qcp QgC QaW ProtectedGlobal QbV.
Import Q3b.
Import Q50 QSU Qa6 QaI QaC Q2C.
Import QgY QgO Qqx QSl QfG Qax QLF QOo Qau QGH.
Import Q13 QYF QpE Qbn.
Import Qk0.
Import Q6o Q5t Q7b.
Import QYG QacI.
Import QV6 Q2r QvW Qbu Qbh.
Import QkP Qb4.
Import Qjb.
Import QwZ QacJ Qa8 Qc9.
Import QjD Qes Qkp.
Import QamW Q6I.
Import QlC QcP.
Import QGn QamF.
Import QaM Qaiz QapS Q6p QapR Q8Y.
Local Opaque header_width.
Import QUa.
Import QaqK Qaqt Qagv.
Import Qaof.
Import Qah0 Qabn.
Import alignment.
Import QaiA Qes Qasi.
Definition fill_header_call:=match buffer_tail with Seq h _=>h|_=>panLang.Skip end.
Theorem fill_header_frame {F} (s t:state 64 F) buf payload:code s=guest_table ->
has_word s(strlit "buf")buf ->has_word s(strlit "payload")payload ->w2n buf+9<=dimword 64 ->
evaluate(fill_header_call,s)=(None,t) ->
locals t=locals s /\globals t=globals s /\unchanged_around_bytes s t (w2n buf)(header_width payload).
Proof.
intros C B P Room E;destruct(ordinary_call_exit _ _ _ _ _ E Logic.I)
as (vs & pc & ls & sh & ret & z & Args & L & Run & _ & ->).
change(extra.OPT_MMAP(eval s)[Var Local(strlit "buf");Var Local(strlit "payload")]=Some vs) in Args.
cbn [extra.OPT_MMAP eval] in Args;rewrite B,P in Args;injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "rlp_encode_list_header")=Some([(strlit "dst",One);(strlit "payload_len",One)],(function_body guestFn_rlp_encode_list_header,One))) by(vm_compute;reflexivity).
set(bindings:=FEMPTY |++ [(strlit "dst",ValWord buf);(strlit "payload_len",ValWord payload)]).
assert(Known:lookup_code(code s)(strlit "rlp_encode_list_header")[ValWord buf;ValWord payload]=
Some(pc,(ls,sh)) ->(pc= function_body guestFn_rlp_encode_list_header /\ls=bindings /\sh=One)).
{ unfold lookup_code;rewrite C,Fn;destruct(_ && _)%bool;[intros [= <- <- <-];repeat split;reflexivity|discriminate]. }
change(lookup_code(code s)(strlit "rlp_encode_list_header")[ValWord buf;ValWord payload]=Some(pc,(ls,sh))) in L.
destruct(Known L) as [-> [-> ->]];unfold bindings in Run.
lazymatch type of Run with evaluate(_,?st)=_=>set(entry:=st) in Run end.
assert(Keys:has_word entry(strlit "dst")buf /\has_word entry(strlit "payload_len")payload).
{ unfold entry,has_word;cbn [set_locals locals list.ZIP list.MAP List.map];rewrite !FLOOKUP_FUPDATE_LIST;split;reflexivity. }
destruct(exact_list_output entry z buf payload ret C (proj1 Keys)(proj2 Keys) Room Run)
as (-> & n & Bound & Ret & G & Frame).
injection Ret as Eq;rewrite !N.mod_small in Eq by(change(dimword 64) with 18446744073709551616;pose proof(header_width_bounds payload);lia).
split;[reflexivity|split;[exact G|rewrite Eq;exact Frame]].
Qed.
End Qasj.

Module Qask.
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
Import Qaj QN QT Qaa.
Open Scope N_scope.
Import Qda QEJ Qgb QaT QU QaL Qao Qa5 Qcy QJ QtM.
Local Opaque evaluate guest_table.
Import QaB QbQ QaZ QaA.
Import Q4p Q4q QkS QZD QZ QQ Qem Qag Qcc Qfn Ql0 QbV Qbs.
Import Qci Qgu QY Qcs.
Import Parameters SourceSemantics.

Import Qg7 QZ0 QRr Qd0 Qae Qat Qcp QgC QaW ProtectedGlobal QbV.
Import Q3b.
Import Q50 QSU Qa6 QaI QaC Q2C.
Import QgY QgO Qqx QSl QfG Qax QLF QOo Qau QGH.
Import Q13 QYF QpE Qbn.
Import Qk0.
Import Q6o Q5t Q7b.
Import QYG QacI.
Import QV6 Q2r QvW Qbu Qbh.
Import QkP Qb4.
Import Qjb.
Import QwZ QacJ Qa8 Qc9.
Import QjD Qes Qkp.
Import QamW Q6I.
Import QlC QcP.
Import QGn QamF.
Import QaM Qaiz QapS Q6p QapR Q8Y.
Local Opaque header_width.
Import QUa.
Import QaqK Qaqt Qagv.
Import Qaof.
Import Qah0 Qabn.
Import alignment.
Import QaiA.
Import QasD Qasj Qasi Qes.
Definition packet_sources (node compact value clen vlen a:word 64):=
In a [(node+n2w 48)%w;(node+n2w 56)%w] \/
((n2w 0<+clen)%w=true /\a=byte_align compact) \/((n2w 0<+vlen)%w=true /\a=byte_align value).
Theorem leaf_buffer_effect {F} (s t:state 64 F) node buf payload compact clen cf value vlen vf ret:
mapped s ->has_word s(strlit "node")node ->has_word s(strlit "k")(n2w 1) ->
has_word s(strlit "buf")buf ->has_word s(strlit "hl")(n2w(header_width payload)) ->has_word s(strlit "payload")payload ->
has_word s(strlit "cbuf")compact ->has_word s(strlit "clen")clen ->
first_at s compact clen cf ->first_at s value vlen vf ->
eval s(leaf_field 48)=Some(ValWord value) ->eval s(leaf_field 56)=Some(ValWord vlen) ->
(forall a,packet_sources node compact value clen vlen a ->w2n a+8<=w2n buf) ->
w2n clen+9<dimword 64 ->w2n vlen+9<dimword 64 ->
let hw:=header_width payload in let ks:=string_width clen cf in let vs:=string_width vlen vf in
w2n buf+hw+ks+128<dimword 64 ->evaluate(buffer_tail,s)=(Some(panSem.Return ret),t) ->
ret=ValWord(n2w 0) /\memory t(node+n2w 8)%w=panSem.Word buf /\
memory t(node+n2w 16)%w=panSem.Word(n2w(hw+ks+vs)) /\
forall a,a<>(node+n2w 8)%w ->a<>(node+n2w 16)%w ->
(w2n a+8<=w2n buf \/w2n buf+(hw+ks+vs)<=w2n a) ->memory t a=memory s a.
Proof.
intros Map Node Kind Buf Hl Pay Comp Len CF VF Ptr Size Sep CS VS hw ks vs Room E.
destruct(seq_return_after fill_header_call _ s t ret (fun a b v R=>ordinary_or_raise_sound fill_header_call eq_refl a b (Some(panSem.Return v)) R) E) as (u & Header & Rest).
destruct(fill_header_frame s u buf payload (proj1 Map) Buf Pay ltac:(lia) Header) as (L & G & HF).
destruct(returned_decl _ _ _ _ _ _ _ Rest) as (off & fin & Read & Body & ->).
change(FLOOKUP(locals u)(strlit "hl")=Some off) in Read;rewrite L,Hl in Read;injection Read as <-.
lazymatch type of Body with evaluate(Seq ?p _,?st)=_=>set(entry:=st) in *;
destruct(seq_return_after p _ entry fin ret (fun a b v R=>ordinary_or_raise_sound p eq_refl a b (Some(panSem.Return v)) R) Body) as (mid & Choose & Publish) end.
assert(Keys:has_word entry(strlit "node")node /\has_word entry(strlit "k")(n2w 1) /\has_word entry(strlit "buf")buf /\
has_word entry offset_key(n2w hw) /\has_word entry(strlit "cbuf")compact /\has_word entry(strlit "clen")clen).
{ unfold entry,has_word,offset_key;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE,L;auto 8. }
destruct Keys as (N & K & B & Off & C & Cl).
pose proof(mapped_preserved _ _ _ _ Header Map) as Mu.
pose proof(evaluate_invariants _ _ _ _ Header) as (D & _ & Byte & _).
assert(First:forall ptr n first,first_at s ptr n first ->
((n2w 0<+n)%w=true ->packet_sources node compact value clen vlen(byte_align ptr)) ->first_at entry ptr n first).
{ intros addr n first Initial Before;destruct((n2w 0<+n)%w) eqn:Positive.
- apply(first_at_frame s entry addr n first D Byte);[apply HF;left;apply Sep,Before;reflexivity|exact Initial].
- unfold first_at in *;rewrite Positive in *;exact Initial. }
assert(Field:forall i,In i [48;56] ->eval entry(leaf_field i)=eval s(leaf_field i)).
{ intros i I;apply(leaf_field_frame s entry node i Node N D);apply HF;left;apply Sep;left;destruct I as [<-|[<-|[]]];cbn;auto. }
rewrite evaluate_eqn in Choose;cbn [evaluate_body eval] in Choose;rewrite K in Choose.
change(evaluate(nonbranch_output,entry)=(None,mid)) in Choose.
destruct(leaf_output_effect entry mid node buf hw compact clen cf value vlen vf Mu N K B Off C Cl
(First _ _ _ CF ltac:(unfold packet_sources;auto)) (First _ _ _ VF ltac:(unfold packet_sources;auto))
(eq_trans(Field 48 ltac:(cbn;auto)) Ptr) (eq_trans(Field 56 ltac:(cbn;auto)) Size) Room CS VS
ltac:(intros a A;left;assert(P:packet_sources node compact value clen vlen a) by(unfold packet_sources;tauto);specialize(Sep a P);lia) Choose)
as (Written & _ & Payload).
assert(NM:has_word mid(strlit "node")node) by(unfold has_word;rewrite(framed_sound (strlit "node") nonbranch_output eq_refl _ _ _ Choose Logic.I);exact N).
assert(BM:has_word mid(strlit "buf")buf) by(unfold has_word;rewrite(framed_sound (strlit "buf") nonbranch_output eq_refl _ _ _ Choose Logic.I);exact B).
destruct(publish_rlp_effect mid fin node buf (n2w(hw+ks+vs)) ret NM BM Written Publish) as (-> & Buffer & Count & Cache).
split;[reflexivity|split;[exact Buffer|split;[exact Count|]]].
intros a X Y A;change(memory fin a=memory s a);rewrite Cache by assumption.
rewrite Payload by lia;apply HF;lia.
Qed.
End Qask.

Module QavP.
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
Import Qaj QN QT Qaa.
Open Scope N_scope.
Import Qda QEJ Qgb QaT QU QaL Qao Qa5 Qcy QJ QtM.
Local Opaque evaluate guest_table.
Import QaB QbQ QaZ QaA.
Import Q4p Q4q QkS QZD QZ QQ Qem Qag Qcc Qfn Ql0 QbV Qbs.
Import Qci Qgu QY Qcs.
Import Parameters SourceSemantics.

Import Qg7 QZ0 QRr Qd0 Qae Qat Qcp QgC QaW ProtectedGlobal QbV.
Import Q3b.
Import Q50 QSU Qa6 QaI QaC Q2C.
Import QgY QgO Qqx QSl QfG Qax QLF QOo Qau QGH.
Import Q13 QYF QpE Qbn.
Import Qk0.
Import Q6o Q5t Q7b.
Import QYG QacI.
Import QV6 Q2r QvW Qbu Qbh.
Import QkP Qb4.
Import Qjb.
Import QwZ QacJ Qa8 Qc9.
Import QjD Qes Qkp.
Import QamW Q6I.
Import QlC QcP.
Import QGn QamF.
Import QaM Qaiz QapS Q6p QapR Q8Y.
Local Opaque header_width.
Import QUa.
Import QaqK Qaqt Qagv.
Import Qaof.
Import Qah0 Qabn.
Import alignment.
Import QaiA.
Import QasD Qasj Qasi Qes.
Import Qask.
Import Qmk QkU Qld Qaiz.
Lemma two_word_lookup (table:fmap funname (list(varname*shape)*(prog 64*shape))) name x y body (a b:word 64) pc ls rt:
FLOOKUP table name=Some([(x,One);(y,One)],(body,One)) ->
lookup_code table name [ValWord a;ValWord b]=Some(pc,(ls,rt)) ->
pc=body /\ls=FEMPTY |++ [(x,ValWord a);(y,ValWord b)] /\rt=One.
Proof. intros Lookup;unfold lookup_code;rewrite Lookup;destruct(_ && _)%bool;[intros [= <- <- <-];repeat split;reflexivity|discriminate]. Qed.
Theorem exact_leaf_value_sum {F} (s t:state 64 F) n value len first:
code s=guest_table ->has_word s payload_key(n2w n) ->eval s leaf_value_ptr=Some(ValWord value) ->
eval s leaf_value_length=Some(ValWord len) ->first_at s value len first ->evaluate(leaf_value_sum,s)=(None,t) ->
has_word t payload_key(n2w(n+string_width len first)).
Proof.
intros Code Base Ptr Len Read Run;destruct(normal_bind _ _ _ _ _ _ _ Run)
as (vs & pc & ls & rt & val & z & fin & A & L & Call & Update & ->).
cbn [extra.OPT_MMAP] in A;rewrite Ptr,Len in A;injection A as <-.
assert(D:FLOOKUP guest_table(strlit "rlp_value_encoded_len")=Some([(strlit "p",One);(strlit "n",One)],(function_body guestFn_rlp_value_encoded_len,One))) by(vm_compute;reflexivity).
change(lookup_code(code s)(strlit "rlp_value_encoded_len")[ValWord value;ValWord len]=Some(pc,(ls,rt))) in L.
rewrite Code in L;destruct(two_word_lookup _ _ _ _ _ _ _ _ _ _ D L) as [-> [-> ->]].
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st) in Call end.
assert(Keys:has_word entry(strlit "p")value /\has_word entry(strlit "n")len).
{ unfold entry,has_word;cbn [set_locals locals list.ZIP list.MAP List.map];rewrite !FLOOKUP_FUPDATE_LIST;split;reflexivity. }
assert(First:first_octet entry(strlit "p")len first).
{ unfold first_octet,first_at in *;destruct((n2w 0<+len)%w);[cbn [eval];rewrite(proj1 Keys)|];exact Read. }
pose proof(exact_value_measure entry z len first val Code (proj2 Keys) First Call) as ->.
lazymatch type of Update with evaluate(_,?st)=_=>set(resumed:=st) in Update end.
assert(K:has_word resumed payload_key(n2w n) /\has_word resumed(strlit "vl")(n2w(string_width len first))).
{ unfold resumed,has_word,payload_key;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto. }
apply leave_word;[discriminate|exact(payload_add _ _ _ _ _ (proj1 K)(proj2 K) Update)].
Qed.
End QavP.
